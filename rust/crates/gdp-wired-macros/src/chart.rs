use crate::expr::{
    emit_ir_c, emit_ir_e, emit_ir_int, emit_ir_opt, emit_ir_phase_membership, emit_ir_variant,
    emit_rust_bool, emit_rust_u64, validate_expr, ContextKind, Expr, Scope, ValKind,
};
use crate::rule::{
    check_assigned_kind, emit_forall_fields, emit_ir_law, emit_optional_conjunction,
    emit_rust_typed, insert_unique, parse_cond_list, parse_law_decl, parse_state_decls,
    parse_step_law_decl, parse_step_stmts, LawDecl, StateDecl, StepLawDecl, StepStmt,
};
use crate::types::{parse_field_decls, parse_map_decls, FieldDecl, FieldType, MapDecl};
use crate::util::{
    default_ir_crate, emit_divisors_for_machine, ident_with_prefix, ident_with_suffix,
    parse_crate_clause, parse_leading_attrs_and_crate, to_screaming_snake,
};
use proc_macro2::{Span, TokenStream};
use quote::quote;
use std::collections::{BTreeSet, HashMap, HashSet};
use syn::parse::ParseStream;
use syn::{braced, Attribute, Error, Ident, Path, Result, Token, Visibility};

struct StateTreeNode {
    ident: Ident,
    initial: Option<Ident>,
    children: Vec<StateTreeNode>,
}

struct TransitionDecl {
    event: Option<Ident>,
    sources: Vec<Vec<Ident>>,
    target: Option<Vec<Ident>>,
    guard: Option<Expr>,
    stmts: Vec<StepStmt>,
    span: Span,
}

struct ChartSpec {
    attrs: Vec<Attribute>,
    ir_crate: Path,
    vis: Visibility,
    name: Ident,
    state_tree: Vec<StateTreeNode>,
    initial: Option<Vec<Ident>>,
    events: Vec<Ident>,
    params: Vec<FieldDecl>,
    inputs: Vec<FieldDecl>,
    state: Vec<StateDecl>,
    maps: Vec<MapDecl>,
    pre: Vec<Expr>,
    assume: Vec<Expr>,
    transitions: Vec<TransitionDecl>,
    laws: Vec<LawDecl>,
    step_laws: Vec<StepLawDecl>,
}

#[derive(Clone)]
struct LeafState {
    path_str: String,
    variant_ident: Ident,
    index: u64,
}

#[derive(Clone)]
struct StateInfo {
    leaves: Vec<u64>,
    entry_leaf: u64,
    depth: usize,
}

struct FlattenedChart {
    leaves: Vec<LeafState>,
    state_map: HashMap<String, StateInfo>,
    compounds: Vec<(String, Ident, Vec<u64>)>,
    bare_leaves: Vec<(String, u64)>,
}

fn parse_state_path(input: ParseStream<'_>) -> Result<Vec<Ident>> {
    let mut parts = Vec::new();
    parts.push(input.parse()?);
    while input.peek(Token![::]) {
        let _: Token![::] = input.parse()?;
        parts.push(input.parse()?);
    }
    Ok(parts)
}

fn parse_state_tree_nodes(input: ParseStream<'_>) -> Result<(Option<Ident>, Vec<StateTreeNode>)> {
    let mut initial: Option<Ident> = None;
    let mut nodes = Vec::new();
    while !input.is_empty() {
        let ident: Ident = input.parse()?;
        if ident == "initial" && !input.peek(syn::token::Brace) && input.peek(Ident) {
            if initial.is_some() {
                return Err(Error::new(
                    ident.span(),
                    "duplicate `initial` declaration in compound state",
                ));
            }
            let init_child: Ident = input.parse()?;
            initial = Some(init_child);
        } else if input.peek(syn::token::Brace) {
            let inner;
            let _brace = braced!(inner in input);
            let (child_init, children) = parse_state_tree_nodes(&inner)?;
            if children.is_empty() {
                return Err(Error::new(
                    ident.span(),
                    format!("compound state `{ident}` must contain at least one child state"),
                ));
            }
            nodes.push(StateTreeNode {
                ident,
                initial: child_init,
                children,
            });
        } else {
            nodes.push(StateTreeNode {
                ident,
                initial: None,
                children: Vec::new(),
            });
        }

        if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        } else if input.peek(Token![;]) {
            let _: Token![;] = input.parse()?;
        } else if !input.is_empty() {
            return Err(Error::new(
                input.span(),
                "expected `,` or `;` between state declarations",
            ));
        }
    }
    Ok((initial, nodes))
}

fn parse_events_list(input: ParseStream<'_>) -> Result<Vec<Ident>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        out.push(input.parse()?);
        if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        } else if input.peek(Token![;]) {
            let _: Token![;] = input.parse()?;
        } else if !input.is_empty() {
            return Err(Error::new(
                input.span(),
                "expected `,` or `;` between event names",
            ));
        }
    }
    Ok(out)
}

fn parse_transitions(input: ParseStream<'_>) -> Result<Vec<TransitionDecl>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        let start_span = input.span();
        // Optional `on <Event>:`
        let event = if input.peek(Ident) {
            let fork = input.fork();
            let maybe_on: Ident = fork.parse()?;
            if maybe_on == "on" && fork.peek(Ident) && fork.peek2(Token![:]) {
                let _on: Ident = input.parse()?;
                let ev: Ident = input.parse()?;
                let _: Token![:] = input.parse()?;
                Some(ev)
            } else {
                None
            }
        } else {
            None
        };

        let mut sources = vec![parse_state_path(input)?];
        while input.peek(Token![|]) {
            let _: Token![|] = input.parse()?;
            sources.push(parse_state_path(input)?);
        }

        let target = if input.peek(Token![->]) {
            let _: Token![->] = input.parse()?;
            Some(parse_state_path(input)?)
        } else {
            None
        };

        let guard = if input.peek(Ident) {
            let fork = input.fork();
            let kw: Ident = fork.parse()?;
            if kw == "when" {
                let _kw: Ident = input.parse()?;
                Some(Expr::parse(input)?)
            } else {
                None
            }
        } else {
            None
        };

        let body_buf;
        let _brace = braced!(body_buf in input);
        let stmts = parse_step_stmts(&body_buf)?;

        if input.peek(Token![;]) {
            let _: Token![;] = input.parse()?;
        } else if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        }

        out.push(TransitionDecl {
            event,
            sources,
            target,
            guard,
            stmts,
            span: start_span,
        });
    }
    Ok(out)
}

fn parse_chart_spec(input: ParseStream<'_>) -> Result<ChartSpec> {
    let (attrs, mut ir_crate) = parse_leading_attrs_and_crate(input)?;
    let vis: Visibility = input.parse()?;
    let chart_kw: Ident = input.parse()?;
    if chart_kw != "chart" {
        return Err(Error::new(
            chart_kw.span(),
            format!("expected `chart` keyword, found `{chart_kw}`"),
        ));
    }
    let name: Ident = input.parse()?;

    let body;
    let _brace = braced!(body in input);
    if !input.is_empty() {
        return Err(Error::new(
            input.span(),
            "unexpected trailing tokens after `gdp_chart!` body",
        ));
    }

    let mut state_tree = Vec::new();
    let mut initial: Option<Vec<Ident>> = None;
    let mut events = Vec::new();
    let mut params = Vec::new();
    let mut inputs = Vec::new();
    let mut state = Vec::new();
    let mut maps = Vec::new();
    let mut pre = Vec::new();
    let mut assume = Vec::new();
    let mut transitions = Vec::new();
    let mut laws = Vec::new();
    let mut step_laws = Vec::new();

    while !body.is_empty() {
        if body.peek(Token![crate]) && body.peek2(Token![=]) {
            ir_crate = Some(parse_crate_clause(&body)?);
            continue;
        }
        let kw: Ident = body.parse()?;
        match kw.to_string().as_str() {
            "states" => {
                let inner;
                let _b = braced!(inner in body);
                let (inner_init, nodes) = parse_state_tree_nodes(&inner)?;
                if let Some(id) = inner_init {
                    if initial.is_some() {
                        return Err(Error::new(id.span(), "duplicate `initial` declaration"));
                    }
                    initial = Some(vec![id]);
                }
                state_tree.extend(nodes);
            }
            "initial" => {
                if initial.is_some() {
                    return Err(Error::new(kw.span(), "duplicate `initial` declaration"));
                }
                initial = Some(parse_state_path(&body)?);
                if body.peek(Token![;]) {
                    let _: Token![;] = body.parse()?;
                } else if body.peek(Token![,]) {
                    let _: Token![,] = body.parse()?;
                }
            }
            "events" => {
                let inner;
                let _b = braced!(inner in body);
                events.extend(parse_events_list(&inner)?);
            }
            "params" => {
                let inner;
                let _b = braced!(inner in body);
                params.extend(parse_field_decls(&inner)?);
            }
            "inputs" => {
                let inner;
                let _b = braced!(inner in body);
                inputs.extend(parse_field_decls(&inner)?);
            }
            "state" => {
                let inner;
                let _b = braced!(inner in body);
                state.extend(parse_state_decls(&inner)?);
            }
            "maps" => {
                let inner;
                let _b = braced!(inner in body);
                maps.extend(parse_map_decls(&inner)?);
            }
            "pre" => {
                let inner;
                let _b = braced!(inner in body);
                pre.extend(parse_cond_list(&inner)?);
            }
            "assume" => {
                let inner;
                let _b = braced!(inner in body);
                assume.extend(parse_cond_list(&inner)?);
            }
            "transitions" => {
                let inner;
                let _b = braced!(inner in body);
                transitions.extend(parse_transitions(&inner)?);
            }
            "law" => {
                laws.push(parse_law_decl(&body)?);
            }
            "step_law" => {
                step_laws.push(parse_step_law_decl(&body)?);
            }
            other => {
                return Err(Error::new(
                    kw.span(),
                    format!(
                        "unknown section `{other}` in `gdp_chart!`; expected one of `states`, `initial`, `events`, `params`, `inputs`, `state`, `maps`, `pre`, `assume`, `transitions`, `law`, `step_law`, or `crate = ...`"
                    ),
                ));
            }
        }
    }

    if state_tree.is_empty() {
        return Err(Error::new(
            name.span(),
            "`gdp_chart!` requires a `states { ... }` block with at least one state",
        ));
    }

    Ok(ChartSpec {
        attrs,
        ir_crate: ir_crate.unwrap_or_else(default_ir_crate),
        vis,
        name,
        state_tree,
        initial,
        events,
        params,
        inputs,
        state,
        maps,
        pre,
        assume,
        transitions,
        laws,
        step_laws,
    })
}

fn flatten_state_tree(tree: &[StateTreeNode]) -> Result<FlattenedChart> {
    let mut leaves = Vec::new();
    let mut state_map = HashMap::new();
    let mut compounds = Vec::new();
    let mut seen_variants = HashSet::new();
    let mut bare_counts: HashMap<String, usize> = HashMap::new();

    fn walk(
        node: &StateTreeNode,
        prefix: &mut Vec<Ident>,
        leaves: &mut Vec<LeafState>,
        state_map: &mut HashMap<String, StateInfo>,
        compounds: &mut Vec<(String, Ident, Vec<u64>)>,
        seen_variants: &mut HashSet<String>,
        bare_counts: &mut HashMap<String, usize>,
    ) -> Result<StateInfo> {
        prefix.push(node.ident.clone());
        let path_str = prefix
            .iter()
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join("::");

        if state_map.contains_key(&path_str) {
            return Err(Error::new(
                node.ident.span(),
                format!("duplicate state `{path_str}`"),
            ));
        }

        let info = if node.children.is_empty() {
            let idx = leaves.len() as u64;
            let var_name = prefix
                .iter()
                .map(|i| i.to_string())
                .collect::<String>();
            if !seen_variants.insert(var_name.clone()) {
                return Err(Error::new(
                    node.ident.span(),
                    format!("state `{path_str}` collides with another state variant `{var_name}`"),
                ));
            }
            let variant_ident = Ident::new(&var_name, node.ident.span());
            *bare_counts.entry(node.ident.to_string()).or_insert(0) += 1;
            leaves.push(LeafState {
                path_str: path_str.clone(),
                variant_ident,
                index: idx,
            });
            StateInfo {
                leaves: vec![idx],
                entry_leaf: idx,
                depth: prefix.len(),
            }
        } else {
            let mut all_leaves = Vec::new();
            let mut child_infos: Vec<(String, StateInfo)> = Vec::new();
            for child in &node.children {
                let ci = walk(
                    child,
                    prefix,
                    leaves,
                    state_map,
                    compounds,
                    seen_variants,
                    bare_counts,
                )?;
                all_leaves.extend_from_slice(&ci.leaves);
                child_infos.push((child.ident.to_string(), ci));
            }
            let entry_leaf = if let Some(init_id) = &node.initial {
                let init_name = init_id.to_string();
                let Some((_, ci)) = child_infos.iter().find(|(n, _)| n == &init_name) else {
                    return Err(Error::new(
                        init_id.span(),
                        format!(
                            "`initial {init_name}` is not a direct child of compound state `{path_str}`"
                        ),
                    ));
                };
                ci.entry_leaf
            } else {
                child_infos[0].1.entry_leaf
            };

            let helper_snake = prefix
                .iter()
                .map(|i| to_screaming_snake(&i.to_string()).to_lowercase())
                .collect::<Vec<_>>()
                .join("_");
            let helper_ident = Ident::new(&format!("is_in_{helper_snake}"), node.ident.span());
            compounds.push((path_str.clone(), helper_ident, all_leaves.clone()));

            StateInfo {
                leaves: all_leaves,
                entry_leaf,
                depth: prefix.len(),
            }
        };

        state_map.insert(path_str, info.clone());
        prefix.pop();
        Ok(info)
    }

    let mut prefix = Vec::new();
    for root in tree {
        walk(
            root,
            &mut prefix,
            &mut leaves,
            &mut state_map,
            &mut compounds,
            &mut seen_variants,
            &mut bare_counts,
        )?;
    }

    // Bare leaf names (unambiguous leaf names, e.g. `Draft`, `Submitted`)
    let mut bare_leaves = Vec::new();
    for leaf in &leaves {
        let short = leaf.path_str.rsplit("::").next().unwrap().to_string();
        if bare_counts.get(&short).copied() == Some(1) {
            bare_leaves.push((short, leaf.index));
        }
    }

    Ok(FlattenedChart {
        leaves,
        state_map,
        compounds,
        bare_leaves,
    })
}

struct PlacedTransition {
    event_idx: Option<u64>,
    source_leaves: Vec<u64>,
    target_leaf: Option<u64>,
    guard: Option<Expr>,
    stmts: Vec<StepStmt>,
    depth: usize,
    order: usize,
}

pub fn expand_gdp_chart(input: TokenStream) -> Result<TokenStream> {
    let spec: ChartSpec = syn::parse::Parser::parse2(parse_chart_spec, input)?;
    let flat = flatten_state_tree(&spec.state_tree)?;

    // Determine initial leaf index
    let initial_leaf = if let Some(init_path) = &spec.initial {
        let joined = init_path
            .iter()
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join("::");
        let Some(info) = flat.state_map.get(&joined) else {
            return Err(Error::new(
                init_path[0].span(),
                format!("unknown initial state `{joined}`"),
            ));
        };
        info.entry_leaf
    } else {
        let first_name = spec.state_tree[0].ident.to_string();
        flat.state_map[&first_name].entry_leaf
    };

    // Determine whether this chart uses named events
    let any_event_on_trans = spec.transitions.iter().any(|t| t.event.is_some());
    let all_event_on_trans = spec.transitions.iter().all(|t| t.event.is_some());
    let has_events = !spec.events.is_empty() || any_event_on_trans;
    if has_events && !all_event_on_trans {
        let bad = spec.transitions.iter().find(|t| t.event.is_none()).unwrap();
        return Err(Error::new(
            bad.span,
            "cannot mix evented (`on Event: ...`) and eventless transitions in the same chart",
        ));
    }

    let mut event_idents: Vec<Ident> = Vec::new();
    let mut event_index_map: HashMap<String, u64> = HashMap::new();
    if !spec.events.is_empty() {
        for ev in &spec.events {
            let s = ev.to_string();
            if event_index_map.contains_key(&s) {
                return Err(Error::new(ev.span(), format!("duplicate event `{s}`")));
            }
            let idx = event_idents.len() as u64;
            event_index_map.insert(s, idx);
            event_idents.push(ev.clone());
        }
    } else if has_events {
        for t in &spec.transitions {
            let ev = t.event.as_ref().unwrap();
            let s = ev.to_string();
            if let std::collections::hash_map::Entry::Vacant(e) = event_index_map.entry(s) {
                let idx = event_idents.len() as u64;
                e.insert(idx);
                event_idents.push(ev.clone());
            }
        }
    }

    // Validate unique identifiers and reserved names (`phase`, and `event` when evented)
    let mut seen: HashMap<String, &'static str> = HashMap::new();
    seen.insert("phase".to_string(), "chart phase state");
    if has_events {
        seen.insert("event".to_string(), "chart event input");
    }
    for p in &spec.params {
        insert_unique(&mut seen, &p.name, "param")?;
    }
    for i in &spec.inputs {
        insert_unique(&mut seen, &i.name, "input")?;
    }
    for s in &spec.state {
        insert_unique(&mut seen, &s.name, "state variable")?;
    }
    for m in &spec.maps {
        insert_unique(&mut seen, &m.name, "map")?;
    }

    let name = &spec.name;
    let phase_enum_ty = ident_with_suffix(name, "Phase");
    let event_enum_ty = ident_with_suffix(name, "Event");
    let params_ty = ident_with_suffix(name, "Params");
    let input_ty = ident_with_suffix(name, "Input");
    let state_ty = ident_with_suffix(name, "State");

    // Build Scope
    let mut scope = Scope::default();
    for p in &spec.params {
        scope.params.push((p.name.to_string(), p.ty.clone()));
    }
    if has_events {
        let ev_path: Path = syn::parse_quote!(#event_enum_ty);
        scope
            .inputs
            .push(("event".to_string(), FieldType::Choice(ev_path)));
    }
    for i in &spec.inputs {
        scope.inputs.push((i.name.to_string(), i.ty.clone()));
    }
    let phase_path: Path = syn::parse_quote!(#phase_enum_ty);
    scope
        .state
        .push(("phase".to_string(), FieldType::Choice(phase_path)));
    for s in &spec.state {
        scope.state.push((s.name.to_string(), s.ty.clone()));
    }
    for m in &spec.maps {
        scope.maps.push((m.name.to_string(), m.default_val));
    }
    for (p, info) in &flat.state_map {
        scope.chart_states.push((p.clone(), info.leaves.clone()));
    }
    for (short, idx) in &flat.bare_leaves {
        // Don't shadow declared user variables
        if !seen.contains_key(short) {
            scope.chart_bare_leaves.push((short.clone(), *idx));
        }
    }

    // Place & sort transitions by specificity (highest depth first), then declaration order
    let mut placed: Vec<PlacedTransition> = Vec::with_capacity(spec.transitions.len());
    for (order, t) in spec.transitions.into_iter().enumerate() {
        let event_idx = match &t.event {
            Some(ev) => {
                let s = ev.to_string();
                let Some(&idx) = event_index_map.get(&s) else {
                    return Err(Error::new(
                        ev.span(),
                        format!("undeclared event `{s}` (declare it in `events {{ ... }}`)"),
                    ));
                };
                Some(idx)
            }
            None => None,
        };

        let mut src_set = BTreeSet::new();
        let mut min_depth = usize::MAX;
        for sp in &t.sources {
            let joined = sp.iter().map(|i| i.to_string()).collect::<Vec<_>>().join("::");
            let Some(info) = flat.state_map.get(&joined) else {
                return Err(Error::new(
                    sp[0].span(),
                    format!("unknown source state `{joined}` in transition"),
                ));
            };
            min_depth = min_depth.min(info.depth);
            for &l in &info.leaves {
                src_set.insert(l);
            }
        }

        let target_leaf = if let Some(tp) = &t.target {
            let joined = tp.iter().map(|i| i.to_string()).collect::<Vec<_>>().join("::");
            let Some(info) = flat.state_map.get(&joined) else {
                return Err(Error::new(
                    tp[0].span(),
                    format!("unknown target state `{joined}` in transition"),
                ));
            };
            Some(info.entry_leaf)
        } else {
            None
        };

        placed.push(PlacedTransition {
            event_idx,
            source_leaves: src_set.into_iter().collect(),
            target_leaf,
            guard: t.guard,
            stmts: t.stmts,
            depth: min_depth,
            order,
        });
    }
    placed.sort_by(|a, b| b.depth.cmp(&a.depth).then_with(|| a.order.cmp(&b.order)));

    // Validate all expressions & collect divisors
    let mut divisors = BTreeSet::<u64>::new();
    for s in &spec.state {
        let k = validate_expr(&s.init, &scope, ContextKind::Init, &[], &mut divisors)?;
        check_assigned_kind(&s.name, &s.ty, k, s.init.span())?;
    }
    for c in &spec.pre {
        let k = validate_expr(c, &scope, ContextKind::Pre, &[], &mut divisors)?;
        if k != ValKind::Bool {
            return Err(Error::new(c.span(), "`pre` condition must be boolean"));
        }
    }
    for c in &spec.assume {
        let k = validate_expr(c, &scope, ContextKind::Assume, &[], &mut divisors)?;
        if k != ValKind::Bool {
            return Err(Error::new(c.span(), "`assume` condition must be boolean"));
        }
    }

    for tr in &placed {
        if let Some(g) = &tr.guard {
            let gk = validate_expr(g, &scope, ContextKind::Step, &[], &mut divisors)?;
            if gk != ValKind::Bool {
                return Err(Error::new(
                    g.span(),
                    "transition `when` guard must be a boolean expression",
                ));
            }
        }
        let mut assigned_scalars = HashSet::new();
        let mut assigned_maps = HashSet::new();
        for stmt in &tr.stmts {
            match stmt {
                StepStmt::Scalar { target, value } => {
                    let tname = target.to_string();
                    if tname == "phase" {
                        return Err(Error::new(
                            target.span(),
                            "cannot assign `phase` directly inside a transition body; specify the target state after `->`",
                        ));
                    }
                    let Some(ty) = scope.find_state(&tname).cloned() else {
                        return Err(Error::new(
                            target.span(),
                            format!("`{tname}` is not a declared state variable"),
                        ));
                    };
                    if !assigned_scalars.insert(tname.clone()) {
                        return Err(Error::new(
                            target.span(),
                            format!("duplicate assignment to `{tname}` in transition body"),
                        ));
                    }
                    let vk = validate_expr(value, &scope, ContextKind::Step, &[], &mut divisors)?;
                    check_assigned_kind(target, &ty, vk, value.span())?;
                }
                StepStmt::MapPoint { map, key, value } => {
                    let mname = map.to_string();
                    if scope.find_map(&mname).is_none() {
                        return Err(Error::new(
                            map.span(),
                            format!("`{mname}` is not a declared map"),
                        ));
                    }
                    if !assigned_maps.insert(mname.clone()) {
                        return Err(Error::new(
                            map.span(),
                            format!("duplicate update to map `{mname}` in transition body"),
                        ));
                    }
                    let kk = validate_expr(key, &scope, ContextKind::Step, &[], &mut divisors)?;
                    if kk == ValKind::Opt {
                        return Err(Error::new(key.span(), "map key must be `Nat`"));
                    }
                    let vk = validate_expr(value, &scope, ContextKind::Step, &[], &mut divisors)?;
                    if vk == ValKind::Opt {
                        return Err(Error::new(value.span(), "map value must be `Nat`"));
                    }
                }
                StepStmt::MapEach { map, .. } => {
                    return Err(Error::new(
                        map.span(),
                        "`each` map updates inside `gdp_chart!` transitions are not supported; use point updates `m[k] = v`",
                    ));
                }
            }
        }
    }

    for law in &spec.laws {
        let k = validate_expr(&law.body, &scope, ContextKind::Law, &law.forall, &mut divisors)?;
        if k != ValKind::Bool {
            return Err(Error::new(
                law.body.span(),
                format!("law `{}` body must be a boolean condition", law.ident),
            ));
        }
    }
    for sl in &spec.step_laws {
        if let Some(w) = &sl.when {
            let wk = validate_expr(w, &scope, ContextKind::StepLawWhen, &sl.forall, &mut divisors)?;
            if wk != ValKind::Bool {
                return Err(Error::new(
                    w.span(),
                    format!("step_law `{}` `when` clause must be boolean", sl.ident),
                ));
            }
        }
        let tk = validate_expr(
            &sl.then,
            &scope,
            ContextKind::StepLawThen,
            &sl.forall,
            &mut divisors,
        )?;
        if tk != ValKind::Bool {
            return Err(Error::new(
                sl.then.span(),
                format!("step_law `{}` `then` clause must be boolean", sl.ident),
            ));
        }
    }

    // ========================================================================
    // Codegen
    // ========================================================================
    let ir = &spec.ir_crate;
    let vis = &spec.vis;
    let attrs = &spec.attrs;

    // 1. `<Name>Phase` enum
    let phase_variants: Vec<_> = flat.leaves.iter().map(|l| &l.variant_ident).collect();
    let phase_names: Vec<_> = flat.leaves.iter().map(|l| l.path_str.as_str()).collect();
    let phase_indices: Vec<u64> = flat.leaves.iter().map(|l| l.index).collect();
    let phase_count = flat.leaves.len() as u64;
    let initial_variant = &flat.leaves[initial_leaf as usize].variant_ident;

    let compound_helpers: Vec<_> = flat
        .compounds
        .iter()
        .map(|(_, fn_ident, leaf_idxs)| {
            let matched_vars: Vec<_> = leaf_idxs
                .iter()
                .map(|&i| &flat.leaves[i as usize].variant_ident)
                .collect();
            quote! {
                #[inline]
                pub const fn #fn_ident(self) -> bool {
                    ::core::matches!(self, #(Self::#matched_vars)|*)
                }
            }
        })
        .collect();

    let phase_enum_def = quote! {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, ::serde::Serialize, ::serde::Deserialize)]
        #vis enum #phase_enum_ty {
            #(#phase_variants,)*
        }

        impl #phase_enum_ty {
            pub const COUNT: u64 = #phase_count;
            pub const NAMES: &'static [&'static str] = &[#(#phase_names),*];

            #[inline]
            pub const fn as_u64(self) -> u64 {
                match self {
                    #(Self::#phase_variants => #phase_indices,)*
                }
            }

            #[inline]
            pub const fn try_from_u64(v: u64) -> ::core::option::Option<Self> {
                match v {
                    #(#phase_indices => ::core::option::Option::Some(Self::#phase_variants),)*
                    _ => ::core::option::Option::None,
                }
            }

            #(#compound_helpers)*
        }

        impl ::core::convert::From<#phase_enum_ty> for u64 {
            #[inline]
            fn from(v: #phase_enum_ty) -> u64 {
                v.as_u64()
            }
        }

        impl ::core::convert::TryFrom<u64> for #phase_enum_ty {
            type Error = ::std::string::String;

            #[inline]
            fn try_from(v: u64) -> ::core::result::Result<Self, Self::Error> {
                Self::try_from_u64(v).ok_or_else(|| {
                    ::std::format!(
                        "invalid {} discriminant: {} (expected 0..{})",
                        ::core::stringify!(#phase_enum_ty),
                        v,
                        Self::COUNT
                    )
                })
            }
        }
    };

    // 2. Optional `<Name>Event` enum
    let event_enum_def = if has_events {
        let ev_names: Vec<String> = event_idents.iter().map(|i| i.to_string()).collect();
        let ev_indices: Vec<u64> = (0..event_idents.len() as u64).collect();
        let ev_count = event_idents.len() as u64;
        quote! {
            #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, ::serde::Serialize, ::serde::Deserialize)]
            #vis enum #event_enum_ty {
                #(#event_idents,)*
            }

            impl #event_enum_ty {
                pub const COUNT: u64 = #ev_count;
                pub const NAMES: &'static [&'static str] = &[#(#ev_names),*];

                #[inline]
                pub const fn as_u64(self) -> u64 {
                    match self {
                        #(Self::#event_idents => #ev_indices,)*
                    }
                }

                #[inline]
                pub const fn try_from_u64(v: u64) -> ::core::option::Option<Self> {
                    match v {
                        #(#ev_indices => ::core::option::Option::Some(Self::#event_idents),)*
                        _ => ::core::option::Option::None,
                    }
                }
            }

            impl ::core::convert::From<#event_enum_ty> for u64 {
                #[inline]
                fn from(v: #event_enum_ty) -> u64 {
                    v.as_u64()
                }
            }

            impl ::core::convert::TryFrom<u64> for #event_enum_ty {
                type Error = ::std::string::String;

                #[inline]
                fn try_from(v: u64) -> ::core::result::Result<Self, Self::Error> {
                    Self::try_from_u64(v).ok_or_else(|| {
                        ::std::format!(
                            "invalid {} discriminant: {} (expected 0..{})",
                            ::core::stringify!(#event_enum_ty),
                            v,
                            Self::COUNT
                        )
                    })
                }
            }
        }
    } else {
        TokenStream::new()
    };

    // 3. Params, Input, State structs
    let param_fields: Vec<_> = spec
        .params
        .iter()
        .map(|p| {
            let n = &p.name;
            let ty = p.ty.rust_type();
            quote!(pub #n: #ty)
        })
        .collect();
    let input_fields: Vec<_> = spec
        .inputs
        .iter()
        .map(|i| {
            let n = &i.name;
            let ty = i.ty.rust_type();
            quote!(pub #n: #ty)
        })
        .collect();
    let state_scalar_fields: Vec<_> = spec
        .state
        .iter()
        .map(|s| {
            let n = &s.name;
            let ty = s.ty.rust_type();
            quote!(pub #n: #ty)
        })
        .collect();
    let state_map_fields: Vec<_> = spec
        .maps
        .iter()
        .map(|m| {
            let n = &m.name;
            quote!(pub #n: ::std::collections::BTreeMap<u64, u64>)
        })
        .collect();

    // IR conversion helpers
    let env_ident = Ident::new("__env", Span::call_site());
    let param_to_env: Vec<_> = spec
        .params
        .iter()
        .map(|p| {
            let n = &p.name;
            p.ty.insert_into_ir_map(&env_ident, "", &n.to_string(), quote!(self.#n))
        })
        .collect();
    let req_scalars_ident = Ident::new("__scalars", Span::call_site());
    let input_to_req: Vec<_> = spec
        .inputs
        .iter()
        .map(|i| {
            let n = &i.name;
            i.ty.insert_into_ir_map(&req_scalars_ident, "", &n.to_string(), quote!(self.#n))
        })
        .collect();
    let st_scalars_ident = Ident::new("__scalars", Span::call_site());
    let state_to_ir_scalars: Vec<_> = spec
        .state
        .iter()
        .map(|s| {
            let n = &s.name;
            s.ty.insert_into_ir_map(&st_scalars_ident, "", &n.to_string(), quote!(self.#n))
        })
        .collect();
    let state_to_ir_maps: Vec<_> = spec
        .maps
        .iter()
        .map(|m| {
            let n = &m.name;
            let ns = n.to_string();
            let dv = m.default_val;
            quote! {
                __st.maps.insert(::std::string::String::from(#ns), self.#n.clone());
                __st.defaults.insert(::std::string::String::from(#ns), #dv);
            }
        })
        .collect();

    // 4. Native bindings & step logic
    let bind_params_from_params: Vec<_> = spec
        .params
        .iter()
        .map(|p| {
            let n = &p.name;
            let loc = ident_with_prefix("__gdp_p_", &n.to_string(), n.span());
            p.ty.bind_local(&loc, quote!(params.#n))
        })
        .collect();
    let bind_params_from_self: Vec<_> = spec
        .params
        .iter()
        .map(|p| {
            let n = &p.name;
            let loc = ident_with_prefix("__gdp_p_", &n.to_string(), n.span());
            p.ty.bind_local(&loc, quote!(self.params.#n))
        })
        .collect();
    let bind_inputs: Vec<_> = spec
        .inputs
        .iter()
        .map(|i| {
            let n = &i.name;
            let loc = ident_with_prefix("__gdp_i_", &n.to_string(), n.span());
            i.ty.bind_local(&loc, quote!(input.#n))
        })
        .collect();
    let bind_state: Vec<_> = spec
        .state
        .iter()
        .map(|s| {
            let n = &s.name;
            let loc = ident_with_prefix("__gdp_s_", &n.to_string(), n.span());
            s.ty.bind_local(&loc, quote!(self.state.#n))
        })
        .collect();
    let bind_maps: Vec<_> = spec
        .maps
        .iter()
        .map(|m| {
            let n = &m.name;
            let m_loc = ident_with_prefix("__gdp_m_", &n.to_string(), n.span());
            let mdef_loc = ident_with_prefix("__gdp_mdef_", &n.to_string(), n.span());
            let dv = m.default_val;
            quote! {
                let #m_loc: &::std::collections::BTreeMap<u64, u64> = &self.state.#n;
                let #mdef_loc: u64 = #dv;
            }
        })
        .collect();

    let param_bound_checks: Vec<_> = spec
        .params
        .iter()
        .filter_map(|p| {
            let n = &p.name;
            p.ty.runtime_check_stmt(quote!(params.#n), &n.to_string())
        })
        .collect();
    let pre_checks: Vec<_> = spec
        .pre
        .iter()
        .map(|c| {
            let b = emit_rust_bool(c, &scope, ContextKind::Pre, &[]);
            quote! {
                if !(#b) {
                    return ::core::result::Result::Err(::std::string::String::from("precondition failed"));
                }
            }
        })
        .collect();
    let state_inits: Vec<_> = spec
        .state
        .iter()
        .map(|s| {
            let n = &s.name;
            let val = emit_rust_typed(&s.init, &s.ty, &scope, ContextKind::Init, &[], &n.to_string(), true);
            quote!(#n: #val)
        })
        .collect();
    let map_inits: Vec<_> = spec
        .maps
        .iter()
        .map(|m| {
            let n = &m.name;
            quote!(#n: ::std::collections::BTreeMap::new())
        })
        .collect();

    let input_bound_checks: Vec<_> = spec
        .inputs
        .iter()
        .filter_map(|i| {
            let n = &i.name;
            i.ty.runtime_check_stmt(quote!(input.#n), &n.to_string())
        })
        .collect();
    let assume_checks: Vec<_> = spec
        .assume
        .iter()
        .map(|c| {
            let b = emit_rust_bool(c, &scope, ContextKind::Assume, &[]);
            quote! {
                if !(#b) {
                    return ::core::result::Result::Err(::std::string::String::from("input assumption failed"));
                }
            }
        })
        .collect();

    // Compute `on{i}` and `take{i}` in both Native Rust and Symbolic IR
    let mut rust_on_stmts = Vec::new();
    let mut rust_take_stmts = Vec::new();
    let mut ir_on_flags = Vec::new();
    let mut ir_take_flags = Vec::new();

    for (i, tr) in placed.iter().enumerate() {
        let on_var = Ident::new(&format!("__gdp_on_{i}"), Span::call_site());
        let on_name = format!("on{i}");
        let mut rust_parts = Vec::new();
        let mut ir_parts = Vec::new();

        if let Some(ev_idx) = tr.event_idx {
            let ev_loc = ident_with_prefix("__gdp_i_", "event", Span::call_site());
            rust_parts.push(quote!((#ev_loc == #ev_idx)));
            ir_parts.push(quote!(#ir::C::eq(#ir::E::var("event"), #ir::E::konst(#ev_idx))));
        }

        let phase_loc = ident_with_prefix("__gdp_s_", "phase", Span::call_site());
        let src_leaves = &tr.source_leaves;
        rust_parts.push(quote!(::core::matches!(#phase_loc, #(#src_leaves)|*)));
        ir_parts.push(emit_ir_phase_membership(ir, "phase", src_leaves));

        if let Some(g) = &tr.guard {
            rust_parts.push(emit_rust_bool(g, &scope, ContextKind::Step, &[]));
            ir_parts.push(emit_ir_c(ir, g, &scope, ContextKind::Step, &[]));
        }

        rust_on_stmts.push(quote!(let #on_var: bool = #((#rust_parts))&&*;));
        let ir_on_cond = if ir_parts.len() == 1 {
            ir_parts.into_iter().next().unwrap()
        } else {
            quote!(#ir::C::and(::std::vec![#(#ir_parts),*]))
        };
        ir_on_flags.push(quote! {
            __flags.insert(::std::string::String::from(#on_name), #ir_on_cond);
        });

        // `take{i}`: `on{i}` and no earlier overlapping transition `j < i` is enabled
        let take_var = Ident::new(&format!("__gdp_take_{i}"), Span::call_site());
        let take_name = format!("take{i}");
        let mut rust_blockers = vec![quote!(#on_var)];
        let mut ir_blockers = vec![quote!(#ir::C::flag(#on_name))];

        for (j, prev) in placed[..i].iter().enumerate() {
            if prev.event_idx != tr.event_idx {
                continue;
            }
            let overlaps = prev
                .source_leaves
                .iter()
                .any(|l| tr.source_leaves.contains(l));
            if overlaps {
                let prev_on_var = Ident::new(&format!("__gdp_on_{j}"), Span::call_site());
                let prev_on_name = format!("on{j}");
                rust_blockers.push(quote!(!#prev_on_var));
                ir_blockers.push(quote!(#ir::C::not(#ir::C::flag(#prev_on_name))));
            }
        }

        rust_take_stmts.push(quote!(let #take_var: bool = #((#rust_blockers))&&*;));
        let ir_take_cond = if ir_blockers.len() == 1 {
            ir_blockers.into_iter().next().unwrap()
        } else {
            quote!(#ir::C::and(::std::vec![#(#ir_blockers),*]))
        };
        ir_take_flags.push(quote! {
            __flags.insert(::std::string::String::from(#take_name), #ir_take_cond);
        });
    }

    // Native simultaneous phase + extended state + map updates
    let mut rust_step_compute = Vec::new();
    let mut rust_step_commit = Vec::new();

    // Next phase (native Rust)
    let mut rust_next_phase = quote!(self.state.phase);
    let mut ir_next_phase = quote!(#ir::E::var("phase"));
    for (i, tr) in placed.iter().enumerate().rev() {
        if let Some(target_idx) = tr.target_leaf {
            let take_var = Ident::new(&format!("__gdp_take_{i}"), Span::call_site());
            let take_name = format!("take{i}");
            let target_variant = &flat.leaves[target_idx as usize].variant_ident;
            rust_next_phase = quote!(if #take_var { #phase_enum_ty::#target_variant } else { #rust_next_phase });
            ir_next_phase = quote!(#ir::E::ite(#ir::C::flag(#take_name), #ir::E::konst(#target_idx), #ir_next_phase));
        }
    }
    let has_phase_change = placed.iter().any(|t| t.target_leaf.is_some());
    if has_phase_change {
        rust_step_compute.push(quote!(let __gdp_next_phase = #rust_next_phase;));
        rust_step_commit.push(quote!(self.state.phase = __gdp_next_phase;));
    }

    // Extended scalar state updates (native Rust + IR)
    let mut ir_step_state_entries = Vec::new();
    if has_phase_change {
        ir_step_state_entries.push(quote! {
            __step_state.insert(::std::string::String::from("phase"), #ir_next_phase);
        });
    }

    for s in &spec.state {
        let sname = s.name.to_string();
        let writers: Vec<(usize, &Expr)> = placed
            .iter()
            .enumerate()
            .filter_map(|(i, tr)| {
                tr.stmts.iter().find_map(|st| match st {
                    StepStmt::Scalar { target, value } if target == &s.name => Some((i, value)),
                    _ => None,
                })
            })
            .collect();
        if writers.is_empty() {
            continue;
        }

        // Native Rust nested if-else
        let target_ident = &s.name;
        let tmp_next = ident_with_prefix("__gdp_next_", &sname, s.name.span());
        let mut rust_acc = quote!(self.state.#target_ident.clone());
        for &(i, val_expr) in writers.iter().rev() {
            let take_var = Ident::new(&format!("__gdp_take_{i}"), Span::call_site());
            let v_rust = emit_rust_typed(
                val_expr,
                &s.ty,
                &scope,
                ContextKind::Step,
                &[],
                &sname,
                true,
            );
            rust_acc = quote!(if #take_var { #v_rust } else { #rust_acc });
        }
        rust_step_compute.push(quote!(let #tmp_next = #rust_acc;));
        rust_step_commit.push(quote!(self.state.#target_ident = #tmp_next;));

        // IR nested E::ite
        match &s.ty {
            FieldType::OptionNat => {
                let some_name = format!("{sname}$some");
                let mut p_acc = quote!(#ir::E::var(#some_name));
                let mut v_acc = quote!(#ir::E::var(#sname));
                for &(i, val_expr) in writers.iter().rev() {
                    let take_name = format!("take{i}");
                    let (p_ir, v_ir) = emit_ir_opt(ir, val_expr, &scope, ContextKind::Step, &[]);
                    p_acc = quote!(#ir::E::ite(#ir::C::flag(#take_name), #p_ir, #p_acc));
                    v_acc = quote!(#ir::E::ite(#ir::C::flag(#take_name), #v_ir, #v_acc));
                }
                ir_step_state_entries.push(quote! {
                    __step_state.insert(::std::string::String::from(#some_name), #p_acc);
                    __step_state.insert(::std::string::String::from(#sname), #v_acc);
                });
            }
            FieldType::Int | FieldType::Decimal(_) => {
                let neg_name = format!("{sname}$neg");
                let mut p_acc = quote!(#ir::E::var(#sname));
                let mut n_acc = quote!(#ir::E::var(#neg_name));
                for &(i, val_expr) in writers.iter().rev() {
                    let take_name = format!("take{i}");
                    let (p_ir, n_ir) = emit_ir_int(ir, val_expr, &scope, ContextKind::Step, &[]);
                    p_acc = quote!(#ir::E::ite(#ir::C::flag(#take_name), #p_ir, #p_acc));
                    n_acc = quote!(#ir::E::ite(#ir::C::flag(#take_name), #n_ir, #n_acc));
                }
                ir_step_state_entries.push(quote! {
                    let __pos = #p_acc;
                    let __neg = #n_acc;
                    __step_state.insert(::std::string::String::from(#sname), #ir::E::sub(__pos.clone(), __neg.clone()));
                    __step_state.insert(::std::string::String::from(#neg_name), #ir::E::sub(__neg, __pos));
                });
            }
            FieldType::Variant(_) => {
                let tag_name = format!("{sname}$tag");
                let val_name = format!("{sname}$val");
                let mut t_acc = quote!(#ir::E::var(#tag_name));
                let mut v_acc = quote!(#ir::E::var(#val_name));
                for &(i, val_expr) in writers.iter().rev() {
                    let take_name = format!("take{i}");
                    let (t_ir, v_ir) = emit_ir_variant(ir, val_expr, &scope, ContextKind::Step, &[]);
                    t_acc = quote!(#ir::E::ite(#ir::C::flag(#take_name), #t_ir, #t_acc));
                    v_acc = quote!(#ir::E::ite(#ir::C::flag(#take_name), #v_ir, #v_acc));
                }
                ir_step_state_entries.push(quote! {
                    __step_state.insert(::std::string::String::from(#tag_name), #t_acc);
                    __step_state.insert(::std::string::String::from(#val_name), #v_acc);
                });
            }
            _ => {
                let mut e_acc = quote!(#ir::E::var(#sname));
                for &(i, val_expr) in writers.iter().rev() {
                    let take_name = format!("take{i}");
                    let e_ir = emit_ir_e(ir, val_expr, &scope, ContextKind::Step, &[]);
                    e_acc = quote!(#ir::E::ite(#ir::C::flag(#take_name), #e_ir, #e_acc));
                }
                ir_step_state_entries.push(quote! {
                    __step_state.insert(::std::string::String::from(#sname), #e_acc);
                });
            }
        }
    }

    // Map updates across transitions
    let mut ir_step_map_entries = Vec::new();
    for m in &spec.maps {
        let mname = m.name.to_string();
        let writers: Vec<(usize, &Expr, &Expr)> = placed
            .iter()
            .enumerate()
            .filter_map(|(i, tr)| {
                tr.stmts.iter().find_map(|st| match st {
                    StepStmt::MapPoint { map, key, value } if map == &m.name => {
                        Some((i, key, value))
                    }
                    _ => None,
                })
            })
            .collect();
        if writers.is_empty() {
            continue;
        }
        let m_ident = &m.name;
        let tmp_upd = ident_with_prefix("__gdp_mupd_", &mname, m.name.span());
        let mut rust_acc = quote!(::core::option::Option::<(u64, u64)>::None);
        for &(i, key_e, val_e) in writers.iter().rev() {
            let take_var = Ident::new(&format!("__gdp_take_{i}"), Span::call_site());
            let k_r = emit_rust_u64(key_e, &scope, ContextKind::Step, &[]);
            let v_r = emit_rust_u64(val_e, &scope, ContextKind::Step, &[]);
            rust_acc = quote!(if #take_var { ::core::option::Option::Some((#k_r, #v_r)) } else { #rust_acc });
        }
        rust_step_compute.push(quote!(let #tmp_upd = #rust_acc;));
        rust_step_commit.push(quote! {
            if let ::core::option::Option::Some((__k, __v)) = #tmp_upd {
                self.state.#m_ident.insert(__k, __v);
            }
        });

        let key_ir = if writers.len() == 1 {
            emit_ir_e(ir, writers[0].1, &scope, ContextKind::Step, &[])
        } else {
            let mut acc = quote!(#ir::E::konst(0u64));
            for &(i, key_e, _) in writers.iter().rev() {
                let take_name = format!("take{i}");
                let k_ir = emit_ir_e(ir, key_e, &scope, ContextKind::Step, &[]);
                acc = quote!(#ir::E::ite(#ir::C::flag(#take_name), #k_ir, #acc));
            }
            acc
        };
        let mut val_ir = quote!(#ir::E::get(#mname, #key_ir));
        for &(i, _, val_e) in writers.iter().rev() {
            let take_name = format!("take{i}");
            let v_ir = emit_ir_e(ir, val_e, &scope, ContextKind::Step, &[]);
            val_ir = quote!(#ir::E::ite(#ir::C::flag(#take_name), #v_ir, #val_ir));
        }
        ir_step_map_entries.push(quote! {
            __step_maps.insert(
                ::std::string::String::from(#mname),
                #ir::MapUpdate::Point { key: #key_ir, value: #val_ir },
            );
        });
    }

    // Step method signature (evented vs eventless)
    let step_method = if has_events {
        let ev_loc = ident_with_prefix("__gdp_i_", "event", Span::call_site());
        quote! {
            #[allow(unused_variables, unused_parens)]
            pub fn step(
                &mut self,
                event: #event_enum_ty,
                input: #input_ty,
            ) -> ::core::result::Result<(), ::std::string::String> {
                #(#input_bound_checks)*
                let #ev_loc: u64 = event.as_u64();
                #(#bind_params_from_self)*
                #(#bind_inputs)*
                let __gdp_s_phase: u64 = self.state.phase.as_u64();
                #(#bind_state)*
                #(#bind_maps)*
                #(#assume_checks)*
                #(#rust_on_stmts)*
                #(#rust_take_stmts)*
                #(#rust_step_compute)*
                #(#rust_step_commit)*
                ::core::result::Result::Ok(())
            }

            pub fn request_for(event: #event_enum_ty, input: &#input_ty) -> #ir::Request {
                let mut __req = input.to_request();
                __req.scalars.insert(::std::string::String::from("event"), event.as_u64());
                __req
            }
        }
    } else {
        quote! {
            #[allow(unused_variables, unused_parens)]
            pub fn step(
                &mut self,
                input: #input_ty,
            ) -> ::core::result::Result<(), ::std::string::String> {
                #(#input_bound_checks)*
                #(#bind_params_from_self)*
                #(#bind_inputs)*
                let __gdp_s_phase: u64 = self.state.phase.as_u64();
                #(#bind_state)*
                #(#bind_maps)*
                #(#assume_checks)*
                #(#rust_on_stmts)*
                #(#rust_take_stmts)*
                #(#rust_step_compute)*
                #(#rust_step_commit)*
                ::core::result::Result::Ok(())
            }
        }
    };

    // Symbolic IR `machine()`, `laws()`, `step_laws()`
    let chart_name_str = name.to_string();
    let ir_param_names: Vec<String> = spec
        .params
        .iter()
        .flat_map(|p| p.ty.ir_var_names(&p.name.to_string()))
        .collect();
    let mut ir_input_names: Vec<String> = Vec::new();
    if has_events {
        ir_input_names.push("event".to_string());
    }
    ir_input_names.extend(
        spec.inputs
            .iter()
            .flat_map(|i| i.ty.ir_var_names(&i.name.to_string())),
    );

    let mut ir_state_inits = vec![quote! {
        __m.state.insert(::std::string::String::from("phase"), #ir::E::konst(#initial_leaf));
    }];
    for s in &spec.state {
        let sname = s.name.to_string();
        match &s.ty {
            FieldType::OptionNat => {
                let (p_ir, v_ir) = emit_ir_opt(ir, &s.init, &scope, ContextKind::Init, &[]);
                let some_name = format!("{sname}$some");
                ir_state_inits.push(quote! {
                    __m.state.insert(::std::string::String::from(#some_name), #p_ir);
                    __m.state.insert(::std::string::String::from(#sname), #v_ir);
                });
            }
            FieldType::Int | FieldType::Decimal(_) => {
                let (p_ir, n_ir) = emit_ir_int(ir, &s.init, &scope, ContextKind::Init, &[]);
                let neg_name = format!("{sname}$neg");
                ir_state_inits.push(quote! {
                    let __pos = #p_ir;
                    let __neg = #n_ir;
                    __m.state.insert(::std::string::String::from(#sname), #ir::E::sub(__pos.clone(), __neg.clone()));
                    __m.state.insert(::std::string::String::from(#neg_name), #ir::E::sub(__neg, __pos));
                });
            }
            FieldType::Variant(_) => {
                let (t_ir, v_ir) = emit_ir_variant(ir, &s.init, &scope, ContextKind::Init, &[]);
                let tag_name = format!("{sname}$tag");
                let val_name = format!("{sname}$val");
                ir_state_inits.push(quote! {
                    __m.state.insert(::std::string::String::from(#tag_name), #t_ir);
                    __m.state.insert(::std::string::String::from(#val_name), #v_ir);
                });
            }
            _ => {
                let e_ir = emit_ir_e(ir, &s.init, &scope, ContextKind::Init, &[]);
                ir_state_inits.push(quote! {
                    __m.state.insert(::std::string::String::from(#sname), #e_ir);
                });
            }
        }
    }

    let ir_maps_stmt = if spec.maps.is_empty() {
        TokenStream::new()
    } else {
        let entries: Vec<_> = spec
            .maps
            .iter()
            .map(|m| {
                let ns = m.name.to_string();
                let dv = m.default_val;
                quote!(__maps.insert(::std::string::String::from(#ns), #dv);)
            })
            .collect();
        quote! {
            let __maps = __m.maps.get_or_insert_with(::core::default::Default::default);
            #(#entries)*
        }
    };

    let mut pre_conds: Vec<TokenStream> = spec
        .params
        .iter()
        .filter_map(|p| p.ty.ir_bound_cond(ir, &p.name.to_string()))
        .collect();
    for c in &spec.pre {
        pre_conds.push(emit_ir_c(ir, c, &scope, ContextKind::Pre, &[]));
    }
    let ir_pre_stmt = emit_optional_conjunction(ir, &pre_conds, quote!(__m.pre));

    let mut assume_conds: Vec<TokenStream> = Vec::new();
    if has_events {
        assume_conds.push(quote!(#ir::C::lt(#ir::E::var("event"), #ir::E::konst(<#event_enum_ty>::COUNT))));
    }
    assume_conds.extend(
        spec.inputs
            .iter()
            .filter_map(|i| i.ty.ir_bound_cond(ir, &i.name.to_string())),
    );
    for c in &spec.assume {
        assume_conds.push(emit_ir_c(ir, c, &scope, ContextKind::Assume, &[]));
    }
    let ir_assume_stmt = emit_optional_conjunction(ir, &assume_conds, quote!(__m.assume));

    let ir_flags_stmt = if placed.is_empty() {
        TokenStream::new()
    } else {
        quote! {
            let __flags = __m.step.flags.get_or_insert_with(::core::default::Default::default);
            #(#ir_on_flags)*
            #(#ir_take_flags)*
        }
    };
    let ir_step_state_stmt = if ir_step_state_entries.is_empty() {
        TokenStream::new()
    } else {
        quote! {
            let __step_state = __m.step.state.get_or_insert_with(::core::default::Default::default);
            #(#ir_step_state_entries)*
        }
    };
    let ir_step_maps_stmt = if ir_step_map_entries.is_empty() {
        TokenStream::new()
    } else {
        quote! {
            let __step_maps = __m.step.maps.get_or_insert_with(::core::default::Default::default);
            #(#ir_step_map_entries)*
        }
    };

    let machine_ident = Ident::new("__m", Span::call_site());
    let ir_divisors_stmt = emit_divisors_for_machine(ir, &divisors, &machine_ident);

    // Laws & StepLaws
    let mut law_consts = Vec::new();
    let mut seen_consts = HashSet::new();
    let mut ir_laws = Vec::new();
    for law in &spec.laws {
        let upper = to_screaming_snake(&law.ident.to_string());
        let const_name = Ident::new(&format!("LAW_{upper}"), law.ident.span());
        let desc = &law.desc;
        if seen_consts.insert(const_name.to_string()) {
            law_consts.push(quote!(pub const #const_name: &'static str = #desc;));
        }
        let holds_ir = emit_ir_c(ir, &law.body, &scope, ContextKind::Law, &law.forall);
        ir_laws.push(emit_ir_law(ir, desc, &law.forall, holds_ir));
    }

    let mut ir_step_laws = Vec::new();
    for sl in &spec.step_laws {
        let upper = to_screaming_snake(&sl.ident.to_string());
        let desc = &sl.desc;
        let step_const = Ident::new(&format!("STEP_LAW_{upper}"), sl.ident.span());
        law_consts.push(quote!(pub const #step_const: &'static str = #desc;));
        let alias = format!("LAW_{upper}");
        if seen_consts.insert(alias.clone()) {
            let alias_id = Ident::new(&alias, sl.ident.span());
            law_consts.push(quote!(pub const #alias_id: &'static str = #desc;));
        }
        let when_ir = match &sl.when {
            Some(w) => {
                let wc = emit_ir_c(ir, w, &scope, ContextKind::StepLawWhen, &sl.forall);
                quote!(::core::option::Option::Some(#ir::StepWhen::One(#wc)))
            }
            None => quote!(::core::option::Option::None),
        };
        let then_ir = emit_ir_c(ir, &sl.then, &scope, ContextKind::StepLawThen, &sl.forall);
        let (forall_tok, keys_tok) = emit_forall_fields(&sl.forall);
        ir_step_laws.push(quote! {
            #ir::StepLaw {
                name: ::std::string::String::from(#desc),
                when: #when_ir,
                then: #then_ir,
                forall: #forall_tok,
                keys: #keys_tok,
                steps: ::core::option::Option::None,
            }
        });
    }

    Ok(quote! {
        #phase_enum_def
        #event_enum_def

        #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
        #vis struct #params_ty {
            #(#param_fields,)*
        }

        impl #params_ty {
            pub fn to_env(&self) -> #ir::Env {
                let mut #env_ident = #ir::Env::new();
                #(#param_to_env)*
                #env_ident
            }
        }

        #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
        #vis struct #input_ty {
            #(#input_fields,)*
        }

        impl #input_ty {
            pub fn to_request(&self) -> #ir::Request {
                let mut #req_scalars_ident = ::std::collections::BTreeMap::<::std::string::String, u64>::new();
                #(#input_to_req)*
                #ir::Request {
                    scalars: #req_scalars_ident,
                    maps: ::std::collections::BTreeMap::new(),
                }
            }
        }

        #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
        #vis struct #state_ty {
            pub phase: #phase_enum_ty,
            #(#state_scalar_fields,)*
            #(#state_map_fields,)*
        }

        impl #state_ty {
            pub fn to_ir_state(&self) -> #ir::State {
                let mut __st = #ir::State::default();
                {
                    let #st_scalars_ident = &mut __st.scalars;
                    #st_scalars_ident.insert(::std::string::String::from("phase"), self.phase.as_u64());
                    #(#state_to_ir_scalars)*
                }
                #(#state_to_ir_maps)*
                __st
            }
        }

        #(#attrs)*
        #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
        #vis struct #name {
            params: #params_ty,
            state: #state_ty,
        }

        impl #name {
            #(#law_consts)*

            #[allow(unused_variables, unused_parens)]
            pub fn new(params: #params_ty) -> ::core::result::Result<Self, ::std::string::String> {
                #(#param_bound_checks)*
                #(#bind_params_from_params)*
                #(#pre_checks)*
                let state = #state_ty {
                    phase: #phase_enum_ty::#initial_variant,
                    #(#state_inits,)*
                    #(#map_inits,)*
                };
                ::core::result::Result::Ok(Self { params, state })
            }

            #[inline]
            pub fn phase(&self) -> #phase_enum_ty {
                self.state.phase
            }

            #[inline]
            pub fn state(&self) -> &#state_ty {
                &self.state
            }

            #[inline]
            pub fn params(&self) -> &#params_ty {
                &self.params
            }

            pub fn to_ir_state(&self) -> #ir::State {
                self.state.to_ir_state()
            }

            #step_method

            pub fn machine() -> #ir::Machine {
                let mut #machine_ident = #ir::Machine {
                    name: ::std::string::String::from(#chart_name_str),
                    params: ::std::vec![#(::std::string::String::from(#ir_param_names)),*],
                    inputs: ::std::vec![#(::std::string::String::from(#ir_input_names)),*],
                    ..#ir::Machine::default()
                };
                #(#ir_state_inits)*
                #ir_maps_stmt
                #ir_pre_stmt
                #ir_assume_stmt
                #ir_flags_stmt
                #ir_step_state_stmt
                #ir_step_maps_stmt
                #ir_divisors_stmt
                #machine_ident
            }

            pub fn laws() -> ::std::vec::Vec<#ir::Law> {
                ::std::vec![#(#ir_laws),*]
            }

            pub fn step_laws() -> ::std::vec::Vec<#ir::StepLaw> {
                ::std::vec![#(#ir_step_laws),*]
            }
        }
    })
}
