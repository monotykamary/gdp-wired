use crate::expr::{
    emit_ir_c, emit_ir_e, emit_ir_int, emit_ir_opt, emit_ir_variant, emit_rust_bool, emit_rust_i64,
    emit_rust_opt, emit_rust_u64, emit_rust_variant, validate_expr, ContextKind, Expr, Scope,
    ValKind,
};
use crate::types::{parse_field_decls, parse_map_decls, FieldDecl, FieldType, MapDecl};
use crate::util::{
    default_ir_crate, emit_divisors_for_machine, ident_with_prefix, ident_with_suffix,
    parse_crate_clause, parse_leading_attrs_and_crate, to_pascal_case, to_screaming_snake,
};
use proc_macro2::{Span, TokenStream};
use quote::quote;
use std::collections::{BTreeSet, HashMap, HashSet};
use syn::parse::ParseStream;
use syn::{
    braced, bracketed, parenthesized, Attribute, Error, Ident, LitStr, Path, Result, Token,
    Visibility,
};

pub struct StateDecl {
    pub name: Ident,
    pub ty: FieldType,
    pub init: Expr,
}

pub struct FlagDecl {
    pub name: Ident,
    pub cond: Expr,
}

pub enum StepStmt {
    Scalar {
        target: Ident,
        value: Expr,
    },
    MapPoint {
        map: Ident,
        key: Expr,
        value: Expr,
    },
    MapEach {
        map: Ident,
        key_var: Ident,
        value: Expr,
    },
}

pub struct LawDecl {
    pub ident: Ident,
    pub desc: String,
    pub forall: Vec<Ident>,
    pub body: Expr,
}

pub struct StepLawDecl {
    pub ident: Ident,
    pub desc: String,
    pub forall: Vec<Ident>,
    pub when: Option<Expr>,
    pub then: Expr,
}

pub struct RuleSpec {
    pub attrs: Vec<Attribute>,
    pub ir_crate: Path,
    pub vis: Visibility,
    pub name: Ident,
    pub params: Vec<FieldDecl>,
    pub inputs: Vec<FieldDecl>,
    pub state: Vec<StateDecl>,
    pub maps: Vec<MapDecl>,
    pub pre: Vec<Expr>,
    pub assume: Vec<Expr>,
    pub flags: Vec<FlagDecl>,
    pub step: Vec<StepStmt>,
    pub laws: Vec<LawDecl>,
    pub step_laws: Vec<StepLawDecl>,
}

/// Parse one or more condition expressions separated by `;` (or `,`).
pub fn parse_cond_list(input: ParseStream<'_>) -> Result<Vec<Expr>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        out.push(Expr::parse(input)?);
        if input.peek(Token![;]) {
            let _: Token![;] = input.parse()?;
        } else if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        } else if !input.is_empty() {
            return Err(Error::new(
                input.span(),
                "expected `;` or `,` between conditions",
            ));
        }
    }
    Ok(out)
}

/// Parse `state { s: Nat = 0, ... }`.
pub fn parse_state_decls(input: ParseStream<'_>) -> Result<Vec<StateDecl>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        let name: Ident = input.parse()?;
        let _: Token![:] = input.parse()?;
        let ty = FieldType::parse(input)?;
        let _: Token![=] = input.parse()?;
        let init = Expr::parse(input)?;
        out.push(StateDecl { name, ty, init });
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
    Ok(out)
}

/// Parse `flags { admit = s < b; ... }`.
fn parse_flag_decls(input: ParseStream<'_>) -> Result<Vec<FlagDecl>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        let name: Ident = input.parse()?;
        let _: Token![=] = input.parse()?;
        let cond = Expr::parse(input)?;
        out.push(FlagDecl { name, cond });
        if input.peek(Token![;]) {
            let _: Token![;] = input.parse()?;
        } else if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        } else if !input.is_empty() {
            return Err(Error::new(
                input.span(),
                "expected `;` or `,` after flag definition",
            ));
        }
    }
    Ok(out)
}

/// Parse `step { s = ...; used[k] = ...; used[each k] = ...; }`.
pub fn parse_step_stmts(input: ParseStream<'_>) -> Result<Vec<StepStmt>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        if input.peek(Token![for]) {
            // `for k { map[k] = expr; }`
            let _: Token![for] = input.parse()?;
            let key_var: Ident = input.parse()?;
            let body_buf;
            let _brace = braced!(body_buf in input);
            let map: Ident = body_buf.parse()?;
            let idx_buf;
            let _brack = bracketed!(idx_buf in body_buf);
            let idx_ident: Ident = idx_buf.parse()?;
            if idx_ident != key_var {
                return Err(Error::new(
                    idx_ident.span(),
                    format!("expected loop key `{key_var}` inside `{map}[{key_var}]`"),
                ));
            }
            if !idx_buf.is_empty() {
                return Err(Error::new(
                    idx_buf.span(),
                    "unexpected tokens inside map index",
                ));
            }
            let _: Token![=] = body_buf.parse()?;
            let value = Expr::parse(&body_buf)?;
            if body_buf.peek(Token![;]) {
                let _: Token![;] = body_buf.parse()?;
            }
            if !body_buf.is_empty() {
                return Err(Error::new(
                    body_buf.span(),
                    "expected a single map assignment inside `for` block",
                ));
            }
            out.push(StepStmt::MapEach {
                map,
                key_var,
                value,
            });
            if input.peek(Token![;]) {
                let _: Token![;] = input.parse()?;
            }
            continue;
        }

        let target: Ident = input.parse()?;
        if input.peek(syn::token::Bracket) {
            let idx_buf;
            let _brack = bracketed!(idx_buf in input);
            // Support `map[each k] = expr` as well as `map[key_expr] = expr`
            let is_each = if idx_buf.peek(Ident) {
                let fork = idx_buf.fork();
                let first: Ident = fork.parse()?;
                first == "each" && fork.peek(Ident)
            } else {
                false
            };
            if is_each {
                let _each_kw: Ident = idx_buf.parse()?;
                let key_var: Ident = idx_buf.parse()?;
                if !idx_buf.is_empty() {
                    return Err(Error::new(
                        idx_buf.span(),
                        "unexpected tokens after `each <key>`",
                    ));
                }
                let _: Token![=] = input.parse()?;
                let value = Expr::parse(input)?;
                out.push(StepStmt::MapEach {
                    map: target,
                    key_var,
                    value,
                });
            } else {
                let key = Expr::parse(&idx_buf)?;
                if !idx_buf.is_empty() {
                    return Err(Error::new(
                        idx_buf.span(),
                        "unexpected trailing tokens in map index",
                    ));
                }
                let _: Token![=] = input.parse()?;
                let value = Expr::parse(input)?;
                out.push(StepStmt::MapPoint {
                    map: target,
                    key,
                    value,
                });
            }
        } else {
            let _: Token![=] = input.parse()?;
            let value = Expr::parse(input)?;
            out.push(StepStmt::Scalar { target, value });
        }

        if input.peek(Token![;]) {
            let _: Token![;] = input.parse()?;
        } else if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        } else if !input.is_empty() {
            return Err(Error::new(
                input.span(),
                "expected `;` after step assignment",
            ));
        }
    }
    Ok(out)
}

/// Parse `forall k1, k2` or `forall |k1, k2|` header clause.
pub fn parse_optional_forall_header(input: ParseStream<'_>) -> Result<Vec<Ident>> {
    if !input.peek(Ident) {
        return Ok(Vec::new());
    }
    let fork = input.fork();
    let kw: Ident = fork.parse()?;
    if kw != "forall" {
        return Ok(Vec::new());
    }
    let _kw: Ident = input.parse()?;
    let mut keys = Vec::new();
    let has_pipes = input.peek(Token![|]);
    if has_pipes {
        let _: Token![|] = input.parse()?;
    }
    while input.peek(Ident) {
        keys.push(input.parse()?);
        if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        } else {
            break;
        }
    }
    if has_pipes {
        let _: Token![|] = input.parse()?;
    }
    if keys.is_empty() {
        return Err(Error::new(
            kw.span(),
            "`forall` requires at least one bound variable identifier",
        ));
    }
    Ok(keys)
}

/// Parse `law <ident>[("description")] [forall k...] { cond }`.
pub fn parse_law_decl(input: ParseStream<'_>) -> Result<LawDecl> {
    let ident: Ident = input.parse()?;
    let desc = if input.peek(syn::token::Paren) {
        let desc_buf;
        let _paren = parenthesized!(desc_buf in input);
        let lit: LitStr = desc_buf.parse()?;
        if !desc_buf.is_empty() {
            return Err(Error::new(
                desc_buf.span(),
                "expected a single string description inside `law name(\"...\")`",
            ));
        }
        lit.value()
    } else {
        ident.to_string()
    };
    let mut forall = parse_optional_forall_header(input)?;
    let body_buf;
    let _brace = braced!(body_buf in input);
    let mut body = Expr::parse(&body_buf)?;
    if body_buf.peek(Token![;]) {
        let _: Token![;] = body_buf.parse()?;
    }
    if !body_buf.is_empty() {
        return Err(Error::new(
            body_buf.span(),
            "unexpected trailing tokens in `law` body",
        ));
    }
    // Lift top-level `forall |k| body` into `Law::forall` when no header `forall` was provided.
    if forall.is_empty() {
        if let Expr::Forall {
            keys,
            body: inner,
            ..
        } = body
        {
            forall = keys;
            body = *inner;
        }
    }
    Ok(LawDecl {
        ident,
        desc,
        forall,
        body,
    })
}

/// Parse `step_law <ident>[("description")] [forall k...] { [when { cond }] then { cond } }`.
pub fn parse_step_law_decl(input: ParseStream<'_>) -> Result<StepLawDecl> {
    let ident: Ident = input.parse()?;
    let desc = if input.peek(syn::token::Paren) {
        let desc_buf;
        let _paren = parenthesized!(desc_buf in input);
        let lit: LitStr = desc_buf.parse()?;
        if !desc_buf.is_empty() {
            return Err(Error::new(
                desc_buf.span(),
                "expected a single string description inside `step_law name(\"...\")`",
            ));
        }
        lit.value()
    } else {
        ident.to_string()
    };
    let mut forall = parse_optional_forall_header(input)?;
    let body_buf;
    let _brace = braced!(body_buf in input);

    let (when, mut then) = if peek_ident_brace(&body_buf, "when") {
        let _when_kw: Ident = body_buf.parse()?;
        let wbuf;
        let _wbrace = braced!(wbuf in body_buf);
        let wexpr = Expr::parse(&wbuf)?;
        if wbuf.peek(Token![;]) {
            let _: Token![;] = wbuf.parse()?;
        }
        if !wbuf.is_empty() {
            return Err(Error::new(
                wbuf.span(),
                "unexpected trailing tokens in `when` clause",
            ));
        }
        if body_buf.peek(Token![;]) {
            let _: Token![;] = body_buf.parse()?;
        } else if body_buf.peek(Token![,]) {
            let _: Token![,] = body_buf.parse()?;
        }
        let then_kw: Ident = body_buf.parse()?;
        if then_kw != "then" {
            return Err(Error::new(
                then_kw.span(),
                "expected `then { ... }` after `when { ... }` in `step_law`",
            ));
        }
        let tbuf;
        let _tbrace = braced!(tbuf in body_buf);
        let texpr = Expr::parse(&tbuf)?;
        if tbuf.peek(Token![;]) {
            let _: Token![;] = tbuf.parse()?;
        }
        if !tbuf.is_empty() {
            return Err(Error::new(
                tbuf.span(),
                "unexpected trailing tokens in `then` clause",
            ));
        }
        (Some(wexpr), texpr)
    } else if peek_ident_brace(&body_buf, "then") {
        let _then_kw: Ident = body_buf.parse()?;
        let tbuf;
        let _tbrace = braced!(tbuf in body_buf);
        let texpr = Expr::parse(&tbuf)?;
        if tbuf.peek(Token![;]) {
            let _: Token![;] = tbuf.parse()?;
        }
        if !tbuf.is_empty() {
            return Err(Error::new(
                tbuf.span(),
                "unexpected trailing tokens in `then` clause",
            ));
        }
        (None, texpr)
    } else {
        let texpr = Expr::parse(&body_buf)?;
        (None, texpr)
    };

    if body_buf.peek(Token![;]) {
        let _: Token![;] = body_buf.parse()?;
    }
    if !body_buf.is_empty() {
        return Err(Error::new(
            body_buf.span(),
            "unexpected trailing tokens in `step_law` body",
        ));
    }

    if forall.is_empty() {
        if let Expr::Forall {
            keys,
            body: inner,
            ..
        } = then
        {
            forall = keys;
            then = *inner;
        }
    }

    Ok(StepLawDecl {
        ident,
        desc,
        forall,
        when,
        then,
    })
}

fn peek_ident_brace(input: ParseStream<'_>, expected: &str) -> bool {
    if !input.peek(Ident) {
        return false;
    }
    let fork = input.fork();
    if let Ok(id) = fork.parse::<Ident>() {
        id == expected && fork.peek(syn::token::Brace)
    } else {
        false
    }
}

fn parse_rule_spec(input: ParseStream<'_>) -> Result<RuleSpec> {
    let (attrs, mut ir_crate) = parse_leading_attrs_and_crate(input)?;
    let vis: Visibility = input.parse()?;
    let rule_kw: Ident = input.parse()?;
    if rule_kw != "rule" {
        return Err(Error::new(
            rule_kw.span(),
            format!("expected `rule` keyword, found `{rule_kw}`"),
        ));
    }
    let name: Ident = input.parse()?;

    let body;
    let _brace = braced!(body in input);
    if !input.is_empty() {
        return Err(Error::new(
            input.span(),
            "unexpected trailing tokens after `gdp_rule!` body",
        ));
    }

    let mut params = Vec::new();
    let mut inputs = Vec::new();
    let mut state = Vec::new();
    let mut maps = Vec::new();
    let mut pre = Vec::new();
    let mut assume = Vec::new();
    let mut flags = Vec::new();
    let mut step = Vec::new();
    let mut laws = Vec::new();
    let mut step_laws = Vec::new();

    while !body.is_empty() {
        if body.peek(Token![crate]) && body.peek2(Token![=]) {
            ir_crate = Some(parse_crate_clause(&body)?);
            continue;
        }
        let kw: Ident = body.parse()?;
        match kw.to_string().as_str() {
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
            "flags" => {
                let inner;
                let _b = braced!(inner in body);
                flags.extend(parse_flag_decls(&inner)?);
            }
            "step" => {
                let inner;
                let _b = braced!(inner in body);
                step.extend(parse_step_stmts(&inner)?);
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
                        "unknown section `{other}` in `gdp_rule!`; expected one of `params`, `inputs`, `state`, `maps`, `pre`, `assume`, `flags`, `step`, `law`, `step_law`, or `crate = ...`"
                    ),
                ));
            }
        }
    }

    Ok(RuleSpec {
        attrs,
        ir_crate: ir_crate.unwrap_or_else(default_ir_crate),
        vis,
        name,
        params,
        inputs,
        state,
        maps,
        pre,
        assume,
        flags,
        step,
        laws,
        step_laws,
    })
}

pub fn expand_gdp_rule(input: TokenStream) -> Result<TokenStream> {
    let spec: RuleSpec = syn::parse::Parser::parse2(parse_rule_spec, input)?;

    // 1. Validate unique identifiers across params, inputs, state, maps, flags
    let mut seen: HashMap<String, &'static str> = HashMap::new();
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
    for f in &spec.flags {
        insert_unique(&mut seen, &f.name, "flag")?;
    }

    // 2. Build Scope
    let mut scope = Scope::default();
    for p in &spec.params {
        scope.params.push((p.name.to_string(), p.ty.clone()));
    }
    for i in &spec.inputs {
        scope.inputs.push((i.name.to_string(), i.ty.clone()));
    }
    for s in &spec.state {
        scope.state.push((s.name.to_string(), s.ty.clone()));
    }
    for m in &spec.maps {
        scope.maps.push((m.name.to_string(), m.default_val));
    }
    for f in &spec.flags {
        scope.flags.push(f.name.to_string());
    }

    for stmt in &spec.step {
        if let StepStmt::MapEach { map, .. } = stmt {
            scope.dynamic_map_defaults.insert(map.to_string());
        }
    }

    // 3. Compile-time scope & type validation across EVERY section
    let mut divisors = BTreeSet::<u64>::new();

    for s in &spec.state {
        let kind = validate_expr(&s.init, &scope, ContextKind::Init, &[], &mut divisors)?;
        check_assigned_kind(&s.name, &s.ty, kind, s.init.span())?;
    }
    for c in &spec.pre {
        let kind = validate_expr(c, &scope, ContextKind::Pre, &[], &mut divisors)?;
        if kind != ValKind::Bool {
            return Err(Error::new(
                c.span(),
                "`pre` condition must be a boolean expression",
            ));
        }
    }
    for (idx, f) in spec.flags.iter().enumerate() {
        let kind = validate_expr(&f.cond, &scope, ContextKind::Flag(idx), &[], &mut divisors)?;
        if kind != ValKind::Bool {
            return Err(Error::new(
                f.cond.span(),
                format!("flag `{}` definition must be a boolean expression", f.name),
            ));
        }
    }
    for c in &spec.assume {
        let kind = validate_expr(c, &scope, ContextKind::Assume, &[], &mut divisors)?;
        if kind != ValKind::Bool {
            return Err(Error::new(
                c.span(),
                "`assume` condition must be a boolean expression",
            ));
        }
    }

    let mut assigned_scalars = HashSet::<String>::new();
    let mut assigned_maps = HashSet::<String>::new();
    for stmt in &spec.step {
        match stmt {
            StepStmt::Scalar { target, value } => {
                let tname = target.to_string();
                let Some(ty) = scope.find_state(&tname).cloned() else {
                    return Err(Error::new(
                        target.span(),
                        format!(
                            "`{tname}` is not a declared state variable (only state variables can be assigned in `step`)"
                        ),
                    ));
                };
                if !assigned_scalars.insert(tname.clone()) {
                    return Err(Error::new(
                        target.span(),
                        format!("duplicate assignment to state variable `{tname}` in `step`"),
                    ));
                }
                let kind = validate_expr(value, &scope, ContextKind::Step, &[], &mut divisors)?;
                check_assigned_kind(target, &ty, kind, value.span())?;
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
                        format!("duplicate update to map `{mname}` in `step`"),
                    ));
                }
                let kk = validate_expr(key, &scope, ContextKind::Step, &[], &mut divisors)?;
                if kk == ValKind::Opt {
                    return Err(Error::new(
                        key.span(),
                        "map key must be `Nat`, not `Option<Nat>`",
                    ));
                }
                let vk = validate_expr(value, &scope, ContextKind::Step, &[], &mut divisors)?;
                if vk == ValKind::Opt {
                    return Err(Error::new(
                        value.span(),
                        "map value must be `Nat`, not `Option<Nat>`",
                    ));
                }
            }
            StepStmt::MapEach {
                map,
                key_var,
                value,
            } => {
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
                        format!("duplicate update to map `{mname}` in `step`"),
                    ));
                }
                let vk = validate_expr(
                    value,
                    &scope,
                    ContextKind::Step,
                    std::slice::from_ref(key_var),
                    &mut divisors,
                )?;
                if vk == ValKind::Opt {
                    return Err(Error::new(
                        value.span(),
                        "map value must be `Nat`, not `Option<Nat>`",
                    ));
                }
            }
        }
    }

    for law in &spec.laws {
        let kind = validate_expr(
            &law.body,
            &scope,
            ContextKind::Law,
            &law.forall,
            &mut divisors,
        )?;
        if kind != ValKind::Bool {
            return Err(Error::new(
                law.body.span(),
                format!("law `{}` body must be a boolean condition", law.ident),
            ));
        }
    }

    for sl in &spec.step_laws {
        if let Some(w) = &sl.when {
            let wk = validate_expr(
                w,
                &scope,
                ContextKind::StepLawWhen,
                &sl.forall,
                &mut divisors,
            )?;
            if wk != ValKind::Bool {
                return Err(Error::new(
                    w.span(),
                    format!("step_law `{}` `when` clause must be a boolean condition", sl.ident),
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
                format!("step_law `{}` `then` clause must be a boolean condition", sl.ident),
            ));
        }
    }

    // 4. Generate code!
    let ir = &spec.ir_crate;
    let vis = &spec.vis;
    let attrs = &spec.attrs;
    let name = &spec.name;
    let params_ty = ident_with_suffix(name, "Params");
    let input_ty = ident_with_suffix(name, "Input");
    let state_ty = ident_with_suffix(name, "State");
    let flag_enum_ty = ident_with_suffix(name, "Flag");
    let flags_struct_ty = ident_with_suffix(name, "Flags");

    // Struct fields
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

    // Dynamic default fields on main struct (only for maps with MapUpdate::Each)
    let dyn_default_fields: Vec<_> = spec
        .maps
        .iter()
        .filter(|m| scope.dynamic_map_defaults.contains(&m.name.to_string()))
        .map(|m| {
            let f = ident_with_prefix("__gdp_dyn_def_", &m.name.to_string(), m.name.span());
            quote!(#f: u64)
        })
        .collect();
    let dyn_default_inits: Vec<_> = spec
        .maps
        .iter()
        .filter(|m| scope.dynamic_map_defaults.contains(&m.name.to_string()))
        .map(|m| {
            let f = ident_with_prefix("__gdp_dyn_def_", &m.name.to_string(), m.name.span());
            let dv = m.default_val;
            quote!(#f: #dv)
        })
        .collect();

    // Flag enum & flags struct
    let has_flags = !spec.flags.is_empty();
    let flag_defs = if has_flags {
        let variants: Vec<_> = spec
            .flags
            .iter()
            .map(|f| Ident::new(&to_pascal_case(&f.name.to_string()), f.name.span()))
            .collect();
        let flag_fields: Vec<_> = spec
            .flags
            .iter()
            .map(|f| {
                let n = &f.name;
                quote!(pub #n: bool)
            })
            .collect();
        let flag_field_names: Vec<_> = spec.flags.iter().map(|f| &f.name).collect();
        quote! {
            #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, ::serde::Serialize, ::serde::Deserialize)]
            #vis enum #flag_enum_ty {
                #(#variants,)*
            }

            #[derive(Debug, Clone, Copy, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
            #vis struct #flags_struct_ty {
                #(#flag_fields,)*
            }

            impl #flags_struct_ty {
                #[inline]
                pub const fn is_set(&self, flag: #flag_enum_ty) -> bool {
                    match flag {
                        #(#flag_enum_ty::#variants => self.#flag_field_names,)*
                    }
                }

                pub fn active(&self) -> ::std::vec::Vec<#flag_enum_ty> {
                    let mut __out = ::std::vec::Vec::new();
                    #(
                        if self.#flag_field_names {
                            __out.push(#flag_enum_ty::#variants);
                        }
                    )*
                    __out
                }
            }
        }
    } else {
        TokenStream::new()
    };

    // Helper: local bindings for params, inputs, state, maps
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
            let def_expr = if scope.dynamic_map_defaults.contains(&n.to_string()) {
                let f = ident_with_prefix("__gdp_dyn_def_", &n.to_string(), n.span());
                quote!(self.#f)
            } else {
                let dv = m.default_val;
                quote!(#dv)
            };
            quote! {
                let #m_loc: &::std::collections::BTreeMap<u64, u64> = &self.state.#n;
                let #mdef_loc: u64 = #def_expr;
            }
        })
        .collect();

    // Flag evaluation bindings in native Rust
    let eval_flags_stmts: Vec<_> = spec
        .flags
        .iter()
        .enumerate()
        .map(|(idx, f)| {
            let floc = ident_with_prefix("__gdp_f_", &f.name.to_string(), f.name.span());
            let b = emit_rust_bool(&f.cond, &scope, ContextKind::Flag(idx), &[]);
            quote!(let #floc: bool = #b;)
        })
        .collect();

    // Pre checks & init state in `new(params)`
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
                    return ::core::result::Result::Err(
                        ::std::string::String::from("precondition failed"),
                    );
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

    // Assume checks in `step` and `allowed`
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
                    return ::core::result::Result::Err(
                        ::std::string::String::from("input assumption failed"),
                    );
                }
            }
        })
        .collect();

    let mut allowed_bools: Vec<TokenStream> = spec
        .inputs
        .iter()
        .filter_map(|i| {
            let n = &i.name;
            i.ty.runtime_check_bool(quote!(input.#n))
        })
        .collect();
    for c in &spec.assume {
        allowed_bools.push(emit_rust_bool(c, &scope, ContextKind::Assume, &[]));
    }
    let allowed_expr = if allowed_bools.is_empty() {
        quote!(true)
    } else {
        quote!(#((#allowed_bools))&&*)
    };

    // Simultaneous step evaluation in native Rust
    let mut step_compute = Vec::new();
    let mut step_commit = Vec::new();

    for (idx, stmt) in spec.step.iter().enumerate() {
        match stmt {
            StepStmt::Scalar { target, value } => {
                let ty = scope.find_state(&target.to_string()).unwrap();
                let tmp = ident_with_prefix(&format!("__gdp_next_{idx}_"), &target.to_string(), target.span());
                let val = emit_rust_typed(value, ty, &scope, ContextKind::Step, &[], &target.to_string(), true);
                step_compute.push(quote!(let #tmp = #val;));
                step_commit.push(quote!(self.state.#target = #tmp;));
            }
            StepStmt::MapPoint { map, key, value } => {
                let tmp_k = ident_with_prefix(&format!("__gdp_mk_{idx}_"), &map.to_string(), map.span());
                let tmp_v = ident_with_prefix(&format!("__gdp_mv_{idx}_"), &map.to_string(), map.span());
                let k_val = emit_rust_u64(key, &scope, ContextKind::Step, &[]);
                let v_val = emit_rust_u64(value, &scope, ContextKind::Step, &[]);
                step_compute.push(quote! {
                    let #tmp_k: u64 = #k_val;
                    let #tmp_v: u64 = #v_val;
                });
                step_commit.push(quote!(self.state.#map.insert(#tmp_k, #tmp_v);));
            }
            StepStmt::MapEach {
                map,
                key_var,
                value,
            } => {
                let tmp_cells = ident_with_prefix(&format!("__gdp_mcells_{idx}_"), &map.to_string(), map.span());
                let tmp_def = ident_with_prefix(&format!("__gdp_mnewdef_{idx}_"), &map.to_string(), map.span());
                let k_ident = ident_with_prefix("__gdp_each_", &key_var.to_string(), key_var.span());
                let bound = [(key_var.to_string(), k_ident.clone())];
                let v_val = emit_rust_u64(value, &scope, ContextKind::Step, &bound);
                let all_map_refs: Vec<_> = spec
                    .maps
                    .iter()
                    .map(|m| ident_with_prefix("__gdp_m_", &m.name.to_string(), m.name.span()))
                    .collect();
                let dyn_f = ident_with_prefix("__gdp_dyn_def_", &map.to_string(), map.span());
                step_compute.push(quote! {
                    let (#tmp_cells, #tmp_def) = {
                        let mut __keys_set = ::std::collections::BTreeSet::<u64>::new();
                        let mut __past: u64 = 0u64;
                        __keys_set.insert(0u64);
                        #(
                            for &__k in #all_map_refs.keys() {
                                __keys_set.insert(__k);
                                if __k.saturating_add(1) > __past {
                                    __past = __k.saturating_add(1);
                                }
                            }
                        )*
                        __keys_set.insert(__past);
                        let __keys_vec: ::std::vec::Vec<u64> = __keys_set.into_iter().collect();
                        let __default_key = *__keys_vec.last().unwrap_or(&0u64);
                        let #k_ident: u64 = __default_key;
                        let __new_def: u64 = #v_val;
                        let mut __new_cells = ::std::collections::BTreeMap::<u64, u64>::new();
                        for &__k in &__keys_vec[..__keys_vec.len().saturating_sub(1)] {
                            let #k_ident: u64 = __k;
                            let __nv: u64 = #v_val;
                            if __nv != __new_def {
                                __new_cells.insert(__k, __nv);
                            }
                        }
                        (__new_cells, __new_def)
                    };
                });
                step_commit.push(quote! {
                    self.state.#map = #tmp_cells;
                    self.#dyn_f = #tmp_def;
                });
            }
        }
    }

    // Flags methods on `<Name>`
    let flags_methods = if has_flags {
        let flag_field_inits: Vec<_> = spec
            .flags
            .iter()
            .map(|f| {
                let n = &f.name;
                let floc = ident_with_prefix("__gdp_f_", &n.to_string(), n.span());
                quote!(#n: #floc)
            })
            .collect();
        quote! {
            #[allow(unused_variables, unused_parens)]
            pub fn flags(&self, input: &#input_ty) -> #flags_struct_ty {
                #(#bind_params_from_self)*
                #(#bind_inputs)*
                #(#bind_state)*
                #(#bind_maps)*
                #(#eval_flags_stmts)*
                #flags_struct_ty {
                    #(#flag_field_inits,)*
                }
            }

            #[inline]
            pub fn flag(&self, flag: #flag_enum_ty, input: &#input_ty) -> bool {
                self.flags(input).is_set(flag)
            }
        }
    } else {
        quote! {
            #[inline]
            pub fn flags(&self, _input: &#input_ty) {}
        }
    };

    // Map helper getters on `<Name>State`
    let state_map_helpers: Vec<_> = spec
        .maps
        .iter()
        .map(|m| {
            let n = &m.name;
            let fn_name = ident_with_suffix(n, "_at");
            let dv = m.default_val;
            quote! {
                #[inline]
                pub fn #fn_name(&self, key: u64) -> u64 {
                    self.#n.get(&key).copied().unwrap_or(#dv)
                }
            }
        })
        .collect();

    // IR conversion helpers: `to_env`, `to_request`, `to_ir_state`
    let env_ident = Ident::new("__env", Span::call_site());
    let param_to_env_stmts: Vec<_> = spec
        .params
        .iter()
        .map(|p| {
            let n = &p.name;
            p.ty.insert_into_ir_map(&env_ident, "", &n.to_string(), quote!(self.#n))
        })
        .collect();

    let req_scalars_ident = Ident::new("__scalars", Span::call_site());
    let input_to_req_stmts: Vec<_> = spec
        .inputs
        .iter()
        .map(|i| {
            let n = &i.name;
            i.ty.insert_into_ir_map(&req_scalars_ident, "", &n.to_string(), quote!(self.#n))
        })
        .collect();

    let st_scalars_ident = Ident::new("__scalars", Span::call_site());
    let state_to_ir_scalar_stmts: Vec<_> = spec
        .state
        .iter()
        .map(|s| {
            let n = &s.name;
            s.ty.insert_into_ir_map(&st_scalars_ident, "", &n.to_string(), quote!(self.#n))
        })
        .collect();
    let state_to_ir_map_stmts: Vec<_> = spec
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
    let live_ir_state_defaults: Vec<_> = spec
        .maps
        .iter()
        .filter(|m| scope.dynamic_map_defaults.contains(&m.name.to_string()))
        .map(|m| {
            let ns = m.name.to_string();
            let f = ident_with_prefix("__gdp_dyn_def_", &ns, m.name.span());
            quote! {
                __st.defaults.insert(::std::string::String::from(#ns), self.#f);
            }
        })
        .collect();

    // ========================================================================
    // Symbolic IR generation: `machine()`, `laws()`, `step_laws()`, `LAW_*`
    // ========================================================================
    let rule_name_str = name.to_string();
    let ir_param_names: Vec<String> = spec
        .params
        .iter()
        .flat_map(|p| p.ty.ir_var_names(&p.name.to_string()))
        .collect();
    let ir_input_names: Vec<String> = spec
        .inputs
        .iter()
        .flat_map(|i| i.ty.ir_var_names(&i.name.to_string()))
        .collect();

    let mut ir_state_inits = Vec::new();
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

    // Pre: type bounds on params + user pre
    let mut pre_conds: Vec<TokenStream> = spec
        .params
        .iter()
        .filter_map(|p| p.ty.ir_bound_cond(ir, &p.name.to_string()))
        .collect();
    for c in &spec.pre {
        pre_conds.push(emit_ir_c(ir, c, &scope, ContextKind::Pre, &[]));
    }
    let ir_pre_stmt = emit_optional_conjunction(ir, &pre_conds, quote!(__m.pre));

    // Assume: type bounds on inputs + user assume
    let mut assume_conds: Vec<TokenStream> = spec
        .inputs
        .iter()
        .filter_map(|i| i.ty.ir_bound_cond(ir, &i.name.to_string()))
        .collect();
    for c in &spec.assume {
        assume_conds.push(emit_ir_c(ir, c, &scope, ContextKind::Assume, &[]));
    }
    let ir_assume_stmt = emit_optional_conjunction(ir, &assume_conds, quote!(__m.assume));

    // Flags in IR
    let ir_flags_stmt = if spec.flags.is_empty() {
        TokenStream::new()
    } else {
        let entries: Vec<_> = spec
            .flags
            .iter()
            .enumerate()
            .map(|(idx, f)| {
                let ns = f.name.to_string();
                let c_ir = emit_ir_c(ir, &f.cond, &scope, ContextKind::Flag(idx), &[]);
                quote!(__flags.insert(::std::string::String::from(#ns), #c_ir);)
            })
            .collect();
        quote! {
            let __flags = __m.step.flags.get_or_insert_with(::core::default::Default::default);
            #(#entries)*
        }
    };

    // Step state & map updates in IR
    let mut ir_step_state_entries = Vec::new();
    let mut ir_step_map_entries = Vec::new();
    for stmt in &spec.step {
        match stmt {
            StepStmt::Scalar { target, value } => {
                let tname = target.to_string();
                let ty = scope.find_state(&tname).unwrap();
                match ty {
                    FieldType::OptionNat => {
                        let (p_ir, v_ir) = emit_ir_opt(ir, value, &scope, ContextKind::Step, &[]);
                        let some_name = format!("{tname}$some");
                        ir_step_state_entries.push(quote! {
                            __step_state.insert(::std::string::String::from(#some_name), #p_ir);
                            __step_state.insert(::std::string::String::from(#tname), #v_ir);
                        });
                    }
                    FieldType::Int | FieldType::Decimal(_) => {
                        let (p_ir, n_ir) = emit_ir_int(ir, value, &scope, ContextKind::Step, &[]);
                        let neg_name = format!("{tname}$neg");
                        ir_step_state_entries.push(quote! {
                            let __pos = #p_ir;
                            let __neg = #n_ir;
                            __step_state.insert(::std::string::String::from(#tname), #ir::E::sub(__pos.clone(), __neg.clone()));
                            __step_state.insert(::std::string::String::from(#neg_name), #ir::E::sub(__neg, __pos));
                        });
                    }
                    FieldType::Variant(_) => {
                        let (t_ir, v_ir) = emit_ir_variant(ir, value, &scope, ContextKind::Step, &[]);
                        let tag_name = format!("{tname}$tag");
                        let val_name = format!("{tname}$val");
                        ir_step_state_entries.push(quote! {
                            __step_state.insert(::std::string::String::from(#tag_name), #t_ir);
                            __step_state.insert(::std::string::String::from(#val_name), #v_ir);
                        });
                    }
                    _ => {
                        let e_ir = emit_ir_e(ir, value, &scope, ContextKind::Step, &[]);
                        ir_step_state_entries.push(quote! {
                            __step_state.insert(::std::string::String::from(#tname), #e_ir);
                        });
                    }
                }
            }
            StepStmt::MapPoint { map, key, value } => {
                let mname = map.to_string();
                let k_ir = emit_ir_e(ir, key, &scope, ContextKind::Step, &[]);
                let v_ir = emit_ir_e(ir, value, &scope, ContextKind::Step, &[]);
                ir_step_map_entries.push(quote! {
                    __step_maps.insert(
                        ::std::string::String::from(#mname),
                        #ir::MapUpdate::Point { key: #k_ir, value: #v_ir },
                    );
                });
            }
            StepStmt::MapEach {
                map,
                key_var,
                value,
            } => {
                let mname = map.to_string();
                let kname = key_var.to_string();
                let v_ir = emit_ir_e(
                    ir,
                    value,
                    &scope,
                    ContextKind::Step,
                    std::slice::from_ref(key_var),
                );
                ir_step_map_entries.push(quote! {
                    __step_maps.insert(
                        ::std::string::String::from(#mname),
                        #ir::MapUpdate::Each {
                            each: ::std::string::String::from(#kname),
                            value: #v_ir,
                        },
                    );
                });
            }
        }
    }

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

    // Laws & LAW_* constants
    let mut law_consts = Vec::new();
    let mut seen_law_const_names = HashSet::<String>::new();
    let mut ir_laws = Vec::new();

    for law in &spec.laws {
        let upper = to_screaming_snake(&law.ident.to_string());
        let const_name = Ident::new(&format!("LAW_{upper}"), law.ident.span());
        let desc = &law.desc;
        if seen_law_const_names.insert(const_name.to_string()) {
            law_consts.push(quote!(pub const #const_name: &'static str = #desc;));
        }
        let holds_ir = emit_ir_c(ir, &law.body, &scope, ContextKind::Law, &law.forall);
        ir_laws.push(emit_ir_law(ir, desc, &law.forall, holds_ir));
    }

    let mut ir_step_laws = Vec::new();
    for sl in &spec.step_laws {
        let upper = to_screaming_snake(&sl.ident.to_string());
        let desc = &sl.desc;
        let step_const_name = Ident::new(&format!("STEP_LAW_{upper}"), sl.ident.span());
        law_consts.push(quote!(pub const #step_const_name: &'static str = #desc;));
        let alias_name = format!("LAW_{upper}");
        if seen_law_const_names.insert(alias_name.clone()) {
            let alias_ident = Ident::new(&alias_name, sl.ident.span());
            law_consts.push(quote!(pub const #alias_ident: &'static str = #desc;));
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
        #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
        #vis struct #params_ty {
            #(#param_fields,)*
        }

        impl #params_ty {
            pub fn to_env(&self) -> #ir::Env {
                let mut #env_ident = #ir::Env::new();
                #(#param_to_env_stmts)*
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
                #(#input_to_req_stmts)*
                #ir::Request {
                    scalars: #req_scalars_ident,
                    maps: ::std::collections::BTreeMap::new(),
                }
            }
        }

        #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
        #vis struct #state_ty {
            #(#state_scalar_fields,)*
            #(#state_map_fields,)*
        }

        impl #state_ty {
            #(#state_map_helpers)*

            pub fn to_ir_state(&self) -> #ir::State {
                let mut __st = #ir::State::default();
                {
                    let #st_scalars_ident = &mut __st.scalars;
                    #(#state_to_ir_scalar_stmts)*
                }
                #(#state_to_ir_map_stmts)*
                __st
            }
        }

        #flag_defs

        #(#attrs)*
        #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
        #vis struct #name {
            params: #params_ty,
            state: #state_ty,
            #(#dyn_default_fields,)*
        }

        impl #name {
            #(#law_consts)*

            #[allow(unused_variables, unused_parens)]
            pub fn new(params: #params_ty) -> ::core::result::Result<Self, ::std::string::String> {
                #(#param_bound_checks)*
                #(#bind_params_from_params)*
                #(#pre_checks)*
                let state = #state_ty {
                    #(#state_inits,)*
                    #(#map_inits,)*
                };
                ::core::result::Result::Ok(Self {
                    params,
                    state,
                    #(#dyn_default_inits,)*
                })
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
                let mut __st = self.state.to_ir_state();
                #(#live_ir_state_defaults)*
                __st
            }

            #flags_methods

            #[allow(unused_variables, unused_parens)]
            pub fn allowed(&self, input: &#input_ty) -> bool {
                #(#bind_params_from_self)*
                #(#bind_inputs)*
                #(#bind_state)*
                #(#bind_maps)*
                #(#eval_flags_stmts)*
                #allowed_expr
            }

            #[allow(unused_variables, unused_parens)]
            pub fn step(&mut self, input: #input_ty) -> ::core::result::Result<(), ::std::string::String> {
                #(#input_bound_checks)*
                #(#bind_params_from_self)*
                #(#bind_inputs)*
                #(#bind_state)*
                #(#bind_maps)*
                #(#eval_flags_stmts)*
                #(#assume_checks)*
                #(#step_compute)*
                #(#step_commit)*
                ::core::result::Result::Ok(())
            }

            pub fn machine() -> #ir::Machine {
                let mut #machine_ident = #ir::Machine {
                    name: ::std::string::String::from(#rule_name_str),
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

pub fn insert_unique(
    seen: &mut HashMap<String, &'static str>,
    ident: &Ident,
    kind: &'static str,
) -> Result<()> {
    let key = ident.to_string();
    if let Some(prev) = seen.insert(key.clone(), kind) {
        return Err(Error::new(
            ident.span(),
            format!("duplicate identifier `{key}` (already declared as {prev})"),
        ));
    }
    Ok(())
}

pub fn check_assigned_kind(
    target: &Ident,
    ty: &FieldType,
    actual: ValKind,
    val_span: Span,
) -> Result<()> {
    match ty {
        FieldType::OptionNat => {
            if actual != ValKind::Opt {
                return Err(Error::new(
                    val_span,
                    format!(
                        "field `{target}` has type `Option<Nat>`; expected `Some(...)`, `None`, or an `Option<Nat>` expression"
                    ),
                ));
            }
        }
        FieldType::Bool => {
            if actual != ValKind::Bool {
                return Err(Error::new(
                    val_span,
                    format!(
                        "field `{target}` has type `Bool`; expected a boolean expression (`true`, `false`, or comparison)"
                    ),
                ));
            }
        }
        FieldType::Int | FieldType::Decimal(_) => {
            if !matches!(actual, ValKind::Int | ValKind::Nat) {
                return Err(Error::new(
                    val_span,
                    format!(
                        "field `{target}` expects a signed integer (`Int`/`Decimal`) or natural expression"
                    ),
                ));
            }
        }
        FieldType::Variant(_) => {
            if !matches!(actual, ValKind::Variant | ValKind::Nat) {
                return Err(Error::new(
                    val_span,
                    format!(
                        "field `{target}` has type `Variant<...>`; expected a variant value or constructor"
                    ),
                ));
            }
        }
        FieldType::Nat | FieldType::UpTo(_) | FieldType::FixedWord(_) | FieldType::Choice(_) => {
            if actual == ValKind::Opt {
                return Err(Error::new(
                    val_span,
                    format!(
                        "field `{target}` cannot be assigned an `Option<Nat>`; use `.unwrap_or(default)` or `.value()`"
                    ),
                ));
            }
            if actual == ValKind::Int {
                return Err(Error::new(
                    val_span,
                    format!(
                        "field `{target}` is non-negative (`Nat`/`UpTo`/`FixedWord`); use `.clamped()` or `.abs()` to convert from `Int`"
                    ),
                ));
            }
            if actual == ValKind::Variant {
                return Err(Error::new(
                    val_span,
                    format!(
                        "field `{target}` cannot be assigned a `Variant`; use `.tag()` or `.payload()`"
                    ),
                ));
            }
        }
    }
    Ok(())
}

pub fn emit_rust_typed(
    expr: &Expr,
    ty: &FieldType,
    scope: &Scope,
    ctx: ContextKind,
    bound: &[(String, Ident)],
    field_name: &str,
    fallible: bool,
) -> TokenStream {
    match ty {
        FieldType::Bool => emit_rust_bool(expr, scope, ctx, bound),
        FieldType::OptionNat => emit_rust_opt(expr, scope, ctx, bound),
        FieldType::Int | FieldType::Decimal(_) => emit_rust_i64(expr, scope, ctx, bound),
        FieldType::Variant(_) => emit_rust_variant(expr, scope, ctx, bound),
        FieldType::Nat | FieldType::UpTo(_) | FieldType::FixedWord(_) => {
            emit_rust_u64(expr, scope, ctx, bound)
        }
        FieldType::Choice(_) => {
            let v = emit_rust_u64(expr, scope, ctx, bound);
            ty.from_native_val(v, field_name, fallible)
        }
    }
}

pub fn emit_optional_conjunction(
    ir: &Path,
    conds: &[TokenStream],
    target: TokenStream,
) -> TokenStream {
    match conds.len() {
        0 => TokenStream::new(),
        1 => {
            let c = &conds[0];
            quote!(#target = ::core::option::Option::Some(#c);)
        }
        _ => quote!(#target = ::core::option::Option::Some(#ir::C::and(::std::vec![#(#conds),*]));),
    }
}

pub fn emit_forall_fields(forall: &[Ident]) -> (TokenStream, TokenStream) {
    if forall.is_empty() {
        (
            quote!(::core::option::Option::None),
            quote!(::core::option::Option::None),
        )
    } else if forall.len() == 1 {
        let first = forall[0].to_string();
        (
            quote!(::core::option::Option::Some(::std::string::String::from(#first))),
            quote!(::core::option::Option::None),
        )
    } else {
        let first = forall[0].to_string();
        let rest: Vec<String> = forall[1..].iter().map(|i| i.to_string()).collect();
        (
            quote!(::core::option::Option::Some(::std::string::String::from(#first))),
            quote!(::core::option::Option::Some(::std::vec![#(::std::string::String::from(#rest)),*])),
        )
    }
}

pub fn emit_ir_law(ir: &Path, desc: &str, forall: &[Ident], holds_ir: TokenStream) -> TokenStream {
    if forall.is_empty() {
        quote!(#ir::Law::new(#desc, #holds_ir))
    } else if forall.len() == 1 {
        let first = forall[0].to_string();
        quote!(#ir::Law::forall(#desc, #first, #holds_ir))
    } else {
        let (forall_tok, keys_tok) = emit_forall_fields(forall);
        quote! {
            #ir::Law {
                name: ::std::string::String::from(#desc),
                holds: #holds_ir,
                forall: #forall_tok,
                keys: #keys_tok,
                finite: ::core::option::Option::None,
                stated: ::core::option::Option::None,
                some: ::core::option::Option::None,
                witness: ::core::option::Option::None,
                ex: ::core::option::Option::None,
            }
        }
    }
}
