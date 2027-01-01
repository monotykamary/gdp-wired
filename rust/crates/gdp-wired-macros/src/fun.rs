use crate::expr::{
    emit_ir_c, emit_ir_e, emit_ir_int, emit_ir_opt, emit_ir_variant, emit_rust_bool, validate_expr,
    ContextKind, Expr, Scope, ValKind,
};
use crate::rule::{
    check_assigned_kind, emit_ir_law, emit_optional_conjunction, emit_rust_typed, insert_unique,
    parse_cond_list, parse_law_decl, parse_state_decls, LawDecl, StateDecl,
};
use crate::types::{parse_field_decls, FieldDecl, FieldType};
use crate::util::{
    default_ir_crate, emit_divisors_for_machine, ident_with_prefix, ident_with_suffix,
    parse_crate_clause, parse_leading_attrs_and_crate, to_screaming_snake,
};
use proc_macro2::{Span, TokenStream};
use quote::quote;
use std::collections::{BTreeSet, HashMap, HashSet};
use syn::parse::ParseStream;
use syn::{braced, Attribute, Error, Ident, Path, Result, Token, Visibility};

struct FunSpec {
    attrs: Vec<Attribute>,
    ir_crate: Path,
    vis: Visibility,
    name: Ident,
    params: Vec<FieldDecl>,
    inputs: Vec<FieldDecl>,
    pre: Vec<Expr>,
    assume: Vec<Expr>,
    returns: Vec<StateDecl>,
    laws: Vec<LawDecl>,
}

fn parse_fun_spec(input: ParseStream<'_>) -> Result<FunSpec> {
    let (attrs, mut ir_crate) = parse_leading_attrs_and_crate(input)?;
    let vis: Visibility = input.parse()?;
    let _fn_kw: Token![fn] = input.parse()?;
    let name: Ident = input.parse()?;

    let body;
    let _brace = braced!(body in input);
    if !input.is_empty() {
        return Err(Error::new(
            input.span(),
            "unexpected trailing tokens after `gdp_fun!` body",
        ));
    }

    let mut params = Vec::new();
    let mut inputs = Vec::new();
    let mut pre = Vec::new();
    let mut assume = Vec::new();
    let mut returns = Vec::new();
    let mut laws = Vec::new();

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
            "returns" => {
                let inner;
                let _b = braced!(inner in body);
                returns.extend(parse_state_decls(&inner)?);
            }
            "law" => {
                laws.push(parse_law_decl(&body)?);
            }
            other => {
                return Err(Error::new(
                    kw.span(),
                    format!(
                        "unknown section `{other}` in `gdp_fun!`; expected one of `params`, `inputs`, `pre`, `assume`, `returns`, `law`, or `crate = ...`"
                    ),
                ));
            }
        }
    }

    if returns.is_empty() {
        return Err(Error::new(
            name.span(),
            "`gdp_fun!` requires a `returns { ... }` block with at least one output field",
        ));
    }

    Ok(FunSpec {
        attrs,
        ir_crate: ir_crate.unwrap_or_else(default_ir_crate),
        vis,
        name,
        params,
        inputs,
        pre,
        assume,
        returns,
        laws,
    })
}

pub fn expand_gdp_fun(input: TokenStream) -> Result<TokenStream> {
    let spec: FunSpec = syn::parse::Parser::parse2(parse_fun_spec, input)?;

    // 1. Validate unique names
    let mut seen_in: HashMap<String, &'static str> = HashMap::new();
    for p in &spec.params {
        insert_unique(&mut seen_in, &p.name, "param")?;
    }
    for i in &spec.inputs {
        insert_unique(&mut seen_in, &i.name, "input")?;
    }
    let mut seen_out: HashMap<String, &'static str> = HashMap::new();
    for r in &spec.returns {
        insert_unique(&mut seen_out, &r.name, "return field")?;
    }

    // 2. Build Scope
    let mut scope = Scope::default();
    for p in &spec.params {
        scope.params.push((p.name.to_string(), p.ty.clone()));
    }
    for i in &spec.inputs {
        scope.inputs.push((i.name.to_string(), i.ty.clone()));
    }
    for r in &spec.returns {
        scope.outputs.push((r.name.to_string(), r.ty.clone()));
    }

    // 3. Validate expressions & collect divisors
    let mut divisors = BTreeSet::<u64>::new();
    for c in &spec.pre {
        let k = validate_expr(c, &scope, ContextKind::Pre, &[], &mut divisors)?;
        if k != ValKind::Bool {
            return Err(Error::new(
                c.span(),
                "`pre` condition must be a boolean expression",
            ));
        }
    }
    for c in &spec.assume {
        let k = validate_expr(c, &scope, ContextKind::FunReturn, &[], &mut divisors)?;
        if k != ValKind::Bool {
            return Err(Error::new(
                c.span(),
                "`assume` condition must be a boolean expression",
            ));
        }
    }
    for r in &spec.returns {
        let k = validate_expr(&r.init, &scope, ContextKind::FunReturn, &[], &mut divisors)?;
        check_assigned_kind(&r.name, &r.ty, k, r.init.span())?;
    }
    for law in &spec.laws {
        let k = validate_expr(
            &law.body,
            &scope,
            ContextKind::FunLaw,
            &law.forall,
            &mut divisors,
        )?;
        if k != ValKind::Bool {
            return Err(Error::new(
                law.body.span(),
                format!("law `{}` body must be a boolean condition", law.ident),
            ));
        }
    }

    // 4. Codegen
    let ir = &spec.ir_crate;
    let vis = &spec.vis;
    let attrs = &spec.attrs;
    let name = &spec.name;
    let has_params = !spec.params.is_empty();
    let params_ty = ident_with_suffix(name, "Params");
    let input_ty = ident_with_suffix(name, "Input");
    let output_ty = ident_with_suffix(name, "Output");

    let env_ident = Ident::new("__env", Span::call_site());
    let st_scalars_ident = Ident::new("__scalars", Span::call_site());

    let params_struct = if has_params {
        let pfields: Vec<_> = spec
            .params
            .iter()
            .map(|p| {
                let n = &p.name;
                let ty = p.ty.rust_type();
                quote!(pub #n: #ty)
            })
            .collect();
        let p_to_env: Vec<_> = spec
            .params
            .iter()
            .map(|p| {
                let n = &p.name;
                p.ty.insert_into_ir_map(&env_ident, "", &n.to_string(), quote!(self.#n))
            })
            .collect();
        quote! {
            #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
            #vis struct #params_ty {
                #(#pfields,)*
            }

            impl #params_ty {
                pub fn to_env(&self) -> #ir::Env {
                    let mut #env_ident = #ir::Env::new();
                    #(#p_to_env)*
                    #env_ident
                }
            }
        }
    } else {
        TokenStream::new()
    };

    let input_fields: Vec<_> = spec
        .inputs
        .iter()
        .map(|i| {
            let n = &i.name;
            let ty = i.ty.rust_type();
            quote!(pub #n: #ty)
        })
        .collect();
    let input_to_env: Vec<_> = spec
        .inputs
        .iter()
        .map(|i| {
            let n = &i.name;
            i.ty.insert_into_ir_map(&env_ident, "", &n.to_string(), quote!(self.#n))
        })
        .collect();

    let output_fields: Vec<_> = spec
        .returns
        .iter()
        .map(|r| {
            let n = &r.name;
            let ty = r.ty.rust_type();
            quote!(pub #n: #ty)
        })
        .collect();
    let output_to_ir_state: Vec<_> = spec
        .returns
        .iter()
        .map(|r| {
            let n = &r.name;
            r.ty.insert_into_ir_map(&st_scalars_ident, "out.", &n.to_string(), quote!(self.#n))
        })
        .collect();

    // Native `run` and `try_run`
    let bind_params: Vec<_> = spec
        .params
        .iter()
        .map(|p| {
            let n = &p.name;
            let loc = ident_with_prefix("__gdp_p_", &n.to_string(), n.span());
            p.ty.bind_local(&loc, quote!(params.#n))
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
    let return_inits: Vec<_> = spec
        .returns
        .iter()
        .map(|r| {
            let n = &r.name;
            let v = emit_rust_typed(
                &r.init,
                &r.ty,
                &scope,
                ContextKind::FunReturn,
                &[],
                &n.to_string(),
                false,
            );
            quote!(#n: #v)
        })
        .collect();
    let return_inits_fallible: Vec<_> = spec
        .returns
        .iter()
        .map(|r| {
            let n = &r.name;
            let v = emit_rust_typed(
                &r.init,
                &r.ty,
                &scope,
                ContextKind::FunReturn,
                &[],
                &n.to_string(),
                true,
            );
            quote!(#n: #v)
        })
        .collect();

    let param_checks: Vec<_> = spec
        .params
        .iter()
        .filter_map(|p| {
            let n = &p.name;
            p.ty.runtime_check_stmt(quote!(params.#n), &n.to_string())
        })
        .collect();
    let input_checks: Vec<_> = spec
        .inputs
        .iter()
        .filter_map(|i| {
            let n = &i.name;
            i.ty.runtime_check_stmt(quote!(input.#n), &n.to_string())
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
    let assume_checks: Vec<_> = spec
        .assume
        .iter()
        .map(|c| {
            let b = emit_rust_bool(c, &scope, ContextKind::FunReturn, &[]);
            quote! {
                if !(#b) {
                    return ::core::result::Result::Err(::std::string::String::from("input assumption failed"));
                }
            }
        })
        .collect();

    let run_methods = if has_params {
        quote! {
            #[allow(unused_variables, unused_parens)]
            pub fn run(params: &#params_ty, input: &#input_ty) -> #output_ty {
                #(#bind_params)*
                #(#bind_inputs)*
                #output_ty {
                    #(#return_inits,)*
                }
            }

            #[allow(unused_variables, unused_parens)]
            pub fn try_run(
                params: &#params_ty,
                input: &#input_ty,
            ) -> ::core::result::Result<#output_ty, ::std::string::String> {
                #(#param_checks)*
                #(#input_checks)*
                #(#bind_params)*
                #(#pre_checks)*
                #(#bind_inputs)*
                #(#assume_checks)*
                ::core::result::Result::Ok(#output_ty {
                    #(#return_inits_fallible,)*
                })
            }

            pub fn env_for(params: &#params_ty, input: &#input_ty) -> #ir::Env {
                let mut __e = params.to_env();
                __e.extend(input.to_env());
                __e
            }
        }
    } else {
        quote! {
            #[allow(unused_variables, unused_parens)]
            pub fn run(input: &#input_ty) -> #output_ty {
                #(#bind_inputs)*
                #output_ty {
                    #(#return_inits,)*
                }
            }

            #[allow(unused_variables, unused_parens)]
            pub fn try_run(
                input: &#input_ty,
            ) -> ::core::result::Result<#output_ty, ::std::string::String> {
                #(#input_checks)*
                #(#bind_inputs)*
                #(#assume_checks)*
                ::core::result::Result::Ok(#output_ty {
                    #(#return_inits_fallible,)*
                })
            }
        }
    };

    // Symbolic IR: params = fun params + fun inputs, state = out.<field> = return expr
    let fn_name_str = name.to_string();
    let ir_param_names: Vec<String> = spec
        .params
        .iter()
        .chain(spec.inputs.iter())
        .flat_map(|f| f.ty.ir_var_names(&f.name.to_string()))
        .collect();

    let mut ir_state_inits = Vec::new();
    for r in &spec.returns {
        let rname = r.name.to_string();
        match &r.ty {
            FieldType::OptionNat => {
                let (p_ir, v_ir) = emit_ir_opt(ir, &r.init, &scope, ContextKind::FunReturn, &[]);
                let some_name = format!("out.{rname}$some");
                let val_name = format!("out.{rname}");
                ir_state_inits.push(quote! {
                    __m.state.insert(::std::string::String::from(#some_name), #p_ir);
                    __m.state.insert(::std::string::String::from(#val_name), #v_ir);
                });
            }
            FieldType::Int | FieldType::Decimal(_) => {
                let (p_ir, n_ir) = emit_ir_int(ir, &r.init, &scope, ContextKind::FunReturn, &[]);
                let pos_name = format!("out.{rname}");
                let neg_name = format!("out.{rname}$neg");
                ir_state_inits.push(quote! {
                    let __pos = #p_ir;
                    let __neg = #n_ir;
                    __m.state.insert(::std::string::String::from(#pos_name), #ir::E::sub(__pos.clone(), __neg.clone()));
                    __m.state.insert(::std::string::String::from(#neg_name), #ir::E::sub(__neg, __pos));
                });
            }
            FieldType::Variant(_) => {
                let (t_ir, v_ir) =
                    emit_ir_variant(ir, &r.init, &scope, ContextKind::FunReturn, &[]);
                let tag_name = format!("out.{rname}$tag");
                let val_name = format!("out.{rname}$val");
                ir_state_inits.push(quote! {
                    __m.state.insert(::std::string::String::from(#tag_name), #t_ir);
                    __m.state.insert(::std::string::String::from(#val_name), #v_ir);
                });
            }
            _ => {
                let val_name = format!("out.{rname}");
                let e_ir = emit_ir_e(ir, &r.init, &scope, ContextKind::FunReturn, &[]);
                ir_state_inits.push(quote! {
                    __m.state.insert(::std::string::String::from(#val_name), #e_ir);
                });
            }
        }
    }

    let mut pre_conds: Vec<TokenStream> = spec
        .params
        .iter()
        .chain(spec.inputs.iter())
        .filter_map(|f| f.ty.ir_bound_cond(ir, &f.name.to_string()))
        .collect();
    for c in &spec.pre {
        pre_conds.push(emit_ir_c(ir, c, &scope, ContextKind::Pre, &[]));
    }
    for c in &spec.assume {
        pre_conds.push(emit_ir_c(ir, c, &scope, ContextKind::FunReturn, &[]));
    }
    let ir_pre_stmt = emit_optional_conjunction(ir, &pre_conds, quote!(__m.pre));

    let machine_ident = Ident::new("__m", Span::call_site());
    let ir_divisors_stmt = emit_divisors_for_machine(ir, &divisors, &machine_ident);

    let mut law_consts = Vec::new();
    let mut seen_law_consts = HashSet::new();
    let mut ir_laws = Vec::new();
    for law in &spec.laws {
        let upper = to_screaming_snake(&law.ident.to_string());
        let const_ident = Ident::new(&format!("LAW_{upper}"), law.ident.span());
        let desc = &law.desc;
        if seen_law_consts.insert(const_ident.to_string()) {
            law_consts.push(quote!(pub const #const_ident: &'static str = #desc;));
        }
        let holds_ir = emit_ir_c(ir, &law.body, &scope, ContextKind::FunLaw, &law.forall);
        ir_laws.push(emit_ir_law(ir, desc, &law.forall, holds_ir));
    }

    Ok(quote! {
        #params_struct

        #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
        #vis struct #input_ty {
            #(#input_fields,)*
        }

        impl #input_ty {
            pub fn to_env(&self) -> #ir::Env {
                let mut #env_ident = #ir::Env::new();
                #(#input_to_env)*
                #env_ident
            }
        }

        #[derive(Debug, Clone, PartialEq, Eq, ::serde::Serialize, ::serde::Deserialize)]
        #vis struct #output_ty {
            #(#output_fields,)*
        }

        impl #output_ty {
            pub fn to_ir_state(&self) -> #ir::State {
                let mut __st = #ir::State::default();
                {
                    let #st_scalars_ident = &mut __st.scalars;
                    #(#output_to_ir_state)*
                }
                __st
            }
        }

        #(#attrs)*
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        #vis struct #name;

        impl #name {
            #(#law_consts)*

            #run_methods

            pub fn machine() -> #ir::Machine {
                let mut #machine_ident = #ir::Machine {
                    name: ::std::string::String::from(#fn_name_str),
                    params: ::std::vec![#(::std::string::String::from(#ir_param_names)),*],
                    inputs: ::std::vec::Vec::new(),
                    ..#ir::Machine::default()
                };
                #(#ir_state_inits)*
                #ir_pre_stmt
                #ir_divisors_stmt
                #machine_ident
            }

            pub fn laws() -> ::std::vec::Vec<#ir::Law> {
                ::std::vec![#(#ir_laws),*]
            }
        }
    })
}
