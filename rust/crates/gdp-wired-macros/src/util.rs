use proc_macro2::{Span, TokenStream};
use quote::quote;
use std::collections::BTreeSet;
use syn::parse::ParseStream;
use syn::{Attribute, Error, Ident, Meta, Path, Result, Token};

/// Default path to `gdp_wired_ir`.
pub fn default_ir_crate() -> Path {
    syn::parse_quote!(::gdp_wired_ir)
}

/// Parse leading attributes (`#[doc = ...]`, `#[crate = ::gdp_wired::ir]`,
/// `#[ir_crate = ::gdp_wired::ir]`, `#[gdp_wired_ir = ::gdp_wired::ir]`, etc.)
/// plus an optional leading `crate = ::some::path;` directive.
///
/// Returns `(preserved_attrs, optional_ir_crate_path)`.
pub fn parse_leading_attrs_and_crate(
    input: ParseStream<'_>,
) -> Result<(Vec<Attribute>, Option<Path>)> {
    let raw_attrs = input.call(Attribute::parse_outer)?;
    let mut kept = Vec::new();
    let mut ir_crate: Option<Path> = None;

    for attr in raw_attrs {
        if let Some(p) = try_extract_ir_crate_attr(&attr)? {
            ir_crate = Some(p);
        } else {
            kept.push(attr);
        }
    }

    if input.peek(Token![crate]) && input.peek2(Token![=]) {
        let p = parse_crate_clause(input)?;
        ir_crate = Some(p);
    }

    Ok((kept, ir_crate))
}

fn try_extract_ir_crate_attr(attr: &Attribute) -> Result<Option<Path>> {
    let path = attr.path();
    let is_crate_attr = path.is_ident("crate")
        || path.is_ident("ir_crate")
        || path.is_ident("gdp_wired_ir");
    if !is_crate_attr {
        return Ok(None);
    }
    match &attr.meta {
        Meta::NameValue(nv) => {
            if let syn::Expr::Path(ep) = &nv.value {
                Ok(Some(ep.path.clone()))
            } else if let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) = &nv.value
            {
                let p: Path = s.parse()?;
                Ok(Some(p))
            } else {
                Err(Error::new_spanned(
                    &nv.value,
                    "expected a crate path such as `::gdp_wired_ir` or `::gdp_wired::ir`",
                ))
            }
        }
        Meta::List(ml) => {
            let p: Path = ml.parse_args()?;
            Ok(Some(p))
        }
        Meta::Path(_) => Err(Error::new_spanned(
            attr,
            "expected `#[crate = ::gdp_wired_ir]` or `#[crate(::gdp_wired_ir)]`",
        )),
    }
}

/// Parse `crate = ::some::path;` (trailing `;` or `,` optional).
pub fn parse_crate_clause(input: ParseStream<'_>) -> Result<Path> {
    let _crate_kw: Token![crate] = input.parse()?;
    let _eq: Token![=] = input.parse()?;
    let path = Path::parse_mod_style(input)?;
    if input.peek(Token![;]) {
        let _: Token![;] = input.parse()?;
    } else if input.peek(Token![,]) {
        let _: Token![,] = input.parse()?;
    }
    Ok(path)
}

/// Convert `snake_case` or `camelCase` identifier to `SCREAMING_SNAKE_CASE`.
pub fn to_screaming_snake(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    let mut prev_lower_or_digit = false;
    for ch in s.chars() {
        if ch == '_' {
            if !out.ends_with('_') && !out.is_empty() {
                out.push('_');
            }
            prev_lower_or_digit = false;
        } else if ch.is_ascii_uppercase() {
            if prev_lower_or_digit && !out.ends_with('_') {
                out.push('_');
            }
            out.push(ch);
            prev_lower_or_digit = false;
        } else {
            out.push(ch.to_ascii_uppercase());
            prev_lower_or_digit = ch.is_ascii_lowercase() || ch.is_ascii_digit();
        }
    }
    out
}

/// Convert `snake_case` or mixed identifier to `PascalCase`.
pub fn to_pascal_case(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut cap_next = true;
    for ch in s.chars() {
        if ch == '_' {
            cap_next = true;
        } else if cap_next {
            out.push(ch.to_ascii_uppercase());
            cap_next = false;
        } else {
            out.push(ch);
        }
    }
    out
}

/// Build an identifier from prefix + base with preserved span.
pub fn ident_with_prefix(prefix: &str, name: &str, span: Span) -> Ident {
    Ident::new(&format!("{prefix}{name}"), span)
}

/// Build an identifier from base + suffix with preserved span.
pub fn ident_with_suffix(base: &Ident, suffix: &str) -> Ident {
    Ident::new(&format!("{base}{suffix}"), base.span())
}

/// Emit `m.fns` and `m.facts` entries for any constant divisors (`div$k`, `mod$k`)
/// used across the machine and its laws, matching `core/machine.ts`'s `withArithmetic`.
pub fn emit_divisors_for_machine(
    ir: &Path,
    divisors: &BTreeSet<u64>,
    machine_ident: &Ident,
) -> TokenStream {
    if divisors.is_empty() {
        return TokenStream::new();
    }
    let mut stmts = Vec::new();
    for &k in divisors {
        let div_name = format!("div${k}");
        let mod_name = format!("mod${k}");
        let div_js = format!("x => Math.floor(x / {k})");
        let div_lean = format!("fun x => x / {k}");
        let mod_js = format!("x => x % {k}");
        let mod_lean = format!("fun x => x % {k}");
        let key_name = format!("x$mod${k}");
        let fact_eq_name = format!("mod${k}: x = {k}·(x div {k}) + x mod {k}");
        let fact_lt_name = format!("mod${k}: x mod {k} < {k}");

        stmts.push(quote! {
            {
                let __fns = #machine_ident.fns.get_or_insert_with(::core::default::Default::default);
                __fns.insert(
                    ::std::string::String::from(#div_name),
                    #ir::FnDef {
                        js: ::std::string::String::from(#div_js),
                        lean: ::core::option::Option::Some(::std::string::String::from(#div_lean)),
                        recur: ::core::option::Option::None,
                        arity: ::core::option::Option::None,
                        call: ::core::option::Option::None,
                        direct: ::core::option::Option::Some(::std::boxed::Box::new(
                            #ir::DirectFn::Div { divisor: #k },
                        )),
                    },
                );
                __fns.insert(
                    ::std::string::String::from(#mod_name),
                    #ir::FnDef {
                        js: ::std::string::String::from(#mod_js),
                        lean: ::core::option::Option::Some(::std::string::String::from(#mod_lean)),
                        recur: ::core::option::Option::None,
                        arity: ::core::option::Option::None,
                        call: ::core::option::Option::None,
                        direct: ::core::option::Option::Some(::std::boxed::Box::new(
                            #ir::DirectFn::Mod { divisor: #k },
                        )),
                    },
                );
                let __facts = #machine_ident.facts.get_or_insert_with(::std::vec::Vec::new);
                __facts.push(#ir::Law::forall(
                    #fact_eq_name,
                    #key_name,
                    #ir::C::eq(
                        #ir::E::var(#key_name),
                        #ir::E::add(
                            #ir::E::mul(#k, #ir::E::get(#div_name, #ir::E::var(#key_name))),
                            #ir::E::get(#mod_name, #ir::E::var(#key_name)),
                        ),
                    ),
                ));
                __facts.push(#ir::Law::forall(
                    #fact_lt_name,
                    #key_name,
                    #ir::C::lt(
                        #ir::E::get(#mod_name, #ir::E::var(#key_name)),
                        #ir::E::konst(#k),
                    ),
                ));
            }
        });
    }
    quote! { #(#stmts)* }
}
