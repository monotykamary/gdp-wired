use proc_macro2::TokenStream;
use quote::quote;
use syn::parse::ParseStream;
use syn::spanned::Spanned;
use syn::{Error, GenericArgument, Ident, Lit, Path, PathArguments, Result, Token};

/// Supported DSL field types in `params`, `inputs`, `state`, and `returns`.
#[derive(Clone, Debug)]
pub enum FieldType {
    Nat,
    Int,
    Decimal(#[allow(dead_code)] u8),
    Bool,
    UpTo(u64),
    FixedWord(u8),
    OptionNat,
    Choice(Path),
    Variant(Path),
}

impl FieldType {
    /// Parse a field type (`Nat`, `u64`, `Int`, `i64`, `Decimal<PLACES>`, `Bool`, `bool`,
    /// `UpTo<N>`, `FixedWord<BITS>`, `Option<Nat>`, `Variant<Enum>`, or a `GdpChoice` enum path).
    pub fn parse(input: ParseStream<'_>) -> Result<Self> {
        let path: Path = input.parse()?;
        if path.leading_colon.is_none() && path.segments.len() == 1 {
            let seg = path.segments.first().unwrap();
            let ident_str = seg.ident.to_string();
            match ident_str.as_str() {
                "Nat" | "u64" => {
                    if !matches!(seg.arguments, PathArguments::None) {
                        return Err(Error::new_spanned(
                            seg,
                            format!("`{ident_str}` does not take type arguments"),
                        ));
                    }
                    return Ok(Self::Nat);
                }
                "Int" | "i64" => {
                    if !matches!(seg.arguments, PathArguments::None) {
                        return Err(Error::new_spanned(
                            seg,
                            format!("`{ident_str}` does not take type arguments"),
                        ));
                    }
                    return Ok(Self::Int);
                }
                "Decimal" => {
                    let PathArguments::AngleBracketed(ab) = &seg.arguments else {
                        return Err(Error::new_spanned(
                            seg,
                            "expected `Decimal<PLACES>` with an integer literal `PLACES` (0..=18)",
                        ));
                    };
                    if ab.args.len() != 1 {
                        return Err(Error::new_spanned(
                            ab,
                            "expected exactly one const scale in `Decimal<PLACES>`",
                        ));
                    }
                    let arg = ab.args.first().unwrap();
                    let places = match arg {
                        GenericArgument::Const(syn::Expr::Lit(syn::ExprLit {
                            lit: Lit::Int(li),
                            ..
                        })) => li.base10_parse::<u8>()?,
                        _ => {
                            return Err(Error::new_spanned(
                                arg,
                                "`Decimal<PLACES>` requires an integer literal `0..=18`",
                            ));
                        }
                    };
                    if places > 18 {
                        return Err(Error::new_spanned(
                            arg,
                            "`Decimal<PLACES>` supports at most 18 decimal places",
                        ));
                    }
                    return Ok(Self::Decimal(places));
                }
                "FixedWord" => {
                    let PathArguments::AngleBracketed(ab) = &seg.arguments else {
                        return Err(Error::new_spanned(
                            seg,
                            "expected `FixedWord<BITS>` with `BITS` in {8, 16, 32}",
                        ));
                    };
                    if ab.args.len() != 1 {
                        return Err(Error::new_spanned(
                            ab,
                            "expected exactly one bit width in `FixedWord<BITS>`",
                        ));
                    }
                    let arg = ab.args.first().unwrap();
                    let bits = match arg {
                        GenericArgument::Const(syn::Expr::Lit(syn::ExprLit {
                            lit: Lit::Int(li),
                            ..
                        })) => li.base10_parse::<u8>()?,
                        _ => {
                            return Err(Error::new_spanned(
                                arg,
                                "`FixedWord<BITS>` requires an integer literal width (`8`, `16`, or `32`)",
                            ));
                        }
                    };
                    if !matches!(bits, 8 | 16 | 32) {
                        return Err(Error::new_spanned(
                            arg,
                            "`FixedWord<BITS>` in proc macros supports 8, 16, or 32 bits (use `FixedWordTerm` or `BvExpr` for 64-bit)",
                        ));
                    }
                    return Ok(Self::FixedWord(bits));
                }
                "Variant" => {
                    let PathArguments::AngleBracketed(ab) = &seg.arguments else {
                        return Err(Error::new_spanned(
                            seg,
                            "expected `Variant<MyEnum>` where `MyEnum` derives `GdpVariant`",
                        ));
                    };
                    if ab.args.len() != 1 {
                        return Err(Error::new_spanned(
                            ab,
                            "expected exactly one enum type in `Variant<MyEnum>`",
                        ));
                    }
                    let arg = ab.args.first().unwrap();
                    match arg {
                        GenericArgument::Type(syn::Type::Path(tp)) if tp.qself.is_none() => {
                            return Ok(Self::Variant(tp.path.clone()));
                        }
                        _ => {
                            return Err(Error::new_spanned(
                                arg,
                                "expected a `#[derive(GdpVariant)]` enum type inside `Variant<...>`",
                            ));
                        }
                    }
                }
                "Bool" | "bool" => {
                    if !matches!(seg.arguments, PathArguments::None) {
                        return Err(Error::new_spanned(
                            seg,
                            format!("`{ident_str}` does not take type arguments"),
                        ));
                    }
                    return Ok(Self::Bool);
                }
                "UpTo" => {
                    let PathArguments::AngleBracketed(ab) = &seg.arguments else {
                        return Err(Error::new_spanned(
                            seg,
                            "expected `UpTo<N>` with a non-negative integer literal bound",
                        ));
                    };
                    if ab.args.len() != 1 {
                        return Err(Error::new_spanned(
                            ab,
                            "expected exactly one integer bound in `UpTo<N>`",
                        ));
                    }
                    let arg = ab.args.first().unwrap();
                    let n = match arg {
                        GenericArgument::Const(syn::Expr::Lit(syn::ExprLit {
                            lit: Lit::Int(li),
                            ..
                        })) => li.base10_parse::<u64>()?,
                        _ => {
                            return Err(Error::new_spanned(
                                arg,
                                "`UpTo<N>` requires a non-negative integer literal `N`",
                            ));
                        }
                    };
                    return Ok(Self::UpTo(n));
                }
                "Option" => {
                    let PathArguments::AngleBracketed(ab) = &seg.arguments else {
                        return Err(Error::new_spanned(seg, "expected `Option<Nat>`"));
                    };
                    if ab.args.len() != 1 {
                        return Err(Error::new_spanned(
                            ab,
                            "expected `Option<Nat>` (single type argument)",
                        ));
                    }
                    let arg = ab.args.first().unwrap();
                    match arg {
                        GenericArgument::Type(syn::Type::Path(tp))
                            if tp.qself.is_none()
                                && tp.path.leading_colon.is_none()
                                && tp.path.segments.len() == 1
                                && matches!(
                                    tp.path.segments[0].ident.to_string().as_str(),
                                    "Nat" | "u64"
                                )
                                && matches!(
                                    tp.path.segments[0].arguments,
                                    PathArguments::None
                                ) =>
                        {
                            return Ok(Self::OptionNat);
                        }
                        _ => {
                            return Err(Error::new_spanned(
                                arg,
                                "only `Option<Nat>` (or `Option<u64>`) is supported",
                            ));
                        }
                    }
                }
                _ => {}
            }
        }

        // Any other path is treated as a `#[derive(GdpChoice)]` enum type.
        if let Some(last) = path.segments.last() {
            if !matches!(last.arguments, PathArguments::None) {
                return Err(Error::new_spanned(
                    last,
                    "generic enum types are not supported; expected `Nat`, `Bool`, `UpTo<N>`, `Option<Nat>`, or a `GdpChoice` enum",
                ));
            }
        }
        Ok(Self::Choice(path))
    }

    pub fn rust_type(&self) -> TokenStream {
        match self {
            Self::Nat | Self::UpTo(_) | Self::FixedWord(_) => quote!(u64),
            Self::Int | Self::Decimal(_) => quote!(i64),
            Self::Bool => quote!(bool),
            Self::OptionNat => quote!(::core::option::Option<u64>),
            Self::Choice(path) | Self::Variant(path) => quote!(#path),
        }
    }

    pub fn ir_var_names(&self, name: &str) -> Vec<String> {
        match self {
            Self::OptionNat => vec![format!("{name}$some"), name.to_string()],
            Self::Int | Self::Decimal(_) => vec![name.to_string(), format!("{name}$neg")],
            Self::Variant(_) => vec![format!("{name}$tag"), format!("{name}$val")],
            _ => vec![name.to_string()],
        }
    }

    pub fn ir_bound_cond(&self, ir: &Path, name: &str) -> Option<TokenStream> {
        match self {
            Self::Nat | Self::Int | Self::Decimal(_) => None,
            Self::Bool => Some(quote! {
                #ir::C::le(#ir::E::var(#name), #ir::E::konst(1u64))
            }),
            Self::UpTo(n) => Some(quote! {
                #ir::C::le(#ir::E::var(#name), #ir::E::konst(#n))
            }),
            Self::FixedWord(bits) => {
                let max_val = (1u64 << (*bits as u32)) - 1u64;
                Some(quote! {
                    #ir::C::le(#ir::E::var(#name), #ir::E::konst(#max_val))
                })
            }
            Self::OptionNat => {
                let some_name = format!("{name}$some");
                Some(quote! {
                    #ir::C::le(#ir::E::var(#some_name), #ir::E::konst(1u64))
                })
            }
            Self::Choice(enum_path) => Some(quote! {
                #ir::C::lt(#ir::E::var(#name), #ir::E::konst(<#enum_path>::COUNT))
            }),
            Self::Variant(enum_path) => {
                let tag_name = format!("{name}$tag");
                Some(quote! {
                    #ir::C::lt(#ir::E::var(#tag_name), #ir::E::konst(<#enum_path>::COUNT))
                })
            }
        }
    }

    /// Runtime validation statement returning `Err(String)` when a bound fails.
    pub fn runtime_check_stmt(&self, access: TokenStream, name: &str) -> Option<TokenStream> {
        match self {
            Self::UpTo(n) => Some(quote! {
                if (#access) > #n {
                    return ::core::result::Result::Err(::std::format!(
                        "`{}` = {} exceeds UpTo<{}> bound",
                        #name,
                        (#access),
                        #n
                    ));
                }
            }),
            Self::FixedWord(bits) => {
                let max_val = (1u64 << (*bits as u32)) - 1u64;
                Some(quote! {
                    if (#access) > #max_val {
                        return ::core::result::Result::Err(::std::format!(
                            "`{}` = {} exceeds FixedWord<{}> bound ({})",
                            #name,
                            (#access),
                            #bits,
                            #max_val
                        ));
                    }
                })
            }
            Self::Choice(enum_path) => Some(quote! {
                if (#access).clone().as_u64() >= <#enum_path>::COUNT {
                    return ::core::result::Result::Err(::std::format!(
                        "`{}` discriminant {} is out of range for `{}` (COUNT = {})",
                        #name,
                        (#access).clone().as_u64(),
                        ::core::stringify!(#enum_path),
                        <#enum_path>::COUNT
                    ));
                }
            }),
            Self::Variant(enum_path) => Some(quote! {
                if (#access).tag() >= <#enum_path>::COUNT {
                    return ::core::result::Result::Err(::std::format!(
                        "`{}` tag {} is out of range for `{}` (COUNT = {})",
                        #name,
                        (#access).tag(),
                        ::core::stringify!(#enum_path),
                        <#enum_path>::COUNT
                    ));
                }
            }),
            Self::Nat | Self::Int | Self::Decimal(_) | Self::Bool | Self::OptionNat => None,
        }
    }

    /// Boolean runtime bound expression (for `allowed(&self, input) -> bool`).
    pub fn runtime_check_bool(&self, access: TokenStream) -> Option<TokenStream> {
        match self {
            Self::UpTo(n) => Some(quote!((#access) <= #n)),
            Self::FixedWord(bits) => {
                let max_val = (1u64 << (*bits as u32)) - 1u64;
                Some(quote!((#access) <= #max_val))
            }
            Self::Choice(enum_path) => Some(quote!((#access).clone().as_u64() < <#enum_path>::COUNT)),
            Self::Variant(enum_path) => Some(quote!((#access).tag() < <#enum_path>::COUNT)),
            Self::Nat | Self::Int | Self::Decimal(_) | Self::Bool | Self::OptionNat => None,
        }
    }

    /// Bind a struct field into the local native execution variable (`u64`, `i64`, `bool`, `Option<u64>`, or `Variant`).
    pub fn bind_local(&self, local_ident: &Ident, access: TokenStream) -> TokenStream {
        match self {
            Self::Nat | Self::UpTo(_) | Self::FixedWord(_) => quote!(let #local_ident: u64 = #access;),
            Self::Int | Self::Decimal(_) => quote!(let #local_ident: i64 = #access;),
            Self::Bool => quote!(let #local_ident: bool = #access;),
            Self::OptionNat => quote!(let #local_ident: ::core::option::Option<u64> = #access;),
            Self::Choice(_) => quote!(let #local_ident: u64 = (#access).clone().as_u64();),
            Self::Variant(enum_path) => quote!(let #local_ident: #enum_path = (#access).clone();),
        }
    }

    /// Convert an evaluated native expression back into the struct field's Rust type.
    #[allow(clippy::wrong_self_convention)]
    pub fn from_native_val(
        &self,
        val_expr: TokenStream,
        field_name: &str,
        fallible: bool,
    ) -> TokenStream {
        match self {
            Self::Nat
            | Self::Int
            | Self::Decimal(_)
            | Self::UpTo(_)
            | Self::FixedWord(_)
            | Self::Bool
            | Self::OptionNat
            | Self::Variant(_) => val_expr,
            Self::Choice(enum_path) => {
                if fallible {
                    quote! {
                        <#enum_path>::try_from_u64(#val_expr).ok_or_else(|| {
                            ::std::format!(
                                "state/output `{}` produced out-of-range discriminant for `{}`",
                                #field_name,
                                ::core::stringify!(#enum_path)
                            )
                        })?
                    }
                } else {
                    quote! {
                        <#enum_path>::try_from_u64(#val_expr).unwrap_or_else(|| {
                            ::core::panic!(
                                "output `{}` produced out-of-range discriminant for `{}`",
                                #field_name,
                                ::core::stringify!(#enum_path)
                            )
                        })
                    }
                }
            }
        }
    }

    /// Emit statements inserting this field into an IR scalar map (`BTreeMap` or `IndexMap`).
    pub fn insert_into_ir_map(
        &self,
        map_ident: &Ident,
        key_prefix: &str,
        field_name: &str,
        access: TokenStream,
    ) -> TokenStream {
        let full_name = format!("{key_prefix}{field_name}");
        match self {
            Self::Nat | Self::UpTo(_) | Self::FixedWord(_) => quote! {
                #map_ident.insert(::std::string::String::from(#full_name), #access);
            },
            Self::Int | Self::Decimal(_) => {
                let neg_name = format!("{full_name}$neg");
                quote! {
                    let __iv: i64 = #access;
                    if __iv >= 0 {
                        #map_ident.insert(::std::string::String::from(#full_name), __iv as u64);
                        #map_ident.insert(::std::string::String::from(#neg_name), 0u64);
                    } else {
                        #map_ident.insert(::std::string::String::from(#full_name), 0u64);
                        #map_ident.insert(::std::string::String::from(#neg_name), __iv.unsigned_abs());
                    }
                }
            }
            Self::Bool => quote! {
                #map_ident.insert(::std::string::String::from(#full_name), u64::from(#access));
            },
            Self::OptionNat => {
                let some_name = format!("{full_name}$some");
                quote! {
                    match #access {
                        ::core::option::Option::Some(__v) => {
                            #map_ident.insert(::std::string::String::from(#some_name), 1u64);
                            #map_ident.insert(::std::string::String::from(#full_name), __v);
                        }
                        ::core::option::Option::None => {
                            #map_ident.insert(::std::string::String::from(#some_name), 0u64);
                            #map_ident.insert(::std::string::String::from(#full_name), 0u64);
                        }
                    }
                }
            }
            Self::Choice(_) => quote! {
                #map_ident.insert(::std::string::String::from(#full_name), (#access).clone().as_u64());
            },
            Self::Variant(_) => {
                let tag_name = format!("{full_name}$tag");
                let val_name = format!("{full_name}$val");
                quote! {
                    let __vv = #access;
                    #map_ident.insert(::std::string::String::from(#tag_name), __vv.tag());
                    #map_ident.insert(::std::string::String::from(#val_name), __vv.payload());
                }
            }
        }
    }
}

/// A named typed field (`name: Type`).
#[derive(Clone, Debug)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: FieldType,
}

/// A declared map (`used: Map<Nat, Nat> = 0`).
#[derive(Clone, Debug)]
pub struct MapDecl {
    pub name: Ident,
    pub default_val: u64,
}

/// Parse comma- or semicolon-separated `name: Type` field declarations inside `{ ... }`.
pub fn parse_field_decls(input: ParseStream<'_>) -> Result<Vec<FieldDecl>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        let name: Ident = input.parse()?;
        let _: Token![:] = input.parse()?;
        let ty = FieldType::parse(input)?;
        out.push(FieldDecl { name, ty });
        if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        } else if input.peek(Token![;]) {
            let _: Token![;] = input.parse()?;
        } else if !input.is_empty() {
            return Err(Error::new(
                input.span(),
                "expected `,` or `;` between field declarations",
            ));
        }
    }
    Ok(out)
}

/// Parse `maps { used: Map<Nat, Nat> = 0, ... }`.
pub fn parse_map_decls(input: ParseStream<'_>) -> Result<Vec<MapDecl>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        let name: Ident = input.parse()?;
        let _: Token![:] = input.parse()?;
        let path: Path = input.parse()?;
        validate_map_type(&path)?;
        let default_val = if input.peek(Token![=]) {
            let _: Token![=] = input.parse()?;
            let lit: syn::LitInt = input.parse()?;
            lit.base10_parse::<u64>()?
        } else {
            0u64
        };
        out.push(MapDecl { name, default_val });
        if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        } else if input.peek(Token![;]) {
            let _: Token![;] = input.parse()?;
        } else if !input.is_empty() {
            return Err(Error::new(
                input.span(),
                "expected `,` or `;` between map declarations",
            ));
        }
    }
    Ok(out)
}

fn validate_map_type(path: &Path) -> Result<()> {
    if path.leading_colon.is_some() || path.segments.len() != 1 {
        return Err(Error::new_spanned(path, "expected `Map<Nat, Nat>`"));
    }
    let seg = &path.segments[0];
    if seg.ident != "Map" {
        return Err(Error::new_spanned(
            &seg.ident,
            "expected `Map<Nat, Nat>`",
        ));
    }
    let PathArguments::AngleBracketed(ab) = &seg.arguments else {
        return Err(Error::new_spanned(seg, "expected `Map<Nat, Nat>`"));
    };
    if ab.args.len() != 2 {
        return Err(Error::new_spanned(
            ab,
            "expected two type arguments in `Map<Nat, Nat>`",
        ));
    }
    for arg in &ab.args {
        let ok = matches!(
            arg,
            GenericArgument::Type(syn::Type::Path(tp))
                if tp.qself.is_none()
                    && tp.path.leading_colon.is_none()
                    && tp.path.segments.len() == 1
                    && matches!(tp.path.segments[0].ident.to_string().as_str(), "Nat" | "u64")
                    && matches!(tp.path.segments[0].arguments, PathArguments::None)
        );
        if !ok {
            return Err(Error::new(
                arg.span(),
                "`Map` keys and values must be `Nat` (or `u64`)",
            ));
        }
    }
    Ok(())
}
