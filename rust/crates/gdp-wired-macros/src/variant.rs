use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use syn::{Data, DeriveInput, Error, Fields, GenericArgument, PathArguments, Result, Type};

fn is_u64_or_nat_type(ty: &Type) -> bool {
    let Type::Path(tp) = ty else {
        return false;
    };
    if tp.qself.is_some() || tp.path.leading_colon.is_some() || tp.path.segments.len() != 1 {
        return false;
    }
    let seg = &tp.path.segments[0];
    let name = seg.ident.to_string();
    matches!(name.as_str(), "u64" | "Nat") && matches!(seg.arguments, PathArguments::None)
}

fn to_screaming_snake(s: &str) -> String {
    let mut out = String::new();
    let chars: Vec<char> = s.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        if c.is_ascii_uppercase() && i > 0 {
            let prev = chars[i - 1];
            let next_lower = chars.get(i + 1).is_some_and(|n| n.is_ascii_lowercase());
            if prev.is_ascii_lowercase() || prev.is_ascii_digit() || next_lower {
                out.push('_');
            }
        }
        out.push(c.to_ascii_uppercase());
    }
    out
}

/// Expansion logic for `#[derive(GdpVariant)]`.
///
/// Supports tagged enums whose variants are either unit (`Idle`) or carry a single `u64`
/// payload (`Deposit(u64)`), encoding cleanly into two IR naturals `(tag, payload)` with
/// `0 <= tag < COUNT`.
pub fn expand_gdp_variant(input: TokenStream) -> Result<TokenStream> {
    let ast: DeriveInput = syn::parse2(input)?;
    let name = &ast.ident;

    if !ast.generics.params.is_empty() {
        return Err(Error::new_spanned(
            &ast.generics,
            "`#[derive(GdpVariant)]` does not support generic enums",
        ));
    }

    let data_enum = match &ast.data {
        Data::Enum(e) => e,
        Data::Struct(s) => {
            return Err(Error::new_spanned(
                s.struct_token,
                "`#[derive(GdpVariant)]` can only be derived on `enum`s",
            ));
        }
        Data::Union(u) => {
            return Err(Error::new_spanned(
                u.union_token,
                "`#[derive(GdpVariant)]` can only be derived on `enum`s",
            ));
        }
    };

    if data_enum.variants.is_empty() {
        return Err(Error::new_spanned(
            name,
            "`#[derive(GdpVariant)]` requires at least one variant",
        ));
    }

    let mut variant_names = Vec::with_capacity(data_enum.variants.len());
    let mut tag_consts = Vec::with_capacity(data_enum.variants.len());
    let mut tag_arms = Vec::with_capacity(data_enum.variants.len());
    let mut payload_arms = Vec::with_capacity(data_enum.variants.len());
    let mut from_arms = Vec::with_capacity(data_enum.variants.len());

    for (idx, var) in data_enum.variants.iter().enumerate() {
        let vid = &var.ident;
        let idx_u64 = idx as u64;
        variant_names.push(vid.to_string());
        let const_ident = format_ident!("TAG_{}", to_screaming_snake(&vid.to_string()));
        tag_consts.push(quote!(pub const #const_ident: u64 = #idx_u64;));

        match &var.fields {
            Fields::Unit => {
                tag_arms.push(quote!(Self::#vid => #idx_u64,));
                payload_arms.push(quote!(Self::#vid => 0u64,));
                from_arms.push(quote!(#idx_u64 => ::core::option::Option::Some(Self::#vid),));
            }
            Fields::Unnamed(uf) => {
                if uf.unnamed.len() != 1 {
                    return Err(Error::new_spanned(
                        uf,
                        "`#[derive(GdpVariant)]` tuple variants must have exactly 1 `u64` payload field",
                    ));
                }
                let fty = &uf.unnamed.first().unwrap().ty;
                if !is_u64_or_nat_type(fty) {
                    // Also allow generic `Option` error message clarity
                    let _ = GenericArgument::Lifetime;
                    return Err(Error::new_spanned(
                        fty,
                        "`#[derive(GdpVariant)]` tuple variant payload must be `u64`",
                    ));
                }
                tag_arms.push(quote!(Self::#vid(_) => #idx_u64,));
                payload_arms.push(quote!(Self::#vid(v) => *v,));
                from_arms.push(quote!(#idx_u64 => ::core::option::Option::Some(Self::#vid(payload)),));
            }
            Fields::Named(nf) => {
                return Err(Error::new_spanned(
                    nf,
                    "`#[derive(GdpVariant)]` only supports unit variants (`Foo`) and single-`u64` tuple variants (`Bar(u64)`)",
                ));
            }
        }
    }

    let count = data_enum.variants.len() as u64;

    Ok(quote! {
        impl #name {
            pub const COUNT: u64 = #count;
            pub const NAMES: &'static [&'static str] = &[#(#variant_names),*];
            #(#tag_consts)*

            #[inline]
            pub const fn tag(&self) -> u64 {
                match self {
                    #(#tag_arms)*
                }
            }

            #[inline]
            pub const fn payload(&self) -> u64 {
                match self {
                    #(#payload_arms)*
                }
            }

            #[inline]
            pub const fn from_tag_payload(tag: u64, payload: u64) -> ::core::option::Option<Self> {
                match tag {
                    #(#from_arms)*
                    _ => ::core::option::Option::None,
                }
            }
        }
    })
}
