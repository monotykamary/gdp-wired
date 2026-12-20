use proc_macro2::TokenStream;
use quote::quote;
use syn::{Data, DeriveInput, Error, Expr, ExprLit, Fields, Lit, Result};

/// Expansion logic for `#[derive(GdpChoice)]`.
pub fn expand_gdp_choice(input: TokenStream) -> Result<TokenStream> {
    let ast: DeriveInput = syn::parse2(input)?;
    let name = &ast.ident;

    if !ast.generics.params.is_empty() {
        return Err(Error::new_spanned(
            &ast.generics,
            "`#[derive(GdpChoice)]` does not support generic enums",
        ));
    }

    let data_enum = match &ast.data {
        Data::Enum(e) => e,
        Data::Struct(s) => {
            return Err(Error::new_spanned(
                s.struct_token,
                "`#[derive(GdpChoice)]` can only be derived on C-like `enum`s",
            ));
        }
        Data::Union(u) => {
            return Err(Error::new_spanned(
                u.union_token,
                "`#[derive(GdpChoice)]` can only be derived on C-like `enum`s",
            ));
        }
    };

    if data_enum.variants.is_empty() {
        return Err(Error::new_spanned(
            name,
            "`#[derive(GdpChoice)]` requires at least one variant",
        ));
    }

    let mut variant_idents = Vec::with_capacity(data_enum.variants.len());
    let mut variant_names = Vec::with_capacity(data_enum.variants.len());
    let mut indices = Vec::with_capacity(data_enum.variants.len());

    for (idx, var) in data_enum.variants.iter().enumerate() {
        match &var.fields {
            Fields::Unit => {}
            Fields::Named(f) => {
                return Err(Error::new_spanned(
                    f,
                    "`#[derive(GdpChoice)]` only supports unit variants (C-like enums)",
                ));
            }
            Fields::Unnamed(f) => {
                return Err(Error::new_spanned(
                    f,
                    "`#[derive(GdpChoice)]` only supports unit variants (C-like enums)",
                ));
            }
        }

        let expected = idx as u64;
        if let Some((_, expr)) = &var.discriminant {
            let explicit_val = match expr {
                Expr::Lit(ExprLit {
                    lit: Lit::Int(li),
                    ..
                }) => li.base10_parse::<u64>().ok(),
                _ => None,
            };
            if explicit_val != Some(expected) {
                return Err(Error::new_spanned(
                    expr,
                    format!(
                        "`#[derive(GdpChoice)]` requires contiguous 0-based discriminants (expected `{expected}` for variant `{}`)",
                        var.ident
                    ),
                ));
            }
        }

        variant_idents.push(&var.ident);
        variant_names.push(var.ident.to_string());
        indices.push(expected);
    }

    let count = variant_idents.len() as u64;

    Ok(quote! {
        impl #name {
            pub const COUNT: u64 = #count;
            pub const NAMES: &'static [&'static str] = &[#(#variant_names),*];

            #[inline]
            pub const fn as_u64(self) -> u64 {
                match self {
                    #(Self::#variant_idents => #indices,)*
                }
            }

            #[inline]
            pub const fn try_from_u64(v: u64) -> ::core::option::Option<Self> {
                match v {
                    #(#indices => ::core::option::Option::Some(Self::#variant_idents),)*
                    _ => ::core::option::Option::None,
                }
            }
        }

        impl ::core::convert::From<#name> for u64 {
            #[inline]
            fn from(v: #name) -> u64 {
                v.as_u64()
            }
        }

        impl ::core::convert::TryFrom<u64> for #name {
            type Error = ::std::string::String;

            #[inline]
            fn try_from(v: u64) -> ::core::result::Result<Self, Self::Error> {
                Self::try_from_u64(v).ok_or_else(|| {
                    ::std::format!(
                        "invalid {} discriminant: {} (expected 0..{})",
                        ::core::stringify!(#name),
                        v,
                        Self::COUNT
                    )
                })
            }
        }
    })
}
