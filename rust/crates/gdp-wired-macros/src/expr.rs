use crate::types::FieldType;
use crate::util::ident_with_prefix;
use proc_macro2::{Span, TokenStream};
use quote::quote;
use std::collections::BTreeSet;
use syn::ext::IdentExt;
use syn::parse::ParseStream;
use syn::spanned::Spanned;
use syn::{braced, bracketed, parenthesized, Error, Ident, LitBool, LitInt, Path, Result, Token};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValKind {
    Nat,
    Int,
    Bool,
    Opt,
    Variant,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContextKind {
    Init,
    Pre,
    Assume,
    Flag(usize),
    Step,
    Law,
    StepLawWhen,
    StepLawThen,
    FunReturn,
    FunLaw,
}

#[derive(Clone, Debug)]
pub enum Expr {
    IntLit(u64, Span),
    BoolLit(bool, Span),
    OptNone(Span),
    OptSome(Box<Expr>, Span),
    Ident(Ident),
    Flag(Ident),
    EnumVariant(Path),
    Before(Ident),
    After(Ident),
    Out(Ident),
    Index {
        target: Box<Expr>,
        key: Box<Expr>,
        span: Span,
    },
    InState {
        after: bool,
        path: Vec<Ident>,
        span: Span,
    },
    UnaryNot(Box<Expr>, Span),
    UnaryNeg(Box<Expr>, Span),
    BinArith {
        op: ArithOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    DivMod {
        is_mod: bool,
        lhs: Box<Expr>,
        divisor: u64,
        span: Span,
    },
    MinMax {
        is_max: bool,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    Cmp {
        op: CmpOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    LogAnd(Box<Expr>, Box<Expr>, Span),
    LogOr(Box<Expr>, Box<Expr>, Span),
    Implies(Box<Expr>, Box<Expr>, Span),
    Forall {
        keys: Vec<Ident>,
        body: Box<Expr>,
        span: Span,
    },
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
        span: Span,
    },
    OptIsSome(Box<Expr>, Span),
    OptIsNone(Box<Expr>, Span),
    OptUnwrapOr(Box<Expr>, Box<Expr>, Span),
    OptValue(Box<Expr>, Span),
    IntAbs(Box<Expr>, Span),
    IntClamped(Box<Expr>, Span),
    IntIsNegative(Box<Expr>, Span),
    VariantCtor {
        path: Path,
        payload: Box<Expr>,
        span: Span,
    },
    VariantTag(Box<Expr>, Span),
    VariantPayload(Box<Expr>, Span),
}

impl Expr {
    pub fn span(&self) -> Span {
        match self {
            Self::IntLit(_, s)
            | Self::BoolLit(_, s)
            | Self::OptNone(s)
            | Self::OptSome(_, s)
            | Self::Index { span: s, .. }
            | Self::InState { span: s, .. }
            | Self::UnaryNot(_, s)
            | Self::UnaryNeg(_, s)
            | Self::BinArith { span: s, .. }
            | Self::DivMod { span: s, .. }
            | Self::MinMax { span: s, .. }
            | Self::Cmp { span: s, .. }
            | Self::LogAnd(_, _, s)
            | Self::LogOr(_, _, s)
            | Self::Implies(_, _, s)
            | Self::Forall { span: s, .. }
            | Self::If { span: s, .. }
            | Self::OptIsSome(_, s)
            | Self::OptIsNone(_, s)
            | Self::OptUnwrapOr(_, _, s)
            | Self::OptValue(_, s)
            | Self::IntAbs(_, s)
            | Self::IntClamped(_, s)
            | Self::IntIsNegative(_, s)
            | Self::VariantCtor { span: s, .. }
            | Self::VariantTag(_, s)
            | Self::VariantPayload(_, s) => *s,
            Self::Ident(i)
            | Self::Flag(i)
            | Self::Before(i)
            | Self::After(i)
            | Self::Out(i) => i.span(),
            Self::EnumVariant(p) => p
                .segments
                .first()
                .map(|s| s.ident.span())
                .unwrap_or_else(Span::call_site),
        }
    }

    pub fn parse(input: ParseStream<'_>) -> Result<Self> {
        parse_forall(input)
    }
}

/// Precedence 1 (lowest): `forall |k1, k2| body`
fn parse_forall(input: ParseStream<'_>) -> Result<Expr> {
    if input.peek(Ident) && input.peek2(Token![|]) {
        let fork = input.fork();
        let kw: Ident = fork.parse()?;
        if kw == "forall" {
            let kw: Ident = input.parse()?;
            let _: Token![|] = input.parse()?;
            let mut keys = Vec::new();
            while !input.peek(Token![|]) {
                let k: Ident = input.parse()?;
                keys.push(k);
                if input.peek(Token![,]) {
                    let _: Token![,] = input.parse()?;
                } else {
                    break;
                }
            }
            let _: Token![|] = input.parse()?;
            if keys.is_empty() {
                return Err(Error::new(
                    kw.span(),
                    "`forall` requires at least one bound variable, e.g. `forall |k| ...`",
                ));
            }
            let body = parse_forall(input)?;
            return Ok(Expr::Forall {
                keys,
                body: Box::new(body),
                span: kw.span(),
            });
        }
    }
    parse_implies(input)
}

/// Precedence 2: `a => b` (right-associative)
fn parse_implies(input: ParseStream<'_>) -> Result<Expr> {
    let lhs = parse_or(input)?;
    if input.peek(Token![=>]) {
        let arrow: Token![=>] = input.parse()?;
        let rhs = parse_implies(input)?;
        return Ok(Expr::Implies(Box::new(lhs), Box::new(rhs), arrow.span()));
    }
    Ok(lhs)
}

/// Precedence 3: `a || b`
fn parse_or(input: ParseStream<'_>) -> Result<Expr> {
    let mut lhs = parse_and(input)?;
    while input.peek(Token![||]) {
        let op: Token![||] = input.parse()?;
        let rhs = parse_and(input)?;
        lhs = Expr::LogOr(Box::new(lhs), Box::new(rhs), op.span());
    }
    Ok(lhs)
}

/// Precedence 4: `a && b`
fn parse_and(input: ParseStream<'_>) -> Result<Expr> {
    let mut lhs = parse_cmp(input)?;
    while input.peek(Token![&&]) {
        let op: Token![&&] = input.parse()?;
        let rhs = parse_cmp(input)?;
        lhs = Expr::LogAnd(Box::new(lhs), Box::new(rhs), op.span());
    }
    Ok(lhs)
}

/// Precedence 5: `<`, `<=`, `>`, `>=`, `==`, `!=` (non-associative)
fn parse_cmp(input: ParseStream<'_>) -> Result<Expr> {
    let lhs = parse_add(input)?;
    let op = if input.peek(Token![<=]) {
        let t: Token![<=] = input.parse()?;
        Some((CmpOp::Le, t.span()))
    } else if input.peek(Token![>=]) {
        let t: Token![>=] = input.parse()?;
        Some((CmpOp::Ge, t.span()))
    } else if input.peek(Token![==]) {
        let t: Token![==] = input.parse()?;
        Some((CmpOp::Eq, t.span()))
    } else if input.peek(Token![!=]) {
        let t: Token![!=] = input.parse()?;
        Some((CmpOp::Ne, t.span()))
    } else if input.peek(Token![<]) {
        let t: Token![<] = input.parse()?;
        Some((CmpOp::Lt, t.span()))
    } else if input.peek(Token![>]) {
        let t: Token![>] = input.parse()?;
        Some((CmpOp::Gt, t.span()))
    } else {
        None
    };

    if let Some((op, span)) = op {
        let rhs = parse_add(input)?;
        if input.peek(Token![<=])
            || input.peek(Token![>=])
            || input.peek(Token![==])
            || input.peek(Token![!=])
            || input.peek(Token![<])
            || input.peek(Token![>])
        {
            return Err(Error::new(
                input.span(),
                "chained comparisons are not supported; combine them with `&&`",
            ));
        }
        return Ok(Expr::Cmp {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            span,
        });
    }
    Ok(lhs)
}

/// Precedence 6: `+`, `-`
fn parse_add(input: ParseStream<'_>) -> Result<Expr> {
    let mut lhs = parse_mul(input)?;
    loop {
        if input.peek(Token![+]) {
            let t: Token![+] = input.parse()?;
            let rhs = parse_mul(input)?;
            lhs = Expr::BinArith {
                op: ArithOp::Add,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: t.span(),
            };
        } else if input.peek(Token![-]) && !input.peek(Token![->]) {
            let t: Token![-] = input.parse()?;
            let rhs = parse_mul(input)?;
            lhs = Expr::BinArith {
                op: ArithOp::Sub,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: t.span(),
            };
        } else {
            break;
        }
    }
    Ok(lhs)
}

/// Precedence 7: `*`, `/` (by const), `%` (by const)
fn parse_mul(input: ParseStream<'_>) -> Result<Expr> {
    let mut lhs = parse_unary(input)?;
    loop {
        if input.peek(Token![*]) {
            let t: Token![*] = input.parse()?;
            let rhs = parse_unary(input)?;
            lhs = Expr::BinArith {
                op: ArithOp::Mul,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: t.span(),
            };
        } else if input.peek(Token![/]) {
            let t: Token![/] = input.parse()?;
            let divisor = parse_positive_const_divisor(input)?;
            lhs = Expr::DivMod {
                is_mod: false,
                lhs: Box::new(lhs),
                divisor,
                span: t.span(),
            };
        } else if input.peek(Token![%]) {
            let t: Token![%] = input.parse()?;
            let divisor = parse_positive_const_divisor(input)?;
            lhs = Expr::DivMod {
                is_mod: true,
                lhs: Box::new(lhs),
                divisor,
                span: t.span(),
            };
        } else {
            break;
        }
    }
    Ok(lhs)
}

fn parse_positive_const_divisor(input: ParseStream<'_>) -> Result<u64> {
    if !input.peek(LitInt) {
        return Err(Error::new(
            input.span(),
            "division/modulo requires a positive constant integer literal divisor (k >= 1)",
        ));
    }
    let lit: LitInt = input.parse()?;
    let k = lit.base10_parse::<u64>()?;
    if k == 0 {
        return Err(Error::new(
            lit.span(),
            "divisor must be at least 1 (division/modulo by 0 is not allowed)",
        ));
    }
    Ok(k)
}

/// Precedence 8: unary `!`, unary `-` (for signed `Int`/`Decimal` expressions)
fn parse_unary(input: ParseStream<'_>) -> Result<Expr> {
    if input.peek(Token![!]) {
        let bang: Token![!] = input.parse()?;
        let inner = parse_unary(input)?;
        return Ok(Expr::UnaryNot(Box::new(inner), bang.span()));
    }
    if input.peek(Token![-]) {
        let minus: Token![-] = input.parse()?;
        let inner = parse_unary(input)?;
        return Ok(Expr::UnaryNeg(Box::new(inner), minus.span()));
    }
    parse_postfix(input)
}

/// Precedence 9: `.field`, `.method(args)`, `[key]`
fn parse_postfix(input: ParseStream<'_>) -> Result<Expr> {
    let mut expr = parse_primary(input)?;
    loop {
        if input.peek(syn::token::Bracket) {
            let content;
            let bracket = bracketed!(content in input);
            let key = Expr::parse(&content)?;
            if !content.is_empty() {
                return Err(Error::new(
                    content.span(),
                    "unexpected trailing tokens inside map index `[...]`",
                ));
            }
            expr = Expr::Index {
                target: Box::new(expr),
                key: Box::new(key),
                span: bracket.span.join(),
            };
        } else if input.peek(Token![.]) {
            let dot: Token![.] = input.parse()?;
            let member: Ident = input.call(Ident::parse_any)?;
            if input.peek(syn::token::Paren) {
                let args_buf;
                let _paren = parenthesized!(args_buf in input);
                let method_name = member.to_string();
                match method_name.as_str() {
                    "div_by" | "mod_by" => {
                        let k = parse_positive_const_divisor(&args_buf)?;
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                format!("`{method_name}` takes exactly one constant divisor"),
                            ));
                        }
                        expr = Expr::DivMod {
                            is_mod: method_name == "mod_by",
                            lhs: Box::new(expr),
                            divisor: k,
                            span: member.span(),
                        };
                    }
                    "min" | "max" => {
                        let arg = Expr::parse(&args_buf)?;
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                format!("`.{method_name}(other)` takes exactly one argument"),
                            ));
                        }
                        expr = Expr::MinMax {
                            is_max: method_name == "max",
                            lhs: Box::new(expr),
                            rhs: Box::new(arg),
                            span: member.span(),
                        };
                    }
                    "is_some" => {
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.is_some()` takes no arguments",
                            ));
                        }
                        expr = Expr::OptIsSome(Box::new(expr), member.span());
                    }
                    "is_none" => {
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.is_none()` takes no arguments",
                            ));
                        }
                        expr = Expr::OptIsNone(Box::new(expr), member.span());
                    }
                    "unwrap_or" => {
                        let default_expr = Expr::parse(&args_buf)?;
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.unwrap_or(default)` takes exactly one argument",
                            ));
                        }
                        expr = Expr::OptUnwrapOr(
                            Box::new(expr),
                            Box::new(default_expr),
                            member.span(),
                        );
                    }
                    "unwrap_or_default" => {
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.unwrap_or_default()` takes no arguments",
                            ));
                        }
                        expr = Expr::OptUnwrapOr(
                            Box::new(expr),
                            Box::new(Expr::IntLit(0, member.span())),
                            member.span(),
                        );
                    }
                    "value" => {
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.value()` takes no arguments",
                            ));
                        }
                        expr = Expr::OptValue(Box::new(expr), member.span());
                    }
                    "abs" => {
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.abs()` takes no arguments",
                            ));
                        }
                        expr = Expr::IntAbs(Box::new(expr), member.span());
                    }
                    "clamped" => {
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.clamped()` takes no arguments",
                            ));
                        }
                        expr = Expr::IntClamped(Box::new(expr), member.span());
                    }
                    "is_negative" => {
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.is_negative()` takes no arguments",
                            ));
                        }
                        expr = Expr::IntIsNegative(Box::new(expr), member.span());
                    }
                    "tag" => {
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.tag()` takes no arguments",
                            ));
                        }
                        expr = Expr::VariantTag(Box::new(expr), member.span());
                    }
                    "payload" => {
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "`.payload()` takes no arguments",
                            ));
                        }
                        expr = Expr::VariantPayload(Box::new(expr), member.span());
                    }
                    "in_state" => {
                        let is_after = match &expr {
                            Expr::Ident(base) if base == "after" || base == "next" => true,
                            Expr::Ident(base) if base == "before" => false,
                            _ => {
                                return Err(Error::new(
                                    member.span(),
                                    "`.in_state(...)` is only valid as `in_state(State)`, `before.in_state(State)`, or `after.in_state(State)`",
                                ));
                            }
                        };
                        let state_path = parse_state_path(&args_buf)?;
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "unexpected tokens inside `in_state(...)`",
                            ));
                        }
                        expr = Expr::InState {
                            after: is_after,
                            path: state_path,
                            span: member.span(),
                        };
                    }
                    other => {
                        return Err(Error::new(
                            member.span(),
                            format!(
                                "unsupported method `.{other}(...)`; supported methods are `div_by`, `mod_by`, `min`, `max`, `is_some`, `is_none`, `unwrap_or`, `unwrap_or_default`, `value`, `abs`, `clamped`, `is_negative`, `tag`, `payload`"
                            ),
                        ));
                    }
                }
            } else {
                // Field access: `before.x`, `after.x`, `next.x`, `out.x`
                match expr {
                    Expr::Ident(ref base) if base == "before" => {
                        expr = Expr::Before(member);
                    }
                    Expr::Ident(ref base) if base == "after" || base == "next" => {
                        expr = Expr::After(member);
                    }
                    Expr::Ident(ref base) if base == "out" => {
                        expr = Expr::Out(member);
                    }
                    _ => {
                        return Err(Error::new(
                            dot.span,
                            format!(
                                "unsupported field access `.{member}`; field access is supported on `before.<var>`, `after.<var>`, `next.<var>`, and `out.<field>`"
                            ),
                        ));
                    }
                }
            }
        } else {
            break;
        }
    }
    Ok(expr)
}

fn parse_state_path(input: ParseStream<'_>) -> Result<Vec<Ident>> {
    let mut parts = Vec::new();
    let first: Ident = input.parse()?;
    parts.push(first);
    while input.peek(Token![::]) {
        let _: Token![::] = input.parse()?;
        let seg: Ident = input.parse()?;
        parts.push(seg);
    }
    Ok(parts)
}

/// Precedence 10: primary expressions
fn parse_primary(input: ParseStream<'_>) -> Result<Expr> {
    // `if cond { then } else { els }`
    if input.peek(Token![if]) {
        return parse_if_expr(input);
    }

    // Parenthesized expression
    if input.peek(syn::token::Paren) {
        let content;
        let _paren = parenthesized!(content in input);
        let inner = Expr::parse(&content)?;
        if !content.is_empty() {
            return Err(Error::new(
                content.span(),
                "unexpected trailing tokens inside parentheses",
            ));
        }
        return Ok(inner);
    }

    // Integer literal
    if input.peek(LitInt) {
        let lit: LitInt = input.parse()?;
        let v = lit.base10_parse::<u64>()?;
        return Ok(Expr::IntLit(v, lit.span()));
    }

    // Boolean literal
    if input.peek(LitBool) {
        let lit: LitBool = input.parse()?;
        return Ok(Expr::BoolLit(lit.value, lit.span()));
    }

    // Path: `x`, `flag::admit`, `Role::Admin`, `min(a, b)`, `max(a, b)`, `implies(a, b)`, `Some(x)`, `None`, `in_state(S)`
    if input.peek(Token![::])
        || input.peek(Ident)
        || input.peek(Token![self])
        || input.peek(Token![super])
        || input.peek(Token![crate])
    {
        let path = Path::parse_mod_style(input)?;
        if path.leading_colon.is_none() && path.segments.len() == 1 {
            let ident = path.segments[0].ident.clone();
            let name = ident.to_string();

            if input.peek(syn::token::Paren) {
                let args_buf;
                let _paren = parenthesized!(args_buf in input);
                match name.as_str() {
                    "min" | "max" => {
                        let args = parse_expr_args(&args_buf)?;
                        if args.len() < 2 {
                            return Err(Error::new(
                                ident.span(),
                                format!("`{name}(...)` requires at least 2 arguments"),
                            ));
                        }
                        let is_max = name == "max";
                        let mut iter = args.into_iter();
                        let mut acc = iter.next().unwrap();
                        for next_arg in iter {
                            acc = Expr::MinMax {
                                is_max,
                                lhs: Box::new(acc),
                                rhs: Box::new(next_arg),
                                span: ident.span(),
                            };
                        }
                        return Ok(acc);
                    }
                    "implies" => {
                        let args = parse_expr_args(&args_buf)?;
                        if args.len() != 2 {
                            return Err(Error::new(
                                ident.span(),
                                "`implies(a, b)` requires exactly 2 arguments",
                            ));
                        }
                        let mut iter = args.into_iter();
                        let a = iter.next().unwrap();
                        let b = iter.next().unwrap();
                        return Ok(Expr::Implies(Box::new(a), Box::new(b), ident.span()));
                    }
                    "Some" => {
                        let args = parse_expr_args(&args_buf)?;
                        if args.len() != 1 {
                            return Err(Error::new(
                                ident.span(),
                                "`Some(value)` requires exactly 1 argument",
                            ));
                        }
                        let v = args.into_iter().next().unwrap();
                        return Ok(Expr::OptSome(Box::new(v), ident.span()));
                    }
                    "in_state" => {
                        let state_path = parse_state_path(&args_buf)?;
                        if !args_buf.is_empty() {
                            return Err(Error::new(
                                args_buf.span(),
                                "unexpected trailing tokens in `in_state(...)`",
                            ));
                        }
                        return Ok(Expr::InState {
                            after: false,
                            path: state_path,
                            span: ident.span(),
                        });
                    }
                    other => {
                        return Err(Error::new(
                            ident.span(),
                            format!(
                                "unknown function `{other}`; supported functions are `min`, `max`, `implies`, `Some`, `in_state`"
                            ),
                        ));
                    }
                }
            }

            if name == "None" {
                return Ok(Expr::OptNone(ident.span()));
            }
            return Ok(Expr::Ident(ident));
        }

        // `flag::name`
        if path.leading_colon.is_none()
            && path.segments.len() == 2
            && path.segments[0].ident == "flag"
        {
            return Ok(Expr::Flag(path.segments[1].ident.clone()));
        }

        // `Option::None` / `Option::Some(x)`
        if path.leading_colon.is_none()
            && path.segments.len() == 2
            && path.segments[0].ident == "Option"
        {
            let seg1 = &path.segments[1].ident;
            if seg1 == "None" {
                return Ok(Expr::OptNone(seg1.span()));
            }
            if seg1 == "Some" && input.peek(syn::token::Paren) {
                let args_buf;
                let _paren = parenthesized!(args_buf in input);
                let args = parse_expr_args(&args_buf)?;
                if args.len() != 1 {
                    return Err(Error::new(
                        seg1.span(),
                        "`Option::Some(value)` requires exactly 1 argument",
                    ));
                }
                return Ok(Expr::OptSome(
                    Box::new(args.into_iter().next().unwrap()),
                    seg1.span(),
                ));
            }
        }

        // Tagged variant constructor: `Action::Deposit(amt)`
        if input.peek(syn::token::Paren) {
            let args_buf;
            let _paren = parenthesized!(args_buf in input);
            let args = parse_expr_args(&args_buf)?;
            if args.len() != 1 {
                return Err(Error::new(
                    path.span(),
                    "tagged variant constructor requires exactly 1 `Nat` payload argument",
                ));
            }
            let span = path.span();
            return Ok(Expr::VariantCtor {
                path,
                payload: Box::new(args.into_iter().next().unwrap()),
                span,
            });
        }

        return Ok(Expr::EnumVariant(path));
    }

    Err(Error::new(
        input.span(),
        "expected an expression (identifier, integer/boolean literal, `if`, `forall`, `min`/`max`, or parenthesized expression)",
    ))
}

fn parse_if_expr(input: ParseStream<'_>) -> Result<Expr> {
    let if_tok: Token![if] = input.parse()?;
    let cond = Expr::parse(input)?;
    let then_buf;
    let _brace = braced!(then_buf in input);
    let then_br = Expr::parse(&then_buf)?;
    if !then_buf.is_empty() {
        return Err(Error::new(
            then_buf.span(),
            "unexpected trailing tokens in `if` branch",
        ));
    }
    let _: Token![else] = input.parse()?;
    let else_br = if input.peek(Token![if]) {
        parse_if_expr(input)?
    } else {
        let else_buf;
        let _brace = braced!(else_buf in input);
        let e = Expr::parse(&else_buf)?;
        if !else_buf.is_empty() {
            return Err(Error::new(
                else_buf.span(),
                "unexpected trailing tokens in `else` branch",
            ));
        }
        e
    };
    Ok(Expr::If {
        cond: Box::new(cond),
        then_br: Box::new(then_br),
        else_br: Box::new(else_br),
        span: if_tok.span,
    })
}

fn parse_expr_args(input: ParseStream<'_>) -> Result<Vec<Expr>> {
    let mut args = Vec::new();
    while !input.is_empty() {
        args.push(Expr::parse(input)?);
        if input.peek(Token![,]) {
            let _: Token![,] = input.parse()?;
        } else {
            break;
        }
    }
    if !input.is_empty() {
        return Err(Error::new(
            input.span(),
            "expected `,` between function arguments",
        ));
    }
    Ok(args)
}

/// Scope information for validating and lowering expressions.
#[derive(Clone, Debug, Default)]
pub struct Scope {
    pub params: Vec<(String, FieldType)>,
    pub inputs: Vec<(String, FieldType)>,
    pub state: Vec<(String, FieldType)>,
    pub maps: Vec<(String, u64)>,
    pub flags: Vec<String>,
    pub outputs: Vec<(String, FieldType)>,
    /// For `gdp_chart!`: path (e.g. "Draft", "Active", "Active::Paid") -> sorted leaf indices.
    pub chart_states: Vec<(String, Vec<u64>)>,
    /// For `gdp_chart!`: bare leaf name -> leaf index.
    pub chart_bare_leaves: Vec<(String, u64)>,
    /// Maps that have a `MapUpdate::Each` update (requiring runtime default tracking).
    pub dynamic_map_defaults: BTreeSet<String>,
}

impl Scope {
    pub fn find_param(&self, name: &str) -> Option<&FieldType> {
        self.params.iter().find(|(n, _)| n == name).map(|(_, t)| t)
    }
    pub fn find_input(&self, name: &str) -> Option<&FieldType> {
        self.inputs.iter().find(|(n, _)| n == name).map(|(_, t)| t)
    }
    pub fn find_state(&self, name: &str) -> Option<&FieldType> {
        self.state.iter().find(|(n, _)| n == name).map(|(_, t)| t)
    }
    pub fn find_map(&self, name: &str) -> Option<u64> {
        self.maps.iter().find(|(n, _)| n == name).map(|(_, d)| *d)
    }
    pub fn find_flag_index(&self, name: &str) -> Option<usize> {
        self.flags.iter().position(|n| n == name)
    }
    pub fn find_output(&self, name: &str) -> Option<&FieldType> {
        self.outputs.iter().find(|(n, _)| n == name).map(|(_, t)| t)
    }
    pub fn find_chart_state(&self, path: &str) -> Option<&[u64]> {
        self.chart_states
            .iter()
            .find(|(p, _)| p == path)
            .map(|(_, v)| v.as_slice())
    }
    pub fn find_chart_bare_leaf(&self, name: &str) -> Option<u64> {
        self.chart_bare_leaves
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| *v)
    }

    pub fn field_val_kind(ty: &FieldType) -> ValKind {
        match ty {
            FieldType::Nat | FieldType::UpTo(_) | FieldType::FixedWord(_) | FieldType::Choice(_) => {
                ValKind::Nat
            }
            FieldType::Int | FieldType::Decimal(_) => ValKind::Int,
            FieldType::Bool => ValKind::Bool,
            FieldType::OptionNat => ValKind::Opt,
            FieldType::Variant(_) => ValKind::Variant,
        }
    }
}

#[derive(Clone, Debug)]
enum ResolvedRef {
    BoundVar(String, Ident),
    Param(String, FieldType),
    Input(String, FieldType),
    State {
        name: String,
        ty: FieldType,
        after: bool,
    },
    Output(String, FieldType),
    Flag(String),
    ChartLeafConst(u64),
}

impl ResolvedRef {
    fn val_kind(&self) -> ValKind {
        match self {
            Self::BoundVar(_, _) | Self::ChartLeafConst(_) => ValKind::Nat,
            Self::Flag(_) => ValKind::Bool,
            Self::Param(_, ty)
            | Self::Input(_, ty)
            | Self::State { ty, .. }
            | Self::Output(_, ty) => Scope::field_val_kind(ty),
        }
    }

    fn ir_scalar_name(&self) -> Option<String> {
        match self {
            Self::BoundVar(n, _) | Self::Param(n, _) | Self::Input(n, _) => Some(n.clone()),
            Self::State { name, after, .. } => {
                if *after {
                    Some(format!("{name}'"))
                } else {
                    Some(name.clone())
                }
            }
            Self::Output(n, _) => Some(format!("out.{n}")),
            Self::Flag(_) | Self::ChartLeafConst(_) => None,
        }
    }

    fn ir_opt_names(&self) -> Option<(String, String)> {
        match self {
            Self::Param(n, FieldType::OptionNat) | Self::Input(n, FieldType::OptionNat) => {
                Some((format!("{n}$some"), n.clone()))
            }
            Self::State {
                name,
                ty: FieldType::OptionNat,
                after,
            } => {
                if *after {
                    Some((format!("{name}$some'"), format!("{name}'")))
                } else {
                    Some((format!("{name}$some"), name.clone()))
                }
            }
            Self::Output(n, FieldType::OptionNat) => {
                Some((format!("out.{n}$some"), format!("out.{n}")))
            }
            _ => None,
        }
    }

    fn ir_int_names(&self) -> Option<(String, String)> {
        match self {
            Self::Param(n, FieldType::Int | FieldType::Decimal(_))
            | Self::Input(n, FieldType::Int | FieldType::Decimal(_)) => {
                Some((n.clone(), format!("{n}$neg")))
            }
            Self::State {
                name,
                ty: FieldType::Int | FieldType::Decimal(_),
                after,
            } => {
                if *after {
                    Some((format!("{name}'"), format!("{name}$neg'")))
                } else {
                    Some((name.clone(), format!("{name}$neg")))
                }
            }
            Self::Output(n, FieldType::Int | FieldType::Decimal(_)) => {
                Some((format!("out.{n}"), format!("out.{n}$neg")))
            }
            _ => None,
        }
    }

    fn ir_variant_names(&self) -> Option<(String, String)> {
        match self {
            Self::Param(n, FieldType::Variant(_)) | Self::Input(n, FieldType::Variant(_)) => {
                Some((format!("{n}$tag"), format!("{n}$val")))
            }
            Self::State {
                name,
                ty: FieldType::Variant(_),
                after,
            } => {
                if *after {
                    Some((format!("{name}$tag'"), format!("{name}$val'")))
                } else {
                    Some((format!("{name}$tag"), format!("{name}$val")))
                }
            }
            Self::Output(n, FieldType::Variant(_)) => {
                Some((format!("out.{n}$tag"), format!("out.{n}$val")))
            }
            _ => None,
        }
    }

    fn rust_ident(&self) -> Option<TokenStream> {
        match self {
            Self::BoundVar(_, id) => Some(quote!(#id)),
            Self::Param(n, _) => {
                let id = ident_with_prefix("__gdp_p_", n, Span::call_site());
                Some(quote!(#id))
            }
            Self::Input(n, _) => {
                let id = ident_with_prefix("__gdp_i_", n, Span::call_site());
                Some(quote!(#id))
            }
            Self::State { name, after: false, .. } => {
                let id = ident_with_prefix("__gdp_s_", name, Span::call_site());
                Some(quote!(#id))
            }
            Self::Flag(n) => {
                let id = ident_with_prefix("__gdp_f_", n, Span::call_site());
                Some(quote!(#id))
            }
            Self::ChartLeafConst(v) => Some(quote!(#v)),
            Self::State { after: true, .. } | Self::Output(_, _) => None,
        }
    }
}

fn resolve_ident(
    ident: &Ident,
    scope: &Scope,
    ctx: ContextKind,
    bound: &[(String, Ident)],
) -> Result<ResolvedRef> {
    let name = ident.to_string();

    // 1. Bound forall / each variables shadow outer names.
    for (bname, bident) in bound.iter().rev() {
        if bname == &name {
            return Ok(ResolvedRef::BoundVar(bname.clone(), bident.clone()));
        }
    }

    // 2. Params
    if let Some(ty) = scope.find_param(&name) {
        return Ok(ResolvedRef::Param(name, ty.clone()));
    }

    // 3. Inputs
    if let Some(ty) = scope.find_input(&name) {
        return match ctx {
            ContextKind::Init => Err(Error::new(
                ident.span(),
                format!("input variable `{name}` cannot be referenced in a state initializer (only params are in scope)"),
            )),
            ContextKind::Pre => Err(Error::new(
                ident.span(),
                format!("input variable `{name}` cannot be referenced in `pre` (only params are in scope)"),
            )),
            ContextKind::Law => Err(Error::new(
                ident.span(),
                format!("input variable `{name}` cannot be referenced in a state law (laws may only reference params, state, and maps)"),
            )),
            ContextKind::Assume
            | ContextKind::Flag(_)
            | ContextKind::Step
            | ContextKind::StepLawWhen
            | ContextKind::StepLawThen
            | ContextKind::FunReturn
            | ContextKind::FunLaw => Ok(ResolvedRef::Input(name, ty.clone())),
        };
    }

    // 4. State
    if let Some(ty) = scope.find_state(&name) {
        return match ctx {
            ContextKind::Init => Err(Error::new(
                ident.span(),
                format!("state variable `{name}` cannot be referenced in a state initializer (only params are in scope)"),
            )),
            ContextKind::Pre => Err(Error::new(
                ident.span(),
                format!("state variable `{name}` cannot be referenced in `pre` (only params are in scope)"),
            )),
            ContextKind::FunReturn | ContextKind::FunLaw => Err(Error::new(
                ident.span(),
                format!("unknown identifier `{name}`"),
            )),
            ContextKind::Assume
            | ContextKind::Flag(_)
            | ContextKind::Step
            | ContextKind::Law
            | ContextKind::StepLawWhen
            | ContextKind::StepLawThen => Ok(ResolvedRef::State {
                name,
                ty: ty.clone(),
                after: false,
            }),
        };
    }

    // 5. Maps cannot be used as bare scalars
    if scope.find_map(&name).is_some() {
        return Err(Error::new(
            ident.span(),
            format!("map `{name}` must be indexed as `{name}[key]`"),
        ));
    }

    // 6. Flags
    if let Some(fidx) = scope.find_flag_index(&name) {
        return resolve_flag_ref(ident, &name, fidx, ctx);
    }

    // 7. `<state>_next` shorthand inside `step_law` `then`
    if let Some(base) = name.strip_suffix("_next") {
        if let Some(ty) = scope.find_state(base) {
            return match ctx {
                ContextKind::StepLawThen => Ok(ResolvedRef::State {
                    name: base.to_string(),
                    ty: ty.clone(),
                    after: true,
                }),
                ContextKind::StepLawWhen => Err(Error::new(
                    ident.span(),
                    format!("post-state reference `{name}` is not allowed in `when` (only inside `then`)"),
                )),
                _ => Err(Error::new(
                    ident.span(),
                    format!("post-state reference `{name}` is only allowed inside `step_law`'s `then` clause"),
                )),
            };
        }
    }

    // 8. Chart bare leaf state names (e.g. `phase == Submitted`)
    if let Some(idx) = scope.find_chart_bare_leaf(&name) {
        return Ok(ResolvedRef::ChartLeafConst(idx));
    }

    Err(Error::new(
        ident.span(),
        format!("unknown identifier `{name}`"),
    ))
}

fn resolve_flag_ref(
    ident: &Ident,
    name: &str,
    fidx: usize,
    ctx: ContextKind,
) -> Result<ResolvedRef> {
    match ctx {
        ContextKind::Init | ContextKind::Pre => Err(Error::new(
            ident.span(),
            format!("flag `{name}` is not in scope in initializers or `pre`"),
        )),
        ContextKind::Law => Err(Error::new(
            ident.span(),
            format!("flag `{name}` cannot be referenced in a state law (laws may only reference params, state, and maps)"),
        )),
        ContextKind::Flag(cur_idx) if fidx >= cur_idx => Err(Error::new(
            ident.span(),
            format!("flag `{name}` cannot be referenced before it is declared"),
        )),
        ContextKind::FunReturn | ContextKind::FunLaw => Err(Error::new(
            ident.span(),
            "flags are not supported in `gdp_fun!`",
        )),
        ContextKind::Flag(_)
        | ContextKind::Assume
        | ContextKind::Step
        | ContextKind::StepLawWhen
        | ContextKind::StepLawThen => Ok(ResolvedRef::Flag(name.to_string())),
    }
}

fn resolve_before(ident: &Ident, scope: &Scope, ctx: ContextKind) -> Result<ResolvedRef> {
    if !matches!(ctx, ContextKind::StepLawWhen | ContextKind::StepLawThen) {
        return Err(Error::new(
            ident.span(),
            format!("`before.{ident}` is only allowed inside `step_law`"),
        ));
    }
    let name = ident.to_string();
    if let Some(ty) = scope.find_state(&name) {
        return Ok(ResolvedRef::State {
            name,
            ty: ty.clone(),
            after: false,
        });
    }
    if let Some(ty) = scope.find_param(&name) {
        return Ok(ResolvedRef::Param(name, ty.clone()));
    }
    if let Some(ty) = scope.find_input(&name) {
        return Ok(ResolvedRef::Input(name, ty.clone()));
    }
    if scope.find_flag_index(&name).is_some() {
        return Ok(ResolvedRef::Flag(name));
    }
    if scope.find_map(&name).is_some() {
        return Err(Error::new(
            ident.span(),
            format!("map `before.{name}` must be indexed as `before.{name}[key]`"),
        ));
    }
    Err(Error::new(
        ident.span(),
        format!("unknown variable `{name}` in `before.{name}`"),
    ))
}

fn resolve_after(ident: &Ident, scope: &Scope, ctx: ContextKind) -> Result<ResolvedRef> {
    if ctx != ContextKind::StepLawThen {
        return Err(Error::new(
            ident.span(),
            format!("`after.{ident}` / `next.{ident}` is only allowed inside `step_law`'s `then` clause"),
        ));
    }
    let name = ident.to_string();
    if let Some(ty) = scope.find_state(&name) {
        return Ok(ResolvedRef::State {
            name,
            ty: ty.clone(),
            after: true,
        });
    }
    if scope.find_map(&name).is_some() {
        return Err(Error::new(
            ident.span(),
            format!("map `after.{name}` must be indexed as `after.{name}[key]`"),
        ));
    }
    if scope.find_param(&name).is_some() || scope.find_input(&name).is_some() {
        return Err(Error::new(
            ident.span(),
            format!("cannot use `after.{name}`: `{name}` is not a state variable (only state variables and maps have post-step values)"),
        ));
    }
    Err(Error::new(
        ident.span(),
        format!("unknown state variable `{name}` in `after.{name}`"),
    ))
}

fn resolve_out(ident: &Ident, scope: &Scope, ctx: ContextKind) -> Result<ResolvedRef> {
    if ctx != ContextKind::FunLaw {
        return Err(Error::new(
            ident.span(),
            format!("`out.{ident}` is only allowed inside a `gdp_fun!` law"),
        ));
    }
    let name = ident.to_string();
    if let Some(ty) = scope.find_output(&name) {
        return Ok(ResolvedRef::Output(name, ty.clone()));
    }
    Err(Error::new(
        ident.span(),
        format!("unknown output field `out.{name}`"),
    ))
}

/// Resolve a map indexing target (`used[k]`, `before.used[k]`, `after.used[k]`, `used_next[k]`).
/// Returns `(map_name, is_after)`.
fn resolve_map_target(target: &Expr, scope: &Scope, ctx: ContextKind) -> Result<(String, bool)> {
    match target {
        Expr::Ident(ident) => {
            let name = ident.to_string();
            if scope.find_map(&name).is_some() {
                if matches!(
                    ctx,
                    ContextKind::Init | ContextKind::Pre | ContextKind::FunReturn | ContextKind::FunLaw
                ) {
                    return Err(Error::new(
                        ident.span(),
                        format!("map `{name}` cannot be read in this context"),
                    ));
                }
                return Ok((name, false));
            }
            if let Some(base) = name.strip_suffix("_next") {
                if scope.find_map(base).is_some() {
                    if ctx != ContextKind::StepLawThen {
                        return Err(Error::new(
                            ident.span(),
                            format!("post-state map `{name}` is only allowed in `step_law`'s `then` clause"),
                        ));
                    }
                    return Ok((base.to_string(), true));
                }
            }
            Err(Error::new(
                ident.span(),
                format!("`{name}` is not a declared map"),
            ))
        }
        Expr::Before(ident) => {
            if !matches!(ctx, ContextKind::StepLawWhen | ContextKind::StepLawThen) {
                return Err(Error::new(
                    ident.span(),
                    format!("`before.{ident}` is only allowed inside `step_law`"),
                ));
            }
            let name = ident.to_string();
            if scope.find_map(&name).is_some() {
                Ok((name, false))
            } else {
                Err(Error::new(
                    ident.span(),
                    format!("`{name}` is not a declared map"),
                ))
            }
        }
        Expr::After(ident) => {
            if ctx != ContextKind::StepLawThen {
                return Err(Error::new(
                    ident.span(),
                    format!("`after.{ident}` is only allowed inside `step_law`'s `then` clause"),
                ));
            }
            let name = ident.to_string();
            if scope.find_map(&name).is_some() {
                Ok((name, true))
            } else {
                Err(Error::new(
                    ident.span(),
                    format!("`{name}` is not a declared map"),
                ))
            }
        }
        other => Err(Error::new(
            other.span(),
            "map indexing target must be a declared map name (e.g. `used[k]` or `after.used[k]`)",
        )),
    }
}

/// Validate an expression's scope and types, collecting any constant divisors used.
pub fn validate_expr(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[Ident],
    divisors: &mut BTreeSet<u64>,
) -> Result<ValKind> {
    let mut bound: Vec<(String, Ident)> = initial_bound
        .iter()
        .map(|id| {
            (
                id.to_string(),
                ident_with_prefix("__gdp_k_", &id.to_string(), id.span()),
            )
        })
        .collect();
    validate_rec(expr, scope, ctx, &mut bound, divisors)
}

fn validate_rec(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
    divisors: &mut BTreeSet<u64>,
) -> Result<ValKind> {
    match expr {
        Expr::IntLit(_, _) | Expr::EnumVariant(_) => Ok(ValKind::Nat),
        Expr::BoolLit(_, _) => Ok(ValKind::Bool),
        Expr::OptNone(_) => Ok(ValKind::Opt),
        Expr::OptSome(inner, _) => {
            let k = validate_rec(inner, scope, ctx, bound, divisors)?;
            if k == ValKind::Opt {
                return Err(Error::new(
                    inner.span(),
                    "nested `Option<Option<_>>` is not supported",
                ));
            }
            Ok(ValKind::Opt)
        }
        Expr::Ident(id) => Ok(resolve_ident(id, scope, ctx, bound)?.val_kind()),
        Expr::Flag(id) => {
            let name = id.to_string();
            let Some(fidx) = scope.find_flag_index(&name) else {
                return Err(Error::new(id.span(), format!("unknown flag `flag::{name}`")));
            };
            Ok(resolve_flag_ref(id, &name, fidx, ctx)?.val_kind())
        }
        Expr::Before(id) => Ok(resolve_before(id, scope, ctx)?.val_kind()),
        Expr::After(id) => Ok(resolve_after(id, scope, ctx)?.val_kind()),
        Expr::Out(id) => Ok(resolve_out(id, scope, ctx)?.val_kind()),
        Expr::Index { target, key, .. } => {
            let _ = resolve_map_target(target, scope, ctx)?;
            let kk = validate_rec(key, scope, ctx, bound, divisors)?;
            if kk == ValKind::Opt {
                return Err(Error::new(
                    key.span(),
                    "map key must be a `Nat`, not `Option<Nat>`",
                ));
            }
            Ok(ValKind::Nat)
        }
        Expr::InState { after, path, span } => {
            if *after && ctx != ContextKind::StepLawThen {
                return Err(Error::new(
                    *span,
                    "`after.in_state(...)` is only allowed inside `step_law`'s `then` clause",
                ));
            }
            if matches!(ctx, ContextKind::Init | ContextKind::Pre) {
                return Err(Error::new(
                    *span,
                    "`in_state(...)` cannot be used in initializers or `pre`",
                ));
            }
            let joined = path
                .iter()
                .map(|i| i.to_string())
                .collect::<Vec<_>>()
                .join("::");
            if scope.find_chart_state(&joined).is_none() {
                return Err(Error::new(
                    *span,
                    format!("unknown chart state `{joined}` in `in_state({joined})`"),
                ));
            }
            Ok(ValKind::Bool)
        }
        Expr::UnaryNot(inner, _) => {
            let k = validate_rec(inner, scope, ctx, bound, divisors)?;
            if k != ValKind::Bool {
                return Err(Error::new(
                    inner.span(),
                    "`!` requires a boolean expression",
                ));
            }
            Ok(ValKind::Bool)
        }
        Expr::UnaryNeg(inner, _) => {
            let k = validate_rec(inner, scope, ctx, bound, divisors)?;
            if !matches!(k, ValKind::Int | ValKind::Nat) {
                return Err(Error::new(
                    inner.span(),
                    "unary `-` requires an `Int`, `Decimal`, or `Nat` expression",
                ));
            }
            Ok(ValKind::Int)
        }
        Expr::BinArith { lhs, rhs, .. } | Expr::MinMax { lhs, rhs, .. } => {
            let lk = validate_rec(lhs, scope, ctx, bound, divisors)?;
            let rk = validate_rec(rhs, scope, ctx, bound, divisors)?;
            if lk == ValKind::Opt || lk == ValKind::Variant {
                return Err(Error::new(
                    lhs.span(),
                    "`Option`/`Variant` cannot be used directly in arithmetic",
                ));
            }
            if rk == ValKind::Opt || rk == ValKind::Variant {
                return Err(Error::new(
                    rhs.span(),
                    "`Option`/`Variant` cannot be used directly in arithmetic",
                ));
            }
            if lk == ValKind::Int || rk == ValKind::Int {
                Ok(ValKind::Int)
            } else {
                Ok(ValKind::Nat)
            }
        }
        Expr::DivMod {
            is_mod,
            lhs,
            divisor,
            ..
        } => {
            let lk = validate_rec(lhs, scope, ctx, bound, divisors)?;
            if lk == ValKind::Opt || lk == ValKind::Variant {
                return Err(Error::new(
                    lhs.span(),
                    "`Option`/`Variant` cannot be used with `div_by`/`mod_by`",
                ));
            }
            divisors.insert(*divisor);
            if lk == ValKind::Int && !*is_mod {
                Ok(ValKind::Int)
            } else {
                Ok(ValKind::Nat)
            }
        }
        Expr::Cmp { op, lhs, rhs, span } => {
            let lk = validate_rec(lhs, scope, ctx, bound, divisors)?;
            let rk = validate_rec(rhs, scope, ctx, bound, divisors)?;
            match op {
                CmpOp::Eq | CmpOp::Ne => {
                    if (lk == ValKind::Opt) != (rk == ValKind::Opt) {
                        return Err(Error::new(
                            *span,
                            "cannot compare `Option<Nat>` with a non-Option value (compare against `None` or `Some(...)`)",
                        ));
                    }
                    if (lk == ValKind::Variant) != (rk == ValKind::Variant) {
                        return Err(Error::new(
                            *span,
                            "cannot compare `Variant` directly with a non-Variant value (use `.tag()` / `.payload()`)",
                        ));
                    }
                }
                CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {
                    if lk == ValKind::Opt
                        || rk == ValKind::Opt
                        || lk == ValKind::Variant
                        || rk == ValKind::Variant
                    {
                        return Err(Error::new(
                            *span,
                            "ordering comparison (`<`, `<=`, `>`, `>=`) is not supported on `Option`/`Variant`",
                        ));
                    }
                }
            }
            Ok(ValKind::Bool)
        }
        Expr::LogAnd(a, b, _) | Expr::LogOr(a, b, _) | Expr::Implies(a, b, _) => {
            let ak = validate_rec(a, scope, ctx, bound, divisors)?;
            let bk = validate_rec(b, scope, ctx, bound, divisors)?;
            if ak != ValKind::Bool {
                return Err(Error::new(
                    a.span(),
                    "logical operator requires a boolean expression on the left-hand side",
                ));
            }
            if bk != ValKind::Bool {
                return Err(Error::new(
                    b.span(),
                    "logical operator requires a boolean expression on the right-hand side",
                ));
            }
            Ok(ValKind::Bool)
        }
        Expr::Forall { keys, body, .. } => {
            let prev_len = bound.len();
            for k in keys {
                let id = ident_with_prefix(
                    &format!("__gdp_k{}_", bound.len()),
                    &k.to_string(),
                    k.span(),
                );
                bound.push((k.to_string(), id));
            }
            let bk = validate_rec(body, scope, ctx, bound, divisors)?;
            bound.truncate(prev_len);
            if bk != ValKind::Bool {
                return Err(Error::new(
                    body.span(),
                    "`forall` body must be a boolean condition",
                ));
            }
            Ok(ValKind::Bool)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => {
            let ck = validate_rec(cond, scope, ctx, bound, divisors)?;
            if ck != ValKind::Bool {
                return Err(Error::new(
                    cond.span(),
                    "`if` condition must be a boolean expression",
                ));
            }
            let tk = validate_rec(then_br, scope, ctx, bound, divisors)?;
            let ek = validate_rec(else_br, scope, ctx, bound, divisors)?;
            match (tk, ek) {
                (ValKind::Opt, ValKind::Opt) => Ok(ValKind::Opt),
                (ValKind::Opt, _) | (_, ValKind::Opt) => Err(Error::new(
                    *span,
                    "`if` and `else` branches have incompatible types (`Option<Nat>` vs non-Option)",
                )),
                (ValKind::Variant, ValKind::Variant) => Ok(ValKind::Variant),
                (ValKind::Variant, ValKind::Nat) | (ValKind::Nat, ValKind::Variant) => {
                    Ok(ValKind::Variant)
                }
                (ValKind::Variant, _) | (_, ValKind::Variant) => Err(Error::new(
                    *span,
                    "`if` and `else` branches have incompatible types (`Variant` vs non-Variant)",
                )),
                (ValKind::Int, ValKind::Int)
                | (ValKind::Int, ValKind::Nat)
                | (ValKind::Nat, ValKind::Int) => Ok(ValKind::Int),
                (ValKind::Bool, ValKind::Bool) => Ok(ValKind::Bool),
                _ => Ok(ValKind::Nat),
            }
        }
        Expr::OptIsSome(inner, _) | Expr::OptIsNone(inner, _) => {
            let k = validate_rec(inner, scope, ctx, bound, divisors)?;
            if k != ValKind::Opt {
                return Err(Error::new(
                    inner.span(),
                    "`.is_some()` / `.is_none()` can only be called on `Option<Nat>` expressions",
                ));
            }
            Ok(ValKind::Bool)
        }
        Expr::OptUnwrapOr(inner, def, _) => {
            let k = validate_rec(inner, scope, ctx, bound, divisors)?;
            if k != ValKind::Opt {
                return Err(Error::new(
                    inner.span(),
                    "`.unwrap_or(...)` can only be called on `Option<Nat>` expressions",
                ));
            }
            let dk = validate_rec(def, scope, ctx, bound, divisors)?;
            if dk == ValKind::Opt {
                return Err(Error::new(
                    def.span(),
                    "`.unwrap_or(default)` default value must be a `Nat`, not `Option<Nat>`",
                ));
            }
            Ok(ValKind::Nat)
        }
        Expr::OptValue(inner, _) => {
            let k = validate_rec(inner, scope, ctx, bound, divisors)?;
            if k != ValKind::Opt {
                return Err(Error::new(
                    inner.span(),
                    "`.value()` can only be called on `Option<Nat>` expressions",
                ));
            }
            Ok(ValKind::Nat)
        }
        Expr::IntAbs(inner, _) | Expr::IntClamped(inner, _) => {
            let k = validate_rec(inner, scope, ctx, bound, divisors)?;
            if !matches!(k, ValKind::Int | ValKind::Nat) {
                return Err(Error::new(
                    inner.span(),
                    "`.abs()` / `.clamped()` requires an `Int`, `Decimal`, or `Nat` expression",
                ));
            }
            Ok(ValKind::Nat)
        }
        Expr::IntIsNegative(inner, _) => {
            let k = validate_rec(inner, scope, ctx, bound, divisors)?;
            if !matches!(k, ValKind::Int | ValKind::Nat) {
                return Err(Error::new(
                    inner.span(),
                    "`.is_negative()` requires an `Int`, `Decimal`, or `Nat` expression",
                ));
            }
            Ok(ValKind::Bool)
        }
        Expr::VariantCtor { payload, .. } => {
            let k = validate_rec(payload, scope, ctx, bound, divisors)?;
            if k != ValKind::Nat {
                return Err(Error::new(
                    payload.span(),
                    "tagged variant constructor payload must be a `Nat` expression",
                ));
            }
            Ok(ValKind::Variant)
        }
        Expr::VariantTag(inner, _) | Expr::VariantPayload(inner, _) => {
            let k = validate_rec(inner, scope, ctx, bound, divisors)?;
            if k != ValKind::Variant {
                return Err(Error::new(
                    inner.span(),
                    "`.tag()` / `.payload()` can only be called on `Variant<...>` expressions",
                ));
            }
            Ok(ValKind::Nat)
        }
    }
}

/// Helper: quick type classification of an already-validated expression.
fn infer_kind(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &[(String, Ident)],
) -> ValKind {
    match expr {
        Expr::IntLit(_, _)
        | Expr::EnumVariant(_)
        | Expr::Index { .. }
        | Expr::OptUnwrapOr(_, _, _)
        | Expr::OptValue(_, _)
        | Expr::IntAbs(_, _)
        | Expr::IntClamped(_, _)
        | Expr::VariantTag(_, _)
        | Expr::VariantPayload(_, _) => ValKind::Nat,
        Expr::UnaryNeg(_, _) => ValKind::Int,
        Expr::BinArith { lhs, rhs, .. } | Expr::MinMax { lhs, rhs, .. } => {
            if infer_kind(lhs, scope, ctx, bound) == ValKind::Int
                || infer_kind(rhs, scope, ctx, bound) == ValKind::Int
            {
                ValKind::Int
            } else {
                ValKind::Nat
            }
        }
        Expr::DivMod { is_mod, lhs, .. } => {
            if !*is_mod && infer_kind(lhs, scope, ctx, bound) == ValKind::Int {
                ValKind::Int
            } else {
                ValKind::Nat
            }
        }
        Expr::BoolLit(_, _)
        | Expr::Flag(_)
        | Expr::InState { .. }
        | Expr::UnaryNot(_, _)
        | Expr::Cmp { .. }
        | Expr::LogAnd(_, _, _)
        | Expr::LogOr(_, _, _)
        | Expr::Implies(_, _, _)
        | Expr::Forall { .. }
        | Expr::OptIsSome(_, _)
        | Expr::OptIsNone(_, _)
        | Expr::IntIsNegative(_, _) => ValKind::Bool,
        Expr::OptNone(_) | Expr::OptSome(_, _) => ValKind::Opt,
        Expr::VariantCtor { .. } => ValKind::Variant,
        Expr::Ident(id) => resolve_ident(id, scope, ctx, bound)
            .map(|r| r.val_kind())
            .unwrap_or(ValKind::Nat),
        Expr::Before(id) => resolve_before(id, scope, ctx)
            .map(|r| r.val_kind())
            .unwrap_or(ValKind::Nat),
        Expr::After(id) => resolve_after(id, scope, ctx)
            .map(|r| r.val_kind())
            .unwrap_or(ValKind::Nat),
        Expr::Out(id) => resolve_out(id, scope, ctx)
            .map(|r| r.val_kind())
            .unwrap_or(ValKind::Nat),
        Expr::If {
            then_br, else_br, ..
        } => match (
            infer_kind(then_br, scope, ctx, bound),
            infer_kind(else_br, scope, ctx, bound),
        ) {
            (ValKind::Opt, ValKind::Opt) => ValKind::Opt,
            (ValKind::Variant, _) | (_, ValKind::Variant) => ValKind::Variant,
            (ValKind::Int, _) | (_, ValKind::Int) => ValKind::Int,
            (ValKind::Bool, ValKind::Bool) => ValKind::Bool,
            _ => ValKind::Nat,
        },
    }
}

// ============================================================================
// IR Codegen (`gdp_wired_ir::E` and `gdp_wired_ir::C`)
// ============================================================================

pub fn emit_ir_e(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[Ident],
) -> TokenStream {
    let mut bound: Vec<(String, Ident)> = initial_bound
        .iter()
        .map(|id| (id.to_string(), id.clone()))
        .collect();
    emit_e_rec(ir, expr, scope, ctx, &mut bound)
}

pub fn emit_ir_c(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[Ident],
) -> TokenStream {
    let mut bound: Vec<(String, Ident)> = initial_bound
        .iter()
        .map(|id| (id.to_string(), id.clone()))
        .collect();
    emit_c_rec(ir, expr, scope, ctx, &mut bound)
}

/// Emit `(present_E, value_E)` for an `Option<Nat>` expression.
pub fn emit_ir_opt(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[Ident],
) -> (TokenStream, TokenStream) {
    let mut bound: Vec<(String, Ident)> = initial_bound
        .iter()
        .map(|id| (id.to_string(), id.clone()))
        .collect();
    emit_opt_rec(ir, expr, scope, ctx, &mut bound)
}

/// Emit `(pos_E, neg_E)` for a signed `Int` / `Decimal` expression (or promoted `Nat`).
pub fn emit_ir_int(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[Ident],
) -> (TokenStream, TokenStream) {
    let mut bound: Vec<(String, Ident)> = initial_bound
        .iter()
        .map(|id| (id.to_string(), id.clone()))
        .collect();
    emit_int_rec(ir, expr, scope, ctx, &mut bound)
}

/// Emit `(tag_E, payload_E)` for a `Variant<...>` expression.
pub fn emit_ir_variant(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[Ident],
) -> (TokenStream, TokenStream) {
    let mut bound: Vec<(String, Ident)> = initial_bound
        .iter()
        .map(|id| (id.to_string(), id.clone()))
        .collect();
    emit_variant_rec(ir, expr, scope, ctx, &mut bound)
}

fn emit_int_rec(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> (TokenStream, TokenStream) {
    if infer_kind(expr, scope, ctx, bound) != ValKind::Int {
        let e = emit_e_rec(ir, expr, scope, ctx, bound);
        return (e, quote!(#ir::E::konst(0u64)));
    }
    match expr {
        Expr::UnaryNeg(inner, _) => {
            let (p, n) = emit_int_rec(ir, inner, scope, ctx, bound);
            (n, p)
        }
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            let (p, n) = r.ir_int_names().expect("validated Int");
            (quote!(#ir::E::var(#p)), quote!(#ir::E::var(#n)))
        }
        Expr::Before(id) => {
            let r = resolve_before(id, scope, ctx).expect("validated");
            let (p, n) = r.ir_int_names().expect("validated Int");
            (quote!(#ir::E::var(#p)), quote!(#ir::E::var(#n)))
        }
        Expr::After(id) => {
            let r = resolve_after(id, scope, ctx).expect("validated");
            let (p, n) = r.ir_int_names().expect("validated Int");
            (quote!(#ir::E::var(#p)), quote!(#ir::E::var(#n)))
        }
        Expr::Out(id) => {
            let r = resolve_out(id, scope, ctx).expect("validated");
            let (p, n) = r.ir_int_names().expect("validated Int");
            (quote!(#ir::E::var(#p)), quote!(#ir::E::var(#n)))
        }
        Expr::BinArith { op, lhs, rhs, .. } => match op {
            ArithOp::Add => {
                let (ap, an) = emit_int_rec(ir, lhs, scope, ctx, bound);
                let (bp, bn) = emit_int_rec(ir, rhs, scope, ctx, bound);
                (quote!(#ir::E::add(#ap, #bp)), quote!(#ir::E::add(#an, #bn)))
            }
            ArithOp::Sub => {
                let (ap, an) = emit_int_rec(ir, lhs, scope, ctx, bound);
                let (bp, bn) = emit_int_rec(ir, rhs, scope, ctx, bound);
                (quote!(#ir::E::add(#ap, #bn)), quote!(#ir::E::add(#an, #bp)))
            }
            ArithOp::Mul => {
                if let Expr::IntLit(k, _) = lhs.as_ref() {
                    let (ap, an) = emit_int_rec(ir, rhs, scope, ctx, bound);
                    (quote!(#ir::E::mul(#k, #ap)), quote!(#ir::E::mul(#k, #an)))
                } else if let Expr::IntLit(k, _) = rhs.as_ref() {
                    let (ap, an) = emit_int_rec(ir, lhs, scope, ctx, bound);
                    (quote!(#ir::E::mul(#k, #ap)), quote!(#ir::E::mul(#k, #an)))
                } else {
                    let (ap, an) = emit_int_rec(ir, lhs, scope, ctx, bound);
                    let (bp, bn) = emit_int_rec(ir, rhs, scope, ctx, bound);
                    (
                        quote!(#ir::E::add(#ir::E::prod(#ap.clone(), #bp.clone()), #ir::E::prod(#an.clone(), #bn.clone()))),
                        quote!(#ir::E::add(#ir::E::prod(#ap, #bn), #ir::E::prod(#an, #bp))),
                    )
                }
            }
        },
        Expr::DivMod {
            is_mod: false,
            lhs,
            divisor,
            ..
        } => {
            let (ap, an) = emit_int_rec(ir, lhs, scope, ctx, bound);
            let km1 = *divisor - 1;
            let fn_name = format!("div${divisor}");
            let num = quote!(#ir::E::add(#ap, #ir::E::mul(#km1, #an.clone())));
            (quote!(#ir::E::get(#fn_name, #num)), an)
        }
        Expr::MinMax {
            is_max, lhs, rhs, ..
        } => {
            let (ap, an) = emit_int_rec(ir, lhs, scope, ctx, bound);
            let (bp, bn) = emit_int_rec(ir, rhs, scope, ctx, bound);
            let c = if *is_max {
                quote!(#ir::C::le(#ir::E::add(#bp.clone(), #an.clone()), #ir::E::add(#ap.clone(), #bn.clone())))
            } else {
                quote!(#ir::C::le(#ir::E::add(#ap.clone(), #bn.clone()), #ir::E::add(#bp.clone(), #an.clone())))
            };
            (
                quote!(#ir::E::ite(#c.clone(), #ap, #bp)),
                quote!(#ir::E::ite(#c, #an, #bn)),
            )
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_c_rec(ir, cond, scope, ctx, bound);
            let (tp, tn) = emit_int_rec(ir, then_br, scope, ctx, bound);
            let (ep, en) = emit_int_rec(ir, else_br, scope, ctx, bound);
            (
                quote!(#ir::E::ite(#c.clone(), #tp, #ep)),
                quote!(#ir::E::ite(#c, #tn, #en)),
            )
        }
        _ => {
            let e = emit_e_rec(ir, expr, scope, ctx, bound);
            (e, quote!(#ir::E::konst(0u64)))
        }
    }
}

fn emit_variant_rec(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> (TokenStream, TokenStream) {
    match expr {
        Expr::VariantCtor { path, payload, .. } => {
            let v = emit_e_rec(ir, payload, scope, ctx, bound);
            (quote!(#ir::E::konst((#path(0u64)).tag())), v)
        }
        Expr::EnumVariant(path) => (
            quote!(#ir::E::konst((#path).tag())),
            quote!(#ir::E::konst(0u64)),
        ),
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            let (t, v) = r.ir_variant_names().expect("validated Variant");
            (quote!(#ir::E::var(#t)), quote!(#ir::E::var(#v)))
        }
        Expr::Before(id) => {
            let r = resolve_before(id, scope, ctx).expect("validated");
            let (t, v) = r.ir_variant_names().expect("validated Variant");
            (quote!(#ir::E::var(#t)), quote!(#ir::E::var(#v)))
        }
        Expr::After(id) => {
            let r = resolve_after(id, scope, ctx).expect("validated");
            let (t, v) = r.ir_variant_names().expect("validated Variant");
            (quote!(#ir::E::var(#t)), quote!(#ir::E::var(#v)))
        }
        Expr::Out(id) => {
            let r = resolve_out(id, scope, ctx).expect("validated");
            let (t, v) = r.ir_variant_names().expect("validated Variant");
            (quote!(#ir::E::var(#t)), quote!(#ir::E::var(#v)))
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_c_rec(ir, cond, scope, ctx, bound);
            let (tt, tv) = emit_variant_rec(ir, then_br, scope, ctx, bound);
            let (et, ev) = emit_variant_rec(ir, else_br, scope, ctx, bound);
            (
                quote!(#ir::E::ite(#c.clone(), #tt, #et)),
                quote!(#ir::E::ite(#c, #tv, #ev)),
            )
        }
        _ => unreachable!("validated Variant expression"),
    }
}

fn emit_opt_rec(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> (TokenStream, TokenStream) {
    match expr {
        Expr::OptNone(_) => (quote!(#ir::E::konst(0u64)), quote!(#ir::E::konst(0u64))),
        Expr::OptSome(inner, _) => (
            quote!(#ir::E::konst(1u64)),
            emit_e_rec(ir, inner, scope, ctx, bound),
        ),
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_c_rec(ir, cond, scope, ctx, bound);
            let (tp, tv) = emit_opt_rec(ir, then_br, scope, ctx, bound);
            let (ep, ev) = emit_opt_rec(ir, else_br, scope, ctx, bound);
            (
                quote!(#ir::E::ite(#c, #tp, #ep)),
                quote!(#ir::E::ite(#c, #tv, #ev)),
            )
        }
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            let (ps, vs) = r.ir_opt_names().expect("validated OptionNat");
            (quote!(#ir::E::var(#ps)), quote!(#ir::E::var(#vs)))
        }
        Expr::Before(id) => {
            let r = resolve_before(id, scope, ctx).expect("validated");
            let (ps, vs) = r.ir_opt_names().expect("validated OptionNat");
            (quote!(#ir::E::var(#ps)), quote!(#ir::E::var(#vs)))
        }
        Expr::After(id) => {
            let r = resolve_after(id, scope, ctx).expect("validated");
            let (ps, vs) = r.ir_opt_names().expect("validated OptionNat");
            (quote!(#ir::E::var(#ps)), quote!(#ir::E::var(#vs)))
        }
        Expr::Out(id) => {
            let r = resolve_out(id, scope, ctx).expect("validated");
            let (ps, vs) = r.ir_opt_names().expect("validated OptionNat");
            (quote!(#ir::E::var(#ps)), quote!(#ir::E::var(#vs)))
        }
        _ => unreachable!("validated Option<Nat> expression"),
    }
}

fn emit_e_rec(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> TokenStream {
    match expr {
        Expr::IntLit(v, _) => quote!(#ir::E::konst(#v)),
        Expr::BoolLit(b, _) => {
            let v = u64::from(*b);
            quote!(#ir::E::konst(#v))
        }
        Expr::EnumVariant(path) => {
            let is_tag_const = path
                .segments
                .last()
                .is_some_and(|s| s.ident.to_string().starts_with("TAG_"));
            if is_tag_const {
                quote!(#ir::E::konst(#path))
            } else {
                quote!(#ir::E::konst((#path).as_u64()))
            }
        }
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            match r {
                ResolvedRef::Flag(f) => {
                    quote!(#ir::E::ite(#ir::C::flag(#f), #ir::E::konst(1u64), #ir::E::konst(0u64)))
                }
                ResolvedRef::ChartLeafConst(v) => quote!(#ir::E::konst(#v)),
                other => {
                    let s = other.ir_scalar_name().expect("scalar");
                    quote!(#ir::E::var(#s))
                }
            }
        }
        Expr::Flag(id) => {
            let f = id.to_string();
            quote!(#ir::E::ite(#ir::C::flag(#f), #ir::E::konst(1u64), #ir::E::konst(0u64)))
        }
        Expr::Before(id) => {
            let r = resolve_before(id, scope, ctx).expect("validated");
            match r {
                ResolvedRef::Flag(f) => {
                    quote!(#ir::E::ite(#ir::C::flag(#f), #ir::E::konst(1u64), #ir::E::konst(0u64)))
                }
                other => {
                    let s = other.ir_scalar_name().expect("scalar");
                    quote!(#ir::E::var(#s))
                }
            }
        }
        Expr::After(id) => {
            let r = resolve_after(id, scope, ctx).expect("validated");
            let s = r.ir_scalar_name().expect("scalar");
            quote!(#ir::E::var(#s))
        }
        Expr::Out(id) => {
            let r = resolve_out(id, scope, ctx).expect("validated");
            let s = r.ir_scalar_name().expect("scalar");
            quote!(#ir::E::var(#s))
        }
        Expr::Index { target, key, .. } => {
            let (mname, is_after) = resolve_map_target(target, scope, ctx).expect("validated");
            let map_ir_name = if is_after {
                format!("{mname}'")
            } else {
                mname
            };
            let k_ir = emit_e_rec(ir, key, scope, ctx, bound);
            quote!(#ir::E::get(#map_ir_name, #k_ir))
        }
        Expr::BinArith { op, lhs, rhs, .. } => match op {
            ArithOp::Add => {
                let a = emit_e_rec(ir, lhs, scope, ctx, bound);
                let b = emit_e_rec(ir, rhs, scope, ctx, bound);
                quote!(#ir::E::add(#a, #b))
            }
            ArithOp::Sub => {
                let a = emit_e_rec(ir, lhs, scope, ctx, bound);
                let b = emit_e_rec(ir, rhs, scope, ctx, bound);
                quote!(#ir::E::sub(#a, #b))
            }
            ArithOp::Mul => {
                if let Expr::IntLit(k, _) = lhs.as_ref() {
                    let a = emit_e_rec(ir, rhs, scope, ctx, bound);
                    quote!(#ir::E::mul(#k, #a))
                } else if let Expr::IntLit(k, _) = rhs.as_ref() {
                    let a = emit_e_rec(ir, lhs, scope, ctx, bound);
                    quote!(#ir::E::mul(#k, #a))
                } else {
                    let a = emit_e_rec(ir, lhs, scope, ctx, bound);
                    let b = emit_e_rec(ir, rhs, scope, ctx, bound);
                    quote!(#ir::E::prod(#a, #b))
                }
            }
        },
        Expr::DivMod {
            is_mod,
            lhs,
            divisor,
            ..
        } => {
            let fn_name = if *is_mod {
                format!("mod${divisor}")
            } else {
                format!("div${divisor}")
            };
            if infer_kind(lhs, scope, ctx, bound) == ValKind::Int {
                let (ap, an) = emit_int_rec(ir, lhs, scope, ctx, bound);
                let km1 = *divisor - 1;
                let num = quote!(#ir::E::add(#ap, #ir::E::mul(#km1, #an)));
                quote!(#ir::E::get(#fn_name, #num))
            } else {
                let a = emit_e_rec(ir, lhs, scope, ctx, bound);
                quote!(#ir::E::get(#fn_name, #a))
            }
        }
        Expr::MinMax {
            is_max, lhs, rhs, ..
        } => {
            let a = emit_e_rec(ir, lhs, scope, ctx, bound);
            let b = emit_e_rec(ir, rhs, scope, ctx, bound);
            if *is_max {
                quote!(#ir::E::max(#a, #b))
            } else {
                quote!(#ir::E::min(#a, #b))
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_c_rec(ir, cond, scope, ctx, bound);
            let t = emit_e_rec(ir, then_br, scope, ctx, bound);
            let e = emit_e_rec(ir, else_br, scope, ctx, bound);
            quote!(#ir::E::ite(#c, #t, #e))
        }
        Expr::OptUnwrapOr(inner, def, _) => {
            let (p, v) = emit_opt_rec(ir, inner, scope, ctx, bound);
            let d = emit_e_rec(ir, def, scope, ctx, bound);
            quote!(#ir::E::ite(#ir::C::eq(#p, #ir::E::konst(1u64)), #v, #d))
        }
        Expr::OptValue(inner, _) => {
            let (_, v) = emit_opt_rec(ir, inner, scope, ctx, bound);
            v
        }
        Expr::IntAbs(inner, _) => {
            let (p, n) = emit_int_rec(ir, inner, scope, ctx, bound);
            quote!(#ir::E::add(#ir::E::sub(#p.clone(), #n.clone()), #ir::E::sub(#n, #p)))
        }
        Expr::IntClamped(inner, _) => {
            let (p, n) = emit_int_rec(ir, inner, scope, ctx, bound);
            quote!(#ir::E::sub(#p, #n))
        }
        Expr::VariantTag(inner, _) => {
            let (t, _) = emit_variant_rec(ir, inner, scope, ctx, bound);
            t
        }
        Expr::VariantPayload(inner, _) => {
            let (_, v) = emit_variant_rec(ir, inner, scope, ctx, bound);
            v
        }
        // Boolean expressions coerced to 0/1 term
        Expr::UnaryNot(_, _)
        | Expr::Cmp { .. }
        | Expr::LogAnd(_, _, _)
        | Expr::LogOr(_, _, _)
        | Expr::Implies(_, _, _)
        | Expr::Forall { .. }
        | Expr::OptIsSome(_, _)
        | Expr::OptIsNone(_, _)
        | Expr::IntIsNegative(_, _)
        | Expr::InState { .. } => {
            let c = emit_c_rec(ir, expr, scope, ctx, bound);
            quote!(#ir::E::ite(#c, #ir::E::konst(1u64), #ir::E::konst(0u64)))
        }
        Expr::OptNone(_)
        | Expr::OptSome(_, _)
        | Expr::UnaryNeg(_, _)
        | Expr::VariantCtor { .. } => {
            unreachable!("Option/Int/Variant cannot be emitted directly as scalar E")
        }
    }
}

fn emit_c_rec(
    ir: &Path,
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> TokenStream {
    match expr {
        Expr::BoolLit(true, _) => quote!(#ir::C::true_c()),
        Expr::BoolLit(false, _) => quote!(#ir::C::false_c()),
        Expr::Flag(id) => {
            let f = id.to_string();
            quote!(#ir::C::flag(#f))
        }
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            match r {
                ResolvedRef::Flag(f) => quote!(#ir::C::flag(#f)),
                other => {
                    let s = other.ir_scalar_name().expect("bool var");
                    quote!(#ir::C::eq(#ir::E::var(#s), #ir::E::konst(1u64)))
                }
            }
        }
        Expr::Before(id) => {
            let r = resolve_before(id, scope, ctx).expect("validated");
            match r {
                ResolvedRef::Flag(f) => quote!(#ir::C::flag(#f)),
                other => {
                    let s = other.ir_scalar_name().expect("bool var");
                    quote!(#ir::C::eq(#ir::E::var(#s), #ir::E::konst(1u64)))
                }
            }
        }
        Expr::After(id) => {
            let r = resolve_after(id, scope, ctx).expect("validated");
            let s = r.ir_scalar_name().expect("bool var");
            quote!(#ir::C::eq(#ir::E::var(#s), #ir::E::konst(1u64)))
        }
        Expr::Out(id) => {
            let r = resolve_out(id, scope, ctx).expect("validated");
            let s = r.ir_scalar_name().expect("bool var");
            quote!(#ir::C::eq(#ir::E::var(#s), #ir::E::konst(1u64)))
        }
        Expr::InState { after, path, .. } => {
            let joined = path
                .iter()
                .map(|i| i.to_string())
                .collect::<Vec<_>>()
                .join("::");
            let leaves = scope.find_chart_state(&joined).expect("validated state");
            let phase_var = if *after { "phase'" } else { "phase" };
            emit_ir_phase_membership(ir, phase_var, leaves)
        }
        Expr::UnaryNot(inner, _) => {
            let c = emit_c_rec(ir, inner, scope, ctx, bound);
            quote!(#ir::C::not(#c))
        }
        Expr::LogAnd(_, _, _) => {
            let mut parts = Vec::new();
            flatten_and(expr, &mut parts);
            let emitted: Vec<_> = parts
                .into_iter()
                .map(|p| emit_c_rec(ir, p, scope, ctx, bound))
                .collect();
            quote!(#ir::C::and(::std::vec![#(#emitted),*]))
        }
        Expr::LogOr(_, _, _) => {
            let mut parts = Vec::new();
            flatten_or(expr, &mut parts);
            let emitted: Vec<_> = parts
                .into_iter()
                .map(|p| emit_c_rec(ir, p, scope, ctx, bound))
                .collect();
            quote!(#ir::C::or(::std::vec![#(#emitted),*]))
        }
        Expr::Implies(a, b, _) => {
            let ca = emit_c_rec(ir, a, scope, ctx, bound);
            let cb = emit_c_rec(ir, b, scope, ctx, bound);
            quote!(#ir::C::implies(#ca, #cb))
        }
        Expr::Forall { keys, body, .. } => {
            let prev_len = bound.len();
            for k in keys {
                bound.push((k.to_string(), k.clone()));
            }
            let body_c = emit_c_rec(ir, body, scope, ctx, bound);
            bound.truncate(prev_len);

            let first = keys[0].to_string();
            if keys.len() == 1 {
                quote!(#ir::C::all(#first, #body_c))
            } else {
                let rest: Vec<String> = keys[1..].iter().map(|k| k.to_string()).collect();
                quote! {
                    #ir::C::All {
                        key: ::std::string::String::from(#first),
                        keys: ::core::option::Option::Some(::std::vec![#(::std::string::String::from(#rest)),*]),
                        c: ::std::boxed::Box::new(#body_c),
                        witness: ::core::option::Option::None,
                        finite: ::core::option::Option::None,
                    }
                }
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_c_rec(ir, cond, scope, ctx, bound);
            let t = emit_c_rec(ir, then_br, scope, ctx, bound);
            let e = emit_c_rec(ir, else_br, scope, ctx, bound);
            quote! {
                #ir::C::or(::std::vec![
                    #ir::C::and(::std::vec![#c, #t]),
                    #ir::C::and(::std::vec![#ir::C::not(#c), #e]),
                ])
            }
        }
        Expr::OptIsSome(inner, _) => {
            let (p, _) = emit_opt_rec(ir, inner, scope, ctx, bound);
            quote!(#ir::C::eq(#p, #ir::E::konst(1u64)))
        }
        Expr::OptIsNone(inner, _) => {
            let (p, _) = emit_opt_rec(ir, inner, scope, ctx, bound);
            quote!(#ir::C::eq(#p, #ir::E::konst(0u64)))
        }
        Expr::IntIsNegative(inner, _) => {
            let (p, n) = emit_int_rec(ir, inner, scope, ctx, bound);
            quote!(#ir::C::lt(#p, #n))
        }
        Expr::Cmp { op, lhs, rhs, .. } => {
            let lk = infer_kind(lhs, scope, ctx, bound);
            let rk = infer_kind(rhs, scope, ctx, bound);
            if lk == ValKind::Opt && rk == ValKind::Opt {
                return emit_ir_opt_cmp(ir, *op, lhs, rhs, scope, ctx, bound);
            }
            if lk == ValKind::Variant && rk == ValKind::Variant {
                let (at, av) = emit_variant_rec(ir, lhs, scope, ctx, bound);
                let (bt, bv) = emit_variant_rec(ir, rhs, scope, ctx, bound);
                let eq = quote!(#ir::C::and(::std::vec![#ir::C::eq(#at, #bt), #ir::C::eq(#av, #bv)]));
                return match op {
                    CmpOp::Eq => eq,
                    CmpOp::Ne => quote!(#ir::C::not(#eq)),
                    _ => unreachable!(),
                };
            }
            if lk == ValKind::Int || rk == ValKind::Int {
                let (ap, an) = emit_int_rec(ir, lhs, scope, ctx, bound);
                let (bp, bn) = emit_int_rec(ir, rhs, scope, ctx, bound);
                let a = quote!(#ir::E::add(#ap, #bn));
                let b = quote!(#ir::E::add(#bp, #an));
                return match op {
                    CmpOp::Lt => quote!(#ir::C::lt(#a, #b)),
                    CmpOp::Le => quote!(#ir::C::le(#a, #b)),
                    CmpOp::Gt => quote!(#ir::C::lt(#b, #a)),
                    CmpOp::Ge => quote!(#ir::C::le(#b, #a)),
                    CmpOp::Eq => quote!(#ir::C::eq(#a, #b)),
                    CmpOp::Ne => quote!(#ir::C::not(#ir::C::eq(#a, #b))),
                };
            }
            if lk == ValKind::Bool && rk == ValKind::Bool {
                match (lhs.as_ref(), rhs.as_ref(), op) {
                    (other, Expr::BoolLit(b, _), CmpOp::Eq)
                    | (Expr::BoolLit(b, _), other, CmpOp::Eq) => {
                        let c = emit_c_rec(ir, other, scope, ctx, bound);
                        return if *b { c } else { quote!(#ir::C::not(#c)) };
                    }
                    (other, Expr::BoolLit(b, _), CmpOp::Ne)
                    | (Expr::BoolLit(b, _), other, CmpOp::Ne) => {
                        let c = emit_c_rec(ir, other, scope, ctx, bound);
                        return if *b { quote!(#ir::C::not(#c)) } else { c };
                    }
                    _ => {}
                }
            }
            let a = emit_e_rec(ir, lhs, scope, ctx, bound);
            let b = emit_e_rec(ir, rhs, scope, ctx, bound);
            match op {
                CmpOp::Lt => quote!(#ir::C::lt(#a, #b)),
                CmpOp::Le => quote!(#ir::C::le(#a, #b)),
                CmpOp::Gt => quote!(#ir::C::lt(#b, #a)),
                CmpOp::Ge => quote!(#ir::C::le(#b, #a)),
                CmpOp::Eq => quote!(#ir::C::eq(#a, #b)),
                CmpOp::Ne => quote!(#ir::C::not(#ir::C::eq(#a, #b))),
            }
        }
        _ => unreachable!("non-boolean expression in condition position"),
    }
}

fn emit_ir_opt_cmp(
    ir: &Path,
    op: CmpOp,
    lhs: &Expr,
    rhs: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> TokenStream {
    let eq_cond = match (lhs, rhs) {
        (Expr::OptNone(_), Expr::OptNone(_)) => quote!(#ir::C::true_c()),
        (other, Expr::OptNone(_)) | (Expr::OptNone(_), other) => {
            let (p, _) = emit_opt_rec(ir, other, scope, ctx, bound);
            if op == CmpOp::Ne {
                return quote!(#ir::C::eq(#p, #ir::E::konst(1u64)));
            }
            quote!(#ir::C::eq(#p, #ir::E::konst(0u64)))
        }
        (other, Expr::OptSome(v, _)) | (Expr::OptSome(v, _), other) => {
            let (p, ov) = emit_opt_rec(ir, other, scope, ctx, bound);
            let ve = emit_e_rec(ir, v, scope, ctx, bound);
            quote!(#ir::C::and(::std::vec![#ir::C::eq(#p, #ir::E::konst(1u64)), #ir::C::eq(#ov, #ve)]))
        }
        _ => {
            let (ap, av) = emit_opt_rec(ir, lhs, scope, ctx, bound);
            let (bp, bv) = emit_opt_rec(ir, rhs, scope, ctx, bound);
            quote! {
                #ir::C::or(::std::vec![
                    #ir::C::and(::std::vec![
                        #ir::C::eq(#ap, #ir::E::konst(0u64)),
                        #ir::C::eq(#bp, #ir::E::konst(0u64)),
                    ]),
                    #ir::C::and(::std::vec![
                        #ir::C::eq(#ap, #ir::E::konst(1u64)),
                        #ir::C::eq(#bp, #ir::E::konst(1u64)),
                        #ir::C::eq(#av, #bv),
                    ]),
                ])
            }
        }
    };
    match op {
        CmpOp::Eq => eq_cond,
        CmpOp::Ne => quote!(#ir::C::not(#eq_cond)),
        _ => unreachable!("only Eq/Ne allowed on Option"),
    }
}

pub fn emit_ir_phase_membership(ir: &Path, phase_var: &str, leaves: &[u64]) -> TokenStream {
    if leaves.len() == 1 {
        let idx = leaves[0];
        return quote!(#ir::C::eq(#ir::E::var(#phase_var), #ir::E::konst(#idx)));
    }
    // Check if sorted leaves form a contiguous range [lo..=hi]
    let lo = *leaves.first().unwrap();
    let hi = *leaves.last().unwrap();
    let contiguous = leaves.len() as u64 == hi - lo + 1
        && leaves.iter().enumerate().all(|(i, &v)| v == lo + i as u64);
    if contiguous {
        if lo == 0 {
            quote!(#ir::C::le(#ir::E::var(#phase_var), #ir::E::konst(#hi)))
        } else {
            quote! {
                #ir::C::and(::std::vec![
                    #ir::C::le(#ir::E::konst(#lo), #ir::E::var(#phase_var)),
                    #ir::C::le(#ir::E::var(#phase_var), #ir::E::konst(#hi)),
                ])
            }
        }
    } else {
        let eqs: Vec<_> = leaves
            .iter()
            .map(|&idx| quote!(#ir::C::eq(#ir::E::var(#phase_var), #ir::E::konst(#idx))))
            .collect();
        quote!(#ir::C::or(::std::vec![#(#eqs),*]))
    }
}

fn flatten_and<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::LogAnd(a, b, _) = expr {
        flatten_and(a, out);
        flatten_and(b, out);
    } else {
        out.push(expr);
    }
}

fn flatten_or<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::LogOr(a, b, _) = expr {
        flatten_or(a, out);
        flatten_or(b, out);
    } else {
        out.push(expr);
    }
}

// ============================================================================
// Native Rust Codegen (Zero-Overhead Compiled Rust)
// ============================================================================

pub fn emit_rust_u64(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[(String, Ident)],
) -> TokenStream {
    let mut bound = initial_bound.to_vec();
    emit_rust_u64_rec(expr, scope, ctx, &mut bound)
}

pub fn emit_rust_bool(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[(String, Ident)],
) -> TokenStream {
    let mut bound = initial_bound.to_vec();
    emit_rust_bool_rec(expr, scope, ctx, &mut bound)
}

pub fn emit_rust_opt(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[(String, Ident)],
) -> TokenStream {
    let mut bound = initial_bound.to_vec();
    emit_rust_opt_rec(expr, scope, ctx, &mut bound)
}

pub fn emit_rust_i64(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[(String, Ident)],
) -> TokenStream {
    let mut bound = initial_bound.to_vec();
    emit_rust_i64_rec(expr, scope, ctx, &mut bound)
}

pub fn emit_rust_variant(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    initial_bound: &[(String, Ident)],
) -> TokenStream {
    let mut bound = initial_bound.to_vec();
    emit_rust_variant_rec(expr, scope, ctx, &mut bound)
}

fn emit_rust_i64_rec(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> TokenStream {
    if infer_kind(expr, scope, ctx, bound) != ValKind::Int {
        let u = emit_rust_u64_rec(expr, scope, ctx, bound);
        return quote!(((#u) as i64));
    }
    match expr {
        Expr::UnaryNeg(inner, _) => {
            let v = emit_rust_i64_rec(inner, scope, ctx, bound);
            quote!(-(#v))
        }
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            r.rust_ident().expect("runtime ident")
        }
        Expr::BinArith { op, lhs, rhs, .. } => {
            let a = emit_rust_i64_rec(lhs, scope, ctx, bound);
            let b = emit_rust_i64_rec(rhs, scope, ctx, bound);
            match op {
                ArithOp::Add => quote!(((#a) + (#b))),
                ArithOp::Sub => quote!(((#a) - (#b))),
                ArithOp::Mul => quote!(((#a) * (#b))),
            }
        }
        Expr::DivMod {
            is_mod: false,
            lhs,
            divisor,
            ..
        } => {
            let a = emit_rust_i64_rec(lhs, scope, ctx, bound);
            let d = *divisor as i64;
            quote!((#a).div_euclid(#d))
        }
        Expr::MinMax {
            is_max, lhs, rhs, ..
        } => {
            let a = emit_rust_i64_rec(lhs, scope, ctx, bound);
            let b = emit_rust_i64_rec(rhs, scope, ctx, bound);
            if *is_max {
                quote!(::core::cmp::max(#a, #b))
            } else {
                quote!(::core::cmp::min(#a, #b))
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_rust_bool_rec(cond, scope, ctx, bound);
            let t = emit_rust_i64_rec(then_br, scope, ctx, bound);
            let e = emit_rust_i64_rec(else_br, scope, ctx, bound);
            quote!(if #c { #t } else { #e })
        }
        _ => {
            let u = emit_rust_u64_rec(expr, scope, ctx, bound);
            quote!(((#u) as i64))
        }
    }
}

fn emit_rust_variant_rec(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> TokenStream {
    match expr {
        Expr::VariantCtor { path, payload, .. } => {
            let v = emit_rust_u64_rec(payload, scope, ctx, bound);
            quote!(#path(#v))
        }
        Expr::EnumVariant(path) => quote!(#path),
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            let tok = r.rust_ident().expect("runtime ident");
            quote!((#tok).clone())
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_rust_bool_rec(cond, scope, ctx, bound);
            let t = emit_rust_variant_rec(then_br, scope, ctx, bound);
            let e = emit_rust_variant_rec(else_br, scope, ctx, bound);
            quote!(if #c { #t } else { #e })
        }
        _ => unreachable!("validated Variant in native Rust"),
    }
}

fn emit_rust_opt_rec(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> TokenStream {
    match expr {
        Expr::OptNone(_) => quote!(::core::option::Option::<u64>::None),
        Expr::OptSome(inner, _) => {
            let v = emit_rust_u64_rec(inner, scope, ctx, bound);
            quote!(::core::option::Option::Some(#v))
        }
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            r.rust_ident().expect("runtime ident")
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_rust_bool_rec(cond, scope, ctx, bound);
            let t = emit_rust_opt_rec(then_br, scope, ctx, bound);
            let e = emit_rust_opt_rec(else_br, scope, ctx, bound);
            quote!(if #c { #t } else { #e })
        }
        _ => unreachable!("validated Option<Nat> in native Rust"),
    }
}

fn emit_rust_u64_rec(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> TokenStream {
    match expr {
        Expr::IntLit(v, _) => quote!(#v),
        Expr::BoolLit(b, _) => {
            let v = u64::from(*b);
            quote!(#v)
        }
        Expr::EnumVariant(path) => {
            let is_tag_const = path
                .segments
                .last()
                .is_some_and(|s| s.ident.to_string().starts_with("TAG_"));
            if is_tag_const {
                quote!(#path)
            } else {
                quote!((#path).as_u64())
            }
        }
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            let tok = r.rust_ident().expect("runtime ident");
            if r.val_kind() == ValKind::Bool {
                quote!(u64::from(#tok))
            } else {
                tok
            }
        }
        Expr::Flag(id) => {
            let fid = ident_with_prefix("__gdp_f_", &id.to_string(), id.span());
            quote!(u64::from(#fid))
        }
        Expr::Index { target, key, .. } => {
            let (mname, is_after) = resolve_map_target(target, scope, ctx).expect("validated");
            assert!(!is_after);
            let m_ident = ident_with_prefix("__gdp_m_", &mname, Span::call_site());
            let mdef_ident = ident_with_prefix("__gdp_mdef_", &mname, Span::call_site());
            let k_val = emit_rust_u64_rec(key, scope, ctx, bound);
            quote!(#m_ident.get(&(#k_val)).copied().unwrap_or(#mdef_ident))
        }
        Expr::BinArith { op, lhs, rhs, .. } => {
            let a = emit_rust_u64_rec(lhs, scope, ctx, bound);
            let b = emit_rust_u64_rec(rhs, scope, ctx, bound);
            match op {
                ArithOp::Add => quote!(((#a) + (#b))),
                ArithOp::Sub => quote!((#a).saturating_sub(#b)),
                ArithOp::Mul => quote!(((#a) * (#b))),
            }
        }
        Expr::DivMod {
            is_mod,
            lhs,
            divisor,
            ..
        } => {
            if infer_kind(lhs, scope, ctx, bound) == ValKind::Int {
                let a = emit_rust_i64_rec(lhs, scope, ctx, bound);
                let d = *divisor as i64;
                quote!(((#a).rem_euclid(#d) as u64))
            } else {
                let a = emit_rust_u64_rec(lhs, scope, ctx, bound);
                if *is_mod {
                    quote!(((#a) % #divisor))
                } else {
                    quote!(((#a) / #divisor))
                }
            }
        }
        Expr::MinMax {
            is_max, lhs, rhs, ..
        } => {
            let a = emit_rust_u64_rec(lhs, scope, ctx, bound);
            let b = emit_rust_u64_rec(rhs, scope, ctx, bound);
            if *is_max {
                quote!(::core::cmp::max(#a, #b))
            } else {
                quote!(::core::cmp::min(#a, #b))
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_rust_bool_rec(cond, scope, ctx, bound);
            let t = emit_rust_u64_rec(then_br, scope, ctx, bound);
            let e = emit_rust_u64_rec(else_br, scope, ctx, bound);
            quote!(if #c { #t } else { #e })
        }
        Expr::OptUnwrapOr(inner, def, _) => {
            let opt = emit_rust_opt_rec(inner, scope, ctx, bound);
            let d = emit_rust_u64_rec(def, scope, ctx, bound);
            quote!((#opt).unwrap_or(#d))
        }
        Expr::OptValue(inner, _) => {
            let opt = emit_rust_opt_rec(inner, scope, ctx, bound);
            quote!((#opt).unwrap_or(0u64))
        }
        Expr::IntAbs(inner, _) => {
            let v = emit_rust_i64_rec(inner, scope, ctx, bound);
            quote!((#v).unsigned_abs())
        }
        Expr::IntClamped(inner, _) => {
            let v = emit_rust_i64_rec(inner, scope, ctx, bound);
            quote!({ let __x: i64 = #v; if __x > 0 { __x as u64 } else { 0u64 } })
        }
        Expr::VariantTag(inner, _) => {
            let v = emit_rust_variant_rec(inner, scope, ctx, bound);
            quote!((#v).tag())
        }
        Expr::VariantPayload(inner, _) => {
            let v = emit_rust_variant_rec(inner, scope, ctx, bound);
            quote!((#v).payload())
        }
        Expr::UnaryNot(_, _)
        | Expr::Cmp { .. }
        | Expr::LogAnd(_, _, _)
        | Expr::LogOr(_, _, _)
        | Expr::Implies(_, _, _)
        | Expr::Forall { .. }
        | Expr::OptIsSome(_, _)
        | Expr::OptIsNone(_, _)
        | Expr::IntIsNegative(_, _)
        | Expr::InState { .. } => {
            let b = emit_rust_bool_rec(expr, scope, ctx, bound);
            quote!(u64::from(#b))
        }
        Expr::Before(_)
        | Expr::After(_)
        | Expr::Out(_)
        | Expr::OptNone(_)
        | Expr::OptSome(_, _)
        | Expr::UnaryNeg(_, _)
        | Expr::VariantCtor { .. } => {
            unreachable!("invalid expression in native u64 position")
        }
    }
}

fn emit_rust_bool_rec(
    expr: &Expr,
    scope: &Scope,
    ctx: ContextKind,
    bound: &mut Vec<(String, Ident)>,
) -> TokenStream {
    match expr {
        Expr::BoolLit(b, _) => quote!(#b),
        Expr::Flag(id) => {
            let fid = ident_with_prefix("__gdp_f_", &id.to_string(), id.span());
            quote!(#fid)
        }
        Expr::Ident(id) => {
            let r = resolve_ident(id, scope, ctx, bound).expect("validated");
            r.rust_ident().expect("runtime ident")
        }
        Expr::InState { after, path, .. } => {
            assert!(!after);
            let joined = path
                .iter()
                .map(|i| i.to_string())
                .collect::<Vec<_>>()
                .join("::");
            let leaves = scope.find_chart_state(&joined).expect("validated state");
            let phase_id = ident_with_prefix("__gdp_s_", "phase", Span::call_site());
            quote!(::core::matches!(#phase_id, #(#leaves)|*))
        }
        Expr::UnaryNot(inner, _) => {
            let b = emit_rust_bool_rec(inner, scope, ctx, bound);
            quote!(!(#b))
        }
        Expr::LogAnd(a, b, _) => {
            let ba = emit_rust_bool_rec(a, scope, ctx, bound);
            let bb = emit_rust_bool_rec(b, scope, ctx, bound);
            quote!(((#ba) && (#bb)))
        }
        Expr::LogOr(a, b, _) => {
            let ba = emit_rust_bool_rec(a, scope, ctx, bound);
            let bb = emit_rust_bool_rec(b, scope, ctx, bound);
            quote!(((#ba) || (#bb)))
        }
        Expr::Implies(a, b, _) => {
            let ba = emit_rust_bool_rec(a, scope, ctx, bound);
            let bb = emit_rust_bool_rec(b, scope, ctx, bound);
            quote!((!(#ba) || (#bb)))
        }
        Expr::OptIsSome(inner, _) => {
            let opt = emit_rust_opt_rec(inner, scope, ctx, bound);
            quote!((#opt).is_some())
        }
        Expr::OptIsNone(inner, _) => {
            let opt = emit_rust_opt_rec(inner, scope, ctx, bound);
            quote!((#opt).is_none())
        }
        Expr::IntIsNegative(inner, _) => {
            let v = emit_rust_i64_rec(inner, scope, ctx, bound);
            quote!(((#v) < 0i64))
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = emit_rust_bool_rec(cond, scope, ctx, bound);
            let t = emit_rust_bool_rec(then_br, scope, ctx, bound);
            let e = emit_rust_bool_rec(else_br, scope, ctx, bound);
            quote!(if #c { #t } else { #e })
        }
        Expr::Cmp { op, lhs, rhs, .. } => {
            let lk = infer_kind(lhs, scope, ctx, bound);
            let rk = infer_kind(rhs, scope, ctx, bound);
            if lk == ValKind::Opt && rk == ValKind::Opt {
                let a = emit_rust_opt_rec(lhs, scope, ctx, bound);
                let b = emit_rust_opt_rec(rhs, scope, ctx, bound);
                return match op {
                    CmpOp::Eq => quote!(((#a) == (#b))),
                    CmpOp::Ne => quote!(((#a) != (#b))),
                    _ => unreachable!(),
                };
            }
            if lk == ValKind::Variant && rk == ValKind::Variant {
                let a = emit_rust_variant_rec(lhs, scope, ctx, bound);
                let b = emit_rust_variant_rec(rhs, scope, ctx, bound);
                return match op {
                    CmpOp::Eq => quote!(((#a) == (#b))),
                    CmpOp::Ne => quote!(((#a) != (#b))),
                    _ => unreachable!(),
                };
            }
            if lk == ValKind::Int || rk == ValKind::Int {
                let a = emit_rust_i64_rec(lhs, scope, ctx, bound);
                let b = emit_rust_i64_rec(rhs, scope, ctx, bound);
                return match op {
                    CmpOp::Lt => quote!(((#a) < (#b))),
                    CmpOp::Le => quote!(((#a) <= (#b))),
                    CmpOp::Gt => quote!(((#a) > (#b))),
                    CmpOp::Ge => quote!(((#a) >= (#b))),
                    CmpOp::Eq => quote!(((#a) == (#b))),
                    CmpOp::Ne => quote!(((#a) != (#b))),
                };
            }
            if lk == ValKind::Bool && rk == ValKind::Bool {
                let a = emit_rust_bool_rec(lhs, scope, ctx, bound);
                let b = emit_rust_bool_rec(rhs, scope, ctx, bound);
                return match op {
                    CmpOp::Eq => quote!(((#a) == (#b))),
                    CmpOp::Ne => quote!(((#a) != (#b))),
                    CmpOp::Lt => quote!((u64::from(#a) < u64::from(#b))),
                    CmpOp::Le => quote!((u64::from(#a) <= u64::from(#b))),
                    CmpOp::Gt => quote!((u64::from(#a) > u64::from(#b))),
                    CmpOp::Ge => quote!((u64::from(#a) >= u64::from(#b))),
                };
            }
            let a = emit_rust_u64_rec(lhs, scope, ctx, bound);
            let b = emit_rust_u64_rec(rhs, scope, ctx, bound);
            match op {
                CmpOp::Lt => quote!(((#a) < (#b))),
                CmpOp::Le => quote!(((#a) <= (#b))),
                CmpOp::Gt => quote!(((#a) > (#b))),
                CmpOp::Ge => quote!(((#a) >= (#b))),
                CmpOp::Eq => quote!(((#a) == (#b))),
                CmpOp::Ne => quote!(((#a) != (#b))),
            }
        }
        Expr::Forall { keys, body, .. } => {
            let prev_len = bound.len();
            let mut key_idents = Vec::with_capacity(keys.len());
            for k in keys {
                let kid = ident_with_prefix(
                    &format!("__gdp_k{}_", bound.len()),
                    &k.to_string(),
                    k.span(),
                );
                bound.push((k.to_string(), kid.clone()));
                key_idents.push(kid);
            }
            let mut acc = emit_rust_bool_rec(body, scope, ctx, bound);
            bound.truncate(prev_len);

            for kid in key_idents.into_iter().rev() {
                acc = quote!(__gdp_keys.iter().copied().all(|#kid| #acc));
            }
            if scope.maps.is_empty() {
                quote!({
                    let __gdp_keys: [u64; 1] = [0u64];
                    #acc
                })
            } else {
                let map_refs: Vec<_> = scope
                    .maps
                    .iter()
                    .map(|(m, _)| ident_with_prefix("__gdp_m_", m, Span::call_site()))
                    .collect();
                quote!({
                    let mut __gdp_keys = ::std::collections::BTreeSet::<u64>::new();
                    let mut __gdp_past: u64 = 0u64;
                    __gdp_keys.insert(0u64);
                    #(
                        for &__k in #map_refs.keys() {
                            __gdp_keys.insert(__k);
                            if __k.saturating_add(1) > __gdp_past {
                                __gdp_past = __k.saturating_add(1);
                            }
                        }
                    )*
                    __gdp_keys.insert(__gdp_past);
                    #acc
                })
            }
        }
        _ => unreachable!("non-boolean expression in native bool position"),
    }
}
