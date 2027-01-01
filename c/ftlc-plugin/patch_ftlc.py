#!/usr/bin/env python3
"""Version-agnostic, feature-probing semantic patcher for FTLC (>= 0.5.9).

Applies optional surgical enhancements to an upstream FTLC source tree without
relying on fragile unified-diff line numbers (which drift by hundreds of lines
between FTLC minor/patch releases):

  1. compound-loader: longest-suffix matching in Plugin::find_loader() so
     __load("*.gdp.json") coexists with FTLC's built-in json.cpp loader.
     (Stock FTLC already supports single-extension .gdpcert/.gdp/.gdpspec/
     .gdpconflicts out of the box.)

  2. c23-import: unlocks __import(...) in strict ISO C23 (-std=c23) TUs by
     passing per-TU `unit_cxx` through ProviderPass into Ftl::Plugin::FileIn.cxx.
     (Stock FTLC already supports __import in C++23/C++26 and __load in C23.)

Each feature is:
  - Feature-probed first: if upstream FTLC already supports it, it is a no-op.
  - Atomic: all target files for a feature are validated before any file is
    written, so a layout change in a future FTLC release never leaves a
    half-patched tree.
  - Graceful by default: if upstream internals change in a future FTLC version,
    the feature is cleanly skipped with a clear warning (pass --strict to fail
    closed instead).
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def write_text(path: Path, text: str) -> None:
    path.write_text(text, encoding="utf-8")


def apply_exact_replacements(
    text: str, replacements: list[tuple[str, str, str]]
) -> tuple[str | None, str | None]:
    """Apply a sequence of unique exact-substring replacements.

    Returns (new_text, None) on success, or (None, error_reason) if any anchor
    is missing or ambiguous.
    """
    cur = text
    for label, old, new in replacements:
        count = cur.count(old)
        if count == 0:
            return None, f"anchor not found ({label})"
        if count > 1:
            return None, f"anchor ambiguous ({label}: {count} matches)"
        cur = cur.replace(old, new, 1)
    return cur, None


def extract_function_body(text: str, sig_regex: str) -> str | None:
    m = re.search(sig_regex, text)
    if not m:
        return None
    brace = text.find("{", m.end() - 1)
    if brace < 0:
        return None
    depth = 0
    for i in range(brace, len(text)):
        ch = text[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[m.start() : i + 1]
    return None


def patch_compound_loader(ftlc_src: Path, check_only: bool) -> tuple[str, str]:
    load_cpp = ftlc_src / "src/plugin/load.cpp"
    plugin_cpp = ftlc_src / "src/plugin/plugin.cpp"
    for p in (load_cpp, plugin_cpp):
        if not p.is_file():
            return "skipped", f"missing {p.relative_to(ftlc_src)}"

    load_src = read_text(load_cpp)
    plugin_src = read_text(plugin_cpp)

    find_loader_body = extract_function_body(
        plugin_src, r"const\s+Plugin\s*\*\s*find_loader\s*\([^)]*\)\s*\{"
    )
    format_of_body = extract_function_body(
        load_src, r"auto\s+format_of\s*=\s*\[&\]\s*\(\s*const\s+String&\s+path\s*\)\s*\{"
    )

    loader_has_suffix = bool(
        find_loader_body
        and (
            "best_len" in find_loader_body
            or "ends_with" in find_loader_body
            or ".substr(" in find_loader_body
        )
    )
    format_of_passes_base = bool(
        format_of_body
        and "rfind('.')" not in format_of_body
        and "find_loader(" in format_of_body
    )

    if loader_has_suffix and format_of_passes_base:
        return "already-supported", "compound-loader already supported in FTLC source"

    new_load, err = apply_exact_replacements(
        load_src,
        [
            (
                "load.cpp:format_of",
                "        usize dot = path.rfind('.'), sl = path.rfind('/');\n"
                "        if (dot != String::npos && (sl == String::npos || dot > sl))\n"
                "            fmt = Plugin::find_loader(StringView(path).substr(dot));",
                "        usize sl = path.rfind('/');\n"
                "        StringView base = sl == String::npos ? StringView(path) : StringView(path).substr(sl + 1);\n"
                "        if (base.find('.') != StringView::npos) fmt = Plugin::find_loader(base);",
            )
        ],
    )
    if new_load is None:
        return "skipped", f"src/plugin/load.cpp layout changed: {err}"

    new_plugin, err = apply_exact_replacements(
        plugin_src,
        [
            (
                "plugin.cpp:find_loader",
                "const Plugin* find_loader(StringView ext) {\n"
                "    check_registry();\n"
                "    for (const Plugin* p : all())\n"
                "        for (const char* e : p->loaders)\n"
                "            if (e && iequal(e, ext)) return p;\n"
                "    return nullptr;\n"
                "}",
                "const Plugin* find_loader(StringView ext) {\n"
                "    check_registry();\n"
                "    const Plugin* best = nullptr;\n"
                "    usize best_len = 0;\n"
                "    for (const Plugin* p : all())\n"
                "        for (const char* e : p->loaders)\n"
                "            if (e) {\n"
                "                StringView s = e;\n"
                "                if (s.size() > best_len && s.size() <= ext.size()\n"
                "                    && iequal(s, ext.substr(ext.size() - s.size())))\n"
                "                    best = p, best_len = s.size();\n"
                "            }\n"
                "    return best;\n"
                "}",
            )
        ],
    )
    if new_plugin is None:
        return "skipped", f"src/plugin/plugin.cpp layout changed: {err}"

    if not check_only:
        write_text(load_cpp, new_load)
        write_text(plugin_cpp, new_plugin)
    return "patched", "applied longest-suffix find_loader (enables __load(\"*.gdp.json\"))"


def patch_c23_import(ftlc_src: Path, check_only: bool) -> tuple[str, str]:
    main_cpp = ftlc_src / "src/driver/main.cpp"
    lexer_cpp = ftlc_src / "src/front/lexer.cpp"
    parse_decls_cpp = ftlc_src / "src/front/parse_decls.cpp"
    for p in (main_cpp, lexer_cpp, parse_decls_cpp):
        if not p.is_file():
            return "skipped", f"missing {p.relative_to(ftlc_src)}"

    main_src = read_text(main_cpp)
    lexer_src = read_text(lexer_cpp)
    parse_src = read_text(parse_decls_cpp)

    import_decl_body = extract_function_body(
        parse_src, r"bool\s+Parser::import_decl\s*\(\s*\)\s*\{"
    )
    parse_allows_c = bool(
        import_decl_body and "'__import' is C++ only" not in import_decl_body
    )
    lexer_allows_c = (
        'if (out.providers && lex_options.cxx && (interner().find("__import")'
        not in lexer_src
        and "out.providers" in lexer_src
    )
    main_allows_c = (
        "bool unit_cxx = true;" in main_src
        or (
            "if (units && unit < units->size() && !(*units)[unit].cxx)"
            not in main_src
            and ".cxx =" in main_src
        )
    )

    if parse_allows_c and lexer_allows_c and main_allows_c:
        return "already-supported", "strict C23 __import already supported in FTLC source"

    new_parse, err = apply_exact_replacements(
        parse_src,
        [
            (
                "parse_decls.cpp:import_decl",
                "bool Parser::import_decl() {\n"
                "    if (peek(1).kind != Tok::LParen) return false;\n"
                "    SrcLoc at = peek().loc();\n"
                "    if (!cxx()) fatal(at, \"'__import' is C++ only\");\n"
                "    if (class_body_depth_) fatal(at, \"'__import' can only appear at namespace scope\");",
                "bool Parser::import_decl() {\n"
                "    if (peek(1).kind != Tok::LParen) return false;\n"
                "    SrcLoc at = peek().loc();\n"
                "    if (class_body_depth_) fatal(at, \"'__import' can only appear at namespace scope\");",
            )
        ],
    )
    if new_parse is None:
        return "skipped", f"src/front/parse_decls.cpp layout changed: {err}"

    new_lexer, err = apply_exact_replacements(
        lexer_src,
        [
            (
                "lexer.cpp:providers",
                '    if (out.providers && lex_options.cxx && (interner().find("__import") >= 0 || interner().find("__import_type") >= 0))',
                '    if (out.providers && (interner().find("__import") >= 0 || (lex_options.cxx && interner().find("__import_type") >= 0)))',
            )
        ],
    )
    if new_lexer is None:
        return "skipped", f"src/front/lexer.cpp layout changed: {err}"

    new_main, err = apply_exact_replacements(
        main_src,
        [
            (
                "main.cpp:ProviderPass.unit_cxx",
                "    u32 sym_import = 0, sym_type = 0, sym_done = 0, sym_tu_end = 0;\n"
                "    u32 unit = 0;\n",
                "    u32 sym_import = 0, sym_type = 0, sym_done = 0, sym_tu_end = 0;\n"
                "    u32 unit = 0;\n"
                "    bool unit_cxx = true;\n",
            ),
            (
                "main.cpp:ProviderPass.pass_loop",
                "            if (units && unit < units->size() && !(*units)[unit].cxx) {\n"
                "                res.insert(res.end(), t.begin() + ub, t.begin() + ue);\n"
                "                ub = ue;\n"
                "                continue;\n"
                "            }\n"
                "            dirs = units && unit < units->size() ? &(*units)[unit].include_dirs : &x->dirs;\n"
                "            unit_plugins.clear();\n"
                "            usize lits = l.plugin_uses.size();\n"
                "            Vec<Ftl::Token> head, body;\n"
                "            Vec<Pair<usize, String>> named;\n"
                "            for (usize k = ub; k < ue; ++k)\n"
                "                if (call_at(t, k, ue, sym_type)) {\n"
                "                    scope.clear();\n"
                "                    named.push_back({k, provide(path_at(t, k), t[k + 2].loc(), nullptr, true, head)});\n"
                "                }\n"
                "            scope.clear();\n"
                "            emit(t, ub, ue, nullptr, body, &named);",
                "            unit_cxx = units && unit < units->size() ? (*units)[unit].cxx : Ftl::lex_options.cxx;\n"
                "            dirs = units && unit < units->size() ? &(*units)[unit].include_dirs : &x->dirs;\n"
                "            unit_plugins.clear();\n"
                "            usize lits = l.plugin_uses.size();\n"
                "            Vec<Ftl::Token> head, body;\n"
                "            Vec<Pair<usize, String>> named;\n"
                "            if (unit_cxx) {\n"
                "                for (usize k = ub; k < ue; ++k)\n"
                "                    if (call_at(t, k, ue, sym_type)) {\n"
                "                        scope.clear();\n"
                "                        named.push_back({k, provide(path_at(t, k), t[k + 2].loc(), nullptr, true, head)});\n"
                "                    }\n"
                "            }\n"
                "            scope.clear();\n"
                "            emit(t, ub, ue, nullptr, body, unit_cxx ? &named : nullptr);",
            ),
            (
                "main.cpp:ProviderPass.cache_keys",
                '        String rest = "\\n" + (type ? ns : scope) + "\\n" + fid;\n'
                '        String hkey = "h" + rest, ukey = std::to_string(unit) + rest, key = hdr ? hkey : ukey;\n'
                "        usize first = SIZE_MAX;\n"
                "        for (const String* k : {&hkey, &ukey})\n"
                "            if (auto it = provided_at.find(*k); it != provided_at.end()) first = min(first, it->second);\n"
                "        if (first != SIZE_MAX) {\n"
                '            if (auto o = outs.find("h" + fid); hdr && o != outs.end()) foreign_reads.push_back({o->second.first, at.line});\n'
                "            return provided[first].failed ? String() : provided[first].name;\n"
                "        }\n"
                "        usize me = provided.size();\n"
                "        provided.push_back({});\n"
                "        provided_at.emplace(key, me);\n"
                '        auto [fo, run] = outs.try_emplace(hdr ? "h" + fid : fid);',
                '        String lang = unit_cxx ? "x" : "c";\n'
                '        String rest = "\\n" + lang + "\\n" + (type ? ns : scope) + "\\n" + fid;\n'
                '        String hkey = "h" + rest, ukey = std::to_string(unit) + rest, key = hdr ? hkey : ukey;\n'
                "        usize first = SIZE_MAX;\n"
                "        for (const String* k : {&hkey, &ukey})\n"
                "            if (auto it = provided_at.find(*k); it != provided_at.end()) first = min(first, it->second);\n"
                "        if (first != SIZE_MAX) {\n"
                '            if (auto o = outs.find(lang + "h" + fid); hdr && o != outs.end()) foreign_reads.push_back({o->second.first, at.line});\n'
                "            return provided[first].failed ? String() : provided[first].name;\n"
                "        }\n"
                "        usize me = provided.size();\n"
                "        provided.push_back({});\n"
                "        provided_at.emplace(key, me);\n"
                '        auto [fo, run] = outs.try_emplace(lang + (hdr ? "h" : "m") + fid);',
            ),
            (
                "main.cpp:ProviderPass.FileIn",
                "        Ftl::Plugin::FileIn in{.path = found, .bytes = bytes, .diags = &o, .plugin = pl};",
                "        Ftl::Plugin::FileIn in{.path = found, .bytes = bytes, .cxx = unit_cxx, .diags = &o, .plugin = pl};",
            ),
            (
                "main.cpp:ProviderPass.lex_cxx_enter",
                "        Vec<Ftl::Token>& sub = out.sub;\n"
                "        for (const Out::Piece& pc : o.pieces) {",
                "        Vec<Ftl::Token>& sub = out.sub;\n"
                "        bool saved_cxx = Ftl::lex_options.cxx;\n"
                "        Ftl::lex_options.cxx = unit_cxx;\n"
                "        for (const Out::Piece& pc : o.pieces) {",
            ),
            (
                "main.cpp:ProviderPass.lex_cxx_exit",
                "                sub.push_back(s);\n"
                "            }\n"
                "        }\n"
                "        out.type = std::move(o.type);",
                "                sub.push_back(s);\n"
                "            }\n"
                "        }\n"
                "        Ftl::lex_options.cxx = saved_cxx;\n"
                "        out.type = std::move(o.type);",
            ),
        ],
    )
    if new_main is None:
        return "skipped", f"src/driver/main.cpp layout changed: {err}"

    if not check_only:
        write_text(parse_decls_cpp, new_parse)
        write_text(lexer_cpp, new_lexer)
        write_text(main_cpp, new_main)
    return "patched", "unlocked native strict ISO C23 __import (sets FileIn.cxx = unit_cxx)"


def main() -> int:
    ap = argparse.ArgumentParser(description="Version-agnostic FTLC semantic patcher")
    ap.add_argument("--ftlc-src", required=True, help="Path to FTLC source tree")
    ap.add_argument(
        "--strict",
        action="store_true",
        help="Fail closed if any enabled patch cannot be applied",
    )
    ap.add_argument("--check-only", action="store_true", help="Probe without modifying files")
    ap.add_argument("--skip-compound-loader", action="store_true")
    ap.add_argument("--skip-c23-import", action="store_true")
    args = ap.parse_args()

    ftlc_src = Path(args.ftlc_src)
    if not ftlc_src.is_dir():
        print(f"[gdp-ftlc-plugin] error: FTLC source directory not found: {ftlc_src}", file=sys.stderr)
        return 2

    features = []
    if not args.skip_compound_loader:
        features.append(("compound-loader", patch_compound_loader))
    if not args.skip_c23_import:
        features.append(("c23-import", patch_c23_import))

    had_skip = False
    for name, fn in features:
        status, detail = fn(ftlc_src, args.check_only)
        if status == "skipped":
            had_skip = True
            stream = sys.stderr
            prefix = "error" if args.strict else "warning"
            print(
                f"[gdp-ftlc-plugin] {prefix}: {name}: {detail} "
                f"(continuing in stock FTLC mode; single-extension .gdpcert/.gdp/.gdpspec/.gdpconflicts and C++23/26 __import still work)"
                if not args.strict
                else f"[gdp-ftlc-plugin] {prefix}: {name}: {detail}",
                file=stream,
            )
        else:
            print(f"[gdp-ftlc-plugin] {name}: [{status}] {detail}")

    if args.strict and had_skip:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
