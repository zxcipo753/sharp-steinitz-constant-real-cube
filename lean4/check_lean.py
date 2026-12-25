#!/usr/bin/env python3
"""SharpSteinitz cold project build and export replay on Colab.

Run from the project root with a populated dependency cache. The default run
uses an empty project build directory. A kernel pass on a partial development
is recorded separately from a proof of the two closed statements.
"""
from __future__ import annotations
from pathlib import Path
import argparse, concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys, time
from array import array

INVENTORY = "import Lean\nimport SharpSteinitz\nopen Lean in\nrun_cmd do\n  let env ← getEnv\n  for md in env.header.moduleData, mn in env.header.moduleNames do\n    if (`SharpSteinitz).isPrefixOf mn then\n      IO.println s!\"MODULE {mn}\"\n      for decl in md.constants do\n        let n := decl.name\n        if decl.isUnsafe then throwError \"unsafe declaration {n}\"\n        if decl matches .axiomInfo _ then throwError \"local axiom {n}\"\n        if !n.isInternal then\n          let k := if decl matches .thmInfo _ then \"THM\" else \"OTHER\"\n          IO.println s!\"{k} {n}\""
GATE_SHA = "57ae3cdc3aa0003580e8708576f49a7e919c77096eefa25cc81b6807e65685aa"
SPEC_SHA = "0ae1429e1757543f980c5d3755819e9139b924d208573e1c6590797d0794b561"
TOOLS = {
 "lake":"8ba83c98f76562d03b8dbc33f1057151ba6cbb121679dde76b2260ccc90495e1",
 "lean":"bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38",
 "leanchecker":"12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6",
 "leanchecker-paranoid":"ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274",
 "leanexport":"f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074",
 "nanoda_bin":"cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5"
}
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
TOOLCHAIN_PIN = "leanprover/lean4:v4.35.0"
LEAN_VERSION_PIN = "4.35.0"
LEAN_GITHASH_PIN = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
EXPORTER_NAME_PIN = "lean4export"
EXPORTER_VERSION_PIN = "3.1.0"
FORMAT_VERSION_PIN = "3.1.0"
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
EXPECTED_NANODA_AXIOM_LINES: frozenset[str] = frozenset({
    "axiom propext {a b : Prop} : Iff a b → Eq a b",
    "axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)",
    "axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α",
})

FORBIDDEN_PATTERN = re.compile(
    r"\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|axioms|implemented_by|extern|partial|opaque|"
    r"run_cmd|run_meta|run_elab|elab_rules|declare_syntax_cat|addDecl|mkPrivateName|modifyEnv)\b"
    r"|\bset_option\s+linter\s*\."
)
HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
AXIOM_ANY_BLOCK_RE = re.compile(
    r"'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    re.S,
)
NANODA_LINE_RE = re.compile(r"^Checked (\d+) declarations with no errors$")

LeanName = tuple[tuple[str, str | int], ...]


def to_lean_name(dotted: str) -> LeanName:
    return tuple(("str", part) for part in dotted.split("."))


def lean_name_to_str(name: LeanName) -> str:
    return ".".join(str(v) for _, v in name)


def _no_dup_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise RuntimeError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def json_loads_strict(text: str | bytes) -> object:
    return json.loads(text, object_pairs_hook=_no_dup_pairs)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(msg)


def _is_nonneg_int(x: object) -> bool:
    return type(x) is int and x >= 0

def _match_char_literal(src: str, i: int) -> int | None:
    """If `src[i]` starts a Lean character literal `'...'` (not a prime suffix), return end index + 1."""
    if i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_?!'"):
        return None
    if i + 2 >= len(src):
        return None
    if src[i + 1] == "\\":
        if i + 5 < len(src) and src[i + 2] == "x" and src[i + 5] == "'":
            return i + 6
        if i + 7 < len(src) and src[i + 2] == "u" and src[i + 7] == "'":
            return i + 8
        if i + 3 < len(src) and src[i + 3] == "'":
            return i + 4
        return None
    if src[i + 1] != "\n" and src[i + 1] != "'" and src[i + 2] == "'":
        return i + 3
    return None


def lean_code(src: str, name: str) -> str:
    """Elide nested block comments, line comments, plain strings, and char literals.

    Retains character offsets and newlines. Explicitly rejects unsupported tricky syntax
    (guillemets `«`/`»`, interpolated strings `!"`, and ALL raw string delimiters `r#*"`
    with 0 or more `#`) outside comments and plain strings.
    """
    buf = list(src)
    closing = dict(zip("([{⟨", ")]}⟩"))
    stack: list[tuple[str, int]] = []
    i = depth = 0
    n = len(src)
    while i < n:
        c = src[i]
        if src.startswith("/-", i):
            depth += 1
            buf[i:i + 2] = "  "
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            buf[i:i + 2] = "  "
            i += 2
        elif depth:
            if c != "\n":
                buf[i] = " "
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            buf[i:j] = " " * (j - i)
            i = j
        elif c in ("«", "»"):
            line = src.count("\n", 0, i) + 1
            raise RuntimeError(f"{name}:{line}: guillemet-quoted identifier `{c}` forbidden by audit policy")
        elif c == "!" and i + 1 < n and src[i + 1] == '"':
            line = src.count("\n", 0, i) + 1
            raise RuntimeError(f"{name}:{line}: interpolated string `!...\"` forbidden by audit policy")
        elif c == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
            k = i + 1
            while k < n and src[k] == "#":
                k += 1
            if k < n and src[k] == '"':
                line = src.count("\n", 0, i) + 1
                raise RuntimeError(f"{name}:{line}: raw string `{src[i:k + 1]}` forbidden by audit policy")
            i += 1
        elif c == "'":
            end_ch = _match_char_literal(src, i)
            if end_ch is not None:
                buf[i:end_ch] = " " * (end_ch - i)
                i = end_ch
            else:
                i += 1
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            require(j < n, f"{name}: unterminated string")
            buf[i:j + 1] = ["\n" if ch == "\n" else " " for ch in src[i:j + 1]]
            i = j + 1
        else:
            if c in closing:
                stack.append((closing[c], i))
            elif c in closing.values():
                if not stack or stack.pop()[0] != c:
                    raise RuntimeError(f"{name}:{src.count(chr(10), 0, i) + 1}: unexpected {c}")
            i += 1
    require(not depth, f"{name}: unterminated block comment")
    require(not stack, f"{name}: unclosed delimiters {stack[-3:]}")
    return "".join(buf)


def parse_print_axioms_output(stdout: str, expected_targets: tuple[str, ...]) -> dict[str, list[str]]:
    """Parse `#print axioms` output strictly: consume ALL non-whitespace text, reject duplicates,
    repeated axiom names within a target, residual garbage, truncated blocks, or unpermitted axioms."""
    reported: dict[str, list[str]] = {}
    pos = 0
    n = len(stdout)
    while pos < n:
        while pos < n and stdout[pos].isspace():
            pos += 1
        if pos >= n:
            break
        m = AXIOM_ANY_BLOCK_RE.match(stdout, pos)
        if m is None:
            snippet = stdout[pos:pos + 160].replace("\n", "\\n")
            raise RuntimeError(f"Unexpected trailing/unparsed text in `#print axioms` output: {snippet!r}")
        name = m.group(1)
        if name in reported:
            raise RuntimeError(f"Duplicate `#print axioms` report for target: {name}")
        raw_ax = m.group(2)
        if raw_ax is None:
            axioms: list[str] = []
        else:
            parts = raw_ax.split(",")
            require(all(part.strip() for part in parts),
                    f"Empty/malformed axiom entry in `#print axioms` for {name}: {raw_ax!r}")
            axioms = [part.strip() for part in parts]
            if len(axioms) != len(set(axioms)):
                raise RuntimeError(f"Duplicate axiom listed in `#print axioms` for {name}: {axioms}")
            extra = set(axioms) - ALLOWED_AXIOMS
            if extra:
                raise RuntimeError(f"Unpermitted axioms for {name}: {sorted(extra)}")
        reported[name] = axioms
        pos = m.end()

    expected_set = set(expected_targets)
    missing = [t for t in expected_targets if t not in reported]
    extra_targets = sorted(set(reported) - expected_set)
    if missing or extra_targets:
        raise RuntimeError(
            f"`#print axioms` target mismatch: missing={missing}, extra={extra_targets}\n{stdout}"
        )
    return reported


# Compact expression-kind codes for full-graph streaming NDJSON structural audit:
_EK_UNSEEN = 0
_EK_SORT = 1
_EK_BVAR = 2
_EK_CONST = 3
_EK_APP = 4
_EK_LAM = 5
_EK_FORALL = 6
_EK_LET = 7
_EK_PROJ = 8
_EK_LIT = 9


def audit_ndjson_export(export_path: Path, expected_thms: tuple[str, ...], roots: list[str]) -> dict[str, object]:
    """Check NDJSON structure, references, declaration safety, roots, counts and allowed axioms."""
    names: list[LeanName] = [()]  # index 0 = anonymous
    next_name_id = 1
    next_level_id = 1
    next_expr_id = 0

    cap = 1024
    ekind = bytearray(cap)
    earg1 = array("I", [0]) * cap
    earg2 = array("I", [0]) * cap
    earg3 = array("I", [0]) * cap

    def has_expr(eid: object) -> bool:
        return type(eid) is int and 0 <= eid < next_expr_id

    def has_name(nid: object) -> bool:
        return type(nid) is int and 0 <= nid < next_name_id

    def has_level(lid: object) -> bool:
        return type(lid) is int and 0 <= lid < next_level_id

    def put_expr(eid: int, kind: int, a1: int, a2: int = 0, a3: int = 0) -> None:
        nonlocal cap, next_expr_id
        require(eid == next_expr_id, f"Non-sequential expr ID {eid} (expected {next_expr_id})")
        if eid >= cap:
            new_cap = cap * 2
            while new_cap <= eid:
                new_cap *= 2
            grow = new_cap - cap
            ekind.extend(bytes(grow))
            earg1.extend(array("I", [0]) * grow)
            earg2.extend(array("I", [0]) * grow)
            earg3.extend(array("I", [0]) * grow)
            cap = new_cap
        ekind[eid] = kind
        earg1[eid] = a1
        earg2[eid] = a2
        earg3[eid] = a3
        next_expr_id += 1

    allowed_axiom_tuples: dict[LeanName, str] = {to_lean_name(ax): ax for ax in ALLOWED_AXIOMS}
    expected_thm_tuples: dict[LeanName, str] = {to_lean_name(t): t for t in expected_thms}

    used_decl_nids: set[int] = set()
    decl_kind: dict[int, str] = {}
    # Each declaration nid -> tuple of root expression IDs (type, value, recursor rule RHSs)
    decl_roots: dict[int, tuple[int, ...]] = {}
    # Each inductive member nid -> tuple of all family member nids (types + ctors + recs)
    ind_family: dict[int, tuple[int, ...]] = {}
    decl_by_name: dict[LeanName, int] = {}
    def_values: dict[LeanName, int] = {}
    found_thms: dict[str, tuple[int, int]] = {}
    axioms: set[str] = set()
    axiom_nids: dict[int, str] = {}
    decl_counts: dict[str, int] = {}
    expanded_decls = 0
    digest = hashlib.sha256()

    def register_decl(nid: int, kind: str, roots: tuple[int, ...], line_no: int) -> LeanName:
        require(has_name(nid) and nid != 0, f"Invalid declaration name ID {nid!r} at line {line_no}")
        tname = names[nid]
        require(nid not in decl_kind and tname not in decl_by_name,
                f"Duplicate declaration name {lean_name_to_str(tname)!r} at line {line_no}")
        decl_kind[nid] = kind
        decl_roots[nid] = roots
        decl_by_name[tname] = nid
        return tname

    def check_name_list(vals: object, ctx: str) -> list[int]:
        require(isinstance(vals, list), f"Expected name-ID list for {ctx}")
        out: list[int] = []
        for x in vals:
            require(has_name(x) and x != 0, f"Invalid name ID {x!r} in {ctx}")
            assert isinstance(x, int)
            out.append(x)
        return out

    with export_path.open("rb") as stream:
        header = stream.readline()
        if not header:
            raise RuntimeError("Empty leanexport output")
        digest.update(header)
        header_obj = json_loads_strict(header)
        require(isinstance(header_obj, dict) and set(header_obj.keys()) == {"meta"},
                f"Invalid NDJSON header keys: {header_obj!r}")
        meta = header_obj["meta"]
        require(isinstance(meta, dict) and set(meta.keys()) == {"exporter", "format", "lean"},
                f"NDJSON `meta` must contain exact keys exporter/format/lean, got: {meta!r}")
        exp_meta = meta["exporter"]
        require(isinstance(exp_meta, dict) and set(exp_meta.keys()) == {"name", "version"} and
                exp_meta["name"] == EXPORTER_NAME_PIN and exp_meta["version"] == EXPORTER_VERSION_PIN,
                f"Unexpected NDJSON exporter metadata: {exp_meta!r}")
        fmt_meta = meta["format"]
        require(isinstance(fmt_meta, dict) and set(fmt_meta.keys()) == {"version"} and
                fmt_meta["version"] == FORMAT_VERSION_PIN,
                f"Unexpected NDJSON format metadata: {fmt_meta!r}")
        lean_meta = meta["lean"]
        require(isinstance(lean_meta, dict) and set(lean_meta.keys()) == {"version", "githash"},
                f"Unexpected NDJSON lean metadata: {lean_meta!r}")
        lean_ver = lean_meta["version"]
        lean_git = lean_meta["githash"]
        require(lean_ver == LEAN_VERSION_PIN,
                f"Unexpected NDJSON Lean version: {lean_ver!r} (expected {LEAN_VERSION_PIN!r})")
        require(lean_git == LEAN_GITHASH_PIN,
                f"Unexpected NDJSON Lean githash: {lean_git!r} (expected {LEAN_GITHASH_PIN!r})")

        line_count = 1
        for raw_line in stream:
            line_count += 1
            digest.update(raw_line)
            record = json_loads_strict(raw_line)
            require(isinstance(record, dict), f"Non-object NDJSON record at line {line_count}")

            if "in" in record:
                require(len(record) == 2, f"Extra keys in name record at line {line_count}: {list(record.keys())}")
                nid = record["in"]
                require(_is_nonneg_int(nid) and nid == next_name_id,
                        f"Non-sequential/invalid name ID {nid!r} at line {line_count} (expected {next_name_id})")
                if "str" in record:
                    part = record["str"]
                    require(isinstance(part, dict) and set(part.keys()) == {"pre", "str"},
                            f"Invalid str name payload at line {line_count}")
                    pre, atom = part["pre"], part["str"]
                    require(has_name(pre) and isinstance(atom, str),
                            f"Invalid str name fields at line {line_count}")
                    assert isinstance(pre, int)
                    names.append(names[pre] + (("str", atom),))
                elif "num" in record:
                    part = record["num"]
                    require(isinstance(part, dict) and set(part.keys()) == {"pre", "i"},
                            f"Invalid num name payload at line {line_count}")
                    pre, num_v = part["pre"], part["i"]
                    require(has_name(pre) and _is_nonneg_int(num_v),
                            f"Invalid num name fields at line {line_count}")
                    assert isinstance(pre, int) and isinstance(num_v, int)
                    names.append(names[pre] + (("num", num_v),))
                else:
                    raise RuntimeError(f"Unknown name record format at line {line_count}")
                next_name_id += 1
                continue

            if "il" in record:
                require(len(record) == 2, f"Extra keys in level record at line {line_count}: {list(record.keys())}")
                lid = record["il"]
                require(_is_nonneg_int(lid) and lid == next_level_id,
                        f"Non-sequential/invalid level ID {lid!r} at line {line_count} (expected {next_level_id})")
                if "succ" in record:
                    sub = record["succ"]
                    require(has_level(sub), f"Dangling level succ ref at line {line_count}")
                elif "max" in record:
                    pair = record["max"]
                    require(isinstance(pair, list) and len(pair) == 2 and
                            all(has_level(u) for u in pair),
                            f"Dangling level max ref at line {line_count}")
                elif "imax" in record:
                    pair = record["imax"]
                    require(isinstance(pair, list) and len(pair) == 2 and
                            all(has_level(u) for u in pair),
                            f"Dangling level imax ref at line {line_count}")
                elif "param" in record:
                    pn = record["param"]
                    require(has_name(pn) and pn != 0, f"Dangling level param ref at line {line_count}")
                else:
                    raise RuntimeError(f"Unknown level record format at line {line_count}")
                next_level_id += 1
                continue

            if "ie" in record:
                require(len(record) == 2, f"Extra keys in expr record at line {line_count}: {list(record.keys())}")
                eid = record["ie"]
                require(_is_nonneg_int(eid), f"Non-integer expr ID at line {line_count}: {eid!r}")
                assert isinstance(eid, int)
                if "app" in record:
                    app = record["app"]
                    require(isinstance(app, dict) and set(app.keys()) == {"fn", "arg"},
                            f"Malformed app payload at line {line_count}")
                    fn, arg = app["fn"], app["arg"]
                    require(has_expr(fn) and has_expr(arg), f"Dangling app child expr at line {line_count}")
                    put_expr(eid, _EK_APP, fn, arg)
                elif "const" in record:
                    cst = record["const"]
                    require(isinstance(cst, dict) and set(cst.keys()) == {"name", "us"},
                            f"Malformed const payload at line {line_count}")
                    cn, us = cst["name"], cst["us"]
                    require(has_name(cn) and cn != 0 and isinstance(us, list) and
                            all(has_level(u) for u in us),
                            f"Dangling const ref at line {line_count}")
                    used_decl_nids.add(cn)
                    put_expr(eid, _EK_CONST, cn)
                elif "bvar" in record:
                    bv = record["bvar"]
                    require(_is_nonneg_int(bv), f"Invalid bvar at line {line_count}")
                    put_expr(eid, _EK_BVAR, bv)
                elif "sort" in record:
                    sv = record["sort"]
                    require(has_level(sv), f"Dangling sort level at line {line_count}")
                    put_expr(eid, _EK_SORT, sv)
                elif "lam" in record:
                    lm = record["lam"]
                    require(isinstance(lm, dict) and set(lm.keys()) == {"binderInfo", "body", "name", "type"},
                            f"Malformed lam payload at line {line_count}")
                    require(has_name(lm["name"]) and has_expr(lm["type"]) and has_expr(lm["body"]) and
                            isinstance(lm["binderInfo"], str),
                            f"Dangling lam ref at line {line_count}")
                    put_expr(eid, _EK_LAM, lm["type"], lm["body"])
                elif "forallE" in record:
                    fe = record["forallE"]
                    require(isinstance(fe, dict) and set(fe.keys()) == {"binderInfo", "body", "name", "type"},
                            f"Malformed forallE payload at line {line_count}")
                    require(has_name(fe["name"]) and has_expr(fe["type"]) and has_expr(fe["body"]) and
                            isinstance(fe["binderInfo"], str),
                            f"Dangling forallE ref at line {line_count}")
                    put_expr(eid, _EK_FORALL, fe["type"], fe["body"])
                elif "letE" in record:
                    le = record["letE"]
                    require(isinstance(le, dict) and set(le.keys()) == {"body", "name", "nondep", "type", "value"},
                            f"Malformed letE payload at line {line_count}")
                    require(has_name(le["name"]) and has_expr(le["type"]) and
                            has_expr(le["value"]) and has_expr(le["body"]) and
                            isinstance(le["nondep"], bool),
                            f"Dangling letE ref at line {line_count}")
                    put_expr(eid, _EK_LET, le["type"], le["value"], le["body"])
                elif "proj" in record:
                    pr = record["proj"]
                    require(isinstance(pr, dict) and set(pr.keys()) == {"idx", "struct", "typeName"},
                            f"Malformed proj payload at line {line_count}")
                    tn, idx_v, st_e = pr["typeName"], pr["idx"], pr["struct"]
                    require(has_name(tn) and tn != 0 and _is_nonneg_int(idx_v) and has_expr(st_e),
                            f"Dangling proj ref at line {line_count}")
                    used_decl_nids.add(tn)
                    put_expr(eid, _EK_PROJ, tn, st_e)
                elif "natVal" in record:
                    nv = record["natVal"]
                    require(isinstance(nv, str) and len(nv) > 0 and nv.isascii() and nv.isdigit(),
                            f"Invalid natVal payload at line {line_count}: {nv!r}")
                    put_expr(eid, _EK_LIT, 0)
                elif "strVal" in record:
                    sv = record["strVal"]
                    require(isinstance(sv, str), f"Invalid strVal payload at line {line_count}: {sv!r}")
                    put_expr(eid, _EK_LIT, 0)
                else:
                    raise RuntimeError(f"Unknown expr constructor at line {line_count}: {list(record.keys())}")
                continue

            require(len(record) == 1, f"Extra keys in declaration record at line {line_count}: {list(record.keys())}")
            if "axiom" in record:
                ax = record["axiom"]
                require(isinstance(ax, dict) and set(ax.keys()) == {"isUnsafe", "levelParams", "name", "type"},
                        f"Malformed axiom keys at line {line_count}")
                require(ax["isUnsafe"] is False, f"Unsafe axiom forbidden at line {line_count}")
                check_name_list(ax["levelParams"], f"axiom.levelParams@{line_count}")
                nid, t_id = ax["name"], ax["type"]
                require(has_expr(t_id), f"Dangling axiom type at line {line_count}")
                tname = register_decl(nid, "axiom", (t_id,), line_count)
                require(tname in allowed_axiom_tuples,
                        f"Unpermitted axiom in NDJSON export: {lean_name_to_str(tname)!r}")
                ax_str = allowed_axiom_tuples[tname]
                axioms.add(ax_str)
                axiom_nids[nid] = ax_str
                decl_counts["axiom"] = decl_counts.get("axiom", 0) + 1
                expanded_decls += 1
            elif "thm" in record:
                thm = record["thm"]
                require(isinstance(thm, dict) and set(thm.keys()) == {"all", "levelParams", "name", "type", "value"},
                        f"Malformed thm keys at line {line_count}")
                check_name_list(thm["levelParams"], f"thm.levelParams@{line_count}")
                all_nids = check_name_list(thm["all"], f"thm.all@{line_count}")
                nid, t_id, v_id = thm["name"], thm["type"], thm["value"]
                require(nid in all_nids, f"Theorem name {nid} not in thm.all at line {line_count}")
                require(has_expr(t_id) and has_expr(v_id),
                        f"Exported theorem has missing or dangling type/value at line {line_count}")
                require(t_id != v_id, f"Coincident type and value expr ID {t_id} at line {line_count}")
                tname = register_decl(nid, "thm", (t_id, v_id), line_count)
                if tname in expected_thm_tuples:
                    thm_str = expected_thm_tuples[tname]
                    require(thm_str not in found_thms, f"Duplicate exported target theorem in NDJSON: {thm_str}")
                    found_thms[thm_str] = (t_id, v_id)
                decl_counts["thm"] = decl_counts.get("thm", 0) + 1
                expanded_decls += 1
            elif "def" in record:
                df = record["def"]
                require(isinstance(df, dict) and
                        set(df.keys()) == {"all", "hints", "levelParams", "name", "safety", "type", "value"},
                        f"Malformed def keys at line {line_count}")
                require(df["safety"] == "safe", f"Non-safe def forbidden at line {line_count}: {df['safety']!r}")
                check_name_list(df["levelParams"], f"def.levelParams@{line_count}")
                all_nids = check_name_list(df["all"], f"def.all@{line_count}")
                nid, t_id, v_id = df["name"], df["type"], df["value"]
                require(nid in all_nids, f"Def name {nid} not in def.all at line {line_count}")
                require(has_expr(t_id) and has_expr(v_id), f"Malformed def expr refs at line {line_count}")
                tname = register_decl(nid, "def", (t_id, v_id), line_count)
                def_values[tname] = v_id
                decl_counts["def"] = decl_counts.get("def", 0) + 1
                expanded_decls += 1
            elif "opaque" in record:
                op = record["opaque"]
                require(isinstance(op, dict) and
                        set(op.keys()) == {"all", "isUnsafe", "levelParams", "name", "type", "value"},
                        f"Malformed opaque keys at line {line_count}")
                require(op["isUnsafe"] is False, f"Unsafe opaque forbidden at line {line_count}")
                check_name_list(op["levelParams"], f"opaque.levelParams@{line_count}")
                all_nids = check_name_list(op["all"], f"opaque.all@{line_count}")
                nid, t_id, v_id = op["name"], op["type"], op["value"]
                require(nid in all_nids, f"Opaque name {nid} not in opaque.all at line {line_count}")
                require(has_expr(t_id) and has_expr(v_id), f"Malformed opaque expr refs at line {line_count}")
                tname = register_decl(nid, "opaque", (t_id, v_id), line_count)
                require(not (len(tname) > 0 and tname[0] == ("str", "SharpSteinitz")),
                        f"Project opaque declaration forbidden in NDJSON: {lean_name_to_str(tname)!r}")
                decl_counts["opaque"] = decl_counts.get("opaque", 0) + 1
                expanded_decls += 1
            elif "quot" in record:
                qt = record["quot"]
                require(isinstance(qt, dict) and set(qt.keys()) == {"kind", "levelParams", "name", "type"},
                        f"Malformed quot keys at line {line_count}")
                check_name_list(qt["levelParams"], f"quot.levelParams@{line_count}")
                nid, t_id = qt["name"], qt["type"]
                require(has_expr(t_id), f"Malformed quot type at line {line_count}")
                register_decl(nid, "quot", (t_id,), line_count)
                decl_counts["quot"] = decl_counts.get("quot", 0) + 1
                expanded_decls += 1
            elif "inductive" in record:
                ind = record["inductive"]
                require(isinstance(ind, dict) and set(ind.keys()) == {"ctors", "recs", "types"},
                        f"Malformed inductive keys at line {line_count}")
                itypes, ictors, irecs = ind["types"], ind["ctors"], ind["recs"]
                require(isinstance(itypes, list) and len(itypes) >= 1 and
                        isinstance(ictors, list) and isinstance(irecs, list),
                        f"Malformed inductive lists at line {line_count}")
                type_nids: set[int] = set()
                ctor_nids: set[int] = set()
                fam_nids: list[int] = []
                # Pre-validate type names & ctor names so cross-links can be checked strictly.
                for tp in itypes:
                    require(isinstance(tp, dict) and tp.get("isUnsafe") is False,
                            f"Malformed/unsafe inductive type at line {line_count}")
                    check_name_list(tp.get("levelParams"), f"inductive.type.levelParams@{line_count}")
                    nid, t_id = tp.get("name"), tp.get("type")
                    require(has_expr(t_id), f"Dangling inductive type expr at line {line_count}")
                    register_decl(nid, "inductive_type", (t_id,), line_count)
                    type_nids.add(nid)
                    fam_nids.append(nid)
                for ct in ictors:
                    require(isinstance(ct, dict) and ct.get("isUnsafe") is False,
                            f"Malformed/unsafe inductive ctor at line {line_count}")
                    check_name_list(ct.get("levelParams"), f"inductive.ctor.levelParams@{line_count}")
                    nid, t_id, ind_nid = ct.get("name"), ct.get("type"), ct.get("induct")
                    require(ind_nid in type_nids,
                            f"Constructor parent {ind_nid!r} not in inductive types at line {line_count}")
                    require(has_expr(t_id), f"Dangling ctor type expr at line {line_count}")
                    register_decl(nid, "inductive_ctor", (t_id,), line_count)
                    ctor_nids.add(nid)
                    fam_nids.append(nid)
                for tp in itypes:
                    tp_all = check_name_list(tp.get("all"), f"inductive.type.all@{line_count}")
                    require(set(tp_all) == type_nids,
                            f"Inductive type `all` mismatch at line {line_count}")
                    tp_ctors = check_name_list(tp.get("ctors"), f"inductive.type.ctors@{line_count}")
                    require(all(c in ctor_nids for c in tp_ctors),
                            f"Inductive type references undeclared ctor at line {line_count}")
                for rc in irecs:
                    require(isinstance(rc, dict) and rc.get("isUnsafe") is False,
                            f"Malformed/unsafe inductive rec at line {line_count}")
                    check_name_list(rc.get("levelParams"), f"inductive.rec.levelParams@{line_count}")
                    rc_all = check_name_list(rc.get("all"), f"inductive.rec.all@{line_count}")
                    require(set(rc_all) == type_nids,
                            f"Inductive rec `all` mismatch at line {line_count}")
                    nid, t_id = rc.get("name"), rc.get("type")
                    require(has_expr(t_id), f"Dangling rec type expr at line {line_count}")
                    rules = rc.get("rules")
                    require(isinstance(rules, list), f"Malformed rec rules at line {line_count}")
                    rec_roots: list[int] = [t_id]
                    for rl in rules:
                        require(isinstance(rl, dict), f"Malformed rec rule at line {line_count}")
                        r_ctor, r_rhs = rl.get("ctor"), rl.get("rhs")
                        require(has_name(r_ctor) and r_ctor != 0 and
                                (r_ctor in ctor_nids or decl_kind.get(r_ctor) == "inductive_ctor") and
                                has_expr(r_rhs),
                                f"Bad rec rule ctor/rhs at line {line_count}")
                        rec_roots.append(r_rhs)
                    register_decl(nid, "inductive_rec", tuple(rec_roots), line_count)
                    fam_nids.append(nid)
                fam_tuple = tuple(fam_nids)
                for fnid in fam_nids:
                    ind_family[fnid] = fam_tuple
                decl_counts["inductive"] = decl_counts.get("inductive", 0) + 1
                expanded_decls += len(fam_nids)
            else:
                raise RuntimeError(f"Unknown NDJSON record type at line {line_count}: {list(record.keys())}")

    # Post-pass: EVERY referenced const.name and proj.typeName MUST resolve to a declared constant.
    unresolved = [nid for nid in used_decl_nids if nid not in decl_kind]
    if unresolved:
        raise RuntimeError(
            f"NDJSON contains {len(unresolved)} referenced const/proj names with no declaration "
            f"(first: {lean_name_to_str(names[unresolved[0]])!r})"
        )

    missing = set(expected_thms) - set(found_thms)
    require(not missing, f"Missing target theorems in NDJSON export: {sorted(missing)}")

    unseen=[x for x in roots if to_lean_name(x) not in decl_by_name]
    require(not unseen, f'Missing export roots {unseen[:10]}')
    require(len(decl_by_name)==expanded_decls, 'Expanded counter mismatch')
    return {
        "lean_githash": lean_git,
        "lean_version": lean_ver,
        "bytes": export_path.stat().st_size,
        "lines": line_count,
        "sha256": digest.hexdigest(),
        "axioms": sorted(axioms),
        "verified_theorem_roots": len(found_thms),
        "decl_counts": decl_counts,
        "total_exported_decls": sum(decl_counts.values()),
        "expected_expanded_decls": expanded_decls,
        "expr_count": next_expr_id,
    }


def verify_checker_outputs(
    lc_out: str,
    lcp_out: str,
    nanoda_out: str | None,
    expected_expanded_decls: int,
) -> tuple[str, str, str | None, int | None]:
    """Validate exact, unambiguous full stdout from K2, K3, and K4 (exact 3 axiom lines + exact expanded count)."""
    lc_lines = [ln.strip() for ln in lc_out.splitlines() if ln.strip()]
    require(lc_lines == ["Lean default kernel accepts the solution"],
            f"K2 `leanchecker --from-export` unexpected output:\n{lc_out}")
    lc_line = lc_lines[0]

    lcp_lines = [ln.strip() for ln in lcp_out.splitlines() if ln.strip()]
    require(lcp_lines == ["Lean default kernel accepts the solution"],
            f"K3 `leanchecker-paranoid --from-export` unexpected output:\n{lcp_out}")
    lcp_line = lcp_lines[0]

    nanoda_line: str | None = None
    nanoda_decls: int | None = None
    if nanoda_out is not None:
        n_lines = [ln.strip() for ln in nanoda_out.splitlines() if ln.strip()]
        require(len(n_lines) == 4,
                f"K4 `nanoda_bin` expected exactly 4 non-blank lines (3 exact axioms + summary), got {len(n_lines)}:\n{nanoda_out}")
        axiom_lines = n_lines[:-1]
        require(len(set(axiom_lines)) == 3 and set(axiom_lines) == EXPECTED_NANODA_AXIOM_LINES,
                f"K4 `nanoda_bin` axiom pretty-print mismatch:\n  got={axiom_lines!r}\n  expected={sorted(EXPECTED_NANODA_AXIOM_LINES)!r}")
        m = NANODA_LINE_RE.fullmatch(n_lines[-1])
        require(m is not None, f"K4 `nanoda_bin` final line mismatch: {n_lines[-1]!r}")
        nanoda_decls = int(m.group(1))
        require(nanoda_decls == expected_expanded_decls,
                f"K4 `nanoda_bin` checked {nanoda_decls} declarations (expected exact expanded count {expected_expanded_decls})")
        nanoda_line = n_lines[-1]
    return lc_line, lcp_line, nanoda_line, nanoda_decls


def scan(root):
    src = sorted([root/'SharpSteinitz.lean', *(root/'SharpSteinitz').rglob('*.lean')])
    inputs = src + [root/n for n in ('lean-toolchain','lakefile.toml','lake-manifest.json')]
    hashes = {str(f.relative_to(root)):sha256_file(f) for f in inputs}
    require(hashes['SharpSteinitz/SpecGate.lean']==GATE_SHA and hashes['SharpSteinitz/Spec.lean']==SPEC_SHA,'Statement drift')
    require((root/'lean-toolchain').read_text().strip()==TOOLCHAIN_PIN,'Lean toolchain')
    require(not (root/'lakefile.lean').exists(),'Unexpected override')
    manifest=json.loads((root/'lake-manifest.json').read_text())
    require([x['rev'] for x in manifest['packages'] if x['name']=='mathlib']==[PIN],'mathlib revision')
    lines=0
    for f in src:
        s=f.read_text()
        lines += len(s.splitlines())
        code=lean_code(s,str(f))
        for m in FORBIDDEN_PATTERN.finditer(code):
            raise RuntimeError(f"Forbidden {m.group()} in {f}:{1+code[:m.start()].count(chr(10))}")
        if f.stem=='SpecGate':
            require('import SharpSteinitz' not in code,'Gate imports proofs')
    return hashes,lines

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--tracking-proof',help="A closed theorem of type SharpSteinitz.SpecGate.tracking")
    parser.add_argument('--orders-proof',help="A closed theorem of type SharpSteinitz.SpecGate.sharpOrders")
    args=parser.parse_args()
    root=Path(__file__).resolve().parent
    out=args.out.resolve()
    require(set(os.sched_getaffinity(0)) <= set(range(4,8)),'Expected Colab cores 4-7')
    require(os.environ.get('LEAN_NUM_THREADS')=='4','Expected LEAN_NUM_THREADS=4')
    out.mkdir(parents=True,exist_ok=False)
    work=out/'cold'
    evidence=out/'evidence'
    work.mkdir()
    evidence.mkdir()
    hashes,lines=scan(root)
    for f in hashes:
        (work/f).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(root/f, work/f)
    (work/'.lake').mkdir()
    (work/'.lake/packages').symlink_to((root/'.lake/packages').resolve())
    require(not (work/'.lake/build').exists(),'Not a cold build')
    print('Cold build',work,flush=True)
    with (evidence/'build.log').open('w') as log:
        subprocess.run(['lake','--wfail','build'],cwd=work,stdout=log,stderr=subprocess.STDOUT,check=True)
    with (evidence/'fresh.log').open('w') as log:
        proc=subprocess.Popen(['lake','env','leanchecker','--fresh','SharpSteinitz'],cwd=work,stdout=log,stderr=subprocess.STDOUT)
    replay(work,evidence,hashes,lines,proc.wait,args.tracking_proof,args.orders_proof)

def replay(work,ev,hashes,lines,waitfresh,tracking=None,orders=None):
    require(scan(work)==(hashes,lines),'Source change')
    build=(ev/'build.log').read_text()
    require('Build completed successfully' in build and not re.search(r'warning:|error:|⚠|✖',build,re.I),'K1 failed')
    toolpath=Path(subprocess.check_output(['lean','--print-prefix'],cwd=work,text=True).strip())/'bin'
    actual={tool:sha256_file(toolpath/tool) for tool in TOOLS}
    require(actual==TOOLS,'Tool hashes do not match')
    env=os.environ.copy()
    env['PATH']=str(toolpath)+':'+env['PATH']
    def run(log,*args):
        print('Starting',log,flush=True)
        with (ev/log).open('wb') as out, (ev/(log+'.stderr')).open('wb') as err:
            subprocess.run(args,cwd=work,env=env,stdout=out,stderr=err,check=True)
        require((ev/(log+'.stderr')).stat().st_size==0,f'{log} stderr')
        print('Completed',log,flush=True)
        if log.endswith('.ndjson'): return None
        return (ev/log).read_text()

    (ev/'Inventory.lean').write_text(INVENTORY+'\n')
    inv=run('inventory.log','lake','env','lean',str(ev/'Inventory.lean'))
    modules,thms,others=[],[],[]
    for line in inv.splitlines():
        kind,name=line.split(' ',1)
        {'THM':thms,'OTHER':others,'MODULE':modules}[kind].append(name)
    expect={p[:-5].replace('/','.') for p in hashes if p.endswith('.lean')}
    require(set(modules)==expect,'Not all source files imported')
    # Imported modules can share generated equation lemmas. Lean resolves a
    # single declaration per qualified name in the imported environment.
    thms=sorted(set(thms))
    others=sorted(set(others))
    roots=sorted(thms+others)
    require(len(roots)==len(set(roots)),'Duplicate targets')
    mandatory=['cube_lower_witness','cube_prior_tracking','cube_prior_bounds','cube_prior_arbitrary_total',
      'tracking_below_band','tracking_from_marks','tracking_iff_large_mark_bound','sum_joint_costs',
      'joint_game_marks','sharpOrders_of_tracking','exists_rootSteinitzNode','SteinitzNode.toSubdivTree_valid',
      'NodeCore.root_error','NodeCore.node_identity','NodeCore.output_preserved','prop_prior_uniform','prop_prior','prop_local','lem_game','thm_lower_bound','large_band_realize','band_fill_and_perturb']
    require(all('SharpSteinitz.'+m in thms for m in mandatory),'Missing theorem')
    proofs={'lower':'SharpSteinitz.cube_lower_witness','tracking':tracking,'sharpOrders':orders}
    audit='import SharpSteinitz\n'
    for key,theorem in proofs.items():
        if theorem is None: continue
        require(theorem in thms, 'Missing theorem '+theorem)
        audit+=f'example : SharpSteinitz.SpecGate.{key} := {theorem}\n'
    audit+=''.join('#print axioms '+name+'\n' for name in sorted(thms))
    (ev/'Axioms.lean').write_text(audit)
    ax=run('axioms.log','lake','env','lean',str(ev/'Axioms.lean'))
    printed=parse_print_axioms_output(ax,tuple(sorted(thms)))
    require(len(printed)==len(thms),'Axiom inventory mismatch')
    run('proof.ndjson','lake','env','leanexport','SharpSteinitz','--',*roots)
    path=ev/'proof.ndjson'
    digest=sha256_file(path)
    cfg={'export_file_path':str(path),'permitted_axioms':sorted(ALLOWED_AXIOMS),
         'unpermitted_axiom_hard_error':True,'nat_extension':True,'string_extension':True,
         'pp_to_stdout':True,'print_success_message':True,'num_threads':4}
    (ev/'nanoda.json').write_text(json.dumps(cfg,indent=2))
    def kernel(log,*args):
        result=run(log,*args)
        require(sha256_file(path)==digest,'Export changed during replay')
        return result
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        k2=pool.submit(kernel,'leanchecker.log','leanchecker','--from-export',str(path))
        k3=pool.submit(kernel,'paranoid.log','leanchecker-paranoid','--from-export',str(path))
        k4=pool.submit(kernel,'nanoda.log','nanoda_bin',str(ev/'nanoda.json'))
        summary=audit_ndjson_export(path,tuple(thms),roots)
        (ev/'export.json').write_text(json.dumps(summary,indent=2))
        print('NDJSON verified',summary,flush=True)
        a,b,c,count=verify_checker_outputs(k2.result(),k3.result(),k4.result(),summary['expected_expanded_decls'])
    print('Waiting for fresh replay',flush=True)
    require(waitfresh()==0,'--fresh failed')
    require(not (ev/'fresh.log').read_text().strip(),'Unexpected fresh output')
    require(scan(work)==(hashes,lines) and digest==summary['sha256']==sha256_file(path),'Inputs changed')
    complete=all(proofs.values())
    report={'project':'SharpSteinitz','closed_proofs':proofs,
        'status':'PASS' if complete else 'INCOMPLETE','end_to_end':complete,
        'kernel_checks_on_exported_development':{'K1_cold_lake_wfail':build.splitlines()[-1],
        'K2_leanchecker':a,'K3_leanchecker_paranoid':b,'fresh':'exit 0','K4_nanoda':c},
        'missing_closed_proofs':[k for k,v in proofs.items() if v is None],
        'lean_modules':len(modules),'source_lines':lines,'source_hashes':hashes,
        'tool_hashes':actual,'harness_hash':sha256_file(Path(__file__)),
        'public_theorem_declarations':len(thms),'export_roots':len(roots),
        'axioms_checked':len(printed),'axiom_union':sorted(set().union(*map(set,printed.values()))),
        'nanoda_checked_decls':count,'export':summary,'forbidden_constructs':0,
        'log_hashes':{p.name:sha256_file(p) for p in sorted(ev.glob('*.log'))}}
    (ev/'4k_replay_report.json').write_text(json.dumps(report,indent=2)+'\n')
    print('Kernel replay complete. End-to-end status:',report['status'],flush=True)
    if not complete: raise SystemExit(2)

if __name__=='__main__':
    main()
