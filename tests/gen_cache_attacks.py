#!/usr/bin/env python3
"""Turn the true `witness` theorems into false ones.
把为真的 witness 定理改成假定理。

tests/src/*.lean are accepted by Lean. tests/accept/*.ndjson is their export.
Lean rejects the same proof once a `let` is bound to `T.b` instead of `T.a`,
or once the binders have type `T` instead of a proof. This script makes that
edit in the export, leaving the priming theorem `prime` untouched, and writes
tests/reject/<same name>. A cache that replays `prime`'s result under the new
binders accepts the false theorem; a run with NOCACHE=1 must reject it.

usage: tests/gen_cache_attacks.py [--check]
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
CHILDREN = {
    "app": ("fn", "arg"),
    "lam": ("type", "body"),
    "forallE": ("type", "body"),
    "letE": ("type", "value", "body"),
    "proj": ("struct",),
    "mdata": ("expr",),
}

# lhs/rhs: the let value T.a becomes T.b, and that side of the resulting equation too.
# proof: every `Eq' T.a T.a` in the witness becomes the type `T`.
FAMILIES = {
    "let-nested": "lhs",
    "let-rhs": "rhs",
    "let-deep": "lhs",
    "proof-vs-data": "proof",
}


def load(path):
    lines = [json.loads(l) for l in open(path)]
    names = {0: ""}
    exprs = {}
    for o in lines:
        if "in" in o and "str" in o:
            pre, s = o["str"]["pre"], o["str"]["str"]
            names[o["in"]] = (names[pre] + "." if names.get(pre) else "") + s
        elif "ie" in o:
            exprs[o["ie"]] = {k: v for k, v in o.items() if k != "ie"}
    return lines, names, exprs


def const_id(exprs, names, want):
    for i, e in exprs.items():
        if "const" in e and names.get(e["const"]["name"]) == want:
            return i
    raise SystemExit("no constant " + want)


def head_name(exprs, names, i):
    while "app" in exprs[i]:
        i = exprs[i]["app"]["fn"]
    e = exprs[i]
    return names.get(e["const"]["name"]) if "const" in e else None


def app_depth(exprs, i):
    n = 0
    while "app" in exprs.get(i, {}):
        n += 1
        i = exprs[i]["app"]["fn"]
    return n


class Builder:
    def __init__(self, exprs):
        self.exprs = exprs
        self.extra = []
        self.next_id = (max(exprs) + 1) if exprs else 0
        self.memo = {}

    def add(self, node):
        i = self.next_id
        self.next_id += 1
        self.extra.append((i, node))
        self.exprs[i] = node
        return i

    def clone(self, root, rewrite):
        """Copy the DAG. rewrite(i, node) returns an existing id to use
        instead, or None to copy. Unchanged nodes are reused."""
        self.memo = {}

        def rec(i):
            if i in self.memo:
                return self.memo[i]
            e = self.exprs[i]
            alt = rewrite(i, e)
            if alt is not None:
                self.memo[i] = alt
                return alt
            kind = next((k for k in CHILDREN if k in e), None)
            if kind is None:
                self.memo[i] = i
                return i
            inner = dict(e[kind])
            for f in CHILDREN[kind]:
                inner[f] = rec(e[kind][f])
            if all(inner[f] == e[kind][f] for f in CHILDREN[kind]):
                self.memo[i] = i
                return i
            node = dict(e)
            node[kind] = inner
            nid = self.add(node)
            self.memo[i] = nid
            return nid
        return rec(root)


def falsify(path, mode):
    lines, names, exprs = load(path)
    a = const_id(exprs, names, "T.a")
    b = const_id(exprs, names, "T.b")
    data = const_id(exprs, names, "T")
    witness = None
    for o in lines:
        if "thm" in o and names.get(o["thm"]["name"]) == "witness":
            witness = o["thm"]
    if witness is None:
        raise SystemExit("no witness theorem in " + path)
    bld = Builder(exprs)
    if mode == "proof":
        proof_ty = exprs[witness["type"]]["forallE"]["type"]

        def walk(i, acc, seen):
            if i in seen:
                return
            seen.add(i)
            e = exprs[i]
            if "const" in e:
                acc.append(i)
            for kind, fields in CHILDREN.items():
                if kind in e:
                    for f in fields:
                        walk(e[kind][f], acc, seen)

        inside = []
        walk(proof_ty, inside, set())
        # `Eq' T.a T.a` is a proposition, so the equality of those proofs is
        # instantiated at level 0. Retargeting the binders to `T` (a Type)
        # has to instantiate Eq' and Eq'.refl at T's level, or the term is
        # ill-formed before definitional equality ever runs.
        data_us = next(exprs[i]["const"]["us"] for i in inside if names.get(exprs[i]["const"]["name"]) == "Eq'")
        subs = {proof_ty: data}

        def same_name(i, want):
            e = exprs[i]
            return "const" in e and names.get(e["const"]["name"]) == want

        def at_level(want, us):
            for i, e in exprs.items():
                if "const" in e and names.get(e["const"]["name"]) == want and e["const"]["us"] == us:
                    return i
            node = {"const": {"name": next(e["const"]["name"] for e in exprs.values() if "const" in e and names.get(e["const"]["name"]) == want), "us": list(us)}}
            return bld.add(node)

        outside = []
        walk(witness["type"], outside, set())
        walk(witness["value"], outside, set())
        for i in outside:
            if i in subs or i == proof_ty:
                continue
            if same_name(i, "Eq'") and exprs[i]["const"]["us"] != data_us:
                subs[i] = at_level("Eq'", data_us)
            elif same_name(i, "Eq'.refl") and exprs[i]["const"]["us"] != data_us:
                subs[i] = at_level("Eq'.refl", data_us)

        def rewrite(i, e, _subs=subs):
            return _subs.get(i)

        new_type = bld.clone(witness["type"], rewrite)
        new_value = bld.clone(witness["value"], rewrite)
    else:
        depth = 2 if mode == "lhs" else 3

        def rewrite(i, e, _depth=depth):
            if "letE" in e and e["letE"]["value"] == a:
                return "let"
            if ("app" in e and head_name(bld.exprs, names, i) == "Eq'"
                    and app_depth(bld.exprs, i) == _depth and e["app"]["arg"] == a):
                return "eq"
            return None

        # The string markers are handled by a dedicated cloner so the replaced
        # child is T.b rather than a copy of T.a.
        def clone_marked(root):
            bld.memo = {}

            def rec(i):
                if i in bld.memo:
                    return bld.memo[i]
                e = bld.exprs[i]
                mark = rewrite(i, e)
                if mark == "let":
                    inner = dict(e["letE"])
                    inner["type"] = rec(e["letE"]["type"])
                    inner["value"] = b
                    inner["body"] = rec(e["letE"]["body"])
                    node = dict(e); node["letE"] = inner
                    nid = bld.add(node)
                    bld.memo[i] = nid
                    return nid
                if mark == "eq":
                    inner = dict(e["app"])
                    inner["fn"] = rec(e["app"]["fn"])
                    inner["arg"] = b
                    node = dict(e); node["app"] = inner
                    nid = bld.add(node)
                    bld.memo[i] = nid
                    return nid
                kind = next((k for k in CHILDREN if k in e), None)
                if kind is None:
                    bld.memo[i] = i
                    return i
                inner = dict(e[kind])
                for f in CHILDREN[kind]:
                    inner[f] = rec(e[kind][f])
                if all(inner[f] == e[kind][f] for f in CHILDREN[kind]):
                    bld.memo[i] = i
                    return i
                node = dict(e); node[kind] = inner
                nid = bld.add(node)
                bld.memo[i] = nid
                return nid
            return rec(root)

        new_type = clone_marked(witness["type"])
        new_value = clone_marked(witness["value"])
    if new_type == witness["type"] or new_value == witness["value"]:
        raise SystemExit("mutation did not change the witness in " + path)
    witness["type"] = new_type
    witness["value"] = new_value
    out = list(lines)
    for i, node in bld.extra:
        o = {"ie": i}
        o.update(node)
        out.append(o)
    return out


def main():
    check = "--check" in sys.argv
    bad = 0
    for stem, mode in FAMILIES.items():
        src = os.path.join(HERE, "accept", stem + ".ndjson")
        dst = os.path.join(HERE, "reject", stem + ".ndjson")
        lines = falsify(src, mode)
        if check:
            got = [json.loads(l) for l in open(dst)]
            if got != lines:
                print("STALE", dst)
                bad += 1
            else:
                print("ok   ", stem)
        else:
            text = "".join(json.dumps(o, separators=(", ", ": ")) + "\n" for o in lines)
            open(dst, "w").write(text)
            print("wrote", os.path.basename(dst), len(lines), "lines")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
