#!/usr/bin/env python3
"""Compare proofs about immutable collections with the real collections.

Each random program makes new versions of an immutable list, array, dictionary
or set, and makes a claim about a new version or the old one. Some keep the
versions in the fields of two objects that can be the same object, and some
loop over objects that can be there twice. The prover must not prove a claim
that a real run breaks, or that a real run leaves by an exception.

Usage: check.py <work directory> [seed] [programs]
"""
import json
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

work = Path(sys.argv[1]).resolve()
seed, count = (int(x) for x in (sys.argv[2:] + ["1", "200"][len(sys.argv) - 2:])[:2])
here = Path(__file__).resolve().parent
out = work / "immutable-models"
out.mkdir(exist_ok=True)
rng = random.Random(seed)
TYPES = {"ImmutableList<int>": "list", "ImmutableArray<int>": "array", "ImmutableDictionary<int, int>": "map", "ImmutableHashSet<int>": "set"}


def value():
    return rng.choice(["x", "y", "1", "2", "x + 1"])


def size(kind, v):
    return f"{v}.Length" if kind == "array" else f"{v}.Count"


def step(kind, v, others):
    """Make a new version in v, or read one. Some steps can throw."""
    a, b, n, w = value(), value(), size(kind, v), rng.choice(others)
    if kind in ("list", "array"):
        steps = [f"{v} = {v}.Add({a});"] * 2 + [
            f"{v} = {v}.Insert(0, {a});", f"{v} = {v}.Insert({n}, {a});", f"{v} = {v}.Remove({a});", f"if ({n} > 0) {v} = {v}.RemoveAt(0);",
            f"if ({n} > 1) {v} = {v}.SetItem(1, {a});", f"if ({v}.Contains({a})) r++;", f"{v} = {v}.AddRange({w});",
            f"if ({n} > 2) {v} = {v}.RemoveRange(1, 2);", f"r = {v}.IndexOf({a});", f"{v} = {v}.Clear();"]
        risky = [f"{v} = {v}.RemoveAt(0);", f"{v} = {v}.SetItem(1, {a});", f"r = {v}[0];", f"{v} = {v}.Insert(1, {a});"]
    elif kind == "set":
        steps = [f"{v} = {v}.Add({a});"] * 2 + [
            f"{v} = {v}.Remove({a});", f"{v} = {v}.Union({w});", f"{v} = {v}.Intersect({w});", f"{v} = {v}.Except({w});",
            f"{v} = {v}.SymmetricExcept({w});", f"if ({v}.Contains({a})) r++;", f"if ({v}.SetEquals({w})) r++;", f"if ({v}.Overlaps({w})) r++;",
            f"if ({v}.IsSubsetOf({w})) r++;", f"{v} = {v}.Clear();"]
        risky = steps[:1]
    else:
        steps = [f"{v} = {v}.SetItem({a}, {b});"] * 2 + [
            f"if (!{v}.ContainsKey({a})) {v} = {v}.Add({a}, {b});", f"{v} = {v}.Remove({a});", f"if ({v}.ContainsKey({a})) r++;",
            f"if ({v}.TryGetValue({a}, out int t{{}})) r = t{{}};", f"r = {v}.GetValueOrDefault({a}, {b});", f"{v} = {v}.Clear();"]
        risky = [f"{v} = {v}.Add({a}, {b});", f"r = {v}[{a}];"]
    return rng.choice(risky if rng.random() < 0.1 else steps if rng.random() < 0.3 else steps[:-1])


def claim(kind, v):
    a, b, n = value(), value(), size(kind, v)
    claims = [f"{n} == n + {rng.randint(-1, 2)}", f"{n} <= n + {rng.randint(0, 2)}", f"{n} >= n - {rng.randint(0, 1)}",
              f"r == {rng.randint(0, 1)}", f"r <= {rng.randint(0, 2)}", f"!{v}.IsEmpty"]
    if kind == "map":
        return rng.choice(claims + [f"{v}.ContainsKey({a})", f"!{v}.ContainsKey({a})", f"{v}.GetValueOrDefault({a}, 0) == {b}",
                                    f"{v}.ContainsKey({a}) || !{v}.ContainsKey({b})"])
    claims += [f"{v}.Contains({a})", f"!{v}.Contains({a})", f"{v}.Contains({a}) || r > 0", f"{v}.Contains({a}) == !{v}.IsEmpty"]
    if kind != "set":
        claims += [f"({n} > 0 ? {v}[0] : 0) == {a}", f"{v}.IndexOf({a}) <= 0", f"({n} > 0 ? {v}[{n} - 1] : {a}) == {a}",
                   f"({n} > 1 ? {v}[1] : {a}) == {b}"]
    return rng.choice(claims)


specs, bodies, runs, sources = [], [], [], {}


def program(i, inputs, needs, code, result, run, marks=""):
    sources[f"M{i}"] = f"({inputs}) requires {needs}: {code} claims {result}"
    marked = inputs.replace("ImmutableDictionary", "[DefaultComparer] ImmutableDictionary").replace("ImmutableHashSet", "[DefaultComparer] ImmutableHashSet")
    specs.append(f"    [Prove] static bool M{i}({marked})\n    {{ Contract.Requires({needs} && x < 1000); {code} return {result}; }}")
    bodies.append(f"    static bool R{i}({inputs})\n    {{ if (!({needs})) throw new Unmet(); {code} return {result}; }}")
    runs.append(run)


def numbered(steps):
    return " ".join(s.replace("{}", str(k)) for k, s in enumerate(steps))


def number_program(i):
    type_ = rng.choice(list(TYPES))
    kind = TYPES[type_]
    # Two versions, a and b, and what a was at the start.
    has = "a.ContainsKey(x)" if kind == "map" else "a.Contains(x)"
    n = size(kind, "a")
    limits = [f"{n} > 0", f"{n} < 3", has, "!" + has, "x != y", "x == y", "x < y"]
    needs = [f"{size(kind, v)} < 100" for v in "ab"] + rng.sample(limits, rng.randint(0, 2))
    if kind == "array":
        needs = ["!b.IsDefault"] + needs
        if rng.random() < 0.9:
            needs = ["!a.IsDefault"] + needs
    steps = [step(kind, rng.choice("aab"), ["a", "b", "old"]) for _ in range(rng.randint(1, 3))]
    if rng.random() < 0.3:
        steps.insert(rng.randint(0, len(steps)), rng.choice(["if (x < y) a = b;", "b = a;", "if (r == 0) b = old;"]))
    program(i, f"{type_} a, {type_} b, int x, int y", " && ".join(needs), f"int r = 0, n = {n}; var old = a; {numbered(steps)}",
            claim(kind, rng.choice(["a", "a", "b", "old"])), f"        Results.Two<{type_}>({i}, R{i});")


def holder_program(i):
    """The same with versions in fields of p and q, which can be one object."""
    field, kind = rng.choice([("List", "list"), ("Array", "array")])
    places = [f"p.{field}", f"q.{field}"]
    needs = (["p.List != null", "q.List != null"] if kind == "list" else ["!p.Array.IsDefault", "!q.Array.IsDefault"]) \
        + [f"{size(kind, v)} < 100" for v in places]
    needs += rng.sample(["!ReferenceEquals(p, q)", "ReferenceEquals(p, q)", "x == y", f"{places[0]}.Contains(x)", f"{size(kind, places[1])} == 1"], rng.randint(0, 2))
    steps = []
    for _ in range(rng.randint(1, 3)):
        v, w = rng.choice(places), rng.choice(places + ["a"])
        steps.append(rng.choice([step(kind, rng.choice(places + ["a"]), places + ["a"]), f"{v} = {w};", f"a = {v};", "p.N = x;",
                                 "if (x < y) p = q;", f"p = new Holder {{ {field} = {w} }};"]))
    program(i, "Holder p, Holder q, int x, int y", " && ".join(needs), f"int r = 0, n = {size(kind, places[0])}; var a = {places[0]}; {numbered(steps)}",
            claim(kind, rng.choice(places + ["a"])), f"        Results.Holders({i}, R{i});")


def object_program(i):
    type_ = rng.choice(["ImmutableList<Car>", "ImmutableArray<Car>"])
    kind = "list" if "List" in type_ else "array"
    tests = ["== 0", "== 1", ">= 0", "!= 2", "== x"]
    test = rng.choice(["== 0", "== 1", "!= x", "> 0"])

    def about_all(v, tests):
        return f"Contract.{rng.choice(['ForAll', 'ForAll', 'ForAll', 'Exists'])}({v}, c => c.N {rng.choice(tests)})"

    limits = [about_all("a", tests), about_all("a", tests), "!ReferenceEquals(p, q)", "p.N == 0", "x == 1", "a.Contains(p)", "!a.Contains(p)"]
    needs = (["!a.IsDefault"] if kind == "array" else []) + [f"{size(kind, 'a')} < 100"] + rng.sample(limits, rng.randint(1, 2)) + ["x >= 0 && x <= 1"]
    steps = [rng.choice([f"foreach (var c in a) c.N = {rng.choice(['x', '1', '2'])};", f"foreach (var c in a) if (c.N {test}) c.N = {rng.choice(['x', '0', '1'])};",
                         f"foreach (var c in a) if (c.N {test}) r = 1;", "foreach (var c in a) c.N = c.N == 0 ? 1 : 0;",
                         f"foreach (var c in a) {{ if (c.N {test}) break; c.N = 1; }}", f"{rng.choice('pq')}.N = {rng.choice(['x', '0', '2'])};",
                         f"a = a.Add({rng.choice('pq')});", f"a = a.Remove({rng.choice('pq')});", f"a = a.Insert(0, {rng.choice('pq')});"])
             for _ in range(rng.randint(1, 2))]
    local = any(s.startswith("a = ") for s in steps)
    result = rng.choice([about_all("a", tests + ["== 2"])] * 3 + [f"p.N {rng.choice(tests)}", "p.N == q.N", f"r == {rng.randint(0, 1)}"])
    inputs, code = f"{type_} a, Car p, Car q, int x", "int r = 0; " + " ".join(steps)
    sources[f"M{i}"] = f"({inputs}) requires {' && '.join(needs)}: {code} claims {result}"
    # A loop takes its facts from the contract, so the claim is an Ensures
    # unless it is about a local or a changed parameter.
    inside = result.startswith("r ") or local and "(a," in result
    requires = " ".join(f"Contract.Requires({n});" for n in needs)
    after, end = ("", f"Contract.Assert({result});") if inside else (f"Contract.Ensures({result}); ", "")
    specs.append(f"    [Prove] static void M{i}({inputs})\n    {{ {requires} {after}{code} {end} }}")
    bodies.append(f"    static bool R{i}({inputs})\n    {{ if (!({' && '.join(needs)})) throw new Unmet(); {code} return {result}; }}")
    runs.append(f"        Results.Cars<{type_}>({i}, R{i});")


for i in range(count):
    (number_program, object_program, number_program, holder_program)[i % 4](i)
cases = out / "Cases.cs"
cases.write_text("#nullable enable\nusing System.Collections.Generic;\nusing System.Collections.Immutable;\nusing System.Diagnostics.Contracts;\n\nstatic class Programs\n{\n"
                 + "\n".join(specs) + "\n}\n\npublic static class Cases\n{\n" + "\n".join(bodies) + "\n    public static void Run()\n    {\n" + "\n".join(runs)
                 + "\n    }\n}\n")
subprocess.run(["dotnet", "build", here / "Specs.csproj", "-c", "Release", "-o", out / "bin", f"-p:Cases={cases}", "-p:Specs=true",
                "-v:q", "-nologo"], check=True)
real = dict(line.split() for line in subprocess.check_output(["dotnet", out / "bin/Specs.dll"], text=True).splitlines())
run = subprocess.run(["dotnet", work / "tool/DotNetProve.dll", out / "bin/Specs.dll", "--widths", "64", "--report", "json"],
                     capture_output=True, text=True)
if not run.stdout.startswith("{"):
    sys.exit(f"no report (exit {run.returncode})\n{run.stdout}{run.stderr}")
checks = {c["method"]: c for c in json.loads(run.stdout)["checks"] if c["method"] in sources}
if len(checks) != count:
    sys.exit(f"expected {count} checks, got {len(checks)} (seed {seed})")
totals = Counter()
wrong, undecided = [], []
for name, check in checks.items():
    holds, status = real.get(name, "unmet"), check["status"]
    totals[status, holds] += 1
    if status in ("proved", "conditional"):
        if holds == "False":
            wrong.append(f"proved, but a real collection breaks it: {name}{sources[name]}")
        continue
    # Two random limits can exclude every input.
    if status == "refuted" or check["message"].startswith("contradictory preconditions") and name not in real:
        continue
    undecided.append(f"{check['message']}: {name}{sources[name]}")
for line in wrong[:20] + undecided[:20]:
    print(line)
# The solver can give up on a few on a slow machine.
if wrong or len(undecided) > count // 50:
    sys.exit(f"{len(wrong)} of {count} proofs disagree with .NET and {len(undecided)} are undecided (seed {seed}): {dict(totals)}")
print(f"ok   {count} immutable collection programs agree with .NET: {dict(totals)}")
