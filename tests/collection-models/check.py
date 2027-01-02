#!/usr/bin/env python3
"""Compare proofs about collection interfaces with the real collections.

Each random program changes an IList, ICollection, ISet or IDictionary and
makes a claim about the result. Every second one loops over objects that can
be there twice. The prover must not prove a claim that any real collection
breaks.

Usage: check.py <work directory> [seed] [programs]
"""
import json
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

work = Path(sys.argv[1]).resolve()
seed, count = (int(x) for x in (sys.argv[2:] + ["1", "150"][len(sys.argv) - 2:])[:2])
here = Path(__file__).resolve().parent
out = work / "collection-models"
out.mkdir(exist_ok=True)
rng = random.Random(seed)
TYPES = {"ICollection<int>": "bag", "IList<int>": "list", "ISet<int>": "set", "IDictionary<int, int>": "map"}


def value():
    return rng.choice(["x", "y", "1", "2", "x + 1"])


def step(kind, v):
    a = value()
    steps = {
        "bag": [f"{v}.Add({a});"] * 2 + [f"if ({v}.Remove({a})) r++;", f"if ({v}.Contains({a})) r++;", f"{v}.Clear();"],
        "list": [f"{v}.Add({a});", f"{v}.Insert(0, {a});", f"if ({v}.Remove({a})) r++;", f"if ({v}.Count > 0) {v}.RemoveAt(0);",
                 f"if ({v}.Count > 0) {v}[0] = {a};", f"if ({v}.Contains({a})) r++;", f"{v}.Clear();"],
        "set": [f"{v}.Add({a});", f"if ({v}.Add({a})) r++;", f"{v}.Remove({a});", f"if ({v}.Remove({a})) r++;",
                f"if ({v}.Contains({a})) r++;", f"{v}.Clear();"],
        "map": [f"if (!{v}.ContainsKey({a})) {v}.Add({a}, {value()});"] + [f"{v}[{a}] = {value()};"] * 2
               + [f"{v}.Remove({a});", f"if ({v}.ContainsKey({a})) r++;", f"{v}.Clear();"],
    }[kind]
    return rng.choice(steps if rng.random() < 0.3 else steps[:-1])


def claim(kind, v):
    a, b = value(), value()
    claims = [f"{v}.Count == n + {rng.randint(-1, 2)}", f"{v}.Count <= n + {rng.randint(0, 2)}",
              f"{v}.Count >= n - {rng.randint(0, 1)}", f"r == {rng.randint(0, 1)}", f"r <= {rng.randint(0, 1)}", f"{v}.Count != 0"]
    if kind == "map":
        claims += [f"{v}.ContainsKey({a})", f"!{v}.ContainsKey({a})", f"({v}.ContainsKey({a}) ? {v}[{a}] : 0) == {b}",
                   f"{v}.ContainsKey({a}) || !{v}.ContainsKey({b})"]
    else:
        claims += [f"{v}.Contains({a})", f"!{v}.Contains({a})", f"{v}.Contains({a}) || r > 0", f"{v}.Contains({a}) == ({v}.Count > 0)"]
    if kind == "list":
        claims += [f"({v}.Count > 0 ? {v}[0] : 0) == {a}", f"{v}.IndexOf({a}) <= 0", f"({v}.Count > 0 ? {v}[{v}.Count - 1] : {a}) == {a}"]
    return rng.choice(claims)


def loop(kind, v):
    """One step over the cars in a collection, or on the cars p and q."""
    item, over = (f"{v}[k]", f"foreach (int k in {v}.Keys)") if kind == "map" else ("c", f"foreach (var c in {v})")
    test = rng.choice(["== 0", "== 1", "!= x", "> 0"])
    steps = [f"{over} {item}.N = {rng.choice(['x', '1', '2'])};", f"{over} if ({item}.N {test}) {item}.N = {rng.choice(['x', '0', '1'])};",
             f"{over} if ({item}.N {test}) r = 1;", f"{over} {item}.N = {item}.N == 0 ? 1 : 0;",
             f"{over} {{ if ({item}.N {test}) break; {item}.N = 1; }}",
             f"{rng.choice('pq')}.N = {rng.choice(['x', '0', '2'])};"]
    if kind != "map":
        steps += [f"{v}.Add({rng.choice('pq')});", f"{v}.Remove({rng.choice('pq')});"]
    return rng.choice(steps)


def about_all(kind, v, tests):
    name, test = rng.choice(["ForAll", "ForAll", "ForAll", "Exists"]), rng.choice(tests)
    return f"Contract.{name}({v}.Keys, k => {v}[k].N {test})" if kind == "map" else f"Contract.{name}({v}, c => c.N {test})"


CARS = {"ICollection<Car>": "bag", "IList<Car>": "list", "ISet<Car>": "set", "IDictionary<int, Car>": "map"}


def object_program(i):
    first = rng.choice(list(CARS))
    types = [first]
    if CARS[first] != "map" and rng.random() < 0.25:
        types.append(rng.choice([t for t in CARS if CARS[t] != "map"]))
    pairs = list(zip(types, "ab"))
    tests = ["== 0", "== 1", ">= 0", "!= 2", "== x"]
    limits = [about_all(CARS[first], "a", tests), about_all(CARS[first], "a", tests), "!ReferenceEquals(p, q)", "p.N == 0", "x == 1"]
    if CARS[first] != "map":
        limits += ["a.Contains(p)", "!a.Contains(p)"]
    needs = [f"!{v}.IsReadOnly && {v}.Count < 100" for _, v in pairs] + rng.sample(limits, rng.randint(1, 2)) + ["x >= 0 && x <= 1"]
    steps = []
    for _ in range(rng.randint(1, 2)):
        t, v = rng.choice(pairs)
        steps.append(loop(CARS[t], v))
    t, v = rng.choice(pairs)
    result = rng.choice([about_all(CARS[t], v, tests + ["== 2"])] * 3 + [f"p.N {rng.choice(tests)}", "p.N == q.N", f"r == {rng.randint(0, 1)}"])
    inputs = ", ".join(f"{t} {v}" for t, v in pairs) + ", Car p, Car q, int x"
    values = ", ".join(v for _, v in pairs) + ", p, q, x"
    code = "int r = 0; " + " ".join(steps)
    sources[f"M{i}"] = f"({inputs}) requires {' && '.join(needs)}: {code} claims {result}"
    # A loop takes its facts from the contract, so the claim is an Ensures
    # unless it is about a local.
    if result.startswith("r "):
        end, after = f"Contract.Assert({result});", ""
    else:
        end, after = "", f"Contract.Ensures({result}); "
    requires = " ".join(f"Contract.Requires({n});" for n in needs)
    specs.append(f"    [Prove] static void M{i}({inputs})\n    {{ {requires} {after}{code} {end} }}")
    bodies.append(f"    static bool R{i}({inputs})\n    {{ if (!({' && '.join(needs)})) throw new Unmet(); {code} return {result}; }}")
    kind = "Two" if len(types) == 2 else "One"
    runs.append(f"        Results.Each({i}, Garages.{kind}<{', '.join(types)}>(R{i}));")


specs, bodies, runs, sources = [], [], [], {}
for i in range(count):
    if i % 2:
        object_program(i)
        continue
    first = rng.choice(list(TYPES))
    types = [first]
    if rng.random() < 0.3:
        # A dictionary can't share its items with the other kinds here.
        types.append(first if first.startswith("IDictionary") else rng.choice([t for t in TYPES if not t.startswith("IDictionary")]))
    names = ["a", "b"][:len(types)]
    has = "a.ContainsKey(x)" if TYPES[first] == "map" else "a.Contains(x)"
    limits = ["a.Count > 0", "a.Count < 3", has, "!" + has, "x != y", "x == y", "x < y"]
    needs = " && ".join([f"!{v}.IsReadOnly && {v}.Count < 100" for v in names] + rng.sample(limits, rng.randint(0, 2)))
    steps = []
    for _ in range(rng.randint(1, 3)):
        t, v = rng.choice(list(zip(types, names)))
        steps.append(step(TYPES[t], v))
    t, v = rng.choice(list(zip(types, names)))
    result = claim(TYPES[t], v)
    inputs = ", ".join(f"{t} {v}" for t, v in zip(types, names)) + ", int x, int y"
    code = f"int r = 0, n = {v}.Count; {' '.join(steps)}"
    sources[f"M{i}"] = f"({inputs}) requires {needs}: {code} claims {result}"
    specs.append(f"    [Prove] static bool M{i}({inputs})\n    {{ Contract.Requires({needs} && x < 1000); {code} return {result}; }}")
    bodies.append(f"    static bool R{i}({inputs})\n    {{ if (!({needs})) throw new Unmet(); {code} return {result}; }}")
    runs.append(f"        Results.{'Two' if len(types) == 2 else 'One'}<{', '.join(types)}>({i}, R{i});")
cases = out / "Cases.cs"
cases.write_text("#nullable enable\nusing System.Collections.Generic;\nusing System.Diagnostics.Contracts;\n\nstatic class Programs\n{\n" + "\n".join(specs)
                 + "\n}\n\npublic static class Cases\n{\n" + "\n".join(bodies) + "\n    public static void Run()\n    {\n" + "\n".join(runs) + "\n    }\n}\n")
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
    holds = real.get(name, "unmet")
    status = check["status"]
    totals[status, holds] += 1
    if status in ("proved", "conditional") and holds == "False":
        wrong.append(f"proved, but a real collection breaks it: {name}{sources[name]}")
    if status in ("proved", "conditional", "refuted"):
        continue
    # Two random limits can exclude every input.
    if check["message"].startswith("contradictory preconditions") and name not in real:
        continue
    undecided.append(f"{check['message']}: {name}{sources[name]}")
for line in wrong[:20] + undecided[:20]:
    print(line)
# The solver can give up on a few on a slow machine.
if wrong or len(undecided) > count // 50:
    sys.exit(f"{len(wrong)} of {count} proofs disagree with .NET and {len(undecided)} are undecided (seed {seed}): {dict(totals)}")
print(f"ok   {count} collection programs agree with .NET: {dict(totals)}")
