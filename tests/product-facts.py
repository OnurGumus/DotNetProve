"""Evaluate the emitted product and remainder facts without a solver.

Z3 takes these facts as true, so a wrong one could turn a bug into a proof.
This reads them from the real queries and computes both sides in Python.
Each fact must hold for every input once all widths shrink by one factor,
and for edge cases and random inputs at the real widths.
"""
import itertools
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile


def parse(text):
    stack = [[]]
    for token in re.findall(r"[()]|[^\s()]+", text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    assert len(stack) == 1
    return stack[0]


def signed(x, w):
    return x - (1 << w) if x >> (w - 1) else x


# SMT-LIB defines division by zero. Signed division truncates.
def udiv(a, b, w): return (1 << w) - 1 if b == 0 else a // b
def urem(a, b, w): return a if b == 0 else a % b


def sdiv(a, b, w):
    x, y = signed(a, w), signed(b, w)
    if y == 0:
        return 1 if x < 0 else (1 << w) - 1
    q = abs(x) // abs(y)
    return (q if (x < 0) == (y < 0) else -q) % (1 << w)


def srem(a, b, w):
    x, y = signed(a, w), signed(b, w)
    if y == 0:
        return a
    r = abs(x) % abs(y)
    return (-r if x < 0 else r) % (1 << w)


class Facts:
    """The facts of one query, as a Python function of its inputs."""

    def __init__(self, text, scale):
        self.scale, self.types, lines = scale, {}, []
        self.inputs = []
        facts = []
        for command in parse(text):
            if command[0] == "push":
                break
            if command[0] == "declare-const":
                self.types[command[1]] = self.width(command[2])
                self.inputs.append(command[1])
            elif command[0] == "define-fun":
                assert command[2] == [], command
                code, width = self.term(command[4])
                assert width == self.width(command[3]), command
                self.types[command[1]] = width
                lines.append(f"    {command[1]} = {code}")
            elif command[0] == "assert":
                assert command[1][0] == "=>", f"unexpected fact {command}"
                guard, claim = (self.term(x)[0] for x in command[1][1:])
                facts.append((command[1], guard, claim))
        self.facts = [f[0] for f in facts]
        result = ", ".join(f"({g}, {c})" for _, g, c in facts)
        source = f"def run({', '.join(self.inputs)}):\n" + "\n".join(lines) + f"\n    return [{result}]\n"
        scope = dict(signed=signed, udiv=udiv, urem=urem, sdiv=sdiv, srem=srem)
        exec(source, scope)
        self.run = scope["run"]

    def width(self, sort):
        if sort == "Bool":
            return 0
        bits = int(sort[2])
        assert bits % self.scale == 0, sort
        return bits // self.scale

    def term(self, t):
        if isinstance(t, str):
            if t in ("true", "false"):
                return t.capitalize(), 0
            return t, self.types[t]
        if t[0] == "_":
            width = int(t[2]) // self.scale
            value = int(t[1][2:])
            if self.scale > 1 and value > 1:
                # Only -1 and the sign bit mean the same at every width.
                full = int(t[2])
                assert value in ((1 << full) - 1, 1 << (full - 1)), t
                value = (1 << width) - 1 if value == (1 << full) - 1 else 1 << (width - 1)
            return str(value), width
        if isinstance(t[0], list):
            _, name, bits = t[0]
            code, width = self.term(t[1])
            wider = width + int(bits) // self.scale
            if name == "zero_extend":
                return code, wider
            assert name == "sign_extend", t
            return f"(signed({code}, {width}) % {1 << wider})", wider
        op, args = t[0], [self.term(x) for x in t[1:]]
        code, w = [a[0] for a in args], args[0][1]
        if op == "ite":
            return f"({code[1]} if {code[0]} else {code[2]})", args[1][1]
        assert all(a[1] == w for a in args), t
        if op == "not":
            return f"(not {code[0]})", 0
        if op in ("and", "or"):
            return "(" + f" {op} ".join(code) + ")", 0
        if op == "=>":
            return f"(not {code[0]} or {code[1]})", 0
        if op == "=":
            return f"({code[0]} == {code[1]})", 0
        compare = re.fullmatch(r"bv([us])(lt|le|gt|ge)", op)
        if compare:
            if compare[1] == "s":
                code = [f"signed({c}, {w})" for c in code]
            return f"({code[0]} {dict(lt='<', le='<=', gt='>', ge='>=')[compare[2]]} {code[1]})", 0
        if op in ("bvadd", "bvsub", "bvmul"):
            sign = dict(bvadd="+", bvsub="-", bvmul="*")[op]
            return f"(({sign.join(code)}) % {1 << w})", w
        if op == "bvneg":
            return f"(-{code[0]} % {1 << w})", w
        if op in ("bvudiv", "bvurem", "bvsdiv", "bvsrem"):
            return f"{op[2:]}({code[0]}, {code[1]}, {w})", w
        raise AssertionError(f"unsupported {t}")

    def check(self, samples):
        """The first failing fact and its inputs, and which guards applied."""
        used = [False] * len(self.facts)
        for values in samples:
            for k, (guard, claim) in enumerate(self.run(*values)):
                if guard:
                    used[k] = True
                    if not claim:
                        return (self.facts[k], dict(zip(self.inputs, values))), used
        return None, used

    def everything(self):
        return itertools.product(*(range(1 << self.types[n]) for n in self.inputs))

    def samples(self, count=4000):
        edges = []
        for name in self.inputs:
            w = self.types[name]
            top = 1 << w
            edges.append(sorted({v % top for v in (0, 1, 2, 3, -1, -2, -3, top // 2, top // 2 - 1, top // 2 + 1, 7)}))
        # Equal inputs select the rules about one shared divisor.
        rng = random.Random(1)
        for _ in range(count):
            yield [rng.choice(e) for e in edges]
            values = [rng.getrandbits(rng.randint(1, self.types[n])) for n in self.inputs]
            yield values
            shared = rng.choice(values)
            yield [shared % (1 << self.types[n]) if rng.random() < 0.5 else v for n, v in zip(self.inputs, values)]


def rejects_wrong_rules():
    # The same rules for products that can wrap, or without their guards.
    head = "(declare-const a (_ BitVec 4))(declare-const b (_ BitVec 4))(declare-const m (_ BitVec 4))"
    nonzero = "(not (= b (_ bv0 4)))"
    wrong = [
        f"(assert (=> {nonzero} (= (bvudiv (bvmul a b) b) a)))",
        f"(assert (=> {nonzero} (= (bvsdiv (bvmul a b) b) a)))",
        "(assert (=> (not (= m (_ bv0 4))) (= (bvurem (bvmul (bvurem a m) b) m) (bvurem (bvmul a b) m))))",
        "(assert (=> true (= (bvudiv ((_ zero_extend 4) a) ((_ zero_extend 4) b)) (bvudiv ((_ zero_extend 4) a) ((_ zero_extend 4) b)))))"
        "(assert (=> true (= (bvudiv (bvmul ((_ zero_extend 4) a) ((_ zero_extend 4) b)) ((_ zero_extend 4) b)) ((_ zero_extend 4) a))))",
        # A signed remainder isn't the unsigned one.
        f"(assert (=> {nonzero} (= (bvsrem a b) (bvurem a b))))",
    ]
    for rule in wrong:
        facts = Facts(head + rule + "(push)", 1)
        if facts.check(facts.everything())[0] is None:
            sys.exit(f"The checker accepted a wrong rule: {rule}")


def query(tool, assembly, method):
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, TMPDIR=tmp, PROVE_KEEP="1")
        env.pop("DOTNETPROVE_CACHE_FILE", None)
        subprocess.run(["dotnet", tool, assembly, "--only", method, "--widths", "64", "--jobs", "1", "--timeout", "20"],
                       env=env, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        found = [s for s in (p.read_text() for p in Path(tmp).glob("*.smt2")) if "(check-sat-using smt)" in s]
        if len(found) != 1:
            sys.exit(f"{method}: expected one query with product facts, found {len(found)}")
        return found[0]


def main(tool, assembly):
    rejects_wrong_rules()
    total = applied = 0
    # Small widths leave at most 2^16 inputs. Each rule compares widths by
    # their ratio, so the shrunken facts meet the same no-wrap conditions.
    for method, scale, least in (("SignedProductRules", 8, 7), ("UnsignedProductRules", 8, 7),
                                 ("NarrowProductRules", 8, 3), ("TwoDivisors", 8, 3),
                                 ("UnsignedFactorsSignedDivision", 8, 2)):
        text = query(tool, assembly, method)
        small, full = Facts(text, scale), Facts(text, 1)
        bad, used = small.check(small.everything())
        if bad is None:
            bad, _ = full.check(full.samples())
        if bad:
            sys.exit(f"{method}: wrong fact {bad[0]} at {bad[1]}")
        # Some guards can't hold. For example, m never equals b % m.
        if sum(used) < least:
            sys.exit(f"{method}: only {sum(used)} of {len(used)} facts ever apply")
        total += len(used)
        applied += sum(used)
    print(f"ok   {total} product facts ({applied} with reachable guards) at every small input and at sampled real widths")


main(*sys.argv[1:])
