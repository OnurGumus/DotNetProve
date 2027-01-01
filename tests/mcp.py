"""Exercise the installed-style CLI over real MCP stdio, including cleanup."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(server, root, scratch, deadline=False):
    sequence = 0

    def send(method, params):
        nonlocal sequence
        sequence += 1
        message = dict(jsonrpc="2.0", method=method, params=params)
        if not method.startswith("notifications/"):
            message["id"] = sequence
        print(json.dumps(message), file=server.stdin, flush=True)
        if "id" in message:
            response = json.loads(server.stdout.readline())
            assert response.get("id") == sequence and "result" in response, response
            return response["result"]

    def snapshot():
        return {p.relative_to(root): p.read_bytes() if p.is_file() else None for p in root.rglob("*")}

    original = snapshot()

    def call(name, fail=False, **arguments):
        result = send("tools/call", dict(name=name, arguments=arguments))
        assert not list(scratch.glob("dotnet-prove-*")), "left a temporary proof behind"
        assert snapshot() == original, "changed the target workspace"
        assert bool(result.get("isError")) == fail, result
        if fail:
            return result["content"][0]["text"]
        report = result["structuredContent"]
        assert json.loads(result["content"][0]["text"]) == report
        return report

    info = send("initialize", dict(protocolVersion="2025-06-18", capabilities={},
                                   clientInfo=dict(name="smoke", version="1")))
    assert "tools" in info["capabilities"]
    send("notifications/initialized", {})
    if deadline:
        # Leave time for both Release builds before the solver deliberately sleeps.
        report = call("prove_temporary", project="cases/limits/Limits.csproj", budgetMs=30000, spec="""
using System.Diagnostics.Contracts;
static class Budget {
    [Prove] static bool Quick(int x) => x == x;
    [OpaqueDeterministic] static string Label(string text) => text;
    [Prove] static bool UsesLabel(string text) => Same(text);
    [Prove] static bool Same(string text) {
        Contract.Ensures(Contract.Result<bool>());
        return Label(text) == Label(text);
    }
    [Prove] static bool UsesTrusted(int quantity) => Trusted(quantity);
    [Prove] static bool Trusted(int quantity) {
        Contract.Ensures(Contract.Result<bool>());
        Prove.Assume(quantity > 0);
        return quantity > 0;
    }
    static int Score(int n) => (int)System.Math.Tan(n);
    static int Rank(int n) => (int)System.Math.Tan(n);
    [AssumeContract("Budget::Score")] static int Scored(int n) {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }
    [AssumeContract("Budget::Rank")] static int Ranked(int n) {
        Contract.Ensures(Contract.Result<int>() > n);
        Prove.Assume(n < int.MaxValue);
        return n + 1;
    }
    [Prove] static bool UsesScore(int n) => Score(n) >= 0;
    [Prove] static bool UsesRank(int n) => Rank(n) > n;
    [Prove] static bool NeedsSlow(int x) => Slow(x);
    [Prove] static bool Slow(int slowInput) {
        Contract.Ensures(Contract.Result<bool>());
        return slowInput > 0;
    }
}
""")
        assert report["partial"] and report["timedOut"] and not report["expectationsMet"], report
        assert any(c["method"] == "Quick" and c["status"] == "proved" for c in report["checks"]), report
        caller, = (c for c in report["checks"] if c["method"] == "UsesLabel")
        assert caller["status"] == "conditional" and caller["opaqueAssumptions"] == ["Budget::Label(String)String"], caller
        # The method states its own domain. Its caller never sees the Assume.
        trusted, = (c for c in report["checks"] if c["method"] == "Trusted")
        assert trusted["status"] == "proved" and not trusted.get("assumptions"), trusted
        caller, = (c for c in report["checks"] if c["method"] == "UsesTrusted")
        assert caller["status"] == "conditional" and [a["method"] for a in caller["assumptions"]] == [
            "Budget::Trusted(Int32)Boolean"], caller
        complete = {c["method"]: c for c in report["checks"]}
        assert complete["UsesScore"]["status"] == "conditional", report
        assert [(a["kind"], a["contract"]) for a in complete["UsesScore"]["assumptions"]] == [
            ("trustedContract", "Budget::Scored(Int32)Int32")], report
        # A contract that needs an Assume never releases its callers.
        assert complete["Ranked"]["status"] == "skipped" and "UsesRank" not in complete, report
        assert not any(c["method"] == "NeedsSlow" for c in report["checks"]), report
        assert any("Budget::NeedsSlow" in c["signature"] for c in report["pendingDependencies"]), report
        assert any("Budget::Slow" in c["signature"] for c in report["running"]), report
        # The solver wrapper stalls only the second pass of the last pair.
        # The earlier pair and its caller should already be final by then.
        report = call("prove_temporary", project="cases/limits/Limits.csproj", budgetMs=35000, spec="""
using System.Diagnostics.Contracts;
static class Cycle {
    [OpaqueDeterministic] static string Label(string text) => text;
    [Prove] static bool Caller(int n) => Left(n);
    [Prove] static bool Left(int n) {
        Prove.Decreases(n);
        Contract.Ensures(Contract.Result<bool>());
        return n <= 0 || Right(n - 1);
    }
    [Prove] static bool Right(int n) {
        Prove.Decreases(n);
        Contract.Ensures(Contract.Result<bool>());
        Prove.Assume(n < 1000);
        return n <= 0 ? Label("a") == Label("a") : Left(n - 1);
    }
    [Prove] static bool Blocked(int n) => BadLeft(n);
    static bool BadLeft(int n) {
        Contract.Ensures(Contract.Result<bool>());
        return BadRight(n);
    }
    static bool BadRight(int n) {
        Contract.Ensures(Contract.Result<bool>());
        return BadLeft(n);
    }
    static bool First(int n) {
        Prove.Decreases(n);
        Contract.Ensures(Contract.Result<bool>());
        return n <= 0 || Last(n - 1);
    }
    static bool Last(int n) {
        Prove.Decreases(n);
        Contract.Ensures(Contract.Result<bool>());
        return n <= 0 || First(n - 1);
    }
}
""")
        assert report["partial"] and report["timedOut"] and not report["expectationsMet"], report
        complete = {c["method"]: c for c in report["checks"]}
        assert {"Left", "Right", "Caller"} <= complete.keys(), report
        for name in ("Left", "Right", "Caller"):
            assert complete[name]["status"] == "conditional" and complete[name]["opaqueAssumptions"] == [
                "Cycle::Label(String)String"], report
            assert [a["method"] for a in complete[name]["assumptions"] if a["kind"] == "assume"] == [
                "Cycle::Right(Int32)Boolean"], report
        for name in ("BadLeft", "BadRight"):
            assert complete[name]["status"] == "refuted" and "Prove.Decreases" in complete[name]["message"], report
        assert complete["Blocked"]["status"] == "dependency_unproved", report
        assert not {"First", "Last"} & complete.keys(), report
        assert any("Cycle::First" in c["signature"] for c in report["pendingDependencies"]), report
        assert any("Cycle::Last" in c["signature"] for c in report["running"]), report
        # A target request timing out during proof has no complete ranking,
        # even when the optional mutation phase is disabled.
        report = call("suggest_proof_targets", project="cases/coverage/Coverage.csproj", budgetMs=20000)
        assert report["partial"] and report["timedOut"] and not report["expectationsMet"], report
        assert report["running"] and "targets" not in report, report
        return
    tools = {t["name"]: t for t in send("tools/list", {})["tools"]}
    expected_tools = {"prove_project", "prove_temporary", "discover_rules", "mutate_project", "mutate_contracts", "suggest_proof_targets"}
    assert expected_tools <= tools.keys()
    assert all("widths" in tools[t]["inputSchema"]["properties"] for t in expected_tools)
    for name in ("mutate_project", "mutate_contracts"):
        schema = tools[name]["inputSchema"]
        assert schema["required"] == ["project"] and name in info["instructions"], schema
        assert {"method", "framework", "widths"} <= schema["properties"].keys()
        assert "server root" in call(name, fail=True, project="../outside.csproj")
        assert "widths" in call(name, fail=True, project="Counter.fsproj", widths=[24])
    assert "method" in tools["discover_rules"]["inputSchema"]["required"]
    assert "problems[].schedule" in info["instructions"]
    for name in ("prove_project", "prove_temporary"):
        assert "ConcurrentProve" in tools[name]["description"] and "Prove.ConcurrentAsync" in tools[name]["description"]
        assert {"objectLimit", "budgetMs", "opaque"} <= tools[name]["inputSchema"]["properties"].keys()
        assert all(t in tools[name]["description"] for t in ("OpaqueDeterministic", "conditional", "opaqueAssumptions"))
        assert {"requireUnconditional", "requireTrusted"} <= tools[name]["inputSchema"]["properties"].keys()
        assert tools[name]["inputSchema"]["properties"]["lineCoverage"]["type"] == "boolean"
        assert {"minLineCoverage", "minBranchCoverage", "maxCrap"} <= tools[name]["inputSchema"]["properties"].keys()
        assert "checks[].assumptions" in tools[name]["description"]
    assert "objectLimit" in call("prove_project", fail=True, project="TemporaryChecks.csproj", objectLimit=0)
    assert "budgetMs" in call("prove_temporary", fail=True, project="Counter.fsproj", spec="x", budgetMs=0)
    assert "opaque" in call("prove_project", fail=True, project="TemporaryChecks.csproj", opaque=["x"])
    for description in (info["instructions"], tools["prove_project"]["description"],
                        tools["prove_temporary"]["description"], tools["discover_rules"]["description"]):
        assert all(marker in description for marker in ("NoThrow", "Throws", "MustThrow")), description
    for description in (info["instructions"], tools["prove_project"]["description"], tools["prove_temporary"]["description"]):
        assert all(marker in description for marker in ("CheckOwnership", "[Owned]", "[return: Owned]", "[Borrowed]", "[BorrowedMut]", "BorrowedFrom", "BorrowedMutFrom", "Interlocked.Exchange", "AsSpan", "ReadOnlySpan<T>", "Slice(start, count)", "MoveNext", "List<T>", "CollectionsMarshal.AsSpan", "Dictionary<TKey,TValue>", "[DefaultComparer]", "HashSet<T>.Add", "Queue<T>", "Stack<T>", "[OwnedElements]", "F# list, Map and Set")), description
    assert "spec" in tools["prove_temporary"]["inputSchema"]["required"]
    for name in ("prove_project", "mutate_project", "mutate_contracts"):
        assert "properties" in tools[name]["inputSchema"]["properties"]
    conditional = "cases/proof-build/Conditional.csproj"
    enabled = {"ProofBuild": "true", "ProofProfile": "complete"}
    for invalid in ({"ProofBuild": "true;TargetPath=bad"}, {"Configuration": "Debug"}, {"outDir": "elsewhere"}):
        assert "MSBuild" in call("prove_project", project=conditional, fail=True, properties=invalid)
    report = call("prove_project", project=conditional)
    assert report["expectationsMet"] and [c["method"] for c in report["checks"]] == ["Identity"], report
    assert "CONTRACTS_FULL" in report["buildWarnings"][0], report
    assert "lineCoverage" not in report, report
    report = call("mutate_contracts", project=conditional, method="Identity")
    assert not report["expectationsMet"] and "CONTRACTS_FULL" in report["errors"][0], report
    report = call("prove_project", project=conditional, properties=enabled)
    assert report["expectationsMet"] and not report.get("buildWarnings"), report
    assert {c["method"] for c in report["checks"]} == {"Identity", "Keeps"}, report
    report = call("mutate_contracts", project=conditional, method="Identity", properties=enabled)
    assert report["counts"] == {"required": 1} and not report.get("buildWarnings"), report
    project = "cases/coverage/Coverage.csproj"
    report = call("prove_project", project=project, lineCoverage=True, widths=[32, 64])
    coverage = report["lineCoverage"]
    assert coverage["available"] and coverage["assembly"] == "Coverage", coverage
    source, = (f for f in coverage["files"] if Path(f["file"]).name == "Checks.cs")
    assert source["failed"] == [4, 8] and source["partial"] == [10], source
    assert 7 in source["proved"] and 11 in source["unknown"], source
    assert not set(source["failed"]) & set(source["proved"]), source

    def hits(line):
        return {(e["kind"], report["checks"][e["check"]]["method"], report["checks"][e["check"]]["width"])
                for e in source["evidence"] if line in e["lines"]}

    assert hits(4) == {(kind, method, width) for kind, method in (("symbolic", "Good"), ("failure", "Bad"))
                       for width in (32, 64)}, source
    assert hits(7) == {("Ownership", "Read", width) for width in (32, 64)}, source
    assert hits(8) == {("failure", "Change", width) for width in (32, 64)}, source
    assert hits(10) == {("Ownership", "Trusted", width) for width in (32, 64)}, source
    assert {c["method"]: c["status"] for c in report["checks"]} == dict(
        Good="proved", Bad="refuted", Read="proved", Change="error", Trusted="conditional", Range="proved"), report

    # A temporary spec measures the saved target and must never leak temporary source files into coverage.
    report = call("prove_temporary", project="TemporaryChecks.csproj", lineCoverage=True, spec="""
static class Temp {
    [Prove] static bool Matches(int n) => Counter.Next(n) == unchecked(n + 1);
}""")
    source, = report["lineCoverage"]["files"]
    assert Path(source["file"]).name == "Counter.cs" and source["proved"] == [4], source
    assert hits(4) == {("symbolic", "Matches", report["checks"][0]["width"])}, source
    assert source["unknown"] == [5, 6], source

    report = call("prove_project", project=project, lineCoverage=True, method="Good", properties={"DebugType": "none"})
    coverage = report["lineCoverage"]
    assert report["expectationsMet"] and coverage["assembly"] == "Coverage" and not coverage["available"], report
    assert coverage["files"] == [] and coverage["summary"]["lineCoverage"] is None, report
    report = call("prove_project", project=project, method="Good", minLineCoverage=99.5, maxCrap=1.5)
    summary = report["lineCoverage"]["summary"]
    assert not report["expectationsMet"] and report["checks"][0]["status"] == "proved", report
    assert summary["maxCrap"] == 6 and summary["modules"][0]["name"] == "Checks", summary
    assert any("below 99.5%" in v for v in summary["violations"]), summary
    assert any("exceeds 1.5" in v for v in summary["violations"]), summary
    targets = call("suggest_proof_targets", project=project, widths=[32, 64])
    assert targets["available"] and not targets["expectationsMet"] and not targets["partial"], targets
    assert any(t["method"].startswith("Checks::Unchecked(") for t in targets["targets"]), targets
    choose, = (t for t in targets["targets"] if t["method"].startswith("Checks::Choose("))
    missing, = choose["uncoveredBranches"]
    index, = missing["checks"]
    check = targets["checks"][index]
    assert (check["method"], check["width"], check["status"]) == ("Range", 64, "proved"), targets
    assert {c["method"] for c in targets["checks"]} == {"Bad", "Change", "Trusted", "Range"}, targets
    assert "minBranchCoverage" in call("prove_project", project=project, minBranchCoverage=101, fail=True)
    combined = call("prove_project", project=project, withMutations=True)
    assert combined["lineCoverage"]["mutationAnalysis"]["mutations"], combined
    ranked = call("suggest_proof_targets", project=project, withMutations=True)
    assert not ranked["partial"] and ranked["targets"] and ranked["mutationErrors"] == combined["lineCoverage"]["mutationAnalysis"]["errors"], ranked
    assert any(m["mutations"] for m in combined["lineCoverage"]["summary"]["methods"]), combined
    limits = "cases/limits/Limits.csproj"
    small = call("prove_project", project=limits, method="Third", objectLimit=1)
    assert "objectLimit 2" in small["checks"][0]["message"], small
    larger = call("prove_project", project=limits, method="Third", objectLimit=2)
    assert larger["checks"][0]["status"] == "proved", larger
    opaque = call("prove_project", project=limits, method="Repeat", opaque=["Station::Label"])
    assert opaque["checks"][0]["status"] == "conditional", opaque
    assert opaque["checks"][0]["opaqueAssumptions"] == ["Station::Label(String)String"], opaque
    assert "server root" in call("prove_project", fail=True, project="../outside.csproj")
    if os.name != "nt":
        assert "symbolic links" in call("prove_project", fail=True, project="link.csproj")
    assert "language" in call("prove_temporary", fail=True, project="TemporaryChecks.csproj", spec="x", language="unknown")
    assert "widths" in call("prove_project", fail=True, project="TemporaryChecks.csproj", widths=[24])
    assert "Build failed" in call("prove_temporary", fail=True, project="TemporaryChecks.csproj", spec="bad code!")

    # A helper's Assume runs no check, so the caller's proof has to name it.
    for flags in ({}, {"requireUnconditional": True}, {"requireTrusted": True}):
        report = call("prove_temporary", project="TemporaryChecks.csproj", widths=[32, 64], spec="""
static class Checks {
    static int Trusted(int n) { Prove.Assume(n >= 0); return n; }
    [Prove] static bool Hidden(int n) => Trusted(n) >= 0;
    [Prove] static bool Stated(int n) { Prove.Assume(n >= 0); return Trusted(n) >= 0; }
}""", **flags)
        assert report["expectationsMet"] == (not flags) and len(report["checks"]) == 4, report
        for check in report["checks"]:
            hidden = check["method"] == "Hidden"
            assert check["status"] == ("conditional" if hidden else "proved"), check
            assert [(a["kind"], a["method"]) for a in check["assumptions"]] == \
                ([("assume", "Checks::Trusted(Int32)Int32")] if hidden else []), check
            assert check["expectationMet"] == (not hidden or not flags), check

    # The server builds in Release, where F# copies the helper into the spec.
    report = call("prove_temporary", project="Counter.fsproj", language="fsharp", widths=[32, 64], requireUnconditional=True, spec="""
module CopiedAssume
let small (n: int) =
    Prove.Assume(n >= 0)
    n
[<Prove>]
let copied n = small n >= 0
[<Prove>]
let stated (n: int) =
    Prove.Assume(n >= 0)
    n >= 0
""")
    assert not report["expectationsMet"] and len(report["checks"]) == 4, report
    for check in report["checks"]:
        copied = check["method"] == "copied"
        assert check["status"] == ("conditional" if copied else "proved"), check
        assert [a["origin"] for a in check["assumptions"]] == (["inlined"] if copied else []), check
        assert check["expectationMet"] == (not copied), check

    # Name an overload with several arguments by its full signature.
    rate = "Rates::Rate(Int32,Boolean)Int32"
    report = call("prove_temporary", project="TemporaryChecks.csproj", widths=[32, 64], opaque=[rate], spec="""
static class Rates {
    static int Rate(int grams) => grams;
    static int Rate(int grams, bool express) => express ? grams : grams / 7;
    [Prove] static bool Same(int grams) => Rate(grams, true) == Rate(grams, true);
    [Prove, ProveFails("returns false")] static bool HidesBody(int grams) => Rate(grams, true) == grams;
}""")
    assert report["expectationsMet"] and len(report["checks"]) == 4, report
    for check in report["checks"]:
        assert check["status"] == ("conditional" if check["method"] == "Same" else "refuted"), check
        assert check["opaqueAssumptions"] == [rate], check

    # A trusted contract stands in for a method the prover cannot read.
    report = call("prove_temporary", project="TemporaryChecks.csproj", widths=[32, 64], spec="""
using System.Diagnostics.Contracts;
static class External { public static int Score(int n) => (int)System.Math.Tan(n); }
static class Checks {
    [AssumeContract("External::Score")] static int Trusted(int n) {
        Contract.Requires(n > 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }
    [Prove] static bool Stated(int n) => n <= 0 || External.Score(n) >= 0;
    [Prove, ProveFails("breaks the Requires of Checks::Trusted")] static bool Unmet(int n) => External.Score(n) >= 0;
}""")
    assert report["expectationsMet"] and len(report["checks"]) == 6, report
    for check in report["checks"]:
        assert check["status"] == {"Trusted": "proved", "Stated": "conditional", "Unmet": "refuted"}[check["method"]], check
        assert [(a["kind"], a["method"], a["contract"]) for a in check["assumptions"]] == ([] if check["method"] == "Trusted" else
            [("trustedContract", "External::Score(Int32)Int32", "Checks::Trusted(Int32)Int32")]), check

    # Temporary builds use the policy of the project under the server root.
    policy = root / "dotnet-prove.json"
    policy.write_text(json.dumps({"trust": [{"type": "IReader", "members": "getters",
                                              "contracts": ["BorrowedReceiver"]}]}))
    original = snapshot()
    report = call("prove_temporary", project="TemporaryChecks.csproj", requireTrusted=True, lineCoverage=True, spec="""
interface IReader { int Size { get; } }
static class Checks { static int Read([Borrowed] IReader r) => r.Size; }
""")
    check, = report["checks"]
    assert check["expectationMet"] and check["status"] == "conditional", check
    assert [a["accepted"] for a in check["assumptions"]] == [True], check
    assert report["lineCoverage"]["summary"]["covered"] == 0, report
    policy.unlink()
    original = snapshot()

    # The target's default C# version predates the bundled annotation syntax.
    report = call("prove_temporary", project="TemporaryChecks.csproj", framework="netstandard2.1", spec="""
static class Checks {
    [Prove] static bool Larger(int n) => Counter.Next(n) > n;
    [Prove] static bool Matches(int n) => Counter.Next(n) == unchecked(n + 1);
    [Prove] static bool Empty() { Prove.Assume(false); return false; }
    [Throws(typeof(System.DivideByZeroException)), Throws(typeof(System.OverflowException))]
    static int DivideEither(int x, int y) => x / y;
    [Throws(typeof(System.OverflowException))]
    static int MissingZero(int x, int y) => x / y;
    [Throws(typeof(System.OverflowException))]
    static int CatchZero(int x, int y) {
        try { return x / y; } catch (System.DivideByZeroException) { return 0; }
    }
    [NoThrow] static int Halve(int n) => Counter.Divide(n, 2);
    [NoThrow] static int Unsafe(int n) => Counter.Divide(100, n);
    [MustThrow(typeof(System.DivideByZeroException))]
    static int RejectZero() => Counter.Divide(100, 0);
    [MustThrow(typeof(System.DivideByZeroException))]
    static int AcceptOne() => Counter.Divide(100, 1);
    static int Take([Owned] byte[] data) => data.Length;
    [return: BorrowedFrom(nameof(data))]
    static byte[] View([Borrowed] byte[] data) => data;
    [return: Owned] static byte[] HandBack([Owned] byte[] data) => data;
    static void Edit([BorrowedMut] byte[] data) => data[0] = 1;
    [CheckOwnership] static int EditThenMove() {
        var current = HandBack(new byte[1]);
        Edit(current);
        return Take(current);
    }
    [CheckOwnership] static int ListRead() {
        var items = new System.Collections.Generic.List<int>();
        items.Add(7);
        return items.AsReadOnly().Count;
    }
    [CheckOwnership] static int ListStale() {
        var items = new System.Collections.Generic.List<int>();
        var view = items.AsReadOnly();
        items.Add(7);
        return view.Count;
    }
    static int DictionaryCopy([Owned, DefaultComparer] System.Collections.Generic.Dictionary<int, byte[]> items) {
        int n = items[0].Length;
        items.Remove(0);
        return n;
    }
    static int DictionaryStale([Owned, DefaultComparer] System.Collections.Generic.Dictionary<int, byte[]> items) {
        var data = items[0];
        items.Remove(0);
        return data.Length;
    }
    static bool SetDuplicate([Owned, DefaultComparer] System.Collections.Generic.HashSet<int> items, int key) {
        var cursor = items.GetEnumerator();
        if (items.Add(key)) return false;
        return cursor.MoveNext();
    }
    static int SetMoved([Owned, DefaultComparer] System.Collections.Generic.HashSet<byte[]> items, [Owned] byte[] buffer) {
        items.Add(buffer);
        return buffer.Length;
    }
    [return: Owned]
    static byte[] DequeueOwned([BorrowedMut, OwnedElements] System.Collections.Generic.Queue<byte[]> items) => items.Dequeue();
    static int OldPeek([Owned] System.Collections.Generic.Stack<byte[]> items) {
        var value = items.Peek();
        items.Pop();
        return value.Length;
    }
    static int MoveLoan([BorrowedMut] byte[] data) => Take(data);
    sealed class Box { [Owned] public byte[] Data; }
    [return: BorrowedMutFrom(nameof(box))]
    static byte[] EditData([BorrowedMut] Box box) => box.Data;
    static int StoreAndRead([Owned] Box box, [Owned] byte[] data) {
        box.Data = data;
        var view = EditData(box);
        view[0] = 1;
        return box.Data.Length;
    }
    [return: Owned]
    static byte[] Extract([Owned] Box box) => System.Threading.Interlocked.Exchange(ref box.Data, null);
    static int ReuseEmpty([Owned] Box box) {
        System.Threading.Interlocked.Exchange(ref box.Data, null);
        return box.Data.Length;
    }
    static int StaleLoan([Owned] Box box, [Owned] byte[] data) {
        var view = EditData(box);
        box.Data = data;
        return view.Length;
    }
    static int TwoSlices([Owned] int[] data) {
        var left = System.MemoryExtensions.AsSpan(data, 0, 2);
        var right = System.MemoryExtensions.AsSpan(data, 2, 2);
        left[0] = 1;
        return right[0];
    }
    static int Overlap([Owned] int[] data) {
        var left = System.MemoryExtensions.AsSpan(data, 0, 2);
        var right = System.MemoryExtensions.AsSpan(data, 1, 2);
        left[0] = 1;
        return right[0];
    }
    [return: BorrowedMutFrom(nameof(data))]
    static System.Span<int> Header([BorrowedMut] int[] data) => System.MemoryExtensions.AsSpan(data, 0, 2);
    [return: BorrowedFrom(nameof(data))]
    static System.ReadOnlySpan<int> ReadHeader([Borrowed] int[] data) => new System.ReadOnlySpan<int>(data, 0, 2);
    static int SeparateWord([Owned] int[] data) {
        var view = Header(data);
        data[2] = 7;
        return view[0];
    }
    static int StaleHeader([Owned] int[] data) {
        var view = ReadHeader(data);
        data[1] = 7;
        return view[0];
    }
    [return: BorrowedMutFrom(nameof(words))]
    static System.Span<int> Middle([BorrowedMut] System.Span<int> words) => words.Slice(1, 2);
    static int ReadMiddle([Owned] int[] data) {
        var words = System.MemoryExtensions.AsSpan(data, 2, 4);
        var child = Middle(words);
        child[0] = 7;
        return words[1];
    }
    static int StaleMiddle([Owned] int[] data) {
        var words = System.MemoryExtensions.AsSpan(data, 2, 4);
        var child = Middle(words);
        words[1] = 7;
        return child[0];
    }
    static int SumCurrent([Borrowed] System.ReadOnlySpan<int> words) {
        var cursor = words.GetEnumerator();
        int sum = 0;
        while (cursor.MoveNext()) sum += cursor.Current;
        return sum;
    }
    static int SavedIteration([Borrowed] System.ReadOnlySpan<int> words) {
        var saved = words;
        for (int i = 0; i < words.Length; i++) saved = words.Slice(i, 1);
        return saved.Length;
    }
    [CheckOwnership] static int StaleView() {
        var data = new byte[1];
        var view = View(data);
        Take(data);
        return view.Length;
    }
    [DecisionTable] static bool Complete(bool flag) {
        Prove.Rule("on", flag);
        Prove.Rule("off", !flag);
        return true;
    }
}""")
    checks = {c["method"]: c for c in report["checks"]}
    assert not report["expectationsMet"] and checks["Matches"]["status"] == "proved", report
    assert checks["DivideEither"]["status"] == checks["CatchZero"]["status"] == "proved", report
    assert checks["MissingZero"]["status"] == "refuted" and "y = 0" in checks["MissingZero"]["message"], report
    assert checks["Halve"]["status"] == checks["RejectZero"]["status"] == "proved", report
    assert checks["Unsafe"]["status"] == "refuted" and "divides by zero" in checks["Unsafe"]["message"], report
    assert checks["AcceptOne"]["status"] == "refuted" and "returns normally" in checks["AcceptOne"]["message"], report
    assert checks["Take"]["status"] == checks["View"]["status"] == "proved", report
    assert checks["HandBack"]["status"] == checks["Edit"]["status"] == checks["EditThenMove"]["status"] == "proved", report
    assert checks["ListRead"]["status"] == "proved", report
    assert checks["ListStale"]["status"] == "error" and "after a write" in checks["ListStale"]["message"], report
    assert checks["DictionaryCopy"]["status"] == "proved", report
    assert checks["DictionaryStale"]["status"] == "error" and "after a write" in checks["DictionaryStale"]["message"], report
    assert checks["SetDuplicate"]["status"] == "proved", report
    assert checks["SetMoved"]["status"] == "error" and "after move" in checks["SetMoved"]["message"], report
    assert checks["DequeueOwned"]["status"] == "proved", report
    assert checks["OldPeek"]["status"] == "error" and "after a write" in checks["OldPeek"]["message"], report
    assert checks["MoveLoan"]["status"] == "error" and "requires an owned reference" in checks["MoveLoan"]["message"], report
    assert checks["StoreAndRead"]["status"] == checks["EditData"]["status"] == "proved", report
    assert checks["Extract"]["status"] == "proved", report
    assert checks["ReuseEmpty"]["status"] == "error" and "moved or uninitialized field" in checks["ReuseEmpty"]["message"], report
    assert checks["StaleLoan"]["status"] == "error" and "ended mutable loan" in checks["StaleLoan"]["message"], report
    assert checks["TwoSlices"]["status"] == "proved", report
    assert checks["Overlap"]["status"] == "error" and "ended mutable loan" in checks["Overlap"]["message"], report
    assert checks["Header"]["status"] == checks["ReadHeader"]["status"] == checks["SeparateWord"]["status"] == "proved", report
    assert checks["StaleHeader"]["status"] == "error" and "borrow after a write" in checks["StaleHeader"]["message"], report
    assert checks["Middle"]["status"] == checks["ReadMiddle"]["status"] == "proved", report
    assert checks["StaleMiddle"]["status"] == "error" and "ended mutable loan" in checks["StaleMiddle"]["message"], report
    assert checks["SumCurrent"]["status"] == "proved", report
    assert checks["SavedIteration"]["status"] == "error" and "iteration ended" in checks["SavedIteration"]["message"], report
    assert checks["StaleView"]["status"] == "error" and "use after move" in checks["StaleView"]["message"], report
    bad = checks["Larger"]
    assert bad["concurrency"] is None and bad["problems"][0]["schedule"] is None, bad
    assert bad["status"] == "refuted" and bad["source"]["line"] == 3, bad
    assert "2147483647" in bad["problems"][0]["counterexample"][0], bad
    assert checks["Empty"]["status"] == "error" and checks["Empty"]["diagnostics"][0]["code"] == "PROVE004", report
    assert checks["Complete"]["status"] == "proved" and "decision table" in checks["Complete"]["message"], report

    report = call("prove_temporary", project="Counter.fsproj", widths=[32, 64], spec="""module Retry
type Phase = Empty | Done
type Command = Finish | Wait
type Event = Finished | Waiting
type Action<'a> = PersistEvent of 'a | DeferEvent of 'a
let decide cmd state =
    match cmd, state with
    | Finish, Empty -> PersistEvent Finished
    | Finish, Done -> DeferEvent Finished
    | Wait, _ -> DeferEvent Waiting
let fold event state = match event with Finished -> Done | Waiting -> state
[<Aggregate(nameof decide, nameof fold, nameof Phase.Empty)>]
let once before (_: Command) (action: Action<Event>) (_: Phase) =
    match action with PersistEvent _ -> before = Empty | _ -> true
""")
    assert report["expectationsMet"] and len(report["checks"]) == 2, report
    assert {c["width"] for c in report["checks"]} == {32, 64}, report
    assert all(c["method"] == "once" and c["status"] == "proved" and "all finite histories" in c["message"]
               for c in report["checks"]), report
    report = call("prove_temporary", project="Counter.fsproj", spec="""module Checks
[<Prove>]
let matches (n: int) = Counter.next n = n + 1
[<Prove>]
let larger (n: int) = Counter.next n > n
[<Throws(typeof<System.DivideByZeroException>); Throws(typeof<System.OverflowException>)>]
let divideEither (x: int) (y: int) = x / y
[<Throws(typeof<System.OverflowException>)>]
let missingZero (x: int) (y: int) = x / y
[<Throws(typeof<System.OverflowException>)>]
let catchZero (x: int) (y: int) =
    try x / y with :? System.DivideByZeroException -> 0
[<NoThrow>]
let halve (n: int) = Counter.divide n 2
[<NoThrow>]
let unsafeDivide (n: int) = Counter.divide 100 n
[<MustThrow(typeof<System.DivideByZeroException>)>]
let rejectZero () = Counter.divide 100 0
[<MustThrow(typeof<System.DivideByZeroException>)>]
let acceptOne () = Counter.divide 100 1
type Phase = Pending | Done
type Command = Finish | Wait
let apply phase command = if command = Finish then Done else phase
[<StateMachine(nameof apply, nameof Phase.Pending, nameof Command.Finish)>]
let required (phase: Phase) seen = phase <> Done || seen
type State = Empty | Stored of int
type Input = Save of int | Retry
let store state input =
    match input with
    | Save n when n > 0 -> Stored n
    | _ -> state
let positive = function Empty -> true | Stored n -> n > 0
[<StateMachine(nameof store, nameof State.Empty); Invariant(nameof positive)>]
let validBefore before (_: Input) (_: State) = before <> Stored -1
[<StateMachine(nameof store, nameof State.Empty)>]
let inferred before command after = validBefore before command after
let storeEven state input =
    match input with
    | Save n when n % 2 = 0 -> Stored n
    | _ -> state
[<StateMachine(nameof storeEven, nameof State.Empty)>]
let needsParity before (_: Input) (_: State) = before <> Stored 3
let noStorage state = state = Empty
[<StateMachine(nameof store, nameof State.Empty); Invariant(nameof noStorage)>]
let invalidHelper (_: State) = true
type Payment = { Amount: int }
type Status = Open | Approved of payment:Payment * limit:int
type Action = Approve of int * int | Reset
let approve state command =
    match command with
    | Approve (amount, limit) when amount > 0 && amount <= limit ->
        Approved ({ Amount = amount }, limit)
    | Reset -> Open
    | _ -> state
[<StateMachine(nameof approve, nameof Status.Open)>]
let withinLimit before (_: Action) (_: Status) =
    match before with
    | Approved (p, limit) -> p.Amount > 0 && p.Amount <= limit
    | _ -> true
type Bill = Draft | Posted of total:int * paid:int * due:int * owner:string * reviewer:string
type Update = Post of int * int * string * string | Repeat
let post state command =
    match command with
    | Post (total, paid, owner, reviewer) when paid >= 0 && total >= paid && owner <> reviewer ->
        Posted (total, paid, total - paid, owner, reviewer)
    | _ -> state
[<StateMachine(nameof post, nameof Bill.Draft)>]
let consistentBill before (_: Update) (_: Bill) =
    match before with
    | Posted (total, paid, due, owner, reviewer) ->
        int64 total = int64 paid + int64 due && owner <> reviewer
    | Draft -> true
""")
    checks = {c["method"]: c for c in report["checks"]}
    assert not report["expectationsMet"] and checks["matches"]["status"] == "proved", report
    assert checks["divideEither"]["status"] == checks["catchZero"]["status"] == "proved", report
    assert checks["missingZero"]["status"] == "refuted" and "y = 0" in checks["missingZero"]["message"], report
    assert checks["halve"]["status"] == checks["rejectZero"]["status"] == "proved", report
    assert checks["unsafeDivide"]["status"] == "refuted" and "divides by zero" in checks["unsafeDivide"]["message"], report
    assert checks["acceptOne"]["status"] == "refuted" and "returns normally" in checks["acceptOne"]["message"], report
    assert checks["larger"]["status"] == "refuted" and "2147483647" in checks["larger"]["message"], report
    assert checks["required"]["status"] == "proved" and "all finite histories" in checks["required"]["message"], report
    assert checks["validBefore"]["status"] == "proved" and "all finite histories" in checks["validBefore"]["message"], report
    assert checks["inferred"]["status"] == "proved" and "inferred and proved Stored.item > 0" in checks["inferred"]["message"], report
    limit = checks["withinLimit"]
    assert limit["status"] == "proved" and not limit["problems"], report
    assert "Approved.payment.Amount > 0" in limit["message"] and "Approved.payment.Amount <= Approved.limit" in limit["message"], report
    bill = checks["consistentBill"]
    assert bill["status"] == "proved" and "Posted.owner != Posted.reviewer" in bill["message"], report
    assert "Posted.total = Posted.paid + Posted.due" in bill["message"], report
    gap = checks["needsParity"]
    assert gap["status"] == "skipped" and not gap["problems"] and "hypothetical predecessor Stored(3)" in gap["message"], report
    assert checks["invalidHelper"]["status"] == "refuted" and "[Invariant] 'noStorage' fails" in checks["invalidHelper"]["message"], report
    report = call("prove_project", project="TemporaryChecks.csproj", method="Expected")
    check, = report["checks"]
    assert report["expectationsMet"] and check["expectedFailure"] and check["status"] == "refuted", report
    report = call("prove_project", project="TemporaryChecks.csproj", method="Missing")
    assert not report["expectationsMet"] and report["error"] and not report["checks"], report
    report = call("prove_temporary", project="consumer/Consumer.csproj", spec="""
static class Specs {
    [Prove] static bool CallsConsumer(int n) => Checks.Double(n) == n + n;
}""")
    check, = report["checks"]
    assert check["status"] == "proved" and check["method"] == "CallsConsumer", report
    report = call("prove_project", project="consumer/Consumer.csproj")
    check, = report["checks"]
    assert check["status"] == "proved" and check["method"] == "PackageCall", report

    # A project can meet its expectations even when a named rejection spec is refuted.
    for language, ext, unsafe in [("csharp", "cs", "UnsafeDivide"), ("fsharp", "fs", "nonzeroDivisor")]:
        report = call("prove_project", project=f"cases/{language}/Exceptions.{ext}proj", widths=[32, 64])
        assert report["expectationsMet"], report
        results = {(c["method"].lower(), c["width"]): c for c in report["checks"]}
        for width in (32, 64):
            for method in ("divide", "divideeither", "rejectnegative"):
                assert results[method, width]["status"] == "proved", report
            for method in (unsafe.lower(), "missingoverflow", "acceptszero"):
                failed = results[method, width]
                assert failed["expectedFailure"] and failed["status"] == "refuted", failed

    def verify(project, method, status, text):
        report = call("prove_project", project=project, method=method, widths=[32, 64])
        assert report["expectationsMet"] == (status == "proved"), report
        assert [(c["method"], c["width"], c["status"]) for c in report["checks"]] == [
            (method, width, status) for width in (32, 64)], report
        for c in report["checks"]:
            assert text in c["message"], c
            if status == "refuted":
                assert c["problems"][0]["counterexample"], c
        return report["checks"]

    # A proved one-sided spec misses the exact cutoff. Exit 1 still carries
    # a usable report, including the distinguishing input at both widths.
    rules = "cases/tests/mutation-fsharp/Mutation.fsproj"
    verify(rules, "rejectsHighIncome", "proved", "proved")
    report = call("mutate_project", project=rules, method="eligible", framework="net10.0", widths=[32, 64])
    assert not report["expectationsMet"] and not report["errors"], report
    assert report["counts"] == {"killed": 4, "survived": 4}, report
    assert all(r["method"].startswith("Rules::eligible(") for r in report["mutations"]), report
    boundary = [r for r in report["mutations"] if r["change"] == "decimal <= -> <"]
    assert [r["width"] for r in boundary] == [32, 64], report
    assert all(r["status"] == "survived" and r["counterexample"] == ["income = 10000"] for r in boundary), report
    report = call("mutate_project", project=rules, method="exact", widths=[32, 64])
    assert report["expectationsMet"] and report["counts"] == {"killed": 8}, report
    assert all("cutoff" in r["detectedBy"] for r in report["mutations"]), report
    for target, counts in [("note", {"survived": 8, "killed": 2}), ("checkedNote", {"killed": 4, "survived": 4})]:
        report = call("mutate_project", project=rules, method=target, widths=[32, 64])
        assert not report["errors"] and not report["partial"] and report["counts"] == counts, report
    report = call("mutate_project", project=rules)
    assert {r["method"].split("(")[0] for r in report["mutations"]} >= {"Rules::eligible", "Rules::exact"}, report
    for name, expected in [("unionFlags", "killed"), ("weakUnion", "survived")]:
        row, = [r for r in report["mutations"] if r["method"].startswith(f"Notes::{name}(")]
        assert row["change"] == "Or -> And" and row["status"] == expected, row
        if expected == "survived":
            assert row["counterexample"], row

    for name, expected in [("exactForward", "killed"), ("weakForward", "survived"), ("zeroForward", "equivalent")]:
        row, = [r for r in report["mutations"] if r["method"].startswith(f"Notes::{name}(")]
        assert row["change"] == "return -> 0" and row["status"] == expected, row

    discounts = "cases/tests/mutation/Mutation.csproj"
    report = call("mutate_contracts", project=discounts, method="Discounts::TwoGuarantees", widths=[32, 64])
    assert not report["expectationsMet"] and not report["errors"], report
    assert report["counts"] == {"required": 2, "preserved": 2}, report
    for width in (32, 64):
        rows = [r for r in report["contracts"] if r["width"] == width]
        assert [r["status"] for r in rows] == ["preserved", "required"], rows
        for row in rows:
            assert {c["caller"].split("(")[0] for c in row["callers"]} == {"Discounts::Receipt", "Discounts::Limit"}
            assert all(c["status"] == row["status"] for c in row["callers"]), row
    report = call("mutate_contracts", project=rules, method="discount")
    assert report["expectationsMet"] and report["counts"] == {"required": 1}, report
    report = call("mutate_contracts", project=rules)
    assert report["counts"] == {"required": 7, "uncovered": 12, "inconclusive": 1}, report
    assert [(r["method"].split("(")[0], r["status"]) for r in report["contracts"]] == [
        ("Notes::note", "uncovered"), ("Notes::short", "uncovered"), ("Notes::unionFlags", "uncovered"),
        ("Notes::weakUnion", "uncovered"), ("Notes::addThree", "uncovered"),
        ("Notes::alwaysZero", "required"), ("Notes::broken", "inconclusive"), ("Notes::zeroPromise", "uncovered"),
        ("Notes::exactForward", "uncovered"), ("Notes::weakForward", "uncovered"), ("Notes::zeroForward", "uncovered"),
        ("Notes::forwardMode", "uncovered"),
        ("Rules::discount", "required"), ("Rules::exactDiscount", "uncovered"),
        ("Rules::behind", "required"), ("Rules::behind", "required"), ("Rules::record", "uncovered"),
        ("Rules::onTime", "required"), ("Rules::onTime", "required"), ("Rules::stamp", "required"),
    ], report
    # zeroPromise never takes the call on its allowed input. zeroForward always does.
    zero, = [r for r in report["contracts"] if r["method"].startswith("Notes::alwaysZero(")]
    assert sorted((c["caller"].split("(")[0], c["status"]) for c in zero["callers"]) == [
        ("Notes::zeroForward", "required"), ("Notes::zeroPromise", "preserved")
    ], zero
    exact, = [r for r in report["contracts"] if r["method"].startswith("Rules::exactDiscount(")]
    assert any(c["caller"].startswith("Rules::sendLater(") for c in exact["uncheckedCallers"]), report
    report = call("mutate_contracts", project=rules, method="eligible")
    assert not report["expectationsMet"] and not report["contracts"] and "no Ensures clause" in report["errors"][0] and "CONTRACTS_FULL" not in report["errors"][0], report
    report = call("mutate_project", project=rules, method="Missing")
    assert not report["expectationsMet"] and not report["mutations"] and report["errors"], report

    races = "cases/tests/concurrency/Specs.csproj"
    tasks = dict(marker="Prove.ConcurrentAsync", workers=2, memoryModel="sequential consistency")
    for c in verify(races, "AsyncLostUpdate", "refuted", "returns false"):
        assert c["concurrency"] == tasks, c
        problem, = c["problems"]
        steps = ["A reads Count = 0", "A awaits Task.Yield", "A resumes",
                 "B reads Count = 0", "B awaits Task.Yield", "B resumes",
                 "A writes Count = 1", "B writes Count = 1"]
        assert problem["schedule"] == dict(inputs={}, steps=steps), problem
        assert problem["counterexample"] == ["schedule = [" + ", ".join(steps) + "]"], problem
    for c in verify(races, "AsyncAtomic", "proved", "all interleavings"):
        assert c["concurrency"] == tasks and not c["problems"], c
    for c in verify(races, "AsyncUnknownWait", "skipped", "Task::Delay"):
        assert c["concurrency"] == tasks and not c["problems"], c
    for c in verify(races, "DeadlockIfReversed", "refuted", "deadlock"):
        assert c["concurrency"] == dict(tasks, marker="Prove.Concurrent"), c
        problem, = c["problems"]
        assert "held by A" in problem["message"] and "held by B" in problem["message"], problem
        assert problem["schedule"] == dict(inputs=dict(key=42, reverse=True),
            steps=["A enters lock #1 (Left)", "B enters lock #2 (Right)"]), problem
    for c in verify(races, "AsyncFour", "proved", "4 workers"):
        assert c["concurrency"] == dict(tasks, workers=4), c

    report = call("prove_temporary", project="cases/tests/concurrency-fsharp/Specs.fsproj", spec="""module BorrowChecks
open System.Runtime.CompilerServices
open System.Collections.Generic
[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let popBuffer ([<BorrowedMut; OwnedElements>] items: Stack<byte[]>) = items.Pop()
[<MethodImpl(MethodImplOptions.NoInlining)>]
let editHead ([<Borrowed>] items: byte[] list) = items.Head[0] <- 1uy
""")
    checks = {c["method"]: c for c in report["checks"]}
    assert checks["popBuffer"]["status"] == "proved", report
    assert checks["editHead"]["status"] == "error" and "shared borrow" in checks["editHead"]["message"], report

    # Exercise the embedded F# markers against an existing public type in another assembly.
    report = call("prove_temporary", project="cases/tests/concurrency-fsharp/Specs.fsproj", spec="""module Checks
open System
open System.Threading.Tasks

[<ConcurrentProve>]
let lost () =
    let c = Races.AsyncCounter()
    let struct (_, _) = Prove.ConcurrentAsync(Func<Task<unit>>(c.Increment), Func<Task<unit>>(c.Increment))
    c.Count = 2

[<ConcurrentProve>]
let fixedCount () =
    let c = Races.AsyncCounter()
    let struct (a, b) = Prove.ConcurrentAsync(Func<Task<int>>(c.Atomic), Func<Task<int>>(c.Atomic))
    c.Count = 2 && a <> b
""")
    checks = {c["method"]: c for c in report["checks"]}
    assert checks["lost"]["status"] == "refuted" and checks["fixedCount"]["status"] == "proved", report
    assert all(c["concurrency"] == tasks for c in checks.values()), report
    assert "A resumes" in checks["lost"]["problems"][0]["schedule"]["steps"], report

    for project, method, expected in [
        ("TemporaryChecks.csproj", "Next", "[NoThrow]"),
        ("Counter.fsproj", "next", "[<NoThrow>]"),
        ("TemporaryChecks.csproj", "Divide", "[Throws(typeof(global::System.DivideByZeroException)), Throws(typeof(global::System.OverflowException))]"),
        ("Counter.fsproj", "divide", "[<Throws(typeof<global.System.DivideByZeroException>); Throws(typeof<global.System.OverflowException>)>]")
    ]:
        report = call("discover_rules", project=project, method=method, widths=[32, 64])
        entry, = report["discovery"]["methods"]
        assert entry["name"] == method and expected in entry["suggestions"], report
        assert all("MustThrow" not in s for s in entry["suggestions"]), report

    # Inherit the target's evaluated nullability for command payloads.
    report = call("prove_temporary", project="cases/nullable/Station.fsproj", spec="""module NonNull
open Station
open System
type Action = Cue of code: string * at: DateTimeOffset * title: string | Stop
let start () = { Code = ""; Title = "" }
let step state = function
    | Cue (code, _, title) -> { Code = code; Title = title }
    | Stop -> state
[<StateMachine(nameof step, nameof start)>]
let safe (track: Track) = not (isNull track.Code) && not (isNull track.Title)
""", objectLimit=6, widths=[32, 64])
    assert [(c["method"], c["width"], c["status"]) for c in report["checks"] if c["method"] == "safe"] == [
        ("safe", 32, "proved"), ("safe", 64, "proved")], report

    radio = "cases/tests/radio/Radio.fsproj"
    report = call("prove_temporary", project=radio, spec="""module TemporaryRadio
open Radio
[<Prove>]
let checkSelection (catalog: Catalog) song =
    let late = missedSlot catalog.LastAired song
    match classify catalog song with
    | TooLate -> late
    | FreshPick -> not late && not (catalog.Titles.ContainsKey song.Code)
    | Repeat -> not late && catalog.Titles[song.Code] = song.Title
    | TitleMismatch -> not late && catalog.Titles[song.Code] <> song.Title
""")
    assert any(c["method"] == "checkSelection" and c["status"] == "proved" for c in report["checks"]), report

    def check_rotation(report):
        for width in (32, 64):
            checks = {c["method"]: c for c in report["checks"] if c["width"] == width}
            for name in ("nonNullTitle", "lookupAgrees", "unlistedLate", "unlistedOnTime", "unlistedLateMatch", "unlistedOnTimeMatch"):
                row = checks[name]
                assert row["status"] == "proved" and not row.get("opaqueAssumptions"), row
            for name in ("freshIsOnTime", "freshIsUnlisted", "listedIsCompared", "lateHasCutoff",
                         "sameRecording", "differentRecording"):
                for variant in (name, name + "Match"):
                    row = checks[variant]
                    assert row["status"] == "conditional" and row["expectationMet"], row
                    assert row["opaqueAssumptions"] == ["Rotation::fingerprint(String)String"], row
            row = checks["listedAlwaysRepeats"]
            assert row["status"] == "refuted" and row["opaqueAssumptions"] == ["Rotation::fingerprint(String)String"], row

    source = (root / "cases/tests/radio/RotationChecks.fs").read_text()
    temporary = source.replace("module RotationChecks", "module TemporaryRotation")
    marker = '; OpaqueDeterministic("Rotation::fingerprint")'
    unmarked = temporary.replace(marker, "")
    check_rotation(call("prove_temporary", project=radio, widths=[32, 64], spec=unmarked,
                        opaque=["Rotation::fingerprint"], budgetMs=180000))
    check_rotation(call("prove_project", project="cases/tests/marked/Radio.fsproj", widths=[32, 64], budgetMs=180000))
    # A spec-local declaration cannot make a reachable unsupported call in a sibling spec succeed.
    report = call("prove_temporary", project=radio, spec="""module Scoped
open Radio
open Rotation
[<Prove; OpaqueDeterministic("Rotation::fingerprint")>]
let scoped catalog song = choose catalog song <> FreshPick || not (Map.containsKey song.Code catalog.Titles)
[<Prove>]
let unmodelled (catalog: Catalog) song =
    Prove.Assume(Map.containsKey song.Code catalog.Titles)
    choose catalog song <> FreshPick
[<Prove>]
let noClock (n: int) =
    Prove.Assume(n >= 0)
    n >= 0 || System.DateTime.UtcNow = System.DateTime.MinValue
[<Prove>]
let readsClock (n: int) =
    Prove.Assume(n <= 0)
    n >= 0 || System.DateTime.UtcNow = System.DateTime.MinValue
[<Prove; OpaqueDeterministic("Rotation::missing")>]
let typo () = true
""")
    scoped = {c["method"]: c for c in report["checks"]}
    assert scoped["scoped"]["status"] == "conditional", scoped
    # UTF-8 encoding is supported. The next call still requires the opt-in.
    sibling = scoped["unmodelled"]
    assert sibling["status"] == "skipped" and "SHA256" in sibling["message"], sibling
    assert not sibling["opaqueAssumptions"], sibling
    assert scoped["noClock"]["status"] == "proved", scoped
    assert scoped["readsClock"]["status"] == "skipped" and "UtcNow" in scoped["readsClock"]["message"], scoped
    assert scoped["typo"]["status"] == "skipped" and "Rotation::missing" in scoped["typo"]["message"], scoped
    report = call("prove_project", project=radio, widths=[32, 64], budgetMs=180000)
    check_rotation(report)
    for width in (32, 64):
        checks = {c["method"]: c for c in report["checks"] if c["width"] == width}
        for method in ("airtimeBoundary", "calendar", "instants", "timeBounds", "broadcastTime", "remembersSchedule",
                       "titleLookup", "mapCopy", "selection", "patterns", "registered", "playsOne", "fifo",
                       "lockBlocksCue", "lockRequired", "boundedModel", "correspondingSeeds", "corresponds",
                       "updatesCatalog", "validAirtime", "movesNext", "sharedSong", "freshSlot",
                       "selectTime", "separateTitles"):
            assert checks[method]["status"] == "proved", checks[method]
        for method in ("sameTitle", "repeatPlay"):
            assert checks[method]["status"] == "conditional" and "titleFingerprint" in checks[method]["message"], checks[method]
            assert any("::titleFingerprint(" in s for s in checks[method]["opaqueAssumptions"]), checks[method]
        for method in ("uniqueFingerprints", "equalTimeAllowed", "retainsOldTitle", "nonpositiveCodes", "neverLocks",
                       "cannotLock", "wrongModel", "neverPlays", "losesWrapper", "neverShared"):
            assert checks[method]["status"] == "refuted" and checks[method]["expectationMet"], checks[method]
        assert "Cue(1)" in checks["nonpositiveCodes"]["message"], checks["nonpositiveCodes"]
        assert "history = [Lock]" in checks["cannotLock"]["message"], checks["cannotLock"]
        transfer = checks["losesWrapper"]["message"]
        assert "history = [Queue(" in transfer and ", Play]" in transfer, transfer
        play = checks["neverPlays"]["message"]
        assert "history = [Cue(Song(" in play and ", Play]" in play and "LastAired = Some" in play, play
        trace = checks["neverLocks"]["message"]
        assert ", Lock]" in trace and "Locked = false" in trace and "Locked = true" in trace, trace
        assert "[Lock, Cue(" in checks["wrongModel"]["message"], checks["wrongModel"]
        assert checks["unsupportedField"]["status"] == "skipped" and "UnsupportedStation.LastAired" in checks["unsupportedField"]["message"]
        assert checks["lockedPlaylist"]["status"] == "reachable" and ", Lock]" in checks["lockedPlaylist"]["witness"]
        assert checks["emptyAtStart"]["status"] == "reachable" and "history = []" in checks["emptyAtStart"]["witness"]
        assert checks["overCapacity"]["status"] == "unreachable" and not checks["overCapacity"]["expectationMet"]
    report = call("discover_rules", project=radio, method="classify")
    entry, = report["discovery"]["methods"]
    assert any(a["level"] == "No suggestion" and "object checks" in a["text"] for a in entry["advice"]), entry
    report = call("mutate_project", project=radio, method="step")
    assert not report["errors"] and any(
        m["status"] == "killed" and "[Lock, Cue(" in m["message"] and
        {"lockBlocksCue", "corresponds"} <= {s.split("::")[1].split("(")[0] for s in m["killedBy"]}
        for m in report["mutations"]), report

    decisions = "cases/tests/decisions/Specs.csproj"
    expenses = "cases/tests/histories-identities/Specs.fsproj"
    verify(decisions, "Approval", "proved", "decision table")
    verify(decisions, "Conflict", "refuted", "overlap")
    verify(decisions, "Empty", "skipped", "needs at least one Prove.Rule")
    verify(expenses, "separation", "proved", "all finite histories")
    verify(expenses, "selfApproval", "refuted", "[Submit(UserA), Reject(UserB), Reopen(UserC), Approve(UserA)]")
    report = call("discover_rules", project=expenses, method="apply", initial="initial", widths=[32, 64])
    assert not report["checks"] and report["discovery"]["widths"] == [32, 64], report
    entry, = report["discovery"]["methods"]
    assert entry["name"] == "apply" and report["discovery"]["examined"] == 1
    assert any(a["level"] == "Invariant" and a["text"] == "When Status = Approved, Requester <> Approver."
               and "StateMachine" in a["spec"] for a in entry["advice"]), report
    report = call("discover_rules", project=expenses, method="apply", initial="missing")
    entry, = report["discovery"]["methods"]
    assert any(a["level"] == "Incomplete" for a in entry["advice"]), report
    assert all(a["level"] != "Invariant" for a in entry["advice"]), report


with tempfile.TemporaryDirectory() as tmp:
    scratch = Path(tmp)
    root = scratch / "target & proof"
    root.mkdir()
    project = """<Project Sdk="Microsoft.NET.Sdk">
    <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
    <ItemGroup>{}</ItemGroup></Project>"""
    library = project.replace("net10.0", "netstandard2.1")
    (root / "TemporaryChecks.csproj").write_text(library.format('<Compile Remove="consumer/**/*.cs;cases/**/*.cs" />'))
    repo = Path(__file__).resolve().parents[1]
    for path in ("annotations/Prove.cs", "annotations/Prove.fs", "tests/decisions/Specs.csproj",
                 "tests/mutation/Mutation.csproj", "tests/mutation/Discounts.cs", "tests/mutation/Rules.cs",
                 "tests/mutation/Library/Library.csproj", "tests/mutation/Library/Identity.cs",
                 "tests/radio/Radio.fsproj", "tests/radio/Radio.fs", "tests/radio/Rotation.fs", "tests/radio/RotationChecks.fs",
                 "tests/mutation-fsharp/Mutation.fsproj", "tests/mutation-fsharp/Specs.fs",
                 "tests/mutation-fsharp/Helpers.fs",
                 "tests/decisions/Specs.cs", "tests/histories-identities/Specs.fsproj", "tests/histories-identities/Orders.fs",
                 "tests/concurrency/Specs.csproj", "tests/concurrency/Async.cs", "tests/concurrency/Symbolic.cs",
                 "tests/concurrency/Synchronization.cs", "tests/concurrency-fsharp/Specs.fsproj", "tests/concurrency-fsharp/Races.fs"):
        target = root / "cases" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / path, target)
    conditional = root / "cases/proof-build"
    conditional.mkdir()
    (conditional / "Conditional.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk">
    <PropertyGroup>
      <TargetFramework>net10.0</TargetFramework>
      <EnableDefaultCompileItems>false</EnableDefaultCompileItems>
    </PropertyGroup>
    <PropertyGroup Condition="'$(ProofBuild)' == 'true'">
      <DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants>
    </PropertyGroup>
    <ItemGroup>
      <Compile Include="../annotations/Prove.cs" />
      <Compile Include="Rules.cs" />
      <Compile Include="Extra.cs" Condition="'$(ProofProfile)' == 'complete'" />
    </ItemGroup></Project>""")
    (conditional / "Rules.cs").write_text("""
using System.Diagnostics.Contracts;
static class Rules {
    [NoThrow] public static int Identity(int value) {
        Contract.Ensures(Contract.Result<int>() == value);
        return value;
    }
}""")
    (conditional / "Extra.cs").write_text("""
static class Extra {
    [Prove] static bool Keeps(int n) => Rules.Identity(n) == n;
}""")
    coverage = root / "cases/coverage"
    coverage.mkdir()
    (coverage / "Coverage.csproj").write_text(project.format('<Compile Include="../annotations/Prove.cs" />'))
    (coverage / "Checks.cs").write_text("""interface IConfig { string this[string key] { get; } }
sealed class Options { public int Count; }
static class Checks {
    static int Divide(int n) => 10 / n;
    [Prove] static bool Good() => Divide(1) == 10;
    [Prove] static bool Bad() => Divide(0) == 0;
    static int Read([Borrowed] Options options) => options.Count;
    static void Change([Borrowed] Options options) => options.Count = 10;
    [AssumeBorrowedReceiver(typeof(IConfig), "get_Item", typeof(string))]
    static string Trusted([Borrowed] IConfig config) => config["key"];
    static int Unchecked(int n) => n + 1;
    static int Choose(long n) => n > 2147483647L ? 7 : 3;
    [Prove] static bool Range(nint n) {
        var value = Choose(n);
        return value == 3 || value == 7;
    }
}""")
    limits = root / "cases/limits"
    limits.mkdir()
    (limits / "Limits.csproj").write_text(project.format('<Compile Include="../annotations/Prove.cs" />'))
    (limits / "Station.cs").write_text("""
sealed class Station {
    Station Next;
    int Number;
    [Prove] static bool Third(Station head) =>
        head?.Next?.Next == null || head.Next.Next.Number == head.Next.Next.Number;
    static string Label(string title) => title.ToUpperInvariant();
    [Prove] static bool Repeat(string a, string b) => a != b || Label(a) == Label(b);
}
""")
    nullable = root / "cases/nullable"
    nullable.mkdir()
    (nullable / "Station.fsproj").write_text(project.replace("</PropertyGroup>",
        "<Nullable>enable</Nullable></PropertyGroup>").format('<Compile Include="Station.fs" />'))
    (nullable / "Station.fs").write_text("module Station\ntype Track = { Code: string; Title: string }\n")
    # Exercise the same specs against an explicitly marked, non-inlined service.
    marked = root / "cases/tests/marked"
    shutil.copytree(root / "cases/tests/radio", marked)
    helper = marked / "Rotation.fs"
    helper.write_text(helper.read_text().replace("let fingerprint", """open System.Runtime.CompilerServices
[<OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]
let fingerprint"""))
    rules = marked / "RotationChecks.fs"
    rules.write_text(rules.read_text().replace('; OpaqueDeterministic("Rotation::fingerprint")', ""))
    # Only include the rules for this fixture in the second project.
    radio_source = marked / "Radio.fs"
    radio_source.write_text(radio_source.read_text().split("[<Prove>]")[0])
    # Reuse the actual exception specs and annotation sources in small saved projects.
    for language, ext in [("csharp", "cs"), ("fsharp", "fs")]:
        folder = root / "cases" / language
        folder.mkdir()
        files = [f"../annotations/Prove.{ext}"]
        for name in ("NoThrow", "Throws", "MustThrow"):
            source = repo / "tests" / language / f"{name}.{ext}"
            shutil.copyfile(source, folder / source.name)
            files.append(source.name)
        xml = project.replace("</PropertyGroup>", "<EnableDefaultCompileItems>false</EnableDefaultCompileItems>"
                              "<DefineConstants>$(DefineConstants);CONTRACTS_FULL</DefineConstants></PropertyGroup>")
        (folder / f"Exceptions.{ext}proj").write_text(xml.format("".join(f'<Compile Include="{f}" />' for f in files)))
    if os.name != "nt":
        (root / "link.csproj").symlink_to(root / "TemporaryChecks.csproj")
    (root / "Counter.cs").write_text("""
class ProveFailsAttribute : System.Attribute { }
public static class Counter {
    public static int Next(int n) => n + 1;
    public static int Divide(int x, int y) => x / y;
    [ProveFails] static bool Expected(int n) => Next(n) > n;
}
""")
    (root / "Counter.fsproj").write_text(project.format('<Compile Include="Counter.fs" />'))
    (root / "Counter.fs").write_text("module Counter\nlet next (n: int) = n + 1\nlet divide (x: int) (y: int) = x / y\n")
    # A library needs the package's implementation DLL next to its own output.
    package = scratch / "package"
    package.mkdir()
    (package / "ProofHelper.csproj").write_text(library.format(""))
    (package / "Helper.cs").write_text("public static class Helper { public static int Twice(int n) => n * 2; }")
    subprocess.run(["dotnet", "pack", "-o", str(scratch / "feed"), "--disable-build-servers", "-v:q"],
                   cwd=package, check=True)
    consumer = root / "consumer"
    consumer.mkdir()
    (consumer / "Consumer.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk">
    <PropertyGroup>
      <TargetFramework>netstandard2.1</TargetFramework>
      <RestoreSources>$(MSBuildProjectDirectory)/../../feed</RestoreSources>
      <RestorePackagesPath>$(MSBuildProjectDirectory)/../../packages</RestorePackagesPath>
    </PropertyGroup>
    <ItemGroup><PackageReference Include="ProofHelper" Version="1.0.0" /></ItemGroup>
    </Project>""")
    (consumer / "Checks.cs").write_text("""
class ProveAttribute : System.Attribute { }
public static class Checks {
    public static int Double(int n) => Helper.Twice(n);
    [Prove] static bool PackageCall(int n) => Double(n) == n + n;
}
""")
    env = dict(os.environ, TMPDIR=tmp, TEMP=tmp, TMP=tmp, PROVE_ONLY="Ignored", PROVE_KEEP="1",
               DOTNETPROVE_CACHE_FILE=str(root / "unexpected-cache"))
    for language, ext in (("fsharp", "fs"), ("csharp", "cs")):
        path = scratch / ("Prove." + ext)
        write = ["dotnet", sys.argv[1], "annotations", language, path]
        subprocess.run(write, check=True)
        assert path.read_bytes() == (repo / "annotations" / path.name).read_bytes()
        path.write_text("local edits")
        assert subprocess.run(write, capture_output=True).returncode == 2 and path.read_text() == "local edits"
    solver = env.get("Z3") or shutil.which("z3")
    if os.name != "nt" and solver:
        slow = scratch / "delay-solver"
        slow.write_text("""#!/bin/sh
if grep -q slowInput "$1"; then exec sleep 60; fi
if grep -q '"assembly":"Coverage"' "$DOTNETPROVE_MCP_PROGRESS"; then exec sleep 60; fi
if [ "$(grep -c 'Cycle::Last(.*"check":null,"pending":false' "$DOTNETPROVE_MCP_PROGRESS")" -ge 2 ]; then
    exec sleep 60
fi
exec "$REAL_Z3" "$@"
""")
        slow.chmod(0o755)
        delayed = dict(env, Z3=str(slow), REAL_Z3=str(Path(solver).resolve()))
        with subprocess.Popen(["dotnet", sys.argv[1], "mcp", "--root", str(root)],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=delayed) as server:
            try:
                exercise(server, root, scratch, deadline=True)
            finally:
                server.stdin.close()
                server.wait(timeout=15)
    with subprocess.Popen(["dotnet", sys.argv[1], "mcp", "--root", str(root)],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env) as server:
        try:
            exercise(server, root, scratch)
        finally:
            server.stdin.close()
            server.wait(timeout=15)
        assert server.returncode == 0
print("ok   MCP temporary and project proofs, mutations, contract dependencies, decision tables, workflow histories, concurrent schedules, discovery and cleanup")
