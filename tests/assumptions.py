"""Check that reports and exit codes expose assumptions a proof takes on trust."""
import json
import pathlib
import shutil
import subprocess
import sys

work = pathlib.Path(sys.argv[1]).resolve()
tool = work / "tool/DotNetProve.dll"


def run(project, *args, code=0, cwd=None):
    result = subprocess.run(["dotnet", tool, work / project / "Specs.dll", "--widths", "32,64", *args],
                            text=True, capture_output=True, timeout=300, cwd=cwd)
    assert result.returncode == code, (args, result.returncode, result.stdout, result.stderr)
    return result.stdout


def checks(project, *args, code=0, cwd=None):
    grouped = {}
    widths = {}
    for check in json.loads(run(project, "--report", "json", *args, code=code, cwd=cwd))["checks"]:
        grouped.setdefault(check["method"], []).append(check)
        widths.setdefault(check["signature"], []).append(check["width"])
    assert all(sorted(pair) == [32, 64] for pair in widths.values()), widths
    return grouped


# Selecting only the caller schedules its dependency separately. The
# comparison must stay skipped, even when the contract discharges the call.
for project, caller, callee in (("determinism", "Caller", "Constant"), ("determinism-fsharp", "useRead", "read")):
    rows = checks(project, "--only", caller, code=1)
    assert all(c["status"] == "skipped" and c["contractStatus"] == "proved" and not c["expectationMet"]
               for c in rows[callee]), rows
    assert all(c["status"] == "proved" and c["dependencies"] for c in rows[caller]), rows

# A contract retry must still check the purity that its caller uses.
rows = checks("determinism", "--only", "ReliesOnWrites", code=1)
assert all(c["contractStatus"] == "refuted" for c in rows["Writes"]), rows
assert all(c["status"] == "dependency_unproved" for c in rows["ReliesOnWrites"]), rows

# A constant return cannot hide the state change from a discarded draw.
rows = checks("determinism", "--only", "ReliesOnDraw", "--require-unconditional", code=1)
assert all(c["status"] == "refuted" and "advances Random.Shared state" in c["message"]
           for c in rows["DiscardDraw"]), rows
assert all(c["status"] == "dependency_unproved" for c in rows["ReliesOnDraw"]), rows

# Both attempts can stop at the same call. Report both verdicts and name the call once.
for c in checks("determinism", "--only", "BothSkipped", code=1)["BothSkipped"]:
    assert c["status"] == c["contractStatus"] == "skipped" and not c["expectationMet"], c
    assert c["message"].count("System.Console::Read") == 1, c

for flags in ((), ("--require-unconditional",)):
    rows = checks("opaque-fsharp", "--only", "sameHash", *flags, code=1 if flags else 0)
    for c in rows["sameHash"]:
        assert c["status"] == "conditional" and c["expectationMet"] == (not flags), c
        assert c["opaqueAssumptions"] == ["Shipping::fingerprint(String)String"], c

    rows = checks("determinism", "--only", "ViaAssumption", *flags, code=1)
    assert all(c["contractStatus"] == "conditional" and c["status"] == "skipped" for c in rows["Nonnegative"]), rows
    for c in rows["ViaAssumption"]:
        assert c["status"] == "conditional" and c["expectationMet"] == (not flags), c
        assert [a["method"] for a in c["assumptions"]] == ["Conditional::Nonnegative(Double,Int32)Int32"], c

# Release F# copies the helper into these specs.
copied = ("copiedSmall", "copiedInline", "copiedFromLibrary", "copiedIntoLet", "copiedSpec", "statedAndCopied",
          "copiedInArgument", "copiedBesideText")
# Each conditional proof and the methods whose Assume it takes on trust.
expected = {
    "assumptions": ({
        "HiddenInput": ["Scores::Trusted(Int32)Int32"], "HiddenByProve": ["Scores::TrustedByProve(Int32)Int32"],
        "Contradiction": ["Scores::Contradictory(Int32)Int32"], "Share": ["Scores::Trusted(Int32)Int32"],
        "Clean": ["Contracts::Clean(Int32)Int32"], "Weighted": ["Contracts::Clean(Int32)Int32"],
        "ThroughTwoContracts": ["Contracts::Clean(Int32)Int32"], "ReliesOnSpec": ["Contracts::Positive(Int32)Boolean"],
    }, {"StatedInput", "StatedInBody", "Established", "EstablishedInLoop", "EstablishedByForAll", "Implied", "ThroughRequires",
        "Owed", "PaidByCaller", "Positive"}, {"TooHigh", "OwedByCaller"}),
    "assumptions-fsharp": ({
        "hiddenInput": ["Scores::trusted(Int32)Int32"], "clean": ["Scores::clean(Int32)Int32"],
        "throughContract": ["Scores::clean(Int32)Int32"],
        "contradiction": ["Scores::contradictory(Int32)Int32"] * 2,
        **{name: [f"Scores::{name}(Int32)Boolean"] for name in copied},
        "copiedInArgument": ["Scores::copiedInArgument(Int32)Boolean"] * 2,
        "unsettledName": ["Scores::unsettledName(Int32)Boolean"],
    }, {"statedInput", "statedByCase", "established", "statedAndEstablished", "statedOverLines", "statedByPipe",
         "statedThroughWrapper"},
        {"tooHigh"}),
}
for project, (conditional, proved, refuted) in expected.items():
    # The flag changes only which results are accepted, never the results.
    for flags, code in ((), 0), (("--require-unconditional",), 1):
        found = checks(project, *flags, code=code)
        assert found.keys() == conditional.keys() | proved | refuted, found.keys()
        for name, group in found.items():
            status = "conditional" if name in conditional else "proved" if name in proved else "refuted"
            for check in group:
                assert check["status"] == status, check
                assert [a["method"] for a in check["assumptions"]] == conditional.get(name, []), check
                assert all(a["kind"] == "assume" and a["source"]["line"] > 0 for a in check["assumptions"]), check
                assert all(a["origin"] == ("inlined" if name in copied else "unknown" if name == "unsettledName" else "written") for a in check["assumptions"]), check
                assert check["expectationMet"] == (not flags or status != "conditional"), check
                assert ("requires an unconditional proof" in check["message"]) == (not check["expectationMet"]), check
                contradictory = [d for d in check["diagnostics"] if d["code"] == "PROVE011"]
                assert len(contradictory) == (name.lower() == "contradiction") and not any(d["isError"] for d in contradictory), check

message, = {a["message"] for c in checks("assumptions", "--only", "HiddenInput")["HiddenInput"] for a in c["assumptions"]}
assert "scores are validated on import" in message, message
output = run("assumptions", "--only", "HiddenInput", "--require-unconditional", "--report", "msbuild", code=1)
assert "error PROVE001: HiddenInput" in output and "requires an unconditional proof" in output, output
assert "proved" in run("assumptions", "--only", "Established", "--require-unconditional")
run("assumptions", "--require-unconditional", "--mutate", code=2)

# Only the exact source that was compiled can tell a copy from a written Assume.
fixture = work / "inlined-assumes"
shutil.rmtree(fixture, ignore_errors=True)
sources = pathlib.Path(__file__).resolve().parents[1]
for path in ("annotations/Prove.fs", "tests/assumptions-library/Library.fs", "tests/assumptions-library/Library.fsproj",
             "tests/assumptions-fsharp/Specs.fs", "tests/assumptions-fsharp/Specs.fsproj"):
    (fixture / path).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(sources / path, fixture / path)
root = fixture.resolve()
subprocess.run(["dotnet", "build", root / "tests/assumptions-fsharp", "-c", "Release", "-o", root / "out", "-v:q", "-nologo",
                f"-p:PathMap={root}=/_"], check=True, stdout=subprocess.DEVNULL)


def origins(*args, code=0):
    # This checkout holds the same source, so search from the copy instead.
    found = checks("inlined-assumes/out", *args, code=code, cwd=root)
    return {name: {a["origin"] for c in group for a in c["assumptions"]} for name, group in found.items()}


# A mapped path is found above the assembly.
mapped = origins()
assert mapped["copiedSmall"] == {"inlined"} and mapped["statedInput"] == set(), mapped
source = root / "tests/assumptions-fsharp/Specs.fs"
original = source.read_text()
source.write_text(original + "// edited since the build\n")
assert origins("--only", "copiedSmall") == {"copiedSmall": {"unknown"}}
source.unlink()
missing = origins("--require-unconditional", code=1)
assert missing["copiedSmall"] == missing["statedInput"] == {"unknown"} and missing["hiddenInput"] == {"written"}, missing
# A copied precondition belongs to the helper as well. With the source its
# caller must establish it. Without a PDB the proof depends on it.
bare = work / "inlined-contracts-bare"
shutil.rmtree(bare, ignore_errors=True)
shutil.copytree(work / "inlined-contracts-fsharp", bare, ignore=shutil.ignore_patterns("*.pdb"))
known = checks("inlined-contracts-fsharp", code=1)
unknown = checks("inlined-contracts-bare", "--require-unconditional", code=1, cwd=bare)
# With source, copiedPlain has no contract of its own and only runs with
# --check-callers. Without a PDB its Requires has an unknown origin, so the
# ordinary run includes the method and must disclose the assumption.
assert "copiedPlain" not in known and unknown.keys() == known.keys() | {"copiedPlain"}
# The write in a Requires violates the borrow even without source locations.
# Only this method should make the ordinary run fail.
for report in (known, unknown):
    for check in report.pop("badClause"):
        assert check["status"] == "error" and not check["expectationMet"], check
        assert "[Ownership] write through a shared borrow" in check["message"] and not check["assumptions"], check
    for check in report.pop("wrongLimit"):
        assert check["status"] == "refuted" and check["expectationMet"], check
        assert "breaks its Ensures" in check["message"] and not check["assumptions"], check
for check in unknown["copiedPlain"]:
    assert check["status"] == "conditional" and not check["expectationMet"], check
    assumption, = check["assumptions"]
    assert (assumption["kind"], assumption["origin"]) == ("requires", "unknown"), check
for name, group in known.items():
    for check in group:
        # The source can't always settle whose clause it is.
        unsettled = name.startswith("unsettled")
        skipped = name in {"sharedEnsures", "countedVerdict", "capturedCount", "oldSingleton", "keptOnOnePath"}
        refuted = name in {"wrongVerdict", "wrongSmallVerdict", "wrongCheckedTwice"} or (name.startswith("copied") and name != "copiedEnsures")
        assert check["status"] == ("conditional" if unsettled else "skipped" if skipped else
                                   "refuted" if refuted else "proved"), check
        assert check["expectationMet"] and [a["origin"] for a in check["assumptions"]] == ["unknown"] * unsettled, check
    for check in unknown[name]:
        if name.startswith("copied"):
            assert check["status"] != "proved" and not check["expectationMet"], check
        assert {(a["kind"], a["origin"]) for a in check["assumptions"]} <= {("assume" if "Assum" in name else "requires", "unknown")}, check
        assert (check["status"] == "conditional") == bool(check["assumptions"]), check
for name in ("copiedRequires", "copiedGuard", "copiedEndBlock", "copiedIntoNoThrow", "copiedIntoContract", "ownRequires", "ownGuard"):
    assert all(c["status"] == "conditional" for c in unknown[name]), unknown[name]

# A missing namespace must be visible even when only the caller runs.
caller = checks("trusted-contracts", "--only", "Caller")
assert caller.keys() == {"Caller"}, caller
for row in caller["Caller"]:
    warning, = row["diagnostics"]
    assert warning["code"] == "PROVE012" and "Shop.Orders.Client::Send" in warning["message"], row
    assert not row["assumptions"] and not row["dependencies"], row

# Every caller names the trusted contract. The contract's own proof shows only
# that it is possible, so that stays proved.
trusted = checks("trusted-contracts")
strict = checks("trusted-contracts", "--require-unconditional", code=1)
for project, names, owner in (
    ("trusted-contracts", ("Receipt", "Invoice", "StoredPrice", "Read"), "Prices"),
    ("trusted-contracts-fsharp", ("receipt", "invoice", "storedPrice", "read"), "Orders/Prices"),
):
    caller, implementation, model, target = names
    rows = checks(project, "--only", caller)
    assert rows.keys() == {caller, implementation, model}, rows
    for row in rows[caller] + rows[implementation]:
        fact, = row["assumptions"]
        assert row["status"] == "conditional" and fact["kind"] == "trustedContract", row
        assert fact["contract"] == f"{owner}::{model}(Int32)Int32", row
        assert fact["method"] == f"{owner}::{target}(Int32)Int32", row
    assert all(row["status"] == "proved" for row in rows[model]), rows
    run(project, "--only", caller, "--require-unconditional", code=1)
for spec in ("configuredRead", "configuredRetry", "dynamicRead", "dynamicSend", "dynamicPair", "readOrThrow", "sendOrThrow",
             "thirdAttempt", "stopOnSuccess", "exhausted"):
    for row in checks("trusted-contracts-fsharp", "--only", spec, "--require-unconditional", code=1)[spec]:
        fact, = row["assumptions"]
        assert row["status"] == "conditional" and not row["expectationMet"] and fact["kind"] == "callSetup", row
for spec, count in (("readBySign", 2), ("sendByChunk", 3), ("retryTwoChunks", 2)):
    for row in checks("trusted-contracts-fsharp", "--only", spec, "--require-unconditional", code=1)[spec]:
        assert row["status"] == "conditional" and not row["expectationMet"], row
        assert [a["kind"] for a in row["assumptions"]] == ["callSetup"] * count, row
# A caller must inherit both state transitions even when selected in isolation.
receipt = checks("trusted-contracts", "--only", "ReceiptMatches")
assert receipt.keys() == {"ReceiptMatches", "RoundTrip", "StorePrice", "ReadPrice"}, receipt
for row in receipt["ReceiptMatches"] + receipt["RoundTrip"]:
    assert row["status"] == "conditional", row
    assert {a["contract"] for a in row["assumptions"]} == {
        "Ledger::StorePrice(Int32,Int32)Void", "Ledger::ReadPrice(Int32)Int32"}, row
run("trusted-contracts", "--only", "ReceiptMatches", "--require-unconditional", code=1)
run("trusted-contracts-fsharp", "--only", "disconnects", "--require-unconditional", code=1)
for project, spec, model in (("trusted-contracts", "RetryOnTimeout", "Streaming::FirstTimeout"),
                             ("trusted-contracts-fsharp", "retryOnTimeout", "Orders/Streaming::firstTimeout")):
    for row in checks(project, "--only", spec, "--require-unconditional", code=1)[spec]:
        fact, = row["assumptions"]
        assert row["status"] == "conditional" and not row["expectationMet"], row
        assert fact["kind"] == "trustedContract" and fact["contract"].split("(")[0] == model, row

for name, witness in (("FirstDraw", "First"), ("LastDraw", "Last")):
    selected = checks("trusted-contracts", "--only", name, "--jobs", "4")
    assert selected.keys() == {name, witness}, selected
    for row in selected[name] + trusted[name]:
        fact, = row["assumptions"]
        assert row["status"] == "conditional" and fact["contract"] == f"Scenarios::{witness}(Int32)Int32", row
        assert fact["method"] == "Scoring::Pick(Int32)Int32", row
allowed = ("--require-unconditional", "--allow-assumption", "Trusted::Pick")
for c in checks("trusted-contracts", "--only", "ThroughContract", *allowed)["ThroughContract"]:
    assert c["status"] == "conditional" and c["expectationMet"] and c["assumptions"], c
run("trusted-contracts", "--only", "InRange", *allowed, code=1)
run("trusted-contracts", "--only", "InRange", *allowed, "--allow-assumption", "Trusted::Score")
run("assumptions", "--only", "HiddenInput", *allowed, "--allow-assumption", "Scores::Trusted", code=1)
run("trusted-contracts", "--allow-assumption", "Trusted::Pick", code=2)
run("trusted-contracts", "--require-unconditional", "--allow-assumption", "Pick", code=2)
unused = subprocess.run(["dotnet", tool, work / "trusted-contracts/Specs.dll", "--only", "Score",
                         *allowed, "--report", "json"], capture_output=True, text=True, check=True)
assert "no check used --allow-assumption Trusted::Pick" in unused.stderr and json.loads(unused.stdout)["expectationsMet"]
contracts = {"Score", "Pick", "Rate", "Code", "Leaky", "Processors", "Valid"}
unconditional = {
    "RequirePositive", "Guarded", "Original", "Charge", "Checkout", "Record", "Save", "Checked", "CheckedRead", "Recheck", "Unused", ".ctor", "Every",
    "YieldBetweenAttempts", "ZeroAttempts", "CountsSends", "ReplacesBatch", "RequiredChild", "Dispatch", "DispatchOverride", "UnobservedAwait", "PaymentInBody",
    "SendPair", "SendStream", "OptionalSend",
    "StreamChunks", "SendChunks", "ConditionalChunks", "InterruptedSequence",
    "CorrectPayment", "MatchingRetries", "SeparateTuples", "BeforeCharge", "AuditSnapshot", "ChosenAmount",
    "Close", "CloseEmpty", "CloseEmptyLoop", "OneLeft", "ReplaceAndEnqueue", "ReplaceInLoop",
}
assert unconditional <= trusted.keys(), unconditional - trusted.keys()
uses = {"InRange": "Score", "RatesAgree": "Rate", "CodeHasTwoLetters": "Code", "Framework": "Processors", "PickSafely": "Pick",
        "Discount": "Pick", "ThroughContract": "Pick", "InLoop": "Pick", "EmptyCustomer": "Score", "TooStrong": "Pick",
        "PlaceholderStaysPrivate": "Leaky"}
for name, group in trusted.items():
    for check in group:
        assert check["expectationMet"], check
        found = [a for a in check["assumptions"] if a["kind"] == "trustedContract"]
        if name in contracts or name in ("Disconnect", "UnusedPick", "StoredPrice", "Unavailable", "ChargeModel",
                                         "One", "Different", "Nonzero", "ZeroWhenAllowed", "UnreachablePick") or check["signature"] in (
                "Scenarios::First(Int32)Int32", "Scenarios::Last(Int32)Int32"):
            assert check["status"] == "proved" and not found and "is not checked" in check["message"], check
        elif check["signature"].startswith("Alternatives::"):
            if name in ("MixedSequence", "InfeasibleRule"):
                assert check["status"] == "skipped", check
            else:
                conditional = name in ("AudioRules", "Reordered", "BySign", "BothFlags", "AsyncVariants")
                assert check["status"] == ("conditional" if conditional else "refuted"), check
                count = 3 if name == "AudioRules" else 2
                assert [a["kind"] for a in check["assumptions"]] == ["callSetup"] * count, check
        elif check["signature"].startswith("ConditionalThrows::") and name != "RequirePositive":
            if name in ("MissingReturn", "DetachedCondition", "ShadowException", "BadCondition", "ConditionAssumption"):
                assert check["status"] == "skipped", check
            else:
                conditional = name in ("ReadOrThrow", "Reuse", "AllowedResult", "MixedTypes", "SendOrRetry", "ChoiceOfValue")
                assert check["status"] == ("conditional" if conditional else "refuted"), check
                assert [a["kind"] for a in check["assumptions"]] == ["callSetup"], check
        elif check["signature"].startswith("DynamicReturns::") and name != "Guarded":
            if name in ("WrongFactoryArity", "WrongParameter", "WrongResult", "DiscardInput", "WriteCapture"):
                assert check["status"] == "skipped", check
            else:
                refuted = name in ("DifferentCalls", "OutsideRange", "InvalidRequest")
                assert check["status"] == ("refuted" if refuted else "conditional"), check
                assert [a["kind"] for a in check["assumptions"]] == ["callSetup"], check
        elif check["signature"].startswith("RetryStatus::"):
            assert check["status"] == ("refuted" if name == "StaleAfterRetry" else "conditional"), check
            assert [a["kind"] for a in check["assumptions"]] == ["callSetup"], check
        elif check["signature"].startswith("AsyncRetries::"):
            if name == "RetryModel":
                assert check["status"] == "proved" and not found and "model from empty state" in check["message"], check
            elif name in ("OpenLimit", "Induction"):
                assert check["status"] == "skipped", check
            elif name == "StateAcrossAttempts":
                assert check["status"] == "conditional" and len(found) == 1, check
            else:
                refuted = name in ("FourthAttempt", "ChangedChunk", "DuplicateAfterSuccess")
                assert check["status"] == ("refuted" if refuted else "conditional"), check
                assert [a["kind"] for a in check["assumptions"]] == ["callSetup"], check
        elif check["signature"].startswith("AsyncSetups::"):
            if name == "ModelSend":
                assert check["status"] == "proved" and not found and "model from empty state" in check["message"], check
            elif name in ("LocalException", "DuplicateSetup"):
                assert check["status"] == "skipped", check
            else:
                assert check["status"] == ("refuted" if name in ("WrongChoice", "NestedLoop") else "conditional"), check
                kinds = sorted(a["kind"] for a in check["assumptions"])
                assert kinds == (["callSetup", "trustedContract"] if name == "MixedClient" else ["callSetup"]), check
        elif check["signature"].startswith("SetupContracts::") and name != "CheckedRead":
            if name in ("ConditionalMatcher", "ConditionalResponse", "ConditionalPattern"):
                assert check["status"] == "skipped", check
            else:
                conditional = name in ("ValidRead", "PredicateRetry", "ProtectedReturn")
                assert check["status"] == ("conditional" if conditional else "refuted"), check
                assert [a["kind"] for a in check["assumptions"]] == ["callSetup"], check
        elif check["signature"].startswith("SpeechClient::") and name in ("Save", "Load", "Timeout", "Accept", "PositiveKey"):
            assert check["status"] == "proved" and not found and "model from empty state" in check["message"], check
        elif name in ("ResumeRead", "Rethrow", "ProtectedPrecondition"):
            assert check["status"] == ("conditional" if name == "ResumeRead" else "refuted"), check
            assert len(found) == (1 if name == "Rethrow" else 2), check
        elif check["signature"].startswith("SpeechClient::") and name in (
                "Captured", "StreamAudio", "Larger", "Impossible", "TooSpecific", "Missing", "Extra", "BadChunk",
                "SyncRetry", "FlushSession", "Partial", "OutOfOrder", "BooleanSetup", "IndependentResults"):
            assert check["status"] == ("conditional" if name in ("Captured", "StreamAudio", "Larger", "SyncRetry", "FlushSession", "BooleanSetup") else "refuted"), check
            assert [a["kind"] for a in check["assumptions"]] == ["callSetup"], check
        elif name in ("StorePrice", "ReadPrice", "Store", "PositiveOnly", "EmptyRead", "NextChunk",
                      "AsyncStep", "NextIndex", "ClauseStep", "FirstTimeout", "MayCancel", "RetryOnce",
                      "CancelSend", "ReadTimeout", "GuardedSend", "StopStream"):
            assert check["status"] == "proved" and not found and "model from empty state" in check["message"], check
        elif check["signature"].startswith("Streaming::") and name in (
                "RetryOnTimeout", "CancelOrSend", "WrongRetry", "MissedCancellation", "UncaughtTimeout",
                "InvalidAttempt", "FinishAfterCancel"):
            assert check["status"] == ("conditional" if name in ("RetryOnTimeout", "CancelOrSend") else "refuted"), check
            assert len(found) == 1 and found[0]["contract"].startswith("Streaming::"), check
        elif name == "RepeatableCursor":
            assert check["status"] == "skipped" and check["contractStatus"] == "conditional", check
            assert [a["contract"] for a in found] == ["EffectChecks::NextIndex(Int32)Int32"], check
        elif name in ("RoundTrip", "ReceiptMatches", "SeparateKeys"):
            assert check["status"] == "conditional" and len(found) == 2, check
        elif name in ("Disconnects", "Empty", "FirstDraw", "LastDraw", "Scoped", "Invoice", "Receipt", "ShouldRetry"):
            assert check["status"] == "conditional" and len(found) == 1, check
        elif name == "Interrupted":
            assert check["status"] == "conditional" and len(found) == 1, check
            assert found[0]["contract"] == "Speech::Disconnect(Int32)Int32", check
        elif name in ("WitnessOnly", "WitnessSequence", "ChargeThroughHelper", "OnlyTargetCounts"):
            assert [a["contract"] for a in found] == ["ObservedContract::ChargeModel(Int32)Int32"], check
            assert check["status"] == ("refuted" if name.startswith("Witness") else "conditional"), check
        elif name in ("DefaultDraw", "CheckedDraw"):
            assert [a["contract"] for a in found] == ["Trusted::Pick(Int32)Int32"], check
            assert check["status"] == ("refuted" if name == "DefaultDraw" else "conditional"), check
        elif name in uses:
            assert [a["contract"].split("(")[0] for a in found] == ["Trusted::" + uses[name]] and found[0]["source"]["line"] > 0, check
            assert check["status"] == ("refuted" if name in ("EmptyCustomer", "TooStrong", "PlaceholderStaysPrivate") else "conditional"), check
        elif name in ("Read", "Echo", "Load", "Send", "Fetch", "Allow", "ConfirmContract"):
            assert check["status"] == "proved" and not found and "is not checked" in check["message"], check
        elif name in ("Reads", "Closed", "ClosedTask", "Snapshot", "ReadResult", "TrustedResult", "TrustedValue", "AlwaysSent", "CanSend"):
            assert check["status"] == "conditional" and found, check
            assert all(a["method"].startswith("Client::") for a in found), check
            if name == "CanSend":
                assert "[Send]" in check["witness"], check
        elif name in ("Caller", "QuoteCaller", "OtherSendOverload", "FailedCaller", "AwaitCompleted"):
            expected_status = "refuted" if name == "FailedCaller" else "proved"
            assert check["status"] == expected_status and not found, check
            assert [d["code"] for d in check["diagnostics"]] == ([] if name == "OtherSendOverload" else ["PROVE012"]), check
        elif name in unconditional:
            assert check["status"] == "proved" and not check["assumptions"], check
        elif name == "RecheckAfterInsert" or check["signature"].startswith("Depot::Next("):
            assert check["status"] == "conditional", check
            assumption, = check["assumptions"]
            call = "set_Item" if name == "RecheckAfterInsert" else "Dequeue"
            assert assumption["kind"] == "normalReturn" and assumption["source"]["line"] > 0, check
            assert assumption["message"].endswith(f"::{call} returns normally"), check
        elif name == "Next":
            assert check["status"] == "conditional" and not found, check
        else:
            assert check["status"] in ("refuted", "skipped", "dependency_unproved"), check
        same, = (c for c in strict[name] if (c["signature"], c["width"]) == (check["signature"], check["width"]))
        if name in unconditional:
            assert same["status"] == "proved" and not same["assumptions"], same
        assert same["expectationMet"] == (check["status"] != "conditional"), same
# A placeholder's body is no evidence about the real method.
suggested = run("trusted-contracts", "--suggest")
assert not any("Suggestions for Trusted::" + name + "(" in suggested for name in contracts), suggested
assert "Trusted::Leaky" not in run("trusted-contracts", "--mutate", code=1)

print("ok   unverified assumptions, their propagation and --require-unconditional")
