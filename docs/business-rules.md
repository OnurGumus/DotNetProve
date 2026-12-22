# Checking business rules

Can a reviewer approve their own expense after a colleague reopens it?
Checking the current user's role answers only part of the question. The
workflow must also remember who submitted the expense.

| What do you want to know? | Where to start |
| --- | --- |
| Can two policies apply, or can a request fall through? | [Decision tables](specs.md#checking-decision-tables) check coverage, overlap and reachable rows. Return a Boolean comparing the actual answer to policy to check the outcome too. |
| Which rules does the implementation enforce today? | [Discover invariants](specs.md#discovering-business-invariants) on the transition method. Review the starting state, proposed rules and witnesses. |
| Can any sequence violate a stated policy? | [StateMachine](proofs.md#order-state-machines) checks a state, a transition or whether a command has occurred. |
| Can a retry replace the owner or lose track of the balance? | Check [identity preservation and balance equations](proofs.md#identity-retries-and-balances). Verify that a retry keeps the original ID even if other users remain distinct. |
| Can each payment be checked against its own limit? | [Compare state fields](proofs.md#comparing-fields-and-nested-payloads) including amounts in nested records. Check whether a missing payment is allowed. |
| Does induction consider a state the workflow can never reach? | Check the [automatically proved bounds](proofs.md#automatic-bounds-for-workflow-states). If the check still reports a hypothetical predecessor, supply a [checked state predicate](proofs.md#strengthening-a-workflow-with-a-checked-invariant) with `[Invariant]`. |
| Does approval require a particular role or a different person? | Use [command payloads](proofs.md#commands-with-payloads) for roles and [symbolic identities](proofs.md#symbolic-identities) for arbitrary `uint64` users. |
| Can retrying a command cause a second write? | [Track the decision to persist](proofs.md#retries-and-persisted-events). Identical final states can hide duplicate events. |

## Try the expense workflow

From the repository root, use a [matching prover and annotations](cli.md#run-from-source)
with Z3 available. The [F# example](../tests/histories-identities/Orders.fs)
includes a correct transition and a deliberately broken one.

```sh
dotnet build tests/histories-identities -c Release
specs=tests/histories-identities/bin/Release/net10.0/Specs.dll
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 \
  --suggest --only apply --suggest-initial initial --suggest-specs --suggest-budget 15000
```

Look for `When Status = Approved, Requester <> Approver.` Discovery describes
what `apply` does today. The spec `separation` checks that approved expenses
have different requester and approver IDs. If reopening an expense replaced
the requester, the original requester could approve it and still pass that
comparison. The spec `preservesRequester` checks that the requester ID
stays the same after submission. Verify both specs without discovery.

```sh
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 --only separation
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 --only preservesRequester
```

Both specs should report `proved (all finite histories)` for `apply`.
Now run `selfApproval`. It checks the function named `broken` in the same
file. Expect exit code 1.

```sh
dotnet run -c Release --project src/DotNetProve -- "$specs" --widths 32,64 --only selfApproval
```

```text
Submit(UserA) → Reject(UserB) → Reopen(UserC) → Approve(UserA)
```

The faulty transition compares the approver with the person who reopened
the expense. User A can approve their own request because A differs from C.
The report assigns concrete IDs to these labels within each history.
For a C# example, try the [cancelled order that ships without payment](examples.md#order-histories).

## Using an agent

The [dotnet-prove skill](../skills/dotnet-prove/SKILL.md) explains how to
choose and interpret a check. The connected MCP server and the local CLI
can use different prover builds. Check the tools the server actually exposes.

* Call [`discover_rules`](mcp.md#discover-and-verify-a-workflow) with the
  transition name `apply`, the initializer `initial` and `"widths":[32,64]`.
  Read the initial state and review the proposed rules and witnesses.
* For a trusted project with existing specs, use `prove_project`.
  With this repository as the server root, try
  `{"project":"tests/histories-identities/Specs.fsproj","method":"separation","widths":[32,64]}`.
* Use `prove_temporary` for a standalone check against a trusted public API.
  A state machine looks up its transition in the spec's own type or module.
  An external temporary spec cannot select a different module's step by name.
* If a server lacks discovery or width options, use the CLI commands above.
  For “No spec named”, check the project, exact case, annotations and build.
  Retry with the checkout CLI before deciding whether the rule holds.
* Check that every requested method and width has a verdict. An empty list,
  a skip or an unknown result leaves the question open. A counterexample
  can satisfy a test's expected failure. Read each status even when
  `expectationsMet` is true.

## Radio playlists and a bounded queue

The [radio example](../tests/radio/Radio.fs) checks how a station picks
songs. A song is too late if its airtime is at or before the last song's
airtime. For a later slot, a new code is a fresh pick. A code already in
the catalog means either a repeat or a title mismatch. The spec
`selection` checks each outcome of `classify` against the clock and catalog.
`repeatPlay` also uses an [opaque helper](support.md#opaque-deterministic-helpers).

The [rotation variant](../tests/radio/Rotation.fs) checks the catalog
first. Its [eight rules](../tests/radio/RotationChecks.fs) compare
fieldless union cases with `=` and `<>` and check the same properties by
pattern matching. The station treats a missing title as empty text.
`nonNullTitle` proves that the input to the fingerprint helper is non-null.
The rules for unlisted codes use `Prove.Assume` and
need no assumption about the fingerprint.

`Station.advance` keeps the catalog and a `Song list` together.
It calls `classify` before queuing a fresh pick and recording its title.
`updatesCatalog` checks the new entry. On `Play` it checks that the queue
shrinks by one and `LastAired` takes the first song's airtime.
The deliberately false `neverPlays` rule gives a two-command history
ending in `Play`.

Build the example and select individual checks. The project includes
deliberately false rules and an unreachable target, so running every check
together returns exit code 1.

```sh
dotnet build tests/radio -c Release
radio=tests/radio/bin/Release/net10.0/Radio.dll
dotnet run -c Release --project src/DotNetProve -- "$radio" --only selection
dotnet run -c Release --project src/DotNetProve -- "$radio" --only updatesCatalog
dotnet run -c Release --project src/DotNetProve -- "$radio" --only fifo
dotnet run -c Release --project src/DotNetProve -- "$radio" --only lockedPlaylist --report json
dotnet run -c Release --project src/DotNetProve -- "$radio" --only step --mutate --report json
```

The smaller `Playlist` example carries an `int64 list` and a lock flag.
The transition queues a track only while the playlist is unlocked and
below capacity. Playback removes the first track even after locking. Declare
the bound with a checked invariant on each rule that uses it.

```fsharp no-check reason="Excerpt compiled and proved in tests/radio/Radio.fs by tests/mcp.py"
let capacity state = state.Tracks.Length <= 2

[<StateMachine(nameof step, nameof initial); Invariant(nameof capacity)>]
let playsOne before command after =
    match command, before.Tracks with
    | Play, _ :: rest -> after.Tracks.Length = rest.Length
    | _ -> true
```

The prover checks the bound at initialization and after every step.
Removing the length guard lets a third track break the invariant.
The `fifo` rule checks which track becomes the head and where a new
track lands. With capacity two, only an empty playlist or a single track
can accept another cue. The rule checks the exact length and track IDs
for both cases and preserves the order when the playlist is full.
`lockBlocksCue` checks that a locked playlist keeps every queued track.
The bound limits queue size. Histories can have arbitrarily many commands.

### Finding a reachable state

Use a pure state predicate with `[Reachable]` in C# or F#. Give the
transition and start the same names as in a state invariant.

```fsharp no-check reason="Excerpt compiled and proved in tests/radio/Radio.fs by tests/mcp.py"
[<Reachable(nameof step, nameof initial); Invariant(nameof capacity)>]
let lockedPlaylist state = state.Locked && not state.Tracks.IsEmpty
```

A `reachable` result includes a witness such as `[Cue(0), Lock]`.
The initial state counts, so `emptyAtStart` has witness `[]`.
An `unreachable` result requires a complete exclusion proof. The
`overCapacity` target gives this result and fails the expectation that a
witness exists. When induction is inconclusive, the prover searches up to
six commands from the initializer. A search that finds nothing leaves
the question open. A transition error or a broken invariant is a separate
failure and cannot serve as a witness.
Check `[Throws]` and `[MustThrow]` on separate methods. An invariant must
hold initially and after every step, even when it names the goal predicate.
If the goal holds after one command and an invariant fails after two,
the prover reports the two-command failure. It publishes a witness only
once it has verified that transitions and the goal predicate run safely
and all attached invariants hold across all histories, even for an empty
witness. If induction needs a
bound such as `capacity`, supply it as a checked invariant.

With [opaque helpers](support.md#opaque-deterministic-helpers), a conditional
witness requires the same commands to work for every allowed helper
interpretation. For F# `Choice` commands, the history also fixes which
commands reuse an earlier instance. Two commands with identical payloads
can still be distinct. Different branches can return different states as
long as all those states satisfy the goal. If a candidate depends on one
chosen result, the prover tries other inputs at the same history length
before searching longer histories through six commands. For example,
`Dial(0)` may depend on the helper while `Dial(1)` always succeeds.
The search allows up to three extra candidate queries per history length.
Without a confirmed witness, reachability stays unresolved. The prover checks safety
independently, so an exception on a later command still refutes the check.
The prover skips approximate operations such as
`IndexOf` on a span of unknown length
or more than 64 elements. It also skips `List.filter` when the predicate
reads record fields and the number of matches is approximate.

### Checking a projection against the real step

Suppose a smaller model keeps only queue length and lock status. Check the
initial states with `correspondingSeeds` and every real transition with
`corresponds`. Define the projection and equality independently of both
transitions. Map the command too if the model has a different command type.

```fsharp no-check reason="Excerpt compiled and proved in tests/radio/Radio.fs by tests/mcp.py"
let project state = { Count = List.length state.Tracks; IsLocked = state.Locked }

let agrees left right = left.Count = right.Count && left.IsLocked = right.IsLocked

[<Prove>]
let correspondingSeeds () = agrees (project (initial ())) (emptyModel ())

[<StateMachine(nameof step, nameof initial); Invariant(nameof capacity)>]
let corresponds before command after =
    agrees (project after) (modelStep (project before) command)
```

Here `after` comes from the actual pure `step`. Together these checks
establish that the model tracks the projected state throughout every
finite history. The model's `boundedModel` rule applies to that count.
It says nothing about item order, persistence, task scheduling or whether
a mutable service actually calls this step. Check those obligations separately.
The faulty `wrongModel` ignores the lock and predicts one queued item after
`[Lock, Cue(0)]`, while the real queue stays empty. Use
`EquivalentTo` for matching supported scalar signatures. A Boolean
transition rule lets the two state types differ.
