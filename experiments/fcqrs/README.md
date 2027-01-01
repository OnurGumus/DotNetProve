# What does a document workflow proof miss?

A caller retries a successful publication. The document stays published whether
the aggregate replies with the previous result or asks to store a second
completion event. A rule about the document's phase alone cannot distinguish
those outcomes.

## Check the compiled functions directly

[Slug.fs](aggregate/Slug.fs) and [Documents.fs](aggregate/Documents.fs)
use `Aggregate` to bind local wrappers to the sample's actual initializer,
decision and fold. Build a trusted FCQRS checkout first. From the
DotNetProve root, run the following with the host Z3 available.

```sh
fcqrs="$HOME/Repos/FCQRS"
dotnet build "$fcqrs/samples/getting-started-fsharp" -c Release
dotnet build src/DotNetProve -c Release
dotnet build experiments/fcqrs/aggregate -c Release -p:FCQRSRoot="$fcqrs"
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll \
    experiments/fcqrs/aggregate/bin/Release/net10.0/Specs.dll \
    --widths 32,64 --require-unconditional
```

Check for four proved rules at each width.

- `firstWrite` checks who can take a slug, the response to another document
  and the reply to a retry by its owner.
- `neutral` checks that folding a deferred response preserves the slug state.
- `valid` checks that publication progress requires a document.
- `completion` checks that a matching completion while waiting requests a
  write and records the supplied result. It also forbids completion writes
  in all other cases.

These rules use symbolic payloads across finite histories. The wrappers
read only the payload fields of the envelopes. No actor, database or saga
runs. The separate experiment below deliberately limits the command values
so that it can extract a graph and compare faulty implementations.

## Reproduce the graph experiment

Use a trusted FCQRS checkout. This run used commit `abf07a6`. From the
DotNetProve root, with the .NET 11 SDK, Python 3 and the bundled Z3 available, run

```sh
dotnet build ../FCQRS/samples/getting-started-fsharp -c Release
python3 experiments/fcqrs/run.py ../FCQRS
```

The runner builds this checkout's prover. It copies the sample's `Document.fs`
into temporary directories and uses FCQRS's `TestEnvelope` to call `decide`
and `fold`. It starts no actors and connects to no database. The source
replacements and expected rule names are specific to this sample revision.

## Results

[Extract.fsx](Extract.fsx) explores 15 reachable document states and 13 concrete
commands, including blank input, edits and two different slugs. It checks all
195 combinations per variant. It checks that deferred replies preserve the
document state and that content stays frozen once publication starts.

The extractor merges states into eight phases only after checking that the next
phase and the decision to persist a completion agree for every command in the
set. DotNetProve suggests 29 rules on the original phase graph starting at
`Missing`. The runner compiles those same rules for every variant. One additional
rule checks that only a document waiting for a slug can request a completion
write. Both 32-bit and 64-bit checks gave the same results.

| Temporary input | Phase rules proved | Additional write rule |
| --- | ---: | --- |
| Original sample | 29/29 | Proved |
| Removed the slug comparison when finishing | 21/29 | Proved |
| Persisted the repeated completion | 29/29 | Refuted |

The runner replays one counterexample per fault through both versions of the
sample functions.

* `CreateFirst → PublishB → FinishA` leaves the original waiting for B. The
  first change lets A finish instead. This violates both the required prior
  command and the allowed predecessor phase for A.
* `CreateFirst → PublishA → FinishA → FinishA` ends in `PublishedA` either way.
  The original returns `DeferEvent` on the retry. The second change returns
  `PersistEvent` again.

These are deliberately introduced faults. The proofs cover all finite histories
of the generated tables. The link to FCQRS is an executable exploration with
fixed input values and test envelopes. The experiment leaves arbitrary strings,
other metadata, saga delivery and actual journal behavior outside the proof.
