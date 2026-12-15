# DotNetProve

When writing C# or F# proofs, investigating a counterexample, or checking a
claim about every allowed input or concurrent schedule, follow [the dotnet-prove skill](skills/dotnet-prove/SKILL.md).
For [races and deadlocks](docs/concurrency.md), check the worker count,
shared state and failing schedule, including awaits and resumptions.
Use the prover built from this checkout when testing changes to it.

When adding or changing a user-facing proof feature, review the
[skill maintenance checklist](CONTRIBUTING.md#maintaining-the-agent-skill)
in the same change.
