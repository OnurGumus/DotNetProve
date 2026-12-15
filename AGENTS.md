# DotNetProve

When writing C# or F# proofs, discovering business rules, investigating a
counterexample, or checking a claim about every allowed input, command
history or concurrent schedule, follow [the dotnet-prove skill](skills/dotnet-prove/SKILL.md).
For [decision tables and workflows](docs/business-rules.md), check that the
selected tool recognizes the spec. A missing MCP result leaves the claim open.
For [races and deadlocks](docs/concurrency.md), check the worker count,
shared state and failing schedule, including awaits and resumptions.
Use the prover built from this checkout when testing changes to it.

When adding or changing a user-facing proof feature, review the
[skill maintenance checklist](CONTRIBUTING.md#maintaining-the-agent-skill)
in the same change.
