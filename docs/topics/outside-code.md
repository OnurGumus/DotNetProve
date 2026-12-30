# Check code that depends on something unproved

Most programs call something the prover can't read, such as a remote service,
native code or a large library. You can still check your own code around it, by
stating what you expect from the other side. The proof is then only as good as
that statement, so it matters how you make it and where it shows up in a report.

| What you have | What to use |
| --- | --- |
| A condition that already holds when the code runs | [`Prove.Assume`](assumptions.md), and how to spot one hidden in a helper |
| One method the prover can't read | [A trusted contract](trusted-contracts.md) that says what it needs and returns |
| A reviewed external contract used by many callers | [Assembly attributes or a shared JSON policy](assumptions.md#approve-external-contracts) |
| A whole library | [A proof shim](shims.md), a small model that stands in for it |

A proof that relies on a hidden assumption, a trusted contract or a shim is
reported as [`conditional`](../concepts/proof-results.md#read-each-check). Use
`--require-unconditional` to fail a build on those. Use `--require-trusted` when CI
permits reviewed assumptions and must reject all others.
