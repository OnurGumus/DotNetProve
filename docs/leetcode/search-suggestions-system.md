# 1268. Search Suggestions System

**Proved at 32 and 64 bits** · [Level 4 · Structures and histories](learning-path.md#level-4) · [Problem](https://leetcode.com/problems/search-suggestions-system/)

Four products beginning with `a` compete for three slots. The alphabetically first three must appear.

[C# solution](../../examples/algorithms/SearchSuggestions/Solution.cs) · [C# proof](../../examples/algorithms/SearchSuggestions/Proof.cs) · [F# solution](../../examples/algorithms/SearchSuggestions/Solution.fs) · [F# proof](../../examples/algorithms/SearchSuggestions/Proof.fs) · [Runtime tests](../../examples/algorithms/SearchSuggestions/Program.cs)

- **Inputs** — 1–1,000 non-null products and a search word of 1–1,000 characters. Duplicate and empty products are allowed too.
- **Checked by** `PrefixResults` — For each typed prefix the row contains up to the first three matching products in ordinal order.
- **Model** — A reference query sorts, filters by prefix and takes three. The proof relies on ordinal string comparison and array copying.
- **Limit** — Case folding, locale-aware sorting and ranking by popularity would give different suggestions.
- **Mutation** — Cap the slice at two. A third matching product disappears.

<!-- paired source -->

## How the proof works

`PrefixResults` calls the public method and checks the number of rows and
the contents of an arbitrary row. For a prefix of length `depth`, the
reference query sorts the original products in ordinal order, keeps
strings starting with that prefix and takes the first three. The spec
allows 1 to 1,000 non-null products and 1 to 1,000 UTF-16 code units in
the search word. Duplicate products and empty product names are allowed.

The solution sorts a copy. Products sharing a prefix form a contiguous
[ordinal range](../reference/text-and-numbers.md#ordinal-prefix-queries).
The prover checks that the two scans discard exactly the nonmatches,
including names that ended at the previous character. When no match
remains, later rows stay empty. Each iteration copies at most three
entries into the result and retains the full range for the next scan.

For example, with `["ma", "mb", "mc", "md"]` the first row for `"md"` ends
at `"mc"`. The second row contains `"md"`, which would be lost if the limit
were applied to the next search range.

## Check the example

From the [repository root](index.md#run-a-proof), check both versions and try the edit in temporary copies.

The edit must refute `FirstThree`, `PrefixResults` in both languages at 32 and 64 bits.

```sh
python3 examples/algorithms/check.py SearchSuggestions
python3 examples/algorithms/check.py --fsharp SearchSuggestions
python3 -B examples/algorithms/check-steps.py --only SearchSuggestions
```

[Learning path](learning-path.md#level-4) · [Study plan](study-plan.md)
