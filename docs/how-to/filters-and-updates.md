# Check filters and updates

<a id="check-filters-and-updates-on-f-lists"></a>

A benefits service selects the people who qualify, gives everyone a raise and
then decides whom to pay. Each step can go wrong without an error: somebody is
missing from a list, a raise never happens, or a payment goes to the wrong ID.

This page follows the same few people through all three steps.

1. [Keep everyone at the income cutoff](check-income.md). Checking the people a
   filter selected says nothing about the people it left out.
2. [Check a raise on every salary](check-raise.md). Compare each person before
   and after the update.
3. [Select the right beneficiary IDs](check-beneficiaries.md). Combine three
   conditions with sets, and count each ID once.

Each step has its own file to run in a
[proof project](index.md#set-up-a-proof-project), so you can start with any of
them. The [connected example](../examples.md#benefit-eligibility) links the
steps in one program, and [F# list pipelines](../topics/list-pipelines.md)
explains the technique.
