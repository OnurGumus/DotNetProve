# Sliding window and prefix sum proofs

Six problems about stretches of an array. A sliding window updates its answer as
one element enters and another leaves. A prefix sum keeps the total of everything
so far. The proofs check the running value against what it stands for, then use it
to rule out every better answer.

Each walkthrough links the C# and F# solutions, their proofs and the tests. To
run one, [set up the repository](index.md#run-a-proof) once.

- [643. Maximum Average Subarray I](maximum-average-subarray-i.md): compose Windows, Sum and Max to verify the rounded mean.
- [1456. Maximum Number of Vowels in a Substring of Given Length](maximum-number-of-vowels-in-a-substring-of-given-length.md): track which vowel enters and which leaves, even for tied windows.
- [1004. Max Consecutive Ones III](max-consecutive-ones-iii.md): preserve a winning interval when the current one exceeds its budget.
- [1493. Longest Subarray of 1's After Deleting One Element](longest-subarray-of-1s-after-deleting-one-element.md): restore the deleted position and rule out every longer run.
- [1732. Find the Highest Altitude](find-the-highest-altitude.md): include the empty prefix and identify a point that reaches the peak.
- [724. Find Pivot Index](find-pivot-index.md): prove that a balanced index is the first one and justify returning −1.
