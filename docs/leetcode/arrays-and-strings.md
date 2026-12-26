# Array and string proofs

Nine problems from the start of the LeetCode 75 plan. Several of them build or
rewrite an array or a string, and their proofs account for every element of the
output. The others return a single answer, and their proofs show that no better
one exists or that a reported match is real.

Each walkthrough links the C# and F# solutions, their proofs and the tests. To
run one, [set up the repository](index.md#run-a-proof) once.

- [1768. Merge Strings Alternately](merge-strings-alternately.md): verify every character in the buffer and the returned string.
- [1071. Greatest Common Divisor of Strings](greatest-common-divisor-of-strings.md): prove a block works and no longer one does.
- [1431. Kids With the Greatest Number of Candies](kids-with-the-greatest-number-of-candies.md): check a maximum against every child's count, including ties.
- [605. Can Place Flowers](can-place-flowers.md): show that no legal planting overtakes a greedy one.
- [345. Reverse Vowels of a String](reverse-vowels-of-a-string.md): match vowel occurrences by counting from opposite ends.
- [151. Reverse Words in a String](reverse-words-in-a-string.md): calculate each word's destination by counting characters and word starts.
- [238. Product of Array Except Self](product-of-array-except-self.md): compare 32-bit multiplication with the exact product.
- [334. Increasing Triplet Subsequence](increasing-triplet-subsequence.md): keep a witness when a new minimum appears.
- [443. String Compression](string-compression.md): prove in-place writes preserve the unread suffix.
