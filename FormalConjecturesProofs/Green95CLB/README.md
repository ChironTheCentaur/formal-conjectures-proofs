# Green95CLB: vendored Lean proof of Cilleruelo–Luca–Baxter (three palindromes)

This directory holds a **ported** formalization, not our own proof. It backs
`FormalConjecturesProofs/Green95ThreePalindromesFC.lean`
(`Green95.green_95.variants.three_palindromes`).

| Files here | Source | Revision | License |
|---|---|---|---|
| `Defs`, `SmallDigits`, `SixDigits`, `TwoPalindromes`, `OddLengthAlgorithms`, `AlgorithmTwo*`, `AlgorithmThree`, `AlgorithmFour*`, `AlgorithmFive`, `MainTheorem` | [google-deepmind/formal-papers-2016](https://github.com/google-deepmind/formal-papers-2016) `arxiv/1602.06208/Papers/arxiv_1602_06208/` | `0e4317c56ec00a21e5d197b134fd970c2fb4b303` | Apache-2.0 |
| `PaperLibPalindrome`, `PaperLibRadixCarry` | [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) `PaperLib/Data/Nat/{Palindrome,RadixCarry}.lean` | `73c76b4ba5589d4214cc55baeacc7d3984d29c86` (tag `v4.36.0`) | Apache-2.0 |
| `TauCetiBitField`, `TauCetiDigits` | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) `TauCeti/Data/Nat/{BitField,Digits}.lean` | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` | Apache-2.0 |

The paper formalization is itself adapted from J. Cilleruelo, F. Luca, L. Baxter, "Every positive
integer is a sum of three palindromes", arXiv:1602.06208v2 (CC BY 4.0), Math. Comp. 87 (2018).
Each file keeps its original header and attribution notice.

Changes made here (upstream builds on Lean v4.36.0; this repo is on v4.35.0):

* module paths `Papers.arxiv_1602_06208.*`, `PaperLib.Data.Nat.*`, `TauCeti.Data.Nat.*` are renamed to
  `FormalConjecturesProofs.Green95CLB.*` (declaration names and namespaces are unchanged);
* `AlgorithmFiveExamples.lean` (worked examples, not imported by the proof) is left out;
* no other edits were needed: every vendored file builds on v4.35.0 + Mathlib v4.35.0 unchanged.

