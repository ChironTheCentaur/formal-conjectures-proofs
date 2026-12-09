module

public import FormalConjecturesProofs.Green95CLB.MainTheorem

/-!
# Ben Green's Open Problem 95: every positive integer is a sum of three palindromes

Proof of `Green95.green_95.variants.three_palindromes` from `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/95.lean` @ `5df6107b116f`). The definition `IsPalindrome`
and the theorem signature and docstring are copied verbatim from upstream.

*Proof.* This is [CLB18, Theorem 1.2]. The proof is NOT ours: it is the Apache-2.0 Lean
formalization of Cilleruelo–Luca–Baxter (arXiv:1602.06208v2) in
`google-deepmind/formal-papers-2016`, directory `arxiv/1602.06208` (rev `0e4317c5`), together with
its library dependencies `PaperLib.Data.Nat.{Palindrome,RadixCarry}`
(`google-deepmind/formal-papers` rev `73c76b4b`) and `TauCeti.Data.Nat.{BitField,Digits}`
(`TauCetiProject/TauCeti` rev `d91980bd`), all Apache-2.0. They are vendored under
`FormalConjecturesProofs/Green95CLB/` with only module paths changed (see the README there).

Here we only bridge their `IsSumOfThreePalindromes g n`
(`∃ p₁ p₂ p₃, IsBaseGPalindrome g p₁ ∧ … ∧ n = p₁ + p₂ + p₃`, with
`IsBaseGPalindrome g n := 2 ≤ g ∧ (Nat.digits g n).Palindrome`) to the upstream statement, using
`List.Palindrome l ↔ l.reverse = l`.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace Green95

/--
`IsPalindrome g m` says that the base-`g` digits of `m` read the same in both directions.

Since `Nat.digits g 0 = []`, the number $0$ is a palindrome. This is the convention of
[CLB18, Section 2]. For $g \le 1$ every number is a palindrome, so only bases $g \ge 2$ are of
interest.
-/
def IsPalindrome (g m : ℕ) : Prop :=
  (Nat.digits g m).reverse = Nat.digits g m

/-- A palindrome in the sense of the vendored CLB formalization is an upstream palindrome. -/
theorem isPalindrome_of_isBaseGPalindrome {g m : ℕ}
    (h : Papers.arxiv_1602_06208.IsBaseGPalindrome g m) : IsPalindrome g m :=
  List.Palindrome.reverse_eq ((Papers.arxiv_1602_06208.isBaseGPalindrome_def g m ▸ h).2)

/--
**Cilleruelo, Luca and Baxter.** Let $g \ge 5$. Then every positive integer is a sum of three
base-$g$ palindromes [CLB18, Theorem 1.2]. Here $0$ counts as a palindrome, as in [CLB18], so
this says that every positive integer is a sum of at most three positive palindromes.
-/
theorem green_95.variants.three_palindromes :
    ∀ g : ℕ, 5 ≤ g → ∀ n : ℕ, 0 < n →
      ∃ p q r, IsPalindrome g p ∧ IsPalindrome g q ∧ IsPalindrome g r ∧ p + q + r = n := by
  intro g hg n hn
  obtain ⟨p, q, r, hp, hq, hr, hsum⟩ :=
    Papers.arxiv_1602_06208.isSumOfThreePalindromes_iff.mp
      (Papers.arxiv_1602_06208.every_pos_isSumOfThreePalindromes hg hn)
  exact ⟨p, q, r, isPalindrome_of_isBaseGPalindrome hp, isPalindrome_of_isBaseGPalindrome hq,
    isPalindrome_of_isBaseGPalindrome hr, hsum.symm⟩

end Green95
