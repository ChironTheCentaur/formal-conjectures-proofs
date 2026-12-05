module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cilleruelo, Florian Luca, Lewis
   Baxter, "Every positive integer is a sum of three palindromes", arXiv:1602.06208v2,
   https://arxiv.org/abs/1602.06208v2. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import FormalConjecturesProofs.Green95CLB.OddLengthAlgorithms
public import FormalConjecturesProofs.Green95CLB.AlgorithmThree
public import FormalConjecturesProofs.Green95CLB.AlgorithmFive
public import FormalConjecturesProofs.Green95CLB.SixDigits
public import FormalConjecturesProofs.Green95CLB.TwoPalindromes

/-!
# Every Positive Integer is a Sum of Three Palindromes: Main Theorem

This module combines the small-length representation theorem (`SixDigits`), odd- and even-length
normal-number algorithms (`OddLengthAlgorithms`, `AlgorithmTwo`, `AlgorithmThree`,
`AlgorithmFour`), and Algorithm V for special numbers (`AlgorithmFive`) to prove the headline
three-palindrome theorem in every integer base `g ≥ 5`, under standard Lean axioms.

Under Banks' convention treating `0` as a base-`g` palindrome, every positive integer `n ≥ 1`
(and indeed every nonnegative integer `n : ℕ`, since `0 = 0 + 0 + 0`) is a sum of three base-`g`
palindromes for every `g ≥ 5`.

## Main declarations

* `Papers.arxiv_1602_06208.every_pos_isSumOfThreePalindromes`: every positive integer `0 < n`
  in base `5 ≤ g` is a sum of three base-`g` palindromes (`IsSumOfThreePalindromes g n`).
* `Papers.arxiv_1602_06208.every_nat_isSumOfThreePalindromes`: every nonnegative integer `n : ℕ`
  in base `5 ≤ g` is a sum of three base-`g` palindromes.

## Source correspondence

* Section 1, Theorem 1.2: `every_pos_isSumOfThreePalindromes`,
  `every_nat_isSumOfThreePalindromes`.
-/

public section

namespace Papers.arxiv_1602_06208

/-! ### Main Three-Palindrome Representation Theorem (Base `g ≥ 5`) -/

private lemma assocP1Len_cases_ge_seven {g n : ℕ} (hl : 7 ≤ (Nat.digits g n).length) :
    ((classifyType g n).isTypeA = true ∧
        6 ≤ assocP1Len g n ∧
        (∀ m, assocP1Len g n = 2 * m + 1 → 3 ≤ m) ∧
        (∀ m, assocP1Len g n = 2 * m → 3 ≤ m)) ∨
      ((classifyType g n).isTypeB = true ∧
        assocP1Len g n = (Nat.digits g n).length ∧
        (∀ m, (Nat.digits g n).length = 2 * m + 1 → 3 ≤ m) ∧
        (∀ m, (Nat.digits g n).length = 2 * m → 4 ≤ m)) := by
  have hdef := assocP1Len_def g n
  have hsub : 6 ≤ (Nat.digits g n).length - 1 := Nat.le_sub_of_add_le hl
  have hsub_eq : (Nat.digits g n).length - 1 + 1 = (Nat.digits g n).length := by omega
  cases hc : classifyType g n
  all_goals simp only [hc] at hdef ⊢
  · left; exact ⟨by simp, by rw [hdef]; omega,
      fun m hm ↦ by rw [hdef] at hm; omega, fun m hm ↦ by rw [hdef] at hm; omega⟩
  · left; exact ⟨by simp, by rw [hdef]; omega,
      fun m hm ↦ by rw [hdef] at hm; omega, fun m hm ↦ by rw [hdef] at hm; omega⟩
  · left; exact ⟨by simp, by rw [hdef]; omega,
      fun m hm ↦ by rw [hdef] at hm; omega, fun m hm ↦ by rw [hdef] at hm; omega⟩
  · left; exact ⟨by simp, by rw [hdef]; omega,
      fun m hm ↦ by rw [hdef] at hm; omega, fun m hm ↦ by rw [hdef] at hm; omega⟩
  · left; exact ⟨by simp, by rw [hdef]; exact hsub,
      fun m hm ↦ by rw [hdef] at hm; omega, fun m hm ↦ by rw [hdef] at hm; omega⟩
  · left; exact ⟨by simp, by rw [hdef]; exact hsub,
      fun m hm ↦ by rw [hdef] at hm; omega, fun m hm ↦ by rw [hdef] at hm; omega⟩
  · right; exact ⟨by simp, hdef, fun m hm ↦ by omega, fun m hm ↦ by omega⟩
  · right; exact ⟨by simp, hdef, fun m hm ↦ by omega, fun m hm ↦ by omega⟩
  · right; exact ⟨by simp, hdef, fun m hm ↦ by omega, fun m hm ↦ by omega⟩
  · right; exact ⟨by simp, hdef, fun m hm ↦ by omega, fun m hm ↦ by omega⟩
  · right; exact ⟨by simp, hdef, fun m hm ↦ by omega, fun m hm ↦ by omega⟩
  · right; exact ⟨by simp, hdef, fun m hm ↦ by omega, fun m hm ↦ by omega⟩
  · right; exact ⟨by simp, hdef, fun m hm ↦ by omega, fun m hm ↦ by omega⟩

/-- Every positive integer `n` in every base `g ≥ 5` can be written as a sum of three base-`g`
palindromes (under Banks' convention allowing `0` as a palindrome). -/
theorem every_pos_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g) (hn : 0 < n) :
    IsSumOfThreePalindromes g n := by
  by_cases hl : (Nat.digits g n).length < 7
  · exact small_cases_isSumOfThreePalindromes hg hn hl
  · have hl7 : 7 ≤ (Nat.digits g n).length := Nat.le_of_not_lt hl
    by_cases hsp : IsSpecialNumber g n
    · exact algV_isSumOfThreePalindromes hg hl7 hsp
    · have hnorm : IsNormalNumber g n := isNormalNumber_iff.mpr hsp
      rcases assocP1Len_cases_ge_seven hl7 with
        ⟨hA, _, hodd, heven⟩ | ⟨hB, _, hodd, heven⟩
      · rcases Nat.even_or_odd (assocP1Len g n) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_eq : assocP1Len g n = 2 * m := by omega
          exact isSumOfThreePalindromes_of_algII hg (heven m hm_eq) hA hm_eq hnorm
        · have hm_eq : assocP1Len g n = 2 * m + 1 := hm
          exact algI_isSumOfThreePalindromes hg (hodd m hm_eq) hA hm_eq
      · rcases Nat.even_or_odd (Nat.digits g n).length with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_eq : (Nat.digits g n).length = 2 * m := by omega
          have hm4 : 4 ≤ m := heven m hm_eq
          obtain ⟨hp1, hp2, hp3, hsum, _⟩ :=
            algIV_correct_of_isNormalNumber hg hm4 hB hm_eq hnorm
          have hg2 : 2 ≤ g := by omega
          have hb1 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2
            (by omega)).mp hp1).1
          have hb2 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2
            (by omega)).mp hp2).1
          have hb3 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2
            (by omega)).mp hp3).1
          rw [isSumOfThreePalindromes_iff]
          exact ⟨algIVP1 g n m, algIVP2 g n m, algIVP3 g n m,
            isBaseGPalindrome_of_isBasePalindrome hb1,
            isBaseGPalindrome_of_isBasePalindrome hb2,
            isBaseGPalindrome_of_isBasePalindrome hb3, hsum⟩
        · have hm_eq : (Nat.digits g n).length = 2 * m + 1 := hm
          exact algIII_isSumOfThreePalindromes hg (hodd m hm_eq) hB hm_eq

/-- Every nonnegative integer `n` in every base `g ≥ 5` is a sum of three base-`g` palindromes
(since `0 = 0 + 0 + 0`). -/
theorem every_nat_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g) :
    IsSumOfThreePalindromes g n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hg2 : 2 ≤ g := by omega
    exact isSumOfThreePalindromes_iff.mpr
      ⟨0, 0, 0, isBaseGPalindrome_zero hg2, isBaseGPalindrome_zero hg2,
        isBaseGPalindrome_zero hg2, rfl⟩
  · exact every_pos_isSumOfThreePalindromes hg hn

end Papers.arxiv_1602_06208
