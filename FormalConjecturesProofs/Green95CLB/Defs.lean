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

public import FormalConjecturesProofs.Green95CLB.PaperLibPalindrome

/-!
# Base-`g` Palindromes, Digit-Carry Arithmetic, and Initial Type Classification

This module formalizes the foundational definitions, positional digit-carry calculus, palindrome
constructors, initial thirteen-way type classification, and special/normal number predicates for
the representation of positive integers as sums of three base-`g` palindromes under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1602_06208.IsBaseGPalindrome`: base-`g` palindrome predicate including `0` under
  Banks' convention (`2 ≤ g ∧ (Nat.digits g n).Palindrome`).
* `Papers.arxiv_1602_06208.IsSumOfTwoPalindromes`,
  `Papers.arxiv_1602_06208.IsSumOfThreePalindromes`: predicates for sums of two and three
  base-`g` palindromes, together with the base-`2` counterexample `176 = 10110000₂`.
* `Papers.arxiv_1602_06208.digit`, `Papers.arxiv_1602_06208.modDigit`,
  `Papers.arxiv_1602_06208.sumCarry3`: positional digit extraction, least nonnegative residue
  operator $D(a) \in \{0, \dots, g - 1\}$, and three-summand column carries.
* `Papers.arxiv_1602_06208.pal2`, `Papers.arxiv_1602_06208.pal3`,
  `Papers.arxiv_1602_06208.pal4`, `Papers.arxiv_1602_06208.pal5`,
  `Papers.arxiv_1602_06208.pal6`, `Papers.arxiv_1602_06208.mkOddPalindrome`,
  `Papers.arxiv_1602_06208.mkEvenPalindrome`: fixed-length and general odd/even palindrome
  constructors.
* `Papers.arxiv_1602_06208.PalindromeType`, `Papers.arxiv_1602_06208.classifyType`,
  `Papers.arxiv_1602_06208.assocP1Len`, `Papers.arxiv_1602_06208.initX1`,
  `Papers.arxiv_1602_06208.initY1`, `Papers.arxiv_1602_06208.initZ1`,
  `Papers.arxiv_1602_06208.IsSpecialNumber`, `Papers.arxiv_1602_06208.IsNormalNumber`:
  thirteen-way initial configuration classification and special/normal number predicates.

## Source correspondence

* Section 1 (base-`g` palindrome definition and binary remark on $10110000_2 = 176$):
  `IsBaseGPalindrome`, `isBaseGPalindrome_iff_digits_symm`, `IsSumOfTwoPalindromes`,
  `IsSumOfThreePalindromes`, `not_isSumOfTwoPalindromes_two_176`,
  `not_isSumOfThreePalindromes_two_176`.
* Section 2 (Banks' `0`-palindrome convention and $D(a)$ notation): `isBaseGPalindrome_zero`,
  `modDigit`, `digit`, `sumCarry3`, `pal2`–`pal6`, `mkOddPalindrome`, `mkEvenPalindrome`.
* Section 2.2 (Types A.1–A.6 and B.1–B.7): `PalindromeType`, `classifyType`, `classifyType_spec`,
  `assocP1Len`, `initX1`, `initY1`, `initZ1`, `typeA_init_valid`, `typeB_init_valid`,
  `typeA_top_columns`, `typeB_top_columns`.
* Section 2.3 (Special and normal numbers): `IsSpecialNumber`, `IsNormalNumber`.

## Formalization Notes

The two harmless overlaps in Type B between B.4/B.6 at
$(\delta_{l-1}, \delta_{l-2}, \delta_{l-3}, \delta_0) = (1, \{1,2\}, 3, 0)$ and B.2/B.7 at
$(1, \{1,2\}, 3, 3)$ produce valid initial configurations under either branch.
-/

public section

namespace Papers.arxiv_1602_06208

open Finset

/-! ### Base-`g` Palindromes and Additive Predicates -/

/-- A natural number `n` is a base-`g` palindrome (under Banks' convention including `0`) if
`2 ≤ g` and its canonical base-`g` digit list `Nat.digits g n` is a palindrome. -/
def IsBaseGPalindrome (g n : ℕ) : Prop :=
  2 ≤ g ∧ (Nat.digits g n).Palindrome

/-- Definitional expansion of `IsBaseGPalindrome`. -/
theorem isBaseGPalindrome_def (g n : ℕ) :
    IsBaseGPalindrome g n = (2 ≤ g ∧ (Nat.digits g n).Palindrome) := by rfl

/-- Logical characterization of `IsBaseGPalindrome`. -/
@[simp, grind =]
theorem isBaseGPalindrome_iff {g n : ℕ} :
    IsBaseGPalindrome g n ↔ 2 ≤ g ∧ (Nat.digits g n).Palindrome := by rfl

/-- Decidability of `IsBaseGPalindrome g n`. -/
instance instDecidableIsBaseGPalindrome (g n : ℕ) : Decidable (IsBaseGPalindrome g n) :=
  inferInstanceAs (Decidable (2 ≤ g ∧ (Nat.digits g n).Palindrome))

/-- Every base-`g` palindrome has radix `2 ≤ g`. -/
theorem IsBaseGPalindrome.two_le {g n : ℕ} (h : IsBaseGPalindrome g n) : 2 ≤ g := h.1

/-- The canonical base-`g` digit list of a base-`g` palindrome is a palindrome. -/
theorem IsBaseGPalindrome.palindrome_digits {g n : ℕ} (h : IsBaseGPalindrome g n) :
    (Nat.digits g n).Palindrome := h.2

/-- Under Banks' convention, `0` is a base-`g` palindrome whenever `2 ≤ g`. -/
theorem isBaseGPalindrome_zero {g : ℕ} (hg : 2 ≤ g) : IsBaseGPalindrome g 0 := by
  rw [isBaseGPalindrome_iff, Nat.digits_zero]
  exact ⟨hg, List.Palindrome.nil⟩

/-- For positive `n`, `IsBaseGPalindrome g n` coincides with `Nat.IsBasePalindrome g n`. -/
theorem isBaseGPalindrome_iff_isBasePalindrome {g n : ℕ} (hn : 0 < n) :
    IsBaseGPalindrome g n ↔ Nat.IsBasePalindrome g n := by
  rw [isBaseGPalindrome_iff, Nat.isBasePalindrome_iff]
  exact ⟨fun ⟨hg, hp⟩ ↦ ⟨hg, hn, hp⟩, fun ⟨hg, _, hp⟩ ↦ ⟨hg, hp⟩⟩

/-- Every positive base-`g` palindrome `Nat.IsBasePalindrome g n` satisfies `IsBaseGPalindrome`. -/
theorem isBaseGPalindrome_of_isBasePalindrome {g n : ℕ} (h : Nat.IsBasePalindrome g n) :
    IsBaseGPalindrome g n :=
  ⟨h.two_le, h.palindrome_digits⟩

/-- Every single-digit nonnegative integer `n < g` (`2 ≤ g`) is a base-`g` palindrome. -/
theorem isBaseGPalindrome_of_lt {g n : ℕ} (hg : 2 ≤ g) (hn : n < g) : IsBaseGPalindrome g n := by
  rcases eq_zero_or_pos n with rfl | hpos
  · exact isBaseGPalindrome_zero hg
  · exact isBaseGPalindrome_of_isBasePalindrome (Nat.isBasePalindrome_of_lt hg hpos hn)

/-- Reflection-formula characterization of `IsBaseGPalindrome g n`: `2 ≤ g` and
`δ_{l - i} = δ_{i - 1}` for all `1 ≤ i ≤ ⌊l / 2⌋`, where `l = (Nat.digits g n).length`. -/
theorem isBaseGPalindrome_iff_digits_symm {g n : ℕ} :
    IsBaseGPalindrome g n ↔
      2 ≤ g ∧ ∀ i, 1 ≤ i → i ≤ (Nat.digits g n).length / 2 →
        n / g ^ ((Nat.digits g n).length - i) % g = n / g ^ (i - 1) % g := by
  rw [isBaseGPalindrome_iff]
  refine and_congr_right fun hg ↦ ?_
  rw [Nat.palindrome_digits_iff_forall_div_pow_mod_eq hg rfl]
  set l := (Nat.digits g n).length
  constructor
  · intro h i hi1 hi2
    have hlt : i - 1 < l := by omega
    have hsub : l - 1 - (i - 1) = l - i := by omega
    simpa only [hsub] using (h (i - 1) hlt).symm
  · intro h j hj
    rcases le_or_gt (j + 1) (l / 2) with hle | hgt
    · have h1 := h (j + 1) (by omega) hle
      have hsub : l - (j + 1) = l - 1 - j := by omega
      simpa only [Nat.add_sub_cancel, hsub] using h1.symm
    · rcases le_or_gt (l - j) (l / 2) with hle' | hgt'
      · have h1 := h (l - j) (by omega) hle'
        have hsub1 : l - (l - j) = j := by omega
        have hsub2 : l - j - 1 = l - 1 - j := by omega
        simpa only [hsub1, hsub2] using h1
      · have heq : j = l - 1 - j := by omega
        rw [← heq]

/-- `n` can be written as a sum of two base-`g` palindromes (allowing `0`). -/
def IsSumOfTwoPalindromes (g n : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, IsBaseGPalindrome g p₁ ∧ IsBaseGPalindrome g p₂ ∧ n = p₁ + p₂

/-- Definitional expansion of `IsSumOfTwoPalindromes`. -/
theorem isSumOfTwoPalindromes_def (g n : ℕ) :
    IsSumOfTwoPalindromes g n =
      (∃ p₁ p₂ : ℕ, IsBaseGPalindrome g p₁ ∧ IsBaseGPalindrome g p₂ ∧ n = p₁ + p₂) := by rfl

/-- Logical characterization of `IsSumOfTwoPalindromes`. -/
@[simp, grind =]
theorem isSumOfTwoPalindromes_iff {g n : ℕ} :
    IsSumOfTwoPalindromes g n ↔
      ∃ p₁ p₂ : ℕ, IsBaseGPalindrome g p₁ ∧ IsBaseGPalindrome g p₂ ∧ n = p₁ + p₂ := by rfl

/-- Every single base-`g` palindrome is a sum of two base-`g` palindromes (`n = n + 0`). -/
theorem IsBaseGPalindrome.isSumOfTwoPalindromes {g n : ℕ} (h : IsBaseGPalindrome g n) :
    IsSumOfTwoPalindromes g n :=
  ⟨n, 0, h, isBaseGPalindrome_zero h.two_le, (Nat.add_zero n).symm⟩

/-- `n` can be written as a sum of three base-`g` palindromes (allowing `0`). -/
def IsSumOfThreePalindromes (g n : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ,
    IsBaseGPalindrome g p₁ ∧ IsBaseGPalindrome g p₂ ∧ IsBaseGPalindrome g p₃ ∧ n = p₁ + p₂ + p₃

/-- Definitional expansion of `IsSumOfThreePalindromes`. -/
theorem isSumOfThreePalindromes_def (g n : ℕ) :
    IsSumOfThreePalindromes g n =
      (∃ p₁ p₂ p₃ : ℕ, IsBaseGPalindrome g p₁ ∧ IsBaseGPalindrome g p₂ ∧
        IsBaseGPalindrome g p₃ ∧ n = p₁ + p₂ + p₃) := by rfl

/-- Logical characterization of `IsSumOfThreePalindromes`. -/
@[simp, grind =]
theorem isSumOfThreePalindromes_iff {g n : ℕ} :
    IsSumOfThreePalindromes g n ↔
      ∃ p₁ p₂ p₃ : ℕ, IsBaseGPalindrome g p₁ ∧ IsBaseGPalindrome g p₂ ∧
        IsBaseGPalindrome g p₃ ∧ n = p₁ + p₂ + p₃ := by rfl

/-- Every sum of two base-`g` palindromes is a sum of three base-`g` palindromes. -/
theorem IsSumOfTwoPalindromes.isSumOfThreePalindromes {g n : ℕ} (h : IsSumOfTwoPalindromes g n) :
    IsSumOfThreePalindromes g n := by
  obtain ⟨p₁, p₂, hp₁, hp₂, rfl⟩ := h
  exact ⟨p₁, p₂, 0, hp₁, hp₂, isBaseGPalindrome_zero hp₁.two_le, (Nat.add_zero _).symm⟩

/-- Every base-`g` palindrome is a sum of three base-`g` palindromes. -/
theorem IsBaseGPalindrome.isSumOfThreePalindromes {g n : ℕ} (h : IsBaseGPalindrome g n) :
    IsSumOfThreePalindromes g n :=
  h.isSumOfTwoPalindromes.isSumOfThreePalindromes

private lemma mod_two_eq_one_of_isBaseGPalindrome_two {p : ℕ} (hp : IsBaseGPalindrome 2 p)
    (hpos : 0 < p) : p % 2 = 1 := by
  have hp' := (isBaseGPalindrome_iff_isBasePalindrome hpos).mp hp
  have hne := hp'.mod_ne_zero
  omega

private def isBinPalBelow256 (p : ℕ) : Bool :=
  (p == 0) ||
    ((List.range 8).map (· + 1)).any fun l ↦
      decide (Nat.pow 2 (l - 1) ≤ p ∧ p < Nat.pow 2 l) &&
        (List.range l).all fun i ↦
          decide (p / Nat.pow 2 i % 2 = p / Nat.pow 2 (l - 1 - i) % 2)

private lemma isBinPalBelow256_of_isBaseGPalindrome {p : ℕ} (hp : IsBaseGPalindrome 2 p)
    (hlt : p < 256) : isBinPalBelow256 p = true := by
  unfold isBinPalBelow256
  rcases eq_zero_or_pos p with rfl | hpos
  · rfl
  · rw [Bool.or_eq_true]
    right
    set l := (Nat.digits 2 p).length
    have hl1 : 1 ≤ l :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne')
    have hl8 : l ≤ 8 := (Nat.digits_length_le_iff (by decide) p).mpr hlt
    have hmem : p ∈ Nat.basePalindromesOfLength 2 l :=
      (Nat.mem_basePalindromesOfLength (by decide) hl1).mpr ⟨rfl, hp.palindrome_digits⟩
    obtain ⟨hlo, hhi, hsym⟩ :=
      (Nat.mem_basePalindromesOfLength_iff_digits_symm (by decide) hl1).mp hmem
    rw [List.any_eq_true]
    refine ⟨l, List.mem_map.mpr ⟨l - 1, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hlo, hhi⟩, fun i hi ↦ decide_eq_true ?_⟩
    exact hsym i (List.mem_range.mp hi)

/-- Binary benchmark ($10110000_2 = 176$): `176` is not a sum of two base-`2` palindromes. -/
theorem not_isSumOfTwoPalindromes_two_176 : ¬ IsSumOfTwoPalindromes 2 176 := by
  have h0 : isBinPalBelow256 176 = false := by decide
  have hodd : (List.range 44).all
      (fun k ↦ !(isBinPalBelow256 (2 * k + 1) && isBinPalBelow256 (176 - (2 * k + 1)))) = true := by
    decide
  have hle : ∀ p₁ p₂, p₁ ≤ p₂ → IsBaseGPalindrome 2 p₁ → IsBaseGPalindrome 2 p₂ →
      176 = p₁ + p₂ → False := by
    intro p₁ p₂ h12 hp₁ hp₂ heq
    rcases eq_zero_or_pos p₁ with rfl | hpos
    · have hp₂_eq : p₂ = 176 := by omega
      subst hp₂_eq
      have hb := isBinPalBelow256_of_isBaseGPalindrome hp₂ (by omega)
      rw [h0] at hb
      exact Bool.noConfusion hb
    · have hm1 := mod_two_eq_one_of_isBaseGPalindrome_two hp₁ hpos
      set k := p₁ / 2
      have hk_eq : p₁ = 2 * k + 1 := by omega
      have hk_lt : k < 44 := by omega
      have hb1 := isBinPalBelow256_of_isBaseGPalindrome hp₁ (by omega)
      have hb2 := isBinPalBelow256_of_isBaseGPalindrome hp₂ (by omega)
      have hall := (List.all_eq_true.mp hodd) k (List.mem_range.mpr hk_lt)
      have hp₂_eq : p₂ = 176 - p₁ := by omega
      rw [← hk_eq, ← hp₂_eq, hb1, hb2] at hall
      exact Bool.noConfusion hall
  rintro ⟨p₁, p₂, hp₁, hp₂, heq⟩
  rcases le_total p₁ p₂ with h12 | h21
  · exact hle p₁ p₂ h12 hp₁ hp₂ heq
  · exact hle p₂ p₁ h21 hp₂ hp₁ (by omega)

/-- Binary benchmark ($10110000_2 = 176$): `176` is not a sum of three base-`2` palindromes
(every nonzero binary palindrome is odd, so any representation of an even integer as a sum of at
most three binary palindromes would have to include `0` and reduce to two summands). -/
theorem not_isSumOfThreePalindromes_two_176 : ¬ IsSumOfThreePalindromes 2 176 := by
  rintro ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, heq⟩
  rcases eq_zero_or_pos p₁ with rfl | h1
  · exact not_isSumOfTwoPalindromes_two_176 ⟨p₂, p₃, hp₂, hp₃, by omega⟩
  · rcases eq_zero_or_pos p₂ with rfl | h2
    · exact not_isSumOfTwoPalindromes_two_176 ⟨p₁, p₃, hp₁, hp₃, by omega⟩
    · rcases eq_zero_or_pos p₃ with rfl | h3
      · exact not_isSumOfTwoPalindromes_two_176 ⟨p₁, p₂, hp₁, hp₂, by omega⟩
      · have hm1 := mod_two_eq_one_of_isBaseGPalindrome_two hp₁ h1
        have hm2 := mod_two_eq_one_of_isBaseGPalindrome_two hp₂ h2
        have hm3 := mod_two_eq_one_of_isBaseGPalindrome_two hp₃ h3
        omega

/-! ### Positional Digits, Residue Operator `D(a)`, and Three-Summand Carries -/

/-- The `i`-th base-`g` positional digit `δ_i = ⌊n / g ^ i⌋ mod g` of `n`. -/
def digit (g n i : ℕ) : ℕ :=
  n / g ^ i % g

/-- Definitional expansion of `digit`. -/
theorem digit_def (g n i : ℕ) : digit g n i = n / g ^ i % g := by rfl

/-- Every base-`g` digit is strictly less than `g` when `0 < g`. -/
theorem digit_lt {g : ℕ} (hg : 0 < g) (n i : ℕ) : digit g n i < g :=
  Nat.mod_lt _ hg

/-- High-order digits vanish whenever `n < g ^ i`. -/
theorem digit_eq_zero_of_lt {g n i : ℕ} (h : n < g ^ i) : digit g n i = 0 := by
  rw [digit_def, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- The `0`-th base-`g` digit of `n` is `n % g`. -/
@[simp]
theorem digit_zero (g n : ℕ) : digit g n 0 = n % g := by
  simp [digit_def]

/-- Any base-`g` digit of `0` is `0`. -/
@[simp]
theorem digit_of_zero (g i : ℕ) : digit g 0 i = 0 := by
  simp [digit_def]

/-- Leading digit of a positive integer `n` at index `(Nat.digits g n).length - 1` is positive
when `2 ≤ g`. -/
theorem digit_length_sub_one_pos {g n : ℕ} (hg : 2 ≤ g) (hn : 0 < n) :
    1 ≤ digit g n ((Nat.digits g n).length - 1) := by
  set l := (Nat.digits g n).length
  have hl : 1 ≤ l :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  obtain ⟨hlo, hhi⟩ := (Nat.length_digits_eq_iff hg hl).mp rfl
  have hdiv_pos : 0 < n / g ^ (l - 1) := Nat.div_pos hlo (pow_pos (by omega) _)
  have hdiv_lt : n / g ^ (l - 1) < g :=
    Nat.div_lt_of_lt_mul (by rwa [← pow_succ, Nat.sub_add_cancel hl])
  rw [digit_def, Nat.mod_eq_of_lt hdiv_lt]
  exact hdiv_pos

/-- Extensionality of base-`g` digits (`2 ≤ g`): if `x` and `y` have identical digits at every
index `i`, then `x = y`. -/
theorem eq_of_forall_digit_eq {g x y : ℕ} (hg : 2 ≤ g) (h : ∀ i, digit g x i = digit g y i) :
    x = y := by
  have suff : ∀ K, x / g ^ K = y / g ^ K → x = y := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      intro hdiv
      apply ih
      rw [← Nat.mod_add_div (x / g ^ K) g, ← Nat.mod_add_div (y / g ^ K) g]
      have hd : x / g ^ K % g = y / g ^ K % g := h K
      rw [hd, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ, hdiv]
  set K := max x y + 1
  have hx : x < g ^ K :=
    (Nat.lt_succ_of_le (le_max_left x y)).trans (Nat.lt_pow_self hg)
  have hy : y < g ^ K :=
    (Nat.lt_succ_of_le (le_max_right x y)).trans (Nat.lt_pow_self hg)
  exact suff K (by rw [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy])

/-- Least nonnegative residue operator $D(a) \in \{0, \dots, g - 1\}$ representing the unique
base-`g` digit congruent to `a : ℤ` modulo `g`. -/
def modDigit (g : ℕ) (a : ℤ) : ℕ :=
  (a % (g : ℤ)).toNat

/-- Definitional expansion of `modDigit`. -/
theorem modDigit_def (g : ℕ) (a : ℤ) : modDigit g a = (a % (g : ℤ)).toNat := by rfl

/-- `modDigit g a` lies in `{0, …, g - 1}` whenever `0 < g`. -/
theorem modDigit_lt {g : ℕ} (hg : 0 < g) (a : ℤ) : modDigit g a < g := by
  have hgZ : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg
  have hnonneg : 0 ≤ a % (g : ℤ) := Int.emod_nonneg a hgZ.ne'
  have hlt : a % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos a hgZ
  rw [modDigit_def]
  omega

/-- Casting `modDigit g a` back to `ℤ` equals `a % (g : ℤ)` whenever `0 < g`. -/
theorem intCast_modDigit {g : ℕ} (hg : 0 < g) (a : ℤ) :
    (modDigit g a : ℤ) = a % (g : ℤ) := by
  have hgZ : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg
  rw [modDigit_def, Int.toNat_of_nonneg (Int.emod_nonneg a hgZ.ne')]

/-- Congruence identity `(modDigit g a : ℤ) % g = a % g` for `0 < g`. -/
theorem intCast_modDigit_emod {g : ℕ} (hg : 0 < g) (a : ℤ) :
    (modDigit g a : ℤ) % (g : ℤ) = a % (g : ℤ) := by
  rw [intCast_modDigit hg, Int.emod_emod]

/-- Unique characterization of `modDigit g a = d` for `0 < g`. -/
theorem modDigit_eq_iff {g d : ℕ} {a : ℤ} (hg : 0 < g) :
    modDigit g a = d ↔ d < g ∧ ∃ k : ℤ, a = (d : ℤ) + k * (g : ℤ) := by
  constructor
  · intro hd
    subst hd
    refine ⟨modDigit_lt hg a, a / (g : ℤ), ?_⟩
    rw [intCast_modDigit hg]
    have h := Int.emod_add_mul_ediv a (g : ℤ)
    linarith [mul_comm (g : ℤ) (a / (g : ℤ))]
  · rintro ⟨hd_lt, k, rfl⟩
    apply Nat.cast_inj (R := ℤ) |>.mp
    rw [intCast_modDigit hg, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Nat.cast_nonneg d) (Nat.cast_lt.mpr hd_lt)]

/-- When `0 ≤ a` and `a < g`, `modDigit g a = a.toNat`. -/
theorem modDigit_of_nonneg_lt {g : ℕ} {a : ℤ} (h0 : 0 ≤ a) (hlt : a < (g : ℤ)) :
    modDigit g a = a.toNat := by
  rw [modDigit_def, Int.emod_eq_of_lt h0 hlt]

/-- On natural numbers `d < g`, `modDigit g d = d`. -/
@[simp]
theorem modDigit_natCast_of_lt {g d : ℕ} (hd : d < g) : modDigit g (d : ℤ) = d := by
  rw [modDigit_of_nonneg_lt (Nat.cast_nonneg d) (Nat.cast_lt.mpr hd), Int.toNat_natCast]

/-- Shifting `a` by `+ g` leaves `modDigit g` invariant. -/
@[simp]
theorem modDigit_add_base (g : ℕ) (a : ℤ) : modDigit g (a + (g : ℤ)) = modDigit g a := by
  simp [modDigit_def]

/-- Shifting `a` by `- g` leaves `modDigit g` invariant. -/
@[simp]
theorem modDigit_sub_base (g : ℕ) (a : ℤ) : modDigit g (a - (g : ℤ)) = modDigit g a := by
  simp [modDigit_def]

/-- Column carry into position `i` when adding three natural numbers `p₁, p₂, p₃` in base `g`. -/
def sumCarry3 (g p₁ p₂ p₃ i : ℕ) : ℕ :=
  (p₁ % g ^ i + p₂ % g ^ i + p₃ % g ^ i) / g ^ i

/-- Definitional expansion of `sumCarry3`. -/
theorem sumCarry3_def (g p₁ p₂ p₃ i : ℕ) :
    sumCarry3 g p₁ p₂ p₃ i = (p₁ % g ^ i + p₂ % g ^ i + p₃ % g ^ i) / g ^ i := by rfl

/-- The carry into column `0` is `0`. -/
@[simp]
theorem sumCarry3_zero {g p₁ p₂ p₃ : ℕ} (_hg : 0 < g) : sumCarry3 g p₁ p₂ p₃ 0 = 0 := by
  simp [sumCarry3_def, Nat.mod_one]

/-- In three-summand base-`g` addition (`0 < g`), every column carry lies in `{0, 1, 2}`. -/
theorem sumCarry3_le_two {g p₁ p₂ p₃ i : ℕ} (hg : 0 < g) : sumCarry3 g p₁ p₂ p₃ i ≤ 2 := by
  have hP : 0 < g ^ i := pow_pos hg i
  have h1 : p₁ % g ^ i < g ^ i := Nat.mod_lt _ hP
  have h2 : p₂ % g ^ i < g ^ i := Nat.mod_lt _ hP
  have h3 : p₃ % g ^ i < g ^ i := Nat.mod_lt _ hP
  rw [sumCarry3_def]
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))

private lemma mod_pow_succ_eq_mod_add_digit_mul (g n i : ℕ) :
    n % g ^ (i + 1) = n % g ^ i + digit g n i * g ^ i := by
  have h1 := (Nat.mod_add_div (n % g ^ (i + 1)) (g ^ i)).symm
  have hmod : (n % g ^ (i + 1)) % g ^ i = n % g ^ i :=
    Nat.mod_mod_of_dvd n (pow_dvd_pow g (Nat.le_succ i))
  have hdiv : (n % g ^ (i + 1)) / g ^ i = digit g n i := by
    rw [pow_succ, Nat.mod_mul_right_div_self, digit_def]
  rw [hmod, hdiv] at h1
  linarith

/-- Column-`i` digit of a three-summand sum `p₁ + p₂ + p₃` in base `g` (`0 < g`). -/
theorem digit_add3_eq {g p₁ p₂ p₃ i : ℕ} (hg : 0 < g) :
    digit g (p₁ + p₂ + p₃) i =
      (digit g p₁ i + digit g p₂ i + digit g p₃ i + sumCarry3 g p₁ p₂ p₃ i) % g := by
  have hP : 0 < g ^ i := pow_pos hg i
  have hq : (p₁ + p₂ + p₃) / g ^ i =
      p₁ / g ^ i + p₂ / g ^ i + p₃ / g ^ i + sumCarry3 g p₁ p₂ p₃ i := by
    have heq : p₁ + p₂ + p₃ =
        (p₁ % g ^ i + p₂ % g ^ i + p₃ % g ^ i) +
          g ^ i * (p₁ / g ^ i + p₂ / g ^ i + p₃ / g ^ i) := by
      have e1 := Nat.mod_add_div p₁ (g ^ i)
      have e2 := Nat.mod_add_div p₂ (g ^ i)
      have e3 := Nat.mod_add_div p₃ (g ^ i)
      linarith
    rw [heq, Nat.add_mul_div_left _ _ hP, sumCarry3_def]
    omega
  rw [digit_def, hq]
  simp [digit_def, Nat.add_mod]

/-- Column-carry recurrence for three-summand base-`g` addition (`0 < g`). -/
theorem sumCarry3_succ {g p₁ p₂ p₃ i : ℕ} (hg : 0 < g) :
    sumCarry3 g p₁ p₂ p₃ (i + 1) =
      (digit g p₁ i + digit g p₂ i + digit g p₃ i + sumCarry3 g p₁ p₂ p₃ i) / g := by
  have hP : 0 < g ^ i := pow_pos hg i
  rw [sumCarry3_def, mod_pow_succ_eq_mod_add_digit_mul g p₁ i,
    mod_pow_succ_eq_mod_add_digit_mul g p₂ i, mod_pow_succ_eq_mod_add_digit_mul g p₃ i]
  have hrw : p₁ % g ^ i + digit g p₁ i * g ^ i + (p₂ % g ^ i + digit g p₂ i * g ^ i) +
      (p₃ % g ^ i + digit g p₃ i * g ^ i) =
      (p₁ % g ^ i + p₂ % g ^ i + p₃ % g ^ i) +
        g ^ i * (digit g p₁ i + digit g p₂ i + digit g p₃ i) := by ring
  rw [hrw, pow_succ, ← Nat.div_div_eq_div_mul _ (g ^ i) g, Nat.add_mul_div_left _ _ hP,
    ← sumCarry3_def, Nat.add_comm]

/-! ### Fixed-Length and General Palindrome Constructors -/

private lemma sum_range_digit_lt_pow {g L : ℕ} {h : ℕ → ℕ}
    (hh : ∀ i < L, h i < g) : ∑ i ∈ range L, h i * g ^ i < g ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : ∑ i ∈ range L, h i * g ^ i < g ^ L := ih fun i hi ↦ hh i (Nat.lt_succ_of_lt hi)
    have h2 : h L + 1 ≤ g := hh L (Nat.lt_succ_self L)
    calc
      (∑ i ∈ range L, h i * g ^ i) + h L * g ^ L
          < g ^ L + h L * g ^ L := Nat.add_lt_add_right h1 _
      _ = (h L + 1) * g ^ L := by ring
      _ ≤ g * g ^ L := Nat.mul_le_mul_right _ h2
      _ = g ^ L * g := Nat.mul_comm _ _

private lemma digit_sum_range {g L : ℕ} (hg : 0 < g) {h : ℕ → ℕ}
    (hh : ∀ j < L, h j < g) (i : ℕ) :
    digit g (∑ j ∈ range L, h j * g ^ j) i = if i < L then h i else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    set S := ∑ j ∈ range L, h j * g ^ j
    have hS : S < g ^ L := sum_range_digit_lt_pow fun j hj ↦ hh j (Nat.lt_succ_of_lt hj)
    have hhL : h L < g := hh L (Nat.lt_succ_self L)
    rw [sum_range_succ]
    rcases lt_trichotomy i L with hiL | rfl | hLi
    · have hdvd : g ^ (i + 1) ∣ h L * g ^ L :=
        dvd_mul_of_dvd_right (pow_dvd_pow g hiL) (h L)
      have hmod : (S + h L * g ^ L) % g ^ (i + 1) = S % g ^ (i + 1) := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]
      have hd : digit g (S + h L * g ^ L) i = digit g S i := by
        rw [digit_def, digit_def, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
          ← pow_succ, hmod]
      rw [hd, ih (fun j hj ↦ hh j (Nat.lt_succ_of_lt hj)), ite_eq_left_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega)]
    · have hP : 0 < g ^ i := pow_pos hg i
      rw [ite_eq_left_iff.mpr (by omega), digit_def, Nat.add_mul_div_right _ _ hP,
        Nat.div_eq_of_lt hS, Nat.zero_add, Nat.mod_eq_of_lt hhL]
    · have hsum_lt : S + h L * g ^ L < g ^ i := by
        have hlt1 : S + h L * g ^ L < g ^ (L + 1) := by
          simpa only [sum_range_succ, S] using sum_range_digit_lt_pow hh
        exact hlt1.trans_le (Nat.pow_le_pow_right hg hLi)
      rw [ite_eq_right_iff.mpr (by omega), digit_eq_zero_of_lt hsum_lt]

/-- Odd-length (`2 * m + 1`) base-`g` palindrome reconstructed from lower-half digits `f 0, …, f m`
(`f 0` outer digit, `f m` middle digit). -/
def mkOddPalindrome (g m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (2 * m + 1), f (min i (2 * m - i)) * g ^ i

/-- Definitional expansion of `mkOddPalindrome`. -/
theorem mkOddPalindrome_def (g m : ℕ) (f : ℕ → ℕ) :
    mkOddPalindrome g m f = ∑ i ∈ range (2 * m + 1), f (min i (2 * m - i)) * g ^ i := by rfl

/-- Exact positional digit formula for `mkOddPalindrome g m f` when `0 < g` and `∀ k ≤ m, f k < g`.
-/
theorem digit_mkOddPalindrome {g m : ℕ} {f : ℕ → ℕ} (hg : 0 < g) (hf : ∀ k ≤ m, f k < g) (i : ℕ) :
    digit g (mkOddPalindrome g m f) i =
      if i < 2 * m + 1 then f (min i (2 * m - i)) else 0 := by
  rw [mkOddPalindrome_def]
  exact digit_sum_range hg (fun j hj ↦ hf _ (by omega)) i

/-- When `2 ≤ g`, `1 ≤ f 0`, and `∀ k ≤ m, f k < g`, `mkOddPalindrome g m f` is a base-`g`
palindrome of exact digit length `2 * m + 1`. -/
theorem mkOddPalindrome_mem_basePalindromesOfLength {g m : ℕ} {f : ℕ → ℕ} (hg : 2 ≤ g)
    (hf0 : 1 ≤ f 0) (hf : ∀ k ≤ m, f k < g) :
    mkOddPalindrome g m f ∈ Nat.basePalindromesOfLength g (2 * m + 1) := by
  have hg0 : 0 < g := by omega
  rw [Nat.mem_basePalindromesOfLength_iff_digits_symm hg (by omega)]
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · rw [Nat.add_sub_cancel]
    have hd := digit_mkOddPalindrome hg0 hf (2 * m)
    rw [ite_eq_left_iff.mpr (by omega), show min (2 * m) (2 * m - 2 * m) = 0 by omega] at hd
    by_contra hlt
    rw [digit_eq_zero_of_lt (not_le.mp hlt)] at hd
    omega
  · rw [mkOddPalindrome_def]
    exact sum_range_digit_lt_pow fun j hj ↦ hf _ (by omega)
  · have hd1 := digit_mkOddPalindrome hg0 hf i
    have hd2 := digit_mkOddPalindrome hg0 hf (2 * m + 1 - 1 - i)
    simp only [hi, ↓reduceIte] at hd1
    rw [ite_eq_left_iff.mpr (by omega)] at hd2
    have hmin : min (2 * m + 1 - 1 - i) (2 * m - (2 * m + 1 - 1 - i)) = min i (2 * m - i) := by
      omega
    rw [← digit_def, ← digit_def, hd1, hd2, hmin]

/-- `mkOddPalindrome g m f` is a base-`g` palindrome whenever `2 ≤ g`, `1 ≤ f 0`, and
`∀ k ≤ m, f k < g`. -/
theorem isBaseGPalindrome_mkOddPalindrome {g m : ℕ} {f : ℕ → ℕ} (hg : 2 ≤ g)
    (hf0 : 1 ≤ f 0) (hf : ∀ k ≤ m, f k < g) :
    IsBaseGPalindrome g (mkOddPalindrome g m f) := by
  have hmem := mkOddPalindrome_mem_basePalindromesOfLength hg hf0 hf
  exact isBaseGPalindrome_of_isBasePalindrome
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg (by omega)).mp hmem).1

/-- Even-length (`2 * m`) base-`g` palindrome reconstructed from lower-half digits
`f 0, …, f (m - 1)` (`f 0` outer digit, `f (m - 1)` central pair). -/
def mkEvenPalindrome (g m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (2 * m), f (min i (2 * m - 1 - i)) * g ^ i

/-- Definitional expansion of `mkEvenPalindrome`. -/
theorem mkEvenPalindrome_def (g m : ℕ) (f : ℕ → ℕ) :
    mkEvenPalindrome g m f = ∑ i ∈ range (2 * m), f (min i (2 * m - 1 - i)) * g ^ i := by rfl

/-- Exact positional digit formula for `mkEvenPalindrome g m f` when `0 < g` and
`∀ k < m, f k < g`. -/
theorem digit_mkEvenPalindrome {g m : ℕ} {f : ℕ → ℕ} (hg : 0 < g) (hf : ∀ k < m, f k < g) (i : ℕ) :
    digit g (mkEvenPalindrome g m f) i =
      if i < 2 * m then f (min i (2 * m - 1 - i)) else 0 := by
  rw [mkEvenPalindrome_def]
  exact digit_sum_range hg (fun j hj ↦ hf _ (by omega)) i

/-- When `2 ≤ g`, `1 ≤ m`, `1 ≤ f 0`, and `∀ k < m, f k < g`, `mkEvenPalindrome g m f` is a
base-`g` palindrome of exact digit length `2 * m`. -/
theorem mkEvenPalindrome_mem_basePalindromesOfLength {g m : ℕ} {f : ℕ → ℕ} (hg : 2 ≤ g)
    (hm : 1 ≤ m) (hf0 : 1 ≤ f 0) (hf : ∀ k < m, f k < g) :
    mkEvenPalindrome g m f ∈ Nat.basePalindromesOfLength g (2 * m) := by
  have hg0 : 0 < g := by omega
  rw [Nat.mem_basePalindromesOfLength_iff_digits_symm hg (by omega)]
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · have hd := digit_mkEvenPalindrome hg0 hf (2 * m - 1)
    rw [ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 1) (2 * m - 1 - (2 * m - 1)) = 0 by omega] at hd
    by_contra hlt
    rw [digit_eq_zero_of_lt (not_le.mp hlt)] at hd
    omega
  · rw [mkEvenPalindrome_def]
    exact sum_range_digit_lt_pow fun j hj ↦ hf _ (by omega)
  · have hd1 := digit_mkEvenPalindrome hg0 hf i
    have hd2 := digit_mkEvenPalindrome hg0 hf (2 * m - 1 - i)
    simp only [hi, ↓reduceIte] at hd1
    rw [ite_eq_left_iff.mpr (by omega)] at hd2
    have hmin : min (2 * m - 1 - i) (2 * m - 1 - (2 * m - 1 - i)) = min i (2 * m - 1 - i) := by
      omega
    rw [← digit_def, ← digit_def, hd1, hd2, hmin]

/-- `mkEvenPalindrome g m f` is a base-`g` palindrome whenever `2 ≤ g`, `1 ≤ m`, `1 ≤ f 0`, and
`∀ k < m, f k < g`. -/
theorem isBaseGPalindrome_mkEvenPalindrome {g m : ℕ} {f : ℕ → ℕ} (hg : 2 ≤ g)
    (hm : 1 ≤ m) (hf0 : 1 ≤ f 0) (hf : ∀ k < m, f k < g) :
    IsBaseGPalindrome g (mkEvenPalindrome g m f) := by
  have hmem := mkEvenPalindrome_mem_basePalindromesOfLength hg hm hf0 hf
  exact isBaseGPalindrome_of_isBasePalindrome
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg (by omega)).mp hmem).1

/-- Two-digit palindrome constructor `(aa)_g = a * g + a`. -/
def pal2 (g a : ℕ) : ℕ :=
  a * g + a

/-- Definitional expansion of `pal2`. -/
theorem pal2_def (g a : ℕ) : pal2 g a = a * g + a := by rfl

/-- At `a = 0`, `pal2 g 0 = 0`. -/
@[simp]
theorem pal2_zero (g : ℕ) : pal2 g 0 = 0 := by simp [pal2_def]

/-- `pal2 g a` is a base-`g` palindrome for every `a < g` (`2 ≤ g`), including `a = 0`. -/
theorem isBaseGPalindrome_pal2 {g a : ℕ} (hg : 2 ≤ g) (ha : a < g) :
    IsBaseGPalindrome g (pal2 g a) := by
  rcases eq_zero_or_pos a with rfl | hapos
  · simpa using isBaseGPalindrome_zero hg
  · have heq : pal2 g a = mkEvenPalindrome g 1 (fun _ ↦ a) := by
      simp [pal2_def, mkEvenPalindrome_def, sum_range_succ]
      ring
    rw [heq]
    exact isBaseGPalindrome_mkEvenPalindrome hg le_rfl hapos fun _ _ ↦ ha

/-- Three-digit palindrome constructor `(aba)_g = a * g ^ 2 + b * g + a`. -/
def pal3 (g a b : ℕ) : ℕ :=
  a * g ^ 2 + b * g + a

/-- Definitional expansion of `pal3`. -/
theorem pal3_def (g a b : ℕ) : pal3 g a b = a * g ^ 2 + b * g + a := by rfl

/-- `pal3 g a b` is a base-`g` palindrome whenever `2 ≤ g`, `1 ≤ a`, `a < g`, and `b < g`. -/
theorem isBaseGPalindrome_pal3 {g a b : ℕ} (hg : 2 ≤ g) (ha1 : 1 ≤ a) (ha : a < g) (hb : b < g) :
    IsBaseGPalindrome g (pal3 g a b) := by
  have heq : pal3 g a b = mkOddPalindrome g 1 (fun k ↦ if k = 0 then a else b) := by
    simp [pal3_def, mkOddPalindrome_def, sum_range_succ]
    ring
  rw [heq]
  refine isBaseGPalindrome_mkOddPalindrome hg (by simp [ha1]) fun k _ ↦ ?_
  split_ifs <;> assumption

/-- Four-digit palindrome constructor `(abba)_g = a * g ^ 3 + b * g ^ 2 + b * g + a`. -/
def pal4 (g a b : ℕ) : ℕ :=
  a * g ^ 3 + b * g ^ 2 + b * g + a

/-- Definitional expansion of `pal4`. -/
theorem pal4_def (g a b : ℕ) : pal4 g a b = a * g ^ 3 + b * g ^ 2 + b * g + a := by rfl

/-- `pal4 g a b` is a base-`g` palindrome whenever `2 ≤ g`, `1 ≤ a`, `a < g`, and `b < g`. -/
theorem isBaseGPalindrome_pal4 {g a b : ℕ} (hg : 2 ≤ g) (ha1 : 1 ≤ a) (ha : a < g) (hb : b < g) :
    IsBaseGPalindrome g (pal4 g a b) := by
  have heq : pal4 g a b = mkEvenPalindrome g 2 (fun k ↦ if k = 0 then a else b) := by
    simp [pal4_def, mkEvenPalindrome_def, sum_range_succ]
    ring
  rw [heq]
  refine isBaseGPalindrome_mkEvenPalindrome hg (by decide) (by simp [ha1]) fun k _ ↦ ?_
  split_ifs <;> assumption

/-- Five-digit palindrome constructor `(abcba)_g = a * g ^ 4 + b * g ^ 3 + c * g ^ 2 + b * g + a`.
-/
def pal5 (g a b c : ℕ) : ℕ :=
  a * g ^ 4 + b * g ^ 3 + c * g ^ 2 + b * g + a

/-- Definitional expansion of `pal5`. -/
theorem pal5_def (g a b c : ℕ) :
    pal5 g a b c = a * g ^ 4 + b * g ^ 3 + c * g ^ 2 + b * g + a := by rfl

/-- `pal5 g a b c` is a base-`g` palindrome whenever `2 ≤ g`, `1 ≤ a`, `a < g`, `b < g`, and
`c < g`. -/
theorem isBaseGPalindrome_pal5 {g a b c : ℕ} (hg : 2 ≤ g) (ha1 : 1 ≤ a) (ha : a < g)
    (hb : b < g) (hc : c < g) : IsBaseGPalindrome g (pal5 g a b c) := by
  have heq : pal5 g a b c =
      mkOddPalindrome g 2 (fun k ↦ if k = 0 then a else if k = 1 then b else c) := by
    simp [pal5_def, mkOddPalindrome_def, sum_range_succ]
    ring
  rw [heq]
  refine isBaseGPalindrome_mkOddPalindrome hg (by simp [ha1]) fun k _ ↦ ?_
  split_ifs <;> assumption

/-- Six-digit palindrome constructor
`(abccba)_g = a * g ^ 5 + b * g ^ 4 + c * g ^ 3 + c * g ^ 2 + b * g + a`. -/
def pal6 (g a b c : ℕ) : ℕ :=
  a * g ^ 5 + b * g ^ 4 + c * g ^ 3 + c * g ^ 2 + b * g + a

/-- Definitional expansion of `pal6`. -/
theorem pal6_def (g a b c : ℕ) :
    pal6 g a b c = a * g ^ 5 + b * g ^ 4 + c * g ^ 3 + c * g ^ 2 + b * g + a := by rfl

/-- `pal6 g a b c` is a base-`g` palindrome whenever `2 ≤ g`, `1 ≤ a`, `a < g`, `b < g`, and
`c < g`. -/
theorem isBaseGPalindrome_pal6 {g a b c : ℕ} (hg : 2 ≤ g) (ha1 : 1 ≤ a) (ha : a < g)
    (hb : b < g) (hc : c < g) : IsBaseGPalindrome g (pal6 g a b c) := by
  have heq : pal6 g a b c =
      mkEvenPalindrome g 3 (fun k ↦ if k = 0 then a else if k = 1 then b else c) := by
    simp [pal6_def, mkEvenPalindrome_def, sum_range_succ]
    ring
  rw [heq]
  refine isBaseGPalindrome_mkEvenPalindrome hg (by decide) (by simp [ha1]) fun k _ ↦ ?_
  split_ifs <;> assumption

/-! ### Initial Type Classification (Types A.1–A.6 and B.1–B.7) and Special/Normal Numbers -/

/-- Thirteen-way initial configuration type classifying positive integers with at least `3`
base-`g` digits into Types A.1–A.6 and B.1–B.7. -/
inductive PalindromeType
  | A1 | A2 | A3 | A4 | A5 | A6
  | B1 | B2 | B3 | B4 | B5 | B6 | B7
  deriving DecidableEq, Repr

/-- Boolean indicator of Type A (`A1` through `A6`). -/
def PalindromeType.isTypeA : PalindromeType → Bool
  | .A1 | .A2 | .A3 | .A4 | .A5 | .A6 => true
  | .B1 | .B2 | .B3 | .B4 | .B5 | .B6 | .B7 => false

/-- Boolean indicator of Type B (`B1` through `B7`), complementary to `isTypeA`. -/
def PalindromeType.isTypeB (t : PalindromeType) : Bool :=
  !t.isTypeA

@[simp] theorem PalindromeType.isTypeA_A1 : PalindromeType.A1.isTypeA = true := by rfl
@[simp] theorem PalindromeType.isTypeA_A2 : PalindromeType.A2.isTypeA = true := by rfl
@[simp] theorem PalindromeType.isTypeA_A3 : PalindromeType.A3.isTypeA = true := by rfl
@[simp] theorem PalindromeType.isTypeA_A4 : PalindromeType.A4.isTypeA = true := by rfl
@[simp] theorem PalindromeType.isTypeA_A5 : PalindromeType.A5.isTypeA = true := by rfl
@[simp] theorem PalindromeType.isTypeA_A6 : PalindromeType.A6.isTypeA = true := by rfl
@[simp] theorem PalindromeType.isTypeA_B1 : PalindromeType.B1.isTypeA = false := by rfl
@[simp] theorem PalindromeType.isTypeA_B2 : PalindromeType.B2.isTypeA = false := by rfl
@[simp] theorem PalindromeType.isTypeA_B3 : PalindromeType.B3.isTypeA = false := by rfl
@[simp] theorem PalindromeType.isTypeA_B4 : PalindromeType.B4.isTypeA = false := by rfl
@[simp] theorem PalindromeType.isTypeA_B5 : PalindromeType.B5.isTypeA = false := by rfl
@[simp] theorem PalindromeType.isTypeA_B6 : PalindromeType.B6.isTypeA = false := by rfl
@[simp] theorem PalindromeType.isTypeA_B7 : PalindromeType.B7.isTypeA = false := by rfl

@[simp]
theorem PalindromeType.isTypeB_eq_not_isTypeA (t : PalindromeType) :
    t.isTypeB = !t.isTypeA := by rfl

/-- Assigns a `PalindromeType` to `n` in base `g` from its three leading digits
`δ_{l-1}, δ_{l-2}, δ_{l-3}` and trailing digit `δ_0` (ordering `B7` before `B2` and `B4` before
`B6` on the two overlapping Type B boundary tuples so all thirteen constructors are reachable). -/
def classifyType (g n : ℕ) : PalindromeType :=
  let l := (Nat.digits g n).length
  let dl1 := digit g n (l - 1)
  let dl2 := digit g n (l - 2)
  let dl3 := digit g n (l - 3)
  let d0 := digit g n 0
  if 3 ≤ dl2 then
    if modDigit g ((d0 : ℤ) - (dl1 : ℤ) - (dl2 : ℤ) + 1) ≠ 0 then .A1 else .A2
  else if dl1 ≠ 1 then
    if modDigit g ((d0 : ℤ) - (dl1 : ℤ) + 2) ≠ 0 then .A3 else .A4
  else if dl2 = 0 ∧ dl3 ≤ 3 ∧ modDigit g ((d0 : ℤ) - (dl3 : ℤ)) ≠ 0 then .A5
  else if dl2 = 0 ∧ dl3 ≤ 2 ∧ modDigit g ((d0 : ℤ) - (dl3 : ℤ)) = 0 then .A6
  else if 4 ≤ dl3 ∧ modDigit g ((d0 : ℤ) - (dl3 : ℤ)) ≠ 0 then .B1
  else if (dl2 = 1 ∨ dl2 = 2) ∧ dl3 = 3 ∧ d0 = 3 then .B7
  else if 3 ≤ dl3 ∧ modDigit g ((d0 : ℤ) - (dl3 : ℤ)) = 0 then .B2
  else if (dl2 = 1 ∨ dl2 = 2) ∧ dl3 ≤ 1 ∧ d0 = 0 then .B3
  else if (dl2 = 1 ∨ dl2 = 2) ∧ (dl3 = 2 ∨ dl3 = 3) ∧ d0 = 0 then .B4
  else if (dl2 = 1 ∨ dl2 = 2) ∧ dl3 ≤ 2 ∧ d0 ≠ 0 then .B5
  else .B6

/-- Exact per-type digit conditions satisfied by `classifyType g n` whenever `5 ≤ g` and
`3 ≤ (Nat.digits g n).length`. -/
theorem classifyType_spec {g n : ℕ} (hg : 5 ≤ g) (hl : 3 ≤ (Nat.digits g n).length) :
    let l := (Nat.digits g n).length
    let dl1 := digit g n (l - 1)
    let dl2 := digit g n (l - 2)
    let dl3 := digit g n (l - 3)
    let d0 := digit g n 0
    match classifyType g n with
    | .A1 => 3 ≤ dl2 ∧ modDigit g ((d0 : ℤ) - (dl1 : ℤ) - (dl2 : ℤ) + 1) ≠ 0
    | .A2 => 3 ≤ dl2 ∧ modDigit g ((d0 : ℤ) - (dl1 : ℤ) - (dl2 : ℤ) + 1) = 0
    | .A3 => dl2 ≤ 2 ∧ dl1 ≠ 1 ∧ modDigit g ((d0 : ℤ) - (dl1 : ℤ) + 2) ≠ 0
    | .A4 => dl2 ≤ 2 ∧ dl1 ≠ 1 ∧ modDigit g ((d0 : ℤ) - (dl1 : ℤ) + 2) = 0
    | .A5 => dl1 = 1 ∧ dl2 = 0 ∧ dl3 ≤ 3 ∧ modDigit g ((d0 : ℤ) - (dl3 : ℤ)) ≠ 0
    | .A6 => dl1 = 1 ∧ dl2 = 0 ∧ dl3 ≤ 2 ∧ modDigit g ((d0 : ℤ) - (dl3 : ℤ)) = 0
    | .B1 => dl1 = 1 ∧ dl2 ≤ 2 ∧ 4 ≤ dl3 ∧ modDigit g ((d0 : ℤ) - (dl3 : ℤ)) ≠ 0
    | .B2 => dl1 = 1 ∧ dl2 ≤ 2 ∧ 3 ≤ dl3 ∧ modDigit g ((d0 : ℤ) - (dl3 : ℤ)) = 0
    | .B3 => dl1 = 1 ∧ (dl2 = 1 ∨ dl2 = 2) ∧ dl3 ≤ 1 ∧ d0 = 0
    | .B4 => dl1 = 1 ∧ (dl2 = 1 ∨ dl2 = 2) ∧ (dl3 = 2 ∨ dl3 = 3) ∧ d0 = 0
    | .B5 => dl1 = 1 ∧ (dl2 = 1 ∨ dl2 = 2) ∧ dl3 ≤ 2 ∧ d0 ≠ 0
    | .B6 => dl1 = 1 ∧ (dl2 = 1 ∨ dl2 = 2) ∧ dl3 = 3 ∧ modDigit g ((d0 : ℤ) - 3) ≠ 0
    | .B7 => dl1 = 1 ∧ (dl2 = 1 ∨ dl2 = 2) ∧ dl3 = 3 ∧ d0 = 3 := by
  have hn_pos : 0 < n := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, Nat.digits_zero, List.length_nil] at hl
    omega
  have hdl1_pos : 1 ≤ digit g n ((Nat.digits g n).length - 1) :=
    digit_length_sub_one_pos (Nat.le_trans (by decide) hg) hn_pos
  dsimp only [classifyType]
  set l := (Nat.digits g n).length
  set dl1 := digit g n (l - 1)
  set dl2 := digit g n (l - 2)
  set dl3 := digit g n (l - 3)
  set d0 := digit g n 0
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  · exact ⟨h1, h2⟩
  · exact ⟨h1, not_ne_iff.mp h2⟩
  · exact ⟨by omega, h3, h4⟩
  · exact ⟨by omega, h3, not_ne_iff.mp h4⟩
  · exact ⟨by omega, h5.1, h5.2.1, h5.2.2⟩
  · exact ⟨by omega, h6.1, h6.2.1, h6.2.2⟩
  · exact ⟨by omega, by omega, h7.1, h7.2⟩
  · exact ⟨by omega, h8.1, h8.2.1, h8.2.2⟩
  · exact ⟨by omega, by omega, h9.1, h9.2⟩
  · exact ⟨by omega, h10.1, h10.2.1, h10.2.2⟩
  · exact ⟨by omega, h11.1, h11.2.1, h11.2.2⟩
  · exact ⟨by omega, h12.1, h12.2.1, h12.2.2⟩
  · have hdl1_eq : dl1 = 1 := by omega
    have hdl2_nz : dl2 ≠ 0 := by
      intro hz
      rcases le_or_gt dl3 2 with hle2 | hgt2
      · by_cases hm : modDigit g ((d0 : ℤ) - (dl3 : ℤ)) = 0
        · exact h6 ⟨hz, hle2, hm⟩
        · exact h5 ⟨hz, by omega, hm⟩
      · rcases eq_or_ne dl3 3 with h3eq | h3ne
        · by_cases hm : modDigit g ((d0 : ℤ) - (dl3 : ℤ)) = 0
          · exact h9 ⟨by omega, hm⟩
          · exact h5 ⟨hz, by omega, hm⟩
        · by_cases hm : modDigit g ((d0 : ℤ) - (dl3 : ℤ)) = 0
          · exact h9 ⟨by omega, hm⟩
          · exact h7 ⟨by omega, hm⟩
    have hdl2_or : dl2 = 1 ∨ dl2 = 2 := by omega
    have hdl3_lt4 : dl3 < 4 := by
      by_contra hge4
      by_cases hm : modDigit g ((d0 : ℤ) - (dl3 : ℤ)) = 0
      · exact h9 ⟨by omega, hm⟩
      · exact h7 ⟨by omega, hm⟩
    have hdl3_gt2 : 2 < dl3 := by
      by_contra hle2
      rcases eq_or_ne d0 0 with hd0 | hd0
      · rcases le_or_gt dl3 1 with hle1 | hgt1
        · exact h10 ⟨hdl2_or, hle1, hd0⟩
        · exact h11 ⟨hdl2_or, Or.inl (by omega), hd0⟩
      · exact h12 ⟨hdl2_or, by omega, hd0⟩
    have hdl3_eq : dl3 = 3 := by omega
    have hm_nz : modDigit g ((d0 : ℤ) - 3) ≠ 0 := by
      intro hm0
      exact h9 ⟨by omega, by simpa [hdl3_eq] using hm0⟩
    exact ⟨hdl1_eq, hdl2_or, hdl3_eq, hm_nz⟩

/-- Digit length of the associated leading palindrome `p₁` (`l - 1` for Types A.5 and A.6, and
`l` for all remaining types). -/
def assocP1Len (g n : ℕ) : ℕ :=
  match classifyType g n with
  | .A5 | .A6 => (Nat.digits g n).length - 1
  | _ => (Nat.digits g n).length

/-- Definitional expansion of `assocP1Len`. -/
theorem assocP1Len_def (g n : ℕ) :
    assocP1Len g n =
      match classifyType g n with
      | .A5 | .A6 => (Nat.digits g n).length - 1
      | _ => (Nat.digits g n).length := by rfl

/-- Initial digit `x₁` of `p₁` prescribed by the type table (the outer digit of `p₁` for Type A,
and the second digit of `p₁` adjacent to outer digit `1` for Type B). -/
def initX1 (g n : ℕ) : ℕ :=
  let l := (Nat.digits g n).length
  let dl1 := digit g n (l - 1)
  let dl2 := digit g n (l - 2)
  match classifyType g n with
  | .A1 | .A2 => dl1
  | .A3 | .A4 => dl1 - 1
  | .A5 | .A6 => g - 1
  | .B1 | .B2 | .B4 | .B6 | .B7 => dl2
  | .B3 | .B5 => dl2 - 1

/-- Definitional expansion of `initX1`. -/
theorem initX1_def (g n : ℕ) :
    initX1 g n =
      let l := (Nat.digits g n).length
      let dl1 := digit g n (l - 1)
      let dl2 := digit g n (l - 2)
      match classifyType g n with
      | .A1 | .A2 => dl1
      | .A3 | .A4 => dl1 - 1
      | .A5 | .A6 => g - 1
      | .B1 | .B2 | .B4 | .B6 | .B7 => dl2
      | .B3 | .B5 => dl2 - 1 := by rfl

/-- Initial outer digit `y₁` of `p₂` prescribed by the type table. -/
def initY1 (g n : ℕ) : ℕ :=
  let l := (Nat.digits g n).length
  let dl2 := digit g n (l - 2)
  let dl3 := digit g n (l - 3)
  match classifyType g n with
  | .A1 => dl2 - 1
  | .A2 => dl2 - 2
  | .A3 | .B5 => g - 1
  | .A4 | .B3 => g - 2
  | .A5 => dl3 + 1
  | .A6 => dl3 + 2
  | .B1 => dl3 - 1
  | .B2 => dl3 - 2
  | .B4 | .B7 => 1
  | .B6 => 2

/-- Definitional expansion of `initY1`. -/
theorem initY1_def (g n : ℕ) :
    initY1 g n =
      let l := (Nat.digits g n).length
      let dl2 := digit g n (l - 2)
      let dl3 := digit g n (l - 3)
      match classifyType g n with
      | .A1 => dl2 - 1
      | .A2 => dl2 - 2
      | .A3 | .B5 => g - 1
      | .A4 | .B3 => g - 2
      | .A5 => dl3 + 1
      | .A6 => dl3 + 2
      | .B1 => dl3 - 1
      | .B2 => dl3 - 2
      | .B4 | .B7 => 1
      | .B6 => 2 := by rfl

/-- Initial outer digit `z₁` of `p₃` prescribed by the type table. -/
def initZ1 (g n : ℕ) : ℕ :=
  let l := (Nat.digits g n).length
  let dl1 := digit g n (l - 1)
  let dl2 := digit g n (l - 2)
  let dl3 := digit g n (l - 3)
  let d0 := digit g n 0
  match classifyType g n with
  | .A1 => modDigit g ((d0 : ℤ) - (dl1 : ℤ) - (dl2 : ℤ) + 1)
  | .A2 | .A4 | .B2 | .B3 | .B7 => 1
  | .A3 => modDigit g ((d0 : ℤ) - (dl1 : ℤ) + 2)
  | .A5 | .B1 => modDigit g ((d0 : ℤ) - (dl3 : ℤ))
  | .A6 => g - 1
  | .B4 => g - 2
  | .B5 => d0
  | .B6 => modDigit g ((d0 : ℤ) - 3)

/-- Definitional expansion of `initZ1`. -/
theorem initZ1_def (g n : ℕ) :
    initZ1 g n =
      let l := (Nat.digits g n).length
      let dl1 := digit g n (l - 1)
      let dl2 := digit g n (l - 2)
      let dl3 := digit g n (l - 3)
      let d0 := digit g n 0
      match classifyType g n with
      | .A1 => modDigit g ((d0 : ℤ) - (dl1 : ℤ) - (dl2 : ℤ) + 1)
      | .A2 | .A4 | .B2 | .B3 | .B7 => 1
      | .A3 => modDigit g ((d0 : ℤ) - (dl1 : ℤ) + 2)
      | .A5 | .B1 => modDigit g ((d0 : ℤ) - (dl3 : ℤ))
      | .A6 => g - 1
      | .B4 => g - 2
      | .B5 => d0
      | .B6 => modDigit g ((d0 : ℤ) - 3) := by rfl

private lemma nat_mod_eq_of_int_emod_eq {g S d : ℕ} (hd : d < g)
    (h : ((S : ℤ) - (d : ℤ)) % (g : ℤ) = 0) : S % g = d := by
  have hdvd : (g : ℤ) ∣ (S : ℤ) - (d : ℤ) := Int.dvd_of_emod_eq_zero h
  obtain ⟨k, hk⟩ := hdvd
  have hS : (S : ℤ) = (d : ℤ) + (g : ℤ) * k := by linarith
  have hmod : (S : ℤ) % (g : ℤ) = (d : ℤ) := by
    rw [hS, mul_comm (g : ℤ) k, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Nat.cast_nonneg d) (Nat.cast_lt.mpr hd)]
  exact Nat.cast_inj (R := ℤ) |>.mp (by simpa [Int.natCast_emod] using hmod)

/-- Initial-digit validity and units-column congruence for Type A (`5 ≤ g`, `3 ≤ l`):
`initX1`, `initY1`, and `initZ1` are nonzero digits in `{1, …, g - 1}` summing to `δ_0` mod `g`. -/
theorem typeA_init_valid {g n : ℕ} (hg : 5 ≤ g) (hl : 3 ≤ (Nat.digits g n).length)
    (hA : (classifyType g n).isTypeA = true) :
    (1 ≤ initX1 g n ∧ initX1 g n < g) ∧
      (1 ≤ initY1 g n ∧ initY1 g n < g) ∧
      (1 ≤ initZ1 g n ∧ initZ1 g n < g) ∧
      (initX1 g n + initY1 g n + initZ1 g n) % g = digit g n 0 := by
  have hg0 : 0 < g := by omega
  have hn_pos : 0 < n := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, Nat.digits_zero, List.length_nil] at hl
    omega
  have hspec := classifyType_spec hg hl
  rw [initX1_def, initY1_def, initZ1_def]
  dsimp only at hspec ⊢
  have hdl1_pos : 1 ≤ digit g n ((Nat.digits g n).length - 1) :=
    digit_length_sub_one_pos (by omega) hn_pos
  set l := (Nat.digits g n).length
  have hdl1_lt : digit g n (l - 1) < g := digit_lt hg0 n (l - 1)
  have hdl2_lt : digit g n (l - 2) < g := digit_lt hg0 n (l - 2)
  have hdl3_lt : digit g n (l - 3) < g := digit_lt hg0 n (l - 3)
  have hd0_lt : digit g n 0 < g := digit_lt hg0 n 0
  cases hc : classifyType g n <;>
    first | (rw [hc] at hA; exact Bool.noConfusion hA) | (clear hA; simp only [hc] at hspec ⊢)
  · -- A1
    obtain ⟨h1, h2⟩ := hspec
    have hz_lt : modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 1) : ℤ) -
        (digit g n (l - 2) : ℤ) + 1) < g := modDigit_lt hg0 _
    refine ⟨⟨hdl1_pos, hdl1_lt⟩, ⟨by omega, by omega⟩, ⟨by omega, hz_lt⟩, ?_⟩
    apply nat_mod_eq_of_int_emod_eq hd0_lt
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp
      (rfl : modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 1) : ℤ) -
        (digit g n (l - 2) : ℤ) + 1) = _)
    push_cast [Nat.cast_sub (by omega : 1 ≤ digit g n (l - 2))]
    have hmul : ((digit g n (l - 1) : ℤ) + ((digit g n (l - 2) : ℤ) - 1) +
        (modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 1) : ℤ) -
          (digit g n (l - 2) : ℤ) + 1) : ℤ) - (digit g n 0 : ℤ)) = -k * (g : ℤ) := by linarith
    rw [hmul, Int.mul_emod_left]
  · -- A2
    obtain ⟨h1, h2⟩ := hspec
    refine ⟨⟨hdl1_pos, hdl1_lt⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    apply nat_mod_eq_of_int_emod_eq hd0_lt
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp h2
    simp only [Nat.cast_zero, zero_add] at hk
    push_cast [Nat.cast_sub (by omega : 2 ≤ digit g n (l - 2))]
    have hmul : ((digit g n (l - 1) : ℤ) + ((digit g n (l - 2) : ℤ) - 2) + 1 -
        (digit g n 0 : ℤ)) = -k * (g : ℤ) := by linarith
    rw [hmul, Int.mul_emod_left]
  · -- A3
    obtain ⟨h1, h2, h3⟩ := hspec
    have hz_lt : modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 1) : ℤ) + 2) < g :=
      modDigit_lt hg0 _
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, hz_lt⟩, ?_⟩
    apply nat_mod_eq_of_int_emod_eq hd0_lt
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp
      (rfl : modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 1) : ℤ) + 2) = _)
    push_cast [Nat.cast_sub (by omega : 1 ≤ digit g n (l - 1)),
      Nat.cast_sub (by omega : 1 ≤ g)]
    have hmul : (((digit g n (l - 1) : ℤ) - 1) + ((g : ℤ) - 1) +
        (modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 1) : ℤ) + 2) : ℤ) -
        (digit g n 0 : ℤ)) = (1 - k) * (g : ℤ) := by linarith
    rw [hmul, Int.mul_emod_left]
  · -- A4
    obtain ⟨h1, h2, h3⟩ := hspec
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    apply nat_mod_eq_of_int_emod_eq hd0_lt
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp h3
    simp only [Nat.cast_zero, zero_add] at hk
    push_cast [Nat.cast_sub (by omega : 1 ≤ digit g n (l - 1)),
      Nat.cast_sub (by omega : 2 ≤ g)]
    have hmul : (((digit g n (l - 1) : ℤ) - 1) + ((g : ℤ) - 2) + 1 -
        (digit g n 0 : ℤ)) = (1 - k) * (g : ℤ) := by linarith
    rw [hmul, Int.mul_emod_left]
  · -- A5
    obtain ⟨_, _, h3, h4⟩ := hspec
    have hz_lt : modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 3) : ℤ)) < g :=
      modDigit_lt hg0 _
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, hz_lt⟩, ?_⟩
    apply nat_mod_eq_of_int_emod_eq hd0_lt
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp
      (rfl : modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 3) : ℤ)) = _)
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)]
    have hmul : (((g : ℤ) - 1) + ((digit g n (l - 3) : ℤ) + 1) +
        (modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 3) : ℤ)) : ℤ) -
        (digit g n 0 : ℤ)) = (1 - k) * (g : ℤ) := by linarith
    rw [hmul, Int.mul_emod_left]
  · -- A6
    obtain ⟨_, _, h3, h4⟩ := hspec
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    apply nat_mod_eq_of_int_emod_eq hd0_lt
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp h4
    simp only [Nat.cast_zero, zero_add] at hk
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)]
    have hmul : (((g : ℤ) - 1) + ((digit g n (l - 3) : ℤ) + 2) + ((g : ℤ) - 1) -
        (digit g n 0 : ℤ)) = (2 - k) * (g : ℤ) := by linarith
    rw [hmul, Int.mul_emod_left]

/-- Initial-digit validity and units-column congruence for Type B (`5 ≤ g`, `3 ≤ l`):
`initX1 ≤ 2`, `initY1, initZ1 ∈ {1, …, g - 1}`, `(1 + initY1 + initZ1) % g = δ_0`, and `δ_{l-1} = 1`
(matching the outer digit `1` of `p₁`). -/
theorem typeB_init_valid {g n : ℕ} (hg : 5 ≤ g) (hl : 3 ≤ (Nat.digits g n).length)
    (hB : (classifyType g n).isTypeB = true) :
    initX1 g n ≤ 2 ∧
      (1 ≤ initY1 g n ∧ initY1 g n < g) ∧
      (1 ≤ initZ1 g n ∧ initZ1 g n < g) ∧
      (1 + initY1 g n + initZ1 g n) % g = digit g n 0 ∧
      digit g n ((Nat.digits g n).length - 1) = 1 := by
  have hg0 : 0 < g := by omega
  have hspec := classifyType_spec hg hl
  rw [initX1_def, initY1_def, initZ1_def]
  dsimp only at hspec ⊢
  set l := (Nat.digits g n).length
  have hdl3_lt : digit g n (l - 3) < g := digit_lt hg0 n (l - 3)
  have hd0_lt : digit g n 0 < g := digit_lt hg0 n 0
  cases hc : classifyType g n <;>
    first | (rw [hc] at hB; exact Bool.noConfusion hB) | (clear hB; simp only [hc] at hspec ⊢)
  · -- B1
    obtain ⟨h1, h2, h3, h4⟩ := hspec
    have hz_lt : modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 3) : ℤ)) < g :=
      modDigit_lt hg0 _
    refine ⟨h2, ⟨by omega, by omega⟩, ⟨by omega, hz_lt⟩, ?_, h1⟩
    apply nat_mod_eq_of_int_emod_eq hd0_lt
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp
      (rfl : modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 3) : ℤ)) = _)
    push_cast [Nat.cast_sub (by omega : 1 ≤ digit g n (l - 3))]
    have hmul : (1 + ((digit g n (l - 3) : ℤ) - 1) +
        (modDigit g ((digit g n 0 : ℤ) - (digit g n (l - 3) : ℤ)) : ℤ) -
        (digit g n 0 : ℤ)) = -k * (g : ℤ) := by linarith
    rw [hmul, Int.mul_emod_left]
  · -- B2
    obtain ⟨h1, h2, h3, h4⟩ := hspec
    refine ⟨h2, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, h1⟩
    apply nat_mod_eq_of_int_emod_eq hd0_lt
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp h4
    simp only [Nat.cast_zero, zero_add] at hk
    push_cast [Nat.cast_sub (by omega : 2 ≤ digit g n (l - 3))]
    have hmul : (1 + ((digit g n (l - 3) : ℤ) - 2) + 1 - (digit g n 0 : ℤ)) =
        -k * (g : ℤ) := by linarith
    rw [hmul, Int.mul_emod_left]
  · -- B3
    obtain ⟨h1, h2, _, h4⟩ := hspec
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, h1⟩
    rw [h4, show 1 + (g - 2) + 1 = g by omega, Nat.mod_self]
  · -- B4
    obtain ⟨h1, h2, _, h4⟩ := hspec
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, h1⟩
    rw [h4, show 1 + 1 + (g - 2) = g by omega, Nat.mod_self]
  · -- B5
    obtain ⟨h1, h2, _, h4⟩ := hspec
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, hd0_lt⟩, ?_, h1⟩
    rw [show 1 + (g - 1) + digit g n 0 = digit g n 0 + g by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd0_lt]
  · -- B6
    obtain ⟨h1, h2, _, h4⟩ := hspec
    have hz_lt : modDigit g ((digit g n 0 : ℤ) - 3) < g := modDigit_lt hg0 _
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, hz_lt⟩, ?_, h1⟩
    apply nat_mod_eq_of_int_emod_eq hd0_lt
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp
      (rfl : modDigit g ((digit g n 0 : ℤ) - 3) = _)
    push_cast
    have hmul : (3 + (modDigit g ((digit g n 0 : ℤ) - 3) : ℤ) - (digit g n 0 : ℤ)) =
        -k * (g : ℤ) := by linarith
    rw [hmul, Int.mul_emod_left]
  · -- B7
    obtain ⟨h1, h2, _, h4⟩ := hspec
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, h1⟩
    rw [h4, Nat.mod_eq_of_lt (by omega : 3 < g)]

/-- Unified top-column propagation for Type A (`5 ≤ g`, `4 ≤ (Nat.digits g n).length`): for
`L = assocP1Len g n`, choosing `x₂ = D(δ_{L-2} - y₁ - c)` with `c ∈ {0, 1}` yields column-`L - 2`
sum congruent to `δ_{L-2}` mod `g`, column-`L - 1` sum `(x₁ + c_top) % g = δ_{L-1}`, and carry
`(x₁ + c_top) / g = δ_L` (`0` for A.1–A.4, `1` for A.5–A.6), with `n < g ^ (L + 1)`. -/
theorem typeA_top_columns {g n c : ℕ} (hg : 5 ≤ g) (hl : 4 ≤ (Nat.digits g n).length)
    (hA : (classifyType g n).isTypeA = true) (hc_le : c ≤ 1) :
    let L := assocP1Len g n
    let x2 := modDigit g ((digit g n (L - 2) : ℤ) - (initY1 g n : ℤ) - (c : ℤ))
    let c_top := (x2 + initY1 g n + c) / g
    x2 < g ∧
      (x2 + initY1 g n + c) % g = digit g n (L - 2) ∧
      (initX1 g n + c_top) % g = digit g n (L - 1) ∧
      (initX1 g n + c_top) / g = digit g n L ∧
      n < g ^ (L + 1) := by
  have hg0 : 0 < g := by omega
  have hn_pos : 0 < n := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, Nat.digits_zero, List.length_nil] at hl
    omega
  have hl3_ge : 3 ≤ (Nat.digits g n).length := le_trans (by decide) hl
  have hspec := classifyType_spec hg hl3_ge
  have hdl1_pos : 1 ≤ digit g n ((Nat.digits g n).length - 1) :=
    digit_length_sub_one_pos (by omega) hn_pos
  obtain ⟨_, hn_lt⟩ :=
    (Nat.length_digits_eq_iff (by omega) (le_trans (by decide) hl)).mp
      (rfl : (Nat.digits g n).length = _)
  rw [assocP1Len_def, initX1_def, initY1_def]
  dsimp only at hspec ⊢
  set l := (Nat.digits g n).length
  have hdl1_lt : digit g n (l - 1) < g := digit_lt hg0 n (l - 1)
  have hdl2_lt : digit g n (l - 2) < g := digit_lt hg0 n (l - 2)
  have hdl3_lt : digit g n (l - 3) < g := digit_lt hg0 n (l - 3)
  have hdl_zero : digit g n l = 0 := digit_eq_zero_of_lt hn_lt
  cases htype : classifyType g n <;>
    first | (rw [htype] at hA; exact Bool.noConfusion hA) | (clear hA; simp only [htype] at hspec ⊢)
  · -- A1
    obtain ⟨h1, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 2) : ℤ) - (digit g n (l - 2) - 1 : ℕ) - (c : ℤ)) =
        1 - c := by
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    rw [hx2]
    have hsum : 1 - c + (digit g n (l - 2) - 1) + c = digit g n (l - 2) := by omega
    rw [hsum, Nat.div_eq_of_lt hdl2_lt, Nat.mod_eq_of_lt hdl2_lt, Nat.add_zero,
      Nat.mod_eq_of_lt hdl1_lt, Nat.div_eq_of_lt hdl1_lt, hdl_zero]
    exact ⟨by omega, rfl, rfl, rfl, hn_lt.trans (Nat.pow_lt_pow_right (by omega) (by omega))⟩
  · -- A2
    obtain ⟨h1, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 2) : ℤ) - (digit g n (l - 2) - 2 : ℕ) - (c : ℤ)) =
        2 - c := by
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    rw [hx2]
    have hsum : 2 - c + (digit g n (l - 2) - 2) + c = digit g n (l - 2) := by omega
    rw [hsum, Nat.div_eq_of_lt hdl2_lt, Nat.mod_eq_of_lt hdl2_lt, Nat.add_zero,
      Nat.mod_eq_of_lt hdl1_lt, Nat.div_eq_of_lt hdl1_lt, hdl_zero]
    exact ⟨by omega, rfl, rfl, rfl, hn_lt.trans (Nat.pow_lt_pow_right (by omega) (by omega))⟩
  · -- A3
    obtain ⟨h1, h2, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 2) : ℤ) - (g - 1 : ℕ) - (c : ℤ)) =
        digit g n (l - 2) + 1 - c :=
      (modDigit_eq_iff hg0).mpr ⟨by omega, -1, by omega⟩
    rw [hx2]
    have hsum : digit g n (l - 2) + 1 - c + (g - 1) + c = digit g n (l - 2) + g := by omega
    have hctop : (digit g n (l - 2) + g) / g = 1 := by
      rw [Nat.add_div_right _ hg0, Nat.div_eq_of_lt hdl2_lt, Nat.zero_add]
    have hm : (digit g n (l - 2) + g) % g = digit g n (l - 2) := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hdl2_lt]
    rw [hsum, hctop, hm, show digit g n (l - 1) - 1 + 1 = digit g n (l - 1) by omega,
      Nat.mod_eq_of_lt hdl1_lt, Nat.div_eq_of_lt hdl1_lt, hdl_zero]
    exact ⟨by omega, rfl, rfl, rfl, hn_lt.trans (Nat.pow_lt_pow_right (by omega) (by omega))⟩
  · -- A4
    obtain ⟨h1, h2, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 2) : ℤ) - (g - 2 : ℕ) - (c : ℤ)) =
        digit g n (l - 2) + 2 - c :=
      (modDigit_eq_iff hg0).mpr ⟨by omega, -1, by omega⟩
    rw [hx2]
    have hsum : digit g n (l - 2) + 2 - c + (g - 2) + c = digit g n (l - 2) + g := by omega
    have hctop : (digit g n (l - 2) + g) / g = 1 := by
      rw [Nat.add_div_right _ hg0, Nat.div_eq_of_lt hdl2_lt, Nat.zero_add]
    have hm : (digit g n (l - 2) + g) % g = digit g n (l - 2) := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hdl2_lt]
    rw [hsum, hctop, hm, show digit g n (l - 1) - 1 + 1 = digit g n (l - 1) by omega,
      Nat.mod_eq_of_lt hdl1_lt, Nat.div_eq_of_lt hdl1_lt, hdl_zero]
    exact ⟨by omega, rfl, rfl, rfl, hn_lt.trans (Nat.pow_lt_pow_right (by omega) (by omega))⟩
  · -- A5
    obtain ⟨h1, h2, h3, _⟩ := hspec
    have hl3 : l - 1 - 2 = l - 3 := by omega
    have hl2 : l - 1 - 1 = l - 2 := by omega
    have hl1 : l - 1 + 1 = l := by omega
    rw [hl3, hl2, hl1]
    have hx2 : modDigit g ((digit g n (l - 3) : ℤ) - (digit g n (l - 3) + 1 : ℕ) - (c : ℤ)) =
        g - 1 - c :=
      (modDigit_eq_iff hg0).mpr ⟨by omega, -1, by omega⟩
    rw [hx2]
    have hsum : g - 1 - c + (digit g n (l - 3) + 1) + c = digit g n (l - 3) + g := by omega
    have hctop : (digit g n (l - 3) + g) / g = 1 := by
      rw [Nat.add_div_right _ hg0, Nat.div_eq_of_lt hdl3_lt, Nat.zero_add]
    have hm : (digit g n (l - 3) + g) % g = digit g n (l - 3) := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hdl3_lt]
    rw [hsum, hctop, hm, show g - 1 + 1 = g by omega, Nat.mod_self, Nat.div_self hg0, h2, h1]
    exact ⟨by omega, rfl, rfl, rfl, hn_lt⟩
  · -- A6
    obtain ⟨h1, h2, h3, _⟩ := hspec
    have hl3 : l - 1 - 2 = l - 3 := by omega
    have hl2 : l - 1 - 1 = l - 2 := by omega
    have hl1 : l - 1 + 1 = l := by omega
    rw [hl3, hl2, hl1]
    have hx2 : modDigit g ((digit g n (l - 3) : ℤ) - (digit g n (l - 3) + 2 : ℕ) - (c : ℤ)) =
        g - 2 - c :=
      (modDigit_eq_iff hg0).mpr ⟨by omega, -1, by omega⟩
    rw [hx2]
    have hsum : g - 2 - c + (digit g n (l - 3) + 2) + c = digit g n (l - 3) + g := by omega
    have hctop : (digit g n (l - 3) + g) / g = 1 := by
      rw [Nat.add_div_right _ hg0, Nat.div_eq_of_lt hdl3_lt, Nat.zero_add]
    have hm : (digit g n (l - 3) + g) % g = digit g n (l - 3) := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hdl3_lt]
    rw [hsum, hctop, hm, show g - 1 + 1 = g by omega, Nat.mod_self, Nat.div_self hg0, h2, h1]
    exact ⟨by omega, rfl, rfl, rfl, hn_lt⟩

/-- Unified top-column propagation and `x₂ ≤ 3` bound for Type B (`5 ≤ g`,
`4 ≤ (Nat.digits g n).length`): choosing `x₂ = D(δ_{l-3} - y₁ - c)` with `c ∈ {0, 1}` yields
`x₂ ≤ 3`, `(x₂ + y₁ + c) % g = δ_{l-3}`, and `x₁ + (x₂ + y₁ + c) / g = δ_{l-2}`. -/
theorem typeB_top_columns {g n c : ℕ} (hg : 5 ≤ g) (hl : 4 ≤ (Nat.digits g n).length)
    (hB : (classifyType g n).isTypeB = true) (hc_le : c ≤ 1) :
    let l := (Nat.digits g n).length
    let x2 := modDigit g ((digit g n (l - 3) : ℤ) - (initY1 g n : ℤ) - (c : ℤ))
    let c_top := (x2 + initY1 g n + c) / g
    x2 ≤ 3 ∧
      (x2 + initY1 g n + c) % g = digit g n (l - 3) ∧
      initX1 g n + c_top = digit g n (l - 2) := by
  have hg0 : 0 < g := by omega
  have hl3_ge : 3 ≤ (Nat.digits g n).length := le_trans (by decide) hl
  have hspec := classifyType_spec hg hl3_ge
  rw [initX1_def, initY1_def]
  dsimp only at hspec ⊢
  set l := (Nat.digits g n).length
  have hdl3_lt : digit g n (l - 3) < g := digit_lt hg0 n (l - 3)
  cases htype : classifyType g n <;>
    first | (rw [htype] at hB; exact Bool.noConfusion hB) | (clear hB; simp only [htype] at hspec ⊢)
  · -- B1
    obtain ⟨_, _, h3, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 3) : ℤ) - (digit g n (l - 3) - 1 : ℕ) - (c : ℤ)) =
        1 - c := by
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    rw [hx2]
    have hsum : 1 - c + (digit g n (l - 3) - 1) + c = digit g n (l - 3) := by omega
    rw [hsum, Nat.div_eq_of_lt hdl3_lt, Nat.mod_eq_of_lt hdl3_lt, Nat.add_zero]
    exact ⟨by omega, rfl, rfl⟩
  · -- B2
    obtain ⟨_, _, h3, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 3) : ℤ) - (digit g n (l - 3) - 2 : ℕ) - (c : ℤ)) =
        2 - c := by
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    rw [hx2]
    have hsum : 2 - c + (digit g n (l - 3) - 2) + c = digit g n (l - 3) := by omega
    rw [hsum, Nat.div_eq_of_lt hdl3_lt, Nat.mod_eq_of_lt hdl3_lt, Nat.add_zero]
    exact ⟨by omega, rfl, rfl⟩
  · -- B3
    obtain ⟨_, h2, h3, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 3) : ℤ) - (g - 2 : ℕ) - (c : ℤ)) =
        digit g n (l - 3) + 2 - c :=
      (modDigit_eq_iff hg0).mpr ⟨by omega, -1, by omega⟩
    rw [hx2]
    have hsum : digit g n (l - 3) + 2 - c + (g - 2) + c = digit g n (l - 3) + g := by omega
    have hctop : (digit g n (l - 3) + g) / g = 1 := by
      rw [Nat.add_div_right _ hg0, Nat.div_eq_of_lt hdl3_lt, Nat.zero_add]
    have hm : (digit g n (l - 3) + g) % g = digit g n (l - 3) := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hdl3_lt]
    rw [hsum, hctop, hm]
    exact ⟨by omega, rfl, by omega⟩
  · -- B4
    obtain ⟨_, _, h3, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 3) : ℤ) - (1 : ℕ) - (c : ℤ)) =
        digit g n (l - 3) - 1 - c := by
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    rw [hx2]
    have hsum : digit g n (l - 3) - 1 - c + 1 + c = digit g n (l - 3) := by omega
    rw [hsum, Nat.div_eq_of_lt hdl3_lt, Nat.mod_eq_of_lt hdl3_lt, Nat.add_zero]
    exact ⟨by omega, rfl, rfl⟩
  · -- B5
    obtain ⟨_, h2, h3, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 3) : ℤ) - (g - 1 : ℕ) - (c : ℤ)) =
        digit g n (l - 3) + 1 - c :=
      (modDigit_eq_iff hg0).mpr ⟨by omega, -1, by omega⟩
    rw [hx2]
    have hsum : digit g n (l - 3) + 1 - c + (g - 1) + c = digit g n (l - 3) + g := by omega
    have hctop : (digit g n (l - 3) + g) / g = 1 := by
      rw [Nat.add_div_right _ hg0, Nat.div_eq_of_lt hdl3_lt, Nat.zero_add]
    have hm : (digit g n (l - 3) + g) % g = digit g n (l - 3) := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hdl3_lt]
    rw [hsum, hctop, hm]
    exact ⟨by omega, rfl, by omega⟩
  · -- B6
    obtain ⟨_, _, h3, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 3) : ℤ) - (2 : ℕ) - (c : ℤ)) = 1 - c := by
      rw [h3, modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    rw [hx2, h3]
    have hsum : 1 - c + 2 + c = 3 := by omega
    rw [hsum, Nat.div_eq_of_lt (by omega : 3 < g), Nat.mod_eq_of_lt (by omega : 3 < g),
      Nat.add_zero]
    exact ⟨by omega, rfl, rfl⟩
  · -- B7
    obtain ⟨_, _, h3, _⟩ := hspec
    have hx2 : modDigit g ((digit g n (l - 3) : ℤ) - (1 : ℕ) - (c : ℤ)) = 2 - c := by
      rw [h3, modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    rw [hx2, h3]
    have hsum : 2 - c + 1 + c = 3 := by omega
    rw [hsum, Nat.div_eq_of_lt (by omega : 3 < g), Nat.mod_eq_of_lt (by omega : 3 < g),
      Nat.add_zero]
    exact ⟨by omega, rfl, rfl⟩

/-- `n` is a *special number* in base `g` if its associated leading palindrome length
`assocP1Len g n = 2 * m` is even and at least one of the central digits `δ_{m-1}` or `δ_m` of `n`
equals `0`. -/
def IsSpecialNumber (g n : ℕ) : Prop :=
  Even (assocP1Len g n) ∧
    (digit g n (assocP1Len g n / 2 - 1) = 0 ∨ digit g n (assocP1Len g n / 2) = 0)

/-- Definitional expansion of `IsSpecialNumber`. -/
theorem isSpecialNumber_def (g n : ℕ) :
    IsSpecialNumber g n =
      (Even (assocP1Len g n) ∧
        (digit g n (assocP1Len g n / 2 - 1) = 0 ∨ digit g n (assocP1Len g n / 2) = 0)) := by rfl

/-- Logical characterization of `IsSpecialNumber`. -/
@[simp, grind =]
theorem isSpecialNumber_iff {g n : ℕ} :
    IsSpecialNumber g n ↔
      Even (assocP1Len g n) ∧
        (digit g n (assocP1Len g n / 2 - 1) = 0 ∨ digit g n (assocP1Len g n / 2) = 0) := by rfl

/-- Decidability of `IsSpecialNumber g n`. -/
instance instDecidableIsSpecialNumber (g n : ℕ) : Decidable (IsSpecialNumber g n) :=
  inferInstanceAs (Decidable
    (Even (assocP1Len g n) ∧
      (digit g n (assocP1Len g n / 2 - 1) = 0 ∨ digit g n (assocP1Len g n / 2) = 0)))

/-- `n` is a *normal number* in base `g` if it is not a special number. -/
def IsNormalNumber (g n : ℕ) : Prop :=
  ¬ IsSpecialNumber g n

/-- Definitional expansion of `IsNormalNumber`. -/
theorem isNormalNumber_def (g n : ℕ) : IsNormalNumber g n = ¬ IsSpecialNumber g n := by rfl

/-- Logical characterization of `IsNormalNumber`. -/
@[simp, grind =]
theorem isNormalNumber_iff {g n : ℕ} : IsNormalNumber g n ↔ ¬ IsSpecialNumber g n := by rfl

/-- Decidability of `IsNormalNumber g n`. -/
instance instDecidableIsNormalNumber (g n : ℕ) : Decidable (IsNormalNumber g n) :=
  inferInstanceAs (Decidable (¬ IsSpecialNumber g n))

end Papers.arxiv_1602_06208
