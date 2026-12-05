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

public import FormalConjecturesProofs.Green95CLB.Defs

/-!
# Representation of One- to Five-Digit Integers as Sums of Base-`g` Palindromes

This module formalizes the small-length base cases (`1` through `5` base-`g` digits for `g ≥ 5`)
for representing positive integers as sums of at most three base-`g` palindromes under standard
Lean axioms, including the sharp characterizations of two-digit and three-digit integers that
are sums of two base-`g` palindromes.

## Main declarations

* `Papers.arxiv_1602_06208.one_digit_isSumOfTwoPalindromes`,
  `Papers.arxiv_1602_06208.one_digit_isSumOfThreePalindromes`: every integer `n < g` (`2 ≤ g`)
  is a sum of two and of three base-`g` palindromes.
* `Papers.arxiv_1602_06208.two_digit_isSumOfTwoPalindromes_iff`,
  `Papers.arxiv_1602_06208.two_digit_exceptional_isSumOfThreePalindromes`,
  `Papers.arxiv_1602_06208.two_digit_isSumOfThreePalindromes`: sharp characterization of
  two-digit sums of two base-`g` palindromes (excluding `(d + 1) * g + d` for `1 ≤ d ≤ g - 2`)
  and unconditional three-palindrome representation for `g ≥ 5`.
* `Papers.arxiv_1602_06208.three_digit_isSumOfTwoPalindromes_iff`,
  `Papers.arxiv_1602_06208.three_digit_201_isSumOfThreePalindromes`,
  `Papers.arxiv_1602_06208.three_digit_isSumOfThreePalindromes`,
  `Papers.arxiv_1602_06208.le_three_digit_isSumOfTwoPalindromes_of_ne`: sharp characterization of
  three-digit sums of two base-`g` palindromes (excluding `2 * g ^ 2 + 1`), unconditional
  three-palindrome representation, and combined sub-cubic two-palindrome criterion.
* `Papers.arxiv_1602_06208.four_digit_isSumOfThreePalindromes`: every four-digit integer in base
  `g ≥ 5` is a sum of three base-`g` palindromes.
* `Papers.arxiv_1602_06208.five_digit_isSumOfThreePalindromes`: every five-digit integer in base
  `g ≥ 5` is a sum of three base-`g` palindromes.
* `Papers.arxiv_1602_06208.algI_m_eq_two_z2_ne_pred_counterexample`: concrete witness at `g = 5`,
  `n = 1400` illustrating why the five-digit case with `δ_4 ≠ 1` is proved directly rather than via
  the `m ≥ 3` carry adjustment of Algorithm I at `m = 2`.

## Source correspondence

* Section 4, Lemma 4.2: `two_digit_isSumOfTwoPalindromes_iff`,
  `two_digit_exceptional_isSumOfThreePalindromes`, `two_digit_isSumOfThreePalindromes`.
* Section 4, Lemma 4.3: `three_digit_isSumOfTwoPalindromes_iff`,
  `three_digit_201_isSumOfThreePalindromes`, `three_digit_isSumOfThreePalindromes`,
  `le_three_digit_isSumOfTwoPalindromes_of_ne`.
* Section 4, Lemma 4.4: `four_digit_isSumOfThreePalindromes`.
* Section 4, Lemma 4.5: `five_digit_isSumOfThreePalindromes`.

## Formalization Notes

* In the first sentence of the proof of Lemma 4.5 (`arXiv:1602.06208v2`, Section 4), the text notes
  that when `δ_4 ≠ 1` one may apply Algorithm I at `m = 2`. However, Adjustment Step I.3 (`c_m = 2`)
  relies on `x_m ∈ {0, 1}` (which holds for Step `i` when `3 ≤ i ≤ m`) to deduce `z_m = g - 1`; at
  `m = 2`, `x_2` is determined by Step 2 and can exceed `1`, allowing `c_2 = 2` with `z_2 < g - 1`
  even on normal inputs (for instance `g = 5`, `n = 1400 = (21100)_5`, formalized in
  `algI_m_eq_two_z2_ne_pred_counterexample`). The statement of Lemma 4.5 itself is unaffected and
  is proved uniformly for all `1 ≤ δ_4 < g` in `five_digit_isSumOfThreePalindromes`.
-/

public section

namespace Papers.arxiv_1602_06208

/-! ### Positional Digit Decompositions and Small Palindrome Classification -/

private lemma mod_pow_succ (g n i : ℕ) :
    n % g ^ (i + 1) = digit g n i * g ^ i + n % g ^ i := by
  have h1 := (Nat.mod_add_div (n % g ^ (i + 1)) (g ^ i)).symm
  have hmod : (n % g ^ (i + 1)) % g ^ i = n % g ^ i :=
    Nat.mod_mod_of_dvd n (pow_dvd_pow g (Nat.le_succ i))
  have hdiv : (n % g ^ (i + 1)) / g ^ i = digit g n i := by
    rw [pow_succ, Nat.mod_mul_right_div_self, digit_def]
  rw [hmod, hdiv] at h1
  linarith

private lemma eq_digits_two {g n : ℕ} (hn : n < g ^ 2) :
    n = digit g n 1 * g + digit g n 0 := by
  have h := (Nat.mod_eq_of_lt hn).symm
  rw [mod_pow_succ g n 1, mod_pow_succ g n 0, pow_zero, Nat.mod_one, pow_one] at h
  linarith

private lemma eq_digits_three {g n : ℕ} (hn : n < g ^ 3) :
    n = digit g n 2 * g ^ 2 + digit g n 1 * g + digit g n 0 := by
  have h := (Nat.mod_eq_of_lt hn).symm
  rw [mod_pow_succ g n 2, mod_pow_succ g n 1, mod_pow_succ g n 0,
    pow_zero, Nat.mod_one, pow_one] at h
  linarith

private lemma eq_digits_four {g n : ℕ} (hn : n < g ^ 4) :
    n = digit g n 3 * g ^ 3 + digit g n 2 * g ^ 2 + digit g n 1 * g + digit g n 0 := by
  have h := (Nat.mod_eq_of_lt hn).symm
  rw [mod_pow_succ g n 3, mod_pow_succ g n 2, mod_pow_succ g n 1, mod_pow_succ g n 0,
    pow_zero, Nat.mod_one, pow_one] at h
  linarith

private lemma eq_digits_five {g n : ℕ} (hn : n < g ^ 5) :
    n = digit g n 4 * g ^ 4 + digit g n 3 * g ^ 3 + digit g n 2 * g ^ 2 +
      digit g n 1 * g + digit g n 0 := by
  have h := (Nat.mod_eq_of_lt hn).symm
  rw [mod_pow_succ g n 4, mod_pow_succ g n 3, mod_pow_succ g n 2, mod_pow_succ g n 1,
    mod_pow_succ g n 0, pow_zero, Nat.mod_one, pow_one] at h
  linarith

private lemma sum2_of_eq {g n p₁ p₂ : ℕ} (hp₁ : IsBaseGPalindrome g p₁)
    (hp₂ : IsBaseGPalindrome g p₂) (heq : n = p₁ + p₂) : IsSumOfTwoPalindromes g n :=
  isSumOfTwoPalindromes_iff.mpr ⟨p₁, p₂, hp₁, hp₂, heq⟩

private lemma sum3_of_eq {g n p₁ p₂ p₃ : ℕ} (hp₁ : IsBaseGPalindrome g p₁)
    (hp₂ : IsBaseGPalindrome g p₂) (hp₃ : IsBaseGPalindrome g p₃) (heq : n = p₁ + p₂ + p₃) :
    IsSumOfThreePalindromes g n :=
  isSumOfThreePalindromes_iff.mpr ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, heq⟩

private lemma isBaseGPalindrome_lt_sq_cases {g p : ℕ} (hg : 2 ≤ g) (hp : IsBaseGPalindrome g p)
    (hlt : p < g ^ 2) : p < g ∨ ∃ a, 1 ≤ a ∧ a < g ∧ p = a * g + a := by
  rcases lt_or_ge p g with hp1 | hp1
  · exact Or.inl hp1
  · right
    have hlen : (Nat.digits g p).length = 2 :=
      (Nat.length_digits_eq_iff hg (by decide)).mpr ⟨by simpa using hp1, hlt⟩
    have hsym := (isBaseGPalindrome_iff_digits_symm.mp hp).2 1 le_rfl (by omega)
    rw [hlen, show 2 - 1 = 1 from rfl, show 1 - 1 = 0 from rfl, ← digit_def, ← digit_def] at hsym
    have hp_eq := eq_digits_two hlt
    rw [hsym] at hp_eq
    have ha_lt : digit g p 0 < g := digit_lt (by omega) p 0
    have ha_pos : 1 ≤ digit g p 0 := by
      by_contra h0
      have hz : digit g p 0 = 0 := by omega
      rw [hz] at hp_eq
      omega
    exact ⟨digit g p 0, ha_pos, ha_lt, hp_eq⟩

private lemma isBaseGPalindrome_lt_cube_cases {g p : ℕ} (hg : 2 ≤ g) (hp : IsBaseGPalindrome g p)
    (hlt : p < g ^ 3) : p < g ^ 2 ∨ ∃ a b, 1 ≤ a ∧ a < g ∧ b < g ∧ p = a * g ^ 2 + b * g + a := by
  rcases lt_or_ge p (g ^ 2) with hp2 | hp2
  · exact Or.inl hp2
  · right
    have hlen : (Nat.digits g p).length = 3 :=
      (Nat.length_digits_eq_iff hg (by decide)).mpr ⟨hp2, hlt⟩
    have hsym := (isBaseGPalindrome_iff_digits_symm.mp hp).2 1 le_rfl (by omega)
    rw [hlen, show 3 - 1 = 2 from rfl, show 1 - 1 = 0 from rfl, ← digit_def, ← digit_def] at hsym
    have hp_eq := eq_digits_three hlt
    rw [hsym] at hp_eq
    have ha_lt : digit g p 0 < g := digit_lt (by omega) p 0
    have hb_lt : digit g p 1 < g := digit_lt (by omega) p 1
    have ha_pos : 1 ≤ digit g p 0 := by
      have hp_pos : 0 < p := by
        have : 0 < g ^ 2 := pow_pos (by omega) 2
        omega
      have hd2 := digit_length_sub_one_pos hg hp_pos
      rw [hlen, show 3 - 1 = 2 from rfl, hsym] at hd2
      exact hd2
    exact ⟨digit g p 0, digit g p 1, ha_pos, ha_lt, hb_lt, hp_eq⟩

/-! ### One-Digit and Two-Digit Integers -/

/-- Every nonnegative single-digit integer `n < g` (`2 ≤ g`) is a sum of two base-`g`
palindromes. -/
theorem one_digit_isSumOfTwoPalindromes {g n : ℕ} (hg : 2 ≤ g) (hn : n < g) :
    IsSumOfTwoPalindromes g n :=
  (isBaseGPalindrome_of_lt hg hn).isSumOfTwoPalindromes

/-- Every nonnegative single-digit integer `n < g` (`2 ≤ g`) is a sum of three base-`g`
palindromes. -/
theorem one_digit_isSumOfThreePalindromes {g n : ℕ} (hg : 2 ≤ g) (hn : n < g) :
    IsSumOfThreePalindromes g n :=
  (isBaseGPalindrome_of_lt hg hn).isSumOfThreePalindromes

private lemma ne_add_pal2_of_lt {g d p b : ℕ} (hp : p < g) :
    (d + 1) * g + d ≠ p + (b * g + b) := by
  rcases le_or_gt b d with hbd | hbd
  · have hmul : b * g ≤ d * g := Nat.mul_le_mul_right g hbd
    have hlt : p + (b * g + b) < (d + 1) * g + d := by
      calc
        p + (b * g + b) < g + (d * g + d) := by omega
        _ = (d + 1) * g + d := by ring
    exact hlt.ne'
  · have hmul : (d + 1) * g ≤ b * g := Nat.mul_le_mul_right g hbd
    omega

private lemma not_isSumOfTwoPalindromes_two_digit_exc {g d : ℕ} (hg : 5 ≤ g) (hd1 : 1 ≤ d)
    (hd2 : d ≤ g - 2) : ¬ IsSumOfTwoPalindromes g ((d + 1) * g + d) := by
  have hg2 : 2 ≤ g := by omega
  have hn_lt : (d + 1) * g + d < g ^ 2 := by
    have h1 : d + 1 ≤ g - 1 := by omega
    have hmul : (d + 1) * g ≤ (g - 1) * g := Nat.mul_le_mul_right g h1
    have hsq : (g - 1) * g + g = g ^ 2 := by
      set b := g - 1
      have hgb : g = b + 1 := by omega
      rw [hgb]
      ring
    omega
  intro hsum
  obtain ⟨p₁, p₂, hp₁, hp₂, heq⟩ := isSumOfTwoPalindromes_iff.mp hsum
  have hp₁_lt : p₁ < g ^ 2 := by omega
  have hp₂_lt : p₂ < g ^ 2 := by omega
  rcases isBaseGPalindrome_lt_sq_cases hg2 hp₁ hp₁_lt with h1 | ⟨a, _, _, rfl⟩ <;>
    rcases isBaseGPalindrome_lt_sq_cases hg2 hp₂ hp₂_lt with h2 | ⟨b, _, _, rfl⟩
  · have hmul : 2 * g ≤ (d + 1) * g := Nat.mul_le_mul_right g (by omega)
    omega
  · exact ne_add_pal2_of_lt h1 heq
  · exact ne_add_pal2_of_lt (d := d) (b := a) h2 (by omega)
  · set s := a + b
    have hs_eq : (d + 1) * g + d = s * g + s := by
      rw [heq]
      dsimp only [s]
      ring
    rcases lt_trichotomy s (d + 1) with hlt | hse | hgt
    · have hsd : s ≤ d := by omega
      have hmul : s * g ≤ d * g := Nat.mul_le_mul_right g hsd
      have hstrict : s * g + s < (d + 1) * g + d := by
        calc
          s * g + s ≤ d * g + d := by omega
          _ < d * g + g + d := by omega
          _ = (d + 1) * g + d := by ring
      omega
    · rw [hse] at hs_eq
      omega
    · have hds : d + 2 ≤ s := by omega
      have hmul : (d + 2) * g ≤ s * g := Nat.mul_le_mul_right g hds
      have hstrict : (d + 1) * g + d < s * g + s := by
        calc
          (d + 1) * g + d < (d + 1) * g + g := by omega
          _ = (d + 2) * g := by ring
          _ ≤ s * g + s := by omega
      omega

private lemma two_digit_isSumOfTwoPalindromes_of_not_exc {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 2)
    (hne : ¬ ∃ d, 1 ≤ d ∧ d ≤ g - 2 ∧ n = (d + 1) * g + d) :
    IsSumOfTwoPalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  obtain ⟨hlo, hhi⟩ := (Nat.length_digits_eq_iff hg2 (by decide)).mp hlen
  simp only [Nat.reduceSub, pow_one] at hlo
  have hn_eq := eq_digits_two hhi
  set d1 := digit g n 1
  set d0 := digit g n 0
  have hd1_lt : d1 < g := digit_lt (by omega) n 1
  have hd0_lt : d0 < g := digit_lt (by omega) n 0
  have hd1_pos : 1 ≤ d1 := by
    by_contra h0
    have hz : d1 = 0 := by omega
    rw [hz] at hn_eq
    omega
  rcases le_or_gt d1 d0 with hle | hgt
  · refine sum2_of_eq (isBaseGPalindrome_pal2 hg2 hd1_lt)
      (isBaseGPalindrome_of_lt hg2 (n := d0 - d1) (by omega)) ?_
    rw [pal2_def]
    omega
  · rcases le_or_gt (d0 + 2) d1 with hgt2 | hlt2
    · refine sum2_of_eq (isBaseGPalindrome_pal2 hg2 (a := d1 - 1) (by omega))
        (isBaseGPalindrome_of_lt hg2 (n := g + d0 - d1 + 1) (by omega)) ?_
      set a := d1 - 1
      set r := g - d1
      have hd1_eq : d1 = a + 1 := by omega
      have hg_eq : g = a + 1 + r := by omega
      have hrem : g + d0 - d1 + 1 = r + d0 + 1 := by omega
      rw [hn_eq, pal2_def, hrem, hd1_eq, hg_eq]
      ring
    · have hd1_eq : d1 = d0 + 1 := by omega
      rcases eq_zero_or_pos d0 with hd0_z | hd0_pos
      · have hn_g : n = g := by
          rw [hn_eq, hd1_eq, hd0_z]
          ring
        refine sum2_of_eq (isBaseGPalindrome_of_lt hg2 (n := g - 1) (by omega))
          (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega)) ?_
        omega
      · exfalso
        exact hne ⟨d0, hd0_pos, by omega, by rw [hn_eq, hd1_eq]⟩

/-- Sharp characterization of two-digit sums of two base-`g` palindromes for `g ≥ 5`: a two-digit
integer `n` is a sum of two base-`g` palindromes if and only if `n` is not of the form
`(d + 1) * g + d` with `1 ≤ d ≤ g - 2`. -/
theorem two_digit_isSumOfTwoPalindromes_iff {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 2) :
    IsSumOfTwoPalindromes g n ↔ ¬ ∃ d, 1 ≤ d ∧ d ≤ g - 2 ∧ n = (d + 1) * g + d := by
  constructor
  · rintro hsum ⟨d, hd1, hd2, rfl⟩
    exact not_isSumOfTwoPalindromes_two_digit_exc hg hd1 hd2 hsum
  · exact two_digit_isSumOfTwoPalindromes_of_not_exc hg hlen

/-- Every exceptional two-digit integer `(d + 1) * g + d` (`1 ≤ d ≤ g - 2`, `5 ≤ g`) is a sum of
three base-`g` palindromes via `pal2 g d + (g - 1) + 1`. -/
theorem two_digit_exceptional_isSumOfThreePalindromes {g d : ℕ} (hg : 5 ≤ g) (hd1 : 1 ≤ d)
    (hd2 : d ≤ g - 2) : IsSumOfThreePalindromes g ((d + 1) * g + d) := by
  have hg2 : 2 ≤ g := by omega
  have hpal_d : IsBaseGPalindrome g (pal2 g d) := by
    have heq : pal2 g d = mkEvenPalindrome g 1 (fun _ ↦ d) := by
      simp [pal2_def, mkEvenPalindrome_def, Finset.sum_range_succ]
      ring
    rw [heq]
    exact isBaseGPalindrome_mkEvenPalindrome hg2 le_rfl hd1 fun _ _ ↦ by omega
  refine sum3_of_eq hpal_d
    (isBaseGPalindrome_of_lt hg2 (n := g - 1) (by omega))
    (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega)) ?_
  set b := g - 1
  have hg_eq : g = b + 1 := by omega
  rw [pal2_def, hg_eq]
  ring

/-- Every two-digit integer in base `g ≥ 5` is a sum of three base-`g` palindromes. -/
theorem two_digit_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 2) : IsSumOfThreePalindromes g n := by
  by_cases h : ∃ d, 1 ≤ d ∧ d ≤ g - 2 ∧ n = (d + 1) * g + d
  · obtain ⟨d, hd1, hd2, rfl⟩ := h
    exact two_digit_exceptional_isSumOfThreePalindromes hg hd1 hd2
  · exact ((two_digit_isSumOfTwoPalindromes_iff hg hlen).mpr h).isSumOfThreePalindromes

/-! ### Three-Digit Integers and Combined Sub-Cubic Helper -/

private lemma not_isSumOfTwoPalindromes_two_zero_one {g : ℕ} (hg : 5 ≤ g) :
    ¬ IsSumOfTwoPalindromes g (2 * g ^ 2 + 1) := by
  have hg2 : 2 ≤ g := by omega
  have hlt_cube : 2 * g ^ 2 + 1 < g ^ 3 := by nlinarith
  have hle_case : ∀ p₁ p₂, p₁ ≤ p₂ → IsBaseGPalindrome g p₁ → IsBaseGPalindrome g p₂ →
      2 * g ^ 2 + 1 = p₁ + p₂ → False := by
    intro p₁ p₂ h12 hp₁ hp₂ heq
    have hp₂_lt : p₂ < g ^ 3 := by omega
    rcases isBaseGPalindrome_lt_cube_cases hg2 hp₂ hp₂_lt with hp₂_sq | ⟨a, b, ha1, _, hb_lt, rfl⟩
    · omega
    · rcases le_or_gt 2 a with ha2 | ha2
      · have hmul : 2 * g ^ 2 ≤ a * g ^ 2 := Nat.mul_le_mul_right (g ^ 2) ha2
        omega
      · have ha_eq : a = 1 := by omega
        subst ha_eq
        have hsq : (g - b) * g + b * g = g ^ 2 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), sq]
        have hp₁_eq : p₁ = (g - b) * g := by linarith
        have hp₁_pos : 0 < p₁ := by
          rw [hp₁_eq]
          exact Nat.mul_pos (by omega) (by omega)
        have hnz := ((isBaseGPalindrome_iff_isBasePalindrome hp₁_pos).mp hp₁).mod_ne_zero
        rw [hp₁_eq, Nat.mul_mod_left] at hnz
        exact hnz rfl
  intro hsum
  obtain ⟨p₁, p₂, hp₁, hp₂, heq⟩ := isSumOfTwoPalindromes_iff.mp hsum
  rcases le_total p₁ p₂ with h12 | h21
  · exact hle_case p₁ p₂ h12 hp₁ hp₂ heq
  · exact hle_case p₂ p₁ h21 hp₂ hp₁ (by omega)

private lemma three_digit_isSumOfTwoPalindromes_of_ne {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 3) (hne : n ≠ 2 * g ^ 2 + 1) :
    IsSumOfTwoPalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  obtain ⟨hlo, hhi⟩ := (Nat.length_digits_eq_iff hg2 (by decide)).mp hlen
  simp only [Nat.reduceSub] at hlo
  have hn_eq := eq_digits_three hhi
  set d2 := digit g n 2
  set d1 := digit g n 1
  set d0 := digit g n 0
  have hd2_lt : d2 < g := digit_lt (by omega) n 2
  have hd1_lt : d1 < g := digit_lt (by omega) n 1
  have hd0_lt : d0 < g := digit_lt (by omega) n 0
  have hd2_pos : 1 ≤ d2 := by
    have hpos : 0 < n := by
      have : 0 < g ^ 2 := pow_pos (by omega) 2
      omega
    have hd := digit_length_sub_one_pos hg2 hpos
    simpa [hlen] using hd
  rcases le_or_gt d2 d0 with hle | hgt
  · refine sum2_of_eq (isBaseGPalindrome_pal3 hg2 hd2_pos hd2_lt hd1_lt)
      (isBaseGPalindrome_of_lt hg2 (n := d0 - d2) (by omega)) ?_
    rw [hn_eq, pal3_def]
    omega
  · rcases eq_zero_or_pos d1 with hd1_z | hd1_pos
    · rcases le_or_gt (d0 + 2) d2 with hgt2 | hlt2
      · refine sum2_of_eq
          (isBaseGPalindrome_pal3 hg2 (a := d2 - 1) (b := g - 1) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_of_lt hg2 (n := g + d0 - d2 + 1) (by omega)) ?_
        set a := d2 - 1
        set s := g - d2
        have hd2_eq : d2 = a + 1 := by omega
        have hg_eq : g = a + 1 + s := by omega
        have hg1_eq : g - 1 = a + s := by omega
        have hrem : g + d0 - d2 + 1 = s + d0 + 1 := by omega
        rw [hn_eq, hd1_z, pal3_def, hrem, hd2_eq, hg1_eq, hg_eq]
        ring
      · have hd2_eq : d2 = d0 + 1 := by omega
        rcases le_or_gt 3 d2 with hd2_ge3 | hd2_lt3
        · refine sum2_of_eq
            (isBaseGPalindrome_pal3 hg2 (a := d2 - 2) (b := g - 1)
              (by omega) (by omega) (by omega))
            (isBaseGPalindrome_pal3 hg2 (a := 1) (b := 1) le_rfl (by omega) (by omega)) ?_
          set a := d2 - 2
          set b := g - 1
          have hd2' : d2 = a + 2 := by omega
          have hd0' : d0 = a + 1 := by omega
          have hg' : g = b + 1 := by omega
          rw [hn_eq, hd1_z, pal3_def, pal3_def, hd2', hd0', hg']
          ring
        · rcases eq_or_ne d2 2 with hd2_2 | hd2_ne2
          · exfalso
            apply hne
            have hd0_1 : d0 = 1 := by omega
            rw [hn_eq, hd2_2, hd1_z, hd0_1]
            ring
          · have hd2_1 : d2 = 1 := by omega
            have hd0_0 : d0 = 0 := by omega
            refine sum2_of_eq (isBaseGPalindrome_pal2 hg2 (a := g - 1) (by omega))
              (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega)) ?_
            set b := g - 1
            have hg' : g = b + 1 := by omega
            rw [hn_eq, hd2_1, hd1_z, hd0_0, pal2_def, hg']
            ring
    · refine sum2_of_eq
        (isBaseGPalindrome_pal3 hg2 hd2_pos hd2_lt (b := d1 - 1) (by omega))
        (isBaseGPalindrome_of_lt hg2 (n := g + d0 - d2) (by omega)) ?_
      set a := d1 - 1
      set s := g - d2
      have hd1' : d1 = a + 1 := by omega
      have hg' : g = d2 + s := by omega
      have hrem : g + d0 - d2 = s + d0 := by omega
      rw [hn_eq, pal3_def, hd1', hrem, hg']
      ring

/-- Sharp characterization of three-digit sums of two base-`g` palindromes for `g ≥ 5`: a
three-digit integer `n` is a sum of two base-`g` palindromes if and only if
`n ≠ 2 * g ^ 2 + 1`. -/
theorem three_digit_isSumOfTwoPalindromes_iff {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 3) :
    IsSumOfTwoPalindromes g n ↔ n ≠ 2 * g ^ 2 + 1 := by
  constructor
  · rintro hsum rfl
    exact not_isSumOfTwoPalindromes_two_zero_one hg hsum
  · exact three_digit_isSumOfTwoPalindromes_of_ne hg hlen

/-- The exceptional three-digit integer `2 * g ^ 2 + 1` (`5 ≤ g`) is a sum of three base-`g`
palindromes via `pal3 g 1 0 + pal2 g (g - 1) + 1`. -/
theorem three_digit_201_isSumOfThreePalindromes {g : ℕ} (hg : 5 ≤ g) :
    IsSumOfThreePalindromes g (2 * g ^ 2 + 1) := by
  have hg2 : 2 ≤ g := by omega
  refine sum3_of_eq (isBaseGPalindrome_pal3 hg2 (a := 1) (b := 0) le_rfl (by omega) (by omega))
    (isBaseGPalindrome_pal2 hg2 (a := g - 1) (by omega))
    (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega)) ?_
  set b := g - 1
  have hg' : g = b + 1 := by omega
  rw [pal3_def, pal2_def, hg']
  ring

/-- Every three-digit integer in base `g ≥ 5` is a sum of three base-`g` palindromes. -/
theorem three_digit_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 3) : IsSumOfThreePalindromes g n := by
  rcases eq_or_ne n (2 * g ^ 2 + 1) with rfl | hne
  · exact three_digit_201_isSumOfThreePalindromes hg
  · exact ((three_digit_isSumOfTwoPalindromes_iff hg hlen).mpr hne).isSumOfThreePalindromes

/-- Combined sub-cubic two-palindrome criterion for `g ≥ 5`: every nonnegative integer `m < g ^ 3`
distinct from `2 * g ^ 2 + 1` and from `(d + 1) * g + d` (`1 ≤ d ≤ g - 2`) is a sum of two
base-`g` palindromes. -/
theorem le_three_digit_isSumOfTwoPalindromes_of_ne {g m : ℕ} (hg : 5 ≤ g) (hm : m < g ^ 3)
    (h201 : m ≠ 2 * g ^ 2 + 1) (hexc : ∀ d, 1 ≤ d → d ≤ g - 2 → m ≠ (d + 1) * g + d) :
    IsSumOfTwoPalindromes g m := by
  have hg2 : 2 ≤ g := by omega
  rcases lt_or_ge m g with hm1 | hm1
  · exact one_digit_isSumOfTwoPalindromes hg2 hm1
  · rcases lt_or_ge m (g ^ 2) with hm2 | hm2
    · have hlen2 : (Nat.digits g m).length = 2 :=
        (Nat.length_digits_eq_iff hg2 (by decide)).mpr ⟨by simpa using hm1, hm2⟩
      refine (two_digit_isSumOfTwoPalindromes_iff hg hlen2).mpr ?_
      rintro ⟨d, hd1, hd2, rfl⟩
      exact hexc d hd1 hd2 rfl
    · have hlen3 : (Nat.digits g m).length = 3 :=
        (Nat.length_digits_eq_iff hg2 (by decide)).mpr ⟨hm2, hm⟩
      exact (three_digit_isSumOfTwoPalindromes_iff hg hlen3).mpr h201

/-! ### Four-Digit Integers -/

private lemma four_digit_ge_pal4 {g n d3 : ℕ} (hg : 5 ≤ g) (hd3_pos : 1 ≤ d3) (hd3_lt : d3 < g)
    (hle : pal4 g d3 0 ≤ n) (hm_lt : n - pal4 g d3 0 < g ^ 3) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  set m := n - pal4 g d3 0
  have hn_m : n = pal4 g d3 0 + m := by omega
  rcases eq_or_ne m (2 * g ^ 2 + 1) with hm201 | hm201
  · rcases eq_or_ne d3 1 with rfl | hd3_ne1
    · refine sum3_of_eq (isBaseGPalindrome_pal4 hg2 (a := 1) (b := 1) le_rfl (by omega) (by omega))
        (isBaseGPalindrome_pal2 hg2 (a := g - 2) (by omega))
        (isBaseGPalindrome_of_lt hg2 (n := 3) (by omega)) ?_
      set b := g - 2
      have hg' : g = b + 2 := by omega
      rw [hn_m, hm201, pal4_def, pal4_def, pal2_def, hg']
      ring
    · rcases eq_or_ne d3 (g - 1) with rfl | hd3_neg1
      · refine sum3_of_eq
          (isBaseGPalindrome_pal4 hg2 (a := g - 1) (b := 1) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_pal2 hg2 (a := g - 2) (by omega))
          (isBaseGPalindrome_of_lt hg2 (n := 3) (by omega)) ?_
        set b := g - 2
        have hg1 : g - 1 = b + 1 := by omega
        have hg' : g = b + 2 := by omega
        rw [hn_m, hm201, pal4_def, pal4_def, pal2_def, hg1, hg']
        ring
      · refine sum3_of_eq
          (isBaseGPalindrome_pal4 hg2 (a := d3 - 1) (b := g - 1) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_pal3 hg2 (a := 2) (b := 1) (by decide) (by omega) (by omega))
          (isBaseGPalindrome_zero hg2) ?_
        set a := d3 - 1
        set b := g - 1
        have hd3' : d3 = a + 1 := by omega
        have hg' : g = b + 1 := by omega
        rw [hn_m, hm201, pal4_def, pal4_def, pal3_def, hd3', hg']
        ring
  · by_cases hexc : ∃ d, 1 ≤ d ∧ d ≤ g - 2 ∧ m = (d + 1) * g + d
    · obtain ⟨d, _, hd2, hm_d⟩ := hexc
      rcases eq_or_ne d3 1 with rfl | hd3_ne1
      · refine sum3_of_eq
          (isBaseGPalindrome_pal3 hg2 (a := g - 1) (b := g - 1) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_pal2 hg2 (a := d + 1) (by omega))
          (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega)) ?_
        set b := g - 1
        have hg' : g = b + 1 := by omega
        rw [hn_m, hm_d, pal4_def, pal3_def, pal2_def, hg']
        ring
      · refine sum3_of_eq
          (isBaseGPalindrome_pal4 hg2 (a := d3 - 1) (b := g - 2) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_pal3 hg2 (a := 1) (b := 3) le_rfl (by omega) (by omega))
          (isBaseGPalindrome_pal2 hg2 (a := d) (by omega)) ?_
        set a := d3 - 1
        set b := g - 2
        have hd3' : d3 = a + 1 := by omega
        have hg' : g = b + 2 := by omega
        rw [hn_m, hm_d, pal4_def, pal4_def, pal3_def, pal2_def, hd3', hg']
        ring
    · have hm_two : IsSumOfTwoPalindromes g m :=
        le_three_digit_isSumOfTwoPalindromes_of_ne hg hm_lt hm201
          (fun d hd1 hd2 hmd ↦ hexc ⟨d, hd1, hd2, hmd⟩)
      obtain ⟨p₂, p₃, hp₂, hp₃, hm_eq⟩ := isSumOfTwoPalindromes_iff.mp hm_two
      exact sum3_of_eq (isBaseGPalindrome_pal4 hg2 hd3_pos hd3_lt (b := 0) (by omega))
        hp₂ hp₃ (by omega)

/-- Every four-digit integer in base `g ≥ 5` is a sum of three base-`g` palindromes. -/
theorem four_digit_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 4) : IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  obtain ⟨hlo, hhi⟩ := (Nat.length_digits_eq_iff hg2 (by decide)).mp hlen
  simp only [Nat.reduceSub] at hlo
  have hn_eq := eq_digits_four hhi
  set d3 := digit g n 3
  set d2 := digit g n 2
  set d1 := digit g n 1
  set d0 := digit g n 0
  have hd3_lt : d3 < g := digit_lt (by omega) n 3
  have hd2_lt : d2 < g := digit_lt (by omega) n 2
  have hd1_lt : d1 < g := digit_lt (by omega) n 1
  have hd0_lt : d0 < g := digit_lt (by omega) n 0
  have hd3_pos : 1 ≤ d3 := by
    have hpos : 0 < n := by
      have : 0 < g ^ 3 := pow_pos (by omega) 3
      omega
    simpa [hlen, d3] using digit_length_sub_one_pos hg2 hpos
  rcases le_or_gt (pal4 g d3 0) n with hle | hlt
  · refine four_digit_ge_pal4 hg hd3_pos hd3_lt hle ?_
    have htail : d2 * g ^ 2 + d1 * g + d0 < g ^ 3 := by
      have h1 : d2 * g ^ 2 ≤ (g - 1) * g ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have h2 : d1 * g ≤ (g - 1) * g := Nat.mul_le_mul_right _ (by omega)
      set b := g - 1
      have hg' : g = b + 1 := by omega
      have hcube : b * g ^ 2 + b * g + g = g ^ 3 := by rw [hg']; ring
      omega
    have hp4 : pal4 g d3 0 = d3 * g ^ 3 + d3 := by rw [pal4_def]; ring
    omega
  · have hp4 : pal4 g d3 0 = d3 * g ^ 3 + d3 := by rw [pal4_def]; ring
    have htail_lt : d2 * g ^ 2 + d1 * g + d0 < d3 := by omega
    have hd2_0 : d2 = 0 := by
      by_contra hnz
      have hge : g ^ 2 ≤ d2 * g ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      have : g < g ^ 2 := by nlinarith
      omega
    have hd1_0 : d1 = 0 := by
      by_contra hnz
      have hge : g ≤ d1 * g := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hd0_lt_d3 : d0 < d3 := by omega
    have hn_red : n = d3 * g ^ 3 + d0 := by rw [hn_eq, hd2_0, hd1_0]; ring
    rcases eq_or_ne d3 1 with hd3_1 | hd3_ne1
    · have hd0_0 : d0 = 0 := by omega
      refine sum3_of_eq
        (isBaseGPalindrome_pal3 hg2 (a := g - 1) (b := g - 1) (by omega) (by omega) (by omega))
        (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega))
        (isBaseGPalindrome_zero hg2) ?_
      set b := g - 1
      have hg' : g = b + 1 := by omega
      rw [hn_red, hd3_1, hd0_0, pal3_def, hg']
      ring
    · refine sum3_of_eq
        (isBaseGPalindrome_pal4 hg2 (a := d3 - 1) (b := g - 1) (by omega) (by omega) (by omega))
        (isBaseGPalindrome_of_lt hg2 (n := g + d0 - d3) (by omega))
        (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega)) ?_
      set a := d3 - 1
      set s := g - d3
      have hd3' : d3 = a + 1 := by omega
      have hg1' : g - 1 = a + s := by omega
      have hg' : g = a + 1 + s := by omega
      have hrem : g + d0 - d3 = s + d0 := by omega
      rw [hn_red, pal4_def, hrem, hd3', hg1', hg']
      ring

/-! ### Five-Digit Integers and Half-Length `m = 2` Carry Counterexample -/

private lemma five_digit_ge_pal5 {g n d4 d3 : ℕ} (hg : 5 ≤ g) (hd4_pos : 1 ≤ d4) (hd4_lt : d4 < g)
    (hd3_lt : d3 < g) (hle : pal5 g d4 d3 0 ≤ n) (hm_lt : n - pal5 g d4 d3 0 < g ^ 3) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  set m := n - pal5 g d4 d3 0
  have hn_m : n = pal5 g d4 d3 0 + m := by omega
  rcases eq_or_ne m (2 * g ^ 2 + 1) with hm201 | hm201
  · refine sum3_of_eq (isBaseGPalindrome_pal5 hg2 hd4_pos hd4_lt hd3_lt (c := 1) (by omega))
      (isBaseGPalindrome_pal3 hg2 (a := 1) (b := 0) le_rfl (by omega) (by omega))
      (isBaseGPalindrome_zero hg2) ?_
    rw [hn_m, hm201, pal5_def, pal5_def, pal3_def]
    ring
  · by_cases hexc : ∃ d, 1 ≤ d ∧ d ≤ g - 2 ∧ m = (d + 1) * g + d
    · obtain ⟨d, _, hd2, hm_d⟩ := hexc
      rcases eq_zero_or_pos d3 with rfl | hd3_pos
      · rcases eq_or_ne d4 1 with rfl | hd4_ne1
        · refine sum3_of_eq
            (isBaseGPalindrome_pal4 hg2 (a := g - 1) (b := g - 1) (by omega) (by omega) (by omega))
            (isBaseGPalindrome_pal2 hg2 (a := d + 1) (by omega))
            (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega)) ?_
          set b := g - 1
          have hg' : g = b + 1 := by omega
          rw [hn_m, hm_d, pal5_def, pal4_def, pal2_def, hg']
          ring
        · rcases le_or_gt d (g - 3) with hd_le3 | hd_gt3
          · refine sum3_of_eq
              (isBaseGPalindrome_pal5 hg2 (a := d4 - 1) (b := g - 1) (c := g - 2)
                (by omega) (by omega) (by omega) (by omega))
              (isBaseGPalindrome_pal3 hg2 (a := 1) (b := d + 2) le_rfl (by omega) (by omega))
              (isBaseGPalindrome_of_lt hg2 (n := d) (by omega)) ?_
            set a := d4 - 1
            set b := g - 2
            have hd4' : d4 = a + 1 := by omega
            have hg1' : g - 1 = b + 1 := by omega
            have hg' : g = b + 2 := by omega
            rw [hn_m, hm_d, pal5_def, pal5_def, pal3_def, hd4', hg1', hg']
            ring
          · have hd_eq : d = g - 2 := by omega
            refine sum3_of_eq
              (isBaseGPalindrome_pal5 hg2 (a := d4 - 1) (b := g - 1) (c := g - 2)
                (by omega) (by omega) (by omega) (by omega))
              (isBaseGPalindrome_pal3 hg2 (a := 2) (b := 0) (by decide) (by omega) (by omega))
              (isBaseGPalindrome_of_lt hg2 (n := g - 3) (by omega)) ?_
            set a := d4 - 1
            set b := g - 3
            have hd4' : d4 = a + 1 := by omega
            have hg1' : g - 1 = b + 2 := by omega
            have hg2' : g - 2 = b + 1 := by omega
            have hg' : g = b + 3 := by omega
            rw [hn_m, hm_d, hd_eq, pal5_def, pal5_def, pal3_def, hd4', hg1', hg2', hg']
            ring
      · refine sum3_of_eq
          (isBaseGPalindrome_pal5 hg2 hd4_pos hd4_lt (b := d3 - 1) (c := 1)
            (by omega) (by omega))
          (isBaseGPalindrome_pal3 hg2 (a := g - 1) (b := d + 1) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_of_lt hg2 (n := d + 1) (by omega)) ?_
        set a := d3 - 1
        set b := g - 1
        have hd3' : d3 = a + 1 := by omega
        have hg' : g = b + 1 := by omega
        rw [hn_m, hm_d, pal5_def, pal5_def, pal3_def, hd3', hg']
        ring
    · have hm_two : IsSumOfTwoPalindromes g m :=
        le_three_digit_isSumOfTwoPalindromes_of_ne hg hm_lt hm201
          (fun d hd1 hd2 hmd ↦ hexc ⟨d, hd1, hd2, hmd⟩)
      obtain ⟨p₂, p₃, hp₂, hp₃, hm_eq⟩ := isSumOfTwoPalindromes_iff.mp hm_two
      exact sum3_of_eq (isBaseGPalindrome_pal5 hg2 hd4_pos hd4_lt hd3_lt (c := 0) (by omega))
        hp₂ hp₃ (by omega)

private lemma five_digit_lt_pal5 {g n d4 d3 d1 d0 : ℕ} (hg : 5 ≤ g) (hd4_pos : 1 ≤ d4)
    (hd4_lt : d4 < g) (hd3_lt : d3 < g)
    (hn_red : n = d4 * g ^ 4 + d3 * g ^ 3 + d1 * g + d0)
    (htail_lt : d1 * g + d0 < d3 * g + d4) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  rcases eq_zero_or_pos d3 with rfl | hd3_pos
  · have hd1_0 : d1 = 0 := by
      by_contra hnz
      have hge : g ≤ d1 * g := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hd0_lt_d4 : d0 < d4 := by omega
    have hn_d0 : n = d4 * g ^ 4 + d0 := by rw [hn_red, hd1_0]; ring
    rcases eq_or_ne d4 1 with rfl | hd4_ne1
    · have hd0_0 : d0 = 0 := by omega
      refine sum3_of_eq
        (isBaseGPalindrome_pal4 hg2 (a := g - 1) (b := g - 1) (by omega) (by omega) (by omega))
        (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega))
        (isBaseGPalindrome_zero hg2) ?_
      set b := g - 1
      have hg' : g = b + 1 := by omega
      rw [hn_d0, hd0_0, pal4_def, hg']
      ring
    · set rem := g + 1 + d0 - d4
      have hn_rem : n = pal5 g (d4 - 1) (g - 1) (g - 1) + rem := by
        set a := d4 - 1
        set s := g - d4
        have hd4' : d4 = a + 1 := by omega
        have hg1' : g - 1 = a + s := by omega
        have hg' : g = a + 1 + s := by omega
        have hrem : rem = s + 1 + d0 := by omega
        rw [hn_d0, pal5_def, hd4', hg1', hrem, hg']
        ring
      have hrem_le : rem ≤ g := by omega
      rcases eq_or_ne rem g with hrem_g | hrem_ne
      · refine sum3_of_eq
          (isBaseGPalindrome_pal5 hg2 (a := d4 - 1) (b := g - 1) (c := g - 1)
            (by omega) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_of_lt hg2 (n := g - 1) (by omega))
          (isBaseGPalindrome_of_lt hg2 (n := 1) (by omega)) ?_
        omega
      · refine sum3_of_eq
          (isBaseGPalindrome_pal5 hg2 (a := d4 - 1) (b := g - 1) (c := g - 1)
            (by omega) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_of_lt hg2 (n := rem) (by omega))
          (isBaseGPalindrome_zero hg2) ?_
        omega
  · set a := d3 - 1
    set b := g - 1
    have hd3' : d3 = a + 1 := by omega
    have hg' : g = b + 1 := by omega
    set P := d4 * g ^ 4 + a * g ^ 3 + b * g ^ 2
    have hn_P : n = P + (g ^ 2 + d1 * g + d0) := by
      rw [hn_red, hd3']
      dsimp only [P]
      rw [hg']
      ring
    have hp5_P : pal5 g d4 a b = P + (a * g + d4) := by
      rw [pal5_def]
      dsimp only [P]
      ring
    have hag_lt_sq : a * g + d4 < g ^ 2 := by
      calc
        a * g + d4 < a * g + g := by omega
        _ = d3 * g := by rw [hd3']; ring
        _ < g * g := Nat.mul_lt_mul_of_pos_right hd3_lt (by omega)
        _ = g ^ 2 := (sq g).symm
    have hp5_le : pal5 g d4 a b ≤ n := by omega
    set m := n - pal5 g d4 a b
    have hn_m : n = pal5 g d4 a b + m := by omega
    have hd3_mul : d3 * g + d4 = a * g + d4 + g := by rw [hd3']; ring
    have hm_lt_g2g : m < g ^ 2 + g := by omega
    have hm_lt_201 : m < 2 * g ^ 2 + 1 := by nlinarith
    have hm_lt_cube : m < g ^ 3 := by nlinarith
    by_cases hexc : ∃ d, 1 ≤ d ∧ d ≤ g - 2 ∧ m = (d + 1) * g + d
    · obtain ⟨d, hd1_pos, hd2_le, hm_d⟩ := hexc
      refine sum3_of_eq
        (isBaseGPalindrome_pal5 hg2 hd4_pos hd4_lt (b := a) (c := g - 2) (by omega) (by omega))
        (isBaseGPalindrome_pal3 hg2 (a := 1) (b := d + 1) le_rfl (by omega) (by omega))
        (isBaseGPalindrome_of_lt hg2 (n := d - 1) (by omega)) ?_
      set c := g - 2
      set e := d - 1
      have hb_c : b = c + 1 := by omega
      have hg_c : g = c + 2 := by omega
      have hd_e : d = e + 1 := by omega
      rw [hn_m, hm_d, pal5_def, pal5_def, pal3_def, hb_c, hd_e, hg_c]
      ring
    · have hm_two : IsSumOfTwoPalindromes g m :=
        le_three_digit_isSumOfTwoPalindromes_of_ne hg hm_lt_cube hm_lt_201.ne
          (fun d hd1 hd2 hmd ↦ hexc ⟨d, hd1, hd2, hmd⟩)
      obtain ⟨p₂, p₃, hp₂, hp₃, hm_eq⟩ := isSumOfTwoPalindromes_iff.mp hm_two
      exact sum3_of_eq (isBaseGPalindrome_pal5 hg2 hd4_pos hd4_lt (b := a) (c := b)
        (by omega) (by omega)) hp₂ hp₃ (by omega)

/-- Every five-digit integer in base `g ≥ 5` is a sum of three base-`g` palindromes. -/
theorem five_digit_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 5) : IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  obtain ⟨hlo, hhi⟩ := (Nat.length_digits_eq_iff hg2 (by decide)).mp hlen
  simp only [Nat.reduceSub] at hlo
  have hn_eq := eq_digits_five hhi
  set d4 := digit g n 4
  set d3 := digit g n 3
  set d2 := digit g n 2
  set d1 := digit g n 1
  set d0 := digit g n 0
  have hd4_lt : d4 < g := digit_lt (by omega) n 4
  have hd3_lt : d3 < g := digit_lt (by omega) n 3
  have hd2_lt : d2 < g := digit_lt (by omega) n 2
  have hd1_lt : d1 < g := digit_lt (by omega) n 1
  have hd0_lt : d0 < g := digit_lt (by omega) n 0
  have hd4_pos : 1 ≤ d4 := by
    have hpos : 0 < n := by
      have : 0 < g ^ 4 := pow_pos (by omega) 4
      omega
    simpa [hlen, d4] using digit_length_sub_one_pos hg2 hpos
  rcases le_or_gt (pal5 g d4 d3 0) n with hle | hlt
  · refine five_digit_ge_pal5 hg hd4_pos hd4_lt hd3_lt hle ?_
    have htail : d2 * g ^ 2 + d1 * g + d0 < g ^ 3 := by
      have h1 : d2 * g ^ 2 ≤ (g - 1) * g ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have h2 : d1 * g ≤ (g - 1) * g := Nat.mul_le_mul_right _ (by omega)
      set b := g - 1
      have hg' : g = b + 1 := by omega
      have hcube : b * g ^ 2 + b * g + g = g ^ 3 := by rw [hg']; ring
      omega
    have hp5 : pal5 g d4 d3 0 = d4 * g ^ 4 + d3 * g ^ 3 + (d3 * g + d4) := by
      rw [pal5_def]; ring
    omega
  · have hp5 : pal5 g d4 d3 0 = d4 * g ^ 4 + d3 * g ^ 3 + (d3 * g + d4) := by
      rw [pal5_def]; ring
    have htail_lt : d2 * g ^ 2 + d1 * g + d0 < d3 * g + d4 := by omega
    have hd3g_lt : d3 * g + d4 < g ^ 2 := by
      have hmul : d3 * g ≤ (g - 1) * g := Nat.mul_le_mul_right _ (by omega)
      set b := g - 1
      have hg' : g = b + 1 := by omega
      have hsq : b * g + g = g ^ 2 := by rw [hg']; ring
      omega
    have hd2_0 : d2 = 0 := by
      by_contra hnz
      have hge : g ^ 2 ≤ d2 * g ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hn_red : n = d4 * g ^ 4 + d3 * g ^ 3 + d1 * g + d0 := by
      rw [hn_eq, hd2_0]; ring
    exact five_digit_lt_pal5 hg hd4_pos hd4_lt hd3_lt hn_red (by omega)

/-- Concrete witness at `g = 5` and `n = 1400 = (21100)_5` showing that running Steps 1–2 of the
odd-length Type A algorithm at half-length `m = 2` produces a normal five-digit Type A.4 input
with leading digit `2 ≠ 1` whose second-step carry is `c₂ = 2` while `z₂ = 3 ≠ 5 - 1` (and whose
unadjusted configuration `pal5 5 x₁ x₂ 0 + pal4 5 y₁ y₂ + pal3 5 z₁ z₂ = 1435 ≠ 1400` requires an
adjustment outside the `z_m = g - 1` branch). -/
theorem algI_m_eq_two_z2_ne_pred_counterexample :
    let g := 5
    let n := 1400
    let x₁ := initX1 g n
    let y₁ := initY1 g n
    let z₁ := initZ1 g n
    let c₁ := (x₁ + y₁ + z₁) / g
    let x₂ :=
      if z₁ < digit g n 2 then modDigit g ((digit g n 3 : ℤ) - (y₁ : ℤ))
      else modDigit g ((digit g n 3 : ℤ) - (y₁ : ℤ) - 1)
    let y₂ := modDigit g ((digit g n 2 : ℤ) - (z₁ : ℤ) - 1)
    let z₂ := modDigit g ((digit g n 1 : ℤ) - (x₂ : ℤ) - (y₂ : ℤ) - (c₁ : ℤ))
    let c₂ := (x₂ + y₂ + z₂ + c₁ - digit g n 1) / g
    Nat.digits g n = [0, 0, 1, 1, 2] ∧
      (Nat.digits g n).length = 5 ∧
      digit g n 4 = 2 ∧
      digit g n 4 ≠ 1 ∧
      classifyType g n = .A4 ∧
      IsNormalNumber g n ∧
      x₁ = 1 ∧ y₁ = 3 ∧ z₁ = 1 ∧ c₁ = 1 ∧
      x₂ = 2 ∧ y₂ = 4 ∧ z₂ = 3 ∧ c₂ = 2 ∧
      z₂ ≠ g - 1 ∧
      pal5 g x₁ x₂ 0 + pal4 g y₁ y₂ + pal3 g z₁ z₂ ≠ n := by
  dsimp only
  have hdigits : Nat.digits 5 1400 = [0, 0, 1, 1, 2] := by decide
  have hlen : (Nat.digits 5 1400).length = 5 := by rw [hdigits]; rfl
  have hd4 : digit 5 1400 4 = 2 := by rw [digit_def]; decide
  have hd3 : digit 5 1400 3 = 1 := by rw [digit_def]; decide
  have hd2 : digit 5 1400 2 = 1 := by rw [digit_def]; decide
  have hd1 : digit 5 1400 1 = 0 := by rw [digit_def]; decide
  have hd0 : digit 5 1400 0 = 0 := by rw [digit_def]; decide
  have htype : classifyType 5 1400 = .A4 := by
    have hspec := classifyType_spec (g := 5) (n := 1400) le_rfl (by omega)
    dsimp only at hspec
    rw [hlen] at hspec
    simp only [Nat.reduceSub, hd4, hd3, hd2, hd0, modDigit_def] at hspec
    cases hc : classifyType 5 1400 <;> rw [hc] at hspec <;> revert hspec <;> decide
  have hnorm : IsNormalNumber 5 1400 := by
    rw [isNormalNumber_iff, isSpecialNumber_iff, assocP1Len_def, htype, hlen]
    decide
  have hx1 : initX1 5 1400 = 1 := by
    rw [initX1_def]
    dsimp only
    simp only [htype, hlen, Nat.reduceSub, hd4]
  have hy1 : initY1 5 1400 = 3 := by
    rw [initY1_def]
    dsimp only
    rw [htype]
  have hz1 : initZ1 5 1400 = 1 := by
    rw [initZ1_def]
    dsimp only
    rw [htype]
  refine ⟨hdigits, hlen, hd4, by rw [hd4]; decide, htype, hnorm, hx1, hy1, hz1, ?_⟩
  rw [hx1, hy1, hz1, hd3, hd2, hd1, modDigit_def, modDigit_def, modDigit_def,
    modDigit_def, pal5_def, pal4_def, pal3_def]
  decide

end Papers.arxiv_1602_06208
