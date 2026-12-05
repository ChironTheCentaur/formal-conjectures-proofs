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

public import FormalConjecturesProofs.Green95CLB.SmallDigits
public import FormalConjecturesProofs.Green95CLB.AlgorithmTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Representation of Six-Digit and Sub-Seven-Digit Integers as Sums of Base-`g` Palindromes

This module formalizes the six-digit case and the combined sub-seven-digit theorem for representing
positive integers in base `g ≥ 5` as sums of at most three base-`g` palindromes under standard
Lean axioms.

When a six-digit base-`g` integer `n` has leading digit `δ_5 ≠ 1`, `n` is of Type A with first
palindrome length `6` and is handled by the half-length `m = 3` specialization of Algorithm II
together with explicit three-palindrome adjustments on the zero-carry central corner
`c_3 = y_3 = y_2 = z_2 = c_2 = 0`. When `δ_5 = 1`, `n` is decomposed directly according to the
least nonnegative residue `D(δ_0 - δ_4 + 1)` and the inner digits `δ_4, δ_3, δ_2, δ_1`. Combining
the six-digit theorem with the one- through five-digit theorems from `SmallDigits` yields the
complete sub-seven-digit representation theorem.

## Main declarations

* `Papers.arxiv_1602_06208.six_digit_isSumOfThreePalindromes`: every six-digit integer in base
  `g ≥ 5` is a sum of three base-`g` palindromes.
* `Papers.arxiv_1602_06208.small_cases_isSumOfThreePalindromes`: every positive integer with
  fewer than seven digits in base `g ≥ 5` is a sum of three base-`g` palindromes.
* `Papers.arxiv_1602_06208.lt_pow_six_isSumOfThreePalindromes`: every nonnegative integer
  `n < g ^ 6` (`5 ≤ g`) is a sum of three base-`g` palindromes.

## Source correspondence

* Section 4, Proposition 4.1: `small_cases_isSumOfThreePalindromes`,
  `lt_pow_six_isSumOfThreePalindromes`.
* Section 4, Lemma 4.6: `six_digit_isSumOfThreePalindromes`.

## Formalization Notes

* In the proof of Lemma 4.6, Case `δ_5 = 1`, Subcase v.d (`δ_4 = 3`, `δ_3 = 0`, `δ_0 = 2`,
  `arXiv:1602.06208v2`, Section 4), the displayed prose formula for the column-`1` carry writes
  `c_1 = (2 + y + D(δ_1 - 1 - y) - δ_1) / g` instead of
  `c_1 = (1 + y + D(δ_1 - 1 - y) - δ_1) / g`. The palindrome array immediately preceding that
  display is exact: column `0` contributes `1 + 2 + (g - 1) = g + 2` (carry `1` into column `1`),
  and column `1` sums to `0 + (y - c_2 + 1 + c_1) + (D(δ_1 - 1 - y) + (c_2 - 1) - c_1) + 1 =
  1 + y + D(δ_1 - 1 - y) ≡ δ_1 (mod g)`, so `c_1 ∈ {0, 1}` holds a fortiori.
-/

public section

namespace Papers.arxiv_1602_06208

/-! ### Positional Digit, Carry, and Digit-Pair Helpers -/

private lemma mod_pow_succ (g n i : ℕ) :
    n % g ^ (i + 1) = digit g n i * g ^ i + n % g ^ i := by
  have h1 := (Nat.mod_add_div (n % g ^ (i + 1)) (g ^ i)).symm
  have hmod : (n % g ^ (i + 1)) % g ^ i = n % g ^ i :=
    Nat.mod_mod_of_dvd n (pow_dvd_pow g (Nat.le_succ i))
  have hdiv : (n % g ^ (i + 1)) / g ^ i = digit g n i := by
    rw [pow_succ, Nat.mod_mul_right_div_self, digit_def]
  rw [hmod, hdiv] at h1
  linarith

private lemma eq_digits_six {g n : ℕ} (hn : n < g ^ 6) :
    n = digit g n 5 * g ^ 5 + digit g n 4 * g ^ 4 + digit g n 3 * g ^ 3 +
      digit g n 2 * g ^ 2 + digit g n 1 * g + digit g n 0 := by
  have h := (Nat.mod_eq_of_lt hn).symm
  rw [mod_pow_succ g n 5, mod_pow_succ g n 4, mod_pow_succ g n 3, mod_pow_succ g n 2,
    mod_pow_succ g n 1, mod_pow_succ g n 0, pow_zero, Nat.mod_one, pow_one] at h
  linarith

private lemma sum3_of_eq {g n p₁ p₂ p₃ : ℕ} (hp₁ : IsBaseGPalindrome g p₁)
    (hp₂ : IsBaseGPalindrome g p₂) (hp₃ : IsBaseGPalindrome g p₃) (heq : n = p₁ + p₂ + p₃) :
    IsSumOfThreePalindromes g n :=
  isSumOfThreePalindromes_iff.mpr ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, heq⟩

private lemma isBaseGPalindrome_of_mem_length {g p l : ℕ} (hg : 2 ≤ g) (hl : 1 ≤ l)
    (hmem : p ∈ Nat.basePalindromesOfLength g l) : IsBaseGPalindrome g p :=
  isBaseGPalindrome_of_isBasePalindrome
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg hl).mp hmem).1

private lemma exists_digit_pair_sum {g S lo : ℕ} (hg : 1 ≤ g) (hlo : 2 * lo ≤ S)
    (hhi : S ≤ 2 * (g - 1)) :
    ∃ x y, lo ≤ x ∧ x < g ∧ lo ≤ y ∧ y < g ∧ x + y = S := by
  refine ⟨min (g - 1) (S - lo), S - min (g - 1) (S - lo), ?_⟩
  omega

private lemma nat_eq_add_div_mul_of_emod_eq {g S d : ℕ} (_hg : 0 < g) (hd : d < g)
    (hmod : (S : ℤ) % (g : ℤ) = (d : ℤ) % (g : ℤ)) :
    S = d + S / g * g := by
  have hmodN : S % g = d := by
    have h1 : ((S % g : ℕ) : ℤ) = ((d % g : ℕ) : ℤ) := by
      push_cast
      exact hmod
    have h2 : S % g = d % g := Nat.cast_inj.mp h1
    rwa [Nat.mod_eq_of_lt hd] at h2
  have hdiv := (Nat.mod_add_div S g).symm
  rw [hmodN, mul_comm] at hdiv
  exact hdiv

private lemma add_modDigit_sub_eq {g d a : ℕ} (hg : 0 < g) (hd : d < g) :
    a + modDigit g ((d : ℤ) - (a : ℤ)) =
      d + (a + modDigit g ((d : ℤ) - (a : ℤ))) / g * g := by
  refine nat_eq_add_div_mul_of_emod_eq hg hd ?_
  rw [Nat.cast_add, Int.add_emod, intCast_modDigit_emod hg, ← Int.add_emod]
  have h : (a : ℤ) + ((d : ℤ) - (a : ℤ)) = (d : ℤ) := by ring
  rw [h]

private lemma exists_carry_of_emod_eq {g S d : ℕ} (hg : 0 < g) (hd : d < g)
    (hmod : (S : ℤ) % (g : ℤ) = (d : ℤ) % (g : ℤ)) :
    ∃ c : ℕ, S = d + c * g ∧ c = S / g :=
  ⟨S / g, nat_eq_add_div_mul_of_emod_eq hg hd hmod, rfl⟩

private lemma exists_carry_add_modDigit_sub {g d a : ℕ} (hg : 0 < g) (hd : d < g) :
    ∃ c : ℕ, a + modDigit g ((d : ℤ) - (a : ℤ)) = d + c * g ∧
      c = (a + modDigit g ((d : ℤ) - (a : ℤ))) / g :=
  ⟨_, add_modDigit_sub_eq hg hd, rfl⟩

private lemma int_col3_of_nat_eq {g a b c d k : ℕ} (h : a + b + c = d + k * g) :
    (a : ℤ) + b + c = d + (k : ℤ) * g := by
  have hZ := congrArg (Nat.cast (R := ℤ)) h
  push_cast at hZ
  linarith

private lemma int_col3_sub_of_nat_eq {g a b c u d k : ℕ} (h : a + b + u + c = d + k * g) :
    (a : ℤ) + b + c = d + (k : ℤ) * g - u := by
  have hZ := congrArg (Nat.cast (R := ℤ)) h
  push_cast at hZ
  linarith

private lemma ne_two_zero_one_of_mod_ne_one {g m : ℕ} (hg : 2 ≤ g) (hm : m % g ≠ 1) :
    m ≠ 2 * g ^ 2 + 1 := by
  intro heq
  apply hm
  rw [heq, show 2 * g ^ 2 + 1 = 1 + g * (2 * g) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]

private lemma mod_two_digit_exc {g d : ℕ} (hd : d < g) : ((d + 1) * g + d) % g = d := by
  rw [show (d + 1) * g + d = d + g * (d + 1) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

private lemma d0_of_modDigit_eq_zero {g d4 d0 : ℕ} (hg : 5 ≤ g) (hd4 : d4 < g) (hd0 : d0 < g)
    (h0 : modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1) = 0) :
    (d4 = 0 ∧ d0 = g - 1) ∨ (1 ≤ d4 ∧ d0 + 1 = d4) := by
  obtain ⟨_, k, hk⟩ := (modDigit_eq_iff (by omega)).mp h0
  push_cast at hk
  have hk_lo : 0 ≤ k := by
    by_contra hneg
    have hmul : k * (g : ℤ) ≤ (-1) * (g : ℤ) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hk_hi : k ≤ 1 := by
    by_contra hgt
    have hmul : 2 * (g : ℤ) ≤ k * (g : ℤ) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  rcases eq_or_ne k 0 with rfl | hk1
  · right
    omega
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    left
    omega

private lemma d0_of_modDigit_eq_pred {g d4 d0 : ℕ} (hg : 5 ≤ g) (hd4 : d4 < g) (hd0 : d0 < g)
    (hpred : modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1) = g - 1) :
    (d4 ≤ 1 ∧ d0 = d4 + g - 2) ∨ (2 ≤ d4 ∧ d0 + 2 = d4) := by
  obtain ⟨_, k, hk⟩ := (modDigit_eq_iff (by omega)).mp hpred
  have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
  rw [hg1] at hk
  have hk_lo : -1 ≤ k := by
    by_contra hneg
    have hmul : k * (g : ℤ) ≤ (-2) * (g : ℤ) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hk_hi : k ≤ 0 := by
    by_contra hgt
    have hmul : 1 * (g : ℤ) ≤ k * (g : ℤ) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  rcases eq_or_ne k 0 with rfl | hkm1
  · left
    omega
  · have hk_eq : k = -1 := by omega
    subst hk_eq
    right
    omega

/-! ### Part 1: Six-Digit Integers with Leading Digit `δ_5 ≠ 1` -/

private lemma six_digit_leading_ne_one {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 6) (hd5 : digit g n 5 ≠ 1) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  by_cases hexc : algIIC g n 3 3 = 0 ∧ algIIY g n 3 3 = 0 ∧ algIIY g n 3 2 = 0 ∧
      algIIZ g n 3 2 = 0 ∧ algIIC g n 3 2 = 0
  · obtain ⟨hn_eq, hx1_lo, hx1_hi, hy1_lo, hy1_hi, hz1_lo, hz1_hi, hx2_hi, hcorner⟩ :=
      algII_m3_exceptional_temp_eq hg hlen hd5 hexc
    set x₁ := initX1 g n
    set x₂ := algIIX g n 3 2
    set y₁ := initY1 g n
    set z₁ := initZ1 g n
    rcases eq_zero_or_pos x₂ with hx2_0 | hx2_pos
    · by_cases hy1_gm1 : y₁ = g - 1
      · obtain ⟨hz1_gm1, hx1_ne⟩ := hcorner hx2_0 hy1_gm1
        refine sum3_of_eq
          (isBaseGPalindrome_pal6 hg2 (a := x₁ + 1) (b := 0) (c := 0)
            (by omega) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_pal2 hg2 (a := 1) (by omega))
          (isBaseGPalindrome_of_lt hg2 (n := g - 4) (by omega)) ?_
        apply Nat.cast_inj (R := ℤ) |>.mp
        rw [hn_eq, hx2_0, hy1_gm1, hz1_gm1, pal6_def, pal5_def, pal4_def, pal6_def, pal2_def]
        have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
        have hg4 : ((g - 4 : ℕ) : ℤ) = (g : ℤ) - 4 := by omega
        push_cast
        rw [hg1, hg4]
        ring
      · obtain ⟨hlo, hhi⟩ := (Nat.length_digits_eq_iff hg2 (by decide)).mp hlen
        simp only [Nat.reduceSub] at hlo
        have hd5_pos : 1 ≤ digit g n 5 := by
          have hpos : 0 < n := by
            have : 0 < g ^ 5 := pow_pos (by omega) 5
            omega
          simpa [hlen] using digit_length_sub_one_pos hg2 hpos
        have hd5_ge2 : 2 ≤ digit g n 5 := by omega
        have hn_ge_2pow5 : 2 * g ^ 5 ≤ n := by
          have hdig := eq_digits_six hhi
          have hmul : 2 * g ^ 5 ≤ digit g n 5 * g ^ 5 := Nat.mul_le_mul_right _ hd5_ge2
          omega
        have hx1_ge2 : 2 ≤ x₁ := by
          by_contra hx1_lt2
          have hx1_eq1 : x₁ = 1 := by omega
          have hy1_le : y₁ ≤ g - 2 := by omega
          have hz1_le : z₁ ≤ g - 1 := by omega
          have hp_lt : n < 2 * g ^ 5 := by
            have hy_mul : y₁ * g ^ 4 ≤ (g - 2) * g ^ 4 := Nat.mul_le_mul_right _ hy1_le
            have hz_mul : z₁ * g ^ 3 ≤ (g - 1) * g ^ 3 := Nat.mul_le_mul_right _ hz1_le
            have hlow : 1 + y₁ + z₁ < g ^ 4 := by
              have h3g : 1 + y₁ + z₁ < 3 * g := by omega
              have hg3 : 3 ≤ g ^ 3 := by
                have h5 : 5 ^ 3 ≤ g ^ 3 := Nat.pow_le_pow_left hg 3
                omega
              have hmul4 : 3 * g ≤ g ^ 4 := by
                calc
                  3 * g ≤ g ^ 3 * g := Nat.mul_le_mul_right g hg3
                  _ = g ^ 4 := by ring
              omega
            set b := g - 2
            have hgb : g = b + 2 := by omega
            have hg1b : g - 1 = b + 1 := by omega
            have hcomb : g ^ 5 + b * g ^ 4 + (b + 1) * g ^ 3 + g ^ 3 + g ^ 4 = 2 * g ^ 5 := by
              rw [hgb]
              ring
            rw [hn_eq, hx1_eq1, hx2_0, pal6_def, pal5_def, pal4_def]
            rw [hg1b] at hz_mul
            linarith
          omega
        refine sum3_of_eq
          (isBaseGPalindrome_pal6 hg2 (a := x₁ - 1) (b := g - 1) (c := 0)
            (by omega) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_pal5 hg2 (a := y₁ + 1) (b := 0) (c := g - 2)
            (by omega) (by omega) (by omega) (by omega))
          (isBaseGPalindrome_pal4 hg2 (a := z₁) (b := 1)
            hz1_lo hz1_hi (by omega)) ?_
        apply Nat.cast_inj (R := ℤ) |>.mp
        rw [hn_eq, hx2_0, pal6_def, pal5_def, pal4_def, pal6_def, pal5_def, pal4_def]
        have hx1' : ((x₁ - 1 : ℕ) : ℤ) = (x₁ : ℤ) - 1 := by omega
        have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
        have hg2' : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
        push_cast
        rw [hx1', hg1, hg2']
        ring
    · refine sum3_of_eq
        (isBaseGPalindrome_pal6 hg2 (a := x₁) (b := x₂ - 1) (c := g - 1)
          hx1_lo hx1_hi (by omega) (by omega))
        (isBaseGPalindrome_pal5 hg2 (a := y₁) (b := 1) (c := 1)
          hy1_lo hy1_hi (by omega) (by omega))
        (isBaseGPalindrome_pal4 hg2 (a := z₁) (b := 0)
          hz1_lo hz1_hi (by omega)) ?_
      apply Nat.cast_inj (R := ℤ) |>.mp
      rw [hn_eq, pal6_def, pal5_def, pal4_def, pal6_def, pal5_def]
      have hx2' : ((x₂ - 1 : ℕ) : ℤ) = (x₂ : ℤ) - 1 := by omega
      have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
      push_cast
      rw [hx2', hg1]
      ring
  · obtain ⟨hp1, hp2, hp3, hsum⟩ := algII_six_digit_correct_of_not_exc hg hlen hd5 hexc
    exact sum3_of_eq
      (isBaseGPalindrome_of_mem_length hg2 (by decide) hp1)
      (isBaseGPalindrome_of_mem_length hg2 (by decide) hp2)
      (isBaseGPalindrome_of_mem_length hg2 (by decide) hp3)
      hsum

/-! ### Part 2: Six-Digit Integers with Leading Digit `δ_5 = 1` -/

/-- Cases (i) and (ii) for `δ_5 = 1`: whenever `z₁ = D(δ_0 - δ_4 + 1) ≥ 1` and `z₁ + 2 ≤ g + δ_2`
(covering both `1 ≤ z₁ ≤ g - 2` and `z₁ = g - 1` with `δ_2 ≥ 1`), `n` is a sum of two five-digit
palindromes and one three-digit palindrome. -/
private lemma six_digit_one_cases_i_ii {g n d4 d3 d2 d1 d0 : ℕ} (hg : 5 ≤ g)
    (hd4 : d4 < g) (hd3 : d3 < g) (hd2 : d2 < g) (hd1 : d1 < g) (hd0 : d0 < g)
    (hn_eq : n = g ^ 5 + d4 * g ^ 4 + d3 * g ^ 3 + d2 * g ^ 2 + d1 * g + d0)
    (hz1_pos : 1 ≤ modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1))
    (hz1_room : modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1) + 2 ≤ g + d2) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  set z1 := modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1)
  have hz1_lt : z1 < g := modDigit_lt (by omega) _
  obtain ⟨x1, y1, hx1_pos, hx1_lt, hy1_pos, hy1_lt, hxy1⟩ :=
    exists_digit_pair_sum (g := g) (S := g + d4 - 1) (lo := 1) (by omega) (by omega) (by omega)
  obtain ⟨c1, hS1_eq, hc1_def⟩ :=
    exists_carry_of_emod_eq (S := x1 + y1 + z1) (by omega) hd0 (by
      have hxyZ : (x1 : ℤ) + (y1 : ℤ) = (g : ℤ) + (d4 : ℤ) - 1 := by omega
      rw [show ((x1 + y1 + z1 : ℕ) : ℤ) = ((x1 : ℤ) + (y1 : ℤ)) + (z1 : ℤ) by push_cast; ring,
        Int.add_emod, intCast_modDigit_emod (by omega), ← Int.add_emod, hxyZ]
      have h : (g : ℤ) + (d4 : ℤ) - 1 + ((d0 : ℤ) - (d4 : ℤ) + 1) =
          (d0 : ℤ) + 1 * (g : ℤ) := by ring
      rw [h, Int.add_mul_emod_self_right])
  have hc1_pos : 1 ≤ c1 := hc1_def ▸ Nat.div_pos (by omega) (by omega)
  have hc1_le2 : c1 ≤ 2 := hc1_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  obtain ⟨x2, y2, _, hx2_lt, _, hy2_lt, hxy2⟩ :=
    exists_digit_pair_sum (g := g) (S := g + d3 - 1) (lo := 0) (by omega) (by omega) (by omega)
  set z2 := modDigit g ((d1 : ℤ) - ((x2 + y2 + c1 : ℕ) : ℤ))
  have hz2_lt : z2 < g := modDigit_lt (by omega) _
  obtain ⟨c2, hS2_eq, hc2_def⟩ :=
    exists_carry_add_modDigit_sub (g := g) (d := d1) (a := x2 + y2 + c1) (by omega) hd1
  have hc2_pos : 1 ≤ c2 := hc2_def ▸ Nat.div_pos (by omega) (by omega)
  have hc2_le2 : c2 ≤ 2 := hc2_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  obtain ⟨x3, y3, _, hx3_lt, _, hy3_lt, hxy3⟩ :=
    exists_digit_pair_sum (g := g) (S := g + d2 - c2 - z1) (lo := 0)
      (by omega) (by omega) (by omega)
  refine sum3_of_eq
    (isBaseGPalindrome_pal5 hg2 hx1_pos hx1_lt hx2_lt hx3_lt)
    (isBaseGPalindrome_pal5 hg2 hy1_pos hy1_lt hy2_lt hy3_lt)
    (isBaseGPalindrome_pal3 hg2 hz1_pos hz1_lt hz2_lt) ?_
  have hc1Z : (x1 : ℤ) + y1 + z1 = d0 + (c1 : ℤ) * g := int_col3_of_nat_eq hS1_eq
  have hc2Z : (x2 : ℤ) + y2 + z2 = d1 + (c2 : ℤ) * g - c1 := int_col3_sub_of_nat_eq hS2_eq
  have col3 : (x2 : ℤ) + y2 = g + d3 - 1 := by omega
  have col4 : (x1 : ℤ) + y1 = g + d4 - 1 := by omega
  have col2 : (x3 : ℤ) + y3 + z1 = g + d2 - c2 := by omega
  apply Nat.cast_inj (R := ℤ) |>.mp
  calc
    ((n : ℕ) : ℤ)
        = (g + d4 - 1) * (g : ℤ) ^ 4 + (g + d3 - 1) * g ^ 3 +
            (g + d2 - c2) * g ^ 2 + (d1 + (c2 : ℤ) * g - c1) * g + (d0 + (c1 : ℤ) * g) := by
          rw [hn_eq]; push_cast; ring
    _ = (x1 + y1) * (g : ℤ) ^ 4 + (x2 + y2) * g ^ 3 + (x3 + y3 + z1) * g ^ 2 +
            (x2 + y2 + z2) * g + (x1 + y1 + z1) := by
          rw [← col4, ← col3, ← col2, ← hc2Z, ← hc1Z]
    _ = ((pal5 g x1 x2 x3 + pal5 g y1 y2 y3 + pal3 g z1 z2 : ℕ) : ℤ) := by
          rw [pal5_def, pal5_def, pal3_def]; push_cast; ring

/-- Case (iii) for `δ_5 = 1`: `D(δ_0 - δ_4 + 2) = 0` (i.e., `D(δ_0 - δ_4 + 1) = g - 1`) and
`δ_2 = 0`. -/
private lemma six_digit_one_case_iii {g n d4 d3 d1 d0 : ℕ} (hg : 5 ≤ g)
    (hd4 : d4 < g) (hd3 : d3 < g) (hd1 : d1 < g) (hd0 : d0 < g)
    (hn_eq : n = g ^ 5 + d4 * g ^ 4 + d3 * g ^ 3 + d1 * g + d0)
    (hpred : modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1) = g - 1) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  have hd0_rel := d0_of_modDigit_eq_pred hg hd4 hd0 hpred
  rcases le_or_gt d4 2 with hd4_le2 | hd4_ge3
  · set x1 := if d4 = 0 then g - 2 else g - 1
    set y1 := if d4 = 0 then 1 else d4
    have hx1_pos : 1 ≤ x1 := by simp only [x1]; split_ifs <;> omega
    have hx1_lt : x1 < g := by simp only [x1]; split_ifs <;> omega
    have hy1_pos : 1 ≤ y1 := by simp only [y1]; split_ifs <;> omega
    have hy1_lt : y1 < g := by simp only [y1]; split_ifs <;> omega
    have hxy1 : x1 + y1 = g + d4 - 1 := by simp only [x1, y1]; split_ifs <;> omega
    set c1 := if d4 = 2 then 2 else 1
    have hc1_eq : x1 + y1 + (g - 1) = d0 + c1 * g := by
      simp only [c1]
      rcases hd0_rel with ⟨hd4_1, hd0_eq⟩ | ⟨hd4_2, hd0_eq⟩
      · rw [ite_eq_right_iff.mpr (by omega)]
        omega
      · have hd4_eq2 : d4 = 2 := by omega
        subst hd4_eq2
        simp only [↓reduceIte]
        have : 2 * g = g + g := by ring
        omega
    obtain ⟨x2, y2, _, hx2_lt, _, hy2_lt, hxy2⟩ :=
      exists_digit_pair_sum (g := g) (S := d3) (lo := 0) (by omega) (by omega) (by omega)
    set z2 := modDigit g ((d1 : ℤ) - ((x2 + y2 + c1 : ℕ) : ℤ))
    have hz2_lt : z2 < g := modDigit_lt (by omega) _
    obtain ⟨c2, hS2_eq, hc2_def⟩ :=
      exists_carry_add_modDigit_sub (g := g) (d := d1) (a := x2 + y2 + c1) (by omega) hd1
    have hc1_le2 : c1 ≤ 2 := by simp only [c1]; split_ifs <;> decide
    have hS2_le : x2 + y2 + c1 + z2 ≤ 2 * g := by omega
    have hc2_le2 : c2 ≤ 2 := hc2_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    rcases le_or_gt c2 1 with hc2_le1 | hc2_gt1
    · obtain ⟨x3, y3, _, hx3_lt, _, hy3_lt, hxy3⟩ :=
        exists_digit_pair_sum (g := g) (S := g - c2 - z2) (lo := 0)
          (by omega) (by omega) (by omega)
      refine sum3_of_eq
        (isBaseGPalindrome_pal5 hg2 hx1_pos hx1_lt hx2_lt hx3_lt)
        (isBaseGPalindrome_pal5 hg2 hy1_pos hy1_lt hy2_lt hy3_lt)
        (isBaseGPalindrome_pal4 hg2 (a := g - 1) (b := z2) (by omega) (by omega) hz2_lt) ?_
      have hc1Z : (x1 : ℤ) + y1 + ((g - 1 : ℕ) : ℤ) = d0 + (c1 : ℤ) * g :=
        int_col3_of_nat_eq hc1_eq
      have hc2Z : (x2 : ℤ) + y2 + z2 = d1 + (c2 : ℤ) * g - c1 := int_col3_sub_of_nat_eq hS2_eq
      have col4 : (x1 : ℤ) + y1 = g + d4 - 1 := by omega
      have col3 : (x2 : ℤ) + y2 + ((g - 1 : ℕ) : ℤ) = d3 + g - 1 := by omega
      have col2 : (x3 : ℤ) + y3 + z2 = g - c2 := by omega
      apply Nat.cast_inj (R := ℤ) |>.mp
      calc
        ((n : ℕ) : ℤ)
            = (g + d4 - 1) * (g : ℤ) ^ 4 + (d3 + g - 1) * g ^ 3 +
                (g - c2) * g ^ 2 + (d1 + (c2 : ℤ) * g - c1) * g + (d0 + (c1 : ℤ) * g) := by
              rw [hn_eq]; push_cast; ring
        _ = (x1 + y1) * (g : ℤ) ^ 4 + (x2 + y2 + ((g - 1 : ℕ) : ℤ)) * g ^ 3 +
                (x3 + y3 + z2) * g ^ 2 + (x2 + y2 + z2) * g +
                (x1 + y1 + ((g - 1 : ℕ) : ℤ)) := by
              rw [← col4, ← col3, ← col2, ← hc2Z, ← hc1Z]
        _ = ((pal5 g x1 x2 x3 + pal5 g y1 y2 y3 + pal4 g (g - 1) z2 : ℕ) : ℤ) := by
              rw [pal5_def, pal5_def, pal4_def]; push_cast; ring
    · have hc2_eq2 : c2 = 2 := by omega
      have hS2_ge : 2 * g ≤ x2 + y2 + c1 + z2 := by
        have hdiv := Nat.div_mul_le_self (x2 + y2 + c1 + z2) g
        rw [← hc2_def, hc2_eq2] at hdiv
        exact hdiv
      have hS2_2g : x2 + y2 + c1 + z2 = 2 * g := by omega
      have hc1_2 : c1 = 2 := by omega
      have hd4_2 : d4 = 2 := by
        by_contra hne
        simp only [c1, hne, ↓reduceIte] at hc1_2
        omega
      have hd0_0 : d0 = 0 := by
        rcases hd0_rel with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hd3_gm1 : d3 = g - 1 := by omega
      have hd1_0 : d1 = 0 := by
        rw [hc2_eq2, hS2_2g] at hS2_eq
        omega
      refine sum3_of_eq
        (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 2) (c := g - 2)
          le_rfl (by omega) (by omega) (by omega))
        (isBaseGPalindrome_pal3 hg2 (a := 1) (b := g - 3) le_rfl (by omega) (by omega))
        (isBaseGPalindrome_of_lt hg2 (n := g - 2) (by omega)) ?_
      apply Nat.cast_inj (R := ℤ) |>.mp
      rw [hn_eq, hd4_2, hd3_gm1, hd1_0, hd0_0, pal6_def, pal3_def]
      have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
      have hg2' : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
      have hg3' : ((g - 3 : ℕ) : ℤ) = (g : ℤ) - 3 := by omega
      push_cast
      rw [hg1, hg2', hg3']
      ring
  · have hd0_eq : d0 + 2 = d4 := by
      rcases hd0_rel with ⟨_, _⟩ | ⟨_, h⟩
      · omega
      · exact h
    set c4 := if d3 = 0 then 1 else 0
    set b := if d3 = 0 then g - 1 else d3 - 1
    have hc4_le1 : c4 ≤ 1 := by simp only [c4]; split_ifs <;> decide
    have hb_lt : b < g := by simp only [b]; split_ifs <;> omega
    have hb_eq : b + 1 = d3 + c4 * g := by simp only [b, c4]; split_ifs <;> omega
    set z := modDigit g ((d1 : ℤ) - ((2 - c4 + b : ℕ) : ℤ))
    have hz_lt : z < g := modDigit_lt (by omega) _
    obtain ⟨c2, hS2_eq, hc2_def⟩ :=
      exists_carry_add_modDigit_sub (g := g) (d := d1) (a := 2 - c4 + b) (by omega) hd1
    have h2mc4b_le : 2 - c4 + b ≤ g := by simp only [b, c4]; split_ifs <;> omega
    have hc2_le1 : c2 ≤ 1 := hc2_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    set a2 := 1 - c4
    set c_mid := 2 - c2
    refine sum3_of_eq
      (isBaseGPalindrome_pal6 hg2 (a := 1) (b := a2) (c := 0)
        le_rfl (by omega) (by omega) (by omega))
      (isBaseGPalindrome_pal5 hg2 (a := d4 - 1) (b := b) (c := c_mid)
        (by omega) (by omega) hb_lt (by omega))
      (isBaseGPalindrome_pal3 hg2 (a := g - 2) (b := z) (by omega) (by omega) hz_lt) ?_
    have hc2Z : (a2 : ℤ) + b + z = d1 + (c2 : ℤ) * g - 1 := by
      change (2 - c4 + b) + z = d1 + c2 * g at hS2_eq
      have ha2 : 2 - c4 + b = a2 + b + 1 := by omega
      rw [ha2] at hS2_eq
      exact int_col3_sub_of_nat_eq hS2_eq
    have hbZ : (b : ℤ) = d3 + (c4 : ℤ) * g - 1 := by
      have := congrArg (Nat.cast (R := ℤ)) hb_eq
      push_cast at this
      linarith
    have col4 : (a2 : ℤ) + ((d4 - 1 : ℕ) : ℤ) = d4 - c4 := by omega
    have col2 : (c_mid : ℤ) + ((g - 2 : ℕ) : ℤ) = g - c2 := by omega
    have col0 : (1 : ℤ) + ((d4 - 1 : ℕ) : ℤ) + ((g - 2 : ℕ) : ℤ) = d0 + g := by omega
    apply Nat.cast_inj (R := ℤ) |>.mp
    calc
      ((n : ℕ) : ℤ)
          = (g : ℤ) ^ 5 + (d4 - c4) * g ^ 4 + (d3 + (c4 : ℤ) * g - 1) * g ^ 3 +
              (g - c2) * g ^ 2 + (d1 + (c2 : ℤ) * g - 1) * g + (d0 + g) := by
            rw [hn_eq]; push_cast; ring
      _ = (g : ℤ) ^ 5 + (a2 + ((d4 - 1 : ℕ) : ℤ)) * g ^ 4 + b * g ^ 3 +
              (c_mid + ((g - 2 : ℕ) : ℤ)) * g ^ 2 + (a2 + b + z) * g +
              (1 + ((d4 - 1 : ℕ) : ℤ) + ((g - 2 : ℕ) : ℤ)) := by
            rw [← col4, ← hbZ, ← col2, ← hc2Z, ← col0]
      _ = ((pal6 g 1 a2 0 + pal5 g (d4 - 1) b c_mid + pal3 g (g - 2) z : ℕ) : ℤ) := by
            rw [pal6_def, pal5_def, pal3_def]; push_cast; ring

/-- Helper selecting `y ∈ {1, 2, 3}` with `D(δ_1 - 3 - y) ≤ g - 3` for Case (iv.b). -/
private lemma exists_y_case_ivb {g d1 : ℕ} (hg : 5 ≤ g) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≤ 3 ∧ modDigit g ((d1 : ℤ) - ((3 + y : ℕ) : ℤ)) ≤ g - 3 := by
  set u1 := modDigit g ((d1 : ℤ) - 4)
  have hu1_lt : u1 < g := modDigit_lt (by omega) _
  rcases le_or_gt u1 (g - 3) with hu1_ok | hu1_big
  · refine ⟨1, le_rfl, by decide, ?_⟩
    exact hu1_ok
  · rcases eq_or_ne u1 (g - 2) with hu1_gm2 | hu1_ne
    · refine ⟨2, by decide, by decide, ?_⟩
      obtain ⟨_, k, hk⟩ := (modDigit_eq_iff (by omega)).mp hu1_gm2
      have heq : modDigit g ((d1 : ℤ) - ((3 + 2 : ℕ) : ℤ)) = g - 3 := by
        refine (modDigit_eq_iff (by omega)).mpr ⟨by omega, k, ?_⟩
        have hg2 : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
        have hg3 : ((g - 3 : ℕ) : ℤ) = (g : ℤ) - 3 := by omega
        rw [hg2] at hk
        push_cast
        rw [hg3]
        linarith
      rw [heq]
    · have hu1_gm1 : u1 = g - 1 := by omega
      refine ⟨3, by decide, le_rfl, ?_⟩
      obtain ⟨_, k, hk⟩ := (modDigit_eq_iff (by omega)).mp hu1_gm1
      have heq : modDigit g ((d1 : ℤ) - ((3 + 3 : ℕ) : ℤ)) = g - 3 := by
        refine (modDigit_eq_iff (by omega)).mpr ⟨by omega, k, ?_⟩
        have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
        have hg3 : ((g - 3 : ℕ) : ℤ) = (g : ℤ) - 3 := by omega
        rw [hg1] at hk
        push_cast
        rw [hg3]
        linarith
      rw [heq]

/-- Case (iv) for `δ_5 = 1`: `D(δ_0 - δ_4 + 1) = 0` and `δ_3 ≠ 0`. -/
private lemma six_digit_one_case_iv {g n d4 d3 d2 d1 d0 : ℕ} (hg : 5 ≤ g)
    (hd4 : d4 < g) (hd3_pos : 1 ≤ d3) (hd3 : d3 < g) (hd2 : d2 < g) (hd1 : d1 < g) (hd0 : d0 < g)
    (hn_eq : n = g ^ 5 + d4 * g ^ 4 + d3 * g ^ 3 + d2 * g ^ 2 + d1 * g + d0)
    (h0 : modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1) = 0) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  have hd0_rel := d0_of_modDigit_eq_zero hg hd4 hd0 h0
  rcases ne_or_eq d4 (g - 1) with hd4_ne | hd4_gm1
  · obtain ⟨x1, y1, hx1_pos, hx1_lt, hy1_pos, hy1_lt, hxy1⟩ :=
      exists_digit_pair_sum (g := g) (S := g + d4) (lo := 1) (by omega) (by omega) (by omega)
    set c1 := if d4 = 0 then 1 else 2
    have hc1_eq : x1 + y1 + (g - 1) = d0 + c1 * g := by
      simp only [c1]
      rcases hd0_rel with ⟨rfl, rfl⟩ | ⟨hd4_pos, hd0_eq⟩
      · simp only [↓reduceIte]
        omega
      · rw [ite_eq_right_iff.mpr (by omega)]
        have : 2 * g = g + g := by ring
        omega
    have hc1_le2 : c1 ≤ 2 := by simp only [c1]; split_ifs <;> decide
    obtain ⟨x2, y2, _, hx2_lt, _, hy2_lt, hxy2⟩ :=
      exists_digit_pair_sum (g := g) (S := d3 - 1) (lo := 0) (by omega) (by omega) (by omega)
    set z2 := modDigit g ((d1 : ℤ) - ((x2 + y2 + c1 : ℕ) : ℤ))
    have hz2_lt : z2 < g := modDigit_lt (by omega) _
    obtain ⟨c2, hS2_eq, hc2_def⟩ :=
      exists_carry_add_modDigit_sub (g := g) (d := d1) (a := x2 + y2 + c1) (by omega) hd1
    have hc2_le1 : c2 ≤ 1 := hc2_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    obtain ⟨x3, y3, _, hx3_lt, _, hy3_lt, hxy3⟩ :=
      exists_digit_pair_sum (g := g) (S := 1 + d2 - c2) (lo := 0)
        (by omega) (by omega) (by omega)
    refine sum3_of_eq
      (isBaseGPalindrome_pal5 hg2 hx1_pos hx1_lt hx2_lt hx3_lt)
      (isBaseGPalindrome_pal5 hg2 hy1_pos hy1_lt hy2_lt hy3_lt)
      (isBaseGPalindrome_pal3 hg2 (a := g - 1) (b := z2) (by omega) (by omega) hz2_lt) ?_
    have hc1Z : (x1 : ℤ) + y1 + ((g - 1 : ℕ) : ℤ) = d0 + (c1 : ℤ) * g :=
      int_col3_of_nat_eq hc1_eq
    have hc2Z : (x2 : ℤ) + y2 + z2 = d1 + (c2 : ℤ) * g - c1 := int_col3_sub_of_nat_eq hS2_eq
    have col4 : (x1 : ℤ) + y1 = g + d4 := by omega
    have col3 : (x2 : ℤ) + y2 = d3 - 1 := by omega
    have col2 : (x3 : ℤ) + y3 + ((g - 1 : ℕ) : ℤ) = g + d2 - c2 := by omega
    apply Nat.cast_inj (R := ℤ) |>.mp
    calc
      ((n : ℕ) : ℤ)
          = (g : ℤ) ^ 5 + d4 * g ^ 4 + d3 * g ^ 3 + d2 * g ^ 2 + d1 * g + d0 := by
            rw [hn_eq]; push_cast; ring
      _ = (g + d4) * (g : ℤ) ^ 4 + (d3 - 1) * g ^ 3 + (g + d2 - c2) * g ^ 2 +
              (d1 + (c2 : ℤ) * g - c1) * g + (d0 + (c1 : ℤ) * g) := by
            ring
      _ = (x1 + y1) * (g : ℤ) ^ 4 + (x2 + y2) * g ^ 3 +
              (x3 + y3 + ((g - 1 : ℕ) : ℤ)) * g ^ 2 + (x2 + y2 + z2) * g +
              (x1 + y1 + ((g - 1 : ℕ) : ℤ)) := by
            rw [← col4, ← col3, ← col2, ← hc2Z, ← hc1Z]
      _ = ((pal5 g x1 x2 x3 + pal5 g y1 y2 y3 + pal3 g (g - 1) z2 : ℕ) : ℤ) := by
            rw [pal5_def, pal5_def, pal3_def]; push_cast; ring
  · have hd0_gm2 : d0 = g - 2 := by
      rcases hd0_rel with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    obtain ⟨y, hy_lo, hy_hi, hw_le⟩ := exists_y_case_ivb (g := g) (d1 := d1) hg
    set w := modDigit g ((d1 : ℤ) - ((3 + y : ℕ) : ℤ))
    obtain ⟨c1, hS1_eq, hc1_def⟩ :=
      exists_carry_add_modDigit_sub (g := g) (d := d1) (a := 3 + y) (by omega) hd1
    have hc1_le1 : c1 ≤ 1 := hc1_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    set x := modDigit g ((d3 : ℤ) - (y : ℤ))
    have hx_lt : x < g := modDigit_lt (by omega) _
    obtain ⟨c3, hS3_eq, hc3_def⟩ :=
      exists_carry_add_modDigit_sub (g := g) (d := d3) (a := y) (by omega) hd3
    have hc3_le1 : c3 ≤ 1 := hc3_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    set v0 := modDigit g ((d2 : ℤ) - ((x + c1 + 1 : ℕ) : ℤ))
    have hv0_lt : v0 < g := modDigit_lt (by omega) _
    obtain ⟨c2_0, hT0_eq, hc2_0_def⟩ :=
      exists_carry_add_modDigit_sub (g := g) (d := d2) (a := x + c1 + 1) (by omega) hd2
    have hT0_le : x + c1 + 1 + v0 ≤ 2 * g := by omega
    have hc2_0_le2 : c2_0 ≤ 2 := hc2_0_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    set μ := if c2_0 ≤ 1 then 0 else 1
    have hμ_le_x : μ ≤ x := by
      simp only [μ]
      split_ifs with hle
      · exact Nat.zero_le x
      · have hc2_2 : c2_0 = 2 := by omega
        have hge : 2 * g ≤ x + c1 + 1 + v0 := by
          have hdiv := Nat.div_mul_le_self (x + c1 + 1 + v0) g
          rw [← hc2_0_def, hc2_2] at hdiv
          exact hdiv
        omega
    set a3 := x - μ
    set v := modDigit g ((d2 : ℤ) - ((a3 + c1 + 1 : ℕ) : ℤ))
    have hv_lt : v < g := modDigit_lt (by omega) _
    obtain ⟨c2, hS2_eq, hc2_def⟩ :=
      exists_carry_add_modDigit_sub (g := g) (d := d2) (a := a3 + c1 + 1) (by omega) hd2
    have hc2_bounds : μ ≤ c2 ∧ c2 ≤ 1 ∧ y + μ - c2 ≤ 3 := by
      by_cases hle : c2_0 ≤ 1
      · have hμ0 : μ = 0 := by simp [μ, hle]
        have ha3 : a3 = x := by simp [a3, hμ0]
        have hv_eq : v = v0 := by simp [v, v0, ha3]
        have hc2_eq : c2 = c2_0 := by rw [hc2_def, hc2_0_def, ha3]
        omega
      · have hc2_2 : c2_0 = 2 := by omega
        have hge : 2 * g ≤ x + c1 + 1 + v0 := by
          have hdiv := Nat.div_mul_le_self (x + c1 + 1 + v0) g
          rw [← hc2_0_def, hc2_2] at hdiv
          exact hdiv
        have hT0_2g : x + c1 + 1 + v0 = 2 * g := by omega
        have hx_gm1 : x = g - 1 := by omega
        have hc1_1 : c1 = 1 := by omega
        have hd2_0 : d2 = 0 := by
          change x + c1 + 1 + v0 = d2 + c2_0 * g at hT0_eq
          rw [hc2_2, hT0_2g] at hT0_eq
          omega
        have hμ1 : μ = 1 := by simp [μ, hle]
        have ha3_gm2 : a3 = g - 2 := by omega
        have hv_0 : v = 0 := by
          simp only [v, hd2_0, ha3_gm2, hc1_1]
          refine (modDigit_eq_iff (by omega)).mpr ⟨by omega, -1, ?_⟩
          have hg2' : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
          push_cast
          rw [hg2']
          ring
        have hS2_g : a3 + c1 + 1 + v = g := by rw [ha3_gm2, hc1_1, hv_0]; omega
        have hc2_1 : c2 = 1 := by
          change c2 = (a3 + c1 + 1 + v) / g at hc2_def
          rw [hc2_def, hS2_g, Nat.div_self (by omega : 0 < g)]
        omega
    obtain ⟨hμ_le_c2, hc2_le1, hb2_le3⟩ := hc2_bounds
    set a2 := 3 - c3
    set b1 := g - 4
    set b2 := y + μ - c2
    set w' := w + (c2 - μ) + c3
    refine sum3_of_eq
      (isBaseGPalindrome_pal6 hg2 (a := 1) (b := a2) (c := a3)
        le_rfl (by omega) (by omega) (by omega))
      (isBaseGPalindrome_pal5 hg2 (a := b1) (b := b2) (c := v)
        (by omega) (by omega) (by omega) hv_lt)
      (isBaseGPalindrome_pal3 hg2 (a := 1) (b := w') le_rfl (by omega) (by omega)) ?_
    have hc1Z : (a2 : ℤ) + b2 + w' = d1 + (c1 : ℤ) * g := by
      have := congrArg (Nat.cast (R := ℤ)) hS1_eq
      change (((3 + y + w : ℕ) : ℤ)) = ((d1 + c1 * g : ℕ) : ℤ) at this
      have hsum : a2 + b2 + w' = 3 + y + w := by omega
      rw [← hsum] at this
      push_cast at this
      linarith
    have hc2Z : (a3 : ℤ) + v + 1 = d2 + (c2 : ℤ) * g - c1 := by
      have := congrArg (Nat.cast (R := ℤ)) hS2_eq
      change (((a3 + c1 + 1 + v : ℕ) : ℤ)) = ((d2 + c2 * g : ℕ) : ℤ) at this
      push_cast at this
      linarith
    have hc3Z : (a3 : ℤ) + b2 = d3 + (c3 : ℤ) * g - c2 := by
      have := congrArg (Nat.cast (R := ℤ)) hS3_eq
      change (((y + x : ℕ) : ℤ)) = ((d3 + c3 * g : ℕ) : ℤ) at this
      have hsum : a3 + b2 + c2 = y + x := by omega
      rw [← hsum] at this
      push_cast at this
      linarith
    have col4 : (a2 : ℤ) + b1 = d4 - c3 := by omega
    have col0 : (1 : ℤ) + b1 + 1 = d0 := by omega
    apply Nat.cast_inj (R := ℤ) |>.mp
    calc
      ((n : ℕ) : ℤ)
          = (g : ℤ) ^ 5 + (d4 - c3) * g ^ 4 + (d3 + (c3 : ℤ) * g - c2) * g ^ 3 +
              (d2 + (c2 : ℤ) * g - c1) * g ^ 2 + (d1 + (c1 : ℤ) * g) * g + d0 := by
            rw [hn_eq]; push_cast; ring
      _ = (g : ℤ) ^ 5 + (a2 + b1) * g ^ 4 + (a3 + b2) * g ^ 3 +
              (a3 + v + 1) * g ^ 2 + (a2 + b2 + w') * g + (1 + b1 + 1) := by
            rw [← col4, ← hc3Z, ← hc2Z, ← hc1Z, ← col0]
      _ = ((pal6 g 1 a2 a3 + pal5 g b1 b2 v + pal3 g 1 w' : ℕ) : ℤ) := by
            rw [pal6_def, pal5_def, pal3_def]; push_cast; ring

/-- Subcases (v.a), (v.b), and (v.c) for `δ_5 = 1`: `D(δ_0 - δ_4 + 1) = 0`, `δ_3 = 0`, and
`δ_4 ∈ {0, 1, 2}`. -/
private lemma six_digit_one_case_v_abc {g n d4 d2 d1 d0 : ℕ} (hg : 5 ≤ g)
    (hd4_le2 : d4 ≤ 2) (hd2 : d2 < g) (hd1 : d1 < g) (hd0 : d0 < g)
    (hn_eq : n = g ^ 5 + d4 * g ^ 4 + d2 * g ^ 2 + d1 * g + d0)
    (h0 : modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1) = 0) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  have hd0_rel := d0_of_modDigit_eq_zero hg (by omega) hd0 h0
  have htail_lt_cube : d2 * g ^ 2 + d1 * g + d0 < g ^ 3 := by
    have h1 : d2 * g ^ 2 ≤ (g - 1) * g ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h2 : d1 * g ≤ (g - 1) * g := Nat.mul_le_mul_right _ (by omega)
    set b := g - 1
    have hg' : g = b + 1 := by omega
    have hcube : b * g ^ 2 + b * g + g = g ^ 3 := by rw [hg']; ring
    omega
  rcases eq_or_ne d4 0 with rfl | hd4_ne0
  · have hd0_gm1 : d0 = g - 1 := by
      rcases hd0_rel with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    by_cases hspec : d2 = 0 ∧ d1 = g - 1
    · obtain ⟨hd2_0, hd1_gm1⟩ := hspec
      refine sum3_of_eq
        (isBaseGPalindrome_pal5 hg2 (a := g - 1) (b := 0) (c := 1)
          (by omega) (by omega) (by omega) (by omega))
        (isBaseGPalindrome_pal4 hg2 (a := g - 1) (b := g - 2)
          (by omega) (by omega) (by omega))
        (isBaseGPalindrome_pal3 hg2 (a := 1) (b := 0) le_rfl (by omega) (by omega)) ?_
      apply Nat.cast_inj (R := ℤ) |>.mp
      rw [hn_eq, hd2_0, hd1_gm1, hd0_gm1, pal5_def, pal4_def, pal3_def]
      have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
      have hg2' : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
      push_cast
      rw [hg1, hg2']
      ring
    · set m := d2 * g ^ 2 + d1 * g + (g - 2)
      have hn_m : n = pal6 g 1 0 0 + m := by
        rw [hn_eq, hd0_gm1, pal6_def]
        dsimp only [m]
        omega
      have hm_lt : m < g ^ 3 := by omega
      have hm_mod : m % g = g - 2 := by
        have h : m = (g - 2) + g * (d2 * g + d1) := by dsimp only [m]; ring
        rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hm201 : m ≠ 2 * g ^ 2 + 1 := ne_two_zero_one_of_mod_ne_one hg2 (by omega)
      have hm_exc : ∀ d, 1 ≤ d → d ≤ g - 2 → m ≠ (d + 1) * g + d := by
        intro d _ hd_hi heq
        have hmod := congrArg (· % g) heq
        rw [mod_two_digit_exc (by omega)] at hmod
        have hd_eq : d = g - 2 := by omega
        subst hd_eq
        have hq : d2 * g + d1 = g - 1 := by
          have : g * (d2 * g + d1) = g * (g - 1) := by
            have hg21 : g - 2 + 1 = g - 1 := by omega
            have hm_eq' : d2 * g ^ 2 + d1 * g + (g - 2) = (g - 1) * g + (g - 2) := by
              simpa [m, hg21] using heq
            linarith [show d2 * g ^ 2 + d1 * g = g * (d2 * g + d1) by ring,
              show (g - 1) * g = g * (g - 1) by ring]
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        apply hspec
        rcases eq_zero_or_pos d2 with rfl | hd2_pos
        · exact ⟨rfl, by simpa using hq⟩
        · have : g ≤ d2 * g := Nat.le_mul_of_pos_left g hd2_pos
          omega
      obtain ⟨p₂, p₃, hp₂, hp₃, hm_eq⟩ :=
        isSumOfTwoPalindromes_iff.mp
          (le_three_digit_isSumOfTwoPalindromes_of_ne hg hm_lt hm201 hm_exc)
      exact sum3_of_eq
        (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 0) (c := 0)
          le_rfl (by omega) (by omega) (by omega))
        hp₂ hp₃ (by omega)
  · rcases eq_or_ne d4 1 with rfl | hd4_ne1
    · have hd0_0 : d0 = 0 := by
        rcases hd0_rel with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      rcases le_or_gt (pal6 g 1 1 0) n with hge | hlt
      · set m := n - pal6 g 1 1 0
        have hn_m : n = pal6 g 1 1 0 + m := by omega
        have hp6_eq : pal6 g 1 1 0 = g ^ 5 + g ^ 4 + g + 1 := by rw [pal6_def]; ring
        have hm_lt : m < g ^ 3 := by omega
        have hm_mod : m % g = g - 1 := by
          have hmul : m + (g + 1) = g * (d2 * g + d1) := by
            have : n = g ^ 5 + g ^ 4 + d2 * g ^ 2 + d1 * g := by rw [hn_eq, hd0_0]; ring
            linarith
          have hmod : (m + 1) % g = 0 := by
            have h1 : m + 1 + g * 1 = g * (d2 * g + d1) := by linarith
            have := congrArg (· % g) h1
            simpa [Nat.add_mul_mod_self_left] using this
          have hdiv := Nat.mod_add_div m g
          have hlt_r : m % g < g := Nat.mod_lt m (by omega)
          have hr1 : (m % g + 1) % g = 0 := by
            have : (m % g + g * (m / g) + 1) % g = 0 := by rwa [hdiv]
            rwa [show m % g + g * (m / g) + 1 = (m % g + 1) + g * (m / g) by ring,
              Nat.add_mul_mod_self_left] at this
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt_r) with hr | hr
          · exact hr
          · rw [Nat.mod_eq_of_lt (by omega)] at hr1
            omega
        have hm201 : m ≠ 2 * g ^ 2 + 1 := ne_two_zero_one_of_mod_ne_one hg2 (by omega)
        have hm_exc : ∀ d, 1 ≤ d → d ≤ g - 2 → m ≠ (d + 1) * g + d := by
          intro d _ hd_hi heq
          have hmod := congrArg (· % g) heq
          rw [mod_two_digit_exc (by omega)] at hmod
          omega
        obtain ⟨p₂, p₃, hp₂, hp₃, hm_eq⟩ :=
          isSumOfTwoPalindromes_iff.mp
            (le_three_digit_isSumOfTwoPalindromes_of_ne hg hm_lt hm201 hm_exc)
        exact sum3_of_eq
          (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 1) (c := 0)
            le_rfl (by omega) (by omega) (by omega))
          hp₂ hp₃ (by omega)
      · have hp6_eq : pal6 g 1 1 0 = g ^ 5 + g ^ 4 + g + 1 := by rw [pal6_def]; ring
        have hsmall : d2 * g ^ 2 + d1 * g < g + 1 := by omega
        have hd2_0 : d2 = 0 := by
          by_contra hnz
          have : g ^ 2 ≤ d2 * g ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
          nlinarith
        have hd1_le1 : d1 ≤ 1 := by
          by_contra hgt
          have : 2 * g ≤ d1 * g := Nat.mul_le_mul_right g (by omega)
          omega
        rcases eq_or_ne d1 0 with hd1_0 | hd1_ne0
        · refine sum3_of_eq
            (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 0) (c := 0)
              le_rfl (by omega) (by omega) (by omega))
            (isBaseGPalindrome_pal4 hg2 (a := g - 1) (b := g - 1)
              (by omega) (by omega) (by omega))
            (isBaseGPalindrome_zero hg2) ?_
          apply Nat.cast_inj (R := ℤ) |>.mp
          rw [hn_eq, hd2_0, hd1_0, hd0_0, pal6_def, pal4_def]
          have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
          push_cast
          rw [hg1]
          ring
        · have hd1_1 : d1 = 1 := by omega
          refine sum3_of_eq
            (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 0) (c := 0)
              le_rfl (by omega) (by omega) (by omega))
            (isBaseGPalindrome_pal5 hg2 (a := 1) (b := 0) (c := 0)
              le_rfl (by omega) (by omega) (by omega))
            (isBaseGPalindrome_of_lt hg2 (n := g - 2) (by omega)) ?_
          apply Nat.cast_inj (R := ℤ) |>.mp
          rw [hn_eq, hd2_0, hd1_1, hd0_0, pal6_def, pal5_def]
          have hg2' : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
          push_cast
          rw [hg2']
          ring
    · have hd4_2 : d4 = 2 := by omega
      subst hd4_2
      have hd0_1 : d0 = 1 := by
        rcases hd0_rel with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      rcases le_or_gt (pal6 g 1 2 0) n with hge | hlt
      · set m := n - pal6 g 1 2 0
        have hn_m : n = pal6 g 1 2 0 + m := by omega
        have hp6_eq : pal6 g 1 2 0 = g ^ 5 + 2 * g ^ 4 + 2 * g + 1 := by rw [pal6_def]; ring
        have hm_lt : m < g ^ 3 := by omega
        have hm_mod : m % g = 0 := by
          have hmul : m = g * (d2 * g + d1 - 2) := by
            have hge2 : 2 ≤ d2 * g + d1 := by nlinarith
            have hsub : ((d2 * g + d1 - 2 : ℕ) : ℤ) = (d2 : ℤ) * g + d1 - 2 := by omega
            apply Nat.cast_inj (R := ℤ) |>.mp
            have hmZ : (m : ℤ) = (n : ℤ) - (pal6 g 1 2 0 : ℤ) := by omega
            rw [hmZ, hn_eq, hd0_1, hp6_eq]
            push_cast
            rw [hsub]
            ring
          rw [hmul, Nat.mul_mod_right]
        have hm201 : m ≠ 2 * g ^ 2 + 1 := ne_two_zero_one_of_mod_ne_one hg2 (by omega)
        have hm_exc : ∀ d, 1 ≤ d → d ≤ g - 2 → m ≠ (d + 1) * g + d := by
          intro d hd_lo _ heq
          have hmod := congrArg (· % g) heq
          rw [mod_two_digit_exc (by omega)] at hmod
          omega
        obtain ⟨p₂, p₃, hp₂, hp₃, hm_eq⟩ :=
          isSumOfTwoPalindromes_iff.mp
            (le_three_digit_isSumOfTwoPalindromes_of_ne hg hm_lt hm201 hm_exc)
        exact sum3_of_eq
          (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 2) (c := 0)
            le_rfl (by omega) (by omega) (by omega))
          hp₂ hp₃ (by omega)
      · have hp6_eq : pal6 g 1 2 0 = g ^ 5 + 2 * g ^ 4 + 2 * g + 1 := by rw [pal6_def]; ring
        have hsmall : d2 * g ^ 2 + d1 * g < 2 * g := by omega
        have hd2_0 : d2 = 0 := by
          by_contra hnz
          have : g ^ 2 ≤ d2 * g ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
          nlinarith
        have hd1_le1 : d1 ≤ 1 := by
          by_contra hgt
          have : 2 * g ≤ d1 * g := Nat.mul_le_mul_right g (by omega)
          omega
        rcases eq_or_ne d1 0 with hd1_0 | hd1_ne0
        · refine sum3_of_eq
            (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 1) (c := g - 1)
              le_rfl (by omega) (by omega) (by omega))
            (isBaseGPalindrome_pal2 hg2 (a := g - 2) (by omega))
            (isBaseGPalindrome_of_lt hg2 (n := 2) (by omega)) ?_
          apply Nat.cast_inj (R := ℤ) |>.mp
          rw [hn_eq, hd2_0, hd1_0, hd0_1, pal6_def, pal2_def]
          have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
          have hg2' : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
          push_cast
          rw [hg1, hg2']
          ring
        · have hd1_1 : d1 = 1 := by omega
          refine sum3_of_eq
            (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 0) (c := 0)
              le_rfl (by omega) (by omega) (by omega))
            (isBaseGPalindrome_pal5 hg2 (a := 2) (b := 0) (c := 0)
              (by decide) (by omega) (by omega) (by omega))
            (isBaseGPalindrome_of_lt hg2 (n := g - 2) (by omega)) ?_
          apply Nat.cast_inj (R := ℤ) |>.mp
          rw [hn_eq, hd2_0, hd1_1, hd0_1, pal6_def, pal5_def]
          have hg2' : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
          push_cast
          rw [hg2']
          ring

/-- Helper selecting `y ∈ {1, 2, 3}` with `1 ≤ D(δ_1 - 1 - y) ≤ g - 2` and sharp carry bounds for
Subcases (v.d) and (v.e). -/
private lemma exists_y_case_vde {g d1 : ℕ} (hg : 5 ≤ g) (hd1 : d1 < g) :
    ∃ y c1 : ℕ, 1 ≤ y ∧ y ≤ 3 ∧
      1 ≤ modDigit g ((d1 : ℤ) - ((1 + y : ℕ) : ℤ)) ∧
      modDigit g ((d1 : ℤ) - ((1 + y : ℕ) : ℤ)) ≤ g - 2 ∧
      1 + y + modDigit g ((d1 : ℤ) - ((1 + y : ℕ) : ℤ)) = d1 + c1 * g ∧
      c1 ≤ 1 ∧ 1 + c1 ≤ modDigit g ((d1 : ℤ) - ((1 + y : ℕ) : ℤ)) := by
  set u1 := modDigit g ((d1 : ℤ) - 2)
  have hu1_lt : u1 < g := modDigit_lt (by omega) _
  by_cases hmid : 1 ≤ u1 ∧ u1 ≤ g - 2
  · obtain ⟨c1, hc1_eq, hc1_def⟩ :=
      exists_carry_add_modDigit_sub (g := g) (d := d1) (a := 1 + 1) (by omega) hd1
    refine ⟨1, c1, le_rfl, by decide, ?_⟩
    have hrw : modDigit g ((d1 : ℤ) - ((1 + 1 : ℕ) : ℤ)) = u1 := by rfl
    rw [hrw] at hc1_eq hc1_def ⊢
    rcases eq_or_ne u1 (g - 2) with hu1_gm2 | hu1_ne
    · have hsum : 1 + 1 + u1 = g := by omega
      rw [hsum, Nat.div_self (by omega)] at hc1_def
      exact ⟨hmid.1, hmid.2, hc1_eq, by omega, by omega⟩
    · have hdiv0 : (1 + 1 + u1) / g = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0] at hc1_def
      exact ⟨hmid.1, hmid.2, hc1_eq, by omega, by omega⟩
  · rcases eq_or_ne u1 0 with hu1_0 | hu1_ne0
    · obtain ⟨c1, hc1_eq, hc1_def⟩ :=
        exists_carry_add_modDigit_sub (g := g) (d := d1) (a := 1 + 3) (by omega) hd1
      refine ⟨3, c1, by decide, le_rfl, ?_⟩
      obtain ⟨_, k, hk⟩ := (modDigit_eq_iff (by omega)).mp hu1_0
      push_cast at hk
      have hu3 : modDigit g ((d1 : ℤ) - ((1 + 3 : ℕ) : ℤ)) = g - 2 := by
        refine (modDigit_eq_iff (by omega)).mpr ⟨by omega, k - 1, ?_⟩
        have hg2 : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
        push_cast
        rw [hg2]
        linarith
      rw [hu3] at hc1_eq hc1_def ⊢
      have hdiv1 : (1 + 3 + (g - 2)) / g = 1 := by
        have h : 1 + 3 + (g - 2) = 2 + g * 1 := by omega
        rw [h, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      rw [hdiv1] at hc1_def
      exact ⟨by omega, by omega, hc1_eq, by omega, by omega⟩
    · have hu1_gm1 : u1 = g - 1 := by omega
      obtain ⟨c1, hc1_eq, hc1_def⟩ :=
        exists_carry_add_modDigit_sub (g := g) (d := d1) (a := 1 + 2) (by omega) hd1
      refine ⟨2, c1, by decide, by decide, ?_⟩
      obtain ⟨_, k, hk⟩ := (modDigit_eq_iff (by omega)).mp hu1_gm1
      have hu2 : modDigit g ((d1 : ℤ) - ((1 + 2 : ℕ) : ℤ)) = g - 2 := by
        refine (modDigit_eq_iff (by omega)).mpr ⟨by omega, k, ?_⟩
        have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
        have hg2 : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
        rw [hg1] at hk
        push_cast
        rw [hg2]
        linarith
      rw [hu2] at hc1_eq hc1_def ⊢
      have hdiv1 : (1 + 2 + (g - 2)) / g = 1 := by
        have h : 1 + 2 + (g - 2) = 1 + g * 1 := by omega
        rw [h, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      rw [hdiv1] at hc1_def
      exact ⟨by omega, by omega, hc1_eq, by omega, by omega⟩

/-- Subcases (v.d) and (v.e) for `δ_5 = 1`: `D(δ_0 - δ_4 + 1) = 0`, `δ_3 = 0`, and `3 ≤ δ_4 < g`.
-/
private lemma six_digit_one_case_v_de {g n d4 d2 d1 d0 : ℕ} (hg : 5 ≤ g)
    (hd4_ge3 : 3 ≤ d4) (hd4 : d4 < g) (hd2 : d2 < g) (hd1 : d1 < g) (hd0 : d0 < g)
    (hn_eq : n = g ^ 5 + d4 * g ^ 4 + d2 * g ^ 2 + d1 * g + d0)
    (h0 : modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1) = 0) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  have hd0_rel := d0_of_modDigit_eq_zero hg hd4 hd0 h0
  have hd0_eq : d0 + 1 = d4 := by
    rcases hd0_rel with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  obtain ⟨y, c1, hy_lo, hy_hi, hu_lo, hu_hi, hS1_eq, hc1_le1, hc1_u⟩ :=
    exists_y_case_vde hg hd1
  set u := modDigit g ((d1 : ℤ) - ((1 + y : ℕ) : ℤ))
  rcases eq_or_ne d4 3 with rfl | hd4_ne3
  · have hd0_2 : d0 = 2 := by omega
    set v := modDigit g ((d2 : ℤ) + (y : ℤ) + 2)
    have hv_lt : v < g := modDigit_lt (by omega) _
    obtain ⟨c2, hS2_eq, hc2_def⟩ :=
      exists_carry_of_emod_eq (S := (g - y - 1) + v + (g - 1)) (by omega) hd2 (by
        have hg_sub : ((g - y - 1 : ℕ) : ℤ) = (g : ℤ) - y - 1 := by omega
        have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
        rw [show (((g - y - 1) + v + (g - 1) : ℕ) : ℤ) =
              (((g - y - 1 : ℕ) : ℤ) + ((g - 1 : ℕ) : ℤ)) + (v : ℤ) by push_cast; ring,
          Int.add_emod, intCast_modDigit_emod (by omega), ← Int.add_emod, hg_sub, hg1]
        have h : (g : ℤ) - y - 1 + ((g : ℤ) - 1) + ((d2 : ℤ) + y + 2) =
            (d2 : ℤ) + 2 * (g : ℤ) := by ring
        rw [h, Int.add_mul_emod_self_right])
    have hc2_lo : 1 ≤ c2 := hc2_def ▸ Nat.div_pos (by omega) (by omega)
    have hc2_hi : c2 ≤ 2 := hc2_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    set a3 := g - y - 1 - c1
    set b2 := y + 1 + c1 - c2
    set w' := u + c2 - (1 + c1)
    refine sum3_of_eq
      (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 0) (c := a3)
        le_rfl (by omega) (by omega) (by omega))
      (isBaseGPalindrome_pal5 hg2 (a := 2) (b := b2) (c := v)
        (by decide) (by omega) (by omega) hv_lt)
      (isBaseGPalindrome_pal3 hg2 (a := g - 1) (b := w')
        (by omega) (by omega) (by omega)) ?_
    have hc1Z : (b2 : ℤ) + w' = d1 + (c1 : ℤ) * g - 1 := by
      have := congrArg (Nat.cast (R := ℤ)) hS1_eq
      change (((1 + y + u : ℕ) : ℤ)) = ((d1 + c1 * g : ℕ) : ℤ) at this
      have hsum : b2 + w' + 1 = 1 + y + u := by omega
      rw [← hsum] at this
      push_cast at this
      linarith
    have hc2Z : (a3 : ℤ) + v + ((g - 1 : ℕ) : ℤ) = d2 + (c2 : ℤ) * g - c1 := by
      have := congrArg (Nat.cast (R := ℤ)) hS2_eq
      have hsum : a3 + v + (g - 1) + c1 = (g - y - 1) + v + (g - 1) := by omega
      rw [← hsum] at this
      push_cast at this
      linarith
    have col3 : (a3 : ℤ) + b2 = g - c2 := by omega
    have col0 : (1 : ℤ) + 2 + ((g - 1 : ℕ) : ℤ) = d0 + g := by omega
    apply Nat.cast_inj (R := ℤ) |>.mp
    calc
      ((n : ℕ) : ℤ)
          = (g : ℤ) ^ 5 + 2 * g ^ 4 + (g - c2) * g ^ 3 +
              (d2 + (c2 : ℤ) * g - c1) * g ^ 2 + (d1 + (c1 : ℤ) * g - 1) * g + (d0 + g) := by
            rw [hn_eq]; push_cast; ring
      _ = (g : ℤ) ^ 5 + 2 * g ^ 4 + (a3 + b2) * g ^ 3 +
              (a3 + v + ((g - 1 : ℕ) : ℤ)) * g ^ 2 + (b2 + w') * g +
              (1 + 2 + ((g - 1 : ℕ) : ℤ)) := by
            rw [← col3, ← hc2Z, ← hc1Z, ← col0]
      _ = ((pal6 g 1 0 a3 + pal5 g 2 b2 v + pal3 g (g - 1) w' : ℕ) : ℤ) := by
            rw [pal6_def, pal5_def, pal3_def]; push_cast; ring
  · have hd4_ge4 : 4 ≤ d4 := by omega
    set v := modDigit g ((d2 : ℤ) + (y : ℤ) - 1)
    have hv_lt : v < g := modDigit_lt (by omega) _
    obtain ⟨c2, hS2_eq, hc2_def⟩ :=
      exists_carry_of_emod_eq (S := (g - y + 1) + v) (by omega) hd2 (by
        have hg_sub : ((g - y + 1 : ℕ) : ℤ) = (g : ℤ) - y + 1 := by omega
        rw [Nat.cast_add, Int.add_emod, intCast_modDigit_emod (by omega), ← Int.add_emod, hg_sub]
        have h : (g : ℤ) - y + 1 + ((d2 : ℤ) + y - 1) = (d2 : ℤ) + 1 * (g : ℤ) := by ring
        rw [h, Int.add_mul_emod_self_right])
    have hc2_le1 : c2 ≤ 1 := hc2_def ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    set a3 := g - y - c1
    set b1 := d4 - 3
    set b2 := y + c1 - c2
    set w' := u + c2 - (1 + c1)
    refine sum3_of_eq
      (isBaseGPalindrome_pal6 hg2 (a := 1) (b := 2) (c := a3)
        le_rfl (by omega) (by omega) (by omega))
      (isBaseGPalindrome_pal5 hg2 (a := b1) (b := b2) (c := v)
        (by omega) (by omega) (by omega) hv_lt)
      (isBaseGPalindrome_pal3 hg2 (a := 1) (b := w')
        le_rfl (by omega) (by omega)) ?_
    have hc1Z : (2 : ℤ) + b2 + w' = d1 + (c1 : ℤ) * g := by
      have := congrArg (Nat.cast (R := ℤ)) hS1_eq
      change (((1 + y + u : ℕ) : ℤ)) = ((d1 + c1 * g : ℕ) : ℤ) at this
      have hsum : 2 + b2 + w' = 1 + y + u := by omega
      rw [← hsum] at this
      push_cast at this
      linarith
    have hc2Z : (a3 : ℤ) + v + 1 = d2 + (c2 : ℤ) * g - c1 := by
      have := congrArg (Nat.cast (R := ℤ)) hS2_eq
      have hsum : a3 + v + 1 + c1 = (g - y + 1) + v := by omega
      rw [← hsum] at this
      push_cast at this
      linarith
    have col4 : (2 : ℤ) + b1 = d4 - 1 := by omega
    have col3 : (a3 : ℤ) + b2 = g - c2 := by omega
    have col0 : (1 : ℤ) + b1 + 1 = d0 := by omega
    apply Nat.cast_inj (R := ℤ) |>.mp
    calc
      ((n : ℕ) : ℤ)
          = (g : ℤ) ^ 5 + (d4 - 1) * g ^ 4 + (g - c2) * g ^ 3 +
              (d2 + (c2 : ℤ) * g - c1) * g ^ 2 + (d1 + (c1 : ℤ) * g) * g + d0 := by
            rw [hn_eq]; push_cast; ring
      _ = (g : ℤ) ^ 5 + (2 + b1) * g ^ 4 + (a3 + b2) * g ^ 3 +
              (a3 + v + 1) * g ^ 2 + (2 + b2 + w') * g + (1 + b1 + 1) := by
            rw [← col4, ← col3, ← hc2Z, ← hc1Z, ← col0]
      _ = ((pal6 g 1 2 a3 + pal5 g b1 b2 v + pal3 g 1 w' : ℕ) : ℤ) := by
            rw [pal6_def, pal5_def, pal3_def]; push_cast; ring

private lemma six_digit_leading_eq_one {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 6) (hd5 : digit g n 5 = 1) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  obtain ⟨_, hhi⟩ := (Nat.length_digits_eq_iff hg2 (by decide)).mp hlen
  have hn_dig := eq_digits_six hhi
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
  have hn_eq : n = g ^ 5 + d4 * g ^ 4 + d3 * g ^ 3 + d2 * g ^ 2 + d1 * g + d0 := by
    rw [hn_dig, hd5, one_mul]
  set r := modDigit g ((d0 : ℤ) - (d4 : ℤ) + 1)
  have hr_lt : r < g := modDigit_lt (by omega) _
  rcases eq_zero_or_pos r with hr0 | hr_pos
  · rcases eq_zero_or_pos d3 with hd3_0 | hd3_pos
    · have hn_d30 : n = g ^ 5 + d4 * g ^ 4 + d2 * g ^ 2 + d1 * g + d0 := by
        rw [hn_eq, hd3_0]
        ring
      rcases le_or_gt d4 2 with hd4_le2 | hd4_ge3
      · exact six_digit_one_case_v_abc hg hd4_le2 hd2_lt hd1_lt hd0_lt hn_d30 hr0
      · exact six_digit_one_case_v_de hg (by omega) hd4_lt hd2_lt hd1_lt hd0_lt hn_d30 hr0
    · exact six_digit_one_case_iv hg hd4_lt hd3_pos hd3_lt hd2_lt hd1_lt hd0_lt hn_eq hr0
  · rcases eq_or_ne r (g - 1) with hr_gm1 | hr_ne
    · rcases eq_zero_or_pos d2 with hd2_0 | hd2_pos
      · have hn_d20 : n = g ^ 5 + d4 * g ^ 4 + d3 * g ^ 3 + d1 * g + d0 := by
          rw [hn_eq, hd2_0]
          ring
        exact six_digit_one_case_iii hg hd4_lt hd3_lt hd1_lt hd0_lt hn_d20 hr_gm1
      · exact six_digit_one_cases_i_ii hg hd4_lt hd3_lt hd2_lt hd1_lt hd0_lt hn_eq
          hr_pos (by omega)
    · exact six_digit_one_cases_i_ii hg hd4_lt hd3_lt hd2_lt hd1_lt hd0_lt hn_eq
        hr_pos (by omega)

/-! ### Main Theorems: Six-Digit and Sub-Seven-Digit Integers -/

/-- Every six-digit integer in base `g ≥ 5` is a sum of three base-`g` palindromes. -/
theorem six_digit_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g)
    (hlen : (Nat.digits g n).length = 6) : IsSumOfThreePalindromes g n := by
  rcases eq_or_ne (digit g n 5) 1 with hd5_1 | hd5_ne1
  · exact six_digit_leading_eq_one hg hlen hd5_1
  · exact six_digit_leading_ne_one hg hlen hd5_ne1

/-- Every positive integer with fewer than seven base-`g` digits (`5 ≤ g`) is a sum of three
base-`g` palindromes. -/
theorem small_cases_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g) (hn : 0 < n)
    (hlen : (Nat.digits g n).length < 7) : IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  set l := (Nat.digits g n).length
  have hl_pos : 1 ≤ l :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  rcases eq_or_ne l 1 with hl1 | hl_ne1
  · obtain ⟨_, hlt⟩ := (Nat.length_digits_eq_iff hg2 le_rfl).mp hl1
    rw [pow_one] at hlt
    exact one_digit_isSumOfThreePalindromes hg2 hlt
  · rcases eq_or_ne l 2 with hl2 | hl_ne2
    · exact two_digit_isSumOfThreePalindromes hg hl2
    · rcases eq_or_ne l 3 with hl3 | hl_ne3
      · exact three_digit_isSumOfThreePalindromes hg hl3
      · rcases eq_or_ne l 4 with hl4 | hl_ne4
        · exact four_digit_isSumOfThreePalindromes hg hl4
        · rcases eq_or_ne l 5 with hl5 | hl_ne5
          · exact five_digit_isSumOfThreePalindromes hg hl5
          · have hl6 : l = 6 := by omega
            exact six_digit_isSumOfThreePalindromes hg hl6

/-- Every nonnegative integer `n < g ^ 6` (`5 ≤ g`) is a sum of three base-`g` palindromes. -/
theorem lt_pow_six_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g) (hn : n < g ^ 6) :
    IsSumOfThreePalindromes g n := by
  rcases eq_zero_or_pos n with rfl | hpos
  · exact (isBaseGPalindrome_zero (by omega)).isSumOfThreePalindromes
  · have hle : (Nat.digits g n).length ≤ 6 := (Nat.digits_length_le_iff (by omega) n).mpr hn
    exact small_cases_isSumOfThreePalindromes hg hpos (by omega)

end Papers.arxiv_1602_06208
