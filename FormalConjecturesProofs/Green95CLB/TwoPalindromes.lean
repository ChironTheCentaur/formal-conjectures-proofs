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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import FormalConjecturesProofs.Green95CLB.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Counting Positive Integers Representable as Sums of Two Base-`g` Palindromes

This module formalizes the lower and upper bounds on the counting function of positive integers up
to `x` representable as a sum of two base-`g` palindromes under standard Lean axioms.

For every radix `2 ≤ g`, we prove that there exists a constant `c₁ > 0` depending only on `g` such
that at least `x ^ (1 - c₁ / √(log x))` positive integers `n ≤ x` are sums of two positive base-`g`
palindromes (and hence sums of two base-`g` palindromes under Banks' convention) for all `x ≥ 2`.
The proof bounds the representation multiplicity of `P_l + P_{l - r}` by `2 ^ ⌊l / (2r)⌋ * g ^ r`
via block-slice carries and mirrored digit-slice reconstruction.

Conversely, for every radix `3 ≤ g`, we exhibit an infinite family of `l`-digit integers with base
`g` expansion `(g - 1)(g - 1) * ⋯ * 0(g - 1)` (`l ≥ 4`) that cannot be written as a sum of two
base-`g` palindromes (even allowing `0`), showing that the non-representable positive integers have
positive lower density and that `#{n ≤ x : IsSumOfTwoPalindromes g n} ≤ c * x` for an explicit
constant `0 < c < 1` and all sufficiently large `x`.

## Main declarations

* `Papers.arxiv_1602_06208.twoPalindromeSumsBelow`,
  `Papers.arxiv_1602_06208.posTwoPalindromeSumsBelow`: `Finset ℕ` of positive integers `1 ≤ n ≤ x`
  representable as sums of two base-`g` palindromes (allowing `0`, respectively requiring both
  summands to be positive).
* `Papers.arxiv_1602_06208.card_fiber_basePalindromesOfLength_add_le`,
  `Papers.arxiv_1602_06208.card_mul_card_le_card_image_add_mul`: fiber bound `≤ 2 ^ m * g ^ r`
  and sumset cardinality lower bound on `Nat.basePalindromesOfLength g l` plus
  `Nat.basePalindromesOfLength g (l - r)`.
* `Papers.arxiv_1602_06208.exists_pos_const_rpow_le_card_posTwoPalindromeSumsBelow`,
  `Papers.arxiv_1602_06208.exists_pos_const_rpow_le_card_twoPalindromeSumsBelow`: lower bound
  `x ^ (1 - c₁ / √(log x))` valid for all `x ≥ 2` and `g ≥ 2`.
* `Papers.arxiv_1602_06208.not_isSumOfTwoPalindromes_of_pattern`: non-representability of length
  `l ≥ 4` integers in base `g ≥ 3` matching the outer-digit pattern `(g - 1)(g - 1) * ⋯ * 0(g - 1)`.
* `Papers.arxiv_1602_06208.exists_pos_const_lt_one_card_twoPalindromeSumsBelow_le`,
  `Papers.arxiv_1602_06208.exists_const_lt_one_eventually_card_twoPalindromeSumsBelow_le`:
  eventual linear upper bound `≤ c * x` with `c < 1` for `g ≥ 3`.

## Source correspondence

* Section 1, Theorem 1.3 and Section 5.1: `twoPalindromeSumsBelow`, `posTwoPalindromeSumsBelow`,
  `card_fiber_basePalindromesOfLength_add_le`, `card_mul_card_le_card_image_add_mul`,
  `exists_pos_const_rpow_le_card_posTwoPalindromeSumsBelow`,
  `exists_pos_const_rpow_le_card_twoPalindromeSumsBelow`.
* Section 1, Theorem 1.4 and Section 5.2: `not_isSumOfTwoPalindromes_of_pattern`,
  `pow_sub_four_le_card_Icc_not_isSumOfTwoPalindromes`,
  `exists_pos_const_lt_one_card_twoPalindromeSumsBelow_le`,
  `exists_const_lt_one_eventually_card_twoPalindromeSumsBelow_le`.

## Formalization Notes

In Section 5.2, the paper leaves implicit the trivial zero-summand check `x = n, y = 0`,
which is ruled out immediately since digit `1` of `n` is `0` while digit `l - 2` of `n` is
`g - 1 ≠ 0`.
-/

public section

namespace Papers.arxiv_1602_06208

open Finset

/-! ### Counting Sets for Sums of Two Base-`g` Palindromes -/

/-- Computable decidability of `IsSumOfTwoPalindromes g n` via bounded search `p₁ ≤ n`. -/
instance instDecidableIsSumOfTwoPalindromes (g n : ℕ) : Decidable (IsSumOfTwoPalindromes g n) :=
  decidable_of_iff
    (∃ p₁ ∈ Finset.range (n + 1), IsBaseGPalindrome g p₁ ∧ IsBaseGPalindrome g (n - p₁)) <| by
    rw [isSumOfTwoPalindromes_iff]
    refine ⟨fun ⟨p₁, hp₁_mem, hp₁, hp₂⟩ ↦ ⟨p₁, n - p₁, hp₁, hp₂, ?_⟩,
      fun ⟨p₁, p₂, hp₁, hp₂, hsum⟩ ↦ ⟨p₁, Finset.mem_range.mpr (by omega), hp₁, ?_⟩⟩
    · have := Finset.mem_range.mp hp₁_mem
      omega
    · rwa [show n - p₁ = p₂ by omega]

/-- Finite set of positive integers `1 ≤ n ≤ ⌊x⌋₊` representable as a sum of two base-`g`
palindromes (including `0` under Banks' convention). -/
noncomputable def twoPalindromeSumsBelow (g : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (IsSumOfTwoPalindromes g)

/-- Definitional expansion of `twoPalindromeSumsBelow`. -/
theorem twoPalindromeSumsBelow_def (g : ℕ) (x : ℝ) :
    twoPalindromeSumsBelow g x = (Finset.Icc 1 ⌊x⌋₊).filter (IsSumOfTwoPalindromes g) := by
  rfl

/-- Membership characterization for `twoPalindromeSumsBelow`. -/
@[simp, grind =]
theorem mem_twoPalindromeSumsBelow {g : ℕ} {x : ℝ} {n : ℕ} :
    n ∈ twoPalindromeSumsBelow g x ↔ 1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ IsSumOfTwoPalindromes g n := by
  rw [twoPalindromeSumsBelow_def, mem_filter, mem_Icc, and_assoc]

/-- Finite set of positive integers `1 ≤ n ≤ ⌊x⌋₊` representable as a sum of two strictly positive
base-`g` palindromes (`Nat.IsBasePalindrome g`). -/
noncomputable def posTwoPalindromeSumsBelow (g : ℕ) (x : ℝ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun n ↦ ∃ p₁ p₂, Nat.IsBasePalindrome g p₁ ∧ Nat.IsBasePalindrome g p₂ ∧ n = p₁ + p₂)
    (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 ⌊x⌋₊)

/-- Definitional expansion of `posTwoPalindromeSumsBelow`. -/
theorem posTwoPalindromeSumsBelow_def (g : ℕ) (x : ℝ) :
    posTwoPalindromeSumsBelow g x =
      @Finset.filter ℕ
        (fun n ↦ ∃ p₁ p₂, Nat.IsBasePalindrome g p₁ ∧ Nat.IsBasePalindrome g p₂ ∧ n = p₁ + p₂)
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 ⌊x⌋₊) := by
  rfl

/-- Membership characterization for `posTwoPalindromeSumsBelow`. -/
@[simp, grind =]
theorem mem_posTwoPalindromeSumsBelow {g : ℕ} {x : ℝ} {n : ℕ} :
    n ∈ posTwoPalindromeSumsBelow g x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧
        ∃ p₁ p₂, Nat.IsBasePalindrome g p₁ ∧ Nat.IsBasePalindrome g p₂ ∧ n = p₁ + p₂ := by
  rw [posTwoPalindromeSumsBelow_def,
    @Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _), mem_Icc, and_assoc]

/-- Every sum of two positive base-`g` palindromes up to `x` belongs to `twoPalindromeSumsBelow`. -/
theorem posTwoPalindromeSumsBelow_subset_twoPalindromeSumsBelow (g : ℕ) (x : ℝ) :
    posTwoPalindromeSumsBelow g x ⊆ twoPalindromeSumsBelow g x := by
  intro n hn
  obtain ⟨h1, h2, p₁, p₂, hp₁, hp₂, rfl⟩ := mem_posTwoPalindromeSumsBelow.mp hn
  exact mem_twoPalindromeSumsBelow.mpr ⟨h1, h2, isSumOfTwoPalindromes_iff.mpr
    ⟨p₁, p₂, isBaseGPalindrome_of_isBasePalindrome hp₁,
      isBaseGPalindrome_of_isBasePalindrome hp₂, rfl⟩⟩

/-- Cardinality monotonicity between `posTwoPalindromeSumsBelow` and `twoPalindromeSumsBelow`. -/
theorem card_posTwoPalindromeSumsBelow_le_card_twoPalindromeSumsBelow (g : ℕ) (x : ℝ) :
    #(posTwoPalindromeSumsBelow g x) ≤ #(twoPalindromeSumsBelow g x) :=
  Finset.card_le_card (posTwoPalindromeSumsBelow_subset_twoPalindromeSumsBelow g x)

/-- Monotonicity of `twoPalindromeSumsBelow` in the cutoff `x`. -/
theorem twoPalindromeSumsBelow_mono (g : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    twoPalindromeSumsBelow g x ⊆ twoPalindromeSumsBelow g y := by
  intro n hn
  obtain ⟨h1, h2, hp⟩ := mem_twoPalindromeSumsBelow.mp hn
  exact mem_twoPalindromeSumsBelow.mpr ⟨h1, h2.trans (Nat.floor_mono hxy), hp⟩

/-- Monotonicity of `posTwoPalindromeSumsBelow` in the cutoff `x`. -/
theorem posTwoPalindromeSumsBelow_mono (g : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    posTwoPalindromeSumsBelow g x ⊆ posTwoPalindromeSumsBelow g y := by
  intro n hn
  obtain ⟨h1, h2, hp⟩ := mem_posTwoPalindromeSumsBelow.mp hn
  exact mem_posTwoPalindromeSumsBelow.mpr ⟨h1, h2.trans (Nat.floor_mono hxy), hp⟩

/-- For every radix `2 ≤ g` and every cutoff `2 ≤ x`, the integer `2 = 1 + 1` belongs to
`posTwoPalindromeSumsBelow g x`. -/
theorem two_mem_posTwoPalindromeSumsBelow {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 2 ≤ x) :
    2 ∈ posTwoPalindromeSumsBelow g x := by
  rw [mem_posTwoPalindromeSumsBelow]
  have hp1 : Nat.IsBasePalindrome g 1 := Nat.isBasePalindrome_of_lt hg zero_lt_one (by omega)
  have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num [hx])
  exact ⟨by omega, hfl, 1, 1, hp1, hp1, rfl⟩

/-- Nonemptiness bound `1 ≤ #(posTwoPalindromeSumsBelow g x)` for all `2 ≤ g` and `2 ≤ x`. -/
theorem one_le_card_posTwoPalindromeSumsBelow {g : ℕ} (hg : 2 ≤ g) {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ #(posTwoPalindromeSumsBelow g x) :=
  Finset.card_pos.mpr ⟨2, two_mem_posTwoPalindromeSumsBelow hg hx⟩

/-! ### Block-Slice Carry Calculus and Representation Fiber Bound -/

/-- Positional carry into digit offset `s` when adding `x` and `y` in base `g`. -/
private def carryAt (g x y s : ℕ) : ℕ :=
  (x % g ^ s + y % g ^ s) / g ^ s

@[simp]
private lemma carryAt_zero (g x y : ℕ) : carryAt g x y 0 = 0 := by
  simp [carryAt, Nat.mod_one]

private lemma carryAt_lt_two {g : ℕ} (hg : 0 < g) (x y s : ℕ) : carryAt g x y s < 2 := by
  have hP : 0 < g ^ s := pow_pos hg s
  have hx : x % g ^ s < g ^ s := Nat.mod_lt x hP
  have hy : y % g ^ s < g ^ s := Nat.mod_lt y hP
  rw [carryAt]
  exact Nat.div_lt_of_lt_mul (by omega)

private lemma carryAt_eq_div_of_lt {g x y s : ℕ} (hx : x < g ^ s) (hy : y < g ^ s) :
    carryAt g x y s = (x + y) / g ^ s := by
  rw [carryAt, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private lemma div_pow_add_eq {g : ℕ} (hg : 0 < g) (x y s : ℕ) :
    (x + y) / g ^ s = x / g ^ s + y / g ^ s + carryAt g x y s := by
  have hP : 0 < g ^ s := pow_pos hg s
  have hx := Nat.mod_add_div x (g ^ s)
  have hy := Nat.mod_add_div y (g ^ s)
  have hsum : x + y = (x % g ^ s + y % g ^ s) + g ^ s * (x / g ^ s + y / g ^ s) := by linarith
  rw [hsum, Nat.add_mul_div_left _ _ hP, carryAt]
  omega

private lemma mod_pow_add_eq_mod_add_digitSlice {g : ℕ} (hg : 0 < g) (s w x : ℕ) :
    x % g ^ (s + w) = x % g ^ s + Nat.digitSlice g s w x * g ^ s := by
  have hdecomp := Nat.eq_mod_add_digitSlice_mul_add_div_mul g s w x
  have hmod_lt : x % g ^ s < g ^ s := Nat.mod_lt x (pow_pos hg s)
  have hslice_lt : Nat.digitSlice g s w x + 1 ≤ g ^ w := Nat.digitSlice_lt hg s w x
  have hlt : x % g ^ s + Nat.digitSlice g s w x * g ^ s < g ^ (s + w) := by
    calc
      x % g ^ s + Nat.digitSlice g s w x * g ^ s
          < g ^ s + Nat.digitSlice g s w x * g ^ s := Nat.add_lt_add_right hmod_lt _
      _ = (Nat.digitSlice g s w x + 1) * g ^ s := by ring
      _ ≤ g ^ w * g ^ s := Nat.mul_le_mul_right _ hslice_lt
      _ = g ^ (s + w) := by rw [← pow_add, Nat.add_comm]
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Exact block-slice addition identity in radix `g > 0`: the sum of width-`w` slices of `x` and `y`
at offset `s` plus the incoming carry `carryAt g x y s` equals the width-`w` slice of `x + y` plus
`carryAt g x y (s + w) * g ^ w`. -/
private lemma digitSlice_add_carryAt_eq {g : ℕ} (hg : 0 < g) (s w x y : ℕ) :
    Nat.digitSlice g s w x + Nat.digitSlice g s w y + carryAt g x y s =
      Nat.digitSlice g s w (x + y) + carryAt g x y (s + w) * g ^ w := by
  set S := Nat.digitSlice g s w x + Nat.digitSlice g s w y + carryAt g x y s
  have hPs : 0 < g ^ s := pow_pos hg s
  have hmod : S % g ^ w = Nat.digitSlice g s w (x + y) := by
    rw [Nat.digitSlice_def, div_pow_add_eq hg x y s]
    dsimp only [S]
    conv_rhs =>
      rw [Nat.add_mod, Nat.add_mod (x / g ^ s), ← Nat.digitSlice_def, ← Nat.digitSlice_def,
        Nat.mod_add_mod, Nat.add_mod_mod]
  have hdiv : S / g ^ w = carryAt g x y (s + w) := by
    rw [carryAt, mod_pow_add_eq_mod_add_digitSlice hg s w x,
      mod_pow_add_eq_mod_add_digitSlice hg s w y]
    have hrw : (x % g ^ s + Nat.digitSlice g s w x * g ^ s) +
        (y % g ^ s + Nat.digitSlice g s w y * g ^ s) =
        (x % g ^ s + y % g ^ s) + (Nat.digitSlice g s w x + Nat.digitSlice g s w y) * g ^ s := by
      ring
    rw [hrw, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hPs]
    dsimp only [S, carryAt]
    congr 1
    ring
  have h := (Nat.mod_add_div S (g ^ w)).symm
  rw [hmod, hdiv, Nat.mul_comm] at h
  exact h

private lemma eq_and_eq_of_add_eq_add_mul {P A B Y₁ Y₂ c₁ c₂ : ℕ}
    (hY₁ : Y₁ < P) (hY₂ : Y₂ < P)
    (h1 : A + Y₁ = B + c₁ * P) (h2 : A + Y₂ = B + c₂ * P) :
    Y₁ = Y₂ ∧ c₁ = c₂ := by
  have hc_le : ∀ {u₁ u₂ d₁ d₂ : ℕ}, u₁ < P → u₂ < P →
      A + u₁ = B + d₁ * P → A + u₂ = B + d₂ * P → d₂ ≤ d₁ := by
    intro u₁ u₂ d₁ d₂ hu₁ hu₂ e1 e2
    by_contra hlt
    have hd : d₁ + 1 ≤ d₂ := Nat.gt_of_not_le hlt
    have hmul : d₁ * P + P ≤ d₂ * P := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right P hd
    omega
  have hc : c₁ = c₂ := le_antisymm (hc_le hY₂ hY₁ h2 h1) (hc_le hY₁ hY₂ h1 h2)
  subst hc
  exact ⟨by omega, rfl⟩

private lemma div_pow_mod_eq_of_mod_pow_eq {g r u Δ₁ Δ₂ : ℕ} (hu : u < r)
    (hmod : Δ₁ % g ^ r = Δ₂ % g ^ r) :
    Δ₁ / g ^ u % g = Δ₂ / g ^ u % g := by
  have hdvd : g ^ (u + 1) ∣ g ^ r := pow_dvd_pow g hu
  have h1 : ∀ Δ : ℕ, Δ / g ^ u % g = ((Δ % g ^ r) % g ^ (u + 1)) / g ^ u := by
    intro Δ
    rw [Nat.mod_mod_of_dvd Δ hdvd, pow_succ, Nat.mod_mul_right_div_self]
  rw [h1 Δ₁, h1 Δ₂, hmod]

private lemma middle_slice_digit_eq {g r t Δ₁ Δ₂ : ℕ} (hg : 0 < g) (ht : t < 2 * r)
    (hrev₁ : Δ₁ = Nat.digitRev g t Δ₁) (hrev₂ : Δ₂ = Nat.digitRev g t Δ₂)
    (hmod : Δ₁ % g ^ r = Δ₂ % g ^ r) {u : ℕ} (hu : u < t) :
    Δ₁ / g ^ u % g = Δ₂ / g ^ u % g := by
  rcases lt_or_ge u r with hur | hru
  · exact div_pow_mod_eq_of_mod_pow_eq hur hmod
  · have hur' : t - 1 - u < r := by omega
    have hsym₁ : Δ₁ / g ^ u % g = Δ₁ / g ^ (t - 1 - u) % g := by
      conv_lhs => rw [hrev₁]
      rw [Nat.div_pow_mod_digitRev hg, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hsym₂ : Δ₂ / g ^ u % g = Δ₂ / g ^ (t - 1 - u) % g := by
      conv_lhs => rw [hrev₂]
      rw [Nat.div_pow_mod_digitRev hg, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    rw [hsym₁, hsym₂]
    exact div_pow_mod_eq_of_mod_pow_eq hur' hmod

private lemma blocks_and_carry_eq_of_fiber {g l r n x₁ y₁ x₂ y₂ : ℕ}
    (hg : 2 ≤ g) (hr : 1 ≤ r) (hrl : r < l)
    (hx₁ : x₁ ∈ Nat.basePalindromesOfLength g l)
    (hy₁ : y₁ ∈ Nat.basePalindromesOfLength g (l - r))
    (hx₂ : x₂ ∈ Nat.basePalindromesOfLength g l)
    (hy₂ : y₂ ∈ Nat.basePalindromesOfLength g (l - r))
    (hn₁ : x₁ + y₁ = n) (hn₂ : x₂ + y₂ = n)
    (hcarry : ∀ k < l / (2 * r),
      carryAt g x₁ y₁ (l - (k + 1) * r) = carryAt g x₂ y₂ (l - (k + 1) * r)) :
    ∀ k ≤ l / (2 * r),
      (∀ j < k,
        Nat.digitSlice g (j * r) r x₁ = Nat.digitSlice g (j * r) r x₂ ∧
        Nat.digitSlice g (j * r) r y₁ = Nat.digitSlice g (j * r) r y₂) ∧
      carryAt g x₁ y₁ (k * r) = carryAt g x₂ y₂ (k * r) := by
  have hg0 : 0 < g := by omega
  have hl1 : 1 ≤ l := by omega
  have hlr1 : 1 ≤ l - r := by omega
  obtain ⟨_, hx₁_lt, _⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg hl1).mp hx₁
  obtain ⟨_, hy₁_lt, _⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg hlr1).mp hy₁
  obtain ⟨_, hx₂_lt, _⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg hl1).mp hx₂
  obtain ⟨_, hy₂_lt, _⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg hlr1).mp hy₂
  set m := l / (2 * r)
  have h2mr : 2 * (m * r) ≤ l := by
    calc
      2 * (m * r) = 2 * r * m := by ring
      _ ≤ l := Nat.mul_div_le l (2 * r)
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_⟩
    simp
  | succ k ih =>
    have hk_lt : k < m := hk
    obtain ⟨ih_slices, ih_c⟩ := ih (Nat.le_of_lt hk_lt)
    have hsucc_mul : (k + 1) * r = k * r + r := Nat.add_one_mul k r
    have hkr_le : (k + 1) * r ≤ m * r := Nat.mul_le_mul_right r hk
    have hy_top :
        Nat.digitSlice g (l - (k + 1) * r) r y₁ = Nat.digitSlice g (l - (k + 1) * r) r y₂ := by
      rcases eq_zero_or_pos k with rfl | hk_pos
      · simp only [Nat.zero_add, one_mul, Nat.digitSlice_def,
          Nat.div_eq_of_lt hy₁_lt, Nat.div_eq_of_lt hy₂_lt, Nat.zero_mod]
      · have hk1_lt : k - 1 < k := by omega
        have hy_prev := (ih_slices (k - 1) hk1_lt).2
        have hpred_mul : (k - 1) * r + r = k * r := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hk_pos]
        have hsw : (k - 1) * r + r ≤ l - r := by omega
        have hmir : l - r - (k - 1) * r - r = l - (k + 1) * r := by omega
        have hm1 := Nat.digitSlice_mirror_eq_digitRev hg hlr1 hy₁ hsw
        have hm2 := Nat.digitSlice_mirror_eq_digitRev hg hlr1 hy₂ hsw
        rw [hmir] at hm1 hm2
        rw [hm1, hm2, hy_prev]
    have hc_top :
        carryAt g x₁ y₁ (l - k * r) = carryAt g x₂ y₂ (l - k * r) := by
      rcases eq_zero_or_pos k with rfl | hk_pos
      · simp only [Nat.zero_mul, Nat.sub_zero]
        have hy₁_l : y₁ < g ^ l := hy₁_lt.trans_le (Nat.pow_le_pow_right hg0 (by omega))
        have hy₂_l : y₂ < g ^ l := hy₂_lt.trans_le (Nat.pow_le_pow_right hg0 (by omega))
        rw [carryAt_eq_div_of_lt hx₁_lt hy₁_l, carryAt_eq_div_of_lt hx₂_lt hy₂_l, hn₁, hn₂]
      · have hidx : l - k * r = l - ((k - 1) + 1) * r := by
          rw [Nat.sub_add_cancel hk_pos]
        rw [hidx]
        exact hcarry (k - 1) (by omega)
    have hx_top :
        Nat.digitSlice g (l - (k + 1) * r) r x₁ = Nat.digitSlice g (l - (k + 1) * r) r x₂ := by
      have hsr : l - (k + 1) * r + r = l - k * r := by omega
      have eq1 := digitSlice_add_carryAt_eq hg0 (l - (k + 1) * r) r x₁ y₁
      have eq2 := digitSlice_add_carryAt_eq hg0 (l - (k + 1) * r) r x₂ y₂
      rw [hsr, hn₁, hy_top, hcarry k hk_lt, hc_top] at eq1
      rw [hsr, hn₂] at eq2
      omega
    have hx_bot : Nat.digitSlice g (k * r) r x₁ = Nat.digitSlice g (k * r) r x₂ := by
      have hsw : l - (k + 1) * r + r ≤ l := by omega
      have hmir : l - (l - (k + 1) * r) - r = k * r := by omega
      have hm1 := Nat.digitSlice_mirror_eq_digitRev hg hl1 hx₁ hsw
      have hm2 := Nat.digitSlice_mirror_eq_digitRev hg hl1 hx₂ hsw
      rw [hmir] at hm1 hm2
      rw [hm1, hm2, hx_top]
    have hyc_bot :
        Nat.digitSlice g (k * r) r y₁ = Nat.digitSlice g (k * r) r y₂ ∧
        carryAt g x₁ y₁ ((k + 1) * r) = carryAt g x₂ y₂ ((k + 1) * r) := by
      have eq1 := digitSlice_add_carryAt_eq hg0 (k * r) r x₁ y₁
      have eq2 := digitSlice_add_carryAt_eq hg0 (k * r) r x₂ y₂
      rw [← hsucc_mul, hn₁] at eq1
      rw [← hsucc_mul, hn₂] at eq2
      have e1 : (Nat.digitSlice g (k * r) r x₁ + carryAt g x₁ y₁ (k * r)) +
          Nat.digitSlice g (k * r) r y₁ =
          Nat.digitSlice g (k * r) r n + carryAt g x₁ y₁ ((k + 1) * r) * g ^ r := by linarith
      have e2 : (Nat.digitSlice g (k * r) r x₁ + carryAt g x₁ y₁ (k * r)) +
          Nat.digitSlice g (k * r) r y₂ =
          Nat.digitSlice g (k * r) r n + carryAt g x₂ y₂ ((k + 1) * r) * g ^ r := by
        rw [hx_bot, ih_c]
        linarith
      exact eq_and_eq_of_add_eq_add_mul (Nat.digitSlice_lt hg0 _ _ _)
        (Nat.digitSlice_lt hg0 _ _ _) e1 e2
    refine ⟨fun j hj ↦ ?_, hyc_bot.2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih_slices j hlt
    · exact ⟨hx_bot, hyc_bot.1⟩

/-- Representation multiplicity bound for sums of fixed-length base-`g` palindromes: for `2 ≤ g`,
`1 ≤ r < l`, and any target integer `n`, at most `2 ^ (l / (2 * r)) * g ^ r` pairs `(x, y)` in
`Nat.basePalindromesOfLength g l ×ˢ Nat.basePalindromesOfLength g (l - r)` satisfy `x + y = n`. -/
theorem card_fiber_basePalindromesOfLength_add_le {g l r : ℕ} (hg : 2 ≤ g) (hr : 1 ≤ r)
    (hrl : r < l) (n : ℕ) :
    #((Nat.basePalindromesOfLength g l ×ˢ Nat.basePalindromesOfLength g (l - r)).filter
      (fun xy ↦ xy.1 + xy.2 = n)) ≤ 2 ^ (l / (2 * r)) * g ^ r := by
  have hg0 : 0 < g := by omega
  have hl1 : 1 ≤ l := by omega
  set m := l / (2 * r)
  set t := l % (2 * r)
  set F := (Nat.basePalindromesOfLength g l ×ˢ Nat.basePalindromesOfLength g (l - r)).filter
    (fun xy ↦ xy.1 + xy.2 = n)
  let Φ : {xy // xy ∈ F} → (Fin m → Fin 2) × Fin (g ^ r) := fun xy ↦
    (fun k ↦ ⟨carryAt g xy.1.1 xy.1.2 (l - (k.val + 1) * r), carryAt_lt_two hg0 _ _ _⟩,
     ⟨Nat.digitSlice g (m * r) t xy.1.1 % g ^ r, Nat.mod_lt _ (pow_pos hg0 r)⟩)
  have hΦ_inj : Function.Injective Φ := by
    intro xy₁ xy₂ hEq
    rcases xy₁ with ⟨⟨x₁, y₁⟩, hmem₁⟩
    rcases xy₂ with ⟨⟨x₂, y₂⟩, hmem₂⟩
    obtain ⟨hprod₁, hn₁⟩ := mem_filter.mp hmem₁
    obtain ⟨hx₁, hy₁⟩ := mem_product.mp hprod₁
    obtain ⟨hprod₂, hn₂⟩ := mem_filter.mp hmem₂
    obtain ⟨hx₂, hy₂⟩ := mem_product.mp hprod₂
    have hcarry : ∀ k < m,
        carryAt g x₁ y₁ (l - (k + 1) * r) = carryAt g x₂ y₂ (l - (k + 1) * r) := by
      intro k hk
      have hfun := congrArg Prod.fst hEq
      exact congrArg Fin.val (congrFun hfun ⟨k, hk⟩)
    have hmid : Nat.digitSlice g (m * r) t x₁ % g ^ r = Nat.digitSlice g (m * r) t x₂ % g ^ r :=
      congrArg Fin.val (congrArg Prod.snd hEq)
    have hblocks := (blocks_and_carry_eq_of_fiber hg hr hrl hx₁ hy₁ hx₂ hy₂ hn₁ hn₂ hcarry
      m le_rfl).1
    have hl_decomp : l = 2 * (m * r) + t := by
      have h := Nat.mod_add_div l (2 * r)
      dsimp only [m, t]
      linarith [show 2 * (m * r) = 2 * r * m by ring]
    have ht_lt : t < 2 * r := Nat.mod_lt l (by omega)
    obtain ⟨_, hx₁_lt, hx₁_sym⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg hl1).mp hx₁
    obtain ⟨_, hx₂_lt, hx₂_sym⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg hl1).mp hx₂
    have hlow_mid : ∀ i < m * r + t, digit g x₁ i = digit g x₂ i := by
      intro i hi
      rcases lt_or_ge i (m * r) with him | hmi
      · set j := i / r
        set q := i % r
        have hj_lt : j < m := Nat.div_lt_of_lt_mul (by linarith)
        have hq_lt : q < r := Nat.mod_lt i hr
        have hi_eq : i = j * r + q := by
          have := Nat.mod_add_div i r
          dsimp only [j, q]
          linarith
        have hslice := (hblocks j hj_lt).1
        have hd1 := Nat.div_pow_mod_digitSlice hg0 (j * r) r x₁ q
        have hd2 := Nat.div_pow_mod_digitSlice hg0 (j * r) r x₂ q
        simp only [hq_lt, ↓reduceIte, ← hi_eq] at hd1 hd2
        rw [digit_def, digit_def, ← hd1, ← hd2, hslice]
      · set u := i - m * r
        have hu_lt : u < t := by omega
        have hi_eq : i = m * r + u := by omega
        have hsw : m * r + t ≤ l := by omega
        have hmir : l - m * r - t = m * r := by omega
        have hrev₁ : Nat.digitSlice g (m * r) t x₁ =
            Nat.digitRev g t (Nat.digitSlice g (m * r) t x₁) := by
          simpa only [hmir] using Nat.digitSlice_mirror_eq_digitRev hg hl1 hx₁ hsw
        have hrev₂ : Nat.digitSlice g (m * r) t x₂ =
            Nat.digitRev g t (Nat.digitSlice g (m * r) t x₂) := by
          simpa only [hmir] using Nat.digitSlice_mirror_eq_digitRev hg hl1 hx₂ hsw
        have hdu := middle_slice_digit_eq hg0 ht_lt hrev₁ hrev₂ hmid hu_lt
        have hd1 := Nat.div_pow_mod_digitSlice hg0 (m * r) t x₁ u
        have hd2 := Nat.div_pow_mod_digitSlice hg0 (m * r) t x₂ u
        simp only [hu_lt, ↓reduceIte, ← hi_eq] at hd1 hd2
        rw [digit_def, digit_def, ← hd1, ← hd2, hdu]
    have hx_eq : x₁ = x₂ := by
      refine eq_of_forall_digit_eq hg fun i ↦ ?_
      rcases lt_or_ge i l with hil | hli
      · rcases lt_or_ge i (m * r + t) with him | hmi
        · exact hlow_mid i him
        · have hmir_lt : l - 1 - i < m * r + t := by omega
          rw [digit_def, digit_def, hx₁_sym i hil, hx₂_sym i hil, ← digit_def, ← digit_def]
          exact hlow_mid (l - 1 - i) hmir_lt
      · have h1 : x₁ < g ^ i := hx₁_lt.trans_le (Nat.pow_le_pow_right hg0 hli)
        have h2 : x₂ < g ^ i := hx₂_lt.trans_le (Nat.pow_le_pow_right hg0 hli)
        rw [digit_eq_zero_of_lt h1, digit_eq_zero_of_lt h2]
    subst hx_eq
    have hy_eq : y₁ = y₂ := by omega
    subst hy_eq
    rfl
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hcard

/-- Sumset cardinality lower bound for `Nat.basePalindromesOfLength g l` plus
`Nat.basePalindromesOfLength g (l - r)` when `2 ≤ g` and `1 ≤ r < l`. -/
theorem card_mul_card_le_card_image_add_mul {g l r : ℕ} (hg : 2 ≤ g) (hr : 1 ≤ r) (hrl : r < l) :
    #(Nat.basePalindromesOfLength g l) * #(Nat.basePalindromesOfLength g (l - r)) ≤
      #((Nat.basePalindromesOfLength g l ×ˢ Nat.basePalindromesOfLength g (l - r)).image
        (fun xy ↦ xy.1 + xy.2)) * (2 ^ (l / (2 * r)) * g ^ r) := by
  set P₁ := Nat.basePalindromesOfLength g l
  set P₂ := Nat.basePalindromesOfLength g (l - r)
  calc
    #P₁ * #P₂ = #(P₁ ×ˢ P₂) := (Finset.card_product P₁ P₂).symm
    _ = ∑ n ∈ (P₁ ×ˢ P₂).image (fun xy ↦ xy.1 + xy.2),
          #((P₁ ×ˢ P₂).filter fun xy ↦ xy.1 + xy.2 = n) :=
        Finset.card_eq_sum_card_image (fun xy : ℕ × ℕ ↦ xy.1 + xy.2) (P₁ ×ˢ P₂)
    _ ≤ ∑ _n ∈ (P₁ ×ˢ P₂).image (fun xy ↦ xy.1 + xy.2), (2 ^ (l / (2 * r)) * g ^ r) :=
        Finset.sum_le_sum fun n _ ↦ card_fiber_basePalindromesOfLength_add_le hg hr hrl n
    _ = #((P₁ ×ˢ P₂).image (fun xy ↦ xy.1 + xy.2)) * (2 ^ (l / (2 * r)) * g ^ r) := by
        simp

private lemma image_add_subset_posTwoPalindromeSumsBelow {g l r : ℕ} {x : ℝ}
    (hg : 2 ≤ g) (hrl : r < l) (hx : 2 * (g : ℝ) ^ l ≤ x) :
    (Nat.basePalindromesOfLength g l ×ˢ Nat.basePalindromesOfLength g (l - r)).image
      (fun xy ↦ xy.1 + xy.2) ⊆ posTwoPalindromeSumsBelow g x := by
  have hg0 : 0 < g := by omega
  have hl1 : 1 ≤ l := by omega
  have hlr1 : 1 ≤ l - r := by omega
  have hfl : 2 * g ^ l ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  intro n hn
  obtain ⟨⟨p₁, p₂⟩, hmem, rfl⟩ := mem_image.mp hn
  obtain ⟨hp₁_mem, hp₂_mem⟩ := mem_product.mp hmem
  obtain ⟨hp₁_pal, _⟩ := (Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg hl1).mp hp₁_mem
  obtain ⟨hp₂_pal, _⟩ := (Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg hlr1).mp hp₂_mem
  obtain ⟨_, hp₁_lt, _⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg hl1).mp hp₁_mem
  obtain ⟨_, hp₂_lt, _⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg hlr1).mp hp₂_mem
  have hp₂_lt' : p₂ < g ^ l := hp₂_lt.trans_le (Nat.pow_le_pow_right hg0 (by omega))
  have h1 : 1 ≤ p₁ + p₂ := by
    have := hp₁_pal.pos
    omega
  have h2 : p₁ + p₂ ≤ ⌊x⌋₊ := by omega
  exact mem_posTwoPalindromeSumsBelow.mpr ⟨h1, h2, p₁, p₂, hp₁_pal, hp₂_pal, rfl⟩

/-! ### Asymptotic Lower Bound for Sums of Two Base-`g` Palindromes -/

private lemma two_mul_pow_succ_le_card_posTwoPalindromeSumsBelow_mul {g l : ℕ} {x : ℝ}
    (hg : 2 ≤ g) (hl : 4 ≤ l) (hx : 2 * (g : ℝ) ^ l ≤ x) :
    2 * g ^ (l + 1) ≤ #(posTwoPalindromeSumsBelow g x) * g ^ (5 * Nat.sqrt l) := by
  have hg0 : 0 < g := by omega
  set r := Nat.sqrt l
  have hr2 : 2 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hr1 : 1 ≤ r := by omega
  have hrr : r * r ≤ l := Nat.sqrt_le l
  have hrl : r < l := by nlinarith
  set m := l / (2 * r)
  have hm_le_r : m ≤ r := by
    have hlt_sq : l < (r + 1) * (r + 1) := Nat.lt_succ_sqrt l
    have hlt_mul : l < (2 * r) * (r + 1) := by nlinarith
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt_mul)
  set K := #(posTwoPalindromeSumsBelow g x)
  have himg_le :
      #((Nat.basePalindromesOfLength g l ×ˢ Nat.basePalindromesOfLength g (l - r)).image
        (fun xy ↦ xy.1 + xy.2)) ≤ K :=
    Finset.card_le_card (image_add_subset_posTwoPalindromeSumsBelow hg hrl hx)
  have hsumset := (card_mul_card_le_card_image_add_mul hg hr1 hrl).trans
    (Nat.mul_le_mul_right _ himg_le)
  have hcard_l : g ^ ((l - 1) / 2) ≤ #(Nat.basePalindromesOfLength g l) := by
    rw [Nat.card_basePalindromesOfLength hg (by omega)]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hcard_lr : g ^ ((l - r - 1) / 2) ≤ #(Nat.basePalindromesOfLength g (l - r)) := by
    rw [Nat.card_basePalindromesOfLength hg (by omega)]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hexp_pal : l - r - 1 ≤ (l - 1) / 2 + (l - r - 1) / 2 := by omega
  have hpal_low : g ^ (l - r - 1) ≤
      #(Nat.basePalindromesOfLength g l) * #(Nat.basePalindromesOfLength g (l - r)) := by
    calc
      g ^ (l - r - 1) ≤ g ^ ((l - 1) / 2 + (l - r - 1) / 2) := Nat.pow_le_pow_right hg0 hexp_pal
      _ = g ^ ((l - 1) / 2) * g ^ ((l - r - 1) / 2) := pow_add _ _ _
      _ ≤ #(Nat.basePalindromesOfLength g l) * #(Nat.basePalindromesOfLength g (l - r)) :=
          Nat.mul_le_mul hcard_l hcard_lr
  have h2m_le : 2 ^ m * g ^ r ≤ g ^ (2 * r) := by
    have h1 : 2 ^ m ≤ g ^ m := Nat.pow_le_pow_left hg m
    have h2 : g ^ m ≤ g ^ r := Nat.pow_le_pow_right hg0 hm_le_r
    calc
      2 ^ m * g ^ r ≤ g ^ r * g ^ r := Nat.mul_le_mul_right _ (h1.trans h2)
      _ = g ^ (r + r) := (pow_add g r r).symm
      _ = g ^ (2 * r) := by rw [two_mul]
  have hbase : g ^ (l - r - 1) ≤ K * g ^ (2 * r) :=
    (hpal_low.trans hsumset).trans (Nat.mul_le_mul_left K h2m_le)
  have hexp_lhs : l - r - 1 + (r + 2) = l + 1 := by omega
  have hexp_rhs : 3 * r + 3 ≤ 5 * r := by omega
  calc
    2 * g ^ (l + 1) = 2 * (g ^ (l - r - 1) * g ^ (r + 2)) := by rw [← pow_add, hexp_lhs]
    _ ≤ 2 * (K * g ^ (2 * r) * g ^ (r + 2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hbase)
    _ = K * (2 * g ^ (3 * r + 2)) := by
        rw [Nat.mul_assoc K, ← pow_add, show 2 * r + (r + 2) = 3 * r + 2 by omega]
        ring
    _ ≤ K * (g * g ^ (3 * r + 2)) := Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ hg)
    _ = K * g ^ (3 * r + 3) := by rw [← pow_succ']
    _ ≤ K * g ^ (5 * r) := Nat.mul_le_mul_left K (Nat.pow_le_pow_right hg0 hexp_rhs)

/-- Positive-summand lower bound: for every radix `2 ≤ g`, there exists a constant `c₁ > 0`
depending only on `g` such that at least `x ^ (1 - c₁ / √(log x))` positive integers `n ≤ x` can
be written as sums of two strictly positive base-`g` palindromes for all `x ≥ 2`. -/
theorem exists_pos_const_rpow_le_card_posTwoPalindromeSumsBelow {g : ℕ} (hg : 2 ≤ g) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 2 ≤ x →
      x ^ ((1 : ℝ) - c₁ / Real.sqrt (Real.log x)) ≤ #(posTwoPalindromeSumsBelow g x) := by
  have hgR_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  have hgR_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos hgR_gt1
  have hsqrt_logg_pos : 0 < Real.sqrt (Real.log (g : ℝ)) := Real.sqrt_pos.mpr hlogg_pos
  set X₀ : ℝ := 2 * (g : ℝ) ^ 4
  set c₁ : ℝ := max (5 * Real.sqrt (Real.log (g : ℝ))) (Real.sqrt (Real.log X₀))
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₁, hc₁_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith : (1 : ℝ) < x)
  have hsqrtx_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlogx_pos
  rcases lt_or_ge x X₀ with hx_small | hx_large
  · have hlog_le : Real.log x ≤ Real.log X₀ := Real.log_le_log hx_pos hx_small.le
    have hsqrt_le : Real.sqrt (Real.log x) ≤ c₁ :=
      (Real.sqrt_le_sqrt hlog_le).trans (le_max_right _ _)
    have hexp_nonpos : (1 : ℝ) - c₁ / Real.sqrt (Real.log x) ≤ 0 := by
      have hdiv_ge : (1 : ℝ) ≤ c₁ / Real.sqrt (Real.log x) :=
        (one_le_div hsqrtx_pos).mpr hsqrt_le
      linarith
    have hrpow_le1 : x ^ ((1 : ℝ) - c₁ / Real.sqrt (Real.log x)) ≤ 1 := by
      calc
        x ^ ((1 : ℝ) - c₁ / Real.sqrt (Real.log x)) ≤ x ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp_nonpos
        _ = 1 := Real.rpow_zero x
    have hcard_ge1 : (1 : ℝ) ≤ (#(posTwoPalindromeSumsBelow g x) : ℝ) := by
      exact_mod_cast one_le_card_posTwoPalindromeSumsBelow hg hx
    exact hrpow_le1.trans hcard_ge1
  · have hfl_ge : 2 * g ^ 4 ≤ ⌊x⌋₊ :=
      Nat.le_floor (by dsimp only [X₀] at hx_large; exact_mod_cast hx_large)
    have hdiv_ge : g ^ 4 ≤ ⌊x⌋₊ / 2 := by omega
    set l := Nat.log g (⌊x⌋₊ / 2)
    have hl4 : 4 ≤ l := Nat.le_log_of_pow_le (by omega : 1 < g) hdiv_ge
    have hpow_le_div : g ^ l ≤ ⌊x⌋₊ / 2 :=
      Nat.pow_log_le_self g (by have : 0 < g ^ 4 := pow_pos (by omega) 4; omega)
    have h2gl_le_fl : 2 * g ^ l ≤ ⌊x⌋₊ := by omega
    have h2gl_le_x : 2 * (g : ℝ) ^ l ≤ x := by
      calc
        2 * (g : ℝ) ^ l = ((2 * g ^ l : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h2gl_le_fl
        _ ≤ x := Nat.floor_le hx_pos.le
    have hdiv_lt_succ : ⌊x⌋₊ / 2 < g ^ (l + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < g) (⌊x⌋₊ / 2)
    have hfl_succ_le : ⌊x⌋₊ + 1 ≤ 2 * g ^ (l + 1) := by omega
    have hx_lt_2gl1 : x ≤ 2 * (g : ℝ) ^ (l + 1) := by
      calc
        x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
        _ = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((2 * g ^ (l + 1) : ℕ) : ℝ) := by exact_mod_cast hfl_succ_le
        _ = 2 * (g : ℝ) ^ (l + 1) := by push_cast; rfl
    set r := Nat.sqrt l
    set K := #(posTwoPalindromeSumsBelow g x)
    have hnat_bound := two_mul_pow_succ_le_card_posTwoPalindromeSumsBelow_mul hg hl4 h2gl_le_x
    have hreal_bound : x ≤ (K : ℝ) * (g : ℝ) ^ (5 * r) := by
      refine hx_lt_2gl1.trans ?_
      have hcast : ((2 * g ^ (l + 1) : ℕ) : ℝ) ≤ ((K * g ^ (5 * r) : ℕ) : ℝ) := by
        exact_mod_cast hnat_bound
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hcast
    have hgl_le_x : (g : ℝ) ^ l ≤ x := by
      have : (0 : ℝ) ≤ (g : ℝ) ^ l := pow_nonneg hgR_pos.le l
      linarith
    have hl_logg_le : (l : ℝ) * Real.log (g : ℝ) ≤ Real.log x := by
      have hlog := Real.log_le_log (pow_pos hgR_pos l) hgl_le_x
      rwa [Real.log_pow] at hlog
    have hrr_le : (r : ℝ) * (r : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sqrt_le l
    have hc₁_ge : 5 * Real.sqrt (Real.log (g : ℝ)) ≤ c₁ := le_max_left _ _
    have h5r_le : 5 * (r : ℝ) * Real.log (g : ℝ) ≤ c₁ * Real.sqrt (Real.log x) := by
      set A := 5 * (r : ℝ) * Real.log (g : ℝ)
      set B := c₁ * Real.sqrt (Real.log x)
      have hA_nonneg : 0 ≤ A := by positivity
      have hB_nonneg : 0 ≤ B := by positivity
      have hA_sq : A * A ≤ 25 * Real.log x * Real.log (g : ℝ) := by
        have h1 : A * A = 25 * ((r : ℝ) * (r : ℝ)) * (Real.log (g : ℝ) * Real.log (g : ℝ)) := by
          ring
        have h2 : 0 ≤ Real.log (g : ℝ) * Real.log (g : ℝ) := by positivity
        have h3 : ((r : ℝ) * (r : ℝ)) * (Real.log (g : ℝ) * Real.log (g : ℝ)) ≤
            (l : ℝ) * (Real.log (g : ℝ) * Real.log (g : ℝ)) :=
          mul_le_mul_of_nonneg_right hrr_le h2
        have h4 : ((l : ℝ) * Real.log (g : ℝ)) * Real.log (g : ℝ) ≤
            Real.log x * Real.log (g : ℝ) :=
          mul_le_mul_of_nonneg_right hl_logg_le hlogg_pos.le
        nlinarith
      have hB_sq : 25 * Real.log x * Real.log (g : ℝ) ≤ B * B := by
        have hsq_g : Real.sqrt (Real.log (g : ℝ)) * Real.sqrt (Real.log (g : ℝ)) =
            Real.log (g : ℝ) := Real.mul_self_sqrt hlogg_pos.le
        have hsq_x : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
          Real.mul_self_sqrt hlogx_pos.le
        have hc_sq : 25 * Real.log (g : ℝ) ≤ c₁ * c₁ := by nlinarith
        have hmul : (25 * Real.log (g : ℝ)) * Real.log x ≤ (c₁ * c₁) * Real.log x :=
          mul_le_mul_of_nonneg_right hc_sq hlogx_pos.le
        have hBB : B * B = (c₁ * c₁) * (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) := by
          ring
        nlinarith
      nlinarith
    set e := (1 : ℝ) - c₁ / Real.sqrt (Real.log x)
    have hprod_le_x : x ^ e * (g : ℝ) ^ (5 * r) ≤ x := by
      have hg_pow_exp : (g : ℝ) ^ (5 * r) = Real.exp ((5 * (r : ℝ)) * Real.log (g : ℝ)) := by
        rw [show 5 * (r : ℝ) = ((5 * r : ℕ) : ℝ) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log hgR_pos]
      rw [Real.rpow_def_of_pos hx_pos e, hg_pow_exp, ← Real.exp_add]
      have hexp_le : Real.log x * e + 5 * (r : ℝ) * Real.log (g : ℝ) ≤ Real.log x := by
        have hsq_x : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
          Real.mul_self_sqrt hlogx_pos.le
        have hcancel : Real.log x * (c₁ / Real.sqrt (Real.log x)) =
            c₁ * Real.sqrt (Real.log x) := by
          calc
            Real.log x * (c₁ / Real.sqrt (Real.log x))
                = (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) *
                    (c₁ / Real.sqrt (Real.log x)) := by
                      conv_lhs => enter [1]; rw [← hsq_x]
            _ = c₁ * Real.sqrt (Real.log x) *
                  (Real.sqrt (Real.log x) / Real.sqrt (Real.log x)) := by ring
            _ = c₁ * Real.sqrt (Real.log x) := by rw [div_self hsqrtx_pos.ne', mul_one]
        have expand : Real.log x * e = Real.log x - c₁ * Real.sqrt (Real.log x) := by
          dsimp only [e]
          linarith
        linarith
      exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log hx_pos)
    exact le_of_mul_le_mul_right (hprod_le_x.trans hreal_bound) (pow_pos hgR_pos (5 * r))

/-- Lower bound for sums of two base-`g` palindromes: for every radix `2 ≤ g`, there exists a
positive constant `c₁` depending on `g` such that at least `x ^ (1 - c₁ / √(log x))` positive
integers `n ≤ x` are sums of two base-`g` palindromes for all `x ≥ 2`. -/
theorem exists_pos_const_rpow_le_card_twoPalindromeSumsBelow {g : ℕ} (hg : 2 ≤ g) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 2 ≤ x →
      x ^ ((1 : ℝ) - c₁ / Real.sqrt (Real.log x)) ≤ #(twoPalindromeSumsBelow g x) := by
  obtain ⟨c₁, hc₁, hbound⟩ := exists_pos_const_rpow_le_card_posTwoPalindromeSumsBelow hg
  refine ⟨c₁, hc₁, fun x hx ↦ (hbound x hx).trans ?_⟩
  exact_mod_cast card_posTwoPalindromeSumsBelow_le_card_twoPalindromeSumsBelow g x

/-! ### Obstruction Family and Upper Density Bound for Sums of Two Base-`g` Palindromes -/

private lemma lt_mod_add_one_mul_pow_of_mem_basePalindromesOfLength {g k p : ℕ}
    (hg : 2 ≤ g) (hk : 1 ≤ k) (hp : p ∈ Nat.basePalindromesOfLength g k) :
    p < (p % g + 1) * g ^ (k - 1) := by
  obtain ⟨_, hp_lt, hp_sym⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg hk).mp hp
  have hsym0 := hp_sym 0 (by omega)
  simp only [pow_zero, Nat.div_one, Nat.sub_zero] at hsym0
  have hdiv_lt : p / g ^ (k - 1) < g :=
    Nat.div_lt_of_lt_mul (by rwa [← pow_succ, Nat.sub_add_cancel hk])
  have hdiv_eq : p / g ^ (k - 1) = p % g := by
    rw [hsym0, Nat.mod_eq_of_lt hdiv_lt]
  have hmod_lt : p % g ^ (k - 1) < g ^ (k - 1) := Nat.mod_lt p (pow_pos (by omega) _)
  calc
    p = p % g ^ (k - 1) + g ^ (k - 1) * (p / g ^ (k - 1)) := (Nat.mod_add_div p (g ^ (k - 1))).symm
    _ = p % g ^ (k - 1) + (p % g) * g ^ (k - 1) := by rw [hdiv_eq, Nat.mul_comm]
    _ < g ^ (k - 1) + (p % g) * g ^ (k - 1) := Nat.add_lt_add_right hmod_lt _
    _ = (p % g + 1) * g ^ (k - 1) := by ring

private lemma pattern_lower_bound {g l n : ℕ} (hg : 3 ≤ g) (hl : 4 ≤ l)
    (hlen : (Nat.digits g n).length = l)
    (hd_top : digit g n (l - 1) = g - 1)
    (hd_sub : digit g n (l - 2) = g - 1)
    (hd_zero : digit g n 0 = g - 1) :
    (g - 1) * g ^ (l - 1) + (g - 1) * g ^ (l - 2) + (g - 1) ≤ n := by
  obtain ⟨_, hn_lt⟩ := (Nat.length_digits_eq_iff (by omega) (by omega)).mp hlen
  have hdiv_top_lt : n / g ^ (l - 1) < g :=
    Nat.div_lt_of_lt_mul (by rwa [← pow_succ, show l - 1 + 1 = l by omega])
  have hdiv_top : n / g ^ (l - 1) = g - 1 := by
    rw [← Nat.mod_eq_of_lt hdiv_top_lt, ← digit_def, hd_top]
  set r := n % g ^ (l - 1)
  have hn_split : n = (g - 1) * g ^ (l - 1) + r := by
    have h := (Nat.mod_add_div n (g ^ (l - 1))).symm
    rw [hdiv_top, Nat.mul_comm] at h
    dsimp only [r]
    linarith
  have hr_div : r / g ^ (l - 2) = g - 1 := by
    have hp : g ^ (l - 1) = g ^ (l - 2) * g := by
      rw [← pow_succ, show l - 2 + 1 = l - 1 by omega]
    rw [show r = n % (g ^ (l - 2) * g) by dsimp only [r]; rw [hp],
      Nat.mod_mul_right_div_self, ← digit_def, hd_sub]
  set s := r % g ^ (l - 2)
  have hr_split : r = (g - 1) * g ^ (l - 2) + s := by
    have h := (Nat.mod_add_div r (g ^ (l - 2))).symm
    rw [hr_div, Nat.mul_comm] at h
    dsimp only [s]
    linarith
  have hs_mod : s % g = g - 1 := by
    have hdvd1 : g ∣ g ^ (l - 2) := dvd_pow_self g (by omega)
    have hdvd2 : g ∣ g ^ (l - 1) := dvd_pow_self g (by omega)
    dsimp only [s, r]
    rw [Nat.mod_mod_of_dvd _ hdvd1, Nat.mod_mod_of_dvd _ hdvd2, ← digit_zero, hd_zero]
  have hs_ge : g - 1 ≤ s := by
    rw [← hs_mod]
    exact Nat.mod_le s g
  omega

/-- Every base-`g` integer (`3 ≤ g`) of digit length `l ≥ 4` matching the outer-digit pattern
`δ_{l - 1} = g - 1`, `δ_{l - 2} = g - 1`, `δ_1 = 0`, `δ_0 = g - 1` cannot be written as a sum of
two base-`g` palindromes (including `0`). -/
theorem not_isSumOfTwoPalindromes_of_pattern {g l n : ℕ} (hg : 3 ≤ g) (hl : 4 ≤ l)
    (hlen : (Nat.digits g n).length = l)
    (hd_top : digit g n (l - 1) = g - 1)
    (hd_sub : digit g n (l - 2) = g - 1)
    (hd_one : digit g n 1 = 0)
    (hd_zero : digit g n 0 = g - 1) :
    ¬ IsSumOfTwoPalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  have hg0 : 0 < g := by omega
  obtain ⟨_, hn_lt⟩ := (Nat.length_digits_eq_iff hg2 (by omega)).mp hlen
  have hn_low := pattern_lower_bound hg hl hlen hd_top hd_sub hd_zero
  suffices hord : ∀ p₁ p₂, p₂ ≤ p₁ → IsBaseGPalindrome g p₁ → IsBaseGPalindrome g p₂ →
      n = p₁ + p₂ → False by
    intro h
    obtain ⟨p₁, p₂, hp₁, hp₂, heq⟩ := isSumOfTwoPalindromes_iff.mp h
    rcases le_total p₂ p₁ with hle | hle
    · exact hord p₁ p₂ hle hp₁ hp₂ heq
    · exact hord p₂ p₁ hle hp₂ hp₁ (by omega)
  intro p₁ p₂ hp₂₁ hp₁ hp₂ hsum
  rcases eq_zero_or_pos p₂ with rfl | hp₂_pos
  · rw [Nat.add_zero] at hsum
    subst hsum
    have hsym := (isBaseGPalindrome_iff_digits_symm.mp hp₁).2 2 (by omega) (by omega)
    rw [hlen, ← digit_def, ← digit_def, show (2 : ℕ) - 1 = 1 by rfl, hd_sub, hd_one] at hsym
    omega
  · have hp₁_pos : 0 < p₁ := lt_of_lt_of_le hp₂_pos hp₂₁
    have hp₁_pal : Nat.IsBasePalindrome g p₁ :=
      (isBaseGPalindrome_iff_isBasePalindrome hp₁_pos).mp hp₁
    have hp₂_pal : Nat.IsBasePalindrome g p₂ :=
      (isBaseGPalindrome_iff_isBasePalindrome hp₂_pos).mp hp₂
    set a₀ := p₁ % g
    set b₀ := p₂ % g
    have ha₀_pos : 1 ≤ a₀ := Nat.pos_of_ne_zero hp₁_pal.mod_ne_zero
    have hb₀_pos : 1 ≤ b₀ := Nat.pos_of_ne_zero hp₂_pal.mod_ne_zero
    have ha₀_lt : a₀ < g := Nat.mod_lt p₁ hg0
    have hb₀_lt : b₀ < g := Nat.mod_lt p₂ hg0
    have hab₀_mod : (a₀ + b₀) % g = g - 1 := by
      have h := hd_zero
      rw [digit_zero, hsum, Nat.add_mod] at h
      exact h
    have hab₀_eq : a₀ + b₀ = g - 1 := by
      rcases lt_or_ge (a₀ + b₀) g with hlt | hge
      · rwa [Nat.mod_eq_of_lt hlt] at hab₀_mod
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hab₀_mod
        omega
    have hp₁_lt_gl : p₁ < g ^ l := by omega
    have hp₂_lt_gl : p₂ < g ^ l := by omega
    set l₁ := (Nat.digits g p₁).length
    set l₂ := (Nat.digits g p₂).length
    have hl₁_pos : 1 ≤ l₁ :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp₁_pos.ne')
    have hl₂_pos : 1 ≤ l₂ :=
      List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp₂_pos.ne')
    have hl₁_le : l₁ ≤ l := (Nat.digits_length_le_iff hg2 p₁).mpr hp₁_lt_gl
    have hl₂_le : l₂ ≤ l := (Nat.digits_length_le_iff hg2 p₂).mpr hp₂_lt_gl
    have hp₁_mem : p₁ ∈ Nat.basePalindromesOfLength g l₁ :=
      (Nat.mem_basePalindromesOfLength hg2 hl₁_pos).mpr ⟨rfl, hp₁.palindrome_digits⟩
    have hp₂_mem : p₂ ∈ Nat.basePalindromesOfLength g l₂ :=
      (Nat.mem_basePalindromesOfLength hg2 hl₂_pos).mpr ⟨rfl, hp₂.palindrome_digits⟩
    rcases lt_or_eq_of_le hl₁_le with hl₁_lt | hl₁_eq
    · have hp₁_lt' : p₁ < g ^ (l - 1) :=
        (Nat.digits_length_le_iff hg2 p₁).mp (by omega : l₁ ≤ l - 1)
      have hp₂_lt' : p₂ < g ^ (l - 1) := lt_of_le_of_lt hp₂₁ hp₁_lt'
      have hmul : 2 * g ^ (l - 1) ≤ (g - 1) * g ^ (l - 1) :=
        Nat.mul_le_mul_right _ (by omega : 2 ≤ g - 1)
      omega
    · have hp₁_lead : p₁ < (a₀ + 1) * g ^ (l - 1) := by
        simpa only [hl₁_eq] using
          lt_mod_add_one_mul_pow_of_mem_basePalindromesOfLength hg2 hl₁_pos hp₁_mem
      rcases lt_or_eq_of_le hl₂_le with hl₂_lt | hl₂_eq
      · have hp₂_lt_l1 : p₂ < g ^ (l - 1) :=
          (Nat.digits_length_le_iff hg2 p₂).mp (by omega : l₂ ≤ l - 1)
        rcases lt_or_eq_of_le (by omega : a₀ ≤ g - 2) with ha₀_lt2 | ha₀_eq2
        · have h1 : (a₀ + 1) * g ^ (l - 1) ≤ (g - 2) * g ^ (l - 1) :=
            Nat.mul_le_mul_right _ (by omega : a₀ + 1 ≤ g - 2)
          have h2 : (g - 2) * g ^ (l - 1) + g ^ (l - 1) = (g - 1) * g ^ (l - 1) := by
            rw [← Nat.add_one_mul, show g - 2 + 1 = g - 1 by omega]
          omega
        · have hb₀_eq1 : b₀ = 1 := by omega
          have hp₁_lt' : p₁ < (g - 1) * g ^ (l - 1) := by
            simpa only [show a₀ + 1 = g - 1 by omega] using hp₁_lead
          have hp₂_lt2 : p₂ < 2 * g ^ (l - 2) := by
            rcases lt_or_eq_of_le (by omega : l₂ ≤ l - 1) with hl₂_lt2 | hl₂_eq1
            · have hp₂_lt_l2 : p₂ < g ^ (l - 2) :=
                (Nat.digits_length_le_iff hg2 p₂).mp (by omega : l₂ ≤ l - 2)
              omega
            · have hlead2 :=
                lt_mod_add_one_mul_pow_of_mem_basePalindromesOfLength hg2 hl₂_pos hp₂_mem
              simpa only [hl₂_eq1, show l - 1 - 1 = l - 2 by omega,
                show p₂ % g + 1 = 2 by dsimp only [b₀] at hb₀_eq1; omega] using hlead2
          have h2_le_g1 : 2 * g ^ (l - 2) ≤ (g - 1) * g ^ (l - 2) :=
            Nat.mul_le_mul_right _ (by omega : 2 ≤ g - 1)
          omega
      · set a₁ := digit g p₁ 1
        set b₁ := digit g p₂ 1
        have ha₁_lt : a₁ < g := digit_lt hg0 p₁ 1
        have hb₁_lt : b₁ < g := digit_lt hg0 p₂ 1
        have hc1_zero : carryAt g p₁ p₂ 1 = 0 := by
          rw [carryAt, pow_one]
          exact Nat.div_eq_of_lt (by dsimp only [a₀, b₀] at hab₀_eq; omega)
        have hd1_sum : (a₁ + b₁) % g = 0 := by
          have h := hd_one
          rw [hsum, digit_def, div_pow_add_eq hg0 p₁ p₂ 1, hc1_zero, Nat.add_zero,
            pow_one, Nat.add_mod] at h
          simpa only [a₁, b₁, digit_def, pow_one] using h
        have hab₁_cases : a₁ + b₁ = 0 ∨ a₁ + b₁ = g := by
          rcases lt_or_ge (a₁ + b₁) g with hlt | hge
          · left; rwa [Nat.mod_eq_of_lt hlt] at hd1_sum
          · right
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hd1_sum
            omega
        obtain ⟨_, _, hp₁_sym⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg2
          (by omega)).mp (hl₁_eq ▸ hp₁_mem)
        obtain ⟨_, _, hp₂_sym⟩ := (Nat.mem_basePalindromesOfLength_iff_digits_symm hg2
          (by omega)).mp (hl₂_eq ▸ hp₂_mem)
        have ha_sub : digit g p₁ (l - 2) = a₁ := by
          dsimp only [a₁]
          rw [digit_def, digit_def, hp₁_sym 1 (by omega), show l - 1 - 1 = l - 2 by omega]
        have hb_sub : digit g p₂ (l - 2) = b₁ := by
          dsimp only [b₁]
          rw [digit_def, digit_def, hp₂_sym 1 (by omega), show l - 1 - 1 = l - 2 by omega]
        set c := carryAt g p₁ p₂ (l - 2)
        have hc_lt2 : c < 2 := carryAt_lt_two hg0 p₁ p₂ (l - 2)
        have hd_sub_sum : (a₁ + b₁ + c) % g = g - 1 := by
          have h := hd_sub
          rw [hsum, digit_def, div_pow_add_eq hg0 p₁ p₂ (l - 2)] at h
          have hmod : (p₁ / g ^ (l - 2) + p₂ / g ^ (l - 2) + c) % g =
              (digit g p₁ (l - 2) + digit g p₂ (l - 2) + c) % g := by
            rw [Nat.add_mod, Nat.add_mod (p₁ / _), ← digit_def, ← digit_def,
              Nat.mod_add_mod, Nat.add_mod_mod]
          rw [hmod, ha_sub, hb_sub] at h
          exact h
        rcases hab₁_cases with h0 | hg_eq
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : c < g)] at hd_sub_sum
          omega
        · rw [hg_eq, Nat.add_comm g c, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : c < g)] at hd_sub_sum
          omega

/-- Explicit `l`-digit obstruction integer `(g - 1) * g ^ (l - 1) + (g - 1) * g ^ (l - 2) +
m * g ^ 2 + (g - 1)` parameterized by the `l - 4` free middle digits `m < g ^ (l - 4)`. -/
private def obstructionVal (g l m : ℕ) : ℕ :=
  (g - 1) * g ^ (l - 1) + (g - 1) * g ^ (l - 2) + m * g ^ 2 + (g - 1)

private lemma obstructionVal_injective {g l : ℕ} (hg : 3 ≤ g) :
    Function.Injective (obstructionVal g l) := by
  intro m₁ m₂ h
  dsimp only [obstructionVal] at h
  have hmul : m₁ * g ^ 2 = m₂ * g ^ 2 := by omega
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) 2) hmul

private lemma obstructionVal_bounds_and_not_sum {g l m : ℕ} (hg : 3 ≤ g) (hl : 4 ≤ l)
    (hm : m < g ^ (l - 4)) :
    g ^ (l - 1) ≤ obstructionVal g l m ∧
      obstructionVal g l m < g ^ l ∧
      ¬ IsSumOfTwoPalindromes g (obstructionVal g l m) := by
  have hg0 : 0 < g := by omega
  have hg2 : 2 ≤ g := by omega
  have hlow_tail : m * g ^ 2 + (g - 1) < g ^ (l - 2) := by
    have hg_lt_g2 : g - 1 < g ^ 2 :=
      lt_of_lt_of_le (by omega : g - 1 < g) (by rw [sq]; exact Nat.le_mul_self g)
    have hm1 : m + 1 ≤ g ^ (l - 4) := hm
    calc
      m * g ^ 2 + (g - 1) < m * g ^ 2 + g ^ 2 := Nat.add_lt_add_left hg_lt_g2 _
      _ = (m + 1) * g ^ 2 := by ring
      _ ≤ g ^ (l - 4) * g ^ 2 := Nat.mul_le_mul_right _ hm1
      _ = g ^ (l - 2) := by rw [← pow_add, show l - 4 + 2 = l - 2 by omega]
  have hmid_tail : (g - 1) * g ^ (l - 2) + m * g ^ 2 + (g - 1) < g ^ (l - 1) := by
    calc
      (g - 1) * g ^ (l - 2) + m * g ^ 2 + (g - 1)
          = (g - 1) * g ^ (l - 2) + (m * g ^ 2 + (g - 1)) := by omega
      _ < (g - 1) * g ^ (l - 2) + g ^ (l - 2) := Nat.add_lt_add_left hlow_tail _
      _ = g * g ^ (l - 2) := by rw [← Nat.add_one_mul, show g - 1 + 1 = g by omega]
      _ = g ^ (l - 1) := by rw [← pow_succ', show l - 2 + 1 = l - 1 by omega]
  have hlo : g ^ (l - 1) ≤ obstructionVal g l m := by
    have h1 : 1 * g ^ (l - 1) ≤ (g - 1) * g ^ (l - 1) :=
      Nat.mul_le_mul_right _ (by omega : 1 ≤ g - 1)
    dsimp only [obstructionVal]
    omega
  have hhi : obstructionVal g l m < g ^ l := by
    calc
      obstructionVal g l m
          = (g - 1) * g ^ (l - 1) + ((g - 1) * g ^ (l - 2) + m * g ^ 2 + (g - 1)) := by
              dsimp only [obstructionVal]; omega
      _ < (g - 1) * g ^ (l - 1) + g ^ (l - 1) := Nat.add_lt_add_left hmid_tail _
      _ = g * g ^ (l - 1) := by rw [← Nat.add_one_mul, show g - 1 + 1 = g by omega]
      _ = g ^ l := by rw [← pow_succ', show l - 1 + 1 = l by omega]
  refine ⟨hlo, hhi, ?_⟩
  have hlen : (Nat.digits g (obstructionVal g l m)).length = l :=
    (Nat.length_digits_eq_iff hg2 (by omega)).mpr ⟨hlo, hhi⟩
  have hd_top : digit g (obstructionVal g l m) (l - 1) = g - 1 := by
    have heq : obstructionVal g l m =
        ((g - 1) * g ^ (l - 2) + m * g ^ 2 + (g - 1)) + (g - 1) * g ^ (l - 1) := by
      dsimp only [obstructionVal]; ring
    rw [digit_def, heq, Nat.add_mul_div_right _ _ (pow_pos hg0 _),
      Nat.div_eq_of_lt hmid_tail, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hd_sub : digit g (obstructionVal g l m) (l - 2) = g - 1 := by
    have hp : g ^ (l - 1) = g * g ^ (l - 2) := by
      rw [← pow_succ', show l - 2 + 1 = l - 1 by omega]
    have heq : obstructionVal g l m =
        (m * g ^ 2 + (g - 1)) + ((g - 1) * g + (g - 1)) * g ^ (l - 2) := by
      dsimp only [obstructionVal]
      rw [hp]
      ring
    rw [digit_def, heq, Nat.add_mul_div_right _ _ (pow_pos hg0 _),
      Nat.div_eq_of_lt hlow_tail, Nat.zero_add, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  have hg2_dvd_l1 : g ^ 2 ∣ g ^ (l - 1) := pow_dvd_pow g (by omega)
  have hg2_dvd_l2 : g ^ 2 ∣ g ^ (l - 2) := pow_dvd_pow g (by omega)
  obtain ⟨q₁, hq₁⟩ := hg2_dvd_l1
  obtain ⟨q₂, hq₂⟩ := hg2_dvd_l2
  have hmod_g2 : obstructionVal g l m =
      (g - 1) + g * (g * ((g - 1) * q₁ + (g - 1) * q₂ + m)) := by
    dsimp only [obstructionVal]
    rw [hq₁, hq₂]
    ring
  have hd_one : digit g (obstructionVal g l m) 1 = 0 := by
    rw [digit_def, pow_one, hmod_g2, Nat.add_mul_div_left _ _ hg0,
      Nat.div_eq_of_lt (by omega : g - 1 < g), Nat.zero_add, Nat.mul_mod_right]
  have hd_zero : digit g (obstructionVal g l m) 0 = g - 1 := by
    rw [digit_zero, hmod_g2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact not_isSumOfTwoPalindromes_of_pattern hg hl hlen hd_top hd_sub hd_one hd_zero

/-- For `3 ≤ g` and `4 ≤ l`, the interval `Finset.Icc 1 (g ^ l)` contains at least `g ^ (l - 4)`
positive integers that are not sums of two base-`g` palindromes. -/
theorem pow_sub_four_le_card_Icc_not_isSumOfTwoPalindromes {g l : ℕ} (hg : 3 ≤ g) (hl : 4 ≤ l) :
    g ^ (l - 4) ≤ #((Finset.Icc 1 (g ^ l)).filter (fun n ↦ ¬ IsSumOfTwoPalindromes g n)) := by
  have hsub : (Finset.range (g ^ (l - 4))).image (obstructionVal g l) ⊆
      (Finset.Icc 1 (g ^ l)).filter (fun n ↦ ¬ IsSumOfTwoPalindromes g n) := by
    intro n hn
    obtain ⟨m, hm_range, rfl⟩ := mem_image.mp hn
    obtain ⟨hlo, hhi, hnot⟩ :=
      obstructionVal_bounds_and_not_sum hg hl (mem_range.mp hm_range)
    have hpow_pos : 1 ≤ g ^ (l - 1) := Nat.one_le_pow _ g (by omega)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hhi.le⟩, hnot⟩
  have hcard : #((Finset.range (g ^ (l - 4))).image (obstructionVal g l)) = g ^ (l - 4) := by
    rw [Finset.card_image_of_injective _ (obstructionVal_injective hg), Finset.card_range]
  rw [← hcard]
  exact Finset.card_le_card hsub

private lemma card_twoPalindromeSumsBelow_add_pow_le_floor {g l : ℕ} {x : ℝ}
    (hg : 3 ≤ g) (hl : 4 ≤ l) (hgl : g ^ l ≤ ⌊x⌋₊) :
    #(twoPalindromeSumsBelow g x) + g ^ (l - 4) ≤ ⌊x⌋₊ := by
  set A := twoPalindromeSumsBelow g x
  set B := (Finset.Icc 1 (g ^ l)).filter (fun n ↦ ¬ IsSumOfTwoPalindromes g n)
  have hA_sub : A ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    dsimp only [A]
    rw [twoPalindromeSumsBelow_def]
    exact filter_subset _ _
  have hB_sub : B ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro n hn
    obtain ⟨hn_Icc, _⟩ := mem_filter.mp hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn_Icc
    exact mem_Icc.mpr ⟨h1, h2.trans hgl⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro n hnA hnB
    exact (mem_filter.mp hnB).2 (mem_twoPalindromeSumsBelow.mp hnA).2.2
  have hunion_sub : A ∪ B ⊆ Finset.Icc 1 ⌊x⌋₊ := union_subset hA_sub hB_sub
  have hcard_union : #A + #B ≤ ⌊x⌋₊ := by
    calc
      #A + #B = #(A ∪ B) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #(Finset.Icc 1 ⌊x⌋₊) := Finset.card_le_card hunion_sub
      _ = ⌊x⌋₊ := by simp
  have hB_ge : g ^ (l - 4) ≤ #B := pow_sub_four_le_card_Icc_not_isSumOfTwoPalindromes hg hl
  omega

/-- Explicit upper-density bound for sums of two base-`g` palindromes: for every radix `3 ≤ g`,
there exist constants `0 < c < 1` and `X₀` such that `#{n ≤ x : IsSumOfTwoPalindromes g n} ≤ c * x`
for all `x ≥ X₀`. -/
theorem exists_pos_const_lt_one_card_twoPalindromeSumsBelow_le {g : ℕ} (hg : 3 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (#(twoPalindromeSumsBelow g x) : ℝ) ≤ c * x := by
  have hgR_ge3 : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg5_gt1 : (1 : ℝ) < (g : ℝ) ^ 5 := by
    have : (3 : ℝ) ^ 5 ≤ (g : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hgR_ge3 5
    linarith
  have hg5_pos : (0 : ℝ) < (g : ℝ) ^ 5 := by linarith
  set c : ℝ := 1 - 1 / (g : ℝ) ^ 5
  have hc_pos : 0 < c := by
    have hdiv_lt1 : 1 / (g : ℝ) ^ 5 < 1 := (div_lt_one hg5_pos).mpr hg5_gt1
    linarith
  have hc_lt1 : c < 1 := by
    have hdiv_pos : 0 < 1 / (g : ℝ) ^ 5 := by positivity
    linarith
  refine ⟨c, hc_pos, hc_lt1, (g : ℝ) ^ 4, fun x hx ↦ ?_⟩
  have hx_nonneg : 0 ≤ x := le_trans (by positivity) hx
  have hg4_le_fl : g ^ 4 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  set l := Nat.log g ⌊x⌋₊
  have hl4 : 4 ≤ l := Nat.le_log_of_pow_le (by omega : 1 < g) hg4_le_fl
  have hgl_le_fl : g ^ l ≤ ⌊x⌋₊ :=
    Nat.pow_log_le_self g (by have : 0 < g ^ 4 := pow_pos (by omega) 4; omega)
  have hfl_lt_succ : ⌊x⌋₊ < g ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < g) ⌊x⌋₊
  have hfl_succ_le : ⌊x⌋₊ + 1 ≤ g ^ 5 * g ^ (l - 4) := by
    rw [← pow_add, show 5 + (l - 4) = l + 1 by omega]
    exact hfl_lt_succ
  have hx_le_mul : x ≤ (g : ℝ) ^ 5 * (g : ℝ) ^ (l - 4) := by
    calc
      x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
      _ = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((g ^ 5 * g ^ (l - 4) : ℕ) : ℝ) := by exact_mod_cast hfl_succ_le
      _ = (g : ℝ) ^ 5 * (g : ℝ) ^ (l - 4) := by push_cast; rfl
  have hdiv_le_pow : x / (g : ℝ) ^ 5 ≤ (g : ℝ) ^ (l - 4) :=
    (div_le_iff₀ hg5_pos).mpr (by linarith)
  have hnat_card := card_twoPalindromeSumsBelow_add_pow_le_floor hg hl4 hgl_le_fl
  have hreal_card : (#(twoPalindromeSumsBelow g x) : ℝ) + (g : ℝ) ^ (l - 4) ≤ x := by
    calc
      (#(twoPalindromeSumsBelow g x) : ℝ) + (g : ℝ) ^ (l - 4)
          = ((#(twoPalindromeSumsBelow g x) + g ^ (l - 4) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnat_card
      _ ≤ x := Nat.floor_le hx_nonneg
  have hcx : x - x / (g : ℝ) ^ 5 = c * x := by
    dsimp only [c]
    ring
  linarith

/-- For every radix `3 ≤ g`, there exists a constant `c < 1` such that eventually for large `x`,
at most `c * x` positive integers `n ≤ x` are sums of two base-`g` palindromes. -/
theorem exists_const_lt_one_eventually_card_twoPalindromeSumsBelow_le {g : ℕ} (hg : 3 ≤ g) :
    ∃ c : ℝ, c < 1 ∧ ∀ᶠ x : ℝ in Filter.atTop,
      (#(twoPalindromeSumsBelow g x) : ℝ) ≤ c * x := by
  obtain ⟨c, _, hc_lt1, X₀, hX₀⟩ := exists_pos_const_lt_one_card_twoPalindromeSumsBelow_le hg
  exact ⟨c, hc_lt1, Filter.eventually_atTop.mpr ⟨X₀, hX₀⟩⟩

/-- Positive-summand corollary: for every radix `3 ≤ g`, there exist constants `0 < c < 1` and
`X₀` such that `(#(posTwoPalindromeSumsBelow g x) : ℝ) ≤ c * x` for all `x ≥ X₀`. -/
theorem exists_pos_const_lt_one_card_posTwoPalindromeSumsBelow_le {g : ℕ} (hg : 3 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (#(posTwoPalindromeSumsBelow g x) : ℝ) ≤ c * x := by
  obtain ⟨c, hc_pos, hc_lt1, X₀, hX₀⟩ :=
    exists_pos_const_lt_one_card_twoPalindromeSumsBelow_le hg
  refine ⟨c, hc_pos, hc_lt1, X₀, fun x hx ↦ ?_⟩
  have hle : (#(posTwoPalindromeSumsBelow g x) : ℝ) ≤ (#(twoPalindromeSumsBelow g x) : ℝ) := by
    exact_mod_cast card_posTwoPalindromeSumsBelow_le_card_twoPalindromeSumsBelow g x
  exact hle.trans (hX₀ x hx)

/-- Positive-summand corollary: for every radix `3 ≤ g`, there exists `c < 1` such that eventually
`(#(posTwoPalindromeSumsBelow g x) : ℝ) ≤ c * x`. -/
theorem exists_const_lt_one_eventually_card_posTwoPalindromeSumsBelow_le {g : ℕ} (hg : 3 ≤ g) :
    ∃ c : ℝ, c < 1 ∧ ∀ᶠ x : ℝ in Filter.atTop,
      (#(posTwoPalindromeSumsBelow g x) : ℝ) ≤ c * x := by
  obtain ⟨c, _, hc_lt1, X₀, hX₀⟩ := exists_pos_const_lt_one_card_posTwoPalindromeSumsBelow_le hg
  exact ⟨c, hc_lt1, Filter.eventually_atTop.mpr ⟨X₀, hX₀⟩⟩

end Papers.arxiv_1602_06208
