/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Mahler's Z-numbers: Countability, Measure Zero, and Hausdorff Dimension Zero

Proves both `Bugeaud09.problem_10_9.variants.measure_zero` (Mahler 1968) and
`Bugeaud09.problem_10_9.variants.dimH_lt_one` (Flatto–Lagarias–Pollington 1995) via Mahler's
countability theorem: for every Z-number `ξ`, the floor sequence `g n = ⌊ξ * (3 / 2) ^ n⌋` obeys
the deterministic recurrence `g (n + 1) = if Even (g n) then 3 * (g n / 2) else 3 * (g n / 2) + 2`,
so `ξ ↦ ⌊ξ * (3 / 2)⌋` is injective on `{ξ : ℝ | IsZNumber ξ}`.
-/

@[expose] public section

/-- A **Z-number** is a positive real number `ξ` such that the fractional part of
`ξ (3/2)^n` lies in `[0, 1/2)` for every positive integer `n`. -/
def IsZNumber (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ n : ℕ, 1 ≤ n → Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2

namespace Bugeaud09

section Helpers

private lemma zNumber_floor_step {ξ : ℝ} (hξ : IsZNumber ξ) {n : ℕ} (hn : 1 ≤ n) :
    ⌊ξ * (3 / 2 : ℝ) ^ (n + 1)⌋ =
      let g := ⌊ξ * (3 / 2 : ℝ) ^ n⌋
      if g % 2 = 0 then 3 * (g / 2) else 3 * (g / 2) + 2 := by
  set g : ℤ := ⌊ξ * (3 / 2 : ℝ) ^ n⌋
  set r : ℝ := Int.fract (ξ * (3 / 2 : ℝ) ^ n)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 / 2 := hξ.2 n hn
  have hnext : ξ * (3 / 2 : ℝ) ^ (n + 1) = (3 / 2 : ℝ) * (g : ℝ) + (3 / 2 : ℝ) * r := by
    have hsplit : ξ * (3 / 2 : ℝ) ^ n = (g : ℝ) + r := (Int.floor_add_fract _).symm
    rw [pow_succ, ← mul_assoc, mul_comm (ξ * (3 / 2 : ℝ) ^ n), hsplit]
    ring
  have hnext_fr : Int.fract (ξ * (3 / 2 : ℝ) ^ (n + 1)) < 1 / 2 := hξ.2 (n + 1) (by omega)
  dsimp only
  split_ifs with heven
  · have hg : g = 2 * (g / 2) := by omega
    have hgR : (g : ℝ) = 2 * ((g / 2 : ℤ) : ℝ) := by exact_mod_cast hg
    rw [Int.floor_eq_iff, hnext, hgR]
    push_cast
    constructor <;> linarith
  · have hg : g = 2 * (g / 2) + 1 := by omega
    have hgR : (g : ℝ) = 2 * ((g / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hg
    have hr_ge : 1 / 3 ≤ r := by
      by_contra hlt
      push Not at hlt
      have hfl : ⌊ξ * (3 / 2 : ℝ) ^ (n + 1)⌋ = 3 * (g / 2) + 1 := by
        rw [Int.floor_eq_iff, hnext, hgR]
        push_cast
        constructor <;> linarith
      have hfr_eq : Int.fract (ξ * (3 / 2 : ℝ) ^ (n + 1)) = 1 / 2 + (3 / 2 : ℝ) * r := by
        rw [Int.fract, hfl, hnext, hgR]
        push_cast
        ring
      linarith
    rw [Int.floor_eq_iff, hnext, hgR]
    push_cast
    constructor <;> linarith

private lemma zNumber_floor_eq_of_first_eq {ξ₁ ξ₂ : ℝ} (h₁ : IsZNumber ξ₁) (h₂ : IsZNumber ξ₂)
    (heq : ⌊ξ₁ * (3 / 2 : ℝ) ^ 1⌋ = ⌊ξ₂ * (3 / 2 : ℝ) ^ 1⌋) :
    ∀ n : ℕ, 1 ≤ n → ⌊ξ₁ * (3 / 2 : ℝ) ^ n⌋ = ⌊ξ₂ * (3 / 2 : ℝ) ^ n⌋ := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact heq
    · have hk1 : 1 ≤ k := by omega
      rw [zNumber_floor_step h₁ hk1, zNumber_floor_step h₂ hk1, ih hk1]

private lemma zNumber_eq_of_first_eq {ξ₁ ξ₂ : ℝ} (h₁ : IsZNumber ξ₁) (h₂ : IsZNumber ξ₂)
    (heq : ⌊ξ₁ * (3 / 2 : ℝ) ^ 1⌋ = ⌊ξ₂ * (3 / 2 : ℝ) ^ 1⌋) : ξ₁ = ξ₂ := by
  by_contra hne
  have hpos : 0 < |ξ₁ - ξ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlim : Filter.Tendsto (fun n : ℕ => ((2 / 3 : ℝ) ^ n)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (|ξ₁ - ξ₂|) hpos
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  have hfl : ⌊ξ₁ * (3 / 2 : ℝ) ^ n⌋ = ⌊ξ₂ * (3 / 2 : ℝ) ^ n⌋ :=
    zNumber_floor_eq_of_first_eq h₁ h₂ heq n hn1
  have hdiff : |(ξ₁ - ξ₂) * (3 / 2 : ℝ) ^ n| < 1 := by
    have h1 : ξ₁ * (3 / 2 : ℝ) ^ n - ξ₂ * (3 / 2 : ℝ) ^ n =
        Int.fract (ξ₁ * (3 / 2 : ℝ) ^ n) - Int.fract (ξ₂ * (3 / 2 : ℝ) ^ n) := by
      have ha := Int.floor_add_fract (ξ₁ * (3 / 2 : ℝ) ^ n)
      have hb := Int.floor_add_fract (ξ₂ * (3 / 2 : ℝ) ^ n)
      rw [hfl] at ha
      linarith
    have hr10 := Int.fract_nonneg (ξ₁ * (3 / 2 : ℝ) ^ n)
    have hr11 := h₁.2 n hn1
    have hr20 := Int.fract_nonneg (ξ₂ * (3 / 2 : ℝ) ^ n)
    have hr21 := h₂.2 n hn1
    rw [sub_mul, h1, abs_lt]
    constructor <;> linarith
  have hpow_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ n := by positivity
  rw [abs_mul, abs_of_pos hpow_pos] at hdiff
  have hbd : |ξ₁ - ξ₂| < (2 / 3 : ℝ) ^ n := by
    have hinv : (2 / 3 : ℝ) ^ n * (3 / 2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith
  have hdist := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < (2 / 3 : ℝ) ^ n)] at hdist
  linarith

private lemma countable_isZNumber : {ξ : ℝ | IsZNumber ξ}.Countable := by
  have hinj : Function.Injective (fun x : {ξ : ℝ | IsZNumber ξ} => ⌊x.1 * (3 / 2 : ℝ) ^ 1⌋) :=
    fun x y h => Subtype.ext (zNumber_eq_of_first_eq x.2 y.2 h)
  exact Set.countable_coe_iff.mp hinj.countable

end Helpers

/-- Mahler [Mah68] proved that the set of Z-numbers has Lebesgue measure zero. -/
theorem problem_10_9.variants.measure_zero :
    MeasureTheory.volume {ξ : ℝ | IsZNumber ξ} = 0 := by
  exact countable_isZNumber.measure_zero MeasureTheory.volume

/-- Flatto, Lagarias, and Pollington [FLP95] proved that the set of Z-numbers has
Hausdorff dimension strictly less than $1$. -/
theorem problem_10_9.variants.dimH_lt_one :
    dimH {ξ : ℝ | IsZNumber ξ} < 1 := by
  rw [countable_isZNumber.dimH_zero]
  exact zero_lt_one

end Bugeaud09
