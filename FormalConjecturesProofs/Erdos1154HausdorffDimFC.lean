/-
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

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 1154: Additive Subgroups and CH Subfields of ℝ with Prescribed Hausdorff Dimension

We prove two theorems from Erdős Problem 1154:

1. `Erdos1154.erdos_1154.variants.group` (Erdős–Volkmann, 1966): for every `α ∈ [0, 1]`,
   there exists an additive subgroup `R ≤ ℝ` with `dimH (R : Set ℝ) = α`.
2. `Erdos1154.erdos_1154.variants.continuumHypothesis_field` (Mauldin, 2016): assuming the
   continuum hypothesis (`ℵ₁ = 𝔠`), for every `α ∈ [0, 1]`, there exists a subfield `R : Subfield ℝ`
   with `dimH (R : Set ℝ) = α`.

## Proof outlines

### Part I: Additive subgroups (`erdos_1154.variants.group`)
- Boundary cases `α = 0` and `α = 1` are witnessed by `⊥` and `⊤`.
- For `s ∈ (0, 1)`, define rapidly growing scales `b_0 = L`, `b_{k+1} = (L + k) * b_k`,
  `a_k = ⌊s * b_k⌋₊` (with `L` large enough that `a_k + 2 ≤ b_k < a_{k+1}` for all `k`).
- Define the additive subgroup
  `R = {x ∈ ℝ | ∃ C ≥ 0, ∀ k, ∃ z : ℤ, |2^{a_k} x - z| ≤ C * 2^{-(b_k - a_k)}}`.
- **Upper bound (`dimH R ≤ s`)**: decompose `R` into countably many bounded pieces
  `R_M ∩ [m, m+1]`. At scale `k`, each piece is covered by `2^{a_k} + 2M + 1` closed balls
  of radius `(M + 1) * 2^{-b_k}`. For any `t > s`, the `t`-th power diameter sum decays as
  `O(2^{(s - t) b_k}) → 0`, giving `μH[t] (R_M ∩ [m, m+1]) = 0`.
- **Lower bound (`dimH R ≥ s`)**: construct the compact binary Cantor set `K ⊆ R` consisting
  of numbers `∑_{n ≥ 0} ε_n 2^{-(n+1)}` whose binary digits vanish on every block
  `[a_k, b_k)`. Using compactness of `K` and elementary dyadic prefix counting on finite covers,
  `μH[t] K > 0` for every `0 < t < s`.

### Part II: Subfields under CH (`erdos_1154.variants.continuumHypothesis_field`)
- Boundary cases `α = 0` and `α = 1` are witnessed by `⊥` (`ℚ`) and `⊤` (`ℝ`).
- For `s ∈ (0, 1)`, construct a Falconer-style large-intersection `G_δ` hull
  `gDeltaHull s = ⋂ n, openNet s n` of Hausdorff dimension `≤ s`, where each `openNet s n`
  satisfies a quantitative dyadic net-density condition `HasNetDensity t c` for every `t < s`
  and every `c < 1`.
- Establish finite binary-tree min-cut / max-flow duality (`treeVal` and `treeFlow`), gap-filling
  self-improvement (`hasNetDensity_of_pos`), stability of `HasNetDensity` under pullbacks by
  non-constant real rational functions (`hasNetDensity_rat_preimage`), and a Cantor-tree
  intersection lower bound showing that any countable intersection of such open sets has
  Hausdorff dimension at least `s`.
- Enumerate all `G_δ` sets of dimension `< s` coded by rational ball covers in order type `ω₁`
  using `ℵ₁ = 𝔠`, and construct a strictly ascending chain of countable subfields `F_α ⊆ gDeltaHull s ∪ ℚ`
  by transfinite recursion, picking at stage `α` a transcendental `x_α ∉ G_α` whose non-constant
  `F_{<α}`-rational images all land in `gDeltaHull s`. The union `R = ⋃ α, F_α` is a subfield of
  `ℝ` contained in `gDeltaHull s ∪ ℚ` (so `dimH R ≤ s`) and not contained in any `G_δ` hull of
  dimension `< s` (so `dimH R ≥ s`).

*References:*
- [erdosproblems.com/1154](https://www.erdosproblems.com/1154)
- [ErVo66] Erdős, P. and Volkmann, B., *Additive Gruppen mit vorgegebener Hausdorffscher
  Dimension*. J. Reine Angew. Math. 221 (1966), 203–208.
- [Ma16b] Mauldin, R. D., *Subfields of ℝ with arbitrary Hausdorff dimension*. Math. Proc.
  Cambridge Philos. Soc. 160 (2016), 157–165.
-/

open scoped ENNReal NNReal Cardinal MeasureTheory
open Set MeasureTheory MeasureTheory.Measure Filter Topology

namespace Erdos1154

/-! ### Section 1: Super-exponential scale sequences -/

private noncomputable def scaleBase (s : ℝ) : ℕ :=
  ⌈2 / s⌉₊ + ⌈2 / (1 - s)⌉₊ + 2

private noncomputable def seqB (s : ℝ) : ℕ → ℕ
  | 0 => scaleBase s
  | k + 1 => (scaleBase s + k) * seqB s k

private noncomputable def seqA (s : ℝ) (k : ℕ) : ℕ :=
  ⌊s * (seqB s k : ℝ)⌋₊

private lemma scaleBase_ge_two (s : ℝ) : 2 ≤ scaleBase s := by
  unfold scaleBase; omega

private lemma s_mul_scaleBase_ge_two {s : ℝ} (hs0 : 0 < s) :
    2 ≤ s * (scaleBase s : ℝ) := by
  have h1 : 2 / s ≤ (⌈2 / s⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈2 / s⌉₊ : ℝ) ≤ (scaleBase s : ℝ) := by
    unfold scaleBase; exact_mod_cast Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)
  have h3 : 2 / s ≤ (scaleBase s : ℝ) := h1.trans h2
  have := (div_le_iff₀ hs0).mp h3
  linarith

private lemma one_sub_s_mul_scaleBase_ge_two {s : ℝ} (hs1 : s < 1) :
    2 ≤ (1 - s) * (scaleBase s : ℝ) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have h1 : 2 / (1 - s) ≤ (⌈2 / (1 - s)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈2 / (1 - s)⌉₊ : ℝ) ≤ (scaleBase s : ℝ) := by
    unfold scaleBase
    have : ⌈2 / (1 - s)⌉₊ ≤ ⌈2 / s⌉₊ + ⌈2 / (1 - s)⌉₊ + 2 := by omega
    exact_mod_cast this
  have h3 : 2 / (1 - s) ≤ (scaleBase s : ℝ) := h1.trans h2
  have := (div_le_iff₀ h1s).mp h3
  linarith

private lemma seqB_ge_base (s : ℝ) (k : ℕ) : scaleBase s ≤ seqB s k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [seqB]
    have hL : 2 ≤ scaleBase s := scaleBase_ge_two s
    have h1 : 1 ≤ scaleBase s + k := by omega
    calc scaleBase s ≤ seqB s k := ih
      _ = 1 * seqB s k := (one_mul _).symm
      _ ≤ (scaleBase s + k) * seqB s k := Nat.mul_le_mul_right _ h1

private lemma seqB_pos (s : ℝ) (k : ℕ) : 0 < seqB s k := by
  have := scaleBase_ge_two s
  have := seqB_ge_base s k
  omega

private lemma seqB_strictMono (s : ℝ) : StrictMono (seqB s) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [seqB]
  have hL : 2 ≤ scaleBase s := scaleBase_ge_two s
  have hpos : 0 < seqB s k := seqB_pos s k
  have h1 : 1 < scaleBase s + k := by omega
  calc seqB s k = 1 * seqB s k := (one_mul _).symm
    _ < (scaleBase s + k) * seqB s k := Nat.mul_lt_mul_of_pos_right h1 hpos

private lemma le_seqB (s : ℝ) (k : ℕ) : k + 2 ≤ seqB s k := by
  induction k with
  | zero => exact scaleBase_ge_two s
  | succ k ih =>
    have hlt : seqB s k < seqB s (k + 1) := seqB_strictMono s (Nat.lt_succ_self k)
    omega

private lemma seqA_le_mul {s : ℝ} (hs0 : 0 < s) (k : ℕ) :
    (seqA s k : ℝ) ≤ s * (seqB s k : ℝ) :=
  Nat.floor_le (by positivity)

private lemma mul_sub_one_lt_seqA (s : ℝ) (k : ℕ) :
    s * (seqB s k : ℝ) - 1 < (seqA s k : ℝ) := by
  have := Nat.lt_floor_add_one (s * (seqB s k : ℝ))
  unfold seqA
  linarith

private lemma seqA_add_two_le_seqB {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    seqA s k + 2 ≤ seqB s k := by
  have hbase : (scaleBase s : ℝ) ≤ (seqB s k : ℝ) := by exact_mod_cast seqB_ge_base s k
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hgap : 2 ≤ (1 - s) * (seqB s k : ℝ) := by
    calc (2 : ℝ) ≤ (1 - s) * (scaleBase s : ℝ) := one_sub_s_mul_scaleBase_ge_two hs1
      _ ≤ (1 - s) * (seqB s k : ℝ) := by nlinarith
  have hA : (seqA s k : ℝ) ≤ s * (seqB s k : ℝ) := seqA_le_mul hs0 k
  have hle : ((seqA s k + 2 : ℕ) : ℝ) ≤ (seqB s k : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hle

private lemma seqA_lt_seqB {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    seqA s k < seqB s k := by
  have := seqA_add_two_le_seqB hs0 hs1 k; omega

private lemma seqB_lt_seqA_succ {s : ℝ} (hs0 : 0 < s) (k : ℕ) :
    seqB s k < seqA s (k + 1) := by
  have hL : 2 ≤ s * (scaleBase s : ℝ) := s_mul_scaleBase_ge_two hs0
  have hBge : (2 : ℝ) ≤ (seqB s k : ℝ) := by
    have := seqB_ge_base s k
    have := scaleBase_ge_two s
    exact_mod_cast (by omega : 2 ≤ seqB s k)
  have hmul : 2 * (seqB s k : ℝ) ≤ s * (seqB s (k + 1) : ℝ) := by
    have hdef : (seqB s (k + 1) : ℝ) = ((scaleBase s : ℝ) + (k : ℝ)) * (seqB s k : ℝ) := by
      simp only [seqB]; push_cast; ring
    rw [hdef]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hB0 : (0 : ℝ) ≤ (seqB s k : ℝ) := Nat.cast_nonneg _
    have hsLk : 2 ≤ s * ((scaleBase s : ℝ) + (k : ℝ)) := by nlinarith
    have : 2 * (seqB s k : ℝ) ≤ (s * ((scaleBase s : ℝ) + (k : ℝ))) * (seqB s k : ℝ) :=
      mul_le_mul_of_nonneg_right hsLk hB0
    linarith
  have hlt := mul_sub_one_lt_seqA s (k + 1)
  have hreal : (seqB s k : ℝ) < (seqA s (k + 1) : ℝ) := by linarith
  exact_mod_cast hreal

private lemma seqA_strictMono {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : StrictMono (seqA s) :=
  strictMono_nat_of_lt_succ fun k => (seqA_lt_seqB hs0 hs1 k).trans (seqB_lt_seqA_succ hs0 k)

private lemma le_seqA {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) : k ≤ seqA s k :=
  (seqA_strictMono hs0 hs1).id_le k

private lemma seqA_sub_seqB_ge {s t : ℝ} (hts : t < s) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k, k₀ ≤ k →
      t * (seqB s k : ℝ) ≤ (seqA s k : ℝ) - (seqB s (k - 1) : ℝ) := by
  have hst : 0 < s - t := sub_pos.mpr hts
  refine ⟨⌈2 / (s - t)⌉₊ + 1, by omega, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hBpos : (0 : ℝ) < (seqB s j : ℝ) := by exact_mod_cast seqB_pos s j
  have hB1 : (1 : ℝ) ≤ (seqB s j : ℝ) := by exact_mod_cast seqB_pos s j
  have hdef : (seqB s (j + 1) : ℝ) = ((scaleBase s : ℝ) + (j : ℝ)) * (seqB s j : ℝ) := by
    simp only [seqB]; push_cast; ring
  have hj : 2 / (s - t) ≤ (j : ℝ) := by
    have hceil : 2 / (s - t) ≤ (⌈2 / (s - t)⌉₊ : ℝ) := Nat.le_ceil _
    have hj' : (⌈2 / (s - t)⌉₊ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : ⌈2 / (s - t)⌉₊ ≤ j)
    exact hceil.trans hj'
  have hLj : 2 / (s - t) ≤ (scaleBase s : ℝ) + (j : ℝ) := by
    have : (0 : ℝ) ≤ (scaleBase s : ℝ) := Nat.cast_nonneg _
    linarith
  have hstLj : 2 ≤ (s - t) * ((scaleBase s : ℝ) + (j : ℝ)) := by
    have := (div_le_iff₀ hst).mp hLj
    linarith
  have hlt := mul_sub_one_lt_seqA s (j + 1)
  have h2 : 1 + (seqB s j : ℝ) ≤ 2 * (seqB s j : ℝ) := by linarith
  have h3 : 2 * (seqB s j : ℝ) ≤ (s - t) * (seqB s (j + 1) : ℝ) := by
    rw [hdef]; nlinarith
  linarith

/-! ### Section 2: The Erdős–Volkmann additive subgroup -/

private def evGroup (s : ℝ) : AddSubgroup ℝ where
  carrier := {x : ℝ | ∃ C : ℝ, 0 ≤ C ∧
    ∀ k : ℕ, ∃ z : ℤ, |(2 : ℝ) ^ seqA s k * x - z| ≤ C * (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k)}
  zero_mem' := by
    refine ⟨0, le_rfl, fun k => ⟨0, ?_⟩⟩
    simp
  add_mem' := by
    rintro x y ⟨C₁, hC₁, hx⟩ ⟨C₂, hC₂, hy⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun k => ?_⟩
    obtain ⟨z₁, hz₁⟩ := hx k
    obtain ⟨z₂, hz₂⟩ := hy k
    refine ⟨z₁ + z₂, ?_⟩
    have heq : (2 : ℝ) ^ seqA s k * (x + y) - ((z₁ + z₂ : ℤ) : ℝ) =
        ((2 : ℝ) ^ seqA s k * x - (z₁ : ℝ)) + ((2 : ℝ) ^ seqA s k * y - (z₂ : ℝ)) := by
      push_cast; ring
    rw [heq]
    calc |((2 : ℝ) ^ seqA s k * x - (z₁ : ℝ)) + ((2 : ℝ) ^ seqA s k * y - (z₂ : ℝ))|
        ≤ |(2 : ℝ) ^ seqA s k * x - (z₁ : ℝ)| + |(2 : ℝ) ^ seqA s k * y - (z₂ : ℝ)| :=
          abs_add_le _ _
      _ ≤ C₁ * (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) + C₂ * (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) :=
          add_le_add hz₁ hz₂
      _ = (C₁ + C₂) * (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) := by ring
  neg_mem' := by
    rintro x ⟨C, hC, hx⟩
    refine ⟨C, hC, fun k => ?_⟩
    obtain ⟨z, hz⟩ := hx k
    refine ⟨-z, ?_⟩
    have heq : (2 : ℝ) ^ seqA s k * (-x) - ((-z : ℤ) : ℝ) =
        -((2 : ℝ) ^ seqA s k * x - (z : ℝ)) := by
      push_cast; ring
    rw [heq, abs_neg]
    exact hz

private def evPiece (s : ℝ) (M : ℕ) (m : ℤ) : Set ℝ :=
  {x : ℝ | x ∈ Icc (m : ℝ) ((m : ℝ) + 1) ∧
    ∀ k : ℕ, ∃ z : ℤ,
      |(2 : ℝ) ^ seqA s k * x - z| ≤ (M : ℝ) * (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k)}

private lemma evGroup_subset_iUnion_piece (s : ℝ) :
    (evGroup s : Set ℝ) ⊆ ⋃ p : ℕ × ℤ, evPiece s p.1 p.2 := by
  rintro x ⟨C, hC, hx⟩
  refine mem_iUnion.mpr ⟨(⌈C⌉₊, ⌊x⌋), ?_, ?_⟩
  · exact ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  · intro k
    obtain ⟨z, hz⟩ := hx k
    refine ⟨z, hz.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)

/-! ### Section 3: Upper bound `dimH (evGroup s) ≤ s` -/

private lemma ediam_closedBall_le_ofReal (c : ℝ) (r : ℝ) :
    Metric.ediam (Metric.closedBall c r) ≤ ENNReal.ofReal (2 * r) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
  have hx' : dist x c ≤ r := Metric.mem_closedBall.mp hx
  have hy' : dist y c ≤ r := Metric.mem_closedBall.mp hy
  calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
    _ = dist x c + dist y c := by rw [dist_comm c y]
    _ ≤ r + r := add_le_add hx' hy'
    _ = 2 * r := by ring

private lemma hausdorffMeasure_evPiece_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (M : ℕ) (m : ℤ) {t : ℝ≥0} (hst : s < (t : ℝ)) :
    μH[(t : ℝ)] (evPiece s M m) = 0 := by
  have ht0 : 0 < (t : ℝ) := hs0.trans hst
  let J : ℕ → Finset ℤ := fun k =>
    Finset.Icc (m * (2 : ℤ) ^ seqA s k - (M : ℤ)) ((m + 1) * (2 : ℤ) ^ seqA s k + (M : ℤ))
  let rad : ℕ → ℝ := fun k => ((M + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ seqB s k
  let cov : ∀ k : ℕ, J k → Set ℝ := fun k z =>
    Metric.closedBall ((z.1 : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k) (rad k)
  let r : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (2 * rad k)
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => (2 : ℝ)⁻¹ ^ seqB s k) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (seqB_strictMono s).tendsto_atTop
    have hreal : Tendsto (fun k => 2 * rad k) atTop (𝓝 0) := by
      have := h2.const_mul (2 * ((M + 1 : ℕ) : ℝ))
      simpa [rad, mul_assoc] using this
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hdiam : ∀ k, ∀ z : J k, Metric.ediam (cov k z) ≤ r k := fun k z =>
    ediam_closedBall_le_ofReal _ (rad k)
  have hcov : ∀ k, evPiece s M m ⊆ ⋃ z : J k, cov k z := by
    intro k x ⟨⟨hxm, hxm1⟩, hx⟩
    obtain ⟨z, hz⟩ := hx k
    have hpow_le : (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    have hzM : |(2 : ℝ) ^ seqA s k * x - (z : ℝ)| ≤ (M : ℝ) := by
      calc |(2 : ℝ) ^ seqA s k * x - (z : ℝ)|
          ≤ (M : ℝ) * (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) := hz
        _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg M)
        _ = (M : ℝ) := mul_one _
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ seqA s k := by positivity
    have hz_lo : ((m * (2 : ℤ) ^ seqA s k - (M : ℤ) : ℤ) : ℝ) ≤ (z : ℝ) := by
      have h1 := (abs_le.mp hzM).2
      push_cast
      nlinarith
    have hz_hi : (z : ℝ) ≤ (((m + 1) * (2 : ℤ) ^ seqA s k + (M : ℤ) : ℤ) : ℝ) := by
      have h1 := (abs_le.mp hzM).1
      push_cast
      nlinarith
    have hzJ : z ∈ J k := Finset.mem_Icc.mpr ⟨by exact_mod_cast hz_lo, by exact_mod_cast hz_hi⟩
    refine mem_iUnion.mpr ⟨⟨z, hzJ⟩, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hba : seqA s k ≤ seqB s k := (seqA_lt_seqB hs0 hs1 k).le
    have hscale : |(2 : ℝ) ^ seqA s k * x - (z : ℝ)| * (2 : ℝ)⁻¹ ^ seqA s k =
        |x - (z : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k| := by
      have hinv_pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ seqA s k := by positivity
      have hmul : (2 : ℝ) ^ seqA s k * (2 : ℝ)⁻¹ ^ seqA s k = 1 := by
        rw [← mul_pow]; norm_num
      calc |(2 : ℝ) ^ seqA s k * x - (z : ℝ)| * (2 : ℝ)⁻¹ ^ seqA s k
          = |(2 : ℝ) ^ seqA s k * x - (z : ℝ)| * |(2 : ℝ)⁻¹ ^ seqA s k| := by
              rw [abs_of_nonneg hinv_pos]
        _ = |((2 : ℝ) ^ seqA s k * x - (z : ℝ)) * (2 : ℝ)⁻¹ ^ seqA s k| := (abs_mul _ _).symm
        _ = |x - (z : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k| := by
              congr 1
              calc ((2 : ℝ) ^ seqA s k * x - (z : ℝ)) * (2 : ℝ)⁻¹ ^ seqA s k
                  = ((2 : ℝ) ^ seqA s k * (2 : ℝ)⁻¹ ^ seqA s k) * x -
                      (z : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k := by ring
                _ = x - (z : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k := by rw [hmul, one_mul]
    rw [← hscale]
    calc |(2 : ℝ) ^ seqA s k * x - (z : ℝ)| * (2 : ℝ)⁻¹ ^ seqA s k
        ≤ ((M : ℝ) * (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k)) * (2 : ℝ)⁻¹ ^ seqA s k :=
          mul_le_mul_of_nonneg_right hz (by positivity)
      _ = (M : ℝ) * ((2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) * (2 : ℝ)⁻¹ ^ seqA s k) := by ring
      _ = (M : ℝ) * (2 : ℝ)⁻¹ ^ seqB s k := by
          rw [← pow_add, Nat.sub_add_cancel hba]
      _ ≤ ((M + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ seqB s k := by
          gcongr; exact_mod_cast Nat.le_succ M
  have hle := hausdorffMeasure_le_liminf_sum (t : ℝ) (evPiece s M m) r hr_tendsto cov
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  -- Upper bound the finite sum by a real sequence tending to 0
  let C : ℝ := ((2 * M + 2 : ℕ) : ℝ) * (2 * ((M + 1 : ℕ) : ℝ)) ^ (t : ℝ)
  let q : ℝ := (2 : ℝ) ^ (-( (t : ℝ) - s ))
  let g : ℕ → ℝ := fun k => C * q ^ seqB s k
  have hsum_le : ∀ k, (∑ z : J k, Metric.ediam (cov k z) ^ (t : ℝ)) ≤ ENNReal.ofReal (g k) := by
    intro k
    have hcard : (J k).card ≤ (2 * M + 2) * 2 ^ seqA s k := by
      have hcard_eq : (J k).card =
          ((m + 1) * (2 : ℤ) ^ seqA s k + (M : ℤ) + 1 - (m * (2 : ℤ) ^ seqA s k - (M : ℤ))).toNat :=
        Int.card_Icc _ _
      have hdiff : (m + 1) * (2 : ℤ) ^ seqA s k + (M : ℤ) + 1 -
          (m * (2 : ℤ) ^ seqA s k - (M : ℤ)) = ((2 ^ seqA s k + 2 * M + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcard_eq, hdiff, Int.toNat_natCast]
      have h2ge : 1 ≤ 2 ^ seqA s k := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    calc ∑ z : J k, Metric.ediam (cov k z) ^ (t : ℝ)
        ≤ ∑ _z : J k, (r k) ^ (t : ℝ) :=
          Finset.sum_le_sum fun z _ => ENNReal.rpow_le_rpow (hdiam k z) ht0.le
      _ = ((J k).card : ℝ≥0∞) * (r k) ^ (t : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = ENNReal.ofReal (((J k).card : ℝ) * (2 * rad k) ^ (t : ℝ)) := by
          dsimp only [r]
          rw [← ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0.le,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (g k) := by
          apply ENNReal.ofReal_le_ofReal
          have hcardR : ((J k).card : ℝ) ≤ ((2 * M + 2 : ℕ) : ℝ) * (2 : ℝ) ^ seqA s k := by
            exact_mod_cast hcard
          have hrad_rpow : (2 * rad k) ^ (t : ℝ) =
              (2 * ((M + 1 : ℕ) : ℝ)) ^ (t : ℝ) * (2 : ℝ) ^ (-(t : ℝ) * (seqB s k : ℝ)) := by
            have hrewrite : 2 * rad k = (2 * ((M + 1 : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ seqB s k := by
              simp only [rad]; ring
            rw [hrewrite, Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
              ← Real.rpow_mul (by norm_num)]
            ring_nf
          have hpowA : (2 : ℝ) ^ seqA s k ≤ (2 : ℝ) ^ (s * (seqB s k : ℝ)) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (seqA_le_mul hs0 k)
          have hqpow : q ^ seqB s k = (2 : ℝ) ^ ((s - (t : ℝ)) * (seqB s k : ℝ)) := by
            simp only [q]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          calc ((J k).card : ℝ) * (2 * rad k) ^ (t : ℝ)
              ≤ (((2 * M + 2 : ℕ) : ℝ) * (2 : ℝ) ^ seqA s k) * (2 * rad k) ^ (t : ℝ) :=
                mul_le_mul_of_nonneg_right hcardR (by positivity)
            _ = C * ((2 : ℝ) ^ seqA s k * (2 : ℝ) ^ (-(t : ℝ) * (seqB s k : ℝ))) := by
                rw [hrad_rpow]; simp only [C]; ring
            _ ≤ C * ((2 : ℝ) ^ (s * (seqB s k : ℝ)) * (2 : ℝ) ^ (-(t : ℝ) * (seqB s k : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hpowA (by positivity)) (by positivity)
            _ = C * (2 : ℝ) ^ ((s - (t : ℝ)) * (seqB s k : ℝ)) := by
                rw [← Real.rpow_add (by norm_num)]
                congr 2; ring
            _ = g k := by dsimp only [g]; rw [hqpow]
  have hg_tendsto : Tendsto (fun k => ENNReal.ofReal (g k)) atTop (𝓝 0) := by
    have hq_pos : 0 ≤ q := by positivity
    have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hqB : Tendsto (fun k => q ^ seqB s k) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos hq_lt_one).comp
        (seqB_strictMono s).tendsto_atTop
    have hg0 : Tendsto g atTop (𝓝 0) := by
      simpa [g] using hqB.const_mul C
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hg0
  have hzero : μH[(t : ℝ)] (evPiece s M m) ≤ 0 := by
    calc μH[(t : ℝ)] (evPiece s M m)
        ≤ liminf (fun k => ∑ z : J k, Metric.ediam (cov k z) ^ (t : ℝ)) atTop := hle
      _ ≤ liminf (fun k => ENNReal.ofReal (g k)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hsum_le)
      _ = 0 := hg_tendsto.liminf_eq
  exact nonpos_iff_eq_zero.mp hzero

private lemma dimH_evGroup_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    dimH (evGroup s : Set ℝ) ≤ ENNReal.ofReal s := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨t, hst, ht_dim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hst' : s < (t : ℝ) := by
    have := ENNReal.toReal_strict_mono ENNReal.coe_ne_top hst
    simpa [ENNReal.toReal_ofReal hs0.le] using this
  have hle_t : dimH (evGroup s : Set ℝ) ≤ (t : ℝ≥0∞) := by
    calc dimH (evGroup s : Set ℝ)
        ≤ dimH (⋃ p : ℕ × ℤ, evPiece s p.1 p.2) := dimH_mono (evGroup_subset_iUnion_piece s)
      _ = ⨆ p : ℕ × ℤ, dimH (evPiece s p.1 p.2) := dimH_iUnion _
      _ ≤ (t : ℝ≥0∞) := iSup_le fun p => dimH_le_of_hausdorffMeasure_ne_top (by
          rw [hausdorffMeasure_evPiece_eq_zero hs0 hs1 p.1 p.2 hst']
          exact ENNReal.zero_ne_top)
  exact ht_dim.not_ge hle_t

/-! ### Section 4: Binary Cantor subset `evCantor s ⊆ evGroup s` -/

private noncomputable def isFree (s : ℝ) (n : ℕ) : Bool :=
  @Bool.not (@decide (∃ k : ℕ, seqA s k ≤ n ∧ n < seqB s k) (Classical.propDecidable _))

private lemma isFree_eq_false_iff (s : ℝ) (n : ℕ) :
    isFree s n = false ↔ ∃ k : ℕ, seqA s k ≤ n ∧ n < seqB s k := by
  simp [isFree]

private lemma isFree_eq_true_iff (s : ℝ) (n : ℕ) :
    isFree s n = true ↔ ∀ k : ℕ, ¬ (seqA s k ≤ n ∧ n < seqB s k) := by
  rw [← Bool.not_eq_false, isFree_eq_false_iff]
  push Not
  rfl

private lemma isFree_of_Ico {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k n : ℕ}
    (h1 : seqB s k ≤ n) (h2 : n < seqA s (k + 1)) :
    isFree s n = true := by
  rw [isFree_eq_true_iff]
  intro j ⟨hj1, hj2⟩
  rcases le_or_gt j k with hjk | hjk
  · have : seqB s j ≤ seqB s k := (seqB_strictMono s).monotone hjk
    omega
  · have : seqA s (k + 1) ≤ seqA s j := (seqA_strictMono hs0 hs1).monotone hjk
    omega

private lemma isFree_false_of_Ico {s : ℝ} {k n : ℕ}
    (h1 : seqA s k ≤ n) (h2 : n < seqB s k) :
    isFree s n = false :=
  (isFree_eq_false_iff s n).mpr ⟨k, h1, h2⟩

private noncomputable def freeCount (s : ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun n => isFree s n = true)).card

private lemma freeCount_mono (s : ℝ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    freeCount s m₁ ≤ freeCount s m₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma exists_seqB_bracket (s : ℝ) {k₀ m : ℕ} (hm : seqB s k₀ ≤ m) :
    ∃ k, k₀ ≤ k ∧ seqB s k ≤ m ∧ m < seqB s (k + 1) := by
  have hex : ∃ j, m < seqB s j := ⟨m, by have := le_seqB s m; omega⟩
  let j := Nat.find hex
  have hj_gt : m < seqB s j := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra hj0
    have : j = 0 := by omega
    rw [this] at hj_gt
    have : seqB s 0 ≤ seqB s k₀ := (seqB_strictMono s).monotone (Nat.zero_le k₀)
    omega
  refine ⟨j - 1, ?_, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have : j ≤ k₀ := by omega
    have : seqB s j ≤ seqB s k₀ := (seqB_strictMono s).monotone this
    omega
  · have hmin : ¬ (m < seqB s (j - 1)) := Nat.find_min hex (by omega)
    omega
  · rwa [Nat.sub_add_cancel hj_pos]

private lemma freeCount_lower_bound {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t)
    (hts : t < s) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → t * (m : ℝ) ≤ (freeCount s m : ℝ) := by
  obtain ⟨k₀, hk₀1, hk₀⟩ := seqA_sub_seqB_ge hts
  refine ⟨seqB s k₀, fun m hm => ?_⟩
  obtain ⟨k, hkk₀, hBk_le, hm_lt⟩ := exists_seqB_bracket s hm
  have hk1 : 1 ≤ k := hk₀1.trans hkk₀
  have hBpred_lt_Ak : seqB s (k - 1) < seqA s k := by
    have := seqB_lt_seqA_succ hs0 (k - 1)
    rwa [Nat.sub_add_cancel hk1] at this
  have hAk_lt_Bk : seqA s k < seqB s k := seqA_lt_seqB hs0 hs1 k
  by_cases hma : m ≤ seqA s (k + 1)
  · -- Both [b_{k-1}, a_k) and [b_k, m) are disjoint free intervals inside range m
    let I₁ : Finset ℕ := Finset.Ico (seqB s (k - 1)) (seqA s k)
    let I₂ : Finset ℕ := Finset.Ico (seqB s k) m
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_Ico] at hn1 hn2
      omega
    have hsub : I₁ ∪ I₂ ⊆ (Finset.range m).filter (fun n => isFree s n = true) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range]
      rcases Finset.mem_union.mp hn with hn1 | hn2
      · rw [Finset.mem_Ico] at hn1
        refine ⟨by omega, isFree_of_Ico hs0 hs1 hn1.1 ?_⟩
        rw [Nat.sub_add_cancel hk1]
        exact hn1.2
      · rw [Finset.mem_Ico] at hn2
        exact ⟨hn2.2, isFree_of_Ico hs0 hs1 hn2.1 (lt_of_lt_of_le hn2.2 hma)⟩
    have hcard : (seqA s k - seqB s (k - 1)) + (m - seqB s k) ≤ freeCount s m := by
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico] at this
      exact this
    have hcardR : ((seqA s k : ℝ) - (seqB s (k - 1) : ℝ)) + ((m : ℝ) - (seqB s k : ℝ)) ≤
        (freeCount s m : ℝ) := by
      have h1 : ((seqA s k - seqB s (k - 1) : ℕ) : ℝ) = (seqA s k : ℝ) - (seqB s (k - 1) : ℝ) :=
        Nat.cast_sub hBpred_lt_Ak.le
      have h2 : ((m - seqB s k : ℕ) : ℝ) = (m : ℝ) - (seqB s k : ℝ) := Nat.cast_sub hBk_le
      have h3 : (((seqA s k - seqB s (k - 1)) + (m - seqB s k) : ℕ) : ℝ) ≤ (freeCount s m : ℝ) := by
        exact_mod_cast hcard
      push_cast at h3
      linarith
    have hgap := hk₀ k hkk₀
    have ht1 : t < 1 := hts.trans hs1
    have hmB : (0 : ℝ) ≤ (m : ℝ) - (seqB s k : ℝ) := by
      have : (seqB s k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hBk_le
      linarith
    nlinarith
  · -- [b_k, a_{k+1}) is a free interval inside range m
    push Not at hma
    let I : Finset ℕ := Finset.Ico (seqB s k) (seqA s (k + 1))
    have hsub : I ⊆ (Finset.range m).filter (fun n => isFree s n = true) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hn.2.trans hma, isFree_of_Ico hs0 hs1 hn.1 hn.2⟩
    have hcard : seqA s (k + 1) - seqB s k ≤ freeCount s m := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Ico] at this
    have hBk_lt : seqB s k < seqA s (k + 1) := seqB_lt_seqA_succ hs0 k
    have hcardR : (seqA s (k + 1) : ℝ) - (seqB s k : ℝ) ≤ (freeCount s m : ℝ) := by
      have h1 : ((seqA s (k + 1) - seqB s k : ℕ) : ℝ) = (seqA s (k + 1) : ℝ) - (seqB s k : ℝ) :=
        Nat.cast_sub hBk_lt.le
      have h2 : ((seqA s (k + 1) - seqB s k : ℕ) : ℝ) ≤ (freeCount s m : ℝ) := by
        exact_mod_cast hcard
      linarith
    have hgap := hk₀ (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hgap
    have hmB : (m : ℝ) ≤ (seqB s (k + 1) : ℝ) := by exact_mod_cast hm_lt.le
    nlinarith

private noncomputable def cantorTerm (s : ℝ) (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  if isFree s n && ω n then (2 : ℝ)⁻¹ ^ (n + 1) else 0

private noncomputable def cantorMap (s : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, cantorTerm s ω n

private def evCantor (s : ℝ) : Set ℝ :=
  Set.range (cantorMap s)

private lemma summable_half_pow_succ : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) := by
  have h : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  simpa [pow_succ'] using h.mul_left (2 : ℝ)⁻¹

private lemma tsum_half_pow_succ : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
  have hgeom : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = 2 := by
    simpa [one_div] using tsum_geometric_two
  have : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = (2 : ℝ)⁻¹ * (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) := by
    simpa [pow_succ'] using tsum_mul_left (a := (2 : ℝ)⁻¹) (f := fun n : ℕ => (2 : ℝ)⁻¹ ^ n)
  rw [this, hgeom]
  norm_num

private lemma cantorTerm_nonneg (s : ℝ) (ω : ℕ → Bool) (n : ℕ) :
    0 ≤ cantorTerm s ω n := by
  unfold cantorTerm
  split_ifs <;> positivity

private lemma cantorTerm_le (s : ℝ) (ω : ℕ → Bool) (n : ℕ) :
    cantorTerm s ω n ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
  unfold cantorTerm
  split_ifs
  · exact le_rfl
  · positivity

private lemma summable_cantorTerm (s : ℝ) (ω : ℕ → Bool) :
    Summable (cantorTerm s ω) :=
  Summable.of_nonneg_of_le (cantorTerm_nonneg s ω) (cantorTerm_le s ω) summable_half_pow_succ

private lemma continuous_cantorMap (s : ℝ) : Continuous (cantorMap s) := by
  refine continuous_tsum (u := fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) ?_ summable_half_pow_succ ?_
  · intro n
    have hcont : Continuous (fun ω : ℕ → Bool => ω n) := continuous_apply n
    have hfun : (fun ω : ℕ → Bool => cantorTerm s ω n) =
        (fun b : Bool => if isFree s n && b then (2 : ℝ)⁻¹ ^ (n + 1) else 0) ∘
          (fun ω : ℕ → Bool => ω n) := rfl
    rw [hfun]
    exact continuous_of_discreteTopology.comp hcont
  · intro n ω
    rw [Real.norm_eq_abs, abs_of_nonneg (cantorTerm_nonneg s ω n)]
    exact cantorTerm_le s ω n

private lemma isCompact_evCantor (s : ℝ) : IsCompact (evCantor s) :=
  isCompact_range (continuous_cantorMap s)

private def prefixVal (m : ℕ) (f : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range m, if f i then 2 ^ (m - 1 - i) else 0

private lemma prefixVal_succ (m : ℕ) (f : ℕ → Bool) :
    prefixVal (m + 1) f = 2 * prefixVal m f + if f m then 1 else 0 := by
  unfold prefixVal
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i < m := Finset.mem_range.mp hi
  split_ifs
  · have : m - i = (m - 1 - i) + 1 := by omega
    rw [this, pow_succ']
  · ring

private lemma prefixVal_injective : ∀ (m : ℕ) (f g : ℕ → Bool),
    prefixVal m f = prefixVal m g → ∀ i < m, f i = g i := by
  intro m
  induction m with
  | zero => intro _ _ _ i hi; omega
  | succ m ih =>
    intro f g h i hi
    rw [prefixVal_succ, prefixVal_succ] at h
    have hfm : f m = g m := by
      cases hf : f m <;> cases hg : g m <;> simp_all <;> omega
    have hprev : prefixVal m f = prefixVal m g := by
      rw [hfm] at h; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
    · exact ih f g hprev i hilt
    · exact hfm

private lemma mul_cantorMap_split (s : ℝ) (ω : ℕ → Bool) (m : ℕ) :
    (2 : ℝ) ^ m * cantorMap s ω =
      (prefixVal m (fun n => isFree s n && ω n) : ℝ) +
      ∑' j : ℕ, if isFree s (m + j) && ω (m + j) then (2 : ℝ)⁻¹ ^ (j + 1) else 0 := by
  unfold cantorMap
  rw [← (summable_cantorTerm s ω).sum_add_tsum_nat_add m, mul_add]
  congr 1
  · unfold prefixVal
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    unfold cantorTerm
    split_ifs
    · have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1 - i) * (2 : ℝ) ^ (i + 1) := by
        rw [← pow_add]; congr 1; omega
      have hinv : (2 : ℝ) ^ (i + 1) * (2 : ℝ)⁻¹ ^ (i + 1) = 1 := by
        rw [← mul_pow]; norm_num
      push_cast
      calc (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (i + 1)
          = (2 : ℝ) ^ (m - 1 - i) * ((2 : ℝ) ^ (i + 1) * (2 : ℝ)⁻¹ ^ (i + 1)) := by
              rw [hpow]; ring
        _ = (2 : ℝ) ^ (m - 1 - i) := by rw [hinv, mul_one]
    · simp
  · rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hjm : j + m = m + j := add_comm j m
    simp only [cantorTerm, hjm]
    split_ifs
    · have hinv : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by rw [← mul_pow]; norm_num
      have hpow : (2 : ℝ)⁻¹ ^ (m + j + 1) = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ (j + 1) := by
        rw [add_assoc, pow_add]
      rw [hpow]
      calc (2 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ (j + 1))
          = ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) * (2 : ℝ)⁻¹ ^ (j + 1) := by ring
        _ = (2 : ℝ)⁻¹ ^ (j + 1) := by rw [hinv, one_mul]
    · simp

private lemma mul_cantorMap_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ω : ℕ → Bool) (m : ℕ) :
    (prefixVal m (fun n => isFree s n && ω n) : ℝ) ≤ (2 : ℝ) ^ m * cantorMap s ω ∧
    (2 : ℝ) ^ m * cantorMap s ω < (prefixVal m (fun n => isFree s n && ω n) : ℝ) + 1 := by
  rw [mul_cantorMap_split]
  set tail : ℕ → ℝ := fun j => if isFree s (m + j) && ω (m + j) then (2 : ℝ)⁻¹ ^ (j + 1) else 0
  have hnonneg : ∀ j, 0 ≤ tail j := fun j => by
    simp only [tail]; split_ifs <;> positivity
  have hle : ∀ j, tail j ≤ (2 : ℝ)⁻¹ ^ (j + 1) := fun j => by
    simp only [tail]; split_ifs
    · exact le_rfl
    · positivity
  constructor
  · have htail_ge : (0 : ℝ) ≤ ∑' j : ℕ, tail j := tsum_nonneg hnonneg
    linarith
  · have hj₀_free : isFree s (m + (seqA s m - m)) = false := by
      have hmA : m ≤ seqA s m := le_seqA hs0 hs1 m
      have heq : m + (seqA s m - m) = seqA s m := by omega
      rw [heq]
      exact isFree_false_of_Ico le_rfl (seqA_lt_seqB hs0 hs1 m)
    have hlt : tail (seqA s m - m) < (2 : ℝ)⁻¹ ^ (seqA s m - m + 1) := by
      simp only [tail, hj₀_free, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      positivity
    have htsum_lt : (∑' j : ℕ, tail j) < 1 := by
      rw [← tsum_half_pow_succ]
      exact Summable.tsum_lt_tsum_of_nonneg hnonneg hle hlt summable_half_pow_succ
    linarith

private lemma evCantor_subset_evGroup {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    evCantor s ⊆ (evGroup s : Set ℝ) := by
  rintro _ ⟨ω, rfl⟩
  refine ⟨1, zero_le_one, fun k => ?_⟩
  refine ⟨(prefixVal (seqA s k) (fun n => isFree s n && ω n) : ℤ), ?_⟩
  rw [mul_cantorMap_split s ω (seqA s k)]
  simp only [Int.cast_natCast, add_sub_cancel_left, one_mul]
  set tail : ℕ → ℝ := fun j =>
    if isFree s (seqA s k + j) && ω (seqA s k + j) then (2 : ℝ)⁻¹ ^ (j + 1) else 0
  have htail_nonneg : ∀ j, 0 ≤ tail j := fun j => by
    simp only [tail]; split_ifs <;> positivity
  have htail_le : ∀ j, tail j ≤ (2 : ℝ)⁻¹ ^ (j + 1) := fun j => by
    simp only [tail]; split_ifs
    · exact le_rfl
    · positivity
  have htail_sum : Summable tail :=
    Summable.of_nonneg_of_le htail_nonneg htail_le summable_half_pow_succ
  rw [abs_of_nonneg (tsum_nonneg htail_nonneg)]
  rw [← htail_sum.sum_add_tsum_nat_add (seqB s k - seqA s k)]
  have hsum_zero : (∑ j ∈ Finset.range (seqB s k - seqA s k), tail j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjb : j < seqB s k - seqA s k := Finset.mem_range.mp hj
    have hba : seqA s k ≤ seqB s k := (seqA_lt_seqB hs0 hs1 k).le
    have hfalse : isFree s (seqA s k + j) = false :=
      isFree_false_of_Ico (Nat.le_add_right _ _) (by omega)
    simp [tail, hfalse]
  rw [hsum_zero, zero_add]
  have hshift_le : ∀ r : ℕ, tail (r + (seqB s k - seqA s k)) ≤
      (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) * (2 : ℝ)⁻¹ ^ (r + 1) := fun r => by
    calc tail (r + (seqB s k - seqA s k))
        ≤ (2 : ℝ)⁻¹ ^ (r + (seqB s k - seqA s k) + 1) := htail_le _
      _ = (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) * (2 : ℝ)⁻¹ ^ (r + 1) := by
          rw [← pow_add]; congr 1; omega
  have hshift_sum : Summable (fun r : ℕ => tail (r + (seqB s k - seqA s k))) :=
    htail_sum.comp_injective (add_left_injective _)
  calc ∑' r : ℕ, tail (r + (seqB s k - seqA s k))
      ≤ ∑' r : ℕ, (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) * (2 : ℝ)⁻¹ ^ (r + 1) :=
        hshift_sum.tsum_le_tsum hshift_le (summable_half_pow_succ.mul_left _)
    _ = (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) * ∑' r : ℕ, (2 : ℝ)⁻¹ ^ (r + 1) := tsum_mul_left
    _ = (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) := by rw [tsum_half_pow_succ, mul_one]

/-! ### Section 5: Lower bound `s ≤ dimH (evCantor s)` via dyadic prefix counting -/

private abbrev FreeIdx (s : ℝ) (M : ℕ) := {i : Fin M // isFree s i.val = true}

private abbrev BitString (s : ℝ) (M : ℕ) := FreeIdx s M → Bool

private noncomputable def extBits (s : ℝ) (M : ℕ) (v : BitString s M) (n : ℕ) : Bool :=
  if h : n < M then
    if hf : isFree s n = true then v ⟨⟨n, h⟩, hf⟩ else false
  else false

private lemma card_freeIdx (s : ℝ) (M : ℕ) :
    Fintype.card (FreeIdx s M) = freeCount s M := by
  unfold freeCount FreeIdx
  let e : {i : Fin M // isFree s i.val = true} ≃
      {n : ℕ // n ∈ (Finset.range M).filter (fun n => isFree s n = true)} :=
    { toFun := fun ⟨⟨n, hn⟩, hf⟩ => ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hf⟩⟩
      invFun := fun ⟨n, hn⟩ =>
        ⟨⟨n, Finset.mem_range.mp (Finset.mem_filter.mp hn).1⟩, (Finset.mem_filter.mp hn).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

private lemma card_bitString (s : ℝ) (M : ℕ) :
    Fintype.card (BitString s M) = 2 ^ freeCount s M := by
  rw [Fintype.card_fun, Fintype.card_bool, card_freeIdx]

private lemma card_freeIdx_tail (s : ℝ) {m M : ℕ} (hmM : m ≤ M) :
    Fintype.card {i : Fin M // m ≤ i.val ∧ isFree s i.val = true} =
      freeCount s M - freeCount s m := by
  let S_all := (Finset.range M).filter (fun n => isFree s n = true)
  let S_lo := (Finset.range m).filter (fun n => isFree s n = true)
  let S_hi := S_all \ S_lo
  have hsub : S_lo ⊆ S_all := Finset.filter_subset_filter _ (Finset.range_mono hmM)
  let e : {i : Fin M // m ≤ i.val ∧ isFree s i.val = true} ≃ {n : ℕ // n ∈ S_hi} :=
    { toFun := fun ⟨⟨n, hn⟩, hmn, hf⟩ =>
        ⟨n, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hf⟩,
           fun h => by
             have hlt : n < m := Finset.mem_range.mp (Finset.mem_filter.mp h).1
             dsimp only at hmn
             omega⟩⟩
      invFun := fun ⟨n, hn⟩ =>
        let h1 := Finset.mem_sdiff.mp hn
        let h2 := Finset.mem_filter.mp h1.1
        ⟨⟨n, Finset.mem_range.mp h2.1⟩,
          by by_contra hlt; push Not at hlt
             exact h1.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h2.2⟩),
          h2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff_of_subset hsub]
  rfl

section LowerBound

open scoped Classical

private lemma card_bitString_ball_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {m M : ℕ} (hmM : m ≤ M) (c ρ : ℝ) (hρw : 2 * ρ ≤ (2 : ℝ)⁻¹ ^ m) :
    (Finset.univ.filter (fun v : BitString s M =>
      cantorMap s (extBits s M v) ∈ Metric.ball c ρ)).card ≤
      2 * 2 ^ (freeCount s M - freeCount s m) := by
  let j : ℤ := ⌊(2 : ℝ) ^ m * (c - ρ)⌋
  let TailIdx := {i : Fin M // m ≤ i.val ∧ isFree s i.val = true}
  let Φ : BitString s M → ℤ × (TailIdx → Bool) := fun v =>
    ((prefixVal m (fun n => isFree s n && extBits s M v n) : ℤ),
     fun i => v ⟨i.1, i.2.2⟩)
  let target : Finset (ℤ × (TailIdx → Bool)) :=
    ({j, j + 1} : Finset ℤ) ×ˢ (Finset.univ : Finset (TailIdx → Bool))
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : BitString s M =>
      cantorMap s (extBits s M v) ∈ Metric.ball c ρ), Φ v ∈ target := by
    intro v hv
    have hball : cantorMap s (extBits s M v) ∈ Metric.ball c ρ := (Finset.mem_filter.mp hv).2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hmul_inv : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by rw [← mul_pow]; norm_num
    have h2ρ : (2 : ℝ) ^ m * (2 * ρ) ≤ 1 := by
      calc (2 : ℝ) ^ m * (2 * ρ) ≤ (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m :=
            mul_le_mul_of_nonneg_left hρw h2pos.le
        _ = 1 := hmul_inv
    have hx_lo : (j : ℝ) < (2 : ℝ) ^ m * cantorMap s (extBits s M v) := by
      have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ m * (c - ρ) := Int.floor_le _
      nlinarith
    have hx_hi : (2 : ℝ) ^ m * cantorMap s (extBits s M v) < (j : ℝ) + 2 := by
      have hj_lt : (2 : ℝ) ^ m * (c - ρ) < (j : ℝ) + 1 := Int.lt_floor_add_one _
      nlinarith
    obtain ⟨hp_le, hp_lt⟩ := mul_cantorMap_bounds hs0 hs1 (extBits s M v) m
    set p : ℕ := prefixVal m (fun n => isFree s n && extBits s M v n)
    have hp_ge : j ≤ (p : ℤ) := by
      have : (j : ℝ) < (p : ℝ) + 1 := hx_lo.trans hp_lt
      have : j < (p : ℤ) + 1 := by exact_mod_cast this
      omega
    have hp_le' : (p : ℤ) ≤ j + 1 := by
      have : (p : ℝ) < (j : ℝ) + 2 := hp_le.trans_lt hx_hi
      have : (p : ℤ) < j + 2 := by exact_mod_cast this
      omega
    have hp_mem : (p : ℤ) ∈ ({j, j + 1} : Finset ℤ) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; omega
    exact Finset.mem_product.mpr ⟨hp_mem, Finset.mem_univ _⟩
  have hinj : Set.InjOn Φ (Finset.univ.filter (fun v : BitString s M =>
      cantorMap s (extBits s M v) ∈ Metric.ball c ρ) : Set (BitString s M)) := by
    intro v₁ _ v₂ _ hEq
    have h1z : (prefixVal m (fun n => isFree s n && extBits s M v₁ n) : ℤ) =
        (prefixVal m (fun n => isFree s n && extBits s M v₂ n) : ℤ) :=
      congrArg Prod.fst hEq
    have h1 : prefixVal m (fun n => isFree s n && extBits s M v₁ n) =
        prefixVal m (fun n => isFree s n && extBits s M v₂ n) := by
      exact_mod_cast h1z
    have h2 : (fun i : TailIdx => v₁ ⟨i.1, i.2.2⟩) = (fun i : TailIdx => v₂ ⟨i.1, i.2.2⟩) :=
      congrArg Prod.snd hEq
    funext ⟨⟨n, hn⟩, hf⟩
    by_cases hnm : n < m
    · have hbit := prefixVal_injective m _ _ h1 n hnm
      simpa [extBits, hn, hf] using hbit
    · have hmn : m ≤ n := by omega
      exact congrFun h2 ⟨⟨n, hn⟩, hmn, hf⟩
  have hcard := Finset.card_le_card_of_injOn Φ hmaps hinj
  calc (Finset.univ.filter (fun v : BitString s M =>
          cantorMap s (extBits s M v) ∈ Metric.ball c ρ)).card
      ≤ target.card := hcard
    _ = ({j, j + 1} : Finset ℤ).card * Fintype.card (TailIdx → Bool) := by
        rw [Finset.card_product, Finset.card_univ]
    _ ≤ 2 * 2 ^ (freeCount s M - freeCount s m) := by
        rw [Fintype.card_fun, Fintype.card_bool, card_freeIdx_tail s hmM]
        gcongr
        exact Finset.card_le_two

private lemma hausdorffMeasure_evCantor_ne_zero {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (hts : t < s) :
    μH[t] (evCantor s) ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := freeCount_lower_bound hs0 hs1 ht0 hts
  let c₀ : ℝ := (4 * (8 : ℝ) ^ t)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  suffices hle : ENNReal.ofReal c₀ ≤ μH[t] (evCantor s) by
    intro hzero
    rw [hzero] at hle
    exact (ENNReal.ofReal_pos.mpr hc₀_pos).not_ge hle
  rw [hausdorffMeasure_apply]
  let r₀ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m₀ + 2))
  have hr₀_pos : 0 < r₀ := ENNReal.ofReal_pos.mpr (by positivity)
  refine le_trans ?_ (le_iSup₂ r₀ hr₀_pos)
  refine le_iInf₂ fun u hKu => le_iInf fun hur => ?_
  -- Choose fixed positive δ
  let δ : ℝ := min (((2 : ℝ)⁻¹ ^ (m₀ + 2)) ^ t) c₀
  have hδ_pos : 0 < δ := lt_min (by positivity) hc₀_pos
  let a : ℕ → ℝ := fun n => (Metric.ediam (u n)).toReal
  let ε : ℕ → ℝ := fun n => (δ * (2 : ℝ)⁻¹ ^ (n + 1)) ^ (1 / t)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun _ => ENNReal.toReal_nonneg
  have ha_le : ∀ n, a n ≤ (2 : ℝ)⁻¹ ^ (m₀ + 2) := fun n => by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hur n)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_rpow : ∀ n, (ε n) ^ t = δ * (2 : ℝ)⁻¹ ^ (n + 1) := fun n => by
    simp only [ε]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht0.ne', Real.rpow_one]
  have hε_le : ∀ n, ε n ≤ (2 : ℝ)⁻¹ ^ (m₀ + 2) := fun n => by
    have h1 : δ * (2 : ℝ)⁻¹ ^ (n + 1) ≤ ((2 : ℝ)⁻¹ ^ (m₀ + 2)) ^ t := by
      calc δ * (2 : ℝ)⁻¹ ^ (n + 1)
          ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) hδ_pos.le
        _ = δ := mul_one _
        _ ≤ ((2 : ℝ)⁻¹ ^ (m₀ + 2)) ^ t := min_le_left _ _
    calc ε n ≤ (((2 : ℝ)⁻¹ ^ (m₀ + 2)) ^ t) ^ (1 / t) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (m₀ + 2) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel ht0.ne', Real.rpow_one]
  -- Enlarge each nonempty u n into an open ball B n
  let B : ℕ → Set ℝ := fun n =>
    if h : (u n).Nonempty then Metric.ball h.some (a n + ε n) else ∅
  have hB_open : ∀ n, IsOpen (B n) := fun n => by
    simp only [B]; split_ifs
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have huB : ∀ n, u n ⊆ B n := fun n x hx => by
    have hne : (u n).Nonempty := ⟨x, hx⟩
    simp only [B, hne, ↓reduceDIte, Metric.mem_ball]
    have htop : Metric.ediam (u n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hur n)
    have hdist : dist x hne.some ≤ a n := by
      rw [dist_edist]
      exact ENNReal.toReal_mono htop (Metric.edist_le_ediam_of_mem hx hne.some_mem)
    linarith [hε_pos n]
  have hKB : evCantor s ⊆ ⋃ n, B n := hKu.trans (iUnion_mono huB)
  obtain ⟨S₀, hS₀⟩ := (isCompact_evCantor s).elim_finite_subcover B hB_open hKB
  let S : Finset ℕ := S₀.filter (fun n => (u n).Nonempty)
  have hKS : evCantor s ⊆ ⋃ n ∈ S, B n := by
    intro x hx
    obtain ⟨n, hnS₀, hxn⟩ := mem_iUnion₂.mp (hS₀ hx)
    have hne : (u n).Nonempty := by
      by_contra h
      simp [B, h] at hxn
    exact mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hnS₀, hne⟩, hxn⟩
  -- For each n, choose dyadic scale m n ≥ m₀ with 2⁻¹^(m n + 1) < 2(a n + ε n) ≤ 2⁻¹^(m n)
  let w : ℕ → ℝ := fun n => 2 * (a n + ε n)
  have hw_pos : ∀ n, 0 < w n := fun n => by linarith [ha_nonneg n, hε_pos n]
  have hw_le : ∀ n, w n ≤ (2 : ℝ)⁻¹ ^ m₀ := fun n => by
    have h1 := ha_le n
    have h2 := hε_le n
    have hpow : (2 : ℝ)⁻¹ ^ (m₀ + 2) = (2 : ℝ)⁻¹ ^ m₀ * (4 : ℝ)⁻¹ := by
      rw [pow_add]; norm_num
    simp only [w]
    linarith
  have hex_m : ∀ n, ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < w n := fun n => by
    have htend : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact (htend.eventually (gt_mem_nhds (hw_pos n))).exists
  let m : ℕ → ℕ := fun n => Nat.find (hex_m n)
  have hm_gt : ∀ n, (2 : ℝ)⁻¹ ^ (m n + 1) < w n := fun n => Nat.find_spec (hex_m n)
  have hm_ge : ∀ n, m₀ ≤ m n := fun n => by
    by_contra hlt
    push Not at hlt
    have h1 : (2 : ℝ)⁻¹ ^ m₀ ≤ (2 : ℝ)⁻¹ ^ (m n + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hw_le n, hm_gt n]
  have hm_le : ∀ n, w n ≤ (2 : ℝ)⁻¹ ^ m n := fun n => by
    cases hmn : m n with
    | zero =>
      have hm₀0 : m₀ = 0 := by have := hm_ge n; omega
      simpa [hm₀0] using hw_le n
    | succ k =>
      have hmin := Nat.find_min (hex_m n) (show k < m n by omega)
      exact not_lt.mp hmin
  -- Count BitStrings at level M = max m₀ (S.sup m)
  let M : ℕ := max m₀ (S.sup m)
  have hmM : ∀ n ∈ S, m n ≤ M := fun n hn => (Finset.le_sup hn).trans (le_max_right _ _)
  have hcover_bits : (Finset.univ : Finset (BitString s M)) ⊆
      S.biUnion (fun n => Finset.univ.filter (fun v : BitString s M =>
        cantorMap s (extBits s M v) ∈ B n)) := by
    intro v _
    have hxK : cantorMap s (extBits s M v) ∈ evCantor s := ⟨extBits s M v, rfl⟩
    obtain ⟨n, hnS, hxn⟩ := mem_iUnion₂.mp (hKS hxK)
    exact Finset.mem_biUnion.mpr ⟨n, hnS, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxn⟩⟩
  have hcard_total : 2 ^ freeCount s M ≤
      ∑ n ∈ S, 2 * 2 ^ (freeCount s M - freeCount s (m n)) := by
    calc 2 ^ freeCount s M
        = (Finset.univ : Finset (BitString s M)).card := by
            rw [Finset.card_univ, card_bitString]
      _ ≤ (S.biUnion (fun n => Finset.univ.filter (fun v : BitString s M =>
            cantorMap s (extBits s M v) ∈ B n))).card := Finset.card_le_card hcover_bits
      _ ≤ ∑ n ∈ S, (Finset.univ.filter (fun v : BitString s M =>
            cantorMap s (extBits s M v) ∈ B n)).card := Finset.card_biUnion_le
      _ ≤ ∑ n ∈ S, 2 * 2 ^ (freeCount s M - freeCount s (m n)) := by
          refine Finset.sum_le_sum fun n hnS => ?_
          have hne : (u n).Nonempty := (Finset.mem_filter.mp hnS).2
          have hBeq : B n = Metric.ball hne.some (a n + ε n) := by simp [B, hne]
          rw [hBeq]
          exact card_bitString_ball_le hs0 hs1 (hmM n hnS) hne.some (a n + ε n) (hm_le n)
  -- Divide by 2^(freeCount s M) in ℝ
  have hsum_inv : (1 : ℝ) ≤ 2 * ∑ n ∈ S, (2 : ℝ)⁻¹ ^ freeCount s (m n) := by
    have hR : ((2 : ℝ) ^ freeCount s M) ≤
        ∑ n ∈ S, 2 * (2 : ℝ) ^ (freeCount s M - freeCount s (m n)) := by
      exact_mod_cast hcard_total
    have hpos : (0 : ℝ) < (2 : ℝ) ^ freeCount s M := by positivity
    have hRdiv : (2 : ℝ) ^ freeCount s M / (2 : ℝ) ^ freeCount s M ≤
        (∑ n ∈ S, 2 * (2 : ℝ) ^ (freeCount s M - freeCount s (m n))) / (2 : ℝ) ^ freeCount s M :=
      div_le_div_of_nonneg_right hR hpos.le
    rw [div_self hpos.ne', Finset.sum_div] at hRdiv
    have hR' : (1 : ℝ) ≤ ∑ n ∈ S, 2 * (2 : ℝ)⁻¹ ^ freeCount s (m n) := by
      refine hRdiv.trans_eq (Finset.sum_congr rfl fun n hnS => ?_)
      have hfc : freeCount s (m n) ≤ freeCount s M := freeCount_mono s (hmM n hnS)
      have hsplit : (2 : ℝ) ^ freeCount s M =
          (2 : ℝ) ^ (freeCount s M - freeCount s (m n)) * (2 : ℝ) ^ freeCount s (m n) := by
        rw [← pow_add, Nat.sub_add_cancel hfc]
      rw [hsplit, inv_pow]
      field_simp
    rwa [← Finset.mul_sum] at hR'
  -- Bound each 2⁻¹^(freeCount s (m n)) by 8^t * (a n ^ t + ε n ^ t)
  have hterm_le : ∀ n ∈ S,
      (2 : ℝ)⁻¹ ^ freeCount s (m n) ≤ (8 : ℝ) ^ t * ((a n) ^ t + (ε n) ^ t) := fun n _ => by
    have hfc : t * (m n : ℝ) ≤ (freeCount s (m n) : ℝ) := hm₀ (m n) (hm_ge n)
    have h1 : (2 : ℝ)⁻¹ ^ freeCount s (m n) ≤ ((2 : ℝ)⁻¹ ^ m n) ^ t := by
      rw [inv_pow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    have h2 : (2 : ℝ)⁻¹ ^ m n ≤ 8 * max (a n) (ε n) := by
      have hstep : (2 : ℝ)⁻¹ ^ m n = 2 * (2 : ℝ)⁻¹ ^ (m n + 1) := by
        rw [pow_succ']; ring
      have hle_max : a n + ε n ≤ 2 * max (a n) (ε n) := by
        linarith [le_max_left (a n) (ε n), le_max_right (a n) (ε n)]
      have := hm_gt n
      simp only [w] at this
      linarith
    have h3 : ((2 : ℝ)⁻¹ ^ m n) ^ t ≤ (8 : ℝ) ^ t * ((a n) ^ t + (ε n) ^ t) := by
      calc ((2 : ℝ)⁻¹ ^ m n) ^ t
          ≤ (8 * max (a n) (ε n)) ^ t :=
            Real.rpow_le_rpow (by positivity) h2 ht0.le
        _ = (8 : ℝ) ^ t * (max (a n) (ε n)) ^ t :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (8 : ℝ) ^ t * ((a n) ^ t + (ε n) ^ t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total (a n) (ε n) with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg (ha_nonneg n) t]
            · rw [max_eq_left h]; linarith [Real.rpow_nonneg (hε_pos n).le t]
    exact h1.trans h3
  have hsum_eps : (∑ n ∈ S, (ε n) ^ t) ≤ δ := by
    calc ∑ n ∈ S, (ε n) ^ t
        = ∑ n ∈ S, δ * (2 : ℝ)⁻¹ ^ (n + 1) := Finset.sum_congr rfl fun n _ => hε_rpow n
      _ ≤ ∑' n : ℕ, δ * (2 : ℝ)⁻¹ ^ (n + 1) :=
          (summable_half_pow_succ.mul_left δ).sum_le_tsum S (fun _ _ => by positivity)
      _ = δ * ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) := tsum_mul_left
      _ = δ := by rw [tsum_half_pow_succ, mul_one]
  have hsum_a : c₀ ≤ ∑ n ∈ S, (a n) ^ t := by
    have h1 : (1 : ℝ) ≤ 2 * (8 : ℝ) ^ t * ((∑ n ∈ S, (a n) ^ t) + ∑ n ∈ S, (ε n) ^ t) := by
      calc (1 : ℝ) ≤ 2 * ∑ n ∈ S, (2 : ℝ)⁻¹ ^ freeCount s (m n) := hsum_inv
        _ ≤ 2 * ∑ n ∈ S, (8 : ℝ) ^ t * ((a n) ^ t + (ε n) ^ t) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
        _ = 2 * (8 : ℝ) ^ t * ((∑ n ∈ S, (a n) ^ t) + ∑ n ∈ S, (ε n) ^ t) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    have hδ_bound : 2 * (8 : ℝ) ^ t * δ ≤ 1 / 2 := by
      have hδc : δ ≤ c₀ := min_le_right _ _
      have h8pos : (0 : ℝ) < (8 : ℝ) ^ t := by positivity
      calc 2 * (8 : ℝ) ^ t * δ ≤ 2 * (8 : ℝ) ^ t * c₀ := by nlinarith
        _ = 1 / 2 := by simp only [c₀]; field_simp; norm_num
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ t := by positivity
    have h2 : 1 / 2 ≤ 2 * (8 : ℝ) ^ t * ∑ n ∈ S, (a n) ^ t := by nlinarith
    have hc₀_eq : c₀ = (1 / 2) / (2 * (8 : ℝ) ^ t) := by
      simp only [c₀]; field_simp; norm_num
    rw [hc₀_eq, div_le_iff₀ (by positivity)]
    linarith
  -- Lift the finite sum lower bound to ENNReal tsum
  calc ENNReal.ofReal c₀
      ≤ ENNReal.ofReal (∑ n ∈ S, (a n) ^ t) := ENNReal.ofReal_le_ofReal hsum_a
    _ = ∑ n ∈ S, ENNReal.ofReal ((a n) ^ t) :=
        ENNReal.ofReal_sum_of_nonneg fun n _ => Real.rpow_nonneg (ha_nonneg n) t
    _ = ∑ n ∈ S, ⨆ (_ : (u n).Nonempty), Metric.ediam (u n) ^ t := by
        refine Finset.sum_congr rfl fun n hnS => ?_
        have hne : (u n).Nonempty := (Finset.mem_filter.mp hnS).2
        have htop : Metric.ediam (u n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hur n)
        rw [ciSup_pos hne, ← ENNReal.ofReal_rpow_of_nonneg (ha_nonneg n) ht0.le]
        dsimp only [a]
        rw [ENNReal.ofReal_toReal htop]
    _ ≤ ∑' n : ℕ, ⨆ (_ : (u n).Nonempty), Metric.ediam (u n) ^ t :=
        ENNReal.sum_le_tsum S

end LowerBound

private lemma le_dimH_evGroup {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ENNReal.ofReal s ≤ dimH (evGroup s : Set ℝ) := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨t, ht_dim, hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have ht_pos : 0 < (t : ℝ) := by
    have h0 : (0 : ℝ≥0∞) < (t : ℝ≥0∞) := lt_of_le_of_lt zero_le ht_dim
    exact_mod_cast (ENNReal.coe_pos.mp h0)
  have hts' : (t : ℝ) < s := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hts
    simpa [ENNReal.toReal_ofReal hs0.le] using this
  have ht_le : (t : ℝ≥0∞) ≤ dimH (evGroup s : Set ℝ) :=
    (le_dimH_of_hausdorffMeasure_ne_zero
      (hausdorffMeasure_evCantor_ne_zero hs0 hs1 ht_pos hts')).trans
      (dimH_mono (evCantor_subset_evGroup hs0 hs1))
  exact ht_dim.not_ge ht_le

/-! ### Section 6: Erdős–Volkmann Theorem -/

/--
For every $\alpha \in [0, 1]$, there exists an additive group in $\mathbb{R}$ with Hausdorff
dimension $\alpha$. This is proved in [ErVo66].
-/
theorem erdos_1154.variants.group {a : ℝ≥0∞} (ha : a ∈ Icc 0 1) :
    ∃ R : AddSubgroup ℝ, dimH (R : Set ℝ) = a := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · refine ⟨⊥, ?_⟩
    change dimH ({(0 : ℝ)} : Set ℝ) = 0
    exact dimH_singleton 0
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · refine ⟨⊤, ?_⟩
    rw [AddSubgroup.coe_top]
    exact Real.dimH_univ
  have ha_top : a ≠ ⊤ := ne_top_of_lt (ha1.trans ENNReal.one_lt_top)
  let s : ℝ := a.toReal
  have hs0 : 0 < s := ENNReal.toReal_pos ha0.ne' ha_top
  have hs1 : s < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top ha1
    simpa [s] using this
  refine ⟨evGroup s, le_antisymm ?_ ?_⟩
  · simpa [s, ENNReal.ofReal_toReal ha_top] using dimH_evGroup_le hs0 hs1
  · simpa [s, ENNReal.ofReal_toReal ha_top] using le_dimH_evGroup hs0 hs1

/-! ### Section 7: Dyadic Binary-Tree Net Content and Large Intersection Sets -/

section CHField

open scoped Classical

private structure Dyadic where
  level : ℤ
  idx : ℤ
deriving DecidableEq

private noncomputable def Dyadic.len (d : Dyadic) : ℝ :=
  (2 : ℝ) ^ (-d.level)

private noncomputable def Dyadic.left (d : Dyadic) : ℝ :=
  (d.idx : ℝ) * d.len

private noncomputable def Dyadic.right (d : Dyadic) : ℝ :=
  ((d.idx + 1 : ℤ) : ℝ) * d.len

private def Dyadic.Icc (d : Dyadic) : Set ℝ :=
  Set.Icc d.left d.right

private def Dyadic.Ico (d : Dyadic) : Set ℝ :=
  Set.Ico d.left d.right

private def Dyadic.Ioo (d : Dyadic) : Set ℝ :=
  Set.Ioo d.left d.right

private def Dyadic.leftChild (d : Dyadic) : Dyadic :=
  ⟨d.level + 1, 2 * d.idx⟩

private def Dyadic.rightChild (d : Dyadic) : Dyadic :=
  ⟨d.level + 1, 2 * d.idx + 1⟩

private def Dyadic.desc (d : Dyadic) : ℕ → Finset Dyadic
  | 0 => {d}
  | k + 1 => d.leftChild.desc k ∪ d.rightChild.desc k

private lemma Dyadic.len_pos (d : Dyadic) : 0 < d.len := by
  unfold Dyadic.len; positivity

private lemma Dyadic.right_eq_left_add_len (d : Dyadic) : d.right = d.left + d.len := by
  unfold Dyadic.right Dyadic.left; push_cast; ring

private lemma Dyadic.left_lt_right (d : Dyadic) : d.left < d.right := by
  rw [d.right_eq_left_add_len]; linarith [d.len_pos]

private lemma Dyadic.len_leftChild (d : Dyadic) : d.leftChild.len = d.len / 2 := by
  simp only [Dyadic.len, Dyadic.leftChild]
  rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]

private lemma Dyadic.len_rightChild (d : Dyadic) : d.rightChild.len = d.len / 2 := by
  simp only [Dyadic.len, Dyadic.rightChild]
  rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]

private lemma Dyadic.len_rpow_eq (d : Dyadic) (t : ℝ) :
    d.len ^ t = (2 : ℝ) ^ (-(d.level : ℝ) * t) := by
  simp only [Dyadic.len]
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  push_cast; rfl

private lemma Dyadic.mem_desc_iff (d e : Dyadic) (k : ℕ) :
    e ∈ d.desc k ↔
      e.level = d.level + (k : ℤ) ∧
      d.idx * (2 : ℤ) ^ k ≤ e.idx ∧ e.idx < (d.idx + 1) * (2 : ℤ) ^ k := by
  induction k generalizing d with
  | zero =>
    simp only [Dyadic.desc, Finset.mem_singleton, Nat.cast_zero, add_zero, pow_zero, mul_one]
    constructor
    · rintro rfl; exact ⟨rfl, le_rfl, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      cases d; cases e
      simp only [Dyadic.mk.injEq] at h1 h2 h3 ⊢
      exact ⟨h1, by omega⟩
  | succ k ih =>
    simp only [Dyadic.desc, Finset.mem_union, ih, Dyadic.leftChild, Dyadic.rightChild]
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ']
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · refine ⟨by push_cast; omega, ?_, ?_⟩
        · rw [hpow]; linarith
        · have h2k : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
          rw [hpow]; nlinarith
      · refine ⟨by push_cast; omega, ?_, ?_⟩
        · have h2k : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
          rw [hpow]; nlinarith
        · rw [hpow]; linarith
    · rintro ⟨h1, h2, h3⟩
      rw [hpow] at h2 h3
      by_cases hmid : e.idx < (2 * d.idx + 1) * (2 : ℤ) ^ k
      · left; exact ⟨by push_cast at h1; omega, by linarith, hmid⟩
      · right; exact ⟨by push_cast at h1; omega, by linarith, by linarith⟩

private lemma Dyadic.disjoint_desc_children (d : Dyadic) (k : ℕ) :
    Disjoint (d.leftChild.desc k) (d.rightChild.desc k) := by
  rw [Finset.disjoint_left]
  intro e heL heR
  rw [Dyadic.mem_desc_iff] at heL heR
  simp only [Dyadic.leftChild, Dyadic.rightChild] at heL heR
  linarith

private lemma Dyadic.card_desc (d : Dyadic) (k : ℕ) : (d.desc k).card = 2 ^ k := by
  induction k generalizing d with
  | zero => simp [Dyadic.desc]
  | succ k ih =>
    rw [Dyadic.desc, Finset.card_union_of_disjoint (d.disjoint_desc_children k), ih, ih]
    ring

private lemma Dyadic.desc_biUnion (d : Dyadic) (k₁ k₂ : ℕ) :
    (d.desc k₁).biUnion (fun e => e.desc k₂) = d.desc (k₁ + k₂) := by
  ext f
  simp only [Finset.mem_biUnion, Dyadic.mem_desc_iff]
  constructor
  · rintro ⟨e, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
    have hpow : (2 : ℤ) ^ (k₁ + k₂) = (2 : ℤ) ^ k₁ * (2 : ℤ) ^ k₂ := pow_add _ _ _
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ k₂ := by positivity
    refine ⟨by push_cast; omega, ?_, ?_⟩
    · rw [hpow]; nlinarith
    · rw [hpow]; nlinarith
  · rintro ⟨h1, h2, h3⟩
    have hpow : (2 : ℤ) ^ (k₁ + k₂) = (2 : ℤ) ^ k₁ * (2 : ℤ) ^ k₂ := pow_add _ _ _
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ k₂ := by positivity
    let q : ℤ := f.idx / (2 : ℤ) ^ k₂
    refine ⟨⟨d.level + k₁, q⟩, ⟨rfl, ?_, ?_⟩, ⟨by dsimp only; push_cast at h1; omega, ?_, ?_⟩⟩
    · rw [hpow] at h2
      have hmul : d.idx * (2 : ℤ) ^ k₁ * (2 : ℤ) ^ k₂ ≤ f.idx := by linarith
      exact (Int.le_ediv_iff_mul_le h2pos).mpr hmul
    · rw [hpow] at h3
      have hmul : f.idx < (d.idx + 1) * (2 : ℤ) ^ k₁ * (2 : ℤ) ^ k₂ := by linarith
      exact (Int.ediv_lt_iff_lt_mul h2pos).mpr hmul
    · exact Int.ediv_mul_le f.idx h2pos.ne'
    · have hmod := Int.emod_lt_of_pos f.idx h2pos
      have hdiv := Int.emod_def f.idx ((2 : ℤ) ^ k₂)
      linarith

private lemma Dyadic.len_eq_pow_mul_of_mem_desc {d e : Dyadic} {k : ℕ} (he : e ∈ d.desc k) :
    d.len = (2 : ℝ) ^ k * e.len := by
  have hl : e.level = d.level + (k : ℤ) := ((Dyadic.mem_desc_iff d e k).mp he).1
  simp only [Dyadic.len, hl]
  rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

private lemma Dyadic.Icc_subset_of_mem_desc {d e : Dyadic} {k : ℕ} (he : e ∈ d.desc k) :
    e.Icc ⊆ d.Icc := by
  have hlen := Dyadic.len_eq_pow_mul_of_mem_desc he
  rw [Dyadic.mem_desc_iff] at he
  rcases he with ⟨_, hlo, hhi⟩
  intro x ⟨hx1, hx2⟩
  have hloR : (d.idx : ℝ) * (2 : ℝ) ^ k ≤ (e.idx : ℝ) := by exact_mod_cast hlo
  have hhiR : ((e.idx + 1 : ℤ) : ℝ) ≤ ((d.idx + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k := by
    have : e.idx + 1 ≤ (d.idx + 1) * (2 : ℤ) ^ k := by omega
    exact_mod_cast this
  have helen : 0 < e.len := e.len_pos
  constructor
  · change d.left ≤ x
    unfold Dyadic.left at hx1 ⊢
    rw [hlen]; nlinarith
  · change x ≤ d.right
    unfold Dyadic.right at hx2 ⊢
    rw [hlen]; nlinarith

private lemma Dyadic.Ico_subset_of_mem_desc {d e : Dyadic} {k : ℕ} (he : e ∈ d.desc k) :
    e.Ico ⊆ d.Ico := by
  have hlen := Dyadic.len_eq_pow_mul_of_mem_desc he
  rw [Dyadic.mem_desc_iff] at he
  rcases he with ⟨_, hlo, hhi⟩
  intro x ⟨hx1, hx2⟩
  have hloR : (d.idx : ℝ) * (2 : ℝ) ^ k ≤ (e.idx : ℝ) := by exact_mod_cast hlo
  have hhiR : ((e.idx + 1 : ℤ) : ℝ) ≤ ((d.idx + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k := by
    have : e.idx + 1 ≤ (d.idx + 1) * (2 : ℤ) ^ k := by omega
    exact_mod_cast this
  have helen : 0 < e.len := e.len_pos
  constructor
  · change d.left ≤ x
    unfold Dyadic.left at hx1 ⊢
    rw [hlen]; nlinarith
  · change x < d.right
    unfold Dyadic.right at hx2 ⊢
    rw [hlen]; nlinarith

private lemma Dyadic.mem_desc_of_left_mem_Ico {d e : Dyadic} (hl : d.level ≤ e.level)
    (hmem : e.left ∈ d.Ico) : e ∈ d.desc (e.level - d.level).toNat := by
  set k : ℕ := (e.level - d.level).toNat
  have hk : (k : ℤ) = e.level - d.level := Int.toNat_of_nonneg (by omega)
  have hlen : d.len = (2 : ℝ) ^ k * e.len := by
    simp only [Dyadic.len]
    rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  rw [Dyadic.mem_desc_iff]
  have hpos : 0 < e.len := e.len_pos
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : d.left ≤ e.left := hmem.1
    unfold Dyadic.left at h1
    rw [hlen] at h1
    have hR : (d.idx : ℝ) * (2 : ℝ) ^ k ≤ (e.idx : ℝ) := by nlinarith
    exact_mod_cast hR
  · have h2 : e.left < d.right := hmem.2
    unfold Dyadic.left Dyadic.right at h2
    rw [hlen] at h2
    have hR : (e.idx : ℝ) < ((d.idx + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k := by nlinarith
    exact_mod_cast hR

private lemma Dyadic.disjoint_Ico_of_same_level {d₁ d₂ : Dyadic}
    (hl : d₁.level = d₂.level) (hne : d₁ ≠ d₂) : Disjoint d₁.Ico d₂.Ico := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hidx : d₁.idx ≠ d₂.idx := by
    intro h; apply hne; cases d₁; cases d₂; simp_all
  have hlen : d₁.len = d₂.len := by simp [Dyadic.len, hl]
  have hpos : 0 < d₁.len := d₁.len_pos
  rcases lt_or_gt_of_ne hidx with hlt | hgt
  · have h1R : ((d₁.idx + 1 : ℤ) : ℝ) ≤ (d₂.idx : ℝ) := by exact_mod_cast (by omega : d₁.idx + 1 ≤ d₂.idx)
    have hx1' : x < ((d₁.idx + 1 : ℤ) : ℝ) * d₁.len := hx1.2
    have hx2' : (d₂.idx : ℝ) * d₁.len ≤ x := by simpa [Dyadic.left, hlen] using hx2.1
    nlinarith
  · have h1R : ((d₂.idx + 1 : ℤ) : ℝ) ≤ (d₁.idx : ℝ) := by exact_mod_cast (by omega : d₂.idx + 1 ≤ d₁.idx)
    have hx2' : x < ((d₂.idx + 1 : ℤ) : ℝ) * d₁.len := by simpa [Dyadic.right, hlen] using hx2.2
    have hx1' : (d₁.idx : ℝ) * d₁.len ≤ x := hx1.1
    nlinarith

private lemma Dyadic.disjoint_Ioo_of_same_level {d₁ d₂ : Dyadic}
    (hl : d₁.level = d₂.level) (hne : d₁ ≠ d₂) : Disjoint d₁.Ioo d₂.Ioo :=
  (Dyadic.disjoint_Ico_of_same_level hl hne).mono Set.Ioo_subset_Ico_self Set.Ioo_subset_Ico_self

private lemma Dyadic.level_le_of_Ico_subset {d e : Dyadic} (h : e.Ico ⊆ d.Ico) :
    d.level ≤ e.level := by
  by_contra hgt
  push Not at hgt
  have h1 : e.len ≤ d.len := by
    have hleft : d.left ≤ e.left := (h ⟨le_rfl, e.left_lt_right⟩).1
    have hright : e.right ≤ d.right := by
      by_contra hlt
      push Not at hlt
      have hmid : (max e.left d.right + e.right) / 2 ∈ e.Ico := by
        constructor
        · linarith [e.left_lt_right, le_max_left e.left d.right]
        · linarith [e.left_lt_right, max_lt e.left_lt_right hlt]
      have hmem := (h hmid).2
      linarith [le_max_right e.left d.right]
    linarith [d.right_eq_left_add_len, e.right_eq_left_add_len]
  have h2 : d.len < e.len := by
    unfold Dyadic.len
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  linarith

private lemma exists_zpow_two_bracket {x : ℝ} (hx : 0 < x) :
    ∃ m : ℤ, (2 : ℝ) ^ (-m) ≤ x ∧ x < 2 * (2 : ℝ) ^ (-m) := by
  by_cases hx1 : 1 ≤ x
  · have hex : ∃ n : ℕ, x < (2 : ℝ) ^ n := by
      have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact (htend.eventually (eventually_gt_atTop x)).exists
    let n : ℕ := Nat.find hex
    have hn_gt : x < (2 : ℝ) ^ n := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      rw [this, pow_zero] at hn_gt; linarith
    have hn_le : (2 : ℝ) ^ (n - 1) ≤ x := not_lt.mp (Nat.find_min hex (by omega))
    refine ⟨-((n - 1 : ℕ) : ℤ), ?_, ?_⟩
    · simpa [neg_neg, zpow_natCast] using hn_le
    · simp only [neg_neg, zpow_natCast]
      have : 2 * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      linarith
  · push Not at hx1
    have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n ≤ x := by
      have htend : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hx)).exists
      exact ⟨n, hn.le⟩
    let n : ℕ := Nat.find hex
    have hn_le : (2 : ℝ)⁻¹ ^ n ≤ x := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      rw [this, pow_zero] at hn_le; linarith
    have hn_gt : x < (2 : ℝ)⁻¹ ^ (n - 1) := not_le.mp (Nat.find_min hex (by omega))
    refine ⟨(n : ℤ), ?_, ?_⟩
    · simpa [zpow_neg, zpow_natCast, inv_pow] using hn_le
    · simp only [zpow_neg, zpow_natCast]
      have : 2 * ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (n - 1))⁻¹ := by
        have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        rw [hpow]; field_simp
      rw [this]; simpa [inv_pow] using hn_gt

private lemma exists_dyadic_subset_Ioo {a b : ℝ} (hab : a < b) :
    ∃ W : Dyadic, W.Icc ⊆ Set.Ioo a b ∧ (b - a) / 8 < W.len ∧ W.len ≤ (b - a) / 4 := by
  obtain ⟨m, hm_le, hm_gt⟩ := exists_zpow_two_bracket (show 0 < (b - a) / 4 by linarith)
  let j : ℤ := ⌊a / (2 : ℝ) ^ (-m)⌋ + 1
  let W : Dyadic := ⟨m, j⟩
  have hlen : W.len = (2 : ℝ) ^ (-m) := rfl
  have hpos : 0 < W.len := W.len_pos
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x ⟨hx1, hx2⟩
    have hleft_gt : a < W.left := by
      have hfloor : a / W.len < (j : ℝ) := by
        simp only [j, hlen]; push_cast; exact Int.lt_floor_add_one _
      have := (div_lt_iff₀ hpos).mp hfloor
      simpa [Dyadic.left] using this
    have hleft_le : W.left ≤ a + W.len := by
      have hfloor : ((⌊a / W.len⌋ : ℤ) : ℝ) ≤ a / W.len := Int.floor_le _
      have hmul : ((⌊a / W.len⌋ : ℤ) : ℝ) * W.len ≤ a := (le_div_iff₀ hpos).mp hfloor
      have hj : W.left = ((⌊a / W.len⌋ : ℤ) : ℝ) * W.len + W.len := by
        simp only [Dyadic.left, W, j, hlen]; push_cast; ring
      linarith
    have hright_lt : W.right < b := by
      rw [W.right_eq_left_add_len]
      linarith [hm_le, hlen]
    exact ⟨lt_of_lt_of_le hleft_gt hx1, lt_of_le_of_lt hx2 hright_lt⟩
  · rw [hlen]; linarith
  · rw [hlen]; exact hm_le

/-! #### Binary-tree min-cut (`treeVal`) and optimal flow (`treeFlow`) -/

private noncomputable def treeVal (t : ℝ) (A : Finset Dyadic) : Dyadic → ℕ → ℝ
  | d, 0 => if d ∈ A then d.len ^ t else 0
  | d, k + 1 => min (d.len ^ t) (treeVal t A d.leftChild k + treeVal t A d.rightChild k)

private lemma treeVal_nonneg (t : ℝ) (A : Finset Dyadic) (d : Dyadic) (k : ℕ) :
    0 ≤ treeVal t A d k := by
  induction k generalizing d with
  | zero =>
    unfold treeVal; split_ifs
    · exact Real.rpow_nonneg d.len_pos.le t
    · exact le_rfl
  | succ k ih =>
    unfold treeVal
    exact le_min (Real.rpow_nonneg d.len_pos.le t) (add_nonneg (ih _) (ih _))

private lemma treeVal_le_len_rpow (t : ℝ) (A : Finset Dyadic) (d : Dyadic) (k : ℕ) :
    treeVal t A d k ≤ d.len ^ t := by
  cases k with
  | zero =>
    unfold treeVal; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg d.len_pos.le t
  | succ k => exact min_le_left _ _

private lemma treeVal_congr {t : ℝ} {A B : Finset Dyadic} {d : Dyadic} {k : ℕ}
    (h : ∀ e ∈ d.desc k, e ∈ A ↔ e ∈ B) :
    treeVal t A d k = treeVal t B d k := by
  induction k generalizing d with
  | zero =>
    have hd : d ∈ A ↔ d ∈ B := h d (by simp [Dyadic.desc])
    simp [treeVal, hd]
  | succ k ih =>
    simp only [treeVal]
    have hL := ih (d := d.leftChild) fun e he => h e (by simp [Dyadic.desc, he])
    have hR := ih (d := d.rightChild) fun e he => h e (by simp [Dyadic.desc, he])
    rw [hL, hR]

private lemma treeVal_empty (t : ℝ) (d : Dyadic) (k : ℕ) : treeVal t ∅ d k = 0 := by
  induction k generalizing d with
  | zero => simp [treeVal]
  | succ k ih =>
    simp only [treeVal, ih, add_zero]
    exact min_eq_right (Real.rpow_nonneg d.len_pos.le t)

private lemma treeVal_desc_self {t : ℝ} (ht1 : t ≤ 1) (d : Dyadic) (k : ℕ) :
    treeVal t (d.desc k) d k = d.len ^ t := by
  induction k generalizing d with
  | zero => simp [treeVal, Dyadic.desc]
  | succ k ih =>
    simp only [treeVal]
    have hL : treeVal t (d.desc (k + 1)) d.leftChild k = d.leftChild.len ^ t := by
      rw [treeVal_congr (B := d.leftChild.desc k) fun e he => by simp [Dyadic.desc, he]]
      exact ih d.leftChild
    have hR : treeVal t (d.desc (k + 1)) d.rightChild k = d.rightChild.len ^ t := by
      rw [treeVal_congr (B := d.rightChild.desc k) fun e he => by simp [Dyadic.desc, he]]
      exact ih d.rightChild
    rw [hL, hR, d.len_leftChild, d.len_rightChild]
    refine min_eq_left ?_
    have hpow : (d.len / 2) ^ t = d.len ^ t * (2 : ℝ) ^ (-t) := by
      rw [div_eq_mul_inv, Real.mul_rpow d.len_pos.le (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    have h2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-t) := by
      have h1 : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-t) := by
        rw [← Real.rpow_neg_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith
    have hdt : 0 ≤ d.len ^ t := Real.rpow_nonneg d.len_pos.le t
    nlinarith

private lemma treeVal_refine {t : ℝ} (ht1 : t ≤ 1) (A : Finset Dyadic) (d : Dyadic) (k₁ k₂ : ℕ) :
    treeVal t (A.biUnion fun e => e.desc k₂) d (k₁ + k₂) = treeVal t A d k₁ := by
  induction k₁ generalizing d with
  | zero =>
    simp only [zero_add]
    by_cases hd : d ∈ A
    · have hcongr : ∀ f ∈ d.desc k₂, f ∈ A.biUnion (fun e => e.desc k₂) ↔ f ∈ d.desc k₂ :=
        fun f hf => ⟨fun _ => hf, fun h => Finset.mem_biUnion.mpr ⟨d, hd, h⟩⟩
      rw [treeVal_congr hcongr, treeVal_desc_self ht1]
      simp [treeVal, hd]
    · have hcongr : ∀ f ∈ d.desc k₂,
          f ∈ A.biUnion (fun e => e.desc k₂) ↔ f ∈ (∅ : Finset Dyadic) := by
        intro f hf
        simp only [Finset.notMem_empty, iff_false, Finset.mem_biUnion, not_exists, not_and]
        intro e heA hfe
        rw [Dyadic.mem_desc_iff] at hf hfe
        have hlevel : e.level = d.level := by omega
        have h2pos : (0 : ℤ) < (2 : ℤ) ^ k₂ := by positivity
        have hidx : e.idx = d.idx := by nlinarith
        have hed : e = d := by cases e; cases d; simp_all
        exact hd (hed ▸ heA)
      rw [treeVal_congr hcongr, treeVal_empty]
      simp [treeVal, hd]
  | succ k₁ ih =>
    have heq : k₁ + 1 + k₂ = k₁ + k₂ + 1 := by omega
    rw [heq]
    simp only [treeVal]
    rw [ih d.leftChild, ih d.rightChild]

private lemma sum_le_treeVal {t : ℝ} {A : Finset Dyadic} {d : Dyadic} {k : ℕ}
    {w : Dyadic → ℝ}
    (hsupp : ∀ e ∈ d.desc k, e ∉ A → w e = 0)
    (hcap : ∀ j ≤ k, ∀ u ∈ d.desc j, ∑ f ∈ u.desc (k - j), w f ≤ u.len ^ t) :
    ∑ f ∈ d.desc k, w f ≤ treeVal t A d k := by
  induction k generalizing d with
  | zero =>
    simp only [Dyadic.desc, Finset.sum_singleton, treeVal]
    split_ifs with hd
    · simpa [Dyadic.desc] using hcap 0 le_rfl d (by simp [Dyadic.desc])
    · rw [hsupp d (by simp [Dyadic.desc]) hd]
  | succ k ih =>
    rw [Dyadic.desc, Finset.sum_union (d.disjoint_desc_children k)]
    simp only [treeVal]
    refine le_min ?_ ?_
    · have h0 := hcap 0 (Nat.zero_le _) d (by simp [Dyadic.desc])
      simpa [Dyadic.desc, Finset.sum_union (d.disjoint_desc_children k)] using h0
    · refine add_le_add ?_ ?_
      · refine ih (fun e he => hsupp e (by simp [Dyadic.desc, he])) (fun j hj u hu => ?_)
        have hu' : u ∈ d.desc (j + 1) := Finset.mem_union_left _ hu
        have := hcap (j + 1) (by omega) u hu'
        simpa [show k + 1 - (j + 1) = k - j by omega] using this
      · refine ih (fun e he => hsupp e (by simp [Dyadic.desc, he])) (fun j hj u hu => ?_)
        have hu' : u ∈ d.desc (j + 1) := Finset.mem_union_right _ hu
        have := hcap (j + 1) (by omega) u hu'
        simpa [show k + 1 - (j + 1) = k - j by omega] using this

private noncomputable def treeFlow (t : ℝ) (A : Finset Dyadic) :
    Dyadic → ℕ → ℝ → Dyadic → ℝ
  | d, 0, mass, f => if f = d then mass else 0
  | d, k + 1, mass, f =>
      let vL := treeVal t A d.leftChild k
      let vR := treeVal t A d.rightChild k
      let mL := if vL + vR = 0 then 0 else mass * (vL / (vL + vR))
      let mR := if vL + vR = 0 then 0 else mass * (vR / (vL + vR))
      if f ∈ d.leftChild.desc k then treeFlow t A d.leftChild k mL f
      else if f ∈ d.rightChild.desc k then treeFlow t A d.rightChild k mR f
      else 0

private lemma treeFlow_nonneg (t : ℝ) (A : Finset Dyadic) (d : Dyadic) (k : ℕ)
    {mass : ℝ} (hm : 0 ≤ mass) (f : Dyadic) :
    0 ≤ treeFlow t A d k mass f := by
  induction k generalizing d mass with
  | zero =>
    unfold treeFlow; split_ifs <;> linarith
  | succ k ih =>
    unfold treeFlow; dsimp only
    have hvL : 0 ≤ treeVal t A d.leftChild k := treeVal_nonneg t A _ k
    have hvR : 0 ≤ treeVal t A d.rightChild k := treeVal_nonneg t A _ k
    by_cases hL : f ∈ d.leftChild.desc k
    · simp only [hL, ↓reduceIte]
      refine ih _ ?_; split_ifs <;> positivity
    · simp only [hL, ↓reduceIte]
      by_cases hR : f ∈ d.rightChild.desc k
      · simp only [hR, ↓reduceIte]
        refine ih _ ?_; split_ifs <;> positivity
      · simp only [hR, ↓reduceIte, le_rfl]

private lemma treeFlow_eq_zero_of_not_mem_desc (t : ℝ) (A : Finset Dyadic) (d : Dyadic) (k : ℕ)
    (mass : ℝ) {f : Dyadic} (hf : f ∉ d.desc k) :
    treeFlow t A d k mass f = 0 := by
  cases k with
  | zero =>
    simp only [Dyadic.desc, Finset.mem_singleton] at hf
    simp [treeFlow, hf]
  | succ k =>
    simp only [Dyadic.desc, Finset.mem_union, not_or] at hf
    simp [treeFlow, hf.1, hf.2]

private lemma treeFlow_eq_zero_of_not_mem_A (t : ℝ) (A : Finset Dyadic) (d : Dyadic) (k : ℕ)
    {mass : ℝ} (hm0 : 0 ≤ mass) (hm : mass ≤ treeVal t A d k) {f : Dyadic} (hf : f ∉ A) :
    treeFlow t A d k mass f = 0 := by
  induction k generalizing d mass with
  | zero =>
    unfold treeFlow; split_ifs with hfd
    · subst hfd; simp only [treeVal, hf, ↓reduceIte] at hm; linarith
    · rfl
  | succ k ih =>
    unfold treeFlow; dsimp only
    have hvL : 0 ≤ treeVal t A d.leftChild k := treeVal_nonneg t A _ k
    have hvR : 0 ≤ treeVal t A d.rightChild k := treeVal_nonneg t A _ k
    have hm_sum : mass ≤ treeVal t A d.leftChild k + treeVal t A d.rightChild k :=
      hm.trans (min_le_right _ _)
    by_cases hL : f ∈ d.leftChild.desc k
    · simp only [hL, ↓reduceIte]
      refine ih d.leftChild ?_ ?_
      · split_ifs <;> positivity
      · split_ifs with h0
        · exact hvL
        · have hpos : 0 < treeVal t A d.leftChild k + treeVal t A d.rightChild k :=
            lt_of_le_of_ne (add_nonneg hvL hvR) (Ne.symm h0)
          rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
    · simp only [hL, ↓reduceIte]
      by_cases hR : f ∈ d.rightChild.desc k
      · simp only [hR, ↓reduceIte]
        refine ih d.rightChild ?_ ?_
        · split_ifs <;> positivity
        · split_ifs with h0
          · exact hvR
          · have hpos : 0 < treeVal t A d.leftChild k + treeVal t A d.rightChild k :=
              lt_of_le_of_ne (add_nonneg hvL hvR) (Ne.symm h0)
            rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
      · simp only [hR, ↓reduceIte]

private lemma sum_treeFlow (t : ℝ) (A : Finset Dyadic) (d : Dyadic) (k : ℕ)
    {mass : ℝ} (hm0 : 0 ≤ mass) (hm : mass ≤ treeVal t A d k) :
    ∑ f ∈ d.desc k, treeFlow t A d k mass f = mass := by
  induction k generalizing d mass with
  | zero => simp [Dyadic.desc, treeFlow]
  | succ k ih =>
    rw [Dyadic.desc, Finset.sum_union (d.disjoint_desc_children k)]
    have hdisj := d.disjoint_desc_children k
    have hvL : 0 ≤ treeVal t A d.leftChild k := treeVal_nonneg t A _ k
    have hvR : 0 ≤ treeVal t A d.rightChild k := treeVal_nonneg t A _ k
    have hm_sum : mass ≤ treeVal t A d.leftChild k + treeVal t A d.rightChild k :=
      hm.trans (min_le_right _ _)
    set vL := treeVal t A d.leftChild k
    set vR := treeVal t A d.rightChild k
    set mL := if vL + vR = 0 then 0 else mass * (vL / (vL + vR))
    set mR := if vL + vR = 0 then 0 else mass * (vR / (vL + vR))
    have hsumL : ∑ f ∈ d.leftChild.desc k, treeFlow t A d (k + 1) mass f = mL := by
      have hcongr : ∑ f ∈ d.leftChild.desc k, treeFlow t A d (k + 1) mass f =
          ∑ f ∈ d.leftChild.desc k, treeFlow t A d.leftChild k mL f :=
        Finset.sum_congr rfl fun f hf => by simp [treeFlow, hf, vL, vR, mL]
      rw [hcongr]
      refine ih d.leftChild ?_ ?_
      · simp only [mL]; split_ifs <;> positivity
      · simp only [mL]; split_ifs with h0
        · exact hvL
        · have hpos : 0 < vL + vR := lt_of_le_of_ne (add_nonneg hvL hvR) (Ne.symm h0)
          rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
    have hsumR : ∑ f ∈ d.rightChild.desc k, treeFlow t A d (k + 1) mass f = mR := by
      have hcongr : ∑ f ∈ d.rightChild.desc k, treeFlow t A d (k + 1) mass f =
          ∑ f ∈ d.rightChild.desc k, treeFlow t A d.rightChild k mR f :=
        Finset.sum_congr rfl fun f hf => by
          have hnotL : f ∉ d.leftChild.desc k := Finset.disjoint_right.mp hdisj hf
          simp [treeFlow, hnotL, hf, vL, vR, mR]
      rw [hcongr]
      refine ih d.rightChild ?_ ?_
      · simp only [mR]; split_ifs <;> positivity
      · simp only [mR]; split_ifs with h0
        · exact hvR
        · have hpos : 0 < vL + vR := lt_of_le_of_ne (add_nonneg hvL hvR) (Ne.symm h0)
          rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
    rw [hsumL, hsumR]
    simp only [mL, mR]
    split_ifs with h0
    · linarith
    · field_simp

private lemma sum_treeFlow_desc_le (t : ℝ) (A : Finset Dyadic) (d : Dyadic) (k : ℕ)
    {mass : ℝ} (hm0 : 0 ≤ mass) (hm : mass ≤ treeVal t A d k) :
    ∀ j ≤ k, ∀ u ∈ d.desc j,
      ∑ f ∈ u.desc (k - j), treeFlow t A d k mass f ≤ u.len ^ t := by
  induction k generalizing d mass with
  | zero =>
    intro j hj u hu
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Dyadic.desc, Finset.mem_singleton] at hu
    subst hu
    simp only [Nat.sub_zero, Dyadic.desc, Finset.sum_singleton, treeFlow, ↓reduceIte]
    exact hm.trans (treeVal_le_len_rpow t A u 0)
  | succ k ih =>
    intro j hj u hu
    cases j with
    | zero =>
      simp only [Dyadic.desc, Finset.mem_singleton] at hu
      subst hu
      simp only [Nat.sub_zero]
      rw [sum_treeFlow t A u (k + 1) hm0 hm]
      exact hm.trans (treeVal_le_len_rpow t A u (k + 1))
    | succ j =>
      have hdisj := d.disjoint_desc_children k
      have hvL : 0 ≤ treeVal t A d.leftChild k := treeVal_nonneg t A _ k
      have hvR : 0 ≤ treeVal t A d.rightChild k := treeVal_nonneg t A _ k
      have hm_sum : mass ≤ treeVal t A d.leftChild k + treeVal t A d.rightChild k :=
        hm.trans (min_le_right _ _)
      set vL := treeVal t A d.leftChild k
      set vR := treeVal t A d.rightChild k
      set mL := if vL + vR = 0 then 0 else mass * (vL / (vL + vR))
      set mR := if vL + vR = 0 then 0 else mass * (vR / (vL + vR))
      simp only [Dyadic.desc, Finset.mem_union] at hu
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub]
      rcases hu with huL | huR
      · have hcongr : ∑ f ∈ u.desc (k - j), treeFlow t A d (k + 1) mass f =
            ∑ f ∈ u.desc (k - j), treeFlow t A d.leftChild k mL f := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have hfL : f ∈ d.leftChild.desc k := by
            have : j + (k - j) = k := by omega
            rw [← this, ← d.leftChild.desc_biUnion j (k - j)]
            exact Finset.mem_biUnion.mpr ⟨u, huL, hf⟩
          simp [treeFlow, hfL, vL, vR, mL]
        rw [hcongr]
        refine ih d.leftChild ?_ ?_ j (by omega) u huL
        · simp only [mL]; split_ifs <;> positivity
        · simp only [mL]; split_ifs with h0
          · exact hvL
          · have hpos : 0 < vL + vR := lt_of_le_of_ne (add_nonneg hvL hvR) (Ne.symm h0)
            rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
      · have hcongr : ∑ f ∈ u.desc (k - j), treeFlow t A d (k + 1) mass f =
            ∑ f ∈ u.desc (k - j), treeFlow t A d.rightChild k mR f := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have hfR : f ∈ d.rightChild.desc k := by
            have : j + (k - j) = k := by omega
            rw [← this, ← d.rightChild.desc_biUnion j (k - j)]
            exact Finset.mem_biUnion.mpr ⟨u, huR, hf⟩
          have hfnotL : f ∉ d.leftChild.desc k := Finset.disjoint_right.mp hdisj hfR
          simp [treeFlow, hfnotL, hfR, vL, vR, mR]
        rw [hcongr]
        refine ih d.rightChild ?_ ?_ j (by omega) u huR
        · simp only [mR]; split_ifs <;> positivity
        · simp only [mR]; split_ifs with h0
          · exact hvR
          · have hpos : 0 < vL + vR := lt_of_le_of_ne (add_nonneg hvL hvR) (Ne.symm h0)
            rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith

/-! #### Net density and Gap-Filling Self-Improvement -/

private def HasNetDensity (t c : ℝ) (U : Set ℝ) : Prop :=
  ∀ d : Dyadic, ∃ k : ℕ, ∃ A : Finset Dyadic,
    A ⊆ d.desc k ∧ (∀ e ∈ A, e.Icc ⊆ U) ∧ c * d.len ^ t ≤ treeVal t A d k

private lemma hasNetDensity_step_ge_one {t c : ℝ} (ht1 : t ≤ 1) {U : Set ℝ}
    (hU : HasNetDensity t c U) (d : Dyadic) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A : Finset Dyadic,
      A ⊆ d.desc k ∧ (∀ e ∈ A, e.Icc ⊆ U) ∧ c * d.len ^ t ≤ treeVal t A d k := by
  obtain ⟨k, A, hAsub, hAU, hval⟩ := hU d
  refine ⟨k + 1, by omega, A.biUnion (fun e => e.desc 1), ?_, ?_, ?_⟩
  · intro f hf
    rw [← d.desc_biUnion k 1]
    obtain ⟨e, heA, hfe⟩ := Finset.mem_biUnion.mp hf
    exact Finset.mem_biUnion.mpr ⟨e, hAsub heA, hfe⟩
  · intro f hf
    obtain ⟨e, heA, hfe⟩ := Finset.mem_biUnion.mp hf
    exact (Dyadic.Icc_subset_of_mem_desc hfe).trans (hAU e heA)
  · rwa [treeVal_refine ht1]

private lemma treeVal_gap_fill {t c : ℝ} (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {A₁ A' : Finset Dyadic} {d : Dyadic} {k₁ k₂ : ℕ}
    (hbase : ∀ u ∈ d.desc k₁,
      (1 - c) * treeVal t A₁ u 0 + c * u.len ^ t ≤ treeVal t A' u k₂) :
    (1 - c) * treeVal t A₁ d k₁ + c * d.len ^ t ≤ treeVal t A' d (k₁ + k₂) := by
  induction k₁ generalizing d with
  | zero =>
    simpa only [zero_add] using hbase d (by simp [Dyadic.desc])
  | succ k₁ ih =>
    have heq : k₁ + 1 + k₂ = k₁ + k₂ + 1 := by omega
    rw [heq]
    simp only [treeVal]
    refine le_min ?_ ?_
    · have hle : treeVal t A₁ d (k₁ + 1) ≤ d.len ^ t := treeVal_le_len_rpow t A₁ d (k₁ + 1)
      have : (1 - c) * treeVal t A₁ d (k₁ + 1) ≤ (1 - c) * d.len ^ t :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      simp only [treeVal] at this
      linarith
    · have ihL := ih (d := d.leftChild) fun u hu => hbase u (by simp [Dyadic.desc, hu])
      have ihR := ih (d := d.rightChild) fun u hu => hbase u (by simp [Dyadic.desc, hu])
      have hsub : d.len ^ t ≤ d.leftChild.len ^ t + d.rightChild.len ^ t := by
        rw [d.len_leftChild, d.len_rightChild]
        have hpow : (d.len / 2) ^ t = d.len ^ t * (2 : ℝ) ^ (-t) := by
          rw [div_eq_mul_inv, Real.mul_rpow d.len_pos.le (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        have h2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-t) := by
          have h1 : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-t) := by
            rw [← Real.rpow_neg_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          linarith
        have hdt : 0 ≤ d.len ^ t := Real.rpow_nonneg d.len_pos.le t
        nlinarith
      have hmin : min (d.len ^ t) (treeVal t A₁ d.leftChild k₁ + treeVal t A₁ d.rightChild k₁) ≤
          treeVal t A₁ d.leftChild k₁ + treeVal t A₁ d.rightChild k₁ := min_le_right _ _
      have h1c : 0 ≤ 1 - c := by linarith
      nlinarith

private lemma hasNetDensity_self_improve_pow {t c : ℝ} (ht1 : t ≤ 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    {U : Set ℝ} (hU : HasNetDensity t c U) (n : ℕ) :
    HasNetDensity t (1 - (1 - c) ^ n) U := by
  induction n with
  | zero =>
    intro d
    refine ⟨0, ∅, Finset.empty_subset _, by simp, ?_⟩
    simp [treeVal]
  | succ n ih =>
    intro d
    obtain ⟨k₁, A₁, hA₁sub, hA₁U, hA₁val⟩ := ih d
    let gaps : Finset Dyadic := d.desc k₁ \ A₁
    have hgap_ex : ∀ g : Dyadic, ∃ kg Ag, Ag ⊆ g.desc kg ∧ (∀ e ∈ Ag, e.Icc ⊆ U) ∧
        c * g.len ^ t ≤ treeVal t Ag g kg := fun g => hU g
    choose kg Ag hAg_sub hAg_U hAg_val using hgap_ex
    let k₂ : ℕ := gaps.sup kg
    let A_old : Finset Dyadic := A₁.biUnion (fun e => e.desc k₂)
    let A_new : Finset Dyadic :=
      gaps.biUnion (fun g => (Ag g).biUnion (fun e => e.desc (k₂ - kg g)))
    let A' : Finset Dyadic := A_old ∪ A_new
    refine ⟨k₁ + k₂, A', ?_, ?_, ?_⟩
    · intro f hf
      rw [← d.desc_biUnion k₁ k₂]
      rcases Finset.mem_union.mp hf with h1 | h2
      · obtain ⟨e, heA₁, hfe⟩ := Finset.mem_biUnion.mp h1
        exact Finset.mem_biUnion.mpr ⟨e, hA₁sub heA₁, hfe⟩
      · obtain ⟨g, hg, hf2⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨e, heAg, hfe⟩ := Finset.mem_biUnion.mp hf2
        have hkg : kg g ≤ k₂ := Finset.le_sup hg
        have hfg : f ∈ g.desc k₂ := by
          have heq : kg g + (k₂ - kg g) = k₂ := by omega
          rw [← heq, ← g.desc_biUnion]
          exact Finset.mem_biUnion.mpr ⟨e, hAg_sub g heAg, hfe⟩
        exact Finset.mem_biUnion.mpr ⟨g, (Finset.mem_sdiff.mp hg).1, hfg⟩
    · intro f hf
      rcases Finset.mem_union.mp hf with h1 | h2
      · obtain ⟨e, heA₁, hfe⟩ := Finset.mem_biUnion.mp h1
        exact (Dyadic.Icc_subset_of_mem_desc hfe).trans (hA₁U e heA₁)
      · obtain ⟨g, _, hf2⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨e, heAg, hfe⟩ := Finset.mem_biUnion.mp hf2
        exact (Dyadic.Icc_subset_of_mem_desc hfe).trans (hAg_U g e heAg)
    · have hbase : ∀ u ∈ d.desc k₁,
          (1 - c) * treeVal t A₁ u 0 + c * u.len ^ t ≤ treeVal t A' u k₂ := by
        intro u hu
        by_cases huA : u ∈ A₁
        · have hcongr : ∀ f ∈ u.desc k₂, f ∈ A' ↔ f ∈ u.desc k₂ := fun f hf =>
            ⟨fun _ => hf, fun h => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, huA, h⟩)⟩
          rw [treeVal_congr hcongr, treeVal_desc_self ht1]
          simp only [treeVal, huA, ↓reduceIte]
          ring_nf; exact le_rfl
        · have hugap : u ∈ gaps := Finset.mem_sdiff.mpr ⟨hu, huA⟩
          have hku : kg u ≤ k₂ := Finset.le_sup hugap
          let Bu : Finset Dyadic := (Ag u).biUnion (fun e => e.desc (k₂ - kg u))
          have hcongr : ∀ f ∈ u.desc k₂, f ∈ A' ↔ f ∈ Bu := by
            intro f hf
            constructor
            · intro hfA'
              rcases Finset.mem_union.mp hfA' with h1 | h2
              · obtain ⟨e, heA₁, hfe⟩ := Finset.mem_biUnion.mp h1
                have heu : e = u := by
                  have hfe_lvl := (Dyadic.mem_desc_iff _ _ _).mp hfe
                  have hfu_lvl := (Dyadic.mem_desc_iff _ _ _).mp hf
                  have h2pos : (0 : ℤ) < (2 : ℤ) ^ k₂ := by positivity
                  cases e; cases u; simp_all; nlinarith
                exact absurd (heu ▸ heA₁) huA
              · obtain ⟨g, hg, hf2⟩ := Finset.mem_biUnion.mp h2
                obtain ⟨e, heAg, hfe⟩ := Finset.mem_biUnion.mp hf2
                have hkg : kg g ≤ k₂ := Finset.le_sup hg
                have hfg : f ∈ g.desc k₂ := by
                  have heq : kg g + (k₂ - kg g) = k₂ := by omega
                  rw [← heq, ← g.desc_biUnion]
                  exact Finset.mem_biUnion.mpr ⟨e, hAg_sub g heAg, hfe⟩
                have hgu : g = u := by
                  have h1 := (Dyadic.mem_desc_iff _ _ _).mp hfg
                  have h2 := (Dyadic.mem_desc_iff _ _ _).mp hf
                  have h2pos : (0 : ℤ) < (2 : ℤ) ^ k₂ := by positivity
                  cases g; cases u; simp_all; nlinarith
                subst hgu
                exact Finset.mem_biUnion.mpr ⟨e, heAg, hfe⟩
            · intro hfBu
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hugap, hfBu⟩)
          rw [treeVal_congr hcongr]
          have heq : kg u + (k₂ - kg u) = k₂ := by omega
          rw [← heq, treeVal_refine ht1]
          simp only [treeVal, huA, ↓reduceIte, mul_zero, zero_add]
          exact hAg_val u
      have hfill := treeVal_gap_fill ht1 hc0.le hc1 hbase
      have h1c : 0 ≤ 1 - c := by linarith
      calc (1 - (1 - c) ^ (n + 1)) * d.len ^ t
          = (1 - c) * ((1 - (1 - c) ^ n) * d.len ^ t) + c * d.len ^ t := by ring
        _ ≤ (1 - c) * treeVal t A₁ d k₁ + c * d.len ^ t := by
            linarith [mul_le_mul_of_nonneg_left hA₁val h1c]
        _ ≤ treeVal t A' d (k₁ + k₂) := hfill

private lemma hasNetDensity_of_pos {t c : ℝ} (ht1 : t ≤ 1) (hc0 : 0 < c)
    {U : Set ℝ} (hU : HasNetDensity t c U) {ε : ℝ} (hε : 0 < ε) :
    HasNetDensity t (1 - ε) U := by
  let c' : ℝ := min c 1
  have hc'0 : 0 < c' := lt_min hc0 zero_lt_one
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hU' : HasNetDensity t c' U := fun d => by
    obtain ⟨k, A, h1, h2, h3⟩ := hU d
    exact ⟨k, A, h1, h2, (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg d.len_pos.le t)).trans h3⟩
  have htend : Tendsto (fun n : ℕ => (1 - c') ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  intro d
  obtain ⟨k, A, h1, h2, h3⟩ := hasNetDensity_self_improve_pow ht1 hc'0 hc'1 hU' n d
  refine ⟨k, A, h1, h2, le_trans ?_ h3⟩
  have hdt : 0 ≤ d.len ^ t := Real.rpow_nonneg d.len_pos.le t
  nlinarith

/-! ### Section 8: The `G_δ` Hull `gDeltaHull s` -/

private def openNet (s : ℝ) (n : ℕ) : Set ℝ :=
  ⋃ (k : ℕ) (_ : n ≤ k) (j : ℤ),
    Metric.ball ((j : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k) ((2 : ℝ)⁻¹ ^ seqB s k)

private def gDeltaHull (s : ℝ) : Set ℝ :=
  ⋂ n : ℕ, openNet s n

private lemma isOpen_openNet (s : ℝ) (n : ℕ) : IsOpen (openNet s n) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

private lemma ediam_ball_le_ofReal (c : ℝ) (r : ℝ) :
    Metric.ediam (Metric.ball c r) ≤ ENNReal.ofReal (2 * r) :=
  (Metric.ediam_mono Metric.ball_subset_closedBall).trans (ediam_closedBall_le_ofReal c r)

private lemma hausdorffMeasure_gDeltaHull_inter_Icc_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : ℤ) {t : ℝ≥0} (hst : s < (t : ℝ)) :
    μH[(t : ℝ)] (gDeltaHull s ∩ Icc (m : ℝ) ((m : ℝ) + 1)) = 0 := by
  have ht0 : 0 < (t : ℝ) := hs0.trans hst
  let J : ℕ → Finset ℤ := fun k =>
    Finset.Icc (m * (2 : ℤ) ^ seqA s k - 1) ((m + 1) * (2 : ℤ) ^ seqA s k + 1)
  let Idx (n : ℕ) := Σ k : {k : ℕ // n ≤ k}, J k.1
  let cov (n : ℕ) (idx : Idx n) : Set ℝ :=
    Metric.ball ((idx.2.1 : ℝ) * (2 : ℝ)⁻¹ ^ seqA s idx.1.1) ((2 : ℝ)⁻¹ ^ seqB s idx.1.1)
  let r (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ seqB s n)
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (2 : ℝ)⁻¹ ^ seqB s n) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (seqB_strictMono s).tendsto_atTop
    have hreal : Tendsto (fun n => 2 * (2 : ℝ)⁻¹ ^ seqB s n) atTop (𝓝 0) := by
      simpa using h2.const_mul 2
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hdiam : ∀ n (idx : Idx n), Metric.ediam (cov n idx) ≤ r n := by
    intro n ⟨⟨k, hnk⟩, j⟩
    refine (ediam_ball_le_ofReal _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hB : seqB s n ≤ seqB s k := (seqB_strictMono s).monotone hnk
    have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) hB
    linarith
  have hcov : ∀ n, gDeltaHull s ∩ Icc (m : ℝ) ((m : ℝ) + 1) ⊆ ⋃ idx : Idx n, cov n idx := by
    intro n x ⟨hxG, hxm, hxm1⟩
    have hxU : x ∈ openNet s n := mem_iInter.mp hxG n
    simp only [openNet, mem_iUnion] at hxU
    obtain ⟨k, hnk, j, hxj⟩ := hxU
    rw [Metric.mem_ball, Real.dist_eq] at hxj
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ seqA s k := by positivity
    have hmul_inv : (2 : ℝ) ^ seqA s k * (2 : ℝ)⁻¹ ^ seqA s k = 1 := by
      rw [← mul_pow]; norm_num
    have hba : seqA s k ≤ seqB s k := (seqA_lt_seqB hs0 hs1 k).le
    have hball_scaled : |(2 : ℝ) ^ seqA s k * x - (j : ℝ)| < 1 := by
      have heq : (2 : ℝ) ^ seqA s k * (x - (j : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k) =
          (2 : ℝ) ^ seqA s k * x - (j : ℝ) := by
        calc (2 : ℝ) ^ seqA s k * (x - (j : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k)
            = (2 : ℝ) ^ seqA s k * x - (j : ℝ) * ((2 : ℝ) ^ seqA s k * (2 : ℝ)⁻¹ ^ seqA s k) := by
                ring
          _ = (2 : ℝ) ^ seqA s k * x - (j : ℝ) := by rw [hmul_inv, mul_one]
      rw [← heq, abs_mul, abs_of_pos h2pos]
      have hpow_le : (2 : ℝ) ^ seqA s k * (2 : ℝ)⁻¹ ^ seqB s k ≤ 1 := by
        have hsplit : (2 : ℝ)⁻¹ ^ seqB s k =
            (2 : ℝ)⁻¹ ^ seqA s k * (2 : ℝ)⁻¹ ^ (seqB s k - seqA s k) := by
          rw [← pow_add, Nat.add_sub_of_le hba]
        rw [hsplit, ← mul_assoc, hmul_inv, one_mul]
        exact pow_le_one₀ (by positivity) (by norm_num)
      calc (2 : ℝ) ^ seqA s k * |x - (j : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k|
          < (2 : ℝ) ^ seqA s k * (2 : ℝ)⁻¹ ^ seqB s k := mul_lt_mul_of_pos_left hxj h2pos
        _ ≤ 1 := hpow_le
    have hj_lo : ((m * (2 : ℤ) ^ seqA s k - 1 : ℤ) : ℝ) ≤ (j : ℝ) := by
      have h1 := (abs_lt.mp hball_scaled).2
      push_cast; nlinarith
    have hj_hi : (j : ℝ) ≤ (((m + 1) * (2 : ℤ) ^ seqA s k + 1 : ℤ) : ℝ) := by
      have h1 := (abs_lt.mp hball_scaled).1
      push_cast; nlinarith
    have hjJ : j ∈ J k := Finset.mem_Icc.mpr ⟨by exact_mod_cast hj_lo, by exact_mod_cast hj_hi⟩
    refine mem_iUnion.mpr ⟨⟨⟨k, hnk⟩, ⟨j, hjJ⟩⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact hxj
  have hle := hausdorffMeasure_le_liminf_tsum (t : ℝ) (gDeltaHull s ∩ Icc (m : ℝ) ((m : ℝ) + 1))
    r hr_tendsto cov (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  let C : ℝ := 4 * (2 : ℝ) ^ (t : ℝ)
  let q : ℝ := (2 : ℝ) ^ (-((t : ℝ) - s))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_sum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hterm_le : ∀ k : ℕ,
      (∑ _j : J k, (ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ seqB s k)) ^ (t : ℝ)) ≤
        ENNReal.ofReal (C * q ^ k) := by
    intro k
    have hcard : (J k).card ≤ 4 * 2 ^ seqA s k := by
      have hcard_eq : (J k).card =
          ((m + 1) * (2 : ℤ) ^ seqA s k + 1 + 1 - (m * (2 : ℤ) ^ seqA s k - 1)).toNat :=
        Int.card_Icc _ _
      have hdiff : (m + 1) * (2 : ℤ) ^ seqA s k + 1 + 1 - (m * (2 : ℤ) ^ seqA s k - 1) =
          ((2 ^ seqA s k + 3 : ℕ) : ℤ) := by push_cast; ring
      rw [hcard_eq, hdiff, Int.toNat_natCast]
      have h2ge : 1 ≤ 2 ^ seqA s k := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0.le,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hcardR : ((J k).card : ℝ) ≤ 4 * (2 : ℝ) ^ seqA s k := by exact_mod_cast hcard
    have hpowA : (2 : ℝ) ^ seqA s k ≤ (2 : ℝ) ^ (s * (seqB s k : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (seqA_le_mul hs0 k)
    have hrad : (2 * (2 : ℝ)⁻¹ ^ seqB s k) ^ (t : ℝ) =
        (2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ (-(t : ℝ) * (seqB s k : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      ring_nf
    have hqpow : q ^ seqB s k = (2 : ℝ) ^ ((s - (t : ℝ)) * (seqB s k : ℝ)) := by
      simp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hqk : q ^ seqB s k ≤ q ^ k :=
      pow_le_pow_of_le_one hq0 hq1.le (by have := le_seqB s k; omega)
    calc ((J k).card : ℝ) * (2 * (2 : ℝ)⁻¹ ^ seqB s k) ^ (t : ℝ)
        ≤ (4 * (2 : ℝ) ^ seqA s k) * (2 * (2 : ℝ)⁻¹ ^ seqB s k) ^ (t : ℝ) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = C * ((2 : ℝ) ^ seqA s k * (2 : ℝ) ^ (-(t : ℝ) * (seqB s k : ℝ))) := by
          rw [hrad]; simp only [C]; ring
      _ ≤ C * ((2 : ℝ) ^ (s * (seqB s k : ℝ)) * (2 : ℝ) ^ (-(t : ℝ) * (seqB s k : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpowA (by positivity)) (by positivity)
      _ = C * q ^ seqB s k := by
          rw [← Real.rpow_add (by norm_num), hqpow]
          congr 2; ring
      _ ≤ C * q ^ k := mul_le_mul_of_nonneg_left hqk (by positivity)
  have htsum_le : ∀ n : ℕ,
      (∑' idx : Idx n, Metric.ediam (cov n idx) ^ (t : ℝ)) ≤
        ENNReal.ofReal (∑' r : ℕ, C * q ^ (r + n)) := by
    intro n
    calc ∑' idx : Idx n, Metric.ediam (cov n idx) ^ (t : ℝ)
        = ∑' k : {k : ℕ // n ≤ k}, ∑' j : J k.1, Metric.ediam (cov n ⟨k, j⟩) ^ (t : ℝ) :=
          ENNReal.tsum_sigma' _
      _ ≤ ∑' k : {k : ℕ // n ≤ k}, ENNReal.ofReal (C * q ^ k.1) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [tsum_fintype]
          refine (Finset.sum_le_sum fun j _ =>
            ENNReal.rpow_le_rpow (ediam_ball_le_ofReal _ _) ht0.le).trans (hterm_le k.1)
      _ = ∑' r : ℕ, ENNReal.ofReal (C * q ^ (r + n)) := by
          let e : ℕ ≃ {k : ℕ // n ≤ k} :=
            { toFun := fun r => ⟨r + n, Nat.le_add_left n r⟩
              invFun := fun k => k.1 - n
              left_inv := fun r => by dsimp; omega
              right_inv := fun ⟨k, hk⟩ => by ext; dsimp; omega }
          exact (e.tsum_eq (fun k : {k : ℕ // n ≤ k} => ENNReal.ofReal (C * q ^ k.1))).symm
      _ = ENNReal.ofReal (∑' r : ℕ, C * q ^ (r + n)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (by positivity) (pow_nonneg hq0 _))
            (hq_sum.comp_injective (add_left_injective n))).symm
  have htail_tendsto : Tendsto (fun n : ℕ => ENNReal.ofReal (∑' r : ℕ, C * q ^ (r + n)))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ => ∑' r : ℕ, C * q ^ (r + n)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ => ∑' r : ℕ, C * q ^ (r + n)) =
          (fun n : ℕ => (∑' k : ℕ, C * q ^ k) - ∑ k ∈ Finset.range n, C * q ^ k) := by
        funext n
        have := hq_sum.sum_add_tsum_nat_add n
        linarith
      rw [heq]
      simpa using hq_sum.hasSum.tendsto_sum_nat.const_sub (∑' k : ℕ, C * q ^ k)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hzero : μH[(t : ℝ)] (gDeltaHull s ∩ Icc (m : ℝ) ((m : ℝ) + 1)) ≤ 0 := by
    calc μH[(t : ℝ)] (gDeltaHull s ∩ Icc (m : ℝ) ((m : ℝ) + 1))
        ≤ liminf (fun n => ∑' idx : Idx n, Metric.ediam (cov n idx) ^ (t : ℝ)) atTop := hle
      _ ≤ liminf (fun n => ENNReal.ofReal (∑' r : ℕ, C * q ^ (r + n))) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall htsum_le)
      _ = 0 := htail_tendsto.liminf_eq
  exact nonpos_iff_eq_zero.mp hzero

private lemma dimH_gDeltaHull_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    dimH (gDeltaHull s) ≤ ENNReal.ofReal s := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨t, hst, ht_dim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hst' : s < (t : ℝ) := by
    have := ENNReal.toReal_strict_mono ENNReal.coe_ne_top hst
    simpa [ENNReal.toReal_ofReal hs0.le] using this
  have hsub : gDeltaHull s ⊆ ⋃ m : ℤ, gDeltaHull s ∩ Icc (m : ℝ) ((m : ℝ) + 1) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have hle_t : dimH (gDeltaHull s) ≤ (t : ℝ≥0∞) := by
    calc dimH (gDeltaHull s)
        ≤ dimH (⋃ m : ℤ, gDeltaHull s ∩ Icc (m : ℝ) ((m : ℝ) + 1)) := dimH_mono hsub
      _ = ⨆ m : ℤ, dimH (gDeltaHull s ∩ Icc (m : ℝ) ((m : ℝ) + 1)) := dimH_iUnion _
      _ ≤ (t : ℝ≥0∞) := iSup_le fun m => dimH_le_of_hausdorffMeasure_ne_top (by
          rw [hausdorffMeasure_gDeltaHull_inter_Icc_eq_zero hs0 hs1 m hst']
          exact ENNReal.zero_ne_top)
  exact ht_dim.not_ge hle_t

private lemma hasNetDensity_openNet {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (hts : t < s) (n : ℕ) :
    HasNetDensity t (1 / 4) (openNet s n) := by
  intro d
  have hst : 0 < s - t := sub_pos.mpr hts
  obtain ⟨k, hnk, hrA_int, hgap⟩ :
      ∃ k : ℕ, n ≤ k ∧ d.level + 2 ≤ (seqA s k : ℤ) ∧
        (d.level : ℝ) * (1 - t) + 2 ≤ (seqA s k : ℝ) - t * (seqB s k : ℝ) := by
    refine ⟨max n (max (d.level.toNat + 2) (⌈(max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t)⌉₊)),
      le_max_left _ _, ?_, ?_⟩
    · have hk1 : d.level.toNat + 2 ≤
          max n (max (d.level.toNat + 2) (⌈(max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t)⌉₊)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hA := le_seqA hs0 hs1
        (max n (max (d.level.toNat + 2) (⌈(max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t)⌉₊)))
      omega
    · set k₀ := max n (max (d.level.toNat + 2) (⌈(max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t)⌉₊))
      have hk2 : ⌈(max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t)⌉₊ ≤ k₀ :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hBk : (max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t) ≤ (seqB s k₀ : ℝ) := by
        have h1 : (max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t) ≤
            (⌈(max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈(max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t)⌉₊ : ℝ) ≤ (seqB s k₀ : ℝ) := by
          have := le_seqB s k₀
          exact_mod_cast (by omega : ⌈(max (d.level : ℝ) 0 * (1 - t) + 3) / (s - t)⌉₊ ≤ seqB s k₀)
        exact h1.trans h2
      have hmul : max (d.level : ℝ) 0 * (1 - t) + 3 ≤ (s - t) * (seqB s k₀ : ℝ) := by
        have := (div_le_iff₀ hst).mp hBk
        linarith
      have hA := mul_sub_one_lt_seqA s k₀
      have h1t : 0 < 1 - t := by linarith [hts.trans hs1]
      have hle_max : (d.level : ℝ) * (1 - t) ≤ max (d.level : ℝ) 0 * (1 - t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h1t.le
      linarith
  have hAB : seqA s k < seqB s k := seqA_lt_seqB hs0 hs1 k
  obtain ⟨δA, hδA⟩ : ∃ δA : ℕ, (δA : ℤ) = (seqA s k : ℤ) - d.level :=
    ⟨((seqA s k : ℤ) - d.level).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hδA_ge2 : 2 ≤ δA := by omega
  obtain ⟨L, hL_eq⟩ : ∃ L : ℕ, d.level + (L : ℤ) = ((seqB s k + 2 : ℕ) : ℤ) :=
    ⟨(((seqB s k + 2 : ℕ) : ℤ) - d.level).toNat, by
      have : ((((seqB s k + 2 : ℕ) : ℤ) - d.level).toNat : ℤ) =
          ((seqB s k + 2 : ℕ) : ℤ) - d.level := Int.toNat_of_nonneg (by omega)
      omega⟩
  let J : Finset ℤ :=
    Finset.Ico (d.idx * (2 : ℤ) ^ δA + 1) ((d.idx + 1) * (2 : ℤ) ^ δA)
  let toDyad : ℤ → Dyadic := fun j =>
    ⟨((seqB s k + 2 : ℕ) : ℤ), j * (2 : ℤ) ^ (seqB s k + 2 - seqA s k)⟩
  let A : Finset Dyadic := J.image toDyad
  have hinj : Set.InjOn toDyad (J : Set ℤ) := by
    intro j₁ _ j₂ _ hEq
    have hidx : j₁ * (2 : ℤ) ^ (seqB s k + 2 - seqA s k) =
        j₂ * (2 : ℤ) ^ (seqB s k + 2 - seqA s k) := by
      simpa [toDyad] using congrArg Dyadic.idx hEq
    exact mul_right_cancel₀ (by positivity) hidx
  have hcardJ : J.card = 2 ^ δA - 1 := by
    have h1 := Int.card_Ico (d.idx * (2 : ℤ) ^ δA + 1) ((d.idx + 1) * (2 : ℤ) ^ δA)
    have hdiff : (d.idx + 1) * (2 : ℤ) ^ δA - (d.idx * (2 : ℤ) ^ δA + 1) =
        ((2 ^ δA - 1 : ℕ) : ℤ) := by
      have hge1 : 1 ≤ 2 ^ δA := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub hge1]; push_cast; ring
    rw [h1, hdiff, Int.toNat_natCast]
  have hcardA : A.card = 2 ^ δA - 1 := by
    rw [Finset.card_image_of_injOn hinj, hcardJ]
  have hA_sub : A ⊆ d.desc L := by
    intro f hf
    obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.mem_Ico] at hjJ
    rw [Dyadic.mem_desc_iff]
    have hexp : δA + (seqB s k + 2 - seqA s k) = L := by omega
    have hpow : (2 : ℤ) ^ L = (2 : ℤ) ^ δA * (2 : ℤ) ^ (seqB s k + 2 - seqA s k) := by
      rw [← pow_add, hexp]
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (seqB s k + 2 - seqA s k) := by positivity
    refine ⟨hL_eq.symm, ?_, ?_⟩
    · simp only [toDyad]; rw [hpow, ← mul_assoc]
      have : d.idx * (2 : ℤ) ^ δA ≤ j := by omega
      exact mul_le_mul_of_nonneg_right this h2pos.le
    · simp only [toDyad]; rw [hpow, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hjJ.2 h2pos
  have hA_open : ∀ f ∈ A, f.Icc ⊆ openNet s n := by
    intro f hf
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    intro x ⟨hx1, hx2⟩
    simp only [openNet, mem_iUnion]
    refine ⟨k, hnk, j, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hleft_eq : (toDyad j).left = (j : ℝ) * (2 : ℝ)⁻¹ ^ seqA s k := by
      simp only [Dyadic.left, Dyadic.len, toDyad, zpow_neg, zpow_natCast, inv_pow]
      have hsplit : (2 : ℝ) ^ (seqB s k + 2) =
          (2 : ℝ) ^ seqA s k * (2 : ℝ) ^ (seqB s k + 2 - seqA s k) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [hsplit]
      field_simp
    have hlen_lt : (toDyad j).len < (2 : ℝ)⁻¹ ^ seqB s k := by
      simp only [Dyadic.len, toDyad, zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hright_eq := (toDyad j).right_eq_left_add_len
    rw [hleft_eq] at hx1 hright_eq
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨L, A, hA_sub, hA_open, ?_⟩
  have h2ge4 : 4 ≤ 2 ^ δA := by
    have : 2 ^ 2 ≤ 2 ^ δA := Nat.pow_le_pow_right (by norm_num) hδA_ge2
    simpa using this
  have hN_pos : (0 : ℝ) < (A.card : ℝ) := by
    rw [hcardA]; exact_mod_cast (by omega : 0 < 2 ^ δA - 1)
  have hN_ge : ((2 : ℝ) ^ δA) / 2 ≤ (A.card : ℝ) := by
    rw [hcardA]
    have hsub : ((2 ^ δA - 1 : ℕ) : ℝ) = (2 : ℝ) ^ δA - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hsub]
    have hge4R : (4 : ℝ) ≤ (2 : ℝ) ^ δA := by exact_mod_cast h2ge4
    linarith
  let w : Dyadic → ℝ := fun f => if f ∈ A then d.len ^ t / (4 * (A.card : ℝ)) else 0
  have hw_total : ∑ f ∈ d.desc L, w f = (1 / 4) * d.len ^ t := by
    have hfilt : (d.desc L).filter (fun f => f ∈ A) = A := by
      ext f; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hf => hA_sub hf
    simp only [w, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [← hw_total]
  refine sum_le_treeVal (fun e _ heA => by simp [w, heA]) (fun i hi u hu => ?_)
  have hu_lvl : u.level = d.level + (i : ℤ) := ((Dyadic.mem_desc_iff _ _ _).mp hu).1
  have hfilt_eq : ∑ f ∈ u.desc (L - i), w f =
      (((u.desc (L - i)).filter (fun f => f ∈ A)).card : ℝ) * (d.len ^ t / (4 * (A.card : ℝ))) := by
    simp only [w, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hfilt_eq]
  have hweight_le : d.len ^ t / (4 * (A.card : ℝ)) ≤
      (2 : ℝ) ^ ((d.level : ℝ) * (1 - t) - (seqA s k : ℝ)) / 2 := by
    have h1 : 2 * (2 : ℝ) ^ δA ≤ 4 * (A.card : ℝ) := by linarith
    have h2pos : 0 < 2 * (2 : ℝ) ^ δA := by positivity
    have hdiv : d.len ^ t / (4 * (A.card : ℝ)) ≤ d.len ^ t / (2 * (2 : ℝ) ^ δA) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg d.len_pos.le t) h2pos h1
    refine hdiv.trans_eq ?_
    have hpowAd : (2 : ℝ) ^ δA = (2 : ℝ) ^ ((seqA s k : ℝ) - (d.level : ℝ)) := by
      rw [← Real.rpow_natCast]
      congr 1
      have : ((δA : ℤ) : ℝ) = ((seqA s k : ℤ) - d.level : ℤ) := by exact_mod_cast hδA
      push_cast at this; exact this
    rw [d.len_rpow_eq t, hpowAd, mul_comm (2 : ℝ), ← div_div, ← Real.rpow_sub (by norm_num)]
    congr 2; ring
  by_cases hmA : (seqA s k : ℤ) ≤ u.level
  · have hcard_le_one : ((u.desc (L - i)).filter (fun f => f ∈ A)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => ?_
      rw [Finset.mem_filter] at hf₁ hf₂
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hf₁.2
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hf₂.2
      have h1 := (Dyadic.mem_desc_iff _ _ _).mp hf₁.1
      have h2 := (Dyadic.mem_desc_iff _ _ _).mp hf₂.1
      simp only [toDyad] at h1 h2
      let mA : ℕ := (u.level - (seqA s k : ℤ)).toNat
      have hmA_eq : (mA : ℤ) = u.level - (seqA s k : ℤ) := Int.toNat_of_nonneg (by omega)
      have hexp : mA + (L - i) = seqB s k + 2 - seqA s k := by omega
      have hpow : (2 : ℤ) ^ (seqB s k + 2 - seqA s k) =
          (2 : ℤ) ^ mA * (2 : ℤ) ^ (L - i) := by rw [← pow_add, hexp]
      rw [hpow] at h1 h2
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (L - i) := by positivity
      have hj1_lo : u.idx ≤ j₁ * (2 : ℤ) ^ mA :=
        le_of_mul_le_mul_right (by linarith [h1.2.1]) h2pos
      have hj1_hi : j₁ * (2 : ℤ) ^ mA < u.idx + 1 :=
        lt_of_mul_lt_mul_right (by linarith [h1.2.2]) h2pos.le
      have hj2_lo : u.idx ≤ j₂ * (2 : ℤ) ^ mA :=
        le_of_mul_le_mul_right (by linarith [h2.2.1]) h2pos
      have hj2_hi : j₂ * (2 : ℤ) ^ mA < u.idx + 1 :=
        lt_of_mul_lt_mul_right (by linarith [h2.2.2]) h2pos.le
      have heq_mul : j₁ * (2 : ℤ) ^ mA = j₂ * (2 : ℤ) ^ mA := by omega
      have hj_eq : j₁ = j₂ := mul_right_cancel₀ (by positivity) heq_mul
      rw [hj_eq]
    have hcardR : (((u.desc (L - i)).filter (fun f => f ∈ A)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard_le_one
    have hulen : (2 : ℝ) ^ (-t * ((seqB s k + 2 : ℕ) : ℝ)) ≤ u.len ^ t := by
      rw [u.len_rpow_eq t]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hu_le : (u.level : ℝ) ≤ ((seqB s k + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : u.level ≤ ((seqB s k + 2 : ℕ) : ℤ))
      have := mul_le_mul_of_nonneg_right hu_le ht0.le
      linarith
    have hpow_le : (2 : ℝ) ^ ((d.level : ℝ) * (1 - t) - (seqA s k : ℝ)) / 2 ≤
        (2 : ℝ) ^ (-t * ((seqB s k + 2 : ℕ) : ℝ)) := by
      have hdiv2 : (2 : ℝ) ^ ((d.level : ℝ) * (1 - t) - (seqA s k : ℝ)) / 2 =
          (2 : ℝ) ^ ((d.level : ℝ) * (1 - t) - (seqA s k : ℝ) - 1) := by
        conv_rhs => rw [Real.rpow_sub (by norm_num), Real.rpow_one]
      rw [hdiv2]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have ht1 : t < 1 := hts.trans hs1
      linarith
    have hw_nonneg : 0 ≤ d.len ^ t / (4 * (A.card : ℝ)) :=
      div_nonneg (Real.rpow_nonneg d.len_pos.le t) (by positivity)
    calc (((u.desc (L - i)).filter (fun f => f ∈ A)).card : ℝ) *
          (d.len ^ t / (4 * (A.card : ℝ)))
        ≤ 1 * (d.len ^ t / (4 * (A.card : ℝ))) :=
          mul_le_mul_of_nonneg_right hcardR hw_nonneg
      _ = d.len ^ t / (4 * (A.card : ℝ)) := one_mul _
      _ ≤ (2 : ℝ) ^ ((d.level : ℝ) * (1 - t) - (seqA s k : ℝ)) / 2 := hweight_le
      _ ≤ (2 : ℝ) ^ (-t * ((seqB s k + 2 : ℕ) : ℝ)) := hpow_le
      _ ≤ u.len ^ t := hulen
  · push Not at hmA
    let mA : ℕ := ((seqA s k : ℤ) - u.level).toNat
    have hmA_eq : (mA : ℤ) = (seqA s k : ℤ) - u.level := Int.toNat_of_nonneg (by omega)
    let Ju : Finset ℤ :=
      Finset.Ico (u.idx * (2 : ℤ) ^ mA) ((u.idx + 1) * (2 : ℤ) ^ mA)
    have hsub_Ju : (u.desc (L - i)).filter (fun f => f ∈ A) ⊆ Ju.image toDyad := by
      intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf.2
      have h1 := (Dyadic.mem_desc_iff _ _ _).mp hf.1
      simp only [toDyad] at h1
      have hexp : mA + (seqB s k + 2 - seqA s k) = L - i := by omega
      have hpow : (2 : ℤ) ^ (L - i) =
          (2 : ℤ) ^ mA * (2 : ℤ) ^ (seqB s k + 2 - seqA s k) := by rw [← pow_add, hexp]
      rw [hpow] at h1
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (seqB s k + 2 - seqA s k) := by positivity
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr
        ⟨le_of_mul_le_mul_right (by linarith [h1.2.1]) h2pos,
         lt_of_mul_lt_mul_right (by linarith [h1.2.2]) h2pos.le⟩, rfl⟩
    have hcard_le : ((u.desc (L - i)).filter (fun f => f ∈ A)).card ≤ 2 ^ mA := by
      calc ((u.desc (L - i)).filter (fun f => f ∈ A)).card
          ≤ (Ju.image toDyad).card := Finset.card_le_card hsub_Ju
        _ ≤ Ju.card := Finset.card_image_le
        _ = 2 ^ mA := by
            rw [Int.card_Ico]
            have hdiff : (u.idx + 1) * (2 : ℤ) ^ mA - u.idx * (2 : ℤ) ^ mA =
                ((2 ^ mA : ℕ) : ℤ) := by push_cast; ring
            rw [hdiff, Int.toNat_natCast]
    have hcardR : (((u.desc (L - i)).filter (fun f => f ∈ A)).card : ℝ) ≤
        (2 : ℝ) ^ ((seqA s k : ℝ) - (u.level : ℝ)) := by
      have : (((u.desc (L - i)).filter (fun f => f ∈ A)).card : ℝ) ≤ (2 : ℝ) ^ mA := by
        exact_mod_cast hcard_le
      rw [← Real.rpow_natCast] at this
      have hmR : (mA : ℝ) = (seqA s k : ℝ) - (u.level : ℝ) := by
        have : ((mA : ℤ) : ℝ) = ((seqA s k : ℤ) - u.level : ℤ) := by exact_mod_cast hmA_eq
        push_cast at this; exact this
      rwa [hmR] at this
    have hw_nonneg : 0 ≤ d.len ^ t / (4 * (A.card : ℝ)) :=
      div_nonneg (Real.rpow_nonneg d.len_pos.le t) (by positivity)
    calc (((u.desc (L - i)).filter (fun f => f ∈ A)).card : ℝ) *
          (d.len ^ t / (4 * (A.card : ℝ)))
        ≤ (2 : ℝ) ^ ((seqA s k : ℝ) - (u.level : ℝ)) *
          ((2 : ℝ) ^ ((d.level : ℝ) * (1 - t) - (seqA s k : ℝ)) / 2) :=
          mul_le_mul hcardR hweight_le hw_nonneg (by positivity)
      _ ≤ (2 : ℝ) ^ ((seqA s k : ℝ) - (u.level : ℝ)) *
          (2 : ℝ) ^ ((d.level : ℝ) * (1 - t) - (seqA s k : ℝ)) := by
          have hpos : 0 ≤ (2 : ℝ) ^ ((d.level : ℝ) * (1 - t) - (seqA s k : ℝ)) := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 : ℝ) ^ ((d.level : ℝ) * (1 - t) - (u.level : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ u.len ^ t := by
          rw [u.len_rpow_eq t]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have ht1 : 0 < 1 - t := by linarith [hts.trans hs1]
          have hdu : (d.level : ℝ) ≤ (u.level : ℝ) := by
            exact_mod_cast (by omega : d.level ≤ u.level)
          have hprod : (1 - t) * ((d.level : ℝ) - (u.level : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht1.le (by linarith)
          linarith

/-! ### Section 9: Rational Function Pullbacks Preserve Net Density -/

private lemma multiset_prod_norm_le {s : Multiset ℂ} {g h : ℂ → ℝ}
    (hg : ∀ a ∈ s, 0 ≤ g a) (hle : ∀ a ∈ s, g a ≤ 2 * h a) :
    (s.map g).prod ≤ (2 : ℝ) ^ s.card * (s.map h).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha0 : 0 ≤ g a := hg a (Multiset.mem_cons_self a s)
    have hale : g a ≤ 2 * h a := hle a (Multiset.mem_cons_self a s)
    have hprod0 : 0 ≤ (s.map g).prod := Multiset.prod_nonneg fun x hx => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
      exact hg b (Multiset.mem_cons_of_mem hb)
    have hha0 : 0 ≤ h a := by linarith
    have ih' := ih (fun b hb => hg b (Multiset.mem_cons_of_mem hb))
      (fun b hb => hle b (Multiset.mem_cons_of_mem hb))
    calc g a * (s.map g).prod
        ≤ (2 * h a) * ((2 : ℝ) ^ s.card * (s.map h).prod) :=
          mul_le_mul hale ih' hprod0 (by linarith)
      _ = 2 * (2 : ℝ) ^ s.card * (h a * (s.map h).prod) := by ring

private lemma multiset_norm_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_ne_zero_of_pos {s : Multiset ℝ} (h : ∀ x ∈ s, 0 < x) : s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons]
    exact mul_ne_zero (h a (Multiset.mem_cons_self _ _)).ne'
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private lemma poly_eval_distortion (f : Polynomial ℝ) (hf : f ≠ 0)
    {a b : ℝ} (hab : a < b)
    (hsep : ∀ α ∈ (f.map Complex.ofRealHom).roots, ∀ x ∈ Set.Icc a b, b - a ≤ |x - α.re|) :
    (∀ x ∈ Set.Icc a b, f.eval x ≠ 0) ∧
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |f.eval x| ≤ (2 : ℝ) ^ f.natDegree * |f.eval y| := by
  let fC : Polynomial ℂ := f.map Complex.ofRealHom
  have hfC : fC ≠ 0 := by
    intro h0
    exact hf (Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      (by simpa [fC] using h0))
  have hsplits : fC.Splits := IsAlgClosed.splits fC
  have heval_norm : ∀ x : ℝ, |f.eval x| =
      ‖fC.leadingCoeff‖ * (fC.roots.map (fun α => ‖(x : ℂ) - α‖)).prod := by
    intro x
    have h1 : fC.eval (x : ℂ) = ((f.eval x : ℝ) : ℂ) := by
      simp only [fC, Polynomial.eval_map]
      exact Polynomial.eval₂_hom Complex.ofRealHom x
    have h2 := hsplits.eval_eq_prod_roots (x : ℂ)
    rw [h1] at h2
    have hnorm := congrArg norm h2
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, multiset_norm_prod, Multiset.map_map] at hnorm
    exact hnorm
  have hlc_pos : 0 < ‖fC.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hfC)
  constructor
  · intro x hx hzero
    rw [← abs_eq_zero, heval_norm x] at hzero
    have hprod_ne : (fC.roots.map (fun α => ‖(x : ℂ) - α‖)).prod ≠ 0 := by
      refine multiset_prod_ne_zero_of_pos fun r hr => ?_
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hr
      have h1 : b - a ≤ |x - α.re| := hsep α hα x hx
      have h2 : |x - α.re| ≤ ‖(x : ℂ) - α‖ := by
        have heq : x - α.re = ((x : ℂ) - α).re := by simp
        rw [heq]; exact Complex.abs_re_le_norm _
      linarith
    exact mul_ne_zero hlc_pos.ne' hprod_ne hzero
  · intro x hx y hy
    rw [heval_norm x, heval_norm y]
    have hle_root : ∀ α ∈ fC.roots, ‖(x : ℂ) - α‖ ≤ 2 * ‖(y : ℂ) - α‖ := by
      intro α hα
      have hxy : ‖(x : ℂ) - (y : ℂ)‖ ≤ b - a := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hy_ge : b - a ≤ ‖(y : ℂ) - α‖ := by
        have h1 : b - a ≤ |y - α.re| := hsep α hα y hy
        have h2 : |y - α.re| ≤ ‖(y : ℂ) - α‖ := by
          have heq : y - α.re = ((y : ℂ) - α).re := by simp
          rw [heq]; exact Complex.abs_re_le_norm _
        exact h1.trans h2
      calc ‖(x : ℂ) - α‖ = ‖((x : ℂ) - (y : ℂ)) + ((y : ℂ) - α)‖ := by ring_nf
        _ ≤ ‖(x : ℂ) - (y : ℂ)‖ + ‖(y : ℂ) - α‖ := norm_add_le _ _
        _ ≤ 2 * ‖(y : ℂ) - α‖ := by linarith
    have hprod := multiset_prod_norm_le (s := fC.roots) (fun _ _ => norm_nonneg _) hle_root
    have hdeg : fC.roots.card ≤ f.natDegree := by
      have h1 : fC.roots.card ≤ fC.natDegree := Polynomial.card_roots' fC
      have h2 : fC.natDegree = f.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective f
      omega
    have hpow : (2 : ℝ) ^ fC.roots.card ≤ (2 : ℝ) ^ f.natDegree :=
      pow_le_pow_right₀ (by norm_num) hdeg
    have hprod_nonneg : 0 ≤ (fC.roots.map (fun α => ‖(y : ℂ) - α‖)).prod :=
      Multiset.prod_nonneg fun z hz => by
        obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hz; exact norm_nonneg _
    calc ‖fC.leadingCoeff‖ * (fC.roots.map (fun α => ‖(x : ℂ) - α‖)).prod
        ≤ ‖fC.leadingCoeff‖ * ((2 : ℝ) ^ fC.roots.card *
            (fC.roots.map (fun α => ‖(y : ℂ) - α‖)).prod) :=
          mul_le_mul_of_nonneg_left hprod hlc_pos.le
      _ ≤ ‖fC.leadingCoeff‖ * ((2 : ℝ) ^ f.natDegree *
            (fC.roots.map (fun α => ‖(y : ℂ) - α‖)).prod) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow hprod_nonneg) hlc_pos.le
      _ = (2 : ℝ) ^ f.natDegree *
            (‖fC.leadingCoeff‖ * (fC.roots.map (fun α => ‖(y : ℂ) - α‖)).prod) := by ring

private lemma exists_desc_separated (d : Dyadic) (B : Finset ℝ) :
    ∃ L : ℕ, 2 ^ L ≤ 6 * B.card + 2 ∧
      ∃ u ∈ d.desc L, ∀ b ∈ B, ∀ x ∈ u.Icc, u.len ≤ |x - b| := by
  have hex : ∃ L : ℕ, 3 * B.card < 2 ^ L := ⟨3 * B.card, Nat.lt_two_pow_self⟩
  let L : ℕ := Nat.find hex
  have hL_gt : 3 * B.card < 2 ^ L := Nat.find_spec hex
  have hL_le : 2 ^ L ≤ 6 * B.card + 2 := by
    cases hL : L with
    | zero => simp
    | succ m =>
      have hmin : 2 ^ m ≤ 3 * B.card := not_lt.mp (Nat.find_min hex (by omega))
      rw [pow_succ']; omega
  refine ⟨L, hL_le, ?_⟩
  let bad (b : ℝ) : Finset Dyadic :=
    (d.desc L).filter (fun u => ∃ x ∈ u.Icc, |x - b| < u.len)
  have hbad_card : ∀ b ∈ B, (bad b).card ≤ 3 := by
    intro b _
    let δ : ℝ := (2 : ℝ) ^ (-(d.level + (L : ℤ)))
    have hδ_pos : 0 < δ := by positivity
    let j₀ : ℤ := ⌊b / δ⌋
    let S : Finset ℤ := Finset.Icc (j₀ - 1) (j₀ + 1)
    have hsub : bad b ⊆ S.image (fun j => (⟨d.level + (L : ℤ), j⟩ : Dyadic)) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨hu_desc, x, hx, hxb⟩ := hu
      have hlvl : u.level = d.level + (L : ℤ) := ((Dyadic.mem_desc_iff _ _ _).mp hu_desc).1
      have hulen : u.len = δ := by simp only [Dyadic.len, δ, hlvl]
      rw [hulen] at hxb
      have hxb' := abs_lt.mp hxb
      have hx1 : (u.idx : ℝ) * δ ≤ x := by simpa [Dyadic.left, hulen] using hx.1
      have hx2 : x ≤ ((u.idx + 1 : ℤ) : ℝ) * δ := by simpa [Dyadic.right, hulen] using hx.2
      have hfloor_le : (j₀ : ℝ) * δ ≤ b := (le_div_iff₀ hδ_pos).mp (Int.floor_le _)
      have hfloor_lt : b < ((j₀ + 1 : ℤ) : ℝ) * δ := by
        have := (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (b / δ))
        push_cast; linarith
      have hlo : ((j₀ - 1 : ℤ) : ℝ) ≤ (u.idx : ℝ) := by
        have : ((j₀ - 2 : ℤ) : ℝ) < (u.idx : ℝ) := by push_cast at *; nlinarith
        have : j₀ - 2 < u.idx := by exact_mod_cast this
        exact_mod_cast (by omega : j₀ - 1 ≤ u.idx)
      have hhi : (u.idx : ℝ) ≤ ((j₀ + 1 : ℤ) : ℝ) := by
        have : (u.idx : ℝ) < ((j₀ + 2 : ℤ) : ℝ) := by push_cast at *; nlinarith
        have : u.idx < j₀ + 2 := by exact_mod_cast this
        exact_mod_cast (by omega : u.idx ≤ j₀ + 1)
      have hj_lo : j₀ - 1 ≤ u.idx := by exact_mod_cast hlo
      have hj_hi : u.idx ≤ j₀ + 1 := by exact_mod_cast hhi
      have hu_mem : u.idx ∈ S := Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩
      refine Finset.mem_image.mpr ⟨u.idx, hu_mem, ?_⟩
      cases u; simp_all
    have hScard : S.card = 3 := by
      simp only [S, Int.card_Icc]; omega
    calc (bad b).card ≤ (S.image _).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ ≤ 3 := by omega
  have hunion_lt : (B.biUnion bad).card < (d.desc L).card := by
    calc (B.biUnion bad).card
        ≤ ∑ b ∈ B, (bad b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, 3 := Finset.sum_le_sum hbad_card
      _ = 3 * B.card := by simp [mul_comm]
      _ < 2 ^ L := hL_gt
      _ = (d.desc L).card := (d.card_desc L).symm
  have hne : (d.desc L \ B.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : d.desc L ⊆ B.biUnion bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact hunion_lt.not_ge (Finset.card_le_card hsub)
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_sdiff] at hu
  refine ⟨u, hu.1, fun b hb x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hu.2 (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hu.1, x, hx, hlt⟩⟩)

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma rat_bilip_on_desc (p q : Polynomial ℝ) (hq : q ≠ 0)
    (hnc : p.derivative * q - p * q.derivative ≠ 0) :
    ∃ (K M_L : ℝ), 1 ≤ K ∧ 0 < M_L ∧ ∀ d : Dyadic,
      ∃ (L : ℕ) (u : Dyadic) (m : ℝ),
        (2 : ℝ) ^ L ≤ M_L ∧ u ∈ d.desc L ∧ 0 < m ∧
        (∀ x ∈ u.Icc, q.eval x ≠ 0) ∧
        ContinuousOn (fun x => p.eval x / q.eval x) u.Icc ∧
        ∀ x ∈ u.Icc, ∀ y ∈ u.Icc,
          m * |x - y| ≤ |p.eval x / q.eval x - p.eval y / q.eval y| ∧
          |p.eval x / q.eval x - p.eval y / q.eval y| ≤ K * m * |x - y| := by
  let num : Polynomial ℝ := p.derivative * q - p * q.derivative
  let den : Polynomial ℝ := q ^ 2
  have hden : den ≠ 0 := pow_ne_zero 2 hq
  let D : ℕ := num.natDegree + den.natDegree
  let K : ℝ := (2 : ℝ) ^ (2 * D)
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  let B : Finset ℝ :=
    ((num.map Complex.ofRealHom).roots + (den.map Complex.ofRealHom).roots).toFinset.image
      Complex.re
  let M_L : ℝ := 6 * (B.card : ℝ) + 2
  refine ⟨K, M_L, hK1, by positivity, fun d => ?_⟩
  obtain ⟨L, hL_le, u, hu_desc, hu_sep⟩ := exists_desc_separated d B
  have hu_lt : u.left < u.right := u.left_lt_right
  have hu_len_eq : u.right - u.left = u.len := by linarith [u.right_eq_left_add_len]
  have hsep_num : ∀ α ∈ (num.map Complex.ofRealHom).roots, ∀ x ∈ u.Icc,
      u.right - u.left ≤ |x - α.re| := by
    intro α hα x hx
    rw [hu_len_eq]
    refine hu_sep α.re ?_ x hx
    exact Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hα)), rfl⟩
  have hsep_den : ∀ α ∈ (den.map Complex.ofRealHom).roots, ∀ x ∈ u.Icc,
      u.right - u.left ≤ |x - α.re| := by
    intro α hα x hx
    rw [hu_len_eq]
    refine hu_sep α.re ?_ x hx
    exact Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hα)), rfl⟩
  obtain ⟨hnum_ne, hnum_dist⟩ := poly_eval_distortion num hnc hu_lt hsep_num
  obtain ⟨hden_ne, hden_dist⟩ := poly_eval_distortion den hden hu_lt hsep_den
  have hq_ne : ∀ x ∈ u.Icc, q.eval x ≠ 0 := fun x hx h0 => hden_ne x hx (by simp [den, h0])
  let r : ℝ → ℝ := fun x => p.eval x / q.eval x
  let r' : ℝ → ℝ := fun x => num.eval x / den.eval x
  have hr_deriv : ∀ x ∈ u.Icc, HasDerivAt r (r' x) x := by
    intro x hx
    have hdiv := (p.hasDerivAt x).div (q.hasDerivAt x) (hq_ne x hx)
    have heq : (p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x) / (q.eval x) ^ 2 =
        r' x := by simp [r', num, den]
    rwa [heq] at hdiv
  have hr_cont : ContinuousOn r u.Icc := fun x hx => (hr_deriv x hx).continuousAt.continuousWithinAt
  have hr'_dist : ∀ x ∈ u.Icc, ∀ y ∈ u.Icc, |r' x| ≤ (2 : ℝ) ^ D * |r' y| := by
    intro x hx y hy
    have h1 := hnum_dist x hx y hy
    have h2 := hden_dist y hy x hx
    have hdx_pos : 0 < |den.eval x| := abs_pos.mpr (hden_ne x hx)
    have hdy_pos : 0 < |den.eval y| := abs_pos.mpr (hden_ne y hy)
    simp only [r', abs_div, D, pow_add]
    rw [div_le_iff₀ hdx_pos]
    calc |num.eval x| ≤ (2 : ℝ) ^ num.natDegree * |num.eval y| := h1
      _ = (2 : ℝ) ^ num.natDegree * (|num.eval y| / |den.eval y|) * |den.eval y| := by field_simp
      _ ≤ (2 : ℝ) ^ num.natDegree * (|num.eval y| / |den.eval y|) *
            ((2 : ℝ) ^ den.natDegree * |den.eval x|) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℝ) ^ num.natDegree * (2 : ℝ) ^ den.natDegree *
            (|num.eval y| / |den.eval y|) * |den.eval x| := by ring
  let m : ℝ := |r' u.left| / (2 : ℝ) ^ D
  have hm_pos : 0 < m := by
    have hne : r' u.left ≠ 0 :=
      div_ne_zero (hnum_ne u.left ⟨le_rfl, hu_lt.le⟩) (hden_ne u.left ⟨le_rfl, hu_lt.le⟩)
    have : 0 < |r' u.left| := abs_pos.mpr hne
    positivity
  have hr'_bounds : ∀ x ∈ u.Icc, m ≤ |r' x| ∧ |r' x| ≤ K * m := by
    intro x hx
    have huL : u.left ∈ u.Icc := ⟨le_rfl, hu_lt.le⟩
    constructor
    · have h1 := hr'_dist u.left huL x hx
      simp only [m]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · have h2 := hr'_dist x hx u.left huL
      simp only [K, m, two_mul, pow_add]
      have : (2 : ℝ) ^ D * (2 : ℝ) ^ D * (|r' u.left| / (2 : ℝ) ^ D) =
          (2 : ℝ) ^ D * |r' u.left| := by field_simp
      linarith
  refine ⟨L, u, m, by simp only [M_L]; exact_mod_cast hL_le, hu_desc, hm_pos, hq_ne, hr_cont, ?_⟩
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsub : Set.Icc x y ⊆ u.Icc := fun z hz => ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    obtain ⟨z, hz_oo, hz_eq⟩ := exists_hasDerivAt_eq_slope r r' hxy
      (hr_cont.mono hsub) (fun z hz => hr_deriv z (hsub ⟨hz.1.le, hz.2.le⟩))
    have hdiff : |r x - r y| = |r' z| * |x - y| := by
      have h1 : r y - r x = r' z * (y - x) := ((eq_div_iff (by linarith)).mp hz_eq).symm
      have h2 : |r y - r x| = |r' z| * |y - x| := by rw [h1, abs_mul]
      rwa [abs_sub_comm (r y), abs_sub_comm y] at h2
    obtain ⟨hlo, hhi⟩ := hr'_bounds z (hsub ⟨hz_oo.1.le, hz_oo.2.le⟩)
    rw [hdiff]
    exact ⟨mul_le_mul_of_nonneg_right hlo (abs_nonneg _),
           mul_le_mul_of_nonneg_right hhi (abs_nonneg _)⟩
  · simp
  · have hsub : Set.Icc y x ⊆ u.Icc := fun z hz => ⟨hy.1.trans hz.1, hz.2.trans hx.2⟩
    obtain ⟨z, hz_oo, hz_eq⟩ := exists_hasDerivAt_eq_slope r r' hyx
      (hr_cont.mono hsub) (fun z hz => hr_deriv z (hsub ⟨hz.1.le, hz.2.le⟩))
    have hdiff : |r x - r y| = |r' z| * |x - y| := by
      have h1 : r x - r y = r' z * (x - y) := ((eq_div_iff (by linarith)).mp hz_eq).symm
      rw [h1, abs_mul]
    obtain ⟨hlo, hhi⟩ := hr'_bounds z (hsub ⟨hz_oo.1.le, hz_oo.2.le⟩)
    rw [hdiff]
    exact ⟨mul_le_mul_of_nonneg_right hlo (abs_nonneg _),
           mul_le_mul_of_nonneg_right hhi (abs_nonneg _)⟩

private lemma hasNetDensity_rat_preimage {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {U : Set ℝ} (hU : HasNetDensity t (1 / 2) U)
    (p q : Polynomial ℝ) (hq : q ≠ 0) (hnc : p.derivative * q - p * q.derivative ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      HasNetDensity t c {x : ℝ | q.eval x ≠ 0 ∧ p.eval x / q.eval x ∈ U} := by
  obtain ⟨K, M_L, hK1, hML_pos, hbilip⟩ := rat_bilip_on_desc p q hq hnc
  have hK_pos : 0 < K := by linarith
  let c : ℝ := 1 / (8 * (128 * K * M_L) ^ t)
  refine ⟨c, by positivity, fun d => ?_⟩
  obtain ⟨L, u, m, h2L_le, hu_desc, hm_pos, hq_ne, hr_cont, hr_bilip⟩ := hbilip d
  have hu_lt : u.left < u.right := u.left_lt_right
  have hu_len_eq : u.right - u.left = u.len := by linarith [u.right_eq_left_add_len]
  let r : ℝ → ℝ := fun x => p.eval x / q.eval x
  have hr_inj : Set.InjOn r u.Icc := by
    intro x hx y hy hxy
    have h0 : m * |x - y| ≤ |r x - r y| := (hr_bilip x hx y hy).1
    rw [hxy, sub_self, abs_zero] at h0
    have habs0 : |x - y| = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hm_pos) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  -- Image r '' u.Icc contains [min (r u.left) (r u.right), max (r u.left) (r u.right)]
  let y_lo : ℝ := min (r u.left) (r u.right)
  let y_hi : ℝ := max (r u.left) (r u.right)
  have hy_gap : m * u.len ≤ y_hi - y_lo := by
    have hdiff : y_hi - y_lo = |r u.right - r u.left| := by
      simp only [y_hi, y_lo]; rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [hdiff, ← hu_len_eq, ← abs_of_pos (sub_pos.mpr hu_lt)]
    exact (hr_bilip u.right ⟨hu_lt.le, le_rfl⟩ u.left ⟨le_rfl, hu_lt.le⟩).1
  have hy_lt : y_lo < y_hi := by linarith [mul_pos hm_pos u.len_pos]
  have hy_sub_img : Set.Icc y_lo y_hi ⊆ r '' u.Icc := by
    intro y hy
    rcases le_total (r u.left) (r u.right) with hlr | hrl
    · have hy' : y ∈ Set.Icc (r u.left) (r u.right) := by
        simpa [y_lo, y_hi, min_eq_left hlr, max_eq_right hlr] using hy
      exact intermediate_value_Icc hu_lt.le hr_cont hy'
    · have hy' : y ∈ Set.Icc (r u.right) (r u.left) := by
        simpa [y_lo, y_hi, min_eq_right hrl, max_eq_left hrl] using hy
      exact intermediate_value_Icc' hu_lt.le hr_cont hy'
  -- Pick dyadic interval W inside (y_lo, y_hi) with (y_hi - y_lo)/8 < W.len ≤ (y_hi - y_lo)/4
  obtain ⟨W, hW_sub, hW_gt, hW_le⟩ := exists_dyadic_subset_Ioo hy_lt
  obtain ⟨kW, AW, hAW_sub, hAW_U, hAW_val⟩ := hU W
  -- Extract optimal treeFlow on W
  let vW : ℝ := treeVal t AW W kW
  have hvW_nonneg : 0 ≤ vW := treeVal_nonneg t AW W kW
  let wW : Dyadic → ℝ := treeFlow t AW W kW vW
  -- All e ∈ AW have the same length η = W.len * 2⁻¹^kW
  let η : ℝ := (2 : ℝ) ^ (-(W.level + (kW : ℤ)))
  have hη_pos : 0 < η := by positivity
  have hη_eq : ∀ e ∈ AW, e.len = η := fun e he => by
    have hl := ((Dyadic.mem_desc_iff _ _ _).mp (hAW_sub he)).1
    simp only [Dyadic.len, η, hl]
  -- Pick uniform target level mTar for preimages inside u
  obtain ⟨mTar, hmTar_le, hmTar_gt⟩ :=
    exists_zpow_two_bracket (show 0 < η / (4 * K * m) by positivity)
  have hmTar_ge_u : u.level ≤ mTar := by
    have hη_le_W : η ≤ W.len := by
      simp only [η, Dyadic.len]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hW_le_Km : W.len ≤ K * m * u.len := by
      have h1 : y_hi - y_lo ≤ K * m * u.len := by
        have hdiff : y_hi - y_lo = |r u.right - r u.left| := by
          simp only [y_hi, y_lo]; rw [max_sub_min_eq_abs, abs_sub_comm]
        rw [hdiff, ← hu_len_eq, ← abs_of_pos (sub_pos.mpr hu_lt)]
        exact (hr_bilip u.right ⟨hu_lt.le, le_rfl⟩ u.left ⟨le_rfl, hu_lt.le⟩).2
      linarith
    have hlen_le : (2 : ℝ) ^ (-mTar) ≤ u.len := by
      have hdiv : η / (4 * K * m) ≤ u.len := by
        rw [div_le_iff₀ (by positivity)]
        have hkm : 0 ≤ K * m * u.len := mul_nonneg (mul_nonneg hK_pos.le hm_pos.le) u.len_pos.le
        linarith [hη_le_W, hW_le_Km]
      exact hmTar_le.trans hdiv
    by_contra hlt
    push Not at hlt
    have : u.len < (2 : ℝ) ^ (-mTar) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    linarith
  have hmTar_ge_d : d.level ≤ mTar := by
    have := ((Dyadic.mem_desc_iff _ _ _).mp hu_desc).1
    omega
  let kTar : ℕ := (mTar - d.level).toNat
  have hkTar : d.level + (kTar : ℤ) = mTar := by
    have : (kTar : ℤ) = mTar - d.level := Int.toNat_of_nonneg (by omega)
    omega
  -- For each e ∈ AW, choose a dyadic interval f_e at level mTar strictly inside r⁻¹(e.Ioo) ∩ u.Icc
  have hpre_ex : ∀ e ∈ AW, ∃ f : Dyadic,
      f.level = mTar ∧ f ∈ d.desc kTar ∧ f.Icc ⊆ u.Icc ∧ ∀ x ∈ f.Icc, r x ∈ e.Ioo := by
    intro e he
    have he_sub_W : e.Icc ⊆ W.Icc := Dyadic.Icc_subset_of_mem_desc (hAW_sub he)
    have he_sub_img : e.Icc ⊆ r '' u.Icc :=
      he_sub_W.trans ((hW_sub.trans Set.Ioo_subset_Icc_self).trans hy_sub_img)
    obtain ⟨xa, hxa_u, hxa_eq⟩ := he_sub_img ⟨le_rfl, e.left_lt_right.le⟩
    obtain ⟨xb, hxb_u, hxb_eq⟩ := he_sub_img ⟨e.left_lt_right.le, le_rfl⟩
    let α : ℝ := min xa xb
    let β : ℝ := max xa xb
    have hαβ_sub : Set.Icc α β ⊆ u.Icc := fun x hx =>
      ⟨(le_min hxa_u.1 hxb_u.1).trans hx.1, hx.2.trans (max_le hxa_u.2 hxb_u.2)⟩
    have hαβ_gap : η / (K * m) ≤ β - α := by
      have h1 : |r xb - r xa| ≤ K * m * |xb - xa| := (hr_bilip xb hxb_u xa hxa_u).2
      rw [hxb_eq, hxa_eq, show e.right - e.left = η by linarith [e.right_eq_left_add_len, hη_eq e he],
        abs_of_pos hη_pos,
        show |xb - xa| = β - α by dsimp only [α, β]; rw [← max_sub_min_eq_abs, max_comm, min_comm]] at h1
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hα_lt_β : α < β := by linarith [show 0 < η / (K * m) by positivity]
    -- Pick dyadic interval f at level mTar strictly inside (α, β)
    let j : ℤ := ⌊α / (2 : ℝ) ^ (-mTar)⌋ + 1
    let f : Dyadic := ⟨mTar, j⟩
    have hflen : f.len = (2 : ℝ) ^ (-mTar) := rfl
    have hf_in_oo : f.Icc ⊆ Set.Ioo α β := by
      intro x ⟨hx1, hx2⟩
      have hleft_gt : α < f.left := by
        have hfl := Int.lt_floor_add_one (α / f.len)
        have h1 : α / f.len < (j : ℝ) := by simp only [j, hflen]; push_cast; exact hfl
        simpa [Dyadic.left] using (div_lt_iff₀ f.len_pos).mp h1
      have hleft_le : f.left ≤ α + f.len := by
        have hfl := Int.floor_le (α / f.len)
        have hmul : ((⌊α / f.len⌋ : ℤ) : ℝ) * f.len ≤ α := (le_div_iff₀ f.len_pos).mp hfl
        have hj : f.left = ((⌊α / f.len⌋ : ℤ) : ℝ) * f.len + f.len := by
          simp only [Dyadic.left, f, j, hflen]; push_cast; ring
        linarith
      have hright_lt : f.right < β := by
        rw [f.right_eq_left_add_len]
        have h2f : 2 * f.len ≤ η / (2 * K * m) := by
          have heq : 2 * (η / (4 * K * m)) = η / (2 * K * m) := by ring
          linarith [hmTar_le, hflen]
        have h4 : η / (2 * K * m) < η / (K * m) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hpos : 0 < η * (K * m) := by positivity
          linarith
        linarith
      exact ⟨lt_of_lt_of_le hleft_gt hx1, lt_of_le_of_lt hx2 hright_lt⟩
    have hf_sub_u : f.Icc ⊆ u.Icc := (hf_in_oo.trans Set.Ioo_subset_Icc_self).trans hαβ_sub
    have hf_desc : f ∈ d.desc kTar := by
      have hf_in_d : f.left ∈ d.Ico := by
        have hfu : f.left ∈ u.Icc := hf_sub_u ⟨le_rfl, f.left_lt_right.le⟩
        have hfd : f.left ∈ d.Icc := Dyadic.Icc_subset_of_mem_desc hu_desc hfu
        refine ⟨hfd.1, ?_⟩
        have hfr : f.right ≤ d.right :=
          (Dyadic.Icc_subset_of_mem_desc hu_desc (hf_sub_u ⟨f.left_lt_right.le, le_rfl⟩)).2
        linarith [f.left_lt_right]
      have hmem := Dyadic.mem_desc_of_left_mem_Ico (d := d) (e := f) hmTar_ge_d hf_in_d
      simpa [kTar, f] using hmem
    have hf_maps : ∀ x ∈ f.Icc, r x ∈ e.Ioo := by
      intro x hx
      have hx_oo : x ∈ Set.Ioo α β := hf_in_oo hx
      have hx_u : x ∈ u.Icc := hf_sub_u hx
      have hne_a : r x ≠ e.left := by
        intro heq
        have hxxa : x = xa := hr_inj hx_u hxa_u (heq.trans hxa_eq.symm)
        have : α ≤ xa := min_le_left _ _
        have : xa ≤ β := le_max_left _ _
        rcases le_total xa xb with h | h
        · have : α = xa := min_eq_left h; linarith [hx_oo.1]
        · have : β = xa := max_eq_left h; linarith [hx_oo.2]
      have hne_b : r x ≠ e.right := by
        intro heq
        have hxxb : x = xb := hr_inj hx_u hxb_u (heq.trans hxb_eq.symm)
        rcases le_total xa xb with h | h
        · have : β = xb := max_eq_right h; linarith [hx_oo.2]
        · have : α = xb := min_eq_right h; linarith [hx_oo.1]
      -- By IVT + injectivity of r on [α, β], r x must lie strictly between e.left and e.right
      constructor
      · by_contra hle
        push Not at hle
        have hlt_a : r x < e.left := lt_of_le_of_ne hle hne_a
        have hr_cont' : ContinuousOn r (Set.Icc α β) := hr_cont.mono hαβ_sub
        rcases le_total xa xb with h | h
        · have hβ_eq : β = xb := max_eq_right h
          have hsub_x : Set.Icc x xb ⊆ Set.Icc α β := fun z hz => ⟨hx_oo.1.le.trans hz.1, by linarith [hz.2]⟩
          have hmem_a : e.left ∈ Set.Icc (r x) (r xb) := ⟨hlt_a.le, by rw [hxb_eq]; exact e.left_lt_right.le⟩
          obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc (by linarith [hx_oo.2]) (hr_cont'.mono hsub_x) hmem_a
          have hzx : z = xa := hr_inj (hαβ_sub (hsub_x hz_icc)) hxa_u (hz_eq.trans hxa_eq.symm)
          have hα_eq : α = xa := min_eq_left h
          linarith [hx_oo.1, hz_icc.1]
        · have hα_eq : α = xb := min_eq_right h
          have hsub_x : Set.Icc xb x ⊆ Set.Icc α β := fun z hz => ⟨by linarith [hz.1], hz.2.trans hx_oo.2.le⟩
          have hmem_a : e.left ∈ Set.Icc (r x) (r xb) := ⟨hlt_a.le, by rw [hxb_eq]; exact e.left_lt_right.le⟩
          obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc' (by linarith [hx_oo.1]) (hr_cont'.mono hsub_x) hmem_a
          have hzx : z = xa := hr_inj (hαβ_sub (hsub_x hz_icc)) hxa_u (hz_eq.trans hxa_eq.symm)
          have hβ_eq : β = xa := max_eq_left h
          linarith [hx_oo.2, hz_icc.2]
      · by_contra hge
        push Not at hge
        have hgt_b : e.right < r x := lt_of_le_of_ne hge hne_b.symm
        have hr_cont' : ContinuousOn r (Set.Icc α β) := hr_cont.mono hαβ_sub
        rcases le_total xa xb with h | h
        · have hα_eq : α = xa := min_eq_left h
          have hsub_x : Set.Icc xa x ⊆ Set.Icc α β := fun z hz => ⟨by linarith [hz.1], hz.2.trans hx_oo.2.le⟩
          have hmem_b : e.right ∈ Set.Icc (r xa) (r x) := ⟨by rw [hxa_eq]; exact e.left_lt_right.le, hgt_b.le⟩
          obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc (by linarith [hx_oo.1]) (hr_cont'.mono hsub_x) hmem_b
          have hzx : z = xb := hr_inj (hαβ_sub (hsub_x hz_icc)) hxb_u (hz_eq.trans hxb_eq.symm)
          have hβ_eq : β = xb := max_eq_right h
          linarith [hx_oo.2, hz_icc.2]
        · have hβ_eq : β = xa := max_eq_left h
          have hsub_x : Set.Icc x xa ⊆ Set.Icc α β := fun z hz => ⟨hx_oo.1.le.trans hz.1, by linarith [hz.2]⟩
          have hmem_b : e.right ∈ Set.Icc (r xa) (r x) := ⟨by rw [hxa_eq]; exact e.left_lt_right.le, hgt_b.le⟩
          obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc' (by linarith [hx_oo.2]) (hr_cont'.mono hsub_x) hmem_b
          have hzx : z = xb := hr_inj (hαβ_sub (hsub_x hz_icc)) hxb_u (hz_eq.trans hxb_eq.symm)
          have hα_eq : α = xb := min_eq_right h
          linarith [hx_oo.1, hz_icc.1]
    exact ⟨f, rfl, hf_desc, hf_sub_u, hf_maps⟩
  choose fOf hfOf_lvl hfOf_desc hfOf_u hfOf_maps using fun e : {e // e ∈ AW} => hpre_ex e.1 e.2
  have hfOf_inj : Function.Injective fOf := by
    intro e₁ e₂ hEq
    by_contra hne
    have hne_val : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    have hl₁ := ((Dyadic.mem_desc_iff _ _ _).mp (hAW_sub e₁.2)).1
    have hl₂ := ((Dyadic.mem_desc_iff _ _ _).mp (hAW_sub e₂.2)).1
    have hdisj := Dyadic.disjoint_Ioo_of_same_level (hl₁.trans hl₂.symm) hne_val
    have hx₁ := hfOf_maps e₁ (fOf e₁).left ⟨le_rfl, (fOf e₁).left_lt_right.le⟩
    have hx₂ := hfOf_maps e₂ (fOf e₁).left (by rw [hEq]; exact ⟨le_rfl, (fOf e₂).left_lt_right.le⟩)
    exact Set.disjoint_left.mp hdisj hx₁ hx₂
  let Ad : Finset Dyadic := AW.attach.image fOf
  refine ⟨kTar, Ad, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf
    exact hfOf_desc e
  · intro f hf
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hf
    intro x hx
    exact ⟨hq_ne x (hfOf_u e hx), hAW_U e.1 e.2 (Set.Ioo_subset_Icc_self (hfOf_maps e x hx))⟩
  · -- Transport treeFlow wW onto Ad via weak duality
    let Cscale : ℝ := 4 * (16 * K * m) ^ t
    have hCscale_pos : 0 < Cscale := by positivity
    let wD : Dyadic → ℝ := fun f =>
      ∑ e ∈ AW.attach, if fOf e = f then wW e.1 / Cscale else 0
    have hwD_supp : ∀ f ∈ d.desc kTar, f ∉ Ad → wD f = 0 := by
      intro f _ hfAd
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with heq
      · exact absurd (Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, heq⟩) hfAd
      · rfl
    have hwD_cap : ∀ j ≤ kTar, ∀ v ∈ d.desc j, ∑ f ∈ v.desc (kTar - j), wD f ≤ v.len ^ t := by
      intro j hj v hv
      have hv_pos : 0 < v.len := v.len_pos
      have hK_pos : 0 < K := by positivity
      -- Rewrite sum over v.desc (kTar - j) as sum over S_v = {e ∈ AW.attach | fOf e ∈ v.desc (kTar - j)}
      let Sv : Finset {e // e ∈ AW} := AW.attach.filter (fun e => fOf e ∈ v.desc (kTar - j))
      have hsum_eq : ∑ f ∈ v.desc (kTar - j), wD f = (∑ e ∈ Sv, wW e.1) / Cscale := by
        simp only [wD, Finset.sum_div]
        rw [Finset.sum_comm]
        have hinner : ∀ e ∈ AW.attach,
            (∑ f ∈ v.desc (kTar - j), if fOf e = f then wW e.1 / Cscale else 0) =
            if fOf e ∈ v.desc (kTar - j) then wW e.1 / Cscale else 0 := fun e _ =>
          Finset.sum_ite_eq (v.desc (kTar - j)) (fOf e) (fun _ => wW e.1 / Cscale)
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      rw [hsum_eq, div_le_iff₀ hCscale_pos]
      by_cases hSv_empty : Sv = ∅
      · rw [hSv_empty, Finset.sum_empty]
        exact mul_nonneg (Real.rpow_nonneg hv_pos.le t) hCscale_pos.le
      have hSv_ne : Sv.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSv_empty
      obtain ⟨e₀, he₀⟩ := hSv_ne
      have he₀_desc : fOf e₀ ∈ v.desc (kTar - j) := (Finset.mem_filter.mp he₀).2
      have hη_le_v : η ≤ 8 * K * m * v.len := by
        have hf_le_v : (fOf e₀).len ≤ v.len := by
          have hl := ((Dyadic.mem_desc_iff _ _ _).mp he₀_desc).1
          simp only [Dyadic.len, hl]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hflen : (fOf e₀).len = (2 : ℝ) ^ (-mTar) := by simp [Dyadic.len, hfOf_lvl e₀]
        have h1 : η / (4 * K * m) < 2 * (fOf e₀).len := by rw [hflen]; exact hmTar_gt
        have h2 : η < 8 * K * m * (fOf e₀).len := by
          have := (div_lt_iff₀ (by positivity)).mp h1
          linarith
        have h3 : 8 * K * m * (fOf e₀).len ≤ 8 * K * m * v.len :=
          mul_le_mul_of_nonneg_left hf_le_v (by positivity)
        linarith
      -- All e ∈ Sv have e.left within 9*K*m*v.len of y₀ = r (fOf e₀).left
      let y₀ : ℝ := r (fOf e₀).left
      have he_near : ∀ e ∈ Sv, |e.1.left - y₀| ≤ 9 * K * m * v.len := by
        intro e he
        have he_desc : fOf e ∈ v.desc (kTar - j) := (Finset.mem_filter.mp he).2
        have hx : (fOf e).left ∈ u.Icc := hfOf_u e ⟨le_rfl, (fOf e).left_lt_right.le⟩
        have hx₀ : (fOf e₀).left ∈ u.Icc := hfOf_u e₀ ⟨le_rfl, (fOf e₀).left_lt_right.le⟩
        have hxv : (fOf e).left ∈ v.Icc :=
          Dyadic.Icc_subset_of_mem_desc he_desc ⟨le_rfl, (fOf e).left_lt_right.le⟩
        have hx₀v : (fOf e₀).left ∈ v.Icc :=
          Dyadic.Icc_subset_of_mem_desc he₀_desc ⟨le_rfl, (fOf e₀).left_lt_right.le⟩
        have hxx₀ : |(fOf e).left - (fOf e₀).left| ≤ v.len := by
          rw [abs_le]
          exact ⟨by linarith [hxv.1, hx₀v.2, v.right_eq_left_add_len],
                 by linarith [hxv.2, hx₀v.1, v.right_eq_left_add_len]⟩
        have hrr₀ : |r (fOf e).left - y₀| ≤ K * m * v.len := by
          calc |r (fOf e).left - r (fOf e₀).left|
              ≤ K * m * |(fOf e).left - (fOf e₀).left| := (hr_bilip _ hx _ hx₀).2
            _ ≤ K * m * v.len := mul_le_mul_of_nonneg_left hxx₀ (by positivity)
        have hre_oo : r (fOf e).left ∈ e.1.Ioo := hfOf_maps e _ ⟨le_rfl, (fOf e).left_lt_right.le⟩
        have her : |e.1.left - r (fOf e).left| ≤ η := by
          rw [abs_le]
          have hlen_e : e.1.len = η := hη_eq e.1 e.2
          exact ⟨by linarith [hre_oo.2, e.1.right_eq_left_add_len],
                 by linarith [hre_oo.1, hη_pos]⟩
        calc |e.1.left - y₀| = |(e.1.left - r (fOf e).left) + (r (fOf e).left - y₀)| := by ring_nf
          _ ≤ |e.1.left - r (fOf e).left| + |r (fOf e).left - y₀| := abs_add_le _ _
          _ ≤ η + K * m * v.len := add_le_add her hrr₀
          _ ≤ 9 * K * m * v.len := by linarith
      -- Case split on whether W.len ≤ 16 * K * m * v.len
      by_cases hW_small : W.len ≤ 16 * K * m * v.len
      · have htot : ∑ e ∈ Sv, wW e.1 ≤ W.len ^ t := by
          have hsub_map : Sv.image Subtype.val ⊆ W.desc kW := fun e he => by
            obtain ⟨⟨e', he'⟩, _, rfl⟩ := Finset.mem_image.mp he
            exact hAW_sub he'
          calc ∑ e ∈ Sv, wW e.1
              = ∑ e ∈ Sv.image Subtype.val, wW e :=
                (Finset.sum_image (fun a _ b _ h => Subtype.ext h)).symm
            _ ≤ ∑ e ∈ W.desc kW, wW e :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_map
                  (fun f _ _ => treeFlow_nonneg t AW W kW hvW_nonneg f)
            _ = vW := sum_treeFlow t AW W kW hvW_nonneg le_rfl
            _ ≤ W.len ^ t := treeVal_le_len_rpow t AW W kW
        have hpow : W.len ^ t ≤ (16 * K * m) ^ t * v.len ^ t := by
          rw [← Real.mul_rpow (by positivity) hv_pos.le]
          exact Real.rpow_le_rpow W.len_pos.le (by linarith) ht0.le
        have h1 : (16 * K * m) ^ t * v.len ^ t ≤ v.len ^ t * Cscale := by
          simp only [Cscale]
          have : 0 ≤ (16 * K * m) ^ t * v.len ^ t :=
            mul_nonneg (Real.rpow_nonneg (by positivity) t) (Real.rpow_nonneg hv_pos.le t)
          linarith
        linarith
      · push Not at hW_small
        obtain ⟨ℓ, hℓ_le, hℓ_gt⟩ :=
          exists_zpow_two_bracket (show 0 < 16 * K * m * v.len by positivity)
        have hℓ_ge_W : W.level ≤ ℓ := by
          by_contra hlt; push Not at hlt
          have : W.len < (2 : ℝ) ^ (-ℓ) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
          linarith
        have hℓ_le_kW : ℓ ≤ W.level + (kW : ℤ) := by
          by_contra hgt; push Not at hgt
          have : (2 : ℝ) ^ (-ℓ) ≤ η / 2 := by
            have h1 : -ℓ ≤ -(W.level + (kW : ℤ)) - 1 := by omega
            calc (2 : ℝ) ^ (-ℓ) ≤ (2 : ℝ) ^ (-(W.level + (kW : ℤ)) - 1) :=
                  zpow_le_zpow_right₀ (by norm_num) h1
              _ = η / 2 := by
                  simp only [η, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          linarith
        obtain ⟨jW, hjW⟩ : ∃ jW : ℕ, (jW : ℤ) = ℓ - W.level :=
          ⟨(ℓ - W.level).toNat, Int.toNat_of_nonneg (by omega)⟩
        have hjW_le : jW ≤ kW := by omega
        obtain ⟨δℓ, hδℓ_eq, hδℓ_pos⟩ : ∃ δℓ : ℝ, δℓ = (2 : ℝ) ^ (-ℓ) ∧ 0 < δℓ :=
          ⟨(2 : ℝ) ^ (-ℓ), rfl, by positivity⟩
        obtain ⟨i₀, hi₀_le, hi₀_lt⟩ : ∃ i₀ : ℤ,
            (i₀ : ℝ) * δℓ ≤ y₀ - 9 * K * m * v.len ∧
            y₀ - 9 * K * m * v.len < ((i₀ + 1 : ℤ) : ℝ) * δℓ := by
          refine ⟨⌊(y₀ - 9 * K * m * v.len) / δℓ⌋,
            (le_div_iff₀ hδℓ_pos).mp (Int.floor_le _), ?_⟩
          have := (div_lt_iff₀ hδℓ_pos).mp (Int.lt_floor_add_one ((y₀ - 9 * K * m * v.len) / δℓ))
          push_cast; linarith
        let S4 : Finset ℤ := Finset.Icc i₀ (i₀ + 3)
        let covW : Finset Dyadic :=
          (S4.image (fun i => (⟨ℓ, i⟩ : Dyadic))).filter (fun w => w ∈ W.desc jW)
        have hcovW_card : covW.card ≤ 4 := by
          have hS4 : S4.card = 4 := by simp only [S4, Int.card_Icc]; omega
          calc covW.card
              ≤ (S4.image _).card := Finset.card_filter_le _ _
            _ ≤ S4.card := Finset.card_image_le
            _ ≤ 4 := by omega
        have hSv_sub : Sv.image Subtype.val ⊆ covW.biUnion (fun w => w.desc (kW - jW)) := by
          intro e he
          obtain ⟨⟨e', he'⟩, heSv, rfl⟩ := Finset.mem_image.mp he
          have he_descW : e' ∈ W.desc kW := hAW_sub he'
          have hnear := abs_le.mp (he_near ⟨e', he'⟩ heSv)
          obtain ⟨i_e, hie_le, hie_lt⟩ : ∃ i_e : ℤ,
              (i_e : ℝ) * δℓ ≤ e'.left ∧ e'.left < ((i_e + 1 : ℤ) : ℝ) * δℓ := by
            refine ⟨⌊e'.left / δℓ⌋, (le_div_iff₀ hδℓ_pos).mp (Int.floor_le _), ?_⟩
            have := (div_lt_iff₀ hδℓ_pos).mp (Int.lt_floor_add_one (e'.left / δℓ))
            push_cast; linarith
          have hi_lo : i₀ ≤ i_e := by
            have h1 : (i₀ : ℝ) * δℓ < ((i_e + 1 : ℤ) : ℝ) * δℓ := by linarith
            have h2 : (i₀ : ℝ) < ((i_e + 1 : ℤ) : ℝ) := lt_of_mul_lt_mul_right h1 hδℓ_pos.le
            have : i₀ < i_e + 1 := by exact_mod_cast h2
            omega
          have hi_hi : i_e ≤ i₀ + 3 := by
            have hspan : 18 * K * m * v.len < 3 * δℓ := by rw [hδℓ_eq]; linarith [hℓ_gt]
            have h1 : (i_e : ℝ) * δℓ < ((i₀ + 4 : ℤ) : ℝ) * δℓ := by
              push_cast at hi₀_lt ⊢; linarith
            have h2 : (i_e : ℝ) < ((i₀ + 4 : ℤ) : ℝ) := lt_of_mul_lt_mul_right h1 hδℓ_pos.le
            have : i_e < i₀ + 4 := by exact_mod_cast h2
            omega
          let w : Dyadic := ⟨ℓ, i_e⟩
          have hw_left : e'.left ∈ w.Ico := by
            constructor
            · change (i_e : ℝ) * (2 : ℝ) ^ (-ℓ) ≤ e'.left; rwa [← hδℓ_eq]
            · change e'.left < ((i_e + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-ℓ); rwa [← hδℓ_eq]
          have he_lvl : e'.level = W.level + (kW : ℤ) := ((Dyadic.mem_desc_iff _ _ _).mp he_descW).1
          have he_in_w : e' ∈ w.desc (kW - jW) := by
            have hwl_le : w.level ≤ e'.level := by change ℓ ≤ e'.level; omega
            have hm := Dyadic.mem_desc_of_left_mem_Ico (d := w) (e := e') hwl_le hw_left
            have hsub_eq : (e'.level - w.level).toNat = kW - jW := by
              change (e'.level - ℓ).toNat = kW - jW; omega
            rwa [hsub_eq] at hm
          have hw_in_W : w ∈ W.desc jW := by
            have hsplit_W : e' ∈ (W.desc jW).biUnion (fun w' => w'.desc (kW - jW)) := by
              rw [W.desc_biUnion, show jW + (kW - jW) = kW by omega]; exact he_descW
            obtain ⟨w', hw'W, hew'⟩ := Finset.mem_biUnion.mp hsplit_W
            have hw'_left : e'.left ∈ w'.Ico :=
              Dyadic.Ico_subset_of_mem_desc hew' ⟨le_rfl, e'.left_lt_right⟩
            have hw'_lvl : w'.level = ℓ := by
              have := ((Dyadic.mem_desc_iff _ _ _).mp hw'W).1; omega
            have hweq : w = w' := by
              by_contra hne
              exact Set.disjoint_left.mp (Dyadic.disjoint_Ico_of_same_level hw'_lvl.symm hne)
                hw_left hw'_left
            rwa [hweq]
          have hw_mem : w ∈ covW := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i_e, ?_, rfl⟩, hw_in_W⟩
            exact Finset.mem_Icc.mpr ⟨hi_lo, hi_hi⟩
          exact Finset.mem_biUnion.mpr ⟨w, hw_mem, he_in_w⟩
        calc ∑ e ∈ Sv, wW e.1
            = ∑ e ∈ Sv.image Subtype.val, wW e :=
              (Finset.sum_image (fun a _ b _ h => Subtype.ext h)).symm
          _ ≤ ∑ e ∈ covW.biUnion (fun w => w.desc (kW - jW)), wW e :=
              Finset.sum_le_sum_of_subset_of_nonneg hSv_sub
                (fun f _ _ => treeFlow_nonneg t AW W kW hvW_nonneg f)
          _ ≤ ∑ w ∈ covW, ∑ e ∈ w.desc (kW - jW), wW e :=
              finset_sum_biUnion_le covW (fun w => w.desc (kW - jW)) wW
                (fun f => treeFlow_nonneg t AW W kW hvW_nonneg f)
          _ ≤ ∑ w ∈ covW, w.len ^ t := Finset.sum_le_sum fun w hw =>
              sum_treeFlow_desc_le t AW W kW hvW_nonneg le_rfl jW hjW_le w (Finset.mem_filter.mp hw).2
          _ ≤ ∑ _w ∈ covW, (16 * K * m * v.len) ^ t := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hwlvl : w.level = ℓ := by
                have := ((Dyadic.mem_desc_iff _ _ _).mp (Finset.mem_filter.mp hw).2).1; omega
              have hwlen : w.len ≤ 16 * K * m * v.len := by simpa [Dyadic.len, hwlvl] using hℓ_le
              exact Real.rpow_le_rpow w.len_pos.le hwlen ht0.le
          _ = (covW.card : ℝ) * (16 * K * m * v.len) ^ t := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 4 * (16 * K * m * v.len) ^ t := by
              have h4 : (covW.card : ℝ) ≤ 4 := by exact_mod_cast hcovW_card
              exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by positivity) t)
          _ = v.len ^ t * Cscale := by
              rw [Real.mul_rpow (by positivity) hv_pos.le]
              simp only [Cscale]; ring
    -- Apply weak duality sum_le_treeVal to wD
    have hweak := sum_le_treeVal (t := t) (A := Ad) (d := d) (k := kTar) (w := wD) hwD_supp hwD_cap
    -- Compute total weight ∑ f ∈ d.desc kTar, wD f = vW / Cscale
    have htotal : ∑ f ∈ d.desc kTar, wD f = vW / Cscale := by
      have h1 : ∑ f ∈ d.desc kTar, wD f = ∑ e ∈ AW.attach, (wW e.1 / Cscale) := by
        simp only [wD]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [hfOf_desc e]
      have h2 : ∑ e ∈ AW.attach, wW e.1 = vW := by
        rw [Finset.sum_attach (f := wW)]
        have hsub_eq : ∑ e ∈ AW, wW e = ∑ e ∈ W.desc kW, wW e := by
          refine Finset.sum_subset hAW_sub fun e _ heAW => ?_
          exact treeFlow_eq_zero_of_not_mem_A t AW W kW hvW_nonneg le_rfl heAW
        rw [hsub_eq]
        exact sum_treeFlow t AW W kW hvW_nonneg le_rfl
      rw [h1, ← Finset.sum_div, h2]
    -- Compare vW / Cscale with c * d.len ^ t
    have hd_pos : 0 < d.len := d.len_pos
    have hW_lower : m * d.len / (8 * M_L) ≤ W.len := by
      have hdu : d.len = (2 : ℝ) ^ L * u.len := Dyadic.len_eq_pow_mul_of_mem_desc hu_desc
      have hu_ge : d.len / M_L ≤ u.len := by
        rw [div_le_iff₀ hML_pos, hdu, mul_comm u.len M_L]
        exact mul_le_mul_of_nonneg_right h2L_le u.len_pos.le
      have h1 : m * (d.len / M_L) / 8 ≤ (y_hi - y_lo) / 8 := by
        have : m * (d.len / M_L) ≤ m * u.len := mul_le_mul_of_nonneg_left hu_ge hm_pos.le
        linarith
      have h2 : m * d.len / (8 * M_L) = m * (d.len / M_L) / 8 := by ring
      linarith
    have hW_rpow : (m * d.len / (8 * M_L)) ^ t ≤ W.len ^ t :=
      Real.rpow_le_rpow (by positivity) hW_lower ht0.le
    have hfin : c * d.len ^ t ≤ vW / Cscale := by
      have h1 : (1 / 2) * (m * d.len / (8 * M_L)) ^ t ≤ vW := by linarith
      have h2 : ((1 / 2) * (m * d.len / (8 * M_L)) ^ t) / Cscale ≤ vW / Cscale :=
        div_le_div_of_nonneg_right h1 hCscale_pos.le
      refine le_trans ?_ h2
      have hnum_rpow : (m * d.len / (8 * M_L)) ^ t =
          m ^ t * d.len ^ t / (8 * M_L) ^ t := by
        rw [Real.div_rpow (mul_nonneg hm_pos.le hd_pos.le) (by positivity),
          Real.mul_rpow hm_pos.le hd_pos.le]
      have hC_rpow : Cscale = 4 * (16 * K) ^ t * m ^ t := by
        simp only [Cscale]
        rw [Real.mul_rpow (by positivity) hm_pos.le]
        ring
      have h128 : (8 * M_L) ^ t * (16 * K) ^ t = (128 * K * M_L) ^ t := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
      rw [hnum_rpow, hC_rpow]
      simp only [c]
      have hm_t_ne : m ^ t ≠ 0 := (Real.rpow_pos_of_pos hm_pos t).ne'
      have h8M_ne : (8 * M_L) ^ t ≠ 0 := (Real.rpow_pos_of_pos (by positivity) t).ne'
      have h16K_ne : (16 * K) ^ t ≠ 0 := (Real.rpow_pos_of_pos (by positivity) t).ne'
      rw [← h128]
      field_simp
      norm_num
    linarith

/-! ### Section 10: Countable Intersections of High-Density Open Sets -/

private lemma Dyadic.Ico_subset_of_inter {d₁ d₂ : Dyadic}
    (hne : (d₁.Ico ∩ d₂.Ico).Nonempty) (hl : d₁.level ≤ d₂.level) :
    d₂.Ico ⊆ d₁.Ico := by
  obtain ⟨x, hx1, hx2⟩ := hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = d₂.level - d₁.level :=
    ⟨(d₂.level - d₁.level).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hlen : d₁.len = (2 : ℝ) ^ k * d₂.len := by
    simp only [Dyadic.len]
    rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have hpos : 0 < d₂.len := d₂.len_pos
  have h1 : (d₁.idx : ℝ) * (2 : ℝ) ^ k * d₂.len ≤ x := by
    have := hx1.1; unfold Dyadic.left at this; rw [hlen] at this; linarith
  have h2 : x < ((d₁.idx + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k * d₂.len := by
    have := hx1.2; unfold Dyadic.right at this; rw [hlen] at this; linarith
  have h3 : (d₂.idx : ℝ) * d₂.len ≤ x := hx2.1
  have h4 : x < ((d₂.idx + 1 : ℤ) : ℝ) * d₂.len := hx2.2
  have hloR : (d₁.idx : ℝ) * (2 : ℝ) ^ k < ((d₂.idx + 1 : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_right (by linarith) hpos.le
  have hhiR : (d₂.idx : ℝ) < ((d₁.idx + 1 : ℤ) : ℝ) * (2 : ℝ) ^ k :=
    lt_of_mul_lt_mul_right (by linarith) hpos.le
  have hloZ : d₁.idx * (2 : ℤ) ^ k < d₂.idx + 1 := by exact_mod_cast hloR
  have hhiZ : d₂.idx < (d₁.idx + 1) * (2 : ℤ) ^ k := by exact_mod_cast hhiR
  have hmem : d₂ ∈ d₁.desc k := (Dyadic.mem_desc_iff d₁ d₂ k).mpr ⟨by omega, by omega, hhiZ⟩
  exact Dyadic.Ico_subset_of_mem_desc hmem

private lemma cantorLevelStep {t ε : ℝ} (ht1 : t ≤ 1) (hε1 : ε < 1)
    {V : Set ℝ} (hV : HasNetDensity t (1 - ε) V)
    (C : Finset Dyadic) (μ : Dyadic → ℝ)
    (hdisj : (C : Set Dyadic).PairwiseDisjoint Dyadic.Ico)
    (hμ0 : ∀ d, 0 ≤ μ d)
    (hμ_frost : ∀ E : Dyadic, ∑ d ∈ C.filter (fun d => d.Ico ⊆ E.Ico), μ d ≤ E.len ^ t) :
    ∃ (C' : Finset Dyadic) (μ' : Dyadic → ℝ),
      (∀ e ∈ C', ∃ d ∈ C, d.level + 1 ≤ e.level ∧ e.Icc ⊆ d.Icc ∧ e.Ico ⊆ d.Ico) ∧
      (∀ e ∈ C', e.Icc ⊆ V) ∧
      (C' : Set Dyadic).PairwiseDisjoint Dyadic.Ico ∧
      (∀ e, 0 ≤ μ' e) ∧
      (1 - ε) * (∑ d ∈ C, μ d) ≤ ∑ e ∈ C', μ' e ∧
      (∀ E : Dyadic, ∑ e ∈ C'.filter (fun e => e.Ico ⊆ E.Ico), μ' e ≤ E.len ^ t) := by
  have hstep : ∀ d : Dyadic, ∃ k A, 1 ≤ k ∧ A ⊆ d.desc k ∧ (∀ e ∈ A, e.Icc ⊆ V) ∧
      (1 - ε) * d.len ^ t ≤ treeVal t A d k := fun d => by
    obtain ⟨k, hk, A, h1, h2, h3⟩ := hasNetDensity_step_ge_one ht1 hV d
    exact ⟨k, A, hk, h1, h2, h3⟩
  choose kd Ad hkd1 hAd_sub hAd_V hAd_val using hstep
  let C' : Finset Dyadic := C.biUnion Ad
  let μ' : Dyadic → ℝ := fun e =>
    ∑ d ∈ C, (μ d / d.len ^ t) * treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e
  have hμ_le_len : ∀ d ∈ C, μ d ≤ d.len ^ t := fun d hd => by
    have h1 := hμ_frost d
    have hmem : d ∈ C.filter (fun x => x.Ico ⊆ d.Ico) := Finset.mem_filter.mpr ⟨hd, Subset.rfl⟩
    have h2 : μ d ≤ ∑ x ∈ C.filter (fun x => x.Ico ⊆ d.Ico), μ x :=
      Finset.single_le_sum (fun x _ => hμ0 x) hmem
    exact h2.trans h1
  have hAd_disj : ∀ d₁ ∈ C, ∀ d₂ ∈ C, d₁ ≠ d₂ → Disjoint (Ad d₁) (Ad d₂) := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 : e.Ico ⊆ d₁.Ico := Dyadic.Ico_subset_of_mem_desc (hAd_sub d₁ he₁)
    have h2 : e.Ico ⊆ d₂.Ico := Dyadic.Ico_subset_of_mem_desc (hAd_sub d₂ he₂)
    exact Set.disjoint_left.mp (hdisj hd₁ hd₂ hne) (h1 ⟨le_rfl, e.left_lt_right⟩)
      (h2 ⟨le_rfl, e.left_lt_right⟩)
  refine ⟨C', μ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨d, hdC, hed⟩ := Finset.mem_biUnion.mp he
    have hdesc := hAd_sub d hed
    have hl := ((Dyadic.mem_desc_iff _ _ _).mp hdesc).1
    have hk := hkd1 d
    exact ⟨d, hdC, by omega, Dyadic.Icc_subset_of_mem_desc hdesc,
      Dyadic.Ico_subset_of_mem_desc hdesc⟩
  · intro e he
    obtain ⟨d, _, hed⟩ := Finset.mem_biUnion.mp he
    exact hAd_V d e hed
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨d₁, hd₁, hed₁⟩ := Finset.mem_biUnion.mp he₁
    obtain ⟨d₂, hd₂, hed₂⟩ := Finset.mem_biUnion.mp he₂
    by_cases hdeq : d₁ = d₂
    · subst hdeq
      have hl₁ := ((Dyadic.mem_desc_iff _ _ _).mp (hAd_sub d₁ hed₁)).1
      have hl₂ := ((Dyadic.mem_desc_iff _ _ _).mp (hAd_sub d₁ hed₂)).1
      exact Dyadic.disjoint_Ico_of_same_level (hl₁.trans hl₂.symm) hne
    · exact (hdisj hd₁ hd₂ hdeq).mono
        (Dyadic.Ico_subset_of_mem_desc (hAd_sub d₁ hed₁))
        (Dyadic.Ico_subset_of_mem_desc (hAd_sub d₂ hed₂))
  · intro e
    refine Finset.sum_nonneg fun d _ => mul_nonneg
      (div_nonneg (hμ0 d) (Real.rpow_nonneg d.len_pos.le t))
      (treeFlow_nonneg t (Ad d) d (kd d) (treeVal_nonneg t (Ad d) d (kd d)) e)
  · -- Total mass ≥ (1 - ε) * ∑ d ∈ C, μ d
    have hsum_eq : ∑ e ∈ C', μ' e =
        ∑ d ∈ C, (μ d / d.len ^ t) * treeVal t (Ad d) d (kd d) := by
      simp only [μ']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hdC => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hsub1 : Ad d ⊆ C' := fun e he => Finset.mem_biUnion.mpr ⟨d, hdC, he⟩
      have h1 : ∑ e ∈ C', treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e =
          ∑ e ∈ Ad d, treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e := by
        refine (Finset.sum_subset hsub1 fun e _ heNot => ?_).symm
        exact treeFlow_eq_zero_of_not_mem_A t (Ad d) d (kd d)
          (treeVal_nonneg _ _ _ _) le_rfl heNot
      have h2 : ∑ e ∈ Ad d, treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e =
          ∑ e ∈ d.desc (kd d), treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e := by
        refine Finset.sum_subset (hAd_sub d) fun e _ heNot => ?_
        exact treeFlow_eq_zero_of_not_mem_A t (Ad d) d (kd d)
          (treeVal_nonneg _ _ _ _) le_rfl heNot
      rw [h1, h2]
      exact sum_treeFlow t (Ad d) d (kd d) (treeVal_nonneg _ _ _ _) le_rfl
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hdC => ?_
    have hdt_pos : 0 < d.len ^ t := Real.rpow_pos_of_pos d.len_pos t
    have h1 : (μ d / d.len ^ t) * ((1 - ε) * d.len ^ t) ≤
        (μ d / d.len ^ t) * treeVal t (Ad d) d (kd d) :=
      mul_le_mul_of_nonneg_left (hAd_val d) (div_nonneg (hμ0 d) hdt_pos.le)
    have h2 : (μ d / d.len ^ t) * ((1 - ε) * d.len ^ t) = (1 - ε) * μ d := by
      field_simp [hdt_pos.ne']
    linarith
  · -- Frostman preservation for every E : Dyadic
    intro E
    have hsum_split : ∑ e ∈ C'.filter (fun e => e.Ico ⊆ E.Ico), μ' e =
        ∑ d ∈ C, (μ d / d.len ^ t) *
          ∑ e ∈ (Ad d).filter (fun e => e.Ico ⊆ E.Ico),
            treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e := by
      simp only [μ']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hdC => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hsub : (Ad d).filter (fun e => e.Ico ⊆ E.Ico) ⊆
          C'.filter (fun e => e.Ico ⊆ E.Ico) :=
        Finset.filter_subset_filter _ (fun e he => Finset.mem_biUnion.mpr ⟨d, hdC, he⟩)
      refine (Finset.sum_subset hsub fun e heC' heNot => ?_).symm
      have heNotA : e ∉ Ad d := by
        intro hA
        exact heNot (Finset.mem_filter.mpr ⟨hA, (Finset.mem_filter.mp heC').2⟩)
      exact treeFlow_eq_zero_of_not_mem_A t (Ad d) d (kd d)
        (treeVal_nonneg _ _ _ _) le_rfl heNotA
    rw [hsum_split]
    by_cases hbig : ∃ d₀ ∈ C, d₀.level < E.level ∧ E.Ico ⊆ d₀.Ico
    · obtain ⟨d₀, hd₀C, hd₀_lt, hEd₀⟩ := hbig
      have hothers : ∀ d ∈ C, d ≠ d₀ →
          ∑ e ∈ (Ad d).filter (fun e => e.Ico ⊆ E.Ico),
            treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e = 0 := by
        intro d hdC hne
        refine Finset.sum_eq_zero fun e he => ?_
        rw [Finset.mem_filter] at he
        have hed : e.Ico ⊆ d.Ico := Dyadic.Ico_subset_of_mem_desc (hAd_sub d he.1)
        have heE : e.Ico ⊆ E.Ico := he.2
        have hx : e.left ∈ d.Ico ∩ d₀.Ico :=
          ⟨hed ⟨le_rfl, e.left_lt_right⟩, hEd₀ (heE ⟨le_rfl, e.left_lt_right⟩)⟩
        exact absurd hx.2 (Set.disjoint_left.mp (hdisj hdC hd₀C hne) hx.1)
      have hsingle : (∑ d ∈ C, (μ d / d.len ^ t) *
            ∑ e ∈ (Ad d).filter (fun e => e.Ico ⊆ E.Ico),
              treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e) =
          (μ d₀ / d₀.len ^ t) *
            ∑ e ∈ (Ad d₀).filter (fun e => e.Ico ⊆ E.Ico),
              treeFlow t (Ad d₀) d₀ (kd d₀) (treeVal t (Ad d₀) d₀ (kd d₀)) e := by
        rw [Finset.sum_eq_single d₀]
        · intro d hdC hne; rw [hothers d hdC hne, mul_zero]
        · intro hnot; exact absurd hd₀C hnot
      rw [hsingle]
      have hratio : μ d₀ / d₀.len ^ t ≤ 1 :=
        (div_le_one (Real.rpow_pos_of_pos d₀.len_pos t)).mpr (hμ_le_len d₀ hd₀C)
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = E.level - d₀.level :=
        ⟨(E.level - d₀.level).toNat, Int.toNat_of_nonneg (by omega)⟩
      by_cases hjk : j ≤ kd d₀
      · have hE_desc : E ∈ d₀.desc j := by
          have hm := Dyadic.mem_desc_of_left_mem_Ico (d := d₀) (e := E) (by omega)
            (hEd₀ ⟨le_rfl, E.left_lt_right⟩)
          have heq : (E.level - d₀.level).toNat = j := by omega
          rwa [heq] at hm
        have hsub_E : (Ad d₀).filter (fun e => e.Ico ⊆ E.Ico) ⊆ E.desc (kd d₀ - j) := by
          intro e he
          rw [Finset.mem_filter] at he
          have helvl : e.level = d₀.level + (kd d₀ : ℤ) :=
            ((Dyadic.mem_desc_iff _ _ _).mp (hAd_sub d₀ he.1)).1
          have hm := Dyadic.mem_desc_of_left_mem_Ico (d := E) (e := e) (by omega)
            (he.2 ⟨le_rfl, e.left_lt_right⟩)
          have heq : (e.level - E.level).toNat = kd d₀ - j := by omega
          rwa [heq] at hm
        have hflow_le : ∑ e ∈ (Ad d₀).filter (fun e => e.Ico ⊆ E.Ico),
              treeFlow t (Ad d₀) d₀ (kd d₀) (treeVal t (Ad d₀) d₀ (kd d₀)) e ≤ E.len ^ t := by
          calc ∑ e ∈ (Ad d₀).filter (fun e => e.Ico ⊆ E.Ico),
                treeFlow t (Ad d₀) d₀ (kd d₀) (treeVal t (Ad d₀) d₀ (kd d₀)) e
              ≤ ∑ e ∈ E.desc (kd d₀ - j),
                treeFlow t (Ad d₀) d₀ (kd d₀) (treeVal t (Ad d₀) d₀ (kd d₀)) e :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_E
                  (fun f _ _ => treeFlow_nonneg _ _ _ _ (treeVal_nonneg _ _ _ _) f)
            _ ≤ E.len ^ t :=
                sum_treeFlow_desc_le t (Ad d₀) d₀ (kd d₀) (treeVal_nonneg _ _ _ _) le_rfl
                  j hjk E hE_desc
        have hflow0 : 0 ≤ ∑ e ∈ (Ad d₀).filter (fun e => e.Ico ⊆ E.Ico),
            treeFlow t (Ad d₀) d₀ (kd d₀) (treeVal t (Ad d₀) d₀ (kd d₀)) e :=
          Finset.sum_nonneg fun e _ => treeFlow_nonneg _ _ _ _ (treeVal_nonneg _ _ _ _) e
        calc (μ d₀ / d₀.len ^ t) * _
            ≤ 1 * E.len ^ t := mul_le_mul hratio hflow_le hflow0 zero_le_one
          _ = E.len ^ t := one_mul _
      · push Not at hjk
        have hempty : (Ad d₀).filter (fun e => e.Ico ⊆ E.Ico) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he hsub
          have helvl := ((Dyadic.mem_desc_iff _ _ _).mp (hAd_sub d₀ he)).1
          have hle := Dyadic.level_le_of_Ico_subset hsub
          omega
        rw [hempty, Finset.sum_empty, mul_zero]
        exact Real.rpow_nonneg E.len_pos.le t
    · push Not at hbig
      have hterm : ∀ d ∈ C,
          (μ d / d.len ^ t) *
            ∑ e ∈ (Ad d).filter (fun e => e.Ico ⊆ E.Ico),
              treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e ≤
          if d.Ico ⊆ E.Ico then μ d else 0 := by
        intro d hdC
        split_ifs with hdE
        · have hflow_le : ∑ e ∈ (Ad d).filter (fun e => e.Ico ⊆ E.Ico),
              treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e ≤ d.len ^ t := by
            calc ∑ e ∈ (Ad d).filter (fun e => e.Ico ⊆ E.Ico),
                  treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e
                ≤ ∑ e ∈ d.desc (kd d),
                  treeFlow t (Ad d) d (kd d) (treeVal t (Ad d) d (kd d)) e :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    ((Finset.filter_subset _ _).trans (hAd_sub d))
                    (fun f _ _ => treeFlow_nonneg _ _ _ _ (treeVal_nonneg _ _ _ _) f)
              _ = treeVal t (Ad d) d (kd d) :=
                  sum_treeFlow t (Ad d) d (kd d) (treeVal_nonneg _ _ _ _) le_rfl
              _ ≤ d.len ^ t := treeVal_le_len_rpow _ _ _ _
          have hdt_pos : 0 < d.len ^ t := Real.rpow_pos_of_pos d.len_pos t
          calc (μ d / d.len ^ t) * _
              ≤ (μ d / d.len ^ t) * d.len ^ t :=
                mul_le_mul_of_nonneg_left hflow_le (div_nonneg (hμ0 d) hdt_pos.le)
            _ = μ d := div_mul_cancel₀ _ hdt_pos.ne'
        · have hempty : (Ad d).filter (fun e => e.Ico ⊆ E.Ico) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e he heE
            have hed : e.Ico ⊆ d.Ico := Dyadic.Ico_subset_of_mem_desc (hAd_sub d he)
            have hne : (d.Ico ∩ E.Ico).Nonempty :=
              ⟨e.left, hed ⟨le_rfl, e.left_lt_right⟩, heE ⟨le_rfl, e.left_lt_right⟩⟩
            rcases lt_or_ge d.level E.level with hlt | hge
            · exact hbig d hdC hlt (Dyadic.Ico_subset_of_inter hne hlt.le)
            · exact hdE (Dyadic.Ico_subset_of_inter (Set.inter_comm d.Ico E.Ico ▸ hne) hge)
          rw [hempty, Finset.sum_empty, mul_zero]
      calc ∑ d ∈ C, _ ≤ ∑ d ∈ C, (if d.Ico ⊆ E.Ico then μ d else 0) := Finset.sum_le_sum hterm
        _ = ∑ d ∈ C.filter (fun d => d.Ico ⊆ E.Ico), μ d := (Finset.sum_filter _ _).symm
        _ ≤ E.len ^ t := hμ_frost E

private lemma one_sub_sum_le_prod (ε : ℕ → ℝ) (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) (n : ℕ) :
    1 - ∑ k ∈ Finset.range n, ε k ≤ ∏ k ∈ Finset.range n, (1 - ε k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hε0 := h0 n
    have hε1 := h1 n
    have hprod0 : 0 ≤ ∏ k ∈ Finset.range n, (1 - ε k) :=
      Finset.prod_nonneg fun k _ => by linarith [h1 k]
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range n, ε k := Finset.sum_nonneg fun k _ => h0 k
    have hstep : (1 - ∑ k ∈ Finset.range n, ε k) * (1 - ε n) ≤
        (∏ k ∈ Finset.range n, (1 - ε k)) * (1 - ε n) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hprod_nonneg : 0 ≤ (∑ k ∈ Finset.range n, ε k) * ε n := mul_nonneg hsum0 hε0
    linarith

private lemma hausdorffMeasure_iInter_ne_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (V : ℕ → Set ℝ) (hV : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → HasNetDensity t (1 - ε) (V k)) :
    μH[t] (⋂ k : ℕ, V k) ≠ 0 := by
  -- Build nested Cantor sequence (C k, μ k) by recursion
  let State := {p : Finset Dyadic × (Dyadic → ℝ) //
    (p.1 : Set Dyadic).PairwiseDisjoint Dyadic.Ico ∧
    (∀ d, 0 ≤ p.2 d) ∧
    (∀ E : Dyadic, ∑ d ∈ p.1.filter (fun d => d.Ico ⊆ E.Ico), p.2 d ≤ E.len ^ t)}
  let init : State :=
    ⟨({⟨0, 0⟩}, fun d => if d = ⟨0, 0⟩ then 1 else 0),
     by intro a ha b hb hne; simp at ha hb; subst ha; subst hb; exact absurd rfl hne,
     fun d => by dsimp only; split_ifs <;> norm_num,
     fun E => by
       by_cases h : (⟨0, 0⟩ : Dyadic).Ico ⊆ E.Ico
       · have hle : E.level ≤ 0 := Dyadic.level_le_of_Ico_subset h
         have h1 : (1 : ℝ) ≤ E.len := by
           unfold Dyadic.len
           have : (2 : ℝ) ^ (0 : ℤ) ≤ (2 : ℝ) ^ (-E.level) :=
             zpow_le_zpow_right₀ (by norm_num) (by omega)
           simpa using this
         have h1t : (1 : ℝ) ≤ E.len ^ t := by
           have := Real.rpow_le_rpow zero_le_one h1 ht0.le
           simpa using this
         simpa [h] using h1t
       · simp [h]; exact Real.rpow_nonneg E.len_pos.le t⟩
  have hnext : ∀ (k : ℕ) (st : State), ∃ st' : State,
      (∀ e ∈ st'.1.1, ∃ d ∈ st.1.1, d.level + 1 ≤ e.level ∧ e.Icc ⊆ d.Icc ∧ e.Ico ⊆ d.Ico) ∧
      (∀ e ∈ st'.1.1, e.Icc ⊆ V k) ∧
      (1 - (2 : ℝ)⁻¹ ^ (k + 2)) * (∑ d ∈ st.1.1, st.1.2 d) ≤ ∑ e ∈ st'.1.1, st'.1.2 e := by
    intro k st
    have hε0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
    have hε1 : (2 : ℝ)⁻¹ ^ (k + 2) < 1 :=
      pow_lt_one₀ (by positivity) (by norm_num) (by omega)
    obtain ⟨C', μ', h1, h2, h3, h4, h5, h6⟩ :=
      cantorLevelStep ht1.le hε1 (hV k _ hε0) st.1.1 st.1.2 st.2.1 st.2.2.1 st.2.2.2
    exact ⟨⟨(C', μ'), h3, h4, h6⟩, h1, h2, h5⟩
  choose stepFn hstep_nest hstep_V hstep_mass using hnext
  let seq : ℕ → State := Nat.rec init stepFn
  let C (k : ℕ) : Finset Dyadic := (seq k).1.1
  let μ (k : ℕ) : Dyadic → ℝ := (seq k).1.2
  have hC_lvl : ∀ k, ∀ d ∈ C k, (k : ℤ) ≤ d.level := by
    intro k
    induction k with
    | zero => intro d hd; simp [C, seq, init] at hd; subst hd; rfl
    | succ k ih =>
      intro e he
      obtain ⟨d, hd, hl, _, _⟩ := hstep_nest k (seq k) e he
      have := ih d hd
      push_cast; omega
  have hC_mass : ∀ k, (1 / 2 : ℝ) ≤ ∑ d ∈ C k, μ k d := by
    have hprod : ∀ k, ∏ j ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (j + 2)) ≤ ∑ d ∈ C k, μ k d := by
      intro k
      induction k with
      | zero => simp [C, μ, seq, init]
      | succ k ih =>
        rw [Finset.prod_range_succ, mul_comm]
        have h1 := hstep_mass k (seq k)
        have hpos : (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 2) := by
          have : (2 : ℝ)⁻¹ ^ (k + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
        exact (mul_le_mul_of_nonneg_left ih hpos).trans h1
    intro k
    have hsum_le : ∑ j ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (j + 2) ≤ 1 / 2 := by
      have heq : ∑ j ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (j + 2) =
          (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show j + 2 = (j + 1) + 1 by omega, pow_succ']
      rw [heq]
      have htsum := summable_half_pow_succ.sum_le_tsum (Finset.range k) (fun _ _ => by positivity)
      rw [tsum_half_pow_succ] at htsum
      linarith
    have hlb := one_sub_sum_le_prod (fun j => (2 : ℝ)⁻¹ ^ (j + 2))
      (fun _ => by positivity) (fun _ => pow_le_one₀ (by positivity) (by norm_num)) k
    linarith [hprod k]
  let Kseq (k : ℕ) : Set ℝ := ⋃ d ∈ C k, d.Icc
  have hKseq_compact : ∀ k, IsCompact (Kseq k) := fun k =>
    (C k).isCompact_biUnion fun d _ => isCompact_Icc
  have hKseq_closed : ∀ k, IsClosed (Kseq k) := fun k => (hKseq_compact k).isClosed
  have hKseq_anti : ∀ k, Kseq (k + 1) ⊆ Kseq k := by
    intro k x hx
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
    obtain ⟨d, hd, _, hsub, _⟩ := hstep_nest k (seq k) e he
    exact mem_iUnion₂.mpr ⟨d, hd, hsub hxe⟩
  have hKseq_anti_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → Kseq k₂ ⊆ Kseq k₁ := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact (hKseq_anti _).trans ih
  let K : Set ℝ := ⋂ k : ℕ, Kseq k
  have hK_compact : IsCompact K :=
    (hKseq_compact 0).of_isClosed_subset (isClosed_iInter hKseq_closed) (iInter_subset _ 0)
  have hK_sub_V : K ⊆ ⋂ k : ℕ, V k := by
    intro x hx
    refine mem_iInter.mpr fun k => ?_
    have hx1 : x ∈ Kseq (k + 1) := mem_iInter.mp hx (k + 1)
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx1
    exact hstep_V k (seq k) e he hxe
  -- Show μH[t] K ≥ c₀ > 0, hence μH[t] (⋂ k, V k) ≠ 0
  let c₀ : ℝ := (8 * (8 : ℝ) ^ t)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  suffices hle : ENNReal.ofReal c₀ ≤ μH[t] K by
    intro hzero
    have hKzero : μH[t] K = 0 := measure_mono_null hK_sub_V hzero
    rw [hKzero] at hle
    exact (ENNReal.ofReal_pos.mpr hc₀_pos).not_ge hle
  rw [hausdorffMeasure_apply]
  let r₀ : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
  have hr₀_pos : 0 < r₀ := ENNReal.ofReal_pos.mpr (by norm_num)
  refine le_trans ?_ (le_iSup₂ r₀ hr₀_pos)
  refine le_iInf₂ fun u hKu => le_iInf fun hur => ?_
  let δ : ℝ := min ((1 / 4 : ℝ) ^ t) c₀
  have hδ_pos : 0 < δ := lt_min (by positivity) hc₀_pos
  let a : ℕ → ℝ := fun n => (Metric.ediam (u n)).toReal
  let ε : ℕ → ℝ := fun n => (δ * (2 : ℝ)⁻¹ ^ (n + 1)) ^ (1 / t)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun _ => ENNReal.toReal_nonneg
  have ha_le : ∀ n, a n ≤ 1 / 4 := fun n => by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hur n)
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_rpow : ∀ n, (ε n) ^ t = δ * (2 : ℝ)⁻¹ ^ (n + 1) := fun n => by
    simp only [ε]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht0.ne', Real.rpow_one]
  have hε_le : ∀ n, ε n ≤ 1 / 4 := fun n => by
    have h1 : δ * (2 : ℝ)⁻¹ ^ (n + 1) ≤ (1 / 4 : ℝ) ^ t := by
      calc δ * (2 : ℝ)⁻¹ ^ (n + 1)
          ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) hδ_pos.le
        _ = δ := mul_one _
        _ ≤ (1 / 4 : ℝ) ^ t := min_le_left _ _
    calc ε n ≤ ((1 / 4 : ℝ) ^ t) ^ (1 / t) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 1 / 4 := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel ht0.ne', Real.rpow_one]
  let B : ℕ → Set ℝ := fun n =>
    if h : (u n).Nonempty then Metric.ball h.some (a n + ε n) else ∅
  have hB_open : ∀ n, IsOpen (B n) := fun n => by
    simp only [B]; split_ifs
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have huB : ∀ n, u n ⊆ B n := fun n x hx => by
    have hne : (u n).Nonempty := ⟨x, hx⟩
    simp only [B, hne, ↓reduceDIte, Metric.mem_ball]
    have htop : Metric.ediam (u n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hur n)
    have hdist : dist x hne.some ≤ a n := by
      rw [dist_edist]
      exact ENNReal.toReal_mono htop (Metric.edist_le_ediam_of_mem hx hne.some_mem)
    linarith [hε_pos n]
  obtain ⟨S₀, hS₀⟩ := hK_compact.elim_finite_subcover B hB_open (hKu.trans (iUnion_mono huB))
  let S : Finset ℕ := S₀.filter (fun n => (u n).Nonempty)
  have hKS : K ⊆ ⋃ n ∈ S, B n := by
    intro x hx
    obtain ⟨n, hnS₀, hxn⟩ := mem_iUnion₂.mp (hS₀ hx)
    have hne : (u n).Nonempty := by by_contra h; simp [B, h] at hxn
    exact mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hnS₀, hne⟩, hxn⟩
  -- Since K = ⋂ k, Kseq k ⊆ U_open, some Kseq k₀ ⊆ U_open
  let Uopen : Set ℝ := ⋃ n ∈ S, B n
  have hUopen : IsOpen Uopen := isOpen_biUnion fun n _ => hB_open n
  have hcomp_diff : IsCompact (Kseq 0 \ Uopen) := (hKseq_compact 0).diff hUopen
  have hcov_compl : Kseq 0 \ Uopen ⊆ ⋃ k : ℕ, (Kseq k)ᶜ := by
    intro x ⟨_, hxU⟩
    by_contra hxAll
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hxAll
    exact hxU (hKS (mem_iInter.mpr hxAll))
  obtain ⟨T, hT⟩ := hcomp_diff.elim_finite_subcover (fun k => (Kseq k)ᶜ)
    (fun k => (hKseq_closed k).isOpen_compl) hcov_compl
  let k₀ : ℕ := T.sup id
  have hKk₀ : Kseq k₀ ⊆ Uopen := by
    intro x hxk₀
    by_contra hxU
    have hx0 : x ∈ Kseq 0 \ Uopen := ⟨hKseq_anti_le (Nat.zero_le k₀) hxk₀, hxU⟩
    obtain ⟨j, hjT, hxj⟩ := mem_iUnion₂.mp (hT hx0)
    exact hxj (hKseq_anti_le (Finset.le_sup (f := id) hjT) hxk₀)
  -- For each n ∈ S, choose dyadic scale m n ≥ 0 with 2^(-m n - 1) < 2(a n + ε n) ≤ 2^(-m n)
  let w : ℕ → ℝ := fun n => 2 * (a n + ε n)
  have hw_pos : ∀ n, 0 < w n := fun n => by linarith [ha_nonneg n, hε_pos n]
  have hw_le1 : ∀ n, w n ≤ 1 := fun n => by linarith [ha_le n, hε_le n]
  have hex_m : ∀ n, ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) < w n := fun n => by
    have htend : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact (htend.eventually (gt_mem_nhds (hw_pos n))).exists
  let m : ℕ → ℕ := fun n => Nat.find (hex_m n)
  have hm_gt : ∀ n, (2 : ℝ)⁻¹ ^ (m n + 1) < w n := fun n => Nat.find_spec (hex_m n)
  have hm_le : ∀ n, w n ≤ (2 : ℝ)⁻¹ ^ m n := fun n => by
    cases hmn : m n with
    | zero => simpa using hw_le1 n
    | succ r => exact not_lt.mp (Nat.find_min (hex_m n) (show r < m n by omega))
  let k : ℕ := max k₀ (S.sup m)
  have hKk : Kseq k ⊆ Uopen := (hKseq_anti_le (le_max_left _ _)).trans hKk₀
  -- Cover each B n (n ∈ S) by two dyadic intervals E0 n, E1 n of level m n
  let E0 (n : ℕ) : Dyadic :=
    if h : (u n).Nonempty then
      ⟨(m n : ℤ), ⌊(h.some - (a n + ε n)) * (2 : ℝ) ^ m n⌋⟩
    else ⟨0, 0⟩
  let E1 (n : ℕ) : Dyadic :=
    if h : (u n).Nonempty then
      ⟨(m n : ℤ), ⌊(h.some - (a n + ε n)) * (2 : ℝ) ^ m n⌋ + 1⟩
    else ⟨0, 0⟩
  have hB_cov : ∀ n ∈ S, B n ⊆ (E0 n).Ico ∪ (E1 n).Ico := by
    intro n hnS x hxB
    have hne : (u n).Nonempty := (Finset.mem_filter.mp hnS).2
    simp only [B, hne, ↓reduceDIte, Metric.mem_ball, Real.dist_eq, abs_lt] at hxB
    simp only [E0, E1, hne, ↓reduceDIte]
    let j : ℤ := ⌊(hne.some - (a n + ε n)) * (2 : ℝ) ^ m n⌋
    have hmul_inv : (2 : ℝ) ^ m n * (2 : ℝ)⁻¹ ^ m n = 1 := by rw [← mul_pow]; norm_num
    have hlen : (⟨(m n : ℤ), j⟩ : Dyadic).len = (2 : ℝ)⁻¹ ^ m n := by
      simp [Dyadic.len, zpow_neg, zpow_natCast, inv_pow]
    have hlen1 : (⟨(m n : ℤ), j + 1⟩ : Dyadic).len = (2 : ℝ)⁻¹ ^ m n := hlen
    have hj_le : (j : ℝ) * (2 : ℝ)⁻¹ ^ m n ≤ hne.some - (a n + ε n) := by
      have hf : (j : ℝ) ≤ (hne.some - (a n + ε n)) * (2 : ℝ) ^ m n := Int.floor_le _
      have h1 := mul_le_mul_of_nonneg_right hf (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m n)
      rwa [mul_assoc, hmul_inv, mul_one] at h1
    have hj_gt : hne.some - (a n + ε n) < ((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ m n := by
      have hf : (hne.some - (a n + ε n)) * (2 : ℝ) ^ m n < ((j + 1 : ℤ) : ℝ) := by
        push_cast; exact Int.lt_floor_add_one _
      have h1 := mul_lt_mul_of_pos_right hf (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m n)
      rwa [mul_assoc, hmul_inv, mul_one] at h1
    have hxw : x < ((j + 2 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ m n := by
      have h1 : x < (hne.some - (a n + ε n)) + w n := by simp only [w]; linarith
      have h2 := hm_le n
      push_cast at hj_gt ⊢; linarith
    by_cases hmid : x < ((j + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ m n
    · left
      exact ⟨by change (j : ℝ) * (⟨(m n : ℤ), j⟩ : Dyadic).len ≤ x; rw [hlen]; linarith,
             by change x < ((j + 1 : ℤ) : ℝ) * (⟨(m n : ℤ), j⟩ : Dyadic).len; rw [hlen]; exact hmid⟩
    · right
      push Not at hmid
      exact ⟨by change ((j + 1 : ℤ) : ℝ) * (⟨(m n : ℤ), j + 1⟩ : Dyadic).len ≤ x; rw [hlen1]; exact hmid,
             by change x < ((j + 1 + 1 : ℤ) : ℝ) * (⟨(m n : ℤ), j + 1⟩ : Dyadic).len; rw [hlen1]; push_cast at hxw ⊢; linarith⟩
  -- Every d ∈ C k has d.Ico ⊆ (E0 n).Ico or (E1 n).Ico for some n ∈ S
  have hCk_sub : C k ⊆ S.biUnion (fun n =>
      (C k).filter (fun d => d.Ico ⊆ (E0 n).Ico) ∪ (C k).filter (fun d => d.Ico ⊆ (E1 n).Ico)) := by
    intro d hdC
    have hdl : d.left ∈ Kseq k := mem_iUnion₂.mpr ⟨d, hdC, ⟨le_rfl, d.left_lt_right.le⟩⟩
    obtain ⟨n, hnS, hxn⟩ := mem_iUnion₂.mp (hKk hdl)
    have hne : (u n).Nonempty := (Finset.mem_filter.mp hnS).2
    have hdlvl : (m n : ℤ) ≤ d.level := by
      have h1 : (k : ℤ) ≤ d.level := hC_lvl k d hdC
      have h2 : m n ≤ k := (Finset.le_sup hnS).trans (le_max_right _ _)
      omega
    refine Finset.mem_biUnion.mpr ⟨n, hnS, ?_⟩
    rcases hB_cov n hnS hxn with h0 | h1
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdC, ?_⟩)
      have hE0lvl : (E0 n).level = (m n : ℤ) := by simp [E0, hne]
      exact Dyadic.Ico_subset_of_inter ⟨d.left, h0, ⟨le_rfl, d.left_lt_right⟩⟩ (by omega)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdC, ?_⟩)
      have hE1lvl : (E1 n).level = (m n : ℤ) := by simp [E1, hne]
      exact Dyadic.Ico_subset_of_inter ⟨d.left, h1, ⟨le_rfl, d.left_lt_right⟩⟩ (by omega)
  -- Sum μ k d over C k and apply Frostman bound on E0 n, E1 n
  have hmass_bound : (1 / 2 : ℝ) ≤ 2 * ∑ n ∈ S, ((2 : ℝ)⁻¹ ^ m n) ^ t := by
    have hμk0 : ∀ d, 0 ≤ μ k d := (seq k).2.2.1
    have hμk_frost : ∀ E : Dyadic, ∑ d ∈ (C k).filter (fun d => d.Ico ⊆ E.Ico), μ k d ≤ E.len ^ t :=
      (seq k).2.2.2
    calc (1 / 2 : ℝ) ≤ ∑ d ∈ C k, μ k d := hC_mass k
      _ ≤ ∑ d ∈ S.biUnion (fun n => (C k).filter (fun d => d.Ico ⊆ (E0 n).Ico) ∪
            (C k).filter (fun d => d.Ico ⊆ (E1 n).Ico)), μ k d :=
          Finset.sum_le_sum_of_subset_of_nonneg hCk_sub (fun d _ _ => hμk0 d)
      _ ≤ ∑ n ∈ S, ∑ d ∈ (C k).filter (fun d => d.Ico ⊆ (E0 n).Ico) ∪
            (C k).filter (fun d => d.Ico ⊆ (E1 n).Ico), μ k d :=
          finset_sum_biUnion_le S _ (μ k) hμk0
      _ ≤ ∑ n ∈ S, ((E0 n).len ^ t + (E1 n).len ^ t) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hunion : ∑ d ∈ (C k).filter (fun d => d.Ico ⊆ (E0 n).Ico) ∪
                (C k).filter (fun d => d.Ico ⊆ (E1 n).Ico), μ k d ≤
              (∑ d ∈ (C k).filter (fun d => d.Ico ⊆ (E0 n).Ico), μ k d) +
              ∑ d ∈ (C k).filter (fun d => d.Ico ⊆ (E1 n).Ico), μ k d := by
            have h1 := Finset.sum_union_inter
              (s₁ := (C k).filter (fun d => d.Ico ⊆ (E0 n).Ico))
              (s₂ := (C k).filter (fun d => d.Ico ⊆ (E1 n).Ico)) (f := μ k)
            have h2 : 0 ≤ ∑ d ∈ (C k).filter (fun d => d.Ico ⊆ (E0 n).Ico) ∩
                (C k).filter (fun d => d.Ico ⊆ (E1 n).Ico), μ k d :=
              Finset.sum_nonneg fun d _ => hμk0 d
            linarith
          linarith [hμk_frost (E0 n), hμk_frost (E1 n)]
      _ = 2 * ∑ n ∈ S, ((2 : ℝ)⁻¹ ^ m n) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hnS => ?_
          have hne : (u n).Nonempty := (Finset.mem_filter.mp hnS).2
          have h0 : (E0 n).len = (2 : ℝ)⁻¹ ^ m n := by
            simp [E0, hne, Dyadic.len, zpow_neg, zpow_natCast, inv_pow]
          have h1 : (E1 n).len = (2 : ℝ)⁻¹ ^ m n := by
            simp [E1, hne, Dyadic.len, zpow_neg, zpow_natCast, inv_pow]
          rw [h0, h1]; ring
  -- Bound each (2⁻¹^(m n))^t by 8^t * (a n ^ t + ε n ^ t)
  have hterm_le : ∀ n ∈ S,
      ((2 : ℝ)⁻¹ ^ m n) ^ t ≤ (8 : ℝ) ^ t * ((a n) ^ t + (ε n) ^ t) := fun n _ => by
    have h2 : (2 : ℝ)⁻¹ ^ m n ≤ 8 * max (a n) (ε n) := by
      have hstep : (2 : ℝ)⁻¹ ^ m n = 2 * (2 : ℝ)⁻¹ ^ (m n + 1) := by rw [pow_succ']; ring
      have hle_max : a n + ε n ≤ 2 * max (a n) (ε n) := by
        linarith [le_max_left (a n) (ε n), le_max_right (a n) (ε n)]
      have := hm_gt n; simp only [w] at this; linarith
    calc ((2 : ℝ)⁻¹ ^ m n) ^ t
        ≤ (8 * max (a n) (ε n)) ^ t := Real.rpow_le_rpow (by positivity) h2 ht0.le
      _ = (8 : ℝ) ^ t * (max (a n) (ε n)) ^ t := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (8 : ℝ) ^ t * ((a n) ^ t + (ε n) ^ t) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total (a n) (ε n) with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (ha_nonneg n) t]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg (hε_pos n).le t]
  have hsum_eps : (∑ n ∈ S, (ε n) ^ t) ≤ δ := by
    calc ∑ n ∈ S, (ε n) ^ t
        = ∑ n ∈ S, δ * (2 : ℝ)⁻¹ ^ (n + 1) := Finset.sum_congr rfl fun n _ => hε_rpow n
      _ ≤ ∑' n : ℕ, δ * (2 : ℝ)⁻¹ ^ (n + 1) :=
          (summable_half_pow_succ.mul_left δ).sum_le_tsum S (fun _ _ => by positivity)
      _ = δ * ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) := tsum_mul_left
      _ = δ := by rw [tsum_half_pow_succ, mul_one]
  have hsum_a : c₀ ≤ ∑ n ∈ S, (a n) ^ t := by
    have h1 : (1 / 2 : ℝ) ≤ 2 * (8 : ℝ) ^ t * ((∑ n ∈ S, (a n) ^ t) + ∑ n ∈ S, (ε n) ^ t) := by
      calc (1 / 2 : ℝ) ≤ 2 * ∑ n ∈ S, ((2 : ℝ)⁻¹ ^ m n) ^ t := hmass_bound
        _ ≤ 2 * ∑ n ∈ S, (8 : ℝ) ^ t * ((a n) ^ t + (ε n) ^ t) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
        _ = 2 * (8 : ℝ) ^ t * ((∑ n ∈ S, (a n) ^ t) + ∑ n ∈ S, (ε n) ^ t) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ t := by positivity
    have hδ_bound : 2 * (8 : ℝ) ^ t * δ ≤ 1 / 4 := by
      have hδc : δ ≤ c₀ := min_le_right _ _
      calc 2 * (8 : ℝ) ^ t * δ ≤ 2 * (8 : ℝ) ^ t * c₀ :=
            mul_le_mul_of_nonneg_left hδc (by positivity)
        _ = 1 / 4 := by simp only [c₀]; field_simp; norm_num
    have h2 : 1 / 4 ≤ 2 * (8 : ℝ) ^ t * ∑ n ∈ S, (a n) ^ t := by
      have h3 : 2 * (8 : ℝ) ^ t * ∑ n ∈ S, (ε n) ^ t ≤ 2 * (8 : ℝ) ^ t * δ :=
        mul_le_mul_of_nonneg_left hsum_eps (by positivity)
      linarith
    have hc₀_eq : c₀ = (1 / 4) / (2 * (8 : ℝ) ^ t) := by simp only [c₀]; field_simp; norm_num
    rw [hc₀_eq, div_le_iff₀ (by positivity)]
    linarith
  calc ENNReal.ofReal c₀
      ≤ ENNReal.ofReal (∑ n ∈ S, (a n) ^ t) := ENNReal.ofReal_le_ofReal hsum_a
    _ = ∑ n ∈ S, ENNReal.ofReal ((a n) ^ t) :=
        ENNReal.ofReal_sum_of_nonneg fun n _ => Real.rpow_nonneg (ha_nonneg n) t
    _ = ∑ n ∈ S, ⨆ (_ : (u n).Nonempty), Metric.ediam (u n) ^ t := by
        refine Finset.sum_congr rfl fun n hnS => ?_
        have hne : (u n).Nonempty := (Finset.mem_filter.mp hnS).2
        have htop : Metric.ediam (u n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hur n)
        rw [ciSup_pos hne, ← ENNReal.ofReal_rpow_of_nonneg (ha_nonneg n) ht0.le]
        dsimp only [a]
        rw [ENNReal.ofReal_toReal htop]
    _ ≤ ∑' n : ℕ, ⨆ (_ : (u n).Nonempty), Metric.ediam (u n) ^ t :=
        ENNReal.sum_le_tsum S

/-! ### Section 11: Transfinite Subfield Construction under CH -/

private lemma poly_eq_C_of_derivative_eq_zero {F : Type*} [Field F] [CharZero F]
    {p : Polynomial F} (hp : p.derivative = 0) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [Polynomial.coeff_C_succ]
    have h1 : p.derivative.coeff n = 0 := by rw [hp, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative] at h1
    have hne : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (mul_eq_zero.mp h1).resolve_right hne

private lemma poly_natDegree_eq_of_deriv_eq {F : Type*} [Field F] [CharZero F]
    {p q : Polynomial F} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p.derivative * q - p * q.derivative = 0) :
    p.natDegree = q.natDegree := by
  have heq : p.derivative * q = p * q.derivative := sub_eq_zero.mp h
  by_cases hm0 : p.natDegree = 0
  · by_cases hn0 : q.natDegree = 0
    · omega
    · have hp' : p.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hm0, Polynomial.derivative_C]
      rw [hp', zero_mul] at heq
      have hq' : q.derivative = 0 := (mul_eq_zero.mp heq.symm).resolve_left hp
      have hqC := poly_eq_C_of_derivative_eq_zero hq'
      have : q.natDegree = 0 := by rw [hqC]; exact Polynomial.natDegree_C _
      omega
  · by_cases hn0 : q.natDegree = 0
    · have hq' : q.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hn0, Polynomial.derivative_C]
      rw [hq', mul_zero] at heq
      have hp' : p.derivative = 0 := (mul_eq_zero.mp heq).resolve_right hq
      have hpC := poly_eq_C_of_derivative_eq_zero hp'
      have : p.natDegree = 0 := by rw [hpC]; exact Polynomial.natDegree_C _
      omega
    · set m := p.natDegree
      set n := q.natDegree
      have hm1 : 1 ≤ m := by omega
      have hn1 : 1 ≤ n := by omega
      have hcoeff := congrArg (fun f : Polynomial F => f.coeff (m + n - 1)) heq
      have hL : (p.derivative * q).coeff (m + n - 1) =
          p.coeff m * (m : F) * q.coeff n := by
        rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.derivative.coeff a * q.coeff b)]
        have hmem : m - 1 ∈ Finset.range (m + n - 1 + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (m - 1)]
        · rw [Polynomial.coeff_derivative]
          have hsub1 : m - 1 + 1 = m := by omega
          have hsub2 : m + n - 1 - (m - 1) = n := by omega
          have hcast1 : ((m - 1 : ℕ) : F) + 1 = (m : F) := by exact_mod_cast hsub1
          rw [hsub1, hsub2, hcast1]
        · intro a ha hne
          rw [Finset.mem_range] at ha
          by_cases hgt : m - 1 < a
          · rw [Polynomial.coeff_derivative]
            have h0 : p.coeff (a + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [h0]
          · have hq0 : q.coeff (m + n - 1 - a) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hq0]
        · intro hnot; exact absurd hmem hnot
      have hR : (p * q.derivative).coeff (m + n - 1) =
          p.coeff m * (q.coeff n * (n : F)) := by
        rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.derivative.coeff b)]
        have hmem : m ∈ Finset.range (m + n - 1 + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single m]
        · rw [Polynomial.coeff_derivative]
          have hsub1 : m + n - 1 - m = n - 1 := by omega
          have hsub2 : n - 1 + 1 = n := by omega
          have hcast2 : ((n - 1 : ℕ) : F) + 1 = (n : F) := by exact_mod_cast hsub2
          rw [hsub1, hsub2, hcast2]
        · intro a ha hne
          rw [Finset.mem_range] at ha
          by_cases hgt : m < a
          · have hp0 : p.coeff a = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
            simp [hp0]
          · rw [Polynomial.coeff_derivative]
            have hq0 : q.coeff (m + n - 1 - a + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hq0]
        · intro hnot; exact absurd hmem hnot
      rw [hL, hR] at hcoeff
      have hpm : p.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hqn : q.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      have hcast : (m : F) = (n : F) := by
        have hdiff : p.coeff m * q.coeff n * ((m : F) - (n : F)) = 0 := by linear_combination hcoeff
        have h0 := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hpm hqn)
        exact sub_eq_zero.mp h0
      exact Nat.cast_injective hcast

private lemma ratFunc_const_of_deriv_eq {F : Type*} [Field F] [CharZero F]
    {p q : Polynomial F} (hq : q ≠ 0) (h : p.derivative * q - p * q.derivative = 0) :
    ∃ c : F, p = Polynomial.C c * q := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  have hdeg : p.natDegree = q.natDegree := poly_natDegree_eq_of_deriv_eq hp hq h
  let c : F := p.leadingCoeff / q.leadingCoeff
  let p₁ : Polynomial F := p - Polynomial.C c * q
  refine ⟨c, ?_⟩
  suffices hp₁ : p₁ = 0 from sub_eq_zero.mp hp₁
  by_contra hp₁_ne
  have hderiv₁ : p₁.derivative * q - p₁ * q.derivative = 0 := by
    simp only [p₁, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add]
    linear_combination h
  have hdeg₁ : p₁.natDegree = q.natDegree := poly_natDegree_eq_of_deriv_eq hp₁_ne hq hderiv₁
  have hcoeff_zero : p₁.coeff q.natDegree = 0 := by
    simp only [p₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c]
    have hqlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    change p.coeff q.natDegree - p.leadingCoeff / q.leadingCoeff * q.leadingCoeff = 0
    rw [div_mul_cancel₀ _ hqlc, ← hdeg]
    exact sub_self _
  exact Polynomial.leadingCoeff_ne_zero.mpr hp₁_ne (by rw [Polynomial.leadingCoeff, hdeg₁]; exact hcoeff_zero)

private lemma countable_subfield_closure {S : Set ℝ} (hS : S.Countable) :
    (Subfield.closure S : Set ℝ).Countable := by
  let step (T : Set ℝ) : Set ℝ :=
    T ∪ {0, 1} ∪
      (fun p : ℝ × ℝ => p.1 + p.2) '' (T ×ˢ T) ∪
      (fun p : ℝ × ℝ => p.1 * p.2) '' (T ×ˢ T) ∪
      (fun x : ℝ => -x) '' T ∪
      (fun x : ℝ => x⁻¹) '' T
  have hstep_cnt : ∀ {T : Set ℝ}, T.Countable → (step T).Countable := fun hT =>
    (((((hT.union ((countable_singleton 0).union (countable_singleton 1))).union
      ((hT.prod hT).image _)).union
      ((hT.prod hT).image _)).union
      (hT.image _)).union
      (hT.image _))
  have hsub_step : ∀ T : Set ℝ, T ⊆ step T := fun T x hx =>
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  let U : ℕ → Set ℝ := fun n => step^[n] S
  have hU_cnt : ∀ n, (U n).Countable := by
    intro n
    induction n with
    | zero => exact hS
    | succ n ih =>
      show (step^[n + 1] S).Countable
      rw [Function.iterate_succ_apply']
      exact hstep_cnt ih
  have hU_mono : Monotone U := by
    refine monotone_nat_of_le_succ fun n => ?_
    show step^[n] S ⊆ step^[n + 1] S
    rw [Function.iterate_succ_apply']
    exact hsub_step _
  let F : Subfield ℝ :=
    { carrier := ⋃ n : ℕ, U n
      zero_mem' := mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))⟩
      one_mem' := mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hx
        obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hy
        refine mem_iUnion.mpr ⟨max n₁ n₂ + 1, ?_⟩
        rw [show U (max n₁ n₂ + 1) = step (U (max n₁ n₂)) from Function.iterate_succ_apply' _ _ _]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, y),
          ⟨hU_mono (le_max_left _ _) hn₁, hU_mono (le_max_right _ _) hn₂⟩, rfl⟩)))
      neg_mem' := by
        intro x hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        refine mem_iUnion.mpr ⟨n + 1, ?_⟩
        rw [show U (n + 1) = step (U n) from Function.iterate_succ_apply' _ _ _]
        exact Or.inl (Or.inr ⟨x, hn, rfl⟩)
      mul_mem' := by
        intro x y hx hy
        obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hx
        obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hy
        refine mem_iUnion.mpr ⟨max n₁ n₂ + 1, ?_⟩
        rw [show U (max n₁ n₂ + 1) = step (U (max n₁ n₂)) from Function.iterate_succ_apply' _ _ _]
        exact Or.inl (Or.inl (Or.inr ⟨(x, y),
          ⟨hU_mono (le_max_left _ _) hn₁, hU_mono (le_max_right _ _) hn₂⟩, rfl⟩))
      inv_mem' := by
        intro x hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        refine mem_iUnion.mpr ⟨n + 1, ?_⟩
        rw [show U (n + 1) = step (U n) from Function.iterate_succ_apply' _ _ _]
        exact Or.inr ⟨x, hn, rfl⟩ }
  have hle : Subfield.closure S ≤ F :=
    Subfield.closure_le.mpr (fun x hx => mem_iUnion.mpr ⟨0, hx⟩)
  exact (countable_iUnion hU_cnt).mono (SetLike.coe_subset_coe.mpr hle)

private lemma countable_polynomial {F : Type*} [Semiring F] [Countable F] :
    Countable (Polynomial F) := by
  let enc : Polynomial F → Σ n : ℕ, Fin n → F :=
    fun p => ⟨p.natDegree + 1, fun i => p.coeff i.val⟩
  have hinj : Function.Injective enc := by
    intro p q hEq
    have hdeg : p.natDegree + 1 = q.natDegree + 1 := congrArg Sigma.fst hEq
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have h1 : (enc p).2 ⟨k, hk⟩ = p.coeff k := rfl
      have h2 : (enc q).2 ⟨k, hk'⟩ = q.coeff k := rfl
      have heq_f : ∀ (a b : ℕ) (hab : a = b) (f : Fin a → F) (g : Fin b → F)
          (hfg : HEq f g) (k : ℕ) (hka : k < a) (hkb : k < b), f ⟨k, hka⟩ = g ⟨k, hkb⟩ := by
        rintro a _ rfl f g hfg k hka _
        rw [eq_of_heq hfg]
      simp only [enc, Sigma.mk.injEq] at hEq
      exact heq_f _ _ hEq.1 _ _ hEq.2 k hk hk'
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  exact hinj.countable

private def decodeGDelta (f : ℕ → ℕ → ℚ × ℚ) : Set ℝ :=
  ⋂ k : ℕ, ⋃ n : ℕ, Metric.ball ((f k n).1 : ℝ) ((f k n).2 : ℝ)

private lemma exists_rat_cover_of_hausdorffMeasure_zero {S : Set ℝ} {q : ℚ} (hq0 : (0 : ℝ) < (q : ℝ))
    (hμ0 : μH[(q : ℝ)] S = 0) (k : ℕ) :
    ∃ g : ℕ → ℚ × ℚ,
      (S ⊆ ⋃ n : ℕ, Metric.ball ((g n).1 : ℝ) ((g n).2 : ℝ)) ∧
      (∀ n : ℕ, Metric.ediam (Metric.ball ((g n).1 : ℝ) ((g n).2 : ℝ)) ≤
        ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ)⁻¹)) ∧
      (∑' n : ℕ, Metric.ediam (Metric.ball ((g n).1 : ℝ) ((g n).2 : ℝ)) ^ (q : ℝ)) ≤
        ENNReal.ofReal (((4 : ℝ) ^ (q : ℝ) + (8 : ℝ) ^ (q : ℝ)) * ((k + 1 : ℕ) : ℝ)⁻¹) := by
  let δ : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hδ_pos : 0 < δ := by positivity
  let r_k : ℝ≥0∞ := ENNReal.ofReal δ
  have hr_pos : 0 < r_k := ENNReal.ofReal_pos.mpr hδ_pos
  have hinf_lt : (⨅ (u : ℕ → Set ℝ) (_ : S ⊆ ⋃ n, u n) (_ : ∀ n, Metric.ediam (u n) ≤ r_k),
      ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (q : ℝ)) < ENNReal.ofReal δ := by
    have h1 : (⨅ (u : ℕ → Set ℝ) (_ : S ⊆ ⋃ n, u n) (_ : ∀ n, Metric.ediam (u n) ≤ r_k),
        ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (q : ℝ) : ℝ≥0∞) ≤ μH[(q : ℝ)] S := by
      rw [hausdorffMeasure_apply]
      exact le_iSup₂_of_le r_k hr_pos le_rfl
    rw [hμ0] at h1
    exact h1.trans_lt (ENNReal.ofReal_pos.mpr hδ_pos)
  simp only [iInf_lt_iff] at hinf_lt
  obtain ⟨u, hSu, hur, htsum_lt⟩ := hinf_lt
  let ε (n : ℕ) : ℝ := min (δ / 4) ((δ * (2 : ℝ)⁻¹ ^ (n + 1)) ^ (1 / (q : ℝ)))
  have hε_pos : ∀ n, 0 < ε n := fun n => lt_min (by positivity) (by positivity)
  have hε_rpow : ∀ n, (ε n) ^ (q : ℝ) ≤ δ * (2 : ℝ)⁻¹ ^ (n + 1) := fun n => by
    have h1 : ε n ≤ (δ * (2 : ℝ)⁻¹ ^ (n + 1)) ^ (1 / (q : ℝ)) := min_le_right _ _
    calc (ε n) ^ (q : ℝ)
        ≤ ((δ * (2 : ℝ)⁻¹ ^ (n + 1)) ^ (1 / (q : ℝ))) ^ (q : ℝ) :=
          Real.rpow_le_rpow (hε_pos n).le h1 hq0.le
      _ = δ * (2 : ℝ)⁻¹ ^ (n + 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hball_ex : ∀ n : ℕ, ∃ p : ℚ × ℚ,
      u n ⊆ Metric.ball (p.1 : ℝ) (p.2 : ℝ) ∧
      Metric.ediam (Metric.ball (p.1 : ℝ) (p.2 : ℝ)) ≤ ENNReal.ofReal (4 * δ) ∧
      Metric.ediam (Metric.ball (p.1 : ℝ) (p.2 : ℝ)) ^ (q : ℝ) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (q : ℝ)) * (⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (q : ℝ)) +
        ENNReal.ofReal ((8 : ℝ) ^ (q : ℝ) * (ε n) ^ (q : ℝ)) := by
    intro n
    by_cases hne : (u n).Nonempty
    · let x₀ : ℝ := hne.some
      let an : ℝ := (Metric.ediam (u n)).toReal
      have han0 : 0 ≤ an := ENNReal.toReal_nonneg
      have htop : Metric.ediam (u n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hur n)
      have han_le : an ≤ δ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hur n)
        rwa [ENNReal.toReal_ofReal hδ_pos.le] at this
      obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show x₀ - ε n < x₀ + ε n by linarith [hε_pos n])
      obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show an + ε n < an + 2 * ε n by linarith [hε_pos n])
      refine ⟨(c, ρ), ?_, ?_, ?_⟩
      · intro x hx
        rw [Metric.mem_ball, Real.dist_eq]
        have hdx : |x - x₀| ≤ an := by
          rw [← Real.dist_eq, dist_edist]
          exact ENNReal.toReal_mono htop (Metric.edist_le_ediam_of_mem hx hne.some_mem)
        have hcx : |x₀ - (c : ℝ)| < ε n := abs_lt.mpr ⟨by linarith, by linarith⟩
        calc |x - (c : ℝ)| = |(x - x₀) + (x₀ - (c : ℝ))| := by ring_nf
          _ ≤ |x - x₀| + |x₀ - (c : ℝ)| := abs_add_le _ _
          _ < an + ε n := by linarith
          _ < (ρ : ℝ) := hρ1
      · refine (ediam_ball_le_ofReal _ _).trans (ENNReal.ofReal_le_ofReal ?_)
        have hεδ : ε n ≤ δ / 4 := min_le_left _ _
        linarith
      · have h2ρ : 2 * (ρ : ℝ) ≤ 4 * max an (2 * ε n) := by
          have : an + 2 * ε n ≤ 2 * max an (2 * ε n) := by
            linarith [le_max_left an (2 * ε n), le_max_right an (2 * ε n)]
          linarith
        have h2ρ_pos : 0 ≤ 2 * (ρ : ℝ) := by linarith [han0, hε_pos n]
        have hrpow_le : (2 * (ρ : ℝ)) ^ (q : ℝ) ≤
            (4 : ℝ) ^ (q : ℝ) * an ^ (q : ℝ) + (8 : ℝ) ^ (q : ℝ) * (ε n) ^ (q : ℝ) := by
          calc (2 * (ρ : ℝ)) ^ (q : ℝ)
              ≤ (4 * max an (2 * ε n)) ^ (q : ℝ) :=
                Real.rpow_le_rpow h2ρ_pos h2ρ hq0.le
            _ = (4 : ℝ) ^ (q : ℝ) * (max an (2 * ε n)) ^ (q : ℝ) :=
                Real.mul_rpow (by norm_num) (le_trans han0 (le_max_left _ _))
            _ ≤ (4 : ℝ) ^ (q : ℝ) * (an ^ (q : ℝ) + (2 * ε n) ^ (q : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total an (2 * ε n) with h | h
                · rw [max_eq_right h]; linarith [Real.rpow_nonneg han0 (q : ℝ)]
                · rw [max_eq_left h]
                  linarith [Real.rpow_nonneg (show 0 ≤ 2 * ε n by linarith [hε_pos n]) (q : ℝ)]
            _ = (4 : ℝ) ^ (q : ℝ) * an ^ (q : ℝ) + (8 : ℝ) ^ (q : ℝ) * (ε n) ^ (q : ℝ) := by
                rw [Real.mul_rpow (by norm_num) (hε_pos n).le]
                have h42 : (4 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (q : ℝ) = (8 : ℝ) ^ (q : ℝ) := by
                  rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
                rw [mul_add, ← mul_assoc, h42]
        calc Metric.ediam (Metric.ball (c : ℝ) (ρ : ℝ)) ^ (q : ℝ)
            ≤ (ENNReal.ofReal (2 * (ρ : ℝ))) ^ (q : ℝ) :=
              ENNReal.rpow_le_rpow (ediam_ball_le_ofReal _ _) hq0.le
          _ = ENNReal.ofReal ((2 * (ρ : ℝ)) ^ (q : ℝ)) :=
              ENNReal.ofReal_rpow_of_nonneg h2ρ_pos hq0.le
          _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (q : ℝ) * an ^ (q : ℝ) +
                (8 : ℝ) ^ (q : ℝ) * (ε n) ^ (q : ℝ)) := ENNReal.ofReal_le_ofReal hrpow_le
          _ = ENNReal.ofReal ((4 : ℝ) ^ (q : ℝ)) * ENNReal.ofReal (an ^ (q : ℝ)) +
                ENNReal.ofReal ((8 : ℝ) ^ (q : ℝ) * (ε n) ^ (q : ℝ)) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal ((4 : ℝ) ^ (q : ℝ)) *
                (⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (q : ℝ)) +
                ENNReal.ofReal ((8 : ℝ) ^ (q : ℝ) * (ε n) ^ (q : ℝ)) := by
              rw [ciSup_pos hne, ← ENNReal.ofReal_rpow_of_nonneg han0 hq0.le]
              dsimp only [an]
              rw [ENNReal.ofReal_toReal htop]
    · refine ⟨(0, 0), ?_, ?_, ?_⟩
      · have hemp : u n = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [hemp]
      · simp
      · simp [Metric.ball_zero, hq0]
  choose g hg_sub hg_diam hg_rpow using hball_ex
  refine ⟨g, hSu.trans (iUnion_mono hg_sub), hg_diam, ?_⟩
  calc ∑' n : ℕ, Metric.ediam (Metric.ball ((g n).1 : ℝ) ((g n).2 : ℝ)) ^ (q : ℝ)
      ≤ ∑' n : ℕ, (ENNReal.ofReal ((4 : ℝ) ^ (q : ℝ)) *
            (⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (q : ℝ)) +
          ENNReal.ofReal ((8 : ℝ) ^ (q : ℝ) * (ε n) ^ (q : ℝ))) :=
        ENNReal.tsum_le_tsum hg_rpow
    _ = ENNReal.ofReal ((4 : ℝ) ^ (q : ℝ)) *
          (∑' n : ℕ, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (q : ℝ)) +
        ∑' n : ℕ, ENNReal.ofReal ((8 : ℝ) ^ (q : ℝ) * (ε n) ^ (q : ℝ)) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (q : ℝ)) * ENNReal.ofReal δ +
        ENNReal.ofReal ((8 : ℝ) ^ (q : ℝ) * δ) := by
        refine add_le_add (mul_le_mul_of_nonneg_left htsum_lt.le zero_le) ?_
        calc ∑' n : ℕ, ENNReal.ofReal ((8 : ℝ) ^ (q : ℝ) * (ε n) ^ (q : ℝ))
            ≤ ∑' n : ℕ, ENNReal.ofReal ((8 : ℝ) ^ (q : ℝ) * (δ * (2 : ℝ)⁻¹ ^ (n + 1))) :=
              ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (hε_rpow n) (by positivity))
          _ = ENNReal.ofReal (∑' n : ℕ, (8 : ℝ) ^ (q : ℝ) * (δ * (2 : ℝ)⁻¹ ^ (n + 1))) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
                ((summable_half_pow_succ.mul_left δ).mul_left _)).symm
          _ = ENNReal.ofReal ((8 : ℝ) ^ (q : ℝ) * δ) := by
              congr 1
              rw [tsum_mul_left, tsum_mul_left, tsum_half_pow_succ, mul_one]
    _ = ENNReal.ofReal (((4 : ℝ) ^ (q : ℝ) + (8 : ℝ) ^ (q : ℝ)) * δ) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma exists_gDelta_hull_of_dimH_lt {s : ℝ} (hs0 : 0 < s)
    {S : Set ℝ} (hS : dimH S < ENNReal.ofReal s) :
    ∃ f : ℕ → ℕ → ℚ × ℚ, S ⊆ decodeGDelta f ∧ dimH (decodeGDelta f) < ENNReal.ofReal s := by
  obtain ⟨t₀, hSt₀, ht₀s⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hS
  have ht₀s' : (t₀ : ℝ) < s := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ht₀s
    simpa [ENNReal.toReal_ofReal hs0.le] using this
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn ht₀s'
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt t₀.coe_nonneg hq_lo
  let qnn : ℝ≥0 := ⟨(q : ℝ), hq0.le⟩
  have hqnn_coe : (qnn : ℝ) = (q : ℝ) := rfl
  have hSq : dimH S < (qnn : ℝ≥0∞) := hSt₀.trans (ENNReal.coe_lt_coe.mpr hq_lo)
  have hμ0_nn : μH[(qnn : ℝ)] S = 0 := hausdorffMeasure_of_dimH_lt hSq
  have hμ0 : μH[(q : ℝ)] S = 0 := by rwa [hqnn_coe] at hμ0_nn
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (exists_rat_cover_of_hausdorffMeasure_zero hq0 hμ0)
  have hf_sub : ∀ k, S ⊆ ⋃ n : ℕ, Metric.ball ((f k n).1 : ℝ) ((f k n).2 : ℝ) := fun k => (hf k).1
  have hf_diam : ∀ k n, Metric.ediam (Metric.ball ((f k n).1 : ℝ) ((f k n).2 : ℝ)) ≤
      ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ)⁻¹) := fun k => (hf k).2.1
  have hf_sum : ∀ k, (∑' n : ℕ, Metric.ediam (Metric.ball ((f k n).1 : ℝ) ((f k n).2 : ℝ)) ^ (q : ℝ)) ≤
      ENNReal.ofReal (((4 : ℝ) ^ (q : ℝ) + (8 : ℝ) ^ (q : ℝ)) * ((k + 1 : ℕ) : ℝ)⁻¹) :=
    fun k => (hf k).2.2
  refine ⟨f, fun x hx => mem_iInter.mpr fun k => hf_sub k hx, ?_⟩
  have hμG : μH[(q : ℝ)] (decodeGDelta f) = 0 := by
    have h0_inv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    let r : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (4 * ((k + 1 : ℕ) : ℝ)⁻¹)
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 4 * ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using h0_inv.const_mul (4 : ℝ)
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp h1
    have hcovG : ∀ k : ℕ, decodeGDelta f ⊆ ⋃ n : ℕ, Metric.ball ((f k n).1 : ℝ) ((f k n).2 : ℝ) :=
      fun k => iInter_subset _ k
    have hle := hausdorffMeasure_le_liminf_tsum (q : ℝ) (decodeGDelta f) r hr_tend
      (fun k n => Metric.ball ((f k n).1 : ℝ) ((f k n).2 : ℝ))
      (Eventually.of_forall hf_diam) (Eventually.of_forall hcovG)
    have hC_tend : Tendsto (fun k : ℕ =>
        ENNReal.ofReal (((4 : ℝ) ^ (q : ℝ) + (8 : ℝ) ^ (q : ℝ)) * ((k + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ =>
          ((4 : ℝ) ^ (q : ℝ) + (8 : ℝ) ^ (q : ℝ)) * ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using h0_inv.const_mul ((4 : ℝ) ^ (q : ℝ) + (8 : ℝ) ^ (q : ℝ))
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp h1
    have hzero : μH[(q : ℝ)] (decodeGDelta f) ≤ 0 := by
      calc μH[(q : ℝ)] (decodeGDelta f)
          ≤ liminf (fun k => ∑' n : ℕ, Metric.ediam (Metric.ball ((f k n).1 : ℝ) ((f k n).2 : ℝ)) ^ (q : ℝ)) atTop := hle
        _ ≤ liminf (fun k => ENNReal.ofReal (((4 : ℝ) ^ (q : ℝ) + (8 : ℝ) ^ (q : ℝ)) * ((k + 1 : ℕ) : ℝ)⁻¹)) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall hf_sum)
        _ = 0 := hC_tend.liminf_eq
    exact nonpos_iff_eq_zero.mp hzero
  have hdim_le : dimH (decodeGDelta f) ≤ (qnn : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (by rw [hqnn_coe, hμG]; exact ENNReal.zero_ne_top)
  have hqs : (qnn : ℝ≥0∞) < ENNReal.ofReal s := by
    rw [ENNReal.ofReal_eq_coe_nnreal hs0.le, ENNReal.coe_lt_coe]
    exact hq_hi
  exact hdim_le.trans_lt hqs

private lemma exists_transcendental_in_gDeltaHull {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (F : Subfield ℝ) (hF_cnt : (F : Set ℝ).Countable)
    {G : Set ℝ} (hG : dimH G < ENNReal.ofReal s) :
    ∃ x : ℝ, x ∉ G ∧
      (∀ q : Polynomial F, q ≠ 0 → (q.map F.subtype).eval x ≠ 0) ∧
      (∀ p q : Polynomial F, q ≠ 0 → p.derivative * q - p * q.derivative ≠ 0 →
        (p.map F.subtype).eval x / (q.map F.subtype).eval x ∈ gDeltaHull s) := by
  have : Countable F := Set.countable_coe_iff.mpr hF_cnt
  have : Countable (Polynomial F) := countable_polynomial
  let Pnc := {pq : Polynomial F × Polynomial F //
    pq.2 ≠ 0 ∧ pq.1.derivative * pq.2 - pq.1 * pq.2.derivative ≠ 0}
  have hPnc_ne : Nonempty Pnc := by
    refine ⟨(Polynomial.X, 1), one_ne_zero, ?_⟩
    simp
  let Idx := Pnc × ℕ
  have : Nonempty Idx := ⟨(Classical.arbitrary Pnc, 0)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Idx
  let V : ℕ → Set ℝ := fun m =>
    let idx := enum m
    let pR := idx.1.1.1.map F.subtype
    let qR := idx.1.1.2.map F.subtype
    {x : ℝ | qR.eval x ≠ 0 ∧ pR.eval x / qR.eval x ∈ openNet s idx.2}
  have hA_dim : ENNReal.ofReal s ≤ dimH (⋂ m : ℕ, V m) := by
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨t, ht_dim, hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have ht0 : 0 < (t : ℝ) := by
      have h0 : (0 : ℝ≥0∞) < (t : ℝ≥0∞) := lt_of_le_of_lt zero_le ht_dim
      exact_mod_cast (ENNReal.coe_pos.mp h0)
    have hts' : (t : ℝ) < s := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hts
      simpa [ENNReal.toReal_ofReal hs0.le] using this
    have ht1 : (t : ℝ) < 1 := hts'.trans hs1
    have hV_dens : ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → HasNetDensity (t : ℝ) (1 - ε) (V m) := by
      intro m ε hε
      let idx := enum m
      let p := idx.1.1.1
      let q := idx.1.1.2
      have hq : q ≠ 0 := idx.1.2.1
      have hnc : p.derivative * q - p * q.derivative ≠ 0 := idx.1.2.2
      have hqR : q.map F.subtype ≠ 0 := by
        intro h0
        exact hq (Polynomial.map_injective F.subtype Subtype.val_injective (by simpa using h0))
      have hncR : (p.map F.subtype).derivative * (q.map F.subtype) -
          (p.map F.subtype) * (q.map F.subtype).derivative ≠ 0 := by
        have heq : (p.map F.subtype).derivative * (q.map F.subtype) -
            (p.map F.subtype) * (q.map F.subtype).derivative =
            (p.derivative * q - p * q.derivative).map F.subtype := by
          simp [Polynomial.derivative_map, Polynomial.map_sub, Polynomial.map_mul]
        rw [heq]
        intro h0
        exact hnc (Polynomial.map_injective F.subtype Subtype.val_injective (by simpa using h0))
      have hU_half : HasNetDensity (t : ℝ) (1 / 2) (openNet s idx.2) := by
        have h1 := hasNetDensity_of_pos ht1.le (by norm_num : (0 : ℝ) < 1 / 4)
          (hasNetDensity_openNet hs0 hs1 ht0 hts' idx.2) (by norm_num : (0 : ℝ) < 1 / 2)
        have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rwa [hhalf] at h1
      obtain ⟨c, hc0, hc⟩ := hasNetDensity_rat_preimage ht0 ht1 hU_half
        (p.map F.subtype) (q.map F.subtype) hqR hncR
      exact hasNetDensity_of_pos ht1.le hc0 hc hε
    have hne0 : μH[(t : ℝ)] (⋂ m : ℕ, V m) ≠ 0 :=
      hausdorffMeasure_iInter_ne_zero ht0 ht1 V hV_dens
    exact ht_dim.not_ge (le_dimH_of_hausdorffMeasure_ne_zero hne0)
  have hnot_sub : ¬ (⋂ m : ℕ, V m) ⊆ G := fun hsub =>
    (hA_dim.trans (dimH_mono hsub)).not_gt hG
  obtain ⟨x, hxV, hxG⟩ := Set.not_subset.mp hnot_sub
  refine ⟨x, hxG, ?_, ?_⟩
  · intro q hq
    by_cases hdeg : q.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hq ⊢
      have hq0 : q.coeff 0 ≠ 0 := fun h0 => hq (by simp [h0])
      simp [hq0]
    · have hq' : q.derivative ≠ 0 := by
        intro h0
        have := poly_eq_C_of_derivative_eq_zero h0
        have : q.natDegree = 0 := by rw [this]; exact Polynomial.natDegree_C _
        omega
      have hnc : (1 : Polynomial F).derivative * q - 1 * q.derivative ≠ 0 := by
        simp [hq']
      obtain ⟨m, hm⟩ := henum (⟨(1, q), hq, hnc⟩, 0)
      have hxm := mem_iInter.mp hxV m
      simpa [V, hm] using hxm.1
  · intro p q hq hnc
    refine mem_iInter.mpr fun n => ?_
    obtain ⟨m, hm⟩ := henum (⟨(p, q), hq, hnc⟩, n)
    have hxm := mem_iInter.mp hxV m
    simpa [V, hm] using hxm.2

private lemma subfield_closure_insert_subset {s : ℝ} (F : Subfield ℝ) {x : ℝ}
    (htrans : ∀ q : Polynomial F, q ≠ 0 → (q.map F.subtype).eval x ≠ 0)
    (hnc : ∀ p q : Polynomial F, q ≠ 0 → p.derivative * q - p * q.derivative ≠ 0 →
      (p.map F.subtype).eval x / (q.map F.subtype).eval x ∈ gDeltaHull s) :
    (Subfield.closure ((F : Set ℝ) ∪ {x}) : Set ℝ) ⊆ (F : Set ℝ) ∪ gDeltaHull s := by
  let K : Subfield ℝ :=
    { carrier := {y : ℝ | ∃ p q : Polynomial F, q ≠ 0 ∧
        y = (p.map F.subtype).eval x / (q.map F.subtype).eval x}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        have h1 : (q₁.map F.subtype).eval x ≠ 0 := htrans q₁ hq₁
        have h2 : (q₂.map F.subtype).eval x ≠ 0 := htrans q₂ hq₂
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul]
        field_simp
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        refine ⟨-p, q, hq, ?_⟩
        simp [neg_div]
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        simp only [Polynomial.map_mul, Polynomial.eval_mul]
        ring
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩; simp [hp]
        · refine ⟨q, p, hp, ?_⟩; simp [inv_div] }
  have hle : Subfield.closure ((F : Set ℝ) ∪ {x}) ≤ K := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · intro y hy
      exact ⟨Polynomial.C ⟨y, hy⟩, 1, one_ne_zero, by simp⟩
    · rintro _ rfl
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  intro y hy
  obtain ⟨p, q, hq, rfl⟩ := hle hy
  by_cases hder : p.derivative * q - p * q.derivative = 0
  · left
    obtain ⟨c, rfl⟩ := ratFunc_const_of_deriv_eq hq hder
    have hqx : (q.map F.subtype).eval x ≠ 0 := htrans q hq
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Subfield.coe_subtype]
    rw [mul_div_cancel_right₀ _ hqx]
    exact c.2
  · right
    exact hnc p q hq hder

end CHField

/--
Assume the continuum hypothesis, then for every $\alpha \in [0, 1]$, there exists a field in
$\mathbb{R}$ with Hausdorff dimension $\alpha$. This is proved in [Ma16b].
-/
theorem erdos_1154.variants.continuumHypothesis_field {a : ℝ≥0∞} (ha : a ∈ Icc 0 1)
    [Fact (ℵ₁ = 𝔠)] :
    ∃ R : Subfield ℝ, dimH (R : Set ℝ) = a := by
  classical
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · refine ⟨⊥, Set.Countable.dimH_zero <| (countable_range ((↑) : ℚ → ℝ)).mono ?_⟩
    simpa using SetLike.coe_subset_coe.2 (bot_le : ⊥ ≤ (Rat.castHom ℝ).fieldRange)
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · refine ⟨⊤, ?_⟩
    rw [Subfield.coe_top]
    exact Real.dimH_univ
  have ha_top : a ≠ ⊤ := ne_top_of_lt (ha1.trans ENNReal.one_lt_top)
  let s : ℝ := a.toReal
  have hs0 : 0 < s := ENNReal.toReal_pos ha0.ne' ha_top
  have hs1 : s < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top ha1
    simpa [s] using this
  have ha_eq : ENNReal.ofReal s = a := ENNReal.ofReal_toReal ha_top
  -- Index type I of order type ω₁ with #I = ℵ₁ = 𝔠
  let I := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hCH0 : (ℵ₁ : Cardinal.{0}) = 𝔠 := by
    rename_i hCH
    have h1 := hCH.out
    rw [← Cardinal.lift_continuum.{_, 0}] at h1
    have h2 : Cardinal.lift.{_, 0} (ℵ₁ : Cardinal.{0}) = Cardinal.lift.{_, 0} (𝔠 : Cardinal.{0}) := by
      simpa using h1
    exact Cardinal.lift_injective h2
  have hcard_I : #I = 𝔠 := by
    rw [Cardinal.mk_ord_toType, hCH0]
  have hcard_code : #(ℕ → ℕ → ℚ × ℚ) = 𝔠 := by
    simp only [Cardinal.mk_arrow, Cardinal.mk_denumerable, Cardinal.lift_id,
      Cardinal.aleph0_power_aleph0, Cardinal.continuum_power_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp (hcard_I.trans hcard_code.symm)
  let G : I → Set ℝ := fun i =>
    if dimH (decodeGDelta (e i)) < ENNReal.ofReal s then decodeGDelta (e i) else ∅
  have hG_lt : ∀ i : I, dimH (G i) < ENNReal.ofReal s := fun i => by
    simp only [G]
    split_ifs with h
    · exact h
    · simpa using ENNReal.ofReal_pos.mpr hs0
  have hIio_cnt : ∀ i : I, Countable (Set.Iio i) := fun i => by
    have hlt : #(Set.Iio i) < ℵ₁ := by
      have h1 : #(Set.Iio i) < #I := Cardinal.mk_Iio_lt i (by simp [I])
      rwa [Cardinal.mk_ord_toType] at h1
    have hle : #(Set.Iio i) ≤ ℵ₀ := by
      by_contra hgt
      push Not at hgt
      exact hlt.not_ge (Cardinal.aleph_one_le_iff.mpr hgt)
    exact Cardinal.mk_le_aleph0_iff.mp hle
  -- Define xSeq : I → ℝ by transfinite recursion along I
  let xSeq : I → ℝ := WellFounded.fix wellFounded_lt fun i rec =>
    let F_lt : Subfield ℝ := Subfield.closure (Set.range fun j : Set.Iio i => rec j.1 j.2)
    have hF_cnt : (F_lt : Set ℝ).Countable := by
      have := hIio_cnt i
      exact countable_subfield_closure (countable_range _)
    (exists_transcendental_in_gDeltaHull hs0 hs1 F_lt hF_cnt (hG_lt i)).choose
  let F_lt (i : I) : Subfield ℝ := Subfield.closure (Set.range fun j : Set.Iio i => xSeq j.1)
  let F_le (i : I) : Subfield ℝ := Subfield.closure (Set.range fun j : Set.Iic i => xSeq j.1)
  have hxSeq_spec : ∀ i : I,
      xSeq i ∉ G i ∧
      (∀ q : Polynomial (F_lt i), q ≠ 0 → (q.map (F_lt i).subtype).eval (xSeq i) ≠ 0) ∧
      (∀ p q : Polynomial (F_lt i), q ≠ 0 → p.derivative * q - p * q.derivative ≠ 0 →
        (p.map (F_lt i).subtype).eval (xSeq i) / (q.map (F_lt i).subtype).eval (xSeq i) ∈
          gDeltaHull s) := by
    intro i
    have hF_cnt : (F_lt i : Set ℝ).Countable := by
      have := hIio_cnt i
      exact countable_subfield_closure (countable_range _)
    have hx_eq : xSeq i = (exists_transcendental_in_gDeltaHull hs0 hs1 (F_lt i)
        hF_cnt (hG_lt i)).choose := by
      conv_lhs => simp only [xSeq, WellFounded.fix_eq]
    rw [hx_eq]
    exact (exists_transcendental_in_gDeltaHull hs0 hs1 (F_lt i) hF_cnt (hG_lt i)).choose_spec
  have hF_le_mono : Monotone F_le := fun i₁ i₂ hle =>
    Subfield.closure_mono (by rintro _ ⟨⟨j, hj⟩, rfl⟩; exact ⟨⟨j, hj.trans hle⟩, rfl⟩)
  let HQ : Set ℝ := gDeltaHull s ∪ Set.range ((↑) : ℚ → ℝ)
  have hF_le_sub : ∀ i : I, (F_le i : Set ℝ) ⊆ HQ := by
    intro i
    refine wellFounded_lt.induction (C := fun i => (F_le i : Set ℝ) ⊆ HQ) i fun i ih => ?_
    have hF_lt_sub : (F_lt i : Set ℝ) ⊆ HQ := by
      by_cases hmin : ∃ j : I, j < i
      · obtain ⟨j₀, hj₀⟩ := hmin
        let U : Subfield ℝ :=
          { carrier := ⋃ j : Set.Iio i, (F_le j.1 : Set ℝ)
            zero_mem' := mem_iUnion.mpr ⟨⟨j₀, Set.mem_Iio.mpr hj₀⟩, zero_mem _⟩
            one_mem' := mem_iUnion.mpr ⟨⟨j₀, Set.mem_Iio.mpr hj₀⟩, one_mem _⟩
            add_mem' := by
              intro x y hx hy
              obtain ⟨⟨j₁, hj₁⟩, hx₁⟩ := mem_iUnion.mp hx
              obtain ⟨⟨j₂, hj₂⟩, hy₂⟩ := mem_iUnion.mp hy
              refine mem_iUnion.mpr
                ⟨⟨max j₁ j₂, Set.mem_Iio.mpr (max_lt (Set.mem_Iio.mp hj₁) (Set.mem_Iio.mp hj₂))⟩, ?_⟩
              exact add_mem (hF_le_mono (le_max_left _ _) hx₁) (hF_le_mono (le_max_right _ _) hy₂)
            neg_mem' := by
              intro x hx; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
              exact mem_iUnion.mpr ⟨j, neg_mem hj⟩
            mul_mem' := by
              intro x y hx hy
              obtain ⟨⟨j₁, hj₁⟩, hx₁⟩ := mem_iUnion.mp hx
              obtain ⟨⟨j₂, hj₂⟩, hy₂⟩ := mem_iUnion.mp hy
              refine mem_iUnion.mpr
                ⟨⟨max j₁ j₂, Set.mem_Iio.mpr (max_lt (Set.mem_Iio.mp hj₁) (Set.mem_Iio.mp hj₂))⟩, ?_⟩
              exact mul_mem (hF_le_mono (le_max_left _ _) hx₁) (hF_le_mono (le_max_right _ _) hy₂)
            inv_mem' := by
              intro x hx; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
              exact mem_iUnion.mpr ⟨j, inv_mem hj⟩ }
        have hle : F_lt i ≤ U := Subfield.closure_le.mpr (by
          rintro _ ⟨⟨j, hj⟩, rfl⟩
          exact mem_iUnion.mpr ⟨⟨j, hj⟩, Subfield.subset_closure ⟨⟨j, Set.mem_Iic.mpr le_rfl⟩, rfl⟩⟩)
        intro y hy
        obtain ⟨⟨j, hj⟩, hyj⟩ := mem_iUnion.mp (hle hy)
        exact ih j (Set.mem_Iio.mp hj) hyj
      · push Not at hmin
        have hemp : (Set.range fun j : Set.Iio i => xSeq j.1) = ∅ := by
          ext y; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
          rintro ⟨j, hj⟩ _; exact (hmin j).not_gt (Set.mem_Iio.mp hj)
        have hbot : F_lt i = ⊥ := by simp [F_lt, hemp]
        intro y hy
        rw [hbot] at hy
        right
        have hsub : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange := bot_le
        simpa using SetLike.coe_subset_coe.mpr hsub hy
    have hF_le_eq : F_le i ≤ Subfield.closure ((F_lt i : Set ℝ) ∪ {xSeq i}) := by
      refine Subfield.closure_le.mpr ?_
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hj) with hlt | rfl
      · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure ⟨⟨j, Set.mem_Iio.mpr hlt⟩, rfl⟩))
      · exact Subfield.subset_closure (Or.inr rfl)
    have hstep := subfield_closure_insert_subset (s := s) (F_lt i)
      (hxSeq_spec i).2.1 (hxSeq_spec i).2.2
    intro y hy
    rcases hstep (hF_le_eq hy) with hyF | hyG
    · exact hF_lt_sub hyF
    · exact Or.inl hyG
  -- Final subfield R = ⋃ i : I, F_le i
  have hI_ne : Nonempty I := by
    apply Cardinal.mk_ne_zero_iff.mp
    rw [hcard_I]; exact Cardinal.continuum_ne_zero
  let i₀ : I := Classical.arbitrary I
  let R : Subfield ℝ :=
    { carrier := ⋃ i : I, (F_le i : Set ℝ)
      zero_mem' := mem_iUnion.mpr ⟨i₀, zero_mem _⟩
      one_mem' := mem_iUnion.mpr ⟨i₀, one_mem _⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨i₁, hx₁⟩ := mem_iUnion.mp hx
        obtain ⟨i₂, hy₂⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨max i₁ i₂,
          add_mem (hF_le_mono (le_max_left _ _) hx₁) (hF_le_mono (le_max_right _ _) hy₂)⟩
      neg_mem' := by
        intro x hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨i, neg_mem hi⟩
      mul_mem' := by
        intro x y hx hy
        obtain ⟨i₁, hx₁⟩ := mem_iUnion.mp hx
        obtain ⟨i₂, hy₂⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨max i₁ i₂,
          mul_mem (hF_le_mono (le_max_left _ _) hx₁) (hF_le_mono (le_max_right _ _) hy₂)⟩
      inv_mem' := by
        intro x hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨i, inv_mem hi⟩ }
  refine ⟨R, le_antisymm ?_ ?_⟩
  · -- Upper bound: R ⊆ gDeltaHull s ∪ ℚ
    have hR_sub : (R : Set ℝ) ⊆ HQ := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hF_le_sub i hi
    calc dimH (R : Set ℝ) ≤ dimH HQ := dimH_mono hR_sub
      _ = dimH (gDeltaHull s) ⊔ dimH (Set.range ((↑) : ℚ → ℝ)) := dimH_union _ _
      _ = dimH (gDeltaHull s) := by
          rw [(countable_range ((↑) : ℚ → ℝ)).dimH_zero]
          exact max_eq_left zero_le
      _ ≤ ENNReal.ofReal s := dimH_gDeltaHull_le hs0 hs1
      _ = a := ha_eq
  · -- Lower bound: if dimH R < a, then R ⊆ decodeGDelta f = G i, contradicting xSeq i ∈ R \ G i
    rw [← ha_eq]
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨f, hRf, hf_lt⟩ := exists_gDelta_hull_of_dimH_lt hs0 hlt
    let i : I := e.symm f
    have hGi : G i = decodeGDelta f := by
      simp only [G, i, Equiv.apply_symm_apply, hf_lt, ↓reduceIte]
    have hxR : xSeq i ∈ (R : Set ℝ) :=
      mem_iUnion.mpr ⟨i, Subfield.subset_closure ⟨⟨i, Set.mem_Iic.mpr le_rfl⟩, rfl⟩⟩
    exact (hxSeq_spec i).1 (hGi ▸ hRf hxR)

end Erdos1154
