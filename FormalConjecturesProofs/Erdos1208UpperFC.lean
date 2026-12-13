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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 1208: Integer-Grid Upper Bound `F_d(n) = O(n^(1/d))`

Proves `Erdos1208.erdos_1208.upper_bound`: for every `d ≥ 2`, an `n`-point subset of the
integer grid `{0, …, m - 1}^d` (with `m = ⌈n^(1/d)⌉`) determines at most `d * m^2` distinct
nonzero squared distances, so any pairwise-distinct-distance subset has size `O_d(n^(1/d))`.
-/

@[expose] public section

open Filter
open scoped Asymptotics

/-- A set `A` in a metric space has *pairwise distinct distances* if any two pairs of distinct
points of `A` realising the same distance are equal as unordered pairs. -/
def PairwiseDistinctDistances {X : Type*} [MetricSpace X] (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

namespace Erdos1208

/-- A finite set has distinct distances if equal distances between pairs of distinct points
determine the same unordered pair. -/
def HasDistinctDistances {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  PairwiseDistinctDistances (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Largest cardinality of a distinct-distance subset of `P`. -/
noncomputable def maxDistinctDistanceSubset {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {m | ∃ S ⊆ P, HasDistinctDistances S ∧ S.card = m}

/-- Minimum, over all `n`-point sets in `ℝ^d`, of the largest cardinality of a
distinct-distance subset. -/
noncomputable def F (d n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧ maxDistinctDistanceSubset P = m}

/-- Embedding of the integer grid `(Fin m)^d` into `EuclideanSpace ℝ (Fin d)`. -/
private def gridPt {d m : ℕ} (v : Fin d → Fin m) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (v i : ℝ))

private lemma gridPt_injective {d m : ℕ} : Function.Injective (@gridPt d m) := by
  intro u v huv
  have h1 := congrArg (WithLp.equiv 2 (Fin d → ℝ)) huv
  simp only [gridPt, Equiv.apply_symm_apply] at h1
  ext i
  have hi : ((u i : ℕ) : ℝ) = ((v i : ℕ) : ℝ) := congrFun h1 i
  exact Nat.cast_injective hi

/-- Integer squared Euclidean distance between two grid points. -/
private def gridSqDist {d m : ℕ} (u v : Fin d → Fin m) : ℕ :=
  ∑ i : Fin d, ((u i : ℕ) - (v i : ℕ) + ((v i : ℕ) - (u i : ℕ))) ^ 2

private lemma sq_nat_abs_diff (a b : ℕ) :
    (((a - b + (b - a)) ^ 2 : ℕ) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases le_total a b with h | h
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, zero_add]
    push_cast [Nat.cast_sub h]
    ring
  · have h1 : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, add_zero]
    push_cast [Nat.cast_sub h]
    ring

private lemma dist_gridPt_sq {d m : ℕ} (u v : Fin d → Fin m) :
    dist (gridPt u) (gridPt v) ^ 2 = (gridSqDist u v : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [gridSqDist, gridPt, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(u i : ℝ) - (v i : ℝ)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, sq_nat_abs_diff]

private lemma gridSqDist_le {d m : ℕ} (u v : Fin d → Fin m) :
    gridSqDist u v ≤ d * m ^ 2 := by
  unfold gridSqDist
  calc ∑ i : Fin d, ((u i : ℕ) - (v i : ℕ) + ((v i : ℕ) - (u i : ℕ))) ^ 2
      ≤ ∑ _i : Fin d, m ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hu : (u i : ℕ) < m := (u i).isLt
        have hv : (v i : ℕ) < m := (v i).isLt
        have hdiff : (u i : ℕ) - (v i : ℕ) + ((v i : ℕ) - (u i : ℕ)) ≤ m := by omega
        exact Nat.pow_le_pow_left hdiff 2
    _ = d * m ^ 2 := by simp

private lemma gridSqDist_pos_of_ne {d m : ℕ} {u v : Fin d → Fin m} (h : u ≠ v) :
    0 < gridSqDist u v := by
  have hdist : 0 < dist (gridPt u) (gridPt v) :=
    dist_pos.mpr fun heq => h (gridPt_injective heq)
  have hsq : (0 : ℝ) < (gridSqDist u v : ℝ) := by
    rw [← dist_gridPt_sq]
    positivity
  exact_mod_cast hsq

/-- Any distinct-distance subset of the `m`-grid in `ℝ^d` satisfies `|S|*(|S|-1) ≤ 2 * d * m^2`. -/
private lemma card_distinct_subset_grid {d m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ x ∈ S, ∃ u : Fin d → Fin m, gridPt u = x)
    (hdist : HasDistinctDistances S) :
    S.card * (S.card - 1) ≤ 2 * (d * m ^ 2) := by
  classical
  -- Map each ordered pair `(x, y) ∈ S.offDiag` to its integer squared distance `k ∈ Icc 1 (d * m^2)`.
  let sqD : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℕ := fun p =>
    if hx : p.1 ∈ S then
      if hy : p.2 ∈ S then
        gridSqDist (Classical.choose (hsub p.1 hx)) (Classical.choose (hsub p.2 hy))
      else 0
    else 0
  have hsqD_eq : ∀ p ∈ S.offDiag, (sqD p : ℝ) = dist p.1 p.2 ^ 2 := by
    intro p hp
    have hx : p.1 ∈ S := (Finset.mem_offDiag.mp hp).1
    have hy : p.2 ∈ S := (Finset.mem_offDiag.mp hp).2.1
    simp only [sqD, hx, hy, ↓reduceDIte]
    rw [← dist_gridPt_sq, Classical.choose_spec (hsub p.1 hx),
      Classical.choose_spec (hsub p.2 hy)]
  have hmaps : ∀ p ∈ S.offDiag, sqD p ∈ Finset.Icc 1 (d * m ^ 2) := by
    intro p hp
    have hx : p.1 ∈ S := (Finset.mem_offDiag.mp hp).1
    have hy : p.2 ∈ S := (Finset.mem_offDiag.mp hp).2.1
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    simp only [sqD, hx, hy, ↓reduceDIte, Finset.mem_Icc]
    have hu_ne : Classical.choose (hsub p.1 hx) ≠ Classical.choose (hsub p.2 hy) := by
      intro heq
      apply hne
      rw [← Classical.choose_spec (hsub p.1 hx), ← Classical.choose_spec (hsub p.2 hy), heq]
    exact ⟨gridSqDist_pos_of_ne hu_ne, gridSqDist_le _ _⟩
  have hfiber : ∀ k ∈ Finset.Icc 1 (d * m ^ 2),
      (S.offDiag.filter fun p => sqD p = k).card ≤ 2 := by
    intro k _
    set Fk := S.offDiag.filter fun p => sqD p = k
    rcases Fk.eq_empty_or_nonempty with hEmpty | ⟨p₀, hp₀⟩
    · simp [hEmpty]
    · have hsub2 : Fk ⊆ {p₀, (p₀.2, p₀.1)} := by
        intro p hp
        have hp_off : p ∈ S.offDiag := (Finset.mem_filter.mp hp).1
        have hp0_off : p₀ ∈ S.offDiag := (Finset.mem_filter.mp hp₀).1
        have hsq_eq : dist p.1 p.2 ^ 2 = dist p₀.1 p₀.2 ^ 2 := by
          rw [← hsqD_eq p hp_off, ← hsqD_eq p₀ hp0_off,
            (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hp₀).2]
        have hd_eq : dist p.1 p.2 = dist p₀.1 p₀.2 := by
          nlinarith [dist_nonneg (x := p.1) (y := p.2), dist_nonneg (x := p₀.1) (y := p₀.2)]
        have hp_mem := Finset.mem_offDiag.mp hp_off
        have hp0_mem := Finset.mem_offDiag.mp hp0_off
        have hor := hdist p.1 (Finset.mem_coe.mpr hp_mem.1) p.2 (Finset.mem_coe.mpr hp_mem.2.1)
          p₀.1 (Finset.mem_coe.mpr hp0_mem.1) p₀.2 (Finset.mem_coe.mpr hp0_mem.2.1)
          hp_mem.2.2 hp0_mem.2.2 hd_eq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
  calc S.card * (S.card - 1)
      = S.offDiag.card := by
        rw [Finset.offDiag_card]
        rcases Nat.eq_zero_or_pos S.card with h0 | hpos
        · simp [h0]
        · rw [Nat.mul_sub_one]
    _ = ∑ k ∈ Finset.Icc 1 (d * m ^ 2), (S.offDiag.filter fun p => sqD p = k).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _k ∈ Finset.Icc 1 (d * m ^ 2), 2 := Finset.sum_le_sum hfiber
    _ = 2 * (d * m ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        omega

/--
The integer grid gives `F_d(n) ≪ n^(1/d)` for `d ≥ 2`.
-/
theorem erdos_1208.upper_bound (d : ℕ) (hd : 2 ≤ d) :
    (fun n => (F d n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  -- Constant `C = 2 * (√(2 * d) + 2) + 1` works for all `n ≥ 1`.
  refine Asymptotics.IsBigO.of_bound (4 * (d : ℝ) + 4) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hr_ge1 : (1 : ℝ) ≤ r := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  set m : ℕ := Nat.ceil r
  have hm_ge : r ≤ (m : ℝ) := Nat.le_ceil r
  have hm_le : (m : ℝ) ≤ r + 1 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ r)
    linarith
  have hm_pow_ge : n ≤ m ^ d := by
    have hr_pow : r ^ d = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_pos.ne',
        Real.rpow_one]
    have hle : (n : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← hr_pow]
      exact pow_le_pow_left₀ (by linarith) hm_ge d
    exact_mod_cast hle
  -- Build the full grid `G` of size `m^d` in `ℝ^d`, then take an `n`-element subset `P`.
  let G : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ : Finset (Fin d → Fin m)).image gridPt
  have hG_card : G.card = m ^ d := by
    rw [Finset.card_image_of_injective _ gridPt_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨P, hPG, hPcard⟩ := Finset.exists_subset_card_eq (hG_card ▸ hm_pow_ge)
  have hF_le : F d n ≤ maxDistinctDistanceSubset P :=
    Nat.sInf_le ⟨P, hPcard, rfl⟩
  have hmax_le : maxDistinctDistanceSubset P ≤ 2 * d * m + 1 := by
    apply csSup_le
    · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
      intro x hx; simp at hx
    · rintro k ⟨S, hSP, hSdist, rfl⟩
      have hSgrid : ∀ x ∈ S, ∃ u : Fin d → Fin m, gridPt u = x := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hPG (hSP hx))
        exact ⟨u, rfl⟩
      have hquad := card_distinct_subset_grid hSgrid hSdist
      by_contra hgt
      push Not at hgt
      have h1 : 2 * d * m + 2 ≤ S.card := hgt
      have h2 : 2 * d * m + 1 ≤ S.card - 1 := by omega
      have h3 : (2 * d * m + 2) * (2 * d * m + 1) ≤ S.card * (S.card - 1) :=
        Nat.mul_le_mul h1 h2
      have h4 : 2 * (d * m ^ 2) < (2 * d * m + 2) * (2 * d * m + 1) := by
        have hdd : d ≤ d * d := Nat.le_mul_self d
        have hdm : d * m ^ 2 ≤ d * d * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hdd
        have hexp : (2 * d * m + 2) * (2 * d * m + 1) = 4 * (d * d * m ^ 2) + 6 * d * m + 2 := by
          ring
        omega
      omega
  have hF_real : (F d n : ℝ) ≤ (2 * d * m + 1 : ℕ) := by
    exact_mod_cast hF_le.trans hmax_le
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r)]
  have hbound : ((2 * d * m + 1 : ℕ) : ℝ) ≤ (4 * (d : ℝ) + 4) * r := by
    push_cast
    nlinarith
  exact hF_real.trans hbound


end Erdos1208
