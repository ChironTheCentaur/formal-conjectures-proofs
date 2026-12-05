module

public import Mathlib

/-!
# Erdős Problem 1121, higher-dimensional variant (Goodman–Goodman 1945)

Statement and docstring of `Erdos1121.erdos_1121.variants.higher_dimension` copied verbatim from
`google-deepmind/formal-conjectures` @ `5df6107b116f`, `FormalConjectures/ErdosProblems/1121.lean`.

*References:*
- [GoGo45] Goodman, A. W. and Goodman, R. E., *A circle covering theorem*. Amer. Math. Monthly
  (1945), 494-498.

Related prior work: the planar case `erdos_1121` was formalized by Aristotle and Amogh Parab in
`plby/lean-proofs` (`src/v4.29.1/ErdosProblems/Erdos1121.lean`). No code from it is used here.

## Proof outline

Take the Goodman–Goodman centre `z = (∑ rⱼ cⱼ) / R` with `R = ∑ rⱼ`. For a ball `i`, project every
ball onto the unit direction `u` of `cᵢ - z`: ball `j` projects onto the interval
`[xⱼ - rⱼ, xⱼ + rⱼ]` with `xⱼ = ⟪u, cⱼ⟫`. A point strictly between two projected centres that no
interval covers would give a hyperplane `⟪u, ·⟫ = s` missing every ball and separating them, so
the intervals have no gap (`gap_of_sep`). For the right endpoints `eⱼ = xⱼ + rⱼ`, the segment
`(eⱼ, eᵢ]` is then covered by the intervals whose right endpoint exceeds `eⱼ`, which bounds
`eᵢ - eⱼ` by their total length (`sub_le_of_cover`). Summing against the weights `rⱼ`, each
unordered pair is counted at most once, which gives `∑ rⱼ (eᵢ - xⱼ) ≤ R²` (`oneDim`), i.e.
`‖cᵢ - z‖ + rᵢ ≤ R`.
-/

@[expose] public section

namespace Erdos1121

open scoped EuclideanGeometry

namespace GoodmanAux

/-- If every point of `(a, b]` lies in one of the intervals `[x l - r l, x l + r l]`, `l ∈ S`,
then `b - a` is at most their total length. -/
theorem sub_le_of_cover {ι : Type*} (S : Finset ι) (x r : ι → ℝ) (hr : ∀ l, 0 ≤ r l) (a b : ℝ)
    (h : ∀ s, a < s → s ≤ b → ∃ l ∈ S, |s - x l| ≤ r l) :
    b - a ≤ ∑ l ∈ S, 2 * r l := by
  have hsub : Set.Ioc a b ⊆ ⋃ l ∈ S, Set.Icc (x l - r l) (x l + r l) := by
    intro s hs
    obtain ⟨l, hl, hls⟩ := h s hs.1 hs.2
    simp only [Set.mem_iUnion]
    have := abs_le.mp hls
    exact ⟨l, hl, by constructor <;> linarith [this.1, this.2]⟩
  have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  have h2 := MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume) S
    (fun l => Set.Icc (x l - r l) (x l + r l))
  rw [Real.volume_Ioc] at h1
  simp only [Real.volume_Icc] at h2
  have hnn : 0 ≤ ∑ l ∈ S, 2 * r l := Finset.sum_nonneg fun l _ => by linarith [hr l]
  have h3 : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal (∑ l ∈ S, 2 * r l) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => by linarith [hr l])]
    refine h1.trans (h2.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    ring
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp h3

/-- The one-dimensional Goodman–Goodman inequality: if the intervals `[x j - r j, x j + r j]`
leave no uncovered point strictly between two centres, then for every `i`,
`∑ j, r j * (x i + r i - x j) ≤ (∑ j, r j) ^ 2`. -/
theorem oneDim {n : ℕ} (x r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hgap : ∀ s : ℝ, (∃ i, x i < s) → (∃ i, s < x i) → ∃ j, |s - x j| ≤ r j) (i : Fin n) :
    ∑ j, r j * (x i + r i - x j) ≤ (∑ j, r j) ^ 2 := by
  classical
  have key : ∀ j, (x i + r i) - (x j + r j) ≤
      ∑ l ∈ Finset.univ.filter (fun l => x j + r j < x l + r l), 2 * r l := by
    intro j
    refine sub_le_of_cover _ x r (fun l => (hr l).le) _ _ ?_
    intro s hs1 hs2
    by_cases hcov : |s - x i| ≤ r i
    · refine ⟨i, ?_, hcov⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    · have hxi : s < x i := by
        by_contra hc
        push Not at hc
        apply hcov
        rw [abs_le]
        constructor <;> linarith [hr i]
      obtain ⟨l, hl⟩ := hgap s ⟨j, by linarith [hr j]⟩ ⟨i, hxi⟩
      refine ⟨l, ?_, hl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linarith [(abs_le.mp hl).2]
  -- the weighted sum of the per-`j` bounds
  have hstep : ∑ j, r j * ((x i + r i) - (x j + r j)) ≤
      ∑ j, ∑ l, (if x j + r j < x l + r l then 2 * (r j * r l) else 0) := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc r j * ((x i + r i) - (x j + r j))
        ≤ r j * ∑ l ∈ Finset.univ.filter (fun l => x j + r j < x l + r l), 2 * r l :=
          mul_le_mul_of_nonneg_left (key j) (hr j).le
      _ = ∑ l, (if x j + r j < x l + r l then 2 * (r j * r l) else 0) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
  -- each unordered pair counted at most once
  have hAB : (∑ j, ∑ l, (if x j + r j < x l + r l then r j * r l else 0)) =
      ∑ j, ∑ l, (if x l + r l < x j + r j then r j * r l else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  have hpair : (∑ j, ∑ l, (if x j + r j < x l + r l then r j * r l else 0)) +
      (∑ j, ∑ l, (if x l + r l < x j + r j then r j * r l else 0)) +
      ∑ j, r j * r j ≤ (∑ j, r j) ^ 2 := by
    have hsq : (∑ j, r j) ^ 2 = ∑ j, ∑ l, r j * r l := by
      rw [sq, Finset.sum_mul_sum]
    have hdiag : ∑ j, r j * r j = ∑ j, ∑ l, (if j = l then r j * r l else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [hdiag, hsq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have hp : 0 < r j * r l := mul_pos (hr j) (hr l)
    by_cases hjl : j = l
    · subst hjl
      simp
    · simp only [hjl, ite_false, add_zero]
      split_ifs with h1 h2 <;> linarith
  have hexp : ∑ j, r j * (x i + r i - x j) =
      ∑ j, r j * ((x i + r i) - (x j + r j)) + ∑ j, r j * r j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2T : ∑ j, ∑ l, (if x j + r j < x l + r l then 2 * (r j * r l) else 0) =
      (∑ j, ∑ l, (if x j + r j < x l + r l then r j * r l else 0)) +
      ∑ j, ∑ l, (if x j + r j < x l + r l then r j * r l else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [hexp]
  linarith [hstep, h2T, hpair, hAB]

/-- Non-separation in the form of `erdos_1121.variants.higher_dimension` makes the projections of
the balls on a unit vector gap-free. -/
theorem gap_of_sep {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (hsep : ∀ (v : EuclideanSpace ℝ (Fin d)) (t : ℝ), v ≠ 0 →
      (∀ i, ∀ p ∈ Metric.closedBall (c i) (r i), inner ℝ v p ≠ t) →
      (∀ i, inner ℝ v (c i) < t) ∨ (∀ i, t < inner ℝ v (c i)))
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    ∀ s : ℝ, (∃ i, inner ℝ u (c i) < s) → (∃ i, s < inner ℝ u (c i)) →
      ∃ j, |s - inner ℝ u (c j)| ≤ r j := by
  rintro s ⟨a, ha⟩ ⟨b, hb⟩
  by_contra hcon
  push Not at hcon
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  rcases hsep u s hu0 (by
    intro j p hp heq
    apply (hcon j).not_ge
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    have : |inner ℝ u p - inner ℝ u (c j)| ≤ r j := by
      rw [← inner_sub_right]
      calc |inner ℝ u (p - c j)| ≤ ‖u‖ * ‖p - c j‖ := abs_real_inner_le_norm _ _
        _ ≤ r j := by rw [hu, one_mul]; exact hp
    rwa [heq] at this) with h | h
  · exact lt_asymm (h b) hb
  · exact lt_asymm (h a) ha

end GoodmanAux

/--
The proof of Goodman and Goodman [GoGo45] also generalises to higher dimensions: if
$B_1,\ldots,B_n$ are balls in $\mathbb{R}^d$ with radii $r_1,\ldots,r_n$ such that no hyperplane
disjoint from all the balls divides them into two non-empty sets then the balls can be covered by
a ball of radius $r=\sum r_i$.
-/
theorem erdos_1121.variants.higher_dimension {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ (v : EuclideanSpace ℝ (Fin d)) (t : ℝ), v ≠ 0 →
      (∀ i, ∀ p ∈ Metric.closedBall (c i) (r i), inner ℝ v p ≠ t) →
      (∀ i, inner ℝ v (c i) < t) ∨ (∀ i, t < inner ℝ v (c i))) :
    ∃ z : EuclideanSpace ℝ (Fin d),
      (⋃ i, Metric.closedBall (c i) (r i)) ⊆ Metric.closedBall z (∑ i, r i) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨0, by simp⟩
  set R := ∑ i, r i with hR
  have hRpos : 0 < R :=
    Finset.sum_pos (fun i _ => hr i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set z : EuclideanSpace ℝ (Fin d) := R⁻¹ • ∑ j, r j • c j with hz
  refine ⟨z, ?_⟩
  intro p hp
  simp only [Set.mem_iUnion] at hp
  obtain ⟨i, hi⟩ := hp
  rw [Metric.mem_closedBall] at hi ⊢
  have hri : r i ≤ R :=
    Finset.single_le_sum (f := r) (fun j _ => (hr j).le) (Finset.mem_univ i)
  have hci : dist (c i) z ≤ R - r i := by
    rw [dist_eq_norm]
    set w := c i - z with hw
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]
      linarith
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w with hu
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
    have h1 := GoodmanAux.oneDim (fun j => inner ℝ u (c j)) r hr
      (GoodmanAux.gap_of_sep c r hsep u hun) i
    -- ⟪u, w⟫ = ‖w‖
    have huw : inner ℝ u w = ‖w‖ := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    -- ⟪u, z⟫ = R⁻¹ ∑ rⱼ ⟪u, cⱼ⟫
    have huz : inner ℝ u z = R⁻¹ * ∑ j, r j * inner ℝ u (c j) := by
      rw [hz, real_inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right]
    have hwx : ‖w‖ = inner ℝ u (c i) - R⁻¹ * ∑ j, r j * inner ℝ u (c j) := by
      rw [← huw, hw, inner_sub_right, huz]
    have hsum : ∑ j, r j * (inner ℝ u (c i) + r i - inner ℝ u (c j)) =
        R * (inner ℝ u (c i) + r i) - ∑ j, r j * inner ℝ u (c j) := by
      rw [hR, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum] at h1
    rw [hwx]
    have hRinv : R⁻¹ * (R * (inner ℝ u (c i) + r i) - ∑ j, r j * inner ℝ u (c j))
        ≤ R⁻¹ * R ^ 2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hRpos.le)
    have e1 : R⁻¹ * (R * (inner ℝ u (c i) + r i) - ∑ j, r j * inner ℝ u (c j)) =
        (inner ℝ u (c i) + r i) - R⁻¹ * ∑ j, r j * inner ℝ u (c j) := by
      field_simp
    have e2 : R⁻¹ * R ^ 2 = R := by
      field_simp
    linarith
  calc dist p z ≤ dist p (c i) + dist (c i) z := dist_triangle _ _ _
    _ ≤ r i + (R - r i) := add_le_add hi hci
    _ = R := by ring

end Erdos1121
