module

public import Mathlib
public import FormalConjecturesProofs.Erdos100KanoldFC

/-!
# Erdős Problem 100: Kanold's `n^{3/4}` diameter bound, with a constant (no hypotheses)

*Reference:* [erdosproblems.com/100](https://www.erdosproblems.com/100).

Upstream: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/100.lean`, `erdos_100.variants.kanold`, which reads

    ∃ C > 0, ∀ᶠ n in atTop, ∀ A, A.card = n → DistancesSeparated A → diam A ≥ n ^ (3/4)

The `C` there is never used, so the upstream statement asks for the constant `1`. This file
proves the statement with the constant in place (`diam A ≥ C n^{3/4}`, here `C = 1/7`), with no
hypotheses, and in fact for every `n ≥ 2`. The constant-`1` form stays conditional
(`Erdos100.erdos_100.variants.kanold_of_szekely` in `Erdos100KanoldFC`): the argument below gives
`n³ ≤ 1728 D⁴` and cannot reach constant `1` by itself.

## The argument (our own write-up; Kanold's paper was not available to us)

Let `A` have `n ≥ 2` points, diameter `D`, and let `x ≠ y` realise the minimum distance `δ`.
Every nonzero distance is `≥ 1`, so `1 ≤ δ ≤ D`.

* **Two-circle count.** Every `z ∈ A` is fixed, up to two choices, by `(|zx|, |zy|)`. Both
  coordinates lie in `T = {0} ∪ {distances}`, a set whose elements are pairwise `≥ 1` apart and
  which has at most `D + 1` elements; and `||zx| - |zy|| ≤ |xy| = δ`. For each `a ∈ T` at most
  `2δ + 1` elements `b ∈ T` have `|a - b| ≤ δ`. So `n ≤ 2 (D + 1)(2δ + 1)`.
* **Packing.** The balls of radius `δ/2` around the points are disjoint and lie in the ball of
  radius `D + δ/2` around `x`, so `n δ² ≤ (2D + δ)²`.
* **Balance.** If `δ³ ≤ D` the first bound gives `n ≤ 12 D δ`, so `n³ ≤ 1728 D⁴`. If `δ³ > D`
  the second gives `n ≤ 9 D² / δ²`, so `n³ ≤ 729 D⁶/δ⁶ < 729 D⁴`.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric Filter Real MeasureTheory
open scoped EuclideanGeometry

namespace Erdos100

namespace KanoldUncond

open Kanold

/-- A finite set of reals whose elements are pairwise at least `1` apart has at most `2δ + 1`
elements in any closed interval `[a - δ, a + δ]` with `δ ≥ 0`. -/
lemma card_window_le (T : Finset ℝ) (hsep : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → 1 ≤ |u - v|)
    (a δ : ℝ) (hδ : 0 ≤ δ) :
    ((T.filter fun b => |a - b| ≤ δ).card : ℝ) ≤ 2 * δ + 1 := by
  classical
  set W := T.filter fun b => |a - b| ≤ δ
  let g : ℝ → ℝ := fun b => b - (a - δ) + 1
  have hg : Function.Injective g := fun u v h => by simpa [g] using h
  have hcard : (W.image g).card = W.card := Finset.card_image_of_injective _ hg
  have hmemW : ∀ b ∈ W, b ∈ T ∧ |a - b| ≤ δ := fun b hb => Finset.mem_filter.1 hb
  have key := card_le_of_separated (W.image g) ?_ ?_ (2 * δ + 1) (by linarith) ?_
  · rw [hcard] at key; exact key
  · intro u hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hu
    have := (hmemW b hb).2
    have := abs_le.1 this
    simp only [g]; linarith [this.1, this.2]
  · intro u hu v hv huv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hv
    have hbc : b ≠ c := fun h => huv (by rw [h])
    have := hsep b (hmemW b hb).1 c (hmemW c hc).1 hbc
    simpa [g, show b - (a - δ) + 1 - (c - (a - δ) + 1) = b - c by ring] using this
  · intro u hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hu
    have := abs_le.1 (hmemW b hb).2
    simp only [g]; linarith [this.1, this.2]

/-- `{0} ∪ distinctDistances A` is `1`-separated when `A` has separated distances. -/
lemma sep_insert_zero {A : Finset ℝ²} (hA : DistancesSeparated A) :
    ∀ u ∈ insert (0 : ℝ) (distinctDistances A), ∀ v ∈ insert (0 : ℝ) (distinctDistances A),
      u ≠ v → 1 ≤ |u - v| := by
  have key : ∀ u ∈ distinctDistances A, ∀ v ∈ insert (0 : ℝ) (distinctDistances A),
      u ≠ v → 1 ≤ |u - v| := by
    intro u hu v hv huv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · have := one_le_of_mem hA hu
      rw [sub_zero, abs_of_pos (by linarith)]; exact this
    · obtain ⟨p₁, hp₁, q₁, hq₁, -, rfl⟩ := mem_distinctDistances.1 hu
      obtain ⟨p₂, hp₂, q₂, hq₂, -, rfl⟩ := mem_distinctDistances.1 hv
      exact hA p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ huv
  intro u hu v hv huv
  rcases Finset.mem_insert.1 hu with rfl | hu
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · exact absurd rfl huv
    · have := key v hv 0 (Finset.mem_insert_self _ _) (Ne.symm huv)
      rwa [abs_sub_comm] at this
  · exact key u hu v hv huv

/-- **Two-circle count.** If `x ≠ y` in `A` are at distance `δ`, then
`|A| ≤ 2 (k + 1)(2δ + 1)` where `k` is the number of distinct nonzero distances. -/
theorem card_le_two_circle {A : Finset ℝ²} (hA : DistancesSeparated A) {x y : ℝ²}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    (A.card : ℝ) ≤ 2 * (((distinctDistances A).card : ℝ) + 1) * (2 * dist x y + 1) := by
  classical
  set δ := dist x y
  set D0 : Finset ℝ := insert 0 (distinctDistances A) with hD0
  have hD0card : (D0.card : ℝ) ≤ (distinctDistances A).card + 1 := by
    exact_mod_cast Finset.card_insert_le _ _
  have hmem : ∀ z ∈ A, ∀ w ∈ A, dist z w ∈ D0 := by
    intro z hz w hw
    by_cases hzw : z = w
    · subst hzw; simp [hD0]
    · exact Finset.mem_insert_of_mem (mem_distinctDistances.2 ⟨z, hz, w, hw, hzw, rfl⟩)
  let f : ℝ² → ℝ × ℝ := fun z => (dist z x, dist z y)
  let P : Finset (ℝ × ℝ) := (D0 ×ˢ D0).filter fun v => |v.1 - v.2| ≤ δ
  have himg : A.image f ⊆ P := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hmem z hz x hx, hmem z hz y hy⟩, ?_⟩
    show |dist z x - dist z y| ≤ dist x y
    rw [dist_comm z x, dist_comm z y]
    exact abs_dist_sub_le x y z
  have hfib : ∀ v ∈ A.image f, (A.filter fun z => f z = v).card ≤ 2 := by
    intro v _
    refine card_le_two_of_dist_eq hxy _ v.1 v.2 ?_ ?_
    · intro z hz; exact congrArg Prod.fst (Finset.mem_filter.1 hz).2
    · intro z hz; exact congrArg Prod.snd (Finset.mem_filter.1 hz).2
  have h1 : (A.card : ℝ) ≤ 2 * (A.image f).card := by
    exact_mod_cast Finset.card_le_mul_card_image A 2 hfib
  have h2 : ((A.image f).card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card himg
  -- fibre count of `P` over the first coordinate
  have hmaps : ((P : Set (ℝ × ℝ))).MapsTo Prod.fst D0 := by
    intro v hv
    exact (Finset.mem_product.1 (Finset.mem_filter.1 hv).1).1
  have hP := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ a ∈ D0, (({v ∈ P | v.1 = a}).card : ℝ) ≤ 2 * δ + 1 := by
    intro a _
    have hinj : (({v ∈ P | v.1 = a}).image Prod.snd).card = ({v ∈ P | v.1 = a}).card := by
      refine Finset.card_image_of_injOn ?_
      intro v hv w hw h
      have hv1 := (Finset.mem_filter.1 hv).2
      have hw1 := (Finset.mem_filter.1 hw).2
      exact Prod.ext (hv1.trans hw1.symm) h
    have hsub : ({v ∈ P | v.1 = a}).image Prod.snd ⊆ D0.filter fun b => |a - b| ≤ δ := by
      intro b hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨hvP, hva⟩ := Finset.mem_filter.1 hv
      obtain ⟨hvprod, hvδ⟩ := Finset.mem_filter.1 hvP
      refine Finset.mem_filter.2 ⟨(Finset.mem_product.1 hvprod).2, ?_⟩
      rw [← hva]; exact hvδ
    have := card_window_le D0 (sep_insert_zero hA) a δ dist_nonneg
    calc (({v ∈ P | v.1 = a}).card : ℝ) = (({v ∈ P | v.1 = a}).image Prod.snd).card := by
          rw [hinj]
      _ ≤ (D0.filter fun b => |a - b| ≤ δ).card := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ 2 * δ + 1 := this
  have h3 : (P.card : ℝ) ≤ D0.card * (2 * δ + 1) := by
    rw [hP]; push_cast
    calc ∑ a ∈ D0, (({v ∈ P | v.1 = a}).card : ℝ) ≤ ∑ _a ∈ D0, (2 * δ + 1) :=
          Finset.sum_le_sum hfiber
      _ = D0.card * (2 * δ + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hδ : 0 ≤ 2 * δ + 1 := by positivity
  have h4 : (D0.card : ℝ) * (2 * δ + 1) ≤ ((distinctDistances A).card + 1) * (2 * δ + 1) :=
    mul_le_mul_of_nonneg_right hD0card hδ
  linarith

/-- **Packing.** If the points of `A` are pairwise at least `δ > 0` apart and all lie within `R`
of `x`, then `|A| δ² ≤ (2R + δ)²`. -/
theorem card_mul_sq_le_packing (A : Finset ℝ²) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → δ ≤ dist p q) (x : ℝ²) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ p ∈ A, dist p x ≤ R) :
    (A.card : ℝ) * δ ^ 2 ≤ (2 * R + δ) ^ 2 := by
  classical
  have hr : 0 < δ / 2 := by positivity
  have hdisj : (A : Set ℝ²).PairwiseDisjoint fun p => ball p (δ / 2) := by
    intro p hp q hq hpq
    refine Set.disjoint_left.2 fun z hzp hzq => ?_
    have h1 := mem_ball.1 hzp
    have h2 := mem_ball.1 hzq
    have := hsep p hp q hq hpq
    have := dist_triangle_left p q z
    linarith
  have hsub : (⋃ p ∈ A, ball p (δ / 2)) ⊆ ball x (R + δ / 2) := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 hz
    rw [mem_ball] at hzp ⊢
    have := hR p hp
    have := dist_triangle z p x
    linarith
  have hU := measure_biUnion_finset (μ := (volume : Measure ℝ²)) hdisj
    (fun p _ => measurableSet_ball)
  have hle := measure_mono (μ := (volume : Measure ℝ²)) hsub
  rw [hU] at hle
  have hfin : Module.finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
  simp only [Measure.addHaar_ball_of_pos _ _ hr, Measure.addHaar_ball_of_pos _ _
    (show 0 < R + δ / 2 by linarith), hfin, Finset.sum_const, nsmul_eq_mul] at hle
  set c := (volume : Measure ℝ²) (ball 0 1)
  have hc0 : c ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hct : c ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hle
  have hle' := (ENNReal.mul_le_mul_iff_left hc0 hct).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle'
  nlinarith

/-- The minimum distance of a finite set with at least two points is attained. -/
lemma exists_min_dist (A : Finset ℝ²) (hA : 2 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist x y ≤ dist p q := by
  classical
  have hne : A.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
    exact ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩⟩
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := A.offDiag.exists_min_image (fun pq => dist pq.1 pq.2) hne
  obtain ⟨hx, hy, hne'⟩ := Finset.mem_offDiag.1 hxy
  exact ⟨x, hx, y, hy, hne', fun p hp q hq hpq => hmin (p, q) (Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩)⟩

/-- The balancing step: `n ≤ 2 (D + 1)(2δ + 1)` and `n δ² ≤ (2D + δ)²` with `1 ≤ δ ≤ D` give
`n³ ≤ 1728 D⁴`. -/
lemma balance {n D δ : ℝ} (hn : 0 ≤ n) (hδ1 : 1 ≤ δ) (hδD : δ ≤ D)
    (h1 : n ≤ 2 * (D + 1) * (2 * δ + 1)) (h2 : n * δ ^ 2 ≤ (2 * D + δ) ^ 2) :
    n ^ 3 ≤ 1728 * D ^ 4 := by
  have hD1 : 1 ≤ D := le_trans hδ1 hδD
  have hD0 : 0 < D := by linarith
  have hδ0 : 0 < δ := by linarith
  rcases le_or_gt (δ ^ 3) D with hc | hc
  · -- `n ≤ 12 D δ`
    have hn12 : n ≤ 12 * D * δ := by nlinarith
    have : n ^ 3 ≤ (12 * D * δ) ^ 3 := pow_le_pow_left₀ hn hn12 3
    calc n ^ 3 ≤ (12 * D * δ) ^ 3 := this
      _ = 1728 * D ^ 3 * δ ^ 3 := by ring
      _ ≤ 1728 * D ^ 3 * D := by gcongr
      _ = 1728 * D ^ 4 := by ring
  · -- `n δ² ≤ 9 D²`
    have hn9 : n * δ ^ 2 ≤ 9 * D ^ 2 := by nlinarith
    have hcube : (n * δ ^ 2) ^ 3 ≤ (9 * D ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hn9 3
    -- `n³ δ⁶ ≤ 729 D⁶` and `δ⁶ > D²`
    have hδ6 : D ^ 2 ≤ δ ^ 6 := by
      have : D ^ 2 ≤ (δ ^ 3) ^ 2 := pow_le_pow_left₀ hD0.le hc.le 2
      simpa [← pow_mul] using this
    have hA : n ^ 3 * D ^ 2 ≤ n ^ 3 * δ ^ 6 := mul_le_mul_of_nonneg_left hδ6 (by positivity)
    have hB : n ^ 3 * δ ^ 6 ≤ 729 * D ^ 6 := by
      calc n ^ 3 * δ ^ 6 = (n * δ ^ 2) ^ 3 := by ring
        _ ≤ (9 * D ^ 2) ^ 3 := hcube
        _ = 729 * D ^ 6 := by ring
    have hD2 : 0 < D ^ 2 := by positivity
    have h6 : (0 : ℝ) ≤ D ^ 6 := by positivity
    have : n ^ 3 * D ^ 2 ≤ (1728 * D ^ 4) * D ^ 2 := by
      calc n ^ 3 * D ^ 2 ≤ 729 * D ^ 6 := hA.trans hB
        _ ≤ 1728 * D ^ 6 := by linarith
        _ = (1728 * D ^ 4) * D ^ 2 := by ring
    exact le_of_mul_le_mul_right this hD2

end KanoldUncond

open Kanold KanoldUncond in
/-- **Kanold's bound, polynomial form** (no hypotheses). A set of `n ≥ 2` points in the plane
whose distinct distances differ by at least `1` has `n³ ≤ 1728 (diam A)⁴`. -/
theorem card_cube_le_diam_pow_four {A : Finset ℝ²} (hA : 2 ≤ A.card)
    (hsep : DistancesSeparated A) :
    (A.card : ℝ) ^ 3 ≤ 1728 * diam (A : Set ℝ²) ^ 4 := by
  obtain ⟨x, hx, y, hy, hxy, hmin⟩ := exists_min_dist A hA
  set D := diam (A : Set ℝ²)
  set δ := dist x y
  have hk := card_distinctDistances_le_diam hsep
  have hxyD : δ ∈ distinctDistances A := mem_distinctDistances.2 ⟨x, hx, y, hy, hxy, rfl⟩
  have hδ1 : 1 ≤ δ := one_le_of_mem hsep hxyD
  have hδD : δ ≤ D := le_diam_of_mem hxyD
  have h1 : (A.card : ℝ) ≤ 2 * (D + 1) * (2 * δ + 1) := by
    have := card_le_two_circle hsep hx hy hxy
    have hδ0 : 0 ≤ 2 * δ + 1 := by positivity
    calc (A.card : ℝ) ≤ 2 * (((distinctDistances A).card : ℝ) + 1) * (2 * δ + 1) := this
      _ ≤ 2 * (D + 1) * (2 * δ + 1) := by gcongr
  have h2 : (A.card : ℝ) * δ ^ 2 ≤ (2 * D + δ) ^ 2 :=
    card_mul_sq_le_packing A (by linarith) hmin x (le_trans (by linarith) hδD)
      (fun p hp => dist_le_diam_of_mem A.finite_toSet.isBounded hp hx)
  exact balance (Nat.cast_nonneg _) hδ1 hδD h1 h2

open KanoldUncond in
/-- **Kanold's bound** (no hypotheses): `diam A ≥ n^{3/4} / 7` for every `n ≥ 2`. -/
theorem diam_ge_rpow_three_quarters {A : Finset ℝ²} (hA : 2 ≤ A.card)
    (hsep : DistancesSeparated A) :
    diam (A : Set ℝ²) ≥ (1 / 7 : ℝ) * (A.card : ℝ) ^ (3 / 4 : ℝ) := by
  have h := card_cube_le_diam_pow_four hA hsep
  set D := diam (A : Set ℝ²)
  set n : ℝ := (A.card : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hD : 0 ≤ D := diam_nonneg
  have hpow : ((1 / 7 : ℝ) * n ^ (3 / 4 : ℝ)) ^ 4 = n ^ 3 / 2401 := by
    rw [mul_pow, ← Real.rpow_natCast (n ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hn]
    norm_num
    ring
  have hlhs : 0 ≤ (1 / 7 : ℝ) * n ^ (3 / 4 : ℝ) := by positivity
  show (1 / 7 : ℝ) * n ^ (3 / 4 : ℝ) ≤ D
  refine (pow_le_pow_iff_left₀ hlhs hD (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  rw [hpow]
  have : (0 : ℝ) ≤ D ^ 4 := by positivity
  linarith

/-- **`erdos_100.variants.kanold` with its constant used** (no hypotheses). This is the upstream
statement with `diam A ≥ C * n^{3/4}` in place of `diam A ≥ n^{3/4}`; the upstream `C` is
otherwise unused. -/
theorem erdos_100.variants.kanold_const :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ A : Finset ℝ²,
      A.card = n →
      DistancesSeparated A →
      diam (A : Set ℝ²) ≥ C * (n : ℝ) ^ (3 / 4 : ℝ) := by
  refine ⟨1 / 7, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn A hAn hsep
  subst hAn
  exact diam_ge_rpow_three_quarters hn hsep

end Erdos100
