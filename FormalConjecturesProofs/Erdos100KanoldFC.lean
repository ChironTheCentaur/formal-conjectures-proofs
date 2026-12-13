module

public import Mathlib
public import FormalConjecturesProofs.Geometry2dDefs

/-!
# Erdős Problem 100: Kanold's diameter bound (PARTIAL)

*Reference:* [erdosproblems.com/100](https://www.erdosproblems.com/100).

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/100.lean`, theorem `erdos_100.variants.kanold`. The definition
`DistancesSeparated` and the statement are copied verbatim (the `@[category]`/`@[AMS]` attributes
are omitted).

## What is proved here

* `card_distinctDistances_le_diam` (unconditional): if all distances of `A` are separated, then
  `diam A` is at least the number of distinct nonzero distances of `A`. The nonzero distances
  are at least `1` (they are separated from the distance `0 = dist p p`) and pairwise at least `1`
  apart, so the largest of `k` of them is at least `k`.
* `card_le_two_mul_sq` / `diam_lower_unconditional` (unconditional): `n ≤ 2 (diam A + 1)²`, i.e.
  `diam A ≥ √(n/2) - 1`. Fix two points `x ≠ y` of `A`; every point `z` of `A` is determined, up
  to two choices, by the pair `(|zx|, |zy|)`, and each coordinate is `0` or a distinct distance.
* `erdos_100.variants.kanold_of_szekely`: the upstream statement, from one named hypothesis,
  `SzekelyDistinctDistances` (Székely 1997: `n ≥ 2` points in the plane determine at least
  `c n^{4/5}` distinct distances). Since `c n^{4/5} ≥ n^{3/4}` for large `n`, the bridge above
  finishes.

## What is not proved

`SzekelyDistinctDistances` itself. Székely's proof uses the crossing lemma, which needs Euler's
formula for plane graphs; Mathlib has neither. Kanold's original elementary argument was not
available to us.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric Filter Real
open scoped EuclideanGeometry

namespace Erdos100

/-- If two distances in A differ, they differ by at least 1. -/
def DistancesSeparated (A : Finset ℝ²) : Prop :=
  ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
    dist p₁ q₁ ≠ dist p₂ q₂ →
    |dist p₁ q₁ - dist p₂ q₂| ≥ 1

/-- The distinct nonzero distances determined by `A`: distances between two distinct points. -/
noncomputable def distinctDistances (A : Finset ℝ²) : Finset ℝ :=
  A.offDiag.image fun pq => dist pq.1 pq.2

/-- **Named hypothesis** (Székely 1997, *Crossing numbers and hard Erdős problems in discrete
geometry*, Combin. Probab. Comput. 6, 353–358): some `c > 0` such that every set of `n ≥ 2` points
in the plane determines at least `c n^{4/5}` distinct distances. Not in Mathlib. -/
def SzekelyDistinctDistances : Prop :=
  ∃ c > (0 : ℝ), ∀ A : Finset ℝ², 2 ≤ A.card →
    c * (A.card : ℝ) ^ (4 / 5 : ℝ) ≤ ((distinctDistances A).card : ℝ)

namespace Kanold

/-- A finite set of reals that are all `≥ 1` and pairwise at least `1` apart has at most `m`
elements, for any upper bound `m ≥ 0` of the set. -/
lemma card_le_of_separated (T : Finset ℝ) (h1 : ∀ a ∈ T, 1 ≤ a)
    (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 1 ≤ |a - b|) :
    ∀ m : ℝ, 0 ≤ m → (∀ a ∈ T, a ≤ m) → (T.card : ℝ) ≤ m := by
  induction T using Finset.induction_on_max with
  | empty => intro m hm _; simpa using hm
  | insert a s hlt ih =>
    intro m _ hm
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ha1 : 1 ≤ a := h1 a (Finset.mem_insert_self a s)
    have ham : a ≤ m := hm a (Finset.mem_insert_self a s)
    have hs : ((s.card : ℕ) : ℝ) ≤ a - 1 := by
      refine ih (fun b hb => h1 b (Finset.mem_insert_of_mem hb))
        (fun b hb c hc hbc => hsep b (Finset.mem_insert_of_mem hb) c
          (Finset.mem_insert_of_mem hc) hbc) (a - 1) (by linarith) ?_
      intro b hb
      have hba : b < a := hlt b hb
      have := hsep a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (ne_of_gt hba)
      rw [abs_of_pos (by linarith)] at this
      linarith
    rw [Finset.card_insert_of_notMem has]
    push_cast
    linarith

lemma mem_distinctDistances {A : Finset ℝ²} {d : ℝ} :
    d ∈ distinctDistances A ↔ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q = d := by
  unfold distinctDistances
  simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨hp, hq, hpq⟩, rfl⟩; exact ⟨p, hp, q, hq, hpq, rfl⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩; exact ⟨p, q, ⟨hp, hq, hpq⟩, rfl⟩

/-- Under separation, every nonzero distance is at least `1`. -/
lemma one_le_of_mem {A : Finset ℝ²} (hA : DistancesSeparated A) {d : ℝ}
    (hd : d ∈ distinctDistances A) : 1 ≤ d := by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_distinctDistances.1 hd
  have hpos : 0 < dist p q := dist_pos.2 hpq
  have := hA p q p p hp hq hp hp (by rw [dist_self]; exact hpos.ne')
  rw [dist_self, sub_zero, abs_of_pos hpos] at this
  exact this

lemma le_diam_of_mem {A : Finset ℝ²} {d : ℝ} (hd : d ∈ distinctDistances A) :
    d ≤ diam (A : Set ℝ²) := by
  obtain ⟨p, hp, q, hq, -, rfl⟩ := mem_distinctDistances.1 hd
  exact dist_le_diam_of_mem A.finite_toSet.isBounded hp hq

end Kanold

open Kanold in
/-- **Bridge** (unconditional). For a set with separated distances, the diameter is at least the
number of distinct nonzero distances. -/
theorem card_distinctDistances_le_diam {A : Finset ℝ²} (hA : DistancesSeparated A) :
    ((distinctDistances A).card : ℝ) ≤ diam (A : Set ℝ²) := by
  refine card_le_of_separated _ (fun a ha => one_le_of_mem hA ha) ?_ _ diam_nonneg
    (fun a ha => le_diam_of_mem ha)
  intro a ha b hb hab
  obtain ⟨p₁, hp₁, q₁, hq₁, -, rfl⟩ := mem_distinctDistances.1 ha
  obtain ⟨p₂, hp₂, q₂, hq₂, -, rfl⟩ := mem_distinctDistances.1 hb
  exact hA p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hab

namespace Kanold

/-- Points of the plane are determined, up to two choices, by their distances to two distinct
points: a finite set all of whose points have the same distances to `x ≠ y` has at most two
elements. -/
lemma card_le_two_of_dist_eq {x y : ℝ²} (hxy : x ≠ y) (s : Finset ℝ²) (r₁ r₂ : ℝ)
    (h₁ : ∀ z ∈ s, dist z x = r₁) (h₂ : ∀ z ∈ s, dist z y = r₂) : s.card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
  have hsub : s ⊆ {p₁, p₂} := by
    intro p hp
    have := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hxy hne (h₁ p₁ hp₁) (h₁ p₂ hp₂) (h₁ p hp)
      (h₂ p₁ hp₁) (h₂ p₂ hp₂) (h₂ p hp)
    rcases this with rfl | rfl <;> simp
  have := Finset.card_le_card hsub
  have h2 : ({p₁, p₂} : Finset ℝ²).card ≤ 2 := Finset.card_le_two
  omega

end Kanold

open Kanold in
/-- **Unconditional bound.** A set of `n ≥ 2` points has `n ≤ 2 (k + 1)²`, where `k` is the
number of its distinct nonzero distances. -/
theorem card_le_two_mul_sq (A : Finset ℝ²) (hA : 2 ≤ A.card) :
    A.card ≤ 2 * ((distinctDistances A).card + 1) ^ 2 := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
  set D0 : Finset ℝ := insert 0 (distinctDistances A) with hD0
  have hD0card : D0.card ≤ (distinctDistances A).card + 1 := Finset.card_insert_le _ _
  have hmem : ∀ z ∈ A, ∀ w ∈ A, dist z w ∈ D0 := by
    intro z hz w hw
    by_cases hzw : z = w
    · subst hzw; simp [hD0]
    · exact Finset.mem_insert_of_mem (mem_distinctDistances.2 ⟨z, hz, w, hw, hzw, rfl⟩)
  let f : ℝ² → ℝ × ℝ := fun z => (dist z x, dist z y)
  have himg : A.image f ⊆ D0 ×ˢ D0 := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_product.2 ⟨hmem z hz x hx, hmem z hz y hy⟩
  have hfib : ∀ v ∈ A.image f, (A.filter fun z => f z = v).card ≤ 2 := by
    intro v _
    refine card_le_two_of_dist_eq hxy _ v.1 v.2 ?_ ?_
    · intro z hz; exact congrArg Prod.fst (Finset.mem_filter.1 hz).2
    · intro z hz; exact congrArg Prod.snd (Finset.mem_filter.1 hz).2
  have h1 := Finset.card_le_mul_card_image A 2 hfib
  have h2 : (A.image f).card ≤ D0.card * D0.card := by
    simpa [Finset.card_product] using Finset.card_le_card himg
  have h3 : D0.card * D0.card ≤ ((distinctDistances A).card + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hD0card hD0card
  calc A.card ≤ 2 * (A.image f).card := h1
    _ ≤ 2 * ((distinctDistances A).card + 1) ^ 2 := by omega

/-- **Unconditional diameter bound.** A set of `n ≥ 2` points with separated distances has
`n ≤ 2 (diam A + 1)²`, i.e. `diam A ≥ √(n / 2) - 1`. -/
theorem diam_lower_unconditional (A : Finset ℝ²) (hA : 2 ≤ A.card) (hsep : DistancesSeparated A) :
    (A.card : ℝ) ≤ 2 * (diam (A : Set ℝ²) + 1) ^ 2 := by
  have h1 : (A.card : ℝ) ≤ 2 * (((distinctDistances A).card : ℝ) + 1) ^ 2 := by
    exact_mod_cast card_le_two_mul_sq A hA
  have h2 := card_distinctDistances_le_diam hsep
  have h0 : (0 : ℝ) ≤ ((distinctDistances A).card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- From [Kanold]: diameter $\geq n^{3/4}$.
TODO: find reference -/
theorem erdos_100.variants.kanold_of_szekely (H : SzekelyDistinctDistances) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ A : Finset ℝ²,
      A.card = n →
      DistancesSeparated A →
      diam (A : Set ℝ²) ≥ (n : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨c, hc, hH⟩ := H
  refine ⟨1, one_pos, ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, 1 / c ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / c)
  filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2 A hAn hsep
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsplit : (n : ℝ) ^ (4 / 5 : ℝ) = (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hnpos]; norm_num
  have h34 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hnpos.le _
  have hc1 : 1 ≤ c * (n : ℝ) ^ (1 / 20 : ℝ) := by
    rw [div_le_iff₀ hc] at hn; linarith
  have hS := hH A (hAn ▸ hn2)
  rw [hAn, hsplit] at hS
  have hB := card_distinctDistances_le_diam hsep
  show (n : ℝ) ^ (3 / 4 : ℝ) ≤ diam (A : Set ℝ²)
  nlinarith

end Erdos100
