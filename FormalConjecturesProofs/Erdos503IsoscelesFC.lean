/-
Copyright 2025 The Formal Conjectures Authors.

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

/-!
# Erdős Problem 503: the Alweiss lower bound

Proof of `Erdos503.erdos_503.variants.lower_bound` from
`google-deepmind/formal-conjectures` @ `5df6107b116f0228108cccd7ef0a8158c8aa7234`
(`FormalConjectures/ErdosProblems/503.lean`).

For every `n` there is an isosceles set in `ℝ^n` with at least `(n + 1).choose 2` points.

Route (Alweiss, as in the upstream docstring). The indicator vectors `𝟙_s` of the 2-element
subsets `s` of `Fin (n + 1)` satisfy `‖𝟙_s - 𝟙_t‖² = |s| + |t| - 2|s ∩ t| ∈ {2, 4}` for `s ≠ t`, so
they form a two-distance set, and any three points of a two-distance set span an isosceles
triangle. All of them lie on the hyperplane `∑ xᵢ = 2`, so their differences are orthogonal to
the all-ones vector `𝟙`. The orthogonal projection onto `𝟙ᗮ` (which has dimension `n`) followed
by a linear isometry `𝟙ᗮ ≃ ℝ^n` therefore preserves all their mutual distances. For `n = 0` the
set `{0}` does it.

The definitions `Set.Triplewise`, `IsIsosceles` and `Set.IsIsosceles` are copied verbatim from
`FormalConjecturesForMathlib/Data/Set/Triplewise.lean` and
`FormalConjecturesForMathlib/Geometry/2d.lean` at the same upstream commit.
-/

@[expose] public section

/-! ### Upstream definitions (verbatim from FormalConjecturesForMathlib @ 5df6107b) -/

namespace Set

/--
The ternary relation `r` holds triplewise on the set `s`
if `r x y z` for all *distinct* `x y z ∈ s`.
-/
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

def IsIsosceles {α : Type*} [Dist α] (p q r : α) : Prop :=
  dist p q = dist q r ∨ dist q r = dist r p ∨ dist r p = dist p q

nonrec def Set.IsIsosceles {α : Type} [Dist α] (A : Set α) :=
  Nonempty A ∧ A.Triplewise (IsIsosceles · · ·)

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

namespace Erdos503Proof

open Finset

/-! ### Two-distance sets are isosceles -/

/-- If every pair of distinct points of `A` is at distance `a` or `b`, and `A` is nonempty, then
`A` is isosceles. -/
theorem isIsosceles_of_twoDistance {α : Type} [Dist α] (A : Set α) (hne : A.Nonempty) (a b : ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = a ∨ dist x y = b) : A.IsIsosceles := by
  refine ⟨hne.to_subtype, ?_⟩
  intro x hx y hy z hz hxy hyz hxz
  have h1 := h x hx y hy hxy
  have h2 := h y hy z hz hyz
  have h3 := h z hz x hx (Ne.symm hxz)
  unfold IsIsosceles
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3]

/-! ### Indicator vectors of 2-subsets -/

/-- The indicator vector of `s ⊆ Fin N` in Euclidean space. -/
noncomputable def ind {N : ℕ} (s : Finset (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => if i ∈ s then (1 : ℝ) else 0)

theorem ind_apply {N : ℕ} (s : Finset (Fin N)) (i : Fin N) :
    ind s i = if i ∈ s then (1 : ℝ) else 0 := rfl

theorem sq_dist_ind {N : ℕ} (s t : Finset (Fin N)) :
    dist (ind s) (ind t) ^ 2 = (s.card : ℝ) + t.card - 2 * (s ∩ t).card := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs, ind_apply]
  have key : ∀ i : Fin N,
      ((if i ∈ s then (1 : ℝ) else 0) - if i ∈ t then 1 else 0) ^ 2
        = (if i ∈ s then (1 : ℝ) else 0) + (if i ∈ t then 1 else 0)
          - 2 * (if i ∈ s ∩ t then 1 else 0) := by
    intro i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> norm_num [hs, ht]
  simp_rw [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Two distinct 2-subsets give indicator vectors at distance `√2` or `2`. -/
theorem dist_ind_cases {N : ℕ} {s t : Finset (Fin N)} (hs : s.card = 2) (ht : t.card = 2)
    (hst : s ≠ t) : dist (ind s) (ind t) = √2 ∨ dist (ind s) (ind t) = 2 := by
  have h := sq_dist_ind s t
  have hle : (s ∩ t).card ≤ 1 := by
    by_contra h'
    rw [not_le] at h'
    have hs' : (s ∩ t).card ≤ s.card := card_le_card inter_subset_left
    have ht' : (s ∩ t).card ≤ t.card := card_le_card inter_subset_right
    have e1 : s ∩ t = s := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : s ∩ t = t := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hst (e1.symm.trans e2)
  have hd : 0 ≤ dist (ind s) (ind t) := dist_nonneg
  rw [hs, ht] at h
  interval_cases hc : (s ∩ t).card
  · right
    have h4 : dist (ind s) (ind t) ^ 2 = 2 ^ 2 := by rw [h]; norm_num
    exact (pow_left_inj₀ hd (by norm_num) two_ne_zero).1 h4
  · left
    have h2 : dist (ind s) (ind t) ^ 2 = √2 ^ 2 := by
      rw [h, Real.sq_sqrt (by norm_num)]; norm_num
    exact (pow_left_inj₀ hd (Real.sqrt_nonneg _) two_ne_zero).1 h2

theorem sum_ind {N : ℕ} (s : Finset (Fin N)) : ∑ i, ind s i = s.card := by
  simp [ind_apply]

/-! ### Moving the hyperplane `∑ xᵢ = 2` into `ℝ^n` -/

/-- The all-ones vector. -/
noncomputable def ones (N : ℕ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ => 1)

theorem ones_ne_zero (n : ℕ) : ones (n + 1) ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h
  simp [ones] at this

theorem inner_ones {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (ones N) v = ∑ i, v i := by
  simp [ones, PiLp.inner_apply]

/-- The hyperplane through the origin orthogonal to `𝟙`. -/
noncomputable abbrev hyp (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (ℝ ∙ ones (n + 1))ᗮ

theorem finrank_hyp (n : ℕ) : Module.finrank ℝ (hyp n) = n := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton (ones_ne_zero n)

/-- A linear isometry from the hyperplane `𝟙ᗮ ⊆ ℝ^(n+1)` onto `ℝ^n`. -/
noncomputable def hypIso (n : ℕ) : hyp n ≃ₗᵢ[ℝ] ℝ^n :=
  ((stdOrthonormalBasis ℝ (hyp n)).reindex (finCongr (finrank_hyp n))).repr

/-- Project onto `𝟙ᗮ`, then identify it with `ℝ^n`. -/
noncomputable def toRn (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ^n :=
  hypIso n ((hyp n).orthogonalProjectionOnto x)

theorem dist_toRn {n : ℕ} {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hxy : ∑ i, x i = ∑ i, y i) : dist (toRn n x) (toRn n y) = dist x y := by
  have hmem : x - y ∈ hyp n := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_ones]
    simp [Finset.sum_sub_distrib, hxy]
  unfold toRn
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, ← map_sub,
    show x - y = ((⟨x - y, hmem⟩ : hyp n) : EuclideanSpace ℝ (Fin (n + 1))) from rfl,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, dist_eq_norm]
  rfl

/-! ### The construction -/

/-- The Alweiss set: images in `ℝ^n` of the indicator vectors of 2-subsets of `Fin (n + 1)`. -/
noncomputable def alweissSet (n : ℕ) : Set (ℝ^n) :=
  (fun s => toRn n (ind s)) '' ((Finset.univ : Finset (Fin (n + 1))).powersetCard 2 : Set _)

theorem dist_alweiss {n : ℕ} {s t : Finset (Fin (n + 1))} (hs : s.card = 2) (ht : t.card = 2) :
    dist (toRn n (ind s)) (toRn n (ind t)) = dist (ind s) (ind t) :=
  dist_toRn (by rw [sum_ind, sum_ind, hs, ht])

theorem alweissSet_ncard (n : ℕ) : (alweissSet n).ncard = (n + 1).choose 2 := by
  unfold alweissSet
  rw [Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  intro s hs t ht hst
  simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs ht
  simp only at hst
  by_contra hne
  have h0 : dist (toRn n (ind s)) (toRn n (ind t)) = 0 := by rw [hst, dist_self]
  rw [dist_alweiss hs.2 ht.2] at h0
  rcases dist_ind_cases hs.2 ht.2 hne with h | h <;> rw [h] at h0 <;> norm_num at h0

theorem alweissSet_isIsosceles (n : ℕ) (hn : 1 ≤ n) : (alweissSet n).IsIsosceles := by
  refine isIsosceles_of_twoDistance _ ?_ (√2) 2 ?_
  · refine ⟨toRn n (ind {0, 1}), {0, 1}, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_pair]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs ht
    have hst : s ≠ t := by rintro rfl; exact hne rfl
    rw [dist_alweiss hs.2 ht.2]
    exact dist_ind_cases hs.2 ht.2 hst

end Erdos503Proof

/-! ### The upstream statement -/

namespace Erdos503

open scoped EuclideanGeometry

set_option linter.unusedVariables false in
/--
Alweiss has observed a lower bound of $\binom{n + 1}{2}$ follows from considering the subset of
$\mathbb{R}^{n + 1}$ formed of all vectors $e_i + e_j$ where $e_i$, $e_j$ are distinct coordinate
vectors. This set can be viewed as a subset of some $\mathbb{R}^n$, and is easily checked to have
the required property.

The bound is stated as the existence of such a set and not as a bound on the `sSup` of the sizes:
in `ℕ` the `sSup` of an unbounded set is `0`, so the latter would also assert that the sizes are
bounded, which is the content of `erdos_503.variants.upper_bound`.
-/
theorem erdos_503.variants.lower_bound (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨({0} : Set (ℝ^0)).ncard, ⟨{0}, ⟨⟨⟨0, rfl⟩⟩, ?_⟩, rfl⟩, by simp⟩
    intro x hx y hy z hz hxy
    simp only [Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · exact ⟨_, ⟨Erdos503Proof.alweissSet n, Erdos503Proof.alweissSet_isIsosceles n hn, rfl⟩,
      (Erdos503Proof.alweissSet_ncard n).ge⟩

end Erdos503
