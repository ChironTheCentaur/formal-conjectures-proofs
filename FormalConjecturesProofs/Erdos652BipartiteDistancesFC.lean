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
public import FormalConjecturesProofs.Geometry2dDefs
public import FormalConjecturesProofs.Erdos652CrossingLemma

/-!
# Erdős Problem 652: Points with Few Distinct Distances

Proofs of all seven solved theorems from Erdős Problem 652:
- `Erdos652.erdos_652.variants.first`
- `Erdos652.erdos_652.variants.product`
- `Erdos652.erdos_652.variants.elekes`
- `Erdos652.erdos_652.variants.mathialagan`
- `Erdos652.erdos_652.variants.kth_lower_bound`
- `Erdos652.erdos_652.variants.order_sqrt`
- `Erdos652.erdos_652`
-/

@[expose] public section

set_option autoImplicit false

open scoped Finset

section MetricDefs

variable {X : Type*} [MetricSpace X]

open Classical in
noncomputable def distinctDistancesFrom (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)

end MetricDefs

open Filter
open scoped EuclideanGeometry

namespace Erdos652

open scoped Classical in
def AdmissibleConstant (k : ℕ) (a : ℝ) : Prop :=
  0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ points : Finset ℝ²,
    points.card = n ∧
      k ≤ (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
        a * Real.sqrt n).card

noncomputable def alpha (k : ℕ) : ℝ :=
  sInf {a | AdmissibleConstant k a}

/-! ### Basic Euclidean Plane Helpers -/

private noncomputable def pt (x y : ℝ) : ℝ² := !₂[x, y]

@[simp] private lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] private lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma dist_sq_eq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma pt_inj {x₁ y₁ x₂ y₂ : ℝ} (h : pt x₁ y₁ = pt x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · simpa using congr_arg (fun v : ℝ² => v 0) h
  · simpa using congr_arg (fun v : ℝ² => v 1) h

private lemma distinctDistancesFrom_eq (points : Finset ℝ²) (p : ℝ²) [DecidableEq ℝ²] :
    distinctDistancesFrom points p = ((points.erase p).image fun x => dist x p).card := by
  unfold distinctDistancesFrom
  congr 1
  ext r
  simp

/-- Two circles in `ℝ²` with distinct centers intersect in at most two points. -/
private lemma card_inter_two_circles (S : Finset ℝ²) {p q : ℝ²} (hpq : p ≠ q) (r₁ r₂ : ℝ) :
    (S.filter fun x => dist x p = r₁ ∧ dist x q = r₂).card ≤ 2 := by
  classical
  set T := S.filter fun x => dist x p = r₁ ∧ dist x q = r₂
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  simp only [T, Finset.mem_filter] at ha hb hc
  have hfin : Module.finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
  have hcb := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hfin hpq hab
    ha.2.1 hb.2.1 hc.2.1 ha.2.2 hb.2.2 hc.2.2
  rcases hcb with rfl | rfl
  · exact hac rfl
  · exact hbc rfl

/-! ### Theorem 1: `erdos_652.variants.first` -/

theorem erdos_652.variants.first (n : ℕ) (hn : 2 ≤ n) :
    ∃ points : Finset ℝ², points.card = n ∧
      ∃ point ∈ points, distinctDistancesFrom points point = 1 := by
  classical
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let m := n - 1
  have hm : 1 ≤ m := by omega
  let f : Fin m → ℝ² := fun j =>
    pt (Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ)))
       (Real.sin (2 * Real.pi * (j : ℝ) / (m : ℝ)))
  have hf_dist : ∀ j : Fin m, dist (f j) (pt 0 0) = 1 := by
    intro j
    have hsq : dist (f j) (pt 0 0) ^ 2 = 1 := by
      rw [dist_sq_eq]
      simp only [f, pt_zero, pt_one, sub_zero]
      exact Real.cos_sq_add_sin_sq _
    nlinarith [dist_nonneg (x := f j) (y := pt 0 0)]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have ⟨hc, hs⟩ := pt_inj hij
    have hθi : 2 * Real.pi * (i : ℝ) / (m : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi) := by
      have hmpos : (0 : ℝ) < m := by positivity
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_iff₀ hmpos]
      have hi : (i : ℝ) < m := Nat.cast_lt.mpr i.2
      nlinarith [Real.pi_pos]
    have hθj : 2 * Real.pi * (j : ℝ) / (m : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi) := by
      have hmpos : (0 : ℝ) < m := by positivity
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_iff₀ hmpos]
      have hj : (j : ℝ) < m := Nat.cast_lt.mpr j.2
      nlinarith [Real.pi_pos]
    have hangle : ((2 * Real.pi * (i : ℝ) / (m : ℝ) : ℝ) : Real.Angle) =
        ((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj hc hs
    have heq_real : 2 * Real.pi * (i : ℝ) / (m : ℝ) = 2 * Real.pi * (j : ℝ) / (m : ℝ) :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico hθi hθj).mp hangle
    have hmpos : (m : ℝ) ≠ 0 := by positivity
    have hij' : (i : ℝ) = (j : ℝ) := by
      field_simp at heq_real
      nlinarith [Real.pi_pos]
    exact Fin.ext (Nat.cast_injective hij')
  let ring : Finset ℝ² := Finset.univ.image f
  have h0_not_mem : pt 0 0 ∉ ring := by
    simp only [ring, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    have hd := hf_dist j
    rw [hj, dist_self] at hd
    norm_num at hd
  refine ⟨insert (pt 0 0) ring, ?_, pt 0 0, Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  · rw [distinctDistancesFrom_eq, Finset.erase_insert h0_not_mem]
    have himg : (ring.image fun x => dist x (pt 0 0)) = {1} := by
      ext r
      simp only [ring, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact hf_dist j
      · rintro rfl
        exact ⟨f ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, hf_dist _⟩
    rw [himg, Finset.card_singleton]

/-! ### Theorem 2: `erdos_652.variants.product` -/

/-- For any two distinct points `p ≠ q` in `ℝ²` and any finite set `Q`,
`Q.card ≤ 2 * |(Q.image (dist · p))| * |(Q.image (dist · q))|`. -/
private lemma card_le_two_mul_image_dist_mul (Q : Finset ℝ²) {p q : ℝ²} (hpq : p ≠ q) :
    Q.card ≤ 2 * (Q.image fun x => dist x p).card * (Q.image fun x => dist x q).card := by
  classical
  let Dp := Q.image fun x => dist x p
  let Dq := Q.image fun x => dist x q
  have hpart : Q.card = ∑ r ∈ Dp ×ˢ Dq,
      (Q.filter fun x => dist x p = r.1 ∧ dist x q = r.2).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Dp, Dq,
        Finset.mem_image]
      constructor
      · intro hx
        exact ⟨(dist x p, dist x q), ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, hx, rfl, rfl⟩
      · rintro ⟨_, _, hx, _, _⟩
        exact hx
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      apply hne
      exact Prod.ext (hx₁.2.1.symm.trans hx₂.2.1) (hx₁.2.2.symm.trans hx₂.2.2)
  rw [hpart]
  calc
    ∑ r ∈ Dp ×ˢ Dq, (Q.filter fun x => dist x p = r.1 ∧ dist x q = r.2).card
        ≤ ∑ _r ∈ Dp ×ˢ Dq, 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact card_inter_two_circles Q hpq r.1 r.2
    _ = 2 * Dp.card * Dq.card := by
          rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
          ring

theorem erdos_652.variants.product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ²,
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  classical
  refine ⟨1 / 4, by norm_num, fun points p hp q hq hpq => ?_⟩
  let S := (points.erase p).erase q
  have hS_card : points.card ≤ S.card + 2 := by
    have h1 : (points.erase p).card + 1 = points.card := Finset.card_erase_add_one hp
    have hq' : q ∈ points.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have h2 : S.card + 1 = (points.erase p).card := Finset.card_erase_add_one hq'
    omega
  have hSp : (S.image fun x => dist x p).card ≤ distinctDistancesFrom points p := by
    rw [distinctDistancesFrom_eq]
    refine Finset.card_le_card (Finset.image_subset_image ?_)
    intro x hx
    simp only [S, Finset.mem_erase] at hx ⊢
    exact hx.2
  have hSq : (S.image fun x => dist x q).card ≤ distinctDistancesFrom points q := by
    rw [distinctDistancesFrom_eq]
    refine Finset.card_le_card (Finset.image_subset_image ?_)
    intro x hx
    simp only [S, Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  have hRp_pos : 1 ≤ distinctDistancesFrom points p := by
    rw [distinctDistancesFrom_eq]
    refine Finset.card_pos.mpr ⟨dist q p, Finset.mem_image.mpr ⟨q, ?_, rfl⟩⟩
    exact Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hRq_pos : 1 ≤ distinctDistancesFrom points q := by
    rw [distinctDistancesFrom_eq]
    refine Finset.card_pos.mpr ⟨dist p q, Finset.mem_image.mpr ⟨p, ?_, rfl⟩⟩
    exact Finset.mem_erase.mpr ⟨hpq, hp⟩
  have hS_le : S.card ≤ 2 * (distinctDistancesFrom points p * distinctDistancesFrom points q) := by
    calc S.card ≤ 2 * (S.image fun x => dist x p).card * (S.image fun x => dist x q).card :=
            card_le_two_mul_image_dist_mul S hpq
      _ ≤ 2 * distinctDistancesFrom points p * distinctDistancesFrom points q := by
            gcongr
      _ = 2 * (distinctDistancesFrom points p * distinctDistancesFrom points q) := by ring
  have hprod_ge : 1 ≤ distinctDistancesFrom points p * distinctDistancesFrom points q := by
    nlinarith
  have hnat : points.card ≤ 4 * (distinctDistancesFrom points p * distinctDistancesFrom points q) := by
    omega
  have hreal : (points.card : ℝ) ≤
      4 * ((distinctDistancesFrom points p : ℝ) * (distinctDistancesFrom points q : ℝ)) := by
    exact_mod_cast hnat
  linarith

/-! ### Theorem 3: Elekes Upper Bound (`erdos_652.variants.elekes` and `O(√k)`) -/

private lemma admissible_zero : AdmissibleConstant 0 1 := by
  refine ⟨by norm_num, Filter.Eventually.of_forall fun n => ?_⟩
  refine ⟨(Finset.range n).image (fun (i : ℕ) => pt (i : ℝ) 0), ?_, Nat.zero_le _⟩
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro a b hab
    exact Nat.cast_injective (pt_inj hab).1

/-- Sharp Elekes construction: for every `k ≥ 1`, `4 * √k` is an admissible constant. -/
private lemma admissible_four_sqrt {k : ℕ} (hk : 1 ≤ k) :
    AdmissibleConstant k (4 * Real.sqrt k) := by
  classical
  have hkpos : (0 : ℝ) < k := by positivity
  refine ⟨by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(5 * k + k ^ 2 + 2) ^ 2 + k, fun n hn => ?_⟩
  let m := Nat.sqrt (n / k) + 1
  let L := k * m
  have hm_sq : n / k < m ^ 2 := by
    dsimp only [m]
    simpa [pow_two] using Nat.lt_succ_sqrt (n / k)
  have hmL_ge : n ≤ m * L := by
    have h1 : n < k * m ^ 2 := by
      have hdiv := Nat.div_add_mod n k
      have hmod : n % k < k := Nat.mod_lt n (by omega)
      have h2 : n / k + 1 ≤ m ^ 2 := hm_sq
      nlinarith
    have h3 : m * L = k * m ^ 2 := by dsimp only [L]; ring
    omega
  let pMap : ℕ → ℝ² := fun i => pt (i : ℝ) 0
  let P : Finset ℝ² := (Finset.range k).image pMap
  have hP_inj : Function.Injective pMap := fun a b h =>
    Nat.cast_injective (pt_inj h).1
  have hP_card : P.card = k := by
    rw [Finset.card_image_of_injective _ hP_inj, Finset.card_range]
  let idxQ : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.Ico (m ^ 2) (m ^ 2 + L)
  let qMap : ℕ × ℕ → ℝ² := fun ab =>
    pt (ab.1 : ℝ) (Real.sqrt ((ab.2 : ℝ) - (ab.1 : ℝ) ^ 2))
  have hqMap_pos : ∀ ab ∈ idxQ, 0 < (ab.2 : ℝ) - (ab.1 : ℝ) ^ 2 := by
    intro ⟨a, b⟩ hab
    simp only [idxQ, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hab
    have ha : a ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hab.1 (by norm_num)
    have hba : a ^ 2 < b := lt_of_lt_of_le ha hab.2.1
    have hba' : ((a ^ 2 : ℕ) : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hba
    push_cast at hba'
    linarith
  have hqMap_inj : Set.InjOn qMap (idxQ : Set (ℕ × ℕ)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    have ⟨hx, hy⟩ := pt_inj heq
    have ha : a₁ = a₂ := Nat.cast_injective hx
    subst ha
    have hp₁ := (hqMap_pos _ h₁).le
    have hp₂ := (hqMap_pos _ h₂).le
    have hsq := congr_arg (fun t : ℝ => t ^ 2) hy
    dsimp only at hsq hp₁ hp₂
    rw [Real.sq_sqrt hp₁, Real.sq_sqrt hp₂] at hsq
    have hb_real : (b₁ : ℝ) = (b₂ : ℝ) := by linarith
    exact Prod.ext rfl (Nat.cast_injective hb_real)
  let Qfull : Finset ℝ² := idxQ.image qMap
  have hQfull_card : Qfull.card = m * L := by
    rw [Finset.card_image_of_injOn hqMap_inj, Finset.card_product, Finset.card_range,
      Nat.card_Ico, Nat.add_sub_cancel_left]
  have hPQ_disj : Disjoint P Qfull := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    simp only [P, Finset.mem_image] at hxP
    simp only [Qfull, Finset.mem_image] at hxQ
    rcases hxP with ⟨i, _, rfl⟩
    rcases hxQ with ⟨ab, hab, hEq⟩
    have hy := (pt_inj hEq).2
    have hpos : 0 < Real.sqrt ((ab.2 : ℝ) - (ab.1 : ℝ) ^ 2) :=
      Real.sqrt_pos.mpr (hqMap_pos ab hab)
    linarith
  obtain ⟨Q, hQ_sub, hQ_card⟩ : ∃ Q ⊆ Qfull, Q.card = n - k :=
    Finset.exists_subset_card_eq (by omega)
  have hPQ'_disj : Disjoint P Q := Disjoint.mono_right hQ_sub hPQ_disj
  let points : Finset ℝ² := P ∪ Q
  have hpts_card : points.card = n := by
    rw [Finset.card_union_of_disjoint hPQ'_disj, hP_card, hQ_card]
    omega
  refine ⟨points, hpts_card, ?_⟩
  have hP_sub_filter : P ⊆ points.filter fun point =>
      (distinctDistancesFrom points point : ℝ) < 4 * Real.sqrt k * Real.sqrt n := by
    intro p hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_union_left Q hp, ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_range] at hi
    have herase_sub : points.erase (pMap i) ⊆ P.erase (pMap i) ∪ Q := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_union] at hx
      rcases hx.2 with hxP | hxQ
      · exact Finset.mem_union_left Q (Finset.mem_erase.mpr ⟨hx.1, hxP⟩)
      · exact Finset.mem_union_right _ hxQ
    have hdist_le : distinctDistancesFrom points (pMap i) ≤
        (P.erase (pMap i)).card + (Q.image fun q => dist q (pMap i)).card := by
      rw [distinctDistancesFrom_eq]
      calc ((points.erase (pMap i)).image fun x => dist x (pMap i)).card
          ≤ ((P.erase (pMap i) ∪ Q).image fun x => dist x (pMap i)).card :=
            Finset.card_le_card (Finset.image_subset_image herase_sub)
        _ = ((P.erase (pMap i)).image (fun x => dist x (pMap i)) ∪
              Q.image (fun x => dist x (pMap i))).card := by
            rw [Finset.image_union]
        _ ≤ ((P.erase (pMap i)).image fun x => dist x (pMap i)).card +
              (Q.image fun x => dist x (pMap i)).card := Finset.card_union_le _ _
        _ ≤ (P.erase (pMap i)).card + (Q.image fun x => dist x (pMap i)).card := by
            gcongr
            exact Finset.card_image_le
    have hQimg_le : (Q.image fun q => dist q (pMap i)).card ≤
        3 * k * m + k ^ 2 := by
      let intRange : Finset ℕ := Finset.range (3 * k * m + k ^ 2)
      have hsub : (Q.image fun q => dist q (pMap i)) ⊆
          intRange.image fun t : ℕ => Real.sqrt ((t : ℝ) + (m ^ 2 : ℝ) - 2 * (k : ℝ) * (m : ℝ)) := by
        intro r hr
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (hQ_sub hq)
        have hpos := (hqMap_pos (a, b) hab).le
        simp only [idxQ, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hab
        have hdsq : dist (qMap (a, b)) (pMap i) ^ 2 =
            (b : ℝ) - 2 * (i : ℝ) * (a : ℝ) + (i : ℝ) ^ 2 := by
          rw [dist_sq_eq]
          simp only [qMap, pMap, pt_zero, pt_one, sub_zero, Real.sq_sqrt hpos]
          ring
        have ht_ge : 2 * i * a ≤ 2 * k * m := by
          have : i * a ≤ k * m := Nat.mul_le_mul hi.le hab.1.le
          nlinarith
        let t : ℕ := (b - m ^ 2) + (2 * k * m - 2 * i * a) + i ^ 2
        have ht_mem : t ∈ intRange := by
          simp only [intRange, Finset.mem_range, t]
          have h1 : b - m ^ 2 < L := by omega
          have h2 : i ^ 2 < k ^ 2 := Nat.pow_lt_pow_left hi (by norm_num)
          have h3 : 2 * k * m - 2 * i * a ≤ 2 * k * m := Nat.sub_le _ _
          dsimp only [L] at h1
          nlinarith
        refine Finset.mem_image.mpr ⟨t, ht_mem, ?_⟩
        have hcast : (t : ℝ) + (m ^ 2 : ℝ) - 2 * (k : ℝ) * (m : ℝ) =
            (b : ℝ) - 2 * (i : ℝ) * (a : ℝ) + (i : ℝ) ^ 2 := by
          have hb_ge : m ^ 2 ≤ b := hab.2.1
          dsimp only [t]
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hb_ge, Nat.cast_sub ht_ge]
          push_cast
          ring
        rw [hcast, ← hdsq, Real.sqrt_sq dist_nonneg]
      calc (Q.image fun q => dist q (pMap i)).card
          ≤ (intRange.image fun t : ℕ =>
              Real.sqrt ((t : ℝ) + (m ^ 2 : ℝ) - 2 * (k : ℝ) * (m : ℝ))).card :=
            Finset.card_le_card hsub
        _ ≤ intRange.card := Finset.card_image_le
        _ = 3 * k * m + k ^ 2 := Finset.card_range _
    have hPerase : (P.erase (pMap i)).card ≤ k :=
      (Finset.card_erase_le).trans hP_card.le
    have htot_nat : distinctDistancesFrom points (pMap i) ≤ 3 * k * m + k ^ 2 + k := by
      omega
    have htot_real : (distinctDistancesFrom points (pMap i) : ℝ) ≤
        3 * (k : ℝ) * (m : ℝ) + (k : ℝ) ^ 2 + (k : ℝ) := by
      exact_mod_cast htot_nat
    have hm_le : (m : ℝ) ≤ Real.sqrt ((n : ℝ) / (k : ℝ)) + 1 := by
      dsimp only [m]
      rw [Nat.cast_add, Nat.cast_one]
      have hsq_le : ((Nat.sqrt (n / k) : ℝ)) ^ 2 ≤ (n : ℝ) / (k : ℝ) := by
        have h1 : Nat.sqrt (n / k) * Nat.sqrt (n / k) ≤ n / k := Nat.sqrt_le (n / k)
        have h2 : (Nat.sqrt (n / k) : ℝ) ^ 2 ≤ ((n / k : ℕ) : ℝ) := by
          have : (Nat.sqrt (n / k) ^ 2 : ℕ) ≤ n / k := by simpa [pow_two] using h1
          exact_mod_cast this
        have h3 : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := Nat.cast_div_le
        linarith
      have hsqrt_le : (Nat.sqrt (n / k) : ℝ) ≤ Real.sqrt ((n : ℝ) / (k : ℝ)) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        exact Real.sqrt_le_sqrt hsq_le
      linarith
    have hkn : (k : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) = Real.sqrt k * Real.sqrt n := by
      rw [Real.sqrt_div (Nat.cast_nonneg n)]
      have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      have hne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
      field_simp
      rw [hsq]
      ring
    have hsqrt_n_gt : (5 * k + k ^ 2 + 2 : ℝ) ≤ Real.sqrt n := by
      have hn' : ((5 * k + k ^ 2 + 2 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
        have : (5 * k + k ^ 2 + 2) ^ 2 ≤ n := by omega
        exact_mod_cast this
      push_cast at hn'
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 * k + k ^ 2 + 2)]
      exact Real.sqrt_le_sqrt hn'
    have hsqrt_k_ge : (1 : ℝ) ≤ Real.sqrt k := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
    have hprod_ge : 4 * (k : ℝ) + (k : ℝ) ^ 2 < Real.sqrt k * Real.sqrt n := by
      nlinarith
    calc (distinctDistancesFrom points (pMap i) : ℝ)
        ≤ 3 * (k : ℝ) * (m : ℝ) + (k : ℝ) ^ 2 + (k : ℝ) := htot_real
      _ ≤ 3 * (k : ℝ) * (Real.sqrt ((n : ℝ) / (k : ℝ)) + 1) + (k : ℝ) ^ 2 + (k : ℝ) := by
          gcongr
      _ = 3 * (Real.sqrt k * Real.sqrt n) + (4 * (k : ℝ) + (k : ℝ) ^ 2) := by
          linarith [hkn]
      _ < 4 * Real.sqrt k * Real.sqrt n := by linarith
  calc k = P.card := hP_card.symm
    _ ≤ (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
          4 * Real.sqrt k * Real.sqrt n).card := Finset.card_le_card hP_sub_filter

theorem erdos_652.variants.elekes :
    ∀ k : ℕ, ∃ a : ℝ, AdmissibleConstant k a := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, admissible_zero⟩
  · exact ⟨4 * Real.sqrt k, admissible_four_sqrt hk⟩


/-! ### Part 5: Circular-Arc Drawings to Good Polygonal Drawings -/

open scoped Classical in
/-- Exact finite set (cardinality `≤ 2`) of intersection points of two circles in `ℂ`. -/
private noncomputable def circleInterFinset (C₁ C₂ : ℂ × ℝ) : Finset ℂ :=
  if C₁.1 = C₂.1 then ∅
  else
    let d := ‖C₂.1 - C₁.1‖
    let u := unitDir (C₂.1 - C₁.1)
    let x := (C₁.2 ^ 2 - C₂.2 ^ 2 + d ^ 2) / (2 * d)
    let y := Real.sqrt (C₁.2 ^ 2 - x ^ 2)
    ({C₁.1 + ((x : ℂ) + (y : ℂ) * Complex.I) * u,
      C₁.1 + ((x : ℂ) - (y : ℂ) * Complex.I) * u} : Finset ℂ).filter
        fun z => ‖z - C₁.1‖ = C₁.2 ∧ ‖z - C₂.1‖ = C₂.2

private lemma card_circleInterFinset_le_two (C₁ C₂ : ℂ × ℝ) :
    (circleInterFinset C₁ C₂).card ≤ 2 := by
  classical
  dsimp only [circleInterFinset]
  split_ifs
  · simp
  · exact (Finset.card_filter_le _ _).trans Finset.card_le_two

private lemma mem_circleInterFinset_iff {C₁ C₂ : ℂ × ℝ} (hne : C₁ ≠ C₂)
    (_h1 : 0 < C₁.2) (_h2 : 0 < C₂.2) (z : ℂ) :
    z ∈ circleInterFinset C₁ C₂ ↔ ‖z - C₁.1‖ = C₁.2 ∧ ‖z - C₂.1‖ = C₂.2 := by
  classical
  dsimp only [circleInterFinset]
  by_cases hc : C₁.1 = C₂.1
  · rw [ite_eq_left hc]
    simp only [Finset.notMem_empty, false_iff, not_and]
    intro hz1 hz2
    apply hne
    exact Prod.ext hc (by rw [← hz1, ← hz2, hc])
  · rw [ite_eq_right hc, Finset.mem_filter]
    refine ⟨fun h => h.2, fun ⟨hz1, hz2⟩ => ⟨?_, hz1, hz2⟩⟩
    let d := ‖C₂.1 - C₁.1‖
    have hne_diff : C₂.1 - C₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    have hd_pos : 0 < d := norm_pos_iff.mpr hne_diff
    let u := unitDir (C₂.1 - C₁.1)
    have hu_norm : ‖u‖ = 1 := norm_unitDir hne_diff
    have hdiff_u : C₂.1 - C₁.1 = (d : ℂ) * u := by
      dsimp only [d, u, unitDir]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd_pos.ne')]
    let w : ℂ := (z - C₁.1) * starRingEnd ℂ u
    have hwu : w * u = z - C₁.1 := by
      dsimp only [w]
      rw [mul_assoc, Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow, mul_one]
    have hw_norm : ‖w‖ = C₁.2 := by
      dsimp only [w]; rw [norm_mul, Complex.norm_conj, hu_norm, mul_one, hz1]
    have hw_sub : ‖w - (d : ℂ)‖ = C₂.2 := by
      have hrel : (w - (d : ℂ)) * u = z - C₂.1 := by
        rw [sub_mul, hwu, ← hdiff_u]; ring
      have h1' : ‖(w - (d : ℂ)) * u‖ = ‖z - C₂.1‖ := congr_arg norm hrel
      rwa [norm_mul, hu_norm, mul_one, hz2] at h1'
    have hsq1 : w.re ^ 2 + w.im ^ 2 = C₁.2 ^ 2 := by
      have := congr_arg (fun t : ℝ => t ^ 2) hw_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    have hsq2 : (w.re - d) ^ 2 + w.im ^ 2 = C₂.2 ^ 2 := by
      have := congr_arg (fun t : ℝ => t ^ 2) hw_sub
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      linarith
    have hre : w.re = (C₁.2 ^ 2 - C₂.2 ^ 2 + d ^ 2) / (2 * d) := by
      have hlin : 2 * d * w.re = C₁.2 ^ 2 - C₂.2 ^ 2 + d ^ 2 := by nlinarith
      field_simp; linarith
    have him_sq : w.im ^ 2 = C₁.2 ^ 2 - w.re ^ 2 := by linarith
    have him : w.im = Real.sqrt (C₁.2 ^ 2 - w.re ^ 2) ∨ w.im = -Real.sqrt (C₁.2 ^ 2 - w.re ^ 2) := by
      have hnn : 0 ≤ C₁.2 ^ 2 - w.re ^ 2 := by nlinarith
      have hsq : w.im ^ 2 = (Real.sqrt (C₁.2 ^ 2 - w.re ^ 2)) ^ 2 := by rw [Real.sq_sqrt hnn]; exact him_sq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hz_w : z = C₁.1 + ((w.re : ℂ) + (w.im : ℂ) * Complex.I) * u := by
      have hw_re_im : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      rw [← hw_re_im, hwu]; ring
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases him with hpos | hneg
    · left; rw [hz_w, hpos, hre]
    · right; rw [hz_w, hneg, hre]; push_cast; ring

/-- Circular-arc drawing of a simple graph `H` on `V ⊂ ℂ`. -/
private structure CircleArcDrawing (V : Finset ℂ) (H : SimpleGraph V) where
  circles : Finset (ℂ × ℝ)
  hr_pos : ∀ C ∈ circles, 0 < C.2
  edgeCircle : CanonEdge H → ℂ × ℝ
  hedgeCircle_mem : ∀ e, edgeCircle e ∈ circles
  θstart : CanonEdge H → ℝ
  span : CanonEdge H → ℝ
  hspan_pos : ∀ e, 0 < span e
  hspan_lt : ∀ e, span e < 2 * Real.pi
  hends : ∀ e : CanonEdge H,
    let C := edgeCircle e
    let p₁ := C.1 + (C.2 : ℂ) * Complex.exp ((θstart e : ℂ) * Complex.I)
    let p₂ := C.1 + (C.2 : ℂ) * Complex.exp (((θstart e + span e : ℝ) : ℂ) * Complex.I)
    (p₁ = (e.1.1 : ℂ) ∧ p₂ = (e.1.2 : ℂ)) ∨ (p₁ = (e.1.2 : ℂ) ∧ p₂ = (e.1.1 : ℂ))
  hno_vert_on_arc : ∀ (e : CanonEdge H) (v : V) (θ : ℝ),
    θ ∈ Set.Ioo (θstart e) (θstart e + span e) →
    (edgeCircle e).1 + ((edgeCircle e).2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ (v : ℂ)
  hdisj_same_circle : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ → edgeCircle e₁ = edgeCircle e₂ →
    ∀ θ₁ ∈ Set.Ioo (θstart e₁) (θstart e₁ + span e₁),
    ∀ θ₂ ∈ Set.Ioo (θstart e₂) (θstart e₂ + span e₂),
    ((θ₁ : ℝ) : Real.Angle) ≠ ((θ₂ : ℝ) : Real.Angle)

/-- Exact chord identity on a circle `∂B(c, r)`: the chord from `α - ψ` to `α + ψ`
is parallel to `I * exp(i α)` and lies at exact signed height `-r (1 - cos ψ) = -τ² / (2 r)`
from `z = c + r exp(i α)` along `exp(i α)`. -/
private lemma circle_chord_at_pt {c : ℂ} {r τ α : ℝ} (hr : 0 < r) (hτ : 0 < τ) (h4 : 4 * τ < r) :
    let ψ := 2 * Real.arcsin (τ / (2 * r))
    let z := c + (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
    let pM := c + (r : ℂ) * Complex.exp (((α - ψ : ℝ) : ℂ) * Complex.I)
    let pP := c + (r : ℂ) * Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I)
    0 < ψ ∧ ψ < Real.pi / 6 ∧
    ‖pM - z‖ = τ ∧ ‖pP - z‖ = τ ∧
    pP - pM = ((2 * r * Real.sin ψ : ℝ) : ℂ) * (Complex.I * Complex.exp ((α : ℂ) * Complex.I)) ∧
    0 < 2 * r * Real.sin ψ ∧
    (∀ p ∈ segment ℝ pM pP,
      ((p - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)).re = -(τ ^ 2 / (2 * r))) ∧
    (∀ p ∈ openSegment ℝ pM pP, ‖p - z‖ < τ) := by
  intro ψ z pM pP
  have hdiv_pos : 0 < τ / (2 * r) := by positivity
  have hdiv_lt : τ / (2 * r) < 1 / 8 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsin_lt : τ / (2 * r) < Real.sin (Real.pi / 12) := by
    -- sin(π/12) ≥ (π/12) * (1 - (π/12)^2 / 6) > 1/4 > 1/8; even simpler: sin(π/6) = 1/2 and sin(π/12) ≥ (1/2) * (π/12) / (π/6) = 1/4!
    have hconc : (1 / 2 : ℝ) * Real.sin (Real.pi / 6) ≤ Real.sin (Real.pi / 12) := by
      have h2 := Real.sin_two_mul (Real.pi / 12)
      rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring] at h2
      have hcos : Real.cos (Real.pi / 12) ≤ 1 := Real.cos_le_one _
      have hsin0 : 0 ≤ Real.sin (Real.pi / 12) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      nlinarith
    rw [Real.sin_pi_div_six] at hconc
    linarith
  have harcsin_pos : 0 < Real.arcsin (τ / (2 * r)) := Real.arcsin_pos.mpr hdiv_pos
  have harcsin_lt : Real.arcsin (τ / (2 * r)) < Real.pi / 12 := by
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 12)
      (by linarith [Real.pi_pos] : Real.pi / 12 ≤ Real.pi / 2)]
    exact Real.arcsin_lt_arcsin (by linarith) hsin_lt (Real.sin_le_one _)
  have hψ_pos : 0 < ψ := by dsimp [ψ]; linarith
  have hψ_lt : ψ < Real.pi / 6 := by dsimp [ψ]; linarith
  have hsin_half : Real.sin (ψ / 2) = τ / (2 * r) := by
    dsimp only [ψ]; rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hnorm_diff : ∀ δ : ℝ, 0 ≤ δ → δ ≤ Real.pi →
      ‖(c + (r : ℂ) * Complex.exp (((α + δ : ℝ) : ℂ) * Complex.I)) - z‖ = 2 * r * Real.sin (δ / 2) := by
    intro δ hδ0 hδ1
    have hsub : (c + (r : ℂ) * Complex.exp (((α + δ : ℝ) : ℂ) * Complex.I)) - z =
        (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * (Complex.exp ((δ : ℂ) * Complex.I) - 1) := by
      dsimp only [z]
      have he : Complex.exp (((α + δ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((δ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he]; ring
    rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
    -- ‖exp(i δ) - 1‖ = 2 sin(δ/2)
    have hsin : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (δ / 2) := by
      have he : Complex.exp ((δ : ℂ) * Complex.I) - 1 =
          Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have h1 : ((δ / 2 : ℝ) : ℂ) * Complex.I + ((δ / 2 : ℝ) : ℂ) * Complex.I = (δ : ℂ) * Complex.I := by push_cast; ring
        have h2 : ((δ / 2 : ℝ) : ℂ) * Complex.I + ((-(δ / 2) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [h1, h2, Complex.exp_zero]
      have hdiff : Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.sin (δ / 2) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [he, hdiff, norm_mul, norm_exp_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg]
      have : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    rw [hsin]; ring
  have hnorm_pP : ‖pP - z‖ = τ := by
    rw [hnorm_diff ψ hψ_pos.le (by linarith [Real.pi_pos]), hsin_half]; field_simp
  have hnorm_pM : ‖pM - z‖ = τ := by
    have hconj : ‖pM - z‖ = ‖pP - z‖ := by
      have h1 : (pM - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
          starRingEnd ℂ ((pP - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) := by
        have hL : (pM - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) * (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) - 1) := by
          dsimp only [pM, z]
          have he1 : Complex.exp (((α - ψ : ℝ) : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
          have he2 : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) = 1 := by
            rw [← Complex.exp_add]; simp
          linear_combination (r : ℂ) * he1 - (r : ℂ) * he2
        have hR : (pP - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) * (Complex.exp ((ψ : ℂ) * Complex.I) - 1) := by
          dsimp only [pP, z]
          have he1 : Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
              Complex.exp ((ψ : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
          have he2 : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) = 1 := by
            rw [← Complex.exp_add]; simp
          linear_combination (r : ℂ) * he1 - (r : ℂ) * he2
        rw [hL, hR, map_mul, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj]
        simp
      have hn := congr_arg norm h1
      rw [Complex.norm_conj, norm_mul, norm_mul, norm_exp_mul_I, mul_one, mul_one] at hn
      exact hn
    rw [hconj, hnorm_pP]
  have hchord_vec : pP - pM = ((2 * r * Real.sin ψ : ℝ) : ℂ) * (Complex.I * Complex.exp ((α : ℂ) * Complex.I)) := by
    dsimp only [pP, pM]
    have he1 : Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((ψ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (((α - ψ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hdiff : Complex.exp ((ψ : ℂ) * Complex.I) - Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin ψ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [he1, he2]
    calc (c + (r : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((ψ : ℂ) * Complex.I))) -
          (c + (r : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I)))
        = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) *
            (Complex.exp ((ψ : ℂ) * Complex.I) - Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * (((2 * Real.sin ψ : ℝ) : ℂ) * Complex.I) := by rw [hdiff]
      _ = ((2 * r * Real.sin ψ : ℝ) : ℂ) * (Complex.I * Complex.exp ((α : ℂ) * Complex.I)) := by push_cast; ring
  have hsin_pos : 0 < 2 * r * Real.sin ψ :=
    mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos]))
  have hheight : ∀ p ∈ segment ℝ pM pP,
      ((p - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)).re = -(τ ^ 2 / (2 * r)) := by
    intro p hp
    obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_param.mp hp
    have hrot : (pM + (t : ℂ) * (pP - pM) - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
        ((r * (Real.cos ψ - 1) : ℝ) : ℂ) + (((2 * t - 1) * r * Real.sin ψ : ℝ) : ℂ) * Complex.I := by
      have hM : (pM - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
          (r : ℂ) * (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) - 1) := by
        dsimp only [pM, z]
        have he1 : Complex.exp (((α - ψ : ℝ) : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
        have he2 : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]; simp
        linear_combination (r : ℂ) * he1 - (r : ℂ) * he2
      have hD : (pP - pM) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
          ((2 * r * Real.sin ψ : ℝ) : ℂ) * Complex.I := by
        rw [hchord_vec]
        have he : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]; simp
        linear_combination ((2 * r * Real.sin ψ : ℝ) : ℂ) * Complex.I * he
      have hsplit : (pM + (t : ℂ) * (pP - pM) - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) =
          (pM - z) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) +
          (t : ℂ) * ((pP - pM) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) := by ring
      rw [hsplit, hM, hD, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hrot]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have hcos_id : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
      have := Real.cos_two_mul' (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring] at this
      have hcs := Real.cos_sq_add_sin_sq (ψ / 2)
      linarith
    rw [hcos_id, hsin_half]; field_simp; ring
  have hopen_ball : ∀ p ∈ openSegment ℝ pM pP, ‖p - z‖ < τ := by
    intro p hp
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    have hne : pM ≠ pP := by
      intro h; rw [h, sub_self] at hchord_vec
      have : ((2 * r * Real.sin ψ : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hchord_vec.symm).resolve_right (mul_ne_zero Complex.I_ne_zero (exp_mul_I_ne_zero α))
      exact hsin_pos.ne' (Complex.ofReal_eq_zero.mp this)
    -- Strict convexity of ‖·‖² on open segment between two distinct points of norm τ:
    have hcomb : a • pM + b • pP - z = a • (pM - z) + b • (pP - z) := by
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]; linear_combination z * habC
    rw [hcomb]
    have hsq_id : ‖a • (pM - z) + b • (pP - z)‖ ^ 2 =
        a * ‖pM - z‖ ^ 2 + b * ‖pP - z‖ ^ 2 - a * b * ‖pM - pP‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, zero_mul, sub_zero, add_zero]
      have h1 : a ^ 2 = a - a * b := by nlinarith
      have h2 : b ^ 2 = b - a * b := by nlinarith
      nlinarith
    rw [hnorm_pM, hnorm_pP] at hsq_id
    have hpos_d : 0 < a * b * ‖pM - pP‖ ^ 2 :=
      mul_pos (mul_pos ha hb) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
    have hsq_lt : ‖a • (pM - z) + b • (pP - z)‖ ^ 2 < τ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (a • (pM - z) + b • (pP - z))]
  exact ⟨hψ_pos, hψ_lt, hnorm_pM, hnorm_pP, hchord_vec, hsin_pos, hheight, hopen_ball⟩

/-- Every open inscribed chord on `∂B(c, r)` of angular span `Δθ ∈ (0, π / 4]` lying at angular
distance `≥ ψ` from a point `w = c + r exp(i α)` on the same circle stays strictly outside
`Metric.closedBall w τ` (where `τ = 2 r sin(ψ / 2)` and `ψ ∈ (0, π / 6)`). -/
private lemma sin_chord_convex_gt {ψ φ₁ φ₂ Δ a b : ℝ}
    (hψ0 : 0 < ψ) (hψ_lt : ψ < Real.pi / 6)
    (hΔ0 : 0 < Δ) (hΔ_le : Δ ≤ Real.pi / 4)
    (hφ1_ge : ψ ≤ φ₁) (hφ2_le : φ₂ ≤ 2 * Real.pi - ψ) (hφ_diff : φ₂ - φ₁ = Δ)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hsinψ_lt : Real.sin (ψ / 2) < 1 / 8) :
    Real.sin (ψ / 2) ^ 2 <
      a * Real.sin (φ₁ / 2) ^ 2 + b * Real.sin (φ₂ / 2) ^ 2 - a * b * Real.sin (Δ / 2) ^ 2 := by
  have hpi := Real.pi_pos
  have hφ1_le : φ₁ ≤ 2 * Real.pi - ψ := by linarith
  have hφ2_ge : ψ ≤ φ₂ := by linarith
  have hsin1_ge : Real.sin (ψ / 2) ≤ Real.sin (φ₁ / 2) := by
    rcases le_or_gt (φ₁ / 2) (Real.pi / 2) with hle | hgt
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith)
    · rw [← Real.sin_pi_sub (φ₁ / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin2_ge : Real.sin (ψ / 2) ≤ Real.sin (φ₂ / 2) := by
    rcases le_or_gt (φ₂ / 2) (Real.pi / 2) with hle | hgt
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith)
    · rw [← Real.sin_pi_sub (φ₂ / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsinψ_nn : 0 ≤ Real.sin (ψ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsinΔ_pos : 0 < Real.sin (Δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htrig : Real.sin (φ₂ / 2) ^ 2 - Real.sin (φ₁ / 2) ^ 2 =
      Real.sin (Δ / 2) * Real.sin ((φ₁ + φ₂) / 2) := by
    have h1 : Real.sin (φ₂ / 2) - Real.sin (φ₁ / 2) =
        2 * Real.sin (Δ / 4) * Real.cos ((φ₁ + φ₂) / 4) := by
      rw [Real.sin_sub_sin]
      have hd : (φ₂ / 2 - φ₁ / 2) / 2 = Δ / 4 := by linarith
      have hs : (φ₂ / 2 + φ₁ / 2) / 2 = (φ₁ + φ₂) / 4 := by ring
      rw [hd, hs]
    have h2 : Real.sin (φ₂ / 2) + Real.sin (φ₁ / 2) =
        2 * Real.sin ((φ₁ + φ₂) / 4) * Real.cos (Δ / 4) := by
      rw [Real.sin_add_sin]
      have hd : (φ₂ / 2 - φ₁ / 2) / 2 = Δ / 4 := by linarith
      have hs : (φ₂ / 2 + φ₁ / 2) / 2 = (φ₁ + φ₂) / 4 := by ring
      rw [hd, hs]
    have hs1 : Real.sin (Δ / 2) = 2 * Real.sin (Δ / 4) * Real.cos (Δ / 4) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have hs2 : Real.sin ((φ₁ + φ₂) / 2) = 2 * Real.sin ((φ₁ + φ₂) / 4) * Real.cos ((φ₁ + φ₂) / 4) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    calc Real.sin (φ₂ / 2) ^ 2 - Real.sin (φ₁ / 2) ^ 2
        = (Real.sin (φ₂ / 2) - Real.sin (φ₁ / 2)) * (Real.sin (φ₂ / 2) + Real.sin (φ₁ / 2)) := by ring
      _ = (2 * Real.sin (Δ / 4) * Real.cos ((φ₁ + φ₂) / 4)) *
          (2 * Real.sin ((φ₁ + φ₂) / 4) * Real.cos (Δ / 4)) := by rw [h1, h2]
      _ = (2 * Real.sin (Δ / 4) * Real.cos (Δ / 4)) *
          (2 * Real.sin ((φ₁ + φ₂) / 4) * Real.cos ((φ₁ + φ₂) / 4)) := by ring
      _ = Real.sin (Δ / 2) * Real.sin ((φ₁ + φ₂) / 2) := by rw [← hs1, ← hs2]
  by_cases hc1 : (φ₁ + φ₂) / 2 ≤ Real.pi - Δ / 2
  · have hge : Real.sin (Δ / 2) ≤ Real.sin ((φ₁ + φ₂) / 2) := by
      rcases le_or_gt ((φ₁ + φ₂) / 2) (Real.pi / 2) with hle | hgt'
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith)
      · rw [← Real.sin_pi_sub ((φ₁ + φ₂) / 2)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hdiff_ge : Real.sin (Δ / 2) ^ 2 ≤ Real.sin (φ₂ / 2) ^ 2 - Real.sin (φ₁ / 2) ^ 2 := by
      rw [htrig, sq]; exact mul_le_mul_of_nonneg_left hge hsinΔ_pos.le
    have hsq1 : Real.sin (ψ / 2) ^ 2 ≤ Real.sin (φ₁ / 2) ^ 2 := pow_le_pow_left₀ hsinψ_nn hsin1_ge 2
    have hba : 0 < b - a * b := by rw [show b - a * b = b * (1 - a) by ring]; exact mul_pos hb (by linarith)
    have hpos_b : 0 < (b - a * b) * Real.sin (Δ / 2) ^ 2 := mul_pos hba (pow_pos hsinΔ_pos 2)
    have hcomb1 : a * Real.sin (φ₁ / 2) ^ 2 + b * Real.sin (φ₁ / 2) ^ 2 = Real.sin (φ₁ / 2) ^ 2 := by
      rw [← add_mul, hab, one_mul]
    have hb_diff : b * Real.sin (Δ / 2) ^ 2 ≤ b * (Real.sin (φ₂ / 2) ^ 2 - Real.sin (φ₁ / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hdiff_ge hb.le
    linarith
  · push Not at hc1
    by_cases hc2 : Real.pi + Δ / 2 ≤ (φ₁ + φ₂) / 2
    · have hle : Real.sin ((φ₁ + φ₂) / 2) ≤ -Real.sin (Δ / 2) := by
        have hsym : Real.sin ((φ₁ + φ₂) / 2) = -Real.sin ((φ₁ + φ₂) / 2 - Real.pi) := by
          rw [← Real.sin_add_pi]; congr 1; ring
        rw [hsym, neg_le_neg_iff]
        rcases le_or_gt ((φ₁ + φ₂) / 2 - Real.pi) (Real.pi / 2) with hle' | hgt'
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle' (by linarith)
        · rw [← Real.sin_pi_sub ((φ₁ + φ₂) / 2 - Real.pi)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hdiff_ge : Real.sin (Δ / 2) ^ 2 ≤ Real.sin (φ₁ / 2) ^ 2 - Real.sin (φ₂ / 2) ^ 2 := by
        rw [show Real.sin (φ₁ / 2) ^ 2 - Real.sin (φ₂ / 2) ^ 2 = -(Real.sin (φ₂ / 2) ^ 2 - Real.sin (φ₁ / 2) ^ 2) by ring,
          htrig, sq, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith) hsinΔ_pos.le
      have hsq2 : Real.sin (ψ / 2) ^ 2 ≤ Real.sin (φ₂ / 2) ^ 2 := pow_le_pow_left₀ hsinψ_nn hsin2_ge 2
      have hab_pos : 0 < a - a * b := by rw [show a - a * b = a * (1 - b) by ring]; exact mul_pos ha (by linarith)
      have hpos_a : 0 < (a - a * b) * Real.sin (Δ / 2) ^ 2 := mul_pos hab_pos (pow_pos hsinΔ_pos 2)
      have hcomb2 : a * Real.sin (φ₂ / 2) ^ 2 + b * Real.sin (φ₂ / 2) ^ 2 = Real.sin (φ₂ / 2) ^ 2 := by
        rw [← add_mul, hab, one_mul]
      have ha_diff : a * Real.sin (Δ / 2) ^ 2 ≤ a * (Real.sin (φ₁ / 2) ^ 2 - Real.sin (φ₂ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_ge ha.le
      linarith
    · push Not at hc2
      have hsin1_ge' : Real.sin (Real.pi / 4) ≤ Real.sin (φ₁ / 2) := by
        rcases le_or_gt (φ₁ / 2) (Real.pi / 2) with hle | hgt'
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith)
        · rw [← Real.sin_pi_sub (φ₁ / 2)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsin2_ge' : Real.sin (Real.pi / 4) ≤ Real.sin (φ₂ / 2) := by
        rcases le_or_gt (φ₂ / 2) (Real.pi / 2) with hle | hgt'
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith)
        · rw [← Real.sin_pi_sub (φ₂ / 2)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsq_pi4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
        rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hsinpi4_nn : 0 ≤ Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
      have hs1_half : 1 / 2 ≤ Real.sin (φ₁ / 2) ^ 2 := hsq_pi4 ▸ pow_le_pow_left₀ hsinpi4_nn hsin1_ge' 2
      have hs2_half : 1 / 2 ≤ Real.sin (φ₂ / 2) ^ 2 := hsq_pi4 ▸ pow_le_pow_left₀ hsinpi4_nn hsin2_ge' 2
      have hsinΔ_le : Real.sin (Δ / 2) ≤ 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsinΔ_sq : Real.sin (Δ / 2) ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ hsinΔ_pos.le hsinΔ_le 2; linarith
      have hsinψ_sq : Real.sin (ψ / 2) ^ 2 < 1 / 64 := by
        have := pow_lt_pow_left₀ hsinψ_lt hsinψ_nn (by norm_num : 2 ≠ 0); linarith
      have hab_le : a * b ≤ 1 / 4 := by nlinarith [sq_nonneg (a - b)]
      have hterm_ab : a * b * Real.sin (Δ / 2) ^ 2 ≤ 1 / 16 := by
        have h1 := mul_le_mul hab_le hsinΔ_sq (sq_nonneg _) (by positivity)
        linarith
      have hcomb_half : (1 / 2 : ℝ) ≤ a * Real.sin (φ₁ / 2) ^ 2 + b * Real.sin (φ₂ / 2) ^ 2 := by
        have h1 : a * (1 / 2) ≤ a * Real.sin (φ₁ / 2) ^ 2 := mul_le_mul_of_nonneg_left hs1_half ha.le
        have h2 : b * (1 / 2) ≤ b * Real.sin (φ₂ / 2) ^ 2 := mul_le_mul_of_nonneg_left hs2_half hb.le
        linarith
      linarith

private lemma inscribed_chord_outside_ball_same_circle {c : ℂ} {r τ α θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (h4 : 4 * τ < r)
    (hspan0 : 0 < θ₂ - θ₁) (hspan1 : θ₂ - θ₁ ≤ Real.pi / 4)
    (hsep1 : ∀ k : ℤ, 2 * Real.arcsin (τ / (2 * r)) ≤ |θ₁ - (α + k * (2 * Real.pi))|)
    (hsep2 : ∀ k : ℤ, 2 * Real.arcsin (τ / (2 * r)) ≤ |θ₂ - (α + k * (2 * Real.pi))|)
    (hno_w : ∀ θ ∈ Set.Icc θ₁ θ₂, ((θ : ℝ) : Real.Angle) ≠ ((α : ℝ) : Real.Angle)) :
    ∀ p ∈ openSegment ℝ (c + (r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))
                        (c + (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)),
      τ < ‖p - (c + (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ := by
  intro p hp
  let w := c + (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  let p₁ := c + (r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)
  let p₂ := c + (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)
  let ψ := 2 * Real.arcsin (τ / (2 * r))
  have hcg := circle_chord_at_pt (c := c) (α := α) hr hτ h4
  have hψ0 : 0 < ψ := hcg.1
  have hψ_lt : ψ < Real.pi / 6 := hcg.2.1
  have hsin_half : Real.sin (ψ / 2) = τ / (2 * r) := by
    dsimp only [ψ]; rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hdiv_lt : τ / (2 * r) < 1 / 8 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact Real.sin_arcsin (by linarith [div_pos hτ (by positivity : 0 < 2 * r)]) (by linarith)
  -- Express squared distance on the chord: ‖p - w‖² = a ‖p₁ - w‖² + b ‖p₂ - w‖² - a b ‖p₁ - p₂‖²
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hcomb : a • p₁ + b • p₂ - w = a • (p₁ - w) + b • (p₂ - w) := by
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [Complex.real_smul]; linear_combination w * habC
  have hsq_id : ‖a • p₁ + b • p₂ - w‖ ^ 2 =
      a * ‖p₁ - w‖ ^ 2 + b * ‖p₂ - w‖ ^ 2 - a * b * ‖p₁ - p₂‖ ^ 2 := by
    rw [hcomb, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, zero_mul, sub_zero, add_zero]
    have h1 : a ^ 2 = a - a * b := by nlinarith
    have h2 : b ^ 2 = b - a * b := by nlinarith
    nlinarith
  -- Compute ‖p_i - w‖ and ‖p₁ - p₂‖ in terms of angles:
  have hchord_len : ∀ u v : ℝ,
      ‖(c + (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) -
        (c + (r : ℂ) * Complex.exp ((v : ℂ) * Complex.I))‖ ^ 2 =
      4 * r ^ 2 * Real.sin ((u - v) / 2) ^ 2 := by
    intro u v
    have h1 : (c + (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) -
        (c + (r : ℂ) * Complex.exp ((v : ℂ) * Complex.I)) =
        (r : ℂ) * Complex.exp (((u + v) / 2 : ℝ) * Complex.I) *
          (Complex.exp ((((u - v) / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-((u - v) / 2) : ℝ) : ℂ) * Complex.I)) := by
      rw [mul_sub, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      have ha1 : (((u + v) / 2 : ℝ) : ℂ) * Complex.I + (((u - v) / 2 : ℝ) : ℂ) * Complex.I =
          (u : ℂ) * Complex.I := by push_cast; ring
      have ha2 : (((u + v) / 2 : ℝ) : ℂ) * Complex.I + (((-((u - v) / 2) : ℝ) : ℂ) * Complex.I) =
          (v : ℂ) * Complex.I := by push_cast; ring
      rw [ha1, ha2]; ring
    have hdiff : Complex.exp ((((u - v) / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-((u - v) / 2) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin ((u - v) / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h1, hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      norm_exp_mul_I, mul_one, Complex.norm_real, Complex.norm_I, mul_one, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  -- Shift α by a multiple of 2π so that θ₁ - α' ∈ (0, 2π) (since α' ∉ [θ₁, θ₂])
  let k0 : ℤ := ⌊(θ₁ - α) / (2 * Real.pi)⌋
  let α' := α + (k0 : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hφ1_ge : 0 ≤ θ₁ - α' := by
    have hfl := Int.floor_le ((θ₁ - α) / (2 * Real.pi))
    have := (le_div_iff₀ h2pi_pos).mp hfl
    dsimp [α']; linarith
  have hφ1_lt : θ₁ - α' < 2 * Real.pi := by
    have hfl := Int.lt_floor_add_one ((θ₁ - α) / (2 * Real.pi))
    have := (div_lt_iff₀ h2pi_pos).mp hfl
    dsimp [α']; linarith
  have hφ1_sep : ψ ≤ θ₁ - α' := by
    have := hsep1 k0
    rw [abs_of_nonneg hφ1_ge] at this; exact this
  have hφ1_upper : θ₁ - α' ≤ 2 * Real.pi - ψ := by
    have := hsep1 (k0 + 1)
    have hneg : θ₁ - (α + ((k0 + 1 : ℤ) : ℝ) * (2 * Real.pi)) ≤ 0 := by
      push_cast; dsimp [α'] at hφ1_lt; linarith
    rw [abs_of_nonpos hneg] at this
    push_cast at this; dsimp [α']; linarith
  -- Furthermore θ₂ - α' < 2π because α' + 2π cannot lie in [θ₁, θ₂] (by hno_w)!
  have hφ2_lt : θ₂ - α' < 2 * Real.pi := by
    by_contra hge; push Not at hge
    have hmem : α' + 2 * Real.pi ∈ Set.Icc θ₁ θ₂ := ⟨by linarith, by linarith⟩
    apply hno_w (α' + 2 * Real.pi) hmem
    dsimp only [α']
    rw [show α + (k0 : ℝ) * (2 * Real.pi) + 2 * Real.pi = α + ((k0 + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    rw [Real.Angle.coe_add, mul_comm, show (2 * Real.pi) * ((k0 + 1 : ℤ) : ℝ) = ((k0 + 1 : ℤ) • (2 * Real.pi)) by rw [zsmul_eq_mul, mul_comm]]
    change (α : AddCircle (2 * Real.pi)) + (((k0 + 1 : ℤ) • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]; rfl
  have hφ2_upper : θ₂ - α' ≤ 2 * Real.pi - ψ := by
    have := hsep2 (k0 + 1)
    have hneg : θ₂ - (α + ((k0 + 1 : ℤ) : ℝ) * (2 * Real.pi)) ≤ 0 := by
      push_cast; dsimp [α'] at hφ2_lt; linarith
    rw [abs_of_nonpos hneg] at this
    push_cast at this; dsimp [α']; linarith
  -- Rewrite norms using α' (same exp(i α)!)
  have hexp_eq : Complex.exp ((α' : ℂ) * Complex.I) = Complex.exp ((α : ℂ) * Complex.I) := by
    apply StraightPlanarGraph.exp_eq_exp_of_coe_angle_eq
    dsimp only [α']
    rw [Real.Angle.coe_add, show ((k0 : ℝ) * (2 * Real.pi)) = (k0 : ℤ) • (2 * Real.pi) by rw [zsmul_eq_mul]]
    change (α : AddCircle (2 * Real.pi)) + (((k0 : ℤ) • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]; rfl
  have hnw1 : ‖p₁ - w‖ ^ 2 = 4 * r ^ 2 * Real.sin ((θ₁ - α') / 2) ^ 2 := by
    dsimp only [p₁, w]; rw [← hexp_eq]; exact hchord_len θ₁ α'
  have hnw2 : ‖p₂ - w‖ ^ 2 = 4 * r ^ 2 * Real.sin ((θ₂ - α') / 2) ^ 2 := by
    dsimp only [p₂, w]; rw [← hexp_eq]; exact hchord_len θ₂ α'
  have hn12 : ‖p₁ - p₂‖ ^ 2 = 4 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
    dsimp only [p₁, p₂]; rw [hchord_len θ₁ θ₂]
    have : (θ₁ - θ₂) / 2 = -((θ₂ - θ₁) / 2) := by ring
    rw [this, Real.sin_neg, neg_sq]
  have hτ_sq : τ ^ 2 = 4 * r ^ 2 * Real.sin (ψ / 2) ^ 2 := by
    rw [hsin_half]; field_simp; ring
  -- Show ‖p - w‖² > τ²! Let φ₁ = θ₁ - α', φ₂ = θ₂ - α', Δ = θ₂ - θ₁ = φ₂ - φ₁.
  -- Notice sin(φ₁/2) ≥ sin(ψ/2) and sin(φ₂/2) ≥ sin(ψ/2)!
  -- Moreover, either φ₁ + Δ/2 ≤ π (so sin(φ₂/2)² - sin(φ₁/2)² = sin(Δ/2) sin(φ₁ + Δ/2) > a sin(Δ/2)²)
  -- OR φ₁ + Δ/2 > π (symmetric: sin(φ₁/2)² - sin(φ₂/2)² > b sin(Δ/2)²)!
  have hsq_gt : τ ^ 2 < ‖a • p₁ + b • p₂ - w‖ ^ 2 := by
    rw [hsq_id, hnw1, hnw2, hn12, hτ_sq]
    set φ₁ := θ₁ - α'
    set φ₂ := θ₂ - α'
    set Δ := θ₂ - θ₁
    have hφ2_eq : φ₂ = φ₁ + Δ := by dsimp [φ₁, φ₂, Δ]; ring
    have hsinψ_lt : Real.sin (ψ / 2) < 1 / 8 := by
      rw [hsin_half, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hcore := sin_chord_convex_gt (φ₁ := φ₁) (φ₂ := φ₂) (Δ := Δ) hψ0 hψ_lt hspan0 hspan1 hφ1_sep hφ2_upper (by dsimp [φ₁, φ₂, Δ]; ring) ha hb hab hsinψ_lt
    have h4r2 : 0 < 4 * r ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hcore h4r2
    linarith
  nlinarith [norm_nonneg (a • p₁ + b • p₂ - w)]

namespace CircleArcDrawing

open scoped Classical in
private noncomputable def Zall {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H) : Finset ℂ :=
  CA.circles.biUnion fun C₁ => (CA.circles.erase C₁).biUnion fun C₂ => circleInterFinset C₁ C₂

open scoped Classical in
private noncomputable def W {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H) : Finset ℂ :=
  V ∪ CA.Zall

open scoped Classical in
private lemma mem_Zall {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    {C₁ C₂ : ℂ × ℝ} (hC1 : C₁ ∈ CA.circles) (hC2 : C₂ ∈ CA.circles) (hne : C₁ ≠ C₂)
    (z : ℂ) (hz1 : ‖z - C₁.1‖ = C₁.2) (hz2 : ‖z - C₂.1‖ = C₂.2) : z ∈ CA.Zall := by
  refine Finset.mem_biUnion.mpr ⟨C₁, hC1, Finset.mem_biUnion.mpr ⟨C₂, Finset.mem_erase.mpr ⟨hne.symm, hC2⟩, ?_⟩⟩
  exact (mem_circleInterFinset_iff hne (CA.hr_pos C₁ hC1) (CA.hr_pos C₂ hC2) z).mpr ⟨hz1, hz2⟩

open scoped Classical in
private noncomputable def Zang {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    (e : CanonEdge H) : Finset ℝ :=
  let C := CA.edgeCircle e
  (CA.Zall.image fun z => CA.θstart e + ang0 ((z - C.1) * Complex.exp (((-CA.θstart e : ℝ) : ℂ) * Complex.I))).filter
    fun θ => CA.θstart e < θ ∧ θ < CA.θstart e + CA.span e ∧
      C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ CA.Zall

private noncomputable def mOf {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    (e : CanonEdge H) : ℕ := (CA.Zang e).card

private noncomputable def embOf {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    (e : CanonEdge H) : Fin (CA.mOf e) ↪o ℝ := (CA.Zang e).orderEmbOfFin rfl

private noncomputable def φOf {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    (e : CanonEdge H) (idx : Fin (CA.mOf e + 2)) : ℝ :=
  if h0 : idx.1 = 0 then CA.θstart e
  else if h1 : idx.1 ≤ CA.mOf e then CA.embOf e ⟨idx.1 - 1, by omega⟩
  else CA.θstart e + CA.span e

private lemma φOf_zero {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    (e : CanonEdge H) : CA.φOf e ⟨0, by omega⟩ = CA.θstart e := by
  simp [CircleArcDrawing.φOf]

private lemma φOf_last {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    (e : CanonEdge H) : CA.φOf e ⟨CA.mOf e + 1, by omega⟩ = CA.θstart e + CA.span e := by
  simp [CircleArcDrawing.φOf]

open scoped Classical in
private lemma φOf_mem_W {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    (e : CanonEdge H) (idx : Fin (CA.mOf e + 2)) :
    (CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp ((CA.φOf e idx : ℂ) * Complex.I) ∈ CA.W := by
  dsimp only [CircleArcDrawing.φOf]
  split_ifs with h0 h1
  · refine Finset.mem_union_left _ ?_
    rcases CA.hends e with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact e.1.1.2
    · rw [h]; exact e.1.2.2
  · refine Finset.mem_union_right _ ?_
    have hm := Finset.orderEmbOfFin_mem (CA.Zang e) rfl ⟨idx.1 - 1, by dsimp [CircleArcDrawing.mOf] at h1; omega⟩
    exact (Finset.mem_filter.mp hm).2.2.2
  · refine Finset.mem_union_left _ ?_
    rcases CA.hends e with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; exact e.1.2.2
    · rw [h]; exact e.1.1.2

open scoped Classical in
private lemma φOf_strictMono {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    (e : CanonEdge H) : StrictMono (CA.φOf e) := by
  intro a b hab
  have hlt : a.1 < b.1 := hab
  have hb := b.2
  dsimp only [CircleArcDrawing.φOf]
  by_cases ha0 : a.1 = 0
  · rw [dite_eq_left ha0, dite_eq_right (by omega : b.1 ≠ 0)]
    by_cases hb1 : b.1 ≤ CA.mOf e
    · rw [dite_eq_left hb1]
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (CA.Zang e) rfl ⟨b.1 - 1, by dsimp [CircleArcDrawing.mOf] at hb1; omega⟩)).2.1
    · rw [dite_eq_right hb1]; linarith [CA.hspan_pos e]
  · rw [dite_eq_right ha0, dite_eq_right (by omega : b.1 ≠ 0)]
    have ha1 : a.1 ≤ CA.mOf e := by omega
    rw [dite_eq_left ha1]
    by_cases hb1 : b.1 ≤ CA.mOf e
    · rw [dite_eq_left hb1]
      exact (CA.embOf e).strictMono (show (⟨a.1 - 1, by omega⟩ : Fin (CA.mOf e)) < ⟨b.1 - 1, by omega⟩ by
        simp only [Fin.lt_def]; omega)
    · rw [dite_eq_right hb1]
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (CA.Zang e) rfl ⟨a.1 - 1, by dsimp [CircleArcDrawing.mOf] at ha1; omega⟩)).2.2.1

private structure TauData {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H) where
  τ : ℝ
  hτ_pos : 0 < τ
  hτ_W : ∀ w₁ ∈ CA.W, ∀ w₂ ∈ CA.W, w₁ ≠ w₂ → 4 * τ < ‖w₁ - w₂‖
  hτ_rad : ∀ C ∈ CA.circles, 8 * τ < C.2
  hτ_miss : ∀ w ∈ CA.W, ∀ C ∈ CA.circles, ‖w - C.1‖ ≠ C.2 → 2 * τ < |‖w - C.1‖ - C.2|

open scoped Classical in
private lemma exists_tauData {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H) :
    Nonempty (TauData CA) := by
  have h1 : ∃ τ₁ > 0, ∀ w₁ ∈ CA.W, ∀ w₂ ∈ CA.W, w₁ ≠ w₂ → 4 * τ₁ < ‖w₁ - w₂‖ := by
    let P := (CA.W ×ˢ CA.W).filter fun p => p.1 ≠ p.2
    by_cases hne : P.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image P (fun p => ‖p.1 - p.2‖) hne
      have hpos : 0 < ‖p₀.1 - p₀.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp₀).2)
      refine ⟨‖p₀.1 - p₀.2‖ / 5, by positivity, fun w₁ hw1 w₂ hw2 hne' => ?_⟩
      have := hmin (w₁, w₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw1, hw2⟩, hne'⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun w₁ hw1 w₂ hw2 hne' =>
        (hne ⟨(w₁, w₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw1, hw2⟩, hne'⟩⟩).elim⟩
  have h2 : ∃ τ₂ > 0, ∀ C ∈ CA.circles, 8 * τ₂ < C.2 := by
    by_cases hne : CA.circles.Nonempty
    · obtain ⟨C₀, hC₀, hmin⟩ := Finset.exists_min_image CA.circles Prod.snd hne
      have hpos : 0 < C₀.2 := CA.hr_pos C₀ hC₀
      refine ⟨C₀.2 / 9, by positivity, fun C hC => ?_⟩
      have := hmin C hC; linarith
    · refine ⟨1, zero_lt_one, fun C hC => (hne ⟨C, hC⟩).elim⟩
  have h3 : ∃ τ₃ > 0, ∀ w ∈ CA.W, ∀ C ∈ CA.circles, ‖w - C.1‖ ≠ C.2 → 2 * τ₃ < |‖w - C.1‖ - C.2| := by
    let P := (CA.W ×ˢ CA.circles).filter fun p => ‖p.1 - p.2.1‖ ≠ p.2.2
    by_cases hne : P.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image P (fun p => |‖p.1 - p.2.1‖ - p.2.2|) hne
      have hpos : 0 < |‖p₀.1 - p₀.2.1‖ - p₀.2.2| :=
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp₀).2)
      refine ⟨|‖p₀.1 - p₀.2.1‖ - p₀.2.2| / 3, by positivity, fun w hw C hC hne' => ?_⟩
      have := hmin (w, C) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hC⟩, hne'⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun w hw C hC hne' =>
        (hne ⟨(w, C), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hC⟩, hne'⟩⟩).elim⟩
  obtain ⟨τ₁, hτ1, h1'⟩ := h1
  obtain ⟨τ₂, hτ2, h2'⟩ := h2
  obtain ⟨τ₃, hτ3, h3'⟩ := h3
  exact ⟨⟨min τ₁ (min τ₂ τ₃), lt_min hτ1 (lt_min hτ2 hτ3),
    fun w₁ hw1 w₂ hw2 hne => by have := h1' w₁ hw1 w₂ hw2 hne; have : min τ₁ (min τ₂ τ₃) ≤ τ₁ := min_le_left _ _; linarith,
    fun C hC => by have := h2' C hC; have : min τ₁ (min τ₂ τ₃) ≤ τ₂ := (min_le_right _ _).trans (min_le_left _ _); linarith,
    fun w hw C hC hne => by have := h3' w hw C hC hne; have : min τ₁ (min τ₂ τ₃) ≤ τ₃ := (min_le_right _ _).trans (min_le_right _ _); linarith⟩⟩

namespace TauData

private noncomputable def ψOf {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (T : TauData CA) (C : ℂ × ℝ) : ℝ :=
  2 * Real.arcsin (T.τ / (2 * C.2))

private noncomputable def subArc {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (T : TauData CA) (e : CanonEdge H) (a : Fin (CA.mOf e + 1)) : Set ℂ :=
  let C := CA.edgeCircle e
  (fun θ : ℝ => C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ''
    Set.Icc (CA.φOf e ⟨a.1, by omega⟩ + T.ψOf C) (CA.φOf e ⟨a.1 + 1, by omega⟩ - T.ψOf C)

open scoped Classical in
private lemma φ_gap {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (T : TauData CA) (e : CanonEdge H) (a : Fin (CA.mOf e + 1)) :
    2 * T.ψOf (CA.edgeCircle e) < CA.φOf e ⟨a.1 + 1, by omega⟩ - CA.φOf e ⟨a.1, by omega⟩ := by
  let C := CA.edgeCircle e
  have hC := CA.hedgeCircle_mem e
  have hr := CA.hr_pos C hC
  have h4 : 4 * T.τ < C.2 := by linarith [T.hτ_rad C hC]
  have hτ_pos := T.hτ_pos
  have hcg := circle_chord_at_pt (c := C.1) (α := 0) hr hτ_pos h4
  have hψ_pos : 0 < T.ψOf C := hcg.1
  have hψ_lt : T.ψOf C < Real.pi / 6 := hcg.2.1
  let p1 := C.1 + (C.2 : ℂ) * Complex.exp ((CA.φOf e ⟨a.1, by omega⟩ : ℂ) * Complex.I)
  let p2 := C.1 + (C.2 : ℂ) * Complex.exp ((CA.φOf e ⟨a.1 + 1, by omega⟩ : ℂ) * Complex.I)
  have hlt_ang : CA.φOf e ⟨a.1, by omega⟩ < CA.φOf e ⟨a.1 + 1, by omega⟩ :=
    CA.φOf_strictMono e (by simp only [Fin.lt_def]; omega)
  have hspan_ab : CA.φOf e ⟨a.1 + 1, by omega⟩ - CA.φOf e ⟨a.1, by omega⟩ < 2 * Real.pi := by
    have hge : CA.θstart e ≤ CA.φOf e ⟨a.1, by omega⟩ := by
      rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
      · have : (⟨a.1, by omega⟩ : Fin (CA.mOf e + 2)) = ⟨0, by omega⟩ := Fin.ext h0.symm
        rw [this, CA.φOf_zero e]
      · exact (CA.φOf_strictMono e (show (⟨0, by omega⟩ : Fin (CA.mOf e + 2)) < ⟨a.1, by omega⟩ by
          simp only [Fin.lt_def]; omega)).le
    have hle : CA.φOf e ⟨a.1 + 1, by omega⟩ ≤ CA.θstart e + CA.span e := by
      rcases eq_or_lt_of_le (show a.1 + 1 ≤ CA.mOf e + 1 by have := a.2; omega) with heq | hlt
      · have : (⟨a.1 + 1, by omega⟩ : Fin (CA.mOf e + 2)) = ⟨CA.mOf e + 1, by omega⟩ := Fin.ext heq
        rw [this, CA.φOf_last e]
      · have := CA.φOf_strictMono e (show (⟨a.1 + 1, by omega⟩ : Fin (CA.mOf e + 2)) < ⟨CA.mOf e + 1, by omega⟩ by
          simp only [Fin.lt_def]; omega)
        have hend : CA.φOf e ⟨CA.mOf e + 1, by omega⟩ = CA.θstart e + CA.span e := by
          exact CA.φOf_last e
        linarith
    linarith [CA.hspan_lt e]
  have hp_ne : p1 ≠ p2 := by
    intro h
    have hexp : Complex.exp ((CA.φOf e ⟨a.1, by omega⟩ : ℂ) * Complex.I) =
        Complex.exp ((CA.φOf e ⟨a.1 + 1, by omega⟩ : ℂ) * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel h)
    have hang := StraightPlanarGraph.coe_angle_eq_of_exp_eq hexp
    have hdiff0 : ((CA.φOf e ⟨a.1 + 1, by omega⟩ - CA.φOf e ⟨a.1, by omega⟩ : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, hang, sub_self]
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    have hm : CA.φOf e ⟨a.1 + 1, by omega⟩ - CA.φOf e ⟨a.1, by omega⟩ ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
      ⟨by linarith, by linarith⟩
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hm ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp hdiff0
    linarith
  have hdist : 4 * T.τ < ‖p2 - p1‖ := T.hτ_W p2 (CA.φOf_mem_W e _) p1 (CA.φOf_mem_W e _) hp_ne.symm
  -- ‖p2 - p1‖ = 2 * C.2 * sin((φ₂ - φ₁)/2) ≤ 2 * C.2 * ((φ₂ - φ₁)/2) = C.2 * (φ₂ - φ₁),
  -- and sin(ψ/2) = T.τ / (2 * C.2), while ψ < π/6 ⇒ sin(ψ) = 2 sin(ψ/2) cos(ψ/2) ≤ 2 sin(ψ/2) = T.τ / C.2 < 2 T.τ / C.2!
  set Δ := CA.φOf e ⟨a.1 + 1, by omega⟩ - CA.φOf e ⟨a.1, by omega⟩
  have hchord_d : ‖p2 - p1‖ = 2 * C.2 * Real.sin (Δ / 2) := by
    have h1 : p2 - p1 = (C.2 : ℂ) * Complex.exp ((CA.φOf e ⟨a.1, by omega⟩ : ℂ) * Complex.I) *
        (Complex.exp ((Δ : ℂ) * Complex.I) - 1) := by
      dsimp only [p1, p2, Δ]
      have he : Complex.exp ((CA.φOf e ⟨a.1 + 1, by omega⟩ : ℂ) * Complex.I) =
          Complex.exp ((CA.φOf e ⟨a.1, by omega⟩ : ℂ) * Complex.I) *
            Complex.exp (((CA.φOf e ⟨a.1 + 1, by omega⟩ - CA.φOf e ⟨a.1, by omega⟩ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he]; ring
    rw [h1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
    have hsin : ‖Complex.exp ((Δ : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (Δ / 2) := by
      have he : Complex.exp ((Δ : ℂ) * Complex.I) - 1 =
          Complex.exp (((Δ / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((Δ / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(Δ / 2) : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have h1' : ((Δ / 2 : ℝ) : ℂ) * Complex.I + ((Δ / 2 : ℝ) : ℂ) * Complex.I = (Δ : ℂ) * Complex.I := by push_cast; ring
        have h2' : ((Δ / 2 : ℝ) : ℂ) * Complex.I + ((-(Δ / 2) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [h1', h2', Complex.exp_zero]
      have hdiff : Complex.exp (((Δ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(Δ / 2) : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.sin (Δ / 2) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [he, hdiff, norm_mul, norm_exp_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg]
      have : 0 ≤ Real.sin (Δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    rw [hsin]; ring
  rw [hchord_d] at hdist
  have hsin_lt : Real.sin (T.ψOf C) < Real.sin (Δ / 2) := by
    have hsin_half : Real.sin (T.ψOf C / 2) = T.τ / (2 * C.2) := by
      dsimp only [TauData.ψOf]; rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      have : T.τ / (2 * C.2) < 1 / 8 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact Real.sin_arcsin (by linarith [div_pos T.hτ_pos (by positivity : 0 < 2 * C.2)]) (by linarith)
    have h2s : Real.sin (T.ψOf C) = 2 * Real.sin (T.ψOf C / 2) * Real.cos (T.ψOf C / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have hle1 : Real.sin (T.ψOf C) ≤ T.τ / C.2 := by
      rw [h2s, hsin_half]
      have hcos := Real.cos_le_one (T.ψOf C / 2)
      have hnn : 0 ≤ 2 * (T.τ / (2 * C.2)) := by positivity
      calc 2 * (T.τ / (2 * C.2)) * Real.cos (T.ψOf C / 2) ≤ 2 * (T.τ / (2 * C.2)) * 1 :=
            mul_le_mul_of_nonneg_left hcos hnn
        _ = T.τ / C.2 := by field_simp
    have hgt : 2 * T.τ / C.2 < Real.sin (Δ / 2) := by
      rw [div_lt_iff₀ hr]; linarith
    have : T.τ / C.2 < 2 * T.τ / C.2 := by rw [div_lt_div_iff_of_pos_right hr]; linarith
    linarith
  rcases le_or_gt (Δ / 2) (Real.pi / 2) with hle | hgt
  · by_contra hle'; push Not at hle'
    have := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ Δ / 2 by linarith [Real.pi_pos])
      (show T.ψOf C ≤ Real.pi / 2 by linarith [Real.pi_pos])
      (show Δ / 2 ≤ T.ψOf C by linarith)
    linarith
  · linarith [Real.pi_pos]

open scoped Classical in
private lemma subArc_ge_tau {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (T : TauData CA) (e : CanonEdge H) (a : Fin (CA.mOf e + 1)) (z : ℂ)
    (hz : z ∈ T.subArc e a) (w : ℂ) (hw : w ∈ CA.W) : T.τ ≤ ‖z - w‖ := by
  obtain ⟨θ, ⟨hθL, hθR⟩, rfl⟩ := hz
  dsimp only
  have hτ_pos := T.hτ_pos
  let C := CA.edgeCircle e
  have hC := CA.hedgeCircle_mem e
  have hr := CA.hr_pos C hC
  by_cases hwC : ‖w - C.1‖ = C.2
  · -- w lies on C: its angle α cannot lie inside (φ(a), φ(a+1)) (otherwise w ∈ CA.Zall or V would be in CA.Zang or forbidden!)
    -- Actually: if w ∈ V, w ∉ openArc e! If w ∈ CA.Zall, its angle in (θstart e, θstart e + span e) IS in CA.Zang e,
    -- so it equals φ(b) for some b, hence is NOT in (φ(a), φ(a+1))!
    -- Therefore angle distance from θ to w is ≥ T.ψOf C, so ‖z - w‖ ≥ 2 r sin(ψ/2) = T.τ!
    have hw_ang_not_in : ∀ θ' ∈ Set.Ioo (CA.φOf e ⟨a.1, by omega⟩) (CA.φOf e ⟨a.1 + 1, by omega⟩),
        C.1 + (C.2 : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) ≠ w := by
      intro θ' hθ' hweq
      have hθ'_in_arc : θ' ∈ Set.Ioo (CA.θstart e) (CA.θstart e + CA.span e) := by
        have hge : CA.θstart e ≤ CA.φOf e ⟨a.1, by omega⟩ := by
          rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
          · have : (⟨a.1, by omega⟩ : Fin (CA.mOf e + 2)) = ⟨0, by omega⟩ := Fin.ext h0.symm
            rw [this, CA.φOf_zero e]
          · exact (CA.φOf_strictMono e (show (⟨0, by omega⟩ : Fin (CA.mOf e + 2)) < ⟨a.1, by omega⟩ by
              simp only [Fin.lt_def]; omega)).le
        have hle : CA.φOf e ⟨a.1 + 1, by omega⟩ ≤ CA.θstart e + CA.span e := by
          rcases eq_or_lt_of_le (show a.1 + 1 ≤ CA.mOf e + 1 by have := a.2; omega) with heq | hlt
          · have : (⟨a.1 + 1, by omega⟩ : Fin (CA.mOf e + 2)) = ⟨CA.mOf e + 1, by omega⟩ := Fin.ext heq
            rw [this, CA.φOf_last e]
          · have := CA.φOf_strictMono e (show (⟨a.1 + 1, by omega⟩ : Fin (CA.mOf e + 2)) < ⟨CA.mOf e + 1, by omega⟩ by
              simp only [Fin.lt_def]; omega)
            have hend : CA.φOf e ⟨CA.mOf e + 1, by omega⟩ = CA.θstart e + CA.span e := by
              exact CA.φOf_last e
            linarith
        exact ⟨lt_of_le_of_lt hge hθ'.1, lt_of_lt_of_le hθ'.2 hle⟩
      rcases Finset.mem_union.mp hw with hwV | hwZ
      · exact CA.hno_vert_on_arc e ⟨w, hwV⟩ θ' hθ'_in_arc hweq
      · -- θ' ∈ CA.Zang e!
        have hθ'_mem : θ' ∈ CA.Zang e := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, hwZ, ?_⟩, hθ'_in_arc.1, hθ'_in_arc.2, hweq ▸ hwZ⟩
          have hdiff : (w - C.1) * Complex.exp (((-CA.θstart e : ℝ) : ℂ) * Complex.I) =
              (C.2 : ℂ) * Complex.exp (((θ' - CA.θstart e : ℝ) : ℂ) * Complex.I) := by
            rw [← hweq]; dsimp only [C]
            have he : Complex.exp ((θ' : ℂ) * Complex.I) * Complex.exp (((-CA.θstart e : ℝ) : ℂ) * Complex.I) =
                Complex.exp (((θ' - CA.θstart e : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            linear_combination (C.2 : ℂ) * he
          rw [hdiff]
          have hne_z : (C.2 : ℂ) * Complex.exp (((θ' - CA.θstart e : ℝ) : ℂ) * Complex.I) ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (exp_mul_I_ne_zero _)
          have hang : ((ang0 ((C.2 : ℂ) * Complex.exp (((θ' - CA.θstart e : ℝ) : ℂ) * Complex.I)) : ℝ) : Real.Angle) =
              ((θ' - CA.θstart e : ℝ) : Real.Angle) := by
            apply StraightPlanarGraph.coe_angle_eq_of_exp_eq
            rw [exp_ang0_eq_unitDir hne_z, unitDir_smul_pos hr]
            unfold unitDir; rw [norm_exp_mul_I, Complex.ofReal_one, div_one]
          have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
          have hm1 : ang0 ((C.2 : ℂ) * Complex.exp (((θ' - CA.θstart e : ℝ) : ℂ) * Complex.I)) ∈ Set.Ico 0 (0 + 2 * Real.pi) := by
            simpa using ang0_mem_Ico _
          have hm2 : θ' - CA.θstart e ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
            ⟨by linarith [hθ'_in_arc.1], by linarith [hθ'_in_arc.2, CA.hspan_lt e]⟩
          have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hm1 hm2).mp hang
          linarith
        -- Since θ' ∈ CA.Zang e, θ' = CA.embOf e idx for some idx : Fin (CA.mOf e), so θ' = CA.φOf e ⟨idx.1 + 1, _⟩!
        have hmem_rng : θ' ∈ Set.range ((CA.Zang e).orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hθ'_mem
        obtain ⟨idx, hidx⟩ := hmem_rng
        have hidx_lt : idx.1 < CA.mOf e := idx.2
        have hφ_idx : CA.φOf e ⟨idx.1 + 1, by omega⟩ = θ' := by
          dsimp only [CircleArcDrawing.φOf]
          rw [dite_eq_right (Nat.succ_ne_zero idx.1), dite_eq_left (show idx.1 + 1 ≤ CA.mOf e by omega)]
          dsimp only [CircleArcDrawing.embOf]
          exact (congr_arg (fun k => ((CA.Zang e).orderEmbOfFin rfl) k) (Fin.ext (by dsimp))).trans hidx
        rcases lt_trichotomy (idx.1 + 1) a.1 with h1 | h2 | h3
        · have := CA.φOf_strictMono e (show (⟨idx.1 + 1, by omega⟩ : Fin (CA.mOf e + 2)) < ⟨a.1, by omega⟩ by simp only [Fin.lt_def]; omega)
          linarith [hθ'.1]
        · rw [← hφ_idx, show (⟨idx.1 + 1, by omega⟩ : Fin (CA.mOf e + 2)) = ⟨a.1, by omega⟩ from Fin.ext h2] at hθ'
          exact (lt_irrefl _ hθ'.1).elim
        · rcases eq_or_lt_of_le (show a.1 + 1 ≤ idx.1 + 1 by omega) with heq | hlt
          · rw [← hφ_idx, show (⟨idx.1 + 1, by omega⟩ : Fin (CA.mOf e + 2)) = ⟨a.1 + 1, by omega⟩ from Fin.ext heq.symm] at hθ'
            exact (lt_irrefl _ hθ'.2).elim
          · have := CA.φOf_strictMono e (show (⟨a.1 + 1, by omega⟩ : Fin (CA.mOf e + 2)) < ⟨idx.1 + 1, by omega⟩ by simp only [Fin.lt_def]; omega)
            linarith [hθ'.2]
    -- Now find the representative angle αw of w closest to θ: |θ - αw| ≤ π!
    have hw_ne : w - C.1 ≠ 0 := by intro h; rw [h, norm_zero] at hwC; linarith
    let α₀ := ang0 (w - C.1)
    have hw_form : w = C.1 + (C.2 : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I) := by
      rw [exp_ang0_eq_unitDir hw_ne]; unfold unitDir
      rw [hwC, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]; ring
    let k_int : ℤ := ⌊(θ - α₀ + Real.pi) / (2 * Real.pi)⌋
    let αw := α₀ + (k_int : ℝ) * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hdiff_ge : -Real.pi ≤ θ - αw := by
      have hfl := Int.floor_le ((θ - α₀ + Real.pi) / (2 * Real.pi))
      have hmul := (le_div_iff₀ h2pi_pos).mp hfl
      dsimp only [αw, k_int]; linarith
    have hdiff_le : θ - αw ≤ Real.pi := by
      have hfl := Int.lt_floor_add_one ((θ - α₀ + Real.pi) / (2 * Real.pi))
      have hmul := (div_lt_iff₀ h2pi_pos).mp hfl
      have hdist : ((k_int : ℝ) + 1) * (2 * Real.pi) = (k_int : ℝ) * (2 * Real.pi) + 2 * Real.pi := by ring
      dsimp only [αw, k_int] at hdist ⊢; linarith
    have hw_form' : w = C.1 + (C.2 : ℂ) * Complex.exp ((αw : ℂ) * Complex.I) := by
      rw [hw_form]; congr 2
      apply StraightPlanarGraph.exp_eq_exp_of_coe_angle_eq
      dsimp only [αw]
      rw [Real.Angle.coe_add, show ((k_int : ℝ) * (2 * Real.pi)) = (k_int : ℤ) • (2 * Real.pi) by rw [zsmul_eq_mul]]
      change (α₀ : AddCircle (2 * Real.pi)) = (α₀ : AddCircle (2 * Real.pi)) + (((k_int : ℤ) • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi))
      rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    have hψ_le_abs : T.ψOf C ≤ |θ - αw| := by
      by_contra hlt; push Not at hlt
      rw [abs_lt] at hlt
      exact hw_ang_not_in αw ⟨by linarith, by linarith⟩ hw_form'.symm
    -- Now ‖z - w‖ = 2 * C.2 * sin(|θ - αw| / 2) ≥ 2 * C.2 * sin(T.ψOf C / 2) = T.τ!
    have h4 : 4 * T.τ < C.2 := by linarith [T.hτ_rad C hC]
    have hcg := circle_chord_at_pt (c := C.1) (α := αw) hr T.hτ_pos h4
    have hψ_pos : 0 < T.ψOf C := hcg.1
    have hsin_half : Real.sin (T.ψOf C / 2) = T.τ / (2 * C.2) := by
      dsimp only [TauData.ψOf]; rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      have : T.τ / (2 * C.2) < 1 / 8 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact Real.sin_arcsin (by linarith [div_pos T.hτ_pos (by positivity : 0 < 2 * C.2)]) (by linarith)
    have hnorm_eq : ‖C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w‖ =
        2 * C.2 * Real.sin (|θ - αw| / 2) := by
      rw [hw_form']
      have hsq : ‖(C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          (C.1 + (C.2 : ℂ) * Complex.exp ((αw : ℂ) * Complex.I))‖ =
          2 * C.2 * |Real.sin ((θ - αw) / 2)| := by
        have h1 : (C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
            (C.1 + (C.2 : ℂ) * Complex.exp ((αw : ℂ) * Complex.I)) =
            (C.2 : ℂ) * Complex.exp ((((θ + αw) / 2 : ℝ) : ℂ) * Complex.I) *
              (Complex.exp ((((θ - αw) / 2 : ℝ) : ℂ) * Complex.I) -
                Complex.exp (((-((θ - αw) / 2) : ℝ) : ℂ) * Complex.I)) := by
          rw [mul_sub, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
          have ha1 : (((θ + αw) / 2 : ℝ) : ℂ) * Complex.I + (((θ - αw) / 2 : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by push_cast; ring
          have ha2 : (((θ + αw) / 2 : ℝ) : ℂ) * Complex.I + (((-((θ - αw) / 2) : ℝ) : ℂ) * Complex.I) = (αw : ℂ) * Complex.I := by push_cast; ring
          rw [ha1, ha2]; ring
        have hdiff : Complex.exp ((((θ - αw) / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-((θ - αw) / 2) : ℝ) : ℂ) * Complex.I) =
            ((2 * Real.sin ((θ - αw) / 2) : ℝ) : ℂ) * Complex.I := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        rw [h1, hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          norm_exp_mul_I, mul_one, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      rw [hsq]
      have habs_sin : |Real.sin ((θ - αw) / 2)| = Real.sin (|θ - αw| / 2) := by
        rcases le_or_gt 0 (θ - αw) with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
        · rw [abs_of_neg h0, show -(θ - αw) / 2 = -((θ - αw) / 2) by ring, Real.sin_neg,
            abs_of_nonpos (by
              have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -((θ - αw) / 2) by linarith) (by linarith)
              rw [Real.sin_neg] at this; linarith)]
      rw [habs_sin]
    rw [hnorm_eq]
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ T.ψOf C / 2 by linarith [hψ_pos, Real.pi_pos])
      (show |θ - αw| / 2 ≤ Real.pi / 2 by have := abs_le.mpr ⟨hdiff_ge, hdiff_le⟩; linarith)
      (show T.ψOf C / 2 ≤ |θ - αw| / 2 by linarith)
    have : T.τ = 2 * C.2 * Real.sin (T.ψOf C / 2) := by rw [hsin_half]; field_simp
    nlinarith
  · -- w does not lie on C: |‖w - C.1‖ - C.2| > 2 T.τ, so by triangle inequality ‖z - w‖ > 2 T.τ > T.τ!
    have hmiss := T.hτ_miss w hw C hC hwC
    set z0 := C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hzC : ‖z0 - C.1‖ = C.2 := by
      dsimp only [z0]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
    have htri : |‖w - C.1‖ - C.2| ≤ ‖z0 - w‖ := by
      rw [← hzC]
      have h1 : ‖w - C.1‖ - ‖z0 - C.1‖ ≤ ‖z0 - w‖ := by
        have : w - C.1 = -(z0 - w) + (z0 - C.1) := by ring
        rw [this]; linarith [norm_add_le (-(z0 - w)) (z0 - C.1), norm_neg (z0 - w)]
      have h2 : ‖z0 - C.1‖ - ‖w - C.1‖ ≤ ‖z0 - w‖ := by
        have : z0 - C.1 = (z0 - w) + (w - C.1) := by ring
        rw [this]; linarith [norm_add_le (z0 - w) (w - C.1)]
      exact abs_le.mpr ⟨by linarith, h1⟩
    linarith

open scoped Classical in
private lemma subArc_disj {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (T : TauData CA) (e₁ e₂ : CanonEdge H) (a₁ : Fin (CA.mOf e₁ + 1)) (a₂ : Fin (CA.mOf e₂ + 1))
    (hneC : CA.edgeCircle e₁ ≠ CA.edgeCircle e₂) : Disjoint (T.subArc e₁ a₁) (T.subArc e₂ a₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨θ₁, _, rfl⟩ := hz1
  obtain ⟨θ₂, _, hzeq⟩ := hz2
  dsimp only at hzeq
  have hτ_pos := T.hτ_pos
  let C₁ := CA.edgeCircle e₁; let C₂ := CA.edgeCircle e₂
  have hn1 : ‖C₁.1 + (C₁.2 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) - C₁.1‖ = C₁.2 := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (CA.hr_pos C₁ (CA.hedgeCircle_mem e₁)).le, norm_exp_mul_I, mul_one]
  have hn2 : ‖C₁.1 + (C₁.2 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) - C₂.1‖ = C₂.2 := by
    rw [← hzeq, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (CA.hr_pos C₂ (CA.hedgeCircle_mem e₂)).le, norm_exp_mul_I, mul_one]
  have hzW : C₁.1 + (C₁.2 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) ∈ CA.W :=
    Finset.mem_union_right _ (CA.mem_Zall (CA.hedgeCircle_mem e₁) (CA.hedgeCircle_mem e₂) hneC _ hn1 hn2)
  have hge := T.subArc_ge_tau e₁ a₁ _ ⟨θ₁, ‹_›, rfl⟩ _ hzW
  rw [sub_self, norm_zero] at hge
  linarith

end TauData

private structure SubdivData {V : Finset ℂ} {H : SimpleGraph V} (CA : CircleArcDrawing V H)
    extends TauData CA where
  δ : ℝ
  hδ_pos : 0 < δ
  hδ_sep : ∀ (e₁ e₂ : CanonEdge H) (a₁ : Fin (CA.mOf e₁ + 1)) (a₂ : Fin (CA.mOf e₂ + 1)),
    CA.edgeCircle e₁ ≠ CA.edgeCircle e₂ →
    ∀ z₁ ∈ toTauData.subArc e₁ a₁, ∀ z₂ ∈ toTauData.subArc e₂ a₂, δ ≤ ‖z₁ - z₂‖
  M : ℕ
  hM8 : 8 ≤ M
  hM_small : ∀ C ∈ CA.circles, C.2 * (2 * Real.pi / (M : ℝ)) < min (δ / 3) τ

open scoped Classical in
private lemma TauData.exists_subdivData {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (T : TauData CA) : Nonempty (SubdivData CA) := by
  have hδ_ex : ∃ δ > 0, ∀ (e₁ e₂ : CanonEdge H) (a₁ : Fin (CA.mOf e₁ + 1)) (a₂ : Fin (CA.mOf e₂ + 1)),
      CA.edgeCircle e₁ ≠ CA.edgeCircle e₂ →
      ∀ z₁ ∈ T.subArc e₁ a₁, ∀ z₂ ∈ T.subArc e₂ a₂, δ ≤ ‖z₁ - z₂‖ := by
    let SubIdx : Type := Σ e : CanonEdge H, Fin (CA.mOf e + 1)
    have hpair_sep : ∀ (p₁ p₂ : SubIdx), CA.edgeCircle p₁.1 ≠ CA.edgeCircle p₂.1 →
        ∃ d > 0, ∀ z₁ ∈ T.subArc p₁.1 p₁.2, ∀ z₂ ∈ T.subArc p₂.1 p₂.2, d ≤ ‖z₁ - z₂‖ := by
      intro p₁ p₂ hne
      have hc1 : IsCompact (T.subArc p₁.1 p₁.2) := isCompact_Icc.image (by fun_prop)
      have hc2 : IsCompact (T.subArc p₂.1 p₂.2) := isCompact_Icc.image (by fun_prop)
      have hne1 : (T.subArc p₁.1 p₁.2).Nonempty := ⟨_, ⟨_, ⟨le_rfl, by linarith [T.φ_gap p₁.1 p₁.2]⟩, rfl⟩⟩
      have hne2 : (T.subArc p₂.1 p₂.2).Nonempty := ⟨_, ⟨_, ⟨le_rfl, by linarith [T.φ_gap p₂.1 p₂.2]⟩, rfl⟩⟩
      obtain ⟨⟨z₁₀, z₂₀⟩, ⟨hz1, hz2⟩, hmin⟩ := (hc1.prod hc2).exists_isMinOn (hne1.prod hne2)
        (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousOn
      have hne_z : z₁₀ ≠ z₂₀ := fun h => Set.disjoint_left.mp (T.subArc_disj p₁.1 p₂.1 p₁.2 p₂.2 hne) hz1 (h ▸ hz2)
      refine ⟨‖z₁₀ - z₂₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne_z), fun z₁ hz1' z₂ hz2' => ?_⟩
      simpa using hmin (show (z₁, z₂) ∈ T.subArc p₁.1 p₁.2 ×ˢ T.subArc p₂.1 p₂.2 from ⟨hz1', hz2'⟩)
    let P := (Finset.univ : Finset (SubIdx × SubIdx)).filter fun q => CA.edgeCircle q.1.1 ≠ CA.edgeCircle q.2.1
    by_cases hne : P.Nonempty
    · let dFn : SubIdx × SubIdx → ℝ := fun q =>
        if h : CA.edgeCircle q.1.1 ≠ CA.edgeCircle q.2.1 then Classical.choose (hpair_sep q.1 q.2 h) else 1
      obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image P dFn hne
      have hpos : 0 < dFn q₀ := by
        dsimp only [dFn]; rw [dite_eq_left (Finset.mem_filter.mp hq₀).2]
        exact (Classical.choose_spec (hpair_sep q₀.1 q₀.2 (Finset.mem_filter.mp hq₀).2)).1
      refine ⟨dFn q₀, hpos, fun e₁ e₂ a₁ a₂ hne' z₁ hz1 z₂ hz2 => ?_⟩
      have hle1 : dFn q₀ ≤ dFn (⟨e₁, a₁⟩, ⟨e₂, a₂⟩) :=
        hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
      have hle2 : dFn (⟨e₁, a₁⟩, ⟨e₂, a₂⟩) ≤ ‖z₁ - z₂‖ := by
        dsimp only [dFn]; rw [dite_eq_left hne']
        exact (Classical.choose_spec (hpair_sep ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ hne')).2 z₁ hz1 z₂ hz2
      linarith
    · refine ⟨1, zero_lt_one, fun e₁ e₂ a₁ a₂ hne' _ _ _ _ =>
        (hne ⟨(⟨e₁, a₁⟩, ⟨e₂, a₂⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_sep⟩ := hδ_ex
  -- Choose M : ℕ ≥ 8 so that for every C ∈ CA.circles, C.2 * (2π / M) < min (δ / 3) T.τ
  have hM_ex : ∃ M : ℕ, 8 ≤ M ∧ ∀ C ∈ CA.circles, C.2 * (2 * Real.pi / (M : ℝ)) < min (δ / 3) T.τ := by
    have hRmax : ∃ R > 0, ∀ C ∈ CA.circles, C.2 ≤ R := by
      by_cases hne : CA.circles.Nonempty
      · obtain ⟨C₀, hC₀, hmax⟩ := Finset.exists_max_image CA.circles Prod.snd hne
        exact ⟨C₀.2, CA.hr_pos C₀ hC₀, fun C hC => hmax C hC⟩
      · exact ⟨1, zero_lt_one, fun C hC => (hne ⟨C, hC⟩).elim⟩
    obtain ⟨R, hR, hRle⟩ := hRmax
    let η := min (δ / 3) T.τ
    have hη : 0 < η := lt_min (by positivity) T.hτ_pos
    obtain ⟨M0, hM0⟩ := exists_nat_gt (R * (2 * Real.pi) / η)
    refine ⟨max 8 M0, le_max_left _ _, fun C hC => ?_⟩
    have hMpos : (0 : ℝ) < (max 8 M0 : ℕ) := by exact_mod_cast (show 0 < max 8 M0 by omega)
    have hMgt : R * (2 * Real.pi) / η < ((max 8 M0 : ℕ) : ℝ) :=
      lt_of_lt_of_le hM0 (by exact_mod_cast le_max_right 8 M0)
    have h1 : R * (2 * Real.pi) < ((max 8 M0 : ℕ) : ℝ) * η := (div_lt_iff₀ hη).mp hMgt
    have h2 : C.2 * (2 * Real.pi) ≤ R * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (hRle C hC) (by positivity)
    rw [mul_div_assoc', div_lt_iff₀ hMpos]
    linarith
  obtain ⟨M, hM8, hM_small⟩ := hM_ex
  exact ⟨⟨T, δ, hδ_pos, hδ_sep, M, hM8, hM_small⟩⟩

namespace SubdivData

private noncomputable def K {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) : ℕ :=
  2 + CA.mOf e + (CA.mOf e + 1) * S.M

private lemma K_eq {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) :
    S.K e = 1 + (S.M + 1) * (CA.mOf e + 1) := by
  dsimp [SubdivData.K]; ring

private lemma K_sub_two {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) :
    S.K e - 2 = CA.mOf e * (S.M + 1) + S.M := by
  have h : S.K e = 2 + (CA.mOf e * (S.M + 1) + S.M) := by dsimp [SubdivData.K]; ring
  omega

private noncomputable def θseq {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) (r : Fin (S.K e + 1)) : ℝ :=
  let C := CA.edgeCircle e
  if h0 : r.1 = 0 then CA.θstart e
  else if hK : r.1 = S.K e then CA.θstart e + CA.span e
  else
    let q := (r.1 - 1) / (S.M + 1)
    let rem := (r.1 - 1) % (S.M + 1)
    have hq : q < CA.mOf e + 1 := by
      have hr2 := r.2; have hKeq := S.K_eq e
      exact Nat.div_lt_of_lt_mul (by omega)
    let L := CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf C
    let R := CA.φOf e ⟨q + 1, by omega⟩ - S.toTauData.ψOf C
    L + ((rem : ℝ) / (S.M : ℝ)) * (R - L)

private lemma θseq_zero {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) :
    S.θseq e ⟨0, by omega⟩ = CA.θstart e := by
  simp [SubdivData.θseq]

private lemma θseq_last {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) :
    S.θseq e ⟨S.K e, by omega⟩ = CA.θstart e + CA.span e := by
  have hne : S.K e ≠ 0 := by dsimp [SubdivData.K]; omega
  simp [SubdivData.θseq, hne]

open scoped Classical in
private lemma θseq_mono {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) : StrictMono (S.θseq e) := by
  let C := CA.edgeCircle e
  have hC := CA.hedgeCircle_mem e
  have hτ_pos := S.hτ_pos
  have hcg := circle_chord_at_pt (c := C.1) (α := 0) (CA.hr_pos C hC) hτ_pos (by linarith [S.hτ_rad C hC])
  have hψ_pos : 0 < S.toTauData.ψOf C := hcg.1
  have hMpos : (0 : ℝ) < (S.M : ℝ) := by exact_mod_cast (show 0 < S.M by have := S.hM8; omega)
  suffices hstep : ∀ (r : ℕ) (hr : r < S.K e), S.θseq e ⟨r, by omega⟩ < S.θseq e ⟨r + 1, by omega⟩ by
    intro a b hab
    have hlt : a.1 < b.1 := hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    induction d generalizing a b with
    | zero =>
      have : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hstep a.1 (by have := b.2; omega)
    | succ d ih =>
      have hm : a.1 + 1 < S.K e + 1 := by have := b.2; omega
      exact (hstep a.1 (by have := b.2; omega)).trans
        (ih (a := ⟨a.1 + 1, hm⟩) (b := b) (by simp only [Fin.lt_def]; omega) (by dsimp; omega) (by dsimp; omega))
  intro r hr
  dsimp only [SubdivData.θseq]
  by_cases hr0 : r = 0
  · subst hr0
    have hne1 : (1 : ℕ) ≠ S.K e := by dsimp [SubdivData.K]; omega
    rw [dite_eq_left rfl, dite_eq_right (by norm_num : (1 : ℕ) ≠ 0), dite_eq_right hne1]
    simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_div, zero_mul, add_zero]
    rw [CA.φOf_zero e]; linarith
  · by_cases hr1 : r + 1 = S.K e
    · rw [dite_eq_right hr0, dite_eq_right (by omega : r ≠ S.K e), dite_eq_right (by omega : r + 1 ≠ 0), dite_eq_left hr1]
      have hr_sub : r - 1 = (S.M + 1) * CA.mOf e + S.M := by
        have hK2 := S.K_sub_two e; rw [Nat.mul_comm] at hK2; omega
      have hq_eq : (r - 1) / (S.M + 1) = CA.mOf e := by
        rw [hr_sub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hrem_eq : (r - 1) % (S.M + 1) = S.M := by
        rw [hr_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [hq_eq, hrem_eq, div_self hMpos.ne', one_mul, add_sub_cancel]
      rw [CA.φOf_last e]; linarith
    · rw [dite_eq_right hr0, dite_eq_right (by omega : r ≠ S.K e), dite_eq_right (by omega : r + 1 ≠ 0), dite_eq_right hr1]
      set q := (r - 1) / (S.M + 1)
      set rem := (r - 1) % (S.M + 1)
      have hq_lt : q < CA.mOf e + 1 := Nat.div_lt_of_lt_mul (by have := S.K_eq e; omega)
      by_cases hrem : rem < S.M
      · have hr_eq : r = (S.M + 1) * q + (rem + 1) := by
          have h1 := Nat.div_add_mod (r - 1) (S.M + 1)
          change (S.M + 1) * q + rem = r - 1 at h1; omega
        have hq1 : r / (S.M + 1) = q := by
          rw [hr_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hrem1 : r % (S.M + 1) = rem + 1 := by
          rw [hr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [show r + 1 - 1 = r by omega, hq1, hrem1, Nat.cast_add, Nat.cast_one]
        have hgap := S.toTauData.φ_gap e ⟨q, hq_lt⟩
        have hRL : 0 < (CA.φOf e ⟨q + 1, by omega⟩ - S.toTauData.ψOf C) - (CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf C) := by linarith
        have hfrac : (rem : ℝ) / (S.M : ℝ) < ((rem : ℝ) + 1) / (S.M : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hMpos]; linarith
        nlinarith
      · have hrem_eq : rem = S.M := by have := Nat.mod_lt (r - 1) (by omega : 0 < S.M + 1); omega
        have hr_eq : r = (S.M + 1) * (q + 1) + 0 := by
          have h1 := Nat.div_add_mod (r - 1) (S.M + 1)
          change (S.M + 1) * q + rem = r - 1 at h1
          have h2 : (S.M + 1) * (q + 1) = (S.M + 1) * q + (S.M + 1) := by ring
          omega
        have hq1 : r / (S.M + 1) = q + 1 := by
          rw [hr_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hrem1 : r % (S.M + 1) = 0 := by
          rw [hr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [show r + 1 - 1 = r by omega, hq1, hrem1, hrem_eq, div_self hMpos.ne',
          one_mul, add_sub_cancel, Nat.cast_zero, zero_div, zero_mul, add_zero]
        linarith

open scoped Classical in
private lemma θseq_bounds {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) (r : Fin (S.K e + 1)) :
    CA.θstart e ≤ S.θseq e r ∧ S.θseq e r ≤ CA.θstart e + CA.span e := by
  have h0 := S.θseq_zero e
  have hK := S.θseq_last e
  exact ⟨h0 ▸ (S.θseq_mono e).monotone (show (⟨0, by omega⟩ : Fin (S.K e + 1)) ≤ r from Fin.zero_le r),
         hK ▸ (S.θseq_mono e).monotone (show r ≤ ⟨S.K e, by omega⟩ from Nat.le_of_lt_succ r.2)⟩

open scoped Classical in
private lemma θseq_step_lt {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) (s : Fin (S.K e)) :
    S.θseq e ⟨s.1 + 1, by omega⟩ - S.θseq e ⟨s.1, by omega⟩ < Real.pi / 2 := by
  let C := CA.edgeCircle e
  have hC := CA.hedgeCircle_mem e
  have hτ_pos := S.hτ_pos
  have hcg := circle_chord_at_pt (c := C.1) (α := 0) (CA.hr_pos C hC) hτ_pos (by linarith [S.hτ_rad C hC])
  have hψ_pos : 0 < S.toTauData.ψOf C := hcg.1
  have hψ_lt : S.toTauData.ψOf C < Real.pi / 6 := hcg.2.1
  have hMpos : (0 : ℝ) < (S.M : ℝ) := by exact_mod_cast (show 0 < S.M by have := S.hM8; omega)
  dsimp only [SubdivData.θseq]
  by_cases hs0 : s.1 = 0
  · have hne1 : (1 : ℕ) ≠ S.K e := by dsimp [SubdivData.K]; omega
    rw [dite_eq_left hs0, dite_eq_right (by omega : s.1 + 1 ≠ 0), dite_eq_right (by omega : s.1 + 1 ≠ S.K e)]
    simp only [hs0, Nat.add_sub_cancel, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_div, zero_mul, add_zero]
    rw [CA.φOf_zero e]; linarith [Real.pi_pos]
  · by_cases hs1 : s.1 + 1 = S.K e
    · rw [dite_eq_right hs0, dite_eq_right (by omega : s.1 ≠ S.K e), dite_eq_right (by omega : s.1 + 1 ≠ 0), dite_eq_left hs1]
      have hs_sub : s.1 - 1 = (S.M + 1) * CA.mOf e + S.M := by
        have hK2 := S.K_sub_two e; rw [Nat.mul_comm] at hK2; omega
      have hq_eq : (s.1 - 1) / (S.M + 1) = CA.mOf e := by
        rw [hs_sub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hrem_eq : (s.1 - 1) % (S.M + 1) = S.M := by
        rw [hs_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [hq_eq, hrem_eq, div_self hMpos.ne', one_mul, add_sub_cancel]
      rw [CA.φOf_last e]; linarith [Real.pi_pos]
    · rw [dite_eq_right hs0, dite_eq_right (by omega : s.1 ≠ S.K e), dite_eq_right (by omega : s.1 + 1 ≠ 0), dite_eq_right hs1]
      set q := (s.1 - 1) / (S.M + 1)
      set rem := (s.1 - 1) % (S.M + 1)
      have hq_lt : q < CA.mOf e + 1 := Nat.div_lt_of_lt_mul (by have := s.2; have := S.K_eq e; omega)
      by_cases hrem : rem < S.M
      · have hs_eq : s.1 = (S.M + 1) * q + (rem + 1) := by
          have h1 := Nat.div_add_mod (s.1 - 1) (S.M + 1)
          change (S.M + 1) * q + rem = s.1 - 1 at h1; omega
        have hq1 : s.1 / (S.M + 1) = q := by
          rw [hs_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hrem1 : s.1 % (S.M + 1) = rem + 1 := by
          rw [hs_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [show s.1 + 1 - 1 = s.1 by omega, hq1, hrem1, Nat.cast_add, Nat.cast_one]
        have hdiff : (CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf C + (((rem : ℝ) + 1) / (S.M : ℝ)) *
            ((CA.φOf e ⟨q + 1, by omega⟩ - S.toTauData.ψOf C) - (CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf C))) -
            (CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf C + ((rem : ℝ) / (S.M : ℝ)) *
              ((CA.φOf e ⟨q + 1, by omega⟩ - S.toTauData.ψOf C) - (CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf C))) =
            ((CA.φOf e ⟨q + 1, by omega⟩ - S.toTauData.ψOf C) - (CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf C)) / (S.M : ℝ) := by
          field_simp; ring
        rw [hdiff]
        have hle_2pi : (CA.φOf e ⟨q + 1, by omega⟩ - S.toTauData.ψOf C) - (CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf C) < 2 * Real.pi := by
          have hge : CA.θstart e ≤ CA.φOf e ⟨q, by omega⟩ := by rw [← CA.φOf_zero e]; exact (CA.φOf_strictMono e).monotone (by simp only [Fin.le_def]; exact Nat.zero_le _)
          have hle : CA.φOf e ⟨q + 1, by omega⟩ ≤ CA.θstart e + CA.span e := by
            have := (CA.φOf_strictMono e).monotone (show (⟨q + 1, by omega⟩ : Fin (CA.mOf e + 2)) ≤ ⟨CA.mOf e + 1, by omega⟩ by
              simp only [Fin.le_def]; omega)
            rw [CA.φOf_last e] at this
            exact this
          linarith [CA.hspan_lt e]
        have hMge8 : (8 : ℝ) ≤ (S.M : ℝ) := by exact_mod_cast S.hM8
        rw [div_lt_iff₀ hMpos]; nlinarith [Real.pi_pos]
      · have hrem_eq : rem = S.M := by have := Nat.mod_lt (s.1 - 1) (by omega : 0 < S.M + 1); omega
        have hs_eq : s.1 = (S.M + 1) * (q + 1) + 0 := by
          have h1 := Nat.div_add_mod (s.1 - 1) (S.M + 1)
          change (S.M + 1) * q + rem = s.1 - 1 at h1
          have h2 : (S.M + 1) * (q + 1) = (S.M + 1) * q + (S.M + 1) := by ring
          omega
        have hq1 : s.1 / (S.M + 1) = q + 1 := by
          rw [hs_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hrem1 : s.1 % (S.M + 1) = 0 := by
          rw [hs_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [show s.1 + 1 - 1 = s.1 by omega, hq1, hrem1, hrem_eq, div_self hMpos.ne',
          one_mul, add_sub_cancel, Nat.cast_zero, zero_div, zero_mul, add_zero]
        linarith [Real.pi_pos]

open scoped Classical in
private noncomputable def rawArc {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) :
    PolyArc ((CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp ((CA.θstart e : ℂ) * Complex.I))
            ((CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp (((CA.θstart e + CA.span e : ℝ) : ℂ) * Complex.I)) :=
  let C := CA.edgeCircle e
  have hC := CA.hedgeCircle_mem e
  have hr := CA.hr_pos C hC
  { k := S.K e
    hk := by dsimp [SubdivData.K]; omega
    pts := fun r => C.1 + (C.2 : ℂ) * Complex.exp ((S.θseq e r : ℂ) * Complex.I)
    hstart := by rw [S.θseq_zero e]
    hend := by rw [S.θseq_last e]
    hinj := fun a b hab => by
      have hexp : Complex.exp ((S.θseq e a : ℂ) * Complex.I) = Complex.exp ((S.θseq e b : ℂ) * Complex.I) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel hab)
      have hang := StraightPlanarGraph.coe_angle_eq_of_exp_eq hexp
      have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
      have ha := S.θseq_bounds e a; have hb := S.θseq_bounds e b
      have hma : S.θseq e a - CA.θstart e ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
        ⟨by linarith, by linarith [CA.hspan_lt e]⟩
      have hmb : S.θseq e b - CA.θstart e ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
        ⟨by linarith, by linarith [CA.hspan_lt e]⟩
      have hsub : ((S.θseq e a - CA.θstart e : ℝ) : Real.Angle) = ((S.θseq e b - CA.θstart e : ℝ) : Real.Angle) := by
        rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hang]
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hma hmb).mp hsub
      exact (S.θseq_mono e).injective (by linarith)
    hno_pt_on_seg := fun i j hm => by
      -- Any point in openSegment of a chord of ∂B(C.1, C.2) has ‖p - C.1‖ < C.2, whereas pts j has ‖· - C.1‖ = C.2!
      have hlt_step : 0 < S.θseq e ⟨i.1 + 1, by omega⟩ - S.θseq e ⟨i.1, by omega⟩ :=
        sub_pos.mpr (S.θseq_mono e (by simp only [Fin.lt_def]; omega))
      have hlt_pi2 := S.θseq_step_lt e i
      rw [openSegment_symm] at hm
      have hrew : S.θseq e ⟨i.1, by omega⟩ = S.θseq e ⟨i.1 + 1, by omega⟩ - (S.θseq e ⟨i.1 + 1, by omega⟩ - S.θseq e ⟨i.1, by omega⟩) := by ring
      rw [hrew] at hm
      have hball := (chord_openSegment_ball_and_angle hr hlt_step hlt_pi2 hm).1
      have hnorm : ‖(C.1 + (C.2 : ℂ) * Complex.exp ((S.θseq e j : ℂ) * Complex.I)) - C.1‖ = C.2 := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
      linarith
    hdisj_seg := fun i j hij => by
      rw [Set.disjoint_left]; intro z hzi hzj
      have hlt_i : 0 < S.θseq e ⟨i.1 + 1, by omega⟩ - S.θseq e ⟨i.1, by omega⟩ :=
        sub_pos.mpr (S.θseq_mono e (by simp only [Fin.lt_def]; omega))
      have hlt_j : 0 < S.θseq e ⟨j.1 + 1, by omega⟩ - S.θseq e ⟨j.1, by omega⟩ :=
        sub_pos.mpr (S.θseq_mono e (by simp only [Fin.lt_def]; omega))
      rw [openSegment_symm] at hzi hzj
      have hri : S.θseq e ⟨i.1, by omega⟩ = S.θseq e ⟨i.1 + 1, by omega⟩ - (S.θseq e ⟨i.1 + 1, by omega⟩ - S.θseq e ⟨i.1, by omega⟩) := by ring
      have hrj : S.θseq e ⟨j.1, by omega⟩ = S.θseq e ⟨j.1 + 1, by omega⟩ - (S.θseq e ⟨j.1 + 1, by omega⟩ - S.θseq e ⟨j.1, by omega⟩) := by ring
      rw [hri] at hzi; rw [hrj] at hzj
      obtain ⟨_, ψi, hψi, hdi⟩ := chord_openSegment_ball_and_angle hr hlt_i (S.θseq_step_lt e i) hzi
      obtain ⟨_, ψj, hψj, hdj⟩ := chord_openSegment_ball_and_angle hr hlt_j (S.θseq_step_lt e j) hzj
      have hang := StraightPlanarGraph.coe_angle_eq_of_exp_eq (hdi.symm.trans hdj)
      have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
      have hbi1 := S.θseq_bounds e ⟨i.1, by omega⟩; have hbi2 := S.θseq_bounds e ⟨i.1 + 1, by omega⟩
      have hbj1 := S.θseq_bounds e ⟨j.1, by omega⟩; have hbj2 := S.θseq_bounds e ⟨j.1 + 1, by omega⟩
      have hmi : ψi - CA.θstart e ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
        ⟨by linarith [hψi.1], by linarith [hψi.2, CA.hspan_lt e]⟩
      have hmj : ψj - CA.θstart e ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
        ⟨by linarith [hψj.1], by linarith [hψj.2, CA.hspan_lt e]⟩
      have hsub : ((ψi - CA.θstart e : ℝ) : Real.Angle) = ((ψj - CA.θstart e : ℝ) : Real.Angle) := by
        rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hang]
      have hψeq : ψi = ψj := by linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ico hmi hmj).mp hsub]
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · have hle : S.θseq e ⟨i.1 + 1, by omega⟩ ≤ S.θseq e ⟨j.1, by omega⟩ :=
          (S.θseq_mono e).monotone (show (⟨i.1 + 1, by omega⟩ : Fin (S.K e + 1)) ≤ ⟨j.1, by omega⟩ by simp only [Fin.le_def]; omega)
        linarith [hψi.2, hψj.1]
      · have hle : S.θseq e ⟨j.1 + 1, by omega⟩ ≤ S.θseq e ⟨i.1, by omega⟩ :=
          (S.θseq_mono e).monotone (show (⟨j.1 + 1, by omega⟩ : Fin (S.K e + 1)) ≤ ⟨i.1, by omega⟩ by simp only [Fin.le_def]; omega)
        linarith [hψj.2, hψi.1] }

open scoped Classical in
private lemma seg_class {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) (s : Fin (S.rawArc e).k) :
    (∃ (v : V) (ep : ℂ), ‖ep - (v : ℂ)‖ = S.τ ∧ ‖ep - (CA.edgeCircle e).1‖ = (CA.edgeCircle e).2 ∧
      (S.rawArc e).segOpen s = openSegment ℝ (v : ℂ) ep ∧
      ∀ p ∈ (S.rawArc e).segOpen s, ‖p - (v : ℂ)‖ < S.τ) ∨
    (∃ (q : Fin (CA.mOf e)) (z : ℂ),
      z = (CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp ((CA.embOf e q : ℂ) * Complex.I) ∧
      z ∈ CA.Zall ∧ z ∉ V ∧ s.1 = 1 + q.1 * (S.M + 1) + S.M ∧
      (S.rawArc e).segStart s = (CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp (((CA.embOf e q - S.toTauData.ψOf (CA.edgeCircle e) : ℝ) : ℂ) * Complex.I) ∧
      (S.rawArc e).segEnd s = (CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp (((CA.embOf e q + S.toTauData.ψOf (CA.edgeCircle e) : ℝ) : ℂ) * Complex.I) ∧
      ∀ p ∈ (S.rawArc e).segOpen s, ‖p - z‖ < S.τ) ∨
    (∃ (q : Fin (CA.mOf e + 1)),
      (∀ p ∈ (S.rawArc e).segOpen s, ∀ w ∈ CA.W, S.τ < ‖p - w‖) ∧
      (∀ p ∈ (S.rawArc e).segClosed s, ∃ p₀ ∈ S.toTauData.subArc e q, ‖p - p₀‖ < min (S.δ / 3) S.τ)) := by
  let C := CA.edgeCircle e
  have hC := CA.hedgeCircle_mem e
  have hr := CA.hr_pos C hC
  have hτ_pos := S.hτ_pos
  have h4 : 4 * S.τ < C.2 := by linarith [S.hτ_rad C hC]
  have hMpos : (0 : ℝ) < (S.M : ℝ) := by exact_mod_cast (show 0 < S.M by have := S.hM8; omega)
  have hs_ltK : s.1 < S.K e := s.2
  by_cases hs0 : s.1 = 0
  · left
    have hcg := circle_chord_at_pt (c := C.1) (α := CA.θstart e) hr S.hτ_pos h4
    have hst : (S.rawArc e).segStart s = C.1 + (C.2 : ℂ) * Complex.exp ((CA.θstart e : ℂ) * Complex.I) := by
      dsimp only [SubdivData.rawArc, PolyArc.segStart, SubdivData.θseq]; rw [dite_eq_left hs0]
    have hend : (S.rawArc e).segEnd s = C.1 + (C.2 : ℂ) * Complex.exp (((CA.θstart e + S.toTauData.ψOf C : ℝ) : ℂ) * Complex.I) := by
      dsimp only [SubdivData.rawArc, PolyArc.segEnd, SubdivData.θseq]
      rw [dite_eq_right (by omega : s.1 + 1 ≠ 0), dite_eq_right (by dsimp [SubdivData.K]; omega : s.1 + 1 ≠ S.K e)]
      simp only [hs0, Nat.add_sub_cancel, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_div, zero_mul, add_zero]
      rw [CA.φOf_zero e]
    have hv_ex : ∃ v : V, (v : ℂ) = C.1 + (C.2 : ℂ) * Complex.exp ((CA.θstart e : ℂ) * Complex.I) := by
      rcases CA.hends e with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨e.1.1, h.symm⟩
      · exact ⟨e.1.2, h.symm⟩
    obtain ⟨v, hv⟩ := hv_ex
    refine ⟨v, (S.rawArc e).segEnd s, by rw [hend, hv]; exact hcg.2.2.2.1, by
      rw [hend, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one],
      by dsimp only [PolyArc.segOpen]; congr 1; exact hst.trans hv.symm, fun p hp => ?_⟩
    dsimp only [PolyArc.segOpen] at hp; rw [hst, hend, ← hv] at hp
    obtain ⟨t, ht0, ht1, rfl⟩ := mem_openSegment_iff_param.mp hp
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hv]
    dsimp only [TauData.ψOf]; rw [hcg.2.2.2.1]
    nlinarith
  · by_cases hs1 : s.1 + 1 = S.K e
    · left
      have hcg := circle_chord_at_pt (c := C.1) (α := CA.θstart e + CA.span e) hr S.hτ_pos h4
      have hend : (S.rawArc e).segEnd s = C.1 + (C.2 : ℂ) * Complex.exp (((CA.θstart e + CA.span e : ℝ) : ℂ) * Complex.I) := by
        dsimp only [SubdivData.rawArc, PolyArc.segEnd, SubdivData.θseq]; rw [dite_eq_right (by omega : s.1 + 1 ≠ 0), dite_eq_left hs1]
      have hst : (S.rawArc e).segStart s = C.1 + (C.2 : ℂ) * Complex.exp (((CA.θstart e + CA.span e - S.toTauData.ψOf C : ℝ) : ℂ) * Complex.I) := by
        dsimp only [SubdivData.rawArc, PolyArc.segStart, SubdivData.θseq]; rw [dite_eq_right hs0, dite_eq_right (by omega : s.1 ≠ S.K e)]
        have hs_sub : s.1 - 1 = (S.M + 1) * CA.mOf e + S.M := by
          have hK2 := S.K_sub_two e; rw [Nat.mul_comm] at hK2; omega
        have hq_eq : (s.1 - 1) / (S.M + 1) = CA.mOf e := by
          rw [hs_sub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hrem_eq : (s.1 - 1) % (S.M + 1) = S.M := by
          rw [hs_sub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [hq_eq, hrem_eq, div_self hMpos.ne', one_mul, add_sub_cancel]
        rw [CA.φOf_last e]
      have hv_ex : ∃ v : V, (v : ℂ) = C.1 + (C.2 : ℂ) * Complex.exp (((CA.θstart e + CA.span e : ℝ) : ℂ) * Complex.I) := by
        rcases CA.hends e with ⟨_, h⟩ | ⟨_, h⟩
        · exact ⟨e.1.2, h.symm⟩
        · exact ⟨e.1.1, h.symm⟩
      obtain ⟨v, hv⟩ := hv_ex
      refine ⟨v, (S.rawArc e).segStart s, by rw [hst, hv]; exact hcg.2.2.1, by
        rw [hst, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one],
        by dsimp only [PolyArc.segOpen]; rw [openSegment_symm]; congr 1; exact hend.trans hv.symm, fun p hp => ?_⟩
      dsimp only [PolyArc.segOpen] at hp; rw [openSegment_symm, hend, hst, ← hv] at hp
      obtain ⟨t, ht0, ht1, rfl⟩ := mem_openSegment_iff_param.mp hp
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hv]
      dsimp only [TauData.ψOf]; rw [hcg.2.2.1]
      nlinarith
    · set q := (s.1 - 1) / (S.M + 1)
      set rem := (s.1 - 1) % (S.M + 1)
      have hq_lt : q < CA.mOf e + 1 :=
        Nat.div_lt_of_lt_mul (by have := S.K_eq e; omega)
      by_cases hrem : rem = S.M
      · -- Crossing chord at q < CA.mOf e!
        right; left
        have hq_lt_m : q < CA.mOf e := by
          by_contra hge; push Not at hge
          have hqe : q = CA.mOf e := by omega
          have hdiv := Nat.div_add_mod (s.1 - 1) (S.M + 1)
          have hK2 := S.K_sub_two e
          have hleK : 2 ≤ S.K e := by dsimp [SubdivData.K]; omega
          change (S.M + 1) * q + rem = s.1 - 1 at hdiv
          rw [hqe, hrem, Nat.mul_comm] at hdiv
          omega
        let z := C.1 + (C.2 : ℂ) * Complex.exp ((CA.embOf e ⟨q, hq_lt_m⟩ : ℂ) * Complex.I)
        have hmemZ : CA.embOf e ⟨q, hq_lt_m⟩ ∈ CA.Zang e := Finset.orderEmbOfFin_mem (CA.Zang e) rfl ⟨q, hq_lt_m⟩
        have hfZ := Finset.mem_filter.mp hmemZ
        have hz_notV : z ∉ V := fun hzV =>
          CA.hno_vert_on_arc e ⟨z, hzV⟩ (CA.embOf e ⟨q, hq_lt_m⟩) ⟨hfZ.2.1, hfZ.2.2.1⟩ rfl
        have hφ_q1 : CA.φOf e ⟨q + 1, by omega⟩ = CA.embOf e ⟨q, hq_lt_m⟩ := by
          dsimp only [CircleArcDrawing.φOf]
          rw [dite_eq_right (Nat.succ_ne_zero q), dite_eq_left (show q + 1 ≤ CA.mOf e by omega)]
          simp
        have hst : (S.rawArc e).segStart s = C.1 + (C.2 : ℂ) * Complex.exp (((CA.embOf e ⟨q, hq_lt_m⟩ - S.toTauData.ψOf C : ℝ) : ℂ) * Complex.I) := by
          dsimp only [SubdivData.rawArc, PolyArc.segStart, SubdivData.θseq]
          rw [dite_eq_right hs0, dite_eq_right (by omega : s.1 ≠ S.K e)]
          simp only [show (s.1 - 1) / (S.M + 1) = q from rfl, show (s.1 - 1) % (S.M + 1) = S.M from hrem,
            div_self hMpos.ne', one_mul, add_sub_cancel, hφ_q1]; rfl
        have hs_eq_c : s.1 = (S.M + 1) * (q + 1) + 0 := by
          have h1 := Nat.div_add_mod (s.1 - 1) (S.M + 1)
          change (S.M + 1) * q + rem = s.1 - 1 at h1
          have h2 : (S.M + 1) * (q + 1) = (S.M + 1) * q + (S.M + 1) := by ring
          omega
        have hq1 : s.1 / (S.M + 1) = q + 1 := by
          rw [hs_eq_c, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hrem1 : s.1 % (S.M + 1) = 0 := by
          rw [hs_eq_c, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hend : (S.rawArc e).segEnd s = C.1 + (C.2 : ℂ) * Complex.exp (((CA.embOf e ⟨q, hq_lt_m⟩ + S.toTauData.ψOf C : ℝ) : ℂ) * Complex.I) := by
          dsimp only [SubdivData.rawArc, PolyArc.segEnd, SubdivData.θseq]
          rw [dite_eq_right (by omega : s.1 + 1 ≠ 0), dite_eq_right hs1]
          simp only [show s.1 + 1 - 1 = s.1 by omega, hq1, hrem1, Nat.cast_zero, zero_div, zero_mul, add_zero, hφ_q1]; rfl
        have hcg := circle_chord_at_pt (c := C.1) (α := CA.embOf e ⟨q, hq_lt_m⟩) hr S.hτ_pos h4
        refine ⟨⟨q, hq_lt_m⟩, z, rfl, hfZ.2.2.2, hz_notV, ?_, hst, hend, fun p hp => ?_⟩
        · have h1 := Nat.div_add_mod (s.1 - 1) (S.M + 1)
          change (S.M + 1) * q + rem = s.1 - 1 at h1
          rw [Nat.mul_comm, hrem] at h1; dsimp only; omega
        · dsimp only [PolyArc.segOpen] at hp; rw [hst, hend] at hp; exact hcg.2.2.2.2.2.2.2 p hp
      · -- Outside inscribed chord on S.toTauData.subArc e ⟨q, hq_lt⟩!
        right; right
        have hrem_lt : rem < S.M := by have := Nat.mod_lt (s.1 - 1) (by omega : 0 < S.M + 1); omega
        have hs_eq_o : s.1 = (S.M + 1) * q + (rem + 1) := by
          have h1 := Nat.div_add_mod (s.1 - 1) (S.M + 1)
          change (S.M + 1) * q + rem = s.1 - 1 at h1; omega
        have hq1 : s.1 / (S.M + 1) = q := by
          rw [hs_eq_o, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        have hrem1 : s.1 % (S.M + 1) = rem + 1 := by
          rw [hs_eq_o, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        let L := CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf C
        let R := CA.φOf e ⟨q + 1, by omega⟩ - S.toTauData.ψOf C
        have hLR : L < R := by dsimp [L, R]; linarith [S.toTauData.φ_gap e ⟨q, hq_lt⟩]
        let θa := S.θseq e ⟨s.1, by omega⟩
        let θb := S.θseq e ⟨s.1 + 1, by omega⟩
        have hθa_eq : θa = L + ((rem : ℝ) / (S.M : ℝ)) * (R - L) := by
          dsimp only [θa, SubdivData.θseq, L, R]; rw [dite_eq_right hs0, dite_eq_right (by omega : s.1 ≠ S.K e)]
        have hθb_eq : θb = L + (((rem + 1 : ℕ) : ℝ) / (S.M : ℝ)) * (R - L) := by
          dsimp only [θb, SubdivData.θseq, L, R]; rw [dite_eq_right (by omega : s.1 + 1 ≠ 0), dite_eq_right hs1]
          simp only [show s.1 + 1 - 1 = s.1 by omega, hq1, hrem1]; rfl
        have hθa_mem : θa ∈ Set.Icc L R := by
          rw [hθa_eq]; constructor
          · have : 0 ≤ (rem : ℝ) / (S.M : ℝ) := by positivity
            nlinarith
          · have : (rem : ℝ) / (S.M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast hrem_lt.le)
            nlinarith
        have hθb_mem : θb ∈ Set.Icc L R := by
          rw [hθb_eq]; constructor
          · have : 0 ≤ ((rem + 1 : ℕ) : ℝ) / (S.M : ℝ) := by positivity
            nlinarith
          · have : ((rem + 1 : ℕ) : ℝ) / (S.M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast (show rem + 1 ≤ S.M by omega))
            nlinarith
        have hΔ_pos : 0 < θb - θa := by
          rw [hθa_eq, hθb_eq]; push_cast
          have : (R - L) / (S.M : ℝ) > 0 := div_pos (by linarith) hMpos
          have heq : (L + (((rem : ℝ) + 1) / (S.M : ℝ)) * (R - L)) - (L + ((rem : ℝ) / (S.M : ℝ)) * (R - L)) =
              (R - L) / (S.M : ℝ) := by field_simp; ring
          linarith
        have hRL_lt_2pi : R - L < 2 * Real.pi := by
          have hge : CA.θstart e ≤ CA.φOf e ⟨q, by omega⟩ := by rw [← CA.φOf_zero e]; exact (CA.φOf_strictMono e).monotone (by simp only [Fin.le_def]; exact Nat.zero_le _)
          have hle : CA.φOf e ⟨q + 1, by omega⟩ ≤ CA.θstart e + CA.span e := by
            have := (CA.φOf_strictMono e).monotone (show (⟨q + 1, by omega⟩ : Fin (CA.mOf e + 2)) ≤ ⟨CA.mOf e + 1, by omega⟩ by simp only [Fin.le_def]; omega)
            have hend : CA.φOf e ⟨CA.mOf e + 1, by omega⟩ = CA.θstart e + CA.span e := by
              exact CA.φOf_last e
            linarith
          have hcg := circle_chord_at_pt (c := C.1) (α := 0) hr S.hτ_pos h4
          have hψ_pos : 0 < S.toTauData.ψOf C := hcg.1
          dsimp [L, R]; linarith [CA.hspan_lt e]
        have hΔ_le : θb - θa ≤ Real.pi / 4 := by
          have heq : θb - θa = (R - L) / (S.M : ℝ) := by rw [hθa_eq, hθb_eq]; push_cast; field_simp; ring
          rw [heq]; have hMge8 : (8 : ℝ) ≤ (S.M : ℝ) := by exact_mod_cast S.hM8
          rw [div_le_iff₀ hMpos]; nlinarith [Real.pi_pos]
        have hchord_small : ‖(S.rawArc e).segEnd s - (S.rawArc e).segStart s‖ < min (S.δ / 3) S.τ := by
          have h1 : (S.rawArc e).segEnd s - (S.rawArc e).segStart s =
              (C.2 : ℂ) * Complex.exp ((θa : ℂ) * Complex.I) * (Complex.exp (((θb - θa : ℝ) : ℂ) * Complex.I) - 1) := by
            dsimp [SubdivData.rawArc, PolyArc.segStart, PolyArc.segEnd, θa, θb]
            have he : Complex.exp ((S.θseq e ⟨s.1 + 1, by omega⟩ : ℂ) * Complex.I) =
                Complex.exp ((S.θseq e ⟨s.1, by omega⟩ : ℂ) * Complex.I) *
                  Complex.exp (((S.θseq e ⟨s.1 + 1, by omega⟩ - S.θseq e ⟨s.1, by omega⟩ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [he]; ring
          rw [h1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
          have hle1 : ‖Complex.exp (((θb - θa : ℝ) : ℂ) * Complex.I) - 1‖ ≤ θb - θa :=
            StraightPlanarGraph.norm_exp_sub_one_le hΔ_pos.le (by linarith [Real.pi_pos])
          have heq : θb - θa = (R - L) / (S.M : ℝ) := by rw [hθa_eq, hθb_eq]; push_cast; field_simp; ring
          have hlt2 : C.2 * (θb - θa) < C.2 * (2 * Real.pi / (S.M : ℝ)) := by
            rw [heq]; exact mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hMpos).mpr hRL_lt_2pi) hr
          have hlt3 := S.hM_small C hC
          nlinarith
        refine ⟨⟨q, hq_lt⟩, ?_, fun p hp => ?_⟩
        · intro p hp w hw
          by_cases hwC : ‖w - C.1‖ = C.2
          · -- w lies on C: use inscribed_chord_outside_ball_same_circle!
            have hw_ne : w - C.1 ≠ 0 := by intro h; rw [h, norm_zero] at hwC; linarith
            let αw := ang0 (w - C.1)
            have hw_eq : w = C.1 + (C.2 : ℂ) * Complex.exp ((αw : ℂ) * Complex.I) := by
              rw [exp_ang0_eq_unitDir hw_ne]; unfold unitDir
              rw [hwC, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]; ring
            -- Show every θ ∈ [L, R] has distance ≥ S.toTauData.ψOf C from αw + k * 2π!
            have hsep_LR : ∀ θ ∈ Set.Icc L R, ∀ k_int : ℤ, S.toTauData.ψOf C ≤ |θ - (αw + (k_int : ℝ) * (2 * Real.pi))| := by
              intro θ hθ k_int
              by_contra hlt; push Not at hlt
              rw [abs_lt] at hlt
              let θ' := αw + (k_int : ℝ) * (2 * Real.pi)
              have hθ'_in : θ' ∈ Set.Ioo (CA.φOf e ⟨q, by omega⟩) (CA.φOf e ⟨q + 1, by omega⟩) :=
                ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
              have hθ'_eq : C.1 + (C.2 : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) = w := by
                rw [hw_eq]; congr 2; apply StraightPlanarGraph.exp_eq_exp_of_coe_angle_eq
                dsimp only [θ']; rw [Real.Angle.coe_add, show ((k_int : ℝ) * (2 * Real.pi)) = (k_int : ℤ) • (2 * Real.pi) by rw [zsmul_eq_mul]]
                change (αw : AddCircle (2 * Real.pi)) + (((k_int : ℤ) • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = _
                rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]; rfl
              -- Contradicts S.toTauData.subArc_ge_tau? Even simpler: θ' ∈ (φ(q), φ(q+1)) contradicts w ∈ CA.W!
              have hge := S.toTauData.subArc_ge_tau e ⟨q, hq_lt⟩ (C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ⟨θ, hθ, rfl⟩ w hw
              -- Wait: we only know ‖z - w‖ ≥ S.τ, which forces |θ - θ'| ≥ S.toTauData.ψOf C!
              have hcg := circle_chord_at_pt (c := C.1) (α := αw) hr S.hτ_pos h4
              have hψ_pos : 0 < S.toTauData.ψOf C := hcg.1
              have hψ_lt : S.toTauData.ψOf C < Real.pi / 6 := hcg.2.1
              have hsin_half : Real.sin (S.toTauData.ψOf C / 2) = S.τ / (2 * C.2) := by
                dsimp only [TauData.ψOf]; rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
                have : S.τ / (2 * C.2) < 1 / 8 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
                exact Real.sin_arcsin (by linarith [div_pos S.hτ_pos (by positivity : 0 < 2 * C.2)]) (by linarith)
              have hdist_lt : ‖(C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - w‖ < S.τ := by
                rw [← hθ'_eq]
                have h1 : (C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
                    (C.1 + (C.2 : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)) =
                    (C.2 : ℂ) * Complex.exp ((((θ + θ') / 2 : ℝ) : ℂ) * Complex.I) *
                      (Complex.exp ((((θ - θ') / 2 : ℝ) : ℂ) * Complex.I) -
                        Complex.exp (((-((θ - θ') / 2) : ℝ) : ℂ) * Complex.I)) := by
                  rw [mul_sub, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
                  have ha1 : (((θ + θ') / 2 : ℝ) : ℂ) * Complex.I + (((θ - θ') / 2 : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by push_cast; ring
                  have ha2 : (((θ + θ') / 2 : ℝ) : ℂ) * Complex.I + (((-((θ - θ') / 2) : ℝ) : ℂ) * Complex.I) = (θ' : ℂ) * Complex.I := by push_cast; ring
                  rw [ha1, ha2]; ring
                have hdiff : Complex.exp ((((θ - θ') / 2 : ℝ) : ℂ) * Complex.I) -
                    Complex.exp (((-((θ - θ') / 2) : ℝ) : ℂ) * Complex.I) =
                    ((2 * Real.sin ((θ - θ') / 2) : ℝ) : ℂ) * Complex.I := by
                  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
                    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
                  push_cast; ring
                rw [h1, hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
                  norm_exp_mul_I, mul_one, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                  abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                have habs_lt : |θ - θ'| < S.toTauData.ψOf C := abs_lt.mpr hlt
                have hsin_lt : |Real.sin ((θ - θ') / 2)| < Real.sin (S.toTauData.ψOf C / 2) := by
                  have hle_pi2 : |θ - θ'| / 2 ≤ Real.pi / 2 := by linarith [hψ_lt, Real.pi_pos]
                  have heq_abs : |Real.sin ((θ - θ') / 2)| = Real.sin (|θ - θ'| / 2) := by
                    rcases le_or_gt 0 (θ - θ') with h0 | h0
                    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hψ_lt, Real.pi_pos]))]
                    · rw [abs_of_neg h0, show -(θ - θ') / 2 = -((θ - θ') / 2) by ring, Real.sin_neg,
                        abs_of_nonpos (by
                          have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -((θ - θ') / 2) by linarith) (by linarith [hψ_lt, Real.pi_pos])
                          rw [Real.sin_neg] at this; linarith)]
                  rw [heq_abs]
                  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
                    (show -(Real.pi / 2) ≤ |θ - θ'| / 2 by linarith [abs_nonneg (θ - θ'), Real.pi_pos])
                    (show S.toTauData.ψOf C / 2 ≤ Real.pi / 2 by linarith [hψ_lt, Real.pi_pos])
                    (by linarith)
                have : S.τ = 2 * C.2 * Real.sin (S.toTauData.ψOf C / 2) := by rw [hsin_half]; field_simp
                nlinarith
              linarith
            have hno_w : ∀ θ ∈ Set.Icc θa θb, ((θ : ℝ) : Real.Angle) ≠ ((αw : ℝ) : Real.Angle) := by
              intro θ hθ hang
              have hmem : θ ∈ Set.Icc L R := ⟨hθa_mem.1.trans hθ.1, hθ.2.trans hθb_mem.2⟩
              have hge := S.toTauData.subArc_ge_tau e ⟨q, hq_lt⟩ (C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ⟨θ, hmem, rfl⟩ w hw
              rw [hw_eq, StraightPlanarGraph.exp_eq_exp_of_coe_angle_eq hang, sub_self, norm_zero] at hge
              linarith
            rw [hw_eq]
            exact inscribed_chord_outside_ball_same_circle hr S.hτ_pos h4 hΔ_pos hΔ_le
              (hsep_LR θa hθa_mem) (hsep_LR θb hθb_mem) hno_w p hp
          · -- w ∉ C: ‖segStart s - w‖ > 2 S.τ and ‖p - segStart s‖ < S.τ ⇒ ‖p - w‖ > S.τ!
            have hmiss := S.hτ_miss w hw C hC hwC
            have hst_C : ‖(S.rawArc e).segStart s - C.1‖ = C.2 := by
              dsimp [SubdivData.rawArc, PolyArc.segStart]
              rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
            have hst_w : 2 * S.τ < ‖(S.rawArc e).segStart s - w‖ := by
              set q0 := (S.rawArc e).segStart s
              have h1 : ‖w - C.1‖ - ‖q0 - C.1‖ ≤ ‖q0 - w‖ := by
                have : w - C.1 = -(q0 - w) + (q0 - C.1) := by ring
                rw [this]; linarith [norm_add_le (-(q0 - w)) (q0 - C.1), norm_neg (q0 - w)]
              have h2 : ‖q0 - C.1‖ - ‖w - C.1‖ ≤ ‖q0 - w‖ := by
                have : q0 - C.1 = (q0 - w) + (w - C.1) := by ring
                rw [this]; linarith [norm_add_le (q0 - w) (w - C.1)]
              have htri : |‖w - C.1‖ - C.2| ≤ ‖q0 - w‖ := abs_le.mpr ⟨by linarith, by linarith⟩
              linarith
            obtain ⟨t, ht0, ht1, rfl⟩ := mem_openSegment_iff_param.mp hp
            have hdist_st : ‖(S.rawArc e).segStart s + (t : ℂ) * ((S.rawArc e).segEnd s - (S.rawArc e).segStart s) - (S.rawArc e).segStart s‖ < S.τ := by
              rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
              have hle : ‖(S.rawArc e).segEnd s - (S.rawArc e).segStart s‖ < S.τ := lt_of_lt_of_le hchord_small (min_le_right _ _)
              nlinarith
            have htri : ‖(S.rawArc e).segStart s - w‖ ≤
                ‖(S.rawArc e).segStart s + (t : ℂ) * ((S.rawArc e).segEnd s - (S.rawArc e).segStart s) - (S.rawArc e).segStart s‖ +
                ‖(S.rawArc e).segStart s + (t : ℂ) * ((S.rawArc e).segEnd s - (S.rawArc e).segStart s) - w‖ := by
              have : (S.rawArc e).segStart s - w =
                  -((S.rawArc e).segStart s + (t : ℂ) * ((S.rawArc e).segEnd s - (S.rawArc e).segStart s) - (S.rawArc e).segStart s) +
                  ((S.rawArc e).segStart s + (t : ℂ) * ((S.rawArc e).segEnd s - (S.rawArc e).segStart s) - w) := by ring
              rw [this]
              linarith [norm_add_le (-((S.rawArc e).segStart s + (t : ℂ) * ((S.rawArc e).segEnd s - (S.rawArc e).segStart s) - (S.rawArc e).segStart s))
                ((S.rawArc e).segStart s + (t : ℂ) * ((S.rawArc e).segEnd s - (S.rawArc e).segStart s) - w),
                norm_neg ((S.rawArc e).segStart s + (t : ℂ) * ((S.rawArc e).segEnd s - (S.rawArc e).segStart s) - (S.rawArc e).segStart s)]
            linarith
        · -- Every p ∈ segClosed s is within < min (S.δ / 3) S.τ of segStart s ∈ S.toTauData.subArc e ⟨q, hq_lt⟩!
          refine ⟨(S.rawArc e).segStart s, ⟨θa, hθa_mem, rfl⟩, ?_⟩
          obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff_param.mp hp
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
          have hle : t * ‖(S.rawArc e).segEnd s - (S.rawArc e).segStart s‖ ≤
              1 * ‖(S.rawArc e).segEnd s - (S.rawArc e).segStart s‖ :=
            mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
          linarith

open scoped Classical in
private lemma bend_in_subArc {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) (j : Fin ((S.rawArc e).k + 1))
    (hj : (S.rawArc e).isBend j) : ∃ q : Fin (CA.mOf e + 1), (S.rawArc e).pts j ∈ S.toTauData.subArc e q := by
  dsimp only [PolyArc.isBend] at hj
  have hj1 : j.1 ≠ 0 := by omega
  have hj_ltK : j.1 < S.K e := hj.2
  have hjK : j.1 ≠ S.K e := by omega
  let q := (j.1 - 1) / (S.M + 1)
  let rem := (j.1 - 1) % (S.M + 1)
  have hq_lt : q < CA.mOf e + 1 :=
    Nat.div_lt_of_lt_mul (by have := S.K_eq e; omega)
  have hrem_le : rem ≤ S.M := by have := Nat.mod_lt (j.1 - 1) (by omega : 0 < S.M + 1); omega
  have hMpos : (0 : ℝ) < (S.M : ℝ) := by exact_mod_cast (show 0 < S.M by have := S.hM8; omega)
  have hLR : CA.φOf e ⟨q, by omega⟩ + S.toTauData.ψOf (CA.edgeCircle e) < CA.φOf e ⟨q + 1, by omega⟩ - S.toTauData.ψOf (CA.edgeCircle e) := by
    linarith [S.toTauData.φ_gap e ⟨q, hq_lt⟩]
  refine ⟨⟨q, hq_lt⟩, S.θseq e j, ?_, rfl⟩
  dsimp only [SubdivData.θseq]; rw [dite_eq_right hj1, dite_eq_right hjK]
  constructor
  · have : 0 ≤ (rem : ℝ) / (S.M : ℝ) := by positivity
    nlinarith
  · have : (rem : ℝ) / (S.M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast hrem_le)
    nlinarith

open scoped Classical in
private lemma raw_inter {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e₁ e₂ : CanonEdge H) (hne12 : e₁ ≠ e₂)
    (s₁ : Fin (S.rawArc e₁).k) (s₂ : Fin (S.rawArc e₂).k)
    (hne : ((S.rawArc e₁).segOpen s₁ ∩ (S.rawArc e₂).segOpen s₂).Nonempty) :
    CA.edgeCircle e₁ ≠ CA.edgeCircle e₂ ∧
    cross2 ((S.rawArc e₁).segEnd s₁ - (S.rawArc e₁).segStart s₁)
           ((S.rawArc e₂).segEnd s₂ - (S.rawArc e₂).segStart s₂) ≠ 0 ∧
    ∃ (q₁ : Fin (CA.mOf e₁)) (q₂ : Fin (CA.mOf e₂)) (z : ℂ),
      z ∈ CA.Zall ∧ z ∉ V ∧
      z = (CA.edgeCircle e₁).1 + ((CA.edgeCircle e₁).2 : ℂ) * Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I) ∧
      z = (CA.edgeCircle e₂).1 + ((CA.edgeCircle e₂).2 : ℂ) * Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I) ∧
      s₁.1 = 1 + q₁.1 * (S.M + 1) + S.M ∧ s₂.1 = 1 + q₂.1 * (S.M + 1) + S.M := by
  obtain ⟨p, hp1, hp2⟩ := hne
  have hτ_pos := S.hτ_pos
  have hδ_pos := S.hδ_pos
  have hs1_ltK : s₁.1 < S.K e₁ := s₁.2
  have hs2_ltK : s₂.1 < S.K e₂ := s₂.2
  -- First show circles are distinct! (If same circle, chord_openSegment_ball_and_angle contradicts hdisj_same_circle!)
  have hCne : CA.edgeCircle e₁ ≠ CA.edgeCircle e₂ := by
    intro hCeq
    let C := CA.edgeCircle e₁
    have hr := CA.hr_pos C (CA.hedgeCircle_mem e₁)
    have hlt1 : 0 < S.θseq e₁ ⟨s₁.1 + 1, by omega⟩ - S.θseq e₁ ⟨s₁.1, by omega⟩ :=
      sub_pos.mpr (S.θseq_mono e₁ (by simp only [Fin.lt_def]; omega))
    have hlt2 : 0 < S.θseq e₂ ⟨s₂.1 + 1, by omega⟩ - S.θseq e₂ ⟨s₂.1, by omega⟩ :=
      sub_pos.mpr (S.θseq_mono e₂ (by simp only [Fin.lt_def]; omega))
    dsimp only [SubdivData.rawArc, PolyArc.segOpen, PolyArc.segStart, PolyArc.segEnd] at hp1 hp2
    have hp1' : p ∈ openSegment ℝ ((CA.edgeCircle e₂).1 + ((CA.edgeCircle e₂).2 : ℂ) * Complex.exp ((S.θseq e₁ ⟨s₁.1, by omega⟩ : ℂ) * Complex.I))
        ((CA.edgeCircle e₂).1 + ((CA.edgeCircle e₂).2 : ℂ) * Complex.exp ((S.θseq e₁ ⟨s₁.1 + 1, by omega⟩ : ℂ) * Complex.I)) := by
      simpa [hCeq] using hp1
    clear hp1; rename' hp1' => hp1
    rw [openSegment_symm] at hp1 hp2
    have hr1 : S.θseq e₁ ⟨s₁.1, by omega⟩ = S.θseq e₁ ⟨s₁.1 + 1, by omega⟩ - (S.θseq e₁ ⟨s₁.1 + 1, by omega⟩ - S.θseq e₁ ⟨s₁.1, by omega⟩) := by ring
    have hr2 : S.θseq e₂ ⟨s₂.1, by omega⟩ = S.θseq e₂ ⟨s₂.1 + 1, by omega⟩ - (S.θseq e₂ ⟨s₂.1 + 1, by omega⟩ - S.θseq e₂ ⟨s₂.1, by omega⟩) := by ring
    rw [hr1] at hp1; rw [hr2] at hp2
    obtain ⟨_, ψ1, hψ1, hd1⟩ := chord_openSegment_ball_and_angle (CA.hr_pos _ (CA.hedgeCircle_mem e₂)) hlt1 (S.θseq_step_lt e₁ s₁) hp1
    obtain ⟨_, ψ2, hψ2, hd2⟩ := chord_openSegment_ball_and_angle (CA.hr_pos _ (CA.hedgeCircle_mem e₂)) hlt2 (S.θseq_step_lt e₂ s₂) hp2
    have hang := StraightPlanarGraph.coe_angle_eq_of_exp_eq (hd1.symm.trans hd2)
    have hb1 := S.θseq_bounds e₁ ⟨s₁.1, by omega⟩; have hb1' := S.θseq_bounds e₁ ⟨s₁.1 + 1, by omega⟩
    have hb2 := S.θseq_bounds e₂ ⟨s₂.1, by omega⟩; have hb2' := S.θseq_bounds e₂ ⟨s₂.1 + 1, by omega⟩
    exact CA.hdisj_same_circle e₁ e₂ hne12 hCeq ψ1 ⟨by linarith [hψ1.1], by linarith [hψ1.2]⟩
      ψ2 ⟨by linarith [hψ2.1], by linarith [hψ2.2]⟩ hang
  -- Now classify s₁ and s₂!
  rcases S.seg_class e₁ s₁ with ⟨v₁, ep₁, hep1, hep1_C1, ho1, hb1⟩ | ⟨q₁, z₁, hz1, hz1Z, hz1V, hs1eq, hst1, hend1, hb1⟩ | ⟨q₁, hout1, hnear1⟩
  · -- s₁ is radial at v₁ ∈ V: ‖p - v₁‖ < S.τ
    have hp_v1 := hb1 p hp1
    rcases S.seg_class e₂ s₂ with ⟨v₂, ep₂, hep2, hep2_C2, ho2, hb2⟩ | ⟨q₂, z₂, hz2, hz2Z, hz2V, hs2eq, hst2, hend2, hb2⟩ | ⟨q₂, hout2, hnear2⟩
    · -- Both radial: must have v₁ = v₂ (otherwise ‖v₁ - v₂‖ > 4 S.τ, contradiction!)
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        have hsep := S.hτ_W v₁.1 (Finset.mem_union_left _ v₁.2) v₂.1 (Finset.mem_union_left _ v₂.2) (fun h => hne (Subtype.ext h))
        have htri : ‖(v₁ : ℂ) - (v₂ : ℂ)‖ ≤ ‖p - (v₁ : ℂ)‖ + ‖p - (v₂ : ℂ)‖ := by
          have : (v₁ : ℂ) - (v₂ : ℂ) = -(p - (v₁ : ℂ)) + (p - (v₂ : ℂ)) := by ring
          rw [this]; linarith [norm_add_le (-(p - (v₁ : ℂ))) (p - (v₂ : ℂ)), norm_neg (p - (v₁ : ℂ))]
        linarith [hb2 p hp2]
      subst hv_eq
      -- Two open rays from v₁ to ep₁, ep₂ on ∂B(v₁, S.τ) intersecting at p forces ep₁ = ep₂!
      rw [ho1] at hp1; rw [ho2] at hp2
      obtain ⟨t1, ht10, _, hp1'⟩ := mem_openSegment_iff_param.mp hp1
      obtain ⟨t2, ht20, _, hp2'⟩ := mem_openSegment_iff_param.mp hp2
      have hdir : unitDir (ep₁ - (v₁ : ℂ)) = unitDir (ep₂ - (v₁ : ℂ)) := by
        have h1 : p - (v₁ : ℂ) = (t1 : ℂ) * (ep₁ - (v₁ : ℂ)) := by rw [hp1']; ring
        have h2 : p - (v₁ : ℂ) = (t2 : ℂ) * (ep₂ - (v₁ : ℂ)) := by rw [hp2']; ring
        have hu1 := unitDir_smul_pos ht10 (z := ep₁ - (v₁ : ℂ))
        have hu2 := unitDir_smul_pos ht20 (z := ep₂ - (v₁ : ℂ))
        rw [← h1] at hu1; rw [← h2] at hu2; exact hu1.symm.trans hu2
      have hep_eq : ep₁ = ep₂ := by
        have h1 : ep₁ - (v₁ : ℂ) = (S.τ : ℂ) * unitDir (ep₁ - (v₁ : ℂ)) := by
          unfold unitDir; rw [hep1, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr S.hτ_pos.ne')]
        have h2 : ep₂ - (v₁ : ℂ) = (S.τ : ℂ) * unitDir (ep₂ - (v₁ : ℂ)) := by
          unfold unitDir; rw [hep2, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr S.hτ_pos.ne')]
        have : ep₁ - (v₁ : ℂ) = ep₂ - (v₁ : ℂ) := by rw [h1, h2, hdir]
        exact sub_left_inj.mp this
      -- But ep₁ lies on CA.edgeCircle e₁ and ep₂ lies on CA.edgeCircle e₂, so ep₁ ∈ CA.Zall ⊆ CA.W with ‖ep₁ - v₁‖ = S.τ < 4 S.τ!
      have hep_W : ep₁ ∈ CA.W := Finset.mem_union_right _
        (CA.mem_Zall (CA.hedgeCircle_mem e₁) (CA.hedgeCircle_mem e₂) hCne ep₁ hep1_C1 (hep_eq ▸ hep2_C2))
      have hep_ne : ep₁ ≠ (v₁ : ℂ) := by intro h; rw [h, sub_self, norm_zero] at hep1; linarith
      have hsep := S.hτ_W ep₁ hep_W v₁.1 (Finset.mem_union_left _ v₁.2) hep_ne
      linarith
    · -- Radial at v₁ ∈ V vs crossing chord at z₂ ∈ CA.Zall \ V: v₁ ≠ z₂ ⇒ ‖v₁ - z₂‖ > 4 S.τ, impossible!
      have hne_vz : (v₁ : ℂ) ≠ z₂ := fun h => hz2V (h ▸ v₁.2)
      have hsep := S.hτ_W v₁.1 (Finset.mem_union_left _ v₁.2) z₂ (Finset.mem_union_right _ hz2Z) hne_vz
      have htri : ‖(v₁ : ℂ) - z₂‖ ≤ ‖p - (v₁ : ℂ)‖ + ‖p - z₂‖ := by
        have : (v₁ : ℂ) - z₂ = -(p - (v₁ : ℂ)) + (p - z₂) := by ring
        rw [this]; linarith [norm_add_le (-(p - (v₁ : ℂ))) (p - z₂), norm_neg (p - (v₁ : ℂ))]
      linarith [hb2 p hp2]
    · -- Radial at v₁ vs outside chord: outside chord has ‖p - v₁‖ > S.τ!
      linarith [hout2 p hp2 v₁.1 (Finset.mem_union_left _ v₁.2)]
  · -- s₁ is crossing chord at z₁ ∈ CA.Zall \ V
    have hp_z1 := hb1 p hp1
    rcases S.seg_class e₂ s₂ with ⟨v₂, _, _, _, _, hb2⟩ | ⟨q₂, z₂, hz2, hz2Z, hz2V, hs2eq, hst2, hend2, hb2⟩ | ⟨q₂, hout2, _⟩
    · have hne_vz : z₁ ≠ (v₂ : ℂ) := fun h => hz1V (h ▸ v₂.2)
      have hsep := S.hτ_W z₁ (Finset.mem_union_right _ hz1Z) v₂.1 (Finset.mem_union_left _ v₂.2) hne_vz
      have htri : ‖z₁ - (v₂ : ℂ)‖ ≤ ‖p - z₁‖ + ‖p - (v₂ : ℂ)‖ := by
        have : z₁ - (v₂ : ℂ) = -(p - z₁) + (p - (v₂ : ℂ)) := by ring
        rw [this]; linarith [norm_add_le (-(p - z₁)) (p - (v₂ : ℂ)), norm_neg (p - z₁)]
      linarith [hb2 p hp2]
    · -- BOTH are crossing chords! First show z₁ = z₂!
      have hz_eq : z₁ = z₂ := by
        by_contra hne
        have hsep := S.hτ_W z₁ (Finset.mem_union_right _ hz1Z) z₂ (Finset.mem_union_right _ hz2Z) hne
        have htri : ‖z₁ - z₂‖ ≤ ‖p - z₁‖ + ‖p - z₂‖ := by
          have : z₁ - z₂ = -(p - z₁) + (p - z₂) := by ring
          rw [this]; linarith [norm_add_le (-(p - z₁)) (p - z₂), norm_neg (p - z₁)]
        linarith [hb2 p hp2]
      -- Show cross2 ≠ 0! If parallel, the two circles are tangent at z₁, so heights -(τ²/(2 r_i)) separate the chords!
      let C₁ := CA.edgeCircle e₁; let C₂ := CA.edgeCircle e₂
      have hr1 := CA.hr_pos C₁ (CA.hedgeCircle_mem e₁)
      have hr2 := CA.hr_pos C₂ (CA.hedgeCircle_mem e₂)
      have hcg1 := circle_chord_at_pt (c := C₁.1) (α := CA.embOf e₁ q₁) hr1 S.hτ_pos (by linarith [S.hτ_rad C₁ (CA.hedgeCircle_mem e₁), S.hτ_pos])
      have hcg2 := circle_chord_at_pt (c := C₂.1) (α := CA.embOf e₂ q₂) hr2 S.hτ_pos (by linarith [S.hτ_rad C₂ (CA.hedgeCircle_mem e₂), S.hτ_pos])
      have hcr_ne : cross2 ((S.rawArc e₁).segEnd s₁ - (S.rawArc e₁).segStart s₁)
                           ((S.rawArc e₂).segEnd s₂ - (S.rawArc e₂).segStart s₂) ≠ 0 := by
        rw [hst1, hend1, hst2, hend2]
        dsimp only [TauData.ψOf]
        change cross2 ((C₁.1 + (C₁.2 : ℂ) * Complex.exp (((CA.embOf e₁ q₁ + 2 * Real.arcsin (S.τ / (2 * C₁.2)) : ℝ) : ℂ) * Complex.I)) -
            (C₁.1 + (C₁.2 : ℂ) * Complex.exp (((CA.embOf e₁ q₁ - 2 * Real.arcsin (S.τ / (2 * C₁.2)) : ℝ) : ℂ) * Complex.I)))
          ((C₂.1 + (C₂.2 : ℂ) * Complex.exp (((CA.embOf e₂ q₂ + 2 * Real.arcsin (S.τ / (2 * C₂.2)) : ℝ) : ℂ) * Complex.I)) -
            (C₂.1 + (C₂.2 : ℂ) * Complex.exp (((CA.embOf e₂ q₂ - 2 * Real.arcsin (S.τ / (2 * C₂.2)) : ℝ) : ℂ) * Complex.I))) ≠ 0
        rw [hcg1.2.2.2.2.1, hcg2.2.2.2.2.1, cross2_smul_left, cross2_smul_right]
        intro h0
        have hcr_u : cross2 (Complex.I * Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I))
                            (Complex.I * Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I)) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hcg1.2.2.2.2.2.1.ne')).resolve_left hcg2.2.2.2.2.2.1.ne'
        -- cross2 (I u₁) (I u₂) = cross2 u₁ u₂ = sin(α₂ - α₁) = 0 ⇒ exp(i α₂) = ± exp(i α₁)!
        have hsin0 : Real.sin (CA.embOf e₂ q₂ - CA.embOf e₁ q₁) = 0 := by
          have h1 : cross2 (Complex.I * Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I))
              (Complex.I * Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I)) =
              Real.sin (CA.embOf e₂ q₂ - CA.embOf e₁ q₁) := by
            rw [Complex.exp_mul_I, Complex.exp_mul_I, Real.sin_sub]
            dsimp only [cross2]
            simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
              Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
              Complex.sin_ofReal_re, Complex.sin_ofReal_im, zero_mul, one_mul, mul_zero,
              mul_one, sub_zero, zero_sub, zero_add, add_zero]
            ring
          linarith
        have hcos_pm : Real.cos (CA.embOf e₂ q₂ - CA.embOf e₁ q₁) = 1 ∨ Real.cos (CA.embOf e₂ q₂ - CA.embOf e₁ q₁) = -1 := by
          have := Real.cos_sq_add_sin_sq (CA.embOf e₂ q₂ - CA.embOf e₁ q₁)
          rw [hsin0] at this
          exact sq_eq_one_iff.mp (by linarith)
        have hh1 := hcg1.2.2.2.2.2.2.1 p (by
          have hp1' := openSegment_subset_segment ℝ _ _ hp1
          rw [hst1, hend1] at hp1'; exact hp1')
        have hh2 := hcg2.2.2.2.2.2.2.1 p (by
          have hp2' := openSegment_subset_segment ℝ _ _ hp2
          rw [hst2, hend2] at hp2'; exact hp2')
        rw [← hz1] at hh1; rw [← hz2, ← hz_eq] at hh2
        rcases hcos_pm with hcos1 | hcosn1
        · -- exp(i α₂) = exp(i α₁) ⇒ r₁ ≠ r₂ (since C₁ ≠ C₂ and both pass through z₁ with same outward normal!)
          have hexp_eq : Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I) = Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I) := by
            have hd : Complex.exp (((CA.embOf e₂ q₂ - CA.embOf e₁ q₁ : ℝ) : ℂ) * Complex.I) = 1 := by
              rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos1, hsin0]; simp
            have : Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I) =
                Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I) * Complex.exp (((CA.embOf e₂ q₂ - CA.embOf e₁ q₁ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [this, hd, mul_one]
          have hexp_neg : Complex.exp (((-CA.embOf e₂ q₂ : ℝ) : ℂ) * Complex.I) = Complex.exp (((-CA.embOf e₁ q₁ : ℝ) : ℂ) * Complex.I) := by
            have h1 : Complex.exp (((-CA.embOf e₂ q₂ : ℝ) : ℂ) * Complex.I) = (Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I))⁻¹ := by
              rw [← Complex.exp_neg]; congr 1; push_cast; ring
            have h2 : Complex.exp (((-CA.embOf e₁ q₁ : ℝ) : ℂ) * Complex.I) = (Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I))⁻¹ := by
              rw [← Complex.exp_neg]; congr 1; push_cast; ring
            rw [h1, h2, hexp_eq]
          rw [hexp_neg] at hh2
          have hr_eq : C₁.2 = C₂.2 := by
            have hdiv : S.τ ^ 2 / (2 * C₁.2) = S.τ ^ 2 / (2 * C₂.2) := by linarith
            have hτ2 : S.τ ^ 2 ≠ 0 := pow_ne_zero 2 S.hτ_pos.ne'
            have : 2 * C₁.2 = 2 * C₂.2 := by
              field_simp at hdiv; nlinarith
            linarith
          apply hCne
          refine Prod.ext ?_ hr_eq
          have hz12 : C₁.1 + (C₁.2 : ℂ) * Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I) =
              C₂.1 + (C₂.2 : ℂ) * Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I) := hz1.symm.trans (hz_eq.trans hz2)
          rw [hexp_eq, hr_eq] at hz12
          exact add_right_cancel hz12
        · -- exp(i α₂) = -exp(i α₁) ⇒ opposite signs of height!
          have hexp_neg : Complex.exp (((-CA.embOf e₂ q₂ : ℝ) : ℂ) * Complex.I) =
              -Complex.exp (((-CA.embOf e₁ q₁ : ℝ) : ℂ) * Complex.I) := by
            have hd : Complex.exp (((CA.embOf e₂ q₂ - CA.embOf e₁ q₁ : ℝ) : ℂ) * Complex.I) = -1 := by
              rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcosn1, hsin0]; simp
            have he : Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I) = -Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I) := by
              have : Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I) =
                  Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I) * Complex.exp (((CA.embOf e₂ q₂ - CA.embOf e₁ q₁ : ℝ) : ℂ) * Complex.I) := by
                rw [← Complex.exp_add]; congr 1; push_cast; ring
              rw [this, hd]; ring
            have h1 : Complex.exp (((-CA.embOf e₂ q₂ : ℝ) : ℂ) * Complex.I) = (Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I))⁻¹ := by
              rw [← Complex.exp_neg]; congr 1; push_cast; ring
            have h2 : Complex.exp (((-CA.embOf e₁ q₁ : ℝ) : ℂ) * Complex.I) = (Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I))⁻¹ := by
              rw [← Complex.exp_neg]; congr 1; push_cast; ring
            rw [h1, h2, he, inv_neg]
          rw [hexp_neg, mul_neg, Complex.neg_re] at hh2
          have hp1' : 0 < S.τ ^ 2 / (2 * C₁.2) := by positivity
          have hp2' : 0 < S.τ ^ 2 / (2 * C₂.2) := by positivity
          linarith
      exact ⟨hCne, hcr_ne, q₁, q₂, z₁, hz1Z, hz1V, hz1, hz_eq.trans hz2, hs1eq, hs2eq⟩
    · linarith [hout2 p hp2 z₁ (Finset.mem_union_right _ hz1Z)]
  · -- s₁ is outside inscribed chord on S.toTauData.subArc e₁ q₁
    rcases S.seg_class e₂ s₂ with ⟨v₂, _, _, _, _, hb2⟩ | ⟨q₂, z₂, _, hz2Z, _, _, _, _, hb2⟩ | ⟨q₂, _, hnear2⟩
    · linarith [hout1 p hp1 v₂.1 (Finset.mem_union_left _ v₂.2), hb2 p hp2]
    · linarith [hout1 p hp1 z₂ (Finset.mem_union_right _ hz2Z), hb2 p hp2]
    · -- Both outside inscribed chords on distinct circles: separated by S.δ - 2*(S.δ/3) = S.δ/3 > 0!
      obtain ⟨p₁, hp1_sub, hd1⟩ := hnear1 p (openSegment_subset_segment ℝ _ _ hp1)
      obtain ⟨p₂, hp2_sub, hd2⟩ := hnear2 p (openSegment_subset_segment ℝ _ _ hp2)
      have hsep := S.hδ_sep e₁ e₂ q₁ q₂ hCne p₁ hp1_sub p₂ hp2_sub
      have htri : ‖p₁ - p₂‖ ≤ ‖p - p₁‖ + ‖p - p₂‖ := by
        have : p₁ - p₂ = -(p - p₁) + (p - p₂) := by ring
        rw [this]; linarith [norm_add_le (-(p - p₁)) (p - p₂), norm_neg (p - p₁)]
      have h1 : ‖p - p₁‖ < S.δ / 3 := lt_of_lt_of_le hd1 (min_le_left _ _)
      have h2 : ‖p - p₂‖ < S.δ / 3 := lt_of_lt_of_le hd2 (min_le_left _ _)
      linarith

open scoped Classical in
private noncomputable def orientArc {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) : PolyArc (e.1.1 : ℂ) (e.1.2 : ℂ) :=
  if h : ((CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp ((CA.θstart e : ℂ) * Complex.I) = (e.1.1 : ℂ) ∧
          (CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp (((CA.θstart e + CA.span e : ℝ) : ℂ) * Complex.I) = (e.1.2 : ℂ)) then
    h.1 ▸ h.2 ▸ S.rawArc e
  else
    have h2 := (CA.hends e).resolve_left h
    h2.2 ▸ h2.1 ▸ (S.rawArc e).rev

private lemma polyArc_cast_spec {p q p' q' : ℂ} (A : PolyArc p q) (h1 : p = p') (h2 : q = q') :
    let B : PolyArc p' q' := h1 ▸ h2 ▸ A
    ∃ σ : Fin B.k ≃ Fin A.k,
      (∀ i, B.segOpen i = A.segOpen (σ i)) ∧
      (∀ i, B.segEnd i - B.segStart i = A.segEnd (σ i) - A.segStart (σ i)) ∧
      (∀ j, B.isBend j → ∃ j', A.isBend j' ∧ B.pts j = A.pts j') := by
  subst h1; subst h2
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun j hj => ⟨j, hj, rfl⟩⟩

open scoped Classical in
private lemma orient_spec {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) :
    ∃ σ : Fin (S.orientArc e).k ≃ Fin (S.rawArc e).k,
      (∀ i, (S.orientArc e).segOpen i = (S.rawArc e).segOpen (σ i)) ∧
      (∀ i, (S.orientArc e).segEnd i - (S.orientArc e).segStart i = (S.rawArc e).segEnd (σ i) - (S.rawArc e).segStart (σ i) ∨
            (S.orientArc e).segEnd i - (S.orientArc e).segStart i = -((S.rawArc e).segEnd (σ i) - (S.rawArc e).segStart (σ i))) ∧
      (∀ j, (S.orientArc e).isBend j → ∃ j', (S.rawArc e).isBend j' ∧ (S.orientArc e).pts j = (S.rawArc e).pts j') := by
  by_cases h : ((CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp ((CA.θstart e : ℂ) * Complex.I) = (e.1.1 : ℂ) ∧
          (CA.edgeCircle e).1 + ((CA.edgeCircle e).2 : ℂ) * Complex.exp (((CA.θstart e + CA.span e : ℝ) : ℂ) * Complex.I) = (e.1.2 : ℂ))
  · have heq : S.orientArc e = h.1 ▸ h.2 ▸ S.rawArc e := by
      dsimp only [SubdivData.orientArc]; exact dite_eq_left h
    rw [heq]
    obtain ⟨σ, ho, hd, hb⟩ := polyArc_cast_spec (S.rawArc e) h.1 h.2
    exact ⟨σ, ho, fun i => Or.inl (hd i), hb⟩
  · have h2 := (CA.hends e).resolve_left h
    have heq : S.orientArc e = h2.2 ▸ h2.1 ▸ (S.rawArc e).rev := by
      dsimp only [SubdivData.orientArc]; exact dite_eq_right h
    rw [heq]
    obtain ⟨σ, ho, hd, hb⟩ := polyArc_cast_spec (S.rawArc e).rev h2.2 h2.1
    let A := S.rawArc e
    have hAk : (S.rawArc e).k = A.k := rfl
    have hrevk : A.rev.k = A.k := rfl
    let revFin : Fin A.rev.k ≃ Fin A.k :=
      { toFun := fun i => ⟨A.k - 1 - i.1, by have := i.2; omega⟩
        invFun := fun i => ⟨A.k - 1 - i.1, by have := i.2; omega⟩
        left_inv := fun i => Fin.ext (by dsimp; have := i.2; omega)
        right_inv := fun i => Fin.ext (by dsimp; have := i.2; omega) }
    refine ⟨σ.trans revFin, fun i => (ho i).trans (A.rev_segOpen (σ i)),
      fun i => Or.inr ((hd i).trans (A.rev_segDir (σ i))), fun j hj => ?_⟩
    obtain ⟨j1, hj1, hp1⟩ := hb j hj
    have hj1_lt : j1.1 < A.k + 1 := j1.2
    exact ⟨⟨A.k - j1.1, by omega⟩, (A.rev_isBend j1).mp hj1, hp1⟩

private noncomputable def σOf {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) : Fin (S.orientArc e).k ≃ Fin (S.rawArc e).k :=
  Classical.choose (S.orient_spec e)

private lemma σ_open {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) (i : Fin (S.orientArc e).k) :
    (S.orientArc e).segOpen i = (S.rawArc e).segOpen (S.σOf e i) :=
  (Classical.choose_spec (S.orient_spec e)).1 i

private lemma σ_dir {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) (i : Fin (S.orientArc e).k) :
    (S.orientArc e).segEnd i - (S.orientArc e).segStart i = (S.rawArc e).segEnd (S.σOf e i) - (S.rawArc e).segStart (S.σOf e i) ∨
    (S.orientArc e).segEnd i - (S.orientArc e).segStart i = -((S.rawArc e).segEnd (S.σOf e i) - (S.rawArc e).segStart (S.σOf e i)) :=
  (Classical.choose_spec (S.orient_spec e)).2.1 i

private lemma σ_bend {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e : CanonEdge H) (j : Fin ((S.orientArc e).k + 1)) (hj : (S.orientArc e).isBend j) :
    ∃ j', (S.rawArc e).isBend j' ∧ (S.orientArc e).pts j = (S.rawArc e).pts j' :=
  (Classical.choose_spec (S.orient_spec e)).2.2 j hj

open scoped Classical in
private noncomputable def buildGoodDrawing {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) : GoodDrawing V H :=
  { arc := S.orientArc
    hvert_not_bend := fun e j hj hV => by
      obtain ⟨j', hj', hpt⟩ := S.σ_bend e j hj
      obtain ⟨q, hq⟩ := S.bend_in_subArc e j' hj'
      have hge := S.toTauData.subArc_ge_tau e q _ hq _ (Finset.mem_union_left _ (hpt ▸ hV))
      rw [sub_self, norm_zero] at hge; linarith [S.hτ_pos]
    hvert_not_seg := fun e i v hv => by
      rw [S.σ_open e i] at hv
      rcases S.seg_class e (S.σOf e i) with ⟨v', ep, hep, _, ho, hb⟩ | ⟨_, z, _, hzZ, hzV, _, _, _, hb⟩ | ⟨_, hout, _⟩
      · by_cases hvv : v = v'
        · subst hvv; rw [ho] at hv
          exact left_notMem_openSegment_of_ne (fun h => by rw [← h, sub_self, norm_zero] at hep; linarith [S.hτ_pos]) hv
        · have hsep := S.hτ_W v.1 (Finset.mem_union_left _ v.2) v'.1 (Finset.mem_union_left _ v'.2) (fun h => hvv (Subtype.ext h))
          linarith [hb v.1 hv, S.hτ_pos]
      · have hne : (v : ℂ) ≠ z := fun h => hzV (h ▸ v.2)
        have hsep := S.hτ_W v.1 (Finset.mem_union_left _ v.2) z (Finset.mem_union_right _ hzZ) hne
        linarith [hb v.1 hv, S.hτ_pos]
      · have hgt := hout v.1 hv v.1 (Finset.mem_union_left _ v.2)
        rw [sub_self, norm_zero] at hgt; linarith [S.hτ_pos]
    hbend_disj := fun e₁ e₂ hne j₁ j₂ hb1 hb2 heq => by
      obtain ⟨j₁', hj1', hpt1⟩ := S.σ_bend e₁ j₁ hb1
      obtain ⟨j₂', hj2', hpt2⟩ := S.σ_bend e₂ j₂ hb2
      obtain ⟨q₁, hq1⟩ := S.bend_in_subArc e₁ j₁' hj1'
      obtain ⟨q₂, hq2⟩ := S.bend_in_subArc e₂ j₂' hj2'
      have heq' : (S.rawArc e₁).pts j₁' = (S.rawArc e₂).pts j₂' := hpt1.symm.trans (heq.trans hpt2)
      by_cases hC : CA.edgeCircle e₁ = CA.edgeCircle e₂
      · -- Same circle: j₁' and j₂' lie strictly inside openArc e₁ and openArc e₂!
        have hj1_ltK : j₁'.1 < S.K e₁ := hj1'.2
        have hj2_ltK : j₂'.1 < S.K e₂ := hj2'.2
        have h1_lt : CA.θstart e₁ < S.θseq e₁ j₁' ∧ S.θseq e₁ j₁' < CA.θstart e₁ + CA.span e₁ := by
          have h0 := S.θseq_zero e₁
          have hK := S.θseq_last e₁
          have hlt0 : (⟨0, by omega⟩ : Fin (S.K e₁ + 1)) < ⟨j₁'.1, by omega⟩ := by simp only [Fin.lt_def]; exact hj1'.1
          have hltK : (⟨j₁'.1, by omega⟩ : Fin (S.K e₁ + 1)) < ⟨S.K e₁, by omega⟩ := by simp only [Fin.lt_def]; exact hj1_ltK
          exact ⟨h0 ▸ S.θseq_mono e₁ hlt0, hK ▸ S.θseq_mono e₁ hltK⟩
        have h2_lt : CA.θstart e₂ < S.θseq e₂ j₂' ∧ S.θseq e₂ j₂' < CA.θstart e₂ + CA.span e₂ := by
          have h0 := S.θseq_zero e₂
          have hK := S.θseq_last e₂
          have hlt0 : (⟨0, by omega⟩ : Fin (S.K e₂ + 1)) < ⟨j₂'.1, by omega⟩ := by simp only [Fin.lt_def]; exact hj2'.1
          have hltK : (⟨j₂'.1, by omega⟩ : Fin (S.K e₂ + 1)) < ⟨S.K e₂, by omega⟩ := by simp only [Fin.lt_def]; exact hj2_ltK
          exact ⟨h0 ▸ S.θseq_mono e₂ hlt0, hK ▸ S.θseq_mono e₂ hltK⟩
        dsimp only [SubdivData.rawArc] at heq'
        rw [hC] at heq'
        have hexp : Complex.exp ((S.θseq e₁ j₁' : ℂ) * Complex.I) = Complex.exp ((S.θseq e₂ j₂' : ℂ) * Complex.I) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (CA.hr_pos _ (CA.hedgeCircle_mem e₂)).ne') (add_left_cancel heq')
        exact CA.hdisj_same_circle e₁ e₂ hne hC _ h1_lt _ h2_lt (StraightPlanarGraph.coe_angle_eq_of_exp_eq hexp)
      · exact Set.disjoint_left.mp (S.toTauData.subArc_disj e₁ e₂ q₁ q₂ hC) hq1 (heq' ▸ hq2)
    hbend_not_seg := fun e₁ e₂ hne j₁ i₂ hb1 hmem => by
      obtain ⟨j₁', hj1', hpt1⟩ := S.σ_bend e₁ j₁ hb1
      obtain ⟨q₁, hq1⟩ := S.bend_in_subArc e₁ j₁' hj1'
      rw [hpt1, S.σ_open e₂ i₂] at hmem
      by_cases hC : CA.edgeCircle e₁ = CA.edgeCircle e₂
      · -- Same circle: every open segment point of S.rawArc e₂ has ‖p - C.1‖ < C.2, whereas pts j₁' has = C.2!
        have hr := CA.hr_pos (CA.edgeCircle e₂) (CA.hedgeCircle_mem e₂)
        set s2 := S.σOf e₂ i₂
        have hi2_ltK : s2.1 < S.K e₂ := s2.2
        have hlt2 : 0 < S.θseq e₂ ⟨s2.1 + 1, by omega⟩ - S.θseq e₂ ⟨s2.1, by omega⟩ :=
          sub_pos.mpr (S.θseq_mono e₂ (by simp only [Fin.lt_def]; omega))
        dsimp only [SubdivData.rawArc, PolyArc.segOpen, PolyArc.segStart, PolyArc.segEnd] at hmem
        rw [openSegment_symm] at hmem
        have hr2 : S.θseq e₂ ⟨s2.1, by omega⟩ = S.θseq e₂ ⟨s2.1 + 1, by omega⟩ -
            (S.θseq e₂ ⟨s2.1 + 1, by omega⟩ - S.θseq e₂ ⟨s2.1, by omega⟩) := by ring
        rw [hr2] at hmem
        have hball := (chord_openSegment_ball_and_angle hr hlt2 (S.θseq_step_lt e₂ ⟨s2.1, hi2_ltK⟩) hmem).1
        have hnorm : ‖(S.rawArc e₁).pts j₁' - (CA.edgeCircle e₂).1‖ = (CA.edgeCircle e₂).2 := by
          dsimp only [SubdivData.rawArc]; rw [hC, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
        dsimp only [SubdivData.rawArc] at hnorm
        linarith
      · rcases S.seg_class e₂ (S.σOf e₂ i₂) with ⟨v₂, _, _, _, _, hb2⟩ | ⟨_, z₂, _, hz2Z, _, _, _, _, hb2⟩ | ⟨q₂, _, hnear2⟩
        · have hge := S.toTauData.subArc_ge_tau e₁ q₁ _ hq1 v₂.1 (Finset.mem_union_left _ v₂.2)
          linarith [hb2 _ hmem]
        · have hge := S.toTauData.subArc_ge_tau e₁ q₁ _ hq1 z₂ (Finset.mem_union_right _ hz2Z)
          linarith [hb2 _ hmem]
        · obtain ⟨p₂, hp2, hd2⟩ := hnear2 _ (openSegment_subset_segment ℝ _ _ hmem)
          have hsep := S.hδ_sep e₁ e₂ q₁ q₂ hC _ hq1 p₂ hp2
          have h1 : ‖(S.rawArc e₁).pts j₁' - p₂‖ < S.δ / 3 := lt_of_lt_of_le hd2 (min_le_left _ _)
          linarith [S.hδ_pos]
    hseg_transverse := fun e₁ e₂ hne i₁ i₂ hne_int => by
      rw [S.σ_open e₁ i₁, S.σ_open e₂ i₂] at hne_int
      have hcr := (S.raw_inter e₁ e₂ hne (S.σOf e₁ i₁) (S.σOf e₂ i₂) hne_int).2.1
      rcases S.σ_dir e₁ i₁ with h1 | h1 <;> rcases S.σ_dir e₂ i₂ with h2 | h2
      · rwa [h1, h2]
      · rw [h1, h2, cross2_neg_right]; exact neg_ne_zero.mpr hcr
      · rw [h1, h2, cross2_neg_left]; exact neg_ne_zero.mpr hcr
      · rw [h1, h2, cross2_neg_left, cross2_neg_right, neg_neg]; exact hcr }

open scoped Classical in
private lemma uniq_arc_of_emb_eq {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (ea eb : CanonEdge H) (qa : Fin (CA.mOf ea)) (qb : Fin (CA.mOf eb))
    (hCeq : CA.edgeCircle ea = CA.edgeCircle eb)
    (hze : (CA.edgeCircle ea).1 + ((CA.edgeCircle ea).2 : ℂ) * Complex.exp ((CA.embOf ea qa : ℂ) * Complex.I) =
           (CA.edgeCircle eb).1 + ((CA.edgeCircle eb).2 : ℂ) * Complex.exp ((CA.embOf eb qb : ℂ) * Complex.I)) :
    ea = eb ∧ qa.1 = qb.1 := by
  have hma := Finset.mem_filter.mp (show CA.embOf ea qa ∈ CA.Zang ea from Finset.orderEmbOfFin_mem (CA.Zang ea) rfl qa)
  have hmb := Finset.mem_filter.mp (show CA.embOf eb qb ∈ CA.Zang eb from Finset.orderEmbOfFin_mem (CA.Zang eb) rfl qb)
  rw [hCeq] at hze
  have hexp : Complex.exp ((CA.embOf ea qa : ℂ) * Complex.I) = Complex.exp ((CA.embOf eb qb : ℂ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (CA.hr_pos _ (CA.hedgeCircle_mem eb)).ne') (add_left_cancel hze)
  have hang := StraightPlanarGraph.coe_angle_eq_of_exp_eq hexp
  have hea_eq : ea = eb := by
    by_contra hne
    exact CA.hdisj_same_circle ea eb hne hCeq _ ⟨hma.2.1, hma.2.2.1⟩ _ ⟨hmb.2.1, hmb.2.2.1⟩ hang
  subst hea_eq
  refine ⟨rfl, ?_⟩
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hm1 : CA.embOf ea qa - CA.θstart ea ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
    ⟨by linarith [hma.2.1], by linarith [hma.2.2.1, CA.hspan_lt ea]⟩
  have hm2 : CA.embOf ea qb - CA.θstart ea ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
    ⟨by linarith [hmb.2.1], by linarith [hmb.2.2.1, CA.hspan_lt ea]⟩
  have hsub : ((CA.embOf ea qa - CA.θstart ea : ℝ) : Real.Angle) = ((CA.embOf ea qb - CA.θstart ea : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hang]
  have heq_ang : CA.embOf ea qa = CA.embOf ea qb := by linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ico hm1 hm2).mp hsub]
  exact congr_arg Fin.val ((CA.embOf ea).injective heq_ang)

open scoped Classical in
private noncomputable def crossPt {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e₁ e₂ : CanonEdge H) (i₁ : Fin (S.orientArc e₁).k) (i₂ : Fin (S.orientArc e₂).k)
    (h : e₁ ≠ e₂ ∧ ((S.orientArc e₁).segOpen i₁ ∩ (S.orientArc e₂).segOpen i₂).Nonempty) : ℂ :=
  let hi := S.raw_inter e₁ e₂ h.1 (S.σOf e₁ i₁) (S.σOf e₂ i₂) (by rw [← S.σ_open, ← S.σ_open]; exact h.2)
  Classical.choose (Classical.choose_spec (Classical.choose_spec hi.2.2))

open scoped Classical in
private lemma crossPt_spec {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) (e₁ e₂ : CanonEdge H) (i₁ : Fin (S.orientArc e₁).k) (i₂ : Fin (S.orientArc e₂).k)
    (h : e₁ ≠ e₂ ∧ ((S.orientArc e₁).segOpen i₁ ∩ (S.orientArc e₂).segOpen i₂).Nonempty) :
    CA.edgeCircle e₁ ≠ CA.edgeCircle e₂ ∧
    ∃ (q₁ : Fin (CA.mOf e₁)) (q₂ : Fin (CA.mOf e₂)),
      S.crossPt e₁ e₂ i₁ i₂ h = (CA.edgeCircle e₁).1 + ((CA.edgeCircle e₁).2 : ℂ) * Complex.exp ((CA.embOf e₁ q₁ : ℂ) * Complex.I) ∧
      S.crossPt e₁ e₂ i₁ i₂ h = (CA.edgeCircle e₂).1 + ((CA.edgeCircle e₂).2 : ℂ) * Complex.exp ((CA.embOf e₂ q₂ : ℂ) * Complex.I) ∧
      (S.σOf e₁ i₁).1 = 1 + q₁.1 * (S.M + 1) + S.M ∧
      (S.σOf e₂ i₂).1 = 1 + q₂.1 * (S.M + 1) + S.M := by
  have hi := S.raw_inter e₁ e₂ h.1 (S.σOf e₁ i₁) (S.σOf e₂ i₂) (by rw [← S.σ_open, ← S.σ_open]; exact h.2)
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hi.2.2))
  exact ⟨hi.1, Classical.choose hi.2.2, Classical.choose (Classical.choose_spec hi.2.2),
    hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩

open scoped Classical in
private lemma orient_crossTuples_le {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) :
    (((Finset.univ : Finset (Σ e₁ : CanonEdge H, Σ e₂ : CanonEdge H,
        Fin (S.orientArc e₁).k × Fin (S.orientArc e₂).k)).filter fun t =>
      t.1 ≠ t.2.1 ∧ ((S.orientArc t.1).segOpen t.2.2.1 ∩ (S.orientArc t.2.1).segOpen t.2.2.2).Nonempty).card) ≤
      2 * CA.circles.card ^ 2 := by
  let Target := CA.circles.biUnion fun C₁ =>
    (CA.circles.erase C₁).biUnion fun C₂ =>
      (circleInterFinset C₁ C₂).image fun z => (C₁, C₂, z)
  have hTarget_le : Target.card ≤ 2 * CA.circles.card ^ 2 := by
    calc Target.card
        ≤ ∑ C₁ ∈ CA.circles,
            ((CA.circles.erase C₁).biUnion fun C₂ => (circleInterFinset C₁ C₂).image fun z => (C₁, C₂, z)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ C₁ ∈ CA.circles, ∑ C₂ ∈ CA.circles.erase C₁,
            ((circleInterFinset C₁ C₂).image fun z => (C₁, C₂, z)).card :=
          Finset.sum_le_sum fun C₁ _ => Finset.card_biUnion_le
      _ ≤ ∑ _C₁ ∈ CA.circles, ∑ _C₂ ∈ CA.circles.erase _C₁, 2 :=
          Finset.sum_le_sum fun C₁ _ => Finset.sum_le_sum fun C₂ _ =>
            Finset.card_image_le.trans (card_circleInterFinset_le_two C₁ C₂)
      _ ≤ ∑ _C₁ ∈ CA.circles, 2 * CA.circles.card := by
          refine Finset.sum_le_sum fun C₁ _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          have hle : (CA.circles.erase C₁).card ≤ CA.circles.card := Finset.card_erase_le
          omega
      _ = 2 * CA.circles.card ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  let f : (Σ e₁ : CanonEdge H, Σ e₂ : CanonEdge H, Fin (S.orientArc e₁).k × Fin (S.orientArc e₂).k) →
      (ℂ × ℝ) × (ℂ × ℝ) × ℂ := fun t =>
    if h : t.1 ≠ t.2.1 ∧ ((S.orientArc t.1).segOpen t.2.2.1 ∩ (S.orientArc t.2.1).segOpen t.2.2.2).Nonempty then
      (CA.edgeCircle t.1, CA.edgeCircle t.2.1, S.crossPt t.1 t.2.1 t.2.2.1 t.2.2.2 h)
    else ((0, 0), (0, 0), 0)
  refine (Finset.card_le_card_of_injOn f ?_ ?_).trans hTarget_le
  · intro t ht
    have h := (Finset.mem_filter.mp ht).2
    have hft : f t = (CA.edgeCircle t.1, CA.edgeCircle t.2.1, S.crossPt t.1 t.2.1 t.2.2.1 t.2.2.2 h) := dite_eq_left h
    rw [hft]
    obtain ⟨hCne, q₁, q₂, hz1eq, hz2eq, _, _⟩ := S.crossPt_spec t.1 t.2.1 t.2.2.1 t.2.2.2 h
    have hC1 := CA.hedgeCircle_mem t.1; have hC2 := CA.hedgeCircle_mem t.2.1
    have hz1 : ‖S.crossPt t.1 t.2.1 t.2.2.1 t.2.2.2 h - (CA.edgeCircle t.1).1‖ = (CA.edgeCircle t.1).2 := by
      rw [hz1eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (CA.hr_pos _ hC1).le, norm_exp_mul_I, mul_one]
    have hz2 : ‖S.crossPt t.1 t.2.1 t.2.2.1 t.2.2.2 h - (CA.edgeCircle t.2.1).1‖ = (CA.edgeCircle t.2.1).2 := by
      rw [hz2eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (CA.hr_pos _ hC2).le, norm_exp_mul_I, mul_one]
    refine Finset.mem_biUnion.mpr ⟨CA.edgeCircle t.1, hC1,
      Finset.mem_biUnion.mpr ⟨CA.edgeCircle t.2.1, Finset.mem_erase.mpr ⟨hCne.symm, hC2⟩,
        Finset.mem_image.mpr ⟨S.crossPt t.1 t.2.1 t.2.2.1 t.2.2.2 h,
          (mem_circleInterFinset_iff hCne (CA.hr_pos _ hC1) (CA.hr_pos _ hC2) _).mpr ⟨hz1, hz2⟩, rfl⟩⟩⟩
  · intro ta hta tb htb heq
    have ha := (Finset.mem_filter.mp hta).2
    have hb := (Finset.mem_filter.mp htb).2
    have hfa : f ta = (CA.edgeCircle ta.1, CA.edgeCircle ta.2.1, S.crossPt ta.1 ta.2.1 ta.2.2.1 ta.2.2.2 ha) := dite_eq_left ha
    have hfb : f tb = (CA.edgeCircle tb.1, CA.edgeCircle tb.2.1, S.crossPt tb.1 tb.2.1 tb.2.2.1 tb.2.2.2 hb) := dite_eq_left hb
    rw [hfa, hfb] at heq
    have hC1_eq : CA.edgeCircle ta.1 = CA.edgeCircle tb.1 := congr_arg Prod.fst heq
    have hC2_eq : CA.edgeCircle ta.2.1 = CA.edgeCircle tb.2.1 := congr_arg (fun p => p.2.1) heq
    have hz_eq : S.crossPt ta.1 ta.2.1 ta.2.2.1 ta.2.2.2 ha = S.crossPt tb.1 tb.2.1 tb.2.2.1 tb.2.2.2 hb :=
      congr_arg (fun p => p.2.2) heq
    obtain ⟨_, qa1, qa2, hza1, hza2, hsa1, hsa2⟩ := S.crossPt_spec ta.1 ta.2.1 ta.2.2.1 ta.2.2.2 ha
    obtain ⟨_, qb1, qb2, hzb1, hzb2, hsb1, hsb2⟩ := S.crossPt_spec tb.1 tb.2.1 tb.2.2.1 tb.2.2.2 hb
    obtain ⟨he1, hq1⟩ := uniq_arc_of_emb_eq ta.1 tb.1 qa1 qb1 hC1_eq (hza1.symm.trans (hz_eq.trans hzb1))
    obtain ⟨he2, hq2⟩ := uniq_arc_of_emb_eq ta.2.1 tb.2.1 qa2 qb2 hC2_eq (hza2.symm.trans (hz_eq.trans hzb2))
    rcases ta with ⟨ea1, ea2, ia1, ia2⟩
    rcases tb with ⟨eb1, eb2, ib1, ib2⟩
    dsimp only at he1 he2 hq1 hq2 hsa1 hsa2 hsb1 hsb2
    subst he1; subst he2
    have hsi1 : S.σOf ea1 ia1 = S.σOf ea1 ib1 := by
      rw [hq1] at hsa1; exact Fin.ext (by omega)
    have hsi2 : S.σOf ea2 ia2 = S.σOf ea2 ib2 := by
      rw [hq2] at hsa2; exact Fin.ext (by omega)
    rw [(S.σOf ea1).injective hsi1, (S.σOf ea2).injective hsi2]

open scoped Classical in
private lemma buildGoodDrawing_ordCrossings_le {V : Finset ℂ} {H : SimpleGraph V} {CA : CircleArcDrawing V H}
    (S : SubdivData CA) :
    (S.buildGoodDrawing.ordCrossings : ℝ) ≤ 2 * (CA.circles.card : ℝ) ^ 2 := by
  have hord_eq : S.buildGoodDrawing.ordCrossings =
      ((Finset.univ : Finset (Σ e₁ : CanonEdge H, Σ e₂ : CanonEdge H,
          Fin (S.orientArc e₁).k × Fin (S.orientArc e₂).k)).filter fun t =>
        t.1 ≠ t.2.1 ∧ ((S.orientArc t.1).segOpen t.2.2.1 ∩ (S.orientArc t.2.1).segOpen t.2.2.2).Nonempty).card := by
    dsimp only [GoodDrawing.ordCrossings, GoodDrawing.segCrossCount, buildGoodDrawing]
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₁)]
    have hself : ∑ x : Fin (S.orientArc e₁).k × Fin (S.orientArc e₁).k,
        (if e₁ ≠ e₁ ∧ ((S.orientArc e₁).segOpen x.1 ∩ (S.orientArc e₁).segOpen x.2).Nonempty then 1 else 0) = 0 := by
      simp
    rw [hself, zero_add]
    refine Finset.sum_congr rfl fun e₂ he₂ => ?_
    have hne : e₁ ≠ e₂ := (Finset.mem_erase.mp he₂).1.symm
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => by simp [hne]
  exact_mod_cast (hord_eq ▸ S.orient_crossTuples_le)

end SubdivData

/-- **Main Theorem of Part 5:** Every `CircleArcDrawing V H` converts into a `GoodDrawing V H`
with `ordCrossings ≤ 2 * |circles|²`. -/
private theorem exists_goodDrawing {V : Finset ℂ} {H : SimpleGraph V}
    (CA : CircleArcDrawing V H) :
    ∃ D : GoodDrawing V H, (D.ordCrossings : ℝ) ≤ 2 * (CA.circles.card : ℝ) ^ 2 := by
  obtain ⟨T⟩ := CA.exists_tauData
  obtain ⟨S⟩ := T.exists_subdivData
  exact ⟨S.buildGoodDrawing, S.buildGoodDrawing_ordCrossings_le⟩

end CircleArcDrawing

/-! ### Part 6: Mathialagan's Bipartite Distinct Distances Theorem and Corollaries -/

private noncomputable def e2c (p : ℝ²) : ℂ := ⟨p 0, p 1⟩

private lemma e2c_inj : Function.Injective e2c := by
  intro p q h
  have hre : p 0 = q 0 := congr_arg Complex.re h
  have him : p 1 = q 1 := congr_arg Complex.im h
  ext i
  fin_cases i
  · exact hre
  · exact him

private lemma norm_e2c_sub (p q : ℝ²) : ‖e2c p - e2c q‖ = dist p q := by
  have h1 : ‖e2c p - e2c q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [e2c, Complex.sub_re, Complex.sub_im]
    ring
  have h2 : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := dist_sq_eq p q
  nlinarith [norm_nonneg (e2c p - e2c q), dist_nonneg (x := p) (y := q)]

/-- If two points at angles `α` and `α + span` (`0 < span < 2π`) on the circle `∂B(p₁, r)` are
equidistant from `p₂ ≠ p₁`, then the midpoint angle `α + span / 2` matches `arg(p₂ - p₁)` modulo `π`. -/
private lemma circle_equidistant_midpoint_angle {p₁ p₂ : ℂ} (hne : p₁ ≠ p₂)
    {r α span : ℝ} (hr : 0 < r) (hsp0 : 0 < span) (hsp2 : span < 2 * Real.pi)
    (heq : ‖(p₁ + (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) - p₂‖ =
           ‖(p₁ + (r : ℂ) * Complex.exp (((α + span : ℝ) : ℂ) * Complex.I)) - p₂‖) :
    (((α + span / 2 : ℝ) : Real.Angle) = (Complex.arg (p₂ - p₁) : Real.Angle)) ∨
    (((α + span / 2 : ℝ) : Real.Angle) = ((Complex.arg (p₂ - p₁) + Real.pi : ℝ) : Real.Angle)) := by
  let d := p₂ - p₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  set r_d := ‖d‖
  let φ := Complex.arg d
  have hd_polar : d = (r_d : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I d).symm
  have hlaw : ∀ θ : ℝ,
      ‖(p₁ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - p₂‖ ^ 2 =
        r ^ 2 + r_d ^ 2 - 2 * r * r_d * Real.cos (θ - φ) := by
    intro θ
    have hfac : (p₁ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - p₂ =
        Complex.exp ((φ : ℂ) * Complex.I) *
          ((r : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) - (r_d : ℂ)) := by
      have hexp : Complex.exp ((φ : ℂ) * Complex.I) *
          Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hsub : (p₁ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - p₂ =
          (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d := by dsimp [d]; ring
      rw [hsub, hd_polar, ← hexp]; ring
    rw [hfac, norm_mul, norm_exp_mul_I, one_mul, Complex.sq_norm, Complex.normSq_apply,
      Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq (θ - φ)
    nlinarith
  have hsq : ‖(p₁ + (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) - p₂‖ ^ 2 =
      ‖(p₁ + (r : ℂ) * Complex.exp (((α + span : ℝ) : ℂ) * Complex.I)) - p₂‖ ^ 2 := by
    rw [heq]
  rw [hlaw α, hlaw (α + span)] at hsq
  have hcos_eq : Real.cos (α - φ) = Real.cos (α + span - φ) := by
    have h2rd : 0 < 2 * r * ‖d‖ := by positivity
    nlinarith
  have hprod : 2 * Real.sin ((α + span / 2) - φ) * Real.sin (span / 2) = 0 := by
    have hc := Real.cos_sub_cos (α - φ) (α + span - φ)
    have h1 : ((α - φ) + (α + span - φ)) / 2 = (α + span / 2) - φ := by ring
    have h2 : ((α - φ) - (α + span - φ)) / 2 = -(span / 2) := by ring
    rw [h1, h2, Real.sin_neg] at hc
    linarith
  have hsin_sp : 0 < Real.sin (span / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin0 : Real.sin ((α + span / 2) - φ) = 0 := by nlinarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    have hval : α + span / 2 = φ + (m : ℤ) • (2 * Real.pi) := by
      rw [zsmul_eq_mul]; push_cast at hk; linarith
    rw [hval, Real.Angle.coe_add]
    change (φ : AddCircle (2 * Real.pi)) + (((m : ℤ) • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]; rfl
  · right
    have hval : α + span / 2 = (φ + Real.pi) + (m : ℤ) • (2 * Real.pi) := by
      rw [zsmul_eq_mul]; push_cast at hk; linarith
    rw [hval, Real.Angle.coe_add]
    change ((φ + Real.pi : ℝ) : AddCircle (2 * Real.pi)) +
      (((m : ℤ) • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]; rfl

private lemma eq_of_coe_angle_eq_mem_Ioc {a b : ℝ}
    (ha : a ∈ Set.Ioc (-Real.pi) Real.pi) (hb : b ∈ Set.Ioc (-Real.pi) Real.pi)
    (heq : ((a : ℝ) : Real.Angle) = ((b : ℝ) : Real.Angle)) : a = b := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h1 : Real.pi - a ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h2 : Real.pi - b ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hsub : ((Real.pi - a : ℝ) : Real.Angle) = ((Real.pi - b : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, heq]
  linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp hsub]

/-- Cyclic circular-arc decomposition of the points of `V` on a single circle `C` with `≥ 3` points. -/
private structure CircleCyclicArcs (V : Finset ℂ) (C : ℂ × ℝ) where
  k : ℕ
  hk3 : 3 ≤ k
  hk_eq : k = (V.filter fun q => ‖q - C.1‖ = C.2).card
  verts : Fin k → V
  θs : Fin k → ℝ
  sp : Fin k → ℝ
  hverts_inj : Function.Injective verts
  hsp_pos : ∀ j, 0 < sp j
  hsp_lt : ∀ j, sp j < 2 * Real.pi
  hstart : ∀ j, C.1 + (C.2 : ℂ) * Complex.exp ((θs j : ℂ) * Complex.I) = (verts j : ℂ)
  hend : ∀ j, C.1 + (C.2 : ℂ) * Complex.exp (((θs j + sp j : ℝ) : ℂ) * Complex.I) =
    (verts ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : ℂ)
  hno_vert : ∀ (j : Fin k) (v : V) (θ : ℝ), θ ∈ Set.Ioo (θs j) (θs j + sp j) →
    C.1 + (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ (v : ℂ)
  hdisj : ∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ →
    ∀ θ₁ ∈ Set.Ioo (θs j₁) (θs j₁ + sp j₁),
    ∀ θ₂ ∈ Set.Ioo (θs j₂) (θs j₂ + sp j₂),
    ((θ₁ : ℝ) : Real.Angle) ≠ ((θ₂ : ℝ) : Real.Angle)

private lemma CircleCyclicArcs.edge_ne_self {V : Finset ℂ} {C : ℂ × ℝ}
    (CA : CircleCyclicArcs V C) (j : Fin CA.k) :
    CA.verts j ≠ CA.verts ⟨(j.1 + 1) % CA.k, Nat.mod_lt _ (by have := CA.hk3; omega)⟩ := by
  intro h
  have hval := congr_arg Fin.val (CA.hverts_inj h)
  dsimp at hval
  have hj := j.2; have hk := CA.hk3
  by_cases hlt : j.1 + 1 < CA.k
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show j.1 + 1 = CA.k by omega, Nat.mod_self] at hval; omega

private lemma CircleCyclicArcs.sym2_inj {V : Finset ℂ} {C : ℂ × ℝ}
    (CA : CircleCyclicArcs V C) :
    Function.Injective (fun j : Fin CA.k =>
      s(CA.verts j, CA.verts ⟨(j.1 + 1) % CA.k, Nat.mod_lt _ (by have := CA.hk3; omega)⟩)) := by
  intro j₁ j₂ h
  rw [Sym2.eq_iff] at h
  have h1 := j₁.2; have h2 := j₂.2; have hk := CA.hk3
  rcases h with ⟨ha, _⟩ | ⟨ha, hb⟩
  · exact CA.hverts_inj ha
  · have hva := congr_arg Fin.val (CA.hverts_inj ha)
    have hvb := congr_arg Fin.val (CA.hverts_inj hb)
    dsimp at hva hvb
    by_cases hl1 : j₁.1 + 1 < CA.k <;> by_cases hl2 : j₂.1 + 1 < CA.k
    · rw [Nat.mod_eq_of_lt hl1] at hvb; rw [Nat.mod_eq_of_lt hl2] at hva; omega
    · rw [Nat.mod_eq_of_lt hl1] at hvb; rw [show j₂.1 + 1 = CA.k by omega, Nat.mod_self] at hva; omega
    · rw [show j₁.1 + 1 = CA.k by omega, Nat.mod_self] at hvb; rw [Nat.mod_eq_of_lt hl2] at hva; omega
    · rw [show j₁.1 + 1 = CA.k by omega, Nat.mod_self] at hvb
      rw [show j₂.1 + 1 = CA.k by omega, Nat.mod_self] at hva; omega

private noncomputable def buildCircleCyclicArcs (V : Finset ℂ) (C : ℂ × ℝ)
    (hr : 0 < C.2) (hk3 : 3 ≤ (V.filter fun q => ‖q - C.1‖ = C.2).card) :
    CircleCyclicArcs V C := by
  classical
  let QC : Finset ℂ := V.filter fun q => ‖q - C.1‖ = C.2
  let k := QC.card
  have hk3' : 3 ≤ k := hk3
  have hinj_arg : Set.InjOn (fun q : ℂ => Complex.arg (q - C.1)) (QC : Set ℂ) := by
    intro q₁ hq1 q₂ hq2 harg
    dsimp only at harg
    have hn1 : ‖q₁ - C.1‖ = C.2 := (Finset.mem_filter.mp hq1).2
    have hn2 : ‖q₂ - C.1‖ = C.2 := (Finset.mem_filter.mp hq2).2
    have h1 := Complex.norm_mul_exp_arg_mul_I (q₁ - C.1)
    have h2 := Complex.norm_mul_exp_arg_mul_I (q₂ - C.1)
    rw [hn1, harg] at h1; rw [hn2] at h2
    exact sub_left_inj.mp (h1.symm.trans h2)
  let AC : Finset ℝ := QC.image fun q => Complex.arg (q - C.1)
  have hAC_card : AC.card = k := Finset.card_image_of_injOn hinj_arg
  let θC : Fin k ↪o ℝ := AC.orderEmbOfFin hAC_card
  have hθ_mem : ∀ j : Fin k, θC j ∈ AC := fun j => Finset.orderEmbOfFin_mem AC hAC_card j
  have hv_ex : ∀ j : Fin k, ∃ v : V, ‖(v : ℂ) - C.1‖ = C.2 ∧ Complex.arg ((v : ℂ) - C.1) = θC j := by
    intro j
    obtain ⟨q, hq, harg⟩ := Finset.mem_image.mp (hθ_mem j)
    exact ⟨⟨q, (Finset.mem_filter.mp hq).1⟩, (Finset.mem_filter.mp hq).2, harg⟩
  let verts : Fin k → V := fun j => Classical.choose (hv_ex j)
  have hv_spec : ∀ j : Fin k, ‖(verts j : ℂ) - C.1‖ = C.2 ∧ Complex.arg ((verts j : ℂ) - C.1) = θC j :=
    fun j => Classical.choose_spec (hv_ex j)
  have hθ_range : ∀ j : Fin k, θC j ∈ Set.Ioc (-Real.pi) Real.pi := fun j => by
    rw [← (hv_spec j).2]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  let sp : Fin k → ℝ := fun j =>
    if h : j.1 + 1 < k then θC ⟨j.1 + 1, h⟩ - θC j
    else (θC ⟨0, by omega⟩ + 2 * Real.pi) - θC j
  have hsp_pos : ∀ j : Fin k, 0 < sp j := by
    intro j; dsimp only [sp]; split_ifs with h
    · exact sub_pos.mpr (θC.strictMono (by simp only [Fin.lt_def]; omega))
    · linarith [(hθ_range ⟨0, by omega⟩).1, (hθ_range j).2]
  have hsp_lt : ∀ j : Fin k, sp j < 2 * Real.pi := by
    intro j; dsimp only [sp]; split_ifs with h
    · linarith [(hθ_range j).1, (hθ_range ⟨j.1 + 1, h⟩).2]
    · have h0lt : θC ⟨0, by omega⟩ < θC j := θC.strictMono (by simp only [Fin.lt_def]; omega)
      linarith
  have hstart : ∀ j : Fin k, C.1 + (C.2 : ℂ) * Complex.exp ((θC j : ℂ) * Complex.I) = (verts j : ℂ) := by
    intro j
    have hp := Complex.norm_mul_exp_arg_mul_I ((verts j : ℂ) - C.1)
    rw [(hv_spec j).1, (hv_spec j).2] at hp
    linear_combination hp
  have hend : ∀ j : Fin k,
      C.1 + (C.2 : ℂ) * Complex.exp (((θC j + sp j : ℝ) : ℂ) * Complex.I) =
        (verts ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : ℂ) := by
    intro j; dsimp only [sp]; split_ifs with h
    · rw [add_sub_cancel, show (⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.1 + 1, h⟩ from
        Fin.ext (Nat.mod_eq_of_lt h)]
      exact hstart ⟨j.1 + 1, h⟩
    · have hmod : (⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show j.1 + 1 = k by have := j.2; omega, Nat.mod_self])
      rw [hmod, add_sub_cancel, show ((θC ⟨0, by omega⟩ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (θC ⟨0, by omega⟩ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact hstart ⟨0, by omega⟩
  -- Normalize any θ ∈ (θC j, θC j + sp j) into (-π, π] preserving Real.Angle
  let normAng : ℝ → ℝ := fun θ => if θ ≤ Real.pi then θ else θ - 2 * Real.pi
  have hnorm_angle : ∀ θ : ℝ, ((normAng θ : ℝ) : Real.Angle) = ((θ : ℝ) : Real.Angle) := by
    intro θ; dsimp only [normAng]; split_ifs
    · rfl
    · rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  have hnorm_mem : ∀ (j : Fin k) (θ : ℝ), θ ∈ Set.Ioo (θC j) (θC j + sp j) →
      normAng θ ∈ Set.Ioc (-Real.pi) Real.pi ∧
      (∀ (h : j.1 + 1 < k), θC j < normAng θ ∧ normAng θ < θC ⟨j.1 + 1, h⟩) ∧
      (¬(j.1 + 1 < k) → θC ⟨k - 1, by omega⟩ < normAng θ ∨ normAng θ < θC ⟨0, by omega⟩) := by
    intro j θ hθ
    dsimp only [sp] at hθ
    by_cases h : j.1 + 1 < k
    · rw [dite_eq_left h, add_sub_cancel] at hθ
      have hle : θ ≤ Real.pi := le_trans hθ.2.le (hθ_range ⟨j.1 + 1, h⟩).2
      have hna : normAng θ = θ := by dsimp [normAng]; exact ite_eq_left hle
      rw [hna]
      exact ⟨⟨lt_trans (hθ_range j).1 hθ.1, hle⟩, fun _ => hθ, fun hn => (hn h).elim⟩
    · rw [dite_eq_right h, add_sub_cancel] at hθ
      have hjk : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
      have hθ1 : θC ⟨k - 1, by omega⟩ < θ := by rw [← hjk]; exact hθ.1
      have hθ2 : θ < θC ⟨0, by omega⟩ + 2 * Real.pi := hθ.2
      dsimp only [normAng]
      split_ifs with hle
      · refine ⟨⟨lt_trans (hθ_range ⟨k - 1, by omega⟩).1 hθ1, hle⟩, fun hc => (h hc).elim,
          fun _ => Or.inl hθ1⟩
      · push Not at hle
        refine ⟨⟨by linarith, by linarith [(hθ_range ⟨0, by omega⟩).2]⟩, fun hc => (h hc).elim,
          fun _ => Or.inr (by linarith)⟩
  refine
    { k := k
      hk3 := hk3
      hk_eq := rfl
      verts := verts
      θs := θC
      sp := sp
      hverts_inj := fun j₁ j₂ h => θC.injective ((hv_spec j₁).2.symm.trans ((congr_arg (fun v : V => Complex.arg ((v : ℂ) - C.1)) h).trans (hv_spec j₂).2))
      hsp_pos := hsp_pos
      hsp_lt := hsp_lt
      hstart := hstart
      hend := hend
      hno_vert := fun j v θ hθ hv_eq => by
        have hvn : ‖(v : ℂ) - C.1‖ = C.2 := by
          rw [← hv_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
        have hv_mem : Complex.arg ((v : ℂ) - C.1) ∈ AC :=
          Finset.mem_image.mpr ⟨(v : ℂ), Finset.mem_filter.mpr ⟨v.2, hvn⟩, rfl⟩
        -- Express arg(v - C.1) = θC l for some l : Fin k
        have hex_l : ∃ l : Fin k, θC l = Complex.arg ((v : ℂ) - C.1) := by
          have hmem_range : Complex.arg ((v : ℂ) - C.1) ∈ Set.range θC := by
            rw [Finset.range_orderEmbOfFin]; exact hv_mem
          exact hmem_range
        obtain ⟨l, hl⟩ := hex_l
        have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θC l : ℂ) * Complex.I) := by
          have hp := Complex.norm_mul_exp_arg_mul_I ((v : ℂ) - C.1)
          rw [hvn, ← hl] at hp
          have hsub : (C.2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
              (C.2 : ℂ) * Complex.exp ((θC l : ℂ) * Complex.I) := by
            rw [hp, ← hv_eq]; ring
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hsub
        have hang_eq : ((normAng θ : ℝ) : Real.Angle) = ((θC l : ℝ) : Real.Angle) :=
          (hnorm_angle θ).trans (StraightPlanarGraph.coe_angle_eq_of_exp_eq hexp_eq)
        obtain ⟨hnm, hlt_c, hge_c⟩ := hnorm_mem j θ hθ
        have heq_r : normAng θ = θC l := eq_of_coe_angle_eq_mem_Ioc hnm (hθ_range l) hang_eq
        by_cases hj : j.1 + 1 < k
        · obtain ⟨ha, hb⟩ := hlt_c hj
          rw [heq_r] at ha hb
          have h1 : j.1 < l.1 := θC.lt_iff_lt.mp ha
          have h2 : l.1 < j.1 + 1 := θC.lt_iff_lt.mp hb
          omega
        · rcases hge_c hj with ha | hb
          · rw [heq_r] at ha
            have h1 : k - 1 < l.1 := θC.lt_iff_lt.mp ha
            have := l.2; omega
          · rw [heq_r] at hb
            have h2 : l.1 < 0 := θC.lt_iff_lt.mp hb
            omega
      hdisj := fun j₁ j₂ hne θ₁ hθ1 θ₂ hθ2 hang => by
        obtain ⟨hnm1, hlt1, hge1⟩ := hnorm_mem j₁ θ₁ hθ1
        obtain ⟨hnm2, hlt2, hge2⟩ := hnorm_mem j₂ θ₂ hθ2
        have heq_r : normAng θ₁ = normAng θ₂ := eq_of_coe_angle_eq_mem_Ioc hnm1 hnm2
          ((hnorm_angle θ₁).trans (hang.trans (hnorm_angle θ₂).symm))
        by_cases h1 : j₁.1 + 1 < k <;> by_cases h2 : j₂.1 + 1 < k
        · obtain ⟨a1, b1⟩ := hlt1 h1; obtain ⟨a2, b2⟩ := hlt2 h2
          rw [heq_r] at a1 b1
          have hne_v : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_v with hlt | hgt
          · have hle : θC ⟨j₁.1 + 1, h1⟩ ≤ θC j₂ := θC.monotone (by simp only [Fin.le_def]; omega)
            linarith
          · have hle : θC ⟨j₂.1 + 1, h2⟩ ≤ θC j₁ := θC.monotone (by simp only [Fin.le_def]; omega)
            linarith
        · obtain ⟨a1, b1⟩ := hlt1 h1
          rw [heq_r] at a1 b1
          rcases hge2 h2 with ha | hb
          · have hle : θC ⟨j₁.1 + 1, h1⟩ ≤ θC ⟨k - 1, by omega⟩ := θC.monotone (by simp only [Fin.le_def]; omega)
            linarith
          · have hle : θC ⟨0, by omega⟩ ≤ θC j₁ := θC.monotone (by simp only [Fin.le_def]; omega)
            linarith
        · obtain ⟨a2, b2⟩ := hlt2 h2
          rw [← heq_r] at a2 b2
          rcases hge1 h1 with ha | hb
          · have hle : θC ⟨j₂.1 + 1, h2⟩ ≤ θC ⟨k - 1, by omega⟩ := θC.monotone (by simp only [Fin.le_def]; omega)
            linarith
          · have hle : θC ⟨0, by omega⟩ ≤ θC j₂ := θC.monotone (by simp only [Fin.le_def]; omega)
            linarith
        · apply hne; apply Fin.ext; have := j₁.2; have := j₂.2; omega }

open scoped Classical in
private lemma mathialagan_badArcs_le (Pc V : Finset ℂ) (circles : Finset (ℂ × ℝ))
    (hcirc_spec : ∀ C ∈ circles, C.1 ∈ Pc ∧ 0 < C.2 ∧ 3 ≤ (V.filter fun q => ‖q - C.1‖ = C.2).card)
    (cyc : (C : {c // c ∈ circles}) → CircleCyclicArcs V C.1) :
    let allArcs : Finset (Σ C : {c // c ∈ circles}, Fin (cyc C).k) := Finset.univ
    let arcEdge : (Σ C : {c // c ∈ circles}, Fin (cyc C).k) → Sym2 V := fun a =>
      s((cyc a.1).verts a.2, (cyc a.1).verts ⟨(a.2.1 + 1) % (cyc a.1).k,
        Nat.mod_lt _ (by have := (cyc a.1).hk3; omega)⟩)
    (allArcs.filter fun a => 2 ≤ (allArcs.filter fun b => arcEdge b = arcEdge a).card).card ≤
      2 * circles.card * Pc.card := by
  intro allArcs arcEdge
  let badArcs := allArcs.filter fun a => 2 ≤ (allArcs.filter fun b => arcEdge b = arcEdge a).card
  have hex_p2 : ∀ a ∈ badArcs, ∃ p₂ ∈ Pc, p₂ ≠ a.1.1.1 ∧
      ‖((cyc a.1).verts a.2 : ℂ) - p₂‖ =
      ‖((cyc a.1).verts ⟨(a.2.1 + 1) % (cyc a.1).k, Nat.mod_lt _ (by have := (cyc a.1).hk3; omega)⟩ : ℂ) - p₂‖ := by
    intro a ha
    have hmult2 : 2 ≤ (allArcs.filter fun b => arcEdge b = arcEdge a).card :=
      (Finset.mem_filter.mp ha).2
    have hne_ex : ∃ b ∈ allArcs.filter (fun b => arcEdge b = arcEdge a), b ≠ a := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (allArcs.filter fun b => arcEdge b = arcEdge a).card)
      by_cases hxa : x = a
      · exact ⟨y, hy, hxa ▸ hxy.symm⟩
      · exact ⟨x, hx, hxa⟩
    obtain ⟨b, hb, hba⟩ := hne_ex
    have hbe : arcEdge b = arcEdge a := (Finset.mem_filter.mp hb).2
    have hc_ne : b.1.1.1 ≠ a.1.1.1 := by
      intro hc_eq
      have hCeq : b.1 = a.1 := by
        apply Subtype.ext; apply Prod.ext hc_eq
        have hmem_a : (cyc a.1).verts a.2 ∈ arcEdge a := Sym2.mem_mk_left _ _
        rw [← hbe] at hmem_a
        have hon_a : ‖((cyc a.1).verts a.2 : ℂ) - a.1.1.1‖ = a.1.1.2 := by
          rw [← (cyc a.1).hstart a.2, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hcirc_spec a.1.1 a.1.2).2.1.le, norm_exp_mul_I, mul_one]
        have hon_b : ‖((cyc a.1).verts a.2 : ℂ) - b.1.1.1‖ = b.1.1.2 := by
          rw [Sym2.mem_iff] at hmem_a
          rcases hmem_a with he | he
          · rw [he, ← (cyc b.1).hstart b.2, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hcirc_spec b.1.1 b.1.2).2.1.le, norm_exp_mul_I, mul_one]
          · rw [he, ← (cyc b.1).hend b.2, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hcirc_spec b.1.1 b.1.2).2.1.le, norm_exp_mul_I, mul_one]
        rw [← hon_b, hc_eq, hon_a]
      apply hba
      obtain ⟨C₁, j₁⟩ := a; obtain ⟨C₂, j₂⟩ := b
      dsimp at hCeq; rcases hCeq with rfl
      exact Sigma.ext rfl (heq_of_eq ((cyc C₂).sym2_inj hbe))
    refine ⟨b.1.1.1, (hcirc_spec b.1.1 b.1.2).1, hc_ne, ?_⟩
    have hon_b_all : ∀ v : V, v ∈ arcEdge b → ‖(v : ℂ) - b.1.1.1‖ = b.1.1.2 := by
      intro v hv; rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · rw [← (cyc b.1).hstart b.2, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hcirc_spec b.1.1 b.1.2).2.1.le, norm_exp_mul_I, mul_one]
      · rw [← (cyc b.1).hend b.2, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hcirc_spec b.1.1 b.1.2).2.1.le, norm_exp_mul_I, mul_one]
    have h1 := hon_b_all ((cyc a.1).verts a.2) (by rw [hbe]; exact Sym2.mem_mk_left _ _)
    have h2 := hon_b_all ((cyc a.1).verts ⟨(a.2.1 + 1) % (cyc a.1).k, Nat.mod_lt _ (by have := (cyc a.1).hk3; omega)⟩)
      (by rw [hbe]; exact Sym2.mem_mk_right _ _)
    exact h1.trans h2.symm
  let p2Of : (Σ C : {c // c ∈ circles}, Fin (cyc C).k) → ℂ := fun a =>
    if h : a ∈ badArcs then Classical.choose (hex_p2 a h) else 0
  let targets : Finset ({c // c ∈ circles} × ℂ) := circles.attach ×ˢ Pc
  have hpart_bad : badArcs.card ≤ ∑ x ∈ targets,
      (badArcs.filter fun a => a.1 = x.1 ∧ p2Of a = x.2).card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun a ha => ?_
      have hsp := Classical.choose_spec (hex_p2 a ha)
      refine Finset.mem_biUnion.mpr ⟨(a.1, p2Of a),
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, by dsimp [p2Of]; rw [dite_eq_left ha]; exact hsp.1⟩,
        Finset.mem_filter.mpr ⟨ha, rfl, rfl⟩⟩
    · intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a h1 h2
      exact hne (Prod.ext ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))
  have hfib_le2 : ∀ x ∈ targets, (badArcs.filter fun a => a.1 = x.1 ∧ p2Of a = x.2).card ≤ 2 := by
    rintro ⟨C, p₂⟩ _
    by_cases hc : C.1.1 = p₂
    · have hemp : (badArcs.filter fun a => a.1 = C ∧ p2Of a = p₂) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
        have hf := Finset.mem_filter.mp ha
        have hsp := Classical.choose_spec (hex_p2 a hf.1)
        have hp2 : p2Of a = Classical.choose (hex_p2 a hf.1) := by dsimp [p2Of]; rw [dite_eq_left hf.1]
        exact hsp.2.1 (by rw [← hp2, hf.2.2, ← hc, hf.2.1])
      rw [hemp]; simp
    · let angSet : Finset Real.Angle :=
        {(Complex.arg (p₂ - C.1.1) : Real.Angle), ((Complex.arg (p₂ - C.1.1) + Real.pi : ℝ) : Real.Angle)}
      have hcard2 : angSet.card ≤ 2 := Finset.card_le_two
      refine le_trans ?_ hcard2
      refine Finset.card_le_card_of_injOn
        (fun a => ((((cyc a.1).θs a.2 + (cyc a.1).sp a.2 / 2 : ℝ) : Real.Angle))) ?_ ?_
      · intro a ha
        have hf := Finset.mem_filter.mp ha
        obtain ⟨C', j'⟩ := a
        dsimp only at hf ⊢
        obtain ⟨ha_bad, rfl, hp2eq⟩ := hf
        have hsp := Classical.choose_spec (hex_p2 ⟨C', j'⟩ ha_bad)
        have hp2 : p2Of ⟨C', j'⟩ = Classical.choose (hex_p2 ⟨C', j'⟩ ha_bad) := by dsimp [p2Of]; rw [dite_eq_left ha_bad]
        have hdist := hsp.2.2
        rw [← hp2, hp2eq] at hdist
        rw [← (cyc C').hstart j', ← (cyc C').hend j'] at hdist
        have hmid := circle_equidistant_midpoint_angle hc
          (hcirc_spec C'.1 C'.2).2.1 ((cyc C').hsp_pos j') ((cyc C').hsp_lt j') hdist
        simp only [angSet, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact hmid
      · intro a₁ ha1 a₂ ha2 hang
        have hC1 : a₁.1 = C := (Finset.mem_filter.mp ha1).2.1
        have hC2 : a₂.1 = C := (Finset.mem_filter.mp ha2).2.1
        obtain ⟨C₁, j₁⟩ := a₁; obtain ⟨C₂, j₂⟩ := a₂
        dsimp only at hC1 hC2 hang ⊢
        rcases hC1 with rfl; rcases hC2 with rfl
        by_contra hne_sig
        have hj_ne : j₁ ≠ j₂ := fun h => hne_sig (by rw [h])
        exact (cyc C₂).hdisj j₁ j₂ hj_ne
          ((cyc C₂).θs j₁ + (cyc C₂).sp j₁ / 2) ⟨by linarith [(cyc C₂).hsp_pos j₁], by linarith [(cyc C₂).hsp_pos j₁]⟩
          ((cyc C₂).θs j₂ + (cyc C₂).sp j₂ / 2) ⟨by linarith [(cyc C₂).hsp_pos j₂], by linarith [(cyc C₂).hsp_pos j₂]⟩
          hang
  calc badArcs.card
      ≤ ∑ x ∈ targets, (badArcs.filter fun a => a.1 = x.1 ∧ p2Of a = x.2).card := hpart_bad
    _ ≤ ∑ _x ∈ targets, 2 := Finset.sum_le_sum hfib_le2
    _ = 2 * circles.card * Pc.card := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_attach]
        ring

open scoped Classical in
private lemma mathialagan_allArcs_lower (Pc V : Finset ℂ) (t : ℝ)
    (hdist_lt : ∀ p ∈ Pc, ((V.image fun q => ‖q - p‖).card : ℝ) < t)
    (radSet : ℂ → Finset ℝ)
    (hrad : ∀ p, radSet p = (V.image fun q => ‖q - p‖).filter fun r => 0 < r ∧ 3 ≤ (V.filter fun q => ‖q - p‖ = r).card)
    (circles : Finset (ℂ × ℝ))
    (hcircles : circles = Pc.biUnion fun p => (radSet p).image fun r => (p, r))
    (cyc : (C : {c // c ∈ circles}) → CircleCyclicArcs V C.1) :
    (Pc.card : ℝ) * (V.card : ℝ) - (Pc.card : ℝ) - 2 * (Pc.card : ℝ) * t ≤
      ((Finset.univ : Finset (Σ C : {c // c ∈ circles}, Fin (cyc C).k)).card : ℝ) := by
  have hcard_all : (Finset.univ : Finset (Σ C : {c // c ∈ circles}, Fin (cyc C).k)).card =
      ∑ C : {c // c ∈ circles}, (cyc C).k := by
    rw [Finset.card_univ, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun C _ => Fintype.card_fin _
  have hsum_eq : ∑ C : {c // c ∈ circles}, (cyc C).k =
      ∑ p ∈ Pc, ∑ r ∈ radSet p, (V.filter fun q => ‖q - p‖ = r).card := by
    have hstep1 : ∑ C : {c // c ∈ circles}, (cyc C).k =
        ∑ C ∈ circles, (V.filter fun q => ‖q - C.1‖ = C.2).card := by
      rw [Finset.sum_congr rfl fun C _ => (cyc C).hk_eq]
      exact Finset.sum_coe_sort circles (fun C => (V.filter fun q => ‖q - C.1‖ = C.2).card)
    rw [hstep1, hcircles, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_image (fun r₁ _ r₂ _ h => congr_arg Prod.snd h)]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro C h1 h2
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, _, hEq⟩ := Finset.mem_image.mp h2
      exact hne (congr_arg Prod.fst hEq).symm
  rw [hcard_all, hsum_eq]
  have hper_p : ∀ p ∈ Pc, (V.card : ℝ) - 1 - 2 * t ≤
      (∑ r ∈ radSet p, (V.filter fun q => ‖q - p‖ = r).card : ℝ) := by
    intro p hp
    let R := V.image fun q => ‖q - p‖
    have hrad_sub : radSet p ⊆ R := by rw [hrad p]; exact Finset.filter_subset _ _
    have hpart : V.card = ∑ r ∈ R, (V.filter fun q => ‖q - p‖ = r).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext q; simp only [R, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hq; exact ⟨‖q - p‖, ⟨q, hq, rfl⟩, hq, rfl⟩
        · rintro ⟨_, _, hq, _⟩; exact hq
      · intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro q h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsplit : ∑ r ∈ R, (V.filter fun q => ‖q - p‖ = r).card =
        ∑ r ∈ radSet p, (V.filter fun q => ‖q - p‖ = r).card +
        ∑ r ∈ R \ radSet p, (V.filter fun q => ‖q - p‖ = r).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hrad_sub]
    have hrest : ∑ r ∈ R \ radSet p, (V.filter fun q => ‖q - p‖ = r).card ≤ 1 + 2 * R.card := by
      have hle_each : ∀ r ∈ R \ radSet p,
          (V.filter fun q => ‖q - p‖ = r).card ≤ if r = 0 then 1 else 2 := by
        intro r hr
        have hrR : r ∈ R := (Finset.mem_sdiff.mp hr).1
        have hrNot : r ∉ radSet p := (Finset.mem_sdiff.mp hr).2
        split_ifs with hr0
        · subst hr0
          have hsub : (V.filter fun q => ‖q - p‖ = 0) ⊆ {p} := by
            intro q hq
            have := (Finset.mem_filter.mp hq).2
            rw [Finset.mem_singleton]; exact sub_eq_zero.mp (norm_eq_zero.mp this)
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hrpos : 0 < r := by
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hrR
            exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
          by_contra hgt; push Not at hgt
          apply hrNot; rw [hrad p]
          exact Finset.mem_filter.mpr ⟨hrR, hrpos, by omega⟩
      calc ∑ r ∈ R \ radSet p, (V.filter fun q => ‖q - p‖ = r).card
          ≤ ∑ r ∈ R \ radSet p, (if r = 0 then 1 else 2) := Finset.sum_le_sum hle_each
        _ ≤ ∑ _r ∈ R \ radSet p, 2 := Finset.sum_le_sum fun r _ => by split_ifs <;> omega
        _ = 2 * (R \ radSet p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 1 + 2 * R.card := by
            have := Finset.card_le_card (Finset.sdiff_subset (s := R) (t := radSet p))
            omega
    have hRlt : (R.card : ℝ) < t := hdist_lt p hp
    have hnat : V.card ≤ (∑ r ∈ radSet p, (V.filter fun q => ‖q - p‖ = r).card) + (1 + 2 * R.card) := by
      rw [hpart, hsplit]; omega
    have hreal : (V.card : ℝ) ≤ (∑ r ∈ radSet p, (V.filter fun q => ‖q - p‖ = r).card : ℝ) + (1 + 2 * (R.card : ℝ)) := by
      exact_mod_cast hnat
    linarith
  have hsumR := Finset.sum_le_sum hper_p
  rw [Finset.sum_const, nsmul_eq_mul] at hsumR
  push_cast
  linarith

open scoped Classical in
private lemma mathialagan_crossing_bound (V : Finset ℂ) (circles : Finset (ℂ × ℝ))
    (hcirc_pos : ∀ C ∈ circles, 0 < C.2)
    (cyc : (C : {c // c ∈ circles}) → CircleCyclicArcs V C.1)
    (hE6 : 6 * V.card ≤
      ((Finset.univ : Finset (Σ C : {c // c ∈ circles}, Fin (cyc C).k)).filter fun a =>
        ((Finset.univ : Finset (Σ C : {c // c ∈ circles}, Fin (cyc C).k)).filter fun b =>
          s((cyc b.1).verts b.2, (cyc b.1).verts ⟨(b.2.1 + 1) % (cyc b.1).k, Nat.mod_lt _ (by have := (cyc b.1).hk3; omega)⟩) =
          s((cyc a.1).verts a.2, (cyc a.1).verts ⟨(a.2.1 + 1) % (cyc a.1).k, Nat.mod_lt _ (by have := (cyc a.1).hk3; omega)⟩)).card = 1).card) :
    let allArcs : Finset (Σ C : {c // c ∈ circles}, Fin (cyc C).k) := Finset.univ
    let arcEdge : (Σ C : {c // c ∈ circles}, Fin (cyc C).k) → Sym2 V := fun a =>
      s((cyc a.1).verts a.2, (cyc a.1).verts ⟨(a.2.1 + 1) % (cyc a.1).k,
        Nat.mod_lt _ (by have := (cyc a.1).hk3; omega)⟩)
    let goodArcs := allArcs.filter fun a => (allArcs.filter fun b => arcEdge b = arcEdge a).card = 1
    ((goodArcs.card : ℝ) ^ 3) / (72 * (V.card : ℝ) ^ 2) ≤ (circles.card : ℝ) ^ 2 := by
  intro allArcs arcEdge goodArcs
  let goodEdges : Finset (Sym2 V) := goodArcs.image arcEdge
  have harcEdge_inj_good : Set.InjOn arcEdge (goodArcs : Set _) := by
    intro a₁ ha1 a₂ ha2 heq
    have hm1 : (allArcs.filter fun b => arcEdge b = arcEdge a₁).card = 1 :=
      (Finset.mem_filter.mp ha1).2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hm1
    have h1 : a₁ ∈ ({x} : Finset _) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, rfl⟩
    have h2 : a₂ ∈ ({x} : Finset _) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a₂, heq.symm⟩
    exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  let H : SimpleGraph V :=
    { Adj := fun u v => s(u, v) ∈ goodEdges
      symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
        rw [Sym2.eq_iff] at ha
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (cyc a.1).edge_ne_self a.2 (h1.trans h2.symm)
        · exact (cyc a.1).edge_ne_self a.2 (h1.trans h2.symm)⟩ }
  have hex_arc : ∀ e : CanonEdge H, ∃ a ∈ goodArcs, arcEdge a = s(e.1.1, e.1.2) := by
    intro e; exact Finset.mem_image.mp e.2.1
  let arcOf : CanonEdge H → Σ C : {c // c ∈ circles}, Fin (cyc C).k :=
    fun e => Classical.choose (hex_arc e)
  have harcOf_mem : ∀ e, arcOf e ∈ goodArcs := fun e => (Classical.choose_spec (hex_arc e)).1
  have harcOf_edge : ∀ e, arcEdge (arcOf e) = s(e.1.1, e.1.2) :=
    fun e => (Classical.choose_spec (hex_arc e)).2
  have hcard_E : ∀ (inst : Fintype (CanonEdge H)), @Fintype.card (CanonEdge H) inst = goodArcs.card := by
    intro inst
    rw [← @Finset.card_univ _ inst]
    refine Finset.card_bij (fun e _ => arcOf e) (fun e _ => harcOf_mem e) ?_ ?_
    · intro e₁ _ e₂ _ h
      have hsym : s(e₁.1.1, e₁.1.2) = s(e₂.1.1, e₂.1.2) :=
        (harcOf_edge e₁).symm.trans ((congr_arg arcEdge h).trans (harcOf_edge e₂))
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · exact (cLt_asymm e₁.2.2 (h1 ▸ h2 ▸ e₂.2.2)).elim
    · intro a ha
      have hne : (cyc a.1).verts a.2 ≠ (cyc a.1).verts ⟨(a.2.1 + 1) % (cyc a.1).k,
          Nat.mod_lt _ (by have := (cyc a.1).hk3; omega)⟩ := (cyc a.1).edge_ne_self a.2
      have hmem_e : arcEdge a ∈ goodEdges := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      rcases cLt_total (fun h => hne (Subtype.ext h)) with hlt | hlt
      · let e : CanonEdge H := ⟨((cyc a.1).verts a.2, (cyc a.1).verts ⟨(a.2.1 + 1) % (cyc a.1).k,
            Nat.mod_lt _ (by have := (cyc a.1).hk3; omega)⟩), hmem_e, hlt⟩
        refine ⟨e, Finset.mem_univ _, harcEdge_inj_good (harcOf_mem e) ha (harcOf_edge e)⟩
      · let e : CanonEdge H := ⟨((cyc a.1).verts ⟨(a.2.1 + 1) % (cyc a.1).k,
            Nat.mod_lt _ (by have := (cyc a.1).hk3; omega)⟩, (cyc a.1).verts a.2),
            by change s(_, _) ∈ goodEdges; rw [Sym2.eq_swap]; exact hmem_e, hlt⟩
        refine ⟨e, Finset.mem_univ _, harcEdge_inj_good (harcOf_mem e) ha
          ((harcOf_edge e).trans (Sym2.eq_swap))⟩
  let CA : CircleArcDrawing V H :=
    { circles := circles
      hr_pos := hcirc_pos
      edgeCircle := fun e => (arcOf e).1.1
      hedgeCircle_mem := fun e => (arcOf e).1.2
      θstart := fun e => (cyc (arcOf e).1).θs (arcOf e).2
      span := fun e => (cyc (arcOf e).1).sp (arcOf e).2
      hspan_pos := fun e => (cyc (arcOf e).1).hsp_pos (arcOf e).2
      hspan_lt := fun e => (cyc (arcOf e).1).hsp_lt (arcOf e).2
      hends := fun e => by
        have h1 := (cyc (arcOf e).1).hstart (arcOf e).2
        have h2 := (cyc (arcOf e).1).hend (arcOf e).2
        have hsym := harcOf_edge e
        dsimp only [arcEdge] at hsym
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; exact ⟨h1.trans (congr_arg Subtype.val ha), h2.trans (congr_arg Subtype.val hb)⟩
        · right; exact ⟨h1.trans (congr_arg Subtype.val ha), h2.trans (congr_arg Subtype.val hb)⟩
      hno_vert_on_arc := fun e v θ hθ => (cyc (arcOf e).1).hno_vert (arcOf e).2 v θ hθ
      hdisj_same_circle := fun e₁ e₂ hne hCeq => by
        have ha_ne : arcOf e₁ ≠ arcOf e₂ := fun h => hne (by
          have hsym := (harcOf_edge e₁).symm.trans ((congr_arg arcEdge h).trans (harcOf_edge e₂))
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Subtype.ext (Prod.ext h1 h2)
          · exact (cLt_asymm e₁.2.2 (h1 ▸ h2 ▸ e₂.2.2)).elim)
        have hCsub : (arcOf e₁).1 = (arcOf e₂).1 := Subtype.ext hCeq
        generalize h1 : arcOf e₁ = a₁ at ha_ne hCsub ⊢
        generalize h2 : arcOf e₂ = a₂ at ha_ne hCsub ⊢
        obtain ⟨C₁, j₁⟩ := a₁; obtain ⟨C₂, j₂⟩ := a₂
        dsimp at hCsub; subst hCsub
        exact (cyc C₁).hdisj j₁ j₂ (fun hj => ha_ne (by rw [hj])) }
  obtain ⟨D, hD_cr⟩ := CA.exists_goodDrawing
  have hcl := D.crossing_lemma (by rw [hcard_E _]; exact hE6)
  rw [hcard_E _] at hcl
  linarith

open scoped Classical in
theorem erdos_652.variants.mathialagan :
    ∃ c : ℝ, 0 < c ∧ ∀ P Q : Finset ℝ²,
      2 ≤ P.card → P.card ^ 3 ≤ Q.card →
        ∃ p ∈ P, c * Real.sqrt ((P.card : ℝ) * Q.card) ≤
          (Q.image fun q => dist p q).card := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro P Q hP2 hPQ
  by_contra hall
  push Not at hall
  set m := P.card
  set n := Q.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn8 : 8 ≤ n := le_trans (le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hP2 3)) hPQ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set t : ℝ := (1 / 100 : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))
  have ht_pos : 0 < t := by positivity
  have htsq : t ^ 2 = (1 / 10000 : ℝ) * ((m : ℝ) * (n : ℝ)) := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  -- Small case m ≤ 64: immediate from two-circle intersection bound!
  by_cases hm64 : m ≤ 64
  · obtain ⟨p₁, hp1, p₂, hp2, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    have hbd := card_le_two_mul_image_dist_mul Q hp12
    have hcomm : ∀ p : ℝ², (Q.image fun x => dist x p) = (Q.image fun q => dist p q) := fun p => by
      ext r; simp only [Finset.mem_image, dist_comm]
    rw [hcomm p₁, hcomm p₂] at hbd
    have h1 : ((Q.image fun q => dist p₁ q).card : ℝ) < t := hall p₁ hp1
    have h2 : ((Q.image fun q => dist p₂ q).card : ℝ) < t := hall p₂ hp2
    have hbdR : (n : ℝ) ≤ 2 * ((Q.image fun q => dist p₁ q).card : ℝ) *
        ((Q.image fun q => dist p₂ q).card : ℝ) := by exact_mod_cast hbd
    have hmR : (m : ℝ) ≤ 64 := by exact_mod_cast hm64
    nlinarith [htsq]
  · -- Large case 65 ≤ m (and m³ ≤ n): build circular-arc drawing and apply Crossing Lemma!
    push Not at hm64
    have hm65 : 65 ≤ m := hm64
    have hmR65 : (65 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm65
    have hcubeR : (m : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hPQ
    -- Key algebraic bound: m² * t ≤ (1/100) * m * n
    have hm2t_le : (m : ℝ) ^ 2 * t ≤ (1 / 100 : ℝ) * (m : ℝ) * (n : ℝ) := by
      have hsq : ((m : ℝ) ^ 2 * t) ^ 2 ≤ ((1 / 100 : ℝ) * (m : ℝ) * (n : ℝ)) ^ 2 := by
        calc ((m : ℝ) ^ 2 * t) ^ 2
            = (m : ℝ) ^ 4 * t ^ 2 := by ring
          _ = (1 / 10000 : ℝ) * (m : ℝ) ^ 2 * ((m : ℝ) ^ 3 * (n : ℝ)) := by rw [htsq]; ring
          _ ≤ (1 / 10000 : ℝ) * (m : ℝ) ^ 2 * ((n : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcubeR hn_pos.le) (by positivity)
          _ = ((1 / 100 : ℝ) * (m : ℝ) * (n : ℝ)) ^ 2 := by ring
      nlinarith [mul_pos (pow_pos hm_pos 2) ht_pos, mul_pos hm_pos hn_pos]
    have hmt_le : (m : ℝ) * t ≤ (1 / 100 : ℝ) * (m : ℝ) * (n : ℝ) := by nlinarith
    -- Map P, Q to ℂ via isometry e2c
    let Pc : Finset ℂ := P.image e2c
    let V : Finset ℂ := Q.image e2c
    have hPc_card : Pc.card = m := Finset.card_image_of_injective P e2c_inj
    have hV_card : V.card = n := Finset.card_image_of_injective Q e2c_inj
    have hdist_lt : ∀ p ∈ Pc, ((V.image fun q => ‖q - p‖).card : ℝ) < t := by
      intro p hp
      obtain ⟨p₀, hp0, rfl⟩ := Finset.mem_image.mp hp
      have himg : (V.image fun q => ‖q - e2c p₀‖) = (Q.image fun q => dist p₀ q) := by
        ext r; simp only [V, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, by rw [norm_e2c_sub, dist_comm]⟩
        · rintro ⟨q, hq, rfl⟩; exact ⟨e2c q, ⟨q, hq, rfl⟩, by rw [norm_e2c_sub, dist_comm]⟩
      rw [himg]; exact hall p₀ hp0
    -- Circles with radius > 0 and ≥ 3 points of V
    let radSet : ℂ → Finset ℝ := fun p =>
      (V.image fun q => ‖q - p‖).filter fun r => 0 < r ∧ 3 ≤ (V.filter fun q => ‖q - p‖ = r).card
    let circles : Finset (ℂ × ℝ) :=
      Pc.biUnion fun p => (radSet p).image fun r => (p, r)
    have hcirc_spec : ∀ C ∈ circles, C.1 ∈ Pc ∧ 0 < C.2 ∧
        3 ≤ (V.filter fun q => ‖q - C.1‖ = C.2).card := by
      intro C hC
      obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp hC
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
      have hf := (Finset.mem_filter.mp hr).2
      exact ⟨hp, hf.1, hf.2⟩
    have hcirc_card : (circles.card : ℝ) ≤ (m : ℝ) * t := by
      have h1 : circles.card ≤ ∑ p ∈ Pc, ((radSet p).image fun r => (p, r)).card :=
        Finset.card_biUnion_le
      have h2 : (circles.card : ℝ) ≤ ∑ p ∈ Pc, ((V.image fun q => ‖q - p‖).card : ℝ) := by
        calc (circles.card : ℝ)
            ≤ ∑ p ∈ Pc, (((radSet p).image fun r => (p, r)).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ p ∈ Pc, ((V.image fun q => ‖q - p‖).card : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              have ha : ((radSet p).image fun r => (p, r)).card ≤ (radSet p).card :=
                Finset.card_image_le
              have hb : (radSet p).card ≤ (V.image fun q => ‖q - p‖).card :=
                Finset.card_filter_le _ _
              exact_mod_cast (ha.trans hb)
      have h3 : ∑ p ∈ Pc, ((V.image fun q => ‖q - p‖).card : ℝ) ≤ ∑ _p ∈ Pc, t :=
        Finset.sum_le_sum fun p hp => (hdist_lt p hp).le
      rw [Finset.sum_const, nsmul_eq_mul, hPc_card] at h3
      linarith
    -- Build cyclic arcs on each C ∈ circles
    let cyc : (C : {c // c ∈ circles}) → CircleCyclicArcs V C.1 := fun C =>
      buildCircleCyclicArcs V C.1 (hcirc_spec C.1 C.2).2.1 (hcirc_spec C.1 C.2).2.2
    -- Total arc count across all circles ≥ m * n - m - 2 * m * t
    let allArcs : Finset (Σ C : {c // c ∈ circles}, Fin (cyc C).k) :=
      Finset.univ
    have hallArcs_lower : (m : ℝ) * (n : ℝ) - (m : ℝ) - 2 * (m : ℝ) * t ≤ (allArcs.card : ℝ) := by
      have h := mathialagan_allArcs_lower Pc V t hdist_lt radSet (fun _ => rfl) circles rfl cyc
      rwa [hPc_card, hV_card] at h
    -- Map each arc to its unordered vertex pair in Sym2 V
    let arcEdge : (Σ C : {c // c ∈ circles}, Fin (cyc C).k) → Sym2 V := fun a =>
      s((cyc a.1).verts a.2, (cyc a.1).verts ⟨(a.2.1 + 1) % (cyc a.1).k,
        Nat.mod_lt _ (by have := (cyc a.1).hk3; omega)⟩)
    let mult : Sym2 V → ℕ := fun e => (allArcs.filter fun a => arcEdge a = e).card
    let goodArcs := allArcs.filter fun a => mult (arcEdge a) = 1
    let badArcs := allArcs.filter fun a => 2 ≤ mult (arcEdge a)
    have hsplit_arcs : allArcs.card = goodArcs.card + badArcs.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a
        simp only [goodArcs, badArcs, Finset.mem_union, Finset.mem_filter, allArcs, Finset.mem_univ, true_and, true_iff]
        have hpos : 1 ≤ mult (arcEdge a) := Finset.card_pos.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
        omega
      · rw [Finset.disjoint_left]; intro a h1 h2
        have m1 := (Finset.mem_filter.mp h1).2
        have m2 := (Finset.mem_filter.mp h2).2
        omega
    -- Bound badArcs.card ≤ 2 * circles.card * m using helper lemma!
    have hbad_le : badArcs.card ≤ 2 * circles.card * m := by
      rw [← hPc_card]
      exact mathialagan_badArcs_le Pc V circles hcirc_spec cyc
    -- Therefore goodArcs.card ≥ (1/2) * m * n ≥ 6 * n!
    have hgood_lower : (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) ≤ (goodArcs.card : ℝ) := by
      have hbadR : (badArcs.card : ℝ) ≤ 2 * (m : ℝ) ^ 2 * t := by
        have h1 : (badArcs.card : ℝ) ≤ 2 * (circles.card : ℝ) * (m : ℝ) := by exact_mod_cast hbad_le
        nlinarith [hcirc_card]
      have hspR : (allArcs.card : ℝ) = (goodArcs.card : ℝ) + (badArcs.card : ℝ) := by
        exact_mod_cast hsplit_arcs
      have hm_le_mn : (m : ℝ) ≤ (1 / 100 : ℝ) * (m : ℝ) * (n : ℝ) := by
        have : (100 : ℝ) ≤ (n : ℝ) := by nlinarith
        nlinarith
      linarith
    have hE6 : 6 * V.card ≤ goodArcs.card := by
      have hR : ((6 * V.card : ℕ) : ℝ) ≤ (goodArcs.card : ℝ) := by
        push_cast; rw [hV_card]; nlinarith
      exact_mod_cast hR
    have hcr_bd := mathialagan_crossing_bound V circles (fun C hC => (hcirc_spec C hC).2.1) cyc hE6
    -- Combine: ((1/2) m n)³ / (72 n²) ≤ |goodArcs|³ / (72 n²) ≤ |circles|² ≤ (m t)²!
    have hE3 : ((1 / 2 : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3 ≤ (goodArcs.card : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hgood_lower 3
    have h72n2 : (0 : ℝ) < 72 * (n : ℝ) ^ 2 := by positivity
    have hcsq : (circles.card : ℝ) ^ 2 ≤ ((m : ℝ) * t) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcirc_card 2
    have hcomb : ((m : ℝ) ^ 3 * (n : ℝ)) / 576 ≤ (m : ℝ) ^ 2 * t ^ 2 := by
      have h1 : ((m : ℝ) ^ 3 * (n : ℝ)) / 576 =
          (((1 / 2 : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3) / (72 * (n : ℝ) ^ 2) := by
        field_simp; ring
      calc ((m : ℝ) ^ 3 * (n : ℝ)) / 576
          = (((1 / 2 : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3) / (72 * (n : ℝ) ^ 2) := h1
        _ ≤ ((goodArcs.card : ℝ) ^ 3) / (72 * (n : ℝ) ^ 2) := div_le_div_of_nonneg_right hE3 h72n2.le
        _ ≤ (circles.card : ℝ) ^ 2 := by rwa [hV_card] at hcr_bd
        _ ≤ ((m : ℝ) * t) ^ 2 := hcsq
        _ = (m : ℝ) ^ 2 * t ^ 2 := by ring
    rw [htsq] at hcomb
    have hmn_pos : 0 < (m : ℝ) ^ 3 * (n : ℝ) := mul_pos (pow_pos hm_pos 3) hn_pos
    linarith

open scoped Classical in
theorem erdos_652.variants.kth_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ², ∀ k : ℕ,
      2 ≤ k → k ^ 3 ≤ points.card →
        (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
          c * Real.sqrt ((k : ℝ) * points.card)).card < k := by
  obtain ⟨c₀, hc₀, hmath⟩ := erdos_652.variants.mathialagan
  refine ⟨c₀ / 2, by positivity, ?_⟩
  intro points k hk2 hk3
  by_contra hge
  push Not at hge
  set S := points.filter fun point => (distinctDistancesFrom points point : ℝ) <
    (c₀ / 2) * Real.sqrt ((k : ℝ) * points.card)
  obtain ⟨P, hPS, hPcard⟩ := Finset.exists_subset_card_eq hge
  obtain ⟨p, hpP, hdist⟩ := hmath P points (by omega) (by rw [hPcard]; exact hk3)
  have hpS : p ∈ S := hPS hpP
  have hp_pts : p ∈ points := (Finset.mem_filter.mp hpS).1
  have hlt : (distinctDistancesFrom points p : ℝ) <
      (c₀ / 2) * Real.sqrt ((k : ℝ) * points.card) := (Finset.mem_filter.mp hpS).2
  -- Show |(points.image (dist p ·))| ≤ distinctDistancesFrom points p + 1 ≤ 2 * distinctDistancesFrom points p!
  have hsub : (points.image fun q => dist p q) ⊆ insert 0 ((points.erase p).image fun x => dist x p) := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    by_cases hqp : q = p
    · subst hqp; simp
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, dist_comm q p⟩)
  have hcard_le : (points.image fun q => dist p q).card ≤ distinctDistancesFrom points p + 1 := by
    rw [distinctDistancesFrom_eq]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hpos_dd : 1 ≤ distinctDistancesFrom points p := by
    rw [distinctDistancesFrom_eq]
    have h2 : 2 ≤ points.card := le_trans (le_trans (by norm_num : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_left hk2 3)) hk3
    have hne : (points.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hp_pts]; omega
    exact Finset.card_pos.mpr (hne.image _)
  have hle2 : ((points.image fun q => dist p q).card : ℝ) ≤ 2 * (distinctDistancesFrom points p : ℝ) := by
    exact_mod_cast (show (points.image fun q => dist p q).card ≤ 2 * distinctDistancesFrom points p by omega)
  rw [hPcard] at hdist
  linarith

theorem erdos_652.variants.order_sqrt :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      c * Real.sqrt k ≤ alpha k ∧ alpha k ≤ C * Real.sqrt k := by
  obtain ⟨c, hc, hkth⟩ := erdos_652.variants.kth_lower_bound
  refine ⟨c, 4, hc, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2, fun k hk => ⟨?_, ?_⟩⟩
  · -- Lower bound: c * √k ≤ alpha k = sInf {a | AdmissibleConstant k a}
    have hne : ({a | AdmissibleConstant k a} : Set ℝ).Nonempty :=
      ⟨4 * Real.sqrt k, admissible_four_sqrt (by omega)⟩
    refine le_csInf hne ?_
    intro a ha
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha.2
    let n := max N (k ^ 3)
    have hnN : N ≤ n := le_max_left _ _
    have hnk3 : k ^ 3 ≤ n := le_max_right _ _
    obtain ⟨points, hcard, hfilt⟩ := hN n hnN
    have hk3_pos : 0 < k ^ 3 := pow_pos (by omega) 3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hmul_lt : a * Real.sqrt (n : ℝ) < c * Real.sqrt ((k : ℝ) * (n : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg k)]
      nlinarith
    have hsub : (points.filter fun point => (distinctDistancesFrom points point : ℝ) < a * Real.sqrt n) ⊆
        (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
          c * Real.sqrt ((k : ℝ) * points.card)) := by
      intro p hp
      have hf := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hf.1, by rw [hcard]; linarith [hf.2]⟩
    have hcard_lt := hkth points k hk (by rw [hcard]; exact hnk3)
    have := Finset.card_le_card hsub
    omega
  · -- Upper bound: alpha k ≤ 4 * √k
    have hbdd : BddBelow {a | AdmissibleConstant k a} := ⟨0, fun a ha => ha.1.le⟩
    exact csInf_le hbdd (admissible_four_sqrt (by omega))

theorem erdos_652 : Tendsto alpha atTop atTop := by
  obtain ⟨c, _, hc, _, hord⟩ := erdos_652.variants.order_sqrt
  have hsqrt : Tendsto (fun k : ℕ => c * Real.sqrt (k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono' atTop (hord.mono fun k hk => hk.1) hsqrt

end Erdos652
