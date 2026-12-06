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

/-! ### Part 2: Hopf's Umlaufsatz for C¹ Periodic Curves and Simple Closed Polygons -/

private noncomputable def unitDir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private lemma norm_unitDir {z : ℂ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  unfold unitDir
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

private lemma unitDir_ne_zero {z : ℂ} (hz : z ≠ 0) : unitDir z ≠ 0 := by
  intro h
  have := norm_unitDir hz
  rw [h, norm_zero] at this
  norm_num at this

private lemma unitDir_smul_pos {c : ℝ} (hc : 0 < c) (z : ℂ) :
    unitDir ((c : ℂ) * z) = unitDir z := by
  unfold unitDir
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [mul_div_mul_left _ _ hc']

private lemma unitDir_div_pos {c : ℝ} (hc : 0 < c) (z : ℂ) :
    unitDir (z / (c : ℂ)) = unitDir z := by
  have h : z / (c : ℂ) = ((c⁻¹ : ℝ) : ℂ) * z := by
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  rw [h, unitDir_smul_pos (inv_pos.mpr hc)]

private lemma arg_unitDir_coe_angle {z : ℂ} (hz : z ≠ 0) :
    (Complex.arg (unitDir z) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h : unitDir z = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by
    unfold unitDir
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  rw [h, Complex.arg_real_mul _ (inv_pos.mpr hpos)]

private lemma arccos_re_coe_angle_of_im_nonneg {z : ℂ} (hnorm : ‖z‖ = 1) (him : 0 ≤ z.im) :
    ((Real.arccos z.re : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  have hre_le : |z.re| ≤ 1 := by
    rw [← hnorm]; exact Complex.abs_re_le_norm z
  have hre1 : -1 ≤ z.re := neg_le_of_abs_le hre_le
  have hre2 : z.re ≤ 1 := le_of_abs_le hre_le
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := Complex.normSq_apply z
    have h2 : Complex.normSq z = ‖z‖ ^ 2 := (Complex.sq_norm z).symm
    rw [hnorm, one_pow] at h2
    linarith [h1, h2]
  have hsin : Real.sin (Real.arccos z.re) = z.im := by
    rw [Real.sin_arccos]
    have : 1 - z.re ^ 2 = z.im ^ 2 := by linarith
    rw [this, Real.sqrt_sq him]
  have hcos : Real.cos (Real.arccos z.re) = z.re := Real.cos_arccos hre1 hre2
  have hz : z = (Real.cos (Real.arccos z.re) : ℂ) +
      (Real.sin (Real.arccos z.re) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hcos, hsin]
  have harg := Complex.arg_cos_add_sin_mul_I_coe_angle ((Real.arccos z.re : ℝ) : Real.Angle)
  rw [Real.Angle.cos_coe, Real.Angle.sin_coe, ← hz] at harg
  exact harg.symm

private lemma neg_arccos_re_coe_angle_of_im_nonpos {z : ℂ} (hnorm : ‖z‖ = 1) (him : z.im ≤ 0) :
    ((-Real.arccos z.re : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  have hre_le : |z.re| ≤ 1 := by
    rw [← hnorm]; exact Complex.abs_re_le_norm z
  have hre1 : -1 ≤ z.re := neg_le_of_abs_le hre_le
  have hre2 : z.re ≤ 1 := le_of_abs_le hre_le
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := Complex.normSq_apply z
    have h2 : Complex.normSq z = ‖z‖ ^ 2 := (Complex.sq_norm z).symm
    rw [hnorm, one_pow] at h2
    linarith [h1, h2]
  have hsin : Real.sin (-Real.arccos z.re) = z.im := by
    rw [Real.sin_neg, Real.sin_arccos]
    have : 1 - z.re ^ 2 = (-z.im) ^ 2 := by linarith
    rw [this, Real.sqrt_sq (by linarith)]
    ring
  have hcos : Real.cos (-Real.arccos z.re) = z.re := by
    rw [Real.cos_neg, Real.cos_arccos hre1 hre2]
  have hz : z = (Real.cos (-Real.arccos z.re) : ℂ) +
      (Real.sin (-Real.arccos z.re) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hcos, hsin]
  have harg := Complex.arg_cos_add_sin_mul_I_coe_angle ((-Real.arccos z.re : ℝ) : Real.Angle)
  rw [Real.Angle.cos_coe, Real.Angle.sin_coe, ← hz] at harg
  exact harg.symm

private lemma pi_add_arccos_neg_re_coe_angle_of_im_nonpos {z : ℂ} (hnorm : ‖z‖ = 1) (him : z.im ≤ 0) :
    ((Real.pi + Real.arccos (-z.re) : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  have hneg_norm : ‖-z‖ = 1 := by rw [norm_neg, hnorm]
  have hneg_im : 0 ≤ (-z).im := by simp [him]
  have h1 := arccos_re_coe_angle_of_im_nonneg hneg_norm hneg_im
  simp only [Complex.neg_re] at h1
  have hz : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  rw [Real.Angle.coe_add, h1, Complex.arg_neg_coe_angle hz]
  rw [add_comm (Real.pi : Real.Angle), add_assoc, Real.Angle.coe_pi_add_coe_pi, add_zero]

private lemma tendsto_unitDir_of_tendsto {α : Type*} {l : Filter α} {f : α → ℂ} {L : ℂ}
    (hf : Tendsto f l (nhds L)) (hL : L ≠ 0) :
    Tendsto (fun x => unitDir (f x)) l (nhds (unitDir L)) := by
  unfold unitDir
  refine hf.div ?_ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hL))
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (continuous_norm.continuousAt.tendsto.comp hf)

/-- Hopf's Umlaufsatz for a `C¹` periodic simple closed curve of period `1` whose minimum
imaginary part is attained at `t = 0`: any continuous lift `θ` of its tangent angle changes
by `± 2π` over `[0, 1]`. -/
private theorem hopf_umlaufsatz_c1
    (γ γ' : ℝ → ℂ)
    (hper : ∀ t, γ (t + 1) = γ t)
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t)
    (hcont' : Continuous γ')
    (hne : ∀ t, γ' t ≠ 0)
    (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hmin : ∀ t, (γ 0).im ≤ (γ t).im)
    (θ : C(unitInterval, ℝ))
    (hθ : ∀ t : unitInterval, ((θ t : ℝ) : Real.Angle) = (Complex.arg (γ' t) : Real.Angle)) :
    θ 1 - θ 0 = 2 * Real.pi ∨ θ 1 - θ 0 = -(2 * Real.pi) := by
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hper' : ∀ t, γ' (t + 1) = γ' t := by
    intro t
    have hshift : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id' t).add_const (1 : ℝ)
    have h1 : HasDerivAt (fun x => γ (x + 1)) (γ' (t + 1)) t := by
      simpa [Function.comp_def] using (hderiv (t + 1)).scomp t hshift
    have h2 : (fun x => γ (x + 1)) = γ := funext hper
    rw [h2] at h1
    exact h1.unique (hderiv t)
  have htan_im : (γ' 0).im = 0 := by
    have hder_im : HasDerivAt (fun t => (γ t).im) (γ' 0).im 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv 0))
    have hlmin : IsLocalMin (fun t => (γ t).im) 0 :=
      Eventually.of_forall hmin
    exact hlmin.hasDerivAt_eq_zero hder_im
  have htan_re_ne : (γ' 0).re ≠ 0 := by
    intro hre
    apply hne 0
    exact Complex.ext hre htan_im
  let Tri := { p : unitInterval × unitInterval // (p.1 : ℝ) ≤ (p.2 : ℝ) }
  let secant : Tri → ℂ := fun p =>
    if (p.1.1 : ℝ) = (p.1.2 : ℝ) then unitDir (γ' p.1.1)
    else if (p.1.1 : ℝ) = 0 ∧ (p.1.2 : ℝ) = 1 then -unitDir (γ' 0)
    else unitDir (γ p.1.2 - γ p.1.1)
  have hsec_diff_ne : ∀ p : Tri, (p.1.1 : ℝ) ≠ (p.1.2 : ℝ) →
      ¬((p.1.1 : ℝ) = 0 ∧ (p.1.2 : ℝ) = 1) → γ p.1.2 - γ p.1.1 ≠ 0 := by
    intro p hne_st hnot01 hzero
    have heq : γ p.1.2 = γ p.1.1 := sub_eq_zero.mp hzero
    have hs0 : (0 : ℝ) ≤ p.1.1 := p.1.1.2.1
    have ht1 : (p.1.2 : ℝ) ≤ 1 := p.1.2.2.2
    have hlt : (p.1.1 : ℝ) < p.1.2 := lt_of_le_of_ne p.2 hne_st
    rcases lt_or_eq_of_le ht1 with ht_lt | ht_eq
    · have hs_mem : (p.1.1 : ℝ) ∈ Set.Ico 0 1 := ⟨hs0, hlt.trans ht_lt⟩
      have ht_mem : (p.1.2 : ℝ) ∈ Set.Ico 0 1 := ⟨hs0.trans hlt.le, ht_lt⟩
      exact hne_st (hinj ht_mem hs_mem heq).symm
    · have hs_pos : 0 < (p.1.1 : ℝ) := by
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_gt
        · exfalso; exact hnot01 ⟨hs_zero.symm, ht_eq⟩
        · exact hs_gt
      have hs_lt1 : (p.1.1 : ℝ) < 1 := ht_eq ▸ hlt
      have h0_mem : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
      have hs_mem : (p.1.1 : ℝ) ∈ Set.Ico 0 1 := ⟨hs0, hs_lt1⟩
      have heq0 : γ 0 = γ p.1.1 := by
        have : γ 1 = γ 0 := by simpa using hper 0
        rw [← this, ← ht_eq, heq]
      have := hinj h0_mem hs_mem heq0
      linarith
  have hsec_norm : ∀ p : Tri, ‖secant p‖ = 1 := by
    intro p
    dsimp only [secant]
    split_ifs with h1 h2
    · exact norm_unitDir (hne _)
    · rw [norm_neg]; exact norm_unitDir (hne 0)
    · exact norm_unitDir (hsec_diff_ne p h1 h2)
  have hsec_ne : ∀ p : Tri, secant p ≠ 0 := fun p => by
    intro h; have := hsec_norm p; rw [h, norm_zero] at this; norm_num at this
  have hsec_cont : Continuous secant := by
    rw [continuous_iff_continuousAt]
    intro p
    have hslope : ∀ t₀ : ℝ, Tendsto (fun q : ℝ × ℝ =>
        if q.1 = q.2 then γ' q.1 else (γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ))
        (nhds (t₀, t₀)) (nhds (γ' t₀)) := by
      intro t₀
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hcontδ⟩ := Metric.continuousAt_iff.mp (hcont'.continuousAt (x := t₀))
        (ε / 2) (by linarith)
      refine ⟨δ, hδ, fun q hq => ?_⟩
      have hq1 : dist q.1 t₀ < δ := (le_max_left _ _).trans_lt hq
      have hq2 : dist q.2 t₀ < δ := (le_max_right _ _).trans_lt hq
      by_cases hqq : q.1 = q.2
      · simp only [hqq, ↓reduceIte]
        have := hcontδ hq2
        linarith
      · simp only [hqq, ↓reduceIte]
        -- Apply real MVT on re and im over the unordered endpoints a < b
        let a := min q.1 q.2
        let b := max q.1 q.2
        have hab : a < b := by
          rcases lt_or_gt_of_ne hqq with h | h
          · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
          · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
        have hre_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (γ t).re) (γ' x).re x :=
          fun x _ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x)
        have him_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (γ t).im) (γ' x).im x :=
          fun x _ => Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x)
        obtain ⟨c₁, hc₁, hre_eq⟩ := exists_hasDerivAt_eq_slope (fun t => (γ t).re)
          (fun t => (γ' t).re) hab (Complex.continuous_re.comp hγ_cont).continuousOn hre_deriv
        obtain ⟨c₂, hc₂, him_eq⟩ := exists_hasDerivAt_eq_slope (fun t => (γ t).im)
          (fun t => (γ' t).im) hab (Complex.continuous_im.comp hγ_cont).continuousOn him_deriv
        have hdist_in : ∀ c ∈ Set.Ioo a b, dist c t₀ < δ := by
          intro c ⟨hca, hcb⟩
          rw [Real.dist_eq] at hq1 hq2 ⊢
          rw [abs_lt] at hq1 hq2 ⊢
          have ha_gt : t₀ - δ < a := lt_min (by linarith) (by linarith)
          have hb_lt : b < t₀ + δ := max_lt (by linarith) (by linarith)
          constructor <;> linarith
        have hre_slope : ((γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ)).re = (γ' c₁).re := by
          rw [Complex.div_ofReal_re, Complex.sub_re, hre_eq]
          rcases lt_or_gt_of_ne hqq with h | h
          · simp [a, b, min_eq_left h.le, max_eq_right h.le]
          · simp only [a, b, min_eq_right h.le, max_eq_left h.le]
            have hne' : q.2 - q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hqq)
            have hne'' : q.1 - q.2 ≠ 0 := sub_ne_zero.mpr hqq
            field_simp; ring
        have him_slope : ((γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ)).im = (γ' c₂).im := by
          rw [Complex.div_ofReal_im, Complex.sub_im, him_eq]
          rcases lt_or_gt_of_ne hqq with h | h
          · simp [a, b, min_eq_left h.le, max_eq_right h.le]
          · simp only [a, b, min_eq_right h.le, max_eq_left h.le]
            have hne' : q.2 - q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hqq)
            have hne'' : q.1 - q.2 ≠ 0 := sub_ne_zero.mpr hqq
            field_simp; ring
        have hd1 : |(γ' c₁).re - (γ' t₀).re| < ε / 2 := by
          calc |(γ' c₁).re - (γ' t₀).re| = |(γ' c₁ - γ' t₀).re| := by simp
            _ ≤ ‖γ' c₁ - γ' t₀‖ := Complex.abs_re_le_norm _
            _ = dist (γ' c₁) (γ' t₀) := (dist_eq_norm _ _).symm
            _ < ε / 2 := hcontδ (hdist_in c₁ hc₁)
        have hd2 : |(γ' c₂).im - (γ' t₀).im| < ε / 2 := by
          calc |(γ' c₂).im - (γ' t₀).im| = |(γ' c₂ - γ' t₀).im| := by simp
            _ ≤ ‖γ' c₂ - γ' t₀‖ := Complex.abs_im_le_norm _
            _ = dist (γ' c₂) (γ' t₀) := (dist_eq_norm _ _).symm
            _ < ε / 2 := hcontδ (hdist_in c₂ hc₂)
        rw [dist_eq_norm]
        calc ‖(γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ) - γ' t₀‖
            ≤ |((γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ) - γ' t₀).re| +
              |((γ q.2 - γ q.1) / ((q.2 - q.1 : ℝ) : ℂ) - γ' t₀).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |(γ' c₁).re - (γ' t₀).re| + |(γ' c₂).im - (γ' t₀).im| := by
              simp only [Complex.sub_re, Complex.sub_im, hre_slope, him_slope]
          _ < ε := by linarith
    by_cases h1 : (p.1.1 : ℝ) = (p.1.2 : ℝ)
    · have hval : secant p = unitDir (γ' p.1.1) := by simp only [secant, h1, ↓reduceIte]
      rw [ContinuousAt, hval]
      let g : Tri → ℂ := fun q =>
        if (q.1.1 : ℝ) = (q.1.2 : ℝ) then γ' q.1.1
        else (γ q.1.2 - γ q.1.1) / (((q.1.2 : ℝ) - (q.1.1 : ℝ) : ℝ) : ℂ)
      have hg_tend : Tendsto g (nhds p) (nhds (γ' p.1.1)) := by
        have hproj : Tendsto (fun q : Tri => ((q.1.1 : ℝ), (q.1.2 : ℝ)))
            (nhds p) (nhds ((p.1.1 : ℝ), (p.1.1 : ℝ))) := by
          have hc : Continuous (fun q : Tri => ((q.1.1 : ℝ), (q.1.2 : ℝ))) := by fun_prop
          have ht := hc.continuousAt (x := p) |>.tendsto
          rwa [show ((p.1.1 : ℝ), (p.1.2 : ℝ)) = ((p.1.1 : ℝ), (p.1.1 : ℝ)) from
            Prod.ext rfl h1.symm] at ht
        exact (hslope p.1.1).comp hproj
      have hu_tend := tendsto_unitDir_of_tendsto hg_tend (hne _)
      refine hu_tend.congr' ?_
      have hev : ∀ᶠ q : Tri in nhds p, ((q.1.2 : ℝ) - (q.1.1 : ℝ)) < 1 := by
        have hc : Continuous (fun q : Tri => (q.1.2 : ℝ) - (q.1.1 : ℝ)) := by fun_prop
        have hlt : (p.1.2 : ℝ) - (p.1.1 : ℝ) < 1 := by linarith
        exact hc.continuousAt.eventually (gt_mem_nhds hlt)
      refine hev.mono fun q hq => ?_
      dsimp only [g, secant]
      by_cases hqq : (q.1.1 : ℝ) = (q.1.2 : ℝ)
      · simp only [hqq, ↓reduceIte]
      · have hnot01 : ¬((q.1.1 : ℝ) = 0 ∧ (q.1.2 : ℝ) = 1) := by
          rintro ⟨h0, h1'⟩; linarith
        have hpos : 0 < (q.1.2 : ℝ) - (q.1.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne q.2 hqq)
        simp only [hqq, hnot01, ↓reduceIte]
        exact unitDir_div_pos hpos _
    · by_cases h2 : (p.1.1 : ℝ) = 0 ∧ (p.1.2 : ℝ) = 1
      · have hval : secant p = -unitDir (γ' 0) := by
          simp only [secant, h2.1, h2.2, zero_ne_one, and_self, ↓reduceIte]
        rw [ContinuousAt, hval]
        let g : Tri → ℂ := fun q =>
          if ((q.1.2 : ℝ) - 1) = (q.1.1 : ℝ) then γ' ((q.1.2 : ℝ) - 1)
          else (γ q.1.1 - γ ((q.1.2 : ℝ) - 1)) / (((q.1.1 : ℝ) - ((q.1.2 : ℝ) - 1) : ℝ) : ℂ)
        have hg_tend : Tendsto g (nhds p) (nhds (γ' 0)) := by
          have hproj : Tendsto (fun q : Tri => ((q.1.2 : ℝ) - 1, (q.1.1 : ℝ)))
              (nhds p) (nhds (0, 0)) := by
            have hc : Continuous (fun q : Tri => ((q.1.2 : ℝ) - 1, (q.1.1 : ℝ))) := by fun_prop
            have ht := hc.continuousAt (x := p) |>.tendsto
            rwa [show ((p.1.2 : ℝ) - 1, (p.1.1 : ℝ)) = (0, 0) from
              Prod.ext (by linarith [h2.2]) h2.1] at ht
          exact (hslope 0).comp hproj
        have hu_tend := (tendsto_unitDir_of_tendsto hg_tend (hne 0)).neg
        refine hu_tend.congr' ?_
        have hev : ∀ᶠ q : Tri in nhds p, (1 / 2 : ℝ) < (q.1.2 : ℝ) - (q.1.1 : ℝ) := by
          have hc : Continuous (fun q : Tri => (q.1.2 : ℝ) - (q.1.1 : ℝ)) := by fun_prop
          have hlt : (1 / 2 : ℝ) < (p.1.2 : ℝ) - (p.1.1 : ℝ) := by linarith [h2.1, h2.2]
          exact hc.continuousAt.eventually (lt_mem_nhds hlt)
        refine hev.mono fun q hq => ?_
        have hqne : (q.1.1 : ℝ) ≠ (q.1.2 : ℝ) := by linarith
        dsimp only [g, secant]
        by_cases hq01 : (q.1.1 : ℝ) = 0 ∧ (q.1.2 : ℝ) = 1
        · simp only [hq01.1, hq01.2, zero_ne_one, and_self, sub_self, ↓reduceIte]
        · have hne' : (q.1.2 : ℝ) - 1 ≠ (q.1.1 : ℝ) := by
            intro heq
            have h0 : (0 : ℝ) ≤ q.1.1 := q.1.1.2.1
            have h1' : (q.1.2 : ℝ) ≤ 1 := q.1.2.2.2
            exact hq01 ⟨by linarith, by linarith⟩
          have hpos : 0 < (q.1.1 : ℝ) - ((q.1.2 : ℝ) - 1) := by
            have h0 : (0 : ℝ) ≤ q.1.1 := q.1.1.2.1
            have h1' : (q.1.2 : ℝ) ≤ 1 := q.1.2.2.2
            rcases lt_or_eq_of_le (show (q.1.2 : ℝ) - 1 ≤ (q.1.1 : ℝ) by linarith) with hlt | heq
            · linarith
            · exact (hne' heq).elim
          simp only [hqne, hq01, hne', ↓reduceIte]
          rw [unitDir_div_pos hpos]
          have hper_q : γ ((q.1.2 : ℝ) - 1) = γ q.1.2 := by
            have := hper ((q.1.2 : ℝ) - 1)
            simpa using this.symm
          rw [hper_q]
          unfold unitDir
          rw [← neg_div, neg_sub, norm_sub_rev]
      · have hval : secant p = unitDir (γ p.1.2 - γ p.1.1) := by
          simp only [secant, h1, h2, ↓reduceIte]
        rw [ContinuousAt, hval]
        have hdiff_cont : Continuous (fun q : Tri => γ q.1.2 - γ q.1.1) :=
          (hγ_cont.comp (by fun_prop)).sub (hγ_cont.comp (by fun_prop))
        have hu_tend := tendsto_unitDir_of_tendsto hdiff_cont.continuousAt.tendsto
          (hsec_diff_ne p h1 h2)
        refine hu_tend.congr' ?_
        have hev1 : ∀ᶠ q : Tri in nhds p, (q.1.1 : ℝ) ≠ (q.1.2 : ℝ) := by
          have hc : Continuous (fun q : Tri => (q.1.2 : ℝ) - (q.1.1 : ℝ)) := by fun_prop
          have hpos : 0 < (p.1.2 : ℝ) - (p.1.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2 h1)
          exact (hc.continuousAt.eventually (lt_mem_nhds hpos)).mono fun q hq => by linarith
        have hev2 : ∀ᶠ q : Tri in nhds p, ¬((q.1.1 : ℝ) = 0 ∧ (q.1.2 : ℝ) = 1) := by
          have hc : Continuous (fun q : Tri => (q.1.2 : ℝ) - (q.1.1 : ℝ)) := by fun_prop
          have hlt : (p.1.2 : ℝ) - (p.1.1 : ℝ) < 1 := by
            have h0 : (0 : ℝ) ≤ p.1.1 := p.1.1.2.1
            have h1' : (p.1.2 : ℝ) ≤ 1 := p.1.2.2.2
            by_contra hge; push Not at hge
            exact h2 ⟨by linarith, by linarith⟩
          exact (hc.continuousAt.eventually (gt_mem_nhds hlt)).mono fun q hq ⟨h0, h1'⟩ => by
            linarith
        refine (hev1.and hev2).mono fun q ⟨hq1, hq2⟩ => ?_
        simp only [secant, hq1, hq2, ↓reduceIte]
  let angleMap : C(Tri, Real.Angle) :=
    ⟨fun p => (Complex.arg (secant p) : Real.Angle), by
      rw [continuous_iff_continuousAt]
      intro p
      exact (Complex.continuousAt_arg_coe_angle (hsec_ne p)).comp hsec_cont.continuousAt⟩
  let diagPath : C(unitInterval, Tri) := ⟨fun t => ⟨(t, t), le_rfl⟩, by fun_prop⟩
  let twoLegsFun : unitInterval → Tri := fun t =>
    ⟨(⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩,
      ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩), by
      dsimp
      exact max_le (le_min (by linarith [t.2.1]) zero_le_one)
        (le_min (by linarith [t.2.1]) (by linarith [t.2.2]))⟩
  have htwoLegs_cont : Continuous twoLegsFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact Continuous.subtype_mk (by fun_prop) _
  let twoLegs : C(unitInterval, Tri) := ⟨twoLegsFun, htwoLegs_cont⟩
  let γ₀ : C(unitInterval, Real.Angle) := angleMap.comp diagPath
  let γ₁ : C(unitInterval, Real.Angle) := angleMap.comp twoLegs
  have hhom : γ₀.HomotopicRel γ₁ {0, 1} := by
    let Htri : unitInterval × unitInterval → Tri := fun p =>
      ⟨(⟨(1 - (p.1 : ℝ)) * ((diagPath p.2).1.1 : ℝ) + (p.1 : ℝ) * ((twoLegs p.2).1.1 : ℝ), by
          have := p.1.2.1; have := p.1.2.2
          have := (diagPath p.2).1.1.2.1; have := (twoLegs p.2).1.1.2.1; nlinarith, by
          have := p.1.2.1; have := p.1.2.2
          have := (diagPath p.2).1.1.2.2; have := (twoLegs p.2).1.1.2.2; nlinarith⟩,
        ⟨(1 - (p.1 : ℝ)) * ((diagPath p.2).1.2 : ℝ) + (p.1 : ℝ) * ((twoLegs p.2).1.2 : ℝ), by
          have := p.1.2.1; have := p.1.2.2
          have := (diagPath p.2).1.2.2.1; have := (twoLegs p.2).1.2.2.1; nlinarith, by
          have := p.1.2.1; have := p.1.2.2
          have := (diagPath p.2).1.2.2.2; have := (twoLegs p.2).1.2.2.2; nlinarith⟩), by
        dsimp
        have := p.1.2.1; have := p.1.2.2
        have := (diagPath p.2).2; have := (twoLegs p.2).2
        nlinarith⟩
    have hHtri_cont : Continuous Htri := by
      have hc1 : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hcd1 : Continuous (fun p : unitInterval × unitInterval => ((diagPath p.2).1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          (diagPath.continuous.comp continuous_snd)))
      have hcd2 : Continuous (fun p : unitInterval × unitInterval => ((diagPath p.2).1.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
          (diagPath.continuous.comp continuous_snd)))
      have hct1 : Continuous (fun p : unitInterval × unitInterval => ((twoLegs p.2).1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          (twoLegs.continuous.comp continuous_snd)))
      have hct2 : Continuous (fun p : unitInterval × unitInterval => ((twoLegs p.2).1.2 : ℝ)) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
          (twoLegs.continuous.comp continuous_snd)))
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact Continuous.subtype_mk (((continuous_const.sub hc1).mul hcd1).add (hc1.mul hct1)) _
      · exact Continuous.subtype_mk (((continuous_const.sub hc1).mul hcd2).add (hc1.mul hct2)) _
    refine ⟨{
      toFun := fun p => angleMap (Htri p)
      continuous_toFun := angleMap.continuous.comp hHtri_cont
      map_zero_left := fun t => by
        change angleMap (Htri (0, t)) = angleMap (diagPath t)
        congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [Htri]
      map_one_left := fun t => by
        change angleMap (Htri (1, t)) = angleMap (twoLegs t)
        congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [Htri]
      prop' := fun σ t ht => by
        rcases ht with rfl | rfl
        · change angleMap (Htri (σ, 0)) = angleMap (diagPath 0)
          congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
            simp [Htri, diagPath, twoLegs, twoLegsFun]
        · change angleMap (Htri (σ, 1)) = angleMap (diagPath 1)
          congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
            (simp [Htri, diagPath, twoLegs, twoLegsFun]; try norm_num)
    }⟩
  have hleft_im : ∀ u : unitInterval, 0 ≤ (secant ⟨(0, u), u.2.1⟩).im := by
    intro u
    dsimp only [secant]
    split_ifs with h1 h2
    · unfold unitDir
      rw [Complex.div_ofReal_im]
      simp [htan_im]
    · unfold unitDir
      rw [Complex.neg_im, Complex.div_ofReal_im, htan_im, zero_div, neg_zero]
    · unfold unitDir
      rw [Complex.div_ofReal_im]
      exact div_nonneg (by simpa [Complex.sub_im] using sub_nonneg.mpr (hmin u)) (norm_nonneg _)
  have htop_im : ∀ u : unitInterval, (secant ⟨(u, 1), u.2.2⟩).im ≤ 0 := by
    intro u
    dsimp only [secant]
    split_ifs with h1 h2
    · unfold unitDir
      rw [Complex.div_ofReal_im]
      have hu1 : (u : ℝ) = 1 := h1
      have h10 : γ' 1 = γ' 0 := by simpa using hper' 0
      rw [hu1, h10, htan_im, zero_div]
    · unfold unitDir
      rw [Complex.neg_im, Complex.div_ofReal_im, htan_im, zero_div, neg_zero]
    · unfold unitDir
      rw [Complex.div_ofReal_im]
      have h10 : γ 1 = γ 0 := by simpa using hper 0
      have him : (γ 1 - γ u).im ≤ 0 := by
        rw [h10, Complex.sub_im]; linarith [hmin u]
      exact div_nonpos_of_nonpos_of_nonneg him (norm_nonneg _)
  have hθ_lifts : ((↑) : ℝ → Real.Angle) ∘ θ = γ₀ := by
    ext t
    simp only [Function.comp_apply, γ₀, ContinuousMap.comp_apply, angleMap, diagPath,
      ContinuousMap.coe_mk, secant, ↓reduceIte]
    rw [arg_unitDir_coe_angle (hne _)]
    exact hθ t
  have hcov : IsCoveringMap ((↑) : ℝ → Real.Angle) :=
    AddCircle.isCoveringMap_coe (2 * Real.pi)
  have hcompare : ∀ f₁ : C(unitInterval, ℝ), (((↑) : ℝ → Real.Angle) ∘ f₁ = γ₁) →
      θ 1 - θ 0 = f₁ 1 - f₁ 0 := by
    intro f₁ hf₁
    have h0eq : ((θ 0 : ℝ) : Real.Angle) = (f₁ 0 : Real.Angle) := by
      have h1 := congr_fun hθ_lifts 0
      have h2 := congr_fun hf₁ 0
      have h3 : γ₀ 0 = γ₁ 0 := by
        change angleMap (diagPath 0) = angleMap (twoLegs 0)
        congr 1; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
          simp [diagPath, twoLegs, twoLegsFun]
      exact h1.trans (h3.trans h2.symm)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ 0 - f₁ 0 = k • (2 * Real.pi) := by
      have hmem := QuotientAddGroup.eq_iff_sub_mem.mp h0eq.symm
      rw [AddSubgroup.mem_zmultiples_iff] at hmem
      rcases hmem with ⟨k, hk⟩
      exact ⟨-k, by rw [neg_zsmul]; linarith [hk]⟩
    let θ' : C(unitInterval, ℝ) :=
      ⟨fun t => θ t - k • (2 * Real.pi), by fun_prop⟩
    have hθ'_0 : θ' 0 = f₁ 0 := by dsimp [θ']; linarith
    have hθ'_lifts : ((↑) : ℝ → Real.Angle) ∘ θ' = γ₀ := by
      ext t
      simp only [Function.comp_apply, θ', ContinuousMap.coe_mk]
      rw [Real.Angle.coe_sub]
      have hz : ((k • (2 * Real.pi) : ℝ) : Real.Angle) = 0 := by
        change ((k • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0
        rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      rw [hz, sub_zero]
      exact congr_fun hθ_lifts t
    have hγ₀_0 : γ₀ 0 = (f₁ 0 : Real.Angle) := by
      rw [← congr_fun hθ'_lifts 0, Function.comp_apply, hθ'_0]
    have hγ₁_0 : γ₁ 0 = (f₁ 0 : Real.Angle) := (congr_fun hf₁ 0).symm
    have hlift0 : θ' = hcov.liftPath γ₀ (f₁ 0) hγ₀_0 :=
      (hcov.eq_liftPath_iff' hγ₀_0).mpr ⟨hθ'_lifts, hθ'_0⟩
    have hlift1 : f₁ = hcov.liftPath γ₁ (f₁ 0) hγ₁_0 :=
      (hcov.eq_liftPath_iff' hγ₁_0).mpr ⟨hf₁, rfl⟩
    have hend : θ' 1 = f₁ 1 := by
      have h1 := congr_arg (fun g : C(unitInterval, ℝ) => g 1) hlift0
      have h2 := congr_arg (fun g : C(unitInterval, ℝ) => g 1) hlift1
      rw [h1, h2]
      exact hcov.liftPath_apply_one_eq_of_homotopicRel hhom (f₁ 0) hγ₀_0 hγ₁_0
    dsimp [θ'] at hend
    linarith
  have htwo_0 : twoLegs 0 = ⟨(0, 0), le_rfl⟩ := by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [twoLegs, twoLegsFun]
  have htwo_half : twoLegs ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨(0, 1), by norm_num⟩ := by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> simp [twoLegs, twoLegsFun]
  have htwo_1 : twoLegs 1 = ⟨(1, 1), le_rfl⟩ := by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;>
      (simp [twoLegs, twoLegsFun]; try norm_num)
  have htwo_left : ∀ (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2),
      twoLegs t = ⟨(0, ⟨2 * t, by linarith [t.2.1], by linarith [ht]⟩), by dsimp; linarith [t.2.1]⟩ := by
    intro t ht
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · simp only [twoLegs, twoLegsFun, ContinuousMap.coe_mk]
      exact max_eq_left (by linarith)
    · simp only [twoLegs, twoLegsFun, ContinuousMap.coe_mk]
      exact min_eq_left (by linarith)
  have htwo_right : ∀ (t : unitInterval) (ht : ¬((t : ℝ) ≤ 1 / 2)),
      twoLegs t = ⟨(⟨2 * t - 1, by linarith [ht], by linarith [t.2.2]⟩, 1), by dsimp; linarith [t.2.2]⟩ := by
    intro t ht
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · simp only [twoLegs, twoLegsFun, ContinuousMap.coe_mk]
      exact max_eq_right (by linarith)
    · simp only [twoLegs, twoLegsFun, ContinuousMap.coe_mk]
      exact min_eq_right (by linarith)
  rcases lt_or_gt_of_ne htan_re_ne with hneg | hpos
  · right
    have hu0 : unitDir (γ' 0) = -1 := by
      unfold unitDir
      have hnorm : ‖γ' 0‖ = -(γ' 0).re := by
        rw [Complex.norm_def, Complex.normSq_apply, htan_im]
        have : (γ' 0).re * (γ' 0).re + 0 * 0 = (γ' 0).re ^ 2 := by ring
        rw [this, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      rw [hnorm]
      apply Complex.ext
      · rw [Complex.div_ofReal_re]; simp [div_neg, div_self htan_re_ne]
      · rw [Complex.div_ofReal_im, htan_im]; simp
    have hsec_00 : secant (twoLegs 0) = -1 := by
      rw [htwo_0]; simp [secant, hu0]
    have hsec_01 : secant (twoLegs ⟨1 / 2, by norm_num, by norm_num⟩) = 1 := by
      rw [htwo_half]; simp [secant, hu0]
    have hsec_11 : secant (twoLegs 1) = -1 := by
      rw [htwo_1]
      have h10 : γ' 1 = γ' 0 := by simpa using hper' 0
      simp [secant, h10, hu0]
    let f₁Fun : unitInterval → ℝ := fun t =>
      if (t : ℝ) ≤ 1 / 2 then Real.arccos (secant (twoLegs t)).re
      else -Real.arccos (secant (twoLegs t)).re
    have hf₁_cont : Continuous f₁Fun := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const ?_
      intro t ht
      have ht' : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
      rw [ht', hsec_01]
      simp [Real.arccos_one]
    let f₁ : C(unitInterval, ℝ) := ⟨f₁Fun, hf₁_cont⟩
    have hf₁_lifts : ((↑) : ℝ → Real.Angle) ∘ f₁ = γ₁ := by
      ext t
      simp only [Function.comp_apply, f₁, f₁Fun, ContinuousMap.coe_mk, γ₁, ContinuousMap.comp_apply,
        angleMap]
      split_ifs with h
      · have him : 0 ≤ (secant (twoLegs t)).im := by
          rw [htwo_left t h]; exact hleft_im _
        exact arccos_re_coe_angle_of_im_nonneg (hsec_norm _) him
      · have him : (secant (twoLegs t)).im ≤ 0 := by
          rw [htwo_right t h]; exact htop_im _
        exact neg_arccos_re_coe_angle_of_im_nonpos (hsec_norm _) him
    rw [hcompare f₁ hf₁_lifts]
    have hf0 : f₁ 0 = Real.pi := by
      simp [f₁, f₁Fun, hsec_00, Real.arccos_neg_one]
    have hf1 : f₁ 1 = -Real.pi := by
      change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_right (by norm_num), hsec_11]
      simp [Real.arccos_neg_one]
    rw [hf0, hf1]; ring
  · left
    have hu0 : unitDir (γ' 0) = 1 := by
      unfold unitDir
      have hnorm : ‖γ' 0‖ = (γ' 0).re := by
        rw [Complex.norm_def, Complex.normSq_apply, htan_im]
        have : (γ' 0).re * (γ' 0).re + 0 * 0 = (γ' 0).re ^ 2 := by ring
        rw [this, Real.sqrt_sq hpos.le]
      rw [hnorm]
      apply Complex.ext
      · rw [Complex.div_ofReal_re, div_self htan_re_ne]; rfl
      · rw [Complex.div_ofReal_im, htan_im, zero_div]; rfl
    have hsec_00 : secant (twoLegs 0) = 1 := by
      rw [htwo_0]; simp [secant, hu0]
    have hsec_01 : secant (twoLegs ⟨1 / 2, by norm_num, by norm_num⟩) = -1 := by
      rw [htwo_half]; simp [secant, hu0]
    have hsec_11 : secant (twoLegs 1) = 1 := by
      rw [htwo_1]
      have h10 : γ' 1 = γ' 0 := by simpa using hper' 0
      simp [secant, h10, hu0]
    let f₁Fun : unitInterval → ℝ := fun t =>
      if (t : ℝ) ≤ 1 / 2 then Real.arccos (secant (twoLegs t)).re
      else Real.pi + Real.arccos (-(secant (twoLegs t)).re)
    have hf₁_cont : Continuous f₁Fun := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const ?_
      intro t ht
      have ht' : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
      rw [ht', hsec_01]
      simp [Real.arccos_neg_one, Real.arccos_one]
    let f₁ : C(unitInterval, ℝ) := ⟨f₁Fun, hf₁_cont⟩
    have hf₁_lifts : ((↑) : ℝ → Real.Angle) ∘ f₁ = γ₁ := by
      ext t
      simp only [Function.comp_apply, f₁, f₁Fun, ContinuousMap.coe_mk, γ₁, ContinuousMap.comp_apply,
        angleMap]
      split_ifs with h
      · have him : 0 ≤ (secant (twoLegs t)).im := by
          rw [htwo_left t h]; exact hleft_im _
        exact arccos_re_coe_angle_of_im_nonneg (hsec_norm _) him
      · have him : (secant (twoLegs t)).im ≤ 0 := by
          rw [htwo_right t h]; exact htop_im _
        exact pi_add_arccos_neg_re_coe_angle_of_im_nonpos (hsec_norm _) him
    rw [hcompare f₁ hf₁_lifts]
    have hf0 : f₁ 0 = 0 := by
      simp [f₁, f₁Fun, hsec_00, Real.arccos_one]
    have hf1 : f₁ 1 = 2 * Real.pi := by
      change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_right (by norm_num), hsec_11]
      simp [Real.arccos_neg_one]
      ring
    rw [hf0, hf1]; ring

/-! ### Part 2B: Hopf's Umlaufsatz for Simple Closed Polygons -/

private structure SimplePolygon where
  n : ℕ
  hn : 3 ≤ n
  verts : Fin n → ℂ
  inj : Function.Injective verts
  no_vert_on_open : ∀ i j : Fin n,
    verts j ∉ openSegment ℝ (verts i) (verts ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
  disj_open : ∀ i j : Fin n, i ≠ j →
    Disjoint (openSegment ℝ (verts i) (verts ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))
             (openSegment ℝ (verts j) (verts ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))

namespace SimplePolygon

private def nextIdx (P : SimplePolygon) (i : Fin P.n) : Fin P.n :=
  ⟨(i.1 + 1) % P.n, Nat.mod_lt _ (by have := P.hn; omega)⟩

private def prevIdx (P : SimplePolygon) (i : Fin P.n) : Fin P.n :=
  ⟨(i.1 + P.n - 1) % P.n, Nat.mod_lt _ (by have := P.hn; omega)⟩

private lemma prev_next (P : SimplePolygon) (i : Fin P.n) :
    P.prevIdx (P.nextIdx i) = i := by
  ext
  dsimp [prevIdx, nextIdx]
  have hi := i.2
  have hn := P.hn
  by_cases h : i.1 + 1 < P.n
  · rw [Nat.mod_eq_of_lt h]
    have : i.1 + 1 + P.n - 1 = i.1 + P.n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = P.n := by omega
    rw [heq, Nat.mod_self]
    have : 0 + P.n - 1 = i.1 := by omega
    rw [this, Nat.mod_eq_of_lt hi]

private lemma next_prev (P : SimplePolygon) (i : Fin P.n) :
    P.nextIdx (P.prevIdx i) = i := by
  ext
  dsimp [prevIdx, nextIdx]
  have hi := i.2
  have hn := P.hn
  by_cases h : i.1 = 0
  · rw [h]
    have h1 : (0 + P.n - 1) % P.n = P.n - 1 := by
      have : 0 + P.n - 1 = P.n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : P.n - 1 + 1 = P.n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.1 + P.n - 1) % P.n = i.1 - 1 := by
      have : i.1 + P.n - 1 = (i.1 - 1) + P.n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma next_ne (P : SimplePolygon) (i : Fin P.n) : P.nextIdx i ≠ i := by
  intro h
  have := congr_arg Fin.val h
  dsimp [nextIdx] at this
  have hi := i.2; have hn := P.hn
  by_cases hlt : i.1 + 1 < P.n
  · rw [Nat.mod_eq_of_lt hlt] at this; omega
  · have heq : i.1 + 1 = P.n := by omega
    rw [heq, Nat.mod_self] at this; omega

private lemma next_ne_prev (P : SimplePolygon) (i : Fin P.n) :
    P.nextIdx i ≠ P.prevIdx i := by
  intro h
  have := congr_arg Fin.val h
  dsimp [nextIdx, prevIdx] at this
  have hi := i.2; have hn := P.hn
  by_cases h0 : i.1 = 0
  · rw [h0] at this
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < P.n),
        Nat.mod_eq_of_lt (by omega : 0 + P.n - 1 < P.n)] at this
    omega
  · by_cases hlast : i.1 + 1 = P.n
    · rw [hlast, Nat.mod_self] at this
      have h1 : (i.1 + P.n - 1) % P.n = i.1 - 1 := by
        have : i.1 + P.n - 1 = (i.1 - 1) + P.n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at this; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < P.n)] at this
      have h1 : (i.1 + P.n - 1) % P.n = i.1 - 1 := by
        have : i.1 + P.n - 1 = (i.1 - 1) + P.n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at this; omega

private noncomputable def edgeLen (P : SimplePolygon) (i : Fin P.n) : ℝ :=
  ‖P.verts (P.nextIdx i) - P.verts i‖

private lemma edgeLen_pos (P : SimplePolygon) (i : Fin P.n) : 0 < P.edgeLen i :=
  norm_pos_iff.mpr (sub_ne_zero.mpr fun h => P.next_ne i (P.inj h))

private noncomputable def dir (P : SimplePolygon) (i : Fin P.n) : ℂ :=
  unitDir (P.verts (P.nextIdx i) - P.verts i)

private lemma norm_dir (P : SimplePolygon) (i : Fin P.n) : ‖P.dir i‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr fun h => P.next_ne i (P.inj h))

private lemma dir_ne_zero (P : SimplePolygon) (i : Fin P.n) : P.dir i ≠ 0 :=
  unitDir_ne_zero (sub_ne_zero.mpr fun h => P.next_ne i (P.inj h))

private lemma edge_eq_len_mul_dir (P : SimplePolygon) (i : Fin P.n) :
    P.verts (P.nextIdx i) - P.verts i = (P.edgeLen i : ℂ) * P.dir i := by
  dsimp [edgeLen, dir, unitDir]
  have hne : (‖P.verts (P.nextIdx i) - P.verts i‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (P.edgeLen_pos i).ne'
  rw [mul_div_cancel₀ _ hne]

private lemma dir_ne_neg_prev (P : SimplePolygon) (i : Fin P.n) :
    P.dir i ≠ -P.dir (P.prevIdx i) := by
  intro hback
  let a := P.edgeLen i
  let b := P.edgeLen (P.prevIdx i)
  have ha : 0 < a := P.edgeLen_pos i
  have hb : 0 < b := P.edgeLen_pos (P.prevIdx i)
  have h1 : P.verts (P.nextIdx i) - P.verts i = (a : ℂ) * P.dir i := P.edge_eq_len_mul_dir i
  have h2 : P.verts (P.prevIdx i) - P.verts i = (b : ℂ) * P.dir i := by
    have hprev := P.edge_eq_len_mul_dir (P.prevIdx i)
    rw [P.next_prev] at hprev
    have hneg : P.verts (P.prevIdx i) - P.verts i = -(P.verts i - P.verts (P.prevIdx i)) := by ring
    rw [hneg, hprev, hback]
    ring
  rcases lt_trichotomy a b with hlt | heq | hgt
  · -- a < b: verts (nextIdx i) lies in openSegment (verts (prevIdx i)) (verts i)
    apply P.no_vert_on_open (P.prevIdx i) (P.nextIdx i)
    rw [show (⟨((P.prevIdx i).1 + 1) % P.n, _⟩ : Fin P.n) = i from P.next_prev i]
    refine ⟨a / b, 1 - a / b, div_pos ha hb, sub_pos.mpr ((div_lt_one hb).mpr hlt), by ring, ?_⟩
    have hbne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hgoal : (a / b : ℝ) • P.verts (P.prevIdx i) + (1 - a / b : ℝ) • P.verts i =
        P.verts i + ((a / b : ℝ) : ℂ) * (P.verts (P.prevIdx i) - P.verts i) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hgoal, h2, Complex.ofReal_div]
    rw [show (a : ℂ) / (b : ℂ) * ((b : ℂ) * P.dir i) = (a : ℂ) * P.dir i by
      field_simp]
    rw [← h1]; ring
  · -- a = b: verts (nextIdx i) = verts (prevIdx i)
    have hveq : P.verts (P.nextIdx i) = P.verts (P.prevIdx i) := by
      have : P.verts (P.nextIdx i) - P.verts i = P.verts (P.prevIdx i) - P.verts i := by
        rw [h1, h2, heq]
      exact sub_left_inj.mp this
    exact P.next_ne_prev i (P.inj hveq)
  · -- b < a: verts (prevIdx i) lies in openSegment (verts i) (verts (nextIdx i))
    apply P.no_vert_on_open i (P.prevIdx i)
    refine ⟨1 - b / a, b / a, sub_pos.mpr ((div_lt_one ha).mpr hgt), div_pos hb ha, by ring, ?_⟩
    have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hgoal : (1 - b / a : ℝ) • P.verts i + (b / a : ℝ) • P.verts (P.nextIdx i) =
        P.verts i + ((b / a : ℝ) : ℂ) * (P.verts (P.nextIdx i) - P.verts i) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    change (1 - b / a : ℝ) • P.verts i + (b / a : ℝ) • P.verts (P.nextIdx i) = P.verts (P.prevIdx i)
    rw [hgoal, h1, Complex.ofReal_div]
    rw [show (b : ℂ) / (a : ℂ) * ((a : ℂ) * P.dir i) = (b : ℂ) * P.dir i by
      field_simp]
    rw [← h2]; ring

private noncomputable def turnAngle (P : SimplePolygon) (i : Fin P.n) : ℝ :=
  Complex.arg (P.dir i / P.dir (P.prevIdx i))

private noncomputable def turningSum (P : SimplePolygon) : ℝ :=
  ∑ i : Fin P.n, P.turnAngle i

private lemma turnAngle_ratio_ne_neg_one (P : SimplePolygon) (i : Fin P.n) :
    P.dir i / P.dir (P.prevIdx i) ≠ -1 := by
  intro h
  have hne := P.dir_ne_zero (P.prevIdx i)
  have := (div_eq_iff hne).mp h
  exact P.dir_ne_neg_prev i (by simpa using this)

private lemma convex_one_unit_mem_slitPlane {w : ℂ} (hw : ‖w‖ = 1) (hwne : w ≠ -1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((1 - u : ℝ) : ℂ) + (u : ℂ) * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    have hsq : w.re ^ 2 = 1 := by
      have h1 := Complex.normSq_apply w
      have h2 : Complex.normSq w = ‖w‖ ^ 2 := (Complex.sq_norm w).symm
      rw [hw, one_pow] at h2
      rw [him] at h1
      nlinarith
    have hre1 : w.re = 1 := by
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h
      · exfalso; exact hwne (Complex.ext h (by simpa using him))
    simp [hre1]
  · rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · left; simp
    · right
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero]
      exact mul_ne_zero hu_pos.ne' him

/-- Helper: a periodic function of period `T > 0` that agrees on each piece `[c k, c (k+1)]`
with a `C¹` function `g k` whose derivative matches `f'` on `[c k, c (k+1)]` is differentiable
everywhere with derivative `f'`. -/
private lemma hasDerivAt_of_periodic_piecewise {M : ℕ} (hM : 0 < M)
    {T : ℝ} (hT : 0 < T)
    (c : ℕ → ℝ) (hc0 : c 0 = 0) (hcM : c M = T)
    (hc_mono : ∀ k < M, c k < c (k + 1))
    (f f' : ℝ → ℂ) (hf_per : ∀ t, f (t + T) = f t) (hf'_per : ∀ t, f' (t + T) = f' t)
    (g g' : Fin M → ℝ → ℂ)
    (hg_deriv : ∀ k : Fin M, ∀ t, HasDerivAt (g k) (g' k t) t)
    (hf_eq : ∀ k : Fin M, ∀ t ∈ Set.Icc (c k.1) (c (k.1 + 1)), f t = g k t)
    (hf'_eq : ∀ k : Fin M, ∀ t ∈ Set.Icc (c k.1) (c (k.1 + 1)), f' t = g' k t) :
    ∀ t : ℝ, HasDerivAt f (f' t) t := by
  have hf_zper : ∀ (n : ℤ) (t : ℝ), f (t + n * T) = f t := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
      rw [h1, hf_per, ih]
    | pred n ih =>
      intro t
      have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = t + ((-(n : ℤ) : ℤ) : ℝ) * T := by
        push_cast; ring
      rw [← hf_per (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T), h1, ih]
  have hf'_zper : ∀ (n : ℤ) (t : ℝ), f' (t + n * T) = f' t := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
      rw [h1, hf'_per, ih]
    | pred n ih =>
      intro t
      have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = t + ((-(n : ℤ) : ℤ) : ℝ) * T := by
        push_cast; ring
      rw [← hf'_per (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T), h1, ih]
  -- Reduce to s ∈ [0, T)
  suffices hbase : ∀ s ∈ Set.Ico 0 T, HasDerivAt f (f' s) s by
    intro t
    let q : ℤ := ⌊t / T⌋
    let s : ℝ := t - q * T
    have hs : s ∈ Set.Ico 0 T := by
      have h1 : (q : ℝ) ≤ t / T := Int.floor_le (t / T)
      have h2 : t / T < (q : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      have h1' : (q : ℝ) * T ≤ t := (le_div_iff₀ hT).mp h1
      have h2' : t < ((q : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h2
      exact ⟨by linarith, by linarith⟩
    have hd : HasDerivAt f (f' s) (t - (q : ℝ) * T) := hbase s hs
    have hcomp : HasDerivAt (fun x : ℝ => f (x - q * T)) (f' s) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - (q : ℝ) * T) 1 t := (hasDerivAt_id' t).sub_const _
      simpa [Function.comp_def] using hd.scomp t hsub
    have hfun : (fun x : ℝ => f (x - (q : ℝ) * T)) = f := by
      ext x
      have := hf_zper (-q) x
      simpa [sub_eq_add_neg] using this
    have hval : f' s = f' t := by
      have := hf'_zper (-q) t
      simpa [s, sub_eq_add_neg] using this
    rw [hfun, hval] at hcomp
    exact hcomp
  -- Prove HasDerivAt for s ∈ [0, T)
  intro s hs
  have hpart : ∃ k : Fin M, c k.1 ≤ s ∧ s < c (k.1 + 1) := by
    have hex : ∃ m ≤ M, s < c m := ⟨M, le_rfl, hcM.symm ▸ hs.2⟩
    let m := Nat.find hex
    have hm : m ≤ M ∧ s < c m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0, hc0] at hm
      linarith [hs.1]
    have hprev : ¬(m - 1 ≤ M ∧ s < c (m - 1)) := Nat.find_min hex (by omega)
    have hge : c (m - 1) ≤ s := by
      by_contra hlt; push Not at hlt
      exact hprev ⟨by omega, hlt⟩
    refine ⟨⟨m - 1, by omega⟩, hge, ?_⟩
    simpa [show m - 1 + 1 = m by omega] using hm.2
  obtain ⟨k, hck_le, hck_lt⟩ := hpart
  rcases lt_or_eq_of_le hck_le with hlt | heq
  · -- Strictly inside (c k, c (k + 1))
    have hmem : Set.Ioo (c k.1) (c (k.1 + 1)) ∈ nhds s := Ioo_mem_nhds hlt hck_lt
    have hev : f =ᶠ[nhds s] g k :=
      Filter.mem_of_superset hmem fun x hx => hf_eq k x ⟨hx.1.le, hx.2.le⟩
    rw [hf'_eq k s ⟨hlt.le, hck_lt.le⟩]
    exact (hg_deriv k s).congr_of_eventuallyEq hev
  · -- At breakpoint s = c k: combine right derivative from piece k and left derivative from prev piece
    have hright : HasDerivWithinAt f (f' s) (Set.Ici s) s := by
      have hmem : Set.Ico s (c (k.1 + 1)) ∈ nhdsWithin s (Set.Ici s) :=
        Ico_mem_nhdsGE hck_lt
      have hev : f =ᶠ[nhdsWithin s (Set.Ici s)] g k :=
        Filter.mem_of_superset hmem fun x hx => hf_eq k x ⟨heq ▸ hx.1, hx.2.le⟩
      rw [hf'_eq k s ⟨heq.le, hck_lt.le⟩]
      exact (hg_deriv k s).hasDerivWithinAt.congr_of_eventuallyEq hev
        (hf_eq k s ⟨heq.le, hck_lt.le⟩)
    have hleft : HasDerivWithinAt f (f' s) (Set.Iic s) s := by
      by_cases hk0 : k.1 = 0
      · -- s = c 0 = 0: left piece is last piece (M - 1) shifted by -T
        have hs0 : s = 0 := by rw [← heq, hk0, hc0]
        let klast : Fin M := ⟨M - 1, by omega⟩
        have hklast_end : c (klast.1 + 1) = T := by
          have : klast.1 + 1 = M := by dsimp [klast]; omega
          rw [this, hcM]
        have hclast_lt : c klast.1 < T := hklast_end ▸ hc_mono klast.1 klast.2
        have hmem : Set.Ioc (c klast.1 - T) s ∈ nhdsWithin s (Set.Iic s) :=
          Ioc_mem_nhdsLE (by linarith)
        have hev : f =ᶠ[nhdsWithin s (Set.Iic s)] (fun x => g klast (x + T)) :=
          Filter.mem_of_superset hmem fun x hx => by
            show f x = g klast (x + T)
            rw [← hf_per x]
            exact hf_eq klast (x + T) ⟨by linarith [hx.1], by rw [hklast_end]; linarith [hx.2]⟩
        have hd_last : HasDerivAt (fun x : ℝ => g klast (x + T)) (g' klast (s + T)) s := by
          simpa [Function.comp_def] using (hg_deriv klast (s + T)).scomp s ((hasDerivAt_id' s).add_const T)
        have hf'_val : f' s = g' klast (s + T) := by
          rw [← hf'_per s]
          exact hf'_eq klast (s + T) ⟨by linarith, by rw [hklast_end, hs0, zero_add]⟩
        have hf_val : f s = g klast (s + T) := by
          rw [← hf_per s]
          exact hf_eq klast (s + T) ⟨by linarith, by rw [hklast_end, hs0, zero_add]⟩
        rw [hf'_val]
        exact hd_last.hasDerivWithinAt.congr_of_eventuallyEq hev hf_val
      · -- s = c k with k > 0: left piece is k - 1
        let kprev : Fin M := ⟨k.1 - 1, by omega⟩
        have hkprev_end : c (kprev.1 + 1) = s := by
          have : kprev.1 + 1 = k.1 := by dsimp [kprev]; omega
          rw [this, heq]
        have hprev_lt : c kprev.1 < s := hkprev_end ▸ hc_mono kprev.1 kprev.2
        have hmem : Set.Ioc (c kprev.1) s ∈ nhdsWithin s (Set.Iic s) :=
          Ioc_mem_nhdsLE hprev_lt
        have hev : f =ᶠ[nhdsWithin s (Set.Iic s)] g kprev :=
          Filter.mem_of_superset hmem fun x hx =>
            hf_eq kprev x ⟨hx.1.le, hkprev_end.symm ▸ hx.2⟩
        have hf'_val : f' s = g' kprev s :=
          hf'_eq kprev s ⟨hprev_lt.le, hkprev_end.symm ▸ le_rfl⟩
        have hf_val : f s = g kprev s :=
          hf_eq kprev s ⟨hprev_lt.le, hkprev_end.symm ▸ le_rfl⟩
        rw [hf'_val]
        exact (hg_deriv kprev s).hasDerivWithinAt.congr_of_eventuallyEq hev hf_val
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion

/-- Helper: a quasi-periodic function `Θ (t + T) = Θ t + S` that agrees on each piece
`[c k, c (k+1)]` with a continuous function `h k` is continuous on all of `ℝ`. -/
private lemma continuous_of_quasiperiodic_piecewise {M : ℕ} (hM : 0 < M)
    {T S : ℝ} (hT : 0 < T)
    (c : ℕ → ℝ) (hc0 : c 0 = 0) (hcM : c M = T)
    (hc_mono : ∀ k < M, c k < c (k + 1))
    (Θ : ℝ → ℝ) (hΘ_per : ∀ t, Θ (t + T) = Θ t + S)
    (h : Fin M → ℝ → ℝ)
    (hh_cont : ∀ k : Fin M, ContinuousOn (h k) (Set.Icc (c k.1) (c (k.1 + 1))))
    (hΘ_eq : ∀ k : Fin M, ∀ t ∈ Set.Icc (c k.1) (c (k.1 + 1)), Θ t = h k t) :
    Continuous Θ := by
  have hΘ_zper : ∀ (n : ℤ) (t : ℝ), Θ (t + n * T) = Θ t + n * S := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
      rw [h1, hΘ_per, ih]; push_cast; ring
    | pred n ih =>
      intro t
      have h1 : t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = t + ((-(n : ℤ) : ℤ) : ℝ) * T := by
        push_cast; ring
      have h2 := hΘ_per (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)
      rw [h1, ih] at h2
      push_cast at h2 ⊢; linarith
  rw [continuous_iff_continuousAt]
  suffices hbase : ∀ s ∈ Set.Ico 0 T, ContinuousAt Θ s by
    intro t
    let q : ℤ := ⌊t / T⌋
    let s : ℝ := t - q * T
    have hs : s ∈ Set.Ico 0 T := by
      have h1 : (q : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
      have h2 : t < ((q : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
      exact ⟨by linarith, by linarith⟩
    have hc : ContinuousAt (fun x : ℝ => Θ (x - (q : ℝ) * T)) t :=
      (hbase s hs).comp (f := fun x : ℝ => x - (q : ℝ) * T)
        (by fun_prop : ContinuousAt (fun x : ℝ => x - (q : ℝ) * T) t)
    have hc' : ContinuousAt (fun x : ℝ => Θ (x - (q : ℝ) * T) + (q : ℝ) * S) t :=
      hc.add continuousAt_const
    have hfun : (fun x : ℝ => Θ (x - (q : ℝ) * T) + (q : ℝ) * S) = Θ := by
      ext x
      have hq := hΘ_zper (-q) x
      push_cast at hq
      have hx : x + -(q : ℝ) * T = x - (q : ℝ) * T := by ring
      rw [hx] at hq
      linarith
    rwa [hfun] at hc'
  intro s hs
  have hpart : ∃ k : Fin M, c k.1 ≤ s ∧ s < c (k.1 + 1) := by
    have hex : ∃ m ≤ M, s < c m := ⟨M, le_rfl, hcM.symm ▸ hs.2⟩
    let m := Nat.find hex
    have hm : m ≤ M ∧ s < c m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0, hc0] at hm; linarith [hs.1]
    have hprev : ¬(m - 1 ≤ M ∧ s < c (m - 1)) := Nat.find_min hex (by omega)
    have hge : c (m - 1) ≤ s := by
      by_contra hlt; push Not at hlt; exact hprev ⟨by omega, hlt⟩
    refine ⟨⟨m - 1, by omega⟩, hge, ?_⟩
    simpa [show m - 1 + 1 = m by omega] using hm.2
  obtain ⟨k, hck_le, hck_lt⟩ := hpart
  rcases lt_or_eq_of_le hck_le with hlt | heq
  · have hmem : Set.Ioo (c k.1) (c (k.1 + 1)) ∈ nhds s := Ioo_mem_nhds hlt hck_lt
    have hc_on := (hh_cont k s ⟨hlt.le, hck_lt.le⟩).continuousAt (Icc_mem_nhds hlt hck_lt)
    exact hc_on.congr (Filter.mem_of_superset hmem fun x hx => (hΘ_eq k x ⟨hx.1.le, hx.2.le⟩).symm)
  · have hright : ContinuousWithinAt Θ (Set.Ici s) s := by
      have hcw : ContinuousWithinAt (h k) (Set.Ico s (c (k.1 + 1))) s :=
        (hh_cont k s ⟨heq.le, hck_lt.le⟩).mono fun x hx => ⟨heq ▸ hx.1, hx.2.le⟩
      have hcw' : ContinuousWithinAt Θ (Set.Ico s (c (k.1 + 1))) s :=
        hcw.congr (fun x hx => hΘ_eq k x ⟨heq ▸ hx.1, hx.2.le⟩) (hΘ_eq k s ⟨heq.le, hck_lt.le⟩)
      have hnhds : nhdsWithin s (Set.Ici s) = nhdsWithin s (Set.Ico s (c (k.1 + 1))) := by
        rw [← nhdsWithin_inter_of_mem (Ico_mem_nhdsGE hck_lt)]
        congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
        exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, h1.1⟩⟩
      rwa [ContinuousWithinAt, hnhds]
    have hleft : ContinuousWithinAt Θ (Set.Iic s) s := by
      by_cases hk0 : k.1 = 0
      · have hs0 : s = 0 := by rw [← heq, hk0, hc0]
        let klast : Fin M := ⟨M - 1, by omega⟩
        have hklast_end : c (klast.1 + 1) = T := by
          have : klast.1 + 1 = M := by dsimp [klast]; omega
          rw [this, hcM]
        have hclast_lt : c klast.1 < T := hklast_end ▸ hc_mono klast.1 klast.2
        have hcw_base : ContinuousWithinAt (h klast) (Set.Icc (c klast.1) T) (s + T) := by
          simpa [hklast_end] using hh_cont klast (s + T) ⟨by linarith, by rw [hklast_end, hs0, zero_add]⟩
        have hcw_shift : ContinuousWithinAt (fun x : ℝ => h klast (x + T) - S)
            (Set.Ioc (c klast.1 - T) s) s := by
          have hadd : ContinuousWithinAt (fun x : ℝ => x + T) (Set.Ioc (c klast.1 - T) s) s :=
            (continuous_id.add continuous_const).continuousWithinAt
          have hmaps : Set.MapsTo (fun x : ℝ => x + T) (Set.Ioc (c klast.1 - T) s)
              (Set.Icc (c klast.1) T) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (ContinuousWithinAt.comp (f := fun x : ℝ => x + T) hcw_base hadd hmaps).sub
            continuousWithinAt_const
        have hcw' : ContinuousWithinAt Θ (Set.Ioc (c klast.1 - T) s) s :=
          hcw_shift.congr
            (fun x hx => by
              have := hΘ_eq klast (x + T) ⟨by linarith [hx.1], by rw [hklast_end]; linarith [hx.2]⟩
              linarith [hΘ_per x])
            (by
              have := hΘ_eq klast (s + T) ⟨by linarith, by rw [hklast_end, hs0, zero_add]⟩
              linarith [hΘ_per s])
        have hnhds : nhdsWithin s (Set.Iic s) = nhdsWithin s (Set.Ioc (c klast.1 - T) s) := by
          rw [← nhdsWithin_inter_of_mem (Ioc_mem_nhdsLE (show c klast.1 - T < s by linarith))]
          congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, h1.2⟩⟩
        rwa [ContinuousWithinAt, hnhds]
      · let kprev : Fin M := ⟨k.1 - 1, by omega⟩
        have hkprev_end : c (kprev.1 + 1) = s := by
          have : kprev.1 + 1 = k.1 := by dsimp [kprev]; omega
          rw [this, heq]
        have hprev_lt : c kprev.1 < s := hkprev_end ▸ hc_mono kprev.1 kprev.2
        have hcw : ContinuousWithinAt (h kprev) (Set.Ioc (c kprev.1) s) s :=
          (hh_cont kprev s ⟨hprev_lt.le, hkprev_end.symm ▸ le_rfl⟩).mono fun x hx =>
            ⟨hx.1.le, hkprev_end.symm ▸ hx.2⟩
        have hcw' : ContinuousWithinAt Θ (Set.Ioc (c kprev.1) s) s :=
          hcw.congr (fun x hx => hΘ_eq kprev x ⟨hx.1.le, hkprev_end.symm ▸ hx.2⟩)
            (hΘ_eq kprev s ⟨hprev_lt.le, hkprev_end.symm ▸ le_rfl⟩)
        have hnhds : nhdsWithin s (Set.Iic s) = nhdsWithin s (Set.Ioc (c kprev.1) s) := by
          rw [← nhdsWithin_inter_of_mem (Ioc_mem_nhdsLE hprev_lt)]
          congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, h1.2⟩⟩
        rwa [ContinuousWithinAt, hnhds]
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
    exact hunion


/-- Valid corner-rounding radius for a simple closed polygon. -/
private structure RoundedPoly (P : SimplePolygon) where
  ε : ℝ
  hε_pos : 0 < ε
  hε_edge : ∀ i : Fin P.n, 4 * ε < P.edgeLen i
  hε_vsep : ∀ i j : Fin P.n, i ≠ j → 4 * ε < ‖P.verts i - P.verts j‖
  hε_vseg : ∀ i j : Fin P.n, i ≠ j → i ≠ P.nextIdx j →
    2 * ε < Metric.infDist (P.verts i) (segment ℝ (P.verts j) (P.verts (P.nextIdx j)))

private lemma exists_roundedPoly (P : SimplePolygon) : Nonempty (RoundedPoly P) := by
  classical
  have hNpos : 0 < P.n := by have := P.hn; omega
  have hmin_edge : ∃ e₁ > 0, ∀ i : Fin P.n, e₁ < P.edgeLen i / 4 := by
    have hne : (Finset.univ : Finset (Fin P.n)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => P.edgeLen i / 4) hne
    refine ⟨P.edgeLen i₀ / 8, by linarith [P.edgeLen_pos i₀], fun i => ?_⟩
    have := hi₀ i (Finset.mem_univ i)
    linarith [P.edgeLen_pos i₀]
  have hmin_vsep : ∃ e₂ > 0, ∀ i j : Fin P.n, i ≠ j → e₂ < ‖P.verts i - P.verts j‖ / 4 := by
    let S := (Finset.univ : Finset (Fin P.n × Fin P.n)).filter fun p => p.1 ≠ p.2
    have hne : S.Nonempty := ⟨(⟨0, hNpos⟩, P.nextIdx ⟨0, hNpos⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.next_ne _).symm⟩⟩
    obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S (fun p => ‖P.verts p.1 - P.verts p.2‖ / 4) hne
    have hpos : 0 < ‖P.verts p₀.1 - P.verts p₀.2‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hp₀).2 (P.inj h))
    refine ⟨‖P.verts p₀.1 - P.verts p₀.2‖ / 8, by linarith, fun i j hij => ?_⟩
    have := hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    linarith
  have hnot_mem_noninc : ∀ i j : Fin P.n, i ≠ j → i ≠ P.nextIdx j →
      P.verts i ∉ segment ℝ (P.verts j) (P.verts (P.nextIdx j)) := by
    intro i j hij hin hmem
    rw [segment_eq_image'] at hmem
    obtain ⟨t, ⟨ht0, ht1⟩, heq⟩ := hmem
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp at heq; exact hij (P.inj heq.symm)
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · simp at heq; exact hin (P.inj heq.symm)
      · apply P.no_vert_on_open j i
        refine ⟨1 - t, t, by linarith, ht0', by ring, ?_⟩
        rw [← heq]
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, SimplePolygon.nextIdx]
        ring
  have hmin_vseg : ∃ e₃ > 0, ∀ i j : Fin P.n, i ≠ j → i ≠ P.nextIdx j →
      e₃ < Metric.infDist (P.verts i) (segment ℝ (P.verts j) (P.verts (P.nextIdx j))) / 2 := by
    let S := (Finset.univ : Finset (Fin P.n × Fin P.n)).filter fun p =>
      p.1 ≠ p.2 ∧ p.1 ≠ P.nextIdx p.2
    by_cases hS : S.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S
        (fun p => Metric.infDist (P.verts p.1) (segment ℝ (P.verts p.2) (P.verts (P.nextIdx p.2))) / 2) hS
      have hmem0 := (Finset.mem_filter.mp hp₀).2
      have hcompact_seg : IsCompact (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))) := by
        rw [segment_eq_image']
        exact isCompact_Icc.image (by fun_prop)
      have hclosed : IsClosed (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))) :=
        hcompact_seg.isClosed
      have hne_seg : (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))).Nonempty :=
        ⟨P.verts p₀.2, left_mem_segment _ _ _⟩
      have hpos : 0 < Metric.infDist (P.verts p₀.1) (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))) :=
        (hclosed.notMem_iff_infDist_pos hne_seg).mp (hnot_mem_noninc p₀.1 p₀.2 hmem0.1 hmem0.2)
      refine ⟨Metric.infDist (P.verts p₀.1) (segment ℝ (P.verts p₀.2) (P.verts (P.nextIdx p₀.2))) / 4,
        by linarith, fun i j hij hin => ?_⟩
      have := hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hin⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun i j hij hin => ?_⟩
      exfalso; exact hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hin⟩⟩
  obtain ⟨e₁, he₁, hlt₁⟩ := hmin_edge
  obtain ⟨e₂, he₂, hlt₂⟩ := hmin_vsep
  obtain ⟨e₃, he₃, hlt₃⟩ := hmin_vseg
  refine ⟨⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), fun i => ?_, fun i j hij => ?_,
    fun i j hij hin => ?_⟩⟩
  · have := hlt₁ i; have : min e₁ (min e₂ e₃) ≤ e₁ := min_le_left _ _; linarith
  · have := hlt₂ i j hij
    have : min e₁ (min e₂ e₃) ≤ e₂ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  · have := hlt₃ i j hij hin
    have : min e₁ (min e₂ e₃) ≤ e₃ := (min_le_right _ _).trans (min_le_right _ _)
    linarith

namespace RoundedPoly



private noncomputable def aPt {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : ℂ := P.verts i - (R.ε : ℂ) * P.dir (P.prevIdx i)

private noncomputable def bPt {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : ℂ := P.verts i + (R.ε : ℂ) * P.dir i

private noncomputable def Tseg {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : ℝ := (P.edgeLen i - 2 * R.ε) / (2 * R.ε)

private lemma Tseg_pos {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : 0 < R.Tseg i :=
  div_pos (by linarith [R.hε_edge i, R.hε_pos]) (by linarith [R.hε_pos])

private noncomputable def pieceDur {P : SimplePolygon} (R : RoundedPoly P) (k : ℕ) : ℝ :=
  if hk : k < (2 * P.n) then
    if k % 2 = 0 then 1 else R.Tseg ⟨k / 2, by omega⟩
  else 0

private lemma pieceDur_pos {P : SimplePolygon} (R : RoundedPoly P) {k : ℕ} (hk : k < (2 * P.n)) : 0 < R.pieceDur k := by
  dsimp only [pieceDur]
  rw [dite_eq_left hk]
  split_ifs
  · exact zero_lt_one
  · exact R.Tseg_pos _

private noncomputable def brk {P : SimplePolygon} (R : RoundedPoly P) (m : ℕ) : ℝ := ∑ k ∈ Finset.range m, R.pieceDur k

private lemma brk_zero {P : SimplePolygon} (R : RoundedPoly P) : R.brk 0 = 0 := by simp [brk]

private lemma brk_succ {P : SimplePolygon} (R : RoundedPoly P) (k : ℕ) : R.brk (k + 1) = R.brk k + R.pieceDur k := by
  simp [brk, Finset.sum_range_succ]

private lemma brk_lt_succ {P : SimplePolygon} (R : RoundedPoly P) {k : ℕ} (hk : k < (2 * P.n)) : R.brk k < R.brk (k + 1) := by
  rw [R.brk_succ]; linarith [R.pieceDur_pos hk]

private lemma brk_strictMono {P : SimplePolygon} (R : RoundedPoly P) {a b : ℕ} (hab : a < b) (hbM : b ≤ (2 * P.n)) : R.brk a < R.brk b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact R.brk_lt_succ (by omega)
    · exact (ih hlt (by omega)).trans (R.brk_lt_succ (by omega))

private lemma brk_mono {P : SimplePolygon} (R : RoundedPoly P) {a b : ℕ} (hab : a ≤ b) (hbM : b ≤ (2 * P.n)) : R.brk a ≤ R.brk b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (R.brk_strictMono hlt hbM).le

private noncomputable def Ttot {P : SimplePolygon} (R : RoundedPoly P) : ℝ := R.brk (2 * P.n)

private lemma Ttot_pos {P : SimplePolygon} (R : RoundedPoly P) : 0 < R.Ttot := by
  rw [Ttot, ← R.brk_zero]; exact R.brk_strictMono (by have := P.hn; omega : 0 < 2 * P.n) le_rfl

private noncomputable def bezier {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) : ℂ :=
  (((1 - u) ^ 2 : ℝ) : ℂ) * R.aPt i + ((2 * u * (1 - u) : ℝ) : ℂ) * P.verts i +
    ((u ^ 2 : ℝ) : ℂ) * R.bPt i

private noncomputable def bezier' {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) : ℂ :=
  ((2 * R.ε : ℝ) : ℂ) * (((1 - u : ℝ) : ℂ) * P.dir (P.prevIdx i) + (u : ℂ) * P.dir i)

private lemma bezier_hasDerivAt {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) :
    HasDerivAt (R.bezier i) (R.bezier' i u) u := by
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
  have h1 : HasDerivAt (fun x : ℝ => (((1 - x) ^ 2 : ℝ) : ℂ)) (((-2 * (1 - u) : ℝ) : ℂ)) u := by
    have hr : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - u)) u := by
      convert hlin.pow 2 using 1; ring
    exact hr.ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => ((2 * x * (1 - x) : ℝ) : ℂ)) (((2 - 4 * u : ℝ) : ℂ)) u := by
    have hr : HasDerivAt (fun x : ℝ => 2 * x * (1 - x)) (2 - 4 * u) u := by
      have hA : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
      convert hA.mul hlin using 1; ring
    exact hr.ofReal_comp
  have h3 : HasDerivAt (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) (((2 * u : ℝ) : ℂ)) u := by
    have hr : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      convert (hasDerivAt_id' u).pow 2 using 1; ring
    exact hr.ofReal_comp
  have hsum := ((h1.mul_const (R.aPt i)).add (h2.mul_const (P.verts i))).add (h3.mul_const (R.bPt i))
  have hfun : R.bezier i =
      (((fun y : ℝ => (((1 - y) ^ 2 : ℝ) : ℂ) * R.aPt i) +
        fun y : ℝ => ((2 * y * (1 - y) : ℝ) : ℂ) * P.verts i) +
        fun y : ℝ => ((y ^ 2 : ℝ) : ℂ) * R.bPt i) := by
    ext y; rfl
  have hder : R.bezier' i u =
      (((-2 * (1 - u) : ℝ) : ℂ) * R.aPt i + ((2 - 4 * u : ℝ) : ℂ) * P.verts i +
        ((2 * u : ℝ) : ℂ) * R.bPt i) := by
    dsimp only [bezier', aPt, bPt]; push_cast; ring
  rw [hfun, hder]
  exact hsum

private lemma bezier'_factor {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) :
    R.bezier' i u = ((2 * R.ε : ℝ) : ℂ) * P.dir (P.prevIdx i) *
      (((1 - u : ℝ) : ℂ) + (u : ℂ) * (P.dir i / P.dir (P.prevIdx i))) := by
  have hne := P.dir_ne_zero (P.prevIdx i)
  dsimp only [bezier']
  field_simp

private lemma bezier_sub_vert {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) (u : ℝ) :
    R.bezier i u - P.verts i =
      -((((1 - u) ^ 2 * R.ε : ℝ) : ℂ) * P.dir (P.prevIdx i)) +
        (((u ^ 2 * R.ε : ℝ) : ℂ) * P.dir i) := by
  dsimp only [bezier, aPt, bPt]; push_cast; ring

private lemma bezier_dist_le {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) {u : ℝ}
    (_hu0 : 0 ≤ u) (_hu1 : u ≤ 1) :
    ‖R.bezier i u - P.verts i‖ ≤ ((1 - u) ^ 2 + u ^ 2) * R.ε := by
  rw [R.bezier_sub_vert]
  have hε := R.hε_pos.le
  calc ‖-((((1 - u) ^ 2 * R.ε : ℝ) : ℂ) * P.dir (P.prevIdx i)) +
          (((u ^ 2 * R.ε : ℝ) : ℂ) * P.dir i)‖
      ≤ ‖-((((1 - u) ^ 2 * R.ε : ℝ) : ℂ) * P.dir (P.prevIdx i))‖ +
          ‖(((u ^ 2 * R.ε : ℝ) : ℂ) * P.dir i)‖ := norm_add_le _ _
    _ = (1 - u) ^ 2 * R.ε + u ^ 2 * R.ε := by
          rw [norm_neg, norm_mul, norm_mul, P.norm_dir, P.norm_dir, mul_one, mul_one,
            Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    _ = ((1 - u) ^ 2 + u ^ 2) * R.ε := by ring

private lemma bezier_inj {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) : Set.InjOn (R.bezier i) (Set.Ico 0 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hdiff : R.bezier i u₁ - R.bezier i u₂ = 0 := sub_eq_zero.mpr heq
  have hne := P.dir_ne_zero (P.prevIdx i)
  have hfac : R.bezier i u₁ - R.bezier i u₂ =
      (((u₁ - u₂) * (2 * R.ε) : ℝ) : ℂ) * P.dir (P.prevIdx i) *
        (((1 - (u₁ + u₂) / 2 : ℝ) : ℂ) +
          (((u₁ + u₂) / 2 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) := by
    have hsub : R.bezier i u₁ - R.bezier i u₂ =
        (R.bezier i u₁ - P.verts i) - (R.bezier i u₂ - P.verts i) := by ring
    rw [hsub, R.bezier_sub_vert, R.bezier_sub_vert]
    push_cast; field_simp; ring
  rw [hfac] at hdiff
  have hnorm : ‖P.dir i / P.dir (P.prevIdx i)‖ = 1 := by
    rw [norm_div, P.norm_dir, P.norm_dir, div_one]
  have hslit := convex_one_unit_mem_slitPlane hnorm (P.turnAngle_ratio_ne_neg_one i)
    (u := (u₁ + u₂) / 2) (by linarith [hu₁.1, hu₂.1]) (by linarith [hu₁.2, hu₂.2])
  have hne3 : (((1 - (u₁ + u₂) / 2 : ℝ) : ℂ) +
      (((u₁ + u₂) / 2 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) ≠ 0 := by
    intro hz; rw [hz, Complex.mem_slitPlane_iff] at hslit; simp at hslit
  rcases mul_eq_zero.mp hdiff with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hreal : (u₁ - u₂) * (2 * R.ε) = 0 := Complex.ofReal_eq_zero.mp h1
      have : u₁ - u₂ = 0 := (mul_eq_zero.mp hreal).resolve_right (by linarith [R.hε_pos])
      linarith
    · exact (hne h2).elim
  · exact (hne3 h3).elim

private lemma straight_mem_open {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < R.Tseg i) :
    R.bPt i + ((2 * R.ε * v : ℝ) : ℂ) * P.dir i ∈
      openSegment ℝ (P.verts i) (P.verts (P.nextIdx i)) := by
  let s := R.ε + 2 * R.ε * v
  have hε := R.hε_pos
  have hs_pos : 0 < s := by dsimp [s]; nlinarith
  have hv' : 2 * R.ε * v < P.edgeLen i - 2 * R.ε := by
    have := (lt_div_iff₀ (show 0 < 2 * R.ε by linarith)).mp hv1
    linarith
  have hs_lt : s < P.edgeLen i := by dsimp [s]; linarith
  have hLpos := P.edgeLen_pos i
  let α := s / P.edgeLen i
  refine ⟨1 - α, α, sub_pos.mpr ((div_lt_one hLpos).mpr hs_lt), div_pos hs_pos hLpos, by ring, ?_⟩
  have hLne : (P.edgeLen i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
  have hcomb : (1 - α : ℝ) • P.verts i + α • P.verts (P.nextIdx i) =
      P.verts i + (α : ℂ) * (P.verts (P.nextIdx i) - P.verts i) := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hcomb, P.edge_eq_len_mul_dir i]
  dsimp only [α, s, bPt]
  rw [Complex.ofReal_div]
  rw [show ((R.ε + 2 * R.ε * v : ℝ) : ℂ) / (P.edgeLen i : ℂ) * ((P.edgeLen i : ℂ) * P.dir i) =
      ((R.ε + 2 * R.ε * v : ℝ) : ℂ) * P.dir i by field_simp]
  push_cast; ring

private lemma corner_ne_straight {P : SimplePolygon} (R : RoundedPoly P) (i j : Fin P.n) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v < R.Tseg j) :
    R.bezier i u ≠ R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j := by
  intro hcs
  have hε := R.hε_pos
  by_cases hij : i = j
  · subst hij
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · have hleft : R.bezier i 0 - P.verts i = -((R.ε : ℂ) * P.dir (P.prevIdx i)) := by
        rw [R.bezier_sub_vert]; simp
      have hright : R.bPt i + ((2 * R.ε * v : ℝ) : ℂ) * P.dir i - P.verts i =
          ((R.ε + 2 * R.ε * v : ℝ) : ℂ) * P.dir i := by dsimp [bPt]; push_cast; ring
      have hsub : -((R.ε : ℂ) * P.dir (P.prevIdx i)) = ((R.ε + 2 * R.ε * v : ℝ) : ℂ) * P.dir i := by
        rw [← hleft, ← hright, hcs]
      have hnorm := congr_arg norm hsub
      rw [norm_neg, norm_mul, norm_mul, P.norm_dir, P.norm_dir, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε.le,
        Real.norm_of_nonneg (by nlinarith)] at hnorm
      have hv0' : v = 0 := by nlinarith
      rw [hv0'] at hsub
      have hεne : (R.ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      have hdir : P.dir i = -P.dir (P.prevIdx i) :=
        mul_left_cancel₀ hεne (by simpa using hsub.symm)
      exact P.dir_ne_neg_prev i hdir
    · have hlt : ‖R.bezier i u - P.verts i‖ < R.ε := by
        have h1 := R.bezier_dist_le i hu0 hu1.le
        have h2 : (1 - u) ^ 2 + u ^ 2 < 1 := by nlinarith
        nlinarith
      have hge : R.ε ≤ ‖R.bPt i + ((2 * R.ε * v : ℝ) : ℂ) * P.dir i - P.verts i‖ := by
        have h : R.bPt i + ((2 * R.ε * v : ℝ) : ℂ) * P.dir i - P.verts i =
            ((R.ε + 2 * R.ε * v : ℝ) : ℂ) * P.dir i := by dsimp [bPt]; push_cast; ring
        rw [h, norm_mul, P.norm_dir, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by nlinarith)]
        nlinarith
      rw [hcs] at hlt; linarith
  · by_cases hin : i = P.nextIdx j
    · subst hin
      have hle : ‖R.bezier (P.nextIdx j) u - P.verts (P.nextIdx j)‖ ≤ R.ε := by
        have h1 := R.bezier_dist_le (P.nextIdx j) hu0 hu1.le
        have h2 : (1 - u) ^ 2 + u ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hgt : R.ε < ‖R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j - P.verts (P.nextIdx j)‖ := by
        have hrem : 2 * R.ε * v < P.edgeLen j - 2 * R.ε := by
          have := (lt_div_iff₀ (show 0 < 2 * R.ε by linarith)).mp hv1; linarith
        have h : R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j - P.verts (P.nextIdx j) =
            -((P.edgeLen j - R.ε - 2 * R.ε * v : ℝ) : ℂ) * P.dir j := by
          dsimp [bPt]; have hedge := P.edge_eq_len_mul_dir j; push_cast; linear_combination -hedge
        rw [h, norm_mul, norm_neg, P.norm_dir, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      rw [hcs] at hle; linarith
    · have hmem : R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j ∈
          segment ℝ (P.verts j) (P.verts (P.nextIdx j)) :=
        openSegment_subset_segment _ _ _ (R.straight_mem_open j hv0 hv1)
      have hdist_gt : 2 * R.ε < dist (P.verts i) (R.bPt j + ((2 * R.ε * v : ℝ) : ℂ) * P.dir j) :=
        lt_of_lt_of_le (R.hε_vseg i j hij hin) (Metric.infDist_le_dist_of_mem hmem)
      have hdist_le : dist (P.verts i) (R.bezier i u) ≤ R.ε := by
        rw [dist_comm, dist_eq_norm]
        have h1 := R.bezier_dist_le i hu0 hu1.le
        have h2 : (1 - u) ^ 2 + u ^ 2 ≤ 1 := by nlinarith
        nlinarith
      rw [hcs] at hdist_le; linarith

private noncomputable def gPiece {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) (t : ℝ) : ℂ :=
  let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
  if k.1 % 2 = 0 then R.bezier i (t - R.brk k.1)
  else R.bPt i + ((2 * R.ε * (t - R.brk k.1) : ℝ) : ℂ) * P.dir i

private noncomputable def gPiece' {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) (t : ℝ) : ℂ :=
  let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
  if k.1 % 2 = 0 then R.bezier' i (t - R.brk k.1)
  else ((2 * R.ε : ℝ) : ℂ) * P.dir i

private lemma gPiece_hasDerivAt {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) (t : ℝ) :
    HasDerivAt (R.gPiece k) (R.gPiece' k t) t := by
  show HasDerivAt (fun x => R.gPiece k x) (R.gPiece' k t) t
  dsimp only [gPiece, gPiece']
  split_ifs
  · simpa [Function.comp_def] using (R.bezier_hasDerivAt _ (t - R.brk k.1)).scomp t
      ((hasDerivAt_id' t).sub_const (R.brk k.1))
  · have hr : HasDerivAt (fun x : ℝ => 2 * R.ε * (x - R.brk k.1)) (2 * R.ε) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - R.brk k.1) 1 t :=
        (hasDerivAt_id' t).sub_const (R.brk k.1)
      simpa using hsub.const_mul (2 * R.ε)
    let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
    simpa [Function.comp_def] using (hr.ofReal_comp.mul_const (P.dir i)).const_add (R.bPt i)

private lemma gPiece_end {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) :
    let kNext : Fin (2 * P.n) := ⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩
    R.gPiece k (R.brk (k.1 + 1)) = R.gPiece kNext (R.brk kNext.1) ∧
    R.gPiece' k (R.brk (k.1 + 1)) = R.gPiece' kNext (R.brk kNext.1) := by
  have hck_dur : R.brk (k.1 + 1) - R.brk k.1 = R.pieceDur k.1 := by rw [R.brk_succ]; ring
  let kNext : Fin (2 * P.n) := ⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩
  by_cases heven : k.1 % 2 = 0
  · have hlt : k.1 + 1 < (2 * P.n) := by have := k.2; omega
    have hdur : R.brk (k.1 + 1) - R.brk k.1 = 1 := by
      rw [hck_dur]; simp [pieceDur, k.2, heven]
    have hmod : (k.1 + 1) % (2 * P.n) = k.1 + 1 := Nat.mod_eq_of_lt hlt
    have hodd : ((k.1 + 1) % (2 * P.n)) % 2 ≠ 0 := by rw [hmod]; omega
    have hdiv : ((k.1 + 1) % (2 * P.n)) / 2 = k.1 / 2 := by rw [hmod]; omega
    have hi_eq : (⟨((k.1 + 1) % (2 * P.n)) / 2, by have := kNext.2; omega⟩ : Fin P.n) =
        ⟨k.1 / 2, by have := k.2; omega⟩ := Fin.ext hdiv
    simp only [gPiece, gPiece', heven, hodd, ↓reduceIte, hdur, sub_self, hi_eq]
    constructor
    · simp [bezier]
    · simp [bezier']
  · let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
    have hdur : R.brk (k.1 + 1) - R.brk k.1 = R.Tseg i := by
      rw [hck_dur]; simp [pieceDur, k.2, heven, i]
    have heven_next : ((k.1 + 1) % (2 * P.n)) % 2 = 0 := by
      have hk2 := k.2
      by_cases hlt : k.1 + 1 < 2 * P.n
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have h1 : k.1 + 1 = 2 * P.n := by omega
        rw [h1, Nat.mod_self]
    have hi_next : (⟨((k.1 + 1) % (2 * P.n)) / 2, by
        have := Nat.mod_lt (k.1 + 1) (by have := P.hn; omega : 0 < 2 * P.n); omega⟩ : Fin P.n) =
        P.nextIdx i := by
      ext
      dsimp only [SimplePolygon.nextIdx, i]; have hk2 := k.2
      by_cases hlt : k.1 + 1 < 2 * P.n
      · rw [Nat.mod_eq_of_lt hlt]
        have h1 : k.1 / 2 + 1 < P.n := by omega
        rw [Nat.mod_eq_of_lt h1]; omega
      · have h1 : k.1 + 1 = 2 * P.n := by omega
        have h2 : k.1 / 2 + 1 = P.n := by omega
        rw [h1, Nat.mod_self, h2, Nat.mod_self]
    simp only [gPiece, gPiece', heven, heven_next, ↓reduceIte, hdur, sub_self, hi_next]
    constructor
    · simp only [bezier, sub_zero, one_pow, mul_zero, zero_mul, zero_pow two_ne_zero,
        Complex.ofReal_one, Complex.ofReal_zero, one_mul, add_zero]
      dsimp only [aPt, bPt, Tseg]
      rw [P.prev_next]
      have h2ε : 2 * R.ε ≠ 0 := by linarith [R.hε_pos]
      have hmul : 2 * R.ε * ((P.edgeLen i - 2 * R.ε) / (2 * R.ε)) = P.edgeLen i - 2 * R.ε :=
        mul_div_cancel₀ _ h2ε
      rw [hmul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hedge := P.edge_eq_len_mul_dir i
      linear_combination -hedge
    · simp only [bezier', sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul,
        add_zero, P.prev_next]
      rfl

private noncomputable def wrap {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : ℝ := t - (⌊t / R.Ttot⌋ : ℤ) * R.Ttot

private lemma wrap_mem {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.wrap t ∈ Set.Ico 0 R.Ttot := by
  have hT := R.Ttot_pos
  have h1 : (⌊t / R.Ttot⌋ : ℝ) * R.Ttot ≤ t := (le_div_iff₀ hT).mp (Int.floor_le _)
  have h2 : t < ((⌊t / R.Ttot⌋ : ℝ) + 1) * R.Ttot := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  exact ⟨by dsimp [wrap]; linarith, by dsimp [wrap]; linarith⟩

private lemma wrap_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.wrap (t + R.Ttot) = R.wrap t := by
  dsimp only [wrap]
  rw [add_div, div_self R.Ttot_pos.ne', Int.floor_add_one]
  push_cast; ring

private lemma wrap_self {P : SimplePolygon} (R : RoundedPoly P) {s : ℝ} (hs : s ∈ Set.Ico 0 R.Ttot) : R.wrap s = s := by
  have hfl : ⌊s / R.Ttot⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg hs.1 R.Ttot_pos.le, (div_lt_one R.Ttot_pos).mpr hs.2⟩
  simp [wrap, hfl]

private lemma find_piece {P : SimplePolygon} (R : RoundedPoly P) {s : ℝ} (hs : s ∈ Set.Ico 0 R.Ttot) :
    ∃ k : Fin (2 * P.n), R.brk k.1 ≤ s ∧ s < R.brk (k.1 + 1) := by
  have hex : ∃ m ≤ (2 * P.n), s < R.brk m := ⟨(2 * P.n), le_rfl, hs.2⟩
  let m := Nat.find hex
  have hm : m ≤ (2 * P.n) ∧ s < R.brk m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    rw [hm0, R.brk_zero] at hm; linarith [hs.1]
  have hprev : ¬(m - 1 ≤ (2 * P.n) ∧ s < R.brk (m - 1)) := Nat.find_min hex (by omega)
  have hge : R.brk (m - 1) ≤ s := by
    by_contra hlt; push Not at hlt; exact hprev ⟨by omega, hlt⟩
  refine ⟨⟨m - 1, by omega⟩, hge, ?_⟩
  simpa [show m - 1 + 1 = m by omega] using hm.2

private lemma piece_uniq {P : SimplePolygon} (R : RoundedPoly P) {k₁ k₂ : Fin (2 * P.n)} {s : ℝ}
    (h1l : R.brk k₁.1 ≤ s) (h1r : s < R.brk (k₁.1 + 1))
    (h2l : R.brk k₂.1 ≤ s) (h2r : s < R.brk (k₂.1 + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := R.brk_mono (show k₁.1 + 1 ≤ k₂.1 by omega) k₂.2.le; linarith
  · have := R.brk_mono (show k₂.1 + 1 ≤ k₁.1 by omega) k₁.2.le; linarith

private noncomputable def idxOf {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : Fin (2 * P.n) :=
  Classical.choose (R.find_piece (R.wrap_mem t))

private lemma idxOf_spec {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) :
    R.brk (R.idxOf t).1 ≤ R.wrap t ∧ R.wrap t < R.brk ((R.idxOf t).1 + 1) :=
  Classical.choose_spec (R.find_piece (R.wrap_mem t))

private lemma idxOf_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.idxOf (t + R.Ttot) = R.idxOf t := by
  simp only [idxOf, R.wrap_per]

private lemma idxOf_eq_of_mem {P : SimplePolygon} (R : RoundedPoly P) {k : Fin (2 * P.n)} {t : ℝ}
    (htl : R.brk k.1 ≤ t) (htr : t < R.brk (k.1 + 1)) :
    R.idxOf t = k ∧ R.wrap t = t := by
  have ht_mem : t ∈ Set.Ico 0 R.Ttot :=
    ⟨(R.brk_zero ▸ R.brk_mono (Nat.zero_le k.1) k.2.le).trans htl,
     htr.trans_le (R.brk_mono (Nat.succ_le_of_lt k.2) le_rfl)⟩
  have hw := R.wrap_self ht_mem
  have hsp := R.idxOf_spec t
  rw [hw] at hsp
  exact ⟨R.piece_uniq hsp.1 hsp.2 htl htr, hw⟩

private noncomputable def gam {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : ℂ := R.gPiece (R.idxOf t) (R.wrap t)

private noncomputable def gam' {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : ℂ := R.gPiece' (R.idxOf t) (R.wrap t)

private lemma gam_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.gam (t + R.Ttot) = R.gam t := by
  simp [gam, R.idxOf_per, R.wrap_per]

private lemma gam'_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.gam' (t + R.Ttot) = R.gam' t := by
  simp [gam', R.idxOf_per, R.wrap_per]

private lemma gam_wrap {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.gam (R.wrap t) = R.gam t := by
  simp [gam, idxOf, R.wrap_self (R.wrap_mem t)]

private lemma gam_eq_piece {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) {t : ℝ} (ht : t ∈ Set.Icc (R.brk k.1) (R.brk (k.1 + 1))) :
    R.gam t = R.gPiece k t := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem ht.1 hlt
    simp [gam, hi, hw]
  · have hend := (R.gPiece_end k).1
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.2) with hkM | hklt
    · have hkM' : k.1 + 1 = (2 * P.n) := hkM
      have hw : R.wrap (R.brk (k.1 + 1)) = 0 := by
        rw [hkM', ← Ttot]
        have := R.wrap_per 0
        rw [zero_add, R.wrap_self ⟨le_rfl, R.Ttot_pos⟩] at this; exact this
      have hsp := R.idxOf_spec (R.brk (k.1 + 1))
      rw [hw] at hsp
      have hidx : R.idxOf (R.brk (k.1 + 1)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ :=
        R.piece_uniq hsp.1 hsp.2 (R.brk_zero ▸ le_rfl) (R.brk_zero ▸ R.brk_lt_succ (by have := P.hn; omega : 0 < 2 * P.n))
      have hmod : (⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩ : Fin (2 * P.n)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ := by
        ext; simp [hkM']
      rw [hmod] at hend
      dsimp only [gam]; rw [hidx, hw, ← R.brk_zero, ← hend]
    · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem (k := ⟨k.1 + 1, hklt⟩) le_rfl (R.brk_lt_succ hklt)
      have hmod : (⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩ : Fin (2 * P.n)) = ⟨k.1 + 1, hklt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hklt)
      rw [hmod] at hend
      dsimp only [gam]; rw [hi, hw, ← hend]

private lemma gam'_eq_piece {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) {t : ℝ} (ht : t ∈ Set.Icc (R.brk k.1) (R.brk (k.1 + 1))) :
    R.gam' t = R.gPiece' k t := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem ht.1 hlt
    simp [gam', hi, hw]
  · have hend := (R.gPiece_end k).2
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.2) with hkM | hklt
    · have hkM' : k.1 + 1 = (2 * P.n) := hkM
      have hw : R.wrap (R.brk (k.1 + 1)) = 0 := by
        rw [hkM', ← Ttot]
        have := R.wrap_per 0
        rw [zero_add, R.wrap_self ⟨le_rfl, R.Ttot_pos⟩] at this; exact this
      have hsp := R.idxOf_spec (R.brk (k.1 + 1))
      rw [hw] at hsp
      have hidx : R.idxOf (R.brk (k.1 + 1)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ :=
        R.piece_uniq hsp.1 hsp.2 (R.brk_zero ▸ le_rfl) (R.brk_zero ▸ R.brk_lt_succ (by have := P.hn; omega : 0 < 2 * P.n))
      have hmod : (⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩ : Fin (2 * P.n)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ := by
        ext; simp [hkM']
      rw [hmod] at hend
      dsimp only [gam']; rw [hidx, hw, ← R.brk_zero, ← hend]
    · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem (k := ⟨k.1 + 1, hklt⟩) le_rfl (R.brk_lt_succ hklt)
      have hmod : (⟨(k.1 + 1) % (2 * P.n), Nat.mod_lt _ (by have := P.hn; omega : 0 < 2 * P.n)⟩ : Fin (2 * P.n)) = ⟨k.1 + 1, hklt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hklt)
      rw [hmod] at hend
      dsimp only [gam']; rw [hi, hw, ← hend]

private lemma gam_hasDerivAt {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : HasDerivAt R.gam (R.gam' t) t :=
  hasDerivAt_of_periodic_piecewise (by have := P.hn; omega : 0 < 2 * P.n) R.Ttot_pos R.brk R.brk_zero rfl
    (fun _ hk => R.brk_lt_succ hk) R.gam R.gam' R.gam_per R.gam'_per R.gPiece R.gPiece'
    R.gPiece_hasDerivAt (fun k _ ht => R.gam_eq_piece k ht) (fun k _ ht => R.gam'_eq_piece k ht) t

private lemma gam'_continuous {P : SimplePolygon} (R : RoundedPoly P) : Continuous R.gam' := by
  have hre : Continuous (fun t => (R.gam' t).re) :=
    continuous_of_quasiperiodic_piecewise (by have := P.hn; omega : 0 < 2 * P.n) R.Ttot_pos R.brk R.brk_zero rfl
      (fun _ hk => R.brk_lt_succ hk)
      (fun t => (R.gam' t).re) (fun t => by rw [R.gam'_per, add_zero])
      (fun k t => (R.gPiece' k t).re)
      (fun k => by dsimp only [gPiece', bezier']; split_ifs <;> fun_prop)
      (fun k t ht => by rw [R.gam'_eq_piece k ht])
  have him : Continuous (fun t => (R.gam' t).im) :=
    continuous_of_quasiperiodic_piecewise (by have := P.hn; omega : 0 < 2 * P.n) R.Ttot_pos R.brk R.brk_zero rfl
      (fun _ hk => R.brk_lt_succ hk)
      (fun t => (R.gam' t).im) (fun t => by rw [R.gam'_per, add_zero])
      (fun k t => (R.gPiece' k t).im)
      (fun k => by dsimp only [gPiece', bezier']; split_ifs <;> fun_prop)
      (fun k t ht => by rw [R.gam'_eq_piece k ht])
  rw [show R.gam' = fun t => ((R.gam' t).re : ℂ) + ((R.gam' t).im : ℂ) * Complex.I by
    ext t; simp]
  fun_prop

private lemma gam'_ne_zero {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.gam' t ≠ 0 := by
  have hspec := R.idxOf_spec t
  dsimp only [gam', gPiece']
  split_ifs with heven
  · let i : Fin P.n := ⟨(R.idxOf t).1 / 2, by have := (R.idxOf t).2; omega⟩
    have hu0 : 0 ≤ R.wrap t - R.brk (R.idxOf t).1 := sub_nonneg.mpr hspec.1
    have hdur : R.brk ((R.idxOf t).1 + 1) - R.brk (R.idxOf t).1 = 1 := by
      rw [R.brk_succ]; simp [pieceDur, (R.idxOf t).2, heven]
    have hu1 : R.wrap t - R.brk (R.idxOf t).1 ≤ 1 := by linarith [hspec.2]
    rw [R.bezier'_factor]
    refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [R.hε_pos]))
      (P.dir_ne_zero _)) ?_
    have hnorm : ‖P.dir i / P.dir (P.prevIdx i)‖ = 1 := by
      rw [norm_div, P.norm_dir, P.norm_dir, div_one]
    have hslit := convex_one_unit_mem_slitPlane hnorm (P.turnAngle_ratio_ne_neg_one i)
      (u := R.wrap t - R.brk (R.idxOf t).1) hu0 hu1
    intro hzero; rw [hzero, Complex.mem_slitPlane_iff] at hslit; simp at hslit
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [R.hε_pos])) (P.dir_ne_zero _)

private lemma gam_injOn {P : SimplePolygon} (R : RoundedPoly P) : Set.InjOn R.gam (Set.Ico 0 R.Ttot) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hw1 := R.wrap_self hs₁
  have hw2 := R.wrap_self hs₂
  let k₁ := R.idxOf s₁
  let k₂ := R.idxOf s₂
  have hsp1 : R.brk k₁.1 ≤ s₁ ∧ s₁ < R.brk (k₁.1 + 1) := by
    have := R.idxOf_spec s₁; rwa [hw1] at this
  have hsp2 : R.brk k₂.1 ≤ s₂ ∧ s₂ < R.brk (k₂.1 + 1) := by
    have := R.idxOf_spec s₂; rwa [hw2] at this
  have heq' : R.gPiece k₁ s₁ = R.gPiece k₂ s₂ := by
    simpa only [gam, k₁, k₂, hw1, hw2] using heq
  let i₁ : Fin P.n := ⟨k₁.1 / 2, by have := k₁.2; omega⟩
  let i₂ : Fin P.n := ⟨k₂.1 / 2, by have := k₂.2; omega⟩
  let u₁ := s₁ - R.brk k₁.1
  let u₂ := s₂ - R.brk k₂.1
  have hu1_ge : 0 ≤ u₁ := sub_nonneg.mpr hsp1.1
  have hu2_ge : 0 ≤ u₂ := sub_nonneg.mpr hsp2.1
  dsimp only [gPiece] at heq'
  by_cases h1e : k₁.1 % 2 = 0 <;> by_cases h2e : k₂.1 % 2 = 0
  · rw [ite_eq_left h1e, ite_eq_left h2e] at heq'
    have hu1_lt : u₁ < 1 := by
      have hdur : R.brk (k₁.1 + 1) - R.brk k₁.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k₁.2, h1e]
      dsimp [u₁]; linarith [hsp1.2]
    have hu2_lt : u₂ < 1 := by
      have hdur : R.brk (k₂.1 + 1) - R.brk k₂.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k₂.2, h2e]
      dsimp [u₂]; linarith [hsp2.2]
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hsep := R.hε_vsep i₁ i₂ hne
      have h1 : ‖R.bezier i₁ u₁ - P.verts i₁‖ ≤ R.ε := by
        have := R.bezier_dist_le i₁ hu1_ge hu1_lt.le
        have : (1 - u₁) ^ 2 + u₁ ^ 2 ≤ 1 := by nlinarith
        nlinarith [R.hε_pos]
      have h2 : ‖R.bezier i₂ u₂ - P.verts i₂‖ ≤ R.ε := by
        have := R.bezier_dist_le i₂ hu2_ge hu2_lt.le
        have : (1 - u₂) ^ 2 + u₂ ^ 2 ≤ 1 := by nlinarith
        nlinarith [R.hε_pos]
      have htri : ‖P.verts i₁ - P.verts i₂‖ ≤
          ‖R.bezier i₁ u₁ - P.verts i₁‖ + ‖R.bezier i₂ u₂ - P.verts i₂‖ := by
        have heq'' : P.verts i₁ - P.verts i₂ =
            -(R.bezier i₁ u₁ - P.verts i₁) + (R.bezier i₂ u₂ - P.verts i₂) := by
          linear_combination heq'
        rw [heq'']
        calc ‖-(R.bezier i₁ u₁ - P.verts i₁) + (R.bezier i₂ u₂ - P.verts i₂)‖
            ≤ ‖-(R.bezier i₁ u₁ - P.verts i₁)‖ + ‖R.bezier i₂ u₂ - P.verts i₂‖ := norm_add_le _ _
          _ = ‖R.bezier i₁ u₁ - P.verts i₁‖ + ‖R.bezier i₂ u₂ - P.verts i₂‖ := by rw [norm_neg]
      linarith [R.hε_pos]
    have hk_eq : k₁ = k₂ := by
      ext; have hval := congr_arg Fin.val hi_eq; dsimp [i₁, i₂] at hval; omega
    have hu_eq : u₁ = u₂ := by
      apply R.bezier_inj i₁ ⟨hu1_ge, hu1_lt⟩ ⟨hu2_ge, hu2_lt⟩
      rw [heq', hi_eq]
    dsimp only [u₁, u₂] at hu_eq; rw [hk_eq] at hu_eq; linarith
  · rw [ite_eq_left h1e, ite_eq_right h2e] at heq'
    have hu1_lt : u₁ < 1 := by
      have hdur : R.brk (k₁.1 + 1) - R.brk k₁.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k₁.2, h1e]
      dsimp [u₁]; linarith [hsp1.2]
    have hu2_lt : u₂ < R.Tseg i₂ := by
      have hdur : R.brk (k₂.1 + 1) - R.brk k₂.1 = R.Tseg i₂ := by
        rw [R.brk_succ]; simp [pieceDur, k₂.2, h2e, i₂]
      dsimp [u₂]; linarith [hsp2.2]
    exact (R.corner_ne_straight i₁ i₂ hu1_ge hu1_lt hu2_ge hu2_lt heq').elim
  · rw [ite_eq_right h1e, ite_eq_left h2e] at heq'
    have hu1_lt : u₁ < R.Tseg i₁ := by
      have hdur : R.brk (k₁.1 + 1) - R.brk k₁.1 = R.Tseg i₁ := by
        rw [R.brk_succ]; simp [pieceDur, k₁.2, h1e, i₁]
      dsimp [u₁]; linarith [hsp1.2]
    have hu2_lt : u₂ < 1 := by
      have hdur : R.brk (k₂.1 + 1) - R.brk k₂.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k₂.2, h2e]
      dsimp [u₂]; linarith [hsp2.2]
    exact (R.corner_ne_straight i₂ i₁ hu2_ge hu2_lt hu1_ge hu1_lt heq'.symm).elim
  · rw [ite_eq_right h1e, ite_eq_right h2e] at heq'
    have hu1_lt : u₁ < R.Tseg i₁ := by
      have hdur : R.brk (k₁.1 + 1) - R.brk k₁.1 = R.Tseg i₁ := by
        rw [R.brk_succ]; simp [pieceDur, k₁.2, h1e, i₁]
      dsimp [u₁]; linarith [hsp1.2]
    have hu2_lt : u₂ < R.Tseg i₂ := by
      have hdur : R.brk (k₂.1 + 1) - R.brk k₂.1 = R.Tseg i₂ := by
        rw [R.brk_succ]; simp [pieceDur, k₂.2, h2e, i₂]
      dsimp [u₂]; linarith [hsp2.2]
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hm1 := R.straight_mem_open i₁ hu1_ge hu1_lt
      have hm2 := R.straight_mem_open i₂ hu2_ge hu2_lt
      rw [← heq'] at hm2
      exact Set.disjoint_left.mp (P.disj_open i₁ i₂ hne) hm1 hm2
    have hk_eq : k₁ = k₂ := by
      ext; have hval := congr_arg Fin.val hi_eq; dsimp [i₁, i₂] at hval; omega
    have hu_eq : u₁ = u₂ := by
      change R.bPt i₁ + ((2 * R.ε * u₁ : ℝ) : ℂ) * P.dir i₁ =
          R.bPt i₂ + ((2 * R.ε * u₂ : ℝ) : ℂ) * P.dir i₂ at heq'
      rw [hi_eq] at heq'
      have hmul : ((2 * R.ε * u₁ : ℝ) : ℂ) * P.dir i₂ = ((2 * R.ε * u₂ : ℝ) : ℂ) * P.dir i₂ :=
        add_left_cancel heq'
      have hreal : (2 * R.ε * u₁ : ℝ) = (2 * R.ε * u₂ : ℝ) :=
        Complex.ofReal_injective (mul_right_cancel₀ (P.dir_ne_zero i₂) hmul)
      nlinarith [R.hε_pos]
    dsimp only [u₁, u₂] at hu_eq; rw [hk_eq] at hu_eq; linarith

private noncomputable def phiStart {P : SimplePolygon} (_R : RoundedPoly P) (j : ℕ) : ℝ :=
  Complex.arg (P.dir (P.prevIdx ⟨0, by have := P.hn; omega⟩)) +
    ∑ m ∈ Finset.range j, if hm : m < P.n then P.turnAngle ⟨m, hm⟩ else 0

private lemma phiStart_succ {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) :
    R.phiStart (i.1 + 1) = R.phiStart i.1 + P.turnAngle i := by
  dsimp only [phiStart]
  rw [Finset.sum_range_succ, dite_eq_left i.2]
  ring

private lemma phiStart_end {P : SimplePolygon} (R : RoundedPoly P) : R.phiStart P.n = R.phiStart 0 + P.turningSum := by
  dsimp only [phiStart, SimplePolygon.turningSum]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => if hi : i < P.n then P.turnAngle ⟨i, hi⟩ else 0) P.n]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

private lemma phiStart_angle {P : SimplePolygon} (R : RoundedPoly P) (i : Fin P.n) :
    ((R.phiStart i.1 : ℝ) : Real.Angle) = (Complex.arg (P.dir (P.prevIdx i)) : Real.Angle) := by
  rcases i with ⟨j, hj⟩
  induction j with
  | zero => simp [phiStart]
  | succ j ih =>
    have hprev_eq : P.prevIdx ⟨j + 1, hj⟩ = ⟨j, by omega⟩ := by
      ext
      dsimp [SimplePolygon.prevIdx]
      have : j + 1 + P.n - 1 = j + P.n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [R.phiStart_succ ⟨j, by omega⟩, Real.Angle.coe_add, ih (by omega), hprev_eq]
    dsimp only [SimplePolygon.turnAngle]
    rw [Complex.arg_div_coe_angle (P.dir_ne_zero _) (P.dir_ne_zero _)]
    abel

private lemma turningSum_angle_zero {P : SimplePolygon} (R : RoundedPoly P) : ((P.turningSum : ℝ) : Real.Angle) = 0 := by
  have hNpos : 0 < P.n := by have := P.hn; omega
  have h1 := R.phiStart_end
  have h2 : ((R.phiStart P.n : ℝ) : Real.Angle) = ((R.phiStart 0 : ℝ) : Real.Angle) := by
    have hprev0 : P.prevIdx ⟨0, hNpos⟩ = ⟨P.n - 1, by omega⟩ := by
      ext; dsimp [SimplePolygon.prevIdx]
      have : 0 + P.n - 1 = P.n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hpn : R.phiStart P.n = R.phiStart (P.n - 1) + P.turnAngle ⟨P.n - 1, by omega⟩ := by
      have := R.phiStart_succ ⟨P.n - 1, by omega⟩
      simpa [show P.n - 1 + 1 = P.n by omega] using this
    rw [hpn, Real.Angle.coe_add, R.phiStart_angle ⟨P.n - 1, by omega⟩]
    dsimp only [SimplePolygon.turnAngle]
    rw [Complex.arg_div_coe_angle (P.dir_ne_zero _) (P.dir_ne_zero _)]
    have h0 : ((R.phiStart 0 : ℝ) : Real.Angle) =
        (Complex.arg (P.dir ⟨P.n - 1, by omega⟩) : Real.Angle) := by
      simp [phiStart, hprev0]
    rw [h0]; abel
  rw [h1, Real.Angle.coe_add] at h2
  exact add_left_cancel (h2.trans (add_zero _).symm)

private noncomputable def hTheta {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) (t : ℝ) : ℝ :=
  let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
  if k.1 % 2 = 0 then
    R.phiStart i.1 + Complex.arg (((1 - (t - R.brk k.1) : ℝ) : ℂ) +
      ((t - R.brk k.1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i)))
  else R.phiStart (i.1 + 1)

private noncomputable def Theta {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : ℝ :=
  (⌊t / R.Ttot⌋ : ℤ) * P.turningSum + R.hTheta (R.idxOf t) (R.wrap t)

private lemma Theta_per {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) : R.Theta (t + R.Ttot) = R.Theta t + P.turningSum := by
  dsimp only [Theta]
  rw [R.idxOf_per, R.wrap_per, add_div, div_self R.Ttot_pos.ne', Int.floor_add_one]
  push_cast; ring

private lemma hTheta_end {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) :
    R.hTheta k (R.brk (k.1 + 1)) =
      if hklt : k.1 + 1 < (2 * P.n) then R.hTheta ⟨k.1 + 1, hklt⟩ (R.brk (k.1 + 1))
      else R.hTheta ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ 0 + P.turningSum := by
  have hck_dur : R.brk (k.1 + 1) - R.brk k.1 = R.pieceDur k.1 := by rw [R.brk_succ]; ring
  by_cases heven : k.1 % 2 = 0
  · have hklt : k.1 + 1 < (2 * P.n) := by have := k.2; omega
    have hdur : R.brk (k.1 + 1) - R.brk k.1 = 1 := by rw [hck_dur]; simp [pieceDur, k.2, heven]
    have hodd : (k.1 + 1) % 2 ≠ 0 := by omega
    have hdiv : (k.1 + 1) / 2 = k.1 / 2 := by omega
    rw [dite_eq_left hklt]
    dsimp only [hTheta]
    rw [ite_eq_left heven, ite_eq_right hodd, hdur]
    simp only [sub_self, Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
    rw [hdiv, R.phiStart_succ ⟨k.1 / 2, by have := k.2; omega⟩]
    rfl
  · dsimp only [hTheta]
    rw [ite_eq_right heven]
    by_cases hklt : k.1 + 1 < (2 * P.n)
    · rw [dite_eq_left hklt]
      have heven_next : (k.1 + 1) % 2 = 0 := by omega
      have hdiv : (k.1 + 1) / 2 = k.1 / 2 + 1 := by omega
      rw [ite_eq_left heven_next, sub_self]
      simp only [sub_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.arg_one, hdiv]
    · rw [dite_eq_right hklt]
      have hdiv_end : k.1 / 2 + 1 = P.n := by have := k.2; omega
      rw [ite_eq_left (by norm_num : 0 % 2 = 0), R.brk_zero, sub_zero]
      simp only [sub_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.arg_one, Nat.zero_div, hdiv_end, R.phiStart_end]

private lemma Theta_eq_piece {P : SimplePolygon} (R : RoundedPoly P) (k : Fin (2 * P.n)) {t : ℝ}
    (ht : t ∈ Set.Icc (R.brk k.1) (R.brk (k.1 + 1))) :
    R.Theta t = R.hTheta k t := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem ht.1 hlt
    have ht_mem : t ∈ Set.Ico 0 R.Ttot :=
      ⟨(R.brk_zero ▸ R.brk_mono (Nat.zero_le k.1) k.2.le).trans ht.1,
       hlt.trans_le (R.brk_mono (Nat.succ_le_of_lt k.2) le_rfl)⟩
    have hfl : ⌊t / R.Ttot⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg ht_mem.1 R.Ttot_pos.le, (div_lt_one R.Ttot_pos).mpr ht_mem.2⟩
    simp [Theta, hfl, hi, hw]
  · have hend := R.hTheta_end k
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.2) with hkM | hklt
    · have hkM' : k.1 + 1 = (2 * P.n) := hkM
      have hnot : ¬(k.1 + 1 < (2 * P.n)) := by omega
      rw [dite_eq_right hnot] at hend
      have hfl : ⌊R.brk (k.1 + 1) / R.Ttot⌋ = 1 := by
        rw [hkM', ← Ttot, div_self R.Ttot_pos.ne', Int.floor_one]
      have hw : R.wrap (R.brk (k.1 + 1)) = 0 := by
        rw [hkM', ← Ttot]
        have := R.wrap_per 0
        rw [zero_add, R.wrap_self ⟨le_rfl, R.Ttot_pos⟩] at this; exact this
      have hsp := R.idxOf_spec (R.brk (k.1 + 1))
      rw [hw] at hsp
      have hidx : R.idxOf (R.brk (k.1 + 1)) = ⟨0, (by have := P.hn; omega : 0 < 2 * P.n)⟩ :=
        R.piece_uniq hsp.1 hsp.2 (R.brk_zero ▸ le_rfl) (R.brk_zero ▸ R.brk_lt_succ (by have := P.hn; omega : 0 < 2 * P.n))
      dsimp only [Theta]; rw [hfl, hidx, hw]; push_cast; linarith
    · rw [dite_eq_left hklt] at hend
      obtain ⟨hi, hw⟩ := R.idxOf_eq_of_mem (k := ⟨k.1 + 1, hklt⟩) le_rfl (R.brk_lt_succ hklt)
      have ht_mem : R.brk (k.1 + 1) ∈ Set.Ico 0 R.Ttot :=
        ⟨(R.brk_zero ▸ R.brk_mono (Nat.zero_le _) hklt.le),
         R.brk_strictMono hklt le_rfl⟩
      have hfl : ⌊R.brk (k.1 + 1) / R.Ttot⌋ = 0 := Int.floor_eq_zero_iff.mpr
        ⟨div_nonneg ht_mem.1 R.Ttot_pos.le, (div_lt_one R.Ttot_pos).mpr ht_mem.2⟩
      simp [Theta, hfl, hi, hw, hend]

private lemma Theta_continuous {P : SimplePolygon} (R : RoundedPoly P) : Continuous R.Theta := by
  refine continuous_of_quasiperiodic_piecewise (by have := P.hn; omega : 0 < 2 * P.n) R.Ttot_pos R.brk R.brk_zero rfl
    (fun _ hk => R.brk_lt_succ hk) R.Theta R.Theta_per R.hTheta (fun k => ?_)
    (fun k _ ht => R.Theta_eq_piece k ht)
  show ContinuousOn (fun t => R.hTheta k t) _
  dsimp only [hTheta]
  split_ifs with heven
  · let i : Fin P.n := ⟨k.1 / 2, by have := k.2; omega⟩
    have hdur : R.brk (k.1 + 1) - R.brk k.1 = 1 := by rw [R.brk_succ]; simp [pieceDur, k.2, heven]
    refine continuousOn_const.add ?_
    intro t ht
    have hnorm : ‖P.dir i / P.dir (P.prevIdx i)‖ = 1 := by
      rw [norm_div, P.norm_dir, P.norm_dir, div_one]
    have hslit := convex_one_unit_mem_slitPlane hnorm (P.turnAngle_ratio_ne_neg_one i)
      (u := t - R.brk k.1) (sub_nonneg.mpr ht.1) (by linarith [ht.2])
    have harg_cont : ContinuousAt Complex.arg
        (((1 - (t - R.brk k.1) : ℝ) : ℂ) +
          ((t - R.brk k.1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) :=
      Complex.continuousAt_arg hslit
    have hinner : Continuous (fun x : ℝ =>
        ((1 - (x - R.brk k.1) : ℝ) : ℂ) +
          ((x - R.brk k.1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) := by fun_prop
    exact (ContinuousAt.comp (f := fun x : ℝ =>
        ((1 - (x - R.brk k.1) : ℝ) : ℂ) +
          ((x - R.brk k.1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i)))
      harg_cont hinner.continuousAt).continuousWithinAt
  · exact continuousOn_const

private lemma Theta_lifts {P : SimplePolygon} (R : RoundedPoly P) (t : ℝ) :
    ((R.Theta t : ℝ) : Real.Angle) = (Complex.arg (R.gam' t) : Real.Angle) := by
  dsimp only [Theta, gam']
  have hturn0 : ((((⌊t / R.Ttot⌋ : ℤ) : ℝ) * P.turningSum : ℝ) : Real.Angle) = 0 := by
    rw [show (((⌊t / R.Ttot⌋ : ℤ) : ℝ) * P.turningSum : ℝ) = (⌊t / R.Ttot⌋ : ℤ) • P.turningSum by
      rw [zsmul_eq_mul]]
    change (((⌊t / R.Ttot⌋ : ℤ) • P.turningSum : ℝ) : AddCircle (2 * Real.pi)) = 0
    rw [AddCircle.coe_zsmul]
    change (⌊t / R.Ttot⌋ : ℤ) • ((P.turningSum : ℝ) : Real.Angle) = 0
    rw [R.turningSum_angle_zero, smul_zero]
  rw [Real.Angle.coe_add, hturn0, zero_add]
  have hspec := R.idxOf_spec t
  dsimp only [hTheta, gPiece']
  split_ifs with heven
  · let i : Fin P.n := ⟨(R.idxOf t).1 / 2, by have := (R.idxOf t).2; omega⟩
    have hu0 : 0 ≤ R.wrap t - R.brk (R.idxOf t).1 := sub_nonneg.mpr hspec.1
    have hdur : R.brk ((R.idxOf t).1 + 1) - R.brk (R.idxOf t).1 = 1 := by
      rw [R.brk_succ]; simp [pieceDur, (R.idxOf t).2, heven]
    have hu1 : R.wrap t - R.brk (R.idxOf t).1 ≤ 1 := by linarith [hspec.2]
    rw [R.bezier'_factor]
    have hnorm : ‖P.dir i / P.dir (P.prevIdx i)‖ = 1 := by
      rw [norm_div, P.norm_dir, P.norm_dir, div_one]
    have hslit := convex_one_unit_mem_slitPlane hnorm (P.turnAngle_ratio_ne_neg_one i)
      (u := R.wrap t - R.brk (R.idxOf t).1) hu0 hu1
    have hne_z : (((1 - (R.wrap t - R.brk (R.idxOf t).1) : ℝ) : ℂ) +
        ((R.wrap t - R.brk (R.idxOf t).1 : ℝ) : ℂ) * (P.dir i / P.dir (P.prevIdx i))) ≠ 0 := by
      intro hz; rw [hz, Complex.mem_slitPlane_iff] at hslit; simp at hslit
    rw [Complex.arg_mul_coe_angle
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [R.hε_pos])) (P.dir_ne_zero _)) hne_z]
    rw [Complex.arg_real_mul _ (by linarith [R.hε_pos] : 0 < 2 * R.ε)]
    rw [Real.Angle.coe_add, R.phiStart_angle i]
  · let i : Fin P.n := ⟨(R.idxOf t).1 / 2, by have := (R.idxOf t).2; omega⟩
    rw [Complex.arg_real_mul _ (by linarith [R.hε_pos] : 0 < 2 * R.ε)]
    rw [R.phiStart_succ i, Real.Angle.coe_add, R.phiStart_angle i]
    dsimp only [SimplePolygon.turnAngle]
    rw [Complex.arg_div_coe_angle (P.dir_ne_zero _) (P.dir_ne_zero _)]
    abel

end RoundedPoly

/-- **Hopf's Umlaufsatz for a simple closed polygon:** the sum of turning angles is `± 2π`. -/
private theorem hopf_umlaufsatz_polygon (P : SimplePolygon) :
    P.turningSum = 2 * Real.pi ∨ P.turningSum = -(2 * Real.pi) := by
  obtain ⟨R⟩ := exists_roundedPoly P
  have hgam_cont : Continuous R.gam :=
    continuous_iff_continuousAt.mpr fun t => (R.gam_hasDerivAt t).continuousAt
  obtain ⟨t₀, _, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr R.Ttot_pos.le)
    (Complex.continuous_im.comp hgam_cont).continuousOn
  have ht₀_global : ∀ t : ℝ, (R.gam t₀).im ≤ (R.gam t).im := fun t => by
    have hmem : R.wrap t ∈ Set.Icc 0 R.Ttot := ⟨(R.wrap_mem t).1, (R.wrap_mem t).2.le⟩
    simpa [R.gam_wrap] using ht₀_min hmem
  let γ : ℝ → ℂ := fun t => R.gam (t₀ + R.Ttot * t)
  let γ' : ℝ → ℂ := fun t => (R.Ttot : ℂ) * R.gam' (t₀ + R.Ttot * t)
  let θ : C(unitInterval, ℝ) :=
    ⟨fun t => R.Theta (t₀ + R.Ttot * (t : ℝ)),
     R.Theta_continuous.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
  have hγ_per : ∀ t, γ (t + 1) = γ t := fun t => by
    dsimp only [γ]; rw [show t₀ + R.Ttot * (t + 1) = (t₀ + R.Ttot * t) + R.Ttot by ring, R.gam_per]
  have hγ_deriv : ∀ t, HasDerivAt γ (γ' t) t := fun t => by
    have haff : HasDerivAt (fun x : ℝ => t₀ + R.Ttot * x) R.Ttot t := by
      simpa using ((hasDerivAt_id' t).const_mul R.Ttot).const_add t₀
    have hc := (R.gam_hasDerivAt (t₀ + R.Ttot * t)).scomp t haff
    simpa [Function.comp_def, γ, γ', Complex.real_smul] using hc
  have hγ'_cont : Continuous γ' :=
    continuous_const.mul (R.gam'_continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hγ'_ne : ∀ t, γ' t ≠ 0 := fun t =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr R.Ttot_pos.ne') (R.gam'_ne_zero _)
  have hγ_inj : Set.InjOn γ (Set.Ico 0 1) := by
    intro a ha b hb hab
    have hweq : R.wrap (t₀ + R.Ttot * a) = R.wrap (t₀ + R.Ttot * b) :=
      R.gam_injOn (R.wrap_mem _) (R.wrap_mem _) (by rw [R.gam_wrap, R.gam_wrap]; exact hab)
    dsimp only [RoundedPoly.wrap] at hweq
    set d : ℤ := ⌊(t₀ + R.Ttot * a) / R.Ttot⌋ - ⌊(t₀ + R.Ttot * b) / R.Ttot⌋
    have hab_int : a - b = (d : ℝ) := by
      apply mul_right_cancel₀ R.Ttot_pos.ne'
      dsimp only [d]; push_cast; linarith
    have hd1 : (-1 : ℤ) < d := by exact_mod_cast (show (-1 : ℝ) < (d : ℝ) by linarith [ha.1, hb.2])
    have hd2 : d < 1 := by exact_mod_cast (show (d : ℝ) < 1 by linarith [ha.2, hb.1])
    have hd0 : d = 0 := by omega
    rw [hd0, Int.cast_zero] at hab_int; linarith
  have hγ_min : ∀ t, (γ 0).im ≤ (γ t).im := fun t => by
    dsimp only [γ]; rw [mul_zero, add_zero]; exact ht₀_global _
  have hθ_lifts : ∀ t : unitInterval, ((θ t : ℝ) : Real.Angle) = (Complex.arg (γ' t) : Real.Angle) := by
    intro t
    dsimp only [θ, γ', ContinuousMap.coe_mk]
    rw [Complex.arg_real_mul _ R.Ttot_pos]
    exact R.Theta_lifts _
  have hres := hopf_umlaufsatz_c1 γ γ' hγ_per hγ_deriv hγ'_cont hγ'_ne hγ_inj hγ_min θ hθ_lifts
  have hchange : θ 1 - θ 0 = P.turningSum := by
    dsimp only [θ, ContinuousMap.coe_mk]
    change R.Theta (t₀ + R.Ttot * 1) - R.Theta (t₀ + R.Ttot * 0) = P.turningSum
    rw [mul_one, mul_zero, add_zero, R.Theta_per]; ring
  rwa [hchange] at hres

end SimplePolygon


/-! ### Part 3: Discrete Gauss–Bonnet and Planar Edge Bound (`|E| ≤ 3 |V|`) -/

private noncomputable def ang0 (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

private lemma ang0_mem_Ico (z : ℂ) : ang0 z ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp only [ang0]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith, by linarith⟩

private lemma ang0_coe_angle (z : ℂ) :
    ((ang0 z : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) := by
  dsimp only [ang0]
  split_ifs
  · rfl
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

private lemma exp_ang0_eq_unitDir {z : ℂ} (hz : z ≠ 0) :
    Complex.exp ((ang0 z : ℂ) * Complex.I) = unitDir z := by
  rw [Complex.exp_mul_I]
  have hcos : Real.cos (ang0 z) = z.re / ‖z‖ := by
    have h1 : Real.Angle.cos (ang0 z : Real.Angle) = Real.Angle.cos (Complex.arg z : Real.Angle) :=
      congr_arg Real.Angle.cos (ang0_coe_angle z)
    rw [Real.Angle.cos_coe, Real.Angle.cos_coe] at h1
    rw [h1, Complex.cos_arg hz]
  have hsin : Real.sin (ang0 z) = z.im / ‖z‖ := by
    have h1 : Real.Angle.sin (ang0 z : Real.Angle) = Real.Angle.sin (Complex.arg z : Real.Angle) :=
      congr_arg Real.Angle.sin (ang0_coe_angle z)
    rw [Real.Angle.sin_coe, Real.Angle.sin_coe] at h1
    rw [h1, Complex.sin_arg]
  apply Complex.ext
  · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, hcos, unitDir, Complex.div_ofReal_re]
  · simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, hsin, unitDir, Complex.div_ofReal_im]

private lemma ang0_eq_iff_unitDir_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ang0 z = ang0 w ↔ unitDir z = unitDir w := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  constructor
  · intro h
    rw [← exp_ang0_eq_unitDir hz, ← exp_ang0_eq_unitDir hw, h]
  · intro h
    have h1 : ((ang0 z : ℝ) : Real.Angle) = ((ang0 w : ℝ) : Real.Angle) := by
      rw [ang0_coe_angle, ang0_coe_angle, ← arg_unitDir_coe_angle hz, ← arg_unitDir_coe_angle hw, h]
    have hm1 : ang0 z ∈ Set.Ico 0 (0 + 2 * Real.pi) := by simpa using ang0_mem_Ico z
    have hm2 : ang0 w ∈ Set.Ico 0 (0 + 2 * Real.pi) := by simpa using ang0_mem_Ico w
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hm1 hm2).mp h1

private lemma norm_exp_mul_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma exp_mul_I_ne_zero (θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma arg_exp_mul_I_of_mem_Ioc {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

/-- Unit direction of a clockwise chord on a circle of radius `r > 0` spanning angle `φ ∈ (0, π)`. -/
private lemma chord_unitDir {r β φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi) :
    unitDir ((r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) -
      (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) =
      Complex.exp (((β - φ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hsin_pos : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hscale_pos : 0 < 2 * r * Real.sin (φ / 2) := by positivity
  have hident : (r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) -
      (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I) =
      ((2 * r * Real.sin (φ / 2) : ℝ) : ℂ) *
        Complex.exp (((β - φ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    have he1 : Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp ((β : ℂ) * Complex.I) =
        Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he3 : Complex.exp (((β - φ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) * (-Complex.I) := by
      have hnegI : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        simp
      rw [← hnegI, ← Complex.exp_add]; congr 1; push_cast; ring
    have hdiff : Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin (φ / 2) : ℝ) : ℂ) * (-Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [he1, he2, he3]
    calc (r : ℂ) * (Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I)) -
          (r : ℂ) * (Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I))
        = (r : ℂ) * Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (r : ℂ) * Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) *
            (((2 * Real.sin (φ / 2) : ℝ) : ℂ) * (-Complex.I)) := by rw [hdiff]
      _ = ((2 * r * Real.sin (φ / 2) : ℝ) : ℂ) *
            (Complex.exp (((β - φ / 2 : ℝ) : ℂ) * Complex.I) * (-Complex.I)) := by
            push_cast; ring
  rw [hident, unitDir_smul_pos hscale_pos]
  unfold unitDir
  rw [norm_exp_mul_I, Complex.ofReal_one, div_one]

/-- Every interior point of a chord spanning angle `φ ∈ (0, π / 2)` on `∂B(v, r)` lies strictly
inside `B(v, r)` and has radial direction strictly between `β - φ` and `β`. -/
private lemma chord_openSegment_ball_and_angle {v x : ℂ} {r β φ : ℝ}
    (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 2)
    (hx : x ∈ openSegment ℝ (v + (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
      (v + (r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I))) :
    ‖x - v‖ < r ∧ ∃ ψ ∈ Set.Ioo (β - φ) β,
      unitDir (x - v) = Complex.exp ((ψ : ℂ) * Complex.I) := by
  obtain ⟨a, b, ha, hb, hab, hx_eq⟩ := hx
  let w : ℂ := (a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) + (b : ℂ)
  have hxv : x - v = (r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) * w := by
    have hx' : x = (a : ℂ) * (v + (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) +
        (b : ℂ) * (v + (r : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I)) := by
      simpa only [Complex.real_smul] using hx_eq.symm
    have he : Complex.exp ((β : ℂ) * Complex.I) =
        Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [hx', he]
    dsimp only [w]
    linear_combination v * habC
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ1⟩
  have hcos_lt : Real.cos φ < 1 := by
    have hsq : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
    nlinarith
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hw_re : w.re = a * Real.cos φ + b := by
    dsimp only [w]; rw [Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hw_im : w.im = a * Real.sin φ := by
    dsimp only [w]; rw [Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hw_re_pos : 0 < w.re := by rw [hw_re]; nlinarith
  have hw_im_pos : 0 < w.im := by rw [hw_im]; positivity
  have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw_re_pos; linarith
  have hw_norm_sq : ‖w‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hexpand : (a * Real.cos φ + b) * (a * Real.cos φ + b) + (a * Real.sin φ) * (a * Real.sin φ) =
        a ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + b ^ 2 + 2 * a * b * Real.cos φ := by ring
    rw [hexpand, hcs, mul_one]
    have hsum1 : a ^ 2 + b ^ 2 + 2 * a * b = 1 := by nlinarith
    nlinarith [mul_pos ha hb]
  have hw_norm_lt : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
  constructor
  · rw [hxv, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_exp_mul_I, mul_one]
    nlinarith
  · let ψ₀ := Complex.arg w
    have hψ₀_pos : 0 < ψ₀ := by
      by_contra hle; push Not at hle
      have hsin_neg : 0 ≤ Real.sin (-ψ₀) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Complex.neg_pi_lt_arg w])
      rw [Real.sin_neg] at hsin_neg
      have hsin_pos' : 0 < Real.sin ψ₀ := by
        dsimp [ψ₀]; rw [Complex.sin_arg]; exact div_pos hw_im_pos (norm_pos_iff.mpr hw_ne)
      linarith
    have hψ₀_lt_pi2 : ψ₀ < Real.pi / 2 := (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos))
    have htan_lt : Real.tan ψ₀ < Real.tan φ := by
      have h1 : Real.tan ψ₀ = w.im / w.re := Complex.tan_arg w
      rw [h1, hw_im, hw_re, Real.tan_eq_sin_div_cos]
      rw [div_lt_div_iff₀ (by nlinarith) hcos_pos]
      nlinarith
    have hψ₀_lt_φ : ψ₀ < φ := by
      by_contra hge; push Not at hge
      have := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], hφ1⟩ ⟨by linarith [Real.pi_pos], hψ₀_lt_pi2⟩ hge
      linarith
    refine ⟨β - φ + ψ₀, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hxv, mul_assoc, unitDir_smul_pos hr]
    have hw_exp : unitDir w = Complex.exp ((ψ₀ : ℂ) * Complex.I) := by
      have ha0 : ang0 w = ψ₀ := by dsimp [ang0, ψ₀]; rw [ite_eq_left hψ₀_pos.le]
      rw [← ha0, exp_ang0_eq_unitDir hw_ne]
    unfold unitDir
    rw [norm_mul, norm_exp_mul_I, one_mul, mul_div_assoc]
    have hunit : w / (‖w‖ : ℂ) = Complex.exp ((ψ₀ : ℂ) * Complex.I) := hw_exp
    rw [hunit, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- A straight-line crossing-free planar graph embedded in `ℂ`. -/
private structure StraightPlanarGraph where
  V : Finset ℂ
  G : SimpleGraph V
  no_vert_on_edge : ∀ (u v w : V), G.Adj u v → (w : ℂ) ∉ openSegment ℝ (u : ℂ) (v : ℂ)
  disj_edges : ∀ (u₁ v₁ u₂ v₂ : V), G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) →
    Disjoint (openSegment ℝ (u₁ : ℂ) (v₁ : ℂ)) (openSegment ℝ (u₂ : ℂ) (v₂ : ℂ))

namespace StraightPlanarGraph

private def SPDart (S : StraightPlanarGraph) : Type :=
  { p : S.V × S.V // S.G.Adj p.1 p.2 }

private noncomputable instance instFintypeSPDart (S : StraightPlanarGraph) : Fintype (S.SPDart) := by
  classical
  dsimp [SPDart]
  infer_instance

private lemma adj_ne_coe (S : StraightPlanarGraph) {u v : S.V} (h : S.G.Adj u v) :
    (v : ℂ) - (u : ℂ) ≠ 0 :=
  sub_ne_zero.mpr fun heq => S.G.ne_of_adj h (Subtype.ext heq.symm)

/-- Distinct neighbors of `v` lie on distinct rays from `v`. -/
private lemma adj_ang0_inj (S : StraightPlanarGraph) (v : S.V) {w₁ w₂ : S.V}
    (h₁ : S.G.Adj v w₁) (h₂ : S.G.Adj v w₂)
    (heq : ang0 ((w₁ : ℂ) - (v : ℂ)) = ang0 ((w₂ : ℂ) - (v : ℂ))) : w₁ = w₂ := by
  have hne1 := S.adj_ne_coe h₁
  have hne2 := S.adj_ne_coe h₂
  have hu : unitDir ((w₁ : ℂ) - (v : ℂ)) = unitDir ((w₂ : ℂ) - (v : ℂ)) :=
    (ang0_eq_iff_unitDir_eq hne1 hne2).mp heq
  let a := ‖(w₁ : ℂ) - (v : ℂ)‖
  let b := ‖(w₂ : ℂ) - (v : ℂ)‖
  have ha : 0 < a := norm_pos_iff.mpr hne1
  have hb : 0 < b := norm_pos_iff.mpr hne2
  have h1 : (w₁ : ℂ) - (v : ℂ) = (a : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ)) := by
    dsimp [a, unitDir]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  have h2 : (w₂ : ℂ) - (v : ℂ) = (b : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ)) := by
    rw [hu]; dsimp [b, unitDir]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')]
  rcases lt_trichotomy a b with hlt | hab | hgt
  · exfalso
    apply S.no_vert_on_edge v w₂ w₁ h₂
    refine ⟨1 - a / b, a / b, sub_pos.mpr ((div_lt_one hb).mpr hlt), div_pos ha hb, by ring, ?_⟩
    have hbne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hcomb : (1 - a / b : ℝ) • (v : ℂ) + (a / b : ℝ) • (w₂ : ℂ) =
        (v : ℂ) + ((a / b : ℝ) : ℂ) * ((w₂ : ℂ) - (v : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hcomb, h2, Complex.ofReal_div]
    rw [show (a : ℂ) / (b : ℂ) * ((b : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ))) =
        (a : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ)) by field_simp]
    rw [← h1]; ring
  · apply Subtype.ext
    have : (w₁ : ℂ) - (v : ℂ) = (w₂ : ℂ) - (v : ℂ) := by rw [h1, h2, hab]
    exact sub_left_inj.mp this
  · exfalso
    apply S.no_vert_on_edge v w₁ w₂ h₁
    refine ⟨1 - b / a, b / a, sub_pos.mpr ((div_lt_one ha).mpr hgt), div_pos hb ha, by ring, ?_⟩
    have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hcomb : (1 - b / a : ℝ) • (v : ℂ) + (b / a : ℝ) • (w₁ : ℂ) =
        (v : ℂ) + ((b / a : ℝ) : ℂ) * ((w₁ : ℂ) - (v : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hcomb, h1, Complex.ofReal_div]
    rw [show (b : ℂ) / (a : ℂ) * ((a : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ))) =
        (b : ℂ) * unitDir ((w₁ : ℂ) - (v : ℂ)) by field_simp]
    rw [← h2]; ring

open scoped Classical in
private noncomputable def nbrFinset (S : StraightPlanarGraph) (v : S.V) : Finset S.V :=
  S.G.neighborFinset v

private noncomputable def deg (S : StraightPlanarGraph) (v : S.V) : ℕ :=
  (S.nbrFinset v).card

open scoped Classical in
private noncomputable def nbrAngleSet (S : StraightPlanarGraph) (v : S.V) : Finset ℝ :=
  (S.nbrFinset v).image fun (w : S.V) => ang0 ((w : ℂ) - (v : ℂ))

open scoped Classical in
private lemma card_nbrAngleSet (S : StraightPlanarGraph) (v : S.V) :
    (S.nbrAngleSet v).card = S.deg v := by
  dsimp only [nbrAngleSet, deg]
  refine Finset.card_image_of_injOn (f := fun (w : S.V) => ang0 ((w : ℂ) - (v : ℂ)))
    fun w₁ hw₁ w₂ hw₂ heq => ?_
  rw [Finset.mem_coe, nbrFinset, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
  exact S.adj_ang0_inj v hw₁ hw₂ heq

/-- Strictly increasing order embedding of the angles of neighbors of `v`. -/
private noncomputable def nbrAngleEmb (S : StraightPlanarGraph) (v : S.V) : Fin (S.deg v) ↪o ℝ :=
  (S.nbrAngleSet v).orderEmbOfFin (S.card_nbrAngleSet v)

private lemma exists_nbr_of_nbrAngleEmb (S : StraightPlanarGraph) (v : S.V) (j : Fin (S.deg v)) :
    ∃ w ∈ S.nbrFinset v, ang0 ((w : ℂ) - (v : ℂ)) = S.nbrAngleEmb v j := by
  classical
  have hmem : S.nbrAngleEmb v j ∈ S.nbrAngleSet v := Finset.orderEmbOfFin_mem _ _ j
  simpa [nbrAngleSet] using hmem

/-- Sorted bijection `Fin (deg v) ≃ {w // G.Adj v w}` ordered by `ang0 (w - v)`. -/
private noncomputable def nbrSorted (S : StraightPlanarGraph) (v : S.V) :
    Fin (S.deg v) ≃ {w : S.V // S.G.Adj v w} := by
  classical
  let toNbr : Fin (S.deg v) → {w : S.V // S.G.Adj v w} := fun j =>
    ⟨Classical.choose (S.exists_nbr_of_nbrAngleEmb v j),
      (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Classical.choose_spec (S.exists_nbr_of_nbrAngleEmb v j)).1⟩
  have htoNbr_ang : ∀ j, ang0 ((toNbr j : ℂ) - (v : ℂ)) = S.nbrAngleEmb v j := fun j =>
    (Classical.choose_spec (S.exists_nbr_of_nbrAngleEmb v j)).2
  have hinj : Function.Injective toNbr := by
    intro j₁ j₂ h
    have hang : S.nbrAngleEmb v j₁ = S.nbrAngleEmb v j₂ := by
      rw [← htoNbr_ang j₁, ← htoNbr_ang j₂, h]
    exact (S.nbrAngleEmb v).injective hang
  have hcard : Fintype.card (Fin (S.deg v)) = Fintype.card {w : S.V // S.G.Adj v w} := by
    rw [Fintype.card_fin]
    dsimp only [deg, nbrFinset]
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
      fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact Equiv.ofBijective toNbr ((Fintype.bijective_iff_injective_and_card toNbr).mpr ⟨hinj, hcard⟩)

private lemma nbrSorted_ang (S : StraightPlanarGraph) (v : S.V) (j : Fin (S.deg v)) :
    ang0 (((S.nbrSorted v j).1 : ℂ) - (v : ℂ)) = S.nbrAngleEmb v j := by
  dsimp only [nbrSorted, Equiv.ofBijective_apply]
  exact (Classical.choose_spec (S.exists_nbr_of_nbrAngleEmb v j)).2

private lemma nbrSorted_strictMono (S : StraightPlanarGraph) (v : S.V) :
    StrictMono (fun j : Fin (S.deg v) => ang0 (((S.nbrSorted v j).1 : ℂ) - (v : ℂ))) := by
  intro a b hab
  dsimp only
  rw [S.nbrSorted_ang, S.nbrSorted_ang]
  exact (S.nbrAngleEmb v).strictMono hab

/-- Clockwise rotation of neighbors around vertex `v` (decreasing index mod `deg v`). -/
private noncomputable def rotCW (S : StraightPlanarGraph) (v : S.V) :
    Equiv.Perm {w : S.V // S.G.Adj v w} :=
  let d := S.deg v
  let step : Equiv.Perm (Fin d) :=
    if hd : 0 < d then
      { toFun := fun j => ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hd⟩
        invFun := fun j => ⟨(j.1 + 1) % d, Nat.mod_lt _ hd⟩
        left_inv := fun j => by
          ext; dsimp
          have hj := j.2
          by_cases h0 : j.1 = 0
          · rw [h0]
            have h1 : (0 + d - 1) % d = d - 1 := by
              have : 0 + d - 1 = d - 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show d - 1 + 1 = d by omega, Nat.mod_self]
          · have h1 : (j.1 + d - 1) % d = j.1 - 1 := by
              have : j.1 + d - 1 = (j.1 - 1) + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]
        right_inv := fun j => by
          ext; dsimp
          have hj := j.2
          by_cases hlt : j.1 + 1 < d
          · rw [Nat.mod_eq_of_lt hlt, show j.1 + 1 + d - 1 = j.1 + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have heq : j.1 + 1 = d := by omega
            rw [heq, Nat.mod_self, show 0 + d - 1 = j.1 by omega, Nat.mod_eq_of_lt hj] }
    else Equiv.refl _
  (S.nbrSorted v).symm.trans (step.trans (S.nbrSorted v))

/-- The face-boundary permutation on darts: `u → v` maps to `v → rotCW v u`. -/
private noncomputable def faceNext (S : StraightPlanarGraph) : Equiv.Perm (S.SPDart) where
  toFun d := ⟨(d.1.2, (S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1),
    (S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).2⟩
  invFun d := ⟨(((S.rotCW d.1.1).symm ⟨d.1.2, d.2⟩).1, d.1.1),
    ((S.rotCW d.1.1).symm ⟨d.1.2, d.2⟩).2.symm⟩
  left_inv d := by
    apply Subtype.ext; apply Prod.ext
    · dsimp; exact congr_arg Subtype.val ((S.rotCW d.1.2).symm_apply_apply ⟨d.1.1, d.2.symm⟩)
    · rfl
  right_inv d := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · dsimp; exact congr_arg Subtype.val ((S.rotCW d.1.1).apply_symm_apply ⟨d.1.2, d.2⟩)

private lemma faceNext_ne_self (S : StraightPlanarGraph) (d : S.SPDart) : S.faceNext d ≠ d := by
  intro h
  have hfst : d.1.2 = d.1.1 := congr_arg (fun x : S.SPDart => x.1.1) h
  exact S.G.ne_of_adj d.2 hfst.symm

/-- Clockwise interior angle swept from backward ray `v → u` to outgoing ray `v → rotCW v u`. -/
private noncomputable def intAngle (S : StraightPlanarGraph) (d : S.SPDart) : ℝ :=
  let v := d.1.2
  let u := d.1.1
  let w := (S.rotCW v ⟨u, d.2.symm⟩).1
  let θb := ang0 ((u : ℂ) - (v : ℂ))
  let θo := ang0 ((w : ℂ) - (v : ℂ))
  if S.deg v ≤ 1 then 2 * Real.pi
  else if θo < θb then θb - θo
  else θb - θo + 2 * Real.pi

private lemma intAngle_pos (S : StraightPlanarGraph) (d : S.SPDart) : 0 < S.intAngle d := by
  dsimp only [intAngle]
  split_ifs with h1 h2
  · positivity
  · linarith
  · have hm1 := ang0_mem_Ico ((d.1.1 : ℂ) - (d.1.2 : ℂ))
    have hm2 := ang0_mem_Ico (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ))
    linarith [hm1.1, hm2.2]

private lemma intAngle_le_two_pi (S : StraightPlanarGraph) (d : S.SPDart) :
    S.intAngle d ≤ 2 * Real.pi := by
  dsimp only [intAngle]
  split_ifs with h1 h2
  · exact le_rfl
  · have hm1 := ang0_mem_Ico ((d.1.1 : ℂ) - (d.1.2 : ℂ))
    have hm2 := ang0_mem_Ico (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ))
    linarith [hm1.2, hm2.1]
  · linarith

private lemma intAngle_coe_angle (S : StraightPlanarGraph) (d : S.SPDart) :
    ((ang0 ((d.1.1 : ℂ) - (d.1.2 : ℂ)) - S.intAngle d : ℝ) : Real.Angle) =
      ((ang0 (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ)) : ℝ) : Real.Angle) := by
  dsimp only [intAngle]
  split_ifs with h1 h2
  · -- deg v ≤ 1, so rotCW v u = u
    have hdeg1 : S.deg d.1.2 = 1 := by
      have hpos : 0 < S.deg d.1.2 := by
        classical
        exact Finset.card_pos.mpr ⟨d.1.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr d.2.symm⟩
      omega
    have huniq : S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩ = ⟨d.1.1, d.2.symm⟩ := by
      apply (S.nbrSorted d.1.2).symm.injective
      apply Fin.ext
      have ha := ((S.nbrSorted d.1.2).symm (S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩)).2
      have hb := ((S.nbrSorted d.1.2).symm ⟨d.1.1, d.2.symm⟩).2
      omega
    rw [huniq, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  · congr 1; ring
  · have : ang0 ((d.1.1 : ℂ) - (d.1.2 : ℂ)) -
        (ang0 ((d.1.1 : ℂ) - (d.1.2 : ℂ)) -
          ang0 (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ)) + 2 * Real.pi) =
        ang0 (((S.rotCW d.1.2 ⟨d.1.1, d.2.symm⟩).1 : ℂ) - (d.1.2 : ℂ)) - 2 * Real.pi := by ring
    rw [this, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]

open scoped Classical in
private lemma sum_intAngle_at_vertex (S : StraightPlanarGraph) (v : S.V) (hv : 0 < S.deg v) :
    ∑ w : {w : S.V // S.G.Adj v w}, S.intAngle ⟨(w.1, v), w.2.symm⟩ = 2 * Real.pi := by
  -- Reindex along the sorted bijection nbrSorted v : Fin (deg v) ≃ {w // G.Adj v w}
  rw [← Equiv.sum_comp (S.nbrSorted v)]
  let d := S.deg v
  let θ : Fin d → ℝ := fun j => ang0 (((S.nbrSorted v j).1 : ℂ) - (v : ℂ))
  have hθ_mono : StrictMono θ := S.nbrSorted_strictMono v
  by_cases hd1 : d = 1
  · have hterm : ∀ j : Fin d, S.intAngle ⟨((S.nbrSorted v j).1, v), (S.nbrSorted v j).2.symm⟩ =
        2 * Real.pi := fun j => by
      dsimp only [intAngle]; rw [ite_eq_left (by omega)]
    simp [hterm]; exact hd1
  · have hd2 : 2 ≤ d := by omega
    have hrot : ∀ j : Fin d, S.rotCW v (S.nbrSorted v j) =
        S.nbrSorted v ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hv⟩ := fun j => by
      dsimp only [rotCW, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply, dite_eq_left hv]
      rfl
    have hterm : ∀ j : Fin d, S.intAngle ⟨((S.nbrSorted v j).1, v), (S.nbrSorted v j).2.symm⟩ =
        if j.1 = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
        else θ j - θ ⟨j.1 - 1, by omega⟩ := by
      intro j
      dsimp only [intAngle]
      rw [ite_eq_right (by omega : ¬(S.deg v ≤ 1)), hrot j]
      by_cases hj0 : j.1 = 0
      · have hprev : (⟨(j.1 + d - 1) % d, Nat.mod_lt _ hv⟩ : Fin d) = ⟨d - 1, by omega⟩ := by
          ext; dsimp; rw [hj0, show 0 + d - 1 = d - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hj_eq : j = ⟨0, hv⟩ := Fin.ext hj0
        rw [hprev, hj_eq]
        have hlt : θ ⟨0, hv⟩ < θ ⟨d - 1, by omega⟩ := hθ_mono (show (⟨0, hv⟩ : Fin d) < ⟨d - 1, by omega⟩ by
          simp [Fin.lt_def]; omega)
        rw [ite_eq_right (by linarith), ite_eq_left rfl]
      · have hprev : (⟨(j.1 + d - 1) % d, Nat.mod_lt _ hv⟩ : Fin d) = ⟨j.1 - 1, by omega⟩ := by
          ext; dsimp
          have : j.1 + d - 1 = (j.1 - 1) + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]
        have hlt : θ ⟨j.1 - 1, by omega⟩ < θ j := hθ_mono (show (⟨j.1 - 1, by omega⟩ : Fin d) < j by
          simp [Fin.lt_def]; omega)
        rw [ite_eq_left hlt, ite_eq_right hj0]
    simp_rw [hterm]
    -- Telescoping sum on Fin d
    have htele : ∀ m (hm : m < d),
        ∑ j ∈ (Finset.range (m + 1)),
          (if h : j < d then
            if j = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
            else θ ⟨j, h⟩ - θ ⟨j - 1, by omega⟩
          else 0) = θ ⟨m, hm⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi := by
      intro m
      induction m with
      | zero =>
        intro hm
        simp [hm]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hm, ite_eq_right (Nat.succ_ne_zero m)]
        have : m + 1 - 1 = m := by omega
        simp only [this]
        ring
    have hfin := Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      if h : j < d then
        if j = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
        else θ ⟨j, h⟩ - θ ⟨j - 1, by omega⟩
      else 0) d
    have hconv : ∑ j : Fin d, (if j.1 = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
        else θ j - θ ⟨j.1 - 1, by omega⟩) =
        ∑ j ∈ Finset.range d, (if h : j < d then
          if j = 0 then θ ⟨0, hv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
          else θ ⟨j, h⟩ - θ ⟨j - 1, by omega⟩
        else 0) := by
      rw [← hfin]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    rw [hconv]
    have h1 := htele (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega] at h1
    rw [h1]
    ring

end StraightPlanarGraph

namespace StraightPlanarGraph

/-- Sum of interior angles over all darts equals `2π * (# non-isolated vertices)`. -/
private lemma sum_intAngle_all (S : StraightPlanarGraph) :
    ∑ d : S.SPDart, S.intAngle d =
      2 * Real.pi * ((Finset.univ : Finset S.V).filter fun v => 0 < S.deg v).card := by
  classical
  let e : S.SPDart ≃ Σ v : S.V, {w : S.V // S.G.Adj v w} :=
    { toFun := fun d => ⟨d.1.2, ⟨d.1.1, d.2.symm⟩⟩
      invFun := fun x => ⟨(x.2.1, x.1), x.2.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  have hinner : ∀ v : S.V,
      ∑ w : {w : S.V // S.G.Adj v w}, S.intAngle (e.symm ⟨v, w⟩) =
        if 0 < S.deg v then 2 * Real.pi else 0 := by
    intro v
    split_ifs with hv
    · exact S.sum_intAngle_at_vertex v hv
    · have hempty : IsEmpty {w : S.V // S.G.Adj v w} := by
        refine ⟨fun ⟨w, hw⟩ => hv ?_⟩
        exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw⟩
      simp
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma card_SPDart_eq_sum_deg (S : StraightPlanarGraph) :
    Fintype.card S.SPDart = ∑ v : S.V, S.deg v := by
  classical
  let e : S.SPDart ≃ Σ v : S.V, {w : S.V // S.G.Adj v w} :=
    { toFun := fun d => ⟨d.1.1, ⟨d.1.2, d.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [deg, nbrFinset]
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
    fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Period of the face orbit containing dart `d₀`. -/
private noncomputable def facePeriod (S : StraightPlanarGraph) (d₀ : S.SPDart) : ℕ :=
  Function.minimalPeriod S.faceNext d₀

private lemma facePeriod_pos (S : StraightPlanarGraph) (d₀ : S.SPDart) :
    0 < S.facePeriod d₀ := by
  dsimp only [facePeriod]
  have hmem : d₀ ∈ Function.periodicPts S.faceNext := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => S.faceNext^[n] d₀)
    have hstep : ∀ a b : ℕ, a < b → S.faceNext^[a] d₀ = S.faceNext^[b] d₀ →
        d₀ ∈ Function.periodicPts S.faceNext := by
      intro a b hab he
      refine ⟨b - a, by omega, ?_⟩
      apply (S.faceNext.injective.iterate a)
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, he]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hstep i j hlt heq
    · exact hstep j i hgt heq.symm
  exact Function.minimalPeriod_pos_of_mem_periodicPts hmem

private lemma two_le_facePeriod (S : StraightPlanarGraph) (d₀ : S.SPDart) :
    2 ≤ S.facePeriod d₀ := by
  have hpos := S.facePeriod_pos d₀
  by_contra hlt; push Not at hlt
  have h1 : Function.minimalPeriod S.faceNext d₀ = 1 := by dsimp [facePeriod] at hlt hpos; omega
  have hfix : S.faceNext d₀ = d₀ := by
    have := Function.iterate_minimalPeriod (f := S.faceNext) (x := d₀)
    rw [h1, Function.iterate_one] at this
    exact this
  exact S.faceNext_ne_self d₀ hfix

private noncomputable def faceDart (S : StraightPlanarGraph) (d₀ : S.SPDart)
    (i : Fin (S.facePeriod d₀)) : S.SPDart :=
  S.faceNext^[i.1] d₀

private lemma faceDart_inj (S : StraightPlanarGraph) (d₀ : S.SPDart) :
    Function.Injective (S.faceDart d₀) := by
  intro i j hij
  by_contra hne
  have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have hstep : ∀ a b : Fin (S.facePeriod d₀), a.1 < b.1 →
      S.faceNext^[a.1] d₀ = S.faceNext^[b.1] d₀ → False := by
    intro a b hab he
    have hper : Function.IsPeriodicPt S.faceNext (b.1 - a.1) d₀ := by
      change S.faceNext^[b.1 - a.1] d₀ = d₀
      apply (S.faceNext.injective.iterate a.1)
      rw [← Function.iterate_add_apply, show a.1 + (b.1 - a.1) = b.1 by omega, he]
    have hle := hper.minimalPeriod_le (by omega)
    have hb := b.2
    dsimp [facePeriod] at hb
    omega
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact hstep i j hlt hij
  · exact hstep j i hgt hij.symm

private lemma faceDart_succ (S : StraightPlanarGraph) (d₀ : S.SPDart)
    (i : Fin (S.facePeriod d₀)) :
    S.faceNext (S.faceDart d₀ i) =
      S.faceDart d₀ ⟨(i.1 + 1) % S.facePeriod d₀, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩ := by
  dsimp only [faceDart, facePeriod]
  rw [← Function.iterate_succ_apply' S.faceNext i.1 d₀]
  exact (Function.iterate_mod_minimalPeriod_eq (f := S.faceNext) (x := d₀) (n := i.1 + 1)).symm

private noncomputable def faceTurnSum (S : StraightPlanarGraph) (d₀ : S.SPDart) : ℝ :=
  ∑ i : Fin (S.facePeriod d₀), (Real.pi - S.intAngle (S.faceDart d₀ i))

private lemma dart_same_dir_mem_sector (S : StraightPlanarGraph)
    {d₁ d₂ : S.SPDart} (hv : d₁.1.2 = d₂.1.2) (hne : d₁ ≠ d₂)
    {ψ₁ ψ₂ : ℝ}
    (h₁ : ψ₁ ∈ Set.Ioo (ang0 ((d₁.1.1 : ℂ) - (d₁.1.2 : ℂ)) - S.intAngle d₁)
      (ang0 ((d₁.1.1 : ℂ) - (d₁.1.2 : ℂ))))
    (h₂ : ψ₂ ∈ Set.Ioo (ang0 ((d₂.1.1 : ℂ) - (d₂.1.2 : ℂ)) - S.intAngle d₂)
      (ang0 ((d₂.1.1 : ℂ) - (d₂.1.2 : ℂ)))) :
    ((ψ₁ : ℝ) : Real.Angle) ≠ ((ψ₂ : ℝ) : Real.Angle) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let v := d₁.1.2
  have hu_ne : d₁.1.1 ≠ d₂.1.1 := fun hu => hne (Subtype.ext (Prod.ext hu hv))
  have hadj1 : S.G.Adj v d₁.1.1 := d₁.2.symm
  have hadj2 : S.G.Adj v d₂.1.1 := by dsimp only [v]; rw [hv]; exact d₂.2.symm
  have hd2 : 2 ≤ S.deg v := by
    classical
    have hsub : ({d₁.1.1, d₂.1.1} : Finset S.V) ⊆ S.nbrFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj1
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj2
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hu_ne] at this
    exact this
  let d := S.deg v
  have hdv : 0 < d := by omega
  let θ : Fin d → ℝ := fun j => ang0 (((S.nbrSorted v j).1 : ℂ) - (v : ℂ))
  have hθ_mono : StrictMono θ := S.nbrSorted_strictMono v
  let j₁ : Fin d := (S.nbrSorted v).symm ⟨d₁.1.1, hadj1⟩
  let j₂ : Fin d := (S.nbrSorted v).symm ⟨d₂.1.1, hadj2⟩
  have hj_ne : j₁ ≠ j₂ := fun h => hu_ne (congr_arg Subtype.val ((S.nbrSorted v).symm.injective h))
  -- Helper: normalize any angle in (θ j - intAngle, θ j) into [0, 2π)
  have hnorm_in : ∀ (d_ : S.SPDart) (hdv_ : d_.1.2 = v) (j : Fin d)
      (hj : S.nbrSorted v j = ⟨d_.1.1, hdv_ ▸ d_.2.symm⟩) (ψ : ℝ),
      ψ ∈ Set.Ioo (ang0 ((d_.1.1 : ℂ) - (d_.1.2 : ℂ)) - S.intAngle d_)
        (ang0 ((d_.1.1 : ℂ) - (d_.1.2 : ℂ))) →
      ∃ ψ' ∈ Set.Ico 0 (0 + 2 * Real.pi),
        ((ψ' : ℝ) : Real.Angle) = ((ψ : ℝ) : Real.Angle) ∧
        (if h0 : j.1 = 0 then ψ' < θ ⟨0, hdv⟩ ∨ θ ⟨d - 1, by omega⟩ < ψ'
         else θ ⟨j.1 - 1, by omega⟩ < ψ' ∧ ψ' < θ j) := by
    intro d_ hdv_ j hj ψ hψ
    have hθj : ang0 ((d_.1.1 : ℂ) - (d_.1.2 : ℂ)) = θ j := by
      have h1 : (S.nbrSorted v j).1 = d_.1.1 := congr_arg Subtype.val hj
      dsimp only [θ]; rw [h1, hdv_]
    have hrot : S.rotCW v ⟨d_.1.1, hdv_ ▸ d_.2.symm⟩ =
        S.nbrSorted v ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hdv⟩ := by
      rw [← hj]; dsimp only [rotCW, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply, dite_eq_left hdv]; rfl
    have hint : S.intAngle d_ =
        if j.1 = 0 then θ ⟨0, hdv⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi
        else θ j - θ ⟨j.1 - 1, by omega⟩ := by
      dsimp only [intAngle]
      have hdeg_not : ¬(S.deg d_.1.2 ≤ 1) := by rw [hdv_]; omega
      rw [ite_eq_right hdeg_not]
      have hrot' : (S.rotCW d_.1.2 ⟨d_.1.1, d_.2.symm⟩).1 =
          (S.nbrSorted v ⟨(j.1 + d - 1) % d, Nat.mod_lt _ hdv⟩).1 := by
        rcases d_ with ⟨⟨u_, v_⟩, hadj_⟩
        dsimp at hdv_ hrot ⊢
        subst hdv_
        exact congr_arg Subtype.val hrot
      rw [hθj, hrot', hdv_]
      by_cases hj0 : j.1 = 0
      · have hprev : (⟨(j.1 + d - 1) % d, Nat.mod_lt _ hdv⟩ : Fin d) = ⟨d - 1, by omega⟩ := by
          ext; dsimp; rw [hj0, show 0 + d - 1 = d - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hjeq : j = ⟨0, hdv⟩ := Fin.ext hj0
        rw [hprev, hjeq]
        have hlt : θ ⟨0, hdv⟩ < θ ⟨d - 1, by omega⟩ := hθ_mono (by simp [Fin.lt_def]; omega)
        rw [ite_eq_right (by linarith), ite_eq_left rfl]
      · have hprev : (⟨(j.1 + d - 1) % d, Nat.mod_lt _ hdv⟩ : Fin d) = ⟨j.1 - 1, by omega⟩ := by
          ext; dsimp
          have : j.1 + d - 1 = (j.1 - 1) + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]
        have hlt : θ ⟨j.1 - 1, by omega⟩ < θ j := hθ_mono (by simp [Fin.lt_def]; omega)
        rw [ite_eq_left hlt, ite_eq_right hj0]
    rw [hθj, hint] at hψ
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0] at hψ
      have hjeq : j = ⟨0, hdv⟩ := Fin.ext hj0
      rw [hjeq] at hψ
      have hθ0_mem := ang0_mem_Ico (((S.nbrSorted v ⟨0, hdv⟩).1 : ℂ) - (v : ℂ))
      have hθlast_mem := ang0_mem_Ico (((S.nbrSorted v ⟨d - 1, by omega⟩).1 : ℂ) - (v : ℂ))
      by_cases hψ0 : 0 ≤ ψ
      · refine ⟨ψ, ⟨hψ0, by linarith [hψ.2, hθ0_mem.2]⟩, rfl, ?_⟩
        rw [dite_eq_left hj0]; exact Or.inl hψ.2
      · refine ⟨ψ + 2 * Real.pi, ⟨by linarith [hψ.1, hθlast_mem.1], by linarith⟩, ?_, ?_⟩
        · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
        · rw [dite_eq_left hj0]; exact Or.inr (by linarith [hψ.1])
    · rw [ite_eq_right hj0] at hψ
      have hθp_mem := ang0_mem_Ico (((S.nbrSorted v ⟨j.1 - 1, by omega⟩).1 : ℂ) - (v : ℂ))
      have hθj_mem := ang0_mem_Ico (((S.nbrSorted v j).1 : ℂ) - (v : ℂ))
      refine ⟨ψ, ⟨by linarith [hψ.1, hθp_mem.1], by linarith [hψ.2, hθj_mem.2]⟩, rfl, ?_⟩
      rw [dite_eq_right hj0]
      exact ⟨by linarith [hψ.1], hψ.2⟩
  obtain ⟨ψ₁', hm₁, hang₁, hloc₁⟩ := hnorm_in d₁ rfl j₁ (Equiv.apply_symm_apply _ _) ψ₁ h₁
  obtain ⟨ψ₂', hm₂, hang₂, hloc₂⟩ := hnorm_in d₂ hv.symm j₂ (Equiv.apply_symm_apply _ _) ψ₂ h₂
  intro heq
  have hreal : ψ₁' = ψ₂' :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hm₁ hm₂).mp (hang₁.trans (heq.trans hang₂.symm))
  subst hreal
  -- Contradiction from disjointness of open intervals in [0, 2π)
  by_cases h10 : j₁.1 = 0 <;> by_cases h20 : j₂.1 = 0
  · exact hj_ne (Fin.ext (by omega))
  · rw [dite_eq_left h10] at hloc₁; rw [dite_eq_right h20] at hloc₂
    have hle1 : θ ⟨0, hdv⟩ ≤ θ ⟨j₂.1 - 1, by omega⟩ :=
      hθ_mono.monotone (by simp [Fin.le_def])
    have hle2 : θ j₂ ≤ θ ⟨d - 1, by omega⟩ :=
      hθ_mono.monotone (by simp [Fin.le_def]; omega)
    rcases hloc₁ with h | h <;> linarith [hloc₂.1, hloc₂.2]
  · rw [dite_eq_right h10] at hloc₁; rw [dite_eq_left h20] at hloc₂
    have hle1 : θ ⟨0, hdv⟩ ≤ θ ⟨j₁.1 - 1, by omega⟩ :=
      hθ_mono.monotone (by simp [Fin.le_def])
    have hle2 : θ j₁ ≤ θ ⟨d - 1, by omega⟩ :=
      hθ_mono.monotone (by simp [Fin.le_def]; omega)
    rcases hloc₂ with h | h <;> linarith [hloc₁.1, hloc₁.2]
  · rw [dite_eq_right h10] at hloc₁; rw [dite_eq_right h20] at hloc₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_ne) with hlt | hgt
    · have hle : θ j₁ ≤ θ ⟨j₂.1 - 1, by omega⟩ :=
        hθ_mono.monotone (by simp [Fin.le_def]; omega)
      linarith [hloc₁.2, hloc₂.1]
    · have hle : θ j₂ ≤ θ ⟨j₁.1 - 1, by omega⟩ :=
        hθ_mono.monotone (by simp [Fin.le_def]; omega)
      linarith [hloc₂.2, hloc₁.1]

/-- Valid geometric offset parameters `(r, δ)` for building the simple offset polygon of any face
of `S : StraightPlanarGraph`. -/
private structure OffsetParams (S : StraightPlanarGraph) where
  r : ℝ
  δ : ℝ
  hr_pos : 0 < r
  hδ_pos : 0 < δ
  hδ_lt_pi8 : δ < Real.pi / 8
  hr_vsep : ∀ u v : S.V, u ≠ v → 4 * r < ‖(u : ℂ) - (v : ℂ)‖
  hr_vseg : ∀ (u v w : S.V), S.G.Adj u v → w ≠ u → w ≠ v →
    2 * r < Metric.infDist (w : ℂ) (segment ℝ (u : ℂ) (v : ℂ))
  hδ_ang : ∀ d : S.SPDart, 4 * δ < S.intAngle d
  hδ_trunc : ∀ (u₁ v₁ u₂ v₂ : S.V), S.G.Adj u₁ v₁ → S.G.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) →
    ∀ x ∈ segment ℝ ((u₁ : ℂ) + (r : ℂ) * unitDir ((v₁ : ℂ) - (u₁ : ℂ)))
      ((v₁ : ℂ) - (r : ℂ) * unitDir ((v₁ : ℂ) - (u₁ : ℂ))),
    ∀ y ∈ segment ℝ ((u₂ : ℂ) + (r : ℂ) * unitDir ((v₂ : ℂ) - (u₂ : ℂ)))
      ((v₂ : ℂ) - (r : ℂ) * unitDir ((v₂ : ℂ) - (u₂ : ℂ))),
    4 * r * δ < ‖x - y‖

private lemma exists_offsetParams (S : StraightPlanarGraph) : Nonempty (S.OffsetParams) := by
  classical
  -- Step 1: Choose r > 0 satisfying hr_vsep and hr_vseg
  have hr_ex : ∃ r > 0, (∀ u v : S.V, u ≠ v → 4 * r < ‖(u : ℂ) - (v : ℂ)‖) ∧
      (∀ u v w : S.V, S.G.Adj u v → w ≠ u → w ≠ v →
        2 * r < Metric.infDist (w : ℂ) (segment ℝ (u : ℂ) (v : ℂ))) := by
    let P1 := (Finset.univ : Finset (S.V × S.V)).filter fun p => p.1 ≠ p.2
    have h1 : ∃ r₁ > 0, ∀ u v : S.V, u ≠ v → 4 * r₁ < ‖(u : ℂ) - (v : ℂ)‖ := by
      by_cases hne : P1.Nonempty
      · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image P1 (fun p => ‖(p.1 : ℂ) - (p.2 : ℂ)‖ / 4) hne
        have hpos : 0 < ‖(p₀.1 : ℂ) - (p₀.2 : ℂ)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hp₀).2 (Subtype.ext h))
        refine ⟨‖(p₀.1 : ℂ) - (p₀.2 : ℂ)‖ / 8, by linarith, fun u v huv => ?_⟩
        have := hmin (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun u v huv => ?_⟩
        exfalso; exact hne ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    let P2 := (Finset.univ : Finset (S.V × S.V × S.V)).filter fun t =>
      S.G.Adj t.1 t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
    have h2 : ∃ r₂ > 0, ∀ u v w : S.V, S.G.Adj u v → w ≠ u → w ≠ v →
        2 * r₂ < Metric.infDist (w : ℂ) (segment ℝ (u : ℂ) (v : ℂ)) := by
      by_cases hne : P2.Nonempty
      · obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image P2
          (fun t => Metric.infDist (t.2.2 : ℂ) (segment ℝ (t.1 : ℂ) (t.2.1 : ℂ)) / 2) hne
        have hm0 := (Finset.mem_filter.mp ht₀).2
        have hnotmem : (t₀.2.2 : ℂ) ∉ segment ℝ (t₀.1 : ℂ) (t₀.2.1 : ℂ) := by
          intro hm
          rw [segment_eq_image'] at hm
          obtain ⟨s, ⟨hs0, hs1⟩, heq⟩ := hm
          rcases eq_or_lt_of_le hs0 with rfl | hs0'
          · simp at heq; exact hm0.2.1 heq.symm
          · rcases eq_or_lt_of_le hs1 with rfl | hs1'
            · simp at heq; exact hm0.2.2 heq.symm
            · apply S.no_vert_on_edge t₀.1 t₀.2.1 t₀.2.2 hm0.1
              refine ⟨1 - s, s, by linarith, hs0', by ring, ?_⟩
              rw [← heq]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
        have hcomp : IsCompact (segment ℝ (t₀.1 : ℂ) (t₀.2.1 : ℂ)) := by
          rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
        have hpos : 0 < Metric.infDist (t₀.2.2 : ℂ) (segment ℝ (t₀.1 : ℂ) (t₀.2.1 : ℂ)) :=
          (hcomp.isClosed.notMem_iff_infDist_pos ⟨(t₀.1 : ℂ), left_mem_segment _ _ _⟩).mp hnotmem
        refine ⟨Metric.infDist (t₀.2.2 : ℂ) (segment ℝ (t₀.1 : ℂ) (t₀.2.1 : ℂ)) / 4, by linarith,
          fun u v w huv hwu hwv => ?_⟩
        have := hmin (u, v, w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hwu, hwv⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun u v w huv hwu hwv => ?_⟩
        exfalso; exact hne ⟨(u, v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hwu, hwv⟩⟩
    obtain ⟨r₁, hr₁, h1'⟩ := h1
    obtain ⟨r₂, hr₂, h2'⟩ := h2
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun u v huv => ?_, fun u v w huv hwu hwv => ?_⟩
    · have := h1' u v huv; have : min r₁ r₂ ≤ r₁ := min_le_left _ _; linarith
    · have := h2' u v w huv hwu hwv; have : min r₁ r₂ ≤ r₂ := min_le_right _ _; linarith
  obtain ⟨r, hr_pos, hr_vsep, hr_vseg⟩ := hr_ex
  -- Step 2: Choose δ > 0 satisfying hδ_lt_pi8, hδ_ang, and hδ_trunc
  have hδ1 : ∃ δ₁ > 0, ∀ d : S.SPDart, 4 * δ₁ < S.intAngle d := by
    by_cases hne : (Finset.univ : Finset S.SPDart).Nonempty
    · obtain ⟨d₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun d => S.intAngle d / 4) hne
      refine ⟨S.intAngle d₀ / 8, by linarith [S.intAngle_pos d₀], fun d => ?_⟩
      have := hmin d (Finset.mem_univ d); linarith [S.intAngle_pos d₀]
    · refine ⟨1, zero_lt_one, fun d => ?_⟩
      exfalso; exact hne ⟨d, Finset.mem_univ d⟩
  -- For distinct edges, truncated segments are compact and disjoint, so have positive separation
  let truncSeg : S.V → S.V → Set ℂ := fun u v =>
    segment ℝ ((u : ℂ) + (r : ℂ) * unitDir ((v : ℂ) - (u : ℂ)))
      ((v : ℂ) - (r : ℂ) * unitDir ((v : ℂ) - (u : ℂ)))
  have htrunc_sub_open : ∀ u v : S.V, S.G.Adj u v →
      truncSeg u v ⊆ openSegment ℝ (u : ℂ) (v : ℂ) := by
    intro u v huv x hx
    have hne := S.adj_ne_coe huv
    have hL : 4 * r < ‖(v : ℂ) - (u : ℂ)‖ := hr_vsep v u (S.G.ne_of_adj huv).symm
    have hLpos : 0 < ‖(v : ℂ) - (u : ℂ)‖ := by linarith
    dsimp only [truncSeg] at hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    let α := (r + t * (‖(v : ℂ) - (u : ℂ)‖ - 2 * r)) / ‖(v : ℂ) - (u : ℂ)‖
    have hα0 : 0 < α := div_pos (by nlinarith) hLpos
    have hα1 : α < 1 := (div_lt_one hLpos).mpr (by nlinarith)
    refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
    have hv_eq : (v : ℂ) - (u : ℂ) = (‖(v : ℂ) - (u : ℂ)‖ : ℂ) * unitDir ((v : ℂ) - (u : ℂ)) := by
      unfold unitDir; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hLpos.ne')]
    have hLne : (‖(v : ℂ) - (u : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLpos.ne'
    have hcomb : (1 - α : ℝ) • (u : ℂ) + α • (v : ℂ) =
        (u : ℂ) + (α : ℂ) * ((v : ℂ) - (u : ℂ)) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hcomb]
    conv_lhs => rw [hv_eq]
    dsimp only [α]
    rw [Complex.ofReal_div]
    rw [show ((r + t * (‖(v : ℂ) - (u : ℂ)‖ - 2 * r) : ℝ) : ℂ) / (‖(v : ℂ) - (u : ℂ)‖ : ℂ) *
        ((‖(v : ℂ) - (u : ℂ)‖ : ℂ) * unitDir ((v : ℂ) - (u : ℂ))) =
        ((r + t * (‖(v : ℂ) - (u : ℂ)‖ - 2 * r) : ℝ) : ℂ) * unitDir ((v : ℂ) - (u : ℂ)) by
      field_simp]
    simp only [Complex.real_smul]
    have hdiff : ((v : ℂ) - (r : ℂ) * unitDir ((v : ℂ) - (u : ℂ))) -
        ((u : ℂ) + (r : ℂ) * unitDir ((v : ℂ) - (u : ℂ))) =
        ((‖(v : ℂ) - (u : ℂ)‖ - 2 * r : ℝ) : ℂ) * unitDir ((v : ℂ) - (u : ℂ)) := by
      push_cast; linear_combination hv_eq
    rw [hdiff]; push_cast; ring
  have htrunc_sep : ∀ u₁ v₁ u₂ v₂ : S.V, S.G.Adj u₁ v₁ → S.G.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) →
      ∃ d > 0, ∀ x ∈ truncSeg u₁ v₁, ∀ y ∈ truncSeg u₂ v₂, d ≤ ‖x - y‖ := by
    intro u₁ v₁ u₂ v₂ h1 h2 hne
    have hc1 : IsCompact (truncSeg u₁ v₁) := by
      dsimp only [truncSeg]; rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
    have hc2 : IsCompact (truncSeg u₂ v₂) := by
      dsimp only [truncSeg]; rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
    have hne1 : (truncSeg u₁ v₁).Nonempty := ⟨_, left_mem_segment _ _ _⟩
    have hne2 : (truncSeg u₂ v₂).Nonempty := ⟨_, left_mem_segment _ _ _⟩
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := (hc1.prod hc2).exists_isMinOn (hne1.prod hne2)
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousOn
    have hdisj := S.disj_edges u₁ v₁ u₂ v₂ h1 h2 hne
    have hx_ne_y : x₀ ≠ y₀ := by
      intro h
      have hx₀' := htrunc_sub_open u₁ v₁ h1 hx₀
      have hy₀' := htrunc_sub_open u₂ v₂ h2 hy₀
      rw [← h] at hy₀'
      exact Set.disjoint_left.mp hdisj hx₀' hy₀'
    refine ⟨‖x₀ - y₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne_y), fun x hx y hy => ?_⟩
    simpa using hmin (show (x, y) ∈ truncSeg u₁ v₁ ×ˢ truncSeg u₂ v₂ from ⟨hx, hy⟩)
  let Qpairs := (Finset.univ : Finset (S.SPDart × S.SPDart)).filter fun p =>
    s(p.1.1.1, p.1.1.2) ≠ s(p.2.1.1, p.2.1.2)
  have hδ2 : ∃ δ₂ > 0, ∀ u₁ v₁ u₂ v₂ : S.V, S.G.Adj u₁ v₁ → S.G.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ x ∈ truncSeg u₁ v₁, ∀ y ∈ truncSeg u₂ v₂, 4 * r * δ₂ < ‖x - y‖ := by
    by_cases hne : Qpairs.Nonempty
    · let sepFn : S.SPDart × S.SPDart → ℝ := fun p =>
        if h : s(p.1.1.1, p.1.1.2) ≠ s(p.2.1.1, p.2.1.2) then
          Classical.choose (htrunc_sep p.1.1.1 p.1.1.2 p.2.1.1 p.2.1.2 p.1.2 p.2.2 h)
        else 1
      have hsep_pos : ∀ p ∈ Qpairs, 0 < sepFn p := fun p hp => by
        have h := (Finset.mem_filter.mp hp).2
        dsimp only [sepFn]; rw [dite_eq_left h]
        exact (Classical.choose_spec (htrunc_sep _ _ _ _ p.1.2 p.2.2 h)).1
      obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image Qpairs sepFn hne
      have hpos0 : 0 < sepFn p₀ := hsep_pos p₀ hp₀
      refine ⟨sepFn p₀ / (8 * r), by positivity, fun u₁ v₁ u₂ v₂ h1 h2 hneq x hx y hy => ?_⟩
      let p : S.SPDart × S.SPDart := (⟨(u₁, v₁), h1⟩, ⟨(u₂, v₂), h2⟩)
      have hp : p ∈ Qpairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
      have hle1 : sepFn p₀ ≤ sepFn p := hmin p hp
      have hle2 : sepFn p ≤ ‖x - y‖ := by
        dsimp only [sepFn, p]; rw [dite_eq_left hneq]
        exact (Classical.choose_spec (htrunc_sep _ _ _ _ h1 h2 hneq)).2 x hx y hy
      have hmul : 4 * r * (sepFn p₀ / (8 * r)) = sepFn p₀ / 2 := by
        have hrne : r ≠ 0 := hr_pos.ne'; field_simp; ring
      linarith
    · refine ⟨1, zero_lt_one, fun u₁ v₁ u₂ v₂ h1 h2 hneq _ _ _ _ => ?_⟩
      exfalso; exact hne ⟨(⟨(u₁, v₁), h1⟩, ⟨(u₂, v₂), h2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩⟩
  obtain ⟨δ₁, hδ₁, h1'⟩ := hδ1
  obtain ⟨δ₂, hδ₂, h2'⟩ := hδ2
  let δ := min (Real.pi / 16) (min δ₁ δ₂)
  refine ⟨⟨r, δ, hr_pos, lt_min (by positivity) (lt_min hδ₁ hδ₂), ?_, hr_vsep, hr_vseg, ?_, ?_⟩⟩
  · have : δ ≤ Real.pi / 16 := min_le_left _ _; linarith [Real.pi_pos]
  · intro d; have := h1' d; have : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _); linarith
  · intro u₁ v₁ u₂ v₂ h1 h2 hneq x hx y hy
    have := h2' u₁ v₁ u₂ v₂ h1 h2 hneq x hx y hy
    have hle : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith

end StraightPlanarGraph

namespace StraightPlanarGraph

private lemma ang0_neg_coe_angle {z : ℂ} (hz : z ≠ 0) :
    ((ang0 (-z) : ℝ) : Real.Angle) = ((ang0 z + Real.pi : ℝ) : Real.Angle) := by
  rw [ang0_coe_angle, Real.Angle.coe_add, ang0_coe_angle]
  exact Complex.arg_neg_coe_angle hz

private lemma exp_eq_exp_of_coe_angle_eq {a b : ℝ}
    (h : ((a : ℝ) : Real.Angle) = ((b : ℝ) : Real.Angle)) :
    Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
  have hcos : Real.cos a = Real.cos b := by
    have := congr_arg Real.Angle.cos h
    simpa [Real.Angle.cos_coe] using this
  have hsin : Real.sin a = Real.sin b := by
    have := congr_arg Real.Angle.sin h
    simpa [Real.Angle.sin_coe] using this
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]

private lemma coe_angle_eq_of_exp_eq {a b : ℝ}
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    ((a : ℝ) : Real.Angle) = ((b : ℝ) : Real.Angle) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I] at h
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add] at hre him
  exact Real.Angle.cos_sin_inj hre him

private lemma norm_exp_sub_one_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi) :
    ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ ≤ δ := by
  have hsin : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (δ / 2) := by
    have he : Complex.exp ((δ : ℂ) * Complex.I) - 1 =
        Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : ((δ / 2 : ℝ) : ℂ) * Complex.I + ((δ / 2 : ℝ) : ℂ) * Complex.I =
          (δ : ℂ) * Complex.I := by push_cast; ring
      have h2 : ((δ / 2 : ℝ) : ℂ) * Complex.I + ((-(δ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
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
  rw [hsin]
  have := Real.sin_le (show 0 ≤ δ / 2 by linarith)
  linarith

/-- Vertex `(5 * i + m)` of the simple offset polygon tracing the face orbit of `d₀`. -/
private noncomputable def offVert {S : StraightPlanarGraph} (O : S.OffsetParams) (d₀ : S.SPDart)
    (idx : Fin (5 * S.facePeriod d₀)) : ℂ :=
  let k := S.facePeriod d₀
  let i : Fin k := ⟨idx.1 / 5, by have := idx.2; omega⟩
  let m : ℕ := idx.1 % 5
  let d := S.faceDart d₀ i
  let v := d.1.2
  let θb := ang0 ((d.1.1 : ℂ) - (v : ℂ))
  let φ := (S.intAngle d - 2 * O.δ) / 4
  (v : ℂ) + (O.r : ℂ) * Complex.exp (((θb - O.δ - (m : ℝ) * φ : ℝ) : ℂ) * Complex.I)

/-- Geometric properties of `offVert O d₀` and its dart segments. -/
private lemma offVert_dart_props (S : StraightPlanarGraph) (O : S.OffsetParams) (d₀ : S.SPDart) :
    let k := S.facePeriod d₀
    let N := 5 * k
    let q : Fin N → ℂ := S.offVert O d₀
    let dartOf : Fin k → S.SPDart := S.faceDart d₀
    (∀ idx : Fin N, ‖q idx - ((dartOf ⟨idx.1 / 5, by have := idx.2; omega⟩).1.2 : ℂ)‖ = O.r) ∧
    (∀ (idx : Fin N) (w : S.V), O.r ≤ ‖q idx - (w : ℂ)‖) ∧
    Function.Injective q ∧
    (∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩ -
          q ⟨5 * i.1 + 4, by have := i.2; omega⟩ =
        ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
          Complex.exp ((θo : ℂ) * Complex.I)) ∧
    (∀ (i : Fin k) (x : ℂ),
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      x ∈ openSegment ℝ (q ⟨5 * i.1 + 4, by have := i.2; omega⟩)
            (q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩) →
        (∀ w : S.V, O.r < ‖x - (w : ℂ)‖) ∧
        ((x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)).im = O.r * Real.sin O.δ ∧
        ∃ y ∈ segment ℝ ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
                        ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))),
          ‖x - y‖ ≤ O.r * O.δ) := by
  let k := S.facePeriod d₀
  have hk2 : 2 ≤ k := S.two_le_facePeriod d₀
  have hkpos : 0 < k := by omega
  let N := 5 * k
  have hN3 : 3 ≤ N := by dsimp [N]; omega
  let q : Fin N → ℂ := S.offVert O d₀
  let dartOf : Fin k → S.SPDart := S.faceDart d₀
  let θbOf : Fin k → ℝ := fun i => ang0 (((dartOf i).1.1 : ℂ) - ((dartOf i).1.2 : ℂ))
  let φOf : Fin k → ℝ := fun i => (S.intAngle (dartOf i) - 2 * O.δ) / 4
  have hφ_pos : ∀ i : Fin k, 0 < φOf i := fun i => by
    dsimp only [φOf]; linarith [O.hδ_ang (dartOf i), O.hδ_pos]
  have hφ_lt_pi2 : ∀ i : Fin k, φOf i < Real.pi / 2 := fun i => by
    dsimp only [φOf]; linarith [S.intAngle_le_two_pi (dartOf i), O.hδ_pos]
  -- Properties of vertices q idx
  have hq_dist : ∀ idx : Fin N,
      ‖q idx - ((dartOf ⟨idx.1 / 5, by have := idx.2; omega⟩).1.2 : ℂ)‖ = O.r := by
    intro idx
    dsimp only [q, offVert, dartOf]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg O.hr_pos.le,
      norm_exp_mul_I, mul_one]
  have hq_dist_ge : ∀ (idx : Fin N) (w : S.V), O.r ≤ ‖q idx - (w : ℂ)‖ := by
    intro idx w
    let v := (dartOf ⟨idx.1 / 5, by have := idx.2; omega⟩).1.2
    by_cases hvw : v = w
    · rw [← hvw]; exact (hq_dist idx).ge
    · have hsep := O.hr_vsep v w hvw
      have hd := hq_dist idx
      have htri : ‖(v : ℂ) - (w : ℂ)‖ ≤ ‖q idx - (v : ℂ)‖ + ‖q idx - (w : ℂ)‖ := by
        have : (v : ℂ) - (w : ℂ) = -(q idx - (v : ℂ)) + (q idx - (w : ℂ)) := by ring
        rw [this]
        calc ‖-(q idx - (v : ℂ)) + (q idx - (w : ℂ))‖
            ≤ ‖-(q idx - (v : ℂ))‖ + ‖q idx - (w : ℂ)‖ := norm_add_le _ _
          _ = ‖q idx - (v : ℂ)‖ + ‖q idx - (w : ℂ)‖ := by rw [norm_neg]
      linarith [O.hr_pos]
  -- Injectivity of q
  have hq_inj : Function.Injective q := by
    intro a b hab
    let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
    let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
    let va := (dartOf ia).1.2
    let vb := (dartOf ib).1.2
    have hv_eq : va = vb := by
      by_contra hne
      have hsep := O.hr_vsep va vb hne
      have hda := hq_dist a
      have hdb := hq_dist b
      have htri : ‖(va : ℂ) - (vb : ℂ)‖ ≤ ‖q a - (va : ℂ)‖ + ‖q b - (vb : ℂ)‖ := by
        have : (va : ℂ) - (vb : ℂ) = -(q a - (va : ℂ)) + (q b - (vb : ℂ)) := by
          linear_combination hab
        rw [this]
        calc ‖-(q a - (va : ℂ)) + (q b - (vb : ℂ))‖
            ≤ ‖-(q a - (va : ℂ))‖ + ‖q b - (vb : ℂ)‖ := norm_add_le _ _
          _ = ‖q a - (va : ℂ)‖ + ‖q b - (vb : ℂ)‖ := by rw [norm_neg]
      linarith [O.hr_pos]
    have hexp_eq : Complex.exp (((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib : ℝ) : ℂ) * Complex.I) := by
      have hsub : q a - (va : ℂ) = q b - (vb : ℂ) := by rw [hab, hv_eq]
      dsimp only [q, offVert, va, vb, ia, ib, dartOf, θbOf, φOf] at hsub
      simp only [add_sub_cancel_left] at hsub
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr O.hr_pos.ne') hsub
    have hang_eq := coe_angle_eq_of_exp_eq hexp_eq
    have hi_eq : ia = ib := by
      by_contra hne
      have hd_ne : dartOf ia ≠ dartOf ib := fun h => hne (S.faceDart_inj d₀ h)
      have hma : θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia ∈
          Set.Ioo (θbOf ia - S.intAngle (dartOf ia)) (θbOf ia) := by
        have hm4 : ((a.1 % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show a.1 % 5 ≤ 4 by omega)
        have h4φ : 4 * φOf ia = S.intAngle (dartOf ia) - 2 * O.δ := by dsimp [φOf]; ring
        constructor
        · nlinarith [hφ_pos ia, O.hδ_pos]
        · nlinarith [hφ_pos ia, O.hδ_pos, Nat.cast_nonneg (α := ℝ) (a.1 % 5)]
      have hmb : θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib ∈
          Set.Ioo (θbOf ib - S.intAngle (dartOf ib)) (θbOf ib) := by
        have hm4 : ((b.1 % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show b.1 % 5 ≤ 4 by omega)
        have h4φ : 4 * φOf ib = S.intAngle (dartOf ib) - 2 * O.δ := by dsimp [φOf]; ring
        constructor
        · nlinarith [hφ_pos ib, O.hδ_pos]
        · nlinarith [hφ_pos ib, O.hδ_pos, Nat.cast_nonneg (α := ℝ) (b.1 % 5)]
      exact S.dart_same_dir_mem_sector hv_eq hd_ne hma hmb hang_eq
    rw [hi_eq] at hang_eq
    have hdiff0 : ((((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib : ℝ) : Real.Angle) = 0 := by
      have hsub := sub_eq_zero.mpr hang_eq
      rw [← Real.Angle.coe_sub] at hsub
      convert hsub using 2; ring
    have hmem : ((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi) := by
      have ha4 : ((a.1 % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show a.1 % 5 ≤ 4 by omega)
      have hb4 : ((b.1 % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show b.1 % 5 ≤ 4 by omega)
      have ha0 : (0 : ℝ) ≤ (a.1 % 5 : ℕ) := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ (b.1 % 5 : ℕ) := Nat.cast_nonneg _
      have h4φ : 4 * φOf ib < 2 * Real.pi := by linarith [hφ_lt_pi2 ib]
      constructor <;> nlinarith [hφ_pos ib]
    have hzero : ((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib = 0 := by
      have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
      have h1 : ((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib + 2 * Real.pi ∈
          Set.Ico 0 (0 + 2 * Real.pi) ∨
          ((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib ∈ Set.Ico 0 (0 + 2 * Real.pi) := by
        rcases lt_or_ge (((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib) 0 with hlt | hge
        · left; exact ⟨by linarith [hmem.1], by linarith⟩
        · right; exact ⟨hge, by linarith [hmem.2]⟩
      rcases h1 with hlt | hge
      · have heq' : ((((b.1 % 5 : ℕ) - (a.1 % 5 : ℕ) : ℝ) * φOf ib + 2 * Real.pi : ℝ) : Real.Angle) =
            ((0 : ℝ) : Real.Angle) := by
          rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]; exact hdiff0
        have h0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hlt ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp heq'
        linarith [hmem.1]
      · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hge ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp hdiff0
    have hmod_real : ((b.1 % 5 : ℕ) : ℝ) = ((a.1 % 5 : ℕ) : ℝ) := by
      have := (mul_eq_zero.mp hzero).resolve_right (hφ_pos ib).ne'
      linarith
    have hmod_eq : a.1 % 5 = b.1 % 5 := (Nat.cast_injective hmod_real).symm
    have hdiv_eq : a.1 / 5 = b.1 / 5 := congr_arg Fin.val hi_eq
    exact Fin.ext (by omega)
  -- Helper for dart edges: q (5*i + 4) to q (5*((i+1)%k) + 0)
  have hq_dart_start : ∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ =
        (dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) := by
    intro i
    let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
    have hdn : dn = S.faceNext (dartOf i) := (S.faceDart_succ d₀ i).symm
    have hv_eq : dn.1.1 = (dartOf i).1.2 := by rw [hdn]; rfl
    have hw_eq : dn.1.2 = (S.rotCW (dartOf i).1.2 ⟨(dartOf i).1.1, (dartOf i).2.symm⟩).1 := by
      rw [hdn]; rfl
    have hang : ((θbOf i - O.δ - (4 : ℝ) * φOf i : ℝ) : Real.Angle) =
        ((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) + O.δ : ℝ) : Real.Angle) := by
      have h1 : θbOf i - O.δ - 4 * φOf i = θbOf i - S.intAngle (dartOf i) + O.δ := by
        dsimp [φOf]; ring
      rw [h1, Real.Angle.coe_add, Real.Angle.coe_add, hv_eq, hw_eq]
      congr 1
      exact S.intAngle_coe_angle (dartOf i)
    dsimp only [q, offVert]
    have hdiv : (5 * i.1 + 4) / 5 = i.1 := by omega
    have hmod : (5 * i.1 + 4) % 5 = 4 := by omega
    have hi_eq : (⟨(5 * i.1 + 4) / 5, by have := i.2; omega⟩ : Fin k) = i := Fin.ext hdiv
    simp only [hi_eq, hmod, Nat.cast_ofNat]
    dsimp only [θbOf, φOf, dartOf, dn] at hang
    rw [hv_eq] at hang
    rw [hv_eq]
    congr 2
    exact exp_eq_exp_of_coe_angle_eq hang
  have hq_dart_end : ∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ =
        (dn.1.2 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) := by
    intro i
    let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
    have hidx_div : (((5 * i.1 + 4) + 1) % N) / 5 = (i.1 + 1) % k := by
      dsimp only [N]
      have hi2 := i.2
      by_cases hlt : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt (by omega : 5 * i.1 + 4 + 1 < 5 * k), Nat.mod_eq_of_lt hlt]; omega
      · have heq : i.1 + 1 = k := by omega
        have h1 : 5 * i.1 + 4 + 1 = 5 * k := by omega
        rw [h1, Nat.mod_self, heq, Nat.mod_self]
    have hidx_mod : (((5 * i.1 + 4) + 1) % N) % 5 = 0 := by
      dsimp only [N]
      have hi2 := i.2
      by_cases hlt : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt (by omega : 5 * i.1 + 4 + 1 < 5 * k)]; omega
      · have h1 : 5 * i.1 + 4 + 1 = 5 * k := by omega
        rw [h1, Nat.mod_self]
    have hi_eq : (⟨(((5 * i.1 + 4) + 1) % N) / 5, by
        have := Nat.mod_lt ((5 * i.1 + 4) + 1) (by omega : 0 < N); omega⟩ : Fin k) =
        ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩ := Fin.ext hidx_div
    dsimp only [q, offVert]
    simp only [hi_eq, hidx_mod, Nat.cast_zero, zero_mul, sub_zero]
    congr 2
    apply exp_eq_exp_of_coe_angle_eq
    have hneg : ((dn.1.1 : ℂ) - (dn.1.2 : ℂ)) = -((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) := by ring
    rw [hneg, Real.Angle.coe_sub, Real.Angle.coe_sub, ang0_neg_coe_angle (S.adj_ne_coe dn.2)]
  -- Exact geometry of dart segment i (index 5*i + 4 -> next)
  have hdart_seg_diff : ∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ -
          q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ =
        ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
          Complex.exp ((θo : ℂ) * Complex.I) := by
    intro i
    rw [hq_dart_end i, hq_dart_start i]
    let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
    let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
    have hne := S.adj_ne_coe dn.2
    have hedge : (dn.1.2 : ℂ) - (dn.1.1 : ℂ) =
        (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) := by
      rw [exp_ang0_eq_unitDir hne]; unfold unitDir
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))]
    have hexp_diff : Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) =
        ((-2 * Real.cos O.δ : ℝ) : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) := by
      have h1 : Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θo : ℂ) * Complex.I) * (-Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I)) := by
        have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
        rw [show -Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((Real.pi : ℂ) * Complex.I) * Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) by
          rw [hpi]; ring]
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θo : ℂ) * Complex.I) * Complex.exp ((O.δ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h2, ← mul_sub]
      have h3 : -Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) - Complex.exp ((O.δ : ℂ) * Complex.I) =
          ((-2 * Real.cos O.δ : ℝ) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [h3]; ring
    calc ((dn.1.2 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I)) -
          ((dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I))
        = ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) + (O.r : ℂ) *
            (Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) +
          (O.r : ℂ) * (((-2 * Real.cos O.δ : ℝ) : ℂ) * Complex.exp ((θo : ℂ) * Complex.I)) := by
            conv_lhs => rw [hedge, hexp_diff]
      _ = ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
            Complex.exp ((θo : ℂ) * Complex.I) := by push_cast; ring
  have hdart_seg_props : ∀ (i : Fin k) (x : ℂ),
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      x ∈ openSegment ℝ (q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩)
        (q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩) →
      (∀ w : S.V, O.r < ‖x - (w : ℂ)‖) ∧
      ((x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)).im = O.r * Real.sin O.δ ∧
      ∃ y ∈ segment ℝ ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
        ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))),
        ‖x - y‖ ≤ O.r * O.δ := by
    intro i x
    dsimp only
    intro hx
    let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
    let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
    have hne := S.adj_ne_coe dn.2
    have hL : 4 * O.r < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ := O.hr_vsep dn.1.2 dn.1.1 (S.G.ne_of_adj dn.2).symm
    obtain ⟨a, b, ha, hb, hab, hx_eq⟩ := hx
    have hx_form : x = q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ +
        (b : ℂ) * (q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ -
          q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩) := by
      have ha' : a = 1 - b := by linarith
      rw [← hx_eq, ha']; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    -- Compute (x - dn.1.1) * exp(-θo * I)
    have hrot : (x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
        ((O.r * Real.cos O.δ + b * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ) : ℝ) : ℂ) +
        ((O.r * Real.sin O.δ : ℝ) : ℂ) * Complex.I := by
      rw [hx_form, hdart_seg_diff i, hq_dart_start i]
      have he1 : Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) = Complex.exp ((O.δ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp ((θo : ℂ) * Complex.I) *
          Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      have hsplit : ((dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) +
          (b : ℂ) * (((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
            Complex.exp ((θo : ℂ) * Complex.I)) - (dn.1.1 : ℂ)) *
            Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
          (O.r : ℂ) * (Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)) +
          (b : ℂ) * ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
            (Complex.exp ((θo : ℂ) * Complex.I) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)) := by ring
      rw [hsplit, he1, he2, mul_one, Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    -- Construct nearby point y on truncated segment
    let y : ℂ := a • ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))) +
        b • ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
    have hy_mem : y ∈ segment ℝ ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
        ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))) :=
      ⟨a, b, ha.le, hb.le, hab, rfl⟩
    have hxy_le : ‖x - y‖ ≤ O.r * O.δ := by
      have h1 : ‖q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ -
          ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))‖ ≤ O.r * O.δ := by
        rw [hq_dart_start i, ← exp_ang0_eq_unitDir hne]
        have he : (dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + O.δ : ℝ) : ℂ) * Complex.I) -
            ((dn.1.1 : ℂ) + (O.r : ℂ) * Complex.exp ((θo : ℂ) * Complex.I)) =
            (O.r : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) * (Complex.exp ((O.δ : ℂ) * Complex.I) - 1) := by
          rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
          have : (θo : ℂ) * Complex.I + (O.δ : ℂ) * Complex.I = ((θo + O.δ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this]; ring
        rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg O.hr_pos.le,
          norm_exp_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le O.hδ_pos.le (by linarith [O.hδ_lt_pi8, Real.pi_pos]))
          O.hr_pos.le
      have h2 : ‖q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ -
          ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))‖ ≤ O.r * O.δ := by
        rw [hq_dart_end i, ← exp_ang0_eq_unitDir hne]
        have he : (dn.1.2 : ℂ) + (O.r : ℂ) * Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) -
            ((dn.1.2 : ℂ) - (O.r : ℂ) * Complex.exp ((θo : ℂ) * Complex.I)) =
            -(O.r : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) * (Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) - 1) := by
          have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
          have hsub : Complex.exp (((θo + Real.pi - O.δ : ℝ) : ℂ) * Complex.I) =
              -Complex.exp ((θo : ℂ) * Complex.I) * Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) := by
            rw [show -Complex.exp ((θo : ℂ) * Complex.I) =
                Complex.exp ((θo : ℂ) * Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I) by rw [hpi]; ring]
            rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hsub]; ring
        rw [he, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg O.hr_pos.le,
          norm_exp_mul_I, mul_one]
        have hconj : ‖Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) - 1‖ =
            ‖Complex.exp ((O.δ : ℂ) * Complex.I) - 1‖ := by
          have hc : starRingEnd ℂ (Complex.exp ((O.δ : ℂ) * Complex.I) - 1) =
              Complex.exp (((-O.δ : ℝ) : ℂ) * Complex.I) - 1 := by
            rw [map_sub, map_one, ← Complex.exp_conj]
            simp
          rw [← hc, Complex.norm_conj]
        rw [hconj]
        exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le O.hδ_pos.le (by linarith [O.hδ_lt_pi8, Real.pi_pos]))
          O.hr_pos.le
      have hcomb : x - y =
          a • (q ⟨5 * i.1 + 4, by have := i.2; dsimp [N]; omega⟩ -
            ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))) +
          b • (q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by omega)⟩ -
            ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))) := by
        rw [← hx_eq]; dsimp only [y]; simp only [Complex.real_smul]; ring
      rw [hcomb]
      calc ‖a • (q ⟨5 * i.1 + 4, _⟩ - _) + b • (q ⟨((5 * i.1 + 4) + 1) % N, _⟩ - _)‖
          ≤ ‖a • (q ⟨5 * i.1 + 4, _⟩ - _)‖ + ‖b • (q ⟨((5 * i.1 + 4) + 1) % N, _⟩ - _)‖ := norm_add_le _ _
        _ = a * ‖q ⟨5 * i.1 + 4, _⟩ - _‖ + b * ‖q ⟨((5 * i.1 + 4) + 1) % N, _⟩ - _‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
        _ ≤ a * (O.r * O.δ) + b * (O.r * O.δ) := by gcongr
        _ = O.r * O.δ := by linear_combination (O.r * O.δ) * hab
    refine ⟨?_, ?_, y, hy_mem, hxy_le⟩
    · intro w
      have hcos_pos : 0 < Real.cos O.δ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [O.hδ_pos, Real.pi_pos], by linarith [O.hδ_lt_pi8, Real.pi_pos]⟩
      have hcos_le1 : Real.cos O.δ ≤ 1 := Real.cos_le_one _
      have hcs : Real.cos O.δ ^ 2 + Real.sin O.δ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      by_cases hw1 : w = dn.1.1
      · subst hw1
        have hsq : O.r ^ 2 < ‖x - (dn.1.1 : ℂ)‖ ^ 2 := by
          have hnorm_rot : ‖x - (dn.1.1 : ℂ)‖ =
              ‖(x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)‖ := by
            rw [norm_mul, norm_exp_mul_I, mul_one]
          rw [hnorm_rot, Complex.sq_norm, hrot, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          set s := O.r * Real.cos O.δ + b * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ)
          have hdiff_pos : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ := by
            nlinarith [O.hr_pos]
          have hs_gt : O.r * Real.cos O.δ < s := by
            dsimp only [s]; linarith [mul_pos hb hdiff_pos]
          have hr_cos_pos : 0 < O.r * Real.cos O.δ := mul_pos O.hr_pos hcos_pos
          have hsq_r : (O.r * Real.cos O.δ) ^ 2 + (O.r * Real.sin O.δ) ^ 2 = O.r ^ 2 := by
            linear_combination O.r ^ 2 * hcs
          nlinarith
        nlinarith [norm_nonneg (x - (dn.1.1 : ℂ)), O.hr_pos]
      · by_cases hw2 : w = dn.1.2
        · subst hw2
          have hsq : O.r ^ 2 < ‖x - (dn.1.2 : ℂ)‖ ^ 2 := by
            have hnorm_rot : ‖x - (dn.1.2 : ℂ)‖ =
                ‖(x - (dn.1.2 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I)‖ := by
              rw [norm_mul, norm_exp_mul_I, mul_one]
            have hrot2 : (x - (dn.1.2 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
                ((O.r * Real.cos O.δ + b * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ) -
                  ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℝ) : ℂ) +
                ((O.r * Real.sin O.δ : ℝ) : ℂ) * Complex.I := by
              have hedge : ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
                  (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) := by
                have h1 : (dn.1.2 : ℂ) - (dn.1.1 : ℂ) =
                    (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) * Complex.exp ((θo : ℂ) * Complex.I) := by
                  rw [exp_ang0_eq_unitDir hne]; unfold unitDir
                  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))]
                rw [h1, mul_assoc, ← Complex.exp_add]; simp
              have hsplit : (x - (dn.1.2 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) =
                  (x - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) -
                  ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) * Complex.exp (((-θo : ℝ) : ℂ) * Complex.I) := by ring
              rw [hsplit, hrot, hedge]; push_cast; ring
            rw [hnorm_rot, Complex.sq_norm, hrot2, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
              Complex.mul_im, zero_add]
            set s := ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ -
              (O.r * Real.cos O.δ + b * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ))
            have hdiff_pos : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ := by
              nlinarith [O.hr_pos]
            have hs_gt : O.r * Real.cos O.δ < s := by
              have hmul : 0 < a * (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ) :=
                mul_pos ha hdiff_pos
              dsimp only [s]; nlinarith [hab]
            have hr_cos_pos : 0 < O.r * Real.cos O.δ := mul_pos O.hr_pos hcos_pos
            have hsq_r : (O.r * Real.cos O.δ) ^ 2 + (O.r * Real.sin O.δ) ^ 2 = O.r ^ 2 := by
              linear_combination O.r ^ 2 * hcs
            nlinarith
          nlinarith [norm_nonneg (x - (dn.1.2 : ℂ)), O.hr_pos]
        · -- w ∉ {dn.1.1, dn.1.2}: y ∈ segment (dn.1.1) (dn.1.2) so dist(w, y) > 2r, and ‖x - y‖ ≤ r δ < r/2
          have hy_seg : y ∈ segment ℝ (dn.1.1 : ℂ) (dn.1.2 : ℂ) := by
            have hsub : segment ℝ ((dn.1.1 : ℂ) + (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)))
                ((dn.1.2 : ℂ) - (O.r : ℂ) * unitDir ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))) ⊆
                segment ℝ (dn.1.1 : ℂ) (dn.1.2 : ℂ) := by
              refine (convex_segment (dn.1.1 : ℂ) (dn.1.2 : ℂ)).segment_subset ?_ ?_
              · let α := O.r / ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖
                have hLpos : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ := by linarith [O.hr_pos]
                refine ⟨1 - α, α, by rw [sub_nonneg]; exact (div_le_one hLpos).mpr (by linarith [O.hr_pos]),
                  div_nonneg O.hr_pos.le hLpos.le, by ring, ?_⟩
                have hLne : (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr hLpos.ne'
                simp only [Complex.real_smul, α, Complex.ofReal_sub, Complex.ofReal_one,
                  Complex.ofReal_div, unitDir]
                field_simp; ring
              · let α := O.r / ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖
                have hLpos : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ := by linarith [O.hr_pos]
                refine ⟨α, 1 - α, div_nonneg O.hr_pos.le hLpos.le,
                  by rw [sub_nonneg]; exact (div_le_one hLpos).mpr (by linarith [O.hr_pos]), by ring, ?_⟩
                have hLne : (‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr hLpos.ne'
                simp only [Complex.real_smul, α, Complex.ofReal_sub, Complex.ofReal_one,
                  Complex.ofReal_div, unitDir]
                field_simp; ring
            exact hsub hy_mem
          have hwy : 2 * O.r < ‖y - (w : ℂ)‖ := by
            rw [← dist_eq_norm, dist_comm]
            exact lt_of_lt_of_le (O.hr_vseg dn.1.1 dn.1.2 w dn.2 hw1 hw2)
              (Metric.infDist_le_dist_of_mem hy_seg)
          have htri : ‖y - (w : ℂ)‖ ≤ ‖x - y‖ + ‖x - (w : ℂ)‖ := by
            have : y - (w : ℂ) = -(x - y) + (x - (w : ℂ)) := by ring
            rw [this]; calc ‖-(x - y) + (x - (w : ℂ))‖ ≤ ‖-(x - y)‖ + ‖x - (w : ℂ)‖ := norm_add_le _ _
              _ = ‖x - y‖ + ‖x - (w : ℂ)‖ := by rw [norm_neg]
          have hδ_half : O.δ < 1 := by linarith [O.hδ_lt_pi8, Real.pi_lt_four]
          nlinarith [O.hr_pos]
    · rw [hrot]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨hq_dist, hq_dist_ge, hq_inj, hdart_seg_diff, hdart_seg_props⟩

/-- The offset vertices `offVert O d₀` form a simple closed polygon and satisfy the exact
dart-segment difference formula. -/
private lemma offVert_props (S : StraightPlanarGraph) (O : S.OffsetParams) (d₀ : S.SPDart) :
    let k := S.facePeriod d₀
    let N := 5 * k
    let q : Fin N → ℂ := S.offVert O d₀
    let dartOf : Fin k → S.SPDart := S.faceDart d₀
    Function.Injective q ∧
    (∀ (i j : Fin N), q j ∉ openSegment ℝ (q i) (q ⟨(i.1 + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩)) ∧
    (∀ (a b : Fin N), a ≠ b →
      Disjoint (openSegment ℝ (q a) (q ⟨(a.1 + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩))
               (openSegment ℝ (q b) (q ⟨(b.1 + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩))) ∧
    (∀ i : Fin k,
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩
      let θo := ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ))
      q ⟨((5 * i.1 + 4) + 1) % N, Nat.mod_lt _ (by have := S.facePeriod_pos d₀; omega)⟩ -
          q ⟨5 * i.1 + 4, by have := i.2; omega⟩ =
        ((‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ : ℝ) : ℂ) *
          Complex.exp ((θo : ℂ) * Complex.I)) := by
  let k := S.facePeriod d₀
  have hk2 : 2 ≤ k := S.two_le_facePeriod d₀
  have hkpos : 0 < k := by omega
  let N := 5 * k
  let q : Fin N → ℂ := S.offVert O d₀
  let dartOf : Fin k → S.SPDart := S.faceDart d₀
  let θbOf : Fin k → ℝ := fun i => ang0 (((dartOf i).1.1 : ℂ) - ((dartOf i).1.2 : ℂ))
  let φOf : Fin k → ℝ := fun i => (S.intAngle (dartOf i) - 2 * O.δ) / 4
  have hφ_pos : ∀ i : Fin k, 0 < φOf i := fun i => by
    dsimp only [φOf]; linarith [O.hδ_ang (dartOf i), O.hδ_pos]
  have hφ_lt_pi2 : ∀ i : Fin k, φOf i < Real.pi / 2 := fun i => by
    dsimp only [φOf]; linarith [S.intAngle_le_two_pi (dartOf i), O.hδ_pos]
  obtain ⟨hq_dist, hq_dist_ge, hq_inj, hdart_seg_diff, hdart_seg_props⟩ := S.offVert_dart_props O d₀
  refine ⟨hq_inj, ?_, ?_, hdart_seg_diff⟩
  · intro idx j hx
    by_cases hm4 : idx.1 % 5 = 4
    · let i : Fin k := ⟨idx.1 / 5, by have := idx.2; omega⟩
      have hidx : idx = ⟨5 * i.1 + 4, by have := i.2; omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hidx] at hx
      have hgt := (hdart_seg_props i (q j) hx).1
        ((dartOf ⟨j.1 / 5, by have := j.2; omega⟩).1.2)
      have heq := hq_dist j
      linarith
    · let i : Fin k := ⟨idx.1 / 5, by have := idx.2; omega⟩
      let m := idx.1 % 5
      have hnext : (⟨(idx.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨idx.1 + 1, by have := idx.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := idx.2; omega))
      rw [hnext] at hx
      have hdiv1 : (idx.1 + 1) / 5 = i.1 := by dsimp [i]; omega
      have hmod1 : (idx.1 + 1) % 5 = m + 1 := by dsimp [m]; omega
      have hi_eq : (⟨(idx.1 + 1) / 5, by have := idx.2; omega⟩ : Fin k) = i := Fin.ext hdiv1
      have hq0 : q idx = ((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf i - O.δ - (m : ℝ) * φOf i : ℝ) : ℂ) * Complex.I) := rfl
      have hq1 : q ⟨idx.1 + 1, by have := idx.2; omega⟩ = ((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf i - O.δ - (m : ℝ) * φOf i) - φOf i : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hi_eq, hmod1, Nat.cast_add, Nat.cast_one]
        congr 3; push_cast; ring
      dsimp only [q] at hq0 hq1
      rw [hq0, hq1] at hx
      have hlt := (chord_openSegment_ball_and_angle O.hr_pos (hφ_pos i) (hφ_lt_pi2 i) hx).1
      have hge := hq_dist_ge j (dartOf i).1.2
      linarith
  · intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    by_cases ha4 : a.1 % 5 = 4 <;> by_cases hb4 : b.1 % 5 = 4
    · -- Both dart segments
      let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
      let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
      have ha_eq : a = ⟨5 * ia.1 + 4, by have := ia.2; omega⟩ := Fin.ext (by dsimp [ia]; omega)
      have hb_eq : b = ⟨5 * ib.1 + 4, by have := ib.2; omega⟩ := Fin.ext (by dsimp [ib]; omega)
      have hi_ne : ia ≠ ib := fun h => hab (Fin.ext (by
        have hval := congr_arg Fin.val h; dsimp [ia, ib] at hval; omega))
      rw [ha_eq] at hxa; rw [hb_eq] at hxb
      have hpa := hdart_seg_props ia x hxa
      have hpb := hdart_seg_props ib x hxb
      let da := dartOf ⟨(ia.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      let db := dartOf ⟨(ib.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      have hda_ne_db : da ≠ db := by
        intro h
        have heq := S.faceDart_inj d₀ h
        have hval := congr_arg Fin.val heq
        dsimp at hval
        have ha2 := ia.2; have hb2 := ib.2
        apply hi_ne; apply Fin.ext
        by_cases h1 : ia.1 + 1 < k <;> by_cases h2 : ib.1 + 1 < k
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
        · rw [Nat.mod_eq_of_lt h1, show ib.1 + 1 = k by omega, Nat.mod_self] at hval; omega
        · rw [show ia.1 + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
        · omega
      by_cases hsame : s(da.1.1, da.1.2) = s(db.1.1, db.1.2)
      · -- Reverse darts of the same edge: opposite signs of imaginary component!
        rw [Sym2.eq_iff] at hsame
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hda_ne_db (Subtype.ext (Prod.ext h1 h2))
        · let θa := ang0 ((da.1.2 : ℂ) - (da.1.1 : ℂ))
          let θb := ang0 ((db.1.2 : ℂ) - (db.1.1 : ℂ))
          have hθb : Complex.exp (((-θb : ℝ) : ℂ) * Complex.I) =
              -Complex.exp (((-θa : ℝ) : ℂ) * Complex.I) := by
            have hneg : (db.1.2 : ℂ) - (db.1.1 : ℂ) = -((da.1.2 : ℂ) - (da.1.1 : ℂ)) := by
              rw [h1, h2]; ring
            have hang : ((θb : ℝ) : Real.Angle) = ((θa + Real.pi : ℝ) : Real.Angle) := by
              dsimp only [θb, θa]; rw [hneg]; exact ang0_neg_coe_angle (S.adj_ne_coe da.2)
            have hang' : ((-θb : ℝ) : Real.Angle) = ((-θa - Real.pi : ℝ) : Real.Angle) := by
              rw [Real.Angle.coe_neg, hang, Real.Angle.coe_add, neg_add, Real.Angle.coe_sub,
                Real.Angle.coe_neg, sub_eq_add_neg]
            rw [exp_eq_exp_of_coe_angle_eq hang']
            have hpi : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
              rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
            rw [show ((-θa - Real.pi : ℝ) : ℂ) * Complex.I =
                ((-θa : ℝ) : ℂ) * Complex.I + ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_add, hpi]; ring
          have him_a : ((x - (da.1.1 : ℂ)) * Complex.exp (((-θa : ℝ) : ℂ) * Complex.I)).im =
              O.r * Real.sin O.δ := hpa.2.1
          have him_b : ((x - (db.1.1 : ℂ)) * Complex.exp (((-θb : ℝ) : ℂ) * Complex.I)).im =
              O.r * Real.sin O.δ := hpb.2.1
          have hdiff_real : (((da.1.2 : ℂ) - (da.1.1 : ℂ)) *
              Complex.exp (((-θa : ℝ) : ℂ) * Complex.I)).im = 0 := by
            have hedge : (da.1.2 : ℂ) - (da.1.1 : ℂ) =
                (‖(da.1.2 : ℂ) - (da.1.1 : ℂ)‖ : ℂ) * Complex.exp ((θa : ℂ) * Complex.I) := by
              rw [exp_ang0_eq_unitDir (S.adj_ne_coe da.2)]; unfold unitDir
              rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (S.adj_ne_coe da.2)))]
            rw [hedge, mul_assoc, ← Complex.exp_add]; simp
          have hrel : (x - (db.1.1 : ℂ)) * Complex.exp (((-θb : ℝ) : ℂ) * Complex.I) =
              -((x - (da.1.1 : ℂ)) * Complex.exp (((-θa : ℝ) : ℂ) * Complex.I)) +
              ((da.1.2 : ℂ) - (da.1.1 : ℂ)) * Complex.exp (((-θa : ℝ) : ℂ) * Complex.I) := by
            rw [hθb, ← h2]; ring
          have him_eq : ((x - (db.1.1 : ℂ)) * Complex.exp (((-θb : ℝ) : ℂ) * Complex.I)).im =
              -(O.r * Real.sin O.δ) := by
            rw [hrel, Complex.add_im, Complex.neg_im, him_a, hdiff_real, add_zero]
          have hsin_pos : 0 < Real.sin O.δ :=
            Real.sin_pos_of_pos_of_lt_pi O.hδ_pos (by linarith [O.hδ_lt_pi8, Real.pi_pos])
          nlinarith [O.hr_pos]
      · -- Distinct undirected edges: truncated segments separated by > 4 r δ
        obtain ⟨ya, hya, hxa_le⟩ := hpa.2.2
        obtain ⟨yb, hyb, hxb_le⟩ := hpb.2.2
        have hsep := O.hδ_trunc da.1.1 da.1.2 db.1.1 db.1.2 da.2 db.2 hsame ya hya yb hyb
        have htri : ‖ya - yb‖ ≤ ‖x - ya‖ + ‖x - yb‖ := by
          have : ya - yb = -(x - ya) + (x - yb) := by ring
          rw [this]; calc ‖-(x - ya) + (x - yb)‖ ≤ ‖-(x - ya)‖ + ‖x - yb‖ := norm_add_le _ _
            _ = ‖x - ya‖ + ‖x - yb‖ := by rw [norm_neg]
        nlinarith [O.hr_pos, O.hδ_pos]
    · -- Dart vs Corner
      let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
      let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
      have ha_eq : a = ⟨5 * ia.1 + 4, by have := ia.2; omega⟩ := Fin.ext (by dsimp [ia]; omega)
      rw [ha_eq] at hxa
      have hgt := (hdart_seg_props ia x hxa).1 (dartOf ib).1.2
      have hnext : (⟨(b.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨b.1 + 1, by have := b.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := b.2; omega))
      rw [hnext] at hxb
      have hi_eq : (⟨(b.1 + 1) / 5, by have := b.2; omega⟩ : Fin k) = ib := Fin.ext (by dsimp [ib]; omega)
      have hmod1 : (b.1 + 1) % 5 = b.1 % 5 + 1 := by omega
      have hq0 : q b = ((dartOf ib).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib : ℝ) : ℂ) * Complex.I) := rfl
      have hq1 : q ⟨b.1 + 1, by have := b.2; omega⟩ = ((dartOf ib).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib) - φOf ib : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hi_eq, hmod1, Nat.cast_add, Nat.cast_one]
        congr 3; push_cast; ring
      dsimp only [q] at hq0 hq1
      rw [hq0, hq1] at hxb
      have hlt := (chord_openSegment_ball_and_angle O.hr_pos (hφ_pos ib) (hφ_lt_pi2 ib) hxb).1
      linarith
    · -- Corner vs Dart
      let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
      let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
      have hb_eq : b = ⟨5 * ib.1 + 4, by have := ib.2; omega⟩ := Fin.ext (by dsimp [ib]; omega)
      rw [hb_eq] at hxb
      have hgt := (hdart_seg_props ib x hxb).1 (dartOf ia).1.2
      have hnext : (⟨(a.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨a.1 + 1, by have := a.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := a.2; omega))
      rw [hnext] at hxa
      have hi_eq : (⟨(a.1 + 1) / 5, by have := a.2; omega⟩ : Fin k) = ia := Fin.ext (by dsimp [ia]; omega)
      have hmod1 : (a.1 + 1) % 5 = a.1 % 5 + 1 := by omega
      have hq0 : q a = ((dartOf ia).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia : ℝ) : ℂ) * Complex.I) := rfl
      have hq1 : q ⟨a.1 + 1, by have := a.2; omega⟩ = ((dartOf ia).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia) - φOf ia : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hi_eq, hmod1, Nat.cast_add, Nat.cast_one]
        congr 3; push_cast; ring
      dsimp only [q] at hq0 hq1
      rw [hq0, hq1] at hxa
      have hlt := (chord_openSegment_ball_and_angle O.hr_pos (hφ_pos ia) (hφ_lt_pi2 ia) hxa).1
      linarith
    · -- Corner vs Corner
      let ia : Fin k := ⟨a.1 / 5, by have := a.2; omega⟩
      let ib : Fin k := ⟨b.1 / 5, by have := b.2; omega⟩
      have hna : (⟨(a.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨a.1 + 1, by have := a.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := a.2; omega))
      have hnb : (⟨(b.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨b.1 + 1, by have := b.2; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := b.2; omega))
      rw [hna] at hxa; rw [hnb] at hxb
      have hia : (⟨(a.1 + 1) / 5, by have := a.2; omega⟩ : Fin k) = ia := Fin.ext (by dsimp [ia]; omega)
      have hib : (⟨(b.1 + 1) / 5, by have := b.2; omega⟩ : Fin k) = ib := Fin.ext (by dsimp [ib]; omega)
      have hma1 : (a.1 + 1) % 5 = a.1 % 5 + 1 := by omega
      have hmb1 : (b.1 + 1) % 5 = b.1 % 5 + 1 := by omega
      have hqa0 : q a = ((dartOf ia).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia : ℝ) : ℂ) * Complex.I) := rfl
      have hqa1 : q ⟨a.1 + 1, by have := a.2; omega⟩ = ((dartOf ia).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf ia - O.δ - (a.1 % 5 : ℕ) * φOf ia) - φOf ia : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hia, hma1, Nat.cast_add, Nat.cast_one]; congr 3; push_cast; ring
      have hqb0 : q b = ((dartOf ib).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp (((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib : ℝ) : ℂ) * Complex.I) := rfl
      have hqb1 : q ⟨b.1 + 1, by have := b.2; omega⟩ = ((dartOf ib).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf ib - O.δ - (b.1 % 5 : ℕ) * φOf ib) - φOf ib : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]; simp only [hib, hmb1, Nat.cast_add, Nat.cast_one]; congr 3; push_cast; ring
      dsimp only [q] at hqa0 hqa1 hqb0 hqb1
      rw [hqa0, hqa1] at hxa; rw [hqb0, hqb1] at hxb
      obtain ⟨hlta, ψa, hψa, hdira⟩ := chord_openSegment_ball_and_angle O.hr_pos (hφ_pos ia) (hφ_lt_pi2 ia) hxa
      obtain ⟨hltb, ψb, hψb, hdirb⟩ := chord_openSegment_ball_and_angle O.hr_pos (hφ_pos ib) (hφ_lt_pi2 ib) hxb
      by_cases hv : (dartOf ia).1.2 = (dartOf ib).1.2
      · have hang_eq : ((ψa : ℝ) : Real.Angle) = ((ψb : ℝ) : Real.Angle) := by
          apply coe_angle_eq_of_exp_eq
          rw [← hdira, ← hdirb, hv]
        by_cases hi : ia = ib
        · have hdiv_eq : a.1 / 5 = b.1 / 5 := congr_arg Fin.val hi
          rw [hi] at hψa
          have hm_ne : a.1 % 5 ≠ b.1 % 5 := fun hm => hab (Fin.ext (by omega))
          -- Disjoint open intervals inside (θb - intAngle, θb) of width < 2π
          have hdiff_ne : ψa ≠ ψb := by
            rcases lt_or_gt_of_ne hm_ne with hlt | hgt
            · have hle : ((a.1 % 5 : ℕ) : ℝ) + 1 ≤ (b.1 % 5 : ℕ) := by exact_mod_cast (show a.1 % 5 + 1 ≤ b.1 % 5 by omega)
              nlinarith [hψa.1, hψb.2, hφ_pos ib]
            · have hle : ((b.1 % 5 : ℕ) : ℝ) + 1 ≤ (a.1 % 5 : ℕ) := by exact_mod_cast (show b.1 % 5 + 1 ≤ a.1 % 5 by omega)
              nlinarith [hψb.1, hψa.2, hφ_pos ib]
          have hwidth : |ψa - ψb| < 2 * Real.pi := by
            have ha4 : ((a.1 % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show a.1 % 5 ≤ 3 by omega)
            have hb4 : ((b.1 % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show b.1 % 5 ≤ 3 by omega)
            have h4φ : 4 * φOf ib < 2 * Real.pi := by linarith [hφ_lt_pi2 ib]
            rw [abs_lt]
            constructor <;> nlinarith [hψa.1, hψa.2, hψb.1, hψb.2, hφ_pos ib,
              Nat.cast_nonneg (α := ℝ) (a.1 % 5), Nat.cast_nonneg (α := ℝ) (b.1 % 5)]
          have hdiff0 : ((ψa - ψb : ℝ) : Real.Angle) = 0 := by
            rw [Real.Angle.coe_sub, hang_eq, sub_self]
          have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
          rw [abs_lt] at hwidth
          rcases lt_or_ge (ψa - ψb) 0 with hlt | hge
          · have hm : ψa - ψb + 2 * Real.pi ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
              ⟨by linarith, by linarith⟩
            have heq' : ((ψa - ψb + 2 * Real.pi : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle) := by
              rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]; exact hdiff0
            have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hm ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp heq'
            linarith
          · have hm : ψa - ψb ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨hge, by linarith⟩
            have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hm ⟨le_rfl, by linarith [Real.pi_pos]⟩).mp hdiff0
            exact hdiff_ne (sub_eq_zero.mp this)
        · have hma : ψa ∈ Set.Ioo (θbOf ia - S.intAngle (dartOf ia)) (θbOf ia) := by
            have ha3 : ((a.1 % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show a.1 % 5 ≤ 3 by omega)
            have h4φ : 4 * φOf ia = S.intAngle (dartOf ia) - 2 * O.δ := by dsimp [φOf]; ring
            exact ⟨by nlinarith [hψa.1, hφ_pos ia, O.hδ_pos],
                   by nlinarith [hψa.2, hφ_pos ia, O.hδ_pos, Nat.cast_nonneg (α := ℝ) (a.1 % 5)]⟩
          have hmb : ψb ∈ Set.Ioo (θbOf ib - S.intAngle (dartOf ib)) (θbOf ib) := by
            have hb3 : ((b.1 % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show b.1 % 5 ≤ 3 by omega)
            have h4φ : 4 * φOf ib = S.intAngle (dartOf ib) - 2 * O.δ := by dsimp [φOf]; ring
            exact ⟨by nlinarith [hψb.1, hφ_pos ib, O.hδ_pos],
                   by nlinarith [hψb.2, hφ_pos ib, O.hδ_pos, Nat.cast_nonneg (α := ℝ) (b.1 % 5)]⟩
          exact S.dart_same_dir_mem_sector hv (fun h => hi (S.faceDart_inj d₀ h)) hma hmb hang_eq
      · have hsep := O.hr_vsep (dartOf ia).1.2 (dartOf ib).1.2 hv
        have htri : ‖((dartOf ia).1.2 : ℂ) - ((dartOf ib).1.2 : ℂ)‖ ≤
            ‖x - ((dartOf ia).1.2 : ℂ)‖ + ‖x - ((dartOf ib).1.2 : ℂ)‖ := by
          have : ((dartOf ia).1.2 : ℂ) - ((dartOf ib).1.2 : ℂ) =
              -(x - ((dartOf ia).1.2 : ℂ)) + (x - ((dartOf ib).1.2 : ℂ)) := by ring
          rw [this]
          calc ‖-(x - ((dartOf ia).1.2 : ℂ)) + (x - ((dartOf ib).1.2 : ℂ))‖
              ≤ ‖-(x - ((dartOf ia).1.2 : ℂ))‖ + ‖x - ((dartOf ib).1.2 : ℂ)‖ := norm_add_le _ _
            _ = ‖x - ((dartOf ia).1.2 : ℂ)‖ + ‖x - ((dartOf ib).1.2 : ℂ)‖ := by rw [norm_neg]
        linarith [O.hr_pos]

/-- Any face orbit of a crossing-free straight-line graph has turning sum `≤ 2π`. -/
private lemma faceTurnSum_le_two_pi (S : StraightPlanarGraph) (d₀ : S.SPDart) :
    S.faceTurnSum d₀ ≤ 2 * Real.pi := by
  obtain ⟨O⟩ := S.exists_offsetParams
  let k := S.facePeriod d₀
  have hk2 : 2 ≤ k := S.two_le_facePeriod d₀
  have hkpos : 0 < k := by omega
  let N := 5 * k
  have hN3 : 3 ≤ N := by dsimp [N]; omega
  let q : Fin N → ℂ := S.offVert O d₀
  let dartOf : Fin k → S.SPDart := S.faceDart d₀
  let θbOf : Fin k → ℝ := fun i => ang0 (((dartOf i).1.1 : ℂ) - ((dartOf i).1.2 : ℂ))
  let φOf : Fin k → ℝ := fun i => (S.intAngle (dartOf i) - 2 * O.δ) / 4
  have hφ_pos : ∀ i : Fin k, 0 < φOf i := fun i => by
    dsimp only [φOf]; linarith [O.hδ_ang (dartOf i), O.hδ_pos]
  have hφ_lt_pi2 : ∀ i : Fin k, φOf i < Real.pi / 2 := fun i => by
    dsimp only [φOf]; linarith [S.intAngle_le_two_pi (dartOf i), O.hδ_pos]
  obtain ⟨hq_inj, hno_v, hdisj, hdart_seg_diff⟩ := S.offVert_props O d₀
  let offP : SimplePolygon :=
    { n := N, hn := hN3, verts := q, inj := hq_inj, no_vert_on_open := hno_v, disj_open := hdisj }
  -- Compute exact edge directions and turningSum of offP!
  have hoff_dir : ∀ (i : Fin k) (m : Fin 5),
      offP.dir ⟨5 * i.1 + m.1, by have := i.2; have := m.2; dsimp [offP, N]; omega⟩ =
        if m.1 < 4 then
          Complex.exp (((θbOf i - O.δ - (m.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I)
        else
          Complex.exp (((ang0 (((dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩).1.2 : ℂ) -
            ((dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩).1.1 : ℂ)) : ℝ) : ℂ) * Complex.I) := by
    intro i m
    dsimp only [SimplePolygon.dir, SimplePolygon.nextIdx]
    split_ifs with hm4
    · have hnext : (⟨(5 * i.1 + m.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨5 * i.1 + m.1 + 1, by have := i.2; dsimp [N]; omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by have := i.2; dsimp [N]; omega))
      change unitDir (q ⟨(5 * i.1 + m.1 + 1) % N, _⟩ - q ⟨5 * i.1 + m.1, _⟩) = _
      rw [hnext]
      have hdiv0 : (5 * i.1 + m.1) / 5 = i.1 := by omega
      have hmod0 : (5 * i.1 + m.1) % 5 = m.1 := by omega
      have hdiv1 : (5 * i.1 + m.1 + 1) / 5 = i.1 := by omega
      have hmod1 : (5 * i.1 + m.1 + 1) % 5 = m.1 + 1 := by omega
      have hq0 : q ⟨5 * i.1 + m.1, by have := i.2; have := m.2; dsimp [N]; omega⟩ =
          ((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
            Complex.exp (((θbOf i - O.δ - (m.1 : ℝ) * φOf i : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]
        have hi0 : (⟨(5 * i.1 + m.1) / 5, by have := i.2; have := m.2; omega⟩ : Fin k) = i := Fin.ext hdiv0
        simp only [hi0, hmod0]
      have hq1 : q ⟨5 * i.1 + m.1 + 1, by have := i.2; dsimp [N]; omega⟩ =
          ((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
            Complex.exp ((((θbOf i - O.δ - (m.1 : ℝ) * φOf i) - φOf i : ℝ) : ℂ) * Complex.I) := by
        dsimp only [q, offVert, θbOf, φOf, dartOf]
        have hi1 : (⟨(5 * i.1 + m.1 + 1) / 5, by have := i.2; omega⟩ : Fin k) = i := Fin.ext hdiv1
        simp only [hi1, hmod1, Nat.cast_add, Nat.cast_one]; congr 3; push_cast; ring
      rw [hq0, hq1]
      have hsub : (((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
          Complex.exp ((((θbOf i - O.δ - (m.1 : ℝ) * φOf i) - φOf i : ℝ) : ℂ) * Complex.I)) -
          (((dartOf i).1.2 : ℂ) + (O.r : ℂ) *
            Complex.exp (((θbOf i - O.δ - (m.1 : ℝ) * φOf i : ℝ) : ℂ) * Complex.I)) =
          (O.r : ℂ) * Complex.exp ((((θbOf i - O.δ - (m.1 : ℝ) * φOf i) - φOf i : ℝ) : ℂ) * Complex.I) -
          (O.r : ℂ) * Complex.exp (((θbOf i - O.δ - (m.1 : ℝ) * φOf i : ℝ) : ℂ) * Complex.I) := by ring
      rw [hsub]
      exact chord_unitDir O.hr_pos (hφ_pos i) (by linarith [hφ_lt_pi2 i, Real.pi_pos])
    · have hm_eq : m.1 = 4 := by have := m.2; omega
      change unitDir (q ⟨(5 * i.1 + m.1 + 1) % N, _⟩ - q ⟨5 * i.1 + m.1, _⟩) = _
      simp only [hm_eq]
      rw [hdart_seg_diff i]
      let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
      have hL := O.hr_vsep dn.1.2 dn.1.1 (S.G.ne_of_adj dn.2).symm
      have hscale : 0 < ‖(dn.1.2 : ℂ) - (dn.1.1 : ℂ)‖ - 2 * O.r * Real.cos O.δ := by
        nlinarith [Real.cos_le_one O.δ, O.hr_pos]
      rw [unitDir_smul_pos hscale]
      unfold unitDir
      rw [norm_exp_mul_I, Complex.ofReal_one, div_one]
  -- Compute turningSum offP = faceTurnSum S d₀
  have hturn_eq : offP.turningSum = S.faceTurnSum d₀ := by
    dsimp only [SimplePolygon.turningSum, faceTurnSum]
    let eIdx : Fin k × Fin 5 ≃ Fin offP.n :=
      { toFun := fun p => ⟨5 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; show 5 * p.1.1 + p.2.1 < 5 * k; omega⟩
        invFun := fun j => (⟨j.1 / 5, by have hj : j.1 < 5 * k := j.2; omega⟩,
          ⟨j.1 % 5, Nat.mod_lt _ (by norm_num)⟩)
        left_inv := fun ⟨i, m⟩ => Prod.ext (Fin.ext (by have := m.2; dsimp only; omega))
          (Fin.ext (by have := m.2; dsimp only; omega))
        right_inv := fun j => Fin.ext (by dsimp only; omega) }
    rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Sum of 5 turning angles at corner i equals π - intAngle (dartOf i)
    rw [Fin.sum_univ_five]
    have hturn_m : ∀ (m : Fin 5),
        offP.turnAngle (eIdx (i, m)) =
          if m.1 = 0 then Real.pi / 2 - O.δ - φOf i / 2
          else if m.1 < 4 then -φOf i
          else Real.pi / 2 - O.δ - φOf i / 2 := by
      intro m
      dsimp only [SimplePolygon.turnAngle]
      have hdir_cur := hoff_dir i m
      change Complex.arg (offP.dir (eIdx (i, m)) / offP.dir (offP.prevIdx (eIdx (i, m)))) = _
      by_cases hm0 : m.1 = 0
      · -- prev is dart segment of prev(i) (m = 4), cur is chord 0
        let iprev : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hkpos⟩
        have hprev_eq : offP.prevIdx (eIdx (i, m)) = eIdx (iprev, ⟨4, by norm_num⟩) := by
          ext
          dsimp only [SimplePolygon.prevIdx, eIdx, Equiv.coe_fn_mk, iprev, offP, N]
          rw [hm0, add_zero]
          have hi2 := i.2
          by_cases hi0 : i.1 = 0
          · rw [hi0, show 0 + 5 * k - 1 = 5 * k - 1 by omega,
                Nat.mod_eq_of_lt (by omega : 5 * k - 1 < 5 * k),
                show 0 + k - 1 = k - 1 by omega,
                Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
          · have h1 : (5 * i.1 + 5 * k - 1) % (5 * k) = 5 * i.1 - 1 := by
              rw [show 5 * i.1 + 5 * k - 1 = (5 * i.1 - 1) + 5 * k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : (i.1 + k - 1) % k = i.1 - 1 := by
              rw [show i.1 + k - 1 = (i.1 - 1) + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, h2]; omega
        have hiprev_next : (⟨(iprev.1 + 1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = i := by
          ext; dsimp only [iprev]
          have hi2 := i.2
          by_cases hi0 : i.1 = 0
          · rw [hi0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k),
              show k - 1 + 1 = k by omega, Nat.mod_self]
          · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i.1 - 1 < k), show i.1 - 1 + 1 = i.1 by omega,
              Nat.mod_eq_of_lt hi2]
        rw [hprev_eq]
        dsimp only [eIdx, Equiv.coe_fn_mk]
        rw [hdir_cur, hoff_dir iprev ⟨4, by norm_num⟩]
        simp only [hm0, show (0 : ℕ) < 4 by norm_num, lt_irrefl, ↓reduceIte, Nat.cast_zero,
          zero_mul, sub_zero, hiprev_next]
        rw [← Complex.exp_sub]
        have hang_prev : ((ang0 (((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ)) : ℝ) : Real.Angle) =
            ((θbOf i + Real.pi : ℝ) : Real.Angle) := by
          have hneg : ((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ) =
              -(((dartOf i).1.1 : ℂ) - ((dartOf i).1.2 : ℂ)) := by ring
          dsimp only [θbOf]; rw [hneg]
          exact ang0_neg_coe_angle (S.adj_ne_coe (dartOf i).2.symm)
        have hexp : Complex.exp (((θbOf i - O.δ - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I -
            ((ang0 (((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ)) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((Real.pi / 2 - O.δ - φOf i / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [show ((θbOf i - O.δ - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I -
              ((ang0 (((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ)) : ℝ) : ℂ) * Complex.I =
              (((θbOf i - O.δ - φOf i / 2 - Real.pi / 2 -
                ang0 (((dartOf i).1.2 : ℂ) - ((dartOf i).1.1 : ℂ)) : ℝ) : ℂ) * Complex.I) by
            push_cast; ring]
          apply exp_eq_exp_of_coe_angle_eq
          rw [Real.Angle.coe_sub, hang_prev]
          have h2pi : ((θbOf i - O.δ - φOf i / 2 - Real.pi / 2 : ℝ) : Real.Angle) -
              ((θbOf i + Real.pi : ℝ) : Real.Angle) =
              ((Real.pi / 2 - O.δ - φOf i / 2 - 2 * Real.pi : ℝ) : Real.Angle) := by
            rw [← Real.Angle.coe_sub]; congr 1; ring
          rw [h2pi, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
        rw [hexp]
        exact arg_exp_mul_I_of_mem_Ioc (by linarith [O.hδ_lt_pi8, hφ_lt_pi2 i, Real.pi_pos])
          (by linarith [O.hδ_pos, hφ_pos i, Real.pi_pos])
      · -- m ≥ 1: prev is eIdx (i, m - 1)
        have hm_pos : 1 ≤ m.1 := by omega
        let mprev : Fin 5 := ⟨m.1 - 1, by have := m.2; omega⟩
        have hprev_eq : offP.prevIdx (eIdx (i, m)) = eIdx (i, mprev) := by
          ext
          dsimp only [SimplePolygon.prevIdx, eIdx, Equiv.coe_fn_mk, mprev, offP, N]
          have hi2 := i.2; have hm2 := m.2
          rw [show 5 * i.1 + m.1 + 5 * k - 1 = (5 * i.1 + (m.1 - 1)) + 5 * k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev_eq]
        dsimp only [eIdx, Equiv.coe_fn_mk]
        rw [hdir_cur, hoff_dir i mprev]
        have hmprev4 : mprev.1 < 4 := by dsimp [mprev]; have := m.2; omega
        rw [ite_eq_left hmprev4, ite_eq_right hm0]
        by_cases hm4 : m.1 < 4
        · rw [ite_eq_left hm4, ite_eq_left hm4, ← Complex.exp_sub]
          have hexp : ((θbOf i - O.δ - (m.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I -
              ((θbOf i - O.δ - (mprev.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I =
              ((-φOf i : ℝ) : ℂ) * Complex.I := by
            have hcast : ((mprev.1 : ℕ) : ℝ) = (m.1 : ℝ) - 1 := by
              dsimp [mprev]; rw [Nat.cast_sub hm_pos, Nat.cast_one]
            rw [hcast]; push_cast; ring
          rw [hexp]
          exact arg_exp_mul_I_of_mem_Ioc (by linarith [hφ_lt_pi2 i, Real.pi_pos])
            (by linarith [hφ_pos i, Real.pi_pos])
        · have hm_eq : m.1 = 4 := by have := m.2; omega
          have hmprev_eq : mprev.1 = 3 := by dsimp [mprev]; omega
          rw [ite_eq_right hm4, ite_eq_right hm4, ← Complex.exp_sub]
          let dn := dartOf ⟨(i.1 + 1) % k, Nat.mod_lt _ hkpos⟩
          have hdn : dn = S.faceNext (dartOf i) := (S.faceDart_succ d₀ i).symm
          have hang_dn : ((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) : ℝ) : Real.Angle) =
              ((θbOf i - S.intAngle (dartOf i) : ℝ) : Real.Angle) := by
            have hv : dn.1.1 = (dartOf i).1.2 := by rw [hdn]; rfl
            have hw : dn.1.2 = (S.rotCW (dartOf i).1.2 ⟨(dartOf i).1.1, (dartOf i).2.symm⟩).1 := by
              rw [hdn]; rfl
            rw [hv, hw]; exact (S.intAngle_coe_angle (dartOf i)).symm
          have hexp : Complex.exp (((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) : ℝ) : ℂ) * Complex.I -
              ((θbOf i - O.δ - (mprev.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((Real.pi / 2 - O.δ - φOf i / 2 : ℝ) : ℂ) * Complex.I) := by
            rw [show ((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) : ℝ) : ℂ) * Complex.I -
                ((θbOf i - O.δ - (mprev.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I =
                (((ang0 ((dn.1.2 : ℂ) - (dn.1.1 : ℂ)) -
                  (θbOf i - O.δ - (mprev.1 : ℝ) * φOf i - φOf i / 2 - Real.pi / 2) : ℝ) : ℂ) * Complex.I) by
              push_cast; ring]
            apply exp_eq_exp_of_coe_angle_eq
            rw [Real.Angle.coe_sub, hang_dn, ← Real.Angle.coe_sub, hmprev_eq]
            congr 1; dsimp only [φOf]; push_cast; ring
          rw [hexp]
          exact arg_exp_mul_I_of_mem_Ioc (by linarith [O.hδ_lt_pi8, hφ_lt_pi2 i, Real.pi_pos])
            (by linarith [O.hδ_pos, hφ_pos i, Real.pi_pos])
    simp only [hturn_m]
    norm_num
    dsimp only [φOf]; ring
  rcases SimplePolygon.hopf_umlaufsatz_polygon offP with hpos | hneg
  · linarith
  · linarith [Real.pi_pos]

/-- **Discrete Gauss–Bonnet Planar Edge Bound for Subdivided Simple Graphs:**
If `S` is a crossing-free straight-line graph whose non-original vertices all have degree 2,
with total original degree `2 * Eorig`, and every face cycle with `< 3` darts starting in `Vorig`
has non-positive turning sum, then `Eorig ≤ 3 * Vorig.card`. -/
private theorem subdiv_card_edges_le (S : StraightPlanarGraph)
    (Vorig : Finset S.V) (Eorig : ℕ)
    (hdeg_bend : ∀ v : S.V, v ∉ Vorig → S.deg v = 2)
    (hsum_orig : ∑ v ∈ Vorig, S.deg v = 2 * Eorig)
    (hsmall_face : ∀ d₀ : S.SPDart,
      ((Finset.univ : Finset (Fin (S.facePeriod d₀))).filter fun i =>
        (S.faceDart d₀ i).1.1 ∈ Vorig).card < 3 →
      S.faceTurnSum d₀ ≤ 0) :
    Eorig ≤ 3 * Vorig.card := by
  classical
  -- Partition SPDart S into face cycles via SameCycle.setoid
  let : Setoid S.SPDart := Equiv.Perm.SameCycle.setoid S.faceNext
  let Faces := Quotient (Equiv.Perm.SameCycle.setoid S.faceNext)
  -- For any f : Faces, pick a representative d₀ and show the fiber {d | ⟦d⟧ = f} ≃ Fin (facePeriod d₀)
  let hfiber_equiv : ∀ f : Faces,
      let d₀ := Quotient.out f
      { d : S.SPDart // Quotient.mk _ d = f } ≃ Fin (S.facePeriod d₀) := fun f => by
    let d₀ := Quotient.out f
    have hd₀ : Quotient.mk _ d₀ = f := Quotient.out_eq f
    let g : Fin (S.facePeriod d₀) → { d : S.SPDart // Quotient.mk _ d = f } := fun i =>
      ⟨S.faceDart d₀ i, by
        rw [← hd₀]
        exact Quotient.sound (Equiv.Perm.SameCycle.symm
          ⟨(i.1 : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl⟩)⟩
    have hbij : Function.Bijective g := by
      refine ⟨fun i j hij => S.faceDart_inj d₀ (congr_arg Subtype.val hij), fun ⟨d, hd⟩ => ?_⟩
      have hsc : S.faceNext.SameCycle d₀ d := Quotient.exact (hd₀.trans hd.symm)
      obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      let r : Fin (S.facePeriod d₀) := ⟨n % S.facePeriod d₀, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩
      refine ⟨r, Subtype.ext ?_⟩
      dsimp only [g, faceDart, r, facePeriod]
      rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
      exact hn
    exact (Equiv.ofBijective g hbij).symm
  -- Helper: sum of any function over SPDart S equals sum over Faces of cycle sums
  have hsum_faces : ∀ (F : S.SPDart → ℝ),
      ∑ d : S.SPDart, F d =
        ∑ f : Faces, ∑ i : Fin (S.facePeriod (Quotient.out f)), F (S.faceDart (Quotient.out f) i) := by
    intro F
    rw [← Fintype.sum_fiberwise (fun d : S.SPDart => (Quotient.mk _ d : Faces)) F]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Equiv.sum_comp (hfiber_equiv f).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [hfiber_equiv, Equiv.symm_symm]
    rfl
  -- Lower bound: ∑ d, (π - intAngle d) ≥ 2π * (Eorig - Vorig.card)
  have hsum_deg_all : Fintype.card S.SPDart = 2 * Eorig + 2 * (Fintype.card S.V - Vorig.card) := by
    rw [S.card_SPDart_eq_sum_deg]
    have hsplit : ∑ v : S.V, S.deg v = ∑ v ∈ Vorig, S.deg v + ∑ v ∈ Vorigᶜ, S.deg v := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit, hsum_orig]
    have hcompl : ∑ v ∈ Vorigᶜ, S.deg v = 2 * (Fintype.card S.V - Vorig.card) := by
      have h2 : ∑ v ∈ Vorigᶜ, S.deg v = ∑ _v ∈ Vorigᶜ, 2 :=
        Finset.sum_congr rfl fun v hv => hdeg_bend v (Finset.mem_compl.mp hv)
      rw [h2, Finset.sum_const, smul_eq_mul, Finset.card_compl, mul_comm]
    rw [hcompl]
  have hnoniso_le : ((Finset.univ : Finset S.V).filter fun v => 0 < S.deg v).card ≤ Fintype.card S.V := by
    simpa using Finset.card_filter_le (Finset.univ : Finset S.V) (fun v => 0 < S.deg v)
  have hcard_le : Vorig.card ≤ Fintype.card S.V := Finset.card_le_univ Vorig
  have hlower : 2 * Real.pi * ((Eorig : ℝ) - (Vorig.card : ℝ)) ≤
      ∑ d : S.SPDart, (Real.pi - S.intAngle d) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      S.sum_intAngle_all, hsum_deg_all]
    have hsub : ((Fintype.card S.V - Vorig.card : ℕ) : ℝ) =
        (Fintype.card S.V : ℝ) - (Vorig.card : ℝ) := Nat.cast_sub hcard_le
    have hni : (((Finset.univ : Finset S.V).filter fun v => 0 < S.deg v).card : ℝ) ≤
        (Fintype.card S.V : ℝ) := by exact_mod_cast hnoniso_le
    push_cast
    rw [hsub]
    nlinarith [Real.pi_pos]
  -- Upper bound: ∑ f, faceTurnSum f ≤ (2π / 3) * (2 * Eorig)
  have hstart_sum : ∑ f : Faces,
      (((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
        (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card : ℝ) = (2 * Eorig : ℝ) := by
    have h1 := hsum_faces (fun d => if d.1.1 ∈ Vorig then (1 : ℝ) else 0)
    have hrhs : ∀ f : Faces,
        ∑ i : Fin (S.facePeriod (Quotient.out f)),
          (if (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig then (1 : ℝ) else 0) =
        (((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
          (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card : ℝ) := fun f => by
      rw [Finset.sum_boole]
    simp_rw [hrhs] at h1
    rw [← h1]
    -- Count darts d with d.1.1 ∈ Vorig = ∑ v ∈ Vorig, deg v = 2 * Eorig
    let e : S.SPDart ≃ Σ v : S.V, {w : S.V // S.G.Adj v w} :=
      { toFun := fun d => ⟨d.1.1, ⟨d.1.2, d.2⟩⟩
        invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
    have hinner : ∀ v : S.V,
        ∑ w : {w : S.V // S.G.Adj v w}, (if (e.symm ⟨v, w⟩).1.1 ∈ Vorig then (1 : ℝ) else 0) =
          if v ∈ Vorig then (S.deg v : ℝ) else 0 := by
      intro v
      change ∑ _w : {w : S.V // S.G.Adj v w}, (if v ∈ Vorig then (1 : ℝ) else 0) = _
      split_ifs with hv
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        dsimp only [deg, nbrFinset]
        rw [← Fintype.card_coe]
        let ev : {w : S.V // S.G.Adj v w} ≃ {w : S.V // w ∈ S.G.neighborFinset v} :=
          { toFun := fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩
            invFun := fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact_mod_cast Fintype.card_congr ev
      · simp
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact_mod_cast hsum_orig
  have hupper : ∑ d : S.SPDart, (Real.pi - S.intAngle d) ≤
      (2 * Real.pi / 3) * (2 * Eorig : ℝ) := by
    rw [hsum_faces (fun d => Real.pi - S.intAngle d)]
    calc ∑ f : Faces, S.faceTurnSum (Quotient.out f)
        ≤ ∑ f : Faces, (2 * Real.pi / 3) *
            (((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
              (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card : ℝ) := by
          refine Finset.sum_le_sum fun f _ => ?_
          set cnt := ((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
            (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card
          by_cases hlt : cnt < 3
          · have hle0 := hsmall_face (Quotient.out f) hlt
            have hnn : 0 ≤ (2 * Real.pi / 3) * (cnt : ℝ) := by positivity
            linarith
          · have hge3 : (3 : ℝ) ≤ (cnt : ℝ) := by exact_mod_cast (show 3 ≤ cnt by omega)
            have hle := S.faceTurnSum_le_two_pi (Quotient.out f)
            nlinarith [Real.pi_pos]
      _ = (2 * Real.pi / 3) * ∑ f : Faces,
            (((Finset.univ : Finset (Fin (S.facePeriod (Quotient.out f)))).filter fun i =>
              (S.faceDart (Quotient.out f) i).1.1 ∈ Vorig).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (2 * Real.pi / 3) * (2 * Eorig : ℝ) := by rw [hstart_sum]
  have hreal : (Eorig : ℝ) ≤ 3 * (Vorig.card : ℝ) := by
    have hcomb : 2 * Real.pi * ((Eorig : ℝ) - (Vorig.card : ℝ)) ≤
        (2 * Real.pi / 3) * (2 * Eorig : ℝ) := hlower.trans hupper
    nlinarith [Real.pi_pos]
  exact_mod_cast hreal

end StraightPlanarGraph

/-! ### Part 4: Good Drawings and the Crossing Lemma -/

/-- Strict lexicographic order on `ℂ`, used to canonically orient undirected edges. -/
private def cLt (a b : ℂ) : Prop :=
  a.re < b.re ∨ (a.re = b.re ∧ a.im < b.im)

private lemma cLt_irrefl (a : ℂ) : ¬cLt a a := by
  rintro (h | ⟨_, h⟩) <;> linarith

private lemma cLt_asymm {a b : ℂ} (h : cLt a b) : ¬cLt b a := by
  rcases h with h1 | ⟨h1, h2⟩ <;> rintro (h3 | ⟨h3, h4⟩) <;> linarith

private lemma cLt_total {a b : ℂ} (hne : a ≠ b) : cLt a b ∨ cLt b a := by
  rcases lt_trichotomy a.re b.re with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy a.im b.im with hlt | him | hgt
    · exact Or.inl (Or.inr ⟨heq, hlt⟩)
    · exact (hne (Complex.ext heq him)).elim
    · exact Or.inr (Or.inr ⟨heq.symm, hgt⟩)
  · exact Or.inr (Or.inl hgt)

/-- 2D cross product of two complex vectors. -/
private def cross2 (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

private lemma cross2_self (u : ℂ) : cross2 u u = 0 := by
  dsimp only [cross2]; ring

private lemma cross2_neg_left (u v : ℂ) : cross2 (-u) v = -cross2 u v := by
  dsimp only [cross2]; simp; ring

private lemma cross2_neg_right (u v : ℂ) : cross2 u (-v) = -cross2 u v := by
  dsimp only [cross2]; simp; ring

private lemma cross2_antisymm (u v : ℂ) : cross2 u v = -cross2 v u := by
  dsimp only [cross2]; ring

private lemma cross2_add_left (u₁ u₂ v : ℂ) : cross2 (u₁ + u₂) v = cross2 u₁ v + cross2 u₂ v := by
  dsimp only [cross2]; simp; ring

private lemma cross2_add_right (u v₁ v₂ : ℂ) : cross2 u (v₁ + v₂) = cross2 u v₁ + cross2 u v₂ := by
  dsimp only [cross2]; simp; ring

private lemma cross2_smul_left (c : ℝ) (u v : ℂ) : cross2 ((c : ℂ) * u) v = c * cross2 u v := by
  dsimp only [cross2]; simp; ring

private lemma cross2_smul_right (c : ℝ) (u v : ℂ) : cross2 u ((c : ℂ) * v) = c * cross2 u v := by
  dsimp only [cross2]; simp; ring

/-- Two non-parallel lines intersect in at most one point. -/
private lemma eq_of_mem_lines_cross2_ne {a₁ b₁ a₂ b₂ x y : ℂ}
    (hcr : cross2 (b₁ - a₁) (b₂ - a₂) ≠ 0)
    (hx1 : ∃ t : ℝ, x = a₁ + (t : ℂ) * (b₁ - a₁))
    (hy1 : ∃ t : ℝ, y = a₁ + (t : ℂ) * (b₁ - a₁))
    (hx2 : ∃ s : ℝ, x = a₂ + (s : ℂ) * (b₂ - a₂))
    (hy2 : ∃ s : ℝ, y = a₂ + (s : ℂ) * (b₂ - a₂)) : x = y := by
  obtain ⟨tx, rfl⟩ := hx1
  obtain ⟨ty, rfl⟩ := hy1
  obtain ⟨sx, hsx⟩ := hx2
  obtain ⟨sy, hsy⟩ := hy2
  have hdiff : ((tx - ty : ℝ) : ℂ) * (b₁ - a₁) = ((sx - sy : ℝ) : ℂ) * (b₂ - a₂) := by
    push_cast; linear_combination hsx - hsy
  have h0 : cross2 (((tx - ty : ℝ) : ℂ) * (b₁ - a₁)) (b₂ - a₂) = 0 := by
    rw [hdiff, cross2_smul_left, cross2_self, mul_zero]
  rw [cross2_smul_left] at h0
  have htx : tx - ty = 0 := (mul_eq_zero.mp h0).resolve_right hcr
  have : tx = ty := sub_eq_zero.mp htx
  rw [this]

private lemma mem_openSegment_iff_param {a b x : ℂ} :
    x ∈ openSegment ℝ a b ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = a + (t : ℂ) * (b - a) := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t, ht, by linarith, ?_⟩
    have hs' : s = 1 - t := by linarith
    rw [hs']
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring

private lemma mem_segment_iff_param {a b x : ℂ} :
    x ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = a + (t : ℂ) * (b - a) := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t, ht, by linarith, ?_⟩
    have hs' : s = 1 - t := by linarith
    rw [hs']
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-- Canonically oriented edges of a simple graph on a finite set `V ⊂ ℂ`. -/
private abbrev CanonEdge {V : Finset ℂ} (H : SimpleGraph V) : Type :=
  { p : V × V // H.Adj p.1 p.2 ∧ cLt (p.1 : ℂ) (p.2 : ℂ) }

open scoped Classical in
private lemma card_canonEdge_eq_card_edgeFinset {V : Finset ℂ} (H : SimpleGraph V) :
    Fintype.card (CanonEdge H) = H.edgeFinset.card := by
  rw [← Fintype.card_coe]
  let f : CanonEdge H → { e : Sym2 V // e ∈ H.edgeFinset } :=
    fun e => ⟨s(e.1.1, e.1.2), H.mem_edgeFinset.mpr e.2.1⟩
  have hinj : Function.Injective f := by
    intro e₁ e₂ h
    have hsym : s(e₁.1.1, e₁.1.2) = s(e₂.1.1, e₂.1.2) := congr_arg Subtype.val h
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso
      have hc1 := e₁.2.2
      have hc2 := e₂.2.2
      rw [h1, h2] at hc1
      exact cLt_asymm hc1 hc2
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := H.mem_edgeFinset.mp he
      have hne : (u : ℂ) ≠ (v : ℂ) := fun h => H.ne_of_adj hadj (Subtype.ext h)
      rcases cLt_total hne with hlt | hgt
      · exact ⟨⟨(u, v), hadj, hlt⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(v, u), hadj.symm, hgt⟩, Subtype.ext (Sym2.eq_swap)⟩
  exact Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

/-- A simple polygonal arc from `a` to `b` in `ℂ`. -/
private structure PolyArc (a b : ℂ) where
  k : ℕ
  hk : 1 ≤ k
  pts : Fin (k + 1) → ℂ
  hstart : pts ⟨0, by omega⟩ = a
  hend : pts ⟨k, by omega⟩ = b
  hinj : Function.Injective pts
  hno_pt_on_seg : ∀ (i : Fin k) (j : Fin (k + 1)),
    pts j ∉ openSegment ℝ (pts ⟨i.1, by omega⟩) (pts ⟨i.1 + 1, by omega⟩)
  hdisj_seg : ∀ (i j : Fin k), i ≠ j →
    Disjoint (openSegment ℝ (pts ⟨i.1, by omega⟩) (pts ⟨i.1 + 1, by omega⟩))
             (openSegment ℝ (pts ⟨j.1, by omega⟩) (pts ⟨j.1 + 1, by omega⟩))

namespace PolyArc

private def segStart {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) : ℂ :=
  A.pts ⟨i.1, by omega⟩

private def segEnd {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) : ℂ :=
  A.pts ⟨i.1 + 1, by omega⟩

private def segOpen {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) : Set ℂ :=
  openSegment ℝ (A.segStart i) (A.segEnd i)

private def segClosed {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) : Set ℂ :=
  segment ℝ (A.segStart i) (A.segEnd i)

private def isBend {a b : ℂ} (A : PolyArc a b) (j : Fin (A.k + 1)) : Prop :=
  0 < j.1 ∧ j.1 < A.k

private lemma seg_ne {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) :
    A.segStart i ≠ A.segEnd i := by
  intro h
  have := A.hinj h
  have hval := congr_arg Fin.val this
  dsimp at hval
  omega

private lemma a_ne_b {a b : ℂ} (A : PolyArc a b) : a ≠ b := by
  intro h
  have hval := congr_arg Fin.val (A.hinj (A.hstart.trans (h.trans A.hend.symm)))
  dsimp at hval
  have := A.hk; omega

end PolyArc

/-- A polygonal drawing of a simple graph `H` on `V ⊂ ℂ` in which vertices and bend vertices
are pairwise disjoint and avoid all open segments, and any two intersecting open segments of
distinct edges cross transversely (`cross2 ≠ 0`). -/
private structure GoodDrawing (V : Finset ℂ) (H : SimpleGraph V) where
  arc : (e : CanonEdge H) → PolyArc (e.1.1 : ℂ) (e.1.2 : ℂ)
  hvert_not_bend : ∀ (e : CanonEdge H) (j : Fin ((arc e).k + 1)),
    (arc e).isBend j → (arc e).pts j ∉ (V : Set ℂ)
  hvert_not_seg : ∀ (e : CanonEdge H) (i : Fin (arc e).k) (v : V),
    (v : ℂ) ∉ (arc e).segOpen i
  hbend_disj : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ →
    ∀ (j₁ : Fin ((arc e₁).k + 1)) (j₂ : Fin ((arc e₂).k + 1)),
      (arc e₁).isBend j₁ → (arc e₂).isBend j₂ → (arc e₁).pts j₁ ≠ (arc e₂).pts j₂
  hbend_not_seg : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ →
    ∀ (j₁ : Fin ((arc e₁).k + 1)) (i₂ : Fin (arc e₂).k),
      (arc e₁).isBend j₁ → (arc e₁).pts j₁ ∉ (arc e₂).segOpen i₂
  hseg_transverse : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ →
    ∀ (i₁ : Fin (arc e₁).k) (i₂ : Fin (arc e₂).k),
      ((arc e₁).segOpen i₁ ∩ (arc e₂).segOpen i₂).Nonempty →
      cross2 ((arc e₁).segEnd i₁ - (arc e₁).segStart i₁)
             ((arc e₂).segEnd i₂ - (arc e₂).segStart i₂) ≠ 0

namespace GoodDrawing

open scoped Classical

private noncomputable def segCrossCount {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) : ℕ :=
  ((Finset.univ : Finset (Fin (D.arc e₁).k × Fin (D.arc e₂).k)).filter fun p =>
    ((D.arc e₁).segOpen p.1 ∩ (D.arc e₂).segOpen p.2).Nonempty).card

private lemma segCrossCount_comm {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) :
    D.segCrossCount e₁ e₂ = D.segCrossCount e₂ e₁ := by
  dsimp only [segCrossCount]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [Set.inter_comm]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rwa [Set.inter_comm]

private noncomputable def ordCrossings {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) : ℕ :=
  ∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
    D.segCrossCount e₁ e₂

private lemma ordCrossings_eq_zero_iff {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) :
    D.ordCrossings = 0 ↔
      ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ →
        ∀ (i₁ : Fin (D.arc e₁).k) (i₂ : Fin (D.arc e₂).k),
          Disjoint ((D.arc e₁).segOpen i₁) ((D.arc e₂).segOpen i₂) := by
  dsimp only [ordCrossings, segCrossCount]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, Finset.mem_erase,
    and_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h e₁ e₂ hne i₁ i₂
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact h e₁ e₂ hne.symm (x := (i₁, i₂)) ⟨z, hz1, hz2⟩
  · intro h e₁ e₂ hne p ⟨z, hz1, hz2⟩
    exact Set.disjoint_left.mp (h e₁ e₂ hne.symm p.1 p.2) hz1 hz2

/-- Subdivided vertex set of a `GoodDrawing`: original vertices plus all arc vertices. -/
private noncomputable def subdivV {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) : Finset ℂ :=
  V ∪ (Finset.univ : Finset (CanonEdge H)).biUnion fun e =>
    (Finset.univ : Finset (Fin ((D.arc e).k + 1))).image (D.arc e).pts

private lemma subdivV_superset {V : Finset ℂ} {H : SimpleGraph V} (D : GoodDrawing V H) :
    V ⊆ D.subdivV := Finset.subset_union_left

private lemma pt_mem_subdivV {V : Finset ℂ} {H : SimpleGraph V} (D : GoodDrawing V H)
    (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)) : (D.arc e).pts j ∈ D.subdivV :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)

private lemma bend_of_mem_subdivV_not_V {V : Finset ℂ} {H : SimpleGraph V} (D : GoodDrawing V H)
    {z : ℂ} (hz : z ∈ D.subdivV) (hzV : z ∉ V) :
    ∃ (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)), (D.arc e).isBend j ∧ (D.arc e).pts j = z := by
  rcases Finset.mem_union.mp hz with h | h
  · exact (hzV h).elim
  · rcases Finset.mem_biUnion.mp h with ⟨e, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨j, _, rfl⟩
    refine ⟨e, j, ?_, rfl⟩
    constructor
    · by_contra hle; push Not at hle
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj0, (D.arc e).hstart] at hzV
      exact hzV e.1.1.2
    · by_contra hge; push Not at hge
      have hjk : j = ⟨(D.arc e).k, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
      rw [hjk, (D.arc e).hend] at hzV
      exact hzV e.1.2.2

private lemma seg_endpoints_uniq {V : Finset ℂ} {H : SimpleGraph V} (D : GoodDrawing V H)
    (e₁ e₂ : CanonEdge H) (i₁ : Fin (D.arc e₁).k) (i₂ : Fin (D.arc e₂).k)
    (heq : ({(D.arc e₁).segStart i₁, (D.arc e₁).segEnd i₁} : Set ℂ) =
      ({(D.arc e₂).segStart i₂, (D.arc e₂).segEnd i₂} : Set ℂ)) :
    e₁ = e₂ ∧ i₁.1 = i₂.1 := by
  have hmem_s : (D.arc e₁).segStart i₁ = (D.arc e₂).segStart i₂ ∨
      (D.arc e₁).segStart i₁ = (D.arc e₂).segEnd i₂ := by
    have : (D.arc e₁).segStart i₁ ∈ ({(D.arc e₂).segStart i₂, (D.arc e₂).segEnd i₂} : Set ℂ) := by
      rw [← heq]; left; rfl
    simpa using this
  have hmem_e : (D.arc e₁).segEnd i₁ = (D.arc e₂).segStart i₂ ∨
      (D.arc e₁).segEnd i₁ = (D.arc e₂).segEnd i₂ := by
    have : (D.arc e₁).segEnd i₁ ∈ ({(D.arc e₂).segStart i₂, (D.arc e₂).segEnd i₂} : Set ℂ) := by
      rw [← heq]; right; rfl
    simpa using this
  have he_eq : e₁ = e₂ := by
    by_contra hne
    by_cases hb1 : (D.arc e₁).isBend ⟨i₁.1, by omega⟩
    · rcases hmem_s with h | h
      · by_cases hb2 : (D.arc e₂).isBend ⟨i₂.1, by omega⟩
        · exact D.hbend_disj e₁ e₂ hne _ _ hb1 hb2 h
        · have hV2 : (D.arc e₂).segStart i₂ ∈ (V : Set ℂ) := by
            dsimp only [PolyArc.isBend] at hb2
            have hi2 : i₂.1 = 0 := by have := i₂.2; omega
            have : (⟨i₂.1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨0, by omega⟩ := Fin.ext hi2
            dsimp only [PolyArc.segStart]; rw [this, (D.arc e₂).hstart]; exact e₂.1.1.2
          exact D.hvert_not_bend e₁ _ hb1 (by change (D.arc e₁).segStart i₁ ∈ (V : Set ℂ); rw [h]; exact hV2)
      · by_cases hb2 : (D.arc e₂).isBend ⟨i₂.1 + 1, by omega⟩
        · exact D.hbend_disj e₁ e₂ hne _ _ hb1 hb2 h
        · have hV2 : (D.arc e₂).segEnd i₂ ∈ (V : Set ℂ) := by
            dsimp only [PolyArc.isBend] at hb2
            have hi2 : i₂.1 + 1 = (D.arc e₂).k := by have := i₂.2; omega
            have : (⟨i₂.1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨(D.arc e₂).k, by omega⟩ := Fin.ext hi2
            dsimp only [PolyArc.segEnd]; rw [this, (D.arc e₂).hend]; exact e₂.1.2.2
          exact D.hvert_not_bend e₁ _ hb1 (by change (D.arc e₁).segStart i₁ ∈ (V : Set ℂ); rw [h]; exact hV2)
    · by_cases hb1' : (D.arc e₁).isBend ⟨i₁.1 + 1, by omega⟩
      · rcases hmem_e with h | h
        · by_cases hb2 : (D.arc e₂).isBend ⟨i₂.1, by omega⟩
          · exact D.hbend_disj e₁ e₂ hne _ _ hb1' hb2 h
          · have hV2 : (D.arc e₂).segStart i₂ ∈ (V : Set ℂ) := by
              dsimp only [PolyArc.isBend] at hb2
              have hi2 : i₂.1 = 0 := by have := i₂.2; omega
              have : (⟨i₂.1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨0, by omega⟩ := Fin.ext hi2
              dsimp only [PolyArc.segStart]; rw [this, (D.arc e₂).hstart]; exact e₂.1.1.2
            exact D.hvert_not_bend e₁ _ hb1' (by change (D.arc e₁).segEnd i₁ ∈ (V : Set ℂ); rw [h]; exact hV2)
        · by_cases hb2 : (D.arc e₂).isBend ⟨i₂.1 + 1, by omega⟩
          · exact D.hbend_disj e₁ e₂ hne _ _ hb1' hb2 h
          · have hV2 : (D.arc e₂).segEnd i₂ ∈ (V : Set ℂ) := by
              dsimp only [PolyArc.isBend] at hb2
              have hi2 : i₂.1 + 1 = (D.arc e₂).k := by have := i₂.2; omega
              have : (⟨i₂.1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨(D.arc e₂).k, by omega⟩ := Fin.ext hi2
              dsimp only [PolyArc.segEnd]; rw [this, (D.arc e₂).hend]; exact e₂.1.2.2
            exact D.hvert_not_bend e₁ _ hb1' (by change (D.arc e₁).segEnd i₁ ∈ (V : Set ℂ); rw [h]; exact hV2)
      · dsimp only [PolyArc.isBend] at hb1 hb1'
        have hi1 : i₁.1 = 0 := by have := i₁.2; omega
        have hk1 : (D.arc e₁).k = 1 := by have := i₁.2; omega
        have hs1 : (D.arc e₁).segStart i₁ = (e₁.1.1 : ℂ) := by
          dsimp only [PolyArc.segStart]
          rw [show (⟨i₁.1, by omega⟩ : Fin ((D.arc e₁).k + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
            (D.arc e₁).hstart]
        have he1 : (D.arc e₁).segEnd i₁ = (e₁.1.2 : ℂ) := by
          dsimp only [PolyArc.segEnd]
          rw [show (⟨i₁.1 + 1, by omega⟩ : Fin ((D.arc e₁).k + 1)) = ⟨(D.arc e₁).k, by omega⟩ from Fin.ext (by dsimp; omega),
            (D.arc e₁).hend]
        have hnb2s : ¬(D.arc e₂).isBend ⟨i₂.1, by omega⟩ := by
          intro hb2
          have hm : (D.arc e₂).segStart i₂ ∈ ({(D.arc e₁).segStart i₁, (D.arc e₁).segEnd i₁} : Set ℂ) := by
            rw [heq]; left; rfl
          rw [hs1, he1] at hm
          rcases hm with h | h
          · exact D.hvert_not_bend e₂ _ hb2 (by change (D.arc e₂).segStart i₂ ∈ (V : Set ℂ); rw [h]; exact e₁.1.1.2)
          · exact D.hvert_not_bend e₂ _ hb2 (by change (D.arc e₂).segStart i₂ ∈ (V : Set ℂ); rw [Set.mem_singleton_iff.mp h]; exact e₁.1.2.2)
        have hnb2e : ¬(D.arc e₂).isBend ⟨i₂.1 + 1, by omega⟩ := by
          intro hb2
          have hm : (D.arc e₂).segEnd i₂ ∈ ({(D.arc e₁).segStart i₁, (D.arc e₁).segEnd i₁} : Set ℂ) := by
            rw [heq]; right; rfl
          rw [hs1, he1] at hm
          rcases hm with h | h
          · exact D.hvert_not_bend e₂ _ hb2 (by change (D.arc e₂).segEnd i₂ ∈ (V : Set ℂ); rw [h]; exact e₁.1.1.2)
          · exact D.hvert_not_bend e₂ _ hb2 (by change (D.arc e₂).segEnd i₂ ∈ (V : Set ℂ); rw [Set.mem_singleton_iff.mp h]; exact e₁.1.2.2)
        dsimp only [PolyArc.isBend] at hnb2s hnb2e
        have hi2 : i₂.1 = 0 := by have := i₂.2; omega
        have hk2 : (D.arc e₂).k = 1 := by have := i₂.2; omega
        have hs2 : (D.arc e₂).segStart i₂ = (e₂.1.1 : ℂ) := by
          dsimp only [PolyArc.segStart]
          rw [show (⟨i₂.1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
            (D.arc e₂).hstart]
        have he2 : (D.arc e₂).segEnd i₂ = (e₂.1.2 : ℂ) := by
          dsimp only [PolyArc.segEnd]
          rw [show (⟨i₂.1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨(D.arc e₂).k, by omega⟩ from Fin.ext (by dsimp; omega),
            (D.arc e₂).hend]
        rw [hs1, hs2, he2] at hmem_s
        rw [he1, hs2, he2] at hmem_e
        rcases hmem_s with hs | hs
        · rcases hmem_e with he | he
          · exact (D.arc e₁).a_ne_b (hs.trans he.symm)
          · exact hne (Subtype.ext (Prod.ext (Subtype.ext hs) (Subtype.ext he)))
        · rcases hmem_e with he | he
          · exact cLt_asymm e₁.2.2 (hs ▸ he ▸ e₂.2.2)
          · exact (D.arc e₁).a_ne_b (hs.trans he.symm)
  subst he_eq
  refine ⟨rfl, ?_⟩
  rcases hmem_s with h | h
  · have := congr_arg Fin.val ((D.arc e₁).hinj h); dsimp at this; exact this
  · rcases hmem_e with h' | h'
    · have h1 := congr_arg Fin.val ((D.arc e₁).hinj h)
      have h2 := congr_arg Fin.val ((D.arc e₁).hinj h')
      dsimp at h1 h2; omega
    · have h2 := congr_arg Fin.val ((D.arc e₁).hinj h'); dsimp at h2; omega

/-- Subdivided `StraightPlanarGraph` of a crossing-free `GoodDrawing`. -/
private noncomputable def subdivGraph {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) : StraightPlanarGraph where
  V := D.subdivV
  G :=
    { Adj := fun x y =>
        ∃ (e : CanonEdge H) (i : Fin (D.arc e).k),
          ((x : ℂ) = (D.arc e).segStart i ∧ (y : ℂ) = (D.arc e).segEnd i) ∨
          ((x : ℂ) = (D.arc e).segEnd i ∧ (y : ℂ) = (D.arc e).segStart i)
      symm := ⟨fun _ _ ⟨e, i, h⟩ => ⟨e, i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun _ ⟨e, i, h⟩ => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (D.arc e).seg_ne i (h1.symm.trans h2)
        · exact (D.arc e).seg_ne i (h2.symm.trans h1)⟩ }
  no_vert_on_edge := fun u v w ⟨e, i, huv⟩ hw => by
    have hw' : (w : ℂ) ∈ (D.arc e).segOpen i := by
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hw
      · rw [openSegment_symm] at hw; rwa [h2, h1] at hw
    by_cases hwV : (w : ℂ) ∈ V
    · exact D.hvert_not_seg e i ⟨w.1, hwV⟩ hw'
    · obtain ⟨e', j', hjb, hpt⟩ := D.bend_of_mem_subdivV_not_V w.2 hwV
      by_cases hee : e' = e
      · subst hee; rw [← hpt] at hw'; exact (D.arc e').hno_pt_on_seg i j' hw'
      · rw [← hpt] at hw'; exact D.hbend_not_seg e' e hee j' i hjb hw'
  disj_edges := fun u₁ v₁ u₂ v₂ ⟨e₁, i₁, h1⟩ ⟨e₂, i₂, h2⟩ hne => by
    have hdisj_all := (D.ordCrossings_eq_zero_iff).mp h0
    have hopen1 : openSegment ℝ (u₁ : ℂ) (v₁ : ℂ) = (D.arc e₁).segOpen i₁ := by
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; rfl
      · rw [openSegment_symm, hb, ha]; rfl
    have hopen2 : openSegment ℝ (u₂ : ℂ) (v₂ : ℂ) = (D.arc e₂).segOpen i₂ := by
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; rfl
      · rw [openSegment_symm, hb, ha]; rfl
    rw [hopen1, hopen2]
    by_cases hee : e₁ = e₂
    · subst hee
      have hi_ne : i₁ ≠ i₂ := by
        intro hi; subst hi
        apply hne
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact congr_arg₂ (fun x y => s(x, y)) (Subtype.ext (ha1.trans ha2.symm)) (Subtype.ext (hb1.trans hb2.symm))
        · rw [Sym2.eq_swap]; exact congr_arg₂ (fun x y => s(x, y)) (Subtype.ext (hb1.trans ha2.symm)) (Subtype.ext (ha1.trans hb2.symm))
        · rw [Sym2.eq_swap]; exact congr_arg₂ (fun x y => s(x, y)) (Subtype.ext (hb1.trans ha2.symm)) (Subtype.ext (ha1.trans hb2.symm))
        · exact congr_arg₂ (fun x y => s(x, y)) (Subtype.ext (ha1.trans ha2.symm)) (Subtype.ext (hb1.trans hb2.symm))
      exact (D.arc e₁).hdisj_seg i₁ i₂ hi_ne
    · exact hdisj_all e₁ e₂ hee i₁ i₂

private noncomputable def subdivDartMk {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (fwd : Bool) (i : Fin (D.arc e).k) : (D.subdivGraph h0).SPDart :=
  if fwd then
    ⟨(⟨(D.arc e).segStart i, D.pt_mem_subdivV e _⟩, ⟨(D.arc e).segEnd i, D.pt_mem_subdivV e _⟩),
      ⟨e, i, Or.inl ⟨rfl, rfl⟩⟩⟩
  else
    ⟨(⟨(D.arc e).segEnd i, D.pt_mem_subdivV e _⟩, ⟨(D.arc e).segStart i, D.pt_mem_subdivV e _⟩),
      ⟨e, i, Or.inr ⟨rfl, rfl⟩⟩⟩

private lemma subdivDartMk_surj {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (d : (D.subdivGraph h0).SPDart) :
    ∃ (e : CanonEdge H) (fwd : Bool) (i : Fin (D.arc e).k), d = D.subdivDartMk h0 e fwd i := by
  obtain ⟨e, i, h⟩ := d.2
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e, true, i, Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))⟩
  · exact ⟨e, false, i, Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))⟩

private lemma subdivDartMk_inj {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e₁ e₂ : CanonEdge H) (f₁ f₂ : Bool)
    (i₁ : Fin (D.arc e₁).k) (i₂ : Fin (D.arc e₂).k)
    (heq : D.subdivDartMk h0 e₁ f₁ i₁ = D.subdivDartMk h0 e₂ f₂ i₂) :
    e₁ = e₂ ∧ f₁ = f₂ ∧ i₁.1 = i₂.1 := by
  have hset : ({(D.arc e₁).segStart i₁, (D.arc e₁).segEnd i₁} : Set ℂ) =
      ({(D.arc e₂).segStart i₂, (D.arc e₂).segEnd i₂} : Set ℂ) := by
    have h1 : ((D.subdivDartMk h0 e₁ f₁ i₁).1.1 : ℂ) = ((D.subdivDartMk h0 e₂ f₂ i₂).1.1 : ℂ) :=
      congr_arg (fun d : (D.subdivGraph h0).SPDart => (d.1.1 : ℂ)) heq
    have h2 : ((D.subdivDartMk h0 e₁ f₁ i₁).1.2 : ℂ) = ((D.subdivDartMk h0 e₂ f₂ i₂).1.2 : ℂ) :=
      congr_arg (fun d : (D.subdivGraph h0).SPDart => (d.1.2 : ℂ)) heq
    cases f₁ <;> cases f₂ <;>
      simp only [subdivDartMk, Bool.false_eq_true, ↓reduceIte] at h1 h2
    · rw [h1, h2]
    · rw [h1, h2, Set.pair_comm]
    · rw [h1, h2, Set.pair_comm]
    · rw [h1, h2]
  obtain ⟨he, hi⟩ := D.seg_endpoints_uniq e₁ e₂ i₁ i₂ hset
  subst he
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hi'
  refine ⟨rfl, ?_, rfl⟩
  by_contra hf
  have h1 : ((D.subdivDartMk h0 e₁ f₁ i₁).1.1 : ℂ) = ((D.subdivDartMk h0 e₁ f₂ i₁).1.1 : ℂ) :=
    congr_arg (fun d : (D.subdivGraph h0).SPDart => (d.1.1 : ℂ)) heq
  cases f₁ <;> cases f₂
  · exact hf rfl
  · simp only [subdivDartMk, Bool.false_eq_true, ↓reduceIte] at h1; exact (D.arc e₁).seg_ne i₁ h1.symm
  · simp only [subdivDartMk, Bool.false_eq_true, ↓reduceIte] at h1; exact (D.arc e₁).seg_ne i₁ h1
  · exact hf rfl

private lemma subdivGraph_deg_bend {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (v : (D.subdivGraph h0).V) (hv : (v : ℂ) ∉ V) :
    (D.subdivGraph h0).deg v = 2 := by
  let S := D.subdivGraph h0
  obtain ⟨e, j, hjb, hpt⟩ := D.bend_of_mem_subdivV_not_V v.2 hv
  let pPrev : S.V := ⟨(D.arc e).pts ⟨j.1 - 1, by have := j.2; omega⟩, D.pt_mem_subdivV e _⟩
  let pNext : S.V := ⟨(D.arc e).pts ⟨j.1 + 1, by have := hjb.2; omega⟩, D.pt_mem_subdivV e _⟩
  have hne : pPrev ≠ pNext := by
    intro h
    have hval := congr_arg Fin.val ((D.arc e).hinj (congr_arg Subtype.val h))
    dsimp at hval; omega
  have hnbr_eq : S.nbrFinset v = {pPrev, pNext} := by
    ext w
    rw [StraightPlanarGraph.nbrFinset, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e', i', hvw⟩
      have hfind : ∀ (j' : Fin ((D.arc e').k + 1)), (D.arc e').pts j' = (v : ℂ) →
          e' = e ∧ j'.1 = j.1 := by
        intro j' hj'
        have hjb' : (D.arc e').isBend j' := by
          constructor
          · by_contra h0'; push Not at h0'
            have : j' = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, (D.arc e').hstart] at hj'; exact hv (hj' ▸ e'.1.1.2)
          · by_contra hk; push Not at hk
            have : j' = ⟨(D.arc e').k, by omega⟩ := Fin.ext (by dsimp; have := j'.2; omega)
            rw [this, (D.arc e').hend] at hj'; exact hv (hj' ▸ e'.1.2.2)
        have he' : e' = e := by
          by_contra hne'
          exact D.hbend_disj e' e hne' j' j hjb' hjb (hj'.trans hpt.symm)
        subst he'
        exact ⟨rfl, congr_arg Fin.val ((D.arc e').hinj (hj'.trans hpt.symm))⟩
      rcases hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, hi⟩ := hfind ⟨i'.1, by omega⟩ h1.symm
        right; apply Subtype.ext; rw [h2]; dsimp [pNext, PolyArc.segEnd]
        congr 1; exact Fin.ext (by dsimp at hi ⊢; omega)
      · obtain ⟨rfl, hi⟩ := hfind ⟨i'.1 + 1, by omega⟩ h1.symm
        left; apply Subtype.ext; rw [h2]; dsimp [pPrev, PolyArc.segStart]
        congr 1; exact Fin.ext (by dsimp at hi ⊢; omega)
    · rintro (rfl | rfl)
      · refine ⟨e, ⟨j.1 - 1, by have := hjb.2; omega⟩, Or.inr ⟨?_, rfl⟩⟩
        dsimp [PolyArc.segEnd]
        rw [show (⟨j.1 - 1 + 1, by have := hjb.1; have := hjb.2; omega⟩ : Fin ((D.arc e).k + 1)) = j from
          Fin.ext (by dsimp; have := hjb.1; omega), hpt]
      · refine ⟨e, ⟨j.1, hjb.2⟩, Or.inl ⟨?_, rfl⟩⟩
        dsimp [PolyArc.segStart]
        exact hpt.symm
  dsimp only [StraightPlanarGraph.deg]
  rw [hnbr_eq, Finset.card_pair hne]

private lemma subdivGraph_sum_orig {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) :
    let S := D.subdivGraph h0
    let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
    ∑ v ∈ Vorig, S.deg v = 2 * Fintype.card (CanonEdge H) := by
  let S := D.subdivGraph h0
  let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
  let dartMk := D.subdivDartMk h0
  have hcard_start : ((Finset.univ : Finset S.SPDart).filter fun d => d.1.1 ∈ Vorig).card =
      2 * Fintype.card (CanonEdge H) := by
    symm
    rw [mul_comm, ← Fintype.card_bool, ← Fintype.card_prod, ← Finset.card_univ]
    refine Finset.card_bij
      (fun (p : CanonEdge H × Bool) _ =>
        dartMk p.1 p.2 (if p.2 then ⟨0, by have := (D.arc p.1).hk; omega⟩
                        else ⟨(D.arc p.1).k - 1, by have := (D.arc p.1).hk; omega⟩)) ?_ ?_ ?_
    · rintro ⟨e, fwd⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      cases fwd
      · simp only [dartMk, subdivDartMk, Bool.false_eq_true, ↓reduceIte, PolyArc.segEnd]
        rw [show (⟨(D.arc e).k - 1 + 1, by have := (D.arc e).hk; omega⟩ : Fin ((D.arc e).k + 1)) =
            ⟨(D.arc e).k, by omega⟩ from Fin.ext (by dsimp; have := (D.arc e).hk; omega), (D.arc e).hend]
        exact e.1.2.2
      · simp only [dartMk, subdivDartMk, ↓reduceIte, PolyArc.segStart]
        rw [(D.arc e).hstart]
        exact e.1.1.2
    · rintro ⟨e₁, f₁⟩ _ ⟨e₂, f₂⟩ _ heq
      obtain ⟨he, hf, _⟩ := D.subdivDartMk_inj h0 e₁ e₂ f₁ f₂ _ _ heq
      exact Prod.ext he hf
    · intro d hd
      have hv : (d.1.1 : ℂ) ∈ V := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).2).2
      obtain ⟨e, f, i, rfl⟩ := D.subdivDartMk_surj h0 d
      refine ⟨(e, f), Finset.mem_univ _, ?_⟩
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [subdivDartMk, Bool.false_eq_true, ↓reduceIte] at hv
        have hb : ¬(D.arc e).isBend ⟨i.1 + 1, by omega⟩ := fun h => D.hvert_not_bend e _ h hv
        dsimp only [PolyArc.isBend] at hb
        have hi : i = ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩ :=
          Fin.ext (by dsimp; have := i.2; omega)
        rw [hi]
      · simp only [↓reduceIte]
        simp only [subdivDartMk, ↓reduceIte] at hv
        have hb : ¬(D.arc e).isBend ⟨i.1, by omega⟩ := fun h => D.hvert_not_bend e _ h hv
        dsimp only [PolyArc.isBend] at hb
        have hi : i = ⟨0, by have := (D.arc e).hk; omega⟩ :=
          Fin.ext (by dsimp; have := i.2; omega)
        rw [hi]
  rw [← hcard_start]
  let e : S.SPDart ≃ Σ v : S.V, {w : S.V // S.G.Adj v w} :=
    { toFun := fun d => ⟨d.1.1, ⟨d.1.2, d.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum_nat : ((Finset.univ : Finset S.SPDart).filter fun d => d.1.1 ∈ Vorig).card =
      ∑ d : S.SPDart, if d.1.1 ∈ Vorig then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hsum_nat, ← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  have hinner : ∀ v : S.V,
      ∑ w : {w : S.V // S.G.Adj v w}, (if (e.symm ⟨v, w⟩).1.1 ∈ Vorig then 1 else 0) =
        if v ∈ Vorig then S.deg v else 0 := by
    intro v
    change ∑ _w : {w : S.V // S.G.Adj v w}, (if v ∈ Vorig then 1 else 0) = _
    split_ifs with hv
    · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
      rw [← Fintype.card_coe]
      let ev : {w : S.V // S.G.Adj v w} ≃ {w : S.V // w ∈ S.G.neighborFinset v} :=
        { toFun := fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩
          invFun := fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.card_congr ev
    · simp
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma subdivDartMk_true_fst {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (e : CanonEdge H) (i : Fin (D.arc e).k) :
    ((D.subdivDartMk h0 e true i).1.1 : ℂ) = (D.arc e).segStart i := rfl

private lemma subdivDartMk_true_snd {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (e : CanonEdge H) (i : Fin (D.arc e).k) :
    ((D.subdivDartMk h0 e true i).1.2 : ℂ) = (D.arc e).segEnd i := rfl

private lemma subdivDartMk_false_fst {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (e : CanonEdge H) (i : Fin (D.arc e).k) :
    ((D.subdivDartMk h0 e false i).1.1 : ℂ) = (D.arc e).segEnd i := rfl

private lemma subdivDartMk_false_snd {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) (e : CanonEdge H) (i : Fin (D.arc e).k) :
    ((D.subdivDartMk h0 e false i).1.2 : ℂ) = (D.arc e).segStart i := rfl

private lemma rotCW_ne_self_of_ge_two (S : StraightPlanarGraph) (v : S.V)
    (hge2 : 2 ≤ S.deg v) (w : {w : S.V // S.G.Adj v w}) : S.rotCW v w ≠ w := by
  intro hfix
  have hpos : 0 < S.deg v := by omega
  have hfix' := congr_arg (S.nbrSorted v).symm hfix
  dsimp only [StraightPlanarGraph.rotCW, Equiv.trans_apply] at hfix'
  rw [Equiv.symm_apply_apply, dite_eq_left hpos] at hfix'
  have hval := congr_arg Fin.val hfix'
  dsimp at hval
  set j := ((S.nbrSorted v).symm w).1
  have hj : j < S.deg v := ((S.nbrSorted v).symm w).2
  by_cases hj0 : j = 0
  · rw [hj0, show 0 + S.deg v - 1 = S.deg v - 1 by omega,
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · rw [show j + S.deg v - 1 = (j - 1) + S.deg v by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
    omega

private lemma facePeriod_iterate_eq (S : StraightPlanarGraph) (d₀ : S.SPDart) (n : ℕ) :
    S.facePeriod (S.faceNext^[n] d₀) = S.facePeriod d₀ := by
  have hiff : ∀ p : ℕ, Function.IsPeriodicPt S.faceNext p (S.faceNext^[n] d₀) ↔
      Function.IsPeriodicPt S.faceNext p d₀ := by
    intro p
    change S.faceNext^[p] (S.faceNext^[n] d₀) = S.faceNext^[n] d₀ ↔ S.faceNext^[p] d₀ = d₀
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    exact (S.faceNext.injective.iterate n).eq_iff
  have hpos0 : 0 < S.facePeriod d₀ := S.facePeriod_pos d₀
  have hpos1 : 0 < S.facePeriod (S.faceNext^[n] d₀) := S.facePeriod_pos _
  have h1 : S.facePeriod (S.faceNext^[n] d₀) ≤ S.facePeriod d₀ :=
    ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod S.faceNext d₀)).minimalPeriod_le hpos0
  have h2 : S.facePeriod d₀ ≤ S.facePeriod (S.faceNext^[n] d₀) :=
    ((hiff _).mp (Function.isPeriodicPt_minimalPeriod S.faceNext (S.faceNext^[n] d₀))).minimalPeriod_le hpos1
  omega

private lemma subdiv_faceNext_bend {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (i : Fin (D.arc e).k) :
    (∀ (hilt : i.1 + 1 < (D.arc e).k),
      (D.subdivGraph h0).faceNext (D.subdivDartMk h0 e true i) =
        D.subdivDartMk h0 e true ⟨i.1 + 1, hilt⟩) ∧
    (∀ (hipos : 0 < i.1),
      (D.subdivGraph h0).faceNext (D.subdivDartMk h0 e false i) =
        D.subdivDartMk h0 e false ⟨i.1 - 1, by have := i.2; omega⟩) := by
  let S := D.subdivGraph h0
  let dartMk := D.subdivDartMk h0
  have hpt_mem := D.pt_mem_subdivV
  constructor
  · intro hilt
    let d := dartMk e true i
    let v := d.1.2
    have hjb : (D.arc e).isBend ⟨i.1 + 1, by have := i.2; omega⟩ := ⟨Nat.succ_pos _, hilt⟩
    have hv_not : (v : ℂ) ∉ V := fun h => D.hvert_not_bend e _ hjb h
    have hdeg2 : S.deg v = 2 := D.subdivGraph_deg_bend h0 v hv_not
    let w_in : {w : S.V // S.G.Adj v w} := ⟨d.1.1, d.2.symm⟩
    let w_out : {w : S.V // S.G.Adj v w} :=
      ⟨⟨(D.arc e).pts ⟨i.1 + 2, by omega⟩, hpt_mem e _⟩,
       ⟨e, ⟨i.1 + 1, hilt⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hw_ne : w_in ≠ w_out := by
      intro h
      have hval := congr_arg Fin.val
        ((D.arc e).hinj (congr_arg (fun x : {w : S.V // S.G.Adj v w} => (x.1 : ℂ)) h))
      dsimp [w_in, w_out, d, dartMk, subdivDartMk, PolyArc.segStart] at hval; omega
    have hrot_ne : S.rotCW v w_in ≠ w_in := rotCW_ne_self_of_ge_two S v (by omega) w_in
    have hrot_eq : S.rotCW v w_in = w_out := by
      have hcard2 : Fintype.card {w : S.V // S.G.Adj v w} = 2 := by
        rw [← hdeg2]; dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
           fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
           fun _ => rfl, fun _ => rfl⟩
      have huniv : ({w_in, w_out} : Finset {w : S.V // S.G.Adj v w}) = Finset.univ := by
        apply Finset.eq_univ_of_card; rw [Finset.card_pair hw_ne, hcard2]
      have hmem : S.rotCW v w_in ∈ ({w_in, w_out} : Finset _) := huniv ▸ Finset.mem_univ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hrot_ne
    apply Subtype.ext; apply Prod.ext
    · rfl
    · exact congr_arg Subtype.val hrot_eq
  · intro hipos
    let d := dartMk e false i
    let v := d.1.2
    have hjb : (D.arc e).isBend ⟨i.1, by have := i.2; omega⟩ := ⟨hipos, i.2⟩
    have hv_not : (v : ℂ) ∉ V := fun h => D.hvert_not_bend e _ hjb h
    have hdeg2 : S.deg v = 2 := D.subdivGraph_deg_bend h0 v hv_not
    let w_in : {w : S.V // S.G.Adj v w} := ⟨d.1.1, d.2.symm⟩
    let w_out : {w : S.V // S.G.Adj v w} :=
      ⟨⟨(D.arc e).pts ⟨i.1 - 1, by have := i.2; omega⟩, hpt_mem e _⟩,
       ⟨e, ⟨i.1 - 1, by have := i.2; omega⟩, Or.inr ⟨by
         dsimp [v, d, dartMk, subdivDartMk, PolyArc.segStart, PolyArc.segEnd]
         congr 1; exact Fin.ext (by dsimp; omega), rfl⟩⟩⟩
    have hw_ne : w_in ≠ w_out := by
      intro h
      have hval := congr_arg Fin.val
        ((D.arc e).hinj (congr_arg (fun x : {w : S.V // S.G.Adj v w} => (x.1 : ℂ)) h))
      dsimp [w_in, w_out, d, dartMk, subdivDartMk, PolyArc.segEnd] at hval; omega
    have hrot_ne : S.rotCW v w_in ≠ w_in := rotCW_ne_self_of_ge_two S v (by omega) w_in
    have hrot_eq : S.rotCW v w_in = w_out := by
      have hcard2 : Fintype.card {w : S.V // S.G.Adj v w} = 2 := by
        rw [← hdeg2]; dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
           fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
           fun _ => rfl, fun _ => rfl⟩
      have huniv : ({w_in, w_out} : Finset {w : S.V // S.G.Adj v w}) = Finset.univ := by
        apply Finset.eq_univ_of_card; rw [Finset.card_pair hw_ne, hcard2]
      have hmem : S.rotCW v w_in ∈ ({w_in, w_out} : Finset _) := huniv ▸ Finset.mem_univ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hrot_ne
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext
      change ((D.subdivDartMk h0 e false i).1.2 : ℂ) =
        ((D.subdivDartMk h0 e false ⟨i.1 - 1, by have := i.2; omega⟩).1.1 : ℂ)
      rw [D.subdivDartMk_false_snd, D.subdivDartMk_false_fst]
      dsimp only [PolyArc.segStart, PolyArc.segEnd]
      congr 1; exact Fin.ext (by dsimp; omega)
    · exact congr_arg Subtype.val hrot_eq

private lemma subdiv_walk_fwd {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (m : ℕ) (hm : m < (D.arc e).k) :
    (D.subdivGraph h0).faceNext^[m] (D.subdivDartMk h0 e true ⟨0, by have := (D.arc e).hk; omega⟩) =
      D.subdivDartMk h0 e true ⟨m, hm⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact (D.subdiv_faceNext_bend h0 e ⟨m, by omega⟩).1 hm

private lemma subdiv_walk_bwd {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (m : ℕ) (hm : m < (D.arc e).k) :
    (D.subdivGraph h0).faceNext^[m] (D.subdivDartMk h0 e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) =
      D.subdivDartMk h0 e false ⟨(D.arc e).k - 1 - m, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hpos : 0 < (D.arc e).k - 1 - m := by omega
    have h := (D.subdiv_faceNext_bend h0 e ⟨(D.arc e).k - 1 - m, by omega⟩).2 hpos
    convert h using 2

private lemma subdiv_step_edge {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (e : CanonEdge H) (fwd : Bool) (idx : Fin (D.arc e).k)
    (hV : ((D.subdivDartMk h0 e fwd idx).1.1 : ℂ) ∈ V) :
    (fwd = true ∧ idx.1 = 0 ∧
      ((D.subdivGraph h0).faceNext^[(D.arc e).k] (D.subdivDartMk h0 e fwd idx)).1.1 =
        ⟨(e.1.2 : ℂ), D.subdivV_superset e.1.2.2⟩) ∨
    (fwd = false ∧ idx.1 = (D.arc e).k - 1 ∧
      ((D.subdivGraph h0).faceNext^[(D.arc e).k] (D.subdivDartMk h0 e fwd idx)).1.1 =
        ⟨(e.1.1 : ℂ), D.subdivV_superset e.1.1.2⟩) := by
  let S := D.subdivGraph h0
  cases fwd
  · right
    rw [D.subdivDartMk_false_fst] at hV
    have hnb : ¬(D.arc e).isBend ⟨idx.1 + 1, by omega⟩ := fun hb => D.hvert_not_bend e _ hb hV
    dsimp only [PolyArc.isBend] at hnb
    have hidx : idx.1 = (D.arc e).k - 1 := by have := idx.2; omega
    refine ⟨rfl, hidx, ?_⟩
    have hidx_eq : idx = ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩ := Fin.ext hidx
    rw [hidx_eq]
    have hk_eq : (D.arc e).k = ((D.arc e).k - 1) + 1 := by have := (D.arc e).hk; omega
    have hstep : S.faceNext^[(D.arc e).k] (D.subdivDartMk h0 e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) =
        S.faceNext (D.subdivDartMk h0 e false ⟨0, by have := (D.arc e).hk; omega⟩) := by
      have h1 : S.faceNext^[(D.arc e).k] (D.subdivDartMk h0 e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) =
          S.faceNext (S.faceNext^[(D.arc e).k - 1] (D.subdivDartMk h0 e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩)) := by
        rw [congrArg (fun n => S.faceNext^[n] _) hk_eq, Function.iterate_succ_apply']
      rw [h1, D.subdiv_walk_bwd h0 e ((D.arc e).k - 1) (by have := (D.arc e).hk; omega)]
      congr 2; exact Fin.ext (by dsimp; omega)
    rw [hstep]
    apply Subtype.ext
    change ((D.subdivDartMk h0 e false ⟨0, by have := (D.arc e).hk; omega⟩).1.2 : ℂ) = (e.1.1 : ℂ)
    rw [D.subdivDartMk_false_snd]; exact (D.arc e).hstart
  · left
    rw [D.subdivDartMk_true_fst] at hV
    have hnb : ¬(D.arc e).isBend ⟨idx.1, by omega⟩ := fun hb => D.hvert_not_bend e _ hb hV
    dsimp only [PolyArc.isBend] at hnb
    have hidx : idx.1 = 0 := by have := idx.2; omega
    refine ⟨rfl, hidx, ?_⟩
    have hidx_eq : idx = ⟨0, by have := (D.arc e).hk; omega⟩ := Fin.ext hidx
    rw [hidx_eq]
    have hk_eq : (D.arc e).k = ((D.arc e).k - 1) + 1 := by have := (D.arc e).hk; omega
    have hstep : S.faceNext^[(D.arc e).k] (D.subdivDartMk h0 e true ⟨0, by have := (D.arc e).hk; omega⟩) =
        S.faceNext (D.subdivDartMk h0 e true ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) := by
      have h1 : S.faceNext^[(D.arc e).k] (D.subdivDartMk h0 e true ⟨0, by have := (D.arc e).hk; omega⟩) =
          S.faceNext (S.faceNext^[(D.arc e).k - 1] (D.subdivDartMk h0 e true ⟨0, by have := (D.arc e).hk; omega⟩)) := by
        rw [congrArg (fun n => S.faceNext^[n] _) hk_eq, Function.iterate_succ_apply']
      rw [h1, D.subdiv_walk_fwd h0 e ((D.arc e).k - 1) (by have := (D.arc e).hk; omega)]
    rw [hstep]
    apply Subtype.ext
    change ((D.subdivDartMk h0 e true ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩).1.2 : ℂ) = (e.1.2 : ℂ)
    rw [D.subdivDartMk_true_snd]; dsimp only [PolyArc.segEnd]
    rw [show (⟨(D.arc e).k - 1 + 1, by have := (D.arc e).hk; omega⟩ : Fin ((D.arc e).k + 1)) =
        ⟨(D.arc e).k, by omega⟩ from Fin.ext (by dsimp; have := (D.arc e).hk; omega), (D.arc e).hend]

private lemma subdiv_shift_invar {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (d₀ : (D.subdivGraph h0).SPDart) (i₀ : Fin ((D.subdivGraph h0).facePeriod d₀)) :
    let S := D.subdivGraph h0
    let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
    let d₁ := S.faceDart d₀ i₀
    S.facePeriod d₁ = S.facePeriod d₀ ∧
    S.faceTurnSum d₁ = S.faceTurnSum d₀ ∧
    ((Finset.univ : Finset (Fin (S.facePeriod d₁))).filter fun i =>
      (S.faceDart d₁ i).1.1 ∈ Vorig).card =
    ((Finset.univ : Finset (Fin (S.facePeriod d₀))).filter fun i =>
      (S.faceDart d₀ i).1.1 ∈ Vorig).card := by
  let S := D.subdivGraph h0
  let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
  let d₁ := S.faceDart d₀ i₀
  have hp : S.facePeriod d₁ = S.facePeriod d₀ := facePeriod_iterate_eq S d₀ i₀.1
  have hdart_shift : ∀ i : Fin (S.facePeriod d₁),
      S.faceDart d₁ i = S.faceDart d₀ ⟨(i.1 + i₀.1) % S.facePeriod d₀,
        Nat.mod_lt _ (S.facePeriod_pos d₀)⟩ := by
    intro i
    dsimp only [StraightPlanarGraph.faceDart, d₁, StraightPlanarGraph.facePeriod]
    rw [← Function.iterate_add_apply, Function.iterate_mod_minimalPeriod_eq]
  let p := S.facePeriod d₀
  have hp_pos : 0 < p := S.facePeriod_pos d₀
  let rot : Fin (S.facePeriod d₁) ≃ Fin p :=
    { toFun := fun i => ⟨(i.1 + i₀.1) % p, Nat.mod_lt _ hp_pos⟩
      invFun := fun j => ⟨(j.1 + p - i₀.1) % p, by rw [hp]; exact Nat.mod_lt _ hp_pos⟩
      left_inv := fun i => by
        ext; dsimp
        have hi : i.1 < p := by dsimp only [p]; rw [← hp]; exact i.2
        have hi0 : i₀.1 < p := i₀.2
        by_cases hlt : i.1 + i₀.1 < p
        · have h1 : (i.1 + i₀.1) % p = i.1 + i₀.1 := Nat.mod_eq_of_lt hlt
          rw [h1, show i.1 + i₀.1 + p - i₀.1 = i.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have h1 : (i.1 + i₀.1) % p = i.1 + i₀.1 - p := by
            conv_lhs => rw [show i.1 + i₀.1 = (i.1 + i₀.1 - p) + p by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show i.1 + i₀.1 - p + p - i₀.1 = i.1 by omega, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        ext; dsimp
        have hj : j.1 < p := j.2
        have hi0 : i₀.1 < p := i₀.2
        by_cases hle : i₀.1 ≤ j.1
        · have h1 : (j.1 + p - i₀.1) % p = j.1 - i₀.1 := by
            conv_lhs => rw [show j.1 + p - i₀.1 = (j.1 - i₀.1) + p by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show j.1 - i₀.1 + i₀.1 = j.1 by omega, Nat.mod_eq_of_lt hj]
        · have h1 : (j.1 + p - i₀.1) % p = j.1 + p - i₀.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show j.1 + p - i₀.1 + i₀.1 = j.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  refine ⟨hp, ?_, ?_⟩
  · dsimp only [StraightPlanarGraph.faceTurnSum]
    rw [← Equiv.sum_comp rot]
    exact Finset.sum_congr rfl fun i _ => by rw [hdart_shift i]; rfl
  · refine Finset.card_bij (fun i _ => rot i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change ((S.faceDart d₀ ⟨(i.1 + i₀.1) % S.facePeriod d₀, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩).1.1 : ℂ) ∈ V
      rw [← hdart_shift i]; exact hi
    · intro i₁ _ i₂ _ h; exact rot.injective h
    · intro j hj
      refine ⟨rot.symm j, ?_, rot.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hsh := hdart_shift (rot.symm j)
      have hrot : (⟨((rot.symm j).1 + i₀.1) % S.facePeriod d₀, Nat.mod_lt _ (S.facePeriod_pos d₀)⟩ :
          Fin (S.facePeriod d₀)) = j := rot.apply_symm_apply j
      rw [hsh, hrot]
      exact hj

private lemma subdiv_isolated_edge_turn_le_zero {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (d₁ : (D.subdivGraph h0).SPDart) (e₁ : CanonEdge H)
    (hper_eq : (D.subdivGraph h0).facePeriod d₁ = 2 * (D.arc e₁).k)
    (hdeg_end1 : (D.subdivGraph h0).deg ⟨(e₁.1.1 : ℂ), D.subdivV_superset e₁.1.1.2⟩ = 1)
    (hdeg_end2 : (D.subdivGraph h0).deg ⟨(e₁.1.2 : ℂ), D.subdivV_superset e₁.1.2.2⟩ = 1)
    (hbij_orbit : ∃ e_orb : Fin ((D.subdivGraph h0).facePeriod d₁) ≃ Bool × Fin (D.arc e₁).k,
      ∀ i, (D.subdivGraph h0).faceDart d₁ i = D.subdivDartMk h0 e₁ (e_orb i).1 (e_orb i).2) :
    (D.subdivGraph h0).faceTurnSum d₁ ≤ 0 := by
  let S := D.subdivGraph h0
  let dartMk := D.subdivDartMk h0
  let k₁ := (D.arc e₁).k
  have hk1_pos : 1 ≤ k₁ := (D.arc e₁).hk
  obtain ⟨e_orb, he_orb⟩ := hbij_orbit
  let allDarts : Bool × Fin k₁ → S.SPDart := fun p => dartMk e₁ p.1 p.2
  have h1 : ∑ i : Fin (S.facePeriod d₁), S.intAngle (S.faceDart d₁ i) =
      ∑ p : Bool × Fin k₁, S.intAngle (allDarts p) := by
    rw [← Equiv.sum_comp e_orb.symm]
    exact Finset.sum_congr rfl fun p _ => by
      dsimp only [allDarts]; rw [he_orb, Equiv.apply_symm_apply]
  have htrue_last : S.intAngle (allDarts (true, ⟨k₁ - 1, by omega⟩)) = 2 * Real.pi := by
    dsimp only [StraightPlanarGraph.intAngle]
    have hv_eq : (allDarts (true, ⟨k₁ - 1, by omega⟩)).1.2 = ⟨(e₁.1.2 : ℂ), D.subdivV_superset e₁.1.2.2⟩ := by
      apply Subtype.ext
      change ((D.subdivDartMk h0 e₁ true ⟨k₁ - 1, by omega⟩).1.2 : ℂ) = (e₁.1.2 : ℂ)
      rw [D.subdivDartMk_true_snd]; dsimp only [PolyArc.segEnd]
      rw [show (⟨k₁ - 1 + 1, by omega⟩ : Fin ((D.arc e₁).k + 1)) =
          ⟨(D.arc e₁).k, by omega⟩ from Fin.ext (by dsimp [k₁]; omega)]
      exact (D.arc e₁).hend
    have hdeg1 : S.deg (allDarts (true, ⟨k₁ - 1, by omega⟩)).1.2 = 1 := by rw [hv_eq]; exact hdeg_end2
    rw [ite_eq_left (by omega)]
  have hfalse_first : S.intAngle (allDarts (false, ⟨0, by omega⟩)) = 2 * Real.pi := by
    dsimp only [StraightPlanarGraph.intAngle]
    have hv_eq : (allDarts (false, ⟨0, by omega⟩)).1.2 = ⟨(e₁.1.1 : ℂ), D.subdivV_superset e₁.1.1.2⟩ := by
      apply Subtype.ext
      change ((D.subdivDartMk h0 e₁ false ⟨0, by omega⟩).1.2 : ℂ) = (e₁.1.1 : ℂ)
      rw [D.subdivDartMk_false_snd]; exact (D.arc e₁).hstart
    have hdeg1 : S.deg (allDarts (false, ⟨0, by omega⟩)).1.2 = 1 := by rw [hv_eq]; exact hdeg_end1
    rw [ite_eq_left (by omega)]
  have hbend_pair : ∀ (j : ℕ) (hj1 : 0 < j) (hj2 : j < k₁),
      S.intAngle (allDarts (true, ⟨j - 1, by omega⟩)) +
      S.intAngle (allDarts (false, ⟨j, hj2⟩)) = 2 * Real.pi := by
    intro j hj1 hj2
    let v : S.V := ⟨(D.arc e₁).pts ⟨j, by omega⟩, D.pt_mem_subdivV e₁ _⟩
    have hjb : (D.arc e₁).isBend ⟨j, by omega⟩ := ⟨hj1, hj2⟩
    have hdeg2 : S.deg v = 2 := D.subdivGraph_deg_bend h0 v (fun h => D.hvert_not_bend e₁ _ hjb h)
    let w1 : {w : S.V // S.G.Adj v w} :=
      ⟨⟨(D.arc e₁).pts ⟨j - 1, by omega⟩, D.pt_mem_subdivV e₁ _⟩,
       ⟨e₁, ⟨j - 1, by omega⟩, Or.inr ⟨by
         dsimp [v, PolyArc.segEnd]; congr 1; exact Fin.ext (by dsimp; omega), rfl⟩⟩⟩
    let w2 : {w : S.V // S.G.Adj v w} :=
      ⟨⟨(D.arc e₁).pts ⟨j + 1, by omega⟩, D.pt_mem_subdivV e₁ _⟩,
       ⟨e₁, ⟨j, hj2⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hw_ne : w1 ≠ w2 := by
      intro h
      have hval := congr_arg Fin.val ((D.arc e₁).hinj
        (congr_arg (fun x : {w : S.V // S.G.Adj v w} => (x.1 : ℂ)) h))
      dsimp [w1, w2] at hval; omega
    have huniv : (Finset.univ : Finset {w : S.V // S.G.Adj v w}) = {w1, w2} := by
      symm; apply Finset.eq_univ_of_card
      rw [Finset.card_pair hw_ne]
      have hcard2 : Fintype.card {w : S.V // S.G.Adj v w} = 2 := by
        rw [← hdeg2]; dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr x.2⟩,
           fun x => ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mp x.2⟩,
           fun _ => rfl, fun _ => rfl⟩
      exact hcard2.symm
    have hsum_v := S.sum_intAngle_at_vertex v (by omega)
    rw [huniv, Finset.sum_pair hw_ne] at hsum_v
    have ha1 : (⟨(w1.1, v), w1.2.symm⟩ : S.SPDart) = allDarts (true, ⟨j - 1, by omega⟩) := by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Subtype.ext; dsimp [v, allDarts, dartMk, subdivDartMk, PolyArc.segEnd]
        congr 1; exact Fin.ext (by dsimp; omega)
    have ha2 : (⟨(w2.1, v), w2.2.symm⟩ : S.SPDart) = allDarts (false, ⟨j, hj2⟩) := by
      apply Subtype.ext; apply Prod.ext <;> rfl
    rw [ha1, ha2] at hsum_v
    exact hsum_v
  have hsum_t : ∑ i : Fin k₁, S.intAngle (allDarts (true, i)) =
      (∑ j ∈ Finset.range (k₁ - 1),
        if h : j < k₁ then S.intAngle (allDarts (true, ⟨j, h⟩)) else 0) +
      S.intAngle (allDarts (true, ⟨k₁ - 1, by omega⟩)) := by
    have h0' : ∑ i : Fin k₁, S.intAngle (allDarts (true, i)) =
        ∑ i : Fin k₁, if h : i.1 < k₁ then S.intAngle (allDarts (true, ⟨i.1, h⟩)) else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
    rw [h0', Fin.sum_univ_eq_sum_range (fun j => if h : j < k₁ then S.intAngle (allDarts (true, ⟨j, h⟩)) else 0) k₁]
    have hks : k₁ = (k₁ - 1) + 1 := by omega
    rw [show Finset.range k₁ = Finset.range ((k₁ - 1) + 1) from congrArg Finset.range hks,
      Finset.sum_range_succ, dite_eq_left (by omega)]
  have hsum_f : ∑ i : Fin k₁, S.intAngle (allDarts (false, i)) =
      S.intAngle (allDarts (false, ⟨0, by omega⟩)) +
      (∑ j ∈ Finset.range (k₁ - 1),
        if h : j + 1 < k₁ then S.intAngle (allDarts (false, ⟨j + 1, h⟩)) else 0) := by
    have h0' : ∑ i : Fin k₁, S.intAngle (allDarts (false, i)) =
        ∑ i : Fin k₁, if h : i.1 < k₁ then S.intAngle (allDarts (false, ⟨i.1, h⟩)) else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
    rw [h0', Fin.sum_univ_eq_sum_range (fun j => if h : j < k₁ then S.intAngle (allDarts (false, ⟨j, h⟩)) else 0) k₁]
    have hks : k₁ = (k₁ - 1) + 1 := by omega
    rw [show Finset.range k₁ = Finset.range ((k₁ - 1) + 1) from congrArg Finset.range hks,
      Finset.sum_range_succ', dite_eq_left (by omega), add_comm]
  have hpair_sum : (∑ j ∈ Finset.range (k₁ - 1),
        if h : j < k₁ then S.intAngle (allDarts (true, ⟨j, h⟩)) else 0) +
      (∑ j ∈ Finset.range (k₁ - 1),
        if h : j + 1 < k₁ then S.intAngle (allDarts (false, ⟨j + 1, h⟩)) else 0) =
      2 * Real.pi * ((k₁ - 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range (k₁ - 1),
        (if h : j < k₁ then S.intAngle (allDarts (true, ⟨j, h⟩)) else 0) +
        (if h : j + 1 < k₁ then S.intAngle (allDarts (false, ⟨j + 1, h⟩)) else 0) =
        2 * Real.pi := by
      intro j hj
      have hjlt : j < k₁ - 1 := Finset.mem_range.mp hj
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact hbend_pair (j + 1) (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hint_sum : ∑ i : Fin (S.facePeriod d₁), S.intAngle (S.faceDart d₁ i) =
      2 * Real.pi * ((k₁ : ℝ) + 1) := by
    rw [h1, Fintype.sum_prod_type, Fintype.sum_bool, hsum_t, hsum_f, htrue_last, hfalse_first]
    have hcast : ((k₁ - 1 : ℕ) : ℝ) = (k₁ : ℝ) - 1 := by simpa using Nat.cast_sub hk1_pos
    rw [hcast] at hpair_sum
    linarith
  dsimp only [StraightPlanarGraph.faceTurnSum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hint_sum, hper_eq]
  push_cast
  linarith [Real.pi_pos]

private lemma subdiv_small_face_turn_le_zero {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0)
    (d₁ : (D.subdivGraph h0).SPDart)
    (hd1V : (d₁.1.1 : ℂ) ∈ V)
    (hlt3 : ((Finset.univ : Finset (Fin ((D.subdivGraph h0).facePeriod d₁))).filter fun i =>
      (((D.subdivGraph h0).faceDart d₁ i).1.1 : ℂ) ∈ V).card < 3) :
    (D.subdivGraph h0).faceTurnSum d₁ ≤ 0 := by
  let S := D.subdivGraph h0
  let dartMk := D.subdivDartMk h0
  have hV_sub : V ⊆ S.V := D.subdivV_superset
  have hdart_surj := D.subdivDartMk_surj h0
  have hdart_inj := D.subdivDartMk_inj h0
  obtain ⟨e₁, fwd₁, idx₁, hd1_eq⟩ := hdart_surj d₁
  have hd1V' : ((dartMk e₁ fwd₁ idx₁).1.1 : ℂ) ∈ V := by dsimp only [dartMk]; rw [← hd1_eq]; exact hd1V
  have h1 := D.subdiv_step_edge h0 e₁ fwd₁ idx₁ hd1V'
  let k₁ := (D.arc e₁).k
  have hk1_pos : 1 ≤ k₁ := (D.arc e₁).hk
  let d₂ := S.faceNext^[k₁] d₁
  have hd2_orig : (d₂.1.1 : ℂ) ∈ V := by
    dsimp only [d₂, k₁]; rw [hd1_eq]
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · rw [h]; exact e₁.1.2.2
    · rw [h]; exact e₁.1.1.2
  have hd1_start : (d₁.1.1 : ℂ) = if fwd₁ then (e₁.1.1 : ℂ) else (e₁.1.2 : ℂ) := by
    rw [hd1_eq]
    rcases h1 with ⟨rfl, hi, _⟩ | ⟨rfl, hi, _⟩
    · rw [D.subdivDartMk_true_fst]; simp only [↓reduceIte, PolyArc.segStart]
      rw [show (⟨idx₁.1, by omega⟩ : Fin ((D.arc e₁).k + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
        (D.arc e₁).hstart]
    · rw [D.subdivDartMk_false_fst]; simp only [Bool.false_eq_true, ↓reduceIte, PolyArc.segEnd]
      rw [show (⟨idx₁.1 + 1, by omega⟩ : Fin ((D.arc e₁).k + 1)) = ⟨(D.arc e₁).k, by omega⟩ from
        Fin.ext (by dsimp; omega), (D.arc e₁).hend]
  have hd2_start_from_e1 : (d₂.1.1 : ℂ) = if fwd₁ then (e₁.1.2 : ℂ) else (e₁.1.1 : ℂ) := by
    dsimp only [d₂, k₁]; rw [hd1_eq]
    rcases h1 with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
  have hd2_ne_d1 : d₂ ≠ d₁ := by
    intro h
    have hfst : (d₂.1.1 : ℂ) = (d₁.1.1 : ℂ) := congr_arg (fun d : S.SPDart => (d.1.1 : ℂ)) h
    rw [hd2_start_from_e1, hd1_start] at hfst
    cases fwd₁
    · exact (D.arc e₁).a_ne_b hfst
    · exact (D.arc e₁).a_ne_b hfst.symm
  obtain ⟨e₂, fwd₂, idx₂, hd2_eq⟩ := hdart_surj d₂
  have hd2V' : ((dartMk e₂ fwd₂ idx₂).1.1 : ℂ) ∈ V := by dsimp only [dartMk]; rw [← hd2_eq]; exact hd2_orig
  have h2 := D.subdiv_step_edge h0 e₂ fwd₂ idx₂ hd2V'
  let k₂ := (D.arc e₂).k
  let d₃ := S.faceNext^[k₂] d₂
  have hd2_start : (d₂.1.1 : ℂ) = if fwd₂ then (e₂.1.1 : ℂ) else (e₂.1.2 : ℂ) := by
    rw [hd2_eq]
    rcases h2 with ⟨rfl, hi, _⟩ | ⟨rfl, hi, _⟩
    · rw [D.subdivDartMk_true_fst]; simp only [↓reduceIte, PolyArc.segStart]
      rw [show (⟨idx₂.1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
        (D.arc e₂).hstart]
    · rw [D.subdivDartMk_false_fst]; simp only [Bool.false_eq_true, ↓reduceIte, PolyArc.segEnd]
      rw [show (⟨idx₂.1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) = ⟨(D.arc e₂).k, by omega⟩ from
        Fin.ext (by dsimp; have := (D.arc e₂).hk; omega), (D.arc e₂).hend]
  have hd3_start_from_e2 : (d₃.1.1 : ℂ) = if fwd₂ then (e₂.1.2 : ℂ) else (e₂.1.1 : ℂ) := by
    dsimp only [d₃, k₂]; rw [hd2_eq]
    rcases h2 with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
  have hd3_orig : (d₃.1.1 : ℂ) ∈ V := by
    rw [hd3_start_from_e2]; cases fwd₂
    · exact e₂.1.1.2
    · exact e₂.1.2.2
  have hd3_ne_d2 : d₃ ≠ d₂ := by
    intro h
    have hfst : (d₃.1.1 : ℂ) = (d₂.1.1 : ℂ) := congr_arg (fun d : S.SPDart => (d.1.1 : ℂ)) h
    rw [hd3_start_from_e2, hd2_start] at hfst
    cases fwd₂
    · exact (D.arc e₂).a_ne_b hfst
    · exact (D.arc e₂).a_ne_b hfst.symm
  have hd3_eq_d1 : d₃ = d₁ := by
    by_contra hne31
    let j1 : Fin (S.facePeriod d₁) := ⟨0, S.facePeriod_pos d₁⟩
    let j2 : Fin (S.facePeriod d₁) := ⟨k₁ % S.facePeriod d₁, Nat.mod_lt _ (S.facePeriod_pos d₁)⟩
    let j3 : Fin (S.facePeriod d₁) := ⟨(k₂ + k₁) % S.facePeriod d₁, Nat.mod_lt _ (S.facePeriod_pos d₁)⟩
    have hfd1 : S.faceDart d₁ j1 = d₁ := rfl
    have hfd2 : S.faceDart d₁ j2 = d₂ := Function.iterate_mod_minimalPeriod_eq
    have hfd3 : S.faceDart d₁ j3 = d₃ := by
      dsimp only [StraightPlanarGraph.faceDart, StraightPlanarGraph.facePeriod, j3, d₃, d₂]
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_add_apply]
    have hne12 : j1 ≠ j2 := fun h => hd2_ne_d1 (hfd2.symm.trans (h ▸ hfd1))
    have hne23 : j2 ≠ j3 := fun h => hd3_ne_d2 (hfd3.symm.trans (h ▸ hfd2))
    have hne31' : j3 ≠ j1 := fun h => hne31 (hfd3.symm.trans (h ▸ hfd1))
    have hsub : ({j1, j2, j3} : Finset (Fin (S.facePeriod d₁))) ⊆
        (Finset.univ : Finset (Fin (S.facePeriod d₁))).filter fun i =>
          ((S.faceDart d₁ i).1.1 : ℂ) ∈ V := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hj with rfl | rfl | rfl
      · rwa [hfd1]
      · rwa [hfd2]
      · rwa [hfd3]
    have hcard3 : ({j1, j2, j3} : Finset (Fin (S.facePeriod d₁))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]; simp [hne12, hne31'.symm]
    have hle := Finset.card_le_card hsub
    rw [hcard3] at hle
    exact absurd (lt_of_le_of_lt hle hlt3) (lt_irrefl 3)
  have he2_eq_e1 : e₂ = e₁ ∧ fwd₂ = !fwd₁ := by
    have hs12 := hd2_start_from_e1
    have hs23 : (d₁.1.1 : ℂ) = if fwd₂ then (e₂.1.2 : ℂ) else (e₂.1.1 : ℂ) := by
      rw [← hd3_eq_d1]; exact hd3_start_from_e2
    have hs1 := hd1_start
    have hs2 := hd2_start
    cases fwd₁ <;> cases fwd₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hs12 hs23 hs1 hs2 ⊢
    · exfalso; have hlt1 := e₁.2.2; have hlt2 := e₂.2.2
      rw [← hs12, hs2] at hlt1; rw [← hs23, hs1] at hlt2; exact cLt_asymm hlt1 hlt2
    · exact ⟨Subtype.ext (Prod.ext (Subtype.ext (hs2.symm.trans hs12)) (Subtype.ext (hs23.symm.trans hs1))), trivial⟩
    · exact ⟨Subtype.ext (Prod.ext (Subtype.ext (hs23.symm.trans hs1)) (Subtype.ext (hs2.symm.trans hs12))), trivial⟩
    · exfalso; have hlt1 := e₁.2.2; have hlt2 := e₂.2.2
      rw [← hs12, hs2] at hlt1; rw [← hs23, hs1] at hlt2; exact cLt_asymm hlt1 hlt2
  obtain ⟨he_eq, hf_eq⟩ := he2_eq_e1
  subst he_eq; subst hf_eq
  have hd1_explicit : d₁ = dartMk e₂ fwd₁ (if fwd₁ then ⟨0, by omega⟩ else ⟨(D.arc e₂).k - 1, by omega⟩) := by
    rw [hd1_eq]
    rcases h1 with ⟨rfl, hi, _⟩ | ⟨rfl, hi, _⟩
    · simp only [↓reduceIte]; congr 1; exact Fin.ext hi
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; exact Fin.ext hi
  have hd2_explicit : d₂ = dartMk e₂ (!fwd₁) (if !fwd₁ then ⟨0, by omega⟩ else ⟨(D.arc e₂).k - 1, by omega⟩) := by
    rw [hd2_eq]
    rcases h2 with ⟨hf, hi, _⟩ | ⟨hf, hi, _⟩
    · rw [hf]; simp only [↓reduceIte]; congr 1; exact Fin.ext hi
    · rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; exact Fin.ext hi
  have hiter_dart : ∀ (f : Bool) (j : Fin (D.arc e₂).k),
      S.faceNext^[if f = fwd₁ then (if fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)
                  else (D.arc e₂).k + (if !fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)] d₁ = dartMk e₂ f j := by
    intro f j
    have hj := j.2
    by_cases hfeq : f = fwd₁
    · subst hfeq; rw [ite_eq_left rfl, hd1_explicit]
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hw := D.subdiv_walk_bwd h0 e₂ ((D.arc e₂).k - 1 - j.1) (by omega)
        convert hw using 2; exact Fin.ext (by dsimp; omega)
      · simp only [↓reduceIte]
        exact D.subdiv_walk_fwd h0 e₂ j.1 hj
    · rw [ite_eq_right hfeq]
      have hf_not : f = !fwd₁ := by cases f <;> cases fwd₁ <;> first | rfl | exact (hfeq rfl).elim
      subst hf_not
      rw [Nat.add_comm (D.arc e₂).k, Function.iterate_add_apply]
      change S.faceNext^[_] d₂ = _
      rw [hd2_explicit]
      cases fwd₁
      · simp only [Bool.not_false, ↓reduceIte]
        exact D.subdiv_walk_fwd h0 e₂ j.1 hj
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hw := D.subdiv_walk_bwd h0 e₂ ((D.arc e₂).k - 1 - j.1) (by omega)
        convert hw using 2; exact Fin.ext (by dsimp; omega)
  have hk2_pos : 1 ≤ (D.arc e₂).k := (D.arc e₂).hk
  have hper_eq : S.facePeriod d₁ = 2 * (D.arc e₂).k := by
    have hper2 : Function.IsPeriodicPt S.faceNext (2 * (D.arc e₂).k) d₁ := by
      change S.faceNext^[2 * (D.arc e₂).k] d₁ = d₁
      rw [show 2 * (D.arc e₂).k = (D.arc e₂).k + (D.arc e₂).k by omega, Function.iterate_add_apply]
      exact hd3_eq_d1
    have hle : S.facePeriod d₁ ≤ 2 * (D.arc e₂).k := hper2.minimalPeriod_le (by omega)
    have hge : 2 * (D.arc e₂).k ≤ S.facePeriod d₁ := by
      by_contra hlt; push Not at hlt
      have hpos := S.facePeriod_pos d₁
      have hfp : S.faceNext^[S.facePeriod d₁] d₁ = S.faceNext^[0] d₁ :=
        Function.iterate_minimalPeriod (f := S.faceNext) (x := d₁)
      have h0' : S.faceNext^[0] d₁ = dartMk e₂ fwd₁ (if fwd₁ then ⟨0, by omega⟩ else ⟨(D.arc e₂).k - 1, by omega⟩) :=
        hd1_explicit
      by_cases hpk : S.facePeriod d₁ < (D.arc e₂).k
      · let j : Fin (D.arc e₂).k :=
          if fwd₁ then ⟨S.facePeriod d₁, hpk⟩ else ⟨(D.arc e₂).k - 1 - S.facePeriod d₁, by omega⟩
        have hj_eq : (if fwd₁ = fwd₁ then (if fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)
            else (D.arc e₂).k + (if !fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)) = S.facePeriod d₁ := by
          rw [ite_eq_left rfl]; cases fwd₁
          · simp [j]; omega
          · simp [j]
        have heq := hiter_dart fwd₁ j
        rw [hj_eq, hfp, h0'] at heq
        obtain ⟨_, _, hi⟩ := hdart_inj e₂ e₂ fwd₁ fwd₁ _ j heq
        cases fwd₁ <;> simp [j] at hi <;> omega
      · let j : Fin (D.arc e₂).k :=
          if !fwd₁ then ⟨S.facePeriod d₁ - (D.arc e₂).k, by omega⟩
          else ⟨2 * (D.arc e₂).k - 1 - S.facePeriod d₁, by omega⟩
        have hne : (!fwd₁) ≠ fwd₁ := by cases fwd₁ <;> decide
        have hj_eq : (if (!fwd₁) = fwd₁ then (if fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)
            else (D.arc e₂).k + (if !fwd₁ then j.1 else (D.arc e₂).k - 1 - j.1)) = S.facePeriod d₁ := by
          rw [ite_eq_right hne]; cases fwd₁
          · simp [j]; omega
          · simp [j]; omega
        have heq := hiter_dart (!fwd₁) j
        rw [hj_eq, hfp, h0'] at heq
        obtain ⟨_, hf, _⟩ := hdart_inj e₂ e₂ fwd₁ (!fwd₁) _ j heq
        exact hne hf.symm
    omega
  have hfix_deg : ∀ d_in : S.SPDart, S.faceNext d_in = ⟨(d_in.1.2, d_in.1.1), d_in.2.symm⟩ →
      S.deg d_in.1.2 = 1 := by
    intro d_in hrev
    have hpos : 0 < S.deg d_in.1.2 := by
      dsimp only [StraightPlanarGraph.deg, StraightPlanarGraph.nbrFinset]
      exact Finset.card_pos.mpr ⟨d_in.1.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr d_in.2.symm⟩
    by_contra hne1
    exact rotCW_ne_self_of_ge_two S d_in.1.2 (by omega) ⟨d_in.1.1, d_in.2.symm⟩
      (Subtype.ext (congr_arg (fun d : S.SPDart => d.1.2) hrev))
  have hrev0 : S.faceNext (dartMk e₂ false ⟨0, by omega⟩) = dartMk e₂ true ⟨0, by omega⟩ := by
    have hw0 := hiter_dart false ⟨0, by omega⟩
    have hw1 := hiter_dart true ⟨0, by omega⟩
    cases fwd₁
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Nat.sub_zero, add_zero] at hw0 hw1
      rw [← hw0, ← Function.iterate_succ_apply' S.faceNext ((D.arc e₂).k - 1),
        show ((D.arc e₂).k - 1).succ = (D.arc e₂).k by omega]
      exact hw1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Nat.sub_zero] at hw0 hw1
      rw [← hw0, ← Function.iterate_succ_apply' S.faceNext ((D.arc e₂).k + ((D.arc e₂).k - 1)),
        show ((D.arc e₂).k + ((D.arc e₂).k - 1)).succ = (D.arc e₂).k + (D.arc e₂).k by omega,
        Function.iterate_add_apply]
      exact hd3_eq_d1.trans hw1
  have hrev1 : S.faceNext (dartMk e₂ true ⟨(D.arc e₂).k - 1, by omega⟩) =
      dartMk e₂ false ⟨(D.arc e₂).k - 1, by omega⟩ := by
    have hw0 := hiter_dart true ⟨(D.arc e₂).k - 1, by omega⟩
    have hw1 := hiter_dart false ⟨(D.arc e₂).k - 1, by omega⟩
    cases fwd₁
    · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_false, Nat.sub_self] at hw0 hw1
      rw [← hw0, ← Function.iterate_succ_apply' S.faceNext ((D.arc e₂).k + ((D.arc e₂).k - 1)),
        show ((D.arc e₂).k + ((D.arc e₂).k - 1)).succ = (D.arc e₂).k + (D.arc e₂).k by omega,
        Function.iterate_add_apply]
      exact hd3_eq_d1.trans hw1
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Nat.sub_self, add_zero] at hw0 hw1
      rw [← hw0, ← Function.iterate_succ_apply' S.faceNext ((D.arc e₂).k - 1),
        show ((D.arc e₂).k - 1).succ = (D.arc e₂).k by omega]
      exact hw1
  have hdeg_end1 : S.deg ⟨(e₂.1.1 : ℂ), hV_sub e₂.1.1.2⟩ = 1 := by
    have hdeg := hfix_deg (dartMk e₂ false ⟨0, by omega⟩) (by
      rw [hrev0]; apply Subtype.ext; apply Prod.ext <;> rfl)
    convert hdeg using 2
    apply Subtype.ext
    change (e₂.1.1 : ℂ) = ((D.subdivDartMk h0 e₂ false ⟨0, by omega⟩).1.2 : ℂ)
    rw [D.subdivDartMk_false_snd]; exact (D.arc e₂).hstart.symm
  have hdeg_end2 : S.deg ⟨(e₂.1.2 : ℂ), hV_sub e₂.1.2.2⟩ = 1 := by
    have hdeg := hfix_deg (dartMk e₂ true ⟨(D.arc e₂).k - 1, by omega⟩) (by
      rw [hrev1]; apply Subtype.ext; apply Prod.ext <;> rfl)
    convert hdeg using 2
    apply Subtype.ext
    change (e₂.1.2 : ℂ) = ((D.subdivDartMk h0 e₂ true ⟨(D.arc e₂).k - 1, by omega⟩).1.2 : ℂ)
    rw [D.subdivDartMk_true_snd]; dsimp only [PolyArc.segEnd]
    rw [show (⟨(D.arc e₂).k - 1 + 1, by omega⟩ : Fin ((D.arc e₂).k + 1)) =
        ⟨(D.arc e₂).k, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact (D.arc e₂).hend.symm
  have hbij_orbit : ∃ e_orb : Fin (S.facePeriod d₁) ≃ Bool × Fin (D.arc e₂).k,
      ∀ i, S.faceDart d₁ i = dartMk e₂ (e_orb i).1 (e_orb i).2 := by
    let pos : Bool × Fin (D.arc e₂).k → Fin (S.facePeriod d₁) := fun p =>
      ⟨if p.1 = fwd₁ then (if fwd₁ then p.2.1 else (D.arc e₂).k - 1 - p.2.1)
       else (D.arc e₂).k + (if !fwd₁ then p.2.1 else (D.arc e₂).k - 1 - p.2.1), by
         rw [hper_eq]; have := p.2.2; split_ifs <;> omega⟩
    have hpos_spec : ∀ p : Bool × Fin (D.arc e₂).k, S.faceDart d₁ (pos p) = dartMk e₂ p.1 p.2 :=
      fun p => hiter_dart p.1 p.2
    have hinj : Function.Injective pos := by
      intro p₁ p₂ h
      have hd := (hpos_spec p₁).symm.trans ((congr_arg (S.faceDart d₁) h).trans (hpos_spec p₂))
      obtain ⟨_, hf, hi⟩ := hdart_inj e₂ e₂ p₁.1 p₂.1 p₁.2 p₂.2 hd
      exact Prod.ext hf (Fin.ext hi)
    have hcard : Fintype.card (Bool × Fin (D.arc e₂).k) = Fintype.card (Fin (S.facePeriod d₁)) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, hper_eq]
    let e_inv := Equiv.ofBijective pos ((Fintype.bijective_iff_injective_and_card pos).mpr ⟨hinj, hcard⟩)
    refine ⟨e_inv.symm, fun i => ?_⟩
    have h1 := hpos_spec (e_inv.symm i)
    have h2 : pos (e_inv.symm i) = i := e_inv.apply_symm_apply i
    rwa [h2] at h1
  exact D.subdiv_isolated_edge_turn_le_zero h0 d₁ e₂ hper_eq hdeg_end1 hdeg_end2 hbij_orbit

/-- A crossing-free `GoodDrawing` yields a planar edge bound `|E| ≤ 3 |V|`. -/
private lemma crossing_free_card_edges_le {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (h0 : D.ordCrossings = 0) :
    Fintype.card (CanonEdge H) ≤ 3 * V.card := by
  let S := D.subdivGraph h0
  let Vorig : Finset S.V := (Finset.univ : Finset S.V).filter fun x => (x : ℂ) ∈ V
  have hVorig_card : Vorig.card = V.card := by
    refine Finset.card_bij (fun x _ => (x : ℂ)) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro z hz
      exact ⟨⟨z, D.subdivV_superset hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  let dartMk := D.subdivDartMk h0
  have hdeg_bend : ∀ v : S.V, v ∉ Vorig → S.deg v = 2 := fun v hv =>
    D.subdivGraph_deg_bend h0 v (fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hsum_orig : ∑ v ∈ Vorig, S.deg v = 2 * Fintype.card (CanonEdge H) :=
    D.subdivGraph_sum_orig h0
  have hex_orig_in_orbit : ∀ d₀ : S.SPDart,
      ∃ i : Fin (S.facePeriod d₀), (S.faceDart d₀ i).1.1 ∈ Vorig := by
    intro d₀
    obtain ⟨e, fwd, idx, rfl⟩ := D.subdivDartMk_surj h0 d₀
    have hreach : ∃ n : ℕ, (S.faceNext^[n] (dartMk e fwd idx)).1.1 ∈ Vorig := by
      cases fwd
      · refine ⟨idx.1 + 1, ?_⟩
        have h0' : S.faceNext^[idx.1] (dartMk e false idx) = dartMk e false ⟨0, by have := (D.arc e).hk; omega⟩ := by
          have h1 := D.subdiv_walk_bwd h0 e ((D.arc e).k - 1 - idx.1) (by omega)
          have h2 := D.subdiv_walk_bwd h0 e ((D.arc e).k - 1) (by have := (D.arc e).hk; omega)
          have h1' : S.faceNext^[(D.arc e).k - 1 - idx.1]
              (dartMk e false ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩) = dartMk e false idx := by
            convert h1 using 2; exact Fin.ext (by dsimp; have := idx.2; omega)
          rw [← h1', ← Function.iterate_add_apply,
            show idx.1 + ((D.arc e).k - 1 - idx.1) = (D.arc e).k - 1 by have := idx.2; omega]
          convert h2 using 2; exact Fin.ext (by dsimp; omega)
        rw [Function.iterate_succ_apply', h0']
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((D.subdivDartMk h0 e false ⟨0, by have := (D.arc e).hk; omega⟩).1.2 : ℂ) ∈ V
        rw [D.subdivDartMk_false_snd]; dsimp only [PolyArc.segStart]; rw [(D.arc e).hstart]; exact e.1.1.2
      · refine ⟨(D.arc e).k - idx.1, ?_⟩
        have h0' : S.faceNext^[(D.arc e).k - 1 - idx.1] (dartMk e true idx) =
            dartMk e true ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩ := by
          have hwf := D.subdiv_walk_fwd h0 e idx.1 idx.2
          simp only [Fin.eta] at hwf
          dsimp only [dartMk]
          rw [← hwf, ← Function.iterate_add_apply,
            show (D.arc e).k - 1 - idx.1 + idx.1 = (D.arc e).k - 1 by have := idx.2; omega]
          exact D.subdiv_walk_fwd h0 e ((D.arc e).k - 1) (by have := (D.arc e).hk; omega)
        have hstep_n : (D.arc e).k - idx.1 = ((D.arc e).k - 1 - idx.1) + 1 := by have := idx.2; omega
        rw [congrArg (fun n => S.faceNext^[n] _) hstep_n, Function.iterate_succ_apply', h0']
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((D.subdivDartMk h0 e true ⟨(D.arc e).k - 1, by have := (D.arc e).hk; omega⟩).1.2 : ℂ) ∈ V
        rw [D.subdivDartMk_true_snd]; dsimp only [PolyArc.segEnd]
        rw [show (⟨(D.arc e).k - 1 + 1, by have := (D.arc e).hk; omega⟩ : Fin ((D.arc e).k + 1)) =
            ⟨(D.arc e).k, by omega⟩ from Fin.ext (by dsimp; have := (D.arc e).hk; omega), (D.arc e).hend]
        exact e.1.2.2
    obtain ⟨n, hn⟩ := hreach
    refine ⟨⟨n % S.facePeriod (dartMk e fwd idx), Nat.mod_lt _ (S.facePeriod_pos _)⟩, ?_⟩
    dsimp only [StraightPlanarGraph.faceDart, StraightPlanarGraph.facePeriod]
    rw [Function.iterate_mod_minimalPeriod_eq]
    exact hn
  have hsmall_face : ∀ d₀ : S.SPDart,
      ((Finset.univ : Finset (Fin (S.facePeriod d₀))).filter fun i =>
        (S.faceDart d₀ i).1.1 ∈ Vorig).card < 3 →
      S.faceTurnSum d₀ ≤ 0 := by
    intro d₀ hlt3
    obtain ⟨i₀, hi₀⟩ := hex_orig_in_orbit d₀
    obtain ⟨_, hturn_eq, hcard_eq⟩ := D.subdiv_shift_invar h0 d₀ i₀
    rw [← hturn_eq]
    rw [← hcard_eq] at hlt3
    have hlt3' : ((Finset.univ : Finset (Fin (S.facePeriod (S.faceDart d₀ i₀)))).filter fun i =>
        ((S.faceDart (S.faceDart d₀ i₀) i).1.1 : ℂ) ∈ V).card < 3 := by
      convert hlt3 using 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    exact D.subdiv_small_face_turn_le_zero h0 (S.faceDart d₀ i₀) (Finset.mem_filter.mp hi₀).2 hlt3'
  have hres := S.subdiv_card_edges_le Vorig (Fintype.card (CanonEdge H)) hdeg_bend hsum_orig hsmall_face
  rwa [hVorig_card] at hres

/-- Erasing a single edge from a `GoodDrawing` drops `ordCrossings` by twice its crossings. -/
private def eraseEdge {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₀ : CanonEdge H) :
    GoodDrawing V (H.deleteEdges {s(e₀.1.1, e₀.1.2)}) where
  arc e := D.arc ⟨e.1, (H.deleteEdges_adj.mp e.2.1).1, e.2.2⟩
  hvert_not_bend _e j hj := D.hvert_not_bend _ j hj
  hvert_not_seg _e i v := D.hvert_not_seg _ i v
  hbend_disj _e₁ _e₂ hne j₁ j₂ hb1 hb2 :=
    D.hbend_disj _ _ (fun h => hne (Subtype.ext (congr_arg (fun z : CanonEdge H => z.1) h))) j₁ j₂ hb1 hb2
  hbend_not_seg _e₁ _e₂ hne j₁ i₂ hb1 :=
    D.hbend_not_seg _ _ (fun h => hne (Subtype.ext (congr_arg (fun z : CanonEdge H => z.1) h))) j₁ i₂ hb1
  hseg_transverse _e₁ _e₂ hne i₁ i₂ hne' :=
    D.hseg_transverse _ _ (fun h => hne (Subtype.ext (congr_arg (fun z : CanonEdge H => z.1) h))) i₁ i₂ hne'

/-- Base crossing inequality: `|E| ≤ 3 |V| + ordCrossings / 2`. -/
private lemma base_crossing_bound {V : Finset ℂ} :
    ∀ (m : ℕ) {H : SimpleGraph V} (D : GoodDrawing V H),
      D.ordCrossings ≤ m →
      Fintype.card (CanonEdge H) ≤ 3 * V.card + D.ordCrossings / 2 := by
  intro m
  induction m with
  | zero =>
    intro H D h0
    have hz : D.ordCrossings = 0 := Nat.le_zero.mp h0
    rw [hz]; simpa using D.crossing_free_card_edges_le hz
  | succ m ih =>
    intro H D hm
    by_cases h0 : D.ordCrossings = 0
    · rw [h0]; simpa using D.crossing_free_card_edges_le h0
    · -- Pick a crossing pair e₁ ≠ e₂
      have hex : ∃ e₁ : CanonEdge H, ∃ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          0 < D.segCrossCount e₁ e₂ := by
        by_contra hall; push Not at hall
        apply h0
        dsimp only [ordCrossings]
        refine Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ he₂ => ?_
        exact Nat.eq_zero_of_le_zero (hall e₁ e₂ he₂)
      obtain ⟨e₀, e₂, he₂, hpos⟩ := hex
      let H' := H.deleteEdges {s(e₀.1.1, e₀.1.2)}
      let D' := D.eraseEdge e₀
      -- Inclusion map emb : CanonEdge H' ↪ CanonEdge H with image = univ.erase e₀
      let emb : CanonEdge H' → CanonEdge H :=
        fun e => ⟨e.1, (H.deleteEdges_adj.mp e.2.1).1, e.2.2⟩
      have hemb_inj : Function.Injective emb :=
        fun a b h => Subtype.ext (congr_arg (fun z : CanonEdge H => z.1) h)
      have hemb_ne : ∀ e : CanonEdge H', emb e ≠ e₀ := by
        intro e h
        have hnot := (H.deleteEdges_adj.mp e.2.1).2
        have hp : e.1 = e₀.1 := congr_arg Subtype.val h
        apply hnot
        simp [hp]
      have hbij_erase : ∃ ev : CanonEdge H' ≃ { e : CanonEdge H // e ≠ e₀ },
          ∀ e, (ev e).1 = emb e := by
        let f : CanonEdge H' → { e : CanonEdge H // e ≠ e₀ } := fun e => ⟨emb e, hemb_ne e⟩
        refine ⟨Equiv.ofBijective f ⟨fun a b h => hemb_inj (congr_arg Subtype.val h), ?_⟩, fun _ => rfl⟩
        rintro ⟨e, hne⟩
        have hnot_sym : s(e.1.1, e.1.2) ≠ s(e₀.1.1, e₀.1.2) := by
          intro hsym
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (Subtype.ext (Prod.ext h1 h2))
          · exact cLt_asymm e.2.2 (h1 ▸ h2 ▸ e₀.2.2)
        refine ⟨⟨e.1, H.deleteEdges_adj.mpr ⟨e.2.1, by simpa using hnot_sym⟩, e.2.2⟩,
          Subtype.ext rfl⟩
      obtain ⟨ev, hev⟩ := hbij_erase
      have hcard' : Fintype.card (CanonEdge H) = Fintype.card (CanonEdge H') + 1 := by
        have h1 : Fintype.card (CanonEdge H') = ((Finset.univ : Finset (CanonEdge H)).erase e₀).card := by
          rw [Fintype.card_congr ev, ← Fintype.card_coe]
          refine Fintype.card_congr
            ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
             fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
             fun _ => rfl, fun _ => rfl⟩
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ]
        have : 1 ≤ Fintype.card (CanonEdge H) := Fintype.card_pos_iff.mpr ⟨e₀⟩
        omega
      -- ordCrossings D' + 2 ≤ ordCrossings D
      have hcr_drop : D'.ordCrossings + 2 ≤ D.ordCrossings := by
        have hcr_eq : D'.ordCrossings =
            ∑ x ∈ (Finset.univ : Finset (CanonEdge H)).erase e₀,
              ∑ y ∈ ((Finset.univ : Finset (CanonEdge H)).erase e₀).erase x,
                D.segCrossCount x y := by
          have hsum_inst : D'.ordCrossings =
              @Finset.sum (CanonEdge H') ℕ _ (@Finset.univ (CanonEdge H') inferInstance)
                (fun e₁ => @Finset.sum (CanonEdge H') ℕ _ ((@Finset.univ (CanonEdge H') inferInstance).erase e₁)
                  (fun e₂ => D'.segCrossCount e₁ e₂)) := by
            dsimp only [ordCrossings]
            refine Finset.sum_congr (by ext; simp) fun e₁ _ => Finset.sum_congr (by ext; simp) fun e₂ _ => rfl
          rw [hsum_inst]
          refine Finset.sum_bij (fun e _ => emb e) ?_ ?_ ?_ ?_
          · intro e _; exact Finset.mem_erase.mpr ⟨hemb_ne e, Finset.mem_univ _⟩
          · intro a _ b _ h; exact hemb_inj h
          · intro x hx
            have hne : x ≠ e₀ := (Finset.mem_erase.mp hx).1
            exact ⟨ev.symm ⟨x, hne⟩, Finset.mem_univ _, by rw [← hev, Equiv.apply_symm_apply]⟩
          · intro e₁ _
            refine Finset.sum_bij (fun e₂ _ => emb e₂) ?_ ?_ ?_ ?_
            · intro e₂ he₂
              exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp he₂).1 (hemb_inj h),
                Finset.mem_erase.mpr ⟨hemb_ne e₂, Finset.mem_univ _⟩⟩
            · intro a _ b _ h; exact hemb_inj h
            · intro y hy
              have hy1 : y ≠ emb e₁ := (Finset.mem_erase.mp hy).1
              have hy0 : y ≠ e₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
              refine ⟨ev.symm ⟨y, hy0⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
                by rw [← hev, Equiv.apply_symm_apply]⟩
              intro heq; apply hy1
              have := congr_arg (fun z => (ev z).1) heq
              rw [Equiv.apply_symm_apply, hev] at this; exact this
            · intro e₂ _; rfl
        have hdecomp : D.ordCrossings = D'.ordCrossings +
            2 * ∑ x ∈ (Finset.univ : Finset (CanonEdge H)).erase e₀, D.segCrossCount e₀ x := by
          conv_lhs => dsimp only [ordCrossings]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), hcr_eq]
          have hinner : ∀ x ∈ (Finset.univ : Finset (CanonEdge H)).erase e₀,
              ∑ y ∈ (Finset.univ : Finset (CanonEdge H)).erase x, D.segCrossCount x y =
                D.segCrossCount e₀ x +
                  ∑ y ∈ ((Finset.univ : Finset (CanonEdge H)).erase e₀).erase x,
                    D.segCrossCount x y := by
            intro x hx
            have hne : e₀ ≠ x := (Finset.mem_erase.mp hx).1.symm
            have hmem : e₀ ∈ (Finset.univ : Finset (CanonEdge H)).erase x :=
              Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hmem, D.segCrossCount_comm x e₀, Finset.erase_right_comm]
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
          ring
        have hsum_ge1 : 1 ≤ ∑ x ∈ (Finset.univ : Finset (CanonEdge H)).erase e₀,
            D.segCrossCount e₀ x := by
          have := Finset.single_le_sum (f := fun x => D.segCrossCount e₀ x) (fun _ _ => Nat.zero_le _) he₂
          omega
        omega
      have hih : Fintype.card (CanonEdge H') ≤ 3 * V.card + D'.ordCrossings / 2 := by
        convert ih D' (by omega)
      omega

/-- Restriction of a `GoodDrawing V H` to a vertex subset `U ⊆ V`. -/
private def induce {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (U : Finset ℂ) (hUV : U ⊆ V) :
    GoodDrawing U (H.comap (fun u : U => ⟨u.1, hUV u.2⟩)) where
  arc e := D.arc ⟨(⟨e.1.1.1, hUV e.1.1.2⟩, ⟨e.1.2.1, hUV e.1.2.2⟩), e.2.1, e.2.2⟩
  hvert_not_bend _e j hj hm := D.hvert_not_bend _ j hj (hUV hm)
  hvert_not_seg _e i v := D.hvert_not_seg _ i ⟨v.1, hUV v.2⟩
  hbend_disj _e₁ _e₂ hne j₁ j₂ hb1 hb2 :=
    D.hbend_disj _ _ (fun h => hne (Subtype.ext (Prod.ext
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.1 : ℂ)) h))
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.2 : ℂ)) h))))) j₁ j₂ hb1 hb2
  hbend_not_seg _e₁ _e₂ hne j₁ i₂ hb1 :=
    D.hbend_not_seg _ _ (fun h => hne (Subtype.ext (Prod.ext
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.1 : ℂ)) h))
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.2 : ℂ)) h))))) j₁ i₂ hb1
  hseg_transverse _e₁ _e₂ hne i₁ i₂ hne' :=
    D.hseg_transverse _ _ (fun h => hne (Subtype.ext (Prod.ext
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.1 : ℂ)) h))
      (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.2 : ℂ)) h))))) i₁ i₂ hne'

/-- Weighted binomial subset sum: probability that a fixed `A ⊆ V` is contained in a random
subset `U ⊆ V` (each element kept independently with probability `p`) equals `p ^ A.card`. -/
private lemma powerset_prob_subset {α : Type*} [DecidableEq α] (V A : Finset α) (hAV : A ⊆ V)
    (p : ℝ) :
    ∑ U ∈ V.powerset,
      (if A ⊆ U then p ^ U.card * (1 - p) ^ (V.card - U.card) else 0) = p ^ A.card := by
  classical
  let W := V \ A
  have hdisj : Disjoint A W := Finset.disjoint_sdiff
  have hunion : A ∪ W = V := Finset.union_sdiff_of_subset hAV
  have hcardV : V.card = A.card + W.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsum : ∑ U ∈ V.powerset,
      (if A ⊆ U then p ^ U.card * (1 - p) ^ (V.card - U.card) else 0) =
      ∑ T ∈ W.powerset, p ^ (A.card + T.card) * (1 - p) ^ (W.card - T.card) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun U _ => U \ A) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_filter, Finset.mem_powerset] at hU
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hU.1 le_rfl
    · intro U₁ hU₁ U₂ hU₂ heq
      rw [Finset.mem_filter] at hU₁ hU₂
      rw [← Finset.union_sdiff_of_subset hU₁.2, ← Finset.union_sdiff_of_subset hU₂.2, heq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hdisjAT : Disjoint A T := Disjoint.mono_right hT hdisj
      refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hAV (hT.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
      exact Finset.union_sdiff_cancel_left hdisjAT
    · intro U hU
      rw [Finset.mem_filter, Finset.mem_powerset] at hU
      have hdisjU : Disjoint A (U \ A) := Finset.disjoint_sdiff
      have hcardU : U.card = A.card + (U \ A).card := by
        rw [← Finset.card_union_of_disjoint hdisjU, Finset.union_sdiff_of_subset hU.2]
      have hsub : V.card - U.card = W.card - (U \ A).card := by omega
      rw [hsub, hcardU]
  rw [hsum]
  have hfactor : ∀ T ∈ W.powerset,
      p ^ (A.card + T.card) * (1 - p) ^ (W.card - T.card) =
        p ^ A.card * (p ^ T.card * (1 - p) ^ (W.card - T.card)) := fun T _ => by
    rw [pow_add]; ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  -- Evaluate ∑ T ∈ W.powerset, p^|T| (1-p)^(|W|-|T|) = (p + (1 - p))^|W| = 1
  have htot : ∑ T ∈ W.powerset, p ^ T.card * (1 - p) ^ (W.card - T.card) = 1 := by
    have h1 : ∀ (S : Finset α),
        ∑ T ∈ S.powerset, p ^ T.card * (1 - p) ^ (S.card - T.card) = (p + (1 - p)) ^ S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
        · have hcard_ins : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
          have hA : ∑ T ∈ S.powerset, p ^ T.card * (1 - p) ^ ((insert a S).card - T.card) =
              (1 - p) * ∑ T ∈ S.powerset, p ^ T.card * (1 - p) ^ (S.card - T.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT => ?_
            have hle : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
            rw [hcard_ins, show S.card + 1 - T.card = (S.card - T.card) + 1 by omega, pow_succ]
            ring
          have hB : ∑ T ∈ S.powerset,
              p ^ (insert a T).card * (1 - p) ^ ((insert a S).card - (insert a T).card) =
              p * ∑ T ∈ S.powerset, p ^ T.card * (1 - p) ^ (S.card - T.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT => ?_
            have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
            rw [Finset.card_insert_of_notMem haT, hcard_ins,
              show S.card + 1 - (T.card + 1) = S.card - T.card by omega, pow_succ]
            ring
          rw [hA, hB, ih, hcard_ins, pow_succ]; ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have h2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have := congr_arg (fun s => Finset.erase s a) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro T hT hT'
          rcases Finset.mem_image.mp hT' with ⟨T', _, rfl⟩
          exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a T'))
    rw [h1 W]; simp
  rw [htot, mul_one]

/-- Crossing Lemma for a `GoodDrawing` with no crossings between adjacent edges:
if `6 * |V| ≤ |E|`, then `|E|³ / (72 * |V|²) ≤ ordCrossings D / 2`. -/
private lemma crossing_lemma_of_no_adj {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H)
    (hno_adj : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ → 0 < D.segCrossCount e₁ e₂ →
      e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2)
    (hE : 6 * V.card ≤ Fintype.card (CanonEdge H)) :
    ((Fintype.card (CanonEdge H) : ℝ) ^ 3) / (72 * (V.card : ℝ) ^ 2) ≤
      (D.ordCrossings : ℝ) / 2 := by
  classical
  by_cases hV0 : V.card = 0
  · have : Fintype.card (CanonEdge H) = 0 := by
      have hempty : IsEmpty V := ⟨fun v => by
        have he := Finset.card_eq_zero.mp hV0
        exact Finset.notMem_empty v.1 (he ▸ v.2)⟩
      exact Fintype.card_eq_zero_iff.mpr ⟨fun e => hempty.false e.1.1⟩
    simp [hV0]; positivity
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hV0
  have hEpos : (0 : ℝ) < (Fintype.card (CanonEdge H) : ℝ) := by
    have : 0 < Fintype.card (CanonEdge H) := by omega
    exact_mod_cast this
  let p : ℝ := 6 * (V.card : ℝ) / (Fintype.card (CanonEdge H) : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hEpos).mpr (by exact_mod_cast hE)
  let w : Finset ℂ → ℝ := fun U => p ^ U.card * (1 - p) ^ (V.card - U.card)
  have hw_nonneg : ∀ U ∈ V.powerset, 0 ≤ w U := fun U _ => by
    dsimp only [w]; exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  -- Step 1: For every U ⊆ V, relate |E(U)| and ordCrossings(D.induce U) to indicator sums
  have hU_bound : ∀ U ∈ V.powerset,
      (∑ e : CanonEdge H, if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) ≤
        3 * (U.card : ℝ) +
        (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0) / 2 := by
    intro U hU
    have hUV : U ⊆ V := Finset.mem_powerset.mp hU
    let HU := H.comap (fun u : U => ⟨u.1, hUV u.2⟩)
    let DU := D.induce U hUV
    have hbase := DU.base_crossing_bound DU.ordCrossings le_rfl
    have hbaseR : (Fintype.card (CanonEdge HU) : ℝ) ≤
        3 * (U.card : ℝ) + (DU.ordCrossings : ℝ) / 2 := by
      have h1 : (Fintype.card (CanonEdge HU) : ℝ) ≤
          (3 * U.card + DU.ordCrossings / 2 : ℕ) := by exact_mod_cast hbase
      have hdiv : ((DU.ordCrossings / 2 : ℕ) : ℝ) ≤ (DU.ordCrossings : ℝ) / 2 := by
        have : 2 * (DU.ordCrossings / 2) ≤ DU.ordCrossings := Nat.mul_div_le _ 2
        have h' : (2 : ℝ) * ((DU.ordCrossings / 2 : ℕ) : ℝ) ≤ (DU.ordCrossings : ℝ) := by exact_mod_cast this
        linarith
      push_cast at h1; linarith
    -- Lift map: CanonEdge HU → CanonEdge H
    let liftE : CanonEdge HU → CanonEdge H :=
      fun e => ⟨(⟨e.1.1.1, hUV e.1.1.2⟩, ⟨e.1.2.1, hUV e.1.2.2⟩), e.2.1, e.2.2⟩
    have hlift_inj : Function.Injective liftE := fun a b h =>
      Subtype.ext (Prod.ext
        (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.1 : ℂ)) h))
        (Subtype.ext (congr_arg (fun x : CanonEdge H => (x.1.2 : ℂ)) h)))
    have hcard_E : (Fintype.card (CanonEdge HU) : ℝ) =
        ∑ e : CanonEdge H, if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      congr 1
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun e _ => liftE e) ?_ ?_ ?_
      · intro e _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact e.1.1.2
        · exact e.1.2.2
      · intro a _ b _ h; exact hlift_inj h
      · intro e he
        have hsub := (Finset.mem_filter.mp he).2
        have hu1 : (e.1.1 : ℂ) ∈ U := hsub (Finset.mem_insert_self _ _)
        have hu2 : (e.1.2 : ℂ) ∈ U := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact ⟨⟨(⟨e.1.1.1, hu1⟩, ⟨e.1.2.1, hu2⟩), e.2.1, e.2.2⟩, Finset.mem_univ _, rfl⟩
    have hcr_U : (DU.ordCrossings : ℝ) =
        ∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0 := by
      dsimp only [ordCrossings]
      push_cast
      have hfilt1 : ∀ (F : CanonEdge H → ℝ),
          ∑ e₁ : CanonEdge HU, F (liftE e₁) =
            ∑ e₁ : CanonEdge H, if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ)} : Finset ℂ) ⊆ U then F e₁ else 0 := by
        intro F
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ => liftE e) ?_ ?_ ?_ ?_
        · intro e _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact e.1.1.2
          · exact e.1.2.2
        · intro a _ b _ h; exact hlift_inj h
        · intro e he
          have hsub := (Finset.mem_filter.mp he).2
          have hu1 : (e.1.1 : ℂ) ∈ U := hsub (Finset.mem_insert_self _ _)
          have hu2 : (e.1.2 : ℂ) ∈ U := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact ⟨⟨(⟨e.1.1.1, hu1⟩, ⟨e.1.2.1, hu2⟩), e.2.1, e.2.2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hinner : ∀ e₁ : CanonEdge HU,
          ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge HU)).erase e₁, (DU.segCrossCount e₁ e₂ : ℝ) =
          ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase (liftE e₁),
            if ({((liftE e₁).1.1 : ℂ), ((liftE e₁).1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
            then (D.segCrossCount (liftE e₁) e₂ : ℝ) else 0 := by
        intro e₁
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e₂ _ => liftE e₂) ?_ ?_ ?_ ?_
        · intro e₂ he₂
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp he₂).1 (hlift_inj h), Finset.mem_univ _⟩, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact e₁.1.1.2
          · exact e₁.1.2.2
          · exact e₂.1.1.2
          · exact e₂.1.2.2
        · intro a _ b _ h; exact hlift_inj h
        · intro e₂ he₂
          rw [Finset.mem_filter, Finset.mem_erase] at he₂
          have hsub := he₂.2
          have hu1 : (e₂.1.1 : ℂ) ∈ U := hsub (by simp)
          have hu2 : (e₂.1.2 : ℂ) ∈ U := hsub (by simp)
          let e₂' : CanonEdge HU := ⟨(⟨e₂.1.1.1, hu1⟩, ⟨e₂.1.2.1, hu2⟩), e₂.2.1, e₂.2.2⟩
          refine ⟨e₂', Finset.mem_erase.mpr ⟨fun h => he₂.1.1 (by have := congr_arg liftE h; exact this), Finset.mem_univ _⟩, rfl⟩
        · intro e₂ _; rfl
      have houter : ∑ e₁ : CanonEdge HU,
          ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge HU)).erase e₁, (DU.segCrossCount e₁ e₂ : ℝ) =
          ∑ e₁ : CanonEdge HU,
            ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase (liftE e₁),
              if ({((liftE e₁).1.1 : ℂ), ((liftE e₁).1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
              then (D.segCrossCount (liftE e₁) e₂ : ℝ) else 0 :=
        Finset.sum_congr rfl fun e₁ _ => hinner e₁
      change ∑ e₁ : CanonEdge HU, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge HU)).erase e₁, (DU.segCrossCount e₁ e₂ : ℝ) = _
      rw [houter, hfilt1 (fun e₁ => ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
        if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
        then (D.segCrossCount e₁ e₂ : ℝ) else 0)]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      split_ifs with h1
      · rfl
      · symm
        refine Finset.sum_eq_zero fun e₂ _ => ?_
        rw [ite_eq_right]
        intro h4; apply h1
        intro z hz
        apply h4
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · left; rfl
        · right; left; rfl
    rw [← hcard_E, ← hcr_U]
    exact hbaseR
  -- Step 2: Multiply by w U and sum over U ∈ V.powerset!
  have hsum_ineq :
      ∑ U ∈ V.powerset, w U *
        (∑ e : CanonEdge H, if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) ≤
      ∑ U ∈ V.powerset, w U *
        (3 * (U.card : ℝ) +
        (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0) / 2) :=
    Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (hU_bound U hU) (hw_nonneg U hU)
  -- Evaluate the 3 weighted expectations!
  have hexp_E : ∑ U ∈ V.powerset, w U *
        (∑ e : CanonEdge H, if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) =
      p ^ 2 * (Fintype.card (CanonEdge H) : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ e : CanonEdge H,
        ∑ U ∈ V.powerset, w U * (if ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) =
        p ^ 2 := by
      intro e
      have hsub : ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ) ⊆ V := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact e.1.1.2
        · exact e.1.2.2
      have hcard2 : ({(e.1.1 : ℂ), (e.1.2 : ℂ)} : Finset ℂ).card = 2 :=
        Finset.card_pair (fun h => H.ne_of_adj e.2.1 (Subtype.ext h))
      have heq := powerset_prob_subset V {(e.1.1 : ℂ), (e.1.2 : ℂ)} hsub p
      rw [hcard2] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun U _ => ?_
      split_ifs <;> simp [w]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hexp_V : ∑ U ∈ V.powerset, w U * (U.card : ℝ) = p * (V.card : ℝ) := by
    have hcard_sum : ∀ U ∈ V.powerset, (U.card : ℝ) =
        ∑ v ∈ V, if ({v} : Finset ℂ) ⊆ U then (1 : ℝ) else 0 := by
      intro U hU
      rw [Finset.sum_boole]
      congr 1
      have hfilt : V.filter (fun v => ({v} : Finset ℂ) ⊆ U) = U := by
        ext v; simp only [Finset.mem_filter, Finset.singleton_subset_iff]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hU h, h⟩⟩
      rw [hfilt]
    rw [Finset.sum_congr rfl fun U hU => by rw [hcard_sum U hU, Finset.mul_sum]]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ V,
        ∑ U ∈ V.powerset, w U * (if ({v} : Finset ℂ) ⊆ U then (1 : ℝ) else 0) = p := by
      intro v hv
      have heq := powerset_prob_subset V {v} (Finset.singleton_subset_iff.mpr hv) p
      simp only [Finset.card_singleton, pow_one] at heq
      rw [← heq]
      refine Finset.sum_congr rfl fun U _ => ?_
      split_ifs <;> simp [w]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hexp_cr : ∑ U ∈ V.powerset, w U *
        (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0) =
      p ^ 4 * (D.ordCrossings : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ e₁ : CanonEdge H,
        ∑ U ∈ V.powerset, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          w U * (if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
            then (D.segCrossCount e₁ e₂ : ℝ) else 0) =
        p ^ 4 * ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁, (D.segCrossCount e₁ e₂ : ℝ) := by
      intro e₁
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ he₂ => ?_
      have hne : e₁ ≠ e₂ := (Finset.mem_erase.mp he₂).1.symm
      by_cases hcr0 : D.segCrossCount e₁ e₂ = 0
      · simp [hcr0]
      · have hpos : 0 < D.segCrossCount e₁ e₂ := Nat.pos_of_ne_zero hcr0
        obtain ⟨h11, h12, h21, h22⟩ := hno_adj e₁ e₂ hne hpos
        let A : Finset ℂ := {(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)}
        have hAV : A ⊆ V := by
          intro z hz; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact e₁.1.1.2
          · exact e₁.1.2.2
          · exact e₂.1.1.2
          · exact e₂.1.2.2
        have hcard4 : A.card = 4 := by
          have hc12 : (e₁.1.1 : ℂ) ≠ (e₁.1.2 : ℂ) := fun h => H.ne_of_adj e₁.2.1 (Subtype.ext h)
          have hc34 : (e₂.1.1 : ℂ) ≠ (e₂.1.2 : ℂ) := fun h => H.ne_of_adj e₂.2.1 (Subtype.ext h)
          have hc13 : (e₁.1.1 : ℂ) ≠ (e₂.1.1 : ℂ) := fun h => h11 (Subtype.ext h)
          have hc14 : (e₁.1.1 : ℂ) ≠ (e₂.1.2 : ℂ) := fun h => h12 (Subtype.ext h)
          have hc23 : (e₁.1.2 : ℂ) ≠ (e₂.1.1 : ℂ) := fun h => h21 (Subtype.ext h)
          have hc24 : (e₁.1.2 : ℂ) ≠ (e₂.1.2 : ℂ) := fun h => h22 (Subtype.ext h)
          dsimp only [A]
          rw [Finset.card_insert_of_notMem (by simp [hc12, hc13, hc14]),
            Finset.card_insert_of_notMem (by simp [hc23, hc24]),
            Finset.card_pair hc34]
        have heq := powerset_prob_subset V A hAV p
        rw [hcard4] at heq
        have hrw : ∑ U ∈ V.powerset, w U * (if A ⊆ U then (D.segCrossCount e₁ e₂ : ℝ) else 0) =
            (D.segCrossCount e₁ e₂ : ℝ) * ∑ U ∈ V.powerset, if A ⊆ U then w U else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => ?_
          split_ifs <;> ring
        rw [hrw, heq]; ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    dsimp only [ordCrossings]
    push_cast; rfl
  -- Combine expectations and simplify algebraically!
  have hcomb : p ^ 2 * (Fintype.card (CanonEdge H) : ℝ) ≤
      3 * (p * (V.card : ℝ)) + p ^ 4 * (D.ordCrossings : ℝ) / 2 := by
    have hsplit : ∑ U ∈ V.powerset, w U *
        (3 * (U.card : ℝ) +
        (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
          if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
          then (D.segCrossCount e₁ e₂ : ℝ) else 0) / 2) =
        3 * (∑ U ∈ V.powerset, w U * (U.card : ℝ)) +
        (∑ U ∈ V.powerset, w U *
          (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
            if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
            then (D.segCrossCount e₁ e₂ : ℝ) else 0)) / 2 := by
      have hterm : ∀ U ∈ V.powerset,
          w U * (3 * (U.card : ℝ) +
            (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
              if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
              then (D.segCrossCount e₁ e₂ : ℝ) else 0) / 2) =
          3 * (w U * (U.card : ℝ)) +
          (w U * (∑ e₁ : CanonEdge H, ∑ e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁,
            if ({(e₁.1.1 : ℂ), (e₁.1.2 : ℂ), (e₂.1.1 : ℂ), (e₂.1.2 : ℂ)} : Finset ℂ) ⊆ U
            then (D.segCrossCount e₁ e₂ : ℝ) else 0)) / 2 := fun U _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hexp_E, hsplit, hexp_V, hexp_cr] at hsum_ineq
    linarith
  have hp_pos : 0 < p := div_pos (by positivity) hEpos
  have h1 : 18 * (V.card : ℝ) ^ 2 / (Fintype.card (CanonEdge H) : ℝ) ≤
      p ^ 4 * ((D.ordCrossings : ℝ) / 2) := by
    have hlhs : p ^ 2 * (Fintype.card (CanonEdge H) : ℝ) - 3 * (p * (V.card : ℝ)) =
        18 * (V.card : ℝ) ^ 2 / (Fintype.card (CanonEdge H) : ℝ) := by
      dsimp only [p]; field_simp; ring
    linarith
  have h2 : p ^ 4 = 1296 * (V.card : ℝ) ^ 4 / (Fintype.card (CanonEdge H) : ℝ) ^ 4 := by
    dsimp only [p]; rw [div_pow]; ring
  rw [h2] at h1
  have hmul := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (Fintype.card (CanonEdge H) : ℝ) ^ 4 / (1296 * (V.card : ℝ) ^ 4) by positivity)
  have hL : (Fintype.card (CanonEdge H) : ℝ) ^ 4 / (1296 * (V.card : ℝ) ^ 4) *
      (18 * (V.card : ℝ) ^ 2 / (Fintype.card (CanonEdge H) : ℝ)) =
      (Fintype.card (CanonEdge H) : ℝ) ^ 3 / (72 * (V.card : ℝ) ^ 2) := by
    field_simp; ring
  have hR : (Fintype.card (CanonEdge H) : ℝ) ^ 4 / (1296 * (V.card : ℝ) ^ 4) *
      (1296 * (V.card : ℝ) ^ 4 / (Fintype.card (CanonEdge H) : ℝ) ^ 4 *
        ((D.ordCrossings : ℝ) / 2)) = (D.ordCrossings : ℝ) / 2 := by
    field_simp
  linarith

end GoodDrawing

/-! ### Part 4B: Uncrossing Adjacent Edges and Full Crossing Lemma -/

private lemma left_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) :
    a ∉ openSegment ℝ a b := by
  intro h
  obtain ⟨t, ht0, _, heq⟩ := mem_openSegment_iff_param.mp h
  have h0 : (t : ℂ) * (b - a) = 0 := by linear_combination -heq
  exact hab ((sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr ht0.ne'))).symm)

private lemma right_notMem_openSegment_of_ne {a b : ℂ} (hab : a ≠ b) :
    b ∉ openSegment ℝ a b := by
  rw [openSegment_symm]
  exact left_notMem_openSegment_of_ne hab.symm

namespace PolyArc

/-- Reversal of a simple polygonal arc `a → b` to `b → a`. -/
private def rev {a b : ℂ} (A : PolyArc a b) : PolyArc b a where
  k := A.k
  hk := A.hk
  pts j := A.pts ⟨A.k - j.1, by have := j.2; omega⟩
  hstart := by simpa using A.hend
  hend := by simpa using A.hstart
  hinj i j h := by
    have hval := congr_arg Fin.val (A.hinj h)
    dsimp at hval
    have hi := i.2; have hj := j.2
    exact Fin.ext (by omega)
  hno_pt_on_seg i j hm := by
    have hi := i.2
    have hidx : (⟨A.k - i.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - i.1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨A.k - (i.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - i.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hidx2, openSegment_symm] at hm
    exact A.hno_pt_on_seg ⟨A.k - 1 - i.1, by omega⟩ ⟨A.k - j.1, by have := j.2; omega⟩ hm
  hdisj_seg i j hij := by
    have hi := i.2; have hj := j.2
    have hi1 : (⟨A.k - i.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - i.1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hi2 : (⟨A.k - (i.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - i.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hj1 : (⟨A.k - j.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - j.1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hj2 : (⟨A.k - (j.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - j.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hi1, hi2, hj1, hj2]
    have hbase := A.hdisj_seg ⟨A.k - 1 - i.1, by omega⟩ ⟨A.k - 1 - j.1, by omega⟩
      (fun h => hij (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)))
    dsimp only [segOpen, segStart, segEnd] at hbase
    rw [openSegment_symm (𝕜 := ℝ) (x := A.pts ⟨A.k - 1 - i.1, by omega⟩),
      openSegment_symm (𝕜 := ℝ) (x := A.pts ⟨A.k - 1 - j.1, by omega⟩)] at hbase
    exact hbase

private lemma rev_segOpen {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) :
    A.rev.segOpen i = A.segOpen ⟨A.k - 1 - i.1, by have := i.2; omega⟩ := by
  dsimp only [segOpen, segStart, segEnd, rev]
  have hi := i.2
  have h1 : (⟨A.k - i.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - i.1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨A.k - (i.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - i.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2, openSegment_symm]

private lemma rev_segDir {a b : ℂ} (A : PolyArc a b) (i : Fin A.k) :
    A.rev.segEnd i - A.rev.segStart i =
      -(A.segEnd ⟨A.k - 1 - i.1, by have := i.2; omega⟩ -
        A.segStart ⟨A.k - 1 - i.1, by have := i.2; omega⟩) := by
  dsimp only [segStart, segEnd, rev]
  have hi := i.2
  have h1 : (⟨A.k - i.1, by omega⟩ : Fin (A.k + 1)) = ⟨(A.k - 1 - i.1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨A.k - (i.1 + 1), by omega⟩ : Fin (A.k + 1)) = ⟨A.k - 1 - i.1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2]; ring

private lemma rev_isBend {a b : ℂ} (A : PolyArc a b) (j : Fin (A.k + 1)) :
    A.rev.isBend j ↔ A.isBend ⟨A.k - j.1, by have := j.2; omega⟩ := by
  dsimp only [isBend, rev]
  have hj := j.2
  omega

/-- Parameter `t ∈ (0, 1)` of a point `x ∈ A.segOpen i`. -/
private lemma segOpen_param_uniq {p q x : ℂ} (hne : p ≠ q) {t₁ t₂ : ℝ}
    (h1 : x = p + (t₁ : ℂ) * (q - p)) (h2 : x = p + (t₂ : ℂ) * (q - p)) : t₁ = t₂ := by
  have hsub : ((t₁ - t₂ : ℝ) : ℂ) * (q - p) = 0 := by
    push_cast; linear_combination h2 - h1
  have h0 : ((t₁ - t₂ : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne.symm)
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)

/-- Vertex sequence of a spliced arc: prefix of `P` through `iP`, bypass `[a, b]`, suffix of `Q` from `iQ`. -/
private def splicePts {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ) : Fin ((iP.1 + 2 + (Q.k - iQ.1)) + 1) → ℂ := fun r =>
  if h1 : r.1 ≤ iP.1 then P.pts ⟨r.1, by have := iP.2; omega⟩
  else if r.1 = iP.1 + 1 then a
  else if r.1 = iP.1 + 2 then b
  else Q.pts ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩

private lemma splicePts_seg_form {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ) (s : Fin (iP.1 + 2 + (Q.k - iQ.1))) :
    openSegment ℝ (splicePts P Q iP iQ a b ⟨s.1, by omega⟩)
                  (splicePts P Q iP iQ a b ⟨s.1 + 1, by omega⟩) =
      if h1 : s.1 < iP.1 then P.segOpen ⟨s.1, by have := iP.2; omega⟩
      else if s.1 = iP.1 then openSegment ℝ (P.segStart iP) a
      else if s.1 = iP.1 + 1 then openSegment ℝ a b
      else if s.1 = iP.1 + 2 then openSegment ℝ b (Q.segEnd iQ)
      else Q.segOpen ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩ := by
  have hs := s.2
  dsimp only [splicePts]
  by_cases h1 : s.1 < iP.1
  · rw [dite_eq_left h1, dite_eq_left (by omega), dite_eq_left (by omega)]; rfl
  · rw [dite_eq_right h1]
    by_cases h2 : s.1 = iP.1
    · rw [ite_eq_left h2, dite_eq_left (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; dsimp [PolyArc.segStart]; congr 1; exact Fin.ext h2
    · rw [ite_eq_right h2]
      by_cases h3 : s.1 = iP.1 + 1
      · rw [ite_eq_left h3, dite_eq_right (by omega), ite_eq_left h3,
          dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right h3]
        by_cases h4 : s.1 = iP.1 + 2
        · rw [ite_eq_left h4, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h4,
            dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          congr 1; dsimp [PolyArc.segEnd]; congr 1; exact Fin.ext (by dsimp; omega)
        · rw [ite_eq_right h4, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4,
            dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp [PolyArc.segOpen, PolyArc.segStart, PolyArc.segEnd]
          congr 2; exact Fin.ext (by dsimp; omega)

/-- Construct a spliced `PolyArc u v₂` by taking the prefix of `P` up to `a ∈ P.segOpen iP`,
then a single bypass chord `[a, b]`, then the suffix of `Q` from `b ∈ Q.segOpen iQ`. -/
private def splice {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ)
    (tP tQ : ℝ) (htP0 : 0 < tP) (htP1 : tP < 1) (htQ0 : 0 < tQ) (htQ1 : tQ < 1)
    (ha_eq : a = P.segStart iP + (tP : ℂ) * (P.segEnd iP - P.segStart iP))
    (hb_eq : b = Q.segStart iQ + (tQ : ℂ) * (Q.segEnd iQ - Q.segStart iQ))
    (hab_ne : a ≠ b)
    (ha_not_Q : ∀ j : Fin (Q.k + 1), iQ.1 < j.1 → a ≠ Q.pts j)
    (hb_not_P : ∀ j : Fin (P.k + 1), j.1 ≤ iP.1 → b ≠ P.pts j)
    (hPQ_pts : ∀ (jP : Fin (P.k + 1)) (jQ : Fin (Q.k + 1)),
      jP.1 ≤ iP.1 → iQ.1 < jQ.1 → P.pts jP ≠ Q.pts jQ)
    (hP_no_Qseg : ∀ (jP : Fin (P.k + 1)) (sQ : Fin Q.k),
      jP.1 ≤ iP.1 → iQ.1 ≤ sQ.1 → P.pts jP ∉ Q.segOpen sQ)
    (hQ_no_Pseg : ∀ (jQ : Fin (Q.k + 1)) (sP : Fin P.k),
      iQ.1 < jQ.1 → sP.1 ≤ iP.1 → Q.pts jQ ∉ P.segOpen sP)
    (ha_not_Qseg : ∀ sQ : Fin Q.k, iQ.1 ≤ sQ.1 → a ∉ Q.segOpen sQ)
    (hb_not_Pseg : ∀ sP : Fin P.k, sP.1 ≤ iP.1 → b ∉ P.segOpen sP)
    (hno_pt_chord : (∀ jP : Fin (P.k + 1), jP.1 ≤ iP.1 → P.pts jP ∉ openSegment ℝ a b) ∧
      (∀ jQ : Fin (Q.k + 1), iQ.1 < jQ.1 → Q.pts jQ ∉ openSegment ℝ a b))
    (hchord_disj_P : (∀ sP : Fin P.k, sP.1 < iP.1 → Disjoint (openSegment ℝ a b) (P.segOpen sP)) ∧
      Disjoint (openSegment ℝ a b) (openSegment ℝ (P.segStart iP) a))
    (hchord_disj_Q : (∀ sQ : Fin Q.k, iQ.1 < sQ.1 → Disjoint (openSegment ℝ a b) (Q.segOpen sQ)) ∧
      Disjoint (openSegment ℝ a b) (openSegment ℝ b (Q.segEnd iQ)))
    (hPQ_seg_disj : ∀ (sP : Fin P.k) (sQ : Fin Q.k),
      sP.1 ≤ iP.1 → iQ.1 ≤ sQ.1 →
      Disjoint (if sP.1 = iP.1 then openSegment ℝ (P.segStart iP) a else P.segOpen sP)
               (if sQ.1 = iQ.1 then openSegment ℝ b (Q.segEnd iQ) else Q.segOpen sQ)) :
    PolyArc u v₂ where
  k := iP.1 + 2 + (Q.k - iQ.1)
  hk := by omega
  pts := splicePts P Q iP iQ a b
  hstart := by dsimp only [splicePts]; rw [dite_eq_left (Nat.zero_le _)]; exact P.hstart
  hend := by
    dsimp only [splicePts]
    have h1 : ¬(iP.1 + 2 + (Q.k - iQ.1) ≤ iP.1) := by have := iQ.2; omega
    have h2 : iP.1 + 2 + (Q.k - iQ.1) ≠ iP.1 + 1 := by have := iQ.2; omega
    have h3 : iP.1 + 2 + (Q.k - iQ.1) ≠ iP.1 + 2 := by have := iQ.2; omega
    rw [dite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    rw [show (⟨iQ.1 + (iP.1 + 2 + (Q.k - iQ.1) - (iP.1 + 2)), by have := iQ.2; omega⟩ : Fin (Q.k + 1)) =
        ⟨Q.k, by omega⟩ from Fin.ext (by dsimp; have := iQ.2; omega)]
    exact Q.hend
  hinj r₁ r₂ heq := by
    have ha_in_P : a ∈ P.segOpen iP := mem_openSegment_iff_param.mpr ⟨tP, htP0, htP1, ha_eq⟩
    have hb_in_Q : b ∈ Q.segOpen iQ := mem_openSegment_iff_param.mpr ⟨tQ, htQ0, htQ1, hb_eq⟩
    have hsym : ∀ r₁ r₂ : Fin ((iP.1 + 2 + (Q.k - iQ.1)) + 1), r₁.1 < r₂.1 →
        splicePts P Q iP iQ a b r₁ ≠ splicePts P Q iP iQ a b r₂ := by
      intro r₁ r₂ hlt h
      dsimp only [splicePts] at h
      by_cases a1 : r₁.1 ≤ iP.1
      · rw [dite_eq_left a1] at h
        by_cases b1 : r₂.1 ≤ iP.1
        · rw [dite_eq_left b1] at h
          have := congr_arg Fin.val (P.hinj h); dsimp at this; omega
        · rw [dite_eq_right b1] at h
          by_cases b2 : r₂.1 = iP.1 + 1
          · rw [ite_eq_left b2] at h; exact P.hno_pt_on_seg iP ⟨r₁.1, by have := iP.2; omega⟩ (h ▸ ha_in_P)
          · rw [ite_eq_right b2] at h
            by_cases b3 : r₂.1 = iP.1 + 2
            · rw [ite_eq_left b3] at h; exact hb_not_P ⟨r₁.1, by have := iP.2; omega⟩ a1 h.symm
            · rw [ite_eq_right b3] at h
              exact hPQ_pts ⟨r₁.1, by have := iP.2; omega⟩
                ⟨iQ.1 + (r₂.1 - (iP.1 + 2)), by have := r₂.2; have := iQ.2; omega⟩ a1 (by dsimp; omega) h
      · rw [dite_eq_right a1, dite_eq_right (by omega : ¬(r₂.1 ≤ iP.1))] at h
        by_cases a2 : r₁.1 = iP.1 + 1
        · rw [ite_eq_left a2, ite_eq_right (by omega : r₂.1 ≠ iP.1 + 1)] at h
          by_cases b3 : r₂.1 = iP.1 + 2
          · rw [ite_eq_left b3] at h; exact hab_ne h
          · rw [ite_eq_right b3] at h
            exact ha_not_Q ⟨iQ.1 + (r₂.1 - (iP.1 + 2)), by have := r₂.2; have := iQ.2; omega⟩ (by dsimp; omega) h
        · rw [ite_eq_right a2, ite_eq_right (by omega : r₂.1 ≠ iP.1 + 1)] at h
          by_cases a3 : r₁.1 = iP.1 + 2
          · rw [ite_eq_left a3, ite_eq_right (by omega : r₂.1 ≠ iP.1 + 2)] at h
            exact Q.hno_pt_on_seg iQ ⟨iQ.1 + (r₂.1 - (iP.1 + 2)), by have := r₂.2; have := iQ.2; omega⟩ (h ▸ hb_in_Q)
          · rw [ite_eq_right a3, ite_eq_right (by omega : r₂.1 ≠ iP.1 + 2)] at h
            have := congr_arg Fin.val (Q.hinj h); dsimp at this; omega
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | he | hgt
    · exact (hsym r₁ r₂ hlt heq).elim
    · exact Fin.ext he
    · exact (hsym r₂ r₁ hgt heq.symm).elim
  hno_pt_on_seg s r hm := by
    have ha_in_P : a ∈ P.segOpen iP := mem_openSegment_iff_param.mpr ⟨tP, htP0, htP1, ha_eq⟩
    have hb_in_Q : b ∈ Q.segOpen iQ := mem_openSegment_iff_param.mpr ⟨tQ, htQ0, htQ1, hb_eq⟩
    have hsub_P : openSegment ℝ (P.segStart iP) a ⊆ P.segOpen iP := fun z hz => by
      obtain ⟨s_, hs0, hs1, rfl⟩ := mem_openSegment_iff_param.mp hz
      refine mem_openSegment_iff_param.mpr ⟨s_ * tP, by positivity, by nlinarith, ?_⟩
      rw [ha_eq]; push_cast; ring
    have hsub_Q : openSegment ℝ b (Q.segEnd iQ) ⊆ Q.segOpen iQ := fun z hz => by
      obtain ⟨s_, hs0, hs1, rfl⟩ := mem_openSegment_iff_param.mp hz
      refine mem_openSegment_iff_param.mpr ⟨tQ + s_ * (1 - tQ), by nlinarith, by nlinarith, ?_⟩
      rw [hb_eq]; push_cast; ring
    rw [splicePts_seg_form] at hm
    dsimp only [splicePts] at hm
    by_cases hs1 : s.1 < iP.1
    · rw [dite_eq_left hs1] at hm
      split_ifs at hm with hr1 hr2 hr3
      · exact P.hno_pt_on_seg ⟨s.1, by have := iP.2; omega⟩ ⟨r.1, by have := iP.2; omega⟩ hm
      · exact Set.disjoint_left.mp (P.hdisj_seg iP ⟨s.1, by have := iP.2; omega⟩
          (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)) ha_in_P hm
      · exact hb_not_Pseg ⟨s.1, by have := iP.2; omega⟩ (by dsimp; omega) hm
      · exact hQ_no_Pseg ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩
          ⟨s.1, by have := iP.2; omega⟩ (by dsimp; omega) (by dsimp; omega) hm
    · rw [dite_eq_right hs1] at hm
      by_cases hs2 : s.1 = iP.1
      · rw [ite_eq_left hs2] at hm
        split_ifs at hm with hr1 hr2 hr3
        · exact P.hno_pt_on_seg iP ⟨r.1, by have := iP.2; omega⟩ (hsub_P hm)
        · exact right_notMem_openSegment_of_ne (fun h => by
            have h0 : (tP : ℂ) * (P.segEnd iP - P.segStart iP) = 0 := by linear_combination -ha_eq - h
            exact P.seg_ne iP (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr htP0.ne'))).symm) hm
        · exact hb_not_Pseg iP le_rfl (hsub_P hm)
        · exact hQ_no_Pseg ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩
            iP (by dsimp; omega) le_rfl (hsub_P hm)
      · rw [ite_eq_right hs2] at hm
        by_cases hs3 : s.1 = iP.1 + 1
        · rw [ite_eq_left hs3] at hm
          split_ifs at hm with hr1 hr2 hr3
          · exact hno_pt_chord.1 ⟨r.1, by have := iP.2; omega⟩ hr1 hm
          · exact left_notMem_openSegment_of_ne hab_ne hm
          · exact right_notMem_openSegment_of_ne hab_ne hm
          · exact hno_pt_chord.2 ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩ (by dsimp; omega) hm
        · rw [ite_eq_right hs3] at hm
          by_cases hs4 : s.1 = iP.1 + 2
          · rw [ite_eq_left hs4] at hm
            split_ifs at hm with hr1 hr2 hr3
            · exact hP_no_Qseg ⟨r.1, by have := iP.2; omega⟩ iQ hr1 le_rfl (hsub_Q hm)
            · exact ha_not_Qseg iQ le_rfl (hsub_Q hm)
            · exact left_notMem_openSegment_of_ne (fun h => by
                have h0 : ((1 - tQ : ℝ) : ℂ) * (Q.segEnd iQ - Q.segStart iQ) = 0 := by push_cast; linear_combination hb_eq - h
                exact Q.seg_ne iQ (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith)))).symm) hm
            · exact Q.hno_pt_on_seg iQ ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩ (hsub_Q hm)
          · rw [ite_eq_right hs4] at hm
            split_ifs at hm with hr1 hr2 hr3
            · exact hP_no_Qseg ⟨r.1, by have := iP.2; omega⟩
                ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩ hr1 (by dsimp; omega) hm
            · exact ha_not_Qseg ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩ (by dsimp; omega) hm
            · exact Set.disjoint_left.mp (Q.hdisj_seg iQ
                ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩
                (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)) hb_in_Q hm
            · exact Q.hno_pt_on_seg ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := s.2; have := iQ.2; omega⟩
                ⟨iQ.1 + (r.1 - (iP.1 + 2)), by have := r.2; have := iQ.2; omega⟩ hm
  hdisj_seg s₁ s₂ hne := by
    have hsub_P : openSegment ℝ (P.segStart iP) a ⊆ P.segOpen iP := fun z hz => by
      obtain ⟨s_, hs0, hs1, rfl⟩ := mem_openSegment_iff_param.mp hz
      refine mem_openSegment_iff_param.mpr ⟨s_ * tP, by positivity, by nlinarith, ?_⟩
      rw [ha_eq]; push_cast; ring
    have hsub_Q : openSegment ℝ b (Q.segEnd iQ) ⊆ Q.segOpen iQ := fun z hz => by
      obtain ⟨s_, hs0, hs1, rfl⟩ := mem_openSegment_iff_param.mp hz
      refine mem_openSegment_iff_param.mpr ⟨tQ + s_ * (1 - tQ), by nlinarith, by nlinarith, ?_⟩
      rw [hb_eq]; push_cast; ring
    have hsym : ∀ s₁ s₂ : Fin (iP.1 + 2 + (Q.k - iQ.1)), s₁.1 < s₂.1 →
        Disjoint (openSegment ℝ (splicePts P Q iP iQ a b ⟨s₁.1, by omega⟩)
                                (splicePts P Q iP iQ a b ⟨s₁.1 + 1, by omega⟩))
                 (openSegment ℝ (splicePts P Q iP iQ a b ⟨s₂.1, by omega⟩)
                                (splicePts P Q iP iQ a b ⟨s₂.1 + 1, by omega⟩)) := by
      intro s₁ s₂ hlt
      rw [splicePts_seg_form, splicePts_seg_form]
      by_cases a1 : s₁.1 < iP.1
      · rw [dite_eq_left a1]
        by_cases b1 : s₂.1 < iP.1
        · rw [dite_eq_left b1]
          exact P.hdisj_seg ⟨s₁.1, by have := iP.2; omega⟩ ⟨s₂.1, by have := iP.2; omega⟩
            (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)
        · rw [dite_eq_right b1]
          by_cases b2 : s₂.1 = iP.1
          · rw [ite_eq_left b2]
            exact (P.hdisj_seg ⟨s₁.1, by have := iP.2; omega⟩ iP
              (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)).mono_right hsub_P
          · rw [ite_eq_right b2]
            by_cases b3 : s₂.1 = iP.1 + 1
            · rw [ite_eq_left b3]; exact (hchord_disj_P.1 ⟨s₁.1, by have := iP.2; omega⟩ a1).symm
            · rw [ite_eq_right b3]
              by_cases b4 : s₂.1 = iP.1 + 2
              · rw [ite_eq_left b4]
                have h := hPQ_seg_disj ⟨s₁.1, by have := iP.2; omega⟩ iQ (by dsimp; omega) le_rfl
                rw [ite_eq_right (by dsimp; omega), ite_eq_left rfl] at h; exact h
              · rw [ite_eq_right b4]
                have h := hPQ_seg_disj ⟨s₁.1, by have := iP.2; omega⟩
                  ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩ (by dsimp; omega) (by dsimp; omega)
                rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at h; exact h
      · rw [dite_eq_right a1, dite_eq_right (by omega : ¬(s₂.1 < iP.1))]
        by_cases a2 : s₁.1 = iP.1
        · rw [ite_eq_left a2, ite_eq_right (by omega : s₂.1 ≠ iP.1)]
          by_cases b3 : s₂.1 = iP.1 + 1
          · rw [ite_eq_left b3]; exact hchord_disj_P.2.symm
          · rw [ite_eq_right b3]
            by_cases b4 : s₂.1 = iP.1 + 2
            · rw [ite_eq_left b4]; simpa using hPQ_seg_disj iP iQ le_rfl le_rfl
            · rw [ite_eq_right b4]
              have h := hPQ_seg_disj iP
                ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩ le_rfl (by dsimp; omega)
              rw [ite_eq_left rfl, ite_eq_right (by dsimp; omega)] at h; exact h
        · rw [ite_eq_right a2, ite_eq_right (by omega : s₂.1 ≠ iP.1)]
          by_cases a3 : s₁.1 = iP.1 + 1
          · rw [ite_eq_left a3, ite_eq_right (by omega : s₂.1 ≠ iP.1 + 1)]
            by_cases b4 : s₂.1 = iP.1 + 2
            · rw [ite_eq_left b4]; exact hchord_disj_Q.2
            · rw [ite_eq_right b4]
              exact hchord_disj_Q.1 ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩ (by dsimp; omega)
          · rw [ite_eq_right a3, ite_eq_right (by omega : s₂.1 ≠ iP.1 + 1)]
            by_cases a4 : s₁.1 = iP.1 + 2
            · rw [ite_eq_left a4, ite_eq_right (by omega : s₂.1 ≠ iP.1 + 2)]
              exact (Q.hdisj_seg iQ
                ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩
                (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)).mono_left hsub_Q
            · rw [ite_eq_right a4, ite_eq_right (by omega : s₂.1 ≠ iP.1 + 2)]
              exact Q.hdisj_seg
                ⟨iQ.1 + (s₁.1 - (iP.1 + 2)), by have := s₁.2; have := iQ.2; omega⟩
                ⟨iQ.1 + (s₂.1 - (iP.1 + 2)), by have := s₂.2; have := iQ.2; omega⟩
                (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hsym s₁ s₂ hlt
    · exact (hsym s₂ s₁ hgt).symm

/-- Segment classification for any `PolyArc.splice` output (in terms of `splicePts`). -/
private lemma splicePts_seg_cases {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ) {tP tQ : ℝ}
    (htP0 : 0 < tP) (htQ1 : tQ < 1)
    (ha_eq : a = P.segStart iP + (tP : ℂ) * (P.segEnd iP - P.segStart iP))
    (hb_eq : b = Q.segStart iQ + (tQ : ℂ) * (Q.segEnd iQ - Q.segStart iQ))
    (s : Fin (iP.1 + 2 + (Q.k - iQ.1))) :
    let st := splicePts P Q iP iQ a b ⟨s.1, by omega⟩
    let en := splicePts P Q iP iQ a b ⟨s.1 + 1, by omega⟩
    (∃ hs : s.1 < iP.1, openSegment ℝ st en = P.segOpen ⟨s.1, by have := iP.2; omega⟩ ∧
      ∃ c : ℝ, 0 < c ∧ en - st = (c : ℂ) * (P.segEnd ⟨s.1, by have := iP.2; omega⟩ - P.segStart ⟨s.1, by have := iP.2; omega⟩)) ∨
    (s.1 = iP.1 ∧ openSegment ℝ st en = openSegment ℝ (P.segStart iP) a ∧
      ∃ c : ℝ, 0 < c ∧ en - st = (c : ℂ) * (P.segEnd iP - P.segStart iP)) ∨
    (s.1 = iP.1 + 1 ∧ openSegment ℝ st en = openSegment ℝ a b ∧ en - st = b - a) ∨
    (s.1 = iP.1 + 2 ∧ openSegment ℝ st en = openSegment ℝ b (Q.segEnd iQ) ∧
      ∃ c : ℝ, 0 < c ∧ en - st = (c : ℂ) * (Q.segEnd iQ - Q.segStart iQ)) ∨
    (iP.1 + 2 < s.1 ∧ ∃ (sQ : Fin Q.k), iQ.1 < sQ.1 ∧ sQ.1 = iQ.1 + (s.1 - (iP.1 + 2)) ∧
      openSegment ℝ st en = Q.segOpen sQ ∧
      ∃ c : ℝ, 0 < c ∧ en - st = (c : ℂ) * (Q.segEnd sQ - Q.segStart sQ)) := by
  intro st en
  have hs := s.2
  by_cases h1 : s.1 < iP.1
  · left; refine ⟨h1, by rw [splicePts_seg_form, dite_eq_left h1], 1, zero_lt_one, ?_⟩
    dsimp only [st, en, splicePts]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]; simp [PolyArc.segStart, PolyArc.segEnd]
  · by_cases h2 : s.1 = iP.1
    · right; left; refine ⟨h2, by rw [splicePts_seg_form, dite_eq_right h1, ite_eq_left h2], tP, htP0, ?_⟩
      dsimp only [st, en, splicePts]; rw [dite_eq_right (by omega), ite_eq_left (by omega), dite_eq_left (by omega)]
      rw [show P.pts ⟨s.1, by have := iP.2; omega⟩ = P.segStart iP from congr_arg P.pts (Fin.ext h2), ha_eq]; ring
    · by_cases h3 : s.1 = iP.1 + 1
      · right; right; left; refine ⟨h3, by rw [splicePts_seg_form, dite_eq_right h1, ite_eq_right h2, ite_eq_left h3], ?_⟩
        dsimp only [st, en, splicePts]
        rw [dite_eq_right (by omega), ite_eq_left h3, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · by_cases h4 : s.1 = iP.1 + 2
        · right; right; right; left
          refine ⟨h4, by rw [splicePts_seg_form, dite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4],
            1 - tQ, by linarith, ?_⟩
          dsimp only [st, en, splicePts]
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h4,
            dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [show Q.pts ⟨iQ.1 + (s.1 + 1 - (iP.1 + 2)), by have := iQ.2; omega⟩ = Q.segEnd iQ from
            congr_arg Q.pts (Fin.ext (by dsimp; omega)), hb_eq]; push_cast; ring
        · right; right; right; right
          let sQ : Fin Q.k := ⟨iQ.1 + (s.1 - (iP.1 + 2)), by have := iQ.2; omega⟩
          refine ⟨by omega, sQ, by dsimp [sQ]; omega, rfl,
            by rw [splicePts_seg_form, dite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4],
            1, zero_lt_one, ?_⟩
          dsimp only [st, en, splicePts]
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4,
            dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [show Q.pts ⟨iQ.1 + (s.1 + 1 - (iP.1 + 2)), by have := iQ.2; omega⟩ = Q.segEnd sQ from
            congr_arg Q.pts (Fin.ext (by dsimp [sQ]; omega))]
          simp [PolyArc.segStart, sQ]

private lemma splicePts_bend_cases {u v₁ v₂ : ℂ} (P : PolyArc u v₁) (Q : PolyArc u v₂)
    (iP : Fin P.k) (iQ : Fin Q.k) (a b : ℂ)
    (j : Fin ((iP.1 + 2 + (Q.k - iQ.1)) + 1)) (hj : 0 < j.1 ∧ j.1 < iP.1 + 2 + (Q.k - iQ.1)) :
    (∃ jP : Fin (P.k + 1), P.isBend jP ∧ jP.1 ≤ iP.1 ∧ splicePts P Q iP iQ a b j = P.pts jP) ∨
    splicePts P Q iP iQ a b j = a ∨ splicePts P Q iP iQ a b j = b ∨
    (∃ jQ : Fin (Q.k + 1), Q.isBend jQ ∧ iQ.1 < jQ.1 ∧ splicePts P Q iP iQ a b j = Q.pts jQ) := by
  dsimp only [splicePts]
  by_cases h1 : j.1 ≤ iP.1
  · left; rw [dite_eq_left h1]
    exact ⟨⟨j.1, by have := iP.2; omega⟩, ⟨hj.1, by dsimp; have := iP.2; omega⟩, h1, rfl⟩
  · rw [dite_eq_right h1]
    by_cases h2 : j.1 = iP.1 + 1
    · right; left; exact ite_eq_left h2
    · rw [ite_eq_right h2]
      by_cases h3 : j.1 = iP.1 + 2
      · right; right; left; exact ite_eq_left h3
      · right; right; right; rw [ite_eq_right h3]
        exact ⟨⟨iQ.1 + (j.1 - (iP.1 + 2)), by have := iQ.2; omega⟩,
          ⟨by dsimp; omega, by dsimp; have := iQ.2; omega⟩, by dsimp; omega, rfl⟩

end PolyArc

/-- Geometric helper for bypass chords around a transverse intersection `x`. -/
private lemma bypass_chord_geometry {x v₁ v₂ : ℂ} {ε : ℝ}
    (hv1 : ‖v₁‖ = 1) (hv2 : ‖v₂‖ = 1) (hcr : cross2 v₁ v₂ ≠ 0) (hε : 0 < ε) :
    let a₁ := x - (ε : ℂ) * v₁
    let b₁ := x + (ε : ℂ) * v₁
    let a₂ := x - (ε : ℂ) * v₂
    let b₂ := x + (ε : ℂ) * v₂
    a₂ ≠ b₁ ∧ a₁ ≠ b₂ ∧
    Disjoint (segment ℝ a₂ b₁) (segment ℝ a₁ b₂) ∧
    (∀ z ∈ segment ℝ a₂ b₁, cross2 (z - x) (b₁ - a₂) = ε ^ 2 * cross2 v₁ v₂) ∧
    (∀ z ∈ segment ℝ a₁ b₂, cross2 (z - x) (b₂ - a₁) = -(ε ^ 2 * cross2 v₁ v₂)) ∧
    (∀ z ∈ segment ℝ a₂ b₁, ‖z - x‖ ≤ ε) ∧
    (∀ z ∈ segment ℝ a₁ b₂, ‖z - x‖ ≤ ε) ∧
    cross2 v₁ (b₁ - a₂) ≠ 0 ∧ cross2 v₂ (b₁ - a₂) ≠ 0 ∧
    cross2 v₁ (b₂ - a₁) ≠ 0 ∧ cross2 v₂ (b₂ - a₁) ≠ 0 := by
  intro a₁ b₁ a₂ b₂
  have hd1 : b₁ - a₂ = (ε : ℂ) * (v₁ + v₂) := by dsimp [a₂, b₁]; ring
  have hd2 : b₂ - a₁ = (ε : ℂ) * (v₁ + v₂) := by dsimp [a₁, b₂]; ring
  have hc_v1 : cross2 v₁ (b₁ - a₂) = ε * cross2 v₁ v₂ := by
    rw [hd1, cross2_smul_right, cross2_add_right, cross2_self, zero_add]
  have hc_v2 : cross2 v₂ (b₁ - a₂) = -(ε * cross2 v₁ v₂) := by
    rw [hd1, cross2_smul_right, cross2_add_right, cross2_self, add_zero, cross2_antisymm v₂ v₁]; ring
  have hc_v1' : cross2 v₁ (b₂ - a₁) = ε * cross2 v₁ v₂ := by rw [hd2, ← hd1]; exact hc_v1
  have hc_v2' : cross2 v₂ (b₂ - a₁) = -(ε * cross2 v₁ v₂) := by rw [hd2, ← hd1]; exact hc_v2
  have h1 : ∀ z ∈ segment ℝ a₂ b₁, cross2 (z - x) (b₁ - a₂) = ε ^ 2 * cross2 v₁ v₂ := by
    intro z hz
    obtain ⟨t, _, _, rfl⟩ := mem_segment_iff_param.mp hz
    have hzx : a₂ + (t : ℂ) * (b₁ - a₂) - x = -((ε : ℂ) * v₂) + (t : ℂ) * (b₁ - a₂) := by dsimp [a₂]; ring
    rw [hzx, cross2_add_left, cross2_smul_left, cross2_self, mul_zero, add_zero,
      cross2_neg_left, cross2_smul_left, hc_v2]; ring
  have h2 : ∀ z ∈ segment ℝ a₁ b₂, cross2 (z - x) (b₂ - a₁) = -(ε ^ 2 * cross2 v₁ v₂) := by
    intro z hz
    obtain ⟨t, _, _, rfl⟩ := mem_segment_iff_param.mp hz
    have hzx : a₁ + (t : ℂ) * (b₂ - a₁) - x = -((ε : ℂ) * v₁) + (t : ℂ) * (b₂ - a₁) := by dsimp [a₁]; ring
    rw [hzx, cross2_add_left, cross2_smul_left, cross2_self, mul_zero, add_zero,
      cross2_neg_left, cross2_smul_left, hc_v1']; ring
  have hne1 : a₂ ≠ b₁ := fun h => by
    have : cross2 v₁ (b₁ - a₂) = 0 := by rw [h, sub_self]; simp [cross2]
    rw [hc_v1] at this; exact mul_ne_zero hε.ne' hcr this
  have hne2 : a₁ ≠ b₂ := fun h => by
    have : cross2 v₁ (b₂ - a₁) = 0 := by rw [h, sub_self]; simp [cross2]
    rw [hc_v1'] at this; exact mul_ne_zero hε.ne' hcr this
  have hdisj : Disjoint (segment ℝ a₂ b₁) (segment ℝ a₁ b₂) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    have c1 := h1 z hz1; have c2 := h2 z hz2
    rw [hd1] at c1; rw [hd2] at c2
    have : ε ^ 2 * cross2 v₁ v₂ = 0 := by linarith
    exact mul_ne_zero (pow_ne_zero 2 hε.ne') hcr this
  have hball1 : ∀ z ∈ segment ℝ a₂ b₁, ‖z - x‖ ≤ ε := by
    intro z hz; obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hcomb : a • a₂ + b • b₁ - x = a • (a₂ - x) + b • (b₁ - x) := by
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]; linear_combination x * habC
    rw [hcomb]
    have ha2 : ‖a₂ - x‖ = ε := by
      dsimp [a₂]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hv2, mul_one]
    have hb1 : ‖b₁ - x‖ = ε := by
      dsimp [b₁]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hv1, mul_one]
    calc ‖a • (a₂ - x) + b • (b₁ - x)‖ ≤ ‖a • (a₂ - x)‖ + ‖b • (b₁ - x)‖ := norm_add_le _ _
      _ = a * ε + b * ε := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ha2, hb1]
      _ = ε := by nlinarith
  have hball2 : ∀ z ∈ segment ℝ a₁ b₂, ‖z - x‖ ≤ ε := by
    intro z hz; obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hcomb : a • a₁ + b • b₂ - x = a • (a₁ - x) + b • (b₂ - x) := by
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]; linear_combination x * habC
    rw [hcomb]
    have ha1 : ‖a₁ - x‖ = ε := by
      dsimp [a₁]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hv1, mul_one]
    have hb2 : ‖b₂ - x‖ = ε := by
      dsimp [b₂]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hv2, mul_one]
    calc ‖a • (a₁ - x) + b • (b₂ - x)‖ ≤ ‖a • (a₁ - x)‖ + ‖b • (b₂ - x)‖ := norm_add_le _ _
      _ = a * ε + b * ε := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ha1, hb2]
      _ = ε := by nlinarith
  exact ⟨hne1, hne2, hdisj, h1, h2, hball1, hball2,
    by rw [hc_v1]; exact mul_ne_zero hε.ne' hcr,
    by rw [hc_v2]; exact neg_ne_zero.mpr (mul_ne_zero hε.ne' hcr),
    by rw [hc_v1']; exact mul_ne_zero hε.ne' hcr,
    by rw [hc_v2']; exact neg_ne_zero.mpr (mul_ne_zero hε.ne' hcr)⟩

namespace GoodDrawing

open scoped Classical

/-- If two drawings `D, D'` agree on all edges outside `{e₁, e₂}`, the mutual crossings
between `e₁, e₂` strictly decrease, and for every 3rd edge `e₃ ∉ {e₁, e₂}` its sum of crossings
with `e₁` and `e₂` does not increase, then `D'.ordCrossings < D.ordCrossings`. -/
private lemma ordCrossings_lt_of_replace_two {V : Finset ℂ} {H : SimpleGraph V}
    (D D' : GoodDrawing V H) (e₁ e₂ : CanonEdge H) (hne12 : e₁ ≠ e₂)
    (hagree : ∀ e : CanonEdge H, e ≠ e₁ → e ≠ e₂ → D'.arc e = D.arc e)
    (hmut : D'.segCrossCount e₁ e₂ < D.segCrossCount e₁ e₂)
    (hother : ∀ e₃ : CanonEdge H, e₃ ≠ e₁ → e₃ ≠ e₂ →
      D'.segCrossCount e₃ e₁ + D'.segCrossCount e₃ e₂ ≤
      D.segCrossCount e₃ e₁ + D.segCrossCount e₃ e₂) :
    D'.ordCrossings < D.ordCrossings := by
  let R : Finset (CanonEdge H) := ((Finset.univ : Finset (CanonEdge H)).erase e₁).erase e₂
  have hcr_same : ∀ x ∈ R, ∀ y ∈ R, D'.segCrossCount x y = D.segCrossCount x y := by
    intro x hx y hy
    have hx2 : x ≠ e₂ := (Finset.mem_erase.mp hx).1
    have hx1 : x ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hy2 : y ≠ e₂ := (Finset.mem_erase.mp hy).1
    have hy1 : y ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    dsimp only [segCrossCount]; rw [hagree x hx1 hx2, hagree y hy1 hy2]
  have hdecomp : ∀ (X : GoodDrawing V H),
      X.ordCrossings =
        (∑ x ∈ R, ∑ y ∈ R.erase x, X.segCrossCount x y) +
        2 * (∑ e₃ ∈ R, (X.segCrossCount e₃ e₁ + X.segCrossCount e₃ e₂)) +
        2 * X.segCrossCount e₁ e₂ := by
    intro X
    dsimp only [ordCrossings]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁)]
    have he2_in1 : e₂ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁ :=
      Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
    have h1 : ∑ y ∈ (Finset.univ : Finset (CanonEdge H)).erase e₁, X.segCrossCount e₁ y =
        X.segCrossCount e₁ e₂ + ∑ y ∈ R, X.segCrossCount y e₁ := by
      rw [← Finset.add_sum_erase _ _ he2_in1]
      exact congr_arg (X.segCrossCount e₁ e₂ + ·) (Finset.sum_congr rfl fun y _ => X.segCrossCount_comm e₁ y)
    have h2 : ∑ y ∈ (Finset.univ : Finset (CanonEdge H)).erase e₂, X.segCrossCount e₂ y =
        X.segCrossCount e₁ e₂ + ∑ y ∈ R, X.segCrossCount y e₂ := by
      have he1_in2 : e₁ ∈ (Finset.univ : Finset (CanonEdge H)).erase e₂ :=
        Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ he1_in2, X.segCrossCount_comm e₂ e₁, Finset.erase_right_comm]
      exact congr_arg (X.segCrossCount e₁ e₂ + ·) (Finset.sum_congr rfl fun y _ => X.segCrossCount_comm e₂ y)
    have h3 : ∀ x ∈ R, ∑ y ∈ (Finset.univ : Finset (CanonEdge H)).erase x, X.segCrossCount x y =
        (X.segCrossCount x e₁ + X.segCrossCount x e₂) + ∑ y ∈ R.erase x, X.segCrossCount x y := by
      intro x hx
      have hx2 : x ≠ e₂ := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hm1 : e₁ ∈ (Finset.univ : Finset (CanonEdge H)).erase x :=
        Finset.mem_erase.mpr ⟨hx1.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hm1]
      have hm2 : e₂ ∈ ((Finset.univ : Finset (CanonEdge H)).erase x).erase e₁ :=
        Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_erase.mpr ⟨hx2.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hm2]
      have her : (((Finset.univ : Finset (CanonEdge H)).erase x).erase e₁).erase e₂ = R.erase x := by
        ext y; simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [her]; ring
    rw [h1, ← Finset.add_sum_erase _ _ he2_in1, h2, Finset.sum_congr rfl h3,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring
  rw [hdecomp D', hdecomp D]
  have hsum_R : ∑ x ∈ R, ∑ y ∈ R.erase x, D'.segCrossCount x y =
      ∑ x ∈ R, ∑ y ∈ R.erase x, D.segCrossCount x y :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
      hcr_same x hx y (Finset.mem_of_mem_erase hy)
  have hsum_other : ∑ e₃ ∈ R, (D'.segCrossCount e₃ e₁ + D'.segCrossCount e₃ e₂) ≤
      ∑ e₃ ∈ R, (D.segCrossCount e₃ e₁ + D.segCrossCount e₃ e₂) :=
    Finset.sum_le_sum fun e₃ he₃ =>
      hother e₃ (Finset.mem_erase.mp (Finset.mem_erase.mp he₃).2).1 (Finset.mem_erase.mp he₃).1
  omega

/-- Express `D.segCrossCount e₃ e` as a sum over segments of `e₃` using any equivalent arc `A`. -/
private lemma segCrossCount_eq_sum_equiv {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₃ e : CanonEdge H) {a b : ℂ} (A : PolyArc a b)
    (σ : Fin A.k ≃ Fin (D.arc e).k)
    (hopen : ∀ i, A.segOpen i = (D.arc e).segOpen (σ i)) :
    D.segCrossCount e₃ e =
      ∑ s₃ : Fin (D.arc e₃).k,
        ((Finset.univ : Finset (Fin A.k)).filter fun s =>
          ((D.arc e₃).segOpen s₃ ∩ A.segOpen s).Nonempty).card := by
  dsimp only [segCrossCount]
  have hbi : ∑ s₃ : Fin (D.arc e₃).k,
      ((Finset.univ : Finset (Fin A.k)).filter fun s =>
        ((D.arc e₃).segOpen s₃ ∩ A.segOpen s).Nonempty).card =
      ((Finset.univ : Finset (Fin (D.arc e₃).k × Fin A.k)).filter fun p =>
        ((D.arc e₃).segOpen p.1 ∩ A.segOpen p.2).Nonempty).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
    · intro p hp; simp at hp ⊢; exact hp
    · intro a _ b _ h; exact Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))
    · intro q hq; refine ⟨⟨q.1, q.2⟩, ?_, rfl⟩; simp at hq ⊢; exact hq
  rw [hbi]
  refine Finset.card_bij (fun p _ => (p.1, σ.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [hopen, Equiv.apply_symm_apply]
  · intro a _ b _ h
    exact Prod.ext (Prod.mk.inj h).1 (σ.symm.injective (Prod.mk.inj h).2)
  · intro q hq
    refine ⟨(q.1, σ q.2), ?_, Prod.ext rfl (σ.symm_apply_apply _)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rwa [← hopen]

/-- If `w` lies on a closed segment of `D` and is not in `allPts D` (any vertex or bend),
then `w` lies on the open segment. -/
private lemma seg_open_of_closed_not_pts {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) {w : ℂ}
    (hnot : ∀ (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)), w ≠ (D.arc e).pts j)
    {e : CanonEdge H} {s : Fin (D.arc e).k}
    (hcl : w ∈ (D.arc e).segClosed s) : w ∈ (D.arc e).segOpen s := by
  obtain ⟨t, ht0, ht1, hwt⟩ := mem_segment_iff_param.mp hcl
  refine mem_openSegment_iff_param.mpr ⟨t, ?_, ?_, hwt⟩
  · rcases eq_or_lt_of_le ht0 with rfl | hlt
    · exfalso; apply hnot e ⟨s.1, by omega⟩; simpa [PolyArc.segStart] using hwt
    · exact hlt
  · rcases eq_or_lt_of_le ht1 with rfl | hlt
    · exfalso; apply hnot e ⟨s.1 + 1, by omega⟩
      rw [hwt]; simp [PolyArc.segStart, PolyArc.segEnd]
    · exact hlt

/-- Orient a canonical edge `e` away from a specified endpoint `u` to its other endpoint `v`. -/
private lemma orient_edge_from {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e : CanonEdge H) (u v : V)
    (hor : (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.2 = u ∧ e.1.1 = v)) :
    ∃ A : PolyArc (u : ℂ) (v : ℂ),
      (∃ σ : Fin A.k ≃ Fin (D.arc e).k,
        (∀ i, A.segOpen i = (D.arc e).segOpen (σ i)) ∧
        (∀ i, A.segEnd i - A.segStart i = (D.arc e).segEnd (σ i) - (D.arc e).segStart (σ i) ∨
              A.segEnd i - A.segStart i = -((D.arc e).segEnd (σ i) - (D.arc e).segStart (σ i))) ∧
        (∀ j, A.isBend j → ∃ j', (D.arc e).isBend j' ∧ A.pts j = (D.arc e).pts j')) ∧
      (∀ A' : PolyArc (u : ℂ) (v : ℂ), ∃ B : PolyArc (e.1.1 : ℂ) (e.1.2 : ℂ),
        ∃ τ : Fin B.k ≃ Fin A'.k,
          (∀ i, B.segOpen i = A'.segOpen (τ i)) ∧
          (∀ i, B.segEnd i - B.segStart i = A'.segEnd (τ i) - A'.segStart (τ i) ∨
                B.segEnd i - B.segStart i = -(A'.segEnd (τ i) - A'.segStart (τ i))) ∧
          (∀ j, B.isBend j → ∃ j', A'.isBend j' ∧ B.pts j = A'.pts j')) := by
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2
    refine ⟨D.arc e, ⟨Equiv.refl _, fun _ => rfl, fun _ => Or.inl rfl, fun j hj => ⟨j, hj, rfl⟩⟩,
      fun A' => ⟨A', Equiv.refl _, fun _ => rfl, fun _ => Or.inl rfl, fun j hj => ⟨j, hj, rfl⟩⟩⟩
  · subst h1; subst h2
    let revFin : (n : ℕ) → Fin n ≃ Fin n := fun n =>
      { toFun := fun i => ⟨n - 1 - i.1, by have := i.2; omega⟩
        invFun := fun i => ⟨n - 1 - i.1, by have := i.2; omega⟩
        left_inv := fun i => Fin.ext (by dsimp; have := i.2; omega)
        right_inv := fun i => Fin.ext (by dsimp; have := i.2; omega) }
    refine ⟨(D.arc e).rev,
      ⟨revFin _, fun i => (D.arc e).rev_segOpen i, fun i => Or.inr ((D.arc e).rev_segDir i),
        fun j hj => ⟨⟨(D.arc e).k - j.1, by have := j.2; omega⟩, ((D.arc e).rev_isBend j).mp hj, rfl⟩⟩,
      fun A' => ⟨A'.rev, revFin _, fun i => A'.rev_segOpen i, fun i => Or.inr (A'.rev_segDir i),
        fun j hj => ⟨⟨A'.k - j.1, by have := j.2; omega⟩, (A'.rev_isBend j).mp hj, rfl⟩⟩⟩

/-- Replace the two arcs at `e₁ ≠ e₂` in `D` with `B₁, B₂` to build a new `GoodDrawing V H`. -/
private noncomputable def replace_two_arcs {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) (hne12 : e₁ ≠ e₂)
    (B₁ : PolyArc (e₁.1.1 : ℂ) (e₁.1.2 : ℂ)) (B₂ : PolyArc (e₂.1.1 : ℂ) (e₂.1.2 : ℂ))
    (hvb1 : ∀ j, B₁.isBend j → B₁.pts j ∉ V)
    (hvb2 : ∀ j, B₂.isBend j → B₂.pts j ∉ V)
    (hvs1 : ∀ i (v : V), (v : ℂ) ∉ B₁.segOpen i)
    (hvs2 : ∀ i (v : V), (v : ℂ) ∉ B₂.segOpen i)
    (hbd12 : ∀ j₁ j₂, B₁.isBend j₁ → B₂.isBend j₂ → B₁.pts j₁ ≠ B₂.pts j₂)
    (hbd13 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₁ j₃, B₁.isBend j₁ → (D.arc e₃).isBend j₃ → B₁.pts j₁ ≠ (D.arc e₃).pts j₃)
    (hbd23 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₂ j₃, B₂.isBend j₂ → (D.arc e₃).isBend j₃ → B₂.pts j₂ ≠ (D.arc e₃).pts j₃)
    (hbs12 : ∀ j₁ i₂, B₁.isBend j₁ → B₁.pts j₁ ∉ B₂.segOpen i₂)
    (hbs21 : ∀ j₂ i₁, B₂.isBend j₂ → B₂.pts j₂ ∉ B₁.segOpen i₁)
    (hbs13 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₁ i₃, B₁.isBend j₁ → B₁.pts j₁ ∉ (D.arc e₃).segOpen i₃)
    (hbs23 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₂ i₃, B₂.isBend j₂ → B₂.pts j₂ ∉ (D.arc e₃).segOpen i₃)
    (hbs31 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₃ i₁, (D.arc e₃).isBend j₃ → (D.arc e₃).pts j₃ ∉ B₁.segOpen i₁)
    (hbs32 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ j₃ i₂, (D.arc e₃).isBend j₃ → (D.arc e₃).pts j₃ ∉ B₂.segOpen i₂)
    (htr12 : ∀ i₁ i₂, (B₁.segOpen i₁ ∩ B₂.segOpen i₂).Nonempty →
      cross2 (B₁.segEnd i₁ - B₁.segStart i₁) (B₂.segEnd i₂ - B₂.segStart i₂) ≠ 0)
    (htr31 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ i₃ i₁, ((D.arc e₃).segOpen i₃ ∩ B₁.segOpen i₁).Nonempty →
      cross2 ((D.arc e₃).segEnd i₃ - (D.arc e₃).segStart i₃) (B₁.segEnd i₁ - B₁.segStart i₁) ≠ 0)
    (htr32 : ∀ e₃, e₃ ≠ e₁ → e₃ ≠ e₂ → ∀ i₃ i₂, ((D.arc e₃).segOpen i₃ ∩ B₂.segOpen i₂).Nonempty →
      cross2 ((D.arc e₃).segEnd i₃ - (D.arc e₃).segStart i₃) (B₂.segEnd i₂ - B₂.segStart i₂) ≠ 0) :
    GoodDrawing V H := by
  let f : (e : CanonEdge H) → PolyArc (e.1.1 : ℂ) (e.1.2 : ℂ) := fun e =>
    if h1 : e = e₁ then h1 ▸ B₁ else if h2 : e = e₂ then h2 ▸ B₂ else D.arc e
  have hf1 : f e₁ = B₁ := by dsimp [f]; simp
  have hf2 : f e₂ = B₂ := by dsimp [f]; simp [hne12.symm]
  have hfo : ∀ e, e ≠ e₁ → e ≠ e₂ → f e = D.arc e := fun e h1 h2 => by dsimp [f]; simp [h1, h2]
  exact
    { arc := f
      hvert_not_bend := fun e => by
        by_cases h1 : e = e₁
        · subst h1; rw [hf1]; exact hvb1
        · by_cases h2 : e = e₂
          · subst h2; rw [hf2]; exact hvb2
          · rw [hfo e h1 h2]; exact D.hvert_not_bend e
      hvert_not_seg := fun e => by
        by_cases h1 : e = e₁
        · subst h1; rw [hf1]; exact hvs1
        · by_cases h2 : e = e₂
          · subst h2; rw [hf2]; exact hvs2
          · rw [hfo e h1 h2]; exact D.hvert_not_seg e
      hbend_disj := fun ea eb hne => by
        by_cases ha1 : ea = e₁
        · subst ha1
          by_cases hb2 : eb = e₂
          · subst hb2; rw [hf1, hf2]; exact hbd12
          · rw [hf1, hfo eb hne.symm hb2]; exact hbd13 eb hne.symm hb2
        · by_cases ha2 : ea = e₂
          · subst ha2
            by_cases hb1 : eb = e₁
            · subst hb1; rw [hf2, hf1]; exact fun ja jb hba hbb => (hbd12 jb ja hbb hba).symm
            · rw [hf2, hfo eb hb1 hne.symm]; exact hbd23 eb hb1 hne.symm
          · by_cases hb1 : eb = e₁
            · subst hb1; rw [hfo ea ha1 ha2, hf1]; exact fun ja jb hba hbb => (hbd13 ea ha1 ha2 jb ja hbb hba).symm
            · by_cases hb2 : eb = e₂
              · subst hb2; rw [hfo ea ha1 ha2, hf2]; exact fun ja jb hba hbb => (hbd23 ea ha1 ha2 jb ja hbb hba).symm
              · rw [hfo ea ha1 ha2, hfo eb hb1 hb2]; exact D.hbend_disj ea eb hne
      hbend_not_seg := fun ea eb hne => by
        by_cases ha1 : ea = e₁
        · subst ha1
          by_cases hb2 : eb = e₂
          · subst hb2; rw [hf1, hf2]; exact hbs12
          · rw [hf1, hfo eb hne.symm hb2]; exact hbs13 eb hne.symm hb2
        · by_cases ha2 : ea = e₂
          · subst ha2
            by_cases hb1 : eb = e₁
            · subst hb1; rw [hf2, hf1]; exact hbs21
            · rw [hf2, hfo eb hb1 hne.symm]; exact hbs23 eb hb1 hne.symm
          · by_cases hb1 : eb = e₁
            · subst hb1; rw [hfo ea ha1 ha2, hf1]; exact hbs31 ea ha1 ha2
            · by_cases hb2 : eb = e₂
              · subst hb2; rw [hfo ea ha1 ha2, hf2]; exact hbs32 ea ha1 ha2
              · rw [hfo ea ha1 ha2, hfo eb hb1 hb2]; exact D.hbend_not_seg ea eb hne
      hseg_transverse := fun ea eb hne => by
        by_cases ha1 : ea = e₁
        · subst ha1
          by_cases hb2 : eb = e₂
          · subst hb2; rw [hf1, hf2]; exact htr12
          · rw [hf1, hfo eb hne.symm hb2]
            exact fun ia ib hne_int => by
              rw [cross2_antisymm]; exact neg_ne_zero.mpr (htr31 eb hne.symm hb2 ib ia (Set.inter_comm _ _ ▸ hne_int))
        · by_cases ha2 : ea = e₂
          · subst ha2
            by_cases hb1 : eb = e₁
            · subst hb1; rw [hf2, hf1]
              exact fun ia ib hne_int => by
                rw [cross2_antisymm]; exact neg_ne_zero.mpr (htr12 ib ia (Set.inter_comm _ _ ▸ hne_int))
            · rw [hf2, hfo eb hb1 hne.symm]
              exact fun ia ib hne_int => by
                rw [cross2_antisymm]; exact neg_ne_zero.mpr (htr32 eb hb1 hne.symm ib ia (Set.inter_comm _ _ ▸ hne_int))
          · by_cases hb1 : eb = e₁
            · subst hb1; rw [hfo ea ha1 ha2, hf1]; exact htr31 ea ha1 ha2
            · by_cases hb2 : eb = e₂
              · subst hb2; rw [hfo ea ha1 ha2, hf2]; exact htr32 ea ha1 ha2
              · rw [hfo ea ha1 ha2, hfo eb hb1 hb2]; exact D.hseg_transverse ea eb hne }

private structure AdjCrossData {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) where
  u : V
  v₁ : V
  v₂ : V
  hv12_ne : v₁ ≠ v₂
  A₁ : PolyArc (u : ℂ) (v₁ : ℂ)
  A₂ : PolyArc (u : ℂ) (v₂ : ℂ)
  σ₁ : Fin A₁.k ≃ Fin (D.arc e₁).k
  hσ1_open : ∀ i, A₁.segOpen i = (D.arc e₁).segOpen (σ₁ i)
  hσ1_dir : ∀ i, A₁.segEnd i - A₁.segStart i = (D.arc e₁).segEnd (σ₁ i) - (D.arc e₁).segStart (σ₁ i) ∨
                 A₁.segEnd i - A₁.segStart i = -((D.arc e₁).segEnd (σ₁ i) - (D.arc e₁).segStart (σ₁ i))
  hσ1_bend : ∀ j, A₁.isBend j → ∃ j', (D.arc e₁).isBend j' ∧ A₁.pts j = (D.arc e₁).pts j'
  σ₂ : Fin A₂.k ≃ Fin (D.arc e₂).k
  hσ2_open : ∀ i, A₂.segOpen i = (D.arc e₂).segOpen (σ₂ i)
  hσ2_dir : ∀ i, A₂.segEnd i - A₂.segStart i = (D.arc e₂).segEnd (σ₂ i) - (D.arc e₂).segStart (σ₂ i) ∨
                 A₂.segEnd i - A₂.segStart i = -((D.arc e₂).segEnd (σ₂ i) - (D.arc e₂).segStart (σ₂ i))
  hσ2_bend : ∀ j, A₂.isBend j → ∃ j', (D.arc e₂).isBend j' ∧ A₂.pts j = (D.arc e₂).pts j'
  rev1 : ∀ A₁' : PolyArc (u : ℂ) (v₁ : ℂ), ∃ B₁ : PolyArc (e₁.1.1 : ℂ) (e₁.1.2 : ℂ),
    ∃ τ₁ : Fin B₁.k ≃ Fin A₁'.k,
      (∀ i, B₁.segOpen i = A₁'.segOpen (τ₁ i)) ∧
      (∀ i, B₁.segEnd i - B₁.segStart i = A₁'.segEnd (τ₁ i) - A₁'.segStart (τ₁ i) ∨
            B₁.segEnd i - B₁.segStart i = -(A₁'.segEnd (τ₁ i) - A₁'.segStart (τ₁ i))) ∧
      (∀ j, B₁.isBend j → ∃ j', A₁'.isBend j' ∧ B₁.pts j = A₁'.pts j')
  rev2 : ∀ A₂' : PolyArc (u : ℂ) (v₂ : ℂ), ∃ B₂ : PolyArc (e₂.1.1 : ℂ) (e₂.1.2 : ℂ),
    ∃ τ₂ : Fin B₂.k ≃ Fin A₂'.k,
      (∀ i, B₂.segOpen i = A₂'.segOpen (τ₂ i)) ∧
      (∀ i, B₂.segEnd i - B₂.segStart i = A₂'.segEnd (τ₂ i) - A₂'.segStart (τ₂ i) ∨
            B₂.segEnd i - B₂.segStart i = -(A₂'.segEnd (τ₂ i) - A₂'.segStart (τ₂ i))) ∧
      (∀ j, B₂.isBend j → ∃ j', A₂'.isBend j' ∧ B₂.pts j = A₂'.pts j')
  i₁ : Fin A₁.k
  i₂ : Fin A₂.k
  j₁ : Fin A₁.k
  j₂ : Fin A₂.k
  x : ℂ
  y : ℂ
  t₁ : ℝ
  t₂ : ℝ
  s₁ : ℝ
  s₂ : ℝ
  ε : ℝ
  ht10 : 0 < t₁
  ht11 : t₁ < 1
  ht20 : 0 < t₂
  ht21 : t₂ < 1
  hs10 : 0 < s₁
  hs11 : s₁ < 1
  hs20 : 0 < s₂
  hs21 : s₂ < 1
  hx1 : x = A₁.segStart i₁ + (t₁ : ℂ) * (A₁.segEnd i₁ - A₁.segStart i₁)
  hx2 : x = A₂.segStart i₂ + (t₂ : ℂ) * (A₂.segEnd i₂ - A₂.segStart i₂)
  hy1 : y = A₁.segStart j₁ + (s₁ : ℂ) * (A₁.segEnd j₁ - A₁.segStart j₁)
  hy2 : y = A₂.segStart j₂ + (s₂ : ℂ) * (A₂.segEnd j₂ - A₂.segStart j₂)
  hmin1 : ∀ (r₁ : Fin A₁.k) (r₂ : Fin A₂.k) (z : ℂ) (t : ℝ), 0 < t → t < 1 →
    z = A₁.segStart r₁ + (t : ℂ) * (A₁.segEnd r₁ - A₁.segStart r₁) → z ∈ A₂.segOpen r₂ →
    (i₁.1 : ℝ) + t₁ ≤ (r₁.1 : ℝ) + t
  hmin2 : ∀ (r₁ : Fin A₁.k) (r₂ : Fin A₂.k) (z : ℂ) (t : ℝ), 0 < t → t < 1 →
    z ∈ A₁.segOpen r₁ → z = A₂.segStart r₂ + (t : ℂ) * (A₂.segEnd r₂ - A₂.segStart r₂) →
    (j₂.1 : ℝ) + s₂ ≤ (r₂.1 : ℝ) + t
  hε_pos : 0 < ε
  hεt1l : ε < t₁ * ‖A₁.segEnd i₁ - A₁.segStart i₁‖
  hεt1r : ε < (1 - t₁) * ‖A₁.segEnd i₁ - A₁.segStart i₁‖
  hεt2l : ε < t₂ * ‖A₂.segEnd i₂ - A₂.segStart i₂‖
  hεt2r : ε < (1 - t₂) * ‖A₂.segEnd i₂ - A₂.segStart i₂‖
  hεs1l : ε < s₁ * ‖A₁.segEnd j₁ - A₁.segStart j₁‖
  hεs1r : ε < (1 - s₁) * ‖A₁.segEnd j₁ - A₁.segStart j₁‖
  hεs2l : ε < s₂ * ‖A₂.segEnd j₂ - A₂.segStart j₂‖
  hεs2r : ε < (1 - s₂) * ‖A₂.segEnd j₂ - A₂.segStart j₂‖
  hεxy : x ≠ y → 3 * ε < ‖x - y‖
  hεV : ∀ v : V, ε < ‖(v : ℂ) - x‖ ∧ ε < ‖(v : ℂ) - y‖
  hεpts : ∀ (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)), ε < ‖(D.arc e).pts j - x‖ ∧ ε < ‖(D.arc e).pts j - y‖
  hεsegs : ∀ (e : CanonEdge H) (s : Fin (D.arc e).k),
    (x ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε < ‖z - x‖) ∧
    (y ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε < ‖z - y‖)

private lemma exists_adjCrossData {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) (hne12 : e₁ ≠ e₂)
    (hcr : 0 < D.segCrossCount e₁ e₂)
    (hadj : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) :
    Nonempty (AdjCrossData D e₁ e₂) := by
  obtain ⟨u, v₁, v₂, hv1_eq, hv2_eq⟩ :
      ∃ (u v₁ v₂ : V),
        ((e₁.1.1 = u ∧ e₁.1.2 = v₁) ∨ (e₁.1.2 = u ∧ e₁.1.1 = v₁)) ∧
        ((e₂.1.1 = u ∧ e₂.1.2 = v₂) ∨ (e₂.1.2 = u ∧ e₂.1.1 = v₂)) := by
    rcases hadj with h | h | h | h
    · exact ⟨e₁.1.1, e₁.1.2, e₂.1.2, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨e₁.1.1, e₁.1.2, e₂.1.1, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨h.symm, rfl⟩⟩
    · exact ⟨e₁.1.2, e₁.1.1, e₂.1.2, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨e₁.1.2, e₁.1.1, e₂.1.1, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨h.symm, rfl⟩⟩
  obtain ⟨A₁, ⟨σ₁, hσ1_open, hσ1_dir, hσ1_bend⟩, rev1⟩ := D.orient_edge_from e₁ u v₁ hv1_eq
  obtain ⟨A₂, ⟨σ₂, hσ2_open, hσ2_dir, hσ2_bend⟩, rev2⟩ := D.orient_edge_from e₂ u v₂ hv2_eq
  have hv12_ne : v₁ ≠ v₂ := by
    intro heq; subst heq; apply hne12
    rcases hv1_eq with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hv2_eq with ⟨h21, h22⟩ | ⟨h21, h22⟩
    · exact Subtype.ext (Prod.ext (h11.trans h21.symm) (h12.trans h22.symm))
    · exfalso; have c1 := e₁.2.2; have c2 := e₂.2.2; rw [h11, h12] at c1; rw [h21, h22] at c2; exact cLt_asymm c1 c2
    · exfalso; have c1 := e₁.2.2; have c2 := e₂.2.2; rw [h11, h12] at c1; rw [h21, h22] at c2; exact cLt_asymm c1 c2
    · exact Subtype.ext (Prod.ext (h12.trans h22.symm) (h11.trans h21.symm))
  have hA12_trans : ∀ (i : Fin A₁.k) (j : Fin A₂.k),
      (A₁.segOpen i ∩ A₂.segOpen j).Nonempty →
      cross2 (A₁.segEnd i - A₁.segStart i) (A₂.segEnd j - A₂.segStart j) ≠ 0 := by
    intro i j hne
    rw [hσ1_open i, hσ2_open j] at hne
    have htr := D.hseg_transverse e₁ e₂ hne12 (σ₁ i) (σ₂ j) hne
    rcases hσ1_dir i with h1 | h1 <;> rcases hσ2_dir j with h2 | h2
    · rwa [h1, h2]
    · rw [h1, h2, cross2_neg_right]; exact neg_ne_zero.mpr htr
    · rw [h1, h2, cross2_neg_left]; exact neg_ne_zero.mpr htr
    · rw [h1, h2, cross2_neg_left, cross2_neg_right, neg_neg]; exact htr
  let CP : Finset (Fin A₁.k × Fin A₂.k) :=
    Finset.univ.filter fun p => (A₁.segOpen p.1 ∩ A₂.segOpen p.2).Nonempty
  have hCP_card : CP.card = D.segCrossCount e₁ e₂ := by
    dsimp only [CP, segCrossCount]
    refine Finset.card_bij (fun p _ => (σ₁ p.1, σ₂ p.2)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [← hσ1_open, ← hσ2_open]
    · intro a _ b _ h; exact Prod.ext (σ₁.injective (congr_arg Prod.fst h)) (σ₂.injective (congr_arg Prod.snd h))
    · intro q hq
      refine ⟨(σ₁.symm q.1, σ₂.symm q.2), ?_, Prod.ext (σ₁.apply_symm_apply _) (σ₂.apply_symm_apply _)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [hσ1_open, hσ2_open, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hCP_ne : CP.Nonempty := Finset.card_pos.mp (hCP_card.symm ▸ hcr)
  have hcross_data : ∀ p ∈ CP, ∃ x : ℂ, ∃ t₁ t₂ : ℝ,
      0 < t₁ ∧ t₁ < 1 ∧ 0 < t₂ ∧ t₂ < 1 ∧
      x = A₁.segStart p.1 + (t₁ : ℂ) * (A₁.segEnd p.1 - A₁.segStart p.1) ∧
      x = A₂.segStart p.2 + (t₂ : ℂ) * (A₂.segEnd p.2 - A₂.segStart p.2) := by
    intro p hp
    obtain ⟨x, hx1, hx2⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨t₁, ht10, ht11, hx1'⟩ := mem_openSegment_iff_param.mp hx1
    obtain ⟨t₂, ht20, ht21, hx2'⟩ := mem_openSegment_iff_param.mp hx2
    exact ⟨x, t₁, t₂, ht10, ht11, ht20, ht21, hx1', hx2'⟩
  let xOf : (Fin A₁.k × Fin A₂.k) → ℂ := fun p => if hp : p ∈ CP then Classical.choose (hcross_data p hp) else 0
  let t1Of : (Fin A₁.k × Fin A₂.k) → ℝ := fun p =>
    if hp : p ∈ CP then Classical.choose (Classical.choose_spec (hcross_data p hp)) else 0
  let t2Of : (Fin A₁.k × Fin A₂.k) → ℝ := fun p =>
    if hp : p ∈ CP then Classical.choose (Classical.choose_spec (Classical.choose_spec (hcross_data p hp))) else 0
  have hspec : ∀ p ∈ CP, 0 < t1Of p ∧ t1Of p < 1 ∧ 0 < t2Of p ∧ t2Of p < 1 ∧
      xOf p = A₁.segStart p.1 + (t1Of p : ℂ) * (A₁.segEnd p.1 - A₁.segStart p.1) ∧
      xOf p = A₂.segStart p.2 + (t2Of p : ℂ) * (A₂.segEnd p.2 - A₂.segStart p.2) := by
    intro p hp; dsimp only [xOf, t1Of, t2Of]
    rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcross_data p hp)))
  have huniq_pt : ∀ p ∈ CP, ∀ z, z ∈ A₁.segOpen p.1 → z ∈ A₂.segOpen p.2 → z = xOf p := by
    intro p hp z hz1 hz2
    have hsp := hspec p hp
    have htr := hA12_trans p.1 p.2 ⟨z, hz1, hz2⟩
    obtain ⟨tz1, _, _, hz1'⟩ := mem_openSegment_iff_param.mp hz1
    obtain ⟨tz2, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
    exact eq_of_mem_lines_cross2_ne htr ⟨tz1, hz1'⟩ ⟨t1Of p, hsp.2.2.2.2.1⟩ ⟨tz2, hz2'⟩ ⟨t2Of p, hsp.2.2.2.2.2⟩
  obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image CP (fun p => (p.1.1 : ℝ) + t1Of p) hCP_ne
  obtain ⟨q₀, hq₀, hq₀_min⟩ := Finset.exists_min_image CP (fun p => (p.2.1 : ℝ) + t2Of p) hCP_ne
  let i₁ := p₀.1; let i₂ := p₀.2; let x := xOf p₀; let t₁ := t1Of p₀; let t₂ := t2Of p₀
  let j₁ := q₀.1; let j₂ := q₀.2; let y := xOf q₀; let s₁ := t1Of q₀; let s₂ := t2Of q₀
  have hsp_p := hspec p₀ hp₀; have hsp_q := hspec q₀ hq₀
  let allPts : Finset ℂ := V ∪ (Finset.univ : Finset (CanonEdge H)).biUnion fun e =>
    (Finset.univ : Finset (Fin ((D.arc e).k + 1))).image (D.arc e).pts
  have hnot_allPts : ∀ (w : ℂ) (s : Fin (D.arc e₁).k), w ∈ (D.arc e₁).segOpen s → w ∉ allPts := by
    intro w s hw hm
    rcases Finset.mem_union.mp hm with hV | hB
    · exact D.hvert_not_seg e₁ s ⟨w, hV⟩ hw
    · rcases Finset.mem_biUnion.mp hB with ⟨e, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨j, _, rfl⟩
      by_cases hb : (D.arc e).isBend j
      · by_cases hee : e = e₁
        · subst hee; exact (D.arc e).hno_pt_on_seg s j hw
        · exact D.hbend_not_seg e e₁ hee j s hb hw
      · dsimp only [PolyArc.isBend] at hb
        have hV : (D.arc e).pts j ∈ V := by
          by_cases h0 : j.1 = 0
          · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, (D.arc e).hstart]; exact e.1.1.2
          · rw [show j = ⟨(D.arc e).k, by omega⟩ from Fin.ext (by dsimp; have := j.2; omega), (D.arc e).hend]; exact e.1.2.2
        exact D.hvert_not_seg e₁ s ⟨_, hV⟩ hw
  have hx_not_pts : x ∉ allPts := hnot_allPts x (σ₁ i₁)
    (by rw [← hσ1_open i₁]; exact mem_openSegment_iff_param.mpr ⟨t₁, hsp_p.1, hsp_p.2.1, hsp_p.2.2.2.2.1⟩)
  have hy_not_pts : y ∉ allPts := hnot_allPts y (σ₁ j₁)
    (by rw [← hσ1_open j₁]; exact mem_openSegment_iff_param.mpr ⟨s₁, hsp_q.1, hsp_q.2.1, hsp_q.2.2.2.2.1⟩)
  have hpts : ∃ ε₁ > 0, ∀ z ∈ allPts, ε₁ < ‖z - x‖ ∧ ε₁ < ‖z - y‖ := by
    by_cases hne : allPts.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_min_image allPts (fun z => min ‖z - x‖ ‖z - y‖) hne
      have hpos : 0 < min ‖z₀ - x‖ ‖z₀ - y‖ := lt_min
        (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx_not_pts (h ▸ hz₀)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hy_not_pts (h ▸ hz₀)))
      refine ⟨min ‖z₀ - x‖ ‖z₀ - y‖ / 2, by positivity, fun z hz => ?_⟩
      have hle := hmin z hz
      exact ⟨by linarith [min_le_left ‖z - x‖ ‖z - y‖], by linarith [min_le_right ‖z - x‖ ‖z - y‖]⟩
    · refine ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  have hsegs : ∃ ε₂ > 0, ∀ (e : CanonEdge H) (s : Fin (D.arc e).k),
      (x ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε₂ < ‖z - x‖) ∧
      (y ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε₂ < ‖z - y‖) := by
    let Segs : Type := Σ e : CanonEdge H, Fin (D.arc e).k
    let fx : Segs → ℝ := fun p => if x ∉ (D.arc p.1).segClosed p.2 then Metric.infDist x ((D.arc p.1).segClosed p.2) else 1
    let fy : Segs → ℝ := fun p => if y ∉ (D.arc p.1).segClosed p.2 then Metric.infDist y ((D.arc p.1).segClosed p.2) else 1
    have hpos_seg : ∀ (w : ℂ) (p : Segs), w ∉ (D.arc p.1).segClosed p.2 → 0 < Metric.infDist w ((D.arc p.1).segClosed p.2) := by
      intro w p hnot
      have hcomp : IsCompact ((D.arc p.1).segClosed p.2) := by
        dsimp only [PolyArc.segClosed]; rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
      exact (hcomp.isClosed.notMem_iff_infDist_pos ⟨_, left_mem_segment _ _ _⟩).mp hnot
    by_cases hne : (Finset.univ : Finset Segs).Nonempty
    · obtain ⟨p', _, hmin⟩ := Finset.exists_min_image Finset.univ (fun p => min (fx p) (fy p)) hne
      have hpos : 0 < min (fx p') (fy p') := lt_min
        (by dsimp only [fx]; by_cases h : x ∉ (D.arc p'.1).segClosed p'.2
            · rw [ite_eq_left h]; exact hpos_seg x p' h
            · rw [ite_eq_right h]; exact zero_lt_one)
        (by dsimp only [fy]; by_cases h : y ∉ (D.arc p'.1).segClosed p'.2
            · rw [ite_eq_left h]; exact hpos_seg y p' h
            · rw [ite_eq_right h]; exact zero_lt_one)
      refine ⟨min (fx p') (fy p') / 2, by positivity, fun e s => ⟨fun hnot z hz => ?_, fun hnot z hz => ?_⟩⟩
      · have hle := hmin ⟨e, s⟩ (Finset.mem_univ _)
        have h1 : fx ⟨e, s⟩ = Metric.infDist x ((D.arc e).segClosed s) := by dsimp [fx]; rw [ite_eq_left hnot]
        have h2 : Metric.infDist x ((D.arc e).segClosed s) ≤ ‖z - x‖ := by rw [← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem hz
        linarith [min_le_left (fx ⟨e, s⟩) (fy ⟨e, s⟩)]
      · have hle := hmin ⟨e, s⟩ (Finset.mem_univ _)
        have h1 : fy ⟨e, s⟩ = Metric.infDist y ((D.arc e).segClosed s) := by dsimp [fy]; rw [ite_eq_left hnot]
        have h2 : Metric.infDist y ((D.arc e).segClosed s) ≤ ‖z - y‖ := by rw [← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem hz
        linarith [min_le_right (fx ⟨e, s⟩) (fy ⟨e, s⟩)]
    · refine ⟨1, zero_lt_one, fun e s => (hne ⟨⟨e, s⟩, Finset.mem_univ _⟩).elim⟩
  obtain ⟨ε₁, hε1, h1⟩ := hpts; obtain ⟨ε₂, hε2, h2⟩ := hsegs
  let ε_xy : ℝ := if x ≠ y then ‖x - y‖ / 4 else 1
  have hεxy_pos : 0 < ε_xy := by
    dsimp only [ε_xy]; split_ifs with h
    · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (by norm_num)
    · exact zero_lt_one
  let ε_seg1 := min (min (t₁ * ‖A₁.segEnd i₁ - A₁.segStart i₁‖) ((1 - t₁) * ‖A₁.segEnd i₁ - A₁.segStart i₁‖))
                    (min (t₂ * ‖A₂.segEnd i₂ - A₂.segStart i₂‖) ((1 - t₂) * ‖A₂.segEnd i₂ - A₂.segStart i₂‖))
  let ε_seg2 := min (min (s₁ * ‖A₁.segEnd j₁ - A₁.segStart j₁‖) ((1 - s₁) * ‖A₁.segEnd j₁ - A₁.segStart j₁‖))
                    (min (s₂ * ‖A₂.segEnd j₂ - A₂.segStart j₂‖) ((1 - s₂) * ‖A₂.segEnd j₂ - A₂.segStart j₂‖))
  have hεs1 : 0 < ε_seg1 := by
    have hn1 : 0 < ‖A₁.segEnd i₁ - A₁.segStart i₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (A₁.seg_ne i₁).symm)
    have hn2 : 0 < ‖A₂.segEnd i₂ - A₂.segStart i₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (A₂.seg_ne i₂).symm)
    exact lt_min (lt_min (mul_pos hsp_p.1 hn1) (mul_pos (by linarith [hsp_p.2.1]) hn1))
                 (lt_min (mul_pos hsp_p.2.2.1 hn2) (mul_pos (by linarith [hsp_p.2.2.2.1]) hn2))
  have hεs2 : 0 < ε_seg2 := by
    have hn1 : 0 < ‖A₁.segEnd j₁ - A₁.segStart j₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (A₁.seg_ne j₁).symm)
    have hn2 : 0 < ‖A₂.segEnd j₂ - A₂.segStart j₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (A₂.seg_ne j₂).symm)
    exact lt_min (lt_min (mul_pos hsp_q.1 hn1) (mul_pos (by linarith [hsp_q.2.1]) hn1))
                 (lt_min (mul_pos hsp_q.2.2.1 hn2) (mul_pos (by linarith [hsp_q.2.2.2.1]) hn2))
  let ε := min (min ε₁ ε₂) (min ε_xy (min (ε_seg1 / 2) (ε_seg2 / 2)))
  have hε_pos : 0 < ε := lt_min (lt_min hε1 hε2) (lt_min hεxy_pos (lt_min (by positivity) (by positivity)))
  have hle1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hlexy : ε ≤ ε_xy := (min_le_right _ _).trans (min_le_left _ _)
  have hles1 : ε ≤ ε_seg1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hles2 : ε ≤ ε_seg2 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨{
    u := u, v₁ := v₁, v₂ := v₂, hv12_ne := hv12_ne, A₁ := A₁, A₂ := A₂,
    σ₁ := σ₁, hσ1_open := hσ1_open, hσ1_dir := hσ1_dir, hσ1_bend := hσ1_bend,
    σ₂ := σ₂, hσ2_open := hσ2_open, hσ2_dir := hσ2_dir, hσ2_bend := hσ2_bend,
    rev1 := rev1, rev2 := rev2,
    i₁ := i₁, i₂ := i₂, j₁ := j₁, j₂ := j₂, x := x, y := y,
    t₁ := t₁, t₂ := t₂, s₁ := s₁, s₂ := s₂, ε := ε,
    ht10 := hsp_p.1, ht11 := hsp_p.2.1, ht20 := hsp_p.2.2.1, ht21 := hsp_p.2.2.2.1,
    hs10 := hsp_q.1, hs11 := hsp_q.2.1, hs20 := hsp_q.2.2.1, hs21 := hsp_q.2.2.2.1,
    hx1 := hsp_p.2.2.2.2.1, hx2 := hsp_p.2.2.2.2.2, hy1 := hsp_q.2.2.2.2.1, hy2 := hsp_q.2.2.2.2.2,
    hmin1 := fun r₁ r₂ z t ht0 ht1 hz1 hz2 => by
      have hz1o : z ∈ A₁.segOpen r₁ := mem_openSegment_iff_param.mpr ⟨t, ht0, ht1, hz1⟩
      have hmem : (r₁, r₂) ∈ CP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz1o, hz2⟩⟩
      have hzeq := huniq_pt (r₁, r₂) hmem z hz1o hz2
      have hteq := PolyArc.segOpen_param_uniq (A₁.seg_ne r₁) hz1 (hzeq ▸ (hspec (r₁, r₂) hmem).2.2.2.2.1)
      have hmin := hp₀_min (r₁, r₂) hmem
      rwa [← hteq] at hmin
    hmin2 := fun r₁ r₂ z t ht0 ht1 hz1 hz2 => by
      have hz2o : z ∈ A₂.segOpen r₂ := mem_openSegment_iff_param.mpr ⟨t, ht0, ht1, hz2⟩
      have hmem : (r₁, r₂) ∈ CP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz1, hz2o⟩⟩
      have hzeq := huniq_pt (r₁, r₂) hmem z hz1 hz2o
      have hteq := PolyArc.segOpen_param_uniq (A₂.seg_ne r₂) hz2 (hzeq ▸ (hspec (r₁, r₂) hmem).2.2.2.2.2)
      have hmin := hq₀_min (r₁, r₂) hmem
      rwa [← hteq] at hmin
    hε_pos := hε_pos,
    hεt1l := by linarith [((min_le_left _ _).trans (min_le_left _ _) : ε_seg1 ≤ t₁ * ‖A₁.segEnd i₁ - A₁.segStart i₁‖)],
    hεt1r := by linarith [((min_le_left _ _).trans (min_le_right _ _) : ε_seg1 ≤ (1 - t₁) * ‖A₁.segEnd i₁ - A₁.segStart i₁‖)],
    hεt2l := by linarith [((min_le_right _ _).trans (min_le_left _ _) : ε_seg1 ≤ t₂ * ‖A₂.segEnd i₂ - A₂.segStart i₂‖)],
    hεt2r := by linarith [((min_le_right _ _).trans (min_le_right _ _) : ε_seg1 ≤ (1 - t₂) * ‖A₂.segEnd i₂ - A₂.segStart i₂‖)],
    hεs1l := by linarith [((min_le_left _ _).trans (min_le_left _ _) : ε_seg2 ≤ s₁ * ‖A₁.segEnd j₁ - A₁.segStart j₁‖)],
    hεs1r := by linarith [((min_le_left _ _).trans (min_le_right _ _) : ε_seg2 ≤ (1 - s₁) * ‖A₁.segEnd j₁ - A₁.segStart j₁‖)],
    hεs2l := by linarith [((min_le_right _ _).trans (min_le_left _ _) : ε_seg2 ≤ s₂ * ‖A₂.segEnd j₂ - A₂.segStart j₂‖)],
    hεs2r := by linarith [((min_le_right _ _).trans (min_le_right _ _) : ε_seg2 ≤ (1 - s₂) * ‖A₂.segEnd j₂ - A₂.segStart j₂‖)],
    hεxy := fun hxy => by
      have : ε_xy = ‖x - y‖ / 4 := by dsimp [ε_xy]; rw [ite_eq_left hxy]
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      linarith,
    hεV := fun v => let h := h1 v.1 (Finset.mem_union_left _ v.2); ⟨lt_of_le_of_lt hle1 h.1, lt_of_le_of_lt hle1 h.2⟩,
    hεpts := fun e j => let h := h1 ((D.arc e).pts j) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)); ⟨lt_of_le_of_lt hle1 h.1, lt_of_le_of_lt hle1 h.2⟩,
    hεsegs := fun e s => ⟨fun hnot z hz => lt_of_le_of_lt hle2 ((h2 e s).1 hnot z hz),
      fun hnot z hz => lt_of_le_of_lt hle2 ((h2 e s).2 hnot z hz)⟩ }⟩

namespace AdjCrossData

private noncomputable def v₁x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  unitDir (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁)

private noncomputable def v₂x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  unitDir (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂)

private noncomputable def v₁y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  unitDir (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁)

private noncomputable def v₂y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  unitDir (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂)

private noncomputable def d1x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℝ :=
  ‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖

private noncomputable def d2x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℝ :=
  ‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖

private noncomputable def d1y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℝ :=
  ‖G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁‖

private noncomputable def d2y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℝ :=
  ‖G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂‖

private noncomputable def ax {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  G.x - (G.ε : ℂ) * G.v₁x

private noncomputable def bx {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  G.x + (G.ε : ℂ) * G.v₂x

private noncomputable def ay {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  G.y - (G.ε : ℂ) * G.v₂y

private noncomputable def by_ {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ℂ :=
  G.y + (G.ε : ℂ) * G.v₁y

private lemma d1x_pos {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : 0 < G.d1x :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (G.A₁.seg_ne G.i₁).symm)

private lemma d2x_pos {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : 0 < G.d2x :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (G.A₂.seg_ne G.i₂).symm)

private lemma d1y_pos {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : 0 < G.d1y :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (G.A₁.seg_ne G.j₁).symm)

private lemma d2y_pos {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : 0 < G.d2y :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (G.A₂.seg_ne G.j₂).symm)

private lemma norm_v₁x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ‖G.v₁x‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr (G.A₁.seg_ne G.i₁).symm)

private lemma norm_v₂x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ‖G.v₂x‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr (G.A₂.seg_ne G.i₂).symm)

private lemma norm_v₁y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ‖G.v₁y‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr (G.A₁.seg_ne G.j₁).symm)

private lemma norm_v₂y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : ‖G.v₂y‖ = 1 :=
  norm_unitDir (sub_ne_zero.mpr (G.A₂.seg_ne G.j₂).symm)

private lemma A12_trans {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (i : Fin G.A₁.k) (j : Fin G.A₂.k) (hne : (G.A₁.segOpen i ∩ G.A₂.segOpen j).Nonempty) :
    cross2 (G.A₁.segEnd i - G.A₁.segStart i) (G.A₂.segEnd j - G.A₂.segStart j) ≠ 0 := by
  rw [G.hσ1_open i, G.hσ2_open j] at hne
  have htr := D.hseg_transverse e₁ e₂ hne12 (G.σ₁ i) (G.σ₂ j) hne
  rcases G.hσ1_dir i with h1 | h1 <;> rcases G.hσ2_dir j with h2 | h2
  · rwa [h1, h2]
  · rw [h1, h2, cross2_neg_right]; exact neg_ne_zero.mpr htr
  · rw [h1, h2, cross2_neg_left]; exact neg_ne_zero.mpr htr
  · rw [h1, h2, cross2_neg_left, cross2_neg_right, neg_neg]; exact htr

private lemma cross_x {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    cross2 G.v₁x G.v₂x ≠ 0 := by
  have htr := G.A12_trans hne12 G.i₁ G.i₂ ⟨G.x,
    mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩,
    mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩⟩
  have h1 : G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁ = (G.d1x : ℂ) * G.v₁x := by
    have hd : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
    dsimp [v₁x, d1x, unitDir]; rw [mul_div_cancel₀ _ hd]
  have h2 : G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂ = (G.d2x : ℂ) * G.v₂x := by
    have hd : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
    dsimp [v₂x, d2x, unitDir]; rw [mul_div_cancel₀ _ hd]
  rw [h1, h2, cross2_smul_left, cross2_smul_right] at htr
  exact fun h => htr (by rw [h, mul_zero, mul_zero])

private lemma cross_y {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    cross2 G.v₁y G.v₂y ≠ 0 := by
  have htr := G.A12_trans hne12 G.j₁ G.j₂ ⟨G.y,
    mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩,
    mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩⟩
  have h1 : G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁ = (G.d1y : ℂ) * G.v₁y := by
    have hd : (‖G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1y_pos.ne'
    dsimp [v₁y, d1y, unitDir]; rw [mul_div_cancel₀ _ hd]
  have h2 : G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂ = (G.d2y : ℂ) * G.v₂y := by
    have hd : (‖G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2y_pos.ne'
    dsimp [v₂y, d2y, unitDir]; rw [mul_div_cancel₀ _ hd]
  rw [h1, h2, cross2_smul_left, cross2_smul_right] at htr
  exact fun h => htr (by rw [h, mul_zero, mul_zero])

private lemma ax_eq {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    G.ax = G.A₁.segStart G.i₁ + ((G.t₁ - G.ε / G.d1x : ℝ) : ℂ) * (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁) := by
  dsimp only [ax, v₁x, unitDir, d1x]; rw [G.hx1]
  have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
  push_cast; field_simp; ring

private lemma bx_eq {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    G.bx = G.A₂.segStart G.i₂ + ((G.t₂ + G.ε / G.d2x : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) := by
  dsimp only [bx, v₂x, unitDir, d2x]; rw [G.hx2]
  have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
  push_cast; field_simp; ring

private lemma ay_eq {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    G.ay = G.A₂.segStart G.j₂ + ((G.s₂ - G.ε / G.d2y : ℝ) : ℂ) * (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂) := by
  dsimp only [ay, v₂y, unitDir, d2y]; rw [G.hy2]
  have hdne : (‖G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2y_pos.ne'
  push_cast; field_simp; ring

private lemma by_eq {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    G.by_ = G.A₁.segStart G.j₁ + ((G.s₁ + G.ε / G.d1y : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) := by
  dsimp only [by_, v₁y, unitDir, d1y]; rw [G.hy1]
  have hdne : (‖G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1y_pos.ne'
  push_cast; field_simp; ring

private lemma x_eq_y_iff {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    G.x = G.y ↔ G.i₁ = G.j₁ ∧ G.i₂ = G.j₂ := by
  constructor
  · intro hxy
    have hx1 : G.x ∈ G.A₁.segOpen G.i₁ := mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩
    have hy1 : G.y ∈ G.A₁.segOpen G.j₁ := mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩
    have hx2 : G.x ∈ G.A₂.segOpen G.i₂ := mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩
    have hy2 : G.y ∈ G.A₂.segOpen G.j₂ := mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩
    exact ⟨by by_contra h; exact Set.disjoint_left.mp (G.A₁.hdisj_seg G.i₁ G.j₁ h) hx1 (hxy ▸ hy1),
           by by_contra h; exact Set.disjoint_left.mp (G.A₂.hdisj_seg G.i₂ G.j₂ h) hx2 (hxy ▸ hy2)⟩
  · rintro ⟨h1, h2⟩
    have htr := G.A12_trans hne12 G.j₁ G.j₂ ⟨G.y,
      mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩,
      mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩⟩
    exact eq_of_mem_lines_cross2_ne htr ⟨G.t₁, h1 ▸ G.hx1⟩ ⟨G.s₁, G.hy1⟩ ⟨G.t₂, h2 ▸ G.hx2⟩ ⟨G.s₂, G.hy2⟩

private lemma le_i1_j1 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : G.i₁.1 ≤ G.j₁.1 := by
  have h := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1
    (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
  have : (G.i₁.1 : ℝ) < (G.j₁.1 : ℝ) + 1 := by linarith [G.ht10, G.hs11]
  have hnat : G.i₁.1 < G.j₁.1 + 1 := by exact_mod_cast this
  omega

private lemma le_j2_i2 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) : G.j₂.1 ≤ G.i₂.1 := by
  have h := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21
    (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
  have : (G.j₂.1 : ℝ) < (G.i₂.1 : ℝ) + 1 := by linarith [G.hs20, G.ht21]
  have hnat : G.j₂.1 < G.i₂.1 + 1 := by exact_mod_cast this
  omega

private lemma x_not_pts {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)) :
    G.x ≠ (D.arc e).pts j := fun h => by
  have := (G.hεpts e j).1; rw [← h, sub_self, norm_zero] at this; linarith [G.hε_pos]

private lemma y_not_pts {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)) :
    G.y ≠ (D.arc e).pts j := fun h => by
  have := (G.hεpts e j).2; rw [← h, sub_self, norm_zero] at this; linarith [G.hε_pos]

private lemma A1_pts_dist {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (j : Fin (G.A₁.k + 1)) :
    G.ε < ‖G.A₁.pts j - G.x‖ ∧ G.ε < ‖G.A₁.pts j - G.y‖ := by
  by_cases hb : G.A₁.isBend j
  · obtain ⟨j', _, heq⟩ := G.hσ1_bend j hb; rw [heq]; exact G.hεpts e₁ j'
  · dsimp only [PolyArc.isBend] at hb
    by_cases h0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, G.A₁.hstart]; exact G.hεV G.u
    · rw [show j = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := j.2; omega), G.A₁.hend]; exact G.hεV G.v₁

private lemma A2_pts_dist {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (j : Fin (G.A₂.k + 1)) :
    G.ε < ‖G.A₂.pts j - G.x‖ ∧ G.ε < ‖G.A₂.pts j - G.y‖ := by
  by_cases hb : G.A₂.isBend j
  · obtain ⟨j', _, heq⟩ := G.hσ2_bend j hb; rw [heq]; exact G.hεpts e₂ j'
  · dsimp only [PolyArc.isBend] at hb
    by_cases h0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, G.A₂.hstart]; exact G.hεV G.u
    · rw [show j = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := j.2; omega), G.A₂.hend]; exact G.hεV G.v₂

private lemma pref1_disj_A2 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (s1 : Fin G.A₁.k) (s2 : Fin G.A₂.k) (hs1 : s1.1 ≤ G.i₁.1) :
    Disjoint (if s1.1 = G.i₁.1 then openSegment ℝ (G.A₁.segStart G.i₁) G.ax else G.A₁.segOpen s1)
             (G.A₂.segOpen s2) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  by_cases heq : s1.1 = G.i₁.1
  · rw [ite_eq_left heq] at hz1
    obtain ⟨u_, hu0, hu1, hzu⟩ := mem_openSegment_iff_param.mp hz1
    have hpos : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
    have hlt1 : u_ * (G.t₁ - G.ε / G.d1x) < 1 := by nlinarith [div_pos G.hε_pos G.d1x_pos, G.ht11]
    have hmin := G.hmin1 G.i₁ s2 z (u_ * (G.t₁ - G.ε / G.d1x)) (mul_pos hu0 hpos) hlt1
      (by rw [hzu, G.ax_eq]; push_cast; ring) hz2
    have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
    nlinarith
  · rw [ite_eq_right heq] at hz1
    obtain ⟨u_, hu0, hu1, hzu⟩ := mem_openSegment_iff_param.mp hz1
    have hmin := G.hmin1 s1 s2 z u_ hu0 hu1 hzu hz2
    have hlt : (s1.1 : ℝ) + 1 ≤ (G.i₁.1 : ℝ) := by exact_mod_cast (show s1.1 + 1 ≤ G.i₁.1 by omega)
    linarith [G.ht10]

private lemma pref2_disj_A1 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (s2 : Fin G.A₂.k) (s1 : Fin G.A₁.k) (hs2 : s2.1 ≤ G.j₂.1) :
    Disjoint (if s2.1 = G.j₂.1 then openSegment ℝ (G.A₂.segStart G.j₂) G.ay else G.A₂.segOpen s2)
             (G.A₁.segOpen s1) := by
  rw [Set.disjoint_left]; intro z hz2 hz1
  by_cases heq : s2.1 = G.j₂.1
  · rw [ite_eq_left heq] at hz2
    obtain ⟨u_, hu0, hu1, hzu⟩ := mem_openSegment_iff_param.mp hz2
    have hpos : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
    have hlt1 : u_ * (G.s₂ - G.ε / G.d2y) < 1 := by nlinarith [div_pos G.hε_pos G.d2y_pos, G.hs21]
    have hmin := G.hmin2 s1 G.j₂ z (u_ * (G.s₂ - G.ε / G.d2y)) (mul_pos hu0 hpos) hlt1
      hz1 (by rw [hzu, G.ay_eq]; push_cast; ring)
    have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
    nlinarith
  · rw [ite_eq_right heq] at hz2
    obtain ⟨u_, hu0, hu1, hzu⟩ := mem_openSegment_iff_param.mp hz2
    have hmin := G.hmin2 s1 s2 z u_ hu0 hu1 hz1 hzu
    have hlt : (s2.1 : ℝ) + 1 ≤ (G.j₂.1 : ℝ) := by exact_mod_cast (show s2.1 + 1 ≤ G.j₂.1 by omega)
    linarith [G.hs20]

private lemma A1_not_A2_pts {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (r₁ : Fin (G.A₁.k + 1)) (r₂ : Fin (G.A₂.k + 1)) (hpos : 0 < r₁.1 ∨ 0 < r₂.1) :
    G.A₁.pts r₁ ≠ G.A₂.pts r₂ := by
  intro heq
  by_cases hb1 : G.A₁.isBend r₁
  · obtain ⟨j₁', hb1', h1⟩ := G.hσ1_bend r₁ hb1
    by_cases hb2 : G.A₂.isBend r₂
    · obtain ⟨j₂', hb2', h2⟩ := G.hσ2_bend r₂ hb2
      exact D.hbend_disj e₁ e₂ hne12 j₁' j₂' hb1' hb2' (h1.symm.trans (heq.trans h2))
    · dsimp only [PolyArc.isBend] at hb2
      have hV : G.A₂.pts r₂ ∈ V := by
        by_cases h0 : r₂.1 = 0
        · rw [show r₂ = ⟨0, by omega⟩ from Fin.ext h0, G.A₂.hstart]; exact G.u.2
        · rw [show r₂ = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := r₂.2; omega), G.A₂.hend]; exact G.v₂.2
      exact D.hvert_not_bend e₁ j₁' hb1' (h1 ▸ heq ▸ hV)
  · by_cases hb2 : G.A₂.isBend r₂
    · obtain ⟨j₂', hb2', h2⟩ := G.hσ2_bend r₂ hb2
      dsimp only [PolyArc.isBend] at hb1
      have hV : G.A₁.pts r₁ ∈ V := by
        by_cases h0 : r₁.1 = 0
        · rw [show r₁ = ⟨0, by omega⟩ from Fin.ext h0, G.A₁.hstart]; exact G.u.2
        · rw [show r₁ = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := r₁.2; omega), G.A₁.hend]; exact G.v₁.2
      exact D.hvert_not_bend e₂ j₂' hb2' (h2 ▸ heq.symm ▸ hV)
    · dsimp only [PolyArc.isBend] at hb1 hb2
      by_cases h10 : r₁.1 = 0 <;> by_cases h20 : r₂.1 = 0
      · omega
      · rw [show r₁ = ⟨0, by omega⟩ from Fin.ext h10, G.A₁.hstart,
          show r₂ = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := r₂.2; omega), G.A₂.hend] at heq
        exact G.A₂.a_ne_b heq
      · rw [show r₁ = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := r₁.2; omega), G.A₁.hend,
          show r₂ = ⟨0, by omega⟩ from Fin.ext h20, G.A₂.hstart] at heq
        exact G.A₁.a_ne_b heq.symm
      · rw [show r₁ = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := r₁.2; omega), G.A₁.hend,
          show r₂ = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := r₂.2; omega), G.A₂.hend] at heq
        exact G.hv12_ne (Subtype.ext heq)

private lemma A1_pt_not_A2_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (r₁ : Fin (G.A₁.k + 1)) (s₂ : Fin G.A₂.k) : G.A₁.pts r₁ ∉ G.A₂.segOpen s₂ := by
  intro hm; rw [G.hσ2_open s₂] at hm
  by_cases hb1 : G.A₁.isBend r₁
  · obtain ⟨j₁', hb1', h1⟩ := G.hσ1_bend r₁ hb1
    exact D.hbend_not_seg e₁ e₂ hne12 j₁' (G.σ₂ s₂) hb1' (h1 ▸ hm)
  · dsimp only [PolyArc.isBend] at hb1
    by_cases h0 : r₁.1 = 0
    · rw [show r₁ = ⟨0, by omega⟩ from Fin.ext h0, G.A₁.hstart] at hm; exact D.hvert_not_seg e₂ (G.σ₂ s₂) G.u hm
    · rw [show r₁ = ⟨G.A₁.k, by omega⟩ from Fin.ext (by dsimp; have := r₁.2; omega), G.A₁.hend] at hm; exact D.hvert_not_seg e₂ (G.σ₂ s₂) G.v₁ hm

private lemma A2_pt_not_A1_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (r₂ : Fin (G.A₂.k + 1)) (s₁ : Fin G.A₁.k) : G.A₂.pts r₂ ∉ G.A₁.segOpen s₁ := by
  intro hm; rw [G.hσ1_open s₁] at hm
  by_cases hb2 : G.A₂.isBend r₂
  · obtain ⟨j₂', hb2', h2⟩ := G.hσ2_bend r₂ hb2
    exact D.hbend_not_seg e₂ e₁ hne12.symm j₂' (G.σ₁ s₁) hb2' (h2 ▸ hm)
  · dsimp only [PolyArc.isBend] at hb2
    by_cases h0 : r₂.1 = 0
    · rw [show r₂ = ⟨0, by omega⟩ from Fin.ext h0, G.A₂.hstart] at hm; exact D.hvert_not_seg e₁ (G.σ₁ s₁) G.u hm
    · rw [show r₂ = ⟨G.A₂.k, by omega⟩ from Fin.ext (by dsimp; have := r₂.2; omega), G.A₂.hend] at hm; exact D.hvert_not_seg e₁ (G.σ₁ s₁) G.v₂ hm

/-- Generic helper: if `p ≠ w` satisfies `‖p - w‖ = ε`, both `p, w ∈ (D.arc e₀).segOpen s₀`,
and `w` avoids all arc vertices and all segments not containing `w` stay at distance `> ε` from `w`,
then `p` lies on NO other open segment of `D`. -/
private lemma bypass_pt_not_other_seg {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) {w p : ℂ} {ε : ℝ} (hε : 0 < ε) (hnorm : ‖p - w‖ = ε)
    (hnot_pts : ∀ (e : CanonEdge H) (j : Fin ((D.arc e).k + 1)), w ≠ (D.arc e).pts j)
    (hsegs : ∀ (e : CanonEdge H) (s : Fin (D.arc e).k), w ∉ (D.arc e).segClosed s → ∀ z ∈ (D.arc e).segClosed s, ε < ‖z - w‖)
    {e₀ : CanonEdge H} {s₀ : Fin (D.arc e₀).k}
    (hw0 : w ∈ (D.arc e₀).segOpen s₀) (hp0 : p ∈ (D.arc e₀).segOpen s₀)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₀, h ▸ s ≠ s₀) :
    p ∉ (D.arc e).segOpen s := by
  intro hm
  have hw_cl : w ∈ (D.arc e).segClosed s := by
    by_contra hnot; have := hsegs e s hnot p (openSegment_subset_segment ℝ _ _ hm); linarith
  have hw_open : w ∈ (D.arc e).segOpen s := D.seg_open_of_closed_not_pts hnot_pts hw_cl
  by_cases hee : e = e₀
  · subst hee
    exact Set.disjoint_left.mp ((D.arc e).hdisj_seg s s₀ (hne rfl)) hw_open hw0
  · have htr := D.hseg_transverse e₀ e (Ne.symm hee) s₀ s ⟨w, hw0, hw_open⟩
    obtain ⟨tp, _, _, htp⟩ := mem_openSegment_iff_param.mp hp0
    obtain ⟨tw, _, _, htw⟩ := mem_openSegment_iff_param.mp hw0
    obtain ⟨sp, _, _, hsp⟩ := mem_openSegment_iff_param.mp hm
    obtain ⟨sw, _, _, hsw⟩ := mem_openSegment_iff_param.mp hw_open
    have hpw := eq_of_mem_lines_cross2_ne htr ⟨tp, htp⟩ ⟨tw, htw⟩ ⟨sp, hsp⟩ ⟨sw, hsw⟩
    rw [hpw, sub_self, norm_zero] at hnorm; linarith

private lemma ax_not_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₁, h ▸ s ≠ G.σ₁ G.i₁) :
    G.ax ∉ (D.arc e).segOpen s :=
  bypass_pt_not_other_seg D G.hε_pos
    (by dsimp [ax]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one])
    G.x_not_pts (fun e s => (G.hεsegs e s).1)
    (by rw [← G.hσ1_open]; exact mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩)
    (by rw [← G.hσ1_open]; exact mem_openSegment_iff_param.mpr ⟨G.t₁ - G.ε / G.d1x,
      sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l), by linarith [div_pos G.hε_pos G.d1x_pos, G.ht11], G.ax_eq⟩)
    e s hne

private lemma bx_not_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₂, h ▸ s ≠ G.σ₂ G.i₂) :
    G.bx ∉ (D.arc e).segOpen s :=
  bypass_pt_not_other_seg D G.hε_pos
    (by dsimp [bx]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one])
    G.x_not_pts (fun e s => (G.hεsegs e s).1)
    (by rw [← G.hσ2_open]; exact mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩)
    (by rw [← G.hσ2_open]; exact mem_openSegment_iff_param.mpr ⟨G.t₂ + G.ε / G.d2x,
      by linarith [div_pos G.hε_pos G.d2x_pos, G.ht20], by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith, G.bx_eq⟩)
    e s hne

private lemma ay_not_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₂, h ▸ s ≠ G.σ₂ G.j₂) :
    G.ay ∉ (D.arc e).segOpen s :=
  bypass_pt_not_other_seg D G.hε_pos
    (by dsimp [ay]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one])
    G.y_not_pts (fun e s => (G.hεsegs e s).2)
    (by rw [← G.hσ2_open]; exact mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
    (by rw [← G.hσ2_open]; exact mem_openSegment_iff_param.mpr ⟨G.s₂ - G.ε / G.d2y,
      sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l), by linarith [div_pos G.hε_pos G.d2y_pos, G.hs21], G.ay_eq⟩)
    e s hne

private lemma by_not_seg {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂)
    (e : CanonEdge H) (s : Fin (D.arc e).k) (hne : ∀ h : e = e₁, h ▸ s ≠ G.σ₁ G.j₁) :
    G.by_ ∉ (D.arc e).segOpen s :=
  bypass_pt_not_other_seg D G.hε_pos
    (by dsimp [by_]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one])
    G.y_not_pts (fun e s => (G.hεsegs e s).2)
    (by rw [← G.hσ1_open]; exact mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩)
    (by rw [← G.hσ1_open]; exact mem_openSegment_iff_param.mpr ⟨G.s₁ + G.ε / G.d1y,
      by linarith [div_pos G.hε_pos G.d1y_pos, G.hs10], by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith, G.by_eq⟩)
    e s hne

private noncomputable def spliceA1 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    PolyArc (G.u : ℂ) (G.v₁ : ℂ) :=
  let hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  PolyArc.splice G.A₂ G.A₁ G.j₂ G.j₁ G.ay G.by_
    (G.s₂ - G.ε / G.d2y) (G.s₁ + G.ε / G.d1y)
    (sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)) (by linarith [div_pos G.hε_pos G.d2y_pos, G.hs21])
    (by linarith [div_pos G.hε_pos G.d1y_pos, G.hs10]) (by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith)
    G.ay_eq G.by_eq hgy.1
    (fun j _ h => by
      have := (G.A1_pts_dist j).2; rw [← h] at this; dsimp [ay] at this
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one] at this; linarith)
    (fun j _ h => by
      have := (G.A2_pts_dist j).2; rw [← h] at this; dsimp [by_] at this
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one] at this; linarith)
    (fun j2 j1 _ hj1 => (G.A1_not_A2_pts hne12 j1 j2 (Or.inl (by omega))).symm)
    (fun j2 s1 _ _ => G.A2_pt_not_A1_seg hne12 j2 s1)
    (fun j1 s2 _ _ => G.A1_pt_not_A2_seg hne12 j1 s2)
    (fun s1 _ hm => G.ay_not_seg e₁ (G.σ₁ s1) (fun h => (hne12 h).elim) (G.hσ1_open s1 ▸ hm))
    (fun s2 _ hm => G.by_not_seg e₂ (G.σ₂ s2) (fun h => (hne12.symm h).elim) (G.hσ2_open s2 ▸ hm))
    ⟨fun j2 _ hm => by linarith [(G.A2_pts_dist j2).2, hgy.2.2.2.2.2.1 _ (openSegment_subset_segment ℝ _ _ hm)],
     fun j1 _ hm => by linarith [(G.A1_pts_dist j1).2, hgy.2.2.2.2.2.1 _ (openSegment_subset_segment ℝ _ _ hm)]⟩
    ⟨fun s2 hs2 => Set.disjoint_left.mpr fun z hz1 hz2 => by
      have hy_not : G.y ∉ (D.arc e₂).segClosed (G.σ₂ s2) := fun hcl =>
        Set.disjoint_left.mp (G.A₂.hdisj_seg s2 G.j₂ (fun h => by have := congr_arg Fin.val h; omega))
          (by change G.y ∈ G.A₂.segOpen s2; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
          (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
      have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ s2) := G.hσ2_open s2 ▸ hz2
      have hgt := (G.hεsegs e₂ (G.σ₂ s2)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')
      linarith [hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)],
     Set.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hcr' : cross2 (G.by_ - G.ay) (G.ay - G.A₂.segStart G.j₂) ≠ 0 := by
        have hdir : G.ay - G.A₂.segStart G.j₂ = ((G.s₂ * G.d2y - G.ε : ℝ) : ℂ) * G.v₂y := by
          rw [G.ay_eq]; dsimp [v₂y, unitDir, d2y]
          have hdne : (‖G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2y_pos.ne'
          push_cast; field_simp; ring
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d2y]; linarith [G.hεs2l]) (neg_ne_zero.mpr hgy.2.2.2.2.2.2.2.2.1)
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨0, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨1, by push_cast; ring⟩
      rw [hzeq] at hz1; exact left_notMem_openSegment_of_ne hgy.1 hz1⟩
    ⟨fun s1 hs1 => Set.disjoint_left.mpr fun z hz1 hz2 => by
      have hy_not : G.y ∉ (D.arc e₁).segClosed (G.σ₁ s1) := fun hcl =>
        Set.disjoint_left.mp (G.A₁.hdisj_seg s1 G.j₁ (fun h => by have := congr_arg Fin.val h; omega))
          (by change G.y ∈ G.A₁.segOpen s1; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
          (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩)
      have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ s1) := G.hσ1_open s1 ▸ hz2
      have hgt := (G.hεsegs e₁ (G.σ₁ s1)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')
      linarith [hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)],
     Set.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hcr' : cross2 (G.by_ - G.ay) (G.A₁.segEnd G.j₁ - G.by_) ≠ 0 := by
        have hdir : G.A₁.segEnd G.j₁ - G.by_ = (((1 - G.s₁) * G.d1y - G.ε : ℝ) : ℂ) * G.v₁y := by
          rw [G.by_eq]; dsimp [v₁y, unitDir, d1y]
          have hdne : (‖G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1y_pos.ne'
          push_cast; field_simp; ring
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d1y]; linarith [G.hεs1r]) (neg_ne_zero.mpr hgy.2.2.2.2.2.2.2.1)
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨1, show G.by_ = G.ay + ((1 : ℝ) : ℂ) * (G.by_ - G.ay) by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨0, show G.by_ = G.by_ + ((0 : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.by_) by push_cast; ring⟩
      rw [hzeq] at hz1; exact right_notMem_openSegment_of_ne hgy.1 hz1⟩
    (fun s2 s1 hs2 _ => (G.pref2_disj_A1 s2 s1 hs2).mono_right (by
      split_ifs with heq
      · have hs1_eq : s1 = G.j₁ := Fin.ext heq; subst hs1_eq; intro z hz
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
        refine mem_openSegment_iff_param.mpr ⟨(G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)),
          by nlinarith [div_pos G.hε_pos G.d1y_pos, G.hs10, (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r],
          by nlinarith [div_pos G.hε_pos G.d1y_pos, G.hs10, (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r], ?_⟩
        rw [G.by_eq]; push_cast; ring
      · exact le_rfl))

private noncomputable def spliceA2 {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    PolyArc (G.u : ℂ) (G.v₂ : ℂ) :=
  let hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  PolyArc.splice G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx
    (G.t₁ - G.ε / G.d1x) (G.t₂ + G.ε / G.d2x)
    (sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)) (by linarith [div_pos G.hε_pos G.d1x_pos, G.ht11])
    (by linarith [div_pos G.hε_pos G.d2x_pos, G.ht20]) (by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith)
    G.ax_eq G.bx_eq hgx.2.1
    (fun j _ h => by
      have := (G.A2_pts_dist j).1; rw [← h] at this; dsimp [ax] at this
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one] at this; linarith)
    (fun j _ h => by
      have := (G.A1_pts_dist j).1; rw [← h] at this; dsimp [bx] at this
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one] at this; linarith)
    (fun j1 j2 _ hj2 => G.A1_not_A2_pts hne12 j1 j2 (Or.inr (by omega)))
    (fun j1 s2 _ _ => G.A1_pt_not_A2_seg hne12 j1 s2)
    (fun j2 s1 _ _ => G.A2_pt_not_A1_seg hne12 j2 s1)
    (fun s2 _ hm => G.ax_not_seg e₂ (G.σ₂ s2) (fun h => (hne12.symm h).elim) (G.hσ2_open s2 ▸ hm))
    (fun s1 _ hm => G.bx_not_seg e₁ (G.σ₁ s1) (fun h => (hne12 h).elim) (G.hσ1_open s1 ▸ hm))
    ⟨fun j1 _ hm => by linarith [(G.A1_pts_dist j1).1, hgx.2.2.2.2.2.2.1 _ (openSegment_subset_segment ℝ _ _ hm)],
     fun j2 _ hm => by linarith [(G.A2_pts_dist j2).1, hgx.2.2.2.2.2.2.1 _ (openSegment_subset_segment ℝ _ _ hm)]⟩
    ⟨fun s1 hs1 => Set.disjoint_left.mpr fun z hz1 hz2 => by
      have hx_not : G.x ∉ (D.arc e₁).segClosed (G.σ₁ s1) := fun hcl =>
        Set.disjoint_left.mp (G.A₁.hdisj_seg s1 G.i₁ (fun h => by have := congr_arg Fin.val h; omega))
          (by change G.x ∈ G.A₁.segOpen s1; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
          (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩)
      have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ s1) := G.hσ1_open s1 ▸ hz2
      have hgt := (G.hεsegs e₁ (G.σ₁ s1)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')
      linarith [hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)],
     Set.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hcr' : cross2 (G.bx - G.ax) (G.ax - G.A₁.segStart G.i₁) ≠ 0 := by
        have hdir : G.ax - G.A₁.segStart G.i₁ = ((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x := by
          rw [G.ax_eq]; dsimp [v₁x, unitDir, d1x]
          have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
          push_cast; field_simp; ring
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d1x]; linarith [G.hεt1l]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.2.1)
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨0, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨1, by push_cast; ring⟩
      rw [hzeq] at hz1; exact left_notMem_openSegment_of_ne hgx.2.1 hz1⟩
    ⟨fun s2 hs2 => Set.disjoint_left.mpr fun z hz1 hz2 => by
      have hx_not : G.x ∉ (D.arc e₂).segClosed (G.σ₂ s2) := fun hcl =>
        Set.disjoint_left.mp (G.A₂.hdisj_seg s2 G.i₂ (fun h => by have := congr_arg Fin.val h; omega))
          (by change G.x ∈ G.A₂.segOpen s2; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
          (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩)
      have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ s2) := G.hσ2_open s2 ▸ hz2
      have hgt := (G.hεsegs e₂ (G.σ₂ s2)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')
      linarith [hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)],
     Set.disjoint_left.mpr fun z hz1 hz2 => by
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hcr' : cross2 (G.bx - G.ax) (G.A₂.segEnd G.i₂ - G.bx) ≠ 0 := by
        have hdir : G.A₂.segEnd G.i₂ - G.bx = (((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x := by
          rw [G.bx_eq]; dsimp [v₂x, unitDir, d2x]
          have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
          push_cast; field_simp; ring
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d2x]; linarith [G.hεt2r]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.2.2)
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨1, show G.bx = G.ax + ((1 : ℝ) : ℂ) * (G.bx - G.ax) by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨0, show G.bx = G.bx + ((0 : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.bx) by push_cast; ring⟩
      rw [hzeq] at hz1; exact right_notMem_openSegment_of_ne hgx.2.1 hz1⟩
    (fun s1 s2 hs1 _ => (G.pref1_disj_A2 s1 s2 hs1).mono_right (by
      split_ifs with heq
      · have hs2_eq : s2 = G.i₂ := Fin.ext heq; subst hs2_eq; intro z hz
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
        refine mem_openSegment_iff_param.mpr ⟨(G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)),
          by nlinarith [div_pos G.hε_pos G.d2x_pos, G.ht20, (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r],
          by nlinarith [div_pos G.hε_pos G.d2x_pos, G.ht20, (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r], ?_⟩
        rw [G.bx_eq]; push_cast; ring
      · exact le_rfl))

private lemma spliceA1_seg_cases {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s : Fin (G.spliceA1 hne12).k) :
    (∃ hs : s.1 < G.j₂.1, (G.spliceA1 hne12).segOpen s = G.A₂.segOpen ⟨s.1, by have := G.j₂.2; omega⟩ ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s =
        (c : ℂ) * (G.A₂.segEnd ⟨s.1, by have := G.j₂.2; omega⟩ - G.A₂.segStart ⟨s.1, by have := G.j₂.2; omega⟩)) ∨
    (s.1 = G.j₂.1 ∧ (G.spliceA1 hne12).segOpen s = openSegment ℝ (G.A₂.segStart G.j₂) G.ay ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s =
        (c : ℂ) * (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂)) ∨
    (s.1 = G.j₂.1 + 1 ∧ (G.spliceA1 hne12).segOpen s = openSegment ℝ G.ay G.by_ ∧
      (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s = G.by_ - G.ay) ∨
    (s.1 = G.j₂.1 + 2 ∧ (G.spliceA1 hne12).segOpen s = openSegment ℝ G.by_ (G.A₁.segEnd G.j₁) ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s =
        (c : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁)) ∨
    (G.j₂.1 + 2 < s.1 ∧ ∃ (sQ : Fin G.A₁.k), G.j₁.1 < sQ.1 ∧ sQ.1 = G.j₁.1 + (s.1 - (G.j₂.1 + 2)) ∧
      (G.spliceA1 hne12).segOpen s = G.A₁.segOpen sQ ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA1 hne12).segEnd s - (G.spliceA1 hne12).segStart s =
        (c : ℂ) * (G.A₁.segEnd sQ - G.A₁.segStart sQ)) :=
  PolyArc.splicePts_seg_cases G.A₂ G.A₁ G.j₂ G.j₁ G.ay G.by_
    (sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l))
    (by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith) G.ay_eq G.by_eq s

private lemma spliceA2_seg_cases {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s : Fin (G.spliceA2 hne12).k) :
    (∃ hs : s.1 < G.i₁.1, (G.spliceA2 hne12).segOpen s = G.A₁.segOpen ⟨s.1, by have := G.i₁.2; omega⟩ ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s =
        (c : ℂ) * (G.A₁.segEnd ⟨s.1, by have := G.i₁.2; omega⟩ - G.A₁.segStart ⟨s.1, by have := G.i₁.2; omega⟩)) ∨
    (s.1 = G.i₁.1 ∧ (G.spliceA2 hne12).segOpen s = openSegment ℝ (G.A₁.segStart G.i₁) G.ax ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s =
        (c : ℂ) * (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁)) ∨
    (s.1 = G.i₁.1 + 1 ∧ (G.spliceA2 hne12).segOpen s = openSegment ℝ G.ax G.bx ∧
      (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s = G.bx - G.ax) ∨
    (s.1 = G.i₁.1 + 2 ∧ (G.spliceA2 hne12).segOpen s = openSegment ℝ G.bx (G.A₂.segEnd G.i₂) ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s =
        (c : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂)) ∨
    (G.i₁.1 + 2 < s.1 ∧ ∃ (sQ : Fin G.A₂.k), G.i₂.1 < sQ.1 ∧ sQ.1 = G.i₂.1 + (s.1 - (G.i₁.1 + 2)) ∧
      (G.spliceA2 hne12).segOpen s = G.A₂.segOpen sQ ∧
      ∃ c : ℝ, 0 < c ∧ (G.spliceA2 hne12).segEnd s - (G.spliceA2 hne12).segStart s =
        (c : ℂ) * (G.A₂.segEnd sQ - G.A₂.segStart sQ)) :=
  PolyArc.splicePts_seg_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx
    (sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l))
    (by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith) G.ax_eq G.bx_eq s

private lemma sub_ay {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    openSegment ℝ (G.A₂.segStart G.j₂) G.ay ⊆ G.A₂.segOpen G.j₂ := fun _ hz => by
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
  refine mem_openSegment_iff_param.mpr ⟨r * (G.s₂ - G.ε / G.d2y),
    mul_pos hr0 (sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)),
    by nlinarith [div_pos G.hε_pos G.d2y_pos, G.hs21], ?_⟩
  rw [G.ay_eq]; push_cast; ring

private lemma sub_by {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    openSegment ℝ G.by_ (G.A₁.segEnd G.j₁) ⊆ G.A₁.segOpen G.j₁ := fun _ hz => by
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
  refine mem_openSegment_iff_param.mpr ⟨(G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)),
    by nlinarith [div_pos G.hε_pos G.d1y_pos, G.hs10, (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r],
    by nlinarith [div_pos G.hε_pos G.d1y_pos, G.hs10, (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r], ?_⟩
  rw [G.by_eq]; push_cast; ring

private lemma sub_ax {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    openSegment ℝ (G.A₁.segStart G.i₁) G.ax ⊆ G.A₁.segOpen G.i₁ := fun _ hz => by
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
  refine mem_openSegment_iff_param.mpr ⟨r * (G.t₁ - G.ε / G.d1x),
    mul_pos hr0 (sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)),
    by nlinarith [div_pos G.hε_pos G.d1x_pos, G.ht11], ?_⟩
  rw [G.ax_eq]; push_cast; ring

private lemma sub_bx {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) :
    openSegment ℝ G.bx (G.A₂.segEnd G.i₂) ⊆ G.A₂.segOpen G.i₂ := fun _ hz => by
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz
  refine mem_openSegment_iff_param.mpr ⟨(G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)),
    by nlinarith [div_pos G.hε_pos G.d2x_pos, G.ht20, (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r],
    by nlinarith [div_pos G.hε_pos G.d2x_pos, G.ht20, (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r], ?_⟩
  rw [G.bx_eq]; push_cast; ring

private lemma four_bends_disj {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂) :
    G.ay ≠ G.ax ∧ G.ay ≠ G.bx ∧ G.by_ ≠ G.ax ∧ G.by_ ≠ G.bx := by
  by_cases hxy : G.x = G.y
  · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
    have hv1eq : G.v₁y = G.v₁x := by dsimp [v₁y, v₁x]; rw [h1]
    have hv2eq : G.v₂y = G.v₂x := by dsimp [v₂y, v₂x]; rw [h2]
    have hcr := G.cross_x hne12
    have hneq_v : G.v₁x ≠ G.v₂x := fun h => hcr (by rw [h, cross2_self])
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; dsimp [ay, ax] at h; rw [← hxy, hv2eq] at h
      exact hneq_v (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr G.hε_pos.ne') (by linear_combination -h)).symm
    · intro h; dsimp [ay, bx] at h; rw [← hxy, hv2eq] at h
      have h2v : ((2 * G.ε : ℝ) : ℂ) * G.v₂x = 0 := by push_cast; linear_combination -h
      have := (mul_eq_zero.mp h2v).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) G.hε_pos.ne'))
      have hn := G.norm_v₂x; rw [this, norm_zero] at hn; linarith
    · intro h; dsimp [by_, ax] at h; rw [← hxy, hv1eq] at h
      have h2v : ((2 * G.ε : ℝ) : ℂ) * G.v₁x = 0 := by push_cast; linear_combination h
      have := (mul_eq_zero.mp h2v).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) G.hε_pos.ne'))
      have hn := G.norm_v₁x; rw [this, norm_zero] at hn; linarith
    · intro h; dsimp [by_, bx] at h; rw [← hxy, hv1eq] at h
      exact hneq_v (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr G.hε_pos.ne') (by linear_combination h))
  · have hsep := G.hεxy hxy
    have htri : ∀ p q : ℂ, ‖p - G.y‖ ≤ G.ε → ‖q - G.x‖ ≤ G.ε → p ≠ q := fun p q hp hq heq => by
      have : ‖G.x - G.y‖ ≤ ‖p - G.y‖ + ‖q - G.x‖ := by
        rw [show G.x - G.y = (p - G.y) - (q - G.x) by rw [heq]; ring]; exact norm_sub_le _ _
      linarith [G.hε_pos]
    have hna : ‖G.ay - G.y‖ ≤ G.ε := by dsimp [ay]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one]
    have hnb : ‖G.by_ - G.y‖ ≤ G.ε := by dsimp [by_]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one]
    have hnc : ‖G.ax - G.x‖ ≤ G.ε := by dsimp [ax]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one]
    have hnd : ‖G.bx - G.x‖ ≤ G.ε := by dsimp [bx]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one]
    exact ⟨htri _ _ hna hnc, htri _ _ hna hnd, htri _ _ hnb hnc, htri _ _ hnb hnd⟩

private lemma trans_chordy {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (e₃ : CanonEdge H) (s₃ : Fin (D.arc e₃).k)
    (hne : ((D.arc e₃).segOpen s₃ ∩ openSegment ℝ G.ay G.by_).Nonempty) :
    G.y ∈ (D.arc e₃).segOpen s₃ ∧
    cross2 ((D.arc e₃).segEnd s₃ - (D.arc e₃).segStart s₃) (G.by_ - G.ay) ≠ 0 := by
  have hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  obtain ⟨z, hz3, hzc⟩ := hne
  have hy_cl : G.y ∈ (D.arc e₃).segClosed s₃ := by
    by_contra hnot
    linarith [(G.hεsegs e₃ s₃).2 hnot z (openSegment_subset_segment ℝ _ _ hz3),
      hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hzc)]
  have hy_open : G.y ∈ (D.arc e₃).segOpen s₃ := D.seg_open_of_closed_not_pts G.y_not_pts hy_cl
  refine ⟨hy_open, fun hcr0 => ?_⟩
  obtain ⟨tz, _, _, htz⟩ := mem_openSegment_iff_param.mp hz3
  obtain ⟨ty, _, _, hty⟩ := mem_openSegment_iff_param.mp hy_open
  have hzy : z - G.y = ((tz - ty : ℝ) : ℂ) * ((D.arc e₃).segEnd s₃ - (D.arc e₃).segStart s₃) := by
    rw [htz, hty]; push_cast; ring
  have h0 : cross2 (z - G.y) (G.by_ - G.ay) = 0 := by rw [hzy, cross2_smul_left, hcr0, mul_zero]
  dsimp only [by_, ay] at h0
  rw [hgy.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hzc)] at h0
  exact mul_ne_zero (pow_ne_zero 2 G.hε_pos.ne') (G.cross_y hne12) h0

private lemma trans_chordx {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (e₃ : CanonEdge H) (s₃ : Fin (D.arc e₃).k)
    (hne : ((D.arc e₃).segOpen s₃ ∩ openSegment ℝ G.ax G.bx).Nonempty) :
    G.x ∈ (D.arc e₃).segOpen s₃ ∧
    cross2 ((D.arc e₃).segEnd s₃ - (D.arc e₃).segStart s₃) (G.bx - G.ax) ≠ 0 := by
  have hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  obtain ⟨z, hz3, hzc⟩ := hne
  have hx_cl : G.x ∈ (D.arc e₃).segClosed s₃ := by
    by_contra hnot
    linarith [(G.hεsegs e₃ s₃).1 hnot z (openSegment_subset_segment ℝ _ _ hz3),
      hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hzc)]
  have hx_open : G.x ∈ (D.arc e₃).segOpen s₃ := D.seg_open_of_closed_not_pts G.x_not_pts hx_cl
  refine ⟨hx_open, fun hcr0 => ?_⟩
  obtain ⟨tz, _, _, htz⟩ := mem_openSegment_iff_param.mp hz3
  obtain ⟨tx, _, _, htx⟩ := mem_openSegment_iff_param.mp hx_open
  have hzx : z - G.x = ((tz - tx : ℝ) : ℂ) * ((D.arc e₃).segEnd s₃ - (D.arc e₃).segStart s₃) := by
    rw [htz, htx]; push_cast; ring
  have h0 : cross2 (z - G.x) (G.bx - G.ax) = 0 := by rw [hzx, cross2_smul_left, hcr0, mul_zero]
  dsimp only [bx, ax] at h0
  rw [hgx.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hzc)] at h0
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 G.hε_pos.ne') (G.cross_x hne12)) h0

private lemma chordy_disj_A2' {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s : Fin (G.spliceA2 hne12).k) :
    Disjoint (openSegment ℝ G.ay G.by_) ((G.spliceA2 hne12).segOpen s) := by
  have hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  have hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  have hseg := G.spliceA2_seg_cases hne12 s
  have hle1 := G.le_i1_j1; have hle2 := G.le_j2_i2
  rw [Set.disjoint_left]; intro z hz1 hz2
  have hzy : ‖z - G.y‖ ≤ G.ε := hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)
  rcases hseg with ⟨hlt, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨_, s2, hs2, _, hopen, _⟩
  · rw [hopen] at hz2
    have hy_not : G.y ∉ (D.arc e₁).segClosed (G.σ₁ ⟨s.1, by have := G.i₁.2; omega⟩) := fun hcl =>
      Set.disjoint_left.mp (G.A₁.hdisj_seg ⟨s.1, by have := G.i₁.2; omega⟩ G.j₁
        (fun h => by have := congr_arg Fin.val h; dsimp at this; omega))
        (by change G.y ∈ G.A₁.segOpen _; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
        (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩)
    have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ ⟨s.1, by have := G.i₁.2; omega⟩) := G.hσ1_open _ ▸ hz2
    linarith [(G.hεsegs e₁ (G.σ₁ ⟨s.1, by have := G.i₁.2; omega⟩)).2 hy_not z
      (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [hay', hby'] at hz1
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hdir : G.ax - G.A₁.segStart G.i₁ = ((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x := by
        rw [G.ax_eq]; dsimp [v₁x, unitDir, d1x]
        have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
        push_cast; field_simp; ring
      have hcr' : cross2 ((G.x + (G.ε : ℂ) * G.v₁x) - (G.x - (G.ε : ℂ) * G.v₂x)) (G.ax - G.A₁.segStart G.i₁) ≠ 0 := by
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d1x]; linarith [G.hεt1l]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.1)
      have hline_b : G.x + (G.ε : ℂ) * G.v₁x =
          G.A₁.segStart G.i₁ + (((G.t₁ * G.d1x + G.ε) / (G.t₁ * G.d1x - G.ε) : ℝ) : ℂ) * (G.ax - G.A₁.segStart G.i₁) := by
        have h2' : G.x + (G.ε : ℂ) * G.v₁x - G.A₁.segStart G.i₁ = ((G.t₁ * G.d1x + G.ε : ℝ) : ℂ) * G.v₁x := by
          rw [G.hx1]; dsimp [v₁x, unitDir, d1x]
          have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
          push_cast; field_simp; ring
        have hne_den : ((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [d1x]; linarith [G.hεt1l])
        rw [hdir, Complex.ofReal_div]
        have hmul : ((G.t₁ * G.d1x + G.ε : ℝ) : ℂ) / ((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) * (((G.t₁ * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x) =
            ((G.t₁ * G.d1x + G.ε : ℝ) : ℂ) * G.v₁x := by field_simp
        rw [hmul, ← h2']; ring
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨1, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨_, hline_b⟩
      rw [hzeq] at hz1; exact right_notMem_openSegment_of_ne hgx.1 hz1
    · by_cases hij : G.i₁ = G.j₁
      · have hmin := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
        have h1' : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
        have hne_t : G.t₁ ≠ G.s₁ := fun ht => hxy (by rw [G.hx1, G.hy1, hij, ht])
        have htlt : G.t₁ < G.s₁ := lt_of_le_of_ne (by linarith) hne_t
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz2
        have hzy_eq : (G.A₁.segStart G.i₁ + (r : ℂ) * (G.ax - G.A₁.segStart G.i₁)) - G.y =
            ((r * (G.t₁ - G.ε / G.d1x) - G.s₁ : ℝ) : ℂ) * (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁) := by
          rw [G.ax_eq, G.hy1, ← hij]; push_cast; ring
        have hpos1 : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
        have hpos2 : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
        have hnorm_zy : ‖(G.A₁.segStart G.i₁ + (r : ℂ) * (G.ax - G.A₁.segStart G.i₁)) - G.y‖ =
            (G.s₁ - r * (G.t₁ - G.ε / G.d1x)) * G.d1x := by
          rw [hzy_eq, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by nlinarith)]; dsimp [d1x]; ring
        have hxy_norm : ‖G.x - G.y‖ = (G.s₁ - G.t₁) * G.d1x := by
          have : G.x - G.y = ((G.t₁ - G.s₁ : ℝ) : ℂ) * (G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁) := by
            rw [G.hx1, G.hy1, ← hij]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith)]; dsimp [d1x]; ring
        have hinner : G.s₁ - G.t₁ + G.ε / G.d1x < G.s₁ - r * (G.t₁ - G.ε / G.d1x) := by nlinarith
        have hsc := mul_lt_mul_of_pos_right hinner G.d1x_pos
        have hmul : (G.ε / G.d1x) * G.d1x = G.ε := div_mul_cancel₀ _ G.d1x_pos.ne'
        have hpos_xy : 0 < (G.s₁ - G.t₁) * G.d1x := mul_pos (by linarith) G.d1x_pos
        linarith [show (G.s₁ - G.t₁ + G.ε / G.d1x) * G.d1x = (G.s₁ - G.t₁) * G.d1x + G.ε by linear_combination hmul]
      · have hy_not : G.y ∉ (D.arc e₁).segClosed (G.σ₁ G.i₁) := fun hcl =>
          Set.disjoint_left.mp (G.A₁.hdisj_seg G.i₁ G.j₁ hij)
            (by change G.y ∈ G.A₁.segOpen G.i₁; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
            (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩)
        have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ G.i₁) := G.hσ1_open _ ▸ G.sub_ax hz2
        linarith [(G.hεsegs e₁ (G.σ₁ G.i₁)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [hay', hby'] at hz1
      exact Set.disjoint_left.mp hgx.2.2.1 (openSegment_subset_segment ℝ _ _ hz1) (openSegment_subset_segment ℝ _ _ hz2)
    · have hzx : ‖z - G.x‖ ≤ G.ε := hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz2)
      have htri : ‖G.x - G.y‖ ≤ ‖z - G.y‖ + ‖z - G.x‖ := by
        rw [show G.x - G.y = (z - G.y) - (z - G.x) by ring]; exact norm_sub_le _ _
      linarith [G.hεxy hxy, G.hε_pos]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [hay', hby'] at hz1
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hdir : G.A₂.segEnd G.i₂ - G.bx = (((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x := by
        rw [G.bx_eq]; dsimp [v₂x, unitDir, d2x]
        have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
        push_cast; field_simp; ring
      have hcr' : cross2 ((G.x + (G.ε : ℂ) * G.v₁x) - (G.x - (G.ε : ℂ) * G.v₂x)) (G.A₂.segEnd G.i₂ - G.bx) ≠ 0 := by
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d2x]; linarith [G.hεt2r]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.1)
      have hline_a : G.x - (G.ε : ℂ) * G.v₂x =
          G.bx + (((-2 * G.ε) / ((1 - G.t₂) * G.d2x - G.ε) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.bx) := by
        have hne_den : (((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [d2x]; linarith [G.hεt2r])
        rw [hdir, Complex.ofReal_div]
        have hmul : ((-2 * G.ε : ℝ) : ℂ) / (((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) * ((((1 - G.t₂) * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x) =
            ((-2 * G.ε : ℝ) : ℂ) * G.v₂x := by field_simp
        rw [hmul]; dsimp [bx]; push_cast; ring
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨0, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨_, hline_a⟩
      rw [hzeq] at hz1; exact left_notMem_openSegment_of_ne hgx.1 hz1
    · by_cases hij : G.j₂ = G.i₂
      · have hmin := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
        have h1' : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hij]
        have hne_t : G.s₂ ≠ G.t₂ := fun ht => hxy (by rw [G.hx2, G.hy2, hij, ht])
        have hslt : G.s₂ < G.t₂ := lt_of_le_of_ne (by linarith) hne_t
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz2
        have hzy_eq : (G.bx + (r : ℂ) * (G.A₂.segEnd G.i₂ - G.bx)) - G.y =
            (((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) - G.s₂ : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) := by
          rw [G.bx_eq, G.hy2, hij]; push_cast; ring
        have hlt1 : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
        have hpos2 : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
        have hnorm_zy : ‖(G.bx + (r : ℂ) * (G.A₂.segEnd G.i₂ - G.bx)) - G.y‖ =
            ((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) - G.s₂) * G.d2x := by
          rw [hzy_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]; rfl
        have hxy_norm : ‖G.x - G.y‖ = (G.t₂ - G.s₂) * G.d2x := by
          have : G.x - G.y = ((G.t₂ - G.s₂ : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) := by
            rw [G.hx2, G.hy2, hij]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; rfl
        have hinner : G.t₂ - G.s₂ + G.ε / G.d2x < (G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) - G.s₂ := by nlinarith
        have hsc := mul_lt_mul_of_pos_right hinner G.d2x_pos
        have hmul : (G.ε / G.d2x) * G.d2x = G.ε := div_mul_cancel₀ _ G.d2x_pos.ne'
        have hpos_xy : 0 < (G.t₂ - G.s₂) * G.d2x := mul_pos (by linarith) G.d2x_pos
        linarith [show (G.t₂ - G.s₂ + G.ε / G.d2x) * G.d2x = (G.t₂ - G.s₂) * G.d2x + G.ε by linear_combination hmul]
      · have hy_not : G.y ∉ (D.arc e₂).segClosed (G.σ₂ G.i₂) := fun hcl =>
          Set.disjoint_left.mp (G.A₂.hdisj_seg G.i₂ G.j₂ (Ne.symm hij))
            (by change G.y ∈ G.A₂.segOpen G.i₂; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
            (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
        have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ G.i₂) := G.hσ2_open _ ▸ G.sub_bx hz2
        linarith [(G.hεsegs e₂ (G.σ₂ G.i₂)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    have hy_not : G.y ∉ (D.arc e₂).segClosed (G.σ₂ s2) := fun hcl =>
      Set.disjoint_left.mp (G.A₂.hdisj_seg s2 G.j₂ (fun h => by have := congr_arg Fin.val h; omega))
        (by change G.y ∈ G.A₂.segOpen s2; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.y_not_pts hcl)
        (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
    have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ s2) := G.hσ2_open _ ▸ hz2
    linarith [(G.hεsegs e₂ (G.σ₂ s2)).2 hy_not z (openSegment_subset_segment ℝ _ _ hz2')]

private lemma chordx_disj_A1' {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s : Fin (G.spliceA1 hne12).k) :
    Disjoint (openSegment ℝ G.ax G.bx) ((G.spliceA1 hne12).segOpen s) := by
  have hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  have hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  have hseg := G.spliceA1_seg_cases hne12 s
  have hle1 := G.le_i1_j1; have hle2 := G.le_j2_i2
  rw [Set.disjoint_left]; intro z hz1 hz2
  have hzx : ‖z - G.x‖ ≤ G.ε := hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz1)
  rcases hseg with ⟨hlt, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨heq, hopen, _⟩ | ⟨_, s1, hs1, _, hopen, _⟩
  · rw [hopen] at hz2
    have hx_not : G.x ∉ (D.arc e₂).segClosed (G.σ₂ ⟨s.1, by have := G.j₂.2; omega⟩) := fun hcl =>
      Set.disjoint_left.mp (G.A₂.hdisj_seg ⟨s.1, by have := G.j₂.2; omega⟩ G.i₂
        (fun h => by have := congr_arg Fin.val h; dsimp at this; omega))
        (by change G.x ∈ G.A₂.segOpen _; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
        (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩)
    have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ ⟨s.1, by have := G.j₂.2; omega⟩) := G.hσ2_open _ ▸ hz2
    linarith [(G.hεsegs e₂ (G.σ₂ ⟨s.1, by have := G.j₂.2; omega⟩)).1 hx_not z
      (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      rw [← h2, hay'] at hz2
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hdir : (G.x - (G.ε : ℂ) * G.v₂x) - G.A₂.segStart G.i₂ = ((G.t₂ * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x := by
        rw [G.hx2]; dsimp [v₂x, unitDir, d2x]
        have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
        push_cast; field_simp; ring
      have hcr' : cross2 (G.bx - G.ax) ((G.x - (G.ε : ℂ) * G.v₂x) - G.A₂.segStart G.i₂) ≠ 0 := by
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d2x]; linarith [G.hεt2l]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.2.2)
      have hline_b : G.bx = G.A₂.segStart G.i₂ + (((G.t₂ * G.d2x + G.ε) / (G.t₂ * G.d2x - G.ε) : ℝ) : ℂ) *
          ((G.x - (G.ε : ℂ) * G.v₂x) - G.A₂.segStart G.i₂) := by
        have h2' : G.bx - G.A₂.segStart G.i₂ = ((G.t₂ * G.d2x + G.ε : ℝ) : ℂ) * G.v₂x := by
          rw [G.bx_eq]; dsimp [v₂x, unitDir, d2x]
          have hdne : (‖G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d2x_pos.ne'
          push_cast; field_simp; ring
        have hne_den : ((G.t₂ * G.d2x - G.ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [d2x]; linarith [G.hεt2l])
        rw [hdir, Complex.ofReal_div]
        have hmul : ((G.t₂ * G.d2x + G.ε : ℝ) : ℂ) / ((G.t₂ * G.d2x - G.ε : ℝ) : ℂ) * (((G.t₂ * G.d2x - G.ε : ℝ) : ℂ) * G.v₂x) =
            ((G.t₂ * G.d2x + G.ε : ℝ) : ℂ) * G.v₂x := by field_simp
        rw [hmul, ← h2']; ring
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨1, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨_, hline_b⟩
      rw [hzeq] at hz1; exact right_notMem_openSegment_of_ne hgx.2.1 hz1
    · by_cases hij : G.j₂ = G.i₂
      · have hmin := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
        have h1' : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hij]
        have hne_t : G.s₂ ≠ G.t₂ := fun ht => hxy (by rw [G.hx2, G.hy2, hij, ht])
        have hslt : G.s₂ < G.t₂ := lt_of_le_of_ne (by linarith) hne_t
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz2
        have hzx_eq : (G.A₂.segStart G.j₂ + (r : ℂ) * (G.ay - G.A₂.segStart G.j₂)) - G.x =
            ((r * (G.s₂ - G.ε / G.d2y) - G.t₂ : ℝ) : ℂ) * (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂) := by
          rw [G.ay_eq, G.hx2, ← hij]; push_cast; ring
        have hpos1 : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
        have hpos2 : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
        have hnorm_zx : ‖(G.A₂.segStart G.j₂ + (r : ℂ) * (G.ay - G.A₂.segStart G.j₂)) - G.x‖ =
            (G.t₂ - r * (G.s₂ - G.ε / G.d2y)) * G.d2y := by
          rw [hzx_eq, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by nlinarith)]; dsimp [d2y]; ring
        have hxy_norm : ‖G.x - G.y‖ = (G.t₂ - G.s₂) * G.d2y := by
          have : G.x - G.y = ((G.t₂ - G.s₂ : ℝ) : ℂ) * (G.A₂.segEnd G.j₂ - G.A₂.segStart G.j₂) := by
            rw [G.hx2, G.hy2, ← hij]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; rfl
        have hinner : G.t₂ - G.s₂ + G.ε / G.d2y < G.t₂ - r * (G.s₂ - G.ε / G.d2y) := by nlinarith
        have hsc := mul_lt_mul_of_pos_right hinner G.d2y_pos
        have hmul : (G.ε / G.d2y) * G.d2y = G.ε := div_mul_cancel₀ _ G.d2y_pos.ne'
        have hpos_xy : 0 < (G.t₂ - G.s₂) * G.d2y := mul_pos (by linarith) G.d2y_pos
        linarith [show (G.t₂ - G.s₂ + G.ε / G.d2y) * G.d2y = (G.t₂ - G.s₂) * G.d2y + G.ε by linear_combination hmul]
      · have hx_not : G.x ∉ (D.arc e₂).segClosed (G.σ₂ G.j₂) := fun hcl =>
          Set.disjoint_left.mp (G.A₂.hdisj_seg G.j₂ G.i₂ hij)
            (by change G.x ∈ G.A₂.segOpen G.j₂; rw [G.hσ2_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
            (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩)
        have hz2' : z ∈ (D.arc e₂).segOpen (G.σ₂ G.j₂) := G.hσ2_open _ ▸ G.sub_ay hz2
        linarith [(G.hεsegs e₂ (G.σ₂ G.j₂)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [ay, v₂y, v₂x]; rw [← hxy, h2]
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [hay', hby'] at hz2
      exact Set.disjoint_left.mp hgx.2.2.1 (openSegment_subset_segment ℝ _ _ hz2) (openSegment_subset_segment ℝ _ _ hz1)
    · have hzy : ‖z - G.y‖ ≤ G.ε := hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ hz2)
      have htri : ‖G.x - G.y‖ ≤ ‖z - G.y‖ + ‖z - G.x‖ := by
        rw [show G.x - G.y = (z - G.y) - (z - G.x) by ring]; exact norm_sub_le _ _
      linarith [G.hεxy hxy, G.hε_pos]
  · rw [hopen] at hz2
    by_cases hxy : G.x = G.y
    · obtain ⟨h1, h2⟩ := (G.x_eq_y_iff hne12).mp hxy
      have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [by_, v₁y, v₁x]; rw [← hxy, h1]
      rw [← h1, hby'] at hz2
      obtain ⟨t, _, _, rfl⟩ := mem_openSegment_iff_param.mp hz1
      obtain ⟨r, _, _, hz2'⟩ := mem_openSegment_iff_param.mp hz2
      have hdir : G.A₁.segEnd G.i₁ - (G.x + (G.ε : ℂ) * G.v₁x) = (((1 - G.t₁) * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x := by
        rw [G.hx1]; dsimp [v₁x, unitDir, d1x]
        have hdne : (‖G.A₁.segEnd G.i₁ - G.A₁.segStart G.i₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.d1x_pos.ne'
        push_cast; field_simp; ring
      have hcr' : cross2 (G.bx - G.ax) (G.A₁.segEnd G.i₁ - (G.x + (G.ε : ℂ) * G.v₁x)) ≠ 0 := by
        rw [hdir, cross2_smul_right, cross2_antisymm]
        exact mul_ne_zero (by dsimp [d1x]; linarith [G.hεt1r]) (neg_ne_zero.mpr hgx.2.2.2.2.2.2.2.2.2.1)
      have hline_a : G.ax = (G.x + (G.ε : ℂ) * G.v₁x) +
          (((-2 * G.ε) / ((1 - G.t₁) * G.d1x - G.ε) : ℝ) : ℂ) * (G.A₁.segEnd G.i₁ - (G.x + (G.ε : ℂ) * G.v₁x)) := by
        have hne_den : (((1 - G.t₁) * G.d1x - G.ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [d1x]; linarith [G.hεt1r])
        rw [hdir, Complex.ofReal_div]
        have hmul : ((-2 * G.ε : ℝ) : ℂ) / (((1 - G.t₁) * G.d1x - G.ε : ℝ) : ℂ) * ((((1 - G.t₁) * G.d1x - G.ε : ℝ) : ℂ) * G.v₁x) =
            ((-2 * G.ε : ℝ) : ℂ) * G.v₁x := by field_simp
        rw [hmul]; dsimp [ax]; push_cast; ring
      have hzeq := eq_of_mem_lines_cross2_ne hcr' ⟨t, rfl⟩ ⟨0, by push_cast; ring⟩ ⟨r, hz2'⟩ ⟨_, hline_a⟩
      rw [hzeq] at hz1; exact left_notMem_openSegment_of_ne hgx.2.1 hz1
    · by_cases hij : G.i₁ = G.j₁
      · have hmin := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
        have h1' : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
        have hne_t : G.t₁ ≠ G.s₁ := fun ht => hxy (by rw [G.hx1, G.hy1, hij, ht])
        have htlt : G.t₁ < G.s₁ := lt_of_le_of_ne (by linarith) hne_t
        obtain ⟨r, hr0, hr1, rfl⟩ := mem_openSegment_iff_param.mp hz2
        have hzx_eq : (G.by_ + (r : ℂ) * (G.A₁.segEnd G.j₁ - G.by_)) - G.x =
            (((G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) - G.t₁ : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) := by
          rw [G.by_eq, G.hx1, hij]; push_cast; ring
        have hlt1 : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
        have hpos2 : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
        have hnorm_zx : ‖(G.by_ + (r : ℂ) * (G.A₁.segEnd G.j₁ - G.by_)) - G.x‖ =
            ((G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) - G.t₁) * G.d1y := by
          rw [hzx_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]; rfl
        have hxy_norm : ‖G.x - G.y‖ = (G.s₁ - G.t₁) * G.d1y := by
          have : G.x - G.y = ((G.t₁ - G.s₁ : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) := by
            rw [G.hx1, G.hy1, hij]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith)]; dsimp [d1y]; ring
        have hinner : G.s₁ - G.t₁ + G.ε / G.d1y < (G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) - G.t₁ := by nlinarith
        have hsc := mul_lt_mul_of_pos_right hinner G.d1y_pos
        have hmul : (G.ε / G.d1y) * G.d1y = G.ε := div_mul_cancel₀ _ G.d1y_pos.ne'
        have hpos_xy : 0 < (G.s₁ - G.t₁) * G.d1y := mul_pos (by linarith) G.d1y_pos
        linarith [show (G.s₁ - G.t₁ + G.ε / G.d1y) * G.d1y = (G.s₁ - G.t₁) * G.d1y + G.ε by linear_combination hmul]
      · have hx_not : G.x ∉ (D.arc e₁).segClosed (G.σ₁ G.j₁) := fun hcl =>
          Set.disjoint_left.mp (G.A₁.hdisj_seg G.j₁ G.i₁ (Ne.symm hij))
            (by change G.x ∈ G.A₁.segOpen G.j₁; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
            (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩)
        have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ G.j₁) := G.hσ1_open _ ▸ G.sub_by hz2
        linarith [(G.hεsegs e₁ (G.σ₁ G.j₁)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')]
  · rw [hopen] at hz2
    have hx_not : G.x ∉ (D.arc e₁).segClosed (G.σ₁ s1) := fun hcl =>
      Set.disjoint_left.mp (G.A₁.hdisj_seg s1 G.i₁ (fun h => by have := congr_arg Fin.val h; omega))
        (by change G.x ∈ G.A₁.segOpen s1; rw [G.hσ1_open]; exact D.seg_open_of_closed_not_pts G.x_not_pts hcl)
        (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩)
    have hz2' : z ∈ (D.arc e₁).segOpen (G.σ₁ s1) := G.hσ1_open _ ▸ hz2
    linarith [(G.hεsegs e₁ (G.σ₁ s1)).1 hx_not z (openSegment_subset_segment ℝ _ _ hz2')]

private lemma mutual_cross_suffix {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (s₁' : Fin (G.spliceA1 hne12).k) (s₂' : Fin (G.spliceA2 hne12).k)
    (hne_int : ((G.spliceA1 hne12).segOpen s₁' ∩ (G.spliceA2 hne12).segOpen s₂').Nonempty) :
    G.j₂.1 + 2 ≤ s₁'.1 ∧ G.i₁.1 + 2 ≤ s₂'.1 ∧
    ∃ (r₁ : Fin G.A₁.k) (r₂ : Fin G.A₂.k),
      r₁.1 = G.j₁.1 + (s₁'.1 - (G.j₂.1 + 2)) ∧
      r₂.1 = G.i₂.1 + (s₂'.1 - (G.i₁.1 + 2)) ∧
      (G.A₁.segOpen r₁ ∩ G.A₂.segOpen r₂).Nonempty ∧ (r₁, r₂) ≠ (G.i₁, G.i₂) ∧
      cross2 ((G.spliceA1 hne12).segEnd s₁' - (G.spliceA1 hne12).segStart s₁')
             ((G.spliceA2 hne12).segEnd s₂' - (G.spliceA2 hne12).segStart s₂') ≠ 0 := by
  have hseg1 := G.spliceA1_seg_cases hne12 s₁'
  have hseg2 := G.spliceA2_seg_cases hne12 s₂'
  obtain ⟨z, hz1, hz2⟩ := hne_int
  have hle1 := G.le_i1_j1; have hle2 := G.le_j2_i2
  have hnot_c1 : s₁'.1 ≠ G.j₂.1 + 1 := fun h => by
    rcases hseg1 with ⟨h', _, _⟩ | ⟨h', _, _⟩ | ⟨_, hopen, _⟩ | ⟨h', _, _⟩ | ⟨h', _, _⟩
    · omega
    · omega
    · exact Set.disjoint_left.mp (G.chordy_disj_A2' hne12 s₂') (hopen ▸ hz1) hz2
    · omega
    · omega
  have hnot_c2 : s₂'.1 ≠ G.i₁.1 + 1 := fun h => by
    rcases hseg2 with ⟨h', _, _⟩ | ⟨h', _, _⟩ | ⟨_, hopen, _⟩ | ⟨h', _, _⟩ | ⟨h', _, _⟩
    · omega
    · omega
    · exact Set.disjoint_left.mp (G.chordx_disj_A1' hne12 s₁') (hopen ▸ hz2) hz1
    · omega
    · omega
  have hge1 : G.j₂.1 + 2 ≤ s₁'.1 := by
    by_contra hlt; push Not at hlt
    have hle : s₁'.1 ≤ G.j₂.1 := by omega
    have h1_in : z ∈ (if s₁'.1 = G.j₂.1 then openSegment ℝ (G.A₂.segStart G.j₂) G.ay else G.A₂.segOpen ⟨s₁'.1, by have := G.j₂.2; omega⟩) := by
      rcases hseg1 with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
      · rw [ite_eq_right (by omega)]; exact hopen ▸ hz1
      · rw [ite_eq_left he]; exact hopen ▸ hz1
      · omega
      · omega
      · omega
    have h1_full : z ∈ G.A₂.segOpen ⟨s₁'.1, by have := G.j₂.2; omega⟩ := by
      split_ifs at h1_in with h1e
      · rw [show (⟨s₁'.1, by have := G.j₂.2; omega⟩ : Fin G.A₂.k) = G.j₂ from Fin.ext h1e]; exact G.sub_ay h1_in
      · exact h1_in
    rcases hseg2 with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, _, _⟩ | ⟨he, hopen, _⟩ | ⟨_, s2, hs2, _, hopen, _⟩
    · exact Set.disjoint_left.mp (G.pref2_disj_A1 ⟨s₁'.1, by have := G.j₂.2; omega⟩ ⟨s₂'.1, by have := G.i₁.2; omega⟩ hle) h1_in (hopen ▸ hz2)
    · exact Set.disjoint_left.mp (G.pref2_disj_A1 ⟨s₁'.1, by have := G.j₂.2; omega⟩ G.i₁ hle) h1_in (G.sub_ax (hopen ▸ hz2))
    · exact hnot_c2 he
    · by_cases hsame : s₁'.1 = G.i₂.1
      · have heq_j2 : G.j₂ = G.i₂ := Fin.ext (by omega)
        rw [ite_eq_left (by omega : s₁'.1 = G.j₂.1)] at h1_in
        obtain ⟨r1, hr10, hr11, hz1'⟩ := mem_openSegment_iff_param.mp h1_in
        obtain ⟨r2, hr20, hr21, hz2'⟩ := mem_openSegment_iff_param.mp (hopen ▸ hz2)
        have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
          (show z = G.A₂.segStart G.i₂ + ((r1 * (G.s₂ - G.ε / G.d2y) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
            rw [hz1', G.ay_eq, ← heq_j2]; push_cast; ring)
          (show z = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r2 * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
            rw [hz2', G.bx_eq]; push_cast; ring)
        have hst : G.s₂ ≤ G.t₂ := by
          have hm := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
          have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [heq_j2]
          linarith
        have : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
        have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
        have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
        have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
        nlinarith
      · exact Set.disjoint_left.mp (G.A₂.hdisj_seg ⟨s₁'.1, by have := G.j₂.2; omega⟩ G.i₂ (fun h => hsame (congr_arg Fin.val h))) h1_full (G.sub_bx (hopen ▸ hz2))
    · exact Set.disjoint_left.mp (G.A₂.hdisj_seg ⟨s₁'.1, by have := G.j₂.2; omega⟩ s2 (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)) h1_full (show z ∈ G.A₂.segOpen s2 from hopen ▸ hz2)
  have hge2 : G.i₁.1 + 2 ≤ s₂'.1 := by
    by_contra hlt; push Not at hlt
    have hle : s₂'.1 ≤ G.i₁.1 := by omega
    have h2_in : z ∈ (if s₂'.1 = G.i₁.1 then openSegment ℝ (G.A₁.segStart G.i₁) G.ax else G.A₁.segOpen ⟨s₂'.1, by have := G.i₁.2; omega⟩) := by
      rcases hseg2 with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
      · rw [ite_eq_right (by omega)]; exact hopen ▸ hz2
      · rw [ite_eq_left he]; exact hopen ▸ hz2
      · omega
      · omega
      · omega
    have h2_full : z ∈ G.A₁.segOpen ⟨s₂'.1, by have := G.i₁.2; omega⟩ := by
      split_ifs at h2_in with h2e
      · rw [show (⟨s₂'.1, by have := G.i₁.2; omega⟩ : Fin G.A₁.k) = G.i₁ from Fin.ext h2e]; exact G.sub_ax h2_in
      · exact h2_in
    rcases hseg1 with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, hopen, _⟩ | ⟨_, s1, hs1, _, hopen, _⟩
    · omega
    · omega
    · omega
    · by_cases hsame : s₂'.1 = G.j₁.1
      · have heq_i1 : G.i₁ = G.j₁ := Fin.ext (by omega)
        rw [ite_eq_left (by omega : s₂'.1 = G.i₁.1)] at h2_in
        obtain ⟨r1, hr10, hr11, hz1'⟩ := mem_openSegment_iff_param.mp (hopen ▸ hz1)
        obtain ⟨r2, hr20, hr21, hz2'⟩ := mem_openSegment_iff_param.mp h2_in
        have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁)
          (show z = G.A₁.segStart G.j₁ + (((G.s₁ + G.ε / G.d1y) + r1 * (1 - (G.s₁ + G.ε / G.d1y)) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
            rw [hz1', G.by_eq]; push_cast; ring)
          (show z = G.A₁.segStart G.j₁ + ((r2 * (G.t₁ - G.ε / G.d1x) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
            rw [hz2', G.ax_eq, heq_i1]; push_cast; ring)
        have hts : G.t₁ ≤ G.s₁ := by
          have hm := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
          have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [heq_i1]
          linarith
        have : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
        have : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
        have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
        have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
        nlinarith
      · exact Set.disjoint_left.mp (G.A₁.hdisj_seg ⟨s₂'.1, by have := G.i₁.2; omega⟩ G.j₁ (fun h => hsame (congr_arg Fin.val h))) h2_full (G.sub_by (hopen ▸ hz1))
    · exact Set.disjoint_left.mp (G.A₁.hdisj_seg ⟨s₂'.1, by have := G.i₁.2; omega⟩ s1 (fun h => by have := congr_arg Fin.val h; dsimp at this; omega)) h2_full (show z ∈ G.A₁.segOpen s1 from hopen ▸ hz1)
  refine ⟨hge1, hge2, ?_⟩
  rcases hseg1 with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨h41, hopen1, c1, hc1, hdir1⟩ | ⟨h51, r₁, hr1, hr1eq, hopen1, c1, hc1, hdir1⟩
  · omega
  · omega
  · omega
  · rcases hseg2 with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨h42, hopen2, c2, hc2, hdir2⟩ | ⟨h52, r₂, hr2, hr2eq, hopen2, c2, hc2, hdir2⟩
    · omega
    · omega
    · omega
    · have hne12' : (G.A₁.segOpen G.j₁ ∩ G.A₂.segOpen G.i₂).Nonempty := ⟨z, G.sub_by (hopen1 ▸ hz1), G.sub_bx (hopen2 ▸ hz2)⟩
      have hne_p0 : (G.j₁, G.i₂) ≠ (G.i₁, G.i₂) := fun h => by
        have h1 : G.j₁ = G.i₁ := congr_arg Prod.fst h
        have htr := G.A12_trans hne12 G.i₁ G.i₂ ⟨z, h1 ▸ G.sub_by (hopen1 ▸ hz1), G.sub_bx (hopen2 ▸ hz2)⟩
        obtain ⟨tz1, _, _, htz1⟩ := mem_openSegment_iff_param.mp (h1 ▸ G.sub_by (hopen1 ▸ hz1))
        obtain ⟨tz2, _, _, htz2⟩ := mem_openSegment_iff_param.mp (G.sub_bx (hopen2 ▸ hz2))
        have hzeq := eq_of_mem_lines_cross2_ne htr ⟨tz1, htz1⟩ ⟨G.t₁, G.hx1⟩ ⟨tz2, htz2⟩ ⟨G.t₂, G.hx2⟩
        obtain ⟨r, hr0, hr1, hzr⟩ := mem_openSegment_iff_param.mp (hopen2 ▸ hz2)
        have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
          (show z = G.A₂.segStart G.i₂ + (G.t₂ : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by rw [hzeq]; exact G.hx2)
          (show z = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
            rw [hzr, G.bx_eq]; push_cast; ring)
        have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
        have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
        nlinarith
      refine ⟨G.j₁, G.i₂, by omega, by omega, hne12', hne_p0, ?_⟩
      rw [hdir1, hdir2, cross2_smul_left, cross2_smul_right]
      exact mul_ne_zero hc1.ne' (mul_ne_zero hc2.ne' (G.A12_trans hne12 G.j₁ G.i₂ hne12'))
    · have hne12' : (G.A₁.segOpen G.j₁ ∩ G.A₂.segOpen r₂).Nonempty := ⟨z, G.sub_by (hopen1 ▸ hz1), hopen2 ▸ hz2⟩
      refine ⟨G.j₁, r₂, by omega, hr2eq, hne12', fun h => by have := congr_arg Fin.val (Prod.mk.inj h).2; omega, ?_⟩
      rw [hdir1, hdir2, cross2_smul_left, cross2_smul_right]
      exact mul_ne_zero hc1.ne' (mul_ne_zero hc2.ne' (G.A12_trans hne12 G.j₁ r₂ hne12'))
  · rcases hseg2 with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨h42, hopen2, c2, hc2, hdir2⟩ | ⟨h52, r₂, hr2, hr2eq, hopen2, c2, hc2, hdir2⟩
    · omega
    · omega
    · omega
    · have hne12' : (G.A₁.segOpen r₁ ∩ G.A₂.segOpen G.i₂).Nonempty := ⟨z, hopen1 ▸ hz1, G.sub_bx (hopen2 ▸ hz2)⟩
      refine ⟨r₁, G.i₂, hr1eq, by omega, hne12', fun h => by have := congr_arg Fin.val (Prod.mk.inj h).1; omega, ?_⟩
      rw [hdir1, hdir2, cross2_smul_left, cross2_smul_right]
      exact mul_ne_zero hc1.ne' (mul_ne_zero hc2.ne' (G.A12_trans hne12 r₁ G.i₂ hne12'))
    · have hne12' : (G.A₁.segOpen r₁ ∩ G.A₂.segOpen r₂).Nonempty := ⟨z, hopen1 ▸ hz1, hopen2 ▸ hz2⟩
      refine ⟨r₁, r₂, hr1eq, hr2eq, hne12', fun h => by have := congr_arg Fin.val (Prod.mk.inj h).1; omega, ?_⟩
      rw [hdir1, hdir2, cross2_smul_left, cross2_smul_right]
      exact mul_ne_zero hc1.ne' (mul_ne_zero hc2.ne' (G.A12_trans hne12 r₁ r₂ hne12'))

private lemma third_edge_seg_le {V : Finset ℂ} {H : SimpleGraph V} {D : GoodDrawing V H}
    {e₁ e₂ : CanonEdge H} (G : AdjCrossData D e₁ e₂) (hne12 : e₁ ≠ e₂)
    (e₃ : CanonEdge H) (h31 : e₃ ≠ e₁) (h32 : e₃ ≠ e₂) (s₃ : Fin (D.arc e₃).k) :
    ((Finset.univ : Finset (Fin (G.spliceA1 hne12).k)).filter fun s =>
      ((D.arc e₃).segOpen s₃ ∩ (G.spliceA1 hne12).segOpen s).Nonempty).card +
    ((Finset.univ : Finset (Fin (G.spliceA2 hne12).k)).filter fun s =>
      ((D.arc e₃).segOpen s₃ ∩ (G.spliceA2 hne12).segOpen s).Nonempty).card ≤
    ((Finset.univ : Finset (Fin G.A₁.k)).filter fun s =>
      ((D.arc e₃).segOpen s₃ ∩ G.A₁.segOpen s).Nonempty).card +
    ((Finset.univ : Finset (Fin G.A₂.k)).filter fun s =>
      ((D.arc e₃).segOpen s₃ ∩ G.A₂.segOpen s).Nonempty).card := by
  let A₁' := G.spliceA1 hne12
  let A₂' := G.spliceA2 hne12
  let S1' := (Finset.univ : Finset (Fin A₁'.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen s).Nonempty
  let S2' := (Finset.univ : Finset (Fin A₂'.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen s).Nonempty
  let S1 := (Finset.univ : Finset (Fin G.A₁.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ G.A₁.segOpen s).Nonempty
  let S2 := (Finset.univ : Finset (Fin G.A₂.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ G.A₂.segOpen s).Nonempty
  change S1'.card + S2'.card ≤ S1.card + S2.card
  rw [← Finset.card_disjSum, ← Finset.card_disjSum]
  have hle1 := G.le_i1_j1; have hle2 := G.le_j2_i2
  have hseg1 : ∀ s : Fin A₁'.k, _ := fun s => G.spliceA1_seg_cases hne12 s
  have hseg2 : ∀ s : Fin A₂'.k, _ := fun s => G.spliceA2_seg_cases hne12 s
  let fMap : Fin A₁'.k ⊕ Fin A₂'.k → Fin G.A₁.k ⊕ Fin G.A₂.k := fun x_ =>
    match x_ with
    | Sum.inl s =>
      if h1 : s.1 ≤ G.j₂.1 then Sum.inr ⟨s.1, by have := G.j₂.2; omega⟩
      else if s.1 = G.j₂.1 + 1 then Sum.inl G.j₁
      else Sum.inl ⟨G.j₁.1 + (s.1 - (G.j₂.1 + 2)), by have := s.2; change s.1 < G.j₂.1 + 2 + (G.A₁.k - G.j₁.1) at this; omega⟩
    | Sum.inr s =>
      if h1 : s.1 ≤ G.i₁.1 then Sum.inl ⟨s.1, by have := G.i₁.2; omega⟩
      else if s.1 = G.i₁.1 + 1 then Sum.inr G.i₂
      else Sum.inr ⟨G.i₂.1 + (s.1 - (G.i₁.1 + 2)), by have := s.2; change s.1 < G.i₁.1 + 2 + (G.A₂.k - G.i₂.1) at this; omega⟩
  have huniq_A1 : ∀ (r : Fin G.A₁.k) (z₁ z₂ : ℂ),
      z₁ ∈ (D.arc e₃).segOpen s₃ → z₁ ∈ G.A₁.segOpen r →
      z₂ ∈ (D.arc e₃).segOpen s₃ → z₂ ∈ G.A₁.segOpen r → z₁ = z₂ := by
    intro r z₁ z₂ h1a h1b h2a h2b
    have htr := D.hseg_transverse e₃ e₁ h31 s₃ (G.σ₁ r) ⟨z₁, h1a, G.hσ1_open r ▸ h1b⟩
    obtain ⟨t1, _, _, ht1⟩ := mem_openSegment_iff_param.mp h1a
    obtain ⟨t2, _, _, ht2⟩ := mem_openSegment_iff_param.mp h2a
    obtain ⟨u1, _, _, hu1⟩ := mem_openSegment_iff_param.mp (G.hσ1_open r ▸ h1b)
    obtain ⟨u2, _, _, hu2⟩ := mem_openSegment_iff_param.mp (G.hσ1_open r ▸ h2b)
    exact eq_of_mem_lines_cross2_ne htr ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨u1, hu1⟩ ⟨u2, hu2⟩
  have huniq_A2 : ∀ (r : Fin G.A₂.k) (z₁ z₂ : ℂ),
      z₁ ∈ (D.arc e₃).segOpen s₃ → z₁ ∈ G.A₂.segOpen r →
      z₂ ∈ (D.arc e₃).segOpen s₃ → z₂ ∈ G.A₂.segOpen r → z₁ = z₂ := by
    intro r z₁ z₂ h1a h1b h2a h2b
    have htr := D.hseg_transverse e₃ e₂ h32 s₃ (G.σ₂ r) ⟨z₁, h1a, G.hσ2_open r ▸ h1b⟩
    obtain ⟨t1, _, _, ht1⟩ := mem_openSegment_iff_param.mp h1a
    obtain ⟨t2, _, _, ht2⟩ := mem_openSegment_iff_param.mp h2a
    obtain ⟨u1, _, _, hu1⟩ := mem_openSegment_iff_param.mp (G.hσ2_open r ▸ h1b)
    obtain ⟨u2, _, _, hu2⟩ := mem_openSegment_iff_param.mp (G.hσ2_open r ▸ h2b)
    exact eq_of_mem_lines_cross2_ne htr ⟨t1, ht1⟩ ⟨t2, ht2⟩ ⟨u1, hu1⟩ ⟨u2, hu2⟩
  have hdisj_ax_by : G.i₁ = G.j₁ → Disjoint (openSegment ℝ (G.A₁.segStart G.i₁) G.ax) (openSegment ℝ G.by_ (G.A₁.segEnd G.j₁)) := by
    intro hij; rw [Set.disjoint_left]; intro z hz1 hz2
    obtain ⟨r1, hr10, hr11, hz1'⟩ := mem_openSegment_iff_param.mp hz1
    obtain ⟨r2, hr20, hr21, hz2'⟩ := mem_openSegment_iff_param.mp hz2
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁)
      (show z = G.A₁.segStart G.j₁ + ((r1 * (G.t₁ - G.ε / G.d1x) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
        rw [hz1', G.ax_eq, hij]; push_cast; ring)
      (show z = G.A₁.segStart G.j₁ + (((G.s₁ + G.ε / G.d1y) + r2 * (1 - (G.s₁ + G.ε / G.d1y)) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
        rw [hz2', G.by_eq]; push_cast; ring)
    have hts : G.t₁ ≤ G.s₁ := by
      have hm := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
      have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
      linarith
    have : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
    have : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
    have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
    have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
    nlinarith
  have hdisj_ay_bx : G.j₂ = G.i₂ → Disjoint (openSegment ℝ (G.A₂.segStart G.j₂) G.ay) (openSegment ℝ G.bx (G.A₂.segEnd G.i₂)) := by
    intro hji; rw [Set.disjoint_left]; intro z hz1 hz2
    obtain ⟨r1, hr10, hr11, hz1'⟩ := mem_openSegment_iff_param.mp hz1
    obtain ⟨r2, hr20, hr21, hz2'⟩ := mem_openSegment_iff_param.mp hz2
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
      (show z = G.A₂.segStart G.i₂ + ((r1 * (G.s₂ - G.ε / G.d2y) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
        rw [hz1', G.ay_eq, ← hji]; push_cast; ring)
      (show z = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r2 * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
        rw [hz2', G.bx_eq]; push_cast; ring)
    have hst : G.s₂ ≤ G.t₂ := by
      have hm := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
      have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hji]
      linarith
    have : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
    have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
    have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
    have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
    nlinarith
  have hy_not_by : G.y ∉ openSegment ℝ G.by_ (G.A₁.segEnd G.j₁) := fun h => by
    obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp h
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁) G.hy1
      (show G.y = G.A₁.segStart G.j₁ + (((G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
        rw [hr, G.by_eq]; push_cast; ring)
    have : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
    have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
    nlinarith
  have hy_not_ax : G.i₁ = G.j₁ → G.y ∉ openSegment ℝ (G.A₁.segStart G.i₁) G.ax := fun hij h => by
    obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp h
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁) G.hy1
      (show G.y = G.A₁.segStart G.j₁ + ((r * (G.t₁ - G.ε / G.d1x) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
        rw [hr, G.ax_eq, hij]; push_cast; ring)
    have hts : G.t₁ ≤ G.s₁ := by
      have hm := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
      have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
      linarith
    have : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
    have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
    nlinarith
  have hx_not_bx : G.x ∉ openSegment ℝ G.bx (G.A₂.segEnd G.i₂) := fun h => by
    obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp h
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂) G.hx2
      (show G.x = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
        rw [hr, G.bx_eq]; push_cast; ring)
    have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
    have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
    nlinarith
  have hx_not_ay : G.j₂ = G.i₂ → G.x ∉ openSegment ℝ (G.A₂.segStart G.j₂) G.ay := fun hji h => by
    obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp h
    have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂) G.hx2
      (show G.x = G.A₂.segStart G.i₂ + ((r * (G.s₂ - G.ε / G.d2y) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
        rw [hr, G.ay_eq, ← hji]; push_cast; ring)
    have hst : G.s₂ ≤ G.t₂ := by
      have hm := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
      have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hji]
      linarith
    have : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
    have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
    nlinarith
  refine Finset.card_le_card_of_injOn fMap ?_ ?_
  · intro a ha; rcases a with s | s
    · have hs : ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen s).Nonempty := by simpa [S1'] using ha
      dsimp only [fMap]
      rcases hseg1 s with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨hg, s1, _, hs1eq, hopen, _⟩
      · rw [dite_eq_left (by omega), Finset.mem_coe, Finset.inr_mem_disjSum]; simpa [S2] using (hopen ▸ hs)
      · rw [dite_eq_left (by omega), Finset.mem_coe, Finset.inr_mem_disjSum]; obtain ⟨z, hz3, hz2⟩ := hopen ▸ hs
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨s.1, by have := G.j₂.2; omega⟩ : Fin G.A₂.k) = G.j₂ from Fin.ext he]; exact ⟨z, hz3, G.sub_ay hz2⟩
      · rw [dite_eq_right (by omega), ite_eq_left he, Finset.mem_coe, Finset.inl_mem_disjSum]
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨G.y, (G.trans_chordy hne12 e₃ s₃ (hopen ▸ hs)).1, mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩⟩
      · rw [dite_eq_right (by omega), ite_eq_right (by omega), Finset.mem_coe, Finset.inl_mem_disjSum]; obtain ⟨z, hz3, hz1⟩ := hopen ▸ hs
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨G.j₁.1 + (s.1 - (G.j₂.1 + 2)), by have := s.2; change s.1 < G.j₂.1 + 2 + (G.A₁.k - G.j₁.1) at this; omega⟩ : Fin G.A₁.k) = G.j₁ from Fin.ext (by dsimp; omega)]
        exact ⟨z, hz3, G.sub_by hz1⟩
      · rw [dite_eq_right (by omega), ite_eq_right (by omega), Finset.mem_coe, Finset.inl_mem_disjSum]
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨G.j₁.1 + (s.1 - (G.j₂.1 + 2)), by have := s.2; change s.1 < G.j₂.1 + 2 + (G.A₁.k - G.j₁.1) at this; omega⟩ : Fin G.A₁.k) = s1 from Fin.ext hs1eq.symm]
        exact hopen ▸ hs
    · have hs : ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen s).Nonempty := by simpa [S2'] using ha
      dsimp only [fMap]
      rcases hseg2 s with ⟨hl, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨he, hopen, _⟩ | ⟨hg, s2, _, hs2eq, hopen, _⟩
      · rw [dite_eq_left (by omega), Finset.mem_coe, Finset.inl_mem_disjSum]; simpa [S1] using (hopen ▸ hs)
      · rw [dite_eq_left (by omega), Finset.mem_coe, Finset.inl_mem_disjSum]; obtain ⟨z, hz3, hz1⟩ := hopen ▸ hs
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨s.1, by have := G.i₁.2; omega⟩ : Fin G.A₁.k) = G.i₁ from Fin.ext he]; exact ⟨z, hz3, G.sub_ax hz1⟩
      · rw [dite_eq_right (by omega), ite_eq_left he, Finset.mem_coe, Finset.inr_mem_disjSum]
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨G.x, (G.trans_chordx hne12 e₃ s₃ (hopen ▸ hs)).1, mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩⟩
      · rw [dite_eq_right (by omega), ite_eq_right (by omega), Finset.mem_coe, Finset.inr_mem_disjSum]; obtain ⟨z, hz3, hz2⟩ := hopen ▸ hs
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨G.i₂.1 + (s.1 - (G.i₁.1 + 2)), by have := s.2; change s.1 < G.i₁.1 + 2 + (G.A₂.k - G.i₂.1) at this; omega⟩ : Fin G.A₂.k) = G.i₂ from Fin.ext (by dsimp; omega)]
        exact ⟨z, hz3, G.sub_bx hz2⟩
      · rw [dite_eq_right (by omega), ite_eq_right (by omega), Finset.mem_coe, Finset.inr_mem_disjSum]
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show (⟨G.i₂.1 + (s.1 - (G.i₁.1 + 2)), by have := s.2; change s.1 < G.i₁.1 + 2 + (G.A₂.k - G.i₂.1) at this; omega⟩ : Fin G.A₂.k) = s2 from Fin.ext hs2eq.symm]
        exact hopen ▸ hs
  · intro a ha b hb hfeq
    have hsym_cross : ∀ (sa : Fin A₁'.k) (sb : Fin A₂'.k),
        ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen sa).Nonempty → ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen sb).Nonempty →
        fMap (Sum.inl sa) = fMap (Sum.inr sb) → False := by
      intro sa sb hsa hsb hfeq'; dsimp only [fMap] at hfeq'
      by_cases ha1 : sa.1 ≤ G.j₂.1
      · rw [dite_eq_left ha1] at hfeq'
        by_cases hb1 : sb.1 ≤ G.i₁.1
        · rw [dite_eq_left hb1] at hfeq'; cases hfeq'
        · rw [dite_eq_right hb1] at hfeq'
          by_cases hb2 : sb.1 = G.i₁.1 + 1
          · rw [ite_eq_left hb2] at hfeq'
            have hval : sa.1 = G.i₂.1 := congr_arg Fin.val (Sum.inr.inj hfeq')
            have hji : G.j₂ = G.i₂ := Fin.ext (by omega)
            rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
            · omega
            · obtain ⟨z, hz3, hza⟩ := hopena ▸ hsa
              rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
              · omega
              · omega
              · exact hx_not_ay hji (huniq_A2 G.i₂ z G.x hz3 (hji ▸ G.sub_ay hza)
                  (G.trans_chordx hne12 e₃ s₃ (hopenb ▸ hsb)).1 (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩) ▸ hza)
              · omega
              · omega
            · omega
            · omega
            · omega
          · rw [ite_eq_right hb2] at hfeq'
            have hval : sa.1 = G.i₂.1 + (sb.1 - (G.i₁.1 + 2)) := congr_arg Fin.val (Sum.inr.inj hfeq')
            have hji : G.j₂ = G.i₂ := Fin.ext (by omega)
            rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
            · omega
            · rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩
              · omega
              · omega
              · omega
              · obtain ⟨za, hza3, hza⟩ := hopena ▸ hsa; obtain ⟨zb, hzb3, hzb⟩ := hopenb ▸ hsb
                exact Set.disjoint_left.mp (hdisj_ay_bx hji) hza (huniq_A2 G.i₂ za zb hza3 (hji ▸ G.sub_ay hza) hzb3 (G.sub_bx hzb) ▸ hzb)
              · omega
            · omega
            · omega
            · omega
      · rw [dite_eq_right ha1] at hfeq'
        by_cases hb1 : sb.1 ≤ G.i₁.1
        · rw [dite_eq_left hb1] at hfeq'
          by_cases ha2 : sa.1 = G.j₂.1 + 1
          · rw [ite_eq_left ha2] at hfeq'
            have hval : G.j₁.1 = sb.1 := congr_arg Fin.val (Sum.inl.inj hfeq')
            have hij : G.i₁ = G.j₁ := Fin.ext (by omega)
            rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
              · omega
              · obtain ⟨z, hz3, hzb⟩ := hopenb ▸ hsb
                exact hy_not_ax hij (huniq_A1 G.j₁ z G.y hz3 (hij ▸ G.sub_ax hzb)
                  (G.trans_chordy hne12 e₃ s₃ (hopena ▸ hsa)).1 (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩) ▸ hzb)
              · omega
              · omega
              · omega
            · omega
            · omega
          · rw [ite_eq_right ha2] at hfeq'
            have hval : G.j₁.1 + (sa.1 - (G.j₂.1 + 2)) = sb.1 := congr_arg Fin.val (Sum.inl.inj hfeq')
            have hij : G.i₁ = G.j₁ := Fin.ext (by omega)
            rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
              · omega
              · obtain ⟨za, hza3, hza⟩ := hopena ▸ hsa; obtain ⟨zb, hzb3, hzb⟩ := hopenb ▸ hsb
                exact Set.disjoint_left.mp (hdisj_ax_by hij) hzb ((huniq_A1 G.j₁ za zb hza3 (G.sub_by hza) hzb3 (hij ▸ G.sub_ax hzb)).symm ▸ hza)
              · omega
              · omega
              · omega
            · omega
        · rw [dite_eq_right hb1] at hfeq'; split_ifs at hfeq'
    rcases a with sa | sa <;> rcases b with sb | sb
    · have hsa : ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen sa).Nonempty := by simpa [S1'] using ha
      have hsb : ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen sb).Nonempty := by simpa [S1'] using hb
      congr 1; dsimp only [fMap] at hfeq
      by_cases ha1 : sa.1 ≤ G.j₂.1 <;> by_cases hb1 : sb.1 ≤ G.j₂.1
      · rw [dite_eq_left ha1, dite_eq_left hb1] at hfeq
        have heq' := Sum.inr.inj hfeq
        have hval := congr_arg Fin.val heq'
        exact Fin.ext hval
      · rw [dite_eq_left ha1, dite_eq_right hb1] at hfeq; split_ifs at hfeq
      · rw [dite_eq_right ha1, dite_eq_left hb1] at hfeq; split_ifs at hfeq
      · rw [dite_eq_right ha1, dite_eq_right hb1] at hfeq
        by_cases ha2 : sa.1 = G.j₂.1 + 1 <;> by_cases hb2 : sb.1 = G.j₂.1 + 1
        · exact Fin.ext (by omega)
        · rw [ite_eq_left ha2, ite_eq_right hb2] at hfeq
          have hval : G.j₁.1 = G.j₁.1 + (sb.1 - (G.j₂.1 + 2)) := congr_arg Fin.val (Sum.inl.inj hfeq)
          exfalso
          rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · rcases hseg1 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · obtain ⟨z, hz3, hzb⟩ := hopenb ▸ hsb
              exact hy_not_by (huniq_A1 G.j₁ z G.y hz3 (G.sub_by hzb)
                (G.trans_chordy hne12 e₃ s₃ (hopena ▸ hsa)).1 (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩) ▸ hzb)
            · omega
          · omega
          · omega
        · rw [ite_eq_right ha2, ite_eq_left hb2] at hfeq
          have hval : G.j₁.1 + (sa.1 - (G.j₂.1 + 2)) = G.j₁.1 := congr_arg Fin.val (Sum.inl.inj hfeq)
          exfalso
          rcases hseg1 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · rcases hseg1 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · obtain ⟨z, hz3, hza⟩ := hopena ▸ hsa
              exact hy_not_by (huniq_A1 G.j₁ z G.y hz3 (G.sub_by hza)
                (G.trans_chordy hne12 e₃ s₃ (hopenb ▸ hsb)).1 (mem_openSegment_iff_param.mpr ⟨G.s₁, G.hs10, G.hs11, G.hy1⟩) ▸ hza)
            · omega
          · omega
          · omega
        · rw [ite_eq_right ha2, ite_eq_right hb2] at hfeq
          have hval : G.j₁.1 + (sa.1 - (G.j₂.1 + 2)) = G.j₁.1 + (sb.1 - (G.j₂.1 + 2)) := congr_arg Fin.val (Sum.inl.inj hfeq)
          exact Fin.ext (by omega)
    · exact (hsym_cross sa sb (by simpa [S1'] using ha) (by simpa [S2'] using hb) hfeq).elim
    · exact (hsym_cross sb sa (by simpa [S1'] using hb) (by simpa [S2'] using ha) hfeq.symm).elim
    · have hsa : ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen sa).Nonempty := by simpa [S2'] using ha
      have hsb : ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen sb).Nonempty := by simpa [S2'] using hb
      congr 1; dsimp only [fMap] at hfeq
      by_cases ha1 : sa.1 ≤ G.i₁.1 <;> by_cases hb1 : sb.1 ≤ G.i₁.1
      · rw [dite_eq_left ha1, dite_eq_left hb1] at hfeq
        have heq' := Sum.inl.inj hfeq
        have hval := congr_arg Fin.val heq'
        exact Fin.ext hval
      · rw [dite_eq_left ha1, dite_eq_right hb1] at hfeq; split_ifs at hfeq
      · rw [dite_eq_right ha1, dite_eq_left hb1] at hfeq; split_ifs at hfeq
      · rw [dite_eq_right ha1, dite_eq_right hb1] at hfeq
        by_cases ha2 : sa.1 = G.i₁.1 + 1 <;> by_cases hb2 : sb.1 = G.i₁.1 + 1
        · exact Fin.ext (by omega)
        · rw [ite_eq_left ha2, ite_eq_right hb2] at hfeq
          have hval : G.i₂.1 = G.i₂.1 + (sb.1 - (G.i₁.1 + 2)) := congr_arg Fin.val (Sum.inr.inj hfeq)
          exfalso
          rcases hseg2 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · obtain ⟨z, hz3, hzb⟩ := hopenb ▸ hsb
              exact hx_not_bx (huniq_A2 G.i₂ z G.x hz3 (G.sub_bx hzb)
                (G.trans_chordx hne12 e₃ s₃ (hopena ▸ hsa)).1 (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩) ▸ hzb)
            · omega
          · omega
          · omega
        · rw [ite_eq_right ha2, ite_eq_left hb2] at hfeq
          have hval : G.i₂.1 + (sa.1 - (G.i₁.1 + 2)) = G.i₂.1 := congr_arg Fin.val (Sum.inr.inj hfeq)
          exfalso
          rcases hseg2 sb with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopenb, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          · omega
          · omega
          · rcases hseg2 sa with ⟨hl, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, hopena, _⟩ | ⟨he, _, _⟩
            · omega
            · omega
            · omega
            · obtain ⟨z, hz3, hza⟩ := hopena ▸ hsa
              exact hx_not_bx (huniq_A2 G.i₂ z G.x hz3 (G.sub_bx hza)
                (G.trans_chordx hne12 e₃ s₃ (hopenb ▸ hsb)).1 (mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩) ▸ hza)
            · omega
          · omega
          · omega
        · rw [ite_eq_right ha2, ite_eq_right hb2] at hfeq
          have hval : G.i₂.1 + (sa.1 - (G.i₁.1 + 2)) = G.i₂.1 + (sb.1 - (G.i₁.1 + 2)) := congr_arg Fin.val (Sum.inr.inj hfeq)
          exact Fin.ext (by omega)

end AdjCrossData

/-- If two adjacent edges `e₁ ≠ e₂` cross in `D`, then there exists a `GoodDrawing V H` `D'`
with strictly smaller `ordCrossings`. -/
private lemma exists_smaller_of_adj_crossing {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (e₁ e₂ : CanonEdge H) (hne12 : e₁ ≠ e₂)
    (hcr : 0 < D.segCrossCount e₁ e₂)
    (hadj : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2) :
    ∃ D' : GoodDrawing V H, D'.ordCrossings < D.ordCrossings := by
  obtain ⟨G⟩ := D.exists_adjCrossData e₁ e₂ hne12 hcr hadj
  let A₁' := G.spliceA1 hne12
  let A₂' := G.spliceA2 hne12
  obtain ⟨B₁, τ₁, hτ1_open, hτ1_dir, hτ1_bend⟩ := G.rev1 A₁'
  obtain ⟨B₂, τ₂, hτ2_open, hτ2_dir, hτ2_bend⟩ := G.rev2 A₂'
  have hgx := bypass_chord_geometry (x := G.x) G.norm_v₁x G.norm_v₂x (G.cross_x hne12) G.hε_pos
  have hgy := bypass_chord_geometry (x := G.y) G.norm_v₁y G.norm_v₂y (G.cross_y hne12) G.hε_pos
  have hseg1 : ∀ s : Fin A₁'.k, _ := fun s => G.spliceA1_seg_cases hne12 s
  have hseg2 : ∀ s : Fin A₂'.k, _ := fun s => G.spliceA2_seg_cases hne12 s
  have h4b := G.four_bends_disj hne12
  have hdist_new : ∀ z : ℂ, G.ε < ‖z - G.x‖ → G.ε < ‖z - G.y‖ →
      z ≠ G.ay ∧ z ≠ G.by_ ∧ z ≠ G.ax ∧ z ≠ G.bx ∧
      z ∉ openSegment ℝ G.ay G.by_ ∧ z ∉ openSegment ℝ G.ax G.bx := by
    intro z hdx hdy
    have hna : ‖G.ay - G.y‖ = G.ε := by dsimp [AdjCrossData.ay]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one]
    have hnb : ‖G.by_ - G.y‖ = G.ε := by dsimp [AdjCrossData.by_]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one]
    have hnc : ‖G.ax - G.x‖ = G.ε := by dsimp [AdjCrossData.ax]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one]
    have hnd : ‖G.bx - G.x‖ = G.ε := by dsimp [AdjCrossData.bx]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one]
    exact ⟨fun h => by linarith [h ▸ hdy], fun h => by linarith [h ▸ hdy],
      fun h => by linarith [h ▸ hdx], fun h => by linarith [h ▸ hdx],
      fun h => by linarith [hgy.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ h)],
      fun h => by linarith [hgx.2.2.2.2.2.2.1 z (openSegment_subset_segment ℝ _ _ h)]⟩
  have hlift_dir : ∀ {u₁ u₂ v₁ v₂ : ℂ}, (u₁ = v₁ ∨ u₁ = -v₁) → (u₂ = v₂ ∨ u₂ = -v₂) →
      cross2 v₁ v₂ ≠ 0 → cross2 u₁ u₂ ≠ 0 := by
    intro u₁ u₂ v₁ v₂ h1 h2 hne
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact hne
    · rw [cross2_neg_right]; exact neg_ne_zero.mpr hne
    · rw [cross2_neg_left]; exact neg_ne_zero.mpr hne
    · rw [cross2_neg_left, cross2_neg_right, neg_neg]; exact hne
  have hA1'_bend_orig : ∀ j : Fin (A₁'.k + 1), A₁'.isBend j →
      (∃ j', (D.arc e₂).isBend j' ∧ A₁'.pts j = (D.arc e₂).pts j') ∨
      A₁'.pts j = G.ay ∨ A₁'.pts j = G.by_ ∨
      (∃ j', (D.arc e₁).isBend j' ∧ A₁'.pts j = (D.arc e₁).pts j') := fun j hj => by
    rcases PolyArc.splicePts_bend_cases G.A₂ G.A₁ G.j₂ G.j₁ G.ay G.by_ j hj with
      ⟨j2, hb2, _, heq⟩ | heq | heq | ⟨j1, hb1, _, heq⟩
    · left; obtain ⟨j', hb', h'⟩ := G.hσ2_bend j2 hb2; exact ⟨j', hb', heq.trans h'⟩
    · right; left; exact heq
    · right; right; left; exact heq
    · right; right; right; obtain ⟨j', hb', h'⟩ := G.hσ1_bend j1 hb1; exact ⟨j', hb', heq.trans h'⟩
  have hA2'_bend_orig : ∀ j : Fin (A₂'.k + 1), A₂'.isBend j →
      (∃ j', (D.arc e₁).isBend j' ∧ A₂'.pts j = (D.arc e₁).pts j') ∨
      A₂'.pts j = G.ax ∨ A₂'.pts j = G.bx ∨
      (∃ j', (D.arc e₂).isBend j' ∧ A₂'.pts j = (D.arc e₂).pts j') := fun j hj => by
    rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j hj with
      ⟨j1, hb1, _, heq⟩ | heq | heq | ⟨j2, hb2, _, heq⟩
    · left; obtain ⟨j', hb', h'⟩ := G.hσ1_bend j1 hb1; exact ⟨j', hb', heq.trans h'⟩
    · right; left; exact heq
    · right; right; left; exact heq
    · right; right; right; obtain ⟨j', hb', h'⟩ := G.hσ2_bend j2 hb2; exact ⟨j', hb', heq.trans h'⟩
  have hpt_not_A1' : ∀ (z : ℂ), (G.ε < ‖z - G.x‖ ∧ G.ε < ‖z - G.y‖) →
      (∀ s, z ∉ (D.arc e₁).segOpen s) → (∀ s, z ∉ (D.arc e₂).segOpen s) →
      ∀ s : Fin A₁'.k, z ∉ A₁'.segOpen s := fun z hdz h1 h2 s hm => by
    rcases hseg1 s with ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, s1, _, _, hopen, _⟩
    · exact h2 _ (G.hσ2_open _ ▸ (hopen ▸ hm))
    · exact h2 _ (G.hσ2_open _ ▸ G.sub_ay (hopen ▸ hm))
    · exact (hdist_new z hdz.1 hdz.2).2.2.2.2.1 (hopen ▸ hm)
    · exact h1 _ (G.hσ1_open _ ▸ G.sub_by (hopen ▸ hm))
    · exact h1 _ (G.hσ1_open _ ▸ (hopen ▸ hm))
  have hpt_not_A2' : ∀ (z : ℂ), (G.ε < ‖z - G.x‖ ∧ G.ε < ‖z - G.y‖) →
      (∀ s, z ∉ (D.arc e₁).segOpen s) → (∀ s, z ∉ (D.arc e₂).segOpen s) →
      ∀ s : Fin A₂'.k, z ∉ A₂'.segOpen s := fun z hdz h1 h2 s hm => by
    rcases hseg2 s with ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, hopen, _⟩ | ⟨_, s2, _, _, hopen, _⟩
    · exact h1 _ (G.hσ1_open _ ▸ (hopen ▸ hm))
    · exact h1 _ (G.hσ1_open _ ▸ G.sub_ax (hopen ▸ hm))
    · exact (hdist_new z hdz.1 hdz.2).2.2.2.2.2 (hopen ▸ hm)
    · exact h2 _ (G.hσ2_open _ ▸ G.sub_bx (hopen ▸ hm))
    · exact h2 _ (G.hσ2_open _ ▸ (hopen ▸ hm))
  have hD'_ex : ∃ D' : GoodDrawing V H,
      D'.arc e₁ = B₁ ∧ D'.arc e₂ = B₂ ∧ ∀ e, e ≠ e₁ → e ≠ e₂ → D'.arc e = D.arc e := by
    refine ⟨D.replace_two_arcs e₁ e₂ hne12 B₁ B₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      by simp [replace_two_arcs],
      by simp [replace_two_arcs, hne12.symm],
      fun e h1 h2 => by simp [replace_two_arcs, h1, h2]⟩
    · intro j hj hV; obtain ⟨j', hb', heq⟩ := hτ1_bend j hj; rw [heq] at hV
      rcases hA1'_bend_orig j' hb' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hvert_not_bend e₂ k hbk (h ▸ hV)
      · exact (hdist_new _ (G.hεV ⟨_, hV⟩).1 (G.hεV ⟨_, hV⟩).2).1 h
      · exact (hdist_new _ (G.hεV ⟨_, hV⟩).1 (G.hεV ⟨_, hV⟩).2).2.1 h
      · exact D.hvert_not_bend e₁ k hbk (h ▸ hV)
    · intro j hj hV; obtain ⟨j', hb', heq⟩ := hτ2_bend j hj; rw [heq] at hV
      rcases hA2'_bend_orig j' hb' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hvert_not_bend e₁ k hbk (h ▸ hV)
      · exact (hdist_new _ (G.hεV ⟨_, hV⟩).1 (G.hεV ⟨_, hV⟩).2).2.2.1 h
      · exact (hdist_new _ (G.hεV ⟨_, hV⟩).1 (G.hεV ⟨_, hV⟩).2).2.2.2.1 h
      · exact D.hvert_not_bend e₂ k hbk (h ▸ hV)
    · intro i v hm; rw [hτ1_open] at hm
      exact hpt_not_A1' v.1 (G.hεV v) (fun s => D.hvert_not_seg e₁ s v) (fun s => D.hvert_not_seg e₂ s v) _ hm
    · intro i v hm; rw [hτ2_open] at hm
      exact hpt_not_A2' v.1 (G.hεV v) (fun s => D.hvert_not_seg e₁ s v) (fun s => D.hvert_not_seg e₂ s v) _ hm
    · intro j₁ j₂ hb1 hb2 heq
      obtain ⟨j1', hb1', h1⟩ := hτ1_bend j₁ hb1; obtain ⟨j2', hb2', h2⟩ := hτ2_bend j₂ hb2
      have h12 : A₁'.pts j1' = A₂'.pts j2' := h1.symm.trans (heq.trans h2)
      dsimp only [A₁', AdjCrossData.spliceA1, PolyArc.splice] at h12
      rcases PolyArc.splicePts_bend_cases G.A₂ G.A₁ G.j₂ G.j₁ G.ay G.by_ j1' hb1' with ⟨k1, hbk1, hk1, ha⟩ | ha | ha | ⟨k1, hbk1, hk1, ha⟩
      · have hdz := G.A2_pts_dist k1; rw [ha] at h12
        rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j2' hb2' with ⟨k2, hbk2, _, hb⟩ | hb | hb | ⟨k2, hbk2, hk2, hb⟩
        · exact G.A1_not_A2_pts hne12 k2 k1 (Or.inl hbk2.1) (hb.symm.trans h12.symm)
        · exact (hdist_new _ hdz.1 hdz.2).2.2.1 (h12.trans hb)
        · exact (hdist_new _ hdz.1 hdz.2).2.2.2.1 (h12.trans hb)
        · have := congr_arg Fin.val (G.A₂.hinj (h12.trans hb)); have := G.le_j2_i2; omega
      · rw [ha] at h12
        rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j2' hb2' with ⟨k2, _, _, hb⟩ | hb | hb | ⟨k2, _, _, hb⟩
        · exact (hdist_new _ (G.A1_pts_dist k2).1 (G.A1_pts_dist k2).2).1 (hb.symm.trans h12.symm)
        · exact h4b.1 (h12.trans hb)
        · exact h4b.2.1 (h12.trans hb)
        · exact (hdist_new _ (G.A2_pts_dist k2).1 (G.A2_pts_dist k2).2).1 (hb.symm.trans h12.symm)
      · rw [ha] at h12
        rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j2' hb2' with ⟨k2, _, _, hb⟩ | hb | hb | ⟨k2, _, _, hb⟩
        · exact (hdist_new _ (G.A1_pts_dist k2).1 (G.A1_pts_dist k2).2).2.1 (hb.symm.trans h12.symm)
        · exact h4b.2.2.1 (h12.trans hb)
        · exact h4b.2.2.2 (h12.trans hb)
        · exact (hdist_new _ (G.A2_pts_dist k2).1 (G.A2_pts_dist k2).2).2.1 (hb.symm.trans h12.symm)
      · have hdz := G.A1_pts_dist k1; rw [ha] at h12
        rcases PolyArc.splicePts_bend_cases G.A₁ G.A₂ G.i₁ G.i₂ G.ax G.bx j2' hb2' with ⟨k2, hbk2, hk2, hb⟩ | hb | hb | ⟨k2, hbk2, _, hb⟩
        · have := congr_arg Fin.val (G.A₁.hinj (h12.trans hb)); have := G.le_i1_j1; omega
        · exact (hdist_new _ hdz.1 hdz.2).2.2.1 (h12.trans hb)
        · exact (hdist_new _ hdz.1 hdz.2).2.2.2.1 (h12.trans hb)
        · exact G.A1_not_A2_pts hne12 k1 k2 (Or.inl hbk1.1) (h12.trans hb)
    · intro e₃ h31 h32 j₁ j₃ hb1 hb3 heq
      obtain ⟨j1', hb1', h1⟩ := hτ1_bend j₁ hb1; rw [h1] at heq
      rcases hA1'_bend_orig j1' hb1' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hbend_disj e₂ e₃ h32.symm k j₃ hbk hb3 (h.symm.trans heq)
      · exact (hdist_new _ (G.hεpts e₃ j₃).1 (G.hεpts e₃ j₃).2).1 (heq.symm.trans h)
      · exact (hdist_new _ (G.hεpts e₃ j₃).1 (G.hεpts e₃ j₃).2).2.1 (heq.symm.trans h)
      · exact D.hbend_disj e₁ e₃ h31.symm k j₃ hbk hb3 (h.symm.trans heq)
    · intro e₃ h31 h32 j₂ j₃ hb2 hb3 heq
      obtain ⟨j2', hb2', h2⟩ := hτ2_bend j₂ hb2; rw [h2] at heq
      rcases hA2'_bend_orig j2' hb2' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hbend_disj e₁ e₃ h31.symm k j₃ hbk hb3 (h.symm.trans heq)
      · exact (hdist_new _ (G.hεpts e₃ j₃).1 (G.hεpts e₃ j₃).2).2.2.1 (heq.symm.trans h)
      · exact (hdist_new _ (G.hεpts e₃ j₃).1 (G.hεpts e₃ j₃).2).2.2.2.1 (heq.symm.trans h)
      · exact D.hbend_disj e₂ e₃ h32.symm k j₃ hbk hb3 (h.symm.trans heq)
    · intro j₁ i₂ hb1 hm
      obtain ⟨j1', hb1', h1⟩ := hτ1_bend j₁ hb1; rw [h1, hτ2_open] at hm
      rcases hA1'_bend_orig j1' hb1' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact hpt_not_A2' _ (G.hεpts e₂ k) (fun s => D.hbend_not_seg e₂ e₁ hne12.symm k s hbk)
          (fun s => (D.arc e₂).hno_pt_on_seg s k) _ (h ▸ hm)
      · rw [h] at hm
        rcases hseg2 (τ₂ i₂) with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, _, _, ho, _⟩
        · exact G.ay_not_seg e₁ (G.σ₁ _) (fun h => (hne12 h).elim) (G.hσ1_open _ ▸ (ho ▸ hm))
        · exact G.ay_not_seg e₁ (G.σ₁ _) (fun h => (hne12 h).elim) (G.hσ1_open _ ▸ G.sub_ax (ho ▸ hm))
        · by_cases hxy : G.x = G.y
          · obtain ⟨h1', h2'⟩ := (G.x_eq_y_iff hne12).mp hxy
            have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [AdjCrossData.ay, AdjCrossData.v₂y, AdjCrossData.v₂x]; rw [← hxy, h2']
            exact Set.disjoint_left.mp hgx.2.2.1 (hay' ▸ left_mem_segment ℝ _ _) (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
          · have hna : ‖G.ay - G.y‖ = G.ε := by dsimp [AdjCrossData.ay]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂y, mul_one]
            have hax : ‖G.ay - G.x‖ ≤ G.ε := hgx.2.2.2.2.2.2.1 G.ay (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
            have : ‖G.x - G.y‖ ≤ ‖G.ay - G.y‖ + ‖G.ay - G.x‖ := by rw [show G.x - G.y = (G.ay - G.y) - (G.ay - G.x) by ring]; exact norm_sub_le _ _
            linarith [G.hεxy hxy, G.hε_pos]
        · by_cases hji : G.j₂ = G.i₂
          · obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp (ho ▸ hm)
            have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
              (show G.ay = G.A₂.segStart G.i₂ + ((G.s₂ - G.ε / G.d2y : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by rw [G.ay_eq, ← hji])
              (show G.ay = G.A₂.segStart G.i₂ + (((G.t₂ + G.ε / G.d2x) + r * (1 - (G.t₂ + G.ε / G.d2x)) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
                rw [hr, G.bx_eq]; push_cast; ring)
            have hst : G.s₂ ≤ G.t₂ := by
              have h_ := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
              have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hji]
              linarith
            have : G.t₂ + G.ε / G.d2x < 1 := by have := (div_lt_iff₀ G.d2x_pos).mpr G.hεt2r; linarith
            have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
            have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
            nlinarith
          · exact G.ay_not_seg e₂ (G.σ₂ G.i₂) (fun _ h => hji (G.σ₂.injective h).symm) (G.hσ2_open _ ▸ G.sub_bx (ho ▸ hm))
        · rename_i s2 hs2 _ _; have hle2 := G.le_j2_i2
          exact G.ay_not_seg e₂ (G.σ₂ s2) (fun _ h => by have := congr_arg Fin.val (G.σ₂.injective h); omega) (G.hσ2_open _ ▸ (ho ▸ hm))
      · rw [h] at hm
        rcases hseg2 (τ₂ i₂) with ⟨hlt, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, _, _, ho, _⟩
        · have hle1 := G.le_i1_j1
          exact G.by_not_seg e₁ (G.σ₁ ⟨(τ₂ i₂).1, by have := G.i₁.2; omega⟩)
            (fun _ h => by have := congr_arg Fin.val (G.σ₁.injective h); dsimp at this; omega) (G.hσ1_open _ ▸ (ho ▸ hm))
        · by_cases hij : G.i₁ = G.j₁
          · obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp (ho ▸ hm)
            have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁)
              (show G.by_ = G.A₁.segStart G.j₁ + ((G.s₁ + G.ε / G.d1y : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) from G.by_eq)
              (show G.by_ = G.A₁.segStart G.j₁ + ((r * (G.t₁ - G.ε / G.d1x) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
                rw [hr, G.ax_eq, hij]; push_cast; ring)
            have hts : G.t₁ ≤ G.s₁ := by
              have h_ := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
              have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
              linarith
            have : 0 < G.t₁ - G.ε / G.d1x := sub_pos.mpr ((div_lt_iff₀ G.d1x_pos).mpr G.hεt1l)
            have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
            have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
            nlinarith
          · exact G.by_not_seg e₁ (G.σ₁ G.i₁) (fun _ h => hij (G.σ₁.injective h)) (G.hσ1_open _ ▸ G.sub_ax (ho ▸ hm))
        · by_cases hxy : G.x = G.y
          · obtain ⟨h1', _⟩ := (G.x_eq_y_iff hne12).mp hxy
            have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [AdjCrossData.by_, AdjCrossData.v₁y, AdjCrossData.v₁x]; rw [← hxy, h1']
            exact Set.disjoint_left.mp hgx.2.2.1 (hby' ▸ right_mem_segment ℝ _ _) (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
          · have hnb : ‖G.by_ - G.y‖ = G.ε := by dsimp [AdjCrossData.by_]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁y, mul_one]
            have hbx : ‖G.by_ - G.x‖ ≤ G.ε := hgx.2.2.2.2.2.2.1 G.by_ (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
            have : ‖G.x - G.y‖ ≤ ‖G.by_ - G.y‖ + ‖G.by_ - G.x‖ := by rw [show G.x - G.y = (G.by_ - G.y) - (G.by_ - G.x) by ring]; exact norm_sub_le _ _
            linarith [G.hεxy hxy, G.hε_pos]
        · exact G.by_not_seg e₂ (G.σ₂ G.i₂) (fun h => (hne12.symm h).elim) (G.hσ2_open _ ▸ G.sub_bx (ho ▸ hm))
        · exact G.by_not_seg e₂ (G.σ₂ _) (fun h => (hne12.symm h).elim) (G.hσ2_open _ ▸ (ho ▸ hm))
      · exact hpt_not_A2' _ (G.hεpts e₁ k) (fun s => (D.arc e₁).hno_pt_on_seg s k)
          (fun s => D.hbend_not_seg e₁ e₂ hne12 k s hbk) _ (h ▸ hm)
    · intro j₂ i₁ hb2 hm
      obtain ⟨j2', hb2', h2⟩ := hτ2_bend j₂ hb2; rw [h2, hτ1_open] at hm
      rcases hA2'_bend_orig j2' hb2' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact hpt_not_A1' _ (G.hεpts e₁ k) (fun s => (D.arc e₁).hno_pt_on_seg s k)
          (fun s => D.hbend_not_seg e₁ e₂ hne12 k s hbk) _ (h ▸ hm)
      · rw [h] at hm
        rcases hseg1 (τ₁ i₁) with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, s1, hs1, _, ho, _⟩
        · exact G.ax_not_seg e₂ (G.σ₂ _) (fun h => (hne12.symm h).elim) (G.hσ2_open _ ▸ (ho ▸ hm))
        · exact G.ax_not_seg e₂ (G.σ₂ _) (fun h => (hne12.symm h).elim) (G.hσ2_open _ ▸ G.sub_ay (ho ▸ hm))
        · by_cases hxy : G.x = G.y
          · obtain ⟨h1', h2'⟩ := (G.x_eq_y_iff hne12).mp hxy
            have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [AdjCrossData.ay, AdjCrossData.v₂y, AdjCrossData.v₂x]; rw [← hxy, h2']
            have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [AdjCrossData.by_, AdjCrossData.v₁y, AdjCrossData.v₁x]; rw [← hxy, h1']
            rw [hay', hby'] at ho
            exact Set.disjoint_left.mp hgx.2.2.1 (openSegment_subset_segment ℝ _ _ (ho ▸ hm)) (left_mem_segment ℝ _ _)
          · have hnc : ‖G.ax - G.x‖ = G.ε := by dsimp [AdjCrossData.ax]; rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₁x, mul_one]
            have hay_ : ‖G.ax - G.y‖ ≤ G.ε := hgy.2.2.2.2.2.1 G.ax (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
            have : ‖G.x - G.y‖ ≤ ‖G.ax - G.y‖ + ‖G.ax - G.x‖ := by rw [show G.x - G.y = (G.ax - G.y) - (G.ax - G.x) by ring]; exact norm_sub_le _ _
            linarith [G.hεxy hxy, G.hε_pos]
        · by_cases hij : G.i₁ = G.j₁
          · obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp (ho ▸ hm)
            have hp_eq := PolyArc.segOpen_param_uniq (G.A₁.seg_ne G.j₁)
              (show G.ax = G.A₁.segStart G.j₁ + ((G.t₁ - G.ε / G.d1x : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by rw [G.ax_eq, hij])
              (show G.ax = G.A₁.segStart G.j₁ + (((G.s₁ + G.ε / G.d1y) + r * (1 - (G.s₁ + G.ε / G.d1y)) : ℝ) : ℂ) * (G.A₁.segEnd G.j₁ - G.A₁.segStart G.j₁) by
                rw [hr, G.by_eq]; push_cast; ring)
            have hts : G.t₁ ≤ G.s₁ := by
              have h_ := G.hmin1 G.j₁ G.j₂ G.y G.s₁ G.hs10 G.hs11 G.hy1 (mem_openSegment_iff_param.mpr ⟨G.s₂, G.hs20, G.hs21, G.hy2⟩)
              have : (G.i₁.1 : ℝ) = (G.j₁.1 : ℝ) := by rw [hij]
              linarith
            have : G.s₁ + G.ε / G.d1y < 1 := by have := (div_lt_iff₀ G.d1y_pos).mpr G.hεs1r; linarith
            have : 0 < G.ε / G.d1x := div_pos G.hε_pos G.d1x_pos
            have : 0 < G.ε / G.d1y := div_pos G.hε_pos G.d1y_pos
            nlinarith
          · exact G.ax_not_seg e₁ (G.σ₁ G.j₁) (fun _ h => hij (G.σ₁.injective h).symm) (G.hσ1_open _ ▸ G.sub_by (ho ▸ hm))
        · have hle1 := G.le_i1_j1
          exact G.ax_not_seg e₁ (G.σ₁ s1) (fun _ h => by have := congr_arg Fin.val (G.σ₁.injective h); omega) (G.hσ1_open _ ▸ (ho ▸ hm))
      · rw [h] at hm
        rcases hseg1 (τ₁ i₁) with ⟨hlt, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, _, _, ho, _⟩
        · have hle2 := G.le_j2_i2
          exact G.bx_not_seg e₂ (G.σ₂ ⟨(τ₁ i₁).1, by have := G.j₂.2; omega⟩)
            (fun _ h => by have := congr_arg Fin.val (G.σ₂.injective h); dsimp at this; omega) (G.hσ2_open _ ▸ (ho ▸ hm))
        · by_cases hji : G.j₂ = G.i₂
          · obtain ⟨r, hr0, hr1, hr⟩ := mem_openSegment_iff_param.mp (ho ▸ hm)
            have hp_eq := PolyArc.segOpen_param_uniq (G.A₂.seg_ne G.i₂)
              (show G.bx = G.A₂.segStart G.i₂ + ((G.t₂ + G.ε / G.d2x : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) from G.bx_eq)
              (show G.bx = G.A₂.segStart G.i₂ + ((r * (G.s₂ - G.ε / G.d2y) : ℝ) : ℂ) * (G.A₂.segEnd G.i₂ - G.A₂.segStart G.i₂) by
                rw [hr, G.ay_eq, ← hji]; push_cast; ring)
            have hst : G.s₂ ≤ G.t₂ := by
              have h_ := G.hmin2 G.i₁ G.i₂ G.x G.t₂ G.ht20 G.ht21 (mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩) G.hx2
              have : (G.j₂.1 : ℝ) = (G.i₂.1 : ℝ) := by rw [hji]
              linarith
            have : 0 < G.s₂ - G.ε / G.d2y := sub_pos.mpr ((div_lt_iff₀ G.d2y_pos).mpr G.hεs2l)
            have : 0 < G.ε / G.d2y := div_pos G.hε_pos G.d2y_pos
            have : 0 < G.ε / G.d2x := div_pos G.hε_pos G.d2x_pos
            nlinarith
          · exact G.bx_not_seg e₂ (G.σ₂ G.j₂) (fun _ h => hji (G.σ₂.injective h)) (G.hσ2_open _ ▸ G.sub_ay (ho ▸ hm))
        · by_cases hxy : G.x = G.y
          · obtain ⟨h1', h2'⟩ := (G.x_eq_y_iff hne12).mp hxy
            have hay' : G.ay = G.x - (G.ε : ℂ) * G.v₂x := by dsimp [AdjCrossData.ay, AdjCrossData.v₂y, AdjCrossData.v₂x]; rw [← hxy, h2']
            have hby' : G.by_ = G.x + (G.ε : ℂ) * G.v₁x := by dsimp [AdjCrossData.by_, AdjCrossData.v₁y, AdjCrossData.v₁x]; rw [← hxy, h1']
            rw [hay', hby'] at ho
            exact Set.disjoint_left.mp hgx.2.2.1 (openSegment_subset_segment ℝ _ _ (ho ▸ hm)) (right_mem_segment ℝ _ _)
          · have hnd : ‖G.bx - G.x‖ = G.ε := by dsimp [AdjCrossData.bx]; rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg G.hε_pos.le, G.norm_v₂x, mul_one]
            have hby_ : ‖G.bx - G.y‖ ≤ G.ε := hgy.2.2.2.2.2.1 G.bx (openSegment_subset_segment ℝ _ _ (ho ▸ hm))
            have : ‖G.x - G.y‖ ≤ ‖G.bx - G.y‖ + ‖G.bx - G.x‖ := by rw [show G.x - G.y = (G.bx - G.y) - (G.bx - G.x) by ring]; exact norm_sub_le _ _
            linarith [G.hεxy hxy, G.hε_pos]
        · exact G.bx_not_seg e₁ (G.σ₁ G.j₁) (fun h => (hne12 h).elim) (G.hσ1_open _ ▸ G.sub_by (ho ▸ hm))
        · exact G.bx_not_seg e₁ (G.σ₁ _) (fun h => (hne12 h).elim) (G.hσ1_open _ ▸ (ho ▸ hm))
      · exact hpt_not_A1' _ (G.hεpts e₂ k) (fun s => D.hbend_not_seg e₂ e₁ hne12.symm k s hbk)
          (fun s => (D.arc e₂).hno_pt_on_seg s k) _ (h ▸ hm)
    · intro e₃ h31 h32 j₁ i₃ hb1 hm
      obtain ⟨j1', hb1', h1⟩ := hτ1_bend j₁ hb1; rw [h1] at hm
      rcases hA1'_bend_orig j1' hb1' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hbend_not_seg e₂ e₃ h32.symm k i₃ hbk (h ▸ hm)
      · exact G.ay_not_seg e₃ i₃ (fun h => (h32 h).elim) (h ▸ hm)
      · exact G.by_not_seg e₃ i₃ (fun h => (h31 h).elim) (h ▸ hm)
      · exact D.hbend_not_seg e₁ e₃ h31.symm k i₃ hbk (h ▸ hm)
    · intro e₃ h31 h32 j₂ i₃ hb2 hm
      obtain ⟨j2', hb2', h2⟩ := hτ2_bend j₂ hb2; rw [h2] at hm
      rcases hA2'_bend_orig j2' hb2' with ⟨k, hbk, h⟩ | h | h | ⟨k, hbk, h⟩
      · exact D.hbend_not_seg e₁ e₃ h31.symm k i₃ hbk (h ▸ hm)
      · exact G.ax_not_seg e₃ i₃ (fun h => (h31 h).elim) (h ▸ hm)
      · exact G.bx_not_seg e₃ i₃ (fun h => (h32 h).elim) (h ▸ hm)
      · exact D.hbend_not_seg e₂ e₃ h32.symm k i₃ hbk (h ▸ hm)
    · intro e₃ h31 h32 j₃ i₁ hb3 hm; rw [hτ1_open] at hm
      exact hpt_not_A1' _ (G.hεpts e₃ j₃) (fun s => D.hbend_not_seg e₃ e₁ h31 j₃ s hb3)
        (fun s => D.hbend_not_seg e₃ e₂ h32 j₃ s hb3) _ hm
    · intro e₃ h31 h32 j₃ i₂ hb3 hm; rw [hτ2_open] at hm
      exact hpt_not_A2' _ (G.hεpts e₃ j₃) (fun s => D.hbend_not_seg e₃ e₁ h31 j₃ s hb3)
        (fun s => D.hbend_not_seg e₃ e₂ h32 j₃ s hb3) _ hm
    · intro i₁ i₂ hne_int
      rw [hτ1_open, hτ2_open] at hne_int
      obtain ⟨_, _, _, _, _, _, _, _, htr⟩ := G.mutual_cross_suffix hne12 (τ₁ i₁) (τ₂ i₂) hne_int
      exact hlift_dir (hτ1_dir i₁) (hτ2_dir i₂) htr
    · intro e₃ h31 h32 i₃ i₁ hne_int
      rw [hτ1_open] at hne_int
      refine hlift_dir (Or.inl rfl) (hτ1_dir i₁) ?_
      rcases hseg1 (τ₁ i₁) with ⟨_, ho, c, hc, hd⟩ | ⟨_, ho, c, hc, hd⟩ | ⟨_, ho, hd⟩ | ⟨_, ho, c, hc, hd⟩ | ⟨_, s1, _, _, ho, c, hc, hd⟩
      · rw [hd, cross2_smul_right]
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ2_dir _) (D.hseg_transverse e₃ e₂ h32 i₃ (G.σ₂ _)
          (by rw [← G.hσ2_open]; exact ho ▸ hne_int)))
      · rw [hd, cross2_smul_right]
        obtain ⟨z, hz3, hz2⟩ := ho ▸ hne_int
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ2_dir G.j₂) (D.hseg_transverse e₃ e₂ h32 i₃ (G.σ₂ G.j₂)
          ⟨z, hz3, G.hσ2_open _ ▸ G.sub_ay hz2⟩))
      · rw [hd]; exact (G.trans_chordy hne12 e₃ i₃ (ho ▸ hne_int)).2
      · rw [hd, cross2_smul_right]
        obtain ⟨z, hz3, hz1⟩ := ho ▸ hne_int
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ1_dir G.j₁) (D.hseg_transverse e₃ e₁ h31 i₃ (G.σ₁ G.j₁)
          ⟨z, hz3, G.hσ1_open _ ▸ G.sub_by hz1⟩))
      · rw [hd, cross2_smul_right]
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ1_dir s1) (D.hseg_transverse e₃ e₁ h31 i₃ (G.σ₁ s1)
          (by rw [← G.hσ1_open]; exact ho ▸ hne_int)))
    · intro e₃ h31 h32 i₃ i₂ hne_int
      rw [hτ2_open] at hne_int
      refine hlift_dir (Or.inl rfl) (hτ2_dir i₂) ?_
      rcases hseg2 (τ₂ i₂) with ⟨_, ho, c, hc, hd⟩ | ⟨_, ho, c, hc, hd⟩ | ⟨_, ho, hd⟩ | ⟨_, ho, c, hc, hd⟩ | ⟨_, s2, _, _, ho, c, hc, hd⟩
      · rw [hd, cross2_smul_right]
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ1_dir _) (D.hseg_transverse e₃ e₁ h31 i₃ (G.σ₁ _)
          (by rw [← G.hσ1_open]; exact ho ▸ hne_int)))
      · rw [hd, cross2_smul_right]
        obtain ⟨z, hz3, hz1⟩ := ho ▸ hne_int
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ1_dir G.i₁) (D.hseg_transverse e₃ e₁ h31 i₃ (G.σ₁ G.i₁)
          ⟨z, hz3, G.hσ1_open _ ▸ G.sub_ax hz1⟩))
      · rw [hd]; exact (G.trans_chordx hne12 e₃ i₃ (ho ▸ hne_int)).2
      · rw [hd, cross2_smul_right]
        obtain ⟨z, hz3, hz2⟩ := ho ▸ hne_int
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ2_dir G.i₂) (D.hseg_transverse e₃ e₂ h32 i₃ (G.σ₂ G.i₂)
          ⟨z, hz3, G.hσ2_open _ ▸ G.sub_bx hz2⟩))
      · rw [hd, cross2_smul_right]
        exact mul_ne_zero hc.ne' (hlift_dir (Or.inl rfl) (G.hσ2_dir s2) (D.hseg_transverse e₃ e₂ h32 i₃ (G.σ₂ s2)
          (by rw [← G.hσ2_open]; exact ho ▸ hne_int)))
  obtain ⟨D', hD'1, hD'2, hD'other⟩ := hD'_ex
  have hcast_open : ∀ {a b : ℂ} {P Q : PolyArc a b} (h : P = Q) (i : Fin P.k),
      Q.segOpen (Equiv.cast (congrArg (fun X : PolyArc a b => Fin X.k) h) i) = P.segOpen i := by
    rintro a b P _ rfl i; rfl
  refine ⟨D', ordCrossings_lt_of_replace_two D D' e₁ e₂ hne12 hD'other ?_ ?_⟩
  · -- Mutual crossings strictly decrease: inject (A₁', A₂')-crossings into CP.erase (G.i₁, G.i₂)!
    let CP : Finset (Fin G.A₁.k × Fin G.A₂.k) :=
      Finset.univ.filter fun p => (G.A₁.segOpen p.1 ∩ G.A₂.segOpen p.2).Nonempty
    have hCP_card : CP.card = D.segCrossCount e₁ e₂ := by
      dsimp only [CP, segCrossCount]
      refine Finset.card_bij (fun p _ => (G.σ₁ p.1, G.σ₂ p.2)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; rwa [← G.hσ1_open, ← G.hσ2_open]
      · intro a _ b _ h; exact Prod.ext (G.σ₁.injective (Prod.mk.inj h).1) (G.σ₂.injective (Prod.mk.inj h).2)
      · intro q hq; refine ⟨(G.σ₁.symm q.1, G.σ₂.symm q.2), ?_, Prod.ext (G.σ₁.apply_symm_apply _) (G.σ₂.apply_symm_apply _)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rwa [G.hσ1_open, G.hσ2_open, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hcard_D' : D'.segCrossCount e₁ e₂ =
        ((Finset.univ : Finset (Fin A₁'.k × Fin A₂'.k)).filter fun p => (A₁'.segOpen p.1 ∩ A₂'.segOpen p.2).Nonempty).card := by
      let e1_eq : Fin (D'.arc e₁).k ≃ Fin B₁.k := Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'1)
      let e2_eq : Fin (D'.arc e₂).k ≃ Fin B₂.k := Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'2)
      dsimp only [segCrossCount]
      refine Finset.card_bij (fun p _ => (τ₁ (e1_eq p.1), τ₂ (e2_eq p.2))) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rwa [← hτ1_open, ← hτ2_open, show B₁.segOpen (e1_eq p.1) = (D'.arc e₁).segOpen p.1 from hcast_open hD'1 p.1,
          show B₂.segOpen (e2_eq p.2) = (D'.arc e₂).segOpen p.2 from hcast_open hD'2 p.2]
      · intro a _ b _ h
        exact Prod.ext (e1_eq.injective (τ₁.injective (Prod.mk.inj h).1))
          (e2_eq.injective (τ₂.injective (Prod.mk.inj h).2))
      · intro q hq
        refine ⟨(e1_eq.symm (τ₁.symm q.1), e2_eq.symm (τ₂.symm q.2)), ?_,
          Prod.ext (by simp) (by simp)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have h1 : (D'.arc e₁).segOpen (e1_eq.symm (τ₁.symm q.1)) = A₁'.segOpen q.1 := by
          rw [← hcast_open hD'1, show Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'1) (e1_eq.symm (τ₁.symm q.1)) = τ₁.symm q.1 from e1_eq.apply_symm_apply _,
            hτ1_open, τ₁.apply_symm_apply]
        have h2 : (D'.arc e₂).segOpen (e2_eq.symm (τ₂.symm q.2)) = A₂'.segOpen q.2 := by
          rw [← hcast_open hD'2, show Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'2) (e2_eq.symm (τ₂.symm q.2)) = τ₂.symm q.2 from e2_eq.apply_symm_apply _,
            hτ2_open, τ₂.apply_symm_apply]
        rwa [h1, h2]
    rw [hcard_D', ← hCP_card]
    have hp0_mem : (G.i₁, G.i₂) ∈ CP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨G.x,
      mem_openSegment_iff_param.mpr ⟨G.t₁, G.ht10, G.ht11, G.hx1⟩,
      mem_openSegment_iff_param.mpr ⟨G.t₂, G.ht20, G.ht21, G.hx2⟩⟩⟩
    have hlt_erase : (CP.erase (G.i₁, G.i₂)).card < CP.card := by
      rw [Finset.card_erase_of_mem hp0_mem]; have := Finset.card_pos.mpr ⟨_, hp0_mem⟩; omega
    refine lt_of_le_of_lt ?_ hlt_erase
    refine Finset.card_le_card_of_injOn
      (fun p => if h : (A₁'.segOpen p.1 ∩ A₂'.segOpen p.2).Nonempty then
        (Classical.choose (G.mutual_cross_suffix hne12 p.1 p.2 h).2.2,
         Classical.choose (Classical.choose_spec (G.mutual_cross_suffix hne12 p.1 p.2 h).2.2))
        else (G.i₁, G.i₂)) ?_ ?_
    · intro p hp
      have hne_p : (A₁'.segOpen p.1 ∩ A₂'.segOpen p.2).Nonempty := (Finset.mem_filter.mp hp).2
      dsimp only; rw [dite_eq_left hne_p]
      have hsp := Classical.choose_spec (Classical.choose_spec (G.mutual_cross_suffix hne12 p.1 p.2 hne_p).2.2)
      exact Finset.mem_erase.mpr ⟨hsp.2.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.2.2.1⟩⟩
    · intro a ha b hb heq
      have hna : (A₁'.segOpen a.1 ∩ A₂'.segOpen a.2).Nonempty := (Finset.mem_filter.mp ha).2
      have hnb : (A₁'.segOpen b.1 ∩ A₂'.segOpen b.2).Nonempty := (Finset.mem_filter.mp hb).2
      dsimp only at heq; rw [dite_eq_left hna, dite_eq_left hnb] at heq
      have hsa := G.mutual_cross_suffix hne12 a.1 a.2 hna
      have hsb := G.mutual_cross_suffix hne12 b.1 b.2 hnb
      have hspa := Classical.choose_spec (Classical.choose_spec hsa.2.2)
      have hspb := Classical.choose_spec (Classical.choose_spec hsb.2.2)
      have h1 : (Classical.choose hsa.2.2).1 = (Classical.choose hsb.2.2).1 := congr_arg Fin.val (Prod.mk.inj heq).1
      have h2 : (Classical.choose (Classical.choose_spec hsa.2.2)).1 = (Classical.choose (Classical.choose_spec hsb.2.2)).1 :=
        congr_arg Fin.val (Prod.mk.inj heq).2
      have ha1 := hsa.1; have ha2 := hsa.2.1; have hb1 := hsb.1; have hb2 := hsb.2.1
      have hpa1 := hspa.1; have hpa2 := hspa.2.1; have hpb1 := hspb.1; have hpb2 := hspb.2.1
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · -- Crossings with any 3rd edge e₃ ∉ {e₁, e₂} do not increase!
    intro e₃ h31 h32
    let e3_eq : Fin (D'.arc e₃).k ≃ Fin (D.arc e₃).k :=
      Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) (hD'other e₃ h31 h32))
    have hD'_e1 : D'.segCrossCount e₃ e₁ =
        ∑ s₃ : Fin (D.arc e₃).k, ((Finset.univ : Finset (Fin A₁'.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ A₁'.segOpen s).Nonempty).card := by
      have h := D'.segCrossCount_eq_sum_equiv e₃ e₁ A₁' (τ₁.symm.trans (Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'1.symm)))
        (fun i => by
          dsimp only [Equiv.trans_apply]
          rw [hcast_open hD'1.symm (τ₁.symm i), hτ1_open, τ₁.apply_symm_apply])
      rw [h]; refine Finset.sum_bij (fun s₃ _ => e3_eq s₃)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => e3_eq.injective heq)
        (fun s₃ _ => ⟨e3_eq.symm s₃, Finset.mem_univ _, e3_eq.apply_symm_apply _⟩)
        (fun s₃ _ => by
          congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show (D.arc e₃).segOpen (e3_eq s₃) = (D'.arc e₃).segOpen s₃ from hcast_open (hD'other e₃ h31 h32) s₃])
    have hD'_e2 : D'.segCrossCount e₃ e₂ =
        ∑ s₃ : Fin (D.arc e₃).k, ((Finset.univ : Finset (Fin A₂'.k)).filter fun s => ((D.arc e₃).segOpen s₃ ∩ A₂'.segOpen s).Nonempty).card := by
      have h := D'.segCrossCount_eq_sum_equiv e₃ e₂ A₂' (τ₂.symm.trans (Equiv.cast (congrArg (fun X : PolyArc _ _ => Fin X.k) hD'2.symm)))
        (fun i => by
          dsimp only [Equiv.trans_apply]
          rw [hcast_open hD'2.symm (τ₂.symm i), hτ2_open, τ₂.apply_symm_apply])
      rw [h]; refine Finset.sum_bij (fun s₃ _ => e3_eq s₃)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => e3_eq.injective heq)
        (fun s₃ _ => ⟨e3_eq.symm s₃, Finset.mem_univ _, e3_eq.apply_symm_apply _⟩)
        (fun s₃ _ => by
          congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show (D.arc e₃).segOpen (e3_eq s₃) = (D'.arc e₃).segOpen s₃ from hcast_open (hD'other e₃ h31 h32) s₃])
    rw [hD'_e1, hD'_e2, D.segCrossCount_eq_sum_equiv e₃ e₁ G.A₁ G.σ₁ G.hσ1_open,
      D.segCrossCount_eq_sum_equiv e₃ e₂ G.A₂ G.σ₂ G.hσ2_open, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s₃ _ => G.third_edge_seg_le hne12 e₃ h31 h32 s₃

/-- **Full Crossing Lemma for `GoodDrawing`:**
For any `GoodDrawing V H` with `6 * |V| ≤ |E|`, we have
`|E|³ / (72 * |V|²) ≤ D.ordCrossings / 2`. -/
private theorem crossing_lemma {V : Finset ℂ} {H : SimpleGraph V}
    (D : GoodDrawing V H) (hE : 6 * V.card ≤ Fintype.card (CanonEdge H)) :
    ((Fintype.card (CanonEdge H) : ℝ) ^ 3) / (72 * (V.card : ℝ) ^ 2) ≤
      (D.ordCrossings : ℝ) / 2 := by
  have hmin_ex : ∃ Dstar : GoodDrawing V H, Dstar.ordCrossings ≤ D.ordCrossings ∧
      ∀ D' : GoodDrawing V H, Dstar.ordCrossings ≤ D'.ordCrossings := by
    let P : ℕ → Prop := fun m => ∃ D' : GoodDrawing V H, D'.ordCrossings = m
    have hP : ∃ m, P m := ⟨D.ordCrossings, D, rfl⟩
    obtain ⟨Dstar, hDstar⟩ := Nat.find_spec hP
    exact ⟨Dstar, hDstar ▸ Nat.find_min' hP ⟨D, rfl⟩, fun D' => hDstar ▸ Nat.find_min' hP ⟨D', rfl⟩⟩
  obtain ⟨Dstar, hle, hmin⟩ := hmin_ex
  have hno_adj : ∀ (e₁ e₂ : CanonEdge H), e₁ ≠ e₂ → 0 < Dstar.segCrossCount e₁ e₂ →
      e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2 := by
    intro e₁ e₂ hne hpos; by_contra hadj
    have hadj' : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 ∨ e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2 := by tauto
    obtain ⟨D', hlt⟩ := Dstar.exists_smaller_of_adj_crossing e₁ e₂ hne hpos hadj'
    have := hmin D'; omega
  have hcr := Dstar.crossing_lemma_of_no_adj hno_adj hE
  have hleR : (Dstar.ordCrossings : ℝ) ≤ (D.ordCrossings : ℝ) := by exact_mod_cast hle
  linarith

end GoodDrawing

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
