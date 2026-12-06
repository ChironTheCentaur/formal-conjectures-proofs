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

open Filter

namespace Erdos670

/-- A finite set $A$ of points has *separated distances* if all its pairwise distances differ
by at least $1$: for any two different unordered pairs $\{a, b\} \neq \{c, e\}$ of distinct
points of $A$, we have $\lvert d(a, b) - d(c, e)\rvert \geq 1$. -/
def HasSeparatedDistances {X : Type*} [MetricSpace X] (A : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a ≠ b → c ≠ e → s(a, b) ≠ s(c, e) →
    1 ≤ |dist a b - dist c e|

/-! ### Part 1: One-dimensional lower bound (`erdos_670.variants.dim_one`) -/

private lemma hasSeparatedDistances_image_of_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [DecidableEq Y] {A : Finset X} (hA : HasSeparatedDistances A) {f : X → Y}
    (hf : ∀ x y, dist (f x) (f y) = dist x y) :
    HasSeparatedDistances (A.image f) := by
  intro a' ha' b' hb' c' hc' e' he' hab hce hne
  rcases Finset.mem_image.1 ha' with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.1 hb' with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.1 hc' with ⟨c, hc, rfl⟩
  rcases Finset.mem_image.1 he' with ⟨e, he, rfl⟩
  have hab' : a ≠ b := fun h => hab (congrArg f h)
  have hce' : c ≠ e := fun h => hce (congrArg f h)
  have hne' : s(a, b) ≠ s(c, e) := by
    intro h
    apply hne
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  rw [hf a b, hf c e]
  exact hA a ha b hb c hc e he hab' hce' hne'

private lemma dist_euclideanFin1 (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = dist (x.ofLp 0) (y.ofLp 0) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]

private lemma one_le_dist_of_card_ge_three {X : Type*} [MetricSpace X] {A : Finset X}
    (hA : HasSeparatedDistances A) (hcard : 3 ≤ A.card) {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    1 ≤ dist x y := by
  classical
  have h1 : 1 ≤ ((A.erase x).erase y).card := by
    have hmem : y ∈ A.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem hx]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  have hzy : z ≠ y := (Finset.mem_erase.1 hz).1
  have hz' : z ∈ A.erase x := (Finset.mem_erase.1 hz).2
  have hzx : z ≠ x := (Finset.mem_erase.1 hz').1
  have hzA : z ∈ A := (Finset.mem_erase.1 hz').2
  have hne : s(x, z) ≠ s(y, z) := by
    intro heq
    rcases Sym2.eq_iff.1 heq with ⟨h1', _⟩ | ⟨h1', _⟩
    · exact hxy h1'
    · exact hzx h1'.symm
  have hsep := hA x hx z hzA y hy z hzA hzx.symm hzy.symm hne
  exact le_trans hsep (abs_dist_sub_le x y z)

private lemma sum_Icc_sub_eq (W : ℕ) :
    ∑ j ∈ Finset.Icc 1 W, ((W : ℝ) + 1 - (j : ℝ)) = (W : ℝ) * ((W : ℝ) + 1) / 2 := by
  induction W with
  | zero => simp
  | succ W ih =>
    have hmem : W + 1 ∉ Finset.Icc 1 W := by simp
    have hIcc : Finset.Icc 1 (W + 1) = insert (W + 1) (Finset.Icc 1 W) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hmem]
    have hsplit :
        ∑ j ∈ Finset.Icc 1 W, (((W + 1 : ℕ) : ℝ) + 1 - (j : ℝ)) =
          (∑ j ∈ Finset.Icc 1 W, ((W : ℝ) + 1 - (j : ℝ))) +
          ∑ _j ∈ Finset.Icc 1 W, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsplit, ih, Finset.sum_const, Nat.card_Icc]
    push_cast
    ring

private lemma dim_one_window_bound {B : Finset ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hB_sep : HasSeparatedDistances B) (hB_card : 3 ≤ B.card)
    (hB_mem : ∀ x ∈ B, 0 ≤ x ∧ x ≤ L) {W : ℕ} (hW : 1 ≤ W) :
    (B.card : ℝ) ^ 2 * (W : ℝ) ≤ (L + (W : ℝ) + 1) * ((B.card : ℝ) + (W : ℝ) + 1) := by
  classical
  let K : Finset ℤ := Finset.Icc (-(W : ℤ)) ⌊L⌋
  let P : ℤ → ℝ → Prop := fun k x => (k : ℝ) ≤ x ∧ x < (k : ℝ) + (W : ℝ)
  let c : ℤ → ℕ := fun k => (B.filter (P k)).card
  have hK_card : (K.card : ℝ) ≤ L + (W : ℝ) + 1 := by
    have hfl0 : (0 : ℤ) ≤ ⌊L⌋ := Int.floor_nonneg.2 hL
    have hcard : K.card = (⌊L⌋ + 1 - (-(W : ℤ))).toNat := by
      simp [K]
    have hnonneg : 0 ≤ ⌊L⌋ + 1 - (-(W : ℤ)) := by omega
    have hcast : (K.card : ℝ) = ((⌊L⌋ + 1 - (-(W : ℤ)) : ℤ) : ℝ) := by
      rw [hcard, ← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    rw [hcast]
    push_cast
    linarith [Int.floor_le L]
  have hwin_x : ∀ x ∈ B, (K.filter (fun k => P k x)).card = W := by
    intro x hx
    obtain ⟨hx0, hxL⟩ := hB_mem x hx
    have hfl0 : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.2 hx0
    have hflL : ⌊x⌋ ≤ ⌊L⌋ := Int.floor_mono hxL
    have hset : K.filter (fun k => P k x) = Finset.Icc (⌊x⌋ - (W : ℤ) + 1) ⌊x⌋ := by
      ext k
      simp only [K, P, Finset.mem_filter, Finset.mem_Icc]
      have h1 : (k : ℝ) ≤ x ↔ k ≤ ⌊x⌋ := Int.le_floor.symm
      have h2 : x < (k : ℝ) + (W : ℝ) ↔ ⌊x⌋ < k + (W : ℤ) := by
        have : (k : ℝ) + (W : ℝ) = ((k + (W : ℤ) : ℤ) : ℝ) := by push_cast; ring
        rw [this, ← Int.floor_lt]
      rw [h1, h2]
      omega
    rw [hset, Int.card_Icc]
    have : ⌊x⌋ + 1 - (⌊x⌋ - (W : ℤ) + 1) = (W : ℤ) := by omega
    rw [this]
    exact Int.toNat_natCast W
  have hsum1 : ∑ k ∈ K, c k = B.card * W := by
    calc ∑ k ∈ K, c k
        = ∑ k ∈ K, ∑ x ∈ B, if P k x then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [c, Finset.card_filter]
      _ = ∑ x ∈ B, ∑ k ∈ K, if P k x then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ B, (K.filter (fun k => P k x)).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [Finset.card_filter]
      _ = ∑ _x ∈ B, W := Finset.sum_congr rfl hwin_x
      _ = B.card * W := by simp
  have hCS : ((B.card : ℝ) * (W : ℝ)) ^ 2 ≤ (K.card : ℝ) * ∑ k ∈ K, (c k : ℝ) ^ 2 := by
    have h1 : (∑ k ∈ K, (c k : ℝ)) = (B.card : ℝ) * (W : ℝ) := by
      exact_mod_cast hsum1
    rw [← h1]
    exact sq_sum_le_card_mul_sum_sq
  -- Second moment decomposition
  have hsum2_eq :
      ∑ k ∈ K, (c k) ^ 2 =
        ∑ p ∈ B ×ˢ B, (K.filter (fun k => P k p.1 ∧ P k p.2)).card := by
    calc ∑ k ∈ K, (c k) ^ 2
        = ∑ k ∈ K, ((B ×ˢ B).filter (fun p => P k p.1 ∧ P k p.2)).card := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, ← Finset.card_product]
          congr 1
          ext p
          simp [Finset.mem_filter, Finset.mem_product]
          tauto
      _ = ∑ k ∈ K, ∑ p ∈ B ×ˢ B, if P k p.1 ∧ P k p.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [Finset.card_filter]
      _ = ∑ p ∈ B ×ˢ B, ∑ k ∈ K, if P k p.1 ∧ P k p.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ B ×ˢ B, (K.filter (fun k => P k p.1 ∧ P k p.2)).card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [Finset.card_filter]
  let fpair : ℝ × ℝ → ℕ := fun p => (K.filter (fun k => P k p.1 ∧ P k p.2)).card
  let D_eq := (B ×ˢ B).filter (fun p => p.1 = p.2)
  let D_lt := (B ×ˢ B).filter (fun p => p.1 < p.2)
  let D_gt := (B ×ˢ B).filter (fun p => p.2 < p.1)
  have hpart : ∑ p ∈ B ×ˢ B, fpair p =
      (∑ p ∈ D_eq, fpair p) + (∑ p ∈ D_lt, fpair p) + (∑ p ∈ D_gt, fpair p) := by
    have hdisj1 : Disjoint D_eq D_lt := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; linarith
    have hdisj2 : Disjoint (D_eq ∪ D_lt) D_gt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [D_eq, D_lt, D_gt, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      rcases hp1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [hp2.2]
    have hunion : B ×ˢ B = (D_eq ∪ D_lt) ∪ D_gt := by
      ext p
      simp only [D_eq, D_lt, D_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inr ⟨hp, h⟩)
        · exact Or.inl (Or.inl ⟨hp, h⟩)
        · exact Or.inr ⟨hp, h⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hdiag : ∑ p ∈ D_eq, fpair p = B.card * W := by
    have hbij : ∑ p ∈ D_eq, fpair p = ∑ x ∈ B, fpair (x, x) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
      · intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_filter.1 hp1).2
        have h2 := (Finset.mem_filter.1 hp2).2
        exact Prod.ext heq (by rw [← h1, ← h2, heq])
      · intro x hx
        exact ⟨(x, x), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hx⟩, rfl⟩, rfl⟩
      · intro p hp
        have h1 : p.1 = p.2 := (Finset.mem_filter.1 hp).2
        rcases p with ⟨x, y⟩
        dsimp only at h1 ⊢
        rw [h1]
    rw [hbij]
    calc ∑ x ∈ B, fpair (x, x)
        = ∑ x ∈ B, (K.filter (fun k => P k x)).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [fpair]
      _ = ∑ _x ∈ B, W := Finset.sum_congr rfl hwin_x
      _ = B.card * W := by simp
  have hsymm : ∑ p ∈ D_gt, fpair p = ∑ p ∈ D_lt, fpair p := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hmem, hlt⟩
      rcases Finset.mem_product.1 hmem with ⟨h1, h2⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, h1⟩, hlt⟩
    · intro p1 _ p2 _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext h2 h1
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hmem, hlt⟩
      rcases Finset.mem_product.1 hmem with ⟨h1, h2⟩
      exact ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, h1⟩, hlt⟩, rfl⟩
    · intro p _
      simp only [fpair]
      congr 1
      ext k
      simp [and_comm]
  let S := D_lt.filter (fun p => p.2 - p.1 < (W : ℝ))
  have hlt_eq_S : ∑ p ∈ D_lt, fpair p = ∑ p ∈ S, fpair p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hpS
    have hge : (W : ℝ) ≤ p.2 - p.1 := by
      by_contra hlt
      push Not at hlt
      exact hpS (Finset.mem_filter.2 ⟨hp, hlt⟩)
    simp only [fpair, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hP
    linarith [hP.1.1, hP.2.2]
  have hpair_le : ∀ p ∈ S, (fpair p : ℝ) ≤ (W : ℝ) + 1 - (p.2 - p.1) := by
    intro p hp
    have hltW : p.2 - p.1 < (W : ℝ) := (Finset.mem_filter.1 hp).2
    have hsub : K.filter (fun k => P k p.1 ∧ P k p.2) ⊆
        Finset.Icc (⌊p.2⌋ - (W : ℤ) + 1) ⌊p.1⌋ := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, P] at hk ⊢
      have h1 : k ≤ ⌊p.1⌋ := Int.le_floor.2 hk.2.1.1
      have h2 : ⌊p.2⌋ < k + (W : ℤ) := by
        rw [Int.floor_lt]
        push_cast
        exact hk.2.2.2
      omega
    have hcard_le : (fpair p : ℝ) ≤ ((Finset.Icc (⌊p.2⌋ - (W : ℤ) + 1) ⌊p.1⌋).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans hcard_le ?_
    by_cases hle : ⌊p.2⌋ - (W : ℤ) + 1 ≤ ⌊p.1⌋
    · have hnonneg : 0 ≤ ⌊p.1⌋ + 1 - (⌊p.2⌋ - (W : ℤ) + 1) := by omega
      have hcast : ((Finset.Icc (⌊p.2⌋ - (W : ℤ) + 1) ⌊p.1⌋).card : ℝ) =
          ((⌊p.1⌋ + 1 - (⌊p.2⌋ - (W : ℤ) + 1) : ℤ) : ℝ) := by
        rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
      rw [hcast]
      push_cast
      have hf1 : (⌊p.1⌋ : ℝ) ≤ p.1 := Int.floor_le p.1
      have hf2 : p.2 - 1 < (⌊p.2⌋ : ℝ) := Int.sub_one_lt_floor p.2
      linarith
    · have hempty : Finset.Icc (⌊p.2⌋ - (W : ℤ) + 1) ⌊p.1⌋ = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      linarith
  -- Inject S into Finset.Icc 1 W via p ↦ ⌊p.2 - p.1⌋₊
  have hS_sum : ∑ p ∈ S, (fpair p : ℝ) ≤ (W : ℝ) * ((W : ℝ) + 1) / 2 := by
    calc ∑ p ∈ S, (fpair p : ℝ)
        ≤ ∑ p ∈ S, ((W : ℝ) + 1 - (p.2 - p.1)) := Finset.sum_le_sum hpair_le
      _ ≤ ∑ p ∈ S, ((W : ℝ) + 1 - (Nat.floor (p.2 - p.1) : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlt : p.1 < p.2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
          have hfl := Nat.floor_le (sub_nonneg.2 hlt.le)
          linarith
      _ = ∑ j ∈ S.image (fun p => Nat.floor (p.2 - p.1)), ((W : ℝ) + 1 - (j : ℝ)) := by
          symm
          refine Finset.sum_image ?_
          intro p hp q hq heq
          have hpD := (Finset.mem_filter.1 hp).1
          have hqD := (Finset.mem_filter.1 hq).1
          have hp_lt : p.1 < p.2 := (Finset.mem_filter.1 hpD).2
          have hq_lt : q.1 < q.2 := (Finset.mem_filter.1 hqD).2
          rcases Finset.mem_product.1 (Finset.mem_filter.1 hpD).1 with ⟨hp1, hp2⟩
          rcases Finset.mem_product.1 (Finset.mem_filter.1 hqD).1 with ⟨hq1, hq2⟩
          have habs : |(p.2 - p.1) - (q.2 - q.1)| < 1 := by
            dsimp only at heq
            have h1 := Nat.floor_le (sub_nonneg.2 hp_lt.le)
            have h2 := Nat.lt_floor_add_one (p.2 - p.1)
            have h3 := Nat.floor_le (sub_nonneg.2 hq_lt.le)
            have h4 := Nat.lt_floor_add_one (q.2 - q.1)
            rw [heq] at h1 h2
            rw [abs_lt]
            constructor <;> linarith
          have hs_eq : s(p.1, p.2) = s(q.1, q.2) := by
            by_contra hne
            have hsep := hB_sep p.1 hp1 p.2 hp2 q.1 hq1 q.2 hq2 hp_lt.ne hq_lt.ne hne
            have hd1 : dist p.1 p.2 = p.2 - p.1 := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.2 hp_lt)]; ring
            have hd2 : dist q.1 q.2 = q.2 - q.1 := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq_lt)]; ring
            rw [hd1, hd2] at hsep
            linarith
          rcases Sym2.eq_iff.1 hs_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1 h2
          · linarith
      _ ≤ ∑ j ∈ Finset.Icc 1 W, ((W : ℝ) + 1 - (j : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro j hj
            rcases Finset.mem_image.1 hj with ⟨p, hp, rfl⟩
            have hpD := (Finset.mem_filter.1 hp).1
            have hpW : p.2 - p.1 < (W : ℝ) := (Finset.mem_filter.1 hp).2
            have hp_lt : p.1 < p.2 := (Finset.mem_filter.1 hpD).2
            rcases Finset.mem_product.1 (Finset.mem_filter.1 hpD).1 with ⟨hp1, hp2⟩
            have hdist1 : 1 ≤ p.2 - p.1 := by
              have h1 := one_le_dist_of_card_ge_three hB_sep hB_card hp1 hp2 hp_lt.ne
              rw [Real.dist_eq, abs_of_neg (sub_neg.2 hp_lt)] at h1
              linarith
            simp only [Finset.mem_Icc]
            constructor
            · exact Nat.le_floor (by simpa using hdist1)
            · exact le_of_lt ((Nat.floor_lt (sub_nonneg.2 hp_lt.le)).2 hpW)
          · intro j hj _
            simp only [Finset.mem_Icc] at hj
            have : (j : ℝ) ≤ (W : ℝ) := Nat.cast_le.2 hj.2
            linarith
      _ = (W : ℝ) * ((W : ℝ) + 1) / 2 := sum_Icc_sub_eq W
  have hsum2_le : ∑ k ∈ K, (c k : ℝ) ^ 2 ≤ (W : ℝ) * ((B.card : ℝ) + (W : ℝ) + 1) := by
    have hcast : ∑ k ∈ K, (c k : ℝ) ^ 2 =
        (B.card : ℝ) * (W : ℝ) + 2 * ∑ p ∈ S, (fpair p : ℝ) := by
      have hnat : ∑ k ∈ K, (c k) ^ 2 = B.card * W + 2 * ∑ p ∈ S, fpair p := by
        rw [hsum2_eq, hpart, hdiag, hsymm, hlt_eq_S]
        ring
      exact_mod_cast hnat
    rw [hcast]
    nlinarith
  have hsum2_nonneg : 0 ≤ ∑ k ∈ K, (c k : ℝ) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hW)
  have hprod : ((B.card : ℝ) * (W : ℝ)) ^ 2 ≤
      (L + (W : ℝ) + 1) * ((W : ℝ) * ((B.card : ℝ) + (W : ℝ) + 1)) := by
    calc ((B.card : ℝ) * (W : ℝ)) ^ 2
        ≤ (K.card : ℝ) * ∑ k ∈ K, (c k : ℝ) ^ 2 := hCS
      _ ≤ (L + (W : ℝ) + 1) * ∑ k ∈ K, (c k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hK_card hsum2_nonneg
      _ ≤ (L + (W : ℝ) + 1) * ((W : ℝ) * ((B.card : ℝ) + (W : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum2_le (by linarith)
  nlinarith

/--
Erdős [Er97f] proved the claim when $d = 1$: if $A\subseteq \mathbb{R}$ is a set of $n$ points
such that all pairwise distances differ by at least $1$, then the diameter of $A$ is at least
$(1+o(1))n^2$.
-/
theorem erdos_670.variants.dim_one :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n → HasSeparatedDistances A →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) := by
  classical
  intro ε hε
  let S0 : ℕ := max 4 (Nat.ceil (8 / ε))
  refine Filter.eventually_atTop.2 ⟨S0 ^ 2, ?_⟩
  intro n hn A hA_card hA_sep
  set s : ℕ := Nat.sqrt n
  have hs_ge_S0 : S0 ≤ s := by
    have h1 : S0 = Nat.sqrt (S0 ^ 2) := by rw [sq, Nat.sqrt_eq]
    rw [h1]
    exact Nat.sqrt_le_sqrt hn
  have hs4 : 4 ≤ s := le_trans (le_max_left _ _) hs_ge_S0
  have hs_eps : (8 : ℝ) / ε ≤ (s : ℝ) := by
    refine le_trans (Nat.le_ceil (8 / ε)) ?_
    exact_mod_cast le_trans (le_max_right _ _) hs_ge_S0
  have hs_sq : s ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have hn16 : 16 ≤ n := by nlinarith
  have hn3 : 3 ≤ n := by omega
  -- Project A to ℝ and shift its minimum to 0
  let proj : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x.ofLp 0
  have hproj_iso : ∀ x y, dist (proj x) (proj y) = dist x y := fun x y => (dist_euclideanFin1 x y).symm
  have hproj_inj : Function.Injective proj := by
    intro x y hxy
    have h0 : dist x y = 0 := by rw [← hproj_iso, hxy, dist_self]
    exact dist_eq_zero.1 h0
  let B0 : Finset ℝ := A.image proj
  have hB0_card : B0.card = n := by
    rw [Finset.card_image_of_injective _ hproj_inj, hA_card]
  have hB0_nonempty : B0.Nonempty := Finset.card_pos.1 (by omega)
  let xmin : ℝ := B0.min' hB0_nonempty
  have hxmin_mem : xmin ∈ B0 := Finset.min'_mem B0 hB0_nonempty
  let shift : ℝ → ℝ := fun x => x - xmin
  have hshift_iso : ∀ x y, dist (shift x) (shift y) = dist x y := fun x y => by
    simp [shift, Real.dist_eq]
  have hshift_inj : Function.Injective shift := fun x y h => by
    dsimp [shift] at h; linarith
  let B : Finset ℝ := B0.image shift
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ hshift_inj, hB0_card]
  have hB_sep : HasSeparatedDistances B :=
    hasSeparatedDistances_image_of_isometry
      (hasSeparatedDistances_image_of_isometry hA_sep hproj_iso) hshift_iso
  set L : ℝ := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1)))
  have hL_nonneg : 0 ≤ L := Metric.diam_nonneg
  have hB_mem : ∀ x ∈ B, 0 ≤ x ∧ x ≤ L := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
    have hy_ge : xmin ≤ y := Finset.min'_le B0 y hy
    constructor
    · dsimp [shift]; linarith
    · rcases Finset.mem_image.1 hy with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.1 hxmin_mem with ⟨a0, ha0, ha0_eq⟩
      have hdist : shift (proj a) = dist a a0 := by
        rw [← hproj_iso, Real.dist_eq, ha0_eq, abs_of_nonneg (by linarith)]
      rw [hdist]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ha ha0
  -- Apply sliding window bound with W = n * s
  set W : ℕ := n * s
  have hW_ge1 : 1 ≤ W := Nat.mul_pos (by omega) (by omega)
  have hbound := dim_one_window_bound hL_nonneg hB_sep (by omega) hB_mem hW_ge1
  rw [hB_card] at hbound
  -- Deduce (1 - ε) * n^2 ≤ L from n^2 * W ≤ (L + W + 1) * (n + W + 1)
  have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hsr : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
  have hssq : (s : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hs_sq
  have hW_cast : (W : ℝ) = (n : ℝ) * (s : ℝ) := by push_cast [W]; ring
  have h8 : (8 : ℝ) ≤ ε * (s : ℝ) := by
    have := mul_le_mul_of_nonneg_left hs_eps hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hpos_den : (0 : ℝ) < (n : ℝ) + (W : ℝ) + 1 := by nlinarith
  have hkey : ((1 - ε) * (n : ℝ) ^ 2 + (W : ℝ) + 1) * ((n : ℝ) + (W : ℝ) + 1) ≤
      (n : ℝ) ^ 2 * (W : ℝ) := by
    have hdiff : (n : ℝ) ^ 2 * (W : ℝ) -
        ((1 - ε) * (n : ℝ) ^ 2 + (W : ℝ) + 1) * ((n : ℝ) + (W : ℝ) + 1) =
        ε * (n : ℝ) ^ 2 * (W : ℝ) - (1 - ε) * (n : ℝ) ^ 2 * ((n : ℝ) + 1) -
          ((W : ℝ) + 1) * ((n : ℝ) + (W : ℝ) + 1) := by ring
    have h1 : (1 - ε) * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 3 := by
      have ha : (1 - ε) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
      have hc : (1 - ε) * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right ha (by linarith)
      nlinarith [sq_nonneg (n : ℝ)]
    have h2 : ((W : ℝ) + 1) * ((n : ℝ) + (W : ℝ) + 1) ≤ 6 * (n : ℝ) ^ 3 := by
      have hW_ge_n : (n : ℝ) ≤ (W : ℝ) := by rw [hW_cast]; nlinarith
      have hW_ge_1 : (1 : ℝ) ≤ (W : ℝ) := by linarith
      have hW_sq : (W : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        rw [hW_cast]
        nlinarith [sq_nonneg (n : ℝ)]
      nlinarith
    have h3 : 8 * (n : ℝ) ^ 3 ≤ ε * (n : ℝ) ^ 2 * (W : ℝ) := by
      rw [hW_cast]
      have hcube : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      nlinarith
    linarith
  nlinarith

/-! ### Part 2: Counterexample to dimension-uniform bound (`erdos_670.variants.uniform_in_dim`) -/

/-! #### Part 2A: Ruzsa's Sidon set modulo `p * (p - 1)` -/

private def cyclicDist (m : ℕ) (x y : ZMod m) : ℕ :=
  min (x - y).val (y - x).val

private lemma cyclicDist_comm (m : ℕ) (x y : ZMod m) :
    cyclicDist m x y = cyclicDist m y x := by
  simp [cyclicDist, min_comm]

private lemma cyclicDist_pos_of_ne {m : ℕ} [NeZero m] {x y : ZMod m} (hxy : x ≠ y) :
    1 ≤ cyclicDist m x y := by
  have h1 : (x - y).val ≠ 0 := by
    intro h
    exact hxy (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h))
  have h2 : (y - x).val ≠ 0 := by
    intro h
    exact hxy (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm
  simp only [cyclicDist]
  omega

private lemma cyclicDist_le_half {m h : ℕ} (hm : m = 2 * h) [NeZero m] (x y : ZMod m) :
    cyclicDist m x y ≤ h := by
  by_cases hxy : x = y
  · subst hxy; simp [cyclicDist]
  · have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    have hneg : y - x = -(x - y) := by ring
    have hsum : (x - y).val + (y - x).val = m := by
      rw [hneg, ZMod.neg_val]
      simp [hne]
      have hlt : (x - y).val < m := ZMod.val_lt (x - y)
      omega
    simp only [cyclicDist]
    omega

private lemma sub_eq_or_eq_neg_of_cyclicDist_eq {m : ℕ} [NeZero m] {x₁ y₁ x₂ y₂ : ZMod m}
    (h : cyclicDist m x₁ y₁ = cyclicDist m x₂ y₂) :
    x₁ - y₁ = x₂ - y₂ ∨ x₁ - y₁ = y₂ - x₂ := by
  have hneg1 : y₁ - x₁ = -(x₁ - y₁) := by ring
  have hneg2 : y₂ - x₂ = -(x₂ - y₂) := by ring
  simp only [cyclicDist] at h
  rcases min_cases (x₁ - y₁).val (y₁ - x₁).val with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases min_cases (x₂ - y₂).val (y₂ - x₂).val with ⟨h2, _⟩ | ⟨h2, _⟩
  · left; exact ZMod.val_injective m (by omega)
  · right; exact ZMod.val_injective m (by omega)
  · right
    have heq : y₁ - x₁ = x₂ - y₂ := ZMod.val_injective m (by omega)
    linear_combination -heq
  · left
    have heq : y₁ - x₁ = y₂ - x₂ := ZMod.val_injective m (by omega)
    linear_combination -heq

private def ruzsaPt (p : ℕ) (g : (ZMod p)ˣ) (a : Fin (p - 1)) : ZMod (p * (p - 1)) :=
  (((p : ℤ) * (a.1 : ℤ) + (1 - (p : ℤ)) * (((g ^ a.1 : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℤ) :
    ZMod (p * (p - 1)))

private lemma ruzsaPt_mod_p {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (a : Fin (p - 1)) :
    ZMod.castHom (dvd_mul_right p (p - 1)) (ZMod p) (ruzsaPt p g a) =
      ((g ^ a.1 : (ZMod p)ˣ) : ZMod p) := by
  rw [ruzsaPt, map_intCast]
  simp

private lemma ruzsaPt_mod_pm1 {p : ℕ} (hp : 2 ≤ p) (g : (ZMod p)ˣ) (a : Fin (p - 1)) :
    ZMod.castHom (dvd_mul_left (p - 1) p) (ZMod (p - 1)) (ruzsaPt p g a) =
      (a.1 : ZMod (p - 1)) := by
  have hp1 : (p : ZMod (p - 1)) = 1 := by
    have hsplit : p = (p - 1) + 1 := by omega
    have hcast : (p : ZMod (p - 1)) = ((p - 1 + 1 : ℕ) : ZMod (p - 1)) := congrArg Nat.cast hsplit
    rw [hcast, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
  rw [ruzsaPt, map_intCast]
  simp [hp1]

private lemma ruzsaPt_injective {p : ℕ} (hp : 2 ≤ p) (g : (ZMod p)ˣ) :
    Function.Injective (ruzsaPt p g) := by
  intro a b hab
  have h1 := congrArg (ZMod.castHom (dvd_mul_left (p - 1) p) (ZMod (p - 1))) hab
  rw [ruzsaPt_mod_pm1 hp, ruzsaPt_mod_pm1 hp] at h1
  have : NeZero (p - 1) := ⟨by omega⟩
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hval
  exact Fin.ext hval

private lemma ruzsaPt_sub_injective {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) {g : (ZMod p)ˣ}
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g)
    {a b c e : Fin (p - 1)} (hab : a ≠ b)
    (heq : ruzsaPt p g a - ruzsaPt p g b = ruzsaPt p g c - ruzsaPt p g e) :
    a = c ∧ b = e := by
  have : NeZero (p - 1) := ⟨by omega⟩
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  -- Reduce mod (p - 1)
  have hmod1 : (a.1 : ZMod (p - 1)) - (b.1 : ZMod (p - 1)) =
      (c.1 : ZMod (p - 1)) - (e.1 : ZMod (p - 1)) := by
    have := congrArg (ZMod.castHom (dvd_mul_left (p - 1) p) (ZMod (p - 1))) heq
    simpa only [map_sub, ruzsaPt_mod_pm1 hp] using this
  have hmodeq : (a.1 : ℤ) - (b.1 : ℤ) ≡ (c.1 : ℤ) - (e.1 : ℤ) [ZMOD (orderOf g : ℤ)] := by
    rw [hord, ← ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_sub, Int.cast_natCast] using hmod1
  have hpow_eq : g ^ ((a.1 : ℤ) - (b.1 : ℤ)) = g ^ ((c.1 : ℤ) - (e.1 : ℤ)) :=
    zpow_eq_zpow_iff_modEq.2 hmodeq
  have hu_ne : g ^ ((a.1 : ℤ) - (b.1 : ℤ)) ≠ 1 := by
    intro h1
    have hm0 : (a.1 : ℤ) - (b.1 : ℤ) ≡ (0 : ℤ) [ZMOD (orderOf g : ℤ)] := by
      have : g ^ ((a.1 : ℤ) - (b.1 : ℤ)) = g ^ (0 : ℤ) := by simpa using h1
      exact zpow_eq_zpow_iff_modEq.1 this
    rw [hord, ← ZMod.intCast_eq_intCast_iff] at hm0
    have ha_eq_b : (a.1 : ZMod (p - 1)) = (b.1 : ZMod (p - 1)) := by
      have : (a.1 : ZMod (p - 1)) - (b.1 : ZMod (p - 1)) = 0 := by
        simpa [Int.cast_sub, Int.cast_natCast] using hm0
      exact sub_eq_zero.1 this
    have hval := congrArg ZMod.val ha_eq_b
    rw [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hval
    exact hab (Fin.ext hval)
  -- Reduce mod p
  have hmodp :
      ((g ^ a.1 : (ZMod p)ˣ) : ZMod p) - ((g ^ b.1 : (ZMod p)ˣ) : ZMod p) =
      ((g ^ c.1 : (ZMod p)ˣ) : ZMod p) - ((g ^ e.1 : (ZMod p)ˣ) : ZMod p) := by
    have := congrArg (ZMod.castHom (dvd_mul_right p (p - 1)) (ZMod p)) heq
    simpa only [map_sub, ruzsaPt_mod_p] using this
  set u : (ZMod p)ˣ := g ^ ((a.1 : ℤ) - (b.1 : ℤ))
  have ha_fac : g ^ a.1 = g ^ b.1 * u := by
    rw [← zpow_natCast g a.1, ← zpow_natCast g b.1, ← zpow_add]
    congr 1; ring
  have hc_fac : g ^ c.1 = g ^ e.1 * u := by
    rw [← zpow_natCast g c.1, ← zpow_natCast g e.1, hpow_eq, ← zpow_add]
    congr 1; ring
  have hmul : (((g ^ b.1 : (ZMod p)ˣ) : ZMod p) - ((g ^ e.1 : (ZMod p)ˣ) : ZMod p)) *
      ((u : ZMod p) - 1) = 0 := by
    rw [ha_fac, hc_fac] at hmodp
    simp only [Units.val_mul] at hmodp
    linear_combination hmodp
  have hu_sub_ne : ((u : ZMod p) - 1) ≠ 0 := by
    intro h0
    exact hu_ne (Units.ext (sub_eq_zero.1 h0))
  have hgb_ge : ((g ^ b.1 : (ZMod p)ˣ) : ZMod p) = ((g ^ e.1 : (ZMod p)ˣ) : ZMod p) :=
    sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hu_sub_ne)
  have hgb_ge_u : g ^ b.1 = g ^ e.1 := Units.ext hgb_ge
  have hbe_mod : (b.1 : ℤ) ≡ (e.1 : ℤ) [ZMOD (orderOf g : ℤ)] :=
    zpow_eq_zpow_iff_modEq.1 (by simpa using hgb_ge_u)
  rw [hord, ← ZMod.intCast_eq_intCast_iff] at hbe_mod
  have hb_eq_e : b = e := by
    have hval := congrArg ZMod.val (by simpa using hbe_mod : (b.1 : ZMod (p - 1)) = (e.1 : ZMod (p - 1)))
    rw [ZMod.val_natCast_of_lt b.2, ZMod.val_natCast_of_lt e.2] at hval
    exact Fin.ext hval
  subst hb_eq_e
  have hac_mod : (a.1 : ZMod (p - 1)) = (c.1 : ZMod (p - 1)) :=
    sub_left_inj.1 hmod1
  have ha_eq_c : a = c := by
    have hval := congrArg ZMod.val hac_mod
    rw [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt c.2] at hval
    exact Fin.ext hval
  exact ⟨ha_eq_c, rfl⟩

private lemma ruzsaPt_cyclicDist_ne {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) {g : (ZMod p)ˣ}
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g)
    {a b c e : Fin (p - 1)} (hab : a ≠ b) (hne : s(a, b) ≠ s(c, e)) :
    cyclicDist (p * (p - 1)) (ruzsaPt p g a) (ruzsaPt p g b) ≠
      cyclicDist (p * (p - 1)) (ruzsaPt p g c) (ruzsaPt p g e) := by
  have : NeZero (p * (p - 1)) := ⟨by positivity [Nat.sub_pos_of_lt (lt_of_lt_of_le one_lt_two hp)]⟩
  intro heq
  rcases sub_eq_or_eq_neg_of_cyclicDist_eq heq with h1 | h2
  · rcases ruzsaPt_sub_injective hp hg hab h1 with ⟨rfl, rfl⟩
    exact hne rfl
  · rcases ruzsaPt_sub_injective hp hg hab h2 with ⟨rfl, rfl⟩
    exact hne (Sym2.eq_swap)

/-! #### Part 2B: Half-circle indicator vectors projected off the first Fourier mode -/

private def shiftEquiv (m : ℕ) [NeZero m] (x : ZMod m) : Fin m ≃ Fin m where
  toFun k := ⟨(k.1 + x.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  invFun j := ⟨(j.1 + m - x.val) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  left_inv k := by
    ext
    dsimp only
    have hk : k.1 < m := k.2
    have hx : x.val < m := ZMod.val_lt x
    by_cases h1 : k.1 + x.val < m
    · rw [Nat.mod_eq_of_lt h1]
      have h2 : k.1 + x.val + m - x.val = k.1 + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have h2 : (k.1 + x.val) % m = k.1 + x.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      have h3 : k.1 + x.val - m + m - x.val = k.1 := by omega
      rw [h3, Nat.mod_eq_of_lt hk]
  right_inv j := by
    ext
    dsimp only
    have hj : j.1 < m := j.2
    have hx : x.val < m := ZMod.val_lt x
    by_cases h1 : j.1 + m - x.val < m
    · rw [Nat.mod_eq_of_lt h1]
      have h2 : j.1 + m - x.val + x.val = j.1 + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have h2 : (j.1 + m - x.val) % m = j.1 - x.val := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        have : j.1 + m - x.val - m = j.1 - x.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      have h3 : j.1 - x.val + x.val = j.1 := by omega
      rw [h3, Nat.mod_eq_of_lt hj]

private lemma shiftEquiv_sub_val {m : ℕ} [NeZero m] (x : ZMod m) (k : Fin m) :
    (((shiftEquiv m x k).1 : ZMod m) - x).val = k.1 := by
  have hcast : (((shiftEquiv m x k).1 : ℕ) : ZMod m) = (k.1 : ZMod m) + x := by
    simp only [shiftEquiv, Equiv.coe_fn_mk, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
  rw [hcast, add_sub_cancel_right, ZMod.val_natCast_of_lt k.2]

private noncomputable def halfArcVec (m h : ℕ) (x : ZMod m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m => if ((j.1 : ZMod m) - x).val < h then (1 : ℝ) else 0)

private lemma norm_sq_halfArcVec_sub_of_le {m h : ℕ} (hm : m = 2 * h) [NeZero m]
    {x y : ZMod m} (hle : (y - x).val ≤ h) :
    ‖halfArcVec m h x - halfArcVec m h y‖ ^ 2 = 2 * ((y - x).val : ℝ) := by
  set t : ℕ := (y - x).val
  have ht_le : t ≤ h := hle
  rw [EuclideanSpace.norm_sq_eq]
  have hsum :
      ∑ j : Fin m, ‖(halfArcVec m h x - halfArcVec m h y).ofLp j‖ ^ 2 =
        ∑ k : Fin m,
          if k.1 < t ∨ (h ≤ k.1 ∧ k.1 < h + t) then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv (shiftEquiv m x).symm _ _ fun j => ?_
    set k : Fin m := (shiftEquiv m x).symm j
    have hj_eq : j = shiftEquiv m x k := ((shiftEquiv m x).apply_symm_apply j).symm
    rw [hj_eq]
    have h1 : (((shiftEquiv m x k).1 : ZMod m) - x).val = k.1 := shiftEquiv_sub_val x k
    have h2 : (((shiftEquiv m x k).1 : ZMod m) - y).val = (k.1 + m - t) % m := by
      have hcast : (((shiftEquiv m x k).1 : ZMod m) - y) = (k.1 : ZMod m) - (y - x) := by
        have h' : (((shiftEquiv m x k).1 : ℕ) : ZMod m) = (k.1 : ZMod m) + x := by
          simp only [shiftEquiv, Equiv.coe_fn_mk, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
        rw [h']; ring
      rw [hcast]
      have ht_lt : t < m := ZMod.val_lt (y - x)
      have hadd : (k.1 : ZMod m) - (y - x) = ((k.1 + m - t : ℕ) : ZMod m) := by
        have hnat : (k.1 + m - t : ℕ) + t = k.1 + m := by omega
        have h' : ((k.1 + m - t : ℕ) : ZMod m) + (t : ZMod m) = (k.1 : ZMod m) + (m : ZMod m) := by
          have := congrArg (Nat.cast : ℕ → ZMod m) hnat
          simpa only [Nat.cast_add] using this
        rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val] at h'
        exact (eq_sub_of_add_eq h').symm
      rw [hadd, ZMod.val_natCast]
    have hk_lt : k.1 < m := k.2
    have hval2_lt : (k.1 + m - t) % m < h ↔ (t ≤ k.1 ∧ k.1 < h + t) := by
      by_cases hkt : k.1 < t
      · have hmod : (k.1 + m - t) % m = k.1 + m - t := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
      · have hmod : (k.1 + m - t) % m = k.1 - t := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          have : k.1 + m - t - m = k.1 - t := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    simp only [halfArcVec, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, h1, h2, hval2_lt]
    by_cases ha : k.1 < h <;> by_cases hb : t ≤ k.1 ∧ k.1 < h + t
    · simp [ha, hb]
    · have hcond : k.1 < t ∨ h ≤ k.1 ∧ k.1 < h + t := by omega
      simp [ha, hb, hcond]
    · simp [ha, hb]
    · have hcond : ¬ (k.1 < t ∨ h ≤ k.1 ∧ k.1 < h + t) := by omega
      simp [ha, hb, hcond]
  rw [hsum]
  have hcard :
      (Finset.univ.filter (fun k : Fin m => k.1 < t ∨ (h ≤ k.1 ∧ k.1 < h + t))).card = 2 * t := by
    have hsplit :
        Finset.univ.filter (fun k : Fin m => k.1 < t ∨ (h ≤ k.1 ∧ k.1 < h + t)) =
        Finset.univ.filter (fun k : Fin m => k.1 < t) ∪
        Finset.univ.filter (fun k : Fin m => h ≤ k.1 ∧ k.1 < h + t) := by
      ext k; simp
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin m => k.1 < t))
        (Finset.univ.filter (fun k : Fin m => h ≤ k.1 ∧ k.1 < h + t)) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hc1 : (Finset.univ.filter (fun k : Fin m => k.1 < t)).card = t := by
      have : (Finset.univ.filter (fun k : Fin m => k.1 < t)).image Fin.val = Finset.range t := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
    have hc2 : (Finset.univ.filter (fun k : Fin m => h ≤ k.1 ∧ k.1 < h + t)).card = t := by
      have : (Finset.univ.filter (fun k : Fin m => h ≤ k.1 ∧ k.1 < h + t)).image Fin.val =
          Finset.Ico h (h + t) := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Nat.card_Ico]
      omega
    omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  push_cast
  ring

private lemma norm_sq_halfArcVec_sub {m h : ℕ} (hm : m = 2 * h) [NeZero m] (x y : ZMod m) :
    ‖halfArcVec m h x - halfArcVec m h y‖ ^ 2 = 2 * (cyclicDist m x y : ℝ) := by
  by_cases hle : (y - x).val ≤ (x - y).val
  · have hc : cyclicDist m x y = (y - x).val := by
      rw [cyclicDist, min_eq_right hle]
    have hle' : (y - x).val ≤ h := by
      rw [← hc]; exact cyclicDist_le_half hm x y
    rw [hc, norm_sq_halfArcVec_sub_of_le hm hle']
  · push Not at hle
    have hc : cyclicDist m x y = (x - y).val := by
      rw [cyclicDist, min_eq_left hle.le]
    have hle' : (x - y).val ≤ h := by
      rw [← hc]; exact cyclicDist_le_half hm x y
    rw [hc, norm_sub_rev, norm_sq_halfArcVec_sub_of_le hm hle']

private noncomputable def modeCos (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m =>
    Real.sqrt (2 / (m : ℝ)) * Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)))

private noncomputable def modeSin (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m =>
    Real.sqrt (2 / (m : ℝ)) * Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)))

private noncomputable def zetaC (m : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma zetaC_pow (m k : ℕ) :
    zetaC m ^ k = Complex.exp (((2 * Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [zetaC, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma zetaC_pow_re (m k : ℕ) :
    (zetaC m ^ k).re = Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) := by
  rw [zetaC_pow, Complex.exp_ofReal_mul_I_re]

private lemma zetaC_pow_im (m k : ℕ) :
    (zetaC m ^ k).im = Real.sin (2 * Real.pi * (k : ℝ) / (m : ℝ)) := by
  rw [zetaC_pow, Complex.exp_ofReal_mul_I_im]

private lemma zetaC_pow_m {m : ℕ} (hm : 0 < m) : zetaC m ^ m = 1 := by
  rw [zetaC_pow]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have : 2 * Real.pi * (m : ℝ) / (m : ℝ) = 2 * Real.pi := by field_simp
  rw [this]
  simpa [mul_assoc] using Complex.exp_two_pi_mul_I

private lemma zetaC_pow_mod {m : ℕ} (hm : 0 < m) (k : ℕ) : zetaC m ^ (k % m) = zetaC m ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, zetaC_pow_m hm, one_pow, one_mul]

private lemma zetaC_pow_half {m h : ℕ} (hm : m = 2 * h) (hh : 0 < h) : zetaC m ^ h = -1 := by
  rw [zetaC_pow]
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have : 2 * Real.pi * (h : ℝ) / (m : ℝ) = Real.pi := by
    rw [hm]; push_cast; field_simp
  rw [this]
  exact Complex.exp_pi_mul_I

private lemma sum_cos_sin_double_eq_zero {m : ℕ} (hm : 10 ≤ m) :
    (∑ j : Fin m, Real.cos (4 * Real.pi * (j.1 : ℝ) / (m : ℝ)) = 0) ∧
    (∑ j : Fin m, Real.sin (4 * Real.pi * (j.1 : ℝ) / (m : ℝ)) = 0) := by
  have hm_pos : 0 < m := by omega
  have hm_r : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set z : ℂ := zetaC m ^ 2
  have hz_ne : z ≠ 1 := by
    intro h1
    have hre : z.re = 1 := by rw [h1]; simp
    rw [zetaC_pow_re] at hre
    have hθ0 : 0 < 2 * Real.pi * (2 : ℝ) / (m : ℝ) := by positivity
    have hθpi : 2 * Real.pi * (2 : ℝ) / (m : ℝ) < Real.pi := by
      have : (0 : ℝ) < Real.pi := Real.pi_pos
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hlt : Real.cos (2 * Real.pi * (2 : ℝ) / (m : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
    rw [Real.cos_zero] at hlt
    linarith
  have hgeom : ∑ k ∈ Finset.range m, z ^ k = 0 := by
    have hmul := geom_sum_mul z m
    have hzm : z ^ m = 1 := by
      dsimp [z]
      rw [← pow_mul, mul_comm, pow_mul, zetaC_pow_m hm_pos, one_pow]
    rw [hzm, sub_self] at hmul
    exact (mul_eq_zero.1 hmul).resolve_right (sub_ne_zero.2 hz_ne)
  have hre0 : (∑ k ∈ Finset.range m, z ^ k).re = 0 := by rw [hgeom]; simp
  have him0 : (∑ k ∈ Finset.range m, z ^ k).im = 0 := by rw [hgeom]; simp
  rw [Complex.re_sum] at hre0
  rw [Complex.im_sum] at him0
  constructor
  · rw [Fin.sum_univ_eq_sum_range (fun k => Real.cos (4 * Real.pi * (k : ℝ) / (m : ℝ)))]
    rw [← hre0]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [z]
    rw [← pow_mul, zetaC_pow_re]
    congr 1; push_cast; ring
  · rw [Fin.sum_univ_eq_sum_range (fun k => Real.sin (4 * Real.pi * (k : ℝ) / (m : ℝ)))]
    rw [← him0]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [z]
    rw [← pow_mul, zetaC_pow_im]
    congr 1; push_cast; ring

private lemma mode_orthonormal {m : ℕ} (hm : 10 ≤ m) :
    inner ℝ (modeCos m) (modeCos m) = 1 ∧
    inner ℝ (modeSin m) (modeSin m) = 1 ∧
    inner ℝ (modeCos m) (modeSin m) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨hcos0, hsin0⟩ := sum_cos_sin_double_eq_zero hm
  have hsq : Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ)) = 2 / (m : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, modeCos, WithLp.ofLp_toLp]
    calc ∑ j : Fin m,
          Real.sqrt (2 / (m : ℝ)) * Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) *
          (Real.sqrt (2 / (m : ℝ)) * Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)))
        = (2 / (m : ℝ)) * ∑ j : Fin m, (Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ))) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc _ = (Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ))) *
                (Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ))) ^ 2 := by ring
            _ = _ := by rw [hsq]
      _ = (2 / (m : ℝ)) * ∑ j : Fin m, ((1 + Real.cos (4 * Real.pi * (j.1 : ℝ) / (m : ℝ))) / 2) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 : Real.cos (4 * Real.pi * (j.1 : ℝ) / (m : ℝ)) =
              2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) ^ 2 - 1 := by
            have : 4 * Real.pi * (j.1 : ℝ) / (m : ℝ) = 2 * (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) := by ring
            rw [this, Real.cos_two_mul]
          linarith
      _ = (2 / (m : ℝ)) * ((m : ℝ) / 2) := by
          congr 1
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, hcos0, add_zero]
      _ = 1 := by field_simp
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, modeSin, WithLp.ofLp_toLp]
    calc ∑ j : Fin m,
          Real.sqrt (2 / (m : ℝ)) * Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) *
          (Real.sqrt (2 / (m : ℝ)) * Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)))
        = (2 / (m : ℝ)) * ∑ j : Fin m, (Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ))) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc _ = (Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ))) *
                (Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ))) ^ 2 := by ring
            _ = _ := by rw [hsq]
      _ = (2 / (m : ℝ)) * ∑ j : Fin m, ((1 - Real.cos (4 * Real.pi * (j.1 : ℝ) / (m : ℝ))) / 2) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 : Real.cos (4 * Real.pi * (j.1 : ℝ) / (m : ℝ)) =
              1 - 2 * Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) ^ 2 := by
            have : 4 * Real.pi * (j.1 : ℝ) / (m : ℝ) = 2 * (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) := by ring
            have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.1 : ℝ) / (m : ℝ))
            rw [this, Real.cos_two_mul']
            linarith
          linarith
      _ = (2 / (m : ℝ)) * ((m : ℝ) / 2) := by
          congr 1
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, hcos0, sub_zero]
      _ = 1 := by field_simp
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, modeCos, modeSin, WithLp.ofLp_toLp]
    calc ∑ j : Fin m,
          Real.sqrt (2 / (m : ℝ)) * Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) *
          (Real.sqrt (2 / (m : ℝ)) * Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)))
        = (2 / (m : ℝ)) * ∑ j : Fin m, (Real.sin (4 * Real.pi * (j.1 : ℝ) / (m : ℝ)) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 : Real.sin (4 * Real.pi * (j.1 : ℝ) / (m : ℝ)) =
              2 * Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) *
                Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) := by
            have : 4 * Real.pi * (j.1 : ℝ) / (m : ℝ) = 2 * (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) := by ring
            rw [this, Real.sin_two_mul]
          calc _ = (Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ))) *
                (Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) *
                  Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ))) := by ring
            _ = (2 / (m : ℝ)) * (Real.sin (4 * Real.pi * (j.1 : ℝ) / (m : ℝ)) / 2) := by
              rw [hsq, h2]; ring
      _ = 0 := by rw [← Finset.sum_div, hsin0, zero_div, mul_zero]

private lemma norm_sq_proj_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₁ u₂ d : E} (h1 : inner ℝ u₁ u₁ = 1) (h2 : inner ℝ u₂ u₂ = 1) (h12 : inner ℝ u₁ u₂ = 0)
    (β : ℝ) :
    ‖d - (β * inner ℝ d u₁) • u₁ - (β * inner ℝ d u₂) • u₂‖ ^ 2 =
      ‖d‖ ^ 2 - (2 * β - β ^ 2) * (inner ℝ d u₁ ^ 2 + inner ℝ d u₂ ^ 2) := by
  have h21 : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm]; exact h12
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, h1, h2, h12, h21, real_inner_comm u₁ d, real_inner_comm u₂ d]
  ring

private lemma cos_sub_eq_cos_cyclicDist {m : ℕ} [NeZero m] (x y : ZMod m) :
    Real.cos (2 * Real.pi * ((x.val : ℝ) - (y.val : ℝ)) / (m : ℝ)) =
      Real.cos (2 * Real.pi * (cyclicDist m x y : ℝ) / (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hmod : ∀ z w : ZMod m,
      Real.cos (2 * Real.pi * ((z.val : ℝ) - (w.val : ℝ)) / (m : ℝ)) =
        Real.cos (2 * Real.pi * ((z - w).val : ℝ) / (m : ℝ)) := by
    intro z w
    have hdvd : (m : ℤ) ∣ ((z.val : ℤ) - (w.val : ℤ)) - ((z - w).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    rcases hdvd with ⟨q, hq⟩
    have hqR : ((z.val : ℝ) - (w.val : ℝ)) = ((z - w).val : ℝ) + (q : ℝ) * (m : ℝ) := by
      have : ((z.val : ℤ) - (w.val : ℤ)) = ((z - w).val : ℤ) + (m : ℤ) * q := by linarith
      have := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at this
      linarith
    have harg : 2 * Real.pi * ((z.val : ℝ) - (w.val : ℝ)) / (m : ℝ) =
        2 * Real.pi * ((z - w).val : ℝ) / (m : ℝ) + (q : ℤ) * (2 * Real.pi) := by
      rw [hqR]; field_simp
    rw [harg, Real.cos_add_int_mul_two_pi]
  simp only [cyclicDist]
  rcases min_cases (x - y).val (y - x).val with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]; exact hmod x y
  · rw [h1]
    have hneg : 2 * Real.pi * ((x.val : ℝ) - (y.val : ℝ)) / (m : ℝ) =
        -(2 * Real.pi * ((y.val : ℝ) - (x.val : ℝ)) / (m : ℝ)) := by ring
    rw [hneg, Real.cos_neg]
    exact hmod y x

private lemma fourier_proj_sq_eq {m h : ℕ} (hm : m = 2 * h) (hh : 5 ≤ h) [NeZero m]
    (x y : ZMod m) :
    inner ℝ (halfArcVec m h x - halfArcVec m h y) (modeCos m) ^ 2 +
      inner ℝ (halfArcVec m h x - halfArcVec m h y) (modeSin m) ^ 2 =
      (8 / ((m : ℝ) * (1 - Real.cos (2 * Real.pi / (m : ℝ))))) *
        (1 - Real.cos (2 * Real.pi * (cyclicDist m x y : ℝ) / (m : ℝ))) := by
  have hm_ge : 10 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hh_pos : 0 < h := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let Z : ZMod m → ℂ := fun u =>
    ∑ j : Fin m, ((halfArcVec m h u).ofLp j : ℂ) * zetaC m ^ j.1
  have hZ_re : ∀ u, (Z u).re = ∑ j : Fin m, (halfArcVec m h u).ofLp j *
      Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) := by
    intro u
    simp only [Z, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, zetaC_pow_re]
  have hZ_im : ∀ u, (Z u).im = ∑ j : Fin m, (halfArcVec m h u).ofLp j *
      Real.sin (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) := by
    intro u
    simp only [Z, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, zetaC_pow_im]
  have hinner_c :
      inner ℝ (halfArcVec m h x - halfArcVec m h y) (modeCos m) =
        Real.sqrt (2 / (m : ℝ)) * (Z x - Z y).re := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, modeCos, WithLp.ofLp_toLp, PiLp.sub_apply,
      Complex.sub_re, hZ_re, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hinner_s :
      inner ℝ (halfArcVec m h x - halfArcVec m h y) (modeSin m) =
        Real.sqrt (2 / (m : ℝ)) * (Z x - Z y).im := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, modeSin, WithLp.ofLp_toLp, PiLp.sub_apply,
      Complex.sub_im, hZ_im, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hlhs :
      inner ℝ (halfArcVec m h x - halfArcVec m h y) (modeCos m) ^ 2 +
        inner ℝ (halfArcVec m h x - halfArcVec m h y) (modeSin m) ^ 2 =
        (2 / (m : ℝ)) * Complex.normSq (Z x - Z y) := by
    rw [hinner_c, hinner_s, Complex.normSq_apply]
    have hsq : Real.sqrt (2 / (m : ℝ)) ^ 2 = 2 / (m : ℝ) := Real.sq_sqrt (by positivity)
    calc _ = Real.sqrt (2 / (m : ℝ)) ^ 2 * ((Z x - Z y).re * (Z x - Z y).re +
            (Z x - Z y).im * (Z x - Z y).im) := by ring
      _ = _ := by rw [hsq]
  -- Evaluate Z u = zetaC m ^ u.val * ∑ k < h, zetaC m ^ k
  set S : ℂ := ∑ k ∈ Finset.range h, zetaC m ^ k
  have hZ_eq : ∀ u : ZMod m, Z u = zetaC m ^ u.val * S := by
    intro u
    dsimp [Z]
    have hreidx :
        ∑ j : Fin m, ((halfArcVec m h u).ofLp j : ℂ) * zetaC m ^ j.1 =
          ∑ k : Fin m, (if k.1 < h then zetaC m ^ (k.1 + u.val) else 0) := by
      refine Fintype.sum_equiv (shiftEquiv m u).symm _ _ fun j => ?_
      set k : Fin m := (shiftEquiv m u).symm j
      have hj_eq : j = shiftEquiv m u k := ((shiftEquiv m u).apply_symm_apply j).symm
      rw [hj_eq]
      have hsub := shiftEquiv_sub_val u k
      have hpow : zetaC m ^ (shiftEquiv m u k).1 = zetaC m ^ (k.1 + u.val) := by
        simp only [shiftEquiv, Equiv.coe_fn_mk]
        exact zetaC_pow_mod hm_pos (k.1 + u.val)
      rw [hpow]
      simp only [halfArcVec, WithLp.ofLp_toLp, hsub]
      split_ifs <;> simp
    rw [hreidx]
    calc ∑ k : Fin m, (if k.1 < h then zetaC m ^ (k.1 + u.val) else 0)
        = ∑ k ∈ Finset.range m, (if k < h then zetaC m ^ (k + u.val) else 0) :=
          Fin.sum_univ_eq_sum_range (fun k => if k < h then zetaC m ^ (k + u.val) else 0) m
      _ = ∑ k ∈ Finset.range h, zetaC m ^ (k + u.val) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range m).filter (fun k => k < h) = Finset.range h := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
      _ = zetaC m ^ u.val * S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_add, mul_comm]
  have hZ_diff : Z x - Z y = (zetaC m ^ x.val - zetaC m ^ y.val) * S := by
    rw [hZ_eq x, hZ_eq y]; ring
  -- Evaluate normSq S
  have hm_r10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hcos_lt : Real.cos (2 * Real.pi / (m : ℝ)) < 1 := by
    have hθ0 : 0 < 2 * Real.pi / (m : ℝ) := by positivity
    have hθpi : 2 * Real.pi / (m : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hm_r]; nlinarith [Real.pi_pos, hm_r10]
    have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
    rwa [Real.cos_zero] at this
  have h1mcos_pos : 0 < 1 - Real.cos (2 * Real.pi / (m : ℝ)) := sub_pos.2 hcos_lt
  have hnorm_z1 : Complex.normSq (zetaC m - 1) = 2 * (1 - Real.cos (2 * Real.pi / (m : ℝ))) := by
    have hz1 : zetaC m = zetaC m ^ 1 := (pow_one _).symm
    have hre : (zetaC m).re = Real.cos (2 * Real.pi / (m : ℝ)) := by
      rw [hz1, zetaC_pow_re]; simp
    have him : (zetaC m).im = Real.sin (2 * Real.pi / (m : ℝ)) := by
      rw [hz1, zetaC_pow_im]; simp
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him, sub_zero]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi / (m : ℝ))
    nlinarith
  have hnorm_S : Complex.normSq S = 4 / (2 * (1 - Real.cos (2 * Real.pi / (m : ℝ)))) := by
    have hgeom : S * (zetaC m - 1) = -2 := by
      have := geom_sum_mul (zetaC m) h
      rw [zetaC_pow_half hm hh_pos] at this
      linear_combination this
    have hns := congrArg Complex.normSq hgeom
    rw [map_mul, hnorm_z1] at hns
    have hm2 : Complex.normSq (-2 : ℂ) = 4 := by
      rw [Complex.normSq_apply]; norm_num
    rw [hm2] at hns
    have hne : 2 * (1 - Real.cos (2 * Real.pi / (m : ℝ))) ≠ 0 := by linarith
    exact (eq_div_iff hne).2 hns
  -- Evaluate normSq (zetaC m ^ x.val - zetaC m ^ y.val)
  have hnorm_xy :
      Complex.normSq (zetaC m ^ x.val - zetaC m ^ y.val) =
        2 * (1 - Real.cos (2 * Real.pi * (cyclicDist m x y : ℝ) / (m : ℝ))) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, zetaC_pow_re, zetaC_pow_im]
    set θx : ℝ := 2 * Real.pi * (x.val : ℝ) / (m : ℝ)
    set θy : ℝ := 2 * Real.pi * (y.val : ℝ) / (m : ℝ)
    have hscx := Real.sin_sq_add_cos_sq θx
    have hscy := Real.sin_sq_add_cos_sq θy
    have hsub : Real.cos (θx - θy) = Real.cos θx * Real.cos θy + Real.sin θx * Real.sin θy :=
      Real.cos_sub θx θy
    have harg : θx - θy = 2 * Real.pi * ((x.val : ℝ) - (y.val : ℝ)) / (m : ℝ) := by
      dsimp [θx, θy]; ring
    rw [← cos_sub_eq_cos_cyclicDist x y, ← harg]
    nlinarith
  rw [hlhs, hZ_diff, map_mul, hnorm_xy, hnorm_S]
  have hne1 : 1 - Real.cos (2 * Real.pi / (m : ℝ)) ≠ 0 := h1mcos_pos.ne'
  have hne2 : (m : ℝ) ≠ 0 := hm_r.ne'
  field_simp
  ring

private noncomputable def projVec (m h : ℕ) (β : ℝ) (x : ZMod m) : EuclideanSpace ℝ (Fin m) :=
  halfArcVec m h x -
    (β * inner ℝ (halfArcVec m h x) (modeCos m)) • modeCos m -
    (β * inner ℝ (halfArcVec m h x) (modeSin m)) • modeSin m

private noncomputable def alphaParam (m : ℕ) (β : ℝ) : ℝ :=
  4 * (2 * β - β ^ 2) / ((m : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi / (m : ℝ))))

private noncomputable def profFn (α u : ℝ) : ℝ :=
  u - α * (1 - Real.cos (2 * Real.pi * u))

private lemma norm_sq_projVec_sub {m h : ℕ} (hm : m = 2 * h) (hh : 5 ≤ h) [NeZero m]
    (β : ℝ) (x y : ZMod m) :
    ‖projVec m h β x - projVec m h β y‖ ^ 2 =
      2 * (m : ℝ) * profFn (alphaParam m β) ((cyclicDist m x y : ℝ) / (m : ℝ)) := by
  have hm_ge : 10 ≤ m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hc1, hs1, hcs0⟩ := mode_orthonormal hm_ge
  have hdiff : projVec m h β x - projVec m h β y =
      (halfArcVec m h x - halfArcVec m h y) -
        (β * inner ℝ (halfArcVec m h x - halfArcVec m h y) (modeCos m)) • modeCos m -
        (β * inner ℝ (halfArcVec m h x - halfArcVec m h y) (modeSin m)) • modeSin m := by
    simp only [projVec, inner_sub_left, mul_sub, sub_smul]
    module
  rw [hdiff, norm_sq_proj_of_orthonormal hc1 hs1 hcs0 β,
    norm_sq_halfArcVec_sub hm x y, fourier_proj_sq_eq hm hh x y]
  simp only [profFn, alphaParam]
  have hm_r10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hθ0 : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have hθpi : 2 * Real.pi / (m : ℝ) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, hm_r10]
  have hcos_lt : Real.cos (2 * Real.pi / (m : ℝ)) < 1 := by
    have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
    rwa [Real.cos_zero] at this
  have h1mcos_ne : 1 - Real.cos (2 * Real.pi / (m : ℝ)) ≠ 0 := (sub_pos.2 hcos_lt).ne'
  have harg : 2 * Real.pi * ((cyclicDist m x y : ℝ) / (m : ℝ)) =
      2 * Real.pi * (cyclicDist m x y : ℝ) / (m : ℝ) := by ring
  rw [harg]
  field_simp
  ring

/-! #### Part 2C: Analytic bounds for `alphaParam` and `profFn` -/

private lemma abs_sin_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : |Real.sin x| ≤ x := by
  by_cases hle : x ≤ Real.pi
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hle)]
    exact Real.sin_le hx
  · have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    linarith

private lemma one_sub_cos_le_half_sq {θ : ℝ} (hθ : 0 ≤ θ) :
    1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  rw [h1]
  have hsin_le : |Real.sin (θ / 2)| ≤ θ / 2 := abs_sin_le_of_nonneg (by linarith)
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sin (θ / 2))]
  nlinarith

private lemma alphaParam_bounds {m : ℕ} (hm : 100 ≤ m) :
    (12 : ℝ) / 1000 ≤ alphaParam m (1 / 30) ∧ alphaParam m (1 / 30) ≤ (15 : ℝ) / 1000 := by
  have hmr : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  set y : ℝ := Real.pi / (m : ℝ)
  have hy_pos : 0 < y := by positivity
  have hy_le : y ≤ 0.0315 := by
    dsimp [y]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have h1mc : 1 - Real.cos (2 * Real.pi / (m : ℝ)) = 2 * Real.sin y ^ 2 := by
    have h2y : 2 * Real.pi / (m : ℝ) = 2 * y := by dsimp [y]; ring
    rw [h2y, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq y
    nlinarith
  have hsin_lo : 0.999 * y ≤ Real.sin y := by
    have hcube := Real.sin_gt_sub_cube hy_pos
    nlinarith [sq_nonneg y]
  have hsin_hi : Real.sin y ≤ y := Real.sin_le hy_pos.le
  have hden_lo : 19 < (m : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi / (m : ℝ))) := by
    rw [h1mc]
    have hmy : (m : ℝ) * y = Real.pi := by dsimp [y]; field_simp
    have h1 : (0.999 * y) ^ 2 ≤ Real.sin y ^ 2 := by nlinarith
    have h2 : 2 * (0.999 * Real.pi) ^ 2 ≤ (m : ℝ) ^ 2 * (2 * Real.sin y ^ 2) := by
      have : (m : ℝ) ^ 2 * (2 * (0.999 * y) ^ 2) = 2 * (0.999 * ((m : ℝ) * y)) ^ 2 := by ring
      rw [← hmy, ← this]
      nlinarith [sq_nonneg (m : ℝ)]
    nlinarith
  have hden_hi : (m : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi / (m : ℝ))) < 20 := by
    rw [h1mc]
    have hmy : (m : ℝ) * y = Real.pi := by dsimp [y]; field_simp
    have hsin_nn : 0 ≤ Real.sin y := by linarith
    have h1 : Real.sin y ^ 2 ≤ y ^ 2 := by nlinarith
    have h2 : (m : ℝ) ^ 2 * (2 * Real.sin y ^ 2) ≤ 2 * Real.pi ^ 2 := by
      have : (m : ℝ) ^ 2 * (2 * y ^ 2) = 2 * ((m : ℝ) * y) ^ 2 := by ring
      rw [← hmy, ← this]
      nlinarith [sq_nonneg (m : ℝ)]
    nlinarith
  have hnum : 4 * (2 * ((1 : ℝ) / 30) - ((1 : ℝ) / 30) ^ 2) = 59 / 225 := by norm_num
  simp only [alphaParam, hnum]
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

private lemma profFn_pos {α u : ℝ} (hα_lo : 0 ≤ α) (hα_hi : α ≤ 15 / 1000) (hu : 0 < u) :
    0 < profFn α u := by
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have h1mc : 1 - Real.cos (2 * Real.pi * u) ≤ 2 * Real.pi * u := by
    have h1 : 1 - Real.cos (2 * Real.pi * u) = 2 * Real.sin (Real.pi * u) ^ 2 := by
      have := Real.cos_two_mul' (Real.pi * u)
      have h2 : 2 * (Real.pi * u) = 2 * Real.pi * u := by ring
      rw [h2] at this
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * u)
      nlinarith
    rw [h1]
    have hsin_le1 : |Real.sin (Real.pi * u)| ≤ 1 := Real.abs_sin_le_one _
    have hsin_le_x : |Real.sin (Real.pi * u)| ≤ Real.pi * u :=
      abs_sin_le_of_nonneg (by positivity)
    have hsq : Real.sin (Real.pi * u) ^ 2 ≤ Real.pi * u := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin (Real.pi * u))]
    nlinarith
  have hmul : α * (1 - Real.cos (2 * Real.pi * u)) ≤ α * (2 * Real.pi * u) :=
    mul_le_mul_of_nonneg_left h1mc hα_lo
  have hcoeff : α * (2 * Real.pi) < 1 := by nlinarith [Real.pi_pos]
  have hbound : α * (2 * Real.pi * u) < u := by
    have : α * (2 * Real.pi * u) = (α * (2 * Real.pi)) * u := by ring
    rw [this]
    nlinarith
  dsimp [profFn]
  linarith

private lemma profFn_half (α : ℝ) : profFn α (1 / 2) = 1 / 2 - 2 * α := by
  simp only [profFn]
  have h : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [h, Real.cos_pi]
  ring

private lemma profFn_hasDerivAt (α u : ℝ) :
    HasDerivAt (profFn α) (1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * u)) u := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ => Real.cos (2 * Real.pi * x))
      (-Real.sin (2 * Real.pi * u) * (2 * Real.pi)) u :=
    (Real.hasDerivAt_cos _).comp u h1
  have h3 : HasDerivAt (fun x : ℝ => 1 - Real.cos (2 * Real.pi * x))
      (0 - (-Real.sin (2 * Real.pi * u) * (2 * Real.pi))) u :=
    (hasDerivAt_const u (1 : ℝ)).sub h2
  have h4 : HasDerivAt (fun x : ℝ => α * (1 - Real.cos (2 * Real.pi * x)))
      (α * (0 - (-Real.sin (2 * Real.pi * u) * (2 * Real.pi)))) u :=
    h3.const_mul α
  have h5 : HasDerivAt (fun x : ℝ => x - α * (1 - Real.cos (2 * Real.pi * x)))
      (1 - α * (0 - (-Real.sin (2 * Real.pi * u) * (2 * Real.pi)))) u :=
    (hasDerivAt_id u).sub h4
  have hval : 1 - α * (0 - (-Real.sin (2 * Real.pi * u) * (2 * Real.pi))) =
      1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * u) := by ring
  rw [hval] at h5
  exact h5

private lemma profFn_le_half_of_le {α u : ℝ} (hα_lo : 0 ≤ α) (hα_hi : α ≤ 15 / 1000)
    (hu : u ≤ 1 / 2) :
    profFn α u ≤ profFn α (1 / 2) := by
  by_cases heq : u = 1 / 2
  · rw [heq]
  · have hlt : u < 1 / 2 := lt_of_le_of_ne hu heq
    have hcont : ContinuousOn (profFn α) (Set.Icc u (1 / 2)) :=
      fun x _ => (profFn_hasDerivAt α x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (profFn α)
      (fun x => 1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * x)) hlt hcont
      (fun x _ => profFn_hasDerivAt α x)
    have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hsin_le : Real.sin (2 * Real.pi * c) ≤ 1 := Real.sin_le_one _
    have hmul_sin : 2 * Real.pi * α * Real.sin (2 * Real.pi * c) ≤ 2 * Real.pi * α := by
      have hnn : 0 ≤ 2 * Real.pi * α := by positivity
      simpa [mul_one] using mul_le_mul_of_nonneg_left hsin_le hnn
    have hderiv_pos : 0 < 1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * c) := by
      nlinarith [Real.pi_pos]
    have hslope_pos : 0 < (profFn α (1 / 2) - profFn α u) / (1 / 2 - u) := by linarith
    have hnum_pos : 0 < profFn α (1 / 2) - profFn α u :=
      (div_pos_iff_of_pos_right (sub_pos.2 hlt)).1 hslope_pos
    linarith

private lemma profFn_deriv_sq_bound {α c : ℝ} (hα_lo : 0 ≤ α) (hα_hi : α ≤ 15 / 1000)
    (hc0 : 0 < c) (hc_half : c ≤ 1 / 2) :
    0 < 1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * c) ∧
    profFn α c ≤ profFn α (1 / 2) * (1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * c)) ^ 2 := by
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < 10 := by
    have : Real.pi * Real.pi < 3.15 * 3.15 := mul_lt_mul'' hpi_hi hpi_hi hpi_pos.le hpi_pos.le
    rw [sq]; linarith
  set s : ℝ := 1 / 2 - c
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs_le : s ≤ 1 / 2 := by dsimp [s]; linarith
  set p2a : ℝ := Real.pi ^ 2 * α
  have hp2a_nn : 0 ≤ p2a := by dsimp [p2a]; positivity
  have hp2a_hi : p2a ≤ 15 / 100 := by
    dsimp [p2a]
    calc Real.pi ^ 2 * α ≤ 10 * (15 / 1000) :=
          mul_le_mul hpi2.le hα_hi hα_lo (by norm_num)
      _ = 15 / 100 := by norm_num
  have h2pic : 2 * Real.pi * c = Real.pi - 2 * Real.pi * s := by dsimp [s]; ring
  have hsin_c : Real.sin (2 * Real.pi * c) ≤ 2 * Real.pi * s := by
    rw [h2pic, Real.sin_pi_sub]
    exact Real.sin_le (by positivity)
  have hcos_c : 2 - 2 * Real.pi ^ 2 * s ^ 2 ≤ 1 - Real.cos (2 * Real.pi * c) := by
    rw [h2pic, Real.cos_pi_sub]
    have hle := one_sub_cos_le_half_sq (by positivity : 0 ≤ 2 * Real.pi * s)
    linarith
  set fp : ℝ := 1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * c)
  have hfp_pos : 0 < fp := by
    have hsin1 : Real.sin (2 * Real.pi * c) ≤ 1 := Real.sin_le_one _
    have h2pa : 2 * Real.pi * α ≤ 2 * 3.15 * (15 / 1000) :=
      mul_le_mul (by linarith) hα_hi hα_lo (by norm_num)
    have hmul : 2 * Real.pi * α * Real.sin (2 * Real.pi * c) ≤ 2 * Real.pi * α := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hsin1 (by positivity : 0 ≤ 2 * Real.pi * α)
    dsimp [fp]
    linarith
  have hfp_lo : 1 - 4 * p2a * s ≤ fp := by
    have hmul := mul_le_mul_of_nonneg_left hsin_c (by positivity : 0 ≤ 2 * Real.pi * α)
    have hrew : 2 * Real.pi * α * (2 * Real.pi * s) = 4 * p2a * s := by dsimp [p2a]; ring
    dsimp [fp]
    linarith
  have hp2as : p2a * s ≤ 15 / 200 := by
    calc p2a * s ≤ (15 / 100) * (1 / 2) := mul_le_mul hp2a_hi hs_le hs0 (by norm_num)
      _ = 15 / 200 := by norm_num
  have h1m4_nn : 0 ≤ 1 - 4 * p2a * s := by linarith
  have hfp_sq : 1 - 8 * p2a * s ≤ fp ^ 2 := by
    have hsq1 : (1 - 4 * p2a * s) ^ 2 ≤ fp ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hfp_lo hfp_lo h1m4_nn hfp_pos.le
    have hsq2 : 1 - 8 * p2a * s ≤ (1 - 4 * p2a * s) ^ 2 := by
      have hnn := sq_nonneg (4 * p2a * s)
      linarith
    linarith
  have hfc_hi : profFn α c ≤ (1 / 2 - 2 * α) - s + 2 * p2a * s ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcos_c hα_lo
    have hrew : α * (2 - 2 * Real.pi ^ 2 * s ^ 2) = 2 * α - 2 * p2a * s ^ 2 := by dsimp [p2a]; ring
    have hc_eq : c = 1 / 2 - s := by dsimp [s]; ring
    dsimp [profFn]
    linarith
  have hkey : profFn α c ≤ profFn α (1 / 2) * fp ^ 2 := by
    rw [profFn_half]
    have hhalf_nn : 0 ≤ 1 / 2 - 2 * α := by linarith
    have h1 : (1 / 2 - 2 * α) * (1 - 8 * p2a * s) ≤ (1 / 2 - 2 * α) * fp ^ 2 :=
      mul_le_mul_of_nonneg_left hfp_sq hhalf_nn
    have hαp2a_nn : 0 ≤ α * p2a := mul_nonneg hα_lo hp2a_nn
    have hbrack : 0 ≤ 1 - 4 * p2a + 16 * (α * p2a) - 2 * (p2a * s) := by linarith
    have hs_mul : 0 ≤ s * (1 - 4 * p2a + 16 * (α * p2a) - 2 * (p2a * s)) :=
      mul_nonneg hs0 hbrack
    have halg : (1 / 2 - 2 * α) * (1 - 8 * p2a * s) - ((1 / 2 - 2 * α) - s + 2 * p2a * s ^ 2) =
        s * (1 - 4 * p2a + 16 * (α * p2a) - 2 * (p2a * s)) := by ring
    linarith
  exact ⟨hfp_pos, hkey⟩

private lemma sqrt_profFn_gap {α u₁ u₂ : ℝ} (hα_lo : 0 ≤ α) (hα_hi : α ≤ 15 / 1000)
    (hu₁ : 0 < u₁) (h12 : u₁ < u₂) (hu₂ : u₂ ≤ 1 / 2) :
    (u₂ - u₁) / (2 * Real.sqrt (profFn α (1 / 2))) ≤
      Real.sqrt (profFn α u₂) - Real.sqrt (profFn α u₁) := by
  have hhalf_pos : 0 < profFn α (1 / 2) := by rw [profFn_half]; linarith
  have hcont : ContinuousOn (fun x => Real.sqrt (profFn α x)) (Set.Icc u₁ u₂) := by
    refine ContinuousOn.sqrt ?_
    exact fun x _ => (profFn_hasDerivAt α x).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo u₁ u₂,
      HasDerivAt (fun t => Real.sqrt (profFn α t))
        ((1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * x)) / (2 * Real.sqrt (profFn α x))) x := by
    intro x hx
    have hfx : 0 < profFn α x := profFn_pos hα_lo hα_hi (lt_trans hu₁ hx.1)
    have hd := (Real.hasDerivAt_sqrt hfx.ne').comp x (profFn_hasDerivAt α x)
    have hval : 1 / (2 * Real.sqrt (profFn α x)) *
        (1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * x)) =
        (1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * x)) / (2 * Real.sqrt (profFn α x)) := by
      ring
    rw [hval] at hd
    exact hd
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ h12 hcont hderiv
  have hc0 : 0 < c := lt_trans hu₁ hc.1
  have hc_half : c ≤ 1 / 2 := le_trans hc.2.le hu₂
  obtain ⟨hfp_pos, hkey⟩ := profFn_deriv_sq_bound hα_lo hα_hi hc0 hc_half
  set fp : ℝ := 1 - 2 * Real.pi * α * Real.sin (2 * Real.pi * c)
  have hfc_pos : 0 < profFn α c := profFn_pos hα_lo hα_hi hc0
  have hsqrt_le : Real.sqrt (profFn α c) ≤ Real.sqrt (profFn α (1 / 2)) * fp := by
    rw [← Real.sqrt_sq hfp_pos.le, ← Real.sqrt_mul hhalf_pos.le]
    exact Real.sqrt_le_sqrt hkey
  have hderiv_lb : 1 / (2 * Real.sqrt (profFn α (1 / 2))) ≤ fp / (2 * Real.sqrt (profFn α c)) := by
    have hs1 : 0 < Real.sqrt (profFn α (1 / 2)) := Real.sqrt_pos.2 hhalf_pos
    have hs2 : 0 < Real.sqrt (profFn α c) := Real.sqrt_pos.2 hfc_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hslope' : fp / (2 * Real.sqrt (profFn α c)) =
      (Real.sqrt (profFn α u₂) - Real.sqrt (profFn α u₁)) / (u₂ - u₁) := hslope
  rw [hslope'] at hderiv_lb
  have h12_pos : 0 < u₂ - u₁ := sub_pos.2 h12
  have hmul := mul_le_mul_of_nonneg_right hderiv_lb h12_pos.le
  rw [div_mul_cancel₀ _ h12_pos.ne', one_div_mul_eq_div] at hmul
  exact hmul

/--
The version of the problem where the $o(1)$ term must be uniform in the dimension $d$ has a
negative answer. This follows from `Erdos670.erdos_670.variants.ho` (Ho [Ho26]).
-/
theorem erdos_670.variants.uniform_in_dim :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
      ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n → HasSeparatedDistances A →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  intro hAll
  have hEv := hAll (3 / 100 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N, hN⟩ := hEv
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (N + 1) 101)
  have hp_101 : 101 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hp_N : N + 1 ≤ p := le_trans (le_max_left _ _) hp_ge
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  set n : ℕ := p - 1
  have hn_ge_N : N ≤ n := by omega
  have hn_ge_100 : 100 ≤ n := by omega
  set m : ℕ := p * (p - 1)
  have hm_even : 2 ∣ m := by
    rcases hp_odd with ⟨k, hk⟩
    refine ⟨p * k, ?_⟩
    dsimp [m]
    have hpm1 : p - 1 = 2 * k := by omega
    rw [hpm1]
    ring
  set h : ℕ := m / 2
  have hm_eq : m = 2 * h := by
    rcases hm_even with ⟨k, hk⟩
    dsimp [h]
    omega
  have hh_ge : 50 ≤ h := by
    have : 100 * 100 ≤ m := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hm_ge100 : 100 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set β : ℝ := 1 / 30
  set α : ℝ := alphaParam m β
  obtain ⟨hα_lo, hα_hi⟩ := alphaParam_bounds hm_ge100
  have hα_nn : 0 ≤ α := by linarith
  have hhalf_pos : 0 < profFn α (1 / 2) := by rw [profFn_half]; linarith
  set C : ℝ := Real.sqrt (2 * (m : ℝ) * profFn α (1 / 2))
  have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
  let Φ : Fin (p - 1) → EuclideanSpace ℝ (Fin m) :=
    fun a => C • projVec m h β (ruzsaPt p g a)
  have hdist_Φ : ∀ a b : Fin (p - 1),
      dist (Φ a) (Φ b) =
        2 * (m : ℝ) * Real.sqrt (profFn α (1 / 2)) *
          Real.sqrt (profFn α ((cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) / (m : ℝ))) := by
    intro a b
    have hnorm : dist (Φ a) (Φ b) = C * ‖projVec m h β (ruzsaPt p g a) - projVec m h β (ruzsaPt p g b)‖ := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hC_pos.le]
    rw [hnorm]
    have hsq := norm_sq_projVec_sub hm_eq (by omega : 5 ≤ h) β (ruzsaPt p g a) (ruzsaPt p g b)
    have hprof_nn : 0 ≤ profFn α ((cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) / (m : ℝ)) := by
      by_cases hab : ruzsaPt p g a = ruzsaPt p g b
      · rw [hab]; simp [cyclicDist, profFn]
      · exact (profFn_pos hα_nn hα_hi (by
          have h1 := cyclicDist_pos_of_ne hab
          positivity)).le
    have hnorm_eq :
        ‖projVec m h β (ruzsaPt p g a) - projVec m h β (ruzsaPt p g b)‖ =
          Real.sqrt (2 * (m : ℝ)) *
            Real.sqrt (profFn α ((cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) / (m : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity), ← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_eq]
    have hC_eq : C = Real.sqrt (2 * (m : ℝ)) * Real.sqrt (profFn α (1 / 2)) := by
      dsimp [C]; rw [Real.sqrt_mul (by positivity)]
    rw [hC_eq]
    have hsqrt2m : Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) = 2 * (m : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc Real.sqrt (2 * (m : ℝ)) * Real.sqrt (profFn α (1 / 2)) *
          (Real.sqrt (2 * (m : ℝ)) *
            Real.sqrt (profFn α ((cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) / (m : ℝ))))
        = (Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ))) *
            Real.sqrt (profFn α (1 / 2)) *
            Real.sqrt (profFn α ((cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) / (m : ℝ))) := by ring
      _ = _ := by rw [hsqrt2m]
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    by_contra hne
    have hd0 : dist (Φ a) (Φ b) = 0 := by rw [hab, dist_self]
    rw [hdist_Φ a b] at hd0
    have hrt_ne : ruzsaPt p g a ≠ ruzsaPt p g b := fun h' => hne (ruzsaPt_injective (by omega) g h')
    have hc_pos : 1 ≤ cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) := cyclicDist_pos_of_ne hrt_ne
    have hprof_pos : 0 < profFn α ((cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) / (m : ℝ)) :=
      profFn_pos hα_nn hα_hi (by positivity)
    have hpos : 0 < 2 * (m : ℝ) * Real.sqrt (profFn α (1 / 2)) *
        Real.sqrt (profFn α ((cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) / (m : ℝ))) := by
      positivity
    linarith
  let A : Finset (EuclideanSpace ℝ (Fin m)) := Finset.univ.image Φ
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_fin]
  have hA_sep : HasSeparatedDistances A := by
    intro x hx y hy z hz w hw hxy hzw hne
    rcases Finset.mem_image.1 hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨b, _, rfl⟩
    rcases Finset.mem_image.1 hz with ⟨c, _, rfl⟩
    rcases Finset.mem_image.1 hw with ⟨e, _, rfl⟩
    have hab : a ≠ b := fun h' => hxy (congrArg Φ h')
    have hce : c ≠ e := fun h' => hzw (congrArg Φ h')
    have hsne : s(a, b) ≠ s(c, e) := by
      intro h'
      apply hne
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    set t₁ : ℕ := cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b)
    set t₂ : ℕ := cyclicDist m (ruzsaPt p g c) (ruzsaPt p g e)
    have ht_ne : t₁ ≠ t₂ := ruzsaPt_cyclicDist_ne (by omega) hg hab hsne
    have ht1_pos : 1 ≤ t₁ := cyclicDist_pos_of_ne (fun h' => hab (ruzsaPt_injective (by omega) g h'))
    have ht2_pos : 1 ≤ t₂ := cyclicDist_pos_of_ne (fun h' => hce (ruzsaPt_injective (by omega) g h'))
    have ht1_le : t₁ ≤ h := cyclicDist_le_half hm_eq _ _
    have ht2_le : t₂ ≤ h := cyclicDist_le_half hm_eq _ _
    rw [hdist_Φ a b, hdist_Φ c e]
    have hgap : ∀ {r₁ r₂ : ℕ}, 1 ≤ r₁ → r₁ < r₂ → r₂ ≤ h →
        1 ≤ 2 * (m : ℝ) * Real.sqrt (profFn α (1 / 2)) *
          (Real.sqrt (profFn α ((r₂ : ℝ) / (m : ℝ))) -
            Real.sqrt (profFn α ((r₁ : ℝ) / (m : ℝ)))) := by
      intro r₁ r₂ hr1 h12 hr2
      have hu1 : 0 < (r₁ : ℝ) / (m : ℝ) := by positivity
      have hu12 : (r₁ : ℝ) / (m : ℝ) < (r₂ : ℝ) / (m : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.2 h12) (by positivity)
      have hu2 : (r₂ : ℝ) / (m : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2 : ℝ) * (r₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * r₂ ≤ m)
        linarith
      have hmv := sqrt_profFn_gap hα_nn hα_hi hu1 hu12 hu2
      have hdiff_ge : (1 : ℝ) / (m : ℝ) ≤ (r₂ : ℝ) / (m : ℝ) - (r₁ : ℝ) / (m : ℝ) := by
        rw [← sub_div, div_le_div_iff_of_pos_right (by positivity)]
        have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast (by omega : r₁ + 1 ≤ r₂)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hmv (by positivity : 0 ≤ 2 * (m : ℝ) * Real.sqrt (profFn α (1 / 2)))
      have hsimp : 2 * (m : ℝ) * Real.sqrt (profFn α (1 / 2)) *
          (((r₂ : ℝ) / (m : ℝ) - (r₁ : ℝ) / (m : ℝ)) / (2 * Real.sqrt (profFn α (1 / 2)))) =
          (m : ℝ) * ((r₂ : ℝ) / (m : ℝ) - (r₁ : ℝ) / (m : ℝ)) := by
        have hsqrt_ne : Real.sqrt (profFn α (1 / 2)) ≠ 0 := (Real.sqrt_pos.2 hhalf_pos).ne'
        field_simp
      rw [hsimp] at hmul
      have h1le : (1 : ℝ) ≤ (m : ℝ) * ((r₂ : ℝ) / (m : ℝ) - (r₁ : ℝ) / (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hdiff_ge (by positivity : 0 ≤ (m : ℝ))
        rwa [mul_one_div_cancel (by positivity : (m : ℝ) ≠ 0)] at this
      linarith
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have := hgap ht1_pos hlt ht2_le
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have := hgap ht2_pos hgt ht1_le
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hdiam_ub : Metric.diam (A : Set (EuclideanSpace ℝ (Fin m))) ≤ (m : ℝ) * (1 - 4 * α) := by
    refine Metric.diam_le_of_forall_dist_le (by nlinarith) ?_
    intro x hx y hy
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨a, _, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨b, _, rfl⟩
    rw [hdist_Φ a b]
    have ht_le : cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) ≤ h := cyclicDist_le_half hm_eq _ _
    have hu_le : (cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℝ) * (cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : 2 * cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) ≤ m)
      linarith
    have hprof_le := profFn_le_half_of_le hα_nn hα_hi hu_le
    have hsqrt_le :
        Real.sqrt (profFn α ((cyclicDist m (ruzsaPt p g a) (ruzsaPt p g b) : ℝ) / (m : ℝ))) ≤
          Real.sqrt (profFn α (1 / 2)) :=
      Real.sqrt_le_sqrt hprof_le
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le
      (by positivity : 0 ≤ 2 * (m : ℝ) * Real.sqrt (profFn α (1 / 2)))
    have hsq : Real.sqrt (profFn α (1 / 2)) * Real.sqrt (profFn α (1 / 2)) = profFn α (1 / 2) :=
      Real.mul_self_sqrt hhalf_pos.le
    calc _ ≤ 2 * (m : ℝ) * Real.sqrt (profFn α (1 / 2)) * Real.sqrt (profFn α (1 / 2)) := hmul
      _ = 2 * (m : ℝ) * (Real.sqrt (profFn α (1 / 2)) * Real.sqrt (profFn α (1 / 2))) := by ring
      _ = 2 * (m : ℝ) * profFn α (1 / 2) := by rw [hsq]
      _ = (m : ℝ) * (1 - 4 * α) := by rw [profFn_half]; ring
  have hdiam_lb := hN n hn_ge_N m A hA_card hA_sep
  have hm_cast : (m : ℝ) = (n : ℝ) ^ 2 + (n : ℝ) := by
    have hnat : m = n ^ 2 + n := by
      dsimp [m, n]
      have hp1 : p = (p - 1) + 1 := by omega
      calc p * (p - 1) = ((p - 1) + 1) * (p - 1) := by rw [← hp1]
        _ = (p - 1) ^ 2 + (p - 1) := by ring
    exact_mod_cast hnat
  have hnr : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_100
  rw [hm_cast] at hdiam_ub
  nlinarith

end Erdos670
