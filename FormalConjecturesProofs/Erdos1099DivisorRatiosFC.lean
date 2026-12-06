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

namespace Erdos1099

noncomputable def h (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1),
    ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i - 1) ^ α

/-! ### Section 1: Finite-set divisor-ratio functional and reduction lemmas -/

/-- Consecutive-ratio sum for an arbitrary finite set of natural numbers. -/
private noncomputable def H (α : ℝ) (S : Finset ℕ) : ℝ :=
  ∑ i : Fin (S.card - 1),
    ((S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) /
      (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ) - 1) ^ α

/-- Non-dependent `i`-th term of `H α S`. -/
private noncomputable def Hterm (α : ℝ) (S : Finset ℕ) (i : ℕ) : ℝ :=
  if hi : i + 1 < S.card then
    ((S.orderEmbOfFin rfl ⟨i + 1, hi⟩ : ℝ) /
      (S.orderEmbOfFin rfl ⟨i, by omega⟩ : ℝ) - 1) ^ α
  else 0

private lemma H_eq_sum_range (α : ℝ) (S : Finset ℕ) :
    H α S = ∑ i ∈ Finset.range (S.card - 1), Hterm α S i := by
  unfold H
  have h1 : ∀ i : Fin (S.card - 1),
      ((S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) /
        (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ) - 1) ^ α = Hterm α S i.1 := by
    intro i
    simp [Hterm, show i.1 + 1 < S.card by omega]
  simp_rw [h1]
  exact Fin.sum_univ_eq_sum_range (Hterm α S) (S.card - 1)

/-- A finite set `S` covers `[a, b]` with relative gap at most `δ`. -/
private def CoversWithGap (S : Finset ℕ) (a b : ℕ) (δ : ℝ) : Prop :=
  0 < a ∧ a ∈ S ∧ b ∈ S ∧ (∀ x ∈ S, a ≤ x ∧ x ≤ b) ∧
    ∀ x : ℝ, (a : ℝ) ≤ x → x < (b : ℝ) →
      ∃ y ∈ S, x < (y : ℝ) ∧ (y : ℝ) ≤ (1 + δ) * x

private lemma nth_dvd_eq_orderEmbOfFin {n : ℕ} (hn : 0 < n) (i : Fin n.divisors.card) :
    Nat.nth (· ∣ n) i.1 = n.divisors.orderEmbOfFin rfl i := by
  have hset : Set.ofPred (· ∣ n) = (n.divisors : Set ℕ) := by
    ext d; simp [Nat.mem_divisors, hn.ne']
  have hfin : (Set.ofPred (· ∣ n)).Finite := hset ▸ n.divisors.finite_toSet
  have hto : hfin.toFinset = n.divisors := by
    ext d; simp [hset]
  have hi : i.1 < hfin.toFinset.card := hto.symm ▸ i.2
  rw [Nat.nth_eq_orderEmbOfFin hfin hi]
  have hmem : ∀ k : Fin n.divisors.card,
      hfin.toFinset.orderEmbOfFin rfl ⟨k.1, hto.symm ▸ k.2⟩ ∈ n.divisors := fun k =>
    (Finset.ext_iff.mp hto _).mp (Finset.orderEmbOfFin_mem hfin.toFinset rfl ⟨k.1, hto.symm ▸ k.2⟩)
  have hmono : StrictMono (fun k : Fin n.divisors.card =>
      hfin.toFinset.orderEmbOfFin rfl ⟨k.1, hto.symm ▸ k.2⟩) := fun a b hab =>
    (hfin.toFinset.orderEmbOfFin rfl).strictMono hab
  exact congrFun (Finset.orderEmbOfFin_unique rfl hmem hmono) i

private lemma h_eq_H_divisors (α : ℝ) {n : ℕ} (hn : 0 < n) :
    h α n = H α n.divisors := by
  unfold h H
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := nth_dvd_eq_orderEmbOfFin hn ⟨i.1 + 1, by omega⟩
  have h0 := nth_dvd_eq_orderEmbOfFin hn ⟨i.1, by omega⟩
  simp only [h1, h0]

private lemma rpow_add_le_add_rpow {α u v : ℝ} (hα : 1 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ α + v ^ α ≤ (u + v) ^ α := by
  by_cases huv : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    have hα0 : α ≠ 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow hα0]
  · have hs : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
    have hu1 : u / (u + v) ≤ 1 := (div_le_one hs).mpr (by linarith)
    have hv1 : v / (u + v) ≤ 1 := (div_le_one hs).mpr (by linarith)
    have hu0 : 0 ≤ u / (u + v) := div_nonneg hu hs.le
    have hv0 : 0 ≤ v / (u + v) := div_nonneg hv hs.le
    have h1 : (u / (u + v)) ^ α ≤ u / (u + v) := Real.rpow_le_self_of_le_one hu0 hu1 hα
    have h2 : (v / (u + v)) ^ α ≤ v / (u + v) := Real.rpow_le_self_of_le_one hv0 hv1 hα
    have hsum : (u / (u + v)) ^ α + (v / (u + v)) ^ α ≤ 1 := by
      have : u / (u + v) + v / (u + v) = 1 := by field_simp
      linarith
    rw [Real.div_rpow hu hs.le, Real.div_rpow hv hs.le] at hsum
    have hpow_pos : 0 < (u + v) ^ α := Real.rpow_pos_of_pos hs α
    have hmul := mul_le_mul_of_nonneg_right hsum hpow_pos.le
    rw [add_mul, div_mul_cancel₀ _ hpow_pos.ne', div_mul_cancel₀ _ hpow_pos.ne', one_mul] at hmul
    exact hmul

private lemma ratio_gap_split {α a c b : ℝ} (hα : 1 ≤ α) (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b) :
    (c / a - 1) ^ α + (b / c - 1) ^ α ≤ (b / a - 1) ^ α := by
  have hc : 0 < c := lt_of_lt_of_le ha hac
  set u := c / a - 1
  set v := b / c - 1
  have hu : 0 ≤ u := by simp only [u, sub_nonneg, one_le_div ha]; exact hac
  have hv : 0 ≤ v := by simp only [v, sub_nonneg, one_le_div hc]; exact hcb
  have hba : u + v ≤ b / a - 1 := by
    have hid : b / a - 1 = u + v + u * v := by
      simp only [u, v]
      field_simp [ha.ne', hc.ne']
      ring
    nlinarith
  calc
    u ^ α + v ^ α ≤ (u + v) ^ α := rpow_add_le_add_rpow hα hu hv
    _ ≤ (b / a - 1) ^ α := Real.rpow_le_rpow (by linarith) hba (by linarith)

private lemma Hterm_nonneg {α : ℝ} {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) (i : ℕ) :
    0 ≤ Hterm α S i := by
  unfold Hterm
  split_ifs with hi
  · apply Real.rpow_nonneg
    have hlt : S.orderEmbOfFin rfl ⟨i, by omega⟩ < S.orderEmbOfFin rfl ⟨i + 1, hi⟩ :=
      (S.orderEmbOfFin rfl).strictMono (by show i < i + 1; omega)
    have h0 : 0 < (S.orderEmbOfFin rfl ⟨i, by omega⟩ : ℝ) :=
      Nat.cast_pos.mpr (hpos _ (Finset.orderEmbOfFin_mem S rfl _))
    rw [sub_nonneg, one_le_div h0]
    exact_mod_cast hlt.le
  · exact le_rfl

private lemma H_nonneg {α : ℝ} (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) : 0 ≤ H α S := by
  rw [H_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => Hterm_nonneg hpos i

private lemma orderEmbOfFin_erase_eq {T : Finset ℕ} {x : ℕ} (hx : x ∈ T)
    (k : Fin T.card) (hk : T.orderEmbOfFin rfl k = x)
    (j : Fin (T.erase x).card) :
    (T.erase x).orderEmbOfFin rfl j =
      T.orderEmbOfFin rfl ⟨if j.1 < k.1 then j.1 else j.1 + 1, by
        have hcard : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
        split_ifs <;> omega⟩ := by
  have hcard : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
  let g : Fin (T.erase x).card → ℕ := fun i =>
    T.orderEmbOfFin rfl ⟨if i.1 < k.1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    apply (T.orderEmbOfFin rfl).strictMono
    show (if a.1 < k.1 then a.1 else a.1 + 1) < (if b.1 < k.1 then b.1 else b.1 + 1)
    split_ifs <;> omega
  have hg_mem : ∀ i, g i ∈ T.erase x := by
    intro i
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.orderEmbOfFin_mem T rfl _⟩
    intro heq
    rw [← hk] at heq
    have hinj := (T.orderEmbOfFin rfl).injective heq
    have hval : (if i.1 < k.1 then i.1 else i.1 + 1) = k.1 := congrArg Fin.val hinj
    split_ifs at hval <;> omega
  exact (congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono) j).symm

private lemma H_le_H_erase {α : ℝ} (hα : 1 ≤ α) {T : Finset ℕ} (hpos : ∀ y ∈ T, 0 < y)
    {x : ℕ} (hx : x ∈ T) (hT : T.Nonempty)
    (hmin : T.min' hT < x) (hmax : x < T.max' hT) :
    H α T ≤ H α (T.erase x) := by
  have hx_range : x ∈ Set.range (T.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  rcases hx_range with ⟨k, hk⟩
  have hcard : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
  have hTpos : 0 < T.card := hT.card_pos
  have hk0 : 0 < k.1 := by
    by_contra h0
    have hk0' : k = ⟨0, hTpos⟩ := Fin.ext (by dsimp; omega)
    rw [hk0', Finset.orderEmbOfFin_zero rfl hTpos] at hk
    omega
  have hk_lt : k.1 + 1 < T.card := by
    by_contra htop
    have hkt : k = ⟨T.card - 1, by omega⟩ := Fin.ext (by dsimp; have := k.2; omega)
    rw [hkt, Finset.orderEmbOfFin_last rfl hTpos] at hk
    omega
  rw [H_eq_sum_range, H_eq_sum_range]
  have hm_eq : (T.erase x).card - 1 = (k.1 - 1) + 1 + (T.card - 2 - k.1) := by omega
  have hT_eq : T.card - 1 = (k.1 - 1) + 2 + (T.card - 2 - k.1) := by omega
  rw [hT_eq, hm_eq]
  simp only [Finset.sum_range_add]
  have hleft : ∑ i ∈ Finset.range (k.1 - 1), Hterm α T i =
      ∑ i ∈ Finset.range (k.1 - 1), Hterm α (T.erase x) i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 := orderEmbOfFin_erase_eq hx k hk ⟨i + 1, by omega⟩
    have h0 := orderEmbOfFin_erase_eq hx k hk ⟨i, by omega⟩
    simp only [Hterm, show i + 1 < T.card by omega, show i + 1 < (T.erase x).card by omega,
      ↓reduceDIte, h1, h0, show i + 1 < k.1 by omega, show i < k.1 by omega, ↓reduceIte]
  have hright :
      ∑ i ∈ Finset.range (T.card - 2 - k.1), Hterm α T (k.1 - 1 + 2 + i) =
      ∑ i ∈ Finset.range (T.card - 2 - k.1), Hterm α (T.erase x) (k.1 - 1 + 1 + i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 := orderEmbOfFin_erase_eq hx k hk ⟨k.1 - 1 + 1 + i + 1, by omega⟩
    have h0 := orderEmbOfFin_erase_eq hx k hk ⟨k.1 - 1 + 1 + i, by omega⟩
    have hif1 : ¬ (k.1 - 1 + 1 + i + 1 < k.1) := by omega
    have hif0 : ¬ (k.1 - 1 + 1 + i < k.1) := by omega
    simp only [Hterm, show k.1 - 1 + 2 + i + 1 < T.card by omega,
      show k.1 - 1 + 1 + i + 1 < (T.erase x).card by omega, ↓reduceDIte, h1, h0, hif1, hif0,
      ↓reduceIte]
    have he1 : (⟨k.1 - 1 + 2 + i + 1, by omega⟩ : Fin T.card) =
        ⟨k.1 - 1 + 1 + i + 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have he0 : (⟨k.1 - 1 + 2 + i, by omega⟩ : Fin T.card) =
        ⟨k.1 - 1 + 1 + i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [he1, he0]
  have hmid :
      ∑ i ∈ Finset.range 2, Hterm α T (k.1 - 1 + i) ≤
      ∑ i ∈ Finset.range 1, Hterm α (T.erase x) (k.1 - 1 + i) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    have h1 := orderEmbOfFin_erase_eq hx k hk ⟨k.1 - 1 + 1, by omega⟩
    have h0 := orderEmbOfFin_erase_eq hx k hk ⟨k.1 - 1, by omega⟩
    have hif1 : ¬ (k.1 - 1 + 1 < k.1) := by omega
    have hif0 : k.1 - 1 < k.1 := by omega
    simp only [Hterm, show k.1 - 1 + 1 < T.card by omega, show k.1 - 1 + 1 + 1 < T.card by omega,
      show k.1 - 1 + 1 < (T.erase x).card by omega, ↓reduceDIte, h1, h0, hif1, hif0, ↓reduceIte]
    have ha_pos : 0 < (T.orderEmbOfFin rfl ⟨k.1 - 1, by omega⟩ : ℝ) :=
      Nat.cast_pos.mpr (hpos _ (Finset.orderEmbOfFin_mem T rfl _))
    have hac : (T.orderEmbOfFin rfl ⟨k.1 - 1, by omega⟩ : ℝ) ≤
        (T.orderEmbOfFin rfl ⟨k.1 - 1 + 1, by omega⟩ : ℝ) := by
      exact_mod_cast (T.orderEmbOfFin rfl).monotone (by show k.1 - 1 ≤ k.1 - 1 + 1; omega)
    have hcb : (T.orderEmbOfFin rfl ⟨k.1 - 1 + 1, by omega⟩ : ℝ) ≤
        (T.orderEmbOfFin rfl ⟨k.1 - 1 + 1 + 1, by omega⟩ : ℝ) := by
      exact_mod_cast (T.orderEmbOfFin rfl).monotone (by show k.1 - 1 + 1 ≤ k.1 - 1 + 1 + 1; omega)
    exact ratio_gap_split hα ha_pos hac hcb
  linarith

private lemma H_mono_subset {α : ℝ} (hα : 1 ≤ α) {S T : Finset ℕ}
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : S ⊆ T) (hpos : ∀ y ∈ T, 0 < y)
    (hmin : S.min' hS = T.min' hT) (hmax : S.max' hS = T.max' hT) :
    H α T ≤ H α S := by
  suffices ∀ n (T : Finset ℕ) (hT : T.Nonempty), (T \ S).card = n →
      S ⊆ T → (∀ y ∈ T, 0 < y) → S.min' hS = T.min' hT → S.max' hS = T.max' hT →
      H α T ≤ H α S from
    this (T \ S).card T hT rfl hST hpos hmin hmax
  intro n
  induction n with
  | zero =>
    intro T hT hcard hST _ _ _
    have hsub : T \ S = ∅ := Finset.card_eq_zero.mp hcard
    have heq : T = S := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsub) hST
    rw [heq]
  | succ m ih =>
    intro T hT hcard hST hpos hmin hmax
    have hne : (T \ S).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    rw [Finset.mem_sdiff] at hx
    have hx_ne_min : x ≠ T.min' hT := by
      intro heq; rw [← hmin] at heq; exact hx.2 (heq ▸ Finset.min'_mem S hS)
    have hx_ne_max : x ≠ T.max' hT := by
      intro heq; rw [← hmax] at heq; exact hx.2 (heq ▸ Finset.max'_mem S hS)
    have hmin_lt : T.min' hT < x := lt_of_le_of_ne (Finset.min'_le T x hx.1) hx_ne_min.symm
    have hlt_max : x < T.max' hT := lt_of_le_of_ne (Finset.le_max' T x hx.1) hx_ne_max
    have hST' : S ⊆ T.erase x := Finset.subset_erase.mpr ⟨hST, hx.2⟩
    have hT' : (T.erase x).Nonempty := hS.mono hST'
    have hmin' : S.min' hS = (T.erase x).min' hT' := by
      apply le_antisymm
      · rw [hmin]
        exact Finset.min'_le _ _ (Finset.erase_subset x T (Finset.min'_mem _ hT'))
      · exact Finset.min'_le _ _ (hST' (Finset.min'_mem S hS))
    have hmax' : S.max' hS = (T.erase x).max' hT' := by
      apply le_antisymm
      · exact Finset.le_max' _ _ (hST' (Finset.max'_mem S hS))
      · rw [hmax]
        exact Finset.le_max' _ _ (Finset.erase_subset x T (Finset.max'_mem _ hT'))
    have hcard' : (T.erase x \ S).card = m := by
      have h1 : T.erase x \ S = (T \ S).erase x := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx)]
      omega
    calc
      H α T ≤ H α (T.erase x) := H_le_H_erase hα hpos hx.1 hT hmin_lt hlt_max
      _ ≤ H α S := ih (T.erase x) hT' hcard' hST'
          (fun y hy => hpos y (Finset.erase_subset x T hy)) hmin' hmax'

private lemma H_union_le_of_le {α : ℝ} (hα : 1 ≤ α) {A B : Finset ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hposA : ∀ x ∈ A, 0 < x) (hposB : ∀ x ∈ B, 0 < x)
    (hminAB : A.min' hA ≤ B.min' hB) (hover : B.min' hB ≤ A.max' hA) :
    H α (A ∪ B) ≤ H α A + H α B := by
  have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hposAB : ∀ x ∈ A ∪ B, 0 < x := by
    intro x hx; rcases Finset.mem_union.mp hx with h | h
    · exact hposA x h
    · exact hposB x h
  have hmin_union : (A ∪ B).min' hAB = A.min' hA := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_union_left B (Finset.min'_mem A hA))
    · refine Finset.le_min' _ _ _ fun x hx => ?_
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.min'_le A x h
      · exact le_trans hminAB (Finset.min'_le B x h)
  by_cases hmax : B.max' hB ≤ A.max' hA
  · have hmax_union : (A ∪ B).max' hAB = A.max' hA := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun x hx => ?_
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.le_max' A x h
        · exact le_trans (Finset.le_max' B x h) hmax
      · exact Finset.le_max' _ _ (Finset.mem_union_left B (Finset.max'_mem A hA))
    have hle := H_mono_subset hα hA hAB Finset.subset_union_left hposAB hmin_union.symm hmax_union.symm
    linarith [H_nonneg (α := α) B hposB]
  · push Not at hmax
    have hmax_union : (A ∪ B).max' hAB = B.max' hB := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun x hx => ?_
        rcases Finset.mem_union.mp hx with h | h
        · exact le_trans (Finset.le_max' A x h) hmax.le
        · exact Finset.le_max' B x h
      · exact Finset.le_max' _ _ (Finset.mem_union_right A (Finset.max'_mem B hB))
    let B' := B.filter (A.max' hA < ·)
    let U := A ∪ B'
    have hU : U.Nonempty := hA.mono Finset.subset_union_left
    have hUsub : U ⊆ A ∪ B := Finset.union_subset_union_right (Finset.filter_subset _ B)
    have hminU : U.min' hU = (A ∪ B).min' hAB := by
      rw [hmin_union]
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_union_left B' (Finset.min'_mem A hA))
      · refine Finset.le_min' _ _ _ fun x hx => ?_
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.min'_le A x h
        · exact le_trans hminAB (Finset.min'_le B x (Finset.mem_filter.mp h).1)
    have hmaxU : U.max' hU = (A ∪ B).max' hAB := by
      rw [hmax_union]
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun x hx => ?_
        rcases Finset.mem_union.mp hx with h | h
        · exact le_trans (Finset.le_max' A x h) hmax.le
        · exact Finset.le_max' B x (Finset.mem_filter.mp h).1
      · exact Finset.le_max' _ _ (Finset.mem_union_right A
          (Finset.mem_filter.mpr ⟨Finset.max'_mem B hB, hmax⟩))
    have hstep1 : H α (A ∪ B) ≤ H α U := H_mono_subset hα hU hAB hUsub hposAB hminU hmaxU
    let B_le := B.filter (· ≤ A.max' hA)
    have hdisj_B : Disjoint B_le B' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hB_split : B_le ∪ B' = B := by
      ext x
      simp only [B_le, B', Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hx : x ≤ A.max' hA
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj_U : Disjoint A B' := by
      rw [Finset.disjoint_left]
      intro x hxA hxB'
      have h1 := Finset.le_max' A x hxA
      have h2 := (Finset.mem_filter.mp hxB').2
      omega
    let k := B_le.card
    have hk_pos : 0 < k := Finset.card_pos.mpr
      ⟨B.min' hB, Finset.mem_filter.mpr ⟨Finset.min'_mem B hB, hover⟩⟩
    have hB'_pos : 0 < B'.card := Finset.card_pos.mpr
      ⟨B.max' hB, Finset.mem_filter.mpr ⟨Finset.max'_mem B hB, hmax⟩⟩
    have hBcard : k + B'.card = B.card := by
      rw [← Finset.card_union_of_disjoint hdisj_B, hB_split]
    have hUcard : U.card = A.card + B'.card := Finset.card_union_of_disjoint hdisj_U
    -- Identify the order embedding of `B` via `B_le` and `B'`
    let gB : Fin B.card → ℕ := fun i =>
      if hi : i.1 < k then B_le.orderEmbOfFin rfl ⟨i.1, hi⟩
      else B'.orderEmbOfFin rfl ⟨i.1 - k, by omega⟩
    have hgB_mono : StrictMono gB := by
      intro a b hab
      simp only [gB]
      split_ifs with ha hb hb
      · exact (B_le.orderEmbOfFin rfl).strictMono hab
      · have h1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B_le rfl ⟨a.1, ha⟩)).2
        have h2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B' rfl ⟨b.1 - k, by omega⟩)).2
        omega
      · omega
      · exact (B'.orderEmbOfFin rfl).strictMono (by show a.1 - k < b.1 - k; omega)
    have hgB_mem : ∀ i, gB i ∈ B := by
      intro i; simp only [gB]; split_ifs with hi
      · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B_le rfl _)).1
      · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B' rfl _)).1
    have hgB_eq : gB = ⇑(B.orderEmbOfFin rfl) :=
      Finset.orderEmbOfFin_unique rfl hgB_mem hgB_mono
    have hB_lt : ∀ i : Fin B.card, i.1 < k ↔ B.orderEmbOfFin rfl i ≤ A.max' hA := by
      intro i
      rw [← congrFun hgB_eq i]
      simp only [gB]
      split_ifs with hi
      · exact ⟨fun _ => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B_le rfl ⟨i.1, hi⟩)).2,
          fun _ => hi⟩
      · have h2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B' rfl ⟨i.1 - k, by omega⟩)).2
        exact ⟨fun h => absurd h hi, fun h => by omega⟩
    have hB_tail : ∀ j : Fin B'.card,
        B'.orderEmbOfFin rfl j = B.orderEmbOfFin rfl ⟨k + j.1, by omega⟩ := by
      intro j
      have hgi := congrFun hgB_eq ⟨k + j.1, by omega⟩
      simp only [gB, show ¬ (k + j.1 < k) by omega, ↓reduceDIte, Nat.add_sub_cancel_left] at hgi
      exact hgi
    -- Identify the order embedding of `U` as `A` followed by the tail of `B`
    let gU : Fin U.card → ℕ := fun i =>
      if hi : i.1 < A.card then A.orderEmbOfFin rfl ⟨i.1, hi⟩
      else B.orderEmbOfFin rfl ⟨k + (i.1 - A.card), by omega⟩
    have hgU_mono : StrictMono gU := by
      intro a b hab
      simp only [gU]
      split_ifs with ha hb hb
      · exact (A.orderEmbOfFin rfl).strictMono hab
      · have h1 := Finset.le_max' A _ (Finset.orderEmbOfFin_mem A rfl ⟨a.1, ha⟩)
        have h2 : A.max' hA < B.orderEmbOfFin rfl ⟨k + (b.1 - A.card), by omega⟩ := by
          have := (hB_lt ⟨k + (b.1 - A.card), by omega⟩).not.mp (by dsimp; omega)
          omega
        omega
      · omega
      · exact (B.orderEmbOfFin rfl).strictMono (by show k + (a.1 - A.card) < k + (b.1 - A.card); omega)
    have hgU_mem : ∀ i, gU i ∈ U := by
      intro i; simp only [gU]; split_ifs with hi
      · exact Finset.mem_union_left B' (Finset.orderEmbOfFin_mem A rfl _)
      · rw [← hB_tail ⟨i.1 - A.card, by omega⟩]
        exact Finset.mem_union_right A (Finset.orderEmbOfFin_mem B' rfl _)
    have hgU_eq : gU = ⇑(U.orderEmbOfFin rfl) :=
      Finset.orderEmbOfFin_unique rfl hgU_mem hgU_mono
    have hU_emb : ∀ i : Fin U.card, U.orderEmbOfFin rfl i = gU i := fun i =>
      (congrFun hgU_eq i).symm
    -- Now bound `H α U ≤ H α A + H α B`
    have hAcard_pos : 0 < A.card := hA.card_pos
    have hHU : H α U ≤ H α A + H α B := by
      rw [H_eq_sum_range, H_eq_sum_range, H_eq_sum_range]
      have hUsplit : U.card - 1 = (A.card - 1) + 1 + (B'.card - 1) := by omega
      have hBsplit : B.card - 1 = (k - 1) + 1 + (B'.card - 1) := by omega
      rw [hUsplit, hBsplit]
      simp only [Finset.sum_range_add]
      have hpart1 : ∑ i ∈ Finset.range (A.card - 1), Hterm α U i =
          ∑ i ∈ Finset.range (A.card - 1), Hterm α A i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp only [Hterm, show i + 1 < U.card by omega, show i + 1 < A.card by omega,
          ↓reduceDIte, hU_emb, gU, show i < A.card by omega]
      have hpart2 : ∑ i ∈ Finset.range 1, Hterm α U (A.card - 1 + i) ≤
          ∑ i ∈ Finset.range 1, Hterm α B (k - 1 + i) := by
        simp only [Finset.sum_range_one, add_zero]
        simp only [Hterm, show A.card - 1 + 1 < U.card by omega,
          show k - 1 + 1 < B.card by omega, ↓reduceDIte, hU_emb, gU,
          show ¬ (A.card - 1 + 1 < A.card) by omega, show A.card - 1 < A.card by omega]
        have hAmax_eq : A.orderEmbOfFin rfl ⟨A.card - 1, by omega⟩ = A.max' hA :=
          Finset.orderEmbOfFin_last rfl hAcard_pos
        have hidx_eq : (⟨k + (A.card - 1 + 1 - A.card), by omega⟩ : Fin B.card) =
            ⟨k - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hAmax_eq, hidx_eq]
        have hBk1_le : B.orderEmbOfFin rfl ⟨k - 1, by omega⟩ ≤ A.max' hA :=
          (hB_lt ⟨k - 1, by omega⟩).mp (by dsimp; omega)
        have hBk_gt : A.max' hA < B.orderEmbOfFin rfl ⟨k - 1 + 1, by omega⟩ := by
          have := (hB_lt ⟨k - 1 + 1, by omega⟩).not.mp (by dsimp; omega); omega
        have hpos1 : (0 : ℝ) < (B.orderEmbOfFin rfl ⟨k - 1, by omega⟩ : ℝ) :=
          Nat.cast_pos.mpr (hposB _ (Finset.orderEmbOfFin_mem B rfl _))
        have hpos2 : (0 : ℝ) < (A.max' hA : ℝ) :=
          Nat.cast_pos.mpr (hposA _ (Finset.max'_mem A hA))
        have hpos3 : (0 : ℝ) ≤ (B.orderEmbOfFin rfl ⟨k - 1 + 1, by omega⟩ : ℝ) :=
          Nat.cast_nonneg _
        have hle_div : (B.orderEmbOfFin rfl ⟨k - 1 + 1, by omega⟩ : ℝ) / (A.max' hA : ℝ) ≤
            (B.orderEmbOfFin rfl ⟨k - 1 + 1, by omega⟩ : ℝ) /
              (B.orderEmbOfFin rfl ⟨k - 1, by omega⟩ : ℝ) :=
          div_le_div_of_nonneg_left hpos3 hpos1 (by exact_mod_cast hBk1_le)
        have hnonneg : 0 ≤ (B.orderEmbOfFin rfl ⟨k - 1 + 1, by omega⟩ : ℝ) / (A.max' hA : ℝ) - 1 := by
          rw [sub_nonneg, one_le_div hpos2]; exact_mod_cast hBk_gt.le
        exact Real.rpow_le_rpow hnonneg (by linarith) (by linarith)
      have hpart3 : ∑ i ∈ Finset.range (B'.card - 1), Hterm α U (A.card - 1 + 1 + i) =
          ∑ i ∈ Finset.range (B'.card - 1), Hterm α B (k - 1 + 1 + i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp only [Hterm, show A.card - 1 + 1 + i + 1 < U.card by omega,
          show k - 1 + 1 + i + 1 < B.card by omega, ↓reduceDIte, hU_emb, gU,
          show ¬ (A.card - 1 + 1 + i + 1 < A.card) by omega,
          show ¬ (A.card - 1 + 1 + i < A.card) by omega]
        have he1 : (⟨k + (A.card - 1 + 1 + i + 1 - A.card), by omega⟩ : Fin B.card) =
            ⟨k - 1 + 1 + i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have he0 : (⟨k + (A.card - 1 + 1 + i - A.card), by omega⟩ : Fin B.card) =
            ⟨k - 1 + 1 + i, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [he1, he0]
      have hBhead_nonneg : 0 ≤ ∑ i ∈ Finset.range (k - 1), Hterm α B i :=
        Finset.sum_nonneg fun i _ => Hterm_nonneg hposB i
      linarith
    exact le_trans hstep1 hHU

private lemma H_union_le {α : ℝ} (hα : 1 ≤ α) {A B : Finset ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hposA : ∀ x ∈ A, 0 < x) (hposB : ∀ x ∈ B, 0 < x)
    (h1 : A.min' hA ≤ B.max' hB) (h2 : B.min' hB ≤ A.max' hA) :
    H α (A ∪ B) ≤ H α A + H α B := by
  rcases le_total (A.min' hA) (B.min' hB) with hle | hle
  · exact H_union_le_of_le hα hA hB hposA hposB hle h2
  · rw [Finset.union_comm, add_comm]
    exact H_union_le_of_le hα hB hA hposB hposA hle h1

private lemma H_image_div_eq {α : ℝ} {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (hS : ∀ d ∈ S, d ∣ N) :
    H α (S.image (N / ·)) = H α S := by
  have hpos : ∀ d ∈ S, 0 < d := fun d hd => Nat.pos_of_dvd_of_pos (hS d hd) hN
  have hinj : Set.InjOn (N / ·) (S : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a * (N / a) = N := Nat.mul_div_cancel' (hS a ha)
    have hb' : b * (N / b) = N := Nat.mul_div_cancel' (hS b hb)
    have hq_pos : 0 < N / a := Nat.div_pos (Nat.le_of_dvd hN (hS a ha)) (hpos a ha)
    dsimp only at hab
    rw [hab] at ha'
    exact Nat.eq_of_mul_eq_mul_right (hab ▸ hq_pos) (ha'.trans hb'.symm)
  have hcard : (S.image (N / ·)).card = S.card := Finset.card_image_of_injOn hinj
  let g : Fin (S.image (N / ·)).card → ℕ := fun i =>
    N / S.orderEmbOfFin rfl ⟨S.card - 1 - i.1, by omega⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    simp only [g]
    have hlt_idx : S.card - 1 - b.1 < S.card - 1 - a.1 := by omega
    have hlt : S.orderEmbOfFin rfl ⟨S.card - 1 - b.1, by omega⟩ <
        S.orderEmbOfFin rfl ⟨S.card - 1 - a.1, by omega⟩ :=
      (S.orderEmbOfFin rfl).strictMono hlt_idx
    set x := S.orderEmbOfFin rfl ⟨S.card - 1 - b.1, by omega⟩
    set y := S.orderEmbOfFin rfl ⟨S.card - 1 - a.1, by omega⟩
    have hx : x ∣ N := hS x (Finset.orderEmbOfFin_mem S rfl _)
    have hy : y ∣ N := hS y (Finset.orderEmbOfFin_mem S rfl _)
    have hmul_x : x * (N / x) = N := Nat.mul_div_cancel' hx
    have hmul_y : y * (N / y) = N := Nat.mul_div_cancel' hy
    have hpos_nx : 0 < N / x := Nat.div_pos (Nat.le_of_dvd hN hx)
      (hpos x (Finset.orderEmbOfFin_mem S rfl _))
    by_contra hle
    push Not at hle
    have hmul_lt : x * (N / x) < y * (N / y) := by
      calc x * (N / x) < y * (N / x) := Nat.mul_lt_mul_of_pos_right hlt hpos_nx
        _ ≤ y * (N / y) := Nat.mul_le_mul_left y hle
    omega
  have hg_mem : ∀ i, g i ∈ S.image (N / ·) := fun i =>
    Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem S rfl _)
  have hg_eq : g = ⇑((S.image (N / ·)).orderEmbOfFin rfl) :=
    Finset.orderEmbOfFin_unique rfl hg_mem hg_mono
  rw [H_eq_sum_range, H_eq_sum_range, hcard]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have he1 : (S.image (N / ·)).orderEmbOfFin rfl ⟨S.card - 1 - 1 - i + 1, by omega⟩ =
      N / S.orderEmbOfFin rfl ⟨S.card - 1 - (S.card - 1 - 1 - i + 1), by omega⟩ :=
    (congrFun hg_eq ⟨S.card - 1 - 1 - i + 1, by omega⟩).symm
  have he0 : (S.image (N / ·)).orderEmbOfFin rfl ⟨S.card - 1 - 1 - i, by omega⟩ =
      N / S.orderEmbOfFin rfl ⟨S.card - 1 - (S.card - 1 - 1 - i), by omega⟩ :=
    (congrFun hg_eq ⟨S.card - 1 - 1 - i, by omega⟩).symm
  simp only [Hterm, show S.card - 1 - 1 - i + 1 < (S.image (N / ·)).card by omega,
    show i + 1 < S.card by omega, ↓reduceDIte, he1, he0]
  have hidx1 : (⟨S.card - 1 - (S.card - 1 - 1 - i + 1), by omega⟩ : Fin S.card) =
      ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
  have hidx0 : (⟨S.card - 1 - (S.card - 1 - 1 - i), by omega⟩ : Fin S.card) =
      ⟨i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx1, hidx0]
  congr 2
  set d0 := S.orderEmbOfFin rfl ⟨i, by omega⟩
  set d1 := S.orderEmbOfFin rfl ⟨i + 1, by omega⟩
  have hd0 : d0 ∣ N := hS d0 (Finset.orderEmbOfFin_mem S rfl _)
  have hd1 : d1 ∣ N := hS d1 (Finset.orderEmbOfFin_mem S rfl _)
  have hd0_pos : (0 : ℝ) < (d0 : ℝ) := Nat.cast_pos.mpr (hpos d0 (Finset.orderEmbOfFin_mem S rfl _))
  have hd1_pos : (0 : ℝ) < (d1 : ℝ) := Nat.cast_pos.mpr (hpos d1 (Finset.orderEmbOfFin_mem S rfl _))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Nat.cast_div hd0 hd0_pos.ne', Nat.cast_div hd1 hd1_pos.ne']
  field_simp [hd0_pos.ne', hd1_pos.ne', hN_pos.ne']

private lemma h_le_two_mul_H_half {α : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : 0 < N)
    {S : Finset ℕ} (hS : S.Nonempty) (hSdvd : ∀ d ∈ S, d ∣ N)
    (h1 : 1 ∈ S) (hhalf : N ≤ S.max' hS * S.max' hS) :
    h α N ≤ 2 * H α S := by
  rw [h_eq_H_divisors α hN]
  have hSsub : S ⊆ N.divisors := fun d hd => Nat.mem_divisors.mpr ⟨hSdvd d hd, hN.ne'⟩
  let S' := S.image (N / ·)
  have hS' : S'.Nonempty := hS.image _
  have hS'sub : S' ⊆ N.divisors := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hSdvd d hd), hN.ne'⟩
  have hposN : ∀ d ∈ N.divisors, 0 < d := fun d hd => Nat.pos_of_mem_divisors hd
  have hposS : ∀ d ∈ S, 0 < d := fun d hd => hposN d (hSsub hd)
  have hposS' : ∀ d ∈ S', 0 < d := fun d hd => hposN d (hS'sub hd)
  have hminS : S.min' hS = 1 := by
    apply le_antisymm (Finset.min'_le S 1 h1)
    exact hposS _ (Finset.min'_mem S hS)
  have hmaxS' : S'.max' hS' = N := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun q hq => ?_
      exact Nat.le_of_dvd hN (Nat.dvd_of_mem_divisors (hS'sub hq))
    · have hNmem : N ∈ S' := by
        rw [← Nat.div_one N]; exact Finset.mem_image_of_mem _ h1
      exact Finset.le_max' S' N hNmem
  have hminS'_le : S'.min' hS' ≤ S.max' hS := by
    have hmem : N / S.max' hS ∈ S' := Finset.mem_image_of_mem _ (Finset.max'_mem S hS)
    have hle1 : S'.min' hS' ≤ N / S.max' hS := Finset.min'_le S' _ hmem
    exact le_trans hle1 (Nat.div_le_of_le_mul hhalf)
  have hdiv_ne : N.divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr hN.ne'⟩
  have hU_ne : (S ∪ S').Nonempty := hS.mono Finset.subset_union_left
  have hU_sub : S ∪ S' ⊆ N.divisors := Finset.union_subset hSsub hS'sub
  have hmin_eq : (S ∪ S').min' hU_ne = N.divisors.min' hdiv_ne := by
    apply le_antisymm
    · have h1U : 1 ∈ S ∪ S' := Finset.mem_union_left S' h1
      have : (S ∪ S').min' hU_ne ≤ 1 := Finset.min'_le _ 1 h1U
      have : 1 ≤ N.divisors.min' hdiv_ne := hposN _ (Finset.min'_mem _ hdiv_ne)
      omega
    · exact Finset.min'_le _ _ (hU_sub (Finset.min'_mem _ hU_ne))
  have hmax_eq : (S ∪ S').max' hU_ne = N.divisors.max' hdiv_ne := by
    apply le_antisymm
    · exact Finset.le_max' _ _ (hU_sub (Finset.max'_mem _ hU_ne))
    · have hNU : N ∈ S ∪ S' := Finset.mem_union_right S (hmaxS' ▸ Finset.max'_mem S' hS')
      have h1 : N ≤ (S ∪ S').max' hU_ne := Finset.le_max' _ N hNU
      have h2 : N.divisors.max' hdiv_ne ≤ N :=
        Nat.le_of_dvd hN (Nat.dvd_of_mem_divisors (Finset.max'_mem _ hdiv_ne))
      omega
  have hstep1 : H α N.divisors ≤ H α (S ∪ S') :=
    H_mono_subset hα hU_ne hdiv_ne hU_sub hposN hmin_eq hmax_eq
  have hstep2 : H α (S ∪ S') ≤ H α S + H α S' :=
    H_union_le hα hS hS' hposS hposS' (by rw [hminS, hmaxS']; omega) hminS'_le
  rw [H_image_div_eq hN hSdvd] at hstep2
  linarith

private lemma H_le_of_coversWithGap {α δ : ℝ} (hα : 1 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {S : Finset ℕ} {a b : ℕ} (hcov : CoversWithGap S a b δ) :
    H α S ≤ 2 * δ ^ (α - 1) * Real.log (b : ℝ) := by
  rcases hcov with ⟨ha_pos, haS, hbS, hbounds, hgap⟩
  have hpos : ∀ x ∈ S, 0 < x := fun x hx => lt_of_lt_of_le ha_pos (hbounds x hx).1
  have hstep_gap : ∀ i : Fin (S.card - 1),
      (S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) /
        (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ) - 1 ≤ δ := by
    intro i
    set s0 := S.orderEmbOfFin rfl ⟨i.1, by omega⟩
    set s1 := S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩
    have hs0S : s0 ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have hs1S : s1 ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have hs0_lt_s1 : s0 < s1 := (S.orderEmbOfFin rfl).strictMono (by show i.1 < i.1 + 1; omega)
    have hs0_ge_a : a ≤ s0 := (hbounds s0 hs0S).1
    have hs1_le_b : s1 ≤ b := (hbounds s1 hs1S).2
    have hs0_lt_b : (s0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le hs0_lt_s1 hs1_le_b
    rcases hgap (s0 : ℝ) (by exact_mod_cast hs0_ge_a) hs0_lt_b with ⟨y, hyS, hy_gt, hy_le⟩
    have hy_range : y ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hyS
    rcases hy_range with ⟨j, rfl⟩
    have hj_gt : i.1 < j.1 := by
      by_contra hle; push Not at hle
      have : S.orderEmbOfFin rfl j ≤ s0 := (S.orderEmbOfFin rfl).monotone hle
      have : (S.orderEmbOfFin rfl j : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast this
      linarith
    have hs1_le_y : s1 ≤ S.orderEmbOfFin rfl j :=
      (S.orderEmbOfFin rfl).monotone (by show i.1 + 1 ≤ j.1; omega)
    have hs0_pos : (0 : ℝ) < (s0 : ℝ) := Nat.cast_pos.mpr (hpos s0 hs0S)
    rw [sub_le_iff_le_add', div_le_iff₀ hs0_pos]
    calc
      (s1 : ℝ) ≤ (S.orderEmbOfFin rfl j : ℝ) := by exact_mod_cast hs1_le_y
      _ ≤ (1 + δ) * (s0 : ℝ) := hy_le
  have hterm : ∀ i : Fin (S.card - 1),
      ((S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) /
        (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ) - 1) ^ α ≤
      2 * δ ^ (α - 1) * (Real.log (S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) -
        Real.log (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ)) := by
    intro i
    let n0 := S.orderEmbOfFin rfl ⟨i.1, by omega⟩
    let n1 := S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩
    have hn0_pos : 0 < n0 := hpos _ (Finset.orderEmbOfFin_mem S rfl _)
    have hn1_pos : 0 < n1 := hpos _ (Finset.orderEmbOfFin_mem S rfl _)
    have hn_lt : n0 < n1 := (S.orderEmbOfFin rfl).strictMono (by show i.1 < i.1 + 1; omega)
    have hs0_pos : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hn0_pos
    have hs1_pos : (0 : ℝ) < (n1 : ℝ) := Nat.cast_pos.mpr hn1_pos
    have hs_lt : (n0 : ℝ) < (n1 : ℝ) := Nat.cast_lt.mpr hn_lt
    set u : ℝ := (n1 : ℝ) / (n0 : ℝ) - 1
    have hu_pos : 0 < u := by simp only [u, sub_pos, one_lt_div hs0_pos]; exact hs_lt
    have hu_le : u ≤ δ := hstep_gap i
    have hlog_ge : u / 2 ≤ Real.log ((n1 : ℝ) / (n0 : ℝ)) := by
      have hinv := Real.log_le_sub_one_of_pos (div_pos hs0_pos hs1_pos)
      rw [Real.log_div hs0_pos.ne' hs1_pos.ne'] at hinv
      rw [Real.log_div hs1_pos.ne' hs0_pos.ne']
      have h1 : 1 - (n0 : ℝ) / (n1 : ℝ) ≤ Real.log (n1 : ℝ) - Real.log (n0 : ℝ) := by linarith
      have h2 : u / 2 ≤ 1 - (n0 : ℝ) / (n1 : ℝ) := by
        have hs1_le : (n1 : ℝ) ≤ 2 * (n0 : ℝ) := by
          have : (n1 : ℝ) / (n0 : ℝ) ≤ 2 := by linarith
          exact (div_le_iff₀ hs0_pos).mp this
        have hid : 1 - (n0 : ℝ) / (n1 : ℝ) = u * (n0 : ℝ) / (n1 : ℝ) := by
          simp only [u]; field_simp [hs0_pos.ne', hs1_pos.ne']
        rw [hid, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs1_pos]
        nlinarith
      linarith
    have hu_rpow : u ^ α = u ^ (α - 1) * u := by
      rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
    have hpow_le : u ^ (α - 1) ≤ δ ^ (α - 1) :=
      Real.rpow_le_rpow hu_pos.le hu_le (by linarith)
    change u ^ α ≤ 2 * δ ^ (α - 1) * (Real.log (n1 : ℝ) - Real.log (n0 : ℝ))
    rw [hu_rpow, ← Real.log_div hs1_pos.ne' hs0_pos.ne']
    have hδpow_nn : 0 ≤ δ ^ (α - 1) := Real.rpow_nonneg hδ0.le _
    calc
      u ^ (α - 1) * u ≤ δ ^ (α - 1) * u := mul_le_mul_of_nonneg_right hpow_le hu_pos.le
      _ ≤ δ ^ (α - 1) * (2 * Real.log ((n1 : ℝ) / (n0 : ℝ))) := by nlinarith
      _ = 2 * δ ^ (α - 1) * Real.log ((n1 : ℝ) / (n0 : ℝ)) := by ring
  let Lfun : ℕ → ℝ := fun i =>
    if hi : i < S.card then Real.log (S.orderEmbOfFin rfl ⟨i, hi⟩ : ℝ) else 0
  have hS_ne : S.Nonempty := ⟨a, haS⟩
  have hScard_pos : 0 < S.card := hS_ne.card_pos
  have htele : ∑ i : Fin (S.card - 1),
      (Real.log (S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) -
        Real.log (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ)) =
      Lfun (S.card - 1) - Lfun 0 := by
    have h1 : ∑ i : Fin (S.card - 1),
        (Real.log (S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) -
          Real.log (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ)) =
        ∑ i : Fin (S.card - 1), (Lfun (i.1 + 1) - Lfun i.1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Lfun, show i.1 + 1 < S.card by omega, show i.1 < S.card by omega]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => Lfun (i + 1) - Lfun i), Finset.sum_range_sub]
  have hLtop : Lfun (S.card - 1) ≤ Real.log (b : ℝ) := by
    simp only [Lfun, show S.card - 1 < S.card by omega, ↓reduceDIte]
    have hmem := Finset.orderEmbOfFin_mem S rfl ⟨S.card - 1, by omega⟩
    exact Real.log_le_log (Nat.cast_pos.mpr (hpos _ hmem)) (by exact_mod_cast (hbounds _ hmem).2)
  have hLbot : 0 ≤ Lfun 0 := by
    simp only [Lfun, hScard_pos, ↓reduceDIte]
    have hmem := Finset.orderEmbOfFin_mem S rfl ⟨0, hScard_pos⟩
    exact Real.log_nonneg (by exact_mod_cast hpos _ hmem)
  have hδpow_nn : 0 ≤ δ ^ (α - 1) := Real.rpow_nonneg hδ0.le _
  unfold H
  calc
    ∑ i : Fin (S.card - 1),
        ((S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) /
          (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ) - 1) ^ α
      ≤ ∑ i : Fin (S.card - 1),
          2 * δ ^ (α - 1) * (Real.log (S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) -
            Real.log (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * δ ^ (α - 1) * ∑ i : Fin (S.card - 1),
          (Real.log (S.orderEmbOfFin rfl ⟨i.1 + 1, by omega⟩ : ℝ) -
            Real.log (S.orderEmbOfFin rfl ⟨i.1, by omega⟩ : ℝ)) := by
        rw [Finset.mul_sum]
    _ = 2 * δ ^ (α - 1) * (Lfun (S.card - 1) - Lfun 0) := by rw [htele]
    _ ≤ 2 * δ ^ (α - 1) * Real.log (b : ℝ) := by nlinarith

private lemma H_Icc_le {α : ℝ} (hα : 1 < α) (n : ℕ) :
    H α (Finset.Icc 1 n) ≤ ∑' k : ℕ, ((k : ℝ) ^ α)⁻¹ := by
  have hs : Summable (fun k : ℕ => ((k : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα
  by_cases hn : n = 0
  · subst hn
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, H_eq_sum_range]
    simp only [Finset.card_empty, Nat.zero_sub, Finset.range_zero, Finset.sum_empty]
    exact tsum_nonneg fun k => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) α)
  · have hcard : (Finset.Icc 1 n).card = n := by simp
    let g : Fin (Finset.Icc 1 n).card → ℕ := fun i => i.1 + 1
    have hg_mono : StrictMono g := fun a b hab => Nat.add_lt_add_right hab 1
    have hg_mem : ∀ i, g i ∈ Finset.Icc 1 n := fun i => by
      have hi : i.1 < n := by have := i.2; omega
      exact Finset.mem_Icc.mpr ⟨by simp only [g]; omega, by simp only [g]; omega⟩
    have hg_eq : g = ⇑((Finset.Icc 1 n).orderEmbOfFin rfl) :=
      Finset.orderEmbOfFin_unique rfl hg_mem hg_mono
    have hemb : ∀ i : Fin (Finset.Icc 1 n).card,
        (Finset.Icc 1 n).orderEmbOfFin rfl i = i.1 + 1 := fun i =>
      (congrFun hg_eq i).symm
    have hsum : H α (Finset.Icc 1 n) = ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) ^ α)⁻¹ := by
      rw [H_eq_sum_range, hcard]
      have hshift : Finset.Ico 1 n = (Finset.range (n - 1)).image (· + 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hshift, Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [Hterm, show i + 1 < (Finset.Icc 1 n).card by omega, ↓reduceDIte]
      rw [hemb ⟨i + 1, by omega⟩, hemb ⟨i, by omega⟩]
      have hi1 : (0 : ℝ) < (i + 1 : ℝ) := by positivity
      have hrat : ((i + 1 + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) - 1 = ((i + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hi1.ne']; ring
      rw [hrat, Real.inv_rpow (Nat.cast_nonneg (i + 1))]
    rw [hsum]
    exact hs.sum_le_tsum (Finset.Ico 1 n)
      (fun k _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) α))

/-! ### Section 2: Elementary LCM bounds and arithmetic progression counting -/

private def L (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

private lemma L_pos (n : ℕ) : 0 < L n := by
  unfold L
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  have h1 := (Finset.mem_Icc.mp hx).1
  simp only [id_eq] at hx0
  omega

private lemma dvd_L {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ L n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

private lemma L_dvd_L_of_le {m n : ℕ} (hmn : m ≤ n) : L m ∣ L n :=
  Finset.lcm_dvd fun _ hk => dvd_L (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hmn)

private lemma L_dvd_factorial (n : ℕ) : L n ∣ n.factorial :=
  Finset.lcm_dvd fun _ hk => Nat.dvd_factorial (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

private lemma two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ Nat.choose (2 * m) m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.choose (2 * (k + 1)) (k + 1) =
        Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
      congr 1; omega
    have hmono : Nat.choose (2 * k) k ≤ Nat.choose (2 * k + 1) k :=
      Nat.choose_le_choose k (by omega)
    rw [h1, hsym, pow_succ]
    omega

private lemma centralBinom_dvd_L (m : ℕ) : Nat.choose (2 * m) m ∣ L (2 * m) := by
  have hcb_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  rw [← Nat.factorization_le_iff_dvd hcb_pos.ne' (L_pos (2 * m)).ne']
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    by_cases hm : m = 0
    · subst hm; simp
    · have hfac : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
        simpa [show 2 * m - m = m by omega] using h
      have hv_eq : padicValNat p (Nat.choose (2 * m) m) + 2 * padicValNat p m.factorial =
          padicValNat p (2 * m).factorial := by
        have h1 := congrArg (padicValNat p) hfac
        rw [padicValNat.mul (mul_ne_zero hcb_pos.ne' (Nat.factorial_ne_zero m))
              (Nat.factorial_ne_zero m),
            padicValNat.mul hcb_pos.ne' (Nat.factorial_ne_zero m)] at h1
        omega
      set b := Nat.log p (2 * m) + 1
      have hlog1 : Nat.log p (2 * m) < b := by omega
      have hlog2 : Nat.log p m < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog1
      rw [padicValNat_factorial hlog1, padicValNat_factorial hlog2] at hv_eq
      have hv_le : padicValNat p (Nat.choose (2 * m) m) ≤ Nat.log p (2 * m) := by
        have hsum_le : ∑ i ∈ Finset.Ico 1 b, (2 * m) / p ^ i ≤
            2 * (∑ i ∈ Finset.Ico 1 b, m / p ^ i) + (Finset.Ico 1 b).card := by
          calc
            ∑ i ∈ Finset.Ico 1 b, (2 * m) / p ^ i
              ≤ ∑ i ∈ Finset.Ico 1 b, (2 * (m / p ^ i) + 1) :=
                Finset.sum_le_sum fun i _ => by
                  have hpi_pos : 0 < p ^ i := pow_pos hp.pos i
                  have hdm := Nat.div_add_mod m (p ^ i)
                  have hmod : m % p ^ i < p ^ i := Nat.mod_lt m hpi_pos
                  have hlt : 2 * m < p ^ i * (2 * (m / p ^ i) + 2) := by nlinarith
                  have hdiv_lt : 2 * m / p ^ i < 2 * (m / p ^ i) + 2 :=
                    Nat.div_lt_of_lt_mul hlt
                  omega
            _ = ∑ i ∈ Finset.Ico 1 b, 2 * (m / p ^ i) + ∑ _i ∈ Finset.Ico 1 b, 1 :=
                Finset.sum_add_distrib
            _ = 2 * (∑ i ∈ Finset.Ico 1 b, m / p ^ i) + (Finset.Ico 1 b).card := by
                rw [Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
        have hcard_ico : (Finset.Ico 1 b).card = Nat.log p (2 * m) := by simp [b]
        omega
      have hpow_le : p ^ padicValNat p (Nat.choose (2 * m) m) ≤ 2 * m :=
        le_trans (Nat.pow_le_pow_right hp.pos hv_le) (Nat.pow_log_le_self p (by omega))
      have hpow_dvd : p ^ padicValNat p (Nat.choose (2 * m) m) ∣ L (2 * m) :=
        dvd_L (Nat.one_le_pow _ _ hp.pos) hpow_le
      rw [Nat.factorization_def _ hp]
      exact (hp.pow_dvd_iff_le_factorization (L_pos (2 * m)).ne').mp hpow_dvd
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma two_pow_half_le_L (n : ℕ) : 2 ^ (n / 2) ≤ L n := by
  have h1 : 2 ^ (n / 2) ≤ Nat.choose (2 * (n / 2)) (n / 2) := two_pow_le_centralBinom (n / 2)
  have h2 : Nat.choose (2 * (n / 2)) (n / 2) ≤ L (2 * (n / 2)) :=
    Nat.le_of_dvd (L_pos _) (centralBinom_dvd_L (n / 2))
  have h3 : L (2 * (n / 2)) ≤ L n :=
    Nat.le_of_dvd (L_pos n) (L_dvd_L_of_le (by omega))
  omega

/-- Number of `u ∈ [a, a + len)` with `m ∣ Q * u + c` when `Nat.Coprime Q m`. -/
private lemma card_filter_dvd_ap_le {a len Q c m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime Q m) :
    ((Finset.Ico a (a + len)).filter (fun u => m ∣ Q * u + c)).card ≤ len / m + 1 := by
  let S := (Finset.Ico a (a + len)).filter (fun u => m ∣ Q * u + c)
  have hmaps : ∀ u ∈ S, (u - a) / m ∈ Finset.range (len / m + 1) := by
    intro u hu
    rw [Finset.mem_range]
    have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
    have hlt : u - a < len := by omega
    have hle : (u - a) / m ≤ len / m := Nat.div_le_div_right hlt.le
    omega
  have hinj_le : ∀ u₁ u₂, u₁ ∈ S → u₂ ∈ S → (u₁ - a) / m = (u₂ - a) / m → u₁ ≤ u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ heq hle
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
    have hdiff_lt : u₂ - u₁ < m := by
      have h1 := Nat.div_add_mod (u₁ - a) m
      have h2 := Nat.div_add_mod (u₂ - a) m
      have hmod1 : (u₁ - a) % m < m := Nat.mod_lt _ hm
      have hmod2 : (u₂ - a) % m < m := Nat.mod_lt _ hm
      rw [heq] at h1
      omega
    have hdvd_diff : m ∣ Q * (u₂ - u₁) := by
      have hsub : (Q * u₂ + c) - (Q * u₁ + c) = Q * (u₂ - u₁) := by
        have : Q * u₁ ≤ Q * u₂ := Nat.mul_le_mul_left Q hle
        rw [Nat.mul_sub_left_distrib]; omega
      rw [← hsub]
      exact Nat.dvd_sub hu₂.2 hu₁.2
    have hm_dvd : m ∣ (u₂ - u₁) := hcop.symm.dvd_of_dvd_mul_left hdvd_diff
    have hzero : u₂ - u₁ = 0 := by
      by_contra hne
      have : m ≤ u₂ - u₁ := Nat.le_of_dvd (by omega) hm_dvd
      omega
    omega
  have hinj : Set.InjOn (fun u => (u - a) / m) (S : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    rcases le_total u₁ u₂ with hle | hle
    · exact hinj_le u₁ u₂ hu₁ hu₂ heq hle
    · exact (hinj_le u₂ u₁ hu₂ hu₁ heq.symm hle).symm
  calc
    S.card ≤ (Finset.range (len / m + 1)).card :=
      Finset.card_le_card_of_injOn (fun u => (u - a) / m) hmaps hinj
    _ = len / m + 1 := Finset.card_range _

/-! ### Section 3: Iterated forward differences and finite-difference ratio blocks -/

/-- Forward difference quotient with step `s`. -/
private noncomputable def fwdDiff (s : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (f (y + s) - f y) / s

/-- Iterated forward difference quotient along a list of steps. -/
private noncomputable def iterFwdDiff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, y => f y
  | s :: ss, f, y => fwdDiff s (iterFwdDiff ss f) y

/-- The `m`-th derivative of `Real.log` on `(0, ∞)`. -/
private noncomputable def logDeriv : ℕ → ℝ → ℝ
  | 0, y => Real.log y
  | m + 1, y => (-1 : ℝ) ^ m * (m.factorial : ℝ) / y ^ (m + 1)

private lemma hasDerivAt_logDeriv (m : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (logDeriv m) (logDeriv (m + 1) y) y := by
  cases m with
  | zero =>
    have hf : logDeriv 0 = Real.log := funext fun _ => rfl
    rw [hf]
    have h := Real.hasDerivAt_log hy.ne'
    simpa [logDeriv] using h
  | succ k =>
    have hf : logDeriv (k + 1) = fun x : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) / x ^ (k + 1) :=
      funext fun _ => rfl
    rw [hf]
    simp only [logDeriv]
    have hpow : HasDerivAt (fun x : ℝ => x ^ (k + 1)) ((k + 1 : ℕ) * y ^ k) y :=
      hasDerivAt_pow (k + 1) y
    have hpow_ne : y ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hy.ne'
    have hinv : HasDerivAt (fun x : ℝ => (x ^ (k + 1))⁻¹)
        (-((k + 1 : ℕ) * y ^ k) / (y ^ (k + 1)) ^ 2) y := hpow.inv hpow_ne
    have hmul := hinv.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ))
    have hfun : (fun x : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * (x ^ (k + 1))⁻¹) =
        (fun x : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) / x ^ (k + 1)) := by
      ext x; rw [div_eq_mul_inv]
    rw [hfun] at hmul
    convert hmul using 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hy.ne']
    ring

private lemma hasDerivAt_iterFwdDiff_logDeriv (ss : List ℝ) (hss : ∀ s ∈ ss, 0 < s) (m : ℕ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (iterFwdDiff ss (logDeriv m)) (iterFwdDiff ss (logDeriv (m + 1)) y) y := by
  induction ss generalizing m y with
  | nil => exact hasDerivAt_logDeriv m hy
  | cons s ss ih =>
    have hs : 0 < s := hss s (by simp)
    have hss' : ∀ t ∈ ss, 0 < t := fun t ht => hss t (by simp [ht])
    have h1 : HasDerivAt (fun x => iterFwdDiff ss (logDeriv m) (x + s))
        (iterFwdDiff ss (logDeriv (m + 1)) (y + s)) y := by
      have hcomp := (ih hss' m (by linarith : 0 < y + s)).comp y
        ((hasDerivAt_id y).add_const s)
      simpa [Function.comp_def] using hcomp
    have h2 : HasDerivAt (iterFwdDiff ss (logDeriv m)) (iterFwdDiff ss (logDeriv (m + 1)) y) y :=
      ih hss' m hy
    exact (h1.sub h2).div_const s

private lemma iterFwdDiff_logDeriv_mvt (ss : List ℝ) (hss : ∀ s ∈ ss, 0 < s) (m : ℕ)
    {y : ℝ} (hy : 0 < y) :
    ∃ θ ∈ Set.Icc 0 ss.sum,
      iterFwdDiff ss (logDeriv m) y = logDeriv (m + ss.length) (y + θ) := by
  induction ss generalizing m y with
  | nil =>
    exact ⟨0, by simp, by simp [iterFwdDiff]⟩
  | cons s ss ih =>
    have hs : 0 < s := hss s (by simp)
    have hss' : ∀ t ∈ ss, 0 < t := fun t ht => hss t (by simp [ht])
    have hcont : ContinuousOn (iterFwdDiff ss (logDeriv m)) (Set.Icc y (y + s)) := fun t ht =>
      (hasDerivAt_iterFwdDiff_logDeriv ss hss' m (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo y (y + s),
        HasDerivAt (iterFwdDiff ss (logDeriv m)) (iterFwdDiff ss (logDeriv (m + 1)) t) t :=
      fun t ht => hasDerivAt_iterFwdDiff_logDeriv ss hss' m (by linarith [ht.1])
    rcases exists_hasDerivAt_eq_slope (iterFwdDiff ss (logDeriv m))
        (iterFwdDiff ss (logDeriv (m + 1))) (by linarith : y < y + s) hcont hderiv with
      ⟨c, hc, hslope⟩
    have hc_pos : 0 < c := by linarith [hc.1]
    have hfwd : iterFwdDiff (s :: ss) (logDeriv m) y = iterFwdDiff ss (logDeriv (m + 1)) c := by
      simp only [iterFwdDiff, fwdDiff]
      rw [hslope]
      congr 1; ring
    rcases ih hss' (m + 1) hc_pos with ⟨θ₂, hθ₂, hval⟩
    refine ⟨(c - y) + θ₂, ?_, ?_⟩
    · constructor
      · linarith [hc.1, hθ₂.1]
      · simp only [List.sum_cons]; linarith [hc.2, hθ₂.2]
    · rw [hfwd, hval]
      have hlen : m + 1 + ss.length = m + (s :: ss).length := by simp; omega
      have harg : c + θ₂ = y + (c - y + θ₂) := by ring
      rw [hlen, harg]

/-- Dyadic step list `[2^(d-1), ..., 2, 1]`. -/
private def dyadicSteps : ℕ → List ℝ
  | 0 => []
  | d + 1 => ((2 ^ d : ℕ) : ℝ) :: dyadicSteps d

private lemma dyadicSteps_pos (d : ℕ) : ∀ s ∈ dyadicSteps d, 0 < s := by
  induction d with
  | zero => simp [dyadicSteps]
  | succ k ih =>
    intro s hs
    simp only [dyadicSteps, List.mem_cons] at hs
    rcases hs with rfl | hs
    · positivity
    · exact ih s hs

private lemma dyadicSteps_length (d : ℕ) : (dyadicSteps d).length = d := by
  induction d with
  | zero => simp [dyadicSteps]
  | succ k ih => simp [dyadicSteps, ih]

private lemma dyadicSteps_sum (d : ℕ) : (dyadicSteps d).sum = ((2 ^ d : ℕ) : ℝ) - 1 := by
  induction d with
  | zero => simp [dyadicSteps]
  | succ k ih =>
    simp only [dyadicSteps, List.sum_cons, ih, pow_succ]
    push_cast
    ring

/-- Product `∏_{j < d} 2^j`. -/
private def powProd : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 ^ d * powProd d

private lemma powProd_pos (d : ℕ) : 0 < powProd d := by
  induction d with
  | zero => simp [powProd]
  | succ k ih => exact Nat.mul_pos (pow_pos (by omega) k) ih

/-- Constant `C_d = (∏_{j < d} 2^j) * (d - 1)!`. -/
private def ratioConst (d : ℕ) : ℕ := powProd d * (d - 1).factorial

private lemma ratioConst_pos (d : ℕ) : 1 ≤ ratioConst d :=
  Nat.mul_pos (powProd_pos d) (Nat.factorial_pos (d - 1))

/-- Recursive `d`-th logarithmic difference of `Real.log`. -/
private noncomputable def logR : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, y => Real.log (y + 1) - Real.log y
  | d + 2, y => logR (d + 1) y - logR (d + 1) (y + ((2 ^ (d + 1) : ℕ) : ℝ))

private lemma logR_eq_iterFwdDiff (d : ℕ) (hd : 1 ≤ d) (y : ℝ) :
    logR d y = (-1 : ℝ) ^ (d - 1) * (powProd d : ℝ) *
      iterFwdDiff (dyadicSteps d) (logDeriv 0) y := by
  induction d generalizing y with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [logR, powProd, dyadicSteps, iterFwdDiff, fwdDiff, logDeriv]
    | succ m =>
      have hih1 := ih (by omega) y
      have hih2 := ih (by omega) (y + ((2 ^ (m + 1) : ℕ) : ℝ))
      simp only [logR, hih1, hih2, dyadicSteps, iterFwdDiff, fwdDiff, powProd]
      have h2pos : ((2 ^ (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow_neg : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
      simp only [Nat.add_sub_cancel] at hih1 hih2 ⊢
      push_cast
      rw [hpow_neg]
      field_simp [h2pos]
      ring

private lemma logR_bounds {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    (ratioConst d : ℝ) / (y + ((2 ^ d : ℕ) : ℝ)) ^ d ≤ logR d y ∧
    logR d y ≤ (ratioConst d : ℝ) / y ^ d := by
  rw [logR_eq_iterFwdDiff d hd y]
  rcases iterFwdDiff_logDeriv_mvt (dyadicSteps d) (dyadicSteps_pos d) 0 hy with ⟨θ, hθ, hval⟩
  rw [hval, zero_add, dyadicSteps_length]
  have hd_eq : d = (d - 1) + 1 := by omega
  have hlogD : logDeriv d (y + θ) =
      (-1 : ℝ) ^ (d - 1) * ((d - 1).factorial : ℝ) / (y + θ) ^ d := by
    conv_lhs => rw [hd_eq]
    simp only [logDeriv, ← hd_eq]
  rw [hlogD]
  have hsign : (-1 : ℝ) ^ (d - 1) * (-1 : ℝ) ^ (d - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hval_eq : (-1 : ℝ) ^ (d - 1) * (powProd d : ℝ) *
      ((-1 : ℝ) ^ (d - 1) * ((d - 1).factorial : ℝ) / (y + θ) ^ d) =
      (ratioConst d : ℝ) / (y + θ) ^ d := by
    simp only [ratioConst, Nat.cast_mul]
    calc
      (-1 : ℝ) ^ (d - 1) * (powProd d : ℝ) *
          ((-1 : ℝ) ^ (d - 1) * ((d - 1).factorial : ℝ) / (y + θ) ^ d)
        = ((-1 : ℝ) ^ (d - 1) * (-1 : ℝ) ^ (d - 1)) *
            ((powProd d : ℝ) * ((d - 1).factorial : ℝ)) / (y + θ) ^ d := by ring
      _ = (powProd d : ℝ) * ((d - 1).factorial : ℝ) / (y + θ) ^ d := by rw [hsign, one_mul]
  rw [hval_eq]
  have hC_nn : 0 ≤ (ratioConst d : ℝ) := Nat.cast_nonneg _
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ1 : θ ≤ ((2 ^ d : ℕ) : ℝ) := by
    have := hθ.2; rw [dyadicSteps_sum] at this; linarith
  have hyθ_pos : 0 < y + θ := by linarith
  constructor
  · exact div_le_div_of_nonneg_left hC_nn (pow_pos hyθ_pos d)
      (pow_le_pow_left₀ hyθ_pos.le (by linarith) d)
  · exact div_le_div_of_nonneg_left hC_nn (pow_pos hy d)
      (pow_le_pow_left₀ hy.le (by linarith) d)

/-- Denominator and numerator products of the `d`-th finite-difference block. -/
private def blockAB : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1, 1)
  | 1, Q, u => (Q * u + 1, Q * (u + 1) + 1)
  | d + 2, Q, u =>
    let p1 := blockAB (d + 1) Q u
    let p2 := blockAB (d + 1) Q (u + 2 ^ (d + 1))
    (p1.1 * p2.2, p1.2 * p2.1)

private def blockA (d Q u : ℕ) : ℕ := (blockAB d Q u).1
private def blockB (d Q u : ℕ) : ℕ := (blockAB d Q u).2

private lemma blockA_pos_and_blockB_pos (d Q u : ℕ) :
    0 < blockA d Q u ∧ 0 < blockB d Q u := by
  induction d generalizing u with
  | zero => simp [blockA, blockB, blockAB]
  | succ k ih =>
    cases k with
    | zero => simp [blockA, blockB, blockAB]
    | succ m =>
      have h1 := ih u
      have h2 := ih (u + 2 ^ (m + 1))
      simp only [blockA, blockB, blockAB] at h1 h2 ⊢
      exact ⟨Nat.mul_pos h1.1 h2.2, Nat.mul_pos h1.2 h2.1⟩

private lemma blockA_mul_blockB (d : ℕ) (hd : 1 ≤ d) (Q u : ℕ) :
    blockA d Q u * blockB d Q u = ∏ j ∈ Finset.range (2 ^ d), (Q * (u + j) + 1) := by
  induction d generalizing u with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [blockA, blockB, blockAB, Finset.prod_range_succ]
    | succ m =>
      have h1 := ih (by omega) u
      have h2 := ih (by omega) (u + 2 ^ (m + 1))
      simp only [blockA, blockB, blockAB] at h1 h2 ⊢
      have hrearr :
          (blockAB (m + 1) Q u).1 * (blockAB (m + 1) Q (u + 2 ^ (m + 1))).2 *
            ((blockAB (m + 1) Q u).2 * (blockAB (m + 1) Q (u + 2 ^ (m + 1))).1) =
          ((blockAB (m + 1) Q u).1 * (blockAB (m + 1) Q u).2) *
            ((blockAB (m + 1) Q (u + 2 ^ (m + 1))).1 *
              (blockAB (m + 1) Q (u + 2 ^ (m + 1))).2) := by ring
      rw [hrearr, h1, h2]
      have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      rw [hpow, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      ring

private lemma blockA_le_and_blockB_le (d : ℕ) (hd : 1 ≤ d) (Q u : ℕ) :
    blockA d Q u ≤ (Q * (u + 2 ^ d) + 1) ^ (2 ^ (d - 1)) ∧
    blockB d Q u ≤ (Q * (u + 2 ^ d) + 1) ^ (2 ^ (d - 1)) := by
  induction d generalizing u with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [blockA, blockB, blockAB, Nat.sub_self, pow_zero, pow_one]
      have h21 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
      rw [h21]
      constructor <;> nlinarith
    | succ m =>
      have h1 := ih (by omega) u
      have h2 := ih (by omega) (u + 2 ^ (m + 1))
      have hmono1 : Q * (u + 2 ^ (m + 1)) + 1 ≤ Q * (u + 2 ^ (m + 2)) + 1 := by
        have : 2 ^ (m + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hmono2 : Q * (u + 2 ^ (m + 1) + 2 ^ (m + 1)) + 1 ≤ Q * (u + 2 ^ (m + 2)) + 1 := by
        have hsum : u + 2 ^ (m + 1) + 2 ^ (m + 1) = u + 2 ^ (m + 2) := by ring
        rw [hsum]
      have hexp : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by ring
      simp only [blockA, blockB, blockAB, Nat.add_sub_cancel] at h1 h2 ⊢
      constructor
      · calc
          (blockAB (m + 1) Q u).1 * (blockAB (m + 1) Q (u + 2 ^ (m + 1))).2
            ≤ (Q * (u + 2 ^ (m + 1)) + 1) ^ (2 ^ m) *
              (Q * (u + 2 ^ (m + 1) + 2 ^ (m + 1)) + 1) ^ (2 ^ m) :=
              Nat.mul_le_mul h1.1 h2.2
          _ ≤ (Q * (u + 2 ^ (m + 2)) + 1) ^ (2 ^ m) *
              (Q * (u + 2 ^ (m + 2)) + 1) ^ (2 ^ m) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hmono1 _) (Nat.pow_le_pow_left hmono2 _)
          _ = (Q * (u + 2 ^ (m + 2)) + 1) ^ (2 ^ (m + 1)) := by rw [← pow_add, hexp]
      · calc
          (blockAB (m + 1) Q u).2 * (blockAB (m + 1) Q (u + 2 ^ (m + 1))).1
            ≤ (Q * (u + 2 ^ (m + 1)) + 1) ^ (2 ^ m) *
              (Q * (u + 2 ^ (m + 1) + 2 ^ (m + 1)) + 1) ^ (2 ^ m) :=
              Nat.mul_le_mul h1.2 h2.1
          _ ≤ (Q * (u + 2 ^ (m + 2)) + 1) ^ (2 ^ m) *
              (Q * (u + 2 ^ (m + 2)) + 1) ^ (2 ^ m) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hmono1 _) (Nat.pow_le_pow_left hmono2 _)
          _ = (Q * (u + 2 ^ (m + 2)) + 1) ^ (2 ^ (m + 1)) := by rw [← pow_add, hexp]

private lemma log_blockB_div_blockA (d : ℕ) (hd : 1 ≤ d) {Q : ℕ} (hQ : 0 < Q) (u : ℕ) :
    Real.log ((blockB d Q u : ℝ) / (blockA d Q u : ℝ)) = logR d ((u : ℝ) + 1 / (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  induction d generalizing u with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [blockA, blockB, blockAB, logR]
      have hy0 : (0 : ℝ) < (u : ℝ) + 1 / (Q : ℝ) := by positivity
      have hy1 : (0 : ℝ) < (u : ℝ) + 1 / (Q : ℝ) + 1 := by positivity
      rw [← Real.log_div hy1.ne' hy0.ne']
      congr 1
      push_cast
      field_simp [hQ_pos.ne']
      ring
    | succ m =>
      have h1 := ih (by omega) u
      have h2 := ih (by omega) (u + 2 ^ (m + 1))
      have hpos1 := blockA_pos_and_blockB_pos (m + 1) Q u
      have hpos2 := blockA_pos_and_blockB_pos (m + 1) Q (u + 2 ^ (m + 1))
      have hA1 : (0 : ℝ) < (blockA (m + 1) Q u : ℝ) := Nat.cast_pos.mpr hpos1.1
      have hB1 : (0 : ℝ) < (blockB (m + 1) Q u : ℝ) := Nat.cast_pos.mpr hpos1.2
      have hA2 : (0 : ℝ) < (blockA (m + 1) Q (u + 2 ^ (m + 1)) : ℝ) := Nat.cast_pos.mpr hpos2.1
      have hB2 : (0 : ℝ) < (blockB (m + 1) Q (u + 2 ^ (m + 1)) : ℝ) := Nat.cast_pos.mpr hpos2.2
      have hratio : ((blockB (m + 2) Q u : ℕ) : ℝ) / ((blockA (m + 2) Q u : ℕ) : ℝ) =
          ((blockB (m + 1) Q u : ℝ) / (blockA (m + 1) Q u : ℝ)) /
          ((blockB (m + 1) Q (u + 2 ^ (m + 1)) : ℝ) /
            (blockA (m + 1) Q (u + 2 ^ (m + 1)) : ℝ)) := by
        simp only [blockA, blockB, blockAB] at hA1 hB1 hA2 hB2 ⊢
        push_cast; field_simp [hA1.ne', hB1.ne', hA2.ne', hB2.ne']
      simp only [logR]
      rw [hratio, Real.log_div (div_pos hB1 hA1).ne' (div_pos hB2 hA2).ne', h1, h2]
      congr 2
      push_cast
      ring

private lemma blockA_lt_blockB (d : ℕ) (hd : 1 ≤ d) {Q : ℕ} (hQ : 0 < Q) (u : ℕ) :
    blockA d Q u < blockB d Q u := by
  have hlog := log_blockB_div_blockA d hd hQ u
  have hy : (0 : ℝ) < (u : ℝ) + 1 / (Q : ℝ) := by
    have : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ; positivity
  have hpos := (logR_bounds hd hy).1
  have hC : (0 : ℝ) < (ratioConst d : ℝ) := Nat.cast_pos.mpr (ratioConst_pos d)
  have hlog_pos : 0 < Real.log ((blockB d Q u : ℝ) / (blockA d Q u : ℝ)) := by
    rw [hlog]
    exact lt_of_lt_of_le (div_pos hC (pow_pos (by positivity) d)) hpos
  have hA_pos : (0 : ℝ) < (blockA d Q u : ℝ) :=
    Nat.cast_pos.mpr (blockA_pos_and_blockB_pos d Q u).1
  have hB_pos : (0 : ℝ) < (blockB d Q u : ℝ) :=
    Nat.cast_pos.mpr (blockA_pos_and_blockB_pos d Q u).2
  have hgt : 1 < (blockB d Q u : ℝ) / (blockA d Q u : ℝ) := by
    by_contra hle
    push Not at hle
    have : Real.log ((blockB d Q u : ℝ) / (blockA d Q u : ℝ)) ≤ 0 :=
      Real.log_nonpos (div_pos hB_pos hA_pos).le hle
    linarith
  have hgt' : (blockA d Q u : ℝ) < (blockB d Q u : ℝ) := (one_lt_div hA_pos).mp hgt
  exact_mod_cast hgt'

/-! ### Section 4: Covering algebra, smooth-factor extension, and potential selection -/

private lemma coversWithGap_pair {a b : ℕ} {δ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hgap : (b : ℝ) ≤ (1 + δ) * (a : ℝ)) :
    CoversWithGap {a, b} a b δ := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have h1δ : 0 ≤ 1 + δ := by nlinarith
  refine ⟨ha, by simp, by simp, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  · intro x hxa hxb
    refine ⟨b, by simp, hxb, ?_⟩
    calc
      (b : ℝ) ≤ (1 + δ) * (a : ℝ) := hgap
      _ ≤ (1 + δ) * x := mul_le_mul_of_nonneg_left hxa h1δ

private lemma coversWithGap_image_mul {S : Finset ℕ} {a b c : ℕ} {δ : ℝ} (hc : 0 < c)
    (hcov : CoversWithGap S a b δ) :
    CoversWithGap (S.image (c * ·)) (c * a) (c * b) δ := by
  rcases hcov with ⟨ha, haS, hbS, hbounds, hgap⟩
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  refine ⟨Nat.mul_pos hc ha, Finset.mem_image_of_mem _ haS, Finset.mem_image_of_mem _ hbS, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxb := hbounds x hx
    exact ⟨Nat.mul_le_mul_left c hxb.1, Nat.mul_le_mul_left c hxb.2⟩
  · intro x hxa hxb
    have h1 : (a : ℝ) ≤ x / (c : ℝ) := by
      rw [le_div_iff₀ hc_pos]; push_cast at hxa; linarith
    have h2 : x / (c : ℝ) < (b : ℝ) := by
      rw [div_lt_iff₀ hc_pos]; push_cast at hxb; linarith
    rcases hgap (x / (c : ℝ)) h1 h2 with ⟨y, hyS, hy1, hy2⟩
    refine ⟨c * y, Finset.mem_image_of_mem _ hyS, ?_, ?_⟩
    · rw [div_lt_iff₀ hc_pos] at hy1; push_cast; linarith
    · have hmul := mul_le_mul_of_nonneg_left hy2 hc_pos.le
      have hcancel : (c : ℝ) * ((1 + δ) * (x / (c : ℝ))) = (1 + δ) * x := by
        field_simp [hc_pos.ne']
      push_cast; linarith

private lemma coversWithGap_union_overlap {S₁ S₂ : Finset ℕ} {a₁ b₁ a₂ b₂ : ℕ} {δ : ℝ}
    (h1 : CoversWithGap S₁ a₁ b₁ δ) (h2 : CoversWithGap S₂ a₂ b₂ δ)
    (ha : a₁ ≤ a₂) (hover : a₂ ≤ b₁) (hb : b₁ ≤ b₂) :
    CoversWithGap (S₁ ∪ S₂) a₁ b₂ δ := by
  rcases h1 with ⟨ha1, ha1S, _, hbnd1, hgap1⟩
  rcases h2 with ⟨_, _, hb2S, hbnd2, hgap2⟩
  refine ⟨ha1, Finset.mem_union_left S₂ ha1S, Finset.mem_union_right S₁ hb2S, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · have := hbnd1 x hx1; omega
    · have := hbnd2 x hx2; omega
  · intro x hxa hxb
    by_cases hx1 : x < (b₁ : ℝ)
    · rcases hgap1 x hxa hx1 with ⟨y, hyS, hy1, hy2⟩
      exact ⟨y, Finset.mem_union_left S₂ hyS, hy1, hy2⟩
    · push Not at hx1
      have hxa2 : (a₂ : ℝ) ≤ x := le_trans (by exact_mod_cast hover) hx1
      rcases hgap2 x hxa2 hxb with ⟨y, hyS, hy1, hy2⟩
      exact ⟨y, Finset.mem_union_right S₁ hyS, hy1, hy2⟩

private lemma coversWithGap_mul_pair {S : Finset ℕ} {A B a b : ℕ} {δ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hcov : CoversWithGap S A B δ) (hover : b * A ≤ a * B) :
    CoversWithGap (S.image (a * ·) ∪ S.image (b * ·)) (a * A) (b * B) δ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  exact coversWithGap_union_overlap (coversWithGap_image_mul ha hcov)
    (coversWithGap_image_mul hb hcov) (Nat.mul_le_mul_right A hab) hover
    (Nat.mul_le_mul_right B hab)

private lemma dvd_mul_pair_of_mem {S : Finset ℕ} {M a b : ℕ}
    (hS : ∀ d ∈ S, d ∣ M) :
    ∀ d ∈ S.image (a * ·) ∪ S.image (b * ·), d ∣ M * (a * b) := by
  intro d hd
  rcases Finset.mem_union.mp hd with hd1 | hd2
  · rcases Finset.mem_image.mp hd1 with ⟨x, hx, rfl⟩
    rcases hS x hx with ⟨q, rfl⟩
    exact ⟨q * b, by ring⟩
  · rcases Finset.mem_image.mp hd2 with ⟨x, hx, rfl⟩
    rcases hS x hx with ⟨q, rfl⟩
    exact ⟨q * a, by ring⟩

/-- Smooth-factor extension: multiply a gap-covering divisor set by any `D ≥ 1` whose prime
factors are all at most `B / A`. -/
private lemma exists_coversWithGap_mul_smooth {M A B D : ℕ} {S : Finset ℕ} {δ : ℝ}
    (hD : 0 < D) (hcov : CoversWithGap S A B δ) (hS : ∀ d ∈ S, d ∣ M)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ D → p * A ≤ B) :
    ∃ S' : Finset ℕ, CoversWithGap S' A (B * D) δ ∧ ∀ d ∈ S', d ∣ M * D := by
  induction D using Nat.strongRecOn generalizing M B S with
  | ind D ih =>
    by_cases hD1 : D = 1
    · subst hD1
      exact ⟨S, by simpa using hcov, by simpa using hS⟩
    · have hp : D.minFac.Prime := Nat.minFac_prime hD1
      have hp_dvd : D.minFac ∣ D := Nat.minFac_dvd D
      set p := D.minFac
      set D' := D / p
      have hmulD : p * D' = D := Nat.mul_div_cancel' hp_dvd
      have hD'_pos : 0 < D' := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hmulD; omega
      have hD'_lt : D' < D := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hpA_le_B : p * A ≤ B := hsmooth p hp hp_dvd
      have hB_le_pB : B ≤ p * B := Nat.le_mul_of_pos_left B hp.pos
      have hA_le_pA : A ≤ p * A := Nat.le_mul_of_pos_left A hp.pos
      have hcov1 : CoversWithGap (S ∪ S.image (p * ·)) A (p * B) δ :=
        coversWithGap_union_overlap hcov (coversWithGap_image_mul hp.pos hcov)
          hA_le_pA hpA_le_B hB_le_pB
      have hS1 : ∀ d ∈ S ∪ S.image (p * ·), d ∣ M * p := by
        intro d hd
        rcases Finset.mem_union.mp hd with hd1 | hd2
        · exact dvd_mul_of_dvd_left (hS d hd1) p
        · rcases Finset.mem_image.mp hd2 with ⟨x, hx, rfl⟩
          rcases hS x hx with ⟨q, rfl⟩
          exact ⟨q, by ring⟩
      have hsmooth' : ∀ q : ℕ, q.Prime → q ∣ D' → q * A ≤ p * B := by
        intro q hq hqD'
        have hqD : q ∣ D := dvd_trans hqD' (Nat.div_dvd_of_dvd hp_dvd)
        exact le_trans (hsmooth q hq hqD) hB_le_pB
      rcases ih D' hD'_lt hD'_pos hcov1 hS1 hsmooth' with ⟨S', hcov', hS'⟩
      refine ⟨S', ?_, ?_⟩
      · have hBD : p * B * D' = B * D := by rw [← hmulD]; ring
        rwa [hBD] at hcov'
      · have hMD : M * p * D' = M * D := by rw [← hmulD]; ring
        intro d hd; rw [← hMD]; exact hS' d hd

private lemma sum_inv_sq_Ioc_le {z N : ℕ} (hz : 1 ≤ z) :
    ∑ p ∈ Finset.Ioc z N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (z : ℝ) := by
  by_cases hle : N ≤ z
  · have hemp : Finset.Ioc z N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hle
    have hshift : Finset.Ioc z N = (Finset.range (N - z)).image (fun i => z + 1 + i) := by
      ext p; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨p - (z + 1), by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hshift, Finset.sum_image (fun a _ b _ h => by omega)]
    have hterm : ∀ i ∈ Finset.range (N - z),
        (1 : ℝ) / ((z + 1 + i : ℕ) : ℝ) ^ 2 ≤
        (1 : ℝ) / ((z + i : ℕ) : ℝ) - (1 : ℝ) / ((z + (i + 1) : ℕ) : ℝ) := by
      intro i _
      have h1 : (0 : ℝ) < ((z + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z + i)
      have h2 : (0 : ℝ) < ((z + 1 + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z + 1 + i)
      have heq : ((z + (i + 1) : ℕ) : ℝ) = ((z + 1 + i : ℕ) : ℝ) := by push_cast; ring
      rw [heq]
      have hsub : (1 : ℝ) / ((z + i : ℕ) : ℝ) - (1 : ℝ) / ((z + 1 + i : ℕ) : ℝ) =
          1 / (((z + i : ℕ) : ℝ) * ((z + 1 + i : ℕ) : ℝ)) := by
        field_simp [h1.ne', h2.ne']
        push_cast; ring
      rw [hsub]
      apply one_div_le_one_div_of_le (mul_pos h1 h2)
      have hle' : ((z + i : ℕ) : ℝ) ≤ ((z + 1 + i : ℕ) : ℝ) := by exact_mod_cast (by omega : z + i ≤ z + 1 + i)
      nlinarith
    calc
      ∑ i ∈ Finset.range (N - z), (1 : ℝ) / ((z + 1 + i : ℕ) : ℝ) ^ 2
        ≤ ∑ i ∈ Finset.range (N - z),
            ((1 : ℝ) / ((z + i : ℕ) : ℝ) - (1 : ℝ) / ((z + (i + 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (1 : ℝ) / ((z + 0 : ℕ) : ℝ) - (1 : ℝ) / ((z + (N - z) : ℕ) : ℝ) := by
          rw [Finset.sum_range_sub' (fun i => (1 : ℝ) / ((z + i : ℕ) : ℝ)) (N - z)]
      _ ≤ 1 / (z : ℝ) := by
          have : (0 : ℝ) ≤ (1 : ℝ) / ((z + (N - z) : ℕ) : ℝ) := by positivity
          simp only [add_zero]; linarith

/-- Single-step potential selection lemma: finds `u ∈ [U, U + len)` whose block product
`∏ j ∈ J, (Q * (u + j) + 1)` is coprime to `≤ z` and `W`, squarefree above `z`, and grows the
exponential potential on `P_mid` by at most `1 + 4 * 2^d / z`. -/
private lemma exists_good_block_step {d z B_mid U len M_elem : ℕ}
    {W J : Finset ℕ} {c : ℕ → ℕ}
    (hz : 2 ≤ z) (hB : z ≤ B_mid) (hlen : 0 < len) (hB_le_len : B_mid ≤ len)
    (hW : ∀ p ∈ W, p.Prime ∧ B_mid < p)
    (hJ_card : J.card ≤ 2 ^ d)
    (hJ_sep : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ →
      ∀ p : ℕ, p.Prime → z < p → ¬ (p ∣ (j₁ - j₂ : ℤ).natAbs))
    (hM : ∀ u ∈ Finset.Ico U (U + len), ∀ j ∈ J, z.factorial * (u + j) + 1 ≤ M_elem)
    (hBadA : (2 ^ d : ℝ) * (W.card : ℝ) * ((len : ℝ) / (B_mid : ℝ) + 1) ≤ (len : ℝ) / 4)
    (hBadB : (2 ^ d : ℝ) * ((len : ℝ) / (z : ℝ) + Real.sqrt (M_elem : ℝ)) ≤ (len : ℝ) / 4) :
    let Q := z.factorial
    let P_mid := (Finset.Ioc z B_mid).filter Nat.Prime
    ∃ u ∈ Finset.Ico U (U + len),
      let P := ∏ j ∈ J, (Q * (u + j) + 1)
      (∀ p : ℕ, p.Prime → p ≤ z → ¬ (p ∣ P)) ∧
      (∀ p : ℕ, p.Prime → z < p → P.factorization p ≤ 1) ∧
      (∀ p ∈ W, ¬ (p ∣ P)) ∧
      ∑ p ∈ P_mid, (2 : ℝ) ^ (c p + P.factorization p) ≤
        (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) * ∑ p ∈ P_mid, (2 : ℝ) ^ (c p) := by
  intro Q P_mid
  let I := Finset.Ico U (U + len)
  have hI_card : I.card = len := by simp [I]
  let BadA : Finset ℕ :=
    W.biUnion fun p => J.biUnion fun j => I.filter fun u => p ∣ Q * (u + j) + 1
  let P_sq : Finset ℕ := (Finset.Ioc z (Nat.sqrt M_elem)).filter Nat.Prime
  let BadB : Finset ℕ :=
    P_sq.biUnion fun p => J.biUnion fun j => I.filter fun u => p ^ 2 ∣ Q * (u + j) + 1
  let G : Finset ℕ := I \ (BadA ∪ BadB)
  have hcop_gt_z : ∀ p : ℕ, p.Prime → z < p → Nat.Coprime Q p := by
    intro p hp hzp
    have hndvd : ¬ (p ∣ z.factorial) := by
      rw [hp.dvd_factorial]; omega
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
  -- Bound `BadA.card`
  have hBadA_card : (BadA.card : ℝ) ≤ (len : ℝ) / 4 := by
    have hB_pos : (0 : ℝ) < (B_mid : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : BadA.card ≤ ∑ p ∈ W, ∑ j ∈ J, (I.filter fun u => p ∣ Q * (u + j) + 1).card := by
      calc
        BadA.card ≤ ∑ p ∈ W, (J.biUnion fun j => I.filter fun u => p ∣ Q * (u + j) + 1).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ p ∈ W, ∑ j ∈ J, (I.filter fun u => p ∣ Q * (u + j) + 1).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    have h2 : (BadA.card : ℝ) ≤
        ∑ p ∈ W, ∑ _j ∈ J, ((len : ℝ) / (B_mid : ℝ) + 1) := by
      calc
        (BadA.card : ℝ) ≤ ∑ p ∈ W, ∑ j ∈ J, ((I.filter fun u => p ∣ Q * (u + j) + 1).card : ℝ) := by
          exact_mod_cast h1
        _ ≤ ∑ p ∈ W, ∑ _j ∈ J, ((len : ℝ) / (B_mid : ℝ) + 1) := by
          refine Finset.sum_le_sum fun p hpW => Finset.sum_le_sum fun j _ => ?_
          have hp := (hW p hpW).1
          have hBp := (hW p hpW).2
          have hcop : Nat.Coprime Q p := hcop_gt_z p hp (by omega)
          have hrew : (I.filter fun u => p ∣ Q * (u + j) + 1) =
              I.filter fun u => p ∣ Q * u + (Q * j + 1) := by
            refine Finset.filter_congr fun u _ => ?_; ring_nf
          rw [hrew]
          have hcnt := card_filter_dvd_ap_le (a := U) (len := len) (c := Q * j + 1) hp.pos hcop
          have hdiv_le : ((len / p : ℕ) : ℝ) ≤ (len : ℝ) / (p : ℝ) :=
            Nat.cast_div_le
          have hp_ge : (len : ℝ) / (p : ℝ) ≤ (len : ℝ) / (B_mid : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg len) hB_pos (by exact_mod_cast hBp.le)
          have hcnt' : ((I.filter fun u => p ∣ Q * u + (Q * j + 1)).card : ℝ) ≤
              ((len / p : ℕ) : ℝ) + 1 := by exact_mod_cast hcnt
          linarith
    have h3 : ∑ _p ∈ W, ∑ _j ∈ J, ((len : ℝ) / (B_mid : ℝ) + 1) =
        (W.card : ℝ) * (J.card : ℝ) * ((len : ℝ) / (B_mid : ℝ) + 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h3] at h2
    have hJ_le : (J.card : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast hJ_card
    have hnonneg : 0 ≤ (len : ℝ) / (B_mid : ℝ) + 1 := by positivity
    have hW_nn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
    calc
      (BadA.card : ℝ) ≤ (W.card : ℝ) * (J.card : ℝ) * ((len : ℝ) / (B_mid : ℝ) + 1) := h2
      _ ≤ (W.card : ℝ) * (2 ^ d : ℝ) * ((len : ℝ) / (B_mid : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le hW_nn) hnonneg
      _ = (2 ^ d : ℝ) * (W.card : ℝ) * ((len : ℝ) / (B_mid : ℝ) + 1) := by ring
      _ ≤ (len : ℝ) / 4 := hBadA
  -- Bound `BadB.card`
  have hBadB_card : (BadB.card : ℝ) ≤ (len : ℝ) / 4 := by
    have h1 : BadB.card ≤ ∑ p ∈ P_sq, ∑ j ∈ J, (I.filter fun u => p ^ 2 ∣ Q * (u + j) + 1).card := by
      calc
        BadB.card ≤ ∑ p ∈ P_sq, (J.biUnion fun j => I.filter fun u => p ^ 2 ∣ Q * (u + j) + 1).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P_sq, ∑ j ∈ J, (I.filter fun u => p ^ 2 ∣ Q * (u + j) + 1).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    have h2 : (BadB.card : ℝ) ≤
        ∑ p ∈ P_sq, (J.card : ℝ) * ((len : ℝ) / (p : ℝ) ^ 2 + 1) := by
      calc
        (BadB.card : ℝ) ≤ ∑ p ∈ P_sq, ∑ j ∈ J,
            ((I.filter fun u => p ^ 2 ∣ Q * (u + j) + 1).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ p ∈ P_sq, ∑ _j ∈ J, ((len : ℝ) / (p : ℝ) ^ 2 + 1) := by
          refine Finset.sum_le_sum fun p hpP => Finset.sum_le_sum fun j _ => ?_
          have hp := (Finset.mem_filter.mp hpP).2
          have hzp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1
          have hcop : Nat.Coprime Q (p ^ 2) := (hcop_gt_z p hp hzp).pow_right 2
          have hrew : (I.filter fun u => p ^ 2 ∣ Q * (u + j) + 1) =
              I.filter fun u => p ^ 2 ∣ Q * u + (Q * j + 1) := by
            refine Finset.filter_congr fun u _ => ?_; ring_nf
          rw [hrew]
          have hcnt := card_filter_dvd_ap_le (a := U) (len := len) (c := Q * j + 1)
            (pow_pos hp.pos 2) hcop
          have hdiv_le : ((len / p ^ 2 : ℕ) : ℝ) ≤ (len : ℝ) / (p : ℝ) ^ 2 := by
            have := Nat.cast_div_le (m := len) (n := p ^ 2) (α := ℝ)
            simpa [Nat.cast_pow] using this
          have hcnt' : ((I.filter fun u => p ^ 2 ∣ Q * u + (Q * j + 1)).card : ℝ) ≤
              ((len / p ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hcnt
          linarith
        _ = ∑ p ∈ P_sq, (J.card : ℝ) * ((len : ℝ) / (p : ℝ) ^ 2 + 1) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_le : ∑ p ∈ P_sq, ((len : ℝ) / (p : ℝ) ^ 2 + 1) ≤
        (len : ℝ) / (z : ℝ) + Real.sqrt (M_elem : ℝ) := by
      have hsub : P_sq ⊆ Finset.Ioc z (Nat.sqrt M_elem) := Finset.filter_subset _ _
      calc
        ∑ p ∈ P_sq, ((len : ℝ) / (p : ℝ) ^ 2 + 1)
          ≤ ∑ p ∈ Finset.Ioc z (Nat.sqrt M_elem), ((len : ℝ) / (p : ℝ) ^ 2 + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (len : ℝ) * (∑ p ∈ Finset.Ioc z (Nat.sqrt M_elem), (1 : ℝ) / (p : ℝ) ^ 2) +
            ((Finset.Ioc z (Nat.sqrt M_elem)).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (len : ℝ) * (1 / (z : ℝ)) + Real.sqrt (M_elem : ℝ) := by
            have hinv := sum_inv_sq_Ioc_le (z := z) (N := Nat.sqrt M_elem) (by omega)
            have hcard_le : ((Finset.Ioc z (Nat.sqrt M_elem)).card : ℝ) ≤ Real.sqrt (M_elem : ℝ) := by
              have h1 : (Finset.Ioc z (Nat.sqrt M_elem)).card ≤ Nat.sqrt M_elem := by
                simp only [Nat.card_Ioc]; omega
              have h2 : (Nat.sqrt M_elem : ℝ) ≤ Real.sqrt (M_elem : ℝ) := by
                rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
                exact_mod_cast Nat.sqrt_le M_elem
              exact le_trans (by exact_mod_cast h1) h2
            nlinarith
        _ = (len : ℝ) / (z : ℝ) + Real.sqrt (M_elem : ℝ) := by ring
    rw [← Finset.mul_sum] at h2
    have hJ_le : (J.card : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast hJ_card
    have hsum_nn : 0 ≤ ∑ p ∈ P_sq, ((len : ℝ) / (p : ℝ) ^ 2 + 1) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc
      (BadB.card : ℝ) ≤ (J.card : ℝ) * ∑ p ∈ P_sq, ((len : ℝ) / (p : ℝ) ^ 2 + 1) := h2
      _ ≤ (2 ^ d : ℝ) * ((len : ℝ) / (z : ℝ) + Real.sqrt (M_elem : ℝ)) := by nlinarith
      _ ≤ (len : ℝ) / 4 := hBadB
  -- Hence `G.card ≥ len / 2 > 0`
  have hG_card : (len : ℝ) / 2 ≤ (G.card : ℝ) := by
    have hcard_sdiff : I.card ≤ G.card + (BadA ∪ BadB).card := by
      have hsub : I ⊆ G ∪ (BadA ∪ BadB) := by
        intro x hx; by_cases h : x ∈ BadA ∪ BadB
        · exact Finset.mem_union_right G h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hunion : (BadA ∪ BadB).card ≤ BadA.card + BadB.card := Finset.card_union_le _ _
    have h1 : (len : ℝ) ≤ (G.card : ℝ) + (BadA.card : ℝ) + (BadB.card : ℝ) := by
      have : len ≤ G.card + BadA.card + BadB.card := by omega
      exact_mod_cast this
    linarith
  have hG_pos : 0 < G.card := by
    have hlen_pos : (0 : ℝ) < (len : ℝ) := Nat.cast_pos.mpr hlen
    have : (0 : ℝ) < (G.card : ℝ) := by linarith
    exact_mod_cast this
  have hG_ne : G.Nonempty := Finset.card_pos.mp hG_pos
  -- Basic properties of every `u ∈ G`
  let prodOf : ℕ → ℕ := fun u => ∏ j ∈ J, (Q * (u + j) + 1)
  have hprod_pos : ∀ u, 0 < prodOf u := fun u =>
    Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hprop_le_z : ∀ u, ∀ p : ℕ, p.Prime → p ≤ z → ¬ (p ∣ prodOf u) := by
    intro u p hp hpz hdvd
    rw [hp.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨j, _, hj⟩
    have hpQ : p ∣ Q := Nat.dvd_factorial hp.pos hpz
    have hpQj : p ∣ Q * (u + j) := dvd_mul_of_dvd_left hpQ (u + j)
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpQj).mp hj
    exact hp.not_dvd_one hp1
  have hprop_W : ∀ u ∈ G, ∀ p ∈ W, ¬ (p ∣ prodOf u) := by
    intro u huG p hpW hdvd
    have huI : u ∈ I := (Finset.mem_sdiff.mp huG).1
    have huNot : u ∉ BadA ∪ BadB := (Finset.mem_sdiff.mp huG).2
    have hp := (hW p hpW).1
    rw [hp.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨j, hjJ, hj⟩
    apply huNot
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨p, hpW, Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_filter.mpr ⟨huI, hj⟩⟩⟩
  have hprop_sqfree : ∀ u ∈ G, ∀ p : ℕ, p.Prime → z < p → (prodOf u).factorization p ≤ 1 := by
    intro u huG p hp hzp
    have huI : u ∈ I := (Finset.mem_sdiff.mp huG).1
    have huNot : u ∉ BadA ∪ BadB := (Finset.mem_sdiff.mp huG).2
    have hfac_sum : (prodOf u).factorization p = ∑ j ∈ J, (Q * (u + j) + 1).factorization p := by
      have hne : ∀ j ∈ J, Q * (u + j) + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
      rw [Nat.factorization_prod hne]
      simp [Finsupp.finsetSum_apply]
    rw [hfac_sum]
    -- At most one `j ∈ J` can be divisible by `p`
    have hatmost1 : ∀ j₁ ∈ J, ∀ j₂ ∈ J,
        p ∣ Q * (u + j₁) + 1 → p ∣ Q * (u + j₂) + 1 → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ h1 h2
      by_contra hne
      have hcop := hcop_gt_z p hp hzp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : p ∣ Q * (j₂ - j₁) := by
          have hsub : (Q * (u + j₂) + 1) - (Q * (u + j₁) + 1) = Q * (j₂ - j₁) := by
            rw [mul_add, mul_add, Nat.mul_sub_left_distrib]
            have : Q * j₁ ≤ Q * j₂ := Nat.mul_le_mul_left Q hlt.le
            omega
          rw [← hsub]; exact Nat.dvd_sub h2 h1
        have hpj : p ∣ (j₂ - j₁) := hcop.symm.dvd_of_dvd_mul_left hdvd
        have habs : (j₁ - j₂ : ℤ).natAbs = j₂ - j₁ := by omega
        exact hJ_sep j₁ hj₁ j₂ hj₂ hne p hp hzp (habs ▸ hpj)
      · have hdvd : p ∣ Q * (j₁ - j₂) := by
          have hsub : (Q * (u + j₁) + 1) - (Q * (u + j₂) + 1) = Q * (j₁ - j₂) := by
            rw [mul_add, mul_add, Nat.mul_sub_left_distrib]
            have : Q * j₂ ≤ Q * j₁ := Nat.mul_le_mul_left Q hgt.le
            omega
          rw [← hsub]; exact Nat.dvd_sub h1 h2
        have hpj : p ∣ (j₁ - j₂) := hcop.symm.dvd_of_dvd_mul_left hdvd
        have habs : (j₁ - j₂ : ℤ).natAbs = j₁ - j₂ := by omega
        exact hJ_sep j₁ hj₁ j₂ hj₂ hne p hp hzp (habs ▸ hpj)
    -- And no `j ∈ J` can have `p ^ 2 ∣ Q * (u + j) + 1`
    have hno_sq : ∀ j ∈ J, (Q * (u + j) + 1).factorization p ≤ 1 := by
      intro j hjJ
      by_contra hge2
      push Not at hge2
      have hp2_dvd : p ^ 2 ∣ Q * (u + j) + 1 :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hge2
      have hp2_le : p ^ 2 ≤ M_elem :=
        le_trans (Nat.le_of_dvd (Nat.succ_pos _) hp2_dvd) (hM u huI j hjJ)
      have hp_le_sqrt : p ≤ Nat.sqrt M_elem := by
        rw [Nat.le_sqrt]; simpa [sq] using hp2_le
      apply huNot
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzp, hp_le_sqrt⟩, hp⟩,
        Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_filter.mpr ⟨huI, hp2_dvd⟩⟩⟩
    by_cases hex : ∃ j ∈ J, p ∣ Q * (u + j) + 1
    · rcases hex with ⟨j₀, hj₀J, hj₀⟩
      have hsum_eq : ∑ j ∈ J, (Q * (u + j) + 1).factorization p =
          (Q * (u + j₀) + 1).factorization p := by
        rw [Finset.sum_eq_single j₀]
        · intro j hjJ hjne
          have hndvd : ¬ (p ∣ Q * (u + j) + 1) := fun h => hjne (hatmost1 j hjJ j₀ hj₀J h hj₀)
          exact Nat.factorization_eq_zero_of_not_dvd hndvd
        · intro h; exact absurd hj₀J h
      rw [hsum_eq]
      exact hno_sq j₀ hj₀J
    · push Not at hex
      have hsum0 : ∑ j ∈ J, (Q * (u + j) + 1).factorization p = 0 :=
        Finset.sum_eq_zero fun j hjJ => Nat.factorization_eq_zero_of_not_dvd (hex j hjJ)
      omega
  -- Average the exponential potential over `G`
  let Φ : ℕ → ℝ := fun u => ∑ p ∈ P_mid, (2 : ℝ) ^ (c p + (prodOf u).factorization p)
  let Φ0 : ℝ := ∑ p ∈ P_mid, (2 : ℝ) ^ (c p)
  have havg : ∑ u ∈ G, Φ u ≤ (G.card : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) * Φ0 := by
    have hswap : ∑ u ∈ G, Φ u =
        ∑ p ∈ P_mid, (2 : ℝ) ^ (c p) * ∑ u ∈ G, (2 : ℝ) ^ ((prodOf u).factorization p) := by
      simp only [Φ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [pow_add]
    rw [hswap]
    have hinner : ∀ p ∈ P_mid,
        ∑ u ∈ G, (2 : ℝ) ^ ((prodOf u).factorization p) ≤
        (G.card : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) := by
      intro p hpP
      have hp := (Finset.mem_filter.mp hpP).2
      have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1
      have hzp : z < p := hIoc.1
      have hpB : p ≤ B_mid := hIoc.2
      have hterm_eq : ∀ u ∈ G, (2 : ℝ) ^ ((prodOf u).factorization p) =
          1 + if p ∣ prodOf u then (1 : ℝ) else 0 := by
        intro u huG
        have hle1 := hprop_sqfree u huG p hp hzp
        by_cases hdvd : p ∣ prodOf u
        · have hge1 : 1 ≤ (prodOf u).factorization p :=
            (hp.pow_dvd_iff_le_factorization (hprod_pos u).ne').mp (by simpa using hdvd)
          have heq1 : (prodOf u).factorization p = 1 := by omega
          simp [hdvd, heq1]; norm_num
        · have heq0 : (prodOf u).factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hdvd
          simp [hdvd, heq0]
      have hsum_split : ∑ u ∈ G, (2 : ℝ) ^ ((prodOf u).factorization p) =
          (G.card : ℝ) + ((G.filter (fun u => p ∣ prodOf u)).card : ℝ) := by
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, Finset.sum_boole]
      rw [hsum_split]
      have hsub_hit : G.filter (fun u => p ∣ prodOf u) ⊆
          J.biUnion fun j => I.filter fun u => p ∣ Q * (u + j) + 1 := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huG, hdvd⟩
        have huI : u ∈ I := (Finset.mem_sdiff.mp huG).1
        rw [hp.prime.dvd_finsetProd_iff] at hdvd
        rcases hdvd with ⟨j, hjJ, hj⟩
        exact Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_filter.mpr ⟨huI, hj⟩⟩
      have hhit_card : ((G.filter (fun u => p ∣ prodOf u)).card : ℝ) ≤
          2 * ((2 ^ d : ℕ) : ℝ) * ((len : ℝ) / (p : ℝ)) := by
        have h1 : (G.filter (fun u => p ∣ prodOf u)).card ≤
            ∑ j ∈ J, (I.filter fun u => p ∣ Q * (u + j) + 1).card :=
          le_trans (Finset.card_le_card hsub_hit) Finset.card_biUnion_le
        have hcop := hcop_gt_z p hp hzp
        have h2 : ∑ j ∈ J, ((I.filter fun u => p ∣ Q * (u + j) + 1).card : ℝ) ≤
            ∑ _j ∈ J, (2 * ((len : ℝ) / (p : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hrew : (I.filter fun u => p ∣ Q * (u + j) + 1) =
              I.filter fun u => p ∣ Q * u + (Q * j + 1) := by
            refine Finset.filter_congr fun u _ => ?_; ring_nf
          rw [hrew]
          have hcnt := card_filter_dvd_ap_le (a := U) (len := len) (c := Q * j + 1) hp.pos hcop
          have hdiv_le : ((len / p : ℕ) : ℝ) ≤ (len : ℝ) / (p : ℝ) := Nat.cast_div_le
          have h1_le : (1 : ℝ) ≤ (len : ℝ) / (p : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr hp.pos)]
            exact_mod_cast (le_trans hpB hB_le_len)
          have hcnt' : ((I.filter fun u => p ∣ Q * u + (Q * j + 1)).card : ℝ) ≤
              ((len / p : ℕ) : ℝ) + 1 := by exact_mod_cast hcnt
          linarith
        have hJ_le : (J.card : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hJ_card
        calc
          ((G.filter (fun u => p ∣ prodOf u)).card : ℝ)
            ≤ ∑ j ∈ J, ((I.filter fun u => p ∣ Q * (u + j) + 1).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ _j ∈ J, (2 * ((len : ℝ) / (p : ℝ))) := h2
          _ = (J.card : ℝ) * (2 * ((len : ℝ) / (p : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 ^ d : ℕ) : ℝ) * (2 * ((len : ℝ) / (p : ℝ))) := by
              have : 0 ≤ 2 * ((len : ℝ) / (p : ℝ)) := by positivity
              nlinarith
          _ = 2 * ((2 ^ d : ℕ) : ℝ) * ((len : ℝ) / (p : ℝ)) := by ring
      have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_z : (len : ℝ) / (p : ℝ) ≤ 2 * (G.card : ℝ) / (z : ℝ) := by
        calc
          (len : ℝ) / (p : ℝ) ≤ (len : ℝ) / (z : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg len) hz_pos (by exact_mod_cast hzp.le)
          _ ≤ (2 * (G.card : ℝ)) / (z : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hz_pos.le
      have h2d_nn : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
      have hfinal : 2 * ((2 ^ d : ℕ) : ℝ) * ((len : ℝ) / (p : ℝ)) ≤
          (G.card : ℝ) * (4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) := by
        calc
          2 * ((2 ^ d : ℕ) : ℝ) * ((len : ℝ) / (p : ℝ))
            ≤ 2 * ((2 ^ d : ℕ) : ℝ) * (2 * (G.card : ℝ) / (z : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv_z (by positivity)
          _ = (G.card : ℝ) * (4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) := by ring
      linarith
    calc
      ∑ p ∈ P_mid, (2 : ℝ) ^ (c p) * ∑ u ∈ G, (2 : ℝ) ^ ((prodOf u).factorization p)
        ≤ ∑ p ∈ P_mid, (2 : ℝ) ^ (c p) * ((G.card : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ))) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hinner p hp) (by positivity)
      _ = (G.card : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) * Φ0 := by
          rw [← Finset.sum_mul]; ring
  -- Pick `u ∈ G` minimizing `Φ u`
  rcases Finset.exists_min_image G Φ hG_ne with ⟨u, huG, huMin⟩
  have hu_le : Φ u ≤ (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) * Φ0 := by
    have h1 : (G.card : ℝ) * Φ u ≤ ∑ v ∈ G, Φ v := by
      calc
        (G.card : ℝ) * Φ u = ∑ _v ∈ G, Φ u := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ G, Φ v := Finset.sum_le_sum fun v hv => huMin v hv
    have hG_pos' : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG_pos
    nlinarith
  exact ⟨u, (Finset.mem_sdiff.mp huG).1, hprop_le_z u, hprop_sqfree u huG, hprop_W u huG, hu_le⟩

/-! ### Section 4C: Iterative block-chain construction under `GoodScale` -/

private noncomputable def zOf (d n : ℕ) : ℕ :=
  Nat.ceil (500 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)))

private noncomputable def QOf (d n : ℕ) : ℕ := (zOf d n).factorial

private noncomputable def BmidOf (n : ℕ) : ℕ := Nat.floor ((Real.log (n : ℝ)) ^ 3)

private noncomputable def EOf (n : ℕ) : ℕ :=
  Nat.floor (Real.log (n : ℝ) / (3 * Real.log (Real.log (n : ℝ))))

private noncomputable def TmaxOf (d n : ℕ) : ℕ :=
  Nat.ceil (13 * (d : ℝ) * Real.log (n : ℝ))

private structure GoodScale (d n : ℕ) : Prop where
  hd : 3 ≤ d
  hn : 16 ≤ n
  hz_ge : 2 ^ (d + 4) ≤ zOf d n
  hz_le_B : zOf d n ≤ BmidOf n
  hQ_le : 100 * QOf d n ≤ n
  hn_half : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) / (100 * (QOf d n : ℝ))
  hU1_lb : (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ ((n / (8 * QOf d n) : ℕ) : ℝ)
  hU2_lb : (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ ((n / (10 * QOf d n) : ℕ) : ℝ)
  hU_const : 8 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) + 4 * (d : ℝ) * (1 + ((2 ^ d : ℕ) : ℝ)) +
      40 * (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))
  hB_le_len : (BmidOf n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) / (4 * (d : ℝ))
  hBadA : ((2 ^ d : ℕ) : ℝ) * ((TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) : ℕ) : ℝ) *
      (1 / (BmidOf n : ℝ) + (4 * (d : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) ≤ 1 / 4
  hBadB : ((2 ^ d : ℕ) : ℝ) *
      (1 / (zOf d n : ℝ) +
        (4 * (d : ℝ)) * Real.sqrt (3 * (QOf d n : ℝ)) /
          Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))) ≤ 1 / 4
  hr1_ub : (ratioConst d : ℝ) / ((n / (8 * QOf d n) : ℕ) : ℝ) ^ d ≤
      1 / (2 * (n : ℝ) ^ (d - 1))
  hphase1_elem : QOf d n * (4 * (n / (8 * QOf d n)) + 2 ^ d) + 1 ≤ n
  hphase2_U : (n : ℝ) / (12 * (QOf d n : ℝ)) ≤ ((n / (10 * QOf d n) : ℕ) : ℝ)
  hTmax_pos : 1 ≤ TmaxOf d n
  hTmax_ge : (n : ℝ) ^ d ≤ (11 / 10 : ℝ) ^ (TmaxOf d n - 1)
  hE_pow : ((BmidOf n : ℝ)) ^ (EOf n) ≤ (n : ℝ)
  hPhi_lt : ((BmidOf n + 1 : ℕ) : ℝ) *
      (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ (TmaxOf d n) < (2 : ℝ) ^ (EOf n)

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne'] at this
    exact this
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h1mx : 0 < 1 - x := by linarith
  nlinarith

private lemma log_one_add_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv] at hinv
  have h1 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := by linarith
  have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
    rw [hid, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h1x]
    nlinarith
  linarith

private lemma card_primeFactors_le_log2 {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    m.primeFactors.card ≤ Nat.log 2 n + 1 := by
  have hprod_le : 2 ^ m.primeFactors.card ≤ m := by
    have h1 : 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by
      simp [Finset.prod_const]
    have h2 : ∏ _p ∈ m.primeFactors, 2 ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h3 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    omega
  have hlt : 2 ^ m.primeFactors.card < 2 ^ (Nat.log 2 n + 1) :=
    lt_of_le_of_lt (le_trans hprod_le hmn) (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n)
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt)

/-- State after `k` steps (`1 ≤ k ≤ TmaxOf d n`) of the block-chain construction. -/
private structure ChainState (d n : ℕ) (k : ℕ) where
  M : ℕ
  A : ℕ
  B : ℕ
  S : Finset ℕ
  W : Finset ℕ
  hM_pos : 0 < M
  hAB_eq : A * B = M
  hA_le : A ≤ n ^ (2 ^ (d - 1) * k)
  hA_lt_B : A < B
  hcov : CoversWithGap S A B (1 / (n : ℝ) ^ (d - 1))
  hSdvd : ∀ x ∈ S, x ∣ M
  hM_le_z : ∀ p : ℕ, p.Prime → p ≤ zOf d n → ¬ (p ∣ M)
  hM_gt_B : ∀ p : ℕ, p.Prime → BmidOf n < p → M.factorization p ≤ 1 ∧ (p ∣ M → p ≤ n)
  hW_spec : ∀ p ∈ W, p.Prime ∧ BmidOf n < p
  hW_cover : ∀ p : ℕ, p.Prime → BmidOf n < p → p ∣ M → p ∈ W
  hW_card : W.card ≤ k * 2 ^ d * (Nat.log 2 n + 1)
  hPhi : ∑ p ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime, (2 : ℝ) ^ (M.factorization p) ≤
    ((BmidOf n + 1 : ℕ) : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ k
  hL1_lb : (ratioConst d : ℝ) / (2 * ((n / (8 * QOf d n) : ℕ) : ℝ)) ^ d ≤
    Real.log ((B : ℝ) / (A : ℝ))
  hR_lb : (2 : ℝ) ≤ (B : ℝ) / (A : ℝ) ∨
    (1 / (n : ℝ) ^ d) * ((11 / 10 : ℝ) ^ (k - 1)) ≤ Real.log ((B : ℝ) / (A : ℝ))

private lemma card_primeFactors_prod_le {J : Finset ℕ} {f : ℕ → ℕ} {d n : ℕ}
    (hJ : J.card ≤ 2 ^ d) (hf_pos : ∀ j ∈ J, 0 < f j) (hf_le : ∀ j ∈ J, f j ≤ n) :
    (∏ j ∈ J, f j).primeFactors.card ≤ 2 ^ d * (Nat.log 2 n + 1) := by
  have hsub : (∏ j ∈ J, f j).primeFactors ⊆ J.biUnion fun j => (f j).primeFactors := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    rw [hp_prime.prime.dvd_finsetProd_iff] at hp_dvd
    rcases hp_dvd with ⟨j, hjJ, hjdvd⟩
    exact Finset.mem_biUnion.mpr ⟨j, hjJ,
      Nat.mem_primeFactors.mpr ⟨hp_prime, hjdvd, (hf_pos j hjJ).ne'⟩⟩
  calc
    (∏ j ∈ J, f j).primeFactors.card
      ≤ (J.biUnion fun j => (f j).primeFactors).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ J, (f j).primeFactors.card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ J, (Nat.log 2 n + 1) :=
        Finset.sum_le_sum fun j hjJ => card_primeFactors_le_log2 (hf_pos j hjJ) (hf_le j hjJ)
    _ = J.card * (Nat.log 2 n + 1) := by simp
    _ ≤ 2 ^ d * (Nat.log 2 n + 1) := Nat.mul_le_mul_right _ hJ

/-- Common transition helper: given a current `ChainState d n k` with `B / A < 2` and a new block
`(a, b)` produced by `exists_good_block_step`, builds `ChainState d n (k + 1)`. -/
private noncomputable def chainState_extend {d n k : ℕ} (hs : GoodScale d n) (hk : 1 ≤ k)
    (st : ChainState d n k) (hBA_lt : (st.B : ℝ) / (st.A : ℝ) < 2)
    {J : Finset ℕ} {u a b : ℕ}
    (ha_pos : 0 < a) (hab : a < b)
    (hab_prod : a * b = ∏ j ∈ J, (QOf d n * (u + j) + 1))
    (ha_le : a ≤ n ^ (2 ^ (d - 1)))
    (hJ_card : J.card ≤ 2 ^ d)
    (hJ_elem_le : ∀ j ∈ J, QOf d n * (u + j) + 1 ≤ n)
    (h_le_z : ∀ p : ℕ, p.Prime → p ≤ zOf d n → ¬ (p ∣ a * b))
    (h_sqfree : ∀ p : ℕ, p.Prime → zOf d n < p → (a * b).factorization p ≤ 1)
    (h_W : ∀ p ∈ st.W, ¬ (p ∣ a * b))
    (h_Phi : ∑ p ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime,
        (2 : ℝ) ^ (st.M.factorization p + (a * b).factorization p) ≤
        (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) *
          ∑ p ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime, (2 : ℝ) ^ (st.M.factorization p))
    (hlog_ub : Real.log ((b : ℝ) / (a : ℝ)) ≤ Real.log ((st.B : ℝ) / (st.A : ℝ)))
    (hlog_lb : (1 / 10 : ℝ) * Real.log ((st.B : ℝ) / (st.A : ℝ)) ≤
      Real.log ((b : ℝ) / (a : ℝ))) :
    ChainState d n (k + 1) := by
  have hA_pos : 0 < st.A := st.hcov.1
  have hB_pos : 0 < st.B := lt_trans hA_pos st.hA_lt_B
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hab_pos : 0 < a * b := Nat.mul_pos ha_pos hb_pos
  have hA_r : (0 : ℝ) < (st.A : ℝ) := Nat.cast_pos.mpr hA_pos
  have hB_r : (0 : ℝ) < (st.B : ℝ) := Nat.cast_pos.mpr hB_pos
  have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hratio_le : (b : ℝ) / (a : ℝ) ≤ (st.B : ℝ) / (st.A : ℝ) := by
    have := Real.exp_le_exp.mpr hlog_ub
    rwa [Real.exp_log (div_pos hb_r ha_r), Real.exp_log (div_pos hB_r hA_r)] at this
  have hover : b * st.A ≤ a * st.B := by
    have h1 : (b : ℝ) * (st.A : ℝ) ≤ (a : ℝ) * (st.B : ℝ) := by
      rw [div_le_div_iff₀ ha_r hA_r] at hratio_le; linarith
    exact_mod_cast h1
  let M' := st.M * (a * b)
  let A' := a * st.A
  let B' := b * st.B
  let S' := st.S.image (a * ·) ∪ st.S.image (b * ·)
  let W' := st.W ∪ (a * b).primeFactors.filter (BmidOf n < ·)
  have hM'_pos : 0 < M' := Nat.mul_pos st.hM_pos hab_pos
  have hlog_new : Real.log ((B' : ℝ) / (A' : ℝ)) =
      Real.log ((st.B : ℝ) / (st.A : ℝ)) + Real.log ((b : ℝ) / (a : ℝ)) := by
    have hrew : (B' : ℝ) / (A' : ℝ) = ((st.B : ℝ) / (st.A : ℝ)) * ((b : ℝ) / (a : ℝ)) := by
      simp only [A', B']; push_cast; field_simp [ha_r.ne', hA_r.ne']
    rw [hrew, Real.log_mul (div_pos hB_r hA_r).ne' (div_pos hb_r ha_r).ne']
  have hlog_ba_pos : 0 < Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.log_pos ((one_lt_div ha_r).mpr (by exact_mod_cast hab))
  refine
    { M := M'
      A := A'
      B := B'
      S := S'
      W := W'
      hM_pos := hM'_pos
      hAB_eq := by simp only [M', A', B', ← st.hAB_eq]; ring
      hA_le := by
        calc
          a * st.A ≤ n ^ (2 ^ (d - 1)) * n ^ (2 ^ (d - 1) * k) := Nat.mul_le_mul ha_le st.hA_le
          _ = n ^ (2 ^ (d - 1) * (k + 1)) := by rw [← pow_add]; congr 1; ring
      hA_lt_B := Nat.mul_lt_mul'' hab st.hA_lt_B
      hcov := coversWithGap_mul_pair ha_pos hab.le st.hcov hover
      hSdvd := dvd_mul_pair_of_mem st.hSdvd
      hM_le_z := fun p hp hpz hdvd => by
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact st.hM_le_z p hp hpz h1
        · exact h_le_z p hp hpz h2
      hM_gt_B := fun p hp hBp => by
        have hzp : zOf d n < p := lt_of_le_of_lt hs.hz_le_B hBp
        have hfac_add : M'.factorization p = st.M.factorization p + (a * b).factorization p := by
          simp only [M', Nat.factorization_mul st.hM_pos.ne' hab_pos.ne', Finsupp.add_apply]
        constructor
        · by_cases hMp : p ∣ st.M
          · have hpW : p ∈ st.W := st.hW_cover p hp hBp hMp
            have hndvd : ¬ (p ∣ a * b) := h_W p hpW
            rw [hfac_add, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
            exact (st.hM_gt_B p hp hBp).1
          · rw [hfac_add, Nat.factorization_eq_zero_of_not_dvd hMp, zero_add]
            exact h_sqfree p hp hzp
        · intro hdvd
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact (st.hM_gt_B p hp hBp).2 h1
          · rw [hab_prod, hp.prime.dvd_finsetProd_iff] at h2
            rcases h2 with ⟨j, hjJ, hjdvd⟩
            exact le_trans (Nat.le_of_dvd (Nat.succ_pos _) hjdvd) (hJ_elem_le j hjJ)
      hW_spec := fun p hpW' => by
        rcases Finset.mem_union.mp hpW' with h1 | h2
        · exact st.hW_spec p h1
        · rcases Finset.mem_filter.mp h2 with ⟨hpf, hBp⟩
          exact ⟨Nat.prime_of_mem_primeFactors hpf, hBp⟩
      hW_cover := fun p hp hBp hdvd => by
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact Finset.mem_union_left _ (st.hW_cover p hp hBp h1)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, h2, hab_pos.ne'⟩, hBp⟩)
      hW_card := by
        have hnew : ((a * b).primeFactors.filter (BmidOf n < ·)).card ≤
            2 ^ d * (Nat.log 2 n + 1) := by
          calc
            ((a * b).primeFactors.filter (BmidOf n < ·)).card
              ≤ (a * b).primeFactors.card := Finset.card_filter_le _ _
            _ = (∏ j ∈ J, (QOf d n * (u + j) + 1)).primeFactors.card := by rw [hab_prod]
            _ ≤ 2 ^ d * (Nat.log 2 n + 1) :=
                card_primeFactors_prod_le hJ_card (fun _ _ => Nat.succ_pos _) hJ_elem_le
        calc
          W'.card ≤ st.W.card + ((a * b).primeFactors.filter (BmidOf n < ·)).card :=
            Finset.card_union_le _ _
          _ ≤ k * 2 ^ d * (Nat.log 2 n + 1) + 2 ^ d * (Nat.log 2 n + 1) :=
            Nat.add_le_add st.hW_card hnew
          _ = (k + 1) * 2 ^ d * (Nat.log 2 n + 1) := by ring
      hPhi := by
        have hrew : ∑ p ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime,
              (2 : ℝ) ^ (M'.factorization p) =
            ∑ p ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime,
              (2 : ℝ) ^ (st.M.factorization p + (a * b).factorization p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [M', Nat.factorization_mul st.hM_pos.ne' hab_pos.ne', Finsupp.add_apply]
        rw [hrew]
        have hfac_nn : 0 ≤ 1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ) := by positivity
        calc
          ∑ p ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime,
              (2 : ℝ) ^ (st.M.factorization p + (a * b).factorization p)
            ≤ (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) *
                ∑ p ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime,
                  (2 : ℝ) ^ (st.M.factorization p) := h_Phi
          _ ≤ (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) *
                (((BmidOf n + 1 : ℕ) : ℝ) *
                  (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ k) :=
              mul_le_mul_of_nonneg_left st.hPhi hfac_nn
          _ = ((BmidOf n + 1 : ℕ) : ℝ) *
                (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ (k + 1) := by
              rw [pow_succ]; ring
      hL1_lb := by rw [hlog_new]; linarith [st.hL1_lb]
      hR_lb := by
        right
        rcases st.hR_lb with h2 | hlb
        · linarith
        · rw [hlog_new]
          have hpow : (11 / 10 : ℝ) ^ (k + 1 - 1) = (11 / 10 : ℝ) * (11 / 10 : ℝ) ^ (k - 1) := by
            have hk_eq : k + 1 - 1 = (k - 1) + 1 := by omega
            rw [hk_eq, pow_succ]; ring
          rw [hpow]
          have hmul : (1 / (n : ℝ) ^ d) * ((11 / 10 : ℝ) * (11 / 10 : ℝ) ^ (k - 1)) =
              (11 / 10 : ℝ) * ((1 / (n : ℝ) ^ d) * (11 / 10 : ℝ) ^ (k - 1)) := by ring
          rw [hmul]
          linarith }

/-- Helper to derive `hBadA` and `hBadB` for `exists_good_block_step` from `GoodScale`. -/
private lemma goodScale_step_bounds {d n U len : ℕ} {W : Finset ℕ} (hs : GoodScale d n)
    (hW_card : W.card ≤ TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1))
    (hU_lb : (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ (U : ℝ))
    (hlen_lb : (U : ℝ) / (4 * (d : ℝ)) ≤ (len : ℝ)) :
    0 < len ∧
    BmidOf n ≤ len ∧
    (2 ^ d : ℝ) * (W.card : ℝ) * ((len : ℝ) / (BmidOf n : ℝ) + 1) ≤ (len : ℝ) / 4 ∧
    (2 ^ d : ℝ) * ((len : ℝ) / (zOf d n : ℝ) + Real.sqrt ((3 * QOf d n * U : ℕ) : ℝ)) ≤
      (len : ℝ) / 4 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := hs.hd; omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.hn; omega)
  have hX_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) := Real.rpow_pos_of_pos hn_pos _
  have hU_pos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le hX_pos hU_lb
  have hlen_min : (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) / (4 * (d : ℝ)) ≤ (len : ℝ) :=
    le_trans (div_le_div_of_nonneg_right hU_lb (by positivity)) hlen_lb
  have hlen_pos_r : (0 : ℝ) < (len : ℝ) :=
    lt_of_lt_of_le (div_pos hX_pos (by positivity)) hlen_min
  have hlen_pos : 0 < len := by exact_mod_cast hlen_pos_r
  have hB_le : BmidOf n ≤ len := by
    have : (BmidOf n : ℝ) ≤ (len : ℝ) := le_trans hs.hB_le_len hlen_min
    exact_mod_cast this
  have hBadA : (2 ^ d : ℝ) * (W.card : ℝ) * ((len : ℝ) / (BmidOf n : ℝ) + 1) ≤ (len : ℝ) / 4 := by
    have h1 : (1 : ℝ) / (len : ℝ) ≤ (4 * (d : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
      rw [div_le_div_iff₀ hlen_pos_r hX_pos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))).mp hlen_min
      linarith
    have hW_r : (W.card : ℝ) ≤ ((TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) : ℕ) : ℝ) := by
      exact_mod_cast hW_card
    have hB_pos : (0 : ℝ) < (BmidOf n : ℝ) :=
      Nat.cast_pos.mpr (by have := hs.hz_ge; have := hs.hz_le_B; have := Nat.one_le_two_pow (n := d + 4); omega)
    have hterm_nn : 0 ≤ 1 / (BmidOf n : ℝ) + 1 / (len : ℝ) := by positivity
    have hstep : (2 ^ d : ℝ) * (W.card : ℝ) * (1 / (BmidOf n : ℝ) + 1 / (len : ℝ)) ≤ 1 / 4 := by
      have h2d_eq : (2 ^ d : ℝ) = ((2 ^ d : ℕ) : ℝ) := by norm_cast
      rw [h2d_eq]
      calc
        ((2 ^ d : ℕ) : ℝ) * (W.card : ℝ) * (1 / (BmidOf n : ℝ) + 1 / (len : ℝ))
          ≤ ((2 ^ d : ℕ) : ℝ) * ((TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) : ℕ) : ℝ) *
              (1 / (BmidOf n : ℝ) + 1 / (len : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_r (by positivity)) hterm_nn
        _ ≤ ((2 ^ d : ℕ) : ℝ) * ((TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) : ℕ) : ℝ) *
              (1 / (BmidOf n : ℝ) + (4 * (d : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 1 / 4 := hs.hBadA
    have hmul := mul_le_mul_of_nonneg_right hstep hlen_pos_r.le
    have hlhs : (2 ^ d : ℝ) * (W.card : ℝ) * (1 / (BmidOf n : ℝ) + 1 / (len : ℝ)) * (len : ℝ) =
        (2 ^ d : ℝ) * (W.card : ℝ) * ((len : ℝ) / (BmidOf n : ℝ) + 1) := by
      field_simp [hlen_pos_r.ne', hB_pos.ne']
    linarith
  have hBadB : (2 ^ d : ℝ) * ((len : ℝ) / (zOf d n : ℝ) + Real.sqrt ((3 * QOf d n * U : ℕ) : ℝ)) ≤
      (len : ℝ) / 4 := by
    have hsqrt_split : Real.sqrt ((3 * QOf d n * U : ℕ) : ℝ) =
        Real.sqrt (3 * (QOf d n : ℝ)) * Real.sqrt (U : ℝ) := by
      have hcast : ((3 * QOf d n * U : ℕ) : ℝ) = (3 * (QOf d n : ℝ)) * (U : ℝ) := by push_cast; ring
      rw [hcast, Real.sqrt_mul (by positivity)]
    have hsqrt_U_pos : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr hU_pos
    have hsqrt_X_pos : 0 < Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) := Real.sqrt_pos.mpr hX_pos
    have hdiv_sqrt : Real.sqrt ((3 * QOf d n * U : ℕ) : ℝ) / (len : ℝ) ≤
        (4 * (d : ℝ)) * Real.sqrt (3 * (QOf d n : ℝ)) /
          Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) := by
      rw [hsqrt_split]
      have h1 : Real.sqrt (U : ℝ) / (len : ℝ) ≤ (4 * (d : ℝ)) / Real.sqrt (U : ℝ) := by
        rw [div_le_div_iff₀ hlen_pos_r hsqrt_U_pos, Real.mul_self_sqrt hU_pos.le]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))).mp hlen_lb
        linarith
      have h2 : (4 * (d : ℝ)) / Real.sqrt (U : ℝ) ≤
          (4 * (d : ℝ)) / Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) :=
        div_le_div_of_nonneg_left (by positivity) hsqrt_X_pos (Real.sqrt_le_sqrt hU_lb)
      calc
        Real.sqrt (3 * (QOf d n : ℝ)) * Real.sqrt (U : ℝ) / (len : ℝ)
          = Real.sqrt (3 * (QOf d n : ℝ)) * (Real.sqrt (U : ℝ) / (len : ℝ)) := by ring
        _ ≤ Real.sqrt (3 * (QOf d n : ℝ)) *
              ((4 * (d : ℝ)) / Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.sqrt_nonneg _)
        _ = (4 * (d : ℝ)) * Real.sqrt (3 * (QOf d n : ℝ)) /
              Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) := by ring
    have h2d_eq : (2 ^ d : ℝ) = ((2 ^ d : ℕ) : ℝ) := by norm_cast
    have hstep : (2 ^ d : ℝ) * (1 / (zOf d n : ℝ) +
        Real.sqrt ((3 * QOf d n * U : ℕ) : ℝ) / (len : ℝ)) ≤ 1 / 4 := by
      rw [h2d_eq]
      calc
        ((2 ^ d : ℕ) : ℝ) * (1 / (zOf d n : ℝ) +
            Real.sqrt ((3 * QOf d n * U : ℕ) : ℝ) / (len : ℝ))
          ≤ ((2 ^ d : ℕ) : ℝ) * (1 / (zOf d n : ℝ) +
              (4 * (d : ℝ)) * Real.sqrt (3 * (QOf d n : ℝ)) /
                Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 1 / 4 := hs.hBadB
    have hmul := mul_le_mul_of_nonneg_right hstep hlen_pos_r.le
    have hlhs : (2 ^ d : ℝ) * (1 / (zOf d n : ℝ) +
        Real.sqrt ((3 * QOf d n * U : ℕ) : ℝ) / (len : ℝ)) * (len : ℝ) =
        (2 ^ d : ℝ) * ((len : ℝ) / (zOf d n : ℝ) + Real.sqrt ((3 * QOf d n * U : ℕ) : ℝ)) := by
      field_simp [hlen_pos_r.ne']
    linarith
  exact ⟨hlen_pos, hB_le, hBadA, hBadB⟩

/-- Base state `k = 1` of the block chain. -/
private lemma exists_chainState_one {d n : ℕ} (hs : GoodScale d n) :
    Nonempty (ChainState d n 1) := by
  let z := zOf d n
  let Q := QOf d n
  let B_mid := BmidOf n
  let U₁ := n / (8 * Q)
  let len₁ := U₁ / (4 * d) + 1
  have hQ_pos : 0 < Q := Nat.factorial_pos z
  have hz2 : 2 ≤ z := by
    have := hs.hz_ge
    have h16 : 16 ≤ 2 ^ (d + 4) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2d_le_z : 2 ^ d ≤ z := by
    have := hs.hz_ge
    have : 2 ^ d ≤ 2 ^ (d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := hs.hd; omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.hn; omega)
  have hlen₁_lb : (U₁ : ℝ) / (4 * (d : ℝ)) ≤ (len₁ : ℝ) := by
    have h4d_pos : 0 < 4 * d := by have := hs.hd; omega
    have hlt : U₁ < (4 * d) * (U₁ / (4 * d) + 1) := by
      have hdm := Nat.div_add_mod U₁ (4 * d)
      have hmod := Nat.mod_lt U₁ h4d_pos
      rw [mul_add, mul_one]; omega
    have hlt_r : (U₁ : ℝ) < (4 * (d : ℝ)) * (len₁ : ℝ) := by
      have : (U₁ : ℝ) < ((4 * d * len₁ : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this; linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))).mpr (by linarith)
  have hsb := goodScale_step_bounds (W := ∅) hs (by simp) hs.hU1_lb hlen₁_lb
  have hU₁_ge_const : 8 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) + 4 * (d : ℝ) * (1 + ((2 ^ d : ℕ) : ℝ)) +
      40 * (d : ℝ) ≤ (U₁ : ℝ) := le_trans hs.hU_const hs.hU1_lb
  have hU₁_ge_2d : 2 * (2 ^ d + 4) ≤ U₁ := by
    have h1 : ((2 * (2 ^ d + 4) : ℕ) : ℝ) ≤ (U₁ : ℝ) := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs.hd
      have h2d1 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hcast : ((2 * (2 ^ d + 4) : ℕ) : ℝ) = 2 * (((2 ^ d : ℕ) : ℝ) + 4) := by push_cast; ring
      rw [hcast]; nlinarith
    exact_mod_cast h1
  have hlen₁_le : len₁ ≤ U₁ / 2 := by
    have hd3 : 3 ≤ d := hs.hd
    have hdiv : U₁ / (4 * d) ≤ U₁ / 12 := Nat.div_le_div_left (by omega) (by omega)
    have h2d8 : 8 ≤ 2 ^ d := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hd3)
    have h12 : 12 ≤ U₁ := by omega
    dsimp only [len₁]; omega
  have hM₁ : ∀ u ∈ Finset.Ico U₁ (U₁ + len₁), ∀ j ∈ Finset.range (2 ^ d),
      Q * (u + j) + 1 ≤ 3 * Q * U₁ := by
    intro u hu j hj
    have hu_lt := (Finset.mem_Ico.mp hu).2
    have hj_lt := Finset.mem_range.mp hj
    have huj : u + j ≤ 2 * U₁ := by omega
    have hQU : 1 ≤ Q * U₁ := Nat.mul_pos hQ_pos (by omega)
    have hmul : Q * (u + j) ≤ Q * (2 * U₁) := Nat.mul_le_mul_left Q huj
    nlinarith
  have hJ_sep : ∀ j₁ ∈ Finset.range (2 ^ d), ∀ j₂ ∈ Finset.range (2 ^ d), j₁ ≠ j₂ →
      ∀ p : ℕ, p.Prime → z < p → ¬ (p ∣ (j₁ - j₂ : ℤ).natAbs) := by
    intro j₁ hj₁ j₂ hj₂ hne p hp hzp hdvd
    have hj₁' := Finset.mem_range.mp hj₁
    have hj₂' := Finset.mem_range.mp hj₂
    have habs_pos : 0 < (j₁ - j₂ : ℤ).natAbs := by omega
    have habs_lt : (j₁ - j₂ : ℤ).natAbs < 2 ^ d := by omega
    have hp_le : p ≤ (j₁ - j₂ : ℤ).natAbs := Nat.le_of_dvd habs_pos hdvd
    omega
  rcases exists_good_block_step (d := d) (z := z) (B_mid := B_mid) (U := U₁) (len := len₁)
      (M_elem := 3 * Q * U₁) (W := ∅) (J := Finset.range (2 ^ d)) (c := fun _ => 0)
      hz2 hs.hz_le_B hsb.1 hsb.2.1 (by simp) (by simp) hJ_sep hM₁ hsb.2.2.1 hsb.2.2.2 with
    ⟨u₁, hu₁I, h_le_z, h_sqfree, _, h_Phi⟩
  let a₁ := blockA d Q u₁
  let b₁ := blockB d Q u₁
  have hd1 : 1 ≤ d := by have := hs.hd; omega
  have hab_prod : a₁ * b₁ = ∏ j ∈ Finset.range (2 ^ d), (Q * (u₁ + j) + 1) :=
    blockA_mul_blockB d hd1 Q u₁
  have ha₁_pos : 0 < a₁ := (blockA_pos_and_blockB_pos d Q u₁).1
  have hb₁_pos : 0 < b₁ := (blockA_pos_and_blockB_pos d Q u₁).2
  have ha₁_lt_b₁ : a₁ < b₁ := blockA_lt_blockB d hd1 hQ_pos u₁
  have hu₁_ge : U₁ ≤ u₁ := (Finset.mem_Ico.mp hu₁I).1
  have hu₁_lt : u₁ < U₁ + len₁ := (Finset.mem_Ico.mp hu₁I).2
  have helem_le : ∀ j ∈ Finset.range (2 ^ d), Q * (u₁ + j) + 1 ≤ n := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    have h1 : Q * (u₁ + j) + 1 ≤ Q * (4 * U₁ + 2 ^ d) + 1 := by
      have : u₁ + j ≤ 4 * U₁ + 2 ^ d := by omega
      have := Nat.mul_le_mul_left Q this
      omega
    exact le_trans h1 hs.hphase1_elem
  have ha₁_le : a₁ ≤ n ^ (2 ^ (d - 1) * 1) := by
    rw [mul_one]
    have h1 := (blockA_le_and_blockB_le d hd1 Q u₁).1
    have h2 : Q * (u₁ + 2 ^ d) + 1 ≤ n := by
      have hu_le : u₁ + 2 ^ d ≤ 4 * U₁ + 2 ^ d := by omega
      have hmul : Q * (u₁ + 2 ^ d) + 1 ≤ Q * (4 * U₁ + 2 ^ d) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left Q hu_le) 1
      exact le_trans hmul hs.hphase1_elem
    exact le_trans h1 (Nat.pow_le_pow_left h2 _)
  -- Log ratio bounds at `u₁`
  have hy₁_pos : (0 : ℝ) < (u₁ : ℝ) + 1 / (Q : ℝ) := by
    have : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos; positivity
  have hlog_eq : Real.log ((b₁ : ℝ) / (a₁ : ℝ)) = logR d ((u₁ : ℝ) + 1 / (Q : ℝ)) :=
    log_blockB_div_blockA d hd1 hQ_pos u₁
  have hlog_bnds := logR_bounds hd1 hy₁_pos
  have hU₁_pos_r : (0 : ℝ) < (U₁ : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hs.hU1_lb
  have hlog_ub : Real.log ((b₁ : ℝ) / (a₁ : ℝ)) ≤ 1 / (2 * (n : ℝ) ^ (d - 1)) := by
    rw [hlog_eq]
    have hU₁_le_y : (U₁ : ℝ) ≤ (u₁ : ℝ) + 1 / (Q : ℝ) := by
      have : (U₁ : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast hu₁_ge
      have : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
      linarith
    have hdiv : (ratioConst d : ℝ) / ((u₁ : ℝ) + 1 / (Q : ℝ)) ^ d ≤
        (ratioConst d : ℝ) / (U₁ : ℝ) ^ d :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hU₁_pos_r d)
        (pow_le_pow_left₀ hU₁_pos_r.le hU₁_le_y d)
    exact le_trans hlog_bnds.2 (le_trans hdiv hs.hr1_ub)
  have hgap_b₁ : (b₁ : ℝ) ≤ (1 + 1 / (n : ℝ) ^ (d - 1)) * (a₁ : ℝ) := by
    have ha₁_r : (0 : ℝ) < (a₁ : ℝ) := Nat.cast_pos.mpr ha₁_pos
    have hb₁_r : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr hb₁_pos
    have hlog_pos : 0 ≤ Real.log ((b₁ : ℝ) / (a₁ : ℝ)) :=
      Real.log_nonneg ((one_le_div ha₁_r).mpr (by exact_mod_cast ha₁_lt_b₁.le))
    have hhalf : 1 / (2 * (n : ℝ) ^ (d - 1)) ≤ 1 / 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast (by have := hs.hn; omega : 1 ≤ n))
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hexp := exp_le_one_add_two_mul hlog_pos (le_trans hlog_ub hhalf)
    rw [Real.exp_log (div_pos hb₁_r ha₁_r)] at hexp
    have h1 : (b₁ : ℝ) / (a₁ : ℝ) ≤ 1 + 1 / (n : ℝ) ^ (d - 1) := by
      have : 2 * (1 / (2 * (n : ℝ) ^ (d - 1))) = 1 / (n : ℝ) ^ (d - 1) := by ring
      linarith
    exact (div_le_iff₀ ha₁_r).mp h1
  have hy₁_ub : (u₁ : ℝ) + 1 / (Q : ℝ) + ((2 ^ d : ℕ) : ℝ) ≤ 2 * (U₁ : ℝ) := by
    have h1Q : (1 : ℝ) / (Q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hQ_pos) (by positivity)
    have hu₁_le : (u₁ : ℝ) ≤ (U₁ : ℝ) + (U₁ : ℝ) / 2 := by
      have : u₁ ≤ U₁ + U₁ / 2 := by omega
      have h1 : (u₁ : ℝ) ≤ ((U₁ + U₁ / 2 : ℕ) : ℝ) := by exact_mod_cast this
      have h2 : ((U₁ / 2 : ℕ) : ℝ) ≤ (U₁ : ℝ) / 2 := Nat.cast_div_le
      push_cast at h1; linarith
    have h2d_le : ((2 ^ d : ℕ) : ℝ) + 1 ≤ (U₁ : ℝ) / 2 := by
      have hcast : ((2 * (2 ^ d + 4) : ℕ) : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast hU₁_ge_2d
      have h2eq : ((2 * (2 ^ d + 4) : ℕ) : ℝ) = 2 * (((2 ^ d : ℕ) : ℝ) + 4) := by push_cast; ring
      linarith
    linarith
  have hL1_lb : (ratioConst d : ℝ) / (2 * (U₁ : ℝ)) ^ d ≤ Real.log ((b₁ : ℝ) / (a₁ : ℝ)) := by
    rw [hlog_eq]
    have hdiv : (ratioConst d : ℝ) / (2 * (U₁ : ℝ)) ^ d ≤
        (ratioConst d : ℝ) / ((u₁ : ℝ) + 1 / (Q : ℝ) + ((2 ^ d : ℕ) : ℝ)) ^ d :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by positivity) d)
        (pow_le_pow_left₀ (by positivity) hy₁_ub d)
    exact le_trans hdiv hlog_bnds.1
  have h1_nd_le : 1 / (n : ℝ) ^ d ≤ (ratioConst d : ℝ) / (2 * (U₁ : ℝ)) ^ d := by
    have h2U₁_le_n : 2 * (U₁ : ℝ) ≤ (n : ℝ) := by
      have h8Q : 2 * U₁ ≤ n := by
        have h1 : 8 * Q * U₁ ≤ n := Nat.mul_div_le n (8 * Q)
        have h2 : 8 * Q ≥ 8 := by omega
        nlinarith
      exact_mod_cast h8Q
    have hC1 : (1 : ℝ) ≤ (ratioConst d : ℝ) := by exact_mod_cast ratioConst_pos d
    calc
      1 / (n : ℝ) ^ d ≤ (ratioConst d : ℝ) / (n : ℝ) ^ d :=
        div_le_div_of_nonneg_right hC1 (by positivity)
      _ ≤ (ratioConst d : ℝ) / (2 * (U₁ : ℝ)) ^ d :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by positivity) d)
          (pow_le_pow_left₀ (by positivity) h2U₁_le_n d)
  have hPhi_init : ∑ p ∈ (Finset.Ioc z B_mid).filter Nat.Prime, (2 : ℝ) ^ ((a₁ * b₁).factorization p) ≤
      ((B_mid + 1 : ℕ) : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) ^ 1 := by
    rw [pow_one, hab_prod]
    have hsum0 : ∑ _p ∈ (Finset.Ioc z B_mid).filter Nat.Prime, (2 : ℝ) ^ (0 : ℕ) ≤
        ((B_mid + 1 : ℕ) : ℝ) := by
      simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : ((Finset.Ioc z B_mid).filter Nat.Prime).card ≤ B_mid + 1 := by
        have h1 := Finset.card_filter_le (Finset.Ioc z B_mid) Nat.Prime
        have h2 : (Finset.Ioc z B_mid).card ≤ B_mid := by simp only [Nat.card_Ioc]; omega
        omega
      exact_mod_cast hsub
    have h0_eq : ∑ p ∈ (Finset.Ioc z B_mid).filter Nat.Prime,
          (2 : ℝ) ^ (0 + (∏ j ∈ Finset.range (2 ^ d), (Q * (u₁ + j) + 1)).factorization p) =
        ∑ p ∈ (Finset.Ioc z B_mid).filter Nat.Prime,
          (2 : ℝ) ^ ((∏ j ∈ Finset.range (2 ^ d), (Q * (u₁ + j) + 1)).factorization p) := by
      simp
    rw [← h0_eq]
    have hfac_nn : 0 ≤ 1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ) := by positivity
    calc
      ∑ p ∈ (Finset.Ioc z B_mid).filter Nat.Prime,
          (2 : ℝ) ^ (0 + (∏ j ∈ Finset.range (2 ^ d), (Q * (u₁ + j) + 1)).factorization p)
        ≤ (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) *
            ∑ _p ∈ (Finset.Ioc z B_mid).filter Nat.Prime, (2 : ℝ) ^ (0 : ℕ) := h_Phi
      _ ≤ (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) * ((B_mid + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum0 hfac_nn
      _ = ((B_mid + 1 : ℕ) : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (z : ℝ)) := by ring
  exact ⟨{
    M := a₁ * b₁
    A := a₁
    B := b₁
    S := {a₁, b₁}
    W := (a₁ * b₁).primeFactors.filter (B_mid < ·)
    hM_pos := Nat.mul_pos ha₁_pos hb₁_pos
    hAB_eq := rfl
    hA_le := ha₁_le
    hA_lt_B := ha₁_lt_b₁
    hcov := coversWithGap_pair ha₁_pos ha₁_lt_b₁.le hgap_b₁
    hSdvd := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact dvd_mul_right a₁ b₁
      · exact dvd_mul_left b₁ a₁
    hM_le_z := fun p hp hpz => hab_prod ▸ h_le_z p hp hpz
    hM_gt_B := fun p hp hBp => ⟨hab_prod ▸ h_sqfree p hp (lt_of_le_of_lt hs.hz_le_B hBp),
      fun hdvd => by
        rw [hab_prod, hp.prime.dvd_finsetProd_iff] at hdvd
        rcases hdvd with ⟨j, hjJ, hjdvd⟩
        exact le_trans (Nat.le_of_dvd (Nat.succ_pos _) hjdvd) (helem_le j hjJ)⟩
    hW_spec := fun p hpW => by
      rcases Finset.mem_filter.mp hpW with ⟨hpf, hBp⟩
      exact ⟨Nat.prime_of_mem_primeFactors hpf, hBp⟩
    hW_cover := fun p hp hBp hdvd =>
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, (Nat.mul_pos ha₁_pos hb₁_pos).ne'⟩, hBp⟩
    hW_card := by
      calc
        ((a₁ * b₁).primeFactors.filter (B_mid < ·)).card
          ≤ (a₁ * b₁).primeFactors.card := Finset.card_filter_le _ _
        _ = (∏ j ∈ Finset.range (2 ^ d), (Q * (u₁ + j) + 1)).primeFactors.card := by rw [hab_prod]
        _ ≤ 2 ^ d * (Nat.log 2 n + 1) :=
            card_primeFactors_prod_le (by simp) (fun _ _ => Nat.succ_pos _) helem_le
        _ = 1 * 2 ^ d * (Nat.log 2 n + 1) := by ring
    hPhi := hPhi_init
    hL1_lb := hL1_lb
    hR_lb := Or.inr (by simpa using le_trans h1_nd_le hL1_lb)
  }⟩

/-- Phase 1 inductive step (`Lcur < 100 * Q / n`): uses a `d`-th finite-difference block. -/
private lemma exists_chainState_succ_phase1 {d n k : ℕ} (hs : GoodScale d n)
    (hk1 : 1 ≤ k) (hk_lt : k < TmaxOf d n) (st : ChainState d n k)
    (h2 : (st.B : ℝ) / (st.A : ℝ) < 2)
    (hphase : Real.log ((st.B : ℝ) / (st.A : ℝ)) < 100 * (QOf d n : ℝ) / (n : ℝ)) :
    Nonempty (ChainState d n (k + 1)) := by
  let z := zOf d n
  let Q := QOf d n
  let B_mid := BmidOf n
  have hd1 : 1 ≤ d := by have := hs.hd; omega
  have hQ_pos : 0 < Q := Nat.factorial_pos z
  have hz2 : 2 ≤ z := by
    have := hs.hz_ge
    have h16 : 16 ≤ 2 ^ (d + 4) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2d_le_z : 2 ^ d ≤ z := by
    have := hs.hz_ge
    have : 2 ^ d ≤ 2 ^ (d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set Lcur := Real.log ((st.B : ℝ) / (st.A : ℝ))
  have hA_r : (0 : ℝ) < (st.A : ℝ) := Nat.cast_pos.mpr st.hcov.1
  have hB_r : (0 : ℝ) < (st.B : ℝ) := Nat.cast_pos.mpr (lt_trans st.hcov.1 st.hA_lt_B)
  have hLcur_pos : 0 < Lcur := Real.log_pos ((one_lt_div hA_r).mpr (by exact_mod_cast st.hA_lt_B))
  have hW_card_T : st.W.card ≤ TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) :=
    le_trans st.hW_card (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk_lt.le))
  have hC_pos : (0 : ℝ) < (ratioConst d : ℝ) := Nat.cast_pos.mpr (ratioConst_pos d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := hs.hd; omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.hn; omega)
  set target : ℝ := ((ratioConst d : ℝ) / Lcur) ^ ((1 : ℝ) / (d : ℝ))
  set Uk : ℕ := Nat.ceil target
  set lenk : ℕ := Uk / (4 * d) + 1
  have htarget_lb : (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ target := by
    have h1 : (n : ℝ) / (100 * (Q : ℝ)) ≤ (ratioConst d : ℝ) / Lcur := by
      have hC1 : (1 : ℝ) ≤ (ratioConst d : ℝ) := by exact_mod_cast ratioConst_pos d
      have hQ_r : (0 : ℝ) < 100 * (Q : ℝ) := by positivity
      rw [div_le_div_iff₀ hQ_r hLcur_pos]
      have hlt := (lt_div_iff₀ hn_pos).mp hphase
      nlinarith
    have h2' : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (ratioConst d : ℝ) / Lcur := le_trans hs.hn_half h1
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) h2' (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_mul hn_pos.le] at h3
    have hexp : (1 : ℝ) / 2 * (1 / (d : ℝ)) = 1 / (2 * (d : ℝ)) := by ring
    rwa [hexp] at h3
  have hUk_lb : (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ (Uk : ℝ) :=
    le_trans htarget_lb (Nat.le_ceil target)
  have htarget_ub : target ≤ 2 * ((n / (8 * Q) : ℕ) : ℝ) := by
    have hU₁_pos : (0 : ℝ) < ((n / (8 * Q) : ℕ) : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hs.hU1_lb
    have h1 : (ratioConst d : ℝ) / Lcur ≤ (2 * ((n / (8 * Q) : ℕ) : ℝ)) ^ d := by
      rw [div_le_iff₀ hLcur_pos]
      have h2' := (div_le_iff₀ (pow_pos (by positivity : (0 : ℝ) < 2 * ((n / (8 * Q) : ℕ) : ℝ)) d)).mp st.hL1_lb
      linarith
    have h2' := Real.rpow_le_rpow (div_nonneg hC_pos.le hLcur_pos.le) h1
      (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2'
    have hd_cancel : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
    rw [hd_cancel, Real.rpow_one] at h2'
    exact h2'
  have hUk_le_2U1 : Uk ≤ 2 * (n / (8 * Q)) := by
    exact Nat.ceil_le.mpr (by exact_mod_cast htarget_ub)
  have hlenk_lb : (Uk : ℝ) / (4 * (d : ℝ)) ≤ (lenk : ℝ) := by
    have h4d_pos : 0 < 4 * d := by have := hs.hd; omega
    have hlt : Uk < (4 * d) * (Uk / (4 * d) + 1) := by
      have hdm := Nat.div_add_mod Uk (4 * d)
      have hmod := Nat.mod_lt Uk h4d_pos
      rw [mul_add, mul_one]; omega
    have hlt_r : (Uk : ℝ) < (4 * (d : ℝ)) * (lenk : ℝ) := by
      have : (Uk : ℝ) < ((4 * d * lenk : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this; linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))).mpr (by linarith)
  have hsb := goodScale_step_bounds hs hW_card_T hUk_lb hlenk_lb
  have hUk_ge_const : 8 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) + 4 * (d : ℝ) * (1 + ((2 ^ d : ℕ) : ℝ)) +
      40 * (d : ℝ) ≤ (Uk : ℝ) := le_trans hs.hU_const hUk_lb
  have hUk_ge_2d : 2 * (2 ^ d + 4) ≤ Uk := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs.hd
    have h2d1 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hcast : ((2 * (2 ^ d + 4) : ℕ) : ℝ) = 2 * (((2 ^ d : ℕ) : ℝ) + 4) := by push_cast; ring
    have : ((2 * (2 ^ d + 4) : ℕ) : ℝ) ≤ (Uk : ℝ) := by rw [hcast]; nlinarith
    exact_mod_cast this
  have hlenk_le : lenk ≤ Uk / 2 := by
    have hd3 : 3 ≤ d := hs.hd
    have hdiv : Uk / (4 * d) ≤ Uk / 12 := Nat.div_le_div_left (by omega) (by omega)
    have h2d8 : 8 ≤ 2 ^ d := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hd3)
    have h12 : 12 ≤ Uk := by omega
    dsimp only [lenk]; omega
  have hMk : ∀ u ∈ Finset.Ico Uk (Uk + lenk), ∀ j ∈ Finset.range (2 ^ d),
      Q * (u + j) + 1 ≤ 3 * Q * Uk := by
    intro u hu j hj
    have hu_lt := (Finset.mem_Ico.mp hu).2
    have hj_lt := Finset.mem_range.mp hj
    have huj : u + j ≤ 2 * Uk := by omega
    have hQU : 1 ≤ Q * Uk := Nat.mul_pos hQ_pos (by omega)
    have hmul : Q * (u + j) ≤ Q * (2 * Uk) := Nat.mul_le_mul_left Q huj
    nlinarith
  have hJ_sep : ∀ j₁ ∈ Finset.range (2 ^ d), ∀ j₂ ∈ Finset.range (2 ^ d), j₁ ≠ j₂ →
      ∀ p : ℕ, p.Prime → z < p → ¬ (p ∣ (j₁ - j₂ : ℤ).natAbs) := by
    intro j₁ hj₁ j₂ hj₂ hne p hp hzp hdvd
    have hj₁' := Finset.mem_range.mp hj₁
    have hj₂' := Finset.mem_range.mp hj₂
    have habs_pos : 0 < (j₁ - j₂ : ℤ).natAbs := by omega
    have habs_lt : (j₁ - j₂ : ℤ).natAbs < 2 ^ d := by omega
    have hp_le : p ≤ (j₁ - j₂ : ℤ).natAbs := Nat.le_of_dvd habs_pos hdvd
    omega
  rcases exists_good_block_step (d := d) (z := z) (B_mid := B_mid) (U := Uk) (len := lenk)
      (M_elem := 3 * Q * Uk) (W := st.W) (J := Finset.range (2 ^ d))
      (c := fun p => st.M.factorization p)
      hz2 hs.hz_le_B hsb.1 hsb.2.1 st.hW_spec (by simp) hJ_sep hMk hsb.2.2.1 hsb.2.2.2 with
    ⟨uk, hukI, h_le_z, h_sqfree, h_W, h_Phi⟩
  let ak := blockA d Q uk
  let bk := blockB d Q uk
  have hab_prod : ak * bk = ∏ j ∈ Finset.range (2 ^ d), (Q * (uk + j) + 1) :=
    blockA_mul_blockB d hd1 Q uk
  have huk_ge : Uk ≤ uk := (Finset.mem_Ico.mp hukI).1
  have huk_lt : uk < Uk + lenk := (Finset.mem_Ico.mp hukI).2
  have helem_le : ∀ j ∈ Finset.range (2 ^ d), Q * (uk + j) + 1 ≤ n := by
    intro j hj
    have hj_lt := Finset.mem_range.mp hj
    have h1 : uk + j ≤ 4 * (n / (8 * Q)) + 2 ^ d := by omega
    have h2' : Q * (uk + j) + 1 ≤ Q * (4 * (n / (8 * Q)) + 2 ^ d) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left Q h1) 1
    exact le_trans h2' hs.hphase1_elem
  have ha_le : ak ≤ n ^ (2 ^ (d - 1)) := by
    have h1 := (blockA_le_and_blockB_le d hd1 Q uk).1
    have h2' : Q * (uk + 2 ^ d) + 1 ≤ n := by
      have hu_le : uk + 2 ^ d ≤ 4 * (n / (8 * Q)) + 2 ^ d := by omega
      have hmul : Q * (uk + 2 ^ d) + 1 ≤ Q * (4 * (n / (8 * Q)) + 2 ^ d) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left Q hu_le) 1
      exact le_trans hmul hs.hphase1_elem
    exact le_trans h1 (Nat.pow_le_pow_left h2' _)
  have hy_pos : (0 : ℝ) < (uk : ℝ) + 1 / (Q : ℝ) := by
    have : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos; positivity
  have hlog_eq : Real.log ((bk : ℝ) / (ak : ℝ)) = logR d ((uk : ℝ) + 1 / (Q : ℝ)) :=
    log_blockB_div_blockA d hd1 hQ_pos uk
  have hlog_bnds := logR_bounds hd1 hy_pos
  have htarget_pos : 0 < target := Real.rpow_pos_of_pos (div_pos hC_pos hLcur_pos) _
  have htarget_pow : target ^ d = (ratioConst d : ℝ) / Lcur := by
    simp only [target]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hC_pos hLcur_pos).le]
    have : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel hd_pos.ne'
    rw [this, Real.rpow_one]
  have hlog_ub : Real.log ((bk : ℝ) / (ak : ℝ)) ≤ Lcur := by
    rw [hlog_eq]
    have ht_le_y : target ≤ (uk : ℝ) + 1 / (Q : ℝ) := by
      have h1 : target ≤ (Uk : ℝ) := Nat.le_ceil target
      have h2' : (Uk : ℝ) ≤ (uk : ℝ) := by exact_mod_cast huk_ge
      have h3 : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
      linarith
    have hdiv : (ratioConst d : ℝ) / ((uk : ℝ) + 1 / (Q : ℝ)) ^ d ≤
        (ratioConst d : ℝ) / target ^ d :=
      div_le_div_of_nonneg_left hC_pos.le (pow_pos htarget_pos d)
        (pow_le_pow_left₀ htarget_pos.le ht_le_y d)
    have hsimp : (ratioConst d : ℝ) / target ^ d = Lcur := by
      rw [htarget_pow]; field_simp [hC_pos.ne', hLcur_pos.ne']
    linarith [hlog_bnds.2]
  have hlog_lb : (1 / 10 : ℝ) * Lcur ≤ Real.log ((bk : ℝ) / (ak : ℝ)) := by
    rw [hlog_eq]
    have hUk_le_t : (Uk : ℝ) ≤ (1 + 1 / (8 * (d : ℝ))) * target := by
      have hceil : (Uk : ℝ) ≤ target + 1 := (Nat.ceil_lt_add_one htarget_pos.le).le
      have h8d_le_t : 8 * (d : ℝ) ≤ target := by
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs.hd
        have h2d1 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        have hX := hs.hU_const
        nlinarith only [hd3, h2d1, hX, htarget_lb]
      have h1_le : 1 ≤ target / (8 * (d : ℝ)) := (one_le_div (by positivity)).mpr h8d_le_t
      have hexp : (1 + 1 / (8 * (d : ℝ))) * target = target + target / (8 * (d : ℝ)) := by ring
      linarith only [hceil, h1_le, hexp]
    have huk_ub : (uk : ℝ) + 1 / (Q : ℝ) + ((2 ^ d : ℕ) : ℝ) ≤ (1 + 1 / (2 * (d : ℝ))) * (Uk : ℝ) := by
      have huk_le : (uk : ℝ) ≤ (Uk : ℝ) + (Uk : ℝ) / (4 * (d : ℝ)) := by
        have h1 : uk ≤ Uk + Uk / (4 * d) := by dsimp only [lenk] at huk_lt; omega
        have h2' : (uk : ℝ) ≤ ((Uk + Uk / (4 * d) : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : ((Uk / (4 * d) : ℕ) : ℝ) ≤ (Uk : ℝ) / (4 * (d : ℝ)) := by
          simpa [Nat.cast_mul] using Nat.cast_div_le (m := Uk) (n := 4 * d) (α := ℝ)
        push_cast at h2'; linarith only [h2', h3]
      have h1Q : (1 : ℝ) / (Q : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hQ_pos) (by positivity)
      have hrest : 1 + ((2 ^ d : ℕ) : ℝ) ≤ (Uk : ℝ) / (4 * (d : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))]
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs.hd
        have h2d1 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        nlinarith only [hd3, h2d1, hUk_ge_const]
      have hlin : (1 + 1 / (2 * (d : ℝ))) * (Uk : ℝ) =
          (Uk : ℝ) + (Uk : ℝ) / (4 * (d : ℝ)) + (Uk : ℝ) / (4 * (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      linarith only [huk_le, h1Q, hrest, hlin]
    have hprod_coeff : (1 + 1 / (2 * (d : ℝ))) * (1 + 1 / (8 * (d : ℝ))) ≤ 1 + 1 / (d : ℝ) := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs.hd
      have hdiff : (1 + 1 / (d : ℝ)) - (1 + 1 / (2 * (d : ℝ))) * (1 + 1 / (8 * (d : ℝ))) =
          (6 * (d : ℝ) - 1) / (16 * (d : ℝ) ^ 2) := by field_simp [hd_pos.ne']; ring
      have hpos : 0 ≤ (6 * (d : ℝ) - 1) / (16 * (d : ℝ) ^ 2) := by
        apply div_nonneg
        · linarith only [hd3]
        · positivity
      linarith only [hdiff, hpos]
    have hy_ub : (uk : ℝ) + 1 / (Q : ℝ) + ((2 ^ d : ℕ) : ℝ) ≤ (1 + 1 / (d : ℝ)) * target := by
      calc
        (uk : ℝ) + 1 / (Q : ℝ) + ((2 ^ d : ℕ) : ℝ)
          ≤ (1 + 1 / (2 * (d : ℝ))) * (Uk : ℝ) := huk_ub
        _ ≤ (1 + 1 / (2 * (d : ℝ))) * ((1 + 1 / (8 * (d : ℝ))) * target) :=
            mul_le_mul_of_nonneg_left hUk_le_t (by positivity)
        _ = ((1 + 1 / (2 * (d : ℝ))) * (1 + 1 / (8 * (d : ℝ)))) * target := by ring
        _ ≤ (1 + 1 / (d : ℝ)) * target :=
            mul_le_mul_of_nonneg_right hprod_coeff htarget_pos.le
    have hpow_e : (1 + 1 / (d : ℝ)) ^ d ≤ 3 := by
      have h1 : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (d : ℝ))]
      have h2' : (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
        pow_le_pow_left₀ (by positivity) h1 d
      rw [← Real.exp_nat_mul] at h2'
      have h3 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
      rw [h3] at h2'
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact le_trans h2' he3
    have hpow_ub : ((uk : ℝ) + 1 / (Q : ℝ) + ((2 ^ d : ℕ) : ℝ)) ^ d ≤ 3 * target ^ d := by
      calc
        ((uk : ℝ) + 1 / (Q : ℝ) + ((2 ^ d : ℕ) : ℝ)) ^ d
          ≤ ((1 + 1 / (d : ℝ)) * target) ^ d := pow_le_pow_left₀ (by positivity) hy_ub d
        _ = (1 + 1 / (d : ℝ)) ^ d * target ^ d := mul_pow _ _ _
        _ ≤ 3 * target ^ d := mul_le_mul_of_nonneg_right hpow_e (pow_nonneg htarget_pos.le d)
    have hdiv : (ratioConst d : ℝ) / (3 * target ^ d) ≤
        (ratioConst d : ℝ) / ((uk : ℝ) + 1 / (Q : ℝ) + ((2 ^ d : ℕ) : ℝ)) ^ d :=
      div_le_div_of_nonneg_left hC_pos.le (pow_pos (by positivity) d) hpow_ub
    have hsimp : (ratioConst d : ℝ) / (3 * target ^ d) = Lcur / 3 := by
      rw [htarget_pow]; field_simp [hC_pos.ne', hLcur_pos.ne']
    linarith [hlog_bnds.1]
  exact ⟨chainState_extend hs hk1 st h2 (blockA_pos_and_blockB_pos d Q uk).1
    (blockA_lt_blockB d hd1 hQ_pos uk) hab_prod ha_le (by simp) helem_le
    (fun p hp hpz => hab_prod ▸ h_le_z p hp hpz)
    (fun p hp hzp => hab_prod ▸ h_sqfree p hp hzp)
    (fun p hpW => hab_prod ▸ h_W p hpW)
    (hab_prod ▸ h_Phi) hlog_ub hlog_lb⟩

/-- Phase 2 inductive step (`100 * Q / n ≤ Lcur`): uses a power-of-2 step pair `{Q*u+1, Q*(u+2^e)+1}`. -/
private lemma exists_chainState_succ_phase2 {d n k : ℕ} (hs : GoodScale d n)
    (hk1 : 1 ≤ k) (hk_lt : k < TmaxOf d n) (st : ChainState d n k)
    (h2 : (st.B : ℝ) / (st.A : ℝ) < 2)
    (hphase : 100 * (QOf d n : ℝ) / (n : ℝ) ≤ Real.log ((st.B : ℝ) / (st.A : ℝ))) :
    Nonempty (ChainState d n (k + 1)) := by
  let z := zOf d n
  let Q := QOf d n
  let B_mid := BmidOf n
  have hd1 : 1 ≤ d := by have := hs.hd; omega
  have hQ_pos : 0 < Q := Nat.factorial_pos z
  have hz2 : 2 ≤ z := by
    have := hs.hz_ge
    have h16 : 16 ≤ 2 ^ (d + 4) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set Lcur := Real.log ((st.B : ℝ) / (st.A : ℝ))
  have hA_r : (0 : ℝ) < (st.A : ℝ) := Nat.cast_pos.mpr st.hcov.1
  have hB_r : (0 : ℝ) < (st.B : ℝ) := Nat.cast_pos.mpr (lt_trans st.hcov.1 st.hA_lt_B)
  have hLcur_pos : 0 < Lcur := Real.log_pos ((one_lt_div hA_r).mpr (by exact_mod_cast st.hA_lt_B))
  have hLcur_lt_log2 : Lcur < Real.log 2 := Real.log_lt_log (div_pos hB_r hA_r) h2
  have hW_card_T : st.W.card ≤ TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) :=
    le_trans st.hW_card (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk_lt.le))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hs.hn; omega)
  set U := n / (10 * Q)
  set len := U / 10 + 1
  have hU_r_pos : (0 : ℝ) < (U : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hs.hU2_lb
  have hLU_ge : 8 ≤ Lcur * (U : ℝ) := by
    have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    have h1 : (100 * (Q : ℝ) / (n : ℝ)) * ((n : ℝ) / (12 * (Q : ℝ))) ≤ Lcur * (U : ℝ) :=
      mul_le_mul hphase hs.hphase2_U (by positivity) hLcur_pos.le
    have h2' : (100 * (Q : ℝ) / (n : ℝ)) * ((n : ℝ) / (12 * (Q : ℝ))) = 100 / 12 := by
      field_simp [hQ_r.ne', hn_pos.ne']
    linarith
  set X : ℝ := Lcur * (U : ℝ) / 2
  have hX_ge4 : 4 ≤ X := by simp only [X]; linarith
  set e : ℕ := Nat.log 2 (Nat.floor X)
  set step : ℕ := 2 ^ e
  have hfloor_ge4 : 4 ≤ Nat.floor X := Nat.le_floor hX_ge4
  have hstep_pos : 0 < step := pow_pos (by omega) e
  have hstep_le_X : (step : ℝ) ≤ X := by
    have h1 : step ≤ Nat.floor X := Nat.pow_log_le_self 2 (by omega)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
  have hX_lt_2step : X < 2 * (step : ℝ) := by
    have h1 : Nat.floor X < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Nat.floor X)
    have h2' : Nat.floor X + 1 ≤ 2 * step := by
      simp only [step, pow_succ] at h1 ⊢; omega
    have h3 : X < (Nat.floor X : ℝ) + 1 := Nat.lt_floor_add_one X
    have h4 : ((Nat.floor X + 1 : ℕ) : ℝ) ≤ 2 * (step : ℝ) := by exact_mod_cast h2'
    push_cast at h4; linarith
  have hstep_le_U2 : step ≤ U / 2 := by
    have hlog2_lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hX_lt : X < (U : ℝ) / 2 := by simp only [X]; nlinarith
    have hstep_lt : (step : ℝ) < (U : ℝ) / 2 := lt_of_le_of_lt hstep_le_X hX_lt
    have h2step_lt : 2 * step < U := by
      have : ((2 * step : ℕ) : ℝ) < (U : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  let J : Finset ℕ := {0, step}
  have hJ_card : J.card ≤ 2 ^ d := by
    have h1 : J.card ≤ 2 := Finset.card_le_two
    have h2' : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd1
    omega
  have hJ_sep : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ →
      ∀ p : ℕ, p.Prime → z < p → ¬ (p ∣ (j₁ - j₂ : ℤ).natAbs) := by
    intro j₁ hj₁ j₂ hj₂ hne p hp hzp hdvd
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj₁ hj₂
    have habs : (j₁ - j₂ : ℤ).natAbs = 2 ^ e := by
      rcases hj₁ with rfl | rfl <;> rcases hj₂ with rfl | rfl
      · exact absurd rfl hne
      · simp [step]
      · simp [step]
      · exact absurd rfl hne
    rw [habs] at hdvd
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    have hple2 : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
    omega
  have hlen_lb : (U : ℝ) / (4 * (d : ℝ)) ≤ (len : ℝ) := by
    have h10 : U < 10 * (U / 10 + 1) := by
      have := Nat.div_add_mod U 10; have := Nat.mod_lt U (by omega : 0 < 10); omega
    have h10_r : (U : ℝ) < 10 * (len : ℝ) := by
      have : (U : ℝ) < ((10 * len : ℕ) : ℝ) := by exact_mod_cast h10
      push_cast at this; linarith
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs.hd
    have h4d_ge : (10 : ℝ) ≤ 4 * (d : ℝ) := by linarith
    have hdiv : (U : ℝ) / (4 * (d : ℝ)) ≤ (U : ℝ) / 10 :=
      div_le_div_of_nonneg_left hU_r_pos.le (by norm_num) h4d_ge
    linarith
  have hsb := goodScale_step_bounds hs hW_card_T hs.hU2_lb hlen_lb
  have hU_ge40 : 40 ≤ U := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hs.hd
    have h2d1 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have : (40 : ℝ) ≤ (U : ℝ) := by nlinarith [hs.hU_const, hs.hU2_lb]
    exact_mod_cast this
  have hM₂ : ∀ u ∈ Finset.Ico U (U + len), ∀ j ∈ J, Q * (u + j) + 1 ≤ 3 * Q * U := by
    intro u hu j hj
    have hu_lt := (Finset.mem_Ico.mp hu).2
    have hj_le : j ≤ U / 2 := by
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> omega
    have huj : u + j ≤ 2 * U := by dsimp only [len] at hu_lt; omega
    have hQU : 1 ≤ Q * U := Nat.mul_pos hQ_pos (by omega)
    have hmul : Q * (u + j) ≤ Q * (2 * U) := Nat.mul_le_mul_left Q huj
    nlinarith
  rcases exists_good_block_step (d := d) (z := z) (B_mid := B_mid) (U := U) (len := len)
      (M_elem := 3 * Q * U) (W := st.W) (J := J) (c := fun p => st.M.factorization p)
      hz2 hs.hz_le_B hsb.1 hsb.2.1 st.hW_spec hJ_card hJ_sep hM₂ hsb.2.2.1 hsb.2.2.2 with
    ⟨uk, hukI, h_le_z, h_sqfree, h_W, h_Phi⟩
  let ak := Q * uk + 1
  let bk := Q * (uk + step) + 1
  have hab_prod : ak * bk = ∏ j ∈ J, (Q * (uk + j) + 1) := by
    simp only [J, Finset.prod_pair (Ne.symm hstep_pos.ne'), add_zero, ak, bk]
  have huk_ge : U ≤ uk := (Finset.mem_Ico.mp hukI).1
  have huk_lt : uk < U + len := (Finset.mem_Ico.mp hukI).2
  have helem_le : ∀ j ∈ J, Q * (uk + j) + 1 ≤ n := by
    intro j hj
    have h1 : Q * (uk + j) + 1 ≤ 3 * Q * U := hM₂ uk hukI j hj
    have h2' : 10 * Q * U ≤ n := Nat.mul_div_le n (10 * Q)
    nlinarith
  have ha_le : ak ≤ n ^ (2 ^ (d - 1)) := by
    have hak_le_n : ak ≤ n := helem_le 0 (by simp [J])
    calc ak ≤ n := hak_le_n
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (2 ^ (d - 1)) := Nat.pow_le_pow_right (by have := hs.hn; omega) Nat.one_le_two_pow
  have hak_r : (0 : ℝ) < (ak : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hbk_r : (0 : ℝ) < (bk : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hratio_eq : (bk : ℝ) / (ak : ℝ) = 1 + (Q : ℝ) * (step : ℝ) / (ak : ℝ) := by
    simp only [ak, bk]; push_cast; field_simp [hak_r.ne']; ring
  have ht_ub : (Q : ℝ) * (step : ℝ) / (ak : ℝ) ≤ Lcur / 2 := by
    have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    have hQU_le : (Q : ℝ) * (U : ℝ) ≤ (ak : ℝ) := by
      have : Q * U ≤ Q * uk + 1 := by nlinarith
      exact_mod_cast this
    calc
      (Q : ℝ) * (step : ℝ) / (ak : ℝ)
        ≤ (Q : ℝ) * (step : ℝ) / ((Q : ℝ) * (U : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hQ_r hU_r_pos) hQU_le
      _ = (step : ℝ) / (U : ℝ) := by field_simp [hQ_r.ne', hU_r_pos.ne']
      _ ≤ X / (U : ℝ) := div_le_div_of_nonneg_right hstep_le_X hU_r_pos.le
      _ = Lcur / 2 := by simp only [X]; field_simp [hU_r_pos.ne']
  have hlog_ub : Real.log ((bk : ℝ) / (ak : ℝ)) ≤ Lcur := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hbk_r hak_r)
    rw [hratio_eq] at h1 ⊢
    linarith only [h1, ht_ub, hLcur_pos]
  have hlog_lb : (1 / 10 : ℝ) * Lcur ≤ Real.log ((bk : ℝ) / (ak : ℝ)) := by
    rw [hratio_eq]
    have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have ht_le1 : (Q : ℝ) * (step : ℝ) / (ak : ℝ) ≤ 1 := by
      linarith only [ht_ub, hLcur_lt_log2, hlog2_lt1]
    have h1 := log_one_add_ge_half (by positivity) ht_le1
    have hak_ub : (ak : ℝ) ≤ (6 / 5 : ℝ) * (Q : ℝ) * (U : ℝ) := by
      have h1' : uk ≤ U + U / 10 := by dsimp only [len] at huk_lt; omega
      have h2' : (uk : ℝ) ≤ (11 / 10 : ℝ) * (U : ℝ) := by
        have h1'' : (uk : ℝ) ≤ ((U + U / 10 : ℕ) : ℝ) := by exact_mod_cast h1'
        have hdiv : ((U / 10 : ℕ) : ℝ) ≤ (U : ℝ) / 10 := Nat.cast_div_le
        push_cast at h1''; linarith only [h1'', hdiv]
      have hQU_ge : (40 : ℝ) ≤ (Q : ℝ) * (U : ℝ) := by
        have hQU_nat : 40 ≤ Q * U := le_trans hU_ge40 (Nat.le_mul_of_pos_left U hQ_pos)
        exact_mod_cast hQU_nat
      have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      have hak_cast : (ak : ℝ) = (Q : ℝ) * (uk : ℝ) + 1 := by simp only [ak]; push_cast; ring
      rw [hak_cast]
      nlinarith only [h2', hQU_ge, hQ_nn]
    have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    have ht_lb : (1 / 5 : ℝ) * Lcur ≤ (Q : ℝ) * (step : ℝ) / (ak : ℝ) := by
      have hstep_lb : Lcur * (U : ℝ) / 4 ≤ (step : ℝ) := by
        simp only [X] at hX_lt_2step; linarith only [hX_lt_2step]
      calc
        (1 / 5 : ℝ) * Lcur ≤ (Lcur / 4) / (6 / 5) := by linarith only [hLcur_pos]
        _ = (Q : ℝ) * (Lcur * (U : ℝ) / 4) / ((6 / 5 : ℝ) * (Q : ℝ) * (U : ℝ)) := by
            field_simp [hQ_r.ne', hU_r_pos.ne']
        _ ≤ (Q : ℝ) * (step : ℝ) / ((6 / 5 : ℝ) * (Q : ℝ) * (U : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_lb hQ_r.le) (by positivity)
        _ ≤ (Q : ℝ) * (step : ℝ) / (ak : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hak_r hak_ub
    linarith only [h1, ht_lb]
  have hak_lt_bk : ak < bk := by
    have hmul : Q * uk < Q * (uk + step) := Nat.mul_lt_mul_of_pos_left (by omega) hQ_pos
    simp only [ak, bk]; omega
  exact ⟨chainState_extend hs hk1 st h2 (Nat.succ_pos _) hak_lt_bk
    hab_prod ha_le hJ_card helem_le
    (fun p hp hpz => hab_prod ▸ h_le_z p hp hpz)
    (fun p hp hzp => hab_prod ▸ h_sqfree p hp hzp)
    (fun p hpW => hab_prod ▸ h_W p hpW)
    (hab_prod ▸ h_Phi) hlog_ub hlog_lb⟩

/-- Inductive step `k → k + 1` (for `1 ≤ k < TmaxOf d n`) of the block chain. -/
private lemma exists_chainState_succ {d n k : ℕ} (hs : GoodScale d n)
    (hk1 : 1 ≤ k) (hk_lt : k < TmaxOf d n) (st : ChainState d n k) :
    Nonempty (ChainState d n (k + 1)) := by
  by_cases h2 : (2 : ℝ) ≤ (st.B : ℝ) / (st.A : ℝ)
  · exact ⟨{
      M := st.M
      A := st.A
      B := st.B
      S := st.S
      W := st.W
      hM_pos := st.hM_pos
      hAB_eq := st.hAB_eq
      hA_le := le_trans st.hA_le (Nat.pow_le_pow_right (by have := hs.hn; omega) (by
        have : 2 ^ (d - 1) * k ≤ 2 ^ (d - 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        exact this))
      hA_lt_B := st.hA_lt_B
      hcov := st.hcov
      hSdvd := st.hSdvd
      hM_le_z := st.hM_le_z
      hM_gt_B := st.hM_gt_B
      hW_spec := st.hW_spec
      hW_cover := st.hW_cover
      hW_card := le_trans st.hW_card (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      hPhi := by
        have hge1 : (1 : ℝ) ≤ 1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ) := by
          have : (0 : ℝ) ≤ 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ) := by positivity
          linarith
        calc
          ∑ p ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime, (2 : ℝ) ^ (st.M.factorization p)
            ≤ ((BmidOf n + 1 : ℕ) : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ k := st.hPhi
          _ ≤ ((BmidOf n + 1 : ℕ) : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ (k + 1) := by
              rw [pow_succ]
              have hnn : 0 ≤ ((BmidOf n + 1 : ℕ) : ℝ) *
                  (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ k := by positivity
              nlinarith
      hL1_lb := st.hL1_lb
      hR_lb := Or.inl h2
    }⟩
  · push Not at h2
    by_cases hphase : Real.log ((st.B : ℝ) / (st.A : ℝ)) < 100 * (QOf d n : ℝ) / (n : ℝ)
    · exact exists_chainState_succ_phase1 hs hk1 hk_lt st h2 hphase
    · push Not at hphase
      exact exists_chainState_succ_phase2 hs hk1 hk_lt st h2 hphase

/-- Existence of a full smooth covering set `S ⊆ Divisors(N)` on `[A, N / A]` with relative gap
`1 / n ^ (d - 1)` for any `N` satisfying `L n ∣ N` and `N ∣ n!`. -/
private lemma exists_covering_of_goodScale {d n N : ℕ} (hs : GoodScale d n)
    (hLN : L n ∣ N) (hNfac : N ∣ n.factorial) :
    ∃ (A : ℕ) (S : Finset ℕ),
      0 < A ∧ A ∣ N ∧ A ≤ n ^ (2 ^ (d - 1) * TmaxOf d n) ∧
      CoversWithGap S A (N / A) (1 / (n : ℝ) ^ (d - 1)) ∧
      ∀ x ∈ S, x ∣ N := by
  -- Build `ChainState d n k` for all `1 ≤ k ≤ TmaxOf d n`
  have hbuild : ∀ k, 1 ≤ k → k ≤ TmaxOf d n → Nonempty (ChainState d n k) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hm_le
      by_cases hm0 : m = 0
      · subst hm0; exact exists_chainState_one hs
      · rcases ih (by omega) (by omega) with ⟨st⟩
        exact exists_chainState_succ hs (by omega) (by omega) st
  rcases hbuild (TmaxOf d n) hs.hTmax_pos le_rfl with ⟨st⟩
  -- Deduce `2 * st.A ≤ st.B`
  have h2A_le_B : 2 * st.A ≤ st.B := by
    have hA_r : (0 : ℝ) < (st.A : ℝ) := Nat.cast_pos.mpr st.hcov.1
    have hB_r : (0 : ℝ) < (st.B : ℝ) := Nat.cast_pos.mpr (lt_trans st.hcov.1 st.hA_lt_B)
    have h2 : (2 : ℝ) ≤ (st.B : ℝ) / (st.A : ℝ) := by
      rcases st.hR_lb with h | hlb
      · exact h
      · have hn_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by have := hs.hn; omega)) d
        have hge1 : 1 ≤ Real.log ((st.B : ℝ) / (st.A : ℝ)) := by
          have : 1 ≤ (1 / (n : ℝ) ^ d) * (11 / 10 : ℝ) ^ (TmaxOf d n - 1) := by
            rw [one_div_mul_eq_div, one_le_div hn_pos]; exact hs.hTmax_ge
          linarith
        have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have hexp := Real.exp_le_exp.mpr (le_trans hlog2.le hge1)
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (div_pos hB_r hA_r)] at hexp
    have hmul : 2 * (st.A : ℝ) ≤ (st.B : ℝ) := (le_div_iff₀ hA_r).mp h2
    exact_mod_cast hmul
  -- Show `st.M ∣ L n` and `¬ (2 ∣ st.M)`
  have hM_dvd_L : st.M ∣ L n := by
    rw [← Nat.factorization_le_iff_dvd st.hM_pos.ne' (L_pos n).ne']
    intro p
    by_cases hp : p.Prime
    · by_cases hpz : p ≤ zOf d n
      · rw [Nat.factorization_eq_zero_of_not_dvd (st.hM_le_z p hp hpz)]; exact Nat.zero_le _
      · push Not at hpz
        by_cases hpB : p ≤ BmidOf n
        · have hp_mem : p ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpz, hpB⟩, hp⟩
          have h2pow_lt : (2 : ℝ) ^ (st.M.factorization p) < (2 : ℝ) ^ (EOf n) := by
            have hle_sum : (2 : ℝ) ^ (st.M.factorization p) ≤
                ∑ q ∈ (Finset.Ioc (zOf d n) (BmidOf n)).filter Nat.Prime,
                  (2 : ℝ) ^ (st.M.factorization q) :=
              Finset.single_le_sum (f := fun q => (2 : ℝ) ^ (st.M.factorization q))
                (fun _ _ => by positivity) hp_mem
            exact lt_of_le_of_lt (le_trans hle_sum st.hPhi) hs.hPhi_lt
          have hfac_lt_E : st.M.factorization p < EOf n := by
            by_contra hge; push Not at hge
            have : (2 : ℝ) ^ (EOf n) ≤ (2 : ℝ) ^ (st.M.factorization p) :=
              pow_le_pow_right₀ (by norm_num) hge
            linarith
          have hp_pow_le : p ^ (st.M.factorization p) ≤ n := by
            have h1 : ((p ^ st.M.factorization p : ℕ) : ℝ) ≤ ((BmidOf n : ℝ)) ^ (EOf n) := by
              push_cast
              calc
                (p : ℝ) ^ (st.M.factorization p)
                  ≤ (BmidOf n : ℝ) ^ (st.M.factorization p) :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpB) _
                _ ≤ (BmidOf n : ℝ) ^ (EOf n) :=
                    pow_le_pow_right₀ (by
                      have := hs.hz_ge; have := hs.hz_le_B
                      have := Nat.one_le_two_pow (n := d + 4)
                      exact_mod_cast (by omega : 1 ≤ BmidOf n)) hfac_lt_E.le
            exact_mod_cast le_trans h1 hs.hE_pow
          have hdvd : p ^ (st.M.factorization p) ∣ L n :=
            dvd_L (Nat.one_le_pow _ _ hp.pos) hp_pow_le
          exact (hp.pow_dvd_iff_le_factorization (L_pos n).ne').mp hdvd
        · push Not at hpB
          have hgt := st.hM_gt_B p hp hpB
          by_cases hdvdM : p ∣ st.M
          · have hfac_le1 : st.M.factorization p ≤ 1 := hgt.1
            have hp_le_n : p ≤ n := hgt.2 hdvdM
            have hp_pow_le : p ^ (st.M.factorization p) ≤ n := by
              calc p ^ st.M.factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hfac_le1
                _ = p := pow_one p
                _ ≤ n := hp_le_n
            have hdvd : p ^ (st.M.factorization p) ∣ L n :=
              dvd_L (Nat.one_le_pow _ _ hp.pos) hp_pow_le
            exact (hp.pow_dvd_iff_le_factorization (L_pos n).ne').mp hdvd
          · rw [Nat.factorization_eq_zero_of_not_dvd hdvdM]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  have h2_ndvd_M : ¬ (2 ∣ st.M) := by
    have hz2 : 2 ≤ zOf d n := by
      have := hs.hz_ge
      have h16 : 16 ≤ 2 ^ (d + 4) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact st.hM_le_z 2 Nat.prime_two hz2
  -- Multiply by `2 ^ (Nat.log 2 n)`
  set s := Nat.log 2 n
  have h2s_dvd_L : 2 ^ s ∣ L n :=
    dvd_L (Nat.one_le_pow _ _ (by omega)) (Nat.pow_log_le_self 2 (by have := hs.hn; omega))
  have hcop : Nat.Coprime st.M (2 ^ s) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_M).symm).pow_right s
  have hM2s_dvd_N : st.M * 2 ^ s ∣ N := dvd_trans (hcop.mul_dvd_of_dvd_of_dvd hM_dvd_L h2s_dvd_L) hLN
  rcases exists_coversWithGap_mul_smooth (D := 2 ^ s) (pow_pos (by omega) s) st.hcov st.hSdvd
      (fun p hp hpdvd => by
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdvd)
        subst hp2; exact h2A_le_B) with ⟨S₁, hcov₁, hS₁dvd⟩
  -- Now multiply by `D := N / (st.M * 2 ^ s)`
  have hN_pos : 0 < N := Nat.pos_of_dvd_of_pos hNfac (Nat.factorial_pos n)
  set D := N / (st.M * 2 ^ s)
  have hmulD : (st.M * 2 ^ s) * D = N := Nat.mul_div_cancel' hM2s_dvd_N
  have hD_pos : 0 < D := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmulD; omega
  have hsmoothD : ∀ p : ℕ, p.Prime → p ∣ D → p * st.A ≤ st.B * 2 ^ s := by
    intro p hp hpD
    have hpN : p ∣ N := dvd_trans hpD (Nat.div_dvd_of_dvd hM2s_dvd_N)
    have hpfac : p ∣ n.factorial := dvd_trans hpN hNfac
    have hpn : p ≤ n := hp.dvd_factorial.mp hpfac
    have hn_lt : n < 2 * 2 ^ s := by
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      simp only [s, pow_succ] at this ⊢; omega
    calc
      p * st.A ≤ (2 * 2 ^ s) * st.A := Nat.mul_le_mul_right st.A (by omega)
      _ = (2 * st.A) * 2 ^ s := by ring
      _ ≤ st.B * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) h2A_le_B
  rcases exists_coversWithGap_mul_smooth hD_pos hcov₁ hS₁dvd hsmoothD with ⟨S₂, hcov₂, hS₂dvd⟩
  have hA_dvd_N : st.A ∣ N := dvd_trans ⟨st.B, st.hAB_eq.symm⟩ (dvd_trans (dvd_mul_right st.M (2 ^ s)) hM2s_dvd_N)
  have htop_eq : st.B * 2 ^ s * D = N / st.A := by
    have h1 : st.A * (st.B * 2 ^ s * D) = N := by
      calc st.A * (st.B * 2 ^ s * D) = (st.A * st.B) * 2 ^ s * D := by ring
        _ = st.M * 2 ^ s * D := by rw [st.hAB_eq]
        _ = N := hmulD
    exact Nat.eq_div_of_mul_eq_right st.hcov.1.ne' h1
  rw [htop_eq] at hcov₂
  rw [hmulD] at hS₂dvd
  exact ⟨st.A, S₂, st.hcov.1, hA_dvd_N, st.hA_le, hcov₂, hS₂dvd⟩

/-! ### Section 5: Asymptotic verification, unified Tenenbaum bound, and main theorems -/

private lemma eventually_const_mul_log_pow_le_rpow {k : ℕ} {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ k ≤ x ^ ε := by
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlo := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).bound (inv_pos.mpr hM)
  filter_upwards [hlo, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hrpow_nn : 0 ≤ x ^ ε := Real.rpow_nonneg hx_pos.le ε
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog_nn k),
    Real.norm_of_nonneg hrpow_nn] at hx
  have hmul : M * (Real.log x) ^ k ≤ x ^ ε := by
    have := mul_le_mul_of_nonneg_left hx hM.le
    rwa [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at this
  have hCM : C ≤ M := le_max_left C 1
  calc
    C * (Real.log x) ^ k ≤ M * (Real.log x) ^ k :=
      mul_le_mul_of_nonneg_right hCM (pow_nonneg hlog_nn k)
    _ ≤ x ^ ε := hmul

private lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private lemma eventually_Q_le_rpow {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (QOf d n : ℝ) ≤ (n : ℝ) ^ ε := by
  let K : ℝ := 500 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ)
  have hK_pos : 0 < K := by positivity
  have hll2 : ∀ᶠ n : ℕ in atTop,
      ((K + 1) * (K + 1)) * (Real.log (Real.log (n : ℝ))) ^ 2 ≤ ε * Real.log (n : ℝ) := by
    have h1 := tendsto_log_nat.eventually
      (eventually_const_mul_log_pow_le_rpow (k := 2) (ε := 1) zero_lt_one
        (((K + 1) * (K + 1)) / ε))
    filter_upwards [h1, tendsto_log_nat.eventually_ge_atTop 1] with n hn hlog1
    simp only [Real.rpow_one] at hn
    have := mul_le_mul_of_nonneg_left hn hε.le
    rw [← mul_assoc, mul_div_cancel₀ _ hε.ne'] at this
    exact this
  filter_upwards [hll2, tendsto_log_log_nat.eventually_ge_atTop (max 2 (K + 1)),
      eventually_ge_atTop 2] with n hn hll hn2
  have hll_ge2 : 2 ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_left _ _) hll
  have hll_geK : K + 1 ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_right _ _) hll
  have hz_le : (zOf d n : ℝ) ≤ (K + 1) * Real.log (Real.log (n : ℝ)) := by
    have hceil : (zOf d n : ℝ) ≤ K * Real.log (Real.log (n : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [hceil, hll_ge2]
  have hz_ge1 : (1 : ℝ) ≤ (zOf d n : ℝ) := by
    have h1 : 1 ≤ K * Real.log (Real.log (n : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2d1 : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hK1 : 1 ≤ K := by simp only [K]; nlinarith only [hd1, h2d1]
      nlinarith only [hK1, hll_ge2]
    exact le_trans h1 (Nat.le_ceil _)
  have hz_pos : (0 : ℝ) < (zOf d n : ℝ) := lt_of_lt_of_le zero_lt_one hz_ge1
  have hlogz_le : Real.log (zOf d n : ℝ) ≤ (K + 1) * Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (zOf d n : ℝ) ≤ (zOf d n : ℝ) := (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
    exact le_trans h1 hz_le
  have hQ_fac : (QOf d n : ℝ) ≤ (zOf d n : ℝ) ^ (zOf d n) := by
    exact_mod_cast Nat.factorial_le_pow (zOf d n)
  have hQ_pos : (0 : ℝ) < (QOf d n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlogQ_le : Real.log (QOf d n : ℝ) ≤ ε * Real.log (n : ℝ) := by
    calc
      Real.log (QOf d n : ℝ) ≤ Real.log ((zOf d n : ℝ) ^ (zOf d n)) :=
        Real.log_le_log hQ_pos hQ_fac
      _ = (zOf d n : ℝ) * Real.log (zOf d n : ℝ) := Real.log_pow _ _
      _ ≤ ((K + 1) * Real.log (Real.log (n : ℝ))) * ((K + 1) * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul hz_le hlogz_le (Real.log_nonneg (by
          have : 1 ≤ zOf d n := by exact_mod_cast hz_pos
          exact_mod_cast this)) (by positivity)
      _ = ((K + 1) * (K + 1)) * (Real.log (Real.log (n : ℝ))) ^ 2 := by ring
      _ ≤ ε * Real.log (n : ℝ) := hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    (QOf d n : ℝ) = Real.exp (Real.log (QOf d n : ℝ)) := (Real.exp_log hQ_pos).symm
    _ ≤ Real.exp (ε * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlogQ_le
    _ = (n : ℝ) ^ ε := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]

private lemma eventually_const_mul_rpow_le_rpow {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 := ((tendsto_rpow_atTop hba).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max C 1)
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp_apply] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCM : C ≤ (n : ℝ) ^ (b - a) := le_trans (le_max_left C 1) hn
  calc
    C * (n : ℝ) ^ a ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg hn_pos.le a)
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hn_pos, sub_add_cancel]

private lemma eventually_z_large {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 2 ^ (d + 4) ≤ zOf d n := by
  have hd1 : 1 ≤ d := by omega
  have h1 := tendsto_log_log_nat.eventually_ge_atTop ((2 ^ (d + 4) : ℕ) : ℝ)
  filter_upwards [h1] with n hn
  have hK1 : (1 : ℝ) ≤ 500 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have h2d_r : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    nlinarith only [hd_r, h2d_r]
  have hle : ((2 ^ (d + 4) : ℕ) : ℝ) ≤
      500 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have hnn : (0 : ℝ) ≤ ((2 ^ (d + 4) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hn, hK1, hnn]
  have hceil : ((2 ^ (d + 4) : ℕ) : ℝ) ≤ (zOf d n : ℝ) := le_trans hle (Nat.le_ceil _)
  exact_mod_cast hceil

private lemma eventually_z_le_B {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop, zOf d n ≤ BmidOf n := by
  have hd1 : 1 ≤ d := by omega
  let K : ℝ := 500 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ)
  have h1 := tendsto_log_nat.eventually
    (eventually_const_mul_log_pow_le_rpow (k := 1) (ε := 3) (by norm_num) (2 * K))
  filter_upwards [h1, tendsto_log_nat.eventually_ge_atTop 2, tendsto_log_log_nat.eventually_ge_atTop 1]
    with n hn hlog2 hll1
  simp only [pow_one] at hn
  have hrpow3 : (Real.log (n : ℝ)) ^ (3 : ℝ) = (Real.log (n : ℝ)) ^ 3 := by norm_cast
  rw [hrpow3] at hn
  have hK1 : 1 ≤ K := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have h2d_r : (1 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    simp only [K]; nlinarith only [hd_r, h2d_r]
  have hceil : (zOf d n : ℝ) ≤ K * Real.log (Real.log (n : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hle : (zOf d n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
    have hstep : K * Real.log (Real.log (n : ℝ)) + 1 ≤ 2 * K * Real.log (Real.log (n : ℝ)) := by
      nlinarith only [hK1, hll1]
    linarith only [hceil, hstep, hn]
  exact Nat.le_floor hle

private lemma eventually_Q_le {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 100 * QOf d n ≤ n := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_small := eventually_Q_le_rpow hd1 (by positivity : (0 : ℝ) < 1 / (20 * (d : ℝ)))
  have hexp : 1 / (20 * (d : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 := eventually_const_mul_rpow_le_rpow hexp 100
  filter_upwards [hQ_small, h1] with n hQ h100
  rw [Real.rpow_one] at h100
  have : ((100 * QOf d n : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith only [hQ, h100]
  exact_mod_cast this

private lemma eventually_n_half {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) / (100 * (QOf d n : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_small := eventually_Q_le_rpow hd1 (by positivity : (0 : ℝ) < 1 / (20 * (d : ℝ)))
  have hexp : (1 : ℝ) / (20 * (d : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 := eventually_const_mul_rpow_le_rpow hexp 100
  filter_upwards [hQ_small, h1, eventually_ge_atTop 1] with n hQ h100 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (QOf d n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 100 * (QOf d n : ℝ))]
  calc
    (n : ℝ) ^ ((1 : ℝ) / 2) * (100 * (QOf d n : ℝ))
      ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (100 * (n : ℝ) ^ ((1 : ℝ) / (20 * (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hQ]) (Real.rpow_nonneg hn_pos.le _)
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left h100 (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num

private lemma eventually_U_lbs {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ ((n / (8 * QOf d n) : ℕ) : ℝ) ∧
      (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ ((n / (10 * QOf d n) : ℕ) : ℝ) ∧
      (n : ℝ) / (12 * (QOf d n : ℝ)) ≤ ((n / (10 * QOf d n) : ℕ) : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_small := eventually_Q_le_rpow hd1 (by positivity : (0 : ℝ) < 1 / (20 * (d : ℝ)))
  have hexp_lt : 1 / (2 * (d : ℝ)) + 1 / (20 * (d : ℝ)) < 1 := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 1 / (2 * (d : ℝ)) + 1 / (20 * (d : ℝ)) = 11 / (20 * (d : ℝ)) := by
      field_simp [hd_pos.ne']; ring
    rw [this, div_lt_one (by positivity)]; linarith
  have h1 := eventually_const_mul_rpow_le_rpow hexp_lt 12
  filter_upwards [hQ_small, eventually_Q_le hd, h1, eventually_ge_atTop 1] with n hQ hQle h12 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (QOf d n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdiv10 : (n : ℝ) / (12 * (QOf d n : ℝ)) ≤ ((n / (10 * QOf d n) : ℕ) : ℝ) := by
    have hsub : (n : ℝ) / (10 * (QOf d n : ℝ)) - 1 ≤ ((n / (10 * QOf d n) : ℕ) : ℝ) := by
      have hlt : n < (10 * QOf d n) * (n / (10 * QOf d n) + 1) := by
        set q := 10 * QOf d n
        have hdm := Nat.div_add_mod n q
        have hmod : n % q < q := Nat.mod_lt n (Nat.mul_pos (by omega) (Nat.factorial_pos _))
        rw [mul_add, mul_one]; omega
      have hlt_r : (n : ℝ) < 10 * (QOf d n : ℝ) * (((n / (10 * QOf d n) : ℕ) : ℝ) + 1) := by
        have : (n : ℝ) < ((10 * QOf d n * (n / (10 * QOf d n) + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at this; linarith only [this]
      have hdiv : (n : ℝ) / (10 * (QOf d n : ℝ)) < ((n / (10 * QOf d n) : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 10 * (QOf d n : ℝ))).mpr (by linarith only [hlt_r])
      linarith only [hdiv]
    have h60 : (1 : ℝ) ≤ (n : ℝ) / (60 * (QOf d n : ℝ)) := by
      rw [one_le_div (by positivity)]
      have h100 : ((100 * QOf d n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hQle
      push_cast at h100; linarith only [h100, hQ_pos]
    have hdiff : (n : ℝ) / (10 * (QOf d n : ℝ)) - (n : ℝ) / (12 * (QOf d n : ℝ)) =
        (n : ℝ) / (60 * (QOf d n : ℝ)) := by field_simp [hQ_pos.ne']; ring
    linarith only [hsub, h60, hdiff]
  have hpow_le : (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ (n : ℝ) / (12 * (QOf d n : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 12 * (QOf d n : ℝ))]
    rw [Real.rpow_one] at h12
    calc
      (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (12 * (QOf d n : ℝ))
        ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (12 * (n : ℝ) ^ ((1 : ℝ) / (20 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hQ]) (Real.rpow_nonneg hn_pos.le _)
      _ = 12 * (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)) + (1 : ℝ) / (20 * (d : ℝ))) := by
          rw [Real.rpow_add hn_pos]; ring
      _ ≤ (n : ℝ) := h12
  have h8_ge_10 : n / (10 * QOf d n) ≤ n / (8 * QOf d n) :=
    Nat.div_le_div_left (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_pos (by omega) (Nat.factorial_pos _))
  exact ⟨le_trans (le_trans hpow_le hdiv10) (by exact_mod_cast h8_ge_10),
    le_trans hpow_le hdiv10, hdiv10⟩

private lemma eventually_B_le_len {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop, (BmidOf n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) / (4 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := tendsto_natCast_atTop_atTop.eventually
    (eventually_const_mul_log_pow_le_rpow (k := 3) (ε := 1 / (2 * (d : ℝ))) (by positivity) (4 * (d : ℝ)))
  filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))]
  have hfl : (BmidOf n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 :=
    Nat.floor_le (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) 3)
  nlinarith only [hfl, hn, hd_pos]

private lemma eventually_BadA {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      ((2 ^ d : ℕ) : ℝ) * ((TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) : ℕ) : ℝ) *
        (1 / (BmidOf n : ℝ) + (4 * (d : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) ≤ 1 / 4 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog3_le_rpow := tendsto_natCast_atTop_atTop.eventually
    (eventually_const_mul_log_pow_le_rpow (k := 3) (ε := 1 / (2 * (d : ℝ))) (by positivity) (4 * (d : ℝ)))
  let C0 : ℝ := 12 * ((2 ^ d : ℕ) : ℝ) * (14 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * 2)
  filter_upwards [hlog3_le_rpow, tendsto_log_nat.eventually_ge_atTop (max 4 (4 * C0)),
      eventually_ge_atTop 16] with n h3 hlog hn16
  have hlog_ge4 : 4 ≤ Real.log (n : ℝ) := le_trans (le_max_left _ _) hlog
  have hlog_geC : 4 * C0 ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlog
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_ge4]
  have hTmax_le : (TmaxOf d n : ℝ) ≤ 14 * (d : ℝ) * Real.log (n : ℝ) := by
    have hceil : (TmaxOf d n : ℝ) ≤ 13 * (d : ℝ) * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    nlinarith only [hceil, hd1_r, hlog_ge4]
  have hlog2_le : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlogp : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      simpa [Real.log_pow] using this
    have hlog2_gt : (0.6 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hnn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    push_cast; nlinarith only [hlogp, hlog2_gt, hnn, hlog_ge4]
  have hB_ge : (Real.log (n : ℝ)) ^ 3 / 2 ≤ (BmidOf n : ℝ) := by
    have hfl : (Real.log (n : ℝ)) ^ 3 < (BmidOf n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt : (Real.log (n : ℝ)) ^ 3 - 1 ≤ (BmidOf n : ℝ) := by linarith only [hfl]
    have hcub : 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
      calc (2 : ℝ) ≤ 4 ^ 3 := by norm_num
        _ ≤ (Real.log (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge4 3
    linarith only [hlt, hcub]
  have hB_pos : 0 < (BmidOf n : ℝ) := lt_of_lt_of_le (by positivity) hB_ge
  have hinvB : 1 / (BmidOf n : ℝ) ≤ 2 / (Real.log (n : ℝ)) ^ 3 := by
    rw [div_le_div_iff₀ hB_pos (pow_pos hlog_pos 3)]; linarith only [hB_ge]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinvX : (4 * (d : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ 1 / (Real.log (n : ℝ)) ^ 3 := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _) (pow_pos hlog_pos 3)]
    linarith only [h3]
  have hsum_inv : 1 / (BmidOf n : ℝ) + (4 * (d : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤
      3 / (Real.log (n : ℝ)) ^ 3 := by
    have hadd : (2 : ℝ) / (Real.log (n : ℝ)) ^ 3 + 1 / (Real.log (n : ℝ)) ^ 3 =
        3 / (Real.log (n : ℝ)) ^ 3 := by ring
    linarith only [hinvB, hinvX, hadd]
  have hprod_le : ((2 ^ d : ℕ) : ℝ) * ((TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤
      (C0 / 12) * (Real.log (n : ℝ)) ^ 2 := by
    have hcast : ((TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) : ℕ) : ℝ) =
        (TmaxOf d n : ℝ) * ((2 ^ d : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    have h1 : (TmaxOf d n : ℝ) * ((2 ^ d : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
        (14 * (d : ℝ) * Real.log (n : ℝ)) * ((2 ^ d : ℕ) : ℝ) * (2 * Real.log (n : ℝ)) := by
      have h1' : (TmaxOf d n : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤
          (14 * (d : ℝ) * Real.log (n : ℝ)) * ((2 ^ d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hTmax_le (by positivity)
      exact mul_le_mul h1' hlog2_le (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (2 ^ d))
    have heq : ((2 ^ d : ℕ) : ℝ) *
        ((14 * (d : ℝ) * Real.log (n : ℝ)) * ((2 ^ d : ℕ) : ℝ) * (2 * Real.log (n : ℝ))) =
        (C0 / 12) * (Real.log (n : ℝ)) ^ 2 := by simp only [C0]; ring
    linarith only [h2, heq]
  calc
    ((2 ^ d : ℕ) : ℝ) * ((TmaxOf d n * 2 ^ d * (Nat.log 2 n + 1) : ℕ) : ℝ) *
        (1 / (BmidOf n : ℝ) + (4 * (d : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))
      ≤ ((C0 / 12) * (Real.log (n : ℝ)) ^ 2) * (3 / (Real.log (n : ℝ)) ^ 3) :=
        mul_le_mul hprod_le hsum_inv (by positivity) (by positivity)
    _ = C0 / (4 * Real.log (n : ℝ)) := by field_simp [hlog_pos.ne']; ring
    _ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        linarith only [hlog_geC, hlog_pos]

private lemma eventually_BadB {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      ((2 ^ d : ℕ) : ℝ) *
        (1 / (zOf d n : ℝ) +
          (4 * (d : ℝ)) * Real.sqrt (3 * (QOf d n : ℝ)) /
            Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))) ≤ 1 / 4 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_small := eventually_Q_le_rpow hd1 (by positivity : (0 : ℝ) < 1 / (20 * (d : ℝ)))
  have hexp_lt : (1 : ℝ) / (40 * (d : ℝ)) < 1 / (4 * (d : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  let C1 : ℝ := 8 * ((2 ^ d : ℕ) : ℝ) * (4 * (d : ℝ)) * Real.sqrt 3
  have h1 := eventually_const_mul_rpow_le_rpow hexp_lt C1
  filter_upwards [hQ_small, eventually_z_large hd, h1, eventually_ge_atTop 1] with n hQ hz hpow hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_ge : 8 * ((2 ^ d : ℕ) : ℝ) ≤ (zOf d n : ℝ) := by
    have hnat : 8 * 2 ^ d ≤ zOf d n := by
      have h16 : 8 * 2 ^ d ≤ 2 ^ (d + 4) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left (2 ^ d) (by norm_num : 8 ≤ 2 ^ 4)
      omega
    exact_mod_cast hnat
  have hz_pos : (0 : ℝ) < (zOf d n : ℝ) := lt_of_lt_of_le (by positivity) hz_ge
  have hpart1 : ((2 ^ d : ℕ) : ℝ) * (1 / (zOf d n : ℝ)) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_div_iff₀ hz_pos (by norm_num : (0 : ℝ) < 8)]
    linarith only [hz_ge]
  have hsqrt_Q : Real.sqrt (3 * (QOf d n : ℝ)) ≤ Real.sqrt 3 * (n : ℝ) ^ ((1 : ℝ) / (40 * (d : ℝ))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hsq : Real.sqrt (QOf d n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (40 * (d : ℝ))) := by
      rw [Real.sqrt_eq_rpow]
      have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) hQ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul hn_pos.le] at hle
      have heq : (1 : ℝ) / (20 * (d : ℝ)) * (1 / 2) = 1 / (40 * (d : ℝ)) := by ring
      rwa [heq] at hle
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg 3)
  have hsqrt_X : Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) = (n : ℝ) ^ ((1 : ℝ) / (4 * (d : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hpart2 : ((2 ^ d : ℕ) : ℝ) * ((4 * (d : ℝ)) * Real.sqrt (3 * (QOf d n : ℝ)) /
      Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))) ≤ 1 / 8 := by
    rw [hsqrt_X]
    have hden_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (4 * (d : ℝ))) := Real.rpow_pos_of_pos hn_pos _
    have hmul_num : ((2 ^ d : ℕ) : ℝ) * ((4 * (d : ℝ)) * Real.sqrt (3 * (QOf d n : ℝ))) ≤
        (C1 / 8) * (n : ℝ) ^ ((1 : ℝ) / (40 * (d : ℝ))) := by
      have h1' := mul_le_mul_of_nonneg_left hsqrt_Q (by positivity : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) * (4 * (d : ℝ)))
      have heq : ((2 ^ d : ℕ) : ℝ) * (4 * (d : ℝ)) * (Real.sqrt 3 * (n : ℝ) ^ ((1 : ℝ) / (40 * (d : ℝ)))) =
          (C1 / 8) * (n : ℝ) ^ ((1 : ℝ) / (40 * (d : ℝ))) := by simp only [C1]; ring
      linarith only [h1', heq]
    calc
      ((2 ^ d : ℕ) : ℝ) * ((4 * (d : ℝ)) * Real.sqrt (3 * (QOf d n : ℝ)) /
          (n : ℝ) ^ ((1 : ℝ) / (4 * (d : ℝ))))
        = (((2 ^ d : ℕ) : ℝ) * ((4 * (d : ℝ)) * Real.sqrt (3 * (QOf d n : ℝ)))) /
            (n : ℝ) ^ ((1 : ℝ) / (4 * (d : ℝ))) := by ring
      _ ≤ ((C1 / 8) * (n : ℝ) ^ ((1 : ℝ) / (40 * (d : ℝ)))) /
            (n : ℝ) ^ ((1 : ℝ) / (4 * (d : ℝ))) :=
          div_le_div_of_nonneg_right hmul_num hden_pos.le
      _ ≤ 1 / 8 := by
          rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 8)]
          linarith only [hpow]
  linarith only [hpart1, hpart2]

private lemma eventually_r1_ub {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      (ratioConst d : ℝ) / ((n / (8 * QOf d n) : ℕ) : ℝ) ^ d ≤ 1 / (2 * (n : ℝ) ^ (d - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_small := eventually_Q_le_rpow hd1 (by positivity : (0 : ℝ) < 1 / (20 * (d : ℝ)))
  have h1 := eventually_const_mul_rpow_le_rpow (a := (1 : ℝ) / 20) (b := 1) (by norm_num)
    (2 * (ratioConst d : ℝ) * (12 : ℝ) ^ d)
  filter_upwards [hQ_small, eventually_U_lbs hd, h1, eventually_ge_atTop 1] with n hQ hU hpow hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (QOf d n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h8_ge_10 : n / (10 * QOf d n) ≤ n / (8 * QOf d n) :=
    Nat.div_le_div_left (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_pos (by omega) (Nat.factorial_pos _))
  have hU1_ge : (n : ℝ) / (12 * (QOf d n : ℝ)) ≤ ((n / (8 * QOf d n) : ℕ) : ℝ) :=
    le_trans hU.2.2 (by exact_mod_cast h8_ge_10)
  have hQd : (QOf d n : ℝ) ^ d ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    have h1' := pow_le_pow_left₀ hQ_pos.le hQ d
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at h1'
    have heq : (1 : ℝ) / (20 * (d : ℝ)) * (d : ℝ) = 1 / 20 := by field_simp [hd_pos.ne']
    rwa [heq] at h1'
  have hU1_pos : (0 : ℝ) < ((n / (8 * QOf d n) : ℕ) : ℝ) :=
    lt_of_lt_of_le (div_pos hn_pos (by positivity)) hU1_ge
  rw [div_le_div_iff₀ (pow_pos hU1_pos d) (by positivity)]
  have hpow_U1 : ((n : ℝ) / (12 * (QOf d n : ℝ))) ^ d ≤ ((n / (8 * QOf d n) : ℕ) : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) hU1_ge d
  have hnd : (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_eq, pow_succ]
    ring
  rw [Real.rpow_one] at hpow
  have hmain : 2 * (ratioConst d : ℝ) * (12 : ℝ) ^ d * (QOf d n : ℝ) ^ d ≤ (n : ℝ) := by
    calc
      2 * (ratioConst d : ℝ) * (12 : ℝ) ^ d * (QOf d n : ℝ) ^ d
        ≤ 2 * (ratioConst d : ℝ) * (12 : ℝ) ^ d * (n : ℝ) ^ ((1 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_left hQd (by positivity)
      _ ≤ (n : ℝ) := hpow
  have hmul : 2 * (ratioConst d : ℝ) * (n : ℝ) ^ (d - 1) ≤
      ((n : ℝ) / (12 * (QOf d n : ℝ))) ^ d := by
    rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
    rw [hnd]
    have hmul' := mul_le_mul_of_nonneg_right hmain (pow_nonneg hn_pos.le (d - 1))
    linarith only [hmul']
  linarith only [hmul, hpow_U1]

private lemma eventually_phase1_elem {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop, QOf d n * (4 * (n / (8 * QOf d n)) + 2 ^ d) + 1 ≤ n := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_small := eventually_Q_le_rpow hd1 (by positivity : (0 : ℝ) < 1 / (20 * (d : ℝ)))
  have hexp : 1 / (20 * (d : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 := eventually_const_mul_rpow_le_rpow hexp (4 * ((2 ^ d : ℕ) : ℝ))
  filter_upwards [hQ_small, h1, eventually_ge_atTop 16] with n hQ h4 hn16
  rw [Real.rpow_one] at h4
  have hpart1 : QOf d n * (4 * (n / (8 * QOf d n))) ≤ n / 2 := by
    have hdiv : 8 * QOf d n * (n / (8 * QOf d n)) ≤ n := Nat.mul_div_le n (8 * QOf d n)
    have heq : 2 * (QOf d n * (4 * (n / (8 * QOf d n)))) = 8 * QOf d n * (n / (8 * QOf d n)) := by ring
    omega
  have hpart2 : QOf d n * 2 ^ d + 1 ≤ n / 2 := by
    have hreal : (QOf d n : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
      have h1' := mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (2 ^ d))
      linarith only [h1', h4]
    have hnat : 4 * (QOf d n * 2 ^ d) ≤ n := by
      have hcast : ((4 * (QOf d n * 2 ^ d) : ℕ) : ℝ) = 4 * ((QOf d n : ℝ) * ((2 ^ d : ℕ) : ℝ)) := by
        push_cast; ring
      have hle_r : ((4 * (QOf d n * 2 ^ d) : ℕ) : ℝ) ≤ (n : ℝ) := by rw [hcast]; linarith only [hreal]
      exact_mod_cast hle_r
    omega
  rw [mul_add]; omega

private lemma eventually_Tmax {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ TmaxOf d n ∧ (n : ℝ) ^ d ≤ (11 / 10 : ℝ) ^ (TmaxOf d n - 1) := by
  have hd1 : 1 ≤ d := by omega
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 1, eventually_ge_atTop 2] with n hlog1 hn2
  have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hTpos : 1 ≤ TmaxOf d n := by
    have h1 : (1 : ℝ) ≤ 13 * (d : ℝ) * Real.log (n : ℝ) := by nlinarith only [hd1_r, hlog1]
    have h2 : (1 : ℝ) ≤ (TmaxOf d n : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hlog11 : (1 : ℝ) / 11 ≤ Real.log (11 / 10 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 11)
    have hinv : Real.log (10 / 11 : ℝ) = -Real.log (11 / 10 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith only [h, hinv]
  have hTsub : 13 * (d : ℝ) * Real.log (n : ℝ) - 1 ≤ ((TmaxOf d n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hTpos, Nat.cast_one]
    have hceil : 13 * (d : ℝ) * Real.log (n : ℝ) ≤ (TmaxOf d n : ℝ) := Nat.le_ceil _
    linarith only [hceil]
  have hexp_le : (d : ℝ) * Real.log (n : ℝ) ≤
      ((TmaxOf d n - 1 : ℕ) : ℝ) * Real.log (11 / 10 : ℝ) := by
    have h1 : (d : ℝ) * Real.log (n : ℝ) ≤ (13 * (d : ℝ) * Real.log (n : ℝ) - 1) * (1 / 11) := by
      nlinarith only [hd1_r, hlog1]
    have h2 : (13 * (d : ℝ) * Real.log (n : ℝ) - 1) * (1 / 11) ≤
        ((TmaxOf d n - 1 : ℕ) : ℝ) * Real.log (11 / 10 : ℝ) :=
      mul_le_mul hTsub hlog11 (by norm_num) (by nlinarith only [hTsub, hd1_r, hlog1])
    linarith only [h1, h2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_le : (n : ℝ) ^ d ≤ (11 / 10 : ℝ) ^ (TmaxOf d n - 1) := by
    have hlhs : (n : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
    have hrhs : (11 / 10 : ℝ) ^ (TmaxOf d n - 1) =
        Real.exp (((TmaxOf d n - 1 : ℕ) : ℝ) * Real.log (11 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 11 / 10), mul_comm]
    rw [hlhs, hrhs]
    exact Real.exp_le_exp.mpr hexp_le
  exact ⟨hTpos, hpow_le⟩

private lemma eventually_E_pow :
    ∀ᶠ n : ℕ in atTop, ((BmidOf n : ℝ)) ^ (EOf n) ≤ (n : ℝ) := by
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 2, tendsto_log_log_nat.eventually_ge_atTop 1,
      eventually_ge_atTop 2] with n hlog2 hll1 hn2
  have hB_le : (BmidOf n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := Nat.floor_le (by positivity)
  have hE_le : (EOf n : ℝ) ≤ Real.log (n : ℝ) / (3 * Real.log (Real.log (n : ℝ))) :=
    Nat.floor_le (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog2]
  calc
    ((BmidOf n : ℝ)) ^ (EOf n)
      ≤ ((Real.log (n : ℝ)) ^ 3) ^ (EOf n) := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le _
    _ = Real.exp ((EOf n : ℝ) * (3 * Real.log (Real.log (n : ℝ)))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (pow_pos hlog_pos 3), Real.log_pow]
        congr 1; push_cast; ring
    _ ≤ Real.exp (Real.log (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h3ll_pos : 0 < 3 * Real.log (Real.log (n : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hE_le h3ll_pos.le
        rwa [div_mul_cancel₀ _ h3ll_pos.ne'] at hmul
    _ = (n : ℝ) := Real.exp_log hn_pos

private lemma eventually_Phi_lt {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      ((BmidOf n + 1 : ℕ) : ℝ) *
        (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ (TmaxOf d n) < (2 : ℝ) ^ (EOf n) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_sq := tendsto_log_nat.eventually
    (eventually_const_mul_log_pow_le_rpow (k := 2) (ε := 1) zero_lt_one 100)
  filter_upwards [hll_sq, tendsto_log_nat.eventually_ge_atTop 10,
      tendsto_log_log_nat.eventually_ge_atTop 2] with n hsq hlog10 hll2
  simp only [Real.rpow_one] at hsq
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog10]
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith only [hll2]
  have hz_ge : 500 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (zOf d n : ℝ) :=
    Nat.le_ceil _
  have hTmax_le : (TmaxOf d n : ℝ) ≤ 14 * (d : ℝ) * Real.log (n : ℝ) := by
    have hceil : (TmaxOf d n : ℝ) ≤ 13 * (d : ℝ) * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    nlinarith only [hceil, hd1_r, hlog10]
  have hB1 : ((BmidOf n + 1 : ℕ) : ℝ) ≤ Real.exp (4 * Real.log (Real.log (n : ℝ))) := by
    have h1 : ((BmidOf n + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 3 := by
      have hfl : (BmidOf n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := Nat.floor_le (by positivity)
      have hcub : 1 ≤ (Real.log (n : ℝ)) ^ 3 := by
        calc (1 : ℝ) ≤ 10 ^ 3 := by norm_num
          _ ≤ (Real.log (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog10 3
      push_cast; linarith only [hfl, hcub]
    have h2 : 2 * (Real.log (n : ℝ)) ^ 3 ≤ (Real.log (n : ℝ)) ^ 4 := by
      have hcub_nn : 0 ≤ (Real.log (n : ℝ)) ^ 3 := by positivity
      have : (Real.log (n : ℝ)) ^ 4 = (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ) := by ring
      rw [this]; nlinarith only [hlog10, hcub_nn]
    have h3 : (Real.log (n : ℝ)) ^ 4 = Real.exp (4 * Real.log (Real.log (n : ℝ))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlog_pos]
      congr 1; push_cast; ring
    linarith only [h1, h2, h3]
  have hpow_le : (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ (TmaxOf d n) ≤
      Real.exp ((56 / 500 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
    have hstep : 1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ) ≤
        Real.exp (4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) := by
      linarith only [Real.add_one_le_exp (4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ))]
    have h1 := pow_le_pow_left₀ (by positivity) hstep (TmaxOf d n)
    rw [← Real.exp_nat_mul] at h1
    apply le_trans h1
    apply Real.exp_le_exp.mpr
    have h2 : (TmaxOf d n : ℝ) * (4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ≤
        (14 * (d : ℝ) * Real.log (n : ℝ)) *
          (4 * ((2 ^ d : ℕ) : ℝ) / (500 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)))) :=
      mul_le_mul hTmax_le
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hz_ge)
        (by positivity) (by positivity)
    have heq : (14 * (d : ℝ) * Real.log (n : ℝ)) *
        (4 * ((2 ^ d : ℕ) : ℝ) / (500 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)))) =
        (56 / 500 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
      have h2d_ne : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hd_pos.ne', h2d_ne, hll_pos.ne']; ring
    linarith only [h2, heq]
  have hE_ge : Real.log (n : ℝ) / (3 * Real.log (Real.log (n : ℝ))) - 1 ≤ (EOf n : ℝ) := by
    have hfl : Real.log (n : ℝ) / (3 * Real.log (Real.log (n : ℝ))) < (EOf n : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith only [hfl]
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  have hexp_lt : 4 * Real.log (Real.log (n : ℝ)) +
      (56 / 500 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) <
      (EOf n : ℝ) * Real.log 2 := by
    have hdiv_ge : 100 * Real.log (Real.log (n : ℝ)) ≤
        Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      rw [le_div_iff₀ hll_pos]
      have : 100 * Real.log (Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ)) =
          100 * (Real.log (Real.log (n : ℝ))) ^ 2 := by ring
      linarith only [hsq, this]
    have hmul : (Real.log (n : ℝ) / (3 * Real.log (Real.log (n : ℝ))) - 1) * Real.log 2 ≤
        (EOf n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hE_ge (by linarith only [hlog2_gt])
    have hdiv3 : Real.log (n : ℝ) / (3 * Real.log (Real.log (n : ℝ))) =
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) / 3 := by ring
    rw [hdiv3] at hmul
    set r := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
    have hr_pos : 0 < r := by positivity
    have h1 : (0.23 : ℝ) * r - 1 ≤ (EOf n : ℝ) * Real.log 2 := by
      nlinarith only [hmul, hlog2_gt, hlog2_lt1, hr_pos]
    nlinarith only [h1, hdiv_ge, hll2]
  calc
    ((BmidOf n + 1 : ℕ) : ℝ) * (1 + 4 * ((2 ^ d : ℕ) : ℝ) / (zOf d n : ℝ)) ^ (TmaxOf d n)
      ≤ Real.exp (4 * Real.log (Real.log (n : ℝ))) *
          Real.exp ((56 / 500 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul hB1 hpow_le (by positivity) (Real.exp_pos _).le
    _ = Real.exp (4 * Real.log (Real.log (n : ℝ)) +
          (56 / 500 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :=
        (Real.exp_add _ _).symm
    _ < Real.exp ((EOf n : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hexp_lt
    _ = (2 : ℝ) ^ (EOf n) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

private lemma eventually_goodScale {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop, GoodScale d n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_U_const : ∀ᶠ n : ℕ in atTop,
      8 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) + 4 * (d : ℝ) * (1 + ((2 ^ d : ℕ) : ℝ)) +
        40 * (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * (d : ℝ)))).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 16, eventually_z_large hd, eventually_z_le_B hd,
      eventually_Q_le hd, eventually_n_half hd, eventually_U_lbs hd, h_U_const,
      eventually_B_le_len hd, eventually_BadA hd, eventually_BadB hd, eventually_r1_ub hd,
      eventually_phase1_elem hd, eventually_Tmax hd, eventually_E_pow, eventually_Phi_lt hd]
    with n hn16 hz hzB hQle hnhalf hUlbs hUconst hBlen hBadA hBadB hr1 hp1 hTmax hEpow hPhi
  exact {
    hd := hd
    hn := hn16
    hz_ge := hz
    hz_le_B := hzB
    hQ_le := hQle
    hn_half := hnhalf
    hU1_lb := hUlbs.1
    hU2_lb := hUlbs.2.1
    hU_const := hUconst
    hB_le_len := hBlen
    hBadA := hBadA
    hBadB := hBadB
    hr1_ub := hr1
    hphase1_elem := hp1
    hphase2_U := hUlbs.2.2
    hTmax_pos := hTmax.1
    hTmax_ge := hTmax.2
    hE_pow := hEpow
    hPhi_lt := hPhi
  }

/-- Eventually, the starting bound `A(m') ≤ (m')^(2^(d-1) * TmaxOf d m')` satisfies
`A(m') ^ 2 ≤ 2 ^ (m / 2)` for all `m' ≤ 2 * m`. -/
private lemma eventually_A_sq_le_two_pow_half {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ m : ℕ in atTop, ∀ m' : ℕ, m' ≤ 2 * m →
      (m' ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 ≤ 2 ^ (m / 2) := by
  let C : ℝ := 200 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ)
  have ht2m : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 2 * m) tendsto_id)
  have h1 := ht2m.eventually (eventually_const_mul_log_pow_le_rpow (k := 2) (ε := 1) zero_lt_one C)
  filter_upwards [h1, tendsto_log_nat.eventually_ge_atTop 2, eventually_ge_atTop 16]
    with m hbound hlog2 hm16
  intro m' hm'
  by_cases hm'0 : m' ≤ 1
  · have hpow1 : (m' ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 ≤ 1 := by
      have : m' ^ (2 ^ (d - 1) * TmaxOf d m') ≤ 1 := by
        rcases (by omega : m' = 0 ∨ m' = 1) with rfl | rfl
        · by_cases h0 : 2 ^ (d - 1) * TmaxOf d 0 = 0
          · simp [h0]
          · simp [zero_pow h0]
        · simp
      exact Nat.pow_le_pow_left this 2
    exact le_trans hpow1 Nat.one_le_two_pow
  · push Not at hm'0
    simp only [Real.rpow_one] at hbound
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_m' : Real.log (m' : ℝ) ≤ Real.log ((2 * m : ℕ) : ℝ) :=
      Real.log_le_log hm'_pos (by exact_mod_cast hm')
    have hlog_2m_ge2 : 2 ≤ Real.log ((2 * m : ℕ) : ℝ) := by
      have h1 : Real.log (m : ℝ) ≤ Real.log ((2 * m : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : m ≤ 2 * m))
      linarith only [hlog2, h1]
    have hT_le : (TmaxOf d m' : ℝ) ≤ 14 * (d : ℝ) * Real.log ((2 * m : ℕ) : ℝ) := by
      have hceil : (TmaxOf d m' : ℝ) ≤ 13 * (d : ℝ) * Real.log (m' : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m'))))).le
      have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith only [hceil, hlog_m', hlog_2m_ge2, hd1_r]
    have h2pow_eq : 2 * ((2 ^ (d - 1) : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) := by
      have : 2 * 2 ^ (d - 1) = 2 ^ d := by
        have hd_eq : d = (d - 1) + 1 := by omega
        conv_rhs => rw [hd_eq, pow_succ]
        ring
      exact_mod_cast this
    have hlog_lhs : Real.log ((((m' ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 : ℕ) : ℝ)) ≤
        ((m / 2 : ℕ) : ℝ) * Real.log 2 := by
      have hcast : ((((m' ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 : ℕ) : ℝ)) =
          ((m' : ℝ) ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 := by push_cast; rfl
      rw [hcast, Real.log_pow, Real.log_pow]
      push_cast
      have hlog2_gt : (0.6 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hm_half_ge : ((m : ℝ) - 1) / 2 ≤ ((m / 2 : ℕ) : ℝ) := by
        have : m ≤ 2 * (m / 2) + 1 := by omega
        have h1 : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith only [h1]
      have hm_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
      have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [h2m_cast] at hbound
      have hprod : 2 * (((2 ^ (d - 1) : ℕ) : ℝ) * (TmaxOf d m' : ℝ) * Real.log (m' : ℝ)) ≤
          14 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 := by
        have hstep1 : (TmaxOf d m' : ℝ) * Real.log (m' : ℝ) ≤
            (14 * (d : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) * Real.log ((2 * m : ℕ) : ℝ) :=
          mul_le_mul hT_le hlog_m'
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m'))) (by positivity)
        have hstep2 := mul_le_mul_of_nonneg_left hstep1
          (by positivity : (0 : ℝ) ≤ 2 * ((2 ^ (d - 1) : ℕ) : ℝ))
        have hr1 : 2 * ((2 ^ (d - 1) : ℕ) : ℝ) * ((TmaxOf d m' : ℝ) * Real.log (m' : ℝ)) =
            2 * (((2 ^ (d - 1) : ℕ) : ℝ) * (TmaxOf d m' : ℝ) * Real.log (m' : ℝ)) := by ring
        have hr2 : 2 * ((2 ^ (d - 1) : ℕ) : ℝ) *
            ((14 * (d : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) * Real.log ((2 * m : ℕ) : ℝ)) =
            14 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 := by
          calc
            2 * ((2 ^ (d - 1) : ℕ) : ℝ) *
                ((14 * (d : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) * Real.log ((2 * m : ℕ) : ℝ))
              = 14 * (d : ℝ) * (2 * ((2 ^ (d - 1) : ℕ) : ℝ)) * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 := by ring
            _ = 14 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 := by rw [h2pow_eq]
        linarith only [hstep2, hr1, hr2]
      have hC_bound : 14 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 ≤
          (14 / 200 : ℝ) * (2 * (m : ℝ)) := by
        have heq : 14 * (d : ℝ) * ((2 ^ d : ℕ) : ℝ) * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2 =
            (14 / 200 : ℝ) * (C * (Real.log ((2 * m : ℕ) : ℝ)) ^ 2) := by simp only [C]; ring
        rw [heq]
        have h2m_cast' : Real.log ((2 * m : ℕ) : ℝ) = Real.log (2 * (m : ℝ)) := by rw [h2m_cast]
        rw [h2m_cast']
        linarith only [hbound]
      have hcast2 : ((2 ^ (d - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (d - 1) := by norm_cast
      rw [hcast2] at hprod
      nlinarith only [hprod, hC_bound, hm_half_ge, hlog2_gt, hm_r]
    have hlhs_pos : (0 : ℝ) < ((((m' ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 : ℕ) : ℝ)) := by
      exact_mod_cast pow_pos (pow_pos (by omega : 0 < m') _) 2
    have hreal : ((((m' ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 : ℕ) : ℝ)) ≤ ((2 ^ (m / 2) : ℕ) : ℝ) := by
      calc
        ((((m' ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 : ℕ) : ℝ))
          = Real.exp (Real.log ((((m' ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 : ℕ) : ℝ))) :=
            (Real.exp_log hlhs_pos).symm
        _ ≤ Real.exp (((m / 2 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_lhs
        _ = (2 : ℝ) ^ (m / 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        _ = ((2 ^ (m / 2) : ℕ) : ℝ) := by norm_cast
    exact_mod_cast hreal

/-- Unified Tenenbaum bound for any divisibility-monotone sequence `N` sandwiched between
`lcm(1..n)` and `n!`. -/
private theorem unified_tenenbaum_bound {N : ℕ → ℕ}
    (hmono : ∀ m n, m ≤ n → N m ∣ N n)
    (hLN : ∀ n, L n ∣ N n)
    (hNfac : ∀ n, N n ∣ n.factorial)
    {α : ℝ} (hα : 1 < α) :
    ∃ C : ℝ, ∀ n : ℕ, h α (N n) ≤ C := by
  -- Choose `d ≥ 3` with `(d - 1) * (α - 1) ≥ 3`
  let d : ℕ := max 3 (Nat.ceil (3 / (α - 1)) + 1)
  have hd3 : 3 ≤ d := le_max_left _ _
  have hd_exp : (3 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * (α - 1) := by
    have hge : Nat.ceil (3 / (α - 1)) ≤ d - 1 := by
      have : Nat.ceil (3 / (α - 1)) + 1 ≤ d := le_max_right _ _
      omega
    have h1 : 3 / (α - 1) ≤ ((d - 1 : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hge)
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    exact (div_le_iff₀ hα1).mp h1
  -- Extract threshold `m₀ ≥ 4` from `eventually_goodScale` and `eventually_A_sq_le_two_pow_half`
  have hev := (eventually_goodScale hd3).and (eventually_A_sq_le_two_pow_half hd3)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨m₀', hm₀'⟩
  let m₀ : ℕ := max m₀' 4
  have hm₀_ge4 : 4 ≤ m₀ := le_max_right _ _
  have hgood : ∀ m ≥ m₀, GoodScale d m := fun m hm => (hm₀' m (le_trans (le_max_left _ _) hm)).1
  have hAsq : ∀ m ≥ m₀, ∀ m' ≤ 2 * m,
      (m' ^ (2 ^ (d - 1) * TmaxOf d m')) ^ 2 ≤ 2 ^ (m / 2) :=
    fun m hm => (hm₀' m (le_trans (le_max_left _ _) hm)).2
  -- For every `m ≥ m₀`, construct `(A_m, S_m)` with `H α S_m ≤ 2 / m`
  have hstep_cov : ∀ m ≥ m₀,
      ∃ (A : ℕ) (S : Finset ℕ),
        0 < A ∧ A ∣ N m ∧ A ≤ m ^ (2 ^ (d - 1) * TmaxOf d m) ∧
        CoversWithGap S A (N m / A) (1 / (m : ℝ) ^ (d - 1)) ∧
        (∀ x ∈ S, x ∣ N m) ∧
        H α S ≤ 2 / (m : ℝ) := by
    intro m hm
    rcases exists_covering_of_goodScale (hgood m hm) (hLN m) (hNfac m) with
      ⟨A, S, hApos, hAdvd, hAle, hcov, hSdvd⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hδ0 : 0 < 1 / (m : ℝ) ^ (d - 1) := by positivity
    have hδ1 : 1 / (m : ℝ) ^ (d - 1) ≤ 1 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
      exact (div_le_one (by positivity)).mpr hm1
    have hH1 := H_le_of_coversWithGap hα hδ0 hδ1 hcov
    -- Bound `(1 / m^(d-1))^(α-1) ≤ m^(-3)` and `log (N m / A) ≤ m^2`
    have hδpow : (1 / (m : ℝ) ^ (d - 1)) ^ (α - 1) ≤ 1 / (m : ℝ) ^ 3 := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hm_pos.le, one_div]
      apply inv_anti₀ (pow_pos hm_pos 3)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m))
        (by exact_mod_cast hd_exp)
    have hlog_le : Real.log ((N m / A : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hNm_pos : 0 < N m := Nat.pos_of_dvd_of_pos (hNfac m) (Nat.factorial_pos m)
      have hdiv_le : N m / A ≤ m ^ m := by
        calc
          N m / A ≤ N m := Nat.div_le_self _ _
          _ ≤ m.factorial := Nat.le_of_dvd (Nat.factorial_pos m) (hNfac m)
          _ ≤ m ^ m := Nat.factorial_le_pow m
      by_cases hq0 : N m / A = 0
      · rw [hq0, Nat.cast_zero, Real.log_zero]; positivity
      · have hq_pos : (0 : ℝ) < ((N m / A : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
        calc
          Real.log ((N m / A : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ m) :=
            Real.log_le_log hq_pos (by exact_mod_cast hdiv_le)
          _ = (m : ℝ) * Real.log (m : ℝ) := Real.log_pow _ _
          _ ≤ (m : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)) hm_pos.le
          _ = (m : ℝ) ^ 2 := by ring
    have hH2 : H α S ≤ 2 / (m : ℝ) := by
      calc
        H α S ≤ 2 * (1 / (m : ℝ) ^ (d - 1)) ^ (α - 1) * Real.log ((N m / A : ℕ) : ℝ) := hH1
        _ ≤ 2 * (1 / (m : ℝ) ^ 3) * (m : ℝ) ^ 2 := by
            have hlog_nn : 0 ≤ Real.log ((N m / A : ℕ) : ℝ) :=
              Real.log_nonneg (by
                have hA_le_Nm : A ≤ N m :=
                  Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hNfac m) (Nat.factorial_pos m)) hAdvd
                have : 1 ≤ N m / A := Nat.div_pos hA_le_Nm hApos
                exact_mod_cast this)
            have h1 := mul_le_mul_of_nonneg_left hδpow (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul h1 hlog_le hlog_nn (by positivity)
        _ = 2 / (m : ℝ) := by field_simp [hm_pos.ne']
    exact ⟨A, S, hApos, hAdvd, hAle, hcov, hSdvd, hH2⟩
  -- Fix the base block at `m₀`
  rcases hstep_cov m₀ le_rfl with ⟨A₀, S₀, hA₀pos, hA₀dvd, hA₀le, hcov₀, hS₀dvd, hH₀⟩
  -- Strong induction for `n ≥ m₀`: glue overlapping blocks up to `N n / A n`
  have hglue : ∀ n ≥ m₀,
      ∃ (T : Finset ℕ) (hT : T.Nonempty),
        (∀ x ∈ T, x ∣ N n) ∧
        T.min' hT ≤ A₀ ∧
        N n ≤ T.max' hT * T.max' hT ∧
        H α T ≤ 8 / (m₀ : ℝ) - 4 / (n : ℝ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      have hNm₀_pos : 0 < N m₀ := Nat.pos_of_dvd_of_pos (hNfac m₀) (Nat.factorial_pos m₀)
      have hNn_pos : 0 < N n := Nat.pos_of_dvd_of_pos (hNfac n) (Nat.factorial_pos n)
      rcases hstep_cov n hn with ⟨An, Sn, hAnpos, hAndvd, hAnle, hcovn, hSndvd, hHn⟩
      have hSn_ne : Sn.Nonempty := ⟨An, hcovn.2.1⟩
      have hSn_pos : ∀ x ∈ Sn, 0 < x := fun x hx => Nat.pos_of_dvd_of_pos (hSndvd x hx) hNn_pos
      have hSn_min : Sn.min' hSn_ne = An := by
        apply le_antisymm (Finset.min'_le Sn An hcovn.2.1)
        exact (hcovn.2.2.2.1 _ (Finset.min'_mem Sn hSn_ne)).1
      have hSn_max : Sn.max' hSn_ne = N n / An := by
        apply le_antisymm
        · exact (hcovn.2.2.2.1 _ (Finset.max'_mem Sn hSn_ne)).2
        · exact Finset.le_max' Sn (N n / An) hcovn.2.2.1
      have hAn_sq_le_Nn : An * An ≤ N n := by
        have h1 : An ^ 2 ≤ (n ^ (2 ^ (d - 1) * TmaxOf d n)) ^ 2 := Nat.pow_le_pow_left hAnle 2
        have h2 : (n ^ (2 ^ (d - 1) * TmaxOf d n)) ^ 2 ≤ 2 ^ (n / 2) := hAsq n hn n (by omega)
        have h3 : 2 ^ (n / 2) ≤ L n := two_pow_half_le_L n
        have h4 : L n ≤ N n := Nat.le_of_dvd hNn_pos (hLN n)
        simpa [sq] using le_trans h1 (le_trans h2 (le_trans h3 h4))
      have hNn_le_max_sq : N n ≤ (N n / An) * (N n / An) := by
        have hmul : An * (N n / An) = N n := Nat.mul_div_cancel' hAndvd
        have hAn_le_q : An ≤ N n / An := Nat.le_of_mul_le_mul_left (hmul.symm ▸ hAn_sq_le_Nn) hAnpos
        calc N n = An * (N n / An) := hmul.symm
          _ ≤ (N n / An) * (N n / An) := Nat.mul_le_mul_right _ hAn_le_q
      have hA₀_le_q : A₀ ≤ N n / An := by
        have hA₀_sq : A₀ ^ 2 ≤ N n := by
          have h1 : A₀ ^ 2 ≤ (m₀ ^ (2 ^ (d - 1) * TmaxOf d m₀)) ^ 2 := Nat.pow_le_pow_left hA₀le 2
          have h2 : (m₀ ^ (2 ^ (d - 1) * TmaxOf d m₀)) ^ 2 ≤ 2 ^ (m₀ / 2) := hAsq m₀ le_rfl m₀ (by omega)
          have h3 : 2 ^ (m₀ / 2) ≤ L m₀ := two_pow_half_le_L m₀
          have h4 : L m₀ ≤ N m₀ := Nat.le_of_dvd hNm₀_pos (hLN m₀)
          have h5 : N m₀ ≤ N n := Nat.le_of_dvd hNn_pos (hmono m₀ n hn)
          exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 h5)))
        have hmul : An * (N n / An) = N n := Nat.mul_div_cancel' hAndvd
        have hprod : (A₀ * An) ^ 2 ≤ (N n) ^ 2 := by
          rw [mul_pow, sq (N n)]
          exact Nat.mul_le_mul hA₀_sq (by simpa [sq] using hAn_sq_le_Nn)
        have hprod' : A₀ * An ≤ N n := (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hprod
        exact Nat.le_of_mul_le_mul_right (by rw [mul_comm (N n / An) An, hmul]; exact hprod') hAnpos
      by_cases hsmall : n ≤ 2 * m₀
      · -- Base band `m₀ ≤ n ≤ 2 * m₀`: union `S₀ ∪ Sn`
        have hS₀_ne : S₀.Nonempty := ⟨A₀, hcov₀.2.1⟩
        have hS₀_dvd_Nn : ∀ x ∈ S₀, x ∣ N n := fun x hx => dvd_trans (hS₀dvd x hx) (hmono m₀ n hn)
        have hS₀_pos : ∀ x ∈ S₀, 0 < x := fun x hx => Nat.pos_of_dvd_of_pos (hS₀dvd x hx) hNm₀_pos
        have hS₀_min : S₀.min' hS₀_ne = A₀ := by
          apply le_antisymm (Finset.min'_le S₀ A₀ hcov₀.2.1)
          exact (hcov₀.2.2.2.1 _ (Finset.min'_mem S₀ hS₀_ne)).1
        have hS₀_max : S₀.max' hS₀_ne = N m₀ / A₀ := by
          apply le_antisymm
          · exact (hcov₀.2.2.2.1 _ (Finset.max'_mem S₀ hS₀_ne)).2
          · exact Finset.le_max' S₀ (N m₀ / A₀) hcov₀.2.2.1
        have hAn_le_S₀max : An ≤ N m₀ / A₀ := by
          have hA₀_sq : A₀ ^ 2 ≤ N m₀ := by
            have h1 := Nat.pow_le_pow_left hA₀le 2
            have h2 := hAsq m₀ le_rfl m₀ (by omega)
            have h3 := two_pow_half_le_L m₀
            have h4 := Nat.le_of_dvd hNm₀_pos (hLN m₀)
            exact le_trans h1 (le_trans h2 (le_trans h3 h4))
          have hAn_sq : An ^ 2 ≤ N m₀ := by
            have h1 := Nat.pow_le_pow_left hAnle 2
            have h2 := hAsq m₀ le_rfl n hsmall
            have h3 := two_pow_half_le_L m₀
            have h4 := Nat.le_of_dvd hNm₀_pos (hLN m₀)
            exact le_trans h1 (le_trans h2 (le_trans h3 h4))
          have hmul : A₀ * (N m₀ / A₀) = N m₀ := Nat.mul_div_cancel' hA₀dvd
          have hprod : (A₀ * An) ^ 2 ≤ (N m₀) ^ 2 := by
            rw [mul_pow, sq (N m₀)]; exact Nat.mul_le_mul hA₀_sq hAn_sq
          have hprod' : A₀ * An ≤ N m₀ := (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hprod
          exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hprod') hA₀pos
        have hU_ne : (S₀ ∪ Sn).Nonempty := hS₀_ne.mono Finset.subset_union_left
        refine ⟨S₀ ∪ Sn, hU_ne, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases Finset.mem_union.mp hx with h | h
          · exact hS₀_dvd_Nn x h
          · exact hSndvd x h
        · exact Finset.min'_le _ A₀ (Finset.mem_union_left Sn hcov₀.2.1)
        · have hle : N n / An ≤ (S₀ ∪ Sn).max' hU_ne :=
            Finset.le_max' _ _ (Finset.mem_union_right S₀ hcovn.2.2.1)
          exact le_trans hNn_le_max_sq (Nat.mul_le_mul hle hle)
        · have hU := H_union_le hα.le hS₀_ne hSn_ne hS₀_pos hSn_pos
            (by rw [hS₀_min, hSn_max]; exact hA₀_le_q)
            (by rw [hSn_min, hS₀_max]; exact hAn_le_S₀max)
          have h6 : 6 / (n : ℝ) ≤ 6 / (m₀ : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hn)
          have hadd1 : (2 : ℝ) / (m₀ : ℝ) + 6 / (m₀ : ℝ) = 8 / (m₀ : ℝ) := by ring
          have hadd2 : (2 : ℝ) / (n : ℝ) + 4 / (n : ℝ) = 6 / (n : ℝ) := by ring
          linarith only [hU, hH₀, hHn, h6, hadd1, hadd2]
      · -- Inductive step `n > 2 * m₀`: step down to `n' = (n + 1) / 2`
        push Not at hsmall
        let n' : ℕ := (n + 1) / 2
        have hn'_ge : m₀ ≤ n' := by omega
        have hn'_lt : n' < n := by omega
        have hn_le_2n' : n ≤ 2 * n' := by omega
        rcases ih n' hn'_lt hn'_ge with ⟨T', hT', hT'dvd, hT'min, hT'max, hHT'⟩
        have hT'_pos : ∀ x ∈ T', 0 < x := fun x hx =>
          Nat.pos_of_dvd_of_pos (hT'dvd x hx) (Nat.pos_of_dvd_of_pos (hNfac n') (Nat.factorial_pos n'))
        have hT'_dvd_Nn : ∀ x ∈ T', x ∣ N n := fun x hx => dvd_trans (hT'dvd x hx) (hmono n' n hn'_lt.le)
        have hAn_le_T'max : An ≤ T'.max' hT' := by
          have hNn'_pos : 0 < N n' := Nat.pos_of_dvd_of_pos (hNfac n') (Nat.factorial_pos n')
          have hAn_sq : An ^ 2 ≤ (T'.max' hT') ^ 2 := by
            have h1 := Nat.pow_le_pow_left hAnle 2
            have h2 := hAsq n' hn'_ge n hn_le_2n'
            have h3 := two_pow_half_le_L n'
            have h4 := Nat.le_of_dvd hNn'_pos (hLN n')
            have h5 : N n' ≤ (T'.max' hT') ^ 2 := by simpa [sq] using hT'max
            exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 h5)))
          exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hAn_sq
        have hU_ne : (T' ∪ Sn).Nonempty := hT'.mono Finset.subset_union_left
        refine ⟨T' ∪ Sn, hU_ne, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases Finset.mem_union.mp hx with h | h
          · exact hT'_dvd_Nn x h
          · exact hSndvd x h
        · exact le_trans (Finset.min'_le _ (T'.min' hT') (Finset.mem_union_left Sn (Finset.min'_mem T' hT'))) hT'min
        · have hle : N n / An ≤ (T' ∪ Sn).max' hU_ne :=
            Finset.le_max' _ _ (Finset.mem_union_right T' hcovn.2.2.1)
          exact le_trans hNn_le_max_sq (Nat.mul_le_mul hle hle)
        · have hU := H_union_le hα.le hT' hSn_ne hT'_pos hSn_pos
            (by rw [hSn_max]; exact le_trans hT'min hA₀_le_q)
            (by rw [hSn_min]; exact hAn_le_T'max)
          have hstep_frac : 6 / (n : ℝ) ≤ 4 / (n' : ℝ) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
            have hnat : 3 * n' ≤ 2 * n := by omega
            have hreal : ((3 * n' : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast at hreal; linarith only [hreal]
          have hadd : (2 : ℝ) / (n : ℝ) + 4 / (n : ℝ) = 6 / (n : ℝ) := by ring
          linarith only [hU, hHT', hHn, hstep_frac, hadd]
  -- Combine large `n ≥ max m₀ A₀` with finite prefix `n < max m₀ A₀`
  let M₀ : ℕ := max m₀ A₀
  let C_large : ℝ := 2 * ((∑' k : ℕ, ((k : ℝ) ^ α)⁻¹) + 8 / (m₀ : ℝ))
  let C_small : ℝ := (Finset.range (M₀ + 1)).sup' (by simp) (fun n => h α (N n))
  refine ⟨max C_large C_small, fun n => ?_⟩
  by_cases hn : n ≤ M₀
  · exact le_trans (Finset.le_sup' (fun k => h α (N k)) (Finset.mem_range.mpr (by omega)))
      (le_max_right _ _)
  · push Not at hn
    have hn_ge_m₀ : m₀ ≤ n := le_trans (le_max_left _ _) hn.le
    have hn_ge_A₀ : A₀ ≤ n := le_trans (le_max_right _ _) hn.le
    rcases hglue n hn_ge_m₀ with ⟨T, hT, hTdvd, hTmin, hTmax, hHT⟩
    let In := Finset.Icc 1 n
    have hIn_ne : In.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hNn_pos : 0 < N n := Nat.pos_of_dvd_of_pos (hNfac n) (Nat.factorial_pos n)
    have hIn_dvd : ∀ x ∈ In, x ∣ N n := fun x hx =>
      dvd_trans (dvd_L (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2) (hLN n)
    have hIn_pos : ∀ x ∈ In, 0 < x := fun x hx => (Finset.mem_Icc.mp hx).1
    have hT_pos : ∀ x ∈ T, 0 < x := fun x hx => Nat.pos_of_dvd_of_pos (hTdvd x hx) hNn_pos
    have hIn_min : In.min' hIn_ne = 1 := by
      apply le_antisymm (Finset.min'_le In 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      exact (Finset.mem_Icc.mp (Finset.min'_mem In hIn_ne)).1
    have hIn_max : In.max' hIn_ne = n := by
      apply le_antisymm (Finset.mem_Icc.mp (Finset.max'_mem In hIn_ne)).2
      exact Finset.le_max' In n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hU_ne : (In ∪ T).Nonempty := hIn_ne.mono Finset.subset_union_left
    have hU_dvd : ∀ x ∈ In ∪ T, x ∣ N n := by
      intro x hx; rcases Finset.mem_union.mp hx with h | h
      · exact hIn_dvd x h
      · exact hTdvd x h
    have h1_mem : 1 ∈ In ∪ T := Finset.mem_union_left T (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hU_max : N n ≤ (In ∪ T).max' hU_ne * (In ∪ T).max' hU_ne := by
      have hle : T.max' hT ≤ (In ∪ T).max' hU_ne :=
        Finset.le_max' _ _ (Finset.mem_union_right In (Finset.max'_mem T hT))
      exact le_trans hTmax (Nat.mul_le_mul hle hle)
    have hhalf := h_le_two_mul_H_half hα.le hNn_pos hU_ne hU_dvd h1_mem hU_max
    have hunion := H_union_le hα.le hIn_ne hT hIn_pos hT_pos
      (by rw [hIn_min]; exact hT_pos _ (Finset.max'_mem T hT))
      (by rw [hIn_max]; exact le_trans hTmin hn_ge_A₀)
    have hIn_le := H_Icc_le hα n
    have h4_nn : (0 : ℝ) ≤ 4 / (n : ℝ) := by positivity
    have hfinal : h α (N n) ≤ C_large := by
      simp only [C_large]; linarith only [hhalf, hunion, hIn_le, hHT, h4_nn]
    exact le_trans hfinal (le_max_left _ _)

theorem erdos_1099.variants.factorial : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α n.factorial ≤ C := fun _ hα =>
  unified_tenenbaum_bound (N := Nat.factorial)
    (fun _ _ hmn => Nat.factorial_dvd_factorial hmn)
    L_dvd_factorial
    (fun _ => dvd_refl _)
    hα

theorem erdos_1099.variants.lcm : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α ((Finset.Icc 1 n).lcm id) ≤ C := fun _ hα =>
  unified_tenenbaum_bound (N := L)
    (fun _ _ hmn => L_dvd_L_of_le hmn)
    (fun _ => dvd_refl _)
    L_dvd_factorial
    hα

theorem erdos_1099.variants.ratio_sum : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    ∑ i : Fin (n.divisors.card - 1), ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i) -
      n.divisors.card - Real.log n ≤ C := by
  rcases erdos_1099.variants.factorial 2 (by norm_num) with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨(max N 1).factorial, ?_, ?_⟩
  · exact le_trans (le_max_left N 1) (Nat.self_le_factorial _)
  · set m := (max N 1).factorial
    have hm_pos : 0 < m := Nat.factorial_pos _
    have hcard_pos : 0 < m.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm_pos.ne'⟩
    have hdiv_pos : ∀ j : Fin m.divisors.card, (0 : ℝ) < (Nat.nth (· ∣ m) j.1 : ℝ) := by
      intro j
      rw [nth_dvd_eq_orderEmbOfFin hm_pos j]
      exact Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (Finset.orderEmbOfFin_mem m.divisors rfl j))
    have hstep_le : ∀ i : Fin (m.divisors.card - 1),
        ((Nat.nth (· ∣ m) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ m) i.1 : ℝ) - 1) -
          (Real.log (Nat.nth (· ∣ m) (i.1 + 1) : ℝ) - Real.log (Nat.nth (· ∣ m) i.1 : ℝ)) ≤
        ((Nat.nth (· ∣ m) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ m) i.1 : ℝ) - 1) ^ (2 : ℝ) := by
      intro i
      have hd0_pos : (0 : ℝ) < (Nat.nth (· ∣ m) i.1 : ℝ) := hdiv_pos ⟨i.1, by omega⟩
      have hd1_pos : (0 : ℝ) < (Nat.nth (· ∣ m) (i.1 + 1) : ℝ) := hdiv_pos ⟨i.1 + 1, by omega⟩
      have hlt : Nat.nth (· ∣ m) i.1 < Nat.nth (· ∣ m) (i.1 + 1) := by
        rw [nth_dvd_eq_orderEmbOfFin hm_pos ⟨i.1, by omega⟩,
          nth_dvd_eq_orderEmbOfFin hm_pos ⟨i.1 + 1, by omega⟩]
        exact (m.divisors.orderEmbOfFin rfl).strictMono (by show i.1 < i.1 + 1; omega)
      set x : ℝ := (Nat.nth (· ∣ m) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ m) i.1 : ℝ)
      have hx1 : 1 ≤ x := (one_le_div hd0_pos).mpr (by exact_mod_cast hlt.le)
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hlog_eq : Real.log (Nat.nth (· ∣ m) (i.1 + 1) : ℝ) - Real.log (Nat.nth (· ∣ m) i.1 : ℝ) =
          Real.log x := (Real.log_div hd1_pos.ne' hd0_pos.ne').symm
      rw [hlog_eq, Real.rpow_two]
      have hlog_ge : 1 - x⁻¹ ≤ Real.log x := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
        rw [Real.log_inv] at h; linarith
      have halg : (x - 1) - (1 - x⁻¹) ≤ (x - 1) ^ 2 := by
        have hid : (x - 1) - (1 - x⁻¹) = (x - 1) ^ 2 / x := by field_simp [hx_pos.ne']
        rw [hid]
        exact div_le_self (sq_nonneg (x - 1)) hx1
      linarith
    have htele : ∑ i : Fin (m.divisors.card - 1),
        (Real.log (Nat.nth (· ∣ m) (i.1 + 1) : ℝ) - Real.log (Nat.nth (· ∣ m) i.1 : ℝ)) =
        Real.log (m : ℝ) := by
      let Lf : ℕ → ℝ := fun k => Real.log (Nat.nth (· ∣ m) k : ℝ)
      have h1 : ∑ i : Fin (m.divisors.card - 1),
          (Real.log (Nat.nth (· ∣ m) (i.1 + 1) : ℝ) - Real.log (Nat.nth (· ∣ m) i.1 : ℝ)) =
          ∑ i : Fin (m.divisors.card - 1), (Lf (i.1 + 1) - Lf i.1) := rfl
      rw [h1, Fin.sum_univ_eq_sum_range (fun k => Lf (k + 1) - Lf k), Finset.sum_range_sub]
      simp only [Lf]
      have htop : Nat.nth (· ∣ m) (m.divisors.card - 1) = m := by
        rw [nth_dvd_eq_orderEmbOfFin hm_pos ⟨m.divisors.card - 1, by omega⟩,
          Finset.orderEmbOfFin_last rfl hcard_pos]
        apply le_antisymm
        · exact Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors (Finset.max'_mem _ _))
        · exact Finset.le_max' _ m (Nat.mem_divisors.mpr ⟨dvd_refl m, hm_pos.ne'⟩)
      have hbot : Nat.nth (· ∣ m) 0 = 1 := by
        rw [nth_dvd_eq_orderEmbOfFin hm_pos ⟨0, hcard_pos⟩,
          Finset.orderEmbOfFin_zero rfl hcard_pos]
        apply le_antisymm
        · exact Finset.min'_le _ 1 (Nat.one_mem_divisors.mpr hm_pos.ne')
        · exact Nat.pos_of_mem_divisors (Finset.min'_mem _ _)
      rw [htop, hbot, Nat.cast_one, Real.log_one, sub_zero]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep_le i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, htele] at hsum_le
    have hcard_cast : ((m.divisors.card - 1 : ℕ) : ℝ) = (m.divisors.card : ℝ) - 1 := by
      rw [Nat.cast_sub hcard_pos, Nat.cast_one]
    rw [hcard_cast] at hsum_le
    have hh2 : ∑ i : Fin (m.divisors.card - 1),
        ((Nat.nth (· ∣ m) (i.1 + 1) : ℝ) / (Nat.nth (· ∣ m) i.1 : ℝ) - 1) ^ (2 : ℝ) = h 2 m := rfl
    have hm_le_C : h 2 m ≤ C := hC (max N 1)
    linarith

end Erdos1099
