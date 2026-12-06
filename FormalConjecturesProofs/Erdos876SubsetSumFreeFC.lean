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
public import FormalConjecturesProofs.Erdos12DivisibilityFC
public import FormalConjecturesProofs.Erdos345KthPowersFC

/-!
# Erdős Problem 876: Subset-Sum-Free Sequences

This file proves the five solved variants of Erdős Problem 876 from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/876.lean`):
* `erdos_876.variants.density_zero` (Erdős 1962, Theorem I)
* `erdos_876.variants.recip_sum_lt` (Erdős 1962, Theorem II)
* `erdos_876.variants.recip_sum_bounds` (Levine–O'Sullivan 1977 & Abbott 1987)
* `erdos_876.variants.dem_ratio` (Deshouillers–Erdős–Melfi 1999, Theorem 3)
* `erdos_876.variants.dem_polynomial` (Deshouillers–Erdős–Melfi 1999, Theorem 4)
-/

@[expose] public section

open Filter

namespace Erdos876

/-- `A` is *sum-free* in the sense of Erdős: its elements are positive and no element is a sum of
distinct smaller elements of `A`. -/
def IsSubsetSumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, 0 < a ∧ a ∉ subsetSums (A ∩ Set.Iio a)

/-- `maxRecipSum` is the supremum of $\sum_{a\in A}1/a$ over infinite sum-free sets `A`. -/
noncomputable def maxRecipSum : ℝ :=
  sSup {s : ℝ | ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
    HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s}

/-! ## Section 1: Uniform upper bound `∑_{a ∈ F} 1 / a ≤ 398 / 100 < 4` -/

private lemma strictMono_nat_add_sub {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    {i j : Fin n} (hij : i ≤ j) : f i + (j.1 - i.1) ≤ f j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  have h1 : j.1 - i.1 = d := by omega
  rw [h1]
  clear h1 hij
  induction d generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this
    omega
  | succ d ih =>
    have hj' : i.1 + d < n := by omega
    have hlt : (⟨i.1 + d, hj'⟩ : Fin n) < j := Fin.mk_lt_mk.mpr (by omega)
    have hstep : f ⟨i.1 + d, hj'⟩ + 1 ≤ f j := hf hlt
    have hprev := ih (j := ⟨i.1 + d, hj'⟩) rfl
    omega

private lemma isSubsetSumFree_subset {A B : Set ℕ} (hAB : A ⊆ B) (hB : IsSubsetSumFree B) :
    IsSubsetSumFree A := by
  intro a ha
  refine ⟨(hB a (hAB ha)).1, ?_⟩
  rintro ⟨S, hSA, hsum⟩
  exact (hB a (hAB ha)).2 ⟨S, hSA.trans (Set.inter_subset_inter_left _ hAB), hsum⟩

/-- Finite counting function `A_F(x) = |{a ∈ F : a ≤ x}|`. -/
private noncomputable def finCount (F : Finset ℕ) (x : ℝ) : ℕ :=
  (F.filter (fun m : ℕ => (m : ℝ) ≤ x)).card

/-- Disjoint-translate inequality for any finite subset-sum-free set `F`. -/
private lemma disjoint_translate_bound {F : Finset ℕ} (hF : IsSubsetSumFree (F : Set ℕ))
    {y x : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) (hk : 1 ≤ finCount F y) :
    2 * ((finCount F y : ℝ) + 1) * (finCount F x : ℝ) ≤
      2 * x + 2 * ((finCount F y : ℝ) - 1) * y +
      (finCount F y : ℝ) * ((finCount F y : ℝ) + 3) := by
  classical
  set B : Finset ℕ := F.filter (fun m : ℕ => (m : ℝ) ≤ y)
  set C : Finset ℕ := F.filter (fun m : ℕ => y < (m : ℝ) ∧ (m : ℝ) ≤ x)
  set k : ℕ := B.card
  have hk_eq : k = finCount F y := rfl
  have hk1 : 1 ≤ k := hk
  have hFx_eq : finCount F x = k + C.card := by
    have hdisj : Disjoint B C := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2
      linarith
    have hunion : F.filter (fun m : ℕ => (m : ℝ) ≤ x) = B ∪ C := by
      ext m
      simp only [B, C, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ⟨hm, hmx⟩
        by_cases hmy : (m : ℝ) ≤ y
        · exact Or.inl ⟨hm, hmy⟩
        · exact Or.inr ⟨hm, lt_of_not_ge hmy, hmx⟩
      · rintro (⟨hm, hmy⟩ | ⟨hm, _, hmx⟩)
        · exact ⟨hm, hmy.trans hyx⟩
        · exact ⟨hm, hmx⟩
    rw [finCount, hunion, Finset.card_union_of_disjoint hdisj]
  let eB : Fin k ↪o ℕ := B.orderEmbOfFin rfl
  have heB_mem : ∀ i : Fin k, eB i ∈ B := fun i => B.orderEmbOfFin_mem rfl i
  have heB_F : ∀ i : Fin k, eB i ∈ F := fun i => (Finset.mem_filter.mp (heB_mem i)).1
  have heB_le_y : ∀ i : Fin k, (eB i : ℝ) ≤ y := fun i => (Finset.mem_filter.mp (heB_mem i)).2
  have heB_pos : ∀ i : Fin k, 0 < eB i := fun i => (hF (eB i) (heB_F i)).1
  let s : ℕ → ℕ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), eB i
  have hinj : Function.Injective (fun p : {c // c ∈ C} × Fin (k + 1) => p.1.1 + s p.2.1) := by
    rintro ⟨⟨c₁, hc₁⟩, r₁⟩ ⟨⟨c₂, hc₂⟩, r₂⟩ heq
    dsimp only at heq
    have haux : ∀ (u v : ℕ) (hu : u ∈ C) (hv : v ∈ C) (p q : Fin (k + 1)),
        p < q → u + s p.1 = v + s q.1 → False := by
      intro u v hu hv p q hpq huv
      have huF : u ∈ F := (Finset.mem_filter.mp hu).1
      have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
      have hvy : y < (v : ℝ) := (Finset.mem_filter.mp hv).2.1
      set I : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => p.1 ≤ i.1 ∧ i.1 < q.1)
      have hI_nonempty : I.Nonempty := by
        refine ⟨⟨p.1, by omega⟩, ?_⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_rfl, hpq⟩
      have hsq_eq : s q.1 = s p.1 + ∑ i ∈ I, eB i := by
        have hdisjI : Disjoint (Finset.univ.filter (fun i : Fin k => i.1 < p.1)) I := by
          rw [Finset.disjoint_filter]
          intro i _ h1 h2
          omega
        have hunionI : Finset.univ.filter (fun i : Fin k => i.1 < q.1) =
            Finset.univ.filter (fun i : Fin k => i.1 < p.1) ∪ I := by
          ext i
          simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        simp only [s, hunionI, Finset.sum_union hdisjI]
      have hsumI_pos : 0 < ∑ i ∈ I, eB i := by
        obtain ⟨i₀, hi₀⟩ := hI_nonempty
        exact lt_of_lt_of_le (heB_pos i₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀)
      have hu_eq : u = v + ∑ i ∈ I, eB i := by omega
      have hvu : v < u := by omega
      set S : Finset ℕ := insert v (I.image eB)
      have hv_not_mem : v ∉ I.image eB := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        have h1 : (eB i : ℝ) ≤ y := heB_le_y i
        rw [hi] at h1
        linarith
      have hsumS : ∑ z ∈ S, z = u := by
        rw [Finset.sum_insert hv_not_mem, Finset.sum_image (fun _ _ _ _ h => eB.injective h), ← hu_eq]
      have hS_sub : (S : Set ℕ) ⊆ (F : Set ℕ) ∩ Set.Iio u := by
        intro z hz
        simp only [S, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_image, Finset.mem_coe] at hz
        rcases hz with rfl | ⟨i, _, rfl⟩
        · exact ⟨hvF, hvu⟩
        · refine ⟨heB_F i, ?_⟩
          have : (eB i : ℝ) < (v : ℝ) := lt_of_le_of_lt (heB_le_y i) hvy
          exact lt_trans (by exact_mod_cast this) hvu
      exact (hF u huF).2 ⟨S, hS_sub, hsumS.symm⟩
    rcases lt_trichotomy r₁ r₂ with hlt | heqr | hgt
    · exact (haux c₁ c₂ hc₁ hc₂ r₁ r₂ hlt heq).elim
    · subst heqr
      have hc : c₁ = c₂ := by omega
      exact Prod.ext (Subtype.ext hc) rfl
    · exact (haux c₂ c₁ hc₂ hc₁ r₂ r₁ hgt heq.symm).elim
  let idx_max : Fin k := ⟨k - 1, by omega⟩
  set a_max : ℕ := eB idx_max
  have ha_max_le_y : (a_max : ℝ) ≤ y := heB_le_y idx_max
  have hmaps : ∀ p : {c // c ∈ C} × Fin (k + 1),
      p.1.1 + s p.2.1 ∈ Finset.Icc (a_max + 1) (Nat.floor x + s k) := by
    rintro ⟨⟨c, hc⟩, r⟩
    simp only [Finset.mem_Icc]
    have hcy : y < (c : ℝ) := (Finset.mem_filter.mp hc).2.1
    have hcx : (c : ℝ) ≤ x := (Finset.mem_filter.mp hc).2.2
    have hamax_lt_c : a_max < c := by
      exact_mod_cast (lt_of_le_of_lt ha_max_le_y hcy)
    have hc_le_flx : c ≤ Nat.floor x := Nat.le_floor hcx
    have hsr_le_sk : s r.1 ≤ s k := by
      apply Finset.sum_le_sum_of_subset
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    omega
  have hcard_le : C.card * (k + 1) ≤ (Finset.Icc (a_max + 1) (Nat.floor x + s k)).card := by
    have h1 : (Finset.univ : Finset ({c // c ∈ C} × Fin (k + 1))).card ≤
        (Finset.Icc (a_max + 1) (Nat.floor x + s k)).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1.1 + s p.2.1)
        (fun p _ => hmaps p) (fun p _ q _ h => hinj h)
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using h1
  have hsk_eq : s k = s (k - 1) + a_max := by
    have hunion : Finset.univ.filter (fun i : Fin k => i.1 < k) =
        insert idx_max (Finset.univ.filter (fun i : Fin k => i.1 < k - 1)) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        idx_max]
      omega
    have hnotmem : idx_max ∉ Finset.univ.filter (fun i : Fin k => i.1 < k - 1) := by
      simp [idx_max]
    simp only [s, hunion, Finset.sum_insert hnotmem, a_max, add_comm]
  have hIcc_card : (Finset.Icc (a_max + 1) (Nat.floor x + s k)).card ≤ Nat.floor x + s (k - 1) := by
    rw [Nat.card_Icc]
    omega
  have hmain_nat : C.card * (k + 1) ≤ Nat.floor x + s (k - 1) := hcard_le.trans hIcc_card
  have hs_bound : 2 * s (k - 1) + k * (k - 1) ≤ 2 * (k - 1) * Nat.floor y := by
    have ha_max_fl : a_max ≤ Nat.floor y := Nat.le_floor ha_max_le_y
    have hpt : ∀ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1),
        eB i + ((k - 1) - i.1) ≤ Nat.floor y := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hle : i ≤ idx_max := Fin.mk_le_mk.mpr (by omega)
      have h1 := strictMono_nat_add_sub eB.strictMono hle
      exact h1.trans ha_max_fl
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const] at hsum1
    have hcard_filt : (Finset.univ.filter (fun i : Fin k => i.1 < k - 1)).card = k - 1 := by
      have hbij : (Finset.univ.filter (fun i : Fin k => i.1 < k - 1)).card =
          (Finset.range (k - 1)).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i _ j _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcard_filt, smul_eq_mul] at hsum1
    have hsum_tri : 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1), ((k - 1) - i.1) =
        k * (k - 1) := by
      have hbij2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1), ((k - 1) - i.1) =
          ∑ m ∈ Finset.range (k - 1), ((k - 1) - m) := by
        refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i _ j _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
        · intro _ _; rfl
      rw [hbij2]
      have hsum_nat : ∀ n : ℕ, 2 * ∑ m ∈ Finset.range n, (n - m) = (n + 1) * n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hshift : ∑ m ∈ Finset.range (n + 1), (n + 1 - m) =
              (n + 1) + ∑ m ∈ Finset.range n, (n - m) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
          rw [hshift, mul_add, ih]
          ring
      have hres := hsum_nat (k - 1)
      have hk_sub : k - 1 + 1 = k := by omega
      rwa [hk_sub] at hres
    have h2 : 2 * s (k - 1) + 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1),
        ((k - 1) - i.1) ≤ 2 * ((k - 1) * Nat.floor y) := by
      change 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1), eB i + _ ≤ _
      omega
    rw [hsum_tri] at h2
    linarith
  have hflx : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfly : (Nat.floor y : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hmain_r : (C.card : ℝ) * ((k : ℝ) + 1) ≤ (Nat.floor x : ℝ) + (s (k - 1) : ℝ) := by
    exact_mod_cast hmain_nat
  have hs_r : 2 * (s (k - 1) : ℝ) + (k : ℝ) * ((k : ℝ) - 1) ≤
      2 * ((k : ℝ) - 1) * (Nat.floor y : ℝ) := by
    have h0 : (2 * s (k - 1) + k * (k - 1) : ℝ) ≤ (2 * (k - 1) * Nat.floor y : ℝ) := by
      exact_mod_cast hs_bound
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; norm_num
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hk_sub] using h0
  have hFx_r : (finCount F x : ℝ) = (k : ℝ) + (C.card : ℝ) := by
    exact_mod_cast hFx_eq
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hfly_mul : 2 * ((k : ℝ) - 1) * (Nat.floor y : ℝ) ≤ 2 * ((k : ℝ) - 1) * y := by
    nlinarith
  rw [hFx_r, ← hk_eq]
  nlinarith

/-- For any finite subset-sum-free set `F` and any `x ≥ 0`, `finCount F x ≤ x / 2 + 1`. -/
private lemma finCount_le_half_add_one {F : Finset ℕ} (hF : IsSubsetSumFree (F : Set ℕ))
    {x : ℝ} (hx : 0 ≤ x) : (finCount F x : ℝ) ≤ x / 2 + 1 := by
  classical
  by_cases h0 : finCount F x = 0
  · rw [h0]; norm_num; linarith
  have hpos : 0 < finCount F x := Nat.pos_of_ne_zero h0
  set Sx : Finset ℕ := F.filter (fun m : ℕ => (m : ℝ) ≤ x)
  have hSx_ne : Sx.Nonempty := Finset.card_pos.mp hpos
  let a₁ : ℕ := Sx.min' hSx_ne
  have ha₁_mem : a₁ ∈ Sx := Finset.min'_mem Sx hSx_ne
  have ha₁_F : a₁ ∈ F := (Finset.mem_filter.mp ha₁_mem).1
  have ha₁_pos : 1 ≤ a₁ := (hF a₁ ha₁_F).1
  have ha₁_le_x : (a₁ : ℝ) ≤ x := (Finset.mem_filter.mp ha₁_mem).2
  have ha₁_count : finCount F (a₁ : ℝ) = 1 := by
    have hfilt : F.filter (fun m : ℕ => (m : ℝ) ≤ (a₁ : ℝ)) = {a₁} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hmF, hma⟩
        have hmSx : m ∈ Sx := Finset.mem_filter.mpr ⟨hmF, hma.trans ha₁_le_x⟩
        have h1 : a₁ ≤ m := Finset.min'_le Sx m hmSx
        have h2 : m ≤ a₁ := by exact_mod_cast hma
        omega
      · rintro rfl
        exact ⟨ha₁_F, le_rfl⟩
    rw [finCount, hfilt, Finset.card_singleton]
  have hdt := disjoint_translate_bound hF (y := (a₁ : ℝ)) (x := x)
    (by exact_mod_cast ha₁_pos) ha₁_le_x (by omega)
  rw [ha₁_count] at hdt
  push_cast at hdt
  linarith

/-- Non-overlapping monotone interval sum bound. -/
private lemma sum_nonoverlapping_le {N : ℕ} (a b : Fin N → ℝ) (L U : ℝ)
    (hL : ∀ i, a i < b i → L ≤ a i)
    (hU : ∀ i, a i < b i → b i ≤ U)
    (hab : ∀ i, a i ≤ b i)
    (hstep : ∀ i : Fin N, (h : i.1 + 1 < N) → b i ≤ a ⟨i.1 + 1, h⟩) :
    ∑ i : Fin N, (b i - a i) ≤ max 0 (U - L) := by
  suffices h : ∀ (n : ℕ) (hn : n ≤ N),
      (∀ i : Fin N, i.1 < n → b i = a i) ∨
      (∃ j : Fin N, j.1 < n ∧ L ≤ b j ∧ b j ≤ U ∧
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < n), (b i - a i) ≤ b j - L) by
    rcases h N le_rfl with hall | ⟨j, _, _, hjU, hsum⟩
    · have hzero : ∑ i : Fin N, (b i - a i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hall i i.2, sub_self]
      rw [hzero]
      exact le_max_left _ _
    · have hfilt : Finset.univ.filter (fun i : Fin N => i.1 < N) = Finset.univ := by
        ext i; simp
      rw [hfilt] at hsum
      exact (hsum.trans (by linarith)).trans (le_max_right _ _)
  intro n hn
  induction n with
  | zero =>
    left
    intro i hi; omega
  | succ n ih =>
    let last : Fin N := ⟨n, hn⟩
    have hsplit : Finset.univ.filter (fun i : Fin N => i.1 < n + 1) =
        insert last (Finset.univ.filter (fun i : Fin N => i.1 < n)) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        last]
      omega
    have hnotmem : last ∉ Finset.univ.filter (fun i : Fin N => i.1 < n) := by
      simp [last]
    have hmono_b : ∀ j : Fin N, j.1 < n → b j ≤ a last := by
      intro j hj
      have hstep_d : ∀ (d : ℕ) (hd : j.1 + 1 + d ≤ n), b j ≤ a ⟨j.1 + 1 + d, by omega⟩ := by
        intro d
        induction d with
        | zero =>
          intro hd
          simpa using hstep j (by omega)
        | succ d ihd =>
          intro hd
          have h1 := ihd (by omega)
          have h2 := hab ⟨j.1 + 1 + d, by omega⟩
          have h3 := hstep ⟨j.1 + 1 + d, by omega⟩ (by show j.1 + 1 + d + 1 < N; omega)
          have hfin : (⟨(⟨j.1 + 1 + d, by omega⟩ : Fin N).1 + 1, by show j.1 + 1 + d + 1 < N; omega⟩ : Fin N) =
              ⟨j.1 + 1 + (d + 1), by omega⟩ := Fin.ext (by show j.1 + 1 + d + 1 = j.1 + 1 + (d + 1); omega)
          rw [← hfin]
          exact h1.trans (h2.trans h3)
      have hres := hstep_d (n - (j.1 + 1)) (by omega)
      have hfin : (⟨j.1 + 1 + (n - (j.1 + 1)), by omega⟩ : Fin N) = last :=
        Fin.ext (by show j.1 + 1 + (n - (j.1 + 1)) = n; omega)
      rwa [hfin] at hres
    rcases ih (by omega) with hall | ⟨j, hjn, hjL, hjU, hsum⟩
    · by_cases hlt : a last < b last
      · right
        refine ⟨last, by dsimp [last]; omega, (hL last hlt).trans hlt.le, hU last hlt, ?_⟩
        rw [hsplit, Finset.sum_insert hnotmem]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < n), (b i - a i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hall i hi, sub_self]
        rw [hz, add_zero]
        have := hL last hlt
        linarith
      · left
        have heq : b last = a last := le_antisymm (le_of_not_gt hlt) (hab last)
        intro i hi
        by_cases hin : i.1 < n
        · exact hall i hin
        · have : i = last := Fin.ext (by dsimp [last]; omega)
          rwa [this]
    · by_cases hlt : a last < b last
      · right
        refine ⟨last, by dsimp [last]; omega, (hL last hlt).trans hlt.le, hU last hlt, ?_⟩
        rw [hsplit, Finset.sum_insert hnotmem]
        have hbj_le : b j ≤ a last := hmono_b j hjn
        linarith
      · right
        have heq : b last = a last := le_antisymm (le_of_not_gt hlt) (hab last)
        refine ⟨j, by omega, hjL, hjU, ?_⟩
        rw [hsplit, Finset.sum_insert hnotmem, heq, sub_self, zero_add]
        exact hsum

/-- Elementary 1D antiderivative of `Real.log` on any positive interval `[a, b]`. -/
private lemma integral_log_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, Real.log x = (b * Real.log b - b) - (a * Real.log a - a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x * Real.log x - x) ?_ ?_
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hxpos.ne')
    have h2 : HasDerivAt (fun t : ℝ => t * Real.log t - t) (1 * Real.log x + x * x⁻¹ - 1) x :=
      h1.sub (hasDerivAt_id x)
    have hsimp : 1 * Real.log x + x * x⁻¹ - 1 = Real.log x := by
      rw [one_mul, mul_inv_cancel₀ hxpos.ne', add_sub_cancel_right]
    rwa [hsimp] at h2
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact Real.continuousOn_log.mono (fun x hx => (lt_of_lt_of_le ha hx.1).ne')

/-- Integral of a single piecewise-log step function on `[ε, 1]`. -/
private lemma integral_step_middle {ε p q : ℝ} (hε : 0 < ε) (hεp : ε ≤ p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) :
    ∫ t in ε..1, max 0 (min (Real.log (q / p)) (Real.log (q / t))) =
      q - p - ε * Real.log (q / p) := by
  have hp : 0 < p := lt_of_lt_of_le hε hεp
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  set f : ℝ → ℝ := fun t => max 0 (min (Real.log (q / p)) (Real.log (q / t)))
  have hcont : ContinuousOn f (Set.Icc ε 1) := by
    refine ContinuousOn.sup continuousOn_const (ContinuousOn.inf continuousOn_const ?_)
    refine Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
      (fun t ht => (lt_of_lt_of_le hε ht.1).ne')) ?_
    intro t ht
    exact (div_pos hq (lt_of_lt_of_le hε ht.1)).ne'
  have hint_εp : IntervalIntegrable f MeasureTheory.volume ε p :=
    (hcont.mono (by rw [Set.uIcc_of_le hεp]; exact Set.Icc_subset_Icc le_rfl (hpq.trans hq1))).intervalIntegrable
  have hint_pq : IntervalIntegrable f MeasureTheory.volume p q :=
    (hcont.mono (by rw [Set.uIcc_of_le hpq]; exact Set.Icc_subset_Icc hεp hq1)).intervalIntegrable
  have hint_q1 : IntervalIntegrable f MeasureTheory.volume q 1 :=
    (hcont.mono (by rw [Set.uIcc_of_le hq1]; exact Set.Icc_subset_Icc (hεp.trans hpq) le_rfl)).intervalIntegrable
  have hsplit1 : ∫ t in ε..1, f t = (∫ t in ε..p, f t) + ∫ t in p..1, f t :=
    (intervalIntegral.integral_add_adjacent_intervals hint_εp (hint_pq.trans hint_q1)).symm
  have hsplit2 : ∫ t in p..1, f t = (∫ t in p..q, f t) + ∫ t in q..1, f t :=
    (intervalIntegral.integral_add_adjacent_intervals hint_pq hint_q1).symm
  rw [hsplit1, hsplit2]
  have hI1 : ∫ t in ε..p, f t = (p - ε) * Real.log (q / p) := by
    have heq : Set.EqOn f (fun _ => Real.log (q / p)) (Set.uIcc ε p) := by
      intro t ht
      rw [Set.uIcc_of_le hεp] at ht
      have htpos : 0 < t := lt_of_lt_of_le hε ht.1
      have h1 : q / p ≤ q / t := div_le_div_of_nonneg_left hq.le htpos ht.2
      have h2 : Real.log (q / p) ≤ Real.log (q / t) := Real.log_le_log (div_pos hq hp) h1
      have h3 : 0 ≤ Real.log (q / p) := Real.log_nonneg ((one_le_div hp).mpr hpq)
      show max 0 (min (Real.log (q / p)) (Real.log (q / t))) = Real.log (q / p)
      rw [min_eq_left h2, max_eq_right h3]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
  have hI2 : ∫ t in p..q, f t = q - p - p * Real.log (q / p) := by
    have heq : Set.EqOn f (fun t => Real.log q - Real.log t) (Set.uIcc p q) := by
      intro t ht
      rw [Set.uIcc_of_le hpq] at ht
      have htpos : 0 < t := lt_of_lt_of_le hp ht.1
      have h1 : q / t ≤ q / p := div_le_div_of_nonneg_left hq.le hp ht.1
      have h2 : Real.log (q / t) ≤ Real.log (q / p) := Real.log_le_log (div_pos hq htpos) h1
      have h3 : 0 ≤ Real.log (q / t) := Real.log_nonneg ((one_le_div htpos).mpr ht.2)
      show max 0 (min (Real.log (q / p)) (Real.log (q / t))) = Real.log q - Real.log t
      rw [min_eq_right h2, max_eq_right h3, Real.log_div hq.ne' htpos.ne']
    rw [intervalIntegral.integral_congr heq]
    have hsub : ∫ t in p..q, (Real.log q - Real.log t) =
        (∫ _ in p..q, Real.log q) - ∫ t in p..q, Real.log t :=
      intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_log (by
          rw [Set.uIcc_of_le hpq]; rintro ⟨h0, _⟩; linarith))
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul, integral_log_pos hp hpq,
      Real.log_div hq.ne' hp.ne']
    ring
  have hI3 : ∫ t in q..1, f t = 0 := by
    have heq : Set.EqOn f (fun _ => 0) (Set.uIcc q 1) := by
      intro t ht
      rw [Set.uIcc_of_le hq1] at ht
      have htpos : 0 < t := lt_of_lt_of_le hq ht.1
      have h1 : Real.log (q / t) ≤ 0 := Real.log_nonpos (div_pos hq htpos).le ((div_le_one htpos).mpr ht.1)
      have h2 : min (Real.log (q / p)) (Real.log (q / t)) ≤ 0 := (min_le_right _ _).trans h1
      show max 0 (min (Real.log (q / p)) (Real.log (q / t))) = 0
      rw [max_eq_left h2]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  rw [hI1, hI2, hI3]
  ring

/-- Integral of the last piecewise-log step function on `[ε, 1]`. -/
private lemma integral_step_last {ε q : ℝ} (hε : 0 < ε) (hεq : ε ≤ q) (hq1 : q ≤ 1) :
    ∫ t in ε..1, max 0 (Real.log (q / t)) = q - ε - ε * Real.log (q / ε) := by
  have hq : 0 < q := lt_of_lt_of_le hε hεq
  set f : ℝ → ℝ := fun t => max 0 (Real.log (q / t))
  have hcont : ContinuousOn f (Set.Icc ε 1) := by
    refine ContinuousOn.sup continuousOn_const ?_
    refine Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
      (fun t ht => (lt_of_lt_of_le hε ht.1).ne')) ?_
    intro t ht
    exact (div_pos hq (lt_of_lt_of_le hε ht.1)).ne'
  have hint_εq : IntervalIntegrable f MeasureTheory.volume ε q :=
    (hcont.mono (by rw [Set.uIcc_of_le hεq]; exact Set.Icc_subset_Icc le_rfl hq1)).intervalIntegrable
  have hint_q1 : IntervalIntegrable f MeasureTheory.volume q 1 :=
    (hcont.mono (by rw [Set.uIcc_of_le hq1]; exact Set.Icc_subset_Icc hεq le_rfl)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_εq hint_q1]
  have hI1 : ∫ t in ε..q, f t = q - ε - ε * Real.log (q / ε) := by
    have heq : Set.EqOn f (fun t => Real.log q - Real.log t) (Set.uIcc ε q) := by
      intro t ht
      rw [Set.uIcc_of_le hεq] at ht
      have htpos : 0 < t := lt_of_lt_of_le hε ht.1
      have h1 : 0 ≤ Real.log (q / t) := Real.log_nonneg ((one_le_div htpos).mpr ht.2)
      show max 0 (Real.log (q / t)) = Real.log q - Real.log t
      rw [max_eq_right h1, Real.log_div hq.ne' htpos.ne']
    rw [intervalIntegral.integral_congr heq]
    have hsub : ∫ t in ε..q, (Real.log q - Real.log t) =
        (∫ _ in ε..q, Real.log q) - ∫ t in ε..q, Real.log t :=
      intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_log (by
          rw [Set.uIcc_of_le hεq]; rintro ⟨h0, _⟩; linarith))
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul, integral_log_pos hε hεq,
      Real.log_div hq.ne' hε.ne']
    ring
  have hI2 : ∫ t in q..1, f t = 0 := by
    have heq : Set.EqOn f (fun _ => 0) (Set.uIcc q 1) := by
      intro t ht
      rw [Set.uIcc_of_le hq1] at ht
      have htpos : 0 < t := lt_of_lt_of_le hq ht.1
      have h1 : Real.log (q / t) ≤ 0 := Real.log_nonpos (div_pos hq htpos).le ((div_le_one htpos).mpr ht.1)
      show max 0 (Real.log (q / t)) = 0
      rw [max_eq_left h1]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  rw [hI1, hI2, add_zero]

/-- Key algebraic lemma for the layer-cake bound on `(0, 9/16]`. -/
private lemma layer_cake_quad_bound {t s k : ℝ} (ht0 : 0 < t) (htc : t ≤ 9 / 16)
    (hts : t ≤ s) (hsk : s * ((2 - t) / t ^ 2) ≤ k)
    (hshi : s ≤ 1 / 2 + t ^ 2 / (2 - t)) :
    (1 + s / 2 - 1 / (k + 1)) / (t - 1 / (k + 1)) ≤ 2 / t := by
  set E : ℝ := (2 - t) / t ^ 2
  have h2t : 0 < 2 - t := by linarith
  have hE : 0 < E := div_pos h2t (sq_pos_of_pos ht0)
  have htE : t * E = (2 - t) / t := by
    simp only [E]; field_simp
  have hk_ge_tE : (2 - t) / t ≤ k := by
    have : t * E ≤ s * E := mul_le_mul_of_nonneg_right hts hE.le
    linarith
  have hk1_ge : 2 / t ≤ k + 1 := by
    have : (2 - t) / t + 1 = 2 / t := by field_simp; ring
    linarith
  have hk1_pos : 0 < k + 1 := lt_of_lt_of_le (div_pos two_pos ht0) hk1_ge
  have hden_pos : 0 < t - 1 / (k + 1) := by
    have : 1 / (k + 1) ≤ t / 2 := by
      rw [div_le_div_iff₀ hk1_pos two_pos]
      have hmul : 2 ≤ t * (k + 1) := by
        have := (div_le_iff₀ ht0).mp hk1_ge
        linarith
      linarith
    linarith
  rw [div_le_div_iff₀ hden_pos ht0]
  have hs1 : s ≤ 1 := by
    have : t ^ 2 / (2 - t) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2t two_pos]
      nlinarith
    linarith
  have h1s_pos : 0 < 1 - s / 2 := by linarith
  have hQ : (2 - t) / t ≤ (1 - s / 2) * (s * E + 1) := by
    set s_hi : ℝ := 1 / 2 + t ^ 2 / (2 - t)
    have hQ_hi : 0 ≤ (1 - s_hi / 2) * (s_hi * E + 1) - (2 - t) / t := by
      have hpoly : 0 ≤ (3 - 8 * t) * (2 - t) ^ 2 + 10 * t ^ 2 * (2 - t) - 8 * t ^ 4 := by
        have h1 : (3 - 8 * t) * (2 - t) ^ 2 + 10 * t ^ 2 * (2 - t) - 8 * t ^ 4 =
            (12 - 44 * t + 41 * t ^ 2) + t ^ 2 * (14 - 18 * t - 8 * t ^ 2) := by ring
        rw [h1]
        have h2 : 0 ≤ 12 - 44 * t + 41 * t ^ 2 := by
          nlinarith [sq_nonneg (t - 22 / 41)]
        have h3 : 0 ≤ 14 - 18 * t - 8 * t ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      have hEq : (1 - s_hi / 2) * (s_hi * E + 1) - (2 - t) / t =
          ((3 - 8 * t) * (2 - t) ^ 2 + 10 * t ^ 2 * (2 - t) - 8 * t ^ 4) /
          (8 * t ^ 2 * (2 - t)) := by
        simp only [s_hi, E]
        field_simp
        ring
      rw [hEq]
      exact div_nonneg hpoly (by positivity)
    have hQt : (1 - t / 2) * (t * E + 1) - (2 - t) / t = 0 := by
      rw [htE]; field_simp; ring
    by_cases hts_hi : s_hi = t
    · have : s = t := le_antisymm (by linarith) hts
      rw [this]; linarith
    · have ht_lt_shi : t < s_hi := lt_of_le_of_ne (hts.trans hshi) (Ne.symm hts_hi)
      have hconc : (s_hi - t) * ((1 - s / 2) * (s * E + 1) - (2 - t) / t) =
          (s - t) * ((1 - s_hi / 2) * (s_hi * E + 1) - (2 - t) / t) +
          (s_hi - s) * ((1 - t / 2) * (t * E + 1) - (2 - t) / t) +
          (E / 2) * (s_hi - t) * (s - t) * (s_hi - s) := by ring
      have hpos_prod : 0 ≤ (s_hi - t) * ((1 - s / 2) * (s * E + 1) - (2 - t) / t) := by
        rw [hconc, hQt, mul_zero, add_zero]
        have h1 : 0 ≤ (s - t) * ((1 - s_hi / 2) * (s_hi * E + 1) - (2 - t) / t) :=
          mul_nonneg (by linarith) hQ_hi
        have h2 : 0 ≤ (E / 2) * (s_hi - t) * (s - t) * (s_hi - s) := by
          have : 0 ≤ s - t := by linarith
          have : 0 ≤ s_hi - s := by linarith
          have : 0 ≤ s_hi - t := by linarith
          positivity
        linarith
      have hQ_nonneg : 0 ≤ (1 - s / 2) * (s * E + 1) - (2 - t) / t :=
        nonneg_of_mul_nonneg_right hpos_prod (by linarith)
      linarith
  have hQ_k : (2 - t) / t ≤ (1 - s / 2) * (k + 1) :=
    hQ.trans (mul_le_mul_of_nonneg_left (by linarith) h1s_pos.le)
  have hQ_mul : 2 - t ≤ t * (1 - s / 2) * (k + 1) := by
    have := (div_le_iff₀ ht0).mp hQ_k
    linarith
  have hdiv : (2 - t) / (k + 1) ≤ t * (1 - s / 2) := (div_le_iff₀ hk1_pos).mpr hQ_mul
  have hkey : (2 - t) * (1 / (k + 1)) ≤ t * (1 - s / 2) := by
    rwa [mul_one_div]
  linarith

/-- Helper definitions for the layer-cake step intervals of a finite set `F`. -/
private noncomputable def lcAlpha (F : Finset ℕ) (i : Fin F.card) : ℝ :=
  Real.log ((F.orderEmbOfFin rfl i : ℕ) : ℝ)

private noncomputable def lcBeta (F : Finset ℕ) (i : Fin F.card) (t : ℝ) : ℝ :=
  if h : i.1 + 1 < F.card then
    min (Real.log ((F.orderEmbOfFin rfl ⟨i.1 + 1, h⟩ : ℕ) : ℝ))
        (Real.log (((i.1 + 1 : ℕ) : ℝ) / t))
  else
    Real.log (((i.1 + 1 : ℕ) : ℝ) / t)

private noncomputable def lcLen (F : Finset ℕ) (i : Fin F.card) (t : ℝ) : ℝ :=
  max 0 (lcBeta F i t - lcAlpha F i)

private lemma lc_count_on_I {F : Finset ℕ} (hF : IsSubsetSumFree (F : Set ℕ))
    (i : Fin F.card) {t u : ℝ} (ht : 0 < t) (hαu : lcAlpha F i ≤ u) (huβ : u < lcBeta F i t) :
    finCount F (Real.exp u) = i.1 + 1 ∧ t < ((i.1 + 1 : ℕ) : ℝ) / Real.exp u := by
  classical
  let e : Fin F.card ↪o ℕ := F.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin F.card, e j ∈ F := fun j => F.orderEmbOfFin_mem rfl j
  have he_pos : ∀ j : Fin F.card, 0 < e j := fun j => (hF (e j) (he_mem j)).1
  have he_i_pos : (0 : ℝ) < (e i : ℝ) := by exact_mod_cast he_pos i
  have h1 : (e i : ℝ) ≤ Real.exp u := by
    have hαu' : Real.log (e i : ℝ) ≤ u := hαu
    have := Real.exp_le_exp.mpr hαu'
    rwa [Real.exp_log he_i_pos] at this
  have hu_lt_log : u < Real.log (((i.1 + 1 : ℕ) : ℝ) / t) := by
    simp only [lcBeta] at huβ
    split_ifs at huβ with h
    · exact lt_of_lt_of_le huβ (min_le_right _ _)
    · exact huβ
  have hht : t < ((i.1 + 1 : ℕ) : ℝ) / Real.exp u := by
    have hexp := Real.exp_lt_exp.mpr hu_lt_log
    rw [Real.exp_log (div_pos (by positivity) ht)] at hexp
    rw [lt_div_iff₀ (Real.exp_pos u)]
    have := (lt_div_iff₀ ht).mp hexp
    linarith
  have hfilt : F.filter (fun m : ℕ => (m : ℝ) ≤ Real.exp u) =
      (Finset.univ.filter (fun j : Fin F.card => j.1 ≤ i.1)).image e := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hmF, hmexp⟩
      set j : Fin F.card := (F.orderIsoOfFin rfl).symm ⟨m, hmF⟩
      have hjm : e j = m := by
        change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨m, hmF⟩) : ℕ) = m
        rw [OrderIso.apply_symm_apply]
      refine ⟨j, ?_, hjm⟩
      by_contra hgt
      push Not at hgt
      have hj_lt : j.1 < F.card := j.2
      have hi1 : i.1 + 1 < F.card := by omega
      have hj_ge : e ⟨i.1 + 1, hi1⟩ ≤ e j := e.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
      have hu_lt_next : u < Real.log (e ⟨i.1 + 1, hi1⟩ : ℝ) := by
        simp only [lcBeta, dite_eq_left hi1] at huβ
        exact lt_of_lt_of_le huβ (min_le_left _ _)
      have hexp_lt : Real.exp u < (e ⟨i.1 + 1, hi1⟩ : ℝ) := by
        have := Real.exp_lt_exp.mpr hu_lt_next
        rwa [Real.exp_log (by exact_mod_cast he_pos ⟨i.1 + 1, hi1⟩)] at this
      have hj_ge_r : (e ⟨i.1 + 1, hi1⟩ : ℝ) ≤ (m : ℝ) := by
        rw [← hjm]; exact_mod_cast hj_ge
      linarith
    · rintro ⟨j, hji, rfl⟩
      refine ⟨he_mem j, ?_⟩
      have hje : (e j : ℝ) ≤ (e i : ℝ) := by exact_mod_cast e.monotone (Fin.mk_le_mk.mpr hji)
      exact hje.trans h1
  have hcard : finCount F (Real.exp u) = i.1 + 1 := by
    rw [finCount, hfilt, Finset.card_image_of_injective _ e.injective]
    have hbij : (Finset.univ.filter (fun j : Fin F.card => j.1 ≤ i.1)).card =
        (Finset.range (i.1 + 1)).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro _ _ _ _ h; exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show m ≤ i.1; omega
    rw [hbij, Finset.card_range]
  exact ⟨hcard, hht⟩

private lemma lc_step_b {F : Finset ℕ} (hF : IsSubsetSumFree (F : Set ℕ)) (t : ℝ)
    (i : Fin F.card) (h : i.1 + 1 < F.card) :
    max (lcAlpha F i) (lcBeta F i t) ≤ lcAlpha F ⟨i.1 + 1, h⟩ := by
  let e : Fin F.card ↪o ℕ := F.orderEmbOfFin rfl
  have he_pos : ∀ j : Fin F.card, 0 < e j := fun j => (hF (e j) (F.orderEmbOfFin_mem rfl j)).1
  rw [max_le_iff]
  refine ⟨Real.log_le_log (by exact_mod_cast he_pos i)
    (by exact_mod_cast (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))).le), ?_⟩
  simp only [lcBeta, lcAlpha, dite_eq_left h]
  exact min_le_left _ _

private lemma lc_pt_hi {F : Finset ℕ} (hF : IsSubsetSumFree (F : Set ℕ))
    {t : ℝ} (ht_half : 1 / 2 < t) (ht1 : t ≤ 1) :
    ∑ i : Fin F.card, lcLen F i t ≤ -Real.log (t - 1 / 2) := by
  have ht0 : 0 < t := by linarith
  have htm : 0 < t - 1 / 2 := by linarith
  set b : Fin F.card → ℝ := fun i => max (lcAlpha F i) (lcBeta F i t)
  have hℓ_eq : ∀ i, lcLen F i t = b i - lcAlpha F i := by
    intro i
    simp only [lcLen, b]
    by_cases h : lcAlpha F i ≤ lcBeta F i t
    · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    · push Not at h
      rw [max_eq_left h.le, max_eq_left (sub_nonpos.mpr h.le), sub_self]
  simp_rw [hℓ_eq]
  have hL : ∀ i : Fin F.card, lcAlpha F i < b i → 0 ≤ lcAlpha F i := by
    intro i _
    have hpos : 1 ≤ F.orderEmbOfFin rfl i := (hF _ (F.orderEmbOfFin_mem rfl i)).1
    exact Real.log_nonneg (by exact_mod_cast hpos)
  have hU : ∀ i : Fin F.card, lcAlpha F i < b i → b i ≤ -Real.log (t - 1 / 2) := by
    intro i hi
    have hiβ : lcAlpha F i < lcBeta F i t := by
      by_contra hle; push Not at hle
      have : b i = lcAlpha F i := max_eq_left hle
      linarith
    have hbi : b i = lcBeta F i t := max_eq_right hiβ.le
    rw [hbi]
    by_contra hgt; push Not at hgt
    set m : ℝ := max (lcAlpha F i) (-Real.log (t - 1 / 2)) with hm_def
    have hm_lt : m < lcBeta F i t := max_lt hiβ hgt
    set u : ℝ := (m + lcBeta F i t) / 2 with hu_def
    have hu1 : lcAlpha F i ≤ u := le_trans (le_max_left (lcAlpha F i) (-Real.log (t - 1 / 2))) (by linarith)
    have hu2 : u < lcBeta F i t := by linarith
    have hu3 : -Real.log (t - 1 / 2) < u := lt_of_le_of_lt (le_max_right (lcAlpha F i) (-Real.log (t - 1 / 2))) (by linarith)
    obtain ⟨hcnt, hht⟩ := lc_count_on_I hF i ht0 hu1 hu2
    have hle := finCount_le_half_add_one hF (Real.exp_pos u).le
    rw [hcnt] at hle
    have hdiv : ((i.1 + 1 : ℕ) : ℝ) / Real.exp u ≤ 1 / 2 + 1 / Real.exp u := by
      rw [div_le_iff₀ (Real.exp_pos u)]
      have : (1 / 2 + 1 / Real.exp u) * Real.exp u = Real.exp u / 2 + 1 := by field_simp
      linarith
    have hexp_inv : 1 / Real.exp u < t - 1 / 2 := by
      have h1 : Real.exp (-Real.log (t - 1 / 2)) < Real.exp u := Real.exp_lt_exp.mpr hu3
      rw [Real.exp_neg, Real.exp_log htm] at h1
      rw [div_lt_iff₀ (Real.exp_pos u)]
      have h2 := (inv_lt_iff_one_lt_mul₀ htm).mp h1
      linarith
    linarith
  have hsum := sum_nonoverlapping_le (lcAlpha F) b 0 (-Real.log (t - 1 / 2))
    hL hU (fun i => le_max_left _ _) (fun i h => lc_step_b hF t i h)
  have hnn : 0 ≤ -Real.log (t - 1 / 2) := by
    have : Real.log (t - 1 / 2) ≤ 0 := Real.log_nonpos htm.le (by linarith)
    linarith
  rw [sub_zero, max_eq_right hnn] at hsum
  exact hsum

private lemma lc_pt_lo {F : Finset ℕ} (hF : IsSubsetSumFree (F : Set ℕ))
    {t : ℝ} (ht0 : 0 < t) (ht9 : t ≤ 9 / 16) :
    ∑ i : Fin F.card, lcLen F i t ≤ 2 * Real.log 2 - t / 2 - 3 * Real.log t := by
  classical
  have h2t : 0 < 2 - t := by linarith
  set E : ℝ := (2 - t) / t ^ 2
  have hE1 : 1 < E := by
    simp only [E, one_lt_div (sq_pos_of_pos ht0)]
    nlinarith
  have hEpos : 0 < E := lt_trans zero_lt_one hE1
  set r : ℝ := Real.log E
  have hr0 : 0 < r := Real.log_pos hE1
  set b : Fin F.card → ℝ := fun i => max (lcAlpha F i) (lcBeta F i t)
  have hℓ_eq : ∀ i, lcLen F i t =
      (min (b i) r - min (lcAlpha F i) r) + (max (b i) r - max (lcAlpha F i) r) := by
    intro i
    have hℓi : lcLen F i t = b i - lcAlpha F i := by
      simp only [lcLen, b]
      by_cases h : lcAlpha F i ≤ lcBeta F i t
      · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
      · push Not at h
        rw [max_eq_left h.le, max_eq_left (sub_nonpos.mpr h.le), sub_self]
    rw [hℓi]
    linarith [min_add_max (b i) r, min_add_max (lcAlpha F i) r]
  simp_rw [hℓ_eq]
  rw [Finset.sum_add_distrib]
  have hleft : ∑ i : Fin F.card, (min (b i) r - min (lcAlpha F i) r) ≤ r := by
    have hsum := sum_nonoverlapping_le (fun i => min (lcAlpha F i) r) (fun i => min (b i) r) 0 r
      (fun i _ => le_min (Real.log_nonneg (by exact_mod_cast (hF _ (F.orderEmbOfFin_mem rfl i)).1)) hr0.le)
      (fun i _ => min_le_right _ _)
      (fun i => min_le_min_right r (le_max_left _ _))
      (fun i h => min_le_min_right r (lc_step_b hF t i h))
    rw [sub_zero, max_eq_right hr0.le] at hsum
    exact hsum
  have hright : ∑ i : Fin F.card, (max (b i) r - max (lcAlpha F i) r) ≤ Real.log (2 / t) := by
    have hlog2t_nn : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by rw [one_le_div ht0]; linarith)
    by_cases hact : ∃ i : Fin F.card, max (lcAlpha F i) r < max (b i) r
    · set S_act : Finset (Fin F.card) := Finset.univ.filter (fun i => max (lcAlpha F i) r < max (b i) r)
      have hS_ne : S_act.Nonempty := by
        obtain ⟨i, hi⟩ := hact
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let i₀ : Fin F.card := S_act.min' hS_ne
      have hi₀_lt : max (lcAlpha F i₀) r < max (b i₀) r :=
        (Finset.mem_filter.mp (Finset.min'_mem S_act hS_ne)).2
      set v : ℝ := max (lcAlpha F i₀) r
      have hv_ge_r : r ≤ v := le_max_right _ _
      have hv_ge_α : lcAlpha F i₀ ≤ v := le_max_left _ _
      have hv_lt_β : v < lcBeta F i₀ t := by
        by_contra hle; push Not at hle
        have h1 : b i₀ ≤ v := max_le hv_ge_α hle
        have h2 : max (b i₀) r ≤ v := max_le h1 hv_ge_r
        linarith
      obtain ⟨hcnt_v, hs_gt_t⟩ := lc_count_on_I hF i₀ ht0 hv_ge_α hv_lt_β
      set k : ℝ := ((i₀.1 + 1 : ℕ) : ℝ)
      set y : ℝ := Real.exp v
      set s : ℝ := k / y
      have hy_pos : 0 < y := Real.exp_pos v
      have hy_ge_E : E ≤ y := by
        have := Real.exp_le_exp.mpr hv_ge_r
        rwa [Real.exp_log hEpos] at this
      have hy_ge_1 : 1 ≤ y := le_trans hE1.le hy_ge_E
      have hk_ge_1 : (1 : ℝ) ≤ k := by
        simp only [k]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le i₀.1)
      have hsk : s * E ≤ k := by
        have h1 : s * E ≤ s * y := mul_le_mul_of_nonneg_left hy_ge_E (div_nonneg (by positivity) hy_pos.le)
        have h2 : s * y = k := div_mul_cancel₀ k hy_pos.ne'
        linarith
      have hshi : s ≤ 1 / 2 + t ^ 2 / (2 - t) := by
        have h1 := finCount_le_half_add_one hF hy_pos.le
        rw [hcnt_v] at h1
        have h2 : s ≤ 1 / 2 + 1 / y := by
          simp only [s]
          rw [div_le_iff₀ hy_pos]
          have : (1 / 2 + 1 / y) * y = y / 2 + 1 := by field_simp
          linarith
        have h3 : 1 / y ≤ 1 / E := one_div_le_one_div_of_le hEpos hy_ge_E
        have h4 : 1 / E = t ^ 2 / (2 - t) := by simp only [E]; field_simp
        linarith
      have hquad := layer_cake_quad_bound ht0 ht9 hs_gt_t.le hsk hshi
      have hL' : ∀ i : Fin F.card, max (lcAlpha F i) r < max (b i) r → v ≤ max (lcAlpha F i) r := by
        intro i hi
        have hi₀_le : i₀ ≤ i := Finset.min'_le S_act i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have hα_le : lcAlpha F i₀ ≤ lcAlpha F i :=
          Real.log_le_log (by exact_mod_cast (hF _ (F.orderEmbOfFin_mem rfl i₀)).1)
            (by exact_mod_cast (F.orderEmbOfFin rfl).monotone hi₀_le)
        exact max_le_max_right r hα_le
      have hU' : ∀ i : Fin F.card, max (lcAlpha F i) r < max (b i) r →
          max (b i) r ≤ v + Real.log (2 / t) := by
        intro i hi
        have hv_le_αi : v ≤ max (lcAlpha F i) r := hL' i hi
        have hbi_gt_r : r < b i := by
          by_contra hle; push Not at hle
          rw [max_eq_right hle] at hi
          exact not_lt_of_ge (le_max_right (lcAlpha F i) r) hi
        have hbi_eq : max (b i) r = b i := max_eq_left hbi_gt_r.le
        have hαi_lt_βi : lcAlpha F i < lcBeta F i t := by
          by_contra hle; push Not at hle
          have : b i = lcAlpha F i := max_eq_left hle
          rw [this] at hi
          exact lt_irrefl _ hi
        have hbi_β : b i = lcBeta F i t := max_eq_right hαi_lt_βi.le
        rw [hbi_eq, hbi_β]
        by_contra hgt; push Not at hgt
        set m : ℝ := max (max (lcAlpha F i) r) (v + Real.log (2 / t)) with hm_def
        have hm_lt : m < lcBeta F i t := by
          rw [max_lt_iff]
          exact ⟨by rwa [← hbi_β, ← hbi_eq], hgt⟩
        set u : ℝ := (m + lcBeta F i t) / 2 with hu_def
        have hu_ge_α : lcAlpha F i ≤ u :=
          (le_max_left (lcAlpha F i) r).trans
            ((le_max_left (max (lcAlpha F i) r) (v + Real.log (2 / t))).trans (by linarith))
        have hu_lt_β : u < lcBeta F i t := by linarith
        have hu_gt_v : v + Real.log (2 / t) < u :=
          lt_of_le_of_lt (le_max_right (max (lcAlpha F i) r) (v + Real.log (2 / t))) (by linarith)
        have hv_le_u : v ≤ u := by linarith
        obtain ⟨hcnt_u, hht_u⟩ := lc_count_on_I hF i ht0 hu_ge_α hu_lt_β
        have hdt := disjoint_translate_bound hF hy_ge_1 (Real.exp_le_exp.mpr hv_le_u)
          (by rw [hcnt_v]; omega)
        rw [hcnt_v, hcnt_u] at hdt
        set x : ℝ := Real.exp u
        have hx_pos : 0 < x := Real.exp_pos u
        have hk1_pos : 0 < k + 1 := by linarith
        have hs_le_1 : s ≤ 1 := by
          have : t ^ 2 / (2 - t) ≤ 1 / 2 := by rw [div_le_div_iff₀ h2t two_pos]; nlinarith
          linarith
        have hhu_le : ((i.1 + 1 : ℕ) : ℝ) / x ≤
            1 / (k + 1) + (1 + s / 2 - 1 / (k + 1)) * (y / x) := by
          rw [div_le_iff₀ hx_pos]
          have hmul : (1 / (k + 1) + (1 + s / 2 - 1 / (k + 1)) * (y / x)) * x =
              x / (k + 1) + (1 + s / 2 - 1 / (k + 1)) * y := by field_simp
          rw [hmul]
          have hdt' : ((i.1 + 1 : ℕ) : ℝ) ≤
              (2 * x + 2 * (k - 1) * y + k * (k + 3)) / (2 * (k + 1)) := by
            rw [le_div_iff₀ (by positivity)]
            linarith [hdt]
          refine hdt'.trans ?_
          have hdiff : x / (k + 1) + (1 + s / 2 - 1 / (k + 1)) * y -
              (2 * x + 2 * (k - 1) * y + k * (k + 3)) / (2 * (k + 1)) =
              (1 - s) * y / (k + 1) := by
            have hsy : k = s * y := (div_mul_cancel₀ k hy_pos.ne').symm
            field_simp
            rw [hsy]
            ring
          have hnn : 0 ≤ (1 - s) * y / (k + 1) := by
            have : 0 ≤ 1 - s := by linarith
            positivity
          linarith
        have hk1_ge : 2 / t ≤ k + 1 := by
          have h1 : t * E = (2 - t) / t := by simp only [E]; field_simp
          have h2 : t * E ≤ s * E := mul_le_mul_of_nonneg_right hs_gt_t.le hEpos.le
          have h3 : (2 - t) / t + 1 = 2 / t := by field_simp; ring
          linarith
        have hden_pos : 0 < t - 1 / (k + 1) := by
          have h1 : 1 / (k + 1) ≤ t / 2 := by
            rw [div_le_div_iff₀ hk1_pos two_pos]
            have h2 := (div_le_iff₀ ht0).mp hk1_ge
            linarith
          linarith
        have hnum_nn : 0 ≤ 1 + s / 2 - 1 / (k + 1) := by
          have : 1 / (k + 1) ≤ 1 := by rw [div_le_one hk1_pos]; linarith
          linarith
        have hyx_lt : y / x < t / 2 := by
          have h1 : Real.exp (v + Real.log (2 / t)) < x := Real.exp_lt_exp.mpr hu_gt_v
          rw [Real.exp_add, Real.exp_log (div_pos two_pos ht0)] at h1
          rw [div_lt_iff₀ hx_pos]
          have : y * (2 / t) * (t / 2) = y := by field_simp
          nlinarith
        have hprod : (1 + s / 2 - 1 / (k + 1)) * (y / x) ≤ t - 1 / (k + 1) := by
          have h1 := (div_le_iff₀ hden_pos).mp hquad
          have h2 : (1 + s / 2 - 1 / (k + 1)) * (y / x) ≤ (1 + s / 2 - 1 / (k + 1)) * (t / 2) :=
            mul_le_mul_of_nonneg_left hyx_lt.le hnum_nn
          have h3 : (2 / t) * (t - 1 / (k + 1)) * (t / 2) = t - 1 / (k + 1) := by field_simp
          have h4 : (1 + s / 2 - 1 / (k + 1)) * (t / 2) ≤ (2 / t) * (t - 1 / (k + 1)) * (t / 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith
        linarith
      have hsum := sum_nonoverlapping_le (fun i => max (lcAlpha F i) r) (fun i => max (b i) r)
        v (v + Real.log (2 / t)) hL' hU' (fun i => max_le_max_right r (le_max_left _ _))
        (fun i h => max_le_max_right r (lc_step_b hF t i h))
      rw [add_sub_cancel_left, max_eq_right hlog2t_nn] at hsum
      exact hsum
    · push Not at hact
      have hz : ∑ i : Fin F.card, (max (b i) r - max (lcAlpha F i) r) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have h1 : max (lcAlpha F i) r ≤ max (b i) r := max_le_max_right r (le_max_left _ _)
        linarith [hact i]
      rw [hz]
      exact hlog2t_nn
  have hlog_bound : r + Real.log (2 / t) ≤ 2 * Real.log 2 - t / 2 - 3 * Real.log t := by
    have h1 : r = Real.log (2 - t) - 2 * Real.log t := by
      simp only [r, E, Real.log_div h2t.ne' (sq_pos_of_pos ht0).ne', Real.log_pow]
      push_cast; ring
    have h2 : Real.log (2 / t) = Real.log 2 - Real.log t := Real.log_div two_ne_zero ht0.ne'
    have h3 : Real.log (2 - t) = Real.log 2 + Real.log (1 - t / 2) := by
      rw [← Real.log_mul two_ne_zero (by linarith)]
      congr 1; ring
    have h4 : Real.log (1 - t / 2) ≤ -t / 2 := by
      have := Real.log_le_sub_one_of_pos (x := 1 - t / 2) (by linarith)
      linarith
    linarith
  linarith

/-- Exact value of the upper-bound integral on `[ε, 1]`. -/
private lemma lc_rhs_integral_bound {ε : ℝ} (hεpos : 0 < ε) (hε9 : ε < 9 / 16) :
    (∫ t in ε..(9 / 16 : ℝ), (2 * Real.log 2 - t / 2 - 3 * Real.log t)) +
    (∫ t in (9 / 16 : ℝ)..1, (-Real.log (t - 1 / 2))) ≤
      (65 / 8 : ℝ) * Real.log 2 - (27 / 8 : ℝ) * Real.log 3 + 2095 / 1024 := by
  have hI1 : ∫ t in ε..(9 / 16 : ℝ), (2 * Real.log 2 - t / 2 - 3 * Real.log t) ≤
      (63 / 8 : ℝ) * Real.log 2 - (27 / 8 : ℝ) * Real.log 3 + 1647 / 1024 := by
    have h1 : IntervalIntegrable (fun t : ℝ => 2 * Real.log 2 - t / 2) MeasureTheory.volume ε (9 / 16) :=
      Continuous.intervalIntegrable (by continuity) _ _
    have h2 : IntervalIntegrable (fun t : ℝ => 3 * Real.log t) MeasureTheory.volume ε (9 / 16) :=
      (intervalIntegral.intervalIntegrable_log (by
        rw [Set.uIcc_of_le hε9.le]; rintro ⟨h0, _⟩; linarith)).const_mul 3
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      integral_log_pos hεpos hε9.le]
    have hpoly_int : ∫ t in ε..(9 / 16 : ℝ), (2 * Real.log 2 - t / 2) =
        (2 * Real.log 2 * (9 / 16) - (9 / 16) ^ 2 / 4) - (2 * Real.log 2 * ε - ε ^ 2 / 4) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => 2 * Real.log 2 * t - t ^ 2 / 4) ?_ h1
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ => 2 * Real.log 2 * x) (2 * Real.log 2 * 1) t :=
        (hasDerivAt_id t).const_mul (2 * Real.log 2)
      have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (2 * t ^ (2 - 1) / 4) t :=
        (hasDerivAt_pow 2 t).div_const 4
      convert hd1.sub hd2 using 1
      ring
    rw [hpoly_int]
    have hlog916 : Real.log (9 / 16 : ℝ) = 2 * Real.log 3 - 4 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
      have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [h9, h16, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog916]
    have hε_term1 : 0 ≤ 2 * Real.log 2 * ε - ε ^ 2 / 4 := by
      have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
      nlinarith
    have hε_term2 : ε * Real.log ε - ε ≤ 0 := by
      have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hεpos.le (by linarith)
      nlinarith
    linarith
  have hI2 : ∫ t in (9 / 16 : ℝ)..1, (-Real.log (t - 1 / 2)) =
      (1 / 4 : ℝ) * Real.log 2 + 7 / 16 := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_right Real.log (1 / 2 : ℝ)]
    have ha : (9 / 16 : ℝ) - 1 / 2 = 1 / 16 := by norm_num
    have hb : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [ha, hb, integral_log_pos (by norm_num) (by norm_num)]
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog116 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      have : (1 / 16 : ℝ) = (2 ^ 4)⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [hlog12, hlog116]
    ring
  linarith

/-- Uniform reciprocal sum upper bound `< 4` for every finite subset-sum-free set `F`. -/
private lemma finset_recip_sum_le (F : Finset ℕ) (hF : IsSubsetSumFree (F : Set ℕ)) :
    ∑ a ∈ F, (1 : ℝ) / (a : ℕ) ≤ 398 / 100 := by
  classical
  by_cases hFempty : F = ∅
  · simp [hFempty]; norm_num
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
  set N : ℕ := F.card
  have hNpos : 0 < N := Finset.card_pos.mpr hFne
  let e : Fin N ↪o ℕ := F.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin N, e i ∈ F := fun i => F.orderEmbOfFin_mem rfl i
  have he_pos : ∀ i : Fin N, 0 < e i := fun i => (hF (e i) (he_mem i)).1
  have he_ge_idx : ∀ i : Fin N, i.1 + 1 ≤ e i := by
    intro i
    have h0le : (⟨0, hNpos⟩ : Fin N) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le i.1)
    have h0 := strictMono_nat_add_sub e.strictMono h0le
    have he0 : 1 ≤ e ⟨0, hNpos⟩ := he_pos ⟨0, hNpos⟩
    simp only [Nat.sub_zero] at h0
    omega
  have hsum_F : ∑ a ∈ F, (1 : ℝ) / (a : ℕ) = ∑ i : Fin N, (1 : ℝ) / (e i : ℝ) := by
    refine Finset.sum_bij (fun a ha => (F.orderIsoOfFin rfl).symm ⟨a, ha⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ h
      have := congrArg (F.orderIsoOfFin rfl) h
      simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at this
      exact this
    · intro i _
      refine ⟨e i, he_mem i, ?_⟩
      apply (F.orderIsoOfFin rfl).injective
      rw [OrderIso.apply_symm_apply]
      rfl
    · intro a ha
      have : e ((F.orderIsoOfFin rfl).symm ⟨a, ha⟩) = a := by
        change ((F.orderIsoOfFin rfl) ((F.orderIsoOfFin rfl).symm ⟨a, ha⟩) : ℕ) = a
        rw [OrderIso.apply_symm_apply]
      rw [this]
  let idx_last : Fin N := ⟨N - 1, by omega⟩
  set M : ℕ := e idx_last
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast he_pos idx_last
  set ε : ℝ := min (1 / (2 * (M : ℝ))) (1 / (1000000 * (N : ℝ)))
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le_halfM : ε ≤ 1 / (2 * (M : ℝ)) := min_le_left _ _
  have hε_le_invN : ε ≤ 1 / (1000000 * (N : ℝ)) := min_le_right _ _
  have hε_lt_916 : ε < 9 / 16 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast he_pos idx_last
    have : 1 / (2 * (M : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  have hcont_ℓ : ∀ i : Fin F.card, ContinuousOn (lcLen F i) (Set.Icc ε 1) := by
    intro i
    show ContinuousOn (fun t => max 0 (lcBeta F i t - lcAlpha F i)) (Set.Icc ε 1)
    simp only [lcBeta]
    split_ifs with h
    · refine ContinuousOn.sup continuousOn_const
        ((ContinuousOn.inf continuousOn_const ?_).sub continuousOn_const)
      refine Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
        (fun t ht => (lt_of_lt_of_le hεpos ht.1).ne')) ?_
      intro t ht
      exact (div_pos (by positivity) (lt_of_lt_of_le hεpos ht.1)).ne'
    · refine ContinuousOn.sup continuousOn_const (ContinuousOn.sub ?_ continuousOn_const)
      refine Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
        (fun t ht => (lt_of_lt_of_le hεpos ht.1).ne')) ?_
      intro t ht
      exact (div_pos (by positivity) (lt_of_lt_of_le hεpos ht.1)).ne'
  have hint_ℓ : ∀ i : Fin F.card, IntervalIntegrable (lcLen F i) MeasureTheory.volume ε 1 := by
    intro i
    exact ((hcont_ℓ i).mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  -- Evaluate LHS integral
  have hLHS_int : ∫ t in ε..1, ∑ i : Fin F.card, lcLen F i t =
      (∑ i : Fin N, (1 : ℝ) / (e i : ℝ)) -
      ε * (1 + Real.log (((N : ℝ) / (e ⟨0, hNpos⟩ : ℝ)) / ε)) := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hint_ℓ i)]
    have hterm : ∀ i : Fin N, ∫ t in ε..1, lcLen F i t =
        if h : i.1 + 1 < N then
          ((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ) - ((i.1 + 1 : ℕ) : ℝ) / (e ⟨i.1 + 1, h⟩ : ℝ) -
            ε * (Real.log (e ⟨i.1 + 1, h⟩ : ℝ) - Real.log (e i : ℝ))
        else
          ((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ) - ε -
            ε * Real.log ((((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ)) / ε) := by
      intro i
      have hei_pos : (0 : ℝ) < (e i : ℝ) := by exact_mod_cast he_pos i
      have hqi_le_1 : ((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ) ≤ 1 := by
        rw [div_le_one hei_pos]
        exact_mod_cast he_ge_idx i
      split_ifs with h
      · set j1 : Fin N := ⟨i.1 + 1, h⟩
        have hej_pos : (0 : ℝ) < (e j1 : ℝ) := by exact_mod_cast he_pos j1
        have hp_le_q : ((i.1 + 1 : ℕ) : ℝ) / (e j1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) hei_pos
          exact_mod_cast (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))).le
        have hε_le_p : ε ≤ ((i.1 + 1 : ℕ) : ℝ) / (e j1 : ℝ) := by
          have hj1_le : j1 ≤ idx_last := Fin.mk_le_mk.mpr (by show i.1 + 1 ≤ N - 1; omega)
          have h1 : (e j1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast e.monotone hj1_le
          have h2 : 1 / (2 * (M : ℝ)) ≤ 1 / (e j1 : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hej_pos]; linarith
          have h3 : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.1
          have h4 : 1 / (e j1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / (e j1 : ℝ) :=
            div_le_div_of_nonneg_right h3 hej_pos.le
          linarith
        have hcongr : Set.EqOn (lcLen F i)
            (fun t => max 0 (min (Real.log ((((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ)) /
              (((i.1 + 1 : ℕ) : ℝ) / (e j1 : ℝ))))
              (Real.log ((((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ)) / t)))) (Set.uIcc ε 1) := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          have htpos : 0 < t := lt_of_lt_of_le hεpos ht.1
          have hcard_lt : i.1 + 1 < F.card := h
          simp only [lcLen, lcBeta, lcAlpha]
          rw [dite_eq_left hcard_lt]
          have hrat1 : (((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ)) / (((i.1 + 1 : ℕ) : ℝ) / (e j1 : ℝ)) =
              (e j1 : ℝ) / (e i : ℝ) := by field_simp
          have hrat2 : (((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ)) / t =
              (((i.1 + 1 : ℕ) : ℝ) / t) / (e i : ℝ) := by ring
          rw [hrat1, hrat2, Real.log_div hej_pos.ne' hei_pos.ne',
            Real.log_div (div_pos (by positivity) htpos).ne' hei_pos.ne',
            min_sub_sub_right]
        rw [intervalIntegral.integral_congr hcongr,
          integral_step_middle hεpos hε_le_p hp_le_q hqi_le_1]
        have hrat1 : (((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ)) / (((i.1 + 1 : ℕ) : ℝ) / (e j1 : ℝ)) =
            (e j1 : ℝ) / (e i : ℝ) := by field_simp
        rw [hrat1, Real.log_div hej_pos.ne' hei_pos.ne']
      · have hε_le_q : ε ≤ ((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ) := by
          have hi_le : i ≤ idx_last := Fin.mk_le_mk.mpr (by show i.1 ≤ N - 1; omega)
          have h1 : (e i : ℝ) ≤ (M : ℝ) := by exact_mod_cast e.monotone hi_le
          have h2 : 1 / (2 * (M : ℝ)) ≤ 1 / (e i : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hei_pos]; linarith
          have h3 : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.1
          have h4 : 1 / (e i : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ) :=
            div_le_div_of_nonneg_right h3 hei_pos.le
          linarith
        have hcongr : Set.EqOn (lcLen F i)
            (fun t => max 0 (Real.log ((((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ)) / t))) (Set.uIcc ε 1) := by
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          have htpos : 0 < t := lt_of_lt_of_le hεpos ht.1
          have hcard_nlt : ¬ (i.1 + 1 < F.card) := h
          simp only [lcLen, lcBeta, lcAlpha]
          rw [dite_eq_right hcard_nlt]
          have hrat : (((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ)) / t =
              (((i.1 + 1 : ℕ) : ℝ) / t) / (e i : ℝ) := by ring
          rw [hrat, Real.log_div (div_pos (by positivity) htpos).ne' hei_pos.ne']
        rw [intervalIntegral.integral_congr hcongr, integral_step_last hεpos hε_le_q hqi_le_1]
    simp_rw [hterm]
    have htele : ∀ (n : ℕ) (hn : n ≤ N), (hnpos : 0 < n) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < n),
          (if h : i.1 + 1 < N then
            ((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ) - ((i.1 + 1 : ℕ) : ℝ) / (e ⟨i.1 + 1, h⟩ : ℝ) -
              ε * (Real.log (e ⟨i.1 + 1, h⟩ : ℝ) - Real.log (e i : ℝ))
          else
            ((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ) - ε -
              ε * Real.log ((((i.1 + 1 : ℕ) : ℝ) / (e i : ℝ)) / ε)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < n), (1 : ℝ) / (e i : ℝ)) -
        (if h : n < N then
          (n : ℝ) / (e ⟨n, h⟩ : ℝ) + ε * (Real.log (e ⟨n, h⟩ : ℝ) - Real.log (e ⟨0, hNpos⟩ : ℝ))
        else
          ε * (1 + Real.log (((N : ℝ) / (e ⟨0, hNpos⟩ : ℝ)) / ε))) := by
      intro n hn hnpos
      induction n with
      | zero => omega
      | succ m ihm =>
        let cur : Fin N := ⟨m, hn⟩
        have hsplit : Finset.univ.filter (fun i : Fin N => i.1 < m + 1) =
            insert cur (Finset.univ.filter (fun i : Fin N => i.1 < m)) := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, cur]
          omega
        have hnotmem : cur ∉ Finset.univ.filter (fun i : Fin N => i.1 < m) := by simp [cur]
        rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · have hempty : Finset.univ.filter (fun i : Fin N => i.1 < 0) = ∅ :=
            Finset.filter_false_of_mem (fun (i : Fin N) _ => Nat.not_lt_zero i.1)
          rw [hempty, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
          split_ifs with h1
          · simp only [cur, Nat.zero_add, Nat.cast_one]; ring
          · have hN1 : N = 1 := by
              have : ¬ (0 + 1 < N) := h1
              omega
            simp only [cur, Nat.zero_add, Nat.cast_one, hN1]; ring
        · rw [ihm (by omega) hmpos, dite_eq_left (by omega : m < N)]
          split_ifs with h1
          · simp only [cur, Nat.cast_add, Nat.cast_one]; ring
          · have hmN : m + 1 = N := by
              have : ¬ (m + 1 < N) := h1
              omega
            have he0_pos : (0 : ℝ) < (e ⟨0, hNpos⟩ : ℝ) := by exact_mod_cast he_pos ⟨0, hNpos⟩
            have hec_pos : (0 : ℝ) < (e cur : ℝ) := by exact_mod_cast he_pos cur
            have hlog_eq : Real.log (e cur : ℝ) - Real.log (e ⟨0, hNpos⟩ : ℝ) +
                Real.log ((((m : ℝ) + 1) / (e cur : ℝ)) / ε) =
                Real.log (((N : ℝ) / (e ⟨0, hNpos⟩ : ℝ)) / ε) := by
              have hNcast : (N : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hmN.symm
              rw [hNcast, Real.log_div (div_pos (by positivity) hec_pos).ne' hεpos.ne',
                Real.log_div (by positivity) hec_pos.ne',
                Real.log_div (div_pos (by positivity) he0_pos).ne' hεpos.ne',
                Real.log_div (by positivity) he0_pos.ne']
              ring
            have hcur_eq : (⟨m, by omega⟩ : Fin N) = cur := rfl
            have hcast : (((cur.1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by
              show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1
              push_cast; ring
            have hfrac : ((m : ℝ) + 1) / (e cur : ℝ) - (m : ℝ) / (e cur : ℝ) =
                1 / (e cur : ℝ) := by ring
            rw [hcur_eq, hcast]
            nlinarith [hlog_eq, hfrac]
    have hres := htele N le_rfl hNpos
    have hfilt : Finset.univ.filter (fun i : Fin N => i.1 < N) = Finset.univ := by
      ext i; simp
    rw [hfilt, dite_eq_right (lt_irrefl N)] at hres
    exact hres
  -- Upper bound the integral over [ε, 1]
  have hRHS_int : ∫ t in ε..1, ∑ i : Fin F.card, lcLen F i t ≤
      (65 / 8 : ℝ) * Real.log 2 - (27 / 8 : ℝ) * Real.log 3 + 2095 / 1024 := by
    have hsum_cont : ContinuousOn (fun t => ∑ i : Fin F.card, lcLen F i t) (Set.Icc ε 1) :=
      continuousOn_finsetSum Finset.univ (fun i _ => hcont_ℓ i)
    have hsum_int_lo : IntervalIntegrable (fun t => ∑ i : Fin F.card, lcLen F i t)
        MeasureTheory.volume ε (9 / 16) :=
      (hsum_cont.mono (by
        rw [Set.uIcc_of_le hε_lt_916.le]
        exact Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable
    have hsum_int_hi : IntervalIntegrable (fun t => ∑ i : Fin F.card, lcLen F i t)
        MeasureTheory.volume (9 / 16) 1 :=
      (hsum_cont.mono (by
        rw [Set.uIcc_of_le (by norm_num : (9 / 16 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc hε_lt_916.le le_rfl)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hsum_int_lo hsum_int_hi]
    have hg1_int : IntervalIntegrable (fun t : ℝ => 2 * Real.log 2 - t / 2 - 3 * Real.log t)
        MeasureTheory.volume ε (9 / 16) := by
      have h1 : IntervalIntegrable (fun t : ℝ => 2 * Real.log 2 - t / 2) MeasureTheory.volume ε (9 / 16) :=
        Continuous.intervalIntegrable (by continuity) _ _
      have h2 : IntervalIntegrable (fun t : ℝ => 3 * Real.log t) MeasureTheory.volume ε (9 / 16) :=
        (intervalIntegral.intervalIntegrable_log (by
          rw [Set.uIcc_of_le hε_lt_916.le]; rintro ⟨h0, _⟩; linarith)).const_mul 3
      exact h1.sub h2
    have hg2_int : IntervalIntegrable (fun t : ℝ => -Real.log (t - 1 / 2))
        MeasureTheory.volume (9 / 16) 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (9 / 16 : ℝ) ≤ 1)]
      refine ContinuousOn.neg (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) ?_)
      intro t ht
      exact ne_of_gt (by linarith [ht.1])
    have hI1_le : ∫ t in ε..(9 / 16 : ℝ), ∑ i : Fin F.card, lcLen F i t ≤
        ∫ t in ε..(9 / 16 : ℝ), (2 * Real.log 2 - t / 2 - 3 * Real.log t) :=
      intervalIntegral.integral_mono_on hε_lt_916.le hsum_int_lo hg1_int
        (fun t ht => lc_pt_lo hF (lt_of_lt_of_le hεpos ht.1) ht.2)
    have hI2_le : ∫ t in (9 / 16 : ℝ)..1, ∑ i : Fin F.card, lcLen F i t ≤
        ∫ t in (9 / 16 : ℝ)..1, (-Real.log (t - 1 / 2)) :=
      intervalIntegral.integral_mono_on (by norm_num) hsum_int_hi hg2_int
        (fun t ht => lc_pt_hi hF (by linarith [ht.1]) ht.2)
    exact (add_le_add hI1_le hI2_le).trans (lc_rhs_integral_bound hεpos hε_lt_916)
  have herr : ε * (1 + Real.log (((N : ℝ) / (e ⟨0, hNpos⟩ : ℝ)) / ε)) ≤ 3 / 1000 := by
    have he0_ge1 : (1 : ℝ) ≤ (e ⟨0, hNpos⟩ : ℝ) := by exact_mod_cast he_pos ⟨0, hNpos⟩
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hlog_le : Real.log (((N : ℝ) / (e ⟨0, hNpos⟩ : ℝ)) / ε) ≤
        2 * Real.sqrt ((N : ℝ) / ε) := by
      have h1 : ((N : ℝ) / (e ⟨0, hNpos⟩ : ℝ)) / ε ≤ (N : ℝ) / ε :=
        div_le_div_of_nonneg_right (div_le_self hN_pos_r.le he0_ge1) hεpos.le
      have h2 := Real.log_le_log (div_pos (div_pos hN_pos_r (by linarith)) hεpos) h1
      have hsq : (N : ℝ) / ε = (Real.sqrt ((N : ℝ) / ε)) ^ 2 :=
        (Real.sq_sqrt (div_pos hN_pos_r hεpos).le).symm
      rw [hsq, Real.log_pow] at h2
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hN_pos_r hεpos))
      push_cast at h2
      linarith
    have hε_sqrt : ε * Real.sqrt ((N : ℝ) / ε) ≤ 1 / 1000 := by
      have h1 : ε * Real.sqrt ((N : ℝ) / ε) = Real.sqrt (ε * (N : ℝ)) := by
        calc ε * Real.sqrt ((N : ℝ) / ε)
            = Real.sqrt (ε ^ 2) * Real.sqrt ((N : ℝ) / ε) := by rw [Real.sqrt_sq hεpos.le]
          _ = Real.sqrt (ε ^ 2 * ((N : ℝ) / ε)) := (Real.sqrt_mul (sq_nonneg ε) _).symm
          _ = Real.sqrt (ε * (N : ℝ)) := by congr 1; field_simp
      rw [h1]
      have h2 : ε * (N : ℝ) ≤ (1 / 1000 : ℝ) ^ 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000000 * (N : ℝ))).mp hε_le_invN
        nlinarith
      calc Real.sqrt (ε * (N : ℝ)) ≤ Real.sqrt ((1 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 1 / 1000 := Real.sqrt_sq (by norm_num)
    have hε_le : ε ≤ 1 / 1000 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      have : 1 / (1000000 * (N : ℝ)) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h4 : ε * Real.log (((N : ℝ) / (e ⟨0, hNpos⟩ : ℝ)) / ε) ≤
        2 * (ε * Real.sqrt ((N : ℝ) / ε)) := by
      have := mul_le_mul_of_nonneg_left hlog_le hεpos.le
      linarith
    linarith
  have hlog3_lb : (19 / 12 : ℝ) * Real.log 2 ≤ Real.log 3 := by
    have hpow : (2 : ℝ) ^ 19 ≤ (3 : ℝ) ^ 12 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlog2_ub : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [hsum_F]
  linarith

private lemma ssf_summable_and_tsum_le {A : Set ℕ} (hs : IsSubsetSumFree A) :
    Summable (fun a : A ↦ (1 : ℝ) / (a : ℕ)) ∧
      (∑' a : A, (1 : ℝ) / (a : ℕ)) ≤ 398 / 100 := by
  have hbound : ∀ s : Finset A, ∑ a ∈ s, (1 : ℝ) / (a : ℕ) ≤ 398 / 100 := by
    intro s
    classical
    let F : Finset ℕ := s.image Subtype.val
    have hFA : (F : Set ℕ) ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      exact a.2
    have hsum_eq : ∑ a ∈ s, (1 : ℝ) / (a : ℕ) = ∑ n ∈ F, (1 : ℝ) / (n : ℕ) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    rw [hsum_eq]
    exact finset_recip_sum_le F (isSubsetSumFree_subset hFA hs)
  have hsum : Summable (fun a : A ↦ (1 : ℝ) / (a : ℕ)) :=
    summable_of_sum_le (fun a => by positivity) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

/--
Erdős [Er62c, Theorem II] proved that $\sum_{a\in A}1/a$ converges and is $<103$ for every
infinite sum-free set $A$.
-/
theorem erdos_876.variants.recip_sum_lt (A : Set ℕ) (hA : A.Infinite) (hs : IsSubsetSumFree A) :
    ∃ s : ℝ, s < 103 ∧ HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s := by
  have _ := hA
  obtain ⟨hsum, hle⟩ := ssf_summable_and_tsum_le hs
  exact ⟨∑' a : A, (1 : ℝ) / (a : ℕ), by linarith, hsum.hasSum⟩

/--
Erdős [Er62c, Theorem I] proved that a sum-free set has density zero.
-/
theorem erdos_876.variants.density_zero (A : Set ℕ) (hA : A.Infinite) (hs : IsSubsetSumFree A) :
    A.HasDensity 0 := by
  classical
  have _ := hA
  obtain ⟨hsum, _⟩ := ssf_summable_and_tsum_le hs
  have hpd : ∀ b : ℕ, A.partialDensity Set.univ b =
      (((Finset.range b).filter (· ∈ A)).card : ℝ) / (b : ℝ) := by
    intro b
    have e1 : (A ∩ Set.univ) ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ A)) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_range, true_and, and_comm]
    have e2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_range]
    simp only [Set.partialDensity, e1, e2, Set.ncard_coe_finset, Finset.card_range]
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  -- Find a finite set F ⊆ A absorbing all but < ε/2 of the reciprocal sum
  have hev : ∀ᶠ F : Finset A in atTop,
      (∑' a : A, (1 : ℝ) / (a : ℕ)) - ε / 2 < ∑ a ∈ F, (1 : ℝ) / (a : ℕ) :=
    hsum.hasSum.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨F, hF⟩ := hev.exists
  set M : ℕ := F.sup (fun a => a.1) + 1
  set N₀ : ℕ := Nat.ceil (2 * (M : ℝ) / ε) + 1
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, hpd N]
  have hNpos : 0 < N := by
    have : 1 ≤ N₀ := Nat.succ_pos _
    omega
  have hNpos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hnn : 0 ≤ (((Finset.range N).filter (· ∈ A)).card : ℝ) / (N : ℝ) := by positivity
  rw [abs_of_nonneg hnn]
  -- Split into elements < M and elements ≥ M
  set S₁ : Finset ℕ := (Finset.range N).filter (fun m => m ∈ A ∧ m < M)
  set S₂ : Finset ℕ := (Finset.range N).filter (fun m => m ∈ A ∧ M ≤ m)
  have hcard_split : ((Finset.range N).filter (· ∈ A)).card = S₁.card + S₂.card := by
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]; intro m _ h1 h2; omega
    have hunion : (Finset.range N).filter (· ∈ A) = S₁ ∪ S₂ := by
      ext m
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ⟨hmN, hmA⟩
        by_cases hlt : m < M
        · exact Or.inl ⟨hmN, hmA, hlt⟩
        · exact Or.inr ⟨hmN, hmA, Nat.le_of_not_lt hlt⟩
      · rintro (⟨hmN, hmA, _⟩ | ⟨hmN, hmA, _⟩) <;> exact ⟨hmN, hmA⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hS₁_le : S₁.card ≤ M := by
    have hsub : S₁ ⊆ Finset.range M := by
      intro m hm
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2.2
    exact (Finset.card_le_card hsub).trans (Finset.card_range M).le
  have hpart1 : (S₁.card : ℝ) / (N : ℝ) < ε / 2 := by
    have h1 : (S₁.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hS₁_le
    have h2 : 2 * (M : ℝ) / ε < (N : ℝ) := by
      have hceil : 2 * (M : ℝ) / ε ≤ (Nat.ceil (2 * (M : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have hN_nat : Nat.ceil (2 * (M : ℝ) / ε) + 1 ≤ N := hN
      have hN' : (Nat.ceil (2 * (M : ℝ) / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_nat
      linarith
    rw [div_lt_iff₀ hNpos_r]
    have h3 : 2 * (M : ℝ) < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp h2
      linarith
    linarith
  have hpart2 : (S₂.card : ℝ) / (N : ℝ) < ε / 2 := by
    -- Lift S₂ to a Finset A disjoint from F
    let G : Finset A := S₂.attach.image (fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2.1⟩)
    have hdisjFG : Disjoint F G := by
      rw [Finset.disjoint_left]
      intro a haF haG
      rcases Finset.mem_image.mp haG with ⟨⟨m, hm⟩, _, hma⟩
      have hm_ge : M ≤ m := (Finset.mem_filter.mp hm).2.2
      have ha_le : a.1 ≤ F.sup (fun x : A => x.1) := Finset.le_sup (f := fun x : A => x.1) haF
      have ham : m = a.1 := congrArg Subtype.val hma
      omega
    have hG_sum_lt : ∑ a ∈ G, (1 : ℝ) / (a : ℕ) < ε / 2 := by
      have hle_tsum : ∑ a ∈ F ∪ G, (1 : ℝ) / (a : ℕ) ≤ ∑' a : A, (1 : ℝ) / (a : ℕ) :=
        hsum.sum_le_tsum (F ∪ G) (fun _ _ => by positivity)
      rw [Finset.sum_union hdisjFG] at hle_tsum
      linarith
    have hS₂_le_G : (S₂.card : ℝ) / (N : ℝ) ≤ ∑ a ∈ G, (1 : ℝ) / (a : ℕ) := by
      have hsumG : ∑ a ∈ G, (1 : ℝ) / (a : ℕ) = ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.sum_image]
        · rw [Finset.sum_attach S₂ (fun m => (1 : ℝ) / (m : ℝ))]
        · rintro ⟨x, _⟩ _ ⟨y, _⟩ _ hxy
          exact Subtype.ext (congrArg (fun z : A => z.1) hxy)
      rw [hsumG]
      have hcard_eq : (S₂.card : ℝ) / (N : ℝ) = ∑ _m ∈ S₂, (1 : ℝ) / (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hcard_eq]
      apply Finset.sum_le_sum
      intro m hm
      have hmA : m ∈ A := (Finset.mem_filter.mp hm).2.1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (hs m hmA).1
      have hm_lt : (m : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).le
      exact one_div_le_one_div_of_le hm_pos hm_lt
    exact lt_of_le_of_lt hS₂_le_G hG_sum_lt
  rw [hcard_split, Nat.cast_add, add_div]
  linarith

/-! ## Section 2: Reciprocal sum bounds `2.064 < maxRecipSum ∧ maxRecipSum < 4` -/

private lemma sum_ge_triangular {J : Finset ℕ} (hpos : ∀ j ∈ J, 1 ≤ j) :
    J.card * (J.card + 1) ≤ 2 * ∑ j ∈ J, j := by
  classical
  by_cases hJ : J = ∅
  · simp [hJ]
  have hne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
  have hcard_pos : 0 < J.card := Finset.card_pos.mpr hne
  let e : Fin J.card ↪o ℕ := J.orderEmbOfFin rfl
  have he_ge : ∀ i : Fin J.card, i.1 + 1 ≤ e i := by
    intro i
    have h0le : (⟨0, hcard_pos⟩ : Fin J.card) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le i.1)
    have h0 := strictMono_nat_add_sub e.strictMono h0le
    have he0 : 1 ≤ e ⟨0, hcard_pos⟩ := hpos _ (J.orderEmbOfFin_mem rfl ⟨0, hcard_pos⟩)
    simp only [Nat.sub_zero] at h0
    omega
  have hsum_eq : ∑ j ∈ J, j = ∑ i : Fin J.card, e i := by
    refine Finset.sum_bij (fun j hj => (J.orderIsoOfFin rfl).symm ⟨j, hj⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have := congrArg (J.orderIsoOfFin rfl) h
      simp only [OrderIso.apply_symm_apply, Subtype.mk.injEq] at this
      exact this
    · intro i _
      refine ⟨e i, J.orderEmbOfFin_mem rfl i, ?_⟩
      apply (J.orderIsoOfFin rfl).injective
      rw [OrderIso.apply_symm_apply]
      rfl
    · intro j hj
      symm
      change ((J.orderIsoOfFin rfl) ((J.orderIsoOfFin rfl).symm ⟨j, hj⟩) : ℕ) = j
      rw [OrderIso.apply_symm_apply]
  rw [hsum_eq]
  have hle : ∑ i : Fin J.card, (i.1 + 1) ≤ ∑ i : Fin J.card, e i :=
    Finset.sum_le_sum (fun i _ => he_ge i)
  have htri : ∀ n : ℕ, 2 * ∑ i : Fin n, (i.1 + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  have htriJ := htri J.card
  omega

/-- Arithmetic progression extension lemma: extending a finite sum-free set `F` (with sum `σ`) by
`B = {d * j + 1 | 1 ≤ j ≤ K}` where `d = σ + 1 + t`, `r₀ = t + 2`, `K = r₀ * (r₀ + 1) / 2`
preserves the subset-sum-free property. -/
private lemma ap_extension_ssf (F : Finset ℕ) (hF : IsSubsetSumFree (F : Set ℕ))
    (t : ℕ) (ht : 1 ≤ t) :
    let σ := ∑ x ∈ F, x
    let d := σ + 1 + t
    let r₀ := t + 2
    let K := r₀ * (r₀ + 1) / 2
    let B := (Finset.Icc 1 K).image (fun j => d * j + 1)
    Disjoint F B ∧ IsSubsetSumFree ((F ∪ B : Finset ℕ) : Set ℕ) := by
  classical
  intro σ d r₀ K B
  have hd_pos : 0 < d := by omega
  have hF_le_σ : ∀ x ∈ F, x ≤ σ := fun x hx => Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
  have hdisj : Disjoint F B := by
    rw [Finset.disjoint_left]
    intro x hxF hxB
    rcases Finset.mem_image.mp hxB with ⟨j, hj, rfl⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hxσ : d * j + 1 ≤ σ := hF_le_σ _ hxF
    have : d ≤ d * j := Nat.le_mul_of_pos_right d (by omega)
    omega
  refine ⟨hdisj, ?_⟩
  intro a ha
  rw [Finset.mem_coe, Finset.mem_union] at ha
  rcases ha with haF | haB
  · refine ⟨(hF a haF).1, ?_⟩
    rintro ⟨S, hS, hsum⟩
    have hSF : (S : Set ℕ) ⊆ (F : Set ℕ) ∩ Set.Iio a := by
      intro x hx
      have h1 := hS hx
      refine ⟨?_, h1.2⟩
      have hxFB : x ∈ F ∨ x ∈ B := by
        simpa only [Finset.coe_union, Set.mem_union, Finset.mem_coe] using h1.1
      rcases hxFB with hxF | hxB
      · exact hxF
      · rcases Finset.mem_image.mp hxB with ⟨j, hj, rfl⟩
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have haσ : a ≤ σ := hF_le_σ a haF
        have : d ≤ d * j := Nat.le_mul_of_pos_right d (by omega)
        have hlt : d * j + 1 < a := h1.2
        omega
    exact (hF a haF).2 ⟨S, hSF, hsum⟩
  · rcases Finset.mem_image.mp haB with ⟨k, hk, rfl⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    refine ⟨by omega, ?_⟩
    rintro ⟨S, hS, hsum⟩
    set S_F : Finset ℕ := S.filter (· ∈ F)
    set S_B : Finset ℕ := S.filter (· ∈ B)
    have hS_split : S = S_F ∪ S_B := by
      ext x
      simp only [S_F, S_B, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hxS
        have hxFB : x ∈ F ∨ x ∈ B := by
          simpa only [Finset.coe_union, Set.mem_union, Finset.mem_coe] using (hS hxS).1
        rcases hxFB with h1 | h2
        · exact Or.inl ⟨hxS, h1⟩
        · exact Or.inr ⟨hxS, h2⟩
      · rintro (⟨hxS, _⟩ | ⟨hxS, _⟩) <;> exact hxS
    have hSF_SB_disj : Disjoint S_F S_B := by
      rw [Finset.disjoint_filter]
      intro x _ hxF hxB
      exact Finset.disjoint_left.mp hdisj hxF hxB
    set s : ℕ := ∑ x ∈ S_F, x
    have hs_le_σ : s ≤ σ :=
      Finset.sum_le_sum_of_subset (fun x hx => (Finset.mem_filter.mp hx).2)
    set J : Finset ℕ := (Finset.Icc 1 K).filter (fun j => d * j + 1 ∈ S_B)
    have hSB_eq : S_B = J.image (fun j => d * j + 1) := by
      ext x
      simp only [J, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hxSB
        have hxB : x ∈ B := (Finset.mem_filter.mp hxSB).2
        rcases Finset.mem_image.mp hxB with ⟨j, hj, rfl⟩
        exact ⟨j, ⟨hj, hxSB⟩, rfl⟩
      · rintro ⟨j, ⟨_, hjSB⟩, rfl⟩
        exact hjSB
    have hinj_d : Function.Injective (fun j : ℕ => d * j + 1) := by
      intro i j hij
      dsimp only at hij
      have : d * i = d * j := by omega
      exact Nat.eq_of_mul_eq_mul_left hd_pos this
    have hSB_sum : ∑ x ∈ S_B, x = d * (∑ j ∈ J, j) + J.card := by
      rw [hSB_eq, Finset.sum_image (fun _ _ _ _ h => hinj_d h), Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    have hmain : d * k + 1 = s + (d * (∑ j ∈ J, j) + J.card) := by
      rw [hsum, hS_split, Finset.sum_union hSF_SB_disj, hSB_sum]
    have hJ_lt_k : ∀ j ∈ J, 1 ≤ j ∧ j < k := by
      intro j hj
      have hjIcc : j ∈ Finset.Icc 1 K := (Finset.mem_filter.mp hj).1
      have hjSB : d * j + 1 ∈ S_B := (Finset.mem_filter.mp hj).2
      have hjS : d * j + 1 ∈ S := (Finset.mem_filter.mp hjSB).1
      have hlt : d * j + 1 < d * k + 1 := (hS hjS).2
      have hmul_lt : d * j < d * k := by omega
      exact ⟨(Finset.mem_Icc.mp hjIcc).1, Nat.lt_of_mul_lt_mul_left hmul_lt⟩
    rcases Nat.eq_zero_or_pos J.card with hr0 | hrpos
    · have hJempty : J = ∅ := Finset.card_eq_zero.mp hr0
      rw [hJempty, Finset.sum_empty, Finset.card_empty, mul_zero, add_zero, add_zero] at hmain
      have : d ≤ d * k := Nat.le_mul_of_pos_right d (by omega)
      omega
    · by_cases hr1 : J.card = 1
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hr1
        have hj₀_lt : j₀ < k := (hJ_lt_k j₀ (by rw [hj₀]; simp)).2
        rw [hj₀, Finset.sum_singleton, Finset.card_singleton] at hmain
        have hmul_diff : d * (j₀ + 1) ≤ d * k := Nat.mul_le_mul_left d (by omega)
        rw [mul_add, mul_one] at hmul_diff
        omega
      · have hr2 : 2 ≤ J.card := by omega
        -- Since J.card ≥ 2, ∑ j ∈ J, j < k, so d + 1 ≤ s + J.card
        have hsumJ_lt_k : ∑ j ∈ J, j < k := by
          by_contra hge
          push Not at hge
          have : d * k ≤ d * ∑ j ∈ J, j := Nat.mul_le_mul_left d hge
          omega
        have hsr : d + 1 ≤ s + J.card := by
          have h1 : d * (∑ j ∈ J, j + 1) ≤ d * k := Nat.mul_le_mul_left d (by omega)
          rw [mul_add, mul_one] at h1
          omega
        have hr_ge : r₀ ≤ J.card := by omega
        have htri := sum_ge_triangular (fun j hj => (hJ_lt_k j hj).1)
        have hr_prod : r₀ * (r₀ + 1) ≤ J.card * (J.card + 1) :=
          Nat.mul_le_mul hr_ge (by omega)
        have hK_le : K ≤ ∑ j ∈ J, j := by
          have h2K : 2 * K ≤ r₀ * (r₀ + 1) := Nat.mul_div_le (r₀ * (r₀ + 1)) 2
          omega
        have hdk_ge : d * K ≤ d * ∑ j ∈ J, j := Nat.mul_le_mul_left d hK_le
        have hdk_succ : d * (K + 1) + 1 ≤ d * k + 1 := by
          rw [mul_add, mul_one]; omega
        have : d * (K + 1) ≤ d * k := by omega
        have hK1_le_k : K + 1 ≤ k := Nat.le_of_mul_le_mul_left this hd_pos
        omega

/-- Appending the geometric tail `{(σ + 1) * 2^n | n : ℕ}` to a finite sum-free set `F`
produces an infinite sum-free set whose reciprocal sum is at least `∑ x ∈ F, 1 / x`. -/
private lemma geom_tail_ssf (F : Finset ℕ) (hF : IsSubsetSumFree (F : Set ℕ)) :
    let σ := ∑ x ∈ F, x
    let A : Set ℕ := (F : Set ℕ) ∪ Set.range (fun n : ℕ => (σ + 1) * 2 ^ n)
    A.Infinite ∧ IsSubsetSumFree A ∧
      ∃ s : ℝ, (∑ x ∈ F, (1 : ℝ) / (x : ℕ)) ≤ s ∧ HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s := by
  classical
  intro σ A
  have hF_le_σ : ∀ x ∈ F, x ≤ σ := fun x hx => Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
  have hpow_strict : StrictMono (fun n : ℕ => (σ + 1) * 2 ^ n) := by
    intro a b hab
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) hab) (Nat.succ_pos σ)
  have hA_inf : A.Infinite :=
    (Set.infinite_range_of_injective hpow_strict.injective).mono Set.subset_union_right
  have hA_ssf : IsSubsetSumFree A := by
    intro a ha
    rcases ha with haF | ⟨n, rfl⟩
    · refine ⟨(hF a haF).1, ?_⟩
      rintro ⟨S, hS, hsum⟩
      have hSF : (S : Set ℕ) ⊆ (F : Set ℕ) ∩ Set.Iio a := by
        intro x hx
        have h1 := hS hx
        refine ⟨?_, h1.2⟩
        rcases h1.1 with hxF | ⟨m, rfl⟩
        · exact hxF
        · have haσ : a ≤ σ := hF_le_σ a haF
          have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          have hge : σ + 1 ≤ (σ + 1) * 2 ^ m := Nat.le_mul_of_pos_right _ h2m
          have hlt : (σ + 1) * 2 ^ m < a := h1.2
          omega
      exact (hF a haF).2 ⟨S, hSF, hsum⟩
    · refine ⟨Nat.mul_pos (Nat.succ_pos σ) (by positivity), ?_⟩
      rintro ⟨S, hS, hsum⟩
      set S_F : Finset ℕ := S.filter (· ∈ F)
      set S_T : Finset ℕ := S.filter (· ∉ F)
      have hS_split : S = S_F ∪ S_T := by
        ext x; simp only [S_F, S_T, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint S_F S_T := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
      have hSF_sum : ∑ x ∈ S_F, x ≤ σ :=
        (Finset.sum_le_sum_of_subset (fun x hx => (Finset.mem_filter.mp hx).2))
      have hST_sub : S_T ⊆ (Finset.range n).image (fun m => (σ + 1) * 2 ^ m) := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxNF : x ∉ F := (Finset.mem_filter.mp hx).2
        have h1 := hS hxS
        rcases h1.1 with hxF | ⟨m, rfl⟩
        · exact (hxNF hxF).elim
        · have hmn : m < n := by
            by_contra hge; push Not at hge
            have : (σ + 1) * 2 ^ n ≤ (σ + 1) * 2 ^ m := hpow_strict.monotone hge
            have hlt : (σ + 1) * 2 ^ m < (σ + 1) * 2 ^ n := h1.2
            omega
          exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmn, rfl⟩
      have hST_sum : ∑ x ∈ S_T, x ≤ (σ + 1) * (2 ^ n - 1) := by
        have h1 : ∑ x ∈ S_T, x ≤ ∑ x ∈ (Finset.range n).image (fun m => (σ + 1) * 2 ^ m), x :=
          Finset.sum_le_sum_of_subset hST_sub
        rw [Finset.sum_image (fun _ _ _ _ h => hpow_strict.injective h), ← Finset.mul_sum] at h1
        have hgeom : ∑ m ∈ Finset.range n, 2 ^ m = 2 ^ n - 1 := by
          clear hS hsum hST_sub h1
          induction n with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            have h2k1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            omega
        rwa [hgeom] at h1
      have htot : ∑ x ∈ S, x ≤ σ + (σ + 1) * (2 ^ n - 1) := by
        rw [hS_split, Finset.sum_union hdisj]
        exact Nat.add_le_add hSF_sum hST_sum
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      have hlt_eq : σ + (σ + 1) * (2 ^ n - 1) < (σ + 1) * 2 ^ n := by
        have : (σ + 1) * (2 ^ n - 1) + (σ + 1) = (σ + 1) * 2 ^ n := by
          rw [← mul_add_one, Nat.sub_add_cancel h2n]
        omega
      dsimp only at hsum
      omega
  obtain ⟨hsum, _⟩ := ssf_summable_and_tsum_le hA_ssf
  let FA : Finset A := F.attach.image (fun x => ⟨x.1, Or.inl x.2⟩)
  have hFA_sum : ∑ a ∈ FA, (1 : ℝ) / (a : ℕ) = ∑ x ∈ F, (1 : ℝ) / (x : ℕ) := by
    rw [Finset.sum_image]
    · exact Finset.sum_attach F (fun x => (1 : ℝ) / (x : ℕ))
    · rintro ⟨x, _⟩ _ ⟨y, _⟩ _ hxy
      exact Subtype.ext (congrArg (fun z : A => z.1) hxy)
  have hle : ∑ x ∈ F, (1 : ℝ) / (x : ℕ) ≤ ∑' a : A, (1 : ℝ) / (a : ℕ) := by
    rw [← hFA_sum]
    exact hsum.sum_le_tsum FA (fun _ _ => by positivity)
  exact ⟨hA_inf, hA_ssf, ∑' a : A, (1 : ℝ) / (a : ℕ), hle, hsum.hasSum⟩

/-- Telescoping logarithmic lower bound for the reciprocal sum of an arithmetic progression. -/
private lemma ap_recip_sum_ge_log (d K : ℕ) (hd : 1 ≤ d) :
    Real.log (((d : ℝ) * ((K : ℝ) + 1) + 1) / ((d : ℝ) + 1)) / (d : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / ((d : ℝ) * (j : ℝ) + 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd_pos, Finset.sum_mul]
  have hstep : ∀ j ∈ Finset.Icc 1 K,
      Real.log ((d : ℝ) * ((j : ℝ) + 1) + 1) - Real.log ((d : ℝ) * (j : ℝ) + 1) ≤
        (1 : ℝ) / ((d : ℝ) * (j : ℝ) + 1) * (d : ℝ) := by
    intro j hj
    have hden_pos : (0 : ℝ) < (d : ℝ) * (j : ℝ) + 1 := by positivity
    have hnum_pos : (0 : ℝ) < (d : ℝ) * ((j : ℝ) + 1) + 1 := by positivity
    rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hnum_pos hden_pos)
    have hsub : ((d : ℝ) * ((j : ℝ) + 1) + 1) / ((d : ℝ) * (j : ℝ) + 1) - 1 =
        (1 : ℝ) / ((d : ℝ) * (j : ℝ) + 1) * (d : ℝ) := by
      field_simp; ring
    linarith
  have hsum_le := Finset.sum_le_sum hstep
  have htele : ∑ j ∈ Finset.Icc 1 K,
      (Real.log ((d : ℝ) * ((j : ℝ) + 1) + 1) - Real.log ((d : ℝ) * (j : ℝ) + 1)) =
      Real.log ((d : ℝ) * ((K : ℝ) + 1) + 1) - Real.log ((d : ℝ) + 1) := by
    clear hstep hsum_le
    induction K with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one, sub_self]
      have : Finset.Icc 1 0 = ∅ := rfl
      rw [this, Finset.sum_empty]
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      push_cast
      ring
  rw [htele, ← Real.log_div (by positivity) (by positivity)] at hsum_le
  exact hsum_le

/--
Levine and O'Sullivan [LeOS77] proved $R < 4$, and Abbott [Ab87] proved $2.064 < R$.
-/
theorem erdos_876.variants.recip_sum_bounds : 2.064 < maxRecipSum ∧ maxRecipSum < 4 := by
  classical
  set S_set : Set ℝ := {s : ℝ | ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
    HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s}
  have hS_bdd : BddAbove S_set := by
    refine ⟨398 / 100, ?_⟩
    rintro s ⟨A, _, hs, hhas⟩
    obtain ⟨_, hle⟩ := ssf_summable_and_tsum_le hs
    rw [← hhas.tsum_eq]
    exact hle
  -- Base set F₀ = {1, 2, 4, 8}
  let F₀ : Finset ℕ := {1, 2, 4, 8}
  have hF₀_ssf : IsSubsetSumFree (F₀ : Set ℕ) := by
    intro a ha
    simp only [F₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · refine ⟨by omega, ?_⟩
      rintro ⟨S, hS, hsum⟩
      have hSe : S = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hlt : x < 1 := (hS hx).2
        have hxF : x ∈ ({1, 2, 4, 8} : Set ℕ) := by simpa [F₀] using (hS hx).1
        rcases hxF with rfl | rfl | rfl | rfl <;> omega
      rw [hSe, Finset.sum_empty] at hsum; omega
    · refine ⟨by omega, ?_⟩
      rintro ⟨S, hS, hsum⟩
      have hSsub : S ⊆ ({1} : Finset ℕ) := by
        intro x hx
        have hlt : x < 2 := (hS hx).2
        have hxF : x ∈ ({1, 2, 4, 8} : Set ℕ) := by simpa [F₀] using (hS hx).1
        rcases hxF with rfl | rfl | rfl | rfl
        · simp
        · omega
        · omega
        · omega
      have hle : ∑ x ∈ S, x ≤ ∑ x ∈ ({1} : Finset ℕ), x := Finset.sum_le_sum_of_subset hSsub
      simp only [Finset.sum_singleton] at hle
      omega
    · refine ⟨by omega, ?_⟩
      rintro ⟨S, hS, hsum⟩
      have hSsub : S ⊆ ({1, 2} : Finset ℕ) := by
        intro x hx
        have hlt : x < 4 := (hS hx).2
        have hxF : x ∈ ({1, 2, 4, 8} : Set ℕ) := by simpa [F₀] using (hS hx).1
        rcases hxF with rfl | rfl | rfl | rfl
        · simp
        · simp
        · omega
        · omega
      have hle : ∑ x ∈ S, x ≤ ∑ x ∈ ({1, 2} : Finset ℕ), x := Finset.sum_le_sum_of_subset hSsub
      have h3 : ∑ x ∈ ({1, 2} : Finset ℕ), x = 3 := by decide
      omega
    · refine ⟨by omega, ?_⟩
      rintro ⟨S, hS, hsum⟩
      have hSsub : S ⊆ ({1, 2, 4} : Finset ℕ) := by
        intro x hx
        have hlt : x < 8 := (hS hx).2
        have hxF : x ∈ ({1, 2, 4, 8} : Set ℕ) := by simpa [F₀] using (hS hx).1
        rcases hxF with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · omega
      have hle : ∑ x ∈ S, x ≤ ∑ x ∈ ({1, 2, 4} : Finset ℕ), x := Finset.sum_le_sum_of_subset hSsub
      have h7 : ∑ x ∈ ({1, 2, 4} : Finset ℕ), x = 7 := by decide
      omega
  -- Layer 1: t₁ = 8, d₁ = 24, K₁ = 55
  have hσ₀ : ∑ x ∈ F₀, x = 15 := by decide
  obtain ⟨hdisj₁, hF₁_ssf⟩ := ap_extension_ssf F₀ hF₀_ssf 8 (by omega)
  let B₁ : Finset ℕ := (Finset.Icc 1 55).image (fun j => 24 * j + 1)
  have hB₁_eq : (Finset.Icc 1 ((8 + 2) * (8 + 2 + 1) / 2)).image
      (fun j => ((∑ x ∈ F₀, x) + 1 + 8) * j + 1) = B₁ := by
    simp only [hσ₀, B₁]
  rw [hB₁_eq] at hdisj₁ hF₁_ssf
  let F₁ : Finset ℕ := F₀ ∪ B₁
  have hinj1 : Function.Injective (fun j : ℕ => 24 * j + 1) := by
    intro i j h; dsimp only at h; omega
  have hσ₁ : ∑ x ∈ F₁, x = 37030 := by
    rw [Finset.sum_union hdisj₁, hσ₀]
    have hB₁_sum : ∑ x ∈ B₁, x = 37015 := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj1 h), Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
      have htri55 : ∑ j ∈ Finset.Icc 1 55, j = 1540 := by decide
      rw [htri55]; norm_num
    omega
  -- Layer 2: t₂ = 6000, d₂ = 43031, K₂ = 18015003
  obtain ⟨hdisj₂, hF₂_ssf⟩ := ap_extension_ssf F₁ hF₁_ssf 6000 (by omega)
  let B₂ : Finset ℕ := (Finset.Icc 1 18015003).image (fun j => 43031 * j + 1)
  have hB₂_eq : (Finset.Icc 1 ((6000 + 2) * (6000 + 2 + 1) / 2)).image
      (fun j => ((∑ x ∈ F₁, x) + 1 + 6000) * j + 1) = B₂ := by
    simp only [hσ₁, B₂]
  rw [hB₂_eq] at hdisj₂ hF₂_ssf
  let F₂ : Finset ℕ := F₁ ∪ B₂
  -- Lower bound reciprocal sum of F₂
  have hR₀ : ∑ x ∈ F₀, (1 : ℝ) / (x : ℕ) = 15 / 8 := by
    simp only [F₀]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hR₁_part : (1886569 : ℝ) / 10000000 ≤ ∑ x ∈ B₁, (1 : ℝ) / (x : ℕ) := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj1 h)]
    have hterm : ∀ j ∈ Finset.Icc 1 55,
        ((10000000 / (24 * j + 1) : ℕ) : ℝ) / 10000000 ≤ (1 : ℝ) / ((24 * j + 1 : ℕ) : ℝ) := by
      intro j _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : (10000000 / (24 * j + 1)) * (24 * j + 1) ≤ 10000000 :=
        Nat.div_mul_le_self 10000000 (24 * j + 1)
      have hr : (((10000000 / (24 * j + 1)) * (24 * j + 1) : ℕ) : ℝ) ≤ 10000000 := by
        exact_mod_cast hnat
      push_cast at hr ⊢
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.sum_div] at hsum1
    have hnat_sum : 1886569 ≤ ∑ j ∈ Finset.Icc 1 55, (10000000 / (24 * j + 1)) := by decide
    have hnat_sum_r : (1886569 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 55, ((10000000 / (24 * j + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat_sum
    have hdiv : (1886569 : ℝ) / 10000000 ≤
        (∑ j ∈ Finset.Icc 1 55, ((10000000 / (24 * j + 1) : ℕ) : ℝ)) / 10000000 :=
      div_le_div_of_nonneg_right hnat_sum_r (by positivity)
    exact hdiv.trans hsum1
  have hR₂_part : (24 * 0.6931471803 : ℝ) / 43031 < ∑ x ∈ B₂, (1 : ℝ) / (x : ℕ) := by
    have hinj2 : Function.Injective (fun j : ℕ => 43031 * j + 1) := by
      intro i j h; dsimp only at h; omega
    rw [Finset.sum_image (fun _ _ _ _ h => hinj2 h)]
    have hlog_lb := ap_recip_sum_ge_log 43031 18015003 (by omega)
    have hcast_eq : ∑ j ∈ Finset.Icc (1 : ℕ) 18015003, (1 : ℝ) / ((43031 : ℝ) * (j : ℝ) + 1) =
        ∑ j ∈ Finset.Icc (1 : ℕ) 18015003, (1 : ℝ) / ((43031 * j + 1 : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _; push_cast; rfl
    rw [← hcast_eq]
    have h2pow : (2 : ℝ) ^ 24 ≤ ((43031 : ℝ) * ((18015003 : ℝ) + 1) + 1) / ((43031 : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]; norm_num
    have hlog24 : 24 * Real.log 2 ≤
        Real.log (((43031 : ℝ) * ((18015003 : ℝ) + 1) + 1) / ((43031 : ℝ) + 1)) := by
      have h := Real.log_le_log (by positivity) h2pow
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hdiv1 : (24 * 0.6931471803 : ℝ) / 43031 <
        Real.log (((43031 : ℝ) * ((18015003 : ℝ) + 1) + 1) / ((43031 : ℝ) + 1)) / 43031 := by
      apply div_lt_div_of_pos_right _ (by positivity)
      linarith
    exact lt_of_lt_of_le hdiv1 hlog_lb
  have hF₂_recip : (2.064 : ℝ) < ∑ x ∈ F₂, (1 : ℝ) / (x : ℕ) := by
    have hsum2 : ∑ x ∈ F₂, (1 : ℝ) / (x : ℕ) =
        (∑ x ∈ F₀, (1 : ℝ) / (x : ℕ)) + (∑ x ∈ B₁, (1 : ℝ) / (x : ℕ)) +
        (∑ x ∈ B₂, (1 : ℝ) / (x : ℕ)) := by
      simp only [F₂, F₁, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁]
    rw [hsum2, hR₀]
    linarith
  obtain ⟨hA_inf, hA_ssf, s, hs_ge, hs_has⟩ := geom_tail_ssf F₂ hF₂_ssf
  have hs_mem : s ∈ S_set := ⟨_, hA_inf, hA_ssf, hs_has⟩
  have hS_ne : S_set.Nonempty := ⟨s, hs_mem⟩
  constructor
  · exact lt_of_lt_of_le (lt_of_lt_of_le hF₂_recip hs_ge) (le_csSup hS_bdd hs_mem)
  · exact lt_of_le_of_lt (csSup_le hS_ne (fun x hx => by
      rcases hx with ⟨A, _, hAssf, hhas⟩
      obtain ⟨_, hle⟩ := ssf_summable_and_tsum_le hAssf
      rw [← hhas.tsum_eq]
      exact hle)) (by norm_num)

/-! ## Section 3: Deshouillers–Erdős–Melfi constructions (`dem_ratio` and `dem_polynomial`) -/

private lemma nat_nth_range_strictMono {a : ℕ → ℕ} (ha : StrictMono a) :
    (Set.range a).Infinite ∧ ∀ k : ℕ, Nat.nth (· ∈ Set.range a) k = a k := by
  classical
  refine ⟨Set.infinite_range_of_injective ha.injective, fun k => ?_⟩
  have hcount : Nat.count (· ∈ Set.range a) (a k) = k := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range (a k)).filter (· ∈ Set.range a) = (Finset.range k).image a := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hm, ⟨j, rfl⟩⟩
        exact ⟨j, ha.lt_iff_lt.mp hm, rfl⟩
      · rintro ⟨j, hjk, rfl⟩
        exact ⟨ha hjk, ⟨j, rfl⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ ha.injective, Finset.card_range]
  have hmem : a k ∈ Set.range a := ⟨k, rfl⟩
  have := Nat.nth_count (p := (· ∈ Set.range a)) hmem
  rwa [hcount] at this

/-- Fractional-part criterion for a strictly increasing sequence to be subset-sum-free:
if `{a_k · θ}` is positive, strictly decreasing, and all finite sums are `< 1`, then `range a`
is subset-sum-free. -/
private lemma ssf_of_fract_decreasing_sum_lt_one {θ : ℝ} {a : ℕ → ℕ}
    (ha : StrictMono a) (hpos : 0 < a 0)
    (hfr_pos : ∀ k, 0 < Int.fract ((a k : ℝ) * θ))
    (hfr_anti : StrictAnti (fun k => Int.fract ((a k : ℝ) * θ)))
    (hfr_sum : ∀ I : Finset ℕ, ∑ i ∈ I, Int.fract ((a i : ℝ) * θ) < 1) :
    IsSubsetSumFree (Set.range a) := by
  classical
  rintro _ ⟨n, rfl⟩
  have han_pos : 0 < a n := lt_of_lt_of_le hpos (ha.monotone (Nat.zero_le n))
  refine ⟨han_pos, ?_⟩
  rintro ⟨S, hS, hsum⟩
  set I : Finset ℕ := (Finset.range n).filter (fun i => a i ∈ S)
  have hS_eq : S = I.image a := by
    ext x
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hxS
      have h1 := hS hxS
      rcases h1.1 with ⟨i, rfl⟩
      exact ⟨i, ⟨ha.lt_iff_lt.mp h1.2, hxS⟩, rfl⟩
    · rintro ⟨i, ⟨_, hiS⟩, rfl⟩
      exact hiS
  have hI_ne : I.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hS_eq, hempty, Finset.image_empty, Finset.sum_empty] at hsum
    omega
  obtain ⟨i₀, hi₀⟩ := hI_ne
  have hi₀_lt : i₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1
  have hlt1 : Int.fract ((a n : ℝ) * θ) < Int.fract ((a i₀ : ℝ) * θ) := hfr_anti hi₀_lt
  have hle_sum : Int.fract ((a i₀ : ℝ) * θ) ≤ ∑ i ∈ I, Int.fract ((a i : ℝ) * θ) :=
    Finset.single_le_sum (fun i _ => (hfr_pos i).le) hi₀
  have hsum_lt1 : ∑ i ∈ I, Int.fract ((a i : ℝ) * θ) < 1 := hfr_sum I
  have hsum_nat : a n = ∑ i ∈ I, a i := by
    rw [hsum, hS_eq, Finset.sum_image (fun _ _ _ _ h => ha.injective h)]
  have hsum_real : (a n : ℝ) * θ = ∑ i ∈ I, (a i : ℝ) * θ := by
    have : (a n : ℝ) = ∑ i ∈ I, (a i : ℝ) := by exact_mod_cast hsum_nat
    rw [this, Finset.sum_mul]
  have hdecomp_i : ∀ i : ℕ, (a i : ℝ) * θ = (⌊(a i : ℝ) * θ⌋ : ℝ) + Int.fract ((a i : ℝ) * θ) :=
    fun i => (Int.floor_add_fract ((a i : ℝ) * θ)).symm
  have hdecomp_n : (a n : ℝ) * θ = (⌊(a n : ℝ) * θ⌋ : ℝ) + Int.fract ((a n : ℝ) * θ) :=
    hdecomp_i n
  rw [hdecomp_n] at hsum_real
  have hsum_decomp : ∑ i ∈ I, (a i : ℝ) * θ =
      (∑ i ∈ I, (⌊(a i : ℝ) * θ⌋ : ℝ)) + ∑ i ∈ I, Int.fract ((a i : ℝ) * θ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hdecomp_i i)
  rw [hsum_decomp] at hsum_real
  set z : ℤ := ⌊(a n : ℝ) * θ⌋ - ∑ i ∈ I, ⌊(a i : ℝ) * θ⌋
  have hz_eq : (z : ℝ) = (∑ i ∈ I, Int.fract ((a i : ℝ) * θ)) - Int.fract ((a n : ℝ) * θ) := by
    simp only [z, Int.cast_sub, Int.cast_sum]
    linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
  have hz_lt1 : (z : ℝ) < 1 := by linarith [hfr_pos n]
  have hz_int_pos : (0 : ℤ) < z := by exact_mod_cast hz_pos
  have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_int_pos
  linarith

/-- The golden ratio conjugate `φ = (√5 - 1) / 2`. -/
private noncomputable def golden : ℝ := (Real.sqrt 5 - 1) / 2

private lemma golden_sq : golden ^ 2 + golden = 1 := by
  simp only [golden]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma golden_pos : 0 < golden := by
  simp only [golden]
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma golden_lt_one : golden < 1 := by
  simp only [golden]
  have h3 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma fib_golden_identity (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) * golden - (Nat.fib n : ℝ) = (-1 : ℝ) ^ n * golden ^ (n + 1) := by
  suffices h : ∀ m : ℕ,
      ((Nat.fib (m + 1) : ℝ) * golden - (Nat.fib m : ℝ) = (-1 : ℝ) ^ m * golden ^ (m + 1)) ∧
      ((Nat.fib (m + 2) : ℝ) * golden - (Nat.fib (m + 1) : ℝ) =
        (-1 : ℝ) ^ (m + 1) * golden ^ (m + 2)) from (h n).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp [Nat.fib_zero, Nat.fib_one]
    · simp only [Nat.zero_add, Nat.fib_one, Nat.fib_two, Nat.cast_one, pow_one]
      have hsq := golden_sq
      linarith
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec1 : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    have hrec2 : (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    have hsq := golden_sq
    calc (Nat.fib (k + 3) : ℝ) * golden - (Nat.fib (k + 2) : ℝ)
        = ((Nat.fib (k + 1) : ℝ) * golden - (Nat.fib k : ℝ)) +
          ((Nat.fib (k + 2) : ℝ) * golden - (Nat.fib (k + 1) : ℝ)) := by rw [hrec1, hrec2]; ring
      _ = (-1 : ℝ) ^ k * golden ^ (k + 1) + (-1 : ℝ) ^ (k + 1) * golden ^ (k + 2) := by
          rw [ih.1, ih.2]
      _ = (-1 : ℝ) ^ k * golden ^ (k + 1) * (1 - golden) := by ring
      _ = (-1 : ℝ) ^ k * golden ^ (k + 1) * golden ^ 2 := by
          have : 1 - golden = golden ^ 2 := by linarith
          rw [this]
      _ = (-1 : ℝ) ^ (k + 2) * golden ^ (k + 3) := by ring

private lemma fib_mul_golden_pow_le_one (n : ℕ) :
    (Nat.fib n : ℝ) * golden ^ n ≤ 1 := by
  suffices h : ∀ m : ℕ,
      (Nat.fib m : ℝ) * golden ^ m ≤ 1 ∧ (Nat.fib (m + 1) : ℝ) * golden ^ (m + 1) ≤ 1 from (h n).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp [Nat.fib_zero]
    · simp [Nat.fib_one, golden_lt_one.le]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    have hsq := golden_sq
    have hgp := golden_pos
    calc (Nat.fib (k + 2) : ℝ) * golden ^ (k + 2)
        = ((Nat.fib k : ℝ) * golden ^ k) * golden ^ 2 +
          ((Nat.fib (k + 1) : ℝ) * golden ^ (k + 1)) * golden := by rw [hrec]; ring
      _ ≤ 1 * golden ^ 2 + 1 * golden := by
          nlinarith [ih.1, ih.2, sq_nonneg golden]
      _ = 1 := by linarith

private lemma fib_coprime (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := by
  induction n with
  | zero => simp [Nat.fib_zero, Nat.fib_one]
  | succ k ih =>
    rw [Nat.fib_add_two]
    exact Nat.coprime_add_self_right.mpr ih.symm

private lemma fib_odd_ge (r : ℕ) : r + 1 ≤ Nat.fib (2 * r + 1) := by
  induction r with
  | zero => simp [Nat.fib_one]
  | succ k ih =>
    have h1 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.fib_add_two]
    have h2 : 1 ≤ Nat.fib (2 * k + 2) := Nat.fib_pos.mpr (by omega)
    omega

private lemma fib_odd_step (r : ℕ) : Nat.fib (2 * (r + 1) + 1) ≤ 3 * Nat.fib (2 * r + 1) := by
  have h1 : Nat.fib (2 * (r + 1) + 1) = Nat.fib (2 * r + 1) + Nat.fib (2 * r + 2) := by
    have : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
    rw [this, Nat.fib_add_two]
  have h2 : Nat.fib (2 * r + 2) = Nat.fib (2 * r) + Nat.fib (2 * r + 1) := Nat.fib_add_two
  have h3 : Nat.fib (2 * r) ≤ Nat.fib (2 * r + 1) := Nat.fib_mono (by omega)
  omega

/-- Elementary Fibonacci discrepancy lemma: every interval `[N, N + 6 / (v - u))` contains an
integer `a` with `{a · φ} ∈ (u, v)`. -/
private lemma fib_golden_density (N : ℕ) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ a : ℕ, N ≤ a ∧ (a : ℝ) < (N : ℝ) + 6 / (v - u) ∧
      u < Int.fract ((a : ℝ) * golden) ∧ Int.fract ((a : ℝ) * golden) < v := by
  classical
  have hL : 0 < v - u := by linarith
  have hex : ∃ r : ℕ, 2 / (v - u) ≤ (Nat.fib (2 * r + 1) : ℝ) := by
    refine ⟨Nat.ceil (2 / (v - u)), ?_⟩
    have h1 : 2 / (v - u) ≤ (Nat.ceil (2 / (v - u)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / (v - u)) : ℝ) + 1 ≤ (Nat.fib (2 * Nat.ceil (2 / (v - u)) + 1) : ℝ) := by
      exact_mod_cast fib_odd_ge (Nat.ceil (2 / (v - u)))
    linarith
  set r : ℕ := Nat.find hex
  have hr_ge : 2 / (v - u) ≤ (Nat.fib (2 * r + 1) : ℝ) := Nat.find_spec hex
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hr_ge
    simp only [mul_zero, zero_add, Nat.fib_one, Nat.cast_one] at hr_ge
    have : 2 ≤ v - u := by
      have := (div_le_iff₀ hL).mp hr_ge
      linarith
    linarith
  have hr_prev : (Nat.fib (2 * (r - 1) + 1) : ℝ) < 2 / (v - u) := by
    have hnot := Nat.find_min hex (by omega : r - 1 < r)
    exact lt_of_not_ge hnot
  set q : ℕ := Nat.fib (2 * r + 1)
  set p : ℕ := Nat.fib (2 * r)
  have hq_pos : 0 < q := Nat.fib_pos.mpr (by omega)
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq_lt : (q : ℝ) < 6 / (v - u) := by
    have hstep := fib_odd_step (r - 1)
    have hr_sub : r - 1 + 1 = r := by omega
    rw [hr_sub] at hstep
    have hstep_r : (q : ℝ) ≤ 3 * (Nat.fib (2 * (r - 1) + 1) : ℝ) := by exact_mod_cast hstep
    have h3 : 3 * (2 / (v - u)) = 6 / (v - u) := by ring
    linarith
  have h2q_le : 2 / (q : ℝ) ≤ v - u := by
    rw [div_le_iff₀ hq_pos_r]
    have := (div_le_iff₀ hL).mp hr_ge
    linarith
  -- Golden ratio identity at 2*r
  have hgid : (q : ℝ) * golden - (p : ℝ) = golden ^ (2 * r + 1) := by
    have h := fib_golden_identity (2 * r)
    have hneg : (-1 : ℝ) ^ (2 * r) = 1 := by
      rw [pow_mul]; norm_num
    rwa [hneg, one_mul] at h
  have hgp_le : golden ^ (2 * r + 1) ≤ 1 / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos_r]
    have h := fib_mul_golden_pow_le_one (2 * r + 1)
    linarith
  -- Choose t : ℤ so α + t / q ∈ (u, u + 1 / q]
  set α : ℝ := Int.fract ((N : ℝ) * golden)
  set t : ℤ := ⌊(u - α) * (q : ℝ)⌋ + 1
  have ht_lo : u < α + (t : ℝ) / (q : ℝ) := by
    have h1 : (u - α) * (q : ℝ) < (t : ℝ) := by
      simp only [t, Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one _
    have h2 : u - α < (t : ℝ) / (q : ℝ) := (lt_div_iff₀ hq_pos_r).mpr h1
    linarith
  have ht_hi : α + (t : ℝ) / (q : ℝ) ≤ u + 1 / (q : ℝ) := by
    have h1 : (t : ℝ) ≤ (u - α) * (q : ℝ) + 1 := by
      simp only [t, Int.cast_add, Int.cast_one]
      linarith [Int.floor_le ((u - α) * (q : ℝ))]
    have h2 : (t : ℝ) / (q : ℝ) ≤ u - α + 1 / (q : ℝ) := by
      rw [div_le_iff₀ hq_pos_r]
      have : (u - α + 1 / (q : ℝ)) * (q : ℝ) = (u - α) * (q : ℝ) + 1 := by field_simp
      linarith
    linarith
  -- Solve k * p ≡ t (mod q) with 0 ≤ k < q using Bézout's identity
  have hcop : Nat.Coprime p q := fib_coprime (2 * r)
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    have h := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  set x : ℤ := t * Nat.gcdA p q
  have hq_int_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
  set k : ℕ := (x % (q : ℤ)).toNat
  have hmod_nn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x hq_int_pos.ne'
  have hmod_lt : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x hq_int_pos
  have hk_cast : (k : ℤ) = x % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
  have hk_lt_q : k < q := by exact_mod_cast (hk_cast ▸ hmod_lt)
  set m : ℤ := -((p : ℤ) * (x / (q : ℤ)) + t * Nat.gcdB p q)
  have hcong : (k : ℤ) * (p : ℤ) = t + m * (q : ℤ) := by
    have hdivmod : (q : ℤ) * (x / (q : ℤ)) + x % (q : ℤ) = x := Int.mul_ediv_add_emod x (q : ℤ)
    have htx : (p : ℤ) * x + (q : ℤ) * (t * Nat.gcdB p q) = t := by
      have hmul := congrArg (t * ·) hbez
      have hxdef : x = t * Nat.gcdA p q := rfl
      linarith
    simp only [m, hk_cast]
    nlinarith [hdivmod, htx]
  -- Define a = N + k and verify all properties
  set δ_k : ℝ := ((k : ℝ) / (q : ℝ)) * golden ^ (2 * r + 1)
  set y : ℝ := α + (t : ℝ) / (q : ℝ) + δ_k
  have hδ_nn : 0 ≤ δ_k := mul_nonneg (by positivity) (pow_nonneg golden_pos.le _)
  have hδ_lt : δ_k < 1 / (q : ℝ) := by
    have hk_div_lt : (k : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos_r).mpr (by exact_mod_cast hk_lt_q)
    have hgp_pos : 0 < golden ^ (2 * r + 1) := pow_pos golden_pos _
    calc δ_k = ((k : ℝ) / (q : ℝ)) * golden ^ (2 * r + 1) := rfl
      _ < 1 * golden ^ (2 * r + 1) := mul_lt_mul_of_pos_right hk_div_lt hgp_pos
      _ = golden ^ (2 * r + 1) := one_mul _
      _ ≤ 1 / (q : ℝ) := hgp_le
  have hy_gt_u : u < y := by linarith
  have hy_lt_v : y < v := by
    have h12 : 1 / (q : ℝ) + 1 / (q : ℝ) = 2 / (q : ℝ) := by ring
    linarith
  have heq_a : ((N + k : ℕ) : ℝ) * golden = ((⌊(N : ℝ) * golden⌋ + m : ℤ) : ℝ) + y := by
    have hN_dec : (N : ℝ) * golden = (⌊(N : ℝ) * golden⌋ : ℝ) + α :=
      (Int.floor_add_fract ((N : ℝ) * golden)).symm
    have hkp_r : (k : ℝ) * (p : ℝ) = (t : ℝ) + (m : ℝ) * (q : ℝ) := by exact_mod_cast hcong
    have hkg : (k : ℝ) * golden = ((k : ℝ) * (p : ℝ)) / (q : ℝ) + δ_k := by
      simp only [δ_k]
      have hmul_q : (k : ℝ) * golden * (q : ℝ) = (k : ℝ) * (p : ℝ) + (k : ℝ) * golden ^ (2 * r + 1) := by
        nlinarith [hgid]
      field_simp
      linarith
    calc ((N + k : ℕ) : ℝ) * golden
        = (N : ℝ) * golden + (k : ℝ) * golden := by push_cast; ring
      _ = ((⌊(N : ℝ) * golden⌋ : ℝ) + α) + (((k : ℝ) * (p : ℝ)) / (q : ℝ) + δ_k) :=
          congrArg₂ (· + ·) hN_dec hkg
      _ = ((⌊(N : ℝ) * golden⌋ : ℝ) + α) + (((t : ℝ) + (m : ℝ) * (q : ℝ)) / (q : ℝ) + δ_k) := by
          rw [hkp_r]
      _ = ((⌊(N : ℝ) * golden⌋ + m : ℤ) : ℝ) + y := by
          simp only [y, Int.cast_add]
          field_simp
          ring
  have hfract_a : Int.fract (((N + k : ℕ) : ℝ) * golden) = y := by
    rw [heq_a, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  refine ⟨N + k, Nat.le_add_right N k, ?_, ?_, ?_⟩
  · push_cast
    have hk_lt_r : (k : ℝ) < (q : ℝ) := by exact_mod_cast hk_lt_q
    linarith
  · rw [hfract_a]; exact hy_gt_u
  · rw [hfract_a]; exact hy_lt_v

/--
Deshouillers, Erdős and Melfi [DEM99, Theorem 3] constructed an infinite sum-free set with
$a_{n+1}/a_n\to 1$.
-/
theorem erdos_876.variants.dem_ratio :
    ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
      Tendsto (fun k : ℕ ↦ (Nat.nth (· ∈ A) (k + 1) : ℝ) / (Nat.nth (· ∈ A) k : ℝ))
        atTop (nhds 1) := by
  let u : ℕ → ℝ := fun k => 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))
  let M : ℕ → ℕ := fun k => 10 * (k + 1) ^ 5
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k => by simp only [u]; positivity
  have hu_lt1 : ∀ k : ℕ, u k < 1 := by
    intro k
    simp only [u]
    rw [div_lt_one (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hu_diff : ∀ k : ℕ, u k - u (k + 1) =
      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
    intro k
    simp only [u]
    push_cast
    field_simp
    ring
  have hu_anti : ∀ k : ℕ, u (k + 1) < u k := by
    intro k
    have := hu_diff k
    have hpos : (0 : ℝ) < 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by positivity
    linarith
  let a : ℕ → ℕ := fun k =>
    Classical.choose (fib_golden_density (M k) (hu_pos (k + 1)) (hu_anti k) (hu_lt1 k))
  have ha_spec : ∀ k : ℕ, M k ≤ a k ∧ (a k : ℝ) < (M k : ℝ) + 6 / (u k - u (k + 1)) ∧
      u (k + 1) < Int.fract ((a k : ℝ) * golden) ∧ Int.fract ((a k : ℝ) * golden) < u k :=
    fun k => Classical.choose_spec
      (fib_golden_density (M k) (hu_pos (k + 1)) (hu_anti k) (hu_lt1 k))
  have hwindow : ∀ k : ℕ, (a k : ℝ) < (M (k + 1) : ℝ) := by
    intro k
    have h1 := (ha_spec k).2.1
    rw [hu_diff k] at h1
    have hdiv : 6 / (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))) =
        6 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by field_simp
    rw [hdiv] at h1
    have hgap : (M k : ℝ) + 6 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) ≤ (M (k + 1) : ℝ) := by
      simp only [M]
      push_cast
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hdiff : 10 * ((k : ℝ) + 1 + 1) ^ 5 -
          (10 * ((k : ℝ) + 1) ^ 5 + 6 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) =
          50 * (k : ℝ) ^ 4 + 294 * (k : ℝ) ^ 3 + 664 * (k : ℝ) ^ 2 + 684 * (k : ℝ) + 274 := by
        ring
      have hnn : 0 ≤ 50 * (k : ℝ) ^ 4 + 294 * (k : ℝ) ^ 3 + 664 * (k : ℝ) ^ 2 + 684 * (k : ℝ) + 274 := by
        positivity
      linarith
    linarith
  have ha_strict : StrictMono a := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    have h1 : (a k : ℝ) < (M (k + 1) : ℝ) := hwindow k
    have h2 : (M (k + 1) : ℝ) ≤ (a (k + 1) : ℝ) := by exact_mod_cast (ha_spec (k + 1)).1
    exact_mod_cast (lt_of_lt_of_le h1 h2)
  have hfr_anti : StrictAnti (fun k => Int.fract ((a k : ℝ) * golden)) := by
    refine strictAnti_nat_of_succ_lt (fun k => ?_)
    exact lt_trans (ha_spec (k + 1)).2.2.2 (ha_spec k).2.2.1
  have hu_sum_lt1 : ∀ I : Finset ℕ, ∑ i ∈ I, Int.fract ((a i : ℝ) * golden) < 1 := by
    intro I
    set K : ℕ := I.sup id + 1
    have hI_sub : I ⊆ Finset.range K := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have h1 : ∑ i ∈ I, Int.fract ((a i : ℝ) * golden) ≤ ∑ i ∈ I, u i :=
      Finset.sum_le_sum (fun i _ => (ha_spec i).2.2.2.le)
    have h2 : ∑ i ∈ I, u i ≤ ∑ i ∈ Finset.range K, u i :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub (fun i _ _ => (hu_pos i).le)
    have htele : ∀ n : ℕ, ∑ i ∈ Finset.range n, u i = 1 / 2 - 1 / (2 * ((n : ℝ) + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [u]
        push_cast
        field_simp
        ring
    have h3 : ∑ i ∈ Finset.range K, u i < 1 := by
      rw [htele K]
      have : (0 : ℝ) < 1 / (2 * ((K : ℝ) + 1)) := by positivity
      linarith
    linarith
  have hssf : IsSubsetSumFree (Set.range a) :=
    ssf_of_fract_decreasing_sum_lt_one ha_strict
      (lt_of_lt_of_le (by norm_num : 0 < M 0) (ha_spec 0).1)
      (fun k => lt_trans (hu_pos (k + 1)) (ha_spec k).2.2.1)
      hfr_anti hu_sum_lt1
  obtain ⟨hinf, hnth⟩ := nat_nth_range_strictMono ha_strict
  refine ⟨Set.range a, hinf, hssf, ?_⟩
  simp_rw [hnth]
  -- Squeeze: 1 ≤ a (k + 1) / a k ≤ (M (k + 1) + 6*(k+2)*(k+3)*(k+4)) / M k → 1
  let upper : ℕ → ℝ := fun k =>
    (10 * ((k : ℝ) + 2) ^ 5 + 6 * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) /
    (10 * ((k : ℝ) + 1) ^ 5)
  have hupper_tendsto : Tendsto upper atTop (nhds 1) := by
    have hrew : ∀ k : ℕ, upper k =
        (1 + 1 / ((k : ℝ) + 1)) ^ 5 +
        (6 / 10) * (1 + 1 / ((k : ℝ) + 1)) * (1 + 2 / ((k : ℝ) + 1)) *
          (1 + 3 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) ^ 2 := by
      intro k
      simp only [upper]
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      field_simp
      ring
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2inv : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) := by
      have h := hinv.const_mul 2
      rw [mul_zero] at h
      refine h.congr (fun k => by ring)
    have h3inv : Tendsto (fun k : ℕ => (3 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) := by
      have h := hinv.const_mul 3
      rw [mul_zero] at h
      refine h.congr (fun k => by ring)
    have hp1 : Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ 5) atTop (nhds ((1 + 0) ^ 5)) :=
      (tendsto_const_nhds.add hinv).pow 5
    have hp2 : Tendsto (fun k : ℕ =>
        (6 / 10 : ℝ) * (1 + 1 / ((k : ℝ) + 1)) * (1 + 2 / ((k : ℝ) + 1)) *
          (1 + 3 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) ^ 2)
        atTop (nhds ((6 / 10 : ℝ) * (1 + 0) * (1 + 0) * (1 + 0) * 0 ^ 2)) :=
      ((((tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)).mul
        (tendsto_const_nhds.add h2inv)).mul (tendsto_const_nhds.add h3inv)).mul (hinv.pow 2))
    have hsum := hp1.add hp2
    have hsum1 : Tendsto (fun k : ℕ =>
        (1 + 1 / ((k : ℝ) + 1)) ^ 5 +
        (6 / 10 : ℝ) * (1 + 1 / ((k : ℝ) + 1)) * (1 + 2 / ((k : ℝ) + 1)) *
          (1 + 3 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) ^ 2)
        atTop (nhds 1) := by
      convert hsum using 1
      norm_num
    exact hsum1.congr (fun k => (hrew k).symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto ?_ ?_
  · intro k
    have hak_pos : (0 : ℝ) < (a k : ℝ) := by
      have hpow1 : 1 ≤ (k + 1) ^ 5 := one_le_pow₀ (by omega)
      have h10 : 10 ≤ M k := by simp only [M]; omega
      have : 10 ≤ a k := le_trans h10 (ha_spec k).1
      exact_mod_cast (by omega : 0 < a k)
    rw [one_le_div hak_pos]
    exact_mod_cast (ha_strict (Nat.lt_succ_self k)).le
  · intro k
    have hMk_pos : (0 : ℝ) < (M k : ℝ) := by simp only [M]; positivity
    have hak_ge : (M k : ℝ) ≤ (a k : ℝ) := by exact_mod_cast (ha_spec k).1
    have hak1_lt : (a (k + 1) : ℝ) ≤
        10 * ((k : ℝ) + 2) ^ 5 + 6 * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) := by
      have h1 := (ha_spec (k + 1)).2.1
      rw [hu_diff (k + 1)] at h1
      have hdiv : 6 / (1 / ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 2) *
          (((k + 1 : ℕ) : ℝ) + 3))) =
          6 * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) := by
        push_cast; field_simp; ring
      have hMk1 : (M (k + 1) : ℝ) = 10 * ((k : ℝ) + 2) ^ 5 := by
        simp only [M]; push_cast; ring
      linarith
    have hMk_eq : (M k : ℝ) = 10 * ((k : ℝ) + 1) ^ 5 := by simp only [M]; push_cast; ring
    simp only [upper, ← hMk_eq]
    calc (a (k + 1) : ℝ) / (a k : ℝ)
        ≤ (a (k + 1) : ℝ) / (M k : ℝ) := div_le_div_of_nonneg_left (by positivity) hMk_pos hak_ge
      _ ≤ (10 * ((k : ℝ) + 2) ^ 5 + 6 * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) / (M k : ℝ) :=
          div_le_div_of_nonneg_right hak1_lt hMk_pos.le

/--
Deshouillers, Erdős and Melfi [DEM99, Theorem 4] proved that for every $\delta > 0$ there is an
infinite sum-free set with $a_n \ll n^{3 + \delta}$.
-/
theorem erdos_876.variants.dem_polynomial (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
      ∃ C : ℝ, ∀ k : ℕ, (Nat.nth (· ∈ A) k : ℝ) ≤ C * ((k : ℝ) + 1) ^ (3 + δ) := by
  have hsum_base : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum_shift : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ (1 + δ))⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr hsum_base
    simpa only [Nat.cast_add, Nat.cast_one] using h
  set S : ℝ := ∑' k : ℕ, (((k : ℝ) + 1) ^ (1 + δ))⁻¹
  have hS_ge1 : 1 ≤ S := by
    have h0 := hsum_shift.le_tsum 0 (fun _ _ => by positivity)
    simpa using h0
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  set c : ℝ := 1 / (2 * S)
  have hc_pos : 0 < c := by positivity
  let u : ℕ → ℝ := fun k => c * (((k : ℝ) + 1) ^ (1 + δ))⁻¹
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k => by simp only [u]; positivity
  have hu_lt1 : ∀ k : ℕ, u k < 1 := by
    intro k
    have h1 : (((k : ℝ) + 1) ^ (1 + δ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    have h2 : c ≤ 1 / 2 := by
      simp only [c]
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    simp only [u]
    nlinarith
  have hu_gap : ∀ k : ℕ, c / (2 ^ (1 + δ) * ((k : ℝ) + 1) ^ (2 + δ)) ≤ u k - u (k + 1) := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hrat_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [one_le_div hk1]; linarith
    have hrpow_ge : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (1 + δ) := by
      calc ((k : ℝ) + 2) / ((k : ℝ) + 1)
          = (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (1 + δ) :=
            Real.rpow_le_rpow_of_exponent_le hrat_ge1 (by linarith)
    have hrpow_div : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (1 + δ) =
        ((k : ℝ) + 2) ^ (1 + δ) / ((k : ℝ) + 1) ^ (1 + δ) :=
      Real.div_rpow hk2.le hk1.le (1 + δ)
    have hdiff_inv : (((k : ℝ) + 2) ^ (1 + δ) * ((k : ℝ) + 1))⁻¹ ≤
        (((k : ℝ) + 1) ^ (1 + δ))⁻¹ - (((k : ℝ) + 2) ^ (1 + δ))⁻¹ := by
      have h1 : 1 / ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ (1 + δ) / ((k : ℝ) + 1) ^ (1 + δ) - 1 := by
        rw [← hrpow_div]
        have : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by field_simp; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.rpow_pos_of_pos hk2 (1 + δ)).le)
      have hL : (((k : ℝ) + 2) ^ (1 + δ))⁻¹ * (1 / ((k : ℝ) + 1)) =
          (((k : ℝ) + 2) ^ (1 + δ) * ((k : ℝ) + 1))⁻¹ := by
        rw [one_div, ← mul_inv]
      have hR : (((k : ℝ) + 2) ^ (1 + δ))⁻¹ * (((k : ℝ) + 2) ^ (1 + δ) / ((k : ℝ) + 1) ^ (1 + δ) - 1) =
          (((k : ℝ) + 1) ^ (1 + δ))⁻¹ - (((k : ℝ) + 2) ^ (1 + δ))⁻¹ := by
        have h2pos : ((k : ℝ) + 2) ^ (1 + δ) ≠ 0 := (Real.rpow_pos_of_pos hk2 (1 + δ)).ne'
        field_simp
      linarith
    have hk2_le : ((k : ℝ) + 2) ^ (1 + δ) ≤ 2 ^ (1 + δ) * ((k : ℝ) + 1) ^ (1 + δ) := by
      rw [← Real.mul_rpow two_pos.le hk1.le]
      exact Real.rpow_le_rpow hk2.le (by linarith) (by linarith)
    have hden_le : ((k : ℝ) + 2) ^ (1 + δ) * ((k : ℝ) + 1) ≤
        2 ^ (1 + δ) * ((k : ℝ) + 1) ^ (2 + δ) := by
      have hpow_add : ((k : ℝ) + 1) ^ (2 + δ) = ((k : ℝ) + 1) ^ (1 + δ) * ((k : ℝ) + 1) := by
        have : (2 + δ : ℝ) = (1 + δ) + 1 := by ring
        rw [this, Real.rpow_add hk1, Real.rpow_one]
      rw [hpow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk2_le hk1.le
    have hinv_ge : (2 ^ (1 + δ) * ((k : ℝ) + 1) ^ (2 + δ))⁻¹ ≤
        (((k : ℝ) + 2) ^ (1 + δ) * ((k : ℝ) + 1))⁻¹ :=
      inv_anti₀ (by positivity) hden_le
    have hmul_c := mul_le_mul_of_nonneg_left (hinv_ge.trans hdiff_inv) hc_pos.le
    simp only [u, div_eq_mul_inv]
    have hcast2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast2]
    linarith
  have hu_anti : ∀ k : ℕ, u (k + 1) < u k := by
    intro k
    have hgap := hu_gap k
    have hpos : (0 : ℝ) < c / (2 ^ (1 + δ) * ((k : ℝ) + 1) ^ (2 + δ)) := by positivity
    linarith
  -- Construct `a : ℕ → ℕ` recursively using `fib_golden_density`
  let step : ℕ → ℕ → ℕ := fun k prev =>
    Classical.choose (fib_golden_density (prev + 1) (hu_pos (k + 1)) (hu_anti k) (hu_lt1 k))
  let a : ℕ → ℕ := fun k => Nat.rec (step 0 0) (fun m prev => step (m + 1) prev) k
  have ha_zero : a 0 = step 0 0 := rfl
  have ha_succ : ∀ m : ℕ, a (m + 1) = step (m + 1) (a m) := fun _ => rfl
  have hstep_spec : ∀ (k prev : ℕ), prev + 1 ≤ step k prev ∧
      (step k prev : ℝ) < ((prev + 1 : ℕ) : ℝ) + 6 / (u k - u (k + 1)) ∧
      u (k + 1) < Int.fract ((step k prev : ℝ) * golden) ∧
      Int.fract ((step k prev : ℝ) * golden) < u k :=
    fun k prev => Classical.choose_spec
      (fib_golden_density (prev + 1) (hu_pos (k + 1)) (hu_anti k) (hu_lt1 k))
  have ha_strict : StrictMono a := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    rw [ha_succ]
    have h := (hstep_spec (k + 1) (a k)).1
    omega
  have ha_fract : ∀ k : ℕ, u (k + 1) < Int.fract ((Nat.cast (a k) : ℝ) * golden) ∧
      Int.fract ((Nat.cast (a k) : ℝ) * golden) < u k := by
    intro k
    cases k with
    | zero => rw [ha_zero]; exact ⟨(hstep_spec 0 0).2.2.1, (hstep_spec 0 0).2.2.2⟩
    | succ m => rw [ha_succ]; exact ⟨(hstep_spec (m + 1) (a m)).2.2.1, (hstep_spec (m + 1) (a m)).2.2.2⟩
  have hfr_anti : StrictAnti (fun k : ℕ => Int.fract ((Nat.cast (a k) : ℝ) * golden)) := by
    refine strictAnti_nat_of_succ_lt (fun k => ?_)
    exact lt_trans (ha_fract (k + 1)).2 (ha_fract k).1
  have hu_sum_lt1 : ∀ I : Finset ℕ, ∑ i ∈ I, Int.fract ((Nat.cast (a i) : ℝ) * golden) < 1 := by
    intro I
    have h1 : ∑ i ∈ I, Int.fract ((Nat.cast (a i) : ℝ) * golden) ≤ ∑ i ∈ I, u i :=
      Finset.sum_le_sum (fun i _ => (ha_fract i).2.le)
    have h2 : ∑ i ∈ I, u i = c * ∑ i ∈ I, (((i : ℝ) + 1) ^ (1 + δ))⁻¹ := by
      simp only [u, ← Finset.mul_sum]
    have h3 : ∑ i ∈ I, (((i : ℝ) + 1) ^ (1 + δ))⁻¹ ≤ S :=
      hsum_shift.sum_le_tsum I (fun _ _ => by positivity)
    have h4 : c * S = 1 / 2 := by simp only [c]; field_simp
    have h5 : c * ∑ i ∈ I, (((i : ℝ) + 1) ^ (1 + δ))⁻¹ ≤ 1 / 2 := by
      calc c * ∑ i ∈ I, (((i : ℝ) + 1) ^ (1 + δ))⁻¹ ≤ c * S := mul_le_mul_of_nonneg_left h3 hc_pos.le
        _ = 1 / 2 := h4
    linarith
  have hssf : IsSubsetSumFree (Set.range a) :=
    ssf_of_fract_decreasing_sum_lt_one ha_strict
      (by rw [ha_zero]; have := (hstep_spec 0 0).1; omega)
      (fun k => lt_trans (hu_pos (k + 1)) (ha_fract k).1)
      hfr_anti hu_sum_lt1
  obtain ⟨hinf, hnth⟩ := nat_nth_range_strictMono ha_strict
  set C₁ : ℝ := 1 + 6 * 2 ^ (1 + δ) / c
  have hC₁_pos : 0 < C₁ := by positivity
  have hstep_bound : ∀ k : ℕ, 1 + 6 / (u k - u (k + 1)) ≤ C₁ * ((k : ℝ) + 1) ^ (2 + δ) := by
    intro k
    have hgap := hu_gap k
    have hpos_rhs : 0 < c / (2 ^ (1 + δ) * ((k : ℝ) + 1) ^ (2 + δ)) := by positivity
    have hdiv_le : 6 / (u k - u (k + 1)) ≤ (6 * 2 ^ (1 + δ) / c) * ((k : ℝ) + 1) ^ (2 + δ) := by
      have h1 : 6 / (u k - u (k + 1)) ≤ 6 / (c / (2 ^ (1 + δ) * ((k : ℝ) + 1) ^ (2 + δ))) :=
        div_le_div_of_nonneg_left (by norm_num) hpos_rhs hgap
      have h2 : 6 / (c / (2 ^ (1 + δ) * ((k : ℝ) + 1) ^ (2 + δ))) =
          (6 * 2 ^ (1 + δ) / c) * ((k : ℝ) + 1) ^ (2 + δ) := by field_simp
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (2 + δ) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    simp only [C₁]
    linarith
  have ha_sum_bound : ∀ k : ℕ,
      (Nat.cast (a k) : ℝ) ≤ C₁ * ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) ^ (2 + δ) := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_one, ha_zero]
      have h0 := (hstep_spec 0 0).2.1
      have hb := hstep_bound 0
      simp only [Nat.cast_zero, zero_add, Nat.cast_one] at h0 hb ⊢
      linarith
    | succ m ih =>
      rw [ha_succ, Finset.sum_range_succ, mul_add]
      have h1 := (hstep_spec (m + 1) (a m)).2.1
      have hb := hstep_bound (m + 1)
      push_cast at h1 hb ⊢
      linarith
  refine ⟨Set.range a, hinf, hssf, C₁, fun k => ?_⟩
  rw [hnth k]
  refine (ha_sum_bound k).trans ?_
  have hsum_le : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) ^ (2 + δ) ≤
      ((k : ℝ) + 1) ^ (3 + δ) := by
    have hpt : ∀ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) ^ (2 + δ) ≤ ((k : ℝ) + 1) ^ (2 + δ) := by
      intro j hj
      have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hpow_eq : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ (2 + δ) = ((k : ℝ) + 1) ^ (3 + δ) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ (2 + δ)
          = ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (2 + δ) := by push_cast; rw [Real.rpow_one]
        _ = ((k : ℝ) + 1) ^ (1 + (2 + δ)) := (Real.rpow_add hk1 1 (2 + δ)).symm
        _ = ((k : ℝ) + 1) ^ (3 + δ) := by congr 1; ring
    linarith
  exact mul_le_mul_of_nonneg_left hsum_le hC₁_pos.le

end Erdos876
