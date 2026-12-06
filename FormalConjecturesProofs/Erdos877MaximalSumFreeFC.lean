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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import FormalConjecturesProofs.Erdos792FC

/-!
# Erdős Problem 877 — Maximal Sum-Free Subsets of `{1, …, n}`

Clean-room proofs of:
- `Erdos877.erdos_877.variants.cameron_erdos` (Cameron–Erdős 1990):
  `∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) / 4) < fm n`.
- `Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown` (Balogh–Liu–Sharifzadeh–Treglown 2015):
  `Tendsto (fun n : ℕ ↦ logb 2 (fm n) / n) atTop (nhds (1 / 4))`.
-/

set_option autoImplicit false

@[expose] public section

open Filter Asymptotics Real

namespace Erdos877

/-- `A` is a maximal sum-free subset of `{1, …, n}`. -/
def IsMaximalSumFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ IsSumFree (A : Set ℕ) ∧
    ∀ B ⊆ Finset.Icc 1 n, IsSumFree (B : Set ℕ) → A ⊆ B → A = B

open scoped Classical in
/-- `fm n` counts the number of maximal sum-free subsets $A\subseteq\{1,\ldots,n\}$. -/
noncomputable def fm (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsMaximalSumFree n A).card

/-! ### Part 1: Cameron–Erdős Lower Bound -/

private lemma exists_maximal_sumFree_superset {n : ℕ} {A₀ : Finset ℕ}
    (hA₀_sub : A₀ ⊆ Finset.Icc 1 n) (hA₀_sf : IsSumFree (A₀ : Set ℕ)) :
    ∃ I : Finset ℕ, A₀ ⊆ I ∧ IsMaximalSumFree n I := by
  classical
  let ℱ := (Finset.Icc 1 n).powerset.filter (fun B ↦ A₀ ⊆ B ∧ IsSumFree (B : Set ℕ))
  have hℱ_ne : ℱ.Nonempty := ⟨A₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hA₀_sub, Finset.Subset.refl _, hA₀_sf⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image ℱ Finset.card hℱ_ne
  rcases Finset.mem_filter.mp hI_mem with ⟨hI_pow, hA₀_I, hI_sf⟩
  refine ⟨I, hA₀_I, Finset.mem_powerset.mp hI_pow, hI_sf, ?_⟩
  intro B hB_sub hB_sf hIB
  have hB_mem : B ∈ ℱ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hB_sub, Finset.Subset.trans hA₀_I hIB, hB_sf⟩
  exact Finset.eq_of_subset_of_card_le hIB (hI_max B hB_mem)

private def upperOdds (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter (fun x ↦ Odd x ∧ m / 2 < x ∧ x < m)

private lemma upperOdds_eq_image (k : ℕ) :
    upperOdds (2 * k) =
      (Finset.range (k / 2)).image (fun i ↦ 2 * ((k + 1) / 2) + 1 + 2 * i) := by
  ext x
  simp only [upperOdds, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨t, rfl⟩, hgt, hlt⟩
    refine ⟨t - (k + 1) / 2, ?_, ?_⟩ <;> omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ⟨(k + 1) / 2 + i, by omega⟩, by omega, by omega⟩

private lemma card_upperOdds_even (k : ℕ) : (upperOdds (2 * k)).card = k / 2 := by
  rw [upperOdds_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_range (k / 2)
  · intro i j hij; dsimp at hij; omega

private def ceSeed (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  insert m (S ∪ (upperOdds m \ S).image (fun x ↦ m - x))

private lemma ceSeed_sub {n m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ n) {S : Finset ℕ}
    (hS : S ⊆ upperOdds m) : ceSeed m S ⊆ Finset.Icc 1 n := by
  intro a ha
  simp only [ceSeed, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_sdiff] at ha
  rcases ha with rfl | haS | ⟨x, ⟨hxU, _⟩, rfl⟩
  · exact Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩
  · have hxU := Finset.mem_filter.mp (hS haS)
    have hI := Finset.mem_Icc.mp hxU.1
    exact Finset.mem_Icc.mpr ⟨hI.1, le_trans hI.2 hm_le⟩
  · have hxU := Finset.mem_filter.mp hxU
    have hI := Finset.mem_Icc.mp hxU.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma ceSeed_isSumFree {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ upperOdds (2 * k)) : IsSumFree ((ceSeed (2 * k) S : Finset ℕ) : Set ℕ) := by
  rw [isSumFree_iff]
  intro a ha b hb hab
  simp only [Finset.mem_coe, ceSeed, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_sdiff] at ha hb hab
  have mem_odd : ∀ y, (y ∈ S ∨ ∃ x, (x ∈ upperOdds (2 * k) ∧ x ∉ S) ∧ 2 * k - x = y) →
      Odd y ∧ y < 2 * k ∧ 1 ≤ y := by
    rintro y (hyS | ⟨x, ⟨hxU, _⟩, rfl⟩)
    · have h := Finset.mem_filter.mp (hS hyS)
      exact ⟨h.2.1, h.2.2.2, (Finset.mem_Icc.mp h.1).1⟩
    · have h := Finset.mem_filter.mp hxU
      rcases h.2.1 with ⟨t, ht⟩
      exact ⟨⟨k - t - 1, by omega⟩, by omega, by omega⟩
  rcases ha with rfl | ha'
  · rcases hb with rfl | hb'
    · rcases hab with h1 | hc'
      · omega
      · have := (mem_odd _ hc').2.1; omega
    · have hb_prop := mem_odd b hb'
      rcases hab with h1 | hc'
      · omega
      · have := (mem_odd _ hc').2.1; omega
  · have ha_prop := mem_odd a ha'
    rcases hb with rfl | hb'
    · rcases hab with h1 | hc'
      · omega
      · have := (mem_odd _ hc').2.1; omega
    · have hb_prop := mem_odd b hb'
      rcases hab with hsum | hc'
      · rcases ha' with haS | ⟨x, ⟨hxU, hxS⟩, rfl⟩
        · have haU := (Finset.mem_filter.mp (hS haS)).2.2
          rcases hb' with hbS | ⟨y, ⟨hyU, hyS⟩, rfl⟩
          · have hbU := (Finset.mem_filter.mp (hS hbS)).2.2
            omega
          · have hyU' := (Finset.mem_filter.mp hyU).2.2
            have heq : a = y := by omega
            exact hyS (heq ▸ haS)
        · have hxU' := (Finset.mem_filter.mp hxU).2.2
          rcases hb' with hbS | ⟨y, ⟨hyU, hyS⟩, rfl⟩
          · have hbU := (Finset.mem_filter.mp (hS hbS)).2.2
            have heq : b = x := by omega
            exact hxS (heq ▸ hbS)
          · have hyU' := (Finset.mem_filter.mp hyU).2.2
            omega
      · have hc_prop := mem_odd (a + b) hc'
        rcases ha_prop.1 with ⟨ta, hta⟩
        rcases hb_prop.1 with ⟨tb, htb⟩
        rcases hc_prop.1 with ⟨tc, htc⟩
        omega

private lemma ceSeed_recover_S {m : ℕ} {S I : Finset ℕ}
    (hS : S ⊆ upperOdds m) (hsub : ceSeed m S ⊆ I) (hsf : IsSumFree (I : Set ℕ)) :
    I ∩ upperOdds m = S := by
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hxI, hxU⟩
    by_contra hxS
    have hmI : m ∈ I := hsub (Finset.mem_insert_self m _)
    have hmxI : m - x ∈ I := hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩, rfl⟩)))
    have hx_lt : x < m := (Finset.mem_filter.mp hxU).2.2.2
    have hsum : (m - x) + x = m := by omega
    have hforb := (isSumFree_iff.mp hsf) (m - x) (Finset.mem_coe.mpr hmxI)
      x (Finset.mem_coe.mpr hxI)
    rw [hsum] at hforb
    exact hforb (Finset.mem_coe.mpr hmI)
  · intro hxS
    exact ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hxS)), hS hxS⟩

private def goodStep2 (m : ℕ) : Finset (Finset ℕ) :=
  (upperOdds m).powerset.filter (fun S ↦
    ∃ x ∈ upperOdds m, x + 2 ∈ upperOdds m ∧ x ∉ S ∧ x + 2 ∈ S)

private lemma card_goodStep2_ge (k : ℕ) :
    2 ^ (k / 2) ≤ (goodStep2 (2 * k)).card + (k / 2 + 1) := by
  set U := upperOdds (2 * k)
  set q := k / 2
  set u₀ := 2 * ((k + 1) / 2) + 1
  set bad := U.powerset.filter (fun S ↦
    ¬ ∃ x ∈ U, x + 2 ∈ U ∧ x ∉ S ∧ x + 2 ∈ S)
  have hpart : (goodStep2 (2 * k)).card + bad.card = U.powerset.card := by
    have hdisj : Disjoint (goodStep2 (2 * k)) bad := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : goodStep2 (2 * k) ∪ bad = U.powerset := by
      ext S
      simp only [goodStep2, bad, U, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hp : ∃ x ∈ upperOdds (2 * k), x + 2 ∈ upperOdds (2 * k) ∧ x ∉ S ∧ x + 2 ∈ S
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, hp⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hUcard : U.card = q := card_upperOdds_even k
  have hpow : U.powerset.card = 2 ^ q := by rw [Finset.card_powerset, hUcard]
  have hbad_le : bad.card ≤ q + 1 := by
    let P : ℕ → Finset ℕ := fun t ↦ (Finset.range t).image (fun i ↦ u₀ + 2 * i)
    have hbad_sub : bad ⊆ (Finset.range (q + 1)).image P := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hSU, hnobad⟩
      push Not at hnobad
      have hScard_le : S.card ≤ q := hUcard ▸ Finset.card_le_card hSU
      refine Finset.mem_image.mpr ⟨S.card, Finset.mem_range.mpr (by omega), ?_⟩
      have hdown : ∀ j, j < q → u₀ + 2 * j ∈ S → ∀ i ≤ j, u₀ + 2 * i ∈ S := by
        intro j hj hmem i hij
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
        induction d with
        | zero => simpa using hmem
        | succ d ih =>
          have hstep : u₀ + 2 * (i + d) ∈ S := by
            have h1 : u₀ + 2 * (i + d) ∈ U := by
              change u₀ + 2 * (i + d) ∈ upperOdds (2 * k)
              rw [upperOdds_eq_image]
              exact Finset.mem_image.mpr ⟨i + d, Finset.mem_range.mpr (by omega), rfl⟩
            have h2 : u₀ + 2 * (i + d) + 2 ∈ U := by
              change u₀ + 2 * (i + d) + 2 ∈ upperOdds (2 * k)
              rw [upperOdds_eq_image]
              refine Finset.mem_image.mpr ⟨i + d + 1, Finset.mem_range.mpr (by omega), ?_⟩
              omega
            by_contra hnot
            have hnext : u₀ + 2 * (i + d) + 2 ∉ S := hnobad _ h1 h2 hnot
            have heq : u₀ + 2 * (i + d) + 2 = u₀ + 2 * (i + (d + 1)) := by omega
            rw [heq] at hnext
            exact hnext hmem
          exact ih (by omega) hstep (by omega)
      have hS_sub_P : S ⊆ P S.card := by
        intro x hxS
        have hxU : x ∈ upperOdds (2 * k) := hSU hxS
        rw [upperOdds_eq_image, Finset.mem_image] at hxU
        rcases hxU with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        have hj_lt : j < S.card := by
          by_contra hge
          have hsub : P (j + 1) ⊆ S := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
            exact hdown j hj hxS i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          have hPc : (P (j + 1)).card = j + 1 := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
          have := Finset.card_le_card hsub
          omega
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩
      have hPcard : (P S.card).card = S.card := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
      exact (Finset.eq_of_subset_of_card_le hS_sub_P (by omega)).symm
    calc bad.card ≤ ((Finset.range (q + 1)).image P).card := Finset.card_le_card hbad_sub
      _ ≤ (Finset.range (q + 1)).card := Finset.card_image_le
      _ = q + 1 := Finset.card_range (q + 1)
  omega

private lemma ceSeed_blocks_plus2 {m : ℕ} {S I : Finset ℕ}
    (hS : S ∈ goodStep2 m) (hsub : ceSeed m S ⊆ I) (hsf : IsSumFree (I : Set ℕ)) :
    m + 2 ∉ I := by
  rw [goodStep2, Finset.mem_filter] at hS
  rcases hS with ⟨_, x, hxU, hx2U, hxS, hx2S⟩
  have hmxI : m - x ∈ I := hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩, rfl⟩)))
  have hx2I : x + 2 ∈ I := hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx2S))
  have hx_lt : x < m := (Finset.mem_filter.mp hxU).2.2.2
  have hsum : (m - x) + (x + 2) = m + 2 := by omega
  intro hm2I
  have hforb := (isSumFree_iff.mp hsf) (m - x) (Finset.mem_coe.mpr hmxI)
    (x + 2) (Finset.mem_coe.mpr hx2I)
  rw [hsum] at hforb
  exact hforb (Finset.mem_coe.mpr hm2I)

private lemma fm_ge_cameron_erdos {n : ℕ} (hn : 40 ≤ n) :
    2 ^ (n / 4) + (2 ^ ((n / 2 - 1) / 2) - ((n / 2 - 1) / 2 + 1)) ≤ fm n := by
  classical
  set k₀ := n / 2
  set m₀ := 2 * k₀
  set k₁ := k₀ - 1
  set m₁ := 2 * k₁
  have hk₀_ge : 20 ≤ k₀ := by omega
  have hk₁_ge : 19 ≤ k₁ := by omega
  have hm₀_le : m₀ ≤ n := by omega
  have hm₁_le : m₁ ≤ n := by omega
  have hchoose : ∀ (m : ℕ) (S : Finset ℕ), 1 ≤ m → m ≤ n →
      Even m → S ⊆ upperOdds m →
      ∃ I : Finset ℕ, ceSeed m S ⊆ I ∧ IsMaximalSumFree n I := by
    intro m S hm1 hmn hmEv hS
    rcases hmEv with ⟨k, rfl⟩
    have h2k : k + k = 2 * k := by omega
    rw [h2k] at hS ⊢
    exact exists_maximal_sumFree_superset (ceSeed_sub (by omega) (by omega) hS)
      (ceSeed_isSumFree (by omega) hS)
  let ext₀ : Finset ℕ → Finset ℕ := fun S ↦
    if h : S ⊆ upperOdds m₀ then
      (hchoose m₀ S (by omega) hm₀_le ⟨k₀, by omega⟩ h).choose
    else ∅
  let ext₁ : Finset ℕ → Finset ℕ := fun S ↦
    if h : S ⊆ upperOdds m₁ then
      (hchoose m₁ S (by omega) hm₁_le ⟨k₁, by omega⟩ h).choose
    else ∅
  have hext₀_spec : ∀ S ∈ (upperOdds m₀).powerset,
      ceSeed m₀ S ⊆ ext₀ S ∧ IsMaximalSumFree n (ext₀ S) := by
    intro S hS
    have hsub : S ⊆ upperOdds m₀ := Finset.mem_powerset.mp hS
    simp only [ext₀, dite_eq_left, hsub]
    exact (hchoose m₀ S (by omega) hm₀_le ⟨k₀, by omega⟩ hsub).choose_spec
  have hext₁_spec : ∀ S ∈ goodStep2 m₁,
      ceSeed m₁ S ⊆ ext₁ S ∧ IsMaximalSumFree n (ext₁ S) := by
    intro S hS
    have hsub : S ⊆ upperOdds m₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    simp only [ext₁, dite_eq_left, hsub]
    exact (hchoose m₁ S (by omega) hm₁_le ⟨k₁, by omega⟩ hsub).choose_spec
  let ℱ₀ := (upperOdds m₀).powerset.image ext₀
  let ℱ₁ := (goodStep2 m₁).image ext₁
  let ℳ := (Finset.Icc 1 n).powerset.filter (fun A : Finset ℕ ↦ IsMaximalSumFree n A)
  have hℱ₀_sub : ℱ₀ ⊆ ℳ := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨S, hS, rfl⟩
    have hspec := hext₀_spec S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hspec.2.1, hspec.2⟩
  have hℱ₁_sub : ℱ₁ ⊆ ℳ := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨S, hS, rfl⟩
    have hspec := hext₁_spec S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hspec.2.1, hspec.2⟩
  have hdisj : Disjoint ℱ₀ ℱ₁ := by
    rw [Finset.disjoint_left]
    intro I hI₀ hI₁
    rcases Finset.mem_image.mp hI₀ with ⟨S₀, hS₀, rfl⟩
    rcases Finset.mem_image.mp hI₁ with ⟨S₁, hS₁, heq⟩
    have h0 := hext₀_spec S₀ hS₀
    have h1 := hext₁_spec S₁ hS₁
    have hm₀_mem : m₀ ∈ ext₀ S₀ := h0.1 (Finset.mem_insert_self m₀ _)
    have hm₁2 : m₁ + 2 = m₀ := by omega
    have hm₀_not : m₀ ∉ ext₁ S₁ := hm₁2 ▸ ceSeed_blocks_plus2 hS₁ h1.1 h1.2.2.1
    rw [heq] at hm₀_not
    exact hm₀_not hm₀_mem
  have hℱ₀_card : ℱ₀.card = 2 ^ (k₀ / 2) := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powerset, card_upperOdds_even k₀]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := hext₀_spec S₁ hS₁
      have h2 := hext₀_spec S₂ hS₂
      have r1 := ceSeed_recover_S (Finset.mem_powerset.mp hS₁) h1.1 h1.2.2.1
      have r2 := ceSeed_recover_S (Finset.mem_powerset.mp hS₂) h2.1 h2.2.2.1
      rw [← r1, heq, r2]
  have hℱ₁_card : ℱ₁.card = (goodStep2 m₁).card := by
    refine Finset.card_image_of_injOn (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
    have h1 := hext₁_spec S₁ hS₁
    have h2 := hext₁_spec S₂ hS₂
    have r1 := ceSeed_recover_S
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h1.1 h1.2.2.1
    have r2 := ceSeed_recover_S
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h2.1 h2.2.2.1
    rw [← r1, heq, r2]
  have hgood := card_goodStep2_ge k₁
  have hfm_ge : ℱ₀.card + ℱ₁.card ≤ fm n := by
    rw [fm, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hℱ₀_sub hℱ₁_sub)
  have hk₀_div : k₀ / 2 = n / 4 := by omega
  rw [hℱ₀_card, hℱ₁_card, hk₀_div] at hfm_ge
  change 2 ^ (n / 4) + (goodStep2 (2 * k₁)).card ≤ fm n at hfm_ge
  omega

/-- Cameron and Erdős [CaEr90] proved that $f_m(n)>2^{n/4}$. -/
theorem erdos_877.variants.cameron_erdos :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) / 4) < fm n := by
  filter_upwards [Filter.eventually_ge_atTop 40] with n hn
  have hfm := fm_ge_cameron_erdos hn
  set r := n / 4
  have hr : 10 ≤ r := by omega
  have h2r_gt_aux : ∀ m, 10 ≤ m → 4 * (m + 1) < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
  have h2r_gt : 4 * (r + 1) < 2 ^ r := h2r_gt_aux r hr
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  by_cases hrem : n % 4 ≤ 1
  · have hn_le : (n : ℝ) ≤ 4 * (r : ℝ) + 1 := by
      have : n ≤ 4 * r + 1 := by omega
      exact_mod_cast this
    have hk1 : (n / 2 - 1) / 2 = r - 1 := by omega
    rw [hk1] at hfm
    have h2r_half : 2 * 2 ^ (r - 1) = 2 ^ r := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    have hnat_lb : 3 * 2 ^ (r - 1) - r ≤ fm n := by omega
    have hreal_lb : (3 / 2 : ℝ) * (2 : ℝ) ^ r - (r : ℝ) ≤ (fm n : ℝ) := by
      have hcast : ((3 * 2 ^ (r - 1) : ℕ) : ℝ) ≤ (fm n : ℝ) + (r : ℝ) := by
        exact_mod_cast (show 3 * 2 ^ (r - 1) ≤ fm n + r by omega)
      have hhalf : (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r / 2 := by
        have h1 : (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
          exact_mod_cast h2r_half
        linarith
      push_cast at hcast
      rw [hhalf] at hcast
      linarith
    have hpow_le : (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (2 : ℝ) ^ ((r : ℝ) + 1 / 4) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    have hquarter : (2 : ℝ) ^ (1 / 4 : ℝ) < 5 / 4 := by
      have h1 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < (5 / 4 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 4 : ℝ),
        sq_nonneg ((2 : ℝ) ^ (1 / 4 : ℝ)), sq_nonneg ((2 : ℝ) ^ (1 / 4 : ℝ) - 5 / 4)]
    have hsplit : (2 : ℝ) ^ ((r : ℝ) + 1 / 4) = (2 : ℝ) ^ r * (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    have h2r_gtR : (4 : ℝ) * ((r : ℝ) + 1) < (2 : ℝ) ^ r := by exact_mod_cast h2r_gt
    nlinarith
  · have hn_le : (n : ℝ) ≤ 4 * (r : ℝ) + 3 := by
      have : n ≤ 4 * r + 3 := by omega
      exact_mod_cast this
    have hk1 : (n / 2 - 1) / 2 = r := by omega
    rw [hk1] at hfm
    have hreal_lb : (2 : ℝ) * (2 : ℝ) ^ r - ((r : ℝ) + 1) ≤ (fm n : ℝ) := by
      have hcast : ((2 ^ r + 2 ^ r : ℕ) : ℝ) ≤ (fm n : ℝ) + ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ r + 2 ^ r ≤ fm n + (r + 1) by omega)
      push_cast at hcast
      linarith
    have hpow_le : (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (2 : ℝ) ^ ((r : ℝ) + 3 / 4) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    have h3q : (2 : ℝ) ^ (3 / 4 : ℝ) < 7 / 4 := by
      have h1 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (7 / 4 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 4 : ℝ),
        sq_nonneg ((2 : ℝ) ^ (3 / 4 : ℝ)), sq_nonneg ((2 : ℝ) ^ (3 / 4 : ℝ) - 7 / 4)]
    have hsplit : (2 : ℝ) ^ ((r : ℝ) + 3 / 4) = (2 : ℝ) ^ r * (2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    have h2r_gtR : (4 : ℝ) * ((r : ℝ) + 1) < (2 : ℝ) ^ r := by exact_mod_cast h2r_gt
    nlinarith

/-! ### Part 2: Maximal Independent Set Bounds (Moon–Moser & Hujter–Tuza) -/

private def IsIndepOn {α : Type*} (adj : α → α → Prop) (V I : Finset α) : Prop :=
  I ⊆ V ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ adj u v

private def IsMaxIndepOn {α : Type*} (adj : α → α → Prop) (V I : Finset α) : Prop :=
  IsIndepOn adj V I ∧ ∀ v ∈ V, v ∉ I → ∃ u ∈ I, adj u v

private def TriangleFreeOn {α : Type*} (adj : α → α → Prop) (V : Finset α) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, adj a b → adj b c → ¬ adj a c

section GraphMIS

open scoped Classical

private noncomputable def misFinset {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (V : Finset α) : Finset (Finset α) :=
  V.powerset.filter (IsMaxIndepOn adj V)

private noncomputable def nbhdOn {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (V : Finset α) (u : α) : Finset α :=
  V.filter (fun v ↦ adj u v)

private noncomputable def closedNbhdOn {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (V : Finset α) (u : α) : Finset α :=
  V.filter (fun v ↦ v = u ∨ adj u v)

private lemma mem_misFinset {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} {V I : Finset α} :
    I ∈ misFinset adj V ↔ IsMaxIndepOn adj V I := by
  simp only [misFinset, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h ↦ ⟨h.1.1, h⟩⟩

private lemma mem_nbhdOn {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} {V : Finset α} {u v : α} :
    v ∈ nbhdOn adj V u ↔ v ∈ V ∧ adj u v := by
  simp only [nbhdOn, Finset.mem_filter]

private lemma mem_closedNbhdOn {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} {V : Finset α} {u v : α} :
    v ∈ closedNbhdOn adj V u ↔ v ∈ V ∧ (v = u ∨ adj u v) := by
  simp only [closedNbhdOn, Finset.mem_filter]

private lemma closedNbhdOn_subset {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} {V : Finset α} {u : α} :
    closedNbhdOn adj V u ⊆ V :=
  fun _ hv ↦ (mem_closedNbhdOn.mp hv).1

private lemma closedNbhdOn_eq_insert {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} {V : Finset α} {u : α} (hu : u ∈ V) :
    closedNbhdOn adj V u = insert u (nbhdOn adj V u) := by
  ext v
  simp only [mem_closedNbhdOn, mem_nbhdOn, Finset.mem_insert]
  constructor
  · rintro ⟨hvV, rfl | hadj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hvV, hadj⟩
  · rintro (rfl | ⟨hvV, hadj⟩)
    · exact ⟨hu, Or.inl rfl⟩
    · exact ⟨hvV, Or.inr hadj⟩

private lemma card_closedNbhdOn {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} (hirr : ∀ x, ¬ adj x x) {V : Finset α} {u : α} (hu : u ∈ V) :
    (closedNbhdOn adj V u).card = (nbhdOn adj V u).card + 1 := by
  rw [closedNbhdOn_eq_insert hu, Finset.card_insert_of_notMem]
  simp [mem_nbhdOn, hirr u]

private lemma misFinset_empty {α : Type*} [DecidableEq α] (adj : α → α → Prop) :
    (misFinset adj (∅ : Finset α)).card = 1 := by
  have h : misFinset adj (∅ : Finset α) = {∅} := by
    ext I
    simp only [mem_misFinset, IsMaxIndepOn, IsIndepOn, Finset.mem_singleton, Finset.subset_empty]
    constructor
    · exact fun h ↦ h.1.1
    · rintro rfl
      exact ⟨⟨rfl, fun u hu ↦ absurd hu (Finset.notMem_empty u)⟩,
        fun v hv ↦ absurd hv (Finset.notMem_empty v)⟩
  rw [h, Finset.card_singleton]

private lemma mis_delete_vertex_card {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} {V : Finset α} {u : α}
    {F : Finset (Finset α)} (hF : ∀ I ∈ F, IsMaxIndepOn adj V I ∧ u ∉ I) :
    F.card ≤ (misFinset adj (V.erase u)).card := by
  refine Finset.card_le_card (fun I hI ↦ ?_)
  rcases hF I hI with ⟨⟨⟨hIV, hind⟩, hmax⟩, huI⟩
  rw [mem_misFinset]
  have hIsub : I ⊆ V.erase u := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxu ↦ huI (hxu ▸ hx), hIV hx⟩
  refine ⟨⟨hIsub, hind⟩, ?_⟩
  intro v hv hvI
  exact hmax v (Finset.mem_of_mem_erase hv) hvI

private lemma mis_delete_superset_closedNbhd_card {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} {V W : Finset α} {u : α}
    (hNW : closedNbhdOn adj V u ⊆ W)
    {F : Finset (Finset α)}
    (hF : ∀ I ∈ F, IsMaxIndepOn adj V I ∧ u ∈ I ∧ ∀ w ∈ W, w ∈ I → w = u) :
    F.card ≤ (misFinset adj (V \ W)).card := by
  refine Finset.card_le_card_of_injOn (fun I ↦ I.erase u) ?_ ?_
  · intro I hI
    rcases hF I (Finset.mem_coe.mp hI) with ⟨⟨⟨hIV, hind⟩, hmax⟩, _, hIW⟩
    rw [Finset.mem_coe, mem_misFinset]
    have hsub : I.erase u ⊆ V \ W := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxu, hxI⟩
      exact Finset.mem_sdiff.mpr ⟨hIV hxI, fun hxW ↦ hxu (hIW x hxW hxI)⟩
    refine ⟨⟨hsub, fun x hx y hy ↦
      hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩, ?_⟩
    intro v hv hvI'
    rcases Finset.mem_sdiff.mp hv with ⟨hvV, hvW⟩
    have hvu : v ≠ u := by
      intro rfl
      exact hvW (hNW (mem_closedNbhdOn.mpr ⟨hvV, Or.inl rfl⟩))
    have hvI : v ∉ I := fun h ↦ hvI' (Finset.mem_erase.mpr ⟨hvu, h⟩)
    obtain ⟨w, hwI, hwv⟩ := hmax v hvV hvI
    have hwu : w ≠ u := by
      intro rfl
      exact hvW (hNW (mem_closedNbhdOn.mpr ⟨hvV, Or.inr hwv⟩))
    exact ⟨w, Finset.mem_erase.mpr ⟨hwu, hwI⟩, hwv⟩
  · intro I₁ hI₁ I₂ hI₂ heq
    dsimp only at heq
    have hu1 : u ∈ I₁ := (hF I₁ (Finset.mem_coe.mp hI₁)).2.1
    have hu2 : u ∈ I₂ := (hF I₂ (Finset.mem_coe.mp hI₂)).2.1
    rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, heq]

private lemma mis_containing_card_le {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} {V : Finset α} {u : α}
    {F : Finset (Finset α)} (hF : ∀ I ∈ F, IsMaxIndepOn adj V I ∧ u ∈ I) :
    F.card ≤ (misFinset adj (V \ closedNbhdOn adj V u)).card := by
  refine mis_delete_superset_closedNbhd_card (Finset.Subset.refl _) (fun I hI ↦ ?_)
  rcases hF I hI with ⟨hmax, huI⟩
  refine ⟨hmax, huI, fun w hwN hwI ↦ ?_⟩
  rcases (mem_closedNbhdOn.mp hwN).2 with rfl | huw
  · rfl
  · exact absurd huw (hmax.1.2 u huI w hwI)

private lemma nat_le_three_rpow_div3 (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ≤ (3 : ℝ) ^ ((k : ℝ) / 3) := by
  have hnat4 : ∀ m, 4 ≤ m → m ^ 3 ≤ 3 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h1 : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
        have hsq : 4 * m ^ 2 ≤ m ^ 3 := by nlinarith
        nlinarith
      calc (m + 1) ^ 3 ≤ 3 * m ^ 3 := h1
        _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (m + 1) := by ring
  have hnat : k ^ 3 ≤ 3 ^ k := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | hk4
    · norm_num
    · norm_num
    · norm_num
    · exact hnat4 k hk4
  have hpow : (k : ℝ) ^ (3 : ℕ) ≤ (3 : ℝ) ^ k := by exact_mod_cast hnat
  have hrhs_pow : ((3 : ℝ) ^ ((k : ℝ) / 3)) ^ (3 : ℕ) = (3 : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hdiv : (k : ℝ) / 3 * (3 : ℕ) = (k : ℝ) := by push_cast; ring
    rw [hdiv, Real.rpow_natCast]
  have hnonneg_r : (0 : ℝ) ≤ (3 : ℝ) ^ ((k : ℝ) / 3) := by positivity
  by_contra hlt
  push Not at hlt
  have hcube : ((3 : ℝ) ^ ((k : ℝ) / 3)) ^ (3 : ℕ) < (k : ℝ) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt hnonneg_r (by norm_num)
  linarith

/-- **Moon–Moser (1965)**: Every graph on `V` has at most `3 ^ (#V / 3)` maximal independent sets. -/
private lemma moon_moser {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x) :
    ∀ V : Finset α, ((misFinset adj V).card : ℝ) ≤ (3 : ℝ) ^ ((V.card : ℝ) / 3) := by
  intro V
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | h m ih =>
    rcases V.eq_empty_or_nonempty with rfl | hVne
    · simp only [Finset.card_empty] at hcard
      subst hcard
      rw [misFinset_empty]; norm_num
    · obtain ⟨u, huV, hu_min⟩ := Finset.exists_min_image V (fun x ↦ (nbhdOn adj V x).card) hVne
      set N := closedNbhdOn adj V u
      set d := (nbhdOn adj V u).card
      have hNcard : N.card = d + 1 := card_closedNbhdOn hirr huV
      have hcover : misFinset adj V ⊆ N.biUnion (fun w ↦ (misFinset adj V).filter (fun I ↦ w ∈ I)) := by
        intro I hI
        rw [Finset.mem_biUnion]
        by_cases huI : u ∈ I
        · exact ⟨u, mem_closedNbhdOn.mpr ⟨huV, Or.inl rfl⟩, Finset.mem_filter.mpr ⟨hI, huI⟩⟩
        · have hmax := (mem_misFinset.mp hI).2
          obtain ⟨w, hwI, hwu⟩ := hmax u huV huI
          have hwV : w ∈ V := (mem_misFinset.mp hI).1.1 hwI
          exact ⟨w, mem_closedNbhdOn.mpr ⟨hwV, Or.inr (hsym w u hwu)⟩,
            Finset.mem_filter.mpr ⟨hI, hwI⟩⟩
      have hsum_nat : (misFinset adj V).card ≤
          ∑ w ∈ N, ((misFinset adj V).filter (fun I ↦ w ∈ I)).card :=
        le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
      have hterm : ∀ w ∈ N,
          (((misFinset adj V).filter (fun I ↦ w ∈ I)).card : ℝ) ≤
            (3 : ℝ) ^ (((m : ℝ) - ((d + 1 : ℕ) : ℝ)) / 3) := by
        intro w hwN
        have hwV : w ∈ V := (mem_closedNbhdOn.mp hwN).1
        have hNw_sub : closedNbhdOn adj V w ⊆ V := closedNbhdOn_subset
        have hNw_card : d + 1 ≤ (closedNbhdOn adj V w).card := by
          rw [card_closedNbhdOn hirr hwV]
          exact Nat.add_le_add_right (hu_min w hwV) 1
        have hNw_le_m : (closedNbhdOn adj V w).card ≤ m :=
          hcard ▸ Finset.card_le_card hNw_sub
        have hsdiff_card : (V \ closedNbhdOn adj V w).card = m - (closedNbhdOn adj V w).card := by
          rw [Finset.card_sdiff_of_subset hNw_sub, hcard]
        have hsdiff_lt : (V \ closedNbhdOn adj V w).card < m := by omega
        have h1 : (((misFinset adj V).filter (fun I ↦ w ∈ I)).card : ℝ) ≤
            ((misFinset adj (V \ closedNbhdOn adj V w)).card : ℝ) := by
          exact_mod_cast mis_containing_card_le (adj := adj) (V := V) (u := w)
            (fun I hI ↦ ⟨mem_misFinset.mp (Finset.mem_filter.mp hI).1,
              (Finset.mem_filter.mp hI).2⟩)
        have h2 := ih (V \ closedNbhdOn adj V w).card hsdiff_lt (V \ closedNbhdOn adj V w) rfl
        have hle_exp : ((V \ closedNbhdOn adj V w).card : ℝ) / 3 ≤
            ((m : ℝ) - ((d + 1 : ℕ) : ℝ)) / 3 := by
          have hle_nat : (V \ closedNbhdOn adj V w).card + (d + 1) ≤ m := by omega
          have hle_R : ((V \ closedNbhdOn adj V w).card : ℝ) + ((d + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast hle_nat
          linarith
        exact le_trans (le_trans h1 h2) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp)
      have hsum_R : ((misFinset adj V).card : ℝ) ≤
          ((d + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (((m : ℝ) - ((d + 1 : ℕ) : ℝ)) / 3) := by
        calc ((misFinset adj V).card : ℝ)
            ≤ ∑ w ∈ N, (((misFinset adj V).filter (fun I ↦ w ∈ I)).card : ℝ) := by
              exact_mod_cast hsum_nat
          _ ≤ ∑ _w ∈ N, (3 : ℝ) ^ (((m : ℝ) - ((d + 1 : ℕ) : ℝ)) / 3) :=
              Finset.sum_le_sum hterm
          _ = (N.card : ℝ) * (3 : ℝ) ^ (((m : ℝ) - ((d + 1 : ℕ) : ℝ)) / 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((d + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (((m : ℝ) - ((d + 1 : ℕ) : ℝ)) / 3) := by
              rw [hNcard]
      have hfactor := nat_le_three_rpow_div3 (d + 1) (by omega)
      have hcomb : (3 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 3) *
          (3 : ℝ) ^ (((m : ℝ) - ((d + 1 : ℕ) : ℝ)) / 3) = (3 : ℝ) ^ ((m : ℝ) / 3) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; ring
      calc ((misFinset adj V).card : ℝ)
          ≤ ((d + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (((m : ℝ) - ((d + 1 : ℕ) : ℝ)) / 3) := hsum_R
        _ ≤ (3 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 3) *
              (3 : ℝ) ^ (((m : ℝ) - ((d + 1 : ℕ) : ℝ)) / 3) := by
            gcongr
        _ = (3 : ℝ) ^ ((m : ℝ) / 3) := hcomb

private lemma two_rpow_neg_half_add_quarter_le_one :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) + (2 : ℝ) ^ (-(2 : ℝ)) ≤ 1 := by
  have h1 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) ≤ (3 / 4 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hneg1 : -(1 / 2 : ℝ) * (2 : ℕ) = -((1 : ℕ) : ℝ) := by push_cast; ring
      rw [hneg1, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]
  linarith

/-- **Hujter–Tuza (1993)**: Every triangle-free graph on `V` has at most `2 ^ (#V / 2)`
maximal independent sets. -/
private lemma hujter_tuza {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x) :
    ∀ V : Finset α, TriangleFreeOn adj V →
      ((misFinset adj V).card : ℝ) ≤ (2 : ℝ) ^ ((V.card : ℝ) / 2) := by
  intro V htf
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | h m ih =>
    have htf_sub : ∀ W ⊆ V, TriangleFreeOn adj W :=
      fun W hWV a ha b hb c hc ↦ htf a (hWV ha) b (hWV hb) c (hWV hc)
    rcases V.eq_empty_or_nonempty with rfl | hVne
    · simp only [Finset.card_empty] at hcard
      subst hcard
      rw [misFinset_empty]; norm_num
    · by_cases hdeg0 : ∃ u ∈ V, (nbhdOn adj V u).card = 0
      · rcases hdeg0 with ⟨u, huV, hdu⟩
        have hN_eq : closedNbhdOn adj V u = {u} := by
          rw [closedNbhdOn_eq_insert huV, Finset.card_eq_zero.mp hdu]; rfl
        have h1 : (misFinset adj V).card ≤ (misFinset adj (V \ closedNbhdOn adj V u)).card := by
          refine mis_containing_card_le (fun I hI ↦ ⟨mem_misFinset.mp hI, ?_⟩)
          by_contra huI
          obtain ⟨w, hwI, hwu⟩ := (mem_misFinset.mp hI).2 u huV huI
          have hwV : w ∈ V := (mem_misFinset.mp hI).1.1 hwI
          have hwN : w ∈ nbhdOn adj V u := mem_nbhdOn.mpr ⟨hwV, hsym w u hwu⟩
          have : 0 < (nbhdOn adj V u).card := Finset.card_pos.mpr ⟨w, hwN⟩
          omega
        have hsc : (V \ closedNbhdOn adj V u).card = m - 1 := by
          rw [Finset.card_sdiff_of_subset closedNbhdOn_subset, hN_eq,
            Finset.card_singleton, hcard]
        have hlt : (V \ closedNbhdOn adj V u).card < m := by
          have : 1 ≤ m := hcard ▸ Finset.card_pos.mpr hVne
          omega
        have h2 := ih (V \ closedNbhdOn adj V u).card hlt
          (V \ closedNbhdOn adj V u) (htf_sub _ Finset.sdiff_subset) rfl
        calc ((misFinset adj V).card : ℝ)
            ≤ ((misFinset adj (V \ closedNbhdOn adj V u)).card : ℝ) := by exact_mod_cast h1
          _ ≤ (2 : ℝ) ^ (((V \ closedNbhdOn adj V u).card : ℝ) / 2) := h2
          _ ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have : (V \ closedNbhdOn adj V u).card ≤ m := by omega
              have : ((V \ closedNbhdOn adj V u).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
              linarith
      · by_cases hdeg1 : ∃ u ∈ V, (nbhdOn adj V u).card = 1
        · rcases hdeg1 with ⟨u, huV, hdu⟩
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdu
          have hwN : w ∈ nbhdOn adj V u := hw_eq ▸ Finset.mem_singleton_self w
          have hwV : w ∈ V := (mem_nbhdOn.mp hwN).1
          have huw : adj u w := (mem_nbhdOn.mp hwN).2
          have hwu_ne : u ≠ w := fun h ↦ hirr u (h ▸ huw)
          have hcov : misFinset adj V ⊆
              (misFinset adj V).filter (fun I ↦ u ∈ I) ∪
              (misFinset adj V).filter (fun I ↦ w ∈ I) := by
            intro I hI
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases huI : u ∈ I
            · exact Or.inl ⟨hI, huI⟩
            · obtain ⟨z, hzI, hzu⟩ := (mem_misFinset.mp hI).2 u huV huI
              have hzV : z ∈ V := (mem_misFinset.mp hI).1.1 hzI
              have hzN : z ∈ nbhdOn adj V u := mem_nbhdOn.mpr ⟨hzV, hsym z u hzu⟩
              rw [hw_eq, Finset.mem_singleton] at hzN
              exact Or.inr ⟨hI, hzN ▸ hzI⟩
          have hNu_card : (closedNbhdOn adj V u).card = 2 := by
            rw [card_closedNbhdOn hirr huV, hdu]
          have hNw_card : 2 ≤ (closedNbhdOn adj V w).card := by
            have hsub2 : ({u, w} : Finset α) ⊆ closedNbhdOn adj V w := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx
              · rw [hx]; exact mem_closedNbhdOn.mpr ⟨huV, Or.inr (hsym u w huw)⟩
              · rw [hx]; exact mem_closedNbhdOn.mpr ⟨hwV, Or.inl rfl⟩
            have hc2 : ({u, w} : Finset α).card = 2 := Finset.card_pair hwu_ne
            exact hc2 ▸ Finset.card_le_card hsub2
          have hm2 : 2 ≤ m := by
            have : (closedNbhdOn adj V u).card ≤ V.card :=
              Finset.card_le_card (closedNbhdOn_subset (u := u))
            omega
          have hb_u : (((misFinset adj V).filter (fun I ↦ u ∈ I)).card : ℝ) ≤
              (2 : ℝ) ^ (((m : ℝ) - 2) / 2) := by
            have h1 : (((misFinset adj V).filter (fun I ↦ u ∈ I)).card : ℝ) ≤
                ((misFinset adj (V \ closedNbhdOn adj V u)).card : ℝ) := by
              exact_mod_cast mis_containing_card_le (adj := adj) (V := V) (u := u)
                (fun I hI ↦ ⟨mem_misFinset.mp (Finset.mem_filter.mp hI).1,
                  (Finset.mem_filter.mp hI).2⟩)
            have hsc : (V \ closedNbhdOn adj V u).card = m - 2 := by
              rw [Finset.card_sdiff_of_subset closedNbhdOn_subset, hNu_card, hcard]
            have h2 := ih (V \ closedNbhdOn adj V u).card (by omega)
              (V \ closedNbhdOn adj V u) (htf_sub _ Finset.sdiff_subset) rfl
            have hexp : ((V \ closedNbhdOn adj V u).card : ℝ) / 2 = ((m : ℝ) - 2) / 2 := by
              rw [hsc, Nat.cast_sub hm2]; norm_num
            rw [hexp] at h2
            exact le_trans h1 h2
          have hb_w : (((misFinset adj V).filter (fun I ↦ w ∈ I)).card : ℝ) ≤
              (2 : ℝ) ^ (((m : ℝ) - 2) / 2) := by
            have h1 : (((misFinset adj V).filter (fun I ↦ w ∈ I)).card : ℝ) ≤
                ((misFinset adj (V \ closedNbhdOn adj V w)).card : ℝ) := by
              exact_mod_cast mis_containing_card_le (adj := adj) (V := V) (u := w)
                (fun I hI ↦ ⟨mem_misFinset.mp (Finset.mem_filter.mp hI).1,
                  (Finset.mem_filter.mp hI).2⟩)
            have hNw_le : (closedNbhdOn adj V w).card ≤ m :=
              hcard ▸ Finset.card_le_card (closedNbhdOn_subset (u := w))
            have hsc : (V \ closedNbhdOn adj V w).card = m - (closedNbhdOn adj V w).card := by
              rw [Finset.card_sdiff_of_subset closedNbhdOn_subset, hcard]
            have h2 := ih (V \ closedNbhdOn adj V w).card (by omega)
              (V \ closedNbhdOn adj V w) (htf_sub _ Finset.sdiff_subset) rfl
            have hexp : ((V \ closedNbhdOn adj V w).card : ℝ) / 2 ≤ ((m : ℝ) - 2) / 2 := by
              have hle : (V \ closedNbhdOn adj V w).card + 2 ≤ m := by omega
              have hleR : ((V \ closedNbhdOn adj V w).card : ℝ) + 2 ≤ (m : ℝ) := by
                exact_mod_cast hle
              linarith
            exact le_trans (le_trans h1 h2) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
          have htot_nat : (misFinset adj V).card ≤
              ((misFinset adj V).filter (fun I ↦ u ∈ I)).card +
              ((misFinset adj V).filter (fun I ↦ w ∈ I)).card :=
            le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
          have htot_R : ((misFinset adj V).card : ℝ) ≤
              2 * (2 : ℝ) ^ (((m : ℝ) - 2) / 2) := by
            have hcast : ((misFinset adj V).card : ℝ) ≤
                (((misFinset adj V).filter (fun I ↦ u ∈ I)).card : ℝ) +
                (((misFinset adj V).filter (fun I ↦ w ∈ I)).card : ℝ) := by
              exact_mod_cast htot_nat
            linarith
          have hpow : 2 * (2 : ℝ) ^ (((m : ℝ) - 2) / 2) = (2 : ℝ) ^ ((m : ℝ) / 2) := by
            conv_lhs => left; rw [← Real.rpow_one (2 : ℝ)]
            rw [← Real.rpow_add (by norm_num)]
            congr 1; ring
          linarith
        · by_cases hdeg3 : ∃ u ∈ V, 3 ≤ (nbhdOn adj V u).card
          · rcases hdeg3 with ⟨u, huV, hdu⟩
            have hNu_card : 4 ≤ (closedNbhdOn adj V u).card := by
              rw [card_closedNbhdOn hirr huV]; omega
            have hNu_le : (closedNbhdOn adj V u).card ≤ m :=
              hcard ▸ Finset.card_le_card (closedNbhdOn_subset (u := u))
            have hcov : misFinset adj V ⊆
                (misFinset adj V).filter (fun I ↦ u ∉ I) ∪
                (misFinset adj V).filter (fun I ↦ u ∈ I) := by
              intro I hI
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
              by_cases huI : u ∈ I
              · exact Or.inr ⟨hI, huI⟩
              · exact Or.inl ⟨hI, huI⟩
            have hb_out : (((misFinset adj V).filter (fun I ↦ u ∉ I)).card : ℝ) ≤
                (2 : ℝ) ^ (((m : ℝ) - 1) / 2) := by
              have h1 : (((misFinset adj V).filter (fun I ↦ u ∉ I)).card : ℝ) ≤
                  ((misFinset adj (V.erase u)).card : ℝ) := by
                exact_mod_cast mis_delete_vertex_card (adj := adj) (V := V) (u := u)
                  (fun I hI ↦ ⟨mem_misFinset.mp (Finset.mem_filter.mp hI).1,
                    (Finset.mem_filter.mp hI).2⟩)
              have hsc : (V.erase u).card = m - 1 := by
                rw [Finset.card_erase_of_mem huV, hcard]
              have h2 := ih (V.erase u).card (by omega)
                (V.erase u) (htf_sub _ (Finset.erase_subset u V)) rfl
              have hexp : ((V.erase u).card : ℝ) / 2 = ((m : ℝ) - 1) / 2 := by
                rw [hsc, Nat.cast_sub (by omega)]; norm_num
              rw [hexp] at h2
              exact le_trans h1 h2
            have hb_in : (((misFinset adj V).filter (fun I ↦ u ∈ I)).card : ℝ) ≤
                (2 : ℝ) ^ (((m : ℝ) - 4) / 2) := by
              have h1 : (((misFinset adj V).filter (fun I ↦ u ∈ I)).card : ℝ) ≤
                  ((misFinset adj (V \ closedNbhdOn adj V u)).card : ℝ) := by
                exact_mod_cast mis_containing_card_le (adj := adj) (V := V) (u := u)
                  (fun I hI ↦ ⟨mem_misFinset.mp (Finset.mem_filter.mp hI).1,
                    (Finset.mem_filter.mp hI).2⟩)
              have hsc : (V \ closedNbhdOn adj V u).card = m - (closedNbhdOn adj V u).card := by
                rw [Finset.card_sdiff_of_subset closedNbhdOn_subset, hcard]
              have h2 := ih (V \ closedNbhdOn adj V u).card (by omega)
                (V \ closedNbhdOn adj V u) (htf_sub _ Finset.sdiff_subset) rfl
              have hexp : ((V \ closedNbhdOn adj V u).card : ℝ) / 2 ≤ ((m : ℝ) - 4) / 2 := by
                have hle : (V \ closedNbhdOn adj V u).card + 4 ≤ m := by omega
                have hleR : ((V \ closedNbhdOn adj V u).card : ℝ) + 4 ≤ (m : ℝ) := by
                  exact_mod_cast hle
                linarith
              exact le_trans (le_trans h1 h2) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
            have htot_nat : (misFinset adj V).card ≤
                ((misFinset adj V).filter (fun I ↦ u ∉ I)).card +
                ((misFinset adj V).filter (fun I ↦ u ∈ I)).card :=
              le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
            have htot_R : ((misFinset adj V).card : ℝ) ≤
                (2 : ℝ) ^ (((m : ℝ) - 1) / 2) + (2 : ℝ) ^ (((m : ℝ) - 4) / 2) := by
              have hcast : ((misFinset adj V).card : ℝ) ≤
                  (((misFinset adj V).filter (fun I ↦ u ∉ I)).card : ℝ) +
                  (((misFinset adj V).filter (fun I ↦ u ∈ I)).card : ℝ) := by
                exact_mod_cast htot_nat
              linarith
            have hfac1 : (2 : ℝ) ^ (((m : ℝ) - 1) / 2) =
                (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            have hfac2 : (2 : ℝ) ^ (((m : ℝ) - 4) / 2) =
                (2 : ℝ) ^ (-(2 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by positivity
            nlinarith [two_rpow_neg_half_add_quarter_le_one]
          · -- Every vertex has degree exactly 2
            push Not at hdeg0 hdeg1 hdeg3
            have hdeg2 : ∀ x ∈ V, (nbhdOn adj V x).card = 2 := by
              intro x hx
              have h0 := hdeg0 x hx
              have h1 := hdeg1 x hx
              have h3 := hdeg3 x hx
              omega
            obtain ⟨u, huV⟩ := hVne
            obtain ⟨w₁, w₂, hw_ne, hw_eq⟩ := Finset.card_eq_two.mp (hdeg2 u huV)
            have hw₁N : w₁ ∈ nbhdOn adj V u := hw_eq ▸ Finset.mem_insert_self w₁ {w₂}
            have hw₂N : w₂ ∈ nbhdOn adj V u :=
              hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
            have hw₁V : w₁ ∈ V := (mem_nbhdOn.mp hw₁N).1
            have hw₂V : w₂ ∈ V := (mem_nbhdOn.mp hw₂N).1
            have huw₁ : adj u w₁ := (mem_nbhdOn.mp hw₁N).2
            have huw₂ : adj u w₂ := (mem_nbhdOn.mp hw₂N).2
            have hnot_adj : ¬ adj w₁ w₂ :=
              htf w₁ hw₁V u huV w₂ hw₂V (hsym u w₁ huw₁) huw₂
            set W := insert w₁ (closedNbhdOn adj V w₂)
            have hw₁_not_N2 : w₁ ∉ closedNbhdOn adj V w₂ := by
              intro hmem
              rcases (mem_closedNbhdOn.mp hmem).2 with rfl | h21
              · exact hw_ne rfl
              · exact hnot_adj (hsym w₂ w₁ h21)
            have hNu_card : (closedNbhdOn adj V u).card = 3 := by
              rw [card_closedNbhdOn hirr huV, hdeg2 u huV]
            have hNw₁_card : (closedNbhdOn adj V w₁).card = 3 := by
              rw [card_closedNbhdOn hirr hw₁V, hdeg2 w₁ hw₁V]
            have hNw₂_card : (closedNbhdOn adj V w₂).card = 3 := by
              rw [card_closedNbhdOn hirr hw₂V, hdeg2 w₂ hw₂V]
            have hW_sub : W ⊆ V :=
              Finset.insert_subset hw₁V closedNbhdOn_subset
            have hW_card : W.card = 4 := by
              rw [Finset.card_insert_of_notMem hw₁_not_N2, hNw₂_card]
            have hm4 : 4 ≤ m := hcard ▸ hW_card ▸ Finset.card_le_card hW_sub
            set F₁ := (misFinset adj V).filter (fun I ↦ u ∈ I)
            set F₂ := (misFinset adj V).filter (fun I ↦ w₁ ∈ I)
            set F₃ := (misFinset adj V).filter (fun I ↦ u ∉ I ∧ w₁ ∉ I)
            have hcov : misFinset adj V ⊆ F₁ ∪ (F₂ ∪ F₃) := by
              intro I hI
              rw [Finset.mem_union, Finset.mem_union]
              by_cases huI : u ∈ I
              · exact Or.inl (Finset.mem_filter.mpr ⟨hI, huI⟩)
              · by_cases hw₁I : w₁ ∈ I
                · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hI, hw₁I⟩))
                · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hI, huI, hw₁I⟩))
            have hb1 : (F₁.card : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) - 3) / 2) := by
              have h1 : (F₁.card : ℝ) ≤
                  ((misFinset adj (V \ closedNbhdOn adj V u)).card : ℝ) := by
                exact_mod_cast mis_containing_card_le (adj := adj) (V := V) (u := u)
                  (fun I hI ↦ ⟨mem_misFinset.mp (Finset.mem_filter.mp hI).1,
                    (Finset.mem_filter.mp hI).2⟩)
              have hsc : (V \ closedNbhdOn adj V u).card = m - 3 := by
                rw [Finset.card_sdiff_of_subset closedNbhdOn_subset, hNu_card, hcard]
              have h2 := ih (V \ closedNbhdOn adj V u).card (by omega)
                (V \ closedNbhdOn adj V u) (htf_sub _ Finset.sdiff_subset) rfl
              have hexp : ((V \ closedNbhdOn adj V u).card : ℝ) / 2 = ((m : ℝ) - 3) / 2 := by
                rw [hsc, Nat.cast_sub (by omega)]; norm_num
              rw [hexp] at h2
              exact le_trans h1 h2
            have hb2 : (F₂.card : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) - 3) / 2) := by
              have h1 : (F₂.card : ℝ) ≤
                  ((misFinset adj (V \ closedNbhdOn adj V w₁)).card : ℝ) := by
                exact_mod_cast mis_containing_card_le (adj := adj) (V := V) (u := w₁)
                  (fun I hI ↦ ⟨mem_misFinset.mp (Finset.mem_filter.mp hI).1,
                    (Finset.mem_filter.mp hI).2⟩)
              have hsc : (V \ closedNbhdOn adj V w₁).card = m - 3 := by
                rw [Finset.card_sdiff_of_subset closedNbhdOn_subset, hNw₁_card, hcard]
              have h2 := ih (V \ closedNbhdOn adj V w₁).card (by omega)
                (V \ closedNbhdOn adj V w₁) (htf_sub _ Finset.sdiff_subset) rfl
              have hexp : ((V \ closedNbhdOn adj V w₁).card : ℝ) / 2 = ((m : ℝ) - 3) / 2 := by
                rw [hsc, Nat.cast_sub (by omega)]; norm_num
              rw [hexp] at h2
              exact le_trans h1 h2
            have hb3 : (F₃.card : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) - 4) / 2) := by
              have h1 : (F₃.card : ℝ) ≤ ((misFinset adj (V \ W)).card : ℝ) := by
                refine mod_cast mis_delete_superset_closedNbhd_card
                  (adj := adj) (V := V) (W := W) (u := w₂) (Finset.subset_insert _ _) ?_
                intro I hI
                rcases Finset.mem_filter.mp hI with ⟨hImis, huI, hw₁I⟩
                have hmax := mem_misFinset.mp hImis
                obtain ⟨z, hzI, hzu⟩ := hmax.2 u huV huI
                have hzV : z ∈ V := hmax.1.1 hzI
                have hzN : z ∈ nbhdOn adj V u := mem_nbhdOn.mpr ⟨hzV, hsym z u hzu⟩
                rw [hw_eq, Finset.mem_insert, Finset.mem_singleton] at hzN
                have hw₂I : w₂ ∈ I := by
                  rcases hzN with rfl | rfl
                  · exact absurd hzI hw₁I
                  · exact hzI
                refine ⟨hmax, hw₂I, fun x hxW hxI ↦ ?_⟩
                rw [Finset.mem_insert] at hxW
                rcases hxW with rfl | hxN2
                · exact absurd hxI hw₁I
                · rcases (mem_closedNbhdOn.mp hxN2).2 with rfl | h2x
                  · rfl
                  · exact absurd h2x (hmax.1.2 w₂ hw₂I x hxI)
              have hsc : (V \ W).card = m - 4 := by
                rw [Finset.card_sdiff_of_subset hW_sub, hW_card, hcard]
              have h2 := ih (V \ W).card (by omega)
                (V \ W) (htf_sub _ Finset.sdiff_subset) rfl
              have hexp : ((V \ W).card : ℝ) / 2 = ((m : ℝ) - 4) / 2 := by
                rw [hsc, Nat.cast_sub hm4]; norm_num
              rw [hexp] at h2
              exact le_trans h1 h2
            have htot_nat : (misFinset adj V).card ≤ F₁.card + F₂.card + F₃.card := by
              have h1 := Finset.card_le_card hcov
              have h2 := Finset.card_union_le F₁ (F₂ ∪ F₃)
              have h3 := Finset.card_union_le F₂ F₃
              omega
            have htot_R : ((misFinset adj V).card : ℝ) ≤
                2 * (2 : ℝ) ^ (((m : ℝ) - 3) / 2) + (2 : ℝ) ^ (((m : ℝ) - 4) / 2) := by
              have hcast : ((misFinset adj V).card : ℝ) ≤
                  (F₁.card : ℝ) + (F₂.card : ℝ) + (F₃.card : ℝ) := by exact_mod_cast htot_nat
              linarith
            have hfac1 : 2 * (2 : ℝ) ^ (((m : ℝ) - 3) / 2) =
                (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
              conv_lhs => left; rw [← Real.rpow_one (2 : ℝ)]
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
            have hfac2 : (2 : ℝ) ^ (((m : ℝ) - 4) / 2) =
                (2 : ℝ) ^ (-(2 : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by positivity
            nlinarith [two_rpow_neg_half_add_quarter_le_one]

private lemma mis_branch_subset {α : Type*} [DecidableEq α]
    {adj : α → α → Prop} {V T : Finset α} {M : ℝ}
    (hbound : ∀ T₀ ∈ T.powerset,
      ((misFinset adj ((V \ T).filter (fun v ↦ ∀ u ∈ T₀, ¬ adj u v))).card : ℝ) ≤ M) :
    ((misFinset adj V).card : ℝ) ≤ (2 : ℝ) ^ T.card * M := by
  let fiber : Finset α → Finset (Finset α) := fun T₀ ↦
    (misFinset adj V).filter (fun I ↦ I ∩ T = T₀)
  have hcov : misFinset adj V ⊆ T.powerset.biUnion fiber := by
    intro I hI
    exact Finset.mem_biUnion.mpr ⟨I ∩ T, Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
  have hsum_nat : (misFinset adj V).card ≤ ∑ T₀ ∈ T.powerset, (fiber T₀).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hfiber_le : ∀ T₀ ∈ T.powerset, ((fiber T₀).card : ℝ) ≤ M := by
    intro T₀ hT₀
    set R := (V \ T).filter (fun v ↦ ∀ u ∈ T₀, ¬ adj u v)
    have hnat : (fiber T₀).card ≤ (misFinset adj R).card := by
      refine Finset.card_le_card_of_injOn (fun I ↦ I \ T) ?_ ?_
      · intro I hI
        rw [Finset.mem_coe, Finset.mem_filter, mem_misFinset] at hI
        rcases hI with ⟨⟨⟨hIV, hind⟩, hmax⟩, hIT⟩
        rw [Finset.mem_coe, mem_misFinset]
        have hsub : I \ T ⊆ R := by
          intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvI, hvT⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hIV hvI, hvT⟩, ?_⟩
          intro u hu
          have huI : u ∈ I := (Finset.mem_inter.mp (hIT ▸ hu)).1
          exact hind u huI v hvI
        refine ⟨⟨hsub, fun x hx y hy ↦
          hind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1⟩, ?_⟩
        intro v hvR hvIT
        rcases Finset.mem_filter.mp hvR with ⟨hvVT, hvno⟩
        rcases Finset.mem_sdiff.mp hvVT with ⟨hvV, hvT⟩
        have hvI : v ∉ I := fun h ↦ hvIT (Finset.mem_sdiff.mpr ⟨h, hvT⟩)
        obtain ⟨w, hwI, hwv⟩ := hmax v hvV hvI
        have hwT : w ∉ T := fun hwT ↦
          hvno w (hIT ▸ Finset.mem_inter.mpr ⟨hwI, hwT⟩) hwv
        exact ⟨w, Finset.mem_sdiff.mpr ⟨hwI, hwT⟩, hwv⟩
      · intro I₁ hI₁ I₂ hI₂ heq
        dsimp only at heq
        have h1 : I₁ ∩ T = T₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hI₁)).2
        have h2 : I₂ ∩ T = T₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hI₂)).2
        ext x
        by_cases hxT : x ∈ T
        · have hx1 : x ∈ I₁ ↔ x ∈ T₀ := by rw [← h1, Finset.mem_inter]; simp [hxT]
          have hx2 : x ∈ I₂ ↔ x ∈ T₀ := by rw [← h2, Finset.mem_inter]; simp [hxT]
          exact hx1.trans hx2.symm
        · have hx1 : x ∈ I₁ ↔ x ∈ I₁ \ T := by simp [Finset.mem_sdiff, hxT]
          have hx2 : x ∈ I₂ ↔ x ∈ I₂ \ T := by simp [Finset.mem_sdiff, hxT]
          rw [hx1, hx2, heq]
    exact le_trans (by exact_mod_cast hnat) (hbound T₀ hT₀)
  calc ((misFinset adj V).card : ℝ)
      ≤ ∑ T₀ ∈ T.powerset, ((fiber T₀).card : ℝ) := by exact_mod_cast hsum_nat
    _ ≤ ∑ _T₀ ∈ T.powerset, M := Finset.sum_le_sum hfiber_le
    _ = (T.powerset.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ T.card * M := by rw [Finset.card_powerset]; push_cast; rfl

end GraphMIS


/-! ### Part 3: Sharp 0.47 Sum-Free Stability -/

private def sumSetNat (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image (fun p ↦ p.1 + p.2)

private lemma mem_sumSetNat {A B : Finset ℕ} {z : ℕ} :
    z ∈ sumSetNat A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  simp only [sumSetNat, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
         fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

private lemma card_sumSetNat_ge (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (sumSetNat A B).card := by
  let b₀ := B.min' hB
  let a₁ := A.max' hA
  let S₁ := A.image (· + b₀)
  let S₂ := (B.erase b₀).image (a₁ + ·)
  have hS₁ : S₁ ⊆ sumSetNat A B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    exact mem_sumSetNat.mpr ⟨a, ha, b₀, Finset.min'_mem B hB, rfl⟩
  have hS₂ : S₂ ⊆ sumSetNat A B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
    exact mem_sumSetNat.mpr ⟨a₁, Finset.max'_mem A hA, b, Finset.mem_of_mem_erase hb, rfl⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨b, hb, hab⟩
    have ha_le : a ≤ a₁ := Finset.le_max' A a ha
    have hb_ge : b₀ ≤ b := Finset.min'_le B b (Finset.mem_of_mem_erase hb)
    have hb_ne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
    omega
  have hc₁ : S₁.card = A.card :=
    Finset.card_image_of_injective A (fun x y h ↦ by omega)
  have hc₂ : S₂.card = B.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega),
      Finset.card_erase_of_mem (Finset.min'_mem B hB)]
  have hunion : S₁ ∪ S₂ ⊆ sumSetNat A B := Finset.union_subset hS₁ hS₂
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hc₁, hc₂] at hle
  omega

private def diffSet {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun p ↦ p.1 - p.2)

private lemma mem_diffSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {z : G} :
    z ∈ diffSet A ↔ ∃ a ∈ A, ∃ b ∈ A, a - b = z := by
  simp only [diffSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
         fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

private lemma card_filter_add_mem_gt_of_diffSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hcard : 2 * (diffSet A).card < 3 * A.card) {x : G} (hx : x ∈ diffSet A) :
    A.card < 2 * (A.filter (fun t ↦ t + x ∈ A)).card := by
  rcases mem_diffSet.mp hx with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  let S₁ := A.image (fun u ↦ u - a₁)
  let S₂ := A.image (fun v ↦ v - a₂)
  have hS₁ : S₁ ⊆ diffSet A := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    exact mem_diffSet.mpr ⟨u, hu, a₁, ha₁, rfl⟩
  have hS₂ : S₂ ⊆ diffSet A := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
    exact mem_diffSet.mpr ⟨v, hv, a₂, ha₂, rfl⟩
  have hc₁ : S₁.card = A.card := Finset.card_image_of_injective A (fun u v h ↦ by simpa using h)
  have hc₂ : S₂.card = A.card := Finset.card_image_of_injective A (fun u v h ↦ by simpa using h)
  have hu : (S₁ ∪ S₂).card ≤ (diffSet A).card := Finset.card_le_card (Finset.union_subset hS₁ hS₂)
  have hinter : 2 * A.card ≤ (S₁ ∩ S₂).card + (diffSet A).card := by
    have := Finset.card_inter_add_card_union S₁ S₂
    omega
  have hbij : (S₁ ∩ S₂).card ≤ (A.filter (fun t ↦ t + (a₁ - a₂) ∈ A)).card := by
    refine Finset.card_le_card_of_injOn (fun z ↦ z + a₂) ?_ ?_
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_inter] at hz
      rcases Finset.mem_image.mp hz.1 with ⟨u, huA, hzu⟩
      rcases Finset.mem_image.mp hz.2 with ⟨v, hvA, hzv⟩
      have h1 : z + a₂ = v := by rw [← hzv, sub_add_cancel]
      have h2 : z + a₂ + (a₁ - a₂) = u := by
        rw [← hzu, add_comm (u - a₁) a₂, add_assoc, sub_add_sub_cancel, add_sub_cancel]
      rw [Finset.mem_coe, Finset.mem_filter]
      dsimp only
      rw [h1]
      refine ⟨hvA, ?_⟩
      have h3 : v + (a₁ - a₂) = u := by rw [← h1]; exact h2
      rwa [h3]
    · intro z₁ _ z₂ _ h
      exact add_right_cancel h
  omega

private def diffSetSubgroup {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) (hcard : 2 * (diffSet A).card < 3 * A.card) :
    AddSubgroup G where
  carrier := (diffSet A : Set G)
  zero_mem' := by
    rcases hA with ⟨a, ha⟩
    exact Finset.mem_coe.mpr (mem_diffSet.mpr ⟨a, ha, a, ha, sub_self a⟩)
  neg_mem' := by
    intro x hx
    rcases mem_diffSet.mp (Finset.mem_coe.mp hx) with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_coe.mpr (mem_diffSet.mpr ⟨b, hb, a, ha, (neg_sub a b).symm⟩)
  add_mem' := by
    intro x y hx hy
    have hx' : x ∈ diffSet A := Finset.mem_coe.mp hx
    have hny : -y ∈ diffSet A := by
      rcases mem_diffSet.mp (Finset.mem_coe.mp hy) with ⟨a, ha, b, hb, rfl⟩
      exact mem_diffSet.mpr ⟨b, hb, a, ha, (neg_sub a b).symm⟩
    have h1 := card_filter_add_mem_gt_of_diffSet hcard hx'
    have h2 := card_filter_add_mem_gt_of_diffSet hcard hny
    set P₁ := A.filter (fun t ↦ t + x ∈ A)
    set P₂ := A.filter (fun t ↦ t + (-y) ∈ A)
    have hunion : (P₁ ∪ P₂).card ≤ A.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hpos : 0 < (P₁ ∩ P₂).card := by
      have := Finset.card_inter_add_card_union P₁ P₂
      omega
    rcases Finset.card_pos.mp hpos with ⟨t, ht⟩
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at ht
    refine Finset.mem_coe.mpr (mem_diffSet.mpr ⟨t + x, ht.1.2, t + (-y), ht.2.2, ?_⟩)
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm (t + x), add_comm (-t) y, add_assoc,
      ← add_assoc (-t) t x, neg_add_cancel, zero_add, add_comm]

private lemma gcd_mem_addSubgroup_zmod {L : ℕ} (H : AddSubgroup (ZMod L)) :
    ∀ B : Finset ℕ, (∀ b ∈ B, (b : ZMod L) ∈ H) → ((B.gcd id : ℕ) : ZMod L) ∈ H := by
  intro B
  induction B using Finset.induction with
  | empty =>
    intro _
    simp [H.zero_mem]
  | insert a s ha ih =>
    intro hmem
    have haH : (a : ZMod L) ∈ H := hmem a (Finset.mem_insert_self a s)
    let g : ℕ := s.gcd id
    have hsH : (g : ZMod L) ∈ H :=
      ih (fun b hb ↦ hmem b (Finset.mem_insert_of_mem hb))
    rw [Finset.gcd_insert, id_eq]
    have hbez : ((Nat.gcd a g : ℕ) : ℤ) =
        (a : ℤ) * Nat.gcdA a g + (g : ℤ) * Nat.gcdB a g :=
      Nat.gcd_eq_gcd_ab a g
    have hcast : ((Nat.gcd a g : ℕ) : ZMod L) =
        (Nat.gcdA a g) • (a : ZMod L) +
        (Nat.gcdB a g) • (g : ZMod L) := by
      have := congrArg (Int.cast : ℤ → ZMod L) hbez
      simpa [Int.cast_natCast, Int.cast_add, Int.cast_mul, zsmul_eq_mul, mul_comm] using this
    change ((Nat.gcd a g : ℕ) : ZMod L) ∈ H
    rw [hcast]
    exact H.add_mem (H.zsmul_mem haH _) (H.zsmul_mem hsH _)

private lemma freiman_diff_diameter {B : Finset ℕ} {L : ℕ}
    (hL : 0 < L) (h0 : 0 ∈ B) (hLmem : L ∈ B) (hle : ∀ x ∈ B, x ≤ L)
    (hgcd : B.gcd id = 1)
    (hsmall : 2 * (diffSet (B.image Int.ofNat)).card + 3 < 5 * B.card) :
    L + B.card ≤ (diffSet (B.image Int.ofNat)).card := by
  have : NeZero L := ⟨hL.ne'⟩
  set BZ : Finset ℤ := B.image Int.ofNat
  set D : Finset ℤ := diffSet BZ
  let proj : ℤ → ZMod L := Int.cast
  set Bbar : Finset (ZMod L) := BZ.image proj
  set Dbar : Finset (ZMod L) := diffSet Bbar
  have hB2 : 2 ≤ B.card := by
    have hsub : ({0, L} : Finset ℕ) ⊆ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hne : (0 : ℕ) ≠ L := hL.ne
    have h2 : ({0, L} : Finset ℕ).card = 2 := Finset.card_pair hne
    exact h2 ▸ Finset.card_le_card hsub
  have hBbar_eq : Bbar = (B.erase L).image (fun n : ℕ ↦ (n : ZMod L)) := by
    ext r
    simp only [Bbar, BZ, Finset.mem_image, Finset.mem_erase, proj]
    constructor
    · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
      by_cases hbL : b = L
      · refine ⟨0, ⟨hL.ne, h0⟩, ?_⟩
        subst hbL
        simp
      · exact ⟨b, ⟨hbL, hb⟩, by simp⟩
    · rintro ⟨b, ⟨_, hb⟩, rfl⟩
      exact ⟨Int.ofNat b, ⟨b, hb, rfl⟩, by simp⟩
  have hBbar_card : Bbar.card = B.card - 1 := by
    rw [hBbar_eq, Finset.card_image_of_injOn, Finset.card_erase_of_mem hLmem]
    intro x hx y hy hxy
    have hx' := Finset.mem_erase.mp hx
    have hy' := Finset.mem_erase.mp hy
    have hxlt : x < L := lt_of_le_of_ne (hle x hx'.2) hx'.1
    have hylt : y < L := lt_of_le_of_ne (hle y hy'.2) hy'.1
    have := (ZMod.natCast_eq_natCast_iff' x y L).mp hxy
    rwa [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at this
  have h0bar : (0 : ZMod L) ∈ Bbar :=
    Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨0, h0, rfl⟩, by simp [proj]⟩
  have hmaps : ∀ d ∈ D, proj d ∈ Dbar := by
    intro d hd
    rcases mem_diffSet.mp hd with ⟨x, hx, y, hy, rfl⟩
    exact mem_diffSet.mpr ⟨proj x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      proj y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, by simp [proj]⟩
  have hBbar_sub_Dbar : Bbar ⊆ Dbar := by
    intro r hr
    exact mem_diffSet.mpr ⟨r, hr, 0, h0bar, sub_zero r⟩
  have hfib_sum : D.card = ∑ r ∈ Dbar, (D.filter (fun d ↦ proj d = r)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib_pos : ∀ r ∈ Dbar, 1 ≤ (D.filter (fun d ↦ proj d = r)).card := by
    intro r hr
    rcases mem_diffSet.mp hr with ⟨rx, hrx, ry, hry, rfl⟩
    rcases Finset.mem_image.mp hrx with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hry with ⟨y, hy, rfl⟩
    exact Finset.card_pos.mpr ⟨x - y, Finset.mem_filter.mpr
      ⟨mem_diffSet.mpr ⟨x, hx, y, hy, rfl⟩, by simp [proj]⟩⟩
  have hfib_zero : 3 ≤ (D.filter (fun d ↦ proj d = 0)).card := by
    have hsub : ({-(L : ℤ), (0 : ℤ), (L : ℤ)} : Finset ℤ) ⊆ D.filter (fun d ↦ proj d = 0) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      have h0Z : (0 : ℤ) ∈ BZ := Finset.mem_image.mpr ⟨0, h0, rfl⟩
      have hLZ : (L : ℤ) ∈ BZ := Finset.mem_image.mpr ⟨L, hLmem, rfl⟩
      rcases hz with rfl | rfl | rfl
      · exact ⟨mem_diffSet.mpr ⟨0, h0Z, L, hLZ, by omega⟩, by simp [proj]⟩
      · exact ⟨mem_diffSet.mpr ⟨0, h0Z, 0, h0Z, by omega⟩, by simp [proj]⟩
      · exact ⟨mem_diffSet.mpr ⟨L, hLZ, 0, h0Z, by omega⟩, by simp [proj]⟩
    have hc3 : ({-(L : ℤ), (0 : ℤ), (L : ℤ)} : Finset ℤ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · omega
      · simp; omega
    exact hc3 ▸ Finset.card_le_card hsub
  have hfib_Bbar : ∀ r ∈ Bbar.erase 0, 2 ≤ (D.filter (fun d ↦ proj d = r)).card := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    have hrB : r ∈ Bbar := (Finset.mem_erase.mp hr).2
    rw [hBbar_eq] at hrB
    rcases Finset.mem_image.mp hrB with ⟨b, hb, rfl⟩
    have hb_mem : b ∈ B := (Finset.mem_erase.mp hb).2
    have h0Z : (0 : ℤ) ∈ BZ := Finset.mem_image.mpr ⟨0, h0, rfl⟩
    have hLZ : (L : ℤ) ∈ BZ := Finset.mem_image.mpr ⟨L, hLmem, rfl⟩
    have hbZ : (b : ℤ) ∈ BZ := Finset.mem_image.mpr ⟨b, hb_mem, rfl⟩
    have hsub : ({(b : ℤ), (b : ℤ) - (L : ℤ)} : Finset ℤ) ⊆
        D.filter (fun d ↦ proj d = (b : ZMod L)) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨mem_diffSet.mpr ⟨b, hbZ, 0, h0Z, by omega⟩, by simp [proj]⟩
      · exact ⟨mem_diffSet.mpr ⟨b, hbZ, L, hLZ, rfl⟩, by simp [proj]⟩
    have hc2 : ({(b : ℤ), (b : ℤ) - (L : ℤ)} : Finset ℤ).card = 2 :=
      Finset.card_pair (by omega)
    exact hc2 ▸ Finset.card_le_card hsub
  have hD_ge : Dbar.card + B.card ≤ D.card := by
    have h0D : (0 : ZMod L) ∈ Dbar := hBbar_sub_Dbar h0bar
    have hsub_er : Bbar.erase 0 ⊆ Dbar.erase 0 := Finset.erase_subset_erase 0 hBbar_sub_Dbar
    have hsum1 : ∑ r ∈ Dbar, (D.filter (fun d ↦ proj d = r)).card =
        (D.filter (fun d ↦ proj d = 0)).card +
        ∑ r ∈ Dbar.erase 0, (D.filter (fun d ↦ proj d = r)).card := by
      rw [← Finset.add_sum_erase _ _ h0D]
    have hsum2 : ∑ r ∈ Dbar.erase 0, (D.filter (fun d ↦ proj d = r)).card =
        ∑ r ∈ Bbar.erase 0, (D.filter (fun d ↦ proj d = r)).card +
        ∑ r ∈ (Dbar.erase 0) \ (Bbar.erase 0), (D.filter (fun d ↦ proj d = r)).card := by
      rw [← Finset.sum_sdiff hsub_er, add_comm]
    have hlb1 : 2 * (Bbar.erase 0).card ≤
        ∑ r ∈ Bbar.erase 0, (D.filter (fun d ↦ proj d = r)).card := by
      calc 2 * (Bbar.erase 0).card
          = ∑ _r ∈ Bbar.erase 0, 2 := by simp [mul_comm]
        _ ≤ ∑ r ∈ Bbar.erase 0, (D.filter (fun d ↦ proj d = r)).card :=
            Finset.sum_le_sum hfib_Bbar
    have hlb2 : ((Dbar.erase 0) \ (Bbar.erase 0)).card ≤
        ∑ r ∈ (Dbar.erase 0) \ (Bbar.erase 0), (D.filter (fun d ↦ proj d = r)).card := by
      calc ((Dbar.erase 0) \ (Bbar.erase 0)).card
          = ∑ _r ∈ (Dbar.erase 0) \ (Bbar.erase 0), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun r hr ↦
            hfib_pos r (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hr).1))
    have hsdiff_card : ((Dbar.erase 0) \ (Bbar.erase 0)).card + (Bbar.erase 0).card =
        (Dbar.erase 0).card :=
      Finset.card_sdiff_add_card_eq_card hsub_er
    have hcard_Dbar_er : (Dbar.erase 0).card = Dbar.card - 1 := Finset.card_erase_of_mem h0D
    have hcard_Bbar_er : (Bbar.erase 0).card = Bbar.card - 1 := Finset.card_erase_of_mem h0bar
    have hBbar_le_Dbar : Bbar.card ≤ Dbar.card := Finset.card_le_card hBbar_sub_Dbar
    have hDbar_pos : 1 ≤ Dbar.card := Finset.card_pos.mpr ⟨0, h0D⟩
    omega
  have hDbar_small : 2 * Dbar.card < 3 * Bbar.card := by omega
  let H := diffSetSubgroup Bbar ⟨0, h0bar⟩ hDbar_small
  have hB_in_H : ∀ b ∈ B, (b : ZMod L) ∈ H := by
    intro b hb
    have hbbar : (b : ZMod L) ∈ Bbar :=
      Finset.mem_image.mpr ⟨Int.ofNat b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by simp [proj]⟩
    exact Finset.mem_coe.mpr (hBbar_sub_Dbar hbbar)
  have h1H : (1 : ZMod L) ∈ H := by
    have := gcd_mem_addSubgroup_zmod H B hB_in_H
    rwa [hgcd, Nat.cast_one] at this
  have hallH : ∀ x : ZMod L, x ∈ Dbar := by
    intro x
    have hxH : x ∈ H := by
      have hx : (x.val : ℕ) • (1 : ZMod L) = x := by simp
      rw [← hx]
      exact H.nsmul_mem h1H x.val
    exact Finset.mem_coe.mp hxH
  have hDbar_univ : Dbar = Finset.univ := by
    ext x
    simp [hallH x]
  have hDbar_eq_L : Dbar.card = L := by
    rw [hDbar_univ, Finset.card_univ, ZMod.card L]
  omega

/-! ### Section 2: Weak Sum-Free Stability -/

private lemma card_sumFree_le_half (M : ℕ) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 M) (hsf : IsSumFree (A : Set ℕ)) :
    2 * A.card ≤ M + 1 := by
  by_cases hne : A.Nonempty
  · let a_max := A.max' hne
    have hmax_mem : a_max ∈ A := Finset.max'_mem A hne
    have hmax_le : a_max ≤ M := (Finset.mem_Icc.mp (hA hmax_mem)).2
    let B := (A.erase a_max).image (fun x ↦ a_max - x)
    have hB_sub : B ⊆ Finset.Icc 1 a_max := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxA : x ∈ A := Finset.mem_of_mem_erase hx
      have hx_lt : x < a_max := lt_of_le_of_ne (Finset.le_max' A x hxA) (Finset.mem_erase.mp hx).1
      have hx_pos : 1 ≤ x := (Finset.mem_Icc.mp (hA hxA)).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hA_sub : A ⊆ Finset.Icc 1 a_max := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA hx)).1, Finset.le_max' A x hx⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro y hyA hyB
      rcases Finset.mem_image.mp hyB with ⟨x, hx, rfl⟩
      have hxA : x ∈ A := Finset.mem_of_mem_erase hx
      have hx_le : x ≤ a_max := Finset.le_max' A x hxA
      have hsum : x + (a_max - x) = a_max := by omega
      have := (isSumFree_iff.mp hsf) x (Finset.mem_coe.mpr hxA) (a_max - x)
        (Finset.mem_coe.mpr hyA)
      rw [hsum] at this
      exact this (Finset.mem_coe.mpr hmax_mem)
    have hB_card : B.card = A.card - 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hmax_mem]
      intro x hx y hy hxy
      dsimp only at hxy
      have hx_le := Finset.le_max' A x (Finset.mem_of_mem_erase hx)
      have hy_le := Finset.le_max' A y (Finset.mem_of_mem_erase hy)
      omega
    have hunion := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
    rw [Finset.card_union_of_disjoint hdisj, hB_card, Nat.card_Icc] at hunion
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma card_evens_Icc_le (M : ℕ) :
    ((Finset.Icc 1 M).filter Even).card ≤ M / 2 := by
  have hsub : (Finset.Icc 1 M).filter Even ⊆ (Finset.Icc 1 (M / 2)).image (2 * ·) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx.2 with ⟨k, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  calc ((Finset.Icc 1 M).filter Even).card
      ≤ ((Finset.Icc 1 (M / 2)).image (2 * ·)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (M / 2)).card := Finset.card_image_le
    _ = M / 2 := by rw [Nat.card_Icc]; omega

private lemma card_posDiff_eq_diffSet (A : Finset ℕ) (hA : A.Nonempty) :
    (diffSet (A.image Int.ofNat)).card =
      2 * (((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).image (fun p ↦ p.1 - p.2)).card + 1 := by
  set P := ((A ×ˢ A).filter (fun p ↦ p.2 < p.1)).image (fun p ↦ p.1 - p.2)
  set D := diffSet (A.image Int.ofNat)
  let Spos : Finset ℤ := P.image Int.ofNat
  let Sneg : Finset ℤ := P.image (fun d ↦ -(Int.ofNat d))
  have hD_eq : D = insert (0 : ℤ) (Spos ∪ Sneg) := by
    ext z
    simp only [D, Spos, Sneg, P, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      mem_diffSet, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      rcases lt_trichotomy a b with hab | rfl | hba
      · right; right
        refine ⟨b - a, ⟨(b, a), ⟨⟨hb, ha⟩, hab⟩, rfl⟩, ?_⟩
        simp only [Int.ofNat_eq_natCast]; omega
      · left; simp
      · right; left
        refine ⟨a - b, ⟨(a, b), ⟨⟨ha, hb⟩, hba⟩, rfl⟩, ?_⟩
        simp only [Int.ofNat_eq_natCast]; omega
    · rintro (rfl | ⟨d, ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hba⟩, rfl⟩, rfl⟩ |
          ⟨d, ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hba⟩, rfl⟩, rfl⟩)
      · rcases hA with ⟨a, ha⟩
        exact ⟨Int.ofNat a, ⟨a, ha, rfl⟩, Int.ofNat a, ⟨a, ha, rfl⟩, sub_self _⟩
      · refine ⟨Int.ofNat a, ⟨a, ha, rfl⟩, Int.ofNat b, ⟨b, hb, rfl⟩, ?_⟩
        simp only [Int.ofNat_eq_natCast]; omega
      · refine ⟨Int.ofNat b, ⟨b, hb, rfl⟩, Int.ofNat a, ⟨a, ha, rfl⟩, ?_⟩
        simp only [Int.ofNat_eq_natCast]; omega
  have hP_pos : ∀ d ∈ P, 0 < d := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
    have hlt := (Finset.mem_filter.mp hab).2
    omega
  have h0_not : (0 : ℤ) ∉ Spos ∪ Sneg := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨d, hd, h0⟩
      have := hP_pos d hd; simp only [Int.ofNat_eq_natCast] at h0; omega
    · rcases Finset.mem_image.mp h2 with ⟨d, hd, h0⟩
      have := hP_pos d hd; simp only [Int.ofNat_eq_natCast] at h0; omega
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨d₂, hd₂, h12⟩
    have := hP_pos d₁ hd₁
    have := hP_pos d₂ hd₂
    simp only [Int.ofNat_eq_natCast] at h12
    omega
  have hc1 : Spos.card = P.card :=
    Finset.card_image_of_injective P (fun x y h ↦ Int.ofNat.inj h)
  have hc2 : Sneg.card = P.card :=
    Finset.card_image_of_injective P (fun x y h ↦ Int.ofNat.inj (neg_inj.mp h))
  rw [hD_eq, Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hdisj, hc1, hc2]
  omega



private lemma card_odds_Icc_le (M : ℕ) :
    ((Finset.Icc 1 M).filter Odd).card ≤ (M + 1) / 2 := by
  have hsub : (Finset.Icc 1 M).filter Odd ⊆ (Finset.range ((M + 1) / 2)).image (fun k ↦ 2 * k + 1) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx.2 with ⟨k, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  calc ((Finset.Icc 1 M).filter Odd).card
      ≤ ((Finset.range ((M + 1) / 2)).image (fun k ↦ 2 * k + 1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range ((M + 1) / 2)).card := Finset.card_image_le
    _ = (M + 1) / 2 := Finset.card_range _

private lemma card_odds_Ioc_le {a b : ℕ} (ha : Even a) :
    ((Finset.Ioc a b).filter Odd).card ≤ (b - a + 1) / 2 := by
  have hle : ((Finset.Ioc a b).filter Odd).card ≤ ((Finset.Icc 1 (b - a)).filter Odd).card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ x - a) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      rcases ha with ⟨ka, rfl⟩
      rcases hx.2 with ⟨kx, rfl⟩
      dsimp only
      exact ⟨⟨by omega, by omega⟩, ⟨kx - ka, by omega⟩⟩
    · intro x hx y hy hxy
      dsimp only at hxy
      have hx1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).1
      have hy1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).1
      omega
  exact le_trans hle (card_odds_Icc_le (b - a))

/-- If a sum-free `S ⊆ [1, n]` contains an even element `e`, then `8 * #(S ∩ Odds) ≤ 3 * n + 4`. -/
private lemma one_even_kills_odds {n e : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hsf : IsSumFree (S : Set ℕ))
    (heS : e ∈ S) (heEv : Even e) :
    8 * (S.filter Odd).card ≤ 3 * n + 4 := by
  set O := S.filter Odd
  set O₁ := O.filter (· < e)
  set O₂ := O.filter (fun x ↦ e < x)
  have he_le : e ≤ n := (Finset.mem_Icc.mp (hS heS)).2
  have he_pos : 1 ≤ e := (Finset.mem_Icc.mp (hS heS)).1
  have hO_split : O₁.card + O₂.card = O.card := by
    have hdisj : Disjoint O₁ O₂ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : O₁ ∪ O₂ = O := by
      ext x
      simp only [O₁, O₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · exact fun h ↦ h.elim And.left And.left
      · intro hxO
        have hxOdd : Odd x := (Finset.mem_filter.mp hxO).2
        have hne : x ≠ e := by
          rintro rfl
          rcases heEv with ⟨k, hk⟩
          rcases hxOdd with ⟨t, ht⟩
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hxO, hlt⟩
        · exact Or.inr ⟨hxO, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Bound O₁: x ↦ e - x pairs O₁ into (Icc 1 e).filter Odd
  have hO₁_ub : 4 * O₁.card ≤ e := by
    set Q₁ := O₁.image (fun x ↦ e - x)
    have hO₁_sub : O₁ ⊆ (Finset.Icc 1 e).filter Odd := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxO := Finset.mem_filter.mp hx'.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxO.1)).1, le_of_lt hx'.2⟩, hxO.2⟩
    have hQ₁_sub : Q₁ ⊆ (Finset.Icc 1 e).filter Odd := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_filter.mp hx
      have hxO := Finset.mem_filter.mp hx'.1
      rcases heEv with ⟨ke, hke⟩
      rcases hxO.2 with ⟨kx, hkx⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨ke - kx - 1, by omega⟩⟩
    have hdisj : Disjoint O₁ Q₁ := by
      rw [Finset.disjoint_left]
      intro y hy₁ hyQ
      rcases Finset.mem_image.mp hyQ with ⟨x, hx₁, rfl⟩
      have hx_lt : x < e := (Finset.mem_filter.mp hx₁).2
      have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1
      have hyS : e - x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1
      have hforb := (isSumFree_iff.mp hsf) x (Finset.mem_coe.mpr hxS)
        (e - x) (Finset.mem_coe.mpr hyS)
      have hsum : x + (e - x) = e := by omega
      rw [hsum] at hforb
      exact hforb (Finset.mem_coe.mpr heS)
    have hQ₁_card : Q₁.card = O₁.card := by
      refine Finset.card_image_of_injOn (fun x hx y hy hxy ↦ ?_)
      have hx_lt := (Finset.mem_filter.mp hx).2
      have hy_lt := (Finset.mem_filter.mp hy).2
      omega
    have hu := Finset.card_le_card (Finset.union_subset hO₁_sub hQ₁_sub)
    rw [Finset.card_union_of_disjoint hdisj, hQ₁_card] at hu
    have htot := card_odds_Icc_le e
    rcases heEv with ⟨ke, hke⟩
    omega
  by_cases h1 : n ≤ 2 * e
  · have hO₂_sub : O₂ ⊆ (Finset.Ioc e n).filter Odd := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxO := Finset.mem_filter.mp hx'.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hx'.2, (Finset.mem_Icc.mp (hS hxO.1)).2⟩, hxO.2⟩
    have hO₂_ub : O₂.card ≤ (n - e + 1) / 2 :=
      le_trans (Finset.card_le_card hO₂_sub) (card_odds_Ioc_le heEv)
    omega
  · by_cases h2 : n < 3 * e
    · have hO₂_ub : O₂.card ≤ ((Finset.Icc 1 e).filter Odd).card := by
        refine Finset.card_le_card_of_injOn (fun x ↦ x % e) ?_ ?_
        · intro x hx
          have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          have hxO := Finset.mem_filter.mp hx'.1
          rcases heEv with ⟨ke, hke⟩
          rcases hxO.2 with ⟨kx, hkx⟩
          have hmod_odd : Odd (x % e) := by
            have hdiv := Nat.div_add_mod x e
            have heven : e * (x / e) = 2 * (ke * (x / e)) := by rw [hke]; ring
            refine ⟨(x % e) / 2, ?_⟩
            omega
          have hmod_lt : x % e < e := Nat.mod_lt x (by omega)
          have hmod_pos : 1 ≤ x % e := by
            rcases hmod_odd with ⟨t, ht⟩; omega
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hmod_pos, le_of_lt hmod_lt⟩, hmod_odd⟩)
        · intro x hx y hy hxy
          dsimp only at hxy
          have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          have hxS : x ∈ S := (Finset.mem_filter.mp hx'.1).1
          have hyS : y ∈ S := (Finset.mem_filter.mp hy'.1).1
          have hx_le : x ≤ n := (Finset.mem_Icc.mp (hS hxS)).2
          have hy_le : y ≤ n := (Finset.mem_Icc.mp (hS hyS)).2
          have hdiv_x := Nat.div_add_mod x e
          have hdiv_y := Nat.div_add_mod y e
          have hqx : x / e = 1 ∨ x / e = 2 := by
            have h1' : 1 ≤ x / e := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
            have h2' : x / e < 3 := Nat.div_lt_iff_lt_mul (by omega) |>.mpr (by omega)
            omega
          have hqy : y / e = 1 ∨ y / e = 2 := by
            have h1' : 1 ≤ y / e := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
            have h2' : y / e < 3 := Nat.div_lt_iff_lt_mul (by omega) |>.mpr (by omega)
            omega
          rcases hqx with hqx1 | hqx2 <;> rcases hqy with hqy1 | hqy2
          · rw [hqx1] at hdiv_x; rw [hqy1] at hdiv_y; omega
          · exfalso
            rw [hqx1] at hdiv_x; rw [hqy2] at hdiv_y
            have hsum : x + e = y := by omega
            have hforb := (isSumFree_iff.mp hsf) x (Finset.mem_coe.mpr hxS)
              e (Finset.mem_coe.mpr heS)
            rw [hsum] at hforb
            exact hforb (Finset.mem_coe.mpr hyS)
          · exfalso
            rw [hqx2] at hdiv_x; rw [hqy1] at hdiv_y
            have hsum : y + e = x := by omega
            have hforb := (isSumFree_iff.mp hsf) y (Finset.mem_coe.mpr hyS)
              e (Finset.mem_coe.mpr heS)
            rw [hsum] at hforb
            exact hforb (Finset.mem_coe.mpr hxS)
          · rw [hqx2] at hdiv_x; rw [hqy2] at hdiv_y; omega
      have htot := card_odds_Icc_le e
      rcases heEv with ⟨ke, hke⟩
      omega
    · -- Case 3 * e ≤ n: O₂ and O₂ + e are disjoint subsets of (Ioc e (n + e)).filter Odd
      set Q₂ := O₂.image (· + e)
      have hO₂_sub : O₂ ⊆ (Finset.Ioc e (n + e)).filter Odd := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hxO := Finset.mem_filter.mp hx'.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hx'.2, by have := (Finset.mem_Icc.mp (hS hxO.1)).2; omega⟩, hxO.2⟩
      have hQ₂_sub : Q₂ ⊆ (Finset.Ioc e (n + e)).filter Odd := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hx' := Finset.mem_filter.mp hx
        have hxO := Finset.mem_filter.mp hx'.1
        have hx_le := (Finset.mem_Icc.mp (hS hxO.1)).2
        rcases heEv with ⟨ke, hke⟩
        rcases hxO.2 with ⟨kx, hkx⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨kx + ke, by omega⟩⟩
      have hdisj : Disjoint O₂ Q₂ := by
        rw [Finset.disjoint_left]
        intro y hyO hyQ
        rcases Finset.mem_image.mp hyQ with ⟨x, hxO, rfl⟩
        have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hxO).1).1
        have hyS : x + e ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hyO).1).1
        exact (isSumFree_iff.mp hsf) x (Finset.mem_coe.mpr hxS)
          e (Finset.mem_coe.mpr heS) (Finset.mem_coe.mpr hyS)
      have hQ₂_card : Q₂.card = O₂.card :=
        Finset.card_image_of_injective O₂ (fun x y h ↦ by omega)
      have hu := Finset.card_le_card (Finset.union_subset hO₂_sub hQ₂_sub)
      rw [Finset.card_union_of_disjoint hdisj, hQ₂_card] at hu
      have htot := card_odds_Ioc_le (a := e) (b := n + e) heEv
      have hsub_eq : n + e - e = n := by omega
      rw [hsub_eq] at htot
      omega

/-- **Sharp 0.47 Sum-Free Stability**:
Every sum-free `S ⊆ [1, n]` (`n ≥ 200`) with `47 * n ≤ 100 * #S` consists either entirely of odd
integers or entirely of integers strictly greater than `n / 4`. -/
private lemma sharp_sumfree_stability_47 {n : ℕ} (hn : 200 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hsf : IsSumFree (S : Set ℕ))
    (hcard : 47 * n ≤ 100 * S.card) :
    (∀ x ∈ S, Odd x) ∨ (∀ x ∈ S, n / 4 < x) := by
  set m := n / 2
  set SL := S.filter (· ≤ m)
  set SU := S.filter (fun x ↦ m < x)
  have hS_split : SL.card + SU.card = S.card := by
    have hdisj : Disjoint SL SU := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : SL ∪ SU = S := by
      ext x; simp only [SL, SU, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ if hxm : x ≤ m then Or.inl ⟨hx, hxm⟩ else Or.inr ⟨hx, by omega⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rcases SL.eq_empty_or_nonempty with hSL_empty | hSL_ne
  · right
    intro x hxS
    have hnot : x ∉ SL := hSL_empty ▸ Finset.notMem_empty x
    have : ¬ x ≤ m := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hxS, hle⟩)
    omega
  set a := SL.min' hSL_ne
  have ha_mem : a ∈ SL := Finset.min'_mem SL hSL_ne
  have ha_S : a ∈ S := (Finset.mem_filter.mp ha_mem).1
  have ha_le_m : a ≤ m := (Finset.mem_filter.mp ha_mem).2
  have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp (hS ha_S)).1
  have ha_min_S : ∀ x ∈ S, a ≤ x := by
    intro x hxS
    by_cases hxm : x ≤ m
    · exact Finset.min'_le SL x (Finset.mem_filter.mpr ⟨hxS, hxm⟩)
    · omega
  have hSL_sum_sub : sumSetNat SL SL ⊆ Finset.Icc a n := by
    intro z hz
    rcases mem_sumSetNat.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hax := ha_min_S x hx'.1
    have hay := ha_min_S y hy'.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_sub_a : S ⊆ Finset.Icc a n := fun x hx ↦
    Finset.mem_Icc.mpr ⟨ha_min_S x hx, (Finset.mem_Icc.mp (hS hx)).2⟩
  have hSL_sum_disj : Disjoint (sumSetNat SL SL) S := by
    rw [Finset.disjoint_left]; intro z hz hzS
    rcases mem_sumSetNat.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact (isSumFree_iff.mp hsf) x (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
      y (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) (Finset.mem_coe.mpr hzS)
  have hSL_sum_card : 2 * SL.card - 1 ≤ (sumSetNat SL SL).card := by
    have := card_sumSetNat_ge SL SL hSL_ne hSL_ne; omega
  have hSL_a_ub : 2 * SL.card + S.card + a ≤ n + 2 := by
    have hu := Finset.card_le_card (Finset.union_subset hSL_sum_sub hS_sub_a)
    rw [Finset.card_union_of_disjoint hSL_sum_disj, Nat.card_Icc] at hu
    have hSL_pos : 1 ≤ SL.card := Finset.card_pos.mpr hSL_ne
    omega
  have hS_half : 2 * S.card ≤ n + 1 := card_sumFree_le_half n hS hsf
  have hSU_lb : 41 * n ≤ 200 * SU.card + 100 := by omega
  have hSU_ne : SU.Nonempty := Finset.card_pos.mp (by omega)
  set P_SU := ((SU ×ˢ SU).filter (fun p ↦ p.2 < p.1)).image (fun p ↦ p.1 - p.2)
  have hP_sub : P_SU ⊆ Finset.Icc 1 m := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    have hxU := Finset.mem_filter.mp hxy.1.1
    have hyU := Finset.mem_filter.mp hxy.1.2
    have hx_le := (Finset.mem_Icc.mp (hS hxU.1)).2
    have hy_gt := hyU.2
    have hlt := hxy.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSL_sub_m : SL ⊆ Finset.Icc 1 m := fun x hx ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hx).1)).1,
      (Finset.mem_filter.mp hx).2⟩
  have hP_disj_SL : Disjoint P_SU SL := by
    rw [Finset.disjoint_left]; intro d hd hdSL
    rcases Finset.mem_image.mp hd with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    have hxS := (Finset.mem_filter.mp hxy.1.1).1
    have hyS := (Finset.mem_filter.mp hxy.1.2).1
    have hdS := (Finset.mem_filter.mp hdSL).1
    have hlt := hxy.2
    have hforb := (isSumFree_iff.mp hsf) (x - y) (Finset.mem_coe.mpr hdS)
      y (Finset.mem_coe.mpr hyS)
    have hsum : x - y + y = x := by omega
    rw [hsum] at hforb
    exact hforb (Finset.mem_coe.mpr hxS)
  have hP_ub : P_SU.card + SL.card ≤ m := by
    have hu := Finset.card_le_card (Finset.union_subset hP_sub hSL_sub_m)
    rw [Finset.card_union_of_disjoint hP_disj_SL, Nat.card_Icc] at hu
    omega
  have hDiff_SU_eq : (diffSet (SU.image Int.ofNat)).card = 2 * P_SU.card + 1 :=
    card_posDiff_eq_diffSet SU hSU_ne
  set c := SU.min' hSU_ne
  set M_U := SU.max' hSU_ne
  have hc_mem : c ∈ SU := Finset.min'_mem SU hSU_ne
  have hMU_mem : M_U ∈ SU := Finset.max'_mem SU hSU_ne
  have hc_gt : m < c := (Finset.mem_filter.mp hc_mem).2
  have hMU_le : M_U ≤ n := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hMU_mem).1)).2
  set SU0 := SU.image (fun x ↦ x - c)
  have hSU0_card : SU0.card = SU.card := by
    refine Finset.card_image_of_injOn (fun x hx y hy hxy ↦ ?_)
    have hx_ge : c ≤ x := Finset.min'_le SU x hx
    have hy_ge : c ≤ y := Finset.min'_le SU y hy
    omega
  have h0_SU0 : 0 ∈ SU0 := Finset.mem_image.mpr ⟨c, hc_mem, Nat.sub_self c⟩
  have hMU_sub_c_mem : M_U - c ∈ SU0 := Finset.mem_image.mpr ⟨M_U, hMU_mem, rfl⟩
  have hc_lt_MU : c < M_U := by
    by_contra hle
    have hEq : M_U = c := le_antisymm (not_lt.mp hle) (Finset.min'_le SU M_U hMU_mem)
    have hsub1 : SU ⊆ {c} := by
      intro x hx; rw [Finset.mem_singleton]
      have h1 := Finset.min'_le SU x hx; have h2 := Finset.le_max' SU x hx; omega
    have := Finset.card_le_card hsub1; simp at this; omega
  set d := SU0.gcd id
  have hd_dvd : ∀ y ∈ SU0, d ∣ y := fun y hy ↦ Finset.gcd_dvd hy
  have hd_pos : 0 < d :=
    Nat.pos_of_dvd_of_pos (hd_dvd (M_U - c) hMU_sub_c_mem) (by omega)
  set B := SU0.image (· / d)
  have hB_card : B.card = SU.card := by
    rw [← hSU0_card]
    refine Finset.card_image_of_injOn (fun x hx y hy hxy ↦ ?_)
    have hx_eq := Nat.mul_div_cancel' (hd_dvd x hx)
    have hy_eq := Nat.mul_div_cancel' (hd_dvd y hy)
    rw [← hx_eq, ← hy_eq, hxy]
  set L := (M_U - c) / d
  have hdL : d * L = M_U - c := Nat.mul_div_cancel' (hd_dvd (M_U - c) hMU_sub_c_mem)
  have hL_pos : 0 < L := by
    by_contra h0
    have hLz : L = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [hLz, mul_zero] at hdL
    omega
  have h0_B : 0 ∈ B := Finset.mem_image.mpr ⟨0, h0_SU0, Nat.zero_div d⟩
  have hL_B : L ∈ B := Finset.mem_image.mpr ⟨M_U - c, hMU_sub_c_mem, rfl⟩
  have hB_le : ∀ x ∈ B, x ≤ L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have hz_le : z ≤ M_U := Finset.le_max' SU z hz
    exact Nat.div_le_div_right (by omega)
  have hB_gcd : B.gcd id = 1 := by
    have hg_dvd : d * B.gcd id ∣ d := by
      refine Finset.dvd_gcd (fun y hy ↦ ?_)
      have h1 : B.gcd id ∣ y / d := Finset.gcd_dvd (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      rw [← Nat.mul_div_cancel' (hd_dvd y hy)]
      exact mul_dvd_mul_left d h1
    have hle1 : d * B.gcd id ≤ d := Nat.le_of_dvd hd_pos hg_dvd
    have hg_le1 : B.gcd id ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hle1) hd_pos
    have hg_pos : 0 < B.gcd id := Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hL_B) hL_pos
    omega
  have hDiff_B_le : (diffSet (B.image Int.ofNat)).card ≤ (diffSet (SU.image Int.ofNat)).card := by
    refine Finset.card_le_card_of_injOn (fun z ↦ (d : ℤ) * z) ?_ ?_
    · intro z hz
      rw [Finset.mem_coe] at hz ⊢
      rcases mem_diffSet.mp hz with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp ha₁ with ⟨b₁', hb₁', rfl⟩
      rcases Finset.mem_image.mp hb₁ with ⟨b₂', hb₂', rfl⟩
      rcases Finset.mem_image.mp hb₁' with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hb₂' with ⟨y₂, hy₂, rfl⟩
      rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
      have h1 := Nat.mul_div_cancel' (hd_dvd (x₁ - c) hy₁)
      have h2 := Nat.mul_div_cancel' (hd_dvd (x₂ - c) hy₂)
      have hx₁_ge : c ≤ x₁ := Finset.min'_le SU x₁ hx₁
      have hx₂_ge : c ≤ x₂ := Finset.min'_le SU x₂ hx₂
      refine mem_diffSet.mpr ⟨Int.ofNat x₁, Finset.mem_image.mpr ⟨x₁, hx₁, rfl⟩,
        Int.ofNat x₂, Finset.mem_image.mpr ⟨x₂, hx₂, rfl⟩, ?_⟩
      simp only [Int.ofNat_eq_natCast]
      have h1Z : (d : ℤ) * ((x₁ - c) / d : ℕ) = (x₁ : ℤ) - (c : ℤ) := by
        have : ((d * ((x₁ - c) / d) : ℕ) : ℤ) = ((x₁ - c : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast at this; omega
      have h2Z : (d : ℤ) * ((x₂ - c) / d : ℕ) = (x₂ : ℤ) - (c : ℤ) := by
        have : ((d * ((x₂ - c) / d) : ℕ) : ℤ) = ((x₂ - c : ℕ) : ℤ) := by exact_mod_cast h2
        push_cast at this; omega
      rw [mul_sub, h1Z, h2Z]; ring
    · intro z₁ _ z₂ _ h
      dsimp only at h
      exact mul_left_cancel₀ (by omega : (d : ℤ) ≠ 0) h
  have hsmall_B : 2 * (diffSet (B.image Int.ofNat)).card + 3 < 5 * B.card := by
    rw [hB_card]; omega
  have hFreiman : L + B.card ≤ (diffSet (B.image Int.ofNat)).card :=
    freiman_diff_diameter hL_pos h0_B hL_B hB_le hB_gcd hsmall_B
  have hL_ge : SU.card - 1 ≤ L := by
    have hsub : B ⊆ Finset.Icc 0 L := fun x hx ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le x, hB_le x hx⟩
    have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
  have hd_le_2 : d ≤ 2 := by
    by_contra hd3
    have h1 : 3 * (SU.card - 1) ≤ d * L := Nat.mul_le_mul (by omega) hL_ge
    omega
  have hd_cases : d = 1 ∨ d = 2 := by omega
  rcases hd_cases with hd1 | hd2
  · -- Case d = 1: prove n / 4 < a, hence ∀ x ∈ S, n / 4 < x
    right
    have hL_eq : M_U - c = L := by rw [← hdL, hd1, one_mul]
    have hL_ub : L + S.card + SL.card ≤ n + 1 := by omega
    have hbound_aSL : 3 * S.card ≤ a + SL.card + n + 2 := by
      by_cases haL : a ≤ L
      · set I_U := Finset.Icc c M_U
        have hSU_sub_IU : SU ⊆ I_U := fun x hx ↦
          Finset.mem_Icc.mpr ⟨Finset.min'_le SU x hx, Finset.le_max' SU x hx⟩
        have hIU_card : I_U.card = L + 1 := by rw [Nat.card_Icc]; omega
        have hmiss_eq : (I_U \ SU).card + SU.card = L + 1 := by
          rw [Finset.card_sdiff_add_card_eq_card hSU_sub_IU, hIU_card]
        set J := Finset.Icc c (M_U - a)
        have hJ_cover : J ⊆ (I_U \ SU) ∪ (I_U \ SU).image (fun z ↦ z - a) := by
          intro y hy
          rw [Finset.mem_Icc] at hy
          rw [Finset.mem_union]
          by_cases hySU : y ∈ SU
          · right
            refine Finset.mem_image.mpr ⟨y + a, ?_, by omega⟩
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hyaSU ↦ ?_⟩
            have hforb := (isSumFree_iff.mp hsf) a (Finset.mem_coe.mpr ha_S)
              y (Finset.mem_coe.mpr (Finset.mem_filter.mp hySU).1)
            rw [add_comm] at hforb
            exact hforb (Finset.mem_coe.mpr (Finset.mem_filter.mp hyaSU).1)
          · left
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hy.1, by omega⟩, hySU⟩
        have hJ_card : J.card ≤ 2 * (I_U \ SU).card := by
          calc J.card ≤ ((I_U \ SU) ∪ (I_U \ SU).image (fun z ↦ z - a)).card :=
                Finset.card_le_card hJ_cover
            _ ≤ (I_U \ SU).card + ((I_U \ SU).image (fun z ↦ z - a)).card :=
                Finset.card_union_le _ _
            _ ≤ (I_U \ SU).card + (I_U \ SU).card :=
                Nat.add_le_add_left Finset.card_image_le _
            _ = 2 * (I_U \ SU).card := by omega
        have hJc : J.card = L - a + 1 := by rw [Nat.card_Icc]; omega
        omega
      · omega
    have ha_gt : n / 4 < a := by omega
    intro x hxS
    have := ha_min_S x hxS
    omega
  · -- Case d = 2: all elements of SU have same parity; prove ∀ x ∈ S, Odd x
    left
    have hpar_SU : ∀ x ∈ SU, x % 2 = c % 2 := by
      intro x hx
      have hdiv : 2 ∣ x - c := hd2 ▸ hd_dvd (x - c) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rcases hdiv with ⟨q, hq⟩
      have hx_ge : c ≤ x := Finset.min'_le SU x hx
      omega
    have hS_par_split : (S.filter Odd).card + (S.filter Even).card = S.card := by
      have hdisj : Disjoint (S.filter Odd) (S.filter Even) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨t, ht⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨k, hk⟩
        omega
      have hunion : S.filter Odd ∪ S.filter Even = S := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · exact fun h ↦ h.elim And.left And.left
        · intro hx
          rcases Nat.even_or_odd x with hEv | hOdd
          · exact Or.inr ⟨hx, hEv⟩
          · exact Or.inl ⟨hx, hOdd⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rcases Nat.even_or_odd c with hcEv | hcOdd
    · -- Contradiction if SU ⊆ Evens
      exfalso
      have hc_mod : c % 2 = 0 := by rcases hcEv with ⟨k, hk⟩; omega
      set O := S.filter Odd
      set E := S.filter Even
      have hO_sub_SL : O ⊆ SL := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxOdd⟩
        refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
        by_contra hgt
        have hxSU : x ∈ SU := Finset.mem_filter.mpr ⟨hxS, by omega⟩
        have hxm := hpar_SU x hxSU
        rcases hxOdd with ⟨t, ht⟩
        omega
      have hO_ub : 100 * O.card ≤ 3 * n + 100 := by
        rcases O.eq_empty_or_nonempty with hOempty | hOne
        · rw [hOempty]; simp
        · have hsum_sub : sumSetNat O O ⊆ (Finset.Icc 1 n).filter Even := by
            intro z hz
            rcases mem_sumSetNat.mp hz with ⟨x, hx, y, hy, rfl⟩
            have hxL := (Finset.mem_filter.mp (hO_sub_SL hx)).2
            have hyL := (Finset.mem_filter.mp (hO_sub_SL hy)).2
            have hx1 := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hx).1)).1
            have hy1 := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hy).1)).1
            rcases (Finset.mem_filter.mp hx).2 with ⟨tx, htx⟩
            rcases (Finset.mem_filter.mp hy).2 with ⟨ty, hty⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨tx + ty + 1, by omega⟩⟩
          have hE_sub : E ⊆ (Finset.Icc 1 n).filter Even := fun x hx ↦
            Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
          have hdisj : Disjoint (sumSetNat O O) E := by
            rw [Finset.disjoint_left]; intro z hz hzE
            rcases mem_sumSetNat.mp hz with ⟨x, hx, y, hy, rfl⟩
            exact (isSumFree_iff.mp hsf) x (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
              y (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1)
              (Finset.mem_coe.mpr (Finset.mem_filter.mp hzE).1)
          have hsum_card : 2 * O.card - 1 ≤ (sumSetNat O O).card := by
            have := card_sumSetNat_ge O O hOne hOne; omega
          have hu := Finset.card_le_card (Finset.union_subset hsum_sub hE_sub)
          rw [Finset.card_union_of_disjoint hdisj] at hu
          have hev := card_evens_Icc_le n
          omega
      have hE_ub : 4 * E.card ≤ n + 2 := by
        set E2 := E.image (· / 2)
        have hE2_sub : E2 ⊆ Finset.Icc 1 m := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hxI := Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hx).1)
          rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hE2_sf : IsSumFree (E2 : Set ℕ) := by
          rw [isSumFree_iff]
          intro a₁ ha₁ b₁ hb₁ hab
          rcases Finset.mem_image.mp (Finset.mem_coe.mp ha₁) with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₁) with ⟨y, hy, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hab) with ⟨z, hz, hxyz⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨kx, hkx⟩
          rcases (Finset.mem_filter.mp hy).2 with ⟨ky, hky⟩
          rcases (Finset.mem_filter.mp hz).2 with ⟨kz, hkz⟩
          have hsum : x + y = z := by omega
          have hforb := (isSumFree_iff.mp hsf) x (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
            y (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1)
          rw [hsum] at hforb
          exact hforb (Finset.mem_coe.mpr (Finset.mem_filter.mp hz).1)
        have hE2_card : E2.card = E.card := by
          refine Finset.card_image_of_injOn (fun x hx y hy hxy ↦ ?_)
          rcases (Finset.mem_filter.mp hx).2 with ⟨kx, hkx⟩
          rcases (Finset.mem_filter.mp hy).2 with ⟨ky, hky⟩
          omega
        have := card_sumFree_le_half m hE2_sub hE2_sf
        omega
      omega
    · -- SU ⊆ Odds: prove S.filter Even = ∅
      have hc_mod : c % 2 = 1 := by rcases hcOdd with ⟨k, hk⟩; omega
      intro x hxS
      rcases Nat.even_or_odd x with hxEv | hxOdd
      · exfalso
        have hOdds_ub := one_even_kills_odds hS hsf hxS hxEv
        set E := S.filter Even
        set D_U := (SU.erase c).image (· - c)
        have hE_sub : E ⊆ (Finset.Icc 1 m).filter Even := by
          intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyS, hyEv⟩
          have hy_le : y ≤ m := by
            by_contra hgt
            have hySU : y ∈ SU := Finset.mem_filter.mpr ⟨hyS, by omega⟩
            have hym := hpar_SU y hySU
            rcases hyEv with ⟨k, hk⟩
            omega
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hyS)).1, hy_le⟩, hyEv⟩
        have hDU_sub : D_U ⊆ (Finset.Icc 1 m).filter Even := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          have hz_ne : z ≠ c := (Finset.mem_erase.mp hz).1
          have hzSU : z ∈ SU := Finset.mem_of_mem_erase hz
          have hz_ge : c ≤ z := Finset.min'_le SU z hzSU
          have hz_le : z ≤ n := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hzSU).1)).2
          have hzm := hpar_SU z hzSU
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨(z - c) / 2, by omega⟩⟩
        have hdisj : Disjoint E D_U := by
          rw [Finset.disjoint_left]; intro y hyE hyD
          rcases Finset.mem_image.mp hyD with ⟨z, hz, rfl⟩
          have hzSU : z ∈ SU := Finset.mem_of_mem_erase hz
          have hz_ge : c ≤ z := Finset.min'_le SU z hzSU
          have hforb := (isSumFree_iff.mp hsf) (z - c)
            (Finset.mem_coe.mpr (Finset.mem_filter.mp hyE).1)
            c (Finset.mem_coe.mpr (Finset.mem_filter.mp hc_mem).1)
          have hsum : z - c + c = z := by omega
          rw [hsum] at hforb
          exact hforb (Finset.mem_coe.mpr (Finset.mem_filter.mp hzSU).1)
        have hDU_card : D_U.card = SU.card - 1 := by
          rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hc_mem]
          intro z₁ hz₁ z₂ hz₂ h12
          dsimp only at h12
          have h1 := Finset.min'_le SU z₁ (Finset.mem_of_mem_erase hz₁)
          have h2 := Finset.min'_le SU z₂ (Finset.mem_of_mem_erase hz₂)
          omega
        have hu := Finset.card_le_card (Finset.union_subset hE_sub hDU_sub)
        rw [Finset.card_union_of_disjoint hdisj, hDU_card] at hu
        have hev := card_evens_Icc_le m
        omega
      · exact hxOdd


/-! ### Part 4: Green's Sum-Free Removal Lemma -/

private lemma fin3_sort_distinct {u v w : Fin 3} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (u = 0 ∧ v = 1 ∧ w = 2) ∨ (u = 0 ∧ w = 1 ∧ v = 2) ∨
    (v = 0 ∧ u = 1 ∧ w = 2) ∨ (v = 0 ∧ w = 1 ∧ u = 2) ∨
    (w = 0 ∧ u = 1 ∧ v = 2) ∨ (w = 0 ∧ v = 1 ∧ u = 2) := by
  have hu : u.val < 3 := u.isLt
  have hv : v.val < 3 := v.isLt
  have hw : w.val < 3 := w.isLt
  have huv' : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  have huw' : u.val ≠ w.val := fun h ↦ huw (Fin.ext h)
  have hvw' : v.val ≠ w.val := fun h ↦ hvw (Fin.ext h)
  by_cases hu0 : u.val = 0
  · by_cases hv1 : v.val = 1
    · left; exact ⟨Fin.ext hu0, Fin.ext hv1, Fin.ext (by omega)⟩
    · right; left; exact ⟨Fin.ext hu0, Fin.ext (by omega), Fin.ext (by omega)⟩
  · by_cases hv0 : v.val = 0
    · by_cases hu1 : u.val = 1
      · right; right; left; exact ⟨Fin.ext hv0, Fin.ext hu1, Fin.ext (by omega)⟩
      · right; right; right; left; exact ⟨Fin.ext hv0, Fin.ext (by omega), Fin.ext (by omega)⟩
    · have hw0 : w.val = 0 := by omega
      by_cases hu1 : u.val = 1
      · right; right; right; right; left; exact ⟨Fin.ext hw0, Fin.ext hu1, Fin.ext (by omega)⟩
      · right; right; right; right; right
        exact ⟨Fin.ext hw0, Fin.ext (by omega), Fin.ext (by omega)⟩

private def hasDiffMod (M : ℕ) (C : Finset ℕ) (x y : ZMod M) : Prop :=
  ∃ a ∈ C, (a : ZMod M) = y - x

private def removalGraph (M : ℕ) (C : Finset ℕ) : SimpleGraph (Fin 3 × ZMod M) where
  Adj u v := (u.1 < v.1 ∧ hasDiffMod M C u.2 v.2) ∨ (v.1 < u.1 ∧ hasDiffMod M C v.2 u.2)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

private lemma green_sumfree_removal {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ C ⊆ Finset.Icc 1 n,
      (((C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ C)).card : ℝ) < δ * (n : ℝ) ^ 2 →
      ∃ C' ⊆ C, IsSumFree (C' : Set ℕ) ∧ ((C \ C').card : ℝ) < η * (n : ℝ) := by
  classical
  set ε' : ℝ := η / 100
  have hε' : 0 < ε' := by positivity
  refine ⟨SimpleGraph.triangleRemovalBound ε', SimpleGraph.triangleRemovalBound_pos hε', ?_⟩
  intro n hn C hC htri
  set M : ℕ := 2 * n + 1
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨by omega⟩
  have hzmod_inj : ∀ a b : ℕ, a < M → b < M → (a : ZMod M) = (b : ZMod M) → a = b := by
    intro a b ha hb hab
    have h1 : ((a : ZMod M).val) = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
    have h2 : ((b : ZMod M).val) = b := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb]
    rw [← h1, ← h2, hab]
  set G := removalGraph M C
  set triSet := (C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ C)
  let φ : ZMod M × (ℕ × ℕ) → Finset (Fin 3 × ZMod M) := fun q ↦
    {((0 : Fin 3), q.1), ((1 : Fin 3), q.1 + (q.2.1 : ZMod M)),
      ((2 : Fin 3), q.1 + (q.2.1 : ZMod M) + (q.2.2 : ZMod M))}
  have hclq_sub : G.cliqueFinset 3 ⊆ ((Finset.univ : Finset (ZMod M)) ×ˢ triSet).image φ := by
    intro t ht
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at ht
    rcases ht with ⟨u, v, w, huv, huw, hvw, rfl⟩
    have hne_uv : u.1 ≠ v.1 := by rintro heq; rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hne_uw : u.1 ≠ w.1 := by rintro heq; rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hne_vw : v.1 ≠ w.1 := by rintro heq; rcases hvw with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hord : ∃ p₀ p₁ p₂ : Fin 3 × ZMod M,
        ({u, v, w} : Finset (Fin 3 × ZMod M)) = {p₀, p₁, p₂} ∧
        p₀.1 = 0 ∧ p₁.1 = 1 ∧ p₂.1 = 2 ∧ G.Adj p₀ p₁ ∧ G.Adj p₁ p₂ ∧ G.Adj p₀ p₂ := by
      rcases fin3_sort_distinct hne_uv hne_uw hne_vw with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨u, v, w, rfl, h0, h1, h2, huv, hvw, huw⟩
      · exact ⟨u, w, v, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
          h0, h1, h2, huw, hvw.symm, huv⟩
      · exact ⟨v, u, w, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
          h0, h1, h2, huv.symm, huw, hvw⟩
      · exact ⟨v, w, u, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
          h0, h1, h2, hvw, huw.symm, huv.symm⟩
      · exact ⟨w, u, v, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
          h0, h1, h2, huw.symm, huv, hvw.symm⟩
      · exact ⟨w, v, u, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
          h0, h1, h2, hvw.symm, huv.symm, huw.symm⟩
    rcases hord with ⟨p₀, p₁, p₂, heq_set, hp₀, hp₁, hp₂, h01, h12, h02⟩
    have h01' : hasDiffMod M C p₀.2 p₁.2 := by
      rcases h01 with ⟨_, h⟩ | ⟨hlt, _⟩
      · exact h
      · rw [hp₀, hp₁] at hlt; exact absurd hlt (by decide)
    have h12' : hasDiffMod M C p₁.2 p₂.2 := by
      rcases h12 with ⟨_, h⟩ | ⟨hlt, _⟩
      · exact h
      · rw [hp₁, hp₂] at hlt; exact absurd hlt (by decide)
    have h02' : hasDiffMod M C p₀.2 p₂.2 := by
      rcases h02 with ⟨_, h⟩ | ⟨hlt, _⟩
      · exact h
      · rw [hp₀, hp₂] at hlt; exact absurd hlt (by decide)
    rcases h01' with ⟨a, haC, ha_eq⟩
    rcases h12' with ⟨b, hbC, hb_eq⟩
    rcases h02' with ⟨c, hcC, hc_eq⟩
    have ha_le : a ≤ n := (Finset.mem_Icc.mp (hC haC)).2
    have hb_le : b ≤ n := (Finset.mem_Icc.mp (hC hbC)).2
    have hc_le : c ≤ n := (Finset.mem_Icc.mp (hC hcC)).2
    have hab_eq_c : a + b = c := by
      apply hzmod_inj (a + b) c (by omega) (by omega)
      push_cast
      rw [ha_eq, hb_eq, hc_eq]
      ring
    have hab_mem : (a, b) ∈ triSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haC, hbC⟩, hab_eq_c ▸ hcC⟩
    rw [heq_set]
    refine Finset.mem_image.mpr ⟨(p₀.2, (a, b)),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hab_mem⟩, ?_⟩
    dsimp only [φ]
    have hp₀_eq : p₀ = ((0 : Fin 3), p₀.2) := Prod.ext hp₀ rfl
    have hp₁_eq : p₁ = ((1 : Fin 3), p₀.2 + (a : ZMod M)) :=
      Prod.ext hp₁ (by rw [ha_eq]; ring)
    have hp₂_eq : p₂ = ((2 : Fin 3), p₀.2 + (a : ZMod M) + (b : ZMod M)) :=
      Prod.ext hp₂ (by rw [ha_eq, hb_eq]; ring)
    rw [hp₀_eq, hp₁_eq, hp₂_eq]
  have hclq_card_nat : (G.cliqueFinset 3).card ≤ M * triSet.card := by
    calc (G.cliqueFinset 3).card
        ≤ (((Finset.univ : Finset (ZMod M)) ×ˢ triSet).image φ).card := Finset.card_le_card hclq_sub
      _ ≤ ((Finset.univ : Finset (ZMod M)) ×ˢ triSet).card := Finset.card_image_le
      _ = M * triSet.card := by rw [Finset.card_product, Finset.card_univ, ZMod.card]
  have hcardV : Fintype.card (Fin 3 × ZMod M) = 3 * M := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hG_clq : ((G.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound ε' * (Fintype.card (Fin 3 × ZMod M) : ℝ) ^ 3 := by
    have hM_gt_n : (n : ℝ) < (M : ℝ) := by exact_mod_cast (show n < M by omega)
    have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
    have hδ_pos : (0 : ℝ) < SimpleGraph.triangleRemovalBound ε' :=
      SimpleGraph.triangleRemovalBound_pos hε'
    have hcast : ((G.cliqueFinset 3).card : ℝ) ≤ (M : ℝ) * (triSet.card : ℝ) := by
      exact_mod_cast hclq_card_nat
    have hstep1 : (M : ℝ) * (triSet.card : ℝ) <
        (M : ℝ) * (SimpleGraph.triangleRemovalBound ε' * (n : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_left htri hM_posR
    have hstep2 : (M : ℝ) * (SimpleGraph.triangleRemovalBound ε' * (n : ℝ) ^ 2) ≤
        SimpleGraph.triangleRemovalBound ε' * (3 * (M : ℝ)) ^ 3 := by
      have hn2 : (n : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
      have h1 : (M : ℝ) * (n : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
        calc (M : ℝ) * (n : ℝ) ^ 2 ≤ (M : ℝ) * (M : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hn2 hM_posR.le
          _ = (M : ℝ) ^ 3 := by ring
      have h2 : (M : ℝ) ^ 3 ≤ (3 * (M : ℝ)) ^ 3 := by
        have hM3 : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
        nlinarith [show (3 * (M : ℝ)) ^ 3 = 27 * (M : ℝ) ^ 3 by ring]
      have h3 : (M : ℝ) * (n : ℝ) ^ 2 ≤ (3 * (M : ℝ)) ^ 3 := le_trans h1 h2
      calc (M : ℝ) * (SimpleGraph.triangleRemovalBound ε' * (n : ℝ) ^ 2)
          = SimpleGraph.triangleRemovalBound ε' * ((M : ℝ) * (n : ℝ) ^ 2) := by ring
        _ ≤ SimpleGraph.triangleRemovalBound ε' * (3 * (M : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left h3 hδ_pos.le
    rw [hcardV]
    push_cast
    linarith
  obtain ⟨G', hG'_le, hdecG', hrem_lt, hG'_tf⟩ := SimpleGraph.triangle_removal hG_clq
  let : DecidableRel G'.Adj := hdecG'
  set remEdges := G.edgeFinset \ G'.edgeFinset
  have hrem_card : (remEdges.card : ℝ) < 9 * ε' * (M : ℝ) ^ 2 := by
    have hsub : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'_le
    have hdiff : (remEdges.card : ℝ) = (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [hdiff]
    rw [hcardV] at hrem_lt
    push_cast at hrem_lt
    linarith
  let remA : ℕ → Finset (Sym2 (Fin 3 × ZMod M)) := fun a ↦
    remEdges.filter fun e ↦
      ∃ (i j : Fin 3) (x : ZMod M), i < j ∧ e = s((i, x), (j, x + (a : ZMod M)))
  have hdisj : Set.PairwiseDisjoint (C : Set ℕ) remA := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hea heb
    rcases (Finset.mem_filter.mp hea).2 with ⟨i₁, j₁, x₁, hlt₁, he₁⟩
    rcases (Finset.mem_filter.mp heb).2 with ⟨i₂, j₂, x₂, hlt₂, he₂⟩
    rw [he₁, Sym2.eq_iff] at he₂
    rcases he₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : x₁ = x₂ := congrArg Prod.snd h1
      have hsum : x₁ + (a : ZMod M) = x₂ + (b : ZMod M) := congrArg Prod.snd h2
      rw [hx] at hsum
      have hab_z : (a : ZMod M) = (b : ZMod M) := add_left_cancel hsum
      have ha_le : a ≤ n := (Finset.mem_Icc.mp (hC ha)).2
      have hb_le : b ≤ n := (Finset.mem_Icc.mp (hC hb)).2
      exact hab (hzmod_inj a b (by omega) (by omega) hab_z)
    · have hi : i₁ = j₂ := congrArg Prod.fst h1
      have hj : j₁ = i₂ := congrArg Prod.fst h2
      rw [hi, hj] at hlt₁
      exact lt_asymm hlt₁ hlt₂
  have hsum_remA : ∑ a ∈ C, (remA a).card ≤ remEdges.card := by
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card ?_
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨a, _, hea⟩
    exact (Finset.mem_filter.mp hea).1
  set C' := C.filter (fun a ↦ 3 * (remA a).card < M)
  refine ⟨C', Finset.filter_subset _ _, ?_, ?_⟩
  · -- IsSumFree C'
    rw [isSumFree_iff]
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have hab' := Finset.mem_filter.mp (Finset.mem_coe.mp hab)
    let c := a + b
    let S₁ := (Finset.univ : Finset (ZMod M)).filter
      (fun x ↦ s(((0 : Fin 3), x), ((1 : Fin 3), x + (a : ZMod M))) ∈ remA a)
    let S₂ := (Finset.univ : Finset (ZMod M)).filter
      (fun x ↦ s(((1 : Fin 3), x + (a : ZMod M)), ((2 : Fin 3), x + (c : ZMod M))) ∈ remA b)
    let S₃ := (Finset.univ : Finset (ZMod M)).filter
      (fun x ↦ s(((0 : Fin 3), x), ((2 : Fin 3), x + (c : ZMod M))) ∈ remA c)
    have hcov : (Finset.univ : Finset (ZMod M)) ⊆ S₁ ∪ (S₂ ∪ S₃) := by
      intro x _
      let u₀ : Fin 3 × ZMod M := (0, x)
      let u₁ : Fin 3 × ZMod M := (1, x + (a : ZMod M))
      let u₂ : Fin 3 × ZMod M := (2, x + (c : ZMod M))
      have hG01 : G.Adj u₀ u₁ :=
        Or.inl ⟨by dsimp [u₀, u₁]; decide, ⟨a, ha'.1, by dsimp [u₀, u₁]; ring⟩⟩
      have hG12 : G.Adj u₁ u₂ :=
        Or.inl ⟨by dsimp [u₁, u₂]; decide, ⟨b, hb'.1, by dsimp [u₁, u₂, c]; push_cast; ring⟩⟩
      have hG02 : G.Adj u₀ u₂ :=
        Or.inl ⟨by dsimp [u₀, u₂]; decide, ⟨c, hab'.1, by dsimp [u₀, u₂]; ring⟩⟩
      have hnot_all : ¬ (G'.Adj u₀ u₁ ∧ G'.Adj u₁ u₂ ∧ G'.Adj u₀ u₂) := by
        rintro ⟨h01, h12, h02⟩
        have hclq : G'.IsNClique 3 {u₀, u₁, u₂} :=
          SimpleGraph.is3Clique_iff.mpr ⟨u₀, u₁, u₂, h01, h02, h12, rfl⟩
        exact hG'_tf {u₀, u₁, u₂} hclq
      by_cases h01 : G'.Adj u₀ u₁
      · by_cases h12 : G'.Adj u₁ u₂
        · have h02 : ¬ G'.Adj u₀ u₂ := fun h ↦ hnot_all ⟨h01, h12, h⟩
          refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
            exact ⟨hG02, h02⟩
          · exact ⟨0, 2, x, by decide, rfl⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
            exact ⟨hG12, h12⟩
          · refine ⟨1, 2, x + (a : ZMod M), by decide, ?_⟩
            have hc_eq : x + (c : ZMod M) = x + (a : ZMod M) + (b : ZMod M) := by
              dsimp [c]; push_cast; ring
            rw [hc_eq]
      · refine Finset.mem_union_left _ ?_
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
          exact ⟨hG01, h01⟩
        · exact ⟨0, 1, x, by decide, rfl⟩
    have hS₁ : S₁.card ≤ (remA a).card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦ s(((0 : Fin 3), x), ((1 : Fin 3), x + (a : ZMod M))))
        (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) ?_
      intro x₁ _ x₂ _ heq
      dsimp only at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Prod.snd h1
      · exact absurd (congrArg Prod.fst h1) (by dsimp only; decide)
    have hS₂ : S₂.card ≤ (remA b).card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦ s(((1 : Fin 3), x + (a : ZMod M)), ((2 : Fin 3), x + (c : ZMod M))))
        (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) ?_
      intro x₁ _ x₂ _ heq
      dsimp only at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact add_right_cancel (congrArg Prod.snd h1)
      · exact absurd (congrArg Prod.fst h1) (by dsimp only; decide)
    have hS₃ : S₃.card ≤ (remA c).card := by
      refine Finset.card_le_card_of_injOn
        (fun x ↦ s(((0 : Fin 3), x), ((2 : Fin 3), x + (c : ZMod M))))
        (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) ?_
      intro x₁ _ x₂ _ heq
      dsimp only at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Prod.snd h1
      · exact absurd (congrArg Prod.fst h1) (by dsimp only; decide)
    have hM_le : M ≤ S₁.card + S₂.card + S₃.card := by
      calc M = (Finset.univ : Finset (ZMod M)).card := by rw [Finset.card_univ, ZMod.card]
        _ ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hcov
        _ ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
        _ ≤ S₁.card + (S₂.card + S₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = S₁.card + S₂.card + S₃.card := by omega
    have ha3 : 3 * (remA a).card < M := ha'.2
    have hb3 : 3 * (remA b).card < M := hb'.2
    have hc3 : 3 * (remA c).card < M := hab'.2
    omega
  · -- Size of C \ C'
    have hbad_nat : M * (C \ C').card ≤ 3 * remEdges.card := by
      calc M * (C \ C').card
          = ∑ _a ∈ C \ C', M := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ C \ C', 3 * (remA a).card := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            rcases Finset.mem_sdiff.mp ha with ⟨haC, haC'⟩
            have : ¬ (3 * (remA a).card < M) := fun h ↦ haC' (Finset.mem_filter.mpr ⟨haC, h⟩)
            omega
        _ = 3 * ∑ a ∈ C \ C', (remA a).card := by rw [Finset.mul_sum]
        _ ≤ 3 * ∑ a ∈ C, (remA a).card :=
            Nat.mul_le_mul_left 3 (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
        _ ≤ 3 * remEdges.card := Nat.mul_le_mul_left 3 hsum_remA
    have hbadR : (M : ℝ) * ((C \ C').card : ℝ) ≤ 3 * (remEdges.card : ℝ) := by
      exact_mod_cast hbad_nat
    have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
    have hM_le_3n : (M : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (show M ≤ 3 * n by omega)
    have hlt : (M : ℝ) * ((C \ C').card : ℝ) < (M : ℝ) * (η * (n : ℝ)) := by
      calc (M : ℝ) * ((C \ C').card : ℝ)
          ≤ 3 * (remEdges.card : ℝ) := hbadR
        _ < 3 * (9 * ε' * (M : ℝ) ^ 2) := by linarith
        _ = (M : ℝ) * (27 / 100 * η * (M : ℝ)) := by dsimp [ε']; ring
        _ ≤ (M : ℝ) * (27 / 100 * η * (3 * (n : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hM_posR.le
            exact mul_le_mul_of_nonneg_left hM_le_3n (by positivity)
        _ < (M : ℝ) * (η * (n : ℝ)) := by
            have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
            refine mul_lt_mul_of_pos_left ?_ hM_posR
            have hηn : (0 : ℝ) < η * (n : ℝ) := mul_pos hη hn_posR
            linarith
    exact lt_of_mul_lt_mul_left hlt hM_posR.le


/-! ### Part 5: 3-Uniform Schur Hypergraph Container Lemma -/

private def schurTriples (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p ↦ p.1 < p.2 ∧ p.1 + p.2 ∈ A)

private def schurLink (A : Finset ℕ) (v : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p ↦ p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ (p.1 + p.2 = v ∨ v + p.1 = p.2))

private lemma sum_card_schurLink_ge {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) :
    3 * (schurTriples A).card ≤ ∑ v ∈ A, (schurLink A v).card := by
  have hv_ge : ∀ v ∈ A,
      ((schurTriples A).filter (fun p ↦ p.1 = v)).card +
      ((schurTriples A).filter (fun p ↦ p.2 = v)).card +
      ((schurTriples A).filter (fun p ↦ p.1 + p.2 = v)).card ≤ (schurLink A v).card := by
    intro v hv
    set L₁ := ((schurTriples A).filter (fun p ↦ p.1 = v)).image (fun p ↦ (p.2, p.1 + p.2))
    set L₂ := ((schurTriples A).filter (fun p ↦ p.2 = v)).image (fun p ↦ (p.1, p.1 + p.2))
    set L₃ := (schurTriples A).filter (fun p ↦ p.1 + p.2 = v)
    have hL₁_sub : L₁ ⊆ schurLink A v := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨htri, rfl⟩
      rcases Finset.mem_filter.mp htri with ⟨hab, hlt, hsum⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have ha1 := (Finset.mem_Icc.mp (hA ha)).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb, hsum⟩, by omega, by omega, by omega, Or.inr rfl⟩
    have hL₂_sub : L₂ ⊆ schurLink A v := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨htri, rfl⟩
      rcases Finset.mem_filter.mp htri with ⟨hab, hlt, hsum⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have ha1 := (Finset.mem_Icc.mp (hA ha)).1
      have hb1 := (Finset.mem_Icc.mp (hA hb)).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hsum⟩, by omega, by omega, by omega, Or.inr (by omega)⟩
    have hL₃_sub : L₃ ⊆ schurLink A v := by
      intro ⟨a, b⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨htri, hveq⟩
      rcases Finset.mem_filter.mp htri with ⟨hab, hlt, _⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have ha1 := (Finset.mem_Icc.mp (hA ha)).1
      have hb1 := (Finset.mem_Icc.mp (hA hb)).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt, by omega, by omega, Or.inl hveq⟩
    have hd12 : Disjoint L₁ L₂ := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hp₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hp₂, heq⟩
      have h1a := (Finset.mem_filter.mp hp₁).2
      have h1lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
      have h2b := (Finset.mem_filter.mp hp₂).2
      have h2lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
      have : a₂ = b₁ := congrArg Prod.fst heq
      omega
    have hd13 : Disjoint L₁ L₃ := by
      rw [Finset.disjoint_left]; intro q h1 h3
      rcases Finset.mem_image.mp h1 with ⟨⟨a₁, b₁⟩, hp₁, rfl⟩
      have h1a : a₁ = v := (Finset.mem_filter.mp hp₁).2
      have h3v : b₁ + (a₁ + b₁) = v := (Finset.mem_filter.mp h3).2
      have ha1 := (Finset.mem_Icc.mp (hA hv)).1
      have h1lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
      omega
    have hd23 : Disjoint L₂ L₃ := by
      rw [Finset.disjoint_left]; intro q h2 h3
      rcases Finset.mem_image.mp h2 with ⟨⟨a₂, b₂⟩, hp₂, rfl⟩
      have h2b : b₂ = v := (Finset.mem_filter.mp hp₂).2
      have h3v : a₂ + (a₂ + b₂) = v := (Finset.mem_filter.mp h3).2
      have hb1 := (Finset.mem_Icc.mp (hA hv)).1
      have ha₂ : a₂ ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).1
      have ha2_1 := (Finset.mem_Icc.mp (hA ha₂)).1
      omega
    have hL₁_card : L₁.card = ((schurTriples A).filter (fun p ↦ p.1 = v)).card := by
      refine Finset.card_image_of_injOn ?_
      intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hf : b₁ = b₂ := congrArg Prod.fst heq
      exact Prod.ext (by omega) hf
    have hL₂_card : L₂.card = ((schurTriples A).filter (fun p ↦ p.2 = v)).card := by
      refine Finset.card_image_of_injOn ?_
      intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hf : a₁ = a₂ := congrArg Prod.fst heq
      exact Prod.ext hf (by omega)
    have hunion : L₁ ∪ (L₂ ∪ L₃) ⊆ schurLink A v :=
      Finset.union_subset hL₁_sub (Finset.union_subset hL₂_sub hL₃_sub)
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
      Finset.card_union_of_disjoint hd23, hL₁_card, hL₂_card] at hcard
    omega
  have hsum1 : ∑ v ∈ A, ((schurTriples A).filter (fun p ↦ p.1 = v)).card = (schurTriples A).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
        fun hp ↦ ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, hp, rfl⟩⟩
    · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum2 : ∑ v ∈ A, ((schurTriples A).filter (fun p ↦ p.2 = v)).card = (schurTriples A).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
        fun hp ↦ ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2, hp, rfl⟩⟩
    · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum3 : ∑ v ∈ A, ((schurTriples A).filter (fun p ↦ p.1 + p.2 = v)).card = (schurTriples A).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
        fun hp ↦ ⟨p.1 + p.2, (Finset.mem_filter.mp hp).2.2, hp, rfl⟩⟩
    · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc 3 * (schurTriples A).card
      = (∑ v ∈ A, ((schurTriples A).filter (fun p ↦ p.1 = v)).card) +
        (∑ v ∈ A, ((schurTriples A).filter (fun p ↦ p.2 = v)).card) +
        (∑ v ∈ A, ((schurTriples A).filter (fun p ↦ p.1 + p.2 = v)).card) := by
          rw [hsum1, hsum2, hsum3]; omega
    _ = ∑ v ∈ A, (((schurTriples A).filter (fun p ↦ p.1 = v)).card +
          ((schurTriples A).filter (fun p ↦ p.2 = v)).card +
          ((schurTriples A).filter (fun p ↦ p.1 + p.2 = v)).card) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ ≤ ∑ v ∈ A, (schurLink A v).card := Finset.sum_le_sum hv_ge

private lemma schurLink_pair_deg_le_two (p : ℕ × ℕ) (T : Finset ℕ) :
    (T.filter (fun v ↦ p.1 + p.2 = v ∨ v + p.1 = p.2)).card ≤ 2 := by
  have hsub : T.filter (fun v ↦ p.1 + p.2 = v ∨ v + p.1 = p.2) ⊆ {p.1 + p.2, p.2 - p.1} := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (Finset.mem_filter.mp hv).2 with h | h <;> omega
  exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

private lemma schurLink_no_edge_in_sumFree {A I : Finset ℕ} (hsf : IsSumFree (I : Set ℕ))
    {v : ℕ} (hvI : v ∈ I) {p : ℕ × ℕ} (hp : p ∈ schurLink A v) :
    ¬ (p.1 ∈ I ∧ p.2 ∈ I) := by
  rintro ⟨h1, h2⟩
  rcases (Finset.mem_filter.mp hp).2 with ⟨_, _, _, h | h⟩
  · have hforb := (isSumFree_iff.mp hsf) p.1 (Finset.mem_coe.mpr h1) p.2 (Finset.mem_coe.mpr h2)
    rw [h] at hforb
    exact hforb (Finset.mem_coe.mpr hvI)
  · have hforb := (isSumFree_iff.mp hsf) v (Finset.mem_coe.mpr hvI) p.1 (Finset.mem_coe.mpr h1)
    rw [h] at hforb
    exact hforb (Finset.mem_coe.mpr h2)

/-- Deterministic maximum-score vertex in a nonempty `Finset ℕ`. -/
private def maxScoreVertex (f : ℕ → ℕ) (A : Finset ℕ) (hA : A.Nonempty) : ℕ :=
  let M := (A.image f).max' (hA.image f)
  have hne : (A.filter (fun v ↦ f v = M)).Nonempty := by
    have hM := Finset.max'_mem (A.image f) (hA.image f)
    rcases Finset.mem_image.mp hM with ⟨v, hvA, hvM⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hvM⟩⟩
  (A.filter (fun v ↦ f v = M)).min' hne

private lemma maxScoreVertex_mem (f : ℕ → ℕ) (A : Finset ℕ) (hA : A.Nonempty) :
    maxScoreVertex f A hA ∈ A := by
  dsimp [maxScoreVertex]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private lemma maxScoreVertex_eq_max (f : ℕ → ℕ) (A : Finset ℕ) (hA : A.Nonempty) :
    f (maxScoreVertex f A hA) = (A.image f).max' (hA.image f) := by
  unfold maxScoreVertex
  dsimp only
  have hne : (A.filter (fun v ↦ f v = (A.image f).max' (hA.image f))).Nonempty := by
    rcases Finset.mem_image.mp (Finset.max'_mem (A.image f) (hA.image f)) with ⟨v, hvA, hvM⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hvM⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

private lemma maxScoreVertex_ge (f : ℕ → ℕ) (A : Finset ℕ) (hA : A.Nonempty)
    {u : ℕ} (hu : u ∈ A) : f u ≤ f (maxScoreVertex f A hA) := by
  rw [maxScoreVertex_eq_max f A hA]
  exact Finset.le_max' (A.image f) (f u) (Finset.mem_image_of_mem f hu)

/-- Degree of `w` inside `B` with respect to an edge set `G ⊆ {(x, y) : x < y}`. -/
private def deg2 (G : Finset (ℕ × ℕ)) (B : Finset ℕ) (w : ℕ) : ℕ :=
  (B.filter (fun u ↦ (w, u) ∈ G ∨ (u, w) ∈ G)).card

private lemma deg2_le_two_mul_T {n : ℕ} {G : Finset (ℕ × ℕ)} {T B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 n)
    (hG : ∀ p ∈ G, p.1 < p.2 ∧ ∃ v ∈ T, p.1 + p.2 = v ∨ v + p.1 = p.2)
    (w : ℕ) : deg2 G B w ≤ 2 * T.card := by
  unfold deg2
  have hsub : B.filter (fun u ↦ (w, u) ∈ G ∨ (u, w) ∈ G) ⊆
      T.biUnion (fun v ↦ if v ≤ w then ({v + w, w - v} : Finset ℕ) else {v + w, v - w}) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huB, hwu | huw⟩
    · rcases hG (w, u) hwu with ⟨hlt, v, hvT, hor⟩
      refine Finset.mem_biUnion.mpr ⟨v, hvT, ?_⟩
      split_ifs with hvw <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;>
        rcases hor with heq | heq <;> omega
    · rcases hG (u, w) huw with ⟨hlt, v, hvT, hor⟩
      have hu1 := (Finset.mem_Icc.mp (hB huB)).1
      refine Finset.mem_biUnion.mpr ⟨v, hvT, ?_⟩
      split_ifs with hvw <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;>
        rcases hor with heq | heq <;> omega
  calc (B.filter (fun u ↦ (w, u) ∈ G ∨ (u, w) ∈ G)).card
      ≤ (T.biUnion (fun v ↦ if v ≤ w then ({v + w, w - v} : Finset ℕ) else {v + w, v - w})).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ T, (if v ≤ w then ({v + w, w - v} : Finset ℕ) else {v + w, v - w}).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ T, 2 := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        split_ifs <;> exact Finset.card_le_two
    _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_edges_touching_le {n : ℕ} {G : Finset (ℕ × ℕ)} {T U X : Finset ℕ}
    (hU : U ⊆ Finset.Icc 1 n)
    (hG : ∀ p ∈ G, p.1 < p.2 ∧ p.1 ∈ U ∧ p.2 ∈ U ∧ ∃ v ∈ T, p.1 + p.2 = v ∨ v + p.1 = p.2) :
    (G.filter (fun p ↦ p.1 ∈ X ∨ p.2 ∈ X)).card ≤ X.card * (2 * T.card) := by
  have hcov : G.filter (fun p ↦ p.1 ∈ X ∨ p.2 ∈ X) ⊆
      X.biUnion (fun w ↦ G.filter (fun p ↦ p.1 = w ∨ p.2 = w)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpG, h1 | h2⟩
    · exact Finset.mem_biUnion.mpr ⟨p.1, h1, Finset.mem_filter.mpr ⟨hpG, Or.inl rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨p.2, h2, Finset.mem_filter.mpr ⟨hpG, Or.inr rfl⟩⟩
  have hdeg_le : ∀ w ∈ X, (G.filter (fun p ↦ p.1 = w ∨ p.2 = w)).card ≤ 2 * T.card := by
    intro w _
    have hinj : (G.filter (fun p ↦ p.1 = w ∨ p.2 = w)).card ≤ deg2 G U w := by
      refine Finset.card_le_card_of_injOn (fun p ↦ if p.1 = w then p.2 else p.1) ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hpG, h1 | h2⟩
        · have hpU := (hG p hpG).2.2.1
          rw [Finset.mem_coe]; simp only [h1, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨hpU, Or.inl (by rwa [← h1])⟩
        · have hlt := (hG p hpG).1
          have hpU := (hG p hpG).2.1
          have hne : p.1 ≠ w := by omega
          rw [Finset.mem_coe]; simp only [hne, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨hpU, Or.inr (by rwa [← h2])⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨hpG₁, h1₁ | h2₁⟩ <;>
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨hpG₂, h1₂ | h2₂⟩
        · simp only [h1₁, h1₂, ↓reduceIte] at heq
          exact Prod.ext (h1₁.trans h1₂.symm) heq
        · have hlt₁ := (hG p₁ hpG₁).1; have hlt₂ := (hG p₂ hpG₂).1
          have hne₂ : p₂.1 ≠ w := by omega
          simp only [h1₁, hne₂, ↓reduceIte] at heq; omega
        · have hlt₁ := (hG p₁ hpG₁).1; have hlt₂ := (hG p₂ hpG₂).1
          have hne₁ : p₁.1 ≠ w := by omega
          simp only [hne₁, h1₂, ↓reduceIte] at heq; omega
        · have hlt₁ := (hG p₁ hpG₁).1; have hlt₂ := (hG p₂ hpG₂).1
          have hne₁ : p₁.1 ≠ w := by omega
          have hne₂ : p₂.1 ≠ w := by omega
          simp only [hne₁, hne₂, ↓reduceIte] at heq
          exact Prod.ext heq (h2₁.trans h2₂.symm)
    exact le_trans hinj (deg2_le_two_mul_T hU (fun p hp ↦ ⟨(hG p hp).1, (hG p hp).2.2.2⟩) w)
  calc (G.filter (fun p ↦ p.1 ∈ X ∨ p.2 ∈ X)).card
      ≤ (X.biUnion (fun w ↦ G.filter (fun p ↦ p.1 = w ∨ p.2 = w))).card := Finset.card_le_card hcov
    _ ≤ ∑ w ∈ X, (G.filter (fun p ↦ p.1 = w ∨ p.2 = w)).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ X, (2 * T.card) := Finset.sum_le_sum hdeg_le
    _ = X.card * (2 * T.card) := by rw [Finset.sum_const, smul_eq_mul]

private lemma two_mul_card_induced_eq_sum_deg2 {G : Finset (ℕ × ℕ)} {B : Finset ℕ}
    (hG : ∀ p ∈ G, p.1 < p.2) :
    2 * (G.filter (fun p ↦ p.1 ∈ B ∧ p.2 ∈ B)).card = ∑ w ∈ B, deg2 G B w := by
  set GB := G.filter (fun p ↦ p.1 ∈ B ∧ p.2 ∈ B)
  have h1 : ∑ w ∈ B, (GB.filter (fun p ↦ p.1 = w)).card = GB.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨p.1, (Finset.mem_filter.mp hp).2.1, hp, rfl⟩⟩
    · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p ha hb
      exact huv ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have h2 : ∑ w ∈ B, (GB.filter (fun p ↦ p.2 = w)).card = GB.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨p.2, (Finset.mem_filter.mp hp).2.2, hp, rfl⟩⟩
    · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p ha hb
      exact huv ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hw_eq : ∀ w ∈ B,
      (GB.filter (fun p ↦ p.1 = w)).card + (GB.filter (fun p ↦ p.2 = w)).card = deg2 G B w := by
    intro w hw
    set S₁ := B.filter (fun u ↦ (w, u) ∈ G)
    set S₂ := B.filter (fun u ↦ (u, w) ∈ G)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have := hG (w, u) (Finset.mem_filter.mp h1).2
      have := hG (u, w) (Finset.mem_filter.mp h2).2
      omega
    have hunion : S₁ ∪ S₂ = B.filter (fun u ↦ (w, u) ∈ G ∨ (u, w) ∈ G) := by
      ext u; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hc1 : (GB.filter (fun p ↦ p.1 = w)).card = S₁.card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpGB, hp1⟩
        rcases Finset.mem_filter.mp hpGB with ⟨hpG, _, hp2B⟩
        exact Finset.mem_filter.mpr ⟨hp2B, hp1 ▸ hpG⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huB, hwu⟩
        exact ⟨(w, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwu, hw, huB⟩, rfl⟩, rfl⟩
    have hc2 : (GB.filter (fun p ↦ p.2 = w)).card = S₂.card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpGB, hp2⟩
        rcases Finset.mem_filter.mp hpGB with ⟨hpG, hp1B, _⟩
        exact Finset.mem_filter.mpr ⟨hp1B, hp2 ▸ hpG⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huB, huw⟩
        exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huw, huB, hw⟩, rfl⟩, rfl⟩
    rw [hc1, hc2, ← Finset.card_union_of_disjoint hdisj, hunion]; rfl
  calc 2 * GB.card
      = (∑ w ∈ B, (GB.filter (fun p ↦ p.1 = w)).card) +
        (∑ w ∈ B, (GB.filter (fun p ↦ p.2 = w)).card) := by rw [h1, h2]; omega
    _ = ∑ w ∈ B, ((GB.filter (fun p ↦ p.1 = w)).card + (GB.filter (fun p ↦ p.2 = w)).card) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ w ∈ B, deg2 G B w := Finset.sum_congr rfl hw_eq

/-- Stage 1 loop of the 3-uniform Schur container algorithm. -/
private def stage1Loop (q n s : ℕ) (Q : ℕ → Bool) :
    ℕ → Finset ℕ → Finset ℕ → Finset (ℕ × ℕ) → Finset ℕ × Finset ℕ × Finset (ℕ × ℕ)
  | 0, A, T, G => (A, T, G)
  | k + 1, A, T, G =>
    if h : A.Nonempty ∧ n ^ 2 ≤ 8 * q * (schurTriples A).card ∧ T.card < s then
      let v := maxScoreVertex (fun u ↦ (schurLink A u).card) A h.1
      if Q v then
        stage1Loop q n s Q k (A.erase v) (insert v T) (G ∪ schurLink A v)
      else
        stage1Loop q n s Q k (A.erase v) T G
    else
      (A, T, G)

private lemma stage1Loop_T_mono (q n s : ℕ) (Q : ℕ → Bool) :
    ∀ (k : ℕ) (A T : Finset ℕ) (G : Finset (ℕ × ℕ)),
      T ⊆ (stage1Loop q n s Q k A T G).2.1
  | 0, _, _, _ => Finset.Subset.refl _
  | k + 1, A, T, G => by
    unfold stage1Loop
    dsimp only
    split_ifs
    · exact Finset.Subset.trans (Finset.subset_insert _ _) (stage1Loop_T_mono q n s Q k _ _ _)
    · exact stage1Loop_T_mono q n s Q k _ _ _
    · exact Finset.Subset.refl _

private lemma stage1Loop_congr {q n s : ℕ} {Q₁ Q₂ : ℕ → Bool} :
    ∀ (k : ℕ) (A T : Finset ℕ) (G : Finset (ℕ × ℕ)),
      Disjoint A T →
      (∀ v ∈ A, Q₂ v = true → Q₁ v = true) →
      (∀ v ∈ (stage1Loop q n s Q₁ k A T G).2.1 \ T, Q₂ v = true) →
      stage1Loop q n s Q₂ k A T G = stage1Loop q n s Q₁ k A T G
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, A, T, G, hdisj, hsub, hmem => by
    by_cases h : A.Nonempty ∧ n ^ 2 ≤ 8 * q * (schurTriples A).card ∧ T.card < s
    · set v := maxScoreVertex (fun u ↦ (schurLink A u).card) A h.1
      have hvA : v ∈ A := maxScoreVertex_mem _ A h.1
      have hvT : v ∉ T := Finset.disjoint_left.mp hdisj hvA
      have hdisj' : Disjoint (A.erase v) T :=
        Finset.disjoint_of_subset_left (Finset.erase_subset v A) hdisj
      have hdisj_ins : Disjoint (A.erase v) (insert v T) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase v A, hdisj'⟩
      have hsub' : ∀ u ∈ A.erase v, Q₂ u = true → Q₁ u = true :=
        fun u hu ↦ hsub u (Finset.mem_of_mem_erase hu)
      by_cases hQ1 : Q₁ v = true
      · have hstep1 : stage1Loop q n s Q₁ (k + 1) A T G =
            stage1Loop q n s Q₁ k (A.erase v) (insert v T) (G ∪ schurLink A v) := by
          conv_lhs => unfold stage1Loop
          dsimp only; split_ifs; rfl
        have hv_end : v ∈ (stage1Loop q n s Q₁ (k + 1) A T G).2.1 := by
          rw [hstep1]
          exact stage1Loop_T_mono q n s Q₁ k _ _ _ (Finset.mem_insert_self v T)
        have hQ2 : Q₂ v = true := hmem v (Finset.mem_sdiff.mpr ⟨hv_end, hvT⟩)
        have hstep2 : stage1Loop q n s Q₂ (k + 1) A T G =
            stage1Loop q n s Q₂ k (A.erase v) (insert v T) (G ∪ schurLink A v) := by
          conv_lhs => unfold stage1Loop
          dsimp only; split_ifs; rfl
        rw [hstep2, hstep1]
        apply stage1Loop_congr k (A.erase v) (insert v T) (G ∪ schurLink A v) hdisj_ins hsub'
        intro u hu
        rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
        have huT : u ∉ T := fun h' ↦ hu2 (Finset.mem_insert_of_mem h')
        exact hmem u (Finset.mem_sdiff.mpr ⟨hstep1.symm ▸ hu1, huT⟩)
      · have hQ2 : ¬ (Q₂ v = true) := fun h2 ↦ hQ1 (hsub v hvA h2)
        have hstep1 : stage1Loop q n s Q₁ (k + 1) A T G =
            stage1Loop q n s Q₁ k (A.erase v) T G := by
          conv_lhs => unfold stage1Loop
          dsimp only; split_ifs; rfl
        have hstep2 : stage1Loop q n s Q₂ (k + 1) A T G =
            stage1Loop q n s Q₂ k (A.erase v) T G := by
          conv_lhs => unfold stage1Loop
          dsimp only; split_ifs; rfl
        rw [hstep2, hstep1]
        apply stage1Loop_congr k (A.erase v) T G hdisj' hsub'
        intro u hu
        exact hmem u (hstep1.symm ▸ hu)
    · unfold stage1Loop; dsimp only; split_ifs; rfl

private lemma stage1Loop_props {q n s : ℕ} (hn : 1 ≤ n)
    {I U : Finset ℕ} (hU : U ⊆ Finset.Icc 1 n) (hsf : IsSumFree (I : Set ℕ)) :
    ∀ (k : ℕ) (A T : Finset ℕ) (G : Finset (ℕ × ℕ)) (E : Finset (ℕ × (ℕ × ℕ))),
      A.card ≤ k →
      A ⊆ U →
      T ⊆ U →
      T ⊆ I →
      Disjoint A T →
      I ∩ U ⊆ A ∪ T →
      T.card ≤ s →
      (∀ p ∈ G, p.1 < p.2 ∧ p.1 ∈ U ∧ p.2 ∈ U ∧ ¬ (p.1 ∈ I ∧ p.2 ∈ I) ∧
        ∃ v ∈ T, p.1 + p.2 = v ∨ v + p.1 = p.2) →
      (∀ x ∈ E, x.1 ∈ T ∧ x.2 ∈ G ∧ (x.2.1 + x.2.2 = x.1 ∨ x.1 + x.2.1 = x.2.2)) →
      3 * T.card * n ≤ 8 * q * E.card →
      let res := stage1Loop q n s (fun x ↦ decide (x ∈ I)) k A T G
      res.1 ⊆ U ∧ res.2.1 ⊆ U ∧ res.2.1 ⊆ I ∧
      Disjoint res.1 res.2.1 ∧ I ∩ U ⊆ res.1 ∪ res.2.1 ∧
      res.2.1.card ≤ s ∧
      (8 * q * (schurTriples res.1).card < n ^ 2 ∨ res.2.1.card = s) ∧
      (∀ p ∈ res.2.2, p.1 < p.2 ∧ p.1 ∈ U ∧ p.2 ∈ U ∧ ¬ (p.1 ∈ I ∧ p.2 ∈ I) ∧
        ∃ v ∈ res.2.1, p.1 + p.2 = v ∨ v + p.1 = p.2) ∧
      3 * res.2.1.card * n ≤ 16 * q * res.2.2.card := by
  intro k
  induction k with
  | zero =>
    intro A T G E hk hAU hTU hTI hdisj hcov hTs hG hE hE_lb
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hA0
    have hE_le_2G : E.card ≤ 2 * G.card := by
      have hpart : E.card = ∑ p ∈ G, (E.filter (fun x ↦ x.2 = p)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hx ↦ ⟨x.2, (hE x hx).2.1, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
        · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      calc ∑ p ∈ G, (E.filter (fun x ↦ x.2 = p)).card
          ≤ ∑ p ∈ G, (T.filter (fun v ↦ p.1 + p.2 = v ∨ v + p.1 = p.2)).card := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
            · intro x hx
              rcases Finset.mem_filter.mp (Finset.mem_coe.mp hx) with ⟨hxE, hxp⟩
              rcases hE x hxE with ⟨hxT, _, hor⟩
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxT, hxp ▸ hor⟩)
            · intro x₁ hx₁ x₂ hx₂ heq
              exact Prod.ext heq ((Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2.symm)
        _ ≤ ∑ _p ∈ G, 2 := Finset.sum_le_sum fun p _ ↦ schurLink_pair_deg_le_two p T
        _ = 2 * G.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    refine ⟨hAU, hTU, hTI, hdisj, hcov, hTs, Or.inl ?_, hG, ?_⟩
    · simp [schurTriples]; positivity
    · have h1 := Nat.mul_le_mul_left (8 * q) hE_le_2G
      have h2 : 8 * q * (2 * G.card) = 16 * q * G.card := by ring
      rw [h2] at h1
      exact le_trans hE_lb h1
  | succ k ih =>
    intro A T G E hk hAU hTU hTI hdisj hcov hTs hG hE hE_lb
    unfold stage1Loop
    dsimp only
    split_ifs with h hQv
    · set v := maxScoreVertex (fun u ↦ (schurLink A u).card) A h.1
      have hvA : v ∈ A := maxScoreVertex_mem _ A h.1
      have hvU : v ∈ U := hAU hvA
      have hvI : v ∈ I := of_decide_eq_true hQv
      have hvT : v ∉ T := Finset.disjoint_left.mp hdisj hvA
      have hcard_er : (A.erase v).card ≤ k := by rw [Finset.card_erase_of_mem hvA]; omega
      have hAU' : A.erase v ⊆ U := Finset.Subset.trans (Finset.erase_subset v A) hAU
      have hTU' : insert v T ⊆ U := Finset.insert_subset_iff.mpr ⟨hvU, hTU⟩
      have hTI' : insert v T ⊆ I := Finset.insert_subset_iff.mpr ⟨hvI, hTI⟩
      have hdisj' : Disjoint (A.erase v) (insert v T) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase v A, Finset.disjoint_of_subset_left (Finset.erase_subset v A) hdisj⟩
      have hcov' : I ∩ U ⊆ A.erase v ∪ insert v T := by
        intro x hx
        rcases Finset.mem_union.mp (hcov hx) with hxA | hxT
        · by_cases hxv : x = v
          · exact Finset.mem_union_right _ (hxv ▸ Finset.mem_insert_self v T)
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxv, hxA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hxT)
      have hTs' : (insert v T).card ≤ s := by rw [Finset.card_insert_of_notMem hvT]; omega
      have hG' : ∀ p ∈ G ∪ schurLink A v,
          p.1 < p.2 ∧ p.1 ∈ U ∧ p.2 ∈ U ∧ ¬ (p.1 ∈ I ∧ p.2 ∈ I) ∧
          ∃ u ∈ insert v T, p.1 + p.2 = u ∨ u + p.1 = p.2 := by
        intro p hp
        rcases Finset.mem_union.mp hp with hpG | hpL
        · rcases hG p hpG with ⟨h1, h2, h3, h4, u, huT, hu⟩
          exact ⟨h1, h2, h3, h4, u, Finset.mem_insert_of_mem huT, hu⟩
        · rcases Finset.mem_filter.mp hpL with ⟨hpAA, hlt, _, _, hor⟩
          rcases Finset.mem_product.mp hpAA with ⟨hp1, hp2⟩
          exact ⟨hlt, hAU hp1, hAU hp2, schurLink_no_edge_in_sumFree hsf hvI hpL,
            v, Finset.mem_insert_self v T, hor⟩
      set Enew := (schurLink A v).image (fun p ↦ (v, p))
      have hE_disj : Disjoint E Enew := by
        rw [Finset.disjoint_left]; intro x hxE hxNew
        rcases Finset.mem_image.mp hxNew with ⟨p, _, rfl⟩
        exact hvT (hE (v, p) hxE).1
      have hEnew_card : Enew.card = (schurLink A v).card := by
        refine Finset.card_image_of_injOn fun p₁ _ p₂ _ heq ↦ congrArg Prod.snd heq
      have hdeg_lb : 3 * n ≤ 8 * q * (schurLink A v).card := by
        have hA_sub_Icc : A ⊆ Finset.Icc 1 n := Finset.Subset.trans hAU hU
        have hA_card : A.card ≤ n := by
          have := Finset.card_le_card hA_sub_Icc; simp only [Nat.card_Icc] at this; omega
        have hsum_le : ∑ u ∈ A, (schurLink A u).card ≤ A.card * (schurLink A v).card := by
          calc ∑ u ∈ A, (schurLink A u).card
              ≤ ∑ _u ∈ A, (schurLink A v).card :=
                Finset.sum_le_sum fun u hu ↦ maxScoreVertex_ge (fun w ↦ (schurLink A w).card) A h.1 hu
            _ = A.card * (schurLink A v).card := by rw [Finset.sum_const, smul_eq_mul]
        have h3tri := sum_card_schurLink_ge hA_sub_Icc
        have h1 : 3 * (n * n) ≤ 24 * q * (schurTriples A).card := by
          have h' := h.2.1; rw [sq] at h'
          have := Nat.mul_le_mul_left 3 h'
          have : 3 * (8 * q * (schurTriples A).card) = 24 * q * (schurTriples A).card := by ring
          omega
        have h2 : 24 * q * (schurTriples A).card ≤ 8 * q * (A.card * (schurLink A v).card) := by
          have := Nat.mul_le_mul_left (8 * q) (le_trans h3tri hsum_le)
          have : 8 * q * (3 * (schurTriples A).card) = 24 * q * (schurTriples A).card := by ring
          omega
        have h3 : 8 * q * (A.card * (schurLink A v).card) ≤ 8 * q * (n * (schurLink A v).card) :=
          Nat.mul_le_mul_left (8 * q) (Nat.mul_le_mul_right _ hA_card)
        have h4 : n * (3 * n) ≤ n * (8 * q * (schurLink A v).card) := by
          calc n * (3 * n) = 3 * (n * n) := by ring
            _ ≤ 8 * q * (n * (schurLink A v).card) := le_trans h1 (le_trans h2 h3)
            _ = n * (8 * q * (schurLink A v).card) := by ring
        exact Nat.le_of_mul_le_mul_left h4 (by omega)
      have hE' : ∀ x ∈ E ∪ Enew,
          x.1 ∈ insert v T ∧ x.2 ∈ G ∪ schurLink A v ∧
          (x.2.1 + x.2.2 = x.1 ∨ x.1 + x.2.1 = x.2.2) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxE | hxN
        · rcases hE x hxE with ⟨h1, h2, h3⟩
          exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_union_left _ h2, h3⟩
        · rcases Finset.mem_image.mp hxN with ⟨p, hpL, rfl⟩
          exact ⟨Finset.mem_insert_self v T, Finset.mem_union_right _ hpL,
            (Finset.mem_filter.mp hpL).2.2.2.2⟩
      have hE'_lb : 3 * (insert v T).card * n ≤ 8 * q * (E ∪ Enew).card := by
        rw [Finset.card_insert_of_notMem hvT, Finset.card_union_of_disjoint hE_disj, hEnew_card]
        have : 3 * (T.card + 1) * n = 3 * T.card * n + 3 * n := by ring
        have : 8 * q * (E.card + (schurLink A v).card) =
            8 * q * E.card + 8 * q * (schurLink A v).card := by ring
        omega
      exact ih (A.erase v) (insert v T) (G ∪ schurLink A v) (E ∪ Enew)
        hcard_er hAU' hTU' hTI' hdisj' hcov' hTs' hG' hE' hE'_lb
    · set v := maxScoreVertex (fun u ↦ (schurLink A u).card) A h.1
      have hvA : v ∈ A := maxScoreVertex_mem _ A h.1
      have hvI : v ∉ I := fun hvI ↦ hQv (decide_eq_true hvI)
      have hcard_er : (A.erase v).card ≤ k := by rw [Finset.card_erase_of_mem hvA]; omega
      have hAU' : A.erase v ⊆ U := Finset.Subset.trans (Finset.erase_subset v A) hAU
      have hdisj' : Disjoint (A.erase v) T :=
        Finset.disjoint_of_subset_left (Finset.erase_subset v A) hdisj
      have hcov' : I ∩ U ⊆ A.erase v ∪ T := by
        intro x hx
        rcases Finset.mem_union.mp (hcov hx) with hxA | hxT
        · have hxv : x ≠ v := fun heq ↦ hvI (heq ▸ (Finset.mem_inter.mp hx).1)
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxv, hxA⟩)
        · exact Finset.mem_union_right _ hxT
      exact ih (A.erase v) T G E hcard_er hAU' hTU hTI hdisj' hcov' hTs hG hE hE_lb
    · have hstop : 8 * q * (schurTriples A).card < n ^ 2 ∨ T.card = s := by
        by_cases hAne : A.Nonempty
        · by_cases htri : n ^ 2 ≤ 8 * q * (schurTriples A).card
          · right
            have : ¬ T.card < s := fun hlt ↦ h ⟨hAne, htri, hlt⟩
            omega
          · left; omega
        · left
          rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
          simp [schurTriples]; positivity
      have hE_le_2G : E.card ≤ 2 * G.card := by
        have hpart : E.card = ∑ p ∈ G, (E.filter (fun x ↦ x.2 = p)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hx ↦ ⟨x.2, (hE x hx).2.1, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
          · intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart]
        calc ∑ p ∈ G, (E.filter (fun x ↦ x.2 = p)).card
            ≤ ∑ p ∈ G, (T.filter (fun v ↦ p.1 + p.2 = v ∨ v + p.1 = p.2)).card := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
              · intro x hx
                rcases Finset.mem_filter.mp (Finset.mem_coe.mp hx) with ⟨hxE, hxp⟩
                rcases hE x hxE with ⟨hxT, _, hor⟩
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxT, hxp ▸ hor⟩)
              · intro x₁ hx₁ x₂ hx₂ heq
                exact Prod.ext heq ((Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2.trans
                  (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2.symm)
          _ ≤ ∑ _p ∈ G, 2 := Finset.sum_le_sum fun p _ ↦ schurLink_pair_deg_le_two p T
          _ = 2 * G.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hG_lb : 3 * T.card * n ≤ 16 * q * G.card := by
        have h1 := Nat.mul_le_mul_left (8 * q) hE_le_2G
        have h2 : 8 * q * (2 * G.card) = 16 * q * G.card := by ring
        rw [h2] at h1
        exact le_trans hE_lb h1
      exact ⟨hAU, hTU, hTI, hdisj, hcov, hTs, hstop, hG, hG_lb⟩

/-- Stage 2 (Kleitman–Winston) loop on the 2-graph `G₀`. -/
private def stage2Loop (q s : ℕ) (G₀ : Finset (ℕ × ℕ)) (Q : ℕ → Bool) :
    ℕ → Finset ℕ → Finset ℕ → Finset ℕ × Finset ℕ
  | 0, B, T₂ => (B, T₂)
  | k + 1, B, T₂ =>
    if hB : B.Nonempty then
      let w := maxScoreVertex (deg2 G₀ B) B hB
      if s ≤ 8 * q * deg2 G₀ B w then
        if Q w then
          stage2Loop q s G₀ Q k ((B.erase w).filter (fun u ↦ ¬ ((w, u) ∈ G₀ ∨ (u, w) ∈ G₀)))
            (insert w T₂)
        else
          stage2Loop q s G₀ Q k (B.erase w) T₂
      else
        (B, T₂)
    else
      (B, T₂)

private lemma stage2Loop_T_mono (q s : ℕ) (G₀ : Finset (ℕ × ℕ)) (Q : ℕ → Bool) :
    ∀ (k : ℕ) (B T₂ : Finset ℕ), T₂ ⊆ (stage2Loop q s G₀ Q k B T₂).2
  | 0, _, _ => Finset.Subset.refl _
  | k + 1, B, T₂ => by
    unfold stage2Loop
    dsimp only
    split_ifs
    · exact Finset.Subset.trans (Finset.subset_insert _ _) (stage2Loop_T_mono q s G₀ Q k _ _)
    · exact stage2Loop_T_mono q s G₀ Q k _ _
    · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _

private lemma stage2Loop_congr {q s : ℕ} {G₀ : Finset (ℕ × ℕ)} {Q₁ Q₂ : ℕ → Bool} :
    ∀ (k : ℕ) (B T₂ : Finset ℕ),
      Disjoint B T₂ →
      (∀ w ∈ B, Q₂ w = true → Q₁ w = true) →
      (∀ w ∈ (stage2Loop q s G₀ Q₁ k B T₂).2 \ T₂, Q₂ w = true) →
      stage2Loop q s G₀ Q₂ k B T₂ = stage2Loop q s G₀ Q₁ k B T₂
  | 0, _, _, _, _, _ => rfl
  | k + 1, B, T₂, hdisj, hsub, hmem => by
    by_cases hB : B.Nonempty
    · set w := maxScoreVertex (deg2 G₀ B) B hB
      by_cases hdeg : s ≤ 8 * q * deg2 G₀ B w
      · have hwB : w ∈ B := maxScoreVertex_mem _ B hB
        have hwT : w ∉ T₂ := Finset.disjoint_left.mp hdisj hwB
        have hB'_sub : (B.erase w).filter (fun u ↦ ¬ ((w, u) ∈ G₀ ∨ (u, w) ∈ G₀)) ⊆ B.erase w :=
          Finset.filter_subset _ _
        by_cases hQ1 : Q₁ w = true
        · have hstep1 : stage2Loop q s G₀ Q₁ (k + 1) B T₂ =
              stage2Loop q s G₀ Q₁ k ((B.erase w).filter (fun u ↦ ¬ ((w, u) ∈ G₀ ∨ (u, w) ∈ G₀)))
                (insert w T₂) := by
            conv_lhs => unfold stage2Loop
            dsimp only; split_ifs; rfl
          have hw_end : w ∈ (stage2Loop q s G₀ Q₁ (k + 1) B T₂).2 := by
            rw [hstep1]
            exact stage2Loop_T_mono q s G₀ Q₁ k _ _ (Finset.mem_insert_self w T₂)
          have hQ2 : Q₂ w = true := hmem w (Finset.mem_sdiff.mpr ⟨hw_end, hwT⟩)
          have hstep2 : stage2Loop q s G₀ Q₂ (k + 1) B T₂ =
              stage2Loop q s G₀ Q₂ k ((B.erase w).filter (fun u ↦ ¬ ((w, u) ∈ G₀ ∨ (u, w) ∈ G₀)))
                (insert w T₂) := by
            conv_lhs => unfold stage2Loop
            dsimp only; split_ifs; rfl
          rw [hstep2, hstep1]
          have hdisj_ins : Disjoint ((B.erase w).filter (fun u ↦ ¬ ((w, u) ∈ G₀ ∨ (u, w) ∈ G₀)))
              (insert w T₂) := by
            rw [Finset.disjoint_insert_right]
            exact ⟨fun h ↦ Finset.notMem_erase w B (hB'_sub h),
              Finset.disjoint_of_subset_left
                (Finset.Subset.trans hB'_sub (Finset.erase_subset w B)) hdisj⟩
          have hsub' : ∀ u ∈ (B.erase w).filter (fun u ↦ ¬ ((w, u) ∈ G₀ ∨ (u, w) ∈ G₀)),
              Q₂ u = true → Q₁ u = true :=
            fun u hu ↦ hsub u (Finset.mem_of_mem_erase (hB'_sub hu))
          apply stage2Loop_congr k _ (insert w T₂) hdisj_ins hsub'
          intro u hu
          rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
          have huT : u ∉ T₂ := fun h' ↦ hu2 (Finset.mem_insert_of_mem h')
          exact hmem u (Finset.mem_sdiff.mpr ⟨hstep1.symm ▸ hu1, huT⟩)
        · have hQ2 : ¬ (Q₂ w = true) := fun h2 ↦ hQ1 (hsub w hwB h2)
          have hstep1 : stage2Loop q s G₀ Q₁ (k + 1) B T₂ =
              stage2Loop q s G₀ Q₁ k (B.erase w) T₂ := by
            conv_lhs => unfold stage2Loop
            dsimp only; split_ifs; rfl
          have hstep2 : stage2Loop q s G₀ Q₂ (k + 1) B T₂ =
              stage2Loop q s G₀ Q₂ k (B.erase w) T₂ := by
            conv_lhs => unfold stage2Loop
            dsimp only; split_ifs; rfl
          rw [hstep2, hstep1]
          have hdisj' : Disjoint (B.erase w) T₂ :=
            Finset.disjoint_of_subset_left (Finset.erase_subset w B) hdisj
          have hsub' : ∀ u ∈ B.erase w, Q₂ u = true → Q₁ u = true :=
            fun u hu ↦ hsub u (Finset.mem_of_mem_erase hu)
          apply stage2Loop_congr k (B.erase w) T₂ hdisj' hsub'
          intro u hu
          exact hmem u (hstep1.symm ▸ hu)
      · unfold stage2Loop; dsimp only; split_ifs; rfl
    · unfold stage2Loop; dsimp only; split_ifs; rfl

private lemma stage2Loop_props {q s : ℕ} {G₀ : Finset (ℕ × ℕ)} {I B₀ : Finset ℕ}
    (hG₀ : ∀ p ∈ G₀, p.1 < p.2 ∧ ¬ (p.1 ∈ I ∧ p.2 ∈ I)) :
    ∀ (k : ℕ) (B T₂ : Finset ℕ),
      B.card ≤ k →
      B ⊆ B₀ →
      T₂ ⊆ B₀ →
      T₂ ⊆ I →
      Disjoint B T₂ →
      I ∩ B₀ ⊆ B ∪ T₂ →
      s * T₂.card + 8 * q * B.card ≤ 8 * q * B₀.card →
      let res := stage2Loop q s G₀ (fun x ↦ decide (x ∈ I)) k B T₂
      res.1 ⊆ B₀ ∧ res.2 ⊆ B₀ ∧ res.2 ⊆ I ∧
      Disjoint res.1 res.2 ∧ I ∩ B₀ ⊆ res.1 ∪ res.2 ∧
      s * res.2.card ≤ 8 * q * B₀.card ∧
      ∀ w ∈ res.1, 8 * q * deg2 G₀ res.1 w < s := by
  intro k
  induction k with
  | zero =>
    intro B T₂ hk hBB₀ hTB₀ hTI hdisj hcov hpot
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hB0
    exact ⟨hBB₀, hTB₀, hTI, hdisj, hcov, by simp only [Finset.card_empty, mul_zero, add_zero] at hpot; exact hpot, fun w hw ↦ absurd hw (Finset.notMem_empty w)⟩
  | succ k ih =>
    intro B T₂ hk hBB₀ hTB₀ hTI hdisj hcov hpot
    unfold stage2Loop
    dsimp only
    split_ifs with hB hdeg hQw
    · set w := maxScoreVertex (deg2 G₀ B) B hB
      have hwB : w ∈ B := maxScoreVertex_mem _ B hB
      have hwI : w ∈ I := of_decide_eq_true hQw
      have hwT : w ∉ T₂ := Finset.disjoint_left.mp hdisj hwB
      set B' := (B.erase w).filter (fun u ↦ ¬ ((w, u) ∈ G₀ ∨ (u, w) ∈ G₀))
      have hB'_sub : B' ⊆ B.erase w := Finset.filter_subset _ _
      have hcard_er : B'.card ≤ k := by
        have h1 : B'.card ≤ (B.erase w).card := Finset.card_le_card hB'_sub
        rw [Finset.card_erase_of_mem hwB] at h1; omega
      have hBB₀' : B' ⊆ B₀ := Finset.Subset.trans hB'_sub (Finset.Subset.trans (Finset.erase_subset w B) hBB₀)
      have hTB₀' : insert w T₂ ⊆ B₀ := Finset.insert_subset_iff.mpr ⟨hBB₀ hwB, hTB₀⟩
      have hTI' : insert w T₂ ⊆ I := Finset.insert_subset_iff.mpr ⟨hwI, hTI⟩
      have hdisj' : Disjoint B' (insert w T₂) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨fun h ↦ Finset.notMem_erase w B (hB'_sub h),
          Finset.disjoint_of_subset_left
            (Finset.Subset.trans hB'_sub (Finset.erase_subset w B)) hdisj⟩
      have hcov' : I ∩ B₀ ⊆ B' ∪ insert w T₂ := by
        intro x hx
        rcases Finset.mem_union.mp (hcov hx) with hxB | hxT
        · by_cases hxw : x = w
          · exact Finset.mem_union_right _ (hxw ▸ Finset.mem_insert_self w T₂)
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxw, hxB⟩, ?_⟩)
            rintro (hwx | hxw_e)
            · exact (hG₀ (w, x) hwx).2 ⟨hwI, (Finset.mem_inter.mp hx).1⟩
            · exact (hG₀ (x, w) hxw_e).2 ⟨(Finset.mem_inter.mp hx).1, hwI⟩
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hxT)
      have hB'_card_add : B'.card + deg2 G₀ B w + 1 = B.card := by
        have hnb_eq : (B.erase w).filter (fun u ↦ (w, u) ∈ G₀ ∨ (u, w) ∈ G₀) =
            B.filter (fun u ↦ (w, u) ∈ G₀ ∨ (u, w) ∈ G₀) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, huB⟩, h⟩; exact ⟨huB, h⟩
          · rintro ⟨huB, h⟩
            have hne : u ≠ w := by
              rintro rfl
              rcases h with h1 | h1 <;> have := (hG₀ (w, w) h1).1 <;> omega
            exact ⟨⟨hne, huB⟩, h⟩
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := B.erase w) (p := fun u ↦ (w, u) ∈ G₀ ∨ (u, w) ∈ G₀)
        rw [hnb_eq] at hsplit
        have her := Finset.card_erase_of_mem hwB
        have hpos : 1 ≤ B.card := Finset.card_pos.mpr hB
        change deg2 G₀ B w + B'.card = (B.erase w).card at hsplit
        omega
      have hpot' : s * (insert w T₂).card + 8 * q * B'.card ≤ 8 * q * B₀.card := by
        rw [Finset.card_insert_of_notMem hwT]
        have hmul1 : s * (T₂.card + 1) = s * T₂.card + s := by ring
        have hmul2 : 8 * q * B.card = 8 * q * B'.card + 8 * q * deg2 G₀ B w + 8 * q := by
          rw [← hB'_card_add]; ring
        omega
      exact ih B' (insert w T₂) hcard_er hBB₀' hTB₀' hTI' hdisj' hcov' hpot'
    · set w := maxScoreVertex (deg2 G₀ B) B hB
      have hwB : w ∈ B := maxScoreVertex_mem _ B hB
      have hwI : w ∉ I := fun hwI ↦ hQw (decide_eq_true hwI)
      have hcard_er : (B.erase w).card ≤ k := by rw [Finset.card_erase_of_mem hwB]; omega
      have hBB₀' : B.erase w ⊆ B₀ := Finset.Subset.trans (Finset.erase_subset w B) hBB₀
      have hdisj' : Disjoint (B.erase w) T₂ :=
        Finset.disjoint_of_subset_left (Finset.erase_subset w B) hdisj
      have hcov' : I ∩ B₀ ⊆ B.erase w ∪ T₂ := by
        intro x hx
        rcases Finset.mem_union.mp (hcov hx) with hxB | hxT
        · have hxw : x ≠ w := fun heq ↦ hwI (heq ▸ (Finset.mem_inter.mp hx).1)
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxw, hxB⟩)
        · exact Finset.mem_union_right _ hxT
      have hpot' : s * T₂.card + 8 * q * (B.erase w).card ≤ 8 * q * B₀.card := by
        have hle : (B.erase w).card ≤ B.card := Finset.card_erase_le
        have := Nat.mul_le_mul_left (8 * q) hle; omega
      exact ih (B.erase w) T₂ hcard_er hBB₀' hTB₀ hTI hdisj' hcov' hpot'
    · dsimp only
      refine ⟨hBB₀, hTB₀, hTI, hdisj, hcov, by omega, ?_⟩
      intro u hu
      have hle := maxScoreVertex_ge (deg2 G₀ B) B hB hu
      have := Nat.mul_le_mul_left (8 * q) hle
      omega
    · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst hB0
      exact ⟨hBB₀, hTB₀, hTI, hdisj, hcov, by simp only [Finset.card_empty, mul_zero, add_zero] at hpot; exact hpot, fun w hw ↦ absurd hw (Finset.notMem_empty w)⟩

/-- Multi-round Schur container algorithm. -/
private def containerLoop (q n s : ℕ) (Q : ℕ → Bool) :
    ℕ → Finset ℕ → Finset ℕ → Finset ℕ × Finset ℕ
  | 0, U, F => (U ∪ F, F)
  | r + 1, U, F =>
    let res1 := stage1Loop q n s Q U.card U ∅ ∅
    let A := res1.1
    let T := res1.2.1
    let G := res1.2.2
    if 8 * q * (schurTriples A).card < n ^ 2 then
      (A ∪ F ∪ T, F ∪ T)
    else
      let B₀ := U \ T
      let G₀ := G.filter (fun p ↦ p.1 ∈ B₀ ∧ p.2 ∈ B₀)
      let res2 := stage2Loop q s G₀ Q B₀.card B₀ ∅
      containerLoop q n s Q r res2.1 (F ∪ T ∪ res2.2)

private lemma containerLoop_F_mono (q n s : ℕ) (Q : ℕ → Bool) :
    ∀ (r : ℕ) (U F : Finset ℕ), F ⊆ (containerLoop q n s Q r U F).2
  | 0, _, _ => Finset.Subset.refl _
  | r + 1, U, F => by
    unfold containerLoop
    dsimp only
    split_ifs
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
        (containerLoop_F_mono q n s Q r _ _)

private lemma stage1Loop_sub_U {q n s : ℕ} {Q : ℕ → Bool} :
    ∀ (k : ℕ) (A T U : Finset ℕ) (G : Finset (ℕ × ℕ)),
      A ⊆ U → T ⊆ U →
      (stage1Loop q n s Q k A T G).1 ⊆ U ∧ (stage1Loop q n s Q k A T G).2.1 ⊆ U
  | 0, _, _, _, _, hA, hT => ⟨hA, hT⟩
  | k + 1, A, T, U, G, hA, hT => by
    unfold stage1Loop
    dsimp only
    split_ifs with h _
    · exact stage1Loop_sub_U k _ _ U _
        (Finset.Subset.trans (Finset.erase_subset _ _) hA)
        (Finset.insert_subset_iff.mpr ⟨hA (maxScoreVertex_mem _ A h.1), hT⟩)
    · exact stage1Loop_sub_U k _ _ U _
        (Finset.Subset.trans (Finset.erase_subset _ _) hA) hT
    · exact ⟨hA, hT⟩

private lemma stage2Loop_sub_disj {q s : ℕ} {G₀ : Finset (ℕ × ℕ)} {Q : ℕ → Bool} :
    ∀ (k : ℕ) (B T₂ B₀ : Finset ℕ),
      B ⊆ B₀ → T₂ ⊆ B₀ → Disjoint B T₂ →
      (stage2Loop q s G₀ Q k B T₂).1 ⊆ B₀ ∧
      (stage2Loop q s G₀ Q k B T₂).2 ⊆ B₀ ∧
      Disjoint (stage2Loop q s G₀ Q k B T₂).1 (stage2Loop q s G₀ Q k B T₂).2
  | 0, _, _, _, hB, hT, hd => ⟨hB, hT, hd⟩
  | k + 1, B, T₂, B₀, hB, hT, hd => by
    unfold stage2Loop
    dsimp only
    split_ifs with hBne _ _
    · set w := maxScoreVertex (deg2 G₀ B) B hBne
      have hB'_sub : (B.erase w).filter (fun u ↦ ¬ ((w, u) ∈ G₀ ∨ (u, w) ∈ G₀)) ⊆ B.erase w :=
        Finset.filter_subset _ _
      exact stage2Loop_sub_disj k _ _ B₀
        (Finset.Subset.trans hB'_sub (Finset.Subset.trans (Finset.erase_subset _ _) hB))
        (Finset.insert_subset_iff.mpr ⟨hB (maxScoreVertex_mem _ B hBne), hT⟩)
        (Finset.disjoint_insert_right.mpr
          ⟨fun h ↦ Finset.notMem_erase w B (hB'_sub h),
           Finset.disjoint_of_subset_left
             (Finset.Subset.trans hB'_sub (Finset.erase_subset w B)) hd⟩)
    · exact stage2Loop_sub_disj k _ _ B₀
        (Finset.Subset.trans (Finset.erase_subset _ _) hB) hT
        (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd)
    · exact ⟨hB, hT, hd⟩
    · exact ⟨hB, hT, hd⟩

private lemma containerLoop_congr {q n s : ℕ} {Q₁ Q₂ : ℕ → Bool} :
    ∀ (r : ℕ) (U F : Finset ℕ),
      Disjoint U F →
      (∀ v ∈ U, Q₂ v = true → Q₁ v = true) →
      (∀ v ∈ (containerLoop q n s Q₁ r U F).2 \ F, Q₂ v = true) →
      containerLoop q n s Q₂ r U F = containerLoop q n s Q₁ r U F
  | 0, _, _, _, _, _ => rfl
  | r + 1, U, F, hdisj, hsub, hmem => by
    have hT_in_end : (stage1Loop q n s Q₁ U.card U ∅ ∅).2.1 ⊆
        (containerLoop q n s Q₁ (r + 1) U F).2 := by
      unfold containerLoop; dsimp only
      split_ifs
      · exact Finset.subset_union_right
      · exact Finset.Subset.trans
          (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
          (containerLoop_F_mono q n s Q₁ r _ _)
    have hT_sub_U : (stage1Loop q n s Q₁ U.card U ∅ ∅).2.1 ⊆ U :=
      (stage1Loop_sub_U U.card U ∅ U ∅ (Finset.Subset.refl _) (Finset.empty_subset _)).2
    have hs1 : stage1Loop q n s Q₂ U.card U ∅ ∅ = stage1Loop q n s Q₁ U.card U ∅ ∅ := by
      apply stage1Loop_congr U.card U ∅ ∅ (Finset.disjoint_empty_right U) hsub
      intro v hv
      have hvT : v ∈ (stage1Loop q n s Q₁ U.card U ∅ ∅).2.1 := (Finset.mem_sdiff.mp hv).1
      exact hmem v (Finset.mem_sdiff.mpr ⟨hT_in_end hvT, Finset.disjoint_left.mp hdisj (hT_sub_U hvT)⟩)
    unfold containerLoop
    dsimp only
    rw [hs1]
    split_ifs with hstop
    · rfl
    · set res1 := stage1Loop q n s Q₁ U.card U ∅ ∅
      set T := res1.2.1
      set G := res1.2.2
      set B₀ := U \ T
      set G₀ := G.filter (fun p ↦ p.1 ∈ B₀ ∧ p.2 ∈ B₀)
      set res2 := stage2Loop q s G₀ Q₁ B₀.card B₀ ∅
      have hB₀_sub_U : B₀ ⊆ U := Finset.sdiff_subset
      have hres2_props := stage2Loop_sub_disj (q := q) (s := s) (G₀ := G₀) (Q := Q₁) B₀.card B₀ ∅ B₀
        (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      have hT₂_in_end : res2.2 ⊆ (containerLoop q n s Q₁ (r + 1) U F).2 := by
        unfold containerLoop; dsimp only; split_ifs
        · exact absurd ‹_› hstop
        · exact Finset.Subset.trans Finset.subset_union_right (containerLoop_F_mono q n s Q₁ r _ _)
      have hs2 : stage2Loop q s G₀ Q₂ B₀.card B₀ ∅ = res2 := by
        apply stage2Loop_congr B₀.card B₀ ∅ (Finset.disjoint_empty_right B₀)
          (fun v hv ↦ hsub v (hB₀_sub_U hv))
        intro v hv
        have hv2 : v ∈ res2.2 := (Finset.mem_sdiff.mp hv).1
        exact hmem v (Finset.mem_sdiff.mpr
          ⟨hT₂_in_end hv2, Finset.disjoint_left.mp hdisj (hB₀_sub_U (hres2_props.2.1 hv2))⟩)
      rw [hs2]
      have hdisj_next : Disjoint res2.1 (F ∪ T ∪ res2.2) := by
        rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
        refine ⟨⟨Finset.disjoint_of_subset_left (Finset.Subset.trans hres2_props.1 hB₀_sub_U) hdisj,
          Finset.disjoint_of_subset_left hres2_props.1 Finset.sdiff_disjoint⟩, hres2_props.2.2⟩
      apply containerLoop_congr r res2.1 (F ∪ T ∪ res2.2) hdisj_next
        (fun v hv ↦ hsub v (hB₀_sub_U (hres2_props.1 hv)))
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hv1, hv2⟩
      have hvF : v ∉ F := fun h ↦ hv2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hv_orig : v ∈ (containerLoop q n s Q₁ (r + 1) U F).2 := by
        unfold containerLoop; dsimp only; split_ifs
        · exact absurd ‹_› hstop
        · exact hv1
      exact hmem v (Finset.mem_sdiff.mpr ⟨hv_orig, hvF⟩)

private lemma containerLoop_props {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hns : 32 * q * (Nat.sqrt n + 1) ≤ n)
    {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) (hsf : IsSumFree (I : Set ℕ)) :
    let s := Nat.sqrt n + 1
    ∀ (r : ℕ) (U F : Finset ℕ),
      U ⊆ Finset.Icc 1 n →
      F ⊆ I →
      Disjoint U F →
      I ⊆ U ∪ F →
      32 * q * U.card ≤ r * n →
      let res := containerLoop q n s (fun x ↦ decide (x ∈ I)) r U F
      res.1 ⊆ Finset.Icc 1 n ∧
      I ⊆ res.1 ∧
      res.2 ⊆ I ∧
      res.2.card ≤ F.card + r * ((8 * q + 1) * s) ∧
      ∃ A ⊆ res.1, res.1 = A ∪ res.2 ∧ 8 * q * (schurTriples A).card < n ^ 2 := by
  intro s r
  induction r with
  | zero =>
    intro U F hU hFI hdisj hcov hUr
    have hU0 : U.card = 0 := by
      have : 32 * q * U.card = 0 := Nat.eq_zero_of_le_zero (by simpa using hUr)
      exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
    have hUempty : U = ∅ := Finset.card_eq_zero.mp hU0
    subst hUempty
    unfold containerLoop
    refine ⟨Finset.union_subset (Finset.empty_subset _) (Finset.Subset.trans hFI hI),
      hcov, hFI, by simp, ∅, Finset.empty_subset _, rfl, ?_⟩
    simp [schurTriples]; positivity
  | succ r ih =>
    intro U F hU hFI hdisj hcov hUr
    have hs_pos : 0 < s := by positivity
    have hn_lt_s2 : n < s * s := by
      dsimp [s]; exact Nat.lt_succ_sqrt n
    have hres1 := stage1Loop_props (q := q) (n := n) (s := s) hn hU hsf U.card U ∅ ∅ ∅
      (le_refl _) (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) (by simp) (Nat.zero_le _)
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun _ h ↦ absurd h (Finset.notMem_empty _)) (by simp)
    set res1 := stage1Loop q n s (fun x ↦ decide (x ∈ I)) U.card U ∅ ∅
    set A := res1.1
    set T := res1.2.1
    set G := res1.2.2
    rcases hres1 with ⟨hAU, hTU, hTI, hdisjAT, hcov1, hTs, hstop1, hG, hG_lb⟩
    unfold containerLoop
    dsimp only
    split_ifs with hstop
    · refine ⟨Finset.union_subset (Finset.union_subset (Finset.Subset.trans hAU hU)
          (Finset.Subset.trans hFI hI)) (Finset.Subset.trans hTU hU),
        ?_, Finset.union_subset hFI hTI, ?_, A, Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left,
        by ext x; simp only [Finset.mem_union]; tauto, hstop⟩
      · intro x hx
        rcases Finset.mem_union.mp (hcov hx) with hxU | hxF
        · rcases Finset.mem_union.mp (hcov1 (Finset.mem_inter.mpr ⟨hx, hxU⟩)) with hxA | hxT
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxA)
          · exact Finset.mem_union_right _ hxT
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxF)
      · dsimp only
        change (F ∪ T).card ≤ F.card + (r + 1) * ((8 * q + 1) * s)
        have hTs' : T.card ≤ s := hTs
        have h1 : (F ∪ T).card ≤ F.card + T.card := Finset.card_union_le F T
        have h2 : s ≤ (8 * q + 1) * s := Nat.le_mul_of_pos_left s (by omega)
        have h3 : (r + 1) * ((8 * q + 1) * s) = r * ((8 * q + 1) * s) + (8 * q + 1) * s := by ring
        omega
    · have hT_eq_s : T.card = s := hstop1.resolve_left hstop
      set B₀ := U \ T
      set G₀ := G.filter (fun p ↦ p.1 ∈ B₀ ∧ p.2 ∈ B₀)
      have hG₀_props : ∀ p ∈ G₀, p.1 < p.2 ∧ ¬ (p.1 ∈ I ∧ p.2 ∈ I) := by
        intro p hp
        have hpG := (Finset.mem_filter.mp hp).1
        exact ⟨(hG p hpG).1, (hG p hpG).2.2.2.1⟩
      have hres2 := stage2Loop_props (q := q) (s := s) hG₀_props B₀.card B₀ ∅
        (le_refl _) (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.empty_subset _)
        (Finset.disjoint_empty_right _) (by simp) (by simp)
      set res2 := stage2Loop q s G₀ (fun x ↦ decide (x ∈ I)) B₀.card B₀ ∅
      rcases hres2 with ⟨hB_sub, hT2_sub, hT2_I, hdisj_B_T2, hcov2, hT2_pot, hdeg_end⟩
      have hB₀_sub_U : B₀ ⊆ U := Finset.sdiff_subset
      have hB_sub_Icc : res2.1 ⊆ Finset.Icc 1 n := Finset.Subset.trans hB_sub (Finset.Subset.trans hB₀_sub_U hU)
      have hF_next_I : F ∪ T ∪ res2.2 ⊆ I :=
        Finset.union_subset (Finset.union_subset hFI hTI) hT2_I
      have hdisj_next : Disjoint res2.1 (F ∪ T ∪ res2.2) := by
        rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨Finset.disjoint_of_subset_left (Finset.Subset.trans hB_sub hB₀_sub_U) hdisj,
          Finset.disjoint_of_subset_left hB_sub Finset.sdiff_disjoint⟩, hdisj_B_T2⟩
      have hcov_next : I ⊆ res2.1 ∪ (F ∪ T ∪ res2.2) := by
        intro x hx
        rcases Finset.mem_union.mp (hcov hx) with hxU | hxF
        · by_cases hxT : x ∈ T
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hxT))
          · have hxB₀ : x ∈ B₀ := Finset.mem_sdiff.mpr ⟨hxU, hxT⟩
            rcases Finset.mem_union.mp (hcov2 (Finset.mem_inter.mpr ⟨hx, hxB₀⟩)) with hxB | hxT2
            · exact Finset.mem_union_left _ hxB
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxT2)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hxF))
      have hB₀_le_n : B₀.card ≤ n := by
        have := Finset.card_le_card (Finset.Subset.trans hB₀_sub_U hU)
        simp only [Nat.card_Icc] at this; omega
      have hT2_le : res2.2.card ≤ 8 * q * s := by
        have h1 : s * res2.2.card ≤ 8 * q * n := le_trans hT2_pot (Nat.mul_le_mul_left _ hB₀_le_n)
        have h2 : 8 * q * n ≤ 8 * q * (s * s) := Nat.mul_le_mul_left _ (le_of_lt hn_lt_s2)
        have h3 : s * res2.2.card ≤ s * (8 * q * s) := by
          calc s * res2.2.card ≤ 8 * q * (s * s) := le_trans h1 h2
            _ = s * (8 * q * s) := by ring
        exact Nat.le_of_mul_le_mul_left h3 hs_pos
      have hdrop : n ≤ 32 * q * (U.card - res2.1.card) := by
        have hG_touch_T : (G.filter (fun p ↦ p.1 ∈ T ∨ p.2 ∈ T)).card ≤ 2 * s * s := by
          have h := card_edges_touching_le hU (X := T)
            (fun p hp ↦ ⟨(hG p hp).1, (hG p hp).2.1, (hG p hp).2.2.1, (hG p hp).2.2.2.2⟩)
          rw [hT_eq_s] at h
          calc (G.filter (fun p ↦ p.1 ∈ T ∨ p.2 ∈ T)).card
              ≤ s * (2 * s) := h
            _ = 2 * s * s := by ring
        have hG_split : G.card ≤ G₀.card + (G.filter (fun p ↦ p.1 ∈ T ∨ p.2 ∈ T)).card := by
          have hsub : G ⊆ G₀ ∪ G.filter (fun p ↦ p.1 ∈ T ∨ p.2 ∈ T) := by
            intro p hp
            by_cases h1 : p.1 ∈ T
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, Or.inl h1⟩)
            · by_cases h2 : p.2 ∈ T
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, Or.inr h2⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨hp, Finset.mem_sdiff.mpr ⟨(hG p hp).2.1, h1⟩,
                    Finset.mem_sdiff.mpr ⟨(hG p hp).2.2.1, h2⟩⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hG₀_lb : 2 * s * n ≤ 16 * q * G₀.card := by
          rw [hT_eq_s] at hG_lb
          have h1 : 16 * q * (2 * s * s) ≤ s * n := by
            have := Nat.mul_le_mul_right s hns
            calc 16 * q * (2 * s * s) = 32 * q * s * s := by ring
              _ ≤ n * s := this
              _ = s * n := by ring
          have h2 : 16 * q * G.card ≤ 16 * q * G₀.card + 16 * q * (2 * s * s) := by
            have := Nat.mul_le_mul_left (16 * q) (le_trans hG_split (Nat.add_le_add_left hG_touch_T _))
            linarith
          have h32 : 3 * s * n = 2 * s * n + s * n := by ring
          have hG_lb' : 3 * s * n ≤ 16 * q * G.card := hG_lb
          omega
        set G_end := G₀.filter (fun p ↦ p.1 ∈ res2.1 ∧ p.2 ∈ res2.1)
        have hG_end_ub : 16 * q * G_end.card ≤ s * n := by
          have h2 := two_mul_card_induced_eq_sum_deg2 (G := G₀) (B := res2.1)
            (fun p hp ↦ (hG₀_props p hp).1)
          have hsum_ub : 8 * q * ∑ w ∈ res2.1, deg2 G₀ res2.1 w ≤ res2.1.card * s := by
            rw [Finset.mul_sum]
            calc ∑ w ∈ res2.1, 8 * q * deg2 G₀ res2.1 w
                ≤ ∑ _w ∈ res2.1, s := Finset.sum_le_sum fun w hw ↦ le_of_lt (hdeg_end w hw)
              _ = res2.1.card * s := by rw [Finset.sum_const, smul_eq_mul]
          have hres2_le_n : res2.1.card ≤ n := le_trans (Finset.card_le_card hB_sub) hB₀_le_n
          have h1 : 16 * q * G_end.card = 8 * q * (2 * G_end.card) := by ring
          rw [h1, h2]
          exact le_trans hsum_ub (by
            calc res2.1.card * s ≤ n * s := Nat.mul_le_mul_right s hres2_le_n
              _ = s * n := by ring)
        have hG₀_touch : (G₀.filter (fun p ↦ p.1 ∈ B₀ \ res2.1 ∨ p.2 ∈ B₀ \ res2.1)).card ≤
            (B₀ \ res2.1).card * (2 * s) := by
          have h := card_edges_touching_le hU (G := G₀) (T := T) (X := B₀ \ res2.1)
            (fun p hp ↦ by
              have hpG := (Finset.mem_filter.mp hp).1
              exact ⟨(hG p hpG).1, (hG p hpG).2.1, (hG p hpG).2.2.1, (hG p hpG).2.2.2.2⟩)
          rwa [hT_eq_s] at h
        have hG₀_split : G₀.card ≤ G_end.card +
            (G₀.filter (fun p ↦ p.1 ∈ B₀ \ res2.1 ∨ p.2 ∈ B₀ \ res2.1)).card := by
          have hsub : G₀ ⊆ G_end ∪ G₀.filter (fun p ↦ p.1 ∈ B₀ \ res2.1 ∨ p.2 ∈ B₀ \ res2.1) := by
            intro p hp
            have hpB₀ := (Finset.mem_filter.mp hp).2
            by_cases h1 : p.1 ∈ res2.1
            · by_cases h2 : p.2 ∈ res2.1
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hp, Or.inr (Finset.mem_sdiff.mpr ⟨hpB₀.2, h2⟩)⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hp, Or.inl (Finset.mem_sdiff.mpr ⟨hpB₀.1, h1⟩)⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hs_diff : s * n ≤ s * (32 * q * (B₀ \ res2.1).card) := by
          have h1 : 16 * q * G₀.card ≤ 16 * q * G_end.card + 16 * q * ((B₀ \ res2.1).card * (2 * s)) := by
            have := Nat.mul_le_mul_left (16 * q) (le_trans hG₀_split (Nat.add_le_add_left hG₀_touch _))
            linarith
          have h2 : 16 * q * ((B₀ \ res2.1).card * (2 * s)) = s * (32 * q * (B₀ \ res2.1).card) := by ring
          have h21 : 2 * s * n = s * n + s * n := by ring
          omega
        have hdiff_lb : n ≤ 32 * q * (B₀ \ res2.1).card := Nat.le_of_mul_le_mul_left hs_diff hs_pos
        have hdiff_le : (B₀ \ res2.1).card ≤ U.card - res2.1.card := by
          rw [Finset.card_sdiff_of_subset hB_sub]
          have := Finset.card_le_card hB₀_sub_U; omega
        exact le_trans hdiff_lb (Nat.mul_le_mul_left (32 * q) hdiff_le)
      have hUr_next : 32 * q * res2.1.card ≤ r * n := by
        have hle : res2.1.card ≤ U.card := Finset.card_le_card (Finset.Subset.trans hB_sub hB₀_sub_U)
        have hmul : 32 * q * (U.card - res2.1.card) + 32 * q * res2.1.card = 32 * q * U.card := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        have hr1 : (r + 1) * n = r * n + n := by ring
        omega
      rcases ih res2.1 (F ∪ T ∪ res2.2) hB_sub_Icc hF_next_I hdisj_next hcov_next hUr_next with
        ⟨h1, h2, h3, h4, A_end, hA_sub, hA_eq, hA_tri⟩
      refine ⟨h1, h2, h3, ?_, A_end, hA_sub, hA_eq, hA_tri⟩
      have hFT_card : (F ∪ T ∪ res2.2).card ≤ F.card + (8 * q + 1) * s := by
        have h1' := Finset.card_union_le (F ∪ T) res2.2
        have h2' := Finset.card_union_le F T
        have h3' : (8 * q + 1) * s = 8 * q * s + s := by ring
        omega
      have hmul : (r + 1) * ((8 * q + 1) * s) = r * ((8 * q + 1) * s) + (8 * q + 1) * s := by ring
      change (containerLoop q n s (fun x ↦ decide (x ∈ I)) r res2.1 (F ∪ T ∪ res2.2)).2.card ≤
        F.card + (r + 1) * ((8 * q + 1) * s)
      omega

private lemma card_powerset_filter_le {n k : ℕ} :
    ((Finset.Icc 1 n).powerset.filter (fun F ↦ F.card ≤ k)).card ≤ (n + 1) ^ k := by
  let φ : (Fin k → Fin (n + 1)) → Finset ℕ := fun f ↦
    ((Finset.univ : Finset (Fin k)).image (fun i ↦ (f i : ℕ))).filter (1 ≤ ·)
  have hcov : (Finset.Icc 1 n).powerset.filter (fun F ↦ F.card ≤ k) ⊆
      (Finset.univ : Finset (Fin k → Fin (n + 1))).image φ := by
    intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hFsub, hFcard⟩
    have hF_Icc : F ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp hFsub
    let L := F.toList
    have hL_len : L.length = F.card := Finset.length_toList F
    let f : Fin k → Fin (n + 1) := fun i ↦
      if h : i.val < L.length then
        ⟨L[i.val], by
          have hmem : L[i.val] ∈ F := Finset.mem_toList.mp (List.getElem_mem h)
          have hle := (Finset.mem_Icc.mp (hF_Icc hmem)).2
          omega⟩
      else
        ⟨0, by omega⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
    ext x
    simp only [φ, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi_eq⟩, hx1⟩
      dsimp only [f] at hi_eq
      split_ifs at hi_eq with hlt
      · subst hi_eq
        exact Finset.mem_toList.mp (List.getElem_mem hlt)
      · dsimp only at hi_eq; omega
    · intro hxF
      have hx_L : x ∈ L := Finset.mem_toList.mpr hxF
      rcases List.getElem_of_mem hx_L with ⟨j, hj, hj_eq⟩
      refine ⟨⟨⟨j, by omega⟩, ?_⟩, (Finset.mem_Icc.mp (hF_Icc hxF)).1⟩
      dsimp only [f]
      simp only [hj, ↓reduceDIte]
      exact hj_eq
  calc ((Finset.Icc 1 n).powerset.filter (fun F ↦ F.card ≤ k)).card
      ≤ ((Finset.univ : Finset (Fin k → Fin (n + 1))).image φ).card := Finset.card_le_card hcov
    _ ≤ (Finset.univ : Finset (Fin k → Fin (n + 1))).card := Finset.card_image_le
    _ = (n + 1) ^ k := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma card_ordered_schur_le {n : ℕ} {C A F : Finset ℕ}
    (hC : C ⊆ Finset.Icc 1 n) (hA : A ⊆ C) (hCeq : C = A ∪ F) :
    ((C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ C)).card ≤
      2 * (schurTriples A).card + n + 3 * F.card * n := by
  set S := (C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ C)
  set S_lt := schurTriples A
  set S_gt := (schurTriples A).image (fun p ↦ (p.2, p.1))
  set S_eq := A.image (fun a ↦ (a, a))
  set S_F1 := F ×ˢ C
  set S_F2 := C ×ˢ F
  set S_F3 := (C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ F)
  have hcov : S ⊆ S_lt ∪ (S_gt ∪ (S_eq ∪ (S_F1 ∪ (S_F2 ∪ S_F3)))) := by
    intro ⟨a, b⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hab, hsumC⟩
    rcases Finset.mem_product.mp hab with ⟨haC, hbC⟩
    by_cases haF : a ∈ F
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨haF, hbC⟩))))
    · by_cases hbF : b ∈ F
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨haC, hbF⟩)))))
      · by_cases hsF : a + b ∈ F
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hab, hsF⟩)))))
        · have haA : a ∈ A := (Finset.mem_union.mp (hCeq ▸ haC)).resolve_right haF
          have hbA : b ∈ A := (Finset.mem_union.mp (hCeq ▸ hbC)).resolve_right hbF
          have hsA : a + b ∈ A := (Finset.mem_union.mp (hCeq ▸ hsumC)).resolve_right hsF
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hbA⟩, hlt, hsA⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, haA, rfl⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(b, a),
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbA, haA⟩, hgt, by rwa [add_comm]⟩, rfl⟩))
  have hC_le_n : C.card ≤ n := by
    have := Finset.card_le_card hC; simp only [Nat.card_Icc] at this; omega
  have hA_le_n : A.card ≤ n := le_trans (Finset.card_le_card hA) hC_le_n
  have hF3_le : S_F3.card ≤ F.card * n := by
    have hcov3 : S_F3 ⊆ F.biUnion (fun c ↦ C.image (fun a ↦ (a, c - a))) := by
      intro ⟨a, b⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hab, hsF⟩
      rcases Finset.mem_product.mp hab with ⟨haC, _⟩
      exact Finset.mem_biUnion.mpr ⟨a + b, hsF,
        Finset.mem_image.mpr ⟨a, haC, Prod.ext rfl (by omega)⟩⟩
    calc S_F3.card
        ≤ (F.biUnion (fun c ↦ C.image (fun a ↦ (a, c - a)))).card := Finset.card_le_card hcov3
      _ ≤ ∑ c ∈ F, (C.image (fun a ↦ (a, c - a))).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ F, C.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = F.card * C.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ F.card * n := Nat.mul_le_mul_left F.card hC_le_n
  have h1 : S_gt.card ≤ (schurTriples A).card := Finset.card_image_le
  have h2 : S_eq.card ≤ n := le_trans Finset.card_image_le hA_le_n
  have h3 : S_F1.card ≤ F.card * n := by
    rw [Finset.card_product]; exact Nat.mul_le_mul_left _ hC_le_n
  have h4 : S_F2.card ≤ F.card * n := by
    rw [Finset.card_product, mul_comm]; exact Nat.mul_le_mul_left _ hC_le_n
  have htot := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le S_lt (S_gt ∪ (S_eq ∪ (S_F1 ∪ (S_F2 ∪ S_F3))))
  have hu2 := Finset.card_union_le S_gt (S_eq ∪ (S_F1 ∪ (S_F2 ∪ S_F3)))
  have hu3 := Finset.card_union_le S_eq (S_F1 ∪ (S_F2 ∪ S_F3))
  have hu4 := Finset.card_union_le S_F1 (S_F2 ∪ S_F3)
  have hu5 := Finset.card_union_le S_F2 S_F3
  have h3F : 3 * F.card * n = F.card * n + F.card * n + F.card * n := by ring
  have hSlt : S_lt.card = (schurTriples A).card := rfl
  omega

/-- **3-Uniform Schur Hypergraph Container Lemma**. -/
private lemma schur_container_lemma {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K N₀ : ℕ), ∀ (n : ℕ), N₀ ≤ n →
      ∃ 𝒞 : Finset (Finset ℕ),
        (𝒞.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (K * (Nat.sqrt n + 1)) ∧
        (∀ C ∈ 𝒞, C ⊆ Finset.Icc 1 n ∧
          (((C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ C)).card : ℝ) < δ * (n : ℝ) ^ 2) ∧
        (∀ I ⊆ Finset.Icc 1 n, IsSumFree (I : Set ℕ) → ∃ C ∈ 𝒞, I ⊆ C) := by
  obtain ⟨q, hq, hq_inv⟩ : ∃ q : ℕ, 1 ≤ q ∧ (1 : ℝ) / (q : ℝ) ≤ δ := by
    refine ⟨Nat.ceil (1 / δ) + 1, by omega, ?_⟩
    have h1 : 1 / δ ≤ ((Nat.ceil (1 / δ) + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (1 / δ)
      push_cast
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((Nat.ceil (1 / δ) + 1 : ℕ) : ℝ))]
    rw [div_le_iff₀ hδ] at h1
    linarith
  set R : ℕ := 32 * q
  set K : ℕ := R * (8 * q + 1)
  set M₀ : ℕ := 32 * q + 12 * q * K + 10
  set N₀ : ℕ := (2 * M₀) * (2 * M₀) + 1
  refine ⟨K, N₀, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  set s : ℕ := Nat.sqrt n + 1
  have h2M₀_le_sqrt : 2 * M₀ ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]; exact Nat.le_of_succ_le hn
  have hns_big : M₀ * s ≤ n := by
    have hsqrt_pos : 1 ≤ Nat.sqrt n := by omega
    have h1 : s ≤ 2 * Nat.sqrt n := by dsimp [s]; omega
    have h2 : M₀ * s ≤ (2 * M₀) * Nat.sqrt n := by
      calc M₀ * s ≤ M₀ * (2 * Nat.sqrt n) := Nat.mul_le_mul_left M₀ h1
        _ = (2 * M₀) * Nat.sqrt n := by ring
    exact le_trans h2 (le_trans (Nat.mul_le_mul_right _ h2M₀_le_sqrt) (Nat.sqrt_le n))
  have hns : 32 * q * s ≤ n := by
    have : 32 * q ≤ M₀ := by omega
    exact le_trans (Nat.mul_le_mul_right s this) hns_big
  let buildC : Finset ℕ → Finset ℕ := fun F ↦
    (containerLoop q n s (fun x ↦ decide (x ∈ F)) R (Finset.Icc 1 n) ∅).1
  set Fset := (Finset.Icc 1 n).powerset.filter (fun F ↦ F.card ≤ K * s)
  set 𝒞 := (Fset.image buildC).filter (fun C ↦
    C ⊆ Finset.Icc 1 n ∧ q * ((C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ C)).card < n ^ 2)
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · have hcard_nat : 𝒞.card ≤ (n + 1) ^ (K * s) :=
      le_trans (Finset.card_filter_le _ _)
        (le_trans Finset.card_image_le card_powerset_filter_le)
    exact_mod_cast hcard_nat
  · intro C hC
    rcases (Finset.mem_filter.mp hC).2 with ⟨hCsub, hCtri⟩
    refine ⟨hCsub, ?_⟩
    have htriR : (q : ℝ) * (((C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ C)).card : ℝ) < (n : ℝ) ^ 2 := by
      exact_mod_cast hCtri
    have hq_posR : (0 : ℝ) < (q : ℝ) := by positivity
    have hlt1 : (((C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ C)).card : ℝ) < (1 / (q : ℝ)) * (n : ℝ) ^ 2 := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hq_posR]
      linarith
    exact lt_of_lt_of_le hlt1 (mul_le_mul_of_nonneg_right hq_inv (sq_nonneg _))
  · intro I hI hsf
    have hIcc_card : (Finset.Icc 1 n).card = n := by simp
    have hUr : 32 * q * (Finset.Icc 1 n).card ≤ R * n := by rw [hIcc_card]
    have hloop := containerLoop_props hq hn1 hns hI hsf R (Finset.Icc 1 n) ∅
      (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      (by simp [hI]) hUr
    set res := containerLoop q n s (fun x ↦ decide (x ∈ I)) R (Finset.Icc 1 n) ∅
    rcases hloop with ⟨hC_sub, hI_sub_C, hF_sub_I, hF_card, A, hA_sub, hC_eq, hA_tri⟩
    simp only [Finset.card_empty, zero_add] at hF_card
    have hF_card' : res.2.card ≤ K * s := by
      have hKs : K * s = R * ((8 * q + 1) * (Nat.sqrt n + 1)) := by dsimp [K, s]; ring
      omega
    have hcongr : containerLoop q n s (fun x ↦ decide (x ∈ res.2)) R (Finset.Icc 1 n) ∅ = res := by
      apply containerLoop_congr R (Finset.Icc 1 n) ∅ (Finset.disjoint_empty_right _)
      · intro v _ hv
        exact decide_eq_true (hF_sub_I (of_decide_eq_true hv))
      · intro v hv
        exact decide_eq_true (Finset.mem_sdiff.mp hv).1
    have hbuild_eq : buildC res.2 = res.1 := congrArg Prod.fst hcongr
    have hF_mem : res.2 ∈ Fset := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hF_sub_I hI), hF_card'⟩
    have hC_tri : q * ((res.1 ×ˢ res.1).filter (fun p ↦ p.1 + p.2 ∈ res.1)).card < n ^ 2 := by
      have hord := card_ordered_schur_le hC_sub hA_sub hC_eq
      have h1 : 4 * (q * (2 * (schurTriples A).card)) < n ^ 2 := by
        have : 4 * (q * (2 * (schurTriples A).card)) = 8 * q * (schurTriples A).card := by ring
        omega
      have h2 : 4 * (q * n + 3 * q * res.2.card * n) ≤ 3 * n ^ 2 := by
        have h3 : 4 * q + 12 * q * (K * s) ≤ 3 * n := by
          have h4 : 4 * q + 12 * q * (K * s) ≤ M₀ * s := by
            have : 1 ≤ s := by omega
            have hq4 : 4 * q ≤ 4 * q * s := Nat.le_mul_of_pos_right _ this
            have hM : M₀ * s = 32 * q * s + 12 * q * K * s + 10 * s := by dsimp [M₀]; ring
            have hKs : 12 * q * (K * s) = 12 * q * K * s := by ring
            omega
          omega
        have h5 : 4 * (q * n + 3 * q * res.2.card * n) ≤ (4 * q + 12 * q * (K * s)) * n := by
          have hmul : 12 * q * res.2.card * n ≤ 12 * q * (K * s) * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_left (12 * q) hF_card')
          have hL : 4 * (q * n + 3 * q * res.2.card * n) = 4 * q * n + 12 * q * res.2.card * n := by ring
          have hR : (4 * q + 12 * q * (K * s)) * n = 4 * q * n + 12 * q * (K * s) * n := by ring
          omega
        have h6 : (4 * q + 12 * q * (K * s)) * n ≤ 3 * n * n := Nat.mul_le_mul_right n h3
        have h3nn : 3 * n * n = 3 * n ^ 2 := by ring
        omega
      have hq_ord : q * ((res.1 ×ˢ res.1).filter (fun p ↦ p.1 + p.2 ∈ res.1)).card ≤
          q * (2 * (schurTriples A).card) + (q * n + 3 * q * res.2.card * n) := by
        have := Nat.mul_le_mul_left q hord
        have hr : q * (2 * (schurTriples A).card + n + 3 * res.2.card * n) =
            q * (2 * (schurTriples A).card) + (q * n + 3 * q * res.2.card * n) := by ring
        omega
      omega
    refine ⟨res.1, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨res.2, hF_mem, hbuild_eq⟩, hC_sub, hC_tri⟩, hI_sub_C⟩


/-! ### Part 6: Link Graph Maximal Independent Set Bounds & BLST Theorem -/

private def linkAdj (S : Finset ℕ) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ s ∈ S, x + y = s ∨ x + s = y ∨ y + s = x

private lemma linkAdj_symm (S : Finset ℕ) : ∀ x y, linkAdj S x y → linkAdj S y x := by
  rintro x y ⟨hne, s, hs, h | h | h⟩
  · exact ⟨hne.symm, s, hs, Or.inl (by omega)⟩
  · exact ⟨hne.symm, s, hs, Or.inr (Or.inr h)⟩
  · exact ⟨hne.symm, s, hs, Or.inr (Or.inl h)⟩

private lemma linkAdj_irrefl (S : Finset ℕ) : ∀ x, ¬ linkAdj S x x :=
  fun _ h ↦ h.1 rfl

open scoped Classical in
private noncomputable def compatSet (C' S : Finset ℕ) : Finset ℕ :=
  C'.filter fun x ↦ IsSumFree ((insert x S : Finset ℕ) : Set ℕ)

private lemma isSumFree_subset {A B : Finset ℕ} (hAB : A ⊆ B) (hB : IsSumFree (B : Set ℕ)) :
    IsSumFree (A : Set ℕ) := by
  rw [isSumFree_iff] at hB ⊢
  intro a ha b hb hab
  exact hB a (Finset.mem_coe.mpr (hAB (Finset.mem_coe.mp ha)))
    b (Finset.mem_coe.mpr (hAB (Finset.mem_coe.mp hb)))
    (Finset.mem_coe.mpr (hAB (Finset.mem_coe.mp hab)))

open scoped Classical in
private lemma card_maxSumFree_in_container_le {n : ℕ} {C C' : Finset ℕ}
    (hC : C ⊆ Finset.Icc 1 n) (hC'_sub : C' ⊆ C) (hC'_sf : IsSumFree (C' : Set ℕ)) :
    (((Finset.Icc 1 n).powerset.filter (fun I ↦ IsMaximalSumFree n I ∧ I ⊆ C)).card : ℝ) ≤
      ∑ S ∈ (C \ C').powerset.filter (fun S : Finset ℕ ↦ IsSumFree (S : Set ℕ)),
        ((misFinset (linkAdj S) (compatSet C' S)).card : ℝ) := by
  set R := C \ C'
  set ℱ := (Finset.Icc 1 n).powerset.filter (fun I ↦ IsMaximalSumFree n I ∧ I ⊆ C)
  set 𝒮 := R.powerset.filter (fun S : Finset ℕ ↦ IsSumFree (S : Set ℕ))
  let fiber : Finset ℕ → Finset (Finset ℕ) := fun S ↦ ℱ.filter (fun I ↦ I ∩ R = S)
  have hcov : ℱ ⊆ 𝒮.biUnion fiber := by
    intro I hI
    rcases Finset.mem_filter.mp hI with ⟨_, hmax, hIC⟩
    refine Finset.mem_biUnion.mpr ⟨I ∩ R, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        isSumFree_subset Finset.inter_subset_left hmax.2.1⟩,
      Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
  have hsum_nat : ℱ.card ≤ ∑ S ∈ 𝒮, (fiber S).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hfiber_le : ∀ S ∈ 𝒮, (fiber S).card ≤ (misFinset (linkAdj S) (compatSet C' S)).card := by
    intro S hS
    refine Finset.card_le_card_of_injOn (fun I ↦ I ∩ C') ?_ ?_
    · intro I hI
      rw [Finset.mem_coe, Finset.mem_filter] at hI
      rcases hI with ⟨hIℱ, hIR⟩
      rcases Finset.mem_filter.mp hIℱ with ⟨_, ⟨hIsub, hIsf, hImax⟩, hIC⟩
      rw [Finset.mem_coe, mem_misFinset]
      have hJsub : I ∩ C' ⊆ compatSet C' S := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxI, hxC'⟩
        refine Finset.mem_filter.mpr ⟨hxC', ?_⟩
        refine isSumFree_subset ?_ hIsf
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact hxI
        · exact (Finset.mem_inter.mp (hIR ▸ hyS)).1
      have hJind : ∀ u ∈ I ∩ C', ∀ v ∈ I ∩ C', ¬ linkAdj S u v := by
        intro u hu v hv ⟨_, s, hsS, hor⟩
        have huI : u ∈ I := (Finset.mem_inter.mp hu).1
        have hvI : v ∈ I := (Finset.mem_inter.mp hv).1
        have hsI : s ∈ I := (Finset.mem_inter.mp (hIR ▸ hsS)).1
        rcases hor with h | h | h
        · exact (isSumFree_iff.mp hIsf) u (Finset.mem_coe.mpr huI) v (Finset.mem_coe.mpr hvI)
            (Finset.mem_coe.mpr (h ▸ hsI))
        · exact (isSumFree_iff.mp hIsf) u (Finset.mem_coe.mpr huI) s (Finset.mem_coe.mpr hsI)
            (Finset.mem_coe.mpr (h ▸ hvI))
        · exact (isSumFree_iff.mp hIsf) v (Finset.mem_coe.mpr hvI) s (Finset.mem_coe.mpr hsI)
            (Finset.mem_coe.mpr (h ▸ huI))
      refine ⟨⟨hJsub, hJind⟩, ?_⟩
      intro v hvB hvJ
      rcases Finset.mem_filter.mp hvB with ⟨hvC', hvS_sf⟩
      have hvI : v ∉ I := fun hvI ↦ hvJ (Finset.mem_inter.mpr ⟨hvI, hvC'⟩)
      by_contra hno
      push Not at hno
      have hI_split : ∀ x ∈ I, x ∈ S ∨ x ∈ I ∩ C' := by
        intro x hxI
        by_cases hxC' : x ∈ C'
        · exact Or.inr (Finset.mem_inter.mpr ⟨hxI, hxC'⟩)
        · exact Or.inl (hIR ▸ Finset.mem_inter.mpr ⟨hxI, Finset.mem_sdiff.mpr ⟨hIC hxI, hxC'⟩⟩)
      have hv_pos : 1 ≤ v := (Finset.mem_Icc.mp (hC (hC'_sub hvC'))).1
      have hins_sf : IsSumFree ((insert v I : Finset ℕ) : Set ℕ) := by
        rw [isSumFree_iff]
        intro a ha b hb hab
        have ha' : a = v ∨ a ∈ I := Finset.mem_insert.mp (Finset.mem_coe.mp ha)
        have hb' : b = v ∨ b ∈ I := Finset.mem_insert.mp (Finset.mem_coe.mp hb)
        have hab' : a + b = v ∨ a + b ∈ I := Finset.mem_insert.mp (Finset.mem_coe.mp hab)
        have hpos_of_mem : ∀ x, x = v ∨ x ∈ I → 1 ≤ x := by
          rintro x (rfl | hxI)
          · exact hv_pos
          · exact (Finset.mem_Icc.mp (hIsub hxI)).1
        have ha1 := hpos_of_mem a ha'
        have hb1 := hpos_of_mem b hb'
        rcases ha' with ha_v | haI <;> rcases hb' with hb_v | hbI <;> rcases hab' with hsum | hsumI
        · omega
        · subst a; subst b
          rcases hI_split (v + v) hsumI with hS' | hJ'
          · exact (isSumFree_iff.mp hvS_sf) v (Finset.mem_coe.mpr (Finset.mem_insert_self v S))
              v (Finset.mem_coe.mpr (Finset.mem_insert_self v S))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hS'))
          · exact (isSumFree_iff.mp hC'_sf) v (Finset.mem_coe.mpr hvC') v (Finset.mem_coe.mpr hvC')
              (Finset.mem_coe.mpr (Finset.mem_inter.mp hJ').2)
        · omega
        · subst a
          rcases hI_split b hbI with hbS | hbJ <;> rcases hI_split (v + b) hsumI with hcS | hcJ
          · exact (isSumFree_iff.mp hvS_sf) v (Finset.mem_coe.mpr (Finset.mem_insert_self v S))
              b (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbS))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hcS))
          · exact hno (v + b) hcJ ⟨fun h ↦ hvI (h ▸ (Finset.mem_inter.mp hcJ).1), b, hbS,
              Or.inr (Or.inr (by omega))⟩
          · exact hno b hbJ ⟨fun h ↦ hvI (h ▸ hbI), v + b, hcS, Or.inl (by omega)⟩
          · exact (isSumFree_iff.mp hC'_sf) v (Finset.mem_coe.mpr hvC')
              b (Finset.mem_coe.mpr (Finset.mem_inter.mp hbJ).2)
              (Finset.mem_coe.mpr (Finset.mem_inter.mp hcJ).2)
        · omega
        · subst b
          rcases hI_split a haI with haS | haJ <;> rcases hI_split (a + v) hsumI with hcS | hcJ
          · exact (isSumFree_iff.mp hvS_sf) a (Finset.mem_coe.mpr (Finset.mem_insert_of_mem haS))
              v (Finset.mem_coe.mpr (Finset.mem_insert_self v S))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hcS))
          · exact hno (a + v) hcJ ⟨fun h ↦ hvI (h ▸ (Finset.mem_inter.mp hcJ).1), a, haS,
              Or.inr (Or.inr (by omega))⟩
          · exact hno a haJ ⟨fun h ↦ hvI (h ▸ haI), a + v, hcS, Or.inl rfl⟩
          · exact (isSumFree_iff.mp hC'_sf) a (Finset.mem_coe.mpr (Finset.mem_inter.mp haJ).2)
              v (Finset.mem_coe.mpr hvC')
              (Finset.mem_coe.mpr (Finset.mem_inter.mp hcJ).2)
        · rcases hI_split a haI with haS | haJ <;> rcases hI_split b hbI with hbS | hbJ
          · exact (isSumFree_iff.mp hvS_sf) a (Finset.mem_coe.mpr (Finset.mem_insert_of_mem haS))
              b (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbS))
              (Finset.mem_coe.mpr (hsum ▸ Finset.mem_insert_self v S))
          · exact hno b hbJ ⟨fun h ↦ hvI (h ▸ hbI), a, haS, Or.inr (Or.inl (by omega))⟩
          · exact hno a haJ ⟨fun h ↦ hvI (h ▸ haI), b, hbS, Or.inr (Or.inl hsum)⟩
          · exact (isSumFree_iff.mp hC'_sf) a (Finset.mem_coe.mpr (Finset.mem_inter.mp haJ).2)
              b (Finset.mem_coe.mpr (Finset.mem_inter.mp hbJ).2)
              (Finset.mem_coe.mpr (hsum ▸ hvC'))
        · exact (isSumFree_iff.mp hIsf) a (Finset.mem_coe.mpr haI) b (Finset.mem_coe.mpr hbI)
            (Finset.mem_coe.mpr hsumI)
      have heq := hImax (insert v I)
        (Finset.insert_subset_iff.mpr ⟨hC (hC'_sub hvC'), hIsub⟩) hins_sf (Finset.subset_insert v I)
      exact hvI (heq ▸ Finset.mem_insert_self v I)
    · intro I₁ hI₁ I₂ hI₂ heq
      dsimp only at heq
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hI₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hI₂)
      have hI₁C : I₁ ⊆ C := (Finset.mem_filter.mp h1.1).2.2
      have hI₂C : I₂ ⊆ C := (Finset.mem_filter.mp h2.1).2.2
      ext x
      by_cases hxC' : x ∈ C'
      · have hx1 : x ∈ I₁ ↔ x ∈ I₁ ∩ C' := by simp [hxC']
        have hx2 : x ∈ I₂ ↔ x ∈ I₂ ∩ C' := by simp [hxC']
        rw [hx1, hx2, heq]
      · constructor
        · intro hx1
          have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hI₁C hx1, hxC'⟩
          have hxS : x ∈ S := h1.2 ▸ Finset.mem_inter.mpr ⟨hx1, hxR⟩
          exact (Finset.mem_inter.mp (h2.2.symm ▸ hxS)).1
        · intro hx2
          have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hI₂C hx2, hxC'⟩
          have hxS : x ∈ S := h2.2 ▸ Finset.mem_inter.mpr ⟨hx2, hxR⟩
          exact (Finset.mem_inter.mp (h1.2.symm ▸ hxS)).1
  have htot_nat : ℱ.card ≤ ∑ S ∈ 𝒮, (misFinset (linkAdj S) (compatSet C' S)).card :=
    le_trans hsum_nat (Finset.sum_le_sum hfiber_le)
  exact_mod_cast htot_nat

/-! #### Numeric Inequalities for Link-Graph MIS Bounds -/

private def linkConst : ℕ := 4 * 4100 ^ 3

private lemma linkConst_eq : linkConst = 4 * 4100 ^ 3 := rfl


private lemma rpow_le_rpow_of_pow_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 0 < k)
    (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge h (pow_lt_pow_left₀ hlt hb (by omega))

private lemma three_rpow_47_div_300_le :
    (3 : ℝ) ^ (47 / 300 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
  apply rpow_le_rpow_of_pow_le (by positivity) (by positivity) (k := 300) (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h1 : (3 : ℝ) ^ ((47 / 300 : ℝ) * (300 : ℕ)) = (3 : ℝ) ^ (47 : ℕ) := by
    rw [← Real.rpow_natCast]; congr 1; norm_num
  have h2 : (2 : ℝ) ^ ((1 / 4 : ℝ) * (300 : ℕ)) = (2 : ℝ) ^ (75 : ℕ) := by
    rw [← Real.rpow_natCast]; congr 1; norm_num
  rw [h1, h2]
  norm_num

private lemma one_01_le_three_cbrt :
    (101 / 100 : ℝ) ≤ (3 : ℝ) ^ (1 / 3 : ℝ) := by
  apply rpow_le_rpow_of_pow_le (by positivity) (by positivity) (k := 3) (by norm_num)
  conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma one_01_branch_ineq :
    (101 / 100 : ℝ) ^ (-1 : ℝ) + (101 / 100 : ℝ) ^ (-561 : ℝ) ≤ 1 := by
  have h10 : (11 / 10 : ℝ) ≤ (101 / 100 : ℝ) ^ (10 : ℕ) := by norm_num
  have h80 : (2 : ℝ) ≤ (101 / 100 : ℝ) ^ (80 : ℕ) := by
    have h1 : (2 : ℝ) ≤ (11 / 10 : ℝ) ^ (8 : ℕ) := by norm_num
    have h2 : (11 / 10 : ℝ) ^ (8 : ℕ) ≤ ((101 / 100 : ℝ) ^ (10 : ℕ)) ^ (8 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h10 8
    rw [← pow_mul] at h2
    exact le_trans h1 h2
  have h560 : (101 : ℝ) ≤ (101 / 100 : ℝ) ^ (560 : ℕ) := by
    have h1 : (101 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ^ (7 : ℕ) ≤ ((101 / 100 : ℝ) ^ (80 : ℕ)) ^ (7 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h80 7
    rw [← pow_mul] at h2
    exact le_trans h1 h2
  have h561 : (101 : ℝ) ≤ (101 / 100 : ℝ) ^ (561 : ℕ) :=
    le_trans h560 (pow_le_pow_right₀ (by norm_num) (by omega))
  have hneg1 : (101 / 100 : ℝ) ^ (-1 : ℝ) = 100 / 101 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  have hneg561 : (101 / 100 : ℝ) ^ (-561 : ℝ) ≤ 1 / 101 := by
    rw [show (-561 : ℝ) = -((561 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, one_div]
    exact inv_anti₀ (by norm_num) h561
  linarith

private lemma case2b_base_le :
    (3 : ℝ) ^ (46 / 300 : ℝ) * (101 / 100 : ℝ) ^ (4 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
  apply rpow_le_rpow_of_pow_le (by positivity) (by positivity) (k := 300) (by norm_num)
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h1 : (3 : ℝ) ^ ((46 / 300 : ℝ) * (300 : ℕ)) = (3 : ℝ) ^ (46 : ℕ) := by
    rw [← Real.rpow_natCast]; congr 1; norm_num
  have h2 : (101 / 100 : ℝ) ^ ((4 / 100 : ℝ) * (300 : ℕ)) = (101 / 100 : ℝ) ^ (12 : ℕ) := by
    rw [← Real.rpow_natCast]; congr 1; norm_num
  have h3 : (2 : ℝ) ^ ((1 / 4 : ℝ) * (300 : ℕ)) = (2 : ℝ) ^ (75 : ℕ) := by
    rw [← Real.rpow_natCast]; congr 1; norm_num
  rw [h1, h2, h3]
  have ha : (101 / 100 : ℝ) ^ (12 : ℕ) ≤ 2 := by norm_num
  have hb : (3 : ℝ) ^ (46 : ℕ) * 2 ≤ (2 : ℝ) ^ (75 : ℕ) := by norm_num
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) 46]

/-! #### Case 1, Case 2a, Case 3 of Link-Graph MIS Bound -/

open scoped Classical in
private lemma card_mis_linkGraph_case1 {n : ℕ} {C' S : Finset ℕ}
    (hcard : 100 * C'.card < 47 * n) :
    ((misFinset (linkAdj S) (compatSet C' S)).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by
  have hsub : (compatSet C' S).card ≤ C'.card := Finset.card_filter_le _ _
  have hle_exp : ((compatSet C' S).card : ℝ) / 3 ≤ (47 / 300 : ℝ) * (n : ℝ) := by
    have : (100 : ℝ) * ((compatSet C' S).card : ℝ) ≤ 47 * (n : ℝ) := by
      exact_mod_cast (show 100 * (compatSet C' S).card ≤ 47 * n by omega)
    linarith
  calc ((misFinset (linkAdj S) (compatSet C' S)).card : ℝ)
      ≤ (3 : ℝ) ^ (((compatSet C' S).card : ℝ) / 3) :=
        moon_moser (linkAdj_symm S) (linkAdj_irrefl S) (compatSet C' S)
    _ ≤ (3 : ℝ) ^ ((47 / 300 : ℝ) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
    _ = ((3 : ℝ) ^ (47 / 300 : ℝ)) ^ (n : ℝ) := by rw [Real.rpow_mul (by norm_num)]
    _ ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (n : ℝ) :=
        Real.rpow_le_rpow (by positivity) three_rpow_47_div_300_le (Nat.cast_nonneg n)
    _ = (2 : ℝ) ^ ((n : ℝ) / 4) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf

open scoped Classical in
private lemma card_mis_linkGraph_case2a {n : ℕ} {C' S : Finset ℕ}
    (hC' : C' ⊆ Finset.Icc 1 n) (hOdd : ∀ x ∈ C', Odd x)
    (hS_sf : IsSumFree (S : Set ℕ)) (hSev_lt : (S.filter Even).card < 4100) :
    ((misFinset (linkAdj S) (compatSet C' S)).card : ℝ) ≤
      (2 : ℝ) ^ (linkConst + 1) * (2 : ℝ) ^ ((n : ℝ) / 4) := by
  set B := compatSet C' S
  set Se := S.filter Even
  have hB_sub_C' : B ⊆ C' := Finset.filter_subset _ _
  have hB_odd : ∀ x ∈ B, Odd x := fun x hx ↦ hOdd x (hB_sub_C' hx)
  have hedge_even : ∀ x ∈ B, ∀ y ∈ B, x < y → linkAdj S x y →
      (x + y ∈ Se) ∨ (y - x ∈ Se) := by
    intro x hx y hy hxy ⟨_, s, hsS, hor⟩
    rcases hB_odd x hx with ⟨kx, hkx⟩
    rcases hB_odd y hy with ⟨ky, hky⟩
    rcases hor with h | h | h
    · left; exact Finset.mem_filter.mpr ⟨h ▸ hsS, ⟨kx + ky + 1, by omega⟩⟩
    · right
      have hs_eq : y - x = s := by omega
      exact Finset.mem_filter.mpr ⟨hs_eq ▸ hsS, ⟨ky - kx, by omega⟩⟩
    · omega
  set Tri := ((B ×ˢ B) ×ˢ B).filter
    (fun p ↦ p.1.1 < p.1.2 ∧ p.1.2 < p.2 ∧ linkAdj S p.1.1 p.1.2 ∧
      linkAdj S p.1.2 p.2 ∧ linkAdj S p.1.1 p.2)
  set T₀ := Tri.filter (fun p ↦ p.1.2 - p.1.1 ∈ Se ∧ p.2 - p.1.2 ∈ Se ∧ p.1.1 + p.2 ∈ Se)
  set T₁ := Tri.filter (fun p ↦ p.1.2 - p.1.1 ∈ Se ∧ p.1.2 + p.2 ∈ Se ∧ p.2 - p.1.1 ∈ Se)
  set T₂ := Tri.filter (fun p ↦ p.1.1 + p.1.2 ∈ Se ∧ p.2 - p.1.2 ∈ Se ∧ p.2 - p.1.1 ∈ Se)
  set T₃ := Tri.filter (fun p ↦ p.1.1 + p.1.2 ∈ Se ∧ p.1.2 + p.2 ∈ Se ∧ p.1.1 + p.2 ∈ Se)
  have hTri_cov : Tri ⊆ T₀ ∪ (T₁ ∪ (T₂ ∪ T₃)) := by
    intro ⟨⟨x, y⟩, z⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hxy, hyz, h12, h23, h13⟩
    dsimp only at hxy hyz
    rcases Finset.mem_product.mp hmem with ⟨hxyB, hzB⟩
    rcases Finset.mem_product.mp hxyB with ⟨hxB, hyB⟩
    have e1 := hedge_even x hxB y hyB hxy h12
    have e2 := hedge_even y hyB z hzB hyz h23
    have e3 := hedge_even x hxB z hzB (lt_trans hxy hyz) h13
    have hsf := isSumFree_iff.mp hS_sf
    have hSeS : ∀ s ∈ Se, s ∈ (S : Set ℕ) := fun s hs ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp hs).1
    rcases e1 with h1S | h1D <;> rcases e2 with h2S | h2D <;> rcases e3 with h3S | h3D
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp, h1S, h2S, h3S⟩)))
    · exfalso
      have hforb := hsf (x + y) (hSeS _ h1S) (z - x) (hSeS _ h3D)
      have hsum : x + y + (z - x) = y + z := by omega
      rw [hsum] at hforb; exact hforb (hSeS _ h2S)
    · exfalso
      have hforb := hsf (x + y) (hSeS _ h1S) (z - y) (hSeS _ h2D)
      have hsum : x + y + (z - y) = x + z := by omega
      rw [hsum] at hforb; exact hforb (hSeS _ h3S)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp, h1S, h2D, h3D⟩)))
    · exfalso
      have hforb := hsf (y - x) (hSeS _ h1D) (x + z) (hSeS _ h3S)
      have hsum : y - x + (x + z) = y + z := by omega
      rw [hsum] at hforb; exact hforb (hSeS _ h2S)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp, h1D, h2S, h3D⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1D, h2D, h3S⟩)
    · exfalso
      have hforb := hsf (y - x) (hSeS _ h1D) (z - y) (hSeS _ h2D)
      have hsum : y - x + (z - y) = z - x := by omega
      rw [hsum] at hforb; exact hforb (hSeS _ h3D)
  have hSe3 : ((Se ×ˢ Se) ×ˢ Se).card = Se.card ^ 3 := by
    rw [Finset.card_product, Finset.card_product]; ring
  have hT₀_le : T₀.card ≤ Se.card ^ 3 := by
    rw [← hSe3]
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1.2 - p.1.1, p.2 - p.1.2), p.1.1 + p.2)) ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3⟩)
    · intro ⟨⟨x₁, y₁⟩, z₁⟩ h1 ⟨⟨x₂, y₂⟩, z₂⟩ h2 heq
      have ht1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).2
      have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1).2
      dsimp only at ht1 ht2
      dsimp only at heq
      have e1 : y₁ - x₁ = y₂ - x₂ := congrArg (fun q ↦ q.1.1) heq
      have e2 : z₁ - y₁ = z₂ - y₂ := congrArg (fun q ↦ q.1.2) heq
      have e3 : x₁ + z₁ = x₂ + z₂ := congrArg Prod.snd heq
      exact Prod.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)) (by dsimp only; omega)
  have hT₁_le : T₁.card ≤ Se.card ^ 3 := by
    rw [← hSe3]
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1.2 - p.1.1, p.1.2 + p.2), p.2 - p.1.1)) ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3⟩)
    · intro ⟨⟨x₁, y₁⟩, z₁⟩ h1 ⟨⟨x₂, y₂⟩, z₂⟩ h2 heq
      have ht1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).2
      have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1).2
      dsimp only at ht1 ht2
      dsimp only at heq
      have e1 : y₁ - x₁ = y₂ - x₂ := congrArg (fun q ↦ q.1.1) heq
      have e2 : y₁ + z₁ = y₂ + z₂ := congrArg (fun q ↦ q.1.2) heq
      have e3 : z₁ - x₁ = z₂ - x₂ := congrArg Prod.snd heq
      exact Prod.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)) (by dsimp only; omega)
  have hT₂_le : T₂.card ≤ Se.card ^ 3 := by
    rw [← hSe3]
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1.1 + p.1.2, p.2 - p.1.2), p.2 - p.1.1)) ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3⟩)
    · intro ⟨⟨x₁, y₁⟩, z₁⟩ h1 ⟨⟨x₂, y₂⟩, z₂⟩ h2 heq
      have ht1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).2
      have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1).2
      dsimp only at ht1 ht2
      dsimp only at heq
      have e1 : x₁ + y₁ = x₂ + y₂ := congrArg (fun q ↦ q.1.1) heq
      have e2 : z₁ - y₁ = z₂ - y₂ := congrArg (fun q ↦ q.1.2) heq
      have e3 : z₁ - x₁ = z₂ - x₂ := congrArg Prod.snd heq
      exact Prod.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)) (by dsimp only; omega)
  have hT₃_le : T₃.card ≤ Se.card ^ 3 := by
    rw [← hSe3]
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1.1 + p.1.2, p.1.2 + p.2), p.1.1 + p.2)) ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h3⟩)
    · intro ⟨⟨x₁, y₁⟩, z₁⟩ h1 ⟨⟨x₂, y₂⟩, z₂⟩ h2 heq
      dsimp only at heq
      have e1 : x₁ + y₁ = x₂ + y₂ := congrArg (fun q ↦ q.1.1) heq
      have e2 : y₁ + z₁ = y₂ + z₂ := congrArg (fun q ↦ q.1.2) heq
      have e3 : x₁ + z₁ = x₂ + z₂ := congrArg Prod.snd heq
      exact Prod.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)) (by dsimp only; omega)
  have hTri_card : Tri.card ≤ 4 * 4100 ^ 3 := by
    have h1 := Finset.card_le_card hTri_cov
    have hu1 := Finset.card_union_le T₀ (T₁ ∪ (T₂ ∪ T₃))
    have hu2 := Finset.card_union_le T₁ (T₂ ∪ T₃)
    have hu3 := Finset.card_union_le T₂ T₃
    have hSe_pow : Se.card ^ 3 ≤ 4100 ^ 3 := Nat.pow_le_pow_left (le_of_lt hSev_lt) 3
    omega
  set T := Tri.image (fun p ↦ p.1.1)
  have hT_card : T.card ≤ linkConst := by rw [linkConst_eq]; exact le_trans Finset.card_image_le hTri_card
  have htf : TriangleFreeOn (linkAdj S) (B \ T) := by
    intro a ha b hb c hc hab hbc hac
    have haB := (Finset.mem_sdiff.mp ha).1
    have hbB := (Finset.mem_sdiff.mp hb).1
    have hcB := (Finset.mem_sdiff.mp hc).1
    have hne_ab : a ≠ b := hab.1
    have hne_bc : b ≠ c := hbc.1
    have hne_ac : a ≠ c := hac.1
    have hsorted : ∃ x y z, x ∈ B \ T ∧ y ∈ B \ T ∧ z ∈ B \ T ∧ x < y ∧ y < z ∧
        linkAdj S x y ∧ linkAdj S y z ∧ linkAdj S x z := by
      rcases lt_or_gt_of_ne hne_ab with hab' | hba'
      · rcases lt_or_gt_of_ne hne_bc with hbc' | hcb'
        · exact ⟨a, b, c, ha, hb, hc, hab', hbc', hab, hbc, hac⟩
        · rcases lt_or_gt_of_ne hne_ac with hac' | hca'
          · exact ⟨a, c, b, ha, hc, hb, hac', hcb', hac, linkAdj_symm S _ _ hbc, hab⟩
          · exact ⟨c, a, b, hc, ha, hb, hca', hab', linkAdj_symm S _ _ hac, hab,
              linkAdj_symm S _ _ hbc⟩
      · rcases lt_or_gt_of_ne hne_ac with hac' | hca'
        · exact ⟨b, a, c, hb, ha, hc, hba', hac', linkAdj_symm S _ _ hab, hac, hbc⟩
        · rcases lt_or_gt_of_ne hne_bc with hbc' | hcb'
          · exact ⟨b, c, a, hb, hc, ha, hbc', hca', hbc, linkAdj_symm S _ _ hac,
              linkAdj_symm S _ _ hab⟩
          · exact ⟨c, b, a, hc, hb, ha, hcb', hba', linkAdj_symm S _ _ hbc,
              linkAdj_symm S _ _ hab, linkAdj_symm S _ _ hac⟩
    rcases hsorted with ⟨x, y, z, hx, hy, hz, hxy, hyz, h12, h23, h13⟩
    have hxTri : ((x, y), z) ∈ Tri := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hx).1,
        (Finset.mem_sdiff.mp hy).1⟩, (Finset.mem_sdiff.mp hz).1⟩, hxy, hyz, h12, h23, h13⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨((x, y), z), hxTri, rfl⟩)
  have hB_le : B.card ≤ (n + 1) / 2 := by
    have hsub : B ⊆ (Finset.Icc 1 n).filter Odd := fun x hx ↦
      Finset.mem_filter.mpr ⟨hC' (hB_sub_C' hx), hB_odd x hx⟩
    exact le_trans (Finset.card_le_card hsub) (card_odds_Icc_le n)
  have hbranch := mis_branch_subset (adj := linkAdj S) (V := B) (T := T)
    (M := (2 : ℝ) ^ (((n : ℝ) + 1) / 4)) fun T₀ _ ↦ by
      set R := (B \ T).filter (fun v ↦ ∀ u ∈ T₀, ¬ linkAdj S u v)
      have hR_sub : R ⊆ B \ T := Finset.filter_subset _ _
      have hR_tf : TriangleFreeOn (linkAdj S) R :=
        fun a ha b hb c hc ↦ htf a (hR_sub ha) b (hR_sub hb) c (hR_sub hc)
      have hR_card : R.card ≤ (n + 1) / 2 :=
        le_trans (Finset.card_le_card (Finset.Subset.trans hR_sub Finset.sdiff_subset)) hB_le
      have hR_exp : (R.card : ℝ) / 2 ≤ ((n : ℝ) + 1) / 4 := by
        have hnat : 2 * R.card ≤ n + 1 := by omega
        have hreal : (2 : ℝ) * (R.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      exact le_trans (hujter_tuza (linkAdj_symm S) (linkAdj_irrefl S) R hR_tf)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hR_exp)
  have hT_pow : (2 : ℝ) ^ T.card ≤ (2 : ℝ) ^ linkConst :=
    pow_le_pow_right₀ (by norm_num) hT_card
  have hquarter : (2 : ℝ) ^ (((n : ℝ) + 1) / 4) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 4) := by
    have h1 : ((n : ℝ) + 1) / 4 = (n : ℝ) / 4 + 1 / 4 := by ring
    rw [h1, Real.rpow_add (by norm_num)]
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((n : ℝ) / 4)]
  calc ((misFinset (linkAdj S) B).card : ℝ)
      ≤ (2 : ℝ) ^ T.card * (2 : ℝ) ^ (((n : ℝ) + 1) / 4) := hbranch
    _ ≤ (2 : ℝ) ^ linkConst * (2 * (2 : ℝ) ^ ((n : ℝ) / 4)) := by
        gcongr
    _ = (2 : ℝ) ^ (linkConst + 1) * (2 : ℝ) ^ ((n : ℝ) / 4) := by
        rw [pow_succ]; ring

open scoped Classical in
private lemma card_mis_linkGraph_case3 {n : ℕ} {C' S : Finset ℕ}
    (hC' : C' ⊆ Finset.Icc 1 n) (hC'_sf : IsSumFree (C' : Set ℕ))
    (hGt : ∀ x ∈ C', n / 4 < x)
    (hS : S ⊆ Finset.Icc 1 n) (hS_sf : IsSumFree (S : Set ℕ)) :
    ((misFinset (linkAdj S) (compatSet C' S)).card : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) / 4) := by
  set B := compatSet C' S
  set WL := B.filter (· ≤ n / 2)
  set WU := B.filter (fun x ↦ n / 2 < x)
  have hB_sub : B ⊆ C' := Finset.filter_subset _ _
  have hB_sf : IsSumFree (B : Set ℕ) := isSumFree_subset hB_sub hC'_sf
  have hWU_eq : B \ WL = WU := by
    ext x
    simp only [WL, WU, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hxB, hnot⟩
      exact ⟨hxB, by by_contra hle; exact hnot ⟨hxB, by omega⟩⟩
    · rintro ⟨hxB, hgt⟩
      exact ⟨hxB, fun h ↦ by omega⟩
  have hWU_tf : TriangleFreeOn (linkAdj S) WU := by
    intro a ha b hb c hc hab hbc hac
    have hdiff : ∀ u ∈ WU, ∀ v ∈ WU, u < v → linkAdj S u v → v - u ∈ S := by
      intro u hu v hv huv ⟨_, s, hsS, hor⟩
      have hu_gt := (Finset.mem_filter.mp hu).2
      have hv_gt := (Finset.mem_filter.mp hv).2
      have hs_le := (Finset.mem_Icc.mp (hS hsS)).2
      rcases hor with h | h | h
      · omega
      · have : v - u = s := by omega
        exact this ▸ hsS
      · omega
    have hne_ab : a ≠ b := hab.1
    have hne_bc : b ≠ c := hbc.1
    have hne_ac : a ≠ c := hac.1
    have hsorted : ∃ x y z, x ∈ WU ∧ y ∈ WU ∧ z ∈ WU ∧ x < y ∧ y < z ∧
        linkAdj S x y ∧ linkAdj S y z ∧ linkAdj S x z := by
      rcases lt_or_gt_of_ne hne_ab with hab' | hba'
      · rcases lt_or_gt_of_ne hne_bc with hbc' | hcb'
        · exact ⟨a, b, c, ha, hb, hc, hab', hbc', hab, hbc, hac⟩
        · rcases lt_or_gt_of_ne hne_ac with hac' | hca'
          · exact ⟨a, c, b, ha, hc, hb, hac', hcb', hac, linkAdj_symm S _ _ hbc, hab⟩
          · exact ⟨c, a, b, hc, ha, hb, hca', hab', linkAdj_symm S _ _ hac, hab,
              linkAdj_symm S _ _ hbc⟩
      · rcases lt_or_gt_of_ne hne_ac with hac' | hca'
        · exact ⟨b, a, c, hb, ha, hc, hba', hac', linkAdj_symm S _ _ hab, hac, hbc⟩
        · rcases lt_or_gt_of_ne hne_bc with hbc' | hcb'
          · exact ⟨b, c, a, hb, hc, ha, hbc', hca', hbc, linkAdj_symm S _ _ hac,
              linkAdj_symm S _ _ hab⟩
          · exact ⟨c, b, a, hc, hb, ha, hcb', hba', linkAdj_symm S _ _ hbc,
              linkAdj_symm S _ _ hab, linkAdj_symm S _ _ hac⟩
    rcases hsorted with ⟨x, y, z, hx, hy, hz, hxy, hyz, h12, h23, h13⟩
    have d1 := hdiff x hx y hy hxy h12
    have d2 := hdiff y hy z hz hyz h23
    have d3 := hdiff x hx z hz (lt_trans hxy hyz) h13
    have hforb := (isSumFree_iff.mp hS_sf) (y - x) (Finset.mem_coe.mpr d1) (z - y) (Finset.mem_coe.mpr d2)
    have hsum : y - x + (z - y) = z - x := by omega
    rw [hsum] at hforb
    exact hforb (Finset.mem_coe.mpr d3)
  have hexp_nat : 2 * WL.card + WU.card ≤ (n + 3) / 2 := by
    have hWU_sub : WU ⊆ Finset.Icc (n / 2 + 1) n := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hgt⟩
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp (hC' (hB_sub hxB))).2⟩
    have hIcc_card : (Finset.Icc (n / 2 + 1) n).card = n - n / 2 := by
      rw [Nat.card_Icc]; omega
    rcases WL.eq_empty_or_nonempty with hWL0 | hWLne
    · rw [hWL0, Finset.card_empty]
      have := Finset.card_le_card hWU_sub
      rw [hIcc_card] at this
      omega
    · have hsum_sub : sumSetNat WL WL ⊆ Finset.Icc (n / 2 + 1) n := by
        intro z hz
        rcases mem_sumSetNat.mp hz with ⟨a, ha, b, hb, rfl⟩
        have haB := (Finset.mem_filter.mp ha).1
        have hbB := (Finset.mem_filter.mp hb).1
        have ha_gt := hGt a (hB_sub haB)
        have hb_gt := hGt b (hB_sub hbB)
        have ha_le := (Finset.mem_filter.mp ha).2
        have hb_le := (Finset.mem_filter.mp hb).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdisj : Disjoint (sumSetNat WL WL) WU := by
        rw [Finset.disjoint_left]; intro z hz hzU
        rcases mem_sumSetNat.mp hz with ⟨a, ha, b, hb, rfl⟩
        exact (isSumFree_iff.mp hB_sf) a (Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1)
          b (Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hzU).1)
      have hsum_card : 2 * WL.card - 1 ≤ (sumSetNat WL WL).card := by
        have := card_sumSetNat_ge WL WL hWLne hWLne; omega
      have hu := Finset.card_le_card (Finset.union_subset hsum_sub hWU_sub)
      rw [Finset.card_union_of_disjoint hdisj, hIcc_card] at hu
      omega
  have hbranch := mis_branch_subset (adj := linkAdj S) (V := B) (T := WL)
    (M := (2 : ℝ) ^ ((WU.card : ℝ) / 2)) fun T₀ _ ↦ by
      set R := (B \ WL).filter (fun v ↦ ∀ u ∈ T₀, ¬ linkAdj S u v)
      have hR_sub : R ⊆ WU := hWU_eq ▸ Finset.filter_subset _ _
      have hR_tf : TriangleFreeOn (linkAdj S) R :=
        fun a ha b hb c hc ↦ hWU_tf a (hR_sub ha) b (hR_sub hb) c (hR_sub hc)
      have hR_card : (R.card : ℝ) / 2 ≤ (WU.card : ℝ) / 2 := by
        have : (R.card : ℝ) ≤ (WU.card : ℝ) := by exact_mod_cast Finset.card_le_card hR_sub
        linarith
      exact le_trans (hujter_tuza (linkAdj_symm S) (linkAdj_irrefl S) R hR_tf)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hR_card)
  have hexpR : (WL.card : ℝ) + (WU.card : ℝ) / 2 ≤ (n : ℝ) / 4 + 1 := by
    have h1 : 4 * WL.card + 2 * WU.card ≤ n + 3 := by omega
    have h2 : (4 : ℝ) * (WL.card : ℝ) + 2 * (WU.card : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast h1
    linarith
  calc ((misFinset (linkAdj S) B).card : ℝ)
      ≤ (2 : ℝ) ^ WL.card * (2 : ℝ) ^ ((WU.card : ℝ) / 2) := hbranch
    _ = (2 : ℝ) ^ ((WL.card : ℝ) + (WU.card : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / 4 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpR
    _ = 2 * (2 : ℝ) ^ ((n : ℝ) / 4) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring


/-! #### Case 2b (Dense Even Link Set) & Unified Link-Graph Bound -/

private lemma card_odds_Icc_eq (M : ℕ) :
    ((Finset.Icc 1 M).filter Odd).card = (M + 1) / 2 := by
  refine le_antisymm (card_odds_Icc_le M) ?_
  have hsub : (Finset.range ((M + 1) / 2)).image (fun k ↦ 2 * k + 1) ⊆
      (Finset.Icc 1 M).filter Odd := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  have hcard : ((Finset.range ((M + 1) / 2)).image (fun k ↦ 2 * k + 1)).card = (M + 1) / 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  exact hcard ▸ Finset.card_le_card hsub

open scoped Classical in
private lemma exists_high_deg_case2b {n : ℕ} (hn : 1000 ≤ n) {S W : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hSev : 4100 ≤ (S.filter Even).card)
    (hW : W ⊆ (Finset.Icc 1 n).filter Odd) (hW_card : 46 * n ≤ 100 * W.card) :
    ∃ v ∈ W, 560 ≤ (nbhdOn (linkAdj S) W v).card := by
  set Odds := (Finset.Icc 1 n).filter Odd
  set Miss := Odds \ W
  set Se := S.filter Even
  have hOdds_card : Odds.card = (n + 1) / 2 := card_odds_Icc_eq n
  have hMiss_card : 100 * Miss.card ≤ 4 * n + 50 := by
    have h1 : Miss.card = Odds.card - W.card := Finset.card_sdiff_of_subset hW
    have h2 : W.card ≤ Odds.card := Finset.card_le_card hW
    omega
  let EW : ℕ → Finset (ℕ × ℕ) := fun e ↦
    (W ×ˢ W).filter (fun p ↦ p.1 < p.2 ∧ (p.1 + p.2 = e ∨ p.2 - p.1 = e))
  have hEW_lb : ∀ e ∈ Se, 7 * n ≤ 100 * (EW e).card := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heS, ⟨ke, hke⟩⟩
    have he_Icc := Finset.mem_Icc.mp (hS heS)
    by_cases hhalf : e ≤ n / 2
    · set P := (Finset.Icc 1 (n - e)).filter Odd
      have hP_card : P.card = (n - e + 1) / 2 := card_odds_Icc_eq (n - e)
      set P₁ := P.filter (· ∈ Miss)
      set P₂ := P.filter (fun x ↦ x + e ∈ Miss)
      set P₃ := P.filter (fun x ↦ (x, x + e) ∈ EW e)
      have hcov : P ⊆ P₁ ∪ (P₂ ∪ P₃) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxI, ⟨kx, hkx⟩⟩
        have hxIcc := Finset.mem_Icc.mp hxI
        have hxOdds : x ∈ Odds :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨kx, hkx⟩⟩
        have hxeOdds : x + e ∈ Odds :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨kx + ke, by omega⟩⟩
        by_cases hxW : x ∈ W
        · by_cases hxeW : x + e ∈ W
          · refine Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hx, Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hxW, hxeW⟩, by omega, Or.inr (by omega)⟩⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hxeOdds, hxeW⟩⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hxOdds, hxW⟩⟩)
      have hP₁_le : P₁.card ≤ Miss.card :=
        Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2
      have hP₂_le : P₂.card ≤ Miss.card :=
        Finset.card_le_card_of_injOn (fun x ↦ x + e)
          (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
          (fun x₁ _ x₂ _ h ↦ by dsimp only at h; omega)
      have hP₃_le : P₃.card ≤ (EW e).card :=
        Finset.card_le_card_of_injOn (fun x ↦ (x, x + e))
          (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
          (fun x₁ _ x₂ _ h ↦ congrArg Prod.fst h)
      have hu := Finset.card_le_card hcov
      have hu1 := Finset.card_union_le P₁ (P₂ ∪ P₃)
      have hu2 := Finset.card_union_le P₂ P₃
      omega
    · set Q := (Finset.Icc 1 (e / 2 - 1)).filter Odd
      have hQ_card : Q.card = (e / 2) / 2 := by
        rw [card_odds_Icc_eq (e / 2 - 1)]; congr 1; omega
      set Q₁ := Q.filter (· ∈ Miss)
      set Q₂ := (Q.filter (fun x ↦ e - x ∈ Miss)).image (fun x ↦ e - x)
      set Q₃ := Q.filter (fun x ↦ (x, e - x) ∈ EW e)
      have hcov : Q ⊆ Q₁ ∪ (Q.filter (fun x ↦ e - x ∈ Miss) ∪ Q₃) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxI, ⟨kx, hkx⟩⟩
        have hxIcc := Finset.mem_Icc.mp hxI
        have hxOdds : x ∈ Odds :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨kx, hkx⟩⟩
        have hexOdds : e - x ∈ Odds :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨ke - kx - 1, by omega⟩⟩
        by_cases hxW : x ∈ W
        · by_cases hexW : e - x ∈ W
          · refine Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hx, Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hxW, hexW⟩, by omega, Or.inl (by omega)⟩⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hexOdds, hexW⟩⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hxOdds, hxW⟩⟩)
      have hQ₁_sub : Q₁ ⊆ Miss := fun x hx ↦ (Finset.mem_filter.mp hx).2
      have hQ₂_sub : Q₂ ⊆ Miss := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
      have hQ12_disj : Disjoint Q₁ Q₂ := by
        rw [Finset.disjoint_left]; intro y hy₁ hy₂
        have hy_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1).2
        rcases Finset.mem_image.mp hy₂ with ⟨x, hx, rfl⟩
        have hx_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2
        omega
      have hQ₂_card : Q₂.card = (Q.filter (fun x ↦ e - x ∈ Miss)).card := by
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1).2
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1).2
        omega
      have hQ12_le : Q₁.card + (Q.filter (fun x ↦ e - x ∈ Miss)).card ≤ Miss.card := by
        rw [← hQ₂_card, ← Finset.card_union_of_disjoint hQ12_disj]
        exact Finset.card_le_card (Finset.union_subset hQ₁_sub hQ₂_sub)
      have hQ₃_le : Q₃.card ≤ (EW e).card :=
        Finset.card_le_card_of_injOn (fun x ↦ (x, e - x))
          (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
          (fun x₁ _ x₂ _ h ↦ congrArg Prod.fst h)
      have hu := Finset.card_le_card hcov
      have hu1 := Finset.card_union_le Q₁ (Q.filter (fun x ↦ e - x ∈ Miss) ∪ Q₃)
      have hu2 := Finset.card_union_le (Q.filter (fun x ↦ e - x ∈ Miss)) Q₃
      omega
  set EW_all := (W ×ˢ W).filter (fun p ↦ p.1 < p.2 ∧ linkAdj S p.1 p.2)
  have hEW_sub : ∀ e ∈ Se, EW e ⊆ EW_all := by
    intro e he p hp
    rcases Finset.mem_filter.mp hp with ⟨hpWW, hlt, hor⟩
    have heS : e ∈ S := (Finset.mem_filter.mp he).1
    refine Finset.mem_filter.mpr ⟨hpWW, hlt, by omega, e, heS, ?_⟩
    rcases hor with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
  have hsum_le_2EW : ∑ e ∈ Se, (EW e).card ≤ 2 * EW_all.card := by
    have hrewrite : ∀ e ∈ Se, (EW e).card = ∑ p ∈ EW_all, if p ∈ EW e then 1 else 0 := by
      intro e he
      rw [← Finset.card_filter]
      congr 1; ext p
      simp only [Finset.mem_filter]
      exact ⟨fun hp ↦ ⟨hEW_sub e he hp, hp⟩, And.right⟩
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    calc ∑ p ∈ EW_all, ∑ e ∈ Se, (if p ∈ EW e then 1 else 0)
        ≤ ∑ _p ∈ EW_all, 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [← Finset.card_filter]
          have hsub : Se.filter (fun e ↦ p ∈ EW e) ⊆ {p.1 + p.2, p.2 - p.1} := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2.2 with h | h <;> omega
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      _ = 2 * EW_all.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hEW_all_lb : 143 * n ≤ EW_all.card := by
    have h1 : 7 * n * Se.card ≤ 100 * ∑ e ∈ Se, (EW e).card := by
      rw [Finset.mul_sum]
      calc 7 * n * Se.card = ∑ _e ∈ Se, 7 * n := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ Se, 100 * (EW e).card := Finset.sum_le_sum hEW_lb
    have h2 : 7 * n * 4100 ≤ 7 * n * Se.card := Nat.mul_le_mul_left (7 * n) hSev
    have h3 : 100 * ∑ e ∈ Se, (EW e).card ≤ 100 * (2 * EW_all.card) :=
      Nat.mul_le_mul_left 100 hsum_le_2EW
    omega
  have hhandshake : 2 * EW_all.card ≤ ∑ v ∈ W, (nbhdOn (linkAdj S) W v).card := by
    have h2eq : 2 * EW_all.card = ∑ p ∈ EW_all, ∑ v ∈ W, if v = p.1 ∨ v = p.2 then 1 else 0 := by
      calc 2 * EW_all.card
          = ∑ _p ∈ EW_all, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ p ∈ EW_all, ∑ v ∈ W, if v = p.1 ∨ v = p.2 then 1 else 0 := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [← Finset.card_filter]
            rcases Finset.mem_filter.mp hp with ⟨hpWW, hlt, _⟩
            rcases Finset.mem_product.mp hpWW with ⟨hp1, hp2⟩
            have hset : W.filter (fun v ↦ v = p.1 ∨ v = p.2) = {p.1, p.2} := by
              ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨And.right, fun h ↦ ⟨h.elim (fun h1 ↦ h1 ▸ hp1) (fun h2 ↦ h2 ▸ hp2), h⟩⟩
            rw [hset, Finset.card_pair (by omega)]
    rw [h2eq, Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← Finset.card_filter]
    refine Finset.card_le_card_of_injOn (fun p ↦ if p.1 = v then p.2 else p.1) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hpE, h1 | h2⟩
      · rcases Finset.mem_filter.mp hpE with ⟨hpWW, _, hadj⟩
        rcases Finset.mem_product.mp hpWW with ⟨_, hp2⟩
        rw [Finset.mem_coe, mem_nbhdOn]
        have h1' : p.1 = v := h1.symm
        simp only [h1', ↓reduceIte]
        exact ⟨hp2, h1' ▸ hadj⟩
      · rcases Finset.mem_filter.mp hpE with ⟨hpWW, hlt, hadj⟩
        rcases Finset.mem_product.mp hpWW with ⟨hp1, _⟩
        rw [Finset.mem_coe, mem_nbhdOn]
        have hne : p.1 ≠ v := by omega
        simp only [hne, ↓reduceIte]
        exact ⟨hp1, linkAdj_symm S _ _ (h2.symm ▸ hadj)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨hpE₁, h1₁ | h2₁⟩ <;>
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨hpE₂, h1₂ | h2₂⟩
      · have a1 : p₁.1 = v := h1₁.symm; have a2 : p₂.1 = v := h1₂.symm
        simp only [a1, a2, ↓reduceIte] at heq
        exact Prod.ext (a1.trans a2.symm) heq
      · have a1 : p₁.1 = v := h1₁.symm
        have hlt₁ := (Finset.mem_filter.mp hpE₁).2.1
        have hlt₂ := (Finset.mem_filter.mp hpE₂).2.1
        have hne₂ : p₂.1 ≠ v := by omega
        simp only [a1, hne₂, ↓reduceIte] at heq; omega
      · have a2 : p₂.1 = v := h1₂.symm
        have hlt₁ := (Finset.mem_filter.mp hpE₁).2.1
        have hlt₂ := (Finset.mem_filter.mp hpE₂).2.1
        have hne₁ : p₁.1 ≠ v := by omega
        simp only [hne₁, a2, ↓reduceIte] at heq; omega
      · have hlt₁ := (Finset.mem_filter.mp hpE₁).2.1
        have hlt₂ := (Finset.mem_filter.mp hpE₂).2.1
        have hne₁ : p₁.1 ≠ v := by omega
        have hne₂ : p₂.1 ≠ v := by omega
        simp only [hne₁, hne₂, ↓reduceIte] at heq
        exact Prod.ext heq (h2₁.symm.trans h2₂)
  by_contra hno
  push Not at hno
  have hsum_ub : ∑ v ∈ W, (nbhdOn (linkAdj S) W v).card ≤ 559 * W.card := by
    calc ∑ v ∈ W, (nbhdOn (linkAdj S) W v).card
        ≤ ∑ _v ∈ W, 559 := Finset.sum_le_sum fun v hv ↦ Nat.le_of_lt_succ (hno v hv)
      _ = 559 * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hW_ub : W.card ≤ (n + 1) / 2 := hOdds_card ▸ Finset.card_le_card hW
  omega

open scoped Classical in
private lemma card_mis_linkGraph_case2b {n : ℕ} (hn : 1000 ≤ n) {C' S : Finset ℕ}
    (hC' : C' ⊆ Finset.Icc 1 n) (hOdd : ∀ x ∈ C', Odd x)
    (hS : S ⊆ Finset.Icc 1 n) (hSev : 4100 ≤ (S.filter Even).card) :
    ((misFinset (linkAdj S) (compatSet C' S)).card : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) / 4) := by
  set B := compatSet C' S
  have hB_sub_Odds : B ⊆ (Finset.Icc 1 n).filter Odd := fun x hx ↦
    Finset.mem_filter.mpr ⟨hC' (Finset.filter_subset _ _ hx), hOdd x (Finset.filter_subset _ _ hx)⟩
  let c : ℝ := 46 * (n : ℝ) / 100
  let Φ : ℝ → ℝ := fun m ↦ (3 : ℝ) ^ (c / 3) * (101 / 100 : ℝ) ^ (m - c)
  have hΦ_mono : ∀ {x y : ℝ}, x ≤ y → Φ x ≤ Φ y := fun hxy ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
  have hΦ_bound : ∀ W : Finset ℕ, W ⊆ (Finset.Icc 1 n).filter Odd →
      ((misFinset (linkAdj S) W).card : ℝ) ≤ Φ (W.card : ℝ) := by
    intro W hW
    induction hcard : W.card using Nat.strong_induction_on generalizing W with
    | h m ih =>
      by_cases hsmall : 100 * W.card < 46 * n
      · have hW_le_c : (W.card : ℝ) ≤ c := by
          have : (100 : ℝ) * (W.card : ℝ) ≤ 46 * (n : ℝ) := by
            exact_mod_cast (show 100 * W.card ≤ 46 * n by omega)
          dsimp [c]; linarith
        have hpow_le : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ ((W.card : ℝ) - c) ≤
            (101 / 100 : ℝ) ^ ((W.card : ℝ) - c) := by
          have h1 : (101 / 100 : ℝ) ^ (c - (W.card : ℝ)) ≤
              ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ (c - (W.card : ℝ)) :=
            Real.rpow_le_rpow (by norm_num) one_01_le_three_cbrt (by linarith)
          have h2 := inv_anti₀ (by positivity) h1
          rw [← Real.rpow_neg (by positivity), ← Real.rpow_neg (by norm_num)] at h2
          simpa only [neg_sub] using h2
        have h3_eq : (3 : ℝ) ^ ((W.card : ℝ) / 3) =
            (3 : ℝ) ^ (c / 3) * ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ ((W.card : ℝ) - c) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
        calc ((misFinset (linkAdj S) W).card : ℝ)
            ≤ (3 : ℝ) ^ ((W.card : ℝ) / 3) := moon_moser (linkAdj_symm S) (linkAdj_irrefl S) W
          _ = (3 : ℝ) ^ (c / 3) * ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ ((W.card : ℝ) - c) := h3_eq
          _ ≤ (3 : ℝ) ^ (c / 3) * (101 / 100 : ℝ) ^ ((W.card : ℝ) - c) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = Φ (m : ℝ) := by rw [hcard]
      · have hW_ge : 46 * n ≤ 100 * W.card := by omega
        obtain ⟨v, hvW, hvdeg⟩ := exists_high_deg_case2b hn hS hSev hW hW_ge
        have hclosed_ge : 561 ≤ (closedNbhdOn (linkAdj S) W v).card := by
          rw [card_closedNbhdOn (linkAdj_irrefl S) hvW]; omega
        set F₀ := (misFinset (linkAdj S) W).filter (fun I ↦ v ∉ I)
        set F₁ := (misFinset (linkAdj S) W).filter (fun I ↦ v ∈ I)
        have hsplit : (misFinset (linkAdj S) W).card ≤ F₀.card + F₁.card := by
          have hsub : misFinset (linkAdj S) W ⊆ F₀ ∪ F₁ := by
            intro I hI
            by_cases hvI : v ∈ I
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, hvI⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hvI⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le F₀ F₁)
        have hF₀ : F₀.card ≤ (misFinset (linkAdj S) (W.erase v)).card :=
          mis_delete_vertex_card fun I hI ↦
            ⟨mem_misFinset.mp (Finset.mem_filter.mp hI).1, (Finset.mem_filter.mp hI).2⟩
        have hF₁ : F₁.card ≤ (misFinset (linkAdj S) (W \ closedNbhdOn (linkAdj S) W v)).card :=
          mis_containing_card_le fun I hI ↦
            ⟨mem_misFinset.mp (Finset.mem_filter.mp hI).1, (Finset.mem_filter.mp hI).2⟩
        have hW1_card : (W.erase v).card = m - 1 := by
          rw [Finset.card_erase_of_mem hvW, hcard]
        have hW1_lt : (W.erase v).card < m := by
          have : 0 < m := hcard ▸ Finset.card_pos.mpr ⟨v, hvW⟩
          omega
        have hW2_card : (W \ closedNbhdOn (linkAdj S) W v).card ≤ m - 561 := by
          rw [Finset.card_sdiff_of_subset closedNbhdOn_subset, hcard]; omega
        have hW2_lt : (W \ closedNbhdOn (linkAdj S) W v).card < m := by
          have hsub_le : (closedNbhdOn (linkAdj S) W v).card ≤ W.card :=
            Finset.card_le_card closedNbhdOn_subset
          omega
        have hih1 := ih (W.erase v).card hW1_lt (W.erase v)
          (Finset.Subset.trans (Finset.erase_subset v W) hW) rfl
        have hih2 := ih (W \ closedNbhdOn (linkAdj S) W v).card hW2_lt
          (W \ closedNbhdOn (linkAdj S) W v)
          (Finset.Subset.trans Finset.sdiff_subset hW) rfl
        have hm1 : ((W.erase v).card : ℝ) ≤ (m : ℝ) - 1 := by
          have hpos : 1 ≤ m := hcard ▸ Finset.card_pos.mpr ⟨v, hvW⟩
          rw [hW1_card, Nat.cast_sub hpos]; simp
        have hm561 : ((W \ closedNbhdOn (linkAdj S) W v).card : ℝ) ≤ (m : ℝ) - 561 := by
          have h561 : 561 ≤ m := by
            have := Finset.card_le_card (closedNbhdOn_subset (adj := linkAdj S) (V := W) (u := v))
            omega
          have h1 : ((W \ closedNbhdOn (linkAdj S) W v).card : ℝ) ≤ ((m - 561 : ℕ) : ℝ) := by
            exact_mod_cast hW2_card
          rw [Nat.cast_sub h561] at h1
          exact_mod_cast h1
        have hstep1 : Φ ((m : ℝ) - 1) = Φ (m : ℝ) * (101 / 100 : ℝ) ^ (-1 : ℝ) := by
          dsimp [Φ]
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]
          congr 2; ring
        have hstep2 : Φ ((m : ℝ) - 561) = Φ (m : ℝ) * (101 / 100 : ℝ) ^ (-561 : ℝ) := by
          dsimp [Φ]
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]
          congr 2; ring
        have hΦ_pos : 0 ≤ Φ (m : ℝ) := by dsimp [Φ]; positivity
        calc ((misFinset (linkAdj S) W).card : ℝ)
            ≤ (F₀.card : ℝ) + (F₁.card : ℝ) := by exact_mod_cast hsplit
          _ ≤ ((misFinset (linkAdj S) (W.erase v)).card : ℝ) +
              ((misFinset (linkAdj S) (W \ closedNbhdOn (linkAdj S) W v)).card : ℝ) := by
              gcongr
          _ ≤ Φ ((W.erase v).card : ℝ) + Φ ((W \ closedNbhdOn (linkAdj S) W v).card : ℝ) :=
              add_le_add hih1 hih2
          _ ≤ Φ ((m : ℝ) - 1) + Φ ((m : ℝ) - 561) :=
              add_le_add (hΦ_mono hm1) (hΦ_mono hm561)
          _ = Φ (m : ℝ) * ((101 / 100 : ℝ) ^ (-1 : ℝ) + (101 / 100 : ℝ) ^ (-561 : ℝ)) := by
              rw [hstep1, hstep2]; ring
          _ ≤ Φ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left one_01_branch_ineq hΦ_pos
          _ = Φ (m : ℝ) := by rw [mul_one]
  have hB_le : (B.card : ℝ) ≤ (n : ℝ) / 2 + 1 / 2 := by
    have hnat : 2 * B.card ≤ n + 1 := by
      have := le_trans (Finset.card_le_card hB_sub_Odds) (card_odds_Icc_le n)
      omega
    have hreal : (2 : ℝ) * (B.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hΦ_eval : Φ ((n : ℝ) / 2 + 1 / 2) =
      ((3 : ℝ) ^ (46 / 300 : ℝ) * (101 / 100 : ℝ) ^ (4 / 100 : ℝ)) ^ (n : ℝ) *
      (101 / 100 : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [Φ, c]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hsqrt_le : (101 / 100 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (101 / 100 : ℝ) ^ (1 / 2 : ℝ)
        ≤ (101 / 100 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ 2 := by rw [Real.rpow_one]; norm_num
  calc ((misFinset (linkAdj S) B).card : ℝ)
      ≤ Φ (B.card : ℝ) := hΦ_bound B hB_sub_Odds
    _ ≤ Φ ((n : ℝ) / 2 + 1 / 2) := hΦ_mono hB_le
    _ = ((3 : ℝ) ^ (46 / 300 : ℝ) * (101 / 100 : ℝ) ^ (4 / 100 : ℝ)) ^ (n : ℝ) *
        (101 / 100 : ℝ) ^ (1 / 2 : ℝ) := hΦ_eval
    _ ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (n : ℝ) * 2 := by
        gcongr
        exact case2b_base_le
    _ = 2 * (2 : ℝ) ^ ((n : ℝ) / 4) := by
        rw [← Real.rpow_mul (by norm_num)]; ring_nf

open scoped Classical in
private lemma card_mis_linkGraph_le {n : ℕ} (hn : 1000 ≤ n) {C' S : Finset ℕ}
    (hC' : C' ⊆ Finset.Icc 1 n) (hC'_sf : IsSumFree (C' : Set ℕ))
    (hS : S ⊆ Finset.Icc 1 n) (hS_sf : IsSumFree (S : Set ℕ)) :
    ((misFinset (linkAdj S) (compatSet C' S)).card : ℝ) ≤
      (2 : ℝ) ^ (linkConst + 2) * (2 : ℝ) ^ ((n : ℝ) / 4) := by
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (linkConst + 2) := one_le_pow₀ (by norm_num)
  have h2pow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (linkConst + 2) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (linkConst + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2pow_ge_prev : (2 : ℝ) ^ (linkConst + 1) ≤ (2 : ℝ) ^ (linkConst + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2n_pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by positivity
  by_cases hsmall : 100 * C'.card < 47 * n
  · exact le_trans (card_mis_linkGraph_case1 hsmall) (by nlinarith)
  · have hge : 47 * n ≤ 100 * C'.card := by omega
    rcases sharp_sumfree_stability_47 (by omega) hC' hC'_sf hge with hOdd | hGt
    · by_cases hSev : (S.filter Even).card < 4100
      · exact le_trans (card_mis_linkGraph_case2a hC' hOdd hS_sf hSev)
          (mul_le_mul_of_nonneg_right h2pow_ge_prev h2n_pos)
      · exact le_trans (card_mis_linkGraph_case2b hn hC' hOdd hS (by omega))
          (mul_le_mul_of_nonneg_right h2pow_ge2 h2n_pos)
    · exact le_trans (card_mis_linkGraph_case3 hC' hC'_sf hGt hS hS_sf)
        (mul_le_mul_of_nonneg_right h2pow_ge2 h2n_pos)


/-! #### Final Asymptotic Upper Bound & BLST (2015) Theorem -/

private lemma fm_eventually_le_two_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (fm n : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 + ε) * (n : ℝ)) := by
  classical
  set η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hrem⟩ := green_sumfree_removal hη
  obtain ⟨K, N₀, hcont⟩ := schur_container_lemma hδ
  set C₀ : ℕ := linkConst + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₁, hN₁_ge⟩ : ∃ N₁ : ℕ, 8 * (C₀ : ℝ) / (3 * ε) ≤ (N₁ : ℝ) :=
    ⟨Nat.ceil (8 * (C₀ : ℝ) / (3 * ε)), Nat.le_ceil _⟩
  obtain ⟨B, hB_ge⟩ : ∃ B : ℕ, 16 * (K : ℝ) / ((3 * ε / 8) * Real.log 2) ≤ (B : ℝ) :=
    ⟨Nat.ceil (16 * (K : ℝ) / ((3 * ε / 8) * Real.log 2)), Nat.le_ceil _⟩
  set N_big : ℕ := max (max 1000 N₀) (max N₁ (B ^ 4))
  filter_upwards [Filter.eventually_ge_atTop N_big] with n hn
  have hn_1000 : 1000 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_N0 : N₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_N1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_B4 : B ^ 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨𝒞, h𝒞_card, h𝒞_tri, h𝒞_cov⟩ := hcont n hn_N0
  let slice : Finset ℕ → Finset (Finset ℕ) := fun C ↦
    (Finset.Icc 1 n).powerset.filter (fun I ↦ IsMaximalSumFree n I ∧ I ⊆ C)
  have hfm_cov : ((Finset.Icc 1 n).powerset.filter fun A ↦ IsMaximalSumFree n A) ⊆
      𝒞.biUnion slice := by
    intro I hI
    rcases Finset.mem_filter.mp hI with ⟨hIpow, hImax⟩
    obtain ⟨C, hC𝒞, hIC⟩ := h𝒞_cov I hImax.1 hImax.2.1
    exact Finset.mem_biUnion.mpr ⟨C, hC𝒞, Finset.mem_filter.mpr ⟨hIpow, hImax, hIC⟩⟩
  have hslice_bound : ∀ C ∈ 𝒞,
      ((slice C).card : ℝ) ≤
        (2 : ℝ) ^ (η * (n : ℝ)) * ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((n : ℝ) / 4)) := by
    intro C hC
    rcases h𝒞_tri C hC with ⟨hC_sub, hC_t⟩
    obtain ⟨C', hC'_sub, hC'_sf, hdiff_lt⟩ := hrem n (by omega) C hC_sub hC_t
    have hlink := card_maxSumFree_in_container_le hC_sub hC'_sub hC'_sf
    have hC'_Icc : C' ⊆ Finset.Icc 1 n := Finset.Subset.trans hC'_sub hC_sub
    have hsum_le : ∑ S ∈ (C \ C').powerset.filter (fun S : Finset ℕ ↦ IsSumFree (S : Set ℕ)),
        ((misFinset (linkAdj S) (compatSet C' S)).card : ℝ) ≤
        (((C \ C').powerset.filter (fun S : Finset ℕ ↦ IsSumFree (S : Set ℕ))).card : ℝ) *
          ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((n : ℝ) / 4)) := by
      calc ∑ S ∈ (C \ C').powerset.filter (fun S : Finset ℕ ↦ IsSumFree (S : Set ℕ)),
            ((misFinset (linkAdj S) (compatSet C' S)).card : ℝ)
          ≤ ∑ _S ∈ (C \ C').powerset.filter (fun S : Finset ℕ ↦ IsSumFree (S : Set ℕ)),
              ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((n : ℝ) / 4)) := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            rcases Finset.mem_filter.mp hS with ⟨hSpow, hS_sf⟩
            have hS_Icc : S ⊆ Finset.Icc 1 n :=
              Finset.Subset.trans (Finset.mem_powerset.mp hSpow)
                (Finset.Subset.trans Finset.sdiff_subset hC_sub)
            exact card_mis_linkGraph_le hn_1000 hC'_Icc hC'_sf hS_Icc hS_sf
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_le : (((C \ C').powerset.filter (fun S : Finset ℕ ↦ IsSumFree (S : Set ℕ))).card : ℝ) ≤
        (2 : ℝ) ^ (η * (n : ℝ)) := by
      have h1 : (((C \ C').powerset.filter (fun S : Finset ℕ ↦ IsSumFree (S : Set ℕ))).card : ℝ) ≤
          ((C \ C').powerset.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h1
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hdiff_lt))
    exact le_trans hlink (le_trans hsum_le
      (mul_le_mul_of_nonneg_right hpow_le (by positivity)))
  have hfm_nat : fm n ≤ ∑ C ∈ 𝒞, (slice C).card :=
    le_trans (Finset.card_le_card hfm_cov) Finset.card_biUnion_le
  have hfm_R : (fm n : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (K * (Nat.sqrt n + 1)) * (2 : ℝ) ^ C₀ *
      (2 : ℝ) ^ ((1 / 4 + η) * (n : ℝ)) := by
    have h1 : (fm n : ℝ) ≤ ∑ C ∈ 𝒞, ((slice C).card : ℝ) := by exact_mod_cast hfm_nat
    have h2 : ∑ C ∈ 𝒞, ((slice C).card : ℝ) ≤
        (𝒞.card : ℝ) * ((2 : ℝ) ^ (η * (n : ℝ)) * ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((n : ℝ) / 4))) := by
      calc ∑ C ∈ 𝒞, ((slice C).card : ℝ)
          ≤ ∑ _C ∈ 𝒞, ((2 : ℝ) ^ (η * (n : ℝ)) * ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((n : ℝ) / 4))) :=
            Finset.sum_le_sum hslice_bound
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (2 : ℝ) ^ (η * (n : ℝ)) * ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((n : ℝ) / 4)) =
        (2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((1 / 4 + η) * (n : ℝ)) := by
      have hadd : (1 / 4 + η) * (n : ℝ) = η * (n : ℝ) + (n : ℝ) / 4 := by ring
      rw [hadd, Real.rpow_add (by norm_num)]; ring
    rw [h3] at h2
    calc (fm n : ℝ)
        ≤ (𝒞.card : ℝ) * ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((1 / 4 + η) * (n : ℝ))) := le_trans h1 h2
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (K * (Nat.sqrt n + 1)) *
          ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((1 / 4 + η) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h𝒞_card (by positivity)
      _ = _ := by ring
  have haux : ((n + 1 : ℕ) : ℝ) ^ (K * (Nat.sqrt n + 1)) * (2 : ℝ) ^ C₀ ≤
      (2 : ℝ) ^ ((3 * ε / 4) * (n : ℝ)) := by
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hLHS_pos : 0 < ((n + 1 : ℕ) : ℝ) ^ (K * (Nat.sqrt n + 1)) * (2 : ℝ) ^ C₀ := by positivity
    have hRHS_pos : 0 < (2 : ℝ) ^ ((3 * ε / 4) * (n : ℝ)) := by positivity
    rw [← Real.exp_log hLHS_pos, ← Real.exp_log hRHS_pos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow (by norm_num)]
    have hlog_n1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
      rw [Real.log_rpow hn1_pos] at h1
      linarith
    have hsqrt_le : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
        have hnat : Nat.sqrt n * Nat.sqrt n ≤ n + 1 := le_trans (Nat.sqrt_le n) (Nat.le_succ n)
        have hreal : ((Nat.sqrt n : ℕ) : ℝ) * ((Nat.sqrt n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith [sq ((Nat.sqrt n : ℕ) : ℝ)]
      have h1 : ((Nat.sqrt n : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        apply rpow_le_rpow_of_pow_le (by positivity) (by positivity) (k := 2) (by norm_num)
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le]
        norm_num
        simpa [Nat.cast_add, Nat.cast_one] using hsq
      have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n + 1 by omega)) (by norm_num)
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hn1_34 : ((n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hle2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast (show n + 1 ≤ 2 * n by omega)
      calc ((n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ)
          ≤ (2 * (n : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hn1_pos.le hle2n (by norm_num)
        _ = (2 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) hn_posR.le
        _ ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
            have h234 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at h234
            exact mul_le_mul_of_nonneg_right h234 (by positivity)
    have hterm1 : ((K * (Nat.sqrt n + 1) : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
        (3 * ε / 8) * (n : ℝ) * Real.log 2 := by
      have hprod : ((K * (Nat.sqrt n + 1) : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
          16 * (K : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
        calc ((K * (Nat.sqrt n + 1) : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)
            = (K : ℝ) * (((Nat.sqrt n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
              push_cast; ring
          _ ≤ (K : ℝ) * ((2 * ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
                (4 * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
              exact mul_le_mul hsqrt_le hlog_n1
                (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega))) (by positivity)
          _ = 8 * (K : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
              ring
          _ = 8 * (K : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hn1_pos]; norm_num
          _ ≤ 8 * (K : ℝ) * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hn1_34 (by positivity)
          _ = 16 * (K : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by ring
      have hB_le : (B : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        apply rpow_le_rpow_of_pow_le (Nat.cast_nonneg B) (by positivity) (k := 4) (by norm_num)
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hn_posR.le]
        norm_num
        exact_mod_cast hn_B4
      have h16K : 16 * (K : ℝ) ≤ (3 * ε / 8) * Real.log 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hden : 0 < (3 * ε / 8) * Real.log 2 := by positivity
        have hdiv := le_trans hB_ge hB_le
        rw [div_le_iff₀ hden] at hdiv
        linarith
      calc ((K * (Nat.sqrt n + 1) : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)
          ≤ 16 * (K : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := hprod
        _ ≤ ((3 * ε / 8) * Real.log 2 * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h16K (by positivity)
        _ = (3 * ε / 8) * Real.log 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ = (3 * ε / 8) * (n : ℝ) * Real.log 2 := by
            rw [← Real.rpow_add hn_posR]; norm_num; ring
    have hterm2 : (C₀ : ℝ) * Real.log 2 ≤ (3 * ε / 8) * (n : ℝ) * Real.log 2 := by
      have hC_le : (C₀ : ℝ) ≤ (3 * ε / 8) * (n : ℝ) := by
        have h2 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_N1
        have h3 := le_trans hN₁_ge h2
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * ε)] at h3
        linarith
      nlinarith
    linarith
  calc (fm n : ℝ)
      ≤ ((n + 1 : ℕ) : ℝ) ^ (K * (Nat.sqrt n + 1)) * (2 : ℝ) ^ C₀ *
        (2 : ℝ) ^ ((1 / 4 + η) * (n : ℝ)) := hfm_R
    _ ≤ (2 : ℝ) ^ ((3 * ε / 4) * (n : ℝ)) * (2 : ℝ) ^ ((1 / 4 + η) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right haux (by positivity)
    _ = (2 : ℝ) ^ ((1 / 4 + ε) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; dsimp [η]; ring

/-- Balogh, Liu, Sharifzadeh, and Treglown [BLST15] proved that
$f_m(n)=2^{(\frac{1}{4}+o(1))n}$. -/
theorem erdos_877.variants.balogh_liu_sharifzadeh_treglown :
    Tendsto (fun n : ℕ ↦ logb 2 (fm n) / n) atTop (nhds (1 / 4)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlow := erdos_877.variants.cameron_erdos
  have hup := fm_eventually_le_two_rpow (show 0 < ε / 2 by positivity)
  have hboth : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ (2 : ℝ) ^ ((n : ℝ) / 4) < (fm n : ℝ) ∧
        (fm n : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 + ε / 2) * (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hlow, hup] with n hn hl hu
    exact ⟨hn, hl, hu⟩
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨N, hN⟩ := hboth
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn1, hlt, hle⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 4) := by positivity
  have hfm_pos : (0 : ℝ) < (fm n : ℝ) := lt_trans h2pow_pos hlt
  have hlb : (n : ℝ) / 4 < logb 2 (fm n) := by
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h2pow_pos hlt
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  have hub : logb 2 (fm n) ≤ (1 / 4 + ε / 2) * (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hfm_pos hle
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  have hlb' : 1 / 4 < logb 2 (fm n) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]; linarith
  have hub' : logb 2 (fm n) / (n : ℝ) ≤ 1 / 4 + ε / 2 := by
    rw [div_le_iff₀ hn_pos]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Erdos877
