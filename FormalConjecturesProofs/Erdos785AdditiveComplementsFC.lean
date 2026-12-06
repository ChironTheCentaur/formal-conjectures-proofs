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

public import FormalConjecturesProofs.Erdos785DanzerFC
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Ring

@[expose] public section

set_option autoImplicit false

open Filter Pointwise
open scoped Topology

namespace Erdos785

/-- The largest element of $A$ in $[1,x]$, that is $a^*(x)=\max A\cap [1,x]$
(equal to $0$ when there is no such element). -/
noncomputable def aStar (A : Set ℕ) (x : ℕ) : ℕ :=
  sSup (A ∩ Set.Icc 1 x)

/-!
## Basic Properties of `counting`, `aStar`, and Pair Counting
-/

private lemma ncard_Icc_nat (a b : ℕ) : (Set.Icc a b).ncard = b + 1 - a := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]

private lemma finite_inter_Icc (A : Set ℕ) (a b : ℕ) : (A ∩ Set.Icc a b).Finite :=
  (Set.finite_Icc a b).subset Set.inter_subset_right

private lemma counting_mono {A : Set ℕ} {x y : ℕ} (h : x ≤ y) : counting A x ≤ counting A y := by
  unfold counting
  exact Set.ncard_le_ncard
    (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right h))
    (finite_inter_Icc A 1 y)

private lemma counting_le_self (A : Set ℕ) (x : ℕ) : counting A x ≤ x := by
  unfold counting
  calc (A ∩ Set.Icc 1 x).ncard
      ≤ (Set.Icc 1 x).ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 x)
    _ = x := by
        rw [ncard_Icc_nat]
        omega

private lemma counting_Icc_split {A : Set ℕ} {x y : ℕ} (h : x ≤ y) :
    counting A x + (A ∩ Set.Icc (x + 1) y).ncard = counting A y := by
  unfold counting
  have hdisj : Disjoint (A ∩ Set.Icc 1 x) (A ∩ Set.Icc (x + 1) y) := by
    rw [Set.disjoint_left]
    intro n hn1 hn2
    have h1 : n ≤ x := hn1.2.2
    have h2 : x + 1 ≤ n := hn2.2.1
    omega
  rw [← Set.ncard_union_eq hdisj (finite_inter_Icc A 1 x) (finite_inter_Icc A (x + 1) y)]
  congr 1
  ext n
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Icc]
  constructor
  · rintro (⟨hnA, h1, h2⟩ | ⟨hnA, h1, h2⟩) <;> exact ⟨hnA, by omega, by omega⟩
  · rintro ⟨hnA, h1, h2⟩
    by_cases hnx : n ≤ x
    · exact Or.inl ⟨hnA, h1, hnx⟩
    · exact Or.inr ⟨hnA, by omega, h2⟩

private lemma ncard_inter_Icc_sub {A : Set ℕ} {x y : ℕ} (h : x ≤ y) :
    (A ∩ Set.Icc (x + 1) y).ncard = counting A y - counting A x := by
  have := counting_Icc_split (A := A) h
  omega

private lemma counting_add_le (A : Set ℕ) (x d : ℕ) : counting A (x + d) ≤ counting A x + d := by
  have hsplit := counting_Icc_split (A := A) (x := x) (y := x + d) (Nat.le_add_right x d)
  have hle : (A ∩ Set.Icc (x + 1) (x + d)).ncard ≤ d := by
    calc (A ∩ Set.Icc (x + 1) (x + d)).ncard
        ≤ (Set.Icc (x + 1) (x + d)).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc (x + 1) (x + d))
      _ = d := by
          rw [ncard_Icc_nat]
          omega
  omega

private lemma counting_tendsto_atTop {A : Set ℕ} (hA : A.Infinite) (hA₀ : 0 ∉ A) :
    Tendsto (counting A) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨S, hSA, hScard⟩ := hA.exists_subset_card_eq M
  refine ⟨S.sup id, fun x hx => ?_⟩
  have hsub : (S : Set ℕ) ⊆ A ∩ Set.Icc 1 x := by
    intro a ha
    have haA : a ∈ A := hSA ha
    have ha0 : a ≠ 0 := fun h0 => hA₀ (h0 ▸ haA)
    have hale : a ≤ S.sup id := Finset.le_sup (f := id) ha
    exact ⟨haA, by omega, le_trans hale hx⟩
  calc M = S.card := hScard.symm
    _ = (S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ (A ∩ Set.Icc 1 x).ncard := Set.ncard_le_ncard hsub (finite_inter_Icc A 1 x)

private lemma counting_real_tendsto_atTop {A : Set ℕ} (hA : A.Infinite) (hA₀ : 0 ∉ A) :
    Tendsto (fun x : ℕ => (counting A x : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (counting_tendsto_atTop hA hA₀)

private lemma counting_pos_eventually {A : Set ℕ} (hA : A.Infinite) (hA₀ : 0 ∉ A) :
    ∀ᶠ x : ℕ in atTop, 0 < counting A x :=
  (counting_tendsto_atTop hA hA₀).eventually_gt_atTop 0

private lemma aStar_eventually_spec {A : Set ℕ} (hA : A.Infinite) (hA₀ : 0 ∉ A) :
    ∀ᶠ x : ℕ in atTop,
      aStar A x ∈ A ∩ Set.Icc 1 x ∧
      (∀ a ∈ A ∩ Set.Icc 1 x, a ≤ aStar A x) ∧
      counting A (aStar A x) = counting A x := by
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  have ha₀_pos : 1 ≤ a₀ := by
    have : a₀ ≠ 0 := fun h0 => hA₀ (h0 ▸ ha₀)
    omega
  rw [Filter.eventually_atTop]
  refine ⟨a₀, fun x hx => ?_⟩
  have hne : (A ∩ Set.Icc 1 x).Nonempty := ⟨a₀, ha₀, ha₀_pos, hx⟩
  have hfin : (A ∩ Set.Icc 1 x).Finite := finite_inter_Icc A 1 x
  have hmem : aStar A x ∈ A ∩ Set.Icc 1 x := Nat.sSup_mem hne hfin.bddAbove
  have hle : ∀ a ∈ A ∩ Set.Icc 1 x, a ≤ aStar A x := fun a ha => le_csSup hfin.bddAbove ha
  refine ⟨hmem, hle, ?_⟩
  unfold counting
  congr 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_Icc]
  constructor
  · rintro ⟨haA, h1, h2⟩
    exact ⟨haA, h1, le_trans h2 hmem.2.2⟩
  · rintro ⟨haA, h1, h2⟩
    exact ⟨haA, h1, hle a ⟨haA, h1, h2⟩⟩

private lemma aStar_tendsto_atTop {A : Set ℕ} (hA : A.Infinite) (hA₀ : 0 ∉ A) :
    Tendsto (aStar A) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (counting_tendsto_atTop hA hA₀)
  filter_upwards [aStar_eventually_spec hA hA₀] with x ⟨_, _, hcnt⟩
  rw [← hcnt]
  exact counting_le_self A (aStar A x)

private lemma sum_pairs_disjoint_bound {A B : Set ℕ} (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B)
    {N₀ y : ℕ} (hcov : ∀ n ≥ N₀, n ∈ A + B) (_hNy : N₀ ≤ y)
    {W : Set (ℕ × ℕ)} (hWsub : W ⊆ (A ∩ Set.Icc 1 y) ×ˢ (B ∩ Set.Icc 1 y))
    (hWgt : ∀ p ∈ W, y < p.1 + p.2) :
    y + 1 - N₀ + W.ncard ≤ counting A y * counting B y := by
  set S : Set (ℕ × ℕ) := (A ∩ Set.Icc 1 y) ×ˢ (B ∩ Set.Icc 1 y)
  set T : Set (ℕ × ℕ) := S ∩ {p : ℕ × ℕ | p.1 + p.2 ≤ y}
  have hSfin : S.Finite := (finite_inter_Icc A 1 y).prod (finite_inter_Icc B 1 y)
  have hTfin : T.Finite := hSfin.subset Set.inter_subset_left
  have hWfin : W.Finite := hSfin.subset hWsub
  have hdisj : Disjoint T W := by
    rw [Set.disjoint_left]
    intro p hpT hpW
    have h1 : p.1 + p.2 ≤ y := hpT.2
    have h2 : y < p.1 + p.2 := hWgt p hpW
    omega
  have hTU_sub : T ∪ W ⊆ S := Set.union_subset Set.inter_subset_left hWsub
  have hTcov : Set.Icc N₀ y ⊆ (fun p : ℕ × ℕ => p.1 + p.2) '' T := by
    intro n hn
    obtain ⟨a, haA, b, hbB, hab⟩ := hcov n hn.1
    change a + b = n at hab
    have ha0 : a ≠ 0 := fun h0 => hA₀ (h0 ▸ haA)
    have hb0 : b ≠ 0 := fun h0 => hB₀ (h0 ▸ hbB)
    have hyn : n ≤ y := hn.2
    refine ⟨(a, b), ⟨⟨⟨haA, by omega, by omega⟩, ⟨hbB, by omega, by omega⟩⟩, ?_⟩, hab⟩
    change a + b ≤ y
    omega
  have hTge : y + 1 - N₀ ≤ T.ncard := by
    calc y + 1 - N₀ = (Set.Icc N₀ y).ncard := by
          rw [ncard_Icc_nat]
      _ ≤ ((fun p : ℕ × ℕ => p.1 + p.2) '' T).ncard :=
          Set.ncard_le_ncard hTcov (hTfin.image _)
      _ ≤ T.ncard := Set.ncard_image_le hTfin
  have hTU : T.ncard + W.ncard ≤ S.ncard := by
    rw [← Set.ncard_union_eq hdisj hTfin hWfin]
    exact Set.ncard_le_ncard hTU_sub hSfin
  have hScard : S.ncard = counting A y * counting B y := by
    unfold counting
    exact Set.ncard_prod
  omega

private lemma counting_mul_ge {A B : Set ℕ} (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B)
    {N₀ y : ℕ} (hcov : ∀ n ≥ N₀, n ∈ A + B) (hNy : N₀ ≤ y) :
    y + 1 - N₀ ≤ counting A y * counting B y := by
  have h := sum_pairs_disjoint_bound hA₀ hB₀ hcov hNy (W := ∅) (Set.empty_subset _) (by simp)
  simpa using h

private lemma isExactAdditiveComplement_symm {A B : Set ℕ}
    (h : IsExactAdditiveComplement A B) : IsExactAdditiveComplement B A := by
  refine ⟨?_, ?_⟩
  · have hcomm : B + A = A + B := add_comm B A
    rw [IsAdditiveComplement, hcomm]
    exact h.1
  · convert h.2 using 1
    ext x
    ring

/-!
## Part 1: Narkiewicz's Theorem (1959)
-/

/--
Narkiewicz [Na59] proved that, under the given assumptions (and perhaps swapping $A$ and $B$)
we must have $A(2x)/A(x)\to 1$ and $B(2x)/B(x)\to 2$.
-/
theorem erdos_785.variants.narkiewicz (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) :
    (Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℕ => (counting B (2 * x) : ℝ) / (counting B x : ℝ)) atTop (𝓝 2)) ∨
    (Tendsto (fun x : ℕ => (counting B (2 * x) : ℝ) / (counting B x : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ))
        atTop (𝓝 2)) := by
  set u : ℕ → ℝ := fun x => (counting A (2 * x) : ℝ) / (counting A x : ℝ)
  set v : ℕ → ℝ := fun x => (counting B (2 * x) : ℝ) / (counting B x : ℝ)
  set r : ℕ → ℝ := fun x => (counting A x * counting B x : ℝ) / (x : ℝ)
  have hr : Tendsto r atTop (𝓝 1) := h.2
  have hApos : ∀ᶠ x : ℕ in atTop, 0 < counting A x := counting_pos_eventually hA hA₀
  have hBpos : ∀ᶠ x : ℕ in atTop, 0 < counting B x := counting_pos_eventually hB hB₀
  have hu_ge : ∀ᶠ x : ℕ in atTop, 1 ≤ u x := by
    filter_upwards [hApos] with x hx
    have hpos : (0 : ℝ) < (counting A x : ℝ) := by exact_mod_cast hx
    rw [le_div_iff₀ hpos, one_mul]
    exact_mod_cast counting_mono (A := A) (by omega : x ≤ 2 * x)
  have hv_ge : ∀ᶠ x : ℕ in atTop, 1 ≤ v x := by
    filter_upwards [hBpos] with x hx
    have hpos : (0 : ℝ) < (counting B x : ℝ) := by exact_mod_cast hx
    rw [le_div_iff₀ hpos, one_mul]
    exact_mod_cast counting_mono (A := B) (by omega : x ≤ 2 * x)
  have h2x_top : Tendsto (fun x : ℕ => 2 * x) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun x hx => by omega⟩
  have hr2 : Tendsto (fun x : ℕ => r (2 * x)) atTop (𝓝 1) := hr.comp h2x_top
  have hprod : Tendsto (fun x : ℕ => u x * v x) atTop (𝓝 2) := by
    have hlim : Tendsto (fun x : ℕ => 2 * r (2 * x) * (r x)⁻¹) atTop (𝓝 (2 * 1 * 1⁻¹)) :=
      ((hr2.const_mul 2).mul (hr.inv₀ one_ne_zero))
    rw [mul_one, inv_one, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hApos, hBpos, Filter.eventually_ge_atTop 1] with x hAx hBx hx1
    have hAxR : (counting A x : ℝ) ≠ 0 := by positivity
    have hBxR : (counting B x : ℝ) ≠ 0 := by positivity
    have hxR : (x : ℝ) ≠ 0 := by positivity
    simp only [u, v, r, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  obtain ⟨N₀, hcov⟩ := Filter.eventually_atTop.1 h.1
  have huv_zero : Tendsto (fun x : ℕ => (u x - 1) * (v x - 1)) atTop (𝓝 0) := by
    set rhs : ℕ → ℝ := fun x =>
      u x * v x - ((2 : ℝ) - (N₀ : ℝ) / (x : ℝ)) * (r x)⁻¹
    have hN0_div : Tendsto (fun x : ℕ => (N₀ : ℝ) / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrhs : Tendsto rhs atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℕ => (2 : ℝ) - (N₀ : ℝ) / (x : ℝ)) atTop (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub hN0_div
      have h2 := hprod.sub (h1.mul (hr.inv₀ one_ne_zero))
      simpa using h2
    refine squeeze_zero' ?_ ?_ hrhs
    · filter_upwards [hu_ge, hv_ge] with x hux hvx
      nlinarith
    · filter_upwards [hApos, hBpos, Filter.eventually_ge_atTop (N₀ + 1)] with x hAx hBx hx
      have hAxR : (0 : ℝ) < (counting A x : ℝ) := by exact_mod_cast hAx
      have hBxR : (0 : ℝ) < (counting B x : ℝ) := by exact_mod_cast hBx
      have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      set W : Set (ℕ × ℕ) :=
        (A ∩ Set.Icc (x + 1) (2 * x)) ×ˢ (B ∩ Set.Icc (x + 1) (2 * x))
      have hWsub : W ⊆ (A ∩ Set.Icc 1 (2 * x)) ×ˢ (B ∩ Set.Icc 1 (2 * x)) := by
        rintro ⟨a, b⟩ ⟨⟨haA, ha1, ha2⟩, ⟨hbB, hb1, hb2⟩⟩
        exact ⟨⟨haA, by omega, ha2⟩, ⟨hbB, by omega, hb2⟩⟩
      have hWgt : ∀ p ∈ W, 2 * x < p.1 + p.2 := by
        rintro ⟨a, b⟩ ⟨⟨_, ha1, _⟩, ⟨_, hb1, _⟩⟩
        dsimp only
        omega
      have hbound := sum_pairs_disjoint_bound hA₀ hB₀ hcov (by omega : N₀ ≤ 2 * x) hWsub hWgt
      have hWcard : W.ncard = (counting A (2 * x) - counting A x) *
          (counting B (2 * x) - counting B x) := by
        rw [Set.ncard_prod, ncard_inter_Icc_sub (by omega : x ≤ 2 * x),
          ncard_inter_Icc_sub (by omega : x ≤ 2 * x)]
      rw [hWcard] at hbound
      have hA_le : counting A x ≤ counting A (2 * x) := counting_mono (by omega)
      have hB_le : counting B x ≤ counting B (2 * x) := counting_mono (by omega)
      have hboundR : (2 * (x : ℝ) + 1 - (N₀ : ℝ)) +
          ((counting A (2 * x) : ℝ) - (counting A x : ℝ)) *
            ((counting B (2 * x) : ℝ) - (counting B x : ℝ)) ≤
          (counting A (2 * x) : ℝ) * (counting B (2 * x) : ℝ) := by
        have hcast : ((2 * x + 1 - N₀ + (counting A (2 * x) - counting A x) *
            (counting B (2 * x) - counting B x) : ℕ) : ℝ) ≤
            ((counting A (2 * x) * counting B (2 * x) : ℕ) : ℝ) := by
          exact_mod_cast hbound
        push_cast [Nat.cast_sub (by omega : N₀ ≤ 2 * x + 1),
          Nat.cast_sub hA_le, Nat.cast_sub hB_le] at hcast
        linarith
      have hABpos : (0 : ℝ) < (counting A x : ℝ) * (counting B x : ℝ) := mul_pos hAxR hBxR
      have hdiv : ((counting A (2 * x) : ℝ) - (counting A x : ℝ)) *
            ((counting B (2 * x) : ℝ) - (counting B x : ℝ)) /
            ((counting A x : ℝ) * (counting B x : ℝ)) ≤
          ((counting A (2 * x) : ℝ) * (counting B (2 * x) : ℝ) -
            (2 * (x : ℝ) - (N₀ : ℝ))) /
            ((counting A x : ℝ) * (counting B x : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hABpos)
        linarith
      have hLHS : ((counting A (2 * x) : ℝ) - (counting A x : ℝ)) *
            ((counting B (2 * x) : ℝ) - (counting B x : ℝ)) /
            ((counting A x : ℝ) * (counting B x : ℝ)) = (u x - 1) * (v x - 1) := by
        simp only [u, v]
        field_simp
      have hRHS : ((counting A (2 * x) : ℝ) * (counting B (2 * x) : ℝ) -
            (2 * (x : ℝ) - (N₀ : ℝ))) /
            ((counting A x : ℝ) * (counting B x : ℝ)) = rhs x := by
        simp only [rhs, u, v, r]
        field_simp
      linarith
  have hstep : Tendsto (fun x : ℕ => |u (x + 1) - u x|) atTop (𝓝 0) := by
    have h3div : Tendsto (fun x : ℕ => (3 : ℝ) / (counting A x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (counting_real_tendsto_atTop hA hA₀)
    have hu_le3 : ∀ᶠ x : ℕ in atTop, u x ≤ 3 := by
      filter_upwards [hv_ge, hprod.eventually_lt_const (by norm_num : (2 : ℝ) < 3)] with x hvx huv
      nlinarith
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h3div
    filter_upwards [hApos, hu_le3] with x hAx hu3
    have hAxR : (0 : ℝ) < (counting A x : ℝ) := by exact_mod_cast hAx
    have hA1pos : (0 : ℝ) < (counting A (x + 1) : ℝ) := by
      have : counting A x ≤ counting A (x + 1) := counting_mono (by omega)
      have : 0 < counting A (x + 1) := by omega
      exact_mod_cast this
    have hA_mono : (counting A x : ℝ) ≤ (counting A (x + 1) : ℝ) := by
      exact_mod_cast counting_mono (A := A) (by omega : x ≤ x + 1)
    have hA_step : (counting A (x + 1) : ℝ) ≤ (counting A x : ℝ) + 1 := by
      exact_mod_cast counting_add_le A x 1
    have hA2_mono : (counting A (2 * x) : ℝ) ≤ (counting A (2 * (x + 1)) : ℝ) := by
      exact_mod_cast counting_mono (A := A) (by omega : 2 * x ≤ 2 * (x + 1))
    have hA2_step : (counting A (2 * (x + 1)) : ℝ) ≤ (counting A (2 * x) : ℝ) + 2 := by
      have h2eq : 2 * (x + 1) = 2 * x + 2 := by omega
      rw [h2eq]
      exact_mod_cast counting_add_le A (2 * x) 2
    have hupper : u (x + 1) - u x ≤ 3 / (counting A x : ℝ) := by
      have h1 : u (x + 1) ≤ ((counting A (2 * x) : ℝ) + 2) / (counting A x : ℝ) := by
        calc u (x + 1) = (counting A (2 * (x + 1)) : ℝ) / (counting A (x + 1) : ℝ) := rfl
          _ ≤ ((counting A (2 * x) : ℝ) + 2) / (counting A (x + 1) : ℝ) :=
              div_le_div_of_nonneg_right hA2_step (le_of_lt hA1pos)
          _ ≤ ((counting A (2 * x) : ℝ) + 2) / (counting A x : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hAxR hA_mono
      have h2 : ((counting A (2 * x) : ℝ) + 2) / (counting A x : ℝ) =
          u x + 2 / (counting A x : ℝ) := by
        simp only [u]; ring
      have h3 : 2 / (counting A x : ℝ) ≤ 3 / (counting A x : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hAxR)
      linarith
    have hlower : -(3 / (counting A x : ℝ)) ≤ u (x + 1) - u x := by
      have h1 : (counting A (2 * x) : ℝ) / ((counting A x : ℝ) + 1) ≤ u (x + 1) := by
        calc (counting A (2 * x) : ℝ) / ((counting A x : ℝ) + 1)
            ≤ (counting A (2 * x) : ℝ) / (counting A (x + 1) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hA1pos hA_step
          _ ≤ (counting A (2 * (x + 1)) : ℝ) / (counting A (x + 1) : ℝ) :=
              div_le_div_of_nonneg_right hA2_mono (le_of_lt hA1pos)
      have hdiff : u x - (counting A (2 * x) : ℝ) / ((counting A x : ℝ) + 1) =
          u x / ((counting A x : ℝ) + 1) := by
        simp only [u]
        field_simp
        ring
      have h2 : u x / ((counting A x : ℝ) + 1) ≤ 3 / (counting A x : ℝ) := by
        calc u x / ((counting A x : ℝ) + 1)
            ≤ 3 / ((counting A x : ℝ) + 1) :=
              div_le_div_of_nonneg_right hu3 (by positivity)
          _ ≤ 3 / (counting A x : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) hAxR (by linarith)
      linarith
    exact abs_le.2 ⟨hlower, hupper⟩
  have htrap : ∀ᶠ x : ℕ in atTop,
      (u x < 5 / 4 ∨ 7 / 5 < u x) ∧
      |u (x + 1) - u x| < 1 / 10 ∧
      7 / 4 < u x * v x ∧
      1 ≤ u x ∧ 1 ≤ v x := by
    filter_upwards [hu_ge, hv_ge,
      hprod.eventually_const_lt (by norm_num : (7 / 4 : ℝ) < 2),
      huv_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16),
      hstep.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 10)] with
        x hux hvx hgt hlt hst
    refine ⟨?_, hst, hgt, hux, hvx⟩
    by_cases h1 : u x < 5 / 4
    · exact Or.inl h1
    · right
      have hv_lt : v x < 5 / 4 := by
        by_contra h2
        push Not at h1 h2
        nlinarith
      nlinarith
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 htrap
  rcases (hX₁ X₁ le_rfl).1 with hbase | hbase
  · left
    have hall : ∀ x ≥ X₁, u x < 5 / 4 := by
      intro x hx
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
      induction k with
      | zero => simpa using hbase
      | succ k ih =>
        have hk := hX₁ (X₁ + k) (by omega)
        have hk1 := hX₁ (X₁ + k + 1) (by omega)
        have hstep_k : u (X₁ + k + 1) - u (X₁ + k) < 1 / 10 := (abs_lt.1 hk.2.1).2
        have hprev : u (X₁ + k) < 5 / 4 := ih (by omega)
        rcases hk1.1 with hlt | hgt
        · exact hlt
        · linarith
    have hu1 : Tendsto u atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℕ => u x - 1) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (huv_zero.const_mul (5 / 2 : ℝ) |>.trans (by simp))
        · filter_upwards [hu_ge] with x hux; linarith
        · rw [Filter.eventually_atTop]
          refine ⟨X₁, fun x hx => ?_⟩
          have hxprop := hX₁ x hx
          have hux_lt : u x < 5 / 4 := hall x hx
          have hvx_gt : 7 / 5 < v x := by nlinarith [hxprop.2.2.1, hxprop.2.2.2.1]
          nlinarith [hxprop.2.2.2.1]
      simpa using h0.add_const (1 : ℝ)
    have hv2 : Tendsto v atTop (𝓝 2) := by
      have hlim : Tendsto (fun x : ℕ => (u x * v x) / u x) atTop (𝓝 (2 / 1)) :=
        hprod.div hu1 one_ne_zero
      rw [div_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [hu_ge] with x hux
      have hux0 : u x ≠ 0 := by linarith
      field_simp
    exact ⟨hu1, hv2⟩
  · right
    have hall : ∀ x ≥ X₁, 7 / 5 < u x := by
      intro x hx
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
      induction k with
      | zero => simpa using hbase
      | succ k ih =>
        have hk := hX₁ (X₁ + k) (by omega)
        have hk1 := hX₁ (X₁ + k + 1) (by omega)
        have hstep_k : -(1 / 10 : ℝ) < u (X₁ + k + 1) - u (X₁ + k) := (abs_lt.1 hk.2.1).1
        have hprev : 7 / 5 < u (X₁ + k) := ih (by omega)
        rcases hk1.1 with hlt | hgt
        · linarith
        · exact hgt
    have hv1 : Tendsto v atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℕ => v x - 1) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (huv_zero.const_mul (5 / 2 : ℝ) |>.trans (by simp))
        · filter_upwards [hv_ge] with x hvx; linarith
        · rw [Filter.eventually_atTop]
          refine ⟨X₁, fun x hx => ?_⟩
          have hxprop := hX₁ x hx
          have hux_gt : 7 / 5 < u x := hall x hx
          nlinarith [hxprop.2.2.2.2]
      simpa using h0.add_const (1 : ℝ)
    have hu2 : Tendsto u atTop (𝓝 2) := by
      have hlim : Tendsto (fun x : ℕ => (u x * v x) / v x) atTop (𝓝 (2 / 1)) :=
        hprod.div hv1 one_ne_zero
      rw [div_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [hv_ge] with x hvx
      have hvx0 : v x ≠ 0 := by linarith
      field_simp
    exact ⟨hv1, hu2⟩

/-!
## Part 2: Ruzsa's Lower Bound (2017, Theorem 1.2) and Consequences
-/

private lemma counting_pow_two_mul_ratio {A : Set ℕ} (hA : A.Infinite) (hA₀ : 0 ∉ A)
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1)) :
    ∀ m : ℕ, Tendsto (fun x : ℕ => (counting A (2 ^ m * x) : ℝ) / (counting A x : ℝ))
      atTop (𝓝 1) := by
  intro m
  induction m with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [counting_pos_eventually hA hA₀] with x hx
    have hxR : (counting A x : ℝ) ≠ 0 := by positivity
    simp [div_self hxR]
  | succ m ih =>
    have hmul_top : Tendsto (fun x : ℕ => 2 ^ m * x) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun x hx => by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        nlinarith⟩
    have hstep := hsmall.comp hmul_top
    have hprod := hstep.mul ih
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [counting_pos_eventually hA hA₀] with x hx
    have hpos : (counting A (2 ^ m * x) : ℝ) ≠ 0 := by
      have h1 : counting A x ≤ counting A (2 ^ m * x) :=
        counting_mono (by
          have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          nlinarith)
      have : 0 < counting A (2 ^ m * x) := by omega
      positivity
    have heq : 2 ^ (m + 1) * x = 2 * (2 ^ m * x) := by ring
    simp only [Function.comp_apply, heq]
    field_simp

private lemma counting_div_pow_two_sub_le {A : Set ℕ} (hA : A.Infinite) (hA₀ : 0 ∉ A)
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1))
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y : ℕ in atTop,
      (counting A y : ℝ) - (counting A (y / 2 ^ m) : ℝ) ≤ δ * (counting A y : ℝ) := by
  have hdiv_top : Tendsto (fun y : ℕ => y / 2 ^ m) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * 2 ^ m, fun y hy => ?_⟩
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity))).2 hy
  have hratio := (counting_pow_two_mul_ratio hA hA₀ hsmall (m + 1)).comp hdiv_top
  filter_upwards [hratio.eventually_lt_const (by linarith : (1 : ℝ) < 1 + δ),
    hdiv_top.eventually (counting_pos_eventually hA hA₀),
    Filter.eventually_ge_atTop (2 ^ m)] with y hlt hpos hy
  have hq_ge : 1 ≤ y / 2 ^ m :=
    (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity))).2 (by simpa using hy)
  have hy_le : y ≤ 2 ^ (m + 1) * (y / 2 ^ m) := by
    have hrem : y < 2 ^ m * (y / 2 ^ m) + 2 ^ m := by
      have hmod := Nat.mod_lt y (Nat.pos_of_ne_zero (by positivity : 2 ^ m ≠ 0))
      have hdm := Nat.div_add_mod y (2 ^ m)
      omega
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hpow]
    nlinarith
  have hmono1 : (counting A y : ℝ) ≤ (counting A (2 ^ (m + 1) * (y / 2 ^ m)) : ℝ) := by
    exact_mod_cast counting_mono (A := A) hy_le
  have hmono2 : (counting A (y / 2 ^ m) : ℝ) ≤ (counting A y : ℝ) := by
    exact_mod_cast counting_mono (A := A) (Nat.div_le_self y (2 ^ m))
  have hqpos : (0 : ℝ) < (counting A (y / 2 ^ m) : ℝ) := by exact_mod_cast hpos
  have hlt' : (counting A (2 ^ (m + 1) * (y / 2 ^ m)) : ℝ) <
      (1 + δ) * (counting A (y / 2 ^ m) : ℝ) :=
    (div_lt_iff₀ hqpos).1 hlt
  nlinarith

private lemma counting_pow_div_tendsto_zero {A : Set ℕ} (hA : A.Infinite) (hA₀ : 0 ∉ A)
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1))
    (K : ℕ) :
    Tendsto (fun y : ℕ => (counting A y : ℝ) ^ K / (y : ℝ)) atTop (𝓝 0) := by
  by_cases hK : K = 0
  · subst hK
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  · have hcont : ContinuousAt (fun t : ℝ => t ^ K) 1 := (continuous_pow K).continuousAt
    have hnhds : ∀ᶠ t : ℝ in 𝓝 1, t ^ K < 3 / 2 :=
      hcont.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) ^ K < 3 / 2))
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨η, hηpos, hη⟩ := hnhds
    set t : ℝ := 1 + η / 2
    have ht_gt : 1 < t := by dsimp only [t]; linarith
    have ht_pow : t ^ K < 3 / 2 := by
      apply hη
      rw [Real.dist_eq]
      simp only [t, add_sub_cancel_left]
      rw [abs_of_pos (by linarith)]
      linarith
    have hboth : ∀ᶠ y : ℕ in atTop,
        (counting A (2 * y) : ℝ) / (counting A y : ℝ) < t ∧ 0 < counting A y :=
      (hsmall.eventually_lt_const ht_gt).and (counting_pos_eventually hA hA₀)
    obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1 hboth
    set Y : ℕ := max Y₀ 1
    have hY_pos : 1 ≤ Y := le_max_right Y₀ 1
    have hstep : ∀ y ≥ Y, (counting A (2 * y) : ℝ) ≤ t * (counting A y : ℝ) := by
      intro y hy
      obtain ⟨h1, h2⟩ := hY₀ y (le_trans (le_max_left Y₀ 1) hy)
      have hpos : (0 : ℝ) < (counting A y : ℝ) := by exact_mod_cast h2
      exact le_of_lt ((div_lt_iff₀ hpos).1 h1)
    have hpow_step : ∀ j : ℕ, (counting A (2 ^ j * Y) : ℝ) ≤ t ^ j * (counting A Y : ℝ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : 2 ^ (j + 1) * Y = 2 * (2 ^ j * Y) := by ring
        rw [h1]
        have hge : Y ≤ 2 ^ j * Y := by
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          nlinarith
        calc (counting A (2 * (2 ^ j * Y)) : ℝ)
            ≤ t * (counting A (2 ^ j * Y) : ℝ) := hstep _ hge
          _ ≤ t * (t ^ j * (counting A Y : ℝ)) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = t ^ (j + 1) * (counting A Y : ℝ) := by ring
    set C : ℝ := (3 / 2 : ℝ) * (counting A Y : ℝ) ^ K
    have hlog_top : Tendsto (fun y : ℕ => Nat.log 2 (y / Y)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨2 ^ b * Y, fun y hy => ?_⟩
      have hdiv : 2 ^ b ≤ y / Y := (Nat.le_div_iff_mul_le (by omega)).2 hy
      exact Nat.le_log_of_pow_le (by norm_num) hdiv
    have hgeom : Tendsto (fun y : ℕ => C * (3 / 4 : ℝ) ^ (Nat.log 2 (y / Y))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => (3 / 4 : ℝ) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h1.comp hlog_top).const_mul C
    refine squeeze_zero' ?_ ?_ hgeom
    · exact Eventually.of_forall fun y => by positivity
    · rw [Filter.eventually_atTop]
      refine ⟨Y, fun y hy => ?_⟩
      set j := Nat.log 2 (y / Y)
      have hq_pos : 0 < y / Y := Nat.div_pos hy (by omega)
      have hj1 : 2 ^ j ≤ y / Y := Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
      have hj2 : y / Y < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (y / Y)
      have hy_lo : 2 ^ j * Y ≤ y := (Nat.le_div_iff_mul_le (by omega)).1 hj1
      have hy_hi : y ≤ 2 ^ (j + 1) * Y := by
        have hdm := Nat.div_add_mod y Y
        have hmod := Nat.mod_lt y (by omega : 0 < Y)
        nlinarith
      have hA_le : (counting A y : ℝ) ≤ t ^ (j + 1) * (counting A Y : ℝ) := by
        calc (counting A y : ℝ)
            ≤ (counting A (2 ^ (j + 1) * Y) : ℝ) := by exact_mod_cast counting_mono (A := A) hy_hi
          _ ≤ t ^ (j + 1) * (counting A Y : ℝ) := hpow_step (j + 1)
      have hAK : (counting A y : ℝ) ^ K ≤ (3 / 2 : ℝ) ^ (j + 1) * (counting A Y : ℝ) ^ K := by
        calc (counting A y : ℝ) ^ K
            ≤ (t ^ (j + 1) * (counting A Y : ℝ)) ^ K :=
              pow_le_pow_left₀ (by positivity) hA_le K
          _ = (t ^ K) ^ (j + 1) * (counting A Y : ℝ) ^ K := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) K]
          _ ≤ (3 / 2 : ℝ) ^ (j + 1) * (counting A Y : ℝ) ^ K := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact pow_le_pow_left₀ (by positivity) (le_of_lt ht_pow) (j + 1)
      have hy_ge_pow : (2 : ℝ) ^ j ≤ (y : ℝ) := by
        have : 2 ^ j ≤ y := by nlinarith
        exact_mod_cast this
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
      calc (counting A y : ℝ) ^ K / (y : ℝ)
          ≤ ((3 / 2 : ℝ) ^ (j + 1) * (counting A Y : ℝ) ^ K) / (y : ℝ) :=
            div_le_div_of_nonneg_right hAK (le_of_lt hy_pos)
        _ ≤ ((3 / 2 : ℝ) ^ (j + 1) * (counting A Y : ℝ) ^ K) / (2 : ℝ) ^ j :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hy_ge_pow
        _ = C * (3 / 4 : ℝ) ^ j := by
            have h34 : (3 / 2 : ℝ) ^ j / (2 : ℝ) ^ j = (3 / 4 : ℝ) ^ j := by
              rw [← div_pow]
              norm_num
            simp only [C, pow_succ]
            rw [show (3 / 2 : ℝ) ^ j * (3 / 2) * (counting A Y : ℝ) ^ K / (2 : ℝ) ^ j =
                (3 / 2) * (counting A Y : ℝ) ^ K * ((3 / 2 : ℝ) ^ j / (2 : ℝ) ^ j) by ring, h34]

/--
Ruzsa [Ru17, Theorem 1.2] proves that, if $a^*(x)=\max A \cap [1,x]$, $A$ and $B$ satisfy the
conditions in the problem, and $A$ is the sparser set with $A(2x)/A(x) \to 1$ (which holds after
possibly swapping the roles of $A$ and $B$ by Narkiewicz's theorem), then
$$A(x)B(x)-x > (1-o(1))\frac{a^*(x)}{A(x)}.$$
-/
theorem erdos_785.variants.ruzsa_lower_bound (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B)
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1)) :
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
      (1 - ε) * (aStar A x : ℝ) / (counting A x : ℝ)
        < (counting A x * counting B x : ℝ) - (x : ℝ) := by
  intro ε hε
  have _ := hB
  obtain ⟨N₀, hcov⟩ := Filter.eventually_atTop.1 h.1
  set δ : ℝ := min (ε / 6) (1 / 8)
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : 6 * δ ≤ ε := by
    have : δ ≤ ε / 6 := min_le_left _ _
    linarith
  have hδ_le_eigth : δ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / δ ≤ (2 ^ m : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    refine ⟨m, le_trans (le_of_lt hm) ?_⟩
    exact_mod_cast le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
  have h2m_inv : (1 : ℝ) / (2 ^ m : ℝ) ≤ δ := by
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    rw [div_le_iff₀ h2m_pos]
    have h1 := (div_le_iff₀ hδpos).1 hm
    linarith
  have haStar_top : Tendsto (aStar A) atTop atTop := aStar_tendsto_atTop hA hA₀
  have hdiv_sub := haStar_top.eventually (counting_div_pow_two_sub_le hA hA₀ hsmall m hδpos)
  have hsq_zero : Tendsto (fun x : ℕ => (counting A (aStar A x) : ℝ) ^ 2 / (aStar A x : ℝ))
      atTop (𝓝 0) :=
    (counting_pow_div_tendsto_zero hA hA₀ hsmall 2).comp haStar_top
  have hN0_small : ∀ᶠ x : ℕ in atTop,
      (N₀ : ℝ) < δ * ((aStar A x : ℝ) / (counting A x : ℝ)) := by
    have hratio_top : Tendsto (fun x : ℕ => (aStar A x : ℝ) / (counting A x : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun x : ℕ => (counting A x : ℝ) / (aStar A x : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hsq_zero
        filter_upwards [aStar_eventually_spec hA hA₀, counting_pos_eventually hA hA₀] with
            x ⟨_, _, hcnt⟩ hAx
        rw [hcnt]
        have h1 : (1 : ℝ) ≤ (counting A x : ℝ) := by exact_mod_cast hAx
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      rw [Filter.tendsto_atTop_atTop]
      intro M
      set R : ℝ := max M 1
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have hinv : ∀ᶠ x : ℕ in atTop, (counting A x : ℝ) / (aStar A x : ℝ) < 1 / R :=
        h1.eventually_lt_const (by positivity)
      obtain ⟨X, hX⟩ := Filter.eventually_atTop.1
        (hinv.and ((aStar_eventually_spec hA hA₀).and (counting_pos_eventually hA hA₀)))
      refine ⟨X, fun x hx => ?_⟩
      obtain ⟨hlt, ⟨hmem, _, _⟩, hAx⟩ := hX x hx
      have ha_pos : (0 : ℝ) < (aStar A x : ℝ) := by
        have : 1 ≤ aStar A x := hmem.2.1
        positivity
      have hAxR : (0 : ℝ) < (counting A x : ℝ) := by exact_mod_cast hAx
      have hRle : R ≤ (aStar A x : ℝ) / (counting A x : ℝ) := by
        rw [le_div_iff₀ hAxR]
        have hlt' := (div_lt_iff₀ ha_pos).1 hlt
        rw [one_div_mul_eq_div] at hlt'
        have h2 := (lt_div_iff₀ hRpos).1 hlt'
        linarith
      exact le_trans (le_max_left M 1) hRle
    exact (hratio_top.const_mul_atTop hδpos).eventually_gt_atTop (N₀ : ℝ)
  filter_upwards [aStar_eventually_spec hA hA₀, counting_pos_eventually hA hA₀, hdiv_sub,
    hN0_small, haStar_top.eventually_ge_atTop (2 ^ m * (N₀ + 2)),
    Filter.eventually_ge_atTop N₀] with x ⟨hmem, hle_a, hcnt⟩ hAx hsub hN0 ha_big hxN0
  set astar := aStar A x
  set k := counting A x
  set s := astar / 2 ^ m
  have ha_ge1 : 1 ≤ astar := hmem.2.1
  have ha_lex : astar ≤ x := hmem.2.2
  have hs_ge : N₀ + 2 ≤ s :=
    (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity))).2 (by simpa [mul_comm] using ha_big)
  have hs_le_a : s ≤ astar := Nat.div_le_self astar (2 ^ m)
  have h2m_ge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hs_real : (s : ℝ) ≤ δ * (astar : ℝ) := by
    have h1 : (s : ℝ) * (2 ^ m : ℝ) ≤ (astar : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self astar (2 ^ m)
    have h2 : (s : ℝ) ≤ (astar : ℝ) * ((1 : ℝ) / (2 ^ m : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      exact h1
    nlinarith
  -- Step 1: Bound A (wasted pairs (astar, b) with b ∈ (x - astar, x])
  set W : Set (ℕ × ℕ) := {astar} ×ˢ (B ∩ Set.Icc (x - astar + 1) x)
  have hWsub : W ⊆ (A ∩ Set.Icc 1 x) ×ˢ (B ∩ Set.Icc 1 x) := by
    rintro ⟨a, b⟩ ⟨ha, hbB, hb1, hb2⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨hmem, ⟨hbB, by omega, hb2⟩⟩
  have hWgt : ∀ p ∈ W, x < p.1 + p.2 := by
    rintro ⟨a, b⟩ ⟨ha, _, hb1, _⟩
    rw [Set.mem_singleton_iff] at ha
    dsimp only
    omega
  have hboundA_nat := sum_pairs_disjoint_bound hA₀ hB₀ hcov hxN0 hWsub hWgt
  have hWcard : W.ncard = counting B x - counting B (x - astar) := by
    rw [Set.ncard_prod, Set.ncard_singleton, one_mul,
      ncard_inter_Icc_sub (by omega : x - astar ≤ x)]
  rw [hWcard] at hboundA_nat
  have hB_le1 : counting B (x - astar) ≤ counting B x := counting_mono (by omega)
  have hboundA : (counting B x : ℝ) - (counting B (x - astar) : ℝ) ≤
      ((k : ℝ) * (counting B x : ℝ) - (x : ℝ)) + (N₀ : ℝ) := by
    have hcast : ((x + 1 - N₀ + (counting B x - counting B (x - astar)) : ℕ) : ℝ) ≤
        ((k * counting B x : ℕ) : ℝ) := by exact_mod_cast hboundA_nat
    push_cast [Nat.cast_sub (by omega : N₀ ≤ x + 1), Nat.cast_sub hB_le1] at hcast
    linarith
  -- Step 2: Bound B (lower bound on k * B(x - 2 * astar))
  set z := x - 2 * astar
  have hB_le2 : counting B z ≤ counting B x := counting_mono (by omega)
  have hboundB : (k : ℝ) * ((counting B x : ℝ) - (counting B z : ℝ)) ≤
      ((k : ℝ) * (counting B x : ℝ) - (x : ℝ)) + 2 * (astar : ℝ) + (N₀ : ℝ) := by
    have hz_bound : (x : ℝ) - 2 * (astar : ℝ) - (N₀ : ℝ) ≤ (k : ℝ) * (counting B z : ℝ) := by
      by_cases hxz : 2 * astar + N₀ ≤ x
      · have hNz : N₀ ≤ z := by omega
        have hcm := counting_mul_ge hA₀ hB₀ hcov hNz
        have hAz_le : counting A z ≤ k := counting_mono (by omega)
        have hcm2 : z + 1 - N₀ ≤ k * counting B z :=
          le_trans hcm (Nat.mul_le_mul_right _ hAz_le)
        have hcast : ((z + 1 - N₀ : ℕ) : ℝ) ≤ ((k * counting B z : ℕ) : ℝ) := by
          exact_mod_cast hcm2
        have hz_cast : (z : ℝ) = (x : ℝ) - 2 * (astar : ℝ) := by
          simp only [z, Nat.cast_sub (by omega : 2 * astar ≤ x), Nat.cast_mul, Nat.cast_ofNat]
        push_cast [Nat.cast_sub (by omega : N₀ ≤ z + 1)] at hcast
        linarith
      · have : (x : ℝ) - 2 * (astar : ℝ) - (N₀ : ℝ) ≤ 0 := by
          have : x ≤ 2 * astar + N₀ := by omega
          have : (x : ℝ) ≤ 2 * (astar : ℝ) + (N₀ : ℝ) := by exact_mod_cast this
          linarith
        have : (0 : ℝ) ≤ (k : ℝ) * (counting B z : ℝ) := by positivity
        linarith
    linarith
  -- Step 3: Covering of I = [x - (astar - s) + 1, x]
  set I : Set ℕ := Set.Icc (x - (astar - s) + 1) x
  set P1 : Set (ℕ × ℕ) := (A ∩ Set.Icc 1 s) ×ˢ (B ∩ Set.Icc (x - astar + 1) x)
  set P2 : Set (ℕ × ℕ) := (A ∩ Set.Icc (s + 1) x) ×ˢ (B ∩ Set.Icc (z + 1) x)
  have hP1fin : P1.Finite := (finite_inter_Icc A 1 s).prod (finite_inter_Icc B (x - astar + 1) x)
  have hP2fin : P2.Finite := (finite_inter_Icc A (s + 1) x).prod (finite_inter_Icc B (z + 1) x)
  have hIcov : I ⊆ ((fun p : ℕ × ℕ => p.1 + p.2) '' P1) ∪
      ((fun p : ℕ × ℕ => p.1 + p.2) '' P2) := by
    intro n hn
    have hn_lo : x - (astar - s) + 1 ≤ n := hn.1
    have hn_hi : n ≤ x := hn.2
    have hn_ge_N0 : N₀ ≤ n := by omega
    obtain ⟨a, haA, b, hbB, hab⟩ := hcov n hn_ge_N0
    change a + b = n at hab
    have ha0 : a ≠ 0 := fun h0 => hA₀ (h0 ▸ haA)
    have hb0 : b ≠ 0 := fun h0 => hB₀ (h0 ▸ hbB)
    have ha_mem : a ∈ A ∩ Set.Icc 1 x := ⟨haA, by omega, by omega⟩
    have ha_le_astar : a ≤ astar := hle_a a ha_mem
    by_cases has : a ≤ s
    · left
      refine ⟨(a, b), ⟨⟨haA, by omega, has⟩, ⟨hbB, by omega, by omega⟩⟩, hab⟩
    · right
      refine ⟨(a, b), ⟨⟨haA, by omega, by omega⟩, ⟨hbB, by omega, by omega⟩⟩, hab⟩
  have hIcard : I.ncard = astar - s := by
    rw [ncard_Icc_nat]
    omega
  have hcov_nat : astar - s ≤
      counting A s * (counting B x - counting B (x - astar)) +
      (k - counting A s) * (counting B x - counting B z) := by
    calc astar - s = I.ncard := hIcard.symm
      _ ≤ (((fun p : ℕ × ℕ => p.1 + p.2) '' P1) ∪
            ((fun p : ℕ × ℕ => p.1 + p.2) '' P2)).ncard :=
          Set.ncard_le_ncard hIcov ((hP1fin.image _).union (hP2fin.image _))
      _ ≤ ((fun p : ℕ × ℕ => p.1 + p.2) '' P1).ncard +
            ((fun p : ℕ × ℕ => p.1 + p.2) '' P2).ncard :=
          Set.ncard_union_le _ _
      _ ≤ P1.ncard + P2.ncard :=
          Nat.add_le_add (Set.ncard_image_le hP1fin) (Set.ncard_image_le hP2fin)
      _ = counting A s * (counting B x - counting B (x - astar)) +
            (k - counting A s) * (counting B x - counting B z) := by
          rw [Set.ncard_prod, Set.ncard_prod,
            ncard_inter_Icc_sub (by omega : x - astar ≤ x),
            ncard_inter_Icc_sub (by omega : s ≤ x),
            ncard_inter_Icc_sub (by omega : z ≤ x)]
          rfl
  -- Step 4: Combine in ℝ
  have hAs_le_k : counting A s ≤ k := counting_mono (by omega)
  have hcov_real : (astar : ℝ) - (s : ℝ) ≤
      (k : ℝ) * ((counting B x : ℝ) - (counting B (x - astar) : ℝ)) +
      ((k : ℝ) - (counting A s : ℝ)) * ((counting B x : ℝ) - (counting B z : ℝ)) := by
    have h1 : astar - s ≤ k * (counting B x - counting B (x - astar)) +
        (k - counting A s) * (counting B x - counting B z) :=
      le_trans hcov_nat (Nat.add_le_add_right (Nat.mul_le_mul_right _ hAs_le_k) _)
    have hcast : ((astar - s : ℕ) : ℝ) ≤
        ((k * (counting B x - counting B (x - astar)) +
          (k - counting A s) * (counting B x - counting B z) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub hs_le_a, Nat.cast_sub hB_le1, Nat.cast_sub hAs_le_k,
      Nat.cast_sub hB_le2] at hcast
    linarith
  have hsub' : (k : ℝ) - (counting A s : ℝ) ≤ δ * (k : ℝ) := by
    simpa [astar, k, s, hcnt] using hsub
  set D : ℝ := (k : ℝ) * (counting B x : ℝ) - (x : ℝ)
  have hBdiff2_nn : (0 : ℝ) ≤ (counting B x : ℝ) - (counting B z : ℝ) := by
    have : (counting B z : ℝ) ≤ (counting B x : ℝ) := by exact_mod_cast hB_le2
    linarith
  have hcomb : (1 - δ) * (astar : ℝ) ≤
      (k : ℝ) * (D + (N₀ : ℝ)) + δ * (D + 2 * (astar : ℝ) + (N₀ : ℝ)) := by
    have hterm1 : (k : ℝ) * ((counting B x : ℝ) - (counting B (x - astar) : ℝ)) ≤
        (k : ℝ) * (D + (N₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hboundA (by positivity)
    have hterm2 : ((k : ℝ) - (counting A s : ℝ)) * ((counting B x : ℝ) - (counting B z : ℝ)) ≤
        δ * ((k : ℝ) * ((counting B x : ℝ) - (counting B z : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hsub' hBdiff2_nn
      linarith
    have hterm3 : δ * ((k : ℝ) * ((counting B x : ℝ) - (counting B z : ℝ))) ≤
        δ * (D + 2 * (astar : ℝ) + (N₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hboundB (le_of_lt hδpos)
    linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hAx
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkδ_pos : (0 : ℝ) < (k : ℝ) + δ := by linarith
  have hD_ge1 : (1 - 3 * δ) * (astar : ℝ) / ((k : ℝ) + δ) - (N₀ : ℝ) ≤ D := by
    have h1 : (1 - 3 * δ) * (astar : ℝ) - ((k : ℝ) + δ) * (N₀ : ℝ) ≤ ((k : ℝ) + δ) * D := by
      linarith
    have h2 : ((1 - 3 * δ) * (astar : ℝ) - ((k : ℝ) + δ) * (N₀ : ℝ)) / ((k : ℝ) + δ) ≤ D :=
      (div_le_iff₀ hkδ_pos).2 (by linarith)
    have h3 : ((1 - 3 * δ) * (astar : ℝ) - ((k : ℝ) + δ) * (N₀ : ℝ)) / ((k : ℝ) + δ) =
        (1 - 3 * δ) * (astar : ℝ) / ((k : ℝ) + δ) - (N₀ : ℝ) := by
      field_simp
    linarith
  have hfrac : (1 - 4 * δ) * ((astar : ℝ) / (k : ℝ)) ≤
      (1 - 3 * δ) * (astar : ℝ) / ((k : ℝ) + δ) := by
    have hnum : (1 - 4 * δ) * ((k : ℝ) + δ) ≤ (1 - 3 * δ) * (k : ℝ) := by
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hkδ_pos, div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    nlinarith [show (0 : ℝ) ≤ (astar : ℝ) by positivity]
  have ha_posR : (0 : ℝ) < (astar : ℝ) := by positivity
  have hfinal : (1 - ε) * (astar : ℝ) / (k : ℝ) < D := by
    have hpos_term : (0 : ℝ) < (astar : ℝ) / (k : ℝ) := div_pos ha_posR hk_pos
    have h1 : (1 - ε) * ((astar : ℝ) / (k : ℝ)) < (1 - 5 * δ) * ((astar : ℝ) / (k : ℝ)) := by
      nlinarith
    have h2 : (1 - ε) * (astar : ℝ) / (k : ℝ) = (1 - ε) * ((astar : ℝ) / (k : ℝ)) := by ring
    linarith
  exact hfinal

/-!
## Part 3: Chen–Fang (2015), Sárközy–Szemerédi (1994), and Erdős Problem 785
-/

private lemma chen_fang_of_small {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B)
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1))
    {M : ℝ} (hM : 1 < M) :
    ∀ᶠ x : ℕ in atTop,
      (min (counting A x) (counting B x) : ℝ) ^ M ≤
        (counting A x * counting B x : ℝ) - (x : ℝ) := by
  set K : ℕ := Nat.ceil M + 2
  have hM1_le_K : M + 1 ≤ (K : ℝ) := by
    have : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hKcast : (K : ℝ) = (Nat.ceil M : ℝ) + 2 := by
      simp [K]
    linarith
  have haStar_top : Tendsto (aStar A) atTop atTop := aStar_tendsto_atTop hA hA₀
  have hK_zero : Tendsto (fun x : ℕ => (counting A (aStar A x) : ℝ) ^ K / (aStar A x : ℝ))
      atTop (𝓝 0) :=
    (counting_pow_div_tendsto_zero hA hA₀ hsmall K).comp haStar_top
  have hruzsa := erdos_785.variants.ruzsa_lower_bound A B hA hB hA₀ hB₀ h hsmall (1 / 2)
    (by norm_num)
  filter_upwards [hruzsa, hK_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    aStar_eventually_spec hA hA₀, counting_pos_eventually hA hA₀] with
      x hruz hKlt ⟨hmem, _, hcnt⟩ hAx
  have ha_pos : (0 : ℝ) < (aStar A x : ℝ) := by
    have : 1 ≤ aStar A x := hmem.2.1
    positivity
  have hAxR : (1 : ℝ) ≤ (counting A x : ℝ) := by exact_mod_cast hAx
  have hAx_pos : (0 : ℝ) < (counting A x : ℝ) := by linarith
  have hAK_lt : 2 * (counting A x : ℝ) ^ K < (aStar A x : ℝ) := by
    rw [hcnt] at hKlt
    have h1 := (div_lt_iff₀ ha_pos).1 hKlt
    linarith
  have hrpow_le : (counting A x : ℝ) ^ (M + 1) ≤ (counting A x : ℝ) ^ K := by
    rw [← Real.rpow_natCast (counting A x : ℝ) K]
    exact Real.rpow_le_rpow_of_exponent_le hAxR hM1_le_K
  have hM_le : (counting A x : ℝ) ^ M ≤
      (1 - 1 / 2 : ℝ) * (aStar A x : ℝ) / (counting A x : ℝ) := by
    rw [le_div_iff₀ hAx_pos]
    have hadd : (counting A x : ℝ) ^ M * (counting A x : ℝ) = (counting A x : ℝ) ^ (M + 1) := by
      rw [Real.rpow_add hAx_pos, Real.rpow_one]
    linarith
  have hmin_le : (min (counting A x) (counting B x) : ℝ) ^ M ≤ (counting A x : ℝ) ^ M := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    exact_mod_cast Nat.min_le_left (counting A x) (counting B x)
  linarith

/--
Chen and Fang [ChFa15, Theorem 0.2] proved that for any $M > 1$,
$$A(x)B(x) - x \ge \min(A(x), B(x))^M$$
for all sufficiently large $x$.
-/
theorem erdos_785.variants.chen_fang (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) (M : ℝ) (hM : 1 < M) :
    ∀ᶠ x : ℕ in atTop,
      (min (counting A x) (counting B x) : ℝ) ^ M ≤
        (counting A x * counting B x : ℝ) - (x : ℝ) := by
  rcases erdos_785.variants.narkiewicz A B hA hB hA₀ hB₀ h with ⟨hAsmall, _⟩ | ⟨hBsmall, _⟩
  · exact chen_fang_of_small hA hB hA₀ hB₀ h hAsmall hM
  · have hsym := chen_fang_of_small hB hA hB₀ hA₀ (isExactAdditiveComplement_symm h) hBsmall hM
    filter_upwards [hsym] with x hx
    rw [min_comm, mul_comm (counting B x : ℝ) (counting A x : ℝ)] at hx
    exact hx

/--
Sárközy and Szemerédi [SaSz94, pp. 244–245] stated that the global estimate
$A(x)B(x) - x = o(\min(A(x), B(x)))$ is impossible. The stronger eventual bound stated here,
$$A(x)B(x) - x \ge c \min(A(x), B(x))$$
for some $c > 0$ and all sufficiently large $x$, follows as a later consequence of Chen and Fang
[ChFa15, Theorem 0.2] (for instance, taking $M = 2$).
-/
theorem erdos_785.variants.sarkozy_szemeredi (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) :
    ∃ c > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
      c * (min (counting A x) (counting B x) : ℝ) ≤
        (counting A x * counting B x : ℝ) - (x : ℝ) := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hcf := erdos_785.variants.chen_fang A B hA hB hA₀ hB₀ h 2 (by norm_num)
  filter_upwards [hcf, counting_pos_eventually hA hA₀, counting_pos_eventually hB hB₀] with
      x hcfx hAx hBx
  have hm_ge1 : (1 : ℝ) ≤ (min (counting A x) (counting B x) : ℝ) := by
    have : 1 ≤ min (counting A x) (counting B x) := le_min hAx hBx
    exact_mod_cast this
  have hsq : (min (counting A x) (counting B x) : ℝ) ^ (2 : ℝ) =
      (min (counting A x) (counting B x) : ℝ) * (min (counting A x) (counting B x) : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  rw [hsq] at hcfx
  nlinarith

/--
Let $A,B\subseteq \mathbb{N}$ be infinite sets of positive integers such that $A+B$ contains all
large integers. Let $A(x)=\lvert A\cap [1,x]\rvert$ and similarly for $B(x)$. If
$A(x)B(x)\sim x$ then $A(x)B(x)-x\to \infty$ as $x\to \infty$.
-/
theorem erdos_785 :
    ∀ A B : Set ℕ, A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B → IsExactAdditiveComplement A B →
      Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) atTop atTop := by
  intro A B hA hB hA₀ hB₀ h
  obtain ⟨c, hc, hss⟩ := erdos_785.variants.sarkozy_szemeredi A B hA hB hA₀ hB₀ h
  have hmin_top : Tendsto (fun x : ℕ => (min (counting A x) (counting B x) : ℝ)) atTop atTop := by
    have hnat : Tendsto (fun x : ℕ => min (counting A x) (counting B x)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      obtain ⟨X, hX⟩ := Filter.eventually_atTop.1
        (((counting_tendsto_atTop hA hA₀).eventually_ge_atTop M).and
          ((counting_tendsto_atTop hB hB₀).eventually_ge_atTop M))
      exact ⟨X, fun x hx => le_min (hX x hx).1 (hX x hx).2⟩
    have hcomp : Tendsto (fun x : ℕ => ((min (counting A x) (counting B x) : ℕ) : ℝ))
        atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hnat
    simpa only [Nat.cast_min] using hcomp
  exact tendsto_atTop_mono' atTop hss (hmin_top.const_mul_atTop hc)

/-!
## Part 4: Ruzsa's Upper Bound (2017, Theorem 1.1)

Given any `w : ℕ → ℝ` with `w x → ∞`, extract `W : ℕ → ℕ` such that `∀ C x, W C ≤ x → (C : ℝ) < w x`.
We build an exact additive complement `(ruzsaA W, ruzsaB W)` combining:
- A super-lacunary sequence `rP W j` with `rP W (j + 1) = rQ W j * rP W j`, `2 ^ (j + 2) ∣ rQ W j`,
  `(j + 4) ^ 6 ≤ rQ W j`, and `rQ W j` large enough to exceed `W (...)`.
- Elements `rE W n = rP W n + r_n` (`r_n < 2 * n`) chosen recursively so that for every `m`,
  `{rE W 0, ..., rE W (2 ^ m - 1)}` is a complete residue system modulo `2 ^ m`.
- On power-of-2 stages `k = 2 ^ m` (`m ≥ 4`), `ruzsaB W` takes exact multiples of `k` (plus a short
  transition patch), yielding `A(X_m) * B(X_m) - X_m ≤ E_m < w X_m` at `X_m = rP W (2 ^ m) - 1`.
- On non-power-of-2 stages `k ≥ 16`, `ruzsaB W` uses Danzer's modular digit hash `rG W k b = 0`
  together with tiny borrow-avoidance patches of density `O(1 / k ^ 2)`.
-/

private def rP (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
      2 ^ (j + 2) *
        ((j + 4) ^ 6 + W ((j + 1) * ((j + 1) ^ 2 * rP W j + rP W j + 2 * (j + 1) + 2))) *
      rP W j

private def rQ (W : ℕ → ℕ) (j : ℕ) : ℕ :=
  2 ^ (j + 2) *
    ((j + 4) ^ 6 + W ((j + 1) * ((j + 1) ^ 2 * rP W j + rP W j + 2 * (j + 1) + 2)))

private lemma rP_succ (W : ℕ → ℕ) (j : ℕ) : rP W (j + 1) = rQ W j * rP W j := rfl

private lemma rQ_ge_pow6 (W : ℕ → ℕ) (j : ℕ) : (j + 4) ^ 6 ≤ rQ W j := by
  unfold rQ
  have h2 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_pow (j + 2) 2 (by norm_num)
  calc (j + 4) ^ 6
      ≤ 1 * ((j + 4) ^ 6 + W _) := by omega
    _ ≤ 2 ^ (j + 2) * ((j + 4) ^ 6 + W _) := Nat.mul_le_mul_right _ h2

private lemma rQ_ge_64 (W : ℕ → ℕ) (j : ℕ) : 64 ≤ rQ W j := by
  calc 64 ≤ 4 ^ 6 := by norm_num
    _ ≤ (j + 4) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    _ ≤ rQ W j := rQ_ge_pow6 W j

private lemma rQ_pos (W : ℕ → ℕ) (j : ℕ) : 0 < rQ W j :=
  lt_of_lt_of_le (by norm_num) (rQ_ge_64 W j)

private lemma rP_pos (W : ℕ → ℕ) (j : ℕ) : 0 < rP W j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j ih =>
    rw [rP_succ]
    exact Nat.mul_pos (rQ_pos W j) ih

private lemma rP_ge_pow64 (W : ℕ → ℕ) (j : ℕ) : 64 ^ j ≤ rP W j := by
  induction j with
  | zero => simp [rP]
  | succ j ih =>
    rw [rP_succ, pow_succ']
    exact Nat.mul_le_mul (rQ_ge_64 W j) ih

private lemma rP_lt_succ (W : ℕ → ℕ) (j : ℕ) : rP W j < rP W (j + 1) := by
  rw [rP_succ]
  have h1 := rQ_ge_64 W j
  have h2 := rP_pos W j
  nlinarith

private lemma rP_strictMono (W : ℕ → ℕ) : StrictMono (rP W) :=
  strictMono_nat_of_lt_succ (rP_lt_succ W)

private lemma rP_ge_id (W : ℕ → ℕ) (j : ℕ) : j + 1 ≤ rP W j := by
  induction j with
  | zero => simp [rP]
  | succ j ih =>
    have := rP_lt_succ W j
    omega

private lemma rP_dvd_of_le (W : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : rP W i ∣ rP W j := by
  induction h with
  | refl => exact dvd_refl _
  | @step m _ ih =>
    rw [rP_succ]
    exact dvd_mul_of_dvd_right ih (rQ W m)

private lemma pow_two_dvd_rP (W : ℕ → ℕ) {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    2 ^ (m + 1) ∣ rP W n := by
  have hn' : n = (n - 1) + 1 := by omega
  rw [hn', rP_succ]
  refine dvd_mul_of_dvd_left ?_ _
  unfold rQ
  refine dvd_mul_of_dvd_left ?_ _
  exact Nat.pow_dvd_pow 2 (by omega)

private def rE (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let m := Nat.log 2 (n + 1)
    rP W (n + 1) + (rE W ((n + 1) - 2 ^ m) + 2 ^ m) % 2 ^ (m + 1)
termination_by n => n
decreasing_by
  have h1 : 1 ≤ 2 ^ Nat.log 2 (n + 1) := Nat.one_le_pow _ 2 (by norm_num)
  omega

private lemma rE_zero (W : ℕ → ℕ) : rE W 0 = 1 := by simp [rE]

private lemma rE_succ (W : ℕ → ℕ) (n : ℕ) :
    rE W (n + 1) =
      rP W (n + 1) +
        (rE W ((n + 1) - 2 ^ Nat.log 2 (n + 1)) + 2 ^ Nat.log 2 (n + 1)) %
          2 ^ (Nat.log 2 (n + 1) + 1) := by
  rw [rE]

private lemma rE_ge_rP (W : ℕ → ℕ) (n : ℕ) : rP W n ≤ rE W n := by
  cases n with
  | zero => simp [rE, rP]
  | succ n =>
    rw [rE_succ]
    exact Nat.le_add_right _ _

private lemma rE_pos (W : ℕ → ℕ) (n : ℕ) : 0 < rE W n :=
  lt_of_lt_of_le (rP_pos W n) (rE_ge_rP W n)

private lemma rE_lt_rP_add (W : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : rE W n < rP W n + 2 * n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [rE_succ]
  set m := Nat.log 2 (k + 1)
  have hpow : 2 ^ m ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
  have hmod : (rE W (k + 1 - 2 ^ m) + 2 ^ m) % 2 ^ (m + 1) < 2 ^ (m + 1) :=
    Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
  have h2m : 2 ^ (m + 1) ≤ 2 * (k + 1) := by
    rw [pow_succ']
    omega
  omega

private lemma rE_le_rP_add_two_mul (W : ℕ → ℕ) (n : ℕ) : rE W n ≤ rP W n + 2 * n := by
  cases n with
  | zero => simp [rE, rP]
  | succ n => exact le_of_lt (rE_lt_rP_add W (by omega))

private lemma rE_le_three_mul_rP (W : ℕ → ℕ) (n : ℕ) : rE W n ≤ 3 * rP W n := by
  have h1 := rE_le_rP_add_two_mul W n
  have h2 := rP_ge_id W n
  omega

private lemma rE_lt_rP_succ (W : ℕ → ℕ) (n : ℕ) : rE W n < rP W (n + 1) := by
  have h1 := rE_le_three_mul_rP W n
  have h2 := rQ_ge_64 W n
  have h3 := rP_pos W n
  rw [rP_succ]
  nlinarith

private lemma rE_strictMono (W : ℕ → ℕ) : StrictMono (rE W) :=
  strictMono_nat_of_lt_succ fun n => lt_of_lt_of_le (rE_lt_rP_succ W n) (rE_ge_rP W (n + 1))

private lemma rE_crs_pow_two (W : ℕ → ℕ) :
    ∀ m u : ℕ, ∃ j < 2 ^ m, rE W j % 2 ^ m = u % 2 ^ m := by
  intro m
  induction m with
  | zero =>
    intro u
    exact ⟨0, by norm_num, by simp [Nat.mod_one]⟩
  | succ m ih =>
    intro u
    obtain ⟨i, hi, hmod⟩ := ih u
    by_cases heq : rE W i % 2 ^ (m + 1) = u % 2 ^ (m + 1)
    · refine ⟨i, lt_trans hi ?_, heq⟩
      rw [pow_succ']
      have : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
      omega
    · set j := 2 ^ m + i
      have hj_pos : 1 ≤ j := by
        have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        omega
      have hj_lt : j < 2 ^ (m + 1) := by
        rw [pow_succ']
        omega
      have hlog : Nat.log 2 j = m := by
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
        exact ⟨Nat.le_add_right _ _, hj_lt⟩
      have hj_eq : rE W j = rP W j + (rE W i + 2 ^ m) % 2 ^ (m + 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hj_pos
        rw [hk, rE_succ, ← hk, hlog]
        have hsub : j - 2 ^ m = i := by omega
        rw [hsub]
      have hdvd : 2 ^ (m + 1) ∣ rP W j := by
        have hm_le_j : m ≤ j := by
          have : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
          omega
        exact pow_two_dvd_rP W hj_pos hm_le_j
      have hflip : (rE W i + 2 ^ m) % 2 ^ (m + 1) = u % 2 ^ (m + 1) := by
        set M := 2 ^ m
        have hMpos : 0 < M := Nat.pos_of_ne_zero (by positivity)
        have h2M : 2 ^ (m + 1) = 2 * M := by rw [pow_succ']
        rw [h2M] at heq ⊢
        set a := rE W i % (2 * M)
        set b := u % (2 * M)
        have ha : a < 2 * M := Nat.mod_lt _ (by omega)
        have hb : b < 2 * M := Nat.mod_lt _ (by omega)
        have haM : a % M = rE W i % M := Nat.mod_mod_of_dvd (rE W i) ⟨2, by ring⟩
        have hbM : b % M = u % M := Nat.mod_mod_of_dvd u ⟨2, by ring⟩
        have habM : a % M = b % M := by rw [haM, hbM, hmod]
        have hstep : (rE W i + M) % (2 * M) = (a + M) % (2 * M) := by
          simp only [a, Nat.add_mod, Nat.mod_mod]
        rw [hstep]
        have ha_split : a = a % M ∨ a = a % M + M := by
          by_cases h : a < M
          · left; exact (Nat.mod_eq_of_lt h).symm
          · right
            have h1 : a - M < M := by omega
            have h2 : a = (a - M) + M := by omega
            have h3 : a % M = a - M := by
              conv_lhs => rw [h2]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1]
            omega
        have hb_split : b = b % M ∨ b = b % M + M := by
          by_cases h : b < M
          · left; exact (Nat.mod_eq_of_lt h).symm
          · right
            have h1 : b - M < M := by omega
            have h2 : b = (b - M) + M := by omega
            have h3 : b % M = b - M := by
              conv_lhs => rw [h2]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1]
            omega
        rcases ha_split with ha0 | ha1 <;> rcases hb_split with hb0 | hb1
        · exfalso; exact heq (by omega)
        · have : a + M = b := by omega
          rw [this, Nat.mod_eq_of_lt hb]
        · have : a + M = b + 2 * M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        · exfalso; exact heq (by omega)
      refine ⟨j, hj_lt, ?_⟩
      rw [hj_eq, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.1 hdvd, zero_add, Nat.mod_mod, hflip,
        Nat.mod_mod]

private def rY (W : ℕ → ℕ) (k : ℕ) : ℕ := k ^ 2 * rP W (k - 1)

private def rM (k : ℕ) : ℕ := Nat.sqrt k

private def rT (k : ℕ) : ℕ := k - rM k

private def rDigit (W : ℕ → ℕ) (j n : ℕ) : ℕ := (n / rP W j) % rQ W j

private def rLowerSum (W : ℕ → ℕ) (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (rT k - 1), i * rDigit W (rM k + i) n

private def rG (W : ℕ → ℕ) (k n : ℕ) : ℕ :=
  (rLowerSum W k n + (rT k - 1) * (n / rP W (k - 1))) % rT k

private def rIsPow2 (k : ℕ) : Prop := 0 < k ∧ k = 2 ^ Nat.log 2 k

private instance (k : ℕ) : Decidable (rIsPow2 k) := by
  unfold rIsPow2
  infer_instance

private def rStageB (W : ℕ → ℕ) (k b : ℕ) : Prop :=
  if rIsPow2 k then
    b < rY W k + rE W (k - 1) ∨ k ∣ b
  else
    b < rY W k + rE W (k - 1) ∨
    rG W k b = 0 ∨
    (b + 1) % rP W (rM k) ≤ 2 * k ∨
    ∃ i < rT k - 1, rDigit W (rM k + i) b = 0

private def ruzsaA (W : ℕ → ℕ) : Set ℕ := Set.range (rE W)

private def ruzsaB (W : ℕ → ℕ) : Set ℕ :=
  {b : ℕ | ∃ k ≥ 16, rY W k ≤ b ∧ b < rY W (k + 1) ∧ rStageB W k b}

private lemma rIsPow2_pow_two (m : ℕ) : rIsPow2 (2 ^ m) := by
  refine ⟨Nat.pos_of_ne_zero (by positivity), ?_⟩
  rw [Nat.log_pow (by norm_num)]

private lemma rY_add_rE_lt_rP (W : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    rY W k + rE W (k - 1) < rP W k := by
  have hk' : k = (k - 1) + 1 := by omega
  conv_rhs => rw [hk', rP_succ]
  unfold rY
  have hE := rE_le_three_mul_rP W (k - 1)
  have hQ := rQ_ge_pow6 W (k - 1)
  have hP := rP_pos W (k - 1)
  have h1 : k - 1 + 4 = k + 3 := by omega
  rw [h1] at hQ
  have hpoly : k ^ 2 + 3 < (k + 3) ^ 6 := by
    calc k ^ 2 + 3 < (k + 3) ^ 2 := by nlinarith
      _ = (k + 3) ^ 2 * 1 := by ring
      _ ≤ (k + 3) ^ 2 * (k + 3) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow 4 (k + 3) (by omega))
      _ = (k + 3) ^ 6 := by ring
  calc k ^ 2 * rP W (k - 1) + rE W (k - 1)
      ≤ k ^ 2 * rP W (k - 1) + 3 * rP W (k - 1) := by omega
    _ = (k ^ 2 + 3) * rP W (k - 1) := by ring
    _ < (k + 3) ^ 6 * rP W (k - 1) := Nat.mul_lt_mul_of_pos_right hpoly hP
    _ ≤ rQ W (k - 1) * rP W (k - 1) := Nat.mul_le_mul_right _ hQ

private lemma rE_lt_rY_succ (W : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    rE W k < rY W (k + 1) := by
  unfold rY
  simp only [Nat.add_sub_cancel]
  have hE := rE_le_three_mul_rP W k
  have hP := rP_pos W k
  have hsq : 3 < (k + 1) ^ 2 := by nlinarith
  nlinarith

private lemma rY_lt_succ (W : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) : rY W k < rY W (k + 1) :=
  lt_trans (lt_of_le_of_lt (Nat.le_add_right _ _) (rY_add_rE_lt_rP W hk))
    (lt_of_le_of_lt (rE_ge_rP W k) (rE_lt_rY_succ W hk))

private lemma rY_strictMono_ge (W : ℕ → ℕ) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h : k₁ < k₂) :
    rY W k₁ < rY W k₂ := by
  induction h with
  | refl => exact rY_lt_succ W h1
  | @step m hm ih => exact lt_trans ih (rY_lt_succ W (le_trans h1 (le_of_lt hm)))

private lemma rY_mono_ge (W : ℕ → ℕ) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h : k₁ ≤ k₂) :
    rY W k₁ ≤ rY W k₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (rY_strictMono_ge W h1 hlt)

private lemma four_le_rM {k : ℕ} (hk : 16 ≤ k) : 4 ≤ rM k := by
  unfold rM
  exact Nat.le_sqrt.2 (by omega)

private lemma rM_le_sub_two {k : ℕ} (hk : 4 ≤ k) : rM k + 2 ≤ k := by
  unfold rM
  have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have h2 : 2 ≤ Nat.sqrt k := Nat.le_sqrt.2 (by omega)
  nlinarith

private lemma two_le_rT {k : ℕ} (hk : 4 ≤ k) : 2 ≤ rT k := by
  unfold rT
  have := rM_le_sub_two hk
  omega

private lemma rT_pos {k : ℕ} (hk : 4 ≤ k) : 0 < rT k :=
  lt_of_lt_of_le (by norm_num) (two_le_rT hk)

private lemma rM_add_rT {k : ℕ} (hk : 4 ≤ k) : rM k + rT k = k := by
  unfold rT
  have := rM_le_sub_two hk
  omega

private lemma rT_mono_step (k : ℕ) : rT k ≤ rT (k + 1) := by
  unfold rT rM
  have h1 : Nat.sqrt (k + 1) ≤ Nat.sqrt k + 1 := by
    have hlt : k + 1 < (Nat.sqrt k + 2) ^ 2 := by
      have h2 := Nat.lt_succ_sqrt k
      nlinarith
    have hle := Nat.sqrt_lt'.2 hlt
    omega
  omega

private lemma rT_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : rT k₁ ≤ rT k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (rT_mono_step m)

private lemma k_cube_le_rQ (W : ℕ → ℕ) {k j : ℕ} (hj : rM k ≤ j) : k ^ 3 ≤ rQ W j := by
  have hk_lt : k < (j + 4) ^ 2 := by
    have h1 := Nat.lt_succ_sqrt k
    have h2 : Nat.sqrt k + 1 ≤ j + 4 := by unfold rM at hj; omega
    calc k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := h1
      _ ≤ (j + 4) * (j + 4) := Nat.mul_le_mul h2 h2
      _ = (j + 4) ^ 2 := by ring
  calc k ^ 3 ≤ ((j + 4) ^ 2) ^ 3 := Nat.pow_le_pow_left (le_of_lt hk_lt) 3
    _ = (j + 4) ^ 6 := by ring
    _ ≤ rQ W j := rQ_ge_pow6 W j

private lemma poly_le_pow64 {m : ℕ} (hm : 4 ≤ m) : 192 * m ^ 6 ≤ 64 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hle : 4 + d + 1 ≤ 2 * (4 + d) := by omega
    have hpow6 : (4 + d + 1) ^ 6 ≤ 64 * (4 + d) ^ 6 := by
      calc (4 + d + 1) ^ 6 ≤ (2 * (4 + d)) ^ 6 := Nat.pow_le_pow_left hle 6
        _ = 64 * (4 + d) ^ 6 := by ring
    calc 192 * (4 + d + 1) ^ 6
        ≤ 192 * (64 * (4 + d) ^ 6) := Nat.mul_le_mul_left 192 hpow6
      _ = 64 * (192 * (4 + d) ^ 6) := by ring
      _ ≤ 64 * 64 ^ (4 + d) := Nat.mul_le_mul_left 64 ih
      _ = 64 ^ (4 + d + 1) := by rw [pow_succ']

private lemma boundary_bound (W : ℕ → ℕ) {k : ℕ} (hk : 16 ≤ k) :
    (2 * k + 1) * k ^ 2 ≤ rP W (rM k) := by
  set m := rM k
  have hm4 : 4 ≤ m := four_le_rM hk
  have hk_le : k ≤ 4 * m ^ 2 := by
    have h1 := Nat.lt_succ_sqrt k
    change k < (m + 1) * (m + 1) at h1
    nlinarith
  have h1 : (2 * k + 1) * k ^ 2 ≤ 3 * k ^ 3 := by nlinarith
  have h2 : 3 * k ^ 3 ≤ 192 * m ^ 6 := by
    calc 3 * k ^ 3 ≤ 3 * (4 * m ^ 2) ^ 3 :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hk_le 3)
      _ = 192 * m ^ 6 := by ring
  exact le_trans (le_trans h1 h2) (le_trans (poly_le_pow64 hm4) (rP_ge_pow64 W m))

/-! ### Digit Arithmetic and Additive Complement Coverage -/

private lemma div_sub_of_le_mod {P j n r : ℕ} (hP : P ∣ j) (hr : r ≤ n % P) :
    (n - r) / j = n / j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
  have hrmod : r ≤ n % j := by
    have h1 : (n % j) % P = n % P := Nat.mod_mod_of_dvd n hP
    have h2 : (n % j) % P ≤ n % j := Nat.mod_le (n % j) P
    omega
  have hsub : n - r = (n % j - r) + j * (n / j) := by
    have hdm := Nat.div_add_mod n j
    omega
  have hlt : n % j - r < j := by
    have := Nat.mod_lt n hjpos
    omega
  rw [hsub, Nat.add_mul_div_left _ _ hjpos, Nat.div_eq_of_lt hlt, zero_add]

private lemma rDigit_sub_small {W : ℕ → ℕ} {k j n r : ℕ} (hj : rM k ≤ j)
    (hr : r ≤ n % rP W (rM k)) :
    rDigit W j (n - r) = rDigit W j n := by
  unfold rDigit
  rw [div_sub_of_le_mod (rP_dvd_of_le W hj) hr]

private lemma rG_sub_small {W : ℕ → ℕ} {k n r : ℕ} (hk : 16 ≤ k)
    (hr : r ≤ n % rP W (rM k)) :
    rG W k (n - r) = rG W k n := by
  unfold rG rLowerSum
  have hsum : ∑ i ∈ Finset.range (rT k - 1), i * rDigit W (rM k + i) (n - r) =
      ∑ i ∈ Finset.range (rT k - 1), i * rDigit W (rM k + i) n := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rDigit_sub_small (by omega) hr]
  have htop : (n - r) / rP W (k - 1) = n / rP W (k - 1) := by
    have hle : rM k ≤ k - 1 := by
      have := rM_le_sub_two (by omega : 4 ≤ k)
      omega
    exact div_sub_of_le_mod (rP_dvd_of_le W hle) hr
  rw [hsum, htop]

private lemma rDigit_add_mul_dvd {W : ℕ → ℕ} {j p m n : ℕ} (hjp : j < p) :
    rDigit W j (n + m * rP W p) = rDigit W j n := by
  unfold rDigit
  obtain ⟨c, hc⟩ := rP_dvd_of_le W (show j + 1 ≤ p by omega)
  have hmul : m * rP W p = (m * c * rQ W j) * rP W j := by
    rw [hc, rP_succ]; ring
  rw [hmul, Nat.add_mul_div_right _ _ (rP_pos W j), Nat.add_mod,
    show m * c * rQ W j % rQ W j = 0 by exact Nat.mul_mod_left _ _, add_zero, Nat.mod_mod]

private lemma rDigit_sub_rP_of_lt {W : ℕ → ℕ} {j p n : ℕ} (hjp : j < p) (hle : rP W p ≤ n) :
    rDigit W j (n - rP W p) = rDigit W j n := by
  have h := rDigit_add_mul_dvd (W := W) (m := 1) (n := n - rP W p) hjp
  rw [one_mul, Nat.sub_add_cancel hle] at h
  exact h.symm

private lemma rP_le_mod_succ_of_digit_pos {W : ℕ → ℕ} {p n : ℕ} (hd : 1 ≤ rDigit W p n) :
    rP W p ≤ n % rP W (p + 1) := by
  unfold rDigit at hd
  have hposA : 0 < rP W p := rP_pos W p
  have hposR : 0 < rQ W p := rQ_pos W p
  have hdiv : (n % rP W (p + 1)) / rP W p = (n / rP W p) % rQ W p := by
    have hdm : n = rP W (p + 1) * (n / rP W (p + 1)) + n % rP W (p + 1) :=
      (Nat.div_add_mod n (rP W (p + 1))).symm
    have hlt : (n % rP W (p + 1)) / rP W p < rQ W p := by
      rw [Nat.div_lt_iff_lt_mul hposA, ← rP_succ]
      exact Nat.mod_lt n (rP_pos W (p + 1))
    conv_rhs => rw [hdm]
    have hmul : rP W (p + 1) * (n / rP W (p + 1)) = rP W p * (rQ W p * (n / rP W (p + 1))) := by
      rw [rP_succ]; ring
    rw [hmul, Nat.mul_add_div hposA, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hlt]
  have hq : 1 ≤ (n % rP W (p + 1)) / rP W p := by rw [hdiv]; exact hd
  have h1 := (Nat.le_div_iff_mul_le hposA).1 hq
  simpa using h1

private lemma div_sub_rP_of_gt {W : ℕ → ℕ} {p j n : ℕ} (hpj : p < j) (hd : 1 ≤ rDigit W p n) :
    (n - rP W p) / rP W j = n / rP W j := by
  have hle_mod : rP W p ≤ n % rP W (p + 1) := rP_le_mod_succ_of_digit_pos hd
  exact div_sub_of_le_mod (rP_dvd_of_le W (show p + 1 ≤ j by omega)) hle_mod

private lemma rDigit_sub_rP_of_gt {W : ℕ → ℕ} {j p n : ℕ} (hpj : p < j) (hd : 1 ≤ rDigit W p n) :
    rDigit W j (n - rP W p) = rDigit W j n := by
  unfold rDigit
  rw [div_sub_rP_of_gt hpj hd]

private lemma rDigit_sub_rP_self {W : ℕ → ℕ} {p n : ℕ} (hd : 1 ≤ rDigit W p n) :
    rDigit W p (n - rP W p) = rDigit W p n - 1 := by
  unfold rDigit at hd ⊢
  have hposA : 0 < rP W p := rP_pos W p
  have hposR : 0 < rQ W p := rQ_pos W p
  have hle_mod : rP W p ≤ n % rP W (p + 1) := rP_le_mod_succ_of_digit_pos hd
  have hle : rP W p ≤ n := le_trans hle_mod (Nat.mod_le n _)
  have hdiv : (n - rP W p) / rP W p = n / rP W p - 1 := by
    have h1 : n / rP W p = (n - rP W p) / rP W p + 1 := by
      rw [← Nat.add_mul_div_right (n - rP W p) 1 hposA, one_mul, Nat.sub_add_cancel hle]
    rw [h1, Nat.add_sub_cancel]
  rw [hdiv]
  have hq : 1 ≤ n / rP W p := by
    have := Nat.mod_le (n / rP W p) (rQ W p)
    omega
  set q := n / rP W p
  set R := rQ W p
  have hdm : q = R * (q / R) + q % R := (Nat.div_add_mod q R).symm
  have hsub : q - 1 = (q % R - 1) + R * (q / R) := by omega
  have hlt : q % R - 1 < R := by
    have := Nat.mod_lt q hposR
    omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma rLowerSum_sub_rP {W : ℕ → ℕ} {k i n : ℕ} (hi : i < rT k - 1)
    (hd : 1 ≤ rDigit W (rM k + i) n) :
    rLowerSum W k (n - rP W (rM k + i)) + i = rLowerSum W k n := by
  unfold rLowerSum
  have hi_mem : i ∈ Finset.range (rT k - 1) := Finset.mem_range.2 hi
  have hle : rP W (rM k + i) ≤ n :=
    le_trans (rP_le_mod_succ_of_digit_pos hd) (Nat.mod_le n _)
  rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem]
  have herase : ∑ x ∈ (Finset.range (rT k - 1)).erase i, x * rDigit W (rM k + x) (n - rP W (rM k + i)) =
      ∑ x ∈ (Finset.range (rT k - 1)).erase i, x * rDigit W (rM k + x) n := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ i := (Finset.mem_erase.1 hx).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [rDigit_sub_rP_of_lt (by omega) hle]
    · rw [rDigit_sub_rP_of_gt (by omega) hd]
  rw [herase, rDigit_sub_rP_self hd]
  have h1 : i * (rDigit W (rM k + i) n - 1) + i = i * rDigit W (rM k + i) n := by
    have : rDigit W (rM k + i) n = (rDigit W (rM k + i) n - 1) + 1 := by omega
    conv_rhs => rw [this, mul_add, mul_one]
  omega

private lemma rLowerSum_sub_top {W : ℕ → ℕ} {k n : ℕ} (hk : 16 ≤ k) (hle : rP W (k - 1) ≤ n) :
    rLowerSum W k (n - rP W (k - 1)) = rLowerSum W k n := by
  unfold rLowerSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < rT k - 1 := Finset.mem_range.1 hi
  have hadd := rM_add_rT (by omega : 4 ≤ k)
  rw [rDigit_sub_rP_of_lt (by omega : rM k + i < k - 1) hle]

private lemma rmod_eq_zero_of_add_mod_eq {s i t : ℕ} (hi : i < t) (h : (s + i) % t = i) :
    s % t = 0 := by
  have h1 : (s % t + i) % t = i := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact h
  have hlt : s % t < t := Nat.mod_lt s (by omega)
  by_cases hsum : s % t + i < t
  · rw [Nat.mod_eq_of_lt hsum] at h1; omega
  · have hsub : s % t + i - t < t := by omega
    have h2 : (s % t + i) % t = s % t + i - t := by
      conv_lhs => rw [show s % t + i = (s % t + i - t) + t by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    rw [h2] at h1
    omega

private lemma rG_sub_rP_eq_zero {W : ℕ → ℕ} {k i n : ℕ} (hk : 16 ≤ k) (hi : i < rT k - 1)
    (hd : 1 ≤ rDigit W (rM k + i) n) (hg : rG W k n = i) :
    rG W k (n - rP W (rM k + i)) = 0 := by
  unfold rG at hg ⊢
  have hadd := rM_add_rT (by omega : 4 ≤ k)
  have hdiv : (n - rP W (rM k + i)) / rP W (k - 1) = n / rP W (k - 1) :=
    div_sub_rP_of_gt (by omega) hd
  have hsum := rLowerSum_sub_rP hi hd
  rw [hdiv]
  apply rmod_eq_zero_of_add_mod_eq (show i < rT k by omega)
  have heq : rLowerSum W k (n - rP W (rM k + i)) + (rT k - 1) * (n / rP W (k - 1)) + i =
      rLowerSum W k n + (rT k - 1) * (n / rP W (k - 1)) := by omega
  rw [heq, hg]

private lemma rG_sub_top_eq_zero {W : ℕ → ℕ} {k n : ℕ} (hk : 16 ≤ k) (hle : rP W (k - 1) ≤ n)
    (hg : rG W k n = rT k - 1) :
    rG W k (n - rP W (k - 1)) = 0 := by
  unfold rG at hg ⊢
  have hposA : 0 < rP W (k - 1) := rP_pos W (k - 1)
  have hdiv : (n - rP W (k - 1)) / rP W (k - 1) = n / rP W (k - 1) - 1 := by
    have h1 : n / rP W (k - 1) = (n - rP W (k - 1)) / rP W (k - 1) + 1 := by
      rw [← Nat.add_mul_div_right (n - rP W (k - 1)) 1 hposA, one_mul, Nat.sub_add_cancel hle]
    rw [h1, Nat.add_sub_cancel]
  have hq : 1 ≤ n / rP W (k - 1) := (Nat.le_div_iff_mul_le hposA).2 (by simpa using hle)
  rw [rLowerSum_sub_top hk hle, hdiv]
  apply rmod_eq_zero_of_add_mod_eq (show rT k - 1 < rT k by have := rT_pos (by omega : 4 ≤ k); omega)
  have hmul : (rT k - 1) * (n / rP W (k - 1) - 1) + (rT k - 1) =
      (rT k - 1) * (n / rP W (k - 1)) := by
    have : n / rP W (k - 1) = (n / rP W (k - 1) - 1) + 1 := by omega
    conv_rhs => rw [this, mul_add, mul_one]
  have heq : rLowerSum W k n + (rT k - 1) * (n / rP W (k - 1) - 1) + (rT k - 1) =
      rLowerSum W k n + (rT k - 1) * (n / rP W (k - 1)) := by omega
  rw [heq, hg]

private lemma exists_interval_rY_add (W : ℕ → ℕ) {n : ℕ} (hn : rY W 16 + rE W 15 ≤ n) :
    ∃ k ≥ 16, rY W k + rE W (k - 1) ≤ n ∧ n < rY W (k + 1) + rE W k := by
  have htop : ∃ k ≥ 16, n < rY W (k + 1) + rE W k := by
    refine ⟨max n 16, le_max_right n 16, ?_⟩
    have h1 : max n 16 + 1 ≤ rP W (max n 16) := rP_ge_id W (max n 16)
    have h2 : rP W (max n 16) ≤ rE W (max n 16) := rE_ge_rP W (max n 16)
    omega
  classical
  let k := Nat.find htop
  have hk_spec : k ≥ 16 ∧ n < rY W (k + 1) + rE W k := Nat.find_spec htop
  refine ⟨k, hk_spec.1, ?_, hk_spec.2⟩
  by_cases hk16 : k = 16
  · rw [hk16]; exact hn
  · have hprev_not := Nat.find_min htop (show k - 1 < k by omega)
    push Not at hprev_not
    have hge16 : 16 ≤ k - 1 := by omega
    have h1 := hprev_not hge16
    have hksub : k - 1 + 1 = k := by omega
    rw [hksub] at h1
    exact h1

private lemma ruzsa_isAdditiveComplement (W : ℕ → ℕ) :
    IsAdditiveComplement (ruzsaA W) (ruzsaB W) := by
  rw [IsAdditiveComplement, Filter.eventually_atTop]
  refine ⟨rY W 16 + rE W 15, fun n hn => ?_⟩
  obtain ⟨k, hk16, hn1, hn2⟩ := exists_interval_rY_add W hn
  have hYlt : rY W k < rY W (k + 1) := rY_lt_succ W (by omega)
  have hEprev_pos : 1 ≤ rE W (k - 1) := rE_pos W (k - 1)
  by_cases hhi : rY W (k + 1) < n
  · -- Transition patch of stage k + 1 using a = rE W 0 = 1
    refine ⟨1, ⟨0, rE_zero W⟩, n - 1, ?_, ?_⟩
    · refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
      · have hlt := rY_add_rE_lt_rP W (by omega : 1 ≤ k + 1)
        have hlt2 := lt_of_le_of_lt (rE_ge_rP W (k + 1)) (rE_lt_rY_succ W (by omega : 1 ≤ k + 1))
        have hlt3 := lt_trans hlt hlt2
        rw [Nat.add_sub_cancel] at hlt3
        omega
      · unfold rStageB
        rw [Nat.add_sub_cancel]
        split_ifs <;> left <;> omega
    · change 1 + (n - 1) = n
      omega
  · -- Main interval rY W k + rE W (k - 1) ≤ n ≤ rY W (k + 1)
    have hn_le : n ≤ rY W (k + 1) := by omega
    by_cases hpow : rIsPow2 k
    · -- Power-of-2 stage: use CRS mod k
      set m := Nat.log 2 k
      have hk_eq : k = 2 ^ m := hpow.2
      obtain ⟨j, hj_lt, hj_mod⟩ := rE_crs_pow_two W m n
      rw [← hk_eq] at hj_lt hj_mod
      have hj_le : j ≤ k - 1 := by omega
      have ha_le : rE W j ≤ rE W (k - 1) := (rE_strictMono W).monotone hj_le
      have ha_pos : 1 ≤ rE W j := rE_pos W j
      refine ⟨rE W j, ⟨j, rfl⟩, n - rE W j, ?_, ?_⟩
      · refine ⟨k, hk16, by omega, by omega, ?_⟩
        unfold rStageB
        simp only [hpow, ↓reduceIte]
        right
        have hsub_mod : (n - rE W j) % k = 0 := by
          have h1 : (n - rE W j) + rE W j = n := by omega
          have h2 : ((n - rE W j) + rE W j) % k = n % k := by rw [h1]
          rw [Nat.add_mod, hj_mod] at h2
          have hlt : n % k < k := Nat.mod_lt n (by omega)
          have h3 : ((n - rE W j) + n % k) % k = n % k := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
            exact h2
          exact rmod_eq_zero_of_add_mod_eq hlt h3
        exact Nat.dvd_of_mod_eq_zero hsub_mod
      · change rE W j + (n - rE W j) = n
        omega
    · -- Non-power-of-2 stage: Danzer digit hash
      by_cases hlow : n % rP W (rM k) < 2 * k
      · refine ⟨1, ⟨0, rE_zero W⟩, n - 1, ?_, ?_⟩
        · refine ⟨k, hk16, by omega, by omega, ?_⟩
          unfold rStageB
          simp only [hpow, ↓reduceIte]
          right; right; left
          have hb1 : n - 1 + 1 = n := by omega
          rw [hb1]
          omega
        · change 1 + (n - 1) = n
          omega
      · have hlow_ge : 2 * k ≤ n % rP W (rM k) := by omega
        by_cases hzero : ∃ i < rT k - 1, rDigit W (rM k + i) n = 0
        · obtain ⟨i, hi, hdi⟩ := hzero
          refine ⟨1, ⟨0, rE_zero W⟩, n - 1, ?_, ?_⟩
          · refine ⟨k, hk16, by omega, by omega, ?_⟩
            unfold rStageB
            simp only [hpow, ↓reduceIte]
            right; right; right
            refine ⟨i, hi, ?_⟩
            rw [rDigit_sub_small (k := k) (by omega : rM k ≤ rM k + i)
              (by omega : 1 ≤ n % rP W (rM k))]
            exact hdi
          · change 1 + (n - 1) = n
            omega
        · push Not at hzero
          have hd_pos : ∀ i < rT k - 1, 1 ≤ rDigit W (rM k + i) n := fun i hi =>
            Nat.pos_of_ne_zero (hzero i hi)
          set g := rG W k n
          have hg_lt : g < rT k := Nat.mod_lt _ (rT_pos (by omega))
          by_cases hg0 : g = 0
          · refine ⟨1, ⟨0, rE_zero W⟩, n - 1, ?_, ?_⟩
            · refine ⟨k, hk16, by omega, by omega, ?_⟩
              unfold rStageB
              simp only [hpow, ↓reduceIte]
              right; left
              rw [rG_sub_small hk16 (by omega : 1 ≤ n % rP W (rM k))]
              exact hg0
            · change 1 + (n - 1) = n
              omega
          · by_cases hglt : g < rT k - 1
            · set idx := rM k + g
              have hidx_le : idx ≤ k - 1 := by
                have := rM_add_rT (by omega : 4 ≤ k)
                omega
              have ha_le : rE W idx ≤ rE W (k - 1) := (rE_strictMono W).monotone hidx_le
              have ha_pos : 1 ≤ rE W idx := rE_pos W idx
              set rem := rE W idx - rP W idx
              have hrem_eq : rE W idx = rP W idx + rem := by
                have := rE_ge_rP W idx; omega
              have hrem_lt : rem < 2 * k := by
                have h1 := rE_le_rP_add_two_mul W idx
                have h2 : idx < k := by omega
                omega
              have hn_sub : n - rE W idx = (n - rem) - rP W idx := by omega
              refine ⟨rE W idx, ⟨idx, rfl⟩, n - rE W idx, ?_, ?_⟩
              · refine ⟨k, hk16, by omega, by omega, ?_⟩
                unfold rStageB
                simp only [hpow, ↓reduceIte]
                right; left
                rw [hn_sub]
                apply rG_sub_rP_eq_zero hk16 hglt
                · rw [rDigit_sub_small (k := k) (by omega) (by omega)]
                  exact hd_pos g hglt
                · rw [rG_sub_small hk16 (by omega)]
              · change rE W idx + (n - rE W idx) = n
                omega
            · have hg_top : g = rT k - 1 := by omega
              set idx := k - 1
              have ha_pos : 1 ≤ rE W idx := rE_pos W idx
              set rem := rE W idx - rP W idx
              have hrem_lt : rem < 2 * k := by
                have h1 := rE_le_rP_add_two_mul W idx
                omega
              have hn_sub : n - rE W idx = (n - rem) - rP W idx := by
                have := rE_ge_rP W idx; omega
              have hle_top : rP W idx ≤ n - rem := by
                have h1 := rE_ge_rP W idx
                have h2 : rE W idx ≤ n := by omega
                omega
              refine ⟨rE W idx, ⟨idx, rfl⟩, n - rE W idx, ?_, ?_⟩
              · refine ⟨k, hk16, by omega, by omega, ?_⟩
                unfold rStageB
                simp only [hpow, ↓reduceIte]
                right; left
                rw [hn_sub]
                apply rG_sub_top_eq_zero hk16 hle_top
                rw [rG_sub_small hk16 (by omega)]
                exact hg_top
              · change rE W idx + (n - rE W idx) = n
                omega

/-! ### Periodic Block Counting and Density Bounds -/

private lemma card_filter_Ico_mul_blocks' {P c : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (hblock : ∀ q, ((Finset.Ico (q * P) ((q + 1) * P)).filter p).card = c)
    (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ico (a * P) (b * P)).filter p).card = (b - a) * c := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.1 hlt
      have hdisj : Disjoint (Finset.Ico (a * P) (b * P)) (Finset.Ico (b * P) ((b + 1) * P)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        omega
      have hunion : Finset.Ico (a * P) ((b + 1) * P) =
          Finset.Ico (a * P) (b * P) ∪ Finset.Ico (b * P) ((b + 1) * P) :=
        (Finset.Ico_union_Ico_eq_Ico (Nat.mul_le_mul_right P hab')
          (Nat.mul_le_mul_right P (Nat.le_succ b))).symm
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih hab', hblock b]
      have hsub : b + 1 - a = (b - a) + 1 := by omega
      rw [hsub, Nat.succ_mul]

private lemma card_filter_Ico_periodic {P c L R : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (hP : 0 < P)
    (hblock : ∀ q, ((Finset.Ico (q * P) ((q + 1) * P)).filter p).card = c)
    (hLR : L ≤ R) :
    ((R - L : ℕ) : ℝ) * (c : ℝ) / (P : ℝ) - 2 * (c : ℝ) ≤
      (((Finset.Ico L R).filter p).card : ℝ) ∧
    (((Finset.Ico L R).filter p).card : ℝ) ≤
      ((R - L : ℕ) : ℝ) * (c : ℝ) / (P : ℝ) + 2 * (c : ℝ) := by
  set qL := L / P
  set qR := R / P
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hdivL : qL * P ≤ L ∧ L < (qL + 1) * P :=
    ⟨Nat.div_mul_le_self L P, by
      rw [Nat.succ_mul]
      have h1 : qL * P + L % P = L := Nat.div_add_mod' L P
      have h2 := Nat.mod_lt L hP
      omega⟩
  have hdivR : qR * P ≤ R ∧ R < (qR + 1) * P :=
    ⟨Nat.div_mul_le_self R P, by
      rw [Nat.succ_mul]
      have h1 : qR * P + R % P = R := Nat.div_add_mod' R P
      have h2 := Nat.mod_lt R hP
      omega⟩
  have hq_le : qL ≤ qR := Nat.div_le_div_right hLR
  have hRL_real : ((R - L : ℕ) : ℝ) = (R : ℝ) - (L : ℝ) := Nat.cast_sub hLR
  constructor
  · by_cases hq : qL + 1 ≤ qR
    · have hsub : Finset.Ico ((qL + 1) * P) (qR * P) ⊆ Finset.Ico L R := by
        intro x hx
        simp only [Finset.mem_Ico] at hx ⊢
        omega
      have hcard_le : ((Finset.Ico ((qL + 1) * P) (qR * P)).filter p).card ≤
          ((Finset.Ico L R).filter p).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      rw [card_filter_Ico_mul_blocks' p hblock _ _ hq] at hcard_le
      have hcardR : (((qR - (qL + 1)) * c : ℕ) : ℝ) ≤ (((Finset.Ico L R).filter p).card : ℝ) := by
        exact_mod_cast hcard_le
      have hsub_cast : ((qR - (qL + 1) : ℕ) : ℝ) = (qR : ℝ) - (qL : ℝ) - 1 := by
        rw [Nat.cast_sub hq, Nat.cast_add, Nat.cast_one]; ring
      have hR_lt : (R : ℝ) < ((qR : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hdivR.2
      have hL_ge : (qL : ℝ) * (P : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdivL.1
      have hdiv_lt : ((R - L : ℕ) : ℝ) / (P : ℝ) ≤ (qR : ℝ) - (qL : ℝ) + 1 := by
        rw [div_le_iff₀ hPR, hRL_real]
        linarith
      have hmul : (((R - L : ℕ) : ℝ) / (P : ℝ) - 2) * (c : ℝ) ≤
          ((qR : ℝ) - (qL : ℝ) - 1) * (c : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg c)
      rw [Nat.cast_mul, hsub_cast] at hcardR
      linarith [show ((R - L : ℕ) : ℝ) * (c : ℝ) / (P : ℝ) - 2 * (c : ℝ) =
        (((R - L : ℕ) : ℝ) / (P : ℝ) - 2) * (c : ℝ) by ring]
    · have hRL_lt : R - L < P := by
        have h1 : qR * P ≤ qL * P := Nat.mul_le_mul_right P (by omega)
        have h2 : (qR + 1) * P = qR * P + P := Nat.succ_mul qR P
        omega
      have hRL_le : ((R - L : ℕ) : ℝ) / (P : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hPR, one_mul]
        exact_mod_cast le_of_lt hRL_lt
      have hneg : ((R - L : ℕ) : ℝ) * (c : ℝ) / (P : ℝ) - 2 * (c : ℝ) ≤ 0 := by
        have h1 : (((R - L : ℕ) : ℝ) / (P : ℝ) - 2) * (c : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg c)
        linarith [show ((R - L : ℕ) : ℝ) * (c : ℝ) / (P : ℝ) - 2 * (c : ℝ) =
          (((R - L : ℕ) : ℝ) / (P : ℝ) - 2) * (c : ℝ) by ring]
      linarith [show (0 : ℝ) ≤ (((Finset.Ico L R).filter p).card : ℝ) by positivity]
  · have hsub : Finset.Ico L R ⊆ Finset.Ico (qL * P) ((qR + 1) * P) := by
      intro x hx
      simp only [Finset.mem_Ico] at hx ⊢
      omega
    have hcard_le : ((Finset.Ico L R).filter p).card ≤
        ((Finset.Ico (qL * P) ((qR + 1) * P)).filter p).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    rw [card_filter_Ico_mul_blocks' p hblock _ _ (by omega : qL ≤ qR + 1)] at hcard_le
    have hcardR : (((Finset.Ico L R).filter p).card : ℝ) ≤
        (((qR + 1 - qL) * c : ℕ) : ℝ) := by exact_mod_cast hcard_le
    have hsub_cast : ((qR + 1 - qL : ℕ) : ℝ) = (qR : ℝ) - (qL : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : qL ≤ qR + 1), Nat.cast_add, Nat.cast_one]; ring
    have hR_ge : (qR : ℝ) * (P : ℝ) ≤ (R : ℝ) := by exact_mod_cast hdivR.1
    have hL_lt : (L : ℝ) < ((qL : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hdivL.2
    have hdiv_ge : (qR : ℝ) - (qL : ℝ) - 1 ≤ ((R - L : ℕ) : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ hPR, hRL_real]
      linarith
    have hmul : ((qR : ℝ) - (qL : ℝ) + 1) * (c : ℝ) ≤
        (((R - L : ℕ) : ℝ) / (P : ℝ) + 2) * (c : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg c)
    rw [Nat.cast_mul, hsub_cast] at hcardR
    linarith [show ((R - L : ℕ) : ℝ) * (c : ℝ) / (P : ℝ) + 2 * (c : ℝ) =
      (((R - L : ℕ) : ℝ) / (P : ℝ) + 2) * (c : ℝ) by ring]

private lemma card_dvd_block {k q : ℕ} (hk : 0 < k) :
    ((Finset.Ico (q * k) ((q + 1) * k)).filter (fun b => k ∣ b)).card = 1 := by
  have heq : (Finset.Ico (q * k) ((q + 1) * k)).filter (fun b => k ∣ b) = {q * k} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨c, rfl⟩⟩
      have hc1 : q ≤ c := by nlinarith
      have hc2 : c < q + 1 := by nlinarith
      have : c = q := by omega
      subst this; ring
    · rintro rfl
      exact ⟨⟨le_rfl, by rw [Nat.succ_mul]; omega⟩, dvd_mul_left k q⟩
  rw [heq, Finset.card_singleton]

private lemma rLowerSum_add_mul_top {W : ℕ → ℕ} {k m u : ℕ} (hk : 16 ≤ k) :
    rLowerSum W k (u + m * rP W (k - 1)) = rLowerSum W k u := by
  unfold rLowerSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < rT k - 1 := Finset.mem_range.1 hi
  have hadd := rM_add_rT (by omega : 4 ≤ k)
  rw [rDigit_add_mul_dvd (by omega : rM k + i < k - 1)]

private lemma card_rG_block {W : ℕ → ℕ} {k q : ℕ} (hk : 16 ≤ k) :
    ((Finset.Ico (q * (rT k * rP W (k - 1))) ((q + 1) * (rT k * rP W (k - 1)))).filter
      (fun b => rG W k b = 0)).card = rP W (k - 1) := by
  set t := rT k
  set A := rP W (k - 1)
  have ht : 0 < t := rT_pos (by omega)
  have hA : 0 < A := rP_pos W (k - 1)
  have hG_iff : ∀ c < t, ∀ u < A,
      rG W k ((q * t + c) * A + u) = 0 ↔ c = rLowerSum W k u % t := by
    intro c hc u hu
    unfold rG
    have hcomm : (q * t + c) * A + u = u + (q * t + c) * A := by ring
    have hls : rLowerSum W k ((q * t + c) * A + u) = rLowerSum W k u := by
      rw [hcomm]; exact rLowerSum_add_mul_top hk
    have hdiv : ((q * t + c) * A + u) / A = q * t + c := by
      rw [add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hu, zero_add]
    rw [hls, hdiv]
    set S := rLowerSum W k u
    have hmod_eq : (S + (t - 1) * (q * t + c)) % t = (S % t + (t - 1) * c) % t := by
      have h1 : S + (t - 1) * (q * t + c) = S + (t - 1) * c + ((t - 1) * q) * t := by ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.add_mod]
      symm
      rw [Nat.add_mod, Nat.mod_mod]
    rw [hmod_eq]
    have hSlt : S % t < t := Nat.mod_lt S ht
    constructor
    · intro h0
      have hadd_mod : (S % t + (t - 1) * c + c) % t = c := by
        rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc]
      have hsimp : S % t + (t - 1) * c + c = S % t + c * t := by
        have h1 : (t - 1) * c + c = t * c := by
          calc (t - 1) * c + c = ((t - 1) + 1) * c := by ring
            _ = t * c := by rw [show t - 1 + 1 = t by omega]
        linarith
      rw [hsimp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hSlt] at hadd_mod
      exact hadd_mod.symm
    · rintro rfl
      have h1 : S % t + (t - 1) * (S % t) = t * (S % t) := by
        calc S % t + (t - 1) * (S % t) = (1 + (t - 1)) * (S % t) := by ring
          _ = t * (S % t) := by rw [show 1 + (t - 1) = t by omega]
      rw [h1, Nat.mul_mod_right]
  conv_rhs => rw [← Finset.card_range A]
  symm
  refine Finset.card_bij
    (fun u _ => (q * t + rLowerSum W k u % t) * A + u)
    (fun u hu => ?_)
    (fun u₁ hu₁ u₂ hu₂ heq => ?_)
    (fun b hb => ?_)
  · have hu' : u < A := Finset.mem_range.1 hu
    have hc : rLowerSum W k u % t < t := Nat.mod_lt _ ht
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, (hG_iff _ hc u hu').2 rfl⟩
    · have : q * (t * A) = (q * t) * A := by ring
      rw [this]
      have : (q * t) * A ≤ (q * t + rLowerSum W k u % t) * A :=
        Nat.mul_le_mul_right A (Nat.le_add_right _ _)
      omega
    · have h1 : q * t + rLowerSum W k u % t + 1 ≤ (q + 1) * t := by
        have : (q + 1) * t = q * t + t := by ring
        omega
      have h2 : (q * t + rLowerSum W k u % t + 1) * A ≤ (q + 1) * (t * A) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right A h1
      rw [Nat.succ_mul] at h2
      omega
  · have hu₁' : u₁ < A := Finset.mem_range.1 hu₁
    have hu₂' : u₂ < A := Finset.mem_range.1 hu₂
    have h1 := congrArg (· % A) heq
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu₁',
      add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu₂'] at h1
    exact h1
  · simp only [Finset.mem_filter, Finset.mem_Ico] at hb
    obtain ⟨⟨hb1, hb2⟩, hbG⟩ := hb
    set u := b % A
    have hu : u < A := Nat.mod_lt b hA
    set m := b / A
    have hm_lo : q * t ≤ m := by
      rw [Nat.le_div_iff_mul_le hA]
      simpa [mul_assoc] using hb1
    have hm_hi : m < (q + 1) * t := by
      rw [Nat.div_lt_iff_lt_mul hA]
      simpa [mul_assoc] using hb2
    set c := m - q * t
    have hc : c < t := by
      have : (q + 1) * t = q * t + t := by ring
      omega
    have hbeq : b = (q * t + c) * A + u := by
      have hdm := Nat.div_add_mod' b A
      have : q * t + c = m := by omega
      rw [this]; exact hdm.symm
    rw [hbeq] at hbG
    have hceq : c = rLowerSum W k u % t := (hG_iff c hc u hu).1 hbG
    refine ⟨u, Finset.mem_range.2 hu, ?_⟩
    rw [← hceq, ← hbeq]

private lemma card_mod_le_block {P d q : ℕ} (hd : d + 1 ≤ P) :
    ((Finset.Ico (q * P) ((q + 1) * P)).filter (fun b => (b + 1) % P ≤ d)).card = d + 1 := by
  have hP : 0 < P := by omega
  rw [← Finset.card_range (d + 1)]
  symm
  refine Finset.card_bij
    (fun r _ => if r = 0 then (q + 1) * P - 1 else q * P + (r - 1))
    (fun r hr => ?_)
    (fun r₁ hr₁ r₂ hr₂ heq => ?_)
    (fun b hb => ?_)
  · have hr' : r < d + 1 := Finset.mem_range.1 hr
    simp only [Finset.mem_filter, Finset.mem_Ico]
    split_ifs with h0
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Nat.succ_mul]; omega
      · have h1 : (q + 1) * P - 1 + 1 = (q + 1) * P := by rw [Nat.succ_mul]; omega
        rw [h1, Nat.mul_mod_left]; omega
    · refine ⟨⟨by omega, by rw [Nat.succ_mul]; omega⟩, ?_⟩
      have h1 : q * P + (r - 1) + 1 = r + q * P := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : r < P)]
      omega
  · have hr₁' : r₁ < d + 1 := Finset.mem_range.1 hr₁
    have hr₂' : r₂ < d + 1 := Finset.mem_range.1 hr₂
    split_ifs at heq with h1 h2 h2
    · omega
    · exfalso; rw [Nat.succ_mul] at heq; omega
    · exfalso; rw [Nat.succ_mul] at heq; omega
    · omega
  · simp only [Finset.mem_filter, Finset.mem_Ico] at hb
    obtain ⟨⟨hb1, hb2⟩, hmod⟩ := hb
    set r := (b + 1) % P
    refine ⟨r, Finset.mem_range.2 (by omega), ?_⟩
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]
      have hdvd : P ∣ (b + 1) := Nat.dvd_of_mod_eq_zero hr0
      obtain ⟨c, hc⟩ := hdvd
      have hc1 : q < c := by nlinarith
      have hc2 : c ≤ q + 1 := by
        rw [Nat.succ_mul] at hb2
        nlinarith
      have : c = q + 1 := by omega
      subst this
      have : P * (q + 1) = (q + 1) * P := mul_comm _ _
      omega
    · simp only [hr0, ↓reduceIte]
      have hlt : b + 1 < (q + 1) * P := by
        by_contra hge
        have hbeq : b + 1 = (q + 1) * P := by omega
        have : r = 0 := by simp only [r, hbeq, Nat.mul_mod_left]
        exact hr0 this
      have hsub : b + 1 - q * P < P := by rw [Nat.succ_mul] at hlt; omega
      have hreq : r = b + 1 - q * P := by
        have h1 : b + 1 = (b + 1 - q * P) + q * P := by omega
        simp only [r]
        conv_lhs => rw [h1]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
      omega

private lemma card_rDigit_zero_block (W : ℕ → ℕ) (j q : ℕ) :
    ((Finset.Ico (q * rP W (j + 1)) ((q + 1) * rP W (j + 1))).filter
      (fun b => rDigit W j b = 0)).card = rP W j := by
  have hP : 0 < rP W j := rP_pos W j
  have hQ : 0 < rQ W j := rQ_pos W j
  have hPsucc : rP W (j + 1) = rQ W j * rP W j := rP_succ W j
  have hqP : q * rP W (j + 1) = (q * rQ W j) * rP W j := by rw [hPsucc]; ring
  have hq1P : (q + 1) * rP W (j + 1) = q * rP W (j + 1) + rQ W j * rP W j := by
    rw [Nat.succ_mul, hPsucc]
  have heq : (Finset.Ico (q * rP W (j + 1)) ((q + 1) * rP W (j + 1))).filter
      (fun b => rDigit W j b = 0) =
      Finset.Ico (q * rP W (j + 1)) (q * rP W (j + 1) + rP W j) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd⟩
      refine ⟨h1, ?_⟩
      set u := b - q * rP W (j + 1)
      have hb : b = u + (q * rQ W j) * rP W j := by omega
      have hu_lt : u < rQ W j * rP W j := by omega
      have hq_lt : u / rP W j < rQ W j := by
        rw [Nat.div_lt_iff_lt_mul hP]; exact hu_lt
      unfold rDigit at hd
      rw [hb, Nat.add_mul_div_right _ _ hP, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hq_lt] at hd
      have hu_ltP : u < rP W j := by
        by_contra hge
        have : 1 ≤ u / rP W j := (Nat.le_div_iff_mul_le hP).2 (by omega)
        omega
      omega
    · rintro ⟨h1, h2⟩
      have h2' : b < (q + 1) * rP W (j + 1) := by
        have : rP W j ≤ rQ W j * rP W j := Nat.le_mul_of_pos_left _ hQ
        omega
      refine ⟨⟨h1, h2'⟩, ?_⟩
      set u := b - q * rP W (j + 1)
      have hu_lt : u < rP W j := by omega
      have hb : b = u + (q * rQ W j) * rP W j := by omega
      unfold rDigit
      rw [hb, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hu_lt, zero_add,
        Nat.mul_mod_left]
  rw [heq, Nat.card_Ico]
  omega

open Classical in
private lemma card_rStageB_Ico_bounds {W : ℕ → ℕ} {k L R : ℕ} (hk : 16 ≤ k)
    (hL : rY W k ≤ L) (hLR : L ≤ R) :
    ((R - L : ℕ) : ℝ) / (k : ℝ) - 2 * (rP W (k - 1) : ℝ) ≤
      (((Finset.Ico L R).filter (fun b => rStageB W k b)).card : ℝ) ∧
    (((Finset.Ico L R).filter (fun b => rStageB W k b)).card : ℝ) ≤
      ((R - L : ℕ) : ℝ) / (rT k : ℝ) +
      2 * ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) +
      8 * (rP W (k - 1) : ℝ) := by
  set S := Finset.Ico L R
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have htpos : (0 : ℝ) < (rT k : ℝ) := by exact_mod_cast rT_pos (by omega)
  have htk : (rT k : ℝ) ≤ (k : ℝ) := by
    have : rT k ≤ k := by unfold rT; omega
    exact_mod_cast this
  have hPpos : (1 : ℝ) ≤ (rP W (k - 1) : ℝ) := by exact_mod_cast rP_pos W (k - 1)
  have hRLnn : (0 : ℝ) ≤ ((R - L : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hpow : rIsPow2 k
  · have hiff : ∀ b, rStageB W k b ↔ b < rY W k + rE W (k - 1) ∨ k ∣ b := by
      intro b; unfold rStageB; simp only [hpow, ↓reduceIte]
    have hkdvd := card_filter_Ico_periodic (P := k) (c := 1) (L := L) (R := R)
      (fun b => k ∣ b) (by omega) (fun q => card_dvd_block (by omega)) hLR
    constructor
    · have hsub : S.filter (fun b => k ∣ b) ⊆ S.filter (fun b => rStageB W k b) := by
        intro b hb
        simp only [Finset.mem_filter] at hb ⊢
        exact ⟨hb.1, (hiff b).2 (Or.inr hb.2)⟩
      have hcard : ((S.filter (fun b => k ∣ b)).card : ℝ) ≤
          ((S.filter (fun b => rStageB W k b)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h1 := hkdvd.1
      simp only [Nat.cast_one, mul_one] at h1
      linarith
    · have hsub : S.filter (fun b => rStageB W k b) ⊆
          Finset.Ico (rY W k) (rY W k + rE W (k - 1)) ∪ S.filter (fun b => k ∣ b) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico, S] at hb ⊢
        rcases (hiff b).1 hb.2 with h1 | h2
        · left; exact ⟨by omega, h1⟩
        · right; exact ⟨hb.1, h2⟩
      have hcard : (S.filter (fun b => rStageB W k b)).card ≤
          rE W (k - 1) + (S.filter (fun b => k ∣ b)).card := by
        calc (S.filter (fun b => rStageB W k b)).card
            ≤ (Finset.Ico (rY W k) (rY W k + rE W (k - 1)) ∪ S.filter (fun b => k ∣ b)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.Ico (rY W k) (rY W k + rE W (k - 1))).card +
                (S.filter (fun b => k ∣ b)).card := Finset.card_union_le _ _
          _ = rE W (k - 1) + (S.filter (fun b => k ∣ b)).card := by rw [Nat.card_Ico]; omega
      have hcardR : ((S.filter (fun b => rStageB W k b)).card : ℝ) ≤
          (rE W (k - 1) : ℝ) + ((S.filter (fun b => k ∣ b)).card : ℝ) := by exact_mod_cast hcard
      have hE3 : (rE W (k - 1) : ℝ) ≤ 3 * (rP W (k - 1) : ℝ) := by
        exact_mod_cast rE_le_three_mul_rP W (k - 1)
      have h2 := hkdvd.2
      simp only [Nat.cast_one, mul_one] at h2
      have hdiv : ((R - L : ℕ) : ℝ) / (k : ℝ) ≤ ((R - L : ℕ) : ℝ) / (rT k : ℝ) :=
        div_le_div_of_nonneg_left hRLnn htpos htk
      have hpos2 : (0 : ℝ) ≤ 2 * ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) := by positivity
      linarith
  · have hiff : ∀ b, rStageB W k b ↔
        b < rY W k + rE W (k - 1) ∨
        rG W k b = 0 ∨
        (b + 1) % rP W (rM k) ≤ 2 * k ∨
        ∃ i < rT k - 1, rDigit W (rM k + i) b = 0 := by
      intro b; unfold rStageB; simp only [hpow, ↓reduceIte]
    have hG := card_filter_Ico_periodic (P := rT k * rP W (k - 1)) (c := rP W (k - 1))
      (L := L) (R := R) (fun b => rG W k b = 0)
      (Nat.mul_pos (rT_pos (by omega)) (rP_pos W (k - 1)))
      (fun q => card_rG_block hk) hLR
    have hGratio : ((R - L : ℕ) : ℝ) * (rP W (k - 1) : ℝ) /
        ((rT k * rP W (k - 1) : ℕ) : ℝ) = ((R - L : ℕ) : ℝ) / (rT k : ℝ) := by
      rw [Nat.cast_mul]
      have hPne : (rP W (k - 1) : ℝ) ≠ 0 := by linarith
      field_simp
    rw [hGratio] at hG
    constructor
    · have hsub : S.filter (fun b => rG W k b = 0) ⊆ S.filter (fun b => rStageB W k b) := by
        intro b hb
        simp only [Finset.mem_filter] at hb ⊢
        exact ⟨hb.1, (hiff b).2 (Or.inr (Or.inl hb.2))⟩
      have hcard : ((S.filter (fun b => rG W k b = 0)).card : ℝ) ≤
          ((S.filter (fun b => rStageB W k b)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hdiv : ((R - L : ℕ) : ℝ) / (k : ℝ) ≤ ((R - L : ℕ) : ℝ) / (rT k : ℝ) :=
        div_le_div_of_nonneg_left hRLnn htpos htk
      linarith [hG.1]
    · set B1 := Finset.Ico (rY W k) (rY W k + rE W (k - 1))
      set B2 := S.filter (fun b => rG W k b = 0)
      set B3 := S.filter (fun b => (b + 1) % rP W (rM k) ≤ 2 * k)
      set B4 := (Finset.range (rT k - 1)).biUnion
        (fun i => S.filter (fun b => rDigit W (rM k + i) b = 0))
      have hsub : S.filter (fun b => rStageB W k b) ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico, Finset.mem_biUnion,
          Finset.mem_range, S, B1, B2, B3, B4] at hb ⊢
        rcases (hiff b).1 hb.2 with h1 | h2 | h3 | ⟨i, hi, h4⟩
        · left; left; left; exact ⟨by omega, h1⟩
        · left; left; right; exact ⟨hb.1, h2⟩
        · left; right; exact ⟨hb.1, h3⟩
        · right; exact ⟨i, hi, hb.1, h4⟩
      have hcard_nat : (S.filter (fun b => rStageB W k b)).card ≤
          B1.card + B2.card + B3.card +
          ∑ i ∈ Finset.range (rT k - 1),
            (S.filter (fun b => rDigit W (rM k + i) b = 0)).card := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (B1 ∪ B2 ∪ B3) B4
        have h3 := Finset.card_union_le (B1 ∪ B2) B3
        have h4 := Finset.card_union_le B1 B2
        have h5 : B4.card ≤ ∑ i ∈ Finset.range (rT k - 1),
            (S.filter (fun b => rDigit W (rM k + i) b = 0)).card :=
          Finset.card_biUnion_le (s := Finset.range (rT k - 1))
            (t := fun i => S.filter (fun b => rDigit W (rM k + i) b = 0))
        omega
      have hB1 : (B1.card : ℝ) ≤ 3 * (rP W (k - 1) : ℝ) := by
        have : B1.card = rE W (k - 1) := by simp [B1]
        rw [this]
        exact_mod_cast rE_le_three_mul_rP W (k - 1)
      have hB3 : (B3.card : ℝ) ≤ ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) + (rP W (k - 1) : ℝ) := by
        have hbd := boundary_bound W hk
        have hd_le : 2 * k + 1 ≤ rP W (rM k) := by nlinarith
        have hper := (card_filter_Ico_periodic (P := rP W (rM k)) (c := 2 * k + 1)
          (L := L) (R := R) (fun b => (b + 1) % rP W (rM k) ≤ 2 * k)
          (rP_pos W (rM k)) (fun q => card_mod_le_block hd_le) hLR).2
        have hfrac : ((R - L : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) / (rP W (rM k) : ℝ) ≤
            ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) := by
          have hPM_pos : (0 : ℝ) < (rP W (rM k) : ℝ) := by exact_mod_cast rP_pos W (rM k)
          have hbdR : ((2 * k + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 ≤ (rP W (rM k) : ℝ) := by
            exact_mod_cast hbd
          rw [div_le_div_iff₀ hPM_pos (by positivity)]
          nlinarith
        have h2c : 2 * ((2 * k + 1 : ℕ) : ℝ) ≤ (rP W (k - 1) : ℝ) := by
          have h1 : 2 * (2 * k + 1) ≤ 64 * (k - 1) := by omega
          have h2 : k - 1 ≤ rP W (k - 2) := by
            have := rP_ge_id W (k - 2)
            omega
          have h3 : rP W (k - 1) = rQ W (k - 2) * rP W (k - 2) := by
            have : k - 1 = (k - 2) + 1 := by omega
            conv_lhs => rw [this, rP_succ]
          have h4 := rQ_ge_64 W (k - 2)
          have : 2 * (2 * k + 1) ≤ rP W (k - 1) := by nlinarith
          exact_mod_cast this
        linarith
      have hB4 : (∑ i ∈ Finset.range (rT k - 1),
            ((S.filter (fun b => rDigit W (rM k + i) b = 0)).card : ℝ)) ≤
          ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) + 2 * (rP W (k - 1) : ℝ) := by
        have hterm : ∀ i ∈ Finset.range (rT k - 1),
            ((S.filter (fun b => rDigit W (rM k + i) b = 0)).card : ℝ) ≤
            ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (rP W (k - 2) : ℝ) := by
          intro i hi
          have hi' : i < rT k - 1 := Finset.mem_range.1 hi
          set j := rM k + i
          have hper := (card_filter_Ico_periodic (P := rP W (j + 1)) (c := rP W j)
            (L := L) (R := R) (fun b => rDigit W j b = 0)
            (rP_pos W (j + 1)) (fun q => card_rDigit_zero_block W j q) hLR).2
          have hsimp : ((R - L : ℕ) : ℝ) * (rP W j : ℝ) / (rP W (j + 1) : ℝ) =
              ((R - L : ℕ) : ℝ) / (rQ W j : ℝ) := by
            rw [rP_succ, Nat.cast_mul]
            have hPj : (rP W j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (rP_pos W j)
            field_simp
          rw [hsimp] at hper
          have hQlb : (k : ℝ) ^ 3 ≤ (rQ W j : ℝ) := by
            exact_mod_cast k_cube_le_rQ W (k := k) (j := j) (by omega)
          have hdiv : ((R - L : ℕ) : ℝ) / (rQ W j : ℝ) ≤ ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) :=
            div_le_div_of_nonneg_left hRLnn (by positivity) hQlb
          have hPle : (rP W j : ℝ) ≤ (rP W (k - 2) : ℝ) := by
            have hadd := rM_add_rT (by omega : 4 ≤ k)
            exact_mod_cast (rP_strictMono W).monotone (show j ≤ k - 2 by omega)
          linarith
        have hsum_le : (∑ i ∈ Finset.range (rT k - 1),
              ((S.filter (fun b => rDigit W (rM k + i) b = 0)).card : ℝ)) ≤
            (k : ℝ) * (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (rP W (k - 2) : ℝ)) := by
          calc ∑ i ∈ Finset.range (rT k - 1),
                  ((S.filter (fun b => rDigit W (rM k + i) b = 0)).card : ℝ)
              ≤ ∑ _i ∈ Finset.range (rT k - 1),
                  (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (rP W (k - 2) : ℝ)) :=
                Finset.sum_le_sum hterm
            _ = ((rT k - 1 : ℕ) : ℝ) *
                  (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (rP W (k - 2) : ℝ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ (k : ℝ) * (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (rP W (k - 2) : ℝ)) := by
                have : ((rT k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
                  have : rT k - 1 ≤ k := by unfold rT; omega
                  exact_mod_cast this
                exact mul_le_mul_of_nonneg_right this (by positivity)
        have hkmul : (k : ℝ) * (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3)) =
            ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) := by
          field_simp
        have hkP : (k : ℝ) * (rP W (k - 2) : ℝ) ≤ (rP W (k - 1) : ℝ) := by
          have h1 : k ≤ rQ W (k - 2) := by
            have := rQ_ge_pow6 W (k - 2)
            have : k ≤ (k - 2 + 4) ^ 6 := by
              calc k ≤ k + 2 := by omega
                _ = (k + 2) ^ 1 := (pow_one _).symm
                _ ≤ (k + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
                _ = (k - 2 + 4) ^ 6 := by congr 1; omega
            omega
          have h2 : rP W (k - 1) = rQ W (k - 2) * rP W (k - 2) := by
            have : k - 1 = (k - 2) + 1 := by omega
            conv_lhs => rw [this, rP_succ]
          have : k * rP W (k - 2) ≤ rP W (k - 1) := by
            rw [h2]; exact Nat.mul_le_mul_right _ h1
          exact_mod_cast this
        linarith [show (k : ℝ) * (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (rP W (k - 2) : ℝ)) =
          ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) + 2 * ((k : ℝ) * (rP W (k - 2) : ℝ)) by
          rw [mul_add, hkmul]; ring]
      have hcast : ((S.filter (fun b => rStageB W k b)).card : ℝ) ≤
          (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) +
          ∑ i ∈ Finset.range (rT k - 1),
            ((S.filter (fun b => rDigit W (rM k + i) b = 0)).card : ℝ) := by
        exact_mod_cast hcard_nat
      have h2div : ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) + ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) =
          2 * ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 2) := by ring
      linarith [hG.2]

private lemma mem_ruzsaB_iff_rStageB {W : ℕ → ℕ} {k b : ℕ} (hk : 16 ≤ k)
    (hb1 : rY W k ≤ b) (hb2 : b < rY W (k + 1)) :
    b ∈ ruzsaB W ↔ rStageB W k b := by
  constructor
  · rintro ⟨k', hk', h1, h2, hs⟩
    have heq : k' = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : rY W (k' + 1) ≤ rY W k := rY_mono_ge W (by omega) (by omega)
        omega
      · have : rY W (k + 1) ≤ rY W k' := rY_mono_ge W (by omega) (by omega)
        omega
    subst heq
    exact hs
  · intro hs
    exact ⟨k, hk, hb1, hb2, hs⟩

open Classical in
private lemma counting_ruzsaB_eq_Ico (W : ℕ → ℕ) (x : ℕ) :
    counting (ruzsaB W) x = ((Finset.Ico 1 (x + 1)).filter (fun b => b ∈ ruzsaB W)).card := by
  unfold counting
  have heq : ruzsaB W ∩ Set.Icc 1 x =
      ↑((Finset.Ico 1 (x + 1)).filter (fun b => b ∈ ruzsaB W)) := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨hb, h1, h2⟩ => ⟨⟨h1, by omega⟩, hb⟩, fun ⟨⟨h1, h2⟩, hb⟩ => ⟨hb, h1, by omega⟩⟩
  rw [heq, Set.ncard_coe_finset]

private lemma counting_ruzsaA {W : ℕ → ℕ} {k x : ℕ} (hk : 1 ≤ k)
    (hx1 : rE W (k - 1) ≤ x) (hx2 : x < rE W k) :
    counting (ruzsaA W) x = k := by
  unfold counting ruzsaA
  have heq : Set.range (rE W) ∩ Set.Icc 1 x = ↑((Finset.range k).image (rE W)) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Icc, Finset.mem_coe, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨j, rfl⟩, _, hjx⟩
      refine ⟨j, ?_, rfl⟩
      by_contra hge
      have : rE W k ≤ rE W j := (rE_strictMono W).monotone (by omega)
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, rfl⟩, rE_pos W j, ?_⟩
      exact le_trans ((rE_strictMono W).monotone (by omega : j ≤ k - 1)) hx1
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ (rE_strictMono W).injective,
    Finset.card_range]

open Classical in
private lemma ruzsa_ratio_bounds {W : ℕ → ℕ} {k x : ℕ} (hk : 18 ≤ k)
    (hx1 : rE W (k - 1) ≤ x) (hx2 : x < rE W k) :
    1 - 6 / (k : ℝ) ≤ ((k : ℝ) * (counting (ruzsaB W) x : ℝ)) / (x : ℝ) ∧
    ((k : ℝ) * (counting (ruzsaB W) x : ℝ)) / (x : ℝ) ≤
      (k : ℝ) / (rT (k - 1) : ℝ) + 22 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast lt_of_lt_of_le (rE_pos W (k - 1)) hx1
  have hk18 : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hYprev_le : rY W (k - 1) * k ^ 4 ≤ rP W (k - 1) := by
    unfold rY
    have h1 : k - 1 = (k - 2) + 1 := by omega
    have h2 : k - 1 - 1 = k - 2 := by omega
    rw [h2]
    conv_rhs => rw [h1, rP_succ]
    have hQ := rQ_ge_pow6 W (k - 2)
    have h3 : k - 2 + 4 = k + 2 := by omega
    rw [h3] at hQ
    have hpoly : (k - 1) ^ 2 * k ^ 4 ≤ (k + 2) ^ 6 := by
      have hlt : k - 1 ≤ k + 2 := by omega
      have hlt2 : k ≤ k + 2 := by omega
      calc (k - 1) ^ 2 * k ^ 4 ≤ (k + 2) ^ 2 * (k + 2) ^ 4 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hlt 2) (Nat.pow_le_pow_left hlt2 4)
        _ = (k + 2) ^ 6 := by ring
    calc (k - 1) ^ 2 * rP W (k - 2) * k ^ 4
        = ((k - 1) ^ 2 * k ^ 4) * rP W (k - 2) := by ring
      _ ≤ (k + 2) ^ 6 * rP W (k - 2) := Nat.mul_le_mul_right _ hpoly
      _ ≤ rQ W (k - 2) * rP W (k - 2) := Nat.mul_le_mul_right _ hQ
  have hPprev_le : rP W (k - 2) * k ^ 6 ≤ rP W (k - 1) := by
    have h1 : k - 1 = (k - 2) + 1 := by omega
    conv_rhs => rw [h1, rP_succ]
    have hQ := rQ_ge_pow6 W (k - 2)
    have hpoly : k ^ 6 ≤ (k - 2 + 4) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    calc rP W (k - 2) * k ^ 6 = k ^ 6 * rP W (k - 2) := mul_comm _ _
      _ ≤ (k - 2 + 4) ^ 6 * rP W (k - 2) := Nat.mul_le_mul_right _ hpoly
      _ ≤ rQ W (k - 2) * rP W (k - 2) := Nat.mul_le_mul_right _ hQ
  have hPx : rP W (k - 1) ≤ x := le_trans (rE_ge_rP W (k - 1)) hx1
  have hYprev_div : (rY W (k - 1) : ℝ) ≤ (x : ℝ) / (k : ℝ) ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast le_trans hYprev_le hPx
  have hPprev_div : (rP W (k - 2) : ℝ) ≤ (x : ℝ) / (k : ℝ) ^ 6 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast le_trans hPprev_le hPx
  have hYprev_pos : 1 ≤ rY W (k - 1) := by
    unfold rY
    have hP1 := rP_pos W (k - 1 - 1)
    have hk2 : 1 ≤ (k - 1) ^ 2 := by
      have : 1 ≤ k - 1 := by omega
      nlinarith
    nlinarith
  have hYprev_lt_x : rY W (k - 1) ≤ x := by
    have h1 := rY_add_rE_lt_rP W (by omega : 1 ≤ k - 1)
    have h2 : rY W (k - 1) < rP W (k - 1) := by omega
    omega
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have h2sq : (k : ℝ) ^ 2 ≤ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 := by rw [hkm1_cast]; nlinarith
  have hk_div_sq : (k : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 ≤ 2 / (k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hkpos]
    nlinarith
  have hinv_k4 : (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 4) / (x : ℝ) ≤ 1 / (k : ℝ) := by
    have h1 : (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 4) / (x : ℝ) = 1 / (k : ℝ) ^ 3 := by field_simp
    rw [h1, div_le_div_iff₀ (by positivity) hkpos]
    nlinarith
  have hinv_k6 : (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) / (x : ℝ) ≤ 1 / (k : ℝ) := by
    have h1 : (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) / (x : ℝ) = 1 / (k : ℝ) ^ 5 := by field_simp
    rw [h1, div_le_div_iff₀ (by positivity) hkpos]
    have h2 : (k : ℝ) ≤ (k : ℝ) ^ 5 := by
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  by_cases hxY : x < rY W k
  · -- Case 1: rE W (k - 1) ≤ x < rY W k (all of [rY W (k - 1), x + 1) is in stage k - 1)
    have hstage_eq : (Finset.Ico (rY W (k - 1)) (x + 1)).filter (fun b => b ∈ ruzsaB W) =
        (Finset.Ico (rY W (k - 1)) (x + 1)).filter (fun b => rStageB W (k - 1) b) := by
      refine Finset.filter_congr fun b hb => ?_
      simp only [Finset.mem_Ico] at hb
      have hksub : k - 1 + 1 = k := by omega
      exact mem_ruzsaB_iff_rStageB (by omega) hb.1 (by rw [hksub]; omega)
    have hbnds := card_rStageB_Ico_bounds (W := W) (k := k - 1) (L := rY W (k - 1)) (R := x + 1)
      (by omega) le_rfl (by omega)
    have hsub_len : ((x + 1 - rY W (k - 1) : ℕ) : ℝ) = (x : ℝ) + 1 - (rY W (k - 1) : ℝ) := by
      rw [Nat.cast_sub (by omega : rY W (k - 1) ≤ x + 1), Nat.cast_add, Nat.cast_one]
    have hlen_le_x : ((x + 1 - rY W (k - 1) : ℕ) : ℝ) ≤ (x : ℝ) := by
      have : x + 1 - rY W (k - 1) ≤ x := by omega
      exact_mod_cast this
    have hPsub : k - 1 - 1 = k - 2 := by omega
    rw [hPsub] at hbnds
    constructor
    · have hsub : (Finset.Ico (rY W (k - 1)) (x + 1)).filter (fun b => b ∈ ruzsaB W) ⊆
          (Finset.Ico 1 (x + 1)).filter (fun b => b ∈ ruzsaB W) :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left hYprev_pos)
      have hB_ge : (((Finset.Ico (rY W (k - 1)) (x + 1)).filter
            (fun b => rStageB W (k - 1) b)).card : ℝ) ≤ (counting (ruzsaB W) x : ℝ) := by
        rw [counting_ruzsaB_eq_Ico, ← hstage_eq]
        exact_mod_cast Finset.card_le_card hsub
      have hdiv_mono : ((x + 1 - rY W (k - 1) : ℕ) : ℝ) / (k : ℝ) ≤
          ((x + 1 - rY W (k - 1) : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hkm1_pos (by rw [hkm1_cast]; linarith)
      have hB_ge2 : ((x : ℝ) - (rY W (k - 1) : ℝ)) / (k : ℝ) - 2 * (rP W (k - 2) : ℝ) ≤
          (counting (ruzsaB W) x : ℝ) := by
        have h1 : ((x : ℝ) - (rY W (k - 1) : ℝ)) / (k : ℝ) ≤
            ((x + 1 - rY W (k - 1) : ℕ) : ℝ) / (k : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hkpos)
          linarith only [hsub_len]
        linarith only [h1, hdiv_mono, hbnds.1, hB_ge]
      have hmul := mul_le_mul_of_nonneg_left hB_ge2 (le_of_lt hkpos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hxpos)
      have hLHS : (k : ℝ) * (((x : ℝ) - (rY W (k - 1) : ℝ)) / (k : ℝ) - 2 * (rP W (k - 2) : ℝ)) /
          (x : ℝ) = 1 - (rY W (k - 1) : ℝ) / (x : ℝ) - 2 * ((k : ℝ) * (rP W (k - 2) : ℝ) / (x : ℝ)) := by
        field_simp
      have hr1 : (rY W (k - 1) : ℝ) / (x : ℝ) ≤ 1 / (k : ℝ) := by
        have h1 : (rY W (k - 1) : ℝ) / (x : ℝ) ≤ ((x : ℝ) / (k : ℝ) ^ 4) / (x : ℝ) :=
          div_le_div_of_nonneg_right hYprev_div (le_of_lt hxpos)
        have h2 : ((x : ℝ) / (k : ℝ) ^ 4) / (x : ℝ) = 1 / (k : ℝ) ^ 4 := by field_simp
        have h3 : 1 / (k : ℝ) ^ 4 ≤ 1 / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hkpos]
          have : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
            calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hk18]) (by norm_num)
          linarith only [this]
        linarith only [h1, h2, h3]
      have hr2 : (k : ℝ) * (rP W (k - 2) : ℝ) / (x : ℝ) ≤ 1 / (k : ℝ) := by
        have h1 : (k : ℝ) * (rP W (k - 2) : ℝ) / (x : ℝ) ≤
            (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) / (x : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPprev_div (le_of_lt hkpos))
            (le_of_lt hxpos)
        linarith only [h1, hinv_k6]
      have h6 : (6 : ℝ) / (k : ℝ) = 6 * (1 / (k : ℝ)) := by ring
      have h1pos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith only [hdiv, hLHS, hr1, hr2, h6, h1pos]
    · have hunion : Finset.Ico 1 (x + 1) =
          Finset.Ico 1 (rY W (k - 1)) ∪ Finset.Ico (rY W (k - 1)) (x + 1) :=
        (Finset.Ico_union_Ico_eq_Ico hYprev_pos (by omega)).symm
      have hB_le : (counting (ruzsaB W) x : ℝ) ≤
          (rY W (k - 1) : ℝ) +
          (((Finset.Ico (rY W (k - 1)) (x + 1)).filter
            (fun b => rStageB W (k - 1) b)).card : ℝ) := by
        rw [counting_ruzsaB_eq_Ico, hunion, Finset.filter_union, ← hstage_eq]
        have h1 := Finset.card_union_le
          ((Finset.Ico 1 (rY W (k - 1))).filter (fun b => b ∈ ruzsaB W))
          ((Finset.Ico (rY W (k - 1)) (x + 1)).filter (fun b => b ∈ ruzsaB W))
        have h2 : ((Finset.Ico 1 (rY W (k - 1))).filter (fun b => b ∈ ruzsaB W)).card ≤
            rY W (k - 1) := by
          calc ((Finset.Ico 1 (rY W (k - 1))).filter (fun b => b ∈ ruzsaB W)).card
              ≤ (Finset.Ico 1 (rY W (k - 1))).card := Finset.card_filter_le _ _
            _ ≤ rY W (k - 1) := by rw [Nat.card_Ico]; omega
        exact_mod_cast le_trans h1 (Nat.add_le_add_right h2 _)
      have ht_prev_pos : (0 : ℝ) < (rT (k - 1) : ℝ) := by
        exact_mod_cast rT_pos (by omega)
      have hB_le2 : (counting (ruzsaB W) x : ℝ) ≤
          (x : ℝ) / (rT (k - 1) : ℝ) + 2 * (x : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 +
          (x : ℝ) / (k : ℝ) ^ 4 + 8 * ((x : ℝ) / (k : ℝ) ^ 6) := by
        have h1 : ((x + 1 - rY W (k - 1) : ℕ) : ℝ) / (rT (k - 1) : ℝ) ≤
            (x : ℝ) / (rT (k - 1) : ℝ) :=
          div_le_div_of_nonneg_right hlen_le_x (le_of_lt ht_prev_pos)
        have h2 : 2 * ((x + 1 - rY W (k - 1) : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 ≤
            2 * (x : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith only [hlen_le_x]) (by positivity)
        linarith only [hB_le, hbnds.2, hYprev_div, hPprev_div, h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hB_le2 (le_of_lt hkpos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hxpos)
      have hRHS : (k : ℝ) * ((x : ℝ) / (rT (k - 1) : ℝ) + 2 * (x : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 +
            (x : ℝ) / (k : ℝ) ^ 4 + 8 * ((x : ℝ) / (k : ℝ) ^ 6)) / (x : ℝ) =
          (k : ℝ) / (rT (k - 1) : ℝ) + 2 * ((k : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2) +
          (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 4) / (x : ℝ) +
          8 * ((k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) / (x : ℝ)) := by
        field_simp
      have h2k : (2 : ℝ) / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
      have h22k : (22 : ℝ) / (k : ℝ) = 22 * (1 / (k : ℝ)) := by ring
      have h1pos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith only [hdiv, hRHS, hk_div_sq, hinv_k4, hinv_k6, h2k, h22k, h1pos]
  · -- Case 2: rY W k ≤ x < rE W k (split [1, x + 1) at rY W (k - 1) and rY W k)
    have hYx : rY W k ≤ x := by omega
    have hPcurr_div : (rP W (k - 1) : ℝ) ≤ (x : ℝ) / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : rP W (k - 1) * k ^ 2 = rY W k := by unfold rY; ring
      exact_mod_cast (show rP W (k - 1) * k ^ 2 ≤ x by omega)
    have hYprev_lt_Yk : rY W (k - 1) ≤ rY W k := by
      have h1 := rY_lt_succ W (by omega : 1 ≤ k - 1)
      rw [show k - 1 + 1 = k by omega] at h1
      exact le_of_lt h1
    have hx_lt_Ysucc : x + 1 ≤ rY W (k + 1) := by
      have := rE_lt_rY_succ W (by omega : 1 ≤ k)
      omega
    have hstage1_eq : (Finset.Ico (rY W (k - 1)) (rY W k)).filter (fun b => b ∈ ruzsaB W) =
        (Finset.Ico (rY W (k - 1)) (rY W k)).filter (fun b => rStageB W (k - 1) b) := by
      refine Finset.filter_congr fun b hb => ?_
      simp only [Finset.mem_Ico] at hb
      have hksub : k - 1 + 1 = k := by omega
      exact mem_ruzsaB_iff_rStageB (by omega) hb.1 (by rw [hksub]; omega)
    have hstage2_eq : (Finset.Ico (rY W k) (x + 1)).filter (fun b => b ∈ ruzsaB W) =
        (Finset.Ico (rY W k) (x + 1)).filter (fun b => rStageB W k b) := by
      refine Finset.filter_congr fun b hb => ?_
      simp only [Finset.mem_Ico] at hb
      exact mem_ruzsaB_iff_rStageB (by omega) hb.1 (by omega)
    have hb1 := card_rStageB_Ico_bounds (W := W) (k := k - 1) (L := rY W (k - 1)) (R := rY W k)
      (by omega) le_rfl hYprev_lt_Yk
    have hb2 := card_rStageB_Ico_bounds (W := W) (k := k) (L := rY W k) (R := x + 1)
      (by omega) le_rfl (by omega)
    have hPsub : k - 1 - 1 = k - 2 := by omega
    rw [hPsub] at hb1
    set L1 : ℕ := rY W k - rY W (k - 1)
    set L2 : ℕ := x + 1 - rY W k
    have hLsum : (L1 : ℝ) + (L2 : ℝ) = (x : ℝ) + 1 - (rY W (k - 1) : ℝ) := by
      have : L1 + L2 = x + 1 - rY W (k - 1) := by omega
      have hcast : ((L1 + L2 : ℕ) : ℝ) = ((x + 1 - rY W (k - 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_add, Nat.cast_sub (by omega : rY W (k - 1) ≤ x + 1), Nat.cast_add, Nat.cast_one]
        at hcast
      exact hcast
    have hLsum_le : (L1 : ℝ) + (L2 : ℝ) ≤ (x : ℝ) := by
      have : (1 : ℝ) ≤ (rY W (k - 1) : ℝ) := by exact_mod_cast hYprev_pos
      linarith only [hLsum, this]
    have hdisj12 : Disjoint (Finset.Ico (rY W (k - 1)) (rY W k))
        (Finset.Ico (rY W k) (x + 1)) := by
      rw [Finset.disjoint_left]
      intro b h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega
    have hunion12 : Finset.Ico (rY W (k - 1)) (x + 1) =
        Finset.Ico (rY W (k - 1)) (rY W k) ∪ Finset.Ico (rY W k) (x + 1) :=
      (Finset.Ico_union_Ico_eq_Ico hYprev_lt_Yk (by omega)).symm
    have hP2_le_P1 : (rP W (k - 2) : ℝ) ≤ (rP W (k - 1) : ℝ) := by
      exact_mod_cast (rP_strictMono W).monotone (show k - 2 ≤ k - 1 by omega)
    have hinv_k2 : (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 2) / (x : ℝ) = 1 / (k : ℝ) := by field_simp
    constructor
    · have hsub : (Finset.Ico (rY W (k - 1)) (x + 1)).filter (fun b => b ∈ ruzsaB W) ⊆
          (Finset.Ico 1 (x + 1)).filter (fun b => b ∈ ruzsaB W) :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left hYprev_pos)
      have hB_ge : (((Finset.Ico (rY W (k - 1)) (rY W k)).filter
            (fun b => rStageB W (k - 1) b)).card : ℝ) +
          (((Finset.Ico (rY W k) (x + 1)).filter
            (fun b => rStageB W k b)).card : ℝ) ≤ (counting (ruzsaB W) x : ℝ) := by
        rw [counting_ruzsaB_eq_Ico, ← hstage1_eq, ← hstage2_eq]
        have hcard := Finset.card_le_card hsub
        rw [hunion12, Finset.filter_union,
          Finset.card_union_of_disjoint
            (hdisj12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at hcard
        exact_mod_cast hcard
      have hL1_div : (L1 : ℝ) / (k : ℝ) ≤ (L1 : ℝ) / ((k - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L1) hkm1_pos (by rw [hkm1_cast]; linarith only)
      have hB_ge2 : ((x : ℝ) - (rY W (k - 1) : ℝ)) / (k : ℝ) - 4 * (rP W (k - 1) : ℝ) ≤
          (counting (ruzsaB W) x : ℝ) := by
        have h1 : ((x : ℝ) - (rY W (k - 1) : ℝ)) / (k : ℝ) ≤
            (L1 : ℝ) / (k : ℝ) + (L2 : ℝ) / (k : ℝ) := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (le_of_lt hkpos)
          linarith only [hLsum]
        linarith only [h1, hL1_div, hb1.1, hb2.1, hB_ge, hP2_le_P1]
      have hmul := mul_le_mul_of_nonneg_left hB_ge2 (le_of_lt hkpos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hxpos)
      have hLHS : (k : ℝ) * (((x : ℝ) - (rY W (k - 1) : ℝ)) / (k : ℝ) - 4 * (rP W (k - 1) : ℝ)) /
          (x : ℝ) = 1 - (rY W (k - 1) : ℝ) / (x : ℝ) -
            4 * ((k : ℝ) * (rP W (k - 1) : ℝ) / (x : ℝ)) := by
        field_simp
      have hr1 : (rY W (k - 1) : ℝ) / (x : ℝ) ≤ 1 / (k : ℝ) := by
        have h1 : (rY W (k - 1) : ℝ) / (x : ℝ) ≤ ((x : ℝ) / (k : ℝ) ^ 4) / (x : ℝ) :=
          div_le_div_of_nonneg_right hYprev_div (le_of_lt hxpos)
        have h2 : ((x : ℝ) / (k : ℝ) ^ 4) / (x : ℝ) = 1 / (k : ℝ) ^ 4 := by field_simp
        have h3 : 1 / (k : ℝ) ^ 4 ≤ 1 / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hkpos]
          have : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
            calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hk18]) (by norm_num)
          linarith only [this]
        linarith only [h1, h2, h3]
      have hr2 : (k : ℝ) * (rP W (k - 1) : ℝ) / (x : ℝ) ≤ 1 / (k : ℝ) := by
        have h1 : (k : ℝ) * (rP W (k - 1) : ℝ) / (x : ℝ) ≤
            (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 2) / (x : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPcurr_div (le_of_lt hkpos))
            (le_of_lt hxpos)
        linarith only [h1, hinv_k2]
      have h6 : (6 : ℝ) / (k : ℝ) = 6 * (1 / (k : ℝ)) := by ring
      have h1pos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith only [hdiv, hLHS, hr1, hr2, h6, h1pos]
    · have hunion : Finset.Ico 1 (x + 1) =
          Finset.Ico 1 (rY W (k - 1)) ∪ Finset.Ico (rY W (k - 1)) (x + 1) :=
        (Finset.Ico_union_Ico_eq_Ico hYprev_pos (by omega)).symm
      have hB_le : (counting (ruzsaB W) x : ℝ) ≤
          (rY W (k - 1) : ℝ) +
          (((Finset.Ico (rY W (k - 1)) (rY W k)).filter
            (fun b => rStageB W (k - 1) b)).card : ℝ) +
          (((Finset.Ico (rY W k) (x + 1)).filter
            (fun b => rStageB W k b)).card : ℝ) := by
        rw [counting_ruzsaB_eq_Ico, hunion, Finset.filter_union, hunion12, Finset.filter_union,
          ← hstage1_eq, ← hstage2_eq]
        have h1 := Finset.card_union_le
          ((Finset.Ico 1 (rY W (k - 1))).filter (fun b => b ∈ ruzsaB W))
          (((Finset.Ico (rY W (k - 1)) (rY W k)).filter (fun b => b ∈ ruzsaB W)) ∪
            ((Finset.Ico (rY W k) (x + 1)).filter (fun b => b ∈ ruzsaB W)))
        have h2 := Finset.card_union_le
          ((Finset.Ico (rY W (k - 1)) (rY W k)).filter (fun b => b ∈ ruzsaB W))
          ((Finset.Ico (rY W k) (x + 1)).filter (fun b => b ∈ ruzsaB W))
        have h3 : ((Finset.Ico 1 (rY W (k - 1))).filter (fun b => b ∈ ruzsaB W)).card ≤
            rY W (k - 1) := by
          calc ((Finset.Ico 1 (rY W (k - 1))).filter (fun b => b ∈ ruzsaB W)).card
              ≤ (Finset.Ico 1 (rY W (k - 1))).card := Finset.card_filter_le _ _
            _ ≤ rY W (k - 1) := by rw [Nat.card_Ico]; omega
        have htot : ((Finset.Ico 1 (rY W (k - 1))).filter (fun b => b ∈ ruzsaB W) ∪
            ((Finset.Ico (rY W (k - 1)) (rY W k)).filter (fun b => b ∈ ruzsaB W) ∪
              (Finset.Ico (rY W k) (x + 1)).filter (fun b => b ∈ ruzsaB W))).card ≤
            rY W (k - 1) +
            ((Finset.Ico (rY W (k - 1)) (rY W k)).filter (fun b => b ∈ ruzsaB W)).card +
            ((Finset.Ico (rY W k) (x + 1)).filter (fun b => b ∈ ruzsaB W)).card := by omega
        exact_mod_cast htot
      have ht_prev_pos : (0 : ℝ) < (rT (k - 1) : ℝ) := by exact_mod_cast rT_pos (by omega)
      have ht_le : (rT (k - 1) : ℝ) ≤ (rT k : ℝ) := by
        exact_mod_cast rT_mono (show k - 1 ≤ k by omega)
      have hT_comb : (L1 : ℝ) / (rT (k - 1) : ℝ) + (L2 : ℝ) / (rT k : ℝ) ≤
          (x : ℝ) / (rT (k - 1) : ℝ) := by
        have h2 : (L2 : ℝ) / (rT k : ℝ) ≤ (L2 : ℝ) / (rT (k - 1) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg L2) ht_prev_pos ht_le
        calc (L1 : ℝ) / (rT (k - 1) : ℝ) + (L2 : ℝ) / (rT k : ℝ)
            ≤ (L1 : ℝ) / (rT (k - 1) : ℝ) + (L2 : ℝ) / (rT (k - 1) : ℝ) := by linarith only [h2]
          _ = ((L1 : ℝ) + (L2 : ℝ)) / (rT (k - 1) : ℝ) := (add_div _ _ _).symm
          _ ≤ (x : ℝ) / (rT (k - 1) : ℝ) :=
              div_le_div_of_nonneg_right hLsum_le (le_of_lt ht_prev_pos)
      have hsq_comb : 2 * (L1 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 + 2 * (L2 : ℝ) / (k : ℝ) ^ 2 ≤
          2 * (x : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 := by
        have hsq_le : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
          rw [hkm1_cast]; nlinarith only [hk18]
        have h2 : 2 * (L2 : ℝ) / (k : ℝ) ^ 2 ≤ 2 * (L2 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le
        calc 2 * (L1 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 + 2 * (L2 : ℝ) / (k : ℝ) ^ 2
            ≤ 2 * (L1 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 + 2 * (L2 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 := by
              linarith only [h2]
          _ = 2 * ((L1 : ℝ) + (L2 : ℝ)) / ((k - 1 : ℕ) : ℝ) ^ 2 := by ring
          _ ≤ 2 * (x : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith only [hLsum_le]) (by positivity)
      have hB_le2 : (counting (ruzsaB W) x : ℝ) ≤
          (x : ℝ) / (rT (k - 1) : ℝ) + 2 * (x : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 +
          (x : ℝ) / (k : ℝ) ^ 4 + 16 * ((x : ℝ) / (k : ℝ) ^ 2) := by
        linarith only [hB_le, hb1.2, hb2.2, hYprev_div, hP2_le_P1, hPcurr_div, hT_comb, hsq_comb]
      have hmul := mul_le_mul_of_nonneg_left hB_le2 (le_of_lt hkpos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hxpos)
      have hRHS : (k : ℝ) * ((x : ℝ) / (rT (k - 1) : ℝ) + 2 * (x : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 +
            (x : ℝ) / (k : ℝ) ^ 4 + 16 * ((x : ℝ) / (k : ℝ) ^ 2)) / (x : ℝ) =
          (k : ℝ) / (rT (k - 1) : ℝ) + 2 * ((k : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2) +
          (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 4) / (x : ℝ) +
          16 * ((k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 2) / (x : ℝ)) := by
        field_simp
      have h2k : (2 : ℝ) / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
      have h22k : (22 : ℝ) / (k : ℝ) = 22 * (1 / (k : ℝ)) := by ring
      have h1pos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith only [hdiv, hRHS, hk_div_sq, hinv_k4, hinv_k2, h2k, h22k, h1pos]

private lemma exists_interval_rE (W : ℕ → ℕ) {x : ℕ} (hx : rE W 17 ≤ x) :
    ∃ k ≥ 18, rE W (k - 1) ≤ x ∧ x < rE W k := by
  have htop : ∃ k ≥ 18, x < rE W k := by
    refine ⟨max x 18, le_max_right x 18, ?_⟩
    have h1 := rP_ge_id W (max x 18)
    have h2 := rE_ge_rP W (max x 18)
    omega
  classical
  let k := Nat.find htop
  have hk_spec : k ≥ 18 ∧ x < rE W k := Nat.find_spec htop
  refine ⟨k, hk_spec.1, ?_, hk_spec.2⟩
  by_cases hk18 : k = 18
  · rw [hk18]; exact hx
  · have hprev := Nat.find_min htop (show k - 1 < k by omega)
    push Not at hprev
    exact hprev (by omega)

private lemma ruzsa_tendsto (W : ℕ → ℕ) :
    Tendsto (fun x : ℕ => (counting (ruzsaA W) x * counting (ruzsaB W) x : ℝ) / (x : ℝ))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K0, hK0⟩ := exists_nat_gt (100 / ε)
  set K := max (max 18 (K0 + 1)) 100
  set Ksq := K * K
  refine ⟨rE W Ksq, fun x hx => ?_⟩
  have hK18 : 18 ≤ K := le_trans (le_max_left 18 _) (le_max_left _ _)
  have hK100 : 100 ≤ K := le_max_right _ _
  have hKsq_ge17 : 17 ≤ Ksq := by dsimp only [Ksq]; nlinarith
  have hx17 : rE W 17 ≤ x := le_trans ((rE_strictMono W).monotone hKsq_ge17) hx
  obtain ⟨k, hk18, hk1, hk2⟩ := exists_interval_rE W hx17
  have hk_ge_Ksq : Ksq < k := by
    by_contra hle
    have : rE W k ≤ rE W Ksq := (rE_strictMono W).monotone (by omega)
    omega
  have hcntA : counting (ruzsaA W) x = k := counting_ruzsaA (by omega) hk1 hk2
  obtain ⟨hlo, hhi⟩ := ruzsa_ratio_bounds hk18 hk1 hk2
  rw [hcntA, Real.dist_eq]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK_gt : 100 / ε < (K : ℝ) := by
    have : K0 < K := by
      have : K0 + 1 ≤ K := le_trans (le_max_right 18 (K0 + 1)) (le_max_left _ _)
      omega
    have hK0K : (K0 : ℝ) < (K : ℝ) := by exact_mod_cast this
    linarith
  have h100K : 100 / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hK_pos]
    have h1 := (div_lt_iff₀ hε).1 hK_gt
    linarith
  have hK_le_k : (K : ℝ) ≤ (k : ℝ) := by
    have : K ≤ k := by dsimp only [Ksq] at hk_ge_Ksq; nlinarith
    exact_mod_cast this
  have hlo_eps : 1 - ε < 1 - 6 / (k : ℝ) := by
    have h1 : 6 / (k : ℝ) ≤ 6 / (K : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hK_pos hK_le_k
    have h2 : 6 / (K : ℝ) < 100 / (K : ℝ) := by
      apply div_lt_div_of_pos_right (by norm_num) hK_pos
    linarith
  have hhi_eps : (k : ℝ) / (rT (k - 1) : ℝ) + 22 / (k : ℝ) < 1 + ε := by
    have hrM_sq : rM (k - 1) * rM (k - 1) ≤ k := by
      have : rM (k - 1) * rM (k - 1) ≤ k - 1 := Nat.sqrt_le (k - 1)
      omega
    have hrM_ge1 : 1 ≤ rM (k - 1) := by
      have : 4 ≤ rM (k - 1) := four_le_rM (by omega)
      omega
    have hK_mul_rM : rM (k - 1) * K ≤ k := by
      have hsq : (rM (k - 1) * K) * (rM (k - 1) * K) ≤ k * k := by
        calc (rM (k - 1) * K) * (rM (k - 1) * K)
            = (rM (k - 1) * rM (k - 1)) * (K * K) := by ring
          _ ≤ k * k := Nat.mul_le_mul hrM_sq (le_of_lt hk_ge_Ksq)
      nlinarith
    have hnum_le : ((rM (k - 1) + 1 : ℕ) : ℝ) * (K : ℝ) ≤ 2 * (k : ℝ) := by
      have : (rM (k - 1) + 1) * K ≤ 2 * k := by nlinarith
      exact_mod_cast this
    have hT_eq : (rT (k - 1) : ℝ) = (k : ℝ) - ((rM (k - 1) + 1 : ℕ) : ℝ) := by
      have h1 : rT (k - 1) + (rM (k - 1) + 1) = k := by
        have := rM_add_rT (by omega : 4 ≤ k - 1)
        omega
      have hcast : ((rT (k - 1) + (rM (k - 1) + 1) : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add] at hcast
      linarith
    have hT_pos : (0 : ℝ) < (rT (k - 1) : ℝ) := by exact_mod_cast rT_pos (by omega)
    have hT_half : (k : ℝ) / 2 ≤ (rT (k - 1) : ℝ) := by
      have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 4 ≤ K by omega)
      have h1 : ((rM (k - 1) + 1 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by nlinarith
      linarith
    have hfrac_le : (k : ℝ) / (rT (k - 1) : ℝ) ≤ 1 + 4 / (K : ℝ) := by
      rw [div_le_iff₀ hT_pos]
      have h1 : ((rM (k - 1) + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos]; linarith
      have h2 : 4 / (K : ℝ) * ((k : ℝ) / 2) = 2 * (k : ℝ) / (K : ℝ) := by ring
      have h3 : 4 / (K : ℝ) * ((k : ℝ) / 2) ≤ 4 / (K : ℝ) * (rT (k - 1) : ℝ) :=
        mul_le_mul_of_nonneg_left hT_half (by positivity)
      linarith
    have h22_le : 22 / (k : ℝ) ≤ 22 / (K : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hK_pos hK_le_k
    have h26_lt : 26 / (K : ℝ) < 100 / (K : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hK_pos
    have hadd : 4 / (K : ℝ) + 22 / (K : ℝ) = 26 / (K : ℝ) := by ring
    linarith
  rw [abs_lt]
  constructor <;> linarith

open Classical in
private lemma ruzsa_checkpoint_bound {W : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) :
    let k := 2 ^ m
    let x := rP W k - 1
    counting (ruzsaA W) x = k ∧
    (counting (ruzsaA W) x * counting (ruzsaB W) x : ℝ) - (x : ℝ) ≤
      ((k * (k ^ 2 * rP W (k - 1) + rP W (k - 1) + 2 * k + 2) : ℕ) : ℝ) := by
  intro k x
  have hk16 : 16 ≤ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hY_lt_P : rY W k + rE W (k - 1) < rP W k := rY_add_rE_lt_rP W (by omega)
  have hx1 : rE W (k - 1) ≤ x := by omega
  have hx2 : x < rE W k := by
    have := rE_ge_rP W k
    have := rP_pos W k
    omega
  have hcntA : counting (ruzsaA W) x = k := counting_ruzsaA (by omega) hx1 hx2
  refine ⟨hcntA, ?_⟩
  set C := rY W k + rE W (k - 1)
  have hC_pos : 1 ≤ C := by
    have := rE_pos W (k - 1)
    omega
  have hC_le_x1 : C ≤ x + 1 := by omega
  have hunion : Finset.Ico 1 (x + 1) = Finset.Ico 1 C ∪ Finset.Ico C (x + 1) :=
    (Finset.Ico_union_Ico_eq_Ico hC_pos hC_le_x1).symm
  have htail_sub : (Finset.Ico C (x + 1)).filter (fun b => b ∈ ruzsaB W) ⊆
      (Finset.Ico 1 (x + 1)).filter (fun b => k ∣ b) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ico] at hb ⊢
    obtain ⟨⟨hCb, hbx⟩, hbB⟩ := hb
    have hb_lt_Ysucc : b < rY W (k + 1) := by
      have h1 := rE_ge_rP W k
      have h2 := rE_lt_rY_succ W (by omega : 1 ≤ k)
      omega
    have hst : rStageB W k b := (mem_ruzsaB_iff_rStageB hk16 (by omega) hb_lt_Ysucc).1 hbB
    unfold rStageB at hst
    have hkpow : rIsPow2 k := rIsPow2_pow_two m
    simp only [hkpow, ↓reduceIte] at hst
    refine ⟨⟨by omega, hbx⟩, ?_⟩
    rcases hst with hlt | hdvd
    · omega
    · exact hdvd
  have hdvd_card : ((Finset.Ico 1 (x + 1)).filter (fun b => k ∣ b)).card ≤ x / k := by
    have hsub : (Finset.Ico 1 (x + 1)).filter (fun b => k ∣ b) ⊆
        (Finset.Icc 1 (x / k)).image (fun q => q * k) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc] at hb ⊢
      obtain ⟨⟨hb1, hbx⟩, ⟨q, rfl⟩⟩ := hb
      refine ⟨q, ⟨?_, ?_⟩, mul_comm q k⟩
      · by_contra h0
        have : q = 0 := by omega
        subst this; omega
      · rw [Nat.le_div_iff_mul_le (by omega)]
        linarith
    calc ((Finset.Ico 1 (x + 1)).filter (fun b => k ∣ b)).card
        ≤ ((Finset.Icc 1 (x / k)).image (fun q => q * k)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (x / k)).card := Finset.card_image_le
      _ = x / k := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hB_le : counting (ruzsaB W) x ≤ C + x / k := by
    rw [counting_ruzsaB_eq_Ico, hunion, Finset.filter_union]
    have h1 := Finset.card_union_le
      ((Finset.Ico 1 C).filter (fun b => b ∈ ruzsaB W))
      ((Finset.Ico C (x + 1)).filter (fun b => b ∈ ruzsaB W))
    have h2 : ((Finset.Ico 1 C).filter (fun b => b ∈ ruzsaB W)).card ≤ C := by
      calc ((Finset.Ico 1 C).filter (fun b => b ∈ ruzsaB W)).card
          ≤ (Finset.Ico 1 C).card := Finset.card_filter_le _ _
        _ ≤ C := by rw [Nat.card_Ico]; omega
    have h3 : ((Finset.Ico C (x + 1)).filter (fun b => b ∈ ruzsaB W)).card ≤ x / k :=
      le_trans (Finset.card_le_card htail_sub) hdvd_card
    omega
  have hC_bound : C ≤ k ^ 2 * rP W (k - 1) + rP W (k - 1) + 2 * k + 2 := by
    have hE := rE_le_rP_add_two_mul W (k - 1)
    dsimp only [C, rY]
    omega
  have hprod_nat : k * counting (ruzsaB W) x ≤
      x + k * (k ^ 2 * rP W (k - 1) + rP W (k - 1) + 2 * k + 2) := by
    have h1 : k * counting (ruzsaB W) x ≤ k * C + k * (x / k) := by
      calc k * counting (ruzsaB W) x ≤ k * (C + x / k) := Nat.mul_le_mul_left k hB_le
        _ = k * C + k * (x / k) := by ring
    have h2 : k * (x / k) ≤ x := Nat.mul_div_le x k
    have h3 : k * C ≤ k * (k ^ 2 * rP W (k - 1) + rP W (k - 1) + 2 * k + 2) :=
      Nat.mul_le_mul_left k hC_bound
    omega
  rw [hcntA]
  have hcast : ((k * counting (ruzsaB W) x : ℕ) : ℝ) ≤
      ((x + k * (k ^ 2 * rP W (k - 1) + rP W (k - 1) + 2 * k + 2) : ℕ) : ℝ) := by
    exact_mod_cast hprod_nat
  rw [Nat.cast_mul, Nat.cast_add] at hcast
  linarith

/--
Ruzsa [Ru17] has constructed, for any function $w(x)\to \infty$, an exact additive complement
$(A, B)$ with $A(x)B(x)-x<w(x)$ for infinitely many $x$.
-/
theorem erdos_785.variants.ruzsa_upper_bound (w : ℕ → ℝ) (hw : Tendsto w atTop atTop) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧ IsExactAdditiveComplement A B ∧
      ∃ᶠ x : ℕ in atTop, (counting A x * counting B x : ℝ) - (x : ℝ) < w x := by
  have hW_ex : ∀ C : ℕ, ∃ N : ℕ, ∀ x ≥ N, (C : ℝ) < w x := fun C =>
    Filter.eventually_atTop.1 (hw.eventually_gt_atTop (C : ℝ))
  classical
  let W : ℕ → ℕ := fun C => Classical.choose (hW_ex C)
  have hW : ∀ C x : ℕ, W C ≤ x → (C : ℝ) < w x := fun C => Classical.choose_spec (hW_ex C)
  refine ⟨ruzsaA W, ruzsaB W, ?_, ?_, ?_, ?_, ⟨ruzsa_isAdditiveComplement W, ruzsa_tendsto W⟩, ?_⟩
  · exact Set.infinite_range_of_injective (rE_strictMono W).injective
  · refine Set.infinite_of_forall_exists_gt fun n => ?_
    refine ⟨rY W (max n 16), ?_, ?_⟩
    · refine ⟨max n 16, le_max_right n 16, le_rfl, rY_lt_succ W (by omega), ?_⟩
      unfold rStageB
      have hEpos := rE_pos W (max n 16 - 1)
      split_ifs <;> left <;> omega
    · unfold rY
      have h16 : 16 ≤ max n 16 := le_max_right n 16
      have hnle : n ≤ max n 16 := le_max_left n 16
      have hP1 : 1 ≤ rP W (max n 16 - 1) := rP_pos W (max n 16 - 1)
      nlinarith
  · rintro ⟨n, hn⟩
    have := rE_pos W n
    omega
  · rintro ⟨k, hk, h1, _, _⟩
    have : 0 < rY W k := by
      unfold rY
      have := rP_pos W (k - 1)
      nlinarith
    omega
  · rw [Filter.frequently_atTop]
    intro N
    set m := max N 4
    have hm4 : 4 ≤ m := le_max_right N 4
    set k := 2 ^ m
    set x := rP W k - 1
    have hk_ge_16 : 16 ≤ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
    have hNx : N ≤ x := by
      have h1 : N ≤ m := le_max_left N 4
      have h2 : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
      have h3 : k + 1 ≤ rP W k := rP_ge_id W k
      omega
    refine ⟨x, hNx, ?_⟩
    have hchk := (ruzsa_checkpoint_bound (W := W) hm4).2
    set E := k * (k ^ 2 * rP W (k - 1) + rP W (k - 1) + 2 * k + 2)
    have hWx : W E ≤ x := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hPk : rP W k = rQ W (k - 1) * rP W (k - 1) := by
        conv_lhs => rw [hk_eq, rP_succ]
      have hQ_ge : 4 * (1 + W E) ≤ rQ W (k - 1) := by
        unfold rQ
        have h1 : k - 1 + 1 = k := by omega
        have h2 : 4 ≤ 2 ^ (k - 1 + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k - 1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 1 ≤ (k - 1 + 4) ^ 6 := Nat.one_le_pow 6 _ (by omega)
        have h4 : 1 + W E ≤ (k - 1 + 4) ^ 6 +
            W ((k - 1 + 1) * ((k - 1 + 1) ^ 2 * rP W (k - 1) + rP W (k - 1) +
              2 * (k - 1 + 1) + 2)) := by
          rw [h1]
          dsimp only [E]
          omega
        exact Nat.mul_le_mul h2 h4
      have hPpos : 1 ≤ rP W (k - 1) := rP_pos W (k - 1)
      have hPge : 4 * (1 + W E) ≤ rP W k := by
        rw [hPk]
        calc 4 * (1 + W E) ≤ rQ W (k - 1) * 1 := by omega
          _ ≤ rQ W (k - 1) * rP W (k - 1) := Nat.mul_le_mul_left _ hPpos
      omega
    exact lt_of_le_of_lt hchk (hW E x hWx)

end Erdos785

