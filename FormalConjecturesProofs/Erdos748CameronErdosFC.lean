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
public import FormalConjecturesProofs.Erdos792FC

/-!
# Erdős Problem 748: The Cameron–Erdős Conjecture and Asymptotics

Statements copied verbatim from `google-deepmind/formal-conjectures`
@ `3c015386985e74819d9e30929dda3ed181f2d08e`,
`FormalConjectures/ErdosProblems/748.lean`:

* `Erdos748.erdos_748.variants.green_sapozhenko` (Green 2004 / Sapozhenko 2003):
  `f(n) ≤ C * 2^(n / 2)`.
* `Erdos748.erdos_748.variants.asymptotic` (Green 2004 / Sapozhenko 2003):
  `∃ c₀ c₁ > 0` such that `f(2m) / 2^m → c₀` and `f(2m+1) / 2^((2m+1)/2) → c₁`.

## Proof outline

1. **Freiman `(5/2)k` diameter bound** for difference sets in `ℤ`, proved directly via the
   elementary doubling `< 3/2` subgroup lemma in `ZMod L`.
2. **Weak sum-free stability**: any sum-free `S ⊆ [1, n]` of size `≥ (1/2 - ε) n` has either
   few even elements or few elements in `[1, ⌊n/2⌋]`.
3. **Schur arithmetic removal lemma**, derived from Mathlib's `SimpleGraph.triangle_removal`
   via a tripartite Cayley graph on `ZMod (2n + 1) × Fin 3`.
4. **One-round Schur hypergraph container theorem**: a deterministic greedy degree-peeling
   algorithm producing `≤ (n + 1)^(O_δ(√n))` containers, each with `< δ n²` Schur triples.
5. **Matching bounds & near-half exponential decay**: non-all-odd sets inside nearly-odd
   containers and far-below-half sets inside nearly-upper-half containers are `o(2^(n/2))`,
   while sum-free sets with `min A = ⌊n/2⌋ - d` (`K < d ≤ m/4`) decay geometrically as `θ^d`.
6. **Main-term convergence**: fixed-window profiles around `⌊n/2⌋` have exact rational
   density `S_r(K)` independent of `m > 3K + r`, which increases to a finite limit `L_r ≥ 1`,
   giving `c₀ = 1 + L₀` and `c₁ = √2 * (1 + L₁)`.
-/

@[expose] public section

open Filter Real

namespace Erdos748

open scoped Classical in
/-- `f n` counts the number of sum-free $A\subseteq \{1,\ldots,n\}$, i.e. $A$ contains no
solutions to $a=b+c$ with $a,b,c\in A$. -/
noncomputable def f (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsSumFree (A : Set ℕ)).card

/-! ### Section 1: Elementary Sumsets & Freiman `(5/2)k` Difference-Set Diameter Bound -/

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

private lemma weak_sumfree_stability_case_d1 {n : ℕ} (hn : 20000 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hsf : IsSumFree (S : Set ℕ))
    (hcard : 499 * n ≤ 1000 * S.card)
    (hSL_gt : 11 * n < 1000 * (S.filter (· ≤ n / 2)).card)
    (hSU_ne : (S.filter (fun x ↦ n / 2 < x)).Nonempty)
    (hSU_lb : n ≤ 5 * (S.filter (fun x ↦ n / 2 < x)).card)
    (hL_ub : 1000 * ((S.filter (fun x ↦ n / 2 < x)).max' hSU_ne -
        (S.filter (fun x ↦ n / 2 < x)).min' hSU_ne) ≤
        1000 * (S.filter (fun x ↦ n / 2 < x)).card + 2 * n + 1000) :
    False := by
  set m := n / 2
  set SL := S.filter (· ≤ m)
  set SU := S.filter (fun x ↦ m < x)
  have hS_split : SL.card + SU.card = S.card := by
    have hdisj : Disjoint SL SU := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2; omega
    have hunion : SL ∪ SU = S := by
      ext x; simp only [SL, SU, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
             fun hx ↦ if hxm : x ≤ m then Or.inl ⟨hx, hxm⟩ else Or.inr ⟨hx, by omega⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hSL_ne : SL.Nonempty := Finset.card_pos.mp (by omega)
  have hSL_sum_disj : Disjoint (sumSetNat SL SL) S := by
    rw [Finset.disjoint_left]; intro z hz hzS
    rcases mem_sumSetNat.mp hz with ⟨a, ha, b, hb, rfl⟩
    exact (isSumFree_iff.mp hsf) a (Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1)
      b (Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1) (Finset.mem_coe.mpr hzS)
  have hSL_sum_card : 2 * SL.card - 1 ≤ (sumSetNat SL SL).card := by
    have := card_sumSetNat_ge SL SL hSL_ne hSL_ne; omega
  set c := SU.min' hSU_ne
  set M_U := SU.max' hSU_ne
  have hc_mem : c ∈ SU := Finset.min'_mem SU hSU_ne
  have hMU_mem : M_U ∈ SU := Finset.max'_mem SU hSU_ne
  have hc_gt : m < c := (Finset.mem_filter.mp hc_mem).2
  have hMU_le : M_U ≤ n := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hMU_mem).1)).2
  have hc_le_MU : c ≤ M_U := Finset.min'_le SU M_U hMU_mem
  set L := M_U - c
  set I_U := Finset.Icc c M_U
  have hSU_sub_IU : SU ⊆ I_U := fun x hx ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le SU x hx, Finset.le_max' SU x hx⟩
  have hIU_card : I_U.card = L + 1 := by rw [Nat.card_Icc]; omega
  have hL_ge : SU.card - 1 ≤ L := by
    have := Finset.card_le_card hSU_sub_IU; omega
  have hL_ub' : 1000 * L ≤ 1000 * SU.card + 2 * n + 1000 := hL_ub
  have hmiss_card : 1000 * (I_U \ SU).card ≤ 2 * n + 2000 := by
    have hs := Finset.card_sdiff_add_card_eq_card hSU_sub_IU
    omega
  by_cases hsmall_x : ∃ x ∈ SL, 1000 * x + 5 * n ≤ 1000 * L
  · rcases hsmall_x with ⟨x, hxSL, hx_le⟩
    have hxS : x ∈ S := (Finset.mem_filter.mp hxSL).1
    set J := Finset.Icc c (M_U - x)
    have hJ_cover : J ⊆ (I_U \ SU) ∪ (I_U \ SU).image (fun z ↦ z - x) := by
      intro y hy
      rw [Finset.mem_Icc] at hy
      rw [Finset.mem_union]
      by_cases hySU : y ∈ SU
      · right
        refine Finset.mem_image.mpr ⟨y + x, ?_, by omega⟩
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hyxSU ↦ ?_⟩
        have := (isSumFree_iff.mp hsf) x (Finset.mem_coe.mpr hxS)
          y (Finset.mem_coe.mpr (Finset.mem_filter.mp hySU).1)
        rw [add_comm] at this
        exact this (Finset.mem_coe.mpr (Finset.mem_filter.mp hyxSU).1)
      · left
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hy.1, by omega⟩, hySU⟩
    have hJ_card : J.card ≤ 2 * (I_U \ SU).card := by
      calc J.card ≤ ((I_U \ SU) ∪ (I_U \ SU).image (fun z ↦ z - x)).card :=
            Finset.card_le_card hJ_cover
        _ ≤ (I_U \ SU).card + ((I_U \ SU).image (fun z ↦ z - x)).card :=
            Finset.card_union_le _ _
        _ ≤ (I_U \ SU).card + (I_U \ SU).card :=
            Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * (I_U \ SU).card := by omega
    have hJc : J.card = M_U - x - c + 1 := by rw [Nat.card_Icc]; omega
    omega
  · push Not at hsmall_x
    set aL := SL.min' hSL_ne
    have haL_mem : aL ∈ SL := Finset.min'_mem SL hSL_ne
    have haL_gt : 1000 * L < 1000 * aL + 5 * n := hsmall_x aL haL_mem
    have haL_le_m : aL ≤ m := (Finset.mem_filter.mp haL_mem).2
    set W := Finset.Icc (2 * aL) (2 * m)
    have hSL2_sub_W : sumSetNat SL SL ⊆ W := by
      intro z hz
      rcases mem_sumSetNat.mp hz with ⟨a, ha, b, hb, rfl⟩
      have ha1 : aL ≤ a := Finset.min'_le SL a ha
      have hb1 : aL ≤ b := Finset.min'_le SL b hb
      have ha2 : a ≤ m := (Finset.mem_filter.mp ha).2
      have hb2 : b ≤ m := (Finset.mem_filter.mp hb).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hSL2_inter_le : (sumSetNat SL SL ∩ I_U).card ≤ (I_U \ SU).card := by
      refine Finset.card_le_card (fun z hz ↦ ?_)
      rw [Finset.mem_inter] at hz
      rw [Finset.mem_sdiff]
      refine ⟨hz.2, fun hzSU ↦ ?_⟩
      exact Finset.disjoint_left.mp hSL_sum_disj hz.1 (Finset.mem_filter.mp hzSU).1
    have hSL2_ge_inter : (sumSetNat SL SL).card ≤
        (sumSetNat SL SL ∩ I_U).card + (W \ I_U).card := by
      have hsub : sumSetNat SL SL ⊆ (sumSetNat SL SL ∩ I_U) ∪ (W \ I_U) := by
        intro z hz
        by_cases hzI : z ∈ I_U
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzI⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hSL2_sub_W hz, hzI⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    by_cases hc_ge : 2 * aL ≤ c
    · have hsub_WI : Finset.Icc c (min M_U (2 * m)) ⊆ W ∩ I_U := by
        intro z hz
        rw [Finset.mem_Icc] at hz
        rw [Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨hz.1, by omega⟩⟩
      have hWI_ge : L ≤ (W ∩ I_U).card := by
        have hc1 := Finset.card_le_card hsub_WI
        rw [Nat.card_Icc] at hc1
        omega
      have hW_sdiff : (W \ I_U).card + (W ∩ I_U).card = W.card :=
        Finset.card_sdiff_add_card_inter W I_U
      have hW_card : W.card = 2 * m - 2 * aL + 1 := by rw [Nat.card_Icc]; omega
      omega
    · have hsub_sdiff : W \ I_U ⊆ Finset.Icc (M_U + 1) (2 * m) := by
        intro z hz
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hz
        exact Finset.mem_Icc.mpr ⟨by omega, hz.1.2⟩
      have hWsdiff_le : (W \ I_U).card ≤ 2 * m - M_U := by
        have hc1 := Finset.card_le_card hsub_sdiff
        rw [Nat.card_Icc] at hc1
        omega
      omega

private lemma weak_sumfree_stability_case_d2 {n : ℕ} (hn : 20000 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hsf : IsSumFree (S : Set ℕ))
    (hcard : 499 * n ≤ 1000 * S.card)
    (hEv_gt : 3 * n < 1000 * (S.filter Even).card)
    (hSU_ne : (S.filter (fun x ↦ n / 2 < x)).Nonempty)
    (hSU_lb : n ≤ 5 * (S.filter (fun x ↦ n / 2 < x)).card)
    (hSU_par : ∀ x ∈ S.filter (fun x ↦ n / 2 < x),
      x % 2 = ((S.filter (fun x ↦ n / 2 < x)).min' hSU_ne) % 2) :
    False := by
  set m := n / 2
  set SL := S.filter (· ≤ m)
  set SU := S.filter (fun x ↦ m < x)
  set c := SU.min' hSU_ne
  set E := S.filter Even
  set OL := SL.filter Odd
  have hS_split : SL.card + SU.card = S.card := by
    have hdisj : Disjoint SL SU := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2; omega
    have hunion : SL ∪ SU = S := by
      ext x; simp only [SL, SU, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
             fun hx ↦ if hxm : x ≤ m then Or.inl ⟨hx, hxm⟩ else Or.inr ⟨hx, by omega⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hE_ub : 2 * E.card ≤ m + 1 := by
    let Ehalf := E.image (· / 2)
    have hEhalf_card : Ehalf.card = E.card := by
      refine Finset.card_image_of_injOn (fun x hx y hy hxy ↦ ?_)
      rcases (Finset.mem_filter.mp hx).2 with ⟨a, rfl⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨b, rfl⟩
      omega
    have hEhalf_sub : Ehalf ⊆ Finset.Icc 1 m := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_filter.mp hx
      have hxI := Finset.mem_Icc.mp (hS hx'.1)
      rcases hx'.2 with ⟨a, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hEhalf_sf : IsSumFree (Ehalf : Set ℕ) := by
      rw [isSumFree_iff]
      intro a ha b hb hab
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hab) with ⟨z, hz, hxyz⟩
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hz' := Finset.mem_filter.mp hz
      rcases hx'.2 with ⟨p, rfl⟩
      rcases hy'.2 with ⟨q, rfl⟩
      rcases hz'.2 with ⟨r, rfl⟩
      have hsum : (p + p) + (q + q) = r + r := by omega
      have := (isSumFree_iff.mp hsf) (p + p) (Finset.mem_coe.mpr hx'.1)
        (q + q) (Finset.mem_coe.mpr hy'.1)
      rw [hsum] at this
      exact this (Finset.mem_coe.mpr hz'.1)
    rw [← hEhalf_card]
    exact card_sumFree_le_half m hEhalf_sub hEhalf_sf
  have hOL_sum_bound : OL.Nonempty → E.card + (2 * OL.card - 1) ≤ n / 2 := by
    intro hOL_ne
    have hsub1 : sumSetNat OL OL ⊆ (Finset.Icc 1 n).filter Even := by
      intro z hz
      rcases mem_sumSetNat.mp hz with ⟨a, ha, b, hb, rfl⟩
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have haSL := Finset.mem_filter.mp ha'.1
      have hbSL := Finset.mem_filter.mp hb'.1
      have ha1 := (Finset.mem_Icc.mp (hS haSL.1)).1
      have hb1 := (Finset.mem_Icc.mp (hS hbSL.1)).1
      rcases ha'.2 with ⟨p, rfl⟩
      rcases hb'.2 with ⟨q, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨p + q + 1, by omega⟩⟩
    have hsub2 : E ⊆ (Finset.Icc 1 n).filter Even :=
      fun x hx ↦ Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have hdisj : Disjoint E (sumSetNat OL OL) := by
      rw [Finset.disjoint_left]
      intro z hzE hzO
      rcases mem_sumSetNat.mp hzO with ⟨a, ha, b, hb, rfl⟩
      have haS := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hbS := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      exact (isSumFree_iff.mp hsf) a (Finset.mem_coe.mpr haS) b (Finset.mem_coe.mpr hbS)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hzE).1)
    have hu := Finset.card_le_card (Finset.union_subset hsub2 hsub1)
    rw [Finset.card_union_of_disjoint hdisj] at hu
    have hOL2 := card_sumSetNat_ge OL OL hOL_ne hOL_ne
    have hEv_n := card_evens_Icc_le n
    omega
  by_cases hc_even : c % 2 = 0
  · have hSU_sub_E : SU ⊆ E := by
      intro x hx
      have hpar := hSU_par x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, ⟨x / 2, by omega⟩⟩
    have hSU_le_E : SU.card ≤ E.card := Finset.card_le_card hSU_sub_E
    have hS_sub : S ⊆ E ∪ OL := by
      intro x hx
      rw [Finset.mem_union]
      by_cases hx2 : x % 2 = 0
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, ⟨x / 2, by omega⟩⟩)
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx, ?_⟩, ⟨x / 2, by omega⟩⟩
        by_contra hgt
        have hxSU : x ∈ SU := Finset.mem_filter.mpr ⟨hx, by omega⟩
        have := hSU_par x hxSU
        omega
    have hS_le : S.card ≤ E.card + OL.card :=
      (Finset.card_le_card hS_sub).trans (Finset.card_union_le E OL)
    by_cases hOL_ne : OL.Nonempty
    · have := hOL_sum_bound hOL_ne; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hOL_ne, Finset.card_empty] at hS_le; omega
  · have hc_mem : c ∈ SU := Finset.min'_mem SU hSU_ne
    have hE_sub_SL : E ⊆ SL := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hx'.1, ?_⟩
      by_contra hgt
      have hxSU : x ∈ SU := Finset.mem_filter.mpr ⟨hx'.1, by omega⟩
      have hpar := hSU_par x hxSU
      rcases hx'.2 with ⟨k, rfl⟩
      omega
    let P_c := (SU.erase c).image (fun x ↦ x - c)
    have hPc_card : P_c.card = SU.card - 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hc_mem]
      intro x hx y hy hxy
      dsimp only at hxy
      have hx_ge := Finset.min'_le SU x (Finset.mem_of_mem_erase hx)
      have hy_ge := Finset.min'_le SU y (Finset.mem_of_mem_erase hy)
      omega
    have hPc_even : P_c ⊆ (Finset.Icc 1 m).filter Even := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hxU := Finset.mem_of_mem_erase hx
      have hlt : c < x := lt_of_le_of_ne (Finset.min'_le SU x hxU)
        (Ne.symm (Finset.mem_erase.mp hx).1)
      have hx_le := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hxU).1)).2
      have hc_gt := (Finset.mem_filter.mp hc_mem).2
      have hpar := hSU_par x hxU
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨(x - c) / 2, by omega⟩⟩
    have hE_even_m : E ⊆ (Finset.Icc 1 m).filter Even := by
      intro x hx
      have hxSL := hE_sub_SL hx
      have hx1 := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hx).1)).1
      have hxm := (Finset.mem_filter.mp hxSL).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxm⟩, (Finset.mem_filter.mp hx).2⟩
    have hPc_disj_E : Disjoint P_c E := by
      rw [Finset.disjoint_left]
      intro z hzP hzE
      rcases Finset.mem_image.mp hzP with ⟨x, hx, rfl⟩
      have hxU := Finset.mem_of_mem_erase hx
      have hx_ge := Finset.min'_le SU x hxU
      have := (isSumFree_iff.mp hsf) (x - c) (Finset.mem_coe.mpr (Finset.mem_filter.mp hzE).1)
        c (Finset.mem_coe.mpr (Finset.mem_filter.mp hc_mem).1)
      have hsum : x - c + c = x := by omega
      rw [hsum] at this
      exact this (Finset.mem_coe.mpr (Finset.mem_filter.mp hxU).1)
    have hE_SU_ub : E.card + (SU.card - 1) ≤ m / 2 := by
      have hu := Finset.card_le_card (Finset.union_subset hPc_even hE_even_m)
      rw [Finset.card_union_of_disjoint hPc_disj_E, hPc_card] at hu
      have hm2 := card_evens_Icc_le m
      omega
    have hSL_sub_EO : SL ⊆ E ∪ OL := by
      intro x hx
      rw [Finset.mem_union]
      by_cases hx2 : x % 2 = 0
      · exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, ⟨x / 2, by omega⟩⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, ⟨x / 2, by omega⟩⟩)
    have hSL_le : SL.card ≤ E.card + OL.card :=
      (Finset.card_le_card hSL_sub_EO).trans (Finset.card_union_le E OL)
    have hOL_ne : OL.Nonempty := Finset.card_pos.mp (by omega)
    have := hOL_sum_bound hOL_ne
    omega

/-- **Weak Sum-Free Stability** (concrete threshold `ε = 1/1000`):
Every sum-free `S ⊆ [1, n]` (`n ≥ 20000`) of size `1000 * #S ≥ 499 * n` has either
`1000 * #(S ∩ Evens) ≤ 3 * n` or `1000 * #(S ∩ [1, n/2]) ≤ 11 * n`. -/
private lemma weak_sumfree_stability {n : ℕ} (hn : 20000 ≤ n) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hsf : IsSumFree (S : Set ℕ))
    (hcard : 499 * n ≤ 1000 * S.card) :
    1000 * (S.filter Even).card ≤ 3 * n ∨ 1000 * (S.filter (· ≤ n / 2)).card ≤ 11 * n := by
  by_contra hcontra
  push Not at hcontra
  rcases hcontra with ⟨hEv_gt, hSL_gt⟩
  set m := n / 2
  set SL := S.filter (· ≤ m)
  set SU := S.filter (fun x ↦ m < x)
  have hS_split : SL.card + SU.card = S.card := by
    have hdisj : Disjoint SL SU := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2; omega
    have hunion : SL ∪ SU = S := by
      ext x; simp only [SL, SU, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
             fun hx ↦ if hxm : x ≤ m then Or.inl ⟨hx, hxm⟩ else Or.inr ⟨hx, by omega⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hSL_ne : SL.Nonempty := Finset.card_pos.mp (by omega)
  have hSL_sum_sub : sumSetNat SL SL ⊆ Finset.Icc 1 n := by
    intro z hz
    rcases mem_sumSetNat.mp hz with ⟨a, ha, b, hb, rfl⟩
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have ha1 := (Finset.mem_Icc.mp (hS ha'.1)).1
    have hb1 := (Finset.mem_Icc.mp (hS hb'.1)).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSL_sum_disj : Disjoint (sumSetNat SL SL) S := by
    rw [Finset.disjoint_left]; intro z hz hzS
    rcases mem_sumSetNat.mp hz with ⟨a, ha, b, hb, rfl⟩
    exact (isSumFree_iff.mp hsf) a (Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1)
      b (Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1) (Finset.mem_coe.mpr hzS)
  have hSL_sum_card : 2 * SL.card - 1 ≤ (sumSetNat SL SL).card := by
    have := card_sumSetNat_ge SL SL hSL_ne hSL_ne; omega
  have hSL_ub : 2 * SL.card + S.card ≤ n + 1 := by
    have hu := Finset.card_le_card (Finset.union_subset hSL_sum_sub hS)
    rw [Finset.card_union_of_disjoint hSL_sum_disj, Nat.card_Icc] at hu
    omega
  have hSU_lb : n ≤ 5 * SU.card := by omega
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
    have := (isSumFree_iff.mp hsf) (x - y) (Finset.mem_coe.mpr hdS) y (Finset.mem_coe.mpr hyS)
    have hsum : x - y + y = x := by omega
    rw [hsum] at this
    exact this (Finset.mem_coe.mpr hxS)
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
      rcases mem_diffSet.mp hz with ⟨a, ha, b, hb, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b₂, hb₂, rfl⟩
      rcases Finset.mem_image.mp hb₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨y₂, hy₂, rfl⟩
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
  · have hL_eq : M_U - c = L := by rw [← hdL, hd1, one_mul]
    have hL_ub' : 1000 * (M_U - c) ≤ 1000 * SU.card + 2 * n + 1000 := by omega
    exact weak_sumfree_stability_case_d1 hn hS hsf hcard hSL_gt hSU_ne hSU_lb hL_ub'
  · refine weak_sumfree_stability_case_d2 hn hS hsf hcard hEv_gt hSU_ne hSU_lb (fun x hx ↦ ?_)
    have hdiv : 2 ∣ x - c := hd2 ▸ hd_dvd (x - c) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    rcases hdiv with ⟨q, hq⟩
    have hx_ge : c ≤ x := Finset.min'_le SU x hx
    change x % 2 = c % 2
    omega

/-! ### Section 3: Schur Arithmetic Removal Lemma (via Mathlib Triangle Removal) -/

private def schurPairs (C : Finset ℕ) : Finset (ℕ × ℕ) :=
  (C ×ˢ C).filter (fun p ↦ p.1 + p.2 ∈ C)

private def schurCayleyGraph {M : ℕ} (C : Finset ℕ) : SimpleGraph (ZMod M × Fin 3) where
  Adj u v :=
    (u.2 = 0 ∧ v.2 = 1 ∧ (v.1 - u.1).val ∈ C) ∨
    (u.2 = 1 ∧ v.2 = 0 ∧ (u.1 - v.1).val ∈ C) ∨
    (u.2 = 1 ∧ v.2 = 2 ∧ (v.1 - u.1).val ∈ C) ∨
    (u.2 = 2 ∧ v.2 = 1 ∧ (u.1 - v.1).val ∈ C) ∨
    (u.2 = 0 ∧ v.2 = 2 ∧ (v.1 - u.1).val ∈ C) ∨
    (u.2 = 2 ∧ v.2 = 0 ∧ (u.1 - v.1).val ∈ C)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
    · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
    · rw [h1] at h2; exact absurd h2 (by decide)⟩

private lemma schurCayleyGraph_adj_snd_ne {M : ℕ} {C : Finset ℕ}
    {u v : ZMod M × Fin 3} (h : (schurCayleyGraph C).Adj u v) : u.2 ≠ v.2 := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
    ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
  · rw [h1, h2]; decide

private lemma finset_card3_layers {α : Type*} [DecidableEq α]
    {t : Finset (α × Fin 3)} (hcard : t.card = 3)
    (hinj : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → u.2 ≠ v.2) :
    ∃ x y z : α, t = {(x, 0), (y, 1), (z, 2)} := by
  have himg_card : (t.image Prod.snd).card = 3 := by
    rw [Finset.card_image_of_injOn, hcard]
    intro u hu v hv huv
    by_contra hne
    exact hinj u hu v hv hne huv
  have himg_eq : t.image Prod.snd = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [himg_card, Finset.card_univ, Fintype.card_fin]
  have h0 : (0 : Fin 3) ∈ t.image Prod.snd := by rw [himg_eq]; exact Finset.mem_univ _
  have h1 : (1 : Fin 3) ∈ t.image Prod.snd := by rw [himg_eq]; exact Finset.mem_univ _
  have h2 : (2 : Fin 3) ∈ t.image Prod.snd := by rw [himg_eq]; exact Finset.mem_univ _
  rcases Finset.mem_image.mp h0 with ⟨u0, hu0, hu02⟩
  rcases Finset.mem_image.mp h1 with ⟨u1, hu1, hu12⟩
  rcases Finset.mem_image.mp h2 with ⟨u2, hu2, hu22⟩
  refine ⟨u0.1, u1.1, u2.1, ?_⟩
  have h0m : (u0.1, (0 : Fin 3)) ∈ t := by rwa [← hu02]
  have h1m : (u1.1, (1 : Fin 3)) ∈ t := by rwa [← hu12]
  have h2m : (u2.1, (2 : Fin 3)) ∈ t := by rwa [← hu22]
  have hsub : ({(u0.1, (0 : Fin 3)), (u1.1, (1 : Fin 3)), (u2.1, (2 : Fin 3))} :
      Finset (α × Fin 3)) ⊆ t := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hc3 : ({(u0.1, (0 : Fin 3)), (u1.1, (1 : Fin 3)), (u2.1, (2 : Fin 3))} :
      Finset (α × Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact absurd (show (1 : Fin 3) = 2 from congrArg Prod.snd h) (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ absurd (show (0 : Fin 3) = 1 from congrArg Prod.snd h) (by decide),
             fun h ↦ absurd (show (0 : Fin 3) = 2 from congrArg Prod.snd h) (by decide)⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma schur_removal {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ C : Finset ℕ, C ⊆ Finset.Icc 1 n →
      ((schurPairs C).card : ℝ) < δ * (n : ℝ) ^ 2 →
      ∃ C' ⊆ C, IsSumFree (C' : Set ℕ) ∧ ((C \ C').card : ℝ) ≤ η * (n : ℝ) := by
  classical
  let ε : ℝ := η / 300
  have hε : 0 < ε := by positivity
  refine ⟨SimpleGraph.triangleRemovalBound ε, SimpleGraph.triangleRemovalBound_pos hε, ?_⟩
  intro n hn C hC htri_lt
  let M : ℕ := 2 * n + 1
  have : NeZero M := ⟨by omega⟩
  let H : SimpleGraph (ZMod M × Fin 3) := schurCayleyGraph C
  -- Bound triangles in H by M * #(schurPairs C)
  let φ : ZMod M × (ℕ × ℕ) → Finset (ZMod M × Fin 3) := fun p ↦
    {(p.1, 0), (p.1 + (p.2.1 : ZMod M), 1), (p.1 + (p.2.1 : ZMod M) + (p.2.2 : ZMod M), 2)}
  have hcliques_sub : H.cliqueFinset 3 ⊆
      ((Finset.univ : Finset (ZMod M)) ×ˢ schurPairs C).image φ := by
    intro t ht
    rw [SimpleGraph.mem_cliqueFinset_iff] at ht
    have hinj : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → u.2 ≠ v.2 :=
      fun u hu v hv hne ↦ schurCayleyGraph_adj_snd_ne (ht.1 hu hv hne)
    rcases finset_card3_layers ht.2 hinj with ⟨x, y, z, rfl⟩
    have h01 : H.Adj (x, 0) (y, 1) := ht.1 (by simp) (by simp)
      (fun h ↦ absurd (show (0 : Fin 3) = 1 from congrArg Prod.snd h) (by decide))
    have h12 : H.Adj (y, 1) (z, 2) := ht.1 (by simp) (by simp)
      (fun h ↦ absurd (show (1 : Fin 3) = 2 from congrArg Prod.snd h) (by decide))
    have h02 : H.Adj (x, 0) (z, 2) := ht.1 (by simp) (by simp)
      (fun h ↦ absurd (show (0 : Fin 3) = 2 from congrArg Prod.snd h) (by decide))
    have haC : (y - x).val ∈ C := by
      rcases h01 with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
        ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
      · exact h
      all_goals exact absurd h (by simp)
    have hbC : (z - y).val ∈ C := by
      rcases h12 with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ |
        ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact h
      all_goals exact absurd h (by simp)
    have hcC : (z - x).val ∈ C := by
      rcases h02 with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
        ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact h
      · exact absurd h (by simp)
    set a := (y - x).val
    set b := (z - y).val
    set c := (z - x).val
    have ha_le : a ≤ n := (Finset.mem_Icc.mp (hC haC)).2
    have hb_le : b ≤ n := (Finset.mem_Icc.mp (hC hbC)).2
    have hc_le : c ≤ n := (Finset.mem_Icc.mp (hC hcC)).2
    have hcast_eq : ((a + b : ℕ) : ZMod M) = (c : ZMod M) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hab_eq : a + b = c := by
      have := (ZMod.natCast_eq_natCast_iff' (a + b) c M).mp hcast_eq
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have hp_mem : (a, b) ∈ schurPairs C :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haC, hbC⟩, hab_eq ▸ hcC⟩
    refine Finset.mem_image.mpr ⟨(x, (a, b)),
      Finset.mem_product.mpr ⟨Finset.mem_univ x, hp_mem⟩, ?_⟩
    dsimp only [φ]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hy : x + (y - x) = y := by ring
    have hz : y + (z - y) = z := by ring
    rw [hy, hz]
  have hcliques_card : (H.cliqueFinset 3).card ≤ M * (schurPairs C).card := by
    calc (H.cliqueFinset 3).card
        ≤ (((Finset.univ : Finset (ZMod M)) ×ˢ schurPairs C).image φ).card :=
          Finset.card_le_card hcliques_sub
      _ ≤ ((Finset.univ : Finset (ZMod M)) ×ˢ schurPairs C).card := Finset.card_image_le
      _ = M * (schurPairs C).card := by
          rw [Finset.card_product, Finset.card_univ, ZMod.card M]
  have hcardV : Fintype.card (ZMod M × Fin 3) = 3 * M := by
    rw [Fintype.card_prod, ZMod.card M, Fintype.card_fin, mul_comm]
  have htr_hyp : ((H.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound ε * (Fintype.card (ZMod M × Fin 3) : ℝ) ^ 3 := by
    have hM_pos : (0 : ℝ) < M := by positivity
    have hδ_pos : 0 < SimpleGraph.triangleRemovalBound ε :=
      SimpleGraph.triangleRemovalBound_pos hε
    have h1 : ((H.cliqueFinset 3).card : ℝ) ≤ (M : ℝ) * ((schurPairs C).card : ℝ) := by
      exact_mod_cast hcliques_card
    have h2 : (M : ℝ) * ((schurPairs C).card : ℝ) <
        (M : ℝ) * (SimpleGraph.triangleRemovalBound ε * (n : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_left htri_lt hM_pos
    have h3 : (M : ℝ) * (n : ℝ) ^ 2 ≤ (3 * (M : ℝ)) ^ 3 := by
      have hnM : (n : ℝ) ≤ M := by exact_mod_cast (show n ≤ M by omega)
      have hcube : (3 * (M : ℝ)) ^ 3 = 27 * (M : ℝ) * (M : ℝ) ^ 2 := by ring
      have hsq : (n : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [hnM, hM_pos]
      rw [hcube]
      nlinarith [sq_nonneg (M : ℝ)]
    rw [hcardV]
    push_cast
    have h4 : (M : ℝ) * (SimpleGraph.triangleRemovalBound ε * (n : ℝ) ^ 2) =
        SimpleGraph.triangleRemovalBound ε * ((M : ℝ) * (n : ℝ) ^ 2) := by ring
    linarith [mul_le_mul_of_nonneg_left h3 hδ_pos.le]
  obtain ⟨H', hH'le, _, hdel_lt, hH'free⟩ := SimpleGraph.triangle_removal htr_hyp
  let D : Finset (Sym2 (ZMod M × Fin 3)) := H.edgeFinset \ H'.edgeFinset
  have hH'sub : H'.edgeFinset ⊆ H.edgeFinset := SimpleGraph.edgeFinset_mono hH'le
  have hD_card_real : (D.card : ℝ) < ε * ((3 * M : ℕ) : ℝ) ^ 2 := by
    have hsd : D.card + H'.edgeFinset.card = H.edgeFinset.card :=
      Finset.card_sdiff_add_card_eq_card hH'sub
    have hsdR : (D.card : ℝ) = (H.edgeFinset.card : ℝ) - (H'.edgeFinset.card : ℝ) := by
      have : (D.card : ℝ) + (H'.edgeFinset.card : ℝ) = (H.edgeFinset.card : ℝ) := by
        exact_mod_cast hsd
      linarith
    rw [hsdR]
    simpa [hcardV] using hdel_lt
  let edgeOf (i j : Fin 3) (a : ℕ) (x : ZMod M) : Sym2 (ZMod M × Fin 3) :=
    s((x, i), (x + (a : ZMod M), j))
  let dLayer (i j : Fin 3) (a : ℕ) : ℕ :=
    (Finset.univ.filter (fun x : ZMod M ↦ edgeOf i j a x ∈ D)).card
  -- Sum of dLayer across all a ∈ C and all 3 layers (0,1), (1,2), (0,2) is ≤ D.card
  have hsum_layers : ∑ a ∈ C, (dLayer 0 1 a + dLayer 1 2 a + dLayer 0 2 a) ≤ D.card := by
    let pairOf : Fin 3 → Fin 3 × Fin 3 := fun k ↦
      if k = 0 then (0, 1) else if k = 1 then (1, 2) else (0, 2)
    let S_all : Finset (Fin 3 × ℕ × ZMod M) :=
      ((Finset.univ : Finset (Fin 3)) ×ˢ (C ×ˢ (Finset.univ : Finset (ZMod M)))).filter
        (fun q ↦ edgeOf (pairOf q.1).1 (pairOf q.1).2 q.2.1 q.2.2 ∈ D)
    have hS_inj : Set.InjOn
        (fun q : Fin 3 × ℕ × ZMod M ↦ edgeOf (pairOf q.1).1 (pairOf q.1).2 q.2.1 q.2.2)
        (S_all : Set (Fin 3 × ℕ × ZMod M)) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hq₁C : q₁.2.1 ∈ C := (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hq₁).1).2).1
      have hq₂C : q₂.2.1 ∈ C := (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hq₂).1).2).1
      have ha₁_lt : q₁.2.1 < M := by have := (Finset.mem_Icc.mp (hC hq₁C)).2; omega
      have ha₂_lt : q₂.2.1 < M := by have := (Finset.mem_Icc.mp (hC hq₂C)).2; omega
      have hlt₁ : (pairOf q₁.1).1 < (pairOf q₁.1).2 := by
        rcases q₁.1 with ⟨k, hk⟩
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [pairOf]
      have hlt₂ : (pairOf q₂.1).1 < (pairOf q₂.1).2 := by
        rcases q₂.1 with ⟨k, hk⟩
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [pairOf]
      dsimp only [edgeOf] at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hx : q₁.2.2 = q₂.2.2 := congrArg (Prod.fst : ZMod M × Fin 3 → ZMod M) h1
        have hi : (pairOf q₁.1).1 = (pairOf q₂.1).1 := congrArg (Prod.snd : ZMod M × Fin 3 → Fin 3) h1
        have hj : (pairOf q₁.1).2 = (pairOf q₂.1).2 := congrArg (Prod.snd : ZMod M × Fin 3 → Fin 3) h2
        have hxa : q₁.2.2 + (q₁.2.1 : ZMod M) = q₂.2.2 + (q₂.2.1 : ZMod M) :=
          congrArg (Prod.fst : ZMod M × Fin 3 → ZMod M) h2
        have haZ : (q₁.2.1 : ZMod M) = (q₂.2.1 : ZMod M) := by
          rw [hx] at hxa; exact add_left_cancel hxa
        have ha : q₁.2.1 = q₂.2.1 := by
          have := (ZMod.natCast_eq_natCast_iff' q₁.2.1 q₂.2.1 M).mp haZ
          rwa [Nat.mod_eq_of_lt ha₁_lt, Nat.mod_eq_of_lt ha₂_lt] at this
        have hk : q₁.1 = q₂.1 := by
          rcases q₁ with ⟨⟨k₁, hk₁⟩, _, _⟩; rcases q₂ with ⟨⟨k₂, hk₂⟩, _, _⟩
          dsimp only at hi hj
          have h1c : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega
          have h2c : k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2 := by omega
          rcases h1c with rfl | rfl | rfl <;> rcases h2c with rfl | rfl | rfl
          all_goals first | rfl | (exfalso; simp [pairOf] at hi hj)
        exact Prod.ext hk (Prod.ext ha hx)
      · have hi1 : (pairOf q₁.1).1 = (pairOf q₂.1).2 := congrArg Prod.snd h1
        have hi2 : (pairOf q₁.1).2 = (pairOf q₂.1).1 := congrArg Prod.snd h2
        rw [hi1, hi2] at hlt₁
        exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
    have hS_le : S_all.card ≤ D.card := by
      refine Finset.card_le_card_of_injOn _ (fun q hq ↦ ?_) hS_inj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    have hS_eq : S_all.card = ∑ a ∈ C, (dLayer 0 1 a + dLayer 1 2 a + dLayer 0 2 a) := by
      have hcard_layer (k : Fin 3) :
          ((C ×ˢ (Finset.univ : Finset (ZMod M))).filter
            (fun p ↦ edgeOf (pairOf k).1 (pairOf k).2 p.1 p.2 ∈ D)).card =
          ∑ a ∈ C, dLayer (pairOf k).1 (pairOf k).2 a := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun a _ ↦ ?_)
        dsimp only [dLayer]
        rw [Finset.card_filter]
      have hsplit : S_all.card =
          ∑ k : Fin 3, ((C ×ˢ (Finset.univ : Finset (ZMod M))).filter
            (fun p ↦ edgeOf (pairOf k).1 (pairOf k).2 p.1 p.2 ∈ D)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [Finset.card_filter]
      rw [hsplit]
      simp_rw [hcard_layer]
      rw [Fin.sum_univ_three]
      simp only [pairOf, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    omega
  let C' := C.filter (fun a ↦ 3 * (dLayer 0 1 a + dLayer 1 2 a + dLayer 0 2 a) < M)
  refine ⟨C', Finset.filter_subset _ C, ?_, ?_⟩
  · -- Prove C' is sum-free
    rw [isSumFree_iff]
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have hab' := Finset.mem_filter.mp (Finset.mem_coe.mp hab)
    let S1 := Finset.univ.filter (fun x : ZMod M ↦ edgeOf 0 1 a x ∈ D)
    let S2 := Finset.univ.filter (fun x : ZMod M ↦ edgeOf 1 2 b (x + (a : ZMod M)) ∈ D)
    let S3 := Finset.univ.filter (fun x : ZMod M ↦ edgeOf 0 2 (a + b) x ∈ D)
    have hcover : (Finset.univ : Finset (ZMod M)) ⊆ S1 ∪ S2 ∪ S3 := by
      intro x _
      by_contra hnot
      rw [Finset.mem_union, Finset.mem_union] at hnot
      push Not at hnot
      rcases hnot with ⟨⟨h1, h2⟩, h3⟩
      have h1' : edgeOf 0 1 a x ∉ D := fun hm ↦ h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩)
      have h2' : edgeOf 1 2 b (x + (a : ZMod M)) ∉ D :=
        fun hm ↦ h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩)
      have h3' : edgeOf 0 2 (a + b) x ∉ D :=
        fun hm ↦ h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩)
      have ha_lt : a < M := by have := (Finset.mem_Icc.mp (hC ha'.1)).2; omega
      have hb_lt : b < M := by have := (Finset.mem_Icc.mp (hC hb'.1)).2; omega
      have hab_lt : a + b < M := by have := (Finset.mem_Icc.mp (hC hab'.1)).2; omega
      have hH01 : H.Adj (x, 0) (x + (a : ZMod M), 1) := by
        left; refine ⟨rfl, rfl, ?_⟩
        rw [add_sub_cancel_left, ZMod.val_natCast_of_lt ha_lt]; exact ha'.1
      have hH12 : H.Adj (x + (a : ZMod M), 1) (x + (a : ZMod M) + (b : ZMod M), 2) := by
        right; right; left; refine ⟨rfl, rfl, ?_⟩
        rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hb_lt]; exact hb'.1
      have hH02 : H.Adj (x, 0) (x + (a : ZMod M) + (b : ZMod M), 2) := by
        right; right; right; right; left; refine ⟨rfl, rfl, ?_⟩
        have heq : x + (a : ZMod M) + (b : ZMod M) - x = ((a + b : ℕ) : ZMod M) := by
          push_cast; ring
        rw [heq, ZMod.val_natCast_of_lt hab_lt]; exact hab'.1
      have hH'01 : H'.Adj (x, 0) (x + (a : ZMod M), 1) := by
        by_contra hnot'
        exact h1' (Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hH01,
          fun hm ↦ hnot' (SimpleGraph.mem_edgeFinset.mp hm)⟩)
      have hH'12 : H'.Adj (x + (a : ZMod M), 1) (x + (a : ZMod M) + (b : ZMod M), 2) := by
        by_contra hnot'
        exact h2' (Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hH12,
          fun hm ↦ hnot' (SimpleGraph.mem_edgeFinset.mp hm)⟩)
      have hH'02 : H'.Adj (x, 0) (x + (a : ZMod M) + (b : ZMod M), 2) := by
        by_contra hnot'
        have h3eq : edgeOf 0 2 (a + b) x = s((x, (0 : Fin 3)), (x + (a : ZMod M) + (b : ZMod M), 2)) := by
          dsimp only [edgeOf]; push_cast; rw [add_assoc]
        exact h3' (h3eq ▸ Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hH02,
          fun hm ↦ hnot' (SimpleGraph.mem_edgeFinset.mp hm)⟩)
      let tri : Finset (ZMod M × Fin 3) :=
        {(x, 0), (x + (a : ZMod M), 1), (x + (a : ZMod M) + (b : ZMod M), 2)}
      have htri3 : H'.IsNClique 3 tri := by
        refine SimpleGraph.is3Clique_iff.mpr ⟨(x, 0), (x + (a : ZMod M), 1),
          (x + (a : ZMod M) + (b : ZMod M), 2), hH'01, hH'02, hH'12, rfl⟩
      exact hH'free tri htri3
    have hS2_eq : S2.card = dLayer 1 2 b := by
      refine Finset.card_bij (fun x _ ↦ x + (a : ZMod M)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h
        exact add_right_cancel h
      · intro y hy
        refine ⟨y - (a : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel y _⟩
        rw [sub_add_cancel]
        exact (Finset.mem_filter.mp hy).2
    have hM_le : M ≤ dLayer 0 1 a + dLayer 1 2 b + dLayer 0 2 (a + b) := by
      have hc := Finset.card_le_card hcover
      rw [Finset.card_univ, ZMod.card M] at hc
      have hu1 := Finset.card_union_le (S1 ∪ S2) S3
      have hu2 := Finset.card_union_le S1 S2
      have hS1 : S1.card = dLayer 0 1 a := rfl
      have hS3 : S3.card = dLayer 0 2 (a + b) := rfl
      omega
    have hlt1 := ha'.2
    have hlt2 := hb'.2
    have hlt3 := hab'.2
    omega
  · -- Prove #(C \ C') ≤ η * n
    have hdel_bound : (C \ C').card * M ≤ 3 * D.card := by
      calc (C \ C').card * M
          = ∑ _a ∈ C \ C', M := by simp
        _ ≤ ∑ a ∈ C \ C', 3 * (dLayer 0 1 a + dLayer 1 2 a + dLayer 0 2 a) := by
            refine Finset.sum_le_sum (fun a ha ↦ ?_)
            have ha' := Finset.mem_sdiff.mp ha
            have hnot : ¬ (3 * (dLayer 0 1 a + dLayer 1 2 a + dLayer 0 2 a) < M) := fun hlt ↦
              ha'.2 (Finset.mem_filter.mpr ⟨ha'.1, hlt⟩)
            omega
        _ = 3 * ∑ a ∈ C \ C', (dLayer 0 1 a + dLayer 1 2 a + dLayer 0 2 a) := by
            rw [Finset.mul_sum]
        _ ≤ 3 * ∑ a ∈ C, (dLayer 0 1 a + dLayer 1 2 a + dLayer 0 2 a) :=
            Nat.mul_le_mul_left 3 (Finset.sum_le_sum_of_subset (Finset.sdiff_subset))
        _ ≤ 3 * D.card := Nat.mul_le_mul_left 3 hsum_layers
    have hdel_R : ((C \ C').card : ℝ) * (M : ℝ) ≤ 3 * (D.card : ℝ) := by exact_mod_cast hdel_bound
    have hM_pos : (0 : ℝ) < M := by positivity
    have hM_le3n : (M : ℝ) ≤ 3 * (n : ℝ) := by
      have : M ≤ 3 * n := by omega
      exact_mod_cast this
    have hD_lt : 3 * (D.card : ℝ) ≤ η * (n : ℝ) * (M : ℝ) := by
      have h1 : 3 * (D.card : ℝ) < 3 * (ε * ((3 * M : ℕ) : ℝ) ^ 2) := by linarith
      have h2 : 3 * (ε * ((3 * M : ℕ) : ℝ) ^ 2) = (9 / 100 : ℝ) * η * (M : ℝ) * (M : ℝ) := by
        dsimp only [ε]; push_cast; ring
      have h3 : (9 / 100 : ℝ) * η * (M : ℝ) * (M : ℝ) ≤ η * (n : ℝ) * (M : ℝ) := by
        have : (9 / 100 : ℝ) * (M : ℝ) ≤ (n : ℝ) := by linarith
        nlinarith [hη, hM_pos]
      linarith
    exact le_of_mul_le_mul_right (hdel_R.trans hD_lt) hM_pos

/-! ### Section 4: One-Round Schur Hypergraph Container Theorem -/

private def deg2 (G₂ : Finset (ℕ × ℕ)) (A : Finset ℕ) (v : ℕ) : ℕ :=
  (A.filter (fun u ↦ (v, u) ∈ G₂)).card

private def schurLink (A : Finset ℕ) (v : ℕ) : Finset (ℕ × ℕ) :=
  ((A.erase v) ×ˢ (A.erase v)).filter (fun p ↦
    p.1 ≠ p.2 ∧ (v + p.1 = p.2 ∨ v + p.2 = p.1 ∨ p.1 + p.2 = v))

private def deg3 (A : Finset ℕ) (v : ℕ) : ℕ :=
  (schurLink A v).card

private lemma schurLink_symm {A : Finset ℕ} {v x y : ℕ}
    (h : (x, y) ∈ schurLink A v) : (y, x) ∈ schurLink A v := by
  rw [schurLink, Finset.mem_filter, Finset.mem_product] at h ⊢
  refine ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, ?_⟩
  rcases h.2.2 with h1 | h2 | h3
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (add_comm x y ▸ h3))

private lemma schurLink_codeg_le_two (A : Finset ℕ) (hApos : ∀ x ∈ A, 1 ≤ x) (v w : ℕ) :
    ((A.erase v).filter (fun u ↦ (w, u) ∈ schurLink A v)).card ≤ 2 := by
  by_cases hv : v ≤ w
  · have hsub : (A.erase v).filter (fun u ↦ (w, u) ∈ schurLink A v) ⊆ {v + w, w - v} := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hu1 := hApos u (Finset.mem_of_mem_erase hu.1)
      have hlink := (Finset.mem_filter.mp hu.2).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hlink.2 with h1 | h2 | h3 <;> omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · have hsub : (A.erase v).filter (fun u ↦ (w, u) ∈ schurLink A v) ⊆ {v + w, v - w} := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hu1 := hApos u (Finset.mem_of_mem_erase hu.1)
      have hlink := (Finset.mem_filter.mp hu.2).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hlink.2 with h1 | h2 | h3 <;> omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private lemma schur_triple_v_le_two (B : Finset ℕ) {p : ℕ × ℕ} (_hne : p.1 ≠ p.2) :
    (B.filter (fun v ↦ v + p.1 = p.2 ∨ v + p.2 = p.1 ∨ p.1 + p.2 = v)).card ≤ 2 := by
  by_cases h12 : p.1 < p.2
  · have hsub : B.filter (fun v ↦ v + p.1 = p.2 ∨ v + p.2 = p.1 ∨ p.1 + p.2 = v) ⊆
        {p.2 - p.1, p.1 + p.2} := by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h with h1 | h2 | h3 <;> omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hsub : B.filter (fun v ↦ v + p.1 = p.2 ∨ v + p.2 = p.1 ∨ p.1 + p.2 = v) ⊆
        {p.1 - p.2, p.1 + p.2} := by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h with h1 | h2 | h3 <;> omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private def pickA (D : ℕ) (G₂ : Finset (ℕ × ℕ)) (A : Finset ℕ) (h : ∃ v ∈ A, D ≤ deg2 G₂ A v) : ℕ :=
  (A.filter (fun v ↦ D ≤ deg2 G₂ A v)).min'
    (by rcases h with ⟨v, hv, hd⟩; exact ⟨v, Finset.mem_filter.mpr ⟨hv, hd⟩⟩)

private lemma pickA_mem {D : ℕ} {G₂ : Finset (ℕ × ℕ)} {A : Finset ℕ}
    (h : ∃ v ∈ A, D ≤ deg2 G₂ A v) : pickA D G₂ A h ∈ A :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private lemma pickA_deg {D : ℕ} {G₂ : Finset (ℕ × ℕ)} {A : Finset ℕ}
    (h : ∃ v ∈ A, D ≤ deg2 G₂ A v) : D ≤ deg2 G₂ A (pickA D G₂ A h) := by
  dsimp only [pickA]
  exact (Finset.mem_filter.mp (Finset.min'_mem (A.filter (fun v ↦ D ≤ deg2 G₂ A v)) _)).2

private def pickB (τ : ℕ) (A : Finset ℕ) (h : ∃ v ∈ A, τ ≤ deg3 A v) : ℕ :=
  (A.filter (fun v ↦ τ ≤ deg3 A v)).min'
    (by rcases h with ⟨v, hv, hd⟩; exact ⟨v, Finset.mem_filter.mpr ⟨hv, hd⟩⟩)

private lemma pickB_mem {τ : ℕ} {A : Finset ℕ} (h : ∃ v ∈ A, τ ≤ deg3 A v) :
    pickB τ A h ∈ A :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private lemma pickB_deg {τ : ℕ} {A : Finset ℕ} (h : ∃ v ∈ A, τ ≤ deg3 A v) :
    τ ≤ deg3 A (pickB τ A h) := by
  dsimp only [pickB]
  exact (Finset.mem_filter.mp (Finset.min'_mem (A.filter (fun v ↦ τ ≤ deg3 A v)) _)).2

private def runAlg (τ D : ℕ) (I A : Finset ℕ) (G₂ : Finset (ℕ × ℕ)) :
    Finset ℕ × Finset ℕ × Finset ℕ × Finset (ℕ × ℕ) :=
  if hA : ∃ v ∈ A, D ≤ deg2 G₂ A v then
    let v := pickA D G₂ A hA
    have hvA : v ∈ A := pickA_mem hA
    if v ∈ I then
      let S := insert v (A.filter (fun u ↦ (v, u) ∈ G₂))
      have _hlt : (A \ S).card < A.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset (by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_filter] at hx
          rcases hx with rfl | ⟨hxA, _⟩ <;> assumption) ⟨v, Finset.mem_insert_self v _⟩)
      let res := runAlg τ D I (A \ S) G₂
      (res.1, insert v res.2.1, res.2.2.1, (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2)
    else
      have _hlt : (A.erase v).card < A.card := Finset.card_erase_lt_of_mem hvA
      let res := runAlg τ D I (A.erase v) G₂
      (res.1, res.2.1, res.2.2.1, (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2)
  else if hB : ∃ v ∈ A, τ ≤ deg3 A v then
    let v := pickB τ A hB
    have hvA : v ∈ A := pickB_mem hB
    have _hlt : (A.erase v).card < A.card := Finset.card_erase_lt_of_mem hvA
    if v ∈ I then
      let L := schurLink A v
      let res := runAlg τ D I (A.erase v) (G₂ ∪ L)
      (res.1, res.2.1, insert v res.2.2.1, (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2)
    else
      let res := runAlg τ D I (A.erase v) G₂
      (res.1, res.2.1, res.2.2.1, (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2)
  else
    (A, ∅, ∅, G₂ ∩ (A ×ˢ A))
termination_by A.card

private lemma runAlg_ruleA_in {τ D : ℕ} {I A : Finset ℕ} {G₂ : Finset (ℕ × ℕ)}
    (hA : ∃ v ∈ A, D ≤ deg2 G₂ A v) (hI : pickA D G₂ A hA ∈ I) :
    let v := pickA D G₂ A hA
    let S := insert v (A.filter (fun u ↦ (v, u) ∈ G₂))
    let res := runAlg τ D I (A \ S) G₂
    runAlg τ D I A G₂ = (res.1, insert v res.2.1, res.2.2.1, (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2) := by
  dsimp only
  conv_lhs => rw [runAlg]
  simp only [hA, ↓reduceDIte, hI, ↓reduceIte]

private lemma runAlg_ruleA_out {τ D : ℕ} {I A : Finset ℕ} {G₂ : Finset (ℕ × ℕ)}
    (hA : ∃ v ∈ A, D ≤ deg2 G₂ A v) (hI : pickA D G₂ A hA ∉ I) :
    let v := pickA D G₂ A hA
    let res := runAlg τ D I (A.erase v) G₂
    runAlg τ D I A G₂ = (res.1, res.2.1, res.2.2.1, (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2) := by
  dsimp only
  conv_lhs => rw [runAlg]
  simp only [hA, ↓reduceDIte, hI, ↓reduceIte]

private lemma runAlg_ruleB_in {τ D : ℕ} {I A : Finset ℕ} {G₂ : Finset (ℕ × ℕ)}
    (hA : ¬ ∃ v ∈ A, D ≤ deg2 G₂ A v) (hB : ∃ v ∈ A, τ ≤ deg3 A v)
    (hI : pickB τ A hB ∈ I) :
    let v := pickB τ A hB
    let res := runAlg τ D I (A.erase v) (G₂ ∪ schurLink A v)
    runAlg τ D I A G₂ = (res.1, res.2.1, insert v res.2.2.1, (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2) := by
  dsimp only
  conv_lhs => rw [runAlg]
  simp only [hA, hB, ↓reduceDIte, hI, ↓reduceIte]

private lemma runAlg_ruleB_out {τ D : ℕ} {I A : Finset ℕ} {G₂ : Finset (ℕ × ℕ)}
    (hA : ¬ ∃ v ∈ A, D ≤ deg2 G₂ A v) (hB : ∃ v ∈ A, τ ≤ deg3 A v)
    (hI : pickB τ A hB ∉ I) :
    let v := pickB τ A hB
    let res := runAlg τ D I (A.erase v) G₂
    runAlg τ D I A G₂ = (res.1, res.2.1, res.2.2.1, (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2) := by
  dsimp only
  conv_lhs => rw [runAlg]
  simp only [hA, hB, ↓reduceDIte, hI, ↓reduceIte]

private lemma runAlg_stop {τ D : ℕ} {I A : Finset ℕ} {G₂ : Finset (ℕ × ℕ)}
    (hA : ¬ ∃ v ∈ A, D ≤ deg2 G₂ A v)
    (hB : ¬ ∃ v ∈ A, τ ≤ deg3 A v) :
    runAlg τ D I A G₂ = (A, ∅, ∅, G₂ ∩ (A ×ˢ A)) := by
  conv_lhs => rw [runAlg]
  simp only [hA, hB, ↓reduceDIte]

private lemma runAlg_basic (τ D : ℕ) (I : Finset ℕ) :
    ∀ (k : ℕ) (A : Finset ℕ) (G₂ : Finset (ℕ × ℕ)), A.card ≤ k →
      (runAlg τ D I A G₂).1 ⊆ A ∧
      (runAlg τ D I A G₂).2.1 ⊆ A ∩ I ∧
      (runAlg τ D I A G₂).2.2.1 ⊆ A ∩ I ∧
      (∀ v ∈ (runAlg τ D I A G₂).1, deg3 (runAlg τ D I A G₂).1 v < τ) ∧
      G₂ ∩ (A ×ˢ A) ⊆ (runAlg τ D I A G₂).2.2.2 ∧
      (runAlg τ D I A G₂).2.2.2 ⊆ A ×ˢ A := by
  intro k
  induction k with
  | zero =>
    intro A G₂ hk
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hA0
    rw [runAlg_stop (by simp) (by simp)]
    simp
  | succ k ih =>
    intro A G₂ hk
    by_cases hA : ∃ v ∈ A, D ≤ deg2 G₂ A v
    · set v := pickA D G₂ A hA
      have hvA : v ∈ A := pickA_mem hA
      by_cases hvI : v ∈ I
      · rw [runAlg_ruleA_in hA hvI]; dsimp only
        set S := insert v (A.filter (fun u ↦ (v, u) ∈ G₂))
        have hSsub : S ⊆ A := by
          intro x hx; simp only [S, Finset.mem_insert, Finset.mem_filter] at hx
          rcases hx with rfl | ⟨hxA, _⟩ <;> assumption
        have hlt : (A \ S).card ≤ k := by
          have := Finset.card_lt_card (Finset.sdiff_ssubset hSsub ⟨v, Finset.mem_insert_self v _⟩)
          omega
        rcases ih (A \ S) G₂ hlt with ⟨h1, h2, h3, h4, _, h6⟩
        exact ⟨h1.trans Finset.sdiff_subset,
          Finset.insert_subset (Finset.mem_inter.mpr ⟨hvA, hvI⟩)
            (h2.trans (Finset.inter_subset_inter_right Finset.sdiff_subset)),
          h3.trans (Finset.inter_subset_inter_right Finset.sdiff_subset),
          h4, Finset.subset_union_left,
          Finset.union_subset Finset.inter_subset_right
            (h6.trans (Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset))⟩
      · rw [runAlg_ruleA_out hA hvI]; dsimp only
        have hlt : (A.erase v).card ≤ k := by have := Finset.card_erase_lt_of_mem hvA; omega
        rcases ih (A.erase v) G₂ hlt with ⟨h1, h2, h3, h4, _, h6⟩
        exact ⟨h1.trans (Finset.erase_subset v A),
          h2.trans (Finset.inter_subset_inter_right (Finset.erase_subset v A)),
          h3.trans (Finset.inter_subset_inter_right (Finset.erase_subset v A)),
          h4, Finset.subset_union_left,
          Finset.union_subset Finset.inter_subset_right
            (h6.trans (Finset.product_subset_product (Finset.erase_subset v A) (Finset.erase_subset v A)))⟩
    · by_cases hB : ∃ v ∈ A, τ ≤ deg3 A v
      · set v := pickB τ A hB
        have hvA : v ∈ A := pickB_mem hB
        have hlt : (A.erase v).card ≤ k := by have := Finset.card_erase_lt_of_mem hvA; omega
        by_cases hvI : v ∈ I
        · rw [runAlg_ruleB_in hA hB hvI]; dsimp only
          rcases ih (A.erase v) (G₂ ∪ schurLink A v) hlt with ⟨h1, h2, h3, h4, _, h6⟩
          exact ⟨h1.trans (Finset.erase_subset v A),
            h2.trans (Finset.inter_subset_inter_right (Finset.erase_subset v A)),
            Finset.insert_subset (Finset.mem_inter.mpr ⟨hvA, hvI⟩)
              (h3.trans (Finset.inter_subset_inter_right (Finset.erase_subset v A))),
            h4, Finset.subset_union_left,
            Finset.union_subset Finset.inter_subset_right
              (h6.trans (Finset.product_subset_product (Finset.erase_subset v A) (Finset.erase_subset v A)))⟩
        · rw [runAlg_ruleB_out hA hB hvI]; dsimp only
          rcases ih (A.erase v) G₂ hlt with ⟨h1, h2, h3, h4, _, h6⟩
          exact ⟨h1.trans (Finset.erase_subset v A),
            h2.trans (Finset.inter_subset_inter_right (Finset.erase_subset v A)),
            h3.trans (Finset.inter_subset_inter_right (Finset.erase_subset v A)),
            h4, Finset.subset_union_left,
            Finset.union_subset Finset.inter_subset_right
              (h6.trans (Finset.product_subset_product (Finset.erase_subset v A) (Finset.erase_subset v A)))⟩
      · rw [runAlg_stop hA hB]; dsimp only
        refine ⟨Finset.Subset.rfl, Finset.empty_subset _, Finset.empty_subset _, ?_,
          Finset.Subset.rfl, Finset.inter_subset_right⟩
        intro v hv
        by_contra hge
        exact hB ⟨v, hv, not_lt.mp hge⟩

private lemma runAlg_cover (τ D : ℕ) {I : Finset ℕ} (hsf : IsSumFree (I : Set ℕ)) :
    ∀ (k : ℕ) (A : Finset ℕ) (G₂ : Finset (ℕ × ℕ)), A.card ≤ k →
      (∀ p ∈ G₂, ¬ (p.1 ∈ I ∧ p.2 ∈ I)) →
      I ∩ A ⊆ (runAlg τ D I A G₂).1 ∪ (runAlg τ D I A G₂).2.1 ∪ (runAlg τ D I A G₂).2.2.1 := by
  intro k
  induction k with
  | zero =>
    intro A G₂ hk _
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hA0; simp
  | succ k ih =>
    intro A G₂ hk hind
    by_cases hA : ∃ v ∈ A, D ≤ deg2 G₂ A v
    · set v := pickA D G₂ A hA
      have hvA : v ∈ A := pickA_mem hA
      by_cases hvI : v ∈ I
      · rw [runAlg_ruleA_in hA hvI]; dsimp only
        set S := insert v (A.filter (fun u ↦ (v, u) ∈ G₂))
        have hSsub : S ⊆ A := by
          intro x hx; simp only [S, Finset.mem_insert, Finset.mem_filter] at hx
          rcases hx with rfl | ⟨hxA, _⟩ <;> assumption
        have hlt : (A \ S).card ≤ k := by
          have := Finset.card_lt_card (Finset.sdiff_ssubset hSsub ⟨v, Finset.mem_insert_self v _⟩)
          omega
        have hrec := ih (A \ S) G₂ hlt hind
        intro x hx
        rw [Finset.mem_inter] at hx
        by_cases hxv : x = v
        · subst hxv
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self v _))
        · have hxS : x ∉ S := by
            intro hxS
            simp only [S, Finset.mem_insert, Finset.mem_filter] at hxS
            rcases hxS with rfl | ⟨_, hvu⟩
            · exact hxv rfl
            · exact hind (v, x) hvu ⟨hvI, hx.1⟩
          have hxmem := hrec (Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨hx.2, hxS⟩⟩)
          simp only [Finset.mem_union, Finset.mem_insert] at hxmem ⊢
          tauto
      · rw [runAlg_ruleA_out hA hvI]; dsimp only
        have hlt : (A.erase v).card ≤ k := by have := Finset.card_erase_lt_of_mem hvA; omega
        have hrec := ih (A.erase v) G₂ hlt hind
        intro x hx
        rw [Finset.mem_inter] at hx
        have hxv : x ≠ v := fun h ↦ hvI (h ▸ hx.1)
        exact hrec (Finset.mem_inter.mpr ⟨hx.1, Finset.mem_erase.mpr ⟨hxv, hx.2⟩⟩)
    · by_cases hB : ∃ v ∈ A, τ ≤ deg3 A v
      · set v := pickB τ A hB
        have hvA : v ∈ A := pickB_mem hB
        have hlt : (A.erase v).card ≤ k := by have := Finset.card_erase_lt_of_mem hvA; omega
        by_cases hvI : v ∈ I
        · rw [runAlg_ruleB_in hA hB hvI]; dsimp only
          have hind' : ∀ p ∈ G₂ ∪ schurLink A v, ¬ (p.1 ∈ I ∧ p.2 ∈ I) := by
            intro p hp ⟨hp1, hp2⟩
            rcases Finset.mem_union.mp hp with hpG | hpL
            · exact hind p hpG ⟨hp1, hp2⟩
            · have hcond := (Finset.mem_filter.mp hpL).2.2
              rcases hcond with h1 | h2 | h3
              · have := (isSumFree_iff.mp hsf) v (Finset.mem_coe.mpr hvI) p.1 (Finset.mem_coe.mpr hp1)
                rw [h1] at this; exact this (Finset.mem_coe.mpr hp2)
              · have := (isSumFree_iff.mp hsf) v (Finset.mem_coe.mpr hvI) p.2 (Finset.mem_coe.mpr hp2)
                rw [h2] at this; exact this (Finset.mem_coe.mpr hp1)
              · have := (isSumFree_iff.mp hsf) p.1 (Finset.mem_coe.mpr hp1) p.2 (Finset.mem_coe.mpr hp2)
                rw [h3] at this; exact this (Finset.mem_coe.mpr hvI)
          have hrec := ih (A.erase v) (G₂ ∪ schurLink A v) hlt hind'
          intro x hx
          rw [Finset.mem_inter] at hx
          by_cases hxv : x = v
          · subst hxv
            exact Finset.mem_union_right _ (Finset.mem_insert_self v _)
          · have hxmem := hrec (Finset.mem_inter.mpr ⟨hx.1, Finset.mem_erase.mpr ⟨hxv, hx.2⟩⟩)
            simp only [Finset.mem_union, Finset.mem_insert] at hxmem ⊢
            tauto
        · rw [runAlg_ruleB_out hA hB hvI]; dsimp only
          have hrec := ih (A.erase v) G₂ hlt hind
          intro x hx
          rw [Finset.mem_inter] at hx
          have hxv : x ≠ v := fun h ↦ hvI (h ▸ hx.1)
          exact hrec (Finset.mem_inter.mpr ⟨hx.1, Finset.mem_erase.mpr ⟨hxv, hx.2⟩⟩)
      · rw [runAlg_stop hA hB]; dsimp only
        intro x hx
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hx).2)

private lemma runAlg_reconstruct (τ D : ℕ) (I T₀ : Finset ℕ) :
    ∀ (k : ℕ) (A : Finset ℕ) (G₂ : Finset (ℕ × ℕ)), A.card ≤ k →
      (runAlg τ D I A G₂).2.1 ∪ (runAlg τ D I A G₂).2.2.1 ⊆ T₀ → T₀ ⊆ I →
      runAlg τ D T₀ A G₂ = runAlg τ D I A G₂ := by
  intro k
  induction k with
  | zero =>
    intro A G₂ hk _ _
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hA0
    rw [runAlg_stop (by simp) (by simp), runAlg_stop (by simp) (by simp)]
  | succ k ih =>
    intro A G₂ hk hsub hT0I
    by_cases hA : ∃ v ∈ A, D ≤ deg2 G₂ A v
    · set v := pickA D G₂ A hA
      have hvA : v ∈ A := pickA_mem hA
      by_cases hvI : v ∈ I
      · rw [runAlg_ruleA_in hA hvI] at hsub ⊢
        dsimp only at hsub ⊢
        have hvT0 : v ∈ T₀ := hsub (Finset.mem_union_left _ (Finset.mem_insert_self v _))
        rw [runAlg_ruleA_in hA hvT0]
        set S := insert v (A.filter (fun u ↦ (v, u) ∈ G₂))
        have hSsub : S ⊆ A := by
          intro x hx; simp only [S, Finset.mem_insert, Finset.mem_filter] at hx
          rcases hx with rfl | ⟨hxA, _⟩ <;> assumption
        have hlt : (A \ S).card ≤ k := by
          have := Finset.card_lt_card (Finset.sdiff_ssubset hSsub ⟨v, Finset.mem_insert_self v _⟩)
          omega
        have hsub' : (runAlg τ D I (A \ S) G₂).2.1 ∪ (runAlg τ D I (A \ S) G₂).2.2.1 ⊆ T₀ := by
          intro x hx; exact hsub (by simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto)
        rw [ih (A \ S) G₂ hlt hsub' hT0I]
      · rw [runAlg_ruleA_out hA hvI] at hsub ⊢
        dsimp only at hsub ⊢
        have hvT0 : v ∉ T₀ := fun hm ↦ hvI (hT0I hm)
        rw [runAlg_ruleA_out hA hvT0]
        have hlt : (A.erase v).card ≤ k := by have := Finset.card_erase_lt_of_mem hvA; omega
        rw [ih (A.erase v) G₂ hlt hsub hT0I]
    · by_cases hB : ∃ v ∈ A, τ ≤ deg3 A v
      · set v := pickB τ A hB
        have hvA : v ∈ A := pickB_mem hB
        have hlt : (A.erase v).card ≤ k := by have := Finset.card_erase_lt_of_mem hvA; omega
        by_cases hvI : v ∈ I
        · rw [runAlg_ruleB_in hA hB hvI] at hsub ⊢
          dsimp only at hsub ⊢
          have hvT0 : v ∈ T₀ := hsub (Finset.mem_union_right _ (Finset.mem_insert_self v _))
          rw [runAlg_ruleB_in hA hB hvT0]
          have hsub' : (runAlg τ D I (A.erase v) (G₂ ∪ schurLink A v)).2.1 ∪
              (runAlg τ D I (A.erase v) (G₂ ∪ schurLink A v)).2.2.1 ⊆ T₀ := by
            intro x hx; exact hsub (by simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto)
          rw [ih (A.erase v) (G₂ ∪ schurLink A v) hlt hsub' hT0I]
        · rw [runAlg_ruleB_out hA hB hvI] at hsub ⊢
          dsimp only at hsub ⊢
          have hvT0 : v ∉ T₀ := fun hm ↦ hvI (hT0I hm)
          rw [runAlg_ruleB_out hA hB hvT0]
          rw [ih (A.erase v) G₂ hlt hsub hT0I]
      · rw [runAlg_stop hA hB, runAlg_stop hA hB]

private lemma deg2_mono {G₂ : Finset (ℕ × ℕ)} {A' A : Finset ℕ} (hsub : A' ⊆ A) (w : ℕ) :
    deg2 G₂ A' w ≤ deg2 G₂ A w :=
  Finset.card_le_card (fun _ hu ↦ Finset.mem_filter.mpr
    ⟨hsub (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩)

private lemma runAlg_bounds (τ D : ℕ) (hD : 1 ≤ D) (I : Finset ℕ) :
    ∀ (k : ℕ) (A : Finset ℕ) (G₂ : Finset (ℕ × ℕ)), A.card ≤ k →
      (∀ x ∈ A, 1 ≤ x) →
      (∀ p ∈ G₂, p.1 ≠ p.2) →
      (∀ p ∈ G₂, (p.2, p.1) ∈ G₂) →
      (∀ w ∈ A, deg2 G₂ A w ≤ D + 1) →
      (D + 1) * (runAlg τ D I A G₂).2.1.card ≤ A.card ∧
      (runAlg τ D I A G₂).2.2.2.card ≤ 2 * (D + 1) * A.card ∧
      (∀ p ∈ (runAlg τ D I A G₂).2.2.2, p.1 ≠ p.2) ∧
      τ * (runAlg τ D I A G₂).2.2.1.card ≤
        ∑ p ∈ (runAlg τ D I A G₂).2.2.2, ((runAlg τ D I A G₂).2.2.1.filter
          (fun v ↦ v + p.1 = p.2 ∨ v + p.2 = p.1 ∨ p.1 + p.2 = v)).card := by
  intro k
  induction k with
  | zero =>
    intro A G₂ hk _ _ _ _
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hA0
    rw [runAlg_stop (by simp) (by simp)]; simp
  | succ k ih =>
    intro A G₂ hk hApos hirr hsym hdeg
    have hstep_edges : ∀ (S : Finset ℕ), S ⊆ A →
        ((G₂ ∩ (A ×ˢ A)) \ ((A \ S) ×ˢ (A \ S))).card ≤ 2 * (D + 1) * S.card := by
      intro S hSsub
      set E_out := (G₂ ∩ (A ×ˢ A)) \ ((A \ S) ×ˢ (A \ S))
      let E1 := (S ×ˢ A).filter (fun p ↦ p ∈ G₂)
      let E2 := (A ×ˢ S).filter (fun p ↦ p ∈ G₂)
      have hcov : E_out ⊆ E1 ∪ E2 := by
        intro p hp
        rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_product, Finset.mem_product] at hp
        rw [Finset.mem_union]
        by_cases hp1 : p.1 ∈ S
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp.1.2.2⟩, hp.1.1⟩)
        · right
          have hp2 : p.2 ∈ S := by
            by_contra hp2
            exact hp.2 ⟨Finset.mem_sdiff.mpr ⟨hp.1.2.1, hp1⟩,
                        Finset.mem_sdiff.mpr ⟨hp.1.2.2, hp2⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2.1, hp2⟩, hp.1.1⟩
      have hE1 : E1.card ≤ (D + 1) * S.card := by
        rw [Finset.card_filter, Finset.sum_product]
        calc ∑ x ∈ S, ∑ y ∈ A, (if (x, y) ∈ G₂ then 1 else 0)
            = ∑ x ∈ S, deg2 G₂ A x := by
                refine Finset.sum_congr rfl (fun x _ ↦ ?_)
                rw [deg2, Finset.card_filter]
          _ ≤ ∑ _x ∈ S, (D + 1) := Finset.sum_le_sum (fun x hx ↦ hdeg x (hSsub hx))
          _ = S.card * (D + 1) := by simp
          _ = (D + 1) * S.card := mul_comm _ _
      have hE2 : E2.card ≤ (D + 1) * S.card := by
        have hbij : E2.card ≤ E1.card := by
          refine Finset.card_le_card_of_injOn Prod.swap (fun p hp ↦ ?_)
            (fun _ _ _ _ h ↦ Prod.swap_injective h)
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hsym p hp.2⟩
        exact hbij.trans hE1
      have hu := (Finset.card_le_card hcov).trans (Finset.card_union_le E1 E2)
      have h2m : 2 * (D + 1) * S.card = (D + 1) * S.card + (D + 1) * S.card := by ring
      omega
    by_cases hA : ∃ v ∈ A, D ≤ deg2 G₂ A v
    · set v := pickA D G₂ A hA
      have hvA : v ∈ A := pickA_mem hA
      have hvdeg : D ≤ deg2 G₂ A v := pickA_deg hA
      by_cases hvI : v ∈ I
      · rw [runAlg_ruleA_in hA hvI]; dsimp only
        set S := insert v (A.filter (fun u ↦ (v, u) ∈ G₂))
        have hSsub : S ⊆ A := by
          intro x hx; simp only [S, Finset.mem_insert, Finset.mem_filter] at hx
          rcases hx with rfl | ⟨hxA, _⟩ <;> assumption
        have hv_not_N : v ∉ A.filter (fun u ↦ (v, u) ∈ G₂) :=
          fun h ↦ hirr (v, v) (Finset.mem_filter.mp h).2 rfl
        have hScard : D + 1 ≤ S.card := by
          rw [Finset.card_insert_of_notMem hv_not_N]; exact Nat.add_le_add_right hvdeg 1
        have hsd : (A \ S).card + S.card = A.card := Finset.card_sdiff_add_card_eq_card hSsub
        have hlt : (A \ S).card ≤ k := by omega
        have hbas := runAlg_basic τ D I (A \ S).card (A \ S) G₂ le_rfl
        rcases ih (A \ S) G₂ hlt (fun x hx ↦ hApos x (Finset.sdiff_subset hx)) hirr hsym
            (fun w hw ↦ (deg2_mono Finset.sdiff_subset w).trans (hdeg w (Finset.sdiff_subset hw)))
          with ⟨hTA, hE, hEirr, hTB⟩
        set res := runAlg τ D I (A \ S) G₂
        have hv_not_TA : v ∉ res.2.1 := fun hm ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hbas.2.1 hm)).1).2 (Finset.mem_insert_self v _)
        refine ⟨?_, ?_, ?_, hTB.trans (Finset.sum_le_sum_of_subset Finset.subset_union_right)⟩
        · rw [Finset.card_insert_of_notMem hv_not_TA]
          have h1 : (D + 1) * (res.2.1.card + 1) = (D + 1) * res.2.1.card + (D + 1) := by ring
          omega
        · have hEsub : (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2 ⊆
              ((G₂ ∩ (A ×ˢ A)) \ ((A \ S) ×ˢ (A \ S))) ∪ res.2.2.2 := by
            intro p hp
            rcases Finset.mem_union.mp hp with hpG | hpR
            · by_cases hpAS : p ∈ (A \ S) ×ˢ (A \ S)
              · exact Finset.mem_union_right _ (hbas.2.2.2.2.1 (Finset.mem_inter.mpr
                  ⟨(Finset.mem_inter.mp hpG).1, hpAS⟩))
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpG, hpAS⟩)
            · exact Finset.mem_union_right _ hpR
          have hu := (Finset.card_le_card hEsub).trans (Finset.card_union_le _ _)
          have hout := hstep_edges S hSsub
          have hmul : 2 * (D + 1) * (A \ S).card + 2 * (D + 1) * S.card = 2 * (D + 1) * A.card := by
            rw [← Nat.mul_add, hsd]
          omega
        · intro p hp
          rcases Finset.mem_union.mp hp with hpG | hpR
          · exact hirr p (Finset.mem_inter.mp hpG).1
          · exact hEirr p hpR
      · rw [runAlg_ruleA_out hA hvI]; dsimp only
        have hsd : (A.erase v).card + 1 = A.card := by
          rw [Finset.card_erase_of_mem hvA]; have := Finset.card_pos.mpr ⟨v, hvA⟩; omega
        have hlt : (A.erase v).card ≤ k := by omega
        have hbas := runAlg_basic τ D I (A.erase v).card (A.erase v) G₂ le_rfl
        rcases ih (A.erase v) G₂ hlt (fun x hx ↦ hApos x (Finset.erase_subset v A hx)) hirr hsym
            (fun w hw ↦ (deg2_mono (Finset.erase_subset v A) w).trans
              (hdeg w (Finset.erase_subset v A hw)))
          with ⟨hTA, hE, hEirr, hTB⟩
        set res := runAlg τ D I (A.erase v) G₂
        refine ⟨hTA.trans (by omega), ?_, ?_,
          hTB.trans (Finset.sum_le_sum_of_subset Finset.subset_union_right)⟩
        · have hSsub : ({v} : Finset ℕ) ⊆ A := Finset.singleton_subset_iff.mpr hvA
          have her : A \ {v} = A.erase v := by ext x; simp [Finset.mem_erase, and_comm]
          have hEsub : (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2 ⊆
              ((G₂ ∩ (A ×ˢ A)) \ ((A \ {v}) ×ˢ (A \ {v}))) ∪ res.2.2.2 := by
            intro p hp
            rcases Finset.mem_union.mp hp with hpG | hpR
            · by_cases hpAS : p ∈ (A \ {v}) ×ˢ (A \ {v})
              · exact Finset.mem_union_right _ (hbas.2.2.2.2.1 (Finset.mem_inter.mpr
                  ⟨(Finset.mem_inter.mp hpG).1, her ▸ hpAS⟩))
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpG, hpAS⟩)
            · exact Finset.mem_union_right _ hpR
          have hu := (Finset.card_le_card hEsub).trans (Finset.card_union_le _ _)
          have hout := hstep_edges {v} hSsub
          simp only [Finset.card_singleton, mul_one] at hout
          have hmul : 2 * (D + 1) * (A.erase v).card + 2 * (D + 1) = 2 * (D + 1) * A.card := by
            rw [← hsd]; ring
          omega
        · intro p hp
          rcases Finset.mem_union.mp hp with hpG | hpR
          · exact hirr p (Finset.mem_inter.mp hpG).1
          · exact hEirr p hpR
    · by_cases hB : ∃ v ∈ A, τ ≤ deg3 A v
      · set v := pickB τ A hB
        have hvA : v ∈ A := pickB_mem hB
        have hvdeg3 : τ ≤ deg3 A v := pickB_deg hB
        have hsd : (A.erase v).card + 1 = A.card := by
          rw [Finset.card_erase_of_mem hvA]; have := Finset.card_pos.mpr ⟨v, hvA⟩; omega
        have hlt : (A.erase v).card ≤ k := by omega
        by_cases hvI : v ∈ I
        · rw [runAlg_ruleB_in hA hB hvI]; dsimp only
          set L := schurLink A v
          have hirr' : ∀ p ∈ G₂ ∪ L, p.1 ≠ p.2 := by
            intro p hp
            rcases Finset.mem_union.mp hp with hpG | hpL
            · exact hirr p hpG
            · exact (Finset.mem_filter.mp hpL).2.1
          have hsym' : ∀ p ∈ G₂ ∪ L, (p.2, p.1) ∈ G₂ ∪ L := by
            intro p hp
            rcases Finset.mem_union.mp hp with hpG | hpL
            · exact Finset.mem_union_left _ (hsym p hpG)
            · exact Finset.mem_union_right _ (schurLink_symm hpL)
          have hdeg' : ∀ w ∈ A.erase v, deg2 (G₂ ∪ L) (A.erase v) w ≤ D + 1 := by
            intro w hw
            have hwA : w ∈ A := Finset.mem_of_mem_erase hw
            have hltD : deg2 G₂ A w < D := by
              by_contra hge; exact hA ⟨w, hwA, not_lt.mp hge⟩
            have hsub_u : (A.erase v).filter (fun u ↦ (w, u) ∈ G₂ ∪ L) ⊆
                (A.erase v).filter (fun u ↦ (w, u) ∈ G₂) ∪
                (A.erase v).filter (fun u ↦ (w, u) ∈ L) := by
              intro u hu
              rw [Finset.mem_filter] at hu
              rcases Finset.mem_union.mp hu.2 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu.1, h1⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu.1, h2⟩)
            have hc1 := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
            have hc2 := deg2_mono (Finset.erase_subset v A) w (G₂ := G₂)
            have hc3 : ((A.erase v).filter (fun u ↦ (w, u) ∈ L)).card ≤ 2 :=
              schurLink_codeg_le_two A hApos v w
            change ((A.erase v).filter (fun u ↦ (w, u) ∈ G₂ ∪ L)).card ≤ D + 1
            change ((A.erase v).filter (fun u ↦ (w, u) ∈ G₂)).card ≤ deg2 G₂ A w at hc2
            omega
          have hbas := runAlg_basic τ D I (A.erase v).card (A.erase v) (G₂ ∪ L) le_rfl
          rcases ih (A.erase v) (G₂ ∪ L) hlt (fun x hx ↦ hApos x (Finset.erase_subset v A hx))
              hirr' hsym' hdeg'
            with ⟨hTA, hE, hEirr, hTB⟩
          set res := runAlg τ D I (A.erase v) (G₂ ∪ L)
          have hv_not_TB : v ∉ res.2.2.1 := fun hm ↦
            (Finset.mem_erase.mp (Finset.mem_inter.mp (hbas.2.2.1 hm)).1).1 rfl
          refine ⟨hTA.trans (by omega), ?_, ?_, ?_⟩
          · have hSsub : ({v} : Finset ℕ) ⊆ A := Finset.singleton_subset_iff.mpr hvA
            have her : A \ {v} = A.erase v := by ext x; simp [Finset.mem_erase, and_comm]
            have hEsub : (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2 ⊆
                ((G₂ ∩ (A ×ˢ A)) \ ((A \ {v}) ×ˢ (A \ {v}))) ∪ res.2.2.2 := by
              intro p hp
              rcases Finset.mem_union.mp hp with hpG | hpR
              · by_cases hpAS : p ∈ (A \ {v}) ×ˢ (A \ {v})
                · exact Finset.mem_union_right _ (hbas.2.2.2.2.1 (Finset.mem_inter.mpr
                    ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hpG).1, her ▸ hpAS⟩))
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpG, hpAS⟩)
              · exact Finset.mem_union_right _ hpR
            have hu := (Finset.card_le_card hEsub).trans (Finset.card_union_le _ _)
            have hout := hstep_edges {v} hSsub
            simp only [Finset.card_singleton, mul_one] at hout
            have hmul : 2 * (D + 1) * (A.erase v).card + 2 * (D + 1) = 2 * (D + 1) * A.card := by
              rw [← hsd]; ring
            omega
          · intro p hp
            rcases Finset.mem_union.mp hp with hpG | hpR
            · exact hirr p (Finset.mem_inter.mp hpG).1
            · exact hEirr p hpR
          · rw [Finset.card_insert_of_notMem hv_not_TB]
            have hL_sub_E : L ⊆ (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2 := by
              intro p hp
              refine Finset.mem_union_right _ (hbas.2.2.2.2.1 (Finset.mem_inter.mpr
                ⟨Finset.mem_union_right _ hp, (Finset.mem_filter.mp hp).1⟩))
            have hsplit : ∀ p ∈ (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2,
                ((insert v res.2.2.1).filter
                  (fun u ↦ u + p.1 = p.2 ∨ u + p.2 = p.1 ∨ p.1 + p.2 = u)).card =
                (res.2.2.1.filter
                  (fun u ↦ u + p.1 = p.2 ∨ u + p.2 = p.1 ∨ p.1 + p.2 = u)).card +
                (if v + p.1 = p.2 ∨ v + p.2 = p.1 ∨ p.1 + p.2 = v then 1 else 0) := by
              intro p _
              rw [Finset.filter_insert]
              split_ifs with hcond
              · rw [Finset.card_insert_of_notMem (fun hm ↦ hv_not_TB (Finset.mem_filter.mp hm).1)]
              · simp
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
            have h1 : τ * res.2.2.1.card ≤
                ∑ p ∈ (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2,
                  (res.2.2.1.filter (fun u ↦ u + p.1 = p.2 ∨ u + p.2 = p.1 ∨ p.1 + p.2 = u)).card :=
              hTB.trans (Finset.sum_le_sum_of_subset Finset.subset_union_right)
            have h2 : L.card ≤ ∑ p ∈ (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2,
                (if v + p.1 = p.2 ∨ v + p.2 = p.1 ∨ p.1 + p.2 = v then 1 else 0) := by
              calc L.card = ∑ _p ∈ L, 1 := by simp
                _ ≤ ∑ p ∈ L, (if v + p.1 = p.2 ∨ v + p.2 = p.1 ∨ p.1 + p.2 = v then 1 else 0) := by
                    refine Finset.sum_le_sum (fun p hp ↦ ?_)
                    simp only [(Finset.mem_filter.mp hp).2.2, ↓reduceIte, le_rfl]
                _ ≤ _ := Finset.sum_le_sum_of_subset hL_sub_E
            have hmul : τ * (res.2.2.1.card + 1) = τ * res.2.2.1.card + τ := by ring
            change τ * (res.2.2.1.card + 1) ≤ _
            rw [hmul]
            exact Nat.add_le_add h1 (hvdeg3.trans h2)
        · rw [runAlg_ruleB_out hA hB hvI]; dsimp only
          have hbas := runAlg_basic τ D I (A.erase v).card (A.erase v) G₂ le_rfl
          rcases ih (A.erase v) G₂ hlt (fun x hx ↦ hApos x (Finset.erase_subset v A hx)) hirr hsym
              (fun w hw ↦ (deg2_mono (Finset.erase_subset v A) w).trans
                (hdeg w (Finset.erase_subset v A hw)))
            with ⟨hTA, hE, hEirr, hTB⟩
          set res := runAlg τ D I (A.erase v) G₂
          refine ⟨hTA.trans (by omega), ?_, ?_,
            hTB.trans (Finset.sum_le_sum_of_subset Finset.subset_union_right)⟩
          · have hSsub : ({v} : Finset ℕ) ⊆ A := Finset.singleton_subset_iff.mpr hvA
            have her : A \ {v} = A.erase v := by ext x; simp [Finset.mem_erase, and_comm]
            have hEsub : (G₂ ∩ (A ×ˢ A)) ∪ res.2.2.2 ⊆
                ((G₂ ∩ (A ×ˢ A)) \ ((A \ {v}) ×ˢ (A \ {v}))) ∪ res.2.2.2 := by
              intro p hp
              rcases Finset.mem_union.mp hp with hpG | hpR
              · by_cases hpAS : p ∈ (A \ {v}) ×ˢ (A \ {v})
                · exact Finset.mem_union_right _ (hbas.2.2.2.2.1 (Finset.mem_inter.mpr
                    ⟨(Finset.mem_inter.mp hpG).1, her ▸ hpAS⟩))
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpG, hpAS⟩)
              · exact Finset.mem_union_right _ hpR
            have hu := (Finset.card_le_card hEsub).trans (Finset.card_union_le _ _)
            have hout := hstep_edges {v} hSsub
            simp only [Finset.card_singleton, mul_one] at hout
            have hmul : 2 * (D + 1) * (A.erase v).card + 2 * (D + 1) = 2 * (D + 1) * A.card := by
              rw [← hsd]; ring
            omega
          · intro p hp
            rcases Finset.mem_union.mp hp with hpG | hpR
            · exact hirr p (Finset.mem_inter.mp hpG).1
            · exact hEirr p hpR
      · rw [runAlg_stop hA hB]; dsimp only
        refine ⟨by simp, ?_, fun p hp ↦ hirr p (Finset.mem_inter.mp hp).1, by simp⟩
        have hcard_E : (G₂ ∩ (A ×ˢ A)).card ≤ (D + 1) * A.card := by
          have hsub : G₂ ∩ (A ×ˢ A) ⊆ (A ×ˢ A).filter (fun p ↦ p ∈ G₂) := by
            intro p hp; rw [Finset.mem_inter] at hp; exact Finset.mem_filter.mpr ⟨hp.2, hp.1⟩
          calc (G₂ ∩ (A ×ˢ A)).card
              ≤ ((A ×ˢ A).filter (fun p ↦ p ∈ G₂)).card := Finset.card_le_card hsub
            _ = ∑ x ∈ A, deg2 G₂ A x := by
                rw [Finset.card_filter, Finset.sum_product]
                refine Finset.sum_congr rfl (fun x _ ↦ ?_)
                rw [deg2, Finset.card_filter]
            _ ≤ ∑ _x ∈ A, (D + 1) := Finset.sum_le_sum hdeg
            _ = A.card * (D + 1) := by simp
            _ = (D + 1) * A.card := mul_comm _ _
        have h2m : 2 * (D + 1) * A.card = (D + 1) * A.card + (D + 1) * A.card := by ring
        omega

private lemma card_subsets_card_le (n s : ℕ) :
    ((Finset.Icc 1 n).powerset.filter (fun T ↦ T.card ≤ s)).card ≤ (n + 1) ^ s := by
  let encode : Finset ℕ → (Fin s → Fin (n + 1)) := fun T i ↦
    let x := (T.sort (· ≤ ·)).getD i.1 0
    if hx : x < n + 1 then ⟨x, hx⟩ else ⟨0, Nat.succ_pos n⟩
  have hinj : Set.InjOn encode
      (((Finset.Icc 1 n).powerset.filter (fun T ↦ T.card ≤ s) : Finset (Finset ℕ)) :
        Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hT₁)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hT₂)
    have hT₁sub := Finset.mem_powerset.mp h1.1
    have hT₂sub := Finset.mem_powerset.mp h2.1
    have hval : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 n → T.card ≤ s →
        ∀ x : ℕ, x ∈ T ↔ ∃ i : Fin s, (encode T i).1 = x ∧ x ≠ 0 := by
      intro T hTsub hTcard x
      have hlen : (T.sort (· ≤ ·)).length = T.card := Finset.length_sort (· ≤ ·)
      constructor
      · intro hxT
        have hxpos : x ≠ 0 := by have := (Finset.mem_Icc.mp (hTsub hxT)).1; omega
        have hxle : x < n + 1 := by have := (Finset.mem_Icc.mp (hTsub hxT)).2; omega
        have hmemL : x ∈ T.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hxT
        rcases List.getElem_of_mem hmemL with ⟨idx, hidx, hget⟩
        refine ⟨⟨idx, by omega⟩, ?_, hxpos⟩
        dsimp only [encode]
        have hgetD : (T.sort (· ≤ ·)).getD idx 0 = x := by
          rw [List.getD_eq_getElem _ _ hidx, hget]
        simp only [hgetD, hxle, ↓reduceDIte]
      · rintro ⟨i, hi, hxne⟩
        dsimp only [encode] at hi
        by_cases hlt : i.1 < (T.sort (· ≤ ·)).length
        · have hmem : (T.sort (· ≤ ·))[i.1] ∈ T :=
            (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
          have hlt_n : (T.sort (· ≤ ·))[i.1] < n + 1 := by
            have := (Finset.mem_Icc.mp (hTsub hmem)).2; omega
          have hgetD : (T.sort (· ≤ ·)).getD i.1 0 = (T.sort (· ≤ ·))[i.1] :=
            List.getD_eq_getElem _ _ hlt
          simp only [hgetD, hlt_n, ↓reduceDIte] at hi
          exact hi ▸ hmem
        · have hgetD : (T.sort (· ≤ ·)).getD i.1 0 = 0 :=
            List.getD_eq_default _ _ (not_lt.mp hlt)
          simp only [hgetD, Nat.succ_pos n, ↓reduceDIte] at hi
          exact absurd hi.symm hxne
    ext x
    rw [hval T₁ hT₁sub h1.2 x, hval T₂ hT₂sub h2.2 x, heq]
  calc ((Finset.Icc 1 n).powerset.filter (fun T ↦ T.card ≤ s)).card
      ≤ (Finset.univ : Finset (Fin s → Fin (n + 1))).card :=
        Finset.card_le_card_of_injOn encode (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = (n + 1) ^ s := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma card_schurPairs_of_deg3_lt {A : Finset ℕ} {τ : ℕ}
    (hApos : ∀ x ∈ A, 1 ≤ x) (hdeg : ∀ v ∈ A, deg3 A v < τ) :
    (schurPairs A).card ≤ A.card * τ + A.card := by
  let diag := (schurPairs A).filter (fun p ↦ p.1 = p.2)
  let off := (schurPairs A).filter (fun p ↦ p.1 ≠ p.2)
  have hsplit : (schurPairs A).card = diag.card + off.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [diag, off, Finset.mem_union, Finset.mem_filter]
      by_cases h : p.1 = p.2 <;> simp [h]
    · rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hdiag : diag.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1).1
    · have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      exact Prod.ext h (by rw [← h1, ← h2, h])
  have hoff : off.card ≤ A.card * τ := by
    have hsub : off ⊆ A.biUnion (fun c ↦ schurLink A c) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hsp := Finset.mem_filter.mp hp'.1
      have hpA := Finset.mem_product.mp hsp.1
      have hcA : p.1 + p.2 ∈ A := hsp.2
      have h1pos := hApos p.1 hpA.1
      have h2pos := hApos p.2 hpA.2
      refine Finset.mem_biUnion.mpr ⟨p.1 + p.2, hcA, Finset.mem_filter.mpr ⟨?_, hp'.2, Or.inr (Or.inr rfl)⟩⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hpA.1⟩,
        Finset.mem_erase.mpr ⟨by omega, hpA.2⟩⟩
    calc off.card ≤ (A.biUnion (fun c ↦ schurLink A c)).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ A, (schurLink A c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ A, τ := Finset.sum_le_sum (fun c hc ↦ (hdeg c hc).le)
      _ = A.card * τ := by simp
  omega

private lemma sqrt_log_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) / (n : ℝ))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (1 / 4 : ℝ))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) / (n : ℝ))
      atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(1 / 4 : ℝ))) ?_
      (by simpa using hpow.const_mul 4)
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : Real.sqrt (n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith
    have hq : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      calc ((n : ℝ) + 1) ^ (1 / 4 : ℝ)
          ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hle (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) hn_pos.le
        _ ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hmul : (Real.sqrt (n : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) ≤
        4 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
      have := mul_le_mul hsq hq (by positivity) (by positivity)
      linarith
    have hdiv : ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) =
        (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]
      conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      congr 1; norm_num
    calc ((Real.sqrt (n : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) / (n : ℝ)
        ≤ (4 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right hmul hn_pos.le
      _ = 4 * (((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ)) := by ring
      _ = 4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hdiv]
  have hprod : Tendsto (fun n : ℕ ↦
      (((Real.sqrt (n : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) / (n : ℝ)) *
      (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (1 / 4 : ℝ))) atTop (nhds (0 * 0)) :=
    h2.mul h1
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by positivity
  field_simp [hpos.ne']

private lemma container_fingerprint_real_bound {δ : ℝ} {n τ D : ℕ}
    (hδ : 0 < δ) (hn : 1 ≤ n)
    (hτ_ge : (δ / 4) * (n : ℝ) ≤ (τ : ℝ))
    (hτ_le : (τ : ℝ) ≤ (δ / 2) * (n : ℝ))
    (hD1_ge : Real.sqrt ((τ : ℝ) / 4) ≤ (D : ℝ) + 1)
    (hD1_le : (D : ℝ) + 1 ≤ Real.sqrt ((τ : ℝ) / 4) + 1) :
    (n : ℝ) / ((D : ℝ) + 1) + (4 * ((D : ℝ) + 1) * (n : ℝ)) / (τ : ℝ) ≤
      (10 / Real.sqrt δ + 16 / δ + 2) * (Real.sqrt (n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ_pos : (0 : ℝ) < τ := by linarith [mul_pos (by positivity : (0 : ℝ) < δ / 4) hn_pos]
  have hsqrt_τ : Real.sqrt (δ * (n : ℝ)) / 4 ≤ Real.sqrt ((τ : ℝ) / 4) := by
    have hle : (δ * (n : ℝ)) / 16 ≤ (τ : ℝ) / 4 := by linarith
    calc Real.sqrt (δ * (n : ℝ)) / 4
        = Real.sqrt ((δ * (n : ℝ)) / 16) := by
          rw [Real.sqrt_div (by positivity), show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt ((τ : ℝ) / 4) := Real.sqrt_le_sqrt hle
  have hpart1 : (n : ℝ) / ((D : ℝ) + 1) ≤ (4 / Real.sqrt δ) * Real.sqrt (n : ℝ) := by
    have hpos1 : 0 < Real.sqrt (δ * (n : ℝ)) / 4 := by positivity
    calc (n : ℝ) / ((D : ℝ) + 1)
        ≤ (n : ℝ) / (Real.sqrt (δ * (n : ℝ)) / 4) :=
          div_le_div_of_nonneg_left hn_pos.le hpos1 (hsqrt_τ.trans hD1_ge)
      _ = (4 / Real.sqrt δ) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul hδ.le]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          have hne1 : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
          have hne2 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hne1, hne2]
          nlinarith [hsq]
  have hpart2 : (4 * ((D : ℝ) + 1) * (n : ℝ)) / (τ : ℝ) ≤
      (6 / Real.sqrt δ) * Real.sqrt (n : ℝ) + 16 / δ := by
    have hnum : (D : ℝ) + 1 ≤ Real.sqrt ((δ / 8) * (n : ℝ)) + 1 :=
      hD1_le.trans (by gcongr; linarith)
    calc (4 * ((D : ℝ) + 1) * (n : ℝ)) / (τ : ℝ)
        ≤ (4 * (Real.sqrt ((δ / 8) * (n : ℝ)) + 1) * (n : ℝ)) / ((δ / 4) * (n : ℝ)) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hτ_ge
          gcongr
      _ = (16 / δ) * Real.sqrt ((δ / 8) * (n : ℝ)) + 16 / δ := by
          field_simp [hδ.ne', hn_pos.ne']; ring
      _ ≤ (6 / Real.sqrt δ) * Real.sqrt (n : ℝ) + 16 / δ := by
          have hsq8 : (16 / δ) * Real.sqrt ((δ / 8) * (n : ℝ)) ≤
              (6 / Real.sqrt δ) * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ δ / 8), Real.sqrt_div hδ.le]
            have hsqδ : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
            have hneδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
            have hne8 : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne'
            have h16 : (16 / δ) * (Real.sqrt δ / Real.sqrt 8) =
                (16 / Real.sqrt 8) / Real.sqrt δ := by
              field_simp [hδ.ne', hneδ, hne8]
              nlinarith [hsqδ]
            have hle6 : 16 / Real.sqrt 8 ≤ 6 := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
              have h8 : (16 : ℝ) ^ 2 ≤ (6 * Real.sqrt 8) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
              nlinarith [Real.sqrt_nonneg 8]
            have hcoeff : (16 / δ) * (Real.sqrt δ / Real.sqrt 8) ≤ 6 / Real.sqrt δ := by
              rw [h16]; exact div_le_div_of_nonneg_right hle6 (Real.sqrt_nonneg δ)
            have hrew : (16 / δ) * (Real.sqrt δ / Real.sqrt 8 * Real.sqrt (n : ℝ)) =
                ((16 / δ) * (Real.sqrt δ / Real.sqrt 8)) * Real.sqrt (n : ℝ) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
          linarith
  have hcomb : (4 / Real.sqrt δ) * Real.sqrt (n : ℝ) +
      ((6 / Real.sqrt δ) * Real.sqrt (n : ℝ) + 16 / δ) =
      (10 / Real.sqrt δ) * Real.sqrt (n : ℝ) + 16 / δ := by ring
  have hbound : (10 / Real.sqrt δ) * Real.sqrt (n : ℝ) + 16 / δ ≤
      (10 / Real.sqrt δ + 16 / δ + 2) * (Real.sqrt (n : ℝ) + 1) := by
    have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    nlinarith [show (0 : ℝ) ≤ 10 / Real.sqrt δ by positivity,
               show (0 : ℝ) ≤ 16 / δ by positivity]
  linarith

/-- **One-Round Schur Hypergraph Container Theorem**:
For every `δ > 0` and `γ > 0`, for all sufficiently large `n`, there is a family `𝒞` of
containers `C ⊆ [1, n]` of size `#𝒞 ≤ 2 ^ (γ * n)` such that every sum-free `I ⊆ [1, n]`
lies in some `C ∈ 𝒞`, and every `C ∈ 𝒞` satisfies `#(schurPairs C) < δ * n ^ 2`. -/
private lemma schur_containers {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ 𝒞 : Finset (Finset ℕ),
        (𝒞.card : ℝ) ≤ (2 : ℝ) ^ (γ * (n : ℝ)) ∧
        (∀ C ∈ 𝒞, C ⊆ Finset.Icc 1 n ∧ ((schurPairs C).card : ℝ) < δ * (n : ℝ) ^ 2) ∧
        (∀ I ⊆ Finset.Icc 1 n, IsSumFree (I : Set ℕ) → ∃ C ∈ 𝒞, I ⊆ C) := by
  classical
  let Kδ : ℝ := 10 / Real.sqrt δ + 16 / δ + 2
  have hKδ_pos : 0 < Kδ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev1 : ∀ᶠ n : ℕ in atTop,
      ((Real.sqrt (n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) / (n : ℝ) <
        (γ * Real.log 2) / Kδ :=
    sqrt_log_div_tendsto_zero.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ n : ℕ in atTop,
      (3 * Kδ * (Real.sqrt (n : ℝ) + 1) + 1) < (δ / 2) * (n : ℝ) := by
    have hsqrt_div : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)))) ?_
        (by simpa using h.const_mul 2)
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
      have hdiv : Real.sqrt (n : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
        congr 1; norm_num
      have hle : (Real.sqrt (n : ℝ) + 1) / (n : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) := by
        gcongr; linarith
      linarith [show (2 * Real.sqrt (n : ℝ)) / (n : ℝ) = 2 * (Real.sqrt (n : ℝ) / (n : ℝ)) by ring]
    have h0 : Tendsto (fun n : ℕ ↦ (3 * Kδ * (Real.sqrt (n : ℝ) + 1) + 1) / (n : ℝ))
        atTop (nhds 0) := by
      have hcomb := (hsqrt_div.const_mul (3 * Kδ)).add tendsto_one_div_atTop_nhds_zero_nat
      rw [mul_zero, add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      ring
    filter_upwards [h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2)),
      Filter.eventually_ge_atTop 1] with n hn1 hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (div_lt_iff₀ hn_pos).mp hn1
  have hev3 : ∀ᶠ n : ℕ in atTop, (16 : ℝ) / δ ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Filter.eventually_ge_atTop (16 / δ))
  rcases (Filter.eventually_atTop.mp (hev1.and (hev2.and hev3))) with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 16, fun n hn ↦ ?_⟩
  rcases hN₀ n (le_trans (le_max_left _ _) hn) with ⟨hlog_n, hschur_n, h16_n⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let τ : ℕ := Nat.floor ((δ / 2) * (n : ℝ))
  have hτ_le : (τ : ℝ) ≤ (δ / 2) * (n : ℝ) := Nat.floor_le (by positivity)
  have hτ_gt : (δ / 2) * (n : ℝ) - 1 < (τ : ℝ) := Nat.sub_one_lt_floor _
  have hδn : (16 : ℝ) ≤ δ * (n : ℝ) := by
    have := (div_le_iff₀ hδ).mp h16_n; linarith
  have hτ_ge : (δ / 4) * (n : ℝ) ≤ (τ : ℝ) := by linarith
  have hτ_pos : 4 ≤ τ := by
    have : (4 : ℝ) ≤ (τ : ℝ) := by linarith
    exact_mod_cast this
  let D : ℕ := Nat.sqrt (τ / 4)
  have hD_pos : 1 ≤ D := Nat.le_sqrt.mpr (by omega)
  have hD1_ge : Real.sqrt ((τ : ℝ) / 4) ≤ (D : ℝ) + 1 := by
    have h1 : τ / 4 < (D + 1) * (D + 1) := Nat.lt_succ_sqrt (τ / 4)
    have h2 : (τ : ℝ) / 4 ≤ ((τ / 4 : ℕ) : ℝ) + 1 := by
      have : τ ≤ 4 * (τ / 4) + 3 := by omega
      have : (τ : ℝ) ≤ 4 * ((τ / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
      linarith
    have h3 : ((τ / 4 : ℕ) : ℝ) + 1 ≤ ((D + 1 : ℕ) : ℝ) ^ 2 := by
      have : τ / 4 + 1 ≤ (D + 1) * (D + 1) := h1
      have : ((τ / 4 : ℕ) : ℝ) + 1 ≤ ((D + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith [sq ((D + 1 : ℕ) : ℝ)]
    have h4 : (τ : ℝ) / 4 ≤ ((D : ℝ) + 1) ^ 2 := by push_cast at h3; linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h4⟩
  have hD1_le : (D : ℝ) + 1 ≤ Real.sqrt ((τ : ℝ) / 4) + 1 := by
    have h1 : D * D ≤ τ / 4 := Nat.sqrt_le (τ / 4)
    have h2 : ((D : ℝ)) ^ 2 ≤ (τ : ℝ) / 4 := by
      have : 4 * (D * D) ≤ τ := by omega
      have : 4 * ((D : ℝ) * (D : ℝ)) ≤ (τ : ℝ) := by exact_mod_cast this
      nlinarith
    have h3 : (D : ℝ) ≤ Real.sqrt ((τ : ℝ) / 4) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; exact h2
    linarith
  let s : ℕ := Nat.floor (Kδ * (Real.sqrt (n : ℝ) + 1))
  have hs_le : (s : ℝ) ≤ Kδ * (Real.sqrt (n : ℝ) + 1) := Nat.floor_le (by positivity)
  let fingerprints := (Finset.Icc 1 n).powerset.filter (fun T ↦ T.card ≤ s)
  let contOf : Finset ℕ → Finset ℕ := fun T ↦ (runAlg τ D T (Finset.Icc 1 n) ∅).1 ∪ T
  let 𝒞 := fingerprints.image contOf
  have hcard_Icc : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · have h1 : 𝒞.card ≤ (n + 1) ^ s :=
      Finset.card_image_le.trans (card_subsets_card_le n s)
    have h1R : (𝒞.card : ℝ) ≤ ((n : ℝ) + 1) ^ (s : ℝ) := by
      rw [Real.rpow_natCast]
      have : (𝒞.card : ℝ) ≤ (((n + 1) ^ s : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; exact this
    have h2R : ((n : ℝ) + 1) ^ (s : ℝ) ≤ (2 : ℝ) ^ (γ * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hprod1 : Real.log ((n : ℝ) + 1) * (s : ℝ) ≤
          Kδ * ((Real.sqrt (n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_left hs_le hlog_nn
        linarith
      have hprod2 : ((Real.sqrt (n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) <
          ((γ * Real.log 2) / Kδ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlog_n
      have hprod3 : Kδ * ((Real.sqrt (n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) <
          Real.log 2 * (γ * (n : ℝ)) := by
        have := mul_lt_mul_of_pos_left hprod2 hKδ_pos
        have hrhs : Kδ * ((γ * Real.log 2 / Kδ) * (n : ℝ)) = Real.log 2 * (γ * (n : ℝ)) := by
          field_simp [hKδ_pos.ne']
        linarith
      linarith
    exact h1R.trans h2R
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨T, hT, rfl⟩
    have hT' := Finset.mem_filter.mp hT
    have hTsub : T ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp hT'.1
    have hTcard : T.card ≤ s := hT'.2
    have hbas := runAlg_basic τ D T (Finset.Icc 1 n).card (Finset.Icc 1 n) ∅ le_rfl
    set Aend := (runAlg τ D T (Finset.Icc 1 n) ∅).1
    have hAsub : Aend ⊆ Finset.Icc 1 n := hbas.1
    refine ⟨Finset.union_subset hAsub hTsub, ?_⟩
    have hsp_split : (schurPairs (Aend ∪ T)).card ≤
        (schurPairs Aend).card + 3 * n * T.card := by
      let P1 := (schurPairs (Aend ∪ T)).filter (fun p ↦ p.1 ∈ T)
      let P2 := (schurPairs (Aend ∪ T)).filter (fun p ↦ p.2 ∈ T)
      let P3 := (schurPairs (Aend ∪ T)).filter (fun p ↦ p.1 + p.2 ∈ T)
      have hcov : schurPairs (Aend ∪ T) ⊆ schurPairs Aend ∪ P1 ∪ P2 ∪ P3 := by
        intro p hp
        have hsp := Finset.mem_filter.mp hp
        have hpU := Finset.mem_product.mp hsp.1
        by_cases h1 : p.1 ∈ T
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1⟩)))
        · by_cases h2 : p.2 ∈ T
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
          · by_cases h3 : p.1 + p.2 ∈ T
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h3⟩)
            · have hp1A : p.1 ∈ Aend := (Finset.mem_union.mp hpU.1).resolve_right h1
              have hp2A : p.2 ∈ Aend := (Finset.mem_union.mp hpU.2).resolve_right h2
              have hp3A : p.1 + p.2 ∈ Aend := (Finset.mem_union.mp hsp.2).resolve_right h3
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1A, hp2A⟩, hp3A⟩)))
      have hP1 : P1.card ≤ T.card * n := by
        have hsub : P1 ⊆ T ×ˢ Finset.Icc 1 n := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp'.1).1).2
          exact Finset.mem_product.mpr ⟨hp'.2, Finset.union_subset hAsub hTsub hp2⟩
        calc P1.card ≤ (T ×ˢ Finset.Icc 1 n).card := Finset.card_le_card hsub
          _ = T.card * n := by rw [Finset.card_product, hcard_Icc]
      have hP2 : P2.card ≤ T.card * n := by
        have hsub : P2 ⊆ Finset.Icc 1 n ×ˢ T := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp'.1).1).1
          exact Finset.mem_product.mpr ⟨Finset.union_subset hAsub hTsub hp1, hp'.2⟩
        calc P2.card ≤ (Finset.Icc 1 n ×ˢ T).card := Finset.card_le_card hsub
          _ = T.card * n := by rw [Finset.card_product, hcard_Icc, mul_comm]
      have hP3 : P3.card ≤ T.card * n := by
        have hinj : P3.card ≤ (T ×ˢ Finset.Icc 1 n).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 + p.2, p.1)) (fun p hp ↦ ?_)
            (fun p₁ _ p₂ _ h ↦ ?_)
          · have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
            have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp'.1).1).1
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨hp'.2, Finset.union_subset hAsub hTsub hp1⟩)
          · have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Prod.fst h
            have h2 : p₁.1 = p₂.1 := congrArg Prod.snd h
            exact Prod.ext h2 (by omega)
        rw [Finset.card_product, hcard_Icc] at hinj
        exact hinj
      have hu := Finset.card_le_card hcov
      have hu1 := Finset.card_union_le (schurPairs Aend ∪ P1 ∪ P2) P3
      have hu2 := Finset.card_union_le (schurPairs Aend ∪ P1) P2
      have hu3 := Finset.card_union_le (schurPairs Aend) P1
      have h3m : 3 * n * T.card = T.card * n + T.card * n + T.card * n := by ring
      omega
    have hsp_Aend : (schurPairs Aend).card ≤ n * τ + n := by
      have hApos : ∀ x ∈ Aend, 1 ≤ x := fun x hx ↦ (Finset.mem_Icc.mp (hAsub hx)).1
      have h1 := card_schurPairs_of_deg3_lt hApos hbas.2.2.2.1
      have hAc : Aend.card ≤ n := hcard_Icc ▸ Finset.card_le_card hAsub
      have hmul : Aend.card * τ ≤ n * τ := Nat.mul_le_mul_right τ hAc
      omega
    have htot_nat : (schurPairs (Aend ∪ T)).card ≤ n * τ + n + 3 * n * s := by
      have : 3 * n * T.card ≤ 3 * n * s := Nat.mul_le_mul_left (3 * n) hTcard
      omega
    have htot_R : ((schurPairs (Aend ∪ T)).card : ℝ) ≤
        (n : ℝ) * (τ : ℝ) + (n : ℝ) + 3 * (n : ℝ) * (s : ℝ) := by exact_mod_cast htot_nat
    have h1 : (n : ℝ) * (τ : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hτ_le hn_pos.le
      linarith
    have h2 : (n : ℝ) + 3 * (n : ℝ) * (s : ℝ) < (δ / 2) * (n : ℝ) ^ 2 := by
      have h3 : 3 * (s : ℝ) + 1 ≤ 3 * Kδ * (Real.sqrt (n : ℝ) + 1) + 1 := by linarith
      have h4 : (3 * (s : ℝ) + 1) * (n : ℝ) < ((δ / 2) * (n : ℝ)) * (n : ℝ) :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt h3 hschur_n) hn_pos
      linarith
    linarith
  · intro I hIsub hIsf
    set res := runAlg τ D I (Finset.Icc 1 n) ∅
    set T := res.2.1 ∪ res.2.2.1
    have hbas := runAlg_basic τ D I (Finset.Icc 1 n).card (Finset.Icc 1 n) ∅ le_rfl
    have hcov := runAlg_cover τ D hIsf (Finset.Icc 1 n).card (Finset.Icc 1 n) ∅ le_rfl (by simp)
    have hTsub_I : T ⊆ I :=
      Finset.union_subset (hbas.2.1.trans Finset.inter_subset_right)
        (hbas.2.2.1.trans Finset.inter_subset_right)
    have hTsub_n : T ⊆ Finset.Icc 1 n := hTsub_I.trans hIsub
    have hre := runAlg_reconstruct τ D I T (Finset.Icc 1 n).card (Finset.Icc 1 n) ∅ le_rfl
      Finset.Subset.rfl hTsub_I
    have hbnd := runAlg_bounds τ D hD_pos I (Finset.Icc 1 n).card (Finset.Icc 1 n) ∅ le_rfl
      (fun x hx ↦ (Finset.mem_Icc.mp hx).1) (by simp) (by simp) (by simp [deg2])
    have hTA_R : (res.2.1.card : ℝ) ≤ (n : ℝ) / ((D : ℝ) + 1) := by
      have h1 : ((D + 1 : ℕ) : ℝ) * (res.2.1.card : ℝ) ≤ (n : ℝ) := by
        have := hbnd.1; rw [hcard_Icc] at this; exact_mod_cast this
      have hpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hpos]; push_cast at h1; linarith
    have hTB_nat : τ * res.2.2.1.card ≤ 4 * (D + 1) * n := by
      have h1 : τ * res.2.2.1.card ≤ 2 * res.2.2.2.card := by
        calc τ * res.2.2.1.card
            ≤ ∑ p ∈ res.2.2.2, (res.2.2.1.filter
                (fun v ↦ v + p.1 = p.2 ∨ v + p.2 = p.1 ∨ p.1 + p.2 = v)).card := hbnd.2.2.2
          _ ≤ ∑ _p ∈ res.2.2.2, 2 :=
              Finset.sum_le_sum (fun p hp ↦ schur_triple_v_le_two res.2.2.1 (hbnd.2.2.1 p hp))
          _ = 2 * res.2.2.2.card := by simp [mul_comm]
      have h2 : res.2.2.2.card ≤ 2 * (D + 1) * n := hcard_Icc ▸ hbnd.2.1
      have h4 : 2 * (2 * (D + 1) * n) = 4 * (D + 1) * n := by ring
      omega
    have hTB_R : (res.2.2.1.card : ℝ) ≤ (4 * ((D : ℝ) + 1) * (n : ℝ)) / (τ : ℝ) := by
      have h1 : (τ : ℝ) * (res.2.2.1.card : ℝ) ≤ 4 * ((D : ℝ) + 1) * (n : ℝ) := by
        have : ((τ * res.2.2.1.card : ℕ) : ℝ) ≤ ((4 * (D + 1) * n : ℕ) : ℝ) := by
          exact_mod_cast hTB_nat
        push_cast at this; linarith
      have hτR : (0 : ℝ) < τ := by exact_mod_cast (show 0 < τ by omega)
      rw [le_div_iff₀ hτR]; linarith
    have hTcard_le_s : T.card ≤ s := by
      have hcard_u : (T.card : ℝ) ≤ (res.2.1.card : ℝ) + (res.2.2.1.card : ℝ) := by
        exact_mod_cast Finset.card_union_le res.2.1 res.2.2.1
      have hfp := container_fingerprint_real_bound hδ (by omega) hτ_ge hτ_le hD1_ge hD1_le
      exact Nat.le_floor (by dsimp only [Kδ]; linarith)
    refine ⟨contOf T, Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hTsub_n, hTcard_le_s⟩, rfl⟩, ?_⟩
    intro x hxI
    have hx_cov := hcov (Finset.mem_inter.mpr ⟨hxI, hIsub hxI⟩)
    dsimp only [contOf]
    rw [hre]
    simp only [T, Finset.mem_union] at hx_cov ⊢
    tauto

/-! ### Section 5: Disjoint-block bounds, matchings, near-half exponential decay, and tail bound -/

private lemma isSumFree_subset {S T : Finset ℕ} (hsub : S ⊆ T) (hT : IsSumFree (T : Set ℕ)) :
    IsSumFree (S : Set ℕ) := by
  rw [isSumFree_iff] at hT ⊢
  intro a ha b hb hab
  exact hT a (hsub ha) b (hsub hb) (hsub hab)

private lemma sum_union_le_add {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg (fun x _ ↦ hf x)
  linarith

private lemma bernoulli_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (k : ℝ) * x * x := by positivity
    nlinarith

private lemma prod_le_prod_nonneg {α : Type*} [DecidableEq α] {s : Finset α} {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hgs : ∀ x ∈ s, f x ≤ g x := fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul hga (ih hfs hgs) (Finset.prod_nonneg hfs) (hfa.trans hga)

private lemma card_powerset_local_blocks {α : Type*} [DecidableEq α]
    (U : Finset α) (ℬ : Finset (Finset α)) (Q : Finset α → Finset α → Prop)
    [∀ B, DecidablePred (Q B)]
    (hℬ_sub : ∀ B ∈ ℬ, B ⊆ U)
    (hℬ_disj : (ℬ : Set (Finset α)).PairwiseDisjoint id) :
    ((U.powerset.filter (fun A ↦ ∀ B ∈ ℬ, Q B (A ∩ B))).card : ℝ) / (2 : ℝ) ^ U.card ≤
      ∏ B ∈ ℬ, ((B.powerset.filter (Q B)).card : ℝ) / (2 : ℝ) ^ B.card := by
  induction ℬ using Finset.induction_on generalizing U with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_empty]
    rw [div_self (by positivity)]
  | insert B ℬ' hB ih =>
    have hB_sub : B ⊆ U := hℬ_sub B (Finset.mem_insert_self B ℬ')
    have hdisj_B : ∀ B' ∈ ℬ', Disjoint B' B := fun B' hB' ↦
      hℬ_disj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hB'))
        (Finset.mem_coe.mpr (Finset.mem_insert_self B ℬ')) (fun h ↦ hB (h ▸ hB'))
    have hℬ'_sub : ∀ B' ∈ ℬ', B' ⊆ U \ B := fun B' hB' ↦
      Finset.subset_sdiff.mpr ⟨hℬ_sub B' (Finset.mem_insert_of_mem hB'), hdisj_B B' hB'⟩
    have hℬ'_disj : (ℬ' : Set (Finset α)).PairwiseDisjoint id :=
      hℬ_disj.subset (Finset.coe_subset.mpr (Finset.subset_insert B ℬ'))
    set F := U.powerset.filter (fun A ↦ ∀ X ∈ insert B ℬ', Q X (A ∩ X))
    set F' := (U \ B).powerset.filter (fun A ↦ ∀ X ∈ ℬ', Q X (A ∩ X))
    set G := B.powerset.filter (Q B)
    have hcard_le : F.card ≤ F'.card * G.card := by
      have hinj : F.card ≤ (F' ×ˢ G).card := by
        refine Finset.card_le_card_of_injOn (fun A ↦ (A \ B, A ∩ B)) (fun A hA ↦ ?_)
          (fun A₁ _ A₂ _ heq ↦ ?_)
        · have hAf := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
          have hAsub : A ⊆ U := Finset.mem_powerset.mp hAf.1
          refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
          · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.sdiff_subset_sdiff hAsub Finset.Subset.rfl), fun X hX ↦ ?_⟩
            have hXeq : (A \ B) ∩ X = A ∩ X := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_sdiff]
              exact ⟨fun ⟨⟨hxA, _⟩, hxX⟩ ↦ ⟨hxA, hxX⟩,
                fun ⟨hxA, hxX⟩ ↦ ⟨⟨hxA, fun hxB ↦ Finset.disjoint_left.mp (hdisj_B X hX) hxX hxB⟩,
                  hxX⟩⟩
            rw [hXeq]
            exact hAf.2 X (Finset.mem_insert_of_mem hX)
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
               hAf.2 B (Finset.mem_insert_self B ℬ')⟩
        · have h1 : A₁ \ B = A₂ \ B := congrArg Prod.fst heq
          have h2 : A₁ ∩ B = A₂ ∩ B := congrArg Prod.snd heq
          rw [← Finset.sdiff_union_inter A₁ B, h1, h2, Finset.sdiff_union_inter]
      rwa [Finset.card_product] at hinj
    have hU_card : (U \ B).card + B.card = U.card := Finset.card_sdiff_add_card_eq_card hB_sub
    have hpow : (2 : ℝ) ^ U.card = (2 : ℝ) ^ (U \ B).card * (2 : ℝ) ^ B.card := by
      rw [← hU_card, pow_add]
    have hcard_R : (F.card : ℝ) ≤ (F'.card : ℝ) * (G.card : ℝ) := by exact_mod_cast hcard_le
    have hih := ih (U \ B) hℬ'_sub hℬ'_disj
    rw [Finset.prod_insert hB, mul_comm ((G.card : ℝ) / (2 : ℝ) ^ B.card)]
    calc (F.card : ℝ) / (2 : ℝ) ^ U.card
        ≤ ((F'.card : ℝ) * (G.card : ℝ)) / ((2 : ℝ) ^ (U \ B).card * (2 : ℝ) ^ B.card) := by
          rw [hpow]; exact div_le_div_of_nonneg_right hcard_R (by positivity)
      _ = ((F'.card : ℝ) / (2 : ℝ) ^ (U \ B).card) * ((G.card : ℝ) / (2 : ℝ) ^ B.card) := by
          rw [mul_div_mul_comm]
      _ ≤ (∏ X ∈ ℬ', ((X.powerset.filter (Q X)).card : ℝ) / (2 : ℝ) ^ X.card) *
          ((G.card : ℝ) / (2 : ℝ) ^ B.card) :=
          mul_le_mul_of_nonneg_right hih (by positivity)

private lemma card_block1_forbid {a : ℕ} {Q : Finset ℕ → Prop} [DecidablePred Q]
    (hQ : ∀ S ⊆ ({a} : Finset ℕ), Q S → a ∉ S) :
    ((({a} : Finset ℕ).powerset.filter Q).card : ℝ) / (2 : ℝ) ^ ({a} : Finset ℕ).card ≤ 1 / 2 := by
  have hsub : ({a} : Finset ℕ).powerset.filter Q ⊆ {∅} := by
    intro S hS
    have hSf := Finset.mem_filter.mp hS
    have hSa : S ⊆ {a} := Finset.mem_powerset.mp hSf.1
    have hna : a ∉ S := hQ S hSa hSf.2
    rw [Finset.mem_singleton]
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hxa : x = a := Finset.mem_singleton.mp (hSa hx)
    exact hna (hxa ▸ hx)
  have hc : (({a} : Finset ℕ).powerset.filter Q).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  have hcR : ((({a} : Finset ℕ).powerset.filter Q).card : ℝ) ≤ 1 := by exact_mod_cast hc
  simp only [Finset.card_singleton, pow_one]
  linarith

private lemma card_block2_forbid_pair {B : Finset ℕ} (hBcard : B.card = 2)
    {Q : Finset ℕ → Prop} [DecidablePred Q] (hQ : ¬ Q B) :
    ((B.powerset.filter Q).card : ℝ) / (2 : ℝ) ^ B.card ≤ 3 / 4 := by
  have hsub : B.powerset.filter Q ⊆ B.powerset.erase B := by
    intro S hS
    have hSf := Finset.mem_filter.mp hS
    exact Finset.mem_erase.mpr ⟨fun h ↦ hQ (h ▸ hSf.2), hSf.1⟩
  have hmem : B ∈ B.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  have hc : (B.powerset.filter Q).card ≤ 3 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem, Finset.card_powerset, hBcard] at h1
    omega
  have hcR : ((B.powerset.filter Q).card : ℝ) ≤ 3 := by exact_mod_cast hc
  rw [hBcard]
  norm_num
  linarith

private lemma card_block2_forbid_snd {a b : ℕ} (hab : a ≠ b)
    {Q : Finset ℕ → Prop} [DecidablePred Q]
    (hQ : ∀ S ⊆ ({a, b} : Finset ℕ), Q S → b ∉ S) :
    ((({a, b} : Finset ℕ).powerset.filter Q).card : ℝ) / (2 : ℝ) ^ ({a, b} : Finset ℕ).card ≤
      1 / 2 := by
  have hsub : ({a, b} : Finset ℕ).powerset.filter Q ⊆ ({a} : Finset ℕ).powerset := by
    intro S hS
    have hSf := Finset.mem_filter.mp hS
    have hSab : S ⊆ {a, b} := Finset.mem_powerset.mp hSf.1
    have hnb : b ∉ S := hQ S hSab hSf.2
    refine Finset.mem_powerset.mpr (fun x hx ↦ ?_)
    rcases Finset.mem_insert.mp (hSab hx) with rfl | hxb
    · exact Finset.mem_singleton_self _
    · exact absurd (Finset.mem_singleton.mp hxb ▸ hx) hnb
  have hc : (({a, b} : Finset ℕ).powerset.filter Q).card ≤ 2 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_powerset, Finset.card_singleton] at h1
    exact h1
  have hBcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab
  have hcR : ((({a, b} : Finset ℕ).powerset.filter Q).card : ℝ) ≤ 2 := by exact_mod_cast hc
  rw [hBcard]
  norm_num
  linarith

private lemma card_block4_cross_pair {a₁ b₁ a₂ b₂ : ℕ}
    (h12 : a₁ ≠ b₁) (h13 : a₁ ≠ a₂) (h14 : a₁ ≠ b₂)
    (h23 : b₁ ≠ a₂) (h24 : b₁ ≠ b₂) (h34 : a₂ ≠ b₂)
    {Q : Finset ℕ → Prop} [DecidablePred Q]
    (hQ1 : ∀ S ⊆ ({a₁, b₁, a₂, b₂} : Finset ℕ), Q S → ¬ (a₁ ∈ S ∧ b₁ ∈ S))
    (hQ2 : ∀ S ⊆ ({a₁, b₁, a₂, b₂} : Finset ℕ), Q S → ¬ (a₂ ∈ S ∧ b₂ ∈ S))
    (hQ3 : ∀ S ⊆ ({a₁, b₁, a₂, b₂} : Finset ℕ), Q S → ¬ (a₁ ∈ S ∧ b₂ ∈ S)) :
    ((({a₁, b₁, a₂, b₂} : Finset ℕ).powerset.filter Q).card : ℝ) /
        (2 : ℝ) ^ ({a₁, b₁, a₂, b₂} : Finset ℕ).card ≤ 8 / 16 := by
  set U : Finset ℕ := {a₁, b₁, a₂, b₂}
  have hUcard : U.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  set P₁ : Finset ℕ := {a₁, b₁}
  set P₂ : Finset ℕ := {a₂, b₂}
  have hPdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [P₁, P₂, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact absurd h (by assumption)
  have hPne : P₁ ≠ P₂ := fun h ↦
    Finset.disjoint_left.mp hPdisj (Finset.mem_insert_self a₁ _)
      (h ▸ Finset.mem_insert_self a₁ _)
  set ℬ : Finset (Finset ℕ) := {P₁, P₂}
  set F₀ := U.powerset.filter (fun S ↦ ∀ X ∈ ℬ, ¬ (X ⊆ S))
  have hF₀_le : (F₀.card : ℝ) / (2 : ℝ) ^ U.card ≤ 9 / 16 := by
    have hloc := card_powerset_local_blocks U ℬ (fun X S ↦ ¬ (X ⊆ S))
      (by
        intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX2
        · intro x hx; simp only [P₁, U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        · rw [Finset.mem_singleton.mp hX2]
          intro x hx; simp only [P₂, U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by
        intro X hX Y hY hne
        simp only [ℬ, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact absurd rfl hne
        · exact hPdisj
        · exact hPdisj.symm
        · exact absurd rfl hne)
    have hF₀_eq : F₀ = U.powerset.filter (fun A ↦ ∀ X ∈ ℬ, ¬ (X ⊆ A ∩ X)) := by
      ext S
      simp only [F₀, Finset.mem_filter, Finset.subset_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun X hX ⟨hXS, _⟩ ↦ h2 X hX hXS⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun X hX hXS ↦ h2 X hX ⟨hXS, Finset.Subset.rfl⟩⟩⟩
    rw [hF₀_eq]
    calc ((U.powerset.filter (fun A ↦ ∀ X ∈ ℬ, ¬ (X ⊆ A ∩ X))).card : ℝ) / (2 : ℝ) ^ U.card
        ≤ ∏ X ∈ ℬ, ((X.powerset.filter (fun S ↦ ¬ (X ⊆ S))).card : ℝ) / (2 : ℝ) ^ X.card := hloc
      _ = (((P₁.powerset.filter (fun S ↦ ¬ (P₁ ⊆ S))).card : ℝ) / (2 : ℝ) ^ P₁.card) *
          (((P₂.powerset.filter (fun S ↦ ¬ (P₂ ⊆ S))).card : ℝ) / (2 : ℝ) ^ P₂.card) := by
          rw [Finset.prod_pair hPne]
      _ ≤ (3 / 4) * (3 / 4) := by
          apply mul_le_mul
          · exact card_block2_forbid_pair (Finset.card_pair h12) (fun h ↦ h Finset.Subset.rfl)
          · exact card_block2_forbid_pair (Finset.card_pair h34) (fun h ↦ h Finset.Subset.rfl)
          · positivity
          · norm_num
      _ = 9 / 16 := by norm_num
  have hF₀_nat : F₀.card ≤ 9 := by
    rw [hUcard] at hF₀_le; norm_num at hF₀_le
    have hR : (F₀.card : ℝ) ≤ 9 := by linarith
    exact_mod_cast hR
  have hmem_bad : ({a₁, b₂} : Finset ℕ) ∈ F₀ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · intro X hX hsub
      rcases Finset.mem_insert.mp hX with rfl | hX2
      · have hb1 : b₁ ∈ ({a₁, b₂} : Finset ℕ) := hsub (by simp [P₁])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
        exact hb1.elim h12.symm h24
      · rw [Finset.mem_singleton.mp hX2] at hsub
        have ha2 : a₂ ∈ ({a₁, b₂} : Finset ℕ) := hsub (by simp [P₂])
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
        exact ha2.elim h13.symm h34
  have hFsub : U.powerset.filter Q ⊆ F₀.erase {a₁, b₂} := by
    intro S hS
    have hSf := Finset.mem_filter.mp hS
    have hSU : S ⊆ U := Finset.mem_powerset.mp hSf.1
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_filter.mpr ⟨hSf.1, fun X hX hsub ↦ ?_⟩⟩
    · exact hQ3 S hSU hSf.2 ⟨heq ▸ Finset.mem_insert_self a₁ _,
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)⟩
    · rcases Finset.mem_insert.mp hX with rfl | hX2
      · exact hQ1 S hSU hSf.2 ⟨hsub (by simp [P₁]), hsub (by simp [P₁])⟩
      · rw [Finset.mem_singleton.mp hX2] at hsub
        exact hQ2 S hSU hSf.2 ⟨hsub (by simp [P₂]), hsub (by simp [P₂])⟩
  have hFcard : (U.powerset.filter Q).card ≤ 8 := by
    have h1 := Finset.card_le_card hFsub
    rw [Finset.card_erase_of_mem hmem_bad] at h1
    omega
  have hFcardR : ((U.powerset.filter Q).card : ℝ) ≤ 8 := by exact_mod_cast hFcard
  rw [hUcard]; norm_num; linarith

private lemma card_block4_cross_forbid {a₁ b₁ a₂ b₂ : ℕ}
    (h12 : a₁ ≠ b₁) (h13 : a₁ ≠ a₂) (h14 : a₁ ≠ b₂)
    (h23 : b₁ ≠ a₂) (h24 : b₁ ≠ b₂) (h34 : a₂ ≠ b₂)
    {Q : Finset ℕ → Prop} [DecidablePred Q]
    (hQ1 : ∀ S ⊆ ({a₁, b₁, a₂, b₂} : Finset ℕ), Q S → b₁ ∉ S)
    (hQ2 : ∀ S ⊆ ({a₁, b₁, a₂, b₂} : Finset ℕ), Q S → ¬ (a₂ ∈ S ∧ b₂ ∈ S))
    (hQ3 : ∀ S ⊆ ({a₁, b₁, a₂, b₂} : Finset ℕ), Q S → ¬ (a₁ ∈ S ∧ b₂ ∈ S)) :
    ((({a₁, b₁, a₂, b₂} : Finset ℕ).powerset.filter Q).card : ℝ) /
        (2 : ℝ) ^ ({a₁, b₁, a₂, b₂} : Finset ℕ).card ≤ 5 / 16 := by
  set U : Finset ℕ := {a₁, b₁, a₂, b₂}
  have hUcard : U.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  set P₁ : Finset ℕ := {a₁, b₁}
  set P₂ : Finset ℕ := {a₂, b₂}
  have hPdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [P₁, P₂, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact absurd h (by assumption)
  have hPne : P₁ ≠ P₂ := fun h ↦
    Finset.disjoint_left.mp hPdisj (Finset.mem_insert_self a₁ _)
      (h ▸ Finset.mem_insert_self a₁ _)
  set ℬ : Finset (Finset ℕ) := {P₁, P₂}
  let Qloc : Finset ℕ → Finset ℕ → Prop := fun X S ↦ if X = P₁ then b₁ ∉ S else ¬ (X ⊆ S)
  set F₀ := U.powerset.filter (fun S ↦ ∀ X ∈ ℬ, Qloc X (S ∩ X))
  have hF₀_le : (F₀.card : ℝ) / (2 : ℝ) ^ U.card ≤ 6 / 16 := by
    have hloc := card_powerset_local_blocks U ℬ Qloc
      (by
        intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX2
        · intro x hx; simp only [P₁, U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        · rw [Finset.mem_singleton.mp hX2]
          intro x hx; simp only [P₂, U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (by
        intro X hX Y hY hne
        simp only [ℬ, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact absurd rfl hne
        · exact hPdisj
        · exact hPdisj.symm
        · exact absurd rfl hne)
    calc (F₀.card : ℝ) / (2 : ℝ) ^ U.card
        ≤ ∏ X ∈ ℬ, ((X.powerset.filter (Qloc X)).card : ℝ) / (2 : ℝ) ^ X.card := hloc
      _ = (((P₁.powerset.filter (Qloc P₁)).card : ℝ) / (2 : ℝ) ^ P₁.card) *
          (((P₂.powerset.filter (Qloc P₂)).card : ℝ) / (2 : ℝ) ^ P₂.card) := by
          rw [Finset.prod_pair hPne]
      _ ≤ (1 / 2) * (3 / 4) := by
          apply mul_le_mul
          · exact card_block2_forbid_snd h12 (fun S _ hS ↦ by simpa [Qloc] using hS)
          · exact card_block2_forbid_pair (Finset.card_pair h34)
              (fun h ↦ by simp only [Qloc, hPne.symm, ↓reduceIte] at h; exact h Finset.Subset.rfl)
          · positivity
          · norm_num
      _ = 6 / 16 := by norm_num
  have hF₀_nat : F₀.card ≤ 6 := by
    rw [hUcard] at hF₀_le; norm_num at hF₀_le
    have hR : (F₀.card : ℝ) ≤ 6 := by linarith
    exact_mod_cast hR
  have hmem_bad : ({a₁, b₂} : Finset ℕ) ∈ F₀ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX2
      · simp only [Qloc, ↓reduceIte, Finset.mem_inter, not_and]
        intro hb1 _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
        exact hb1.elim h12.symm h24
      · rw [Finset.mem_singleton.mp hX2]
        simp only [Qloc, hPne.symm, ↓reduceIte]
        intro hsub
        have ha2 : a₂ ∈ ({a₁, b₂} : Finset ℕ) := (Finset.mem_inter.mp (hsub (by simp [P₂]))).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
        exact ha2.elim h13.symm h34
  have hFsub : U.powerset.filter Q ⊆ F₀.erase {a₁, b₂} := by
    intro S hS
    have hSf := Finset.mem_filter.mp hS
    have hSU : S ⊆ U := Finset.mem_powerset.mp hSf.1
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_filter.mpr ⟨hSf.1, fun X hX ↦ ?_⟩⟩
    · exact hQ3 S hSU hSf.2 ⟨heq ▸ Finset.mem_insert_self a₁ _,
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)⟩
    · rcases Finset.mem_insert.mp hX with rfl | hX2
      · simp only [Qloc, ↓reduceIte, Finset.mem_inter, not_and]
        intro hb1 _; exact hQ1 S hSU hSf.2 hb1
      · rw [Finset.mem_singleton.mp hX2]
        simp only [Qloc, hPne.symm, ↓reduceIte]
        intro hsub
        exact hQ2 S hSU hSf.2 ⟨(Finset.mem_inter.mp (hsub (by simp [P₂]))).1,
          (Finset.mem_inter.mp (hsub (by simp [P₂]))).1⟩
  have hFcard : (U.powerset.filter Q).card ≤ 5 := by
    have h1 := Finset.card_le_card hFsub
    rw [Finset.card_erase_of_mem hmem_bad] at h1
    omega
  have hFcardR : ((U.powerset.filter Q).card : ℝ) ≤ 5 := by exact_mod_cast hFcard
  rw [hUcard]; norm_num; linarith

private lemma card_avoid_pairs_le {α : Type*} [DecidableEq α]
    (U : Finset α) (ℬ : Finset (Finset α))
    (hsub : ∀ B ∈ ℬ, B ⊆ U ∧ B.card = 2)
    (hdisj : (ℬ : Set (Finset α)).PairwiseDisjoint id) :
    ((U.powerset.filter (fun A ↦ ∀ B ∈ ℬ, ¬ (B ⊆ A))).card : ℝ) ≤
      ((3 : ℝ) / 4) ^ ℬ.card * (2 : ℝ) ^ U.card := by
  have hloc := card_powerset_local_blocks U ℬ (fun B S ↦ ¬ (B ⊆ S))
    (fun B hB ↦ (hsub B hB).1) hdisj
  have hfeq : U.powerset.filter (fun A ↦ ∀ B ∈ ℬ, ¬ (B ⊆ A)) =
      U.powerset.filter (fun A ↦ ∀ B ∈ ℬ, ¬ (B ⊆ A ∩ B)) := by
    ext A
    simp only [Finset.mem_filter, Finset.subset_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun B hB ⟨hBA, _⟩ ↦ h2 B hB hBA⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun B hB hBA ↦ h2 B hB ⟨hBA, Finset.Subset.rfl⟩⟩⟩
  rw [hfeq]
  have hprod : ∏ B ∈ ℬ, ((B.powerset.filter (fun S ↦ ¬ (B ⊆ S))).card : ℝ) / (2 : ℝ) ^ B.card ≤
      ∏ _B ∈ ℬ, ((3 : ℝ) / 4) := by
    refine prod_le_prod_nonneg (fun B _ ↦ by positivity) (fun B hB ↦ ?_)
    have hBcard : B.card = 2 := (hsub B hB).2
    have hsubB : B.powerset.filter (fun S ↦ ¬ (B ⊆ S)) ⊆ B.powerset.erase B := by
      intro S hS
      have hSf := Finset.mem_filter.mp hS
      exact Finset.mem_erase.mpr ⟨fun h ↦ hSf.2 (h ▸ Finset.Subset.rfl), hSf.1⟩
    have hmem : B ∈ B.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
    have hc : (B.powerset.filter (fun S ↦ ¬ (B ⊆ S))).card ≤ 3 := by
      have h1 := Finset.card_le_card hsubB
      rw [Finset.card_erase_of_mem hmem, Finset.card_powerset, hBcard] at h1
      omega
    have hcR : ((B.powerset.filter (fun S ↦ ¬ (B ⊆ S))).card : ℝ) ≤ 3 := by exact_mod_cast hc
    rw [hBcard]; norm_num; linarith
  rw [Finset.prod_const] at hprod
  have hdiv := hloc.trans hprod
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ U.card)).mp hdiv

private def allOdd (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter Odd

private lemma allOdd_card (n : ℕ) : (allOdd n).card = (n + 1) / 2 := by
  have hbij : allOdd n = (Finset.range ((n + 1) / 2)).image (fun k ↦ 2 * k + 1) := by
    ext x
    simp only [allOdd, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx1, hxn⟩, ⟨k, rfl⟩⟩
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

private lemma allOdd_subset_isSumFree {n : ℕ} {A : Finset ℕ} (hA : A ⊆ allOdd n) :
    IsSumFree (A : Set ℕ) := by
  rw [isSumFree_iff]
  intro a ha b hb hab
  have ho1 : Odd a := (Finset.mem_filter.mp (hA ha)).2
  have ho2 : Odd b := (Finset.mem_filter.mp (hA hb)).2
  have ho3 : Odd (a + b) := (Finset.mem_filter.mp (hA hab)).2
  rcases ho1 with ⟨k1, rfl⟩
  rcases ho2 with ⟨k2, rfl⟩
  rcases ho3 with ⟨k3, hk3⟩
  omega

private lemma even_element_kills_odd_pairs {n e : ℕ} (_hn : 1 ≤ n)
    (he : e ∈ Finset.Icc 1 n) (heven : Even e) :
    ∃ ℬ : Finset (Finset ℕ),
      (∀ B ∈ ℬ, B ⊆ allOdd n ∧ B.card = 2 ∧
        ∀ I : Finset ℕ, IsSumFree (I : Set ℕ) → e ∈ I → ¬ (B ⊆ I)) ∧
      (ℬ : Set (Finset ℕ)).PairwiseDisjoint id ∧
      n ≤ 8 * ℬ.card + 4 := by
  rcases heven with ⟨k, hk⟩
  have he_eq : e = 2 * k := by omega
  have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
  have hen : e ≤ n := (Finset.mem_Icc.mp he).2
  have hk1 : 1 ≤ k := by omega
  by_cases hbig : n < 4 * k
  · let S := Finset.range (k / 2)
    let g : ℕ → Finset ℕ := fun j ↦ {2 * j + 1, 2 * k - (2 * j + 1)}
    have hg_disj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (g j₁) (g j₂) := by
      intro j₁ hj₁ j₂ hj₂ hne
      have h1 : j₁ < k / 2 := Finset.mem_range.mp hj₁
      have h2 : j₂ < k / 2 := Finset.mem_range.mp hj₂
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    have hg_inj : Set.InjOn g (S : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hd := hg_disj j₁ (Finset.mem_coe.mp hj₁) j₂ (Finset.mem_coe.mp hj₂) hne
      rw [heq] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    refine ⟨S.image g, ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩
      have hjlt : j < k / 2 := Finset.mem_range.mp hj
      refine ⟨?_, Finset.card_pair (by omega), ?_⟩
      · intro x hx
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k - 1 - j, by omega⟩⟩
      · intro I hsf heI hsub
        rw [isSumFree_iff] at hsf
        have h1 : 2 * j + 1 ∈ I := hsub (Finset.mem_insert_self _ _)
        have h2 : 2 * k - (2 * j + 1) ∈ I :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hsum : (2 * j + 1) + (2 * k - (2 * j + 1)) = e := by omega
        exact hsf _ h1 _ h2 (hsum ▸ heI)
    · intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨j₂, hj₂, rfl⟩
      exact hg_disj j₁ hj₁ j₂ hj₂ (fun h ↦ hne (congrArg g h))
    · rw [Finset.card_image_of_injOn hg_inj, Finset.card_range]; omega
  · push Not at hbig
    set M := (n + 1) / 2
    set Q := M / (2 * k)
    have h2k_le : 2 * k ≤ M := by omega
    have hQ1 : 1 ≤ Q := Nat.div_pos h2k_le (by omega)
    let S := Finset.range Q ×ˢ Finset.range k
    let g : ℕ × ℕ → Finset ℕ := fun p ↦
      {2 * (2 * p.1 * k + p.2) + 1, 2 * ((2 * p.1 + 1) * k + p.2) + 1}
    have hg_disj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (g p) (g q) := by
      intro p hp q hq hne
      have hp1 : p.1 < Q := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hp2 : p.2 < k := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hq1 : q.1 < Q := Finset.mem_range.mp (Finset.mem_product.mp hq).1
      have hq2 : q.2 < k := Finset.mem_range.mp (Finset.mem_product.mp hq).2
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · have hlin : 2 * p.1 * k + p.2 = 2 * q.1 * k + q.2 := by omega
        have hpq1 : p.1 = q.1 := by
          by_contra hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hgt <;> nlinarith
        exact hne (Prod.ext hpq1 (by rw [hpq1] at hlin; omega))
      · have hlin : 2 * p.1 * k + p.2 = (2 * q.1 + 1) * k + q.2 := by omega
        rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
        · nlinarith
        · rw [heq] at hlin; nlinarith
        · nlinarith
      · have hlin : (2 * p.1 + 1) * k + p.2 = 2 * q.1 * k + q.2 := by omega
        rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
        · nlinarith
        · rw [heq] at hlin; nlinarith
        · nlinarith
      · have hlin : (2 * p.1 + 1) * k + p.2 = (2 * q.1 + 1) * k + q.2 := by omega
        have hpq1 : p.1 = q.1 := by
          by_contra hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hgt <;> nlinarith
        exact hne (Prod.ext hpq1 (by rw [hpq1] at hlin; omega))
    have hg_inj : Set.InjOn g (S : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      by_contra hne
      have hd := hg_disj p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne
      rw [heq] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    refine ⟨S.image g, ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨p, hp, rfl⟩
      have hp1 : p.1 < Q := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hp2 : p.2 < k := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hQmul : 2 * k * Q ≤ M := Nat.mul_div_le M (2 * k)
      have hbound : (2 * p.1 + 1) * k + p.2 < M := by
        have h1 : (p.1 + 1) * (2 * k) ≤ Q * (2 * k) := Nat.mul_le_mul_right (2 * k) hp1
        nlinarith
      have hbound1 : 2 * p.1 * k + p.2 < M := by nlinarith
      refine ⟨?_, Finset.card_pair (by nlinarith), ?_⟩
      · intro x hx
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨2 * p.1 * k + p.2, rfl⟩⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨(2 * p.1 + 1) * k + p.2, rfl⟩⟩
      · intro I hsf heI hsub
        rw [isSumFree_iff] at hsf
        have h1 : 2 * (2 * p.1 * k + p.2) + 1 ∈ I := hsub (Finset.mem_insert_self _ _)
        have h2 : 2 * ((2 * p.1 + 1) * k + p.2) + 1 ∈ I :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hsum : (2 * (2 * p.1 * k + p.2) + 1) + e = 2 * ((2 * p.1 + 1) * k + p.2) + 1 := by
          rw [he_eq]; ring
        exact hsf _ h1 _ heI (hsum ▸ h2)
    · intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨q, hq, rfl⟩
      exact hg_disj p hp q hq (fun h ↦ hne (congrArg g h))
    · rw [Finset.card_image_of_injOn hg_inj, Finset.card_product, Finset.card_range,
        Finset.card_range]
      have hdiv_lt : M < (Q + 1) * (2 * k) := by
        have h1 : 2 * k * Q + M % (2 * k) = M := Nat.div_add_mod M (2 * k)
        have h2 : M % (2 * k) < 2 * k := Nat.mod_lt M (show 0 < 2 * k by omega)
        nlinarith
      have h2M : n ≤ 2 * M := by omega
      nlinarith

private lemma small_min_kills_upper_pairs {n a : ℕ} (_hn : 100 ≤ n)
    (ha1 : 1 ≤ a) (ha2 : 20 * a ≤ 9 * n) :
    ∃ ℬ : Finset (Finset ℕ),
      (∀ B ∈ ℬ, B ⊆ Finset.Ioc (n / 2) n ∧ B.card = 2 ∧
        ∀ I : Finset ℕ, IsSumFree (I : Set ℕ) → a ∈ I → ¬ (B ⊆ I)) ∧
      (ℬ : Set (Finset ℕ)).PairwiseDisjoint id ∧
      n ≤ 20 * ℬ.card := by
  set m := n / 2
  set L := n - m
  have h2L : n ≤ 2 * L := by omega
  by_cases hsmall : 2 * a ≤ L
  · set Q := L / (2 * a)
    have hQ1 : 1 ≤ Q := Nat.div_pos hsmall (by omega)
    let S := Finset.range Q ×ˢ Finset.range a
    let g : ℕ × ℕ → Finset ℕ := fun p ↦
      {m + 1 + (2 * p.1 * a + p.2), m + 1 + ((2 * p.1 + 1) * a + p.2)}
    have hg_disj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (g p) (g q) := by
      intro p hp q hq hne
      have hp1 : p.1 < Q := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hp2 : p.2 < a := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hq1 : q.1 < Q := Finset.mem_range.mp (Finset.mem_product.mp hq).1
      have hq2 : q.2 < a := Finset.mem_range.mp (Finset.mem_product.mp hq).2
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · have hlin : 2 * p.1 * a + p.2 = 2 * q.1 * a + q.2 := by omega
        have hpq1 : p.1 = q.1 := by
          by_contra hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hgt <;> nlinarith
        exact hne (Prod.ext hpq1 (by rw [hpq1] at hlin; omega))
      · have hlin : 2 * p.1 * a + p.2 = (2 * q.1 + 1) * a + q.2 := by omega
        rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
        · nlinarith
        · rw [heq] at hlin; nlinarith
        · nlinarith
      · have hlin : (2 * p.1 + 1) * a + p.2 = 2 * q.1 * a + q.2 := by omega
        rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
        · nlinarith
        · rw [heq] at hlin; nlinarith
        · nlinarith
      · have hlin : (2 * p.1 + 1) * a + p.2 = (2 * q.1 + 1) * a + q.2 := by omega
        have hpq1 : p.1 = q.1 := by
          by_contra hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hgt <;> nlinarith
        exact hne (Prod.ext hpq1 (by rw [hpq1] at hlin; omega))
    have hg_inj : Set.InjOn g (S : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      by_contra hne
      have hd := hg_disj p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne
      rw [heq] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    refine ⟨S.image g, ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨p, hp, rfl⟩
      have hp1 : p.1 < Q := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hp2 : p.2 < a := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hQmul : 2 * a * Q ≤ L := Nat.mul_div_le L (2 * a)
      have hbound : (2 * p.1 + 1) * a + p.2 < L := by
        have h1 : (p.1 + 1) * (2 * a) ≤ Q * (2 * a) := Nat.mul_le_mul_right (2 * a) hp1
        nlinarith
      have hbound1 : 2 * p.1 * a + p.2 < L := by nlinarith
      refine ⟨?_, Finset.card_pair (by nlinarith), ?_⟩
      · intro x hx
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro I hsf haI hsub
        rw [isSumFree_iff] at hsf
        have h1 : m + 1 + (2 * p.1 * a + p.2) ∈ I := hsub (Finset.mem_insert_self _ _)
        have h2 : m + 1 + ((2 * p.1 + 1) * a + p.2) ∈ I :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hsum : (m + 1 + (2 * p.1 * a + p.2)) + a = m + 1 + ((2 * p.1 + 1) * a + p.2) := by
          ring
        exact hsf _ h1 _ haI (hsum ▸ h2)
    · intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨q, hq, rfl⟩
      exact hg_disj p hp q hq (fun h ↦ hne (congrArg g h))
    · rw [Finset.card_image_of_injOn hg_inj, Finset.card_product, Finset.card_range,
        Finset.card_range]
      have hdiv_lt : L < (Q + 1) * (2 * a) := by
        have h1 : 2 * a * Q + L % (2 * a) = L := Nat.div_add_mod L (2 * a)
        have h2 : L % (2 * a) < 2 * a := Nat.mod_lt L (show 0 < 2 * a by omega)
        nlinarith
      nlinarith
  · push Not at hsmall
    let S := Finset.range (L - a)
    let g : ℕ → Finset ℕ := fun t ↦ {m + 1 + t, m + 1 + t + a}
    have hg_disj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → Disjoint (g t₁) (g t₂) := by
      intro t₁ ht₁ t₂ ht₂ hne
      have h1 : t₁ < L - a := Finset.mem_range.mp ht₁
      have h2 : t₂ < L - a := Finset.mem_range.mp ht₂
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    have hg_inj : Set.InjOn g (S : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      have hd := hg_disj t₁ (Finset.mem_coe.mp ht₁) t₂ (Finset.mem_coe.mp ht₂) hne
      rw [heq] at hd
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    refine ⟨S.image g, ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨t, ht, rfl⟩
      have htlt : t < L - a := Finset.mem_range.mp ht
      refine ⟨?_, Finset.card_pair (by omega), ?_⟩
      · intro x hx
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro I hsf haI hsub
        rw [isSumFree_iff] at hsf
        have h1 : m + 1 + t ∈ I := hsub (Finset.mem_insert_self _ _)
        have h2 : m + 1 + t + a ∈ I :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact hsf _ h1 _ haI h2
    · intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨t₂, ht₂, rfl⟩
      exact hg_disj t₁ ht₁ t₂ ht₂ (fun h ↦ hne (congrArg g h))
    · rw [Finset.card_image_of_injOn hg_inj, Finset.card_range]; omega

private lemma greedy_step_matching {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∀ (k : ℕ) (U : Finset ℕ), U.card ≤ k →
      ∃ M ⊆ U, U.card ≤ 2 * M.card ∧ ∀ u ∈ M, u + Δ ∉ M := by
  intro k
  induction k with
  | zero =>
    intro U hk
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst hU0
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | succ k ih =>
    intro U hk
    by_cases hU : U.Nonempty
    · set u := U.min' hU
      have huU : u ∈ U := Finset.min'_mem U hU
      set U' := (U.erase u).erase (u + Δ)
      have hU'sub : U' ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hU'card_le : U'.card ≤ k := by
        have h1 : U'.card ≤ (U.erase u).card := Finset.card_erase_le
        rw [Finset.card_erase_of_mem huU] at h1
        have hpos : 0 < U.card := Finset.card_pos.mpr hU
        omega
      have hU_le : U.card ≤ U'.card + 2 := by
        have h1 : (U.erase u).card ≤ U'.card + 1 := by
          by_cases hm : u + Δ ∈ U.erase u
          · rw [show U' = (U.erase u).erase (u + Δ) from rfl, Finset.card_erase_of_mem hm]
            have hpos := Finset.card_pos.mpr ⟨u + Δ, hm⟩; omega
          · rw [show U' = (U.erase u).erase (u + Δ) from rfl, Finset.erase_eq_of_notMem hm]
            omega
        rw [Finset.card_erase_of_mem huU] at h1
        have hpos : 0 < U.card := Finset.card_pos.mpr hU
        omega
      rcases ih U' hU'card_le with ⟨M', hM'sub, hM'card, hM'free⟩
      have hu_not_M' : u ∉ M' := fun hm ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hM'sub hm)).2).1 rfl
      refine ⟨insert u M', Finset.insert_subset huU (hM'sub.trans hU'sub), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hu_not_M']; omega
      · intro v hv hstep
        rcases Finset.mem_insert.mp hv with rfl | hvM'
        · rcases Finset.mem_insert.mp hstep with heq | hmem
          · omega
          · exact (Finset.mem_erase.mp (hM'sub hmem)).1 rfl
        · rcases Finset.mem_insert.mp hstep with heq | hmem
          · have hle : u ≤ v := Finset.min'_le U v (hU'sub (hM'sub hvM'))
            omega
          · exact hM'free v hvM' hmem
    · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      subst hU0
      exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩

private lemma sum_powerset_pow_mul_pow {α : Type*} [DecidableEq α] (S : Finset α) (a b : ℝ) :
    ∑ T ∈ S.powerset, a ^ T.card * b ^ (S.card - T.card) = (a + b) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ T ∈ S.powerset, a ^ T.card * b ^ ((insert x S).card - T.card) =
          b * ∑ T ∈ S.powerset, a ^ T.card * b ^ (S.card - T.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT ↦ ?_)
        have hTcard : T.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [Finset.card_insert_of_notMem hx, show S.card + 1 - T.card = (S.card - T.card) + 1 by omega,
          pow_succ]
        ring
      have h2 : ∑ T ∈ S.powerset.image (insert x),
            a ^ T.card * b ^ ((insert x S).card - T.card) =
          a * ∑ T ∈ S.powerset, a ^ T.card * b ^ (S.card - T.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl (fun T hT ↦ ?_)
          have hxT : x ∉ T := fun hm ↦ hx (Finset.mem_powerset.mp hT hm)
          rw [Finset.card_insert_of_notMem hxT, Finset.card_insert_of_notMem hx,
            Nat.add_sub_add_right, pow_succ]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have hx1 : x ∉ T₁ := fun hm ↦ hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁) hm)
          have hx2 : x ∉ T₂ := fun hm ↦ hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂) hm)
          have := congrArg (fun Y ↦ Y.erase x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
      rw [h1, h2, ih, Finset.card_insert_of_notMem hx, pow_succ]; ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact hx (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x T'))

private lemma near_half_PQ_baseline {d : ℕ} {T' : Finset ℕ} (hT' : T' ⊆ Finset.range d) :
    let T := insert d T'
    let P := (sumSetNat T T).filter (fun s ↦ d ≤ s)
    let Q := (sumSetNat T T).filter (fun s ↦ s < d)
    T'.card + 1 ≤ P.card ∧
    ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ P.card * ((2 : ℝ) / 3) ^ Q.card ≤
      (1 / 2) * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
  intro T P Q
  have hd_not_T' : d ∉ T' := fun hm ↦ by have := Finset.mem_range.mp (hT' hm); omega
  have hTcard : T.card = T'.card + 1 := Finset.card_insert_of_notMem hd_not_T'
  have hTne : T.Nonempty := ⟨d, Finset.mem_insert_self d T'⟩
  have hP_ge : T'.card + 1 ≤ P.card := by
    have hsub : T.image (· + d) ⊆ P := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨mem_sumSetNat.mpr ⟨t, ht, d, Finset.mem_insert_self d T', rfl⟩, by omega⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), hTcard] at hc
    exact hc
  have hPQ_sum : P.card + Q.card = (sumSetNat T T).card := by
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2; omega
    have hunion : P ∪ Q = sumSetNat T T := by
      ext x; simp only [P, Q, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ if hxd : d ≤ x then Or.inl ⟨hx, hxd⟩ else Or.inr ⟨hx, by omega⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_ge : 2 * T'.card + 1 ≤ P.card + Q.card := by
    have h := card_sumSetNat_ge T T hTne hTne
    omega
  have hj_le_d : T'.card ≤ d := by
    have := Finset.card_le_card hT'; rwa [Finset.card_range] at this
  refine ⟨hP_ge, ?_⟩
  set p_ex := P.card - (T'.card + 1)
  have hP_eq : P.card = (T'.card + 1) + p_ex := by omega
  have hpow_le : ((1 : ℝ) / 2) ^ P.card * ((2 : ℝ) / 3) ^ Q.card ≤
      (1 / 2) * ((1 : ℝ) / 3) ^ T'.card := by
    rw [hP_eq, pow_add]
    have h1 : ((1 : ℝ) / 2) ^ p_ex ≤ ((2 : ℝ) / 3) ^ p_ex :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) p_ex
    have h2 : ((2 : ℝ) / 3) ^ (p_ex + Q.card) ≤ ((2 : ℝ) / 3) ^ T'.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc ((1 : ℝ) / 2) ^ (T'.card + 1) * ((1 : ℝ) / 2) ^ p_ex * ((2 : ℝ) / 3) ^ Q.card
        ≤ ((1 : ℝ) / 2) ^ (T'.card + 1) * ((2 : ℝ) / 3) ^ p_ex * ((2 : ℝ) / 3) ^ Q.card := by
          gcongr
      _ = ((1 : ℝ) / 2) ^ (T'.card + 1) * ((2 : ℝ) / 3) ^ (p_ex + Q.card) := by
          rw [pow_add]; ring
      _ ≤ ((1 : ℝ) / 2) ^ (T'.card + 1) * ((2 : ℝ) / 3) ^ T'.card := by
          gcongr
      _ = (1 / 2) * (((1 : ℝ) / 2) * ((2 : ℝ) / 3)) ^ T'.card := by
          rw [pow_succ, mul_pow]; ring
      _ = (1 / 2) * ((1 : ℝ) / 3) ^ T'.card := by norm_num
  have hsplit_d : ((3 : ℝ) / 4) ^ d = ((3 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
    rw [← pow_add, Nat.add_sub_of_le hj_le_d]
  calc ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ P.card * ((2 : ℝ) / 3) ^ Q.card
      = ((3 : ℝ) / 4) ^ d * (((1 : ℝ) / 2) ^ P.card * ((2 : ℝ) / 3) ^ Q.card) := by ring
    _ ≤ ((3 : ℝ) / 4) ^ d * ((1 / 2) * ((1 : ℝ) / 3) ^ T'.card) := by gcongr
    _ = (1 / 2) * (((3 : ℝ) / 4) * ((1 : ℝ) / 3)) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
        rw [hsplit_d, mul_pow]; ring
    _ = (1 / 2) * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by norm_num

open scoped Classical in
private lemma near_half_baseline_bound {m r d : ℕ} (hr : r ≤ 1) (hd : 1 ≤ d) (hdm : 3 * d < m)
    {T' : Finset ℕ} (hT' : T' ⊆ Finset.range d) :
    let T := insert d T'
    let P := (sumSetNat T T).filter (fun s ↦ d ≤ s)
    let Q := (sumSetNat T T).filter (fun s ↦ s < d)
    let A_minus := T.image (fun t ↦ m - t)
    (((Finset.Ioc m (2 * m + r)).powerset.filter
        (fun B ↦ IsSumFree ((A_minus ∪ B : Finset ℕ) : Set ℕ))).card : ℝ) /
      (2 : ℝ) ^ (m + r) ≤
      ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ P.card * ((2 : ℝ) / 3) ^ Q.card := by
  intro T P Q A_minus
  set U := Finset.Ioc m (2 * m + r)
  have hUcard : U.card = m + r := by rw [Nat.card_Ioc]; omega
  have hT_le : ∀ t ∈ T, t ≤ d := fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact le_rfl
    · have := Finset.mem_range.mp (hT' ht'); omega
  have hP_le : ∀ s ∈ P, d ≤ s ∧ s ≤ 2 * d := fun s hs ↦ by
    have hsf := Finset.mem_filter.mp hs
    rcases mem_sumSetNat.mp hsf.1 with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    exact ⟨hsf.2, by have := hT_le t₁ ht₁; have := hT_le t₂ ht₂; omega⟩
  have hmd_mem : m - d ∈ A_minus :=
    Finset.mem_image.mpr ⟨d, Finset.mem_insert_self d T', rfl⟩
  let gP : ℕ → Finset ℕ := fun s ↦ {2 * m - s}
  let gE : ℕ → Finset ℕ := fun u ↦ {m + u, 2 * m - d + u}
  set ℬP := P.image gP
  set ℬE := (Finset.Icc 1 d).image gE
  have hBP_disj_BE : Disjoint ℬP ℬE := by
    rw [Finset.disjoint_left]; intro X hX1 hX2
    rcases Finset.mem_image.mp hX1 with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hX2 with ⟨u, hu, heq⟩
    have hs' := hP_le s hs
    have hu' := Finset.mem_Icc.mp hu
    have hmem : m + u ∈ gP s := heq ▸ Finset.mem_insert_self _ _
    simp only [gP, Finset.mem_singleton] at hmem
    omega
  have hgP_inj : Set.InjOn gP (P : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := hP_le s₁ (Finset.mem_coe.mp hs₁)
    have h2 := hP_le s₂ (Finset.mem_coe.mp hs₂)
    have hmem : 2 * m - s₁ = 2 * m - s₂ := Finset.singleton_injective heq
    omega
  have hgE_inj : Set.InjOn gE (Finset.Icc 1 d : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hu₁)
    have h2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hu₂)
    have hmem : m + u₁ ∈ gE u₂ := heq ▸ Finset.mem_insert_self _ _
    simp only [gE, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  set ℬ := ℬP ∪ ℬE
  have hℬ_sub : ∀ X ∈ ℬ, X ⊆ U := by
    intro X hX
    rcases Finset.mem_union.mp hX with hXP | hXE
    · rcases Finset.mem_image.mp hXP with ⟨s, hs, rfl⟩
      have hs' := hP_le s hs
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hXE with ⟨u, hu, rfl⟩
      have hu' := Finset.mem_Icc.mp hu
      intro x hx; simp only [gE, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hℬ_disj : (ℬ : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro X hX Y hY hne
    change Disjoint X Y
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hX) with hXP | hXE <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hY) with hYP | hYE
    · rcases Finset.mem_image.mp hXP with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp hYP with ⟨s₂, hs₂, rfl⟩
      have h1 := hP_le s₁ hs₁; have h2 := hP_le s₂ hs₂
      have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg gP h)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gP, Finset.mem_singleton] at hx1 hx2; omega
    · rcases Finset.mem_image.mp hXP with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hYE with ⟨u, hu, rfl⟩
      have hs' := hP_le s hs; have hu' := Finset.mem_Icc.mp hu
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gP, gE, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    · rcases Finset.mem_image.mp hXE with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hYP with ⟨s, hs, rfl⟩
      have hs' := hP_le s hs; have hu' := Finset.mem_Icc.mp hu
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gP, gE, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    · rcases Finset.mem_image.mp hXE with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hYE with ⟨u₂, hu₂, rfl⟩
      have h1 := Finset.mem_Icc.mp hu₁; have h2 := Finset.mem_Icc.mp hu₂
      have hune : u₁ ≠ u₂ := fun h ↦ hne (congrArg gE h)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gE, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
  let Qloc : Finset ℕ → Finset ℕ → Prop := fun _ S ↦ IsSumFree ((A_minus ∪ S : Finset ℕ) : Set ℕ)
  have hsub_F : U.powerset.filter (fun B ↦ IsSumFree ((A_minus ∪ B : Finset ℕ) : Set ℕ)) ⊆
      U.powerset.filter (fun B ↦ ∀ X ∈ ℬ, Qloc X (B ∩ X)) := by
    intro B hB
    have hBf := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨hBf.1, fun X _ ↦
      isSumFree_subset (Finset.union_subset_union_right Finset.inter_subset_left) hBf.2⟩
  have hstep1 := (div_le_div_of_nonneg_right
      (show ((U.powerset.filter (fun B ↦ IsSumFree ((A_minus ∪ B : Finset ℕ) : Set ℕ))).card : ℝ) ≤
          ((U.powerset.filter (fun B ↦ ∀ X ∈ ℬ, Qloc X (B ∩ X))).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub_F) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ U.card)).trans
    (card_powerset_local_blocks U ℬ Qloc hℬ_sub hℬ_disj)
  rw [hUcard] at hstep1
  refine hstep1.trans ?_
  rw [Finset.prod_union hBP_disj_BE, Finset.prod_image hgP_inj, Finset.prod_image hgE_inj]
  have hprodP : ∏ s ∈ P, (((gP s).powerset.filter (Qloc (gP s))).card : ℝ) /
      (2 : ℝ) ^ (gP s).card ≤ ((1 : ℝ) / 2) ^ P.card := by
    calc ∏ s ∈ P, (((gP s).powerset.filter (Qloc (gP s))).card : ℝ) / (2 : ℝ) ^ (gP s).card
        ≤ ∏ _s ∈ P, ((1 : ℝ) / 2) := by
          refine prod_le_prod_nonneg (fun _ _ ↦ by positivity) (fun s hs ↦ ?_)
          refine card_block1_forbid (fun S _ hsf hmem ↦ ?_)
          rcases mem_sumSetNat.mp (Finset.mem_filter.mp hs).1 with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
          have ht1 := hT_le t₁ ht₁; have ht2 := hT_le t₂ ht₂
          dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
          have h1 : m - t₁ ∈ A_minus ∪ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₁, ht₁, rfl⟩)
          have h2 : m - t₂ ∈ A_minus ∪ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₂, ht₂, rfl⟩)
          have h3 : (m - t₁) + (m - t₂) ∈ A_minus ∪ S := by
            rw [show (m - t₁) + (m - t₂) = 2 * m - (t₁ + t₂) by omega]
            exact Finset.mem_union_right _ hmem
          exact hsf _ h1 _ h2 h3
      _ = ((1 : ℝ) / 2) ^ P.card := by rw [Finset.prod_const]
  have hprodE : ∏ u ∈ Finset.Icc 1 d, (((gE u).powerset.filter (Qloc (gE u))).card : ℝ) /
      (2 : ℝ) ^ (gE u).card ≤ ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 3) ^ Q.card := by
    calc ∏ u ∈ Finset.Icc 1 d, (((gE u).powerset.filter (Qloc (gE u))).card : ℝ) /
            (2 : ℝ) ^ (gE u).card
        ≤ ∏ u ∈ Finset.Icc 1 d, (if d - u ∈ Q then (1 : ℝ) / 2 else (3 : ℝ) / 4) := by
          refine prod_le_prod_nonneg (fun _ _ ↦ by positivity) (fun u hu ↦ ?_)
          have hu' := Finset.mem_Icc.mp hu
          split_ifs with hq
          · refine card_block2_forbid_snd (by omega) (fun S _ hsf hmem ↦ ?_)
            rcases mem_sumSetNat.mp (Finset.mem_filter.mp hq).1 with ⟨t₁, ht₁, t₂, ht₂, hsum⟩
            have ht1 := hT_le t₁ ht₁; have ht2 := hT_le t₂ ht₂
            dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
            have h1 : m - t₁ ∈ A_minus ∪ S :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₁, ht₁, rfl⟩)
            have h2 : m - t₂ ∈ A_minus ∪ S :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₂, ht₂, rfl⟩)
            have h3 : (m - t₁) + (m - t₂) ∈ A_minus ∪ S := by
              rw [show (m - t₁) + (m - t₂) = 2 * m - d + u by omega]
              exact Finset.mem_union_right _ hmem
            exact hsf _ h1 _ h2 h3
          · refine card_block2_forbid_pair (Finset.card_pair (by omega)) (fun hsf ↦ ?_)
            dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
            have h1 : m + u ∈ A_minus ∪ gE u :=
              Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            have h2 : m - d ∈ A_minus ∪ gE u := Finset.mem_union_left _ hmd_mem
            have h3 : (m + u) + (m - d) ∈ A_minus ∪ gE u := by
              rw [show (m + u) + (m - d) = 2 * m - d + u by omega]
              exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            exact hsf _ h1 _ h2 h3
      _ = ∏ u ∈ Finset.Icc 1 d, (((3 : ℝ) / 4) * (if d - u ∈ Q then (2 : ℝ) / 3 else 1)) := by
          refine Finset.prod_congr rfl (fun u _ ↦ ?_); split_ifs <;> norm_num
      _ = ((3 : ℝ) / 4) ^ d * ∏ u ∈ Finset.Icc 1 d, (if d - u ∈ Q then (2 : ℝ) / 3 else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]; simp
      _ = ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 3) ^ Q.card := by
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          congr 1
          have hbij : ((Finset.Icc 1 d).filter (fun u ↦ d - u ∈ Q)).card = Q.card := by
            refine Finset.card_bij (fun u _ ↦ d - u)
              (fun u hu ↦ (Finset.mem_filter.mp hu).2)
              (fun u₁ hu₁ u₂ hu₂ heq ↦ by
                have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁).1
                have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₂).1; omega)
              (fun v hv ↦ ?_)
            have hvlt : v < d := (Finset.mem_filter.mp hv).2
            exact ⟨d - v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              by rwa [Nat.sub_sub_self (by omega)]⟩, Nat.sub_sub_self (by omega)⟩
          exact hbij
  calc (∏ s ∈ P, (((gP s).powerset.filter (Qloc (gP s))).card : ℝ) / (2 : ℝ) ^ (gP s).card) *
        (∏ u ∈ Finset.Icc 1 d, (((gE u).powerset.filter (Qloc (gE u))).card : ℝ) /
          (2 : ℝ) ^ (gE u).card)
      ≤ ((1 : ℝ) / 2) ^ P.card * (((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 3) ^ Q.card) :=
        mul_le_mul hprodP hprodE (Finset.prod_nonneg (fun _ _ ↦ by positivity)) (by positivity)
    _ = ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ P.card * ((2 : ℝ) / 3) ^ Q.card := by ring

open scoped Classical in
private lemma near_half_case4_bound {m r d tstar : ℕ} (hr : r ≤ 1) (hd : 1 ≤ d) (hdm : 3 * d < m)
    {T' M : Finset ℕ} (hT' : T' ⊆ Finset.range d) (htstar : tstar ∈ T')
    (hM_sub : M ⊆ (Finset.Icc 1 tstar).filter
      (fun u ↦ tstar - u ∉ (sumSetNat (insert d T') (insert d T')).filter (fun s ↦ s < d)))
    (hM_free : ∀ u ∈ M, u + (d - tstar) ∉ M) :
    let T := insert d T'
    let P := (sumSetNat T T).filter (fun s ↦ d ≤ s)
    let Q := (sumSetNat T T).filter (fun s ↦ s < d)
    let A_minus := T.image (fun t ↦ m - t)
    (((Finset.Ioc m (2 * m + r)).powerset.filter
        (fun B ↦ IsSumFree ((A_minus ∪ B : Finset ℕ) : Set ℕ))).card : ℝ) /
      (2 : ℝ) ^ (m + r) ≤
      ((8 : ℝ) / 9) ^ M.card * ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ P.card *
        ((2 : ℝ) / 3) ^ Q.card := by
  intro T P Q A_minus
  set U := Finset.Ioc m (2 * m + r)
  have hUcard : U.card = m + r := by rw [Nat.card_Ioc]; omega
  have htstar_lt : tstar < d := Finset.mem_range.mp (hT' htstar)
  set Δ := d - tstar
  have hΔ1 : 1 ≤ Δ := by omega
  have hT_le : ∀ t ∈ T, t ≤ d := fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact le_rfl
    · have := Finset.mem_range.mp (hT' ht'); omega
  have hP_le : ∀ s ∈ P, d ≤ s ∧ s ≤ 2 * d := fun s hs ↦ by
    have hsf := Finset.mem_filter.mp hs
    rcases mem_sumSetNat.mp hsf.1 with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    exact ⟨hsf.2, by have := hT_le t₁ ht₁; have := hT_le t₂ ht₂; omega⟩
  have hmd_mem : m - d ∈ A_minus :=
    Finset.mem_image.mpr ⟨d, Finset.mem_insert_self d T', rfl⟩
  have hmt_mem : m - tstar ∈ A_minus :=
    Finset.mem_image.mpr ⟨tstar, Finset.mem_insert_of_mem htstar, rfl⟩
  have hM_mem : ∀ u ∈ M, 1 ≤ u ∧ u ≤ tstar ∧ tstar - u ∉ Q := fun u hu ↦ by
    have hf := Finset.mem_filter.mp (hM_sub hu)
    have hi := Finset.mem_Icc.mp hf.1
    exact ⟨hi.1, hi.2, hf.2⟩
  set M_shift := M.image (· + Δ)
  have hM_disj_shift : Disjoint M M_shift := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨u, hu, rfl⟩
    exact hM_free u hu hx1
  set M_cov := M ∪ M_shift
  have hMcov_sub : M_cov ⊆ Finset.Icc 1 d := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxM | hxS
    · have h := hM_mem x hxM; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
    · rcases Finset.mem_image.mp hxS with ⟨u, hu, rfl⟩
      have h := hM_mem u hu; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  set U_rem := (Finset.Icc 1 d) \ M_cov
  let gP : ℕ → Finset ℕ := fun s ↦ {2 * m - s}
  let gE : ℕ → Finset ℕ := fun u ↦ {m + u, 2 * m - d + u}
  let gM : ℕ → Finset ℕ := fun u ↦ {m + u, 2 * m - d + u, m + u + Δ, 2 * m - d + u + Δ}
  set ℬP := P.image gP
  set ℬR := U_rem.image gE
  set ℬM := M.image gM
  have hgP_inj : Set.InjOn gP (P : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := hP_le s₁ (Finset.mem_coe.mp hs₁)
    have h2 := hP_le s₂ (Finset.mem_coe.mp hs₂)
    have hmem : 2 * m - s₁ = 2 * m - s₂ := Finset.singleton_injective heq
    omega
  have hgE_inj : Set.InjOn gE (U_rem : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu₁)).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu₂)).1
    have hmem : m + u₁ ∈ gE u₂ := heq ▸ Finset.mem_insert_self _ _
    simp only [gE, Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  have hgM_disj : ∀ u₁ ∈ M, ∀ u₂ ∈ M, u₁ ≠ u₂ → Disjoint (gM u₁) (gM u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    have h1 := hM_mem u₁ hu₁; have h2 := hM_mem u₂ hu₂
    have h12 : u₁ + Δ ≠ u₂ := fun h ↦ hM_free u₁ hu₁ (h ▸ hu₂)
    have h21 : u₂ + Δ ≠ u₁ := fun h ↦ hM_free u₂ hu₂ (h ▸ hu₁)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [gM, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    omega
  have hgM_inj : Set.InjOn gM (M : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have hd' := hgM_disj u₁ (Finset.mem_coe.mp hu₁) u₂ (Finset.mem_coe.mp hu₂) hne
    rw [heq] at hd'
    exact Finset.disjoint_left.mp hd' (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hdisj_PR : Disjoint ℬP ℬR := by
    rw [Finset.disjoint_left]; intro X hX1 hX2
    rcases Finset.mem_image.mp hX1 with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hX2 with ⟨u, hu, heq⟩
    have hs' := hP_le s hs; have hu' := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu).1
    have hmem : m + u ∈ gP s := heq ▸ Finset.mem_insert_self _ _
    simp only [gP, Finset.mem_singleton] at hmem; omega
  have hdisj_PM : Disjoint ℬP ℬM := by
    rw [Finset.disjoint_left]; intro X hX1 hX2
    rcases Finset.mem_image.mp hX1 with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hX2 with ⟨u, hu, heq⟩
    have hs' := hP_le s hs; have hu' := hM_mem u hu
    have hmem : m + u ∈ gP s := heq ▸ Finset.mem_insert_self _ _
    simp only [gP, Finset.mem_singleton] at hmem; omega
  have hdisj_RM : Disjoint ℬR ℬM := by
    rw [Finset.disjoint_left]; intro X hX1 hX2
    rcases Finset.mem_image.mp hX1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hX2 with ⟨u₂, hu₂, heq⟩
    have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu₁).1
    have h1not := (Finset.mem_sdiff.mp hu₁).2
    have h2 := hM_mem u₂ hu₂
    have hmem : m + u₁ ∈ gM u₂ := heq ▸ Finset.mem_insert_self _ _
    simp only [gM, Finset.mem_insert, Finset.mem_singleton] at hmem
    have hcases : u₁ = u₂ ∨ u₁ = u₂ + Δ := by omega
    rcases hcases with rfl | rfl
    · exact h1not (Finset.mem_union_left _ hu₂)
    · exact h1not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₂, hu₂, rfl⟩))
  set ℬ := ℬP ∪ ℬR ∪ ℬM
  have hℬ_sub : ∀ X ∈ ℬ, X ⊆ U := by
    intro X hX
    rcases Finset.mem_union.mp hX with hPR | hXM
    · rcases Finset.mem_union.mp hPR with hXP | hXR
      · rcases Finset.mem_image.mp hXP with ⟨s, hs, rfl⟩
        have hs' := hP_le s hs
        intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_image.mp hXR with ⟨u, hu, rfl⟩
        have hu' := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu).1
        intro x hx; simp only [gE, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hXM with ⟨u, hu, rfl⟩
      have hu' := hM_mem u hu
      intro x hx; simp only [gM, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hℬ_disj : (ℬ : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro X hX Y hY hne
    change Disjoint X Y
    have hmem_split : ∀ Z ∈ ℬ, Z ∈ ℬP ∨ Z ∈ ℬR ∨ Z ∈ ℬM := fun Z hZ ↦ by
      rcases Finset.mem_union.mp hZ with h1 | h2
      · rcases Finset.mem_union.mp h1 with h11 | h12
        · exact Or.inl h11
        · exact Or.inr (Or.inl h12)
      · exact Or.inr (Or.inr h2)
    rcases hmem_split X (Finset.mem_coe.mp hX) with hXP | hXR | hXM <;>
    rcases hmem_split Y (Finset.mem_coe.mp hY) with hYP | hYR | hYM
    · rcases Finset.mem_image.mp hXP with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp hYP with ⟨s₂, hs₂, rfl⟩
      have h1 := hP_le s₁ hs₁; have h2 := hP_le s₂ hs₂
      have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg gP h)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gP, Finset.mem_singleton] at hx1 hx2; omega
    · rcases Finset.mem_image.mp hXP with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hYR with ⟨u, hu, rfl⟩
      have hs' := hP_le s hs; have hu' := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu).1
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gP, gE, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    · rcases Finset.mem_image.mp hXP with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hYM with ⟨u, hu, rfl⟩
      have hs' := hP_le s hs; have hu' := hM_mem u hu
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gP, gM, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    · rcases Finset.mem_image.mp hXR with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hYP with ⟨s, hs, rfl⟩
      have hs' := hP_le s hs; have hu' := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu).1
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gP, gE, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    · rcases Finset.mem_image.mp hXR with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hYR with ⟨u₂, hu₂, rfl⟩
      have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu₂).1
      have hune : u₁ ≠ u₂ := fun h ↦ hne (congrArg gE h)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gE, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    · rcases Finset.mem_image.mp hXR with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hYM with ⟨u₂, hu₂, rfl⟩
      have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu₁).1
      have h1not := (Finset.mem_sdiff.mp hu₁).2
      have h2 := hM_mem u₂ hu₂
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gE, gM, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      have hcases : u₁ = u₂ ∨ u₁ = u₂ + Δ := by omega
      rcases hcases with rfl | rfl
      · exact h1not (Finset.mem_union_left _ hu₂)
      · exact h1not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₂, hu₂, rfl⟩))
    · rcases Finset.mem_image.mp hXM with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hYP with ⟨s, hs, rfl⟩
      have hs' := hP_le s hs; have hu' := hM_mem u hu
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gP, gM, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
    · rcases Finset.mem_image.mp hXM with ⟨u₂, hu₂, rfl⟩
      rcases Finset.mem_image.mp hYR with ⟨u₁, hu₁, rfl⟩
      have h1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu₁).1
      have h1not := (Finset.mem_sdiff.mp hu₁).2
      have h2 := hM_mem u₂ hu₂
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [gE, gM, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      have hcases : u₁ = u₂ ∨ u₁ = u₂ + Δ := by omega
      rcases hcases with rfl | rfl
      · exact h1not (Finset.mem_union_left _ hu₂)
      · exact h1not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₂, hu₂, rfl⟩))
    · rcases Finset.mem_image.mp hXM with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hYM with ⟨u₂, hu₂, rfl⟩
      exact hgM_disj u₁ hu₁ u₂ hu₂ (fun h ↦ hne (congrArg gM h))
  let Qloc : Finset ℕ → Finset ℕ → Prop := fun _ S ↦ IsSumFree ((A_minus ∪ S : Finset ℕ) : Set ℕ)
  have hsub_F : U.powerset.filter (fun B ↦ IsSumFree ((A_minus ∪ B : Finset ℕ) : Set ℕ)) ⊆
      U.powerset.filter (fun B ↦ ∀ X ∈ ℬ, Qloc X (B ∩ X)) := by
    intro B hB
    have hBf := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨hBf.1, fun X _ ↦
      isSumFree_subset (Finset.union_subset_union_right Finset.inter_subset_left) hBf.2⟩
  have hstep1 := (div_le_div_of_nonneg_right
      (show ((U.powerset.filter (fun B ↦ IsSumFree ((A_minus ∪ B : Finset ℕ) : Set ℕ))).card : ℝ) ≤
          ((U.powerset.filter (fun B ↦ ∀ X ∈ ℬ, Qloc X (B ∩ X))).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub_F) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ U.card)).trans
    (card_powerset_local_blocks U ℬ Qloc hℬ_sub hℬ_disj)
  rw [hUcard] at hstep1
  refine hstep1.trans ?_
  rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_PM, hdisj_RM⟩),
    Finset.prod_union hdisj_PR,
    Finset.prod_image hgP_inj, Finset.prod_image hgE_inj, Finset.prod_image hgM_inj]
  let w : ℕ → ℝ := fun u ↦ if d - u ∈ Q then (1 : ℝ) / 2 else (3 : ℝ) / 4
  have hprodP : ∏ s ∈ P, (((gP s).powerset.filter (Qloc (gP s))).card : ℝ) /
      (2 : ℝ) ^ (gP s).card ≤ ((1 : ℝ) / 2) ^ P.card := by
    calc ∏ s ∈ P, (((gP s).powerset.filter (Qloc (gP s))).card : ℝ) / (2 : ℝ) ^ (gP s).card
        ≤ ∏ _s ∈ P, ((1 : ℝ) / 2) := by
          refine prod_le_prod_nonneg (fun _ _ ↦ by positivity) (fun s hs ↦ ?_)
          refine card_block1_forbid (fun S _ hsf hmem ↦ ?_)
          rcases mem_sumSetNat.mp (Finset.mem_filter.mp hs).1 with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
          have ht1 := hT_le t₁ ht₁; have ht2 := hT_le t₂ ht₂
          dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
          have h1 : m - t₁ ∈ A_minus ∪ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₁, ht₁, rfl⟩)
          have h2 : m - t₂ ∈ A_minus ∪ S :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₂, ht₂, rfl⟩)
          have h3 : (m - t₁) + (m - t₂) ∈ A_minus ∪ S := by
            rw [show (m - t₁) + (m - t₂) = 2 * m - (t₁ + t₂) by omega]
            exact Finset.mem_union_right _ hmem
          exact hsf _ h1 _ h2 h3
      _ = ((1 : ℝ) / 2) ^ P.card := by rw [Finset.prod_const]
  have hprodR : ∏ u ∈ U_rem, (((gE u).powerset.filter (Qloc (gE u))).card : ℝ) /
      (2 : ℝ) ^ (gE u).card ≤ ∏ u ∈ U_rem, w u := by
    refine prod_le_prod_nonneg (fun _ _ ↦ by positivity) (fun u hu ↦ ?_)
    have hu' := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu).1
    dsimp only [w]
    split_ifs with hq
    · refine card_block2_forbid_snd (by omega) (fun S _ hsf hmem ↦ ?_)
      rcases mem_sumSetNat.mp (Finset.mem_filter.mp hq).1 with ⟨t₁, ht₁, t₂, ht₂, hsum⟩
      have ht1 := hT_le t₁ ht₁; have ht2 := hT_le t₂ ht₂
      dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
      have h1 : m - t₁ ∈ A_minus ∪ S :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₁, ht₁, rfl⟩)
      have h2 : m - t₂ ∈ A_minus ∪ S :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₂, ht₂, rfl⟩)
      have h3 : (m - t₁) + (m - t₂) ∈ A_minus ∪ S := by
        rw [show (m - t₁) + (m - t₂) = 2 * m - d + u by omega]
        exact Finset.mem_union_right _ hmem
      exact hsf _ h1 _ h2 h3
    · refine card_block2_forbid_pair (Finset.card_pair (by omega)) (fun hsf ↦ ?_)
      dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
      have h1 : m + u ∈ A_minus ∪ gE u := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have h2 : m - d ∈ A_minus ∪ gE u := Finset.mem_union_left _ hmd_mem
      have h3 : (m + u) + (m - d) ∈ A_minus ∪ gE u := by
        rw [show (m + u) + (m - d) = 2 * m - d + u by omega]
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hsf _ h1 _ h2 h3
  have hprodM : ∏ u ∈ M, (((gM u).powerset.filter (Qloc (gM u))).card : ℝ) /
      (2 : ℝ) ^ (gM u).card ≤ ((8 : ℝ) / 9) ^ M.card * ∏ u ∈ M, (w u * w (u + Δ)) := by
    calc ∏ u ∈ M, (((gM u).powerset.filter (Qloc (gM u))).card : ℝ) / (2 : ℝ) ^ (gM u).card
        ≤ ∏ u ∈ M, (((8 : ℝ) / 9) * (w u * w (u + Δ))) := by
          refine prod_le_prod_nonneg (fun _ _ ↦ by positivity) (fun u hu ↦ ?_)
          have hu' := hM_mem u hu
          have hnotQ : d - (u + Δ) ∉ Q := by
            have heq : d - (u + Δ) = tstar - u := by omega
            rw [heq]; exact hu'.2.2
          have hw_shift : w (u + Δ) = (3 : ℝ) / 4 := by simp only [w, hnotQ, ↓reduceIte]
          have hQ2 : ∀ S ⊆ gM u, Qloc (gM u) S →
              ¬ (m + u + Δ ∈ S ∧ 2 * m - d + u + Δ ∈ S) := by
            intro S _ hsf ⟨h1, h2⟩
            dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
            have hsum : (m + u + Δ) + (m - d) = 2 * m - d + u + Δ := by omega
            exact hsf _ (Finset.mem_union_right _ h1) _ (Finset.mem_union_left _ hmd_mem)
              (hsum ▸ Finset.mem_union_right _ h2)
          have hQ3 : ∀ S ⊆ gM u, Qloc (gM u) S →
              ¬ (m + u ∈ S ∧ 2 * m - d + u + Δ ∈ S) := by
            intro S _ hsf ⟨h1, h2⟩
            dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
            have hsum : (m + u) + (m - tstar) = 2 * m - d + u + Δ := by omega
            exact hsf _ (Finset.mem_union_right _ h1) _ (Finset.mem_union_left _ hmt_mem)
              (hsum ▸ Finset.mem_union_right _ h2)
          by_cases hqu : d - u ∈ Q
          · have hwu : w u = (1 : ℝ) / 2 := by simp only [w, hqu, ↓reduceIte]
            have hQ1 : ∀ S ⊆ gM u, Qloc (gM u) S → 2 * m - d + u ∉ S := by
              intro S _ hsf hmem
              rcases mem_sumSetNat.mp (Finset.mem_filter.mp hqu).1 with ⟨t₁, ht₁, t₂, ht₂, hsum⟩
              have ht1 := hT_le t₁ ht₁; have ht2 := hT_le t₂ ht₂
              dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
              have h1 : m - t₁ ∈ A_minus ∪ S :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₁, ht₁, rfl⟩)
              have h2 : m - t₂ ∈ A_minus ∪ S :=
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t₂, ht₂, rfl⟩)
              have h3 : (m - t₁) + (m - t₂) ∈ A_minus ∪ S := by
                rw [show (m - t₁) + (m - t₂) = 2 * m - d + u by omega]
                exact Finset.mem_union_right _ hmem
              exact hsf _ h1 _ h2 h3
            have h4 := card_block4_cross_forbid (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) hQ1 hQ2 hQ3
            rw [hwu, hw_shift]; linarith
          · have hwu : w u = (3 : ℝ) / 4 := by simp only [w, hqu, ↓reduceIte]
            have hQ1 : ∀ S ⊆ gM u, Qloc (gM u) S → ¬ (m + u ∈ S ∧ 2 * m - d + u ∈ S) := by
              intro S _ hsf ⟨h1, h2⟩
              dsimp only [Qloc] at hsf; rw [isSumFree_iff] at hsf
              have hsum : (m + u) + (m - d) = 2 * m - d + u := by omega
              exact hsf _ (Finset.mem_union_right _ h1) _ (Finset.mem_union_left _ hmd_mem)
                (hsum ▸ Finset.mem_union_right _ h2)
            have h4 := card_block4_cross_pair (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) hQ1 hQ2 hQ3
            rw [hwu, hw_shift]; linarith
      _ = ((8 : ℝ) / 9) ^ M.card * ∏ u ∈ M, (w u * w (u + Δ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hprod_all_w : (∏ u ∈ U_rem, w u) * (∏ u ∈ M, (w u * w (u + Δ))) =
      ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 3) ^ Q.card := by
    have hMprod : ∏ u ∈ M, (w u * w (u + Δ)) = ∏ u ∈ M_cov, w u := by
      rw [Finset.prod_mul_distrib, Finset.prod_union hM_disj_shift]
      congr 1
      rw [Finset.prod_image (fun a _ b _ h ↦ by omega)]
    rw [hMprod, ← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hMcov_sub]
    calc ∏ u ∈ Finset.Icc 1 d, w u
        = ∏ u ∈ Finset.Icc 1 d, (((3 : ℝ) / 4) * (if d - u ∈ Q then (2 : ℝ) / 3 else 1)) := by
          refine Finset.prod_congr rfl (fun u _ ↦ ?_); dsimp only [w]; split_ifs <;> norm_num
      _ = ((3 : ℝ) / 4) ^ d * ∏ u ∈ Finset.Icc 1 d, (if d - u ∈ Q then (2 : ℝ) / 3 else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]; simp
      _ = ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 3) ^ Q.card := by
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          congr 1
          refine Finset.card_bij (fun u _ ↦ d - u)
            (fun u hu ↦ (Finset.mem_filter.mp hu).2)
            (fun u₁ hu₁ u₂ hu₂ heq ↦ by
              have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁).1
              have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₂).1; omega)
            (fun v hv ↦ ?_)
          have hvlt : v < d := (Finset.mem_filter.mp hv).2
          exact ⟨d - v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by rwa [Nat.sub_sub_self (by omega)]⟩, Nat.sub_sub_self (by omega)⟩
  have hmul1 : (∏ s ∈ P, (((gP s).powerset.filter (Qloc (gP s))).card : ℝ) /
      (2 : ℝ) ^ (gP s).card) *
      (∏ u ∈ U_rem, (((gE u).powerset.filter (Qloc (gE u))).card : ℝ) /
        (2 : ℝ) ^ (gE u).card) ≤
      ((1 : ℝ) / 2) ^ P.card * (∏ u ∈ U_rem, w u) :=
    mul_le_mul hprodP hprodR (Finset.prod_nonneg (fun _ _ ↦ by positivity)) (by positivity)
  have hmul2 := mul_le_mul hmul1 hprodM
    (Finset.prod_nonneg (fun _ _ ↦ by positivity))
    (mul_nonneg (by positivity) (Finset.prod_nonneg (fun u _ ↦ by dsimp only [w]; split_ifs <;> norm_num)))
  calc _ ≤ (((1 : ℝ) / 2) ^ P.card * (∏ u ∈ U_rem, w u)) *
          (((8 : ℝ) / 9) ^ M.card * (∏ u ∈ M, (w u * w (u + Δ)))) := hmul2
    _ = ((8 : ℝ) / 9) ^ M.card * ((1 : ℝ) / 2) ^ P.card *
          ((∏ u ∈ U_rem, w u) * (∏ u ∈ M, (w u * w (u + Δ)))) := by ring
    _ = ((8 : ℝ) / 9) ^ M.card * ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ P.card *
          ((2 : ℝ) / 3) ^ Q.card := by rw [hprod_all_w]; ring

open scoped Classical in
private lemma near_half_tail_decay {m r d : ℕ} (hr : r ≤ 1) (hd : 1 ≤ d) (hdm : 3 * d < m) :
    (((Finset.Icc (m - d) (2 * m + r)).powerset.filter
        (fun A : Finset ℕ ↦ IsSumFree (A : Set ℕ) ∧ m - d ∈ A)).card : ℝ) ≤
      6 * ((999 : ℝ) / 1000) ^ d * (2 : ℝ) ^ (m + r) := by
  set n := 2 * m + r
  set F := (Finset.Icc (m - d) n).powerset.filter
    (fun A : Finset ℕ ↦ IsSumFree (A : Set ℕ) ∧ m - d ∈ A)
  let extSet : Finset ℕ → Finset (Finset ℕ) := fun T' ↦
    (Finset.Ioc m n).powerset.filter
      (fun B ↦ IsSumFree ((((insert d T').image (fun t ↦ m - t)) ∪ B : Finset ℕ) : Set ℕ))
  let prof : Finset ℕ → Finset ℕ := fun A ↦ ((A.filter (· ≤ m)).image (fun x ↦ m - x)).erase d
  have hF_le_sum : F.card ≤ ∑ T' ∈ (Finset.range d).powerset, (extSet T').card := by
    have hmap : ∀ A ∈ F, prof A ∈ (Finset.range d).powerset := by
      intro A hA
      have hAf := Finset.mem_filter.mp hA
      have hAsub := Finset.mem_powerset.mp hAf.1
      refine Finset.mem_powerset.mpr (fun t ht ↦ ?_)
      have hte := Finset.mem_erase.mp ht
      rcases Finset.mem_image.mp hte.2 with ⟨x, hx, rfl⟩
      have hxf := Finset.mem_filter.mp hx
      have hxI := Finset.mem_Icc.mp (hAsub hxf.1)
      exact Finset.mem_range.mpr (by omega)
    have hF_filt : F.filter (fun A ↦ prof A ∈ (Finset.range d).powerset) = F :=
      Finset.filter_true_of_mem hmap
    rw [← hF_filt, ← Finset.sum_card_fiberwise_eq_card_filter (s := F)
        (t := (Finset.range d).powerset) (g := prof)]
    refine Finset.sum_le_sum (fun T' hT' ↦ ?_)
    refine Finset.card_le_card_of_injOn (fun A ↦ A.filter (fun x ↦ m < x))
      (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
    · have hAf := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      have hAF := Finset.mem_filter.mp hAf.1
      have hAsub := Finset.mem_powerset.mp hAF.1
      have hA_eq : ((insert d T').image (fun t ↦ m - t)) ∪ A.filter (fun x ↦ m < x) = A := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro (⟨t, rfl | ht', rfl⟩ | ⟨hxA, _⟩)
          · exact hAF.2.2
          · rw [← hAf.2] at ht'
            rcases Finset.mem_image.mp (Finset.mem_erase.mp ht').2 with ⟨y, hy, hyeq⟩
            have hyf := Finset.mem_filter.mp hy
            have hyI := Finset.mem_Icc.mp (hAsub hyf.1)
            have : m - (m - y) = y := by omega
            rw [← hyeq, this]; exact hyf.1
          · exact hxA
        · intro hxA
          have hxI := Finset.mem_Icc.mp (hAsub hxA)
          by_cases hxm : x ≤ m
          · left
            by_cases hxd : x = m - d
            · exact ⟨d, Or.inl rfl, hxd.symm⟩
            · refine ⟨m - x, Or.inr ?_, by omega⟩
              rw [← hAf.2]
              exact Finset.mem_erase.mpr ⟨by omega,
                Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hxm⟩, rfl⟩⟩
          · exact Or.inr ⟨hxA, by omega⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩)
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        exact Finset.mem_Ioc.mpr ⟨hxf.2, (Finset.mem_Icc.mp (hAsub hxf.1)).2⟩
      · rw [hA_eq]; exact hAF.2.1
    · have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hA₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hA₂)
      have h1F := Finset.mem_filter.mp h1.1
      have h2F := Finset.mem_filter.mp h2.1
      have h1sub := Finset.mem_powerset.mp h1F.1
      have h2sub := Finset.mem_powerset.mp h2F.1
      ext x
      by_cases hxm : x ≤ m
      · by_cases hxd : x = m - d
        · subst hxd; exact ⟨fun _ ↦ h2F.2.2, fun _ ↦ h1F.2.2⟩
        · have hmem_prof : ∀ A : Finset ℕ, A ⊆ Finset.Icc (m - d) n →
              (x ∈ A ↔ m - x ∈ prof A) := fun A hAsub ↦ by
            constructor
            · intro hxA
              have hxI := Finset.mem_Icc.mp (hAsub hxA)
              exact Finset.mem_erase.mpr ⟨by omega,
                Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hxm⟩, rfl⟩⟩
            · intro hmp
              rcases Finset.mem_image.mp (Finset.mem_erase.mp hmp).2 with ⟨y, hy, hyeq⟩
              have hyf := Finset.mem_filter.mp hy
              have hyI := Finset.mem_Icc.mp (hAsub hyf.1)
              have hxy : y = x := by omega
              exact hxy ▸ hyf.1
          rw [hmem_prof A₁ h1sub, hmem_prof A₂ h2sub, h1.2, h2.2]
      · have hxgt : m < x := by omega
        have hmem_gt : ∀ A : Finset ℕ, x ∈ A ↔ x ∈ A.filter (fun y ↦ m < y) := fun A ↦ by
          simp [Finset.mem_filter, hxgt]
        dsimp only at heq
        rw [hmem_gt A₁, hmem_gt A₂, heq]
  -- Now bound ∑ T' ∈ (range d).powerset, (extSet T').card / 2^(m + r) ≤ 6 * (999/1000)^d
  let w : Finset ℕ → ℝ := fun T' ↦ ((extSet T').card : ℝ) / (2 : ℝ) ^ (m + r)
  suffices hsum_le : ∑ T' ∈ (Finset.range d).powerset, w T' ≤ 6 * ((999 : ℝ) / 1000) ^ d by
    have h1 : (F.card : ℝ) / (2 : ℝ) ^ (m + r) ≤ ∑ T' ∈ (Finset.range d).powerset, w T' := by
      have hR : (F.card : ℝ) ≤ ∑ T' ∈ (Finset.range d).powerset, ((extSet T').card : ℝ) := by
        exact_mod_cast hF_le_sum
      calc (F.card : ℝ) / (2 : ℝ) ^ (m + r)
          ≤ (∑ T' ∈ (Finset.range d).powerset, ((extSet T').card : ℝ)) / (2 : ℝ) ^ (m + r) :=
            div_le_div_of_nonneg_right hR (by positivity)
        _ = ∑ T' ∈ (Finset.range d).powerset, w T' := Finset.sum_div _ _ _
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + r))).mp (h1.trans hsum_le)
  set θ : ℝ := (999 : ℝ) / 1000
  have hθ_nn : 0 ≤ θ := by norm_num [θ]
  have hθ_le1 : θ ≤ 1 := by norm_num [θ]
  let Qof : Finset ℕ → Finset ℕ := fun T' ↦
    (sumSetNat (insert d T') (insert d T')).filter (fun s ↦ s < d)
  let Pof : Finset ℕ → Finset ℕ := fun T' ↦
    (sumSetNat (insert d T') (insert d T')).filter (fun s ↦ d ≤ s)
  have hw_base : ∀ T' ∈ (Finset.range d).powerset,
      w T' ≤ (1 / 2) * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := fun T' hT' ↦
    (near_half_baseline_bound hr hd hdm (Finset.mem_powerset.mp hT')).trans
      (near_half_PQ_baseline (Finset.mem_powerset.mp hT')).2
  -- Partition into 6 cases
  set Ω := (Finset.range d).powerset
  set S0 := Ω.filter (fun T' ↦ T'.card = 0)
  set S1 := Ω.filter (fun T' ↦ 1 ≤ T'.card ∧ ∀ t ∈ T', 2 * t < d)
  set S2a := Ω.filter (fun T' ↦ 8 * T'.card ≤ d)
  set S2b := Ω.filter (fun T' ↦ 3 * d ≤ 8 * T'.card)
  set S3 := Ω.filter (fun T' ↦ 20 * T'.card + d ≤ 20 * (Qof T').card)
  set S4 := Ω.filter (fun T' ↦ d < 8 * T'.card ∧ 8 * T'.card < 3 * d ∧
    (∃ t ∈ T', d ≤ 2 * t) ∧ 20 * (Qof T').card < 20 * T'.card + d)
  have hcov : Ω ⊆ S0 ∪ S1 ∪ S2a ∪ S2b ∪ S3 ∪ S4 := by
    intro T' hT'
    simp only [S0, S1, S2a, S2b, S3, S4, Finset.mem_union, Finset.mem_filter]
    by_cases h0 : T'.card = 0
    · left; left; left; left; left; exact ⟨hT', h0⟩
    · by_cases h1 : ∀ t ∈ T', 2 * t < d
      · left; left; left; left; right; exact ⟨hT', by omega, h1⟩
      · push Not at h1
        by_cases h2a : 8 * T'.card ≤ d
        · left; left; left; right; exact ⟨hT', h2a⟩
        · by_cases h2b : 3 * d ≤ 8 * T'.card
          · left; left; right; exact ⟨hT', h2b⟩
          · by_cases h3 : 20 * T'.card + d ≤ 20 * (Qof T').card
            · left; right; exact ⟨hT', h3⟩
            · right; exact ⟨hT', by omega, by omega, h1, by omega⟩
  have hsum_cov : ∑ T' ∈ Ω, w T' ≤
      (∑ T' ∈ S0, w T') + (∑ T' ∈ S1, w T') + (∑ T' ∈ S2a, w T') +
      (∑ T' ∈ S2b, w T') + (∑ T' ∈ S3, w T') + (∑ T' ∈ S4, w T') := by
    have hnn : ∀ T' : Finset ℕ, 0 ≤ w T' := fun _ ↦ by positivity
    calc ∑ T' ∈ Ω, w T'
        ≤ ∑ T' ∈ S0 ∪ S1 ∪ S2a ∪ S2b ∪ S3 ∪ S4, w T' :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ hnn _)
      _ ≤ (∑ T' ∈ S0 ∪ S1 ∪ S2a ∪ S2b ∪ S3, w T') + ∑ T' ∈ S4, w T' :=
          sum_union_le_add hnn
      _ ≤ (∑ T' ∈ S0 ∪ S1 ∪ S2a ∪ S2b, w T') + (∑ T' ∈ S3, w T') + ∑ T' ∈ S4, w T' := by
          have := sum_union_le_add (s₁ := S0 ∪ S1 ∪ S2a ∪ S2b) (s₂ := S3) hnn; linarith
      _ ≤ (∑ T' ∈ S0 ∪ S1 ∪ S2a, w T') + (∑ T' ∈ S2b, w T') + (∑ T' ∈ S3, w T') +
          ∑ T' ∈ S4, w T' := by
          have := sum_union_le_add (s₁ := S0 ∪ S1 ∪ S2a) (s₂ := S2b) hnn; linarith
      _ ≤ (∑ T' ∈ S0 ∪ S1, w T') + (∑ T' ∈ S2a, w T') + (∑ T' ∈ S2b, w T') +
          (∑ T' ∈ S3, w T') + ∑ T' ∈ S4, w T' := by
          have := sum_union_le_add (s₁ := S0 ∪ S1) (s₂ := S2a) hnn; linarith
      _ ≤ _ := by
          have := sum_union_le_add (s₁ := S0) (s₂ := S1) hnn; linarith
  -- Bound S0
  have hS0 : ∑ T' ∈ S0, w T' ≤ θ ^ d := by
    have hS0_sub : S0 ⊆ {∅} := by
      intro T' hT'; rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Finset.mem_filter.mp hT').2
    calc ∑ T' ∈ S0, w T' ≤ ∑ T' ∈ ({∅} : Finset (Finset ℕ)), w T' :=
          Finset.sum_le_sum_of_subset_of_nonneg hS0_sub (fun _ _ _ ↦ by positivity)
      _ = w ∅ := by simp
      _ ≤ (1 / 2) * ((1 : ℝ) / 4) ^ 0 * ((3 : ℝ) / 4) ^ (d - 0) :=
          hw_base ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
      _ ≤ ((3 : ℝ) / 4) ^ d := by
          simp only [pow_zero, mul_one, Nat.sub_zero]
          have : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ d := by positivity
          linarith
      _ ≤ θ ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num [θ]) d
  -- Bound S1
  have hS1 : ∑ T' ∈ S1, w T' ≤ θ ^ d := by
    have hterm : ∀ T' ∈ S1, w T' ≤ ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 9) ^ T'.card := by
      intro T' hT'
      have hf := Finset.mem_filter.mp hT'
      have hsub := Finset.mem_powerset.mp hf.1
      have hbase := near_half_baseline_bound hr hd hdm hsub
      have hPge := (near_half_PQ_baseline hsub).1
      have hQge : 2 * T'.card - 1 ≤ (Qof T').card := by
        have hsubQ : sumSetNat T' T' ⊆ Qof T' := by
          intro s hs
          rcases mem_sumSetNat.mp hs with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
          exact Finset.mem_filter.mpr ⟨mem_sumSetNat.mpr
            ⟨t₁, Finset.mem_insert_of_mem ht₁, t₂, Finset.mem_insert_of_mem ht₂, rfl⟩,
            by have := hf.2.2 t₁ ht₁; have := hf.2.2 t₂ ht₂; omega⟩
        have hne : T'.Nonempty := Finset.card_pos.mp (by omega)
        have hsum := card_sumSetNat_ge T' T' hne hne
        have hcard := Finset.card_le_card hsubQ
        omega
      have hPpow : ((1 : ℝ) / 2) ^ (Pof T').card ≤ ((1 : ℝ) / 2) ^ (T'.card + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hPge
      have hQpow : ((2 : ℝ) / 3) ^ (Qof T').card ≤ ((2 : ℝ) / 3) ^ (2 * T'.card - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hQge
      have hsplit : ((1 : ℝ) / 2) ^ (T'.card + 1) * ((2 : ℝ) / 3) ^ (2 * T'.card - 1) =
          ((3 : ℝ) / 4) * ((2 : ℝ) / 9) ^ T'.card := by
        have h2j : 2 * T'.card = (2 * T'.card - 1) + 1 := by omega
        have hmul : ((2 : ℝ) / 3) ^ (2 * T'.card - 1) =
            ((3 : ℝ) / 2) * ((4 : ℝ) / 9) ^ T'.card := by
          have h1 : ((2 : ℝ) / 3) ^ (2 * T'.card) =
              ((2 : ℝ) / 3) ^ (2 * T'.card - 1) * ((2 : ℝ) / 3) := by
            conv_lhs => rw [h2j, pow_succ]
          have h2 : ((2 : ℝ) / 3) ^ (2 * T'.card) = ((4 : ℝ) / 9) ^ T'.card := by
            rw [pow_mul]; norm_num
          linarith
        have h29 : ((1 : ℝ) / 2) ^ T'.card * ((4 : ℝ) / 9) ^ T'.card = ((2 : ℝ) / 9) ^ T'.card := by
          rw [← mul_pow]; norm_num
        rw [pow_succ, hmul]
        calc ((1 : ℝ) / 2) ^ T'.card * ((1 : ℝ) / 2) * (((3 : ℝ) / 2) * ((4 : ℝ) / 9) ^ T'.card)
            = ((3 : ℝ) / 4) * (((1 : ℝ) / 2) ^ T'.card * ((4 : ℝ) / 9) ^ T'.card) := by ring
          _ = ((3 : ℝ) / 4) * ((2 : ℝ) / 9) ^ T'.card := by rw [h29]
      calc w T' ≤ ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ (Pof T').card * ((2 : ℝ) / 3) ^ (Qof T').card := hbase
        _ ≤ ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ (T'.card + 1) * ((2 : ℝ) / 3) ^ (2 * T'.card - 1) := by
            gcongr
        _ = ((3 : ℝ) / 4) ^ d * (((3 : ℝ) / 4) * ((2 : ℝ) / 9) ^ T'.card) := by
            rw [mul_assoc, hsplit]
        _ ≤ ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 9) ^ T'.card := by
            have : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 9) ^ T'.card := by positivity
            linarith
    calc ∑ T' ∈ S1, w T'
        ≤ ∑ T' ∈ S1, ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 9) ^ T'.card := Finset.sum_le_sum hterm
      _ ≤ ∑ T' ∈ Ω, ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 9) ^ T'.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = ((3 : ℝ) / 4) ^ d * ∑ T' ∈ Ω, ((2 : ℝ) / 9) ^ T'.card * (1 : ℝ) ^ ((Finset.range d).card - T'.card) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun T' _ ↦ by simp)
      _ = ((3 : ℝ) / 4) ^ d * ((2 : ℝ) / 9 + 1) ^ d := by
          rw [sum_powerset_pow_mul_pow, Finset.card_range]
      _ = ((11 : ℝ) / 12) ^ d := by rw [← mul_pow]; norm_num
      _ ≤ θ ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num [θ]) d
  -- Bound S2a
  have hS2a : ∑ T' ∈ S2a, w T' ≤ θ ^ d := by
    set α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 8)
    have hα_pos : 0 < α := by positivity
    have hα8 : α ^ 8 = 2 := by
      dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hα1 : 1 ≤ α := by
      have : (1 : ℝ) ^ 8 ≤ α ^ 8 := by rw [hα8]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) hα_pos.le this
    have hα_bound : α * ((7 : ℝ) / 8) ≤ θ := by
      have h8 : (α * ((7 : ℝ) / 8)) ^ 8 ≤ θ ^ 8 := by
        rw [mul_pow, hα8]; norm_num [θ]
      exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) hθ_nn h8
    have hterm : ∀ T' ∈ S2a,
        w T' ≤ α ^ d * ((1 : ℝ) / 8) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
      intro T' hT'
      have hf := Finset.mem_filter.mp hT'
      have hbase := hw_base T' hf.1
      have h2j_le : (2 : ℝ) ^ T'.card ≤ α ^ d := by
        calc (2 : ℝ) ^ T'.card = (α ^ 8) ^ T'.card := by rw [hα8]
          _ = α ^ (8 * T'.card) := by rw [← pow_mul]
          _ ≤ α ^ d := pow_le_pow_right₀ hα1 hf.2
      have h1_le : (1 : ℝ) ≤ α ^ d * ((1 : ℝ) / 2) ^ T'.card := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ T'.card := by positivity
        have := div_le_div_of_nonneg_right h2j_le hpos.le
        rw [div_self hpos.ne', div_eq_mul_inv, ← inv_pow] at this
        rwa [← one_div] at this
      have hprod : ((1 : ℝ) / 4) ^ T'.card ≤ α ^ d * ((1 : ℝ) / 8) ^ T'.card := by
        calc ((1 : ℝ) / 4) ^ T'.card = 1 * ((1 : ℝ) / 4) ^ T'.card := (one_mul _).symm
          _ ≤ (α ^ d * ((1 : ℝ) / 2) ^ T'.card) * ((1 : ℝ) / 4) ^ T'.card := by gcongr
          _ = α ^ d * (((1 : ℝ) / 2) * ((1 : ℝ) / 4)) ^ T'.card := by rw [mul_pow]; ring
          _ = α ^ d * ((1 : ℝ) / 8) ^ T'.card := by norm_num
      calc w T' ≤ (1 / 2) * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := hbase
        _ ≤ ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
            have : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by positivity
            linarith
        _ ≤ (α ^ d * ((1 : ℝ) / 8) ^ T'.card) * ((3 : ℝ) / 4) ^ (d - T'.card) := by gcongr
    calc ∑ T' ∈ S2a, w T'
        ≤ ∑ T' ∈ S2a, α ^ d * ((1 : ℝ) / 8) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ T' ∈ Ω, α ^ d * ((1 : ℝ) / 8) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = α ^ d * ∑ T' ∈ Ω, ((1 : ℝ) / 8) ^ T'.card * ((3 : ℝ) / 4) ^ ((Finset.range d).card - T'.card) := by
          rw [Finset.mul_sum, Finset.card_range]
          refine Finset.sum_congr rfl (fun T' _ ↦ by ring)
      _ = α ^ d * ((1 : ℝ) / 8 + (3 : ℝ) / 4) ^ d := by
          rw [sum_powerset_pow_mul_pow, Finset.card_range]
      _ = (α * ((7 : ℝ) / 8)) ^ d := by rw [← mul_pow]; norm_num
      _ ≤ θ ^ d := pow_le_pow_left₀ (by positivity) hα_bound d
  -- Bound S2b
  have hS2b : ∑ T' ∈ S2b, w T' ≤ θ ^ d := by
    set β : ℝ := ((3 : ℝ) / 2) ^ ((1 : ℝ) / 8)
    have hβ_pos : 0 < β := by positivity
    have hβ8 : β ^ 8 = (3 : ℝ) / 2 := by
      dsimp only [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hβ1 : 1 ≤ β := by
      have : (1 : ℝ) ^ 8 ≤ β ^ 8 := by rw [hβ8]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) hβ_pos.le this
    set γ : ℝ := (β ^ 3)⁻¹
    have hγ_pos : 0 < γ := by positivity
    have hγ8 : γ ^ 8 = (8 : ℝ) / 27 := by
      dsimp only [γ]
      rw [inv_pow, ← pow_mul, mul_comm 3 8, pow_mul, hβ8]; norm_num
    have hγ_bound : γ * ((9 : ℝ) / 8) ≤ θ := by
      have h8 : (γ * ((9 : ℝ) / 8)) ^ 8 ≤ θ ^ 8 := by
        rw [mul_pow, hγ8]; norm_num [θ]
      exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) hθ_nn h8
    have hterm : ∀ T' ∈ S2b,
        w T' ≤ γ ^ d * ((3 : ℝ) / 8) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
      intro T' hT'
      have hf := Finset.mem_filter.mp hT'
      have hbase := hw_base T' hf.1
      have hβ_le : (β ^ 3) ^ d ≤ ((3 : ℝ) / 2) ^ T'.card := by
        calc (β ^ 3) ^ d = β ^ (3 * d) := by rw [← pow_mul]
          _ ≤ β ^ (8 * T'.card) := pow_le_pow_right₀ hβ1 hf.2
          _ = (β ^ 8) ^ T'.card := by rw [pow_mul]
          _ = ((3 : ℝ) / 2) ^ T'.card := by rw [hβ8]
      have h1_le : (1 : ℝ) ≤ γ ^ d * ((3 : ℝ) / 2) ^ T'.card := by
        have hpos : (0 : ℝ) < (β ^ 3) ^ d := by positivity
        have := div_le_div_of_nonneg_right hβ_le hpos.le
        rw [div_self hpos.ne', div_eq_mul_inv, mul_comm, ← inv_pow] at this
        exact this
      have hprod : ((1 : ℝ) / 4) ^ T'.card ≤ γ ^ d * ((3 : ℝ) / 8) ^ T'.card := by
        calc ((1 : ℝ) / 4) ^ T'.card = 1 * ((1 : ℝ) / 4) ^ T'.card := (one_mul _).symm
          _ ≤ (γ ^ d * ((3 : ℝ) / 2) ^ T'.card) * ((1 : ℝ) / 4) ^ T'.card := by gcongr
          _ = γ ^ d * (((3 : ℝ) / 2) * ((1 : ℝ) / 4)) ^ T'.card := by rw [mul_pow]; ring
          _ = γ ^ d * ((3 : ℝ) / 8) ^ T'.card := by norm_num
      calc w T' ≤ (1 / 2) * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := hbase
        _ ≤ ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
            have : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by positivity
            linarith
        _ ≤ (γ ^ d * ((3 : ℝ) / 8) ^ T'.card) * ((3 : ℝ) / 4) ^ (d - T'.card) := by gcongr
    calc ∑ T' ∈ S2b, w T'
        ≤ ∑ T' ∈ S2b, γ ^ d * ((3 : ℝ) / 8) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ T' ∈ Ω, γ ^ d * ((3 : ℝ) / 8) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = γ ^ d * ∑ T' ∈ Ω, ((3 : ℝ) / 8) ^ T'.card * ((3 : ℝ) / 4) ^ ((Finset.range d).card - T'.card) := by
          rw [Finset.mul_sum, Finset.card_range]
          refine Finset.sum_congr rfl (fun T' _ ↦ by ring)
      _ = γ ^ d * ((3 : ℝ) / 8 + (3 : ℝ) / 4) ^ d := by
          rw [sum_powerset_pow_mul_pow, Finset.card_range]
      _ = (γ * ((9 : ℝ) / 8)) ^ d := by rw [← mul_pow]; norm_num
      _ ≤ θ ^ d := pow_le_pow_left₀ (by positivity) hγ_bound d
  -- Bound S3
  have hS3 : ∑ T' ∈ S3, w T' ≤ θ ^ d := by
    have h23_le : ((2 : ℝ) / 3) ≤ θ ^ 20 := by
      have hbern := bernoulli_sub (x := (1 : ℝ) / 1000) (by norm_num) (by norm_num) 20
      have hθeq : (1 : ℝ) - 1 / 1000 = θ := by norm_num [θ]
      rw [hθeq] at hbern
      norm_num at hbern
      linarith
    have hterm : ∀ T' ∈ S3,
        w T' ≤ θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
      intro T' hT'
      have hf := Finset.mem_filter.mp hT'
      have hsub := Finset.mem_powerset.mp hf.1
      have hbase := near_half_baseline_bound hr hd hdm hsub
      have hPge := (near_half_PQ_baseline hsub).1
      have hj_le_d : T'.card ≤ d := by
        have := Finset.card_le_card hsub; rwa [Finset.card_range] at this
      have hq_ge_j : T'.card ≤ (Qof T').card := by omega
      set q_ex := (Qof T').card - T'.card
      have hq_ex : d ≤ 20 * q_ex := by omega
      have hq_pow : ((2 : ℝ) / 3) ^ q_ex ≤ θ ^ d := by
        calc ((2 : ℝ) / 3) ^ q_ex ≤ (θ ^ 20) ^ q_ex := pow_le_pow_left₀ (by norm_num) h23_le q_ex
          _ = θ ^ (20 * q_ex) := by rw [← pow_mul]
          _ ≤ θ ^ d := pow_le_pow_of_le_one hθ_nn hθ_le1 hq_ex
      have hPpow : ((1 : ℝ) / 2) ^ (Pof T').card ≤ ((1 : ℝ) / 2) ^ (T'.card + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hPge
      have hQsplit : ((2 : ℝ) / 3) ^ (Qof T').card =
          ((2 : ℝ) / 3) ^ T'.card * ((2 : ℝ) / 3) ^ q_ex := by
        rw [← pow_add, show T'.card + q_ex = (Qof T').card by omega]
      have hsplit_d : ((3 : ℝ) / 4) ^ d =
          ((3 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
        rw [← pow_add, Nat.add_sub_of_le hj_le_d]
      calc w T' ≤ ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ (Pof T').card * ((2 : ℝ) / 3) ^ (Qof T').card := hbase
        _ ≤ ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ (T'.card + 1) *
            (((2 : ℝ) / 3) ^ T'.card * θ ^ d) := by
            rw [hQsplit]; gcongr
        _ = (1 / 2) * θ ^ d * (((3 : ℝ) / 4) * ((1 : ℝ) / 2) * ((2 : ℝ) / 3)) ^ T'.card *
            ((3 : ℝ) / 4) ^ (d - T'.card) := by
            rw [hsplit_d, pow_succ, mul_pow, mul_pow]; ring
        _ = (1 / 2) * (θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card)) := by
            norm_num; ring
        _ ≤ θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
            have : (0 : ℝ) ≤ θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
              positivity
            linarith
    calc ∑ T' ∈ S3, w T'
        ≤ ∑ T' ∈ S3, θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ T' ∈ Ω, θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = θ ^ d * ∑ T' ∈ Ω, ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ ((Finset.range d).card - T'.card) := by
          rw [Finset.mul_sum, Finset.card_range]
          refine Finset.sum_congr rfl (fun T' _ ↦ by ring)
      _ = θ ^ d * ((1 : ℝ) / 4 + (3 : ℝ) / 4) ^ d := by
          rw [sum_powerset_pow_mul_pow, Finset.card_range]
      _ = θ ^ d := by norm_num
  -- Bound S4
  have hS4 : ∑ T' ∈ S4, w T' ≤ θ ^ d := by
    have h89_le : ((8 : ℝ) / 9) ≤ θ ^ 40 := by
      have hbern := bernoulli_sub (x := (1 : ℝ) / 1000) (by norm_num) (by norm_num) 40
      have hθeq : (1 : ℝ) - 1 / 1000 = θ := by norm_num [θ]
      rw [hθeq] at hbern
      norm_num at hbern
      linarith
    have hterm : ∀ T' ∈ S4,
        w T' ≤ θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
      intro T' hT'
      have hf := Finset.mem_filter.mp hT'
      have hsub := Finset.mem_powerset.mp hf.1
      rcases hf.2 with ⟨hj_lo, hj_hi, ⟨t0, ht0, ht0_ge⟩, hQ_lt⟩
      have hne : T'.Nonempty := ⟨t0, ht0⟩
      set tstar := T'.max' hne
      have htstar_mem : tstar ∈ T' := Finset.max'_mem T' hne
      have htstar_ge : d ≤ 2 * tstar := by
        have := Finset.le_max' T' t0 ht0; omega
      have htstar_lt : tstar < d := Finset.mem_range.mp (hsub htstar_mem)
      set U_good := (Finset.Icc 1 tstar).filter (fun u ↦ tstar - u ∉ Qof T')
      have hU_good_card : tstar ≤ U_good.card + (Qof T').card := by
        have hbij : U_good.card = ((Finset.range tstar) \ Qof T').card := by
          refine Finset.card_bij (fun u _ ↦ tstar - u)
            (fun u hu ↦ by
              have huf := Finset.mem_filter.mp hu
              have hui := Finset.mem_Icc.mp huf.1
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), huf.2⟩)
            (fun u₁ hu₁ u₂ hu₂ heq ↦ by
              have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁).1
              have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₂).1; omega)
            (fun v hv ↦ by
              have hvs := Finset.mem_sdiff.mp hv
              have hvlt := Finset.mem_range.mp hvs.1
              exact ⟨tstar - v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                by rw [Nat.sub_sub_self (by omega)]; exact hvs.2⟩, Nat.sub_sub_self (by omega)⟩)
        rw [hbij]
        have hsd : ((Finset.range tstar) \ Qof T').card +
            (Finset.range tstar ∩ Qof T').card = tstar := by
          rw [Finset.card_sdiff_add_card_inter, Finset.card_range]
        have hinter : (Finset.range tstar ∩ Qof T').card ≤ (Qof T').card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      rcases greedy_step_matching (Δ := d - tstar) (by omega) U_good.card U_good le_rfl with
        ⟨M, hM_sub, hM_card, hM_free⟩
      have h40M : d ≤ 40 * M.card := by omega
      have h89_pow : ((8 : ℝ) / 9) ^ M.card ≤ θ ^ d := by
        calc ((8 : ℝ) / 9) ^ M.card ≤ (θ ^ 40) ^ M.card :=
              pow_le_pow_left₀ (by norm_num) h89_le M.card
          _ = θ ^ (40 * M.card) := by rw [← pow_mul]
          _ ≤ θ ^ d := pow_le_pow_of_le_one hθ_nn hθ_le1 h40M
      have hc4 := near_half_case4_bound hr hd hdm hsub htstar_mem hM_sub hM_free
      have hpq := (near_half_PQ_baseline hsub).2
      calc w T' ≤ ((8 : ℝ) / 9) ^ M.card * ((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ (Pof T').card *
              ((2 : ℝ) / 3) ^ (Qof T').card := hc4
        _ = ((8 : ℝ) / 9) ^ M.card *
              (((3 : ℝ) / 4) ^ d * ((1 : ℝ) / 2) ^ (Pof T').card * ((2 : ℝ) / 3) ^ (Qof T').card) := by
            ring
        _ ≤ θ ^ d * ((1 / 2) * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card)) :=
            mul_le_mul h89_pow hpq (by positivity) (by positivity)
        _ ≤ θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
            have : (0 : ℝ) ≤ θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) := by
              positivity
            linarith
    calc ∑ T' ∈ S4, w T'
        ≤ ∑ T' ∈ S4, θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ T' ∈ Ω, θ ^ d * ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ (d - T'.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = θ ^ d * ∑ T' ∈ Ω, ((1 : ℝ) / 4) ^ T'.card * ((3 : ℝ) / 4) ^ ((Finset.range d).card - T'.card) := by
          rw [Finset.mul_sum, Finset.card_range]
          refine Finset.sum_congr rfl (fun T' _ ↦ by ring)
      _ = θ ^ d * ((1 : ℝ) / 4 + (3 : ℝ) / 4) ^ d := by
          rw [sum_powerset_pow_mul_pow, Finset.card_range]
      _ = θ ^ d := by norm_num
  linarith

private lemma three_fourths_pow_le_two_rpow (k : ℕ) :
    ((3 : ℝ) / 4) ^ k ≤ (2 : ℝ) ^ (-(2 : ℝ) / 5 * (k : ℝ)) := by
  have hbase : (3 : ℝ) / 4 ≤ (2 : ℝ) ^ (-(2 : ℝ) / 5) := by
    have h5 : ((3 : ℝ) / 4) ^ (5 : ℕ) ≤ ((2 : ℝ) ^ (-(2 : ℝ) / 5)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) h5
  calc ((3 : ℝ) / 4) ^ k ≤ ((2 : ℝ) ^ (-(2 : ℝ) / 5)) ^ k :=
        pow_le_pow_left₀ (by norm_num) hbase k
    _ = (2 : ℝ) ^ (-(2 : ℝ) / 5 * (k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

private lemma mul_two_rpow_neg_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ (-c * (n : ℝ))) atTop (nhds 0) := by
  set a : ℝ := c * Real.log 2
  have ha : 0 < a := mul_pos hc (Real.log_pos (by norm_num))
  have htop : Tendsto (fun n : ℕ ↦ (4 / a ^ 2) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall (fun n ↦ by positivity)) ?_ htop
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set x : ℝ := a * (n : ℝ)
  have hx_pos : 0 < x := mul_pos ha hn_pos
  have hexp_ge : x ^ 2 / 4 ≤ Real.exp x := by
    have h1 : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp (x / 2)
    have h2 : (x / 2 + 1) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := by
      have hnn : 0 ≤ x / 2 + 1 := by positivity
      exact pow_le_pow_left₀ hnn h1 2
    have h3 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add, add_halves]
    nlinarith
  have hrpow_eq : (2 : ℝ) ^ (-c * (n : ℝ)) = (Real.exp x)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    congr 1; dsimp only [x, a]; ring
  rw [hrpow_eq]
  have hinv : (Real.exp x)⁻¹ ≤ 4 / x ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < x ^ 2)]
    rw [inv_mul_le_iff₀ (Real.exp_pos x)]
    linarith
  calc (n : ℝ) * (Real.exp x)⁻¹ ≤ (n : ℝ) * (4 / x ^ 2) :=
        mul_le_mul_of_nonneg_left hinv hn_pos.le
    _ = (4 / a ^ 2) / (n : ℝ) := by
        dsimp only [x]; field_simp [ha.ne', hn_pos.ne']

private lemma geom_sum_Ioc_le (K D : ℕ) :
    ∑ d ∈ Finset.Ioc K D, ((999 : ℝ) / 1000) ^ d ≤ 1000 * ((999 : ℝ) / 1000) ^ K := by
  set q : ℝ := (999 : ℝ) / 1000
  suffices h : ∑ d ∈ Finset.Ioc K D, q ^ d + 1000 * q ^ (max K D) ≤ 1000 * q ^ K by
    have hnn : 0 ≤ 1000 * q ^ (max K D) := by positivity
    linarith
  induction D with
  | zero =>
    have h1 : Finset.Ioc K 0 = ∅ := by ext x; simp
    rw [h1, Finset.sum_empty, Nat.max_zero]; linarith
  | succ D ih =>
    by_cases hKD : K ≤ D
    · have hins : Finset.Ioc K (D + 1) = insert (D + 1) (Finset.Ioc K D) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : D + 1 ∉ Finset.Ioc K D := by simp
      rw [hins, Finset.sum_insert hnot]
      have hm1 : max K (D + 1) = D + 1 := Nat.max_eq_right (by omega)
      have hm2 : max K D = D := Nat.max_eq_right hKD
      rw [hm1]; rw [hm2] at ih
      have hstep : q ^ (D + 1) + 1000 * q ^ (D + 1) ≤ 1000 * q ^ D := by
        have hnn : 0 ≤ q ^ D := by positivity
        have hq_val : q = 999 / 1000 := rfl
        rw [pow_succ, hq_val]
        linarith
      linarith
    · have h1 : Finset.Ioc K (D + 1) = ∅ := by ext x; simp; omega
      have hm : max K (D + 1) = K := Nat.max_eq_left (by omega)
      rw [h1, Finset.sum_empty, hm]; linarith

open scoped Classical in
private noncomputable def badSmallFamily (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter
    (fun A ↦ IsSumFree (A : Set ℕ) ∧ (∃ x ∈ A, Even x) ∧ ∃ a ∈ A, 20 * a ≤ 9 * n)

private lemma badSmallFamily_container_bound {n : ℕ} (hn : 20000 ≤ n) {C C' : Finset ℕ}
    (hCsub : C ⊆ Finset.Icc 1 n) (hC'sub : C' ⊆ C) (hC'sf : IsSumFree (C' : Set ℕ))
    (hdiff : ((C \ C').card : ℝ) ≤ ((1 : ℝ) / 2000) * (n : ℝ)) :
    (((badSmallFamily n).filter (· ⊆ C)).card : ℝ) ≤
      4 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  set FC := (badSmallFamily n).filter (· ⊆ C)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hC_card_le_n : C.card ≤ n := by
    have := Finset.card_le_card hCsub; rw [Nat.card_Icc] at this; omega
  have h2pow_cast : ∀ k : ℕ, ((2 : ℝ) ^ k : ℝ) = (2 : ℝ) ^ (k : ℝ) := fun k ↦
    (Real.rpow_natCast 2 k).symm
  by_cases hsmall : 1000 * C'.card < 499 * n
  · have hCcard_eq : (C \ C').card + C'.card = C.card := Finset.card_sdiff_add_card_eq_card hC'sub
    have hC'_R : (C'.card : ℝ) ≤ ((499 : ℝ) / 1000) * (n : ℝ) := by
      have : (1000 : ℝ) * (C'.card : ℝ) ≤ 499 * (n : ℝ) := by exact_mod_cast hsmall.le
      linarith
    have hC_R : (C.card : ℝ) ≤ ((1 : ℝ) / 2 - (1 : ℝ) / 2000) * (n : ℝ) := by
      have hsum : ((C \ C').card : ℝ) + (C'.card : ℝ) = (C.card : ℝ) := by exact_mod_cast hCcard_eq
      linarith
    have hFC_sub : FC ⊆ C.powerset := fun A hA ↦ Finset.mem_powerset.mpr (Finset.mem_filter.mp hA).2
    have hFC_card : (FC.card : ℝ) ≤ (2 : ℝ) ^ (C.card : ℝ) := by
      rw [← h2pow_cast]
      have h1 := Finset.card_le_card hFC_sub
      rw [Finset.card_powerset] at h1
      exact_mod_cast h1
    have h2_le : (2 : ℝ) ^ (C.card : ℝ) ≤
        (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hnn : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    calc (FC.card : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
          hFC_card.trans h2_le
      _ ≤ 4 * (n : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by
          nlinarith
      _ = 4 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring
  · push Not at hsmall
    rcases weak_sumfree_stability hn (hC'sub.trans hCsub) hC'sf hsmall with hEv | hLo
    · -- Subcase IIa: few evens in C'
      set CE := C.filter Even
      have hCE_sub : CE ⊆ C'.filter Even ∪ (C \ C') := by
        intro x hx
        have hxf := Finset.mem_filter.mp hx
        by_cases hx' : x ∈ C'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx', hxf.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxf.1, hx'⟩)
      have hCE_card_R : (CE.card : ℝ) ≤ ((7 : ℝ) / 2000) * (n : ℝ) := by
        have h1 : CE.card ≤ (C'.filter Even).card + (C \ C').card :=
          (Finset.card_le_card hCE_sub).trans (Finset.card_union_le _ _)
        have h1R : (CE.card : ℝ) ≤ ((C'.filter Even).card : ℝ) + ((C \ C').card : ℝ) := by
          exact_mod_cast h1
        have h2R : (1000 : ℝ) * ((C'.filter Even).card : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hEv
        linarith
      have hFC_cov : FC.card ≤ ∑ e ∈ CE, (FC.filter (fun A ↦ e ∈ A)).card := by
        have hsub : FC ⊆ CE.biUnion (fun e ↦ FC.filter (fun A ↦ e ∈ A)) := by
          intro A hA
          have hAf := Finset.mem_filter.mp hA
          have hAb := Finset.mem_filter.mp hAf.1
          rcases hAb.2.2.1 with ⟨e, heA, heEv⟩
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨hAf.2 heA, heEv⟩,
            Finset.mem_filter.mpr ⟨hA, heA⟩⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hterm : ∀ e ∈ CE, ((FC.filter (fun A ↦ e ∈ A)).card : ℝ) ≤
          4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
        intro e he
        have hef := Finset.mem_filter.mp he
        rcases even_element_kills_odd_pairs (by omega) (hCsub hef.1) hef.2 with
          ⟨ℬ, hℬ_prop, hℬ_disj, hℬ_card⟩
        set G := (allOdd n).powerset.filter (fun S ↦ ∀ B ∈ ℬ, ¬ (B ⊆ S))
        have hinj : (FC.filter (fun A ↦ e ∈ A)).card ≤ CE.powerset.card * G.card := by
          rw [← Finset.card_product]
          refine Finset.card_le_card_of_injOn (fun A ↦ (A ∩ CE, A ∩ allOdd n))
            (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
          · have hAf := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
            have hAC := (Finset.mem_filter.mp hAf.1).2
            have hAsf := (Finset.mem_filter.mp (Finset.mem_filter.mp hAf.1).1).2.1
            refine Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
               Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
                 fun B hB hsub ↦ (hℬ_prop B hB).2.2 A hAsf hAf.2
                   (hsub.trans Finset.inter_subset_left)⟩⟩)
          · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hA₁)).1).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hA₂)).1).2
            have hf1 : A₁ ∩ CE = A₂ ∩ CE := congrArg Prod.fst heq
            have hf2 : A₁ ∩ allOdd n = A₂ ∩ allOdd n := congrArg Prod.snd heq
            have hpart : ∀ A : Finset ℕ, A ⊆ C → (A ∩ CE) ∪ (A ∩ allOdd n) = A := fun A hAC ↦ by
              ext x
              simp only [Finset.mem_union, Finset.mem_inter, CE, allOdd, Finset.mem_filter]
              constructor
              · rintro (⟨hxA, _⟩ | ⟨hxA, _⟩) <;> exact hxA
              · intro hxA
                by_cases hxe : Even x
                · exact Or.inl ⟨hxA, hAC hxA, hxe⟩
                · exact Or.inr ⟨hxA, hCsub (hAC hxA), Nat.not_even_iff_odd.mp hxe⟩
            rw [← hpart A₁ h1, ← hpart A₂ h2, hf1, hf2]
        have hG_le : (G.card : ℝ) ≤ ((3 : ℝ) / 4) ^ ℬ.card * (2 : ℝ) ^ (allOdd n).card :=
          card_avoid_pairs_le (allOdd n) ℬ (fun B hB ↦ ⟨(hℬ_prop B hB).1, (hℬ_prop B hB).2.1⟩)
            hℬ_disj
        have h34 : ((3 : ℝ) / 4) ^ ℬ.card ≤
            (2 : ℝ) ^ ((1 : ℝ) / 5) * (2 : ℝ) ^ (-(1 : ℝ) / 20 * (n : ℝ)) := by
          have h1 := three_fourths_pow_le_two_rpow ℬ.card
          have hB_R : (n : ℝ) ≤ 8 * (ℬ.card : ℝ) + 4 := by exact_mod_cast hℬ_card
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have h2_15 : (2 : ℝ) ^ ((1 : ℝ) / 5) ≤ 2 := by
          calc (2 : ℝ) ^ ((1 : ℝ) / 5) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hodd_le : (2 : ℝ) ^ (allOdd n).card ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [h2pow_cast, allOdd_card]
          have hdiv : (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
            have : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
            have : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
            linarith
          calc (2 : ℝ) ^ (((n + 1) / 2 : ℕ) : ℝ)
              ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
            _ = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
            _ = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by rw [Real.rpow_one, mul_comm]
        have hCE_pow : (CE.powerset.card : ℝ) ≤ (2 : ℝ) ^ (((7 : ℝ) / 2000) * (n : ℝ)) := by
          rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, h2pow_cast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hCE_card_R
        have hinjR : ((FC.filter (fun A ↦ e ∈ A)).card : ℝ) ≤
            (CE.powerset.card : ℝ) * (G.card : ℝ) := by exact_mod_cast hinj
        have hexp_cmp : (2 : ℝ) ^ (((7 : ℝ) / 2000) * (n : ℝ)) *
            (2 : ℝ) ^ (-(1 : ℝ) / 20 * (n : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        calc ((FC.filter (fun A ↦ e ∈ A)).card : ℝ)
            ≤ (CE.powerset.card : ℝ) * (G.card : ℝ) := hinjR
          _ ≤ (2 : ℝ) ^ (((7 : ℝ) / 2000) * (n : ℝ)) *
              (((3 : ℝ) / 4) ^ ℬ.card * (2 : ℝ) ^ (allOdd n).card) :=
              mul_le_mul hCE_pow hG_le (by positivity) (by positivity)
          _ ≤ (2 : ℝ) ^ (((7 : ℝ) / 2000) * (n : ℝ)) *
              ((2 * (2 : ℝ) ^ (-(1 : ℝ) / 20 * (n : ℝ))) * (2 * (2 : ℝ) ^ ((n : ℝ) / 2))) := by
              have h34' : ((3 : ℝ) / 4) ^ ℬ.card ≤ 2 * (2 : ℝ) ^ (-(1 : ℝ) / 20 * (n : ℝ)) :=
                h34.trans (mul_le_mul_of_nonneg_right h2_15 (by positivity))
              gcongr
          _ = 4 * ((2 : ℝ) ^ (((7 : ℝ) / 2000) * (n : ℝ)) *
              (2 : ℝ) ^ (-(1 : ℝ) / 20 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring
          _ ≤ 4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
              gcongr
      have hCE_le_n : (CE.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_filter_le C Even).trans hC_card_le_n
      calc (FC.card : ℝ)
          ≤ ∑ e ∈ CE, ((FC.filter (fun A ↦ e ∈ A)).card : ℝ) := by exact_mod_cast hFC_cov
        _ ≤ ∑ _e ∈ CE, (4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2)) :=
            Finset.sum_le_sum hterm
        _ = (CE.card : ℝ) * (4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by
            simp
        _ ≤ (n : ℝ) * (4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hCE_le_n (by positivity)
        _ = 4 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring
    · -- Subcase IIb: few small elements in C'
      set CL := C.filter (· ≤ n / 2)
      set U := Finset.Ioc (n / 2) n
      have hCL_sub : CL ⊆ C'.filter (· ≤ n / 2) ∪ (C \ C') := by
        intro x hx
        have hxf := Finset.mem_filter.mp hx
        by_cases hx' : x ∈ C'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx', hxf.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxf.1, hx'⟩)
      have hCL_card_R : (CL.card : ℝ) ≤ ((23 : ℝ) / 2000) * (n : ℝ) := by
        have h1 : CL.card ≤ (C'.filter (· ≤ n / 2)).card + (C \ C').card :=
          (Finset.card_le_card hCL_sub).trans (Finset.card_union_le _ _)
        have h1R : (CL.card : ℝ) ≤ ((C'.filter (· ≤ n / 2)).card : ℝ) + ((C \ C').card : ℝ) := by
          exact_mod_cast h1
        have h2R : (1000 : ℝ) * ((C'.filter (· ≤ n / 2)).card : ℝ) ≤ 11 * (n : ℝ) := by
          exact_mod_cast hLo
        linarith
      set CLs := CL.filter (fun a ↦ 20 * a ≤ 9 * n)
      have hFC_cov : FC.card ≤ ∑ a ∈ CLs, (FC.filter (fun A ↦ a ∈ A)).card := by
        have hsub : FC ⊆ CLs.biUnion (fun a ↦ FC.filter (fun A ↦ a ∈ A)) := by
          intro A hA
          have hAf := Finset.mem_filter.mp hA
          have hAb := Finset.mem_filter.mp hAf.1
          rcases hAb.2.2.2 with ⟨a, haA, ha20⟩
          have haC : a ∈ C := hAf.2 haA
          exact Finset.mem_biUnion.mpr ⟨a,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haC, by omega⟩, ha20⟩,
            Finset.mem_filter.mpr ⟨hA, haA⟩⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hterm : ∀ a ∈ CLs, ((FC.filter (fun A ↦ a ∈ A)).card : ℝ) ≤
          4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
        intro a ha
        have haf := Finset.mem_filter.mp ha
        have haC : a ∈ C := (Finset.mem_filter.mp haf.1).1
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hCsub haC)).1
        rcases small_min_kills_upper_pairs (by omega) ha1 haf.2 with
          ⟨ℬ, hℬ_prop, hℬ_disj, hℬ_card⟩
        set G := U.powerset.filter (fun S ↦ ∀ B ∈ ℬ, ¬ (B ⊆ S))
        have hinj : (FC.filter (fun A ↦ a ∈ A)).card ≤ CL.powerset.card * G.card := by
          rw [← Finset.card_product]
          refine Finset.card_le_card_of_injOn (fun A ↦ (A ∩ CL, A ∩ U))
            (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
          · have hAf := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
            have hAsf := (Finset.mem_filter.mp (Finset.mem_filter.mp hAf.1).1).2.1
            refine Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
               Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
                 fun B hB hsub ↦ (hℬ_prop B hB).2.2 A hAsf hAf.2
                   (hsub.trans Finset.inter_subset_left)⟩⟩)
          · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hA₁)).1).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hA₂)).1).2
            have hf1 : A₁ ∩ CL = A₂ ∩ CL := congrArg Prod.fst heq
            have hf2 : A₁ ∩ U = A₂ ∩ U := congrArg Prod.snd heq
            have hpart : ∀ A : Finset ℕ, A ⊆ C → (A ∩ CL) ∪ (A ∩ U) = A := fun A hAC ↦ by
              ext x
              simp only [Finset.mem_union, Finset.mem_inter, CL, U, Finset.mem_filter,
                Finset.mem_Ioc]
              constructor
              · rintro (⟨hxA, _⟩ | ⟨hxA, _⟩) <;> exact hxA
              · intro hxA
                have hxI := Finset.mem_Icc.mp (hCsub (hAC hxA))
                by_cases hxm : x ≤ n / 2
                · exact Or.inl ⟨hxA, hAC hxA, hxm⟩
                · exact Or.inr ⟨hxA, by omega, hxI.2⟩
            rw [← hpart A₁ h1, ← hpart A₂ h2, hf1, hf2]
        have hG_le : (G.card : ℝ) ≤ ((3 : ℝ) / 4) ^ ℬ.card * (2 : ℝ) ^ U.card :=
          card_avoid_pairs_le U ℬ (fun B hB ↦ ⟨(hℬ_prop B hB).1, (hℬ_prop B hB).2.1⟩) hℬ_disj
        have h34 : ((3 : ℝ) / 4) ^ ℬ.card ≤ (2 : ℝ) ^ (-(1 : ℝ) / 50 * (n : ℝ)) := by
          have h1 := three_fourths_pow_le_two_rpow ℬ.card
          have hB_R : (n : ℝ) ≤ 20 * (ℬ.card : ℝ) := by exact_mod_cast hℬ_card
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have hU_le : (2 : ℝ) ^ U.card ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [h2pow_cast, show U.card = n - n / 2 by rw [Nat.card_Ioc]]
          have hdiv : ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
            have : 2 * (n - n / 2) ≤ n + 1 := by omega
            have : (2 : ℝ) * ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
            linarith
          calc (2 : ℝ) ^ ((n - n / 2 : ℕ) : ℝ)
              ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
            _ = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
            _ = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by rw [Real.rpow_one, mul_comm]
        have hCL_pow : (CL.powerset.card : ℝ) ≤ (2 : ℝ) ^ (((23 : ℝ) / 2000) * (n : ℝ)) := by
          rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, h2pow_cast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hCL_card_R
        have hinjR : ((FC.filter (fun A ↦ a ∈ A)).card : ℝ) ≤
            (CL.powerset.card : ℝ) * (G.card : ℝ) := by exact_mod_cast hinj
        have hexp_cmp : (2 : ℝ) ^ (((23 : ℝ) / 2000) * (n : ℝ)) *
            (2 : ℝ) ^ (-(1 : ℝ) / 50 * (n : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        calc ((FC.filter (fun A ↦ a ∈ A)).card : ℝ)
            ≤ (CL.powerset.card : ℝ) * (G.card : ℝ) := hinjR
          _ ≤ (2 : ℝ) ^ (((23 : ℝ) / 2000) * (n : ℝ)) *
              (((3 : ℝ) / 4) ^ ℬ.card * (2 : ℝ) ^ U.card) :=
              mul_le_mul hCL_pow hG_le (by positivity) (by positivity)
          _ ≤ (2 : ℝ) ^ (((23 : ℝ) / 2000) * (n : ℝ)) *
              ((2 : ℝ) ^ (-(1 : ℝ) / 50 * (n : ℝ)) * (2 * (2 : ℝ) ^ ((n : ℝ) / 2))) := by
              gcongr
          _ = 2 * ((2 : ℝ) ^ (((23 : ℝ) / 2000) * (n : ℝ)) *
              (2 : ℝ) ^ (-(1 : ℝ) / 50 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring
          _ ≤ 2 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
              gcongr
          _ ≤ 4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
              have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
                positivity
              linarith
      have hCLs_le_n : (CLs.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans
          hC_card_le_n
      calc (FC.card : ℝ)
          ≤ ∑ a ∈ CLs, ((FC.filter (fun A ↦ a ∈ A)).card : ℝ) := by exact_mod_cast hFC_cov
        _ ≤ ∑ _a ∈ CLs, (4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2)) :=
            Finset.sum_le_sum hterm
        _ = (CLs.card : ℝ) * (4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by
            simp
        _ ≤ (n : ℝ) * (4 * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hCLs_le_n (by positivity)
        _ = 4 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring

private lemma badSmallFamily_o_bound :
    Tendsto (fun n : ℕ ↦ ((badSmallFamily n).card : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2))
      atTop (nhds 0) := by
  classical
  rcases schur_removal (η := (1 : ℝ) / 2000) (by norm_num) with ⟨δ, hδ, hrem⟩
  rcases schur_containers hδ (γ := (1 : ℝ) / 5000) (by norm_num) with ⟨N₁, hcont⟩
  have htop : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) / 10000 * (n : ℝ))))
      atTop (nhds 0) := by
    have h0 := (mul_two_rpow_neg_tendsto_zero (c := (3 : ℝ) / 10000) (by norm_num)).const_mul 4
    rw [mul_zero] at h0
    refine h0.congr (fun n ↦ ?_)
    congr 2; ring
  refine squeeze_zero' (Eventually.of_forall (fun n ↦ by positivity)) ?_ htop
  filter_upwards [eventually_ge_atTop (max N₁ 20000)] with n hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 20000 ≤ n := le_trans (le_max_right _ _) hn
  rcases hcont n hn1 with ⟨𝒞, h𝒞_card, h𝒞_prop, h𝒞_cov⟩
  have hcov_card : (badSmallFamily n).card ≤ ∑ C ∈ 𝒞, ((badSmallFamily n).filter (· ⊆ C)).card := by
    have hsub : badSmallFamily n ⊆ 𝒞.biUnion (fun C ↦ (badSmallFamily n).filter (· ⊆ C)) := by
      intro A hA
      have hAf := Finset.mem_filter.mp hA
      rcases h𝒞_cov A (Finset.mem_powerset.mp hAf.1) hAf.2.1 with ⟨C, hC, hAC⟩
      exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_filter.mpr ⟨hA, hAC⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_le : ((badSmallFamily n).card : ℝ) ≤
      (𝒞.card : ℝ) * (4 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) *
        (2 : ℝ) ^ ((n : ℝ) / 2)) := by
    calc ((badSmallFamily n).card : ℝ)
        ≤ ∑ C ∈ 𝒞, (((badSmallFamily n).filter (· ⊆ C)).card : ℝ) := by exact_mod_cast hcov_card
      _ ≤ ∑ _C ∈ 𝒞, (4 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) *
            (2 : ℝ) ^ ((n : ℝ) / 2)) := by
          refine Finset.sum_le_sum (fun C hC ↦ ?_)
          rcases hrem n (by omega) C (h𝒞_prop C hC).1 (h𝒞_prop C hC).2 with
            ⟨C', hC'sub, hC'sf, hdiff⟩
          exact badSmallFamily_container_bound hn2 (h𝒞_prop C hC).1 hC'sub hC'sf hdiff
      _ = (𝒞.card : ℝ) * (4 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) *
            (2 : ℝ) ^ ((n : ℝ) / 2)) := by simp
  have hcomb : ((badSmallFamily n).card : ℝ) ≤
      4 * ((n : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) / 10000 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    calc ((badSmallFamily n).card : ℝ)
        ≤ (2 : ℝ) ^ ((1 : ℝ) / 5000 * (n : ℝ)) *
            (4 * (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 2)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right h𝒞_card (by positivity))
      _ = 4 * ((n : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 5000 * (n : ℝ)) *
            (2 : ℝ) ^ (-(1 : ℝ) / 2000 * (n : ℝ)))) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring
      _ = 4 * ((n : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) / 10000 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 3; ring
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2))).mpr hcomb

open scoped Classical in
private noncomputable def tailFamily (n K : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter
    (fun A ↦ IsSumFree (A : Set ℕ) ∧ (∃ x ∈ A, Even x) ∧ ¬ A ⊆ Finset.Icc (n / 2 - K) n)

private lemma key_tail_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ K N₀ : ℕ, ∀ n ≥ N₀,
      ((tailFamily n K).card : ℝ) ≤ ε * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  have hq_lim : Tendsto (fun K : ℕ ↦ 12000 * ((999 : ℝ) / 1000) ^ K) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (999 : ℝ) / 1000)
      (by norm_num) (by norm_num)).const_mul 12000
  rcases Metric.tendsto_atTop.mp hq_lim (ε / 2) (by positivity) with ⟨K, hK⟩
  have hK_le : 12000 * ((999 : ℝ) / 1000) ^ K ≤ ε / 2 := by
    have h1 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le
  rcases Metric.tendsto_atTop.mp badSmallFamily_o_bound (ε / 2) (by positivity) with ⟨N₁, hN₁⟩
  refine ⟨K, max N₁ 100, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 100 ≤ n := le_trans (le_max_right _ _) hn
  set m := n / 2
  set r := n % 2
  have hr : r ≤ 1 := by omega
  have hmr : 2 * m + r = n := by omega
  let Fd : ℕ → Finset (Finset ℕ) := fun d ↦
    (Finset.Icc (m - d) (2 * m + r)).powerset.filter (fun A ↦ IsSumFree (A : Set ℕ) ∧ m - d ∈ A)
  have hcov : tailFamily n K ⊆ badSmallFamily n ∪ (Finset.Ioc K (m / 4)).biUnion Fd := by
    intro A hA
    have hAf := Finset.mem_filter.mp hA
    have hAsub := Finset.mem_powerset.mp hAf.1
    rcases hAf.2 with ⟨hAsf, hAev, hAnot⟩
    by_cases hsmall : ∃ a ∈ A, 20 * a ≤ 9 * n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAf.1, hAsf, hAev, hsmall⟩)
    · push Not at hsmall
      refine Finset.mem_union_right _ ?_
      have hAne : A.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hAnot (hemp ▸ Finset.empty_subset _)
      set a := A.min' hAne
      have haA : a ∈ A := Finset.min'_mem A hAne
      have ha_big : 9 * n < 20 * a := hsmall a haA
      have ha_lt : a < m - K := by
        by_contra hge
        push Not at hge
        apply hAnot
        intro x hx
        have hax : a ≤ x := Finset.min'_le A x hx
        exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp (hAsub hx)).2⟩
      set d := m - a
      have hd_Ioc : d ∈ Finset.Ioc K (m / 4) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      refine Finset.mem_biUnion.mpr ⟨d, hd_Ioc, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        hAsf, by rwa [show m - d = a by omega]⟩⟩
      intro x hx
      have hax : a ≤ x := Finset.min'_le A x hx
      exact Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp (hAsub hx)).2; omega⟩
  have hcard_le : (tailFamily n K).card ≤
      (badSmallFamily n).card + ∑ d ∈ Finset.Ioc K (m / 4), (Fd d).card :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hcard_R : ((tailFamily n K).card : ℝ) ≤
      ((badSmallFamily n).card : ℝ) + ∑ d ∈ Finset.Ioc K (m / 4), ((Fd d).card : ℝ) := by
    exact_mod_cast hcard_le
  have hbad_le : ((badSmallFamily n).card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    have h1 := hN₁ n hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2))).mp h1.le
  have h2mr : (2 : ℝ) ^ (m + r) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    have hexp : ((m + r : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
      have : 2 * (m + r) ≤ n + 1 := by omega
      have : (2 : ℝ) * ((m + r : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    calc (2 : ℝ) ^ ((m + r : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((n : ℝ) / 2 + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by rw [Real.rpow_one, mul_comm]
  have hnear_le : ∑ d ∈ Finset.Ioc K (m / 4), ((Fd d).card : ℝ) ≤
      (ε / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    calc ∑ d ∈ Finset.Ioc K (m / 4), ((Fd d).card : ℝ)
        ≤ ∑ d ∈ Finset.Ioc K (m / 4), (6 * ((999 : ℝ) / 1000) ^ d * (2 : ℝ) ^ (m + r)) := by
          refine Finset.sum_le_sum (fun d hd ↦ ?_)
          have hdi := Finset.mem_Ioc.mp hd
          have hm50 : 50 ≤ m := by omega
          have hdm : 3 * d < m := by omega
          exact near_half_tail_decay hr (by omega) hdm
      _ = (6 * (2 : ℝ) ^ (m + r)) * ∑ d ∈ Finset.Ioc K (m / 4), ((999 : ℝ) / 1000) ^ d := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ ↦ by ring)
      _ ≤ (6 * (2 : ℝ) ^ (m + r)) * (1000 * ((999 : ℝ) / 1000) ^ K) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ioc_le K (m / 4)) (by positivity)
      _ ≤ (6 * (2 * (2 : ℝ) ^ ((n : ℝ) / 2))) * (1000 * ((999 : ℝ) / 1000) ^ K) := by gcongr
      _ = (12000 * ((999 : ℝ) / 1000) ^ K) * (2 : ℝ) ^ ((n : ℝ) / 2) := by ring
      _ ≤ (ε / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
  linarith

/-! ### Section 6: Exact profile bijection, convergence of densities, and main theorems -/

open scoped Classical in
private noncomputable def sumFreeFamily (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (fun A ↦ IsSumFree (A : Set ℕ))

private lemma f_eq_card_sumFreeFamily (n : ℕ) : f n = (sumFreeFamily n).card := by
  unfold f sumFreeFamily
  congr 1

open scoped Classical in
private noncomputable def nearHalfFamily (n K : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc (n / 2 - K) n).powerset.filter (fun A ↦ IsSumFree (A : Set ℕ))

private def validProfiles (r K : ℕ) : Finset (Finset ℕ × Finset ℕ × Finset ℕ) :=
  ((Finset.Icc 0 K).powerset ×ˢ
    (Finset.Icc 1 (K + r)).powerset ×ˢ
    (Finset.Icc 0 (2 * K + r)).powerset).filter
    (fun p ↦ (∀ t₁ ∈ p.1, ∀ t₂ ∈ p.1, t₁ + t₂ + r ∉ p.2.2) ∧
             (∀ t ∈ p.1, ∀ u ∈ p.2.1, ∀ w ∈ p.2.2, w + u ≠ t + r))

private noncomputable def profileDensity (r K : ℕ) : ℝ :=
  ((validProfiles r K).card : ℝ) / (2 : ℝ) ^ (3 * K + 1 + 2 * r)

private lemma card_nearHalfFamily_eq {r K m : ℕ} (hr : r ≤ 1) (hm : 3 * K + r < m) :
    (nearHalfFamily (2 * m + r) K).card =
      (validProfiles r K).card * 2 ^ (m - 3 * K - 1 - r) := by
  classical
  set n := 2 * m + r
  have hn_div : n / 2 = m := by omega
  set Mid := Finset.Icc (m + K + r + 1) (2 * m - 2 * K - 1)
  have hMid_card : Mid.card = m - 3 * K - 1 - r := by rw [Nat.card_Icc]; omega
  rw [← hMid_card, ← Finset.card_powerset Mid, ← Finset.card_product]
  let fwd : Finset ℕ → (Finset ℕ × Finset ℕ × Finset ℕ) × Finset ℕ := fun A ↦
    (((A.filter (· ≤ m)).image (fun x ↦ m - x),
      (A.filter (fun x ↦ m < x ∧ x ≤ m + K + r)).image (fun x ↦ x - m),
      (A.filter (fun x ↦ 2 * m - 2 * K ≤ x)).image (fun x ↦ n - x)),
     A.filter (fun x ↦ m + K + r < x ∧ x < 2 * m - 2 * K))
  let bwd : (Finset ℕ × Finset ℕ × Finset ℕ) × Finset ℕ → Finset ℕ := fun q ↦
    q.1.1.image (fun t ↦ m - t) ∪ q.1.2.1.image (fun u ↦ m + u) ∪ q.2 ∪
      q.1.2.2.image (fun w ↦ n - w)
  have hbwd_fwd : ∀ A ∈ nearHalfFamily n K, bwd (fwd A) = A := by
    intro A hA
    have hAsub : A ⊆ Finset.Icc (m - K) n := by
      have := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      rwa [hn_div] at this
    ext x
    simp only [bwd, fwd, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (((⟨t, ⟨y, ⟨hyA, hym⟩, rfl⟩, rfl⟩ | ⟨u, ⟨y, ⟨hyA, hym1, hym2⟩, rfl⟩, rfl⟩) |
        ⟨hxA, _, _⟩) | ⟨w, ⟨y, ⟨hyA, hyge⟩, rfl⟩, rfl⟩)
      · have hyI := Finset.mem_Icc.mp (hAsub hyA)
        rw [show m - (m - y) = y by omega]; exact hyA
      · rw [show m + (y - m) = y by omega]; exact hyA
      · exact hxA
      · have hyI := Finset.mem_Icc.mp (hAsub hyA)
        rw [show n - (n - y) = y by omega]; exact hyA
    · intro hxA
      have hxI := Finset.mem_Icc.mp (hAsub hxA)
      by_cases h1 : x ≤ m
      · left; left; left; exact ⟨m - x, ⟨x, ⟨hxA, h1⟩, rfl⟩, by omega⟩
      · by_cases h2 : x ≤ m + K + r
        · left; left; right; exact ⟨x - m, ⟨x, ⟨hxA, by omega, h2⟩, rfl⟩, by omega⟩
        · by_cases h3 : x < 2 * m - 2 * K
          · left; right; exact ⟨hxA, by omega, h3⟩
          · right; exact ⟨n - x, ⟨x, ⟨hxA, by omega⟩, rfl⟩, by omega⟩
  have hfwd_mem : ∀ A ∈ nearHalfFamily n K, fwd A ∈ validProfiles r K ×ˢ Mid.powerset := by
    intro A hA
    have hAf := Finset.mem_filter.mp hA
    have hAsub : A ⊆ Finset.Icc (m - K) n := by
      have := Finset.mem_powerset.mp hAf.1; rwa [hn_div] at this
    have hAsf := hAf.2
    rw [isSumFree_iff] at hAsf
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr ?_, Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩⟩, ⟨?_, ?_⟩⟩,
      Finset.mem_powerset.mpr ?_⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
      have hxf := Finset.mem_filter.mp hx
      have hxI := Finset.mem_Icc.mp (hAsub hxf.1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      have hxf := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      have hxf := Finset.mem_filter.mp hx
      have hxI := Finset.mem_Icc.mp (hAsub hxf.1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t₁ ht₁ t₂ ht₂ hmem
      rcases Finset.mem_image.mp ht₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨x₂, hx₂, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨z, hz, hz_eq⟩
      have hx1f := Finset.mem_filter.mp hx₁; have hx1I := Finset.mem_Icc.mp (hAsub hx1f.1)
      have hx2f := Finset.mem_filter.mp hx₂; have hx2I := Finset.mem_Icc.mp (hAsub hx2f.1)
      have hzf := Finset.mem_filter.mp hz; have hzI := Finset.mem_Icc.mp (hAsub hzf.1)
      have hsum : x₁ + x₂ = z := by omega
      exact hAsf x₁ hx1f.1 x₂ hx2f.1 (hsum ▸ hzf.1)
    · intro t ht u hu w hw hwu
      rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      have hxf := Finset.mem_filter.mp hx; have hxI := Finset.mem_Icc.mp (hAsub hxf.1)
      have hyf := Finset.mem_filter.mp hy; have hyI := Finset.mem_Icc.mp (hAsub hyf.1)
      have hzf := Finset.mem_filter.mp hz; have hzI := Finset.mem_Icc.mp (hAsub hzf.1)
      have hsum : x + y = z := by omega
      exact hAsf x hxf.1 y hyf.1 (hsum ▸ hzf.1)
    · intro x hx
      have hxf := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hbwd_mem_and_inv : ∀ q ∈ validProfiles r K ×ˢ Mid.powerset,
      bwd q ∈ nearHalfFamily n K ∧ fwd (bwd q) = q := by
    rintro ⟨⟨T, B, C⟩, M⟩ hq
    have hqp := Finset.mem_product.mp hq
    have hvf := Finset.mem_filter.mp hqp.1
    have hvprod := Finset.mem_product.mp hvf.1
    have hvprod2 := Finset.mem_product.mp hvprod.2
    have hTsub := Finset.mem_powerset.mp hvprod.1
    have hBsub := Finset.mem_powerset.mp hvprod2.1
    have hCsub := Finset.mem_powerset.mp hvprod2.2
    have hMsub := Finset.mem_powerset.mp hqp.2
    have hcond1 := hvf.2.1
    have hcond2 := hvf.2.2
    have hT_bnd : ∀ t ∈ T, t ≤ K := fun t ht ↦ (Finset.mem_Icc.mp (hTsub ht)).2
    have hB_bnd : ∀ u ∈ B, 1 ≤ u ∧ u ≤ K + r := fun u hu ↦ Finset.mem_Icc.mp (hBsub hu)
    have hC_bnd : ∀ w ∈ C, w ≤ 2 * K + r := fun w hw ↦ (Finset.mem_Icc.mp (hCsub hw)).2
    have hM_bnd : ∀ x ∈ M, m + K + r + 1 ≤ x ∧ x ≤ 2 * m - 2 * K - 1 := fun x hx ↦
      Finset.mem_Icc.mp (hMsub hx)
    set A := bwd ((T, B, C), M)
    have hA_Icc : A ⊆ Finset.Icc (m - K) n := by
      intro x hx
      simp only [A, bwd, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with (((⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩) | hxM) | ⟨w, hw, rfl⟩)
      · have := hT_bnd t ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := hB_bnd u hu; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := hM_bnd x hxM; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := hC_bnd w hw; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hA_sf : IsSumFree (A : Set ℕ) := by
      rw [isSumFree_iff]
      intro x hx y hy hxy
      have hxA : x ∈ A := hx
      have hyA : y ∈ A := hy
      have hmem_z : x + y ∈ A := hxy
      have hz_le : x + y ≤ n := (Finset.mem_Icc.mp (hA_Icc hmem_z)).2
      simp only [A, bwd, Finset.mem_union, Finset.mem_image] at hxA hyA hmem_z
      rcases hxA with (((⟨t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩) | hxM) | ⟨w₁, hw₁, rfl⟩)
      · have ht1 := hT_bnd t₁ ht₁
        rcases hyA with (((⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩) | hyM) | ⟨w₂, hw₂, rfl⟩)
        · have ht2 := hT_bnd t₂ ht₂
          rcases hmem_z with (((⟨t₃, ht₃, h3⟩ | ⟨u₃, hu₃, h3⟩) | hzM) | ⟨w₃, hw₃, h3⟩)
          · have := hT_bnd t₃ ht₃; omega
          · have := hB_bnd u₃ hu₃; omega
          · have := hM_bnd _ hzM; omega
          · have := hC_bnd w₃ hw₃
            have heq : t₁ + t₂ + r = w₃ := by omega
            exact hcond1 t₁ ht₁ t₂ ht₂ (heq ▸ hw₃)
        · have hu2 := hB_bnd u₂ hu₂
          rcases hmem_z with (((⟨t₃, ht₃, h3⟩ | ⟨u₃, hu₃, h3⟩) | hzM) | ⟨w₃, hw₃, h3⟩)
          · have := hT_bnd t₃ ht₃; omega
          · have := hB_bnd u₃ hu₃; omega
          · have := hM_bnd _ hzM; omega
          · have := hC_bnd w₃ hw₃
            exact hcond2 t₁ ht₁ u₂ hu₂ w₃ hw₃ (by omega)
        · have := hM_bnd y hyM; omega
        · have := hC_bnd w₂ hw₂; omega
      · have hu1 := hB_bnd u₁ hu₁
        rcases hyA with (((⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩) | hyM) | ⟨w₂, hw₂, rfl⟩)
        · have ht2 := hT_bnd t₂ ht₂
          rcases hmem_z with (((⟨t₃, ht₃, h3⟩ | ⟨u₃, hu₃, h3⟩) | hzM) | ⟨w₃, hw₃, h3⟩)
          · have := hT_bnd t₃ ht₃; omega
          · have := hB_bnd u₃ hu₃; omega
          · have := hM_bnd _ hzM; omega
          · have := hC_bnd w₃ hw₃
            exact hcond2 t₂ ht₂ u₁ hu₁ w₃ hw₃ (by omega)
        · have := hB_bnd u₂ hu₂; omega
        · have := hM_bnd y hyM; omega
        · have := hC_bnd w₂ hw₂; omega
      · have := hM_bnd x hxM
        rcases hyA with (((⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩) | hyM) | ⟨w₂, hw₂, rfl⟩)
        · have := hT_bnd t₂ ht₂; omega
        · have := hB_bnd u₂ hu₂; omega
        · have := hM_bnd y hyM; omega
        · have := hC_bnd w₂ hw₂; omega
      · have := hC_bnd w₁ hw₁
        rcases hyA with (((⟨t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩) | hyM) | ⟨w₂, hw₂, rfl⟩)
        · have := hT_bnd t₂ ht₂; omega
        · have := hB_bnd u₂ hu₂; omega
        · have := hM_bnd y hyM; omega
        · have := hC_bnd w₂ hw₂; omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rwa [hn_div]), hA_sf⟩, ?_⟩
    apply Prod.ext
    · apply Prod.ext
      · ext t
        simp only [fwd, A, bwd, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨x, ⟨(((⟨t', ht', rfl⟩ | ⟨u', hu', rfl⟩) | hxM) | ⟨w', hw', rfl⟩), hxm⟩, rfl⟩
          · have := hT_bnd t' ht'; rw [show m - (m - t') = t' by omega]; exact ht'
          · have := hB_bnd u' hu'; omega
          · have := hM_bnd x hxM; omega
          · have := hC_bnd w' hw'; omega
        · intro ht
          have := hT_bnd t ht
          exact ⟨m - t, ⟨Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩)), by omega⟩, by omega⟩
      · apply Prod.ext
        · ext u
          simp only [fwd, A, bwd, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨x, ⟨(((⟨t', ht', rfl⟩ | ⟨u', hu', rfl⟩) | hxM) | ⟨w', hw', rfl⟩), h1, h2⟩, rfl⟩
            · have := hT_bnd t' ht'; omega
            · rw [show m + u' - m = u' by omega]; exact hu'
            · have := hM_bnd x hxM; omega
            · have := hC_bnd w' hw'; omega
          · intro hu
            have := hB_bnd u hu
            exact ⟨m + u, ⟨Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩)), by omega, by omega⟩, by omega⟩
        · ext w
          simp only [fwd, A, bwd, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨x, ⟨(((⟨t', ht', rfl⟩ | ⟨u', hu', rfl⟩) | hxM) | ⟨w', hw', rfl⟩), hge⟩, rfl⟩
            · have := hT_bnd t' ht'; omega
            · have := hB_bnd u' hu'; omega
            · have := hM_bnd x hxM; omega
            · have := hC_bnd w' hw'; rw [show n - (n - w') = w' by omega]; exact hw'
          · intro hw
            have := hC_bnd w hw
            exact ⟨n - w, ⟨Or.inr ⟨w, hw, rfl⟩, by omega⟩, by omega⟩
    · ext x
      simp only [fwd, A, bwd, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨(((⟨t', ht', rfl⟩ | ⟨u', hu', rfl⟩) | hxM) | ⟨w', hw', rfl⟩), h1, h2⟩
        · have := hT_bnd t' ht'; omega
        · have := hB_bnd u' hu'; omega
        · exact hxM
        · have := hC_bnd w' hw'; omega
      · intro hxM
        have := hM_bnd x hxM
        exact ⟨Or.inl (Or.inr hxM), by omega, by omega⟩
  refine Finset.card_bij (fun A _ ↦ fwd A) hfwd_mem ?_ ?_
  · intro A₁ hA₁ A₂ hA₂ heq
    rw [← hbwd_fwd A₁ hA₁, ← hbwd_fwd A₂ hA₂, heq]
  · intro q hq
    exact ⟨bwd q, (hbwd_mem_and_inv q hq).1, (hbwd_mem_and_inv q hq).2⟩

private lemma nearHalfFamily_density_eq {r K m : ℕ} (hr : r ≤ 1) (hm : 3 * K + r < m) :
    ((nearHalfFamily (2 * m + r) K).card : ℝ) / (2 : ℝ) ^ (m + r) = profileDensity r K := by
  rw [card_nearHalfFamily_eq hr hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, profileDensity]
  have hsum : (m - 3 * K - 1 - r) + (3 * K + 1 + 2 * r) = m + r := by omega
  have hpow : (2 : ℝ) ^ (m + r) = (2 : ℝ) ^ (m - 3 * K - 1 - r) * (2 : ℝ) ^ (3 * K + 1 + 2 * r) := by
    rw [← pow_add, hsum]
  rw [hpow]
  field_simp [show (2 : ℝ) ^ (m - 3 * K - 1 - r) ≠ 0 by positivity,
              show (2 : ℝ) ^ (3 * K + 1 + 2 * r) ≠ 0 by positivity]

private lemma profileDensity_mono {r : ℕ} (hr : r ≤ 1) : Monotone (profileDensity r) := by
  classical
  intro K₁ K₂ hK
  set m := 3 * K₂ + r + 1
  rw [← nearHalfFamily_density_eq hr (K := K₁) (m := m) (by omega),
      ← nearHalfFamily_density_eq hr (K := K₂) (m := m) (by omega)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : nearHalfFamily (2 * m + r) K₁ ⊆ nearHalfFamily (2 * m + r) K₂ := by
    intro A hA
    have hAf := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hAf.2⟩
    intro x hx
    have hxI := Finset.mem_Icc.mp (Finset.mem_powerset.mp hAf.1 hx)
    exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
  exact_mod_cast Finset.card_le_card hsub

private lemma one_le_profileDensity {r : ℕ} (hr : r ≤ 1) (K : ℕ) : 1 ≤ profileDensity r K := by
  classical
  set m := 3 * K + r + 1
  rw [← nearHalfFamily_density_eq hr (K := K) (m := m) (by omega)]
  rw [one_le_div (by positivity)]
  have hsub : (Finset.Ioc m (2 * m + r)).powerset ⊆ nearHalfFamily (2 * m + r) K := by
    intro A hA
    have hAsub := Finset.mem_powerset.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      have hxI := Finset.mem_Ioc.mp (hAsub hx)
      exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
    · rw [isSumFree_iff]
      intro a ha b hb hab
      have haI := Finset.mem_Ioc.mp (hAsub ha)
      have hbI := Finset.mem_Ioc.mp (hAsub hb)
      have habI := Finset.mem_Ioc.mp (hAsub hab)
      omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_powerset, Nat.card_Ioc, show 2 * m + r - m = m + r by omega] at hc
  exact_mod_cast hc

private lemma profileDensity_bddAbove {r : ℕ} (hr : r ≤ 1) :
    BddAbove (Set.range (profileDensity r)) := by
  classical
  rcases key_tail_bound (ε := 1) (by norm_num) with ⟨K₀, N₀, htail⟩
  refine ⟨2 + profileDensity r K₀, ?_⟩
  rintro _ ⟨K, rfl⟩
  by_cases hK : K ≤ K₀
  · have h1 := profileDensity_mono hr hK; linarith
  · push Not at hK
    set m := max (3 * K + r + 1) N₀
    set n := 2 * m + r
    have hn_ge : N₀ ≤ n := by omega
    have hK_m : 3 * K + r < m := by omega
    have hK0_m : 3 * K₀ + r < m := by omega
    have hcov : nearHalfFamily n K ⊆ (allOdd n).powerset ∪ nearHalfFamily n K₀ ∪ tailFamily n K₀ := by
      intro A hA
      have hAf := Finset.mem_filter.mp hA
      have hAsub : A ⊆ Finset.Icc 1 n := by
        intro x hx
        have hxI := Finset.mem_Icc.mp (Finset.mem_powerset.mp hAf.1 hx)
        exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
      by_cases hodd : A ⊆ allOdd n
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_powerset.mpr hodd))
      · have hev : ∃ x ∈ A, Even x := by
          rw [Finset.subset_iff] at hodd
          push Not at hodd
          rcases hodd with ⟨x, hxA, hxno⟩
          refine ⟨x, hxA, ?_⟩
          have : ¬ Odd x := fun ho ↦ hxno (Finset.mem_filter.mpr ⟨hAsub hxA, ho⟩)
          exact Nat.not_odd_iff_even.mp this
        by_cases hnear : A ⊆ Finset.Icc (n / 2 - K₀) n
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hnear, hAf.2⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAsub, hAf.2, hev, hnear⟩)
    have hcard : (nearHalfFamily n K).card ≤
        (allOdd n).powerset.card + (nearHalfFamily n K₀).card + (tailFamily n K₀).card :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hodd_card : (allOdd n).powerset.card = 2 ^ (m + r) := by
      rw [Finset.card_powerset, allOdd_card, show (2 * m + r + 1) / 2 = m + r by omega]
    have htail_le : ((tailFamily n K₀).card : ℝ) ≤ (2 : ℝ) ^ (m + r) := by
      have h1 := htail n hn_ge
      rw [one_mul] at h1
      have h2 : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ (m + r) := by
        rw [← Real.rpow_natCast]
        have hexp : (n : ℝ) / 2 ≤ ((m + r : ℕ) : ℝ) := by
          have : n ≤ 2 * (m + r) := by omega
          have : (n : ℝ) ≤ 2 * ((m + r : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      exact h1.trans h2
    have hcardR : ((nearHalfFamily n K).card : ℝ) ≤
        (2 : ℝ) ^ (m + r) + ((nearHalfFamily n K₀).card : ℝ) + (2 : ℝ) ^ (m + r) := by
      have h1 : ((nearHalfFamily n K).card : ℝ) ≤
          ((allOdd n).powerset.card : ℝ) + ((nearHalfFamily n K₀).card : ℝ) +
          ((tailFamily n K₀).card : ℝ) := by exact_mod_cast hcard
      rw [hodd_card, Nat.cast_pow, Nat.cast_ofNat] at h1
      linarith
    rw [← nearHalfFamily_density_eq hr hK_m, ← nearHalfFamily_density_eq hr hK0_m]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + r) := by positivity
    rw [div_le_iff₀ hpos]
    calc ((nearHalfFamily n K).card : ℝ)
        ≤ (2 : ℝ) ^ (m + r) + ((nearHalfFamily n K₀).card : ℝ) + (2 : ℝ) ^ (m + r) := hcardR
      _ = (2 + ((nearHalfFamily n K₀).card : ℝ) / (2 : ℝ) ^ (m + r)) * (2 : ℝ) ^ (m + r) := by
          field_simp [hpos.ne']; ring

private lemma overlap_card_le {r K m : ℕ} (hr : r ≤ 1) (hm : K < m) :
    ((allOdd (2 * m + r)).powerset ∩ nearHalfFamily (2 * m + r) K).card ≤
      2 ^ (m / 2 + K + 2) := by
  classical
  set n := 2 * m + r
  set S := (Finset.Icc (m - K) n).filter Odd
  have hsub : (allOdd n).powerset ∩ nearHalfFamily n K ⊆ S.powerset := by
    intro A hA
    have hi := Finset.mem_inter.mp hA
    have h1 := Finset.mem_powerset.mp hi.1
    have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hi.2).1
    refine Finset.mem_powerset.mpr (fun x hx ↦ Finset.mem_filter.mpr
      ⟨by have := h2 hx; rwa [show n / 2 = m by omega] at this,
       (Finset.mem_filter.mp (h1 hx)).2⟩)
  have hS_card : S.card ≤ m / 2 + K + 2 := by
    have hinj : S.card ≤ (Finset.Icc ((m - K) / 2) (n / 2)).card := by
      refine Finset.card_le_card_of_injOn (· / 2) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      · have hxf := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hxI := Finset.mem_Icc.mp hxf.1
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hxI.1,
          Nat.div_le_div_right hxI.2⟩)
      · rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2 with ⟨k₁, hk₁⟩
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2 with ⟨k₂, hk₂⟩
        dsimp only at heq
        omega
    rw [Nat.card_Icc] at hinj
    omega
  calc ((allOdd n).powerset ∩ nearHalfFamily n K).card
      ≤ S.powerset.card := Finset.card_le_card hsub
    _ = 2 ^ S.card := Finset.card_powerset S
    _ ≤ 2 ^ (m / 2 + K + 2) := Nat.pow_le_pow_right (by norm_num) hS_card

private lemma f_div_tendsto_of_mod2 {r : ℕ} (hr : r ≤ 1) :
    ∃ L : ℝ, 1 ≤ L ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m + r) : ℝ) / (2 : ℝ) ^ (m + r)) atTop (nhds (1 + L)) := by
  classical
  set L : ℝ := ⨆ K : ℕ, profileDensity r K
  have hbdd : BddAbove (Set.range (profileDensity r)) := profileDensity_bddAbove hr
  have hlimL : Tendsto (profileDensity r) atTop (nhds L) :=
    tendsto_atTop_ciSup (profileDensity_mono hr) hbdd
  have h1L : 1 ≤ L := (one_le_profileDensity hr 0).trans (le_ciSup hbdd 0)
  refine ⟨L, h1L, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases key_tail_bound (ε := ε / 4) (by positivity) with ⟨K₁, N₁, htail⟩
  rcases Metric.tendsto_atTop.mp hlimL (ε / 4) (by positivity) with ⟨K₂, hK₂⟩
  set K := max K₁ K₂
  have hK1_le : K₁ ≤ K := le_max_left _ _
  have hK2_le : K₂ ≤ K := le_max_right _ _
  have hLK_le : profileDensity r K ≤ L := le_ciSup hbdd K
  have hLK_dist : L - profileDensity r K < ε / 4 := by
    have h1 := hK₂ K hK2_le
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hov_lim : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (K + 2) * ((1 : ℝ) / 2) ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2)
      (by norm_num) (by norm_num)).const_mul ((2 : ℝ) ^ (K + 2))
  rcases Metric.tendsto_atTop.mp hov_lim (ε / 4) (by positivity) with ⟨M_ov, hM_ov⟩
  refine ⟨max (max N₁ (3 * K + r + 1)) (2 * M_ov), fun m hm ↦ ?_⟩
  set n := 2 * m + r
  have hn_ge : N₁ ≤ n := by omega
  have hKm : 3 * K + r < m := by omega
  have hKlt : K < m := by omega
  have hmov : M_ov ≤ m - m / 2 := by omega
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + r) := by positivity
  have hodd_card : (allOdd n).powerset.card = 2 ^ (m + r) := by
    rw [Finset.card_powerset, allOdd_card, show (2 * m + r + 1) / 2 = m + r by omega]
  have hnear_eq : ((nearHalfFamily n K).card : ℝ) / (2 : ℝ) ^ (m + r) = profileDensity r K :=
    nearHalfFamily_density_eq hr hKm
  -- Lower bound on f n
  have hlow_sub : (allOdd n).powerset ∪ nearHalfFamily n K ⊆ sumFreeFamily n := by
    intro A hA
    rcases Finset.mem_union.mp hA with hodd | hnear
    · have hAodd := Finset.mem_powerset.mp hodd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hAodd.trans (Finset.filter_subset _ _)),
         allOdd_subset_isSumFree hAodd⟩
    · have hAf := Finset.mem_filter.mp hnear
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hAf.2⟩
      intro x hx
      have hxI := Finset.mem_Icc.mp (Finset.mem_powerset.mp hAf.1 hx)
      exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
  have hlow_nat : (allOdd n).powerset.card + (nearHalfFamily n K).card ≤
      f n + ((allOdd n).powerset ∩ nearHalfFamily n K).card := by
    rw [f_eq_card_sumFreeFamily, ← Finset.card_union_add_card_inter]
    exact Nat.add_le_add_right (Finset.card_le_card hlow_sub) _
  -- Upper bound on f n
  have hup_sub : sumFreeFamily n ⊆ (allOdd n).powerset ∪ nearHalfFamily n K ∪ tailFamily n K := by
    intro A hA
    have hAf := Finset.mem_filter.mp hA
    have hAsub := Finset.mem_powerset.mp hAf.1
    by_cases hodd : A ⊆ allOdd n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_powerset.mpr hodd))
    · have hev : ∃ x ∈ A, Even x := by
        rw [Finset.subset_iff] at hodd
        push Not at hodd
        rcases hodd with ⟨x, hxA, hxno⟩
        refine ⟨x, hxA, ?_⟩
        exact Nat.not_odd_iff_even.mp (fun ho ↦ hxno (Finset.mem_filter.mpr ⟨hAsub hxA, ho⟩))
      by_cases hnear : A ⊆ Finset.Icc (n / 2 - K) n
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hnear, hAf.2⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hAf.1, hAf.2, hev, hnear⟩)
  have hup_nat : f n ≤ (allOdd n).powerset.card + (nearHalfFamily n K).card +
      (tailFamily n K).card := by
    rw [f_eq_card_sumFreeFamily]
    exact (Finset.card_le_card hup_sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  -- Overlap bound
  have hov_le : (((allOdd n).powerset ∩ nearHalfFamily n K).card : ℝ) / (2 : ℝ) ^ (m + r) <
      ε / 4 := by
    have h1 : (((allOdd n).powerset ∩ nearHalfFamily n K).card : ℝ) ≤
        (2 : ℝ) ^ (m / 2 + K + 2) := by exact_mod_cast overlap_card_le hr hKlt
    have h2 : (2 : ℝ) ^ (m / 2 + K + 2) / (2 : ℝ) ^ (m + r) ≤
        (2 : ℝ) ^ (K + 2) * ((1 : ℝ) / 2) ^ (m - m / 2) := by
      have hpow1 : (2 : ℝ) ^ (m / 2 + K + 2) = (2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ (K + 2) := by
        rw [← pow_add, show m / 2 + (K + 2) = m / 2 + K + 2 by omega]
      have hpow2 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ (m - m / 2) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self m 2)]
      have hpow_mr : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + r) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ (m / 2 + K + 2) / (2 : ℝ) ^ (m + r)
          ≤ (2 : ℝ) ^ (m / 2 + K + 2) / (2 : ℝ) ^ m :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_mr
        _ = (2 : ℝ) ^ (K + 2) / (2 : ℝ) ^ (m - m / 2) := by
            rw [hpow1, hpow2]; field_simp [show (2 : ℝ) ^ (m / 2) ≠ 0 by positivity]
        _ = (2 : ℝ) ^ (K + 2) * ((1 : ℝ) / 2) ^ (m - m / 2) := by
            rw [one_div, inv_pow, div_eq_mul_inv]
    have h3 := hM_ov (m - m / 2) hmov
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
    exact ((div_le_div_of_nonneg_right h1 hpos.le).trans h2).trans_lt h3
  -- Tail bound
  have htail_le : ((tailFamily n K).card : ℝ) / (2 : ℝ) ^ (m + r) ≤ ε / 4 := by
    have hsub : tailFamily n K ⊆ tailFamily n K₁ := by
      intro A hA
      have hAf := Finset.mem_filter.mp hA
      refine Finset.mem_filter.mpr ⟨hAf.1, hAf.2.1, hAf.2.2.1, fun hsub1 ↦ hAf.2.2.2 ?_⟩
      intro x hx
      have hxI := Finset.mem_Icc.mp (hsub1 hx)
      exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
    have hc : ((tailFamily n K).card : ℝ) ≤ ((tailFamily n K₁).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have ht1 := htail n hn_ge
    have h2 : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ (m + r) := by
      rw [← Real.rpow_natCast]
      have hexp : (n : ℝ) / 2 ≤ ((m + r : ℕ) : ℝ) := by
        have : n ≤ 2 * (m + r) := by omega
        have : (n : ℝ) ≤ 2 * ((m + r : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [div_le_iff₀ hpos]
    exact hc.trans (ht1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  -- Combine lower and upper bounds
  have hlow_R : 1 + profileDensity r K -
      (((allOdd n).powerset ∩ nearHalfFamily n K).card : ℝ) / (2 : ℝ) ^ (m + r) ≤
      (f n : ℝ) / (2 : ℝ) ^ (m + r) := by
    have h1 : ((allOdd n).powerset.card : ℝ) + ((nearHalfFamily n K).card : ℝ) ≤
        (f n : ℝ) + (((allOdd n).powerset ∩ nearHalfFamily n K).card : ℝ) := by
      exact_mod_cast hlow_nat
    rw [hodd_card, Nat.cast_pow, Nat.cast_ofNat] at h1
    have h2 := div_le_div_of_nonneg_right h1 hpos.le
    rw [add_div, add_div, div_self hpos.ne', hnear_eq] at h2
    linarith
  have hup_R : (f n : ℝ) / (2 : ℝ) ^ (m + r) ≤
      1 + profileDensity r K + ((tailFamily n K).card : ℝ) / (2 : ℝ) ^ (m + r) := by
    have h1 : (f n : ℝ) ≤ ((allOdd n).powerset.card : ℝ) + ((nearHalfFamily n K).card : ℝ) +
        ((tailFamily n K).card : ℝ) := by exact_mod_cast hup_nat
    rw [hodd_card, Nat.cast_pow, Nat.cast_ofNat] at h1
    have h2 := div_le_div_of_nonneg_right h1 hpos.le
    rw [add_div, add_div, div_self hpos.ne', hnear_eq] at h2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma asymptotic_core :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m) : ℝ) / 2 ^ m) atTop (nhds c₀) ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m + 1) : ℝ) / 2 ^ ((2 * m + 1 : ℝ) / 2)) atTop
        (nhds c₁) := by
  rcases f_div_tendsto_of_mod2 (r := 0) (by omega) with ⟨L₀, hL₀, hlim₀⟩
  rcases f_div_tendsto_of_mod2 (r := 1) (by omega) with ⟨L₁, hL₁, hlim₁⟩
  refine ⟨1 + L₀, Real.sqrt 2 * (1 + L₁), by linarith, by positivity, ?_, ?_⟩
  · simpa only [add_zero] using hlim₀
  · have hmul : Tendsto (fun m : ℕ ↦ Real.sqrt 2 * ((f (2 * m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)))
        atTop (nhds (Real.sqrt 2 * (1 + L₁))) := hlim₁.const_mul (Real.sqrt 2)
    refine hmul.congr (fun m ↦ ?_)
    have hsqrt : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
    have hpow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((2 * m + 1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [hsqrt, hpow]
    field_simp [show (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 by positivity,
                show (2 : ℝ) ^ ((2 * m + 1 : ℝ) / 2) ≠ 0 by positivity]

theorem erdos_748.variants.green_sapozhenko :
    ∃ C : ℝ, ∀ n : ℕ, (f n : ℝ) ≤ C * 2 ^ ((n : ℝ) / 2) := by
  classical
  rcases asymptotic_core with ⟨c₀, c₁, hc₀, hc₁, hlim₀, hlim₁⟩
  rcases Metric.tendsto_atTop.mp hlim₀ 1 zero_lt_one with ⟨M₀, hM₀⟩
  rcases Metric.tendsto_atTop.mp hlim₁ 1 zero_lt_one with ⟨M₁, hM₁⟩
  set M := max M₀ M₁
  set C : ℝ := max (max (c₀ + 1) (c₁ + 1)) ((2 : ℝ) ^ (2 * M + 2))
  refine ⟨C, fun n ↦ ?_⟩
  have hC0 : c₀ + 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC1 : c₁ + 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCM : (2 : ℝ) ^ (2 * M + 2) ≤ C := le_max_right _ _
  by_cases hsmall : n < 2 * M + 2
  · have hfn_le : f n ≤ 2 ^ n := by
      rw [f_eq_card_sumFreeFamily]
      calc (sumFreeFamily n).card ≤ (Finset.Icc 1 n).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ (Finset.Icc 1 n).card := Finset.card_powerset _
        _ = 2 ^ n := by rw [Nat.card_Icc]; simp
    have hfn_R : (f n : ℝ) ≤ (2 : ℝ) ^ (2 * M + 2) := by
      have h1 : f n ≤ 2 ^ (2 * M + 2) := hfn_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast h1
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hC_nn : 0 ≤ C := by linarith
    calc (f n : ℝ) ≤ (2 : ℝ) ^ (2 * M + 2) := hfn_R
      _ ≤ C := hCM
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (2 : ℝ) ^ ((n : ℝ) / 2) := mul_le_mul_of_nonneg_left h1_le hC_nn
  · push Not at hsmall
    set m := n / 2
    have hm_ge : M ≤ m := by omega
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : k = m := by omega
      have hn_eq : n = 2 * m := by omega
      have hm0 : M₀ ≤ m := (le_max_left _ _).trans hm_ge
      have h1 := hM₀ m hm0
      rw [Real.dist_eq, abs_lt] at h1
      have hdiv : (f (2 * m) : ℝ) / (2 : ℝ) ^ m ≤ c₀ + 1 := by linarith
      have hle := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hdiv
      have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [hn_eq]
      calc (f (2 * m) : ℝ) ≤ (c₀ + 1) * (2 : ℝ) ^ m := hle
        _ ≤ C * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hC0 (by positivity)
        _ = C * (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) := by rw [hpow]
    · have hk_eq : k = m := by omega
      have hn_eq : n = 2 * m + 1 := by omega
      have hm1 : M₁ ≤ m := (le_max_right _ _).trans hm_ge
      have h1 := hM₁ m hm1
      rw [Real.dist_eq, abs_lt] at h1
      have hdiv : (f (2 * m + 1) : ℝ) / (2 : ℝ) ^ ((2 * m + 1 : ℝ) / 2) ≤ c₁ + 1 := by linarith
      have hle := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((2 * m + 1 : ℝ) / 2))).mp hdiv
      have hcast : (((2 * m + 1 : ℕ) : ℝ) / 2) = (2 * (m : ℝ) + 1) / 2 := by push_cast; ring
      rw [hn_eq, hcast]
      exact hle.trans (mul_le_mul_of_nonneg_right hC1 (by positivity))

theorem erdos_748.variants.asymptotic :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m) : ℝ) / 2 ^ m) atTop (nhds c₀) ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m + 1) : ℝ) / 2 ^ ((2 * m + 1 : ℝ) / 2)) atTop
        (nhds c₁) :=
  asymptotic_core

end Erdos748
