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

set_option autoImplicit false

@[expose] public section

open Filter Topology

namespace Erdos131

/-- A finite set $A$ of naturals is *non-dividing* if no $a \in A$ divides the sum of the
elements of any nonempty subset $S \subseteq A \setminus \{a\}$. -/
def NonDividing (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ S ⊆ A.erase a, S.Nonempty → ¬ a ∣ ∑ x ∈ S, x

instance (A : Finset ℕ) : Decidable (NonDividing A) := by
  unfold NonDividing; infer_instance

/-- $F(N)$ is the maximal size of a non-dividing subset of $\{1, \dots, N\}$. -/
def F (N : ℕ) : ℕ :=
  (((Finset.Icc 1 N).powerset).filter NonDividing).sup Finset.card

/-! ### Part 1: Erdős–Lev–Rauzy–Sándor–Sárközy bound `F(N) < 3 √N + 1` -/

open scoped Pointwise

private lemma exists_card_eq_F (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, NonDividing A ∧ A.card = F N := by
  obtain ⟨A, hA, h⟩ := Finset.exists_mem_eq_sup
    (((Finset.Icc 1 N).powerset).filter NonDividing)
    ⟨∅, by simp [NonDividing]⟩ Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, h.symm⟩

private def ZeroSumFree {G : Type*} [AddCommGroup G] (B : Finset G) : Prop :=
  ∀ S ⊆ B, S.Nonempty → ∑ x ∈ S, x ≠ 0
private def AlmostOddTorsion (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  (Finset.univ.filter fun x : G => x + x = 0 ∧ x ≠ 0).card ≤ 1
private lemma almostOddTorsion_zmod (a : ℕ) [NeZero a] : AlmostOddTorsion (ZMod a) := by
  unfold AlmostOddTorsion; rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have ha : 0 < a := NeZero.pos a
  have hxval : x.val < a := ZMod.val_lt x
  have hyval : y.val < a := ZMod.val_lt y
  have hx0 : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx.2 ((ZMod.val_eq_zero x).mp h))
  have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy.2 ((ZMod.val_eq_zero y).mp h))
  have h2x : a ∣ x.val + x.val := by
    have : ((x.val + x.val : ℕ) : ZMod a) = 0 := by simp [hx.1]
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  have h2y : a ∣ y.val + y.val := by
    have : ((y.val + y.val : ℕ) : ZMod a) = 0 := by simp [hy.1]
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  obtain ⟨kx, hkx⟩ := h2x
  obtain ⟨ky, hky⟩ := h2y
  have hkx1 : kx = 1 := by nlinarith only [hkx, hx0, hxval, ha]
  have hky1 : ky = 1 := by nlinarith only [hky, hy0, hyval, ha]
  rw [hkx1, mul_one] at hkx; rw [hky1, mul_one] at hky
  have hval : x.val = y.val := by omega
  exact (ZMod.val_injective a) hval
private lemma almostOddTorsion_subgroup {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : AlmostOddTorsion G) (H : AddSubgroup G) [Fintype H] [DecidableEq H] :
    AlmostOddTorsion H := by
  unfold AlmostOddTorsion at hG ⊢
  calc (Finset.univ.filter fun x : H => x + x = 0 ∧ x ≠ 0).card
      ≤ (Finset.univ.filter fun x : G => x + x = 0 ∧ x ≠ 0).card := by
        apply Finset.card_le_card_of_injOn (fun x : H => (x : G))
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨by exact_mod_cast hx.1, fun h => hx.2 (Subtype.ext h)⟩
        · intro x _ y _ hxy; exact Subtype.ext hxy
    _ ≤ 1 := hG
private lemma ZeroSumFree.subset {G : Type*} [AddCommGroup G] {B₁ B₂ : Finset G}
    (h : B₁ ⊆ B₂) (hz : ZeroSumFree B₂) : ZeroSumFree B₁ :=
  fun S hS hne => hz S (hS.trans h) hne
private lemma ZeroSumFree.zero_notMem {G : Type*} [AddCommGroup G] {B : Finset G}
    (hz : ZeroSumFree B) : (0 : G) ∉ B := by
  intro h0
  exact hz {0} (Finset.singleton_subset_iff.mpr h0) (Finset.singleton_nonempty 0) (by simp)
private lemma ZeroSumFree.neg_notMem_of_ne {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} (hz : ZeroSumFree B) {x : G} (hx : x ∈ B) (hne : x ≠ -x) : -x ∉ B := by
  intro hnx
  have hsub : ({x, -x} : Finset G) ⊆ B := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · rw [Finset.mem_singleton.mp hy]; exact hnx
  exact hz {x, -x} hsub (Finset.insert_nonempty x {-x})
    (by rw [Finset.sum_pair hne, add_neg_cancel])
private def sigma {G : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset G) : Finset G :=
  B.powerset.image (fun S => ∑ x ∈ S, x)
private def sigmaStar {G : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset G) : Finset G :=
  (B.powerset.filter Finset.Nonempty).image (fun S => ∑ x ∈ S, x)
private lemma mem_sigma {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G} {x : G} :
    x ∈ sigma B ↔ ∃ S ⊆ B, ∑ y ∈ S, y = x := by
  simp [sigma]
private lemma mem_sigmaStar {G : Type*} [AddCommGroup G] [DecidableEq G] {B : Finset G} {x : G} :
    x ∈ sigmaStar B ↔ ∃ S ⊆ B, S.Nonempty ∧ ∑ y ∈ S, y = x := by
  simp [sigmaStar, and_assoc]
private lemma zero_mem_sigma {G : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset G) :
    (0 : G) ∈ sigma B :=
  mem_sigma.mpr ⟨∅, Finset.empty_subset B, by simp⟩
private lemma sigma_insert {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X : Finset G} {b : G} (hb : b ∉ X) :
    sigma (insert b X) = sigma X ∪ (sigma X).image (· + b) := by
  ext y
  simp only [mem_sigma, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    by_cases hbs : b ∈ S
    · right
      refine ⟨∑ x ∈ S.erase b, x, ⟨S.erase b, ?_, rfl⟩, ?_⟩
      · intro x hx
        have hx' := hS (Finset.mem_of_mem_erase hx)
        rcases Finset.mem_insert.mp hx' with rfl | hmem
        · exact absurd hx (Finset.notMem_erase _ _)
        · exact hmem
      · rw [add_comm, Finset.add_sum_erase S (fun x => x) hbs]
    · left
      refine ⟨S, ?_, rfl⟩
      intro x hx
      rcases Finset.mem_insert.mp (hS hx) with rfl | hmem
      · exact absurd hx hbs
      · exact hmem
  · rintro (⟨S, hS, rfl⟩ | ⟨_, ⟨S, hS, rfl⟩, rfl⟩)
    · exact ⟨S, hS.trans (Finset.subset_insert b X), rfl⟩
    · refine ⟨insert b S, Finset.insert_subset_insert b hS, ?_⟩
      rw [Finset.sum_insert (fun h => hb (hS h)), add_comm]
private lemma disjoint_sigma_neg_sigmaStar {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X R : Finset G} (hdisj : Disjoint X R) (hz : ZeroSumFree (X ∪ R)) :
    Disjoint (sigma X) ((sigmaStar R).image (-·)) := by
  rw [Finset.disjoint_left]
  intro y hyX hyR
  obtain ⟨S₁, hS₁, rfl⟩ := mem_sigma.mp hyX
  obtain ⟨z, hzR, hzy⟩ := Finset.mem_image.mp hyR
  obtain ⟨S₂, hS₂, hne₂, rfl⟩ := mem_sigmaStar.mp hzR
  have hsum : ∑ x ∈ S₁ ∪ S₂, x = 0 := by
    rw [Finset.sum_union (Disjoint.mono hS₁ hS₂ hdisj), ← hzy, neg_add_cancel]
  exact hz (S₁ ∪ S₂) (Finset.union_subset_union hS₁ hS₂) (hne₂.mono Finset.subset_union_right) hsum
private lemma card_sigma_add_card_sigmaStar_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {X R : Finset G} (hdisj : Disjoint X R) (hz : ZeroSumFree (X ∪ R)) :
    (sigma X).card + (sigmaStar R).card ≤ Fintype.card G := by
  have hd := disjoint_sigma_neg_sigmaStar hdisj hz
  have hcard : ((sigmaStar R).image (-·)).card = (sigmaStar R).card :=
    Finset.card_image_of_injective _ neg_injective
  calc (sigma X).card + (sigmaStar R).card
      = (sigma X).card + ((sigmaStar R).image (-·)).card := by rw [hcard]
    _ = (sigma X ∪ (sigmaStar R).image (-·)).card := (Finset.card_union_of_disjoint hd).symm
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card G := Finset.card_univ
private def sigmaStarMin (r : ℕ) : ℕ :=
  if r ≤ 1 then r else 2 * r - 1
private lemma card_sigmaStar_ge_min {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : AlmostOddTorsion G) :
    ∀ n : ℕ, ∀ B : Finset G, B.card = n → ZeroSumFree B → sigmaStarMin n ≤ (sigmaStar B).card := by
  intro n B hBn hz
  by_cases h2 : n ≤ 1
  · interval_cases n
    · simp [sigmaStarMin]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hBn
      have hmem : a ∈ sigmaStar ({a} : Finset G) :=
        mem_sigmaStar.mpr ⟨{a}, Finset.Subset.rfl, Finset.singleton_nonempty a, by simp⟩
      have : 1 ≤ (sigmaStar ({a} : Finset G)).card := Finset.card_pos.mpr ⟨a, hmem⟩
      simpa [sigmaStarMin] using this
  · push Not at h2
    let s : G := ∑ x ∈ B, x
    let T : Finset G := B.image (fun x => s - x)
    have hB_sub : B ⊆ sigmaStar B := fun x hx =>
      mem_sigmaStar.mpr ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.singleton_nonempty x, by simp⟩
    have hT_sub : T ⊆ sigmaStar B := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hne : (B.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
      have hsum : ∑ z ∈ B.erase x, z = s - x := eq_sub_of_add_eq (Finset.sum_erase_add B _ hx)
      exact mem_sigmaStar.mpr ⟨B.erase x, Finset.erase_subset x B, hne, hsum⟩
    have hs_mem : s ∈ sigmaStar B :=
      mem_sigmaStar.mpr ⟨B, Finset.Subset.rfl, Finset.card_pos.mp (by omega), rfl⟩
    have hs_notB : s ∉ B := by
      intro hsB
      have hne : (B.erase s).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hsB]; omega
      have hsum : ∑ z ∈ B.erase s, z = 0 := by
        have := Finset.sum_erase_add B (fun x => x) hsB
        exact add_right_cancel (this.trans (zero_add s).symm)
      exact hz (B.erase s) (Finset.erase_subset s B) hne hsum
    have hs_notT : s ∉ T := by
      intro hsT
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hsT
      have hx0 : x = 0 := by
        have h1 : s + 0 = s + x := (add_zero s).trans (sub_eq_iff_eq_add.mp hEq)
        exact (add_left_cancel h1).symm
      exact hz.zero_notMem (hx0 ▸ hx)
    have hTcard : T.card = n := by
      rw [← hBn]
      exact Finset.card_image_of_injective B (fun x y h => by
        have := congrArg (fun z => s - z) h; simpa only [sub_sub_cancel] using this)
    have hinter : (B ∩ T).card ≤ 2 := by
      by_cases h3 : n = 2
      · exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
      · have hdouble : ∀ x ∈ B ∩ T, x + x = s := by
          intro x hx
          obtain ⟨hxB, hxT⟩ := Finset.mem_inter.mp hx
          obtain ⟨y, hyB, hxy⟩ := Finset.mem_image.mp hxT
          by_cases hxy' : x = y
          · rw [← hxy'] at hxy
            exact eq_sub_iff_add_eq.mp hxy.symm
          · exfalso
            have hy_mem : y ∈ B.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy', hyB⟩
            have hne : ((B.erase x).erase y).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hxB]
              omega
            have hsum1 : ∑ z ∈ B.erase x, z + x = s := Finset.sum_erase_add B (fun z => z) hxB
            have hsum2 : ∑ z ∈ (B.erase x).erase y, z + y = ∑ z ∈ B.erase x, z :=
              Finset.sum_erase_add (B.erase x) (fun z => z) hy_mem
            have hsum0 : ∑ z ∈ (B.erase x).erase y, z = 0 := by
              have hxy_add : x + y = s := eq_sub_iff_add_eq.mp hxy.symm
              have htot : ∑ z ∈ (B.erase x).erase y, z + (y + x) = 0 + (y + x) := by
                calc ∑ z ∈ (B.erase x).erase y, z + (y + x)
                    = (∑ z ∈ (B.erase x).erase y, z + y) + x := (add_assoc _ _ _).symm
                  _ = ∑ z ∈ B.erase x, z + x := by rw [hsum2]
                  _ = s := hsum1
                  _ = x + y := hxy_add.symm
                  _ = y + x := add_comm x y
                  _ = 0 + (y + x) := (zero_add _).symm
              exact add_right_cancel htot
            exact hz ((B.erase x).erase y)
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hne hsum0
        rcases Finset.eq_empty_or_nonempty (B ∩ T) with hemp | ⟨x₀, hx₀⟩
        · rw [hemp]; simp
        · have hx₀2 : x₀ + x₀ = s := hdouble x₀ hx₀
          have hsub_inv : ((B ∩ T).erase x₀).image (fun x => x - x₀) ⊆
              Finset.univ.filter (fun z : G => z + z = 0 ∧ z ≠ 0) := by
            intro z hz_mem
            obtain ⟨x, hx_er, rfl⟩ := Finset.mem_image.mp hz_mem
            obtain ⟨hne_x, hx_in⟩ := Finset.mem_erase.mp hx_er
            have hx2 : x + x = s := hdouble x hx_in
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, sub_ne_zero.mpr hne_x⟩
            calc (x - x₀) + (x - x₀) = (x + x) - (x₀ + x₀) := sub_add_sub_comm x x₀ x x₀
              _ = s - s := by rw [hx2, hx₀2]
              _ = 0 := sub_self s
          have hcard_er : ((B ∩ T).erase x₀).card ≤ 1 := by
            calc ((B ∩ T).erase x₀).card
                = (((B ∩ T).erase x₀).image (fun x => x - x₀)).card :=
                  (Finset.card_image_of_injective _ (fun a b h => by
                    have := congrArg (· + x₀) h; simpa only [sub_add_cancel] using this)).symm
              _ ≤ (Finset.univ.filter (fun z : G => z + z = 0 ∧ z ≠ 0)).card :=
                  Finset.card_le_card hsub_inv
              _ ≤ 1 := hG
          rw [Finset.card_erase_of_mem hx₀] at hcard_er
          have hpos : 1 ≤ (B ∩ T).card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
          omega
    have hsub_all : insert s (B ∪ T) ⊆ sigmaStar B :=
      Finset.insert_subset hs_mem (Finset.union_subset hB_sub hT_sub)
    have hs_notU : s ∉ B ∪ T := by
      rw [Finset.mem_union]; push Not; exact ⟨hs_notB, hs_notT⟩
    have hcard_all : (insert s (B ∪ T)).card ≤ (sigmaStar B).card := Finset.card_le_card hsub_all
    rw [Finset.card_insert_of_notMem hs_notU] at hcard_all
    have hu := Finset.card_union_add_card_inter B T
    rw [hBn, hTcard] at hu
    simp only [sigmaStarMin, show ¬ n ≤ 1 by omega, ↓reduceIte]
    omega
private lemma card_le_half_of_zeroSumFree {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : AlmostOddTorsion G) {B : Finset G} (hz : ZeroSumFree B) :
    2 * B.card ≤ Fintype.card G := by
  have h1 : (B ∩ B.image (-·)).card ≤ 1 := by
    calc (B ∩ B.image (-·)).card
        ≤ (Finset.univ.filter fun x : G => x + x = 0 ∧ x ≠ 0).card := by
          apply Finset.card_le_card
          intro x hx; rw [Finset.mem_inter] at hx
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx.2
          have hx0 : x ≠ 0 := fun h => hz.zero_notMem (h ▸ hx.1)
          have hxx : x = -x := by
            by_contra hne
            have hnx : -x ∉ B := hz.neg_notMem_of_ne hx.1 hne
            have hy_eq : y = -x := by rw [← hyx, neg_neg]
            exact hnx (hy_eq ▸ hy)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hx0⟩
          calc x + x = x + (-x) := by nth_rw 2 [hxx]
            _ = 0 := add_neg_cancel x
      _ ≤ 1 := hG
  have h2 : (B ∪ B.image (-·)).card ≤ Fintype.card G - 1 := by
    have hsub : B ∪ B.image (-·) ⊆ Finset.univ.erase 0 := by
      intro x hx; rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      rcases Finset.mem_union.mp hx with h0 | h0
      · exact hz.zero_notMem h0
      · obtain ⟨y, hy, hy0⟩ := Finset.mem_image.mp h0
        exact hz.zero_notMem ((neg_eq_zero.mp hy0) ▸ hy)
    calc (B ∪ B.image (-·)).card ≤ (Finset.univ.erase (0 : G)).card := Finset.card_le_card hsub
      _ = Fintype.card G - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have h3 := Finset.card_union_add_card_inter B (B.image (-·))
  rw [Finset.card_image_of_injective _ neg_injective] at h3
  have hGpos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  omega

/-! #### Hamidoune's 20-line atom theorem for symmetric generating sets -/
private lemma card_add_submodular {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y C : Finset G) :
    ((X ∪ Y) + C).card + ((X ∩ Y) + C).card ≤ (X + C).card + (Y + C).card := by
  have hu : (X ∪ Y) + C = (X + C) ∪ (Y + C) := Finset.union_add
  have hi : (X ∩ Y) + C ⊆ (X + C) ∩ (Y + C) := by
    intro z hz
    obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.mp hz
    rw [Finset.mem_inter] at ha ⊢
    exact ⟨Finset.mem_add.mpr ⟨a, ha.1, c, hc, rfl⟩, Finset.mem_add.mpr ⟨a, ha.2, c, hc, rfl⟩⟩
  rw [hu, ← Finset.card_union_add_card_inter (X + C) (Y + C)]; exact Nat.add_le_add_left (Finset.card_le_card hi) _
private lemma card_le_card_add_of_zero_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X C : Finset G} (h0 : (0 : G) ∈ C) : X.card ≤ (X + C).card :=
  Finset.card_le_card (fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, h0, add_zero x⟩)
private lemma hamidoune_symm_growth {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C : Finset G} (h0C : (0 : G) ∈ C) (hsym : ∀ c ∈ C, -c ∈ C)
    (hgen : AddSubgroup.closure (C : Set G) = ⊤)
    {S : Finset G} (hSne : S.Nonempty) (hSnu : S + C ≠ Finset.univ) :
    2 * C.card ≤ 3 * ((S + C).card - S.card) := by
  let ℱ : Finset (Finset G) := Finset.univ.filter (fun X : Finset G => X.Nonempty ∧ X + C ≠ Finset.univ)
  have hSmem : S ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hSnu⟩
  let f : Finset G → ℕ := fun X => (X + C).card - X.card
  obtain ⟨X₀, hX₀, hmin_f⟩ := Finset.exists_min_image ℱ f ⟨S, hSmem⟩
  let m : ℕ := f X₀
  let ℱm : Finset (Finset G) := ℱ.filter (fun X => f X = m)
  obtain ⟨X, hXm, hmin_c⟩ := Finset.exists_min_image ℱm Finset.card
    ⟨X₀, Finset.mem_filter.mpr ⟨hX₀, rfl⟩⟩
  have hXF : X ∈ ℱ := (Finset.mem_filter.mp hXm).1
  have hfX : f X = m := (Finset.mem_filter.mp hXm).2
  have hXne : X.Nonempty := (Finset.mem_filter.mp hXF).2.1
  have hXnu : X + C ≠ Finset.univ := (Finset.mem_filter.mp hXF).2.2
  have hXleXC : X.card ≤ (X + C).card := card_le_card_add_of_zero_mem h0C
  let Y : Finset G := (X + C)ᶜ
  have hYne : Y.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hYe
    exact hXnu (by simpa [Y] using hYe)
  have hYCsub : Y + C ⊆ Xᶜ := by
    intro z hz
    obtain ⟨y, hy, c, hc, rfl⟩ := Finset.mem_add.mp hz
    rw [Finset.mem_compl] at hy ⊢
    intro hycX
    apply hy
    exact Finset.mem_add.mpr ⟨y + c, hycX, -c, hsym c hc, by simp⟩
  have hYCnu : Y + C ≠ Finset.univ := by
    intro hall
    obtain ⟨x, hx⟩ := hXne
    have : x ∈ Xᶜ := hYCsub (hall.symm ▸ Finset.mem_univ x)
    exact (Finset.mem_compl.mp this) hx
  have hYF : Y ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYne, hYCnu⟩
  have hYleYC : Y.card ≤ (Y + C).card := card_le_card_add_of_zero_mem h0C
  have hfY_le : f Y ≤ m := by
    have h1 : (Y + C).card ≤ Xᶜ.card := Finset.card_le_card hYCsub
    have h2 : Xᶜ.card = Fintype.card G - X.card := by rw [Finset.card_compl]
    have h3 : Y.card = Fintype.card G - (X + C).card := by rw [Finset.card_compl]
    have h4 : (X + C).card ≤ Fintype.card G := Finset.card_le_univ _
    have h5 : m = (X + C).card - X.card := hfX.symm
    change (Y + C).card - Y.card ≤ m
    omega
  have hfY_eq : f Y = m := le_antisymm hfY_le (hmin_f Y hYF)
  have hXleY : X.card ≤ Y.card := hmin_c Y (Finset.mem_filter.mpr ⟨hYF, hfY_eq⟩)
  have h2Xm : 2 * X.card + m ≤ Fintype.card G := by
    have h3 : Y.card = Fintype.card G - (X + C).card := by rw [Finset.card_compl]
    have h4 : (X + C).card ≤ Fintype.card G := Finset.card_le_univ _
    have h5 : m = (X + C).card - X.card := hfX.symm
    omega
  have hatom : ∀ g : G, (X ∩ X.image (· + g)).Nonempty → X.image (· + g) = X := by
    intro g hinter
    by_contra hne
    let Xg : Finset G := X.image (· + g)
    have hXgcard : Xg.card = X.card := Finset.card_image_of_injective _ (add_left_injective g)
    have hXgC : Xg + C = (X + C).image (· + g) := by
      ext z
      simp only [Xg, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, c, hc, rfl⟩
        exact ⟨x + c, ⟨x, hx, c, hc, rfl⟩, by rw [add_assoc, add_comm c g, ← add_assoc]⟩
      · rintro ⟨_, ⟨x, hx, c, hc, rfl⟩, rfl⟩
        exact ⟨x + g, ⟨x, hx, rfl⟩, c, hc, by rw [add_assoc, add_comm g c, ← add_assoc]⟩
    have hXgCcard : (Xg + C).card = (X + C).card := by
      rw [hXgC, Finset.card_image_of_injective _ (add_left_injective g)]
    have hfXg : f Xg = m := by
      change (Xg + C).card - Xg.card = m
      rw [hXgCcard, hXgcard]; exact hfX
    have hIlt : (X ∩ Xg).card < X.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_left, fun heq => hne ?_⟩
      have hsub : X ⊆ Xg := heq ▸ Finset.inter_subset_right
      exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hXgcard)).symm
    have hICnu : (X ∩ Xg) + C ≠ Finset.univ := by
      intro hall
      have hsub : (X ∩ Xg) + C ⊆ X + C := Finset.add_subset_add_right Finset.inter_subset_left
      exact hXnu (Finset.eq_univ_iff_forall.mpr fun z => hsub (hall.symm ▸ Finset.mem_univ z))
    have hIF : X ∩ Xg ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinter, hICnu⟩
    have hfI_gt : m < f (X ∩ Xg) := by
      have hge := hmin_f (X ∩ Xg) hIF
      by_contra hle
      have heq : f (X ∩ Xg) = m := le_antisymm (not_lt.mp hle) hge
      have hcle := hmin_c (X ∩ Xg) (Finset.mem_filter.mpr ⟨hIF, heq⟩)
      omega
    have hsubm := card_add_submodular X Xg C
    have hcardUI := Finset.card_union_add_card_inter X Xg
    have hUleUC : (X ∪ Xg).card ≤ ((X ∪ Xg) + C).card := card_le_card_add_of_zero_mem h0C
    have hIleIC : (X ∩ Xg).card ≤ ((X ∩ Xg) + C).card := card_le_card_add_of_zero_mem h0C
    have hfU_lt : f (X ∪ Xg) < m := by
      change ((X ∪ Xg) + C).card - (X ∪ Xg).card < m
      change m < ((X ∩ Xg) + C).card - (X ∩ Xg).card at hfI_gt
      have hm1 : m = (X + C).card - X.card := hfX.symm
      omega
    have hUcard : (X ∪ Xg).card ≤ 2 * X.card - 1 := by
      have hpos : 1 ≤ (X ∩ Xg).card := Finset.card_pos.mpr hinter
      omega
    have hUCcard : ((X ∪ Xg) + C).card < Fintype.card G := by
      change ((X ∪ Xg) + C).card - (X ∪ Xg).card < m at hfU_lt
      omega
    have hUCnu : (X ∪ Xg) + C ≠ Finset.univ := by
      intro hall; rw [hall, Finset.card_univ] at hUCcard
      exact lt_irrefl _ hUCcard
    have hUF : X ∪ Xg ∈ ℱ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXne.mono Finset.subset_union_left, hUCnu⟩
    exact not_lt.mpr (hmin_f (X ∪ Xg) hUF) hfU_lt
  obtain ⟨x₀, hx₀⟩ := hXne
  let Hset : Finset G := X.image (· - x₀)
  have h0H : (0 : G) ∈ Hset := Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩
  have hH_sub_closed : ∀ a ∈ Hset, ∀ b ∈ Hset, a - b ∈ Hset := by
    intro a ha b hb
    obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hb
    have hinter : (X ∩ X.image (· + (xa - xb))).Nonempty :=
      ⟨xa, Finset.mem_inter.mpr ⟨hxa, Finset.mem_image.mpr ⟨xb, hxb, by simp⟩⟩⟩
    have heq := hatom (xa - xb) hinter
    have hmem : x₀ + (xa - xb) ∈ X := heq ▸ Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩
    refine Finset.mem_image.mpr ⟨x₀ + (xa - xb), hmem, ?_⟩
    simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  let H : AddSubgroup G :=
    { carrier := (Hset : Set G)
      zero_mem' := h0H
      add_mem' := by
        intro a b ha hb
        have hnb : -b ∈ Hset := by simpa using hH_sub_closed 0 h0H b hb
        simpa [sub_neg_eq_add] using hH_sub_closed a ha (-b) hnb
      neg_mem' := fun {a} ha => by simpa using hH_sub_closed 0 h0H a ha }
  have hHC_eq : (Hset + C).card = (X + C).card := by
    have heq : Hset + C = (X + C).image (· - x₀) := by
      ext z
      simp only [Hset, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, c, hc, rfl⟩
        exact ⟨x + c, ⟨x, hx, c, hc, rfl⟩, by rw [sub_add_eq_add_sub]⟩
      · rintro ⟨_, ⟨x, hx, c, hc, rfl⟩, rfl⟩
        exact ⟨x - x₀, ⟨x, hx, rfl⟩, c, hc, by rw [sub_add_eq_add_sub]⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => sub_left_injective h)]
  have hHcard : Hset.card = X.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_injective h)
  have hHCnu : Hset + C ≠ Finset.univ := by
    intro hall
    have : (X + C).card = Fintype.card G := by rw [← hHC_eq, hall, Finset.card_univ]
    exact hXnu (Finset.eq_univ_of_card _ this)
  classical
  let q := QuotientAddGroup.mk' H
  let Q : Finset (G ⧸ H) := (Hset + C).image q
  have hHC_union : ∀ z : G, z ∈ Hset + C ↔ q z ∈ Q := by
    intro z
    constructor
    · exact fun hz => Finset.mem_image_of_mem q hz
    · intro hqz
      obtain ⟨w, hw, hqw⟩ := Finset.mem_image.mp hqz
      have hdiff : z - w ∈ H := by
        have h1 : (z : G ⧸ H) = (w : G ⧸ H) := hqw.symm
        rw [QuotientAddGroup.eq] at h1
        have h3 : -(-z + w) ∈ H := H.neg_mem h1
        simpa [sub_eq_add_neg, add_comm] using h3
      obtain ⟨h, hh, c, hc, rfl⟩ := Finset.mem_add.mp hw
      have hzh : (z - (h + c)) + h ∈ Hset := H.add_mem hdiff hh
      exact Finset.mem_add.mpr ⟨(z - (h + c)) + h, hzh, c, hc, by
        simp [sub_eq_add_neg, add_comm, add_left_comm]⟩
  have hHC_card_eq : (Hset + C).card = Q.card * Hset.card := by
    have hfib : (Hset + C).card = ∑ coset ∈ Q, ((Hset + C).filter (fun z => q z = coset)).card :=
      Finset.card_eq_sum_card_fiberwise (fun z hz => (hHC_union z).mp hz)
    rw [hfib]
    have hconst : ∀ coset ∈ Q, ((Hset + C).filter (fun z => q z = coset)).card = Hset.card := by
      intro coset hcoset
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hcoset
      apply Finset.card_bij (fun z _ => z - w)
      · intro z hz
        rw [Finset.mem_filter] at hz
        have h1 : (z : G ⧸ H) = (w : G ⧸ H) := hz.2
        rw [QuotientAddGroup.eq] at h1
        have h2 : -(-z + w) ∈ H := H.neg_mem h1
        have h3 : z - w ∈ H := by simpa [sub_eq_add_neg, add_comm] using h2
        exact h3
      · intro z₁ _ z₂ _ heq; exact sub_left_injective heq
      · intro h hh
        have hqeq : q (h + w) = q w := by
          change (↑(h + w) : G ⧸ H) = (↑w : G ⧸ H)
          rw [QuotientAddGroup.eq]
          have : -(h + w) + w = -h := by
            rw [neg_add, add_assoc, neg_add_cancel, add_zero]
          rw [this]; exact H.neg_mem hh
        refine ⟨h + w, Finset.mem_filter.mpr ⟨?_, hqeq⟩, add_sub_cancel_right h w⟩
        rw [hHC_union, hqeq]; exact Finset.mem_image_of_mem q hw
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hQ0 : q 0 ∈ Q := Finset.mem_image_of_mem q (Finset.mem_add.mpr ⟨0, h0H, 0, h0C, add_zero 0⟩)
  have hQge1 : 1 ≤ Q.card := Finset.card_pos.mpr ⟨q 0, hQ0⟩
  have hQne1 : Q.card ≠ 1 := by
    intro hQ1
    have hQeq : Q = {q 0} := Finset.card_eq_one.mp hQ1 |>.elim fun u hu => by
      have : q 0 ∈ ({u} : Finset (G ⧸ H)) := hu ▸ hQ0
      rw [Finset.mem_singleton.mp this]; exact hu
    have hCsubH : (C : Set G) ⊆ (H : Set G) := by
      intro c hc
      have hqc : q c ∈ Q := Finset.mem_image_of_mem q
        (Finset.mem_add.mpr ⟨0, h0H, c, hc, zero_add c⟩)
      rw [hQeq, Finset.mem_singleton] at hqc; exact (QuotientAddGroup.eq_zero_iff c).mp hqc
    have htop : (H : Set G) = Set.univ := by
      have hle : AddSubgroup.closure (C : Set G) ≤ H := (AddSubgroup.closure_le H).mpr hCsubH
      rw [hgen, top_le_iff] at hle
      simp [hle]
    apply hHCnu
    ext z
    simp only [Finset.mem_univ, iff_true]
    have hzH : z ∈ Hset := by
      change z ∈ (H : Set G)
      rw [htop]; trivial
    exact Finset.mem_add.mpr ⟨z, hzH, 0, h0C, add_zero z⟩
  have hQne2 : Q.card ≠ 2 := by
    intro hQ2
    obtain ⟨u, v, huv, hQeq⟩ := Finset.card_eq_two.mp hQ2
    have hq0uv : q 0 = u ∨ q 0 = v := by
      have : q 0 ∈ ({u, v} : Finset (G ⧸ H)) := hQeq ▸ hQ0
      simpa using this
    obtain ⟨a, haQ, ha0⟩ : ∃ a : G ⧸ H, Q = {q 0, a} ∧ a ≠ q 0 := by
      rcases hq0uv with rfl | rfl
      · exact ⟨v, hQeq, huv.symm⟩
      · exact ⟨u, by rw [hQeq, Finset.pair_comm], huv⟩
    have hQneg : ∀ w ∈ Q, -w ∈ Q := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨h, hh, c, hc, rfl⟩ := Finset.mem_add.mp hz
      have hneg_mem : -(h + c) ∈ Hset + C := by
        rw [neg_add]; exact Finset.mem_add.mpr ⟨-h, H.neg_mem hh, -c, hsym c hc, rfl⟩
      have : -q (h + c) = q (-(h + c)) := (map_neg q (h + c)).symm
      rw [this]; exact Finset.mem_image_of_mem q hneg_mem
    have hneg_a : -a = a := by
      have hmem : -a ∈ ({q 0, a} : Finset (G ⧸ H)) := haQ ▸ hQneg a (by rw [haQ]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1
      · exfalso; apply ha0
        have : q 0 = 0 := map_zero q
        rw [this] at h0 ⊢; exact neg_eq_zero.mp h0
      · exact h1
    let K : AddSubgroup G :=
      { carrier := ((Hset + C : Finset G) : Set G)
        zero_mem' := Finset.mem_add.mpr ⟨0, h0H, 0, h0C, add_zero 0⟩
        add_mem' := by
          intro x y hx hy
          change x + y ∈ Hset + C
          rw [hHC_union]
          have hqx : q x ∈ ({q 0, a} : Finset (G ⧸ H)) := haQ ▸ (hHC_union x).mp hx
          have hqy : q y ∈ ({q 0, a} : Finset (G ⧸ H)) := haQ ▸ (hHC_union y).mp hy
          have hq0z : q 0 = 0 := map_zero q
          rw [map_add, haQ]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqx hqy ⊢
          rcases hqx with hx0 | hxa <;> rcases hqy with hy0 | hya
          · left; rw [hx0, hy0, hq0z, add_zero]
          · right; rw [hx0, hya, hq0z, zero_add]
          · right; rw [hxa, hy0, hq0z, add_zero]
          · left; rw [hxa, hya, hq0z]
            calc a + a = a + (-a) := by nth_rw 2 [← hneg_a]
              _ = 0 := add_neg_cancel a
        neg_mem' := by
          intro x hx
          change -x ∈ Hset + C
          rw [hHC_union, map_neg]; exact hQneg (q x) ((hHC_union x).mp hx) }
    have hCsubK : (C : Set G) ⊆ (K : Set G) := fun c hc =>
      Finset.mem_add.mpr ⟨0, h0H, c, hc, zero_add c⟩
    have hKtop : K = ⊤ := top_le_iff.mp (hgen ▸ (AddSubgroup.closure_le K).mpr hCsubK)
    apply hHCnu
    ext z
    simp only [Finset.mem_univ, iff_true]
    change z ∈ K
    rw [hKtop]; trivial
  have hQge3 : 3 ≤ Q.card := by omega
  have hC_le_HC : C.card ≤ (Hset + C).card :=
    Finset.card_le_card (fun c hc => Finset.mem_add.mpr ⟨0, h0H, c, hc, zero_add c⟩)
  have hm_eq : m = (Q.card - 1) * Hset.card := by
    rw [← hfX]
    change (X + C).card - X.card = (Q.card - 1) * Hset.card
    rw [← hHC_eq, ← hHcard, hHC_card_eq]
    cases hq : Q.card with
    | zero => omega
    | succ k => simp [Nat.add_mul]
  have hSge : m ≤ (S + C).card - S.card := hmin_f S hSmem
  have hkey : 2 * (Q.card * Hset.card) ≤ 3 * ((Q.card - 1) * Hset.card) := by
    have : 2 * Q.card ≤ 3 * (Q.card - 1) := by omega
    calc 2 * (Q.card * Hset.card) = (2 * Q.card) * Hset.card := by ring
      _ ≤ (3 * (Q.card - 1)) * Hset.card := Nat.mul_le_mul_right _ this
      _ = 3 * ((Q.card - 1) * Hset.card) := by ring
  omega
private def iterAdd {G : Type*} [AddCommGroup G] [DecidableEq G] (C : Finset G) : ℕ → Finset G
  | 0 => {0}
  | s + 1 => iterAdd C s + C
private lemma iterAdd_mono {G : Type*} [AddCommGroup G] [DecidableEq G] {C : Finset G}
    (h0C : (0 : G) ∈ C) (s : ℕ) : iterAdd C s ⊆ iterAdd C (s + 1) :=
  fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, h0C, add_zero x⟩
private lemma zero_mem_iterAdd {G : Type*} [AddCommGroup G] [DecidableEq G] {C : Finset G}
    (h0C : (0 : G) ∈ C) : ∀ s, (0 : G) ∈ iterAdd C s
  | 0 => Finset.mem_singleton_self 0
  | s + 1 => iterAdd_mono h0C s (zero_mem_iterAdd h0C s)
private lemma iterAdd_eq_univ_of_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C : Finset G} (h0C : (0 : G) ∈ C) (hsym : ∀ c ∈ C, -c ∈ C)
    (hgen : AddSubgroup.closure (C : Set G) = ⊤) {s : ℕ}
    (heq : iterAdd C (s + 1) = iterAdd C s) : iterAdd C s = Finset.univ := by
  by_contra hnu
  have h1 := hamidoune_symm_growth h0C hsym hgen ⟨0, zero_mem_iterAdd h0C s⟩
    (by change iterAdd C (s + 1) ≠ Finset.univ; rw [heq]; exact hnu)
  change 2 * C.card ≤ 3 * ((iterAdd C (s + 1)).card - (iterAdd C s).card) at h1
  rw [heq, Nat.sub_self, Nat.mul_zero] at h1
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨0, h0C⟩
  omega
private lemma exists_iterAdd_eq_univ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C : Finset G} (h0C : (0 : G) ∈ C) (hsym : ∀ c ∈ C, -c ∈ C)
    (hgen : AddSubgroup.closure (C : Set G) = ⊤) : ∃ s, iterAdd C s = Finset.univ := by
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ s, (iterAdd C s).card < (iterAdd C (s + 1)).card := by
    intro s
    have hsub := iterAdd_mono h0C s
    have hne : iterAdd C (s + 1) ≠ iterAdd C s := fun h => hnone s (iterAdd_eq_univ_of_eq h0C hsym hgen h)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
  have hge : ∀ s, s + 1 ≤ (iterAdd C s).card := by
    intro s
    induction s with
    | zero => simp [iterAdd]
    | succ s ih => have := hstrict s; omega
  have hbig := hge (Fintype.card G)
  have hle : (iterAdd C (Fintype.card G)).card ≤ Fintype.card G := Finset.card_le_univ _
  omega
private lemma card_iterAdd_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C : Finset G} (h0C : (0 : G) ∈ C) (hsym : ∀ c ∈ C, -c ∈ C)
    (hgen : AddSubgroup.closure (C : Set G) = ⊤) (_hC3 : 3 ≤ C.card) :
    ∀ s, iterAdd C s ≠ Finset.univ → 2 * C.card * s + 3 ≤ 3 * (iterAdd C s).card := by
  intro s
  induction s with
  | zero => intro _; simp [iterAdd]
  | succ s ih =>
    intro hnu
    have hnu_prev : iterAdd C s ≠ Finset.univ := by
      intro hall
      exact hnu (Finset.eq_univ_iff_forall.mpr fun z =>
        iterAdd_mono h0C s (hall.symm ▸ Finset.mem_univ z))
    have hih := ih hnu_prev
    have hgrow := hamidoune_symm_growth h0C hsym hgen ⟨0, zero_mem_iterAdd h0C s⟩ hnu
    have hle : (iterAdd C s).card ≤ (iterAdd C (s + 1)).card :=
      Finset.card_le_card (iterAdd_mono h0C s)
    change 2 * C.card ≤ 3 * ((iterAdd C (s + 1)).card - (iterAdd C s).card) at hgrow
    have hmul : 2 * C.card * (s + 1) = 2 * C.card * s + 2 * C.card := by ring
    omega

/-! #### Metric `rho S g = |(S + g) \ S|`, double-counting, and Abel summation -/
private def rho {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) (g : G) : ℕ :=
  (S.image (· + g) \ S).card
private lemma rho_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) :
    rho S 0 = 0 := by
  simp [rho]
private lemma card_inter_add_rho {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (g : G) : (S.image (· + g) ∩ S).card + rho S g = S.card := by
  unfold rho
  rw [add_comm, Finset.card_sdiff_add_card_inter,
      Finset.card_image_of_injective _ (add_left_injective g)]
private lemma rho_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) (g : G) :
    rho S (-g) = rho S g := by
  have h1 := card_inter_add_rho S g
  have h2 := card_inter_add_rho S (-g)
  have heq : (S.image (· + (-g)) ∩ S).card = (S.image (· + g) ∩ S).card := by
    apply Finset.card_bij (fun x _ => x + g)
    · intro x hx
      rw [Finset.mem_inter] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx.1
      exact ⟨Finset.mem_image.mpr ⟨y + (-g), hx.2, rfl⟩, by simpa using hy⟩
    · intro x₁ _ x₂ _ h; exact add_left_injective g h
    · intro x hx
      rw [Finset.mem_inter] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx.1
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨y + g, hx.2, by simp⟩, hy⟩, rfl⟩
  omega
private lemma rho_compl {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (g : G) : rho Sᶜ g = rho S g := by
  have hbij : (Sᶜ.image (· + g) \ Sᶜ).card = (S \ S.image (· + g)).card := by
    congr 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hygx⟩
      exact ⟨not_not.mp hygx, fun ⟨z, hz, hzg⟩ => hy (add_left_injective g hzg ▸ hz)⟩
    · rintro ⟨hxS, hnot⟩
      refine ⟨⟨x - g, fun h => hnot ⟨x - g, h, sub_add_cancel x g⟩, sub_add_cancel x g⟩,
        not_not.mpr hxS⟩
  have h1 : (S \ S.image (· + g)).card + (S ∩ S.image (· + g)).card = S.card :=
    Finset.card_sdiff_add_card_inter _ _
  have h2 := card_inter_add_rho S g
  rw [Finset.inter_comm] at h1
  unfold rho at hbij h2 ⊢; omega
private lemma rho_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (g h : G) : rho S (g + h) ≤ rho S g + rho S h := by
  unfold rho
  have hsub : S.image (· + (g + h)) \ S ⊆
      (S.image (· + (g + h)) \ S.image (· + h)) ∪ (S.image (· + h) \ S) := by
    intro x hx; rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases hxh : x ∈ S.image (· + h)
    · right; exact ⟨hxh, hx.2⟩
    · left; exact ⟨hx.1, hxh⟩
  have hcard1 : (S.image (· + (g + h)) \ S.image (· + h)).card = (S.image (· + g) \ S).card := by
    apply Finset.card_bij (fun x _ => x - h)
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx.1
      refine ⟨Finset.mem_image.mpr ⟨y, hy, by rw [← add_assoc, add_sub_cancel_right]⟩, fun hmem => ?_⟩
      apply hx.2
      exact Finset.mem_image.mpr ⟨y + (g + h) - h, hmem, sub_add_cancel _ h⟩
    · intro x₁ _ x₂ _ heq; exact sub_left_injective heq
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx.1
      refine ⟨y + (g + h), Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, fun hmem => ?_⟩,
        by rw [← add_assoc, add_sub_cancel_right]⟩
      obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hmem
      have : y + g = z := add_left_injective h (by simpa [add_assoc] using hzeq.symm)
      exact hx.2 (this ▸ hz)
  calc (S.image (· + (g + h)) \ S).card
      ≤ ((S.image (· + (g + h)) \ S.image (· + h)) ∪ (S.image (· + h) \ S)).card :=
        Finset.card_le_card hsub
    _ ≤ (S.image (· + (g + h)) \ S.image (· + h)).card + (S.image (· + h) \ S).card :=
        Finset.card_union_le _ _
    _ = (S.image (· + g) \ S).card + (S.image (· + h) \ S).card := by rw [hcard1]
private lemma rho_iterAdd_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S C : Finset G) (D : ℕ) (hC : ∀ c ∈ C, rho S c ≤ D) :
    ∀ s, ∀ g ∈ iterAdd C s, rho S g ≤ s * D := by
  intro s
  induction s with
  | zero =>
    intro g hg; rw [iterAdd, Finset.mem_singleton] at hg
    rw [hg, rho_zero]; simp
  | succ s ih =>
    intro g hg
    obtain ⟨x, hx, c, hc, rfl⟩ := Finset.mem_add.mp hg
    calc rho S (x + c) ≤ rho S x + rho S c := rho_add_le S x c
      _ ≤ s * D + D := Nat.add_le_add (ih x hx) (hC c hc)
      _ = (s + 1) * D := by ring
private lemma sum_inter_eq_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) : ∑ g : G, (S.image (· + g) ∩ S).card = S.card ^ 2 := by
  have h1 : ∀ g : G, (S.image (· + g) ∩ S).card =
      ∑ x ∈ S, if x - g ∈ S then 1 else 0 := by
    intro g; rw [Finset.sum_boole, Nat.cast_id]
    apply Finset.card_bij (fun x _ => x)
    · intro x hx
      rw [Finset.mem_inter] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx.1
      rw [Finset.mem_filter]
      exact ⟨hx.2, by simpa using hy⟩
    · intro _ _ _ _ h; exact h
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x - g, hx.2, sub_add_cancel x g⟩, hx.1⟩, rfl⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x ∈ S, (∑ g : G, if x - g ∈ S then 1 else 0) = S.card := by
    intro x _; rw [Finset.sum_boole, Nat.cast_id]
    apply Finset.card_bij (fun g _ => x - g)
    · intro g hg; exact (Finset.mem_filter.mp hg).2
    · intro g₁ _ g₂ _ h; exact sub_right_injective h
    · intro y hy
      exact ⟨x - y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, sub_sub_cancel x y⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, sq]
private lemma dc_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : AlmostOddTorsion G) {R U : Finset G} (hz : ZeroSumFree R)
    (hR2 : 2 ≤ R.card) {D : ℕ} (hD : ∀ r ∈ R, rho U r ≤ D) :
    2 * U.card * (R.card - 1) ≤ 2 * (R.card - 1) * D + U.card * (U.card - 1) := by
  let R' : Finset G := R.filter (fun r => r + r ≠ 0)
  have hR'card : R.card - 1 ≤ R'.card := by
    have hbad : (R.filter (fun r => r + r = 0)).card ≤ 1 := by
      calc (R.filter (fun r => r + r = 0)).card
          ≤ (Finset.univ.filter fun x : G => x + x = 0 ∧ x ≠ 0).card := by
            apply Finset.card_le_card
            intro x hx; rw [Finset.mem_filter] at hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2, fun h0 => hz.zero_notMem (h0 ▸ hx.1)⟩
        _ ≤ 1 := hG
    have hsplit : (R.filter (fun r => r + r = 0)).card + R'.card = R.card := by
      have hd : Disjoint (R.filter (fun r => r + r = 0)) R' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext x; simp only [R', Finset.mem_union, Finset.mem_filter]; tauto
    omega
  have hdisj1 : Disjoint R' (R'.image (-·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxf := Finset.mem_filter.mp hx1
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx2
    have hne : x ≠ -x := fun h => hxf.2 (by calc x + x = x + (-x) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel x)
    have hy_eq : y = -x := by rw [← hyx, neg_neg]
    exact hz.neg_notMem_of_ne hxf.1 hne (hy_eq ▸ (Finset.mem_filter.mp hy).1)
  have h0not : (0 : G) ∉ R' ∪ R'.image (-·) := by
    intro h0
    rcases Finset.mem_union.mp h0 with h | h
    · exact hz.zero_notMem (Finset.mem_filter.mp h).1
    · obtain ⟨y, hy, hy0⟩ := Finset.mem_image.mp h
      exact hz.zero_notMem ((neg_eq_zero.mp hy0) ▸ (Finset.mem_filter.mp hy).1)
  let T : Finset G := insert 0 (R' ∪ R'.image (-·))
  have hsum_le : ∑ g ∈ T, (U.image (· + g) ∩ U).card ≤ U.card ^ 2 := by
    rw [← sum_inter_eq_sq U]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_T : ∑ g ∈ T, (U.image (· + g) ∩ U).card =
      U.card + 2 * ∑ r ∈ R', (U.image (· + r) ∩ U).card := by
    rw [Finset.sum_insert h0not, Finset.sum_union hdisj1]
    have h0term : (U.image (· + (0 : G)) ∩ U).card = U.card := by simp
    have hneg : ∑ g ∈ R'.image (-·), (U.image (· + g) ∩ U).card =
        ∑ r ∈ R', (U.image (· + r) ∩ U).card := by
      rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
      apply Finset.sum_congr rfl
      intro r _
      have h1 := card_inter_add_rho U r
      have h2 := card_inter_add_rho U (-r)
      rw [rho_neg] at h2; omega
    rw [h0term, hneg]; ring
  have hsum_R' : R'.card * (U.card - D) ≤ ∑ r ∈ R', (U.image (· + r) ∩ U).card := by
    calc R'.card * (U.card - D) = ∑ _r ∈ R', (U.card - D) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ R', (U.image (· + r) ∩ U).card := by
          apply Finset.sum_le_sum
          intro r hr
          have h1 := card_inter_add_rho U r
          have h2 := hD r (Finset.mem_filter.mp hr).1
          omega
  by_cases hUD : U.card ≤ D
  · nlinarith
  · push Not at hUD
    have hsub_le : (R.card - 1) * (U.card - D) ≤ R'.card * (U.card - D) :=
      Nat.mul_le_mul_right _ hR'card
    have hstep : U.card + 2 * ((R.card - 1) * (U.card - D)) ≤ U.card ^ 2 := by omega
    have hstepZ : (U.card : ℤ) + 2 * (((R.card : ℤ) - 1) * ((U.card : ℤ) - (D : ℤ))) ≤
        (U.card : ℤ) ^ 2 := by
      zify at hstep
      have h1 : ((R.card - 1 : ℕ) : ℤ) = (R.card : ℤ) - 1 := by omega
      have h2 : ((U.card - D : ℕ) : ℤ) = (U.card : ℤ) - (D : ℤ) := by omega
      rw [h1, h2] at hstep; exact hstep
    zify
    have h1 : ((R.card - 1 : ℕ) : ℤ) = (R.card : ℤ) - 1 := by omega
    have h2 : ((U.card - 1 : ℕ) : ℤ) = (U.card : ℤ) - 1 := by omega
    rw [h1, h2]
    nlinarith
private lemma abel_sum_iterAdd {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U C : Finset G) (h0C : (0 : G) ∈ C) (D : ℕ) (hC : ∀ c ∈ C, rho U c ≤ D) :
    ∀ t : ℕ, t * D ≤ U.card →
      (iterAdd C t).card * (U.card - t * D) + D * ∑ s ∈ Finset.range t, (iterAdd C s).card ≤
      ∑ g ∈ iterAdd C t, (U.image (· + g) ∩ U).card := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [iterAdd, Finset.card_singleton, Nat.zero_mul, Nat.sub_zero, one_mul,
      Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, Finset.sum_singleton,
      Finset.image_id', Finset.inter_self, le_refl]
  | succ t ih =>
    intro htD
    have htD' : t * D ≤ U.card := by nlinarith
    have hih := ih htD'
    have hsub := iterAdd_mono h0C t
    have hsplit : ∑ g ∈ iterAdd C (t + 1), (U.image (· + g) ∩ U).card =
        ∑ g ∈ iterAdd C t, (U.image (· + g) ∩ U).card +
        ∑ g ∈ iterAdd C (t + 1) \ iterAdd C t, (U.image (· + g) ∩ U).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    have hshell : (iterAdd C (t + 1) \ iterAdd C t).card * (U.card - (t + 1) * D) ≤
        ∑ g ∈ iterAdd C (t + 1) \ iterAdd C t, (U.image (· + g) ∩ U).card := by
      calc (iterAdd C (t + 1) \ iterAdd C t).card * (U.card - (t + 1) * D)
          = ∑ _g ∈ iterAdd C (t + 1) \ iterAdd C t, (U.card - (t + 1) * D) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ g ∈ iterAdd C (t + 1) \ iterAdd C t, (U.image (· + g) ∩ U).card := by
              apply Finset.sum_le_sum
              intro g hg
              have hg' := (Finset.mem_sdiff.mp hg).1
              have hrho := rho_iterAdd_le U C D hC (t + 1) g hg'
              have hci := card_inter_add_rho U g
              omega
    have hcard_sdiff : (iterAdd C (t + 1) \ iterAdd C t).card + (iterAdd C t).card =
        (iterAdd C (t + 1)).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.sub_add_cancel (Finset.card_le_card hsub)]
    rw [Finset.sum_range_succ, mul_add, hsplit]
    have hle_diff : (iterAdd C t).card * (U.card - t * D) =
        (iterAdd C t).card * (U.card - (t + 1) * D) + D * (iterAdd C t).card := by
      have hmul : (t + 1) * D = t * D + D := by ring
      have : U.card - t * D = (U.card - (t + 1) * D) + D := by omega
      rw [this, mul_add, mul_comm (iterAdd C t).card D]
    have hcomb : (iterAdd C (t + 1)).card * (U.card - (t + 1) * D) =
        (iterAdd C t).card * (U.card - (t + 1) * D) +
        (iterAdd C (t + 1) \ iterAdd C t).card * (U.card - (t + 1) * D) := by
      rw [← hcard_sdiff, add_mul, add_comm]
    linarith
private lemma ka_alg_lt (R U D q rem : ℤ) (hR : 0 ≤ R) (hU : 0 < U) (hD : 0 < D)
    (hrem0 : 0 ≤ rem) (hremD : rem < D) (hUeq : q * D + rem = U) (_hq : 1 ≤ q)
    (h2 : (4 * R * q + 3) * rem + D * (2 * R * q * (q - 1) + 3 * q) ≤ 3 * U ^ 2) :
    6 * R * U ^ 2 ≤ D * (3 * U + R) ^ 2 := by
  have h1 : D * ((4 * R * q + 3) * rem + D * (2 * R * q * (q - 1) + 3 * q)) ≤
      3 * D * U ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 hD.le
    linarith
  have hrem_prod : 0 ≤ 2 * R * rem * (D - rem) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR) hrem0) (sub_nonneg.mpr hremD.le)
  have hpos3 : 0 ≤ 3 * D * (rem + D * q) := by
    have : 0 ≤ rem + D * q := by nlinarith
    exact mul_nonneg (mul_nonneg (by norm_num) hD.le) this
  have hid : D * ((4 * R * q + 3) * rem + D * (2 * R * q * (q - 1) + 3 * q)) -
      2 * R * U * (U - D) = 2 * R * rem * (D - rem) + 3 * D * (rem + D * q) := by
    rw [← hUeq]; ring
  have hkey : 2 * R * U * (U - D) ≤ 3 * D * U ^ 2 := by linarith
  have hlin : U * (2 * R * U) ≤ U * (D * (3 * U + 2 * R)) := by linarith
  have hlin' : 2 * R * U ≤ D * (3 * U + 2 * R) := le_of_mul_le_mul_left hlin hU
  have hmul : 3 * U * (2 * R * U) ≤ 3 * U * (D * (3 * U + 2 * R)) :=
    mul_le_mul_of_nonneg_left hlin' (by linarith)
  have hsqR : 0 ≤ D * R ^ 2 := mul_nonneg hD.le (sq_nonneg R)
  linarith
private lemma ka_alg_ge (R U D j : ℤ) (hR : 0 < R) (hD : 0 < D)
    (h1 : 6 * U * (U - j * D) + 2 * D * R * j * (j - 1) ≤ 3 * U ^ 2) :
    6 * R * U ^ 2 ≤ D * (3 * U + R) ^ 2 := by
  have hquad : 2 * R * (j * D) ^ 2 - 2 * D * (3 * U + R) * (j * D) + 3 * D * U ^ 2 ≤ 0 := by
    have hmul : D * (6 * U * (U - j * D) + 2 * D * R * j * (j - 1)) ≤ D * (3 * U ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hD.le
    linarith
  have hsq : 0 ≤ (2 * R * (j * D) - D * (3 * U + R)) ^ 2 := sq_nonneg _
  have hid : (2 * R * (j * D) - D * (3 * U + R)) ^ 2 -
      2 * R * (2 * R * (j * D) ^ 2 - 2 * D * (3 * U + R) * (j * D) + 3 * D * U ^ 2) =
      D * (D * (3 * U + R) ^ 2 - 6 * R * U ^ 2) := by ring
  have h2R : 2 * R * (2 * R * (j * D) ^ 2 - 2 * D * (3 * U + R) * (j * D) + 3 * D * U ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hquad
  have hDmul : 0 ≤ D * (D * (3 * U + R) ^ 2 - 6 * R * U ^ 2) := by linarith
  have hsub : 0 ≤ D * (3 * U + R) ^ 2 - 6 * R * U ^ 2 :=
    nonneg_of_mul_nonneg_right hDmul hD
  linarith
private lemma ka_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : AlmostOddTorsion G) {R U : Finset G} (hz : ZeroSumFree R)
    (hR2 : 2 ≤ R.card) (hgen : AddSubgroup.closure (R : Set G) = ⊤)
    (hU1 : 1 ≤ U.card) (hUhalf : 2 * U.card ≤ Fintype.card G)
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ r ∈ R, rho U r ≤ D) :
    6 * R.card * U.card ^ 2 ≤ D * (3 * U.card + R.card) ^ 2 := by
  by_cases hUD : U.card ≤ D
  · have h6 : 6 * R.card * U.card ≤ (3 * U.card + R.card) ^ 2 := by nlinarith only [sq_nonneg ((3 * U.card : ℤ) - R.card)]
    calc 6 * R.card * U.card ^ 2 = U.card * (6 * R.card * U.card) := by ring
      _ ≤ D * (3 * U.card + R.card) ^ 2 := Nat.mul_le_mul hUD h6
  · push Not at hUD
    let C : Finset G := insert 0 (R ∪ R.image (-·))
    have h0C : (0 : G) ∈ C := Finset.mem_insert_self 0 _
    have hsym : ∀ c ∈ C, -c ∈ C := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | h1
      · simpa using h0C
      · rcases Finset.mem_union.mp h1 with hR | hnegR
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hR))
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hnegR
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa using hr))
    have hgenC : AddSubgroup.closure (C : Set G) = ⊤ := by
      rw [eq_top_iff, ← hgen]
      apply AddSubgroup.closure_mono
      intro r hr; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hr)
    have hCcard : 2 * R.card ≤ C.card := by
      have h0not : (0 : G) ∉ R ∪ R.image (-·) := by
        intro h0
        rcases Finset.mem_union.mp h0 with h | h
        · exact hz.zero_notMem h
        · obtain ⟨r, hr, hr0⟩ := Finset.mem_image.mp h
          exact hz.zero_notMem ((neg_eq_zero.mp hr0) ▸ hr)
      have hinter : (R ∩ R.image (-·)).card ≤ 1 := by
        calc (R ∩ R.image (-·)).card
            ≤ (Finset.univ.filter fun x : G => x + x = 0 ∧ x ≠ 0).card := by
              apply Finset.card_le_card
              intro x hx; rw [Finset.mem_inter] at hx
              obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx.2
              have hx0 : x ≠ 0 := fun h => hz.zero_notMem (h ▸ hx.1)
              have hxx : x = -x := by
                by_contra hne
                have hy_eq : -x = y := by rw [← hyx, neg_neg]
                exact hz.neg_notMem_of_ne hx.1 hne (hy_eq ▸ hy)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
                by calc x + x = x + (-x) := by nth_rw 2 [hxx]
                  _ = 0 := add_neg_cancel x, hx0⟩
          _ ≤ 1 := hG
      have hu := Finset.card_union_add_card_inter R (R.image (-·))
      rw [Finset.card_image_of_injective _ neg_injective] at hu; rw [Finset.card_insert_of_notMem h0not]
      omega
    have hC3 : 3 ≤ C.card := by omega
    have hrhoC : ∀ c ∈ C, rho U c ≤ D := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | h1
      · rw [rho_zero]; omega
      · rcases Finset.mem_union.mp h1 with hR | hnegR
        · exact hD c hR
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hnegR
          rw [rho_neg]; exact hD r hr
    classical
    let j := Nat.find (exists_iterAdd_eq_univ h0C hsym hgenC)
    have hj_spec : iterAdd C j = Finset.univ := Nat.find_spec (exists_iterAdd_eq_univ h0C hsym hgenC)
    have hj_min : ∀ s < j, iterAdd C s ≠ Finset.univ := fun s hs =>
      Nat.find_min (exists_iterAdd_eq_univ h0C hsym hgenC) hs
    have hVge : ∀ s < j, 4 * R.card * s + 3 ≤ 3 * (iterAdd C s).card := by
      intro s hs
      have h1 := card_iterAdd_ge h0C hsym hgenC hC3 s (hj_min s hs)
      have h2 := Nat.mul_le_mul_right s hCcard
      linarith only [h1, h2]
    have hsum_lin : ∀ t ≤ j, 2 * R.card * t * (t - 1) + 3 * t ≤
        3 * ∑ s ∈ Finset.range t, (iterAdd C s).card := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := ih (Nat.le_of_succ_le ht)
        have h2 := hVge t (Nat.lt_of_succ_le ht)
        rw [Finset.sum_range_succ, mul_add]
        have htri : (2 * R.card * t + 2 * R.card * 1) * t =
            2 * R.card * t * (t - 1) + 4 * R.card * t := by
          cases t with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel]; ring
        have hsub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
        rw [hsub, htri]; omega
    let q := U.card / D
    let rem := U.card % D
    have hUeq : q * D + rem = U.card := by
      have := Nat.div_add_mod U.card D
      rw [mul_comm] at this; exact this
    have hrem : rem < D := Nat.mod_lt U.card (by omega)
    by_cases hqj : q < j
    · have habel := abel_sum_iterAdd U C h0C D hrhoC q (by omega)
      have hsum_le : ∑ g ∈ iterAdd C q, (U.image (· + g) ∩ U).card ≤ U.card ^ 2 := by
        rw [← sum_inter_eq_sq U]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hVq := hVge q hqj
      have hSsum := hsum_lin q (le_of_lt hqj)
      have h1 : 3 * ((iterAdd C q).card * rem) + 3 * (D * ∑ s ∈ Finset.range q, (iterAdd C s).card)
          ≤ 3 * U.card ^ 2 := by
        have hrem_eq : U.card - q * D = rem := by omega
        rw [hrem_eq] at habel; omega
      have h2 : (4 * R.card * q + 3) * rem + D * (2 * R.card * q * (q - 1) + 3 * q)
          ≤ 3 * U.card ^ 2 := by
        have ha : (4 * R.card * q + 3) * rem ≤ 3 * ((iterAdd C q).card * rem) := by
          have := Nat.mul_le_mul_right rem hVq; linarith only [this]
        have hb : D * (2 * R.card * q * (q - 1) + 3 * q) ≤
            3 * (D * ∑ s ∈ Finset.range q, (iterAdd C s).card) := by
          have := Nat.mul_le_mul_left D hSsum; linarith only [this]
        omega
      have hq1 : 1 ≤ q := Nat.div_pos (le_of_lt hUD) hD1
      have h2Z : (4 * (R.card : ℤ) * (q : ℤ) + 3) * (rem : ℤ) +
          (D : ℤ) * (2 * (R.card : ℤ) * (q : ℤ) * ((q : ℤ) - 1) + 3 * (q : ℤ)) ≤
          3 * (U.card : ℤ) ^ 2 := by
        have hqsub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        zify at h2
        rw [hqsub] at h2; exact h2
      have hgoalZ : 6 * (R.card : ℤ) * (U.card : ℤ) ^ 2 ≤
          (D : ℤ) * (3 * (U.card : ℤ) + (R.card : ℤ)) ^ 2 :=
        ka_alg_lt (R.card : ℤ) (U.card : ℤ) (D : ℤ) (q : ℤ) (rem : ℤ)
          (Nat.cast_nonneg _) (by exact_mod_cast hU1) (by exact_mod_cast hD1)
          (Nat.cast_nonneg _) (by exact_mod_cast hrem) (by exact_mod_cast hUeq)
          (by exact_mod_cast hq1) h2Z
      exact_mod_cast hgoalZ
    · push Not at hqj
      have hjD : j * D ≤ U.card := le_trans (Nat.mul_le_mul_right D hqj) (by omega)
      have habel := abel_sum_iterAdd U C h0C D hrhoC j hjD
      have hsum_eq : ∑ g ∈ iterAdd C j, (U.image (· + g) ∩ U).card = U.card ^ 2 := by
        rw [hj_spec, sum_inter_eq_sq U]
      rw [hsum_eq, hj_spec, Finset.card_univ] at habel
      have hSsum := hsum_lin j (le_refl j)
      have h1 : 3 * (Fintype.card G * (U.card - j * D)) +
          D * (2 * R.card * j * (j - 1) + 3 * j) ≤ 3 * U.card ^ 2 := by
        have hb : D * (2 * R.card * j * (j - 1) + 3 * j) ≤
            3 * (D * ∑ s ∈ Finset.range j, (iterAdd C s).card) := by
          have := Nat.mul_le_mul_left D hSsum; linarith only [this]
        omega
      have hj1 : 1 ≤ j := by
        by_contra hj0
        have : j = 0 := by omega
        rw [this, iterAdd] at hj_spec
        have hG1 : Fintype.card G = 1 := by
          rw [← Finset.card_univ, ← hj_spec, Finset.card_singleton]
        omega
      have h1Z : 6 * (U.card : ℤ) * ((U.card : ℤ) - (j : ℤ) * (D : ℤ)) +
          2 * (D : ℤ) * (R.card : ℤ) * (j : ℤ) * ((j : ℤ) - 1) ≤ 3 * (U.card : ℤ) ^ 2 := by
        have h2U : 2 * U.card * (U.card - j * D) ≤ Fintype.card G * (U.card - j * D) :=
          Nat.mul_le_mul_right _ hUhalf
        have hsub1 : ((U.card - j * D : ℕ) : ℤ) = (U.card : ℤ) - (j : ℤ) * (D : ℤ) := by omega
        have hsub2 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        have h3 : 6 * (U.card * (U.card - j * D)) = 3 * (2 * U.card * (U.card - j * D)) := by ring
        have h4 : D * (2 * R.card * j * (j - 1)) ≤ D * (2 * R.card * j * (j - 1) + 3 * j) :=
          Nat.mul_le_mul_left D (by omega)
        have hle : 6 * (U.card * (U.card - j * D)) + D * (2 * R.card * j * (j - 1)) ≤ 3 * U.card ^ 2 := by
          omega
        zify at hle
        rw [hsub1, hsub2] at hle; linarith
      have hgoalZ : 6 * (R.card : ℤ) * (U.card : ℤ) ^ 2 ≤
          (D : ℤ) * (3 * (U.card : ℤ) + (R.card : ℤ)) ^ 2 :=
        ka_alg_ge (R.card : ℤ) (U.card : ℤ) (D : ℤ) (j : ℤ)
          (by exact_mod_cast (by omega : 0 < R.card)) (by exact_mod_cast hD1) h1Z
      exact_mod_cast hgoalZ

/-! #### Monotone increment function `fMono` and deterministic `L` / `W` sequences -/
private def dcInc (u R : ℕ) : ℕ :=
  if R ≤ 1 then 1
  else
    let num := 2 * u * (R - 1) - u * (u - 1)
    if num = 0 then 0 else (num + 2 * (R - 1) - 1) / (2 * (R - 1))
private def kaInc (u R : ℕ) : ℕ :=
  let num := 6 * R * u * u
  let den := (3 * u + R) * (3 * u + R)
  if den = 0 then 0 else (num + den - 1) / den
private def fMono (u R : ℕ) : ℕ :=
  let plat := (43 * R) / 100
  if u ≤ R then min (dcInc u R) plat else max plat (kaInc u R)
private lemma div_ceil_le_of_mul_le {a b c : ℕ} (hb : 0 < b) (h : a ≤ b * c) :
    (a + b - 1) / b ≤ c := by
  have : a + b - 1 < (c + 1) * b := by
    have hmul : (c + 1) * b = b * c + b := by ring
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr this)
private lemma dcInc_le_of_bound {u R D : ℕ} (hR : 2 ≤ R)
    (h : 2 * u * (R - 1) ≤ 2 * (R - 1) * D + u * (u - 1)) : dcInc u R ≤ D := by
  unfold dcInc
  simp only [show ¬(R ≤ 1) by omega, ↓reduceIte]
  split_ifs with h0
  · exact Nat.zero_le D
  · exact div_ceil_le_of_mul_le (by omega) (by omega)
private lemma kaInc_le_of_bound {u R D : ℕ} (hR : 2 ≤ R)
    (h : 6 * R * u ^ 2 ≤ D * (3 * u + R) ^ 2) : kaInc u R ≤ D := by
  unfold kaInc
  dsimp only
  have hden : 0 < (3 * u + R) * (3 * u + R) := Nat.mul_pos (by omega) (by omega)
  simp only [show ¬((3 * u + R) * (3 * u + R) = 0) by omega, ↓reduceIte]
  exact div_ceil_le_of_mul_le hden (by nlinarith only [h])
private lemma plat_le_max_dc_ka {u R : ℕ} (hR : 13 ≤ R) (hu : R ≤ u) :
    (43 * R) / 100 ≤ max (dcInc u R) (kaInc u R) := by
  by_cases h136 : 100 * u ≤ 136 * R
  · apply le_trans _ (le_max_left _ _)
    unfold dcInc
    simp only [show ¬(R ≤ 1) by omega, ↓reduceIte]
    have hu_le : u * (u - 1) < 2 * u * (R - 1) := by
      have : u - 1 < 2 * (R - 1) := by omega
      have hu_pos : 0 < u := by omega
      calc u * (u - 1) < u * (2 * (R - 1)) := Nat.mul_lt_mul_of_pos_left this hu_pos
        _ = 2 * u * (R - 1) := by ring
    have hnum_pos : 0 < 2 * u * (R - 1) - u * (u - 1) := Nat.sub_pos_of_lt hu_le
    simp only [show ¬(2 * u * (R - 1) - u * (u - 1) = 0) by omega, ↓reduceIte]
    have hge : 2 * (R - 1) * ((43 * R) / 100) ≤
        2 * u * (R - 1) - u * (u - 1) + 2 * (R - 1) - 1 := by
      have hdiv : 100 * ((43 * R) / 100) ≤ 43 * R := Nat.mul_div_le (43 * R) 100
      have hprod : (100 * (u : ℤ) - 100 * (R : ℤ)) * (136 * (R : ℤ) - 100 * (u : ℤ)) ≥ 0 :=
        mul_nonneg (by omega) (by omega)
      have hstepZ : (8600 : ℤ) * (R : ℤ) * ((R : ℤ) - 1) ≤
          10000 * (2 * (u : ℤ) * ((R : ℤ) - 1) - (u : ℤ) * ((u : ℤ) - 1) + 2 * ((R : ℤ) - 1) - 1) := by
        have hRZ : (13 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
        have huZ : (R : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
        have h136Z : 100 * (u : ℤ) ≤ 136 * (R : ℤ) := by exact_mod_cast h136
        nlinarith only [hprod, hRZ, huZ, h136Z]
      zify
      have hs1 : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
      have hs2 : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
      have hs3 : ((2 * u * (R - 1) - u * (u - 1) + 2 * (R - 1) - 1 : ℕ) : ℤ) =
          2 * (u : ℤ) * ((R : ℤ) - 1) - (u : ℤ) * ((u : ℤ) - 1) + 2 * ((R : ℤ) - 1) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * u * (R - 1) - u * (u - 1) + 2 * (R - 1))]
        push_cast; rw [Nat.cast_sub (le_of_lt hu_le)]; push_cast; rw [hs1, hs2]
      rw [hs1, hs3]
      have hdivZ : 100 * (43 * (R : ℤ) / 100) ≤ 43 * (R : ℤ) := by omega
      have hRZ : (13 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
      nlinarith only [hstepZ, hdivZ, hRZ]
    have hden_pos : 0 < 2 * (R - 1) := by omega
    exact (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hge)
  · push Not at h136
    apply le_trans _ (le_max_right _ _)
    unfold kaInc
    dsimp only
    have hden_pos : 0 < (3 * u + R) * (3 * u + R) := Nat.mul_pos (by omega) (by omega)
    simp only [show ¬((3 * u + R) * (3 * u + R) = 0) by omega, ↓reduceIte]
    have hge : ((43 * R) / 100) * ((3 * u + R) * (3 * u + R)) ≤ 6 * R * u * u := by
      have hdiv : 100 * ((43 * R) / 100) ≤ 43 * R := Nat.mul_div_le (43 * R) 100
      have hpoly : 43 * ((3 * u + R) * (3 * u + R)) ≤ 600 * u * u := by
        have h1 : (100 * u - 136 * R : ℤ) ≥ 0 := by omega
        have h2 : (43 : ℤ) * ((3 * (u : ℤ) + (R : ℤ)) * (3 * (u : ℤ) + (R : ℤ))) ≤
            600 * (u : ℤ) * (u : ℤ) := by nlinarith only [h1, Nat.cast_nonneg (α := ℤ) R, Nat.cast_nonneg (α := ℤ) u]
        exact_mod_cast h2
      nlinarith only [hdiv, hpoly]
    exact (Nat.le_div_iff_mul_le hden_pos).mpr (by omega)
private lemma fMono_le_max_dc_ka {u R : ℕ} (hR : 13 ≤ R) :
    fMono u R ≤ max (dcInc u R) (kaInc u R) := by
  unfold fMono
  dsimp only
  split_ifs with hu
  · exact le_trans (min_le_left _ _) (le_max_left _ _)
  · exact max_le (plat_le_max_dc_ka hR (by omega)) (le_max_right _ _)
private lemma dcInc_mono {u₁ u₂ R : ℕ} (hR : 2 ≤ R) (h12 : u₁ ≤ u₂) (hu₂ : u₂ ≤ R) :
    dcInc u₁ R ≤ dcInc u₂ R := by
  unfold dcInc
  simp only [show ¬(R ≤ 1) by omega, ↓reduceIte]
  have hnum : 2 * u₁ * (R - 1) - u₁ * (u₁ - 1) ≤ 2 * u₂ * (R - 1) - u₂ * (u₂ - 1) := by
    have hle1 : u₁ * (u₁ - 1) ≤ 2 * u₁ * (R - 1) :=
      calc u₁ * (u₁ - 1) ≤ u₁ * (2 * (R - 1)) := Nat.mul_le_mul_left u₁ (by omega)
        _ = 2 * u₁ * (R - 1) := by ring
    have hle2 : u₂ * (u₂ - 1) ≤ 2 * u₂ * (R - 1) :=
      calc u₂ * (u₂ - 1) ≤ u₂ * (2 * (R - 1)) := Nat.mul_le_mul_left u₂ (by omega)
        _ = 2 * u₂ * (R - 1) := by ring
    zify [hle1, hle2]
    have hsR : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
    rw [hsR]
    rcases Nat.eq_zero_or_pos u₁ with rfl | hu₁pos
    · rcases Nat.eq_zero_or_pos u₂ with rfl | hu₂pos
      · simp
      · have hs2 : ((u₂ - 1 : ℕ) : ℤ) = (u₂ : ℤ) - 1 := by omega
        rw [hs2]; simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
        have hRZ : (2 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
        have hu2Z : (u₂ : ℤ) ≤ (R : ℤ) := by exact_mod_cast hu₂
        have hu2p : (1 : ℤ) ≤ (u₂ : ℤ) := by exact_mod_cast hu₂pos
        nlinarith only [hRZ, hu2Z, hu2p]
    · have hs1 : ((u₁ - 1 : ℕ) : ℤ) = (u₁ : ℤ) - 1 := by omega
      have hs2 : ((u₂ - 1 : ℕ) : ℤ) = (u₂ : ℤ) - 1 := by omega
      rw [hs1, hs2]
      have hfac : (2 * (u₂ : ℤ) * ((R : ℤ) - 1) - (u₂ : ℤ) * ((u₂ : ℤ) - 1)) -
          (2 * (u₁ : ℤ) * ((R : ℤ) - 1) - (u₁ : ℤ) * ((u₁ : ℤ) - 1)) =
          ((u₂ : ℤ) - (u₁ : ℤ)) * (2 * (R : ℤ) - 1 - (u₁ : ℤ) - (u₂ : ℤ)) := by ring
      have hpos : 0 ≤ ((u₂ : ℤ) - (u₁ : ℤ)) * (2 * (R : ℤ) - 1 - (u₁ : ℤ) - (u₂ : ℤ)) := by
        rcases eq_or_lt_of_le h12 with rfl | hlt
        · simp
        · have h1 : (0 : ℤ) ≤ (u₂ : ℤ) - (u₁ : ℤ) := by omega
          have h2 : (0 : ℤ) ≤ 2 * (R : ℤ) - 1 - (u₁ : ℤ) - (u₂ : ℤ) := by omega
          exact mul_nonneg h1 h2
      linarith
  by_cases h1 : 2 * u₁ * (R - 1) - u₁ * (u₁ - 1) = 0
  · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
  · have h2 : 2 * u₂ * (R - 1) - u₂ * (u₂ - 1) ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    exact Nat.div_le_div_right (by omega)
private lemma kaInc_mono {u₁ u₂ R : ℕ} (hR : 2 ≤ R) (h12 : u₁ ≤ u₂) :
    kaInc u₁ R ≤ kaInc u₂ R := by
  unfold kaInc
  dsimp only
  have hd1 : 0 < (3 * u₁ + R) * (3 * u₁ + R) := Nat.mul_pos (by omega) (by omega)
  have hd2 : 0 < (3 * u₂ + R) * (3 * u₂ + R) := Nat.mul_pos (by omega) (by omega)
  simp only [show ¬((3 * u₁ + R) * (3 * u₁ + R) = 0) by omega,
    show ¬((3 * u₂ + R) * (3 * u₂ + R) = 0) by omega, ↓reduceIte]
  have hcross : (6 * R * u₁ * u₁) * ((3 * u₂ + R) * (3 * u₂ + R)) ≤
      (6 * R * u₂ * u₂) * ((3 * u₁ + R) * (3 * u₁ + R)) := by
    have hA : u₁ * (3 * u₂ + R) ≤ u₂ * (3 * u₁ + R) := by nlinarith only [h12]
    have hsq : (u₁ * (3 * u₂ + R)) * (u₁ * (3 * u₂ + R)) ≤
        (u₂ * (3 * u₁ + R)) * (u₂ * (3 * u₁ + R)) := Nat.mul_le_mul hA hA
    have hmul := Nat.mul_le_mul_left (6 * R) hsq
    calc (6 * R * u₁ * u₁) * ((3 * u₂ + R) * (3 * u₂ + R))
        = 6 * R * ((u₁ * (3 * u₂ + R)) * (u₁ * (3 * u₂ + R))) := by ring
      _ ≤ 6 * R * ((u₂ * (3 * u₁ + R)) * (u₂ * (3 * u₁ + R))) := hmul
      _ = (6 * R * u₂ * u₂) * ((3 * u₁ + R) * (3 * u₁ + R)) := by ring
  let d2 := (3 * u₂ + R) * (3 * u₂ + R)
  let k := (6 * R * u₂ * u₂ + d2 - 1) / d2
  have hk : 6 * R * u₂ * u₂ ≤ d2 * k := by
    have hdiv := Nat.div_add_mod (6 * R * u₂ * u₂ + d2 - 1) d2
    have hmod := Nat.mod_lt (6 * R * u₂ * u₂ + d2 - 1) hd2
    have h1 : (6 * R * u₂ * u₂ + d2 - 1) % d2 + 1 ≤ d2 := hmod
    have h2 : d2 * k + (6 * R * u₂ * u₂ + d2 - 1) % d2 = 6 * R * u₂ * u₂ + d2 - 1 := hdiv
    have hd2pos : 1 ≤ d2 := hd2
    omega
  have hk1 : 6 * R * u₁ * u₁ ≤ ((3 * u₁ + R) * (3 * u₁ + R)) * k := by
    have hmul : (6 * R * u₁ * u₁) * d2 ≤ (((3 * u₁ + R) * (3 * u₁ + R)) * k) * d2 := by
      calc (6 * R * u₁ * u₁) * d2
          ≤ (6 * R * u₂ * u₂) * ((3 * u₁ + R) * (3 * u₁ + R)) := hcross
        _ ≤ (d2 * k) * ((3 * u₁ + R) * (3 * u₁ + R)) := Nat.mul_le_mul_right _ hk
        _ = (((3 * u₁ + R) * (3 * u₁ + R)) * k) * d2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul hd2
  exact div_ceil_le_of_mul_le hd1 hk1
private lemma fMono_mono {u₁ u₂ R : ℕ} (hR : 2 ≤ R) (h12 : u₁ ≤ u₂) :
    fMono u₁ R ≤ fMono u₂ R := by
  unfold fMono
  dsimp only
  split_ifs with h1 h2
  · exact min_le_min (dcInc_mono hR h12 h2) (le_refl _)
  · exact le_trans (min_le_right _ _) (le_max_left _ _)
  · omega
  · exact max_le_max (le_refl _) (kaInc_mono hR h12)
private lemma exists_greedy_step {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : AlmostOddTorsion G) {X R : Finset G} (hdisj : Disjoint X R)
    (hz : ZeroSumFree (X ∪ R)) (hR13 : 13 ≤ R.card)
    (hgen : AddSubgroup.closure (R : Set G) = ⊤) :
    ∃ r ∈ R, (sigma X).card + fMono (min (sigma X).card (Fintype.card G - (sigma X).card)) R.card ≤
      (sigma (insert r X)).card := by
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  let S := sigma X
  obtain ⟨r₀, hr₀R, hrmax⟩ := Finset.exists_max_image R (rho S) hRne
  let D := rho S r₀
  have hDall : ∀ r ∈ R, rho S r ≤ D := hrmax
  have hr₀notX : r₀ ∉ X := Finset.disjoint_right.mp hdisj hr₀R
  have hcard_ins : (sigma (insert r₀ X)).card = S.card + D := by
    rw [sigma_insert hr₀notX]
    have h1 := Finset.card_union_add_card_inter S (S.image (· + r₀))
    have h2 := card_inter_add_rho S r₀
    have h3 : (S.image (· + r₀)).card = S.card :=
      Finset.card_image_of_injective _ (add_left_injective r₀)
    rw [Finset.inter_comm] at h1
    change (S ∪ S.image (· + r₀)).card = S.card + rho S r₀
    omega
  let U := if 2 * S.card ≤ Fintype.card G then S else Sᶜ
  have hUcard : U.card = min S.card (Fintype.card G - S.card) := by
    simp only [U]
    split_ifs with h
    · rw [min_eq_left (by omega)]
    · rw [Finset.card_compl, min_eq_right (by omega)]
  have hUhalf : 2 * U.card ≤ Fintype.card G := by
    rw [hUcard]; omega
  have hUpos : 1 ≤ U.card := by
    rw [hUcard]
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, zero_mem_sigma X⟩
    have hScpos : 1 ≤ Fintype.card G - S.card := by
      have hle := card_sigma_add_card_sigmaStar_le hdisj hz
      have hRpos : 1 ≤ (sigmaStar R).card := by
        have hmem : r₀ ∈ sigmaStar R :=
          mem_sigmaStar.mpr ⟨{r₀}, Finset.singleton_subset_iff.mpr hr₀R,
            Finset.singleton_nonempty r₀, by simp⟩
        exact Finset.card_pos.mpr ⟨r₀, hmem⟩
      change S.card + (sigmaStar R).card ≤ Fintype.card G at hle
      omega
    omega
  have hDU : ∀ r ∈ R, rho U r ≤ D := by
    intro r hr
    simp only [U]
    split_ifs
    · exact hDall r hr
    · rw [rho_compl]; exact hDall r hr
  have hDpos : 1 ≤ D := by
    by_contra hD0
    have hD0' : D = 0 := by omega
    have hinv : ∀ r ∈ R, S.image (· + r) = S := by
      intro r hr
      have hr0 : rho S r = 0 := by have := hDall r hr; omega
      have hsub : S.image (· + r) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp hr0)
      exact Finset.eq_of_subset_of_card_le hsub
        (le_of_eq (Finset.card_image_of_injective _ (add_left_injective r)).symm)
    let K : AddSubgroup G :=
      { carrier := {g : G | S.image (· + g) = S}
        zero_mem' := by change S.image (· + (0 : G)) = S; ext x; simp
        add_mem' := by
          intro a b ha hb
          change S.image (· + (a + b)) = S
          have : S.image (· + (a + b)) = (S.image (· + a)).image (· + b) := by
            ext x; simp [add_assoc]
          rw [this, ha, hb]
        neg_mem' := by
          intro a ha
          change S.image (· + (-a)) = S
          ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hy' : y ∈ S.image (· + a) := ha.symm ▸ hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
            simpa using hz
          · intro hx
            exact ⟨x + a, ha ▸ Finset.mem_image_of_mem _ hx, by simp⟩ }
    have hKtop : K = ⊤ := top_le_iff.mp (hgen ▸ (AddSubgroup.closure_le K).mpr hinv)
    have hSuniv : S = Finset.univ := by
      ext g
      simp only [Finset.mem_univ, iff_true]
      have hgK : S.image (· + g) = S := by
        change g ∈ K; rw [hKtop]; trivial
      have : (0 : G) + g ∈ S.image (· + g) := Finset.mem_image_of_mem _ (zero_mem_sigma X)
      rw [zero_add, hgK] at this; exact this
    have := card_sigma_add_card_sigmaStar_le hdisj hz
    have hRpos : 1 ≤ (sigmaStar R).card := Finset.card_pos.mpr ⟨r₀,
      mem_sigmaStar.mpr ⟨{r₀}, Finset.singleton_subset_iff.mpr hr₀R, Finset.singleton_nonempty _, by simp⟩⟩
    rw [show sigma X = Finset.univ from hSuniv, Finset.card_univ] at this; omega
  have hdc_le : dcInc U.card R.card ≤ D :=
    dcInc_le_of_bound (by omega) (dc_bound hG (hz.subset Finset.subset_union_right) (by omega) hDU)
  have hka_le : kaInc U.card R.card ≤ D :=
    kaInc_le_of_bound (by omega) (ka_bound hG (hz.subset Finset.subset_union_right) (by omega)
      hgen hUpos hUhalf hDpos hDU)
  have hf_le : fMono U.card R.card ≤ D :=
    le_trans (fMono_le_max_dc_ka hR13) (max_le hdc_le hka_le)
  exact ⟨r₀, hr₀R, by
    change S.card + fMono (min S.card (Fintype.card G - S.card)) R.card ≤ (sigma (insert r₀ X)).card
    rw [hcard_ins, ← hUcard]; omega⟩
private def LSeq (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => LSeq k i + fMono (LSeq k i) (k - i)
private def WSeq (R0 : ℕ) : ℕ → ℕ
  | 0 => sigmaStarMin (R0 - 1)
  | j + 1 => WSeq R0 j + fMono (WSeq R0 j) (R0 + j)
private def forceNat {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)
private lemma forceNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl
private def fMonoFast (u R : ℕ) : ℕ :=
  forceNat ((43 * R) / 100) fun plat =>
  if u ≤ R then
    if R ≤ 1 then min 1 plat
    else forceNat (2 * (R - 1)) fun den =>
      forceNat (2 * u * (R - 1) - u * (u - 1)) fun num =>
      if num = 0 then min 0 plat else forceNat ((num + den - 1) / den) fun d => min d plat
  else
    forceNat ((3 * u + R) * (3 * u + R)) fun den =>
    if den = 0 then max plat 0
    else forceNat ((6 * R * u * u + den - 1) / den) fun k => max plat k
private lemma fMonoFast_eq (u R : ℕ) : fMonoFast u R = fMono u R := by
  unfold fMonoFast fMono dcInc kaInc; simp only [forceNat_eq]; split_ifs <;> rfl
private def r0Search (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else forceNat ((lo + hi) / 2) fun mid =>
      if k * k ≤ 2 * mid * mid then r0Search k fuel lo mid
      else forceNat (mid + 1) fun m1 => r0Search k fuel m1 hi
private lemma r0Search_spec (k : ℕ) :
    ∀ fuel lo hi, lo ≤ hi → hi - lo < 2 ^ fuel → k * k ≤ 2 * hi * hi →
      (lo = 0 ∨ 2 * (lo - 1) * (lo - 1) < k * k) →
      let r := r0Search k fuel lo hi
      k * k ≤ 2 * r * r ∧ (r = 0 ∨ 2 * (r - 1) * (r - 1) < k * k) ∧ r ≤ hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hgap hhi hlo
    have heq : lo = hi := by omega
    subst heq
    exact ⟨hhi, hlo, le_refl _⟩
  | succ fuel ih =>
    intro lo hi hle hgap hhi hlo
    unfold r0Search; simp only [forceNat_eq]
    split_ifs with h1 h2
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨hhi, hlo, le_refl _⟩
    · have hmid_lo : lo ≤ (lo + hi) / 2 := by omega
      have hmid_hi : (lo + hi) / 2 ≤ hi := by omega
      have hgap' : (lo + hi) / 2 - lo < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      obtain ⟨a, b, c⟩ := ih lo ((lo + hi) / 2) hmid_lo hgap' h2 hlo
      exact ⟨a, b, le_trans c hmid_hi⟩
    · have hmid1_hi : (lo + hi) / 2 + 1 ≤ hi := by omega
      have hgap' : hi - ((lo + hi) / 2 + 1) < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have hlo' : (lo + hi) / 2 + 1 = 0 ∨
          2 * ((lo + hi) / 2 + 1 - 1) * ((lo + hi) / 2 + 1 - 1) < k * k := by
        right; simp only [Nat.add_sub_cancel]; omega
      exact ih ((lo + hi) / 2 + 1) hi hmid1_hi hgap' hhi hlo'
private def R0OfK (k : ℕ) : ℕ :=
  r0Search k (k + 1) 0 k
private lemma R0OfK_spec (k : ℕ) :
    k * k ≤ 2 * (R0OfK k) * (R0OfK k) ∧
      (R0OfK k = 0 ∨ 2 * (R0OfK k - 1) * (R0OfK k - 1) < k * k) ∧ R0OfK k ≤ k := by
  apply r0Search_spec k (k + 1) 0 k (Nat.zero_le k)
  · have := Nat.lt_two_pow_self (n := k + 1); omega
  · nlinarith
  · left; rfl
private lemma R0OfK_sq_ge (k : ℕ) : k * k ≤ 2 * (R0OfK k) * (R0OfK k) :=
  (R0OfK_spec k).1
private lemma R0OfK_pred_sq_lt (k : ℕ) (hk : 2 ≤ k) :
    2 * (R0OfK k - 1) * (R0OfK k - 1) < k * k := by
  obtain ⟨hsq, hpred, _⟩ := R0OfK_spec k
  rcases hpred with h0 | hlt
  · rw [h0] at hsq; nlinarith
  · exact hlt
private lemma R0OfK_le_k (k : ℕ) (_hk : 2 ≤ k) : R0OfK k ≤ k :=
  (R0OfK_spec k).2.2
private inductive WTree
  | empty
  | leaf (w : ℕ)
  | node (l r : WTree)
private def WTree.toList : WTree → List ℕ
  | .empty => []
  | .leaf w => [w]
  | .node l r => l.toList ++ r.toList
private inductive WRes
  | mk (cur : ℕ) (t : WTree)
private def buildWTree (R0 : ℕ) : ℕ → ℕ → ℕ → ℕ → WRes
  | 0, n, j, cur =>
    if n = 0 then .mk cur .empty
    else forceNat (cur + fMonoFast cur (R0 + j)) fun nxt => .mk nxt (.leaf cur)
  | fuel + 1, n, j, cur =>
    if n = 0 then .mk cur .empty
    else if n = 1 then forceNat (cur + fMonoFast cur (R0 + j)) fun nxt => .mk nxt (.leaf cur)
    else
      let h := n / 2
      match buildWTree R0 fuel h j cur with
      | .mk cur1 t1 =>
        match buildWTree R0 fuel (n - h) (j + h) cur1 with
        | .mk cur2 t2 => .mk cur2 (.node t2 t1)
private lemma buildWTree_spec (R0 : ℕ) :
    ∀ fuel n j, n ≤ 2 ^ fuel →
      ∃ t : WTree, buildWTree R0 fuel n j (WSeq R0 j) = .mk (WSeq R0 (j + n)) t ∧
        t.toList.length = n ∧
        ∀ m (hm : m < t.toList.length), t.toList[m]'hm = WSeq R0 (j + n - 1 - m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n j hn
    have hn1 : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases hn1 with rfl | rfl
    · exact ⟨.empty, by simp [buildWTree], by simp [WTree.toList], fun m hm => by simp [WTree.toList] at hm⟩
    · refine ⟨.leaf (WSeq R0 j), by simp [buildWTree, forceNat_eq, fMonoFast_eq]; rfl, by simp [WTree.toList], fun m hm => ?_⟩
      simp only [WTree.toList, List.length_singleton] at hm
      have hm0 : m = 0 := by omega
      subst hm0; simp [WTree.toList]
  | succ fuel ih =>
    intro n j hn
    unfold buildWTree
    dsimp only
    split_ifs with h0 h1
    · subst h0
      exact ⟨.empty, rfl, by simp [WTree.toList], fun m hm => by simp [WTree.toList] at hm⟩
    · subst h1
      refine ⟨.leaf (WSeq R0 j), by simp only [forceNat_eq, fMonoFast_eq]; rfl, by simp [WTree.toList], fun m hm => ?_⟩
      simp only [WTree.toList, List.length_singleton] at hm
      have hm0 : m = 0 := by omega
      subst hm0; simp [WTree.toList]
    · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      obtain ⟨t1, h1eq, hl1, hg1⟩ := ih (n / 2) j (by omega)
      obtain ⟨t2, h2eq, hl2, hg2⟩ := ih (n - n / 2) (j + n / 2) (by omega)
      rw [h1eq, h2eq]
      refine ⟨.node t2 t1, by dsimp only; congr 1; congr 1; omega,
        by simp only [WTree.toList, List.length_append, hl1, hl2]; omega, ?_⟩
      intro m hm
      simp only [WTree.toList] at hm ⊢
      by_cases hlt : m < t2.toList.length
      · rw [List.getElem_append_left hlt, hg2 m hlt]; congr 1; omega
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        have hm' : m - t2.toList.length < t1.toList.length := by
          simp only [List.length_append] at hm; omega
        rw [hg1 _ hm']; congr 1; omega
private inductive CRes
  | fail
  | ok (i lPrev lCur : ℕ)
private def CRes.isOk : CRes → Bool
  | .fail => false
  | .ok _ _ _ => true
private def checkWTree (k nMax : ℕ) : ℕ → ℕ → ℕ → WTree → CRes
  | i, lPrev, lCur, .empty => .ok i lPrev lCur
  | i, lPrev, lCur, .leaf w =>
    if lPrev ≤ nMax / 2 && lCur + w ≤ nMax then .fail
    else forceNat (lCur + fMonoFast lCur (k - (i + 1))) fun nxt => .ok (i + 1) lCur nxt
  | i, lPrev, lCur, .node l r =>
    match checkWTree k nMax i lPrev lCur l with
    | .fail => .fail
    | .ok i1 lp1 lc1 => checkWTree k nMax i1 lp1 lc1 r
private lemma checkWTree_spec (k nMax : ℕ) :
    ∀ (t : WTree) (i : ℕ),
      (checkWTree k nMax i (LSeq k i) (LSeq k (i + 1)) t).isOk = true →
      checkWTree k nMax i (LSeq k i) (LSeq k (i + 1)) t =
          .ok (i + t.toList.length) (LSeq k (i + t.toList.length)) (LSeq k (i + t.toList.length + 1)) ∧
        ∀ m (hm : m < t.toList.length),
          ¬ (LSeq k (i + m) ≤ nMax / 2 ∧ LSeq k (i + m + 1) + t.toList[m]'hm ≤ nMax) := by
  intro t
  induction t with
  | empty =>
    intro i _
    exact ⟨by simp [checkWTree, WTree.toList], fun m hm => by simp [WTree.toList] at hm⟩
  | leaf w =>
    intro i hok
    unfold checkWTree at hok ⊢
    by_cases hbad : (LSeq k i ≤ nMax / 2 && LSeq k (i + 1) + w ≤ nMax) = true
    · simp only [hbad, ↓reduceIte, CRes.isOk] at hok; simp at hok
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, forceNat_eq, fMonoFast_eq]
      refine ⟨rfl, fun m hm => ?_⟩
      simp only [WTree.toList, List.length_singleton] at hm
      have hm0 : m = 0 := by omega
      subst hm0
      intro ⟨h1, h2⟩
      apply hbad
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by simpa using h1, by simpa [WTree.toList] using h2⟩
  | node l r ihl ihr =>
    intro i hok
    unfold checkWTree at hok ⊢
    cases hleft : checkWTree k nMax i (LSeq k i) (LSeq k (i + 1)) l with
    | fail => simp [hleft, CRes.isOk] at hok
    | ok i1 lp1 lc1 =>
      rw [hleft] at hok
      have hleft_ok : (checkWTree k nMax i (LSeq k i) (LSeq k (i + 1)) l).isOk = true := by
        rw [hleft]; rfl
      obtain ⟨hleq, hspec1⟩ := ihl i hleft_ok
      rw [hleft] at hleq
      injection hleq with hi1 hlp1 hlc1
      subst hi1; subst hlp1; subst hlc1
      obtain ⟨hreq, hspec2⟩ := ihr (i + l.toList.length) hok
      refine ⟨by dsimp only; rw [hreq]; simp only [WTree.toList, List.length_append, Nat.add_assoc], ?_⟩
      intro m hm
      simp only [WTree.toList] at hm ⊢
      by_cases hlt : m < l.toList.length
      · rw [List.getElem_append_left hlt]; exact hspec1 m hlt
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        have hm' : m - l.toList.length < r.toList.length := by
          simp only [List.length_append] at hm; omega
        have hres := hspec2 (m - l.toList.length) hm'
        have heq1 : i + l.toList.length + (m - l.toList.length) = i + m := by omega
        rw [heq1] at hres; exact hres
private def checkK (k : ℕ) : Bool :=
  forceNat ((k * k) / 9) fun nMax =>
  forceNat (R0OfK k) fun R0 =>
  forceNat (k - R0 + 1) fun T =>
  forceNat (sigmaStarMin (R0 - 1)) fun w0 =>
  match buildWTree R0 7 T 0 w0 with
  | .mk _ wt =>
    forceNat (1 + fMonoFast 1 k) fun l1 =>
    (checkWTree k nMax 0 1 l1 wt).isOk
private def checkRangeTree (start : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 0
  | fuel + 1, n =>
    if n = 0 then true
    else if n = 1 then checkK start
    else
      let h := n / 2
      if checkRangeTree start fuel h then checkRangeTree (start + h) fuel (n - h) else false
private lemma checkRangeTree_spec : ∀ fuel start n, checkRangeTree start fuel n = true →
    ∀ k, start ≤ k → k < start + n → checkK k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro start n hok k h1 h2
    simp [checkRangeTree] at hok
    omega
  | succ fuel ih =>
    intro start n hok k h1 h2
    unfold checkRangeTree at hok
    dsimp only at hok
    split_ifs at hok with h0 h1' hl
    · omega
    · have : k = start := by omega
      rw [this]; exact hok
    · by_cases hlt : k < start + n / 2
      · exact ih start (n / 2) hl k h1 hlt
      · exact ih (start + n / 2) (n - n / 2) hok k (by omega) (by omega)
private lemma checkK_18_70 : checkRangeTree 18 7 53 = true := rfl
private lemma checkK_71_120 : checkRangeTree 71 7 50 = true := rfl
private lemma checkK_121_160 : checkRangeTree 121 7 40 = true := rfl
private lemma checkK_161_195 : checkRangeTree 161 7 35 = true := rfl
private lemma checkK_196_225 : checkRangeTree 196 6 30 = true := rfl
private lemma checkK_226_252 : checkRangeTree 226 6 27 = true := rfl
private lemma checkK_253_282 : checkRangeTree 253 6 30 = true := rfl
private lemma checkK_283_312 : checkRangeTree 283 6 30 = true := rfl
private lemma checkK_313_342 : checkRangeTree 313 6 30 = true := rfl
private lemma checkK_343_370 : checkRangeTree 343 6 28 = true := rfl
private lemma checkK_small {k : ℕ} (hk1 : 18 ≤ k) (hk2 : k ≤ 370) : checkK k = true := by
  by_cases h1 : k ≤ 70
  · exact checkRangeTree_spec 7 18 53 checkK_18_70 k hk1 (by omega)
  · by_cases h2 : k ≤ 120
    · exact checkRangeTree_spec 7 71 50 checkK_71_120 k (by omega) (by omega)
    · by_cases h3 : k ≤ 160
      · exact checkRangeTree_spec 7 121 40 checkK_121_160 k (by omega) (by omega)
      · by_cases h4 : k ≤ 195
        · exact checkRangeTree_spec 7 161 35 checkK_161_195 k (by omega) (by omega)
        · by_cases h5 : k ≤ 225
          · exact checkRangeTree_spec 6 196 30 checkK_196_225 k (by omega) (by omega)
          · by_cases h6 : k ≤ 252
            · exact checkRangeTree_spec 6 226 27 checkK_226_252 k (by omega) (by omega)
            · by_cases h7 : k ≤ 282
              · exact checkRangeTree_spec 6 253 30 checkK_253_282 k (by omega) (by omega)
              · by_cases h8 : k ≤ 312
                · exact checkRangeTree_spec 6 283 30 checkK_283_312 k (by omega) (by omega)
                · by_cases h9 : k ≤ 342
                  · exact checkRangeTree_spec 6 313 30 checkK_313_342 k (by omega) (by omega)
                  · exact checkRangeTree_spec 6 343 28 checkK_343_370 k (by omega) (by omega)

/-! #### Analytic union-interval proof for all `k > 650` -/
private lemma LSeq_mono (k : ℕ) : Monotone (LSeq k) := by
  intro i j hij
  induction hij with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)
private lemma WSeq_mono (R0 : ℕ) : Monotone (WSeq R0) := by
  intro i j hij
  induction hij with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)
private lemma fMono_ge_three_quarters {u R : ℕ} (hR : 40 ≤ R) (hu1 : 1 ≤ u) (hu : 2 * u ≤ R) :
    (3 * u) / 4 + 1 ≤ fMono u R := by
  unfold fMono
  simp only [show u ≤ R by omega, ↓reduceIte]
  apply le_min
  · unfold dcInc
    simp only [show ¬(R ≤ 1) by omega, ↓reduceIte]
    have hlt : u * (u - 1) < 2 * u * (R - 1) := by
      have : u - 1 < 2 * (R - 1) := by omega
      calc u * (u - 1) < u * (2 * (R - 1)) := Nat.mul_lt_mul_of_pos_left this (by omega)
        _ = 2 * u * (R - 1) := by ring
    have hnum_pos : 0 < 2 * u * (R - 1) - u * (u - 1) := Nat.sub_pos_of_lt hlt
    simp only [show ¬(2 * u * (R - 1) - u * (u - 1) = 0) by omega, ↓reduceIte]
    have hden : 0 < 2 * (R - 1) := by omega
    apply (Nat.le_div_iff_mul_le hden).mpr
    have h1 : 4 * ((3 * u) / 4) ≤ 3 * u := Nat.mul_div_le (3 * u) 4
    have hle : u * (u - 1) ≤ 2 * u * (R - 1) := le_of_lt hlt
    have hZ : (((3 * u) / 4 : ℕ) + 1 : ℤ) * (2 * ((R : ℤ) - 1)) ≤
        (2 * (u : ℤ) * ((R : ℤ) - 1) - (u : ℤ) * ((u : ℤ) - 1)) + 2 * ((R : ℤ) - 1) - 1 := by
      have h1Z : 4 * (((3 * u) / 4 : ℕ) : ℤ) ≤ 3 * (u : ℤ) := by exact_mod_cast h1
      have hRZ : (40 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
      have hu1Z : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu1
      have huZ : 2 * (u : ℤ) ≤ (R : ℤ) := by exact_mod_cast hu
      nlinarith only [h1Z, hRZ, hu1Z, huZ]
    have hcast : ((2 * u * (R - 1) - u * (u - 1) + 2 * (R - 1) - 1 : ℕ) : ℤ) =
        2 * (u : ℤ) * ((R : ℤ) - 1) - (u : ℤ) * ((u : ℤ) - 1) + 2 * ((R : ℤ) - 1) - 1 := by
      have hge1 : 1 ≤ 2 * u * (R - 1) - u * (u - 1) + 2 * (R - 1) := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_sub hle]
      have hsR : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
      have hsu : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
      push_cast; rw [hsR, hsu]
    zify
    have hsR : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
    rw [hsR, hcast]; exact hZ
  · omega
private lemma LSeq_pos (k : ℕ) (i : ℕ) : 1 ≤ LSeq k i := by
  exact le_trans (le_refl 1) (LSeq_mono k (Nat.zero_le i))
private lemma LSeq_exp_phase {k R0 : ℕ} (hR0 : 40 ≤ R0) :
    ∀ b, b ≤ k - R0 → (∀ i < b, 2 * LSeq k i ≤ R0) → 7 ^ b ≤ 4 ^ b * LSeq k b := by
  intro b
  induction b with
  | zero => intro _ _; simp [LSeq]
  | succ b ih =>
    intro hb hlt
    have hih := ih (by omega) (fun i hi => hlt i (by omega))
    have hstep := fMono_ge_three_quarters (u := LSeq k b) (R := k - b) (by omega)
      (LSeq_pos k b) (le_trans (hlt b (Nat.lt_succ_self b)) (by omega))
    have h4 : 7 * LSeq k b ≤ 4 * LSeq k (b + 1) := by
      change 7 * LSeq k b ≤ 4 * (LSeq k b + fMono (LSeq k b) (k - b))
      omega
    calc 7 ^ (b + 1) = 7 * 7 ^ b := by rw [pow_succ']
      _ ≤ 7 * (4 ^ b * LSeq k b) := Nat.mul_le_mul_left 7 hih
      _ = 4 ^ b * (7 * LSeq k b) := by ring
      _ ≤ 4 ^ b * (4 * LSeq k (b + 1)) := Nat.mul_le_mul_left _ h4
      _ = 4 ^ (b + 1) * LSeq k (b + 1) := by rw [pow_succ']; ring
private lemma LSeq_reaches_half_R0 {k R0 b1 : ℕ} (hR0 : 40 ≤ R0) (hb1 : b1 ≤ k - R0)
    (hpow : 4 ^ b1 * R0 ≤ 2 * 7 ^ b1) : R0 / 2 ≤ LSeq k b1 := by
  by_contra hlt
  push Not at hlt
  have hall : ∀ i < b1, 2 * LSeq k i ≤ R0 := fun i hi => by
    have hm := LSeq_mono k (le_of_lt hi); omega
  have hexp := LSeq_exp_phase hR0 b1 hb1 hall
  have h1 : 2 * 7 ^ b1 ≤ 4 ^ b1 * (2 * LSeq k b1) := by nlinarith only [hexp]
  have h2 : 2 * LSeq k b1 + 1 ≤ R0 := by omega
  have h4pos : 0 < 4 ^ b1 := by positivity
  nlinarith only [hpow, h1, h2, h4pos]
private lemma fMono_ge_43_R0 {u R R0 : ℕ} (hR0 : 13 ≤ R0) (hR : R0 ≤ R) (hu : R0 ≤ u) :
    (43 * R0) / 100 ≤ fMono u R := by
  unfold fMono
  dsimp only
  split_ifs with h
  · apply le_min _ (by omega)
    unfold dcInc
    simp only [show ¬(R ≤ 1) by omega, ↓reduceIte]
    have hle : u * (u - 1) ≤ 2 * u * (R - 1) :=
      calc u * (u - 1) ≤ u * (2 * (R - 1)) := Nat.mul_le_mul_left u (by omega)
        _ = 2 * u * (R - 1) := by ring
    have hnum_ge : R0 * (R - 1) ≤ 2 * u * (R - 1) - u * (u - 1) := by
      zify [hle]
      have hsR : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by omega
      have hsu : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by omega
      rw [hsR, hsu]
      have hR0Z : (13 : ℤ) ≤ (R0 : ℤ) := by exact_mod_cast hR0
      have hRZ : (R0 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
      have huZ : (R0 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
      have huRZ : (u : ℤ) ≤ (R : ℤ) := by exact_mod_cast h
      nlinarith only [hR0Z, hRZ, huZ, huRZ]
    have hnum_pos : 0 < 2 * u * (R - 1) - u * (u - 1) := by
      have : 0 < R0 * (R - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    simp only [show ¬(2 * u * (R - 1) - u * (u - 1) = 0) by omega, ↓reduceIte]
    have hden : 0 < 2 * (R - 1) := by omega
    apply (Nat.le_div_iff_mul_le hden).mpr
    have hdiv : 100 * ((43 * R0) / 100) ≤ 43 * R0 := Nat.mul_div_le (43 * R0) 100
    have hmul : ((43 * R0) / 100) * (2 * (R - 1)) ≤ R0 * (R - 1) := by
      have : 2 * ((43 * R0) / 100) ≤ R0 := by omega
      calc ((43 * R0) / 100) * (2 * (R - 1)) = (2 * ((43 * R0) / 100)) * (R - 1) := by ring
        _ ≤ R0 * (R - 1) := Nat.mul_le_mul_right _ this
    omega
  · exact le_trans (by omega : (43 * R0) / 100 ≤ (43 * R) / 100) (le_max_left _ _)
private lemma fMono_ge_ka_gen {u R A q : ℕ} (hu : R < u)
    (hineq : A * ((3 * u + R) * (3 * u + R)) ≤ 6 * q * R * u * u) :
    A ≤ q * fMono u R := by
  unfold fMono
  simp only [show ¬(u ≤ R) by omega, ↓reduceIte]
  have hle_max : kaInc u R ≤ max ((43 * R) / 100) (kaInc u R) := le_max_right _ _
  have hden : 0 < (3 * u + R) * (3 * u + R) := Nat.mul_pos (by omega) (by omega)
  have hka_mul : 6 * R * u * u ≤ (3 * u + R) * (3 * u + R) * kaInc u R := by
    unfold kaInc; dsimp only
    simp only [show ¬((3 * u + R) * (3 * u + R) = 0) by omega, ↓reduceIte]
    have hdiv := Nat.div_add_mod (6 * R * u * u + (3 * u + R) * (3 * u + R) - 1) ((3 * u + R) * (3 * u + R))
    have hmod := Nat.mod_lt (6 * R * u * u + (3 * u + R) * (3 * u + R) - 1) hden
    omega
  have hbig : (3 * u + R) * (3 * u + R) * A ≤ (3 * u + R) * (3 * u + R) * (q * max ((43 * R) / 100) (kaInc u R)) := by
    have h1 : (3 * u + R) * (3 * u + R) * A = A * ((3 * u + R) * (3 * u + R)) := Nat.mul_comm _ _
    have h2 : 6 * q * R * u * u = q * (6 * R * u * u) := by ring
    have h3 : q * (6 * R * u * u) ≤ q * ((3 * u + R) * (3 * u + R) * kaInc u R) := Nat.mul_le_mul_left q hka_mul
    have h4 : q * ((3 * u + R) * (3 * u + R) * kaInc u R) = (3 * u + R) * (3 * u + R) * (q * kaInc u R) := by ring
    have h5 : (3 * u + R) * (3 * u + R) * (q * kaInc u R) ≤ (3 * u + R) * (3 * u + R) * (q * max ((43 * R) / 100) (kaInc u R)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q hle_max)
    omega
  exact Nat.le_of_mul_le_mul_left hbig hden
private lemma fMono_ge_48_R0 {u R R0 : ℕ} (hR0 : 100 ≤ R0) (hR : R0 ≤ R)
    (hRk : 100 * R ≤ 142 * R0) (hu : 2 * R0 - 3 ≤ u) :
    (48 * R0) / 100 ≤ fMono u R := by
  have hmul : 48 * R0 ≤ 100 * fMono u R := by
    apply fMono_ge_ka_gen (by omega)
    have hR0u : 197 * R0 ≤ 100 * u := by omega
    have hR0R : R0 * ((3 * u + R) * (3 * u + R)) ≤ R * ((3 * u + R0) * (3 * u + R0)) := by
      have h1 : (R : ℤ) * ((3 * (u : ℤ) + (R0 : ℤ)) ^ 2) - (R0 : ℤ) * ((3 * (u : ℤ) + (R : ℤ)) ^ 2) =
          ((R : ℤ) - (R0 : ℤ)) * (9 * (u : ℤ) ^ 2 - (R : ℤ) * (R0 : ℤ)) := by ring
      have hdiff : (0 : ℤ) ≤ (R : ℤ) - (R0 : ℤ) := by omega
      have hpos : (0 : ℤ) ≤ 9 * (u : ℤ) ^ 2 - (R : ℤ) * (R0 : ℤ) := by
        have hRu : (R : ℤ) ≤ 3 * (u : ℤ) := by omega
        have hR0u' : (R0 : ℤ) ≤ 3 * (u : ℤ) := by omega
        nlinarith only [hRu, hR0u', (Nat.cast_nonneg R : (0 : ℤ) ≤ R), (Nat.cast_nonneg R0 : (0 : ℤ) ≤ R0)]
      have hZ : (R0 : ℤ) * ((3 * (u : ℤ) + (R : ℤ)) ^ 2) ≤ (R : ℤ) * ((3 * (u : ℤ) + (R0 : ℤ)) ^ 2) := by
        nlinarith only [h1, hdiff, hpos]
      have hZ' : (R0 : ℤ) * ((3 * (u : ℤ) + (R : ℤ)) * (3 * (u : ℤ) + (R : ℤ))) ≤
          (R : ℤ) * ((3 * (u : ℤ) + (R0 : ℤ)) * (3 * (u : ℤ) + (R0 : ℤ))) := by linarith only [hZ]
      exact_mod_cast hZ'
    have hsq : 48 * ((3 * u + R0) * (3 * u + R0)) ≤ 600 * u * u := by
      have h3 : 197 * (3 * u + R0) ≤ 691 * u := by omega
      have h3sq : (197 * 197) * ((3 * u + R0) * (3 * u + R0)) ≤ (691 * 691) * (u * u) := by
        nlinarith only [h3]
      nlinarith only [h3sq]
    have hmulR : 48 * (R0 * ((3 * u + R) * (3 * u + R))) ≤ 48 * (R * ((3 * u + R0) * (3 * u + R0))) :=
      Nat.mul_le_mul_left 48 hR0R
    have hmulR2 : R * (48 * ((3 * u + R0) * (3 * u + R0))) ≤ R * (600 * u * u) :=
      Nat.mul_le_mul_left R hsq
    nlinarith only [hmulR, hmulR2]
  omega
private lemma fMono_ge_54_R0 {u R R0 : ℕ} (hR0 : 100 ≤ R0) (hR : R0 ≤ R)
    (hRk : 100 * R ≤ 142 * R0) (hu : 3 * R0 ≤ u) :
    (54 * R0) / 100 ≤ fMono u R := by
  have hmul : 54 * R0 ≤ 100 * fMono u R := by
    apply fMono_ge_ka_gen (by omega)
    have hR0R : R0 * ((3 * u + R) * (3 * u + R)) ≤ R * ((3 * u + R0) * (3 * u + R0)) := by
      have h1 : (R : ℤ) * ((3 * (u : ℤ) + (R0 : ℤ)) ^ 2) - (R0 : ℤ) * ((3 * (u : ℤ) + (R : ℤ)) ^ 2) =
          ((R : ℤ) - (R0 : ℤ)) * (9 * (u : ℤ) ^ 2 - (R : ℤ) * (R0 : ℤ)) := by ring
      have hdiff : (0 : ℤ) ≤ (R : ℤ) - (R0 : ℤ) := by omega
      have hpos : (0 : ℤ) ≤ 9 * (u : ℤ) ^ 2 - (R : ℤ) * (R0 : ℤ) := by
        have hRu : (R : ℤ) ≤ 3 * (u : ℤ) := by omega
        have hR0u' : (R0 : ℤ) ≤ 3 * (u : ℤ) := by omega
        nlinarith only [hRu, hR0u', (Nat.cast_nonneg R : (0 : ℤ) ≤ R), (Nat.cast_nonneg R0 : (0 : ℤ) ≤ R0)]
      have hZ : (R0 : ℤ) * ((3 * (u : ℤ) + (R : ℤ)) ^ 2) ≤ (R : ℤ) * ((3 * (u : ℤ) + (R0 : ℤ)) ^ 2) := by
        nlinarith only [h1, hdiff, hpos]
      have hZ' : (R0 : ℤ) * ((3 * (u : ℤ) + (R : ℤ)) * (3 * (u : ℤ) + (R : ℤ))) ≤
          (R : ℤ) * ((3 * (u : ℤ) + (R0 : ℤ)) * (3 * (u : ℤ) + (R0 : ℤ))) := by linarith only [hZ]
      exact_mod_cast hZ'
    have hsq : 54 * ((3 * u + R0) * (3 * u + R0)) ≤ 600 * u * u := by
      have h3 : 3 * (3 * u + R0) ≤ 10 * u := by omega
      have h3sq : 9 * ((3 * u + R0) * (3 * u + R0)) ≤ 100 * (u * u) := by nlinarith only [h3]
      nlinarith only [h3sq]
    have hmulR : 54 * (R0 * ((3 * u + R) * (3 * u + R))) ≤ 54 * (R * ((3 * u + R0) * (3 * u + R0))) :=
      Nat.mul_le_mul_left 54 hR0R
    have hmulR2 : R * (54 * ((3 * u + R0) * (3 * u + R0))) ≤ R * (600 * u * u) :=
      Nat.mul_le_mul_left R hsq
    nlinarith only [hmulR, hmulR2]
  omega
private lemma fMono_ge_572 {u R R0 : ℕ} (hR0 : 13 ≤ R0) (_hR : R0 ≤ R)
    (hRk : 100 * R ≤ 142 * R0) (hu : 6 * R0 ≤ u) :
    572 * R ≤ 1000 * fMono u R := by
  apply fMono_ge_ka_gen (by omega)
  have h3uR : 600 * (3 * u + R) ≤ 1942 * u := by omega
  have hsq : 360000 * ((3 * u + R) * (3 * u + R)) ≤ 1942 * 1942 * (u * u) := by nlinarith only [h3uR]
  have hmain : 572 * ((3 * u + R) * (3 * u + R)) ≤ 6000 * (u * u) := by nlinarith only [hsq]
  have hmul : R * (572 * ((3 * u + R) * (3 * u + R))) ≤ R * (6000 * (u * u)) := Nat.mul_le_mul_left R hmain
  nlinarith only [hmul]
private lemma step_linear_advance {f : ℕ → ℕ} {a step c : ℕ}
    (hstep : ∀ i < c, f i + step ≤ f (i + 1)) (h0 : a ≤ f 0) :
    a + c * step ≤ f c := by
  induction c with
  | zero => simpa using h0
  | succ c ih =>
    have h1 := ih (fun i hi => hstep i (by omega))
    have h2 := hstep c (Nat.lt_succ_self c)
    nlinarith only [h1, h2]
private lemma LSeq_reaches_6R0 {k R0 b1 : ℕ} (hR0 : 200 ≤ R0) (hRk : 100 * k ≤ 142 * R0)
    (hb : b1 + 12 ≤ k - R0) (hpow : 4 ^ b1 * R0 ≤ 2 * 7 ^ b1) : 6 * R0 ≤ LSeq k (b1 + 12) := by
  have h0 : R0 / 2 ≤ LSeq k b1 := LSeq_reaches_half_R0 (by omega) (by omega) hpow
  have h1 : (123 * R0) / 100 ≤ LSeq k (b1 + 2) := by
    have hs := step_linear_advance (f := fun i => LSeq k (b1 + i)) (a := R0 / 2)
      (step := (3 * R0) / 8 - 1) (c := 2) (fun i hi => by
        have hm := le_trans h0 (LSeq_mono k (by omega : b1 ≤ b1 + i))
        have hfm := fMono_mono (u₁ := R0 / 2) (u₂ := LSeq k (b1 + i)) (R := k - (b1 + i)) (by omega) hm
        have h34 := fMono_ge_three_quarters (u := R0 / 2) (R := k - (b1 + i)) (by omega) (by omega) (by omega)
        change LSeq k (b1 + i) + ((3 * R0) / 8 - 1) ≤
          LSeq k (b1 + i) + fMono (LSeq k (b1 + i)) (k - (b1 + i))
        omega) h0
    omega
  have h2 : (208 * R0) / 100 ≤ LSeq k (b1 + 4) := by
    have hs := step_linear_advance (f := fun i => LSeq k (b1 + 2 + i)) (a := (123 * R0) / 100)
      (step := (43 * R0) / 100) (c := 2) (fun i hi => by
        have hm := le_trans h1 (LSeq_mono k (by omega : b1 + 2 ≤ b1 + 2 + i))
        have h43 := fMono_ge_43_R0 (u := LSeq k (b1 + 2 + i)) (R := k - (b1 + 2 + i)) (R0 := R0) (by omega) (by omega) (by omega)
        change LSeq k (b1 + 2 + i) + (43 * R0) / 100 ≤
          LSeq k (b1 + 2 + i) + fMono (LSeq k (b1 + 2 + i)) (k - (b1 + 2 + i))
        omega) h1
    have : b1 + 2 + 2 = b1 + 4 := by omega
    rw [this] at hs; omega
  have h3 : 3 * R0 ≤ LSeq k (b1 + 6) := by
    have hs := step_linear_advance (f := fun i => LSeq k (b1 + 4 + i)) (a := (208 * R0) / 100)
      (step := (48 * R0) / 100) (c := 2) (fun i hi => by
        have hm := le_trans h2 (LSeq_mono k (by omega : b1 + 4 ≤ b1 + 4 + i))
        have h48 := fMono_ge_48_R0 (u := LSeq k (b1 + 4 + i)) (R := k - (b1 + 4 + i)) (R0 := R0) (by omega) (by omega) (by omega) (by omega)
        change LSeq k (b1 + 4 + i) + (48 * R0) / 100 ≤
          LSeq k (b1 + 4 + i) + fMono (LSeq k (b1 + 4 + i)) (k - (b1 + 4 + i))
        omega) h2
    have : b1 + 4 + 2 = b1 + 6 := by omega
    rw [this] at hs; omega
  have h4 := step_linear_advance (f := fun i => LSeq k (b1 + 6 + i)) (a := 3 * R0)
    (step := (54 * R0) / 100) (c := 6) (fun i hi => by
      have hm := le_trans h3 (LSeq_mono k (by omega : b1 + 6 ≤ b1 + 6 + i))
      have h54 := fMono_ge_54_R0 (u := LSeq k (b1 + 6 + i)) (R := k - (b1 + 6 + i)) (R0 := R0) (by omega) (by omega) (by omega) hm
      change LSeq k (b1 + 6 + i) + (54 * R0) / 100 ≤
        LSeq k (b1 + 6 + i) + fMono (LSeq k (b1 + 6 + i)) (k - (b1 + 6 + i))
      omega) h3
  have : b1 + 6 + 6 = b1 + 12 := by omega
  rw [this] at h4; omega
private lemma WSeq_reaches_6R0 {k R0 : ℕ} (hR0 : 200 ≤ R0) (hRk : 100 * k ≤ 142 * R0)
    (h8 : R0 + 8 ≤ k) : 6 * R0 ≤ WSeq R0 8 := by
  have h0 : 2 * R0 - 3 ≤ WSeq R0 0 := by
    simp only [WSeq, sigmaStarMin]; split_ifs <;> omega
  have h1 : (340 * R0) / 100 ≤ WSeq R0 3 := by
    have hs := step_linear_advance (f := WSeq R0) (a := 2 * R0 - 3)
      (step := (48 * R0) / 100) (c := 3) (fun i hi => by
        have hm := le_trans h0 (WSeq_mono R0 (Nat.zero_le i))
        have h48 := fMono_ge_48_R0 (u := WSeq R0 i) (R := R0 + i) (R0 := R0) (by omega) (by omega) (by omega) hm
        change WSeq R0 i + (48 * R0) / 100 ≤ WSeq R0 i + fMono (WSeq R0 i) (R0 + i)
        omega) h0
    omega
  have h2 := step_linear_advance (f := fun i => WSeq R0 (3 + i)) (a := (340 * R0) / 100)
    (step := (54 * R0) / 100) (c := 5) (fun i hi => by
      have hm := le_trans h1 (WSeq_mono R0 (by omega : 3 ≤ 3 + i))
      have h54 := fMono_ge_54_R0 (u := WSeq R0 (3 + i)) (R := R0 + (3 + i)) (R0 := R0) (by omega) (by omega) (by omega) (by omega)
      change WSeq R0 (3 + i) + (54 * R0) / 100 ≤ WSeq R0 (3 + i) + fMono (WSeq R0 (3 + i)) (R0 + (3 + i))
      omega) h1
  change (340 * R0) / 100 + 5 * ((54 * R0) / 100) ≤ WSeq R0 8 at h2
  omega
private lemma LSeq_sum_ge {k R0 bL : ℕ} (hR0 : 100 ≤ R0) (hR0le : R0 ≤ k) (hRk : 100 * k ≤ 142 * R0)
    (h6 : 6 * R0 ≤ LSeq k bL) :
    ∀ t, bL ≤ t → t ≤ k - R0 + 1 →
      6000 * R0 + ∑ i ∈ Finset.Ico bL t, 572 * (k - i) ≤ 1000 * LSeq k t := by
  intro t hbt ht
  induction t with
  | zero =>
    have : bL = 0 := by omega
    subst this; simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; omega
  | succ t ih =>
    by_cases heq : bL = t + 1
    · rw [← heq, Finset.Ico_self, Finset.sum_empty, add_zero]; omega
    · have hih := ih (by omega) (by omega)
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hm := le_trans h6 (LSeq_mono k (by omega : bL ≤ t))
      have h572 := fMono_ge_572 (u := LSeq k t) (R := k - t) (R0 := R0) (by omega) (by omega) (by omega) hm
      change _ ≤ 1000 * (LSeq k t + fMono (LSeq k t) (k - t))
      omega
private lemma WSeq_sum_ge {k R0 : ℕ} (hR0 : 200 ≤ R0) (hRk : 100 * k ≤ 142 * R0)
    (h8 : R0 + 8 ≤ k) :
    ∀ t, 8 ≤ t → t ≤ k - R0 + 1 →
      6000 * R0 + ∑ j ∈ Finset.Ico 8 t, 572 * (R0 + j) ≤ 1000 * WSeq R0 t := by
  intro t h8t ht
  have h6 : 6 * R0 ≤ WSeq R0 8 := WSeq_reaches_6R0 hR0 hRk h8
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases heq : 8 = t + 1
    · rw [← heq, Finset.Ico_self, Finset.sum_empty, add_zero]; omega
    · have hih := ih (by omega) (by omega)
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hm := le_trans h6 (WSeq_mono R0 (by omega : 8 ≤ t))
      have h572 := fMono_ge_572 (u := WSeq R0 t) (R := R0 + t) (R0 := R0) (by omega) (by omega) (by omega) hm
      change _ ≤ 1000 * (WSeq R0 t + fMono (WSeq R0 t) (R0 + t))
      omega
private lemma linear_lt_pow_div60 : ∀ q ≥ 10, 60 * q + 60 ≤ 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ']; omega
private lemma mid_k_quad_ineq (k R0 lo hi : ℤ)
    (hk : 371 ≤ k) (hR0 : 1000 * k ≤ 1415 * R0)
    (hlo : 1000 * lo ≤ 708 * k + 9000) (hhi : k - 22 ≤ hi)
    (hlo_nn : 0 ≤ lo) :
    1000 * k ^ 2 < 9 * (6000 * R0 + 286 * (hi ^ 2 - lo ^ 2)) := by
  have hlo_sq : 1000000 * lo ^ 2 ≤ (708 * k + 9000) ^ 2 := by
    have : (1000 * lo) ^ 2 ≤ (708 * k + 9000) ^ 2 := by nlinarith only [hlo, hlo_nn, hk]
    linarith only [this]
  have hhi_sq : (k - 22) ^ 2 ≤ hi ^ 2 := by nlinarith only [hhi, hk]
  have hdiff : 1000000 * (k - 22) ^ 2 - (708 * k + 9000) ^ 2 ≤ 1000000 * (hi ^ 2 - lo ^ 2) := by
    linarith only [hlo_sq, hhi_sq]
  have hquad : 1415 * 1000000000 * k ^ 2 <
      9 * 6000 * 1000000000 * k +
      1415 * 9 * 286 * (1000000 * (k - 22) ^ 2 - (708 * k + 9000) ^ 2) := by
    nlinarith only [hk]
  linarith only [hR0, hdiff, hquad]
private lemma large_k_quad_ineq (k R0 lo hi : ℤ)
    (hk : 760 ≤ k) (hR0 : 1000 * k ≤ 1415 * R0)
    (hlo : 1000 * lo ≤ 708 * k + 9000) (hhi : 29 * k - 360 ≤ 30 * hi)
    (hlo_nn : 0 ≤ lo) :
    1000 * k ^ 2 < 9 * (6000 * R0 + 286 * (hi ^ 2 - lo ^ 2)) := by
  have hlo_sq : 1000000 * lo ^ 2 ≤ (708 * k + 9000) ^ 2 := by
    have : (1000 * lo) ^ 2 ≤ (708 * k + 9000) ^ 2 := by nlinarith only [hlo, hlo_nn, hk]
    linarith only [this]
  have hhi_sq : (29 * k - 360) ^ 2 ≤ 900 * hi ^ 2 := by
    have : (29 * k - 360) ^ 2 ≤ (30 * hi) ^ 2 := by nlinarith only [hhi, hk]
    linarith only [this]
  have hdiff : 1000000 * (29 * k - 360) ^ 2 - 900 * (708 * k + 9000) ^ 2 ≤
      900 * 1000000 * (hi ^ 2 - lo ^ 2) := by
    linarith only [hlo_sq, hhi_sq]
  have hquad : 900 * 1415 * 1000000000 * k ^ 2 <
      900 * 9 * 6000 * 1000000000 * k +
      1415 * 9 * 286 * (1000000 * (29 * k - 360) ^ 2 - 900 * (708 * k + 9000) ^ 2) := by
    nlinarith only [hk]
  linarith only [hR0, hdiff, hquad]
private lemma sum_Ico_rev_572 {k bL tL R0 : ℕ} (hR0 : R0 ≤ k) (hbL : bL ≤ k - R0)
    (htL1 : 1 ≤ tL) (htL : tL ≤ k - R0 + 1) :
    ∑ i ∈ Finset.Ico bL tL, 572 * (k - i) =
      ∑ r ∈ Finset.Icc (R0 + (k - R0 + 1 - tL)) (k - bL), 572 * r := by
  apply Finset.sum_bij (fun i _ => k - i)
  · intro i hi'; rw [Finset.mem_Ico] at hi'; rw [Finset.mem_Icc]; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
  · intro r hr; rw [Finset.mem_Icc] at hr
    exact ⟨k - r, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro _ _; rfl
private lemma sum_Ico_shift_572 (R0 tR : ℕ) :
    ∑ j ∈ Finset.Ico 8 tR, 572 * (R0 + j) =
      ∑ r ∈ Finset.Ico (R0 + 8) (R0 + tR), 572 * r := by
  apply Finset.sum_bij (fun j _ => R0 + j)
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro j₁ _ j₂ _ heq; omega
  · intro r hr; rw [Finset.mem_Ico] at hr
    exact ⟨r - R0, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro _ _; rfl
private lemma sum_Icc_le_Ico_add_Icc (f : ℕ → ℕ) (lo mid hi : ℕ) :
    ∑ r ∈ Finset.Icc lo hi, f r ≤
      ∑ r ∈ Finset.Ico lo mid, f r + ∑ r ∈ Finset.Icc mid hi, f r := by
  by_cases hmid : mid ≤ hi + 1
  · have hdisj : Disjoint (Finset.Ico lo mid) (Finset.Icc mid hi) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      rw [Finset.mem_Ico] at hr1; rw [Finset.mem_Icc] at hr2; omega
    have hun : Finset.Icc lo hi ⊆ Finset.Ico lo mid ∪ Finset.Icc mid hi := by
      intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
    calc ∑ r ∈ Finset.Icc lo hi, f r
        ≤ ∑ r ∈ Finset.Ico lo mid ∪ Finset.Icc mid hi, f r := Finset.sum_le_sum_of_subset hun
      _ = _ := Finset.sum_union hdisj
  · have hsub : Finset.Icc lo hi ⊆ Finset.Ico lo mid := by
      intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ico]; omega
    exact le_trans (Finset.sum_le_sum_of_subset hsub) (Nat.le_add_right _ _)
private lemma two_mul_sum_Icc (lo hi : ℕ) (h : lo ≤ hi) :
    2 * ∑ r ∈ Finset.Icc lo hi, r = (hi - lo + 1) * (lo + hi) := by
  have hbij : ∑ r ∈ Finset.Icc lo hi, r = ∑ r ∈ Finset.Icc lo hi, (lo + hi - r) := by
    apply Finset.sum_bij (fun r _ => lo + hi - r)
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨lo + hi - r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr; omega
  calc 2 * ∑ r ∈ Finset.Icc lo hi, r
      = ∑ r ∈ Finset.Icc lo hi, r + ∑ r ∈ Finset.Icc lo hi, (lo + hi - r) := by rw [two_mul, ← hbij]
    _ = ∑ r ∈ Finset.Icc lo hi, (r + (lo + hi - r)) := (Finset.sum_add_distrib).symm
    _ = ∑ _r ∈ Finset.Icc lo hi, (lo + hi) := by
        apply Finset.sum_congr rfl
        intro r hr; rw [Finset.mem_Icc] at hr; omega
    _ = (Finset.Icc lo hi).card * (lo + hi) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (hi - lo + 1) * (lo + hi) := by rw [Nat.card_Icc]; congr 1; omega
private lemma LSeq_WSeq_sum_union {k R0 bL tL : ℕ} (hR0 : 200 ≤ R0) (hR0le : R0 ≤ k)
    (hRk : 100 * k ≤ 142 * R0) (hbL : bL ≤ k - R0) (h8k : R0 + 8 ≤ k) (hL6 : 6 * R0 ≤ LSeq k bL)
    (htL1 : 1 ≤ tL) (htL2 : tL ≤ k - R0 + 1) (hlohi : R0 + 8 ≤ k - bL) :
    6000 * R0 + ∑ r ∈ Finset.Icc (R0 + 8) (k - bL), 572 * r ≤
      1000 * (LSeq k tL + WSeq R0 (k - R0 + 1 - tL)) := by
  let tR := k - R0 + 1 - tL
  by_cases hLcase : bL ≤ tL
  · by_cases hRcase : 8 ≤ tR
    · have hLsum := LSeq_sum_ge (by omega) hR0le hRk hL6 tL hLcase htL2
      have hWsum := WSeq_sum_ge (k := k) (R0 := R0) hR0 hRk h8k tR hRcase (Nat.sub_le _ _)
      rw [sum_Ico_rev_572 hR0le hbL htL1 htL2] at hLsum
      rw [sum_Ico_shift_572 R0 tR] at hWsum
      have hsplit := sum_Icc_le_Ico_add_Icc (fun r => 572 * r) (R0 + 8) (R0 + tR) (k - bL)
      change 6000 * R0 + ∑ r ∈ Finset.Icc (R0 + 8) (k - bL), 572 * r ≤ 1000 * (LSeq k tL + WSeq R0 tR)
      linarith only [hLsum, hWsum, hsplit]
    · have hLsum := LSeq_sum_ge (by omega) hR0le hRk hL6 tL hLcase htL2
      rw [sum_Ico_rev_572 hR0le hbL htL1 htL2] at hLsum
      have hsub : Finset.Icc (R0 + 8) (k - bL) ⊆ Finset.Icc (R0 + tR) (k - bL) := by
        intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun r => 572 * r)
      change 6000 * R0 + ∑ r ∈ Finset.Icc (R0 + 8) (k - bL), 572 * r ≤ 1000 * (LSeq k tL + WSeq R0 tR)
      linarith only [hLsum, hle]
  · have hRcase : 8 ≤ tR := by omega
    have hWsum := WSeq_sum_ge (k := k) (R0 := R0) hR0 hRk h8k tR hRcase (Nat.sub_le _ _)
    rw [sum_Ico_shift_572 R0 tR] at hWsum
    have hsub : Finset.Icc (R0 + 8) (k - bL) ⊆ Finset.Ico (R0 + 8) (R0 + tR) := by
      intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ico]; omega
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun r => 572 * r)
    change 6000 * R0 + ∑ r ∈ Finset.Icc (R0 + 8) (k - bL), 572 * r ≤ 1000 * (LSeq k tL + WSeq R0 tR)
    linarith only [hWsum, hle]
private lemma LSeq_add_WSeq_gt_large {k : ℕ} (hk : 371 ≤ k) :
    ∀ tL, 1 ≤ tL → tL ≤ k - R0OfK k + 1 →
      (k * k) / 9 < LSeq k tL + WSeq (R0OfK k) (k - R0OfK k + 1 - tL) := by
  intro tL htL1 htL2
  let R0 := R0OfK k
  have hR0sq := R0OfK_sq_ge k
  have hR0pred := R0OfK_pred_sq_lt k (by omega)
  have hR0le : R0 ≤ k := R0OfK_le_k k (by omega)
  have hR0ge : 262 ≤ R0 := by nlinarith only [hk, hR0sq]
  have hRk : 100 * k ≤ 142 * R0 := by nlinarith only [hR0sq]
  have hRk1000 : 1000 * k ≤ 1415 * R0 := by nlinarith only [hR0sq]
  have hR0ub1000 : 1000 * R0 ≤ 708 * k + 1000 := by
    have hpredZ : 2 * ((R0 : ℤ) - 1) * ((R0 : ℤ) - 1) < (k : ℤ) * (k : ℤ) := by
      have hs : ((R0 - 1 : ℕ) : ℤ) = (R0 : ℤ) - 1 := by omega
      zify at hR0pred; rw [hs] at hR0pred; exact hR0pred
    have h1 : (1000 : ℤ) * ((R0 : ℤ) - 1) ≤ 708 * (k : ℤ) := by nlinarith only [hpredZ]
    omega
  obtain ⟨b1, hpow, hb1_ub⟩ : ∃ b1 : ℕ, 4 ^ b1 * R0 ≤ 2 * 7 ^ b1 ∧
      (b1 ≤ 10 ∨ (760 ≤ k ∧ 30 * (b1 + 12) ≤ k + 360)) := by
    by_cases hk759 : k ≤ 759
    · refine ⟨10, ?_, Or.inl (le_refl 10)⟩
      have hR0le538 : R0 ≤ 538 := by omega
      have : 4 ^ 10 * 538 ≤ 2 * 7 ^ 10 := by norm_num
      nlinarith only [hR0le538, this]
    · by_cases hk1446 : k ≤ 1446
      · refine ⟨12, ?_, Or.inr ⟨by omega, by omega⟩⟩
        have hR0le1024 : R0 ≤ 1024 := by omega
        have : 4 ^ 12 * 1024 ≤ 2 * 7 ^ 12 := by norm_num
        nlinarith only [hR0le1024, this]
      · let m := Nat.log 2 R0
        let q := m / 2 + 1
        refine ⟨3 * q, ?_, Or.inr ⟨by omega, ?_⟩⟩
        · have hR0lt : R0 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) R0
          have hpow2 : 2 ^ (m + 1) ≤ 4 ^ q := by
            calc 2 ^ (m + 1) ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = (2 ^ 2) ^ q := by rw [pow_mul]
              _ = 4 ^ q := by norm_num
          have h4 : 4 ^ (3 * q) = 64 ^ q := by show 4 ^ (3 * q) = (4 ^ 3) ^ q; rw [pow_mul]
          have h7 : 7 ^ (3 * q) = 343 ^ q := by show 7 ^ (3 * q) = (7 ^ 3) ^ q; rw [pow_mul]
          have hle : 256 ^ q ≤ 343 ^ q := Nat.pow_le_pow_left (by norm_num) q
          rw [h4, h7]
          calc 64 ^ q * R0 ≤ 64 ^ q * 4 ^ q := Nat.mul_le_mul_left _ (le_trans (le_of_lt hR0lt) hpow2)
            _ = (64 * 4) ^ q := (Nat.mul_pow 64 4 q).symm
            _ ≤ 343 ^ q := hle
            _ ≤ 2 * 343 ^ q := by omega
        · have hlog : m < k / 60 := by
            apply Nat.log_lt_of_lt_pow (by omega)
            have hq60 : 10 ≤ k / 60 := by omega
            have hp := linear_lt_pow_div60 (k / 60) hq60
            have : k < 60 * (k / 60) + 60 := by omega
            omega
          omega
  let bL := b1 + 12
  have hbL_le : bL ≤ k - R0 := by rcases hb1_ub with h | ⟨_, h⟩ <;> omega
  have h8k : R0 + 8 ≤ k := by omega
  have hL6 : 6 * R0 ≤ LSeq k bL := LSeq_reaches_6R0 (by omega) hRk hbL_le hpow
  let lo := R0 + 8
  let hi := k - bL
  have hlohi : lo ≤ hi := by rcases hb1_ub with h | ⟨_, h⟩ <;> omega
  have hmain := LSeq_WSeq_sum_union (by omega) hR0le hRk hbL_le h8k hL6 htL1 htL2 hlohi
  have hsum_572 : ∑ r ∈ Finset.Icc lo hi, 572 * r = 286 * ((hi - lo + 1) * (lo + hi)) := by
    rw [← Finset.mul_sum]
    have : 572 = 286 * 2 := by norm_num
    rw [this, mul_assoc, two_mul_sum_Icc lo hi hlohi]
  have hgt_alg : 1000 * ((k * k) / 9) < 6000 * R0 + ∑ r ∈ Finset.Icc lo hi, 572 * r := by
    have hdiv9 : 9 * ((k * k) / 9) ≤ k * k := Nat.mul_div_le (k * k) 9
    have hlo_ub : 1000 * lo ≤ 708 * k + 9000 := by dsimp only [lo]; linarith only [hR0ub1000]
    have hdiff_sq : (hi : ℤ) ^ 2 - (lo : ℤ) ^ 2 ≤ ((hi - lo + 1 : ℕ) : ℤ) * ((lo + hi : ℕ) : ℤ) := by
      have : ((hi - lo + 1 : ℕ) : ℤ) = (hi : ℤ) - (lo : ℤ) + 1 := by omega
      have hnn : (0 : ℤ) ≤ (lo : ℤ) + (hi : ℤ) := by positivity
      rw [this]; push_cast; nlinarith only [hnn]
    have hfinal_Z : (1000 : ℤ) * (k : ℤ) ^ 2 <
        9 * (6000 * (R0 : ℤ) + 286 * ((hi : ℤ) ^ 2 - (lo : ℤ) ^ 2)) := by
      rcases hb1_ub with hb1_10 | ⟨hk760, hb1_30⟩
      · exact mid_k_quad_ineq (k : ℤ) (R0 : ℤ) (lo : ℤ) (hi : ℤ)
          (by exact_mod_cast hk) (by exact_mod_cast hRk1000)
          (by exact_mod_cast hlo_ub) (by omega) (Nat.cast_nonneg _)
      · exact large_k_quad_ineq (k : ℤ) (R0 : ℤ) (lo : ℤ) (hi : ℤ)
          (by exact_mod_cast hk760) (by exact_mod_cast hRk1000)
          (by exact_mod_cast hlo_ub) (by omega) (Nat.cast_nonneg _)
    have h9 : (9 : ℤ) * (((k * k) / 9 : ℕ) : ℤ) ≤ (k : ℤ) ^ 2 := by
      have : 9 * ((k * k) / 9) ≤ k ^ 2 := by rw [sq]; exact hdiv9
      exact_mod_cast this
    have hsumZ : ((∑ r ∈ Finset.Icc lo hi, 572 * r : ℕ) : ℤ) =
        286 * (((hi - lo + 1 : ℕ) : ℤ) * ((lo + hi : ℕ) : ℤ)) := by
      rw [hsum_572]; push_cast; rfl
    have : (1000 : ℤ) * (((k * k) / 9 : ℕ) : ℤ) <
        6000 * (R0 : ℤ) + ((∑ r ∈ Finset.Icc lo hi, 572 * r : ℕ) : ℤ) := by
      rw [hsumZ]; linarith only [hfinal_Z, h9, hdiff_sq]
    exact_mod_cast this
  have h1000 : 1000 * ((k * k) / 9) < 1000 * (LSeq k tL + WSeq R0 (k - R0 + 1 - tL)) :=
    lt_of_lt_of_le hgt_alg hmain
  exact Nat.lt_of_mul_lt_mul_left h1000
private lemma LSeq_add_WSeq_gt_all {k : ℕ} (hk : 18 ≤ k) :
    ∀ tL, 1 ≤ tL → tL ≤ k - R0OfK k + 1 →
      LSeq k (tL - 1) ≤ ((k * k) / 9) / 2 →
      (k * k) / 9 < LSeq k tL + WSeq (R0OfK k) (k - R0OfK k + 1 - tL) := by
  intro tL htL1 htL2 hhalf
  by_cases hsmall : k ≤ 370
  · have hc := checkK_small hk hsmall
    unfold checkK at hc
    simp only [forceNat_eq, fMonoFast_eq] at hc
    let R0 := R0OfK k
    let T := k - R0 + 1
    have hTle : T ≤ 2 ^ 7 := by
      have h1 : R0 ≤ k := R0OfK_le_k k (by omega)
      have hsq := R0OfK_sq_ge k
      have h2 : 100 * k ≤ 142 * R0 := by nlinarith only [hsq]
      omega
    obtain ⟨wt, hweq, hlen, hget⟩ := buildWTree_spec R0 7 T 0 hTle
    have hweq' : buildWTree R0 7 T 0 (sigmaStarMin (R0 - 1)) = .mk (WSeq R0 (0 + T)) wt := hweq
    rw [hweq'] at hc
    dsimp only at hc
    have hc' : (checkWTree k ((k * k) / 9) 0 (LSeq k 0) (LSeq k 1) wt).isOk = true := hc
    obtain ⟨_, hspec⟩ := checkWTree_spec k ((k * k) / 9) wt 0 hc'
    have hstep := hspec (tL - 1) (by rw [hlen]; omega)
    have hget' : wt.toList[tL - 1]'(by rw [hlen]; omega) = WSeq R0 (T - tL) := by
      have hg := hget (tL - 1) (by rw [hlen]; omega)
      have hidx : 0 + T - 1 - (tL - 1) = T - tL := by omega
      rw [hidx] at hg; exact hg
    rw [zero_add, show tL - 1 + 1 = tL by omega, hget'] at hstep
    by_contra hle
    push Not at hle
    exact hstep ⟨hhalf, hle⟩
  · exact LSeq_add_WSeq_gt_large (by omega) tL htL1 htL2

/-! #### Main cyclic zero-sum-free bound `|B|^2 < 9 |G|` and `erdos_131.variants.elrss` -/
private lemma seq_step_contra {k n : ℕ} (hk18 : 18 ≤ k) (hn2 : 2 ≤ n) (hn_le : n ≤ (k * k) / 9)
    (hR0ge13 : 13 ≤ R0OfK k) (hR0le : R0OfK k ≤ k)
    {s : ℕ → ℕ} (hs0 : s 0 = 1)
    (hstep : ∀ i < k - R0OfK k + 1, s i + fMono (min (s i) (n - s i)) (k - i) ≤ s (i + 1))
    (hsle : ∀ i ≤ k - R0OfK k + 1, s i ≤ n)
    (hsT_ub : s (k - R0OfK k + 1) + sigmaStarMin (R0OfK k - 1) ≤ n) : False := by
  let R0 := R0OfK k
  let T := k - R0 + 1
  have hs_mono : ∀ i j, i ≤ j → j ≤ T → s i ≤ s j := by
    intro i j hij hjT
    induction hij with
    | refl => exact le_refl _
    | @step m hm ih =>
      exact le_trans (ih (Nat.le_of_succ_le hjT))
        (le_trans (Nat.le_add_right _ _) (hstep m (Nat.lt_of_succ_le hjT)))
  let leftSet := (Finset.range T).filter (fun i => s i ≤ n / 2)
  have hTpos : 0 < T := Nat.succ_pos _
  have h0left : 0 ∈ leftSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hTpos, by
    rw [hs0]; exact Nat.div_pos hn2 (by norm_num)⟩
  let tL := leftSet.card
  have htL1 : 1 ≤ tL := Finset.card_pos.mpr ⟨0, h0left⟩
  have htL2 : tL ≤ T := le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  have hleft_eq : leftSet = Finset.range tL := by
    have hsub : ∀ i ∈ leftSet, i < tL := by
      intro i hi
      have hiT : i < T := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hsi : s i ≤ n / 2 := (Finset.mem_filter.mp hi).2
      have hsub_r : Finset.range (i + 1) ⊆ leftSet := by
        intro j hj; rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_of_lt_succ hj) hiT),
          le_trans (hs_mono j i (Nat.le_of_lt_succ hj) hiT.le) hsi⟩
      have hle := Finset.card_le_card hsub_r
      rw [Finset.card_range] at hle; exact hle
    exact Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_range.mpr (hsub i hi))
      (by rw [Finset.card_range])
  have hs_left : ∀ i < tL, s i ≤ n / 2 := fun i hi => by
    have hmem : i ∈ leftSet := hleft_eq.symm ▸ Finset.mem_range.mpr hi
    exact (Finset.mem_filter.mp hmem).2
  have hs_right : ∀ i, tL ≤ i → i < T → n / 2 < s i := by
    intro i hi1 hi2
    by_contra hle; push Not at hle
    have : i ∈ leftSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, hle⟩
    rw [hleft_eq, Finset.mem_range] at this
    exact not_lt.mpr hi1 this
  have hL_le : ∀ i ≤ tL, LSeq k i ≤ s i := by
    intro i
    induction i with
    | zero => intro _; rw [LSeq, hs0]
    | succ i ih =>
      intro hi
      have hih := ih (Nat.le_of_succ_le hi)
      have hsi_half := hs_left i hi
      have hmin : min (s i) (n - s i) = s i := min_eq_left (by omega)
      have hst := hstep i (lt_of_lt_of_le hi htL2)
      rw [hmin] at hst
      have hfm := fMono_mono (u₁ := LSeq k i) (u₂ := s i) (R := k - i) (by omega) hih
      exact le_trans (Nat.add_le_add hih hfm) hst
  have hW_le : ∀ j ≤ T - tL, WSeq R0 j ≤ n - s (T - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [WSeq, Nat.sub_zero]
      exact Nat.le_sub_of_add_le' hsT_ub
    | succ j ih =>
      intro hj
      have hih := ih (Nat.le_of_succ_le hj)
      let idx := T - (j + 1)
      have hidx_ge : tL ≤ idx := by omega
      have hidx_lt : idx < T := by omega
      have hidx_succ : idx + 1 = T - j := by omega
      have hgt := hs_right idx hidx_ge hidx_lt
      have hmin : min (s idx) (n - s idx) = n - s idx := min_eq_right (by omega)
      have hst := hstep idx hidx_lt
      rw [hmin, hidx_succ] at hst
      have hle_w : n - s (T - j) ≤ n - s idx :=
        Nat.sub_le_sub_left (hs_mono idx (T - j) (by omega) (Nat.sub_le _ _)) n
      have hfm := fMono_mono (u₁ := WSeq R0 j) (u₂ := n - s idx) (R := R0 + j)
        (by omega) (le_trans hih hle_w)
      have hRk_eq : k - idx = R0 + j := by omega
      rw [hRk_eq] at hst
      have hsT_le := hsle (T - j) (Nat.sub_le _ _)
      have hadd : WSeq R0 j + fMono (WSeq R0 j) (R0 + j) ≤ n - s idx := by omega
      exact hadd
  have hL_tL := hL_le tL (le_refl tL)
  have hW_tR := hW_le (T - tL) (le_refl (T - tL))
  rw [Nat.sub_sub_self htL2] at hW_tR
  have hL_prev : LSeq k (tL - 1) ≤ ((k * k) / 9) / 2 :=
    le_trans (hL_le (tL - 1) (Nat.sub_le _ _))
      (le_trans (hs_left (tL - 1) (Nat.sub_lt htL1 zero_lt_one)) (Nat.div_le_div_right hn_le))
  have hcontra := LSeq_add_WSeq_gt_all hk18 tL htL1 htL2 hL_prev
  have hs_tL_le := hsle tL htL2
  have hsum_le : LSeq k tL + WSeq R0 (T - tL) ≤ n := by
    calc LSeq k tL + WSeq R0 (T - tL) ≤ s tL + (n - s tL) := Nat.add_le_add hL_tL hW_tR
      _ = n := Nat.add_sub_of_le hs_tL_le
  exact not_le.mpr hcontra (le_trans hsum_le hn_le)
private lemma exists_greedy_chain {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : AlmostOddTorsion G) {B : Finset G} (hz : ZeroSumFree B) {R0 : ℕ}
    (hR0ge13 : 13 ≤ R0) (hR0le : R0 ≤ B.card)
    (hgen_of_ge : ∀ R ⊆ B, R0 ≤ R.card → AddSubgroup.closure (R : Set G) = ⊤) :
    ∀ m ≤ B.card - R0 + 1, ∃ X : Finset G, X ⊆ B ∧ X.card = m ∧
      ∃ s : ℕ → ℕ, s 0 = 1 ∧ s m = (sigma X).card ∧
        (∀ i < m, s i + fMono (min (s i) (Fintype.card G - s i)) (B.card - i) ≤ s (i + 1)) ∧
        (∀ i ≤ m, s i ≤ Fintype.card G) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨∅, Finset.empty_subset B, rfl, fun _ => 1, rfl, by simp [sigma],
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => Fintype.card_pos⟩
  | succ m ihm =>
    intro hmT
    obtain ⟨X, hXB, hXcard, s, hs0, hsm, hstep, hsle⟩ := ihm (Nat.le_of_succ_le hmT)
    let R := B \ X
    have hdisj : Disjoint X R := Finset.disjoint_sdiff
    have hunion : X ∪ R = B := Finset.union_sdiff_of_subset hXB
    have hRcard : R.card = B.card - m := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXB, hXcard]
    have hRge : R0 ≤ R.card := by omega
    have hgen := hgen_of_ge R Finset.sdiff_subset hRge
    obtain ⟨r, hrR, hrstep⟩ := exists_greedy_step hG hdisj (hunion.symm ▸ hz) (le_trans hR0ge13 hRge) hgen
    have hrB : r ∈ B := (Finset.mem_sdiff.mp hrR).1
    have hrnotX : r ∉ X := (Finset.mem_sdiff.mp hrR).2
    let X' := insert r X
    have hX'B : X' ⊆ B := Finset.insert_subset hrB hXB
    have hX'card : X'.card = m + 1 := by rw [Finset.card_insert_of_notMem hrnotX, hXcard]
    let s' : ℕ → ℕ := fun i => if i ≤ m then s i else (sigma X').card
    refine ⟨X', hX'B, hX'card, s', by simp [s', hs0], by simp [s'], ?_, ?_⟩
    · intro i hi
      by_cases him : i < m
      · simp only [s', him.le, Nat.succ_le_of_lt him, ↓reduceIte]
        exact hstep i him
      · have him_eq : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hi) (not_lt.mp him)
        subst him_eq
        simp only [s', le_refl i, Nat.not_succ_le_self i, ↓reduceIte]
        rw [hsm, ← hRcard]; exact hrstep
    · intro i _
      simp only [s']
      split_ifs with him
      · exact hsle i him
      · exact Finset.card_le_univ _
private lemma card_sq_lt_nine_mul_card_of_zeroSumFree :
    ∀ n : ℕ, ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G = n → AlmostOddTorsion G →
      ∀ B : Finset G, ZeroSumFree B → B.card ^ 2 < 9 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hGn hG B hz
    have hn0 : 0 < n := by rw [← hGn]; exact Fintype.card_pos
    by_cases hn35 : n ≤ 35
    · have hhalf := card_le_half_of_zeroSumFree hG hz
      rw [hGn] at hhalf
      nlinarith only [hn0, hn35, hhalf]
    · push Not at hn35
      by_contra hge
      push Not at hge
      let k := B.card
      have hk18 : 18 ≤ k := by nlinarith only [hn35, hge]
      let R0 := R0OfK k
      let T := k - R0 + 1
      have hR0sq := R0OfK_sq_ge k
      have hR0le : R0 ≤ k := R0OfK_le_k k (by omega)
      have hR0ge13 : 13 ≤ R0 := by nlinarith only [hk18, hR0sq]
      have hn_le : n ≤ (k * k) / 9 := by
        have : 9 * n ≤ k * k := by simpa [sq] using hge
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith only [this])
      have hgen_of_ge : ∀ R ⊆ B, R0 ≤ R.card → AddSubgroup.closure (R : Set G) = ⊤ := by
        intro R hRB hRcard
        by_contra hne
        let H := AddSubgroup.closure (R : Set G)
        classical
        have hHlt : Fintype.card H < n := by
          rw [← hGn]
          exact Fintype.card_lt_of_injective_not_surjective (Subtype.val : H → G)
            Subtype.val_injective (fun hsurj => hne (eq_top_iff.mpr fun g _ =>
              let ⟨⟨x, hx⟩, hgx⟩ := hsurj g; hgx ▸ hx))
        have hHdiv : Fintype.card H ∣ n := by
          rw [← hGn]
          simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_addSubgroup_dvd_card H
        have hHhalf : 2 * Fintype.card H ≤ n := by
          obtain ⟨q, hq⟩ := hHdiv
          have hq2 : 2 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hqpos
            · linarith only [hn0, hq]
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hqpos) with h1 | hqgt
              · rw [← h1] at hq; simp only [Nat.succ_eq_add_one, zero_add, mul_one] at hq
                exact absurd hq.symm (ne_of_lt hHlt)
              · exact hqgt
          nlinarith only [hq, hq2]
        let RH : Finset H := Finset.univ.filter (fun x : H => (x : G) ∈ R)
        have hRHcard : RH.card = R.card := by
          apply Finset.card_bij (fun (x : H) _ => (x : G))
          · intro x hx; exact (Finset.mem_filter.mp hx).2
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro r hr
            exact ⟨⟨r, AddSubgroup.subset_closure hr⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
        have hRHzsf : ZeroSumFree RH := by
          intro S hS hneS hsum
          let SG : Finset G := S.image (Subtype.val : H → G)
          have hSGsub : SG ⊆ B := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            exact hRB (Finset.mem_filter.mp (hS hy)).2
          have hSGsum : ∑ x ∈ SG, x = 0 := by
            rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
            exact_mod_cast hsum
          exact hz SG hSGsub (hneS.image _) hSGsum
        have hihH := ih (Fintype.card H) hHlt H rfl (almostOddTorsion_subgroup hG H) RH hRHzsf
        rw [hRHcard] at hihH
        have : 9 * (2 * Fintype.card H) ≤ 9 * n := Nat.mul_le_mul_left 9 hHhalf
        nlinarith only [hihH, this, hge, hR0sq, hRcard]
      obtain ⟨XT, hXTB, hXTcard, s, hs0, hsT, hstep, hsle⟩ :=
        exists_greedy_chain hG hz hR0ge13 hR0le hgen_of_ge T (le_refl T)
      rw [hGn] at hstep hsle
      have hsT_ub : s T + sigmaStarMin (R0 - 1) ≤ n := by
        let RT := B \ XT
        have hdisj : Disjoint XT RT := Finset.disjoint_sdiff
        have hunion : XT ∪ RT = B := Finset.union_sdiff_of_subset hXTB
        have hRTcard : RT.card = R0 - 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXTB, hXTcard]; omega
        have h1 := card_sigma_add_card_sigmaStar_le hdisj (hunion.symm ▸ hz)
        have h2 := card_sigmaStar_ge_min hG (R0 - 1) RT hRTcard (hz.subset Finset.sdiff_subset)
        rw [hGn, ← hsT] at h1; exact le_trans (Nat.add_le_add_left h2 _) h1
      exact seq_step_contra hk18 (by omega) hn_le hR0ge13 hR0le hs0 hstep hsle hsT_ub

/-- Erdős, Lev, Rauzy, Sándor and Sárközy [ELRSS99] proved $F(N) < 3 N^{1/2} + 1$. -/
theorem erdos_131.variants.elrss (N : ℕ) : (F N : ℝ) < 3 * Real.sqrt N + 1 := by
  obtain ⟨A, hAsub, hAnd, hAcard⟩ := exists_card_eq_F N
  rw [← hAcard]
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith [Real.sqrt_nonneg (N : ℝ)]
  · let a := A.max' hne
    have haA : a ∈ A := Finset.max'_mem A hne
    have haIcc := Finset.mem_Icc.mp (hAsub haA)
    have ha_pos : 0 < a := by omega
    have : NeZero a := ⟨by omega⟩
    let B : Finset (ZMod a) := (A.erase a).image (fun x : ℕ => (x : ZMod a))
    have hinj : Set.InjOn (fun x : ℕ => (x : ZMod a)) (A.erase a : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxm := Finset.mem_erase.mp hx
      have hym := Finset.mem_erase.mp hy
      have hxlt : x < a := lt_of_le_of_ne (Finset.le_max' A x hxm.2) hxm.1
      have hylt : y < a := lt_of_le_of_ne (Finset.le_max' A y hym.2) hym.1
      have h1 : ((x : ZMod a)).val = x := ZMod.val_natCast_of_lt hxlt
      have h2 : ((y : ZMod a)).val = y := ZMod.val_natCast_of_lt hylt
      rw [← h1, ← h2, hxy]
    have hBcard : B.card = A.card - 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem haA]
    have hBzsf : ZeroSumFree B := by
      intro S hSB hSne hSsum
      let S₀ : Finset ℕ := (A.erase a).filter (fun x => (x : ZMod a) ∈ S)
      have hS₀sub : S₀ ⊆ A.erase a := Finset.filter_subset _ _
      have hS₀img : S₀.image (fun x : ℕ => (x : ZMod a)) = S := by
        ext z
        simp only [S₀, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hxz⟩, rfl⟩; exact hxz
        · intro hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hSB hz)
          exact ⟨x, ⟨hx, hz⟩, rfl⟩
      have hS₀ne : S₀.Nonempty := by
        obtain ⟨z, hz⟩ := hSne
        rw [← hS₀img] at hz
        obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hz
        exact ⟨x, hx⟩
      have hdiv : a ∣ ∑ x ∈ S₀, x := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
        have hsum_img : ∑ z ∈ S₀.image (fun x : ℕ => (x : ZMod a)), z = ∑ x ∈ S₀, (x : ZMod a) :=
          Finset.sum_image (fun x hx y hy hxy => hinj (hS₀sub hx) (hS₀sub hy) hxy)
        rw [← hsum_img, hS₀img]
        exact hSsum
      exact hAnd a haA S₀ hS₀sub hS₀ne hdiv
    have hsq := card_sq_lt_nine_mul_card_of_zeroSumFree a (ZMod a) (ZMod.card a)
      (almostOddTorsion_zmod a) B hBzsf
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr hne
    have hBsqR : ((B.card : ℝ)) ^ 2 < (3 * Real.sqrt (N : ℝ)) ^ 2 := by
      have haN : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haIcc.2
      have hsqR : ((B.card : ℝ)) ^ 2 < 9 * (a : ℝ) := by exact_mod_cast hsq
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      linarith only [haN, hsqR]
    have hBlt : (B.card : ℝ) < 3 * Real.sqrt (N : ℝ) := by
      nlinarith only [hBsqR, Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) B.card]
    have hAcast : (A.card : ℝ) = (B.card : ℝ) + 1 := by
      rw [hBcard]; exact_mod_cast (Nat.sub_add_cancel hApos).symm
    linarith only [hBlt, hAcast]

/-! ### Part 2: Main conjecture `erdos_131` via clean-room `F(N) ≤ C * N^{0.45}` -/

/-! #### Non-averaging sets and basic invariance -/
private def NonAvg {M : Type*} [AddCommGroup M] [DecidableEq M] (A : Finset M) : Prop :=
  ∀ a ∈ A, ∀ S ⊆ A.erase a, S.Nonempty → ∑ x ∈ S, (x - a) ≠ 0
private lemma NonAvg.subset {M : Type*} [AddCommGroup M] [DecidableEq M] {A B : Finset M}
    (h : B ⊆ A) (hA : NonAvg A) : NonAvg B := by
  intro a ha S hS hne; exact hA a (h ha) S (hS.trans (Finset.erase_subset_erase a h)) hne
private lemma NonAvg.zeroSumFree_shift {M : Type*} [AddCommGroup M] [DecidableEq M]
    {A : Finset M} (hA : NonAvg A) {a₀ : M} (ha₀ : a₀ ∈ A) :
    ZeroSumFree ((A.erase a₀).image (fun x => x - a₀)) := by
  intro T hT hne hsum
  let S : Finset M := (A.erase a₀).filter (fun x => x - a₀ ∈ T)
  have hSsub : S ⊆ A.erase a₀ := Finset.filter_subset _ _
  have hSimg : S.image (fun x => x - a₀) = T := by
    ext z
    simp only [S, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxz⟩, rfl⟩; exact hxz
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT hz)
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    rw [← hSimg] at hz
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hz
    exact ⟨x, hx⟩
  have hsumS : ∑ x ∈ S, (x - a₀) = 0 := by
    have hinj : Set.InjOn (fun x : M => x - a₀) (S : Set M) := fun _ _ _ _ h => sub_left_injective h
    have hsi : ∑ z ∈ S.image (fun x => x - a₀), z = ∑ x ∈ S, (x - a₀) := Finset.sum_image hinj
    rw [← hsi, hSimg]; exact hsum
  exact hA a₀ ha₀ S hSsub hSne hsumS
private lemma NonAvg.image_add {M : Type*} [AddCommGroup M] [DecidableEq M]
    {A : Finset M} (hA : NonAvg A) (t : M) : NonAvg (A.image (· + t)) := by
  intro b hb S hS hne hsum
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hb
  let S₀ : Finset M := (A.erase a).filter (fun x => x + t ∈ S)
  have hS₀sub : S₀ ⊆ A.erase a := Finset.filter_subset _ _
  have hS₀img : S₀.image (· + t) = S := by
    ext y
    simp only [S₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      have hy' := hS hy
      rw [Finset.mem_erase] at hy'
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy'.2
      have hxa : x ≠ a := fun h => hy'.1 (by rw [h])
      exact ⟨x, ⟨Finset.mem_erase.mpr ⟨hxa, hxA⟩, hy⟩, rfl⟩
  have hS₀ne : S₀.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    rw [← hS₀img] at hy
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx⟩
  have hsum₀ : ∑ x ∈ S₀, (x - a) = 0 := by
    have hinj : Set.InjOn (· + t) (S₀ : Set M) := fun _ _ _ _ h => add_left_injective t h
    rw [← hS₀img, Finset.sum_image hinj] at hsum
    simpa [add_sub_add_right_eq_sub] using hsum
  exact hA a haA S₀ hS₀sub hS₀ne hsum₀
private lemma NonAvg.image_hom {M N : Type*} [AddCommGroup M] [DecidableEq M]
    [AddCommGroup N] [DecidableEq N]
    {A : Finset M} (hA : NonAvg A) (φ : M →+ N) (hinj : Function.Injective φ) :
    NonAvg (A.image φ) := by
  intro b hb S hS hne hsum
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hb
  classical
  let S₀ : Finset M := (A.erase a).filter (fun x => φ x ∈ S)
  have hS₀sub : S₀ ⊆ A.erase a := Finset.filter_subset _ _
  have hS₀img : S₀.image φ = S := by
    ext y
    simp only [S₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      have hy' := hS hy
      rw [Finset.mem_erase] at hy'
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy'.2
      have hxa : x ≠ a := fun h => hy'.1 (by rw [h])
      exact ⟨x, ⟨Finset.mem_erase.mpr ⟨hxa, hxA⟩, hy⟩, rfl⟩
  have hS₀ne : S₀.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    rw [← hS₀img] at hy
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx⟩
  have hsum₀ : ∑ x ∈ S₀, (x - a) = 0 := by
    rw [← hS₀img, Finset.sum_image (fun _ _ _ _ h => hinj h)] at hsum
    have hmap : φ (∑ x ∈ S₀, (x - a)) = 0 := by
      rw [map_sum]
      simpa [map_sub] using hsum
    exact hinj (by rw [hmap, map_zero])
  exact hA a haA S₀ hS₀sub hS₀ne hsum₀
private lemma nonAvg_of_nonDividing {A : Finset ℕ} (hnd : NonDividing A) :
    NonAvg (A.image (fun x : ℕ => (x : ℤ))) := by
  intro b hb S hS hne hsum
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hb
  let S₀ : Finset ℕ := (A.erase a).filter (fun x : ℕ => (x : ℤ) ∈ S)
  have hS₀sub : S₀ ⊆ A.erase a := Finset.filter_subset _ _
  have hS₀img : S₀.image (fun x : ℕ => (x : ℤ)) = S := by
    ext y
    simp only [S₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      have hy' := hS hy
      rw [Finset.mem_erase] at hy'
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy'.2
      have hxa : x ≠ a := fun h => hy'.1 (by rw [h])
      exact ⟨x, ⟨Finset.mem_erase.mpr ⟨hxa, hxA⟩, hy⟩, rfl⟩
  have hS₀ne : S₀.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    rw [← hS₀img] at hy
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx⟩
  have hsum_eq : ∑ x ∈ S₀, x = S₀.card * a := by
    rw [← hS₀img, Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_eq_zero] at hsum
    rw [← Nat.cast_sum, ← Nat.cast_mul] at hsum; exact Nat.cast_injective hsum
  exact hnd a haA S₀ hS₀sub hS₀ne ⟨S₀.card, by rw [mul_comm]; exact hsum_eq⟩

/-! #### Elementary analytic and finite Fourier lift on `Fin d → ℤ` (`d = 1, 2`) -/
private noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)
private lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]
private lemma eChar_add (s t : ℝ) : eChar (s + t) = eChar s * eChar t := by
  unfold eChar; rw [← Complex.exp_add]
  congr 1
  push_cast; ring
private lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  have h : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) := by ring
  rw [Complex.ofReal_intCast, h]; exact Complex.exp_int_mul_two_pi_mul_I k
private lemma eChar_eq_one_iff (t : ℝ) : eChar t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold eChar; rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (t : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hn
    exact_mod_cast h1
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [Complex.ofReal_intCast]; ring
private lemma eChar_pow_nat (t : ℝ) (n : ℕ) : (eChar t) ^ n = eChar ((n : ℝ) * t) := by
  induction n with
  | zero => simp [eChar_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← eChar_add]
    congr 1; push_cast; ring
private lemma eChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eChar (∑ i ∈ s, f i) = ∏ i ∈ s, eChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eChar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, eChar_add, ih]
private def cval (P : ℕ) (r : Fin P) : ℤ :=
  if 2 * (r : ℕ) ≤ P then (r : ℕ) else ((r : ℕ) : ℤ) - (P : ℤ)
private lemma cval_abs_le {P : ℕ} (r : Fin P) : |cval P r| ≤ (P : ℤ) / 2 := by
  unfold cval
  split_ifs with h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega
private lemma cval_abs_le_real {P : ℕ} (r : Fin P) : |(cval P r : ℝ)| ≤ (P : ℝ) / 2 := by
  have h := cval_abs_le r
  have h2 : 2 * |cval P r| ≤ (P : ℤ) := by omega
  have h2R : (2 : ℝ) * |(cval P r : ℝ)| ≤ (P : ℝ) := by exact_mod_cast h2
  linarith
private lemma cval_sub_mod (P : ℕ) (r : Fin P) :
    (cval P r : ℝ) / (P : ℝ) = ((r : ℕ) : ℝ) / (P : ℝ) ∨
    (cval P r : ℝ) / (P : ℝ) = ((r : ℕ) : ℝ) / (P : ℝ) - 1 := by
  by_cases hP : P = 0
  · subst hP; exact Fin.elim0 r
  · unfold cval
    split_ifs with h
    · left; push_cast; rfl
    · right; push_cast; rw [sub_div, div_self (by exact_mod_cast hP)]
private lemma eChar_cval_eq {P : ℕ} (r : Fin P) (k : ℤ) :
    eChar ((cval P r : ℝ) * (k : ℝ) / (P : ℝ)) = eChar (((r : ℕ) : ℝ) * (k : ℝ) / (P : ℝ)) := by
  rcases cval_sub_mod P r with h | h
  · have : (cval P r : ℝ) * (k : ℝ) / (P : ℝ) = (cval P r : ℝ) / (P : ℝ) * (k : ℝ) := by ring
    rw [this, h]; congr 1; ring
  · have h1 : (cval P r : ℝ) * (k : ℝ) / (P : ℝ) =
        ((r : ℕ) : ℝ) * (k : ℝ) / (P : ℝ) + ((-k : ℤ) : ℝ) := by
      have : (cval P r : ℝ) * (k : ℝ) / (P : ℝ) = ((cval P r : ℝ) / (P : ℝ)) * (k : ℝ) := by ring
      rw [this, h]; push_cast; ring
    rw [h1, eChar_add, eChar_int, mul_one]
private lemma sum_eChar_fin {P : ℕ} (hP : 0 < P) (k : ℤ) :
    ∑ r : Fin P, eChar ((cval P r : ℝ) * (k : ℝ) / (P : ℝ)) =
      if (P : ℤ) ∣ k then (P : ℂ) else 0 := by
  have hrew : ∀ r : Fin P, eChar ((cval P r : ℝ) * (k : ℝ) / (P : ℝ)) =
      (eChar ((k : ℝ) / (P : ℝ))) ^ (r : ℕ) := by
    intro r; rw [eChar_cval_eq, eChar_pow_nat]
    congr 1; ring
  simp_rw [hrew]
  have hsum : ∑ r : Fin P, (eChar ((k : ℝ) / (P : ℝ))) ^ (r : ℕ) =
      ∑ r ∈ Finset.range P, (eChar ((k : ℝ) / (P : ℝ))) ^ r := by
    rw [Fin.sum_univ_eq_sum_range]
  rw [hsum]
  by_cases hdvd : (P : ℤ) ∣ k
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have h1 : eChar ((P : ℝ) * (q : ℝ) / (P : ℝ)) = 1 := by
      have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : (P : ℝ) * (q : ℝ) / (P : ℝ) = (q : ℝ) := by field_simp
      rw [this]; exact eChar_int q
    push_cast
    simp [h1]
  · simp only [hdvd, ↓reduceIte]
    have hne1 : eChar ((k : ℝ) / (P : ℝ)) ≠ 1 := by
      intro heq
      obtain ⟨q, hq⟩ := (eChar_eq_one_iff _).mp heq
      have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk : (k : ℝ) = (P : ℝ) * (q : ℝ) := by
        have := (div_eq_iff hP0).mp hq
        linarith
      have hkZ : k = (P : ℤ) * q := by exact_mod_cast hk
      exact hdvd ⟨q, hkZ⟩
    have hgeom := geom_sum_mul (eChar ((k : ℝ) / (P : ℝ))) P
    have hpow : eChar ((k : ℝ) / (P : ℝ)) ^ P = 1 := by
      rw [eChar_pow_nat]
      have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : (P : ℝ) * ((k : ℝ) / (P : ℝ)) = (k : ℝ) := by field_simp
      rw [this]; exact eChar_int k
    rw [hpow, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hne1)
private lemma sum_eChar_fin_prod {d P : ℕ} (hP : 0 < P) (x : Fin d → ℤ) :
    ∑ r : Fin d → Fin P, eChar (∑ i : Fin d, (cval P (r i) : ℝ) * (x i : ℝ) / (P : ℝ)) =
      if ∀ i : Fin d, (P : ℤ) ∣ x i then ((P : ℂ) ^ d) else 0 := by
  have hsplit : ∑ r : Fin d → Fin P, eChar (∑ i : Fin d, (cval P (r i) : ℝ) * (x i : ℝ) / (P : ℝ)) =
      ∏ i : Fin d, ∑ r : Fin P, eChar ((cval P r : ℝ) * (x i : ℝ) / (P : ℝ)) := by
    simp_rw [eChar_sum]
    exact (Fintype.prod_sum (fun i r => eChar ((cval P r : ℝ) * (x i : ℝ) / (P : ℝ)))).symm
  rw [hsplit]
  simp_rw [sum_eChar_fin hP]
  by_cases hall : ∀ i : Fin d, (P : ℤ) ∣ x i
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    simp [hi₀]
private noncomputable def distInt (t : ℝ) : ℝ :=
  |t - (round t : ℝ)|
private lemma distInt_nonneg (t : ℝ) : 0 ≤ distInt t := abs_nonneg _
private lemma sin_pi_ge_two_distInt (t : ℝ) : 2 * distInt t ≤ |Real.sin (Real.pi * t)| := by
  let u := t - (round t : ℝ)
  have hu : |u| ≤ 1 / 2 := abs_sub_round t
  have hsin : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * u)| := by
    have h1 : Real.pi * t = Real.pi * u + (round t : ℤ) * Real.pi := by
      dsimp only [u]; ring
    rw [h1, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hsin]
  have hpiu : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hmul := Real.mul_abs_le_abs_sin hpiu
  rw [abs_mul, abs_of_pos Real.pi_pos] at hmul
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp
  rw [hsimp] at hmul; exact hmul
private lemma norm_sq_phi_eq (p t : ℝ) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar t‖ ^ 2 =
      1 - 4 * p * (1 - p) * (Real.sin (Real.pi * t)) ^ 2 := by
  have he : eChar t = ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    unfold eChar
    have h : (2 : ℂ) * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar t).re = 1 - p + p * Real.cos (2 * Real.pi * t) := by
    rw [he]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have him : (((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar t).im = p * Real.sin (2 * Real.pi * t) := by
    rw [he]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hcs : Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcos2 : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
    have : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [this, Real.cos_two_mul']
    have := Real.cos_sq_add_sin_sq (Real.pi * t)
    linarith
  have hstep1 : (1 - p + p * Real.cos (2 * Real.pi * t)) * (1 - p + p * Real.cos (2 * Real.pi * t)) +
      (p * Real.sin (2 * Real.pi * t)) * (p * Real.sin (2 * Real.pi * t)) =
      (1 - p) ^ 2 + 2 * p * (1 - p) * Real.cos (2 * Real.pi * t) +
        p ^ 2 * (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by ring
  rw [hstep1, hcs, hcos2]; ring
private lemma norm_phi_le_exp {p c₀ : ℝ} (hc₀_nn : 0 ≤ c₀) (hc₀ : c₀ ≤ p) (hp : p ≤ 1 / 4) (t : ℝ) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar t‖ ≤ Real.exp (-6 * c₀ * (distInt t) ^ 2) := by
  have hsq := norm_sq_phi_eq p t
  have hsin := sin_pi_ge_two_distInt t
  have hsin2 : 4 * (distInt t) ^ 2 ≤ (Real.sin (Real.pi * t)) ^ 2 := by
    have h1 : (2 * distInt t) ^ 2 ≤ |Real.sin (Real.pi * t)| ^ 2 :=
      pow_le_pow_left₀ (by linarith [distInt_nonneg t]) hsin 2
    rw [sq_abs] at h1; linarith
  have h4p : 3 * c₀ ≤ 4 * p * (1 - p) := by nlinarith
  have h1 : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar t‖ ^ 2 ≤ 1 - 12 * c₀ * (distInt t) ^ 2 := by
    have hmul : 12 * c₀ * (distInt t) ^ 2 ≤ 4 * p * (1 - p) * (Real.sin (Real.pi * t)) ^ 2 := by
      calc 12 * c₀ * (distInt t) ^ 2 = (3 * c₀) * (4 * (distInt t) ^ 2) := by ring
        _ ≤ (4 * p * (1 - p)) * (Real.sin (Real.pi * t)) ^ 2 :=
            mul_le_mul h4p hsin2 (by positivity) (by linarith)
    linarith
  have hexp : 1 - 12 * c₀ * (distInt t) ^ 2 ≤ Real.exp (-12 * c₀ * (distInt t) ^ 2) := by
    have := Real.add_one_le_exp (-12 * c₀ * (distInt t) ^ 2)
    linarith
  have h2 : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar t‖ ^ 2 ≤
      (Real.exp (-6 * c₀ * (distInt t) ^ 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have : (2 : ℕ) * (-6 * c₀ * (distInt t) ^ 2) = -12 * c₀ * (distInt t) ^ 2 := by push_cast; ring
    rw [this]; exact le_trans h1 hexp
  have hnorm_nn : 0 ≤ ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar t‖ := norm_nonneg _
  have hexp_nn : 0 ≤ Real.exp (-6 * c₀ * (distInt t) ^ 2) := (Real.exp_pos _).le
  nlinarith
private lemma abs_arctan_sub_self_le (u : ℝ) : |Real.arctan u - u| ≤ |u| ^ 3 / 3 := by
  have hpos : ∀ x : ℝ, 0 ≤ x → x - Real.arctan x ≤ x ^ 3 / 3 ∧ Real.arctan x ≤ x := by
    intro x hx
    refine ⟨?_, Real.arctan_le_self hx⟩
    let g : ℝ → ℝ := fun y => y ^ 3 / 3 - (y - Real.arctan y)
    have hderiv : ∀ y : ℝ, HasDerivAt g (y ^ 2 - (1 - 1 / (1 + y ^ 2))) y := by
      intro y
      have h1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 3 using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + y ^ 2)) y :=
        (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
      exact h1.sub h2
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      · exact (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
      · intro y _
        rw [(hderiv y).deriv]
        have hd : 0 < 1 + y ^ 2 := by positivity
        have : y ^ 2 - (1 - 1 / (1 + y ^ 2)) = y ^ 4 / (1 + y ^ 2) := by field_simp; ring
        rw [this]; positivity
    have h0le : g 0 ≤ g x := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
    simp only [g, zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.arctan_zero, sub_zero] at h0le
    linarith
  rcases le_total 0 u with hu | hu
  · obtain ⟨h1, h2⟩ := hpos u hu
    rw [abs_of_nonneg hu, abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := hpos (-u) (by linarith)
    rw [Real.arctan_neg] at h1 h2
    rw [abs_of_nonpos hu, abs_of_nonneg (by linarith)]
    linarith
private lemma polar_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Real.arctan (z.im / z.re) : ℂ)) := by
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  have hsq : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
    have h1 : 1 + (z.im / z.re) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.re ^ 2 := by field_simp
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hz.le]
    congr 1
    have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hns, Real.sqrt_sq hnorm_pos.le]
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Real.cos_arctan, hsq]
    field_simp
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_add, Real.sin_arctan, hsq]
    field_simp
private lemma phi_re_pos_and_phase {p t : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4) (ht : |t| ≤ 1) :
    let z : ℂ := ((1 - p : ℝ) : ℂ) + (p : ℂ) * eChar (t / (2 * Real.pi))
    7 / 8 ≤ z.re ∧ |Real.arctan (z.im / z.re) - p * t| ≤ p * |t| ^ 3 := by
  intro z
  have he : eChar (t / (2 * Real.pi)) = ((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    unfold eChar
    have h : (2 : ℂ) * Real.pi * Complex.I * ((t / (2 * Real.pi) : ℝ) : ℂ) = (t : ℂ) * Complex.I := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hzre : z.re = 1 - p + p * Real.cos t := by
    dsimp only [z]; rw [he]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hzim : z.im = p * Real.sin t := by
    dsimp only [z]; rw [he]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  have hcos_lb : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have hcos_ub : Real.cos t ≤ 1 := Real.cos_le_one t
  have ht2 : t ^ 2 ≤ 1 := by
    have : |t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at this; linarith only [this]
  have hre_ge : 7 / 8 ≤ z.re := by
    rw [hzre]
    have h1 : 1 - Real.cos t ≤ 1 / 2 := by linarith only [hcos_lb, ht2]
    have h2 : p * (1 - Real.cos t) ≤ (1 / 4) * (1 / 2) :=
      mul_le_mul hp h1 (sub_nonneg.mpr hcos_ub) (by norm_num)
    linarith only [h2]
  refine ⟨hre_ge, ?_⟩
  have hre_pos : 0 < z.re := by linarith only [hre_ge]
  have hsin_err : |t - Real.sin t| ≤ |t| ^ 3 / 6 := Real.abs_sub_sin_le t
  have htan_err : |z.im / z.re - p * t| ≤ (1 / 3) * p * |t| ^ 3 := by
    have hnum : z.im / z.re - p * t =
        (p * (Real.sin t - t) + p ^ 2 * t * (1 - Real.cos t)) / z.re := by
      have hden : 1 - p + p * Real.cos t ≠ 0 := by linarith only [hzre, hre_pos]
      rw [hzim, hzre]; field_simp [hden]; ring
    rw [hnum, abs_div, abs_of_pos hre_pos]
    have h1 : |p * (Real.sin t - t) + p ^ 2 * t * (1 - Real.cos t)| ≤
        p * |t| ^ 3 / 6 + p ^ 2 * |t| * (t ^ 2 / 2) := by
      have ha : |p * (Real.sin t - t)| = p * |t - Real.sin t| := by
        rw [abs_mul, abs_of_nonneg hp0, abs_sub_comm]
      have hb : |p ^ 2 * t * (1 - Real.cos t)| = p ^ 2 * |t| * (1 - Real.cos t) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p), abs_of_nonneg (sub_nonneg.mpr hcos_ub)]
      calc |p * (Real.sin t - t) + p ^ 2 * t * (1 - Real.cos t)|
          ≤ |p * (Real.sin t - t)| + |p ^ 2 * t * (1 - Real.cos t)| := abs_add_le _ _
        _ = p * |t - Real.sin t| + p ^ 2 * |t| * (1 - Real.cos t) := by rw [ha, hb]
        _ ≤ p * (|t| ^ 3 / 6) + p ^ 2 * |t| * (t ^ 2 / 2) := by
            have h1' : p * |t - Real.sin t| ≤ p * (|t| ^ 3 / 6) :=
              mul_le_mul_of_nonneg_left hsin_err hp0
            have h2' : p ^ 2 * |t| * (1 - Real.cos t) ≤ p ^ 2 * |t| * (t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (by linarith only [hcos_lb]) (mul_nonneg (sq_nonneg p) (abs_nonneg t))
            linarith only [h1', h2']
        _ = p * |t| ^ 3 / 6 + p ^ 2 * |t| * (t ^ 2 / 2) := by ring
    have h2 : p * |t| ^ 3 / 6 + p ^ 2 * |t| * (t ^ 2 / 2) ≤ (7 / 24) * p * |t| ^ 3 := by
      have ht3 : |t| * (t ^ 2 / 2) = |t| ^ 3 / 2 := by rw [← sq_abs t]; ring
      rw [mul_assoc (p ^ 2), ht3]
      have hp2 : p ^ 2 ≤ (1 / 4) * p := by nlinarith only [hp0, hp]
      have hmul : p ^ 2 * (|t| ^ 3 / 2) ≤ ((1 / 4) * p) * (|t| ^ 3 / 2) :=
        mul_le_mul_of_nonneg_right hp2 (div_nonneg (pow_nonneg (abs_nonneg t) 3) (by norm_num))
      linarith only [hmul]
    rw [div_le_iff₀ hre_pos]
    have h3 : (7 / 24) * p * |t| ^ 3 ≤ (1 / 3) * p * |t| ^ 3 * z.re := by
      have h7 : (7 / 24 : ℝ) ≤ (1 / 3) * z.re := by linarith only [hre_ge]
      have hm := mul_le_mul_of_nonneg_right h7 (mul_nonneg hp0 (pow_nonneg (abs_nonneg t) 3))
      linarith only [hm]
    linarith only [h1, h2, h3]
  have htan_abs : |z.im / z.re| ≤ (8 / 7) * p * |t| := by
    rw [abs_div, abs_of_pos hre_pos, hzim, abs_mul, abs_of_nonneg hp0]; rw [div_le_iff₀ hre_pos]
    have hsin_le : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
    have h1 : p * |Real.sin t| ≤ p * |t| := mul_le_mul_of_nonneg_left hsin_le hp0
    have h2 : p * |t| ≤ (8 / 7) * p * |t| * z.re := by
      have h8 : (1 : ℝ) ≤ (8 / 7) * z.re := by linarith only [hre_ge]
      have hm := mul_le_mul_of_nonneg_right h8 (mul_nonneg hp0 (abs_nonneg t))
      linarith only [hm]
    linarith only [h1, h2]
  have harctan : |Real.arctan (z.im / z.re) - z.im / z.re| ≤ (2 / 3) * p * |t| ^ 3 := by
    have h1 := abs_arctan_sub_self_le (z.im / z.re)
    have h2 : |z.im / z.re| ^ 3 ≤ ((8 / 7) * p * |t|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) htan_abs 3
    have hp3 : p ^ 3 ≤ (1 / 16) * p := by nlinarith only [hp0, hp, sq_nonneg p]
    have h3 : ((8 / 7) * p * |t|) ^ 3 / 3 ≤ (2 / 3) * p * |t| ^ 3 := by
      have heq : ((8 / 7) * p * |t|) ^ 3 / 3 = (512 / 1029) * (p ^ 3 * |t| ^ 3) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_right hp3 (pow_nonneg (abs_nonneg t) 3)
      have hnn : 0 ≤ p * |t| ^ 3 := mul_nonneg hp0 (pow_nonneg (abs_nonneg t) 3)
      linarith only [hmul, hnn]
    linarith only [h1, h2, h3]
  calc |Real.arctan (z.im / z.re) - p * t|
      = |(Real.arctan (z.im / z.re) - z.im / z.re) + (z.im / z.re - p * t)| := by congr 1; ring
    _ ≤ |Real.arctan (z.im / z.re) - z.im / z.re| + |z.im / z.re - p * t| := abs_add_le _ _
    _ ≤ (2 / 3) * p * |t| ^ 3 + (1 / 3) * p * |t| ^ 3 := add_le_add harctan htan_err
    _ = p * |t| ^ 3 := by ring
private lemma card_cval_le_ge {P : ℕ} (hP : 3 ≤ P) {B : ℝ} (hB0 : 0 ≤ B) (hBhi : B ≤ (P : ℝ) / 3) :
    B < ((Finset.univ.filter fun r : Fin P => |(cval P r : ℝ)| ≤ B).card : ℝ) := by
  let k : ℕ := Nat.floor B
  have hk_le : (k : ℝ) ≤ B := Nat.floor_le hB0
  have hk_lt : B < (k : ℝ) + 1 := Nat.lt_floor_add_one B
  have h2k : 2 * k < P := by
    have : (k : ℝ) ≤ (P : ℝ) / 3 := le_trans hk_le hBhi
    have : 3 * (k : ℝ) ≤ (P : ℝ) := by linarith
    have : 3 * k ≤ P := by exact_mod_cast this
    omega
  let f : ℕ → Fin P := fun i =>
    if hi : i ≤ k then ⟨i, by omega⟩
    else ⟨P - (i - k), by omega⟩
  have hsub : (Finset.range (2 * k + 1)).image f ⊆
      Finset.univ.filter (fun r : Fin P => |(cval P r : ℝ)| ≤ B) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [f]
    split_ifs with h1
    · unfold cval
      simp only [show 2 * i ≤ P by omega, ↓reduceIte]
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast h1) hk_le
    · unfold cval
      have hgt : ¬(2 * (P - (i - k)) ≤ P) := by omega
      simp only [hgt, ↓reduceIte]
      have hsub_eq : (((P - (i - k) : ℕ) : ℤ) - (P : ℤ)) = -((i - k : ℕ) : ℤ) := by omega
      rw [hsub_eq, Int.cast_neg, abs_neg, abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast (by omega : i - k ≤ k)) hk_le
  have hinj : Set.InjOn f (Finset.range (2 * k + 1) : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    by_cases h1 : i₁ ≤ k <;> by_cases h2 : i₂ ≤ k
    · simp only [h1, h2, ↓reduceDIte] at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at hval; omega
  have hcard : 2 * k + 1 ≤ (Finset.univ.filter fun r : Fin P => |(cval P r : ℝ)| ≤ B).card := by
    calc 2 * k + 1 = (Finset.range (2 * k + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (2 * k + 1)).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcardR : (2 * (k : ℝ) + 1) ≤
      ((Finset.univ.filter fun r : Fin P => |(cval P r : ℝ)| ≤ B).card : ℝ) := by
    exact_mod_cast hcard
  linarith
private lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)
private lemma finset_one_le_prod_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have h := finset_prod_le_prod_real (s := s) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) hf
  simpa using h
private lemma fourier_inversion_re {d P : ℕ} (hP : 0 < P)
    {B : Finset (Fin d → ℤ)} (hz : ZeroSumFree B)
    (L : Fin d → ℕ) (hBL : ∀ b ∈ B, ∀ i, |b i| ≤ (L i : ℤ))
    (hPbig : ∀ i : Fin d, (B.card : ℤ) * (L i : ℤ) < (P : ℤ))
    (p : (Fin d → ℤ) → ℝ) :
    ∑ r : Fin d → Fin P,
      (∏ b ∈ B, (((1 - p b : ℝ) : ℂ) + (p b : ℂ) *
        eChar (∑ i : Fin d, (cval P (r i) : ℝ) * (b i : ℝ) / (P : ℝ)))).re =
      (P : ℝ) ^ d * ∏ b ∈ B, (1 - p b) := by
  let θ : (Fin d → Fin P) → (Fin d → ℤ) → ℝ :=
    fun r b => ∑ i : Fin d, (cval P (r i) : ℝ) * (b i : ℝ) / (P : ℝ)
  let φ : (Fin d → Fin P) → (Fin d → ℤ) → ℂ :=
    fun r b => ((1 - p b : ℝ) : ℂ) + (p b : ℂ) * eChar (θ r b)
  have hC : ∑ r : Fin d → Fin P, ∏ b ∈ B, φ r b =
      ((P : ℂ) ^ d) * ∏ b ∈ B, ((1 - p b : ℝ) : ℂ) := by
    have hexp : ∀ r : Fin d → Fin P, ∏ b ∈ B, φ r b =
        ∑ S ∈ B.powerset, (∏ b ∈ B \ S, ((1 - p b : ℝ) : ℂ)) *
          (∏ b ∈ S, ((p b : ℝ) : ℂ)) * eChar (∑ b ∈ S, θ r b) := by
      intro r
      have hcomm : ∏ b ∈ B, φ r b =
          ∏ b ∈ B, ((p b : ℂ) * eChar (θ r b) + ((1 - p b : ℝ) : ℂ)) :=
        Finset.prod_congr rfl fun b _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      apply Finset.sum_congr rfl
      intro S _; rw [Finset.prod_mul_distrib, eChar_sum]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hterm : ∀ S ∈ B.powerset,
        ∑ r : Fin d → Fin P, (∏ b ∈ B \ S, ((1 - p b : ℝ) : ℂ)) *
          (∏ b ∈ S, ((p b : ℝ) : ℂ)) * eChar (∑ b ∈ S, θ r b) =
        if S = ∅ then ((P : ℂ) ^ d) * ∏ b ∈ B, ((1 - p b : ℝ) : ℂ) else 0 := by
      intro S hS; rw [← Finset.mul_sum]
      have hswap : ∀ r : Fin d → Fin P,
          ∑ b ∈ S, θ r b = ∑ i : Fin d, (cval P (r i) : ℝ) * ((∑ b ∈ S, b i : ℤ) : ℝ) / (P : ℝ) := by
        intro r
        dsimp only [θ]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _; rw [Int.cast_sum, Finset.mul_sum, Finset.sum_div]
      simp_rw [hswap]
      rw [sum_eChar_fin_prod hP (fun i => ∑ b ∈ S, b i)]
      have hSsub : S ⊆ B := Finset.mem_powerset.mp hS
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simp [mul_comm]
      · simp only [Finset.nonempty_iff_ne_empty.mp hSne, ↓reduceIte]
        have hnot : ¬ (∀ i : Fin d, (P : ℤ) ∣ ∑ b ∈ S, b i) := by
          intro hall
          have hzero : ∑ b ∈ S, b = 0 := by
            ext i
            rw [Finset.sum_apply, Pi.zero_apply]
            have hlt : |∑ b ∈ S, b i| < (P : ℤ) := by
              have h1 : |∑ b ∈ S, b i| ≤ ∑ b ∈ S, |b i| := Finset.abs_sum_le_sum_abs _ _
              have h2 : ∑ b ∈ S, |b i| ≤ (S.card : ℤ) * (L i : ℤ) := by
                calc ∑ b ∈ S, |b i| ≤ ∑ _b ∈ S, (L i : ℤ) :=
                      Finset.sum_le_sum fun b hb => hBL b (hSsub hb) i
                  _ = (S.card : ℤ) * (L i : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
              have hScard : (S.card : ℤ) ≤ (B.card : ℤ) := by exact_mod_cast Finset.card_le_card hSsub
              have hmul : (S.card : ℤ) * (L i : ℤ) ≤ (B.card : ℤ) * (L i : ℤ) :=
                mul_le_mul_of_nonneg_right hScard (Nat.cast_nonneg _)
              have hPi := hPbig i
              omega
            obtain ⟨q, hq⟩ := hall i
            have hq0 : q = 0 := by
              by_contra hqne
              have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
              have h2 : (P : ℤ) ≤ |(P : ℤ) * q| := by
                rw [abs_mul, abs_of_pos (by exact_mod_cast hP)]
                nlinarith
              rw [← hq] at h2; omega
            rw [hq, hq0, mul_zero]
          exact hz S hSsub hSne hzero
        simp [hnot]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' B.powerset ∅]
    simp
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre; rw [hre]
  have hprod_re : ((P : ℂ) ^ d * ∏ b ∈ B, ((1 - p b : ℝ) : ℂ)) =
      (((P : ℝ) ^ d * ∏ b ∈ B, (1 - p b) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod_re, Complex.ofReal_re]
private lemma fourier_M1_re_ge {d : ℕ} (hd1 : 1 ≤ d)
    {B : Finset (Fin d → ℤ)} (hm1 : 1 ≤ B.card)
    (L : Fin d → ℕ) (hLpos : ∀ i, 1 ≤ L i) (hBL : ∀ b ∈ B, ∀ i, |b i| ≤ (L i : ℤ))
    (p : (Fin d → ℤ) → ℝ) (hp_lo : ∀ b ∈ B, 0 ≤ p b) (hp_hi : ∀ b ∈ B, p b ≤ 1 / 4)
    (hbal : ∀ i : Fin d, ∑ b ∈ B, p b * (b i : ℝ) = 0)
    (α : Fin d → ℝ)
    (hα : ∀ i : Fin d, |α i| ≤ 1 / (20 * (d : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / 3) * (L i : ℝ))) :
    (1 / 2 : ℝ) * (∏ b ∈ B, ‖((1 - p b : ℝ) : ℂ) + (p b : ℂ) * eChar (∑ i : Fin d, α i * (b i : ℝ))‖) ≤
      (∏ b ∈ B, (((1 - p b : ℝ) : ℂ) + (p b : ℂ) * eChar (∑ i : Fin d, α i * (b i : ℝ)))).re := by
  let m : ℕ := B.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let m13 : ℝ := (m : ℝ) ^ ((1 : ℝ) / 3)
  have hm13_pos : 0 < m13 := Real.rpow_pos_of_pos hm_pos _
  have hm13_ge1 : 1 ≤ m13 := Real.one_le_rpow (by exact_mod_cast hm1) (by norm_num)
  have hm13_cube : m13 ^ 3 = (m : ℝ) := by
    dsimp only [m13]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let θ : (Fin d → ℤ) → ℝ := fun b => ∑ i : Fin d, α i * (b i : ℝ)
  let φ : (Fin d → ℤ) → ℂ := fun b => ((1 - p b : ℝ) : ℂ) + (p b : ℂ) * eChar (θ b)
  have hθ_ub : ∀ b ∈ B, |2 * Real.pi * θ b| ≤ 1 / (3 * m13) := by
    intro b hb
    have habs : |θ b| ≤ 1 / (20 * m13) := by
      calc |θ b| ≤ ∑ i : Fin d, |α i * (b i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (1 / (20 * (d : ℝ) * m13)) := by
            apply Finset.sum_le_sum
            intro i _
            have hbi : |(b i : ℝ)| ≤ (L i : ℝ) := by exact_mod_cast hBL b hb i
            have hLi : (0 : ℝ) < (L i : ℝ) := by exact_mod_cast hLpos i
            rw [abs_mul]
            calc |α i| * |(b i : ℝ)|
                ≤ (1 / (20 * (d : ℝ) * m13 * (L i : ℝ))) * (L i : ℝ) :=
                  mul_le_mul (hα i) hbi (abs_nonneg _) (div_nonneg zero_le_one (by positivity))
              _ = 1 / (20 * (d : ℝ) * m13) := by field_simp
        _ = (d : ℝ) * (1 / (20 * (d : ℝ) * m13)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 / (20 * m13) := by field_simp [hd_pos.ne']
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    have hpi : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
    calc 2 * Real.pi * |θ b|
        ≤ (2 * 3.15) * (1 / (20 * m13)) :=
          mul_le_mul (by linarith) habs (abs_nonneg _) (by norm_num)
      _ = 6.3 / (20 * m13) := by ring
      _ ≤ 1 / (3 * m13) := by
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hm13_pos) (mul_pos (by norm_num) hm13_pos)]
          linarith only [hm13_pos]
  let αb : (Fin d → ℤ) → ℝ := fun b => Real.arctan ((φ b).im / (φ b).re)
  have hpolar : ∏ b ∈ B, φ b =
      ((∏ b ∈ B, ‖φ b‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((∑ b ∈ B, αb b : ℝ) : ℂ)) := by
    have hfac : ∀ b ∈ B, φ b = (‖φ b‖ : ℂ) * Complex.exp (Complex.I * (αb b : ℂ)) := by
      intro b hb
      have ht1 : |2 * Real.pi * θ b| ≤ 1 := by
        have := hθ_ub b hb
        have : 1 / (3 * m13) ≤ 1 := by rw [div_le_one (mul_pos (by norm_num) hm13_pos)]; linarith only [hm13_ge1]
        linarith
      have hph := phi_re_pos_and_phase (p := p b) (t := 2 * Real.pi * θ b)
        (hp_lo b hb) (hp_hi b hb) ht1
      have heq_t : 2 * Real.pi * θ b / (2 * Real.pi) = θ b := by field_simp [Real.pi_ne_zero]
      rw [heq_t] at hph
      exact polar_of_re_pos (by linarith only [hph.1])
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 1
    · push_cast; rfl
    · congr 1; rw [Complex.ofReal_sum, Finset.mul_sum]
  have hre_eq : (∏ b ∈ B, φ b).re = (∏ b ∈ B, ‖φ b‖) * Real.cos (∑ b ∈ B, αb b) := by
    rw [hpolar, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  rw [hre_eq]
  have hbal_θ : ∑ b ∈ B, p b * (2 * Real.pi * θ b) = 0 := by
    have h1 : ∀ b ∈ B, p b * (2 * Real.pi * θ b) =
        ∑ i : Fin d, (2 * Real.pi * α i) * (p b * (b i : ℝ)) := by
      intro b _
      dsimp only [θ]; rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _; rw [← Finset.mul_sum, hbal i, mul_zero]
  have hsum_α : |∑ b ∈ B, αb b| ≤ 1 := by
    have hsub : ∑ b ∈ B, αb b = ∑ b ∈ B, (αb b - p b * (2 * Real.pi * θ b)) := by
      rw [Finset.sum_sub_distrib, hbal_θ, sub_zero]
    rw [hsub]
    calc |∑ b ∈ B, (αb b - p b * (2 * Real.pi * θ b))|
        ≤ ∑ b ∈ B, |αb b - p b * (2 * Real.pi * θ b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ B, ((1 / 4 : ℝ) * (1 / (27 * (m : ℝ)))) := by
          apply Finset.sum_le_sum
          intro b hb
          have htub := hθ_ub b hb
          have ht1 : |2 * Real.pi * θ b| ≤ 1 := by
            have : 1 / (3 * m13) ≤ 1 := by rw [div_le_one (mul_pos (by norm_num) hm13_pos)]; linarith only [hm13_ge1]
            linarith
          have hph := phi_re_pos_and_phase (p := p b) (t := 2 * Real.pi * θ b)
            (hp_lo b hb) (hp_hi b hb) ht1
          have heq_t : 2 * Real.pi * θ b / (2 * Real.pi) = θ b := by field_simp [Real.pi_ne_zero]
          rw [heq_t] at hph
          have hcube : |2 * Real.pi * θ b| ^ 3 ≤ 1 / (27 * (m : ℝ)) := by
            calc |2 * Real.pi * θ b| ^ 3 ≤ (1 / (3 * m13)) ^ 3 :=
                  pow_le_pow_left₀ (abs_nonneg _) htub 3
              _ = 1 / (27 * m13 ^ 3) := by ring
              _ = 1 / (27 * (m : ℝ)) := by rw [hm13_cube]
          exact le_trans hph.2 (mul_le_mul (hp_hi b hb) hcube (pow_nonneg (abs_nonneg _) 3) (by norm_num))
      _ = (m : ℝ) * ((1 / 4 : ℝ) * (1 / (27 * (m : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 / 108 := by field_simp [hm_pos.ne']; ring
      _ ≤ 1 := by norm_num
  have hcos_ge : 1 / 2 ≤ Real.cos (∑ b ∈ B, αb b) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ∑ b ∈ B, αb b)
    have h2 : (∑ b ∈ B, αb b) ^ 2 ≤ 1 := by
      have : |∑ b ∈ B, αb b| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_α 2
      rw [sq_abs] at this; linarith only [this]
    linarith
  have hprod_nn : 0 ≤ ∏ b ∈ B, ‖φ b‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  nlinarith
private lemma fourier_M0_norm_ge {d : ℕ} (hd2 : d ≤ 2)
    {B : Finset (Fin d → ℤ)} (hm1 : 1 ≤ B.card)
    (L : Fin d → ℕ) (hLpos : ∀ i, 1 ≤ L i) (hBL : ∀ b ∈ B, ∀ i, |b i| ≤ (L i : ℤ))
    (p : (Fin d → ℤ) → ℝ) (hp_lo : ∀ b ∈ B, 0 ≤ p b) (hp_hi : ∀ b ∈ B, p b ≤ 1 / 4)
    (α : Fin d → ℝ)
    (hα : ∀ i : Fin d, |α i| ≤ 1 / (200 * (B.card : ℝ) * (L i : ℝ))) :
    (1 / 2 : ℝ) ≤ ∏ b ∈ B, ‖((1 - p b : ℝ) : ℂ) + (p b : ℂ) * eChar (∑ i : Fin d, α i * (b i : ℝ))‖ := by
  let m : ℕ := B.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  let θ : (Fin d → ℤ) → ℝ := fun b => ∑ i : Fin d, α i * (b i : ℝ)
  let φ : (Fin d → ℤ) → ℂ := fun b => ((1 - p b : ℝ) : ℂ) + (p b : ℂ) * eChar (θ b)
  have hterm : ∀ b ∈ B, (1 - 1 / (2 * (m : ℝ))) ≤ ‖φ b‖ ^ 2 := by
    intro b hb; rw [norm_sq_phi_eq]
    have hθ : |θ b| ≤ 1 / (100 * (m : ℝ)) := by
      calc |θ b| ≤ ∑ i : Fin d, |α i * (b i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (1 / (200 * (m : ℝ))) := by
            apply Finset.sum_le_sum
            intro i _
            have hbi : |(b i : ℝ)| ≤ (L i : ℝ) := by exact_mod_cast hBL b hb i
            have hLi : (0 : ℝ) < (L i : ℝ) := by exact_mod_cast hLpos i
            rw [abs_mul]
            calc |α i| * |(b i : ℝ)|
                ≤ (1 / (200 * (m : ℝ) * (L i : ℝ))) * (L i : ℝ) :=
                  mul_le_mul (hα i) hbi (abs_nonneg _) (div_nonneg zero_le_one (by positivity))
              _ = 1 / (200 * (m : ℝ)) := by field_simp
        _ = (d : ℝ) * (1 / (200 * (m : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 2 * (1 / (200 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hd2) (div_nonneg zero_le_one (mul_pos (by norm_num) hm_pos).le)
        _ = 1 / (100 * (m : ℝ)) := by ring
    have hsin : (Real.sin (Real.pi * θ b)) ^ 2 ≤ (Real.pi * θ b) ^ 2 := Real.sin_sq_le_sq
    have hpi : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
    have hpiθ : |Real.pi * θ b| ≤ 3.15 / (100 * (m : ℝ)) := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      calc Real.pi * |θ b| ≤ 3.15 * (1 / (100 * (m : ℝ))) :=
            mul_le_mul hpi hθ (abs_nonneg _) (by norm_num)
        _ = 3.15 / (100 * (m : ℝ)) := by ring
    have hsq_le : (Real.pi * θ b) ^ 2 ≤ 1 / (2 * (m : ℝ)) := by
      have hsq1 : (Real.pi * θ b) ^ 2 ≤ (3.15 / (100 * (m : ℝ))) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpiθ 2
      have hsq2 : (3.15 / (100 * (m : ℝ))) ^ 2 ≤ 1 / (2 * (m : ℝ)) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos (mul_pos (by norm_num) hm_pos) 2) (mul_pos (by norm_num) hm_pos)]
        nlinarith only [hm1R]
      linarith only [hsq1, hsq2]
    have h4p : 4 * p b * (1 - p b) ≤ 1 := by nlinarith only [sq_nonneg (2 * p b - 1)]
    have h4p_nn : 0 ≤ 4 * p b * (1 - p b) := by
      have h1 := hp_lo b hb; have h2 := hp_hi b hb; nlinarith only [h1, h2]
    have hmul : 4 * p b * (1 - p b) * (Real.sin (Real.pi * θ b)) ^ 2 ≤ 1 / (2 * (m : ℝ)) := by
      calc 4 * p b * (1 - p b) * (Real.sin (Real.pi * θ b)) ^ 2
          ≤ 1 * (Real.pi * θ b) ^ 2 := mul_le_mul h4p hsin (sq_nonneg _) (by norm_num)
        _ ≤ 1 / (2 * (m : ℝ)) := by linarith
    linarith
  have h1m_nn : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by
    have : 1 / (2 * (m : ℝ)) ≤ 1 := by rw [div_le_one (mul_pos (by norm_num) hm_pos)]; linarith only [hm_pos, hm1R]
    linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
    have hge : (-2 : ℝ) ≤ -(1 / (2 * (m : ℝ))) := by linarith
    have hb := one_add_mul_le_pow hge m
    have hsimp : 1 + (m : ℝ) * -(1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp [hm_pos.ne']; ring
    have heq : 1 + -(1 / (2 * (m : ℝ))) = 1 - 1 / (2 * (m : ℝ)) := by ring
    rw [heq] at hb; linarith
  have hprod_sq : (1 / 2 : ℝ) ≤ ∏ b ∈ B, ‖φ b‖ ^ 2 := by
    calc (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := hbern
      _ = ∏ _b ∈ B, (1 - 1 / (2 * (m : ℝ))) := by rw [Finset.prod_const]
      _ ≤ ∏ b ∈ B, ‖φ b‖ ^ 2 := finset_prod_le_prod_real (fun _ _ => h1m_nn) hterm
  have hsq : (∏ b ∈ B, ‖φ b‖) ^ 2 = ∏ b ∈ B, ‖φ b‖ ^ 2 := (Finset.prod_pow B 2 (fun b => ‖φ b‖)).symm
  have hnn : 0 ≤ ∏ b ∈ B, ‖φ b‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  nlinarith only [hprod_sq, hsq, hnn]
/-- Unified 1D & 2D finite Fourier lift: balanced weights on a zero-sum-free set in `Fin d → ℤ`
yield a non-trivial frequency `α` where 99% of elements have small fractional inner product. -/
private lemma fourier_lift {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {B : Finset (Fin d → ℤ)} (hz : ZeroSumFree B) (hm2 : 2 ≤ B.card)
    (L : Fin d → ℕ) (hLpos : ∀ i, 1 ≤ L i) (hBL : ∀ b ∈ B, ∀ i, |b i| ≤ (L i : ℤ))
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) (_hc₀_le : c₀ ≤ 1 / 4)
    (p : (Fin d → ℤ) → ℝ) (hp_lo : ∀ b ∈ B, c₀ ≤ p b) (hp_hi : ∀ b ∈ B, p b ≤ 1 / 4)
    (hbal : ∀ i : Fin d, ∑ b ∈ B, p b * (b i : ℝ) = 0)
    (hexp_small : Real.exp (-c₀ * (B.card : ℝ)) ≤
      1 / (8 * (200 : ℝ) ^ d * (B.card : ℝ) ^ d * ∏ i : Fin d, (L i : ℝ))) :
    ∃ (α : Fin d → ℝ) (B' : Finset (Fin d → ℤ)),
      B' ⊆ B ∧
      (∀ i, |α i| ≤ 1 / 2) ∧
      (∃ i₀ : Fin d, 1 / (20 * (d : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / 3) * (L i₀ : ℝ)) < |α i₀|) ∧
      (99 : ℝ) / 100 * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
      ∀ b ∈ B', distInt (∑ i : Fin d, α i * (b i : ℝ)) ≤
        Real.sqrt (100 * Real.log (8 * (200 : ℝ) ^ d * (B.card : ℝ) ^ d * ∏ i : Fin d, (L i : ℝ)) /
          (6 * c₀ * (B.card : ℝ))) := by
  let m : ℕ := B.card
  let V : ℝ := ∏ i : Fin d, (L i : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => by exact_mod_cast hLpos i
  let Lmax : ℕ := Finset.univ.sup L
  let P : ℕ := 2 * m * Lmax + 3
  have hP3 : 3 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hPbig : ∀ i : Fin d, (B.card : ℤ) * (L i : ℤ) < (P : ℤ) := by
    intro i
    have hLle : L i ≤ Lmax := Finset.le_sup (f := L) (Finset.mem_univ i)
    have hmul : B.card * L i ≤ m * Lmax := Nat.mul_le_mul_left m hLle
    have hlt : B.card * L i < P := by dsimp only [P]; rw [mul_assoc]; omega
    exact_mod_cast hlt
  let θ : (Fin d → Fin P) → (Fin d → ℤ) → ℝ :=
    fun r b => ∑ i : Fin d, (cval P (r i) : ℝ) * (b i : ℝ) / (P : ℝ)
  let φ : (Fin d → Fin P) → (Fin d → ℤ) → ℂ :=
    fun r b => ((1 - p b : ℝ) : ℂ) + (p b : ℂ) * eChar (θ r b)
  have hinv : ∑ r : Fin d → Fin P, (∏ b ∈ B, φ r b).re = (P : ℝ) ^ d * ∏ b ∈ B, (1 - p b) :=
    fourier_inversion_re (by omega : 0 < P) hz L hBL hPbig p
  have htot_ub : ∑ r : Fin d → Fin P, (∏ b ∈ B, φ r b).re ≤ (P : ℝ) ^ d * Real.exp (-c₀ * (m : ℝ)) := by
    rw [hinv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hprod_le : ∏ b ∈ B, (1 - p b) ≤ ∏ _b ∈ B, Real.exp (-c₀) :=
      finset_prod_le_prod_real (fun b hb => by linarith [hp_hi b hb]) (fun b hb => by
        calc 1 - p b ≤ 1 - c₀ := by linarith [hp_lo b hb]
          _ ≤ Real.exp (-c₀) := by linarith [Real.add_one_le_exp (-c₀)])
    calc ∏ b ∈ B, (1 - p b) ≤ ∏ _b ∈ B, Real.exp (-c₀) := hprod_le
      _ = Real.exp (-c₀) ^ m := by rw [Finset.prod_const]
      _ = Real.exp (-c₀ * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  let m13 : ℝ := (m : ℝ) ^ ((1 : ℝ) / 3)
  have hm13_pos : 0 < m13 := Real.rpow_pos_of_pos hm_pos _
  have hm13_ge1 : 1 ≤ m13 := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
  have hm13_le : m13 ≤ (m : ℝ) := by
    have hcube : m13 ^ 3 = (m : ℝ) := by
      dsimp only [m13]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have : m13 ^ 1 ≤ m13 ^ 3 := pow_le_pow_right₀ hm13_ge1 (by norm_num)
    linarith
  let M₁ : Finset (Fin d → Fin P) :=
    Finset.univ.filter fun r => ∀ i : Fin d, |(cval P (r i) : ℝ)| / (P : ℝ) ≤ 1 / (20 * (d : ℝ) * m13 * (L i : ℝ))
  let M₀ : Finset (Fin d → Fin P) :=
    Finset.univ.filter fun r => ∀ i : Fin d, |(cval P (r i) : ℝ)| / (P : ℝ) ≤ 1 / (200 * (m : ℝ) * (L i : ℝ))
  have hM0_sub_M1 : M₀ ⊆ M₁ := by
    intro r hr
    simp only [M₀, M₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    intro i
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hLi_pos : (0 : ℝ) < (L i : ℝ) := by exact_mod_cast hLpos i
    refine le_trans (hr i) ?_
    apply one_div_le_one_div_of_le (by positivity)
    have hd_le : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
    have h1 : 20 * (d : ℝ) * m13 ≤ 200 * (m : ℝ) := by nlinarith only [hd_pos, hd_le, hm13_pos, hm13_le]
    exact mul_le_mul_of_nonneg_right h1 hLi_pos.le
  have hM1_re : ∀ r ∈ M₁, (1 / 2 : ℝ) * (∏ b ∈ B, ‖φ r b‖) ≤ (∏ b ∈ B, φ r b).re := by
    intro r hr
    simp only [M₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    let αr : Fin d → ℝ := fun i => (cval P (r i) : ℝ) / (P : ℝ)
    have hα_eq : ∀ b, ∑ i : Fin d, αr i * (b i : ℝ) = θ r b := fun b => by
      apply Finset.sum_congr rfl; intro i _; dsimp only [αr]; ring
    have hα_bd : ∀ i : Fin d, |αr i| ≤ 1 / (20 * (d : ℝ) * m13 * (L i : ℝ)) := fun i => by
      dsimp only [αr]; rw [abs_div, abs_of_pos hP_pos]; exact hr i
    have hres := fourier_M1_re_ge hd1 (by omega : 1 ≤ B.card) L hLpos hBL p
      (fun b hb => le_trans hc₀_pos.le (hp_lo b hb)) hp_hi hbal αr hα_bd
    simpa only [hα_eq] using hres
  have hM0_re : ∀ r ∈ M₀, (1 / 4 : ℝ) ≤ (∏ b ∈ B, φ r b).re := by
    intro r hr
    have h1 := hM1_re r (hM0_sub_M1 hr)
    simp only [M₀, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    let αr : Fin d → ℝ := fun i => (cval P (r i) : ℝ) / (P : ℝ)
    have hα_eq : ∀ b, ∑ i : Fin d, αr i * (b i : ℝ) = θ r b := fun b => by
      apply Finset.sum_congr rfl; intro i _; dsimp only [αr]; ring
    have hα_bd : ∀ i : Fin d, |αr i| ≤ 1 / (200 * (m : ℝ) * (L i : ℝ)) := fun i => by
      dsimp only [αr]; rw [abs_div, abs_of_pos hP_pos]; exact hr i
    have h2 := fourier_M0_norm_ge hd2 (by omega : 1 ≤ B.card) L hLpos hBL p
      (fun b hb => le_trans hc₀_pos.le (hp_lo b hb)) hp_hi αr hα_bd
    simp only [hα_eq] at h2; linarith
  have hM0_card : (P : ℝ) ^ d / ((200 : ℝ) ^ d * (m : ℝ) ^ d * V) ≤ (M₀.card : ℝ) := by
    let S_i : Fin d → Finset (Fin P) := fun i =>
      Finset.univ.filter fun r : Fin P => |(cval P r : ℝ)| ≤ (P : ℝ) / (200 * (m : ℝ) * (L i : ℝ))
    have hM0_eq : M₀ = Fintype.piFinset S_i := by
      ext r
      simp only [M₀, Fintype.mem_piFinset, S_i, Finset.mem_filter, Finset.mem_univ, true_and]
      apply forall_congr'
      intro i; rw [div_le_iff₀ hP_pos]
      have : 1 / (200 * (m : ℝ) * (L i : ℝ)) * (P : ℝ) = (P : ℝ) / (200 * (m : ℝ) * (L i : ℝ)) := by ring
      rw [this]
    rw [hM0_eq, Fintype.card_piFinset, Nat.cast_prod]
    have hprod_gt : ∏ i : Fin d, ((P : ℝ) / (200 * (m : ℝ) * (L i : ℝ))) ≤ ∏ i : Fin d, ((S_i i).card : ℝ) := by
      apply finset_prod_le_prod_real (fun i _ => by
        have hLi : (0 : ℝ) < (L i : ℝ) := by exact_mod_cast hLpos i
        exact div_nonneg hP_pos.le (mul_nonneg (mul_nonneg (by norm_num) hm_pos.le) hLi.le))
      intro i _
      have hLi : (1 : ℝ) ≤ (L i : ℝ) := by exact_mod_cast hLpos i
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hBhi : (P : ℝ) / (200 * (m : ℝ) * (L i : ℝ)) ≤ (P : ℝ) / 3 := by
        apply div_le_div_of_nonneg_left hP_pos.le (by norm_num)
        nlinarith only [hLi, hm1]
      have hBnn : 0 ≤ (P : ℝ) / (200 * (m : ℝ) * (L i : ℝ)) :=
        div_nonneg hP_pos.le (mul_nonneg (mul_nonneg (by norm_num) hm_pos.le) (by linarith only [hLi]))
      exact le_of_lt (card_cval_le_ge hP3 hBnn hBhi)
    have hprod_eq : ∏ i : Fin d, ((P : ℝ) / (200 * (m : ℝ) * (L i : ℝ))) =
        (P : ℝ) ^ d / ((200 : ℝ) ^ d * (m : ℝ) ^ d * V) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      simp_rw [mul_assoc]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [← hprod_eq]; exact hprod_gt
  have hM1_sum_ge : (1 / 4 : ℝ) * ((P : ℝ) ^ d / ((200 : ℝ) ^ d * (m : ℝ) ^ d * V)) ≤
      ∑ r ∈ M₁, (∏ b ∈ B, φ r b).re := by
    have hsub_sum : ∑ r ∈ M₀, (∏ b ∈ B, φ r b).re ≤ ∑ r ∈ M₁, (∏ b ∈ B, φ r b).re :=
      Finset.sum_le_sum_of_subset_of_nonneg hM0_sub_M1 fun r hr _ => by
        have h1 := hM1_re r hr
        have hnn : 0 ≤ ∏ b ∈ B, ‖φ r b‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
        linarith only [h1, hnn]
    have hM0_sum : (1 / 4 : ℝ) * (M₀.card : ℝ) ≤ ∑ r ∈ M₀, (∏ b ∈ B, φ r b).re := by
      calc (1 / 4 : ℝ) * (M₀.card : ℝ) = ∑ _r ∈ M₀, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ M₀, (∏ b ∈ B, φ r b).re := Finset.sum_le_sum hM0_re
    linarith only [hM0_card, hM0_sum, hsub_sum]
  have hcomp_sum : (1 / 8 : ℝ) * ((P : ℝ) ^ d / ((200 : ℝ) ^ d * (m : ℝ) ^ d * V)) ≤
      ∑ r ∈ M₁ᶜ, ‖∏ b ∈ B, φ r b‖ := by
    have hsplit : ∑ r : Fin d → Fin P, (∏ b ∈ B, φ r b).re =
        ∑ r ∈ M₁, (∏ b ∈ B, φ r b).re + ∑ r ∈ M₁ᶜ, (∏ b ∈ B, φ r b).re :=
      (Finset.sum_add_sum_compl M₁ _).symm
    have hneg_sum : (1 / 8 : ℝ) * ((P : ℝ) ^ d / ((200 : ℝ) ^ d * (m : ℝ) ^ d * V)) ≤
        -(∑ r ∈ M₁ᶜ, (∏ b ∈ B, φ r b).re) := by
      have hexp_mul : (P : ℝ) ^ d * Real.exp (-c₀ * (m : ℝ)) ≤
          (1 / 8 : ℝ) * ((P : ℝ) ^ d / ((200 : ℝ) ^ d * (m : ℝ) ^ d * V)) := by
        have hm := mul_le_mul_of_nonneg_left hexp_small (pow_nonneg hP_pos.le d)
        have heq : (P : ℝ) ^ d * (1 / (8 * (200 : ℝ) ^ d * (m : ℝ) ^ d * V)) =
            (1 / 8 : ℝ) * ((P : ℝ) ^ d / ((200 : ℝ) ^ d * (m : ℝ) ^ d * V)) := by ring
        linarith only [hm, heq]
      linarith only [hsplit, htot_ub, hM1_sum_ge, hexp_mul]
    have htri : -(∑ r ∈ M₁ᶜ, (∏ b ∈ B, φ r b).re) ≤ ∑ r ∈ M₁ᶜ, ‖∏ b ∈ B, φ r b‖ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro r _; exact le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
    linarith only [hneg_sum, htri]
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => by exact_mod_cast hLpos i
  have hden8_pos : 0 < 8 * (200 : ℝ) ^ d * (m : ℝ) ^ d * V :=
    mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos (by norm_num) d)) (pow_pos hm_pos d)) hV_pos
  have hM1c_ne : M₁ᶜ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Finset.sum_empty] at hcomp_sum
    have hpos : (0 : ℝ) < (1 / 8 : ℝ) * ((P : ℝ) ^ d / ((200 : ℝ) ^ d * (m : ℝ) ^ d * V)) :=
      mul_pos (by norm_num) (div_pos (pow_pos hP_pos d) (mul_pos (mul_pos (pow_pos (by norm_num) d) (pow_pos hm_pos d)) hV_pos))
    linarith only [hcomp_sum, hpos]
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := Finset.exists_max_image M₁ᶜ (fun r => ‖∏ b ∈ B, φ r b‖) hM1c_ne
  have hr₀_norm : 1 / (8 * (200 : ℝ) ^ d * (m : ℝ) ^ d * V) ≤ ‖∏ b ∈ B, φ r₀ b‖ := by
    have hcard_le : (M₁ᶜ.card : ℝ) ≤ (P : ℝ) ^ d := by
      have h1 : M₁ᶜ.card ≤ Fintype.card (Fin d → Fin P) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hsum_le : ∑ r ∈ M₁ᶜ, ‖∏ b ∈ B, φ r b‖ ≤ (P : ℝ) ^ d * ‖∏ b ∈ B, φ r₀ b‖ := by
      calc ∑ r ∈ M₁ᶜ, ‖∏ b ∈ B, φ r b‖
          ≤ ∑ _r ∈ M₁ᶜ, ‖∏ b ∈ B, φ r₀ b‖ := Finset.sum_le_sum hr₀_max
        _ = (M₁ᶜ.card : ℝ) * ‖∏ b ∈ B, φ r₀ b‖ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P : ℝ) ^ d * ‖∏ b ∈ B, φ r₀ b‖ := mul_le_mul_of_nonneg_right hcard_le (norm_nonneg _)
    have hPd_pos : (0 : ℝ) < (P : ℝ) ^ d := pow_pos hP_pos d
    have hmul : (P : ℝ) ^ d * (1 / (8 * (200 : ℝ) ^ d * (m : ℝ) ^ d * V)) ≤
        (P : ℝ) ^ d * ‖∏ b ∈ B, φ r₀ b‖ := by
      have heq : (P : ℝ) ^ d * (1 / (8 * (200 : ℝ) ^ d * (m : ℝ) ^ d * V)) =
          (1 / 8 : ℝ) * ((P : ℝ) ^ d / ((200 : ℝ) ^ d * (m : ℝ) ^ d * V)) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hPd_pos
  have hprod_exp : ‖∏ b ∈ B, φ r₀ b‖ ≤ Real.exp (-6 * c₀ * ∑ b ∈ B, (distInt (θ r₀ b)) ^ 2) := by
    rw [norm_prod]
    calc ∏ b ∈ B, ‖φ r₀ b‖
        ≤ ∏ b ∈ B, Real.exp (-6 * c₀ * (distInt (θ r₀ b)) ^ 2) :=
          finset_prod_le_prod_real (fun _ _ => norm_nonneg _) (fun b hb =>
            norm_phi_le_exp hc₀_pos.le (hp_lo b hb) (hp_hi b hb) (θ r₀ b))
      _ = Real.exp (∑ b ∈ B, (-6 * c₀ * (distInt (θ r₀ b)) ^ 2)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-6 * c₀ * ∑ b ∈ B, (distInt (θ r₀ b)) ^ 2) := by rw [Finset.mul_sum]
  have hL2 : ∑ b ∈ B, (distInt (θ r₀ b)) ^ 2 ≤
      Real.log (8 * (200 : ℝ) ^ d * (m : ℝ) ^ d * V) / (6 * c₀) := by
    have hle := le_trans hr₀_norm hprod_exp
    have hlog := Real.log_le_log (div_pos zero_lt_one hden8_pos) hle
    rw [Real.log_div one_ne_zero hden8_pos.ne', Real.log_one, zero_sub, Real.log_exp] at hlog
    rw [le_div_iff₀ (mul_pos (by norm_num) hc₀_pos)]
    linarith only [hlog]
  let thresh : ℝ := 100 * Real.log (8 * (200 : ℝ) ^ d * (m : ℝ) ^ d * V) / (6 * c₀ * (m : ℝ))
  let B' : Finset (Fin d → ℤ) := B.filter fun b => distInt (θ r₀ b) ≤ Real.sqrt thresh
  have hB'_card : (99 : ℝ) / 100 * (m : ℝ) ≤ (B'.card : ℝ) := by
    let Bbad : Finset (Fin d → ℤ) := B.filter fun b => ¬(distInt (θ r₀ b) ≤ Real.sqrt thresh)
    have hdisj : Disjoint B' Bbad := by
      rw [Finset.disjoint_left]; intro b hb1 hb2; exact (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hb1).2
    have hunion : B' ∪ Bbad = B := by
      ext b; simp only [B', Bbad, Finset.mem_union, Finset.mem_filter]; tauto
    have hsplit_card : (B'.card : ℝ) + (Bbad.card : ℝ) = (m : ℝ) := by
      have : B'.card + Bbad.card = B.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact_mod_cast this
    have hlog_pos : 0 < Real.log (8 * (200 : ℝ) ^ d * (m : ℝ) ^ d * V) := by
      apply Real.log_pos
      have h1 : (1 : ℝ) ≤ (200 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (m : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
      have h3 : (1 : ℝ) ≤ V := finset_one_le_prod_real fun i _ => by exact_mod_cast hLpos i
      have h12 := mul_le_mul h1 h2 zero_le_one (pow_nonneg (by norm_num) d)
      nlinarith only [h12, h3]
    have hthresh_pos : 0 < thresh :=
      div_pos (mul_pos (by norm_num) hlog_pos) (mul_pos (mul_pos (by norm_num) hc₀_pos) hm_pos)
    have hmarkov : (Bbad.card : ℝ) * thresh ≤ ∑ b ∈ B, (distInt (θ r₀ b)) ^ 2 := by
      calc (Bbad.card : ℝ) * thresh = ∑ _b ∈ Bbad, thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ Bbad, (distInt (θ r₀ b)) ^ 2 := by
            apply Finset.sum_le_sum
            intro b hb
            have hgt : Real.sqrt thresh < distInt (θ r₀ b) := not_le.mp (Finset.mem_filter.mp hb).2
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg thresh) hgt.le 2
            rwa [Real.sq_sqrt hthresh_pos.le] at hsq
        _ ≤ ∑ b ∈ B, (distInt (θ r₀ b)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hbad_le : (Bbad.card : ℝ) ≤ (m : ℝ) / 100 := by
      have hprod : (Bbad.card : ℝ) * thresh ≤ ((m : ℝ) / 100) * thresh := by
        have heq : ((m : ℝ) / 100) * thresh =
            Real.log (8 * (200 : ℝ) ^ d * (m : ℝ) ^ d * V) / (6 * c₀) := by
          dsimp only [thresh]; field_simp [hm_pos.ne', hc₀_pos.ne']
        linarith
      exact le_of_mul_le_mul_right hprod hthresh_pos
    linarith
  let α : Fin d → ℝ := fun i => (cval P (r₀ i) : ℝ) / (P : ℝ)
  have hα_θ : ∀ b, ∑ i : Fin d, α i * (b i : ℝ) = θ r₀ b := fun b => by
    apply Finset.sum_congr rfl; intro i _; dsimp only [α]; ring
  have hnotM1 : ∃ i₀ : Fin d, 1 / (20 * (d : ℝ) * m13 * (L i₀ : ℝ)) < |α i₀| := by
    have hnot : r₀ ∉ M₁ := Finset.mem_compl.mp hr₀_mem
    simp only [M₁, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    refine ⟨i₀, ?_⟩
    dsimp only [α]
    rwa [abs_div, abs_of_pos hP_pos]
  refine ⟨α, B', Finset.filter_subset _ _, ?_, hnotM1, hB'_card, ?_⟩
  · intro i
    dsimp only [α]; rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
    linarith [cval_abs_le_real (r₀ i)]
  · intro b hb
    rw [hα_θ b]; exact (Finset.mem_filter.mp hb).2

/-! #### 2D Gauss lattice reduction, integer ellipses, and 3D Hermite reduction -/
private lemma NonAvg.of_affine_inj {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [DecidableEq M] [DecidableEq N] {B : Finset N} (ψ : N →+ M) (hinj : Function.Injective ψ)
    (p₀ : M) (hA : NonAvg (B.image fun x => p₀ + ψ x)) : NonAvg B := by
  intro a ha S hS hne hsum
  have hfn_inj : Function.Injective (fun x : N => p₀ + ψ x) :=
    (add_right_injective p₀).comp hinj
  have ha' : p₀ + ψ a ∈ B.image (fun x => p₀ + ψ x) := Finset.mem_image_of_mem _ ha
  have hS' : S.image (fun x => p₀ + ψ x) ⊆ (B.image (fun x => p₀ + ψ x)).erase (p₀ + ψ a) := by
    intro y hy
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
    have hxB := hS hxS
    rw [Finset.mem_erase] at hxB ⊢; exact ⟨fun heq => hxB.1 (hfn_inj heq), Finset.mem_image_of_mem _ hxB.2⟩
  have hne' : (S.image (fun x => p₀ + ψ x)).Nonempty := hne.image _
  have hsum' : ∑ y ∈ S.image (fun x => p₀ + ψ x), (y - (p₀ + ψ a)) = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hfn_inj h)]
    have hsub' : ∀ x ∈ S, (p₀ + ψ x) - (p₀ + ψ a) = ψ (x - a) := fun x _ => by
      rw [add_sub_add_left_eq_sub, ← map_sub]
    rw [Finset.sum_congr rfl hsub', ← map_sum, hsum, map_zero]
  exact hA (p₀ + ψ a) ha' _ hS' hne' hsum'
private lemma int_card_Icc (a b : ℤ) (h : a ≤ b) : ((Finset.Icc a b).card : ℤ) = b - a + 1 := by
  have hbij : (Finset.Icc a b).card = (Finset.range (b - a + 1).toNat).card := by
    apply Finset.card_bij (fun x _ => (x - a).toNat)
    · intro x hx
      rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_Icc] at hx₁ hx₂; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨a + (k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij, Finset.card_range]; omega
private lemma card_no_consec_Icc {lo hi : ℤ} {S : Finset ℤ} (hS : S ⊆ Finset.Icc lo hi)
    (hnc : ∀ x ∈ S, x + 1 ∉ S) : 2 * S.card ≤ (Finset.Icc lo hi).card + 1 := by
  rcases lt_or_ge hi lo with hlt | hle
  · have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
    have hSe : S = ∅ := Finset.subset_empty.mp (hemp ▸ hS)
    simp [hSe]
  · let T : Finset ℤ := S.image (· + 1)
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro y hyS hyT
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hyT
      exact hnc x hxS hyS
    have hunion_sub : S ∪ T ⊆ Finset.Icc lo (hi + 1) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyS | hyT
      · have h1 := Finset.mem_Icc.mp (hS hyS)
        exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
      · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hyT
        have h1 := Finset.mem_Icc.mp (hS hxS)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard_le : (S ∪ T).card ≤ (Finset.Icc lo (hi + 1)).card := Finset.card_le_card hunion_sub
    have hTcard : T.card = S.card := Finset.card_image_of_injective S (add_left_injective 1)
    rw [Finset.card_union_of_disjoint hdisj, hTcard] at hcard_le
    have h1 := int_card_Icc lo hi hle
    have h2 := int_card_Icc lo (hi + 1) (by omega)
    omega
private lemma int_card_abs_sub_le_ub (c M : ℝ) (hM : 0 ≤ M) :
    ((Finset.Icc ⌈c - M⌉ ⌊c + M⌋).card : ℝ) ≤ 2 * M + 1 := by
  rcases lt_or_ge ⌊c + M⌋ ⌈c - M⌉ with hlt | hle
  · have hemp : Finset.Icc ⌈c - M⌉ ⌊c + M⌋ = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.card_empty]; norm_num; linarith
  · have hc : ((Finset.Icc ⌈c - M⌉ ⌊c + M⌋).card : ℝ) = (⌊c + M⌋ : ℝ) - (⌈c - M⌉ : ℝ) + 1 := by
      exact_mod_cast int_card_Icc ⌈c - M⌉ ⌊c + M⌋ hle
    rw [hc]
    have h1 : (⌊c + M⌋ : ℝ) ≤ c + M := Int.floor_le (c + M)
    have h2 : c - M ≤ (⌈c - M⌉ : ℝ) := Int.le_ceil (c - M)
    linarith
private lemma int_card_abs_sub_le_lb (c M : ℝ) (hM : 1 ≤ M) :
    2 * M - 1 ≤ ((Finset.Icc ⌈c - M⌉ ⌊c + M⌋).card : ℝ) := by
  have h1 : (⌈c - M⌉ : ℝ) < c - M + 1 := Int.ceil_lt_add_one (c - M)
  have h2 : c + M - 1 < (⌊c + M⌋ : ℝ) := by linarith [Int.lt_floor_add_one (c + M)]
  have hle : ⌈c - M⌉ ≤ ⌊c + M⌋ := by
    have : (⌈c - M⌉ : ℝ) < (⌊c + M⌋ : ℝ) + 1 := by linarith
    have : (⌈c - M⌉ : ℤ) < ⌊c + M⌋ + 1 := by exact_mod_cast this
    omega
  have hc : ((Finset.Icc ⌈c - M⌉ ⌊c + M⌋).card : ℝ) = (⌊c + M⌋ : ℝ) - (⌈c - M⌉ : ℝ) + 1 := by
    exact_mod_cast int_card_Icc ⌈c - M⌉ ⌊c + M⌋ hle
  linarith
/-- Gauss reduction for any positive definite binary quadratic form `a x² + 2 b x y + c y²`. -/
private lemma gauss_reduce_quad (a b c : ℝ) (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2) :
    let q : ℤ × ℤ → ℝ := fun u =>
      a * (u.1 : ℝ) ^ 2 + 2 * b * (u.1 : ℝ) * (u.2 : ℝ) + c * (u.2 : ℝ) ^ 2
    let B : ℤ × ℤ → ℤ × ℤ → ℝ := fun u v =>
      a * (u.1 : ℝ) * (v.1 : ℝ) + b * ((u.1 : ℝ) * (v.2 : ℝ) + (u.2 : ℝ) * (v.1 : ℝ)) +
        c * (u.2 : ℝ) * (v.2 : ℝ)
    ∃ e₁ e₂ : ℤ × ℤ,
      e₁.1 * e₂.2 - e₁.2 * e₂.1 = 1 ∧
      0 < q e₁ ∧
      q e₁ ≤ q e₂ ∧
      |B e₁ e₂| ≤ (1 / 2) * q e₁ ∧
      q e₁ * q e₂ - (B e₁ e₂) ^ 2 = a * c - b ^ 2 := by
  intro q B
  set Δ : ℝ := a * c - b ^ 2
  have hq_decomp : ∀ u : ℤ × ℤ, q u = a * ((u.1 : ℝ) + (b / a) * (u.2 : ℝ)) ^ 2 + (Δ / a) * (u.2 : ℝ) ^ 2 := by
    intro u; dsimp only [q, Δ]; field_simp [ha.ne']; ring
  have hq_pos : ∀ u : ℤ × ℤ, u ≠ (0, 0) → 0 < q u := by
    intro u hu; rw [hq_decomp u]
    by_cases hy : u.2 = 0
    · have hx : u.1 ≠ 0 := fun h => hu (Prod.ext h hy)
      have hx2 : (0 : ℝ) < (u.1 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hx)
      rw [hy]; simp; positivity
    · have hy2 : (0 : ℝ) < (u.2 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hy)
      have h1 : 0 ≤ a * ((u.1 : ℝ) + (b / a) * (u.2 : ℝ)) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      have h2 : 0 < (Δ / a) * (u.2 : ℝ) ^ 2 := mul_pos (div_pos hΔ ha) hy2
      linarith only [h1, h2]
  let Y : ℤ := ⌈a / Real.sqrt Δ⌉ + 1
  let X : ℤ := ⌈1 + |b / a| * (Y : ℝ)⌉ + 1
  have hY_pos : (1 : ℤ) ≤ Y := by
    have : 0 ≤ a / Real.sqrt Δ := div_nonneg ha.le (Real.sqrt_nonneg Δ)
    have : (0 : ℤ) ≤ ⌈a / Real.sqrt Δ⌉ := Int.ceil_nonneg this
    omega
  have hX_pos : (1 : ℤ) ≤ X := by
    have : 0 ≤ 1 + |b / a| * (Y : ℝ) := by
      have : (0 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ Y)
      positivity
    have : (0 : ℤ) ≤ ⌈1 + |b / a| * (Y : ℝ)⌉ := Int.ceil_nonneg this
    omega
  let box : Finset (ℤ × ℤ) := ((Finset.Icc (-X) X) ×ˢ (Finset.Icc (-Y) Y)).erase (0, 0)
  have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ box := by
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  obtain ⟨e₁, he₁_box, he₁_min_box⟩ := Finset.exists_min_image box q ⟨(1, 0), h10_mem⟩
  have he₁_ne : e₁ ≠ (0, 0) := (Finset.mem_erase.mp he₁_box).1
  have hq10 : q (1, 0) = a := by dsimp only [q]; ring
  have he₁_min : ∀ u : ℤ × ℤ, u ≠ (0, 0) → q e₁ ≤ q u := by
    intro u hu
    by_cases hmem : u ∈ box
    · exact he₁_min_box u hmem
    · have hle_a : q e₁ ≤ a := by rw [← hq10]; exact he₁_min_box (1, 0) h10_mem
      by_contra hgt
      push Not at hgt
      have hqu_lt : q u < a := lt_of_lt_of_le hgt hle_a
      rw [hq_decomp u] at hqu_lt
      have hsq_nn : 0 ≤ a * ((u.1 : ℝ) + (b / a) * (u.2 : ℝ)) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      have hy_sq : (u.2 : ℝ) ^ 2 ≤ a ^ 2 / Δ := by
        have h1 : (Δ / a) * (u.2 : ℝ) ^ 2 ≤ a := by linarith
        rw [le_div_iff₀ hΔ]
        have h2 := mul_le_mul_of_nonneg_right h1 ha.le
        have heq : (Δ / a) * (u.2 : ℝ) ^ 2 * a = (u.2 : ℝ) ^ 2 * Δ := by field_simp [ha.ne']
        linarith
      have hy_abs : |(u.2 : ℝ)| ≤ a / Real.sqrt Δ := by
        have hsq : (a / Real.sqrt Δ) ^ 2 = a ^ 2 / Δ := by
          rw [div_pow, Real.sq_sqrt hΔ.le]
        have hnn : 0 ≤ a / Real.sqrt Δ := div_nonneg ha.le (Real.sqrt_nonneg Δ)
        nlinarith only [hy_sq, hsq, hnn, sq_abs (u.2 : ℝ), abs_nonneg (u.2 : ℝ)]
      have hy_le_Y : |(u.2 : ℝ)| ≤ (Y : ℝ) := by
        have h1 : a / Real.sqrt Δ ≤ (⌈a / Real.sqrt Δ⌉ : ℝ) := Int.le_ceil _
        dsimp only [Y]; push_cast; linarith only [hy_abs, h1]
      have hx_sq : ((u.1 : ℝ) + (b / a) * (u.2 : ℝ)) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ (Δ / a) * (u.2 : ℝ) ^ 2 := mul_nonneg (div_nonneg hΔ.le ha.le) (sq_nonneg _)
        have h2 : a * ((u.1 : ℝ) + (b / a) * (u.2 : ℝ)) ^ 2 ≤ a := by linarith only [h1, hqu_lt]
        nlinarith only [ha, h2]
      have hx_abs : |(u.1 : ℝ) + (b / a) * (u.2 : ℝ)| ≤ 1 := by
        nlinarith only [hx_sq, sq_abs ((u.1 : ℝ) + (b / a) * (u.2 : ℝ)), abs_nonneg ((u.1 : ℝ) + (b / a) * (u.2 : ℝ))]
      have hu1_le_X : |(u.1 : ℝ)| ≤ (X : ℝ) := by
        have htri : |(u.1 : ℝ)| ≤ |(u.1 : ℝ) + (b / a) * (u.2 : ℝ)| + |b / a| * |(u.2 : ℝ)| := by
          have := abs_add_le ((u.1 : ℝ) + (b / a) * (u.2 : ℝ)) (-(b / a) * (u.2 : ℝ))
          have heq : (u.1 : ℝ) + (b / a) * (u.2 : ℝ) + -(b / a) * (u.2 : ℝ) = (u.1 : ℝ) := by ring
          rw [heq, abs_mul, abs_neg] at this; exact this
        have hmul : |b / a| * |(u.2 : ℝ)| ≤ |b / a| * (Y : ℝ) :=
          mul_le_mul_of_nonneg_left hy_le_Y (abs_nonneg _)
        have h1 : 1 + |b / a| * (Y : ℝ) ≤ (⌈1 + |b / a| * (Y : ℝ)⌉ : ℝ) := Int.le_ceil _
        dsimp only [X]; push_cast; linarith
      have hu1_Z : -X ≤ u.1 ∧ u.1 ≤ X := by
        have := abs_le.mp hu1_le_X
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      have hu2_Z : -Y ≤ u.2 ∧ u.2 ≤ Y := by
        have := abs_le.mp hy_le_Y
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      exact hmem (Finset.mem_erase.mpr ⟨hu, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hu1_Z, Finset.mem_Icc.mpr hu2_Z⟩⟩)
  have hg_eq : Int.gcd e₁.1 e₁.2 = 1 := by
    set g : ℕ := Int.gcd e₁.1 e₁.2
    have hg_pos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp hg0
      exact he₁_ne (Prod.ext h1 h2)
    let u : ℤ × ℤ := (e₁.1 / (g : ℤ), e₁.2 / (g : ℤ))
    have hu1 : (g : ℤ) * u.1 = e₁.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left e₁.1 e₁.2)
    have hu2 : (g : ℤ) * u.2 = e₁.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right e₁.1 e₁.2)
    have hu_ne : u ≠ (0, 0) := by
      intro h0
      have h1 : e₁.1 = 0 := by rw [← hu1, h0]; simp
      have h2 : e₁.2 = 0 := by rw [← hu2, h0]; simp
      exact he₁_ne (Prod.ext h1 h2)
    have hq_scale : q e₁ = (g : ℝ) ^ 2 * q u := by
      have h1 : (e₁.1 : ℝ) = (g : ℝ) * (u.1 : ℝ) := by exact_mod_cast hu1.symm
      have h2 : (e₁.2 : ℝ) = (g : ℝ) * (u.2 : ℝ) := by exact_mod_cast hu2.symm
      dsimp only [q]; rw [h1, h2]; ring
    have hmin := he₁_min u hu_ne
    have hqu_pos := hq_pos u hu_ne
    rw [hq_scale] at hmin
    have hg2 : (g : ℝ) ^ 2 ≤ 1 := by nlinarith only [hmin, hqu_pos]
    have hg_le : (g : ℝ) ≤ 1 := by nlinarith only [hg2, Nat.cast_nonneg (α := ℝ) g]
    have hg_le_nat : g ≤ 1 := by exact_mod_cast hg_le
    omega
  let e₂₀ : ℤ × ℤ := (-Int.gcdB e₁.1 e₁.2, Int.gcdA e₁.1 e₁.2)
  have hdet0 : e₁.1 * e₂₀.2 - e₁.2 * e₂₀.1 = 1 := by
    have h := Int.gcd_eq_gcd_ab e₁.1 e₁.2
    rw [hg_eq] at h; norm_num at h
    dsimp only [e₂₀]; linarith
  have hqe₁_pos : 0 < q e₁ := hq_pos e₁ he₁_ne
  let k : ℤ := round (B e₁ e₂₀ / q e₁)
  let e₂ : ℤ × ℤ := (e₂₀.1 - k * e₁.1, e₂₀.2 - k * e₁.2)
  have hdet : e₁.1 * e₂.2 - e₁.2 * e₂.1 = 1 := by
    dsimp only [e₂]; linarith [hdet0]
  have he₂_ne : e₂ ≠ (0, 0) := by
    intro h0; rw [h0] at hdet; simp at hdet
  have hB_eq : B e₁ e₂ = B e₁ e₂₀ - (k : ℝ) * q e₁ := by
    dsimp only [B, q, e₂]; push_cast; ring
  have hB_le : |B e₁ e₂| ≤ (1 / 2) * q e₁ := by
    have hround : |B e₁ e₂₀ / q e₁ - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hmul : |B e₁ e₂₀ / q e₁ - (k : ℝ)| * q e₁ ≤ (1 / 2) * q e₁ :=
      mul_le_mul_of_nonneg_right hround hqe₁_pos.le
    have heq : |B e₁ e₂₀ / q e₁ - (k : ℝ)| * q e₁ = |B e₁ e₂| := by
      calc |B e₁ e₂₀ / q e₁ - (k : ℝ)| * q e₁
          = |B e₁ e₂₀ / q e₁ - (k : ℝ)| * |q e₁| := by rw [abs_of_pos hqe₁_pos]
        _ = |(B e₁ e₂₀ / q e₁ - (k : ℝ)) * q e₁| := (abs_mul _ _).symm
        _ = |B e₁ e₂| := by rw [hB_eq]; congr 1; field_simp [hqe₁_pos.ne']
    linarith
  have hlagrange : q e₁ * q e₂ - (B e₁ e₂) ^ 2 = a * c - b ^ 2 := by
    have hdetR : (e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ) = 1 := by exact_mod_cast hdet
    dsimp only [q, B]
    have hid : (a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2) *
        (a * (e₂.1 : ℝ) ^ 2 + 2 * b * (e₂.1 : ℝ) * (e₂.2 : ℝ) + c * (e₂.2 : ℝ) ^ 2) -
        (a * (e₁.1 : ℝ) * (e₂.1 : ℝ) + b * ((e₁.1 : ℝ) * (e₂.2 : ℝ) + (e₁.2 : ℝ) * (e₂.1 : ℝ)) +
          c * (e₁.2 : ℝ) * (e₂.2 : ℝ)) ^ 2 =
        (a * c - b ^ 2) * ((e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ)) ^ 2 := by ring
    rw [hid, hdetR]; ring
  exact ⟨e₁, e₂, hdet, hqe₁_pos, he₁_min e₂ he₂_ne, hB_le, hlagrange⟩
private def InEllipse (a b c cx cy : ℝ) (p : ℤ × ℤ) : Prop :=
  a * ((p.1 : ℝ) - cx) ^ 2 + 2 * b * ((p.1 : ℝ) - cx) * ((p.2 : ℝ) - cy) + c * ((p.2 : ℝ) - cy) ^ 2 ≤ 1
private noncomputable def ellipseFinset (a b c cx cy : ℝ) : Finset (ℤ × ℤ) := by
  classical
  let Δ : ℝ := a * c - b ^ 2
  let rx : ℝ := Real.sqrt (|c| / |Δ|) + 1
  let ry : ℝ := Real.sqrt (|a| / |Δ|) + 1
  exact ((Finset.Icc ⌊cx - rx⌋ ⌈cx + rx⌉) ×ˢ (Finset.Icc ⌊cy - ry⌋ ⌈cy + ry⌉)).filter
    (InEllipse a b c cx cy)
private lemma mem_ellipseFinset {a b c cx cy : ℝ} (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2)
    (p : ℤ × ℤ) : p ∈ ellipseFinset a b c cx cy ↔ InEllipse a b c cx cy p := by
  classical
  unfold ellipseFinset
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro hp
    refine ⟨?_, hp⟩
    set Δ : ℝ := a * c - b ^ 2
    have hc : 0 < c := by nlinarith only [ha, hΔ, sq_nonneg b]
    have hdecomp_y : a * (((p.1 : ℝ) - cx) + (b / a) * ((p.2 : ℝ) - cy)) ^ 2 +
        (Δ / a) * ((p.2 : ℝ) - cy) ^ 2 ≤ 1 := by
      have hid : a * (((p.1 : ℝ) - cx) + (b / a) * ((p.2 : ℝ) - cy)) ^ 2 +
          (Δ / a) * ((p.2 : ℝ) - cy) ^ 2 =
          a * ((p.1 : ℝ) - cx) ^ 2 + 2 * b * ((p.1 : ℝ) - cx) * ((p.2 : ℝ) - cy) +
            c * ((p.2 : ℝ) - cy) ^ 2 := by
        dsimp only [Δ]; field_simp [ha.ne']; ring
      rw [hid]; exact hp
    have hdecomp_x : c * (((p.2 : ℝ) - cy) + (b / c) * ((p.1 : ℝ) - cx)) ^ 2 +
        (Δ / c) * ((p.1 : ℝ) - cx) ^ 2 ≤ 1 := by
      have hid : c * (((p.2 : ℝ) - cy) + (b / c) * ((p.1 : ℝ) - cx)) ^ 2 +
          (Δ / c) * ((p.1 : ℝ) - cx) ^ 2 =
          a * ((p.1 : ℝ) - cx) ^ 2 + 2 * b * ((p.1 : ℝ) - cx) * ((p.2 : ℝ) - cy) +
            c * ((p.2 : ℝ) - cy) ^ 2 := by
        dsimp only [Δ]; field_simp [hc.ne']; ring
      rw [hid]; exact hp
    have hy_sq : ((p.2 : ℝ) - cy) ^ 2 ≤ a / Δ := by
      have h1 : (Δ / a) * ((p.2 : ℝ) - cy) ^ 2 ≤ 1 := by nlinarith only [ha, hdecomp_y, sq_nonneg (((p.1 : ℝ) - cx) + (b / a) * ((p.2 : ℝ) - cy))]
      rw [le_div_iff₀ hΔ]
      have h2 := mul_le_mul_of_nonneg_right h1 ha.le
      have heq : (Δ / a) * ((p.2 : ℝ) - cy) ^ 2 * a = ((p.2 : ℝ) - cy) ^ 2 * Δ := by field_simp [ha.ne']
      linarith only [h2, heq]
    have hx_sq : ((p.1 : ℝ) - cx) ^ 2 ≤ c / Δ := by
      have h1 : (Δ / c) * ((p.1 : ℝ) - cx) ^ 2 ≤ 1 := by nlinarith only [hc, hdecomp_x, sq_nonneg (((p.2 : ℝ) - cy) + (b / c) * ((p.1 : ℝ) - cx))]
      rw [le_div_iff₀ hΔ]
      have h2 := mul_le_mul_of_nonneg_right h1 hc.le
      have heq : (Δ / c) * ((p.1 : ℝ) - cx) ^ 2 * c = ((p.1 : ℝ) - cx) ^ 2 * Δ := by field_simp [hc.ne']
      linarith only [h2, heq]
    have hx_abs : |(p.1 : ℝ) - cx| ≤ Real.sqrt (|c| / |Δ|) + 1 := by
      rw [abs_of_pos hc, abs_of_pos hΔ]
      have hsq : (Real.sqrt (c / Δ)) ^ 2 = c / Δ := Real.sq_sqrt (div_nonneg hc.le hΔ.le)
      have : |(p.1 : ℝ) - cx| ≤ Real.sqrt (c / Δ) := by
        nlinarith only [hx_sq, hsq, sq_abs ((p.1 : ℝ) - cx), abs_nonneg ((p.1 : ℝ) - cx), Real.sqrt_nonneg (c / Δ)]
      linarith only [this]
    have hy_abs : |(p.2 : ℝ) - cy| ≤ Real.sqrt (|a| / |Δ|) + 1 := by
      rw [abs_of_pos ha, abs_of_pos hΔ]
      have hsq : (Real.sqrt (a / Δ)) ^ 2 = a / Δ := Real.sq_sqrt (div_nonneg ha.le hΔ.le)
      have : |(p.2 : ℝ) - cy| ≤ Real.sqrt (a / Δ) := by
        nlinarith only [hy_sq, hsq, sq_abs ((p.2 : ℝ) - cy), abs_nonneg ((p.2 : ℝ) - cy), Real.sqrt_nonneg (a / Δ)]
      linarith only [this]
    have hx_b := abs_le.mp hx_abs
    have hy_b := abs_le.mp hy_abs
    constructor
    · exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
    · exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
private lemma inEllipse_line_convex {a b c cx cy : ℝ} (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2)
    (p₀ v : ℤ × ℤ) {m₁ m m₂ : ℤ} (hm1 : m₁ ≤ m) (hm2 : m ≤ m₂)
    (h1 : InEllipse a b c cx cy (p₀.1 + m₁ * v.1, p₀.2 + m₁ * v.2))
    (h2 : InEllipse a b c cx cy (p₀.1 + m₂ * v.1, p₀.2 + m₂ * v.2)) :
    InEllipse a b c cx cy (p₀.1 + m * v.1, p₀.2 + m * v.2) := by
  by_cases heq : m₁ = m₂
  · have : m = m₁ := by omega
    rw [this]; exact h1
  · have hlt : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : m₁ < m₂)
    set t : ℝ := ((m : ℝ) - (m₁ : ℝ)) / ((m₂ : ℝ) - (m₁ : ℝ))
    have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast (by omega : m₁ ≤ m) |> sub_nonneg.mpr) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := by
      rw [div_le_one (sub_pos.mpr hlt)]
      have : (m : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm2
      linarith
    have hm_eq : (m : ℝ) = (1 - t) * (m₁ : ℝ) + t * (m₂ : ℝ) := by
      dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
    let f : ℝ → ℝ := fun s =>
      a * ((p₀.1 : ℝ) + s * (v.1 : ℝ) - cx) ^ 2 +
        2 * b * ((p₀.1 : ℝ) + s * (v.1 : ℝ) - cx) * ((p₀.2 : ℝ) + s * (v.2 : ℝ) - cy) +
        c * ((p₀.2 : ℝ) + s * (v.2 : ℝ) - cy) ^ 2
    have hqv_nn : 0 ≤ a * (v.1 : ℝ) ^ 2 + 2 * b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2 := by
      have hid : a * (v.1 : ℝ) ^ 2 + 2 * b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2 =
          a * ((v.1 : ℝ) + (b / a) * (v.2 : ℝ)) ^ 2 + ((a * c - b ^ 2) / a) * (v.2 : ℝ) ^ 2 := by
        field_simp [ha.ne']; ring
      rw [hid]; positivity
    have hconv : f ((1 - t) * (m₁ : ℝ) + t * (m₂ : ℝ)) =
        (1 - t) * f (m₁ : ℝ) + t * f (m₂ : ℝ) -
          t * (1 - t) * ((m₂ : ℝ) - (m₁ : ℝ)) ^ 2 *
            (a * (v.1 : ℝ) ^ 2 + 2 * b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2) := by
      let dx : ℝ := (p₀.1 : ℝ) - cx
      let dy : ℝ := (p₀.2 : ℝ) - cy
      let qA : ℝ := a * (v.1 : ℝ) ^ 2 + 2 * b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2
      let qB : ℝ := 2 * a * dx * (v.1 : ℝ) + 2 * b * (dx * (v.2 : ℝ) + dy * (v.1 : ℝ)) + 2 * c * dy * (v.2 : ℝ)
      let qC : ℝ := a * dx ^ 2 + 2 * b * dx * dy + c * dy ^ 2
      have hf_eq : ∀ s : ℝ, f s = qA * s ^ 2 + qB * s + qC := fun s => by
        dsimp only [f, qA, qB, qC, dx, dy]
        generalize (p₀.1 : ℝ) = p1; generalize (p₀.2 : ℝ) = p2; generalize (v.1 : ℝ) = v1; generalize (v.2 : ℝ) = v2
        ring
      rw [hf_eq, hf_eq, hf_eq]
      change qA * ((1 - t) * (m₁ : ℝ) + t * (m₂ : ℝ)) ^ 2 + qB * ((1 - t) * (m₁ : ℝ) + t * (m₂ : ℝ)) + qC =
        (1 - t) * (qA * (m₁ : ℝ) ^ 2 + qB * (m₁ : ℝ) + qC) + t * (qA * (m₂ : ℝ) ^ 2 + qB * (m₂ : ℝ) + qC) -
          t * (1 - t) * ((m₂ : ℝ) - (m₁ : ℝ)) ^ 2 * qA
      generalize (m₁ : ℝ) = x1; generalize (m₂ : ℝ) = x2; generalize qA = A; generalize qB = B; generalize qC = C
      ring
    have hf1 : f (m₁ : ℝ) ≤ 1 := by dsimp only [f]; exact_mod_cast h1
    have hf2 : f (m₂ : ℝ) ≤ 1 := by dsimp only [f]; exact_mod_cast h2
    have hfm : f (m : ℝ) ≤ 1 := by
      rw [hm_eq, hconv]
      have hpen : 0 ≤ t * (1 - t) * ((m₂ : ℝ) - (m₁ : ℝ)) ^ 2 *
          (a * (v.1 : ℝ) ^ 2 + 2 * b * (v.1 : ℝ) * (v.2 : ℝ) + c * (v.2 : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)) hqv_nn
      have h1t : (1 - t) * f (m₁ : ℝ) ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hf1 (sub_nonneg.mpr ht1)
      have h2t : t * f (m₂ : ℝ) ≤ t * 1 := mul_le_mul_of_nonneg_left hf2 ht0
      linarith only [h1t, h2t, hpen]
    dsimp only [InEllipse]
    simpa only [f, Int.cast_add, Int.cast_mul] using hfm
private lemma ellipseFinset_line_1d {a b c cx cy : ℝ} (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2)
    {S : Finset (ℤ × ℤ)} (hSE : S ⊆ ellipseFinset a b c cx cy) (hSna : NonAvg S)
    (p₀ v : ℤ × ℤ) (hv : v ≠ (0, 0))
    (hline : ∀ p ∈ S, ∃ m : ℤ, p = (p₀.1 + m * v.1, p₀.2 + m * v.2)) :
    ∃ T : Finset ℤ, NonAvg T ∧ T.card = S.card ∧
      ∀ x ∈ T, 0 ≤ x ∧ x < ((ellipseFinset a b c cx cy).card : ℤ) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  let φ : ℤ →+ ℤ × ℤ := {
    toFun := fun m => (m * v.1, m * v.2)
    map_zero' := by simp
    map_add' := fun x y => by ext <;> simp [add_mul]
  }
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ heq
    have h1 : m₁ * v.1 = m₂ * v.1 := congrArg Prod.fst heq
    have h2 : m₁ * v.2 = m₂ * v.2 := congrArg Prod.snd heq
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun h => hv (Prod.ext hv1 h)
      exact mul_right_cancel₀ hv2 h2
    · exact mul_right_cancel₀ hv1 h1
  let Mset : Finset ℤ := S.attach.image fun p => Classical.choose (hline p.1 p.2)
  have hMset_img : Mset.image (fun m => p₀ + φ m) = S := by
    ext p
    simp only [Mset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨m, ⟨q, hqS, rfl⟩, rfl⟩
      have hspec := Classical.choose_spec (hline q hqS)
      have heq : p₀ + φ (Classical.choose (hline q hqS)) = q := by
        apply Prod.ext
        · exact (congrArg Prod.fst hspec).symm
        · exact (congrArg Prod.snd hspec).symm
      rw [heq]; exact hqS
    · intro hpS
      refine ⟨Classical.choose (hline p hpS), ⟨p, hpS, rfl⟩, ?_⟩
      have hspec := Classical.choose_spec (hline p hpS)
      apply Prod.ext
      · exact (congrArg Prod.fst hspec).symm
      · exact (congrArg Prod.snd hspec).symm
  have hMset_ne : Mset.Nonempty := by
    obtain ⟨p, hp⟩ := hSne
    exact ⟨Classical.choose (hline p hp), Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hMset_na : NonAvg Mset := NonAvg.of_affine_inj φ hφ_inj p₀ (hMset_img.symm ▸ hSna)
  have hMset_card : Mset.card = S.card := by
    rw [← hMset_img, Finset.card_image_of_injective _ (fun x y h => hφ_inj (add_left_cancel h))]
  let mmin : ℤ := Mset.min' hMset_ne
  let mmax : ℤ := Mset.max' hMset_ne
  have hmmin_mem : p₀ + φ mmin ∈ ellipseFinset a b c cx cy := by
    apply hSE
    rw [← hMset_img]
    exact Finset.mem_image_of_mem _ (Finset.min'_mem Mset hMset_ne)
  have hmmax_mem : p₀ + φ mmax ∈ ellipseFinset a b c cx cy := by
    apply hSE
    rw [← hMset_img]
    exact Finset.mem_image_of_mem _ (Finset.max'_mem Mset hMset_ne)
  have hIcc_sub : (Finset.Icc mmin mmax).image (fun m => p₀ + φ m) ⊆ ellipseFinset a b c cx cy := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_Icc] at hm
    rw [mem_ellipseFinset ha hΔ] at hmmin_mem hmmax_mem ⊢
    exact inEllipse_line_convex ha hΔ p₀ v hm.1 hm.2 hmmin_mem hmmax_mem
  have hlen_le : mmax - mmin + 1 ≤ ((ellipseFinset a b c cx cy).card : ℤ) := by
    have h1 : (Finset.Icc mmin mmax).card ≤ (ellipseFinset a b c cx cy).card := by
      have h2 := Finset.card_le_card hIcc_sub
      rwa [Finset.card_image_of_injective _ (fun x y h => hφ_inj (add_left_cancel h))] at h2
    have hle : mmin ≤ mmax := Finset.min'_le Mset mmax (Finset.max'_mem Mset hMset_ne)
    have h3 := int_card_Icc mmin mmax hle
    omega
  refine ⟨Mset.image (· + (-mmin)), hMset_na.image_add (-mmin), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_left_injective (-mmin)), hMset_card]
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    have h1 : mmin ≤ m := Finset.min'_le Mset m hm
    have h2 : m ≤ mmax := Finset.le_max' Mset m hm
    omega
private lemma abs_le_of_sq_le {x M : ℝ} (h : x ^ 2 ≤ M ^ 2) (hM : 0 ≤ M) : |x| ≤ M := by
  nlinarith [sq_abs x]
private lemma two_mul_le_quad {q1 q2 B d1 d2 : ℝ} (hq1 : 0 < q1) (hB : B ^ 2 ≤ q1 * q2) :
    2 * B * d1 * d2 ≤ q1 * d1 ^ 2 + q2 * d2 ^ 2 := by
  have h1 : 0 ≤ (q1 * d1 - B * d2) ^ 2 + (q1 * q2 - B ^ 2) * d2 ^ 2 := by
    have : 0 ≤ q1 * q2 - B ^ 2 := by linarith
    positivity
  have h2 : q1 * (q1 * d1 ^ 2 - 2 * B * d1 * d2 + q2 * d2 ^ 2) =
      (q1 * d1 - B * d2) ^ 2 + (q1 * q2 - B ^ 2) * d2 ^ 2 := by ring
  nlinarith
private lemma quad2_coord_bound {q1 B12 q2 d1 d2 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hΔ : 0 < q1 * q2 - B12 ^ 2)
    (hle : q1 * d1 ^ 2 + 2 * B12 * d1 * d2 + q2 * d2 ^ 2 ≤ 1) :
    d1 ^ 2 ≤ q2 / (q1 * q2 - B12 ^ 2) ∧ d2 ^ 2 ≤ q1 / (q1 * q2 - B12 ^ 2) := by
  constructor
  · have hid : q2 * (d2 + (B12 / q2) * d1) ^ 2 + ((q1 * q2 - B12 ^ 2) / q2) * d1 ^ 2 =
        q1 * d1 ^ 2 + 2 * B12 * d1 * d2 + q2 * d2 ^ 2 := by
      field_simp [hq2.ne']; ring
    have hnn : 0 ≤ q2 * (d2 + (B12 / q2) * d1) ^ 2 := mul_nonneg hq2.le (sq_nonneg _)
    have hbd : ((q1 * q2 - B12 ^ 2) / q2) * d1 ^ 2 ≤ 1 := by linarith
    rw [le_div_iff₀ hΔ]
    have hmul := mul_le_mul_of_nonneg_right hbd hq2.le
    have heq : ((q1 * q2 - B12 ^ 2) / q2) * d1 ^ 2 * q2 = d1 ^ 2 * (q1 * q2 - B12 ^ 2) := by
      field_simp [hq2.ne']
    linarith
  · have hid : q1 * (d1 + (B12 / q1) * d2) ^ 2 + ((q1 * q2 - B12 ^ 2) / q1) * d2 ^ 2 =
        q1 * d1 ^ 2 + 2 * B12 * d1 * d2 + q2 * d2 ^ 2 := by
      field_simp [hq1.ne']; ring
    have hnn : 0 ≤ q1 * (d1 + (B12 / q1) * d2) ^ 2 := mul_nonneg hq1.le (sq_nonneg _)
    have hbd : ((q1 * q2 - B12 ^ 2) / q1) * d2 ^ 2 ≤ 1 := by linarith
    rw [le_div_iff₀ hΔ]
    have hmul := mul_le_mul_of_nonneg_right hbd hq1.le
    have heq : ((q1 * q2 - B12 ^ 2) / q1) * d2 ^ 2 * q1 = d2 ^ 2 * (q1 * q2 - B12 ^ 2) := by
      field_simp [hq1.ne']
    linarith
/-- Helper: given a Gauss-reduced unimodular basis `(e₁, e₂)` for `Q`, relates `InEllipse` to
coordinates `(m₁, m₂)` with `p = m₁ e₁ + m₂ e₂`. -/
private lemma ellipse_gauss_bounds {a b c cx cy : ℝ} (_ha : 0 < a) (hΔ : 0 < a * c - b ^ 2)
    {e₁ e₂ : ℤ × ℤ} (hdet : e₁.1 * e₂.2 - e₁.2 * e₂.1 = 1)
    (hq1_pos : 0 < a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2)
    (h12 : a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2 ≤
      a * (e₂.1 : ℝ) ^ 2 + 2 * b * (e₂.1 : ℝ) * (e₂.2 : ℝ) + c * (e₂.2 : ℝ) ^ 2)
    (hB : |a * (e₁.1 : ℝ) * (e₂.1 : ℝ) +
        b * ((e₁.1 : ℝ) * (e₂.2 : ℝ) + (e₁.2 : ℝ) * (e₂.1 : ℝ)) +
        c * (e₁.2 : ℝ) * (e₂.2 : ℝ)| ≤
      (1 / 2) * (a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2))
    (hlag : (a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2) *
        (a * (e₂.1 : ℝ) ^ 2 + 2 * b * (e₂.1 : ℝ) * (e₂.2 : ℝ) + c * (e₂.2 : ℝ) ^ 2) -
        (a * (e₁.1 : ℝ) * (e₂.1 : ℝ) +
          b * ((e₁.1 : ℝ) * (e₂.2 : ℝ) + (e₁.2 : ℝ) * (e₂.1 : ℝ)) +
          c * (e₁.2 : ℝ) * (e₂.2 : ℝ)) ^ 2 = a * c - b ^ 2) :
    let Δ : ℝ := a * c - b ^ 2
    let q1 : ℝ := a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2
    let q2 : ℝ := a * (e₂.1 : ℝ) ^ 2 + 2 * b * (e₂.1 : ℝ) * (e₂.2 : ℝ) + c * (e₂.2 : ℝ) ^ 2
    let M₁ : ℝ := Real.sqrt (q2 / Δ)
    let M₂ : ℝ := Real.sqrt (q1 / Δ)
    let c₁ : ℝ := (e₂.2 : ℝ) * cx - (e₂.1 : ℝ) * cy
    let c₂ : ℝ := -(e₁.2 : ℝ) * cx + (e₁.1 : ℝ) * cy
    M₂ ≤ M₁ ∧ 0 < M₂ ∧ M₁ * M₂ ≤ (2 / Real.sqrt 3) / Real.sqrt Δ ∧
    (∀ p : ℤ × ℤ, InEllipse a b c cx cy p →
      |((e₂.2 * p.1 - e₂.1 * p.2 : ℤ) : ℝ) - c₁| ≤ M₁ ∧
      |((-e₁.2 * p.1 + e₁.1 * p.2 : ℤ) : ℝ) - c₂| ≤ M₂) ∧
    (∀ m₁ m₂ : ℤ, |(m₁ : ℝ) - c₁| ≤ M₁ / 3 → |(m₂ : ℝ) - c₂| ≤ M₂ / 3 →
      InEllipse a b c cx cy (m₁ * e₁.1 + m₂ * e₂.1, m₁ * e₁.2 + m₂ * e₂.2)) := by
  intro Δ q1 q2 M₁ M₂ c₁ c₂
  set B12 : ℝ := a * (e₁.1 : ℝ) * (e₂.1 : ℝ) +
    b * ((e₁.1 : ℝ) * (e₂.2 : ℝ) + (e₁.2 : ℝ) * (e₂.1 : ℝ)) + c * (e₁.2 : ℝ) * (e₂.2 : ℝ)
  have hq2_pos : 0 < q2 := lt_of_lt_of_le hq1_pos h12
  have hM2_le : M₂ ≤ M₁ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h12 hΔ.le)
  have hM2_pos : 0 < M₂ := Real.sqrt_pos.mpr (div_pos hq1_pos hΔ)
  have hB12_sq : B12 ^ 2 ≤ (1 / 4) * (q1 * q2) := by
    have h1 : B12 ^ 2 ≤ ((1 / 2) * q1) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg B12) hB 2
      rwa [sq_abs] at this
    nlinarith only [h1, hq1_pos, h12]
  have hq12_ub : q1 * q2 ≤ (4 / 3) * Δ := by linarith [hlag, hB12_sq]
  have hM12_ub : M₁ * M₂ ≤ (2 / Real.sqrt 3) / Real.sqrt Δ := by
    have hprod : M₁ * M₂ = Real.sqrt (q1 * q2 / Δ ^ 2) := by
      dsimp only [M₁, M₂]
      rw [← Real.sqrt_mul (div_nonneg hq2_pos.le hΔ.le), div_mul_div_comm, mul_comm q2 q1, ← sq]
    rw [hprod]
    have hrhs : (2 / Real.sqrt 3) / Real.sqrt Δ = Real.sqrt ((4 / 3) * Δ / Δ ^ 2) := by
      have h1 : (4 / 3) * Δ / Δ ^ 2 = (4 / 3) / Δ := by field_simp [hΔ.ne']
      rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    rw [hrhs]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hq12_ub (sq_nonneg Δ))
  have hdetR : (e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ) = 1 := by exact_mod_cast hdet
  have hquad_coord : ∀ x y : ℝ,
      let u1 : ℝ := (e₂.2 : ℝ) * x - (e₂.1 : ℝ) * y
      let u2 : ℝ := -(e₁.2 : ℝ) * x + (e₁.1 : ℝ) * y
      a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = q1 * u1 ^ 2 + 2 * B12 * u1 * u2 + q2 * u2 ^ 2 := by
    intro x y u1 u2
    have hx : x = u1 * (e₁.1 : ℝ) + u2 * (e₂.1 : ℝ) := by
      dsimp only [u1, u2]
      calc x = ((e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ)) * x := by rw [hdetR, one_mul]
        _ = ((e₂.2 : ℝ) * x - (e₂.1 : ℝ) * y) * (e₁.1 : ℝ) + (-(e₁.2 : ℝ) * x + (e₁.1 : ℝ) * y) * (e₂.1 : ℝ) := by ring
    have hy : y = u1 * (e₁.2 : ℝ) + u2 * (e₂.2 : ℝ) := by
      dsimp only [u1, u2]
      calc y = ((e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ)) * y := by rw [hdetR, one_mul]
        _ = ((e₂.2 : ℝ) * x - (e₂.1 : ℝ) * y) * (e₁.2 : ℝ) + (-(e₁.2 : ℝ) * x + (e₁.1 : ℝ) * y) * (e₂.2 : ℝ) := by ring
    conv_lhs => rw [hx, hy]
    dsimp only [q1, q2, B12]; generalize (e₁.1 : ℝ) = X1; generalize (e₁.2 : ℝ) = Y1; generalize (e₂.1 : ℝ) = X2; generalize (e₂.2 : ℝ) = Y2; ring
  refine ⟨hM2_le, hM2_pos, hM12_ub, ?_, ?_⟩
  · intro p hp
    have hq := hquad_coord ((p.1 : ℝ) - cx) ((p.2 : ℝ) - cy)
    dsimp only at hq
    have hu1 : (e₂.2 : ℝ) * ((p.1 : ℝ) - cx) - (e₂.1 : ℝ) * ((p.2 : ℝ) - cy) =
        ((e₂.2 * p.1 - e₂.1 * p.2 : ℤ) : ℝ) - c₁ := by dsimp only [c₁]; push_cast; ring
    have hu2 : -(e₁.2 : ℝ) * ((p.1 : ℝ) - cx) + (e₁.1 : ℝ) * ((p.2 : ℝ) - cy) =
        ((-e₁.2 * p.1 + e₁.1 * p.2 : ℤ) : ℝ) - c₂ := by dsimp only [c₂]; push_cast; ring
    rw [hu1, hu2] at hq
    set d1 : ℝ := ((e₂.2 * p.1 - e₂.1 * p.2 : ℤ) : ℝ) - c₁
    set d2 : ℝ := ((-e₁.2 * p.1 + e₁.1 * p.2 : ℤ) : ℝ) - c₂
    have hle1 : q1 * d1 ^ 2 + 2 * B12 * d1 * d2 + q2 * d2 ^ 2 ≤ 1 := by rw [← hq]; exact hp
    have hΔ' : 0 < q1 * q2 - B12 ^ 2 := by rw [hlag]; exact hΔ
    have ⟨h1', h2'⟩ := quad2_coord_bound hq1_pos hq2_pos hΔ' hle1
    rw [hlag] at h1' h2'
    have hM1sq : M₁ ^ 2 = q2 / Δ := Real.sq_sqrt (div_nonneg hq2_pos.le hΔ.le)
    have hM2sq : M₂ ^ 2 = q1 / Δ := Real.sq_sqrt (div_nonneg hq1_pos.le hΔ.le)
    have hM1_nn : 0 ≤ M₁ := Real.sqrt_nonneg _
    exact ⟨abs_le_of_sq_le (hM1sq.symm ▸ h1') hM1_nn, abs_le_of_sq_le (hM2sq.symm ▸ h2') hM2_pos.le⟩
  · intro m₁ m₂ hm1 hm2
    dsimp only [InEllipse]
    have hq := hquad_coord (((m₁ * e₁.1 + m₂ * e₂.1 : ℤ) : ℝ) - cx) (((m₁ * e₁.2 + m₂ * e₂.2 : ℤ) : ℝ) - cy)
    dsimp only at hq
    have hu1 : (e₂.2 : ℝ) * (((m₁ * e₁.1 + m₂ * e₂.1 : ℤ) : ℝ) - cx) -
        (e₂.1 : ℝ) * (((m₁ * e₁.2 + m₂ * e₂.2 : ℤ) : ℝ) - cy) = (m₁ : ℝ) - c₁ := by
      dsimp only [c₁]; push_cast
      calc (e₂.2 : ℝ) * ((m₁ : ℝ) * (e₁.1 : ℝ) + (m₂ : ℝ) * (e₂.1 : ℝ) - cx) -
          (e₂.1 : ℝ) * ((m₁ : ℝ) * (e₁.2 : ℝ) + (m₂ : ℝ) * (e₂.2 : ℝ) - cy)
          = (m₁ : ℝ) * ((e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ)) - ((e₂.2 : ℝ) * cx - (e₂.1 : ℝ) * cy) := by ring
        _ = (m₁ : ℝ) - ((e₂.2 : ℝ) * cx - (e₂.1 : ℝ) * cy) := by rw [hdetR, mul_one]
    have hu2 : -(e₁.2 : ℝ) * (((m₁ * e₁.1 + m₂ * e₂.1 : ℤ) : ℝ) - cx) +
        (e₁.1 : ℝ) * (((m₁ * e₁.2 + m₂ * e₂.2 : ℤ) : ℝ) - cy) = (m₂ : ℝ) - c₂ := by
      dsimp only [c₂]; push_cast
      calc -(e₁.2 : ℝ) * ((m₁ : ℝ) * (e₁.1 : ℝ) + (m₂ : ℝ) * (e₂.1 : ℝ) - cx) +
          (e₁.1 : ℝ) * ((m₁ : ℝ) * (e₁.2 : ℝ) + (m₂ : ℝ) * (e₂.2 : ℝ) - cy)
          = (m₂ : ℝ) * ((e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ)) - (-(e₁.2 : ℝ) * cx + (e₁.1 : ℝ) * cy) := by ring
        _ = (m₂ : ℝ) - (-(e₁.2 : ℝ) * cx + (e₁.1 : ℝ) * cy) := by rw [hdetR, mul_one]
    rw [hq, hu1, hu2]
    set d1 : ℝ := (m₁ : ℝ) - c₁
    set d2 : ℝ := (m₂ : ℝ) - c₂
    have hq1_ub : q1 * M₁ ^ 2 ≤ 4 / 3 := by
      have hM1sq : M₁ ^ 2 = q2 / Δ := Real.sq_sqrt (div_nonneg hq2_pos.le hΔ.le)
      rw [hM1sq]
      calc q1 * (q2 / Δ) = (q1 * q2) / Δ := (mul_div_assoc q1 q2 Δ).symm
        _ ≤ (4 / 3 * Δ) / Δ := div_le_div_of_nonneg_right hq12_ub hΔ.le
        _ = 4 / 3 := mul_div_cancel_right₀ (4 / 3 : ℝ) hΔ.ne'
    have hq2_ub : q2 * M₂ ^ 2 ≤ 4 / 3 := by
      have hM2sq : M₂ ^ 2 = q1 / Δ := Real.sq_sqrt (div_nonneg hq1_pos.le hΔ.le)
      rw [hM2sq]
      calc q2 * (q1 / Δ) = (q1 * q2) / Δ := by rw [← mul_div_assoc, mul_comm q2 q1]
        _ ≤ (4 / 3 * Δ) / Δ := div_le_div_of_nonneg_right hq12_ub hΔ.le
        _ = 4 / 3 := mul_div_cancel_right₀ (4 / 3 : ℝ) hΔ.ne'
    have h1 : q1 * d1 ^ 2 ≤ (4 / 3) / 9 := by
      have hd1 : d1 ^ 2 ≤ (M₁ / 3) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg d1) hm1 2
        rwa [sq_abs] at this
      have hmul := mul_le_mul_of_nonneg_left hd1 hq1_pos.le
      have heq : q1 * (M₁ / 3) ^ 2 = (q1 * M₁ ^ 2) / 9 := by
        generalize q1 = X; generalize M₁ = Y; ring
      linarith
    have h2 : q2 * d2 ^ 2 ≤ (4 / 3) / 9 := by
      have hd2 : d2 ^ 2 ≤ (M₂ / 3) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg d2) hm2 2
        rwa [sq_abs] at this
      have hmul := mul_le_mul_of_nonneg_left hd2 hq2_pos.le
      have heq : q2 * (M₂ / 3) ^ 2 = (q2 * M₂ ^ 2) / 9 := by
        generalize q2 = X; generalize M₂ = Y; ring
      linarith
    have hcs : 2 * B12 * d1 * d2 ≤ q1 * d1 ^ 2 + q2 * d2 ^ 2 :=
      two_mul_le_quad hq1_pos (by linarith [hB12_sq, mul_pos hq1_pos hq2_pos])
    linarith
/-- For a Gauss-reduced ellipse with `100 ≤ M₂`, any index-`|q| ≥ 2` sublattice coset shrinks
cardinality by at least `3/5` and is itself an affine image of an `ellipseFinset`. -/
private lemma ellipse_sublattice_shrink {a b c cx cy : ℝ} (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2)
    {e₁ e₂ : ℤ × ℤ} (hdet : e₁.1 * e₂.2 - e₁.2 * e₂.1 = 1)
    {M₁ M₂ : ℝ} (hM2_ge : 100 ≤ M₂) (hM2_le : M₂ ≤ M₁)
    (hcard_lb : (1 / 4 : ℝ) * (M₁ * M₂) ≤ ((ellipseFinset a b c cx cy).card : ℝ))
    (hcoord_ub : ∀ p ∈ ellipseFinset a b c cx cy,
      |((e₂.2 * p.1 - e₂.1 * p.2 : ℤ) : ℝ) - ((e₂.2 : ℝ) * cx - (e₂.1 : ℝ) * cy)| ≤ M₁ ∧
      |((-e₁.2 * p.1 + e₁.1 * p.2 : ℤ) : ℝ) - (-(e₁.2 : ℝ) * cx + (e₁.1 : ℝ) * cy)| ≤ M₂)
    (d₁ d₂ q : ℤ) (hgd : Int.gcd d₁ d₂ = 1) (hq : 2 ≤ |q|) (p₀ : ℤ × ℤ)
    {B : Finset (ℤ × ℤ)} (hBE : B ⊆ ellipseFinset a b c cx cy) (hBna : NonAvg B)
    (hBdiv : ∀ p ∈ B, q ∣ d₁ * (p.1 - p₀.1) + d₂ * (p.2 - p₀.2)) :
    ∃ (a' b' c' cx' cy' : ℝ),
      0 < a' ∧ 0 < a' * c' - b' ^ 2 ∧
      (ellipseFinset a' b' c' cx' cy').card * 5 ≤ (ellipseFinset a b c cx cy).card * 3 ∧
      ∃ B' : Finset (ℤ × ℤ), B' ⊆ ellipseFinset a' b' c' cx' cy' ∧ NonAvg B' ∧ B'.card = B.card := by
  classical
  set E := ellipseFinset a b c cx cy
  set Esub : Finset (ℤ × ℤ) := E.filter fun p => q ∣ d₁ * (p.1 - p₀.1) + d₂ * (p.2 - p₀.2)
  have hBsub : B ⊆ Esub := fun p hp => Finset.mem_filter.mpr ⟨hBE hp, hBdiv p hp⟩
  have hshrink : Esub.card * 5 ≤ E.card * 3 := by
    let c₁ : ℝ := (e₂.2 : ℝ) * cx - (e₂.1 : ℝ) * cy
    let c₂ : ℝ := -(e₁.2 : ℝ) * cx + (e₁.1 : ℝ) * cy
    let d₁' : ℤ := d₁ * e₁.1 + d₂ * e₁.2
    let d₂' : ℤ := d₁ * e₂.1 + d₂ * e₂.2
    have hnotboth : ¬(q ∣ d₁') ∨ ¬(q ∣ d₂') := by
      by_contra hall
      push Not at hall
      have hd1_eq : d₁ = e₂.2 * d₁' - e₁.2 * d₂' := by
        dsimp only [d₁', d₂']
        calc d₁ = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * d₁ := by rw [hdet, one_mul]
          _ = e₂.2 * (d₁ * e₁.1 + d₂ * e₁.2) - e₁.2 * (d₁ * e₂.1 + d₂ * e₂.2) := by ring
      have hd2_eq : d₂ = -e₂.1 * d₁' + e₁.1 * d₂' := by
        dsimp only [d₁', d₂']
        calc d₂ = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * d₂ := by rw [hdet, one_mul]
          _ = -e₂.1 * (d₁ * e₁.1 + d₂ * e₁.2) + e₁.1 * (d₁ * e₂.1 + d₂ * e₂.2) := by ring
      have hqd1 : q ∣ d₁ := hd1_eq ▸ dvd_sub (dvd_mul_of_dvd_right hall.1 _) (dvd_mul_of_dvd_right hall.2 _)
      have hqd2 : q ∣ d₂ := hd2_eq ▸ dvd_add (dvd_mul_of_dvd_right hall.1 _) (dvd_mul_of_dvd_right hall.2 _)
      have hqg : q.natAbs ∣ Int.gcd d₁ d₂ :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hqd1) (Int.natAbs_dvd_natAbs.mpr hqd2)
      rw [hgd] at hqg
      have hq1 : q.natAbs = 1 := Nat.dvd_one.mp hqg
      have : |q| = (q.natAbs : ℤ) := Int.abs_eq_natAbs q
      omega
    have hchord_bound : ∀ (v w : ℤ × ℤ) (c_w M_w : ℝ),
        0 ≤ M_w →
        (v.1 * w.2 - v.2 * w.1 = 1 ∨ v.1 * w.2 - v.2 * w.1 = -1) →
        ¬(q ∣ d₁ * v.1 + d₂ * v.2) →
        (∀ p ∈ E, |((if v.1 * w.2 - v.2 * w.1 = 1 then -v.2 * p.1 + v.1 * p.2 else v.2 * p.1 - v.1 * p.2 : ℤ) : ℝ) - c_w| ≤ M_w) →
        (2 * Esub.card : ℝ) ≤ (E.card : ℝ) + (2 * M_w + 1) := by
      intro v w c_w M_w hMw_nn hdet_vw hndiv hbound_w
      let sgn : ℤ := if v.1 * w.2 - v.2 * w.1 = 1 then 1 else -1
      let coord_v : ℤ × ℤ → ℤ := fun p => sgn * (w.2 * p.1 - w.1 * p.2)
      let coord_w : ℤ × ℤ → ℤ := fun p => sgn * (-v.2 * p.1 + v.1 * p.2)
      have hrecon : ∀ p : ℤ × ℤ, p = (coord_v p * v.1 + coord_w p * w.1, coord_v p * v.2 + coord_w p * w.2) := by
        intro p
        rcases hdet_vw with hd1 | hd1
        · have hs : sgn = 1 := by simp [sgn, hd1]
          dsimp only [coord_v, coord_w]; rw [hs]
          apply Prod.ext
          · calc p.1 = (v.1 * w.2 - v.2 * w.1) * p.1 := by rw [hd1, one_mul]
              _ = 1 * (w.2 * p.1 - w.1 * p.2) * v.1 + 1 * (-v.2 * p.1 + v.1 * p.2) * w.1 := by ring
          · calc p.2 = (v.1 * w.2 - v.2 * w.1) * p.2 := by rw [hd1, one_mul]
              _ = 1 * (w.2 * p.1 - w.1 * p.2) * v.2 + 1 * (-v.2 * p.1 + v.1 * p.2) * w.2 := by ring
        · have hs : sgn = -1 := by simp [sgn, hd1]
          dsimp only [coord_v, coord_w]; rw [hs]
          apply Prod.ext
          · calc p.1 = -(v.1 * w.2 - v.2 * w.1) * p.1 := by rw [hd1]; ring
              _ = -1 * (w.2 * p.1 - w.1 * p.2) * v.1 + -1 * (-v.2 * p.1 + v.1 * p.2) * w.1 := by ring
          · calc p.2 = -(v.1 * w.2 - v.2 * w.1) * p.2 := by rw [hd1]; ring
              _ = -1 * (w.2 * p.1 - w.1 * p.2) * v.2 + -1 * (-v.2 * p.1 + v.1 * p.2) * w.2 := by ring
      have hcw_eq : ∀ p : ℤ × ℤ, coord_w p = if v.1 * w.2 - v.2 * w.1 = 1 then -v.2 * p.1 + v.1 * p.2 else v.2 * p.1 - v.1 * p.2 := by
        intro p
        rcases hdet_vw with hd1 | hd1
        · simp [coord_w, sgn, hd1]
        · simp [coord_w, sgn, hd1]; ring
      let K : Finset ℤ := Finset.Icc ⌈c_w - M_w⌉ ⌊c_w + M_w⌋
      have hmemK : ∀ p ∈ E, coord_w p ∈ K := by
        intro p hp
        have hb := hbound_w p hp
        rw [← hcw_eq p] at hb
        have habs := abs_le.mp hb
        exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [habs.1]), Int.le_floor.mpr (by linarith only [habs.2])⟩
      have hfiber_le : ∀ k ∈ K, 2 * (Esub.filter fun p => coord_w p = k).card ≤
          (E.filter fun p => coord_w p = k).card + 1 := by
        intro k _
        let Ek := E.filter fun p => coord_w p = k
        let Esk := Esub.filter fun p => coord_w p = k
        rcases Ek.eq_empty_or_nonempty with hemp | hne
        · have hsub : Esk ⊆ Ek := fun p hp =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
          have hes : Esk = ∅ := Finset.subset_empty.mp (hemp ▸ hsub)
          change 2 * Esk.card ≤ Ek.card + 1
          rw [hes, Finset.card_empty]; omega
        · let Iv := Ek.image coord_v
          let Isv := Esk.image coord_v
          have hinj_v : Set.InjOn coord_v (E.filter fun p => coord_w p = k) := by
            intro p₁ hp₁ p₂ hp₂ heq
            have hw1 : coord_w p₁ = k := (Finset.mem_filter.mp hp₁).2
            have hw2 : coord_w p₂ = k := (Finset.mem_filter.mp hp₂).2
            rw [hrecon p₁, hrecon p₂, heq, hw1, hw2]
          have hIv_card : Iv.card = Ek.card := Finset.card_image_of_injOn hinj_v
          have hIsv_card : Isv.card = Esk.card :=
            Finset.card_image_of_injOn (hinj_v.mono (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
          have hIv_ne : Iv.Nonempty := hne.image _
          let lo := Iv.min' hIv_ne
          let hi := Iv.max' hIv_ne
          have hIcc_sub : Finset.Icc lo hi ⊆ Iv := by
            intro m hm; rw [Finset.mem_Icc] at hm
            obtain ⟨plo, hplo, hlo_eq⟩ := Finset.mem_image.mp (Finset.min'_mem Iv hIv_ne)
            obtain ⟨phi, hphi, hhi_eq⟩ := Finset.mem_image.mp (Finset.max'_mem Iv hIv_ne)
            have hploE : plo ∈ E := (Finset.mem_filter.mp hplo).1
            have hphiE : phi ∈ E := (Finset.mem_filter.mp hphi).1
            have hwlo : coord_w plo = k := (Finset.mem_filter.mp hplo).2
            have hwhi : coord_w phi = k := (Finset.mem_filter.mp hphi).2
            let p₀k : ℤ × ℤ := (k * w.1, k * w.2)
            have hplo_eq : plo = (p₀k.1 + lo * v.1, p₀k.2 + lo * v.2) := by
              have := hrecon plo; rw [hlo_eq, hwlo] at this; dsimp only [p₀k]; ext <;> linarith only [congrArg Prod.fst this, congrArg Prod.snd this]
            have hphi_eq : phi = (p₀k.1 + hi * v.1, p₀k.2 + hi * v.2) := by
              have := hrecon phi; rw [hhi_eq, hwhi] at this; dsimp only [p₀k]; ext <;> linarith only [congrArg Prod.fst this, congrArg Prod.snd this]
            let pm : ℤ × ℤ := (p₀k.1 + m * v.1, p₀k.2 + m * v.2)
            have hpmE : pm ∈ E := by
              rw [mem_ellipseFinset ha hΔ] at hploE hphiE ⊢
              rw [hplo_eq] at hploE; rw [hphi_eq] at hphiE
              exact inEllipse_line_convex ha hΔ p₀k v hm.1 hm.2 hploE hphiE
            have hpm_v : coord_v pm = m := by
              rcases hdet_vw with hd1 | hd1
              · have hs : sgn = 1 := by simp [sgn, hd1]
                dsimp only [coord_v, pm, p₀k]; rw [hs]
                calc 1 * (w.2 * (k * w.1 + m * v.1) - w.1 * (k * w.2 + m * v.2))
                    = m * (v.1 * w.2 - v.2 * w.1) := by ring
                  _ = m := by rw [hd1, mul_one]
              · have hs : sgn = -1 := by simp [sgn, hd1]
                dsimp only [coord_v, pm, p₀k]; rw [hs]
                calc -1 * (w.2 * (k * w.1 + m * v.1) - w.1 * (k * w.2 + m * v.2))
                    = -m * (v.1 * w.2 - v.2 * w.1) := by ring
                  _ = m := by rw [hd1]; ring
            have hpm_w : coord_w pm = k := by
              rcases hdet_vw with hd1 | hd1
              · have hs : sgn = 1 := by simp [sgn, hd1]
                dsimp only [coord_w, pm, p₀k]; rw [hs]
                calc 1 * (-v.2 * (k * w.1 + m * v.1) + v.1 * (k * w.2 + m * v.2))
                    = k * (v.1 * w.2 - v.2 * w.1) := by ring
                  _ = k := by rw [hd1, mul_one]
              · have hs : sgn = -1 := by simp [sgn, hd1]
                dsimp only [coord_w, pm, p₀k]; rw [hs]
                calc -1 * (-v.2 * (k * w.1 + m * v.1) + v.1 * (k * w.2 + m * v.2))
                    = -k * (v.1 * w.2 - v.2 * w.1) := by ring
                  _ = k := by rw [hd1]; ring
            exact Finset.mem_image.mpr ⟨pm, Finset.mem_filter.mpr ⟨hpmE, hpm_w⟩, hpm_v⟩
          have hIv_eq : Iv = Finset.Icc lo hi := by
            apply Finset.Subset.antisymm _ hIcc_sub
            intro m hm; exact Finset.mem_Icc.mpr ⟨Finset.min'_le Iv m hm, Finset.le_max' Iv m hm⟩
          have hIsv_sub : Isv ⊆ Finset.Icc lo hi := by
            rw [← hIv_eq]
            exact Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          have hnc : ∀ m ∈ Isv, m + 1 ∉ Isv := by
            intro m hm1 hm2
            obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hm1
            obtain ⟨p2, hp2, hp2v⟩ := Finset.mem_image.mp hm2
            have hp1s := Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1
            have hp2s := Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1
            have hw1 : coord_w p1 = k := (Finset.mem_filter.mp hp1).2
            have hw2 : coord_w p2 = k := (Finset.mem_filter.mp hp2).2
            have hdiff1 : p2.1 - p1.1 = v.1 := by
              have h1 := hrecon p1; have h2 := hrecon p2
              rw [hw1] at h1; rw [hw2, hp2v] at h2; linarith only [congrArg Prod.fst h1, congrArg Prod.fst h2]
            have hdiff2 : p2.2 - p1.2 = v.2 := by
              have h1 := hrecon p1; have h2 := hrecon p2
              rw [hw1] at h1; rw [hw2, hp2v] at h2; linarith only [congrArg Prod.snd h1, congrArg Prod.snd h2]
            have hdvd : q ∣ (d₁ * (p2.1 - p₀.1) + d₂ * (p2.2 - p₀.2)) -
                (d₁ * (p1.1 - p₀.1) + d₂ * (p1.2 - p₀.2)) := dvd_sub hp2s.2 hp1s.2
            have heq : (d₁ * (p2.1 - p₀.1) + d₂ * (p2.2 - p₀.2)) -
                (d₁ * (p1.1 - p₀.1) + d₂ * (p1.2 - p₀.2)) = d₁ * v.1 + d₂ * v.2 := by
              rw [← hdiff1, ← hdiff2]; ring
            rw [heq] at hdvd; exact hndiv hdvd
          have hcard := card_no_consec_Icc hIsv_sub hnc
          rw [hIsv_card, ← hIv_eq, hIv_card] at hcard; exact hcard
      have hsum_E : ∑ k ∈ K, (E.filter fun p => coord_w p = k).card = E.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨coord_w p, hmemK p hp, hp, rfl⟩⟩
        · intro k1 _ k2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      have hsum_Es : ∑ k ∈ K, (Esub.filter fun p => coord_w p = k).card = Esub.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨coord_w p, hmemK p (Finset.mem_filter.mp hp).1, hp, rfl⟩⟩
        · intro k1 _ k2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      have htot : 2 * Esub.card ≤ E.card + K.card := by
        calc 2 * Esub.card = ∑ k ∈ K, 2 * (Esub.filter fun p => coord_w p = k).card := by
              rw [← Finset.mul_sum, hsum_Es]
          _ ≤ ∑ k ∈ K, ((E.filter fun p => coord_w p = k).card + 1) := Finset.sum_le_sum hfiber_le
          _ = E.card + K.card := by rw [Finset.sum_add_distrib, hsum_E, Finset.sum_const, smul_eq_mul, mul_one]
      have hK_ub : (K.card : ℝ) ≤ 2 * M_w + 1 := int_card_abs_sub_le_ub c_w M_w hMw_nn
      have htotR : (2 * Esub.card : ℝ) ≤ (E.card : ℝ) + (K.card : ℝ) := by exact_mod_cast htot
      linarith only [htotR, hK_ub]
    have hreal : (2 * Esub.card : ℝ) ≤ (6 / 5 : ℝ) * (E.card : ℝ) := by
      rcases hnotboth with hnd1 | hnd2
      · have hb := hchord_bound e₁ e₂ c₂ M₂ (by linarith) (Or.inl hdet) hnd1 (fun p hp => by
          simp only [hdet, ↓reduceIte]; exact (hcoord_ub p hp).2)
        have hM_small : 2 * M₂ + 1 ≤ (1 / 5 : ℝ) * (E.card : ℝ) := by nlinarith only [hM2_ge, hM2_le, hcard_lb]
        linarith only [hb, hM_small]
      · have hdet' : e₂.1 * e₁.2 - e₂.2 * e₁.1 = -1 := by linarith only [hdet]
        have hb := hchord_bound e₂ e₁ c₁ M₁ (by linarith only [hM2_ge, hM2_le]) (Or.inr hdet') hnd2 (fun p hp => by
          have hne : e₂.1 * e₁.2 - e₂.2 * e₁.1 ≠ 1 := by omega
          simp only [hne, ↓reduceIte]; exact (hcoord_ub p hp).1)
        have hM_small : 2 * M₁ + 1 ≤ (1 / 5 : ℝ) * (E.card : ℝ) := by nlinarith only [hM2_ge, hM2_le, hcard_lb]
        linarith only [hb, hM_small]
    have h5 : ((Esub.card * 5 : ℕ) : ℝ) ≤ ((E.card * 3 : ℕ) : ℝ) := by push_cast; linarith only [hreal]
    exact_mod_cast h5
  let u₁ : ℤ := -Int.gcdB d₁ d₂
  let u₂ : ℤ := Int.gcdA d₁ d₂
  have hdu : d₁ * u₂ - d₂ * u₁ = 1 := by
    have h := Int.gcd_eq_gcd_ab d₁ d₂
    rw [hgd] at h; norm_num at h
    dsimp only [u₁, u₂]; linarith
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hq; omega
  have hqR_ne : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq_ne
  let ψ : ℤ × ℤ →+ ℤ × ℤ := {
    toFun := fun st => (q * u₂ * st.1 - d₂ * st.2, -q * u₁ * st.1 + d₁ * st.2)
    map_zero' := by simp
    map_add' := fun x y => by ext <;> simp <;> ring
  }
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have h1 : q * u₂ * (x.1 - y.1) - d₂ * (x.2 - y.2) = 0 := by
      have := congrArg Prod.fst hxy
      change q * u₂ * x.1 - d₂ * x.2 = q * u₂ * y.1 - d₂ * y.2 at this
      linarith only [this]
    have h2 : -q * u₁ * (x.1 - y.1) + d₁ * (x.2 - y.2) = 0 := by
      have := congrArg Prod.snd hxy
      change -q * u₁ * x.1 + d₁ * x.2 = -q * u₁ * y.1 + d₁ * y.2 at this
      linarith only [this]
    have hfst : q * (x.1 - y.1) = 0 := by
      calc q * (x.1 - y.1) = q * (d₁ * u₂ - d₂ * u₁) * (x.1 - y.1) := by rw [hdu, mul_one]
        _ = d₁ * (q * u₂ * (x.1 - y.1) - d₂ * (x.2 - y.2)) + d₂ * (-q * u₁ * (x.1 - y.1) + d₁ * (x.2 - y.2)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hsnd : x.2 - y.2 = 0 := by
      calc x.2 - y.2 = (d₁ * u₂ - d₂ * u₁) * (x.2 - y.2) := by rw [hdu, one_mul]
        _ = u₁ * (q * u₂ * (x.1 - y.1) - d₂ * (x.2 - y.2)) + u₂ * (-q * u₁ * (x.1 - y.1) + d₁ * (x.2 - y.2)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hx1 : x.1 = y.1 := by
      rcases mul_eq_zero.mp hfst with hq0 | hxy1
      · exact absurd hq0 hq_ne
      · omega
    exact Prod.ext hx1 (by omega)
  let dx : ℝ := cx - (p₀.1 : ℝ)
  let dy : ℝ := cy - (p₀.2 : ℝ)
  let sx : ℝ := ((d₁ : ℝ) * dx + (d₂ : ℝ) * dy) / (q : ℝ)
  let sy : ℝ := (u₁ : ℝ) * dx + (u₂ : ℝ) * dy
  let m11 : ℝ := (q : ℝ) * (u₂ : ℝ)
  let m12 : ℝ := -(d₂ : ℝ)
  let m21 : ℝ := -(q : ℝ) * (u₁ : ℝ)
  let m22 : ℝ := (d₁ : ℝ)
  let a' : ℝ := a * m11 ^ 2 + 2 * b * m11 * m21 + c * m21 ^ 2
  let b' : ℝ := a * m11 * m12 + b * (m11 * m22 + m21 * m12) + c * m21 * m22
  let c' : ℝ := a * m12 ^ 2 + 2 * b * m12 * m22 + c * m22 ^ 2
  have hduR : (d₁ : ℝ) * (u₂ : ℝ) - (d₂ : ℝ) * (u₁ : ℝ) = 1 := by exact_mod_cast hdu
  have ha'_pos : 0 < a' := by
    have hdecomp : a' = a * (m11 + (b / a) * m21) ^ 2 + ((a * c - b ^ 2) / a) * m21 ^ 2 := by
      dsimp only [a']; generalize m11 = X1; generalize m21 = X2; field_simp [ha.ne']; ring
    rw [hdecomp]
    by_cases hm21 : m21 = 0
    · have hu1_0 : (u₁ : ℝ) = 0 := by
        dsimp only [m21] at hm21
        have : (q : ℝ) * (u₁ : ℝ) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hqR_ne
      have hu2_ne : (u₂ : ℝ) ≠ 0 := by
        intro hu2_0; rw [hu1_0, hu2_0] at hduR; norm_num at hduR
      have hm11_ne : m11 ≠ 0 := mul_ne_zero hqR_ne hu2_ne
      rw [hm21]; simp; positivity
    · have h1 : 0 ≤ a * (m11 + (b / a) * m21) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      have h2 : 0 < ((a * c - b ^ 2) / a) * m21 ^ 2 := mul_pos (div_pos hΔ ha) (sq_pos_of_ne_zero hm21)
      linarith only [h1, h2]
  have hΔ'_pos : 0 < a' * c' - b' ^ 2 := by
    have hid : a' * c' - b' ^ 2 = (a * c - b ^ 2) * (m11 * m22 - m12 * m21) ^ 2 := by
      dsimp only [a', b', c']; generalize m11 = X11; generalize m12 = X12; generalize m21 = X21; generalize m22 = X22; ring
    have hdetM : m11 * m22 - m12 * m21 = (q : ℝ) := by
      dsimp only [m11, m12, m21, m22]
      calc (q : ℝ) * (u₂ : ℝ) * (d₁ : ℝ) - -(d₂ : ℝ) * (-(q : ℝ) * (u₁ : ℝ))
          = (q : ℝ) * ((d₁ : ℝ) * (u₂ : ℝ) - (d₂ : ℝ) * (u₁ : ℝ)) := by ring
        _ = (q : ℝ) := by rw [hduR, mul_one]
    rw [hid, hdetM]; exact mul_pos hΔ (sq_pos_of_ne_zero hqR_ne)
  have hinE_iff : ∀ st : ℤ × ℤ, InEllipse a' b' c' sx sy st ↔ InEllipse a b c cx cy (p₀ + ψ st) := by
    intro st
    dsimp only [InEllipse]
    have hx : (((p₀ + ψ st).1 : ℤ) : ℝ) - cx = m11 * ((st.1 : ℝ) - sx) + m12 * ((st.2 : ℝ) - sy) := by
      have hfst : (p₀ + ψ st).1 = p₀.1 + (q * u₂ * st.1 - d₂ * st.2) := rfl
      rw [hfst]
      dsimp only [m11, m12, sx, sy, dx, dy]
      push_cast
      have hq_cancel : (q : ℝ) * (u₂ : ℝ) * (((d₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (d₂ : ℝ) * (cy - (p₀.2 : ℝ))) / (q : ℝ)) =
          (u₂ : ℝ) * ((d₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (d₂ : ℝ) * (cy - (p₀.2 : ℝ))) := by
        field_simp [hqR_ne]
      have hcancel : (u₂ : ℝ) * ((d₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (d₂ : ℝ) * (cy - (p₀.2 : ℝ))) -
          (d₂ : ℝ) * ((u₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (u₂ : ℝ) * (cy - (p₀.2 : ℝ))) = cx - (p₀.1 : ℝ) := by
        calc (u₂ : ℝ) * ((d₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (d₂ : ℝ) * (cy - (p₀.2 : ℝ))) -
            (d₂ : ℝ) * ((u₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (u₂ : ℝ) * (cy - (p₀.2 : ℝ)))
            = ((d₁ : ℝ) * (u₂ : ℝ) - (d₂ : ℝ) * (u₁ : ℝ)) * (cx - (p₀.1 : ℝ)) := by ring
          _ = cx - (p₀.1 : ℝ) := by rw [hduR, one_mul]
      linarith
    have hy : (((p₀ + ψ st).2 : ℤ) : ℝ) - cy = m21 * ((st.1 : ℝ) - sx) + m22 * ((st.2 : ℝ) - sy) := by
      have hsnd : (p₀ + ψ st).2 = p₀.2 + (-q * u₁ * st.1 + d₁ * st.2) := rfl
      rw [hsnd]
      dsimp only [m21, m22, sx, sy, dx, dy]
      push_cast
      have hq_cancel : -(q : ℝ) * (u₁ : ℝ) * (((d₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (d₂ : ℝ) * (cy - (p₀.2 : ℝ))) / (q : ℝ)) =
          -(u₁ : ℝ) * ((d₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (d₂ : ℝ) * (cy - (p₀.2 : ℝ))) := by
        field_simp [hqR_ne]
      have hcancel : -(u₁ : ℝ) * ((d₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (d₂ : ℝ) * (cy - (p₀.2 : ℝ))) +
          (d₁ : ℝ) * ((u₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (u₂ : ℝ) * (cy - (p₀.2 : ℝ))) = cy - (p₀.2 : ℝ) := by
        calc -(u₁ : ℝ) * ((d₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (d₂ : ℝ) * (cy - (p₀.2 : ℝ))) +
            (d₁ : ℝ) * ((u₁ : ℝ) * (cx - (p₀.1 : ℝ)) + (u₂ : ℝ) * (cy - (p₀.2 : ℝ)))
            = ((d₁ : ℝ) * (u₂ : ℝ) - (d₂ : ℝ) * (u₁ : ℝ)) * (cy - (p₀.2 : ℝ)) := by ring
          _ = cy - (p₀.2 : ℝ) := by rw [hduR, one_mul]
      linarith
    have heq : a * ((((p₀ + ψ st).1 : ℤ) : ℝ) - cx) ^ 2 +
        2 * b * ((((p₀ + ψ st).1 : ℤ) : ℝ) - cx) * ((((p₀ + ψ st).2 : ℤ) : ℝ) - cy) +
        c * ((((p₀ + ψ st).2 : ℤ) : ℝ) - cy) ^ 2 =
        a' * ((st.1 : ℝ) - sx) ^ 2 + 2 * b' * ((st.1 : ℝ) - sx) * ((st.2 : ℝ) - sy) + c' * ((st.2 : ℝ) - sy) ^ 2 := by
      rw [hx, hy]; dsimp only [a', b', c']; generalize m11 = X11; generalize m12 = X12; generalize m21 = X21; generalize m22 = X22; generalize (st.1 : ℝ) - sx = U; generalize (st.2 : ℝ) - sy = V; ring
    rw [heq]
  set E' := ellipseFinset a' b' c' sx sy
  have himg_eq : E'.image (fun st => p₀ + ψ st) = Esub := by
    ext p
    simp only [E', Esub, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨st, hst, rfl⟩
      rw [mem_ellipseFinset ha'_pos hΔ'_pos, hinE_iff] at hst
      refine ⟨(mem_ellipseFinset ha hΔ _).mpr hst, ?_⟩
      refine ⟨st.1, ?_⟩
      dsimp only [ψ]
      simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
      calc d₁ * (q * u₂ * st.1 - d₂ * st.2) + d₂ * (-q * u₁ * st.1 + d₁ * st.2)
          = q * (d₁ * u₂ - d₂ * u₁) * st.1 := by ring
        _ = q * st.1 := by rw [hdu, mul_one]
    · rintro ⟨hpE, ⟨s, hs⟩⟩
      let t : ℤ := u₁ * (p.1 - p₀.1) + u₂ * (p.2 - p₀.2)
      have hp_eq : p₀ + ψ (s, t) = p := by
        ext
        · dsimp only [ψ, t]; simp only [Prod.fst_add]
          calc p₀.1 + (q * u₂ * s - d₂ * (u₁ * (p.1 - p₀.1) + u₂ * (p.2 - p₀.2)))
              = p₀.1 + (u₂ * (q * s) - d₂ * (u₁ * (p.1 - p₀.1) + u₂ * (p.2 - p₀.2))) := by ring
            _ = p₀.1 + (u₂ * (d₁ * (p.1 - p₀.1) + d₂ * (p.2 - p₀.2)) - d₂ * (u₁ * (p.1 - p₀.1) + u₂ * (p.2 - p₀.2))) := by rw [← hs]
            _ = p₀.1 + (d₁ * u₂ - d₂ * u₁) * (p.1 - p₀.1) := by ring
            _ = p.1 := by rw [hdu]; ring
        · dsimp only [ψ, t]; simp only [Prod.snd_add]
          calc p₀.2 + (-q * u₁ * s + d₁ * (u₁ * (p.1 - p₀.1) + u₂ * (p.2 - p₀.2)))
              = p₀.2 + (-u₁ * (q * s) + d₁ * (u₁ * (p.1 - p₀.1) + u₂ * (p.2 - p₀.2))) := by ring
            _ = p₀.2 + (-u₁ * (d₁ * (p.1 - p₀.1) + d₂ * (p.2 - p₀.2)) + d₁ * (u₁ * (p.1 - p₀.1) + u₂ * (p.2 - p₀.2))) := by rw [← hs]
            _ = p₀.2 + (d₁ * u₂ - d₂ * u₁) * (p.2 - p₀.2) := by ring
            _ = p.2 := by rw [hdu]; ring
      refine ⟨(s, t), ?_, hp_eq⟩
      rw [mem_ellipseFinset ha'_pos hΔ'_pos, hinE_iff, hp_eq]
      exact (mem_ellipseFinset ha hΔ p).mp hpE
  have hE'_card : E'.card = Esub.card := by
    rw [← himg_eq, Finset.card_image_of_injective _ (fun x y h => hψ_inj (add_left_cancel h))]
  let B' : Finset (ℤ × ℤ) := E'.filter fun st => p₀ + ψ st ∈ B
  have hB'_img : B'.image (fun st => p₀ + ψ st) = B := by
    ext p
    simp only [B', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨st, ⟨_, hst⟩, rfl⟩; exact hst
    · intro hpB
      have hpEs : p ∈ Esub := hBsub hpB
      rw [← himg_eq] at hpEs
      obtain ⟨st, hst, rfl⟩ := Finset.mem_image.mp hpEs
      exact ⟨st, ⟨hst, hpB⟩, rfl⟩
  have hB'_na : NonAvg B' := NonAvg.of_affine_inj ψ hψ_inj p₀ (hB'_img.symm ▸ hBna)
  have hB'_card : B'.card = B.card := by
    rw [← hB'_img, Finset.card_image_of_injective _ (fun x y h => hψ_inj (add_left_cancel h))]
  exact ⟨a', b', c', sx, sy, ha'_pos, hΔ'_pos, hE'_card ▸ hshrink, B', Finset.filter_subset _ _, hB'_na, hB'_card⟩
/-- Structure theorem for any 2D integer ellipse `E`: either `A ⊆ E` concentrates on a 1D line
(with `≤ 201` loss), or `E` embeds into an axis-aligned box `[0, L₁) × [0, L₂)` of area
`≤ 36 |E|` AND every index-`≥ 2` sublattice shrinks `|E|` by `3/5`. -/
private lemma ellipseFinset_structure {a b c cx cy : ℝ} (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2)
    {A : Finset (ℤ × ℤ)} (hAE : A ⊆ ellipseFinset a b c cx cy) (hAna : NonAvg A) :
    (∃ T : Finset ℤ, NonAvg T ∧ (A.card : ℝ) ≤ 201 * (T.card : ℝ) ∧
        ∀ x ∈ T, 0 ≤ x ∧ x < ((ellipseFinset a b c cx cy).card : ℤ)) ∨
    (∃ (L₁ L₂ : ℕ) (φ : ℤ × ℤ ≃+ ℤ × ℤ) (t : ℤ × ℤ),
      1 ≤ L₁ ∧ 1 ≤ L₂ ∧ (L₁ : ℝ) * (L₂ : ℝ) ≤ 36 * ((ellipseFinset a b c cx cy).card : ℝ) ∧
      (∀ p ∈ ellipseFinset a b c cx cy,
        0 ≤ (φ p + t).1 ∧ (φ p + t).1 < (L₁ : ℤ) ∧ 0 ≤ (φ p + t).2 ∧ (φ p + t).2 < (L₂ : ℤ)) ∧
      (∀ (d₁ d₂ q : ℤ) (p₀ : ℤ × ℤ), Int.gcd d₁ d₂ = 1 → 2 ≤ |q| →
        ∀ B ⊆ ellipseFinset a b c cx cy, NonAvg B →
        (∀ p ∈ B, q ∣ d₁ * (p.1 - p₀.1) + d₂ * (p.2 - p₀.2)) →
        ∃ (a' b' c' cx' cy' : ℝ),
          0 < a' ∧ 0 < a' * c' - b' ^ 2 ∧
          (ellipseFinset a' b' c' cx' cy').card * 5 ≤ (ellipseFinset a b c cx cy).card * 3 ∧
          ∃ B' : Finset (ℤ × ℤ), B' ⊆ ellipseFinset a' b' c' cx' cy' ∧ NonAvg B' ∧ B'.card = B.card)) := by
  classical
  set E := ellipseFinset a b c cx cy
  obtain ⟨e₁, e₂, hdet, hq1_pos, h12, hB, hlag⟩ := gauss_reduce_quad a b c ha hΔ
  have hgb := ellipse_gauss_bounds ha hΔ (cx := cx) (cy := cy) hdet hq1_pos h12 hB hlag
  dsimp only at hgb
  obtain ⟨hM2_le, hM2_pos, _hM12_ub, hcoord_ub, hgrid_in⟩ := hgb
  set Δ : ℝ := a * c - b ^ 2
  set q1 : ℝ := a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2
  set q2 : ℝ := a * (e₂.1 : ℝ) ^ 2 + 2 * b * (e₂.1 : ℝ) * (e₂.2 : ℝ) + c * (e₂.2 : ℝ) ^ 2
  set M₁ : ℝ := Real.sqrt (q2 / Δ)
  set M₂ : ℝ := Real.sqrt (q1 / Δ)
  set c₁ : ℝ := (e₂.2 : ℝ) * cx - (e₂.1 : ℝ) * cy
  set c₂ : ℝ := -(e₁.2 : ℝ) * cx + (e₁.1 : ℝ) * cy
  let m₁fn : ℤ × ℤ → ℤ := fun p => e₂.2 * p.1 - e₂.1 * p.2
  let m₂fn : ℤ × ℤ → ℤ := fun p => -e₁.2 * p.1 + e₁.1 * p.2
  have hrecon : ∀ p : ℤ × ℤ, p = (m₁fn p * e₁.1 + m₂fn p * e₂.1, m₁fn p * e₁.2 + m₂fn p * e₂.2) := by
    intro p; dsimp only [m₁fn, m₂fn]
    apply Prod.ext
    · calc p.1 = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * p.1 := by rw [hdet, one_mul]
        _ = (e₂.2 * p.1 - e₂.1 * p.2) * e₁.1 + (-e₁.2 * p.1 + e₁.1 * p.2) * e₂.1 := by ring
    · calc p.2 = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * p.2 := by rw [hdet, one_mul]
        _ = (e₂.2 * p.1 - e₂.1 * p.2) * e₁.2 + (-e₁.2 * p.1 + e₁.1 * p.2) * e₂.2 := by ring
  by_cases hsmall : M₂ < 100
  · left
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    let K : Finset ℤ := Finset.Icc ⌈c₂ - M₂⌉ ⌊c₂ + M₂⌋
    have hK_card : K.card ≤ 201 := by
      have h1 : (K.card : ℝ) ≤ 2 * M₂ + 1 := int_card_abs_sub_le_ub c₂ M₂ hM2_pos.le
      have h2 : (K.card : ℝ) < 201 := by linarith only [h1, hsmall]
      exact_mod_cast h2.le
    have hmemK : ∀ p ∈ A, m₂fn p ∈ K := by
      intro p hp
      have hb := (hcoord_ub p ((mem_ellipseFinset ha hΔ p).mp (hAE hp))).2
      have habs := abs_le.mp hb
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [habs.1]), Int.le_floor.mpr (by linarith only [habs.2])⟩
    have hKne : K.Nonempty := ⟨m₂fn hAne.choose, hmemK _ hAne.choose_spec⟩
    obtain ⟨k₀, hk₀, hk₀_max⟩ := Finset.exists_max_image K (fun k => (A.filter fun p => m₂fn p = k).card) hKne
    let S := A.filter fun p => m₂fn p = k₀
    have hcard_le : A.card ≤ 201 * S.card := by
      have hsum : ∑ k ∈ K, (A.filter fun p => m₂fn p = k).card = A.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨m₂fn p, hmemK p hp, hp, rfl⟩⟩
        · intro k1 _ k2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      calc A.card = ∑ k ∈ K, (A.filter fun p => m₂fn p = k).card := hsum.symm
        _ ≤ ∑ _k ∈ K, S.card := Finset.sum_le_sum hk₀_max
        _ = K.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 201 * S.card := Nat.mul_le_mul_right S.card hK_card
    have he₁_ne : e₁ ≠ (0, 0) := by intro h0; rw [h0] at hdet; simp at hdet
    have hline : ∀ p ∈ S, ∃ m : ℤ, p = ((k₀ * e₂.1) + m * e₁.1, (k₀ * e₂.2) + m * e₁.2) := by
      intro p hp
      have hmk : m₂fn p = k₀ := (Finset.mem_filter.mp hp).2
      refine ⟨m₁fn p, ?_⟩
      have hr := hrecon p
      rw [hmk] at hr
      ext <;> linarith only [congrArg Prod.fst hr, congrArg Prod.snd hr]
    obtain ⟨T, hTna, hTcard, hTbd⟩ := ellipseFinset_line_1d ha hΔ
      (Finset.Subset.trans (Finset.filter_subset _ _) hAE) (hAna.subset (Finset.filter_subset _ _))
      (k₀ * e₂.1, k₀ * e₂.2) e₁ he₁_ne hline
    refine ⟨T, hTna, ?_, hTbd⟩
    rw [hTcard]; exact_mod_cast hcard_le
  · right
    push Not at hsmall
    let I₁ : Finset ℤ := Finset.Icc ⌈c₁ - M₁ / 3⌉ ⌊c₁ + M₁ / 3⌋
    let I₂ : Finset ℤ := Finset.Icc ⌈c₂ - M₂ / 3⌉ ⌊c₂ + M₂ / 3⌋
    let invFn : ℤ × ℤ → ℤ × ℤ := fun m => (m.1 * e₁.1 + m.2 * e₂.1, m.1 * e₁.2 + m.2 * e₂.2)
    have hinv_inj : Function.Injective invFn := by
      intro u v huv
      have h1 : (u.1 - v.1) * e₁.1 + (u.2 - v.2) * e₂.1 = 0 := by
        have := congrArg Prod.fst huv; dsimp only [invFn] at this; linarith only [this]
      have h2 : (u.1 - v.1) * e₁.2 + (u.2 - v.2) * e₂.2 = 0 := by
        have := congrArg Prod.snd huv; dsimp only [invFn] at this; linarith only [this]
      have hf1 : u.1 - v.1 = 0 := by
        calc u.1 - v.1 = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * (u.1 - v.1) := by rw [hdet, one_mul]
          _ = e₂.2 * ((u.1 - v.1) * e₁.1 + (u.2 - v.2) * e₂.1) - e₂.1 * ((u.1 - v.1) * e₁.2 + (u.2 - v.2) * e₂.2) := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hf2 : u.2 - v.2 = 0 := by
        calc u.2 - v.2 = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * (u.2 - v.2) := by rw [hdet, one_mul]
          _ = -e₁.2 * ((u.1 - v.1) * e₁.1 + (u.2 - v.2) * e₂.1) + e₁.1 * ((u.1 - v.1) * e₁.2 + (u.2 - v.2) * e₂.2) := by ring
          _ = 0 := by rw [h1, h2]; ring
      exact Prod.ext (by omega) (by omega)
    have hgrid_sub : (I₁ ×ˢ I₂).image invFn ⊆ E := by
      intro p hp
      obtain ⟨⟨m₁, m₂⟩, hm, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hm
      rw [mem_ellipseFinset ha hΔ]
      apply hgrid_in m₁ m₂
      · rw [abs_le]
        have h1 : c₁ - M₁ / 3 ≤ (⌈c₁ - M₁ / 3⌉ : ℝ) := Int.le_ceil _
        have h2 : (⌊c₁ + M₁ / 3⌋ : ℝ) ≤ c₁ + M₁ / 3 := Int.floor_le _
        have hm1a : (⌈c₁ - M₁ / 3⌉ : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm.1.1
        have hm1b : (m₁ : ℝ) ≤ (⌊c₁ + M₁ / 3⌋ : ℝ) := by exact_mod_cast hm.1.2
        constructor <;> linarith
      · rw [abs_le]
        have h1 : c₂ - M₂ / 3 ≤ (⌈c₂ - M₂ / 3⌉ : ℝ) := Int.le_ceil _
        have h2 : (⌊c₂ + M₂ / 3⌋ : ℝ) ≤ c₂ + M₂ / 3 := Int.floor_le _
        have hm2a : (⌈c₂ - M₂ / 3⌉ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm.2.1
        have hm2b : (m₂ : ℝ) ≤ (⌊c₂ + M₂ / 3⌋ : ℝ) := by exact_mod_cast hm.2.2
        constructor <;> linarith
    have hcard_lb : (1 / 4 : ℝ) * (M₁ * M₂) ≤ (E.card : ℝ) := by
      have hle : I₁.card * I₂.card ≤ E.card := by
        have h1 := Finset.card_le_card hgrid_sub
        rwa [Finset.card_image_of_injective _ hinv_inj, Finset.card_product] at h1
      have hI1 : M₁ / 2 ≤ (I₁.card : ℝ) := by
        have := int_card_abs_sub_le_lb c₁ (M₁ / 3) (by linarith)
        linarith
      have hI2 : M₂ / 2 ≤ (I₂.card : ℝ) := by
        have := int_card_abs_sub_le_lb c₂ (M₂ / 3) (by linarith)
        linarith
      have hleR : (I₁.card : ℝ) * (I₂.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hle
      have hmul := mul_le_mul hI1 hI2 (by linarith only [hsmall]) (Nat.cast_nonneg _)
      linarith only [hmul, hleR]
    let φ : ℤ × ℤ ≃+ ℤ × ℤ := {
      toFun := fun p => (m₁fn p, m₂fn p)
      invFun := invFn
      left_inv := fun p => (hrecon p).symm
      right_inv := fun m => by
        dsimp only [invFn, m₁fn, m₂fn]
        apply Prod.ext
        · calc e₂.2 * (m.1 * e₁.1 + m.2 * e₂.1) - e₂.1 * (m.1 * e₁.2 + m.2 * e₂.2)
              = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * m.1 := by ring
            _ = m.1 := by rw [hdet, one_mul]
        · calc -e₁.2 * (m.1 * e₁.1 + m.2 * e₂.1) + e₁.1 * (m.1 * e₁.2 + m.2 * e₂.2)
              = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * m.2 := by ring
            _ = m.2 := by rw [hdet, one_mul]
      map_add' := fun p q => by dsimp only [m₁fn, m₂fn]; ext <;> simp <;> ring
    }
    let lo₁ : ℤ := ⌈c₁ - M₁⌉
    let hi₁ : ℤ := ⌊c₁ + M₁⌋
    let lo₂ : ℤ := ⌈c₂ - M₂⌉
    let hi₂ : ℤ := ⌊c₂ + M₂⌋
    let L₁ : ℕ := (hi₁ - lo₁ + 1).toNat
    let L₂ : ℕ := (hi₂ - lo₂ + 1).toNat
    have hI1_ge : (1 : ℝ) ≤ ((Finset.Icc lo₁ hi₁).card : ℝ) := by
      have := int_card_abs_sub_le_lb c₁ M₁ (by linarith); linarith
    have hI2_ge : (1 : ℝ) ≤ ((Finset.Icc lo₂ hi₂).card : ℝ) := by
      have := int_card_abs_sub_le_lb c₂ M₂ (by linarith); linarith
    have hlo1_le : lo₁ ≤ hi₁ := by
      by_contra hgt
      have : Finset.Icc lo₁ hi₁ = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.card_empty] at hI1_ge; norm_num at hI1_ge
    have hlo2_le : lo₂ ≤ hi₂ := by
      by_contra hgt
      have : Finset.Icc lo₂ hi₂ = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.card_empty] at hI2_ge; norm_num at hI2_ge
    have hL1_eq : (L₁ : ℤ) = hi₁ - lo₁ + 1 := by dsimp only [L₁]; omega
    have hL2_eq : (L₂ : ℤ) = hi₂ - lo₂ + 1 := by dsimp only [L₂]; omega
    have hL1_pos : 1 ≤ L₁ := by omega
    have hL2_pos : 1 ≤ L₂ := by omega
    have hL1_ub : (L₁ : ℝ) ≤ 2 * M₁ + 1 := by
      have hc := int_card_Icc lo₁ hi₁ hlo1_le
      have hub := int_card_abs_sub_le_ub c₁ M₁ (by linarith)
      have hEq : (L₁ : ℝ) = ((Finset.Icc lo₁ hi₁).card : ℝ) := by exact_mod_cast (by omega : (L₁ : ℤ) = ((Finset.Icc lo₁ hi₁).card : ℤ))
      linarith
    have hL2_ub : (L₂ : ℝ) ≤ 2 * M₂ + 1 := by
      have hc := int_card_Icc lo₂ hi₂ hlo2_le
      have hub := int_card_abs_sub_le_ub c₂ M₂ (by linarith)
      have hEq : (L₂ : ℝ) = ((Finset.Icc lo₂ hi₂).card : ℝ) := by exact_mod_cast (by omega : (L₂ : ℤ) = ((Finset.Icc lo₂ hi₂).card : ℤ))
      linarith
    have harea : (L₁ : ℝ) * (L₂ : ℝ) ≤ 36 * (E.card : ℝ) := by
      have h1 : (L₁ : ℝ) ≤ 3 * M₁ := by linarith only [hL1_ub, hsmall, hM2_le]
      have h2 : (L₂ : ℝ) ≤ 3 * M₂ := by linarith only [hL2_ub, hsmall]
      have hmul := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith only [hsmall, hM2_le])
      linarith only [hmul, hcard_lb]
    refine ⟨L₁, L₂, φ, (-lo₁, -lo₂), hL1_pos, hL2_pos, harea, ?_, ?_⟩
    · intro p hp
      have hb := hcoord_ub p ((mem_ellipseFinset ha hΔ p).mp hp)
      have h1 := abs_le.mp hb.1
      have h2 := abs_le.mp hb.2
      have hm1_lo : lo₁ ≤ m₁fn p := Int.ceil_le.mpr (by linarith only [h1.1])
      have hm1_hi : m₁fn p ≤ hi₁ := Int.le_floor.mpr (by linarith only [h1.2])
      have hm2_lo : lo₂ ≤ m₂fn p := Int.ceil_le.mpr (by linarith only [h2.1])
      have hm2_hi : m₂fn p ≤ hi₂ := Int.le_floor.mpr (by linarith only [h2.2])
      simp only [φ, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add]; omega
    · intro d₁ d₂ q p₀ hgd hq B hBE hBna hBdiv
      exact ellipse_sublattice_shrink ha hΔ hdet hsmall hM2_le hcard_lb
        (fun p hp => hcoord_ub p ((mem_ellipseFinset ha hΔ p).mp hp))
        d₁ d₂ q hgd hq p₀ hBE hBna hBdiv
/-- 2D parallelogram centered at `(x₀, y₀)` either lies on at most 2 parallel lines (1 line through
`(0, 0)` when `x₀ = 0, y₀ = 0`), or is contained in an `ellipseFinset` of cardinality `≤ 22 A B`. -/
private lemma parallelogram_to_ellipse_or_lines {A B α x₀ y₀ : ℝ} (hA : 0 < A) (hB : 0 < B)
    {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, |(p.1 : ℝ) - x₀| ≤ A ∧ |(p.2 : ℝ) - y₀ - α * ((p.1 : ℝ) - x₀)| ≤ B) :
    (∃ e₁ : ℤ × ℤ, Int.gcd e₁.1 e₁.2 = 1 ∧
      ∃ k₁ k₂ : ℤ, (x₀ = 0 ∧ y₀ = 0 → k₁ = 0 ∧ k₂ = 0) ∧
      ∃ e₂ : ℤ × ℤ, e₁.1 * e₂.2 - e₁.2 * e₂.1 = 1 ∧
      ∀ p ∈ S, (∃ m : ℤ, p = (k₁ * e₂.1 + m * e₁.1, k₁ * e₂.2 + m * e₁.2)) ∨
        (∃ m : ℤ, p = (k₂ * e₂.1 + m * e₁.1, k₂ * e₂.2 + m * e₁.2))) ∨
    (∃ (a b c : ℝ), 0 < a ∧ 0 < a * c - b ^ 2 ∧
      S ⊆ ellipseFinset a b c x₀ y₀ ∧
      ((ellipseFinset a b c x₀ y₀).card : ℝ) ≤ 22 * A * B) := by
  classical
  let a : ℝ := 1 / (2 * A ^ 2) + α ^ 2 / (2 * B ^ 2)
  let b : ℝ := -α / (2 * B ^ 2)
  let c : ℝ := 1 / (2 * B ^ 2)
  have ha : 0 < a := by positivity
  have hΔ_eq : a * c - b ^ 2 = 1 / (4 * A ^ 2 * B ^ 2) := by
    dsimp only [a, b, c]; field_simp [hA.ne', hB.ne']; ring
  have hΔ : 0 < a * c - b ^ 2 := by rw [hΔ_eq]; positivity
  have hS_sub : S ⊆ ellipseFinset a b c x₀ y₀ := by
    intro p hp
    rw [mem_ellipseFinset ha hΔ]
    dsimp only [InEllipse]
    have hid : a * ((p.1 : ℝ) - x₀) ^ 2 + 2 * b * ((p.1 : ℝ) - x₀) * ((p.2 : ℝ) - y₀) +
        c * ((p.2 : ℝ) - y₀) ^ 2 =
        (((p.1 : ℝ) - x₀) / A) ^ 2 / 2 + (((p.2 : ℝ) - y₀ - α * ((p.1 : ℝ) - x₀)) / B) ^ 2 / 2 := by
      dsimp only [a, b, c]; field_simp [hA.ne', hB.ne']; ring
    rw [hid]
    obtain ⟨h1, h2⟩ := hS p hp
    have h1' : (((p.1 : ℝ) - x₀) / A) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at this
    have h2' : (((p.2 : ℝ) - y₀ - α * ((p.1 : ℝ) - x₀)) / B) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      have := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rwa [sq_abs] at this
    linarith
  obtain ⟨e₁, e₂, hdet, hq1_pos, h12, hB12, hlag⟩ := gauss_reduce_quad a b c ha hΔ
  have hgb := ellipse_gauss_bounds ha hΔ (cx := x₀) (cy := y₀) hdet hq1_pos h12 hB12 hlag
  dsimp only at hgb
  obtain ⟨hM2_le, hM2_pos, hM12_ub, hcoord_ub, _⟩ := hgb
  set Δ : ℝ := a * c - b ^ 2
  set q1 : ℝ := a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2
  set q2 : ℝ := a * (e₂.1 : ℝ) ^ 2 + 2 * b * (e₂.1 : ℝ) * (e₂.2 : ℝ) + c * (e₂.2 : ℝ) ^ 2
  set M₁ : ℝ := Real.sqrt (q2 / Δ)
  set M₂ : ℝ := Real.sqrt (q1 / Δ)
  set c₁ : ℝ := (e₂.2 : ℝ) * x₀ - (e₂.1 : ℝ) * y₀
  set c₂ : ℝ := -(e₁.2 : ℝ) * x₀ + (e₁.1 : ℝ) * y₀
  have hge1 : Int.gcd e₁.1 e₁.2 = 1 := by
    have hdvd : (Int.gcd e₁.1 e₁.2 : ℤ) ∣ 1 := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left e₁.1 e₁.2) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right e₁.1 e₁.2) _)
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)
  by_cases hM2_lt : M₂ < 1
  · left
    let k₁ : ℤ := ⌊c₂⌋
    let k₂ : ℤ := ⌈c₂⌉
    refine ⟨e₁, hge1, k₁, k₂, ?_, e₂, hdet, ?_⟩
    · rintro ⟨rfl, rfl⟩
      have hc20 : c₂ = 0 := by dsimp only [c₂]; ring
      dsimp only [k₁, k₂]; rw [hc20]; simp
    · intro p hp
      have hpE : InEllipse a b c x₀ y₀ p := (mem_ellipseFinset ha hΔ p).mp (hS_sub hp)
      have hb2 := (hcoord_ub p hpE).2
      set m₁ : ℤ := e₂.2 * p.1 - e₂.1 * p.2
      set m₂ : ℤ := -e₁.2 * p.1 + e₁.1 * p.2
      have hrecon : p = (m₂ * e₂.1 + m₁ * e₁.1, m₂ * e₂.2 + m₁ * e₁.2) := by
        dsimp only [m₁, m₂]
        apply Prod.ext
        · calc p.1 = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * p.1 := by rw [hdet, one_mul]
            _ = (-e₁.2 * p.1 + e₁.1 * p.2) * e₂.1 + (e₂.2 * p.1 - e₂.1 * p.2) * e₁.1 := by ring
        · calc p.2 = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * p.2 := by rw [hdet, one_mul]
            _ = (-e₁.2 * p.1 + e₁.1 * p.2) * e₂.2 + (e₂.2 * p.1 - e₂.1 * p.2) * e₁.2 := by ring
      have habs : |(m₂ : ℝ) - c₂| < 1 := lt_of_le_of_lt hb2 hM2_lt
      have h1 : c₂ - 1 < (m₂ : ℝ) := by linarith [(abs_lt.mp habs).1]
      have h2 : (m₂ : ℝ) < c₂ + 1 := by linarith [(abs_lt.mp habs).2]
      have hm2_cases : m₂ = k₁ ∨ m₂ = k₂ := by
        have hfl : (k₁ : ℝ) ≤ c₂ := Int.floor_le c₂
        have hfl' : c₂ - 1 < (k₁ : ℝ) := by linarith [Int.lt_floor_add_one c₂]
        have hce : c₂ ≤ (k₂ : ℝ) := Int.le_ceil c₂
        have hce' : (k₂ : ℝ) < c₂ + 1 := Int.ceil_lt_add_one c₂
        have hlt1 : k₁ - 1 < m₂ := by
          have : ((k₁ - 1 : ℤ) : ℝ) < (m₂ : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hlt2 : m₂ < k₂ + 1 := by
          have : (m₂ : ℝ) < ((k₂ + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hkdiff : k₂ ≤ k₁ + 1 := by
          have : (k₂ : ℝ) < ((k₁ + 2 : ℤ) : ℝ) := by push_cast; linarith
          have : k₂ < k₁ + 2 := by exact_mod_cast this
          omega
        omega
      rcases hm2_cases with hm2_eq | hm2_eq
      · rw [hm2_eq] at hrecon; exact Or.inl ⟨m₁, hrecon⟩
      · rw [hm2_eq] at hrecon; exact Or.inr ⟨m₁, hrecon⟩
  · right
    push Not at hM2_lt
    refine ⟨a, b, c, ha, hΔ, hS_sub, ?_⟩
    set E := ellipseFinset a b c x₀ y₀
    let I₁ : Finset ℤ := Finset.Icc ⌈c₁ - M₁⌉ ⌊c₁ + M₁⌋
    let I₂ : Finset ℤ := Finset.Icc ⌈c₂ - M₂⌉ ⌊c₂ + M₂⌋
    let fwd : ℤ × ℤ → ℤ × ℤ := fun p => (e₂.2 * p.1 - e₂.1 * p.2, -e₁.2 * p.1 + e₁.1 * p.2)
    have hfwd_inj : Function.Injective fwd := by
      intro p₁ p₂ heq
      have h1 : e₂.2 * (p₁.1 - p₂.1) - e₂.1 * (p₁.2 - p₂.2) = 0 := by
        have := congrArg Prod.fst heq; dsimp only [fwd] at this; linarith
      have h2 : -e₁.2 * (p₁.1 - p₂.1) + e₁.1 * (p₁.2 - p₂.2) = 0 := by
        have := congrArg Prod.snd heq; dsimp only [fwd] at this; linarith
      have hx : p₁.1 - p₂.1 = 0 := by
        calc p₁.1 - p₂.1 = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * (p₁.1 - p₂.1) := by rw [hdet, one_mul]
          _ = e₁.1 * (e₂.2 * (p₁.1 - p₂.1) - e₂.1 * (p₁.2 - p₂.2)) + e₂.1 * (-e₁.2 * (p₁.1 - p₂.1) + e₁.1 * (p₁.2 - p₂.2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hy : p₁.2 - p₂.2 = 0 := by
        calc p₁.2 - p₂.2 = (e₁.1 * e₂.2 - e₁.2 * e₂.1) * (p₁.2 - p₂.2) := by rw [hdet, one_mul]
          _ = e₁.2 * (e₂.2 * (p₁.1 - p₂.1) - e₂.1 * (p₁.2 - p₂.2)) + e₂.2 * (-e₁.2 * (p₁.1 - p₂.1) + e₁.1 * (p₁.2 - p₂.2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      exact Prod.ext (by omega) (by omega)
    have himg_sub : E.image fwd ⊆ I₁ ×ˢ I₂ := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      have hb := hcoord_ub p ((mem_ellipseFinset ha hΔ p).mp hp)
      have h1 := abs_le.mp hb.1
      have h2 := abs_le.mp hb.2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [h1.1]), Int.le_floor.mpr (by linarith only [h1.2])⟩,
        Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith only [h2.1]), Int.le_floor.mpr (by linarith only [h2.2])⟩⟩
    have hcard_le : E.card ≤ I₁.card * I₂.card := by
      have h1 := Finset.card_le_card himg_sub
      rwa [Finset.card_image_of_injective _ hfwd_inj, Finset.card_product] at h1
    have hI1_ub : (I₁.card : ℝ) ≤ 3 * M₁ := by
      have h1 := int_card_abs_sub_le_ub c₁ M₁ (by linarith only [hM2_pos, hM2_le]); linarith only [h1, hM2_lt, hM2_le]
    have hI2_ub : (I₂.card : ℝ) ≤ 3 * M₂ := by
      have h1 := int_card_abs_sub_le_ub c₂ M₂ hM2_pos.le; linarith only [h1, hM2_lt]
    have hsqrtΔ : Real.sqrt Δ = 1 / (2 * A * B) := by
      have h1 : Δ = (1 / (2 * A * B)) ^ 2 := by rw [hΔ_eq, div_pow, one_pow]; congr 1; ring
      rw [h1, Real.sqrt_sq (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hA.le) hB.le))]
    have hM12_AB : M₁ * M₂ ≤ (4 / Real.sqrt 3) * (A * B) := by
      rw [hsqrtΔ] at hM12_ub
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have heq : (2 / Real.sqrt 3) / (1 / (2 * A * B)) = (4 / Real.sqrt 3) * (A * B) := by
        field_simp [hsq3, hA.ne', hB.ne']; ring
      linarith only [hM12_ub, heq]
    have hsqrt3_gt : (1.7 : ℝ) ≤ Real.sqrt 3 := by
      have hsq : (1.7 : ℝ) ^ 2 ≤ 3 := by norm_num
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)] at h1
    have h4div : 4 / Real.sqrt 3 ≤ 22 / 9 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      linarith only [hsqrt3_gt]
    have hcardR : (E.card : ℝ) ≤ (I₁.card : ℝ) * (I₂.card : ℝ) := by exact_mod_cast hcard_le
    have hmul : (I₁.card : ℝ) * (I₂.card : ℝ) ≤ 9 * (M₁ * M₂) := by
      have hm := mul_le_mul hI1_ub hI2_ub (Nat.cast_nonneg _) (by linarith only [hM2_pos, hM2_le])
      linarith only [hm]
    have h9 : 9 * (M₁ * M₂) ≤ 22 * A * B := by
      have h1 : 9 * (M₁ * M₂) ≤ 9 * ((4 / Real.sqrt 3) * (A * B)) :=
        mul_le_mul_of_nonneg_left hM12_AB (by norm_num)
      have h2 : 9 * ((4 / Real.sqrt 3) * (A * B)) ≤ 9 * ((22 / 9) * (A * B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4div (mul_nonneg hA.le hB.le)) (by norm_num)
      linarith only [h1, h2]
    linarith only [hcardR, hmul, h9]
/-- Any axis-aligned box `[0, N₁) × [0, N₂)` (`1 ≤ N₁, 1 ≤ N₂`) is contained in an `ellipseFinset`
of cardinality at most `25 * N₁ * N₂`. -/
private lemma box_to_ellipse {N₁ N₂ : ℕ} (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) :
    ∃ (a b c cx cy : ℝ), 0 < a ∧ 0 < a * c - b ^ 2 ∧
      (∀ p : ℤ × ℤ, 0 ≤ p.1 → p.1 < (N₁ : ℤ) → 0 ≤ p.2 → p.2 < (N₂ : ℤ) →
        p ∈ ellipseFinset a b c cx cy) ∧
      (ellipseFinset a b c cx cy).card ≤ 25 * N₁ * N₂ := by
  classical
  have hN1 : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hN2 : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (by omega : 0 < N₂)
  let a : ℝ := 1 / (2 * (N₁ : ℝ) ^ 2)
  let c : ℝ := 1 / (2 * (N₂ : ℝ) ^ 2)
  have ha : 0 < a := by positivity
  have hΔ : 0 < a * c - 0 ^ 2 := by
    have : a * c - 0 ^ 2 = a * c := by ring
    rw [this]; positivity
  refine ⟨a, 0, c, 0, 0, ha, hΔ, ?_, ?_⟩
  · intro p hp1 hp1' hp2 hp2'
    rw [mem_ellipseFinset ha hΔ]
    dsimp only [InEllipse, a, c]
    have hx : (p.1 : ℝ) ^ 2 ≤ (N₁ : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
      have hle : (p.1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hp1'.le
      nlinarith only [h0, hle]
    have hy : (p.2 : ℝ) ^ 2 ≤ (N₂ : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
      have hle : (p.2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hp2'.le
      nlinarith only [h0, hle]
    have h1' : 1 / (2 * (N₁ : ℝ) ^ 2) * (p.1 : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    have h2' : 1 / (2 * (N₂ : ℝ) ^ 2) * (p.2 : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    simp only [sub_zero]; linarith
  · set E := ellipseFinset a 0 c 0 0
    have hsub : E ⊆ (Finset.Icc (-(2 * (N₁ : ℤ))) (2 * (N₁ : ℤ))) ×ˢ
        (Finset.Icc (-(2 * (N₂ : ℤ))) (2 * (N₂ : ℤ))) := by
      intro p hp
      have hIn := (mem_ellipseFinset ha hΔ p).mp hp
      dsimp only [InEllipse, a, c] at hIn
      simp only [sub_zero] at hIn
      have hx2 : (p.1 : ℝ) ^ 2 ≤ 2 * (N₁ : ℝ) ^ 2 := by
        have h1' : 1 / (2 * (N₁ : ℝ) ^ 2) * (p.1 : ℝ) ^ 2 ≤ 1 := by
          have : 0 ≤ 1 / (2 * (N₂ : ℝ) ^ 2) * (p.2 : ℝ) ^ 2 := by positivity
          linarith
        rw [one_div_mul_eq_div, div_le_one (by positivity)] at h1'
        exact h1'
      have hy2 : (p.2 : ℝ) ^ 2 ≤ 2 * (N₂ : ℝ) ^ 2 := by
        have h2' : 1 / (2 * (N₂ : ℝ) ^ 2) * (p.2 : ℝ) ^ 2 ≤ 1 := by
          have : 0 ≤ 1 / (2 * (N₁ : ℝ) ^ 2) * (p.1 : ℝ) ^ 2 := by positivity
          linarith
        rw [one_div_mul_eq_div, div_le_one (by positivity)] at h2'
        exact h2'
      have hx : |(p.1 : ℝ)| ≤ 2 * (N₁ : ℝ) := by nlinarith only [hx2, sq_abs (p.1 : ℝ), abs_nonneg (p.1 : ℝ), hN1]
      have hy : |(p.2 : ℝ)| ≤ 2 * (N₂ : ℝ) := by nlinarith only [hy2, sq_abs (p.2 : ℝ), abs_nonneg (p.2 : ℝ), hN2]
      have hxb := abs_le.mp hx
      have hyb := abs_le.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hxb.1, by exact_mod_cast hxb.2⟩,
        Finset.mem_Icc.mpr ⟨by exact_mod_cast hyb.1, by exact_mod_cast hyb.2⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product] at hcard
    have hc1 : (Finset.Icc (-(2 * (N₁ : ℤ))) (2 * (N₁ : ℤ))).card = 4 * N₁ + 1 := by
      have := int_card_Icc (-(2 * (N₁ : ℤ))) (2 * (N₁ : ℤ)) (by omega); omega
    have hc2 : (Finset.Icc (-(2 * (N₂ : ℤ))) (2 * (N₂ : ℤ))).card = 4 * N₂ + 1 := by
      have := int_card_Icc (-(2 * (N₂ : ℤ))) (2 * (N₂ : ℤ)) (by omega); omega
    rw [hc1, hc2] at hcard
    nlinarith only [hcard, h1, h2]

/-! #### 3D Hermite lattice reduction and 3D→2D pigeonhole -/
private def det3 (u v w : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
    u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
    u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)
private def cross3 (u v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)
private def dot3 (u v : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
private lemma bezout_3d (a b c : ℤ) (hg : Int.gcd a (Int.gcd b c) = 1) :
    ∃ u₂ u₃ : ℤ × ℤ × ℤ, det3 (a, b, c) u₂ u₃ = 1 := by
  set g : ℕ := Int.gcd b c
  by_cases hg0 : g = 0
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp hg0
    have ha1 : a.natAbs = 1 := by simpa [g, hg0] using hg
    have ha_sq : a * a = 1 := by
      have : a = 1 ∨ a = -1 := Int.natAbs_eq_iff.mp ha1
      rcases this with rfl | rfl <;> norm_num
    refine ⟨(0, 1, 0), (0, 0, a), ?_⟩
    dsimp only [det3]; linarith
  · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
    let b' : ℤ := b / (g : ℤ)
    let c' : ℤ := c / (g : ℤ)
    have hb_eq : (g : ℤ) * b' = b := Int.mul_ediv_cancel' (Int.gcd_dvd_left b c)
    have hc_eq : (g : ℤ) * c' = c := Int.mul_ediv_cancel' (Int.gcd_dvd_right b c)
    have hbc' : Int.gcd b' c' = 1 := by
      have h1 : g * Int.gcd b' c' = Int.gcd ((g : ℤ) * b') ((g : ℤ) * c') := by
        rw [Int.gcd_mul_left, Int.natAbs_natCast]
      rw [hb_eq, hc_eq] at h1
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by rw [h1, mul_one])
    let p : ℤ := Int.gcdA b' c'
    let q : ℤ := Int.gcdB b' c'
    have hpq : b' * p + c' * q = 1 := by
      have h := Int.gcd_eq_gcd_ab b' c'; rw [hbc'] at h; norm_num at h; linarith
    let r : ℤ := Int.gcdA a (g : ℤ)
    let s : ℤ := Int.gcdB a (g : ℤ)
    have hrs : a * r + (g : ℤ) * s = 1 := by
      have h := Int.gcd_eq_gcd_ab a (g : ℤ)
      have hgag : Int.gcd a (g : ℤ) = 1 := by
        simpa [Int.gcd, g] using hg
      rw [hgag] at h; norm_num at h; linarith
    refine ⟨(0, q, -p), (-s, r * b', r * c'), ?_⟩
    dsimp only [det3]; rw [← hb_eq, ← hc_eq]
    calc a * (q * (r * c') - -p * (r * b')) -
          (g : ℤ) * b' * (0 * (r * c') - -p * -s) +
          (g : ℤ) * c' * (0 * (r * b') - q * -s)
        = (a * r + (g : ℤ) * s) * (b' * p + c' * q) := by ring
      _ = 1 := by rw [hrs, hpq, mul_one]
private lemma gram_det_3d (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℝ)
    (h1 : x1 * x1 + y1 * y1 + z1 * z1 ≠ 0) :
    let d11 := x1 * x1 + y1 * y1 + z1 * z1
    let d22 := x2 * x2 + y2 * y2 + z2 * z2
    let d33 := x3 * x3 + y3 * y3 + z3 * z3
    let d12 := x2 * x1 + y2 * y1 + z2 * z1
    let d13 := x3 * x1 + y3 * y1 + z3 * z1
    let d23 := x2 * x3 + y2 * y3 + z2 * z3
    d11 * ((d22 - d12 ^ 2 / d11) * (d33 - d13 ^ 2 / d11) - (d23 - d12 * d13 / d11) ^ 2) =
      (x1 * (y2 * z3 - z2 * y3) - y1 * (x2 * z3 - z2 * x3) + z1 * (x2 * y3 - y2 * x3)) ^ 2 := by
  intro d11 d22 d33 d12 d13 d23
  have hd11 : d11 ≠ 0 := h1
  have hclr : d11 * ((d22 - d12 ^ 2 / d11) * (d33 - d13 ^ 2 / d11) - (d23 - d12 * d13 / d11) ^ 2) =
      ((d11 * d22 - d12 ^ 2) * (d11 * d33 - d13 ^ 2) - (d11 * d23 - d12 * d13) ^ 2) / d11 := by
    field_simp [hd11]
  rw [hclr, div_eq_iff hd11]
  let u1 := y1 * z2 - z1 * y2
  let u2 := z1 * x2 - x1 * z2
  let u3 := x1 * y2 - y1 * x2
  let v1 := y1 * z3 - z1 * y3
  let v2 := z1 * x3 - x1 * z3
  let v3 := x1 * y3 - y1 * x3
  have h12 : d11 * d22 - d12 ^ 2 = u1 ^ 2 + u2 ^ 2 + u3 ^ 2 := by dsimp only [d11, d22, d12, u1, u2, u3]; ring
  have h13 : d11 * d33 - d13 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2 := by dsimp only [d11, d33, d13, v1, v2, v3]; ring
  have h23 : d11 * d23 - d12 * d13 = u1 * v1 + u2 * v2 + u3 * v3 := by dsimp only [d11, d23, d12, d13, u1, u2, u3, v1, v2, v3]; ring
  let det := x1 * (y2 * z3 - z2 * y3) - y1 * (x2 * z3 - z2 * x3) + z1 * (x2 * y3 - y2 * x3)
  have hc1 : u2 * v3 - u3 * v2 = det * x1 := by dsimp only [u2, u3, v2, v3, det]; ring
  have hc2 : u3 * v1 - u1 * v3 = det * y1 := by dsimp only [u1, u3, v1, v3, det]; ring
  have hc3 : u1 * v2 - u2 * v1 = det * z1 := by dsimp only [u1, u2, v1, v2, det]; ring
  have hlag : (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) - (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 =
      (u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 := by ring
  rw [h12, h13, h23, hlag, hc1, hc2, hc3]
  change (det * x1) ^ 2 + (det * y1) ^ 2 + (det * z1) ^ 2 = det ^ 2 * (x1 * x1 + y1 * y1 + z1 * z1)
  ring
private lemma gs_proj_bilinear (q11 q22 q33 b12 b13 b23 e1 e2 f1 f2 k1 k2 : ℝ) (hq11 : q11 ≠ 0) :
    (e1 * (f1 * q22 + f2 * b23 - k2 * b12) + e2 * (f1 * b23 + f2 * q33 - k2 * b13) -
        k1 * (f1 * b12 + f2 * b13 - k2 * q11)) -
      (e1 * b12 + e2 * b13 - k1 * q11) * (f1 * b12 + f2 * b13 - k2 * q11) / q11 =
    (q22 - b12 ^ 2 / q11) * e1 * f1 +
      (b23 - b12 * b13 / q11) * (e1 * f2 + e2 * f1) +
      (q33 - b13 ^ 2 / q11) * e2 * f2 := by
  field_simp [hq11]; ring
private lemma gs_orth_expand (q11 q22 q33 b12 b13 b23 m1 m2 m3 : ℝ)
    (hq11 : q11 ≠ 0) (hd2 : q22 - b12 ^ 2 / q11 ≠ 0) :
    let d2 := q22 - b12 ^ 2 / q11
    let b23p := b23 - b12 * b13 / q11
    let q33p := q33 - b13 ^ 2 / q11
    let d3 := q33p - b23p ^ 2 / d2
    m1 ^ 2 * q11 + m2 ^ 2 * q22 + m3 ^ 2 * q33 +
        2 * m1 * m2 * b12 + 2 * m1 * m3 * b13 + 2 * m2 * m3 * b23 =
      (m1 + (b12 / q11) * m2 + (b13 / q11) * m3) ^ 2 * q11 +
        (m2 + (b23p / d2) * m3) ^ 2 * d2 + m3 ^ 2 * d3 := by
  intro d2 b23p q33p d3
  have hden : q11 * q22 - b12 ^ 2 ≠ 0 := by
    intro h; apply hd2; rw [sub_eq_zero, eq_div_iff hq11]; linarith
  dsimp only [d3, q33p, b23p, d2]
  field_simp [hq11, hden]; ring
private lemma cs_3d (x1 y1 z1 x2 y2 z2 : ℝ) :
    (x1 * x2 + y1 * y2 + z1 * z2) ^ 2 ≤
      (x1 * x1 + y1 * y1 + z1 * z1) * (x2 * x2 + y2 * y2 + z2 * z2) := by
  nlinarith [sq_nonneg (x1 * y2 - y1 * x2), sq_nonneg (x1 * z2 - z1 * x2), sq_nonneg (y1 * z2 - z1 * y2)]
private lemma hermite_3d_from_gs {L₁ L₂ R : ℝ} (hL1 : 0 < L₁) (hL2 : 0 < L₂) (hR : 0 < R)
    {S : Finset (ℤ × ℤ × ℤ)} {v₁ w₂ w₃ : ℤ × ℤ × ℤ} (hdet_w : det3 v₁ w₂ w₃ = 1)
    {D₁ D₂ D₃ μ₂₁ μ₃₁ μ₃₂ : ℝ}
    (hQ1_pos : 0 < D₁) (hD2_pos : 0 < D₂) (hD3_pos : 0 < D₃)
    (hD123 : D₁ * D₂ * D₃ = 1 / (L₁ * L₂ * R) ^ 2)
    (hD1_le_D2 : (3 / 4 : ℝ) * D₁ ≤ D₂) (hD2_le_D3 : (3 / 4 : ℝ) * D₂ ≤ D₃)
    (hμ21_le : |μ₂₁| ≤ 1 / 2) (hμ31_le : |μ₃₁| ≤ 1 / 2) (hμ32_le : |μ₃₂| ≤ 1 / 2)
    (φ : ℤ × ℤ × ℤ →+ ℤ × ℤ × ℤ) (hφ_inj : Function.Injective φ)
    (hφ_c3 : ∀ p, (φ p).2.2 = dot3 p (cross3 v₁ w₂))
    (hS_orth : ∀ p ∈ S,
      let m := φ p
      ((m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ)) ^ 2 * D₁ +
        ((m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ)) ^ 2 * D₂ + (m.2.2 : ℝ) ^ 2 * D₃ ≤ 3) :
    (∃ c : ℤ × ℤ × ℤ, Int.gcd c.1 (Int.gcd c.2.1 c.2.2) = 1 ∧ c ≠ (0, 0, 0) ∧
      ∀ p ∈ S, dot3 c p = 0) ∨
    (∃ (N₁ N₂ N₃ : ℕ) (φ' : ℤ × ℤ × ℤ →+ ℤ × ℤ × ℤ) (t : ℤ × ℤ × ℤ),
      Function.Injective φ' ∧ 1 ≤ N₁ ∧ 1 ≤ N₂ ∧ 1 ≤ N₃ ∧
      (N₃ : ℝ) ≤ 6 * (L₁ * L₂ * R) ^ ((1 : ℝ) / 3) ∧
      (N₁ : ℝ) * (N₂ : ℝ) * (N₃ : ℝ) ≤ 1000 * L₁ * L₂ * R ∧
      ∀ p ∈ S, 0 ≤ (φ' p + t).1 ∧ (φ' p + t).1 < (N₁ : ℤ) ∧
        0 ≤ (φ' p + t).2.1 ∧ (φ' p + t).2.1 < (N₂ : ℤ) ∧
        0 ≤ (φ' p + t).2.2 ∧ (φ' p + t).2.2 < (N₃ : ℤ)) := by
  let c₃v : ℤ × ℤ × ℤ := cross3 v₁ w₂
  let M₃ : ℝ := Real.sqrt (3 / D₃)
  let M₂ : ℝ := 2 * Real.sqrt (3 / D₂)
  let M₁ : ℝ := 3 * Real.sqrt (3 / D₁)
  have hM3_pos : 0 < M₃ := Real.sqrt_pos.mpr (div_pos (by norm_num) hD3_pos)
  have hS_coords : ∀ p ∈ S, |((φ p).1 : ℝ)| ≤ M₁ ∧ |((φ p).2.1 : ℝ)| ≤ M₂ ∧ |((φ p).2.2 : ℝ)| ≤ M₃ := by
    intro p hp
    have horth := hS_orth p hp
    dsimp only at horth
    set m := φ p
    have hm3_sq : (m.2.2 : ℝ) ^ 2 ≤ 3 / D₃ := by
      have h1 : (m.2.2 : ℝ) ^ 2 * D₃ ≤ 3 := by
        have ha1 : 0 ≤ ((m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ)) ^ 2 * D₁ := mul_nonneg (sq_nonneg _) hQ1_pos.le
        have ha2 : 0 ≤ ((m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ)) ^ 2 * D₂ := mul_nonneg (sq_nonneg _) hD2_pos.le
        linarith only [horth, ha1, ha2]
      rw [le_div_iff₀ hD3_pos]; exact h1
    have hm3 : |(m.2.2 : ℝ)| ≤ M₃ := by
      have hsq : M₃ ^ 2 = 3 / D₃ := Real.sq_sqrt (div_nonneg (by norm_num) hD3_pos.le)
      exact abs_le_of_sq_le (hsq.symm ▸ hm3_sq) hM3_pos.le
    have hm2_comb : |(m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ)| ≤ Real.sqrt (3 / D₂) := by
      have h1 : ((m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ)) ^ 2 * D₂ ≤ 3 := by
        have ha1 : 0 ≤ ((m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ)) ^ 2 * D₁ := mul_nonneg (sq_nonneg _) hQ1_pos.le
        have ha3 : 0 ≤ (m.2.2 : ℝ) ^ 2 * D₃ := mul_nonneg (sq_nonneg _) hD3_pos.le
        linarith only [horth, ha1, ha3]
      have hsq : ((m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ)) ^ 2 ≤ 3 / D₂ := by rw [le_div_iff₀ hD2_pos]; exact h1
      have hsq' : (Real.sqrt (3 / D₂)) ^ 2 = 3 / D₂ := Real.sq_sqrt (div_nonneg (by norm_num) hD2_pos.le)
      exact abs_le_of_sq_le (hsq'.symm ▸ hsq) (Real.sqrt_nonneg _)
    have hD3_cmp : Real.sqrt (3 / D₃) ≤ 2 * Real.sqrt (3 / D₂) := by
      have h1 : 3 / D₃ ≤ 4 * (3 / D₂) := by
        rw [div_le_iff₀ hD3_pos]
        have : 4 * (3 / D₂) * D₃ = 12 * (D₃ / D₂) := by ring
        have hrat : (3 / 4 : ℝ) ≤ D₃ / D₂ := by rw [le_div_iff₀ hD2_pos]; linarith only [hD2_le_D3]
        linarith only [this, hrat]
      calc Real.sqrt (3 / D₃) ≤ Real.sqrt (4 * (3 / D₂)) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (3 / D₂) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hm2 : |(m.2.1 : ℝ)| ≤ M₂ := by
      have htri : |(m.2.1 : ℝ)| ≤ |(m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ)| + |μ₃₂| * |(m.2.2 : ℝ)| := by
        have := abs_add_le ((m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ)) (-μ₃₂ * (m.2.2 : ℝ))
        have heq : (m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ) + -μ₃₂ * (m.2.2 : ℝ) = (m.2.1 : ℝ) := by ring
        rw [heq, abs_mul, abs_neg] at this; exact this
      have hprod : |μ₃₂| * |(m.2.2 : ℝ)| ≤ (1 / 2) * M₃ := mul_le_mul hμ32_le hm3 (abs_nonneg _) (by norm_num)
      dsimp only [M₂, M₃] at hprod ⊢; linarith only [htri, hm2_comb, hprod, hD3_cmp]
    have hm1_comb : |(m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ)| ≤ Real.sqrt (3 / D₁) := by
      have h1 : ((m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ)) ^ 2 * D₁ ≤ 3 := by
        have ha2 : 0 ≤ ((m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ)) ^ 2 * D₂ := mul_nonneg (sq_nonneg _) hD2_pos.le
        have ha3 : 0 ≤ (m.2.2 : ℝ) ^ 2 * D₃ := mul_nonneg (sq_nonneg _) hD3_pos.le
        linarith only [horth, ha2, ha3]
      have hsq : ((m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ)) ^ 2 ≤ 3 / D₁ := by rw [le_div_iff₀ hQ1_pos]; exact h1
      have hsq' : (Real.sqrt (3 / D₁)) ^ 2 = 3 / D₁ := Real.sq_sqrt (div_nonneg (by norm_num) hQ1_pos.le)
      exact abs_le_of_sq_le (hsq'.symm ▸ hsq) (Real.sqrt_nonneg _)
    have hD2_cmp : Real.sqrt (3 / D₂) ≤ (4 / 3 : ℝ) * Real.sqrt (3 / D₁) := by
      have h1 : 3 / D₂ ≤ (16 / 9 : ℝ) * (3 / D₁) := by
        rw [div_le_iff₀ hD2_pos]
        have : (16 / 9 : ℝ) * (3 / D₁) * D₂ = (16 / 3 : ℝ) * (D₂ / D₁) := by ring
        have hrat : (3 / 4 : ℝ) ≤ D₂ / D₁ := by rw [le_div_iff₀ hQ1_pos]; linarith only [hD1_le_D2]
        linarith only [this, hrat]
      calc Real.sqrt (3 / D₂) ≤ Real.sqrt ((16 / 9 : ℝ) * (3 / D₁)) := Real.sqrt_le_sqrt h1
        _ = (4 / 3 : ℝ) * Real.sqrt (3 / D₁) := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt (16 / 9 : ℝ) = 4 / 3 by rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hD3_cmp1 : Real.sqrt (3 / D₃) ≤ (4 / 3 : ℝ) * Real.sqrt (3 / D₁) := by
      have h1 : 3 / D₃ ≤ (16 / 9 : ℝ) * (3 / D₁) := by
        rw [div_le_iff₀ hD3_pos]
        have : (16 / 9 : ℝ) * (3 / D₁) * D₃ = (16 / 3 : ℝ) * (D₃ / D₁) := by ring
        have hrat : (9 / 16 : ℝ) ≤ D₃ / D₁ := by rw [le_div_iff₀ hQ1_pos]; linarith only [hD1_le_D2, hD2_le_D3]
        linarith only [this, hrat]
      calc Real.sqrt (3 / D₃) ≤ Real.sqrt ((16 / 9 : ℝ) * (3 / D₁)) := Real.sqrt_le_sqrt h1
        _ = (4 / 3 : ℝ) * Real.sqrt (3 / D₁) := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt (16 / 9 : ℝ) = 4 / 3 by rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hm1 : |(m.1 : ℝ)| ≤ M₁ := by
      have htri : |(m.1 : ℝ)| ≤ |(m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ)| +
          |μ₂₁| * |(m.2.1 : ℝ)| + |μ₃₁| * |(m.2.2 : ℝ)| := by
        have h1 := abs_add_le ((m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ)) (-μ₂₁ * (m.2.1 : ℝ) - μ₃₁ * (m.2.2 : ℝ))
        have h2 := abs_add_le (-μ₂₁ * (m.2.1 : ℝ)) (-μ₃₁ * (m.2.2 : ℝ))
        have heq : (m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ) + (-μ₂₁ * (m.2.1 : ℝ) - μ₃₁ * (m.2.2 : ℝ)) = (m.1 : ℝ) := by ring
        have heq2 : -μ₂₁ * (m.2.1 : ℝ) + -μ₃₁ * (m.2.2 : ℝ) = -μ₂₁ * (m.2.1 : ℝ) - μ₃₁ * (m.2.2 : ℝ) := by ring
        rw [heq] at h1; rw [heq2, abs_mul, abs_mul, abs_neg, abs_neg] at h2; linarith only [h1, h2]
      have hp1 : |μ₂₁| * |(m.2.1 : ℝ)| ≤ (1 / 2) * M₂ := mul_le_mul hμ21_le hm2 (abs_nonneg _) (by norm_num)
      have hp2 : |μ₃₁| * |(m.2.2 : ℝ)| ≤ (1 / 2) * M₃ := mul_le_mul hμ31_le hm3 (abs_nonneg _) (by norm_num)
      dsimp only [M₁, M₂, M₃] at hp1 hp2 ⊢; linarith only [htri, hm1_comb, hp1, hp2, hD2_cmp, hD3_cmp1]
    exact ⟨hm1, hm2, hm3⟩
  by_cases hM3_lt : M₃ < 1
  · left
    refine ⟨c₃v, ?_, ?_, ?_⟩
    · have hdot1 : dot3 c₃v w₃ = 1 := by
        have : dot3 c₃v w₃ = det3 v₁ w₂ w₃ := by dsimp only [dot3, c₃v, cross3, det3]; ring
        rw [this, hdet_w]
      have hdvd : (Int.gcd c₃v.1 (Int.gcd c₃v.2.1 c₃v.2.2) : ℤ) ∣ 1 := by
        rw [← hdot1]; dsimp only [dot3]
        have d1 : (Int.gcd c₃v.1 (Int.gcd c₃v.2.1 c₃v.2.2) : ℤ) ∣ c₃v.1 := Int.gcd_dvd_left _ _
        have d23 : (Int.gcd c₃v.1 (Int.gcd c₃v.2.1 c₃v.2.2) : ℤ) ∣ (Int.gcd c₃v.2.1 c₃v.2.2 : ℤ) := Int.gcd_dvd_right _ _
        have d2 := dvd_trans d23 (Int.gcd_dvd_left _ _)
        have d3 := dvd_trans d23 (Int.gcd_dvd_right _ _)
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left d1 _) (dvd_mul_of_dvd_left d2 _)) (dvd_mul_of_dvd_left d3 _)
      exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)
    · intro h0
      have : dot3 c₃v w₃ = 1 := by
        have : dot3 c₃v w₃ = det3 v₁ w₂ w₃ := by dsimp only [dot3, c₃v, cross3, det3]; ring
        rw [this, hdet_w]
      rw [h0] at this; dsimp only [dot3] at this; norm_num at this
    · intro p hp
      have hm3 := (hS_coords p hp).2.2
      have hlt : |((φ p).2.2 : ℝ)| < 1 := lt_of_le_of_lt hm3 hM3_lt
      have hz0 : (φ p).2.2 = 0 := by
        have h1 := abs_lt.mp hlt
        have ha : (-1 : ℤ) < (φ p).2.2 := by exact_mod_cast h1.1
        have hb : (φ p).2.2 < (1 : ℤ) := by exact_mod_cast h1.2
        omega
      rw [hφ_c3 p] at hz0
      have hcomm : dot3 c₃v p = dot3 p c₃v := by dsimp only [dot3]; ring
      rw [hcomm]; exact hz0
  · right
    push Not at hM3_lt
    have hM3_le_M2 : M₃ ≤ M₂ := by
      have h1 : 3 / D₃ ≤ 4 * (3 / D₂) := by
        rw [div_le_iff₀ hD3_pos]
        have h12 : 4 * (3 / D₂) * D₃ = 12 * (D₃ / D₂) := by ring
        have h34 : (3 / 4 : ℝ) ≤ D₃ / D₂ := by rw [le_div_iff₀ hD2_pos]; linarith only [hD2_le_D3]
        linarith only [h12, h34]
      calc M₃ ≤ Real.sqrt (4 * (3 / D₂)) := Real.sqrt_le_sqrt h1
        _ = M₂ := by
          dsimp only [M₂]; rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hM2_le_M1 : M₂ ≤ M₁ := by
      have h1 : 3 / D₂ ≤ (9 / 4 : ℝ) * (3 / D₁) := by
        rw [div_le_iff₀ hD2_pos]
        have h27 : (9 / 4 : ℝ) * (3 / D₁) * D₂ = (27 / 4 : ℝ) * (D₂ / D₁) := by ring
        have h34 : (3 / 4 : ℝ) ≤ D₂ / D₁ := by rw [le_div_iff₀ hQ1_pos]; linarith only [hD1_le_D2]
        linarith only [h27, h34]
      have hsq : Real.sqrt (3 / D₂) ≤ (3 / 2 : ℝ) * Real.sqrt (3 / D₁) := by
        calc Real.sqrt (3 / D₂) ≤ Real.sqrt ((9 / 4 : ℝ) * (3 / D₁)) := Real.sqrt_le_sqrt h1
          _ = (3 / 2 : ℝ) * Real.sqrt (3 / D₁) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt (9 / 4 : ℝ) = 3 / 2 by rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      dsimp only [M₁, M₂]; linarith only [hsq]
    let k1 : ℕ := Nat.floor M₁
    let k2 : ℕ := Nat.floor M₂
    let k3 : ℕ := Nat.floor M₃
    let N₁ : ℕ := 2 * k1 + 1
    let N₂ : ℕ := 2 * k2 + 1
    let N₃ : ℕ := 2 * k3 + 1
    have hN1_ub : (N₁ : ℝ) ≤ 3 * M₁ := by
      have hk : (k1 : ℝ) ≤ M₁ := Nat.floor_le (by linarith only [hM3_lt, hM3_le_M2, hM2_le_M1]); dsimp only [N₁]; push_cast; linarith only [hk, hM3_lt, hM3_le_M2, hM2_le_M1]
    have hN2_ub : (N₂ : ℝ) ≤ 3 * M₂ := by
      have hk : (k2 : ℝ) ≤ M₂ := Nat.floor_le (by linarith only [hM3_lt, hM3_le_M2]); dsimp only [N₂]; push_cast; linarith only [hk, hM3_lt, hM3_le_M2]
    have hN3_ub : (N₃ : ℝ) ≤ 3 * M₃ := by
      have hk : (k3 : ℝ) ≤ M₃ := Nat.floor_le (by linarith only [hM3_lt]); dsimp only [N₃]; push_cast; linarith only [hk, hM3_lt]
    have hM3_cube : M₃ ≤ 2 * (L₁ * L₂ * R) ^ ((1 : ℝ) / 3) := by
      have hD3_3 : (27 / 64 : ℝ) / (L₁ * L₂ * R) ^ 2 ≤ D₃ ^ 3 := by
        have h1 : (9 / 16 : ℝ) * D₁ ≤ D₃ := by linarith only [hD1_le_D2, hD2_le_D3]
        have h2 : (27 / 64 : ℝ) * (D₁ * D₂ * D₃) ≤ D₃ ^ 3 := by
          have hm1 : (9 / 16 : ℝ) * D₁ * ((3 / 4 : ℝ) * D₂) ≤ D₃ * D₃ :=
            mul_le_mul h1 hD2_le_D3 (mul_nonneg (by norm_num) hD2_pos.le) hD3_pos.le
          have hm2 := mul_le_mul_of_nonneg_right hm1 hD3_pos.le
          linarith only [hm2]
        rw [hD123, mul_one_div] at h2; exact h2
      have hM3_6 : M₃ ^ 6 ≤ 64 * (L₁ * L₂ * R) ^ 2 := by
        have hM3_2 : M₃ ^ 2 = 3 / D₃ := Real.sq_sqrt (div_nonneg (by norm_num) hD3_pos.le)
        have hM3_6' : M₃ ^ 6 = 27 / D₃ ^ 3 := by
          calc M₃ ^ 6 = (M₃ ^ 2) ^ 3 := by ring
            _ = (3 / D₃) ^ 3 := by rw [hM3_2]
            _ = 27 / D₃ ^ 3 := by ring
        rw [hM3_6', div_le_iff₀ (pow_pos hD3_pos 3)]
        have hmul := mul_le_mul_of_nonneg_left hD3_3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (sq_nonneg (L₁ * L₂ * R)))
        have heq : 64 * (L₁ * L₂ * R) ^ 2 * ((27 / 64 : ℝ) / (L₁ * L₂ * R) ^ 2) = 27 := by
          field_simp [hL1.ne', hL2.ne', hR.ne']
        linarith only [hmul, heq]
      have hrhs_6 : (2 * (L₁ * L₂ * R) ^ ((1 : ℝ) / 3)) ^ 6 = 64 * (L₁ * L₂ * R) ^ 2 := by
        rw [mul_pow, show (2 : ℝ) ^ 6 = 64 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (mul_nonneg (mul_nonneg hL1.le hL2.le) hR.le : 0 ≤ L₁ * L₂ * R)]
        norm_num
      have hle6 : M₃ ^ 6 ≤ (2 * (L₁ * L₂ * R) ^ ((1 : ℝ) / 3)) ^ 6 := by rw [hrhs_6]; exact hM3_6
      have hnn : 0 ≤ 2 * (L₁ * L₂ * R) ^ ((1 : ℝ) / 3) := mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg (mul_nonneg hL1.le hL2.le) hR.le) _)
      by_contra hgt; push Not at hgt
      have hlt6 : (2 * (L₁ * L₂ * R) ^ ((1 : ℝ) / 3)) ^ 6 < M₃ ^ 6 := pow_lt_pow_left₀ hgt hnn (by norm_num)
      linarith only [hle6, hlt6]
    have hMprod : M₁ * M₂ * M₃ ≤ 32 * L₁ * L₂ * R := by
      have hsq : (M₁ * M₂ * M₃) ^ 2 = 972 * (L₁ * L₂ * R) ^ 2 := by
        have s1 : (Real.sqrt (3 / D₁)) ^ 2 = 3 / D₁ := Real.sq_sqrt (div_nonneg (by norm_num) hQ1_pos.le)
        have s2 : (Real.sqrt (3 / D₂)) ^ 2 = 3 / D₂ := Real.sq_sqrt (div_nonneg (by norm_num) hD2_pos.le)
        have s3 : (Real.sqrt (3 / D₃)) ^ 2 = 3 / D₃ := Real.sq_sqrt (div_nonneg (by norm_num) hD3_pos.le)
        dsimp only [M₁, M₂, M₃]
        calc (3 * Real.sqrt (3 / D₁) * (2 * Real.sqrt (3 / D₂)) * Real.sqrt (3 / D₃)) ^ 2
            = 36 * ((Real.sqrt (3 / D₁)) ^ 2 * (Real.sqrt (3 / D₂)) ^ 2 * (Real.sqrt (3 / D₃)) ^ 2) := by ring
          _ = 36 * ((3 / D₁) * (3 / D₂) * (3 / D₃)) := by rw [s1, s2, s3]
          _ = 972 / (D₁ * D₂ * D₃) := by rw [div_mul_div_comm, div_mul_div_comm, mul_div_assoc']; norm_num
          _ = 972 / (1 / (L₁ * L₂ * R) ^ 2) := by rw [hD123]
          _ = 972 * (L₁ * L₂ * R) ^ 2 := by field_simp [hL1.ne', hL2.ne', hR.ne']
      have hle2 : (M₁ * M₂ * M₃) ^ 2 ≤ (32 * L₁ * L₂ * R) ^ 2 := by
        rw [hsq]; nlinarith only [sq_nonneg (L₁ * L₂ * R)]
      have hnn1 : 0 ≤ M₁ * M₂ * M₃ := mul_nonneg (mul_nonneg (by linarith only [hM2_le_M1, hM3_le_M2, hM3_pos]) (by linarith only [hM3_le_M2, hM3_pos])) hM3_pos.le
      have hnn2 : 0 ≤ 32 * L₁ * L₂ * R := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL1.le) hL2.le) hR.le
      nlinarith only [hle2, hnn1, hnn2]
    have hNprod : (N₁ : ℝ) * (N₂ : ℝ) * (N₃ : ℝ) ≤ 1000 * L₁ * L₂ * R := by
      have h1 : (N₁ : ℝ) * (N₂ : ℝ) ≤ (3 * M₁) * (3 * M₂) :=
        mul_le_mul hN1_ub hN2_ub (Nat.cast_nonneg _) (by linarith)
      have h2 : (N₁ : ℝ) * (N₂ : ℝ) * (N₃ : ℝ) ≤ (3 * M₁) * (3 * M₂) * (3 * M₃) :=
        mul_le_mul h1 hN3_ub (Nat.cast_nonneg _) (by positivity)
      have h3 : (3 * M₁) * (3 * M₂) * (3 * M₃) = 27 * (M₁ * M₂ * M₃) := by ring
      have hV_nn : 0 ≤ L₁ * L₂ * R := by positivity
      linarith
    refine ⟨N₁, N₂, N₃, φ, ((k1 : ℤ), (k2 : ℤ), (k3 : ℤ)), hφ_inj, by omega, by omega, by omega,
      by linarith, hNprod, ?_⟩
    intro p hp
    obtain ⟨hm1, hm2, hm3⟩ := hS_coords p hp
    have hfl1 : ∀ (z : ℤ) (M : ℝ), 0 ≤ M → |(z : ℝ)| ≤ M → 0 ≤ z + (Nat.floor M : ℤ) ∧ z + (Nat.floor M : ℤ) < ((2 * Nat.floor M + 1 : ℕ) : ℤ) := by
      intro z M hM hz
      have h1 := abs_le.mp hz
      have hlt : M < (Nat.floor M : ℝ) + 1 := Nat.lt_floor_add_one M
      have hlo : -((Nat.floor M : ℤ) : ℝ) - 1 < (z : ℝ) := by push_cast; linarith
      have hhi : (z : ℝ) < ((Nat.floor M : ℤ) : ℝ) + 1 := by push_cast; linarith
      have hloZ : -(Nat.floor M : ℤ) - 1 < z := by exact_mod_cast hlo
      have hhiZ : z < (Nat.floor M : ℤ) + 1 := by exact_mod_cast hhi
      omega
    have b1 := hfl1 (φ p).1 M₁ (by linarith) hm1
    have b2 := hfl1 (φ p).2.1 M₂ (by linarith) hm2
    have b3 := hfl1 (φ p).2.2 M₃ (by linarith) hm3
    exact ⟨b1.1, b1.2, b2.1, b2.2, b3.1, b3.2⟩
private noncomputable def q3Bilin (L₁ L₂ R α₁ α₂ : ℝ) (u v : ℤ × ℤ × ℤ) : ℝ :=
  ((u.1 : ℝ) / L₁) * ((v.1 : ℝ) / L₁) + ((u.2.1 : ℝ) / L₂) * ((v.2.1 : ℝ) / L₂) +
  (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R) *
    (((v.2.2 : ℝ) - α₁ * (v.1 : ℝ) - α₂ * (v.2.1 : ℝ)) / R)
private lemma hermite_3d_min_vec {L₁ L₂ R α₁ α₂ : ℝ} (hL1 : 0 < L₁) (hL2 : 0 < L₂) (hR : 0 < R) :
    ∃ v₁ : ℤ × ℤ × ℤ, v₁ ≠ (0, 0, 0) ∧ Int.gcd v₁.1 (Int.gcd v₁.2.1 v₁.2.2) = 1 ∧
      0 < q3Bilin L₁ L₂ R α₁ α₂ v₁ v₁ ∧
      ∀ u : ℤ × ℤ × ℤ, u ≠ (0, 0, 0) →
        q3Bilin L₁ L₂ R α₁ α₂ v₁ v₁ ≤ q3Bilin L₁ L₂ R α₁ α₂ u u := by
  classical
  let Q3 : (ℤ × ℤ × ℤ) → ℝ := fun u => q3Bilin L₁ L₂ R α₁ α₂ u u
  have hQ3_pos : ∀ u : ℤ × ℤ × ℤ, u ≠ (0, 0, 0) → 0 < Q3 u := by
    intro u hu
    dsimp only [Q3, q3Bilin]
    by_cases h1 : u.1 ≠ 0
    · have hp1 : 0 < ((u.1 : ℝ) / L₁) * ((u.1 : ℝ) / L₁) := mul_self_pos.mpr (div_ne_zero (Int.cast_ne_zero.mpr h1) hL1.ne')
      linarith only [hp1, mul_self_nonneg ((u.2.1 : ℝ) / L₂), mul_self_nonneg (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R)]
    · push Not at h1
      by_cases h2 : u.2.1 ≠ 0
      · have hp2 : 0 < ((u.2.1 : ℝ) / L₂) * ((u.2.1 : ℝ) / L₂) := mul_self_pos.mpr (div_ne_zero (Int.cast_ne_zero.mpr h2) hL2.ne')
        linarith only [hp2, mul_self_nonneg ((u.1 : ℝ) / L₁), mul_self_nonneg (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R)]
      · push Not at h2
        have h3 : u.2.2 ≠ 0 := fun h3 => hu (Prod.ext h1 (Prod.ext h2 h3))
        have h3' : (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R) ≠ 0 := by
          rw [h1, h2]; simp [Int.cast_ne_zero.mpr h3, hR.ne']
        have hp3 : 0 < (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R) *
            (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R) := mul_self_pos.mpr h3'
        linarith only [hp3, mul_self_nonneg ((u.1 : ℝ) / L₁), mul_self_nonneg ((u.2.1 : ℝ) / L₂)]
  let X1 : ℤ := ⌈L₁ / R⌉ + 1
  let X2 : ℤ := ⌈L₂ / R⌉ + 1
  let X3 : ℤ := ⌈1 + |α₁| * (X1 : ℝ) + |α₂| * (X2 : ℝ)⌉ + 1
  have hX1 : (1 : ℤ) ≤ X1 := by have : (0 : ℤ) ≤ ⌈L₁ / R⌉ := Int.ceil_nonneg (div_nonneg hL1.le hR.le); omega
  have hX2 : (1 : ℤ) ≤ X2 := by have : (0 : ℤ) ≤ ⌈L₂ / R⌉ := Int.ceil_nonneg (div_nonneg hL2.le hR.le); omega
  have hX3 : (1 : ℤ) ≤ X3 := by
    have hX1nn : (0 : ℝ) ≤ (X1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ X1)
    have hX2nn : (0 : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ X2)
    have : (0 : ℤ) ≤ ⌈1 + |α₁| * (X1 : ℝ) + |α₂| * (X2 : ℝ)⌉ := Int.ceil_nonneg (add_nonneg (add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) hX1nn)) (mul_nonneg (abs_nonneg _) hX2nn))
    omega
  let box3 : Finset (ℤ × ℤ × ℤ) :=
    ((Finset.Icc (-X1) X1) ×ˢ ((Finset.Icc (-X2) X2) ×ˢ (Finset.Icc (-X3) X3))).erase (0, 0, 0)
  have h001_mem : ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∈ box3 := by
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨by decide, ⟨by linarith only [hX1], by linarith only [hX1]⟩, ⟨by linarith only [hX2], by linarith only [hX2]⟩, ⟨by linarith only [hX3], by linarith only [hX3]⟩⟩
  obtain ⟨v₁, hv₁_box, hv₁_min_box⟩ := Finset.exists_min_image box3 Q3 ⟨(0, 0, 1), h001_mem⟩
  have hv₁_ne : v₁ ≠ (0, 0, 0) := (Finset.mem_erase.mp hv₁_box).1
  have hQ001 : Q3 (0, 0, 1) = 1 / R ^ 2 := by dsimp only [Q3, q3Bilin]; field_simp [hR.ne']; ring
  have hv₁_min : ∀ u : ℤ × ℤ × ℤ, u ≠ (0, 0, 0) → Q3 v₁ ≤ Q3 u := by
    intro u hu
    by_cases hmem : u ∈ box3
    · exact hv₁_min_box u hmem
    · have hle : Q3 v₁ ≤ 1 / R ^ 2 := by rw [← hQ001]; exact hv₁_min_box (0, 0, 1) h001_mem
      by_contra hgt
      push Not at hgt
      have hQu : Q3 u < 1 / R ^ 2 := lt_of_lt_of_le hgt hle
      dsimp only [Q3, q3Bilin] at hQu
      have h1sq : ((u.1 : ℝ) / L₁) ^ 2 ≤ 1 / R ^ 2 := by
        rw [sq]; linarith only [hQu, mul_self_nonneg ((u.2.1 : ℝ) / L₂), mul_self_nonneg (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R)]
      have h2sq : ((u.2.1 : ℝ) / L₂) ^ 2 ≤ 1 / R ^ 2 := by
        rw [sq]; linarith only [hQu, mul_self_nonneg ((u.1 : ℝ) / L₁), mul_self_nonneg (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R)]
      have h3sq : (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R) ^ 2 ≤ 1 / R ^ 2 := by
        rw [sq]; linarith only [hQu, mul_self_nonneg ((u.1 : ℝ) / L₁), mul_self_nonneg ((u.2.1 : ℝ) / L₂)]
      have h1R_nn : 0 ≤ 1 / R := div_nonneg zero_le_one hR.le
      have hu1_abs : |(u.1 : ℝ)| ≤ L₁ / R := by
        have h1 : |(u.1 : ℝ) / L₁| ≤ 1 / R := by
          have hs : (1 / R) ^ 2 = 1 / R ^ 2 := by ring
          nlinarith only [h1sq, hs, h1R_nn, sq_abs ((u.1 : ℝ) / L₁), abs_nonneg ((u.1 : ℝ) / L₁)]
        rw [abs_div, abs_of_pos hL1, div_le_iff₀ hL1] at h1
        have heq : 1 / R * L₁ = L₁ / R := by ring
        linarith only [h1, heq]
      have hu2_abs : |(u.2.1 : ℝ)| ≤ L₂ / R := by
        have h1 : |(u.2.1 : ℝ) / L₂| ≤ 1 / R := by
          have hs : (1 / R) ^ 2 = 1 / R ^ 2 := by ring
          nlinarith only [h2sq, hs, h1R_nn, sq_abs ((u.2.1 : ℝ) / L₂), abs_nonneg ((u.2.1 : ℝ) / L₂)]
        rw [abs_div, abs_of_pos hL2, div_le_iff₀ hL2] at h1
        have heq : 1 / R * L₂ = L₂ / R := by ring
        linarith only [h1, heq]
      have hu3_diff : |(u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)| ≤ 1 := by
        have h1 : |((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R| ≤ 1 / R := by
          have hs : (1 / R) ^ 2 = 1 / R ^ 2 := by ring
          nlinarith only [h3sq, hs, h1R_nn, sq_abs (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R),
            abs_nonneg (((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R)]
        rw [abs_div, abs_of_pos hR, div_le_iff₀ hR] at h1
        have hrr : 1 / R * R = 1 := by field_simp [hR.ne']
        linarith
      have hu1_le : |(u.1 : ℝ)| ≤ (X1 : ℝ) := by
        dsimp only [X1]; push_cast; linarith only [hu1_abs, Int.le_ceil (L₁ / R)]
      have hu2_le : |(u.2.1 : ℝ)| ≤ (X2 : ℝ) := by
        dsimp only [X2]; push_cast; linarith only [hu2_abs, Int.le_ceil (L₂ / R)]
      have hu3_le : |(u.2.2 : ℝ)| ≤ (X3 : ℝ) := by
        have htri : |(u.2.2 : ℝ)| ≤ |(u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)| +
            |α₁| * |(u.1 : ℝ)| + |α₂| * |(u.2.1 : ℝ)| := by
          have h1 := abs_add_le ((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) (α₁ * (u.1 : ℝ) + α₂ * (u.2.1 : ℝ))
          have h2 := abs_add_le (α₁ * (u.1 : ℝ)) (α₂ * (u.2.1 : ℝ))
          have heq : (u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ) + (α₁ * (u.1 : ℝ) + α₂ * (u.2.1 : ℝ)) = (u.2.2 : ℝ) := by ring
          rw [heq] at h1; rw [abs_mul, abs_mul] at h2
          linarith
        have hm1 : |α₁| * |(u.1 : ℝ)| ≤ |α₁| * (X1 : ℝ) := mul_le_mul_of_nonneg_left hu1_le (abs_nonneg _)
        have hm2 : |α₂| * |(u.2.1 : ℝ)| ≤ |α₂| * (X2 : ℝ) := mul_le_mul_of_nonneg_left hu2_le (abs_nonneg _)
        dsimp only [X3]; push_cast; linarith only [htri, hu3_diff, hm1, hm2, Int.le_ceil (1 + |α₁| * (X1 : ℝ) + |α₂| * (X2 : ℝ))]
      have hz1 := abs_le.mp hu1_le
      have hz2 := abs_le.mp hu2_le
      have hz3 := abs_le.mp hu3_le
      exact hmem (Finset.mem_erase.mpr ⟨hu, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hz1.1, by exact_mod_cast hz1.2⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hz2.1, by exact_mod_cast hz2.2⟩,
          Finset.mem_Icc.mpr ⟨by exact_mod_cast hz3.1, by exact_mod_cast hz3.2⟩⟩⟩⟩)
  have hv₁_prim : Int.gcd v₁.1 (Int.gcd v₁.2.1 v₁.2.2) = 1 := by
    set g : ℕ := Int.gcd v₁.1 (Int.gcd v₁.2.1 v₁.2.2)
    have hg_pos : 0 < g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      obtain ⟨h1, h23⟩ := Int.gcd_eq_zero_iff.mp hg0
      have h23' : Int.gcd v₁.2.1 v₁.2.2 = 0 := by exact_mod_cast h23
      obtain ⟨h2, h3⟩ := Int.gcd_eq_zero_iff.mp h23'
      exact hv₁_ne (Prod.ext h1 (Prod.ext h2 h3))
    have hdvd1 : (g : ℤ) ∣ v₁.1 := Int.gcd_dvd_left _ _
    have hdvd23 : (g : ℤ) ∣ (Int.gcd v₁.2.1 v₁.2.2 : ℤ) := Int.gcd_dvd_right _ _
    have hdvd2 : (g : ℤ) ∣ v₁.2.1 := dvd_trans hdvd23 (Int.gcd_dvd_left _ _)
    have hdvd3 : (g : ℤ) ∣ v₁.2.2 := dvd_trans hdvd23 (Int.gcd_dvd_right _ _)
    let u : ℤ × ℤ × ℤ := (v₁.1 / (g : ℤ), v₁.2.1 / (g : ℤ), v₁.2.2 / (g : ℤ))
    have hu1 : (g : ℤ) * u.1 = v₁.1 := Int.mul_ediv_cancel' hdvd1
    have hu2 : (g : ℤ) * u.2.1 = v₁.2.1 := Int.mul_ediv_cancel' hdvd2
    have hu3 : (g : ℤ) * u.2.2 = v₁.2.2 := Int.mul_ediv_cancel' hdvd3
    have hu_ne : u ≠ (0, 0, 0) := by
      intro h0
      have h1 : v₁.1 = 0 := by rw [← hu1, h0]; simp
      have h2 : v₁.2.1 = 0 := by rw [← hu2, h0]; simp
      have h3 : v₁.2.2 = 0 := by rw [← hu3, h0]; simp
      exact hv₁_ne (Prod.ext h1 (Prod.ext h2 h3))
    have hQ_scale : Q3 v₁ = (g : ℝ) ^ 2 * Q3 u := by
      have r1 : (v₁.1 : ℝ) = (g : ℝ) * (u.1 : ℝ) := by exact_mod_cast hu1.symm
      have r2 : (v₁.2.1 : ℝ) = (g : ℝ) * (u.2.1 : ℝ) := by exact_mod_cast hu2.symm
      have r3 : (v₁.2.2 : ℝ) = (g : ℝ) * (u.2.2 : ℝ) := by exact_mod_cast hu3.symm
      dsimp only [Q3, q3Bilin]; rw [r1, r2, r3]; ring
    have hmin := hv₁_min u hu_ne
    have hQu_pos := hQ3_pos u hu_ne
    rw [hQ_scale] at hmin
    have hg2 : (g : ℝ) ^ 2 ≤ 1 :=
      le_of_mul_le_mul_right (by linarith : (g : ℝ) ^ 2 * Q3 u ≤ 1 * Q3 u) hQu_pos
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hg_le : (g : ℝ) ≤ 1 := by nlinarith only [hg2, hg_ge1]
    have hg_nat : g ≤ 1 := by exact_mod_cast hg_le
    omega
  exact ⟨v₁, hv₁_ne, hv₁_prim, hQ3_pos v₁ hv₁_ne, hv₁_min⟩
/-- 3D Hermite reduction for `|x₁| ≤ L₁, |x₂| ≤ L₂, |y - α₁ x₁ - α₂ x₂| ≤ R`.
Either all points of `S` lie in a primitive hyperplane `c · p = 0`, or `S` embeds injectively
into a 3D box `[0, N₁) × [0, N₂) × [0, N₃)` with `N₃ ≤ 6 (L₁ L₂ R)^{1/3}` and
`N₁ N₂ N₃ ≤ 1000 L₁ L₂ R`. -/
private lemma hermite_3d_parallelepiped {L₁ L₂ R α₁ α₂ : ℝ}
    (hL1 : 0 < L₁) (hL2 : 0 < L₂) (hR : 0 < R)
    {S : Finset (ℤ × ℤ × ℤ)}
    (hS : ∀ p ∈ S, |(p.1 : ℝ)| ≤ L₁ ∧ |(p.2.1 : ℝ)| ≤ L₂ ∧
      |(p.2.2 : ℝ) - α₁ * (p.1 : ℝ) - α₂ * (p.2.1 : ℝ)| ≤ R) :
    (∃ c : ℤ × ℤ × ℤ, Int.gcd c.1 (Int.gcd c.2.1 c.2.2) = 1 ∧ c ≠ (0, 0, 0) ∧
      ∀ p ∈ S, dot3 c p = 0) ∨
    (∃ (N₁ N₂ N₃ : ℕ) (φ : ℤ × ℤ × ℤ →+ ℤ × ℤ × ℤ) (t : ℤ × ℤ × ℤ),
      Function.Injective φ ∧ 1 ≤ N₁ ∧ 1 ≤ N₂ ∧ 1 ≤ N₃ ∧
      (N₃ : ℝ) ≤ 6 * (L₁ * L₂ * R) ^ ((1 : ℝ) / 3) ∧
      (N₁ : ℝ) * (N₂ : ℝ) * (N₃ : ℝ) ≤ 1000 * L₁ * L₂ * R ∧
      ∀ p ∈ S, 0 ≤ (φ p + t).1 ∧ (φ p + t).1 < (N₁ : ℤ) ∧
        0 ≤ (φ p + t).2.1 ∧ (φ p + t).2.1 < (N₂ : ℤ) ∧
        0 ≤ (φ p + t).2.2 ∧ (φ p + t).2.2 < (N₃ : ℤ)) := by
  classical
  obtain ⟨v₁, _hv₁_ne, hv₁_prim, hQ1_pos', hv₁_min⟩ := hermite_3d_min_vec (α₁ := α₁) (α₂ := α₂) hL1 hL2 hR
  let T1 : ℤ × ℤ × ℤ → ℝ := fun u => (u.1 : ℝ) / L₁
  let T2 : ℤ × ℤ × ℤ → ℝ := fun u => (u.2.1 : ℝ) / L₂
  let T3 : ℤ × ℤ × ℤ → ℝ := fun u => ((u.2.2 : ℝ) - α₁ * (u.1 : ℝ) - α₂ * (u.2.1 : ℝ)) / R
  let B3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := q3Bilin L₁ L₂ R α₁ α₂
  let Q3 : (ℤ × ℤ × ℤ) → ℝ := fun u => B3 u u
  have hQ1_pos : 0 < Q3 v₁ := hQ1_pos'
  obtain ⟨u₂, u₃, hdet_u⟩ := bezout_3d v₁.1 v₁.2.1 v₁.2.2 hv₁_prim
  let a : ℝ := Q3 u₂ - (B3 u₂ v₁) ^ 2 / Q3 v₁
  let b : ℝ := B3 u₂ u₃ - (B3 u₂ v₁) * (B3 u₃ v₁) / Q3 v₁
  let c : ℝ := Q3 u₃ - (B3 u₃ v₁) ^ 2 / Q3 v₁
  have hdetT : ∀ x y z : ℤ × ℤ × ℤ,
      T1 x * (T2 y * T3 z - T3 y * T2 z) - T2 x * (T1 y * T3 z - T3 y * T1 z) +
        T3 x * (T1 y * T2 z - T2 y * T1 z) = (det3 x y z : ℝ) / (L₁ * L₂ * R) := by
    intro x y z
    dsimp only [T1, T2, T3, det3]; push_cast; field_simp [hL1.ne', hL2.ne', hR.ne']; ring
  have hgram_id : Q3 v₁ * (a * c - b ^ 2) = 1 / (L₁ * L₂ * R) ^ 2 := by
    have hdt := hdetT v₁ u₂ u₃
    rw [hdet_u] at hdt
    have hdt2 : (T1 v₁ * (T2 u₂ * T3 u₃ - T3 u₂ * T2 u₃) - T2 v₁ * (T1 u₂ * T3 u₃ - T3 u₂ * T1 u₃) +
        T3 v₁ * (T1 u₂ * T2 u₃ - T2 u₂ * T1 u₃)) ^ 2 = 1 / (L₁ * L₂ * R) ^ 2 := by
      rw [hdt]; push_cast; ring
    rw [← hdt2]
    exact gram_det_3d (T1 v₁) (T2 v₁) (T3 v₁) (T1 u₂) (T2 u₂) (T3 u₂) (T1 u₃) (T2 u₃) (T3 u₃) hQ1_pos.ne'
  have hΔ_eq : a * c - b ^ 2 = 1 / (Q3 v₁ * (L₁ * L₂ * R) ^ 2) := by
    rw [eq_div_iff (by positivity)]
    rw [← mul_assoc, mul_comm (a * c - b ^ 2) (Q3 v₁), hgram_id]
    field_simp [hL1.ne', hL2.ne', hR.ne']
  have hΔ_pos : 0 < a * c - b ^ 2 := by rw [hΔ_eq]; positivity
  have ha_pos : 0 < a := by
    have hnn : 0 ≤ a := by
      change 0 ≤ Q3 u₂ - (B3 u₂ v₁) ^ 2 / Q3 v₁
      rw [sub_nonneg, div_le_iff₀ hQ1_pos]; exact cs_3d (T1 u₂) (T2 u₂) (T3 u₂) (T1 v₁) (T2 v₁) (T3 v₁)
    have ha_ne : a ≠ 0 := by
      intro h0
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      rw [h0, zero_mul, zero_sub] at hΔ_pos; exact not_lt_of_ge (neg_nonpos.mpr hb2) hΔ_pos
    exact lt_of_le_of_ne hnn ha_ne.symm
  obtain ⟨e₁, e₂, hdet_e, hq1_pos, h12, hB12, hlag⟩ := gauss_reduce_quad a b c ha_pos hΔ_pos
  let w₂₀ : ℤ × ℤ × ℤ := (e₁.1 * u₂.1 + e₁.2 * u₃.1, e₁.1 * u₂.2.1 + e₁.2 * u₃.2.1, e₁.1 * u₂.2.2 + e₁.2 * u₃.2.2)
  let w₃₀ : ℤ × ℤ × ℤ := (e₂.1 * u₂.1 + e₂.2 * u₃.1, e₂.1 * u₂.2.1 + e₂.2 * u₃.2.1, e₂.1 * u₂.2.2 + e₂.2 * u₃.2.2)
  let k₂ : ℤ := round (B3 w₂₀ v₁ / Q3 v₁)
  let k₃ : ℤ := round (B3 w₃₀ v₁ / Q3 v₁)
  let w₂ : ℤ × ℤ × ℤ := (w₂₀.1 - k₂ * v₁.1, w₂₀.2.1 - k₂ * v₁.2.1, w₂₀.2.2 - k₂ * v₁.2.2)
  let w₃ : ℤ × ℤ × ℤ := (w₃₀.1 - k₃ * v₁.1, w₃₀.2.1 - k₃ * v₁.2.1, w₃₀.2.2 - k₃ * v₁.2.2)
  have hdet_w : det3 v₁ w₂ w₃ = 1 := by
    have hid : det3 v₁ w₂ w₃ = det3 v₁ u₂ u₃ * (e₁.1 * e₂.2 - e₁.2 * e₂.1) := by
      dsimp only [det3, w₂, w₃, w₂₀, w₃₀]; ring
    rw [hid, hdet_u, hdet_e, mul_one]
  have hB3_symm : ∀ x y, B3 x y = B3 y x := fun x y => by dsimp only [B3, q3Bilin]; ring
  have hB3_lin : ∀ (r s : ℤ) (z : ℤ × ℤ × ℤ),
      B3 (r * u₂.1 + s * u₃.1, r * u₂.2.1 + s * u₃.2.1, r * u₂.2.2 + s * u₃.2.2) z =
        (r : ℝ) * B3 u₂ z + (s : ℝ) * B3 u₃ z := by
    intro r s z
    have h1 : T1 (r * u₂.1 + s * u₃.1, r * u₂.2.1 + s * u₃.2.1, r * u₂.2.2 + s * u₃.2.2) =
        (r : ℝ) * T1 u₂ + (s : ℝ) * T1 u₃ := by dsimp only [T1]; push_cast; ring
    have h2 : T2 (r * u₂.1 + s * u₃.1, r * u₂.2.1 + s * u₃.2.1, r * u₂.2.2 + s * u₃.2.2) =
        (r : ℝ) * T2 u₂ + (s : ℝ) * T2 u₃ := by dsimp only [T2]; push_cast; ring
    have h3 : T3 (r * u₂.1 + s * u₃.1, r * u₂.2.1 + s * u₃.2.1, r * u₂.2.2 + s * u₃.2.2) =
        (r : ℝ) * T3 u₂ + (s : ℝ) * T3 u₃ := by dsimp only [T3]; push_cast; ring
    change T1 _ * T1 z + T2 _ * T2 z + T3 _ * T3 z =
      (r : ℝ) * (T1 u₂ * T1 z + T2 u₂ * T2 z + T3 u₂ * T3 z) +
      (s : ℝ) * (T1 u₃ * T1 z + T2 u₃ * T2 z + T3 u₃ * T3 z)
    rw [h1, h2, h3]; ring
  have hB3_comb : ∀ (r s k : ℤ) (z : ℤ × ℤ × ℤ),
      B3 (r * u₂.1 + s * u₃.1 - k * v₁.1, r * u₂.2.1 + s * u₃.2.1 - k * v₁.2.1,
          r * u₂.2.2 + s * u₃.2.2 - k * v₁.2.2) z =
        (r : ℝ) * B3 u₂ z + (s : ℝ) * B3 u₃ z - (k : ℝ) * B3 v₁ z := by
    intro r s k z
    have h1 : T1 (r * u₂.1 + s * u₃.1 - k * v₁.1, r * u₂.2.1 + s * u₃.2.1 - k * v₁.2.1,
        r * u₂.2.2 + s * u₃.2.2 - k * v₁.2.2) = (r : ℝ) * T1 u₂ + (s : ℝ) * T1 u₃ - (k : ℝ) * T1 v₁ := by
      dsimp only [T1]; push_cast; ring
    have h2 : T2 (r * u₂.1 + s * u₃.1 - k * v₁.1, r * u₂.2.1 + s * u₃.2.1 - k * v₁.2.1,
        r * u₂.2.2 + s * u₃.2.2 - k * v₁.2.2) = (r : ℝ) * T2 u₂ + (s : ℝ) * T2 u₃ - (k : ℝ) * T2 v₁ := by
      dsimp only [T2]; push_cast; ring
    have h3 : T3 (r * u₂.1 + s * u₃.1 - k * v₁.1, r * u₂.2.1 + s * u₃.2.1 - k * v₁.2.1,
        r * u₂.2.2 + s * u₃.2.2 - k * v₁.2.2) = (r : ℝ) * T3 u₂ + (s : ℝ) * T3 u₃ - (k : ℝ) * T3 v₁ := by
      dsimp only [T3]; push_cast; ring
    change T1 _ * T1 z + T2 _ * T2 z + T3 _ * T3 z =
      (r : ℝ) * (T1 u₂ * T1 z + T2 u₂ * T2 z + T3 u₂ * T3 z) +
      (s : ℝ) * (T1 u₃ * T1 z + T2 u₃ * T2 z + T3 u₃ * T3 z) -
      (k : ℝ) * (T1 v₁ * T1 z + T2 v₁ * T2 z + T3 v₁ * T3 z)
    rw [h1, h2, h3]; ring
  have hB3_w2 : ∀ z, B3 w₂ z = (e₁.1 : ℝ) * B3 u₂ z + (e₁.2 : ℝ) * B3 u₃ z - (k₂ : ℝ) * B3 v₁ z :=
    fun z => hB3_comb e₁.1 e₁.2 k₂ z
  have hB3_w3 : ∀ z, B3 w₃ z = (e₂.1 : ℝ) * B3 u₂ z + (e₂.2 : ℝ) * B3 u₃ z - (k₃ : ℝ) * B3 v₁ z :=
    fun z => hB3_comb e₂.1 e₂.2 k₃ z
  set D₁ : ℝ := Q3 v₁
  set μ₂₁ : ℝ := B3 w₂ v₁ / D₁
  set μ₃₁ : ℝ := B3 w₃ v₁ / D₁
  set D₂ : ℝ := Q3 w₂ - (B3 w₂ v₁) ^ 2 / D₁
  set B23_perp : ℝ := B3 w₂ w₃ - (B3 w₂ v₁) * (B3 w₃ v₁) / D₁
  set Q3_perp : ℝ := Q3 w₃ - (B3 w₃ v₁) ^ 2 / D₁
  have hD2_eq : D₂ = a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2 := by
    have h1 : Q3 w₂ = (e₁.1 : ℝ) * ((e₁.1 : ℝ) * Q3 u₂ + (e₁.2 : ℝ) * B3 u₂ u₃ - (k₂ : ℝ) * B3 u₂ v₁) +
        (e₁.2 : ℝ) * ((e₁.1 : ℝ) * B3 u₂ u₃ + (e₁.2 : ℝ) * Q3 u₃ - (k₂ : ℝ) * B3 u₃ v₁) -
        (k₂ : ℝ) * ((e₁.1 : ℝ) * B3 u₂ v₁ + (e₁.2 : ℝ) * B3 u₃ v₁ - (k₂ : ℝ) * D₁) := by
      change B3 w₂ w₂ = _
      rw [hB3_w2 w₂, hB3_symm u₂ w₂, hB3_symm u₃ w₂, hB3_symm v₁ w₂, hB3_w2 u₂, hB3_w2 u₃, hB3_w2 v₁,
        hB3_symm u₃ u₂, hB3_symm v₁ u₂, hB3_symm v₁ u₃]
    have h2 : B3 w₂ v₁ = (e₁.1 : ℝ) * B3 u₂ v₁ + (e₁.2 : ℝ) * B3 u₃ v₁ - (k₂ : ℝ) * D₁ := hB3_w2 v₁
    have hgs := gs_proj_bilinear D₁ (Q3 u₂) (Q3 u₃) (B3 u₂ v₁) (B3 u₃ v₁) (B3 u₂ u₃)
      (e₁.1 : ℝ) (e₁.2 : ℝ) (e₁.1 : ℝ) (e₁.2 : ℝ) (k₂ : ℝ) (k₂ : ℝ) hQ1_pos.ne'
    have hsq : (B3 w₂ v₁) ^ 2 = (B3 w₂ v₁) * (B3 w₂ v₁) := sq _
    change Q3 w₂ - (B3 w₂ v₁) ^ 2 / D₁ = _
    rw [hsq, h1, h2]
    calc _ = a * (e₁.1 : ℝ) * (e₁.1 : ℝ) + b * ((e₁.1 : ℝ) * (e₁.2 : ℝ) + (e₁.2 : ℝ) * (e₁.1 : ℝ)) +
            c * (e₁.2 : ℝ) * (e₁.2 : ℝ) := hgs
      _ = a * (e₁.1 : ℝ) ^ 2 + 2 * b * (e₁.1 : ℝ) * (e₁.2 : ℝ) + c * (e₁.2 : ℝ) ^ 2 := by
          generalize a = A'; generalize b = B'; generalize c = C'; ring
  have hQ3p_eq : Q3_perp = a * (e₂.1 : ℝ) ^ 2 + 2 * b * (e₂.1 : ℝ) * (e₂.2 : ℝ) + c * (e₂.2 : ℝ) ^ 2 := by
    have h1 : Q3 w₃ = (e₂.1 : ℝ) * ((e₂.1 : ℝ) * Q3 u₂ + (e₂.2 : ℝ) * B3 u₂ u₃ - (k₃ : ℝ) * B3 u₂ v₁) +
        (e₂.2 : ℝ) * ((e₂.1 : ℝ) * B3 u₂ u₃ + (e₂.2 : ℝ) * Q3 u₃ - (k₃ : ℝ) * B3 u₃ v₁) -
        (k₃ : ℝ) * ((e₂.1 : ℝ) * B3 u₂ v₁ + (e₂.2 : ℝ) * B3 u₃ v₁ - (k₃ : ℝ) * D₁) := by
      change B3 w₃ w₃ = _
      rw [hB3_w3 w₃, hB3_symm u₂ w₃, hB3_symm u₃ w₃, hB3_symm v₁ w₃, hB3_w3 u₂, hB3_w3 u₃, hB3_w3 v₁,
        hB3_symm u₃ u₂, hB3_symm v₁ u₂, hB3_symm v₁ u₃]
    have h2 : B3 w₃ v₁ = (e₂.1 : ℝ) * B3 u₂ v₁ + (e₂.2 : ℝ) * B3 u₃ v₁ - (k₃ : ℝ) * D₁ := hB3_w3 v₁
    have hgs := gs_proj_bilinear D₁ (Q3 u₂) (Q3 u₃) (B3 u₂ v₁) (B3 u₃ v₁) (B3 u₂ u₃)
      (e₂.1 : ℝ) (e₂.2 : ℝ) (e₂.1 : ℝ) (e₂.2 : ℝ) (k₃ : ℝ) (k₃ : ℝ) hQ1_pos.ne'
    have hsq : (B3 w₃ v₁) ^ 2 = (B3 w₃ v₁) * (B3 w₃ v₁) := sq _
    change Q3 w₃ - (B3 w₃ v₁) ^ 2 / D₁ = _
    rw [hsq, h1, h2]
    calc _ = a * (e₂.1 : ℝ) * (e₂.1 : ℝ) + b * ((e₂.1 : ℝ) * (e₂.2 : ℝ) + (e₂.2 : ℝ) * (e₂.1 : ℝ)) +
            c * (e₂.2 : ℝ) * (e₂.2 : ℝ) := hgs
      _ = a * (e₂.1 : ℝ) ^ 2 + 2 * b * (e₂.1 : ℝ) * (e₂.2 : ℝ) + c * (e₂.2 : ℝ) ^ 2 := by
          generalize a = A'; generalize b = B'; generalize c = C'; ring
  have hB23_eq : B23_perp = a * (e₁.1 : ℝ) * (e₂.1 : ℝ) +
      b * ((e₁.1 : ℝ) * (e₂.2 : ℝ) + (e₁.2 : ℝ) * (e₂.1 : ℝ)) + c * (e₁.2 : ℝ) * (e₂.2 : ℝ) := by
    have h1 : B3 w₂ w₃ = (e₁.1 : ℝ) * ((e₂.1 : ℝ) * Q3 u₂ + (e₂.2 : ℝ) * B3 u₂ u₃ - (k₃ : ℝ) * B3 u₂ v₁) +
        (e₁.2 : ℝ) * ((e₂.1 : ℝ) * B3 u₂ u₃ + (e₂.2 : ℝ) * Q3 u₃ - (k₃ : ℝ) * B3 u₃ v₁) -
        (k₂ : ℝ) * ((e₂.1 : ℝ) * B3 u₂ v₁ + (e₂.2 : ℝ) * B3 u₃ v₁ - (k₃ : ℝ) * D₁) := by
      rw [hB3_w2 w₃, hB3_symm u₂ w₃, hB3_symm u₃ w₃, hB3_symm v₁ w₃, hB3_w3 u₂, hB3_w3 u₃, hB3_w3 v₁,
        hB3_symm u₃ u₂, hB3_symm v₁ u₂, hB3_symm v₁ u₃]
    have h2 : B3 w₂ v₁ = (e₁.1 : ℝ) * B3 u₂ v₁ + (e₁.2 : ℝ) * B3 u₃ v₁ - (k₂ : ℝ) * D₁ := hB3_w2 v₁
    have h3 : B3 w₃ v₁ = (e₂.1 : ℝ) * B3 u₂ v₁ + (e₂.2 : ℝ) * B3 u₃ v₁ - (k₃ : ℝ) * D₁ := hB3_w3 v₁
    change B3 w₂ w₃ - (B3 w₂ v₁) * (B3 w₃ v₁) / D₁ = _
    rw [h1, h2, h3]
    exact gs_proj_bilinear D₁ (Q3 u₂) (Q3 u₃) (B3 u₂ v₁) (B3 u₃ v₁) (B3 u₂ u₃)
      (e₁.1 : ℝ) (e₁.2 : ℝ) (e₂.1 : ℝ) (e₂.2 : ℝ) (k₂ : ℝ) (k₃ : ℝ) hQ1_pos.ne'
  have hD2_pos : 0 < D₂ := hD2_eq.symm ▸ hq1_pos
  set μ₃₂ : ℝ := B23_perp / D₂
  set D₃ : ℝ := Q3_perp - B23_perp ^ 2 / D₂
  have hμ21_le : |μ₂₁| ≤ 1 / 2 := by
    have h0 : B3 w₂₀ v₁ = (e₁.1 : ℝ) * B3 u₂ v₁ + (e₁.2 : ℝ) * B3 u₃ v₁ := hB3_lin e₁.1 e₁.2 v₁
    have h1 : B3 w₂ v₁ = B3 w₂₀ v₁ - (k₂ : ℝ) * D₁ := by
      have := hB3_w2 v₁; rw [← h0] at this; exact this
    have heq : μ₂₁ = B3 w₂₀ v₁ / D₁ - (k₂ : ℝ) := by
      change B3 w₂ v₁ / D₁ = _; rw [h1, sub_div, mul_div_cancel_right₀ _ hQ1_pos.ne']
    rw [heq]; exact abs_sub_round _
  have hμ31_le : |μ₃₁| ≤ 1 / 2 := by
    have h0 : B3 w₃₀ v₁ = (e₂.1 : ℝ) * B3 u₂ v₁ + (e₂.2 : ℝ) * B3 u₃ v₁ := hB3_lin e₂.1 e₂.2 v₁
    have h1 : B3 w₃ v₁ = B3 w₃₀ v₁ - (k₃ : ℝ) * D₁ := by
      have := hB3_w3 v₁; rw [← h0] at this; exact this
    have heq : μ₃₁ = B3 w₃₀ v₁ / D₁ - (k₃ : ℝ) := by
      change B3 w₃ v₁ / D₁ = _; rw [h1, sub_div, mul_div_cancel_right₀ _ hQ1_pos.ne']
    rw [heq]; exact abs_sub_round _
  have hμ32_le : |μ₃₂| ≤ 1 / 2 := by
    dsimp only [μ₃₂]; rw [abs_div, abs_of_pos hD2_pos, div_le_iff₀ hD2_pos]
    rw [hB23_eq, hD2_eq]; exact hB12
  have hD123 : D₁ * D₂ * D₃ = 1 / (L₁ * L₂ * R) ^ 2 := by
    have hprod : D₂ * D₃ = a * c - b ^ 2 := by
      dsimp only [D₃]; rw [mul_sub, mul_div_cancel₀ _ hD2_pos.ne', hD2_eq, hQ3p_eq, hB23_eq]
      exact hlag
    calc D₁ * D₂ * D₃ = D₁ * (D₂ * D₃) := mul_assoc D₁ D₂ D₃
      _ = Q3 v₁ * (a * c - b ^ 2) := by rw [hprod]
      _ = 1 / (L₁ * L₂ * R) ^ 2 := hgram_id
  have hD3_pos : 0 < D₃ := by
    have hpos : 0 < D₁ * D₂ * D₃ := by rw [hD123]; exact div_pos zero_lt_one (pow_pos (mul_pos (mul_pos hL1 hL2) hR) 2)
    have h12pos : 0 < D₁ * D₂ := mul_pos hQ1_pos hD2_pos
    exact pos_of_mul_pos_right hpos h12pos.le
  have hD1_le_D2 : (3 / 4 : ℝ) * D₁ ≤ D₂ := by
    have hw2_ne : w₂ ≠ (0, 0, 0) := by intro h0; rw [h0] at hdet_w; dsimp only [det3] at hdet_w; norm_num at hdet_w
    have hmin := hv₁_min w₂ hw2_ne
    have hμsq : μ₂₁ ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg μ₂₁) hμ21_le 2
      rw [sq_abs] at this; linarith
    have hQw2 : Q3 w₂ = D₂ + μ₂₁ ^ 2 * D₁ := by
      have hsq : μ₂₁ ^ 2 * D₁ = (B3 w₂ v₁) ^ 2 / D₁ := by
        change (B3 w₂ v₁ / D₁) ^ 2 * D₁ = _
        have hD1ne : D₁ ≠ 0 := hQ1_pos.ne'
        generalize B3 w₂ v₁ = x; generalize D₁ = d at hD1ne ⊢
        field_simp [hD1ne]
      change Q3 w₂ = (Q3 w₂ - (B3 w₂ v₁) ^ 2 / D₁) + μ₂₁ ^ 2 * D₁
      rw [hsq, sub_add_cancel]
    have hle1 : μ₂₁ ^ 2 * D₁ ≤ (1 / 4 : ℝ) * D₁ := mul_le_mul_of_nonneg_right hμsq hQ1_pos.le
    linarith only [hD2_eq, hQw2, hle1, hmin]
  have hD2_le_D3 : (3 / 4 : ℝ) * D₂ ≤ D₃ := by
    have hμsq : μ₃₂ ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg μ₃₂) hμ32_le 2
      rw [sq_abs] at this; linarith
    have hQ3_ge : D₂ ≤ Q3_perp := by rw [hD2_eq, hQ3p_eq]; exact h12
    have hD3_eq : D₃ = Q3_perp - μ₃₂ ^ 2 * D₂ := by
      have hsq : μ₃₂ ^ 2 * D₂ = B23_perp ^ 2 / D₂ := by
        change (B23_perp / D₂) ^ 2 * D₂ = _
        have hD2ne : D₂ ≠ 0 := hD2_pos.ne'
        generalize B23_perp = x; generalize D₂ = d at hD2ne ⊢
        field_simp [hD2ne]
      change Q3_perp - B23_perp ^ 2 / D₂ = Q3_perp - μ₃₂ ^ 2 * D₂
      rw [hsq]
    have hle1 : μ₃₂ ^ 2 * D₂ ≤ (1 / 4 : ℝ) * D₂ := mul_le_mul_of_nonneg_right hμsq hD2_pos.le
    linarith only [hD3_eq, hle1, hQ3_ge]
  let c₁v : ℤ × ℤ × ℤ := cross3 w₂ w₃
  let c₂v : ℤ × ℤ × ℤ := cross3 w₃ v₁
  let c₃v : ℤ × ℤ × ℤ := cross3 v₁ w₂
  let φ : ℤ × ℤ × ℤ →+ ℤ × ℤ × ℤ := {
    toFun := fun p => (dot3 p c₁v, dot3 p c₂v, dot3 p c₃v)
    map_zero' := by simp [dot3]
    map_add' := fun x y => by ext <;> simp only [dot3, Prod.fst_add, Prod.snd_add] <;> ring
  }
  have hcramer : ∀ p : ℤ × ℤ × ℤ,
      let m := φ p
      p = (m.1 * v₁.1 + m.2.1 * w₂.1 + m.2.2 * w₃.1,
           m.1 * v₁.2.1 + m.2.1 * w₂.2.1 + m.2.2 * w₃.2.1,
           m.1 * v₁.2.2 + m.2.1 * w₂.2.2 + m.2.2 * w₃.2.2) := by
    intro p m
    have hcram_gen : ∀ u1 u2 u3 q : ℤ × ℤ × ℤ,
        dot3 q (cross3 u2 u3) * u1.1 + dot3 q (cross3 u3 u1) * u2.1 + dot3 q (cross3 u1 u2) * u3.1 = det3 u1 u2 u3 * q.1 ∧
        dot3 q (cross3 u2 u3) * u1.2.1 + dot3 q (cross3 u3 u1) * u2.2.1 + dot3 q (cross3 u1 u2) * u3.2.1 = det3 u1 u2 u3 * q.2.1 ∧
        dot3 q (cross3 u2 u3) * u1.2.2 + dot3 q (cross3 u3 u1) * u2.2.2 + dot3 q (cross3 u1 u2) * u3.2.2 = det3 u1 u2 u3 * q.2.2 := by
      intro u1 u2 u3 q; refine ⟨?_, ?_, ?_⟩ <;> dsimp only [dot3, cross3, det3] <;> ring
    obtain ⟨h1, h2, h3⟩ := hcram_gen v₁ w₂ w₃ p
    rw [hdet_w, one_mul] at h1 h2 h3; exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hx := hcramer x; have hy := hcramer y
    rw [hxy] at hx; exact hx.trans hy.symm
  have hGS_orth : ∀ p : ℤ × ℤ × ℤ,
      let m := φ p
      Q3 p = ((m.1 : ℝ) + μ₂₁ * (m.2.1 : ℝ) + μ₃₁ * (m.2.2 : ℝ)) ^ 2 * D₁ +
        ((m.2.1 : ℝ) + μ₃₂ * (m.2.2 : ℝ)) ^ 2 * D₂ + (m.2.2 : ℝ) ^ 2 * D₃ := by
    intro p m
    have hp := hcramer p
    have hp1 : (p.1 : ℝ) = (m.1 : ℝ) * (v₁.1 : ℝ) + (m.2.1 : ℝ) * (w₂.1 : ℝ) + (m.2.2 : ℝ) * (w₃.1 : ℝ) := by
      exact_mod_cast congrArg Prod.fst hp
    have hp2 : (p.2.1 : ℝ) = (m.1 : ℝ) * (v₁.2.1 : ℝ) + (m.2.1 : ℝ) * (w₂.2.1 : ℝ) + (m.2.2 : ℝ) * (w₃.2.1 : ℝ) := by
      exact_mod_cast congrArg (fun q => q.2.1) hp
    have hp3 : (p.2.2 : ℝ) = (m.1 : ℝ) * (v₁.2.2 : ℝ) + (m.2.1 : ℝ) * (w₂.2.2 : ℝ) + (m.2.2 : ℝ) * (w₃.2.2 : ℝ) := by
      exact_mod_cast congrArg (fun q => q.2.2) hp
    have hT1 : T1 p = (m.1 : ℝ) * T1 v₁ + (m.2.1 : ℝ) * T1 w₂ + (m.2.2 : ℝ) * T1 w₃ := by
      dsimp only [T1]; rw [hp1]; ring
    have hT2 : T2 p = (m.1 : ℝ) * T2 v₁ + (m.2.1 : ℝ) * T2 w₂ + (m.2.2 : ℝ) * T2 w₃ := by
      dsimp only [T2]; rw [hp2]; ring
    have hT3 : T3 p = (m.1 : ℝ) * T3 v₁ + (m.2.1 : ℝ) * T3 w₂ + (m.2.2 : ℝ) * T3 w₃ := by
      dsimp only [T3]; rw [hp1, hp2, hp3]; ring
    have hQp : Q3 p = (m.1 : ℝ) ^ 2 * Q3 v₁ + (m.2.1 : ℝ) ^ 2 * Q3 w₂ + (m.2.2 : ℝ) ^ 2 * Q3 w₃ +
        2 * (m.1 : ℝ) * (m.2.1 : ℝ) * B3 w₂ v₁ + 2 * (m.1 : ℝ) * (m.2.2 : ℝ) * B3 w₃ v₁ +
        2 * (m.2.1 : ℝ) * (m.2.2 : ℝ) * B3 w₂ w₃ := by
      change T1 p * T1 p + T2 p * T2 p + T3 p * T3 p =
        (m.1 : ℝ) ^ 2 * (T1 v₁ * T1 v₁ + T2 v₁ * T2 v₁ + T3 v₁ * T3 v₁) +
        (m.2.1 : ℝ) ^ 2 * (T1 w₂ * T1 w₂ + T2 w₂ * T2 w₂ + T3 w₂ * T3 w₂) +
        (m.2.2 : ℝ) ^ 2 * (T1 w₃ * T1 w₃ + T2 w₃ * T2 w₃ + T3 w₃ * T3 w₃) +
        2 * (m.1 : ℝ) * (m.2.1 : ℝ) * (T1 w₂ * T1 v₁ + T2 w₂ * T2 v₁ + T3 w₂ * T3 v₁) +
        2 * (m.1 : ℝ) * (m.2.2 : ℝ) * (T1 w₃ * T1 v₁ + T2 w₃ * T2 v₁ + T3 w₃ * T3 v₁) +
        2 * (m.2.1 : ℝ) * (m.2.2 : ℝ) * (T1 w₂ * T1 w₃ + T2 w₂ * T2 w₃ + T3 w₂ * T3 w₃)
      rw [hT1, hT2, hT3]
      generalize T1 v₁ = x1; generalize T2 v₁ = y1; generalize T3 v₁ = z1
      generalize T1 w₂ = x2; generalize T2 w₂ = y2; generalize T3 w₂ = z2
      generalize T1 w₃ = x3; generalize T2 w₃ = y3; generalize T3 w₃ = z3
      ring
    rw [hQp]
    exact gs_orth_expand (Q3 v₁) (Q3 w₂) (Q3 w₃) (B3 w₂ v₁) (B3 w₃ v₁) (B3 w₂ w₃)
      (m.1 : ℝ) (m.2.1 : ℝ) (m.2.2 : ℝ) hQ1_pos.ne' hD2_pos.ne'
  refine hermite_3d_from_gs hL1 hL2 hR hdet_w (show 0 < D₁ from hQ1_pos) hD2_pos hD3_pos hD123 hD1_le_D2 hD2_le_D3
    hμ21_le hμ31_le hμ32_le φ hφ_inj (fun _ => rfl) ?_
  intro p hp
  have horth := hGS_orth p
  dsimp only at horth ⊢
  rw [← horth]
  obtain ⟨h1, h2, h3⟩ := hS p hp
  dsimp only [Q3, B3, q3Bilin]
  have s1 : ((p.1 : ℝ) / L₁) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (pow_pos hL1 2)]; have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs] at this
  have s2 : ((p.2.1 : ℝ) / L₂) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (pow_pos hL2 2)]; have := pow_le_pow_left₀ (abs_nonneg _) h2 2; rwa [sq_abs] at this
  have s3 : (((p.2.2 : ℝ) - α₁ * (p.1 : ℝ) - α₂ * (p.2.1 : ℝ)) / R) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (pow_pos hR 2)]; have := pow_le_pow_left₀ (abs_nonneg _) h3 2; rwa [sq_abs] at this
  have eq1 : (p.1 : ℝ) / L₁ * ((p.1 : ℝ) / L₁) = ((p.1 : ℝ) / L₁) ^ 2 := (sq _).symm
  have eq2 : (p.2.1 : ℝ) / L₂ * ((p.2.1 : ℝ) / L₂) = ((p.2.1 : ℝ) / L₂) ^ 2 := (sq _).symm
  have eq3 : ((p.2.2 : ℝ) - α₁ * (p.1 : ℝ) - α₂ * (p.2.1 : ℝ)) / R *
      (((p.2.2 : ℝ) - α₁ * (p.1 : ℝ) - α₂ * (p.2.1 : ℝ)) / R) =
      (((p.2.2 : ℝ) - α₁ * (p.1 : ℝ) - α₂ * (p.2.1 : ℝ)) / R) ^ 2 := (sq _).symm
  rw [eq1, eq2, eq3]; linarith
/-- 3D→2D pigeonhole: any `NonAvg` set in `[0, N₁) × [0, N₂) × [0, N₃)` has a fixed-`z` slice
giving a 2D `NonAvg` set in `[0, N₁) × [0, N₂)` of size at least `|S| / N₃`. -/
private lemma pigeonhole_3d_to_2d {N₁ N₂ N₃ : ℕ} (hN3 : 1 ≤ N₃)
    {S : Finset (ℤ × ℤ × ℤ)} (hSna : NonAvg S)
    (hSbox : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < (N₁ : ℤ) ∧ 0 ≤ p.2.1 ∧ p.2.1 < (N₂ : ℤ) ∧
      0 ≤ p.2.2 ∧ p.2.2 < (N₃ : ℤ)) :
    ∃ T : Finset (ℤ × ℤ), NonAvg T ∧ (S.card : ℝ) ≤ (N₃ : ℝ) * (T.card : ℝ) ∧
      ∀ p ∈ T, 0 ≤ p.1 ∧ p.1 < (N₁ : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (N₂ : ℤ) := by
  classical
  let K : Finset ℤ := Finset.Icc 0 ((N₃ : ℤ) - 1)
  have hKne : K.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
  have hKcard : K.card = N₃ := by
    have := int_card_Icc 0 ((N₃ : ℤ) - 1) (by omega); dsimp only [K]; omega
  obtain ⟨k₀, hk₀, hk₀_max⟩ := Finset.exists_max_image K (fun k => (S.filter fun p => p.2.2 = k).card) hKne
  let Sk := S.filter fun p => p.2.2 = k₀
  have hsum : ∑ k ∈ K, (S.filter fun p => p.2.2 = k).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp
        have hb := hSbox p hp
        exact ⟨p.2.2, Finset.mem_Icc.mpr ⟨hb.2.2.2.2.1, by omega⟩, hp, rfl⟩
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hcard_le : S.card ≤ N₃ * Sk.card := by
    calc S.card = ∑ k ∈ K, (S.filter fun p => p.2.2 = k).card := hsum.symm
      _ ≤ ∑ _k ∈ K, Sk.card := Finset.sum_le_sum hk₀_max
      _ = K.card * Sk.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = N₃ * Sk.card := by rw [hKcard]
  let T : Finset (ℤ × ℤ) := Sk.image fun p => (p.1, p.2.1)
  let ψ : ℤ × ℤ →+ ℤ × ℤ × ℤ := {
    toFun := fun q => (q.1, q.2, 0)
    map_zero' := by simp
    map_add' := fun x y => by simp
  }
  have hψ_inj : Function.Injective ψ := fun x y h =>
    Prod.ext (congrArg (fun z : ℤ × ℤ × ℤ => z.1) h) (congrArg (fun z : ℤ × ℤ × ℤ => z.2.1) h)
  have hT_img : T.image (fun q => ((0 : ℤ), (0 : ℤ), k₀) + ψ q) = Sk := by
    ext p
    simp only [T, Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨p', hp', rfl⟩, rfl⟩
      have hk' : p'.2.2 = k₀ := (Finset.mem_filter.mp hp').2
      have heq : ((0 : ℤ), (0 : ℤ), k₀) + ψ (p'.1, p'.2.1) = p' := by
        dsimp only [ψ]; ext <;> simp [hk']
      rw [heq]; exact hp'
    · intro hp
      have hk' : p.2.2 = k₀ := (Finset.mem_filter.mp hp).2
      refine ⟨(p.1, p.2.1), ⟨p, hp, rfl⟩, ?_⟩
      dsimp only [ψ]; ext <;> simp [hk']
  have hTna : NonAvg T :=
    NonAvg.of_affine_inj ψ hψ_inj (0, 0, k₀) (hT_img.symm ▸ hSna.subset (Finset.filter_subset _ _))
  have hTcard : T.card = Sk.card := by
    rw [← hT_img, Finset.card_image_of_injective _ (fun x y h => hψ_inj (add_left_cancel h))]
  refine ⟨T, hTna, ?_, ?_⟩
  · rw [hTcard]; exact_mod_cast hcard_le
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hb := hSbox p (Finset.mem_filter.mp hp).1
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩

/-! #### Elementary 2D convex geometry (projection, Helly, balancing, extreme-point cap) -/
/-- Closest-point projection onto a nonempty compact convex set in `ℝ × ℝ`.
Also serves as strict separation when `a = (0, 0) ∉ K`. -/
private lemma proj_compact_convex_2d {K : Set (ℝ × ℝ)} (hcomp : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) {a : ℝ × ℝ} (ha : a ∉ K) :
    ∃ p ∈ K, (a.1 - p.1, a.2 - p.2) ≠ (0, 0) ∧
      ∀ q ∈ K, (a.1 - p.1) * (q.1 - p.1) + (a.2 - p.2) * (q.2 - p.2) ≤ 0 := by
  let f : ℝ × ℝ → ℝ := fun q => (q.1 - a.1) ^ 2 + (q.2 - a.2) ^ 2
  have hf_cont : Continuous f :=
    ((continuous_fst.sub continuous_const).pow 2).add ((continuous_snd.sub continuous_const).pow 2)
  obtain ⟨p, hpK, hp_min⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
  refine ⟨p, hpK, ?_, ?_⟩
  · intro h0
    have h1 : a.1 = p.1 := by linarith [congrArg Prod.fst h0]
    have h2 : a.2 = p.2 := by linarith [congrArg Prod.snd h0]
    exact ha (Prod.ext h1 h2 ▸ hpK)
  · intro q hqK
    by_contra hpos
    push Not at hpos
    set d : ℝ := (a.1 - p.1) * (q.1 - p.1) + (a.2 - p.2) * (q.2 - p.2)
    set M : ℝ := (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min 1 (d / M)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hM_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_dM : t ≤ d / M := min_le_right _ _
    have hqtK : (1 - t) • p + t • q ∈ K := hconv hpK hqK (by linarith) ht_pos.le (by ring)
    have hge : f p ≤ f ((1 - t) • p + t • q) := hp_min hqtK
    have hexp : f ((1 - t) • p + t • q) =
        f p - 2 * t * d + t ^ 2 * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
      dsimp only [f, d]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hsq_le : t ^ 2 * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) ≤ t * d := by
      have h1 : t * M ≤ d := (le_div_iff₀ hM_pos).mp ht_le_dM
      have h2 : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ M := by dsimp only [M]; linarith
      have h3 : t * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) ≤ d := by nlinarith only [h1, h2, ht_pos]
      nlinarith only [h3, ht_pos]
    nlinarith only [hge, hexp, hsq_le, ht_pos, hpos]
/-- Radon's theorem in `ℝ × ℝ`: any 4 points partition into two nonempty subsets whose convex hulls intersect. -/
private lemma radon_2d (x : Fin 4 → ℝ × ℝ) :
    ∃ (I J : Finset (Fin 4)) (c : Fin 4 → ℝ),
      Disjoint I J ∧ I.Nonempty ∧ J.Nonempty ∧
      (∀ i, 0 ≤ c i) ∧ (∑ i ∈ I, c i = 1) ∧ (∑ j ∈ J, c j = 1) ∧
      (∑ i ∈ I, c i • x i = ∑ j ∈ J, c j • x j) := by
  let v1 : ℝ × ℝ := (x 1 - x 0)
  let v2 : ℝ × ℝ := (x 2 - x 0)
  let v3 : ℝ × ℝ := (x 3 - x 0)
  have hlin : ∃ a1 a2 a3 : ℝ, (a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) ∧
      a1 * v1.1 + a2 * v2.1 + a3 * v3.1 = 0 ∧ a1 * v1.2 + a2 * v2.2 + a3 * v3.2 = 0 := by
    let d1 : ℝ := v2.1 * v3.2 - v2.2 * v3.1
    let d2 : ℝ := -(v1.1 * v3.2 - v1.2 * v3.1)
    let d3 : ℝ := v1.1 * v2.2 - v1.2 * v2.1
    by_cases hd : d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0
    · exact ⟨d1, d2, d3, hd, by dsimp only [d1, d2, d3]; ring, by dsimp only [d1, d2, d3]; ring⟩
    · push Not at hd
      obtain ⟨hd1, hd2, hd3⟩ := hd
      by_cases hv1 : v1.1 = 0 ∧ v1.2 = 0
      · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hv1.1], by simp [hv1.2]⟩
      · by_cases hv11 : v1.1 ≠ 0
        · refine ⟨-v2.1, v1.1, 0, Or.inr (Or.inl hv11), by ring, ?_⟩
          have : v1.1 * v2.2 = v1.2 * v2.1 := by dsimp only [d3] at hd3; linarith
          linarith
        · push Not at hv11
          have hv12 : v1.2 ≠ 0 := fun h => hv1 ⟨hv11, h⟩
          refine ⟨-v2.2, v1.2, 0, Or.inr (Or.inl hv12), ?_, by ring⟩
          have : v1.1 * v2.2 = v1.2 * v2.1 := by dsimp only [d3] at hd3; linarith
          linarith
  obtain ⟨a1, a2, a3, hne, hsum1, hsum2⟩ := hlin
  let t : Fin 4 → ℝ := fun k => match k.1 with
    | 0 => -(a1 + a2 + a3)
    | 1 => a1
    | 2 => a2
    | _ => a3
  have ht0 : t 0 = -(a1 + a2 + a3) := rfl
  have ht1 : t 1 = a1 := rfl
  have ht2 : t 2 = a2 := rfl
  have ht3 : t 3 = a3 := rfl
  have hsum_t : ∑ i : Fin 4, t i = 0 := by rw [Fin.sum_univ_four, ht0, ht1, ht2, ht3]; ring
  have hsum_x1 : ∑ i : Fin 4, t i * (x i).1 = 0 := by
    rw [Fin.sum_univ_four, ht0, ht1, ht2, ht3]
    dsimp only [v1, v2, v3, Prod.fst_sub] at hsum1; linarith
  have hsum_x2 : ∑ i : Fin 4, t i * (x i).2 = 0 := by
    rw [Fin.sum_univ_four, ht0, ht1, ht2, ht3]
    dsimp only [v1, v2, v3, Prod.snd_sub] at hsum2; linarith
  have ht_ne : ∃ i : Fin 4, t i ≠ 0 := by
    rcases hne with h1 | h2 | h3
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  let I : Finset (Fin 4) := Finset.univ.filter fun i => 0 < t i
  let J : Finset (Fin 4) := Finset.univ.filter fun i => ¬(0 < t i)
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]; intro i hi hj; exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  have hunion : I ∪ J = Finset.univ := by
    ext i; simp only [I, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hS_pos : 0 < ∑ i ∈ I, t i := by
    by_contra hle
    push Not at hle
    have hall_le : ∀ i : Fin 4, t i ≤ 0 := by
      intro i
      by_contra hgt
      push Not at hgt
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hsum_ge : t i ≤ ∑ j ∈ I, t j :=
        Finset.single_le_sum (fun j hj => (Finset.mem_filter.mp hj).2.le) hiI
      linarith
    obtain ⟨i₀, hi₀⟩ := ht_ne
    have hlt0 : t i₀ < 0 := lt_of_le_of_ne (hall_le i₀) hi₀
    have hsum_neg : ∑ i : Fin 4, t i < 0 := by
      have h1 := Finset.sum_lt_sum (fun i _ => hall_le i) ⟨i₀, Finset.mem_univ _, hlt0⟩
      simpa using h1
    linarith
  have hS_eq : ∑ j ∈ J, (-t j) = ∑ i ∈ I, t i := by
    have hsplit : ∑ i ∈ I, t i + ∑ j ∈ J, t j = 0 := by
      rw [← Finset.sum_union hdisj, hunion, hsum_t]
    rw [Finset.sum_neg_distrib]; linarith
  have hIne : I.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Finset.sum_empty] at hS_pos; linarith
  have hJne : J.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Finset.sum_empty] at hS_eq; linarith
  set S : ℝ := ∑ i ∈ I, t i
  let c : Fin 4 → ℝ := fun i => |t i| / S
  refine ⟨I, J, c, hdisj, hIne, hJne, fun i => by positivity, ?_, ?_, ?_⟩
  · have h1 : ∀ i ∈ I, c i = t i / S := fun i hi => by
      dsimp only [c]; rw [abs_of_pos (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, div_self hS_pos.ne']
  · have h1 : ∀ j ∈ J, c j = (-t j) / S := fun j hj => by
      dsimp only [c]
      have hle : t j ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
      rw [abs_of_nonpos hle]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, hS_eq, div_self hS_pos.ne']
  · have hcI : ∀ i ∈ I, c i = t i / S := fun i hi => by
      dsimp only [c]; rw [abs_of_pos (Finset.mem_filter.mp hi).2]
    have hcJ : ∀ j ∈ J, c j = (-t j) / S := fun j hj => by
      dsimp only [c]; rw [abs_of_nonpos (not_lt.mp (Finset.mem_filter.mp hj).2)]
    apply Prod.ext
    · rw [Prod.fst_sum, Prod.fst_sum]
      simp only [Prod.smul_fst, smul_eq_mul]
      have hL : ∑ i ∈ I, c i * (x i).1 = (∑ i ∈ I, t i * (x i).1) / S := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [hcI i hi]), Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      have hR : ∑ j ∈ J, c j * (x j).1 = -(∑ j ∈ J, t j * (x j).1) / S := by
        rw [Finset.sum_congr rfl (fun j hj => by rw [hcJ j hj]), ← Finset.sum_neg_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _; ring
      have hsplit : ∑ i ∈ I, t i * (x i).1 + ∑ j ∈ J, t j * (x j).1 = 0 := by
        rw [← Finset.sum_union hdisj, hunion, hsum_x1]
      rw [hL, hR]; congr 1; linarith
    · rw [Prod.snd_sum, Prod.snd_sum]
      simp only [Prod.smul_snd, smul_eq_mul]
      have hL : ∑ i ∈ I, c i * (x i).2 = (∑ i ∈ I, t i * (x i).2) / S := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [hcI i hi]), Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      have hR : ∑ j ∈ J, c j * (x j).2 = -(∑ j ∈ J, t j * (x j).2) / S := by
        rw [Finset.sum_congr rfl (fun j hj => by rw [hcJ j hj]), ← Finset.sum_neg_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _; ring
      have hsplit : ∑ i ∈ I, t i * (x i).2 + ∑ j ∈ J, t j * (x j).2 = 0 := by
        rw [← Finset.sum_union hdisj, hunion, hsum_x2]
      rw [hL, hR]; congr 1; linarith
/-- Helly's theorem in `ℝ × ℝ`: a finite family of convex sets has nonempty intersection if every
subfamily of size at most 3 has nonempty intersection. -/
private lemma helly_2d {ι : Type*} [DecidableEq ι] (F : Finset ι) (C : ι → Set (ℝ × ℝ))
    (hconv : ∀ i ∈ F, Convex ℝ (C i))
    (h3 : ∀ s ⊆ F, s.card ≤ 3 → (⋂ i ∈ s, C i).Nonempty) :
    (⋂ i ∈ F, C i).Nonempty := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hle3 : F.card ≤ 3
    · exact h3 F (Finset.Subset.refl _) hle3
    · push Not at hle3
      have hne0 : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne0
      have hne1 : (F.erase i₀).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀]; omega)
      obtain ⟨i₁, hi₁'⟩ := hne1
      have hi₁ : i₁ ∈ F := Finset.mem_of_mem_erase hi₁'
      have h01 : i₁ ≠ i₀ := Finset.ne_of_mem_erase hi₁'
      have hne2 : ((F.erase i₀).erase i₁).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₁', Finset.card_erase_of_mem hi₀]; omega)
      obtain ⟨i₂, hi₂'⟩ := hne2
      have hi₂ : i₂ ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₂')
      have h12 : i₂ ≠ i₁ := Finset.ne_of_mem_erase hi₂'
      have h02 : i₂ ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi₂')
      have hne3 : (((F.erase i₀).erase i₁).erase i₂).Nonempty :=
        Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hi₂', Finset.card_erase_of_mem hi₁', Finset.card_erase_of_mem hi₀]; omega)
      obtain ⟨i₃, hi₃'⟩ := hne3
      have hi₃ : i₃ ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃'))
      have h23 : i₃ ≠ i₂ := Finset.ne_of_mem_erase hi₃'
      have h13 : i₃ ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi₃')
      have h03 : i₃ ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃'))
      let idx : Fin 4 → ι := fun k => match k.1 with | 0 => i₀ | 1 => i₁ | 2 => i₂ | _ => i₃
      have hidx_mem : ∀ k : Fin 4, idx k ∈ F := by
        intro ⟨k, hk⟩
        match k with
        | 0 => exact hi₀
        | 1 => exact hi₁
        | 2 => exact hi₂
        | 3 => exact hi₃
        | k + 4 => omega
      have hidx_inj : Function.Injective idx := by
        intro ⟨a, ha⟩ ⟨b, hb⟩ heq
        apply Fin.ext
        match a, b with
        | 0, 0 => rfl
        | 1, 1 => rfl
        | 2, 2 => rfl
        | 3, 3 => rfl
        | 0, 1 => exact absurd heq.symm h01
        | 0, 2 => exact absurd heq.symm h02
        | 0, 3 => exact absurd heq.symm h03
        | 1, 0 => exact absurd heq h01
        | 1, 2 => exact absurd heq.symm h12
        | 1, 3 => exact absurd heq.symm h13
        | 2, 0 => exact absurd heq h02
        | 2, 1 => exact absurd heq h12
        | 2, 3 => exact absurd heq.symm h23
        | 3, 0 => exact absurd heq h03
        | 3, 1 => exact absurd heq h13
        | 3, 2 => exact absurd heq h23
        | a + 4, _ => omega
        | _, b + 4 => omega
      have hpt : ∀ k : Fin 4, (⋂ i ∈ F.erase (idx k), C i).Nonempty := fun k =>
        ih (F.erase (idx k)).card (by rw [Finset.card_erase_of_mem (hidx_mem k), hn]; omega)
          (F.erase (idx k)) (fun i hi => hconv i (Finset.mem_of_mem_erase hi))
          (fun s hs hs3 => h3 s (Finset.Subset.trans hs (Finset.erase_subset _ _)) hs3) rfl
      let x : Fin 4 → ℝ × ℝ := fun k => (hpt k).choose
      have hx_mem : ∀ k : Fin 4, ∀ j ∈ F, j ≠ idx k → x k ∈ C j := fun k j hj hne => by
        have hmem := (hpt k).choose_spec
        simp only [Set.mem_iInter] at hmem; exact hmem j (Finset.mem_erase.mpr ⟨hne, hj⟩)
      obtain ⟨I, J, c, hdisj, _, _, hc_nn, hsumI, hsumJ, hrad⟩ := radon_2d x
      refine ⟨∑ k ∈ I, c k • x k, ?_⟩
      simp only [Set.mem_iInter]
      intro j hj
      by_cases hjI : ∀ k ∈ I, j ≠ idx k
      · exact (hconv j hj).sum_mem (fun k _ => hc_nn k) hsumI (fun k hk => hx_mem k j hj (hjI k hk))
      · push Not at hjI
        obtain ⟨k₀, hk₀I, rfl⟩ := hjI
        rw [hrad]
        apply (hconv (idx k₀) hj).sum_mem (fun k _ => hc_nn k) hsumJ
        intro k hkJ
        have hne : idx k₀ ≠ idx k := fun h =>
          Finset.disjoint_left.mp hdisj hk₀I (hidx_inj h ▸ hkJ)
        exact hx_mem k (idx k₀) hj hne
private lemma strip_coord_bound {u1 u2 L1 L2 η Mu a1 a2 p1 p2 : ℝ}
    (hη : 0 < η) (hu2 : u2 ≠ 0) (hMu : Mu ≤ 2 * |u2| * L2)
    (hp1 : 0 ≤ p1 ∧ p1 ≤ L1) (ha1 : 0 ≤ a1 ∧ a1 ≤ L1)
    (hstrip1 : -η * Mu ≤ u1 * (p1 - a1) + u2 * (p2 - a2))
    (hstrip2 : u1 * (p1 - a1) + u2 * (p2 - a2) ≤ 0) :
    |p1 - a1| ≤ L1 ∧
    |p2 - (a2 - η * Mu / (2 * u2)) - (-u1 / u2) * (p1 - a1)| ≤ η * L2 := by
  have hu2_pos : 0 < |u2| := abs_pos.mpr hu2
  constructor
  · rw [abs_le]; constructor <;> linarith
  · have heq : p2 - (a2 - η * Mu / (2 * u2)) - (-u1 / u2) * (p1 - a1) =
        (u1 * (p1 - a1) + u2 * (p2 - a2) + η * Mu / 2) / u2 := by
      field_simp [hu2]; ring
    rw [heq, abs_div]
    have hnum : |u1 * (p1 - a1) + u2 * (p2 - a2) + η * Mu / 2| ≤ η * Mu / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hB : η * Mu / (2 * |u2|) ≤ η * L2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hMu, hη]
    calc |u1 * (p1 - a1) + u2 * (p2 - a2) + η * Mu / 2| / |u2|
        ≤ (η * Mu / 2) / |u2| := div_le_div_of_nonneg_right hnum hu2_pos.le
      _ = η * Mu / (2 * |u2|) := by ring
      _ ≤ η * L2 := hB
/-- 2D balancing dichotomy for `A ⊆ [0, L₁) × [0, L₂)`: either balanced weights exist at some `a₀ ∈ A`,
or `δ |A|` points lie in a thin parallelogram strip of area `≤ η L₁ L₂`, or every point of `A` is `2δ`-extreme. -/
private lemma balancing_or_strip_or_extreme_2d {L₁ L₂ : ℕ} (hL1 : 1 ≤ L₁) (hL2 : 1 ≤ L₂)
    {A : Finset (ℤ × ℤ)}
    (hAbox : ∀ p ∈ A, 0 ≤ p.1 ∧ p.1 < (L₁ : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (L₂ : ℤ))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hc₀_le : δ * η / 4 ≤ 1 / 4) :
    let c₀ : ℝ := δ * η / 4
    (∃ a₀ ∈ A, ∃ p : ℤ × ℤ → ℝ,
      (∀ x ∈ A.erase a₀, c₀ ≤ p x ∧ p x ≤ 1 / 4) ∧
      ∑ x ∈ A.erase a₀, p x * ((x.1 : ℝ) - (a₀.1 : ℝ)) = 0 ∧
      ∑ x ∈ A.erase a₀, p x * ((x.2 : ℝ) - (a₀.2 : ℝ)) = 0) ∨
    (∃ S ⊆ A, δ * (A.card : ℝ) ≤ (S.card : ℝ) ∧
      ∃ (sw : Bool) (A' B' α x₀ y₀ : ℝ), 0 < A' ∧ 0 < B' ∧
        A' * B' ≤ η * (L₁ : ℝ) * (L₂ : ℝ) ∧
        ∀ p ∈ S, let q := if sw then (p.2, p.1) else p
          |(q.1 : ℝ) - x₀| ≤ A' ∧ |(q.2 : ℝ) - y₀ - α * ((q.1 : ℝ) - x₀)| ≤ B') ∨
    (∀ a ∈ A, ∃ u : ℝ × ℝ, u ≠ (0, 0) ∧
      ((A.filter fun x => 0 < u.1 * ((x.1 : ℝ) - (a.1 : ℝ)) + u.2 * ((x.2 : ℝ) - (a.2 : ℝ))).card : ℝ) <
        2 * δ * (A.card : ℝ)) := by
  classical
  intro c₀
  by_cases hall_ext : ∀ a ∈ A, ∃ u : ℝ × ℝ, u ≠ (0, 0) ∧
      ((A.filter fun x => 0 < u.1 * ((x.1 : ℝ) - (a.1 : ℝ)) + u.2 * ((x.2 : ℝ) - (a.2 : ℝ))).card : ℝ) <
        2 * δ * (A.card : ℝ)
  · exact Or.inr (Or.inr hall_ext)
  · push Not at hall_ext
    obtain ⟨a₀, ha₀A, hnot_ext⟩ := hall_ext
    let idx := {x : ℤ × ℤ // x ∈ A.erase a₀}
    let dom : Set (idx → ℝ) := Set.univ.pi fun _ => Set.Icc c₀ (1 / 4)
    have hdom_comp : IsCompact dom := isCompact_univ_pi fun _ => isCompact_Icc
    have hdom_conv : Convex ℝ dom := convex_pi fun _ _ => convex_Icc _ _
    have hdom_ne : dom.Nonempty := ⟨fun _ => c₀, fun _ _ => ⟨le_refl _, hc₀_le⟩⟩
    let Φ : (idx → ℝ) →ₗ[ℝ] ℝ × ℝ := {
      toFun := fun w => (∑ i : idx, w i * ((i.1.1 : ℝ) - (a₀.1 : ℝ)),
                         ∑ i : idx, w i * ((i.1.2 : ℝ) - (a₀.2 : ℝ)))
      map_add' := fun w₁ w₂ => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, Finset.mul_sum]
    }
    have hΦ_cont : Continuous Φ :=
      Continuous.prodMk
        (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
        (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
    let W : Set (ℝ × ℝ) := Φ '' dom
    by_cases h0W : ((0 : ℝ), (0 : ℝ)) ∈ W
    · left
      obtain ⟨w, hw_dom, hw_eq⟩ := h0W
      let p : ℤ × ℤ → ℝ := fun x => if hx : x ∈ A.erase a₀ then w ⟨x, hx⟩ else c₀
      refine ⟨a₀, ha₀A, p, ?_, ?_, ?_⟩
      · intro x hx
        have hmem := Set.mem_Icc.mp (hw_dom ⟨x, hx⟩ (Set.mem_univ _))
        simpa only [p, hx, ↓reduceDIte] using hmem
      · have h1 := congrArg Prod.fst hw_eq
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h1; rw [← h1]
        rw [← Finset.sum_attach (A.erase a₀) (fun x => p x * ((x.1 : ℝ) - (a₀.1 : ℝ)))]
        apply Finset.sum_congr rfl
        intro i _; simp only [p, i.2, ↓reduceDIte]
      · have h2 := congrArg Prod.snd hw_eq
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h2; rw [← h2]
        rw [← Finset.sum_attach (A.erase a₀) (fun x => p x * ((x.2 : ℝ) - (a₀.2 : ℝ)))]
        apply Finset.sum_congr rfl
        intro i _; simp only [p, i.2, ↓reduceDIte]
    · right; left
      obtain ⟨pstar, hpstarW, hne0, hsep⟩ := proj_compact_convex_2d
        (hdom_comp.image hΦ_cont) (hdom_ne.image Φ) (hdom_conv.linear_image Φ) h0W
      let u : ℝ × ℝ := pstar
      have hu_ne : u ≠ (0, 0) := by
        intro h0; apply hne0; ext <;> simp [u, h0]
      have hu_pos : ∀ w ∈ dom, 0 < u.1 * (Φ w).1 + u.2 * (Φ w).2 := by
        intro w hw
        have h1 := hsep (Φ w) ⟨w, hw, rfl⟩
        have hnorm : 0 < u.1 ^ 2 + u.2 ^ 2 := by
          by_cases h1' : u.1 ≠ 0
          · positivity
          · push Not at h1'
            have h2' : u.2 ≠ 0 := fun h2' => hu_ne (Prod.ext h1' h2')
            rw [h1']; positivity
        dsimp only [u] at hnorm ⊢; linarith
      let dot_u : ℤ × ℤ → ℝ := fun x => u.1 * ((x.1 : ℝ) - (a₀.1 : ℝ)) + u.2 * ((x.2 : ℝ) - (a₀.2 : ℝ))
      let w0 : idx → ℝ := fun i => if dot_u i.1 < 0 then 1 / 4 else c₀
      have hw0_dom : w0 ∈ dom := fun i _ => by
        dsimp only [w0]; split_ifs
        · exact ⟨hc₀_le, le_refl _⟩
        · exact ⟨le_refl _, hc₀_le⟩
      have hstrict := hu_pos w0 hw0_dom
      have hdot_sum : u.1 * (Φ w0).1 + u.2 * (Φ w0).2 = ∑ x ∈ A.erase a₀, (if dot_u x < 0 then (1 / 4 : ℝ) else c₀) * dot_u x := by
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, w0, dot_u]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [← Finset.sum_attach (A.erase a₀) (fun x => (if u.1 * ((x.1 : ℝ) - (a₀.1 : ℝ)) + u.2 * ((x.2 : ℝ) - (a₀.2 : ℝ)) < 0 then (1 / 4 : ℝ) else c₀) *
          (u.1 * ((x.1 : ℝ) - (a₀.1 : ℝ)) + u.2 * ((x.2 : ℝ) - (a₀.2 : ℝ))))]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hdot_sum] at hstrict
      have hpos_ge : 2 * δ * (A.card : ℝ) ≤ ((A.filter fun x => 0 < dot_u x).card : ℝ) := hnot_ext u hu_ne
      have hAne : A.Nonempty := ⟨a₀, ha₀A⟩
      have hpos_ne : (A.filter fun x => 0 < dot_u x).Nonempty := by
        apply Finset.card_pos.mp
        have hm_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
        have : (0 : ℝ) < ((A.filter fun x => 0 < dot_u x).card : ℝ) := by nlinarith only [hpos_ge, hδ, hm_pos]
        exact_mod_cast this
      obtain ⟨y_max, hy_mem, hy_max⟩ := Finset.exists_max_image A dot_u hAne
      set M_u : ℝ := dot_u y_max
      have hMu_pos : 0 < M_u := by
        obtain ⟨y₀, hy₀⟩ := hpos_ne
        have h1 := (Finset.mem_filter.mp hy₀).2
        have h2 := hy_max y₀ (Finset.mem_filter.mp hy₀).1
        linarith
      let Aneg := (A.erase a₀).filter fun x => dot_u x < 0
      let Anon := (A.erase a₀).filter fun x => ¬(dot_u x < 0)
      have hdisj_pn : Disjoint Aneg Anon := by
        rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion_pn : Aneg ∪ Anon = A.erase a₀ := by
        ext x; simp only [Aneg, Anon, Finset.mem_union, Finset.mem_filter]; tauto
      have hsplit_sum : ∑ x ∈ A.erase a₀, (if dot_u x < 0 then (1 / 4 : ℝ) else c₀) * dot_u x =
          (1 / 4 : ℝ) * ∑ x ∈ Aneg, dot_u x + c₀ * ∑ x ∈ Anon, dot_u x := by
        rw [← hunion_pn, Finset.sum_union hdisj_pn, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro x hx
          have hlt := (Finset.mem_filter.mp hx).2; simp only [hlt, ↓reduceIte]
        · apply Finset.sum_congr rfl; intro x hx
          have hnlt := (Finset.mem_filter.mp hx).2; simp only [hnlt, ↓reduceIte]
      rw [hsplit_sum] at hstrict
      let Atail := A.filter fun x => dot_u x < -η * M_u
      have htail_sub : Atail ⊆ Aneg := by
        intro x hx
        have hx1 := Finset.mem_filter.mp hx
        have hlt0 : dot_u x < 0 := by nlinarith only [hx1.2, hη, hMu_pos]
        have hne_a0 : x ≠ a₀ := by
          intro h; rw [h] at hlt0; dsimp only [dot_u] at hlt0; linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_a0, hx1.1⟩, hlt0⟩
      have htail_lb : (Atail.card : ℝ) * (η * M_u) ≤ ∑ x ∈ Aneg, (-dot_u x) := by
        calc (Atail.card : ℝ) * (η * M_u) = ∑ _x ∈ Atail, (η * M_u) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ Atail, (-dot_u x) := Finset.sum_le_sum fun x hx => by linarith [(Finset.mem_filter.mp hx).2]
          _ ≤ ∑ x ∈ Aneg, (-dot_u x) := Finset.sum_le_sum_of_subset_of_nonneg htail_sub fun x hx _ => by
              linarith [(Finset.mem_filter.mp hx).2]
      have hnon_ub : ∑ x ∈ Anon, dot_u x ≤ (A.card : ℝ) * M_u := by
        calc ∑ x ∈ Anon, dot_u x ≤ ∑ _x ∈ Anon, M_u :=
              Finset.sum_le_sum fun x hx => hy_max x (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)
          _ = (Anon.card : ℝ) * M_u := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A.card : ℝ) * M_u := mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset _ _))) hMu_pos.le
      have htail_card : (Atail.card : ℝ) < δ * (A.card : ℝ) := by
        have hneg_eq : ∑ x ∈ Aneg, (-dot_u x) = -(∑ x ∈ Aneg, dot_u x) := Finset.sum_neg_distrib dot_u
        have h1 : (1 / 4 : ℝ) * ((Atail.card : ℝ) * (η * M_u)) < c₀ * ((A.card : ℝ) * M_u) := by
          have hc0_nn : 0 ≤ c₀ := div_nonneg (mul_nonneg hδ.le hη.le) (by norm_num)
          have : c₀ * ∑ x ∈ Anon, dot_u x ≤ c₀ * ((A.card : ℝ) * M_u) := mul_le_mul_of_nonneg_left hnon_ub hc0_nn
          linarith
        have heq1 : (1 / 4 : ℝ) * ((Atail.card : ℝ) * (η * M_u)) = (Atail.card : ℝ) * (η * M_u / 4) := by ring
        have heq2 : c₀ * ((A.card : ℝ) * M_u) = (δ * (A.card : ℝ)) * (η * M_u / 4) := by dsimp only [c₀]; ring
        rw [heq1, heq2] at h1
        exact lt_of_mul_lt_mul_right h1 (div_nonneg (mul_nonneg hη.le hMu_pos.le) (by norm_num))
      have hneg_ge : 2 * δ * (A.card : ℝ) ≤ ((A.filter fun x => dot_u x < 0).card : ℝ) := by
        have hmu_ne : (-u.1, -u.2) ≠ (0, 0) := by
          intro h0; apply hu_ne; ext <;> linarith [congrArg Prod.fst h0, congrArg Prod.snd h0]
        have h := hnot_ext (-u.1, -u.2) hmu_ne
        have heq_f : (A.filter fun x => 0 < (-u.1) * ((x.1 : ℝ) - (a₀.1 : ℝ)) + (-u.2) * ((x.2 : ℝ) - (a₀.2 : ℝ))) =
            (A.filter fun x => dot_u x < 0) := by
          ext x; simp only [Finset.mem_filter, dot_u]; constructor <;> (rintro ⟨hx, hlt⟩; exact ⟨hx, by linarith⟩)
        rwa [heq_f] at h
      let S := A.filter fun x => -η * M_u ≤ dot_u x ∧ dot_u x ≤ 0
      have hS_card : δ * (A.card : ℝ) ≤ (S.card : ℝ) := by
        have hsub_u : (A.filter fun x => dot_u x < 0) ⊆ Atail ∪ S := by
          intro x hx
          obtain ⟨hxA, hlt⟩ := Finset.mem_filter.mp hx
          by_cases ht : dot_u x < -η * M_u
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, ht⟩)
          · push Not at ht
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, ht, hlt.le⟩)
        have hcu := le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le Atail S)
        have hcuR : ((A.filter fun x => dot_u x < 0).card : ℝ) ≤ (Atail.card : ℝ) + (S.card : ℝ) := by exact_mod_cast hcu
        linarith
      have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
      have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (by omega : 0 < L₂)
      have hMu_ub : M_u ≤ |u.1| * (L₁ : ℝ) + |u.2| * (L₂ : ℝ) := by
        have ha0b := hAbox a₀ ha₀A
        have hyb := hAbox y_max hy_mem
        have hd1 : |(y_max.1 : ℝ) - (a₀.1 : ℝ)| ≤ (L₁ : ℝ) := by
          rw [abs_le]
          have h1 : (0 : ℝ) ≤ (y_max.1 : ℝ) := by exact_mod_cast hyb.1
          have h2 : (y_max.1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hyb.2.1.le
          have h3 : (0 : ℝ) ≤ (a₀.1 : ℝ) := by exact_mod_cast ha0b.1
          have h4 : (a₀.1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast ha0b.2.1.le
          constructor <;> linarith
        have hd2 : |(y_max.2 : ℝ) - (a₀.2 : ℝ)| ≤ (L₂ : ℝ) := by
          rw [abs_le]
          have h1 : (0 : ℝ) ≤ (y_max.2 : ℝ) := by exact_mod_cast hyb.2.2.1
          have h2 : (y_max.2 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hyb.2.2.2.le
          have h3 : (0 : ℝ) ≤ (a₀.2 : ℝ) := by exact_mod_cast ha0b.2.2.1
          have h4 : (a₀.2 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast ha0b.2.2.2.le
          constructor <;> linarith
        calc M_u ≤ |M_u| := le_abs_self _
          _ ≤ |u.1 * ((y_max.1 : ℝ) - (a₀.1 : ℝ))| + |u.2 * ((y_max.2 : ℝ) - (a₀.2 : ℝ))| := abs_add_le _ _
          _ = |u.1| * |(y_max.1 : ℝ) - (a₀.1 : ℝ)| + |u.2| * |(y_max.2 : ℝ) - (a₀.2 : ℝ)| := by rw [abs_mul, abs_mul]
          _ ≤ |u.1| * (L₁ : ℝ) + |u.2| * (L₂ : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hd2 (abs_nonneg _))
      refine ⟨S, Finset.filter_subset _ _, hS_card, ?_⟩
      by_cases hcmp : |u.1| * (L₁ : ℝ) ≤ |u.2| * (L₂ : ℝ)
      · have hu2_ne : u.2 ≠ 0 := by
          intro h0; rw [h0, abs_zero, zero_mul] at hcmp
          have hu10 : |u.1| = 0 := by nlinarith only [hcmp, hL1_pos, abs_nonneg u.1]
          exact hu_ne (Prod.ext (abs_eq_zero.mp hu10) h0)
        refine ⟨false, (L₁ : ℝ), η * (L₂ : ℝ), -u.1 / u.2, (a₀.1 : ℝ), (a₀.2 : ℝ) - η * M_u / (2 * u.2),
          hL1_pos, mul_pos hη hL2_pos, le_of_eq (by ring), ?_⟩
        intro p hp
        have hpb := hAbox p (Finset.mem_filter.mp hp).1
        have ha0b := hAbox a₀ ha₀A
        have hstrip := (Finset.mem_filter.mp hp).2
        exact strip_coord_bound hη hu2_ne (by linarith [hMu_ub, hcmp])
          ⟨by exact_mod_cast hpb.1, by exact_mod_cast hpb.2.1.le⟩
          ⟨by exact_mod_cast ha0b.1, by exact_mod_cast ha0b.2.1.le⟩ hstrip.1 hstrip.2
      · push Not at hcmp
        have hu1_ne : u.1 ≠ 0 := by
          intro h0; rw [h0, abs_zero, zero_mul] at hcmp; linarith [mul_nonneg (abs_nonneg u.2) hL2_pos.le]
        refine ⟨true, (L₂ : ℝ), η * (L₁ : ℝ), -u.2 / u.1, (a₀.2 : ℝ), (a₀.1 : ℝ) - η * M_u / (2 * u.1),
          hL2_pos, mul_pos hη hL1_pos, le_of_eq (by ring), ?_⟩
        intro p hp
        have hpb := hAbox p (Finset.mem_filter.mp hp).1
        have ha0b := hAbox a₀ ha₀A
        have hstrip := (Finset.mem_filter.mp hp).2
        have hst1 : -η * M_u ≤ u.2 * ((p.2 : ℝ) - (a₀.2 : ℝ)) + u.1 * ((p.1 : ℝ) - (a₀.1 : ℝ)) := by
          have := hstrip.1; dsimp only [dot_u] at this; linarith
        have hst2 : u.2 * ((p.2 : ℝ) - (a₀.2 : ℝ)) + u.1 * ((p.1 : ℝ) - (a₀.1 : ℝ)) ≤ 0 := by
          have := hstrip.2; dsimp only [dot_u] at this; linarith
        exact strip_coord_bound hη hu1_ne (by linarith [hMu_ub, hcmp])
          ⟨by exact_mod_cast hpb.2.2.1, by exact_mod_cast hpb.2.2.2.le⟩
          ⟨by exact_mod_cast ha0b.2.2.1, by exact_mod_cast ha0b.2.2.2.le⟩ hst1 hst2
private lemma exists_lex_sorted_list {α : Type*} [DecidableEq α] (F : Finset α) (f g : α → ℝ) :
    ∃ L : List α, L.Nodup ∧ L.length = F.card ∧ (∀ a, a ∈ L ↔ a ∈ F) ∧
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≤ j →
        f (L[i]) ≤ f (L[j]) ∧ (f (L[i]) = f (L[j]) → g (L[i]) ≤ g (L[j])) := by
  classical
  induction hn : F.card generalizing F with
  | zero =>
    have hemp : F = ∅ := Finset.card_eq_zero.mp hn
    refine ⟨[], List.nodup_nil, by simp, fun a => by simp [hemp], fun _ _ hi => by simp at hi⟩
  | succ n ih =>
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m0, hm0F, hm0_min⟩ := Finset.exists_min_image F f hFne
    let Fm := F.filter fun x => f x = f m0
    have hFm_ne : Fm.Nonempty := ⟨m0, Finset.mem_filter.mpr ⟨hm0F, rfl⟩⟩
    obtain ⟨m, hmFm, hm_min⟩ := Finset.exists_min_image Fm g hFm_ne
    have hmF : m ∈ F := (Finset.mem_filter.mp hmFm).1
    have hfm : f m = f m0 := (Finset.mem_filter.mp hmFm).2
    have hcard_er : (F.erase m).card = n := by rw [Finset.card_erase_of_mem hmF, hn]; omega
    obtain ⟨L', hL'nd, hL'len, hL'mem, hL'sort⟩ := ih (F.erase m) hcard_er
    have hm_not : m ∉ L' := fun h => (Finset.mem_erase.mp ((hL'mem m).mp h)).1 rfl
    refine ⟨m :: L', List.nodup_cons.mpr ⟨hm_not, hL'nd⟩, by simp [hL'len], ?_, ?_⟩
    · intro a
      rw [List.mem_cons, hL'mem, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun he => he ▸ hmF) (fun h' => h'.2),
        fun ha => if h : a = m then Or.inl h else Or.inr ⟨h, ha⟩⟩
    · intro i j hi hj hij
      rcases i with _ | i'
      · rcases j with _ | j'
        · exact ⟨le_refl _, fun _ => le_refl _⟩
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hj_mem : L'[j']'(Nat.lt_of_succ_lt_succ hj) ∈ F :=
            Finset.mem_of_mem_erase ((hL'mem _).mp (List.getElem_mem _))
          have hfle : f m ≤ f (L'[j']'(Nat.lt_of_succ_lt_succ hj)) := by
            rw [hfm]; exact hm0_min _ hj_mem
          refine ⟨hfle, fun hfeq => ?_⟩
          apply hm_min
          exact Finset.mem_filter.mpr ⟨hj_mem, hfeq.symm.trans hfm⟩
      · rcases j with _ | j'
        · omega
        · simp only [List.getElem_cons_succ]
          exact hL'sort i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.le_of_succ_le_succ hij)
private def flip1 (b : Bool) (x : ℝ) : ℝ := if b then 1 - x else x
private def sgnB (b : Bool) : ℝ := if b then -1 else 1
private lemma flip1_sub (b : Bool) (x y : ℝ) : flip1 b x - flip1 b y = sgnB b * (x - y) := by
  cases b <;> simp [flip1, sgnB]
private lemma flip1_invol (b : Bool) (x : ℝ) : flip1 b (flip1 b x) = x := by
  cases b <;> simp [flip1]
private lemma flip1_mem_Icc (b : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    flip1 b x ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp [flip1, Set.mem_Icc] at hx ⊢ <;> constructor <;> linarith
private lemma sgnB_sq (b : Bool) : sgnB b * sgnB b = 1 := by cases b <;> simp [sgnB]
private lemma abs_sgnB (b : Bool) : |sgnB b| = 1 := by cases b <;> simp [sgnB]
private noncomputable def isNegR (x : ℝ) : Bool := by
  classical exact decide (x < 0)
private lemma sgnB_isNegR_mul (x : ℝ) : sgnB (isNegR x) * x = |x| := by
  classical
  dsimp only [isNegR]
  by_cases h : x < 0
  · simp [sgnB, h, abs_of_neg h]
  · simp [sgnB, h, abs_of_nonneg (not_lt.mp h)]
/-- Constructs the compact convex floating body `K ⊆ [0, 1]²` disjoint from `ι(A)` such that
every convex set disjoint from `K` contains `< 6 δ |A|` normalized points of `A`. -/
private lemma extreme_2d_floating_body {L₁ L₂ : ℕ} (hL1 : 1 ≤ L₁) (hL2 : 1 ≤ L₂)
    {A : Finset (ℤ × ℤ)}
    (hAbox : ∀ p ∈ A, 0 ≤ p.1 ∧ p.1 < (L₁ : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (L₂ : ℤ))
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : 140 * δ ≤ 1) (hAne : A.Nonempty)
    (hno_line : ∀ u : ℝ × ℝ, u ≠ (0, 0) → ∀ c : ℝ,
      ((A.filter fun x => u.1 * (x.1 : ℝ) + u.2 * (x.2 : ℝ) = c).card : ℝ) < δ * (A.card : ℝ))
    (hext : ∀ a ∈ A, ∃ u : ℝ × ℝ, u ≠ (0, 0) ∧
      ((A.filter fun x => 0 < u.1 * ((x.1 : ℝ) - (a.1 : ℝ)) + u.2 * ((x.2 : ℝ) - (a.2 : ℝ))).card : ℝ) <
        2 * δ * (A.card : ℝ)) :
    let ι : ℤ × ℤ → ℝ × ℝ := fun p => ((p.1 : ℝ) / (L₁ : ℝ), (p.2 : ℝ) / (L₂ : ℝ))
    ∃ K : Set (ℝ × ℝ),
      K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      IsCompact K ∧ K.Nonempty ∧ Convex ℝ K ∧
      (∀ a ∈ A, ι a ∉ K) ∧
      (∀ U : Set (ℝ × ℝ), Convex ℝ U → Disjoint U K →
        ∀ T ⊆ A, (∀ x ∈ T, ι x ∈ U) → (T.card : ℝ) < 6 * δ * (A.card : ℝ)) := by
  classical
  intro ι
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (by omega : 0 < L₂)
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
  let sq01 : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hι_sq : ∀ p ∈ A, ι p ∈ sq01 := fun p hp => by
    have hb := hAbox p hp
    have h1 : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hb.1
    have h2 : (p.1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hb.2.1.le
    have h3 : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hb.2.2.1
    have h4 : (p.2 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hb.2.2.2.le
    exact ⟨⟨div_nonneg h1 hL1_pos.le, (div_le_one hL1_pos).mpr h2⟩,
      ⟨div_nonneg h3 hL2_pos.le, (div_le_one hL2_pos).mpr h4⟩⟩
  have hcut_ex : ∀ a ∈ A, ∃ (w : ℝ × ℝ) (c : ℝ),
      c < w.1 * (ι a).1 + w.2 * (ι a).2 ∧
      ((A.filter fun x => c < w.1 * (ι x).1 + w.2 * (ι x).2).card : ℝ) < 3 * δ * (A.card : ℝ) := by
    intro a ha
    obtain ⟨u, hu_ne, hu_lt⟩ := hext a ha
    let w : ℝ × ℝ := (u.1 * (L₁ : ℝ), u.2 * (L₂ : ℝ))
    let fdot : ℤ × ℤ → ℝ := fun x => w.1 * (ι x).1 + w.2 * (ι x).2
    have hdot_eq : ∀ x : ℤ × ℤ, fdot x = u.1 * (x.1 : ℝ) + u.2 * (x.2 : ℝ) := fun x => by
      dsimp only [fdot, w, ι]; field_simp [hL1_pos.ne', hL2_pos.ne']
    let Alo := A.filter fun x => fdot x < fdot a
    let vals : Finset ℝ := Alo.image fdot
    let ε : ℝ := if hne : Alo.Nonempty then (fdot a - vals.max' (hne.image fdot)) / 2 else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]; split_ifs with hne
      · obtain ⟨x0, hx0, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem vals (hne.image fdot))
        have hlt := (Finset.mem_filter.mp hx0).2
        linarith
      · norm_num
    let c : ℝ := fdot a - ε
    refine ⟨w, c, by dsimp only [c, fdot]; linarith, ?_⟩
    have hsub : (A.filter fun x => c < fdot x) ⊆
        (A.filter fun x => 0 < u.1 * ((x.1 : ℝ) - (a.1 : ℝ)) + u.2 * ((x.2 : ℝ) - (a.2 : ℝ))) ∪
        (A.filter fun x => u.1 * (x.1 : ℝ) + u.2 * (x.2 : ℝ) = u.1 * (a.1 : ℝ) + u.2 * (a.2 : ℝ)) := by
      intro x hx
      obtain ⟨hxA, hgt⟩ := Finset.mem_filter.mp hx
      have hge : fdot a ≤ fdot x := by
        by_contra hlt
        push Not at hlt
        have hxAlo : x ∈ Alo := Finset.mem_filter.mpr ⟨hxA, hlt⟩
        have hne : Alo.Nonempty := ⟨x, hxAlo⟩
        have hle_max : fdot x ≤ vals.max' (hne.image fdot) :=
          Finset.le_max' vals (fdot x) (Finset.mem_image_of_mem fdot hxAlo)
        have hε_eq : ε = (fdot a - vals.max' (hne.image fdot)) / 2 := by
          dsimp only [ε]; simp only [hne, ↓reduceDIte]
        dsimp only [c] at hgt; linarith
      rw [hdot_eq x, hdot_eq a] at hge
      rcases lt_or_eq_of_le hge with hlt' | heq'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, by linarith⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, heq'.symm⟩)
    have hcu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcuR : ((A.filter fun x => c < fdot x).card : ℝ) ≤
        ((A.filter fun x => 0 < u.1 * ((x.1 : ℝ) - (a.1 : ℝ)) + u.2 * ((x.2 : ℝ) - (a.2 : ℝ))).card : ℝ) +
        ((A.filter fun x => u.1 * (x.1 : ℝ) + u.2 * (x.2 : ℝ) = u.1 * (a.1 : ℝ) + u.2 * (a.2 : ℝ)).card : ℝ) := by
      exact_mod_cast hcu
    linarith [hno_line u hu_ne (u.1 * (a.1 : ℝ) + u.2 * (a.2 : ℝ))]
  let w_a : (ℤ × ℤ) → ℝ × ℝ := fun a => if h : a ∈ A then (hcut_ex a h).choose else (0, 0)
  let c_a : (ℤ × ℤ) → ℝ := fun a => if h : a ∈ A then (hcut_ex a h).choose_spec.choose else 0
  have hcut_gt : ∀ a ∈ A, c_a a < (w_a a).1 * (ι a).1 + (w_a a).2 * (ι a).2 := fun a ha => by
    dsimp only [w_a, c_a]; simp only [ha, ↓reduceDIte]; exact (hcut_ex a ha).choose_spec.choose_spec.1
  have hcut_card : ∀ a ∈ A, ((A.filter fun x => c_a a < (w_a a).1 * (ι x).1 + (w_a a).2 * (ι x).2).card : ℝ) <
      3 * δ * (A.card : ℝ) := fun a ha => by
    dsimp only [w_a, c_a]; simp only [ha, ↓reduceDIte]; exact (hcut_ex a ha).choose_spec.choose_spec.2
  let Ca : (ℤ × ℤ) → Set (ℝ × ℝ) := fun a => sq01 ∩ {q : ℝ × ℝ | (w_a a).1 * q.1 + (w_a a).2 * q.2 ≤ c_a a}
  let K : Set (ℝ × ℝ) := sq01 ∩ ⋂ a ∈ A, {q : ℝ × ℝ | (w_a a).1 * q.1 + (w_a a).2 * q.2 ≤ c_a a}
  have hsq_conv : Convex ℝ sq01 := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hsq_comp : IsCompact sq01 := isCompact_Icc.prod isCompact_Icc
  have hhs_conv : ∀ (w : ℝ × ℝ) (c : ℝ), Convex ℝ {q : ℝ × ℝ | w.1 * q.1 + w.2 * q.2 ≤ c} := by
    intro w c q1 hq1 q2 hq2 t1 t2 ht1 ht2 hsum
    change w.1 * q1.1 + w.2 * q1.2 ≤ c at hq1
    change w.1 * q2.1 + w.2 * q2.2 ≤ c at hq2
    change w.1 * (t1 * q1.1 + t2 * q2.1) + w.2 * (t1 * q1.2 + t2 * q2.2) ≤ c
    have h1 : t1 * (w.1 * q1.1 + w.2 * q1.2) ≤ t1 * c := mul_le_mul_of_nonneg_left hq1 ht1
    have h2 : t2 * (w.1 * q2.1 + w.2 * q2.2) ≤ t2 * c := mul_le_mul_of_nonneg_left hq2 ht2
    have hcomb : w.1 * (t1 * q1.1 + t2 * q2.1) + w.2 * (t1 * q1.2 + t2 * q2.2) =
        t1 * (w.1 * q1.1 + w.2 * q1.2) + t2 * (w.1 * q2.1 + w.2 * q2.2) := by ring
    have hc : t1 * c + t2 * c = c := by rw [← add_mul, hsum, one_mul]
    linarith
  have hCa_conv : ∀ a : ℤ × ℤ, Convex ℝ (Ca a) := fun a => hsq_conv.inter (hhs_conv _ _)
  have hK_conv : Convex ℝ K := hsq_conv.inter (convex_iInter fun a => convex_iInter fun _ => hhs_conv _ _)
  have hK_closed : IsClosed K := by
    apply (isClosed_Icc.prod isClosed_Icc).inter
    apply isClosed_biInter
    intro a _
    exact isClosed_le ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)) continuous_const
  have hK_comp : IsCompact K := hsq_comp.of_isClosed_subset hK_closed Set.inter_subset_left
  have h3_ne : ∀ s ⊆ A, s.card ≤ 3 → (⋂ a ∈ s, Ca a).Nonempty := by
    intro s hs hs3
    let bad := s.biUnion fun a => A.filter fun x => c_a a < (w_a a).1 * (ι x).1 + (w_a a).2 * (ι x).2
    have hbad_lt : (bad.card : ℝ) < (A.card : ℝ) := by
      have h1 : (bad.card : ℝ) ≤ ∑ a ∈ s, ((A.filter fun x => c_a a < (w_a a).1 * (ι x).1 + (w_a a).2 * (ι x).2).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∑ a ∈ s, ((A.filter fun x => c_a a < (w_a a).1 * (ι x).1 + (w_a a).2 * (ι x).2).card : ℝ) ≤
          (s.card : ℝ) * (3 * δ * (A.card : ℝ)) := by
        calc _ ≤ ∑ _a ∈ s, (3 * δ * (A.card : ℝ)) := Finset.sum_le_sum fun a ha => (hcut_card a (hs ha)).le
          _ = (s.card : ℝ) * (3 * δ * (A.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hs3R : (s.card : ℝ) ≤ 3 := by exact_mod_cast hs3
      have h3 : (s.card : ℝ) * (3 * δ * (A.card : ℝ)) ≤ 3 * (3 * δ * (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hs3R (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hδ.le) hm_pos.le)
      nlinarith only [h1, h2, h3, hδ_le, hm_pos]
    have hne_sdiff : (A \ bad).Nonempty := by
      apply Finset.card_pos.mp
      have hle : bad.card < A.card := by exact_mod_cast hbad_lt
      have hsub : bad ⊆ A := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
    obtain ⟨x, hx⟩ := hne_sdiff
    obtain ⟨hxA, hxnb⟩ := Finset.mem_sdiff.mp hx
    refine ⟨ι x, Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun has => ⟨hι_sq x hxA, ?_⟩⟩
    change (w_a a).1 * (ι x).1 + (w_a a).2 * (ι x).2 ≤ c_a a
    by_contra hgt
    push Not at hgt
    exact hxnb (Finset.mem_biUnion.mpr ⟨a, has, Finset.mem_filter.mpr ⟨hxA, hgt⟩⟩)
  have hK_ne : K.Nonempty := by
    obtain ⟨q, hq⟩ := helly_2d A Ca (fun a _ => hCa_conv a) h3_ne
    simp only [Set.mem_iInter] at hq
    obtain ⟨a0, ha0⟩ := hAne
    exact ⟨q, (hq a0 ha0).1, Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun ha => (hq a ha).2⟩
  have hA_notK : ∀ a ∈ A, ι a ∉ K := fun a ha hmem => by
    have hle : (w_a a).1 * (ι a).1 + (w_a a).2 * (ι a).2 ≤ c_a a :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hmem.2 a) ha
    linarith [hcut_gt a ha]
  have hopen_cap : ∀ (U : Set (ℝ × ℝ)), Convex ℝ U → Disjoint U K →
      ∀ T ⊆ A, (∀ x ∈ T, ι x ∈ U) → (T.card : ℝ) < 6 * δ * (A.card : ℝ) := by
    intro U hUconv hUdisj T hTA hTU
    have hTsub : T ⊆ A.filter fun x => ι x ∈ U := fun x hx => Finset.mem_filter.mpr ⟨hTA hx, hTU x hx⟩
    have hTle : (T.card : ℝ) ≤ ((A.filter fun x => ι x ∈ U).card : ℝ) := by exact_mod_cast Finset.card_le_card hTsub
    suffices ((A.filter fun x => ι x ∈ U).card : ℝ) < 6 * δ * (A.card : ℝ) by linarith
    let Fopt : Finset (Option (ℤ × ℤ)) := insert none (A.image some)
    let Copt : Option (ℤ × ℤ) → Set (ℝ × ℝ) := fun o => match o with
      | none => sq01 ∩ U
      | some a => Ca a
    have hemp : ¬ (⋂ o ∈ Fopt, Copt o).Nonempty := by
      rintro ⟨q, hq⟩
      simp only [Set.mem_iInter] at hq
      have hqn : q ∈ sq01 ∩ U := hq none (Finset.mem_insert_self _ _)
      have hqK : q ∈ K := ⟨hqn.1, Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun ha =>
        (hq (some a) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))).2⟩
      exact Set.disjoint_left.mp hUdisj hqn.2 hqK
    have hbad3 : ∃ s ⊆ Fopt, s.card ≤ 3 ∧ ¬ (⋂ o ∈ s, Copt o).Nonempty := by
      by_contra hall
      push Not at hall
      apply hemp
      apply helly_2d Fopt Copt
      · intro o _
        cases o with
        | none => exact hsq_conv.inter hUconv
        | some a => exact hCa_conv a
      · exact hall
    obtain ⟨s, hsF, hs3, hs_emp⟩ := hbad3
    let sA : Finset (ℤ × ℤ) := A.filter fun a => some a ∈ s
    have hsA_le2 : sA.card ≤ 2 := by
      have hnone_mem : none ∈ s := by
        by_contra hnn
        have hsA_card : sA.card = s.card := by
          apply Finset.card_bij (fun a _ => some a)
          · intro a ha; exact (Finset.mem_filter.mp ha).2
          · intro _ _ _ _ h; exact Option.some.inj h
          · intro o ho
            have hoF := hsF ho
            rcases Finset.mem_insert.mp hoF with rfl | himg
            · exact absurd ho hnn
            · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp himg
              exact ⟨a, Finset.mem_filter.mpr ⟨haA, ho⟩, rfl⟩
        obtain ⟨q, hq⟩ := h3_ne sA (Finset.filter_subset _ _) (by omega)
        apply hs_emp; refine ⟨q, Set.mem_iInter.mpr fun o => Set.mem_iInter.mpr fun ho => ?_⟩
        rcases Finset.mem_insert.mp (hsF ho) with rfl | himg
        · exact absurd ho hnn
        · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp himg
          exact Set.mem_iInter.mp (Set.mem_iInter.mp hq a) (Finset.mem_filter.mpr ⟨haA, ho⟩)
      have hsub_er : sA.image some ⊆ s.erase none := by
        intro o ho
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ho
        exact Finset.mem_erase.mpr ⟨by simp, (Finset.mem_filter.mp ha).2⟩
      have h1 := Finset.card_le_card hsub_er
      rw [Finset.card_image_of_injective _ (Option.some_injective (ℤ × ℤ)), Finset.card_erase_of_mem hnone_mem] at h1
      omega
    have hU_sub : (A.filter fun x => ι x ∈ U) ⊆
        sA.biUnion fun a => A.filter fun x => c_a a < (w_a a).1 * (ι x).1 + (w_a a).2 * (ι x).2 := by
      intro x hx
      obtain ⟨hxA, hxU⟩ := Finset.mem_filter.mp hx
      by_contra hnot
      apply hs_emp
      refine ⟨ι x, Set.mem_iInter.mpr fun o => Set.mem_iInter.mpr fun ho => ?_⟩
      rcases Finset.mem_insert.mp (hsF ho) with rfl | himg
      · exact ⟨hι_sq x hxA, hxU⟩
      · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp himg
        refine ⟨hι_sq x hxA, ?_⟩
        change (w_a a).1 * (ι x).1 + (w_a a).2 * (ι x).2 ≤ c_a a
        by_contra hgt; push Not at hgt
        exact hnot (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, ho⟩, Finset.mem_filter.mpr ⟨hxA, hgt⟩⟩)
    have hcard_le : ((A.filter fun x => ι x ∈ U).card : ℝ) ≤
        ∑ a ∈ sA, ((A.filter fun x => c_a a < (w_a a).1 * (ι x).1 + (w_a a).2 * (ι x).2).card : ℝ) := by
      have h1 := le_trans (Finset.card_le_card hU_sub) Finset.card_biUnion_le
      exact_mod_cast h1
    rcases sA.eq_empty_or_nonempty with hsAe | hsAne
    · rw [hsAe, Finset.sum_empty] at hcard_le; nlinarith only [hcard_le, hδ, hm_pos]
    · have hlt : ∑ a ∈ sA, ((A.filter fun x => c_a a < (w_a a).1 * (ι x).1 + (w_a a).2 * (ι x).2).card : ℝ) <
          (sA.card : ℝ) * (3 * δ * (A.card : ℝ)) := by
        calc _ < ∑ _a ∈ sA, (3 * δ * (A.card : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty hsAne fun a ha => hcut_card a (Finset.mem_filter.mp ha).1
          _ = (sA.card : ℝ) * (3 * δ * (A.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hsA2 : (sA.card : ℝ) ≤ 2 := by exact_mod_cast hsA_le2
      have hmul := mul_le_mul_of_nonneg_right hsA2 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hδ.le) hm_pos.le)
      linarith only [hcard_le, hlt, hmul]
  exact ⟨K, Set.inter_subset_left, hK_comp, hK_ne, hK_conv, hA_notK, hopen_cap⟩
/-- Extreme-point parallelogram cap in 2D: if `A ⊆ [0, L₁) × [0, L₂)` has no heavy line (`< δ |A|`)
and every point is `2δ`-extreme, then for `M ≤ 1 / (140 δ)` and `1 ≤ δ |A|`, some 2D
parallelogram of half-width product `≤ L₁ L₂ / M³` contains at least `3 δ |A|` points of `A`. -/
private lemma extreme_2d_parallelogram_cap {L₁ L₂ M : ℕ} (hL1 : 1 ≤ L₁) (hL2 : 1 ≤ L₂) (hM : 1 ≤ M)
    {A : Finset (ℤ × ℤ)}
    (hAbox : ∀ p ∈ A, 0 ≤ p.1 ∧ p.1 < (L₁ : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (L₂ : ℤ))
    {δ : ℝ} (hδ : 0 < δ) (hδ_M : (M : ℝ) ≤ 1 / (140 * δ))
    (hδm : 1 ≤ δ * (A.card : ℝ))
    (hno_line : ∀ u : ℝ × ℝ, u ≠ (0, 0) → ∀ c : ℝ,
      ((A.filter fun x => u.1 * (x.1 : ℝ) + u.2 * (x.2 : ℝ) = c).card : ℝ) < δ * (A.card : ℝ))
    (hext : ∀ a ∈ A, ∃ u : ℝ × ℝ, u ≠ (0, 0) ∧
      ((A.filter fun x => 0 < u.1 * ((x.1 : ℝ) - (a.1 : ℝ)) + u.2 * ((x.2 : ℝ) - (a.2 : ℝ))).card : ℝ) <
        2 * δ * (A.card : ℝ)) :
    ∃ S ⊆ A, 3 * δ * (A.card : ℝ) ≤ (S.card : ℝ) ∧
      ∃ (sw : Bool) (A' B' α x₀ y₀ : ℝ), 0 < A' ∧ 0 < B' ∧
        A' * B' ≤ (L₁ : ℝ) * (L₂ : ℝ) / (M : ℝ) ^ 3 ∧
        ∀ p ∈ S, let q := if sw then (p.2, p.1) else p
          |(q.1 : ℝ) - x₀| ≤ A' ∧ |(q.2 : ℝ) - y₀ - α * ((q.1 : ℝ) - x₀)| ≤ B' := by
  classical
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (by omega : 0 < L₂)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hm_pos : (0 : ℝ) < (A.card : ℝ) := by
    by_contra hle; push Not at hle
    have : δ * (A.card : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le hle
    linarith
  have hAne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hm_pos)
  have hδ_le : 140 * δ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : (1 : ℝ) ≤ 1 / (140 * δ) := le_trans h1 hδ_M
    rwa [le_div_iff₀ (by positivity), one_mul] at h2
  let ι : ℤ × ℤ → ℝ × ℝ := fun p => ((p.1 : ℝ) / (L₁ : ℝ), (p.2 : ℝ) / (L₂ : ℝ))
  obtain ⟨K, hK_sq, hK_comp, hK_ne, hK_conv, hA_notK, hopen_cap⟩ :=
    extreme_2d_floating_body hL1 hL2 hAbox hδ hδ_le hAne hno_line hext
  have hproj_ex : ∀ a ∈ A, ∃ p ∈ K, ((ι a).1 - p.1, (ι a).2 - p.2) ≠ (0, 0) ∧
      ∀ q ∈ K, ((ι a).1 - p.1) * (q.1 - p.1) + ((ι a).2 - p.2) * (q.2 - p.2) ≤ 0 :=
    fun a ha => proj_compact_convex_2d hK_comp hK_ne hK_conv (hA_notK a ha)
  let pa : ℤ × ℤ → ℝ × ℝ := fun a => if h : a ∈ A then (hproj_ex a h).choose else (0, 0)
  have hpa_K : ∀ a ∈ A, pa a ∈ K := fun a ha => by
    dsimp only [pa]; simp only [ha, ↓reduceDIte]; exact (hproj_ex a ha).choose_spec.1
  have hpa_ne : ∀ a ∈ A, ((ι a).1 - (pa a).1, (ι a).2 - (pa a).2) ≠ (0, 0) := fun a ha => by
    dsimp only [pa]; simp only [ha, ↓reduceDIte]; exact (hproj_ex a ha).choose_spec.2.1
  have hpa_norm : ∀ a ∈ A, ∀ q ∈ K,
      ((ι a).1 - (pa a).1) * (q.1 - (pa a).1) + ((ι a).2 - (pa a).2) * (q.2 - (pa a).2) ≤ 0 := fun a ha => by
    dsimp only [pa]; simp only [ha, ↓reduceDIte]; exact (hproj_ex a ha).choose_spec.2.2
  let octMap : (Bool × Bool × Bool) → ℝ × ℝ → ℝ × ℝ := fun g q =>
    let q' := (flip1 g.1 q.1, flip1 g.2.1 q.2)
    if g.2.2 then (q'.2, q'.1) else q'
  let octOf : ℤ × ℤ → Bool × Bool × Bool := fun a =>
    let n1 := (ι a).1 - (pa a).1
    let n2 := (ι a).2 - (pa a).2
    (isNegR n1, isNegR n2, isNegR (|n2| - |n1|))
  obtain ⟨g₀, _, hg₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Bool × Bool × Bool))
    (fun g => (A.filter fun a => octOf a = g).card) ⟨(false, false, false), Finset.mem_univ _⟩
  let A₁ : Finset (ℤ × ℤ) := A.filter fun a => octOf a = g₀
  have hA₁_card : (A.card : ℝ) / 8 ≤ (A₁.card : ℝ) := by
    have hsum : ∑ g : Bool × Bool × Bool, (A.filter fun a => octOf a = g).card = A.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => ⟨octOf a, ha, rfl⟩⟩
      · intro g1 _ g2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro a h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hle : A.card ≤ 8 * A₁.card := by
      calc A.card = ∑ g : Bool × Bool × Bool, (A.filter fun a => octOf a = g).card := hsum.symm
        _ ≤ ∑ _g : Bool × Bool × Bool, A₁.card := Finset.sum_le_sum fun g _ => hg₀_max g (Finset.mem_univ g)
        _ = 8 * A₁.card := by rw [Finset.sum_const, smul_eq_mul]; rfl
    have hleR : (A.card : ℝ) ≤ 8 * (A₁.card : ℝ) := by exact_mod_cast hle
    linarith
  let zf : ℤ × ℤ → ℝ × ℝ := fun a => octMap g₀ (ι a)
  let pf : ℤ × ℤ → ℝ × ℝ := fun a => octMap g₀ (pa a)
  let nf : ℤ × ℤ → ℝ × ℝ := fun a => ((zf a).1 - (pf a).1, (zf a).2 - (pf a).2)
  let sf : ℤ × ℤ → ℝ := fun a => -(nf a).1 / (nf a).2
  have hoct_dot : ∀ q1 q2 r1 r2 : ℝ × ℝ,
      ((octMap g₀ q1).1 - (octMap g₀ q2).1) * ((octMap g₀ r1).1 - (octMap g₀ r2).1) +
        ((octMap g₀ q1).2 - (octMap g₀ q2).2) * ((octMap g₀ r1).2 - (octMap g₀ r2).2) =
      (q1.1 - q2.1) * (r1.1 - r2.1) + (q1.2 - q2.2) * (r1.2 - r2.2) := by
    intro q1 q2 r1 r2
    rcases g₀ with ⟨s1, s2, sw⟩
    have h1 := sgnB_sq s1; have h2 := sgnB_sq s2
    cases sw <;> simp only [octMap, ↓reduceIte, Bool.false_eq_true, flip1_sub]
    · calc sgnB s1 * (q1.1 - q2.1) * (sgnB s1 * (r1.1 - r2.1)) + sgnB s2 * (q1.2 - q2.2) * (sgnB s2 * (r1.2 - r2.2))
          = (sgnB s1 * sgnB s1) * ((q1.1 - q2.1) * (r1.1 - r2.1)) + (sgnB s2 * sgnB s2) * ((q1.2 - q2.2) * (r1.2 - r2.2)) := by ring
        _ = _ := by rw [h1, h2]; ring
    · calc sgnB s2 * (q1.2 - q2.2) * (sgnB s2 * (r1.2 - r2.2)) + sgnB s1 * (q1.1 - q2.1) * (sgnB s1 * (r1.1 - r2.1))
          = (sgnB s1 * sgnB s1) * ((q1.1 - q2.1) * (r1.1 - r2.1)) + (sgnB s2 * sgnB s2) * ((q1.2 - q2.2) * (r1.2 - r2.2)) := by ring
        _ = _ := by rw [h1, h2]; ring
  have hnf_oct : ∀ a ∈ A₁, 0 ≤ (nf a).1 ∧ (nf a).1 ≤ (nf a).2 ∧ 0 < (nf a).2 := by
    intro a ha1
    obtain ⟨haA, hoct⟩ := Finset.mem_filter.mp ha1
    let n1 := (ι a).1 - (pa a).1
    let n2 := (ι a).2 - (pa a).2
    have hne := hpa_ne a haA
    have hnf_eq : nf a = if isNegR (|n2| - |n1|) then (|n2|, |n1|) else (|n1|, |n2|) := by
      dsimp only [nf, zf, pf]; rw [← hoct]; dsimp only [octOf, octMap]
      split_ifs
      · apply Prod.ext
        · dsimp only; rw [flip1_sub]; exact sgnB_isNegR_mul n2
        · dsimp only; rw [flip1_sub]; exact sgnB_isNegR_mul n1
      · apply Prod.ext
        · dsimp only; rw [flip1_sub]; exact sgnB_isNegR_mul n1
        · dsimp only; rw [flip1_sub]; exact sgnB_isNegR_mul n2
    rw [hnf_eq]
    by_cases hlt : |n2| < |n1|
    · have htr : isNegR (|n2| - |n1|) = true := by
        dsimp only [isNegR]; simp [sub_lt_zero.mpr hlt]
      simp only [htr, ↓reduceIte]; exact ⟨abs_nonneg _, hlt.le, lt_of_le_of_lt (abs_nonneg _) hlt⟩
    · have hfl : isNegR (|n2| - |n1|) = false := by
        dsimp only [isNegR]; simp [not_lt.mpr (sub_nonneg.mpr (not_lt.mp hlt))]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hle : |n1| ≤ |n2| := not_lt.mp hlt
      have hpos : 0 < |n2| := by
        by_contra h0; push Not at h0
        have hn20 : n2 = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
        have hn10 : n1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans hle h0) (abs_nonneg _))
        exact hne (Prod.ext hn10 hn20)
      exact ⟨abs_nonneg _, hle, hpos⟩
  have hsf_bounds : ∀ a ∈ A₁, -1 ≤ sf a ∧ sf a ≤ 0 := fun a ha1 => by
    obtain ⟨h1, h2, h3⟩ := hnf_oct a ha1
    dsimp only [sf]; constructor
    · rw [le_div_iff₀ h3]; linarith only [h2]
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) h3.le
  have hpf_x01 : ∀ a ∈ A₁, 0 ≤ (pf a).1 ∧ (pf a).1 ≤ 1 := fun a ha1 => by
    have hK := hK_sq (hpa_K a (Finset.mem_filter.mp ha1).1)
    dsimp only [pf, octMap]
    have h1 := flip1_mem_Icc g₀.1 hK.1
    have h2 := flip1_mem_Icc g₀.2.1 hK.2
    cases g₀.2.2 <;> simpa using (by assumption)
  have houter : ∀ a ∈ A₁, ∀ q ∈ K, ((octMap g₀ q).2 - (pf a).2) ≤ sf a * ((octMap g₀ q).1 - (pf a).1) := by
    intro a ha1 q hqK
    have haA := (Finset.mem_filter.mp ha1).1
    have hle := hpa_norm a haA q hqK
    rw [← hoct_dot (ι a) (pa a) q (pa a)] at hle
    have hpos := (hnf_oct a ha1).2.2
    dsimp only [sf, nf, zf, pf] at hpos ⊢; rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith only [hle]
  have hmono : ∀ a ∈ A₁, ∀ b ∈ A₁, (pf a).1 < (pf b).1 → sf b ≤ sf a := by
    intro a ha1 b hb1 hlt
    have h1 := houter a ha1 (pa b) (hpa_K b (Finset.mem_filter.mp hb1).1)
    have h2 := houter b hb1 (pa a) (hpa_K a (Finset.mem_filter.mp ha1).1)
    dsimp only [pf] at h1 h2 hlt
    nlinarith only [h1, h2, hlt]
  obtain ⟨L, hLnd, hLlen, hLmem, hLsort⟩ := exists_lex_sorted_list A₁ (fun a => (pf a).1) (fun a => -sf a)
  have hLsort_both : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≤ j →
      (pf (L[i])).1 ≤ (pf (L[j])).1 ∧ sf (L[j]) ≤ sf (L[i]) := by
    intro i j hi hj hij
    obtain ⟨hxle, hseq⟩ := hLsort i j hi hj hij
    refine ⟨hxle, ?_⟩
    rcases lt_or_eq_of_le hxle with hlt | heq
    · exact hmono _ ((hLmem _).mp (List.getElem_mem hi)) _ ((hLmem _).mp (List.getElem_mem hj)) hlt
    · linarith [hseq heq]
  let q : ℕ := L.length / M
  have hq_ge : 15 * δ * (A.card : ℝ) ≤ (q : ℝ) := by
    have hdiv : (L.length : ℝ) / (M : ℝ) - 1 ≤ (q : ℝ) := by
      have h1 : L.length < (q + 1) * M := by
        have hmod := Nat.div_add_mod L.length M
        have hlt := Nat.mod_lt L.length (by omega : 0 < M)
        dsimp only [q]; nlinarith only [hmod, hlt]
      have h1R : (L.length : ℝ) < ((q : ℝ) + 1) * (M : ℝ) := by exact_mod_cast h1
      rw [sub_le_iff_le_add]; exact (div_le_iff₀ hM_pos).mpr h1R.le
    have hlenR : (A.card : ℝ) / 8 ≤ (L.length : ℝ) := by rw [hLlen]; exact hA₁_card
    have h140 : 140 * δ * (M : ℝ) ≤ 1 := by rwa [le_div_iff₀ (mul_pos (by norm_num) hδ), mul_comm] at hδ_M
    have hM_div : 140 / 8 * δ * (A.card : ℝ) ≤ (L.length : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have : 140 / 8 * δ * (A.card : ℝ) * (M : ℝ) = (140 * δ * (M : ℝ)) * ((A.card : ℝ) / 8) := by ring
      rw [this]
      exact le_trans (mul_le_of_le_one_left (div_nonneg hm_pos.le (by norm_num)) h140) hlenR
    have h1_le : 1 ≤ 2.5 * δ * (A.card : ℝ) := by linarith only [hδm]
    linarith only [hdiv, hM_div, h1_le]
  have hq_pos : 1 ≤ q := by
    have h15 : (15 : ℝ) ≤ (q : ℝ) := by linarith only [hq_ge, hδm]
    have : (1 : ℝ) ≤ (q : ℝ) := by linarith only [h15]
    exact_mod_cast this
  have hMq_le : M * q ≤ L.length := Nat.mul_div_le L.length M
  have hidx_hi : ∀ i < M, (i + 1) * q - 1 < L.length := fun i hi => by
    have h1 : (i + 1) * q ≤ M * q := Nat.mul_le_mul_right q hi
    have h2 : 1 ≤ (i + 1) * q := Nat.mul_pos (by omega) hq_pos
    omega
  have hidx_lo : ∀ i < M, i * q ≤ (i + 1) * q - 1 := fun i _ => by
    have : (i + 1) * q = i * q + q := by ring
    omega
  let getL : ℕ → ℤ × ℤ := fun k => if h : k < L.length then L[k] else (0, 0)
  have hgetL_A1 : ∀ k, k < L.length → getL k ∈ A₁ := fun k hk => by
    dsimp only [getL]; simp only [hk, ↓reduceDIte]; exact (hLmem _).mp (List.getElem_mem hk)
  have hgetL_mono : ∀ i j, i ≤ j → j < L.length →
      (pf (getL i)).1 ≤ (pf (getL j)).1 ∧ sf (getL j) ≤ sf (getL i) := fun i j hij hj => by
    have hi : i < L.length := lt_of_le_of_lt hij hj
    dsimp only [getL]; simp only [hi, hj, ↓reduceDIte]; exact hLsort_both i j hi hj hij
  let dx : ℕ → ℝ := fun i => (pf (getL ((i + 1) * q - 1))).1 - (pf (getL (i * q))).1
  let ds : ℕ → ℝ := fun i => sf (getL (i * q)) - sf (getL ((i + 1) * q - 1))
  have hdx_nn : ∀ i < M, 0 ≤ dx i := fun i hi => by
    have h1 := (hgetL_mono (i * q) ((i + 1) * q - 1) (hidx_lo i hi) (hidx_hi i hi)).1
    dsimp only [dx]; linarith only [h1]
  have hds_nn : ∀ i < M, 0 ≤ ds i := fun i hi => by
    have h1 := (hgetL_mono (i * q) ((i + 1) * q - 1) (hidx_lo i hi) (hidx_hi i hi)).2
    dsimp only [ds]; linarith only [h1]
  have htele_x : ∀ k ≤ M, ∑ i ∈ Finset.range k, dx i ≤
      if k = 0 then 0 else (pf (getL (k * q - 1))).1 - (pf (getL 0)).1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have ih' := ih (by omega)
      rcases k with _ | k'
      · simp [dx]
      · simp only [Nat.succ_ne_zero, ↓reduceIte] at ih'
        have hstep : (pf (getL ((k' + 1) * q - 1))).1 ≤ (pf (getL ((k' + 1) * q))).1 :=
          (hgetL_mono _ _ (by omega) (lt_of_le_of_lt (hidx_lo (k' + 1) (by omega)) (hidx_hi (k' + 1) (by omega)))).1
        dsimp only [dx]; linarith only [ih', hstep]
  have htele_s : ∀ k ≤ M, ∑ i ∈ Finset.range k, ds i ≤
      if k = 0 then 0 else sf (getL 0) - sf (getL (k * q - 1)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have ih' := ih (by omega)
      rcases k with _ | k'
      · simp [ds]
      · simp only [Nat.succ_ne_zero, ↓reduceIte] at ih'
        have hstep : sf (getL ((k' + 1) * q)) ≤ sf (getL ((k' + 1) * q - 1)) :=
          (hgetL_mono _ _ (by omega) (lt_of_le_of_lt (hidx_lo (k' + 1) (by omega)) (hidx_hi (k' + 1) (by omega)))).2
        dsimp only [ds]; linarith only [ih', hstep]
  have hsum_dx : ∑ i ∈ Finset.range M, dx i ≤ 1 := by
    have h := htele_x M (le_refl M)
    have hM0 : M ≠ 0 := by omega
    simp only [hM0, ↓reduceIte] at h
    have h0L : 0 < L.length := lt_of_le_of_lt (Nat.zero_le _) (hidx_hi 0 (by omega))
    have hML : M * q - 1 < L.length := by have := hidx_hi (M - 1) (by omega); rwa [Nat.sub_add_cancel hM] at this
    have hb0 := hpf_x01 (getL 0) (hgetL_A1 0 h0L)
    have hbM := hpf_x01 (getL (M * q - 1)) (hgetL_A1 (M * q - 1) hML)
    linarith only [h, hb0.1, hbM.2]
  have hsum_ds : ∑ i ∈ Finset.range M, ds i ≤ 1 := by
    have h := htele_s M (le_refl M)
    have hM0 : M ≠ 0 := by omega
    simp only [hM0, ↓reduceIte] at h
    have h0L : 0 < L.length := lt_of_le_of_lt (Nat.zero_le _) (hidx_hi 0 (by omega))
    have hML : M * q - 1 < L.length := by have := hidx_hi (M - 1) (by omega); rwa [Nat.sub_add_cancel hM] at this
    have hb0 := hsf_bounds (getL 0) (hgetL_A1 0 h0L)
    have hbM := hsf_bounds (getL (M * q - 1)) (hgetL_A1 (M * q - 1) hML)
    linarith only [h, hb0.2, hbM.1]
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image (Finset.range M) (fun i => 2 * dx i + ds i)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hi₀ : i₀ < M := Finset.mem_range.mp hi₀_mem
  have hcomb_le : 2 * dx i₀ + ds i₀ ≤ 3 / (M : ℝ) := by
    have hsum_comb : ∑ i ∈ Finset.range M, (2 * dx i + ds i) ≤ 3 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith only [hsum_dx, hsum_ds]
    have hmin_sum : (M : ℝ) * (2 * dx i₀ + ds i₀) ≤ ∑ i ∈ Finset.range M, (2 * dx i + ds i) := by
      calc (M : ℝ) * (2 * dx i₀ + ds i₀) = ∑ _i ∈ Finset.range M, (2 * dx i₀ + ds i₀) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hi₀_min
    rw [le_div_iff₀ hM_pos]; linarith only [hmin_sum, hsum_comb]
  have hAMGM : (dx i₀) ^ 2 * ds i₀ ≤ 1 / (M : ℝ) ^ 3 := by
    have h1 : 0 ≤ dx i₀ := hdx_nn i₀ hi₀
    have h2 : 0 ≤ ds i₀ := hds_nn i₀ hi₀
    have hpoly : 27 * (dx i₀) ^ 2 * ds i₀ ≤ (2 * dx i₀ + ds i₀) ^ 3 := by
      have hid : (2 * dx i₀ + ds i₀) ^ 3 - 27 * (dx i₀) ^ 2 * ds i₀ =
          (dx i₀ - ds i₀) ^ 2 * (8 * dx i₀ + ds i₀) := by ring
      have hnn : 0 ≤ (dx i₀ - ds i₀) ^ 2 * (8 * dx i₀ + ds i₀) := mul_nonneg (sq_nonneg _) (by linarith only [h1, h2])
      linarith only [hid, hnn]
    have hcube : (2 * dx i₀ + ds i₀) ^ 3 ≤ (3 / (M : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [h1, h2]) hcomb_le 3
    have hrhs : (3 / (M : ℝ)) ^ 3 = 27 * (1 / (M : ℝ) ^ 3) := by ring
    linarith only [hpoly, hcube, hrhs]
  let a_lo : ℤ × ℤ := getL (i₀ * q)
  let a_hi : ℤ × ℤ := getL ((i₀ + 1) * q - 1)
  have halo_A1 : a_lo ∈ A₁ := hgetL_A1 _ (lt_of_le_of_lt (hidx_lo i₀ hi₀) (hidx_hi i₀ hi₀))
  have hahi_A1 : a_hi ∈ A₁ := hgetL_A1 _ (hidx_hi i₀ hi₀)
  let Bi : Finset (ℤ × ℤ) := (Finset.Ico (i₀ * q) ((i₀ + 1) * q)).image getL
  have hBi_sub : Bi ⊆ A₁ := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_Ico] at hk
    have hkL : k < L.length := by have := hidx_hi i₀ hi₀; omega
    exact hgetL_A1 k hkL
  have hBi_card : Bi.card = q := by
    have hinj : Set.InjOn getL (Finset.Ico (i₀ * q) ((i₀ + 1) * q)) := by
      intro k1 hk1 k2 hk2 heq; rw [Finset.mem_coe, Finset.mem_Ico] at hk1 hk2
      have h1L : k1 < L.length := by have := hidx_hi i₀ hi₀; omega
      have h2L : k2 < L.length := by have := hidx_hi i₀ hi₀; omega
      dsimp only [getL] at heq; simp only [h1L, h2L, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hLnd).mp heq
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    have : (i₀ + 1) * q = i₀ * q + q := by ring
    omega
  have hoct_aff : ∀ (q1 q2 : ℝ × ℝ) (t1 t2 : ℝ), t1 + t2 = 1 →
      octMap g₀ (t1 • q1 + t2 • q2) = t1 • octMap g₀ q1 + t2 • octMap g₀ q2 := by
    intro q1 q2 t1 t2 ht
    have hfl : ∀ b (x y : ℝ), flip1 b (t1 * x + t2 * y) = t1 * flip1 b x + t2 * flip1 b y := by
      intro b x y
      cases b
      · rfl
      · simp only [flip1, ↓reduceIte]
        calc 1 - (t1 * x + t2 * y) = (t1 + t2) - (t1 * x + t2 * y) := by rw [ht]
          _ = t1 * (1 - x) + t2 * (1 - y) := by ring
    rcases g₀ with ⟨s1, s2, sw⟩
    cases sw <;> ext <;> simp only [octMap, ↓reduceIte, Bool.false_eq_true, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hfl]
  let mkU : ℤ × ℤ → Set (ℝ × ℝ) := fun b =>
    {r : ℝ × ℝ | sf b * ((octMap g₀ r).1 - (pf b).1) < (octMap g₀ r).2 - (pf b).2}
  have hmkU_conv : ∀ b, Convex ℝ (mkU b) := by
    intro b q1 hq1 q2 hq2 t1 t2 ht1 ht2 hsum
    change sf b * ((octMap g₀ q1).1 - (pf b).1) < (octMap g₀ q1).2 - (pf b).2 at hq1
    change sf b * ((octMap g₀ q2).1 - (pf b).1) < (octMap g₀ q2).2 - (pf b).2 at hq2
    change sf b * ((octMap g₀ (t1 • q1 + t2 • q2)).1 - (pf b).1) < (octMap g₀ (t1 • q1 + t2 • q2)).2 - (pf b).2
    rw [hoct_aff q1 q2 t1 t2 hsum]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 : t1 * (sf b * ((octMap g₀ q1).1 - (pf b).1)) + t2 * (sf b * ((octMap g₀ q2).1 - (pf b).1)) <
        t1 * ((octMap g₀ q1).2 - (pf b).2) + t2 * ((octMap g₀ q2).2 - (pf b).2) := by
      rcases eq_or_lt_of_le ht1 with rfl | ht1p
      · have ht2_1 : t2 = 1 := by linarith only [hsum]
        rw [ht2_1]; simp; exact hq2
      · have hm1 := mul_lt_mul_of_pos_left hq1 ht1p
        have hm2 := mul_le_mul_of_nonneg_left hq2.le ht2
        linarith only [hm1, hm2]
    have hL : sf b * (t1 * (octMap g₀ q1).1 + t2 * (octMap g₀ q2).1 - (pf b).1) =
        t1 * (sf b * ((octMap g₀ q1).1 - (pf b).1)) + t2 * (sf b * ((octMap g₀ q2).1 - (pf b).1)) := by
      calc _ = sf b * (t1 * (octMap g₀ q1).1 + t2 * (octMap g₀ q2).1 - (t1 + t2) * (pf b).1) := by rw [hsum, one_mul]
        _ = _ := by ring
    have hR : t1 * (octMap g₀ q1).2 + t2 * (octMap g₀ q2).2 - (pf b).2 =
        t1 * ((octMap g₀ q1).2 - (pf b).2) + t2 * ((octMap g₀ q2).2 - (pf b).2) := by
      calc _ = t1 * (octMap g₀ q1).2 + t2 * (octMap g₀ q2).2 - (t1 + t2) * (pf b).2 := by rw [hsum, one_mul]
        _ = _ := by ring
    linarith only [h1, hL, hR]
  have hmkU_disj : ∀ b ∈ A₁, Disjoint (mkU b) K := fun b hb => by
    rw [Set.disjoint_left]; intro r hrU hrK
    have hle := houter b hb r hrK
    exact not_lt_of_ge hle hrU
  let S : Finset (ℤ × ℤ) := Bi.filter fun a => ι a ∉ mkU a_lo ∧ ι a ∉ mkU a_hi
  have hS_sub : S ⊆ A := Finset.Subset.trans (Finset.filter_subset _ _)
    (Finset.Subset.trans hBi_sub (Finset.filter_subset _ _))
  have hS_card : 3 * δ * (A.card : ℝ) ≤ (S.card : ℝ) := by
    have hcov : Bi ⊆ S ∪ (A.filter fun x => ι x ∈ mkU a_lo) ∪ (A.filter fun x => ι x ∈ mkU a_hi) := by
      intro a ha
      have haA : a ∈ A := (Finset.mem_filter.mp (hBi_sub ha)).1
      by_cases h1 : ι a ∈ mkU a_lo
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, h1⟩))
      · by_cases h2 : ι a ∈ mkU a_hi
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h1, h2⟩))
    have hc := le_trans (Finset.card_le_card hcov)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcR : (q : ℝ) ≤ (S.card : ℝ) + ((A.filter fun x => ι x ∈ mkU a_lo).card : ℝ) +
        ((A.filter fun x => ι x ∈ mkU a_hi).card : ℝ) := by rw [← hBi_card]; exact_mod_cast hc
    have hlo_lt := hopen_cap (mkU a_lo) (hmkU_conv a_lo) (hmkU_disj a_lo halo_A1)
      (A.filter fun x => ι x ∈ mkU a_lo) (Finset.filter_subset _ _) (fun _ hx => (Finset.mem_filter.mp hx).2)
    have hhi_lt := hopen_cap (mkU a_hi) (hmkU_conv a_hi) (hmkU_disj a_hi hahi_A1)
      (A.filter fun x => ι x ∈ mkU a_hi) (Finset.filter_subset _ _) (fun _ hx => (Finset.mem_filter.mp hx).2)
    linarith only [hcR, hlo_lt, hhi_lt, hq_ge]
  set x_lo : ℝ := (pf a_lo).1
  set y_lo : ℝ := (pf a_lo).2
  set x_hi : ℝ := (pf a_hi).1
  set y_hi : ℝ := (pf a_hi).2
  set s_lo : ℝ := sf a_lo
  set s_hi : ℝ := sf a_hi
  set Δx : ℝ := dx i₀
  set Δs : ℝ := ds i₀
  have hS_geom : ∀ a ∈ S,
      0 < (nf a).2 ∧ (nf a).2 ≤ Δx * Δs ∧
      |(zf a).1 - (x_lo + Δx)| ≤ Δx ∧
      |(zf a).2 - (y_lo + s_hi * Δx + Δx * Δs) - s_hi * ((zf a).1 - (x_lo + Δx))| ≤ Δx * Δs := by
    intro a haS
    obtain ⟨haBi, hnot_lo, hnot_hi⟩ := Finset.mem_filter.mp haS
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp haBi
    rw [Finset.mem_Ico] at hk
    have hkL : k < L.length := by have := hidx_hi i₀ hi₀; omega
    have haA1 : getL k ∈ A₁ := hgetL_A1 k hkL
    have hmo_lo := hgetL_mono (i₀ * q) k hk.1 hkL
    have hmo_hi := hgetL_mono k ((i₀ + 1) * q - 1) (by omega) (hidx_hi i₀ hi₀)
    have hnf_a := hnf_oct (getL k) haA1
    have hsf_a := hsf_bounds (getL k) haA1
    have hsf_hi := hsf_bounds a_hi hahi_A1
    have hn1_eq : (nf (getL k)).1 = -(sf (getL k)) * (nf (getL k)).2 := by
      dsimp only [sf]; field_simp [hnf_a.2.2.ne']
    have hle_lo : (zf (getL k)).2 - y_lo ≤ s_lo * ((zf (getL k)).1 - x_lo) := not_lt.mp hnot_lo
    have hle_hi : (zf (getL k)).2 - y_hi ≤ s_hi * ((zf (getL k)).1 - x_hi) := not_lt.mp hnot_hi
    have hK_hi : y_hi - (pf (getL k)).2 ≤ sf (getL k) * (x_hi - (pf (getL k)).1) :=
      houter (getL k) haA1 (pa a_hi) (hpa_K a_hi (Finset.mem_filter.mp hahi_A1).1)
    have hK_lo : y_lo - (pf (getL k)).2 ≤ sf (getL k) * (x_lo - (pf (getL k)).1) :=
      houter (getL k) haA1 (pa a_lo) (hpa_K a_lo (Finset.mem_filter.mp halo_A1).1)
    have hzf1 : (zf (getL k)).1 = (pf (getL k)).1 + (nf (getL k)).1 := by dsimp only [nf]; ring
    have hzf2 : (zf (getL k)).2 = (pf (getL k)).2 + (nf (getL k)).2 := by dsimp only [nf]; ring
    have hn2_ub : (nf (getL k)).2 ≤ Δx * Δs := by
      have h1 : (nf (getL k)).2 * (1 + sf (getL k) * s_hi) ≤ (y_hi - (pf (getL k)).2) - s_hi * (x_hi - (pf (getL k)).1) := by
        rw [hzf1, hzf2, hn1_eq] at hle_hi; linarith only [hle_hi]
      have h2 : (y_hi - (pf (getL k)).2) - s_hi * (x_hi - (pf (getL k)).1) ≤
          (sf (getL k) - s_hi) * (x_hi - (pf (getL k)).1) := by linarith only [hK_hi]
      have h3 : (sf (getL k) - s_hi) * (x_hi - (pf (getL k)).1) ≤ Δs * Δx := by
        apply mul_le_mul (by dsimp only [Δs, ds, s_lo, s_hi]; linarith only [hmo_lo.2]) (by dsimp only [Δx, dx, x_lo, x_hi]; linarith only [hmo_lo.1]) (by dsimp only [x_hi]; linarith only [hmo_hi.1]) (hds_nn i₀ hi₀)
      have hprod_nn : 0 ≤ sf (getL k) * s_hi := mul_nonneg_of_nonpos_of_nonpos hsf_a.2 hsf_hi.2
      have hle0 : (nf (getL k)).2 ≤ (nf (getL k)).2 * (1 + sf (getL k) * s_hi) :=
        le_mul_of_one_le_right hnf_a.2.2.le (by linarith only [hprod_nn])
      have hcomm : Δs * Δx = Δx * Δs := mul_comm Δs Δx
      linarith only [hle0, h1, h2, h3, hcomm]
    have hΔs_le1 : Δs ≤ 1 := by
      have hlo := hsf_bounds a_lo halo_A1; dsimp only [Δs, ds]; linarith only [hsf_hi.1, hlo.2]
    have hn1_ub : (nf (getL k)).1 ≤ Δx := by
      have h1 : (nf (getL k)).1 ≤ Δx * Δs := le_trans hnf_a.2.1 hn2_ub
      have h2 : Δx * Δs ≤ Δx * 1 := mul_le_mul_of_nonneg_left hΔs_le1 (hdx_nn i₀ hi₀)
      linarith only [h1, h2]
    have hX_bounds : 0 ≤ (zf (getL k)).1 - x_lo ∧ (zf (getL k)).1 - x_lo ≤ 2 * Δx := by
      dsimp only [Δx, dx, x_lo, x_hi]; constructor <;> linarith only [hzf1, hnf_a.1, hmo_lo.1, hmo_hi.1, hn1_ub]
    have hY_lo : 0 ≤ (zf (getL k)).2 - y_lo - s_hi * ((zf (getL k)).1 - x_lo) := by
      have h1 : s_hi * ((pf (getL k)).1 - x_lo) ≤ sf (getL k) * ((pf (getL k)).1 - x_lo) :=
        mul_le_mul_of_nonneg_right hmo_hi.2 (by dsimp only [x_lo]; linarith only [hmo_lo.1])
      have h2 : s_hi * ((zf (getL k)).1 - x_lo) ≤ s_hi * ((pf (getL k)).1 - x_lo) :=
        mul_le_mul_of_nonpos_left (by linarith only [hzf1, hnf_a.1]) hsf_hi.2
      linarith only [h1, h2, hzf2, hnf_a.2.2, hK_lo]
    have hY_hi : (zf (getL k)).2 - y_lo - s_hi * ((zf (getL k)).1 - x_lo) ≤ 2 * Δx * Δs := by
      have h1 : (zf (getL k)).2 - y_lo - s_hi * ((zf (getL k)).1 - x_lo) ≤ Δs * ((zf (getL k)).1 - x_lo) := by
        dsimp only [Δs, ds, s_lo, s_hi]; linarith only [hle_lo]
      have h2 : Δs * ((zf (getL k)).1 - x_lo) ≤ Δs * (2 * Δx) :=
        mul_le_mul_of_nonneg_left hX_bounds.2 (hds_nn i₀ hi₀)
      linarith only [h1, h2]
    refine ⟨hnf_a.2.2, hn2_ub, abs_le.mpr ⟨by linarith only [hX_bounds.1], by linarith only [hX_bounds.2]⟩, ?_⟩
    have hcenter : (zf (getL k)).2 - (y_lo + s_hi * Δx + Δx * Δs) - s_hi * ((zf (getL k)).1 - (x_lo + Δx)) =
        ((zf (getL k)).2 - y_lo - s_hi * ((zf (getL k)).1 - x_lo)) - Δx * Δs := by ring
    rw [hcenter, abs_le]; constructor <;> linarith only [hY_lo, hY_hi]
  have hSne : S.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < (S.card : ℝ) := by linarith only [hS_card, hδm]
    exact_mod_cast this
  have hΔ_pos : 0 < Δx ∧ 0 < Δs := by
    obtain ⟨a0, ha0⟩ := hSne
    obtain ⟨hpos, hle, _, _⟩ := hS_geom a0 ha0
    have hprod_pos : 0 < Δx * Δs := lt_of_lt_of_le hpos hle
    have h1 := hdx_nn i₀ hi₀; have h2 := hds_nn i₀ hi₀
    exact ⟨lt_of_le_of_ne h1 (fun h => by rw [← h, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos),
           lt_of_le_of_ne h2 (fun h => by rw [← h, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos)⟩
  set x_mid : ℝ := x_lo + Δx
  set y_mid : ℝ := y_lo + s_hi * Δx + Δx * Δs
  have hpull_alg : ∀ (s1 s2 : Bool) (L1 L2 dx ds sh xm ym p1 p2 : ℝ),
      0 < L1 → 0 < L2 →
      |flip1 s1 (p1 / L1) - xm| ≤ dx →
      |flip1 s2 (p2 / L2) - ym - sh * (flip1 s1 (p1 / L1) - xm)| ≤ dx * ds →
      |p1 - L1 * flip1 s1 xm| ≤ dx * L1 ∧
      |p2 - L2 * flip1 s2 ym - (sh * sgnB s1 * sgnB s2 * (L2 / L1)) * (p1 - L1 * flip1 s1 xm)| ≤ dx * ds * L2 := by
    intro s1 s2 L1 L2 dx ds sh xm ym p1 p2 h1 h2 hgx hgy
    have hX : flip1 s1 (p1 / L1) - xm = sgnB s1 * (p1 - L1 * flip1 s1 xm) / L1 := by
      rw [← flip1_invol s1 xm, flip1_sub, flip1_invol]; field_simp [h1.ne']
    have hY : flip1 s2 (p2 / L2) - ym = sgnB s2 * (p2 - L2 * flip1 s2 ym) / L2 := by
      rw [← flip1_invol s2 ym, flip1_sub, flip1_invol]; field_simp [h2.ne']
    constructor
    · rw [hX, abs_div, abs_mul, abs_sgnB, one_mul, abs_of_pos h1, div_le_iff₀ h1] at hgx; exact hgx
    · have hcomb : flip1 s2 (p2 / L2) - ym - sh * (flip1 s1 (p1 / L1) - xm) =
          sgnB s2 * ((p2 - L2 * flip1 s2 ym) - (sh * sgnB s1 * sgnB s2 * (L2 / L1)) * (p1 - L1 * flip1 s1 xm)) / L2 := by
        rw [hX, hY]
        cases s2
        · simp only [sgnB, Bool.false_eq_true, ↓reduceIte]; field_simp [h1.ne', h2.ne']
        · simp only [sgnB, ↓reduceIte]; field_simp [h1.ne', h2.ne']; ring
      rw [hcomb, abs_div, abs_mul, abs_sgnB, one_mul, abs_of_pos h2, div_le_iff₀ h2] at hgy; exact hgy
  refine ⟨S, hS_sub, hS_card, ?_⟩
  rcases g₀ with ⟨s1, s2, sw⟩
  cases sw
  · refine ⟨false, Δx * (L₁ : ℝ), Δx * Δs * (L₂ : ℝ), s_hi * sgnB s1 * sgnB s2 * ((L₂ : ℝ) / (L₁ : ℝ)),
        (L₁ : ℝ) * flip1 s1 x_mid, (L₂ : ℝ) * flip1 s2 y_mid,
        mul_pos hΔ_pos.1 hL1_pos, mul_pos (mul_pos hΔ_pos.1 hΔ_pos.2) hL2_pos, ?_, ?_⟩
    · have heq : (Δx * (L₁ : ℝ)) * (Δx * Δs * (L₂ : ℝ)) = (Δx ^ 2 * Δs) * ((L₁ : ℝ) * (L₂ : ℝ)) := by
        generalize Δx = A0; generalize Δs = B0; ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_right hAMGM (mul_pos hL1_pos hL2_pos).le
      rwa [one_div_mul_eq_div] at h1
    · intro p hp
      obtain ⟨_, _, hgx, hgy⟩ := hS_geom p hp
      exact hpull_alg s1 s2 (L₁ : ℝ) (L₂ : ℝ) Δx Δs s_hi x_mid y_mid (p.1 : ℝ) (p.2 : ℝ) hL1_pos hL2_pos hgx hgy
  · refine ⟨true, Δx * (L₂ : ℝ), Δx * Δs * (L₁ : ℝ), s_hi * sgnB s2 * sgnB s1 * ((L₁ : ℝ) / (L₂ : ℝ)),
        (L₂ : ℝ) * flip1 s2 x_mid, (L₁ : ℝ) * flip1 s1 y_mid,
        mul_pos hΔ_pos.1 hL2_pos, mul_pos (mul_pos hΔ_pos.1 hΔ_pos.2) hL1_pos, ?_, ?_⟩
    · have heq : (Δx * (L₂ : ℝ)) * (Δx * Δs * (L₁ : ℝ)) = (Δx ^ 2 * Δs) * ((L₁ : ℝ) * (L₂ : ℝ)) := by
        generalize Δx = A0; generalize Δs = B0; ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_right hAMGM (mul_pos hL1_pos hL2_pos).le
      rwa [one_div_mul_eq_div] at h1
    · intro p hp
      obtain ⟨_, _, hgx, hgy⟩ := hS_geom p hp
      exact hpull_alg s2 s1 (L₂ : ℝ) (L₁ : ℝ) Δx Δs s_hi x_mid y_mid (p.2 : ℝ) (p.1 : ℝ) hL2_pos hL1_pos hgx hgy

/-! #### Mutual 1D/2D induction and proof of `erdos_131` -/
private def bigC : ℝ := (10 : ℝ) ^ (10000 : ℕ)
private lemma ten_pow_pos (k : ℕ) : (0 : ℝ) < (10 : ℝ) ^ k := pow_pos (by norm_num) k
private lemma ten_pow_nonneg (k : ℕ) : (0 : ℝ) ≤ (10 : ℝ) ^ k := (ten_pow_pos k).le
private lemma bigC_pos : 0 < bigC := ten_pow_pos 10000
private lemma ten_pow_le_bigC {k : ℕ} (hk : k ≤ 10000) : (10 : ℝ) ^ k ≤ bigC := by
  unfold bigC; exact pow_le_pow_right₀ (by norm_num) hk
private lemma ten_pow_le_bigC_rpow {k : ℕ} {a : ℝ} (hk : (k : ℝ) ≤ 10000 * a) :
    (10 : ℝ) ^ k ≤ bigC ^ a := by
  unfold bigC
  calc (10 : ℝ) ^ k = (10 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 10 k).symm
    _ ≤ (10 : ℝ) ^ (10000 * a) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
    _ = ((10 : ℝ) ^ (10000 : ℕ)) ^ a := by rw [← Real.rpow_natCast 10 10000, ← Real.rpow_mul (by norm_num)]; norm_num
private lemma rpow_base_ten_ge {N : ℝ} (hN : bigC ≤ N) {a : ℝ} (ha : 0 ≤ a)
    (k : ℕ) (hk : (k : ℝ) ≤ 10000 * a) : (10 : ℝ) ^ k ≤ N ^ a :=
  le_trans (ten_pow_le_bigC_rpow hk) (Real.rpow_le_rpow bigC_pos.le hN ha)
private lemma rpow_lt_of_pow_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {p q : ℕ} (hq : 0 < q) (h : x ^ p < y ^ q) : x ^ ((p : ℝ) / (q : ℝ)) < y := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 := Real.rpow_lt_rpow (pow_nonneg hx p) h (div_pos zero_lt_one hqpos)
  rw [← Real.rpow_natCast x p, ← Real.rpow_mul hx, ← Real.rpow_natCast y q, ← Real.rpow_mul hy,
    show (p : ℝ) * (1 / (q : ℝ)) = (p : ℝ) / (q : ℝ) by ring,
    mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h1
  exact h1
private lemma rpow_shrink_contra {C m N L α f c : ℝ} (hC : 0 < C) (hN : 0 < N)
    (hL0 : 0 ≤ L) (hα : 0 ≤ α) (hf0 : 0 ≤ f) (hc0 : 0 ≤ c)
    (hgt : C * N ^ α < m) (hLf : L ≤ f * N) (hpow : f ^ α < c) (hcm : c * m ≤ C * L ^ α) : False := by
  have h1 : L ^ α ≤ f ^ α * N ^ α :=
    le_trans (Real.rpow_le_rpow hL0 hLf hα) (le_of_eq (Real.mul_rpow hf0 hN.le))
  have h2 : C * L ^ α ≤ f ^ α * (C * N ^ α) := by
    have := mul_le_mul_of_nonneg_left h1 hC.le; linarith
  have h3 : f ^ α * (C * N ^ α) < c * (C * N ^ α) := mul_lt_mul_of_pos_right hpow (mul_pos hC (Real.rpow_pos_of_pos hN α))
  have h4 : c * (C * N ^ α) ≤ c * m := mul_le_mul_of_nonneg_left hgt.le hc0
  linarith
private lemma log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) : Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1; rw [le_div_iff₀ hε]; linarith
private lemma pow_ten_le_exp {x : ℝ} (hx : 0 ≤ x) : (x / 10) ^ 10 ≤ Real.exp x := by
  have h1 : x / 10 ≤ Real.exp (x / 10) := by linarith [Real.add_one_le_exp (x / 10)]
  have h2 := pow_le_pow_left₀ (div_nonneg hx (by norm_num)) h1 10
  rw [← Real.exp_nat_mul] at h2; rwa [show (10 : ℕ) * (x / 10) = x by push_cast; ring] at h2
private lemma NonAvg.graph {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [DecidableEq M] [DecidableEq N] {B : Finset M} (hB : NonAvg B) (f : M → N) :
    NonAvg (B.image fun x => (x, f x)) := by
  intro y hy S hS hSne hsum
  obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp hy
  let S₀ : Finset M := S.image Prod.fst
  have hS₀_sub : S₀ ⊆ B.erase a := by
    intro x hx; obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hx
    have hp := Finset.mem_erase.mp (hS hpS); obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hp.2
    exact Finset.mem_erase.mpr ⟨fun h => by dsimp only at h; exact hp.1 (Prod.ext h (congrArg f h)), hbB⟩
  have hinj : Set.InjOn Prod.fst (S : Set (M × N)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (hS hp₁))
    obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (hS hp₂))
    dsimp only at heq; exact Prod.ext heq (congrArg f heq)
  have hsum₀ : ∑ x ∈ S₀, (x - a) = 0 := by
    rw [Finset.sum_image hinj]; simpa [Prod.fst_sum] using congrArg Prod.fst hsum
  exact hB a haB S₀ hS₀_sub (hSne.image Prod.fst) hsum₀
private lemma NonAvg.image_swap {A : Finset (ℤ × ℤ)} (hA : NonAvg A) :
    NonAvg (A.image fun p => (p.2, p.1)) := by
  let sw : ℤ × ℤ →+ ℤ × ℤ := { toFun := fun p => (p.2, p.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hA.image_hom sw (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
private lemma addEquiv_z2_matrix (φ : ℤ × ℤ ≃+ ℤ × ℤ) :
    let e₁ := φ (1, 0); let e₂ := φ (0, 1)
    (∀ p : ℤ × ℤ, φ p = (p.1 * e₁.1 + p.2 * e₂.1, p.1 * e₁.2 + p.2 * e₂.2)) ∧
    (e₁.1 * e₂.2 - e₁.2 * e₂.1 = 1 ∨ e₁.1 * e₂.2 - e₁.2 * e₂.1 = -1) := by
  intro e₁ e₂
  have hlin : ∀ (ψ : ℤ × ℤ ≃+ ℤ × ℤ) (p : ℤ × ℤ),
      ψ p = (p.1 * (ψ (1, 0)).1 + p.2 * (ψ (0, 1)).1, p.1 * (ψ (1, 0)).2 + p.2 * (ψ (0, 1)).2) := by
    intro ψ p
    have hp : p = p.1 • ((1 : ℤ), (0 : ℤ)) + p.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_zsmul, map_zsmul]; ext <;> simp [zsmul_eq_mul]
  refine ⟨hlin φ, ?_⟩
  let f₁ := φ.symm (1, 0); let f₂ := φ.symm (0, 1)
  have h1 := hlin φ f₁; rw [φ.apply_symm_apply] at h1
  have h2 := hlin φ f₂; rw [φ.apply_symm_apply] at h2
  have a11 : f₁.1 * e₁.1 + f₁.2 * e₂.1 = 1 := (congrArg Prod.fst h1).symm
  have a21 : f₁.1 * e₁.2 + f₁.2 * e₂.2 = 0 := (congrArg Prod.snd h1).symm
  have a12 : f₂.1 * e₁.1 + f₂.2 * e₂.1 = 0 := (congrArg Prod.fst h2).symm
  have a22 : f₂.1 * e₁.2 + f₂.2 * e₂.2 = 1 := (congrArg Prod.snd h2).symm
  have hdet : (e₁.1 * e₂.2 - e₁.2 * e₂.1) * (f₁.1 * f₂.2 - f₁.2 * f₂.1) = 1 := by
    calc (e₁.1 * e₂.2 - e₁.2 * e₂.1) * (f₁.1 * f₂.2 - f₁.2 * f₂.1)
        = (f₁.1 * e₁.1 + f₁.2 * e₂.1) * (f₂.1 * e₁.2 + f₂.2 * e₂.2) -
          (f₁.1 * e₁.2 + f₁.2 * e₂.2) * (f₂.1 * e₁.1 + f₂.2 * e₂.1) := by ring
      _ = 1 := by rw [a11, a22, a21, a12]; ring
  set d := e₁.1 * e₂.2 - e₁.2 * e₂.1; set d' := f₁.1 * f₂.2 - f₁.2 * f₂.1
  have hne : d ≠ 0 ∧ d' ≠ 0 := ⟨fun h => by rw [h, zero_mul] at hdet; omega, fun h => by rw [h, mul_zero] at hdet; omega⟩
  have h1d : 1 ≤ |d| := Int.one_le_abs hne.1; have h1d' : 1 ≤ |d'| := Int.one_le_abs hne.2
  have hprod : |d| * |d'| = 1 := by rw [← abs_mul, hdet]; norm_num
  have habs : |d| = 1 := by nlinarith only [h1d, h1d', hprod]
  exact eq_or_eq_neg_of_abs_eq habs
private lemma addEquiv_z2_pullback_prim (φ : ℤ × ℤ ≃+ ℤ × ℤ) {d₁ d₂ : ℤ} (hgd : Int.gcd d₁ d₂ = 1) :
    ∃ d₁' d₂' : ℤ, Int.gcd d₁' d₂' = 1 ∧
      ∀ p : ℤ × ℤ, d₁ * (φ p).1 + d₂ * (φ p).2 = d₁' * p.1 + d₂' * p.2 := by
  obtain ⟨hlin, hdet⟩ := addEquiv_z2_matrix φ
  let e₁ := φ (1, 0); let e₂ := φ (0, 1)
  let d₁' : ℤ := d₁ * e₁.1 + d₂ * e₁.2; let d₂' : ℤ := d₁ * e₂.1 + d₂ * e₂.2
  refine ⟨d₁', d₂', ?_, fun p => by rw [hlin p]; dsimp only [d₁', d₂', e₁, e₂]; ring⟩
  set g : ℕ := Int.gcd d₁' d₂'
  have hg1 : (g : ℤ) ∣ d₁' := Int.gcd_dvd_left _ _; have hg2 : (g : ℤ) ∣ d₂' := Int.gcd_dvd_right _ _
  have hd1 : (g : ℤ) ∣ (e₁.1 * e₂.2 - e₁.2 * e₂.1) * d₁ := by
    rw [show (e₁.1 * e₂.2 - e₁.2 * e₂.1) * d₁ = e₂.2 * d₁' - e₁.2 * d₂' by dsimp only [d₁', d₂']; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
  have hd2 : (g : ℤ) ∣ (e₁.1 * e₂.2 - e₁.2 * e₂.1) * d₂ := by
    rw [show (e₁.1 * e₂.2 - e₁.2 * e₂.1) * d₂ = -(e₂.1 * d₁') + e₁.1 * d₂' by dsimp only [d₁', d₂']; ring]
    exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right hg1 _)) (dvd_mul_of_dvd_right hg2 _)
  have hgd1 : (g : ℤ) ∣ d₁ := by
    rcases hdet with h | h <;> rw [h] at hd1
    · simpa using hd1
    · rw [neg_one_mul] at hd1; exact dvd_neg.mp hd1
  have hgd2 : (g : ℤ) ∣ d₂ := by
    rcases hdet with h | h <;> rw [h] at hd2
    · simpa using hd2
    · rw [neg_one_mul] at hd2; exact dvd_neg.mp hd2
  have hg_dvd : g ∣ Int.gcd d₁ d₂ := by exact_mod_cast Int.dvd_gcd hgd1 hgd2
  rw [hgd] at hg_dvd; exact Nat.eq_one_of_dvd_one hg_dvd
private lemma ellipse_line_card_le {a b c cx cy : ℝ} (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2)
    {φ : ℤ × ℤ ≃+ ℤ × ℤ} {t : ℤ × ℤ}
    {S : Finset (ℤ × ℤ)} (hSE : S ⊆ (ellipseFinset a b c cx cy).image fun p => φ p + t)
    (hSna : NonAvg S) {u : ℝ × ℝ} (hu : u ≠ (0, 0)) {c₀ : ℝ}
    (hline : ∀ q ∈ S, u.1 * (q.1 : ℝ) + u.2 * (q.2 : ℝ) = c₀) :
    ∃ T : Finset ℤ, NonAvg T ∧ T.card = S.card ∧
      ∀ x ∈ T, 0 ≤ x ∧ x < ((ellipseFinset a b c cx cy).card : ℤ) := by
  classical
  set E := ellipseFinset a b c cx cy
  let S₀ : Finset (ℤ × ℤ) := E.filter fun p => φ p + t ∈ S
  have hS₀_img : S₀.image (fun p => t + φ p) = S := by
    ext q; simp only [S₀, Finset.mem_image, Finset.mem_filter]; constructor
    · rintro ⟨p, ⟨_, hq⟩, rfl⟩; rwa [add_comm]
    · intro hq; obtain ⟨p, hpE, rfl⟩ := Finset.mem_image.mp (hSE hq); exact ⟨p, ⟨hpE, hq⟩, add_comm t (φ p)⟩
  have hS₀_card : S₀.card = S.card := by
    have hinj : Function.Injective (fun p : ℤ × ℤ => t + φ p) := fun _ _ h => φ.injective (add_left_cancel h)
    rw [← hS₀_img, Finset.card_image_of_injective _ hinj]
  have hS₀_na : NonAvg S₀ := NonAvg.of_affine_inj φ.toAddMonoidHom φ.injective t (hS₀_img.symm ▸ hSna)
  have hS₀_E : S₀ ⊆ E := Finset.filter_subset _ _
  by_cases hcard2 : S₀.card < 2
  · by_cases hcard0 : S₀.card = 0
    · exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by simp [← hS₀_card, hcard0], fun _ h => absurd h (Finset.notMem_empty _)⟩
    · have hEpos : 1 ≤ E.card := by have := Finset.card_le_card hS₀_E; omega
      refine ⟨{0}, ?_, by simp; omega, fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨le_refl _, by exact_mod_cast hEpos⟩⟩
      intro x hx T hT hTne; rw [Finset.mem_singleton.mp hx, Finset.erase_singleton] at hT
      simp [Finset.subset_empty.mp hT] at hTne
  · push Not at hcard2
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
    obtain ⟨p₁, hp₁'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp₀]; omega : 0 < (S₀.erase p₀).card)
    obtain ⟨hp₁_ne, hp₁⟩ := Finset.mem_erase.mp hp₁'
    let d : ℤ × ℤ := (p₁.1 - p₀.1, p₁.2 - p₀.2)
    have hd_ne : d ≠ (0, 0) := fun h0 => hp₁_ne (Prod.ext (by linarith [congrArg Prod.fst h0]) (by linarith [congrArg Prod.snd h0]))
    set g : ℕ := Int.gcd d.1 d.2
    have hg_pos : 0 < g := by
      by_contra h0; obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp (by omega : g = 0); exact hd_ne (Prod.ext h1 h2)
    let v : ℤ × ℤ := (d.1 / (g : ℤ), d.2 / (g : ℤ))
    have hv1 : (g : ℤ) * v.1 = d.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    have hv2 : (g : ℤ) * v.2 = d.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
    have hv_ne : v ≠ (0, 0) := fun h0 => hd_ne (Prod.ext (by rw [← hv1, h0]; simp) (by rw [← hv2, h0]; simp))
    have hv_prim : Int.gcd v.1 v.2 = 1 := by
      set h : ℕ := Int.gcd v.1 v.2
      have hdiv1 : ((g * h : ℕ) : ℤ) ∣ d.1 := by rw [Nat.cast_mul, ← hv1]; exact mul_dvd_mul_left (g : ℤ) (Int.gcd_dvd_left _ _)
      have hdiv2 : ((g * h : ℕ) : ℤ) ∣ d.2 := by rw [Nat.cast_mul, ← hv2]; exact mul_dvd_mul_left (g : ℤ) (Int.gcd_dvd_right _ _)
      have hle : g * h ≤ g := Nat.le_of_dvd hg_pos (by exact_mod_cast Int.dvd_gcd hdiv1 hdiv2)
      have hh_pos : 0 < h := by
        by_contra h0; obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp (by omega : h = 0); exact hv_ne (Prod.ext h1 h2)
      nlinarith only [hle, hg_pos, hh_pos]
    obtain ⟨hlin, hdet⟩ := addEquiv_z2_matrix φ
    have hline_S₀ : ∀ p ∈ S₀, ∃ m : ℤ, p = (p₀.1 + m * v.1, p₀.2 + m * v.2) := by
      intro p hp
      have hq0 := hline (φ p₀ + t) (Finset.mem_filter.mp hp₀).2
      have hq1 := hline (φ p₁ + t) (Finset.mem_filter.mp hp₁).2
      have hqp := hline (φ p + t) (Finset.mem_filter.mp hp).2
      let w : ℤ × ℤ := φ (p - p₀); let w₁ : ℤ × ℤ := φ (p₁ - p₀)
      have hw_eq : w = (φ p + t) - (φ p₀ + t) := by dsimp only [w]; rw [map_sub]; exact (add_sub_add_right_eq_sub _ _ _).symm
      have hw1_eq : w₁ = (φ p₁ + t) - (φ p₀ + t) := by dsimp only [w₁]; rw [map_sub]; exact (add_sub_add_right_eq_sub _ _ _).symm
      have hw_dot : u.1 * (w.1 : ℝ) + u.2 * (w.2 : ℝ) = 0 := by
        have h1 : (w.1 : ℝ) = ((φ p + t).1 : ℝ) - ((φ p₀ + t).1 : ℝ) := by exact_mod_cast congrArg Prod.fst hw_eq
        have h2 : (w.2 : ℝ) = ((φ p + t).2 : ℝ) - ((φ p₀ + t).2 : ℝ) := by exact_mod_cast congrArg Prod.snd hw_eq
        rw [h1, h2]; linarith
      have hw1_dot : u.1 * (w₁.1 : ℝ) + u.2 * (w₁.2 : ℝ) = 0 := by
        have h1 : (w₁.1 : ℝ) = ((φ p₁ + t).1 : ℝ) - ((φ p₀ + t).1 : ℝ) := by exact_mod_cast congrArg Prod.fst hw1_eq
        have h2 : (w₁.2 : ℝ) = ((φ p₁ + t).2 : ℝ) - ((φ p₀ + t).2 : ℝ) := by exact_mod_cast congrArg Prod.snd hw1_eq
        rw [h1, h2]; linarith
      have hdet_wR : (w.1 : ℝ) * (w₁.2 : ℝ) - (w.2 : ℝ) * (w₁.1 : ℝ) = 0 := by
        by_cases hu1 : u.1 ≠ 0
        · apply mul_left_cancel₀ hu1
          calc u.1 * ((w.1 : ℝ) * (w₁.2 : ℝ) - (w.2 : ℝ) * (w₁.1 : ℝ))
              = (u.1 * (w.1 : ℝ) + u.2 * (w.2 : ℝ)) * (w₁.2 : ℝ) - (u.1 * (w₁.1 : ℝ) + u.2 * (w₁.2 : ℝ)) * (w.2 : ℝ) := by ring
            _ = u.1 * 0 := by rw [hw_dot, hw1_dot]; ring
        · push Not at hu1; have hu2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext hu1 h2)
          apply mul_left_cancel₀ hu2
          calc u.2 * ((w.1 : ℝ) * (w₁.2 : ℝ) - (w.2 : ℝ) * (w₁.1 : ℝ))
              = (u.1 * (w₁.1 : ℝ) + u.2 * (w₁.2 : ℝ)) * (w.1 : ℝ) - (u.1 * (w.1 : ℝ) + u.2 * (w.2 : ℝ)) * (w₁.1 : ℝ) := by ring
            _ = u.2 * 0 := by rw [hw_dot, hw1_dot]; ring
      have hdet_w : w.1 * w₁.2 - w.2 * w₁.1 = 0 := by exact_mod_cast hdet_wR
      have hdet_mul : w.1 * w₁.2 - w.2 * w₁.1 =
          ((φ (1, 0)).1 * (φ (0, 1)).2 - (φ (1, 0)).2 * (φ (0, 1)).1) * ((p.1 - p₀.1) * d.2 - (p.2 - p₀.2) * d.1) := by
        dsimp only [w, w₁, d]; rw [hlin (p - p₀), hlin (p₁ - p₀)]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [hdet_mul] at hdet_w
      have hdet_d : (p.1 - p₀.1) * d.2 - (p.2 - p₀.2) * d.1 = 0 := by rcases hdet with h | h <;> rw [h] at hdet_w <;> linarith
      have hdet_v : (p.1 - p₀.1) * v.2 = (p.2 - p₀.2) * v.1 := by
        have hmul : (g : ℤ) * ((p.1 - p₀.1) * v.2 - (p.2 - p₀.2) * v.1) = 0 := by
          calc (g : ℤ) * ((p.1 - p₀.1) * v.2 - (p.2 - p₀.2) * v.1)
              = (p.1 - p₀.1) * ((g : ℤ) * v.2) - (p.2 - p₀.2) * ((g : ℤ) * v.1) := by ring
            _ = 0 := by rw [hv1, hv2, hdet_d]
        linarith [(mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hg_pos.ne' : (g : ℤ) ≠ 0)]
      have hbez : v.1 * Int.gcdA v.1 v.2 + v.2 * Int.gcdB v.1 v.2 = 1 := by
        have := Int.gcd_eq_gcd_ab v.1 v.2; rw [hv_prim] at this; norm_num at this; linarith
      refine ⟨(p.1 - p₀.1) * Int.gcdA v.1 v.2 + (p.2 - p₀.2) * Int.gcdB v.1 v.2, Prod.ext ?_ ?_⟩
      · calc p.1 = p₀.1 + (p.1 - p₀.1) * (v.1 * Int.gcdA v.1 v.2 + v.2 * Int.gcdB v.1 v.2) := by rw [hbez, mul_one]; ring
          _ = p₀.1 + (p.1 - p₀.1) * Int.gcdA v.1 v.2 * v.1 + ((p.1 - p₀.1) * v.2) * Int.gcdB v.1 v.2 := by ring
          _ = p₀.1 + ((p.1 - p₀.1) * Int.gcdA v.1 v.2 + (p.2 - p₀.2) * Int.gcdB v.1 v.2) * v.1 := by rw [hdet_v]; ring
      · calc p.2 = p₀.2 + (p.2 - p₀.2) * (v.1 * Int.gcdA v.1 v.2 + v.2 * Int.gcdB v.1 v.2) := by rw [hbez, mul_one]; ring
          _ = p₀.2 + ((p.2 - p₀.2) * v.1) * Int.gcdA v.1 v.2 + (p.2 - p₀.2) * Int.gcdB v.1 v.2 * v.2 := by ring
          _ = p₀.2 + ((p.1 - p₀.1) * Int.gcdA v.1 v.2 + (p.2 - p₀.2) * Int.gcdB v.1 v.2) * v.2 := by rw [← hdet_v]; ring
    obtain ⟨T, hTna, hTcard, hTbd⟩ := ellipseFinset_line_1d ha hΔ hS₀_E hS₀_na p₀ v hv_ne hline_S₀
    exact ⟨T, hTna, hTcard.trans hS₀_card, hTbd⟩
private lemma balancing_or_subinterval_1d {L : ℕ} (hL : 1 ≤ L) {A : Finset ℤ}
    (hA : ∀ x ∈ A, 0 ≤ x ∧ x < (L : ℤ)) (hm : 20 ≤ A.card) :
    (∃ S ⊆ A, (A.card : ℝ) / 10 ≤ (S.card : ℝ) ∧
      ∃ lo : ℤ, ∀ x ∈ S, lo ≤ x ∧ x < lo + ((L / 600 + 1 : ℕ) : ℤ)) ∨
    (∃ a₀ ∈ A, ∃ p : ℤ → ℝ,
      (∀ x ∈ A.erase a₀, (1 : ℝ) / 8000 ≤ p x ∧ p x ≤ 1 / 4) ∧
      ∑ x ∈ A.erase a₀, p x * ((x : ℝ) - (a₀ : ℝ)) = 0) := by
  classical
  obtain ⟨ls, hnd, hlen, hmem, hsort⟩ := exists_lex_sorted_list A (fun x => (x : ℝ)) (fun _ => 0)
  set m : ℕ := A.card; set k : ℕ := m / 2
  have hk_lt : k < ls.length := by omega
  let a₀ : ℤ := ls[k]; have ha₀A : a₀ ∈ A := (hmem a₀).mp (List.getElem_mem hk_lt)
  let Alo : Finset ℤ := A.filter fun x => x < a₀; let Ahi : Finset ℤ := A.filter fun x => a₀ < x
  have hlt_ord : ∀ (i j : ℕ) (hi : i < ls.length) (hj : j < ls.length), i < j → ls[i] < ls[j] := by
    intro i j hi hj hij
    have hleZ : ls[i] ≤ ls[j] := by exact_mod_cast (hsort i j hi hj hij.le).1
    have hne : ls[i] ≠ ls[j] := fun h => absurd ((List.Nodup.getElem_inj_iff hnd).mp h) (by omega)
    omega
  have hAlo_card : k ≤ Alo.card := by
    have hsub : (Finset.range k).image (fun i => if h : i < ls.length then ls[i] else 0) ⊆ Alo := by
      intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hil : i < ls.length := by have := Finset.mem_range.mp hi; omega
      simp only [hil, ↓reduceDIte]; exact Finset.mem_filter.mpr ⟨(hmem _).mp (List.getElem_mem hil), hlt_ord i k hil hk_lt (Finset.mem_range.mp hi)⟩
    have hinj : Set.InjOn (fun i => if h : i < ls.length then ls[i] else 0) (Finset.range k : Set ℕ) := by
      intro i₁ h₁ i₂ h₂ heq
      have hi1 : i₁ < ls.length := by have := Finset.mem_range.mp h₁; omega
      have hi2 : i₂ < ls.length := by have := Finset.mem_range.mp h₂; omega
      simp only [hi1, hi2, ↓reduceDIte] at heq; exact (List.Nodup.getElem_inj_iff hnd).mp heq
    have := Finset.card_le_card hsub; rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  have hAhi_card : m - 1 - k ≤ Ahi.card := by
    have hsub : (Finset.Ioo k ls.length).image (fun i => if h : i < ls.length then ls[i] else 0) ⊆ Ahi := by
      intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨hki, hil⟩ := Finset.mem_Ioo.mp hi
      simp only [hil, ↓reduceDIte]; exact Finset.mem_filter.mpr ⟨(hmem _).mp (List.getElem_mem hil), hlt_ord k i hk_lt hil hki⟩
    have hinj : Set.InjOn (fun i => if h : i < ls.length then ls[i] else 0) (Finset.Ioo k ls.length : Set ℕ) := by
      intro i₁ h₁ i₂ h₂ heq
      simp only [(Finset.mem_Ioo.mp h₁).2, (Finset.mem_Ioo.mp h₂).2, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hnd).mp heq
    have := Finset.card_le_card hsub; rw [Finset.card_image_of_injOn hinj, Nat.card_Ioo] at this; omega
  have hdisj : Disjoint Alo Ahi := by
    rw [Finset.disjoint_left]; intro x h1 h2; have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : Alo ∪ Ahi = A.erase a₀ := by
    ext x; simp only [Alo, Ahi, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]; constructor
    · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩) <;> exact ⟨by omega, hx⟩
    · rintro ⟨hne, hx⟩; rcases lt_or_gt_of_ne hne with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
  set Slo : ℝ := ∑ x ∈ Alo, ((a₀ : ℝ) - (x : ℝ)); set Shi : ℝ := ∑ x ∈ Ahi, ((x : ℝ) - (a₀ : ℝ))
  have hSlo_pos : 0 < Slo := Finset.sum_pos (fun x hx => by
    have hlt : (x : ℝ) < (a₀ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2
    linarith only [hlt]) (Finset.card_pos.mp (by omega))
  have hShi_pos : 0 < Shi := Finset.sum_pos (fun x hx => by
    have hgt : (a₀ : ℝ) < (x : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2
    linarith only [hgt]) (Finset.card_pos.mp (by omega))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hSlo_ub : Slo ≤ (m : ℝ) * (L : ℝ) :=
    le_trans (Finset.sum_le_sum fun x hx => by
      have h1 := hA x (Finset.mem_filter.mp hx).1; have h2 := hA a₀ ha₀A
      have h3 : ((a₀ - x : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : a₀ - x ≤ (L : ℤ))
      push_cast at h3; exact h3)
      (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hL_pos.le)
  have hShi_ub : Shi ≤ (m : ℝ) * (L : ℝ) :=
    le_trans (Finset.sum_le_sum fun x hx => by
      have h1 := hA x (Finset.mem_filter.mp hx).1; have h2 := hA a₀ ha₀A
      have h3 : ((x - a₀ : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : x - a₀ ≤ (L : ℤ))
      push_cast at h3; exact h3)
      (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hL_pos.le)
  by_cases hbal1 : Shi ≤ 2000 * Slo ∧ Slo ≤ 2000 * Shi
  · right
    by_cases hle : Slo ≤ Shi
    · let p : ℤ → ℝ := fun x => if x < a₀ then 1 / 4 else (1 / 4) * (Slo / Shi)
      refine ⟨a₀, ha₀A, p, fun x _ => ?_, ?_⟩
      · dsimp only [p]; split_ifs
        · constructor <;> norm_num
        · exact ⟨by rw [show (1 : ℝ) / 8000 = (1 / 4) * (1 / 2000) by norm_num]; exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by norm_num) hShi_pos).mpr (by linarith only [hbal1.1])) (by norm_num),
            by linarith only [(div_le_one hShi_pos).mpr hle]⟩
      · rw [← hunion, Finset.sum_union hdisj]
        have h1 : ∑ x ∈ Alo, p x * ((x : ℝ) - (a₀ : ℝ)) = -(1 / 4 : ℝ) * Slo := by
          rw [show ∑ x ∈ Alo, p x * ((x : ℝ) - (a₀ : ℝ)) = ∑ x ∈ Alo, (-(1 / 4 : ℝ)) * ((a₀ : ℝ) - (x : ℝ)) from
            Finset.sum_congr rfl fun x hx => by simp only [p, (Finset.mem_filter.mp hx).2, ↓reduceIte]; ring, ← Finset.mul_sum]
        have h2 : ∑ x ∈ Ahi, p x * ((x : ℝ) - (a₀ : ℝ)) = (1 / 4 : ℝ) * (Slo / Shi) * Shi := by
          rw [show ∑ x ∈ Ahi, p x * ((x : ℝ) - (a₀ : ℝ)) = ∑ x ∈ Ahi, ((1 / 4 : ℝ) * (Slo / Shi)) * ((x : ℝ) - (a₀ : ℝ)) from
            Finset.sum_congr rfl fun x hx => by have := (Finset.mem_filter.mp hx).2; simp only [p, show ¬(x < a₀) by omega, ↓reduceIte], ← Finset.mul_sum]
        rw [h1, h2, mul_assoc, div_mul_cancel₀ _ hShi_pos.ne']; ring
    · push Not at hle
      let p : ℤ → ℝ := fun x => if x < a₀ then (1 / 4) * (Shi / Slo) else 1 / 4
      refine ⟨a₀, ha₀A, p, fun x _ => ?_, ?_⟩
      · dsimp only [p]; split_ifs
        · exact ⟨by rw [show (1 : ℝ) / 8000 = (1 / 4) * (1 / 2000) by norm_num]; exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by norm_num) hSlo_pos).mpr (by linarith only [hbal1.2])) (by norm_num),
            by linarith only [(div_le_one hSlo_pos).mpr hle.le]⟩
        · constructor <;> norm_num
      · rw [← hunion, Finset.sum_union hdisj]
        have h1 : ∑ x ∈ Alo, p x * ((x : ℝ) - (a₀ : ℝ)) = -((1 / 4 : ℝ) * (Shi / Slo)) * Slo := by
          rw [show ∑ x ∈ Alo, p x * ((x : ℝ) - (a₀ : ℝ)) = ∑ x ∈ Alo, (-((1 / 4 : ℝ) * (Shi / Slo))) * ((a₀ : ℝ) - (x : ℝ)) from
            Finset.sum_congr rfl fun x hx => by simp only [p, (Finset.mem_filter.mp hx).2, ↓reduceIte]; ring, ← Finset.mul_sum]
        have h2 : ∑ x ∈ Ahi, p x * ((x : ℝ) - (a₀ : ℝ)) = (1 / 4 : ℝ) * Shi := by
          rw [show ∑ x ∈ Ahi, p x * ((x : ℝ) - (a₀ : ℝ)) = ∑ x ∈ Ahi, (1 / 4 : ℝ) * ((x : ℝ) - (a₀ : ℝ)) from
            Finset.sum_congr rfl fun x hx => by have := (Finset.mem_filter.mp hx).2; simp only [p, show ¬(x < a₀) by omega, ↓reduceIte], ← Finset.mul_sum]
        rw [h1, h2, neg_mul, mul_assoc, div_mul_cancel₀ _ hSlo_pos.ne']; ring
  · left
    rw [not_and_or, not_le, not_le] at hbal1
    rcases hbal1 with hlo_small | hhi_small
    · let S : Finset ℤ := Alo.filter fun x => (a₀ : ℝ) - (x : ℝ) ≤ (L : ℝ) / 600
      let B : Finset ℤ := Alo.filter fun x => ¬((a₀ : ℝ) - (x : ℝ) ≤ (L : ℝ) / 600)
      have hB_le : (B.card : ℝ) * ((L : ℝ) / 600) ≤ Slo :=
        calc (B.card : ℝ) * ((L : ℝ) / 600) = ∑ _x ∈ B, ((L : ℝ) / 600) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ B, ((a₀ : ℝ) - (x : ℝ)) := Finset.sum_le_sum fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)
          _ ≤ Slo := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => by
              have hlt : (x : ℝ) < (a₀ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2
              linarith only [hlt]
      have hB_card : (B.card : ℝ) < 3 / 10 * (m : ℝ) :=
        lt_of_mul_lt_mul_right (by linarith only [hB_le, hlo_small, hShi_ub] : (B.card : ℝ) * ((L : ℝ) / 600) < (3 / 10 * (m : ℝ)) * ((L : ℝ) / 600)) (div_nonneg hL_pos.le (by norm_num))
      have hsplit : Alo.card = S.card + B.card := by
        have hd : Disjoint S B := by rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hu : S ∪ B = Alo := by ext x; simp only [S, B, Finset.mem_union, Finset.mem_filter]; tauto
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hS_ge : (m : ℝ) / 10 ≤ (S.card : ℝ) := by
        have h1 : (m : ℝ) ≤ 2 * (Alo.card : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * Alo.card + 1)
        have h2 : (Alo.card : ℝ) = (S.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hsplit
        have h3 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      refine ⟨S, Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _), hS_ge,
        a₀ - ((L / 600 : ℕ) : ℤ), fun x hx => ?_⟩
      obtain ⟨hxlo, hle⟩ := Finset.mem_filter.mp hx; have hlt := (Finset.mem_filter.mp hxlo).2
      have hmulZ : (a₀ - x) * 600 ≤ (L : ℤ) := by exact_mod_cast (by push_cast; linarith : ((a₀ - x : ℤ) : ℝ) * 600 ≤ (L : ℝ))
      push_cast; omega
    · let S : Finset ℤ := Ahi.filter fun x => (x : ℝ) - (a₀ : ℝ) ≤ (L : ℝ) / 600
      let B : Finset ℤ := Ahi.filter fun x => ¬((x : ℝ) - (a₀ : ℝ) ≤ (L : ℝ) / 600)
      have hB_le : (B.card : ℝ) * ((L : ℝ) / 600) ≤ Shi :=
        calc (B.card : ℝ) * ((L : ℝ) / 600) = ∑ _x ∈ B, ((L : ℝ) / 600) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ B, ((x : ℝ) - (a₀ : ℝ)) := Finset.sum_le_sum fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)
          _ ≤ Shi := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => by
              have hgt : (a₀ : ℝ) < (x : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2
              linarith only [hgt]
      have hB_card : (B.card : ℝ) < 3 / 10 * (m : ℝ) :=
        lt_of_mul_lt_mul_right (by linarith only [hB_le, hhi_small, hSlo_ub] : (B.card : ℝ) * ((L : ℝ) / 600) < (3 / 10 * (m : ℝ)) * ((L : ℝ) / 600)) (div_nonneg hL_pos.le (by norm_num))
      have hsplit : Ahi.card = S.card + B.card := by
        have hd : Disjoint S B := by rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hu : S ∪ B = Ahi := by ext x; simp only [S, B, Finset.mem_union, Finset.mem_filter]; tauto
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hS_ge : (m : ℝ) / 10 ≤ (S.card : ℝ) := by
        have h1 : (m : ℝ) ≤ 2 * (Ahi.card : ℝ) + 2 := by exact_mod_cast (by omega : m ≤ 2 * Ahi.card + 2)
        have h2 : (Ahi.card : ℝ) = (S.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hsplit
        have h3 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      refine ⟨S, Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _), hS_ge, a₀, fun x hx => ?_⟩
      obtain ⟨hxhi, hle⟩ := Finset.mem_filter.mp hx; have hgt := (Finset.mem_filter.mp hxhi).2
      have hmulZ : (x - a₀) * 600 ≤ (L : ℤ) := by exact_mod_cast (by push_cast; linarith : ((x - a₀ : ℤ) : ℝ) * 600 ≤ (L : ℝ))
      push_cast; omega
private lemma step_1d_lines {N m : ℕ} {a₀ : ℤ} {A S₁ : Finset ℤ} {S : Finset (ℤ × ℤ)}
    {α : Fin 1 → ℝ} {R : ℝ} {e₁ : ℤ × ℤ}
    (hN10000 : 10000 ≤ N) (hNpos : (0 : ℝ) < (N : ℝ)) (hm_nat : 1000 ≤ m) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hgt : bigC * (N : ℝ) ^ ((45 : ℝ) / 100) < (m : ℝ))
    (hA : ∀ x ∈ A, 0 ≤ x ∧ x < (N : ℤ))
    (hS₁_sub : S₁ ⊆ (A.erase a₀).image (· + (-a₀))) (hS₁_na : NonAvg S₁)
    (hS_card : S.card = S₁.card) (hS_98 : (98 : ℝ) / 100 * (m : ℝ) ≤ (S.card : ℝ))
    (hS_mem : ∀ x ∈ S₁, (x, round (α 0 * (x : ℝ))) ∈ S)
    (hS_para : ∀ p ∈ S, |(p.1 : ℝ) - 0| ≤ (N : ℝ) ∧ |(p.2 : ℝ) - 0 - α 0 * ((p.1 : ℝ) - 0)| ≤ R)
    (hR_pos : 0 < R) (hR_ub : R ≤ (10 : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ ((3 : ℝ) / 200) / (m : ℝ) ^ ((1 : ℝ) / 2))
    (hα_half : ∀ i : Fin 1, |α i| ≤ 1 / 2)
    (hi₀_m : 1 / (20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ)) < |α 0|)
    (hm12_lb : (10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((45 : ℝ) / 200) ≤ (m : ℝ) ^ ((1 : ℝ) / 2))
    (hline0 : ∀ p ∈ S, ∃ t : ℤ, p = (t * e₁.1, t * e₁.2))
    (ih1 : ∀ L : ℕ, 1 ≤ L → L < N → ∀ B : Finset ℤ, NonAvg B →
      (∀ x ∈ B, 0 ≤ x ∧ x < (L : ℤ)) → (B.card : ℝ) ≤ bigC * (L : ℝ) ^ ((45 : ℝ) / 100)) : False := by
  classical
  have hCpos : 0 < bigC := bigC_pos
  by_cases he10 : e₁.1 = 0
  · have hS1_sub0 : S₁ ⊆ {0} := fun x hx => by
      obtain ⟨t, ht⟩ := hline0 _ (hS_mem x hx)
      exact Finset.mem_singleton.mpr (by have := congrArg Prod.fst ht; rw [he10, mul_zero] at this; exact this)
    have hc1 : (S.card : ℝ) ≤ 1 := by
      exact_mod_cast (show S.card ≤ 1 by rw [hS_card]; exact le_trans (Finset.card_le_card hS1_sub0) (by simp))
    have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10 ≤ m)
    linarith only [hS_98, hc1, hm10]
  · by_cases he1_big : 2 ≤ |e₁.1|
    · let Tset : Finset ℤ := S₁.image (· / e₁.1)
      let mulE : ℤ →+ ℤ := { toFun := fun t => t * e₁.1, map_zero' := zero_mul _, map_add' := fun x y => add_mul x y _ }
      have hmulE_inj : Function.Injective mulE := fun _ _ h => mul_right_cancel₀ he10 h
      have hT_img : Tset.image (fun t => (0 : ℤ) + mulE t) = S₁ := by
        ext x; simp only [Tset, Finset.mem_image, zero_add, mulE, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          obtain ⟨t, ht⟩ := hline0 _ (hS_mem y hy)
          have hy' : y = t * e₁.1 := congrArg Prod.fst ht; rwa [hy', Int.mul_ediv_cancel _ he10, ← hy']
        · intro hx; obtain ⟨t, ht⟩ := hline0 _ (hS_mem x hx)
          have hx' : x = t * e₁.1 := congrArg Prod.fst ht; exact ⟨t, ⟨x, hx, by rw [hx', Int.mul_ediv_cancel _ he10]⟩, hx'.symm⟩
      have hTna : NonAvg Tset := NonAvg.of_affine_inj mulE hmulE_inj 0 (hT_img.symm ▸ hS₁_na)
      have hTcard : Tset.card = S.card := by
        rw [hS_card, ← hT_img, Finset.card_image_of_injective _ (fun _ _ h => hmulE_inj (add_left_cancel h))]
      have hTne : Tset.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (by rw [hTcard]; linarith only [hS_98, hm_pos] : (0 : ℝ) < (Tset.card : ℝ)))
      let tmin : ℤ := Tset.min' hTne; let tmax : ℤ := Tset.max' hTne
      have hmem_S1 : ∀ t ∈ Tset, t * e₁.1 ∈ S₁ := fun t ht => by rw [← hT_img]; exact Finset.mem_image.mpr ⟨t, ht, by simp [mulE]⟩
      have hdiff : tmax - tmin < (N : ℤ) / 2 + 1 := by
        obtain ⟨a1, ha1, heq1⟩ := Finset.mem_image.mp (hS₁_sub (hmem_S1 tmin (Finset.min'_mem Tset hTne)))
        obtain ⟨a2, ha2, heq2⟩ := Finset.mem_image.mp (hS₁_sub (hmem_S1 tmax (Finset.max'_mem Tset hTne)))
        have ha1b := hA a1 (Finset.mem_of_mem_erase ha1); have ha2b := hA a2 (Finset.mem_of_mem_erase ha2)
        have hgap : |(tmax - tmin) * e₁.1| < (N : ℤ) := by
          rw [show (tmax - tmin) * e₁.1 = a2 - a1 by linarith, abs_lt]; constructor <;> omega
        have hdiff_nn : 0 ≤ tmax - tmin := sub_nonneg.mpr (Finset.min'_le Tset tmax (Finset.max'_mem Tset hTne))
        rw [abs_mul, abs_of_nonneg hdiff_nn] at hgap
        have := mul_le_mul_of_nonneg_left he1_big hdiff_nn; omega
      let L' : ℕ := N / 2 + 1; let T' : Finset ℤ := Tset.image (· + (-tmin))
      have hih := ih1 L' (by omega) (by dsimp only [L']; omega) T' (hTna.image_add (-tmin)) (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        have := Finset.min'_le Tset t ht; have := Finset.le_max' Tset t ht; dsimp only [L']; omega)
      rw [Finset.card_image_of_injective _ (add_left_injective (-tmin)), hTcard] at hih
      have hL'R : (L' : ℝ) ≤ (3 / 5 : ℝ) * (N : ℝ) := by
        have : (5 : ℝ) * (L' : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (by dsimp only [L']; omega : 5 * L' ≤ 3 * N)
        linarith only [this]
      exact rpow_shrink_contra (f := 3 / 5) (c := 98 / 100) bigC_pos hNpos (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num)
        hgt hL'R (by rw [show (45 : ℝ) / 100 = (9 : ℕ) / (20 : ℕ) by norm_num]; exact rpow_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by linarith only [hS_98, hih])
    · have he1_unit : e₁.1 = 1 ∨ e₁.1 = -1 := eq_or_eq_neg_of_abs_eq (by
        have h1 := Int.one_le_abs he10; have h2 : |e₁.1| < 2 := not_le.mp he1_big; omega)
      let q : ℤ := e₁.1 * e₁.2
      have hq_rel : ∀ p ∈ S, p.2 = q * p.1 := fun p hp => by
        obtain ⟨t, ht⟩ := hline0 p hp
        have hsq : e₁.1 * e₁.1 = 1 := by rcases he1_unit with h | h <;> rw [h] <;> norm_num
        calc p.2 = t * e₁.2 := congrArg Prod.snd ht
          _ = (e₁.1 * e₁.1) * (t * e₁.2) := by rw [hsq, one_mul]
          _ = q * p.1 := by rw [congrArg Prod.fst ht]; dsimp only [q]; ring
      have hR_tiny : R < 1 / 2 := by
        have h1 := div_le_div_of_nonneg_left (mul_nonneg (ten_pow_nonneg 4) (Real.rpow_nonneg hNpos.le ((3 : ℝ) / 200))) (mul_pos (ten_pow_pos 10) (Real.rpow_pos_of_pos hNpos ((45 : ℝ) / 200))) hm12_lb
        have hpow_le : (N : ℝ) ^ ((3 : ℝ) / 200) ≤ (N : ℝ) ^ ((45 : ℝ) / 200) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        have h2 : (10 : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ ((3 : ℝ) / 200) < (1 / 2 : ℝ) * ((10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((45 : ℝ) / 200)) := by
          have h10 : (10 : ℝ) ^ (4 : ℕ) < (1 / 2 : ℝ) * (10 : ℝ) ^ (10 : ℕ) := by norm_num
          have hA1 := mul_lt_mul_of_pos_right h10 (Real.rpow_pos_of_pos hNpos ((45 : ℝ) / 200))
          have hA2 := mul_le_mul_of_nonneg_left hpow_le (ten_pow_nonneg 4)
          linarith only [hA1, hA2]
        linarith only [hR_ub, h1, (div_lt_iff₀ (mul_pos (ten_pow_pos 10) (Real.rpow_pos_of_pos hNpos _))).mpr h2]
      by_cases hq0 : q ≠ 0
      · have hS1_sub0 : S₁ ⊆ {0} := fun x hx => by
          have hpS := hS_mem x hx
          have h2 := (hS_para _ hpS).2; rw [sub_zero, sub_zero, hq_rel _ hpS, Int.cast_mul] at h2
          rw [show (q : ℝ) * (x : ℝ) - α 0 * (x : ℝ) = ((q : ℝ) - α 0) * (x : ℝ) by ring, abs_mul] at h2
          have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
          have hqa : 1 / 2 ≤ |(q : ℝ) - α 0| := by linarith only [hq1, abs_sub_abs_le_abs_sub (q : ℝ) (α 0), hα_half 0]
          have hx_lt1 : |(x : ℝ)| < 1 := by nlinarith only [h2, hqa, hR_tiny, abs_nonneg (x : ℝ)]
          have hx0 : |x| < 1 := by exact_mod_cast hx_lt1
          rw [abs_lt] at hx0; exact Finset.mem_singleton.mpr (by omega)
        have hc1 : (S.card : ℝ) ≤ 1 := by
          exact_mod_cast (show S.card ≤ 1 by rw [hS_card]; exact le_trans (Finset.card_le_card hS1_sub0) (by simp))
        have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10 ≤ m)
        linarith only [hS_98, hc1, hm10]
      · push Not at hq0
        have hm16_lb : (10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((15 : ℝ) / 200) ≤ (m : ℝ) ^ ((1 : ℝ) / 6) := by
          have h1 := Real.rpow_le_rpow (mul_nonneg bigC_pos.le (Real.rpow_nonneg hNpos.le _)) hgt.le (by norm_num : (0 : ℝ) ≤ 1 / 6)
          rw [Real.mul_rpow bigC_pos.le (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le,
            show (45 : ℝ) / 100 * (1 / 6) = 15 / 200 by norm_num] at h1
          exact le_trans (mul_le_mul_of_nonneg_right (ten_pow_le_bigC_rpow (by norm_num)) (Real.rpow_nonneg hNpos.le _)) h1
        have hx_small : ∀ x ∈ S₁, |(x : ℝ)| < (N : ℝ) / 1000 := fun x hx => by
          have hpS := hS_mem x hx
          have h2 := (hS_para _ hpS).2
          rw [sub_zero, sub_zero, hq_rel _ hpS, hq0, zero_mul, Int.cast_zero, zero_sub, abs_neg, abs_mul] at h2
          have hden_pos : 0 < 20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hm_pos _)) hNpos
          have hα_pos : 0 < |α 0| := lt_of_le_of_lt (div_nonneg zero_le_one hden_pos.le) hi₀_m
          have h3 : R / |α 0| < 20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) * R := by
            have h := div_lt_div_of_pos_left hR_pos (div_pos zero_lt_one hden_pos) hi₀_m
            rw [one_div, div_inv_eq_mul, mul_comm] at h; exact h
          have hmul_x : |(x : ℝ)| < 20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) * R := lt_of_le_of_lt ((le_div_iff₀' hα_pos).mpr h2) h3
          have hprod : 20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) * R ≤
              2 * (10 : ℝ) ^ (5 : ℕ) * (N : ℝ) ^ ((203 : ℝ) / 200) / (m : ℝ) ^ ((1 : ℝ) / 6) := by
            have hR1 := mul_le_mul_of_nonneg_left hR_ub hden_pos.le
            have hpm : (m : ℝ) ^ ((1 : ℝ) / 3) / (m : ℝ) ^ ((1 : ℝ) / 2) = 1 / (m : ℝ) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_sub hm_pos, show (1 : ℝ) / 3 - 1 / 2 = -(1 / 6) by norm_num, Real.rpow_neg hm_pos.le, ← one_div]
            have hpN : (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 200) = (N : ℝ) ^ ((203 : ℝ) / 200) := by
              rw [show (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 200) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 200) by rw [Real.rpow_one],
                ← Real.rpow_add hNpos]; norm_num
            have heq : 20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) * ((10 : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ ((3 : ℝ) / 200) / (m : ℝ) ^ ((1 : ℝ) / 2)) =
                2 * (10 : ℝ) ^ (5 : ℕ) * ((N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 200)) * ((m : ℝ) ^ ((1 : ℝ) / 3) / (m : ℝ) ^ ((1 : ℝ) / 2)) := by ring
            rw [heq, hpN, hpm, mul_one_div] at hR1; exact hR1
          have hfinal : 2 * (10 : ℝ) ^ (5 : ℕ) * (N : ℝ) ^ ((203 : ℝ) / 200) / (m : ℝ) ^ ((1 : ℝ) / 6) ≤ (N : ℝ) / 1000 := by
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hm_pos _) (by norm_num)]
            have hN1 : (N : ℝ) ^ ((203 : ℝ) / 200) ≤ (N : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 200) := by
              rw [show (N : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 200) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 200) by rw [Real.rpow_one],
                ← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
            calc 2 * (10 : ℝ) ^ (5 : ℕ) * (N : ℝ) ^ ((203 : ℝ) / 200) * 1000
                = (2 * (10 : ℝ) ^ (5 : ℕ) * 1000) * (N : ℝ) ^ ((203 : ℝ) / 200) := by ring
              _ ≤ (10 : ℝ) ^ (10 : ℕ) * ((N : ℝ) * (N : ℝ) ^ ((15 : ℝ) / 200)) :=
                  mul_le_mul (by norm_num) hN1 (Real.rpow_nonneg hNpos.le _) (ten_pow_nonneg 10)
              _ = (N : ℝ) * ((10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((15 : ℝ) / 200)) := by ring
              _ ≤ (N : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 6) := mul_le_mul_of_nonneg_left hm16_lb hNpos.le
          linarith only [hmul_x, hprod, hfinal]
        let K : ℕ := N / 1000 + 1; let L' : ℕ := 2 * K; let T' : Finset ℤ := S₁.image (· + (K : ℤ))
        have hih := ih1 L' (by omega) (by dsimp only [L', K]; omega) T' (hS₁_na.image_add (K : ℤ)) (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          have hKR : (N : ℝ) / 1000 < (K : ℝ) := by
            have : (N : ℝ) < 1000 * (K : ℝ) := by exact_mod_cast (by dsimp only [K]; omega : N < 1000 * K)
            linarith only [this]
          have hyK : |y| < (K : ℤ) := by exact_mod_cast lt_trans (hx_small y hy) hKR
          rw [abs_lt] at hyK; dsimp only [L']; push_cast; omega)
        rw [Finset.card_image_of_injective _ (add_left_injective (K : ℤ)), ← hS_card] at hih
        have hL'R : (L' : ℝ) ≤ (1 / 400 : ℝ) * (N : ℝ) := by
          have : (400 : ℝ) * (L' : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp only [L', K]; omega : 400 * L' ≤ N)
          linarith only [this]
        exact rpow_shrink_contra (f := 1 / 400) (c := 98 / 100) bigC_pos hNpos (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num)
          hgt hL'R (by rw [show (45 : ℝ) / 100 = (9 : ℕ) / (20 : ℕ) by norm_num]; exact rpow_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by linarith only [hS_98, hih])
private lemma step_1d (N : ℕ) (hN : bigC ≤ (N : ℝ))
    (ih1 : ∀ L : ℕ, 1 ≤ L → L < N → ∀ A : Finset ℤ, NonAvg A →
      (∀ x ∈ A, 0 ≤ x ∧ x < (L : ℤ)) → (A.card : ℝ) ≤ bigC * (L : ℝ) ^ ((45 : ℝ) / 100))
    (ih2 : ∀ a b c cx cy : ℝ, 0 < a → 0 < a * c - b ^ 2 → (ellipseFinset a b c cx cy).card < N →
      ∀ A ⊆ ellipseFinset a b c cx cy, NonAvg A →
        (A.card : ℝ) ≤ bigC * ((ellipseFinset a b c cx cy).card : ℝ) ^ ((55 : ℝ) / 100))
    {A : Finset ℤ} (hAna : NonAvg A) (hA : ∀ x ∈ A, 0 ≤ x ∧ x < (N : ℤ)) :
    (A.card : ℝ) ≤ bigC * (N : ℝ) ^ ((45 : ℝ) / 100) := by
  classical
  by_contra hgt; push Not at hgt
  have hCpos : 0 < bigC := bigC_pos
  set m : ℕ := A.card
  have hN10000 : 10000 ≤ N := by
    have : (10000 : ℝ) ≤ (N : ℝ) := le_trans (le_trans (by norm_num : (10000 : ℝ) ≤ (10 : ℝ) ^ (4 : ℕ)) (ten_pow_le_bigC (by omega))) hN
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm_le_N : m ≤ N := by
    have hsub : A ⊆ Finset.Icc 0 ((N : ℤ) - 1) := fun x hx => Finset.mem_Icc.mpr ⟨(hA x hx).1, by have := (hA x hx).2; omega⟩
    have hc := Finset.card_le_card hsub; have hi := int_card_Icc 0 ((N : ℤ) - 1) (by omega); omega
  have hm_gt_C : bigC < (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((45 : ℝ) / 100) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 bigC_pos.le; linarith only [this, hgt]
  have hm_nat : 1000 ≤ m := by
    have : (1000 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_trans (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ (4 : ℕ)) (ten_pow_le_bigC (by omega))) hm_gt_C
    exact_mod_cast this.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rcases balancing_or_subinterval_1d (by omega : 1 ≤ N) hA (by omega : 20 ≤ m) with
    ⟨S, hSA, hScard, lo, hSbd⟩ | ⟨a₀, ha₀A, p, hp, hbal⟩
  · let L' : ℕ := N / 600 + 1
    let S' : Finset ℤ := S.image (· + (-lo))
    have hih := ih1 L' (by omega) (by dsimp only [L']; omega) S' ((hAna.subset hSA).image_add (-lo)) (fun x hx => by
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hx; have := hSbd y hyS; omega)
    rw [Finset.card_image_of_injective _ (add_left_injective (-lo))] at hih
    have hL'R : (L' : ℝ) ≤ (1 / 500 : ℝ) * (N : ℝ) := by
      have : (500 : ℝ) * (L' : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp only [L']; omega : 500 * L' ≤ N)
      linarith
    exact rpow_shrink_contra (f := 1 / 500) (c := 1 / 10) bigC_pos hNpos (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num)
      hgt hL'R (by rw [show (45 : ℝ) / 100 = (9 : ℕ) / (20 : ℕ) by norm_num]; exact rpow_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by linarith only [hScard, hih])
  · let e1 : ℤ ≃+ (Fin 1 → ℤ) :=
      { toFun := fun x _ => x, invFun := fun f => f 0, left_inv := fun _ => rfl,
        right_inv := fun f => by ext i; rw [Fin.eq_zero i], map_add' := fun _ _ => rfl }
    let B : Finset (Fin 1 → ℤ) := (A.erase a₀).image fun x => e1 (x - a₀)
    have hinjB : Function.Injective (fun x : ℤ => e1 (x - a₀)) := e1.injective.comp sub_left_injective
    have hB_card : B.card = m - 1 := by rw [Finset.card_image_of_injective _ hinjB, Finset.card_erase_of_mem ha₀A]
    have hB_zsf : ZeroSumFree B := by
      intro T hT hTne hsum
      refine hAna.zeroSumFree_shift ha₀A (T.image e1.symm) (fun z hz => ?_) (hTne.image _) ?_
      · obtain ⟨f, hfT, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT hfT)
        exact Finset.mem_image.mpr ⟨x, hx, e1.symm_apply_apply _⟩
      · rw [Finset.sum_image (fun _ _ _ _ h => e1.symm.injective h), ← map_sum, hsum, map_zero]
    have hBL : ∀ b ∈ B, ∀ i : Fin 1, |b i| ≤ (N : ℤ) := by
      intro b hb i; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have h1 := hA x (Finset.mem_of_mem_erase hx); have h2 := hA a₀ ha₀A
      dsimp only [e1, AddEquiv.coe_mk, Equiv.coe_fn_mk]; rw [abs_le]; constructor <;> omega
    let pB : (Fin 1 → ℤ) → ℝ := fun b => p (b 0 + a₀)
    have hpB_lo : ∀ b ∈ B, (1 : ℝ) / 8000 ≤ pB b := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb; simpa only [pB, e1, AddEquiv.coe_mk, Equiv.coe_fn_mk, sub_add_cancel] using (hp x hx).1
    have hpB_hi : ∀ b ∈ B, pB b ≤ 1 / 4 := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb; simpa only [pB, e1, AddEquiv.coe_mk, Equiv.coe_fn_mk, sub_add_cancel] using (hp x hx).2
    have hbalB : ∀ i : Fin 1, ∑ b ∈ B, pB b * (b i : ℝ) = 0 := by
      intro i; rw [Fin.eq_zero i, Finset.sum_image (fun _ _ _ _ h => hinjB h)]
      convert hbal using 2 with x; simp only [pB, e1, AddEquiv.coe_mk, Equiv.coe_fn_mk, sub_add_cancel, Int.cast_sub]
    have hB_half : (m : ℝ) / 2 ≤ (B.card : ℝ) := by
      have : (B.card : ℝ) = (m : ℝ) - 1 := by rw [hB_card]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      linarith
    have hB_le_N : (B.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : B.card ≤ N)
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
    have hexp_small : Real.exp (-((1 : ℝ) / 8000) * (B.card : ℝ)) ≤
        1 / (8 * (200 : ℝ) ^ 1 * (B.card : ℝ) ^ 1 * ∏ _i : Fin 1, (N : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, pow_one, pow_one, neg_mul, Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) hB_pos) hNpos)
      have h10_20 : (10 : ℝ) ^ (20 : ℕ) ≤ bigC := ten_pow_le_bigC (by omega)
      have hbase : (10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((45 : ℝ) / 100) ≤ (1 / 8000 : ℝ) * (B.card : ℝ) / 10 := by
        have h1 : (10 : ℝ) ^ (10 : ℕ) * 160000 ≤ bigC := le_trans (by norm_num : (10 : ℝ) ^ (10 : ℕ) * 160000 ≤ (10 : ℝ) ^ (20 : ℕ)) h10_20
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le ((45 : ℝ) / 100))
        linarith only [h2, hgt, hB_half]
      have hten := pow_ten_le_exp (mul_nonneg (by norm_num) hB_pos.le : (0 : ℝ) ≤ (1 / 8000 : ℝ) * (B.card : ℝ))
      have hpow10 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by norm_num) 10) (Real.rpow_nonneg hNpos.le _)) hbase 10
      have hrpow_N : (N : ℝ) ^ (2 : ℕ) ≤ ((N : ℝ) ^ ((45 : ℝ) / 100)) ^ 10 := by
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_natCast ((N : ℝ) ^ _) 10, ← Real.rpow_mul hNpos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have h8 : 8 * (200 : ℝ) * (B.card : ℝ) * (N : ℝ) ≤ ((10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((45 : ℝ) / 100)) ^ 10 := by
        rw [mul_pow]
        have h1600 : (1600 : ℝ) ≤ ((10 : ℝ) ^ (10 : ℕ)) ^ 10 := le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
        have hBN : (B.card : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by rw [sq]; exact mul_le_mul_of_nonneg_right hB_le_N hNpos.le
        have hm := mul_le_mul h1600 (le_trans hBN hrpow_N) (mul_nonneg hB_pos.le hNpos.le) (pow_nonneg (pow_nonneg (by norm_num) 10) 10)
        linarith only [hm]
      exact le_trans h8 (le_trans hpow10 hten)
    obtain ⟨α, B', hB'B, hα_half, ⟨i₀, hi₀⟩, hB'_card, hB'_dist⟩ :=
      fourier_lift (d := 1) (le_refl 1) (by omega) hB_zsf (by omega) (fun _ => N) (fun _ => by omega)
        hBL (by norm_num) (by norm_num) pB hpB_lo hpB_hi hbalB hexp_small
    rw [Fin.eq_zero i₀] at hi₀; simp only [Nat.cast_one, mul_one] at hi₀
    set R : ℝ := Real.sqrt (100 * Real.log (8 * (200 : ℝ) ^ 1 * (B.card : ℝ) ^ 1 * ∏ _i : Fin 1, (N : ℝ)) / (6 * ((1 : ℝ) / 8000) * (B.card : ℝ)))
    have hV1 : 8 * (200 : ℝ) ^ 1 * (B.card : ℝ) ^ 1 * ∏ _i : Fin 1, (N : ℝ) = 1600 * (B.card : ℝ) * (N : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    have hBN_ge1 : (1 : ℝ) ≤ (B.card : ℝ) * (N : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ B.card)) (by exact_mod_cast (by omega : 1 ≤ N))
    have hR_pos : 0 < R := by
      apply Real.sqrt_pos.mpr; rw [hV1]
      have hlog : 0 < Real.log (1600 * (B.card : ℝ) * (N : ℝ)) := Real.log_pos (by linarith only [hBN_ge1])
      exact div_pos (mul_pos (by norm_num) hlog) (mul_pos (by norm_num) hB_pos)
    have hR_ub : R ≤ (10 : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ ((3 : ℝ) / 200) / (m : ℝ) ^ ((1 : ℝ) / 2) := by
      have hV_le : 1600 * (B.card : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ (3 : ℕ) := by
        have h1 : 1600 * (B.card : ℝ) ≤ (N : ℝ) * (N : ℝ) := mul_le_mul (by exact_mod_cast (by omega : 1600 ≤ N)) hB_le_N hB_pos.le hNpos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hNpos.le
        have : (N : ℝ) * (N : ℝ) * (N : ℝ) = (N : ℝ) ^ (3 : ℕ) := by ring
        linarith
      have hlog_ub : Real.log (1600 * (B.card : ℝ) * (N : ℝ)) ≤ 100 * (N : ℝ) ^ ((3 : ℝ) / 100) := by
        calc Real.log (1600 * (B.card : ℝ) * (N : ℝ)) ≤ Real.log ((N : ℝ) ^ (3 : ℕ)) := Real.log_le_log (mul_pos (mul_pos (by norm_num) hB_pos) hNpos) hV_le
          _ ≤ ((N : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 100) / ((1 : ℝ) / 100) := log_le_rpow_div (pow_pos hNpos 3) (by norm_num)
          _ = 100 * (N : ℝ) ^ ((3 : ℝ) / 100) := by rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNpos.le]; norm_num; ring
      have hR2_le : R ^ 2 ≤ ((10 : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ ((3 : ℝ) / 200) / (m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        have hsq : R ^ 2 = 100 * Real.log (1600 * (B.card : ℝ) * (N : ℝ)) / (6 * ((1 : ℝ) / 8000) * (B.card : ℝ)) := by
          dsimp only [R]; rw [hV1]; exact Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hBN_ge1]))) (mul_nonneg (by norm_num) hB_pos.le))
        rw [hsq, div_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hNpos.le,
          ← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul hm_pos.le]
        norm_num
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hB_pos) hm_pos]
        have h1 : 100 * Real.log (1600 * (B.card : ℝ) * (N : ℝ)) * (m : ℝ) ≤ 10000 * (N : ℝ) ^ ((3 : ℝ) / 100) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hlog_ub]) hm_pos.le
        have h2 : 10000 * (N : ℝ) ^ ((3 : ℝ) / 100) * (m : ℝ) ≤
            (10 : ℝ) ^ (8 : ℕ) * (N : ℝ) ^ ((3 : ℝ) / 100) * ((3 : ℝ) / 8000 * (m : ℝ)) := by
          have hc : (10000 : ℝ) ≤ (10 : ℝ) ^ (8 : ℕ) * ((3 : ℝ) / 8000) := by norm_num
          have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.rpow_nonneg hNpos.le ((3 : ℝ) / 100)) hm_pos.le)
          linarith only [hmul]
        have h3 := mul_le_mul_of_nonneg_left (by linarith only [hB_half] : (3 : ℝ) / 8000 * (m : ℝ) ≤ 6 * ((1 : ℝ) / 8000) * (B.card : ℝ))
          (mul_nonneg (ten_pow_nonneg 8) (Real.rpow_nonneg hNpos.le ((3 : ℝ) / 100)))
        linarith only [h1, h2, h3]
      have hnn : (0 : ℝ) ≤ (10 : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ ((3 : ℝ) / 200) / (m : ℝ) ^ ((1 : ℝ) / 2) := div_nonneg (mul_nonneg (ten_pow_nonneg 4) (Real.rpow_nonneg hNpos.le _)) (Real.rpow_nonneg hm_pos.le _)
      nlinarith only [hR_pos, hR2_le, hnn]
    let S₁ : Finset ℤ := B'.image (· 0)
    have hS₁_sub : S₁ ⊆ (A.erase a₀).image (· + (-a₀)) := by
      intro x hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hB'B hb)
      exact Finset.mem_image.mpr ⟨y, hy, by simp [e1, sub_eq_add_neg]⟩
    have hS₁_na : NonAvg S₁ := ((hAna.subset (Finset.erase_subset _ _)).image_add (-a₀)).subset hS₁_sub
    have hS₁_card : S₁.card = B'.card := Finset.card_image_of_injective _ (fun f g h => by ext i; rw [Fin.eq_zero i]; exact h)
    let S : Finset (ℤ × ℤ) := S₁.image fun x => (x, round (α 0 * (x : ℝ)))
    have hS_na : NonAvg S := hS₁_na.graph _
    have hS_card : S.card = B'.card := by rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hS₁_card]
    have hS_98 : (98 : ℝ) / 100 * (m : ℝ) ≤ (S.card : ℝ) := by
      rw [hS_card]
      have h1 : (B.card : ℝ) = (m : ℝ) - 1 := by rw [hB_card]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
      have h2 : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_nat
      linarith
    have hS_para : ∀ p ∈ S, |(p.1 : ℝ) - 0| ≤ (N : ℝ) ∧ |(p.2 : ℝ) - 0 - α 0 * ((p.1 : ℝ) - 0)| ≤ R := by
      intro p hp; obtain ⟨x, hxS1, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨b, hbB', rfl⟩ := Finset.mem_image.mp hxS1
      refine ⟨by rw [sub_zero]; exact_mod_cast hBL b (hB'B hbB') 0, ?_⟩
      have hd := hB'_dist b hbB'; simp only [Fin.sum_univ_one] at hd
      dsimp only [distInt] at hd; rw [sub_zero, sub_zero, abs_sub_comm]; exact hd
    have hm12_lb : (10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((45 : ℝ) / 200) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (mul_nonneg bigC_pos.le (Real.rpow_nonneg hNpos.le _)) hgt.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow bigC_pos.le (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le,
        show (45 : ℝ) / 100 * (1 / 2) = 45 / 200 by norm_num] at h1
      exact le_trans (mul_le_mul_of_nonneg_right (ten_pow_le_bigC_rpow (by norm_num)) (Real.rpow_nonneg hNpos.le _)) h1
    rcases parallelogram_to_ellipse_or_lines hNpos hR_pos hS_para with
      ⟨e₁, _hprim, k₁, k₂, hk0, _e₂, _hdet, hlines⟩ | ⟨a, b, c, ha, hΔ, hSE, hEcard⟩
    · obtain ⟨rfl, rfl⟩ := hk0 ⟨rfl, rfl⟩
      have hline0 : ∀ p ∈ S, ∃ t : ℤ, p = (t * e₁.1, t * e₁.2) := fun p hp => by
        rcases hlines p hp with ⟨t, ht⟩ | ⟨t, ht⟩ <;> exact ⟨t, by simpa using ht⟩
      have hB13 : (B.card : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hB_pos.le (by exact_mod_cast (by omega : B.card ≤ m)) (by norm_num)
      have hi₀_m : 1 / (20 * (m : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ)) < |α 0| :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hB_pos _)) hNpos) (by
          have hbm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB13 (by norm_num : (0 : ℝ) ≤ 20)) hNpos.le
          linarith only [hbm])) hi₀
      exact step_1d_lines hN10000 hNpos hm_nat hm_pos hgt hA hS₁_sub hS₁_na (hS_card.trans hS₁_card.symm)
        hS_98 (fun x hx => Finset.mem_image_of_mem _ hx) hS_para hR_pos hR_ub hα_half hi₀_m hm12_lb hline0 ih1
    · have hNR : 22 * (N : ℝ) * R ≤ (N : ℝ) ^ ((79 : ℝ) / 100) := by
        have h1 := mul_le_mul_of_nonneg_left hR_ub (mul_nonneg (by norm_num : (0 : ℝ) ≤ 22) hNpos.le)
        have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg (ten_pow_nonneg 4) (Real.rpow_nonneg hNpos.le ((3 : ℝ) / 200))) (mul_pos (ten_pow_pos 10) (Real.rpow_pos_of_pos hNpos ((45 : ℝ) / 200))) hm12_lb) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 22) hNpos.le)
        have h3 : 22 * (N : ℝ) * ((10 : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ ((3 : ℝ) / 200) / ((10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((45 : ℝ) / 200))) ≤ (N : ℝ) ^ ((79 : ℝ) / 100) := by
          rw [mul_div_assoc', div_le_iff₀ (mul_pos (ten_pow_pos 10) (Real.rpow_pos_of_pos hNpos _))]
          have hpowL : (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 200) = (N : ℝ) ^ ((203 : ℝ) / 200) := by
            rw [show (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 200) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 200) by rw [Real.rpow_one],
              ← Real.rpow_add hNpos]; norm_num
          have hpowR : (N : ℝ) ^ ((79 : ℝ) / 100) * (N : ℝ) ^ ((45 : ℝ) / 200) = (N : ℝ) ^ ((203 : ℝ) / 200) := by
            rw [← Real.rpow_add hNpos]; norm_num
          calc 22 * (N : ℝ) * ((10 : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ ((3 : ℝ) / 200))
              = (22 * (10 : ℝ) ^ (4 : ℕ)) * (N : ℝ) ^ ((203 : ℝ) / 200) := by rw [← hpowL]; ring
            _ ≤ (10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((203 : ℝ) / 200) := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hNpos.le _)
            _ = (N : ℝ) ^ ((79 : ℝ) / 100) * ((10 : ℝ) ^ (10 : ℕ) * (N : ℝ) ^ ((45 : ℝ) / 200)) := by rw [← hpowR]; ring
        exact le_trans h1 (le_trans h2 h3)
      have hElt : (ellipseFinset a b c 0 0).card < N := by
        have hN79 : (N : ℝ) ^ ((79 : ℝ) / 100) < (N : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (N : ℝ)]
          exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) (by norm_num)
        exact_mod_cast lt_of_le_of_lt (le_trans hEcard hNR) hN79
      have hih := ih2 a b c 0 0 ha hΔ hElt S hSE hS_na
      have hpow : ((ellipseFinset a b c 0 0).card : ℝ) ^ ((55 : ℝ) / 100) ≤ (N : ℝ) ^ ((4345 : ℝ) / 10000) := by
        calc ((ellipseFinset a b c 0 0).card : ℝ) ^ ((55 : ℝ) / 100)
            ≤ ((N : ℝ) ^ ((79 : ℝ) / 100)) ^ ((55 : ℝ) / 100) := Real.rpow_le_rpow (Nat.cast_nonneg _) (le_trans hEcard hNR) (by norm_num)
          _ = (N : ℝ) ^ ((4345 : ℝ) / 10000) := by rw [← Real.rpow_mul hNpos.le]; norm_num
      have hgap : (10 : ℝ) ^ (10 : ℕ) ≤ (N : ℝ) ^ ((155 : ℝ) / 10000) := rpow_base_ten_ge hN (by norm_num) 10 (by norm_num)
      have hlt : bigC * (N : ℝ) ^ ((4345 : ℝ) / 10000) < (98 / 100 : ℝ) * (bigC * (N : ℝ) ^ ((45 : ℝ) / 100)) := by
        have hsplit : (N : ℝ) ^ ((45 : ℝ) / 100) = (N : ℝ) ^ ((4345 : ℝ) / 10000) * (N : ℝ) ^ ((155 : ℝ) / 10000) := by
          rw [← Real.rpow_add hNpos]; norm_num
        rw [hsplit]
        have h1 : 1 < (98 / 100 : ℝ) * (N : ℝ) ^ ((155 : ℝ) / 10000) := by
          have : (10 : ℝ) ^ (10 : ℕ) = 10000000000 := by norm_num
          linarith only [hgap, this]
        have hmul := mul_lt_mul_of_pos_left h1 (mul_pos bigC_pos (Real.rpow_pos_of_pos hNpos ((4345 : ℝ) / 10000)))
        linarith only [hmul]
      have hmul := mul_le_mul_of_nonneg_left hpow bigC_pos.le
      linarith only [hS_98, hgt, hih, hlt, hmul]
private lemma step_2d_fourier_hyperplane {N L₁ L₂ m : ℕ} {a b c cx cy : ℝ}
    {φ : ℤ × ℤ ≃+ ℤ × ℤ} {t a₀ : ℤ × ℤ} {A_box S_box : Finset (ℤ × ℤ)}
    {α : Fin 2 → ℝ} {R : ℝ} {cv : ℤ × ℤ × ℤ} {i₀ : Fin 2}
    (hNpos : (0 : ℝ) < (N : ℝ)) (hL1_pos : (0 : ℝ) < (L₁ : ℝ)) (hL2_pos : (0 : ℝ) < (L₂ : ℝ))
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hN1 : 1 ≤ N)
    (hEcard : (ellipseFinset a b c cx cy).card = N)
    (hArea : (L₁ : ℝ) * (L₂ : ℝ) ≤ 36 * (N : ℝ))
    (hsublat : ∀ (d₁ d₂ q : ℤ) (p₀ : ℤ × ℤ), Int.gcd d₁ d₂ = 1 → 2 ≤ |q| →
      ∀ B ⊆ ellipseFinset a b c cx cy, NonAvg B →
      (∀ p ∈ B, q ∣ d₁ * (p.1 - p₀.1) + d₂ * (p.2 - p₀.2)) →
      ∃ (a' b' c' cx' cy' : ℝ), 0 < a' ∧ 0 < a' * c' - b' ^ 2 ∧
        (ellipseFinset a' b' c' cx' cy').card * 5 ≤ (ellipseFinset a b c cx cy).card * 3 ∧
        ∃ B' : Finset (ℤ × ℤ), B' ⊆ ellipseFinset a' b' c' cx' cy' ∧ NonAvg B' ∧ B'.card = B.card)
    (hAbox_E : A_box ⊆ (ellipseFinset a b c cx cy).image fun p => φ p + t)
    (hAbox_na : NonAvg A_box)
    (hAbox_box : ∀ p ∈ A_box, 0 ≤ p.1 ∧ p.1 < (L₁ : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (L₂ : ℤ))
    (hgt : bigC * (N : ℝ) ^ ((55 : ℝ) / 100) < (m : ℝ))
    (hno_line : ∀ u : ℝ × ℝ, u ≠ (0, 0) → ∀ c₀ : ℝ,
      ((A_box.filter fun x => u.1 * (x.1 : ℝ) + u.2 * (x.2 : ℝ) = c₀).card : ℝ) <
        ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) * (m : ℝ))
    (hpara_contra : ∀ S ⊆ A_box, ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) * (m : ℝ) ≤ (S.card : ℝ) →
      ∀ (sw : Bool) (A' B' α x₀ y₀ : ℝ), 0 < A' → 0 < B' →
        A' * B' ≤ ((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) * (N : ℝ) →
        (∀ p ∈ S, let q := if sw then (p.2, p.1) else p
          |(q.1 : ℝ) - x₀| ≤ A' ∧ |(q.2 : ℝ) - y₀ - α * ((q.1 : ℝ) - x₀)| ≤ B') → False)
    (ih2 : ∀ a' b' c' cx' cy' : ℝ, 0 < a' → 0 < a' * c' - b' ^ 2 → (ellipseFinset a' b' c' cx' cy').card < N →
      ∀ B ⊆ ellipseFinset a' b' c' cx' cy', NonAvg B →
        (B.card : ℝ) ≤ bigC * ((ellipseFinset a' b' c' cx' cy').card : ℝ) ^ ((55 : ℝ) / 100))
    (ha₀ : a₀ ∈ A_box) (hSbox_sub : S_box ⊆ A_box)
    (hSbox_98 : (98 : ℝ) / 100 * (m : ℝ) ≤ (S_box.card : ℝ))
    (hα_half : ∀ i : Fin 2, |α i| ≤ 1 / 2)
    (hi₀_m : 1 / (40 * (m : ℝ) ^ ((1 : ℝ) / 3) * ((if i₀ = 0 then L₁ else L₂ : ℕ) : ℝ)) < |α i₀|)
    (hR_pos : 0 < R) (hR_ub : R ≤ (10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) / (m : ℝ) ^ ((1 : ℝ) / 2))
    (hcv_prim : Int.gcd cv.1 (Int.gcd cv.2.1 cv.2.2) = 1) (hcv_ne : cv ≠ (0, 0, 0))
    (hSbox_eq : ∀ q ∈ S_box, cv.1 * (q.1 - a₀.1) + cv.2.1 * (q.2 - a₀.2) +
      cv.2.2 * round (α 0 * ((q.1 : ℝ) - (a₀.1 : ℝ)) + α 1 * ((q.2 : ℝ) - (a₀.2 : ℝ))) = 0)
    (hSbox_dist : ∀ q ∈ S_box,
      |(round (α 0 * ((q.1 : ℝ) - (a₀.1 : ℝ)) + α 1 * ((q.2 : ℝ) - (a₀.2 : ℝ))) : ℝ) -
        α 0 * ((q.1 : ℝ) - (a₀.1 : ℝ)) - α 1 * ((q.2 : ℝ) - (a₀.2 : ℝ))| ≤ R) : False := by
  classical
  have hCpos : 0 < bigC := bigC_pos
  set E := ellipseFinset a b c cx cy
  by_cases hc30 : cv.2.2 = 0
  · have hu_ne : ((cv.1 : ℝ), (cv.2.1 : ℝ)) ≠ (0, 0) := by
      intro h0; apply hcv_ne
      have h1 : (cv.1 : ℝ) = 0 := congrArg Prod.fst h0; have h2 : (cv.2.1 : ℝ) = 0 := congrArg Prod.snd h0
      exact Prod.ext (by exact_mod_cast h1) (Prod.ext (by exact_mod_cast h2) hc30)
    have hsub_f : S_box ⊆ A_box.filter fun x => (cv.1 : ℝ) * (x.1 : ℝ) + (cv.2.1 : ℝ) * (x.2 : ℝ) =
        (cv.1 : ℝ) * (a₀.1 : ℝ) + (cv.2.1 : ℝ) * (a₀.2 : ℝ) := fun q hq => by
      refine Finset.mem_filter.mpr ⟨hSbox_sub hq, ?_⟩
      have heq := hSbox_eq q hq; rw [hc30, zero_mul, add_zero] at heq
      have heqR : (cv.1 : ℝ) * ((q.1 : ℝ) - (a₀.1 : ℝ)) + (cv.2.1 : ℝ) * ((q.2 : ℝ) - (a₀.2 : ℝ)) = 0 := by exact_mod_cast heq
      linarith only [heqR]
    have hlt := hno_line ((cv.1 : ℝ), (cv.2.1 : ℝ)) hu_ne ((cv.1 : ℝ) * (a₀.1 : ℝ) + (cv.2.1 : ℝ) * (a₀.2 : ℝ))
    have hle : (S_box.card : ℝ) ≤ ((A_box.filter fun x => (cv.1 : ℝ) * (x.1 : ℝ) + (cv.2.1 : ℝ) * (x.2 : ℝ) =
        (cv.1 : ℝ) * (a₀.1 : ℝ) + (cv.2.1 : ℝ) * (a₀.2 : ℝ)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_f
    have h98 : ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) * (m : ℝ) ≤ (98 : ℝ) / 100 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) hm_pos.le
    exact not_lt_of_ge (le_trans h98 (le_trans hSbox_98 hle)) hlt
  · by_cases hc3_big : 2 ≤ |cv.2.2|
    · set g : ℕ := Int.gcd cv.1 cv.2.1
      have hg_pos : 0 < g := by
        by_contra h0; obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp (by omega : g = 0)
        rw [h1, h2] at hcv_prim; simp only [Int.gcd_zero_left] at hcv_prim
        have : cv.2.2.natAbs = 1 := by exact_mod_cast hcv_prim
        have : |cv.2.2| = 1 := by rw [← Int.natCast_natAbs, this]; rfl
        omega
      let d₁ : ℤ := cv.1 / (g : ℤ); let d₂ : ℤ := cv.2.1 / (g : ℤ)
      have hd1 : (g : ℤ) * d₁ = cv.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
      have hd2 : (g : ℤ) * d₂ = cv.2.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
      have hd_prim : Int.gcd d₁ d₂ = 1 := by
        set h : ℕ := Int.gcd d₁ d₂
        have h1 : ((g * h : ℕ) : ℤ) ∣ cv.1 := by rw [Nat.cast_mul, ← hd1]; exact mul_dvd_mul_left _ (Int.gcd_dvd_left _ _)
        have h2 : ((g * h : ℕ) : ℤ) ∣ cv.2.1 := by rw [Nat.cast_mul, ← hd2]; exact mul_dvd_mul_left _ (Int.gcd_dvd_right _ _)
        have hle : g * h ≤ g := Nat.le_of_dvd hg_pos (by exact_mod_cast Int.dvd_gcd h1 h2)
        have hh_pos : 0 < h := by
          by_contra h0; obtain ⟨a1, a2⟩ := Int.gcd_eq_zero_iff.mp (by omega : h = 0)
          rw [a1, mul_zero] at hd1; rw [a2, mul_zero] at hd2
          have : g = 0 := by dsimp only [g]; rw [← hd1, ← hd2]; rfl
          omega
        nlinarith only [hg_pos, hh_pos, hle]
      have hcop : IsCoprime cv.2.2 (g : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        set h : ℕ := Int.gcd cv.2.2 (g : ℤ)
        have hc3h : (h : ℤ) ∣ cv.2.2 := Int.gcd_dvd_left _ _
        have hgh : (h : ℤ) ∣ (g : ℤ) := Int.gcd_dvd_right _ _
        have h1 : (h : ℤ) ∣ cv.1 := dvd_trans hgh (Int.gcd_dvd_left _ _)
        have h2 : (h : ℤ) ∣ cv.2.1 := dvd_trans hgh (Int.gcd_dvd_right _ _)
        have h23 : (h : ℤ) ∣ (Int.gcd cv.2.1 cv.2.2 : ℤ) := Int.ofNat_dvd.mpr (Int.dvd_gcd h2 hc3h)
        have hall : h ∣ Int.gcd cv.1 (Int.gcd cv.2.1 cv.2.2) := Int.dvd_gcd h1 h23
        rw [hcv_prim] at hall; exact Nat.eq_one_of_dvd_one hall
      obtain ⟨d₁', d₂', hd'_prim, hd'_eq⟩ := addEquiv_z2_pullback_prim φ hd_prim
      let p₀ : ℤ × ℤ := φ.symm (a₀ - t)
      let B₀ : Finset (ℤ × ℤ) := E.filter fun x => φ x + t ∈ S_box
      have hB₀_img : B₀.image (fun x => t + φ x) = S_box := by
        ext q; simp only [B₀, Finset.mem_image, Finset.mem_filter]; constructor
        · rintro ⟨x, ⟨_, hq⟩, rfl⟩; rwa [add_comm]
        · intro hq; obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp (hAbox_E (hSbox_sub hq)); exact ⟨x, ⟨hxE, hq⟩, add_comm t (φ x)⟩
      have hB₀_card : B₀.card = S_box.card := by
        rw [← hB₀_img, Finset.card_image_of_injective _ (fun _ _ h => φ.injective (add_left_cancel h))]
      have hB₀_na : NonAvg B₀ := NonAvg.of_affine_inj φ.toAddMonoidHom φ.injective t (hB₀_img.symm ▸ hAbox_na.subset hSbox_sub)
      have hB₀_div : ∀ x ∈ B₀, cv.2.2 ∣ d₁' * (x.1 - p₀.1) + d₂' * (x.2 - p₀.2) := by
        intro x hx; have hq := (Finset.mem_filter.mp hx).2; have heq := hSbox_eq (φ x + t) hq
        have hdv1 : cv.2.2 ∣ (g : ℤ) * (d₁ * ((φ x + t).1 - a₀.1) + d₂ * ((φ x + t).2 - a₀.2)) := by
          refine ⟨-round (α 0 * (((φ x + t).1 : ℝ) - (a₀.1 : ℝ)) + α 1 * (((φ x + t).2 : ℝ) - (a₀.2 : ℝ))), ?_⟩
          rw [← hd1, ← hd2] at heq; linarith
        have hdv2 : cv.2.2 ∣ d₁ * ((φ x + t).1 - a₀.1) + d₂ * ((φ x + t).2 - a₀.2) := hcop.dvd_of_dvd_mul_left hdv1
        have hφ_sub : φ (x - p₀) = (φ x + t) - a₀ := by
          rw [map_sub]; dsimp only [p₀]; rw [φ.apply_symm_apply]; ext <;> simp <;> ring
        have hlin := hd'_eq (x - p₀); rw [hφ_sub] at hlin
        simpa only [Prod.fst_sub, Prod.snd_sub] using hlin ▸ hdv2
      obtain ⟨a', b', c', cx', cy', ha', hΔ', hshrink, B₁, hB₁E', hB₁na, hB₁card⟩ :=
        hsublat d₁' d₂' cv.2.2 p₀ hd'_prim hc3_big B₀ (Finset.filter_subset _ _) hB₀_na hB₀_div
      rw [hEcard] at hshrink
      have hE'lt : (ellipseFinset a' b' c' cx' cy').card < N := by omega
      have hih := ih2 a' b' c' cx' cy' ha' hΔ' hE'lt B₁ hB₁E' hB₁na
      rw [hB₁card, hB₀_card] at hih
      have hE'R : ((ellipseFinset a' b' c' cx' cy').card : ℝ) ≤ (3 / 5 : ℝ) * (N : ℝ) := by
        have : ((ellipseFinset a' b' c' cx' cy').card : ℝ) * 5 ≤ (N : ℝ) * 3 := by exact_mod_cast hshrink
        linarith only [this]
      exact rpow_shrink_contra (f := 3 / 5) (c := 98 / 100) bigC_pos hNpos (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num)
        hgt hE'R (by rw [show (55 : ℝ) / 100 = (11 : ℕ) / (20 : ℕ) by norm_num]; exact rpow_lt_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by linarith only [hSbox_98, hih])
    · have hc3_unit : cv.2.2 = 1 ∨ cv.2.2 = -1 := eq_or_eq_neg_of_abs_eq (by
        have h1 := Int.one_le_abs hc30; have h2 : |cv.2.2| < 2 := not_le.mp hc3_big; omega)
      have hc3_sq : cv.2.2 * cv.2.2 = 1 := by rcases hc3_unit with h | h <;> rw [h] <;> norm_num
      let k₁ : ℤ := -cv.2.2 * cv.1; let k₂ : ℤ := -cv.2.2 * cv.2.1
      set β₁ : ℝ := (k₁ : ℝ) - α 0; set β₂ : ℝ := (k₂ : ℝ) - α 1
      have hβ_ge : ∀ (k : ℤ) (x : ℝ), |x| ≤ 1 / 2 → |x| ≤ |(k : ℝ) - x| := by
        intro k x hx; by_cases hk : k = 0
        · rw [hk, Int.cast_zero, zero_sub, abs_neg]
        · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
          linarith only [h1, hx, abs_sub_abs_le_abs_sub (k : ℝ) x]
      have hβ1_ge : |α 0| ≤ |β₁| := hβ_ge k₁ (α 0) (hα_half 0)
      have hβ2_ge : |α 1| ≤ |β₂| := hβ_ge k₂ (α 1) (hα_half 1)
      have hstrip : ∀ q ∈ S_box, |β₁ * ((q.1 : ℝ) - (a₀.1 : ℝ)) + β₂ * ((q.2 : ℝ) - (a₀.2 : ℝ))| ≤ R := by
        intro q hq; have heq := hSbox_eq q hq
        have hy_eq : round (α 0 * ((q.1 : ℝ) - (a₀.1 : ℝ)) + α 1 * ((q.2 : ℝ) - (a₀.2 : ℝ))) =
            k₁ * (q.1 - a₀.1) + k₂ * (q.2 - a₀.2) := by
          have h1 := congrArg (fun x => cv.2.2 * x) heq; dsimp only [k₁, k₂]
          calc round _ = (cv.2.2 * cv.2.2) * round _ := by rw [hc3_sq, one_mul]
            _ = (-cv.2.2 * cv.1) * (q.1 - a₀.1) + (-cv.2.2 * cv.2.1) * (q.2 - a₀.2) := by linarith
        have h3 := hSbox_dist q hq; rw [hy_eq] at h3; push_cast at h3
        have heqR : (k₁ : ℝ) * ((q.1 : ℝ) - (a₀.1 : ℝ)) + (k₂ : ℝ) * ((q.2 : ℝ) - (a₀.2 : ℝ)) -
            α 0 * ((q.1 : ℝ) - (a₀.1 : ℝ)) - α 1 * ((q.2 : ℝ) - (a₀.2 : ℝ)) =
            β₁ * ((q.1 : ℝ) - (a₀.1 : ℝ)) + β₂ * ((q.2 : ℝ) - (a₀.2 : ℝ)) := by dsimp only [β₁, β₂]; ring
        rwa [← heqR]
      have hm16_lb : (10 : ℝ) ^ (60 : ℕ) * (N : ℝ) ^ ((9 : ℝ) / 100) ≤ (m : ℝ) ^ ((1 : ℝ) / 6) := by
        have h1 := Real.rpow_le_rpow (mul_nonneg bigC_pos.le (Real.rpow_nonneg hNpos.le _)) hgt.le (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [Real.mul_rpow bigC_pos.le (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le] at h1
        have hN9 : (N : ℝ) ^ ((9 : ℝ) / 100) ≤ (N : ℝ) ^ ((55 : ℝ) / 100 * (1 / 6)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
        exact le_trans (mul_le_mul (ten_pow_le_bigC_rpow (by norm_num)) hN9 (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg bigC_pos.le _)) h1
      have harea_ub : 40 * (L₁ : ℝ) * (L₂ : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 3) * R ≤ ((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) * (N : ℝ) := by
        have h1 : 40 * (L₁ : ℝ) * (L₂ : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 3) * R ≤
            1440 * (N : ℝ) * ((10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) / (m : ℝ) ^ ((1 : ℝ) / 6)) := by
          have hpm : (m : ℝ) ^ ((1 : ℝ) / 3) / (m : ℝ) ^ ((1 : ℝ) / 2) = 1 / (m : ℝ) ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_sub hm_pos, show (1 : ℝ) / 3 - 1 / 2 = -(1 / 6) by norm_num, Real.rpow_neg hm_pos.le, ← one_div]
          have hL12m : 40 * (L₁ : ℝ) * (L₂ : ℝ) ≤ 1440 * (N : ℝ) := by linarith only [hArea]
          calc 40 * (L₁ : ℝ) * (L₂ : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 3) * R
              ≤ (1440 * (N : ℝ)) * (m : ℝ) ^ ((1 : ℝ) / 3) * ((10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) / (m : ℝ) ^ ((1 : ℝ) / 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hL12m (Real.rpow_nonneg hm_pos.le _)) hR_ub hR_pos.le (mul_nonneg (mul_nonneg (by norm_num) hNpos.le) (Real.rpow_nonneg hm_pos.le _))
            _ = 1440 * (N : ℝ) * ((10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) * ((m : ℝ) ^ ((1 : ℝ) / 3) / (m : ℝ) ^ ((1 : ℝ) / 2))) := by ring
            _ = 1440 * (N : ℝ) * ((10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) / (m : ℝ) ^ ((1 : ℝ) / 6)) := by rw [hpm, mul_one_div]
        have h2 : 1440 * (N : ℝ) * ((10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) / (m : ℝ) ^ ((1 : ℝ) / 6)) ≤
            ((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) * (N : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
          have hN29 : (N : ℝ) ^ ((2 : ℝ) / 100) ≤ (N : ℝ) ^ ((9 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
          have hc : 1440 * (10 : ℝ) ^ (24 : ℕ) ≤ ((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) * (10 : ℝ) ^ (60 : ℕ) := by norm_num
          calc 1440 * (N : ℝ) * ((10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100))
              = (N : ℝ) * ((1440 * (10 : ℝ) ^ (24 : ℕ)) * (N : ℝ) ^ ((2 : ℝ) / 100)) := by ring
            _ ≤ (N : ℝ) * ((((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) * (10 : ℝ) ^ (60 : ℕ)) * (N : ℝ) ^ ((9 : ℝ) / 100)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hc hN29 (Real.rpow_nonneg hNpos.le _) (mul_nonneg (div_nonneg zero_le_one (ten_pow_nonneg 27)) (ten_pow_nonneg 60))) hNpos.le
            _ = ((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) * (N : ℝ) * ((10 : ℝ) ^ (60 : ℕ) * (N : ℝ) ^ ((9 : ℝ) / 100)) := by ring
            _ ≤ ((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) * (N : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 6) :=
                mul_le_mul_of_nonneg_left hm16_lb (mul_nonneg (div_nonneg zero_le_one (ten_pow_nonneg 27)) hNpos.le)
        exact le_trans h1 h2
      have hSbox_δ : ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) * (m : ℝ) ≤ (S_box.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (by norm_num) hm_pos.le) hSbox_98
      have hi₀_cases : i₀ = 0 ∨ i₀ = 1 := by
        have hv : i₀.1 = 0 ∨ i₀.1 = 1 := by omega
        rcases hv with h0 | h1; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext h1)
      rcases hi₀_cases with rfl | rfl
      · simp only [↓reduceIte] at hi₀_m
        have hβ1_lb : 1 / (40 * (m : ℝ) ^ ((1 : ℝ) / 3) * (L₁ : ℝ)) < |β₁| := lt_of_lt_of_le hi₀_m hβ1_ge
        have hden1 : 0 < 40 * (m : ℝ) ^ ((1 : ℝ) / 3) * (L₁ : ℝ) := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hm_pos _)) hL1_pos
        have hβ1_pos : 0 < |β₁| := lt_of_le_of_lt (div_nonneg zero_le_one hden1.le) hβ1_lb
        have hβ1_ne : β₁ ≠ 0 := abs_pos.mp hβ1_pos
        refine hpara_contra S_box hSbox_sub hSbox_δ true (L₂ : ℝ) (R / |β₁|) (-β₂ / β₁) (a₀.2 : ℝ) (a₀.1 : ℝ)
          hL2_pos (div_pos hR_pos hβ1_pos) ?_ ?_
        · have hRdiv : R / |β₁| ≤ 40 * (m : ℝ) ^ ((1 : ℝ) / 3) * (L₁ : ℝ) * R := by
            have h := div_lt_div_of_pos_left hR_pos (div_pos zero_lt_one hden1) hβ1_lb
            rw [one_div, div_inv_eq_mul, mul_comm] at h; exact h.le
          have hmul := mul_le_mul_of_nonneg_left hRdiv hL2_pos.le
          have heq : (L₂ : ℝ) * (40 * (m : ℝ) ^ ((1 : ℝ) / 3) * (L₁ : ℝ) * R) = 40 * (L₁ : ℝ) * (L₂ : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 3) * R := by ring
          rw [heq] at hmul; exact le_trans hmul harea_ub
        · intro q hq
          change |(q.2 : ℝ) - (a₀.2 : ℝ)| ≤ (L₂ : ℝ) ∧ |(q.1 : ℝ) - (a₀.1 : ℝ) - (-β₂ / β₁) * ((q.2 : ℝ) - (a₀.2 : ℝ))| ≤ R / |β₁|
          have hqb := hAbox_box q (hSbox_sub hq); have ha0b := hAbox_box a₀ ha₀
          constructor
          · rw [abs_le]; constructor
            · have h1 : (0 : ℝ) ≤ q.2 := by exact_mod_cast hqb.2.2.1
              have h2 : (a₀.2 : ℝ) ≤ L₂ := by exact_mod_cast ha0b.2.2.2.le
              linarith only [h1, h2]
            · have h1 : (q.2 : ℝ) ≤ L₂ := by exact_mod_cast hqb.2.2.2.le
              have h2 : (0 : ℝ) ≤ a₀.2 := by exact_mod_cast ha0b.2.2.1
              linarith only [h1, h2]
          · have heq : (q.1 : ℝ) - (a₀.1 : ℝ) - (-β₂ / β₁) * ((q.2 : ℝ) - (a₀.2 : ℝ)) =
                (β₁ * ((q.1 : ℝ) - (a₀.1 : ℝ)) + β₂ * ((q.2 : ℝ) - (a₀.2 : ℝ))) / β₁ := by field_simp [hβ1_ne]; ring
            rw [heq, abs_div]; exact div_le_div_of_nonneg_right (hstrip q hq) hβ1_pos.le
      · simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hi₀_m
        have hβ2_lb : 1 / (40 * (m : ℝ) ^ ((1 : ℝ) / 3) * (L₂ : ℝ)) < |β₂| := lt_of_lt_of_le hi₀_m hβ2_ge
        have hden2 : 0 < 40 * (m : ℝ) ^ ((1 : ℝ) / 3) * (L₂ : ℝ) := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hm_pos _)) hL2_pos
        have hβ2_pos : 0 < |β₂| := lt_of_le_of_lt (div_nonneg zero_le_one hden2.le) hβ2_lb
        have hβ2_ne : β₂ ≠ 0 := abs_pos.mp hβ2_pos
        refine hpara_contra S_box hSbox_sub hSbox_δ false (L₁ : ℝ) (R / |β₂|) (-β₁ / β₂) (a₀.1 : ℝ) (a₀.2 : ℝ)
          hL1_pos (div_pos hR_pos hβ2_pos) ?_ ?_
        · have hRdiv : R / |β₂| ≤ 40 * (m : ℝ) ^ ((1 : ℝ) / 3) * (L₂ : ℝ) * R := by
            have h := div_lt_div_of_pos_left hR_pos (div_pos zero_lt_one hden2) hβ2_lb
            rw [one_div, div_inv_eq_mul, mul_comm] at h; exact h.le
          have hmul := mul_le_mul_of_nonneg_left hRdiv hL1_pos.le
          have heq : (L₁ : ℝ) * (40 * (m : ℝ) ^ ((1 : ℝ) / 3) * (L₂ : ℝ) * R) = 40 * (L₁ : ℝ) * (L₂ : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 3) * R := by ring
          rw [heq] at hmul; exact le_trans hmul harea_ub
        · intro q hq
          change |(q.1 : ℝ) - (a₀.1 : ℝ)| ≤ (L₁ : ℝ) ∧ |(q.2 : ℝ) - (a₀.2 : ℝ) - (-β₁ / β₂) * ((q.1 : ℝ) - (a₀.1 : ℝ))| ≤ R / |β₂|
          have hqb := hAbox_box q (hSbox_sub hq); have ha0b := hAbox_box a₀ ha₀
          constructor
          · rw [abs_le]; constructor
            · have h1 : (0 : ℝ) ≤ q.1 := by exact_mod_cast hqb.1
              have h2 : (a₀.1 : ℝ) ≤ L₁ := by exact_mod_cast ha0b.2.1.le
              linarith only [h1, h2]
            · have h1 : (q.1 : ℝ) ≤ L₁ := by exact_mod_cast hqb.2.1.le
              have h2 : (0 : ℝ) ≤ a₀.1 := by exact_mod_cast ha0b.1
              linarith only [h1, h2]
          · have heq : (q.2 : ℝ) - (a₀.2 : ℝ) - (-β₁ / β₂) * ((q.1 : ℝ) - (a₀.1 : ℝ)) =
                (β₁ * ((q.1 : ℝ) - (a₀.1 : ℝ)) + β₂ * ((q.2 : ℝ) - (a₀.2 : ℝ))) / β₂ := by field_simp [hβ2_ne]; ring
            rw [heq, abs_div]; exact div_le_div_of_nonneg_right (hstrip q hq) hβ2_pos.le
private lemma step_2d_fourier_box {N L₁ L₂ m N₁ N₂ N₃ : ℕ} {R : ℝ} {S₃' : Finset (ℤ × ℤ × ℤ)}
    (hN2 : 1 < N) (hNpos : (0 : ℝ) < (N : ℝ)) (hL1_pos : (0 : ℝ) < (L₁ : ℝ))
    (hL2_pos : (0 : ℝ) < (L₂ : ℝ)) (_hm_pos : (0 : ℝ) < (m : ℝ))
    (hArea : (L₁ : ℝ) * (L₂ : ℝ) ≤ 36 * (N : ℝ))
    (hgt : bigC * (N : ℝ) ^ ((55 : ℝ) / 100) < (m : ℝ))
    (hR_pos : 0 < R) (hR_ub : R ≤ (10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) / (m : ℝ) ^ ((1 : ℝ) / 2))
    (hS3'_98 : (98 : ℝ) / 100 * (m : ℝ) ≤ (S₃'.card : ℝ))
    (hN1 : 1 ≤ N₁) (hN2' : 1 ≤ N₂) (hN3 : 1 ≤ N₃)
    (hN3_ub : (N₃ : ℝ) ≤ 6 * ((L₁ : ℝ) * (L₂ : ℝ) * R) ^ ((1 : ℝ) / 3))
    (hvol : (N₁ : ℝ) * (N₂ : ℝ) * (N₃ : ℝ) ≤ 1000 * (L₁ : ℝ) * (L₂ : ℝ) * R)
    (hS₃'_na : NonAvg S₃')
    (hS₃'_emb : ∀ z ∈ S₃', 0 ≤ z.1 ∧ z.1 < (N₁ : ℤ) ∧ 0 ≤ z.2.1 ∧ z.2.1 < (N₂ : ℤ) ∧ 0 ≤ z.2.2 ∧ z.2.2 < (N₃ : ℤ))
    (ih2 : ∀ a' b' c' cx' cy' : ℝ, 0 < a' → 0 < a' * c' - b' ^ 2 → (ellipseFinset a' b' c' cx' cy').card < N →
      ∀ B ⊆ ellipseFinset a' b' c' cx' cy', NonAvg B →
        (B.card : ℝ) ≤ bigC * ((ellipseFinset a' b' c' cx' cy').card : ℝ) ^ ((55 : ℝ) / 100)) : False := by
  classical
  have hCpos : 0 < bigC := bigC_pos
  obtain ⟨T, hTna, hTcard, hTbox⟩ := pigeonhole_3d_to_2d hN3 hS₃'_na hS₃'_emb
  obtain ⟨a', b', c', cx', cy', ha', hΔ', hT_in, hE'card⟩ := box_to_ellipse hN1 hN2'
  set V₃ : ℝ := (L₁ : ℝ) * (L₂ : ℝ) * R
  have hV₃_pos : 0 < V₃ := mul_pos (mul_pos hL1_pos hL2_pos) hR_pos
  have hm12_lb : (10 : ℝ) ^ (50 : ℕ) * (N : ℝ) ^ ((55 : ℝ) / 200) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (mul_nonneg bigC_pos.le (Real.rpow_nonneg hNpos.le _)) hgt.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow bigC_pos.le (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le,
      show (55 : ℝ) / 100 * (1 / 2) = 55 / 200 by norm_num] at h1
    exact le_trans (mul_le_mul_of_nonneg_right (ten_pow_le_bigC_rpow (by norm_num)) (Real.rpow_nonneg hNpos.le _)) h1
  have hV₃_ub : V₃ ≤ ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) * (N : ℝ) ^ ((149 : ℝ) / 200) := by
    have h1 : V₃ ≤ (36 * (N : ℝ)) * ((10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) / (m : ℝ) ^ ((1 : ℝ) / 2)) :=
      mul_le_mul hArea hR_ub hR_pos.le (mul_nonneg (by norm_num) hNpos.le)
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg (ten_pow_nonneg 24) (Real.rpow_nonneg hNpos.le ((2 : ℝ) / 100))) (mul_pos (ten_pow_pos 50) (Real.rpow_pos_of_pos hNpos ((55 : ℝ) / 200))) hm12_lb) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) hNpos.le)
    have h3 : (36 * (N : ℝ)) * ((10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) / ((10 : ℝ) ^ (50 : ℕ) * (N : ℝ) ^ ((55 : ℝ) / 200))) ≤
        ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) * (N : ℝ) ^ ((149 : ℝ) / 200) := by
      rw [mul_div_assoc', div_le_iff₀ (mul_pos (ten_pow_pos 50) (Real.rpow_pos_of_pos hNpos _))]
      have hpL : (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 100) = (N : ℝ) ^ ((204 : ℝ) / 200) := by
        rw [show (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 100) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 100) by rw [Real.rpow_one],
          ← Real.rpow_add hNpos]; norm_num
      have hpR : (N : ℝ) ^ ((149 : ℝ) / 200) * (N : ℝ) ^ ((55 : ℝ) / 200) = (N : ℝ) ^ ((204 : ℝ) / 200) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hc : 36 * (10 : ℝ) ^ (24 : ℕ) ≤ ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) * (10 : ℝ) ^ (50 : ℕ) := by norm_num
      calc (36 * (N : ℝ)) * ((10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100))
          = (36 * (10 : ℝ) ^ (24 : ℕ)) * (N : ℝ) ^ ((204 : ℝ) / 200) := by rw [← hpL]; ring
        _ ≤ (((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) * (10 : ℝ) ^ (50 : ℕ)) * (N : ℝ) ^ ((204 : ℝ) / 200) :=
            mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hNpos.le _)
        _ = ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) * (N : ℝ) ^ ((149 : ℝ) / 200) * ((10 : ℝ) ^ (50 : ℕ) * (N : ℝ) ^ ((55 : ℝ) / 200)) := by rw [← hpR]; ring
    exact le_trans h1 (le_trans h2 h3)
  have hN3_pos : (0 : ℝ) < (N₃ : ℝ) := by exact_mod_cast (by omega : 0 < N₃)
  have hE'ub : ((ellipseFinset a' b' c' cx' cy').card : ℝ) ≤ 25000 * V₃ / (N₃ : ℝ) := by
    have h1 : ((ellipseFinset a' b' c' cx' cy').card : ℝ) ≤ 25 * (N₁ : ℝ) * (N₂ : ℝ) := by exact_mod_cast hE'card
    rw [le_div_iff₀ hN3_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 hN3_pos.le
    linarith only [h2, hvol]
  have hE'lt : (ellipseFinset a' b' c' cx' cy').card < N := by
    have h1 : 25000 * V₃ / (N₃ : ℝ) ≤ 25000 * V₃ := div_le_self (mul_nonneg (by norm_num) hV₃_pos.le) (by exact_mod_cast hN3)
    have h2 : 25000 * V₃ ≤ (N : ℝ) ^ ((149 : ℝ) / 200) := by
      have hm1 := mul_le_mul_of_nonneg_left hV₃_ub (by norm_num : (0 : ℝ) ≤ 25000)
      have hc : 25000 * ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) ≤ 1 := by norm_num
      have hm2 := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hNpos.le ((149 : ℝ) / 200))
      linarith only [hm1, hm2]
    have hN149 : (N : ℝ) ^ ((149 : ℝ) / 200) < (N : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN2) (by norm_num)
    exact_mod_cast lt_of_le_of_lt (le_trans hE'ub (le_trans h1 h2)) hN149
  have hih := ih2 a' b' c' cx' cy' ha' hΔ' hE'lt T (fun q hq => by have := hTbox q hq; exact hT_in q this.1 this.2.1 this.2.2.1 this.2.2.2) hTna
  have hT_bd : (S₃'.card : ℝ) ≤ bigC * (25000 * 6) * V₃ ^ ((70 : ℝ) / 100) := by
    have h1 : ((ellipseFinset a' b' c' cx' cy').card : ℝ) ^ ((55 : ℝ) / 100) ≤
        25000 ^ ((55 : ℝ) / 100) * V₃ ^ ((55 : ℝ) / 100) / (N₃ : ℝ) ^ ((55 : ℝ) / 100) := by
      calc _ ≤ (25000 * V₃ / (N₃ : ℝ)) ^ ((55 : ℝ) / 100) := Real.rpow_le_rpow (Nat.cast_nonneg _) hE'ub (by norm_num)
        _ = (25000 * V₃) ^ ((55 : ℝ) / 100) / (N₃ : ℝ) ^ ((55 : ℝ) / 100) := Real.div_rpow (mul_nonneg (by norm_num) hV₃_pos.le) hN3_pos.le _
        _ = 25000 ^ ((55 : ℝ) / 100) * V₃ ^ ((55 : ℝ) / 100) / (N₃ : ℝ) ^ ((55 : ℝ) / 100) := by rw [Real.mul_rpow (by norm_num) hV₃_pos.le]
    have hN3_comb : (N₃ : ℝ) / (N₃ : ℝ) ^ ((55 : ℝ) / 100) = (N₃ : ℝ) ^ ((45 : ℝ) / 100) := by
      rw [show (N₃ : ℝ) / (N₃ : ℝ) ^ ((55 : ℝ) / 100) = (N₃ : ℝ) ^ (1 : ℝ) / (N₃ : ℝ) ^ ((55 : ℝ) / 100) by rw [Real.rpow_one],
        ← Real.rpow_sub hN3_pos]; norm_num
    have hN3_45 : (N₃ : ℝ) ^ ((45 : ℝ) / 100) ≤ 6 ^ ((45 : ℝ) / 100) * V₃ ^ ((15 : ℝ) / 100) := by
      calc (N₃ : ℝ) ^ ((45 : ℝ) / 100) ≤ (6 * V₃ ^ ((1 : ℝ) / 3)) ^ ((45 : ℝ) / 100) := Real.rpow_le_rpow hN3_pos.le hN3_ub (by norm_num)
        _ = 6 ^ ((45 : ℝ) / 100) * (V₃ ^ ((1 : ℝ) / 3)) ^ ((45 : ℝ) / 100) := Real.mul_rpow (by norm_num) (Real.rpow_nonneg hV₃_pos.le _)
        _ = 6 ^ ((45 : ℝ) / 100) * V₃ ^ ((15 : ℝ) / 100) := by rw [← Real.rpow_mul hV₃_pos.le]; norm_num
    have h25 : (25000 : ℝ) ^ ((55 : ℝ) / 100) ≤ 25000 := by
      conv_rhs => rw [← Real.rpow_one (25000 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h6 : (6 : ℝ) ^ ((45 : ℝ) / 100) ≤ 6 := by
      conv_rhs => rw [← Real.rpow_one (6 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hV70 : V₃ ^ ((55 : ℝ) / 100) * V₃ ^ ((15 : ℝ) / 100) = V₃ ^ ((70 : ℝ) / 100) := by
      rw [← Real.rpow_add hV₃_pos]; norm_num
    calc (S₃'.card : ℝ) ≤ (N₃ : ℝ) * (T.card : ℝ) := hTcard
      _ ≤ (N₃ : ℝ) * (bigC * ((ellipseFinset a' b' c' cx' cy').card : ℝ) ^ ((55 : ℝ) / 100)) := mul_le_mul_of_nonneg_left hih hN3_pos.le
      _ ≤ (N₃ : ℝ) * (bigC * (25000 ^ ((55 : ℝ) / 100) * V₃ ^ ((55 : ℝ) / 100) / (N₃ : ℝ) ^ ((55 : ℝ) / 100))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 bigC_pos.le) hN3_pos.le
      _ = bigC * 25000 ^ ((55 : ℝ) / 100) * ((N₃ : ℝ) / (N₃ : ℝ) ^ ((55 : ℝ) / 100)) * V₃ ^ ((55 : ℝ) / 100) := by ring
      _ = bigC * 25000 ^ ((55 : ℝ) / 100) * (N₃ : ℝ) ^ ((45 : ℝ) / 100) * V₃ ^ ((55 : ℝ) / 100) := by rw [hN3_comb]
      _ ≤ bigC * 25000 ^ ((55 : ℝ) / 100) * (6 ^ ((45 : ℝ) / 100) * V₃ ^ ((15 : ℝ) / 100)) * V₃ ^ ((55 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN3_45 (mul_nonneg bigC_pos.le (Real.rpow_nonneg (by norm_num) _))) (Real.rpow_nonneg hV₃_pos.le _)
      _ = bigC * (25000 ^ ((55 : ℝ) / 100) * 6 ^ ((45 : ℝ) / 100)) * (V₃ ^ ((55 : ℝ) / 100) * V₃ ^ ((15 : ℝ) / 100)) := by ring
      _ ≤ bigC * (25000 * 6) * V₃ ^ ((70 : ℝ) / 100) := by
          rw [hV70]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul h25 h6 (Real.rpow_nonneg (by norm_num) _) (by norm_num)) bigC_pos.le) (Real.rpow_nonneg hV₃_pos.le _)
  have hV70_ub : V₃ ^ ((70 : ℝ) / 100) ≤ ((1 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) * (N : ℝ) ^ ((55 : ℝ) / 100) := by
    have h10_14 : ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) ^ ((70 : ℝ) / 100) = (1 : ℝ) / (10 : ℝ) ^ (14 : ℕ) := by
      rw [Real.div_rpow zero_le_one (ten_pow_nonneg 20), Real.one_rpow, ← Real.rpow_natCast 10 20, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hN55 : ((N : ℝ) ^ ((149 : ℝ) / 200)) ^ ((70 : ℝ) / 100) ≤ (N : ℝ) ^ ((55 : ℝ) / 100) := by
      rw [← Real.rpow_mul hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN2.le) (by norm_num)
    calc V₃ ^ ((70 : ℝ) / 100) ≤ (((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) * (N : ℝ) ^ ((149 : ℝ) / 200)) ^ ((70 : ℝ) / 100) :=
          Real.rpow_le_rpow hV₃_pos.le hV₃_ub (by norm_num)
      _ = ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) ^ ((70 : ℝ) / 100) * ((N : ℝ) ^ ((149 : ℝ) / 200)) ^ ((70 : ℝ) / 100) :=
          Real.mul_rpow (div_nonneg zero_le_one (ten_pow_nonneg 20)) (Real.rpow_nonneg hNpos.le _)
      _ ≤ ((1 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) * (N : ℝ) ^ ((55 : ℝ) / 100) := by rw [h10_14]; exact mul_le_mul_of_nonneg_left hN55 (div_nonneg zero_le_one (ten_pow_nonneg 14))
  have hcontra : bigC * (25000 * 6) * V₃ ^ ((70 : ℝ) / 100) < (98 : ℝ) / 100 * (bigC * (N : ℝ) ^ ((55 : ℝ) / 100)) := by
    have h1 := mul_le_mul_of_nonneg_left hV70_ub (mul_nonneg bigC_pos.le (by norm_num : (0 : ℝ) ≤ 25000 * 6))
    have h2 : (25000 * 6) * ((1 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) < 98 / 100 := by norm_num
    have h3 := mul_lt_mul_of_pos_right h2 (mul_pos bigC_pos (Real.rpow_pos_of_pos hNpos ((55 : ℝ) / 100)))
    linarith only [h1, h3]
  linarith only [hS3'_98, hT_bd, hcontra, hgt]
private lemma step_2d_fourier_R_ub {N m b V c₀ : ℝ} (hNpos : 0 < N) (hm_pos : 0 < m)
    (hb_pos : 0 < b) (hc₀_pos : 0 < c₀) (hV_gt1 : 1 < V) (hV_ub : V ≤ N ^ (4 : ℕ))
    (hB_half : m / 2 ≤ b) (hc₀_ge : (1 : ℝ) / (10 : ℝ) ^ (43 : ℕ) ≤ 3 * c₀) :
    Real.sqrt (100 * Real.log V / (6 * c₀ * b)) ≤ (10 : ℝ) ^ (24 : ℕ) * N ^ ((2 : ℝ) / 100) / m ^ ((1 : ℝ) / 2) := by
  have hlog_ub : Real.log V ≤ 100 * N ^ ((4 : ℝ) / 100) :=
    calc Real.log V ≤ Real.log (N ^ (4 : ℕ)) := Real.log_le_log (by linarith only [hV_gt1]) hV_ub
      _ ≤ (N ^ (4 : ℕ)) ^ ((1 : ℝ) / 100) / ((1 : ℝ) / 100) := log_le_rpow_div (pow_pos hNpos 4) (by norm_num)
      _ = 100 * N ^ ((4 : ℝ) / 100) := by rw [← Real.rpow_natCast N 4, ← Real.rpow_mul hNpos.le]; norm_num; ring
  have hR2 : (Real.sqrt (100 * Real.log V / (6 * c₀ * b))) ^ 2 ≤ ((10 : ℝ) ^ (24 : ℕ) * N ^ ((2 : ℝ) / 100) / m ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hV_gt1.le)) (mul_nonneg (mul_nonneg (by norm_num) hc₀_pos.le) hb_pos.le)),
      div_pow, mul_pow, ← Real.rpow_natCast (N ^ _) 2, ← Real.rpow_mul hNpos.le,
      ← Real.rpow_natCast (m ^ _) 2, ← Real.rpow_mul hm_pos.le]
    norm_num
    rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hc₀_pos) hb_pos) hm_pos]
    have hden : ((1 : ℝ) / (10 : ℝ) ^ (43 : ℕ)) * m ≤ 6 * c₀ * b := by
      have h1 : 3 * c₀ * m ≤ 6 * c₀ * b := by
        calc 3 * c₀ * m = (6 * c₀) * (m / 2) := by ring
          _ ≤ (6 * c₀) * b := mul_le_mul_of_nonneg_left hB_half (mul_nonneg (by norm_num) hc₀_pos.le)
          _ = 6 * c₀ * b := by ring
      exact le_trans (mul_le_mul_of_nonneg_right hc₀_ge hm_pos.le) h1
    have h1 := mul_le_mul_of_nonneg_right (by linarith only [hlog_ub] : 100 * Real.log V ≤ 10000 * N ^ ((4 : ℝ) / 100)) hm_pos.le
    have h2 : 10000 * N ^ ((4 : ℝ) / 100) * m ≤ (10 : ℝ) ^ (48 : ℕ) * N ^ ((4 : ℝ) / 100) * (((1 : ℝ) / (10 : ℝ) ^ (43 : ℕ)) * m) := by
      have hc : (10000 : ℝ) ≤ (10 : ℝ) ^ (48 : ℕ) * ((1 : ℝ) / (10 : ℝ) ^ (43 : ℕ)) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.rpow_nonneg hNpos.le ((4 : ℝ) / 100)) hm_pos.le)
      linarith only [hmul]
    have h3 := mul_le_mul_of_nonneg_left hden (mul_nonneg (ten_pow_nonneg 48) (Real.rpow_nonneg hNpos.le ((4 : ℝ) / 100)))
    linarith only [h1, h2, h3]
  have hnn : 0 ≤ (10 : ℝ) ^ (24 : ℕ) * N ^ ((2 : ℝ) / 100) / m ^ ((1 : ℝ) / 2) := div_nonneg (mul_nonneg (ten_pow_nonneg 24) (Real.rpow_nonneg hNpos.le _)) (Real.rpow_nonneg hm_pos.le _)
  nlinarith only [Real.sqrt_nonneg (100 * Real.log V / (6 * c₀ * b)), hR2, hnn]
private lemma step_2d_fourier {N L₁ L₂ : ℕ} (hN : bigC ≤ (N : ℝ)) (hL1 : 1 ≤ L₁) (hL2 : 1 ≤ L₂)
    {a b c cx cy : ℝ} (hEcard : (ellipseFinset a b c cx cy).card = N)
    {φ : ℤ × ℤ ≃+ ℤ × ℤ} {t : ℤ × ℤ}
    (hArea : (L₁ : ℝ) * (L₂ : ℝ) ≤ 36 * (N : ℝ))
    (hsublat : ∀ (d₁ d₂ q : ℤ) (p₀ : ℤ × ℤ), Int.gcd d₁ d₂ = 1 → 2 ≤ |q| →
      ∀ B ⊆ ellipseFinset a b c cx cy, NonAvg B →
      (∀ p ∈ B, q ∣ d₁ * (p.1 - p₀.1) + d₂ * (p.2 - p₀.2)) →
      ∃ (a' b' c' cx' cy' : ℝ), 0 < a' ∧ 0 < a' * c' - b' ^ 2 ∧
        (ellipseFinset a' b' c' cx' cy').card * 5 ≤ (ellipseFinset a b c cx cy).card * 3 ∧
        ∃ B' : Finset (ℤ × ℤ), B' ⊆ ellipseFinset a' b' c' cx' cy' ∧ NonAvg B' ∧ B'.card = B.card)
    {A_box : Finset (ℤ × ℤ)}
    (hAbox_E : A_box ⊆ (ellipseFinset a b c cx cy).image fun p => φ p + t)
    (hAbox_na : NonAvg A_box)
    (hAbox_box : ∀ p ∈ A_box, 0 ≤ p.1 ∧ p.1 < (L₁ : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (L₂ : ℤ))
    (hgt : bigC * (N : ℝ) ^ ((55 : ℝ) / 100) < (A_box.card : ℝ))
    (hno_line : ∀ u : ℝ × ℝ, u ≠ (0, 0) → ∀ c₀ : ℝ,
      ((A_box.filter fun x => u.1 * (x.1 : ℝ) + u.2 * (x.2 : ℝ) = c₀).card : ℝ) <
        ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) * (A_box.card : ℝ))
    (hpara_contra : ∀ S ⊆ A_box, ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) * (A_box.card : ℝ) ≤ (S.card : ℝ) →
      ∀ (sw : Bool) (A' B' α x₀ y₀ : ℝ), 0 < A' → 0 < B' →
        A' * B' ≤ ((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) * (N : ℝ) →
        (∀ p ∈ S, let q := if sw then (p.2, p.1) else p
          |(q.1 : ℝ) - x₀| ≤ A' ∧ |(q.2 : ℝ) - y₀ - α * ((q.1 : ℝ) - x₀)| ≤ B') → False)
    (ih2 : ∀ a' b' c' cx' cy' : ℝ, 0 < a' → 0 < a' * c' - b' ^ 2 → (ellipseFinset a' b' c' cx' cy').card < N →
      ∀ B ⊆ ellipseFinset a' b' c' cx' cy', NonAvg B →
        (B.card : ℝ) ≤ bigC * ((ellipseFinset a' b' c' cx' cy').card : ℝ) ^ ((55 : ℝ) / 100))
    {a₀ : ℤ × ℤ} (ha₀ : a₀ ∈ A_box) (p : ℤ × ℤ → ℝ)
    (hp : ∀ x ∈ A_box.erase a₀, ((1 : ℝ) / (4 * (10 : ℝ) ^ (42 : ℕ))) ≤ p x ∧ p x ≤ 1 / 4)
    (hbal1 : ∑ x ∈ A_box.erase a₀, p x * ((x.1 : ℝ) - (a₀.1 : ℝ)) = 0)
    (hbal2 : ∑ x ∈ A_box.erase a₀, p x * ((x.2 : ℝ) - (a₀.2 : ℝ)) = 0) : False := by
  classical
  have hCpos : 0 < bigC := bigC_pos
  set E := ellipseFinset a b c cx cy
  set m : ℕ := A_box.card
  have hNbig : 100000000 ≤ N := by
    have : (100000000 : ℝ) ≤ (N : ℝ) := le_trans (le_trans (by norm_num : (100000000 : ℝ) ≤ (10 : ℝ) ^ (8 : ℕ)) (ten_pow_le_bigC (by omega))) hN
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (by omega : 0 < L₂)
  have hm_le_N : m ≤ N := by
    have h1 := Finset.card_le_card hAbox_E
    have h2 := Finset.card_image_le (f := fun p => φ p + t) (s := E)
    omega
  have hm_gt_C : bigC < (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((55 : ℝ) / 100) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    linarith only [hgt, mul_le_mul_of_nonneg_left h1 bigC_pos.le]
  have hm_nat : 1000 ≤ m := by
    have : (1000 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_trans (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ (4 : ℕ)) (ten_pow_le_bigC (by omega))) hm_gt_C
    exact_mod_cast this.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let e2 : (ℤ × ℤ) ≃+ (Fin 2 → ℤ) := {
    toFun := fun q i => if i = 0 then q.1 else q.2
    invFun := fun f => (f 0, f 1)
    left_inv := fun _ => by ext <;> simp
    right_inv := fun f => by
      ext i
      have hi : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases hi with h0 | h1
      · have h0' : i = 0 := Fin.ext h0; rw [h0']; simp
      · have h1' : i = 1 := Fin.ext h1; rw [h1']; simp
    map_add' := fun _ _ => by ext i; dsimp only [Pi.add_apply]; split_ifs <;> rfl
  }
  let B : Finset (Fin 2 → ℤ) := (A_box.erase a₀).image fun x => e2 (x - a₀)
  have hinjB : Function.Injective (fun x : ℤ × ℤ => e2 (x - a₀)) := e2.injective.comp sub_left_injective
  have hB_card : B.card = m - 1 := by rw [Finset.card_image_of_injective _ hinjB, Finset.card_erase_of_mem ha₀]
  have hB_zsf : ZeroSumFree B := by
    intro T hT hTne hsum
    refine hAbox_na.zeroSumFree_shift ha₀ (T.image e2.symm) (fun z hz => ?_) (hTne.image _) ?_
    · obtain ⟨f, hfT, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT hfT)
      exact Finset.mem_image.mpr ⟨x, hx, e2.symm_apply_apply (x - a₀)⟩
    · rw [Finset.sum_image (fun _ _ _ _ h => e2.symm.injective h), ← map_sum, hsum, map_zero]
  let Lfun : Fin 2 → ℕ := fun i => if i = 0 then L₁ else L₂
  have hLfun_pos : ∀ i : Fin 2, 1 ≤ Lfun i := fun i => by dsimp only [Lfun]; split_ifs <;> omega
  have hBL : ∀ b ∈ B, ∀ i : Fin 2, |b i| ≤ (Lfun i : ℤ) := by
    intro b hb i; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have h1 := hAbox_box x (Finset.mem_of_mem_erase hx); have h2 := hAbox_box a₀ ha₀
    dsimp only [e2, AddEquiv.coe_mk, Equiv.coe_fn_mk, Lfun]
    split_ifs <;> (simp only [Prod.fst_sub, Prod.snd_sub, abs_le]; constructor <;> omega)
  let pB : (Fin 2 → ℤ) → ℝ := fun b => p (e2.symm b + a₀)
  set c₀ : ℝ := (1 : ℝ) / (4 * (10 : ℝ) ^ (42 : ℕ))
  have hc₀_pos : 0 < c₀ := div_pos zero_lt_one (mul_pos (by norm_num) (ten_pow_pos 42))
  have hpB_lo : ∀ b ∈ B, c₀ ≤ pB b := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    simpa only [pB, e2.symm_apply_apply, sub_add_cancel] using (hp x hx).1
  have hpB_hi : ∀ b ∈ B, pB b ≤ 1 / 4 := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    simpa only [pB, e2.symm_apply_apply, sub_add_cancel] using (hp x hx).2
  have hbalB : ∀ i : Fin 2, ∑ b ∈ B, pB b * (b i : ℝ) = 0 := by
    intro i; rw [Finset.sum_image (fun _ _ _ _ h => hinjB h)]
    have hi : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hi with h0 | h1
    · have h0' : i = 0 := Fin.ext h0; rw [h0']
      convert hbal1 using 2 with x
      have hp' : pB (e2 (x - a₀)) = p x := by dsimp only [pB]; rw [e2.symm_apply_apply, sub_add_cancel]
      rw [hp']; simp only [e2, AddEquiv.coe_mk, Equiv.coe_fn_mk, ↓reduceIte, Prod.fst_sub, Int.cast_sub]
    · have h1' : i = 1 := Fin.ext h1; rw [h1']
      convert hbal2 using 2 with x
      have hp' : pB (e2 (x - a₀)) = p x := by dsimp only [pB]; rw [e2.symm_apply_apply, sub_add_cancel]
      rw [hp']; simp only [e2, AddEquiv.coe_mk, Equiv.coe_fn_mk, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Prod.snd_sub, Int.cast_sub]
  have hprodL : ∏ i : Fin 2, (Lfun i : ℝ) = (L₁ : ℝ) * (L₂ : ℝ) := by
    rw [Fin.prod_univ_two]; dsimp only [Lfun]; simp
  have hB_half : (m : ℝ) / 2 ≤ (B.card : ℝ) := by
    have : (B.card : ℝ) = (m : ℝ) - 1 := by rw [hB_card]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    linarith
  have hB_le_N : (B.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : B.card ≤ N)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
  have hV_ub : 8 * (200 : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * ((L₁ : ℝ) * (L₂ : ℝ)) ≤ (N : ℝ) ^ (4 : ℕ) := by
    have hB2 : (B.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hB_pos.le hB_le_N 2
    have h1 : 8 * (200 : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * ((L₁ : ℝ) * (L₂ : ℝ)) ≤
        8 * (200 : ℝ) ^ 2 * (N : ℝ) ^ 2 * (36 * (N : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB2 (by norm_num)) hArea (mul_nonneg hL1_pos.le hL2_pos.le) (mul_nonneg (by norm_num) (pow_nonneg hNpos.le 2))
    have hcoef : 8 * (200 : ℝ) ^ 2 * 36 ≤ (N : ℝ) := by
      have : (100000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNbig
      linarith only [this]
    have h2 : (8 * (200 : ℝ) ^ 2 * 36) * (N : ℝ) ^ 3 ≤ (N : ℝ) * (N : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hNpos.le 3)
    have heq1 : 8 * (200 : ℝ) ^ 2 * (N : ℝ) ^ 2 * (36 * (N : ℝ)) = (8 * (200 : ℝ) ^ 2 * 36) * (N : ℝ) ^ 3 := by ring
    have heq2 : (N : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ (4 : ℕ) := by ring
    linarith only [h1, h2, heq1, heq2]
  have hexp_small : Real.exp (-c₀ * (B.card : ℝ)) ≤
      1 / (8 * (200 : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * ∏ i : Fin 2, (Lfun i : ℝ)) := by
    rw [hprodL, neg_mul, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) (pow_pos hB_pos 2)) (mul_pos hL1_pos hL2_pos))
    have hbase : (10 : ℝ) ^ (15 : ℕ) * (N : ℝ) ^ ((55 : ℝ) / 100) ≤ c₀ * (B.card : ℝ) / 10 := by
      have h1 : (10 : ℝ) ^ (15 : ℕ) * (8 * (10 : ℝ) ^ (43 : ℕ)) ≤ bigC :=
        le_trans (by norm_num : (10 : ℝ) ^ (15 : ℕ) * (8 * (10 : ℝ) ^ (43 : ℕ)) ≤ (10 : ℝ) ^ (60 : ℕ)) (ten_pow_le_bigC (by omega))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le ((55 : ℝ) / 100))
      have h3 : (10 : ℝ) ^ (15 : ℕ) * (N : ℝ) ^ ((55 : ℝ) / 100) * (8 * (10 : ℝ) ^ (43 : ℕ)) ≤ (m : ℝ) := by linarith only [h2, hgt]
      have h4 : (m : ℝ) / (8 * (10 : ℝ) ^ (43 : ℕ)) ≤ c₀ * (B.card : ℝ) / 10 := by
        dsimp only [c₀]
        have hmul := mul_le_mul_of_nonneg_left hB_half hc₀_pos.le
        have heq : (m : ℝ) / (8 * (10 : ℝ) ^ (43 : ℕ)) = (1 / (4 * (10 : ℝ) ^ (42 : ℕ))) * ((m : ℝ) / 2) / 10 := by ring
        rw [heq]; exact div_le_div_of_nonneg_right hmul (by norm_num)
      have h5 : (10 : ℝ) ^ (15 : ℕ) * (N : ℝ) ^ ((55 : ℝ) / 100) ≤ (m : ℝ) / (8 * (10 : ℝ) ^ (43 : ℕ)) :=
        (le_div_iff₀ (mul_pos (by norm_num) (ten_pow_pos 43))).mpr h3
      exact le_trans h5 h4
    have hten := pow_ten_le_exp (mul_nonneg hc₀_pos.le hB_pos.le : 0 ≤ c₀ * (B.card : ℝ))
    have hpow10 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by norm_num) 15) (Real.rpow_nonneg hNpos.le _)) hbase 10
    have hrpow_N : (N : ℝ) ^ (4 : ℕ) ≤ ((N : ℝ) ^ ((55 : ℝ) / 100)) ^ 10 := by
      rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_natCast ((N : ℝ) ^ _) 10, ← Real.rpow_mul hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have h150 : (1 : ℝ) ≤ ((10 : ℝ) ^ (15 : ℕ)) ^ 10 := one_le_pow₀ (by norm_num)
    have hmul : (N : ℝ) ^ (4 : ℕ) ≤ ((10 : ℝ) ^ (15 : ℕ) * (N : ℝ) ^ ((55 : ℝ) / 100)) ^ 10 := by
      rw [mul_pow]; exact le_trans (by rw [one_mul]; exact hrpow_N) (mul_le_mul_of_nonneg_right h150 (pow_nonneg (Real.rpow_nonneg hNpos.le _) 10))
    exact le_trans hV_ub (le_trans hmul (le_trans hpow10 hten))
  obtain ⟨α, B', hB'B, hα_half, ⟨i₀, hi₀⟩, hB'_card, hB'_dist⟩ :=
    fourier_lift (d := 2) (by omega) (le_refl 2) hB_zsf (by omega) Lfun hLfun_pos hBL hc₀_pos
      (by dsimp only [c₀]; norm_num) pB hpB_lo hpB_hi hbalB hexp_small
  set R : ℝ := Real.sqrt (100 * Real.log (8 * (200 : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * ∏ i : Fin 2, (Lfun i : ℝ)) / (6 * c₀ * (B.card : ℝ)))
  have hL12_ge1 : (1 : ℝ) ≤ (L₁ : ℝ) * (L₂ : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hL1) (by exact_mod_cast hL2)
  have hB2_ge1 : (1 : ℝ) ≤ (B.card : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ B.card))
  have hV_gt1 : 1 < 8 * (200 : ℝ) ^ 2 * (B.card : ℝ) ^ 2 * ((L₁ : ℝ) * (L₂ : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (B.card : ℝ) ^ 2 * ((L₁ : ℝ) * (L₂ : ℝ)) := one_le_mul_of_one_le_of_one_le hB2_ge1 hL12_ge1
    linarith only [h1]
  have hR_pos : 0 < R := by
    apply Real.sqrt_pos.mpr; rw [hprodL]
    exact div_pos (mul_pos (by norm_num) (Real.log_pos hV_gt1)) (mul_pos (mul_pos (by norm_num) hc₀_pos) hB_pos)
  have hR_ub : R ≤ (10 : ℝ) ^ (24 : ℕ) * (N : ℝ) ^ ((2 : ℝ) / 100) / (m : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp only [R]; rw [hprodL]
    exact step_2d_fourier_R_ub hNpos hm_pos hB_pos hc₀_pos hV_gt1 hV_ub hB_half (by dsimp only [c₀]; norm_num)
  let S₂ : Finset (ℤ × ℤ) := B'.image e2.symm
  have hS₂_sub : S₂ ⊆ (A_box.erase a₀).image (· + (-a₀)) := by
    intro q hq; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hB'B hb)
    exact Finset.mem_image.mpr ⟨x, hx, by rw [e2.symm_apply_apply, sub_eq_add_neg]⟩
  have hS₂_na : NonAvg S₂ := ((hAbox_na.subset (Finset.erase_subset _ _)).image_add (-a₀)).subset hS₂_sub
  have hS₂_card : S₂.card = B'.card := Finset.card_image_of_injective _ e2.symm.injective
  let assoc3 : ((ℤ × ℤ) × ℤ) ≃+ (ℤ × ℤ × ℤ) :=
    { toFun := fun z => (z.1.1, z.1.2, z.2), invFun := fun z => ((z.1, z.2.1), z.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  let S₃ : Finset (ℤ × ℤ × ℤ) := (S₂.image fun q => (q, round (α 0 * (q.1 : ℝ) + α 1 * (q.2 : ℝ)))).image assoc3
  have hS₃_na : NonAvg S₃ := (hS₂_na.graph _).image_hom assoc3.toAddMonoidHom assoc3.injective
  have hS₃_card : S₃.card = B'.card := by
    rw [Finset.card_image_of_injective _ assoc3.injective,
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hS₂_card]
  have hB'_98 : (98 : ℝ) / 100 * (m : ℝ) ≤ (B'.card : ℝ) := by
    have h1 : (B.card : ℝ) = (m : ℝ) - 1 := by rw [hB_card]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
    have h2 : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_nat
    linarith only [h1, h2, hB'_card]
  have hS₃_box : ∀ z ∈ S₃, |(z.1 : ℝ)| ≤ (L₁ : ℝ) ∧ |(z.2.1 : ℝ)| ≤ (L₂ : ℝ) ∧
      |(z.2.2 : ℝ) - α 0 * (z.1 : ℝ) - α 1 * (z.2.1 : ℝ)| ≤ R := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨b, hbB', rfl⟩ := Finset.mem_image.mp hq
    have h0 : |b 0| ≤ (L₁ : ℤ) := by simpa only [Lfun, ↓reduceIte] using hBL b (hB'B hbB') 0
    have h1 : |b 1| ≤ (L₂ : ℤ) := by simpa only [Lfun, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] using hBL b (hB'B hbB') 1
    have h0R : |(b 0 : ℝ)| ≤ (L₁ : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr h0; simpa only [Int.cast_abs, Int.cast_natCast] using h
    have h1R : |(b 1 : ℝ)| ≤ (L₂ : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr h1; simpa only [Int.cast_abs, Int.cast_natCast] using h
    have hd := hB'_dist b hbB'; rw [Fin.sum_univ_two] at hd
    change |(b 0 : ℝ)| ≤ (L₁ : ℝ) ∧ |(b 1 : ℝ)| ≤ (L₂ : ℝ) ∧
      |(round (α 0 * (b 0 : ℝ) + α 1 * (b 1 : ℝ)) : ℝ) - α 0 * (b 0 : ℝ) - α 1 * (b 1 : ℝ)| ≤ R
    refine ⟨h0R, h1R, ?_⟩
    rw [sub_sub, abs_sub_comm]; exact hd
  rcases hermite_3d_parallelepiped hL1_pos hL2_pos hR_pos hS₃_box with
    ⟨cv, hcv_prim, hcv_ne, hcv_dot⟩ | ⟨N₁, N₂, N₃, ψ, t₃, hψ_inj, hN1, hN2, hN3, hN3_ub, hvol, hS₃_emb⟩
  · let S_box : Finset (ℤ × ℤ) := S₂.image (· + a₀)
    have hSbox_sub : S_box ⊆ A_box := fun q hq => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hS₂_sub hr)
      have hx' : r + a₀ = x := by rw [← heq]; simp
      rw [hx']; exact Finset.mem_of_mem_erase hx
    have hSbox_card : S_box.card = B'.card := by rw [Finset.card_image_of_injective _ (add_left_injective a₀), hS₂_card]
    have hSbox_eq : ∀ q ∈ S_box, cv.1 * (q.1 - a₀.1) + cv.2.1 * (q.2 - a₀.2) +
        cv.2.2 * round (α 0 * ((q.1 : ℝ) - (a₀.1 : ℝ)) + α 1 * ((q.2 : ℝ) - (a₀.2 : ℝ))) = 0 := by
      intro q hq; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      have hmem : (r.1, r.2, round (α 0 * (r.1 : ℝ) + α 1 * (r.2 : ℝ))) ∈ S₃ :=
        Finset.mem_image.mpr ⟨(r, round (α 0 * (r.1 : ℝ) + α 1 * (r.2 : ℝ))), Finset.mem_image_of_mem _ hr, rfl⟩
      have hd := hcv_dot _ hmem; dsimp only [dot3] at hd
      simpa only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, Int.cast_add] using hd
    have hSbox_dist : ∀ q ∈ S_box,
        |(round (α 0 * ((q.1 : ℝ) - (a₀.1 : ℝ)) + α 1 * ((q.2 : ℝ) - (a₀.2 : ℝ))) : ℝ) -
          α 0 * ((q.1 : ℝ) - (a₀.1 : ℝ)) - α 1 * ((q.2 : ℝ) - (a₀.2 : ℝ))| ≤ R := by
      intro q hq; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      have hmem : (r.1, r.2, round (α 0 * (r.1 : ℝ) + α 1 * (r.2 : ℝ))) ∈ S₃ :=
        Finset.mem_image.mpr ⟨(r, round (α 0 * (r.1 : ℝ) + α 1 * (r.2 : ℝ))), Finset.mem_image_of_mem _ hr, rfl⟩
      simpa only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, Int.cast_add] using (hS₃_box _ hmem).2.2
    have hB13_le : (B.card : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hB_pos.le (by exact_mod_cast (by omega : B.card ≤ m)) (by norm_num)
    have hLi_pos : (0 : ℝ) < ((if i₀ = 0 then L₁ else L₂ : ℕ) : ℝ) := by split_ifs <;> assumption
    have hi₀_m : 1 / (40 * (m : ℝ) ^ ((1 : ℝ) / 3) * ((if i₀ = 0 then L₁ else L₂ : ℕ) : ℝ)) < |α i₀| := by
      have hi' : 1 / (40 * (B.card : ℝ) ^ ((1 : ℝ) / 3) * ((if i₀ = 0 then L₁ else L₂ : ℕ) : ℝ)) < |α i₀| := by
        have heq : (20 : ℝ) * ((2 : ℕ) : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / 3) * (Lfun i₀ : ℝ) =
            40 * (B.card : ℝ) ^ ((1 : ℝ) / 3) * ((if i₀ = 0 then L₁ else L₂ : ℕ) : ℝ) := by
          dsimp only [Lfun]; norm_num
        rwa [heq] at hi₀
      have hpos_d : 0 < 40 * (B.card : ℝ) ^ ((1 : ℝ) / 3) * ((if i₀ = 0 then L₁ else L₂ : ℕ) : ℝ) :=
        mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hB_pos _)) hLi_pos
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB13_le (by norm_num : (0 : ℝ) ≤ 40)) hLi_pos.le
      exact lt_of_le_of_lt (one_div_le_one_div_of_le hpos_d hmul) hi'
    exact step_2d_fourier_hyperplane hNpos hL1_pos hL2_pos hm_pos (by omega) hEcard hArea hsublat
      hAbox_E hAbox_na hAbox_box hgt hno_line hpara_contra ih2 ha₀ hSbox_sub
      (by rwa [hSbox_card]) hα_half hi₀_m hR_pos hR_ub hcv_prim hcv_ne hSbox_eq hSbox_dist
  · let S₃' : Finset (ℤ × ℤ × ℤ) := S₃.image fun z => ψ z + t₃
    have hS₃'_na : NonAvg S₃' := by
      have heq : S₃' = (S₃.image ψ).image (· + t₃) := by rw [Finset.image_image]; rfl
      rw [heq]; exact (hS₃_na.image_hom ψ hψ_inj).image_add t₃
    have hS₃'_card : S₃'.card = B'.card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => hψ_inj (add_right_cancel h)), hS₃_card]
    exact step_2d_fourier_box (by omega) hNpos hL1_pos hL2_pos hm_pos hArea hgt hR_pos hR_ub
      (by rwa [hS₃'_card]) hN1 hN2 hN3 hN3_ub hvol hS₃'_na (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz; exact hS₃_emb w hw) ih2
private lemma step_2d (N : ℕ) (hN : bigC ≤ (N : ℝ))
    (ih1 : ∀ L : ℕ, 1 ≤ L → L ≤ N → ∀ A : Finset ℤ, NonAvg A →
      (∀ x ∈ A, 0 ≤ x ∧ x < (L : ℤ)) → (A.card : ℝ) ≤ bigC * (L : ℝ) ^ ((45 : ℝ) / 100))
    (ih2 : ∀ a b c cx cy : ℝ, 0 < a → 0 < a * c - b ^ 2 → (ellipseFinset a b c cx cy).card < N →
      ∀ A ⊆ ellipseFinset a b c cx cy, NonAvg A →
        (A.card : ℝ) ≤ bigC * ((ellipseFinset a b c cx cy).card : ℝ) ^ ((55 : ℝ) / 100))
    {a b c cx cy : ℝ} (ha : 0 < a) (hΔ : 0 < a * c - b ^ 2)
    (hEcard : (ellipseFinset a b c cx cy).card = N)
    {A : Finset (ℤ × ℤ)} (hAE : A ⊆ ellipseFinset a b c cx cy) (hAna : NonAvg A) :
    (A.card : ℝ) ≤ bigC * (N : ℝ) ^ ((55 : ℝ) / 100) := by
  classical
  by_contra hgt; push Not at hgt
  have hCpos : 0 < bigC := bigC_pos
  set E := ellipseFinset a b c cx cy; set m : ℕ := A.card
  have hN1000 : 1000 ≤ N := by
    have : (1000 : ℝ) ≤ (N : ℝ) := le_trans (le_trans (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ (4 : ℕ)) (ten_pow_le_bigC (by omega))) hN
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN10 : (10 : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) ^ ((10 : ℝ) / 100) := rpow_base_ten_ge hN (by norm_num) 20 (by norm_num)
  have hN55_split : (N : ℝ) ^ ((55 : ℝ) / 100) = (N : ℝ) ^ ((45 : ℝ) / 100) * (N : ℝ) ^ ((10 : ℝ) / 100) := by
    rw [← Real.rpow_add hNpos]; norm_num
  rcases ellipseFinset_structure ha hΔ hAE hAna with
    ⟨T, hTna, hTcard, hTbd⟩ | ⟨L₁, L₂, φ, t, hL1, hL2, hArea, hEbox, hsublat⟩
  · have hih := ih1 N (by omega) (le_refl N) T hTna (fun x hx => by rw [← hEcard]; exact hTbd x hx)
    have h1 : (201 : ℝ) < (N : ℝ) ^ ((10 : ℝ) / 100) := lt_of_lt_of_le (by norm_num) hN10
    have h2 : 201 * (bigC * (N : ℝ) ^ ((45 : ℝ) / 100)) < bigC * (N : ℝ) ^ ((55 : ℝ) / 100) := by
      rw [hN55_split]
      have := mul_lt_mul_of_pos_right h1 (mul_pos bigC_pos (Real.rpow_pos_of_pos hNpos ((45 : ℝ) / 100)))
      linarith only [this]
    linarith
  · rw [hEcard] at hArea
    let A_box : Finset (ℤ × ℤ) := A.image fun p => φ p + t
    have hinjφ : Function.Injective (fun p : ℤ × ℤ => φ p + t) := fun _ _ h => φ.injective (add_right_cancel h)
    have hAbox_card : A_box.card = m := Finset.card_image_of_injective _ hinjφ
    have hAbox_na : NonAvg A_box := by
      have heq : A_box = (A.image φ).image (· + t) := by rw [Finset.image_image]; rfl
      rw [heq]; exact (hAna.image_hom φ.toAddMonoidHom φ.injective).image_add t
    have hAbox_E : A_box ⊆ E.image fun p => φ p + t := Finset.image_subset_image hAE
    have hAbox_box : ∀ p ∈ A_box, 0 ≤ p.1 ∧ p.1 < (L₁ : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (L₂ : ℤ) := by
      intro q hq; obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hq; exact hEbox p (hAE hpA)
    set δ : ℝ := (1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)
    set η : ℝ := (1 : ℝ) / (10 : ℝ) ^ (30 : ℕ)
    have hδpos : 0 < δ := div_pos zero_lt_one (ten_pow_pos 12)
    have hηpos : 0 < η := div_pos zero_lt_one (ten_pow_pos 30)
    have hline_ub : ∀ S ⊆ A_box, ∀ u : ℝ × ℝ, u ≠ (0, 0) → ∀ c₀ : ℝ,
        (∀ q ∈ S, u.1 * (q.1 : ℝ) + u.2 * (q.2 : ℝ) = c₀) → (S.card : ℝ) ≤ bigC * (N : ℝ) ^ ((45 : ℝ) / 100) := by
      intro S hSA u hu c₀ hline
      obtain ⟨T, hTna, hTcard, hTbd⟩ := ellipse_line_card_le ha hΔ (hSA.trans hAbox_E) (hAbox_na.subset hSA) hu hline
      have hih := ih1 N (by omega) (le_refl N) T hTna (fun x hx => by rw [← hEcard]; exact hTbd x hx)
      rwa [hTcard] at hih
    have hno_line : ∀ u : ℝ × ℝ, u ≠ (0, 0) → ∀ c₀ : ℝ,
        ((A_box.filter fun x => u.1 * (x.1 : ℝ) + u.2 * (x.2 : ℝ) = c₀).card : ℝ) < δ * (A_box.card : ℝ) := by
      intro u hu c₀
      have hub := hline_ub _ (Finset.filter_subset _ _) u hu c₀ (fun q hq => (Finset.mem_filter.mp hq).2)
      have h1 : (1 : ℝ) < δ * (N : ℝ) ^ ((10 : ℝ) / 100) := by
        dsimp only [δ]; have : (10 : ℝ) ^ (12 : ℕ) < (10 : ℝ) ^ (20 : ℕ) := by norm_num
        have hlt : (10 : ℝ) ^ (12 : ℕ) < (N : ℝ) ^ ((10 : ℝ) / 100) := lt_of_lt_of_le this hN10
        rw [one_div_mul_eq_div, lt_div_iff₀ (ten_pow_pos 12)]; linarith only [hlt]
      have h2 : bigC * (N : ℝ) ^ ((45 : ℝ) / 100) < δ * (bigC * (N : ℝ) ^ ((55 : ℝ) / 100)) := by
        rw [hN55_split]
        have := mul_lt_mul_of_pos_left h1 (mul_pos bigC_pos (Real.rpow_pos_of_pos hNpos ((45 : ℝ) / 100)))
        linarith only [this]
      rw [hAbox_card]; exact lt_of_le_of_lt hub (lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hgt.le hδpos.le))
    have hpara_contra : ∀ S ⊆ A_box, δ * (A_box.card : ℝ) ≤ (S.card : ℝ) →
        ∀ (sw : Bool) (A' B' α x₀ y₀ : ℝ), 0 < A' → 0 < B' →
          A' * B' ≤ ((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) * (N : ℝ) →
          (∀ p ∈ S, let q := if sw then (p.2, p.1) else p
            |(q.1 : ℝ) - x₀| ≤ A' ∧ |(q.2 : ℝ) - y₀ - α * ((q.1 : ℝ) - x₀)| ≤ B') → False := by
      intro S hSA hScard sw A' B' α x₀ y₀ hA' hB' hAB hSpara
      let S' : Finset (ℤ × ℤ) := if sw then S.image (fun p => (p.2, p.1)) else S
      have hS'_na : NonAvg S' := by
        dsimp only [S']; split_ifs; exact (hAbox_na.subset hSA).image_swap; exact hAbox_na.subset hSA
      have hS'_card : S'.card = S.card := by
        dsimp only [S']; split_ifs
        · exact Finset.card_image_of_injective _ (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        · rfl
      have hS'_para : ∀ q ∈ S', |(q.1 : ℝ) - x₀| ≤ A' ∧ |(q.2 : ℝ) - y₀ - α * ((q.1 : ℝ) - x₀)| ≤ B' := by
        intro q hq; dsimp only [S'] at hq; split_ifs at hq with hsw
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; simpa only [hsw, ↓reduceIte] using hSpara p hp
        · simpa only [hsw, Bool.false_eq_true, ↓reduceIte] using hSpara q hq
      rcases parallelogram_to_ellipse_or_lines hA' hB' hS'_para with
        ⟨e₁, _hprim, k₁, k₂, _, e₂, hdet, hlines⟩ | ⟨a', b', c', ha', hΔ', hSE', hE'card⟩
      · have he1_ne : e₁ ≠ (0, 0) := fun h0 => by rw [h0] at hdet; simp at hdet
        let u : ℝ × ℝ := if sw then ((e₁.1 : ℝ), -(e₁.2 : ℝ)) else (-(e₁.2 : ℝ), (e₁.1 : ℝ))
        have hu_ne : u ≠ (0, 0) := by
          intro h0; apply he1_ne; dsimp only [u] at h0; split_ifs at h0
          · have h1 : (e₁.1 : ℝ) = 0 := congrArg Prod.fst h0; have h2 : -(e₁.2 : ℝ) = 0 := congrArg Prod.snd h0
            exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast neg_eq_zero.mp h2)
          · have h1 : -(e₁.2 : ℝ) = 0 := congrArg Prod.fst h0; have h2 : (e₁.1 : ℝ) = 0 := congrArg Prod.snd h0
            exact Prod.ext (by exact_mod_cast h2) (by exact_mod_cast neg_eq_zero.mp h1)
        let L1 := S.filter fun p => u.1 * (p.1 : ℝ) + u.2 * (p.2 : ℝ) = (k₁ : ℝ)
        let L2 := S.filter fun p => u.1 * (p.1 : ℝ) + u.2 * (p.2 : ℝ) = (k₂ : ℝ)
        have hS_sub_u : S ⊆ L1 ∪ L2 := by
          intro p hp
          have hq : (if sw then (p.2, p.1) else p) ∈ S' := by
            dsimp only [S']; split_ifs; exact Finset.mem_image_of_mem _ hp; exact hp
          have hdetR : (e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ) = 1 := by exact_mod_cast hdet
          have hdot_k : ∀ k m' : ℤ, (if sw then (p.2, p.1) else p) = (k * e₂.1 + m' * e₁.1, k * e₂.2 + m' * e₁.2) →
              u.1 * (p.1 : ℝ) + u.2 * (p.2 : ℝ) = (k : ℝ) := by
            intro k m' heq
            dsimp only [u]; cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
            · have h1 : (p.1 : ℝ) = (k : ℝ) * (e₂.1 : ℝ) + (m' : ℝ) * (e₁.1 : ℝ) := by exact_mod_cast congrArg Prod.fst heq
              have h2 : (p.2 : ℝ) = (k : ℝ) * (e₂.2 : ℝ) + (m' : ℝ) * (e₁.2 : ℝ) := by exact_mod_cast congrArg Prod.snd heq
              rw [h1, h2]; calc -(e₁.2 : ℝ) * ((k : ℝ) * (e₂.1 : ℝ) + (m' : ℝ) * (e₁.1 : ℝ)) + (e₁.1 : ℝ) * ((k : ℝ) * (e₂.2 : ℝ) + (m' : ℝ) * (e₁.2 : ℝ))
                  = (k : ℝ) * ((e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ)) := by ring
                _ = (k : ℝ) := by rw [hdetR, mul_one]
            · have h1 : (p.2 : ℝ) = (k : ℝ) * (e₂.1 : ℝ) + (m' : ℝ) * (e₁.1 : ℝ) := by exact_mod_cast congrArg Prod.fst heq
              have h2 : (p.1 : ℝ) = (k : ℝ) * (e₂.2 : ℝ) + (m' : ℝ) * (e₁.2 : ℝ) := by exact_mod_cast congrArg Prod.snd heq
              rw [h1, h2]; calc (e₁.1 : ℝ) * ((k : ℝ) * (e₂.2 : ℝ) + (m' : ℝ) * (e₁.2 : ℝ)) + -(e₁.2 : ℝ) * ((k : ℝ) * (e₂.1 : ℝ) + (m' : ℝ) * (e₁.1 : ℝ))
                  = (k : ℝ) * ((e₁.1 : ℝ) * (e₂.2 : ℝ) - (e₁.2 : ℝ) * (e₂.1 : ℝ)) := by ring
                _ = (k : ℝ) := by rw [hdetR, mul_one]
          rcases hlines _ hq with ⟨m', hm'⟩ | ⟨m', hm'⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hdot_k k₁ m' hm'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hdot_k k₂ m' hm'⟩)
        have hL1 := hline_ub L1 (Finset.Subset.trans (Finset.filter_subset _ _) hSA) u hu_ne (k₁ : ℝ) (fun q hq => (Finset.mem_filter.mp hq).2)
        have hL2 := hline_ub L2 (Finset.Subset.trans (Finset.filter_subset _ _) hSA) u hu_ne (k₂ : ℝ) (fun q hq => (Finset.mem_filter.mp hq).2)
        have hcu : (S.card : ℝ) ≤ (L1.card : ℝ) + (L2.card : ℝ) := by exact_mod_cast le_trans (Finset.card_le_card hS_sub_u) (Finset.card_union_le L1 L2)
        have h2lt : (2 : ℝ) < δ * (N : ℝ) ^ ((10 : ℝ) / 100) := by
          dsimp only [δ]; have hlt : 2 * (10 : ℝ) ^ (12 : ℕ) < (N : ℝ) ^ ((10 : ℝ) / 100) := lt_of_lt_of_le (by norm_num) hN10
          rw [one_div_mul_eq_div, lt_div_iff₀ (ten_pow_pos 12)]; linarith only [hlt]
        have h2C : 2 * (bigC * (N : ℝ) ^ ((45 : ℝ) / 100)) < δ * (bigC * (N : ℝ) ^ ((55 : ℝ) / 100)) := by
          rw [hN55_split]; linarith only [mul_lt_mul_of_pos_right h2lt (mul_pos bigC_pos (Real.rpow_pos_of_pos hNpos ((45 : ℝ) / 100)))]
        rw [hAbox_card] at hScard
        have hS_ub : (S.card : ℝ) ≤ 2 * (bigC * (N : ℝ) ^ ((45 : ℝ) / 100)) := by linarith only [hcu, hL1, hL2]
        exact not_le_of_gt (lt_of_le_of_lt hS_ub (lt_of_lt_of_le h2C (mul_le_mul_of_nonneg_left hgt.le hδpos.le))) hScard
      · have hE'25 : ((ellipseFinset a' b' c' x₀ y₀).card : ℝ) ≤ ((1 : ℝ) / (10 : ℝ) ^ (25 : ℕ)) * (N : ℝ) := by
          have h1 : 22 * A' * B' = 22 * (A' * B') := by ring
          have h2 : 22 * ((1 : ℝ) / (10 : ℝ) ^ (27 : ℕ)) ≤ (1 : ℝ) / (10 : ℝ) ^ (25 : ℕ) := by norm_num
          have h3 := mul_le_mul_of_nonneg_left hAB (by norm_num : (0 : ℝ) ≤ 22)
          have h4 := mul_le_mul_of_nonneg_right h2 hNpos.le
          linarith only [hE'card, h1, h3, h4]
        have hE'lt : (ellipseFinset a' b' c' x₀ y₀).card < N := by
          have hlt1 : ((1 : ℝ) / (10 : ℝ) ^ (25 : ℕ)) * (N : ℝ) < (N : ℝ) := by
            have hc : (1 : ℝ) / (10 : ℝ) ^ (25 : ℕ) < 1 := by norm_num
            have := mul_lt_mul_of_pos_right hc hNpos; linarith only [this]
          exact_mod_cast lt_of_le_of_lt hE'25 hlt1
        have hih := ih2 a' b' c' x₀ y₀ ha' hΔ' hE'lt S' hSE' hS'_na
        rw [hS'_card] at hih; rw [hAbox_card] at hScard
        exact rpow_shrink_contra (f := (1 : ℝ) / (10 : ℝ) ^ (25 : ℕ)) (c := δ)
          bigC_pos hNpos (Nat.cast_nonneg _) (by norm_num) (div_nonneg zero_le_one (ten_pow_nonneg 25)) hδpos.le hgt hE'25 (by
            rw [show (55 : ℝ) / 100 = (11 : ℕ) / (20 : ℕ) by norm_num]
            change ((1 : ℝ) / (10 : ℝ) ^ (25 : ℕ)) ^ ((11 : ℕ) / (20 : ℕ) : ℝ) < (1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)
            refine rpow_lt_of_pow_lt (div_nonneg zero_le_one (ten_pow_nonneg 25)) (div_nonneg zero_le_one (ten_pow_nonneg 12)) (by norm_num) ?_
            rw [div_pow, one_pow, ← pow_mul, div_pow, one_pow, ← pow_mul]
            exact one_div_lt_one_div_of_lt (ten_pow_pos _) (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 10) (by omega)))
          (le_trans hScard hih)
    rcases balancing_or_strip_or_extreme_2d hL1 hL2 hAbox_box hδpos hηpos (by change ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) * ((1 : ℝ) / (10 : ℝ) ^ (30 : ℕ)) / 4 ≤ 1 / 4; norm_num) with
      ⟨a₀, ha₀, p, hp, hbal1, hbal2⟩ | ⟨S, hSA, hScard, sw, A', B', α, x₀, y₀, hA', hB', hAB, hSpara⟩ | hext
    · have hp' : ∀ x ∈ A_box.erase a₀, ((1 : ℝ) / (4 * (10 : ℝ) ^ (42 : ℕ))) ≤ p x ∧ p x ≤ 1 / 4 := by
        intro x hx; obtain ⟨h1, h2⟩ := hp x hx
        refine ⟨le_trans (by change (1 : ℝ) / (4 * (10 : ℝ) ^ (42 : ℕ)) ≤ ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) * ((1 : ℝ) / (10 : ℝ) ^ (30 : ℕ)) / 4; norm_num) h1, h2⟩
      exact step_2d_fourier hN hL1 hL2 hEcard hArea hsublat hAbox_E hAbox_na hAbox_box (by rwa [hAbox_card])
        hno_line hpara_contra ih2 ha₀ p hp' hbal1 hbal2
    · refine hpara_contra S hSA hScard sw A' B' α x₀ y₀ hA' hB' ?_ hSpara
      have h1 : η * (L₁ : ℝ) * (L₂ : ℝ) ≤ η * (36 * (N : ℝ)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hArea hηpos.le
      have h2 : η * 36 ≤ (1 : ℝ) / (10 : ℝ) ^ (27 : ℕ) := by change ((1 : ℝ) / (10 : ℝ) ^ (30 : ℕ)) * 36 ≤ _; norm_num
      have h3 := mul_le_mul_of_nonneg_right h2 hNpos.le
      rw [← mul_assoc] at h1; exact le_trans hAB (le_trans h1 h3)
    · have hδm : 1 ≤ δ * (A_box.card : ℝ) := by
        rw [hAbox_card]
        have h1 : (10 : ℝ) ^ (12 : ℕ) ≤ bigC := ten_pow_le_bigC (by omega)
        have h2 : (1 : ℝ) ≤ (N : ℝ) ^ ((55 : ℝ) / 100) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        have h3 : (10 : ℝ) ^ (12 : ℕ) ≤ (m : ℝ) := by
          have hm1 := mul_le_mul_of_nonneg_left h2 bigC_pos.le; linarith only [h1, hm1, hgt]
        change 1 ≤ ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) * (m : ℝ)
        rw [one_div_mul_eq_div, le_div_iff₀ (ten_pow_pos 12)]; linarith only [h3]
      obtain ⟨S, hSA, hScard, sw, A', B', α, x₀, y₀, hA', hB', hAB, hSpara⟩ :=
        extreme_2d_parallelogram_cap (M := 7000000000) hL1 hL2 (by omega) hAbox_box
          hδpos (by change (7000000000 : ℝ) ≤ 1 / (140 * ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ))); norm_num) hδm hno_line hext
      refine hpara_contra S hSA (by linarith only [hScard, mul_nonneg hδpos.le (Nat.cast_nonneg A_box.card)])
        sw A' B' α x₀ y₀ hA' hB' ?_ hSpara
      have h1 : (L₁ : ℝ) * (L₂ : ℝ) / (7000000000 : ℝ) ^ 3 ≤ 36 * (N : ℝ) / (7000000000 : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hArea (pow_nonneg (by norm_num) 3)
      have h2 : 36 / (7000000000 : ℝ) ^ 3 ≤ (1 : ℝ) / (10 : ℝ) ^ (27 : ℕ) := by norm_num
      have h3 : 36 * (N : ℝ) / (7000000000 : ℝ) ^ 3 = (36 / (7000000000 : ℝ) ^ 3) * (N : ℝ) := by ring
      exact le_trans hAB (le_trans h1 (by rw [h3]; exact mul_le_mul_of_nonneg_right h2 hNpos.le))
private lemma nonAvg_mutual_bound : ∀ N : ℕ,
    (∀ L : ℕ, 1 ≤ L → L ≤ N → ∀ A : Finset ℤ, NonAvg A →
      (∀ x ∈ A, 0 ≤ x ∧ x < (L : ℤ)) → (A.card : ℝ) ≤ bigC * (L : ℝ) ^ ((45 : ℝ) / 100)) ∧
    (∀ a b c cx cy : ℝ, 0 < a → 0 < a * c - b ^ 2 → (ellipseFinset a b c cx cy).card ≤ N →
      ∀ A ⊆ ellipseFinset a b c cx cy, NonAvg A →
        (A.card : ℝ) ≤ bigC * ((ellipseFinset a b c cx cy).card : ℝ) ^ ((55 : ℝ) / 100)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have h1d : ∀ L : ℕ, 1 ≤ L → L ≤ N → ∀ A : Finset ℤ, NonAvg A →
        (∀ x ∈ A, 0 ≤ x ∧ x < (L : ℤ)) → (A.card : ℝ) ≤ bigC * (L : ℝ) ^ ((45 : ℝ) / 100) := by
      intro L hL1 hLN A hAna hA
      rcases lt_or_eq_of_le hLN with hlt | rfl
      · exact (ih L hlt).1 L hL1 (le_refl L) A hAna hA
      · by_cases hbig : bigC ≤ (L : ℝ)
        · exact step_1d L hbig (fun L' h1 hlt' => (ih L' hlt').1 L' h1 (le_refl L'))
            (fun a b c cx cy ha hΔ hlt' => (ih _ hlt').2 a b c cx cy ha hΔ (le_refl _)) hAna hA
        · push Not at hbig
          have hsub : A ⊆ Finset.Icc 0 ((L : ℤ) - 1) := fun x hx => Finset.mem_Icc.mpr ⟨(hA x hx).1, by have := (hA x hx).2; omega⟩
          have hc : A.card ≤ L := by have := Finset.card_le_card hsub; have := int_card_Icc 0 ((L : ℤ) - 1) (by omega); omega
          have h1 : (1 : ℝ) ≤ (L : ℝ) ^ ((45 : ℝ) / 100) := Real.one_le_rpow (by exact_mod_cast hL1) (by norm_num)
          have hcR : (A.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hc
          nlinarith only [hcR, hbig, h1, bigC_pos]
    refine ⟨h1d, ?_⟩
    intro a b c cx cy ha hΔ hEle A hAE hAna
    rcases lt_or_eq_of_le hEle with hlt | heq
    · exact (ih _ hlt).2 a b c cx cy ha hΔ (le_refl _) A hAE hAna
    · by_cases hbig : bigC ≤ (N : ℝ)
      · rw [heq]; exact step_2d N hbig h1d (fun a' b' c' cx' cy' ha' hΔ' hlt' => (ih _ hlt').2 a' b' c' cx' cy' ha' hΔ' (le_refl _)) ha hΔ heq hAE hAna
      · push Not at hbig
        rcases Nat.eq_zero_or_pos (ellipseFinset a b c cx cy).card with h0 | hpos
        · have hA0 : A.card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_le_card hAE)
          rw [hA0, h0]; simp
        · have h1 : (1 : ℝ) ≤ ((ellipseFinset a b c cx cy).card : ℝ) ^ ((55 : ℝ) / 100) :=
            Real.one_le_rpow (by exact_mod_cast hpos) (by norm_num)
          have hle : (A.card : ℝ) ≤ ((ellipseFinset a b c cx cy).card : ℝ) := by exact_mod_cast Finset.card_le_card hAE
          rw [heq] at hle h1 ⊢; nlinarith only [hle, hbig, h1, bigC_pos]
private lemma F_le_rpow (N : ℕ) (hN : 1 ≤ N) :
    (F N : ℝ) ≤ bigC * (N : ℝ) ^ ((45 : ℝ) / 100) := by
  obtain ⟨A, hA, hnd, hcard⟩ := exists_card_eq_F N
  let A' : Finset ℤ := (A.image (Nat.cast : ℕ → ℤ)).image (· + (-1))
  have hA'na : NonAvg A' := (nonAvg_of_nonDividing hnd).image_add (-1)
  have hA'card : A'.card = F N := by
    rw [Finset.card_image_of_injective _ (add_left_injective (-1)),
      Finset.card_image_of_injective _ Nat.cast_injective, hcard]
  have hA'bd : ∀ x ∈ A', 0 ≤ x ∧ x < (N : ℤ) := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    have hmem := Finset.mem_Icc.mp (hA hn); omega
  have hbd := (nonAvg_mutual_bound N).1 N hN (le_refl N) A' hA'na hA'bd
  rwa [hA'card] at hbd

/--
Let $F(N)$ be the maximal size of $A \subseteq \{1, \dots, N\}$ such that no $a \in A$ divides
the sum of any distinct elements of $A \setminus \{a\}$. Is it true that
$F(N) > N^{1/2 - o(1)}$?

The answer is no, by our quantitative bound $F(N) \le C_0 N^{9/20}$.
-/
theorem erdos_131 :
    ¬ ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 2 - f N) < (F N : ℝ) := by
  rintro ⟨f, hf, hlow⟩
  have hf' : ∀ᶠ N : ℕ in atTop, f N < 1 / 40 := hf.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((10 : ℝ) ^ (400000 : ℕ))
  obtain ⟨N, hNge, hlt, hfN⟩ := ((eventually_ge_atTop (max 1 N₀)).and (hlow.and hf')).exists
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hNge
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_big : (10 : ℝ) ^ (400000 : ℕ) ≤ (N : ℝ) := le_trans hN₀ (by exact_mod_cast le_trans (le_max_right 1 N₀) hNge)
  have hC : bigC ≤ (N : ℝ) ^ ((1 : ℝ) / 40) := by
    unfold bigC
    calc (10 : ℝ) ^ (10000 : ℕ) = ((10 : ℝ) ^ (400000 : ℕ)) ^ ((1 : ℝ) / 40) := by
          rw [← Real.rpow_natCast 10 10000, ← Real.rpow_natCast 10 400000, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 40) := Real.rpow_le_rpow (ten_pow_nonneg 400000) hN_big (by norm_num)
  have hup : (F N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - f N) :=
    calc (F N : ℝ) ≤ bigC * (N : ℝ) ^ ((45 : ℝ) / 100) := F_le_rpow N hN1
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 40) * (N : ℝ) ^ ((45 : ℝ) / 100) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ ((1 : ℝ) / 40 + (45 : ℝ) / 100) := (Real.rpow_add hNpos _ _).symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - f N) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
  linarith

end Erdos131
