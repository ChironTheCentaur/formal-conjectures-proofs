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

namespace Finset

variable {α : Type*} [Add α] [DecidableEq α]

def restrictedSumset (S : Finset α) : Finset α :=
  S.offDiag.image (fun p => p.1 + p.2)

end Finset

open Filter Asymptotics

namespace Erdos787

noncomputable def g (G : Type*) [Add G] [DecidableEq G] (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ A : Finset G, A.card = n →
    ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A}

/-! ### Basic properties of `restrictedSumset` and `g` -/

private lemma disjoint_restrictedSumset_iff {α : Type*} [Add α] [DecidableEq α]
    {B A : Finset α} :
    Disjoint B.restrictedSumset A ↔ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → a + b ∉ A := by
  rw [Finset.disjoint_left]
  constructor
  · intro h a ha b hb hab habA
    exact h (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩) habA
  · intro h x hx hxA
    rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hp, rfl⟩
    rcases Finset.mem_offDiag.mp hp with ⟨ha, hb, hab⟩
    exact h a ha b hb hab hxA

private lemma g_set_nonempty (G : Type*) [Add G] [DecidableEq G] (n : ℕ) :
    {m : ℕ | ∀ A : Finset G, A.card = n →
      ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A}.Nonempty := by
  refine ⟨0, fun A _ => ⟨∅, Finset.empty_subset A, Nat.zero_le _, ?_⟩⟩
  simp [Finset.restrictedSumset]

private lemma g_set_bddAbove {G : Type*} [Add G] [DecidableEq G] [Infinite G] (n : ℕ) :
    BddAbove {m : ℕ | ∀ A : Finset G, A.card = n →
      ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A} := by
  obtain ⟨A, -, hA⟩ := (Set.infinite_univ (α := G)).exists_subset_card_eq n
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨B, hBA, hmB, -⟩ := hm A hA
  exact hmB.trans ((Finset.card_le_card hBA).trans_eq hA)

private lemma le_g_of_forall {G : Type*} [Add G] [DecidableEq G] [Infinite G] {n m : ℕ}
    (h : ∀ A : Finset G, A.card = n →
      ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A) :
    m ≤ g G n :=
  le_csSup (g_set_bddAbove n) h

private lemma g_le_of_exists {G : Type*} [Add G] [DecidableEq G] {n M : ℕ}
    (A : Finset G) (hcard : A.card = n)
    (hB : ∀ B ⊆ A, Disjoint B.restrictedSumset A → B.card ≤ M) :
    g G n ≤ M := by
  apply csSup_le (g_set_nonempty G n)
  intro m hm
  obtain ⟨B, hBA, hmB, hdisj⟩ := hm A hcard
  exact hmB.trans (hB B hBA hdisj)

private lemma pullback_sumAvoiding {G H : Type*} [Add G] [DecidableEq G] [Add H] [DecidableEq H]
    {A : Finset G} {φ : G → H}
    (hinj : Set.InjOn φ (A : Set G))
    (hadd : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A → φ (a + b) = φ a + φ b)
    {B' : Finset H} (hB'sub : B' ⊆ A.image φ)
    (hB'disj : Disjoint B'.restrictedSumset (A.image φ)) :
    ∃ B ⊆ A, B.card = B'.card ∧ Disjoint B.restrictedSumset A := by
  classical
  let B : Finset G := A.filter (fun a => φ a ∈ B')
  have hBA : B ⊆ A := Finset.filter_subset _ A
  have hBim : B.image φ = B' := by
    ext y
    simp only [Finset.mem_image, B, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, haB'⟩, rfl⟩
      exact haB'
    · intro hy
      rcases Finset.mem_image.mp (hB'sub hy) with ⟨a, haA, rfl⟩
      exact ⟨a, ⟨haA, hy⟩, rfl⟩
  have hcard : B.card = B'.card := by
    rw [← hBim, Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hBA))]
  refine ⟨B, hBA, hcard, disjoint_restrictedSumset_iff.mpr ?_⟩
  intro a ha b hb hab hsA
  have haA : a ∈ A := hBA ha
  have hbA : b ∈ A := hBA hb
  have haB' : φ a ∈ B' := (Finset.mem_filter.mp ha).2
  have hbB' : φ b ∈ B' := (Finset.mem_filter.mp hb).2
  have hne : φ a ≠ φ b := fun heq => hab (hinj haA hbA heq)
  have hsum : φ a + φ b ∈ A.image φ := by
    rw [← hadd a haA b hbA hsA]
    exact Finset.mem_image_of_mem φ hsA
  exact disjoint_restrictedSumset_iff.mp hB'disj (φ a) haB' (φ b) hbB' hne hsum

/-! ### Base-`B` linear encoding of finite subsets of `ℤ^d` into `ℤ` -/

private lemma sum_pow_eq_zero_of_abs_lt :
    ∀ {d : ℕ} {B : ℤ}, 0 < B → ∀ {c : Fin d → ℤ},
      (∀ i, |c i| < B) → (∑ i : Fin d, c i * B ^ (i : ℕ) = 0) → ∀ i, c i = 0
  | 0, _, _, _, _, _ => fun i => Fin.elim0 i
  | d + 1, B, hB, c, habs, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hsum
    let S : ℤ := ∑ i : Fin d, c i.succ * B ^ (i : ℕ)
    have htail : ∑ i : Fin d, c i.succ * B ^ ((i : ℕ) + 1) = B * S := by
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']
      ring
    rw [htail] at hsum
    have hS0 : S = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |S| := Int.one_le_abs hne
      have hc0 : c 0 = -(B * S) := eq_neg_of_add_eq_zero_left hsum
      have hge : B ≤ |c 0| := by
        rw [hc0, abs_neg, abs_mul, abs_of_pos hB]
        nlinarith
      linarith [habs 0]
    have hc0 : c 0 = 0 := by
      rw [hS0, mul_zero, add_zero] at hsum
      exact hsum
    have hrest : ∀ i : Fin d, c i.succ = 0 :=
      sum_pow_eq_zero_of_abs_lt hB (fun i => habs i.succ) hS0
    intro i
    exact Fin.cases hc0 hrest i

private lemma exists_inj_addHom_fin_int {d : ℕ} (S : Finset (Fin d → ℤ)) :
    ∃ φ : (Fin d → ℤ) →+ ℤ, Set.InjOn φ (S : Set (Fin d → ℤ)) := by
  let K : ℤ := ∑ v ∈ S, ∑ i : Fin d, |v i|
  have hK_nonneg : 0 ≤ K :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => abs_nonneg (v i)
  have hbound : ∀ v ∈ S, ∀ i : Fin d, |v i| ≤ K := fun v hv i =>
    (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun j _ => abs_nonneg (w j)) hv)
  let B : ℤ := 2 * K + 1
  have hB : 0 < B := by linarith
  refine ⟨{
    toFun := fun v => ∑ i : Fin d, v i * B ^ (i : ℕ)
    map_zero' := by simp
    map_add' := fun u v => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  }, ?_⟩
  intro u hu v hv heq
  have hdiff : ∑ i : Fin d, (u i - v i) * B ^ (i : ℕ) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  have habs : ∀ i : Fin d, |u i - v i| < B := fun i => by
    have htri : |u i - v i| ≤ |u i| + |v i| := by
      simpa [sub_eq_add_neg] using abs_add_le (u i) (-v i)
    linarith [hbound u hu i, hbound v hv i]
  have hzero := sum_pow_eq_zero_of_abs_lt hB habs hdiff
  funext i
  exact sub_eq_zero.mp (hzero i)

/-! ### Theorem 1: Reduction to integers (`erdos_787.variants.integers`) -/

/--
Choi (1971) observed that the maximum guaranteed size of a sum-avoiding subset of an `n`-element
set of real numbers equals the corresponding quantity for `n`-element sets of integers.
-/
theorem erdos_787.variants.integers (n : ℕ) : g ℤ n = g ℝ n := by
  apply le_antisymm
  · apply csSup_le (g_set_nonempty ℤ n)
    intro m hm
    apply le_g_of_forall
    intro A hA
    classical
    let M : Submodule ℤ ℝ := Submodule.span ℤ (A : Set ℝ)
    have hfg : M.FG := Submodule.fg_span A.finite_toSet
    have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hfg
    have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
    let b := Module.Free.chooseBasis ℤ M
    let ι := Module.Free.ChooseBasisIndex ℤ M
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let coord : M →+ (Fin (Fintype.card ι) → ℤ) := {
      toFun := fun x i => b.repr x (e.symm i)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp
    }
    have hcoord_inj : Function.Injective coord := by
      intro x y hxy
      apply b.repr.injective
      ext j
      have := congr_fun hxy (e j)
      simpa [coord] using this
    let S : Finset (Fin (Fintype.card ι) → ℤ) :=
      A.attach.image (fun x => coord ⟨x.1, Submodule.subset_span x.2⟩)
    obtain ⟨ψ, hψ_inj⟩ := exists_inj_addHom_fin_int S
    let φ : ℝ → ℤ := fun x => if hx : x ∈ M then ψ (coord ⟨x, hx⟩) else 0
    have hφ_inj : Set.InjOn φ (A : Set ℝ) := by
      intro x hx y hy hxy
      have hxM : x ∈ M := Submodule.subset_span hx
      have hyM : y ∈ M := Submodule.subset_span hy
      simp only [φ, hxM, hyM, ↓reduceDIte] at hxy
      have hxS : coord ⟨x, hxM⟩ ∈ S :=
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach A _, rfl⟩
      have hyS : coord ⟨y, hyM⟩ ∈ S :=
        Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach A _, rfl⟩
      have hceq : coord ⟨x, hxM⟩ = coord ⟨y, hyM⟩ := hψ_inj hxS hyS hxy
      exact congrArg Subtype.val (hcoord_inj hceq)
    have hφ_add : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A → φ (x + y) = φ x + φ y := by
      intro x hx y hy hxy
      have hxM : x ∈ M := Submodule.subset_span hx
      have hyM : y ∈ M := Submodule.subset_span hy
      have hxyM : x + y ∈ M := Submodule.subset_span hxy
      simp only [φ, hxM, hyM, hxyM, ↓reduceDIte]
      have hsub : (⟨x + y, hxyM⟩ : M) = ⟨x, hxM⟩ + ⟨y, hyM⟩ := rfl
      rw [hsub, map_add, map_add]
    have hA'card : (A.image φ).card = n := by
      rw [Finset.card_image_of_injOn hφ_inj, hA]
    obtain ⟨B', hB'sub, hmB', hB'disj⟩ := hm (A.image φ) hA'card
    obtain ⟨B, hBA, hBcard, hBdisj⟩ := pullback_sumAvoiding hφ_inj hφ_add hB'sub hB'disj
    exact ⟨B, hBA, hmB'.trans_eq hBcard.symm, hBdisj⟩
  · apply csSup_le (g_set_nonempty ℝ n)
    intro m hm
    apply le_g_of_forall
    intro A hA
    have hinj : Set.InjOn (Int.cast : ℤ → ℝ) (A : Set ℤ) :=
      Int.cast_injective.injOn
    have hadd : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A →
        ((a + b : ℤ) : ℝ) = (a : ℝ) + (b : ℝ) := fun a _ b _ _ => Int.cast_add a b
    have hA'card : (A.image (Int.cast : ℤ → ℝ)).card = n := by
      rw [Finset.card_image_of_injOn hinj, hA]
    obtain ⟨B', hB'sub, hmB', hB'disj⟩ := hm (A.image (Int.cast : ℤ → ℝ)) hA'card
    obtain ⟨B, hBA, hBcard, hBdisj⟩ := pullback_sumAvoiding hinj hadd hB'sub hB'disj
    exact ⟨B, hBA, hmB'.trans_eq hBcard.symm, hBdisj⟩

/-! ### Theorem 2: Klarner's logarithmic lower bound (`erdos_787.variants.klarner`) -/

private lemma klarner_pos {S : Finset ℝ} (hpos : ∀ x ∈ S, 0 < x) :
    ∀ r : ℕ, 2 ^ r ≤ S.card →
      ∃ B ⊆ S, ∃ F ⊆ S,
        B.card = r + 1 ∧
        F.card ≤ 2 ^ (r + 1) - 1 ∧
        B ⊆ F ∧
        Disjoint B.restrictedSumset S ∧
        ∀ x ∈ S \ F, ∀ b ∈ B, x + b ∉ S
  | 0, hcard => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let b := S.max' hne
    have hbS : b ∈ S := Finset.max'_mem S hne
    refine ⟨{b}, Finset.singleton_subset_iff.mpr hbS,
      {b}, Finset.singleton_subset_iff.mpr hbS,
      by simp, by simp, Finset.Subset.refl _, ?_, ?_⟩
    · simp [Finset.restrictedSumset]
    · intro x hx y hy hsum
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hyb : y = b := Finset.mem_singleton.mp hy
      rw [hyb] at hsum
      have hle : x + b ≤ b := Finset.le_max' S (x + b) hsum
      linarith [hpos x hxS]
  | r + 1, hcard => by
    have hcard_prev : 2 ^ r ≤ S.card :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)).trans hcard
    obtain ⟨B, hBS, F, hFS, hBcard, hFcard, hBF, hBdisj, hFavoid⟩ :=
      klarner_pos hpos r hcard_prev
    have hne : (S \ F).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hSF : S ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle : S.card ≤ F.card := Finset.card_le_card hSF
      have hpow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    let b' := (S \ F).max' hne
    have hb'SF : b' ∈ S \ F := Finset.max'_mem (S \ F) hne
    have hb'S : b' ∈ S := (Finset.mem_sdiff.mp hb'SF).1
    have hb'nF : b' ∉ F := (Finset.mem_sdiff.mp hb'SF).2
    have hb'nB : b' ∉ B := fun h => hb'nF (hBF h)
    let B' := insert b' B
    let G := F.image (fun s => s - b')
    let F' := F ∪ ({b'} ∪ (S ∩ G))
    have hB'S : B' ⊆ S := Finset.insert_subset_iff.mpr ⟨hb'S, hBS⟩
    have hF'S : F' ⊆ S :=
      Finset.union_subset hFS
        (Finset.union_subset (Finset.singleton_subset_iff.mpr hb'S) Finset.inter_subset_left)
    have hB'card : B'.card = r + 2 := by
      rw [Finset.card_insert_of_notMem hb'nB, hBcard]
    have hF'card : F'.card ≤ 2 ^ (r + 2) - 1 := by
      have h1 : F'.card ≤ F.card + ({b'} ∪ (S ∩ G)).card := Finset.card_union_le _ _
      have h2 : ({b'} ∪ (S ∩ G)).card ≤ ({b'} : Finset ℝ).card + (S ∩ G).card :=
        Finset.card_union_le _ _
      have h3 : (S ∩ G).card ≤ G.card := Finset.card_le_card Finset.inter_subset_right
      have h4 : G.card ≤ F.card := Finset.card_image_le
      have h5 : ({b'} : Finset ℝ).card = 1 := Finset.card_singleton b'
      have hpow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hpow2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
      omega
    have hB'F' : B' ⊆ F' := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      · exact Finset.mem_union_left _ (hBF hxB)
    have hB'disj : Disjoint B'.restrictedSumset S := by
      rw [disjoint_restrictedSumset_iff]
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxB <;>
      rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact absurd rfl hxy
      · exact hFavoid b' hb'SF y hyB
      · rw [add_comm]
        exact hFavoid b' hb'SF x hxB
      · exact disjoint_restrictedSumset_iff.mp hBdisj x hxB y hyB hxy
    have hF'avoid : ∀ x ∈ S \ F', ∀ b ∈ B', x + b ∉ S := by
      intro x hx b hb hsum
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxnF' : x ∉ F' := (Finset.mem_sdiff.mp hx).2
      have hxnF : x ∉ F := fun h => hxnF' (Finset.mem_union_left _ h)
      have hxSF : x ∈ S \ F := Finset.mem_sdiff.mpr ⟨hxS, hxnF⟩
      rcases Finset.mem_insert.mp hb with rfl | hbB
      · have hgt : b' < x + b' := by linarith [hpos x hxS]
        have hsum_nSF : x + b' ∉ S \ F := fun h =>
          not_lt.mpr (Finset.le_max' (S \ F) (x + b') h) hgt
        have hsumF : x + b' ∈ F := by
          by_contra h
          exact hsum_nSF (Finset.mem_sdiff.mpr ⟨hsum, h⟩)
        have hxG : x ∈ G :=
          Finset.mem_image.mpr ⟨x + b', hsumF, by ring⟩
        exact hxnF' (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hxS, hxG⟩)))
      · exact hFavoid x hxSF b hbB hsum
    exact ⟨B', hB'S, F', hF'S, hB'card, hF'card, hB'F', hB'disj, hF'avoid⟩

private lemma klarner_card_bound {n : ℕ} (hn : 3 ≤ n) :
    Nat.log 2 ((n - 1) / 2) + 1 ≤ g ℝ n := by
  apply le_g_of_forall
  intro A hA
  classical
  let Apos := A.filter (fun x : ℝ => 0 < x)
  let Aneg := A.filter (fun x : ℝ => x < 0)
  let Azero := A.filter (fun x : ℝ => x = 0)
  have hcover : A ⊆ Apos ∪ (Aneg ∪ Azero) := by
    intro x hx
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hlt⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, heq⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hgt⟩)
  have hzero_card : Azero.card ≤ 1 := by
    have hsub : Azero ⊆ ({0} : Finset ℝ) := by
      intro x hx
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsum_card : n ≤ Apos.card + Aneg.card + 1 := by
    calc n = A.card := hA.symm
      _ ≤ (Apos ∪ (Aneg ∪ Azero)).card := Finset.card_le_card hcover
      _ ≤ Apos.card + (Aneg ∪ Azero).card := Finset.card_union_le _ _
      _ ≤ Apos.card + (Aneg.card + Azero.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Apos.card + Aneg.card + 1 := by omega
  set r := Nat.log 2 ((n - 1) / 2)
  have hpow : 2 ^ r ≤ (n - 1) / 2 := Nat.pow_log_le_self 2 (by omega)
  by_cases hside : (n - 1) / 2 ≤ Apos.card
  · have hpos : ∀ x ∈ Apos, 0 < x := fun x hx => (Finset.mem_filter.mp hx).2
    obtain ⟨B, hBsub, -, -, hBcard, -, -, hBdisj, -⟩ :=
      klarner_pos hpos r (hpow.trans hside)
    refine ⟨B, hBsub.trans (Finset.filter_subset _ A), le_of_eq hBcard.symm, ?_⟩
    rw [disjoint_restrictedSumset_iff]
    intro a ha b hb hab hsA
    have hs_pos : 0 < a + b := add_pos (hpos a (hBsub ha)) (hpos b (hBsub hb))
    exact disjoint_restrictedSumset_iff.mp hBdisj a ha b hb hab
      (Finset.mem_filter.mpr ⟨hsA, hs_pos⟩)
  · have hside_neg : (n - 1) / 2 ≤ Aneg.card := by omega
    let S := Aneg.image (fun x : ℝ => -x)
    have hScard : S.card = Aneg.card :=
      Finset.card_image_of_injective Aneg neg_injective
    have hpos : ∀ y ∈ S, 0 < y := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact neg_pos.mpr (Finset.mem_filter.mp hx).2
    obtain ⟨B', hB'sub, -, -, hB'card, -, -, hB'disj, -⟩ :=
      klarner_pos hpos r (hpow.trans (hside_neg.trans_eq hScard.symm))
    let B := B'.image (fun y : ℝ => -y)
    have hBAneg : B ⊆ Aneg := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp (hB'sub hy) with ⟨z, hz, rfl⟩
      simpa using hz
    have hBcard : B.card = r + 1 := by
      rw [Finset.card_image_of_injective B' neg_injective, hB'card]
    refine ⟨B, hBAneg.trans (Finset.filter_subset _ A), le_of_eq hBcard.symm, ?_⟩
    rw [disjoint_restrictedSumset_iff]
    intro a ha b hb hab hsA
    have ha_neg : a < 0 := (Finset.mem_filter.mp (hBAneg ha)).2
    have hb_neg : b < 0 := (Finset.mem_filter.mp (hBAneg hb)).2
    have hna : -a ∈ B' := by
      rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
      simpa using hy
    have hnb : -b ∈ B' := by
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      simpa using hy
    have hne : -a ≠ -b := fun h => hab (neg_injective h)
    have hsumS : -a + -b ∈ S := by
      have hab_neg : a + b ∈ Aneg := Finset.mem_filter.mpr ⟨hsA, add_neg ha_neg hb_neg⟩
      refine Finset.mem_image.mpr ⟨a + b, hab_neg, ?_⟩
      ring
    exact disjoint_restrictedSumset_iff.mp hB'disj (-a) hna (-b) hnb hne hsumS

/--
Klarner proved that every `n`-element set of real numbers contains a sum-avoiding subset of size
`Ω(log n)`.
-/
theorem erdos_787.variants.klarner :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ (g ℝ n : ℝ) := by
  refine ⟨(1 / 4 : ℝ), by norm_num, Filter.eventually_atTop.mpr ⟨5, fun n hn => ?_⟩⟩
  set r := Nat.log 2 ((n - 1) / 2)
  have hr1 : 1 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlt : (n - 1) / 2 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) ((n - 1) / 2)
  have hn_le : n ≤ 2 ^ (r + 3) := by
    have h1 : n ≤ 4 * ((n - 1) / 2) := by omega
    have h2 : 4 * 2 ^ (r + 1) = 2 ^ (r + 3) := by ring
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_real : (n : ℝ) ≤ (2 : ℝ) ^ (r + 3) := by exact_mod_cast hn_le
  have hlog : Real.log (n : ℝ) ≤ ((r + 3 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (r + 3)) :=
          Real.log_le_log hn_pos hn_le_real
      _ = ((r + 3 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (r + 3)
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hg : (r + 1 : ℝ) ≤ (g ℝ n : ℝ) := by
    exact_mod_cast klarner_card_bound (by omega)
  have hr1_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hlog_bound : Real.log (n : ℝ) ≤ 4 * ((r : ℝ) + 1) := by
    have h1 : ((r + 3 : ℕ) : ℝ) * Real.log 2 ≤ ((r + 3 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    have h2 : Real.log (n : ℝ) ≤ ((r + 3 : ℕ) : ℝ) := by linarith
    push_cast at h2
    linarith
  linarith

/-! ### Theorem 3: Ruzsa's lattice-ball upper bound (`erdos_787.variants.ruzsa`) -/

private def intBall (d r : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ))).filter
    (fun u => ∑ i : Fin d, (u i) ^ 2 ≤ (r : ℤ))

private lemma mem_intBall {d r : ℕ} {u : Fin d → ℤ} :
    u ∈ intBall d r ↔ ∑ i : Fin d, (u i) ^ 2 ≤ (r : ℤ) := by
  simp only [intBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hsum j
  have hj : (u j) ^ 2 ≤ (r : ℤ) :=
    (Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ j)).trans hsum
  have habs : |u j| ≤ (u j) ^ 2 := by
    by_cases h0 : u j = 0
    · simp [h0]
    · have h1 : (1 : ℤ) ≤ |u j| := Int.one_le_abs h0
      have hsq : |u j| * |u j| = (u j) ^ 2 := by rw [← sq, sq_abs]
      nlinarith
  have hle : |u j| ≤ (r : ℤ) := habs.trans hj
  exact abs_le.mp hle

private def liftVec {d : ℕ} (k : ℕ) (u : Fin d → ℤ) : Fin (d + 1) → ℤ :=
  Fin.cons ((2 : ℤ) ^ k) (fun i => (2 : ℤ) ^ k * u i)

private lemma liftVec_injective_pair {d : ℕ} {k₁ k₂ : ℕ} {u₁ u₂ : Fin d → ℤ}
    (h : liftVec k₁ u₁ = liftVec k₂ u₂) : k₁ = k₂ ∧ u₁ = u₂ := by
  have h0 : (2 : ℤ) ^ k₁ = (2 : ℤ) ^ k₂ := by
    have := congr_fun h 0
    simpa [liftVec] using this
  have hk : k₁ = k₂ := by
    have hnat : (2 : ℕ) ^ k₁ = (2 : ℕ) ^ k₂ := by exact_mod_cast h0
    exact Nat.pow_right_injective (by norm_num) hnat
  subst hk
  refine ⟨rfl, ?_⟩
  funext i
  have hi : (2 : ℤ) ^ k₁ * u₁ i = (2 : ℤ) ^ k₁ * u₂ i := by
    have := congr_fun h i.succ
    simpa [liftVec] using this
  have h2ne : ((2 : ℤ) ^ k₁) ≠ 0 := pow_ne_zero k₁ (by norm_num)
  exact mul_left_cancel₀ h2ne hi

private lemma liftVec_add {d : ℕ} {k : ℕ} {u v w : Fin d → ℤ}
    (h : ∀ i, u i + v i = 2 * w i) :
    liftVec k u + liftVec k v = liftVec (k + 1) w := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp only [Pi.add_apply, liftVec, Fin.cons_zero]
    ring
  · intro i
    simp only [Pi.add_apply, liftVec, Fin.cons_succ]
    rw [← mul_add, h i]
    ring

private def layer (d m k : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  (intBall d (m - k)).image (liftVec k)

private lemma layer_disjoint {d m k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (layer d m k₁) (layer d m k₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨u₁, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨u₂, _, heq⟩
  exact hk (liftVec_injective_pair heq.symm).1

private lemma layer_top_card (d m : ℕ) : (layer d m m).card = 1 := by
  have hball : intBall d 0 = {0} := by
    ext u
    rw [mem_intBall, Nat.cast_zero, Finset.mem_singleton]
    constructor
    · intro hsum
      funext i
      have hle : (u i) ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)).trans hsum
      have hge : 0 ≤ (u i) ^ 2 := sq_nonneg (u i)
      exact sq_eq_zero_iff.mp (le_antisymm hle hge)
    · rintro rfl
      simp
  simp [layer, hball]

private lemma card_layer_zero_ge {d m L : ℕ} (h : d * L ^ 2 ≤ m) :
    L ^ d ≤ (layer d m 0).card := by
  let C : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Ico (0 : ℤ) (L : ℤ))
  have hCcard : C.card = L ^ d := by
    rw [Fintype.card_piFinset]
    simp [Int.card_Ico]
  have hCsub : C ⊆ intBall d m := by
    intro u hu
    rw [mem_intBall]
    have hmem : ∀ i : Fin d, 0 ≤ u i ∧ u i < (L : ℤ) := fun i =>
      Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu i)
    have hsq : ∀ i : Fin d, (u i) ^ 2 ≤ (L : ℤ) ^ 2 := fun i => by
      have ⟨h0, hL⟩ := hmem i
      nlinarith
    calc ∑ i : Fin d, (u i) ^ 2
        ≤ ∑ _i : Fin d, (L : ℤ) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
      _ = (d : ℤ) * (L : ℤ) ^ 2 := by simp
      _ ≤ (m : ℤ) := by exact_mod_cast h
  have hinj : Function.Injective (liftVec (d := d) 0) :=
    fun _ _ h => (liftVec_injective_pair h).2
  calc L ^ d = C.card := hCcard.symm
    _ ≤ (intBall d m).card := Finset.card_le_card hCsub
    _ = (layer d m 0).card := by
        simp only [layer, Nat.sub_zero]
        exact (Finset.card_image_of_injective _ hinj).symm

private lemma card_inter_layer_le {d m k : ℕ} (hk : k < m)
    {A B : Finset (Fin (d + 1) → ℤ)}
    (hnext : layer d m (k + 1) ⊆ A)
    (hBdisj : Disjoint B.restrictedSumset A) :
    (B ∩ layer d m k).card ≤ 2 ^ d := by
  classical
  let U : Finset (Fin d → ℤ) := (intBall d (m - k)).filter (fun u => liftVec k u ∈ B)
  have hcard : (B ∩ layer d m k).card = U.card := by
    have him : U.image (liftVec k) = B ∩ layer d m k := by
      ext x
      simp only [Finset.mem_image, U, Finset.mem_filter, Finset.mem_inter, layer]
      constructor
      · rintro ⟨u, ⟨hu, huB⟩, rfl⟩
        exact ⟨huB, u, hu, rfl⟩
      · rintro ⟨hxB, u, hu, rfl⟩
        exact ⟨u, ⟨hu, hxB⟩, rfl⟩
    rw [← him, Finset.card_image_of_injective _ (fun _ _ h => (liftVec_injective_pair h).2)]
  rw [hcard]
  by_contra hgt
  push Not at hgt
  let par : (Fin d → ℤ) → (Fin d → Bool) := fun u i => decide (u i % 2 = 0)
  have hlt : (Finset.univ : Finset (Fin d → Bool)).card < U.card := by
    simpa [Fintype.card_fun, Fintype.card_bool] using hgt
  obtain ⟨u, huU, v, hvU, huv, hpar⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ => Finset.mem_univ _)
  have huBall : u ∈ intBall d (m - k) := (Finset.mem_filter.mp huU).1
  have hvBall : v ∈ intBall d (m - k) := (Finset.mem_filter.mp hvU).1
  have huB : liftVec k u ∈ B := (Finset.mem_filter.mp huU).2
  have hvB : liftVec k v ∈ B := (Finset.mem_filter.mp hvU).2
  let w : Fin d → ℤ := fun i => (u i + v i) / 2
  let t : Fin d → ℤ := fun i => (u i - v i) / 2
  have hmod : ∀ i : Fin d, u i % 2 = v i % 2 := by
    intro i
    have hi : decide (u i % 2 = 0) = decide (v i % 2 = 0) := congr_fun hpar i
    have hu2 := Int.emod_two_eq_zero_or_one (u i)
    have hv2 := Int.emod_two_eq_zero_or_one (v i)
    rcases hu2 with hu0 | hu1 <;> rcases hv2 with hv0 | hv1
    · omega
    · simp [hu0, hv1] at hi
    · simp [hu1, hv0] at hi
    · omega
  have h2w : ∀ i : Fin d, u i + v i = 2 * w i := fun i => by
    have := hmod i
    dsimp [w]
    omega
  have h2t : ∀ i : Fin d, u i - v i = 2 * t i := fun i => by
    have := hmod i
    dsimp [t]
    omega
  have hpara : ∀ i : Fin d, 2 * (w i) ^ 2 + 2 * (t i) ^ 2 = (u i) ^ 2 + (v i) ^ 2 := fun i => by
    have hw := h2w i
    have ht := h2t i
    have hsq : (2 * w i) ^ 2 + (2 * t i) ^ 2 = 2 * ((u i) ^ 2 + (v i) ^ 2) := by
      rw [← hw, ← ht]
      ring
    linarith
  have hsum_para :
      2 * (∑ i : Fin d, (w i) ^ 2) + 2 * (∑ i : Fin d, (t i) ^ 2) =
      (∑ i : Fin d, (u i) ^ 2) + (∑ i : Fin d, (v i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hpara i
  have ht_pos : (1 : ℤ) ≤ ∑ i : Fin d, (t i) ^ 2 := by
    have hex : ∃ i : Fin d, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have ht0 : t i₀ ≠ 0 := by
      have := h2t i₀
      omega
    have h1 : (1 : ℤ) ≤ (t i₀) ^ 2 := by
      have := Int.one_le_abs ht0
      nlinarith [sq_abs (t i₀)]
    exact h1.trans (Finset.single_le_sum (fun i _ => sq_nonneg (t i)) (Finset.mem_univ i₀))
  have hw_ball : w ∈ intBall d (m - (k + 1)) := by
    rw [mem_intBall]
    have hu_le : ∑ i : Fin d, (u i) ^ 2 ≤ ((m - k : ℕ) : ℤ) := mem_intBall.mp huBall
    have hv_le : ∑ i : Fin d, (v i) ^ 2 ≤ ((m - k : ℕ) : ℤ) := mem_intBall.mp hvBall
    have hsub : ((m - (k + 1) : ℕ) : ℤ) = ((m - k : ℕ) : ℤ) - 1 := by omega
    linarith
  have hsumA : liftVec k u + liftVec k v ∈ A := by
    rw [liftVec_add h2w]
    exact hnext (Finset.mem_image_of_mem _ hw_ball)
  have hne : liftVec k u ≠ liftVec k v := fun h => huv (liftVec_injective_pair h).2
  exact disjoint_restrictedSumset_iff.mp hBdisj (liftVec k u) huB (liftVec k v) hvB hne hsumA

private def topUnion (d m r : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  (Finset.Icc r m).biUnion (layer d m)

private lemma exists_prefix_subset (d m : ℕ) :
    ∀ t : ℕ, t ≤ m + 1 → ∀ n : ℕ, n ≤ (topUnion d m (m + 1 - t)).card →
      ∃ k₀ ≤ m, ∃ A : Finset (Fin (d + 1) → ℤ),
        A.card = n ∧ A ⊆ topUnion d m k₀ ∧ topUnion d m (k₀ + 1) ⊆ A
  | 0, _, n, hn => by
    have hemp : topUnion d m (m + 1) = ∅ := by
      simp [topUnion]
    simp only [Nat.sub_zero, hemp, Finset.card_empty, Nat.le_zero] at hn
    subst hn
    exact ⟨m, le_rfl, ∅, rfl, Finset.empty_subset _, by simp [topUnion]⟩
  | t + 1, ht, n, hn => by
    let r := m - t
    have hr1 : m + 1 - (t + 1) = r := by omega
    have hr2 : m + 1 - t = r + 1 := by omega
    rw [hr1] at hn
    by_cases hle : n ≤ (topUnion d m (r + 1)).card
    · rw [← hr2] at hle
      exact exists_prefix_subset d m t (by omega) n hle
    · push Not at hle
      have hdisj : Disjoint (layer d m r) (topUnion d m (r + 1)) := by
        dsimp only [topUnion]
        rw [Finset.disjoint_biUnion_right]
        intro k hk
        have hkr : r ≠ k := by
          have := (Finset.mem_Icc.mp hk).1
          omega
        exact layer_disjoint hkr
      have hunion : topUnion d m r = layer d m r ∪ topUnion d m (r + 1) := by
        have hIcc : Finset.Icc r m = insert r (Finset.Icc (r + 1) m) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        simp only [topUnion, hIcc, Finset.biUnion_insert]
      have hcard_union : (topUnion d m r).card = (layer d m r).card + (topUnion d m (r + 1)).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hrem : n - (topUnion d m (r + 1)).card ≤ (layer d m r).card := by omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrem
      have hRdisj : Disjoint R (topUnion d m (r + 1)) :=
        Disjoint.mono_left hRsub hdisj
      refine ⟨r, by omega, R ∪ topUnion d m (r + 1), ?_, ?_, Finset.subset_union_right⟩
      · rw [Finset.card_union_of_disjoint hRdisj, hRcard]
        omega
      · rw [hunion]
        exact Finset.union_subset_union_left hRsub

private lemma ruzsa_int_bound {d L n : ℕ} (hn : n ≤ L ^ d) :
    g ℤ n ≤ d * L ^ 2 * 2 ^ d + 1 := by
  let m := d * L ^ 2
  have hlayer0 : layer d m 0 ⊆ topUnion d m 0 :=
    Finset.subset_biUnion_of_mem (layer d m) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩)
  have htop_card : n ≤ (topUnion d m 0).card :=
    hn.trans ((card_layer_zero_ge (d := d) (m := m) (L := L) le_rfl).trans
      (Finset.card_le_card hlayer0))
  have htop_card' : n ≤ (topUnion d m (m + 1 - (m + 1))).card := by
    simpa using htop_card
  obtain ⟨k₀, hk₀m, A, hAcard, hAsub, hAtop⟩ :=
    exists_prefix_subset d m (m + 1) le_rfl n htop_card'
  obtain ⟨φ, hφ_inj⟩ := exists_inj_addHom_fin_int A
  have hφ_add : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A → φ (a + b) = φ a + φ b :=
    fun a _ b _ _ => map_add φ a b
  apply g_le_of_exists (A.image φ)
  · rw [Finset.card_image_of_injOn hφ_inj, hAcard]
  · intro B' hB'sub hB'disj
    obtain ⟨B, hBA, hBcard, hBdisj⟩ := pullback_sumAvoiding hφ_inj hφ_add hB'sub hB'disj
    rw [← hBcard]
    have hBcover : B ⊆ (Finset.Icc k₀ m).biUnion (fun k => B ∩ layer d m k) := by
      intro x hx
      rcases Finset.mem_biUnion.mp (hAsub (hBA hx)) with ⟨k, hk, hxl⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_inter.mpr ⟨hx, hxl⟩⟩
    have hsplit : Finset.Icc k₀ m = insert m (Finset.Ico k₀ m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hm_notMem : m ∉ Finset.Ico k₀ m := by simp
    have hsum_le :
        B.card ≤ (B ∩ layer d m m).card + ∑ k ∈ Finset.Ico k₀ m, (B ∩ layer d m k).card := by
      calc B.card
          ≤ ((Finset.Icc k₀ m).biUnion (fun k => B ∩ layer d m k)).card :=
            Finset.card_le_card hBcover
        _ ≤ ∑ k ∈ Finset.Icc k₀ m, (B ∩ layer d m k).card := Finset.card_biUnion_le
        _ = (B ∩ layer d m m).card + ∑ k ∈ Finset.Ico k₀ m, (B ∩ layer d m k).card := by
            rw [hsplit, Finset.sum_insert hm_notMem]
    have htop_le : (B ∩ layer d m m).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (layer_top_card d m)
    have hmid_le : ∑ k ∈ Finset.Ico k₀ m, (B ∩ layer d m k).card ≤ (m - k₀) * 2 ^ d := by
      calc ∑ k ∈ Finset.Ico k₀ m, (B ∩ layer d m k).card
          ≤ ∑ _k ∈ Finset.Ico k₀ m, 2 ^ d := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < m := (Finset.mem_Ico.mp hk).2
            have hk_ge : k₀ ≤ k := (Finset.mem_Ico.mp hk).1
            have hnext : layer d m (k + 1) ⊆ A :=
              (Finset.subset_biUnion_of_mem (layer d m)
                (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hAtop
            exact card_inter_layer_le hk_lt hnext hBdisj
        _ = (m - k₀) * 2 ^ d := by simp [Nat.card_Ico]
    have hmk : (m - k₀) * 2 ^ d ≤ m * 2 ^ d := Nat.mul_le_mul_right _ (Nat.sub_le m k₀)
    have hfin : B.card ≤ m * 2 ^ d + 1 := by omega
    exact hfin

/--
Ruzsa (2005) proved that `g(n) ≤ exp(C √(log n))` for some constant `C > 0` and all sufficiently
large `n`.
-/
theorem erdos_787.variants.ruzsa :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (g ℝ n : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log n)) := by
  refine ⟨14, by norm_num, Filter.eventually_atTop.mpr ⟨max 3 (Nat.ceil (Real.exp 1)), fun n hn => ?_⟩⟩
  rw [← erdos_787.variants.integers n]
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hne : Real.exp 1 ≤ (n : ℝ) :=
    (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))]
    exact hne
  set s : ℝ := Real.sqrt (Real.log (n : ℝ))
  have hs1 : (1 : ℝ) ≤ s := by
    simpa [s] using Real.sqrt_le_sqrt hlog1
  have hs_sq : s * s = Real.log (n : ℝ) := Real.mul_self_sqrt (by linarith)
  let d : ℕ := Nat.ceil s
  let L : ℕ := Nat.ceil (Real.exp s)
  have hd_ge : s ≤ (d : ℝ) := Nat.le_ceil s
  have hd_le : (d : ℝ) ≤ 2 * s := by
    have : (d : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hL_ge : Real.exp s ≤ (L : ℝ) := Nat.le_ceil (Real.exp s)
  have hL_le : (L : ℝ) ≤ 2 * Real.exp s := by
    have h1 : (L : ℝ) < Real.exp s + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg s)
    have h2 : (1 : ℝ) ≤ Real.exp s := Real.one_le_exp (by linarith)
    linarith
  have hn_le_Ld : n ≤ L ^ d := by
    have hreal : (n : ℝ) ≤ (L : ℝ) ^ d := by
      calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) :=
            (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
        _ = Real.exp (s * s) := by rw [hs_sq]
        _ ≤ Real.exp ((d : ℝ) * s) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd_ge (by linarith))
        _ = (Real.exp s) ^ d := Real.exp_nat_mul s d
        _ ≤ (L : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_nonneg s) hL_ge d
    exact_mod_cast hreal
  have hg_le : (g ℤ n : ℝ) ≤ (d : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ d + 1 := by
    exact_mod_cast ruzsa_int_bound hn_le_Ld
  have hd_exp : (d : ℝ) ≤ 2 * Real.exp s := by
    have : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    linarith
  have hL2_exp : (L : ℝ) ^ 2 ≤ 4 * Real.exp (2 * s) := by
    have hsq : (L : ℝ) ^ 2 ≤ (2 * Real.exp s) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
    have heq : (2 * Real.exp s) ^ 2 = 4 * Real.exp (2 * s) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num
    linarith
  have h2d_exp : (2 : ℝ) ^ d ≤ Real.exp (2 * s) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ d ≤ (Real.exp 1) ^ d := pow_le_pow_left₀ (by norm_num) h2e d
      _ = Real.exp ((d : ℝ) * 1) := (Real.exp_nat_mul 1 d).symm
      _ ≤ Real.exp (2 * s) := Real.exp_le_exp.mpr (by linarith)
  have hprod :
      (d : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ d ≤
      (2 * Real.exp s) * (4 * Real.exp (2 * s)) * Real.exp (2 * s) := by
    have h1 : (d : ℝ) * (L : ℝ) ^ 2 ≤ (2 * Real.exp s) * (4 * Real.exp (2 * s)) :=
      mul_le_mul hd_exp hL2_exp (sq_nonneg _) (by positivity)
    exact mul_le_mul h1 h2d_exp (by positivity) (by positivity)
  have h5s :
      (2 * Real.exp s) * (4 * Real.exp (2 * s)) * Real.exp (2 * s) = 8 * Real.exp (5 * s) := by
    have : Real.exp s * Real.exp (2 * s) * Real.exp (2 * s) = Real.exp (5 * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linarith
  have h1_le : (1 : ℝ) ≤ Real.exp (5 * s) := Real.one_le_exp (by linarith)
  have h9_le : (9 : ℝ) ≤ Real.exp (9 * s) := by
    have := Real.add_one_le_exp (9 * s)
    linarith
  calc (g ℤ n : ℝ)
      ≤ (d : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ d + 1 := hg_le
    _ ≤ 8 * Real.exp (5 * s) + 1 := by linarith
    _ ≤ 9 * Real.exp (5 * s) := by linarith
    _ ≤ Real.exp (9 * s) * Real.exp (5 * s) :=
        mul_le_mul_of_nonneg_right h9_le (Real.exp_nonneg _)
    _ = Real.exp (14 * s) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ### Theorem 4: Choi's `n^(2/5 + ε)` upper bound (`erdos_787.variants.choi`) -/

/--
Choi (1971) proved that for every `ε > 0` and all sufficiently large `n`, `g(n) ≤ n^(2/5 + ε)`.
This follows immediately from Ruzsa's subpolynomial upper bound `erdos_787.variants.ruzsa`.
-/
theorem erdos_787.variants.choi :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (g ℝ n : ℝ) ≤ (n : ℝ) ^ (2 / 5 + ε) := by
  intro ε hε
  obtain ⟨C, hC, hruzsa⟩ := erdos_787.variants.ruzsa
  have hα : (0 : ℝ) < 2 / 5 + ε := by linarith
  let N : ℕ := max 2 (Nat.ceil (Real.exp ((C / (2 / 5 + ε)) ^ 2)))
  filter_upwards [hruzsa, Filter.eventually_ge_atTop N] with n hgn hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : Real.exp ((C / (2 / 5 + ε)) ^ 2) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hlog_ge : (C / (2 / 5 + ε)) ^ 2 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    exact hexp_le
  have hsqrt_ge : C / (2 / 5 + ε) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [← Real.sqrt_sq (div_nonneg hC.le hα.le)]
    exact Real.sqrt_le_sqrt hlog_ge
  have hC_le : C ≤ (2 / 5 + ε) * Real.sqrt (Real.log (n : ℝ)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hα).mp hsqrt_ge
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := (sq_nonneg _).trans hlog_ge
  have hexp_ineq : C * Real.sqrt (Real.log (n : ℝ)) ≤ (2 / 5 + ε) * Real.log (n : ℝ) := by
    calc C * Real.sqrt (Real.log (n : ℝ))
        ≤ ((2 / 5 + ε) * Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)
      _ = (2 / 5 + ε) * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by ring
      _ = (2 / 5 + ε) * Real.log (n : ℝ) := by rw [Real.mul_self_sqrt hlog_nn]
  calc (g ℝ n : ℝ)
      ≤ Real.exp (C * Real.sqrt (Real.log (n : ℝ))) := hgn
    _ ≤ Real.exp ((2 / 5 + ε) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_ineq
    _ = Real.exp (Real.log (n : ℝ) * (2 / 5 + ε)) := by rw [mul_comm]
    _ = (n : ℝ) ^ (2 / 5 + ε) := (Real.rpow_def_of_pos hn_pos (2 / 5 + ε)).symm

end Erdos787
