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
public import FormalConjecturesProofs.Erdos1022FC

@[expose] public section

namespace Erdos1022

/--
For any `t ≥ 2`, there exists a finite `t`-uniform hypergraph without Property B in which every
nonempty vertex subset `X` induces strictly fewer than `2 * X.card` edges.
-/
private lemma exists_non_propertyB_sparse_of_two_le {t : ℕ} (ht : 2 ≤ t) :
    ∃ F : Finset (Finset ℕ),
      (∀ A ∈ F, t ≤ A.card) ∧
      (∀ X : Finset ℕ, X.Nonempty → (F.hypergraphInduce X).card < 2 * X.card) ∧
      ¬ F.HasPropertyB := by
  classical
  set m : ℕ := t - 1
  have hm_pos : 1 ≤ m := by omega
  have hm_add : m + 1 = t := by omega
  set N : ℕ := m * t
  set U : Finset ℕ := Finset.range N
  -- `m` pairwise disjoint `t`-element base edges inside `U`.
  let e : Fin m → Finset ℕ := fun i => (Finset.range t).image (fun j => i.val * t + j)
  have he_card : ∀ i : Fin m, (e i).card = t := by
    intro i
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have he_sub : ∀ i : Fin m, e i ⊆ U := by
    intro i x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    have hmul : (i.val + 1) * t ≤ m * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have he_disj : ∀ i₁ i₂ : Fin m, ∀ x, x ∈ e i₁ → x ∈ e i₂ → i₁ = i₂ := by
    intro i₁ i₂ x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, hj₂, hEq⟩
    rw [Finset.mem_range] at hj₁ hj₂
    apply Fin.ext
    rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · have hmul : (i₁.val + 1) * t ≤ i₂.val * t := Nat.mul_le_mul_right t hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · exact heq
    · have hmul : (i₂.val + 1) * t ≤ i₁.val * t := Nat.mul_le_mul_right t hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have he_base_mem : ∀ i : Fin m, i.val * t ∈ e i := by
    intro i
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by omega⟩
  -- Pairs `(A, B)` of `m`-element subsets of `U`, each assigned a private vertex `≥ N`.
  let P : Finset (Finset ℕ × Finset ℕ) := U.powersetCard m ×ˢ U.powersetCard m
  let φ : Fin P.card ≃ P := P.equivFin.symm
  let Aof : Fin P.card → Finset ℕ := fun idx => (φ idx).1.1
  let Bof : Fin P.card → Finset ℕ := fun idx => (φ idx).1.2
  let vof : Fin P.card → ℕ := fun idx => N + idx.val
  let f₁ : Fin P.card → Finset ℕ := fun idx => insert (vof idx) (Aof idx)
  let f₂ : Fin P.card → Finset ℕ := fun idx => insert (vof idx) (Bof idx)
  have hAof : ∀ idx : Fin P.card, Aof idx ⊆ U ∧ (Aof idx).card = m := by
    intro idx
    have hmem : (φ idx).1 ∈ P := (φ idx).2
    exact Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).1
  have hBof : ∀ idx : Fin P.card, Bof idx ⊆ U ∧ (Bof idx).card = m := by
    intro idx
    have hmem : (φ idx).1 ∈ P := (φ idx).2
    exact Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2
  have hv_not_U : ∀ idx : Fin P.card, vof idx ∉ U := by
    intro idx hv
    rw [Finset.mem_range] at hv
    dsimp only [vof] at hv
    omega
  have hf₁_card : ∀ idx : Fin P.card, (f₁ idx).card = t := by
    intro idx
    have hvA : vof idx ∉ Aof idx := fun h => hv_not_U idx ((hAof idx).1 h)
    rw [show f₁ idx = insert (vof idx) (Aof idx) from rfl,
      Finset.card_insert_of_notMem hvA, (hAof idx).2, hm_add]
  have hf₂_card : ∀ idx : Fin P.card, (f₂ idx).card = t := by
    intro idx
    have hvB : vof idx ∉ Bof idx := fun h => hv_not_U idx ((hBof idx).1 h)
    rw [show f₂ idx = insert (vof idx) (Bof idx) from rfl,
      Finset.card_insert_of_notMem hvB, (hBof idx).2, hm_add]
  -- Assemble the hypergraph `F = E₀ ∪ E₁ ∪ E₂`.
  let E₀ : Finset (Finset ℕ) := Finset.univ.image e
  let E₁ : Finset (Finset ℕ) := Finset.univ.image f₁
  let E₂ : Finset (Finset ℕ) := Finset.univ.image f₂
  let F : Finset (Finset ℕ) := E₀ ∪ E₁ ∪ E₂
  refine ⟨F, ?_, ?_, ?_⟩
  · -- Every edge has cardinality `≥ t` (in fact `= t`).
    intro S hS
    simp only [F, E₀, E₁, E₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hS
    rcases hS with (⟨i, rfl⟩ | ⟨idx, rfl⟩) | ⟨idx, rfl⟩
    · rw [he_card i]
    · rw [hf₁_card idx]
    · rw [hf₂_card idx]
  · -- Sparsity: every nonempty `X` induces strictly fewer than `2 * X.card` edges.
    intro X hX
    let X_U : Finset ℕ := X.filter (· < N)
    let X_P : Finset ℕ := X.filter (fun x => ¬ x < N)
    have hsplit : X_U.card + X_P.card = X.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [X_U, X_P, Finset.mem_union, Finset.mem_filter]
        tauto
      · rw [Finset.disjoint_left]
        intro x hxU hxP
        exact (Finset.mem_filter.mp hxP).2 (Finset.mem_filter.mp hxU).2
    by_cases hXU : X_U.Nonempty
    · have hXU_pos : 1 ≤ X_U.card := hXU.card_pos
      have hsub_union :
          F.hypergraphInduce X ⊆
            E₀.hypergraphInduce X ∪ E₁.hypergraphInduce X ∪ E₂.hypergraphInduce X := by
        intro S hS
        simp only [Finset.hypergraphInduce, F, Finset.mem_filter, Finset.mem_union] at hS ⊢
        rcases hS with ⟨(h0 | h1) | h2, hSX⟩
        · exact Or.inl (Or.inl ⟨h0, hSX⟩)
        · exact Or.inl (Or.inr ⟨h1, hSX⟩)
        · exact Or.inr ⟨h2, hSX⟩
      have hcard_union :
          (F.hypergraphInduce X).card ≤
            (E₀.hypergraphInduce X).card + (E₁.hypergraphInduce X).card +
              (E₂.hypergraphInduce X).card := by
        calc
          (F.hypergraphInduce X).card
              ≤ (E₀.hypergraphInduce X ∪ E₁.hypergraphInduce X ∪ E₂.hypergraphInduce X).card :=
                Finset.card_le_card hsub_union
          _ ≤ (E₀.hypergraphInduce X ∪ E₁.hypergraphInduce X).card +
                (E₂.hypergraphInduce X).card := Finset.card_union_le _ _
          _ ≤ (E₀.hypergraphInduce X).card + (E₁.hypergraphInduce X).card +
                (E₂.hypergraphInduce X).card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
      have hE0 : (E₀.hypergraphInduce X).card ≤ X_U.card := by
        let I₀ : Finset (Fin m) := Finset.univ.filter (fun i => e i ⊆ X)
        have hsub0 : E₀.hypergraphInduce X ⊆ I₀.image e := by
          intro S hS
          simp only [Finset.hypergraphInduce, E₀, Finset.mem_filter, Finset.mem_image,
            Finset.mem_univ, true_and] at hS
          rcases hS with ⟨⟨i, rfl⟩, hsub⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩, rfl⟩
        calc
          (E₀.hypergraphInduce X).card ≤ (I₀.image e).card := Finset.card_le_card hsub0
          _ ≤ I₀.card := Finset.card_image_le
          _ ≤ X_U.card := by
            refine Finset.card_le_card_of_injOn (fun i : Fin m => i.val * t) ?_ ?_
            · intro i hi
              simp only [Finset.mem_coe, I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp only [Finset.mem_coe, X_U, Finset.mem_filter]
              refine ⟨hi (he_base_mem i), ?_⟩
              exact Finset.mem_range.mp (he_sub i (he_base_mem i))
            · intro i _ j _ hij
              exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hij)
      have hE1 : (E₁.hypergraphInduce X).card ≤ X_P.card := by
        let I₁ : Finset (Fin P.card) := Finset.univ.filter (fun idx => f₁ idx ⊆ X)
        have hsub1 : E₁.hypergraphInduce X ⊆ I₁.image f₁ := by
          intro S hS
          simp only [Finset.hypergraphInduce, E₁, Finset.mem_filter, Finset.mem_image,
            Finset.mem_univ, true_and] at hS
          rcases hS with ⟨⟨idx, rfl⟩, hsub⟩
          exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hsub⟩, rfl⟩
        calc
          (E₁.hypergraphInduce X).card ≤ (I₁.image f₁).card := Finset.card_le_card hsub1
          _ ≤ I₁.card := Finset.card_image_le
          _ ≤ X_P.card := by
            refine Finset.card_le_card_of_injOn vof ?_ ?_
            · intro idx hidx
              simp only [Finset.mem_coe, I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              simp only [Finset.mem_coe, X_P, Finset.mem_filter]
              exact ⟨hidx (Finset.mem_insert_self (vof idx) (Aof idx)), by dsimp only [vof]; omega⟩
            · intro i _ j _ hij
              dsimp only [vof] at hij
              exact Fin.ext (by omega)
      have hE2 : (E₂.hypergraphInduce X).card ≤ X_P.card := by
        let I₂ : Finset (Fin P.card) := Finset.univ.filter (fun idx => f₂ idx ⊆ X)
        have hsub2 : E₂.hypergraphInduce X ⊆ I₂.image f₂ := by
          intro S hS
          simp only [Finset.hypergraphInduce, E₂, Finset.mem_filter, Finset.mem_image,
            Finset.mem_univ, true_and] at hS
          rcases hS with ⟨⟨idx, rfl⟩, hsub⟩
          exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hsub⟩, rfl⟩
        calc
          (E₂.hypergraphInduce X).card ≤ (I₂.image f₂).card := Finset.card_le_card hsub2
          _ ≤ I₂.card := Finset.card_image_le
          _ ≤ X_P.card := by
            refine Finset.card_le_card_of_injOn vof ?_ ?_
            · intro idx hidx
              simp only [Finset.mem_coe, I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              simp only [Finset.mem_coe, X_P, Finset.mem_filter]
              exact ⟨hidx (Finset.mem_insert_self (vof idx) (Bof idx)), by dsimp only [vof]; omega⟩
            · intro i _ j _ hij
              dsimp only [vof] at hij
              exact Fin.ext (by omega)
      omega
    · have hX_ge : ∀ x ∈ X, ¬ x < N := by
        intro x hx hlt
        exact hXU ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩
      have hempty : F.hypergraphInduce X = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        simp only [Finset.hypergraphInduce, F, E₀, E₁, E₂, Finset.mem_filter, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and] at hS
        rcases hS with ⟨(⟨i, rfl⟩ | ⟨idx, rfl⟩) | ⟨idx, rfl⟩, hSX⟩
        · exact hX_ge (i.val * t) (hSX (he_base_mem i))
            (Finset.mem_range.mp (he_sub i (he_base_mem i)))
        · have hne : (Aof idx).Nonempty := Finset.card_pos.mp (by rw [(hAof idx).2]; omega)
          rcases hne with ⟨a, ha⟩
          exact hX_ge a (hSX (Finset.mem_insert_of_mem ha))
            (Finset.mem_range.mp ((hAof idx).1 ha))
        · have hne : (Bof idx).Nonempty := Finset.card_pos.mp (by rw [(hBof idx).2]; omega)
          rcases hne with ⟨b, hb⟩
          exact hX_ge b (hSX (Finset.mem_insert_of_mem hb))
            (Finset.mem_range.mp ((hBof idx).1 hb))
      rw [hempty, Finset.card_empty]
      have hXpos : 1 ≤ X.card := hX.card_pos
      omega
  · -- `F` does not have Property B.
    rintro ⟨col, hcol⟩
    have htwo : ∀ S ∈ F, (∃ x ∈ S, col x = 0) ∧ (∃ y ∈ S, col y = 1) := by
      intro S hS
      obtain ⟨x, hx, y, hy, hxy⟩ := hcol S hS
      have hxv : (col x).val < 2 := (col x).isLt
      have hyv : (col y).val < 2 := (col y).isLt
      have hne : (col x).val ≠ (col y).val := fun h => hxy (Fin.ext h)
      by_cases hx0 : (col x).val = 0
      · exact ⟨⟨x, hx, Fin.ext hx0⟩, ⟨y, hy, Fin.ext (by omega)⟩⟩
      · exact ⟨⟨y, hy, Fin.ext (by omega)⟩, ⟨x, hx, Fin.ext (by omega)⟩⟩
    have hx_ex : ∀ i : Fin m, ∃ x ∈ e i, col x = 0 := fun i =>
      (htwo (e i) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))).1
    have hy_ex : ∀ i : Fin m, ∃ y ∈ e i, col y = 1 := fun i =>
      (htwo (e i) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))).2
    choose x hx_mem hx_col using hx_ex
    choose y hy_mem hy_col using hy_ex
    have hx_inj : Function.Injective x := fun i₁ i₂ h =>
      he_disj i₁ i₂ (x i₁) (hx_mem i₁) (h ▸ hx_mem i₂)
    have hy_inj : Function.Injective y := fun i₁ i₂ h =>
      he_disj i₁ i₂ (y i₁) (hy_mem i₁) (h ▸ hy_mem i₂)
    let A : Finset ℕ := Finset.univ.image x
    let B : Finset ℕ := Finset.univ.image y
    have hA_mem : A ∈ U.powersetCard m := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        exact he_sub i (hx_mem i)
      · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
    have hB_mem : B ∈ U.powersetCard m := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
        exact he_sub i (hy_mem i)
      · rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
    have hAB_mem : (A, B) ∈ P := Finset.mem_product.mpr ⟨hA_mem, hB_mem⟩
    let idx : Fin P.card := P.equivFin ⟨(A, B), hAB_mem⟩
    have hφ_idx : φ idx = ⟨(A, B), hAB_mem⟩ := Equiv.symm_apply_apply P.equivFin ⟨(A, B), hAB_mem⟩
    have hA_eq : Aof idx = A := congrArg (fun p : P => p.1.1) hφ_idx
    have hB_eq : Bof idx = B := congrArg (fun p : P => p.1.2) hφ_idx
    have hv_lt : (col (vof idx)).val < 2 := (col (vof idx)).isLt
    by_cases hv0 : (col (vof idx)).val = 0
    · have hf1_mem : f₁ idx ∈ F :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩))
      obtain ⟨u, hu, w, hw, huw⟩ := hcol (f₁ idx) hf1_mem
      have hcol_all : ∀ z ∈ f₁ idx, col z = 0 := by
        intro z hz
        simp only [f₁, hA_eq, Finset.mem_insert] at hz
        rcases hz with rfl | hzA
        · exact Fin.ext hv0
        · rcases Finset.mem_image.mp hzA with ⟨i, _, rfl⟩
          exact hx_col i
      exact huw (by rw [hcol_all u hu, hcol_all w hw])
    · have hv1 : (col (vof idx)).val = 1 := by omega
      have hf2_mem : f₂ idx ∈ F :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)
      obtain ⟨u, hu, w, hw, huw⟩ := hcol (f₂ idx) hf2_mem
      have hcol_all : ∀ z ∈ f₂ idx, col z = 1 := by
        intro z hz
        simp only [f₂, hB_eq, Finset.mem_insert] at hz
        rcases hz with rfl | hzB
        · exact Fin.ext hv1
        · rcases Finset.mem_image.mp hzB with ⟨i, _, rfl⟩
          exact hy_col i
      exact huw (by rw [hcol_all u hu, hcol_all w hw])

/--
For every `t : ℕ`, there exists a finite hypergraph whose edges all have cardinality at least `t`,
that lacks Property B, and in which every nonempty subset `X` induces strictly fewer than
`2 * X.card` edges.
-/
private lemma exists_non_propertyB_sparse (t : ℕ) :
    ∃ F : Finset (Finset ℕ),
      (∀ A ∈ F, t ≤ A.card) ∧
      (∀ X : Finset ℕ, X.Nonempty → (F.hypergraphInduce X).card < 2 * X.card) ∧
      ¬ F.HasPropertyB := by
  match t with
  | 0 =>
    refine ⟨{∅}, fun _ _ => Nat.zero_le _, ?_, ?_⟩
    · intro X hX
      have hle : (({∅} : Finset (Finset ℕ)).hypergraphInduce X).card ≤ 1 := by
        calc
          (({∅} : Finset (Finset ℕ)).hypergraphInduce X).card
              ≤ ({∅} : Finset (Finset ℕ)).card :=
                Finset.card_le_card (fun A hA => by
                  simp only [Finset.hypergraphInduce, Finset.mem_filter] at hA
                  exact hA.1)
          _ = 1 := Finset.card_singleton _
      have hXpos : 1 ≤ X.card := hX.card_pos
      omega
    · rintro ⟨_, hf⟩
      obtain ⟨x, hx, _⟩ := hf ∅ (Finset.mem_singleton_self ∅)
      exact (Finset.notMem_empty x hx).elim
  | 1 =>
    refine ⟨{{0}}, ?_, ?_, ?_⟩
    · intro A hA
      rw [Finset.mem_singleton.mp hA, Finset.card_singleton]
    · intro X hX
      have hle : (({{0}} : Finset (Finset ℕ)).hypergraphInduce X).card ≤ 1 := by
        calc
          (({{0}} : Finset (Finset ℕ)).hypergraphInduce X).card
              ≤ ({{0}} : Finset (Finset ℕ)).card :=
                Finset.card_le_card (fun A hA => by
                  simp only [Finset.hypergraphInduce, Finset.mem_filter] at hA
                  exact hA.1)
          _ = 1 := Finset.card_singleton _
      have hXpos : 1 ≤ X.card := hX.card_pos
      omega
    · rintro ⟨f, hf⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hf {0} (Finset.mem_singleton_self {0})
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
      exact hxy rfl
  | t + 2 =>
    exact exists_non_propertyB_sparse_of_two_le (by omega)

/--
This is false, and $c_t<2$ for all $t$: a counterexample is provided by Wood [Wo13b], who
constructs, for any $r\geq 2$, a triangle-free $2$-degenerate $r$-uniform hypergraph with
chromatic number $3$. A similar counterexample was found independently by KoishiChan in the
comments.
-/
theorem erdos_1022.variants.lt_two :
    ∀ (t : ℕ) (c : ℝ), SparseImpliesPropertyB t c → c < 2 := by
  intro t c hc
  by_contra hge
  have hle : (2 : ℝ) ≤ c := not_lt.mp hge
  obtain ⟨F, hcard, hsparse, hnotB⟩ := exists_non_propertyB_sparse t
  apply hnotB
  apply hc F hcard
  intro X hX
  have hlt : ((F.hypergraphInduce X).card : ℝ) < (2 : ℝ) * (X.card : ℝ) := by
    exact_mod_cast hsparse X hX
  have hXnn : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg X.card
  nlinarith

end Erdos1022
