/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Pairwise
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Rota's Basis Conjecture for Rank at Most 3

Proves `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three` (Chan 1995):
for any matroid $M$ of rank $n \le 3$ and any $n$ pairwise disjoint bases $B_1, \dots, B_n$,
there exist $n$ pairwise disjoint bases $C_1, \dots, C_n$ with $|C_i \cap B_j| = 1$ for all $i, j$.
-/

@[expose] public section

namespace RotaBasisConjecture

open Function

section Helpers

private lemma indep_singleton_of_mem_isBase {α : Type*} {M : Matroid α} {B : Set α}
    (hB : M.IsBase B) {x : α} (hx : x ∈ B) : M.Indep {x} :=
  hB.indep.subset (Set.singleton_subset_iff.mpr hx)

private lemma mem_ground_of_mem_isBase {α : Type*} {M : Matroid α} {B : Set α}
    (hB : M.IsBase B) {x : α} (hx : x ∈ B) : x ∈ M.E :=
  hB.subset_ground hx

private lemma indep_pair_of_mem_isBase {α : Type*} {M : Matroid α} {B : Set α}
    (hB : M.IsBase B) {x y : α} (hx : x ∈ B) (hy : y ∈ B) : M.Indep {x, y} :=
  hB.indep.subset (Set.pair_subset hx hy)

private lemma indep_pair_iff_notMem_closure {α : Type*} {M : Matroid α} {x y : α}
    (hx : M.Indep {x}) (hy : y ∈ M.E) (hne : x ≠ y) :
    M.Indep {x, y} ↔ y ∉ M.closure {x} := by
  rw [Set.pair_comm, hx.insert_indep_iff_of_notMem (by simp [hne.symm])]
  simp [hy]

private lemma closure_singleton_eq_of_mem {α : Type*} {M : Matroid α} {x y : α}
    (hx : M.Indep {x}) (hy : M.Indep {y}) (hmem : y ∈ M.closure {x}) :
    M.closure {y} = M.closure {x} := by
  have hsub : {y} ⊆ M.closure {x} := Set.singleton_subset_iff.mpr hmem
  have hrk : M.IsRkFinite {y} := M.isRkFinite_of_finite (Set.finite_singleton y)
  have hge : M.eRk (M.closure {x}) ≤ M.eRk {y} := by
    rw [M.eRk_closure_eq, hx.eRk_eq_encard, hy.eRk_eq_encard, Set.encard_singleton,
      Set.encard_singleton]
  have heq := hrk.closure_eq_closure_of_subset_of_eRk_ge_eRk hsub hge
  simpa using heq

private lemma closure_pair_eq_of_subset {α : Type*} {M : Matroid α} {x y u v : α}
    (hxy : M.Indep {x, y}) (hxy_ne : x ≠ y)
    (huv : M.Indep {u, v}) (huv_ne : u ≠ v)
    (hu : u ∈ M.closure {x, y}) (hv : v ∈ M.closure {x, y}) :
    M.closure {u, v} = M.closure {x, y} := by
  have hsub : {u, v} ⊆ M.closure {x, y} := Set.pair_subset hu hv
  have hrk : M.IsRkFinite {u, v} := M.isRkFinite_of_finite (Set.toFinite _)
  have hge : M.eRk (M.closure {x, y}) ≤ M.eRk {u, v} := by
    rw [M.eRk_closure_eq, hxy.eRk_eq_encard, huv.eRk_eq_encard,
      Set.encard_pair hxy_ne, Set.encard_pair huv_ne]
  simpa using hrk.closure_eq_closure_of_subset_of_eRk_ge_eRk hsub hge

private lemma closure_pair_congr_left {α : Type*} {M : Matroid α} {x x' y : α}
    (h : M.closure {x} = M.closure {x'}) :
    M.closure {x, y} = M.closure {x', y} := by
  have h1 : ({x, y} : Set α) = {x} ∪ {y} := rfl
  have h2 : ({x', y} : Set α) = {x'} ∪ {y} := rfl
  rw [h1, h2]
  exact M.closure_union_congr_left h

private lemma closure_pair_congr_right {α : Type*} {M : Matroid α} {x y y' : α}
    (h : M.closure {y} = M.closure {y'}) :
    M.closure {x, y} = M.closure {x, y'} := by
  rw [Set.pair_comm x y, Set.pair_comm x y']
  exact closure_pair_congr_left h

private lemma mem_closure_singleton_of_mem_inter {α : Type*} {M : Matroid α}
    {x₁ y₁ x₂ y₂ p q : α}
    (h1 : M.Indep {x₁, y₁}) (hne1 : x₁ ≠ y₁)
    (h2 : M.Indep {x₂, y₂}) (hne2 : x₂ ≠ y₂)
    (hLne : M.closure {x₁, y₁} ≠ M.closure {x₂, y₂})
    (hp : M.Indep {p}) (hq : q ∈ M.E)
    (hp1 : p ∈ M.closure {x₁, y₁}) (hp2 : p ∈ M.closure {x₂, y₂})
    (hq1 : q ∈ M.closure {x₁, y₁}) (hq2 : q ∈ M.closure {x₂, y₂}) :
    q ∈ M.closure {p} := by
  by_contra hqnot
  have hpq_ne : p ≠ q := by
    rintro rfl
    exact hqnot (M.mem_closure_self p (hp.subset_ground rfl))
  have hpq : M.Indep {p, q} := (indep_pair_iff_notMem_closure hp hq hpq_ne).mpr hqnot
  have heq1 := closure_pair_eq_of_subset h1 hne1 hpq hpq_ne hp1 hq1
  have heq2 := closure_pair_eq_of_subset h2 hne2 hpq hpq_ne hp2 hq2
  exact hLne (heq1.symm.trans heq2)

private lemma not_subset_closure_pair {α : Type*} {M : Matroid α} {B : Set α} {x y : α}
    (hr : M.eRank = 3) (hB : M.IsBase B) (hxy : M.Indep {x, y}) (hne : x ≠ y) :
    ¬ (B ⊆ M.closure {x, y}) := by
  intro hsub
  have hle : M.eRk B ≤ M.eRk (M.closure {x, y}) := M.eRk_mono hsub
  rw [hB.eRk_eq_eRank, hr, M.eRk_closure_eq, hxy.eRk_eq_encard, Set.encard_pair hne] at hle
  exact absurd hle (by decide)

private lemma isBase_triple_of_notMem_closure {α : Type*} {M : Matroid α} {x y z : α}
    (hr : M.eRank = 3) (hxy : M.Indep {x, y}) (hne : x ≠ y)
    (hzE : z ∈ M.E) (hz : z ∉ M.closure {x, y}) :
    M.IsBase {x, y, z} := by
  have hzx : z ≠ x := fun h => hz (by rw [h]; exact M.mem_closure_of_mem (by simp) hxy.subset_ground)
  have hzy : z ≠ y := fun h => hz (by rw [h]; exact M.mem_closure_of_mem (by simp) hxy.subset_ground)
  have hznot : z ∉ ({x, y} : Set α) := by simp [hzx, hzy]
  have hind : M.Indep (insert z {x, y}) :=
    (hxy.insert_indep_iff_of_notMem hznot).mpr ⟨hzE, hz⟩
  have hset : insert z ({x, y} : Set α) = {x, y, z} := by
    ext w; simp [or_comm, or_left_comm]
  rw [hset] at hind
  apply hind.isBase_of_eRk_ge (Set.toFinite _)
  rw [hr, hind.eRk_eq_encard, ← hset, Set.encard_insert_of_notMem hznot, Set.encard_pair hne]
  rfl

private lemma isBase_pair_of_notMem_closure {α : Type*} {M : Matroid α} {x y : α}
    (hr : M.eRank = 2) (hx : M.Indep {x}) (hyE : y ∈ M.E) (hne : x ≠ y)
    (hy : y ∉ M.closure {x}) :
    M.IsBase {x, y} := by
  have hind : M.Indep {x, y} := (indep_pair_iff_notMem_closure hx hyE hne).mpr hy
  apply hind.isBase_of_eRk_ge (Set.toFinite _)
  rw [hr, hind.eRk_eq_encard, Set.encard_pair hne]

private lemma exists_triple_of_encard_three {α : Type*} {S : Set α} (hS : S.encard = 3) :
    ∃ f : Fin 3 → α, Function.Injective f ∧ S = {f 0, f 1, f 2} := by
  have hne0 : S.Nonempty := by
    rw [← Set.encard_pos, hS]; decide
  obtain ⟨a, ha⟩ := hne0
  have h1 : (S \ {a}).encard = 2 := by
    have hfin : S.Finite := Set.finite_of_encard_eq_coe hS
    have hadd := Set.encard_sdiff_singleton_add_one ha
    rw [hS] at hadd
    have hlt : (S \ {a}).encard ≠ ⊤ := (hfin.sdiff.encard_lt_top).ne
    lift (S \ {a}).encard to ℕ using hlt with k hk
    norm_cast at hadd ⊢
    omega
  obtain ⟨b, c, hbc, hdiff⟩ := Set.encard_eq_two.mp h1
  have hab : a ≠ b := by
    intro h; subst h
    have : a ∈ S \ {a} := by rw [hdiff]; simp
    exact this.2 rfl
  have hac : a ≠ c := by
    intro h; subst h
    have : a ∈ S \ {a} := by rw [hdiff]; simp
    exact this.2 rfl
  refine ⟨![a, b, c], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · ext x
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · have hx' : x ∈ S \ {a} := ⟨hx, hxa⟩
        rw [hdiff] at hx'
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using Or.inr hx'
    · rintro (hx | hx | hx)
      · exact hx ▸ ha
      · have : b ∈ S \ {a} := by rw [hdiff]; simp
        exact hx ▸ this.1
      · have : c ∈ S \ {a} := by rw [hdiff]; simp
        exact hx ▸ this.1

private lemma exists_perm_fin3_of_zero_zero (P : Fin 3 → Fin 3 → Prop)
    (h00 : P 0 0)
    (hrow : ∀ i, ∃ j, P i j)
    (hcol : ∀ j, ∃ i, P i j)
    (h2 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
      P i₁ j₁ ∨ P i₁ j₂ ∨ P i₂ j₁ ∨ P i₂ j₂) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i, P i (τ i) := by
  by_contra hnone
  push Not at hnone
  have h1 : ¬ (P 0 0 ∧ P 1 1 ∧ P 2 2) := fun ⟨a, b, c⟩ => by
    obtain ⟨i, hi⟩ := hnone 1; fin_cases i
    · exact hi a
    · exact hi b
    · exact hi c
  have h2' : ¬ (P 0 1 ∧ P 1 0 ∧ P 2 2) := fun ⟨a, b, c⟩ => by
    obtain ⟨i, hi⟩ := hnone (Equiv.swap 0 1); fin_cases i
    · exact hi (by simpa [Equiv.swap_apply_def] using a)
    · exact hi (by simpa [Equiv.swap_apply_def] using b)
    · exact hi (by simpa [Equiv.swap_apply_def] using c)
  have h3 : ¬ (P 0 2 ∧ P 1 1 ∧ P 2 0) := fun ⟨a, b, c⟩ => by
    obtain ⟨i, hi⟩ := hnone (Equiv.swap 0 2); fin_cases i
    · exact hi (by simpa [Equiv.swap_apply_def] using a)
    · exact hi (by simpa [Equiv.swap_apply_def] using b)
    · exact hi (by simpa [Equiv.swap_apply_def] using c)
  have h4 : ¬ (P 0 0 ∧ P 1 2 ∧ P 2 1) := fun ⟨a, b, c⟩ => by
    obtain ⟨i, hi⟩ := hnone (Equiv.swap 1 2); fin_cases i
    · exact hi (by simpa [Equiv.swap_apply_def] using a)
    · exact hi (by simpa [Equiv.swap_apply_def] using b)
    · exact hi (by simpa [Equiv.swap_apply_def] using c)
  have h5 : ¬ (P 0 1 ∧ P 1 2 ∧ P 2 0) := fun ⟨a, b, c⟩ => by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hσ0 : σ 0 = 1 := by decide
    have hσ1 : σ 1 = 2 := by decide
    have hσ2 : σ 2 = 0 := by decide
    obtain ⟨i, hi⟩ := hnone σ; fin_cases i
    · exact hi (by dsimp; rw [hσ0]; exact a)
    · exact hi (by dsimp; rw [hσ1]; exact b)
    · exact hi (by dsimp; rw [hσ2]; exact c)
  have h6 : ¬ (P 0 2 ∧ P 1 0 ∧ P 2 1) := fun ⟨a, b, c⟩ => by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    have hσ0 : σ 0 = 2 := by decide
    have hσ1 : σ 1 = 0 := by decide
    have hσ2 : σ 2 = 1 := by decide
    obtain ⟨i, hi⟩ := hnone σ; fin_cases i
    · exact hi (by dsimp; rw [hσ0]; exact a)
    · exact hi (by dsimp; rw [hσ1]; exact b)
    · exact hi (by dsimp; rw [hσ2]; exact c)
  have r1 : P 1 0 ∨ P 1 1 ∨ P 1 2 := by obtain ⟨j, hj⟩ := hrow 1; fin_cases j <;> simp_all
  have r2 : P 2 0 ∨ P 2 1 ∨ P 2 2 := by obtain ⟨j, hj⟩ := hrow 2; fin_cases j <;> simp_all
  have c1 : P 0 1 ∨ P 1 1 ∨ P 2 1 := by obtain ⟨i, hi⟩ := hcol 1; fin_cases i <;> simp_all
  have c2 : P 0 2 ∨ P 1 2 ∨ P 2 2 := by obtain ⟨i, hi⟩ := hcol 2; fin_cases i <;> simp_all
  by_cases h11 : P 1 1
  · have h22 : ¬ P 2 2 := fun h => h1 ⟨h00, h11, h⟩
    by_cases h21 : P 2 1
    · have h12 : ¬ P 1 2 := fun h => h4 ⟨h00, h, h21⟩
      have h02 : P 0 2 := c2.resolve_right (not_or.mpr ⟨h12, h22⟩)
      have h20 : ¬ P 2 0 := fun h => h3 ⟨h02, h11, h⟩
      have h10 : ¬ P 1 0 := fun h => h6 ⟨h02, h, h21⟩
      rcases h2 1 2 (by decide) 0 2 (by decide) with h | h | h | h
      · exact h10 h
      · exact h12 h
      · exact h20 h
      · exact h22 h
    · have h20 : P 2 0 := r2.resolve_right (not_or.mpr ⟨h21, h22⟩)
      have h02 : ¬ P 0 2 := fun h => h3 ⟨h, h11, h20⟩
      have h12 : P 1 2 := (c2.resolve_left h02).resolve_right h22
      have h01 : ¬ P 0 1 := fun h => h5 ⟨h, h12, h20⟩
      rcases h2 0 2 (by decide) 1 2 (by decide) with h | h | h | h
      · exact h01 h
      · exact h02 h
      · exact h21 h
      · exact h22 h
  · by_cases h12 : P 1 2
    · have h21 : ¬ P 2 1 := fun h => h4 ⟨h00, h12, h⟩
      by_cases h22 : P 2 2
      · have h01 : P 0 1 := c1.resolve_right (not_or.mpr ⟨h11, h21⟩)
        have h10 : ¬ P 1 0 := fun h => h2' ⟨h01, h, h22⟩
        have h20 : ¬ P 2 0 := fun h => h5 ⟨h01, h12, h⟩
        rcases h2 1 2 (by decide) 0 1 (by decide) with h | h | h | h
        · exact h10 h
        · exact h11 h
        · exact h20 h
        · exact h21 h
      · have h20 : P 2 0 := r2.resolve_right (not_or.mpr ⟨h21, h22⟩)
        have h01 : ¬ P 0 1 := fun h => h5 ⟨h, h12, h20⟩
        rcases c1 with h | h | h
        · exact h01 h
        · exact h11 h
        · exact h21 h
    · have h10 : P 1 0 := r1.resolve_right (not_or.mpr ⟨h11, h12⟩)
      have h21_or_22 : P 2 1 ∨ P 2 2 := by
        rcases h2 1 2 (by decide) 1 2 (by decide) with h | h | h | h
        · exact (h11 h).elim
        · exact (h12 h).elim
        · exact Or.inl h
        · exact Or.inr h
      rcases h21_or_22 with h21 | h22
      · have h02 : ¬ P 0 2 := fun h => h6 ⟨h, h10, h21⟩
        have h22 : P 2 2 := (c2.resolve_left h02).resolve_left h12
        have h01 : ¬ P 0 1 := fun h => h2' ⟨h, h10, h22⟩
        rcases h2 0 1 (by decide) 1 2 (by decide) with h | h | h | h
        · exact h01 h
        · exact h02 h
        · exact h11 h
        · exact h12 h
      · have h01 : ¬ P 0 1 := fun h => h2' ⟨h, h10, h22⟩
        have h21 : P 2 1 := (c1.resolve_left h01).resolve_left h11
        have h02 : ¬ P 0 2 := fun h => h6 ⟨h, h10, h21⟩
        rcases h2 0 1 (by decide) 1 2 (by decide) with h | h | h | h
        · exact h01 h
        · exact h02 h
        · exact h11 h
        · exact h12 h

/-- Elementary 3×3 Hall matching theorem: if every row and every column has a `true` entry,
and no two distinct rows share two `false` columns, then there is a permutation of `Fin 3`
selecting all `true` entries. -/
private lemma exists_perm_fin3 (P : Fin 3 → Fin 3 → Prop)
    (hrow : ∀ i, ∃ j, P i j)
    (hcol : ∀ j, ∃ i, P i j)
    (h2 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
      P i₁ j₁ ∨ P i₁ j₂ ∨ P i₂ j₁ ∨ P i₂ j₂) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i, P i (τ i) := by
  obtain ⟨j₀, hj₀⟩ := hrow 0
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 j₀
  have hs0 : s 0 = j₀ := Equiv.swap_apply_left 0 j₀
  obtain ⟨τ, hτ⟩ := exists_perm_fin3_of_zero_zero (fun i j => P i (s j))
    (hs0.symm ▸ hj₀)
    (fun i => let ⟨j, hj⟩ := hrow i; ⟨s.symm j, by simpa using hj⟩)
    (fun j => hcol (s j))
    (fun i₁ i₂ hi j₁ j₂ hj => h2 i₁ i₂ hi (s j₁) (s j₂) (s.injective.ne hj))
  exact ⟨τ.trans s, hτ⟩

/-- Helper: given three disjoint bases indexed by `a, b, c : Fin 3 → α`, any permutations
`σ, τ : Equiv.Perm (Fin 3)` whose rainbow triples `{a i, b (σ i), c (τ i)}` are bases yield
the Rota basis conclusion. -/
private lemma rota_of_perms {α : Type*} {M : Matroid α}
    {B : Fin 3 → Set α}
    {a b c : Fin 3 → α}
    (ha_inj : Injective a) (hb_inj : Injective b) (hc_inj : Injective c)
    (hB0 : B 0 = {a 0, a 1, a 2}) (hB1 : B 1 = {b 0, b 1, b 2}) (hB2 : B 2 = {c 0, c 1, c 2})
    (hdisj : Pairwise (Disjoint on B))
    (σ τ : Equiv.Perm (Fin 3))
    (hbase : ∀ i : Fin 3, M.IsBase {a i, b (σ i), c (τ i)}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have hab : ∀ i j, a i ≠ b j := fun i j h => by
    have h0 : a i ∈ B 0 := by rw [hB0]; fin_cases i <;> simp
    have h1 : b j ∈ B 1 := by rw [hB1]; fin_cases j <;> simp
    exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) h0 (h ▸ h1)
  have hac : ∀ i j, a i ≠ c j := fun i j h => by
    have h0 : a i ∈ B 0 := by rw [hB0]; fin_cases i <;> simp
    have h2 : c j ∈ B 2 := by rw [hB2]; fin_cases j <;> simp
    exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 2)) h0 (h ▸ h2)
  have hbc : ∀ i j, b i ≠ c j := fun i j h => by
    have h1 : b i ∈ B 1 := by rw [hB1]; fin_cases i <;> simp
    have h2 : c j ∈ B 2 := by rw [hB2]; fin_cases j <;> simp
    exact Set.disjoint_left.mp (hdisj (by decide : (1 : Fin 3) ≠ 2)) h1 (h ▸ h2)
  refine ⟨fun i => {a i, b (σ i), c (τ i)}, hbase, ?_, ?_⟩
  · intro i j hij
    change Disjoint {a i, b (σ i), c (τ i)} {a j, b (σ j), c (τ j)}
    rw [Set.disjoint_left]
    rintro x (rfl | rfl | rfl) (hx | hx | hx)
    · exact hij (ha_inj hx)
    · exact hab i (σ j) hx
    · exact hac i (τ j) hx
    · exact hab j (σ i) hx.symm
    · exact hij (σ.injective (hb_inj hx))
    · exact hbc (σ i) (τ j) hx
    · exact hac j (τ i) hx.symm
    · exact hbc (σ j) (τ i) hx.symm
    · exact hij (τ.injective (hc_inj hx))
  · intro i j
    fin_cases j <;> dsimp
    · have hinter : ({a i, b (σ i), c (τ i)} ∩ B 0) = {a i} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hB0]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · rfl
          · rcases hx with h | h | h <;> exact absurd h.symm (hab _ _)
          · rcases hx with h | h | h <;> exact absurd h.symm (hac _ _)
        · rintro rfl
          refine ⟨Or.inl rfl, ?_⟩
          fin_cases i <;> simp
      change ({a i, b (σ i), c (τ i)} ∩ B 0).ncard = 1
      rw [hinter, Set.ncard_singleton]
    · have hinter : ({a i, b (σ i), c (τ i)} ∩ B 1) = {b (σ i)} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hB1]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · rcases hx with h | h | h <;> exact absurd h (hab _ _)
          · rfl
          · rcases hx with h | h | h <;> exact absurd h.symm (hbc _ _)
        · rintro rfl
          refine ⟨Or.inr (Or.inl rfl), ?_⟩
          generalize σ i = k; fin_cases k <;> simp
      change ({a i, b (σ i), c (τ i)} ∩ B 1).ncard = 1
      rw [hinter, Set.ncard_singleton]
    · have hinter : ({a i, b (σ i), c (τ i)} ∩ B 2) = {c (τ i)} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hB2]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · rcases hx with h | h | h <;> exact absurd h (hac _ _)
          · rcases hx with h | h | h <;> exact absurd h (hbc _ _)
          · rfl
        · rintro rfl
          refine ⟨Or.inr (Or.inr rfl), ?_⟩
          generalize τ i = k; fin_cases k <;> simp
      change ({a i, b (σ i), c (τ i)} ∩ B 2).ncard = 1
      rw [hinter, Set.ncard_singleton]

/-- Given a pairing `σ` between `a` and `b` whose pairs are independent (rank 2),
such that no two lines coincide while containing 2 elements of `c`, and no element of `c`
lies in all three lines, there exists a matching `τ` completing `σ` to three rainbow bases. -/
private lemma exists_tau_of_good_sigma {α : Type*} {M : Matroid α} (hr : M.eRank = 3)
    {B2 : Set α}
    (hB2 : M.IsBase B2)
    {a b c : Fin 3 → α}
    (hB2_eq : B2 = {c 0, c 1, c 2})
    (σ : Equiv.Perm (Fin 3))
    (hne : ∀ i, a i ≠ b (σ i))
    (hind : ∀ i, M.Indep {a i, b (σ i)})
    (hno1 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
      ¬ (c j₁ ∈ M.closure {a i₁, b (σ i₁)} ∧ c j₂ ∈ M.closure {a i₁, b (σ i₁)} ∧
         c j₁ ∈ M.closure {a i₂, b (σ i₂)} ∧ c j₂ ∈ M.closure {a i₂, b (σ i₂)}))
    (hno2 : ∀ j, ¬ (c j ∈ M.closure {a 0, b (σ 0)} ∧
                    c j ∈ M.closure {a 1, b (σ 1)} ∧
                    c j ∈ M.closure {a 2, b (σ 2)})) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i, M.IsBase {a i, b (σ i), c (τ i)} := by
  have hc_mem : ∀ j, c j ∈ B2 := fun j => by rw [hB2_eq]; fin_cases j <;> simp
  have hrow : ∀ i, ∃ j, c j ∉ M.closure {a i, b (σ i)} := by
    intro i
    by_contra hall
    push Not at hall
    apply not_subset_closure_pair hr hB2 (hind i) (hne i)
    rw [hB2_eq]
    rintro x (rfl | rfl | rfl)
    · exact hall 0
    · exact hall 1
    · exact hall 2
  have hcol : ∀ j, ∃ i, c j ∉ M.closure {a i, b (σ i)} := by
    intro j
    by_contra hall
    push Not at hall
    exact hno2 j ⟨hall 0, hall 1, hall 2⟩
  have h2 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
      c j₁ ∉ M.closure {a i₁, b (σ i₁)} ∨ c j₂ ∉ M.closure {a i₁, b (σ i₁)} ∨
      c j₁ ∉ M.closure {a i₂, b (σ i₂)} ∨ c j₂ ∉ M.closure {a i₂, b (σ i₂)} := by
    intro i₁ i₂ hi j₁ j₂ hj
    by_contra h
    push Not at h
    exact hno1 i₁ i₂ hi j₁ j₂ hj h
  obtain ⟨τ, hτ⟩ := exists_perm_fin3 (fun i j => c j ∉ M.closure {a i, b (σ i)}) hrow hcol h2
  exact ⟨τ, fun i => isBase_triple_of_notMem_closure hr (hind i) (hne i)
    (mem_ground_of_mem_isBase hB2 (hc_mem (τ i))) (hτ i)⟩

/-- Case 1 for rank 3: if some element of `B 0` is parallel to some element of `B 1`,
Rota's basis conjecture holds. -/
private lemma rota_rank3_of_parallel {α : Type*} {M : Matroid α} (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B))
    (x₀ : α) (hx₀ : x₀ ∈ B 0) (y₀ : α) (hy₀ : y₀ ∈ B 1)
    (hpar : y₀ ∈ M.closure {x₀}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  -- Enumerate B 0, B 1, B 2 with a 0 = x₀ and b 0 = y₀.
  obtain ⟨a', ha'_inj, hB0'⟩ := exists_triple_of_encard_three ((hB 0).encard_eq_eRank.trans hr)
  obtain ⟨b', hb'_inj, hB1'⟩ := exists_triple_of_encard_three ((hB 1).encard_eq_eRank.trans hr)
  obtain ⟨c, hc_inj, hB2⟩ := exists_triple_of_encard_three ((hB 2).encard_eq_eRank.trans hr)
  have hx₀' : ∃ i, a' i = x₀ := by
    rw [hB0'] at hx₀; rcases hx₀ with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hy₀' : ∃ i, b' i = y₀ := by
    rw [hB1'] at hy₀; rcases hy₀ with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨ia, hia⟩ := hx₀'
  obtain ⟨ib, hib⟩ := hy₀'
  let a : Fin 3 → α := a' ∘ Equiv.swap 0 ia
  let b : Fin 3 → α := b' ∘ Equiv.swap 0 ib
  have ha_inj : Injective a := ha'_inj.comp (Equiv.swap 0 ia).injective
  have hb_inj : Injective b := hb'_inj.comp (Equiv.swap 0 ib).injective
  have hB0 : B 0 = {a 0, a 1, a 2} := by
    rw [hB0']; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, a, comp_apply]
    fin_cases ia <;> simp [Equiv.swap_apply_def] <;> tauto
  have hB1 : B 1 = {b 0, b 1, b 2} := by
    rw [hB1']; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, b, comp_apply]
    fin_cases ib <;> simp [Equiv.swap_apply_def] <;> tauto
  have ha0 : a 0 = x₀ := by simp [a, hia]
  have hb0 : b 0 = y₀ := by simp [b, hib]
  have ha_mem : ∀ i, a i ∈ B 0 := fun i => by rw [hB0]; fin_cases i <;> simp
  have hb_mem : ∀ i, b i ∈ B 1 := fun i => by rw [hB1]; fin_cases i <;> simp
  have hc_mem : ∀ i, c i ∈ B 2 := fun i => by rw [hB2]; fin_cases i <;> simp
  have hab_ne : ∀ i j, a i ≠ b j := fun i j h =>
    Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) (ha_mem i) (h ▸ hb_mem j)
  have hcl0 : M.closure {b 0} = M.closure {a 0} := by
    rw [ha0, hb0]
    exact closure_singleton_eq_of_mem
      (indep_singleton_of_mem_isBase (hB 0) hx₀)
      (indep_singleton_of_mem_isBase (hB 1) hy₀) hpar
  -- Check if there is a second parallel pair among {a 1, a 2} and {b 1, b 2}.
  by_cases h2par : ∃ (i j : Fin 3), i ≠ 0 ∧ j ≠ 0 ∧ b j ∈ M.closure {a i}
  · -- Subcase 1a: at least two parallel pairs. Relabel so a 1 ∥ b 1.
    obtain ⟨i₁, j₁, hi₁, hj₁, hpar1⟩ := h2par
    let πa : Equiv.Perm (Fin 3) := if i₁ = 1 then 1 else Equiv.swap 1 2
    let πb : Equiv.Perm (Fin 3) := if j₁ = 1 then 1 else Equiv.swap 1 2
    let A : Fin 3 → α := a ∘ πa
    let B' : Fin 3 → α := b ∘ πb
    have hA_inj : Injective A := ha_inj.comp πa.injective
    have hB'_inj : Injective B' := hb_inj.comp πb.injective
    have hB0A : B 0 = {A 0, A 1, A 2} := by
      rw [hB0]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, A, πa, comp_apply]
      split_ifs
      · simp
      · simp [Equiv.swap_apply_def]; tauto
    have hB1B : B 1 = {B' 0, B' 1, B' 2} := by
      rw [hB1]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, B', πb, comp_apply]
      split_ifs
      · simp
      · simp [Equiv.swap_apply_def]; tauto
    have hA0 : A 0 = a 0 := by simp [A, πa]; split_ifs <;> rfl
    have hB'0 : B' 0 = b 0 := by simp [B', πb]; split_ifs <;> rfl
    have hA1 : A 1 = a i₁ := by
      simp only [A, πa, comp_apply]; fin_cases i₁
      · exact absurd rfl hi₁
      · simp
      · simp
    have hB'1 : B' 1 = b j₁ := by
      simp only [B', πb, comp_apply]; fin_cases j₁
      · exact absurd rfl hj₁
      · simp
      · simp
    have hA_mem : ∀ i, A i ∈ B 0 := fun i => ha_mem (πa i)
    have hB'_mem : ∀ i, B' i ∈ B 1 := fun i => hb_mem (πb i)
    have hAB_ne : ∀ i j, A i ≠ B' j := fun i j => hab_ne (πa i) (πb j)
    have hclA0 : M.closure {B' 0} = M.closure {A 0} := by rw [hA0, hB'0]; exact hcl0
    have hclA1 : M.closure {B' 1} = M.closure {A 1} := by
      rw [hA1, hB'1]
      exact closure_singleton_eq_of_mem
        (indep_singleton_of_mem_isBase (hB 0) (ha_mem i₁))
        (indep_singleton_of_mem_isBase (hB 1) (hb_mem j₁)) hpar1
    -- Take σ = (0 1 2): 0 ↦ 1, 1 ↦ 2, 2 ↦ 0.
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hσ0 : σ 0 = 1 := by decide
    have hσ1 : σ 1 = 2 := by decide
    have hσ2 : σ 2 = 0 := by decide
    have hind : ∀ i, M.Indep {A i, B' (σ i)} := by
      intro i
      rw [indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) (hA_mem i))
        (mem_ground_of_mem_isBase (hB 1) (hB'_mem (σ i))) (hAB_ne i (σ i))]
      fin_cases i <;> dsimp
      · rw [hσ0, ← hclA0]
        exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 1) (hB'_mem 0))
          (mem_ground_of_mem_isBase (hB 1) (hB'_mem 1)) (hB'_inj.ne (by decide))).mp
          (indep_pair_of_mem_isBase (hB 1) (hB'_mem 0) (hB'_mem 1))
      · rw [hσ1, ← hclA1]
        exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 1) (hB'_mem 1))
          (mem_ground_of_mem_isBase (hB 1) (hB'_mem 2)) (hB'_inj.ne (by decide))).mp
          (indep_pair_of_mem_isBase (hB 1) (hB'_mem 1) (hB'_mem 2))
      · rw [hσ2]
        intro hmem
        have heq := closure_singleton_eq_of_mem (indep_singleton_of_mem_isBase (hB 0) (hA_mem 2))
          (indep_singleton_of_mem_isBase (hB 1) (hB'_mem 0)) hmem
        rw [hclA0] at heq
        have h0in : A 0 ∈ M.closure {A 2} := by
          rw [← heq]; exact M.mem_closure_self (A 0) (mem_ground_of_mem_isBase (hB 0) (hA_mem 0))
        exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) (hA_mem 2))
          (mem_ground_of_mem_isBase (hB 0) (hA_mem 0)) (hA_inj.ne (by decide))).mp
          (indep_pair_of_mem_isBase (hB 0) (hA_mem 2) (hA_mem 0)) h0in
    have hL0_eqA : M.closure {A 0, B' (σ 0)} = M.closure {A 0, A 1} := by
      rw [hσ0]; exact closure_pair_congr_right hclA1
    have hL0_eqB : M.closure {A 0, B' (σ 0)} = M.closure {B' 0, B' 1} := by
      rw [hσ0]; exact closure_pair_congr_left hclA0.symm
    have hL2_eqA : M.closure {A 2, B' (σ 2)} = M.closure {A 2, A 0} := by
      rw [hσ2]; exact closure_pair_congr_right hclA0
    have hL01_ne : M.closure {A 0, B' (σ 0)} ≠ M.closure {A 1, B' (σ 1)} := by
      intro heq
      apply not_subset_closure_pair hr (hB 1) (indep_pair_of_mem_isBase (hB 1) (hB'_mem 0) (hB'_mem 1))
        (hB'_inj.ne (by decide))
      rw [hB1B]
      rintro x (rfl | rfl | rfl)
      · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 1) (hB'_mem 0) (hB'_mem 1)).subset_ground
      · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 1) (hB'_mem 0) (hB'_mem 1)).subset_ground
      · rw [← hL0_eqB, heq, hσ1]
        exact M.mem_closure_of_mem (by simp) (hind 1).subset_ground
    have hL02_ne : M.closure {A 0, B' (σ 0)} ≠ M.closure {A 2, B' (σ 2)} := by
      intro heq
      apply not_subset_closure_pair hr (hB 0) (indep_pair_of_mem_isBase (hB 0) (hA_mem 0) (hA_mem 1))
        (hA_inj.ne (by decide))
      rw [hB0A]
      rintro x (rfl | rfl | rfl)
      · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 0) (hA_mem 0) (hA_mem 1)).subset_ground
      · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 0) (hA_mem 0) (hA_mem 1)).subset_ground
      · rw [← hL0_eqA, heq]
        exact M.mem_closure_of_mem (by simp) (hind 2).subset_ground
    have hL12_ne : M.closure {A 1, B' (σ 1)} ≠ M.closure {A 2, B' (σ 2)} := by
      intro heq
      apply not_subset_closure_pair hr (hB 0) (indep_pair_of_mem_isBase (hB 0) (hA_mem 2) (hA_mem 0))
        (hA_inj.ne (by decide))
      rw [hB0A]
      rintro x (rfl | rfl | rfl)
      · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 0) (hA_mem 2) (hA_mem 0)).subset_ground
      · rw [← hL2_eqA, ← heq]
        exact M.mem_closure_of_mem (by simp) (hind 1).subset_ground
      · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 0) (hA_mem 2) (hA_mem 0)).subset_ground
    have hno1 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
        ¬ (c j₁ ∈ M.closure {A i₁, B' (σ i₁)} ∧ c j₂ ∈ M.closure {A i₁, B' (σ i₁)} ∧
           c j₁ ∈ M.closure {A i₂, B' (σ i₂)} ∧ c j₂ ∈ M.closure {A i₂, B' (σ i₂)}) := by
      intro i₁ i₂ hi j₁ j₂ hj ⟨h11, h12, h21, h22⟩
      have heq1 := closure_pair_eq_of_subset (hind i₁) (hAB_ne i₁ (σ i₁))
        (indep_pair_of_mem_isBase (hB 2) (hc_mem j₁) (hc_mem j₂)) (hc_inj.ne hj) h11 h12
      have heq2 := closure_pair_eq_of_subset (hind i₂) (hAB_ne i₂ (σ i₂))
        (indep_pair_of_mem_isBase (hB 2) (hc_mem j₁) (hc_mem j₂)) (hc_inj.ne hj) h21 h22
      have hL := heq1.symm.trans heq2
      fin_cases i₁ <;> fin_cases i₂
      · exact hi rfl
      · exact hL01_ne hL
      · exact hL02_ne hL
      · exact hL01_ne hL.symm
      · exact hi rfl
      · exact hL12_ne hL
      · exact hL02_ne hL.symm
      · exact hL12_ne hL.symm
      · exact hi rfl
    have hno2 : ∀ j, ¬ (c j ∈ M.closure {A 0, B' (σ 0)} ∧
                        c j ∈ M.closure {A 1, B' (σ 1)} ∧
                        c j ∈ M.closure {A 2, B' (σ 2)}) := by
      intro j ⟨h0, h1, h2⟩
      have hA1_in_L0 : A 1 ∈ M.closure {A 0, B' (σ 0)} := by
        rw [hL0_eqA]
        exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 0) (hA_mem 0) (hA_mem 1)).subset_ground
      have hA1_in_L1 : A 1 ∈ M.closure {A 1, B' (σ 1)} :=
        M.mem_closure_of_mem (by simp) (hind 1).subset_ground
      have hA0_in_L0 : A 0 ∈ M.closure {A 0, B' (σ 0)} :=
        M.mem_closure_of_mem (by simp) (hind 0).subset_ground
      have hA0_in_L2 : A 0 ∈ M.closure {A 2, B' (σ 2)} := by
        rw [hL2_eqA]
        exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 0) (hA_mem 2) (hA_mem 0)).subset_ground
      have hcj_A1 : c j ∈ M.closure {A 1} :=
        mem_closure_singleton_of_mem_inter (hind 0) (hAB_ne 0 (σ 0)) (hind 1) (hAB_ne 1 (σ 1))
          hL01_ne (indep_singleton_of_mem_isBase (hB 0) (hA_mem 1))
          (mem_ground_of_mem_isBase (hB 2) (hc_mem j)) hA1_in_L0 hA1_in_L1 h0 h1
      have hcj_A0 : c j ∈ M.closure {A 0} :=
        mem_closure_singleton_of_mem_inter (hind 0) (hAB_ne 0 (σ 0)) (hind 2) (hAB_ne 2 (σ 2))
          hL02_ne (indep_singleton_of_mem_isBase (hB 0) (hA_mem 0))
          (mem_ground_of_mem_isBase (hB 2) (hc_mem j)) hA0_in_L0 hA0_in_L2 h0 h2
      have heq1 := closure_singleton_eq_of_mem (indep_singleton_of_mem_isBase (hB 0) (hA_mem 1))
        (indep_singleton_of_mem_isBase (hB 2) (hc_mem j)) hcj_A1
      have heq0 := closure_singleton_eq_of_mem (indep_singleton_of_mem_isBase (hB 0) (hA_mem 0))
        (indep_singleton_of_mem_isBase (hB 2) (hc_mem j)) hcj_A0
      have hA1_in_A0 : A 1 ∈ M.closure {A 0} := by
        rw [← heq0, heq1]
        exact M.mem_closure_self (A 1) (mem_ground_of_mem_isBase (hB 0) (hA_mem 1))
      exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) (hA_mem 0))
        (mem_ground_of_mem_isBase (hB 0) (hA_mem 1)) (hA_inj.ne (by decide))).mp
        (indep_pair_of_mem_isBase (hB 0) (hA_mem 0) (hA_mem 1)) hA1_in_A0
    obtain ⟨τ, hτ⟩ := exists_tau_of_good_sigma hr (hB 2) hB2 σ (fun i => hAB_ne i (σ i))
      hind hno1 hno2
    exact rota_of_perms hA_inj hB'_inj hc_inj hB0A hB1B hB2 hdisj σ τ hτ
  · -- Subcase 1b: ONLY a 0 ∥ b 0. Either σ₁ = (0 1 2) or σ₃ = (0 1) works!
    push Not at h2par
    -- Helper: check if σ works; if not, deduce condition on b 1, b 2 relative to M01, M02.
    let M01 := M.closure {a 0, a 1}
    let M02 := M.closure {a 0, a 2}
    have hM01_ind : M.Indep {a 0, a 1} := indep_pair_of_mem_isBase (hB 0) (ha_mem 0) (ha_mem 1)
    have hM02_ind : M.Indep {a 0, a 2} := indep_pair_of_mem_isBase (hB 0) (ha_mem 0) (ha_mem 2)
    have hM01_ne_M02 : M01 ≠ M02 := by
      intro heq
      apply not_subset_closure_pair hr (hB 0) hM01_ind (ha_inj.ne (by decide))
      rw [hB0]; rintro x (rfl | rfl | rfl)
      · exact M.mem_closure_of_mem (by simp) hM01_ind.subset_ground
      · exact M.mem_closure_of_mem (by simp) hM01_ind.subset_ground
      · change a 2 ∈ M01; rw [heq]; exact M.mem_closure_of_mem (by simp) hM02_ind.subset_ground
    have hb0_in_M01 : b 0 ∈ M01 := by
      have : b 0 ∈ M.closure {a 0} := by
        rw [← hcl0]; exact M.mem_closure_self (b 0) (mem_ground_of_mem_isBase (hB 1) (hb_mem 0))
      exact M.closure_subset_closure (by simp) this
    have hb0_in_M02 : b 0 ∈ M02 := by
      have : b 0 ∈ M.closure {a 0} := by
        rw [← hcl0]; exact M.mem_closure_self (b 0) (mem_ground_of_mem_isBase (hB 1) (hb_mem 0))
      exact M.closure_subset_closure (by simp) this
    -- Try σ₁ = (0 1 2): 0 ↦ 1, 1 ↦ 2, 2 ↦ 0.
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hσ₁0 : σ₁ 0 = 1 := by decide
    have hσ₁1 : σ₁ 1 = 2 := by decide
    have hσ₁2 : σ₁ 2 = 0 := by decide
    have hind₁ : ∀ i, M.Indep {a i, b (σ₁ i)} := by
      intro i
      rw [indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) (ha_mem i))
        (mem_ground_of_mem_isBase (hB 1) (hb_mem (σ₁ i))) (hab_ne i (σ₁ i))]
      fin_cases i <;> dsimp
      · rw [hσ₁0, ← hcl0]
        exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 1) (hb_mem 0))
          (mem_ground_of_mem_isBase (hB 1) (hb_mem 1)) (hb_inj.ne (by decide))).mp
          (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 1))
      · rw [hσ₁1]; exact h2par 1 2 (by decide) (by decide)
      · rw [hσ₁2]
        intro hmem
        have heq := closure_singleton_eq_of_mem (indep_singleton_of_mem_isBase (hB 0) (ha_mem 2))
          (indep_singleton_of_mem_isBase (hB 1) (hb_mem 0)) hmem
        rw [hcl0] at heq
        have h0in : a 0 ∈ M.closure {a 2} := by
          rw [← heq]; exact M.mem_closure_self (a 0) (mem_ground_of_mem_isBase (hB 0) (ha_mem 0))
        exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) (ha_mem 2))
          (mem_ground_of_mem_isBase (hB 0) (ha_mem 0)) (ha_inj.ne (by decide))).mp
          (indep_pair_of_mem_isBase (hB 0) (ha_mem 2) (ha_mem 0)) h0in
    -- Try σ₃ = (0 1): 0 ↦ 1, 1 ↦ 0, 2 ↦ 2.
    let σ₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hσ₃0 : σ₃ 0 = 1 := by decide
    have hσ₃1 : σ₃ 1 = 0 := by decide
    have hσ₃2 : σ₃ 2 = 2 := by decide
    have hind₃ : ∀ i, M.Indep {a i, b (σ₃ i)} := by
      intro i
      rw [indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) (ha_mem i))
        (mem_ground_of_mem_isBase (hB 1) (hb_mem (σ₃ i))) (hab_ne i (σ₃ i))]
      fin_cases i <;> dsimp
      · rw [hσ₃0, ← hcl0]
        exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 1) (hb_mem 0))
          (mem_ground_of_mem_isBase (hB 1) (hb_mem 1)) (hb_inj.ne (by decide))).mp
          (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 1))
      · rw [hσ₃1]
        intro hmem
        have heq := closure_singleton_eq_of_mem (indep_singleton_of_mem_isBase (hB 0) (ha_mem 1))
          (indep_singleton_of_mem_isBase (hB 1) (hb_mem 0)) hmem
        rw [hcl0] at heq
        have h0in : a 0 ∈ M.closure {a 1} := by
          rw [← heq]; exact M.mem_closure_self (a 0) (mem_ground_of_mem_isBase (hB 0) (ha_mem 0))
        exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) (ha_mem 1))
          (mem_ground_of_mem_isBase (hB 0) (ha_mem 0)) (ha_inj.ne (by decide))).mp
          (indep_pair_of_mem_isBase (hB 0) (ha_mem 1) (ha_mem 0)) h0in
      · rw [hσ₃2]; exact h2par 2 2 (by decide) (by decide)
    -- Analyze whether b 1 ∈ M02 ∨ b 2 ∈ M01.
    by_cases hcond1 : b 1 ∈ M02 ∨ b 2 ∈ M01
    · -- Then b 1 ∉ M01 and b 2 ∉ M02, so σ₃ works!
      have hnot_b1_M01 : b 1 ∉ M01 := by
        rcases hcond1 with h | h
        · intro h1
          have hb1_cl : b 1 ∈ M.closure {a 0} :=
            mem_closure_singleton_of_mem_inter hM01_ind (ha_inj.ne (by decide))
              hM02_ind (ha_inj.ne (by decide)) hM01_ne_M02
              (indep_singleton_of_mem_isBase (hB 0) (ha_mem 0))
              (mem_ground_of_mem_isBase (hB 1) (hb_mem 1))
              (M.mem_closure_of_mem (by simp) hM01_ind.subset_ground)
              (M.mem_closure_of_mem (by simp) hM02_ind.subset_ground) h1 h
          rw [← hcl0] at hb1_cl
          exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 1) (hb_mem 0))
            (mem_ground_of_mem_isBase (hB 1) (hb_mem 1)) (hb_inj.ne (by decide))).mp
            (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 1)) hb1_cl
        · intro h1
          apply not_subset_closure_pair hr (hB 1) hM01_ind (ha_inj.ne (by decide))
          rw [hB1]; rintro x (rfl | rfl | rfl)
          · exact hb0_in_M01
          · exact h1
          · exact h
      have hnot_b2_M02 : b 2 ∉ M02 := by
        rcases hcond1 with h | h
        · intro h2
          apply not_subset_closure_pair hr (hB 1) hM02_ind (ha_inj.ne (by decide))
          rw [hB1]; rintro x (rfl | rfl | rfl)
          · exact hb0_in_M02
          · exact h
          · exact h2
        · intro h2
          have hb2_cl : b 2 ∈ M.closure {a 0} :=
            mem_closure_singleton_of_mem_inter hM01_ind (ha_inj.ne (by decide))
              hM02_ind (ha_inj.ne (by decide)) hM01_ne_M02
              (indep_singleton_of_mem_isBase (hB 0) (ha_mem 0))
              (mem_ground_of_mem_isBase (hB 1) (hb_mem 2))
              (M.mem_closure_of_mem (by simp) hM01_ind.subset_ground)
              (M.mem_closure_of_mem (by simp) hM02_ind.subset_ground) h h2
          rw [← hcl0] at hb2_cl
          exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 1) (hb_mem 0))
            (mem_ground_of_mem_isBase (hB 1) (hb_mem 2)) (hb_inj.ne (by decide))).mp
            (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 2)) hb2_cl
      have hK0_eqB : M.closure {a 0, b (σ₃ 0)} = M.closure {b 0, b 1} := by
        rw [hσ₃0]; exact closure_pair_congr_left hcl0.symm
      have hK1_eq : M.closure {a 1, b (σ₃ 1)} = M01 := by
        rw [hσ₃1, Set.pair_comm]; exact closure_pair_congr_left hcl0
      have hK01_ne : M.closure {a 0, b (σ₃ 0)} ≠ M.closure {a 1, b (σ₃ 1)} := by
        intro heq; apply hnot_b1_M01
        rw [← hK1_eq, ← heq, hσ₃0]; exact M.mem_closure_of_mem (by simp) (hind₃ 0).subset_ground
      have hK02_ne : M.closure {a 0, b (σ₃ 0)} ≠ M.closure {a 2, b (σ₃ 2)} := by
        intro heq
        apply not_subset_closure_pair hr (hB 1) (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 1))
          (hb_inj.ne (by decide))
        rw [hB1]; rintro x (rfl | rfl | rfl)
        · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 1)).subset_ground
        · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 1)).subset_ground
        · rw [← hK0_eqB, heq, hσ₃2]; exact M.mem_closure_of_mem (by simp) (hind₃ 2).subset_ground
      have hK12_ne : M.closure {a 1, b (σ₃ 1)} ≠ M.closure {a 2, b (σ₃ 2)} := by
        intro heq
        apply not_subset_closure_pair hr (hB 0) hM01_ind (ha_inj.ne (by decide))
        rw [hB0]; rintro x (rfl | rfl | rfl)
        · exact M.mem_closure_of_mem (by simp) hM01_ind.subset_ground
        · exact M.mem_closure_of_mem (by simp) hM01_ind.subset_ground
        · change a 2 ∈ M01; rw [← hK1_eq, heq]; exact M.mem_closure_of_mem (by simp) (hind₃ 2).subset_ground
      have hno1 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
          ¬ (c j₁ ∈ M.closure {a i₁, b (σ₃ i₁)} ∧ c j₂ ∈ M.closure {a i₁, b (σ₃ i₁)} ∧
             c j₁ ∈ M.closure {a i₂, b (σ₃ i₂)} ∧ c j₂ ∈ M.closure {a i₂, b (σ₃ i₂)}) := by
        intro i₁ i₂ hi j₁ j₂ hj ⟨h11, h12, h21, h22⟩
        have heq1 := closure_pair_eq_of_subset (hind₃ i₁) (hab_ne i₁ (σ₃ i₁))
          (indep_pair_of_mem_isBase (hB 2) (hc_mem j₁) (hc_mem j₂)) (hc_inj.ne hj) h11 h12
        have heq2 := closure_pair_eq_of_subset (hind₃ i₂) (hab_ne i₂ (σ₃ i₂))
          (indep_pair_of_mem_isBase (hB 2) (hc_mem j₁) (hc_mem j₂)) (hc_inj.ne hj) h21 h22
        have hL := heq1.symm.trans heq2
        fin_cases i₁ <;> fin_cases i₂
        · exact hi rfl
        · exact hK01_ne hL
        · exact hK02_ne hL
        · exact hK01_ne hL.symm
        · exact hi rfl
        · exact hK12_ne hL
        · exact hK02_ne hL.symm
        · exact hK12_ne hL.symm
        · exact hi rfl
      have hno2 : ∀ j, ¬ (c j ∈ M.closure {a 0, b (σ₃ 0)} ∧
                          c j ∈ M.closure {a 1, b (σ₃ 1)} ∧
                          c j ∈ M.closure {a 2, b (σ₃ 2)}) := by
        intro j ⟨h0, h1, h2⟩
        have hcj_a0 : c j ∈ M.closure {a 0} :=
          mem_closure_singleton_of_mem_inter (hind₃ 0) (hab_ne 0 (σ₃ 0)) (hind₃ 1) (hab_ne 1 (σ₃ 1))
            hK01_ne (indep_singleton_of_mem_isBase (hB 0) (ha_mem 0))
            (mem_ground_of_mem_isBase (hB 2) (hc_mem j))
            (M.mem_closure_of_mem (by simp) (hind₃ 0).subset_ground)
            (by rw [hK1_eq]; exact M.mem_closure_of_mem (by simp) hM01_ind.subset_ground) h0 h1
        have heqc := closure_singleton_eq_of_mem (indep_singleton_of_mem_isBase (hB 0) (ha_mem 0))
          (indep_singleton_of_mem_isBase (hB 2) (hc_mem j)) hcj_a0
        have ha0_in_K2 : a 0 ∈ M.closure {a 2, b (σ₃ 2)} := by
          have : M.closure {a 0} ⊆ M.closure {a 2, b (σ₃ 2)} := by
            rw [← heqc]; exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr h2)
          exact this (M.mem_closure_self (a 0) (mem_ground_of_mem_isBase (hB 0) (ha_mem 0)))
        have hK2_eq : M02 = M.closure {a 2, b (σ₃ 2)} :=
          closure_pair_eq_of_subset (hind₃ 2) (hab_ne 2 (σ₃ 2)) hM02_ind (ha_inj.ne (by decide))
            ha0_in_K2 (M.mem_closure_of_mem (by simp) (hind₃ 2).subset_ground)
        apply hnot_b2_M02
        rw [hK2_eq, hσ₃2]; exact M.mem_closure_of_mem (by simp) (hind₃ 2).subset_ground
      obtain ⟨τ, hτ⟩ := exists_tau_of_good_sigma hr (hB 2) hB2 σ₃
        (fun i => hab_ne i (σ₃ i)) hind₃ hno1 hno2
      exact rota_of_perms ha_inj hb_inj hc_inj hB0 hB1 hB2 hdisj σ₃ τ hτ
    · -- Otherwise b 1 ∉ M02 and b 2 ∉ M01, so σ₁ works!
      push Not at hcond1
      obtain ⟨hnot_b1_M02, hnot_b2_M01⟩ := hcond1
      have hL0_eqB : M.closure {a 0, b (σ₁ 0)} = M.closure {b 0, b 1} := by
        rw [hσ₁0]; exact closure_pair_congr_left hcl0.symm
      have hL2_eq : M.closure {a 2, b (σ₁ 2)} = M02 := by
        rw [hσ₁2, Set.pair_comm]; exact closure_pair_congr_left hcl0
      have hL02_ne : M.closure {a 0, b (σ₁ 0)} ≠ M.closure {a 2, b (σ₁ 2)} := by
        intro heq; apply hnot_b1_M02
        rw [← hL2_eq, ← heq, hσ₁0]; exact M.mem_closure_of_mem (by simp) (hind₁ 0).subset_ground
      have hL01_ne : M.closure {a 0, b (σ₁ 0)} ≠ M.closure {a 1, b (σ₁ 1)} := by
        intro heq
        apply not_subset_closure_pair hr (hB 1) (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 1))
          (hb_inj.ne (by decide))
        rw [hB1]; rintro x (rfl | rfl | rfl)
        · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 1)).subset_ground
        · exact M.mem_closure_of_mem (by simp) (indep_pair_of_mem_isBase (hB 1) (hb_mem 0) (hb_mem 1)).subset_ground
        · rw [← hL0_eqB, heq, hσ₁1]; exact M.mem_closure_of_mem (by simp) (hind₁ 1).subset_ground
      have hL12_ne : M.closure {a 1, b (σ₁ 1)} ≠ M.closure {a 2, b (σ₁ 2)} := by
        intro heq
        apply not_subset_closure_pair hr (hB 0) hM02_ind (ha_inj.ne (by decide))
        rw [hB0]; rintro x (rfl | rfl | rfl)
        · exact M.mem_closure_of_mem (by simp) hM02_ind.subset_ground
        · change a 1 ∈ M02; rw [← hL2_eq, ← heq]; exact M.mem_closure_of_mem (by simp) (hind₁ 1).subset_ground
        · exact M.mem_closure_of_mem (by simp) hM02_ind.subset_ground
      have hno1 : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂, j₁ ≠ j₂ →
          ¬ (c j₁ ∈ M.closure {a i₁, b (σ₁ i₁)} ∧ c j₂ ∈ M.closure {a i₁, b (σ₁ i₁)} ∧
             c j₁ ∈ M.closure {a i₂, b (σ₁ i₂)} ∧ c j₂ ∈ M.closure {a i₂, b (σ₁ i₂)}) := by
        intro i₁ i₂ hi j₁ j₂ hj ⟨h11, h12, h21, h22⟩
        have heq1 := closure_pair_eq_of_subset (hind₁ i₁) (hab_ne i₁ (σ₁ i₁))
          (indep_pair_of_mem_isBase (hB 2) (hc_mem j₁) (hc_mem j₂)) (hc_inj.ne hj) h11 h12
        have heq2 := closure_pair_eq_of_subset (hind₁ i₂) (hab_ne i₂ (σ₁ i₂))
          (indep_pair_of_mem_isBase (hB 2) (hc_mem j₁) (hc_mem j₂)) (hc_inj.ne hj) h21 h22
        have hL := heq1.symm.trans heq2
        fin_cases i₁ <;> fin_cases i₂
        · exact hi rfl
        · exact hL01_ne hL
        · exact hL02_ne hL
        · exact hL01_ne hL.symm
        · exact hi rfl
        · exact hL12_ne hL
        · exact hL02_ne hL.symm
        · exact hL12_ne hL.symm
        · exact hi rfl
      have hno2 : ∀ j, ¬ (c j ∈ M.closure {a 0, b (σ₁ 0)} ∧
                          c j ∈ M.closure {a 1, b (σ₁ 1)} ∧
                          c j ∈ M.closure {a 2, b (σ₁ 2)}) := by
        intro j ⟨h0, h1, h2⟩
        have hcj_a0 : c j ∈ M.closure {a 0} :=
          mem_closure_singleton_of_mem_inter (hind₁ 0) (hab_ne 0 (σ₁ 0)) (hind₁ 2) (hab_ne 2 (σ₁ 2))
            hL02_ne (indep_singleton_of_mem_isBase (hB 0) (ha_mem 0))
            (mem_ground_of_mem_isBase (hB 2) (hc_mem j))
            (M.mem_closure_of_mem (by simp) (hind₁ 0).subset_ground)
            (by rw [hL2_eq]; exact M.mem_closure_of_mem (by simp) hM02_ind.subset_ground) h0 h2
        have heqc := closure_singleton_eq_of_mem (indep_singleton_of_mem_isBase (hB 0) (ha_mem 0))
          (indep_singleton_of_mem_isBase (hB 2) (hc_mem j)) hcj_a0
        have ha0_in_L1 : a 0 ∈ M.closure {a 1, b (σ₁ 1)} := by
          have : M.closure {a 0} ⊆ M.closure {a 1, b (σ₁ 1)} := by
            rw [← heqc]; exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr h1)
          exact this (M.mem_closure_self (a 0) (mem_ground_of_mem_isBase (hB 0) (ha_mem 0)))
        have hL1_eq : M01 = M.closure {a 1, b (σ₁ 1)} :=
          closure_pair_eq_of_subset (hind₁ 1) (hab_ne 1 (σ₁ 1)) hM01_ind (ha_inj.ne (by decide))
            ha0_in_L1 (M.mem_closure_of_mem (by simp) (hind₁ 1).subset_ground)
        apply hnot_b2_M01
        rw [hL1_eq, hσ₁1]; exact M.mem_closure_of_mem (by simp) (hind₁ 1).subset_ground
      obtain ⟨τ, hτ⟩ := exists_tau_of_good_sigma hr (hB 2) hB2 σ₁
        (fun i => hab_ne i (σ₁ i)) hind₁ hno1 hno2
      exact rota_of_perms ha_inj hb_inj hc_inj hB0 hB1 hB2 hdisj σ₁ τ hτ

/-- Helper: permute the input family `B` by `π` and transfer a Rota solution back. -/
private lemma rota_perm_input {α : Type*} {M : Matroid α} {n : ℕ}
    {B : Fin n → Set α} (π : Equiv.Perm (Fin n))
    (h : ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B (π j)).ncard = 1) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  obtain ⟨C, hC, hCd, hCn⟩ := h
  refine ⟨C, hC, hCd, fun i j => ?_⟩
  simpa using hCn i (π.symm j)

/-- Helper: for any `i₀ : Fin 3`, return the other two distinct indices. -/
private def other1 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0

private def other2 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1

private lemma other_props (i : Fin 3) :
    other1 i ≠ i ∧ other2 i ≠ i ∧ other1 i ≠ other2 i ∧
    ∀ k : Fin 3, k = i ∨ k = other1 i ∨ k = other2 i := by
  fin_cases i <;> decide

private lemma exists_missing_fin3 {u v : Fin 3} (huv : u ≠ v) :
    ∃ w : Fin 3, ({other1 w, other2 w} : Set (Fin 3)) = {u, v} := by
  fin_cases u <;> fin_cases v
  · exact (huv rfl).elim
  · exact ⟨2, by ext x; fin_cases x <;> decide⟩
  · exact ⟨1, by ext x; fin_cases x <;> decide⟩
  · exact ⟨2, by ext x; fin_cases x <;> decide⟩
  · exact (huv rfl).elim
  · exact ⟨0, by ext x; fin_cases x <;> decide⟩
  · exact ⟨1, by ext x; fin_cases x <;> decide⟩
  · exact ⟨0, by ext x; fin_cases x <;> decide⟩
  · exact (huv rfl).elim

private lemma eq_or_eq_of_ne_fin3 {x y z w : Fin 3}
    (h1 : y ≠ x) (h2 : z ≠ x) (h3 : y ≠ z) (h4 : w ≠ x) : w = y ∨ w = z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp_all

/-- Case 2 for rank 3: no two elements across the three bases are parallel. -/
private lemma rota_rank3_simple {α : Type*} {M : Matroid α} (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B))
    (hnopar : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → ∀ x ∈ B r₁, ∀ y ∈ B r₂, y ∉ M.closure {x}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  classical
  obtain ⟨a, ha_inj, hB0⟩ := exists_triple_of_encard_three ((hB 0).encard_eq_eRank.trans hr)
  obtain ⟨b, hb_inj, hB1⟩ := exists_triple_of_encard_three ((hB 1).encard_eq_eRank.trans hr)
  obtain ⟨c, hc_inj, hB2⟩ := exists_triple_of_encard_three ((hB 2).encard_eq_eRank.trans hr)
  have ha_mem : ∀ i, a i ∈ B 0 := fun i => by rw [hB0]; fin_cases i <;> simp
  have hb_mem : ∀ i, b i ∈ B 1 := fun i => by rw [hB1]; fin_cases i <;> simp
  have hc_mem : ∀ i, c i ∈ B 2 := fun i => by rw [hB2]; fin_cases i <;> simp
  have hab_ne : ∀ i j, a i ≠ b j := fun i j h =>
    Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) (ha_mem i) (h ▸ hb_mem j)
  have hac_ne : ∀ i j, a i ≠ c j := fun i j h =>
    Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 2)) (ha_mem i) (h ▸ hc_mem j)
  have hbc_ne : ∀ i j, b i ≠ c j := fun i j h =>
    Set.disjoint_left.mp (hdisj (by decide : (1 : Fin 3) ≠ 2)) (hb_mem i) (h ▸ hc_mem j)
  have hab_ind : ∀ i j, M.Indep {a i, b j} := fun i j =>
    (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) (ha_mem i))
      (mem_ground_of_mem_isBase (hB 1) (hb_mem j)) (hab_ne i j)).mpr
      (hnopar 0 1 (by decide) (a i) (ha_mem i) (b j) (hb_mem j))
  have hac_ind : ∀ i j, M.Indep {a i, c j} := fun i j =>
    (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) (ha_mem i))
      (mem_ground_of_mem_isBase (hB 2) (hc_mem j)) (hac_ne i j)).mpr
      (hnopar 0 2 (by decide) (a i) (ha_mem i) (c j) (hc_mem j))
  have hbc_ind : ∀ i j, M.Indep {b i, c j} := fun i j =>
    (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 1) (hb_mem i))
      (mem_ground_of_mem_isBase (hB 2) (hc_mem j)) (hbc_ne i j)).mpr
      (hnopar 1 2 (by decide) (b i) (hb_mem i) (c j) (hc_mem j))
  -- Subcase 2a: some line contains 2 elements of A, 2 of B, and 2 of C.
  by_cases h2a : ∃ (i₀ j₀ k₀ : Fin 3),
      let L := M.closure {a (other1 i₀), a (other2 i₀)}
      b (other1 j₀) ∈ L ∧ b (other2 j₀) ∈ L ∧ c (other1 k₀) ∈ L ∧ c (other2 k₀) ∈ L
  · obtain ⟨i₀, j₀, k₀, hb1L, hb2L, hc1L, hc2L⟩ := h2a
    set i₁ := other1 i₀; set i₂ := other2 i₀
    set j₁ := other1 j₀; set j₂ := other2 j₀
    set k₁ := other1 k₀; set k₂ := other2 k₀
    obtain ⟨hi10, hi20, hi12, hiall⟩ := other_props i₀
    obtain ⟨hj10, hj20, hj12, hjall⟩ := other_props j₀
    obtain ⟨hk10, hk20, hk12, hkall⟩ := other_props k₀
    let L := M.closure {a i₁, a i₂}
    have hL_ind : M.Indep {a i₁, a i₂} := indep_pair_of_mem_isBase (hB 0) (ha_mem i₁) (ha_mem i₂)
    have ha0_notL : a i₀ ∉ L := by
      intro hmem
      apply not_subset_closure_pair hr (hB 0) hL_ind (ha_inj.ne hi12)
      rw [hB0]; rintro x (rfl | rfl | rfl)
      · rcases hiall 0 with h | h | h
        · rw [h]; exact hmem
        · rw [h]; exact M.mem_closure_of_mem (by simp [i₁]) hL_ind.subset_ground
        · rw [h]; exact M.mem_closure_of_mem (by simp [i₂]) hL_ind.subset_ground
      · rcases hiall 1 with h | h | h
        · rw [h]; exact hmem
        · rw [h]; exact M.mem_closure_of_mem (by simp [i₁]) hL_ind.subset_ground
        · rw [h]; exact M.mem_closure_of_mem (by simp [i₂]) hL_ind.subset_ground
      · rcases hiall 2 with h | h | h
        · rw [h]; exact hmem
        · rw [h]; exact M.mem_closure_of_mem (by simp [i₁]) hL_ind.subset_ground
        · rw [h]; exact M.mem_closure_of_mem (by simp [i₂]) hL_ind.subset_ground
    have hb0_notL : b j₀ ∉ L := by
      intro hmem
      apply not_subset_closure_pair hr (hB 1) hL_ind (ha_inj.ne hi12)
      rw [hB1]; rintro x (rfl | rfl | rfl)
      · rcases hjall 0 with h | h | h <;> rw [h]
        · exact hmem
        · exact hb1L
        · exact hb2L
      · rcases hjall 1 with h | h | h <;> rw [h]
        · exact hmem
        · exact hb1L
        · exact hb2L
      · rcases hjall 2 with h | h | h <;> rw [h]
        · exact hmem
        · exact hb1L
        · exact hb2L
    have hc0_notL : c k₀ ∉ L := by
      intro hmem
      apply not_subset_closure_pair hr (hB 2) hL_ind (ha_inj.ne hi12)
      rw [hB2]; rintro x (rfl | rfl | rfl)
      · rcases hkall 0 with h | h | h <;> rw [h]
        · exact hmem
        · exact hc1L
        · exact hc2L
      · rcases hkall 1 with h | h | h <;> rw [h]
        · exact hmem
        · exact hc1L
        · exact hc2L
      · rcases hkall 2 with h | h | h <;> rw [h]
        · exact hmem
        · exact hc1L
        · exact hc2L
    -- Rainbow triples: {a i₁, b j₀, c k₁}, {a i₀, b j₁, c k₂}, {a i₂, b j₂, c k₀}.
    have hex_perm : ∀ (x₀ x₁ x₂ y₀ y₁ y₂ : Fin 3),
        x₁ ≠ x₀ → x₂ ≠ x₀ → x₁ ≠ x₂ →
        y₁ ≠ y₀ → y₂ ≠ y₀ → y₁ ≠ y₂ →
        ∃ π : Equiv.Perm (Fin 3), π x₀ = y₀ ∧ π x₁ = y₁ ∧ π x₂ = y₂ := by
      decide
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := hex_perm i₀ i₁ i₂ j₁ j₀ j₂
      hi10 hi20 hi12 hj10.symm hj12.symm hj20.symm
    obtain ⟨τ, hτ0, hτ1, hτ2⟩ := hex_perm i₀ i₁ i₂ k₂ k₁ k₀
      hi10 hi20 hi12 hk12 hk20.symm hk10
    apply rota_of_perms ha_inj hb_inj hc_inj hB0 hB1 hB2 hdisj σ τ
    intro i
    rcases hiall i with hi | hi | hi
    · -- {a i₀, b j₁, c k₂}: b j₁, c k₂ ∈ L and a i₀ ∉ L
      rw [hi, hσ0, hτ0]
      have hcl : M.closure {b j₁, c k₂} = L :=
        closure_pair_eq_of_subset hL_ind (ha_inj.ne hi12) (hbc_ind j₁ k₂) (hbc_ne j₁ k₂) hb1L hc2L
      have hbase := isBase_triple_of_notMem_closure hr (hbc_ind j₁ k₂) (hbc_ne j₁ k₂)
        (mem_ground_of_mem_isBase (hB 0) (ha_mem i₀)) (hcl ▸ ha0_notL)
      convert hbase using 1; ext x; simp; tauto
    · -- {a i₁, b j₀, c k₁}: a i₁, c k₁ ∈ L and b j₀ ∉ L
      rw [hi, ← show i₁ = other1 i₀ from rfl, hσ1, hτ1]
      have hcl : M.closure {a i₁, c k₁} = L :=
        closure_pair_eq_of_subset hL_ind (ha_inj.ne hi12) (hac_ind i₁ k₁) (hac_ne i₁ k₁)
          (M.mem_closure_of_mem (by simp) hL_ind.subset_ground) hc1L
      have hbase := isBase_triple_of_notMem_closure hr (hac_ind i₁ k₁) (hac_ne i₁ k₁)
        (mem_ground_of_mem_isBase (hB 1) (hb_mem j₀)) (hcl ▸ hb0_notL)
      convert hbase using 1; ext x; simp; tauto
    · -- {a i₂, b j₂, c k₀}: a i₂, b j₂ ∈ L and c k₀ ∉ L
      rw [hi, ← show i₂ = other2 i₀ from rfl, hσ2, hτ2]
      have hcl : M.closure {a i₂, b j₂} = L :=
        closure_pair_eq_of_subset hL_ind (ha_inj.ne hi12) (hab_ind i₂ j₂) (hab_ne i₂ j₂)
          (M.mem_closure_of_mem (by simp) hL_ind.subset_ground) hb2L
      exact isBase_triple_of_notMem_closure hr (hab_ind i₂ j₂) (hab_ne i₂ j₂)
        (mem_ground_of_mem_isBase (hB 2) (hc_mem k₀)) (hcl ▸ hc0_notL)
  · -- Subcase 2b: no line contains 2 of A, 2 of B, and 2 of C.
    -- So NO σ fails Type 1!
    have hno1_all : ∀ (σ : Equiv.Perm (Fin 3)) (i₁ i₂ : Fin 3), i₁ ≠ i₂ →
        ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
        ¬ (c j₁ ∈ M.closure {a i₁, b (σ i₁)} ∧ c j₂ ∈ M.closure {a i₁, b (σ i₁)} ∧
           c j₁ ∈ M.closure {a i₂, b (σ i₂)} ∧ c j₂ ∈ M.closure {a i₂, b (σ i₂)}) := by
      intro σ i₁ i₂ hi j₁ j₂ hj ⟨h11, h12, h21, h22⟩
      have heq1 := closure_pair_eq_of_subset (hab_ind i₁ (σ i₁)) (hab_ne i₁ (σ i₁))
        (indep_pair_of_mem_isBase (hB 2) (hc_mem j₁) (hc_mem j₂)) (hc_inj.ne hj) h11 h12
      have heq2 := closure_pair_eq_of_subset (hab_ind i₂ (σ i₂)) (hab_ne i₂ (σ i₂))
        (indep_pair_of_mem_isBase (hB 2) (hc_mem j₁) (hc_mem j₂)) (hc_inj.ne hj) h21 h22
      have hL_eq : M.closure {a i₁, b (σ i₁)} = M.closure {a i₂, b (σ i₂)} := heq1.symm.trans heq2
      obtain ⟨i₀, hi₀⟩ := exists_missing_fin3 hi
      obtain ⟨j₀, hj₀⟩ := exists_missing_fin3 (σ.injective.ne hi)
      obtain ⟨k₀, hk₀⟩ := exists_missing_fin3 hj
      have hmemL : ∀ x, x ∈ ({a i₁, a i₂, b (σ i₁), b (σ i₂), c j₁, c j₂} : Set α) →
          x ∈ M.closure {a i₁, b (σ i₁)} := by
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact M.mem_closure_of_mem (by simp) (hab_ind i₁ (σ i₁)).subset_ground
        · rw [hL_eq]; exact M.mem_closure_of_mem (by simp) (hab_ind i₂ (σ i₂)).subset_ground
        · exact M.mem_closure_of_mem (by simp) (hab_ind i₁ (σ i₁)).subset_ground
        · rw [hL_eq]; exact M.mem_closure_of_mem (by simp) (hab_ind i₂ (σ i₂)).subset_ground
        · exact h11
        · exact h12
      have hAi : M.closure {a (other1 i₀), a (other2 i₀)} = M.closure {a i₁, b (σ i₁)} := by
        have h1 : other1 i₀ = i₁ ∨ other1 i₀ = i₂ := by
          have : other1 i₀ ∈ ({other1 i₀, other2 i₀} : Set (Fin 3)) := by simp
          rw [hi₀] at this; simpa using this
        have h2 : other2 i₀ = i₁ ∨ other2 i₀ = i₂ := by
          have : other2 i₀ ∈ ({other1 i₀, other2 i₀} : Set (Fin 3)) := by simp
          rw [hi₀] at this; simpa using this
        exact closure_pair_eq_of_subset (hab_ind i₁ (σ i₁)) (hab_ne i₁ (σ i₁))
          (indep_pair_of_mem_isBase (hB 0) (ha_mem _) (ha_mem _))
          (ha_inj.ne (other_props i₀).2.2.1)
          (by rcases h1 with h | h <;> rw [h] <;> exact hmemL _ (by simp))
          (by rcases h2 with h | h <;> rw [h] <;> exact hmemL _ (by simp))
      apply h2a
      refine ⟨i₀, j₀, k₀, ?_, ?_, ?_, ?_⟩
      · rw [hAi]
        have : other1 j₀ ∈ ({other1 j₀, other2 j₀} : Set (Fin 3)) := by simp
        rw [hj₀] at this; rcases this with h | h <;> rw [h] <;> exact hmemL _ (by simp)
      · rw [hAi]
        have : other2 j₀ ∈ ({other1 j₀, other2 j₀} : Set (Fin 3)) := by simp
        rw [hj₀] at this; rcases this with h | h <;> rw [h] <;> exact hmemL _ (by simp)
      · rw [hAi]
        have : other1 k₀ ∈ ({other1 k₀, other2 k₀} : Set (Fin 3)) := by simp
        rw [hk₀] at this; rcases this with h | h <;> rw [h] <;> exact hmemL _ (by simp)
      · rw [hAi]
        have : other2 k₀ ∈ ({other1 k₀, other2 k₀} : Set (Fin 3)) := by simp
        rw [hk₀] at this; rcases this with h | h <;> rw [h] <;> exact hmemL _ (by simp)
    -- If SOME σ avoids Type 2, we are done!
    by_cases hgood : ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3,
        ¬ (c k ∈ M.closure {a 0, b (σ 0)} ∧
           c k ∈ M.closure {a 1, b (σ 1)} ∧
           c k ∈ M.closure {a 2, b (σ 2)})
    · obtain ⟨σ, hno2⟩ := hgood
      obtain ⟨τ, hτ⟩ := exists_tau_of_good_sigma hr (hB 2) hB2 σ
        (fun i => hab_ne i (σ i)) (fun i => hab_ind i (σ i)) (hno1_all σ) hno2
      exact rota_of_perms ha_inj hb_inj hc_inj hB0 hB1 hB2 hdisj σ τ hτ
    · -- Otherwise EVERY σ ∈ S₃ fails Type 2! Derive a contradiction via counting!
      push Not at hgood
      let S : Fin 3 → Finset (Equiv.Perm (Fin 3)) := fun k =>
        Finset.univ.filter fun σ =>
          c k ∈ M.closure {a 0, b (σ 0)} ∧
          c k ∈ M.closure {a 1, b (σ 1)} ∧
          c k ∈ M.closure {a 2, b (σ 2)}
      have hmemS : ∀ k σ, σ ∈ S k ↔ ∀ i : Fin 3, b (σ i) ∈ M.closure {c k, a i} := by
        intro k σ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have heqv : ∀ i : Fin 3, c k ∈ M.closure {a i, b (σ i)} ↔ b (σ i) ∈ M.closure {c k, a i} := by
          intro i
          constructor
          · intro hck
            have hcl := closure_pair_eq_of_subset (hab_ind i (σ i)) (hab_ne i (σ i))
              (by rw [Set.pair_comm]; exact hac_ind i k) (hac_ne i k).symm
              hck (M.mem_closure_of_mem (by simp) (hab_ind i (σ i)).subset_ground)
            rw [hcl]
            exact M.mem_closure_of_mem (by simp) (hab_ind i (σ i)).subset_ground
          · intro hb'
            have hcl := closure_pair_eq_of_subset
              (by rw [Set.pair_comm]; exact hac_ind i k) (hac_ne i k).symm
              (hab_ind i (σ i)) (hab_ne i (σ i))
              (M.mem_closure_of_mem (by simp) (by rw [Set.pair_comm]; exact (hac_ind i k).subset_ground))
              hb'
            rw [hcl]
            exact M.mem_closure_of_mem (by simp)
              (by rw [Set.pair_comm]; exact (hac_ind i k).subset_ground)
        constructor
        · rintro ⟨h0, h1, h2⟩ i
          fin_cases i
          · exact (heqv 0).mp h0
          · exact (heqv 1).mp h1
          · exact (heqv 2).mp h2
        · intro hall
          exact ⟨(heqv 0).mpr (hall 0), (heqv 1).mpr (hall 1), (heqv 2).mpr (hall 2)⟩
      -- Key structural bound on each S k:
      -- Either (S k).card ≤ 1, OR there exists (i_k, j_k) such that
      -- every σ ∈ S k has σ i_k = j_k, AND c k ∈ cl{a (other1 i_k), a (other2 i_k)} = cl{b (other1 j_k), b (other2 j_k)}.
      have hSk_struct : ∀ k : Fin 3, (S k).card ≤ 1 ∨
          ∃ i₀ j₀ : Fin 3,
            (∀ σ ∈ S k, σ i₀ = j₀) ∧
            c k ∈ M.closure {a (other1 i₀), a (other2 i₀)} ∧
            c k ∈ M.closure {b (other1 j₀), b (other2 j₀)} := by
        intro k
        let R : Fin 3 → Set α := fun i => M.closure {c k, a i}
        have hR_ind : ∀ i, M.Indep {c k, a i} := fun i => by rw [Set.pair_comm]; exact hac_ind i k
        have hR_ne : ∀ i, c k ≠ a i := fun i => (hac_ne i k).symm
        by_cases hdist : Pairwise (fun i₁ i₂ => R i₁ ≠ R i₂)
        · -- All 3 lines R 0, R 1, R 2 distinct: at most 1 permutation in S k!
          left
          rw [Finset.card_le_one]
          intro σ₁ hσ₁ σ₂ hσ₂
          have h1 := (hmemS k σ₁).mp hσ₁
          have h2 := (hmemS k σ₂).mp hσ₂
          apply Equiv.ext
          intro i
          by_contra hne_val
          -- Let i' = σ₂⁻¹ (σ₁ i) ≠ i, so b (σ₁ i) ∈ R i ∩ R i'.
          let i' := σ₂.symm (σ₁ i)
          have hi' : i ≠ i' := by
            intro heq; apply hne_val
            exact (Equiv.symm_apply_eq σ₂).mp heq.symm
          have hmem1 : b (σ₁ i) ∈ R i := h1 i
          have hmem2 : b (σ₁ i) ∈ R i' := by simpa [i'] using h2 i'
          have hpar := mem_closure_singleton_of_mem_inter (hR_ind i) (hR_ne i) (hR_ind i') (hR_ne i')
            (hdist hi') (indep_singleton_of_mem_isBase (hB 2) (hc_mem k))
            (mem_ground_of_mem_isBase (hB 1) (hb_mem (σ₁ i)))
            (M.mem_closure_of_mem (by simp) (hR_ind i).subset_ground)
            (M.mem_closure_of_mem (by simp) (hR_ind i').subset_ground) hmem1 hmem2
          exact hnopar 2 1 (by decide) (c k) (hc_mem k) (b (σ₁ i)) (hb_mem (σ₁ i)) hpar
        · -- Some two lines R i₁ = R i₂ are equal!
          by_cases hempty : (S k).Nonempty
          · right
            obtain ⟨σ₀, hσ₀⟩ := hempty
            have hex_eq : ∃ i₀ : Fin 3, R (other1 i₀) = R (other2 i₀) := by
              unfold Pairwise at hdist; push Not at hdist
              obtain ⟨u, v, huv, heq⟩ := hdist
              fin_cases u <;> fin_cases v
              · exact absurd rfl huv
              · exact ⟨2, heq⟩
              · exact ⟨1, heq⟩
              · exact ⟨2, heq.symm⟩
              · exact absurd rfl huv
              · exact ⟨0, heq⟩
              · exact ⟨1, heq.symm⟩
              · exact ⟨0, heq.symm⟩
              · exact absurd rfl huv
            obtain ⟨i₀, hReq⟩ := hex_eq
            obtain ⟨hi10, hi20, hi12, hiall⟩ := other_props i₀
            let L := M.closure {a (other1 i₀), a (other2 i₀)}
            have hL_ind : M.Indep {a (other1 i₀), a (other2 i₀)} :=
              indep_pair_of_mem_isBase (hB 0) (ha_mem _) (ha_mem _)
            have hL_eq : L = R (other1 i₀) :=
              closure_pair_eq_of_subset (hR_ind (other1 i₀)) (hR_ne (other1 i₀))
                hL_ind (ha_inj.ne hi12)
                (M.mem_closure_of_mem (by simp) (hR_ind (other1 i₀)).subset_ground)
                (by change a (other2 i₀) ∈ R (other1 i₀); rw [hReq]
                    exact M.mem_closure_of_mem (by simp) (hR_ind (other2 i₀)).subset_ground)
            have hck_L : c k ∈ L := by
              rw [hL_eq]; exact M.mem_closure_of_mem (by simp) (hR_ind (other1 i₀)).subset_ground
            let j₀ := σ₀ i₀
            obtain ⟨hj10, hj20, hj12, hjall⟩ := other_props j₀
            -- Note b (σ₀ (other1 i₀)) and b (σ₀ (other2 i₀)) are both in L, and are distinct from b j₀!
            have hσ₀_mem := (hmemS k σ₀).mp hσ₀
            have hb_other1_L : b (σ₀ (other1 i₀)) ∈ L := by rw [hL_eq]; exact hσ₀_mem (other1 i₀)
            have hb_other2_L : b (σ₀ (other2 i₀)) ∈ L := by
              rw [hL_eq, hReq]; exact hσ₀_mem (other2 i₀)
            -- Therefore {σ₀ (other1 i₀), σ₀ (other2 i₀)} = {other1 j₀, other2 j₀}!
            have hset_b : ∀ j : Fin 3, j ≠ j₀ → b j ∈ L := by
              intro j hj
              have hne1 : σ₀ (other1 i₀) ≠ j₀ := σ₀.injective.ne hi10
              have hne2 : σ₀ (other2 i₀) ≠ j₀ := σ₀.injective.ne hi20
              have hne12 : σ₀ (other1 i₀) ≠ σ₀ (other2 i₀) := σ₀.injective.ne hi12
              rcases eq_or_eq_of_ne_fin3 hne1 hne2 hne12 hj with rfl | rfl
              · exact hb_other1_L
              · exact hb_other2_L
            have hLb_eq : M.closure {b (other1 j₀), b (other2 j₀)} = L :=
              closure_pair_eq_of_subset hL_ind (ha_inj.ne hi12)
                (indep_pair_of_mem_isBase (hB 1) (hb_mem _) (hb_mem _)) (hb_inj.ne hj12)
                (hset_b _ hj10) (hset_b _ hj20)
            have hR0_ne_L : R i₀ ≠ L := by
              intro heq
              apply not_subset_closure_pair hr (hB 0) hL_ind (ha_inj.ne hi12)
              rw [hB0]; rintro x (rfl | rfl | rfl)
              · rcases hiall 0 with h | h | h <;> rw [h]
                · change a i₀ ∈ L; rw [← heq]; exact M.mem_closure_of_mem (by simp) (hR_ind i₀).subset_ground
                · exact M.mem_closure_of_mem (by simp) hL_ind.subset_ground
                · exact M.mem_closure_of_mem (by simp) hL_ind.subset_ground
              · rcases hiall 1 with h | h | h <;> rw [h]
                · change a i₀ ∈ L; rw [← heq]; exact M.mem_closure_of_mem (by simp) (hR_ind i₀).subset_ground
                · exact M.mem_closure_of_mem (by simp) hL_ind.subset_ground
                · exact M.mem_closure_of_mem (by simp) hL_ind.subset_ground
              · rcases hiall 2 with h | h | h <;> rw [h]
                · change a i₀ ∈ L; rw [← heq]; exact M.mem_closure_of_mem (by simp) (hR_ind i₀).subset_ground
                · exact M.mem_closure_of_mem (by simp) hL_ind.subset_ground
                · exact M.mem_closure_of_mem (by simp) hL_ind.subset_ground
            refine ⟨i₀, j₀, ?_, hck_L, hLb_eq ▸ hck_L⟩
            intro σ hσ
            have hσ_mem := (hmemS k σ).mp hσ
            by_contra hne
            have hb_in_L : b (σ i₀) ∈ L := hset_b (σ i₀) hne
            have hb_in_R0 : b (σ i₀) ∈ R i₀ := hσ_mem i₀
            have hpar := mem_closure_singleton_of_mem_inter (hR_ind i₀) (hR_ne i₀)
              hL_ind (ha_inj.ne hi12) hR0_ne_L
              (indep_singleton_of_mem_isBase (hB 2) (hc_mem k))
              (mem_ground_of_mem_isBase (hB 1) (hb_mem (σ i₀)))
              (M.mem_closure_of_mem (by simp) (hR_ind i₀).subset_ground) hck_L hb_in_R0 hb_in_L
            exact hnopar 2 1 (by decide) (c k) (hc_mem k) (b (σ i₀)) (hb_mem (σ i₀)) hpar
          · left
            rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
            simp
      -- Helper: #{σ : Perm (Fin 3) | σ i₀ = j₀} = 2
      have hcard_fix : ∀ i₀ j₀ : Fin 3,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ i₀ = j₀).card = 2 := by
        decide
      have hSk_le2 : ∀ k : Fin 3, (S k).card ≤ 2 := by
        intro k
        rcases hSk_struct k with h1 | ⟨i₀, j₀, hfix, _, _⟩
        · omega
        · calc (S k).card
              ≤ (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ i₀ = j₀).card :=
                Finset.card_le_card (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix σ hσ⟩)
            _ = 2 := hcard_fix i₀ j₀
      -- Since S 0 ∪ S 1 ∪ S 2 = univ (size 6), each (S k).card = 2 and they are pairwise disjoint!
      have hunion : S 0 ∪ (S 1 ∪ S 2) = Finset.univ := by
        ext σ
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        obtain ⟨k, hk⟩ := hgood σ
        fin_cases k
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
      have hcard_univ : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
      have hsum : 6 ≤ (S 0).card + (S 1).card + (S 2).card := by
        calc 6 = (Finset.univ : Finset (Equiv.Perm (Fin 3))).card := hcard_univ.symm
          _ = (S 0 ∪ (S 1 ∪ S 2)).card := by rw [hunion]
          _ ≤ (S 0).card + (S 1 ∪ S 2).card := Finset.card_union_le _ _
          _ ≤ (S 0).card + ((S 1).card + (S 2).card) := by gcongr; exact Finset.card_union_le _ _
          _ = (S 0).card + (S 1).card + (S 2).card := by omega
      have hcard_eq2 : ∀ k : Fin 3, (S k).card = 2 := by
        have h0 := hSk_le2 0; have h1 := hSk_le2 1; have h2 := hSk_le2 2
        intro k; fin_cases k <;> dsimp <;> omega
      -- Extract (i_k, j_k) for every k : Fin 3, and show S k = {σ | σ i_k = j_k}!
      have hSk_eq : ∀ k : Fin 3, ∃ i₀ j₀ : Fin 3,
          S k = Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ i₀ = j₀) ∧
          c k ∈ M.closure {a (other1 i₀), a (other2 i₀)} ∧
          c k ∈ M.closure {b (other1 j₀), b (other2 j₀)} := by
        intro k
        rcases hSk_struct k with h1 | ⟨i₀, j₀, hfix, hcA, hcB⟩
        · have := hcard_eq2 k; omega
        · refine ⟨i₀, j₀, ?_, hcA, hcB⟩
          apply Finset.eq_of_subset_of_card_le
          · intro σ hσ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix σ hσ⟩
          · rw [hcard_fix i₀ j₀, hcard_eq2 k]
      -- Also S 0, S 1, S 2 are pairwise disjoint!
      have hdisjS : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := by
        have h01 : (S 0 ∩ S 1).card = 0 := by
          have hu := Finset.card_union_add_card_inter (S 0) (S 1)
          have htot : 6 ≤ (S 0 ∪ S 1).card + (S 2).card := by
            calc 6 = (S 0 ∪ (S 1 ∪ S 2)).card := by rw [hunion, hcard_univ]
              _ = ((S 0 ∪ S 1) ∪ S 2).card := by rw [Finset.union_assoc]
              _ ≤ (S 0 ∪ S 1).card + (S 2).card := Finset.card_union_le _ _
          have h0 := hcard_eq2 0; have h1 := hcard_eq2 1; have h2 := hcard_eq2 2
          omega
        have h02 : (S 0 ∩ S 2).card = 0 := by
          have hu := Finset.card_union_add_card_inter (S 0) (S 2)
          have htot : 6 ≤ (S 0 ∪ S 2).card + (S 1).card := by
            calc 6 = (S 0 ∪ (S 1 ∪ S 2)).card := by rw [hunion, hcard_univ]
              _ = ((S 0 ∪ S 2) ∪ S 1).card := by
                congr 1; ext x; simp; tauto
              _ ≤ (S 0 ∪ S 2).card + (S 1).card := Finset.card_union_le _ _
          have h0 := hcard_eq2 0; have h1 := hcard_eq2 1; have h2 := hcard_eq2 2
          omega
        have h12 : (S 1 ∩ S 2).card = 0 := by
          have hu := Finset.card_union_add_card_inter (S 1) (S 2)
          have htot : 6 ≤ (S 0).card + (S 1 ∪ S 2).card := by
            calc 6 = (S 0 ∪ (S 1 ∪ S 2)).card := by rw [hunion, hcard_univ]
              _ ≤ (S 0).card + (S 1 ∪ S 2).card := Finset.card_union_le _ _
          have h0 := hcard_eq2 0; have h1 := hcard_eq2 1; have h2 := hcard_eq2 2
          omega
        intro k₁ k₂ hk
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        fin_cases k₁ <;> fin_cases k₂
        · exact absurd rfl hk
        · exact h01
        · exact h02
        · rw [Finset.inter_comm]; exact h01
        · exact absurd rfl hk
        · exact h12
        · rw [Finset.inter_comm]; exact h02
        · rw [Finset.inter_comm]; exact h12
        · exact absurd rfl hk
      obtain ⟨i0, j0, hS0, hc0A, hc0B⟩ := hSk_eq 0
      obtain ⟨i1, j1, hS1, hc1A, hc1B⟩ := hSk_eq 1
      obtain ⟨i2, j2, hS2, hc2A, hc2B⟩ := hSk_eq 2
      -- For any two distinct k₁, k₂, {σ | σ i_{k₁} = j_{k₁}} and {σ | σ i_{k₂} = j_{k₂}} are disjoint,
      -- so (i_{k₁} = i_{k₂} ∧ j_{k₁} ≠ j_{k₂}) ∨ (j_{k₁} = j_{k₂} ∧ i_{k₁} ≠ i_{k₂}).
      have hdisj_pair : ∀ (a₁ b₁ a₂ b₂ : Fin 3),
          Disjoint (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ a₁ = b₁)
                   (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ a₂ = b₂) →
          (a₁ = a₂ ∧ b₁ ≠ b₂) ∨ (b₁ = b₂ ∧ a₁ ≠ a₂) := by
        decide
      have hp01 := hdisj_pair i0 j0 i1 j1 (hS0 ▸ hS1 ▸ hdisjS 0 1 (by decide))
      have hp02 := hdisj_pair i0 j0 i2 j2 (hS0 ▸ hS2 ▸ hdisjS 0 2 (by decide))
      have hp12 := hdisj_pair i1 j1 i2 j2 (hS1 ▸ hS2 ▸ hdisjS 1 2 (by decide))
      have hall_eq : (i0 = i1 ∧ i1 = i2) ∨ (j0 = j1 ∧ j1 = j2) := by
        rcases hp01 with ⟨hi01, hj01⟩ | ⟨hj01, hi01⟩
        · left
          refine ⟨hi01, ?_⟩
          rcases hp02 with ⟨hi02, _⟩ | ⟨hj02, _⟩
          · exact hi01.symm.trans hi02
          · rcases hp12 with ⟨hi12, _⟩ | ⟨hj12, _⟩
            · exact hi12
            · exact absurd (hj02.trans hj12.symm) hj01
        · right
          refine ⟨hj01, ?_⟩
          rcases hp02 with ⟨hi02, _⟩ | ⟨hj02, _⟩
          · rcases hp12 with ⟨hi12, _⟩ | ⟨hj12, _⟩
            · exact absurd (hi02.trans hi12.symm) hi01
            · exact hj12
          · exact hj01.symm.trans hj02
      exfalso
      rcases hall_eq with ⟨hi01, hi12⟩ | ⟨hj01, hj12⟩
      · subst hi01; subst hi12
        apply not_subset_closure_pair hr (hB 2)
          (indep_pair_of_mem_isBase (hB 0) (ha_mem (other1 i0)) (ha_mem (other2 i0)))
          (ha_inj.ne (other_props i0).2.2.1)
        rw [hB2]; rintro x (rfl | rfl | rfl)
        · exact hc0A
        · exact hc1A
        · exact hc2A
      · subst hj01; subst hj12
        apply not_subset_closure_pair hr (hB 2)
          (indep_pair_of_mem_isBase (hB 1) (hb_mem (other1 j0)) (hb_mem (other2 j0)))
          (hb_inj.ne (other_props j0).2.2.1)
        rw [hB2]; rintro x (rfl | rfl | rfl)
        · exact hc0B
        · exact hc1B
        · exact hc2B

/-- Rank-3 case of Rota's basis conjecture. -/
private lemma rota_rank3 {α : Type*} (M : Matroid α) (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  by_cases hpar : ∃ (r₁ r₂ : Fin 3), r₁ ≠ r₂ ∧ ∃ x ∈ B r₁, ∃ y ∈ B r₂, y ∈ M.closure {x}
  · obtain ⟨r₁, r₂, hrne, x, hx, y, hy, hxy⟩ := hpar
    -- Find a permutation π of Fin 3 sending 0 ↦ r₁ and 1 ↦ r₂.
    have hexπ : ∃ π : Equiv.Perm (Fin 3), π 0 = r₁ ∧ π 1 = r₂ := by
      fin_cases r₁ <;> fin_cases r₂
      · exact absurd rfl hrne
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
      · exact absurd rfl hrne
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩
      · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
      · exact absurd rfl hrne
    obtain ⟨π, hπ0, hπ1⟩ := hexπ
    apply rota_perm_input π
    apply rota_rank3_of_parallel hr (B ∘ π) (fun i => hB (π i))
      (fun i j hij => hdisj (π.injective.ne hij)) x (by simp [hπ0, hx]) y (by simp [hπ1, hy]) hxy
  · push Not at hpar
    exact rota_rank3_simple hr B hB hdisj hpar

/-- Rank-2 case of Rota's basis conjecture. -/
private lemma rota_rank2 {α : Type*} (M : Matroid α) (hr : M.eRank = 2)
    (B : Fin 2 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin 2 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  obtain ⟨a₀, a₁, ha_ne, hB0⟩ := Set.encard_eq_two.mp ((hB 0).encard_eq_eRank.trans hr)
  obtain ⟨b₀, b₁, hb_ne, hB1⟩ := Set.encard_eq_two.mp ((hB 1).encard_eq_eRank.trans hr)
  have ha0 : a₀ ∈ B 0 := by rw [hB0]; simp
  have ha1 : a₁ ∈ B 0 := by rw [hB0]; simp
  have hb0 : b₀ ∈ B 1 := by rw [hB1]; simp
  have hb1 : b₁ ∈ B 1 := by rw [hB1]; simp
  have hne_ab : ∀ x ∈ B 0, ∀ y ∈ B 1, x ≠ y := fun x hx y hy h =>
    Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) hx (h ▸ hy)
  have mk_sol : ∀ (u v : α), u ∈ B 1 → v ∈ B 1 → u ≠ v →
      M.IsBase {a₀, u} → M.IsBase {a₁, v} →
      ∃ C : Fin 2 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
        ∀ i j, (C i ∩ B j).ncard = 1 := by
    intro u v hu hv huv hC0 hC1
    refine ⟨![{a₀, u}, {a₁, v}], ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact hC0
      · exact hC1
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change Disjoint {a₀, u} {a₁, v}; rw [Set.disjoint_left]; rintro x (hx1 | hx1) (hx2 | hx2)
        · exact ha_ne (hx1.symm.trans hx2)
        · exact hne_ab a₀ ha0 v hv (hx1.symm.trans hx2)
        · exact hne_ab a₁ ha1 u hu (hx2.symm.trans hx1)
        · exact huv (hx1.symm.trans hx2)
      · change Disjoint {a₁, v} {a₀, u}; rw [Set.disjoint_left]; rintro x (hx1 | hx1) (hx2 | hx2)
        · exact ha_ne (hx2.symm.trans hx1)
        · exact hne_ab a₁ ha1 u hu (hx1.symm.trans hx2)
        · exact hne_ab a₀ ha0 v hv (hx2.symm.trans hx1)
        · exact huv (hx2.symm.trans hx1)
      · exact absurd rfl hij
    · intro i j
      fin_cases i <;> fin_cases j
      · have : ({a₀, u} ∩ B 0) = {a₀} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hx0⟩ => hx.elim id (fun h => absurd (h ▸ hx0) (fun h' => hne_ab u h' u hu rfl)),
                 fun h => ⟨Or.inl h, h ▸ ha0⟩⟩
        simp [this]
      · have : ({a₀, u} ∩ B 1) = {u} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hx1⟩ => hx.elim (fun h => absurd (h ▸ hx1) (fun h' => hne_ab a₀ ha0 a₀ h' rfl)) id,
                 fun h => ⟨Or.inr h, h ▸ hu⟩⟩
        simp [this]
      · have : ({a₁, v} ∩ B 0) = {a₁} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hx0⟩ => hx.elim id (fun h => absurd (h ▸ hx0) (fun h' => hne_ab v h' v hv rfl)),
                 fun h => ⟨Or.inl h, h ▸ ha1⟩⟩
        simp [this]
      · have : ({a₁, v} ∩ B 1) = {v} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hx1⟩ => hx.elim (fun h => absurd (h ▸ hx1) (fun h' => hne_ab a₁ ha1 a₁ h' rfl)) id,
                 fun h => ⟨Or.inr h, h ▸ hv⟩⟩
        simp [this]
  by_cases h00 : b₀ ∈ M.closure {a₀}
  · -- a₀ ∥ b₀, so {a₀, b₁} and {a₁, b₀} are both bases!
    have hcl := closure_singleton_eq_of_mem
      (indep_singleton_of_mem_isBase (hB 0) ha0)
      (indep_singleton_of_mem_isBase (hB 1) hb0) h00
    have h1 : b₁ ∉ M.closure {a₀} := by
      rw [← hcl]
      exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 1) hb0)
        (mem_ground_of_mem_isBase (hB 1) hb1) hb_ne).mp
        (indep_pair_of_mem_isBase (hB 1) hb0 hb1)
    have h2 : b₀ ∉ M.closure {a₁} := by
      intro hmem
      have hcl' := closure_singleton_eq_of_mem
        (indep_singleton_of_mem_isBase (hB 0) ha1)
        (indep_singleton_of_mem_isBase (hB 1) hb0) hmem
      have ha0_in : a₀ ∈ M.closure {a₁} := by
        rw [← hcl', hcl]
        exact M.mem_closure_self a₀ (mem_ground_of_mem_isBase (hB 0) ha0)
      exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) ha1)
        (mem_ground_of_mem_isBase (hB 0) ha0) ha_ne.symm).mp
        (indep_pair_of_mem_isBase (hB 0) ha1 ha0) ha0_in
    exact mk_sol b₁ b₀ hb1 hb0 hb_ne.symm
      (isBase_pair_of_notMem_closure hr (indep_singleton_of_mem_isBase (hB 0) ha0)
        (mem_ground_of_mem_isBase (hB 1) hb1) (hne_ab a₀ ha0 b₁ hb1) h1)
      (isBase_pair_of_notMem_closure hr (indep_singleton_of_mem_isBase (hB 0) ha1)
        (mem_ground_of_mem_isBase (hB 1) hb0) (hne_ab a₁ ha1 b₀ hb0) h2)
  · by_cases h11 : b₁ ∈ M.closure {a₁}
    · -- a₁ ∥ b₁, so {a₀, b₁} and {a₁, b₀} are both bases!
      have hcl := closure_singleton_eq_of_mem
        (indep_singleton_of_mem_isBase (hB 0) ha1)
        (indep_singleton_of_mem_isBase (hB 1) hb1) h11
      have h1 : b₁ ∉ M.closure {a₀} := by
        intro hmem
        have hcl' := closure_singleton_eq_of_mem
          (indep_singleton_of_mem_isBase (hB 0) ha0)
          (indep_singleton_of_mem_isBase (hB 1) hb1) hmem
        have ha1_in : a₁ ∈ M.closure {a₀} := by
          rw [← hcl', hcl]
          exact M.mem_closure_self a₁ (mem_ground_of_mem_isBase (hB 0) ha1)
        exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 0) ha0)
          (mem_ground_of_mem_isBase (hB 0) ha1) ha_ne).mp
          (indep_pair_of_mem_isBase (hB 0) ha0 ha1) ha1_in
      have h2 : b₀ ∉ M.closure {a₁} := by
        rw [← hcl]
        exact (indep_pair_iff_notMem_closure (indep_singleton_of_mem_isBase (hB 1) hb1)
          (mem_ground_of_mem_isBase (hB 1) hb0) hb_ne.symm).mp
          (indep_pair_of_mem_isBase (hB 1) hb1 hb0)
      exact mk_sol b₁ b₀ hb1 hb0 hb_ne.symm
        (isBase_pair_of_notMem_closure hr (indep_singleton_of_mem_isBase (hB 0) ha0)
          (mem_ground_of_mem_isBase (hB 1) hb1) (hne_ab a₀ ha0 b₁ hb1) h1)
        (isBase_pair_of_notMem_closure hr (indep_singleton_of_mem_isBase (hB 0) ha1)
          (mem_ground_of_mem_isBase (hB 1) hb0) (hne_ab a₁ ha1 b₀ hb0) h2)
    · -- Neither a₀ ∥ b₀ nor a₁ ∥ b₁, so {a₀, b₀} and {a₁, b₁} are both bases!
      exact mk_sol b₀ b₁ hb0 hb1 hb_ne
        (isBase_pair_of_notMem_closure hr (indep_singleton_of_mem_isBase (hB 0) ha0)
          (mem_ground_of_mem_isBase (hB 1) hb0) (hne_ab a₀ ha0 b₀ hb0) h00)
        (isBase_pair_of_notMem_closure hr (indep_singleton_of_mem_isBase (hB 0) ha1)
          (mem_ground_of_mem_isBase (hB 1) hb1) (hne_ab a₁ ha1 b₁ hb1) h11)

end Helpers

/-- In a matroid of rank $1$ the given basis is itself the required family. -/
theorem rota_basis_conjecture_rank_one {α : Type*} (M : Matroid α) (hr : M.eRank = 1)
    (B : Fin 1 → Set α) (hB : ∀ i, M.IsBase (B i)) :
    ∃ C : Fin 1 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  refine ⟨B, hB, fun i j h ↦ (h (Subsingleton.elim i j)).elim, fun i j ↦ ?_⟩
  obtain ⟨x, hx⟩ := Set.encard_eq_one.mp ((hB j).encard_eq_eRank.trans hr)
  rw [Subsingleton.elim i j, Set.inter_self, hx, Set.ncard_singleton]

/-- Rota's basis conjecture holds for matroids of rank at most $3$ [Cha95]. -/
theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)
    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  interval_cases n
  · exact ⟨B, hB, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · exact rota_basis_conjecture_rank_one M (by simpa using hr) B hB
  · exact rota_rank2 M (by simpa using hr) B hB hdisj
  · exact rota_rank3 M (by simpa using hr) B hB hdisj


end RotaBasisConjecture
