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

open scoped BigOperators Matrix

namespace OpenQuantumProblem4

/-- A finite real vector is a probability vector if its entries are nonnegative and sum to `1`. -/
def IsProbabilityVector {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The Kronecker (tensor) product of two vectors. -/
def tensorProd {ι κ : Type*} (p : ι → ℝ) (r : κ → ℝ) : ι × κ → ℝ :=
  fun x => p x.1 * r x.2

/-- Majorization of finite real vectors via the Hardy–Littlewood–Pólya characterization:
`p ≺ q` iff `p = D *ᵥ q` for some doubly stochastic matrix `D`. -/
def Majorized {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) : Prop :=
  ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ q = p

/-- Catalytic majorization (trumping): `p ≺_T q` iff there exists a finite probability vector
`r : Fin c → ℝ` such that `p ⊗ r ≺ q ⊗ r`. -/
def CatalyticallyMajorized {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) : Prop :=
  ∃ (c : ℕ) (r : Fin c → ℝ), IsProbabilityVector r ∧ Majorized (tensorProd p r) (tensorProd q r)

/-- Two vectors on the same index type agree up to permutation of coordinates. -/
def IsPermEquivalent {ι : Type*} (p q : ι → ℝ) : Prop :=
  ∃ σ : Equiv.Perm ι, p = q ∘ σ

/-- Klimesh's one-parameter family of additive strictly Schur-convex functionals $f_r(p)$
([arXiv:0709.3680](https://arxiv.org/abs/0709.3680), Theorem 2), defined on strictly positive
probability vectors `p : Fin d → ℝ`:
- $f_r(p) = \ln \sum_i p_i^r$ for $r > 1$ or $r < 0$,
- $f_1(p) = \sum_i p_i \ln p_i$ (negative Shannon entropy),
- $f_r(p) = -\ln \sum_i p_i^r$ for $0 < r < 1$,
- $f_0(p) = -\frac{1}{d} \sum_i \ln p_i$ (normalized negative Burg entropy).

Up to positive scaling and sign conventions, these correspond to the classical Rényi entropies
(for $r \ne 0$) together with the log-product functional at $r = 0$. -/
noncomputable def klimeshFn {d : ℕ} (r : ℝ) (p : Fin d → ℝ) : ℝ :=
  if 1 < r then
    Real.log (∑ i, p i ^ r)
  else if r = 1 then
    ∑ i, p i * Real.log (p i)
  else if 0 < r then
    -Real.log (∑ i, p i ^ r)
  else if r = 0 then
    -(∑ i, Real.log (p i)) / (d : ℝ)
  else
    Real.log (∑ i, p i ^ r)

/-- Extended-real extension of Klimesh's functional `klimeshFn` to probability vectors that may
contain zero entries: for `r > 0` zero entries contribute `0` (as $0^r = 0$ and $0 \ln 0 = 0$),
while for `r ≤ 0` any zero entry sends the value to `⊤` (`+∞`). -/
noncomputable def klimeshFnEReal {d : ℕ} (r : ℝ) (p : Fin d → ℝ) : EReal :=
  if 0 < r then
    (klimeshFn r p : EReal)
  else if ∃ i, p i = 0 then
    ⊤
  else
    (klimeshFn r p : EReal)

/-! ## Section 1: Basic Majorization and Permutation Utilities -/

private lemma isProbabilityVector_nonempty {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : IsProbabilityVector p) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hp.2
  simp at this

private lemma isProbabilityVector_exists_pos {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : IsProbabilityVector p) : ∃ i : ι, 0 < p i := by
  by_contra h
  push Not at h
  have hzero : ∀ i, p i = 0 := fun i => le_antisymm (h i) (hp.1 i)
  have := hp.2
  simp [hzero] at this

private lemma isProbabilityVector_le_one {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : IsProbabilityVector p) (i : ι) : p i ≤ 1 := by
  calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
    _ = 1 := hp.2

private lemma isProbabilityVector_tensorProd {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {r : κ → ℝ} (hp : IsProbabilityVector p) (hr : IsProbabilityVector r) :
    IsProbabilityVector (tensorProd p r) := by
  refine ⟨fun x => mul_nonneg (hp.1 x.1) (hr.1 x.2), ?_⟩
  simp only [tensorProd, Fintype.sum_prod_type, ← Finset.mul_sum, hr.2, mul_one, hp.2]

private lemma majorized_refl {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    Majorized p p :=
  ⟨1, one_mem _, Matrix.one_mulVec p⟩

private lemma majorized_trans {ι : Type*} [Fintype ι] [DecidableEq ι] {p q s : ι → ℝ}
    (hpq : Majorized p q) (hqs : Majorized q s) : Majorized p s := by
  rcases hpq with ⟨D₁, hD₁, h₁⟩
  rcases hqs with ⟨D₂, hD₂, h₂⟩
  exact ⟨D₁ * D₂, mul_mem hD₁ hD₂, by rw [← Matrix.mulVec_mulVec, h₂, h₁]⟩

private lemma majorized_of_isPermEquivalent {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι → ℝ}
    (h : IsPermEquivalent p q) : Majorized p q := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ.permMatrix ℝ, permMatrix_mem_doublyStochastic, Matrix.permMatrix_mulVec σ⟩

private lemma catalyticallyMajorized_of_majorized {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (h : Majorized p q) : CatalyticallyMajorized p q := by
  rcases h with ⟨D, hD, hDq⟩
  refine ⟨1, fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩, ?_⟩
  let e : ι ≃ ι × Fin 1 := (Equiv.prodUnique ι (Fin 1)).symm
  refine ⟨D.reindex e e, reindex_mem_doublyStochastic hD, ?_⟩
  ext ⟨i, j⟩
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  have hrow := congr_fun hDq i
  simpa [e, tensorProd, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type] using hrow

private lemma catalyticallyMajorized_refl {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    CatalyticallyMajorized p p :=
  catalyticallyMajorized_of_majorized (majorized_refl p)

private lemma majorized_uniform {d : ℕ} {q : Fin d → ℝ} (hq : IsProbabilityVector q) :
    Majorized (fun _ : Fin d => (1 : ℝ) / (d : ℝ)) q := by
  have hd_pos_nat : 0 < d := by
    have hne := isProbabilityVector_nonempty hq
    simpa using Fintype.card_pos_iff.mpr hne
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun _ _ => (1 : ℝ) / (d : ℝ)
  refine ⟨D, ?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ => by simp only [D, Matrix.of_apply]; positivity, fun _ => ?_, fun _ => ?_⟩
    · simp [D, hd_pos.ne']
    · simp [D, hd_pos.ne']
  · ext i
    simp [D, Matrix.mulVec, dotProduct, ← Finset.mul_sum, hq.2]

private lemma isPermEquivalent_symm {ι : Type*} {a b : ι → ℝ} (h : IsPermEquivalent a b) :
    IsPermEquivalent b a := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ.symm, by ext i; simp⟩

private lemma isPermEquivalent_iff_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) :
    IsPermEquivalent a b ↔
      ∀ v : ℝ, (Finset.univ.filter fun i => a i = v).card =
        (Finset.univ.filter fun i => b i = v).card := by
  constructor
  · rintro ⟨σ, rfl⟩ v
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp [hj]
  · intro hcard
    have hfiber : ∀ v : ℝ, {i : ι // a i = v} ≃ {i : ι // b i = v} := fun v =>
      Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcard v)
    let σ : Equiv.Perm ι :=
      (Equiv.sigmaFiberEquiv a).symm.trans
        ((Equiv.sigmaCongrRight hfiber).trans (Equiv.sigmaFiberEquiv b))
    refine ⟨σ, ?_⟩
    ext i
    have hsymm : (Equiv.sigmaFiberEquiv a).symm i = ⟨a i, ⟨i, rfl⟩⟩ := rfl
    simp only [Function.comp_apply, σ, Equiv.trans_apply, hsymm,
      Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
    exact (hfiber (a i) ⟨i, rfl⟩).2.symm

private lemma isPermEquivalent_of_sum_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (hpow : ∀ k : ℕ, ∑ i, a i ^ k = ∑ i, b i ^ k) :
    IsPermEquivalent a b := by
  have hpoly : ∀ P : Polynomial ℝ, ∑ i, P.eval (a i) = ∑ i, P.eval (b i) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, Finset.sum_add_distrib, hp, hq]
    | monomial n c =>
      simp only [Polynomial.eval_monomial, ← Finset.mul_sum, hpow n]
  rw [isPermEquivalent_iff_card_eq]
  intro v
  let S : Finset ℝ := (Finset.univ.image a ∪ Finset.univ.image b).erase v
  let P : Polynomial ℝ := ∏ u ∈ S, (Polynomial.X - Polynomial.C u)
  have hPv : P.eval v ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hu).symm
  have hsum_eval : ∀ (f : ι → ℝ),
      (∀ i, f i = v ∨ f i ∈ S) →
      ∑ i, P.eval (f i) = ((Finset.univ.filter fun i => f i = v).card : ℝ) * P.eval v := by
    intro f hf
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => f i = v)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ f i = v), P.eval (f i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : f i ≠ v := (Finset.mem_filter.mp hi).2
      have hmem : f i ∈ S := (hf i).resolve_left hne
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero hmem (sub_self _)
    rw [hzero, add_zero]
    calc ∑ i ∈ Finset.univ.filter (fun i => f i = v), P.eval (f i)
        = ∑ _i ∈ Finset.univ.filter (fun i => f i = v), P.eval v :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = ((Finset.univ.filter fun i => f i = v).card : ℝ) * P.eval v := by simp
  have ha_mem : ∀ i, a i = v ∨ a i ∈ S := fun i => by
    by_cases h : a i = v
    · exact Or.inl h
    · exact Or.inr (Finset.mem_erase.mpr ⟨h, Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩)
  have hb_mem : ∀ i, b i = v ∨ b i ∈ S := fun i => by
    by_cases h : b i = v
    · exact Or.inl h
    · exact Or.inr (Finset.mem_erase.mpr ⟨h, Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))⟩)
  have heq := hpoly P
  rw [hsum_eval a ha_mem, hsum_eval b hb_mem] at heq
  exact Nat.cast_injective (mul_right_cancel₀ hPv heq)

private lemma not_isPermEquivalent_tensorProd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {p q : ι → ℝ} {r : κ → ℝ}
    (hneq : ¬ IsPermEquivalent p q) (hr : IsProbabilityVector r) :
    ¬ IsPermEquivalent (tensorProd p r) (tensorProd q r) := by
  intro hperm
  apply hneq
  apply isPermEquivalent_of_sum_pow_eq
  intro k
  cases k with
  | zero => simp
  | succ m =>
    rcases hperm with ⟨σ, hσ⟩
    have hsum : ∑ x : ι × κ, (tensorProd p r x) ^ (m + 1) =
        ∑ x : ι × κ, (tensorProd q r x) ^ (m + 1) := by
      calc ∑ x : ι × κ, (tensorProd p r x) ^ (m + 1)
          = ∑ x : ι × κ, (tensorProd q r (σ x)) ^ (m + 1) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [congr_fun hσ x]
            rfl
        _ = ∑ x : ι × κ, (tensorProd q r x) ^ (m + 1) :=
            Equiv.sum_comp σ (fun x => (tensorProd q r x) ^ (m + 1))
    simp only [tensorProd, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    obtain ⟨j₀, hj₀⟩ := isProbabilityVector_exists_pos hr
    have hr_pos : 0 < ∑ j : κ, r j ^ (m + 1) :=
      lt_of_lt_of_le (pow_pos hj₀ _)
        (Finset.single_le_sum (fun j _ => pow_nonneg (hr.1 j) _) (Finset.mem_univ j₀))
    exact mul_right_cancel₀ hr_pos.ne' hsum

private lemma card_zero_le_of_majorized {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (h : Majorized a b) :
    (Finset.univ.filter fun i => a i = 0).card ≤ (Finset.univ.filter fun i => b i = 0).card := by
  rcases h with ⟨D, hD, hDb⟩
  have hD0 : ∀ i j, a i = 0 → b j ≠ 0 → D i j = 0 := by
    intro i j hai hbj
    have hrow : ∑ k, D i k * b k = 0 := by
      have := congr_fun hDb i
      simpa [Matrix.mulVec, dotProduct, hai] using this
    have hterm : D i j * b j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (nonneg_of_mem_doublyStochastic hD) (hb k)).mp
        hrow j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_right hbj
  let Za := Finset.univ.filter fun i => a i = 0
  let Zb := Finset.univ.filter fun i => b i = 0
  have hle : (Za.card : ℝ) ≤ (Zb.card : ℝ) := by
    calc (Za.card : ℝ)
        = ∑ i ∈ Za, (1 : ℝ) := by simp
      _ = ∑ i ∈ Za, ∑ j, D i j := Finset.sum_congr rfl fun i _ => (sum_row_of_mem_doublyStochastic hD i).symm
      _ = ∑ i ∈ Za, ∑ j ∈ Zb, D i j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.sum_subset (Finset.subset_univ Zb)]
          intro j _ hj
          have hbj : b j ≠ 0 := by simpa [Zb] using hj
          exact hD0 i j (Finset.mem_filter.mp hi).2 hbj
      _ = ∑ j ∈ Zb, ∑ i ∈ Za, D i j := Finset.sum_comm
      _ ≤ ∑ j ∈ Zb, ∑ i, D i j := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun i => nonneg_of_mem_doublyStochastic hD
      _ = ∑ j ∈ Zb, (1 : ℝ) := Finset.sum_congr rfl fun j _ => sum_col_of_mem_doublyStochastic hD j
      _ = (Zb.card : ℝ) := by simp
  exact Nat.cast_le.mp hle

private lemma pos_of_catalyticallyMajorized_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hq_pos : ∀ i, 0 < q i) (hcat : CatalyticallyMajorized p q) : ∀ i, 0 < p i := by
  rcases hcat with ⟨c, r, hr, hmaj⟩
  have hcard := card_zero_le_of_majorized
    (fun x : ι × Fin c => mul_nonneg (hq.1 x.1) (hr.1 x.2)) hmaj
  obtain ⟨j₀, hj₀⟩ := isProbabilityVector_exists_pos hr
  by_contra h
  push Not at h
  obtain ⟨i₀, hi₀⟩ := h
  have hi₀_eq : p i₀ = 0 := le_antisymm hi₀ (hp.1 i₀)
  have hsub : (Finset.univ.filter fun x : ι × Fin c => tensorProd q r x = 0) ⊂
      (Finset.univ.filter fun x : ι × Fin c => tensorProd p r x = 0) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro ⟨i, j⟩ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tensorProd, mul_eq_zero] at hx ⊢
      exact Or.inr (hx.resolve_left (hq_pos i).ne')
    · intro heq
      have hmem : (i₀, j₀) ∈ Finset.univ.filter fun x : ι × Fin c => tensorProd p r x = 0 := by
        simp [tensorProd, hi₀_eq]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tensorProd, mul_eq_zero] at hmem
      rcases hmem with hq0 | hr0
      · exact (hq_pos i₀).ne' hq0
      · exact hj₀.ne' hr0
  exact not_lt_of_ge hcard (Finset.card_lt_card hsub)

private lemma exists_pos_catalyst {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hq_pos : ∀ i, 0 < q i) (hcat : CatalyticallyMajorized p q) :
    ∃ (c : ℕ) (r : Fin c → ℝ), IsProbabilityVector r ∧ (∀ j, 0 < r j) ∧
      Majorized (tensorProd p r) (tensorProd q r) := by
  have _hp_pos := pos_of_catalyticallyMajorized_pos hp hq hq_pos hcat
  rcases hcat with ⟨c, r, hr, D, hD, hDq⟩
  let S := {j : Fin c // 0 < r j}
  let c' := Fintype.card S
  let e : Fin c' ≃ S := (Fintype.equivFin S).symm
  let r' : Fin c' → ℝ := fun k => r (e k).1
  have hr'_pos : ∀ k, 0 < r' k := fun k => (e k).2
  have hsum_pos_filter : ∀ (f : Fin c → ℝ),
      ∑ k : Fin c', f (e k).1 = ∑ j ∈ Finset.univ.filter (fun j : Fin c => 0 < r j), f j := by
    intro f
    calc ∑ k : Fin c', f (e k).1
        = ∑ s : S, f s.1 := Equiv.sum_comp e (fun s : S => f s.1)
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin c => 0 < r j), f j :=
          (Finset.sum_subtype (Finset.univ.filter fun j : Fin c => 0 < r j)
            (fun j => by simp) f).symm
  have hr'_sum : ∑ k, r' k = 1 := by
    rw [show (∑ k, r' k) = ∑ k : Fin c', r (e k).1 from rfl, hsum_pos_filter r]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin c => 0 < r j), r j
        = ∑ j : Fin c, r j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hle : r j ≤ 0 := by simpa using hj
          exact le_antisymm hle (hr.1 j)
      _ = 1 := hr.2
  have hD_off : ∀ (i i' : ι) (j : Fin c) (k : Fin c'), r j = 0 → D (i, j) (i', (e k).1) = 0 := by
    intro i i' j k hrj
    have hrow : ∑ y : ι × Fin c, D (i, j) y * (q y.1 * r y.2) = 0 := by
      have := congr_fun hDq (i, j)
      simpa [Matrix.mulVec, dotProduct, tensorProd, hrj] using this
    have hterm : D (i, j) (i', (e k).1) * (q i' * r (e k).1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        mul_nonneg (nonneg_of_mem_doublyStochastic hD) (mul_nonneg (hq.1 y.1) (hr.1 y.2))).mp
        hrow (i', (e k).1) (Finset.mem_univ _)
    exact (mul_eq_zero.mp hterm).resolve_right (mul_pos (hq_pos i') (e k).2).ne'
  let D' : Matrix (ι × Fin c') (ι × Fin c') ℝ :=
    Matrix.of fun x y => D (x.1, (e x.2).1) (y.1, (e y.2).1)
  have hD'_col : ∀ y : ι × Fin c', ∑ x : ι × Fin c', D' x y = 1 := by
    intro ⟨i', k'⟩
    calc ∑ x : ι × Fin c', D' x (i', k')
        = ∑ i : ι, ∑ k : Fin c', D (i, (e k).1) (i', (e k').1) := by
          simpa [D'] using Fintype.sum_prod_type (fun x : ι × Fin c' => D' x (i', k'))
      _ = ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j : Fin c => 0 < r j), D (i, j) (i', (e k').1) :=
          Finset.sum_congr rfl fun i _ => hsum_pos_filter (fun j => D (i, j) (i', (e k').1))
      _ = ∑ i : ι, ∑ j : Fin c, D (i, j) (i', (e k').1) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hrj : r j = 0 := le_antisymm (by simpa using hj) (hr.1 j)
          exact hD_off i i' j k' hrj
      _ = ∑ x : ι × Fin c, D x (i', (e k').1) :=
          (Fintype.sum_prod_type (fun x : ι × Fin c => D x (i', (e k').1))).symm
      _ = 1 := sum_col_of_mem_doublyStochastic hD (i', (e k').1)
  have hD'_row_le : ∀ x : ι × Fin c', ∑ y : ι × Fin c', D' x y ≤ 1 := by
    intro ⟨i, k⟩
    calc ∑ y : ι × Fin c', D' (i, k) y
        = ∑ i' : ι, ∑ k' : Fin c', D (i, (e k).1) (i', (e k').1) := by
          simpa [D'] using Fintype.sum_prod_type (fun y : ι × Fin c' => D' (i, k) y)
      _ = ∑ i' : ι, ∑ j ∈ Finset.univ.filter (fun j : Fin c => 0 < r j), D (i, (e k).1) (i', j) :=
          Finset.sum_congr rfl fun i' _ => hsum_pos_filter (fun j => D (i, (e k).1) (i', j))
      _ ≤ ∑ i' : ι, ∑ j : Fin c, D (i, (e k).1) (i', j) := by
          refine Finset.sum_le_sum fun i' _ => ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun j => nonneg_of_mem_doublyStochastic hD
      _ = ∑ y : ι × Fin c, D (i, (e k).1) y :=
          (Fintype.sum_prod_type (fun y : ι × Fin c => D (i, (e k).1) y)).symm
      _ = 1 := sum_row_of_mem_doublyStochastic hD (i, (e k).1)
  have hD'_row : ∀ x : ι × Fin c', ∑ y : ι × Fin c', D' x y = 1 := by
    have hsum_eq : ∑ x : ι × Fin c', ∑ y : ι × Fin c', D' x y =
        ∑ _x : ι × Fin c', (1 : ℝ) := by
      rw [Finset.sum_comm (f := fun x y => D' x y)]
      exact Finset.sum_congr rfl fun y _ => hD'_col y
    have htot : ∑ x : ι × Fin c', (1 - ∑ y : ι × Fin c', D' x y) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    intro x
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sub_nonneg.mpr (hD'_row_le z)).mp
      htot x (Finset.mem_univ x)
    linarith
  refine ⟨c', r', ⟨fun k => (hr'_pos k).le, hr'_sum⟩, hr'_pos, D', ?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun x y => nonneg_of_mem_doublyStochastic hD, hD'_row, hD'_col⟩
  · ext ⟨i, k⟩
    have hrow := congr_fun hDq (i, (e k).1)
    simp only [D', Matrix.mulVec, dotProduct, Matrix.of_apply, tensorProd, r'] at hrow ⊢
    rw [← hrow]
    calc ∑ y : ι × Fin c', D (i, (e k).1) (y.1, (e y.2).1) * (q y.1 * r (e y.2).1)
        = ∑ i' : ι, ∑ k' : Fin c', D (i, (e k).1) (i', (e k').1) * (q i' * r (e k').1) :=
          Fintype.sum_prod_type _
      _ = ∑ i' : ι, ∑ j ∈ Finset.univ.filter (fun j : Fin c => 0 < r j),
            D (i, (e k).1) (i', j) * (q i' * r j) :=
          Finset.sum_congr rfl fun i' _ =>
            hsum_pos_filter (fun j => D (i, (e k).1) (i', j) * (q i' * r j))
      _ = ∑ i' : ι, ∑ j : Fin c, D (i, (e k).1) (i', j) * (q i' * r j) := by
          refine Finset.sum_congr rfl fun i' _ => Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hrj : r j = 0 := le_antisymm (by simpa using hj) (hr.1 j)
          simp [hrj]
      _ = ∑ y : ι × Fin c, D (i, (e k).1) y * (q y.1 * r y.2) :=
          (Fintype.sum_prod_type (fun y : ι × Fin c => D (i, (e k).1) y * (q y.1 * r y.2))).symm

/-! ## Section 2: Hardy–Littlewood–Pólya Characterization -/

private lemma isCompact_doublyStochastic (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
  let box : Set (Matrix ι ι ℝ) := {M : Matrix ι ι ℝ | ∀ i j, M i j ∈ Set.Icc (0 : ℝ) 1}
  have hbox : IsCompact box :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have hsub : (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) ⊆ box := by
    intro M hM i j
    exact ⟨nonneg_of_mem_doublyStochastic hM, le_one_of_mem_doublyStochastic hM⟩
  have hclosed : IsClosed (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
    have heq : (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) =
        (⋂ i, ⋂ j, {M : Matrix ι ι ℝ | 0 ≤ M i j}) ∩
        ((⋂ i, {M : Matrix ι ι ℝ | ∑ j, M i j = 1}) ∩
        (⋂ j, {M : Matrix ι ι ℝ | ∑ i, M i j = 1})) := by
      ext M
      simp [mem_doublyStochastic_iff_sum]
    rw [heq]
    have hentry : ∀ i j : ι, Continuous (fun M : Matrix ι ι ℝ => M i j) :=
      fun i j => continuous_id.matrix_elem i j
    refine (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (hentry i j)).inter
      ((isClosed_iInter fun i => isClosed_eq
        (continuous_finsetSum _ fun j _ => hentry i j)
        continuous_const).inter
      (isClosed_iInter fun j => isClosed_eq
        (continuous_finsetSum _ fun i _ => hentry i j)
        continuous_const))
  exact hbox.of_isClosed_subset hclosed hsub

private lemma abel_summation {m : ℕ} (a x : Fin (m + 1) → ℝ) :
    ∑ k : Fin (m + 1), a k * x k =
      a 0 * (∑ k : Fin (m + 1), x k) +
        ∑ j : Fin m, (a j.succ - a j.castSucc) *
          (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => j.succ ≤ k), x k) := by
  have htel : ∀ k : Fin (m + 1),
      a k = a 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.succ ≤ k),
        (a j.succ - a j.castSucc) := by
    intro k
    refine Fin.induction ?_ ?_ k
    · simp
    · intro i hi
      have hset : (Finset.univ.filter fun j : Fin m => j.succ ≤ i.succ) =
          insert i (Finset.univ.filter fun j : Fin m => j.succ ≤ i.castSucc) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin m => j.succ ≤ i.castSucc) := by
        simp [Fin.le_def]
      rw [hset, Finset.sum_insert hnot]
      linarith
  calc ∑ k : Fin (m + 1), a k * x k
      = ∑ k : Fin (m + 1), (a 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.succ ≤ k),
          (a j.succ - a j.castSucc)) * x k :=
        Finset.sum_congr rfl fun k _ => by rw [htel k]
    _ = ∑ k : Fin (m + 1), a 0 * x k +
        ∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.succ ≤ k),
          (a j.succ - a j.castSucc) * x k := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    _ = a 0 * (∑ k : Fin (m + 1), x k) +
        ∑ j : Fin m, (a j.succ - a j.castSucc) *
          (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => j.succ ≤ k), x k) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

private lemma majorized_iff_hinge {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) :
    Majorized p q ↔
      (∑ i, p i = ∑ i, q i) ∧ ∀ t : ℝ, ∑ i, max (p i - t) 0 ≤ ∑ i, max (q i - t) 0 := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    refine ⟨?_, fun t => ?_⟩
    · calc ∑ i, (D *ᵥ q) i
          = ∑ i, ∑ j, D i j * q j := rfl
        _ = ∑ j, (∑ i, D i j) * q j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ j, q j := by simp [sum_col_of_mem_doublyStochastic hD]
    · have hrow : ∀ i, max ((D *ᵥ q) i - t) 0 ≤ ∑ j, D i j * max (q j - t) 0 := by
        intro i
        refine max_le ?_ (Finset.sum_nonneg fun j _ =>
          mul_nonneg (nonneg_of_mem_doublyStochastic hD) (le_max_right _ _))
        have h1 : (D *ᵥ q) i - t = ∑ j, D i j * (q j - t) := by
          simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            sum_row_of_mem_doublyStochastic hD i, one_mul]
        rw [h1]
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (nonneg_of_mem_doublyStochastic hD)
      calc ∑ i, max ((D *ᵥ q) i - t) 0
          ≤ ∑ i, ∑ j, D i j * max (q j - t) 0 := Finset.sum_le_sum fun i _ => hrow i
        _ = ∑ j, (∑ i, D i j) * max (q j - t) 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ j, max (q j - t) 0 := by simp [sum_col_of_mem_doublyStochastic hD]
  · rintro ⟨hsum, hhinge⟩
    by_contra hp_not
    let K : Set (ι → ℝ) :=
      (fun D : Matrix ι ι ℝ => D *ᵥ q) '' (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ))
    have hpK : p ∉ K := by
      rintro ⟨D, hD, hDq⟩
      exact hp_not ⟨D, hD, hDq⟩
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩ a b ha hb hab
      refine ⟨a • D₁ + b • D₂, convex_doublyStochastic hD₁ hD₂ ha hb hab, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcont : Continuous (fun D : Matrix ι ι ℝ => D *ᵥ q) :=
      continuous_pi fun i => continuous_finsetSum _ fun j _ =>
        (continuous_id.matrix_elem i j).mul continuous_const
    have hK_closed : IsClosed K := ((isCompact_doublyStochastic ι).image hcont).isClosed
    obtain ⟨f, u, hfK, hfp⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hpK
    let c : ι → ℝ := fun i => f (Pi.single i 1)
    have hf_eq : ∀ v : ι → ℝ, f v = ∑ i, c i * v i := by
      intro v
      have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
    rcases (⟨Fintype.card ι, (Fintype.equivFin ι).symm⟩ : Σ n : ℕ, Fin n ≃ ι) with ⟨n, e⟩
    let σc : Equiv.Perm (Fin n) := Tuple.sort (c ∘ e)
    let σq : Equiv.Perm (Fin n) := Tuple.sort (q ∘ e)
    let c' : Fin n → ℝ := c ∘ e ∘ σc
    let p' : Fin n → ℝ := p ∘ e ∘ σc
    let q' : Fin n → ℝ := q ∘ e ∘ σq
    have hc'_mono : Monotone c' := Tuple.monotone_sort (c ∘ e)
    have hq'_mono : Monotone q' := Tuple.monotone_sort (q ∘ e)
    let τ : Equiv.Perm ι := e.symm.trans (σc.symm.trans (σq.trans e))
    have hqτ_mem : q ∘ τ ∈ K :=
      ⟨τ.permMatrix ℝ, permMatrix_mem_doublyStochastic, Matrix.permMatrix_mulVec τ⟩
    have hstrict : ∑ k : Fin n, c' k * q' k < ∑ k : Fin n, c' k * p' k := by
      have h1 : f (q ∘ τ) < f p := lt_trans (hfK _ hqτ_mem) hfp
      rw [hf_eq (q ∘ τ), hf_eq p] at h1
      have hlhs : ∑ i, c i * (q ∘ τ) i = ∑ k : Fin n, c' k * q' k := by
        rw [← Equiv.sum_comp (σc.trans e)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [c', q', τ]
      have hrhs : ∑ i, c i * p i = ∑ k : Fin n, c' k * p' k := by
        rw [← Equiv.sum_comp (σc.trans e)]
        rfl
      linarith
    cases n with
    | zero =>
      simp at hstrict
    | succ m =>
      have hsum' : ∑ k : Fin (m + 1), p' k = ∑ k : Fin (m + 1), q' k := by
        calc ∑ k, p' k = ∑ i, p i := Equiv.sum_comp (σc.trans e) p
          _ = ∑ i, q i := hsum
          _ = ∑ k, q' k := (Equiv.sum_comp (σq.trans e) q).symm
      have htail : ∀ j : Fin m,
          ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => j.succ ≤ k), p' k ≤
            ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => j.succ ≤ k), q' k := by
        intro j
        let t := q' j.succ
        let S := Finset.univ.filter (fun k : Fin (m + 1) => j.succ ≤ k)
        have hq_hinge : ∑ k : Fin (m + 1), max (q' k - t) 0 =
            ∑ k ∈ S, (q' k - t) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (m + 1) => j.succ ≤ k)]
          have h1 : ∑ k ∈ S, max (q' k - t) 0 = ∑ k ∈ S, (q' k - t) :=
            Finset.sum_congr rfl fun k hk =>
              max_eq_left (sub_nonneg.mpr (hq'_mono (Finset.mem_filter.mp hk).2))
          have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ j.succ ≤ k),
              max (q' k - t) 0 = 0 :=
            Finset.sum_eq_zero fun k hk =>
              max_eq_right (sub_nonpos.mpr (hq'_mono (le_of_not_ge (Finset.mem_filter.mp hk).2)))
          rw [h1, h2, add_zero]
        have hp_hinge : ∑ k ∈ S, (p' k - t) ≤ ∑ k : Fin (m + 1), max (p' k - t) 0 := by
          calc ∑ k ∈ S, (p' k - t)
              ≤ ∑ k ∈ S, max (p' k - t) 0 := Finset.sum_le_sum fun k _ => le_max_left _ _
            _ ≤ ∑ k : Fin (m + 1), max (p' k - t) 0 :=
                Finset.sum_le_univ_sum_of_nonneg fun k => le_max_right _ _
        have hcmp : ∑ k : Fin (m + 1), max (p' k - t) 0 ≤ ∑ k : Fin (m + 1), max (q' k - t) 0 := by
          have hp_eq : ∑ k : Fin (m + 1), max (p' k - t) 0 = ∑ i, max (p i - t) 0 :=
            Equiv.sum_comp (σc.trans e) (fun i => max (p i - t) 0)
          have hq_eq : ∑ k : Fin (m + 1), max (q' k - t) 0 = ∑ i, max (q i - t) 0 :=
            Equiv.sum_comp (σq.trans e) (fun i => max (q i - t) 0)
          rw [hp_eq, hq_eq]
          exact hhinge t
        have hle : ∑ k ∈ S, (p' k - t) ≤ ∑ k ∈ S, (q' k - t) :=
          le_trans hp_hinge (hq_hinge ▸ hcmp)
        simp only [Finset.sum_sub_distrib] at hle
        linarith
      have hle_dot : ∑ k : Fin (m + 1), c' k * p' k ≤ ∑ k : Fin (m + 1), c' k * q' k := by
        rw [abel_summation c' p', abel_summation c' q', hsum']
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        exact mul_le_mul_of_nonneg_left (htail j)
          (sub_nonneg.mpr (hc'_mono (Fin.castSucc_le_succ j)))
      linarith

private lemma majorized_iff_exp_hinge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    Majorized p q ↔
      ∀ x : ℝ, ∑ i, max (Real.exp x * p i - 1) 0 ≤ ∑ i, max (Real.exp x * q i - 1) 0 := by
  rw [majorized_iff_hinge]
  constructor
  · rintro ⟨_, hhinge⟩ x
    have hexp : 0 < Real.exp x := Real.exp_pos x
    have hmul := mul_le_mul_of_nonneg_left (hhinge (Real.exp (-x))) hexp.le
    have hscale : ∀ (v : ι → ℝ),
        Real.exp x * ∑ i, max (v i - Real.exp (-x)) 0 = ∑ i, max (Real.exp x * v i - 1) 0 := by
      intro v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_max_of_nonneg _ _ hexp.le, mul_zero, mul_sub, Real.exp_neg, mul_inv_cancel₀ hexp.ne']
    simpa [hscale] using hmul
  · intro hexp_h
    refine ⟨hp.2.trans hq.2.symm, fun t => ?_⟩
    by_cases ht : 0 < t
    · have h := hexp_h (-Real.log t)
      have htinv : Real.exp (-Real.log t) = t⁻¹ := by rw [Real.exp_neg, Real.exp_log ht]
      have hmul := mul_le_mul_of_nonneg_left h ht.le
      have hscale : ∀ (v : ι → ℝ),
          t * ∑ i, max (Real.exp (-Real.log t) * v i - 1) 0 = ∑ i, max (v i - t) 0 := by
        intro v
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [htinv, mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub, mul_one, ← mul_assoc,
          mul_inv_cancel₀ ht.ne', one_mul]
      simpa [hscale] using hmul
    · push Not at ht
      have h1 : ∑ i, max (p i - t) 0 = ∑ i, (p i - t) :=
        Finset.sum_congr rfl fun i _ => max_eq_left (by linarith [hp.1 i])
      have h2 : ∑ i, max (q i - t) 0 = ∑ i, (q i - t) :=
        Finset.sum_congr rfl fun i _ => max_eq_left (by linarith [hq.1 i])
      rw [h1, h2]
      simp [Finset.sum_sub_distrib, hp.2, hq.2]

/-! ## Section 3: Strict Schur-Convexity and Necessity -/

private lemma strictConvexOn_rpow_neg {r : ℝ} (hr : r < 0) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x => x ^ r) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hxy_pos : 0 < a * x + b * y := add_pos (mul_pos ha hx) (mul_pos hb hy)
  have hlog : a * Real.log x + b * Real.log y < Real.log (a * x + b * y) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  have hmul : r * Real.log (a * x + b * y) < a * (r * Real.log x) + b * (r * Real.log y) := by
    have := mul_lt_mul_of_neg_left hlog hr
    linarith
  have hexp_lt : Real.exp (r * Real.log (a * x + b * y)) <
      Real.exp (a * (r * Real.log x) + b * (r * Real.log y)) := Real.exp_lt_exp.mpr hmul
  have hexp_conv : Real.exp (a * (r * Real.log x) + b * (r * Real.log y)) ≤
      a * Real.exp (r * Real.log x) + b * Real.exp (r * Real.log y) := by
    simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
  have h1 : (a * x + b * y) ^ r = Real.exp (r * Real.log (a * x + b * y)) := by
    rw [Real.rpow_def_of_pos hxy_pos, mul_comm]
  have h2 : x ^ r = Real.exp (r * Real.log x) := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
  have h3 : y ^ r = Real.exp (r * Real.log y) := by
    rw [Real.rpow_def_of_pos hy, mul_comm]
  simpa [smul_eq_mul, h1, h2, h3] using lt_of_lt_of_le hexp_lt hexp_conv

private lemma sum_le_of_majorized_convexOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ) {a b : ι → ℝ}
    (hb : ∀ i, b i ∈ s) (hmaj : Majorized a b) :
    ∑ i, φ (a i) ≤ ∑ i, φ (b i) := by
  rcases hmaj with ⟨D, hD, rfl⟩
  calc ∑ i, φ ((D *ᵥ b) i)
      ≤ ∑ i, ∑ j, D i j * φ (b j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hj := hφ.map_sum_le (t := Finset.univ) (w := fun j => D i j) (p := b)
          (fun j _ => nonneg_of_mem_doublyStochastic hD)
          (sum_row_of_mem_doublyStochastic hD i)
          (fun j _ => hb j)
        simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hj
    _ = ∑ j, (∑ i, D i j) * φ (b j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j, φ (b j) := by simp [sum_col_of_mem_doublyStochastic hD]

private lemma sum_lt_of_majorized_strictConvexOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ) {a b : ι → ℝ}
    (hb : ∀ i, b i ∈ s) (hmaj : Majorized a b) (hneq : ¬ IsPermEquivalent a b) :
    ∑ i, φ (a i) < ∑ i, φ (b i) := by
  have hle := sum_le_of_majorized_convexOn hφ.convexOn hb hmaj
  refine lt_of_le_of_ne hle fun heq => hneq ?_
  rcases hmaj with ⟨D, hD, hDb⟩
  have hrow_le : ∀ i, φ (a i) ≤ ∑ j, D i j * φ (b j) := by
    intro i
    have hj := hφ.convexOn.map_sum_le (t := Finset.univ) (w := fun j => D i j) (p := b)
      (fun j _ => nonneg_of_mem_doublyStochastic hD)
      (sum_row_of_mem_doublyStochastic hD i)
      (fun j _ => hb j)
    rw [← congr_fun hDb i]
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hj
  have hsum_diff : ∑ i, ((∑ j, D i j * φ (b j)) - φ (a i)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have h1 : ∑ j, ∑ i, D i j * φ (b j) = ∑ j, φ (b j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hD j, one_mul]
    rw [h1, heq, sub_self]
  have hrow_eq : ∀ i, φ (∑ j, D i j • b j) = ∑ j, D i j • φ (b j) := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.mpr (hrow_le k)).mp
      hsum_diff i (Finset.mem_univ i)
    have hbi : ∑ j, D i j • b j = a i := by
      simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using congr_fun hDb i
    rw [hbi]
    simpa [smul_eq_mul] using (sub_eq_zero.mp h0).symm
  have hD_eq : ∀ i j, D i j ≠ 0 → b j = a i := by
    intro i j hij
    have hconst := (hφ.map_sum_eq_iff_of_nonneg
      (fun k _ => nonneg_of_mem_doublyStochastic hD)
      (sum_row_of_mem_doublyStochastic hD i)
      (fun k _ => hb k)).mp (hrow_eq i)
    have hrow : a i = ∑ k, D i k * b k := (congr_fun hDb i).symm
    rw [hrow]
    calc b j = (∑ k, D i k) * b j := by rw [sum_row_of_mem_doublyStochastic hD i, one_mul]
      _ = ∑ k, D i k * b j := Finset.sum_mul _ _ _
      _ = ∑ k, D i k * b k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hik : D i k = 0
          · simp [hik]
          · rw [hconst (Finset.mem_univ j) hij (Finset.mem_univ k) hik]
  have hcard_le : ∀ v : ℝ, (Finset.univ.filter fun i => a i = v).card ≤
      (Finset.univ.filter fun j => b j = v).card := by
    intro v
    let Av := Finset.univ.filter fun i => a i = v
    let Bv := Finset.univ.filter fun j => b j = v
    have hleR : (Av.card : ℝ) ≤ (Bv.card : ℝ) := by
      calc (Av.card : ℝ)
          = ∑ i ∈ Av, (1 : ℝ) := by simp
        _ = ∑ i ∈ Av, ∑ j, D i j := Finset.sum_congr rfl fun i _ => (sum_row_of_mem_doublyStochastic hD i).symm
        _ = ∑ i ∈ Av, ∑ j ∈ Bv, D i j := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.sum_subset (Finset.subset_univ Bv)]
            intro j _ hj
            by_contra hnz
            have hb_eq : b j = v := (hD_eq i j hnz).trans (Finset.mem_filter.mp hi).2
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb_eq⟩)
        _ = ∑ j ∈ Bv, ∑ i ∈ Av, D i j := Finset.sum_comm
        _ ≤ ∑ j ∈ Bv, ∑ i, D i j := Finset.sum_le_sum fun j _ =>
            Finset.sum_le_univ_sum_of_nonneg fun i => nonneg_of_mem_doublyStochastic hD
        _ = ∑ j ∈ Bv, (1 : ℝ) := Finset.sum_congr rfl fun j _ => sum_col_of_mem_doublyStochastic hD j
        _ = (Bv.card : ℝ) := by simp
    exact Nat.cast_le.mp hleR
  rw [isPermEquivalent_iff_card_eq]
  let V : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
  have hsum_a : ∑ v ∈ V, (Finset.univ.filter fun i => a i = v).card = Fintype.card ι := by
    have hmaps : ∀ i ∈ (Finset.univ : Finset ι), a i ∈ V :=
      fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hsum_b : ∑ v ∈ V, (Finset.univ.filter fun j => b j = v).card = Fintype.card ι := by
    have hmaps : ∀ j ∈ (Finset.univ : Finset ι), b j ∈ V :=
      fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j))
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hsum_eq : ∑ v ∈ V, ((Finset.univ.filter fun j => b j = v).card -
      (Finset.univ.filter fun i => a i = v).card) = 0 := by
    have hsub_nat : ∑ v ∈ V, ((Finset.univ.filter fun j => b j = v).card -
        (Finset.univ.filter fun i => a i = v).card) +
        ∑ v ∈ V, (Finset.univ.filter fun i => a i = v).card =
        ∑ v ∈ V, (Finset.univ.filter fun j => b j = v).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hcard_le v)
    omega
  intro v
  by_cases hv : v ∈ V
  · have h0 := (Finset.sum_eq_zero_iff.mp hsum_eq) v hv
    have hle := hcard_le v
    omega
  · have ha0 : Finset.univ.filter (fun i => a i = v) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      exact hv (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))
    have hb0 : Finset.univ.filter (fun j => b j = v) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      exact hv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩))
    rw [ha0, hb0]

private lemma mul_mul_log_mul (a b : ℝ) :
    (a * b) * Real.log (a * b) = a * Real.log a * b + a * (b * Real.log b) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · rw [Real.log_mul ha hb]
      ring

private lemma sum_rpow_pos_of_prob {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : IsProbabilityVector p) {r : ℝ} : 0 < ∑ i, p i ^ r := by
  obtain ⟨i₀, hi₀⟩ := isProbabilityVector_exists_pos hp
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀ r)
    (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp.1 i) r) (Finset.mem_univ i₀))

private lemma klimeshFn_le_of_catalyticallyMajorized_pos_r {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hcat : CatalyticallyMajorized p q) {r : ℝ} (hr : 0 < r) :
    klimeshFn r p ≤ klimeshFn r q := by
  rcases hcat with ⟨c, r_cat, hr_cat, hmaj⟩
  have hrc_pos : 0 < ∑ j : Fin c, r_cat j ^ r := sum_rpow_pos_of_prob hr_cat
  have hp_rpow : 0 < ∑ i : Fin d, p i ^ r := sum_rpow_pos_of_prob hp
  have hq_rpow : 0 < ∑ i : Fin d, q i ^ r := sum_rpow_pos_of_prob hq
  have hfactor : ∀ (v : Fin d → ℝ), (∀ i, 0 ≤ v i) →
      ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) ^ r = (∑ i, v i ^ r) * (∑ j, r_cat j ^ r) := by
    intro v hv
    calc ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) ^ r
        = ∑ i : Fin d, ∑ j : Fin c, (v i * r_cat j) ^ r := Fintype.sum_prod_type _
      _ = ∑ i : Fin d, ∑ j : Fin c, v i ^ r * r_cat j ^ r :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Real.mul_rpow (hv i) (hr_cat.1 j)
      _ = (∑ i, v i ^ r) * (∑ j, r_cat j ^ r) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
  unfold klimeshFn
  by_cases h1 : 1 < r
  · simp only [h1, ↓reduceIte]
    have hle := sum_le_of_majorized_convexOn (strictConvexOn_rpow h1).convexOn
      (fun x : Fin d × Fin c => mul_nonneg (hq.1 x.1) (hr_cat.1 x.2)) hmaj
    dsimp only [tensorProd] at hle
    rw [hfactor p hp.1, hfactor q hq.1] at hle
    exact Real.log_le_log hp_rpow (le_of_mul_le_mul_right hle hrc_pos)
  · simp only [h1, ↓reduceIte]
    by_cases h1eq : r = 1
    · simp only [h1eq, ↓reduceIte]
      have hle := sum_le_of_majorized_convexOn Real.strictConvexOn_mul_log.convexOn
        (fun x : Fin d × Fin c => mul_nonneg (hq.1 x.1) (hr_cat.1 x.2)) hmaj
      dsimp only [tensorProd] at hle
      have hshannon : ∀ (v : Fin d → ℝ), IsProbabilityVector v →
          ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) * Real.log (v x.1 * r_cat x.2) =
            (∑ i, v i * Real.log (v i)) + (∑ j, r_cat j * Real.log (r_cat j)) := by
        intro v hv
        calc ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) * Real.log (v x.1 * r_cat x.2)
            = ∑ i : Fin d, ∑ j : Fin c,
                (v i * Real.log (v i) * r_cat j + v i * (r_cat j * Real.log (r_cat j))) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                mul_mul_log_mul (v i) (r_cat j)
          _ = (∑ i, v i * Real.log (v i)) * (∑ j, r_cat j) +
              (∑ i, v i) * (∑ j, r_cat j * Real.log (r_cat j)) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = (∑ i, v i * Real.log (v i)) + (∑ j, r_cat j * Real.log (r_cat j)) := by
              rw [hr_cat.2, hv.2, mul_one, one_mul]
      rw [hshannon p hp, hshannon q hq] at hle
      linarith
    · simp only [h1eq, hr, ↓reduceIte]
      have hr1 : r < 1 := lt_of_le_of_ne (le_of_not_gt h1) h1eq
      have hle := sum_le_of_majorized_convexOn (Real.strictConcaveOn_rpow hr hr1).neg.convexOn
        (fun x : Fin d × Fin c => mul_nonneg (hq.1 x.1) (hr_cat.1 x.2)) hmaj
      dsimp only [Pi.neg_apply, tensorProd] at hle
      simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at hle
      rw [hfactor p hp.1, hfactor q hq.1] at hle
      exact neg_le_neg (Real.log_le_log hq_rpow (le_of_mul_le_mul_right hle hrc_pos))

private lemma klimeshFn_lt_of_catalyticallyMajorized_pos_r {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hneq : ¬ IsPermEquivalent p q) (hcat : CatalyticallyMajorized p q) {r : ℝ} (hr : 0 < r) :
    klimeshFn r p < klimeshFn r q := by
  rcases hcat with ⟨c, r_cat, hr_cat, hmaj⟩
  have hneq_t := not_isPermEquivalent_tensorProd hneq hr_cat
  have hrc_pos : 0 < ∑ j : Fin c, r_cat j ^ r := sum_rpow_pos_of_prob hr_cat
  have hp_rpow : 0 < ∑ i : Fin d, p i ^ r := sum_rpow_pos_of_prob hp
  have hq_rpow : 0 < ∑ i : Fin d, q i ^ r := sum_rpow_pos_of_prob hq
  have hfactor : ∀ (v : Fin d → ℝ), (∀ i, 0 ≤ v i) →
      ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) ^ r = (∑ i, v i ^ r) * (∑ j, r_cat j ^ r) := by
    intro v hv
    calc ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) ^ r
        = ∑ i : Fin d, ∑ j : Fin c, (v i * r_cat j) ^ r := Fintype.sum_prod_type _
      _ = ∑ i : Fin d, ∑ j : Fin c, v i ^ r * r_cat j ^ r :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Real.mul_rpow (hv i) (hr_cat.1 j)
      _ = (∑ i, v i ^ r) * (∑ j, r_cat j ^ r) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
  unfold klimeshFn
  by_cases h1 : 1 < r
  · simp only [h1, ↓reduceIte]
    have hlt := sum_lt_of_majorized_strictConvexOn (strictConvexOn_rpow h1)
      (fun x : Fin d × Fin c => mul_nonneg (hq.1 x.1) (hr_cat.1 x.2)) hmaj hneq_t
    dsimp only [tensorProd] at hlt
    rw [hfactor p hp.1, hfactor q hq.1] at hlt
    exact Real.log_lt_log hp_rpow (lt_of_mul_lt_mul_right hlt hrc_pos.le)
  · simp only [h1, ↓reduceIte]
    by_cases h1eq : r = 1
    · simp only [h1eq, ↓reduceIte]
      have hlt := sum_lt_of_majorized_strictConvexOn Real.strictConvexOn_mul_log
        (fun x : Fin d × Fin c => mul_nonneg (hq.1 x.1) (hr_cat.1 x.2)) hmaj hneq_t
      dsimp only [tensorProd] at hlt
      have hshannon : ∀ (v : Fin d → ℝ), IsProbabilityVector v →
          ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) * Real.log (v x.1 * r_cat x.2) =
            (∑ i, v i * Real.log (v i)) + (∑ j, r_cat j * Real.log (r_cat j)) := by
        intro v hv
        calc ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) * Real.log (v x.1 * r_cat x.2)
            = ∑ i : Fin d, ∑ j : Fin c,
                (v i * Real.log (v i) * r_cat j + v i * (r_cat j * Real.log (r_cat j))) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                mul_mul_log_mul (v i) (r_cat j)
          _ = (∑ i, v i * Real.log (v i)) * (∑ j, r_cat j) +
              (∑ i, v i) * (∑ j, r_cat j * Real.log (r_cat j)) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = (∑ i, v i * Real.log (v i)) + (∑ j, r_cat j * Real.log (r_cat j)) := by
              rw [hr_cat.2, hv.2, mul_one, one_mul]
      rw [hshannon p hp, hshannon q hq] at hlt
      linarith
    · simp only [h1eq, hr, ↓reduceIte]
      have hr1 : r < 1 := lt_of_le_of_ne (le_of_not_gt h1) h1eq
      have hlt := sum_lt_of_majorized_strictConvexOn (Real.strictConcaveOn_rpow hr hr1).neg
        (fun x : Fin d × Fin c => mul_nonneg (hq.1 x.1) (hr_cat.1 x.2)) hmaj hneq_t
      dsimp only [Pi.neg_apply, tensorProd] at hlt
      simp only [Finset.sum_neg_distrib, neg_lt_neg_iff] at hlt
      rw [hfactor p hp.1, hfactor q hq.1] at hlt
      exact neg_lt_neg (Real.log_lt_log hq_rpow (lt_of_mul_lt_mul_right hlt hrc_pos.le))

private lemma klimeshFn_le_of_catalyticallyMajorized_nonpos_r {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hq_pos : ∀ i, 0 < q i) (hcat : CatalyticallyMajorized p q) {r : ℝ} (hr : r ≤ 0) :
    klimeshFn r p ≤ klimeshFn r q := by
  have hp_pos := pos_of_catalyticallyMajorized_pos hp hq hq_pos hcat
  obtain ⟨c, r_cat, hr_cat, hr_pos, hmaj⟩ := exists_pos_catalyst hp hq hq_pos hcat
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (by simpa using Fintype.card_pos_iff.mpr (isProbabilityVector_nonempty hp))
  have hc_pos : (0 : ℝ) < (c : ℝ) :=
    Nat.cast_pos.mpr (by simpa using Fintype.card_pos_iff.mpr (isProbabilityVector_nonempty hr_cat))
  unfold klimeshFn
  have hnot1 : ¬ 1 < r := by linarith
  have hne1 : r ≠ 1 := by linarith
  have hnot0 : ¬ 0 < r := by linarith
  simp only [hnot1, hne1, hnot0, ↓reduceIte]
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    have hle := sum_le_of_majorized_convexOn strictConcaveOn_log_Ioi.neg.convexOn
      (fun x : Fin d × Fin c => mul_pos (hq_pos x.1) (hr_pos x.2)) hmaj
    dsimp only [Pi.neg_apply, tensorProd] at hle
    have hexpand : ∀ (v : Fin d → ℝ), (∀ i, 0 < v i) →
        ∑ x : Fin d × Fin c, -Real.log (v x.1 * r_cat x.2) =
          -(c : ℝ) * (∑ i, Real.log (v i)) - (d : ℝ) * (∑ j, Real.log (r_cat j)) := by
      intro v hv
      calc ∑ x : Fin d × Fin c, -Real.log (v x.1 * r_cat x.2)
          = ∑ i : Fin d, ∑ j : Fin c, -(Real.log (v i) + Real.log (r_cat j)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Real.log_mul (hv i).ne' (hr_pos j).ne']
        _ = -(c : ℝ) * (∑ i, Real.log (v i)) - (d : ℝ) * (∑ j, Real.log (r_cat j)) := by
            simp only [neg_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
            ring
    rw [hexpand p hp_pos, hexpand q hq_pos] at hle
    have hsum_le : -(∑ i, Real.log (p i)) ≤ -(∑ i, Real.log (q i)) := by nlinarith
    exact div_le_div_of_nonneg_right hsum_le hd_pos.le
  · simp only [hr0, ↓reduceIte]
    have hr_neg : r < 0 := lt_of_le_of_ne hr hr0
    have hle := sum_le_of_majorized_convexOn (strictConvexOn_rpow_neg hr_neg).convexOn
      (fun x : Fin d × Fin c => mul_pos (hq_pos x.1) (hr_pos x.2)) hmaj
    dsimp only [tensorProd] at hle
    have hfactor : ∀ (v : Fin d → ℝ), (∀ i, 0 < v i) →
        ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) ^ r = (∑ i, v i ^ r) * (∑ j, r_cat j ^ r) := by
      intro v hv
      calc ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) ^ r
          = ∑ i : Fin d, ∑ j : Fin c, (v i * r_cat j) ^ r := Fintype.sum_prod_type _
        _ = ∑ i : Fin d, ∑ j : Fin c, v i ^ r * r_cat j ^ r :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Real.mul_rpow (hv i).le (hr_pos j).le
        _ = (∑ i, v i ^ r) * (∑ j, r_cat j ^ r) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor p hp_pos, hfactor q hq_pos] at hle
    obtain ⟨j₀, _⟩ := isProbabilityVector_exists_pos hr_cat
    have hrc_pos : 0 < ∑ j : Fin c, r_cat j ^ r :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (hr_pos j₀) r)
        (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hr_pos j).le r) (Finset.mem_univ j₀))
    obtain ⟨i₀, _⟩ := isProbabilityVector_exists_pos hp
    have hp_rpow : 0 < ∑ i : Fin d, p i ^ r :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (hp_pos i₀) r)
        (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_pos i).le r) (Finset.mem_univ i₀))
    exact Real.log_le_log hp_rpow (le_of_mul_le_mul_right hle hrc_pos)

private lemma klimeshFn_lt_of_catalyticallyMajorized_nonpos_r {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hq_pos : ∀ i, 0 < q i) (hneq : ¬ IsPermEquivalent p q)
    (hcat : CatalyticallyMajorized p q) {r : ℝ} (hr : r ≤ 0) :
    klimeshFn r p < klimeshFn r q := by
  have hp_pos := pos_of_catalyticallyMajorized_pos hp hq hq_pos hcat
  obtain ⟨c, r_cat, hr_cat, hr_pos, hmaj⟩ := exists_pos_catalyst hp hq hq_pos hcat
  have hneq_t := not_isPermEquivalent_tensorProd hneq hr_cat
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (by simpa using Fintype.card_pos_iff.mpr (isProbabilityVector_nonempty hp))
  have hc_pos : (0 : ℝ) < (c : ℝ) :=
    Nat.cast_pos.mpr (by simpa using Fintype.card_pos_iff.mpr (isProbabilityVector_nonempty hr_cat))
  unfold klimeshFn
  have hnot1 : ¬ 1 < r := by linarith
  have hne1 : r ≠ 1 := by linarith
  have hnot0 : ¬ 0 < r := by linarith
  simp only [hnot1, hne1, hnot0, ↓reduceIte]
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    have hlt := sum_lt_of_majorized_strictConvexOn strictConcaveOn_log_Ioi.neg
      (fun x : Fin d × Fin c => mul_pos (hq_pos x.1) (hr_pos x.2)) hmaj hneq_t
    dsimp only [Pi.neg_apply, tensorProd] at hlt
    have hexpand : ∀ (v : Fin d → ℝ), (∀ i, 0 < v i) →
        ∑ x : Fin d × Fin c, -Real.log (v x.1 * r_cat x.2) =
          -(c : ℝ) * (∑ i, Real.log (v i)) - (d : ℝ) * (∑ j, Real.log (r_cat j)) := by
      intro v hv
      calc ∑ x : Fin d × Fin c, -Real.log (v x.1 * r_cat x.2)
          = ∑ i : Fin d, ∑ j : Fin c, -(Real.log (v i) + Real.log (r_cat j)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Real.log_mul (hv i).ne' (hr_pos j).ne']
        _ = -(c : ℝ) * (∑ i, Real.log (v i)) - (d : ℝ) * (∑ j, Real.log (r_cat j)) := by
            simp only [neg_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
            ring
    rw [hexpand p hp_pos, hexpand q hq_pos] at hlt
    have hsum_lt : -(∑ i, Real.log (p i)) < -(∑ i, Real.log (q i)) := by nlinarith
    exact div_lt_div_of_pos_right hsum_lt hd_pos
  · simp only [hr0, ↓reduceIte]
    have hr_neg : r < 0 := lt_of_le_of_ne hr hr0
    have hlt := sum_lt_of_majorized_strictConvexOn (strictConvexOn_rpow_neg hr_neg)
      (fun x : Fin d × Fin c => mul_pos (hq_pos x.1) (hr_pos x.2)) hmaj hneq_t
    dsimp only [tensorProd] at hlt
    have hfactor : ∀ (v : Fin d → ℝ), (∀ i, 0 < v i) →
        ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) ^ r = (∑ i, v i ^ r) * (∑ j, r_cat j ^ r) := by
      intro v hv
      calc ∑ x : Fin d × Fin c, (v x.1 * r_cat x.2) ^ r
          = ∑ i : Fin d, ∑ j : Fin c, (v i * r_cat j) ^ r := Fintype.sum_prod_type _
        _ = ∑ i : Fin d, ∑ j : Fin c, v i ^ r * r_cat j ^ r :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Real.mul_rpow (hv i).le (hr_pos j).le
        _ = (∑ i, v i ^ r) * (∑ j, r_cat j ^ r) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor p hp_pos, hfactor q hq_pos] at hlt
    obtain ⟨j₀, _⟩ := isProbabilityVector_exists_pos hr_cat
    have hrc_pos : 0 < ∑ j : Fin c, r_cat j ^ r :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (hr_pos j₀) r)
        (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hr_pos j).le r) (Finset.mem_univ j₀))
    obtain ⟨i₀, _⟩ := isProbabilityVector_exists_pos hp
    have hp_rpow : 0 < ∑ i : Fin d, p i ^ r :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (hp_pos i₀) r)
        (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_pos i).le r) (Finset.mem_univ i₀))
    exact Real.log_lt_log hp_rpow (lt_of_mul_lt_mul_right hlt hrc_pos.le)

private lemma klimeshFnEReal_le_of_catalyticallyMajorized {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hcat : CatalyticallyMajorized p q) (r : ℝ) :
    klimeshFnEReal r p ≤ klimeshFnEReal r q := by
  unfold klimeshFnEReal
  by_cases hr : 0 < r
  · simp only [hr, ↓reduceIte]
    exact EReal.coe_le_coe_iff.mpr (klimeshFn_le_of_catalyticallyMajorized_pos_r hp hq hcat hr)
  · simp only [hr, ↓reduceIte]
    by_cases hqz : ∃ i, q i = 0
    · simp only [hqz, ↓reduceIte]
      exact le_top
    · simp only [hqz, ↓reduceIte]
      have hq_pos : ∀ i, 0 < q i := fun i =>
        lt_of_le_of_ne (hq.1 i) (fun h => hqz ⟨i, h.symm⟩)
      have hp_pos := pos_of_catalyticallyMajorized_pos hp hq hq_pos hcat
      have hpz : ¬ ∃ i, p i = 0 := fun ⟨i, hi⟩ => (hp_pos i).ne' hi
      simp only [hpz, ↓reduceIte]
      exact EReal.coe_le_coe_iff.mpr
        (klimeshFn_le_of_catalyticallyMajorized_nonpos_r hp hq hq_pos hcat (le_of_not_gt hr))

private lemma klimeshFnEReal_lt_of_catalyticallyMajorized {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hzero : ¬ ((∃ i, p i = 0) ∧ (∃ i, q i = 0)))
    (hneq : ¬ IsPermEquivalent p q) (hcat : CatalyticallyMajorized p q) (r : ℝ) :
    klimeshFnEReal r p < klimeshFnEReal r q := by
  unfold klimeshFnEReal
  by_cases hr : 0 < r
  · simp only [hr, ↓reduceIte]
    exact EReal.coe_lt_coe_iff.mpr
      (klimeshFn_lt_of_catalyticallyMajorized_pos_r hp hq hneq hcat hr)
  · simp only [hr, ↓reduceIte]
    by_cases hqz : ∃ i, q i = 0
    · simp only [hqz, ↓reduceIte]
      have hpz : ¬ ∃ i, p i = 0 := fun hpz => hzero ⟨hpz, hqz⟩
      simp only [hpz, ↓reduceIte]
      exact EReal.coe_lt_top _
    · simp only [hqz, ↓reduceIte]
      have hq_pos : ∀ i, 0 < q i := fun i =>
        lt_of_le_of_ne (hq.1 i) (fun h => hqz ⟨i, h.symm⟩)
      have hp_pos := pos_of_catalyticallyMajorized_pos hp hq hq_pos hcat
      have hpz : ¬ ∃ i, p i = 0 := fun ⟨i, hi⟩ => (hp_pos i).ne' hi
      simp only [hpz, ↓reduceIte]
      exact EReal.coe_lt_coe_iff.mpr
        (klimeshFn_lt_of_catalyticallyMajorized_nonpos_r hp hq hq_pos hneq hcat (le_of_not_gt hr))

/-! ## Section 4: Gaussian Convolution Discretization and Catalytic Builder -/

private noncomputable def hingeDiff {d : ℕ} (p q : Fin d → ℝ) (x : ℝ) : ℝ :=
  ∑ i, max (Real.exp x * p i - 1) 0 - ∑ i, max (Real.exp x * q i - 1) 0

private lemma continuous_hingeDiff {d : ℕ} (p q : Fin d → ℝ) : Continuous (hingeDiff p q) := by
  unfold hingeDiff
  refine (continuous_finsetSum _ fun i _ => ?_).sub (continuous_finsetSum _ fun i _ => ?_)
  · exact ((Real.continuous_exp.mul continuous_const).sub continuous_const).max continuous_const
  · exact ((Real.continuous_exp.mul continuous_const).sub continuous_const).max continuous_const

private lemma hingeDiff_eq_zero_of_nonpos {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) {x : ℝ} (hx : x ≤ 0) :
    hingeDiff p q x = 0 := by
  unfold hingeDiff
  have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
  have h1 : ∀ i, max (Real.exp x * p i - 1) 0 = 0 := fun i =>
    max_eq_right (by nlinarith [hp.1 i, isProbabilityVector_le_one hp i, Real.exp_pos x])
  have h2 : ∀ i, max (Real.exp x * q i - 1) 0 = 0 := fun i =>
    max_eq_right (by nlinarith [hq.1 i, isProbabilityVector_le_one hq i, Real.exp_pos x])
  simp [h1, h2]

private lemma hingeDiff_const_right {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ x ≥ B₀,
      hingeDiff p q x =
        ((Finset.univ.filter fun i => p i = 0).card : ℝ) -
          ((Finset.univ.filter fun i => q i = 0).card : ℝ) := by
  let Mp : ℝ := ∑ i : Fin d, if 0 < p i then (p i)⁻¹ else 0
  let Mq : ℝ := ∑ i : Fin d, if 0 < q i then (q i)⁻¹ else 0
  let M : ℝ := max 1 (Mp + Mq)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMp_nonneg : 0 ≤ Mp := Finset.sum_nonneg fun i _ => by
    split_ifs with h
    · positivity
    · exact le_rfl
  have hMq_nonneg : 0 ≤ Mq := Finset.sum_nonneg fun i _ => by
    split_ifs with h
    · positivity
    · exact le_rfl
  refine ⟨Real.log M, Real.log_nonneg hM1, fun x hx => ?_⟩
  have hexp_ge : M ≤ Real.exp x := by
    calc M = Real.exp (Real.log M) := (Real.exp_log (lt_of_lt_of_le zero_lt_one hM1)).symm
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hx
  have hsum_v : ∀ (v : Fin d → ℝ), IsProbabilityVector v →
      (∀ i, 0 < v i → (v i)⁻¹ ≤ Real.exp x) →
      ∑ i, max (Real.exp x * v i - 1) 0 =
        Real.exp x - (d : ℝ) + ((Finset.univ.filter fun i => v i = 0).card : ℝ) := by
    intro v hv hinv
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => v i = 0)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i => v i = 0), max (Real.exp x * v i - 1) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hvi : v i = 0 := (Finset.mem_filter.mp hi).2
      simp [hvi]
    have hpos_sum : ∑ i ∈ Finset.univ.filter (fun i => ¬ v i = 0), max (Real.exp x * v i - 1) 0 =
        ∑ i ∈ Finset.univ.filter (fun i => ¬ v i = 0), (Real.exp x * v i - 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hvi : 0 < v i := lt_of_le_of_ne (hv.1 i) (Ne.symm (Finset.mem_filter.mp hi).2)
      have hge1 : 1 ≤ Real.exp x * v i := by
        have := mul_le_mul_of_nonneg_right (hinv i hvi) hvi.le
        rwa [inv_mul_cancel₀ hvi.ne'] at this
      exact max_eq_left (sub_nonneg.mpr hge1)
    rw [hz, zero_add, hpos_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hv_sum : ∑ i ∈ Finset.univ.filter (fun i => ¬ v i = 0), v i = 1 := by
      rw [← hv.2]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simpa using hi
    have hcard_add : ((Finset.univ.filter fun i => v i = 0).card : ℝ) +
        ((Finset.univ.filter fun i => ¬ v i = 0).card : ℝ) = (d : ℝ) := by
      have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun i => v i = 0) (f := fun _ => (1 : ℝ))
      simpa using h1
    rw [hv_sum, mul_one]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hp_inv : ∀ i, 0 < p i → (p i)⁻¹ ≤ Real.exp x := by
    intro i hi
    have h1 : (p i)⁻¹ ≤ Mp := by
      have hterm : (if 0 < p i then (p i)⁻¹ else 0) ≤ Mp :=
        Finset.single_le_sum (f := fun j : Fin d => if 0 < p j then (p j)⁻¹ else 0)
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
      simpa [hi] using hterm
    linarith [le_max_right 1 (Mp + Mq)]
  have hq_inv : ∀ i, 0 < q i → (q i)⁻¹ ≤ Real.exp x := by
    intro i hi
    have h1 : (q i)⁻¹ ≤ Mq := by
      have hterm : (if 0 < q i then (q i)⁻¹ else 0) ≤ Mq :=
        Finset.single_le_sum (f := fun j : Fin d => if 0 < q j then (q j)⁻¹ else 0)
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
      simpa [hi] using hterm
    linarith [le_max_right 1 (Mp + Mq)]
  unfold hingeDiff
  rw [hsum_v p hp hp_inv, hsum_v q hq hq_inv]
  ring

private lemma abs_exp_sub_exp_le {B u v : ℝ} (hu : u ≤ B) (hv : v ≤ B) :
    |Real.exp u - Real.exp v| ≤ Real.exp B * |u - v| := by
  have haux : ∀ a b : ℝ, a ≤ b → b ≤ B → Real.exp b - Real.exp a ≤ Real.exp B * (b - a) := by
    intro a b hab hb
    have h1 : 1 - Real.exp (a - b) ≤ b - a := by
      linarith [Real.add_one_le_exp (a - b)]
    have h2 : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    rw [h2]
    calc Real.exp b * (1 - Real.exp (a - b))
        ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le
      _ ≤ Real.exp B * (b - a) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab)
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact haux u v huv hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact haux v u hvu hu

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  constructor
  · have h1 : b - a ≤ |a - b| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 : max b 0 ≤ max a 0 + |a - b| :=
      max_le (by linarith [le_max_left a 0]) (by linarith [le_max_right a 0, abs_nonneg (a - b)])
    linarith
  · have h1 : a - b ≤ |a - b| := le_abs_self _
    have h2 : max a 0 ≤ max b 0 + |a - b| :=
      max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0, abs_nonneg (a - b)])
    linarith

private lemma hingeDiff_bounded_and_lipschitz {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    ∃ G Cg : ℝ, 0 ≤ G ∧ 0 ≤ Cg ∧
      (∀ x, |hingeDiff p q x| ≤ G) ∧
      (∀ x y, |hingeDiff p q x - hingeDiff p q y| ≤ Cg * |x - y|) := by
  obtain ⟨B₀, hB₀_nonneg, hB₀⟩ := hingeDiff_const_right hp hq
  let clamp : ℝ → ℝ := fun x => max 0 (min B₀ x)
  have hclamp_mem : ∀ x, 0 ≤ clamp x ∧ clamp x ≤ B₀ := fun x =>
    ⟨le_max_left _ _, max_le hB₀_nonneg (min_le_left _ _)⟩
  have hclamp_eq : ∀ x, hingeDiff p q x = hingeDiff p q (clamp x) := by
    intro x
    by_cases hx0 : x ≤ 0
    · have hc : clamp x = 0 := by
        simp only [clamp, min_eq_right (le_trans hx0 hB₀_nonneg), max_eq_left hx0]
      rw [hc, hingeDiff_eq_zero_of_nonpos hp hq hx0, hingeDiff_eq_zero_of_nonpos hp hq le_rfl]
    · push Not at hx0
      by_cases hxB : B₀ ≤ x
      · have hc : clamp x = B₀ := by
          simp only [clamp, min_eq_left hxB, max_eq_right hB₀_nonneg]
        rw [hc, hB₀ x hxB, hB₀ B₀ le_rfl]
      · push Not at hxB
        have hc : clamp x = x := by
          simp only [clamp, min_eq_right hxB.le, max_eq_right hx0.le]
        rw [hc]
  have hclamp_lip : ∀ x y, |clamp x - clamp y| ≤ |x - y| := by
    intro x y
    have hmin : |min B₀ x - min B₀ y| ≤ |x - y| := by
      rw [abs_le]
      constructor
      · have h1 : y - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
        have h2 : min B₀ y ≤ min B₀ x + |x - y| := by
          rcases le_total B₀ x with hBx | hxB
          · rw [min_eq_left hBx]; linarith [min_le_left B₀ y, abs_nonneg (x - y)]
          · rw [min_eq_right hxB]; linarith [min_le_right B₀ y]
        linarith
      · have h1 : x - y ≤ |x - y| := le_abs_self _
        have h2 : min B₀ x ≤ min B₀ y + |x - y| := by
          rcases le_total B₀ y with hBy | hyB
          · rw [min_eq_left hBy]; linarith [min_le_left B₀ x, abs_nonneg (x - y)]
          · rw [min_eq_right hyB]; linarith [min_le_right B₀ x]
        linarith
    have hmax : |max 0 (min B₀ x) - max 0 (min B₀ y)| ≤ |min B₀ x - min B₀ y| := by
      simpa [max_comm] using abs_max_zero_sub_le (min B₀ x) (min B₀ y)
    exact le_trans hmax hmin
  have hlip : ∀ x y, |hingeDiff p q x - hingeDiff p q y| ≤ (2 * Real.exp B₀) * |x - y| := by
    intro x y
    rw [hclamp_eq x, hclamp_eq y]
    set u := clamp x
    set v := clamp y
    have hu : u ≤ B₀ := (hclamp_mem x).2
    have hv : v ≤ B₀ := (hclamp_mem y).2
    have hsum_lip : ∀ (w : Fin d → ℝ), IsProbabilityVector w →
        |(∑ i, max (Real.exp u * w i - 1) 0) - (∑ i, max (Real.exp v * w i - 1) 0)| ≤
          Real.exp B₀ * |u - v| := by
      intro w hw
      rw [← Finset.sum_sub_distrib]
      calc |∑ i, (max (Real.exp u * w i - 1) 0 - max (Real.exp v * w i - 1) 0)|
          ≤ ∑ i, |max (Real.exp u * w i - 1) 0 - max (Real.exp v * w i - 1) 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |(Real.exp u * w i - 1) - (Real.exp v * w i - 1)| :=
            Finset.sum_le_sum fun i _ => abs_max_zero_sub_le _ _
        _ = ∑ i, |Real.exp u - Real.exp v| * w i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show (Real.exp u * w i - 1) - (Real.exp v * w i - 1) = (Real.exp u - Real.exp v) * w i by ring,
              abs_mul, abs_of_nonneg (hw.1 i)]
        _ = |Real.exp u - Real.exp v| := by rw [← Finset.mul_sum, hw.2, mul_one]
        _ ≤ Real.exp B₀ * |u - v| := abs_exp_sub_exp_le hu hv
    have hdiff_eq : hingeDiff p q u - hingeDiff p q v =
        ((∑ i, max (Real.exp u * p i - 1) 0) - (∑ i, max (Real.exp v * p i - 1) 0)) -
        ((∑ i, max (Real.exp u * q i - 1) 0) - (∑ i, max (Real.exp v * q i - 1) 0)) := by
      unfold hingeDiff; ring
    rw [hdiff_eq]
    calc |((∑ i, max (Real.exp u * p i - 1) 0) - (∑ i, max (Real.exp v * p i - 1) 0)) -
          ((∑ i, max (Real.exp u * q i - 1) 0) - (∑ i, max (Real.exp v * q i - 1) 0))|
        ≤ |(∑ i, max (Real.exp u * p i - 1) 0) - (∑ i, max (Real.exp v * p i - 1) 0)| +
          |(∑ i, max (Real.exp u * q i - 1) 0) - (∑ i, max (Real.exp v * q i - 1) 0)| :=
          abs_sub _ _
      _ ≤ Real.exp B₀ * |u - v| + Real.exp B₀ * |u - v| := add_le_add (hsum_lip p hp) (hsum_lip q hq)
      _ = (2 * Real.exp B₀) * |u - v| := by ring
      _ ≤ (2 * Real.exp B₀) * |x - y| :=
          mul_le_mul_of_nonneg_left (hclamp_lip x y) (by positivity)
  refine ⟨2 * Real.exp B₀ * B₀, 2 * Real.exp B₀, by positivity, by positivity, ?_, hlip⟩
  intro x
  rw [hclamp_eq x]
  have h0 : hingeDiff p q 0 = 0 := hingeDiff_eq_zero_of_nonpos hp hq le_rfl
  have h1 := hlip (clamp x) 0
  rw [h0, sub_zero, sub_zero, abs_of_nonneg (hclamp_mem x).1] at h1
  calc |hingeDiff p q (clamp x)| ≤ 2 * Real.exp B₀ * clamp x := h1
    _ ≤ 2 * Real.exp B₀ * B₀ := mul_le_mul_of_nonneg_left (hclamp_mem x).2 (by positivity)

private lemma abs_gauss_sub_gauss_le {σ L y₁ y₂ : ℝ} (hσ : 0 < σ)
    (hy₁ : y₁ ∈ Set.Icc (-L) L) (hy₂ : y₂ ∈ Set.Icc (-L) L) :
    |Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) - Real.exp (-y₂ ^ 2 / (2 * σ ^ 2))| ≤
      (L / σ ^ 2) * |y₁ - y₂| := by
  have hu : -y₁ ^ 2 / (2 * σ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y₁)) (by positivity)
  have hv : -y₂ ^ 2 / (2 * σ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y₂)) (by positivity)
  have h1 := abs_exp_sub_exp_le hu hv
  rw [Real.exp_zero, one_mul] at h1
  have h2 : |-y₁ ^ 2 / (2 * σ ^ 2) - -y₂ ^ 2 / (2 * σ ^ 2)| =
      |y₁ + y₂| * |y₁ - y₂| / (2 * σ ^ 2) := by
    have hident : -y₁ ^ 2 / (2 * σ ^ 2) - -y₂ ^ 2 / (2 * σ ^ 2) =
        -((y₁ + y₂) * (y₁ - y₂)) / (2 * σ ^ 2) := by ring
    rw [hident, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * σ ^ 2)]
  have hsum_abs : |y₁ + y₂| ≤ 2 * L := by
    rw [abs_le]
    constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
  calc |Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) - Real.exp (-y₂ ^ 2 / (2 * σ ^ 2))|
      ≤ |y₁ + y₂| * |y₁ - y₂| / (2 * σ ^ 2) := by rwa [← h2]
    _ ≤ (2 * L) * |y₁ - y₂| / (2 * σ ^ 2) := by gcongr
    _ = (L / σ ^ 2) * |y₁ - y₂| := by field_simp

private lemma riemann_sum_approx_lipschitz {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hf_lip : ∀ y₁ ∈ Set.Icc (-L) L, ∀ y₂ ∈ Set.Icc (-L) L, |f y₁ - f y₂| ≤ C * |y₁ - y₂|)
    (hf_cont : ContinuousOn f (Set.Icc (-L) L)) {N : ℕ} (hN : 0 < N) :
    let h : ℝ := 2 * L / (N : ℝ)
    let y : ℕ → ℝ := fun k => -L + (k : ℝ) * h
    |(∑ k ∈ Finset.range N, h * f (y k)) - ∫ t in (-L)..L, f t| ≤
      4 * L ^ 2 * C / (N : ℝ) := by
  intro h y
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := by positivity
  have hy0 : y 0 = -L := by simp [y]
  have hyN : y N = L := by
    simp only [y, h]
    field_simp [hN_pos.ne']
    ring
  have hy_step : ∀ k : ℕ, y (k + 1) - y k = h := fun k => by
    simp only [y, Nat.cast_add, Nat.cast_one]
    ring
  have hy_mem : ∀ k ≤ N, y k ∈ Set.Icc (-L) L := by
    intro k hk
    have hkR : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    constructor
    · simp only [y]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · simp only [y, h]
      have : (k : ℝ) * (2 * L / (N : ℝ)) ≤ (N : ℝ) * (2 * L / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hkR hh_pos.le
      have hsimp : (N : ℝ) * (2 * L / (N : ℝ)) = 2 * L := by field_simp [hN_pos.ne']
      linarith
  have hint_split : ∑ k ∈ Finset.range N, ∫ t in y k..y (k + 1), f t = ∫ t in (-L)..L, f t := by
    rw [← hy0, ← hyN]
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk => ?_
    have hk_le : k ≤ N := le_of_lt hk
    have hk1_le : k + 1 ≤ N := hk
    have hsub : Set.uIcc (y k) (y (k + 1)) ⊆ Set.Icc (-L) L := by
      rw [Set.uIcc_of_le (by linarith [hy_step k])]
      intro t ht
      exact ⟨le_trans (hy_mem k hk_le).1 ht.1, le_trans ht.2 (hy_mem (k + 1) hk1_le).2⟩
    exact (hf_cont.mono hsub).intervalIntegrable
  rw [← hint_split, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range N, (h * f (y k) - ∫ t in y k..y (k + 1), f t)|
      ≤ ∑ k ∈ Finset.range N, |h * f (y k) - ∫ t in y k..y (k + 1), f t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (C * h ^ 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lt : k < N := Finset.mem_range.mp hk
        have hy_le : y k ≤ y (k + 1) := by linarith [hy_step k]
        have hsub : Set.Icc (y k) (y (k + 1)) ⊆ Set.Icc (-L) L := fun t ht =>
          ⟨le_trans (hy_mem k hk_lt.le).1 ht.1, le_trans ht.2 (hy_mem (k + 1) hk_lt).2⟩
        have hconst : h * f (y k) = ∫ _t in y k..y (k + 1), f (y k) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hy_step k]
        have hf_int : IntervalIntegrable f MeasureTheory.volume (y k) (y (k + 1)) :=
          (hf_cont.mono (by rwa [Set.uIcc_of_le hy_le])).intervalIntegrable
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hf_int]
        calc |∫ t in y k..y (k + 1), (f (y k) - f t)|
            ≤ ∫ t in y k..y (k + 1), |f (y k) - f t| :=
              intervalIntegral.abs_integral_le_integral_abs hy_le
          _ ≤ ∫ _t in y k..y (k + 1), (C * h) := by
              refine intervalIntegral.integral_mono_on hy_le ?_ intervalIntegrable_const ?_
              · exact ((continuousOn_const.sub (hf_cont.mono hsub)).abs).intervalIntegrable_of_Icc hy_le
              · intro t ht
                have hlip := hf_lip (y k) (hy_mem k hk_lt.le) t (hsub ht)
                have hdist : |y k - t| ≤ h := by
                  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
                  linarith [ht.2, hy_step k]
                exact le_trans hlip (mul_le_mul_of_nonneg_left hdist hC)
          _ = C * h ^ 2 := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hy_step k]
              ring
    _ = (N : ℝ) * (C * h ^ 2) := by simp
    _ = 4 * L ^ 2 * C / (N : ℝ) := by
        simp only [h]
        field_simp [hN_pos.ne']
        ring

private lemma catalytic_of_gauss_trunc_neg {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    {A B ε σ L : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hL : 0 < L)
    (hleft : ∀ u ≤ A + ε, hingeDiff p q u ≤ 0)
    (hright : ∀ u ≥ B - ε, hingeDiff p q u ≤ 0)
    (hmid : ∀ x ∈ Set.Icc (A - L + ε) (B + L - ε),
      ∫ y in (-L)..L, hingeDiff p q (x + y) * Real.exp (-y ^ 2 / (2 * σ ^ 2)) < 0) :
    CatalyticallyMajorized p q := by
  have _ := hε
  obtain ⟨G, Cg, hG_nonneg, hCg_nonneg, hG_bound, hCg_lip⟩ := hingeDiff_bounded_and_lipschitz hp hq
  let T : ℝ → ℝ := fun x => ∫ y in (-L)..L, hingeDiff p q (x + y) * Real.exp (-y ^ 2 / (2 * σ ^ 2))
  let K : Set ℝ := Set.Icc (A - L + ε) (B + L - ε)
  have hK_neg : ∃ δ₀ > 0, ∀ x ∈ K, T x ≤ -δ₀ := by
    by_cases hne : A - L + ε ≤ B + L - ε
    · have hT_cont : Continuous T := by
        rw [Metric.continuous_iff]
        intro x₀ η hη
        let C_T : ℝ := 2 * L * Cg + 1
        have hCT_pos : 0 < C_T := by positivity
        refine ⟨η / C_T, div_pos hη hCT_pos, fun x hx => ?_⟩
        rw [Real.dist_eq] at hx ⊢
        have hcont_f : ∀ a : ℝ, Continuous (fun y : ℝ => hingeDiff p q (a + y) * Real.exp (-y ^ 2 / (2 * σ ^ 2))) :=
          fun a => ((continuous_hingeDiff p q).comp (continuous_const.add continuous_id)).mul
            (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))
        have hdiff : T x - T x₀ =
            ∫ y in (-L)..L, (hingeDiff p q (x + y) - hingeDiff p q (x₀ + y)) *
              Real.exp (-y ^ 2 / (2 * σ ^ 2)) := by
          unfold T
          rw [← intervalIntegral.integral_sub ((hcont_f x).intervalIntegrable (-L) L)
            ((hcont_f x₀).intervalIntegrable (-L) L)]
          refine intervalIntegral.integral_congr fun y _ => by ring
        have habs : |T x - T x₀| ≤ (2 * L * Cg) * |x - x₀| := by
          rw [hdiff]
          have hLle : -L ≤ L := by linarith
          calc |∫ y in (-L)..L, (hingeDiff p q (x + y) - hingeDiff p q (x₀ + y)) *
                Real.exp (-y ^ 2 / (2 * σ ^ 2))|
              ≤ ∫ y in (-L)..L, |(hingeDiff p q (x + y) - hingeDiff p q (x₀ + y)) *
                Real.exp (-y ^ 2 / (2 * σ ^ 2))| :=
                intervalIntegral.abs_integral_le_integral_abs hLle
            _ ≤ ∫ _y in (-L)..L, (Cg * |x - x₀|) := by
                refine intervalIntegral.integral_mono_on hLle ?_ intervalIntegrable_const ?_
                · have hcont_sub : Continuous (fun y : ℝ =>
                      |(hingeDiff p q (x + y) - hingeDiff p q (x₀ + y)) *
                        Real.exp (-y ^ 2 / (2 * σ ^ 2))|) :=
                    ((((continuous_hingeDiff p q).comp (continuous_const.add continuous_id)).sub
                      ((continuous_hingeDiff p q).comp (continuous_const.add continuous_id))).mul
                      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))).abs
                  exact hcont_sub.intervalIntegrable (-L) L
                · intro y _
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  have hgauss_le : Real.exp (-y ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) (by positivity))
                  have hlip_xy : |hingeDiff p q (x + y) - hingeDiff p q (x₀ + y)| ≤ Cg * |x - x₀| := by
                    simpa [add_sub_add_right_eq_sub] using hCg_lip (x + y) (x₀ + y)
                  calc |hingeDiff p q (x + y) - hingeDiff p q (x₀ + y)| * Real.exp (-y ^ 2 / (2 * σ ^ 2))
                      ≤ |hingeDiff p q (x + y) - hingeDiff p q (x₀ + y)| * 1 :=
                        mul_le_mul_of_nonneg_left hgauss_le (abs_nonneg _)
                    _ = |hingeDiff p q (x + y) - hingeDiff p q (x₀ + y)| := mul_one _
                    _ ≤ Cg * |x - x₀| := hlip_xy
            _ = (2 * L * Cg) * |x - x₀| := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                ring
        have hlt1 : (2 * L * Cg) * |x - x₀| < C_T * (η / C_T) := by
          have h1 : (2 * L * Cg) * |x - x₀| ≤ C_T * |x - x₀| := by
            have : 2 * L * Cg ≤ C_T := by simp [C_T]
            exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
          exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hx hCT_pos)
        rw [mul_div_cancel₀ _ hCT_pos.ne'] at hlt1
        exact lt_of_le_of_lt habs hlt1
      obtain ⟨x₀, hx₀K, hx₀max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hne) hT_cont.continuousOn
      refine ⟨-T x₀, neg_pos.mpr (hmid x₀ hx₀K), fun x hx => ?_⟩
      have hle_max : T x ≤ T x₀ := hx₀max hx
      linarith
    · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      exfalso
      exact hne (le_trans hx.1 hx.2)
  obtain ⟨δ₀, hδ₀_pos, hT_le⟩ := hK_neg
  let CLip : ℝ := Cg + G * (L / σ ^ 2)
  have hCLip_nonneg : 0 ≤ CLip := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * L ^ 2 * CLip / δ₀)
  let N : ℕ := max 1 N₀
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_bound : 4 * L ^ 2 * CLip / (N : ℝ) < δ₀ / 2 := by
    have hNge : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right 1 N₀)
    have hgt : 8 * L ^ 2 * CLip / δ₀ < (N : ℝ) := lt_of_lt_of_le hN₀ hNge
    rw [div_lt_iff₀ hδ₀_pos] at hgt
    rw [div_lt_iff₀ hN_posR]
    linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (8 * L * G / δ₀)
  let M : ℕ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_bound : 2 * L * G / (M : ℝ) < δ₀ / 4 := by
    have hMge : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right 1 M₀)
    have hgt : 8 * L * G / δ₀ < (M : ℝ) := lt_of_lt_of_le hM₀ hMge
    rw [div_lt_iff₀ hδ₀_pos] at hgt
    rw [div_lt_iff₀ hM_posR]
    linarith
  let h : ℝ := 2 * L / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  let y : Fin N → ℝ := fun k => -L + (k.1 : ℝ) * h
  have hy_mem : ∀ k : Fin N, y k ∈ Set.Icc (-L) L := by
    intro k
    have hk : (k.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr k.2.le
    constructor
    · simp only [y]; nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
    · simp only [y, h]
      have : (k.1 : ℝ) * (2 * L / (N : ℝ)) ≤ (N : ℝ) * (2 * L / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hk hh_pos.le
      have hsimp : (N : ℝ) * (2 * L / (N : ℝ)) = 2 * L := by field_simp [hN_posR.ne']
      linarith
  let w : Fin N → ℝ := fun k => Real.exp (-(y k) ^ 2 / (2 * σ ^ 2))
  let n : Fin N → ℕ := fun k => Nat.floor ((M : ℝ) * w k) + 1
  have hn_pos : ∀ k : Fin N, 0 < n k := fun _ => Nat.succ_pos _
  have hn_approx : ∀ k : Fin N, |(n k : ℝ) / (M : ℝ) - w k| ≤ 1 / (M : ℝ) := by
    intro k
    have hw_nonneg : 0 ≤ (M : ℝ) * w k := mul_nonneg hM_posR.le (Real.exp_pos _).le
    have hfl1 : (Nat.floor ((M : ℝ) * w k) : ℝ) ≤ (M : ℝ) * w k := Nat.floor_le hw_nonneg
    have hfl2 : (M : ℝ) * w k < (Nat.floor ((M : ℝ) * w k) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcast : (n k : ℝ) = (Nat.floor ((M : ℝ) * w k) : ℝ) + 1 := by simp [n]
    rw [hcast, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hM_posR]
      have : (-(1 / (M : ℝ)) + w k) * (M : ℝ) = -1 + (M : ℝ) * w k := by
        field_simp [hM_posR.ne']
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hM_posR]
      have : (1 / (M : ℝ) + w k) * (M : ℝ) = 1 + (M : ℝ) * w k := by
        field_simp [hM_posR.ne']
      linarith
  have hS_nonpos : ∀ x : ℝ, ∑ k : Fin N, (n k : ℝ) * hingeDiff p q (x + y k) ≤ 0 := by
    intro x
    by_cases hxl : x ≤ A - L + ε
    · refine Finset.sum_nonpos fun k _ => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (hleft (x + y k) (by linarith [(hy_mem k).2]))
    · by_cases hxr : B + L - ε ≤ x
      · refine Finset.sum_nonpos fun k _ => ?_
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (hright (x + y k) (by linarith [(hy_mem k).1]))
      · have hxK : x ∈ K := ⟨le_of_not_ge hxl, le_of_not_ge hxr⟩
        let fx : ℝ → ℝ := fun t => hingeDiff p q (x + t) * Real.exp (-t ^ 2 / (2 * σ ^ 2))
        have hfx_lip : ∀ y₁ ∈ Set.Icc (-L) L, ∀ y₂ ∈ Set.Icc (-L) L, |fx y₁ - fx y₂| ≤ CLip * |y₁ - y₂| := by
          intro y₁ hy₁ y₂ hy₂
          have hdecomp : fx y₁ - fx y₂ =
              (hingeDiff p q (x + y₁) - hingeDiff p q (x + y₂)) * Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) +
              hingeDiff p q (x + y₂) * (Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) - Real.exp (-y₂ ^ 2 / (2 * σ ^ 2))) := by
            simp only [fx]; ring
          rw [hdecomp]
          have hg1 : Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y₁)) (by positivity))
          have ht1 : |(hingeDiff p q (x + y₁) - hingeDiff p q (x + y₂)) * Real.exp (-y₁ ^ 2 / (2 * σ ^ 2))| ≤
              Cg * |y₁ - y₂| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hlip1 : |hingeDiff p q (x + y₁) - hingeDiff p q (x + y₂)| ≤ Cg * |y₁ - y₂| := by
              simpa [add_sub_add_left_eq_sub] using hCg_lip (x + y₁) (x + y₂)
            calc |hingeDiff p q (x + y₁) - hingeDiff p q (x + y₂)| * Real.exp (-y₁ ^ 2 / (2 * σ ^ 2))
                ≤ |hingeDiff p q (x + y₁) - hingeDiff p q (x + y₂)| * 1 :=
                  mul_le_mul_of_nonneg_left hg1 (abs_nonneg _)
              _ ≤ Cg * |y₁ - y₂| := by simpa using hlip1
          have ht2 : |hingeDiff p q (x + y₂) * (Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) - Real.exp (-y₂ ^ 2 / (2 * σ ^ 2)))| ≤
              G * (L / σ ^ 2) * |y₁ - y₂| := by
            rw [abs_mul]
            calc |hingeDiff p q (x + y₂)| * |Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) - Real.exp (-y₂ ^ 2 / (2 * σ ^ 2))|
                ≤ G * ((L / σ ^ 2) * |y₁ - y₂|) :=
                  mul_le_mul (hG_bound _) (abs_gauss_sub_gauss_le hσ hy₁ hy₂) (abs_nonneg _) hG_nonneg
              _ = G * (L / σ ^ 2) * |y₁ - y₂| := by ring
          calc |(hingeDiff p q (x + y₁) - hingeDiff p q (x + y₂)) * Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) +
                hingeDiff p q (x + y₂) * (Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) - Real.exp (-y₂ ^ 2 / (2 * σ ^ 2)))|
              ≤ |(hingeDiff p q (x + y₁) - hingeDiff p q (x + y₂)) * Real.exp (-y₁ ^ 2 / (2 * σ ^ 2))| +
                |hingeDiff p q (x + y₂) * (Real.exp (-y₁ ^ 2 / (2 * σ ^ 2)) - Real.exp (-y₂ ^ 2 / (2 * σ ^ 2)))| :=
                abs_add_le _ _
            _ ≤ Cg * |y₁ - y₂| + G * (L / σ ^ 2) * |y₁ - y₂| := add_le_add ht1 ht2
            _ = CLip * |y₁ - y₂| := by simp only [CLip]; ring
        have hfx_cont : ContinuousOn fx (Set.Icc (-L) L) :=
          (((continuous_hingeDiff p q).comp (continuous_const.add continuous_id)).mul
            (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))).continuousOn
        have hriem := riemann_sum_approx_lipschitz hL hCLip_nonneg hfx_lip hfx_cont hN_pos
        have hsum_fin : ∑ k : Fin N, h * (w k * hingeDiff p q (x + y k)) =
            ∑ k ∈ Finset.range N, h * fx (-L + (k : ℝ) * h) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => h * fx (-L + (k : ℝ) * h)) N]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [fx, w, y]; ring
        have hR_le : ∑ k : Fin N, h * (w k * hingeDiff p q (x + y k)) < -δ₀ / 2 := by
          rw [hsum_fin]
          have h1 : (∑ k ∈ Finset.range N, h * fx (-L + (k : ℝ) * h)) - T x ≤ 4 * L ^ 2 * CLip / (N : ℝ) :=
            le_trans (le_abs_self _) hriem
          linarith [hT_le x hxK]
        have hround_err : |(∑ k : Fin N, h * (((n k : ℝ) / (M : ℝ) - w k) * hingeDiff p q (x + y k)))| ≤
            2 * L * G / (M : ℝ) := by
          calc |∑ k : Fin N, h * (((n k : ℝ) / (M : ℝ) - w k) * hingeDiff p q (x + y k))|
              ≤ ∑ k : Fin N, |h * (((n k : ℝ) / (M : ℝ) - w k) * hingeDiff p q (x + y k))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin N, (h * ((1 / (M : ℝ)) * G)) := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [abs_mul, abs_mul, abs_of_pos hh_pos]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (hn_approx k) (hG_bound _) (abs_nonneg _) (by positivity)) hh_pos.le
            _ = (N : ℝ) * (h * ((1 / (M : ℝ)) * G)) := by simp
            _ = 2 * L * G / (M : ℝ) := by
                simp only [h]
                field_simp [hN_posR.ne', hM_posR.ne']
        have hscaled_eq : (h / (M : ℝ)) * ∑ k : Fin N, (n k : ℝ) * hingeDiff p q (x + y k) =
            (∑ k : Fin N, h * (w k * hingeDiff p q (x + y k))) +
            (∑ k : Fin N, h * (((n k : ℝ) / (M : ℝ) - w k) * hingeDiff p q (x + y k))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hscaled_neg : (h / (M : ℝ)) * ∑ k : Fin N, (n k : ℝ) * hingeDiff p q (x + y k) < 0 := by
          have hre := le_trans (le_abs_self _) hround_err
          linarith
        have hhm_pos : 0 < h / (M : ℝ) := div_pos hh_pos hM_posR
        nlinarith
  let Idx := Σ k : Fin N, Fin (n k)
  let c : ℕ := Fintype.card Idx
  let e : Fin c ≃ Idx := (Fintype.equivFin Idx).symm
  have hIdx_nonempty : Nonempty Idx := ⟨⟨⟨0, hN_pos⟩, ⟨0, hn_pos ⟨0, hN_pos⟩⟩⟩⟩
  have hc_nonempty : Nonempty (Fin c) := ⟨e.symm (Classical.arbitrary Idx)⟩
  let Z : ℝ := ∑ j : Fin c, Real.exp (y (e j).1)
  have hZ_pos : 0 < Z := by
    obtain ⟨j₀⟩ := hc_nonempty
    exact lt_of_lt_of_le (Real.exp_pos _)
      (Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j₀))
  let r : Fin c → ℝ := fun j => Real.exp (y (e j).1) / Z
  have hr_prob : IsProbabilityVector r := by
    refine ⟨fun j => div_nonneg (Real.exp_pos _).le hZ_pos.le, ?_⟩
    simp only [r, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  refine ⟨c, r, hr_prob, ?_⟩
  rw [majorized_iff_exp_hinge (isProbabilityVector_tensorProd hp hr_prob)
    (isProbabilityVector_tensorProd hq hr_prob)]
  intro x
  have hdiff_le :
      (∑ a : Fin d × Fin c, max (Real.exp x * tensorProd p r a - 1) 0) -
      (∑ a : Fin d × Fin c, max (Real.exp x * tensorProd q r a - 1) 0) ≤ 0 := by
    have hrewrite :
        (∑ a : Fin d × Fin c, max (Real.exp x * tensorProd p r a - 1) 0) -
        (∑ a : Fin d × Fin c, max (Real.exp x * tensorProd q r a - 1) 0) =
        ∑ j : Fin c, hingeDiff p q ((x - Real.log Z) + y (e j).1) := by
      simp only [Fintype.sum_prod_type, tensorProd]
      rw [Finset.sum_comm (f := fun i j => max (Real.exp x * (p i * r j) - 1) 0),
        Finset.sum_comm (f := fun i j => max (Real.exp x * (q i * r j) - 1) 0),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp_shift : ∀ v : ℝ, Real.exp x * (v * r j) = Real.exp ((x - Real.log Z) + y (e j).1) * v := by
        intro v
        simp only [r]
        rw [Real.exp_add (x - Real.log Z), Real.exp_sub, Real.exp_log hZ_pos]
        ring
      unfold hingeDiff
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [hexp_shift]
      · exact Finset.sum_congr rfl fun i _ => by rw [hexp_shift]
    rw [hrewrite, Equiv.sum_comp e (fun s : Idx => hingeDiff p q ((x - Real.log Z) + y s.1))]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hS_nonpos (x - Real.log Z)
  linarith


/-! ## Section 5: Laplace Transform of hingeDiff and Positive-Case Sufficiency -/

private lemma hingeDiff_reflect {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (x : ℝ) :
    hingeDiff p q x =
      ∑ i, max (1 - Real.exp x * p i) 0 - ∑ i, max (1 - Real.exp x * q i) 0 := by
  have hmax : ∀ t : ℝ, max (t - 1) 0 = (t - 1) + max (1 - t) 0 := fun t => by
    by_cases ht : 1 ≤ t
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hsum : ∀ v : Fin d → ℝ, ∑ i, v i = 1 →
      ∑ i, max (Real.exp x * v i - 1) 0 =
        (Real.exp x - (d : ℝ)) + ∑ i, max (1 - Real.exp x * v i) 0 := by
    intro v hv
    calc ∑ i, max (Real.exp x * v i - 1) 0
        = ∑ i, ((Real.exp x * v i - 1) + max (1 - Real.exp x * v i) 0) :=
          Finset.sum_congr rfl fun i _ => hmax (Real.exp x * v i)
      _ = (∑ i, (Real.exp x * v i - 1)) + ∑ i, max (1 - Real.exp x * v i) 0 :=
          Finset.sum_add_distrib
      _ = (Real.exp x * (∑ i, v i) - (d : ℝ)) + ∑ i, max (1 - Real.exp x * v i) 0 := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = (Real.exp x - (d : ℝ)) + ∑ i, max (1 - Real.exp x * v i) 0 := by
          rw [hv, mul_one]
  unfold hingeDiff
  rw [hsum p hp.2, hsum q hq.2]
  ring

private lemma sorted_first_diff_desc {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hneq : ¬ IsPermEquivalent p q)
    (hkl_gt1 : ∀ r : ℝ, 1 < r → klimeshFn r p < klimeshFn r q) :
    ∃ k₀ : Fin d,
      (∀ k : Fin d, k < k₀ → p (Tuple.sort (-p) k) = q (Tuple.sort (-q) k)) ∧
      p (Tuple.sort (-p) k₀) < q (Tuple.sort (-q) k₀) := by
  let σp : Equiv.Perm (Fin d) := Tuple.sort (-p)
  let σq : Equiv.Perm (Fin d) := Tuple.sort (-q)
  have hq_anti : Antitone (q ∘ σq) := fun i j hij => by
    have h := Tuple.monotone_sort (-q) hij
    simp only [Function.comp_apply, Pi.neg_apply, neg_le_neg_iff] at h ⊢
    exact h
  have hex_diff : ∃ k : Fin d, p (σp k) ≠ q (σq k) := by
    by_contra hall
    push Not at hall
    apply hneq
    refine ⟨σp.symm.trans σq, ?_⟩
    ext i
    simp only [Function.comp_apply, Equiv.trans_apply]
    have h := hall (σp.symm i)
    simpa using h
  let S : Finset (Fin d) := Finset.univ.filter fun k => p (σp k) ≠ q (σq k)
  have hS_ne : S.Nonempty := by
    rcases hex_diff with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ : Fin d := S.min' hS_ne
  have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
  have hk₀_ne : p (σp k₀) ≠ q (σq k₀) := (Finset.mem_filter.mp hk₀_mem).2
  have hk_lt : ∀ k : Fin d, k < k₀ → p (σp k) = q (σq k) := by
    intro k hk
    by_contra hne
    have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
    exact not_le_of_gt hk (Finset.min'_le S k hmem)
  refine ⟨k₀, hk_lt, ?_⟩
  by_contra hnotlt
  have hqlt : q (σq k₀) < p (σp k₀) := lt_of_le_of_ne (le_of_not_gt hnotlt) hk₀_ne.symm
  have hp_k₀_pos : 0 < p (σp k₀) := lt_of_le_of_lt (hq.1 (σq k₀)) hqlt
  have hbound : ∀ r : ℝ, 1 < r → p (σp k₀) ^ r < (d : ℝ) * q (σq k₀) ^ r := by
    intro r hr
    have hkl := hkl_gt1 r hr
    unfold klimeshFn at hkl
    simp only [hr, ↓reduceIte] at hkl
    have hp_pos_sum : 0 < ∑ i, p i ^ r := sum_rpow_pos_of_prob hp
    have hq_pos_sum : 0 < ∑ i, q i ^ r := sum_rpow_pos_of_prob hq
    have hsum_lt : ∑ i, p i ^ r < ∑ i, q i ^ r :=
      (Real.log_lt_log_iff hp_pos_sum hq_pos_sum).mp hkl
    rw [← Equiv.sum_comp σp (fun i => p i ^ r), ← Equiv.sum_comp σq (fun i => q i ^ r)] at hsum_lt
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₀) (fun k => p (σp k) ^ r),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₀) (fun k => q (σq k) ^ r)] at hsum_lt
    have heq_left : ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₀), p (σp k) ^ r =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₀), q (σq k) ^ r :=
      Finset.sum_congr rfl fun k hk => by rw [hk_lt k (Finset.mem_filter.mp hk).2]
    have htail_lt :
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), p (σp k) ^ r <
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), q (σq k) ^ r := by linarith
    have hlhs : p (σp k₀) ^ r ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), p (σp k) ^ r :=
      Finset.single_le_sum (fun k _ => Real.rpow_nonneg (hp.1 (σp k)) r)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, lt_irrefl k₀⟩)
    have hrhs : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), q (σq k) ^ r ≤
        (d : ℝ) * q (σq k₀) ^ r := by
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), q (σq k) ^ r
          ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), q (σq k₀) ^ r := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_ge : k₀ ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
            exact Real.rpow_le_rpow (hq.1 (σq k)) (hq_anti hk_ge) (by linarith)
        _ = ((Finset.univ.filter (fun k : Fin d => ¬ k < k₀)).card : ℝ) * q (σq k₀) ^ r := by
            simp [nsmul_eq_mul]
        _ ≤ (d : ℝ) * q (σq k₀) ^ r := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hq.1 (σq k₀)) r)
            have hcard : (Finset.univ.filter (fun k : Fin d => ¬ k < k₀)).card ≤ d := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun k : Fin d => ¬ k < k₀))
            exact_mod_cast hcard
    linarith
  by_cases hqz : q (σq k₀) = 0
  · have h2 := hbound 2 (by norm_num)
    rw [hqz, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), mul_zero] at h2
    linarith [Real.rpow_pos_of_pos hp_k₀_pos (2 : ℝ)]
  · have hq_k₀_pos : 0 < q (σq k₀) := lt_of_le_of_ne (hq.1 (σq k₀)) (Ne.symm hqz)
    let ρ : ℝ := p (σp k₀) / q (σq k₀)
    have hρ_gt1 : 1 < ρ := (one_lt_div hq_k₀_pos).mpr hqlt
    have hlog_ρ_pos : 0 < Real.log ρ := Real.log_pos hρ_gt1
    let r : ℝ := max 2 (Real.log ((d : ℝ) + 1) / Real.log ρ + 1)
    have hr_gt1 : 1 < r := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
    have hr_ge : Real.log ((d : ℝ) + 1) / Real.log ρ + 1 ≤ r := le_max_right _ _
    have hρr_gt : (d : ℝ) < ρ ^ r := by
      rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hρ_gt1)]
      have hmul : Real.log ((d : ℝ) + 1) < Real.log ρ * r := by
        have h1 : Real.log ((d : ℝ) + 1) / Real.log ρ < r := by linarith
        have h2 := (div_lt_iff₀ hlog_ρ_pos).mp h1
        linarith
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      calc (d : ℝ) < (d : ℝ) + 1 := by linarith
        _ = Real.exp (Real.log ((d : ℝ) + 1)) := (Real.exp_log hd1_pos).symm
        _ < Real.exp (Real.log ρ * r) := Real.exp_lt_exp.mpr hmul
    have hbr := hbound r hr_gt1
    have hdiv_rpow : ρ ^ r = p (σp k₀) ^ r / q (σq k₀) ^ r :=
      Real.div_rpow hp_k₀_pos.le hq_k₀_pos.le r
    rw [hdiv_rpow, lt_div_iff₀ (Real.rpow_pos_of_pos hq_k₀_pos r)] at hρr_gt
    linarith

private lemma sorted_first_diff_asc {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hneq : ¬ IsPermEquivalent p q)
    (hkl_lt0 : ∀ r : ℝ, r < 0 → klimeshFn r p < klimeshFn r q) :
    ∃ k₁ : Fin d,
      (∀ k : Fin d, k < k₁ → p (Tuple.sort p k) = q (Tuple.sort q k)) ∧
      q (Tuple.sort q k₁) < p (Tuple.sort p k₁) := by
  let τp : Equiv.Perm (Fin d) := Tuple.sort p
  let τq : Equiv.Perm (Fin d) := Tuple.sort q
  have hq_mono : Monotone (q ∘ τq) := Tuple.monotone_sort q
  have hex_diff : ∃ k : Fin d, p (τp k) ≠ q (τq k) := by
    by_contra hall
    push Not at hall
    apply hneq
    refine ⟨τp.symm.trans τq, ?_⟩
    ext i
    simp only [Function.comp_apply, Equiv.trans_apply]
    have h := hall (τp.symm i)
    simpa using h
  let S : Finset (Fin d) := Finset.univ.filter fun k => p (τp k) ≠ q (τq k)
  have hS_ne : S.Nonempty := by
    rcases hex_diff with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₁ : Fin d := S.min' hS_ne
  have hk₁_mem : k₁ ∈ S := Finset.min'_mem S hS_ne
  have hk₁_ne : p (τp k₁) ≠ q (τq k₁) := (Finset.mem_filter.mp hk₁_mem).2
  have hk_lt : ∀ k : Fin d, k < k₁ → p (τp k) = q (τq k) := by
    intro k hk
    by_contra hne
    have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
    exact not_le_of_gt hk (Finset.min'_le S k hmem)
  refine ⟨k₁, hk_lt, ?_⟩
  by_contra hnotlt
  have hplt : p (τp k₁) < q (τq k₁) := lt_of_le_of_ne (le_of_not_gt hnotlt) hk₁_ne
  have hbound : ∀ s : ℝ, 0 < s → p (τp k₁) ^ (-s) < (d : ℝ) * q (τq k₁) ^ (-s) := by
    intro s hs
    have hkl := hkl_lt0 (-s) (neg_lt_zero.mpr hs)
    unfold klimeshFn at hkl
    have hnot1 : ¬ 1 < -s := by linarith
    have hne1 : -s ≠ 1 := by linarith
    have hnot0 : ¬ 0 < -s := by linarith
    have hne0 : -s ≠ 0 := by linarith
    simp only [hnot1, hne1, hnot0, hne0, ↓reduceIte] at hkl
    obtain ⟨i₀, _⟩ := isProbabilityVector_exists_pos hp
    have hp_pos_sum : 0 < ∑ i, p i ^ (-s) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (hp_pos i₀) (-s))
        (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_pos i).le (-s)) (Finset.mem_univ i₀))
    have hq_pos_sum : 0 < ∑ i, q i ^ (-s) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (hq_pos i₀) (-s))
        (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hq_pos i).le (-s)) (Finset.mem_univ i₀))
    have hsum_lt : ∑ i, p i ^ (-s) < ∑ i, q i ^ (-s) :=
      (Real.log_lt_log_iff hp_pos_sum hq_pos_sum).mp hkl
    rw [← Equiv.sum_comp τp (fun i => p i ^ (-s)), ← Equiv.sum_comp τq (fun i => q i ^ (-s))] at hsum_lt
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₁) (fun k => p (τp k) ^ (-s)),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₁) (fun k => q (τq k) ^ (-s))] at hsum_lt
    have heq_left : ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₁), p (τp k) ^ (-s) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₁), q (τq k) ^ (-s) :=
      Finset.sum_congr rfl fun k hk => by rw [hk_lt k (Finset.mem_filter.mp hk).2]
    have htail_lt :
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), p (τp k) ^ (-s) <
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), q (τq k) ^ (-s) := by linarith
    have hlhs : p (τp k₁) ^ (-s) ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), p (τp k) ^ (-s) :=
      Finset.single_le_sum (fun k _ => Real.rpow_nonneg (hp_pos (τp k)).le (-s))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, lt_irrefl k₁⟩)
    have hrhs : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), q (τq k) ^ (-s) ≤
        (d : ℝ) * q (τq k₁) ^ (-s) := by
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), q (τq k) ^ (-s)
          ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), q (τq k₁) ^ (-s) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_ge : k₁ ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
            rw [Real.rpow_neg (hq_pos (τq k)).le, Real.rpow_neg (hq_pos (τq k₁)).le,
                ← Real.inv_rpow (hq_pos (τq k)).le, ← Real.inv_rpow (hq_pos (τq k₁)).le]
            exact Real.rpow_le_rpow (inv_nonneg.mpr (hq_pos (τq k)).le)
              (inv_anti₀ (hq_pos (τq k₁)) (hq_mono hk_ge)) hs.le
        _ = ((Finset.univ.filter (fun k : Fin d => ¬ k < k₁)).card : ℝ) * q (τq k₁) ^ (-s) := by
            simp [nsmul_eq_mul]
        _ ≤ (d : ℝ) * q (τq k₁) ^ (-s) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hq_pos (τq k₁)).le (-s))
            have hcard : (Finset.univ.filter (fun k : Fin d => ¬ k < k₁)).card ≤ d := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun k : Fin d => ¬ k < k₁))
            exact_mod_cast hcard
    linarith
  let ρ : ℝ := q (τq k₁) / p (τp k₁)
  have hρ_gt1 : 1 < ρ := (one_lt_div (hp_pos (τp k₁))).mpr hplt
  have hlog_ρ_pos : 0 < Real.log ρ := Real.log_pos hρ_gt1
  let s : ℝ := max 1 (Real.log ((d : ℝ) + 1) / Real.log ρ + 1)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs_ge : Real.log ((d : ℝ) + 1) / Real.log ρ + 1 ≤ s := le_max_right _ _
  have hρs_gt : (d : ℝ) < ρ ^ s := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hρ_gt1)]
    have hmul : Real.log ((d : ℝ) + 1) < Real.log ρ * s := by
      have h1 : Real.log ((d : ℝ) + 1) / Real.log ρ < s := by linarith
      have h2 := (div_lt_iff₀ hlog_ρ_pos).mp h1
      linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    calc (d : ℝ) < (d : ℝ) + 1 := by linarith
      _ = Real.exp (Real.log ((d : ℝ) + 1)) := (Real.exp_log hd1_pos).symm
      _ < Real.exp (Real.log ρ * s) := Real.exp_lt_exp.mpr hmul
  have hbs := hbound s hs_pos
  have hratio : p (τp k₁) ^ (-s) / q (τq k₁) ^ (-s) = ρ ^ s := by
    rw [Real.rpow_neg (hp_pos (τp k₁)).le, Real.rpow_neg (hq_pos (τq k₁)).le,
        div_eq_mul_inv, inv_inv, ← div_eq_inv_mul,
        ← Real.div_rpow (hq_pos (τq k₁)).le (hp_pos (τp k₁)).le s]
  have hq_neg_pos : 0 < q (τq k₁) ^ (-s) := Real.rpow_pos_of_pos (hq_pos (τq k₁)) (-s)
  rw [← hratio, lt_div_iff₀ hq_neg_pos] at hρs_gt
  linarith

private lemma hingeDiff_support_and_tails {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hneq : ¬ IsPermEquivalent p q)
    (hkl : ∀ r : ℝ, klimeshFn r p < klimeshFn r q) :
    ∃ A B ε c₁ c₂ : ℝ,
      0 ≤ A ∧ A < B ∧ 0 < ε ∧ A + ε ≤ B - ε ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ u ≤ A, hingeDiff p q u = 0) ∧
      (∀ u ≥ B, hingeDiff p q u = 0) ∧
      (∀ u ≤ A + ε, hingeDiff p q u ≤ 0) ∧
      (∀ u ≥ B - ε, hingeDiff p q u ≤ 0) ∧
      (∀ u ∈ Set.Icc (A + ε / 3) (A + 2 * ε / 3), hingeDiff p q u ≤ -c₁) ∧
      (∀ u ∈ Set.Icc (B - 2 * ε / 3) (B - ε / 3), hingeDiff p q u ≤ -c₂) := by
  obtain ⟨k₀, hk₀_eq, hk₀_lt⟩ := sorted_first_diff_desc hp hq hneq (fun r _ => hkl r)
  obtain ⟨k₁, hk₁_eq, hk₁_lt⟩ := sorted_first_diff_asc hp hp_pos hq_pos hneq (fun r _ => hkl r)
  let σp := Tuple.sort (-p)
  let σq := Tuple.sort (-q)
  let τp := Tuple.sort p
  let τq := Tuple.sort q
  have hp_anti : Antitone (p ∘ σp) := fun i j hij => by
    have h := Tuple.monotone_sort (-p) hij
    simp only [Function.comp_apply, Pi.neg_apply, neg_le_neg_iff] at h ⊢
    exact h
  have hq_anti : Antitone (q ∘ σq) := fun i j hij => by
    have h := Tuple.monotone_sort (-q) hij
    simp only [Function.comp_apply, Pi.neg_apply, neg_le_neg_iff] at h ⊢
    exact h
  have hp_mono : Monotone (p ∘ τp) := Tuple.monotone_sort p
  have hq_mono : Monotone (q ∘ τq) := Tuple.monotone_sort q
  let A : ℝ := -Real.log (q (σq k₀))
  let B : ℝ := -Real.log (q (τq k₁))
  let ε₁ : ℝ := Real.log (q (σq k₀) / p (σp k₀))
  let ε₂ : ℝ := Real.log (p (τp k₁) / q (τq k₁))
  have hA_nonneg : 0 ≤ A :=
    neg_nonneg.mpr (Real.log_nonpos (hq_pos (σq k₀)).le (isProbabilityVector_le_one hq (σq k₀)))
  have hε₁_pos : 0 < ε₁ := Real.log_pos ((one_lt_div (hp_pos (σp k₀))).mpr hk₀_lt)
  have hε₂_pos : 0 < ε₂ := Real.log_pos ((one_lt_div (hq_pos (τq k₁))).mpr hk₁_lt)
  have hA_add_ε₁ : A + ε₁ = -Real.log (p (σp k₀)) := by
    simp only [A, ε₁, Real.log_div (hq_pos (σq k₀)).ne' (hp_pos (σp k₀)).ne']
    ring
  have hB_sub_ε₂ : B - ε₂ = -Real.log (p (τp k₁)) := by
    simp only [B, ε₂, Real.log_div (hp_pos (τp k₁)).ne' (hq_pos (τq k₁)).ne']
    ring
  have hzero_left : ∀ u ≤ A, hingeDiff p q u = 0 := by
    intro u hu
    unfold hingeDiff
    rw [← Equiv.sum_comp σp (fun i => max (Real.exp u * p i - 1) 0),
        ← Equiv.sum_comp σq (fun i => max (Real.exp u * q i - 1) 0)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₀),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₀)]
    have heq_lt : ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₀), max (Real.exp u * p (σp k) - 1) 0 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₀), max (Real.exp u * q (σq k) - 1) 0 :=
      Finset.sum_congr rfl fun k hk => by rw [hk₀_eq k (Finset.mem_filter.mp hk).2]
    have hexp_le : Real.exp u ≤ (q (σq k₀))⁻¹ := by
      calc Real.exp u ≤ Real.exp A := Real.exp_le_exp.mpr hu
        _ = (q (σq k₀))⁻¹ := by simp only [A, Real.exp_neg, Real.exp_log (hq_pos (σq k₀))]
    have hp_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), max (Real.exp u * p (σp k) - 1) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => max_eq_right ?_
      have hk_ge : k₀ ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
      have h1 : Real.exp u * p (σp k) ≤ (q (σq k₀))⁻¹ * q (σq k₀) :=
        mul_le_mul hexp_le (le_trans (hp_anti hk_ge) hk₀_lt.le) (hp_pos (σp k)).le (inv_nonneg.mpr (hq_pos (σq k₀)).le)
      rw [inv_mul_cancel₀ (hq_pos (σq k₀)).ne'] at h1
      linarith
    have hq_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), max (Real.exp u * q (σq k) - 1) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => max_eq_right ?_
      have hk_ge : k₀ ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
      have h1 : Real.exp u * q (σq k) ≤ (q (σq k₀))⁻¹ * q (σq k₀) :=
        mul_le_mul hexp_le (hq_anti hk_ge) (hq_pos (σq k)).le (inv_nonneg.mpr (hq_pos (σq k₀)).le)
      rw [inv_mul_cancel₀ (hq_pos (σq k₀)).ne'] at h1
      linarith
    rw [heq_lt, hp_zero, hq_zero]
    ring
  have hleft_est : ∀ u ∈ Set.Icc A (A + ε₁), hingeDiff p q u ≤ -(Real.exp (u - A) - 1) := by
    intro u hu
    unfold hingeDiff
    rw [← Equiv.sum_comp σp (fun i => max (Real.exp u * p i - 1) 0),
        ← Equiv.sum_comp σq (fun i => max (Real.exp u * q i - 1) 0)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₀),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₀)]
    have heq_lt : ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₀), max (Real.exp u * p (σp k) - 1) 0 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₀), max (Real.exp u * q (σq k) - 1) 0 :=
      Finset.sum_congr rfl fun k hk => by rw [hk₀_eq k (Finset.mem_filter.mp hk).2]
    have hexp_le : Real.exp u ≤ (p (σp k₀))⁻¹ := by
      calc Real.exp u ≤ Real.exp (A + ε₁) := Real.exp_le_exp.mpr hu.2
        _ = (p (σp k₀))⁻¹ := by rw [hA_add_ε₁, Real.exp_neg, Real.exp_log (hp_pos (σp k₀))]
    have hp_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), max (Real.exp u * p (σp k) - 1) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => max_eq_right ?_
      have hk_ge : k₀ ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
      have h1 : Real.exp u * p (σp k) ≤ (p (σp k₀))⁻¹ * p (σp k₀) :=
        mul_le_mul hexp_le (hp_anti hk_ge) (hp_pos (σp k)).le (inv_nonneg.mpr (hp_pos (σp k₀)).le)
      rw [inv_mul_cancel₀ (hp_pos (σp k₀)).ne'] at h1
      linarith
    have hq_ge : Real.exp (u - A) - 1 ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), max (Real.exp u * q (σq k) - 1) 0 := by
      have hterm : Real.exp u * q (σq k₀) - 1 = Real.exp (u - A) - 1 := by
        have h1 : Real.exp (u - A) = Real.exp u * q (σq k₀) := by
          rw [Real.exp_sub, show Real.exp A = (q (σq k₀))⁻¹ by
            simp only [A, Real.exp_neg, Real.exp_log (hq_pos (σq k₀))], div_inv_eq_mul]
        rw [h1]
      have hnonneg : 0 ≤ Real.exp (u - A) - 1 := sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr hu.1))
      calc Real.exp (u - A) - 1
          = max (Real.exp u * q (σq k₀) - 1) 0 := by rw [hterm, max_eq_left hnonneg]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), max (Real.exp u * q (σq k) - 1) 0 :=
            Finset.single_le_sum (f := fun k : Fin d => max (Real.exp u * q (σq k) - 1) 0)
              (fun k _ => le_max_right _ _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, lt_irrefl k₀⟩)
    rw [heq_lt, hp_zero]
    linarith
  have hzero_right : ∀ u ≥ B, hingeDiff p q u = 0 := by
    intro u hu
    rw [hingeDiff_reflect hp hq]
    rw [← Equiv.sum_comp τp (fun i => max (1 - Real.exp u * p i) 0),
        ← Equiv.sum_comp τq (fun i => max (1 - Real.exp u * q i) 0)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₁),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₁)]
    have heq_lt : ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₁), max (1 - Real.exp u * p (τp k)) 0 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₁), max (1 - Real.exp u * q (τq k)) 0 :=
      Finset.sum_congr rfl fun k hk => by rw [hk₁_eq k (Finset.mem_filter.mp hk).2]
    have hexp_ge : (q (τq k₁))⁻¹ ≤ Real.exp u := by
      calc (q (τq k₁))⁻¹ = Real.exp B := by simp only [B, Real.exp_neg, Real.exp_log (hq_pos (τq k₁))]
        _ ≤ Real.exp u := Real.exp_le_exp.mpr hu
    have hp_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), max (1 - Real.exp u * p (τp k)) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => max_eq_right ?_
      have hk_ge : k₁ ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
      have h1 : (q (τq k₁))⁻¹ * q (τq k₁) ≤ Real.exp u * p (τp k) :=
        mul_le_mul hexp_ge (le_trans hk₁_lt.le (hp_mono hk_ge)) (hq_pos (τq k₁)).le (Real.exp_pos u).le
      rw [inv_mul_cancel₀ (hq_pos (τq k₁)).ne'] at h1
      linarith
    have hq_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), max (1 - Real.exp u * q (τq k)) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => max_eq_right ?_
      have hk_ge : k₁ ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
      have h1 : (q (τq k₁))⁻¹ * q (τq k₁) ≤ Real.exp u * q (τq k) :=
        mul_le_mul hexp_ge (hq_mono hk_ge) (hq_pos (τq k₁)).le (Real.exp_pos u).le
      rw [inv_mul_cancel₀ (hq_pos (τq k₁)).ne'] at h1
      linarith
    rw [heq_lt, hp_zero, hq_zero]
    ring
  have hright_est : ∀ u ∈ Set.Icc (B - ε₂) B, hingeDiff p q u ≤ -(1 - Real.exp (u - B)) := by
    intro u hu
    rw [hingeDiff_reflect hp hq]
    rw [← Equiv.sum_comp τp (fun i => max (1 - Real.exp u * p i) 0),
        ← Equiv.sum_comp τq (fun i => max (1 - Real.exp u * q i) 0)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₁),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₁)]
    have heq_lt : ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₁), max (1 - Real.exp u * p (τp k)) 0 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₁), max (1 - Real.exp u * q (τq k)) 0 :=
      Finset.sum_congr rfl fun k hk => by rw [hk₁_eq k (Finset.mem_filter.mp hk).2]
    have hexp_ge : (p (τp k₁))⁻¹ ≤ Real.exp u := by
      calc (p (τp k₁))⁻¹ = Real.exp (B - ε₂) := by rw [hB_sub_ε₂, Real.exp_neg, Real.exp_log (hp_pos (τp k₁))]
        _ ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
    have hp_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), max (1 - Real.exp u * p (τp k)) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => max_eq_right ?_
      have hk_ge : k₁ ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
      have h1 : (p (τp k₁))⁻¹ * p (τp k₁) ≤ Real.exp u * p (τp k) :=
        mul_le_mul hexp_ge (hp_mono hk_ge) (hp_pos (τp k₁)).le (Real.exp_pos u).le
      rw [inv_mul_cancel₀ (hp_pos (τp k₁)).ne'] at h1
      linarith
    have hq_ge : 1 - Real.exp (u - B) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), max (1 - Real.exp u * q (τq k)) 0 := by
      have hterm : 1 - Real.exp u * q (τq k₁) = 1 - Real.exp (u - B) := by
        have h1 : Real.exp (u - B) = Real.exp u * q (τq k₁) := by
          rw [Real.exp_sub, show Real.exp B = (q (τq k₁))⁻¹ by
            simp only [B, Real.exp_neg, Real.exp_log (hq_pos (τq k₁))], div_inv_eq_mul]
        rw [h1]
      have hnonneg : 0 ≤ 1 - Real.exp (u - B) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu.2))
      calc 1 - Real.exp (u - B)
          = max (1 - Real.exp u * q (τq k₁)) 0 := by rw [hterm, max_eq_left hnonneg]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₁), max (1 - Real.exp u * q (τq k)) 0 :=
            Finset.single_le_sum (f := fun k : Fin d => max (1 - Real.exp u * q (τq k)) 0)
              (fun k _ => le_max_right _ _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, lt_irrefl k₁⟩)
    rw [heq_lt, hp_zero]
    linarith
  have hAB : A < B := by
    have hu0 : A + ε₁ / 2 ∈ Set.Icc A (A + ε₁) := ⟨by linarith, by linarith⟩
    have hneg : hingeDiff p q (A + ε₁ / 2) < 0 := by
      have h1 := hleft_est (A + ε₁ / 2) hu0
      have h2 : 1 < Real.exp (A + ε₁ / 2 - A) := by
        rw [show A + ε₁ / 2 - A = ε₁ / 2 by ring]
        exact Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    by_contra hnot
    have hge : B ≤ A + ε₁ / 2 := by linarith
    have h0 := hzero_right (A + ε₁ / 2) hge
    linarith
  let ε : ℝ := min (min ε₁ ε₂) ((B - A) / 3)
  have hε_pos : 0 < ε := lt_min (lt_min hε₁_pos hε₂_pos) (by linarith)
  have hε_le1 : ε ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le2 : ε ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le3 : ε ≤ (B - A) / 3 := min_le_right _ _
  let c₁ : ℝ := Real.exp (ε / 3) - 1
  let c₂ : ℝ := 1 - Real.exp (-ε / 3)
  have hc₁_pos : 0 < c₁ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hc₂_pos : 0 < c₂ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨A, B, ε, c₁, c₂, hA_nonneg, hAB, hε_pos, by linarith, hc₁_pos, hc₂_pos,
    hzero_left, hzero_right, ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hA : u ≤ A
    · exact (hzero_left u hA).le
    · have hu_mem : u ∈ Set.Icc A (A + ε₁) := ⟨le_of_not_ge hA, by linarith⟩
      have h1 := hleft_est u hu_mem
      have h2 : 1 ≤ Real.exp (u - A) := Real.one_le_exp (sub_nonneg.mpr hu_mem.1)
      linarith
  · intro u hu
    by_cases hB : B ≤ u
    · exact (hzero_right u hB).le
    · have hu_mem : u ∈ Set.Icc (B - ε₂) B := ⟨by linarith, le_of_not_ge hB⟩
      have h1 := hright_est u hu_mem
      have h2 : Real.exp (u - B) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu_mem.2)
      linarith
  · intro u hu
    have hu_mem : u ∈ Set.Icc A (A + ε₁) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := hleft_est u hu_mem
    have h2 : Real.exp (ε / 3) ≤ Real.exp (u - A) := Real.exp_le_exp.mpr (by linarith [hu.1])
    linarith
  · intro u hu
    have hu_mem : u ∈ Set.Icc (B - ε₂) B := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := hright_est u hu_mem
    have h2 : Real.exp (u - B) ≤ Real.exp (-ε / 3) := Real.exp_le_exp.mpr (by linarith [hu.2])
    linarith

private lemma integral_exp_const_mul {c a b : ℝ} (hc : c ≠ 0) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t => Real.exp (c * t) / c) (Real.exp (c * x) * (c * 1) / c) x :=
      (((hasDerivAt_id x).const_mul c).exp).div_const c
    have h2 : Real.exp (c * x) * (c * 1) / c = Real.exp (c * x) := by
      rw [mul_one, mul_div_cancel_right₀ _ hc]
    rwa [h2] at h1
  have hint : IntervalIntegrable (fun t => Real.exp (c * t)) MeasureTheory.volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma integral_exp_mul_hinge_single {a M α : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hM : -Real.log a ≤ M) :
    (α ≠ 0 → α ≠ 1 →
      ∫ x in (0 : ℝ)..M, Real.exp (-α * x) * max (Real.exp x * a - 1) 0 =
        a * Real.exp ((1 - α) * M) / (1 - α) + Real.exp (-α * M) / α + a ^ α / (α * (α - 1))) ∧
    (α = 1 →
      ∫ x in (0 : ℝ)..M, Real.exp (-α * x) * max (Real.exp x * a - 1) 0 =
        a * M + Real.exp (-M) - a + a * Real.log a) ∧
    (α = 0 →
      ∫ x in (0 : ℝ)..M, Real.exp (-α * x) * max (Real.exp x * a - 1) 0 =
        a * Real.exp M - M - 1 - Real.log a) := by
  let x₀ : ℝ := -Real.log a
  have hx₀_nonneg : 0 ≤ x₀ := neg_nonneg.mpr (Real.log_nonpos ha.le ha1)
  have hf_cont : Continuous (fun x : ℝ => Real.exp (-α * x) * max (Real.exp x * a - 1) 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((Real.continuous_exp.mul continuous_const).sub continuous_const).max continuous_const)
  have hsplit : ∫ x in (0 : ℝ)..M, Real.exp (-α * x) * max (Real.exp x * a - 1) 0 =
      ∫ x in x₀..M, (a * Real.exp ((1 - α) * x) - Real.exp (-α * x)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 x₀) (hf_cont.intervalIntegrable x₀ M)]
    have hzero : ∫ x in (0 : ℝ)..x₀, Real.exp (-α * x) * max (Real.exp x * a - 1) 0 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      intro x hx
      rw [Set.uIcc_of_le hx₀_nonneg] at hx
      have hle : Real.exp x * a ≤ 1 := by
        calc Real.exp x * a ≤ Real.exp x₀ * a :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) ha.le
          _ = a⁻¹ * a := by simp only [x₀, Real.exp_neg, Real.exp_log ha]
          _ = 1 := inv_mul_cancel₀ ha.ne'
      simp [max_eq_right (by linarith : Real.exp x * a - 1 ≤ 0)]
    have hright : ∫ x in x₀..M, Real.exp (-α * x) * max (Real.exp x * a - 1) 0 =
        ∫ x in x₀..M, (a * Real.exp ((1 - α) * x) - Real.exp (-α * x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hM] at hx
      have hge : 1 ≤ Real.exp x * a := by
        calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
          _ = Real.exp x₀ * a := by simp only [x₀, Real.exp_neg, Real.exp_log ha]
          _ ≤ Real.exp x * a := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.1) ha.le
      rw [max_eq_left (by linarith : 0 ≤ Real.exp x * a - 1)]
      calc Real.exp (-α * x) * (Real.exp x * a - 1)
          = a * (Real.exp (-α * x) * Real.exp x) - Real.exp (-α * x) := by ring
        _ = a * Real.exp ((1 - α) * x) - Real.exp (-α * x) := by
            rw [← Real.exp_add, show -α * x + x = (1 - α) * x by ring]
    rw [hzero, zero_add, hright]
  have hint1 : IntervalIntegrable (fun x => a * Real.exp ((1 - α) * x)) MeasureTheory.volume x₀ M :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable x₀ M
  have hint2 : IntervalIntegrable (fun x => Real.exp (-α * x)) MeasureTheory.volume x₀ M :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable x₀ M
  refine ⟨?_, ?_, ?_⟩
  · intro hα0 hα1
    rw [hsplit, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
        integral_exp_const_mul (sub_ne_zero.mpr (Ne.symm hα1)),
        integral_exp_const_mul (neg_ne_zero.mpr hα0)]
    have hexp1 : a * Real.exp ((1 - α) * x₀) = a ^ α := by
      have h1 : (1 - α) * x₀ = Real.log a * (α - 1) := by simp only [x₀]; ring
      rw [h1, ← Real.rpow_def_of_pos ha (α - 1)]
      rw [show a * a ^ (α - 1) = a ^ (1 : ℝ) * a ^ (α - 1) by rw [Real.rpow_one], ← Real.rpow_add ha]
      congr 1; ring
    have hexp2 : Real.exp (-α * x₀) = a ^ α := by
      have h1 : -α * x₀ = Real.log a * α := by simp only [x₀]; ring
      rw [h1, ← Real.rpow_def_of_pos ha α]
    have h1m : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
    have hαm : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    rw [← mul_div_assoc, mul_sub_left_distrib, hexp1, hexp2]
    field_simp [hα0, h1m, hαm]
    ring
  · intro hα1
    subst hα1
    rw [hsplit, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
    have h1 : (∫ x in x₀..M, Real.exp ((1 - (1 : ℝ)) * x)) = M - x₀ := by
      simp [intervalIntegral.integral_const]
    have h2 : (∫ x in x₀..M, Real.exp (-(1 : ℝ) * x)) = (Real.exp (-M) - Real.exp (-x₀)) / (-1) := by
      simpa using integral_exp_const_mul (a := x₀) (b := M) (by norm_num : (-1 : ℝ) ≠ 0)
    have hexp_x0 : Real.exp (-x₀) = a := by simp only [x₀, neg_neg, Real.exp_log ha]
    rw [h1, h2, hexp_x0]
    simp only [x₀]
    ring
  · intro hα0
    subst hα0
    rw [hsplit, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
    have h1 : (∫ x in x₀..M, Real.exp ((1 - (0 : ℝ)) * x)) = Real.exp M - Real.exp x₀ := by
      simp
    have h2 : (∫ x in x₀..M, Real.exp (-(0 : ℝ) * x)) = M - x₀ := by
      simp [intervalIntegral.integral_const]
    have hexp_x0 : a * Real.exp x₀ = 1 := by
      simp only [x₀, Real.exp_neg, Real.exp_log ha, mul_inv_cancel₀ ha.ne']
    rw [h1, h2]
    calc a * (Real.exp M - Real.exp x₀) - (M - x₀)
        = a * Real.exp M - a * Real.exp x₀ - M + x₀ := by ring
      _ = a * Real.exp M - 1 - M + (-Real.log a) := by rw [hexp_x0]
      _ = a * Real.exp M - M - 1 - Real.log a := by ring

private lemma laplace_hingeDiff_neg {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hkl : ∀ r : ℝ, klimeshFn r p < klimeshFn r q)
    {A B : ℝ} (hA : 0 ≤ A)
    (hzero_left : ∀ u ≤ A, hingeDiff p q u = 0)
    (hzero_right : ∀ u ≥ B, hingeDiff p q u = 0) (α : ℝ) :
    ∫ u in A..B, hingeDiff p q u * Real.exp (-α * u) < 0 := by
  let M : ℝ := max B ((∑ i : Fin d, (-Real.log (p i))) + (∑ i : Fin d, (-Real.log (q i))))
  have hBM : B ≤ M := le_max_left _ _
  have hp_le_M : ∀ i : Fin d, -Real.log (p i) ≤ M := fun i => by
    have h1 : -Real.log (p i) ≤ ∑ j : Fin d, (-Real.log (p j)) :=
      Finset.single_le_sum (fun j _ => neg_nonneg.mpr (Real.log_nonpos (hp_pos j).le (isProbabilityVector_le_one hp j)))
        (Finset.mem_univ i)
    have hq_nn : 0 ≤ ∑ j : Fin d, (-Real.log (q j)) :=
      Finset.sum_nonneg fun j _ => neg_nonneg.mpr (Real.log_nonpos (hq_pos j).le (isProbabilityVector_le_one hq j))
    exact le_trans (by linarith) (le_max_right _ _)
  have hq_le_M : ∀ i : Fin d, -Real.log (q i) ≤ M := fun i => by
    have h1 : -Real.log (q i) ≤ ∑ j : Fin d, (-Real.log (q j)) :=
      Finset.single_le_sum (fun j _ => neg_nonneg.mpr (Real.log_nonpos (hq_pos j).le (isProbabilityVector_le_one hq j)))
        (Finset.mem_univ i)
    have hp_nn : 0 ≤ ∑ j : Fin d, (-Real.log (p j)) :=
      Finset.sum_nonneg fun j _ => neg_nonneg.mpr (Real.log_nonpos (hp_pos j).le (isProbabilityVector_le_one hp j))
    exact le_trans (by linarith) (le_max_right _ _)
  have hcont : Continuous (fun u : ℝ => hingeDiff p q u * Real.exp (-α * u)) :=
    (continuous_hingeDiff p q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hEq_0M : (∫ u in A..B, hingeDiff p q u * Real.exp (-α * u)) =
      ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * hingeDiff p q u := by
    have h1 : (∫ u in (0 : ℝ)..A, hingeDiff p q u * Real.exp (-α * u)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      intro u hu
      rw [Set.uIcc_of_le hA] at hu
      simp [hzero_left u hu.2]
    have h2 : (∫ u in B..M, hingeDiff p q u * Real.exp (-α * u)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      intro u hu
      rw [Set.uIcc_of_le hBM] at hu
      simp [hzero_right u hu.1]
    have h0B := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 A)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) A B)
    have h0M := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 B)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) B M)
    have hcomm : (∫ u in (0 : ℝ)..M, hingeDiff p q u * Real.exp (-α * u)) =
        ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * hingeDiff p q u :=
      intervalIntegral.integral_congr fun u _ => mul_comm _ _
    linarith
  rw [hEq_0M]
  have hexpand : (∫ u in (0 : ℝ)..M, Real.exp (-α * u) * hingeDiff p q u) =
      (∑ i : Fin d, ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * max (Real.exp u * p i - 1) 0) -
      (∑ i : Fin d, ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * max (Real.exp u * q i - 1) 0) := by
    have hsub : (fun u : ℝ => Real.exp (-α * u) * hingeDiff p q u) =
        (fun u => (∑ i : Fin d, Real.exp (-α * u) * max (Real.exp u * p i - 1) 0) -
                  (∑ i : Fin d, Real.exp (-α * u) * max (Real.exp u * q i - 1) 0)) := by
      ext u
      unfold hingeDiff
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    rw [hsub]
    have hp_int : ∀ i : Fin d, IntervalIntegrable
        (fun u : ℝ => Real.exp (-α * u) * max (Real.exp u * p i - 1) 0) MeasureTheory.volume 0 M := fun i =>
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (((Real.continuous_exp.mul continuous_const).sub continuous_const).max continuous_const)).intervalIntegrable 0 M
    have hq_int : ∀ i : Fin d, IntervalIntegrable
        (fun u : ℝ => Real.exp (-α * u) * max (Real.exp u * q i - 1) 0) MeasureTheory.volume 0 M := fun i =>
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (((Real.continuous_exp.mul continuous_const).sub continuous_const).max continuous_const)).intervalIntegrable 0 M
    have hp_sum_int : IntervalIntegrable
        (fun u : ℝ => ∑ i : Fin d, Real.exp (-α * u) * max (Real.exp u * p i - 1) 0)
        MeasureTheory.volume 0 M :=
      (continuous_finsetSum Finset.univ fun i _ =>
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (((Real.continuous_exp.mul continuous_const).sub continuous_const).max continuous_const)).intervalIntegrable 0 M
    have hq_sum_int : IntervalIntegrable
        (fun u : ℝ => ∑ i : Fin d, Real.exp (-α * u) * max (Real.exp u * q i - 1) 0)
        MeasureTheory.volume 0 M :=
      (continuous_finsetSum Finset.univ fun i _ =>
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (((Real.continuous_exp.mul continuous_const).sub continuous_const).max continuous_const)).intervalIntegrable 0 M
    rw [intervalIntegral.integral_sub hp_sum_int hq_sum_int,
      intervalIntegral.integral_finsetSum (fun i _ => hp_int i),
      intervalIntegral.integral_finsetSum (fun i _ => hq_int i)]
  rw [hexpand]
  have hkl_α := hkl α
  by_cases hα0 : α = 0
  · have hp_eval : ∀ i : Fin d,
        ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * max (Real.exp u * p i - 1) 0 =
          p i * Real.exp M - M - 1 - Real.log (p i) := fun i =>
      (integral_exp_mul_hinge_single (hp_pos i) (isProbabilityVector_le_one hp i) (hp_le_M i)).2.2 hα0
    have hq_eval : ∀ i : Fin d,
        ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * max (Real.exp u * q i - 1) 0 =
          q i * Real.exp M - M - 1 - Real.log (q i) := fun i =>
      (integral_exp_mul_hinge_single (hq_pos i) (isProbabilityVector_le_one hq i) (hq_le_M i)).2.2 hα0
    have hdiff : (∑ i : Fin d, (p i * Real.exp M - M - 1 - Real.log (p i))) -
        (∑ i : Fin d, (q i * Real.exp M - M - 1 - Real.log (q i))) =
        -(∑ i, Real.log (p i)) - -(∑ i, Real.log (q i)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, hq.2]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hp_eval i), Finset.sum_congr rfl (fun i _ => hq_eval i), hdiff]
    subst hα0
    unfold klimeshFn at hkl_α
    simp only [show ¬ (1 : ℝ) < 0 by norm_num, show (0 : ℝ) ≠ 1 by norm_num,
      show ¬ (0 : ℝ) < 0 by norm_num, ↓reduceIte] at hkl_α
    have hd_pos : (0 : ℝ) < (d : ℝ) :=
      Nat.cast_pos.mpr (by simpa using Fintype.card_pos_iff.mpr (isProbabilityVector_nonempty hp))
    have hlt := (div_lt_div_iff_of_pos_right hd_pos).mp hkl_α
    linarith
  · by_cases hα1 : α = 1
    · have hp_eval : ∀ i : Fin d,
          ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * max (Real.exp u * p i - 1) 0 =
            p i * M + Real.exp (-M) - p i + p i * Real.log (p i) := fun i =>
        (integral_exp_mul_hinge_single (hp_pos i) (isProbabilityVector_le_one hp i) (hp_le_M i)).2.1 hα1
      have hq_eval : ∀ i : Fin d,
          ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * max (Real.exp u * q i - 1) 0 =
            q i * M + Real.exp (-M) - q i + q i * Real.log (q i) := fun i =>
        (integral_exp_mul_hinge_single (hq_pos i) (isProbabilityVector_le_one hq i) (hq_le_M i)).2.1 hα1
      have hdiff : (∑ i : Fin d, (p i * M + Real.exp (-M) - p i + p i * Real.log (p i))) -
          (∑ i : Fin d, (q i * M + Real.exp (-M) - q i + q i * Real.log (q i))) =
          (∑ i, p i * Real.log (p i)) - (∑ i, q i * Real.log (q i)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, hq.2]
        ring
      rw [Finset.sum_congr rfl (fun i _ => hp_eval i), Finset.sum_congr rfl (fun i _ => hq_eval i), hdiff]
      subst hα1
      unfold klimeshFn at hkl_α
      simp only [show ¬ (1 : ℝ) < 1 by norm_num, ↓reduceIte] at hkl_α
      linarith
    · have hp_eval : ∀ i : Fin d,
          ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * max (Real.exp u * p i - 1) 0 =
            p i * Real.exp ((1 - α) * M) / (1 - α) + Real.exp (-α * M) / α + p i ^ α / (α * (α - 1)) := fun i =>
        (integral_exp_mul_hinge_single (hp_pos i) (isProbabilityVector_le_one hp i) (hp_le_M i)).1 hα0 hα1
      have hq_eval : ∀ i : Fin d,
          ∫ u in (0 : ℝ)..M, Real.exp (-α * u) * max (Real.exp u * q i - 1) 0 =
            q i * Real.exp ((1 - α) * M) / (1 - α) + Real.exp (-α * M) / α + q i ^ α / (α * (α - 1)) := fun i =>
        (integral_exp_mul_hinge_single (hq_pos i) (isProbabilityVector_le_one hq i) (hq_le_M i)).1 hα0 hα1
      have hdiff :
          (∑ i : Fin d, (p i * Real.exp ((1 - α) * M) / (1 - α) + Real.exp (-α * M) / α + p i ^ α / (α * (α - 1)))) -
          (∑ i : Fin d, (q i * Real.exp ((1 - α) * M) / (1 - α) + Real.exp (-α * M) / α + q i ^ α / (α * (α - 1)))) =
          ((∑ i, p i ^ α) - (∑ i, q i ^ α)) / (α * (α - 1)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hp.2, hq.2]
        ring
      rw [Finset.sum_congr rfl (fun i _ => hp_eval i), Finset.sum_congr rfl (fun i _ => hq_eval i), hdiff]
      obtain ⟨i₀, _⟩ := isProbabilityVector_exists_pos hp
      have hp_rpow : 0 < ∑ i, p i ^ α :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (hp_pos i₀) α)
          (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_pos i).le α) (Finset.mem_univ i₀))
      have hq_rpow : 0 < ∑ i, q i ^ α :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (hq_pos i₀) α)
          (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hq_pos i).le α) (Finset.mem_univ i₀))
      unfold klimeshFn at hkl_α
      by_cases hgt1 : 1 < α
      · simp only [hgt1, ↓reduceIte] at hkl_α
        have hlt := (Real.log_lt_log_iff hp_rpow hq_rpow).mp hkl_α
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) (by linarith))
      · by_cases hgt0 : 0 < α
        · simp only [hgt1, hα1, hgt0, ↓reduceIte] at hkl_α
          have hlt := (Real.log_lt_log_iff hq_rpow hp_rpow).mp (by linarith)
          have hαlt1 : α < 1 := lt_of_le_of_ne (le_of_not_gt hgt1) hα1
          exact div_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg hgt0 (by linarith))
        · simp only [hgt1, hα1, hgt0, hα0, ↓reduceIte] at hkl_α
          have hlt := (Real.log_lt_log_iff hp_rpow hq_rpow).mp hkl_α
          have hαneg : α < 0 := lt_of_le_of_ne (le_of_not_gt hgt0) hα0
          exact div_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg hαneg (by linarith))

private lemma laplace_hingeDiff_continuousOn {d : ℕ} {p q : Fin d → ℝ}
    {A B G R : ℝ} (hA_nonneg : 0 ≤ A) (hAB : A < B) (hG_nonneg : 0 ≤ G) (hR_pos : 0 < R)
    (hG_bound : ∀ u, |hingeDiff p q u| ≤ G) :
    ContinuousOn (fun α : ℝ => ∫ u in A..B, hingeDiff p q u * Real.exp (-α * u)) (Set.Icc (-R) R) := by
  rw [Metric.continuousOn_iff]
  intro α₀ hα₀ η hη
  have hB_pos : 0 < B := lt_of_le_of_lt hA_nonneg hAB
  let C_F : ℝ := (B - A) * G * B * Real.exp (R * B) + 1
  have hCF_pos : 0 < C_F := by positivity
  refine ⟨η / C_F, div_pos hη hCF_pos, fun α hα hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hf_cont : ∀ a : ℝ, Continuous (fun u : ℝ => hingeDiff p q u * Real.exp (-a * u)) := fun a =>
    (continuous_hingeDiff p q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hdiff :
      (∫ u in A..B, hingeDiff p q u * Real.exp (-α * u)) -
      (∫ u in A..B, hingeDiff p q u * Real.exp (-α₀ * u)) =
      ∫ u in A..B, hingeDiff p q u * (Real.exp (-α * u) - Real.exp (-α₀ * u)) := by
    rw [← intervalIntegral.integral_sub ((hf_cont α).intervalIntegrable A B)
      ((hf_cont α₀).intervalIntegrable A B)]
    refine intervalIntegral.integral_congr fun u _ => by ring
  have habs :
      |(∫ u in A..B, hingeDiff p q u * Real.exp (-α * u)) -
       (∫ u in A..B, hingeDiff p q u * Real.exp (-α₀ * u))| ≤
      ((B - A) * G * B * Real.exp (R * B)) * |α - α₀| := by
    rw [hdiff]
    calc |∫ u in A..B, hingeDiff p q u * (Real.exp (-α * u) - Real.exp (-α₀ * u))|
        ≤ ∫ u in A..B, |hingeDiff p q u * (Real.exp (-α * u) - Real.exp (-α₀ * u))| :=
          intervalIntegral.abs_integral_le_integral_abs hAB.le
      _ ≤ ∫ _u in A..B, (G * B * Real.exp (R * B) * |α - α₀|) := by
          refine intervalIntegral.integral_mono_on hAB.le ?_ intervalIntegrable_const ?_
          · exact (((continuous_hingeDiff p q).mul
              ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
               (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).abs).intervalIntegrable A B
          · intro u hu
            have hu_nn : 0 ≤ u := le_trans hA_nonneg hu.1
            have h1 : -α * u ≤ R * B :=
              le_trans (mul_le_mul_of_nonneg_right (by linarith [hα.1]) hu_nn)
                (mul_le_mul_of_nonneg_left hu.2 hR_pos.le)
            have h2 : -α₀ * u ≤ R * B :=
              le_trans (mul_le_mul_of_nonneg_right (by linarith [hα₀.1]) hu_nn)
                (mul_le_mul_of_nonneg_left hu.2 hR_pos.le)
            have hexp_lip := abs_exp_sub_exp_le h1 h2
            have hsub_eq : |-α * u - -α₀ * u| = u * |α - α₀| := by
              rw [show -α * u - -α₀ * u = -(α - α₀) * u by ring, abs_mul, abs_neg,
                  abs_of_nonneg hu_nn, mul_comm]
            rw [hsub_eq] at hexp_lip
            rw [abs_mul]
            calc |hingeDiff p q u| * |Real.exp (-α * u) - Real.exp (-α₀ * u)|
                ≤ G * (Real.exp (R * B) * (u * |α - α₀|)) :=
                  mul_le_mul (hG_bound u) hexp_lip (abs_nonneg _) hG_nonneg
              _ ≤ G * (Real.exp (R * B) * (B * |α - α₀|)) := by
                  refine mul_le_mul_of_nonneg_left ?_ hG_nonneg
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                  exact mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
              _ = G * B * Real.exp (R * B) * |α - α₀| := by ring
      _ = ((B - A) * G * B * Real.exp (R * B)) * |α - α₀| := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlt : ((B - A) * G * B * Real.exp (R * B)) * |α - α₀| < C_F * (η / C_F) := by
    have hle : ((B - A) * G * B * Real.exp (R * B)) * |α - α₀| ≤ C_F * |α - α₀| :=
      mul_le_mul_of_nonneg_right (by simp only [C_F]; linarith) (abs_nonneg _)
    exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_left hdist hCF_pos)
  rw [mul_div_cancel₀ _ hCF_pos.ne'] at hlt
  exact lt_of_le_of_lt habs hlt

private lemma gauss_tail_left_neg {d : ℕ} {p q : Fin d → ℝ}
    {A B ε c₀ G R σ α b₀ : ℝ} (hε_pos : 0 < ε) (hAε_le_Bε : A + ε ≤ B - ε)
    (hc₀_pos : 0 < c₀) (hG_nonneg : 0 ≤ G) (hR_pos : 0 < R) (hσ_pos : 0 < σ)
    (hR_lt : R < α) (hb₀_ge : A + ε ≤ b₀) (hb₀_le : b₀ ≤ B)
    (hR_exp : G * (B - A) < (c₀ * (ε / 3) / 2) * Real.exp (R * (ε / 3)))
    (hleft : ∀ u ≤ A + ε, hingeDiff p q u ≤ 0)
    (hneg_left : ∀ u ∈ Set.Icc (A + ε / 3) (A + 2 * ε / 3), hingeDiff p q u ≤ -c₀)
    (hG_bound : ∀ u, |hingeDiff p q u| ≤ G)
    (hgauss_half : ∀ u ∈ Set.Icc A B, (1 : ℝ) / 2 ≤ Real.exp (-u ^ 2 / (2 * σ ^ 2))) :
    ∫ u in A..b₀, hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) < 0 := by
  suffices hmul_neg : Real.exp (α * (A + ε)) *
      (∫ u in A..b₀, hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) < 0 by
    exact (mul_neg_iff.mp hmul_neg).resolve_right (fun h => not_lt_of_ge h.1.le (Real.exp_pos _)) |>.2
  rw [← intervalIntegral.integral_const_mul]
  let hfun : ℝ → ℝ := fun u =>
    hingeDiff p q u * Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))
  have hh_eq : (∫ u in A..b₀, Real.exp (α * (A + ε)) *
      (hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2)))) =
      ∫ u in A..b₀, hfun u := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hfun]
    have hexp : Real.exp (α * (A + ε)) * Real.exp (-α * u) = Real.exp (-α * (u - (A + ε))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (α * (A + ε)) * (hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        = hingeDiff p q u * (Real.exp (α * (A + ε)) * Real.exp (-α * u)) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by ring
      _ = hingeDiff p q u * Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by rw [hexp]
  rw [hh_eq]
  have hh_cont : Continuous hfun :=
    ((continuous_hingeDiff p q).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).mul
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable A (A + ε)) (hh_cont.intervalIntegrable (A + ε) b₀)]
  have hpart1 : (∫ u in A..(A + ε), hfun u) ≤ -(c₀ * (ε / 3) / 2) * Real.exp (R * (ε / 3)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hh_cont.intervalIntegrable A (A + ε / 3)) (hh_cont.intervalIntegrable (A + ε / 3) (A + ε)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hh_cont.intervalIntegrable (A + ε / 3) (A + 2 * ε / 3)) (hh_cont.intervalIntegrable (A + 2 * ε / 3) (A + ε))]
    have hnonpos : ∀ u ≤ A + ε, hfun u ≤ 0 := fun u hu =>
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hleft u hu) (Real.exp_pos _).le) (Real.exp_pos _).le
    have hi1 : (∫ u in A..(A + ε / 3), hfun u) ≤ 0 := by
      simpa [intervalIntegral.integral_zero] using
        intervalIntegral.integral_mono_on (by linarith) (hh_cont.intervalIntegrable _ _)
          intervalIntegrable_const (fun u hu => hnonpos u (by linarith [hu.2]))
    have hi3 : (∫ u in (A + 2 * ε / 3)..(A + ε), hfun u) ≤ 0 := by
      simpa [intervalIntegral.integral_zero] using
        intervalIntegral.integral_mono_on (by linarith) (hh_cont.intervalIntegrable _ _)
          intervalIntegrable_const (fun u hu => hnonpos u hu.2)
    have hi2 : (∫ u in (A + ε / 3)..(A + 2 * ε / 3), hfun u) ≤
        -(c₀ * (ε / 3) / 2) * Real.exp (R * (ε / 3)) := by
      calc (∫ u in (A + ε / 3)..(A + 2 * ε / 3), hfun u)
          ≤ ∫ _u in (A + ε / 3)..(A + 2 * ε / 3), (-(c₀ / 2) * Real.exp (R * (ε / 3))) := by
            refine intervalIntegral.integral_mono_on (by linarith) (hh_cont.intervalIntegrable _ _)
              intervalIntegrable_const fun u hu => ?_
            have hg_le : hingeDiff p q u ≤ -c₀ := hneg_left u hu
            have hexp1 : Real.exp (R * (ε / 3)) ≤ Real.exp (-α * (u - (A + ε))) :=
              Real.exp_le_exp.mpr (by nlinarith [hu.2, hR_lt])
            have hexp2 : (1 : ℝ) / 2 ≤ Real.exp (-u ^ 2 / (2 * σ ^ 2)) :=
              hgauss_half u ⟨by linarith [hu.1], by linarith [hu.2, hAε_le_Bε]⟩
            have hprod_ge : Real.exp (R * (ε / 3)) * (1 / 2) ≤
                Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) :=
              mul_le_mul hexp1 hexp2 (by positivity) (Real.exp_pos _).le
            have h1 : hingeDiff p q u * (Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ≤
                (-c₀) * (Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) :=
              mul_le_mul_of_nonneg_right hg_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
            have h2 : (-c₀) * (Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ≤
                (-c₀) * (Real.exp (R * (ε / 3)) * (1 / 2)) :=
              mul_le_mul_of_nonpos_left hprod_ge (by linarith)
            simp only [hfun, mul_assoc]
            linarith
        _ = -(c₀ * (ε / 3) / 2) * Real.exp (R * (ε / 3)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hpart2 : (∫ u in (A + ε)..b₀, hfun u) ≤ G * (B - A) := by
    calc (∫ u in (A + ε)..b₀, hfun u)
        ≤ ∫ _u in (A + ε)..b₀, G := by
          refine intervalIntegral.integral_mono_on hb₀_ge (hh_cont.intervalIntegrable _ _)
            intervalIntegrable_const fun u hu => ?_
          have hg_le : hingeDiff p q u ≤ G := le_trans (le_abs_self _) (hG_bound u)
          have hexp1 : Real.exp (-α * (u - (A + ε))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hu.1, hR_lt, hR_pos])
          have hexp2 : Real.exp (-u ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (by positivity))
          have hprod_le : Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
            nlinarith [Real.exp_pos (-α * (u - (A + ε))), Real.exp_pos (-u ^ 2 / (2 * σ ^ 2))]
          have h1 : hingeDiff p q u * (Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ≤
              G * (Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_right hg_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
          have h2 : G * (Real.exp (-α * (u - (A + ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ≤ G * 1 :=
            mul_le_mul_of_nonneg_left hprod_le hG_nonneg
          simp only [hfun, mul_assoc]
          linarith
      _ = (b₀ - (A + ε)) * G := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ G * (B - A) := by nlinarith
  linarith

private lemma gauss_tail_right_neg {d : ℕ} {p q : Fin d → ℝ}
    {A B ε c₀ G R σ α a₀ : ℝ} (hε_pos : 0 < ε) (hAε_le_Bε : A + ε ≤ B - ε)
    (hc₀_pos : 0 < c₀) (hG_nonneg : 0 ≤ G) (hR_pos : 0 < R) (hσ_pos : 0 < σ)
    (h_lt_negR : α < -R) (ha₀_ge : A ≤ a₀) (ha₀_le : a₀ ≤ B - ε)
    (hR_exp : G * (B - A) < (c₀ * (ε / 3) / 2) * Real.exp (R * (ε / 3)))
    (hright : ∀ u ≥ B - ε, hingeDiff p q u ≤ 0)
    (hneg_right : ∀ u ∈ Set.Icc (B - 2 * ε / 3) (B - ε / 3), hingeDiff p q u ≤ -c₀)
    (hG_bound : ∀ u, |hingeDiff p q u| ≤ G)
    (hgauss_half : ∀ u ∈ Set.Icc A B, (1 : ℝ) / 2 ≤ Real.exp (-u ^ 2 / (2 * σ ^ 2))) :
    ∫ u in a₀..B, hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) < 0 := by
  let β : ℝ := -α
  have hβ_gt : R < β := by simp only [β]; linarith
  suffices hmul_neg : Real.exp (-β * (B - ε)) *
      (∫ u in a₀..B, hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) < 0 by
    exact (mul_neg_iff.mp hmul_neg).resolve_right (fun h => not_lt_of_ge h.1.le (Real.exp_pos _)) |>.2
  rw [← intervalIntegral.integral_const_mul]
  let hfun : ℝ → ℝ := fun u =>
    hingeDiff p q u * Real.exp (β * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))
  have hh_eq : (∫ u in a₀..B, Real.exp (-β * (B - ε)) *
      (hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2)))) =
      ∫ u in a₀..B, hfun u := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hfun, β]
    have hexp : Real.exp (-(-α) * (B - ε)) * Real.exp (-α * u) = Real.exp (-α * (u - (B - ε))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(-α) * (B - ε)) * (hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        = hingeDiff p q u * (Real.exp (-(-α) * (B - ε)) * Real.exp (-α * u)) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by ring
      _ = hingeDiff p q u * Real.exp (-α * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by rw [hexp]
  rw [hh_eq]
  have hh_cont : Continuous hfun :=
    ((continuous_hingeDiff p q).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).mul
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable a₀ (B - ε)) (hh_cont.intervalIntegrable (B - ε) B)]
  have hpart1 : (∫ u in a₀..(B - ε), hfun u) ≤ G * (B - A) := by
    calc (∫ u in a₀..(B - ε), hfun u)
        ≤ ∫ _u in a₀..(B - ε), G := by
          refine intervalIntegral.integral_mono_on ha₀_le (hh_cont.intervalIntegrable _ _)
            intervalIntegrable_const fun u hu => ?_
          have hg_le : hingeDiff p q u ≤ G := le_trans (le_abs_self _) (hG_bound u)
          have hexp1 : Real.exp (β * (u - (B - ε))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hu.2, hβ_gt, hR_pos])
          have hexp2 : Real.exp (-u ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (by positivity))
          have hprod_le : Real.exp (β * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
            nlinarith [Real.exp_pos (β * (u - (B - ε))), Real.exp_pos (-u ^ 2 / (2 * σ ^ 2))]
          have h1 : hingeDiff p q u * (Real.exp (β * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ≤
              G * (Real.exp (β * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_right hg_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
          have h2 : G * (Real.exp (β * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ≤ G * 1 :=
            mul_le_mul_of_nonneg_left hprod_le hG_nonneg
          simp only [hfun, mul_assoc]
          linarith
      _ = ((B - ε) - a₀) * G := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ G * (B - A) := by nlinarith
  have hpart2 : (∫ u in (B - ε)..B, hfun u) ≤ -(c₀ * (ε / 3) / 2) * Real.exp (R * (ε / 3)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hh_cont.intervalIntegrable (B - ε) (B - 2 * ε / 3)) (hh_cont.intervalIntegrable (B - 2 * ε / 3) B),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hh_cont.intervalIntegrable (B - 2 * ε / 3) (B - ε / 3)) (hh_cont.intervalIntegrable (B - ε / 3) B)]
    have hnonpos : ∀ u ≥ B - ε, hfun u ≤ 0 := fun u hu =>
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hright u hu) (Real.exp_pos _).le) (Real.exp_pos _).le
    have hi1 : (∫ u in (B - ε)..(B - 2 * ε / 3), hfun u) ≤ 0 := by
      simpa [intervalIntegral.integral_zero] using
        intervalIntegral.integral_mono_on (by linarith) (hh_cont.intervalIntegrable _ _)
          intervalIntegrable_const (fun u hu => hnonpos u hu.1)
    have hi3 : (∫ u in (B - ε / 3)..B, hfun u) ≤ 0 := by
      simpa [intervalIntegral.integral_zero] using
        intervalIntegral.integral_mono_on (by linarith) (hh_cont.intervalIntegrable _ _)
          intervalIntegrable_const (fun u hu => hnonpos u (by linarith [hu.1]))
    have hi2 : (∫ u in (B - 2 * ε / 3)..(B - ε / 3), hfun u) ≤
        -(c₀ * (ε / 3) / 2) * Real.exp (R * (ε / 3)) := by
      calc (∫ u in (B - 2 * ε / 3)..(B - ε / 3), hfun u)
          ≤ ∫ _u in (B - 2 * ε / 3)..(B - ε / 3), (-(c₀ / 2) * Real.exp (R * (ε / 3))) := by
            refine intervalIntegral.integral_mono_on (by linarith) (hh_cont.intervalIntegrable _ _)
              intervalIntegrable_const fun u hu => ?_
            have hg_le : hingeDiff p q u ≤ -c₀ := hneg_right u hu
            have hexp1 : Real.exp (R * (ε / 3)) ≤ Real.exp (β * (u - (B - ε))) :=
              Real.exp_le_exp.mpr (by nlinarith [hu.1, hβ_gt])
            have hexp2 : (1 : ℝ) / 2 ≤ Real.exp (-u ^ 2 / (2 * σ ^ 2)) :=
              hgauss_half u ⟨by linarith [hu.1, hAε_le_Bε], by linarith [hu.2]⟩
            have hprod_ge : Real.exp (R * (ε / 3)) * (1 / 2) ≤
                Real.exp (β * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) :=
              mul_le_mul hexp1 hexp2 (by positivity) (Real.exp_pos _).le
            have h1 : hingeDiff p q u * (Real.exp (β * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ≤
                (-c₀) * (Real.exp (β * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) :=
              mul_le_mul_of_nonneg_right hg_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
            have h2 : (-c₀) * (Real.exp (β * (u - (B - ε))) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) ≤
                (-c₀) * (Real.exp (R * (ε / 3)) * (1 / 2)) :=
              mul_le_mul_of_nonpos_left hprod_ge (by linarith)
            simp only [hfun, mul_assoc]
            linarith
        _ = -(c₀ * (ε / 3) / 2) * Real.exp (R * (ε / 3)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  linarith

private lemma catalytic_majorization_positive_of_klimesh {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hneq : ¬ IsPermEquivalent p q)
    (hkl : ∀ r : ℝ, klimeshFn r p < klimeshFn r q) :
    CatalyticallyMajorized p q := by
  obtain ⟨A, B, ε, c₁, c₂, hA_nonneg, hAB, hε_pos, hAε_le_Bε, hc₁_pos, hc₂_pos,
    hzero_left, hzero_right, hleft, hright, hneg_left, hneg_right⟩ :=
    hingeDiff_support_and_tails hp hq hp_pos hq_pos hneq hkl
  obtain ⟨G, _Cg, hG_nonneg, _hCg_nonneg, hG_bound, _hCg_lip⟩ :=
    hingeDiff_bounded_and_lipschitz hp hq
  let c₀ : ℝ := min c₁ c₂
  have hc₀_pos : 0 < c₀ := lt_min hc₁_pos hc₂_pos
  have hc₀_le1 : c₀ ≤ c₁ := min_le_left _ _
  have hc₀_le2 : c₀ ≤ c₂ := min_le_right _ _
  let Ktail : ℝ := 2 * (G * (B - A) + 1) / (c₀ * (ε / 3))
  have hKtail_pos : 0 < Ktail := by positivity
  let R : ℝ := max 1 ((3 / ε) * Real.log Ktail + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_exp : G * (B - A) < (c₀ * (ε / 3) / 2) * Real.exp (R * (ε / 3)) := by
    have hRge : (3 / ε) * Real.log Ktail + 1 ≤ R := le_max_right _ _
    have hmul : Real.log Ktail < R * (ε / 3) := by
      have h1 : (3 / ε) * Real.log Ktail < R := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 (show 0 < ε / 3 by positivity)
      have h3 : (3 / ε) * Real.log Ktail * (ε / 3) = Real.log Ktail := by
        field_simp [hε_pos.ne']
      linarith
    have hexp_gt : Ktail < Real.exp (R * (ε / 3)) := by
      calc Ktail = Real.exp (Real.log Ktail) := (Real.exp_log hKtail_pos).symm
        _ < Real.exp (R * (ε / 3)) := Real.exp_lt_exp.mpr hmul
    have hprod := mul_lt_mul_of_pos_left hexp_gt (show 0 < c₀ * (ε / 3) / 2 by positivity)
    have hsimp : (c₀ * (ε / 3) / 2) * Ktail = G * (B - A) + 1 := by
      simp only [Ktail]
      field_simp [hc₀_pos.ne', hε_pos.ne']
    linarith
  let F : ℝ → ℝ := fun α => ∫ u in A..B, hingeDiff p q u * Real.exp (-α * u)
  have hF_neg : ∀ α : ℝ, F α < 0 :=
    laplace_hingeDiff_neg hp hq hp_pos hq_pos hkl hA_nonneg hzero_left hzero_right
  have hF_cont : ContinuousOn F (Set.Icc (-R) R) :=
    laplace_hingeDiff_continuousOn hA_nonneg hAB hG_nonneg hR_pos hG_bound
  obtain ⟨α₀, _hα₀_mem, hα₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) hF_cont
  let δ : ℝ := -F α₀
  have hδ_pos : 0 < δ := neg_pos.mpr (hF_neg α₀)
  have hF_le : ∀ α ∈ Set.Icc (-R) R, F α ≤ -δ := fun α hα => by
    have hle : F α ≤ F α₀ := hα₀_max hα
    linarith
  let σ : ℝ := max 1 (max B ((B - A) * G * Real.exp (R * B) * B ^ 2 / δ + 1))
  have hσ_ge1 : 1 ≤ σ := le_max_left _ _
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ_ge1
  have hσ_geB : B ≤ σ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hσ_err : (B - A) * G * Real.exp (R * B) * (B ^ 2 / (2 * σ ^ 2)) < δ / 2 := by
    have hσ_ge3 : (B - A) * G * Real.exp (R * B) * B ^ 2 / δ + 1 ≤ σ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hσ_sq : (B - A) * G * Real.exp (R * B) * B ^ 2 / δ < σ ^ 2 := by nlinarith
    rw [div_lt_iff₀ hδ_pos] at hσ_sq
    have h2σ : 0 < 2 * σ ^ 2 := by positivity
    rw [show (B - A) * G * Real.exp (R * B) * (B ^ 2 / (2 * σ ^ 2)) =
        ((B - A) * G * Real.exp (R * B) * B ^ 2) / (2 * σ ^ 2) by ring, div_lt_iff₀ h2σ]
    linarith
  have hgauss_half : ∀ u ∈ Set.Icc A B, (1 : ℝ) / 2 ≤ Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
    intro u hu
    have hu_nn : 0 ≤ u := le_trans hA_nonneg hu.1
    have ht_le : u ^ 2 / (2 * σ ^ 2) ≤ 1 / 2 := by
      have hsq : u ^ 2 ≤ σ ^ 2 := by nlinarith [hu.2, hσ_geB]
      rw [div_le_div_iff₀ (by positivity : 0 < 2 * σ ^ 2) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h1 := Real.add_one_le_exp (-u ^ 2 / (2 * σ ^ 2))
    have hneg_eq : -u ^ 2 / (2 * σ ^ 2) = -(u ^ 2 / (2 * σ ^ 2)) := by ring
    linarith
  have hRσ_nn : 0 ≤ R * σ ^ 2 := by positivity
  let L : ℝ := R * σ ^ 2 + B + 1
  have hL_pos : 0 < L := by
    have hB_pos : 0 < B := lt_of_le_of_lt hA_nonneg hAB
    positivity
  refine catalytic_of_gauss_trunc_neg hp hq hε_pos hσ_pos hL_pos hleft hright ?_
  intro x hx
  have hshift :
      (∫ y in (-L)..L, hingeDiff p q (x + y) * Real.exp (-y ^ 2 / (2 * σ ^ 2))) =
      ∫ u in (x - L)..(x + L), hingeDiff p q u * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2)) := by
    let f : ℝ → ℝ := fun u => hingeDiff p q u * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2))
    have hcomp := intervalIntegral.integral_comp_add_left (f := f) (a := -L) (b := L) x
    have hfun : (fun y : ℝ => f (x + y)) = (fun y : ℝ => hingeDiff p q (x + y) * Real.exp (-y ^ 2 / (2 * σ ^ 2))) := by
      ext y; simp only [f]; congr 3; ring
    rw [hfun, show x + -L = x - L by ring] at hcomp
    exact hcomp
  rw [hshift]
  let a₀ : ℝ := max A (x - L)
  let b₀ : ℝ := min B (x + L)
  have hf_cont : Continuous (fun u : ℝ => hingeDiff p q u * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2))) :=
    (continuous_hingeDiff p q).mul
      (Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const _))
  have htrim :
      (∫ u in (x - L)..(x + L), hingeDiff p q u * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2))) =
      ∫ u in a₀..b₀, hingeDiff p q u * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2)) := by
    have h1 : (∫ u in (x - L)..a₀, hingeDiff p q u * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2))) = 0 := by
      by_cases hle : x - L ≤ A
      · have ha₀_eq : a₀ = A := max_eq_left hle
        rw [ha₀_eq, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
        intro u hu
        rw [Set.uIcc_of_le hle] at hu
        simp [hzero_left u hu.2]
      · have ha₀_eq : a₀ = x - L := max_eq_right (le_of_not_ge hle)
        rw [ha₀_eq, intervalIntegral.integral_same]
    have h2 : (∫ u in b₀..(x + L), hingeDiff p q u * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2))) = 0 := by
      by_cases hle : B ≤ x + L
      · have hb₀_eq : b₀ = B := min_eq_left hle
        rw [hb₀_eq, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
        intro u hu
        rw [Set.uIcc_of_le hle] at hu
        simp [hzero_right u hu.1]
      · have hb₀_eq : b₀ = x + L := min_eq_right (le_of_not_ge hle)
        rw [hb₀_eq, intervalIntegral.integral_same]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - L) a₀)
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) a₀ b₀)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - L) b₀)
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) b₀ (x + L))
    linarith
  rw [htrim]
  let α : ℝ := -x / σ ^ 2
  have hfactor :
      (∫ u in a₀..b₀, hingeDiff p q u * Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2))) =
      Real.exp (-x ^ 2 / (2 * σ ^ 2)) *
        (∫ u in a₀..b₀, hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hexp : Real.exp (-(u - x) ^ 2 / (2 * σ ^ 2)) =
        Real.exp (-x ^ 2 / (2 * σ ^ 2)) * (Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; simp only [α]; field_simp [hσ_pos.ne']; ring
    rw [hexp]; ring
  rw [hfactor]
  refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
  by_cases hα_mid : α ∈ Set.Icc (-R) R
  · have hx_lo : -R * σ ^ 2 ≤ x := by
      have h1 : α ≤ R := hα_mid.2
      simp only [α] at h1
      rw [div_le_iff₀ (sq_pos_of_pos hσ_pos)] at h1; linarith
    have hx_hi : x ≤ R * σ ^ 2 := by
      have h1 : -R ≤ α := hα_mid.1
      simp only [α] at h1
      rw [le_div_iff₀ (sq_pos_of_pos hσ_pos)] at h1; linarith
    have ha₀_eq : a₀ = A := max_eq_left (by simp only [L]; linarith)
    have hb₀_eq : b₀ = B := min_eq_left (by simp only [L]; linarith)
    rw [ha₀_eq, hb₀_eq]
    have hg_int : IntervalIntegrable
        (fun u : ℝ => hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        MeasureTheory.volume A B :=
      (((continuous_hingeDiff p q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))).intervalIntegrable A B
    have hF_int : IntervalIntegrable
        (fun u : ℝ => hingeDiff p q u * Real.exp (-α * u)) MeasureTheory.volume A B :=
      ((continuous_hingeDiff p q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable A B
    have hdiff :
        (∫ u in A..B, hingeDiff p q u * Real.exp (-α * u) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) - F α =
        ∫ u in A..B, hingeDiff p q u * Real.exp (-α * u) * (Real.exp (-u ^ 2 / (2 * σ ^ 2)) - 1) := by
      unfold F
      rw [← intervalIntegral.integral_sub hg_int hF_int]
      refine intervalIntegral.integral_congr fun u _ => by ring
    have herr :
        |∫ u in A..B, hingeDiff p q u * Real.exp (-α * u) * (Real.exp (-u ^ 2 / (2 * σ ^ 2)) - 1)| ≤
        (B - A) * G * Real.exp (R * B) * (B ^ 2 / (2 * σ ^ 2)) := by
      calc |∫ u in A..B, hingeDiff p q u * Real.exp (-α * u) * (Real.exp (-u ^ 2 / (2 * σ ^ 2)) - 1)|
          ≤ ∫ u in A..B, |hingeDiff p q u * Real.exp (-α * u) * (Real.exp (-u ^ 2 / (2 * σ ^ 2)) - 1)| :=
            intervalIntegral.abs_integral_le_integral_abs hAB.le
        _ ≤ ∫ _u in A..B, (G * Real.exp (R * B) * (B ^ 2 / (2 * σ ^ 2))) := by
            refine intervalIntegral.integral_mono_on hAB.le ?_ intervalIntegrable_const ?_
            · exact (((continuous_hingeDiff p q).mul
                (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
                ((Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _)).sub continuous_const)).abs.intervalIntegrable A B
            · intro u hu
              have hu_nn : 0 ≤ u := le_trans hA_nonneg hu.1
              have h1 : Real.exp (-α * u) ≤ Real.exp (R * B) :=
                Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_right (by linarith [hα_mid.1]) hu_nn)
                  (mul_le_mul_of_nonneg_left hu.2 hR_pos.le))
              have h2 : |Real.exp (-u ^ 2 / (2 * σ ^ 2)) - 1| ≤ B ^ 2 / (2 * σ ^ 2) := by
                have hle1 : Real.exp (-u ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (by positivity))
                rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
                have h3 := Real.add_one_le_exp (-u ^ 2 / (2 * σ ^ 2))
                have hsq : u ^ 2 / (2 * σ ^ 2) ≤ B ^ 2 / (2 * σ ^ 2) :=
                  div_le_div_of_nonneg_right (by nlinarith [hu.2]) (by positivity)
                have hneg_eq : -u ^ 2 / (2 * σ ^ 2) = -(u ^ 2 / (2 * σ ^ 2)) := by ring
                linarith
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul (mul_le_mul (hG_bound u) h1 (Real.exp_pos _).le hG_nonneg) h2 (abs_nonneg _) (by positivity)
        _ = (B - A) * G * Real.exp (R * B) * (B ^ 2 / (2 * σ ^ 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hle_diff := le_trans (le_abs_self _) herr
    linarith [hF_le α hα_mid]
  · have hcases : R < α ∨ α < -R := by
      by_contra h
      push Not at h
      exact hα_mid ⟨h.2, h.1⟩
    rcases hcases with hR_lt | h_lt_negR
    · have hx_lt : x < -R * σ ^ 2 := by
        simp only [α] at hR_lt
        rw [lt_div_iff₀ (sq_pos_of_pos hσ_pos)] at hR_lt; linarith
      have ha₀_eq : a₀ = A := max_eq_left (by simp only [L]; linarith)
      rw [ha₀_eq]
      exact gauss_tail_left_neg hε_pos hAε_le_Bε hc₀_pos hG_nonneg hR_pos hσ_pos hR_lt
        (le_min (by linarith) (by linarith [hx.1])) (min_le_left _ _) hR_exp hleft
        (fun u hu => le_trans (hneg_left u hu) (by linarith)) hG_bound hgauss_half
    · have hx_gt : R * σ ^ 2 < x := by
        simp only [α] at h_lt_negR
        rw [div_lt_iff₀ (sq_pos_of_pos hσ_pos)] at h_lt_negR; linarith
      have hb₀_eq : b₀ = B := min_eq_left (by simp only [L]; linarith)
      rw [hb₀_eq]
      exact gauss_tail_right_neg hε_pos hAε_le_Bε hc₀_pos hG_nonneg hR_pos hσ_pos h_lt_negR
        (le_max_left _ _) (max_le (by linarith) (by linarith [hx.2])) hR_exp hright
        (fun u hu => le_trans (hneg_right u hu) (by linarith)) hG_bound hgauss_half

/-! ## Section 6: Reduction of the Zero-Entry Case to the Strictly Positive Case -/

private lemma catalyticallyMajorized_of_catalyticallyMajorized_of_majorized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p q' q : ι → ℝ}
    (h1 : CatalyticallyMajorized p q') (h2 : Majorized q' q) :
    CatalyticallyMajorized p q := by
  rcases h1 with ⟨c, r, hr, hmaj1⟩
  rcases h2 with ⟨D, hD, hDq⟩
  let K : Matrix (ι × Fin c) (ι × Fin c) ℝ :=
    Matrix.of fun a b => if a.2 = b.2 then D a.1 b.1 else 0
  have hK : K ∈ doublyStochastic ℝ (ι × Fin c) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · simp only [K, Matrix.of_apply]
      split_ifs
      · exact hD.1 a.1 b.1
      · exact le_rfl
    · simp only [K, Matrix.of_apply, Fintype.sum_prod_type]
      have hrow : ∀ i : ι, ∑ j : Fin c, (if a.2 = j then D a.1 i else 0) = D a.1 i := fun i => by
        simp [Finset.sum_ite_eq]
      simp only [hrow]
      exact sum_row_of_mem_doublyStochastic hD a.1
    · simp only [K, Matrix.of_apply, Fintype.sum_prod_type]
      have hcol : ∀ i : ι, ∑ j : Fin c, (if j = b.2 then D i b.1 else 0) = D i b.1 := fun i => by
        simp [Finset.sum_ite_eq']
      simp only [hcol]
      exact sum_col_of_mem_doublyStochastic hD b.1
  have hKq : K *ᵥ tensorProd q r = tensorProd q' r := by
    ext ⟨i, k⟩
    simp only [K, Matrix.mulVec, dotProduct, Matrix.of_apply, tensorProd, Fintype.sum_prod_type]
    have hinner : ∀ j : ι, ∑ l : Fin c, (if k = l then D i j else 0) * (q j * r l) =
        D i j * (q j * r k) := fun j => by
      simp [ite_mul, zero_mul]
    simp only [hinner]
    have hpull : ∑ j : ι, D i j * (q j * r k) = (∑ j : ι, D i j * q j) * r k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]
    have hi : (D *ᵥ q) i = q' i := congr_fun hDq i
    simpa [Matrix.mulVec, dotProduct] using congr_arg (· * r k) hi
  exact ⟨c, r, hr, majorized_trans hmaj1 ⟨K, hK, hKq⟩⟩

private lemma rpow_sub_rpow_abs_le {a h r s₁ s₂ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hh0 : 0 ≤ h) (hh : h ≤ a / 2) (hs₁ : 0 < s₁) (hr1 : s₁ ≤ r) (hr2 : r ≤ s₂) :
    |(a - h) ^ r - a ^ r| ≤ s₂ * max ((a / 2) ^ (s₁ - 1)) 1 * h := by
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le hs₁ (le_trans hr1 hr2)
  by_cases hh_eq : h = 0
  · subst hh_eq; simp
  · have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh_eq)
    have hah_pos : 0 < a - h := by linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ r) (Set.Icc (a - h) a) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le hah_pos hx.1).ne'
    have hderiv : ∀ x ∈ Set.Ioo (a - h) a, HasDerivAt (fun t : ℝ => t ^ r) (r * x ^ (r - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hah_pos hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ r)
      (fun x : ℝ => r * x ^ (r - 1)) (by linarith : a - h < a) hcont hderiv
    have hsub_eq : a - (a - h) = h := by ring
    rw [hsub_eq, eq_div_iff hh_pos.ne'] at hslope
    have hξ_pos : 0 < ξ := lt_trans hah_pos hξ.1
    have hξ_ge : a / 2 ≤ ξ := by linarith [hξ.1]
    have hξ_le1 : ξ ≤ 1 := le_trans hξ.2.le ha1
    have hpow_le : ξ ^ (r - 1) ≤ max ((a / 2) ^ (s₁ - 1)) 1 := by
      by_cases hr_ge1 : 1 ≤ r
      · exact le_trans (Real.rpow_le_one hξ_pos.le hξ_le1 (by linarith)) (le_max_right _ _)
      · have hr_lt1 : r < 1 := lt_of_not_ge hr_ge1
        have h1 : ξ ^ (r - 1) ≤ (a / 2) ^ (r - 1) := by
          rw [show r - 1 = -(1 - r) by ring, Real.rpow_neg hξ_pos.le,
              Real.rpow_neg (by positivity : 0 ≤ a / 2),
              ← Real.inv_rpow hξ_pos.le, ← Real.inv_rpow (by positivity : 0 ≤ a / 2)]
          exact Real.rpow_le_rpow (inv_nonneg.mpr hξ_pos.le)
            (inv_anti₀ (by positivity) hξ_ge) (by linarith)
        have h2 : (a / 2) ^ (r - 1) ≤ (a / 2) ^ (s₁ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by linarith)
        exact le_trans (le_trans h1 h2) (le_max_left _ _)
    have hr_pos : 0 < r := lt_of_lt_of_le hs₁ hr1
    rw [abs_sub_comm, ← hslope, abs_mul, abs_mul, abs_of_pos hr_pos,
        abs_of_nonneg (Real.rpow_nonneg hξ_pos.le (r - 1)), abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hr2 hpow_le (Real.rpow_nonneg hξ_pos.le (r - 1)) hs₂_pos.le) hh_pos.le

private lemma hasDerivAt_log_sum_rpow {d : ℕ} {v : Fin d → ℝ}
    (hv : IsProbabilityVector v) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => Real.log (∑ i : Fin d, v i ^ t))
      ((∑ i : Fin d, v i ^ r * Real.log (v i)) / (∑ i : Fin d, v i ^ r)) r := by
  have hsum_deriv : HasDerivAt (fun t : ℝ => ∑ i : Fin d, v i ^ t)
      (∑ i : Fin d, v i ^ r * Real.log (v i)) r := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    by_cases hvi : v i = 0
    · have hev : (fun t : ℝ => v i ^ t) =ᶠ[nhds r] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hr] with t ht
        simp [hvi, Real.zero_rpow ht.ne']
      have h0 : HasDerivAt (fun t : ℝ => v i ^ t) 0 r :=
        (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
      have hterm : v i ^ r * Real.log (v i) = 0 := by simp [hvi, Real.zero_rpow hr.ne']
      rwa [hterm]
    · have hpos : 0 < v i := lt_of_le_of_ne (hv.1 i) (Ne.symm hvi)
      have h1 := (hasDerivAt_id r).const_rpow hpos
      simp only [id_eq, mul_one] at h1
      rwa [mul_comm] at h1
  exact hsum_deriv.log (sum_rpow_pos_of_prob hv).ne'

private lemma mul_rpow_log_bound {x r : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr : (1 : ℝ) / 2 ≤ r) :
    |x ^ r * Real.log x| ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  by_cases hx : x = 0
  · subst hx
    simp [Real.zero_rpow (by linarith : r ≠ 0)]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx1
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le r), abs_of_nonpos hlog_nonpos]
    have hu_pos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
    have hlog_u : -Real.log (x ^ ((1 : ℝ) / 4)) ≤ (x ^ ((1 : ℝ) / 4))⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at h1
      linarith
    have hlog_x : x ^ ((1 : ℝ) / 4) * (-Real.log x) ≤ 4 := by
      rw [Real.log_rpow hx_pos] at hlog_u
      have h2 := mul_le_mul_of_nonneg_left hlog_u hu_pos.le
      rw [mul_inv_cancel₀ hu_pos.ne'] at h2
      linarith
    have hxr_le : x ^ r ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
      calc x ^ r ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hr
        _ = x ^ ((1 : ℝ) / 4 + (1 : ℝ) / 4) := by norm_num
        _ = x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := Real.rpow_add hx_pos _ _
    calc x ^ r * (-Real.log x)
        ≤ (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) * (-Real.log x) :=
          mul_le_mul_of_nonneg_right hxr_le (neg_nonneg.mpr hlog_nonpos)
      _ = x ^ ((1 : ℝ) / 4) * (x ^ ((1 : ℝ) / 4) * (-Real.log x)) := by ring
      _ ≤ x ^ ((1 : ℝ) / 4) * 4 := mul_le_mul_of_nonneg_left hlog_x hu_pos.le
      _ = 4 * x ^ ((1 : ℝ) / 4) := by ring

private noncomputable def zeroQShift {d : ℕ} (q : Fin d → ℝ) (i_min : Fin d) (z : ℕ) (δ : ℝ) :
    Fin d → ℝ :=
  fun i => if i = i_min then q i_min - (z : ℝ) * δ else if q i = 0 then δ else q i

private lemma zero_q_sort_pos_iff {d : ℕ} {q : Fin d → ℝ}
    :
    ∀ j : Fin d, 0 < q (Tuple.sort (-q) j) ↔ j.1 < (Finset.univ.filter fun i : Fin d => 0 < q i).card := by
  let σq : Equiv.Perm (Fin d) := Tuple.sort (-q)
  let m : ℕ := (Finset.univ.filter fun i : Fin d => 0 < q i).card
  have hq_anti : Antitone (q ∘ σq) := fun i j hij => by
    have h := Tuple.monotone_sort (-q) hij
    simp only [Function.comp_apply, Pi.neg_apply, neg_le_neg_iff] at h ⊢
    exact h
  have hm_le_d : m ≤ d := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin d => 0 < q i)
  let T : Finset (Fin d) := Finset.univ.filter fun j => 0 < q (σq j)
  let U : Finset (Fin d) := Finset.univ.filter fun j => j.1 < m
  have hT_card : T.card = m := by
    refine Finset.card_bij (fun j _ => σq j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact σq.injective h
    · intro i hi
      refine ⟨σq.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σq.apply_symm_apply i⟩
      simpa using (Finset.mem_filter.mp hi).2
  have hU_card : U.card = m := by
    rw [← Fintype.card_fin m, ← Finset.card_univ]
    refine Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; apply Fin.ext; simpa using congr_arg Fin.val h
    · intro k _
      refine ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
  have hsub : T ⊆ U := by
    intro j hj
    by_contra hnot
    have hm_le : m ≤ j.1 := not_lt.mp (by simpa [U] using hnot)
    have hge_sub : (Finset.univ.filter fun i : Fin d => i.1 ≤ j.1) ⊆ T := by
      intro i hi
      have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (hq_anti hij)⟩
    have hcard_le : (Finset.univ.filter fun i : Fin d => i.1 ≤ j.1).card ≤ m := by
      rw [← hT_card]; exact Finset.card_le_card hge_sub
    have hcard_eq : (Finset.univ.filter fun i : Fin d => i.1 ≤ j.1).card = j.1 + 1 := by
      rw [← Fintype.card_fin (j.1 + 1), ← Finset.card_univ]
      refine Finset.card_bij (fun i hi => (⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩ : Fin (j.1 + 1))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; apply Fin.ext; simpa using congr_arg Fin.val h
      · intro k _
        refine ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp k.2⟩, rfl⟩
    omega
  have hEq : T = U := Finset.eq_of_subset_of_card_le hsub (by rw [hT_card, hU_card])
  intro j
  have := Finset.ext_iff.mp hEq j
  simpa [T, U, σq, m] using this

private lemma zeroQShift_prob_and_maj {d : ℕ} {q : Fin d → ℝ}
    (hq : IsProbabilityVector q) {i_min : Fin d} {z : ℕ} {δ : ℝ}
    (hz_eq : z = (Finset.univ.filter fun i : Fin d => q i = 0).card)
    (hz_pos : 0 < z) (ha_pos : 0 < q i_min) (hδ_pos : 0 < δ) (hδ_le : (z : ℝ) * δ ≤ q i_min / 2) :
    (∀ i, 0 < zeroQShift q i_min z δ i) ∧
    IsProbabilityVector (zeroQShift q i_min z δ) ∧
    Majorized (zeroQShift q i_min z δ) q ∧
    (∀ r : ℝ, 0 < r →
      (∑ i : Fin d, zeroQShift q i_min z δ i ^ r) - (∑ i : Fin d, q i ^ r) =
        ((q i_min - (z : ℝ) * δ) ^ r - q i_min ^ r) + (z : ℝ) * δ ^ r) := by
  let a : ℝ := q i_min
  let q_δ := zeroQShift q i_min z δ
  have hqδ_pos : ∀ i : Fin d, 0 < q_δ i := fun i => by
    simp only [q_δ, zeroQShift]
    split_ifs with h1 h2
    · linarith
    · exact hδ_pos
    · exact lt_of_le_of_ne (hq.1 i) (Ne.symm h2)
  have hqδ_prob : IsProbabilityVector q_δ := by
    refine ⟨fun i => (hqδ_pos i).le, ?_⟩
    have hdiff : ∑ i : Fin d, (q_δ i - q i) = 0 := by
      have hterm : ∀ i : Fin d, q_δ i - q i =
          (if i = i_min then -(z : ℝ) * δ else 0) + (if q i = 0 then δ else 0) := fun i => by
        simp only [q_δ, zeroQShift]
        by_cases h1 : i = i_min
        · subst h1; simp [ha_pos.ne']
        · by_cases h2 : q i = 0 <;> simp [h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin d, (if i = i_min then -(z : ℝ) * δ else 0) = -(z : ℝ) * δ := by simp
      have hs2 : ∑ i : Fin d, (if q i = 0 then δ else 0) = (z : ℝ) * δ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← hz_eq]
      rw [hs1, hs2]; ring
    rw [Finset.sum_sub_distrib, hq.2] at hdiff
    linarith
  have hqδ_maj : Majorized q_δ q := by
    let t : ℝ := δ / a
    have ht_pos : 0 < t := div_pos hδ_pos ha_pos
    have hzt_le : (z : ℝ) * t ≤ 1 := by
      simp only [t]; rw [← mul_div_assoc, div_le_one ha_pos]; linarith
    have ht_le1 : t ≤ 1 := by
      have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
      nlinarith
    let D : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
      if i = i_min then
        if j = i_min then 1 - (z : ℝ) * t else if q j = 0 then t else 0
      else if q i = 0 then
        if j = i_min then t else if j = i then 1 - t else 0
      else
        if j = i then 1 else 0
    have hD_symm : ∀ i j, D i j = D j i := fun i j => by
      simp only [D, Matrix.of_apply]
      by_cases hi : i = i_min <;> by_cases hj : j = i_min
      · simp [hi, hj]
      · subst hi
        by_cases hqj : q j = 0
        · simp [hj, hqj]
        · simp [hj, Ne.symm hj, hqj]
      · subst hj
        by_cases hqi : q i = 0
        · simp [hi, hqi]
        · simp [hi, Ne.symm hi, hqi]
      · by_cases hqi : q i = 0 <;> by_cases hqj : q j = 0
        · by_cases hij : i = j <;> simp [hi, hj, hqi, hqj, hij, eq_comm]
        · have hij : i ≠ j := fun h => hqj (h ▸ hqi)
          simp [hi, hj, hqi, hqj, hij, hij.symm]
        · have hij : i ≠ j := fun h => hqi (h ▸ hqj)
          simp [hi, hj, hqi, hqj, hij, hij.symm]
        · by_cases hij : i = j <;> simp [hi, hj, hqi, hqj, hij, eq_comm]
    have hD_row : ∀ i : Fin d, ∑ j : Fin d, D i j = 1 := fun i => by
      simp only [D, Matrix.of_apply]
      by_cases hi : i = i_min
      · simp only [hi, ↓reduceIte]
        have hsplit : ∀ j : Fin d, (if j = i_min then 1 - (z : ℝ) * t else if q j = 0 then t else 0) =
            (if j = i_min then 1 - (z : ℝ) * t else 0) + (if q j = 0 then t else 0) := fun j => by
          by_cases hj : j = i_min
          · subst hj; simp [ha_pos.ne']
          · by_cases hqj : q j = 0 <;> simp [hj, hqj]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        have hs1 : ∑ j : Fin d, (if j = i_min then 1 - (z : ℝ) * t else 0) = 1 - (z : ℝ) * t := by simp
        have hs2 : ∑ j : Fin d, (if q j = 0 then t else 0) = (z : ℝ) * t := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← hz_eq]
        rw [hs1, hs2]; ring
      · simp only [hi, ↓reduceIte]
        by_cases hqi : q i = 0
        · simp only [hqi, ↓reduceIte]
          have hsplit : ∀ j : Fin d, (if j = i_min then t else if j = i then 1 - t else 0) =
              (if j = i_min then t else 0) + (if j = i then 1 - t else 0) := fun j => by
            by_cases hj1 : j = i_min
            · subst hj1; simp [Ne.symm hi]
            · by_cases hj2 : j = i <;> simp [hj1, hj2, hi]
          simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp
        · simp [hqi]
    refine ⟨D, ?_, ?_⟩
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j => ?_, hD_row, fun j => by simp_rw [hD_symm _ j]; exact hD_row j⟩
      simp only [D, Matrix.of_apply]; split_ifs <;> linarith
    · ext i
      simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply, q_δ, zeroQShift]
      by_cases hi : i = i_min
      · simp only [hi, ↓reduceIte]
        have hterm : ∀ j : Fin d, (if j = i_min then 1 - (z : ℝ) * t else if q j = 0 then t else 0) * q j =
            if j = i_min then (1 - (z : ℝ) * t) * a else 0 := fun j => by
          by_cases hj : j = i_min
          · subst hj; simp [a]
          · by_cases hqj : q j = 0 <;> simp [hj, hqj]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, t, a]
        field_simp [ha_pos.ne']
      · simp only [hi, ↓reduceIte]
        by_cases hqi : q i = 0
        · simp only [hqi, ↓reduceIte]
          have hterm : ∀ j : Fin d, (if j = i_min then t else if j = i then 1 - t else 0) * q j =
              if j = i_min then t * a else 0 := fun j => by
            by_cases hj1 : j = i_min
            · subst hj1; simp [a]
            · by_cases hj2 : j = i
              · subst hj2; simp [hj1, hqi]
              · simp [hj1, hj2]
          simp_rw [hterm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, t, a]
          exact div_mul_cancel₀ δ ha_pos.ne'
        · simp [hqi]
  refine ⟨hqδ_pos, hqδ_prob, hqδ_maj, fun r hr => ?_⟩
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin d, zeroQShift q i_min z δ i ^ r - q i ^ r =
      (if i = i_min then (q i_min - (z : ℝ) * δ) ^ r - q i_min ^ r else 0) +
      (if q i = 0 then δ ^ r else 0) := fun i => by
    simp only [zeroQShift]
    by_cases h1 : i = i_min
    · subst h1; simp [ha_pos.ne']
    · by_cases h2 : q i = 0
      · simp [h1, h2, Real.zero_rpow hr.ne']
      · simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin d, (if i = i_min then (q i_min - (z : ℝ) * δ) ^ r - q i_min ^ r else 0) =
      (q i_min - (z : ℝ) * δ) ^ r - q i_min ^ r := by simp
  have hs2 : ∑ i : Fin d, (if q i = 0 then δ ^ r else 0) = (z : ℝ) * δ ^ r := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← hz_eq]
  rw [hs1, hs2]

private lemma zeroQShift_klimesh_nonpos_and_small {d : ℕ} {p q : Fin d → ℝ}
    (hq : IsProbabilityVector q)
    (hp_pos : ∀ i, 0 < p i) {i_min : Fin d} {m z : ℕ} {p_min δ r₁ : ℝ}
    (hm_eq : m = (Finset.univ.filter fun i : Fin d => 0 < q i).card)
    (hz_eq : z = (Finset.univ.filter fun i : Fin d => q i = 0).card)
    (hmz : m + z = d) (hz_pos : 0 < z) (hd_ge2 : 2 ≤ d)
    (ha_pos : 0 < q i_min) (hq_zero : ∃ i, q i = 0)
    (hp_min_pos : 0 < p_min) (hp_min_lt1 : p_min < 1) (hp_min_le : ∀ i, p_min ≤ p i)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hδ_lt_pmin : δ < p_min ^ (2 * d))
    (hqδ_pos : ∀ i, 0 < zeroQShift q i_min z δ i)
    (hqδ_prob : IsProbabilityVector (zeroQShift q i_min z δ))
    (hr₁_le_half : r₁ ≤ 1 / 2) (hr₁_le_bound : r₁ ≤ 1 / (4 * (d : ℝ) * (-Real.log p_min)))
    {r : ℝ} (hr_le : r ≤ r₁) :
    klimeshFn r p < klimeshFn r (zeroQShift q i_min z δ) := by
  let q_δ := zeroQShift q i_min z δ
  let ap : ℝ := -Real.log p_min
  have hap_pos : 0 < ap := neg_pos.mpr (Real.log_neg hp_min_pos hp_min_lt1)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  by_cases hr0 : r ≤ 0
  · have hnot1 : ¬ 1 < r := by linarith
    have hne1 : r ≠ 1 := by linarith
    have hnot0 : ¬ 0 < r := by linarith
    unfold klimeshFn
    simp only [hnot1, hne1, hnot0, ↓reduceIte]
    rcases hq_zero with ⟨i₀, hi₀⟩
    have hi₀_ne : i₀ ≠ i_min := fun h => ha_pos.ne' (h ▸ hi₀)
    have hqδ_i₀ : q_δ i₀ = δ := by simp [q_δ, zeroQShift, hi₀_ne, hi₀]
    by_cases hreq0 : r = 0
    · simp only [hreq0, ↓reduceIte]
      have hlog_δ : 2 * (d : ℝ) * ap < -Real.log δ := by
        have h1 : Real.log δ < Real.log (p_min ^ (2 * d)) := Real.log_lt_log hδ_pos hδ_lt_pmin
        rw [Real.log_pow] at h1
        simp only [ap]; push_cast at h1; linarith
      have hsum_q : -Real.log δ ≤ -(∑ i : Fin d, Real.log (q_δ i)) := by
        rw [← Finset.sum_neg_distrib]
        have hterm_nn : ∀ i : Fin d, 0 ≤ -Real.log (q_δ i) := fun i =>
          neg_nonneg.mpr (Real.log_nonpos (hqδ_pos i).le (isProbabilityVector_le_one hqδ_prob i))
        simpa [hqδ_i₀] using Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀)
      have hsum_p : -(∑ i : Fin d, Real.log (p i)) ≤ (d : ℝ) * ap := by
        rw [← Finset.sum_neg_distrib]
        calc ∑ i : Fin d, (-Real.log (p i))
            ≤ ∑ _i : Fin d, ap := Finset.sum_le_sum fun i _ =>
              neg_le_neg (Real.log_le_log hp_min_pos (hp_min_le i))
          _ = (d : ℝ) * ap := by simp [nsmul_eq_mul]
      exact div_lt_div_of_pos_right (by nlinarith) hd_posR
    · simp only [hreq0, ↓reduceIte]
      have hr_neg : r < 0 := lt_of_le_of_ne hr0 hreq0
      let t : ℝ := -r
      have ht_pos : 0 < t := neg_pos.mpr hr_neg
      let u : ℝ := p_min ^ r
      have hu_gt1 : 1 < u := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hp_min_pos hp_min_lt1 hr_neg
      have hδr_gt : u ^ (2 * d) < δ ^ r := by
        have h1 : (p_min ^ (2 * d)) ^ r < δ ^ r := by
          rw [show r = -t by simp [t], Real.rpow_neg (pow_pos hp_min_pos _).le, Real.rpow_neg hδ_pos.le,
              ← Real.inv_rpow (pow_pos hp_min_pos _).le, ← Real.inv_rpow hδ_pos.le]
          exact Real.rpow_lt_rpow (inv_nonneg.mpr (pow_pos hp_min_pos _).le)
            (inv_strictAnti₀ hδ_pos hδ_lt_pmin) ht_pos
        have h2 : (p_min ^ (2 * d)) ^ r = u ^ (2 * d) := by
          simp only [u]
          rw [← Real.rpow_natCast p_min (2 * d), ← Real.rpow_mul hp_min_pos.le,
              ← Real.rpow_natCast (p_min ^ r) (2 * d), ← Real.rpow_mul hp_min_pos.le, mul_comm]
        rwa [h2] at h1
      have hbern : (d : ℝ) * (u - 1) < u ^ (2 * d) - 1 := by
        have hgeom : (u - 1) * ∑ k ∈ Finset.range (2 * d), u ^ k = u ^ (2 * d) - 1 := by
          have := geom_sum_mul u (2 * d); linarith
        have hsum_ge : (2 * d : ℝ) ≤ ∑ k ∈ Finset.range (2 * d), u ^ k := by
          calc (2 * d : ℝ) = ∑ _k ∈ Finset.range (2 * d), (1 : ℝ) := by simp
            _ ≤ ∑ k ∈ Finset.range (2 * d), u ^ k :=
                Finset.sum_le_sum fun k _ => one_le_pow₀ hu_gt1.le
        nlinarith
      have hsum_q : δ ^ r + ((d : ℝ) - 1) ≤ ∑ i : Fin d, q_δ i ^ r := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin d => q_δ i ^ r) (Finset.mem_univ i₀)
        rw [← hsplit, hqδ_i₀]
        have herase : ((d : ℝ) - 1) ≤ ∑ i ∈ Finset.univ.erase i₀, q_δ i ^ r := by
          calc ((d : ℝ) - 1) = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
            _ ≤ ∑ i ∈ Finset.univ.erase i₀, q_δ i ^ r :=
                Finset.sum_le_sum fun i _ =>
                  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hqδ_pos i) (isProbabilityVector_le_one hqδ_prob i) hr0
        linarith
      have hsum_p : ∑ i : Fin d, p i ^ r ≤ (d : ℝ) * u := by
        calc ∑ i : Fin d, p i ^ r
            ≤ ∑ _i : Fin d, u := Finset.sum_le_sum fun i _ => by
              simp only [u, show r = -t by simp [t], Real.rpow_neg (hp_pos i).le,
                Real.rpow_neg hp_min_pos.le, ← Real.inv_rpow (hp_pos i).le, ← Real.inv_rpow hp_min_pos.le]
              exact Real.rpow_le_rpow (inv_nonneg.mpr (hp_pos i).le)
                (inv_anti₀ hp_min_pos (hp_min_le i)) ht_pos.le
          _ = (d : ℝ) * u := by simp [nsmul_eq_mul]
      have hp_rpow_pos : 0 < ∑ i : Fin d, p i ^ r :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (hp_pos i₀) r)
          (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_pos i).le r) (Finset.mem_univ i₀))
      exact Real.log_lt_log hp_rpow_pos (by linarith)
  · have hr_pos : 0 < r := lt_of_not_ge hr0
    have hr_lt1 : r < 1 := by linarith
    unfold klimeshFn
    simp only [show ¬ 1 < r by linarith, hr_lt1.ne, hr_pos, ↓reduceIte]
    have hsum_q : ∑ i : Fin d, q_δ i ^ r ≤ (d : ℝ) - (z : ℝ) * (1 - δ ^ r) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => q i = 0)]
      have hz_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => q i = 0), q_δ i ^ r = (z : ℝ) * δ ^ r := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin d => q i = 0), q_δ i ^ r
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => q i = 0), δ ^ r := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hqi : q i = 0 := (Finset.mem_filter.mp hi).2
              have hne : i ≠ i_min := fun h => ha_pos.ne' (h ▸ hqi)
              simp [q_δ, zeroQShift, hne, hqi]
          _ = (z : ℝ) * δ ^ r := by simp [Finset.sum_const, nsmul_eq_mul, ← hz_eq]
      have hpos_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ q i = 0), q_δ i ^ r ≤ (m : ℝ) := by
        have hcard_eq : (Finset.univ.filter (fun i : Fin d => ¬ q i = 0)).card = m := by
          have : (Finset.univ.filter (fun i : Fin d => ¬ q i = 0)) =
              Finset.univ.filter fun i : Fin d => 0 < q i := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => lt_of_le_of_ne (hq.1 i) (Ne.symm h), fun h => h.ne'⟩
          rw [this, ← hm_eq]
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ q i = 0), q_δ i ^ r
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin d => ¬ q i = 0), (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => Real.rpow_le_one (hqδ_pos i).le (isProbabilityVector_le_one hqδ_prob i) hr_pos.le
          _ = (m : ℝ) := by simp [hcard_eq]
      have hmd : (m : ℝ) + (z : ℝ) = (d : ℝ) := by exact_mod_cast hmz
      linarith
    have hsum_p : (d : ℝ) - (d : ℝ) * (1 - p_min ^ r) ≤ ∑ i : Fin d, p i ^ r := by
      have h1 : (d : ℝ) * p_min ^ r ≤ ∑ i : Fin d, p i ^ r := by
        calc (d : ℝ) * p_min ^ r = ∑ _i : Fin d, p_min ^ r := by simp [nsmul_eq_mul]
          _ ≤ ∑ i : Fin d, p i ^ r := Finset.sum_le_sum fun i _ =>
              Real.rpow_le_rpow hp_min_pos.le (hp_min_le i) hr_pos.le
      linarith
    have hp_est : 1 - p_min ^ r ≤ ap * r := by
      have h1 : p_min ^ r = Real.exp (-ap * r) := by
        rw [Real.rpow_def_of_pos hp_min_pos]; simp only [ap]; congr 1; ring
      have h2 := Real.add_one_le_exp (-ap * r)
      linarith
    let b : ℝ := -Real.log δ
    have hb_gt : 2 * (d : ℝ) * ap < b := by
      have h1 : Real.log δ < Real.log (p_min ^ (2 * d)) := Real.log_lt_log hδ_pos hδ_lt_pmin
      rw [Real.log_pow] at h1
      simp only [b, ap]; push_cast at h1; linarith
    have hδ_est : (d : ℝ) * (1 - p_min ^ r) < 1 - δ ^ r := by
      have hδr_eq : δ ^ r = Real.exp (-b * r) := by
        rw [Real.rpow_def_of_pos hδ_pos]; simp only [b]; congr 1; ring
      by_cases hbr : b * r ≤ 1
      · have hexp_le : Real.exp (-b * r) ≤ 1 - b * r / 2 := by
          have h1 : 1 + b * r ≤ Real.exp (b * r) := by linarith [Real.add_one_le_exp (b * r)]
          have hb_pos : 0 < b := by nlinarith
          have h2 : (1 - b * r / 2) * (1 + b * r) ≥ 1 := by nlinarith [mul_nonneg hb_pos.le hr_pos.le]
          have h3 : Real.exp (-b * r) * Real.exp (b * r) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (b * r), Real.exp_pos (-b * r)]
        have h4 : (d : ℝ) * (ap * r) < b * r / 2 := by nlinarith
        nlinarith
      · have hbr_gt : 1 < b * r := lt_of_not_ge hbr
        have hexp_le : Real.exp (-b * r) < 1 / 2 := by
          have h1 : Real.exp (-b * r) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (-1)]
        have h4 : (d : ℝ) * (ap * r) ≤ 1 / 4 := by
          have h5 := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ (d : ℝ) * ap)
          have h6 := mul_le_mul_of_nonneg_left hr₁_le_bound (by positivity : 0 ≤ (d : ℝ) * ap)
          have h7 : (d : ℝ) * ap * (1 / (4 * (d : ℝ) * ap)) = 1 / 4 := by
            field_simp [hd_posR.ne', hap_pos.ne']
          linarith
        nlinarith
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
    have h1m_nn : 0 ≤ 1 - δ ^ r := sub_nonneg.mpr (Real.rpow_le_one hδ_pos.le hδ_lt1.le hr_pos.le)
    have hlt_sum : ∑ i : Fin d, q_δ i ^ r < ∑ i : Fin d, p i ^ r := by nlinarith
    exact neg_lt_neg (Real.log_lt_log (sum_rpow_pos_of_prob hqδ_prob) hlt_sum)

private noncomputable def klimeshDeriv {d : ℕ} (v : Fin d → ℝ) (r : ℝ) : ℝ :=
  (∑ i : Fin d, v i ^ r * Real.log (v i)) / (∑ i : Fin d, v i ^ r)

private lemma zeroQShift_klimesh_near_one {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    {i_min : Fin d} {z : ℕ} {δ η γ L_den K_den K_num K_D : ℝ}
    (hz_eq : z = (Finset.univ.filter fun i : Fin d => q i = 0).card)
    (hz_pos : 0 < z) (ha_pos : 0 < q i_min) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hδ_half_a : (z : ℝ) * δ ≤ q i_min / 2)
    (hη_pos : 0 < η) (hη_le_quarter : η ≤ 1 / 4) (hγ_pos : 0 < γ)
    (hL_den_eq : L_den = (1 / (d : ℝ)) ^ 2)
    (hK_den_eq : K_den = 2 * max ((q i_min / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) + (z : ℝ))
    (hK_num_eq : K_num = 2 * max ((q i_min / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) * (-Real.log (q i_min / 2)) + 2 * (z : ℝ) / q i_min + 4 * (z : ℝ))
    (hK_D_eq : K_D = (K_num * (d : ℝ) + 4 * (d : ℝ) * K_den) / (L_den ^ 2 / 2) + 1)
    (hδ_quarter_den : K_den * δ ^ ((1 : ℝ) / 4) < L_den / 2)
    (hδ_quarter_D : K_D * δ ^ ((1 : ℝ) / 4) < γ)
    (hD_gap : ∀ s ∈ Set.Icc (1 - η) (1 + η), 2 * γ < klimeshDeriv q s - klimeshDeriv p s)
    (hqδ_prob : IsProbabilityVector (zeroQShift q i_min z δ))
    (hsum_diff : ∀ s : ℝ, 0 < s →
      (∑ i : Fin d, zeroQShift q i_min z δ i ^ s) - (∑ i : Fin d, q i ^ s) =
        ((q i_min - (z : ℝ) * δ) ^ s - q i_min ^ s) + (z : ℝ) * δ ^ s)
    {r : ℝ} (hr_mem : r ∈ Set.Icc (1 - η) (1 + η)) :
    klimeshFn r p < klimeshFn r (zeroQShift q i_min z δ) := by
  let a : ℝ := q i_min
  let q_δ := zeroQShift q i_min z δ
  have ha_le1 : a ≤ 1 := isProbabilityVector_le_one hq i_min
  have hd_posR : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (by simpa using Fintype.card_pos_iff.mpr (isProbabilityVector_nonempty hq))
  have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz_pos
  have hL_den_pos : 0 < L_den := by rw [hL_den_eq]; positivity
  have hD_lt : ∀ s ∈ Set.Icc (1 - η) (1 + η), klimeshDeriv p s < klimeshDeriv q_δ s := by
    intro s hs
    have hs_ge_half : (1 : ℝ) / 2 ≤ s := by linarith [hs.1, hη_le_quarter]
    have hs_le2 : s ≤ 2 := by linarith [hs.2, hη_le_quarter]
    have hs_pos : 0 < s := by linarith
    have hden_q_ge : L_den ≤ ∑ i, q i ^ s := by
      have hex_max : ∃ i_max : Fin d, 1 / (d : ℝ) ≤ q i_max := by
        by_contra hall
        push Not at hall
        have hlt_sum : ∑ i : Fin d, q i < ∑ _i : Fin d, (1 / (d : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (isProbabilityVector_nonempty hq))
            fun i _ => hall i
        simp [hq.2, hd_posR.ne'] at hlt_sum
      rcases hex_max with ⟨i_max, hi_max⟩
      have hq_max_pos : 0 < q i_max := lt_of_lt_of_le (by positivity) hi_max
      calc L_den = (1 / (d : ℝ)) ^ 2 := hL_den_eq
        _ ≤ (q i_max) ^ 2 := pow_le_pow_left₀ (by positivity) hi_max 2
        _ = q i_max ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
        _ ≤ q i_max ^ s := Real.rpow_le_rpow_of_exponent_ge hq_max_pos (isProbabilityVector_le_one hq i_max) hs_le2
        _ ≤ ∑ i, q i ^ s := Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hq.1 i) s) (Finset.mem_univ i_max)
    have hden_q_le : ∑ i : Fin d, q i ^ s ≤ (d : ℝ) := by
      calc ∑ i : Fin d, q i ^ s ≤ ∑ _i : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Real.rpow_le_one (hq.1 i) (isProbabilityVector_le_one hq i) hs_pos.le
        _ = (d : ℝ) := by simp
    have hδ_le_q4 : δ ≤ δ ^ ((1 : ℝ) / 4) := by
      conv_lhs => rw [← Real.rpow_one δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num)
    have hden_err : |(∑ i, q_δ i ^ s) - (∑ i, q i ^ s)| ≤ K_den * δ ^ ((1 : ℝ) / 4) := by
      rw [hsum_diff s hs_pos]
      have h1 := rpow_sub_rpow_abs_le ha_pos ha_le1 (by positivity) hδ_half_a
        (by norm_num : (0 : ℝ) < 1 / 2) hs_ge_half hs_le2
      have h2 : δ ^ s ≤ δ ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by linarith)
      have hM_nn : 0 ≤ 2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) := by
        have : 0 ≤ max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 := le_trans zero_le_one (le_max_right _ _)
        positivity
      calc |((a - (z : ℝ) * δ) ^ s - a ^ s) + (z : ℝ) * δ ^ s|
          ≤ |(a - (z : ℝ) * δ) ^ s - a ^ s| + |(z : ℝ) * δ ^ s| := abs_add_le _ _
        _ ≤ 2 * max ((a / 2) ^ ((1 : ℝ) / 2 - 1)) 1 * ((z : ℝ) * δ) + (z : ℝ) * δ ^ s := by
            rw [abs_of_nonneg (show 0 ≤ (z : ℝ) * δ ^ s by positivity)]
            exact add_le_add h1 le_rfl
        _ ≤ 2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) * δ ^ ((1 : ℝ) / 4) + (z : ℝ) * δ ^ ((1 : ℝ) / 4) := by
            rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num]
            have ha1 : 2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * ((z : ℝ) * δ) =
                (2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ)) * δ := by ring
            rw [ha1]
            exact add_le_add (mul_le_mul_of_nonneg_left hδ_le_q4 hM_nn)
              (mul_le_mul_of_nonneg_left h2 hz_posR.le)
        _ = K_den * δ ^ ((1 : ℝ) / 4) := by rw [hK_den_eq]; ring
    have hnum_err :
        |(∑ i, q_δ i ^ s * Real.log (q_δ i)) - (∑ i, q i ^ s * Real.log (q i))| ≤
          K_num * δ ^ ((1 : ℝ) / 4) := by
      have hndiff : (∑ i : Fin d, q_δ i ^ s * Real.log (q_δ i)) - (∑ i : Fin d, q i ^ s * Real.log (q i)) =
          ((a - (z : ℝ) * δ) ^ s * Real.log (a - (z : ℝ) * δ) - a ^ s * Real.log a) +
          (z : ℝ) * (δ ^ s * Real.log δ) := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ i : Fin d, q_δ i ^ s * Real.log (q_δ i) - q i ^ s * Real.log (q i) =
            (if i = i_min then (a - (z : ℝ) * δ) ^ s * Real.log (a - (z : ℝ) * δ) - a ^ s * Real.log a else 0) +
            (if q i = 0 then δ ^ s * Real.log δ else 0) := fun i => by
          simp only [q_δ, zeroQShift]
          by_cases h1 : i = i_min
          · subst h1; simp [a, ha_pos.ne']
          · by_cases h2 : q i = 0
            · simp [h1, h2, Real.zero_rpow hs_pos.ne']
            · simp [h1, h2]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        have hs1 : ∑ i : Fin d, (if i = i_min then (a - (z : ℝ) * δ) ^ s * Real.log (a - (z : ℝ) * δ) - a ^ s * Real.log a else 0) =
            (a - (z : ℝ) * δ) ^ s * Real.log (a - (z : ℝ) * δ) - a ^ s * Real.log a := by simp
        have hs2 : ∑ i : Fin d, (if q i = 0 then δ ^ s * Real.log δ else 0) = (z : ℝ) * (δ ^ s * Real.log δ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← hz_eq]
        rw [hs1, hs2]
      rw [hndiff]
      have hzδ_pos : 0 < (z : ℝ) * δ := mul_pos hz_posR hδ_pos
      have hah_pos : 0 < a - (z : ℝ) * δ := by linarith
      have hpart_a : |(a - (z : ℝ) * δ) ^ s * Real.log (a - (z : ℝ) * δ) - a ^ s * Real.log a| ≤
          (2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) * (-Real.log (a / 2)) + 2 * (z : ℝ) / a) * δ := by
        have hdecomp : (a - (z : ℝ) * δ) ^ s * Real.log (a - (z : ℝ) * δ) - a ^ s * Real.log a =
            ((a - (z : ℝ) * δ) ^ s - a ^ s) * Real.log (a - (z : ℝ) * δ) +
            a ^ s * (Real.log (a - (z : ℝ) * δ) - Real.log a) := by ring
        rw [hdecomp]
        have h1 := rpow_sub_rpow_abs_le ha_pos ha_le1 (by positivity) hδ_half_a
          (by norm_num : (0 : ℝ) < 1 / 2) hs_ge_half hs_le2
        rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num] at h1
        have hlog_bd : |Real.log (a - (z : ℝ) * δ)| ≤ -Real.log (a / 2) := by
          rw [abs_of_nonpos (Real.log_nonpos hah_pos.le (by linarith))]
          exact neg_le_neg (Real.log_le_log (by positivity) (by linarith))
        have hlog_diff : |Real.log (a - (z : ℝ) * δ) - Real.log a| ≤ 2 * (z : ℝ) / a * δ := by
          have hle : Real.log (a - (z : ℝ) * δ) ≤ Real.log a :=
            Real.log_le_log hah_pos (by linarith)
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, ← Real.log_div ha_pos.ne' hah_pos.ne']
          have h3 := Real.log_le_sub_one_of_pos (div_pos ha_pos hah_pos)
          have h4 : a / (a - (z : ℝ) * δ) - 1 = (z : ℝ) * δ / (a - (z : ℝ) * δ) := by
            field_simp [hah_pos.ne']; ring
          rw [h4] at h3
          have h5 : (z : ℝ) * δ / (a - (z : ℝ) * δ) ≤ (z : ℝ) * δ / (a / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have h6 : (z : ℝ) * δ / (a / 2) = 2 * (z : ℝ) / a * δ := by ring
          linarith
        have har_le1 : |a ^ s| ≤ 1 := by
          rw [abs_of_nonneg (Real.rpow_nonneg ha_pos.le s)]
          exact Real.rpow_le_one ha_pos.le ha_le1 hs_pos.le
        have hlog_nn : 0 ≤ -Real.log (a / 2) :=
          neg_nonneg.mpr (Real.log_nonpos (by positivity) (by linarith))
        have hM_nn : 0 ≤ 2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * ((z : ℝ) * δ) := by
          have : 0 ≤ max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 := le_trans zero_le_one (le_max_right _ _)
          positivity
        calc |((a - (z : ℝ) * δ) ^ s - a ^ s) * Real.log (a - (z : ℝ) * δ) +
              a ^ s * (Real.log (a - (z : ℝ) * δ) - Real.log a)|
            ≤ |((a - (z : ℝ) * δ) ^ s - a ^ s) * Real.log (a - (z : ℝ) * δ)| +
              |a ^ s * (Real.log (a - (z : ℝ) * δ) - Real.log a)| := abs_add_le _ _
          _ = |(a - (z : ℝ) * δ) ^ s - a ^ s| * |Real.log (a - (z : ℝ) * δ)| +
              |a ^ s| * |Real.log (a - (z : ℝ) * δ) - Real.log a| := by rw [abs_mul, abs_mul]
          _ ≤ (2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * ((z : ℝ) * δ)) * (-Real.log (a / 2)) +
              1 * (2 * (z : ℝ) / a * δ) :=
              add_le_add (mul_le_mul h1 hlog_bd (abs_nonneg _) hM_nn)
                (mul_le_mul har_le1 hlog_diff (abs_nonneg _) zero_le_one)
          _ = (2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) * (-Real.log (a / 2)) + 2 * (z : ℝ) / a) * δ := by ring
      have hpart_z : |(z : ℝ) * (δ ^ s * Real.log δ)| ≤ 4 * (z : ℝ) * δ ^ ((1 : ℝ) / 4) := by
        rw [abs_mul, abs_of_pos hz_posR]
        have hbd := mul_rpow_log_bound hδ_pos.le hδ_lt1.le hs_ge_half
        linarith [mul_le_mul_of_nonneg_left hbd hz_posR.le]
      have hC_nn : 0 ≤ 2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) * (-Real.log (a / 2)) + 2 * (z : ℝ) / a := by
        have hlog_nn : 0 ≤ -Real.log (a / 2) :=
          neg_nonneg.mpr (Real.log_nonpos (by positivity) (by linarith))
        have : 0 ≤ max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 := le_trans zero_le_one (le_max_right _ _)
        positivity
      calc |((a - (z : ℝ) * δ) ^ s * Real.log (a - (z : ℝ) * δ) - a ^ s * Real.log a) +
            (z : ℝ) * (δ ^ s * Real.log δ)|
          ≤ |(a - (z : ℝ) * δ) ^ s * Real.log (a - (z : ℝ) * δ) - a ^ s * Real.log a| +
            |(z : ℝ) * (δ ^ s * Real.log δ)| := abs_add_le _ _
        _ ≤ (2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) * (-Real.log (a / 2)) + 2 * (z : ℝ) / a) * δ +
            4 * (z : ℝ) * δ ^ ((1 : ℝ) / 4) := add_le_add hpart_a hpart_z
        _ ≤ (2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) * (-Real.log (a / 2)) + 2 * (z : ℝ) / a) * δ ^ ((1 : ℝ) / 4) +
            4 * (z : ℝ) * δ ^ ((1 : ℝ) / 4) :=
            add_le_add (mul_le_mul_of_nonneg_left hδ_le_q4 hC_nn) le_rfl
        _ = K_num * δ ^ ((1 : ℝ) / 4) := by rw [hK_num_eq]; ring
    have hnum_q_bd : |∑ i : Fin d, q i ^ s * Real.log (q i)| ≤ 4 * (d : ℝ) := by
      calc |∑ i : Fin d, q i ^ s * Real.log (q i)|
          ≤ ∑ i : Fin d, |q i ^ s * Real.log (q i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := mul_rpow_log_bound (hq.1 i) (isProbabilityVector_le_one hq i) hs_ge_half
            have h2 : q i ^ ((1 : ℝ) / 4) ≤ 1 :=
              Real.rpow_le_one (hq.1 i) (isProbabilityVector_le_one hq i) (by norm_num)
            linarith
        _ = 4 * (d : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    have hden_qδ_ge : L_den / 2 ≤ ∑ i, q_δ i ^ s := by
      have h2 := neg_le_of_abs_le hden_err
      linarith
    have hDv_diff : |klimeshDeriv q_δ s - klimeshDeriv q s| < γ := by
      let Nq := ∑ i : Fin d, q i ^ s * Real.log (q i)
      let Nqδ := ∑ i : Fin d, q_δ i ^ s * Real.log (q_δ i)
      let Dq := ∑ i : Fin d, q i ^ s
      let Dqδ := ∑ i : Fin d, q_δ i ^ s
      have hDq_pos : 0 < Dq := lt_of_lt_of_le hL_den_pos hden_q_ge
      have hDqδ_pos : 0 < Dqδ := lt_of_lt_of_le (by positivity) hden_qδ_ge
      have hfrac : klimeshDeriv q_δ s - klimeshDeriv q s =
          ((Nqδ - Nq) * Dq + Nq * (Dq - Dqδ)) / (Dqδ * Dq) := by
        change Nqδ / Dqδ - Nq / Dq = ((Nqδ - Nq) * Dq + Nq * (Dq - Dqδ)) / (Dqδ * Dq)
        field_simp [hDq_pos.ne', hDqδ_pos.ne']; ring
      rw [hfrac, abs_div, abs_of_pos (mul_pos hDqδ_pos hDq_pos)]
      have hK_num_nn : 0 ≤ K_num := by
        rw [hK_num_eq]
        have hlog_nn : 0 ≤ -Real.log (a / 2) := neg_nonneg.mpr (Real.log_nonpos (by positivity) (by linarith))
        have : 0 ≤ max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 := le_trans zero_le_one (le_max_right _ _)
        positivity
      have hK_den_nn : 0 ≤ K_den := by
        rw [hK_den_eq]
        have : 0 ≤ max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 := le_trans zero_le_one (le_max_right _ _)
        positivity
      have hnum_le : |(Nqδ - Nq) * Dq + Nq * (Dq - Dqδ)| ≤
          (K_num * (d : ℝ) + 4 * (d : ℝ) * K_den) * δ ^ ((1 : ℝ) / 4) := by
        calc |(Nqδ - Nq) * Dq + Nq * (Dq - Dqδ)|
            ≤ |(Nqδ - Nq) * Dq| + |Nq * (Dq - Dqδ)| := abs_add_le _ _
          _ = |Nqδ - Nq| * Dq + |Nq| * |Dqδ - Dq| := by
              rw [abs_mul, abs_mul, abs_of_pos hDq_pos, abs_sub_comm Dq Dqδ]
          _ ≤ (K_num * δ ^ ((1 : ℝ) / 4)) * (d : ℝ) + (4 * (d : ℝ)) * (K_den * δ ^ ((1 : ℝ) / 4)) :=
              add_le_add (mul_le_mul hnum_err hden_q_le hDq_pos.le (by positivity))
                (mul_le_mul hnum_q_bd hden_err (abs_nonneg _) (by positivity))
          _ = (K_num * (d : ℝ) + 4 * (d : ℝ) * K_den) * δ ^ ((1 : ℝ) / 4) := by ring
      have hden_prod : L_den ^ 2 / 2 ≤ Dqδ * Dq := by nlinarith
      have hdiv_le : |(Nqδ - Nq) * Dq + Nq * (Dq - Dqδ)| / (Dqδ * Dq) ≤ K_D * δ ^ ((1 : ℝ) / 4) := by
        calc |(Nqδ - Nq) * Dq + Nq * (Dq - Dqδ)| / (Dqδ * Dq)
            ≤ ((K_num * (d : ℝ) + 4 * (d : ℝ) * K_den) * δ ^ ((1 : ℝ) / 4)) / (L_den ^ 2 / 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_prod
          _ = ((K_num * (d : ℝ) + 4 * (d : ℝ) * K_den) / (L_den ^ 2 / 2)) * δ ^ ((1 : ℝ) / 4) := by ring
          _ ≤ K_D * δ ^ ((1 : ℝ) / 4) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hδ_pos.le _)
              rw [hK_D_eq]; linarith
      exact lt_of_le_of_lt hdiv_le hδ_quarter_D
    have hgap := hD_gap s hs
    have h1 := (abs_lt.mp hDv_diff).1
    linarith
  let ψ : ℝ → ℝ := fun t => Real.log (∑ i, q_δ i ^ t) - Real.log (∑ i, p i ^ t)
  have hψ1 : ψ 1 = 0 := by simp [ψ, q_δ, Real.rpow_one, hqδ_prob.2, hp.2]
  have hψ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt ψ (klimeshDeriv q_δ t - klimeshDeriv p t) t := fun t ht =>
    (hasDerivAt_log_sum_rpow hqδ_prob ht).sub (hasDerivAt_log_sum_rpow hp ht)
  have hr_pos : 0 < r := by linarith [hr_mem.1, hη_le_quarter]
  unfold klimeshFn
  by_cases hr_gt1 : 1 < r
  · simp only [hr_gt1, ↓reduceIte]
    have hcont : ContinuousOn ψ (Set.Icc 1 r) := fun t ht =>
      (hψ_deriv t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun t => klimeshDeriv q_δ t - klimeshDeriv p t)
      hr_gt1 hcont (fun t ht => hψ_deriv t (lt_trans zero_lt_one ht.1))
    have hξ_mem : ξ ∈ Set.Icc (1 - η) (1 + η) := ⟨by linarith [hξ.1], by linarith [hξ.2, hr_mem.2]⟩
    have hpos_d : 0 < klimeshDeriv q_δ ξ - klimeshDeriv p ξ := sub_pos.mpr (hD_lt ξ hξ_mem)
    rw [hψ1, sub_zero, eq_div_iff (sub_ne_zero.mpr hr_gt1.ne')] at hslope
    have hψr_pos : 0 < ψ r := by nlinarith
    simp only [ψ] at hψr_pos; linarith
  · by_cases hr_eq1 : r = 1
    · subst hr_eq1
      simp only [show ¬ (1 : ℝ) < 1 by norm_num, ↓reduceIte]
      have h1 := hD_lt 1 ⟨by linarith, by linarith⟩
      simpa [klimeshDeriv, q_δ, Real.rpow_one, hp.2, hqδ_prob.2] using h1
    · simp only [hr_gt1, hr_eq1, hr_pos, ↓reduceIte]
      have hr_lt1 : r < 1 := lt_of_le_of_ne (le_of_not_gt hr_gt1) hr_eq1
      have hcont : ContinuousOn ψ (Set.Icc r 1) := fun t ht =>
        (hψ_deriv t (lt_of_lt_of_le hr_pos ht.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun t => klimeshDeriv q_δ t - klimeshDeriv p t)
        hr_lt1 hcont (fun t ht => hψ_deriv t (lt_trans hr_pos ht.1))
      have hξ_mem : ξ ∈ Set.Icc (1 - η) (1 + η) := ⟨by linarith [hξ.1, hr_mem.1], by linarith [hξ.2]⟩
      have hpos_d : 0 < klimeshDeriv q_δ ξ - klimeshDeriv p ξ := sub_pos.mpr (hD_lt ξ hξ_mem)
      rw [hψ1, zero_sub, eq_div_iff (sub_ne_zero.mpr hr_lt1.ne')] at hslope
      have hψr_neg : ψ r < 0 := by nlinarith
      simp only [ψ] at hψr_neg; linarith

private lemma zeroQShift_sum_diff_bound {d : ℕ} {q : Fin d → ℝ}
    (hq : IsProbabilityVector q) {i_min : Fin d} {z : ℕ} {δ r₁ R₁ K_sum r : ℝ}
    (hz_pos : 0 < z) (ha_pos : 0 < q i_min) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hδ_half_a : (z : ℝ) * δ ≤ q i_min / 2)
    (hr₁_pos : 0 < r₁) (hr₁_le1 : r₁ ≤ 1) (hr_ge : r₁ ≤ r) (hr_le : r ≤ R₁)
    (hK_sum_eq : K_sum = R₁ * max ((q i_min / 2) ^ (r₁ - 1)) 1 * (z : ℝ) + (z : ℝ))
    (hsum_diff : ∀ s : ℝ, 0 < s →
      (∑ i : Fin d, zeroQShift q i_min z δ i ^ s) - (∑ i : Fin d, q i ^ s) =
        ((q i_min - (z : ℝ) * δ) ^ s - q i_min ^ s) + (z : ℝ) * δ ^ s) :
    |(∑ i : Fin d, zeroQShift q i_min z δ i ^ r) - (∑ i : Fin d, q i ^ r)| ≤ K_sum * δ ^ r₁ := by
  have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz_pos
  have hr_pos : 0 < r := lt_of_lt_of_le hr₁_pos hr_ge
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hr_pos hr_le
  rw [hsum_diff r hr_pos]
  have h1 := rpow_sub_rpow_abs_le ha_pos (isProbabilityVector_le_one hq i_min)
    (by positivity) hδ_half_a hr₁_pos hr_ge hr_le
  have hδ_le_r1 : δ ≤ δ ^ r₁ := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le hr₁_le1
  have hδr_le_r1 : δ ^ r ≤ δ ^ r₁ :=
    Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le hr_ge
  have hM_nn : 0 ≤ R₁ * max ((q i_min / 2) ^ (r₁ - 1)) 1 * (z : ℝ) := by
    have : 0 ≤ max ((q i_min / 2) ^ (r₁ - 1)) 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  calc |((q i_min - (z : ℝ) * δ) ^ r - q i_min ^ r) + (z : ℝ) * δ ^ r|
      ≤ |(q i_min - (z : ℝ) * δ) ^ r - q i_min ^ r| + |(z : ℝ) * δ ^ r| := abs_add_le _ _
    _ ≤ R₁ * max ((q i_min / 2) ^ (r₁ - 1)) 1 * ((z : ℝ) * δ) + (z : ℝ) * δ ^ r := by
        rw [abs_of_nonneg (show 0 ≤ (z : ℝ) * δ ^ r by positivity)]
        exact add_le_add h1 le_rfl
    _ ≤ R₁ * max ((q i_min / 2) ^ (r₁ - 1)) 1 * (z : ℝ) * δ ^ r₁ + (z : ℝ) * δ ^ r₁ := by
        have ha1 : R₁ * max ((q i_min / 2) ^ (r₁ - 1)) 1 * ((z : ℝ) * δ) =
            (R₁ * max ((q i_min / 2) ^ (r₁ - 1)) 1 * (z : ℝ)) * δ := by ring
        rw [ha1]
        exact add_le_add (mul_le_mul_of_nonneg_left hδ_le_r1 hM_nn)
          (mul_le_mul_of_nonneg_left hδr_le_r1 hz_posR.le)
    _ = K_sum * δ ^ r₁ := by rw [hK_sum_eq]; ring

private lemma zeroQShift_klimesh_large {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hp_pos : ∀ i, 0 < p i)
    {k₀ j_min : Fin d} {m z : ℕ} {δ R₁ r : ℝ}
    (hq_pos_iff : ∀ j : Fin d, 0 < q (Tuple.sort (-q) j) ↔ j.1 < m)
    (hj_min_val : j_min.1 = m - 1) (hk₀_lt_m : k₀.1 < m)
    (hk₀_eq : ∀ k : Fin d, k < k₀ → p (Tuple.sort (-p) k) = q (Tuple.sort (-q) k))
    (hk₀_lt : p (Tuple.sort (-p) k₀) < q (Tuple.sort (-q) k₀))
    (hδ_top : (z : ℝ) * δ < (q (Tuple.sort (-q) k₀) - p (Tuple.sort (-p) k₀)) / 2)
    (hqδ_pos : ∀ i, 0 < zeroQShift q (Tuple.sort (-q) j_min) z δ i)
    (hR₁_ge : Real.log ((d : ℝ) + 1) / Real.log (((q (Tuple.sort (-q) k₀) + p (Tuple.sort (-p) k₀)) / 2) / p (Tuple.sort (-p) k₀)) + 1 ≤ R₁)
    (hr_gt1 : 1 < r) (hr_gt_R1 : R₁ < r) :
    klimeshFn r p < klimeshFn r (zeroQShift q (Tuple.sort (-q) j_min) z δ) := by
  let σp := Tuple.sort (-p)
  let σq := Tuple.sort (-q)
  let i_min := σq j_min
  let q_δ := zeroQShift q i_min z δ
  let c_top : ℝ := (q (σq k₀) + p (σp k₀)) / 2
  have hp_anti : Antitone (p ∘ σp) := fun i j hij => by
    have h := Tuple.monotone_sort (-p) hij
    simp only [Function.comp_apply, Pi.neg_apply, neg_le_neg_iff] at h ⊢
    exact h
  have hr_pos : 0 < r := by linarith
  have hc_gt_p : p (σp k₀) < c_top := by simp only [c_top]; linarith
  have hc_lt_q : c_top < q (σq k₀) := by simp only [c_top]; linarith
  have hρ_top_gt1 : 1 < c_top / p (σp k₀) := (one_lt_div (hp_pos (σp k₀))).mpr hc_gt_p
  have htop_eq : ∀ k : Fin d, k < k₀ → q_δ (σq k) = p (σp k) := by
    intro k hk
    have hkv : k.1 < k₀.1 := Fin.lt_def.mp hk
    have hne_min : σq k ≠ i_min := fun h => by
      have hval := congr_arg Fin.val (σq.injective h)
      omega
    have hq_nz : q (σq k) ≠ 0 := ((hq_pos_iff k).mpr (by omega)).ne'
    have hqδ_eq : q_δ (σq k) = q (σq k) := by simp [q_δ, zeroQShift, hne_min, hq_nz]
    rw [hqδ_eq, hk₀_eq k hk]
  have hqδ_k₀_ge : c_top < q_δ (σq k₀) := by
    have hq_nz : q (σq k₀) ≠ 0 := ((hq_pos_iff k₀).mpr hk₀_lt_m).ne'
    simp only [q_δ, zeroQShift]
    by_cases hmin : σq k₀ = i_min
    · simp only [hmin, ↓reduceIte]
      rw [← hmin]; simp only [c_top]; linarith
    · simp only [hmin, hq_nz, ↓reduceIte]
      exact hc_lt_q
  have hsum_lt : ∑ i, p i ^ r < ∑ i, q_δ i ^ r := by
    rw [← Equiv.sum_comp σp (fun i => p i ^ r), ← Equiv.sum_comp σq (fun i => q_δ i ^ r)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₀) (fun k => p (σp k) ^ r),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k < k₀) (fun k => q_δ (σq k) ^ r)]
    have heq_lt : ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₀), p (σp k) ^ r =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k < k₀), q_δ (σq k) ^ r :=
      Finset.sum_congr rfl fun k hk => by rw [htop_eq k (Finset.mem_filter.mp hk).2]
    have hp_tail : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), p (σp k) ^ r ≤
        (d : ℝ) * p (σp k₀) ^ r := by
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), p (σp k) ^ r
          ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), p (σp k₀) ^ r := by
            refine Finset.sum_le_sum fun k hk => ?_
            exact Real.rpow_le_rpow (hp_pos (σp k)).le (hp_anti (le_of_not_gt (Finset.mem_filter.mp hk).2)) hr_pos.le
        _ = ((Finset.univ.filter (fun k : Fin d => ¬ k < k₀)).card : ℝ) * p (σp k₀) ^ r := by simp [nsmul_eq_mul]
        _ ≤ (d : ℝ) * p (σp k₀) ^ r := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hp_pos (σp k₀)).le r)
            have hcard : (Finset.univ.filter (fun k : Fin d => ¬ k < k₀)).card ≤ d := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun k : Fin d => ¬ k < k₀))
            exact_mod_cast hcard
    have hqδ_tail : c_top ^ r < ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), q_δ (σq k) ^ r := by
      have h1 : c_top ^ r < q_δ (σq k₀) ^ r :=
        Real.rpow_lt_rpow (by linarith [hp_pos (σp k₀)]) hqδ_k₀_ge hr_pos
      have h2 : q_δ (σq k₀) ^ r ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k < k₀), q_δ (σq k) ^ r :=
        Finset.single_le_sum (fun k _ => Real.rpow_nonneg (hqδ_pos (σq k)).le r)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, lt_irrefl k₀⟩)
      exact lt_of_lt_of_le h1 h2
    have hctop_gt : (d : ℝ) * p (σp k₀) ^ r < c_top ^ r := by
      have hlog_ρ : 0 < Real.log (c_top / p (σp k₀)) := Real.log_pos hρ_top_gt1
      have hmul : Real.log ((d : ℝ) + 1) < Real.log (c_top / p (σp k₀)) * r := by
        have h1 : Real.log ((d : ℝ) + 1) / Real.log (c_top / p (σp k₀)) < r := by linarith
        have h2 := (div_lt_iff₀ hlog_ρ).mp h1
        linarith
      have hpow : (d : ℝ) < (c_top / p (σp k₀)) ^ r := by
        rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hρ_top_gt1)]
        calc (d : ℝ) < (d : ℝ) + 1 := by linarith
          _ = Real.exp (Real.log ((d : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
          _ < Real.exp (Real.log (c_top / p (σp k₀)) * r) := Real.exp_lt_exp.mpr hmul
      rw [Real.div_rpow (by linarith [hp_pos (σp k₀)]) (hp_pos (σp k₀)).le r,
          lt_div_iff₀ (Real.rpow_pos_of_pos (hp_pos (σp k₀)) r)] at hpow
      exact hpow
    linarith
  unfold klimeshFn
  simp only [hr_gt1, ↓reduceIte]
  exact Real.log_lt_log (sum_rpow_pos_of_prob hp) hsum_lt

private lemma catalytic_majorization_of_klimesh_zero_q {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hp_pos : ∀ i, 0 < p i) (hq_zero : ∃ i, q i = 0)
    (hkl_pos : ∀ r : ℝ, 0 < r → klimeshFn r p < klimeshFn r q) :
    CatalyticallyMajorized p q := by
  have hneq : ¬ IsPermEquivalent p q := by
    rintro ⟨σ, rfl⟩
    rcases hq_zero with ⟨i, hi⟩
    have := hp_pos (σ.symm i)
    simp [hi] at this
  let m : ℕ := (Finset.univ.filter fun i : Fin d => 0 < q i).card
  let z : ℕ := (Finset.univ.filter fun i : Fin d => q i = 0).card
  have hm_pos : 0 < m := by
    obtain ⟨i, hi⟩ := isProbabilityVector_exists_pos hq
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hz_pos : 0 < z := by
    rcases hq_zero with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hmz : m + z = d := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin d => 0 < q i)
        (Finset.univ.filter fun i : Fin d => q i = 0) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => h1.ne' h2
    have hunion : (Finset.univ.filter fun i : Fin d => 0 < q i) ∪
        (Finset.univ.filter fun i : Fin d => q i = 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_or_eq_of_le (hq.1 i) with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have hd_ge2 : 2 ≤ d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz_pos
  have hq_pos_iff : ∀ j : Fin d, 0 < q (Tuple.sort (-q) j) ↔ j.1 < m := zero_q_sort_pos_iff
  let j_min : Fin d := ⟨m - 1, by omega⟩
  let i_min : Fin d := Tuple.sort (-q) j_min
  let a : ℝ := q i_min
  have ha_pos : 0 < a := (hq_pos_iff j_min).mpr (by simp [j_min]; omega)
  have ha_le1 : a ≤ 1 := isProbabilityVector_le_one hq i_min
  obtain ⟨k₀, hk₀_eq, hk₀_lt⟩ := sorted_first_diff_desc hp hq hneq (fun r hr => hkl_pos r (by linarith))
  have hk₀_lt_m : k₀.1 < m := (hq_pos_iff k₀).mp (lt_trans (hp_pos _) hk₀_lt)
  obtain ⟨i_pmin, _, hp_min_le⟩ := Finset.exists_min_image Finset.univ p
    (Finset.univ_nonempty_iff.mpr (isProbabilityVector_nonempty hp))
  let p_min : ℝ := p i_pmin
  have hp_min_pos : 0 < p_min := hp_pos i_pmin
  have hp_min_lt1 : p_min < 1 := by
    have hex_ne : ∃ j : Fin d, j ≠ i_pmin := by
      by_cases h0 : (⟨0, by omega⟩ : Fin d) = i_pmin
      · exact ⟨⟨1, by omega⟩, fun h => by have := congr_arg Fin.val (h.trans h0.symm); simp at this⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hex_ne with ⟨j, hj⟩
    have hsum_ge : p i_pmin + p j ≤ ∑ k : Fin d, p k := by
      rw [add_comm, ← Finset.sum_pair hj]
      exact Finset.sum_le_univ_sum_of_nonneg hp.1
    linarith [hp.2, hp_pos j]
  let ap : ℝ := -Real.log p_min
  have hap_pos : 0 < ap := neg_pos.mpr (Real.log_neg hp_min_pos hp_min_lt1)
  let r₁ : ℝ := min (1 / 2) (1 / (4 * (d : ℝ) * ap))
  have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (by positivity)
  have hr₁_le_half : r₁ ≤ 1 / 2 := min_le_left _ _
  have hr₁_le_bound : r₁ ≤ 1 / (4 * (d : ℝ) * ap) := min_le_right _ _
  let c_top : ℝ := (q (Tuple.sort (-q) k₀) + p (Tuple.sort (-p) k₀)) / 2
  have hc_gt_p : p (Tuple.sort (-p) k₀) < c_top := by simp only [c_top]; linarith
  have hρ_top_gt1 : 1 < c_top / p (Tuple.sort (-p) k₀) := (one_lt_div (hp_pos _)).mpr hc_gt_p
  let R₁ : ℝ := max 2 (Real.log ((d : ℝ) + 1) / Real.log (c_top / p (Tuple.sort (-p) k₀)) + 1)
  have hR₁_ge2 : 2 ≤ R₁ := le_max_left _ _
  have hD_contAt : ∀ (v : Fin d → ℝ), IsProbabilityVector v → ContinuousAt (klimeshDeriv v) 1 := by
    intro v hv
    have hnum : ContinuousAt (fun r : ℝ => ∑ i : Fin d, v i ^ r * Real.log (v i)) 1 := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      by_cases hvi : v i = 0
      · have hev : (fun r : ℝ => v i ^ r * Real.log (v i)) =ᶠ[nhds (1 : ℝ)] (fun _ => (0 : ℝ)) := by
          filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr; simp [hvi, Real.zero_rpow hr.ne']
        exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
      · exact ((hasDerivAt_id (1 : ℝ)).const_rpow (lt_of_le_of_ne (hv.1 i) (Ne.symm hvi))).continuousAt.mul continuousAt_const
    have hden : ContinuousAt (fun r : ℝ => ∑ i : Fin d, v i ^ r) 1 := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      by_cases hvi : v i = 0
      · have hev : (fun r : ℝ => v i ^ r) =ᶠ[nhds (1 : ℝ)] (fun _ => (0 : ℝ)) := by
          filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr; simp [hvi, Real.zero_rpow hr.ne']
        exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
      · exact ((hasDerivAt_id (1 : ℝ)).const_rpow (lt_of_le_of_ne (hv.1 i) (Ne.symm hvi))).continuousAt
    exact hnum.div hden (sum_rpow_pos_of_prob hv).ne'
  have hD1_lt : klimeshDeriv p 1 < klimeshDeriv q 1 := by
    have hkl1 := hkl_pos 1 zero_lt_one
    unfold klimeshFn at hkl1
    simp only [show ¬ (1 : ℝ) < 1 by norm_num, ↓reduceIte] at hkl1
    simpa [klimeshDeriv, Real.rpow_one, hp.2, hq.2] using hkl1
  let γ : ℝ := (klimeshDeriv q 1 - klimeshDeriv p 1) / 3
  have hγ_pos : 0 < γ := by simp only [γ]; linarith
  have hγ_def : klimeshDeriv q 1 - klimeshDeriv p 1 = 3 * γ := by simp only [γ]; ring
  obtain ⟨η₀, hη₀_pos, hη₀_spec⟩ :=
    Metric.continuousAt_iff.mp ((hD_contAt q hq).sub (hD_contAt p hp)) γ hγ_pos
  let η : ℝ := min (1 / 4) (η₀ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hD_gap : ∀ s ∈ Set.Icc (1 - η) (1 + η), 2 * γ < klimeshDeriv q s - klimeshDeriv p s := by
    intro s hs
    have hdist : dist s 1 < η₀ := by
      rw [Real.dist_eq, abs_lt]
      have hη_le : η ≤ η₀ / 2 := min_le_right _ _
      constructor <;> linarith [hs.1, hs.2]
    have hval := hη₀_spec hdist
    rw [Real.dist_eq, abs_lt] at hval
    simp only [Pi.sub_apply] at hval
    linarith [hval.1]
  have hsum_contOn : ∀ (v : Fin d → ℝ), IsProbabilityVector v → ∀ s₁ s₂ : ℝ, 0 < s₁ →
      ContinuousOn (fun r : ℝ => ∑ i : Fin d, v i ^ r) (Set.Icc s₁ s₂) := by
    intro v hv s₁ s₂ hs₁
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    by_cases hvi : v i = 0
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun r hr => ?_
      simp [hvi, Real.zero_rpow (lt_of_lt_of_le hs₁ hr.1).ne']
    · exact fun r _ => ((hasDerivAt_id r).const_rpow (lt_of_le_of_ne (hv.1 i) (Ne.symm hvi))).continuousAt.continuousWithinAt
  obtain ⟨r_m1, hr_m1_mem, hr_m1_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith : r₁ ≤ 1 - η))
      ((hsum_contOn p hp r₁ (1 - η) hr₁_pos).sub (hsum_contOn q hq r₁ (1 - η) hr₁_pos))
  let m₁ : ℝ := (∑ i, p i ^ r_m1) - (∑ i, q i ^ r_m1)
  have hm₁_pos : 0 < m₁ := by
    have hr_pos : 0 < r_m1 := lt_of_lt_of_le hr₁_pos hr_m1_mem.1
    have hr_lt1 : r_m1 < 1 := by linarith [hr_m1_mem.2]
    have hkl := hkl_pos r_m1 hr_pos
    unfold klimeshFn at hkl
    simp only [show ¬ 1 < r_m1 by linarith, hr_lt1.ne, hr_pos, ↓reduceIte] at hkl
    have hlt := (Real.log_lt_log_iff (sum_rpow_pos_of_prob hq) (sum_rpow_pos_of_prob hp)).mp (by linarith)
    linarith
  obtain ⟨r_m2, hr_m2_mem, hr_m2_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith : 1 + η ≤ R₁))
      ((hsum_contOn q hq (1 + η) R₁ (by linarith)).sub (hsum_contOn p hp (1 + η) R₁ (by linarith)))
  let m₂ : ℝ := (∑ i, q i ^ r_m2) - (∑ i, p i ^ r_m2)
  have hm₂_pos : 0 < m₂ := by
    have hr_gt1 : 1 < r_m2 := by linarith [hr_m2_mem.1]
    have hkl := hkl_pos r_m2 (by linarith)
    unfold klimeshFn at hkl
    simp only [hr_gt1, ↓reduceIte] at hkl
    have hlt := (Real.log_lt_log_iff (sum_rpow_pos_of_prob hp) (sum_rpow_pos_of_prob hq)).mp hkl
    linarith
  obtain ⟨K_sum, hK_sum_eq⟩ : ∃ x : ℝ, x = R₁ * max ((a / 2) ^ (r₁ - 1)) 1 * (z : ℝ) + (z : ℝ) := ⟨_, rfl⟩
  have hK_sum_pos : 0 < K_sum := by
    rw [hK_sum_eq]
    have h1 : 0 ≤ max ((a / 2) ^ (r₁ - 1)) 1 := le_trans zero_le_one (le_max_right _ _)
    have h2 : 0 < R₁ := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg h2.le h1) hz_posR.le) hz_posR
  obtain ⟨L_den, hL_den_eq⟩ : ∃ x : ℝ, x = (1 / (d : ℝ)) ^ 2 := ⟨_, rfl⟩
  have hL_den_pos : 0 < L_den := by rw [hL_den_eq]; exact pow_pos (div_pos zero_lt_one hd_posR) 2
  obtain ⟨K_den, hK_den_eq⟩ : ∃ x : ℝ, x = 2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) + (z : ℝ) := ⟨_, rfl⟩
  have hK_den_pos : 0 < K_den := by
    rw [hK_den_eq]
    have h1 : 0 ≤ max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 := le_trans zero_le_one (le_max_right _ _)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) h1) hz_posR.le) hz_posR
  obtain ⟨K_num, hK_num_eq⟩ : ∃ x : ℝ, x =
      2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) * (-Real.log (a / 2)) + 2 * (z : ℝ) / a + 4 * (z : ℝ) := ⟨_, rfl⟩
  have hK_num_pos : 0 < K_num := by
    rw [hK_num_eq]
    have hlog_nn : 0 ≤ -Real.log (a / 2) := neg_nonneg.mpr (Real.log_nonpos (div_pos ha_pos two_pos).le (by linarith))
    have h1 : 0 ≤ max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 := le_trans zero_le_one (le_max_right _ _)
    have ht1 : 0 ≤ 2 * max ((a / 2) ^ (-(1 : ℝ) / 2)) 1 * (z : ℝ) * (-Real.log (a / 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) hz_posR.le) hlog_nn
    have ht2 : 0 ≤ 2 * (z : ℝ) / a := div_nonneg (mul_nonneg (by norm_num) hz_posR.le) ha_pos.le
    have ht3 : 0 < 4 * (z : ℝ) := mul_pos (by norm_num) hz_posR
    linarith
  obtain ⟨K_D, hK_D_eq⟩ : ∃ x : ℝ, x = (K_num * (d : ℝ) + 4 * (d : ℝ) * K_den) / (L_den ^ 2 / 2) + 1 := ⟨_, rfl⟩
  have hK_D_pos : 0 < K_D := by
    rw [hK_D_eq]
    have hnum_nn : 0 ≤ K_num * (d : ℝ) + 4 * (d : ℝ) * K_den :=
      add_nonneg (mul_nonneg hK_num_pos.le hd_posR.le) (mul_nonneg (mul_nonneg (by norm_num) hd_posR.le) hK_den_pos.le)
    have hden_pos : 0 < L_den ^ 2 / 2 := div_pos (pow_pos hL_den_pos 2) two_pos
    exact add_pos_of_nonneg_of_pos (div_nonneg hnum_nn hden_pos.le) zero_lt_one
  obtain ⟨δ₁, hδ₁_eq⟩ : ∃ x : ℝ, x = min (1 / 2) (a / (2 * (z : ℝ))) := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂_eq⟩ : ∃ x : ℝ, x = min (p_min ^ (2 * d)) ((q (Tuple.sort (-q) k₀) - p (Tuple.sort (-p) k₀)) / (2 * (z : ℝ))) := ⟨_, rfl⟩
  obtain ⟨δ₃, hδ₃_eq⟩ : ∃ x : ℝ, x = ((min m₁ m₂) / (2 * K_sum)) ^ (1 / r₁) := ⟨_, rfl⟩
  obtain ⟨B₄, hB₄_eq⟩ : ∃ x : ℝ, x = min (L_den / (2 * K_den)) (γ / (2 * K_D)) := ⟨_, rfl⟩
  have hB₄_pos : 0 < B₄ := by
    rw [hB₄_eq]
    exact lt_min (div_pos hL_den_pos (mul_pos two_pos hK_den_pos)) (div_pos hγ_pos (mul_pos two_pos hK_D_pos))
  obtain ⟨δ₄, hδ₄_eq⟩ : ∃ x : ℝ, x = B₄ ^ (4 : ℕ) := ⟨_, rfl⟩
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_eq]; exact lt_min (by norm_num) (div_pos ha_pos (mul_pos two_pos hz_posR))
  have hδ₂_pos : 0 < δ₂ := by rw [hδ₂_eq]; exact lt_min (pow_pos hp_min_pos _) (div_pos (sub_pos.mpr hk₀_lt) (mul_pos two_pos hz_posR))
  have hδ₃_pos : 0 < δ₃ := by rw [hδ₃_eq]; exact Real.rpow_pos_of_pos (div_pos (lt_min hm₁_pos hm₂_pos) (mul_pos two_pos hK_sum_pos)) _
  have hδ₄_pos : 0 < δ₄ := by rw [hδ₄_eq]; exact pow_pos hB₄_pos 4
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄) / 2
  have hmin_pos : 0 < min (min δ₁ δ₂) (min δ₃ δ₄) := lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos hδ₄_pos)
  have hδ_pos : 0 < δ := div_pos hmin_pos two_pos
  have hδ_lt_min : δ < min (min δ₁ δ₂) (min δ₃ δ₄) := half_lt_self hmin_pos
  have hδ_lt_δ1 : δ < δ₁ := lt_of_lt_of_le (lt_of_lt_of_le hδ_lt_min (min_le_left _ _)) (min_le_left _ _)
  have hδ_lt_δ2 : δ < δ₂ := lt_of_lt_of_le (lt_of_lt_of_le hδ_lt_min (min_le_left _ _)) (min_le_right _ _)
  have hδ_lt_δ3 : δ < δ₃ := lt_of_lt_of_le (lt_of_lt_of_le hδ_lt_min (min_le_right _ _)) (min_le_left _ _)
  have hδ_lt_δ4 : δ < δ₄ := lt_of_lt_of_le (lt_of_lt_of_le hδ_lt_min (min_le_right _ _)) (min_le_right _ _)
  have hδ_lt1 : δ < 1 := by
    have h1 : δ < 1 / 2 := lt_of_lt_of_le hδ_lt_δ1 (by rw [hδ₁_eq]; exact min_le_left _ _)
    linarith
  have hδ_half_a : (z : ℝ) * δ ≤ a / 2 := by
    have h1 : δ ≤ a / (2 * (z : ℝ)) := le_trans hδ_lt_δ1.le (by rw [hδ₁_eq]; exact min_le_right _ _)
    rw [le_div_iff₀ (mul_pos two_pos hz_posR)] at h1; linarith
  have hδ_lt_pmin : δ < p_min ^ (2 * d) :=
    lt_of_lt_of_le hδ_lt_δ2 (by rw [hδ₂_eq]; exact min_le_left _ _)
  have hδ_top : (z : ℝ) * δ < (q (Tuple.sort (-q) k₀) - p (Tuple.sort (-p) k₀)) / 2 := by
    have h1 : δ < (q (Tuple.sort (-q) k₀) - p (Tuple.sort (-p) k₀)) / (2 * (z : ℝ)) :=
      lt_of_lt_of_le hδ_lt_δ2 (by rw [hδ₂_eq]; exact min_le_right _ _)
    rw [lt_div_iff₀ (mul_pos two_pos hz_posR)] at h1; linarith
  have hδ_r1 : K_sum * δ ^ r₁ < min m₁ m₂ := by
    have h2 : δ ^ r₁ < δ₃ ^ r₁ := Real.rpow_lt_rpow hδ_pos.le hδ_lt_δ3 hr₁_pos
    have h3 : δ₃ ^ r₁ = (min m₁ m₂) / (2 * K_sum) := by
      rw [hδ₃_eq, ← Real.rpow_mul (div_nonneg (lt_min hm₁_pos hm₂_pos).le (mul_pos two_pos hK_sum_pos).le),
          one_div_mul_cancel hr₁_pos.ne', Real.rpow_one]
    rw [h3, lt_div_iff₀ (mul_pos two_pos hK_sum_pos)] at h2
    linarith [lt_min hm₁_pos hm₂_pos]
  have hδ_quarter : δ ^ ((1 : ℝ) / 4) < B₄ := by
    have h1 : δ < B₄ ^ (4 : ℕ) := by rwa [← hδ₄_eq]
    have h2 : δ ^ ((1 : ℝ) / 4) < (B₄ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := Real.rpow_lt_rpow hδ_pos.le h1 (by norm_num)
    have h3 : (B₄ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = B₄ := by
      rw [← Real.rpow_natCast B₄ 4, ← Real.rpow_mul hB₄_pos.le]; norm_num
    rwa [h3] at h2
  have hδ_q_den : K_den * δ ^ ((1 : ℝ) / 4) < L_den / 2 := by
    have h1 : δ ^ ((1 : ℝ) / 4) < L_den / (2 * K_den) := lt_of_lt_of_le hδ_quarter (by rw [hB₄_eq]; exact min_le_left _ _)
    rw [lt_div_iff₀ (mul_pos two_pos hK_den_pos)] at h1; linarith
  have hδ_q_D : K_D * δ ^ ((1 : ℝ) / 4) < γ := by
    have h1 : δ ^ ((1 : ℝ) / 4) < γ / (2 * K_D) := lt_of_lt_of_le hδ_quarter (by rw [hB₄_eq]; exact min_le_right _ _)
    rw [lt_div_iff₀ (mul_pos two_pos hK_D_pos)] at h1; linarith
  obtain ⟨hqδ_pos, hqδ_prob, hqδ_maj, hsum_diff⟩ :=
    zeroQShift_prob_and_maj hq rfl hz_pos ha_pos hδ_pos hδ_half_a
  let q_δ := zeroQShift q i_min z δ
  have hkl_all : ∀ r : ℝ, klimeshFn r p < klimeshFn r q_δ := by
    intro r
    by_cases hr_small : r ≤ r₁
    · exact zeroQShift_klimesh_nonpos_and_small hq hp_pos rfl rfl hmz hz_pos hd_ge2 ha_pos hq_zero
        hp_min_pos hp_min_lt1 (fun i => hp_min_le i (Finset.mem_univ i)) hδ_pos hδ_lt1 hδ_lt_pmin
        hqδ_pos hqδ_prob hr₁_le_half hr₁_le_bound hr_small
    · have hr_gt_r1 : r₁ < r := lt_of_not_ge hr_small
      by_cases hr_mid1 : r ≤ 1 - η
      · have hr_pos : 0 < r := lt_trans hr₁_pos hr_gt_r1
        have hr_lt1 : r < 1 := by linarith
        have hgap : m₁ ≤ (∑ i, p i ^ r) - (∑ i, q i ^ r) := hr_m1_min ⟨hr_gt_r1.le, hr_mid1⟩
        have herr := zeroQShift_sum_diff_bound hq hz_pos ha_pos hδ_pos hδ_lt1 hδ_half_a
          hr₁_pos (by linarith) hr_gt_r1.le (by linarith) hK_sum_eq hsum_diff
        have hle_abs := le_trans (le_abs_self _) herr
        unfold klimeshFn
        simp only [show ¬ 1 < r by linarith, hr_lt1.ne, hr_pos, ↓reduceIte]
        exact neg_lt_neg (Real.log_lt_log (sum_rpow_pos_of_prob hqδ_prob) (by linarith [min_le_left m₁ m₂]))
      · have hr_gt_1mη : 1 - η < r := lt_of_not_ge hr_mid1
        by_cases hr_near1 : r ≤ 1 + η
        · exact zeroQShift_klimesh_near_one hp hq rfl hz_pos ha_pos hδ_pos hδ_lt1 hδ_half_a
            hη_pos hη_le_quarter hγ_pos hL_den_eq hK_den_eq hK_num_eq hK_D_eq hδ_q_den hδ_q_D hD_gap hqδ_prob hsum_diff ⟨hr_gt_1mη.le, hr_near1⟩
        · have hr_gt_1pη : 1 + η < r := lt_of_not_ge hr_near1
          have hr_gt1 : 1 < r := by linarith
          by_cases hr_mid2 : r ≤ R₁
          · have hgap : m₂ ≤ (∑ i, q i ^ r) - (∑ i, p i ^ r) := hr_m2_min ⟨hr_gt_1pη.le, hr_mid2⟩
            have herr := zeroQShift_sum_diff_bound hq hz_pos ha_pos hδ_pos hδ_lt1 hδ_half_a
              hr₁_pos (by linarith) (by linarith) hr_mid2 hK_sum_eq hsum_diff
            have hle_abs := neg_le_of_abs_le herr
            unfold klimeshFn
            simp only [hr_gt1, ↓reduceIte]
            exact Real.log_lt_log (sum_rpow_pos_of_prob hp) (by linarith [min_le_right m₁ m₂])
          · exact zeroQShift_klimesh_large hp hp_pos hq_pos_iff rfl hk₀_lt_m hk₀_eq hk₀_lt
              hδ_top hqδ_pos (le_max_right _ _) hr_gt1 (lt_of_not_ge hr_mid2)
  have hneq_qδ : ¬ IsPermEquivalent p q_δ := by
    rintro ⟨σ, rfl⟩
    have h1 := hkl_all 1
    unfold klimeshFn at h1
    simp only [show ¬ (1 : ℝ) < 1 by norm_num, ↓reduceIte] at h1
    simp only [Function.comp_apply] at h1
    rw [Equiv.sum_comp σ (fun i => q_δ i * Real.log (q_δ i))] at h1
    exact lt_irrefl _ h1
  exact catalyticallyMajorized_of_catalyticallyMajorized_of_majorized
    (catalytic_majorization_positive_of_klimesh hp hqδ_prob hp_pos hqδ_pos hneq_qδ hkl_all) hqδ_maj

/-! ## Section 7: Continuity, Perturbation Helpers, and the Four Main Theorems -/

private lemma continuousAt_klimeshFn {d : ℕ} {p : Fin d → ℝ} (hp : IsProbabilityVector p)
    {r : ℝ} (hr : 0 < r ∨ ∀ i, 0 < p i) :
    ContinuousAt (fun v : Fin d → ℝ => klimeshFn r v) p := by
  unfold klimeshFn
  by_cases h1 : 1 < r
  · simp only [h1, ↓reduceIte]
    have hsum : ContinuousAt (fun v : Fin d → ℝ => ∑ i : Fin d, v i ^ r) p :=
      tendsto_finsetSum Finset.univ fun i _ =>
        (continuous_apply i).continuousAt.rpow_const (Or.inr (by linarith))
    exact hsum.log (sum_rpow_pos_of_prob hp).ne'
  · by_cases h1eq : r = 1
    · subst h1eq
      simp only [show ¬ (1 : ℝ) < 1 by norm_num, ↓reduceIte]
      exact (continuous_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
        Real.continuous_mul_log.comp (continuous_apply i)).continuousAt
    · by_cases h0 : 0 < r
      · simp only [h1, h1eq, h0, ↓reduceIte]
        have hsum : ContinuousAt (fun v : Fin d → ℝ => ∑ i : Fin d, v i ^ r) p :=
          tendsto_finsetSum Finset.univ fun i _ =>
            (continuous_apply i).continuousAt.rpow_const (Or.inr h0.le)
        have hneg : ContinuousAt (fun v : Fin d → ℝ => -Real.log (∑ i : Fin d, v i ^ r)) p :=
          (hsum.log (sum_rpow_pos_of_prob hp).ne').neg
        exact hneg
      · have hp_pos : ∀ i, 0 < p i := hr.resolve_left h0
        by_cases h0eq : r = 0
        · subst h0eq
          simp only [show ¬ (1 : ℝ) < 0 by norm_num, show (0 : ℝ) ≠ 1 by norm_num,
            show ¬ (0 : ℝ) < 0 by norm_num, ↓reduceIte]
          have hsum : ContinuousAt (fun v : Fin d → ℝ => ∑ i : Fin d, Real.log (v i)) p :=
            tendsto_finsetSum Finset.univ fun i _ =>
              (continuous_apply i).continuousAt.log (hp_pos i).ne'
          have hneg : ContinuousAt (fun v : Fin d → ℝ => -(∑ i : Fin d, Real.log (v i))) p := hsum.neg
          exact hneg.div_const (d : ℝ)
        · simp only [h1, h1eq, h0, h0eq, ↓reduceIte]
          have hsum : ContinuousAt (fun v : Fin d → ℝ => ∑ i : Fin d, v i ^ r) p :=
            tendsto_finsetSum Finset.univ fun i _ =>
              (continuous_apply i).continuousAt.rpow_const (Or.inl (hp_pos i).ne')
          obtain ⟨i₀, _⟩ := isProbabilityVector_exists_pos hp
          have hpos_sum : 0 < ∑ i : Fin d, p i ^ r :=
            lt_of_lt_of_le (Real.rpow_pos_of_pos (hp_pos i₀) r)
              (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hp_pos i).le r) (Finset.mem_univ i₀))
          exact hsum.log hpos_sum.ne'

private lemma majorized_pointMass {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    {i₀ : Fin d} (hq1 : q i₀ = 1) : Majorized p q := by
  rw [majorized_iff_hinge]
  refine ⟨by rw [hp.2, hq.2], fun t => ?_⟩
  by_cases ht1 : 1 ≤ t
  · have hlhs : ∑ i : Fin d, max (p i - t) 0 = 0 :=
      Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [isProbabilityVector_le_one hp i])
    rw [hlhs]
    exact Finset.sum_nonneg fun i _ => le_max_right _ _
  · by_cases ht0 : t < 0
    · have hlhs : ∑ i : Fin d, max (p i - t) 0 = 1 - (d : ℝ) * t := by
        calc ∑ i : Fin d, max (p i - t) 0
            = ∑ i : Fin d, (p i - t) := Finset.sum_congr rfl fun i _ => max_eq_left (by linarith [hp.1 i])
          _ = 1 - (d : ℝ) * t := by simp [Finset.sum_sub_distrib, hp.2]
      have hrhs : ∑ i : Fin d, max (q i - t) 0 = 1 - (d : ℝ) * t := by
        calc ∑ i : Fin d, max (q i - t) 0
            = ∑ i : Fin d, (q i - t) := Finset.sum_congr rfl fun i _ => max_eq_left (by linarith [hq.1 i])
          _ = 1 - (d : ℝ) * t := by simp [Finset.sum_sub_distrib, hq.2]
      linarith
    · have ht_nn : 0 ≤ t := le_of_not_gt ht0
      have ht_lt1 : t < 1 := lt_of_not_ge ht1
      let S : Finset (Fin d) := Finset.univ.filter fun i => t < p i
      have hlhs : ∑ i : Fin d, max (p i - t) 0 = ∑ i ∈ S, (p i - t) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => t < p i)]
        have h1 : ∑ i ∈ S, max (p i - t) 0 = ∑ i ∈ S, (p i - t) :=
          Finset.sum_congr rfl fun i hi => max_eq_left (by linarith [(Finset.mem_filter.mp hi).2])
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ t < p i), max (p i - t) 0 = 0 :=
          Finset.sum_eq_zero fun i hi => max_eq_right (by linarith [le_of_not_gt (Finset.mem_filter.mp hi).2])
        rw [h1, h2, add_zero]
      rw [hlhs]
      by_cases hS : S.Nonempty
      · have hcard1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
        have hsum_le1 : ∑ i ∈ S, p i ≤ 1 := by
          rw [← hp.2]
          exact Finset.sum_le_univ_sum_of_nonneg hp.1
        have h1 : ∑ i ∈ S, (p i - t) ≤ 1 - t := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          nlinarith
        have h2 : 1 - t ≤ ∑ i : Fin d, max (q i - t) 0 := by
          calc 1 - t = max (q i₀ - t) 0 := by rw [hq1, max_eq_left (by linarith)]
            _ ≤ ∑ i : Fin d, max (q i - t) 0 :=
                Finset.single_le_sum (f := fun i : Fin d => max (q i - t) 0)
                  (fun i _ => le_max_right _ _) (Finset.mem_univ i₀)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
        exact Finset.sum_nonneg fun i _ => le_max_right _ _

private lemma majorized_convex_pointMass {d : ℕ} {q : Fin d → ℝ}
    (hq : IsProbabilityVector q) {i₀ : Fin d} (hmax : ∀ i, q i ≤ q i₀)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let q' : Fin d → ℝ := fun i => (1 - δ) * q i + if i = i₀ then δ else 0
    IsProbabilityVector q' ∧ Majorized q q' := by
  intro q'
  have hq'_prob : IsProbabilityVector q' := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [q']
      split_ifs <;> nlinarith [hq.1 i]
    · simp only [q', Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
  refine ⟨hq'_prob, ?_⟩
  rw [majorized_iff_hinge]
  refine ⟨by rw [hq.2, hq'_prob.2], fun t => ?_⟩
  by_cases ht : q i₀ ≤ t
  · have hlhs : ∑ i : Fin d, max (q i - t) 0 = 0 :=
      Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [hmax i])
    rw [hlhs]
    exact Finset.sum_nonneg fun i _ => le_max_right _ _
  · have ht_lt : t < q i₀ := lt_of_not_ge ht
    let S : Finset (Fin d) := Finset.univ.filter fun i => t < q i
    have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ht_lt⟩
    have hlhs : ∑ i : Fin d, max (q i - t) 0 = ∑ i ∈ S, (q i - t) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => t < q i)]
      have h1 : ∑ i ∈ S, max (q i - t) 0 = ∑ i ∈ S, (q i - t) :=
        Finset.sum_congr rfl fun i hi => max_eq_left (by linarith [(Finset.mem_filter.mp hi).2])
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ t < q i), max (q i - t) 0 = 0 :=
        Finset.sum_eq_zero fun i hi => max_eq_right (by linarith [le_of_not_gt (Finset.mem_filter.mp hi).2])
      rw [h1, h2, add_zero]
    have hsum_le1 : ∑ i ∈ S, q i ≤ 1 := by
      rw [← hq.2]
      exact Finset.sum_le_univ_sum_of_nonneg hq.1
    have hS_le : ∑ i ∈ S, (q i - t) ≤ ∑ i ∈ S, (q' i - t) := by
      have hq'S : ∑ i ∈ S, (q' i - t) = (1 - δ) * (∑ i ∈ S, q i) + δ - (S.card : ℝ) * t := by
        simp only [q', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq', hi₀_mem, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      have hqS : ∑ i ∈ S, (q i - t) = (∑ i ∈ S, q i) - (S.card : ℝ) * t := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hq'S, hqS]
      nlinarith
    calc ∑ i : Fin d, max (q i - t) 0
        = ∑ i ∈ S, (q i - t) := hlhs
      _ ≤ ∑ i ∈ S, (q' i - t) := hS_le
      _ ≤ ∑ i ∈ S, max (q' i - t) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
      _ ≤ ∑ i : Fin d, max (q' i - t) 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun i => le_max_right _ _

private lemma majorized_convex_uniform {d : ℕ} {p : Fin d → ℝ}
    (hp : IsProbabilityVector p) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let p' : Fin d → ℝ := fun i => (1 - δ) * p i + δ / (d : ℝ)
    IsProbabilityVector p' ∧ Majorized p' p := by
  intro p'
  have hd_pos_nat : 0 < d := by
    simpa using Fintype.card_pos_iff.mpr (isProbabilityVector_nonempty hp)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hp'_prob : IsProbabilityVector p' := by
    refine ⟨fun i => by have := hp.1 i; positivity, ?_⟩
    simp only [p', Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
    ring
  refine ⟨hp'_prob, ?_⟩
  let D : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j => (if i = j then 1 - δ else 0) + δ / (d : ℝ)
  refine ⟨D, ?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [D, Matrix.of_apply]
      split_ifs <;> positivity
    · simp only [D, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']; ring
    · simp only [D, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']; ring
  · ext i
    simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hp.2, mul_one, p']

/-! ## Main solved statements (Klimesh 2007 / Turgut 2007 / Brandão et al. 2015) -/

theorem catalytic_majorization_positive {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hneq : ¬ IsPermEquivalent p q) :
    CatalyticallyMajorized p q ↔ ∀ r : ℝ, klimeshFn r p < klimeshFn r q := by
  constructor
  · intro hcat r
    by_cases hr : 0 < r
    · exact klimeshFn_lt_of_catalyticallyMajorized_pos_r hp hq hneq hcat hr
    · exact klimeshFn_lt_of_catalyticallyMajorized_nonpos_r hp hq hq_pos hneq hcat (le_of_not_gt hr)
  · exact catalytic_majorization_positive_of_klimesh hp hq hp_pos hq_pos hneq

theorem catalytic_majorization {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hzero : ¬ ((∃ i, p i = 0) ∧ (∃ i, q i = 0)))
    (hneq : ¬ IsPermEquivalent p q) :
    CatalyticallyMajorized p q ↔ ∀ r : ℝ, klimeshFnEReal r p < klimeshFnEReal r q := by
  constructor
  · exact klimeshFnEReal_lt_of_catalyticallyMajorized hp hq hzero hneq
  · intro hkl
    by_cases hqz : ∃ i, q i = 0
    · have hpz : ¬ ∃ i, p i = 0 := fun hpz => hzero ⟨hpz, hqz⟩
      have hp_pos : ∀ i, 0 < p i := fun i =>
        lt_of_le_of_ne (hp.1 i) (fun h => hpz ⟨i, h.symm⟩)
      have hkl_pos : ∀ r : ℝ, 0 < r → klimeshFn r p < klimeshFn r q := fun r hr => by
        have h := hkl r
        unfold klimeshFnEReal at h
        simp only [hr, ↓reduceIte, EReal.coe_lt_coe_iff] at h
        exact h
      exact catalytic_majorization_of_klimesh_zero_q hp hq hp_pos hqz hkl_pos
    · have hq_pos : ∀ i, 0 < q i := fun i =>
        lt_of_le_of_ne (hq.1 i) (fun h => hqz ⟨i, h.symm⟩)
      have hpz : ¬ ∃ i, p i = 0 := by
        intro hpz
        have h0 := hkl 0
        unfold klimeshFnEReal at h0
        simp only [lt_irrefl (0 : ℝ), ↓reduceIte, hpz, hqz] at h0
        exact not_top_lt h0
      have hp_pos : ∀ i, 0 < p i := fun i =>
        lt_of_le_of_ne (hp.1 i) (fun h => hpz ⟨i, h.symm⟩)
      have hkl_real : ∀ r : ℝ, klimeshFn r p < klimeshFn r q := fun r => by
        have h := hkl r
        unfold klimeshFnEReal at h
        by_cases hr : 0 < r
        · simp only [hr, ↓reduceIte, EReal.coe_lt_coe_iff] at h
          exact h
        · simp only [hr, ↓reduceIte, hpz, hqz, EReal.coe_lt_coe_iff] at h
          exact h
      exact catalytic_majorization_positive_of_klimesh hp hq hp_pos hq_pos hneq hkl_real

theorem catalytic_majorization.variants.approximate {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    (∀ ε : ℝ, 0 < ε → ∃ p' : Fin d → ℝ, IsProbabilityVector p' ∧
      (∑ i, |p' i - p i|) < ε ∧ CatalyticallyMajorized p' q) ↔
      ∀ r : ℝ, klimeshFnEReal r p ≤ klimeshFnEReal r q := by
  have hd_pos_nat : 0 < d := by
    simpa using Fintype.card_pos_iff.mpr (isProbabilityVector_nonempty hp)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  constructor
  · intro happrox r
    unfold klimeshFnEReal
    by_cases hr : 0 < r
    · simp only [hr, ↓reduceIte, EReal.coe_le_coe_iff]
      by_contra hnot
      have hlt : klimeshFn r q < klimeshFn r p := lt_of_not_ge hnot
      have hcont := continuousAt_klimeshFn hp (Or.inl hr)
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont (klimeshFn r p - klimeshFn r q) (by linarith)
      obtain ⟨p', hp', hdist, hcat⟩ := happrox δ hδ_pos
      have hpi_dist : dist p' p < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro i
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ => abs_nonneg (p' j - p j)) (Finset.mem_univ i)) hdist
      have hclose := hδ_spec hpi_dist
      rw [Real.dist_eq, abs_lt] at hclose
      have hle := klimeshFn_le_of_catalyticallyMajorized_pos_r hp' hq hcat hr
      linarith
    · simp only [hr, ↓reduceIte]
      by_cases hqz : ∃ i, q i = 0
      · simp only [hqz, ↓reduceIte]; exact le_top
      · simp only [hqz, ↓reduceIte]
        have hq_pos : ∀ i, 0 < q i := fun i =>
          lt_of_le_of_ne (hq.1 i) (fun h => hqz ⟨i, h.symm⟩)
        have hpz : ¬ ∃ i, p i = 0 := by
          rintro ⟨i₀, hi₀⟩
          let ε : ℝ := Real.exp (-((d : ℝ) * (klimeshFn 0 q + 1)))
          obtain ⟨p', hp', hdist, hcat⟩ := happrox ε (Real.exp_pos _)
          have hp'_pos := pos_of_catalyticallyMajorized_pos hp' hq hq_pos hcat
          have hp'_lt : p' i₀ < ε := by
            have h1 : |p' i₀ - p i₀| < ε :=
              lt_of_le_of_lt (Finset.single_le_sum (fun j _ => abs_nonneg (p' j - p j)) (Finset.mem_univ i₀)) hdist
            rw [hi₀, sub_zero, abs_of_pos (hp'_pos i₀)] at h1
            exact h1
          have hlog_lt : Real.log (p' i₀) < -((d : ℝ) * (klimeshFn 0 q + 1)) := by
            calc Real.log (p' i₀) < Real.log ε := Real.log_lt_log (hp'_pos i₀) hp'_lt
              _ = -((d : ℝ) * (klimeshFn 0 q + 1)) := Real.log_exp _
          have hsum_ge : -Real.log (p' i₀) ≤ -(∑ i : Fin d, Real.log (p' i)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.single_le_sum (fun i _ =>
              neg_nonneg.mpr (Real.log_nonpos (hp'_pos i).le (isProbabilityVector_le_one hp' i))) (Finset.mem_univ i₀)
          have h0 := klimeshFn_le_of_catalyticallyMajorized_nonpos_r hp' hq hq_pos hcat le_rfl
          unfold klimeshFn at h0
          simp only [show ¬ (1 : ℝ) < 0 by norm_num, show (0 : ℝ) ≠ 1 by norm_num,
            show ¬ (0 : ℝ) < 0 by norm_num, ↓reduceIte] at h0
          have h0' := (div_le_iff₀ hd_pos).mp h0
          rw [div_mul_cancel₀ _ hd_pos.ne'] at h0'
          have hq0 : klimeshFn 0 q = -(∑ i, Real.log (q i)) / (d : ℝ) := by
            unfold klimeshFn; simp
          rw [hq0, mul_add, mul_div_cancel₀ _ hd_pos.ne'] at hlog_lt
          linarith
        simp only [hpz, ↓reduceIte, EReal.coe_le_coe_iff]
        have hp_pos : ∀ i, 0 < p i := fun i =>
          lt_of_le_of_ne (hp.1 i) (fun h => hpz ⟨i, h.symm⟩)
        by_contra hnot
        have hlt : klimeshFn r q < klimeshFn r p := lt_of_not_ge hnot
        have hcont := continuousAt_klimeshFn hp (r := r) (Or.inr hp_pos)
        obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont (klimeshFn r p - klimeshFn r q) (by linarith)
        obtain ⟨p', hp', hdist, hcat⟩ := happrox δ hδ_pos
        have hpi_dist : dist p' p < δ := by
          rw [dist_pi_lt_iff hδ_pos]
          intro i
          rw [Real.dist_eq]
          exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ => abs_nonneg (p' j - p j)) (Finset.mem_univ i)) hdist
        have hclose := hδ_spec hpi_dist
        rw [Real.dist_eq, abs_lt] at hclose
        have hle := klimeshFn_le_of_catalyticallyMajorized_nonpos_r hp' hq hq_pos hcat (le_of_not_gt hr)
        linarith
  · intro hkl ε hε
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let p' : Fin d → ℝ := fun i => (1 - δ) * p i + δ / (d : ℝ)
    obtain ⟨hp'_prob, hp'_maj_p⟩ := majorized_convex_uniform hp hδ_pos.le hδ_le1
    change IsProbabilityVector p' at hp'_prob
    change Majorized p' p at hp'_maj_p
    have hp'_pos : ∀ i : Fin d, 0 < p' i := fun i => by
      simp only [p']
      have h1 : 0 ≤ (1 - δ) * p i := mul_nonneg (by linarith) (hp.1 i)
      have h2 : 0 < δ / (d : ℝ) := div_pos hδ_pos hd_pos
      linarith
    have hdist : ∑ i : Fin d, |p' i - p i| < ε := by
      calc ∑ i : Fin d, |p' i - p i|
          = ∑ i : Fin d, δ * |1 / (d : ℝ) - p i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hsub : p' i - p i = δ * (1 / (d : ℝ) - p i) := by simp only [p']; ring
            rw [hsub, abs_mul, abs_of_pos hδ_pos]
        _ ≤ ∑ i : Fin d, δ * (1 / (d : ℝ) + p i) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ hδ_pos.le
            calc |1 / (d : ℝ) - p i| ≤ |1 / (d : ℝ)| + |p i| := abs_sub _ _
              _ = 1 / (d : ℝ) + p i := by rw [abs_of_pos (by positivity), abs_of_nonneg (hp.1 i)]
        _ = 2 * δ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, hp.2]
            field_simp [hd_pos.ne']; ring
        _ < ε := by linarith [min_le_right ((1 : ℝ) / 2) (ε / 4)]
    refine ⟨p', hp'_prob, hdist, ?_⟩
    by_cases hperm : IsPermEquivalent p' q
    · exact catalyticallyMajorized_of_majorized (majorized_of_isPermEquivalent hperm)
    · by_cases hp_unif : p = fun _ : Fin d => (1 : ℝ) / (d : ℝ)
      · have hp'_unif : p' = fun _ : Fin d => (1 : ℝ) / (d : ℝ) := by
          ext i; simp only [p', hp_unif]; ring
        rw [hp'_unif]
        exact catalyticallyMajorized_of_majorized (majorized_uniform hq)
      · have hp'_not_perm_p : ¬ IsPermEquivalent p' p := by
          rintro ⟨σ, hσ⟩
          obtain ⟨i_max, _, hmax_p⟩ := Finset.exists_max_image Finset.univ p
            (Finset.univ_nonempty_iff.mpr (isProbabilityVector_nonempty hp))
          have hmax_gt : 1 / (d : ℝ) < p i_max := by
            by_contra hle
            have hall_le : ∀ i : Fin d, p i ≤ 1 / (d : ℝ) := fun i =>
              le_trans (hmax_p i (Finset.mem_univ i)) (le_of_not_gt hle)
            have hall_eq : ∀ i : Fin d, p i = 1 / (d : ℝ) := fun i => by
              by_contra hne
              have hlt : p i < 1 / (d : ℝ) := lt_of_le_of_ne (hall_le i) hne
              have hsum_lt : ∑ j : Fin d, p j < ∑ _j : Fin d, (1 / (d : ℝ)) :=
                Finset.sum_lt_sum (fun j _ => hall_le j) ⟨i, Finset.mem_univ i, hlt⟩
              simp [hp.2, hd_pos.ne'] at hsum_lt
            exact hp_unif (funext hall_eq)
          have hval := congr_fun hσ (σ.symm i_max)
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at hval
          have hle_max : p' (σ.symm i_max) ≤ (1 - δ) * p i_max + δ / (d : ℝ) := by
            simp only [p']
            have := hmax_p (σ.symm i_max) (Finset.mem_univ _)
            nlinarith
          have hlt_max : (1 - δ) * p i_max + δ / (d : ℝ) < p i_max := by
            have h1 : δ / (d : ℝ) = δ * (1 / (d : ℝ)) := by ring
            rw [h1]; nlinarith
          linarith
        have hzero' : ¬ ((∃ i, p' i = 0) ∧ (∃ i, q i = 0)) := fun ⟨⟨i, hi⟩, _⟩ => (hp'_pos i).ne' hi
        rw [catalytic_majorization hp'_prob hq hzero' hperm]
        intro r
        have hcat_p'p : CatalyticallyMajorized p' p := catalyticallyMajorized_of_majorized hp'_maj_p
        have hkl_r := hkl r
        unfold klimeshFnEReal at hkl_r ⊢
        by_cases hr : 0 < r
        · simp only [hr, ↓reduceIte, EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff] at hkl_r ⊢
          exact lt_of_lt_of_le
            (klimeshFn_lt_of_catalyticallyMajorized_pos_r hp'_prob hp hp'_not_perm_p hcat_p'p hr) hkl_r
        · simp only [hr, ↓reduceIte] at hkl_r ⊢
          have hp'z : ¬ ∃ i, p' i = 0 := fun ⟨i, hi⟩ => (hp'_pos i).ne' hi
          simp only [hp'z, ↓reduceIte]
          by_cases hqz : ∃ i, q i = 0
          · simp only [hqz, ↓reduceIte]; exact EReal.coe_lt_top _
          · simp only [hqz, ↓reduceIte] at hkl_r ⊢
            have hpz : ¬ ∃ i, p i = 0 := by
              intro hpz
              simp only [hpz, ↓reduceIte] at hkl_r
              exact (EReal.coe_lt_top (klimeshFn r q)).not_ge hkl_r
            simp only [hpz, ↓reduceIte, EReal.coe_le_coe_iff] at hkl_r
            have hp_pos : ∀ i, 0 < p i := fun i =>
              lt_of_le_of_ne (hp.1 i) (fun h => hpz ⟨i, h.symm⟩)
            rw [EReal.coe_lt_coe_iff]
            exact lt_of_lt_of_le
              (klimeshFn_lt_of_catalyticallyMajorized_nonpos_r hp'_prob hp hp_pos hp'_not_perm_p hcat_p'p (le_of_not_gt hr))
              hkl_r

theorem catalytic_majorization.variants.approximate_majorizing {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hzero : ¬ ((∃ i, p i = 0) ∧ (∃ i, q i = 0))) :
    (∀ ε : ℝ, 0 < ε → ∃ q' : Fin d → ℝ, IsProbabilityVector q' ∧
      (∑ i, |q' i - q i|) < ε ∧ CatalyticallyMajorized p q') ↔
      ∀ r : ℝ, klimeshFnEReal r p ≤ klimeshFnEReal r q := by
  constructor
  · intro happrox r
    unfold klimeshFnEReal
    by_cases hr : 0 < r
    · simp only [hr, ↓reduceIte, EReal.coe_le_coe_iff]
      by_contra hnot
      have hlt : klimeshFn r q < klimeshFn r p := lt_of_not_ge hnot
      have hcont := continuousAt_klimeshFn hq (Or.inl hr)
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont (klimeshFn r p - klimeshFn r q) (by linarith)
      obtain ⟨q', hq', hdist, hcat⟩ := happrox δ hδ_pos
      have hpi_dist : dist q' q < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro i
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (Finset.single_le_sum (fun j _ => abs_nonneg (q' j - q j)) (Finset.mem_univ i)) hdist
      have hclose := hδ_spec hpi_dist
      rw [Real.dist_eq, abs_lt] at hclose
      have hle := klimeshFn_le_of_catalyticallyMajorized_pos_r hp hq' hcat hr
      linarith
    · simp only [hr, ↓reduceIte]
      by_cases hqz : ∃ i, q i = 0
      · simp only [hqz, ↓reduceIte]; exact le_top
      · simp only [hqz, ↓reduceIte]
        have hq_pos : ∀ i, 0 < q i := fun i =>
          lt_of_le_of_ne (hq.1 i) (fun h => hqz ⟨i, h.symm⟩)
        obtain ⟨i_qmin, _, hq_min_le⟩ := Finset.exists_min_image Finset.univ q
          (Finset.univ_nonempty_iff.mpr (isProbabilityVector_nonempty hq))
        have hqmin_pos : 0 < q i_qmin := hq_pos i_qmin
        have hp_pos : ∀ i, 0 < p i := by
          obtain ⟨q', hq', hdist, hcat⟩ := happrox (q i_qmin) hqmin_pos
          have hq'_pos : ∀ i, 0 < q' i := fun i => by
            have h1 : |q' i - q i| < q i_qmin :=
              lt_of_le_of_lt (Finset.single_le_sum (fun j _ => abs_nonneg (q' j - q j)) (Finset.mem_univ i)) hdist
            have h2 := (abs_lt.mp h1).1
            linarith [hq_min_le i (Finset.mem_univ i)]
          exact pos_of_catalyticallyMajorized_pos hp hq' hq'_pos hcat
        have hpz : ¬ ∃ i, p i = 0 := fun ⟨i, hi⟩ => (hp_pos i).ne' hi
        simp only [hpz, ↓reduceIte, EReal.coe_le_coe_iff]
        by_contra hnot
        have hlt : klimeshFn r q < klimeshFn r p := lt_of_not_ge hnot
        have hcont := continuousAt_klimeshFn hq (r := r) (Or.inr hq_pos)
        obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ := Metric.continuousAt_iff.mp hcont (klimeshFn r p - klimeshFn r q) (by linarith)
        let δ : ℝ := min δ₀ (q i_qmin)
        have hδ_pos : 0 < δ := lt_min hδ₀_pos hqmin_pos
        obtain ⟨q', hq', hdist, hcat⟩ := happrox δ hδ_pos
        have hq'_pos : ∀ i, 0 < q' i := fun i => by
          have h1 : |q' i - q i| < δ :=
            lt_of_le_of_lt (Finset.single_le_sum (fun j _ => abs_nonneg (q' j - q j)) (Finset.mem_univ i)) hdist
          have h2 := (abs_lt.mp h1).1
          linarith [min_le_right δ₀ (q i_qmin), hq_min_le i (Finset.mem_univ i)]
        have hpi_dist : dist q' q < δ₀ := by
          rw [dist_pi_lt_iff hδ₀_pos]
          intro i
          rw [Real.dist_eq]
          exact lt_of_le_of_lt
            (Finset.single_le_sum (fun j _ => abs_nonneg (q' j - q j)) (Finset.mem_univ i))
            (lt_of_lt_of_le hdist (min_le_left _ _))
        have hclose := hδ₀_spec hpi_dist
        rw [Real.dist_eq, abs_lt] at hclose
        have hle := klimeshFn_le_of_catalyticallyMajorized_nonpos_r hp hq' hq'_pos hcat (le_of_not_gt hr)
        linarith
  · intro hkl ε hε
    obtain ⟨i₀, _, hmax_q⟩ := Finset.exists_max_image Finset.univ q
      (Finset.univ_nonempty_iff.mpr (isProbabilityVector_nonempty hq))
    have hq_i₀_pos : 0 < q i₀ := by
      obtain ⟨j, hj⟩ := isProbabilityVector_exists_pos hq
      exact lt_of_lt_of_le hj (hmax_q j (Finset.mem_univ j))
    by_cases hq1 : q i₀ = 1
    · exact ⟨q, hq, by simp [hε], catalyticallyMajorized_of_majorized (majorized_pointMass hp hq hq1)⟩
    · have hq_i₀_lt1 : q i₀ < 1 := lt_of_le_of_ne (isProbabilityVector_le_one hq i₀) hq1
      let δ : ℝ := min (1 / 2) (ε / 4)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let q' : Fin d → ℝ := fun i => (1 - δ) * q i + if i = i₀ then δ else 0
      obtain ⟨hq'_prob, hq_maj_q'⟩ := majorized_convex_pointMass hq (fun i => hmax_q i (Finset.mem_univ i)) hδ_pos.le hδ_lt1.le
      change IsProbabilityVector q' at hq'_prob
      change Majorized q q' at hq_maj_q' 
      have hdist : ∑ i : Fin d, |q' i - q i| < ε := by
        calc ∑ i : Fin d, |q' i - q i|
            = ∑ i : Fin d, δ * |(if i = i₀ then (1 : ℝ) else 0) - q i| := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hsub : q' i - q i = δ * ((if i = i₀ then (1 : ℝ) else 0) - q i) := by
                simp only [q']; split_ifs <;> ring
              rw [hsub, abs_mul, abs_of_pos hδ_pos]
          _ ≤ ∑ i : Fin d, δ * ((if i = i₀ then (1 : ℝ) else 0) + q i) := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ hδ_pos.le
              calc |(if i = i₀ then (1 : ℝ) else 0) - q i|
                  ≤ |if i = i₀ then (1 : ℝ) else 0| + |q i| := abs_sub _ _
                _ = (if i = i₀ then (1 : ℝ) else 0) + q i := by
                    rw [abs_of_nonneg (hq.1 i)]
                    split_ifs <;> simp
          _ = 2 * δ := by
              simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte, hq.2]
              ring
          _ < ε := by linarith [min_le_right ((1 : ℝ) / 2) (ε / 4)]
      refine ⟨q', hq'_prob, hdist, ?_⟩
      by_cases hperm : IsPermEquivalent p q'
      · exact catalyticallyMajorized_of_majorized (majorized_of_isPermEquivalent hperm)
      · have hq'_zero_iff : ∀ i : Fin d, q' i = 0 ↔ q i = 0 := fun i => by
          simp only [q']
          by_cases hi : i = i₀
          · subst hi; simp [show (1 - δ) * q i + δ ≠ 0 by nlinarith, hq_i₀_pos.ne']
          · simp only [hi, ↓reduceIte, add_zero, mul_eq_zero]
            exact ⟨fun h => h.resolve_left (by linarith), fun h => Or.inr h⟩
        have hzero' : ¬ ((∃ i, p i = 0) ∧ (∃ i, q' i = 0)) := fun ⟨hpz, ⟨i, hi⟩⟩ =>
          hzero ⟨hpz, ⟨i, (hq'_zero_iff i).mp hi⟩⟩
        have hq_not_perm_q' : ¬ IsPermEquivalent q q' := by
          rintro ⟨σ, hσ⟩
          have hval := congr_fun hσ (σ.symm i₀)
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at hval
          have hle_max : q (σ.symm i₀) ≤ q i₀ := hmax_q (σ.symm i₀) (Finset.mem_univ _)
          have hq'_i₀ : q' i₀ = (1 - δ) * q i₀ + δ := by simp [q']
          nlinarith
        rw [catalytic_majorization hp hq'_prob hzero' hperm]
        intro r
        have hcat_qq' : CatalyticallyMajorized q q' := catalyticallyMajorized_of_majorized hq_maj_q'
        have hkl_r := hkl r
        unfold klimeshFnEReal at hkl_r ⊢
        by_cases hr : 0 < r
        · simp only [hr, ↓reduceIte, EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff] at hkl_r ⊢
          exact lt_of_le_of_lt hkl_r
            (klimeshFn_lt_of_catalyticallyMajorized_pos_r hq hq'_prob hq_not_perm_q' hcat_qq' hr)
        · simp only [hr, ↓reduceIte] at hkl_r ⊢
          by_cases hqz : ∃ i, q i = 0
          · have hq'z : ∃ i, q' i = 0 := by
              rcases hqz with ⟨i, hi⟩; exact ⟨i, (hq'_zero_iff i).mpr hi⟩
            have hpz : ¬ ∃ i, p i = 0 := fun hpz => hzero ⟨hpz, hqz⟩
            simp only [hq'z, hpz, ↓reduceIte]
            exact EReal.coe_lt_top _
          · have hq'z : ¬ ∃ i, q' i = 0 := fun ⟨i, hi⟩ => hqz ⟨i, (hq'_zero_iff i).mp hi⟩
            simp only [hqz, hq'z, ↓reduceIte] at hkl_r ⊢
            have hpz : ¬ ∃ i, p i = 0 := by
              intro hpz
              simp only [hpz, ↓reduceIte] at hkl_r
              exact (EReal.coe_lt_top (klimeshFn r q)).not_ge hkl_r
            simp only [hpz, ↓reduceIte, EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff] at hkl_r ⊢
            have hq'_pos : ∀ i, 0 < q' i := fun i =>
              lt_of_le_of_ne (hq'_prob.1 i) (fun h => hq'z ⟨i, h.symm⟩)
            exact lt_of_le_of_lt hkl_r
              (klimeshFn_lt_of_catalyticallyMajorized_nonpos_r hq hq'_prob hq'_pos hq_not_perm_q' hcat_qq' (le_of_not_gt hr))

end OpenQuantumProblem4
