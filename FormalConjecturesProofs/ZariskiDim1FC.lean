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

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Zariski Cancellation in Dimension One (Abhyankar–Eakin–Heinzer 1972)

Proves `Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one`: for any field `k`
(of arbitrary characteristic, finite or infinite), the univariate polynomial ring `k[X]` is
cancellative: if `B` is a `k`-algebra with `k[X][Y] ≃ₐ[k] B[Y]`, then `k[X] ≃ₐ[k] B`.
-/

@[expose] public section

namespace Arxiv.«2208.14736»

open Polynomial

/--
A finitely generated `k`-algebra `A` is cancellative if for all finitely generated `k` algebras `B`
such that `B[X] ≅ₖ A[X]` we have `B ≅ₖ A`.
-/
def IsCancellative (k A : Type*) [Field k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] : Prop := ∀ {B : Type*}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B], Nonempty (A[X] ≃ₐ[k] B[X]) →
    Nonempty (A ≃ₐ[k] B)

section Helpers

variable {k : Type*} [Field k]

/-- Total degree of a bivariate polynomial `p : k[X][X]`. -/
private noncomputable def totalDeg (p : k[X][X]) : ℕ :=
  p.support.sup fun j => (p.coeff j).natDegree + j

private lemma coeff_natDegree_add_le_totalDeg (p : k[X][X]) (j : ℕ) (hj : p.coeff j ≠ 0) :
    (p.coeff j).natDegree + j ≤ totalDeg p := by
  exact Finset.le_sup (f := fun j => (p.coeff j).natDegree + j) (Polynomial.mem_support_iff.mpr hj)

private lemma totalDeg_add_le (p q : k[X][X]) :
    totalDeg (p + q) ≤ max (totalDeg p) (totalDeg q) := by
  change (p + q).support.sup (fun j => ((p + q).coeff j).natDegree + j) ≤
    max (totalDeg p) (totalDeg q)
  refine Finset.sup_le fun j hj => ?_
  rw [Polynomial.mem_support_iff, Polynomial.coeff_add] at hj
  rw [Polynomial.coeff_add]
  by_cases hp : p.coeff j = 0
  · rw [hp, zero_add] at hj ⊢
    exact le_trans (coeff_natDegree_add_le_totalDeg q j hj) (le_max_right _ _)
  · by_cases hq : q.coeff j = 0
    · rw [hq, add_zero] at hj ⊢
      exact le_trans (coeff_natDegree_add_le_totalDeg p j hj) (le_max_left _ _)
    · have h1 := coeff_natDegree_add_le_totalDeg p j hp
      have h2 := coeff_natDegree_add_le_totalDeg q j hq
      have h3 := Polynomial.natDegree_add_le (p.coeff j) (q.coeff j)
      omega

private lemma totalDeg_mul_le (p q : k[X][X]) :
    totalDeg (p * q) ≤ totalDeg p + totalDeg q := by
  change (p * q).support.sup (fun j => ((p * q).coeff j).natDegree + j) ≤ totalDeg p + totalDeg q
  refine Finset.sup_le fun j hj => ?_
  rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hj
  rw [Polynomial.coeff_mul]
  have hle : (∑ x ∈ Finset.antidiagonal j, p.coeff x.1 * q.coeff x.2).natDegree ≤
      (Finset.antidiagonal j).sup (fun x => (p.coeff x.1 * q.coeff x.2).natDegree) :=
    Polynomial.natDegree_sum_le (Finset.antidiagonal j) (fun x => p.coeff x.1 * q.coeff x.2)
  have hsup' : (Finset.antidiagonal j).sup
      (fun x => (p.coeff x.1 * q.coeff x.2).natDegree) ≤ totalDeg p + totalDeg q - j := by
    refine Finset.sup_le fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hpx : p.coeff x.1 = 0
    · simp [hpx]
    · by_cases hqx : q.coeff x.2 = 0
      · simp [hqx]
      · have h1 := coeff_natDegree_add_le_totalDeg p x.1 hpx
        have h2 := coeff_natDegree_add_le_totalDeg q x.2 hqx
        have h3 := Polynomial.natDegree_mul_le (p := p.coeff x.1) (q := q.coeff x.2)
        omega
  obtain ⟨x, hx, hxne⟩ : ∃ x ∈ Finset.antidiagonal j, p.coeff x.1 * q.coeff x.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hj (Finset.sum_eq_zero hall)
  rw [Finset.mem_antidiagonal] at hx
  have hpx : p.coeff x.1 ≠ 0 := left_ne_zero_of_mul hxne
  have hqx : q.coeff x.2 ≠ 0 := right_ne_zero_of_mul hxne
  have h1 := coeff_natDegree_add_le_totalDeg p x.1 hpx
  have h2 := coeff_natDegree_add_le_totalDeg q x.2 hqx
  omega

private lemma totalDeg_pow_le (p : k[X][X]) (n : ℕ) :
    totalDeg (p ^ n) ≤ n * totalDeg p := by
  induction n with
  | zero =>
    unfold totalDeg
    refine Finset.sup_le fun j hj => ?_
    rw [pow_zero, Polynomial.mem_support_iff, Polynomial.coeff_one] at hj
    split_ifs at hj with h
    · subst h; simp
    · exact absurd rfl hj
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (totalDeg_mul_le _ _) (Nat.add_le_add_right ih _)

/-- Subspace of `k[X][X]` of total degree at most `D`. -/
private def boundedTotalDeg (k : Type*) [Field k] (D : ℕ) : Submodule k k[X][X] where
  carrier := {p | totalDeg p ≤ D}
  add_mem' {p q} hp hq := le_trans (totalDeg_add_le p q) (max_le hp hq)
  zero_mem' := by simp [totalDeg]
  smul_mem' c p hp := by
    have hpD : totalDeg p ≤ D := hp
    change (c • p).support.sup (fun j => ((c • p).coeff j).natDegree + j) ≤ D
    refine Finset.sup_le fun j hj => ?_
    rw [Polynomial.mem_support_iff, Polynomial.coeff_smul] at hj
    rw [Polynomial.coeff_smul]
    have hpj : p.coeff j ≠ 0 := fun h => hj (by rw [h, smul_zero])
    have hsm : (c • p.coeff j).natDegree ≤ (p.coeff j).natDegree :=
      Polynomial.natDegree_smul_le c (p.coeff j)
    have := coeff_natDegree_add_le_totalDeg p j hpj
    omega

/-- Any three elements `u, v, w ∈ k[X][X]` satisfy a nontrivial polynomial relation over `k`:
there exist `N` and `c : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) → k` not all zero with
`∑ c (a, b, r) • (u ^ a.1 * v ^ b.1 * w ^ r.1) = 0`. -/
private lemma exists_poly_rel_three (u v w : k[X][X]) :
    ∃ (N : ℕ) (c : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) → k),
      (∃ idx, c idx ≠ 0) ∧
      ∑ idx, c idx • (u ^ idx.1.1 * v ^ idx.2.1.1 * w ^ idx.2.2.1) = 0 := by
  let D : ℕ := max (max (totalDeg u) (totalDeg v)) (totalDeg w) + 1
  let N : ℕ := 10 * D ^ 2 + 10
  let M : ℕ := 3 * D * N
  -- Linear map from `boundedTotalDeg k M` into `Fin (M + 1) × Fin (M + 1) → k` by `(i, j) ↦ coeff`.
  let toCoords : boundedTotalDeg k M →ₗ[k] (Fin (M + 1) × Fin (M + 1) → k) :=
    { toFun := fun p ij => (p.1.coeff ij.2.1).coeff ij.1.1
      map_add' := fun p q => by ext ij; simp
      map_smul' := fun c p => by ext ij; simp }
  have htoCoords_inj : Function.Injective toCoords := by
    intro p q hpq
    ext j i
    by_cases hle : i + j ≤ M
    · have := congrFun hpq (⟨i, by omega⟩, ⟨j, by omega⟩)
      exact this
    · have hp0 : (p.1.coeff j).coeff i = 0 := by
        by_contra hne
        have hpj : p.1.coeff j ≠ 0 := fun h => hne (by rw [h, Polynomial.coeff_zero])
        have hi : i ≤ (p.1.coeff j).natDegree := Polynomial.le_natDegree_of_ne_zero hne
        have hj := coeff_natDegree_add_le_totalDeg p.1 j hpj
        have hpM : totalDeg p.1 ≤ M := p.2
        omega
      have hq0 : (q.1.coeff j).coeff i = 0 := by
        by_contra hne
        have hqj : q.1.coeff j ≠ 0 := fun h => hne (by rw [h, Polynomial.coeff_zero])
        have hi : i ≤ (q.1.coeff j).natDegree := Polynomial.le_natDegree_of_ne_zero hne
        have hj := coeff_natDegree_add_le_totalDeg q.1 j hqj
        have hqM : totalDeg q.1 ≤ M := q.2
        omega
      rw [hp0, hq0]
  -- Define monomials inside `boundedTotalDeg k M`.
  let mon : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) → boundedTotalDeg k M := fun idx =>
    ⟨u ^ idx.1.1 * v ^ idx.2.1.1 * w ^ idx.2.2.1, by
      change totalDeg (u ^ idx.1.1 * v ^ idx.2.1.1 * w ^ idx.2.2.1) ≤ M
      have h1 := totalDeg_mul_le (u ^ idx.1.1 * v ^ idx.2.1.1) (w ^ idx.2.2.1)
      have h2 := totalDeg_mul_le (u ^ idx.1.1) (v ^ idx.2.1.1)
      have hu := totalDeg_pow_le u idx.1.1
      have hv := totalDeg_pow_le v idx.2.1.1
      have hw := totalDeg_pow_le w idx.2.2.1
      have hDu : totalDeg u ≤ D := by omega
      have hDv : totalDeg v ≤ D := by omega
      have hDw : totalDeg w ≤ D := by omega
      have ha : idx.1.1 ≤ N := Nat.le_of_lt_succ idx.1.2
      have hb : idx.2.1.1 ≤ N := Nat.le_of_lt_succ idx.2.1.2
      have hc : idx.2.2.1 ≤ N := Nat.le_of_lt_succ idx.2.2.2
      have : idx.1.1 * totalDeg u ≤ N * D := Nat.mul_le_mul ha hDu
      have : idx.2.1.1 * totalDeg v ≤ N * D := Nat.mul_le_mul hb hDv
      have : idx.2.2.1 * totalDeg w ≤ N * D := Nat.mul_le_mul hc hDw
      have hND : N * D + N * D + N * D = M := by dsimp only [M]; ring
      omega⟩
  -- Since `(N + 1)^3 > (M + 1)^2`, `toCoords ∘ mon` is linearly dependent!
  have hnot_li : ¬ LinearIndependent k (toCoords ∘ mon) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hcard
    have hD1 : 1 ≤ D := by omega
    have hgt : (M + 1) * (M + 1) < (N + 1) * ((N + 1) * (N + 1)) := by
      dsimp only [M, N]
      nlinarith [sq_nonneg D]
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hsum, idx₀, hidx₀⟩ := hnot_li
  refine ⟨N, c, ⟨idx₀, hidx₀⟩, ?_⟩
  have hsum' : toCoords (∑ idx, c idx • mon idx) = toCoords 0 := by
    rw [map_sum, map_zero]
    simpa [Function.comp] using hsum
  have hzero : ∑ idx, c idx • mon idx = 0 := htoCoords_inj hsum'
  have := congrArg Subtype.val hzero
  simpa [mon] using this

/-- The ideal `(C X, X)` in `k[X][X]` is not principal, hence `k[X][X]` is not isomorphic to
`k[X]` as a `k`-algebra. -/
private lemma not_iso_poly_bivar_univ : ¬ Nonempty (k[X][X] ≃ₐ[k] k[X]) := by
  rintro ⟨e⟩
  -- In `k[X]`, every ideal is principal; pull back a generator of `(e (C X), e X)`.
  let I : Ideal k[X] := Ideal.span {e (C X), e X}
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  let h : k[X][X] := e.symm g
  have hmem1 : e (C X) ∈ I := Ideal.subset_span (by simp)
  have hmem2 : e X ∈ I := Ideal.subset_span (by simp)
  rw [hg, Ideal.mem_span_singleton] at hmem1 hmem2
  obtain ⟨a, ha⟩ := hmem1
  obtain ⟨b, hb⟩ := hmem2
  have hdvd1 : C X = h * e.symm a := by
    have := congrArg e.symm ha
    simpa [h] using this
  have hdvd2 : X = h * e.symm b := by
    have := congrArg e.symm hb
    simpa [h] using this
  -- From `C X = h * e.symm a`, `h.natDegree = 0`, so `h = C h₀`.
  have hne : h ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdvd2; exact X_ne_zero hdvd2
  have ha_ne : e.symm a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdvd1
    have hX0 : (X : k[X]) = 0 := Polynomial.C_injective (by rw [hdvd1, map_zero])
    exact Polynomial.X_ne_zero hX0
  have hdeg0 : h.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hne ha_ne
    rw [← hdvd1, Polynomial.natDegree_C] at hmul
    omega
  have hC : h = C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  -- From `X = C (h.coeff 0) * e.symm b`, taking `coeff 1` gives `1 = h.coeff 0 * (e.symm b).coeff 1`.
  have h1 : (1 : k[X]) = h.coeff 0 * (e.symm b).coeff 1 := by
    have := congrArg (fun p : k[X][X] => p.coeff 1) hdvd2
    rw [Polynomial.coeff_X_one, hC, Polynomial.coeff_C_mul] at this
    exact this
  -- So `h.coeff 0` is a unit in `k[X]`, hence `h` is a unit in `k[X][X]`, hence `g` is a unit in `k[X]`.
  have hunit_h : IsUnit h := by
    rw [hC]
    exact (IsUnit.of_mul_eq_one _ h1.symm).map C
  have hunit_g : IsUnit g := by
    have := hunit_h.map e
    simpa [h] using this
  -- Therefore `1 ∈ I = Ideal.span {e (C X), e X}`.
  have h1I : (1 : k[X]) ∈ I := by
    rw [hg, Ideal.mem_span_singleton]
    exact hunit_g.dvd
  -- Map `I` via `(eval 0).comp (eval 0) ∘ e.symm : k[X] →+* k` which kills `e (C X)` and `e X`!
  let ev : k[X] →+* k := (Polynomial.evalRingHom 0).comp
    ((Polynomial.evalRingHom (0 : k[X])).comp e.symm.toRingHom)
  have hev_zero : ∀ y ∈ I, ev y = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> simp [ev]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  have h10 := hev_zero 1 h1I
  rw [map_one] at h10
  exact one_ne_zero h10

/-- For any nonconstant `p ∈ k[X][X]` (not in `range (C.comp C)`), there exists a `k`-algebra
homomorphism `π : k[X][X] →ₐ[k] k[X]` such that `(π p).natDegree ≥ 1`. Works over ANY field `k`
(including finite fields) by sending `Y ↦ X ^ M` for sufficiently large `M`. -/
private lemma exists_proj_nonconst (p : k[X][X]) (hp : p ∉ Set.range (algebraMap k k[X][X])) :
    ∃ π : k[X][X] →ₐ[k] k[X], 1 ≤ (π p).natDegree := by
  by_cases hd : p.natDegree = 0
  · refine ⟨(Polynomial.aeval (0 : k[X])).restrictScalars k, ?_⟩
    have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hval : ((Polynomial.aeval (0 : k[X])).restrictScalars k) p = p.coeff 0 := by
      change Polynomial.aeval (0 : k[X]) p = p.coeff 0
      conv_lhs => rw [hpC]
      simp
    rw [hval]
    by_contra hlt
    have h0 : (p.coeff 0).natDegree = 0 := by omega
    apply hp
    let c0 : k := (p.coeff 0).coeff 0
    refine ⟨c0, ?_⟩
    rw [IsScalarTower.algebraMap_apply k k[X] k[X][X], Polynomial.algebraMap_eq,
      Polynomial.algebraMap_eq, hpC, Polynomial.eq_C_of_natDegree_eq_zero h0]
  · -- `p.natDegree ≥ 1`: let `M = 1 + sup_{j ≤ d} (p.coeff j).natDegree`, send `Y ↦ X ^ M`.
    let d := p.natDegree
    have hd_pos : 1 ≤ d := by omega
    let M : ℕ := 1 + p.support.sup fun j => (p.coeff j).natDegree
    have hM_pos : 1 ≤ M := by omega
    refine ⟨(Polynomial.aeval ((X : k[X]) ^ M)).restrictScalars k, ?_⟩
    -- Compute `aeval (X ^ M) p = ∑ j ∈ p.support, p.coeff j * X ^ (M * j)`.
    have heval : ((Polynomial.aeval ((X : k[X]) ^ M)).restrictScalars k) p =
        ∑ j ∈ p.support, p.coeff j * (X : k[X]) ^ (M * j) := by
      change Polynomial.aeval ((X : k[X]) ^ M) p = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      apply Finset.sum_congr rfl
      intro j _
      rw [← pow_mul]
      rfl
    rw [heval]
    -- The `j = d` term has strictly higher `natDegree` than every `j < d` term!
    have hd_mem : d ∈ p.support := by
      rw [Polynomial.mem_support_iff]
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => hd (by rw [h, Polynomial.natDegree_zero]))
    rw [← Finset.add_sum_erase _ _ hd_mem]
    have hlead_ne : p.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd_mem
    have hlead_deg : (p.coeff d * (X : k[X]) ^ (M * d)).natDegree =
        (p.coeff d).natDegree + M * d := by
      rw [Polynomial.natDegree_mul hlead_ne (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]
    have hrest_deg : (∑ j ∈ p.support.erase d, p.coeff j * (X : k[X]) ^ (M * j)).natDegree <
        (p.coeff d * (X : k[X]) ^ (M * d)).natDegree := by
      rw [hlead_deg]
      have hle : (∑ j ∈ p.support.erase d, p.coeff j * (X : k[X]) ^ (M * j)).natDegree ≤
          (p.support.erase d).sup (fun j => (p.coeff j * (X : k[X]) ^ (M * j)).natDegree) :=
        Polynomial.natDegree_sum_le _ _
      refine lt_of_le_of_lt hle ?_
      rw [Finset.sup_lt_iff (by positivity)]
      intro j hj
      have hj_mem := Finset.mem_of_mem_erase hj
      have hj_ne := Finset.ne_of_mem_erase hj
      have hj_le : j ≤ d := Polynomial.le_natDegree_of_mem_supp j hj_mem
      have hj_lt : j < d := lt_of_le_of_ne hj_le hj_ne
      have hcj_lt : (p.coeff j).natDegree < M := by
        have : (p.coeff j).natDegree ≤ p.support.sup fun i => (p.coeff i).natDegree :=
          Finset.le_sup (f := fun i => (p.coeff i).natDegree) hj_mem
        omega
      have hterm : (p.coeff j * (X : k[X]) ^ (M * j)).natDegree ≤ (p.coeff j).natDegree + M * j := by
        exact le_trans (Polynomial.natDegree_mul_le) (by rw [Polynomial.natDegree_X_pow])
      have hMd : M * j + M ≤ M * d := by
        have : j + 1 ≤ d := hj_lt
        calc M * j + M = M * (j + 1) := by ring
          _ ≤ M * d := Nat.mul_le_mul_left M this
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hrest_deg, hlead_deg]
    have : 1 ≤ M * d := Nat.mul_pos hM_pos hd_pos
    omega

/-- Evaluation of a nonzero univariate polynomial `g ∈ k[X]` at a nonconstant `h ∈ k[X]`
is nonzero. -/
private lemma comp_ne_zero_of_natDegree_pos {g h : k[X]} (hg : g ≠ 0) (hh : 1 ≤ h.natDegree) :
    g.comp h ≠ 0 := by
  intro h0
  have hlc := Polynomial.leadingCoeff_comp (show h.natDegree ≠ 0 by omega) (p := g)
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  have h1 : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  have h2 : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hz; rw [hz, Polynomial.natDegree_zero] at hh; omega)
  exact mul_ne_zero h1 (pow_ne_zero _ h2) hlc.symm

/-- `X`-degree of a bivariate polynomial `P ∈ k[X][T]` (`max_j (P.coeff j).natDegree`). -/
private noncomputable def xDeg (P : k[X][X]) : ℕ :=
  P.support.sup fun j => (P.coeff j).natDegree

private lemma xDeg_coeff_le (P : k[X][X]) (j : ℕ) : (P.coeff j).natDegree ≤ xDeg P := by
  by_cases h : P.coeff j = 0
  · simp [h]
  · exact Finset.le_sup (f := fun j => (P.coeff j).natDegree) (Polynomial.mem_support_iff.mpr h)

/-- Swap variables in `k[X][T]`: view `P(X, T)` as a polynomial in `X` with coefficients in `k[T]`,
so `coeff_X (swap P) i = ∑ j, C ((P.coeff j).coeff i) * T^j`. -/
private noncomputable def swapPoly (P : k[X][X]) : k[X][X] :=
  ∑ j ∈ P.support, (P.coeff j).map C * C (X ^ j)

private lemma coeff_swapPoly (P : k[X][X]) (i j : ℕ) :
    ((swapPoly P).coeff i).coeff j = (P.coeff j).coeff i := by
  unfold swapPoly
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ m : ℕ, (((P.coeff m).map C * C (X ^ m)).coeff i).coeff j =
      if m = j then (P.coeff m).coeff i else 0 := by
    intro m
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases h : m = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_ite_eq' P.support j]; simp [hj]
  · rw [Finset.sum_ite_eq' P.support j]
    simp only [hj, ↓reduceIte]
    rw [Polynomial.notMem_support_iff] at hj
    simp [hj]

private lemma swapPoly_add (P Q : k[X][X]) : swapPoly (P + Q) = swapPoly P + swapPoly Q := by
  ext i j
  simp [coeff_swapPoly]

private lemma swapPoly_mul (P Q : k[X][X]) : swapPoly (P * Q) = swapPoly P * swapPoly Q := by
  ext i j
  rw [coeff_swapPoly, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  have h1 : ∑ x ∈ Finset.antidiagonal j, ((P.coeff x.1) * (Q.coeff x.2)).coeff i =
      ∑ x ∈ Finset.antidiagonal j,
        ∑ y ∈ Finset.antidiagonal i, (P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Polynomial.coeff_mul]
  have h2 : ∑ y ∈ Finset.antidiagonal i, ((swapPoly P).coeff y.1 * (swapPoly Q).coeff y.2).coeff j =
      ∑ y ∈ Finset.antidiagonal i,
        ∑ x ∈ Finset.antidiagonal j, (P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 := by
    apply Finset.sum_congr rfl
    intro y _
    rw [Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [coeff_swapPoly, coeff_swapPoly]
  rw [h1, h2, Finset.sum_comm]

private lemma swapPoly_ne_zero {P : k[X][X]} (hP : P ≠ 0) : swapPoly P ≠ 0 := by
  intro h0
  apply hP
  ext j i
  have := congrArg (fun R : k[X][X] => (R.coeff i).coeff j) h0
  simpa [coeff_swapPoly] using this

private lemma natDegree_swapPoly_eq_xDeg (P : k[X][X]) : (swapPoly P).natDegree = xDeg P := by
  by_cases hP : P = 0
  · subst hP; simp [swapPoly, xDeg]
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      ext j
      rw [coeff_swapPoly, Polynomial.coeff_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (xDeg_coeff_le P j) hi)
    · unfold xDeg
      refine Finset.sup_le fun j hj => ?_
      have hne : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
      have hlc : (P.coeff j).coeff (P.coeff j).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hne
      have hcoeff_ne : (swapPoly P).coeff (P.coeff j).natDegree ≠ 0 := by
        intro hz
        have := congrArg (fun q : k[X] => q.coeff j) hz
        rw [coeff_swapPoly, Polynomial.coeff_zero] at this
        exact hlc this
      exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

/-- `swapPoly` sends `P_u(T) = c⁻¹ • (u.map C - C u)` to a polynomial of `X`-degree `u.natDegree`
whose leading `X`-coefficient is the constant `-1 ∈ k[T]` (a unit!). -/
private lemma swapPoly_Pu_deg_and_lc (u : k[X]) (hu : 1 ≤ u.natDegree) :
    let Pu : k[X][X] := C (C u.leadingCoeff⁻¹) * (u.map C - C u)
    (swapPoly Pu).natDegree = u.natDegree ∧
      (swapPoly Pu).leadingCoeff = C (-1 : k) := by
  intro Pu
  have hu_ne : u ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hu; omega
  have hlc_ne : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu_ne
  have hcoeff_Pu : ∀ j i : ℕ, ((swapPoly Pu).coeff i).coeff j =
      u.leadingCoeff⁻¹ * ((if i = 0 then u.coeff j else 0) - (if j = 0 then u.coeff i else 0)) := by
    intro j i
    rw [coeff_swapPoly]
    dsimp only [Pu]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C,
      Polynomial.coeff_C_mul]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, Polynomial.coeff_C]
  have hdeg : (swapPoly Pu).natDegree = u.natDegree := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      ext j
      rw [hcoeff_Pu, Polynomial.coeff_zero]
      have hi0 : i ≠ 0 := by omega
      have hui : u.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
      simp [hi0, hui]
    · apply Polynomial.le_natDegree_of_ne_zero
      intro hz
      have h0 := congrArg (fun q : k[X] => q.coeff 0) hz
      rw [hcoeff_Pu, Polynomial.coeff_zero] at h0
      have hd0 : u.natDegree ≠ 0 := by omega
      simp only [hd0, ↓reduceIte, zero_sub] at h0
      rw [← Polynomial.leadingCoeff, mul_neg, neg_eq_zero, inv_mul_cancel₀ hlc_ne] at h0
      exact one_ne_zero h0
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg]
  ext j
  rw [hcoeff_Pu, Polynomial.coeff_C]
  have hd0 : u.natDegree ≠ 0 := by omega
  simp only [hd0, ↓reduceIte]
  split_ifs with hj
  · subst hj
    simp only [zero_sub, mul_neg]
    exact congrArg Neg.neg (inv_mul_cancel₀ hlc_ne)
  · simp

/-- `Pu = C (C u.leadingCoeff⁻¹) * (u.map C - C u)` is monic of degree `u.natDegree` in `k[X][T]`. -/
private lemma Pu_monic_and_deg (u : k[X]) (hu : 1 ≤ u.natDegree) :
    let Pu : k[X][X] := C (C u.leadingCoeff⁻¹) * (u.map C - C u)
    Pu.Monic ∧ Pu.natDegree = u.natDegree := by
  intro Pu
  have hu_ne : u ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hu; omega
  have hlc_ne : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu_ne
  have hsub_deg : (u.map C - C u).natDegree = u.natDegree := by
    have hmap_deg : (u.map (C : k →+* k[X])).natDegree = u.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective u
    have hlt : (C u : k[X][X]).natDegree < (u.map (C : k →+* k[X])).natDegree := by
      rw [Polynomial.natDegree_C, hmap_deg]; omega
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans hmap_deg
  have hsub_lc : (u.map (C : k →+* k[X]) - C u).leadingCoeff = C u.leadingCoeff := by
    have hd0 : u.natDegree ≠ 0 := by omega
    rw [Polynomial.leadingCoeff, hsub_deg, Polynomial.coeff_sub, Polynomial.coeff_map,
      Polynomial.coeff_C]
    simp only [hd0, ↓reduceIte, sub_zero]
    rfl
  have hPu_deg : Pu.natDegree = u.natDegree := by
    dsimp only [Pu]
    rw [Polynomial.natDegree_C_mul (by
      intro h; exact inv_ne_zero hlc_ne (C_injective (by simpa using h))), hsub_deg]
  refine ⟨?_, hPu_deg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hPu_deg]
  dsimp only [Pu]
  rw [Polynomial.coeff_C_mul, ← hsub_deg, ← Polynomial.leadingCoeff, hsub_lc, ← C_mul,
    inv_mul_cancel₀ hlc_ne, C_1]

private lemma eval₂_algebraMap_X (p : k[X]) :
    Polynomial.eval₂ (algebraMap k k[X]) (X : k[X]) p = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]


private lemma subalgebra_eq_adjoin_of_div_closed {k : Type*} [Field k]
    (S : Subalgebra k k[X])
    (hnonconst : ∃ p ∈ S, 1 ≤ p.natDegree)
    (hS_div : ∀ a ∈ S, ∀ b ∈ S, b ≠ 0 → ∀ w : k[X], b * w = a → w ∈ S) :
    ∃ u ∈ S, 1 ≤ u.natDegree ∧ S = Algebra.adjoin k ({u} : Set k[X]) := by
  classical
  -- Step 5: Pick `u ∈ S` of MINIMAL positive `natDegree` `d ≥ 1`!
  have hex_deg : ∃ d : ℕ, 1 ≤ d ∧ ∃ u ∈ S, u.natDegree = d := by
    obtain ⟨p₀, hp₀, hp₀_deg⟩ := hnonconst
    exact ⟨p₀.natDegree, hp₀_deg, p₀, hp₀, rfl⟩
  let d := Nat.find hex_deg
  obtain ⟨hd_pos, u, hu_mem, hu_deg⟩ := Nat.find_spec hex_deg
  have hd_min : ∀ v ∈ S, 1 ≤ v.natDegree → d ≤ v.natDegree := fun v hv hv1 =>
    Nat.find_min' hex_deg ⟨hv1, v, hv, rfl⟩
  have hu_ne : u ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hu_deg; omega
  have hlc_u_ne : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu_ne
  -- Step 6: Define the subfield `F ⊆ K = FractionRing k[X]` of fractions `a / b` with `a, b ∈ S`.
  let K := FractionRing k[X]
  let j : k[X] →+* K := algebraMap k[X] K
  have hj_inj : Function.Injective j := IsFractionRing.injective k[X] K
  let F : Subfield K :=
    { carrier := {x : K | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = j a / j b}
      zero_mem' := ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp⟩
      one_mem' := ⟨1, S.one_mem, 1, S.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, S.add_mem (S.mul_mem ha₁ hb₂) (S.mul_mem ha₂ hb₁),
          b₁ * b₂, S.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
        have h1 : j b₁ ≠ 0 := by simpa using hj_inj.ne hb₁0
        have h2 : j b₂ ≠ 0 := by simpa using hj_inj.ne hb₂0
        rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]
        congr 1
        ring
      neg_mem' := by
        rintro x ⟨a, ha, b, hb, hb0, rfl⟩
        exact ⟨-a, S.neg_mem ha, b, hb, hb0, by rw [map_neg, neg_div]⟩
      mul_mem' := by
        rintro x y ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
        refine ⟨a₁ * a₂, S.mul_mem ha₁ ha₂, b₁ * b₂, S.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro x ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · subst ha0; exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  -- Note `k[X] ∩ F = S` (by division closure)!
  have hF_inter : ∀ r : k[X], j r ∈ F → r ∈ S := by
    rintro r ⟨a, ha, b, hb, hb0, hr⟩
    have hjb0 : j b ≠ 0 := by simpa using hj_inj.ne hb0
    have hmul : b * r = a := by
      apply hj_inj
      rw [map_mul, hr]
      exact mul_div_cancel₀ _ hjb0
    exact hS_div a ha b hb hb0 r hmul
  -- `Pu_R ∈ k[X][T]` and its lift `Pu_F ∈ F[T]`.
  let Pu_R : k[X][X] := C (C u.leadingCoeff⁻¹) * (u.map C - C u)
  have ⟨hPu_monic, hPu_deg⟩ := Pu_monic_and_deg u (by omega)
  let kToF : k →+* F :=
    { toFun := fun c => ⟨j (C c), ⟨C c, S.algebraMap_mem c, 1, S.one_mem, one_ne_zero, by simp⟩⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  let u_F : F := ⟨j u, ⟨u, hu_mem, 1, S.one_mem, one_ne_zero, by simp⟩⟩
  let Pu_F : F[X] := C (kToF u.leadingCoeff⁻¹) * (u.map kToF - C u_F)
  have hPu_F_map : Pu_F.map F.subtype = Pu_R.map j := by
    dsimp only [Pu_F, Pu_R]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_map]
    rfl
  have hPu_F_deg : Pu_F.natDegree = d := by
    have h1 := Polynomial.natDegree_map_eq_of_injective F.subtype_injective Pu_F
    have h2 := Polynomial.natDegree_map_eq_of_injective hj_inj Pu_R
    rw [hPu_F_map, h2, hPu_deg, hu_deg] at h1
    exact h1.symm
  -- Step 7: `Pu_F` is IRREDUCIBLE in `F[T]`!
  have hPu_irred : Irreducible Pu_F := by
    refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro g h hgh
    by_contra hnot
    push Not at hnot
    obtain ⟨hg_nu, hh_nu⟩ := hnot
    -- Normalize `g, h` to monic factors in `F[T]`.
    have hg_ne : g ≠ 0 := fun hz => by
      rw [hz, zero_mul] at hgh
      rw [hgh, Polynomial.natDegree_zero] at hPu_F_deg; omega
    have hh_ne : h ≠ 0 := fun hz => by
      rw [hz, mul_zero] at hgh
      rw [hgh, Polynomial.natDegree_zero] at hPu_F_deg; omega
    -- Lift `g.map F.subtype` and `h.map F.subtype` to `k[X][T]` via Gauss's lemma!
    have hg_dvd : g.map F.subtype ∣ Pu_R.map j := by
      rw [← hPu_F_map, hgh, Polynomial.map_mul]; exact dvd_mul_right _ _
    have hh_dvd : h.map F.subtype ∣ Pu_R.map j := by
      rw [← hPu_F_map, hgh, Polynomial.map_mul]; exact dvd_mul_left _ _
    obtain ⟨g_R, hg_R⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hPu_monic hg_dvd
    obtain ⟨h_R, hh_R⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hPu_monic hh_dvd
    -- Since `Pu_F` is monic, `g.leadingCoeff * h.leadingCoeff = 1`, so `Pu_R = g_R * h_R`!
    have hPu_F_monic : Pu_F.Monic := by
      have hm : (Pu_F.map F.subtype).Monic := by rw [hPu_F_map]; exact hPu_monic.map j
      rw [Polynomial.Monic] at hm ⊢
      apply F.subtype_injective
      rw [← Polynomial.leadingCoeff_map_of_injective F.subtype_injective, hm, map_one]
    have hlc_prod : (g.map F.subtype).leadingCoeff * (h.map F.subtype).leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← Polynomial.map_mul, ← hgh,
        Polynomial.leadingCoeff_map_of_injective F.subtype_injective, hPu_F_monic.leadingCoeff,
        map_one]
    have hPu_R_eq : Pu_R = g_R * h_R := by
      apply Polynomial.map_injective j hj_inj
      rw [← hPu_F_map, hgh, Polynomial.map_mul, Polynomial.map_mul, ← hg_R, ← hh_R]
      calc (g_R.map j * C (g.map F.subtype).leadingCoeff) *
            (h_R.map j * C (h.map F.subtype).leadingCoeff)
          = g_R.map j * h_R.map j *
              C ((g.map F.subtype).leadingCoeff * (h.map F.subtype).leadingCoeff) := by
            rw [map_mul]; ring
        _ = g_R.map j * h_R.map j := by rw [hlc_prod, map_one, mul_one]
    -- Every coefficient of `g_R` and `h_R` lies in `S`!
    have hg_R_S : ∀ i, g_R.coeff i ∈ S := fun i => by
      apply hF_inter
      have hlc_ne_F : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      have h1 := congrArg (fun p : K[X] => p.coeff i) hg_R
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_map,
        Polynomial.leadingCoeff_map_of_injective F.subtype_injective] at h1
      have hdiv : j (g_R.coeff i) = (g.coeff i : K) / (g.leadingCoeff : K) := by
        have hne : (g.leadingCoeff : K) ≠ 0 := by exact_mod_cast hlc_ne_F
        exact (eq_div_iff hne).mpr h1
      rw [hdiv]
      exact F.div_mem (g.coeff i).2 g.leadingCoeff.2
    have hh_R_S : ∀ i, h_R.coeff i ∈ S := fun i => by
      apply hF_inter
      have hlc_ne_F : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
      have h1 := congrArg (fun p : K[X] => p.coeff i) hh_R
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_map,
        Polynomial.leadingCoeff_map_of_injective F.subtype_injective] at h1
      have hdiv : j (h_R.coeff i) = (h.coeff i : K) / (h.leadingCoeff : K) := by
        have hne : (h.leadingCoeff : K) ≠ 0 := by exact_mod_cast hlc_ne_F
        exact (eq_div_iff hne).mpr h1
      rw [hdiv]
      exact F.div_mem (h.coeff i).2 h.leadingCoeff.2
    -- Apply `swapPoly` to `Pu_R = g_R * h_R`!
    have hswap_eq : swapPoly Pu_R = swapPoly g_R * swapPoly h_R := by
      rw [hPu_R_eq, swapPoly_mul]
    have hg_R_ne : g_R ≠ 0 := fun hz => by rw [hz, zero_mul] at hPu_R_eq; exact hPu_monic.ne_zero hPu_R_eq
    have hh_R_ne : h_R ≠ 0 := fun hz => by rw [hz, mul_zero] at hPu_R_eq; exact hPu_monic.ne_zero hPu_R_eq
    have ⟨hswap_deg, hswap_lc⟩ := swapPoly_Pu_deg_and_lc u (by omega)
    have hdeg_sum : (swapPoly g_R).natDegree + (swapPoly h_R).natDegree = d := by
      rw [← Polynomial.natDegree_mul (swapPoly_ne_zero hg_R_ne) (swapPoly_ne_zero hh_R_ne),
        ← hswap_eq, hswap_deg, hu_deg]
    -- Neither `swapPoly g_R` nor `swapPoly h_R` can have `natDegree = 0`!
    have hg_xdeg_pos : 1 ≤ (swapPoly g_R).natDegree := by
      by_contra hlt
      have h0 : (swapPoly g_R).natDegree = 0 := by omega
      have hlc_mul : (swapPoly g_R).leadingCoeff * (swapPoly h_R).leadingCoeff = C (-1 : k) := by
        rw [← Polynomial.leadingCoeff_mul, ← hswap_eq, hswap_lc]
      have hunit : IsUnit (swapPoly g_R).leadingCoeff :=
        IsUnit.of_mul_eq_one (-(swapPoly h_R).leadingCoeff) (by
          rw [mul_neg, hlc_mul, ← map_neg, neg_neg, map_one])
      have hdeg_lc : (swapPoly g_R).leadingCoeff.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hunit
      -- Since `(swapPoly g_R).natDegree = 0`, `g_R` has all coeffs in `k`, and its `T`-degree is `(swapPoly g_R).coeff 0`'s degree = `0`!
      have hg_R_deg0 : g_R.natDegree = 0 := by
        by_contra hne
        have hlc_g : (g_R.coeff g_R.natDegree) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_R_ne
        have hdg0 : (g_R.coeff g_R.natDegree).natDegree = 0 := by
          have := xDeg_coeff_le g_R g_R.natDegree
          rw [← natDegree_swapPoly_eq_xDeg, h0] at this; omega
        have hc0 : (g_R.coeff g_R.natDegree).coeff 0 ≠ 0 := by
          intro hz
          apply hlc_g
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdg0, hz, map_zero]
        have hsw_c : ((swapPoly g_R).coeff 0).coeff g_R.natDegree ≠ 0 := by
          rw [coeff_swapPoly]; exact hc0
        have hle : g_R.natDegree ≤ ((swapPoly g_R).coeff 0).natDegree :=
          Polynomial.le_natDegree_of_ne_zero hsw_c
        rw [Polynomial.leadingCoeff, h0] at hdeg_lc
        omega
      -- Contradicts `g.natDegree ≥ 1` (Wait: `hg_lt` says `g.degree < Pu_F.degree`; we must show `h` has `deg = Pu_F.deg`!)
      have hg_deg0 : g.natDegree = 0 := by
        have h1 : (g.map F.subtype).natDegree = g_R.natDegree := by
          rw [← hg_R, Polynomial.natDegree_mul_C (Polynomial.leadingCoeff_ne_zero.mpr
            (Polynomial.map_ne_zero hg_ne)), Polynomial.natDegree_map_eq_of_injective hj_inj]
        rw [Polynomial.natDegree_map_eq_of_injective F.subtype_injective] at h1
        omega
      have hg_unit : IsUnit g := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0]
        have hc0 : g.coeff 0 ≠ 0 := fun hz => hg_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0, hz, map_zero])
        exact (IsUnit.mk0 _ hc0).map C
      exact hg_nu hg_unit
    have hh_xdeg_pos : 1 ≤ (swapPoly h_R).natDegree := by
      by_contra hlt
      have h0 : (swapPoly h_R).natDegree = 0 := by omega
      have hlc_mul : (swapPoly g_R).leadingCoeff * (swapPoly h_R).leadingCoeff = C (-1 : k) := by
        rw [← Polynomial.leadingCoeff_mul, ← hswap_eq, hswap_lc]
      have hunit : IsUnit (swapPoly h_R).leadingCoeff :=
        IsUnit.of_mul_eq_one (-(swapPoly g_R).leadingCoeff) (by
          rw [mul_neg, mul_comm, hlc_mul, ← map_neg, neg_neg, map_one])
      have hdeg_lc : (swapPoly h_R).leadingCoeff.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hunit
      have hh_R_deg0 : h_R.natDegree = 0 := by
        by_contra hne
        have hlc_h : (h_R.coeff h_R.natDegree) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_R_ne
        have hdh0 : (h_R.coeff h_R.natDegree).natDegree = 0 := by
          have := xDeg_coeff_le h_R h_R.natDegree
          rw [← natDegree_swapPoly_eq_xDeg, h0] at this; omega
        have hc0 : (h_R.coeff h_R.natDegree).coeff 0 ≠ 0 := by
          intro hz
          apply hlc_h
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdh0, hz, map_zero]
        have hsw_c : ((swapPoly h_R).coeff 0).coeff h_R.natDegree ≠ 0 := by
          rw [coeff_swapPoly]; exact hc0
        have hle : h_R.natDegree ≤ ((swapPoly h_R).coeff 0).natDegree :=
          Polynomial.le_natDegree_of_ne_zero hsw_c
        rw [Polynomial.leadingCoeff, h0] at hdeg_lc
        omega
      have hh_deg0 : h.natDegree = 0 := by
        have h1 : (h.map F.subtype).natDegree = h_R.natDegree := by
          rw [← hh_R, Polynomial.natDegree_mul_C (Polynomial.leadingCoeff_ne_zero.mpr
            (Polynomial.map_ne_zero hh_ne)), Polynomial.natDegree_map_eq_of_injective hj_inj]
        rw [Polynomial.natDegree_map_eq_of_injective F.subtype_injective] at h1
        omega
      have hh_unit : IsUnit h := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg0]
        have hc0 : h.coeff 0 ≠ 0 := fun hz => hh_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg0, hz, map_zero])
        exact (IsUnit.mk0 _ hc0).map C
      exact hh_nu hh_unit
    -- Since both `g_R` and `h_R` have `xDeg ≥ 1` and all coeffs in `S`, both have `xDeg ≥ d`!
    have hg_ge_d : d ≤ (swapPoly g_R).natDegree := by
      rw [natDegree_swapPoly_eq_xDeg] at hg_xdeg_pos ⊢
      obtain ⟨j, hj, hj_pos⟩ : ∃ j ∈ g_R.support, 1 ≤ (g_R.coeff j).natDegree := by
        by_contra hall
        push Not at hall
        have : xDeg g_R ≤ 0 := Finset.sup_le fun j hj => by have := hall j hj; omega
        omega
      exact le_trans (hd_min (g_R.coeff j) (hg_R_S j) hj_pos) (xDeg_coeff_le g_R j)
    have hh_ge_d : d ≤ (swapPoly h_R).natDegree := by
      rw [natDegree_swapPoly_eq_xDeg] at hh_xdeg_pos ⊢
      obtain ⟨j, hj, hj_pos⟩ : ∃ j ∈ h_R.support, 1 ≤ (h_R.coeff j).natDegree := by
        by_contra hall
        push Not at hall
        have : xDeg h_R ≤ 0 := Finset.sup_le fun j hj => by have := hall j hj; omega
        omega
      exact le_trans (hd_min (h_R.coeff j) (hh_R_S j) hj_pos) (xDeg_coeff_le h_R j)
    omega
  -- Step 8: Every `w ∈ S` lies in `Algebra.adjoin k {u}` via `modByMonic` by `Pu` over `k[u]`!
  let ku : Subalgebra k k[X] := Algebra.adjoin k ({u} : Set k[X])
  have hku_le_S : ku ≤ S := Algebra.adjoin_le (by simp [hu_mem])
  -- Lift `Pu` to `Pu_ku : ku[T]` (monic of degree `d`)!
  let u_ku : ku := ⟨u, Algebra.subset_adjoin (Set.mem_singleton u)⟩
  let Pu_ku : ku[X] := C (algebraMap k ku u.leadingCoeff⁻¹) * (u.map (algebraMap k ku) - C u_ku)
  have hPu_ku_monic : Pu_ku.Monic := by
    have hmap_deg : (u.map (algebraMap k ku)).natDegree = u.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap k ku).injective u
    have hsub_deg : (u.map (algebraMap k ku) - C u_ku).natDegree = u.natDegree := by
      have hlt : (C u_ku : ku[X]).natDegree < (u.map (algebraMap k ku)).natDegree := by
        rw [Polynomial.natDegree_C, hmap_deg]; omega
      exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans hmap_deg
    have hdeg : Pu_ku.natDegree = u.natDegree := by
      dsimp only [Pu_ku]
      rw [Polynomial.natDegree_C_mul (by
        intro h0; exact inv_ne_zero hlc_u_ne ((algebraMap k ku).injective (by simpa using h0))),
        hsub_deg]
    have hd0 : u.natDegree ≠ 0 := by omega
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp only [Pu_ku]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C]
    simp only [hd0, ↓reduceIte, sub_zero]
    rw [← Polynomial.leadingCoeff, ← map_mul, inv_mul_cancel₀ hlc_u_ne, map_one]
  have hPu_ku_deg : Pu_ku.natDegree = d := by
    have hinj_ku : Function.Injective (algebraMap ku k[X]) := Subtype.val_injective
    have hmap := Polynomial.natDegree_map_eq_of_injective hinj_ku Pu_ku
    have hval : Pu_ku.map (algebraMap ku k[X]) = Pu_R := by
      ext i
      simp [Pu_ku, Pu_R, u_ku, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_C]
    rw [hval, hPu_deg, hu_deg] at hmap
    exact hmap.symm
  -- Show `S ≤ ku`!
  have hS_le_ku : S ≤ ku := by
    intro w hw
    -- Divide `w.map (algebraMap k ku)` by `Pu_ku` in `ku[T]`: `w(T) = Q(T) * Pu_ku(T) + R(T)`!
    let wT : ku[X] := w.map (algebraMap k ku)
    let Q := wT /ₘ Pu_ku
    let R := wT %ₘ Pu_ku
    have hdiv : R + Pu_ku * Q = wT := Polynomial.modByMonic_add_div wT Pu_ku
    have hR_deg : R.natDegree < d := by
      have hdeg := Polynomial.degree_modByMonic_lt wT hPu_ku_monic
      by_cases hR0 : R = 0
      · rw [hR0, Polynomial.natDegree_zero]; exact hd_pos
      · rw [Polynomial.degree_eq_natDegree hR0,
          Polynomial.degree_eq_natDegree hPu_ku_monic.ne_zero, hPu_ku_deg] at hdeg
        exact_mod_cast hdeg
    -- Build `H(T) := R(T) - C w ∈ F[T]`: it has `natDegree < d` and vanishes at `T = j X ∈ K`!
    let incl : ku →+* F :=
      { toFun := fun x => ⟨j x.1, ⟨x.1, hku_le_S x.2, 1, S.one_mem, one_ne_zero, by simp⟩⟩
        map_one' := by ext; simp
        map_mul' := fun _ _ => by ext; simp
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp }
    let w_F : F := ⟨j w, ⟨w, hw, 1, S.one_mem, one_ne_zero, by simp⟩⟩
    let H : F[X] := R.map incl - C w_F
    have hH_eval : Polynomial.eval₂ F.subtype (j X) H = 0 := by
      -- Compute `eval₂ (algebraMap ku k[X]) X` of `hdiv` first!
      have hPu_eval : Polynomial.eval₂ (algebraMap ku k[X]) X Pu_ku = 0 := by
        dsimp only [Pu_ku]
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_C,
          Polynomial.eval₂_map]
        have hcomp : (algebraMap ku k[X]).comp (algebraMap k ku) = algebraMap k k[X] := rfl
        rw [hcomp, eval₂_algebraMap_X]
        change algebraMap k k[X] u.leadingCoeff⁻¹ * (u - u) = 0
        rw [sub_self, mul_zero]
      have hR_eval : Polynomial.eval₂ (algebraMap ku k[X]) X R = w := by
        have h1 := congrArg (Polynomial.eval₂ (algebraMap ku k[X]) X) hdiv
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hPu_eval, zero_mul, add_zero] at h1
        have h2 : Polynomial.eval₂ (algebraMap ku k[X]) X wT = w := by
          dsimp only [wT]
          rw [Polynomial.eval₂_map]
          have hcomp : (algebraMap ku k[X]).comp (algebraMap k ku) = algebraMap k k[X] := rfl
          rw [hcomp, eval₂_algebraMap_X]
        rw [h2] at h1
        exact h1
      dsimp only [H]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_map]
      have hcomp : F.subtype.comp incl = j.comp (algebraMap ku k[X]) := by
        ext x; rfl
      rw [hcomp, ← Polynomial.hom_eval₂ R (algebraMap ku k[X]) j X, hR_eval]
      exact sub_self (j w)
    -- `Pu_F` also vanishes at `j X ∈ K`!
    have hPu_F_eval : Polynomial.eval₂ F.subtype (j X) Pu_F = 0 := by
      have hPu_R_eval : Polynomial.eval₂ (RingHom.id k[X]) X Pu_R = 0 := by
        dsimp only [Pu_R]
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_C,
          Polynomial.eval₂_map]
        have : (RingHom.id k[X]).comp (C : k →+* k[X]) = algebraMap k k[X] := rfl
        rw [this, eval₂_algebraMap_X]
        simp
      have h1 : Polynomial.eval₂ F.subtype (j X) Pu_F = (Pu_F.map F.subtype).eval (j X) := by
        rw [Polynomial.eval_map]
      rw [h1, hPu_F_map, ← Polynomial.eval₂_eq_eval_map]
      have h2 := Polynomial.hom_eval₂ Pu_R (RingHom.id k[X]) j X
      rw [hPu_R_eval, map_zero] at h2
      simpa using h2.symm
    -- If `H ≠ 0`, since `H.natDegree < d = Pu_F.natDegree` and `Pu_F` is irreducible in `F[T]`,
    -- `gcd H Pu_F = 1`, giving `a * H + b * Pu_F = 1` in `F[T]`, contradiction at `j X`!
    have hH_zero : H = 0 := by
      by_contra hH_ne
      have hH_deg : H.natDegree < Pu_F.natDegree := by
        rw [hPu_F_deg]
        refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
          (max_lt ?_ (by rw [Polynomial.natDegree_C]; omega))
        exact lt_of_le_of_lt (Polynomial.natDegree_map_le (f := incl) (p := R)) hR_deg
      have hnot_dvd : ¬ Pu_F ∣ H := by
        intro hdvd
        have hle := Polynomial.natDegree_le_of_dvd hdvd hH_ne
        omega
      have hcop : IsCoprime Pu_F H := hPu_irred.coprime_iff_not_dvd.mpr hnot_dvd
      obtain ⟨s, t, hst⟩ := hcop
      have hev := congrArg (Polynomial.eval₂ F.subtype (j X)) hst
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul (p := s) (q := Pu_F),
        Polynomial.eval₂_mul (p := t) (q := H),
        hPu_F_eval, hH_eval, mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
      exact zero_ne_one hev
    -- Taking `coeff 0` of `H = 0` gives `j (R.coeff 0).1 = j w`, hence `w = (R.coeff 0).1 ∈ ku`!
    have hc0 := congrArg (fun p : F[X] => p.coeff 0) hH_zero
    rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero, sub_eq_zero] at hc0
    have hval := congrArg Subtype.val hc0
    have hw_eq : (R.coeff 0).1 = w := hj_inj hval
    rw [← hw_eq]
    exact (R.coeff 0).2
  exact ⟨u, hu_mem, by omega, le_antisymm hS_le_ku hku_le_S⟩

end Helpers

/--
**Abhyankar–Eakin–Heinzer (1972):** The single-variable polynomial ring `k[X]` is cancellative
over any field `k` in any characteristic.
-/
theorem zariski_cancellation_problem.variants.dim_one
    {k : Type*} [Field k] : IsCancellative k k[X] := by
  classical
  intro B _ _ _ ⟨φ⟩
  let ψ : B[X] ≃ₐ[k] k[X][X] := φ.symm
  -- Embed `B ↪ k[X][X]` via `ψ ∘ C`.
  let ι : B →ₐ[k] k[X][X] := ψ.toAlgHom.comp (Polynomial.CAlgHom (R := k) (A := B))
  have hι_inj : Function.Injective ι := ψ.injective.comp Polynomial.C_injective
  have : IsDomain B := Function.Injective.isDomain ι.toRingHom hι_inj
  -- Step 1: `B` contains an element not in the image of `k` (otherwise `B ≃ₐ[k] k` and `k[X][X] ≃ₐ[k] k[X]`).
  have hex_nonconst : ∃ b₀ : B, ι b₀ ∉ Set.range (algebraMap k k[X][X]) := by
    by_contra hall
    push Not at hall
    -- Every `b : B` equals `algebraMap k B c` for a unique `c : k`.
    have hsurj : Function.Surjective (algebraMap k B) := by
      intro b
      obtain ⟨c, hc⟩ := hall b
      refine ⟨c, hι_inj ?_⟩
      rw [AlgHom.commutes, hc]
    have hinj : Function.Injective (algebraMap k B) := by
      intro c₁ c₂ h
      have h' : algebraMap k k[X][X] c₁ = algebraMap k k[X][X] c₂ := by
        rw [← ι.commutes, ← ι.commutes, h]
      exact (algebraMap k k[X][X]).injective h'
    let eBk : B ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k B) ⟨hinj, hsurj⟩).symm
    let ePoly : B[X] ≃ₐ[k] k[X] := Polynomial.mapAlgEquiv eBk
    exact not_iso_poly_bivar_univ ⟨φ.trans ePoly⟩
  obtain ⟨b₀, hb₀⟩ := hex_nonconst
  -- Step 2: Project `k[X][X] →ₐ[k] k[X]` so `f b₀` has `natDegree ≥ 1`.
  obtain ⟨π, hπb₀⟩ := exists_proj_nonconst (ι b₀) hb₀
  let f : B →ₐ[k] k[X] := π.comp ι
  -- Step 3: `f : B →ₐ[k] k[X]` is injective!
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp_ne
    -- Use `exists_poly_rel_three` on `u = ι p`, `v = ι b₀`, `w = ψ X` in `k[X][X]`.
    obtain ⟨N, c, ⟨idx₀, hidx₀⟩, hrel⟩ := exists_poly_rel_three (ι p) (ι b₀) (ψ X)
    -- Apply `φ : k[X][X] ≃ₐ[k] B[X]`: `φ (ι p) = C p`, `φ (ι b₀) = C b₀`, `φ (ψ X) = X`.
    have hrelB : ∑ idx : Fin (N + 1) × Fin (N + 1) × Fin (N + 1),
        c idx • (C p ^ idx.1.1 * C b₀ ^ idx.2.1.1 * (X : B[X]) ^ idx.2.2.1) = 0 := by
      have hmap := congrArg φ hrel
      rw [map_sum, map_zero] at hmap
      convert hmap using 2 with idx
      rw [map_smul, map_mul, map_mul, map_pow, map_pow, map_pow]
      have h1 : φ (ι p) = C p := by simp [ι, ψ]
      have h2 : φ (ι b₀) = C b₀ := by simp [ι, ψ]
      have h3 : φ (ψ X) = X := by simp [ψ]
      rw [h1, h2, h3]
    -- Extract the `r = idx₀.2.2.1` coefficient in `B[X]`!
    let r₀ : Fin (N + 1) := idx₀.2.2
    have hcoeff_r : ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        c (a, b, r₀) • (p ^ a.1 * b₀ ^ b.1) = 0 := by
      have hc0 := congrArg (fun q : B[X] => q.coeff r₀.1) hrelB
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc0
      have hterm : ∀ idx : Fin (N + 1) × Fin (N + 1) × Fin (N + 1),
          (c idx • (C p ^ idx.1.1 * C b₀ ^ idx.2.1.1 * (X : B[X]) ^ idx.2.2.1)).coeff r₀.1 =
          if idx.2.2 = r₀ then c idx • (p ^ idx.1.1 * b₀ ^ idx.2.1.1) else 0 := by
        intro idx
        rw [← C_pow, ← C_pow, ← C_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply k B B[X],
          Polynomial.algebraMap_eq, ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases h : idx.2.2 = r₀
        · rw [h]; simp [Algebra.smul_def]
        · have hne : r₀.1 ≠ idx.2.2.1 := fun heq => h (Fin.ext heq.symm)
          simp [h, hne]
      simp_rw [hterm] at hc0
      rw [Fintype.sum_prod_type] at hc0
      simp_rw [Fintype.sum_prod_type] at hc0
      simpa using hc0
    -- Build the bivariate polynomial `G(U, V) = ∑ a, ∑ b, C (C (c (a, b, r₀)) * V^b) * U^a ∈ k[V][U]`.
    let gCoeff : Fin (N + 1) → k[X] := fun a =>
      ∑ b : Fin (N + 1), C (c (a, b, r₀)) * X ^ b.1
    have hex_a : ∃ a : Fin (N + 1), gCoeff a ≠ 0 := by
      refine ⟨idx₀.1, fun hz => ?_⟩
      have hcoeff_b := congrArg (fun q : k[X] => q.coeff idx₀.2.1.1) hz
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff_b
      simp_rw [Polynomial.coeff_C_mul_X_pow] at hcoeff_b
      have : ∑ b : Fin (N + 1), (if idx₀.2.1.1 = b.1 then c (idx₀.1, b, r₀) else 0) =
          c (idx₀.1, idx₀.2.1, r₀) := by
        rw [Finset.sum_eq_single idx₀.2.1]
        · simp
        · intro b _ hne
          have hne' : idx₀.2.1.1 ≠ b.1 := fun h => hne (Fin.ext h.symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [this] at hcoeff_b
      exact hidx₀ hcoeff_b
    -- Pick the MINIMUM `a₀` with `gCoeff a₀ ≠ 0`.
    let S_a : Finset ℕ := (Finset.univ.filter fun a : Fin (N + 1) => gCoeff a ≠ 0).image Fin.val
    have hSa_ne : S_a.Nonempty := by
      obtain ⟨a, ha⟩ := hex_a
      exact ⟨a.1, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩⟩
    let a₀ := S_a.min' hSa_ne
    have ha₀_mem : a₀ ∈ S_a := Finset.min'_mem S_a hSa_ne
    obtain ⟨a₀_fin, ha₀_filt, ha₀_eq⟩ := Finset.mem_image.mp ha₀_mem
    have ha₀_ne : gCoeff a₀_fin ≠ 0 := (Finset.mem_filter.mp ha₀_filt).2
    -- Rewrite `hcoeff_r` as `p ^ a₀ * ∑_{a ≥ a₀} (aeval b₀ (gCoeff a)) * p ^ (a - a₀) = 0`.
    have hfactor : p ^ a₀ * ∑ a : Fin (N + 1),
        (if a₀ ≤ a.1 then Polynomial.aeval b₀ (gCoeff a) * p ^ (a.1 - a₀) else 0) = 0 := by
      rw [Finset.mul_sum]
      have hterm_eq : ∀ a : Fin (N + 1),
          p ^ a₀ * (if a₀ ≤ a.1 then Polynomial.aeval b₀ (gCoeff a) * p ^ (a.1 - a₀) else 0) =
          ∑ b : Fin (N + 1), c (a, b, r₀) • (p ^ a.1 * b₀ ^ b.1) := by
        intro a
        have haeval : Polynomial.aeval b₀ (gCoeff a) =
            ∑ b : Fin (N + 1), c (a, b, r₀) • b₀ ^ b.1 := by
          dsimp only [gCoeff]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
        by_cases hle : a₀ ≤ a.1
        · simp only [hle, ↓reduceIte]
          rw [haeval, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [Algebra.smul_def, Algebra.smul_def]
          have hpow : p ^ a₀ * p ^ (a.1 - a₀) = p ^ a.1 := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          calc p ^ a₀ * (algebraMap k B (c (a, b, r₀)) * b₀ ^ b.1 * p ^ (a.1 - a₀))
              = algebraMap k B (c (a, b, r₀)) * ((p ^ a₀ * p ^ (a.1 - a₀)) * b₀ ^ b.1) := by ring
            _ = algebraMap k B (c (a, b, r₀)) * (p ^ a.1 * b₀ ^ b.1) := by rw [hpow]
        · simp only [hle, ↓reduceIte, mul_zero]
          have hg0 : gCoeff a = 0 := by
            by_contra hne
            have hmem : a.1 ∈ S_a :=
              Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
            exact hle (Finset.min'_le S_a a.1 hmem)
          have h0 : Polynomial.aeval b₀ (gCoeff a) = 0 := by rw [hg0, map_zero]
          rw [haeval] at h0
          have hmul0 : p ^ a.1 * ∑ b : Fin (N + 1), c (a, b, r₀) • b₀ ^ b.1 = 0 := by
            rw [h0, mul_zero]
          rw [Finset.mul_sum] at hmul0
          rw [← hmul0]
          apply Finset.sum_congr rfl
          intro b _
          rw [Algebra.smul_def, Algebra.smul_def]; ring
      simp_rw [hterm_eq]
      exact hcoeff_r
    have hsum_zero : ∑ a : Fin (N + 1),
        (if a₀ ≤ a.1 then Polynomial.aeval b₀ (gCoeff a) * p ^ (a.1 - a₀) else 0) = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero a₀ hp_ne)
    -- Apply `f : B →ₐ[k] k[X]` (`f p = 0`): only `a = a₀_fin` survives!
    have hf_sum := congrArg f hsum_zero
    rw [map_sum, map_zero] at hf_sum
    have hsurv : ∑ a : Fin (N + 1), f (if a₀ ≤ a.1 then Polynomial.aeval b₀ (gCoeff a) * p ^ (a.1 - a₀) else 0) =
        (gCoeff a₀_fin).comp (f b₀) := by
      rw [Finset.sum_eq_single a₀_fin]
      · rw [ha₀_eq]
        simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
        rw [← Polynomial.aeval_algHom_apply f b₀ (gCoeff a₀_fin)]
        rw [Polynomial.aeval_def, Polynomial.comp]
        rfl
      · intro a _ hne
        by_cases hle : a₀ ≤ a.1
        · have hlt : a₀ < a.1 := lt_of_le_of_ne hle (fun heq => hne (Fin.ext (by omega)))
          simp only [hle, ↓reduceIte]
          rw [map_mul, map_pow, hp, zero_pow (by omega), mul_zero]
        · simp only [hle, ↓reduceIte, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsurv] at hf_sum
    exact comp_ne_zero_of_natDegree_pos ha₀_ne hπb₀ hf_sum
  -- Step 4: `S := f.range ⊆ k[X]` is closed under exact division in `k[X]`!
  let S : Subalgebra k k[X] := f.range
  have hS_nonconst : f b₀ ∈ S ∧ 1 ≤ (f b₀).natDegree := ⟨⟨b₀, rfl⟩, hπb₀⟩
  -- Every `w ∈ k[X]` is integral over `S` (since `X` satisfies monic `(lc h)⁻¹(h(T) - h)` over `S`).
  have hX_int : IsIntegral S (X : k[X]) := by
    let h := f b₀
    have hh_deg : 1 ≤ h.natDegree := hπb₀
    have hh_ne : h ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at hh_deg; omega
    have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
    let hS : S := ⟨h, ⟨b₀, rfl⟩⟩
    let Q : S[X] := C (algebraMap k S h.leadingCoeff⁻¹) * (h.map (algebraMap k S) - C hS)
    refine ⟨Q, ?_, ?_⟩
    · -- `Q` is monic
      have hmap_deg : (h.map (algebraMap k S)).natDegree = h.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap k S).injective h
      have hsub_deg : (h.map (algebraMap k S) - C hS).natDegree = h.natDegree := by
        have hlt : (C hS : S[X]).natDegree < (h.map (algebraMap k S)).natDegree := by
          rw [Polynomial.natDegree_C, hmap_deg]; omega
        exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans hmap_deg
      have hQ_deg : Q.natDegree = h.natDegree := by
        dsimp only [Q]
        rw [Polynomial.natDegree_C_mul (by
          intro h0; exact inv_ne_zero hlc_ne ((algebraMap k S).injective (by simpa using h0))),
          hsub_deg]
      have hd0 : h.natDegree ≠ 0 := by omega
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg]
      dsimp only [Q]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C]
      simp only [hd0, ↓reduceIte, sub_zero]
      rw [← Polynomial.leadingCoeff, ← map_mul, inv_mul_cancel₀ hlc_ne, map_one]
    · -- `eval₂ (algebraMap S k[X]) X Q = 0`
      dsimp only [Q]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_C,
        Polynomial.eval₂_map]
      have hcomp : (algebraMap S k[X]).comp (algebraMap k S) = algebraMap k k[X] := rfl
      rw [hcomp, eval₂_algebraMap_X]
      change algebraMap k k[X] h.leadingCoeff⁻¹ * (h - h) = 0
      rw [sub_self, mul_zero]
  have hall_int : ∀ w : k[X], IsIntegral S w := by
    intro w
    induction w using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact (isIntegral_algebraMap (x := algebraMap k S a)).mul (hX_int.pow n)
  -- Exact-division closure of `S` inside `k[X]`, proved using `IsIntegrallyClosed k[X][X]`.
  have hS_div : ∀ a b : B, b ≠ 0 → ∀ w : k[X], f b * w = f a → w ∈ S := by
    intro a b hb w hbw
    obtain ⟨M, hM_monic, hM_root⟩ := hall_int w
    -- Lift `M : S[X]` to `M_B : B[X]` using `f`'s injectivity (`f.rangeRestrict` is an equiv!).
    let eBS : B ≃ₐ[k] S := AlgEquiv.ofBijective f.rangeRestrict
      ⟨fun x y h => hf_inj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
    let M_B : B[X] := M.map eBS.symm.toRingHom
    have hMB_monic : M_B.Monic := hM_monic.map _
    -- Homogenize: `a^n + ∑_{i < n} M_B.coeff i * a^i * b^(n - i) = 0` in `B`!
    let n := M_B.natDegree
    have hn_eq : M.natDegree = n :=
      (Polynomial.natDegree_map_eq_of_injective eBS.symm.injective M).symm
    have hhom_k : ∑ i ∈ Finset.range (n + 1), f (M_B.coeff i) * (f a) ^ i * (f b) ^ (n - i) = 0 := by
      have hmul : (f b) ^ n * Polynomial.eval₂ (algebraMap S k[X]) w M = 0 := by
        rw [hM_root, mul_zero]
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, hn_eq] at hmul
      rw [← hmul]
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcoeff_eq : f (M_B.coeff i) = (M.coeff i : k[X]) := by
        dsimp only [M_B]
        rw [Polynomial.coeff_map]
        change (eBS (eBS.symm (M.coeff i)) : k[X]) = (M.coeff i : k[X])
        rw [AlgEquiv.apply_symm_apply]
      rw [hcoeff_eq]
      have hpow : (f b) ^ n = (f b) ^ i * (f b) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hile]
      calc (M.coeff i : k[X]) * (f a) ^ i * (f b) ^ (n - i)
          = (M.coeff i : k[X]) * (f b * w) ^ i * (f b) ^ (n - i) := by rw [← hbw]
        _ = ((f b) ^ i * (f b) ^ (n - i)) * ((M.coeff i : k[X]) * w ^ i) := by rw [mul_pow]; ring
        _ = (f b) ^ n * ((M.coeff i : k[X]) * w ^ i) := by rw [← hpow]
    -- Pull `hhom_k` back to `B` by injectivity of `f`, then push to `k[X][X]` via `ι`!
    have hhom_B : ∑ i ∈ Finset.range (n + 1), M_B.coeff i * a ^ i * b ^ (n - i) = 0 := by
      apply hf_inj
      rw [map_sum, map_zero]
      simpa [map_mul, map_pow] using hhom_k
    -- Push to `R₂ := k[X][X]` via `ι`, and show `ι b ∣ ι a` in `R₂` via `IsIntegrallyClosed R₂`!
    let A := ι a
    let D := ι b
    have hD_ne : D ≠ 0 := fun h0 => hb (hι_inj (by simpa [D] using h0))
    let x : FractionRing k[X][X] :=
      algebraMap k[X][X] (FractionRing k[X][X]) A / algebraMap k[X][X] (FractionRing k[X][X]) D
    have hD_K₂_ne : algebraMap k[X][X] (FractionRing k[X][X]) D ≠ 0 := by
      simpa using (IsFractionRing.injective k[X][X] (FractionRing k[X][X])).ne hD_ne
    have hx_int : IsIntegral k[X][X] x := by
      refine ⟨M_B.map ι.toRingHom, hMB_monic.map _, ?_⟩
      rw [Polynomial.eval₂_eq_sum_range]
      have hdeg2 : (M_B.map ι.toRingHom).natDegree = n :=
        Polynomial.natDegree_map_eq_of_injective hι_inj M_B
      rw [hdeg2]
      have hmul : (algebraMap k[X][X] (FractionRing k[X][X]) D) ^ n *
          ∑ i ∈ Finset.range (n + 1),
            algebraMap k[X][X] (FractionRing k[X][X]) ((M_B.map ι.toRingHom).coeff i) * x ^ i = 0 := by
        rw [Finset.mul_sum]
        have hsum_eq : ∑ i ∈ Finset.range (n + 1),
            (algebraMap k[X][X] (FractionRing k[X][X]) D) ^ n *
              (algebraMap k[X][X] (FractionRing k[X][X]) ((M_B.map ι.toRingHom).coeff i) * x ^ i) =
            algebraMap k[X][X] (FractionRing k[X][X])
              (ι (∑ i ∈ Finset.range (n + 1), M_B.coeff i * a ^ i * b ^ (n - i))) := by
          rw [map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Polynomial.coeff_map, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul,
            map_pow, map_pow]
          have hpow : (algebraMap k[X][X] (FractionRing k[X][X]) D) ^ n =
              (algebraMap k[X][X] (FractionRing k[X][X]) D) ^ i *
              (algebraMap k[X][X] (FractionRing k[X][X]) D) ^ (n - i) := by
            rw [← pow_add, Nat.add_sub_of_le hile]
          dsimp only [x, A, D]
          rw [div_pow, hpow]
          have hDi_ne : (algebraMap k[X][X] (FractionRing k[X][X]) (ι b)) ^ i ≠ 0 :=
            pow_ne_zero i hD_K₂_ne
          field_simp [hDi_ne]
          dsimp only [D]
          change (algebraMap k[X][X] (FractionRing k[X][X])) (ι b) ^ i *
              (algebraMap k[X][X] (FractionRing k[X][X])) (ι b) ^ (n - i) *
              (algebraMap k[X][X] (FractionRing k[X][X])) (ι (M_B.coeff i)) *
              (algebraMap k[X][X] (FractionRing k[X][X])) (ι a) ^ i = _
          ring
        rw [hsum_eq, hhom_B, map_zero, map_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hD_K₂_ne)
    obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx_int
    have hAQ : A = D * Q := by
      apply IsFractionRing.injective k[X][X] (FractionRing k[X][X])
      rw [map_mul, hQ]
      dsimp only [x]
      exact (mul_div_cancel₀ _ hD_K₂_ne).symm
    -- Pull `ι a = ι b * Q` back to `B[X]` via `φ`, then evaluate at `0`!
    have hBa : a = b * (φ Q).eval 0 := by
      have hBX := congrArg φ hAQ
      simp only [A, D, ι, ψ, map_mul, AlgHom.comp_apply, Polynomial.CAlgHom_apply,
        AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at hBX
      have hev0 := congrArg (Polynomial.eval 0) hBX
      simpa using hev0
    refine ⟨(φ Q).eval 0, ?_⟩
    have hfb_ne : f b ≠ 0 := fun h0 => hb (hf_inj (by simpa using h0))
    apply mul_left_cancel₀ hfb_ne
    rw [hbw, hBa, map_mul]
    rfl
  -- Steps 5-8: `S` is generated over `k` by a minimal positive-degree polynomial `u ∈ S`!
  have hS_div' : ∀ a ∈ S, ∀ b ∈ S, b ≠ 0 → ∀ w : k[X], b * w = a → w ∈ S := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hb0 w hbw
    exact hS_div a b (fun h0 => hb0 (by rw [h0, map_zero])) w hbw
  obtain ⟨u, hu_mem, hu_deg_pos, hS_eq_ku⟩ := subalgebra_eq_adjoin_of_div_closed S
    ⟨f b₀, ⟨b₀, rfl⟩, hπb₀⟩ hS_div'
  let ku : Subalgebra k k[X] := Algebra.adjoin k ({u} : Set k[X])
  have hku_le_S : ku ≤ S := le_of_eq hS_eq_ku.symm
  have hS_le_ku : S ≤ ku := le_of_eq hS_eq_ku
  -- Step 9: `S = ku = Algebra.adjoin k {u}` and `aeval u : k[X] →ₐ[k] k[X]` maps `k[X] ≃ₐ[k] ku = S ≃ₐ[k] B`!
  let ev_u : k[X] →ₐ[k] S := (Polynomial.aeval u).codRestrict S (fun p =>
    hku_le_S (by
      dsimp only [ku]
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p, rfl⟩))
  have hev_u_inj : Function.Injective ev_u := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp_ne
    have h0 : p.comp u = 0 := by
      have hval := congrArg Subtype.val hp
      change Polynomial.aeval u p = 0 at hval
      rw [Polynomial.aeval_def, Polynomial.algebraMap_eq] at hval
      exact hval
    exact comp_ne_zero_of_natDegree_pos hp_ne hu_deg_pos h0
  have hev_u_surj : Function.Surjective ev_u := by
    rintro ⟨w, hw⟩
    have hw_ku : w ∈ Algebra.adjoin k ({u} : Set k[X]) := hS_le_ku hw
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw_ku
    obtain ⟨p, hp⟩ := hw_ku
    exact ⟨p, Subtype.ext hp⟩
  let e_kX_S : k[X] ≃ₐ[k] S := AlgEquiv.ofBijective ev_u ⟨hev_u_inj, hev_u_surj⟩
  let e_B_S : B ≃ₐ[k] S := AlgEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf_inj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact ⟨e_kX_S.trans e_B_S.symm⟩


end Arxiv.«2208.14736»
