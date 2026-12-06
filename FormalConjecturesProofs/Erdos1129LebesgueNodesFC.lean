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

/-!
# Erdős Problem 1129: Optimal Nodes for Lagrange Interpolation

Clean-room formalization of solved variants of Erdős Problem 1129 on minimal Lebesgue constants
for Lagrange polynomial interpolation on `[-1, 1]`.
-/

namespace Erdos1129

def IsNodeSet {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1

noncomputable def lebesgueFunction {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k, |(Lagrange.basis Finset.univ x k).eval t|

noncomputable def lebesgueConstant {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1)

def IsCanonical {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ (-1 : ℝ) ∈ Set.range x ∧ (1 : ℝ) ∈ Set.range x

def IsMinimiser {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ ∀ y : Fin n → ℝ, IsNodeSet y → lebesgueConstant x ≤ lebesgueConstant y

def IsChebyshevNodes {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ ∀ j, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (x j) = 0

/-! ### Shared Infrastructure -/

private lemma lebesgueFunction_eq {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    lebesgueFunction x t = ∑ k, |∏ i ∈ Finset.univ.erase k, (t - x i) / (x k - x i)| := by
  simp only [lebesgueFunction, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_eq_inv_mul]

private lemma continuous_lebesgueFunction {n : ℕ} (x : Fin n → ℝ) :
    Continuous (lebesgueFunction x) := by
  unfold lebesgueFunction
  refine continuous_finsetSum _ fun k _ => ?_
  exact continuous_abs.comp (Lagrange.basis Finset.univ x k).continuous

private lemma bddAbove_lebesgueFunction_image {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    BddAbove (lebesgueFunction x '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_lebesgueFunction x)).bddAbove

private lemma lebesgueFunction_le_lebesgueConstant {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    lebesgueFunction x t ≤ lebesgueConstant x :=
  le_csSup (bddAbove_lebesgueFunction_image x (-1) 1) ⟨t, ht, rfl⟩

private lemma lebesgueConstant_le_iff {n : ℕ} (x : Fin n → ℝ) {M : ℝ} :
    lebesgueConstant x ≤ M ↔ ∀ t ∈ Set.Icc (-1 : ℝ) 1, lebesgueFunction x t ≤ M := by
  have hne : (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1).Nonempty :=
    ⟨lebesgueFunction x 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [lebesgueConstant, csSup_le_iff (bddAbove_lebesgueFunction_image x (-1) 1) hne]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private lemma exists_lebesgueFunction_eq_lebesgueConstant {n : ℕ} (x : Fin n → ℝ) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, lebesgueFunction x t = lebesgueConstant x := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (continuous_lebesgueFunction x).continuousOn
  refine ⟨t, ht, le_antisymm (lebesgueFunction_le_lebesgueConstant x ht) ?_⟩
  exact (lebesgueConstant_le_iff x).mpr fun u hu => hmax hu

private lemma sum_lagrange_basis_eval {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Function.Injective x) (t : ℝ) :
    ∑ k : Fin n, (Lagrange.basis Finset.univ x k).eval t = 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum := Lagrange.sum_basis (v := x) (s := Finset.univ)
    (fun a _ b _ hab => hx hab) hne
  have hev := congrArg (Polynomial.eval t) hsum
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_one] using hev

private lemma lebesgueFunction_at_node {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (j : Fin n) :
    lebesgueFunction x (x j) = 1 := by
  unfold lebesgueFunction
  rw [Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self (fun a _ b _ hab => hx hab) (Finset.mem_univ j), abs_one]
  · intro k _ hkj
    rw [Lagrange.eval_basis_of_ne hkj (Finset.mem_univ j), abs_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma lebesgueFunction_affine {n : ℕ} (x : Fin n → ℝ) {a : ℝ} (ha : a ≠ 0) (b t : ℝ) :
    lebesgueFunction (fun i => a * x i + b) (a * t + b) = lebesgueFunction x t := by
  rw [lebesgueFunction_eq, lebesgueFunction_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : a * t + b - (a * x i + b) = a * (t - x i) := by ring
  have h2 : a * x k + b - (a * x i + b) = a * (x k - x i) := by ring
  rw [h1, h2, mul_div_mul_left _ _ ha]

private lemma lebesgueFunction_perm {n : ℕ} (x : Fin n → ℝ) (e : Fin n ≃ Fin n) (t : ℝ) :
    lebesgueFunction (x ∘ e) t = lebesgueFunction x t := by
  rw [lebesgueFunction_eq, lebesgueFunction_eq]
  refine Fintype.sum_equiv e _ _ fun k => ?_
  congr 1
  refine Finset.prod_bij (fun i _ => e i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
    exact fun h => hi (e.injective h)
  · intro _ _ _ _ h; exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    intro h; exact hj (by rw [← h, e.apply_symm_apply])
  · intro i _; rfl

private lemma isCanonical_endpoints {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : IsCanonical x) :
    x ⟨0, by omega⟩ = -1 ∧ x ⟨n - 1, by omega⟩ = 1 := by
  rcases hx with ⟨⟨hmono, hmem⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩
  constructor
  · have h1 : -1 ≤ x ⟨0, by omega⟩ := (hmem ⟨0, by omega⟩).1
    have h2 : x ⟨0, by omega⟩ ≤ x i := hmono.monotone (Nat.zero_le i.1)
    linarith
  · have h1 : x ⟨n - 1, by omega⟩ ≤ 1 := (hmem ⟨n - 1, by omega⟩).2
    have h2 : x j ≤ x ⟨n - 1, by omega⟩ := hmono.monotone (by show j.1 ≤ n - 1; omega)
    linarith

private lemma exists_canonical_le_lebesgueConstant {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ}
    (hy : IsNodeSet y) :
    ∃ x : Fin n → ℝ, IsCanonical x ∧ lebesgueConstant x ≤ lebesgueConstant y := by
  rcases hy with ⟨hmono, hmem⟩
  set y0 := y ⟨0, by omega⟩
  set y1 := y ⟨n - 1, by omega⟩
  have hy01 : y0 < y1 := hmono (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by
    change 0 < n - 1; omega)
  have hdiff : 0 < y1 - y0 := sub_pos.mpr hy01
  set a := 2 / (y1 - y0)
  set b := -(y1 + y0) / (y1 - y0)
  have ha : 0 < a := by positivity
  set x : Fin n → ℝ := fun i => a * y i + b
  have hx0 : x ⟨0, by omega⟩ = -1 := by
    show 2 / (y1 - y0) * y0 + -(y1 + y0) / (y1 - y0) = -1
    field_simp [hdiff.ne']; ring
  have hx1 : x ⟨n - 1, by omega⟩ = 1 := by
    show 2 / (y1 - y0) * y1 + -(y1 + y0) / (y1 - y0) = 1
    field_simp [hdiff.ne']; ring
  have hxmono : StrictMono x := fun i j hij => by
    dsimp [x]; nlinarith [hmono hij]
  have hxmem : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i => by
    constructor
    · rw [← hx0]; exact hxmono.monotone (Nat.zero_le i.1)
    · rw [← hx1]; exact hxmono.monotone (by show i.1 ≤ n - 1; omega)
  refine ⟨x, ⟨⟨hxmono, hxmem⟩, ⟨⟨0, by omega⟩, hx0⟩, ⟨⟨n - 1, by omega⟩, hx1⟩⟩, ?_⟩
  rw [lebesgueConstant_le_iff]
  intro u hu
  set t := (u - b) / a
  have hut : a * t + b = u := by
    dsimp [t]; field_simp [ha.ne']; ring
  have ht_ge : y0 ≤ t := by
    have h1 : a * y0 + b ≤ a * t + b := by
      have h0 : a * y0 + b = -1 := hx0
      rw [h0, hut]; exact hu.1
    nlinarith
  have ht_le : t ≤ y1 := by
    have h1 : a * t + b ≤ a * y1 + b := by
      have h2 : a * y1 + b = 1 := hx1
      rw [h2, hut]; exact hu.2
    nlinarith
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_trans (hmem ⟨0, by omega⟩).1 ht_ge, le_trans ht_le (hmem ⟨n - 1, by omega⟩).2⟩
  have haff : lebesgueFunction x u = lebesgueFunction y t := by
    rw [← hut]; exact lebesgueFunction_affine y ha.ne' b t
  rw [haff]
  exact lebesgueFunction_le_lebesgueConstant y ht_mem

private lemma isMinimiser_of_canonical {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hxc : IsCanonical x)
    (hmin : ∀ y : Fin n → ℝ, IsCanonical y → lebesgueConstant x ≤ lebesgueConstant y) :
    IsMinimiser x := by
  refine ⟨hxc.1, fun y hy => ?_⟩
  obtain ⟨z, hzc, hzy⟩ := exists_canonical_le_lebesgueConstant hn hy
  exact le_trans (hmin z hzc) hzy

/-! ### Part 1: Optimal Three-Node Set (`erdos_1129.variants.three_nodes`) -/

private lemma fin3_canonical_eq {x : Fin 3 → ℝ} (hx : IsCanonical x) :
    x = ![(-1 : ℝ), x 1, 1] ∧ -1 < x 1 ∧ x 1 < 1 := by
  obtain ⟨hx0, hx2⟩ := isCanonical_endpoints (by omega) hx
  have hmono := hx.1.1
  have hlt1 : -1 < x 1 := by rw [← hx0]; exact hmono (by decide : (0 : Fin 3) < 1)
  have hlt2 : x 1 < 1 := by rw [← hx2]; exact hmono (by decide : (1 : Fin 3) < 2)
  refine ⟨funext fun i => ?_, hlt1, hlt2⟩
  fin_cases i
  · exact hx0
  · rfl
  · exact hx2

private lemma lebesgueFunction_three_explicit (a u : ℝ) (ha1 : -1 < a) (ha2 : a < 1) :
    lebesgueFunction (![(-1 : ℝ), a, 1]) u =
      |(u - a) * (u - 1) / (2 * (1 + a))| +
      |(1 - u ^ 2) / (1 - a ^ 2)| +
      |(u + 1) * (u - a) / (2 * (1 - a))| := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [lebesgueFunction_eq, Fin.sum_univ_three, he0, he1, he2]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h0' : (u - a) / (-1 - a) * ((u - 1) / (-1 - 1)) = (u - a) * (u - 1) / (2 * (1 + a)) := by
    rw [div_mul_div_comm, div_eq_div_iff (by nlinarith) (by linarith)]; ring
  have h1' : (u - -1) / (a - -1) * ((u - 1) / (a - 1)) = (1 - u ^ 2) / (1 - a ^ 2) := by
    rw [div_mul_div_comm, div_eq_div_iff (by nlinarith) (by nlinarith)]; ring
  have h2' : (u - -1) / (1 - -1) * ((u - a) / (1 - a)) = (u + 1) * (u - a) / (2 * (1 - a)) := by
    rw [div_mul_div_comm, div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [h0', h1', h2']

private lemma lebesgueFunction_three_right (a u : ℝ) (ha1 : -1 < a) (ha2 : a < 1)
    (hu1 : a ≤ u) (hu2 : u ≤ 1) :
    lebesgueFunction (![(-1 : ℝ), a, 1]) u = 1 + (u - a) * (1 - u) / (1 + a) := by
  rw [lebesgueFunction_three_explicit a u ha1 ha2]
  have h1a : 0 < 1 + a := by linarith
  have h2a : 0 < 1 - a := by linarith
  have h3a : 0 < 1 - a ^ 2 := by nlinarith
  have h0_le : (u - a) * (u - 1) / (2 * (1 + a)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have h1_ge : 0 ≤ (1 - u ^ 2) / (1 - a ^ 2) :=
    div_nonneg (by nlinarith) h3a.le
  have h2_ge : 0 ≤ (u + 1) * (u - a) / (2 * (1 - a)) :=
    div_nonneg (by nlinarith) (by positivity)
  rw [abs_of_nonpos h0_le, abs_of_nonneg h1_ge, abs_of_nonneg h2_ge]
  field_simp [h1a.ne', h2a.ne', h3a.ne']; ring

private lemma lebesgueFunction_three_left (a u : ℝ) (ha1 : -1 < a) (ha2 : a < 1)
    (hu1 : -1 ≤ u) (hu2 : u ≤ a) :
    lebesgueFunction (![(-1 : ℝ), a, 1]) u = 1 + (1 + u) * (a - u) / (1 - a) := by
  rw [lebesgueFunction_three_explicit a u ha1 ha2]
  have h1a : 0 < 1 + a := by linarith
  have h2a : 0 < 1 - a := by linarith
  have h3a : 0 < 1 - a ^ 2 := by nlinarith
  have h0_ge : 0 ≤ (u - a) * (u - 1) / (2 * (1 + a)) :=
    div_nonneg (by nlinarith) (by positivity)
  have h1_ge : 0 ≤ (1 - u ^ 2) / (1 - a ^ 2) :=
    div_nonneg (by nlinarith) h3a.le
  have h2_le : (u + 1) * (u - a) / (2 * (1 - a)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  rw [abs_of_nonneg h0_ge, abs_of_nonneg h1_ge, abs_of_nonpos h2_le]
  field_simp [h1a.ne', h2a.ne', h3a.ne']; ring

private lemma lebesgueConstant_three_sym :
    lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 := by
  apply le_antisymm
  · rw [lebesgueConstant_le_iff]
    intro u hu
    rcases le_total 0 u with hu0 | hu0
    · rw [lebesgueFunction_three_right 0 u (by norm_num) (by norm_num) hu0 hu.2]
      nlinarith [sq_nonneg (u - 1 / 2)]
    · rw [lebesgueFunction_three_left 0 u (by norm_num) (by norm_num) hu.1 hu0]
      nlinarith [sq_nonneg (u + 1 / 2)]
  · have hval : lebesgueFunction (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) (1 / 2) = 5 / 4 := by
      rw [lebesgueFunction_three_right 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)]
      norm_num
    rw [← hval]
    exact lebesgueFunction_le_lebesgueConstant _ ⟨by norm_num, by norm_num⟩

private lemma lebesgueConstant_three_gt {a : ℝ} (ha1 : -1 < a) (ha2 : a < 1) (ha0 : a ≠ 0) :
    5 / 4 < lebesgueConstant (![(-1 : ℝ), a, 1] : Fin 3 → ℝ) := by
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · set u := (1 + a) / 2
    have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have h1a : 0 < 1 + a := by linarith
    have hval : lebesgueFunction (![(-1 : ℝ), a, 1]) u = 1 + (1 - a) ^ 2 / (4 * (1 + a)) := by
      rw [lebesgueFunction_three_right a u ha1 ha2 (by dsimp [u]; linarith) (by dsimp [u]; linarith)]
      dsimp [u]; field_simp [h1a.ne']; ring
    have hgt : 5 / 4 < 1 + (1 - a) ^ 2 / (4 * (1 + a)) := by
      have hpos_d : 0 < 4 * (1 + a) := by linarith
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num]
      have hdiff : (1 - a) ^ 2 / (4 * (1 + a)) - 1 / 4 = a * (a - 3) / (4 * (1 + a)) := by
        field_simp [h1a.ne']; ring
      have hnum : 0 < a * (a - 3) := by nlinarith
      have : 0 < (1 - a) ^ 2 / (4 * (1 + a)) - 1 / 4 := by
        rw [hdiff]; exact div_pos hnum hpos_d
      linarith
    exact lt_of_lt_of_le (hval ▸ hgt) (lebesgueFunction_le_lebesgueConstant _ hu_mem)
  · set u := (a - 1) / 2
    have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have h2a : 0 < 1 - a := by linarith
    have hval : lebesgueFunction (![(-1 : ℝ), a, 1]) u = 1 + (1 + a) ^ 2 / (4 * (1 - a)) := by
      rw [lebesgueFunction_three_left a u ha1 ha2 (by dsimp [u]; linarith) (by dsimp [u]; linarith)]
      dsimp [u]; field_simp [h2a.ne']; ring
    have hgt : 5 / 4 < 1 + (1 + a) ^ 2 / (4 * (1 - a)) := by
      have hpos_d : 0 < 4 * (1 - a) := by linarith
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num]
      have hdiff : (1 + a) ^ 2 / (4 * (1 - a)) - 1 / 4 = a * (a + 3) / (4 * (1 - a)) := by
        field_simp [h2a.ne']; ring
      have hnum : 0 < a * (a + 3) := by nlinarith
      have : 0 < (1 + a) ^ 2 / (4 * (1 - a)) - 1 / 4 := by
        rw [hdiff]; exact div_pos hnum hpos_d
      linarith
    exact lt_of_lt_of_le (hval ▸ hgt) (lebesgueFunction_le_lebesgueConstant _ hu_mem)

theorem erdos_1129.variants.three_nodes :
    {x : Fin 3 → ℝ | IsCanonical x ∧ IsMinimiser x} = ({![(-1 : ℝ), 0, 1]} : Set (Fin 3 → ℝ)) ∧
      lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 := by
  have hcan0 : IsCanonical (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) := by
    refine ⟨⟨?_, ?_⟩, ⟨0, rfl⟩, ⟨2, rfl⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp
  have hmin0 : IsMinimiser (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) := by
    refine isMinimiser_of_canonical (by omega) hcan0 fun y hy => ?_
    obtain ⟨hy_eq, ha1, ha2⟩ := fin3_canonical_eq hy
    rw [lebesgueConstant_three_sym, hy_eq]
    by_cases ha0 : y 1 = 0
    · rw [ha0, lebesgueConstant_three_sym]
    · exact (lebesgueConstant_three_gt ha1 ha2 ha0).le
  refine ⟨Set.ext fun x => ?_, lebesgueConstant_three_sym⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxc, hxm⟩
    obtain ⟨hx_eq, ha1, ha2⟩ := fin3_canonical_eq hxc
    by_contra hne
    have ha0 : x 1 ≠ 0 := fun h => hne (by rw [hx_eq, h])
    have hgt : 5 / 4 < lebesgueConstant x := by
      rw [hx_eq]; exact lebesgueConstant_three_gt ha1 ha2 ha0
    have hle : lebesgueConstant x ≤ 5 / 4 :=
      lebesgueConstant_three_sym ▸ hxm.2 _ hcan0.1
    linarith
  · rintro rfl
    exact ⟨hcan0, hmin0⟩

/-! ### Part 2: Optimal Four-Node Set (`erdos_1129.variants.four_nodes`) -/

private lemma four_root_bounds {t : ℝ} (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0) :
    t ^ 2 < 1 / 5 ∧ t < 1 := by
  have ht2 : t ^ 2 < 1 / 5 := by
    by_contra h
    push Not at h
    have h4 : (1 / 5 : ℝ) ^ 2 ≤ t ^ 4 := by nlinarith
    have h6 : (1 / 5 : ℝ) ^ 3 ≤ t ^ 6 := by nlinarith
    nlinarith
  have ht1 : t < 1 := by nlinarith
  exact ⟨ht2, ht1⟩

private lemma fin4_canonical_eq {x : Fin 4 → ℝ} (hx : IsCanonical x) :
    x = ![(-1 : ℝ), x 1, x 2, 1] ∧ -1 < x 1 ∧ x 1 < x 2 ∧ x 2 < 1 := by
  obtain ⟨hx0, hx3⟩ := isCanonical_endpoints (by omega) hx
  have hmono := hx.1.1
  have h1 : -1 < x 1 := by rw [← hx0]; exact hmono (by decide : (0 : Fin 4) < 1)
  have h2 : x 1 < x 2 := hmono (by decide : (1 : Fin 4) < 2)
  have h3 : x 2 < 1 := by rw [← hx3]; exact hmono (by decide : (2 : Fin 4) < 3)
  refine ⟨funext fun i => ?_, h1, h2, h3⟩
  fin_cases i
  · exact hx0
  · rfl
  · rfl
  · exact hx3

private lemma lebesgueFunction_four_explicit (a b u : ℝ) (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    lebesgueFunction (![(-1 : ℝ), a, b, 1]) u =
      |(u - a) * (u - b) * (1 - u) / (2 * (1 + a) * (1 + b))| +
      |(1 - u ^ 2) * (b - u) / ((1 - a ^ 2) * (b - a))| +
      |(1 - u ^ 2) * (u - a) / ((1 - b ^ 2) * (b - a))| +
      |(u + 1) * (u - a) * (u - b) / (2 * (1 - a) * (1 - b))| := by
  have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [lebesgueFunction_eq, Fin.sum_univ_four, he0, he1, he2, he3]
  have hp0 : ∀ f : Fin 4 → ℝ, ∏ i ∈ ({1, 2, 3} : Finset (Fin 4)), f i = f 1 * (f 2 * f 3) := by
    intro f
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  have hp1 : ∀ f : Fin 4 → ℝ, ∏ i ∈ ({0, 2, 3} : Finset (Fin 4)), f i = f 0 * (f 2 * f 3) := by
    intro f
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  have hp2 : ∀ f : Fin 4 → ℝ, ∏ i ∈ ({0, 1, 3} : Finset (Fin 4)), f i = f 0 * (f 1 * f 3) := by
    intro f
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  have hp3 : ∀ f : Fin 4 → ℝ, ∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), f i = f 0 * (f 1 * f 2) := by
    intro f
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  rw [hp0, hp1, hp2, hp3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have h2a : 0 < 1 - a := by linarith
  have h2b : 0 < 1 - b := by linarith
  have hba : 0 < b - a := by linarith
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  have eq0 : (u - a) / (-1 - a) * ((u - b) / (-1 - b) * ((u - 1) / (-1 - 1))) =
      (u - a) * (u - b) * (1 - u) / (2 * (1 + a) * (1 + b)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff]
    · ring
    · exact mul_ne_zero (by linarith) (mul_ne_zero (by linarith) (by norm_num))
    · positivity
  have eq1 : (u - -1) / (a - -1) * ((u - b) / (a - b) * ((u - 1) / (a - 1))) =
      (1 - u ^ 2) * (b - u) / ((1 - a ^ 2) * (b - a)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff]
    · ring
    · exact mul_ne_zero (by linarith) (mul_ne_zero (by linarith) (by linarith))
    · positivity
  have eq2 : (u - -1) / (b - -1) * ((u - a) / (b - a) * ((u - 1) / (b - 1))) =
      (1 - u ^ 2) * (u - a) / ((1 - b ^ 2) * (b - a)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff]
    · ring
    · exact mul_ne_zero (by linarith) (mul_ne_zero (by linarith) (by linarith))
    · positivity
  have eq3 : (u - -1) / (1 - -1) * ((u - a) / (1 - a) * ((u - b) / (1 - b))) =
      (u + 1) * (u - a) * (u - b) / (2 * (1 - a) * (1 - b)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff]
    · ring
    · exact mul_ne_zero (by norm_num) (mul_ne_zero (by linarith) (by linarith))
    · positivity
  rw [eq0, eq1, eq2, eq3]

private lemma lebesgueFunction_four_right (a b u : ℝ) (ha : -1 < a) (hab : a < b) (hb : b < 1)
    (hu1 : b ≤ u) (hu2 : u ≤ 1) :
    lebesgueFunction (![(-1 : ℝ), a, b, 1]) u =
      1 + 2 * (1 - u ^ 2) * (u - b) / ((1 - a ^ 2) * (b - a)) := by
  rw [lebesgueFunction_four_explicit a b u ha hab hb]
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have h2a : 0 < 1 - a := by linarith
  have h2b : 0 < 1 - b := by linarith
  have hba : 0 < b - a := by linarith
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  have h0_ge : 0 ≤ (u - a) * (u - b) * (1 - u) / (2 * (1 + a) * (1 + b)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
  have h1_le : (1 - u ^ 2) * (b - u) / ((1 - a ^ 2) * (b - a)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith))
      (by positivity)
  have h2_ge : 0 ≤ (1 - u ^ 2) * (u - a) / ((1 - b ^ 2) * (b - a)) :=
    div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by positivity)
  have h3_ge : 0 ≤ (u + 1) * (u - a) * (u - b) / (2 * (1 - a) * (1 - b)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
  rw [abs_of_nonneg h0_ge, abs_of_nonpos h1_le, abs_of_nonneg h2_ge, abs_of_nonneg h3_ge]
  field_simp [h1a.ne', h1b.ne', h2a.ne', h2b.ne', hba.ne', h1a2.ne', h1b2.ne']; ring

private lemma lebesgueFunction_four_mid (a b u : ℝ) (ha : -1 < a) (hab : a < b) (hb : b < 1)
    (hu1 : a ≤ u) (hu2 : u ≤ b) :
    lebesgueFunction (![(-1 : ℝ), a, b, 1]) u =
      1 + (u - a) * (b - u) * ((1 - u) / ((1 + a) * (1 + b)) + (1 + u) / ((1 - a) * (1 - b))) := by
  rw [lebesgueFunction_four_explicit a b u ha hab hb]
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have h2a : 0 < 1 - a := by linarith
  have h2b : 0 < 1 - b := by linarith
  have hba : 0 < b - a := by linarith
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  have h0_le : (u - a) * (u - b) * (1 - u) / (2 * (1 + a) * (1 + b)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (by linarith)) (by positivity)
  have h1_ge : 0 ≤ (1 - u ^ 2) * (b - u) / ((1 - a ^ 2) * (b - a)) :=
    div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by positivity)
  have h2_ge : 0 ≤ (1 - u ^ 2) * (u - a) / ((1 - b ^ 2) * (b - a)) :=
    div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by positivity)
  have h3_le : (u + 1) * (u - a) * (u - b) / (2 * (1 - a) * (1 - b)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by positivity)
  rw [abs_of_nonpos h0_le, abs_of_nonneg h1_ge, abs_of_nonneg h2_ge, abs_of_nonpos h3_le]
  field_simp [h1a.ne', h1b.ne', h2a.ne', h2b.ne', hba.ne', h1a2.ne', h1b2.ne']; ring

private lemma lebesgueFunction_four_reflect_clean (a b u : ℝ) :
    lebesgueFunction (![(-1 : ℝ), a, b, 1]) (-u) =
      lebesgueFunction (![(-1 : ℝ), -b, -a, 1]) u := by
  have haff := lebesgueFunction_affine (![(-1 : ℝ), a, b, 1]) (by norm_num : (-1 : ℝ) ≠ 0) 0 (-u)
  have h1 : (fun i => (-1 : ℝ) * (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) i + 0) =
      (![(-1 : ℝ), -b, -a, 1] : Fin 4 → ℝ) ∘ Fin.revPerm := by
    funext i; fin_cases i <;> simp [Fin.revPerm, Fin.rev]
  have h2 : (-1 : ℝ) * (-u) + 0 = u := by ring
  rw [h1, h2, lebesgueFunction_perm] at haff
  exact haff.symm

private lemma lebesgueConstant_four_reflect (a b : ℝ) :
    lebesgueConstant (![(-1 : ℝ), a, b, 1]) = lebesgueConstant (![(-1 : ℝ), -b, -a, 1]) := by
  apply le_antisymm <;> rw [lebesgueConstant_le_iff] <;> intro u hu
  · have h := lebesgueFunction_four_reflect_clean a b (-u)
    rw [neg_neg] at h; rw [h]
    exact lebesgueFunction_le_lebesgueConstant _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · rw [← lebesgueFunction_four_reflect_clean a b u]
    exact lebesgueFunction_le_lebesgueConstant _ ⟨by linarith [hu.2], by linarith [hu.1]⟩

private lemma four_cubic_nonneg {t : ℝ} (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0)
    (u : ℝ) (hu : 0 ≤ u) :
    (1 - u ^ 2) * (u - t) ≤ 2 * t ^ 3 := by
  set r := Real.sqrt (t ^ 2 + 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : r ^ 2 = t ^ 2 + 3 := Real.sq_sqrt (by nlinarith)
  set ustar := (t + r) / 3
  have hustar_eq : 3 * ustar ^ 2 = 2 * t * ustar + 1 := by
    dsimp [ustar]; nlinarith [hr2]
  have hr3_eq : r ^ 3 = 26 * t ^ 3 + 9 * t := by
    have hsq : (r ^ 3) ^ 2 = (26 * t ^ 3 + 9 * t) ^ 2 := by
      have : (r ^ 3) ^ 2 = (r ^ 2) ^ 3 := by ring
      rw [this, hr2]
      linarith [show (t ^ 2 + 3) ^ 3 - (26 * t ^ 3 + 9 * t) ^ 2 =
        -27 * (25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1) by ring]
    have hpos1 : 0 ≤ r ^ 3 := by positivity
    have hpos2 : 0 ≤ 26 * t ^ 3 + 9 * t := by positivity
    nlinarith
  have hconst : ustar ^ 2 * (2 * ustar - t) = t + 2 * t ^ 3 := by
    have h27 : 27 * (ustar ^ 2 * (2 * ustar - t)) = 2 * r ^ 3 + 2 * t ^ 3 + 9 * t := by
      dsimp [ustar]
      have h1 : 27 * (((t + r) / 3) ^ 2 * (2 * ((t + r) / 3) - t)) =
          2 * r ^ 3 + 3 * t * r ^ 2 - t ^ 3 := by ring
      rw [h1, hr2]; ring
    linarith [h27, hr3_eq]
  have hfac : u ^ 3 - t * u ^ 2 - u + (t + 2 * t ^ 3) =
      (u - ustar) ^ 2 * (u + (2 * ustar - t)) := by
    have h1 : (u - ustar) ^ 2 * (u + (2 * ustar - t)) =
        u ^ 3 - t * u ^ 2 + (2 * t * ustar - 3 * ustar ^ 2) * u + ustar ^ 2 * (2 * ustar - t) := by
      ring
    have hcoef : 2 * t * ustar - 3 * ustar ^ 2 = -1 := by linarith [hustar_eq]
    rw [h1, hconst, hcoef]; ring
  have h2u : 0 < 2 * ustar - t := by
    have ht1 : t < 1 := (four_root_bounds ht hroot).2
    have hr1 : 1 < r := by
      have : 1 < r ^ 2 := by nlinarith
      nlinarith
    dsimp [ustar]; linarith
  have hge : 0 ≤ u ^ 3 - t * u ^ 2 - u + (t + 2 * t ^ 3) := by
    rw [hfac]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  linarith

private lemma four_ustar_eval {t : ℝ} (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0) :
    let ustar := (t + Real.sqrt (t ^ 2 + 3)) / 3
    t < ustar ∧ ustar < 1 ∧ (1 - ustar ^ 2) * (ustar - t) = 2 * t ^ 3 := by
  have ⟨_, ht1⟩ := four_root_bounds ht hroot
  set r := Real.sqrt (t ^ 2 + 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : r ^ 2 = t ^ 2 + 3 := Real.sq_sqrt (by nlinarith)
  set ustar := (t + r) / 3
  have hr_gt : 2 * t < r := by nlinarith
  have hr_lt : r < 2 := by nlinarith
  have hlt1 : t < ustar := by dsimp [ustar]; linarith
  have hlt2 : ustar < 1 := by dsimp [ustar]; linarith
  have hr3_eq : r ^ 3 = 26 * t ^ 3 + 9 * t := by
    have hsq : (r ^ 3) ^ 2 = (26 * t ^ 3 + 9 * t) ^ 2 := by
      have : (r ^ 3) ^ 2 = (r ^ 2) ^ 3 := by ring
      rw [this, hr2]
      linarith [show (t ^ 2 + 3) ^ 3 - (26 * t ^ 3 + 9 * t) ^ 2 =
        -27 * (25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1) by ring]
    have hpos1 : 0 ≤ r ^ 3 := by positivity
    have hpos2 : 0 ≤ 26 * t ^ 3 + 9 * t := by positivity
    nlinarith
  have heq : (1 - ustar ^ 2) * (ustar - t) = 2 * t ^ 3 := by
    have h27' : 27 * ((1 - ustar ^ 2) * (ustar - t)) = 54 * t ^ 3 := by
      dsimp [ustar]
      have h1 : 27 * ((1 - ((t + r) / 3) ^ 2) * ((t + r) / 3 - t)) =
          -r ^ 3 + 9 * r + 3 * t ^ 2 * r - 18 * t + 2 * t ^ 3 := by ring
      have h2 : 9 * r + 3 * t ^ 2 * r = 3 * r ^ 3 := by nlinarith [hr2]
      linarith [h1, h2, hr3_eq]
    linarith
  exact ⟨hlt1, hlt2, heq⟩

private lemma lebesgueConstant_four_sym {t : ℝ} (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0) :
    lebesgueConstant (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) = (1 + t ^ 2) / (1 - t ^ 2) := by
  have ⟨_, ht1⟩ := four_root_bounds ht hroot
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hsum : 1 + 2 * t ^ 2 / (1 - t ^ 2) = (1 + t ^ 2) / (1 - t ^ 2) := by
    field_simp [h1t2.ne']; ring
  apply le_antisymm
  · rw [lebesgueConstant_le_iff]
    intro u hu
    by_cases h1 : t ≤ u
    · rw [lebesgueFunction_four_right (-t) t u (by linarith) (by linarith) ht1 h1 hu.2]
      have hcub := four_cubic_nonneg ht hroot u (by linarith)
      have hden : (1 - (-t) ^ 2) * (t - -t) = 2 * t * (1 - t ^ 2) := by ring
      rw [hden]
      have hle : 2 * (1 - u ^ 2) * (u - t) / (2 * t * (1 - t ^ 2)) ≤ 2 * t ^ 2 / (1 - t ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) h1t2]
        nlinarith [hcub]
      linarith
    · push Not at h1
      by_cases h2 : -t ≤ u
      · rw [lebesgueFunction_four_mid (-t) t u (by linarith) (by linarith) ht1 h2 h1.le]
        have hsimpl : (1 - u) / ((1 + -t) * (1 + t)) + (1 + u) / ((1 - -t) * (1 - t)) =
            2 / (1 - t ^ 2) := by
          have ha1 : (1 + -t) * (1 + t) = 1 - t ^ 2 := by ring
          have ha2 : (1 - -t) * (1 - t) = 1 - t ^ 2 := by ring
          rw [ha1, ha2, ← add_div]; ring
        rw [hsimpl]
        have hle : (u - -t) * (t - u) * (2 / (1 - t ^ 2)) ≤ 2 * t ^ 2 / (1 - t ^ 2) := by
          have : (u - -t) * (t - u) = t ^ 2 - u ^ 2 := by ring
          rw [this]
          have : t ^ 2 - u ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg u]
          have hpos : 0 < 2 / (1 - t ^ 2) := by positivity
          calc (t ^ 2 - u ^ 2) * (2 / (1 - t ^ 2)) ≤ t ^ 2 * (2 / (1 - t ^ 2)) :=
                mul_le_mul_of_nonneg_right this hpos.le
            _ = 2 * t ^ 2 / (1 - t ^ 2) := by ring
        linarith
      · push Not at h2
        have href := lebesgueFunction_four_reflect_clean (-t) t (-u)
        rw [neg_neg, neg_neg] at href
        rw [href, lebesgueFunction_four_right (-t) t (-u) (by linarith) (by linarith) ht1
          (by linarith) (by linarith [hu.1])]
        have hcub := four_cubic_nonneg ht hroot (-u) (by linarith)
        have hden : (1 - (-t) ^ 2) * (t - -t) = 2 * t * (1 - t ^ 2) := by ring
        rw [hden]
        have hle : 2 * (1 - (-u) ^ 2) * (-u - t) / (2 * t * (1 - t ^ 2)) ≤
            2 * t ^ 2 / (1 - t ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) h1t2]
          nlinarith [hcub]
        linarith
  · have hval : lebesgueFunction (![(-1 : ℝ), -t, t, 1]) 0 = (1 + t ^ 2) / (1 - t ^ 2) := by
      rw [lebesgueFunction_four_mid (-t) t 0 (by linarith) (by linarith) ht1 (by linarith) ht.le]
      have ha1 : (1 + -t) * (1 + t) = 1 - t ^ 2 := by ring
      have ha2 : (1 - -t) * (1 - t) = 1 - t ^ 2 := by ring
      rw [ha1, ha2, ← add_div]
      field_simp [h1t2.ne']; ring
    rw [← hval]
    exact lebesgueFunction_le_lebesgueConstant _ ⟨by norm_num, by norm_num⟩

private lemma lebesgueFunction_four_midpoint_ge (a b : ℝ) (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    let m := (a + b) / 2
    let d := (b - a) / 2
    lebesgueFunction (![(-1 : ℝ), a, b, 1]) m ≥ (1 + d ^ 2) / (1 - d ^ 2) := by
  intro m d
  have hm_mem : a ≤ m ∧ m ≤ b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  rw [lebesgueFunction_four_mid a b m ha hab hb hm_mem.1 hm_mem.2]
  have ha_eq : a = m - d := by dsimp [m, d]; ring
  have hb_eq : b = m + d := by dsimp [m, d]; ring
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hd_lt : d < 1 := by dsimp [d]; linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have hD1 : 0 < (1 + a) * (1 + b) := mul_pos (by linarith) (by linarith)
  have hD2 : 0 < (1 - a) * (1 - b) := mul_pos (by linarith) (by linarith)
  have hsum_frac :
      (1 - m) / ((1 + a) * (1 + b)) + (1 + m) / ((1 - a) * (1 - b)) =
        ((1 - m) * ((1 - a) * (1 - b)) + (1 + m) * ((1 + a) * (1 + b))) /
          (((1 + a) * (1 + b)) * ((1 - a) * (1 - b))) := by
    rw [div_add_div _ _ hD1.ne' hD2.ne']; ring
  rw [hsum_frac]
  have hident :
      1 + (m - a) * (b - m) *
          (((1 - m) * ((1 - a) * (1 - b)) + (1 + m) * ((1 + a) * (1 + b))) /
            (((1 + a) * (1 + b)) * ((1 - a) * (1 - b)))) -
        (1 + d ^ 2) / (1 - d ^ 2) =
      2 * d ^ 2 * m ^ 2 * (5 - m ^ 2 - d ^ 2) /
        (((1 + a) * (1 + b)) * ((1 - a) * (1 - b)) * (1 - d ^ 2)) := by
    have hD12 : ((1 + a) * (1 + b)) * ((1 - a) * (1 - b)) ≠ 0 := mul_ne_zero hD1.ne' hD2.ne'
    have hden : ((1 + a) * (1 + b)) * ((1 - a) * (1 - b)) * (1 - d ^ 2) ≠ 0 :=
      mul_ne_zero hD12 h1d2.ne'
    rw [eq_div_iff hden]
    have hmul :
        (1 + (m - a) * (b - m) *
          (((1 - m) * ((1 - a) * (1 - b)) + (1 + m) * ((1 + a) * (1 + b))) /
            (((1 + a) * (1 + b)) * ((1 - a) * (1 - b)))) -
          (1 + d ^ 2) / (1 - d ^ 2)) *
          (((1 + a) * (1 + b)) * ((1 - a) * (1 - b)) * (1 - d ^ 2)) =
        (((1 + a) * (1 + b)) * ((1 - a) * (1 - b)) * (1 - d ^ 2)) +
          (m - a) * (b - m) * ((1 - m) * ((1 - a) * (1 - b)) + (1 + m) * ((1 + a) * (1 + b))) *
            (1 - d ^ 2) -
          (1 + d ^ 2) * (((1 + a) * (1 + b)) * ((1 - a) * (1 - b))) := by
      have hc1 : (((1 - m) * ((1 - a) * (1 - b)) + (1 + m) * ((1 + a) * (1 + b))) /
            (((1 + a) * (1 + b)) * ((1 - a) * (1 - b)))) *
            (((1 + a) * (1 + b)) * ((1 - a) * (1 - b))) =
          (1 - m) * ((1 - a) * (1 - b)) + (1 + m) * ((1 + a) * (1 + b)) :=
        div_mul_cancel₀ _ hD12
      have hc2 : (1 + d ^ 2) / (1 - d ^ 2) * (1 - d ^ 2) = 1 + d ^ 2 :=
        div_mul_cancel₀ _ h1d2.ne'
      linear_combination
        (m - a) * (b - m) * (1 - d ^ 2) * hc1 - ((1 + a) * (1 + b)) * ((1 - a) * (1 - b)) * hc2
    rw [hmul, ha_eq, hb_eq]; ring
  have h5 : 0 ≤ 5 - m ^ 2 - d ^ 2 := by
    have hm1 : -1 < m := by dsimp [m]; linarith
    have hm2 : m < 1 := by dsimp [m]; linarith
    nlinarith
  have hnonneg : 0 ≤ 2 * d ^ 2 * m ^ 2 * (5 - m ^ 2 - d ^ 2) /
      (((1 + a) * (1 + b)) * ((1 - a) * (1 - b)) * (1 - d ^ 2)) :=
    div_nonneg (by positivity) (by positivity)
  linarith

private lemma lebesgueConstant_four_gt_of_neg_mid {t a b : ℝ} (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0)
    (ha : -1 < a) (hab : a < b) (hb : b < 1)
    (hd : (b - a) / 2 ≤ t) (hm : (a + b) / 2 ≤ 0) (hne : a ≠ -t ∨ b ≠ t) :
    (1 + t ^ 2) / (1 - t ^ 2) < lebesgueConstant (![(-1 : ℝ), a, b, 1]) := by
  have ⟨ht2, ht1⟩ := four_root_bounds ht hroot
  set m := (a + b) / 2
  set d := (b - a) / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hb_le : b ≤ t := by dsimp [m, d] at hm hd; linarith
  have ha_eq : a = m - d := by dsimp [m, d]; ring
  have ⟨hustar_gt, hustar_lt, hustar_val⟩ := four_ustar_eval ht hroot
  set ustar := (t + Real.sqrt (t ^ 2 + 3)) / 3
  have hu_mem : ustar ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hustar_lt.le⟩
  have hval := lebesgueFunction_four_right a b ustar ha hab hb (le_trans hb_le hustar_gt.le)
    hustar_lt.le
  have hnum_ge : 2 * t ^ 3 ≤ (1 - ustar ^ 2) * (ustar - b) := by
    rw [← hustar_val]
    have h1u : 0 < 1 - ustar ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left (by linarith) h1u.le
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have hden_pos : 0 < d * (1 - a ^ 2) := mul_pos hd_pos h1a2_pos
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hden_lt : d * (1 - a ^ 2) < t * (1 - t ^ 2) := by
    have ha2_ge : d ^ 2 ≤ a ^ 2 := by
      rw [ha_eq]
      have : -2 * m * d ≥ 0 := by nlinarith
      nlinarith [sq_nonneg m]
    have h1a2_le : 1 - a ^ 2 ≤ 1 - d ^ 2 := by linarith
    by_cases hdt : d < t
    · have hfac : t * (1 - t ^ 2) - d * (1 - d ^ 2) = (t - d) * (1 - t ^ 2 - t * d - d ^ 2) := by
        ring
      have hpos : 0 < 1 - t ^ 2 - t * d - d ^ 2 := by nlinarith
      have hstrict : d * (1 - d ^ 2) < t * (1 - t ^ 2) := by
        have := mul_pos (sub_pos.mpr hdt) hpos
        linarith
      have hda : d * (1 - a ^ 2) ≤ d * (1 - d ^ 2) := mul_le_mul_of_nonneg_left h1a2_le hd_pos.le
      linarith
    · have hdeq : d = t := le_antisymm hd (not_lt.mp hdt)
      have hm_lt : m < 0 := by
        by_contra hm0
        have hmeq : m = 0 := le_antisymm hm (not_lt.mp hm0)
        rcases hne with h1 | h2
        · exact h1 (by dsimp [m, d] at hmeq hdeq; linarith)
        · exact h2 (by dsimp [m, d] at hmeq hdeq; linarith)
      have ha2_gt : d ^ 2 < a ^ 2 := by
        rw [ha_eq]
        have h1 : 0 < -2 * m * d := by nlinarith
        nlinarith [sq_nonneg m]
      rw [hdeq] at ha2_gt ⊢
      exact mul_lt_mul_of_pos_left (by linarith) ht
  have hgt : (1 + t ^ 2) / (1 - t ^ 2) <
      1 + 2 * (1 - ustar ^ 2) * (ustar - b) / ((1 - a ^ 2) * (b - a)) := by
    have hba : (1 - a ^ 2) * (b - a) = 2 * (d * (1 - a ^ 2)) := by dsimp [d]; ring
    rw [hba]
    have hsum : (1 + t ^ 2) / (1 - t ^ 2) = 1 + 2 * t ^ 3 / (t * (1 - t ^ 2)) := by
      field_simp [ht.ne', h1t2.ne']; ring
    rw [hsum]
    have hfrac : 2 * t ^ 3 / (t * (1 - t ^ 2)) <
        2 * (1 - ustar ^ 2) * (ustar - b) / (2 * (d * (1 - a ^ 2))) := by
      have hsimp : 2 * (1 - ustar ^ 2) * (ustar - b) / (2 * (d * (1 - a ^ 2))) =
          (1 - ustar ^ 2) * (ustar - b) / (d * (1 - a ^ 2)) := by
        rw [mul_assoc, mul_div_mul_left _ _ (by norm_num)]
      rw [hsimp, div_lt_div_iff₀ (mul_pos ht h1t2) hden_pos]
      calc 2 * t ^ 3 * (d * (1 - a ^ 2))
          < 2 * t ^ 3 * (t * (1 - t ^ 2)) := mul_lt_mul_of_pos_left hden_lt (by positivity)
        _ ≤ (1 - ustar ^ 2) * (ustar - b) * (t * (1 - t ^ 2)) :=
            mul_le_mul_of_nonneg_right hnum_ge (mul_pos ht h1t2).le
    linarith
  exact lt_of_lt_of_le (hval ▸ hgt) (lebesgueFunction_le_lebesgueConstant _ hu_mem)

private lemma lebesgueConstant_four_gt {t a b : ℝ} (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0)
    (ha : -1 < a) (hab : a < b) (hb : b < 1) (hne : a ≠ -t ∨ b ≠ t) :
    (1 + t ^ 2) / (1 - t ^ 2) < lebesgueConstant (![(-1 : ℝ), a, b, 1]) := by
  have ⟨_, ht1⟩ := four_root_bounds ht hroot
  set m := (a + b) / 2
  set d := (b - a) / 2
  by_cases hd : t < d
  · have hm_mem : m ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hmid := lebesgueFunction_four_midpoint_ge a b ha hab hb
    have hd1 : d < 1 := by dsimp [d]; linarith
    have hlt : (1 + t ^ 2) / (1 - t ^ 2) < (1 + d ^ 2) / (1 - d ^ 2) := by
      rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt hmid) (lebesgueFunction_le_lebesgueConstant _ hm_mem)
  · push Not at hd
    by_cases hm : m ≤ 0
    · exact lebesgueConstant_four_gt_of_neg_mid ht hroot ha hab hb hd hm hne
    · push Not at hm
      rw [lebesgueConstant_four_reflect a b]
      have hne' : -b ≠ -t ∨ -a ≠ t := by
        rcases hne with h1 | h2
        · right; intro h; apply h1; linarith
        · left; intro h; apply h2; linarith
      exact lebesgueConstant_four_gt_of_neg_mid ht hroot (by linarith) (by linarith)
        (by linarith) (by dsimp [d] at hd; linarith) (by dsimp [m] at hm; linarith) hne'

theorem erdos_1129.variants.four_nodes (t : ℝ) (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0) :
    {x : Fin 4 → ℝ | IsCanonical x ∧ IsMinimiser x} =
        ({![(-1 : ℝ), -t, t, 1]} : Set (Fin 4 → ℝ)) ∧
      lebesgueConstant (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) = (1 + t ^ 2) / (1 - t ^ 2) := by
  have ⟨_, ht1⟩ := four_root_bounds ht hroot
  have hcan0 : IsCanonical (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) := by
    refine ⟨⟨?_, ?_⟩, ⟨0, rfl⟩, ⟨3, rfl⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · intro i
      fin_cases i <;> simp <;> constructor <;> linarith
  have hmin0 : IsMinimiser (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) := by
    refine isMinimiser_of_canonical (by omega) hcan0 fun y hy => ?_
    obtain ⟨hy_eq, ha, hab, hb⟩ := fin4_canonical_eq hy
    rw [lebesgueConstant_four_sym ht hroot, hy_eq]
    by_cases heq : y 1 = -t ∧ y 2 = t
    · rw [heq.1, heq.2, lebesgueConstant_four_sym ht hroot]
    · have hne : y 1 ≠ -t ∨ y 2 ≠ t := by tauto
      exact (lebesgueConstant_four_gt ht hroot ha hab hb hne).le
  refine ⟨Set.ext fun x => ?_, lebesgueConstant_four_sym ht hroot⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxc, hxm⟩
    obtain ⟨hx_eq, ha, hab, hb⟩ := fin4_canonical_eq hxc
    by_contra hne
    have hne' : x 1 ≠ -t ∨ x 2 ≠ t := by
      by_contra h
      push Not at h
      exact hne (by rw [hx_eq, h.1, h.2])
    have hgt : (1 + t ^ 2) / (1 - t ^ 2) < lebesgueConstant x := by
      rw [hx_eq]; exact lebesgueConstant_four_gt ht hroot ha hab hb hne'
    have hle : lebesgueConstant x ≤ (1 + t ^ 2) / (1 - t ^ 2) :=
      lebesgueConstant_four_sym ht hroot ▸ hxm.2 _ hcan0.1
    linarith
  · rintro rfl
    exact ⟨hcan0, hmin0⟩

/-! ### Part 3: Chebyshev Upper Bound (`erdos_1129.variants.chebyshev_upper_bound`) -/

private noncomputable def chebAngle (n : ℕ) (k : Fin n) : ℝ :=
  (2 * (k : ℝ) + 1) * Real.pi / (2 * n)

private noncomputable def chebNode (n : ℕ) (k : Fin n) : ℝ :=
  Real.cos (chebAngle n k)

private lemma chebAngle_pos {n : ℕ} (hn : 1 ≤ n) (k : Fin n) : 0 < chebAngle n k := by
  unfold chebAngle
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k.1
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma chebAngle_lt_pi {n : ℕ} (hn : 1 ≤ n) (k : Fin n) : chebAngle n k < Real.pi := by
  unfold chebAngle
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_lt : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

private lemma chebAngle_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (chebAngle n) := by
  intro i j hij
  unfold chebAngle
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith [Real.pi_pos]

private lemma chebNode_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (chebNode n) := by
  intro i j hij
  have hi_mem : chebAngle n i ∈ Set.Icc 0 Real.pi :=
    ⟨(chebAngle_pos hn i).le, (chebAngle_lt_pi hn i).le⟩
  have hj_mem : chebAngle n j ∈ Set.Icc 0 Real.pi :=
    ⟨(chebAngle_pos hn j).le, (chebAngle_lt_pi hn j).le⟩
  have hang : chebAngle n i = chebAngle n j :=
    Real.injOn_cos hi_mem hj_mem hij
  exact (chebAngle_strictMono hn).injective hang

private lemma chebNode_isRoot {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (chebNode n k) = 0 := by
  unfold chebNode
  rw [Polynomial.Chebyshev.T_real_cos]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((n : ℤ) : ℝ) * chebAngle n k = (k : ℝ) * Real.pi + Real.pi / 2 := by
    unfold chebAngle
    push_cast
    field_simp [hn']
  rw [hmul, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_sub, mul_one]
  simp [Real.sin_nat_mul_pi]

private lemma chebNode_neg_rev {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    -chebNode n k = chebNode n k.rev := by
  unfold chebNode
  rw [← Real.cos_pi_sub]
  congr 1
  unfold chebAngle
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrev : ((k.rev : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
    have hk : k.rev.1 + k.1 + 1 = n := by
      simp only [Fin.val_rev]; omega
    have hk' : ((k.rev.1 : ℝ) + (k.1 : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hk
    linarith
  rw [hrev]
  field_simp [hn']
  ring

private lemma lebesgueFunction_chebNode_neg {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    lebesgueFunction (chebNode n) (-t) = lebesgueFunction (chebNode n) t := by
  have haff := lebesgueFunction_affine (chebNode n) (by norm_num : (-1 : ℝ) ≠ 0) 0 t
  have h1 : (fun i => (-1 : ℝ) * chebNode n i + 0) = chebNode n ∘ Fin.revPerm := by
    funext k
    simp only [Function.comp_apply, Fin.revPerm_apply, neg_mul, one_mul, add_zero]
    exact chebNode_neg_rev hn k
  have h2 : (-1 : ℝ) * t + 0 = -t := by ring
  rw [h1, h2, lebesgueFunction_perm] at haff
  exact haff

private lemma lebesgueConstant_eq_chebNode {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : IsChebyshevNodes x) :
    lebesgueConstant x = lebesgueConstant (chebNode n) := by
  set p := Polynomial.Chebyshev.T ℝ (n : ℤ)
  have hp_ne : p ≠ 0 := Polynomial.Chebyshev.T_ne_zero (R := ℝ) (n : ℤ)
  have hp_deg : p.natDegree = n := by
    simp [p]
  have hcard_roots : p.roots.toFinset.card ≤ n := by
    calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ = n := hp_deg
  have hsub_c : Finset.image (chebNode n) Finset.univ ⊆ p.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact chebNode_isRoot hn k
  have hcard_c : (Finset.image (chebNode n) Finset.univ).card = n := by
    rw [Finset.card_image_of_injective _ (chebNode_injective hn), Finset.card_fin]
  have heq_c : Finset.image (chebNode n) Finset.univ = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub_c (by omega)
  have hsub_x : Finset.image x Finset.univ ⊆ p.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact hx.2 k
  have hcard_x : (Finset.image x Finset.univ).card = n := by
    rw [Finset.card_image_of_injective _ hx.1.1.injective, Finset.card_fin]
  have heq_x : Finset.image x Finset.univ = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub_x (by omega)
  have hrange : ∀ k : Fin n, ∃ j : Fin n, chebNode n j = x k := by
    intro k
    have hmem : x k ∈ Finset.image (chebNode n) Finset.univ := by
      rw [heq_c, ← heq_x]; exact Finset.mem_image_of_mem x (Finset.mem_univ k)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose f hf using hrange
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply hx.1.1.injective
    rw [← hf a, ← hf b, hab]
  have hf_bij : Function.Bijective f :=
    (Finite.injective_iff_bijective).mp hf_inj
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hf_bij
  have hxe : x = chebNode n ∘ e := funext fun k => (hf k).symm
  unfold lebesgueConstant
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [hxe, lebesgueFunction_perm]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [hxe, lebesgueFunction_perm]⟩

private lemma chebyshev_T_eq_C_mul_nodal {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.Chebyshev.T ℝ (n : ℤ) =
      Polynomial.C (Polynomial.Chebyshev.T ℝ (n : ℤ)).leadingCoeff *
        Lagrange.nodal Finset.univ (chebNode n) := by
  set p := Polynomial.Chebyshev.T ℝ (n : ℤ)
  set q := Lagrange.nodal Finset.univ (chebNode n)
  have hp_ne : p ≠ 0 := Polynomial.Chebyshev.T_ne_zero (R := ℝ) (n : ℤ)
  have hp_deg : p.natDegree = n := by simp [p]
  have hq_monic : q.Monic := Lagrange.nodal_monic
  have hq_deg : q.natDegree = n := by
    have hq_eq : q = ∏ k : Fin n, (Polynomial.X - Polynomial.C (chebNode n k)) :=
      Lagrange.nodal_eq Finset.univ (chebNode n)
    rw [hq_eq, Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
    simp
  have hdvd : q ∣ p := by
    rw [show q = ∏ k : Fin n, (Polynomial.X - Polynomial.C (chebNode n k)) from
      Lagrange.nodal_eq Finset.univ (chebNode n)]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hij (chebNode_injective hn h)))
    · intro k _
      exact Polynomial.dvd_iff_isRoot.mpr (chebNode_isRoot hn k)
  rcases hdvd with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := fun h => hp_ne (by rw [hr, h, mul_zero])
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  have hr_deg : r.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hq_ne hr_ne
    rw [← hr, hp_deg, hq_deg] at hmul
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
  have hlc : p.leadingCoeff = r.coeff 0 := by
    conv_lhs => rw [hr, hr_eq]
    rw [Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul, Polynomial.leadingCoeff_C]
  conv_lhs => rw [hr, hr_eq]
  rw [← hlc, mul_comm]

private lemma abs_deriv_chebyshev_T_at_node {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    |(Polynomial.Chebyshev.T ℝ (n : ℤ)).derivative.eval (chebNode n k)| =
      (n : ℝ) / Real.sin (chebAngle n k) := by
  set p := Polynomial.Chebyshev.T ℝ (n : ℤ)
  set ψ := chebAngle n k
  have h1 : HasDerivAt (fun θ => p.eval (Real.cos θ))
      (p.derivative.eval (Real.cos ψ) * (-Real.sin ψ)) ψ :=
    (p.hasDerivAt (Real.cos ψ)).comp ψ (Real.hasDerivAt_cos ψ)
  have h2 : HasDerivAt (fun θ => Real.cos ((n : ℝ) * θ))
      (-Real.sin ((n : ℝ) * ψ) * (n : ℝ)) ψ := by
    have hm : HasDerivAt (fun θ => (n : ℝ) * θ) ((n : ℝ) * 1) ψ :=
      (hasDerivAt_id ψ).const_mul (n : ℝ)
    simpa [Function.comp_def, mul_one] using (Real.hasDerivAt_cos ((n : ℝ) * ψ)).comp ψ hm
  have hfun : (fun θ => p.eval (Real.cos θ)) = (fun θ => Real.cos ((n : ℝ) * θ)) := by
    funext θ
    simp [p, Polynomial.Chebyshev.T_real_cos]
  rw [hfun] at h1
  have huniq := h1.unique h2
  have heq : p.derivative.eval (Real.cos ψ) * Real.sin ψ =
      (n : ℝ) * Real.sin ((n : ℝ) * ψ) := by
    linarith
  have hsin_pos : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi (chebAngle_pos hn k) (chebAngle_lt_pi hn k)
  have hsin_n : |Real.sin ((n : ℝ) * ψ)| = 1 := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (n : ℝ) * ψ = (k : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp [ψ]; unfold chebAngle; field_simp [hn']
    rw [hmul, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, zero_add, mul_one,
      Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
  have habs := congrArg abs heq
  have hn_abs : |(n : ℝ)| = n := abs_of_pos (Nat.cast_pos.mpr (by omega))
  rw [abs_mul, abs_mul, abs_of_pos hsin_pos, hn_abs, hsin_n, mul_one] at habs
  exact eq_div_of_mul_eq hsin_pos.ne' habs

private lemma abs_lagrange_chebNode_eval {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (θ : ℝ)
    (hne : Real.cos θ ≠ chebNode n k) :
    |(Lagrange.basis Finset.univ (chebNode n) k).eval (Real.cos θ)| =
      |Real.cos ((n : ℝ) * θ)| * Real.sin (chebAngle n k) /
        ((n : ℝ) * |Real.cos θ - Real.cos (chebAngle n k)|) := by
  set p := Polynomial.Chebyshev.T ℝ (n : ℤ)
  set q := Lagrange.nodal Finset.univ (chebNode n)
  have hp_ne : p ≠ 0 := Polynomial.Chebyshev.T_ne_zero (R := ℝ) (n : ℤ)
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hpq : p = Polynomial.C p.leadingCoeff * q := chebyshev_T_eq_C_mul_nodal hn
  have hpq_deriv : p.derivative = Polynomial.C p.leadingCoeff * q.derivative := by
    conv_lhs => rw [hpq]
    rw [Polynomial.derivative_C_mul]
  have hbasis := Lagrange.eval_basis_not_at_node (s := Finset.univ) (v := chebNode n)
    (Finset.mem_univ k) hne
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ k)] at hbasis
  have hq_ev : p.eval (Real.cos θ) = p.leadingCoeff * q.eval (Real.cos θ) := by
    conv_lhs => rw [hpq]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hqd_ev : p.derivative.eval (chebNode n k) =
      p.leadingCoeff * q.derivative.eval (chebNode n k) := by
    rw [hpq_deriv, Polynomial.eval_mul, Polynomial.eval_C]
  have hq_d_ne : q.derivative.eval (chebNode n k) ≠ 0 := by
    have hnw := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := chebNode n)
      (fun a _ b _ h => chebNode_injective hn h) (Finset.mem_univ k)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ k)] at hnw
    intro h; exact hnw (by dsimp [q] at h; rw [h, inv_zero])
  have hrat : (Lagrange.basis Finset.univ (chebNode n) k).eval (Real.cos θ) =
      p.eval (Real.cos θ) / (p.derivative.eval (chebNode n k) * (Real.cos θ - chebNode n k)) := by
    rw [hbasis, hq_ev, hqd_ev]
    dsimp only [q] at hq_d_ne ⊢
    have hsub : Real.cos θ - chebNode n k ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hlc_ne, hq_d_ne, hsub]
  rw [hrat, abs_div, abs_mul, abs_deriv_chebyshev_T_at_node hn k]
  have hpeval : p.eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
    simp [p, Polynomial.Chebyshev.T_real_cos]
  rw [hpeval]
  have hsin_pos : 0 < Real.sin (chebAngle n k) :=
    Real.sin_pos_of_pos_of_lt_pi (chebAngle_pos hn k) (chebAngle_lt_pi hn k)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub_ne : |Real.cos θ - Real.cos (chebAngle n k)| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  change |Real.cos ((n : ℝ) * θ)| /
      ((n : ℝ) / Real.sin (chebAngle n k) * |Real.cos θ - Real.cos (chebAngle n k)|) =
    |Real.cos ((n : ℝ) * θ)| * Real.sin (chebAngle n k) /
      ((n : ℝ) * |Real.cos θ - Real.cos (chebAngle n k)|)
  field_simp [hsin_pos.ne', hn_pos.ne', hsub_ne]

private lemma harmonic_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ≤ Real.log N + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hstep := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hstep
        have hfrac : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

private lemma mul_cos_le_sin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 2) :
    u * Real.cos u ≤ Real.sin u := by
  let f : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
  have hderiv : ∀ x, HasDerivAt f (x * Real.sin x) x := fun x => by
    have h1 := Real.hasDerivAt_sin x
    have h2 : HasDerivAt (fun t : ℝ => t * Real.cos t) (1 * Real.cos x + x * -Real.sin x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    have h3 : HasDerivAt f (Real.cos x - (1 * Real.cos x + x * -Real.sin x)) x := h1.sub h2
    convert h3 using 1
    ring
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2]))
  have hle := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu0, hu1⟩ hu0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at hle
  linarith

private lemma abs_cos_div_sin_le_inv {u : ℝ} (hu0 : u ≠ 0) (hu1 : |u| ≤ Real.pi / 2) :
    |Real.cos u / Real.sin u| ≤ 1 / |u| := by
  have habs_pos : 0 < |u| := abs_pos.mpr hu0
  have hsin_pos : 0 < Real.sin |u| :=
    Real.sin_pos_of_pos_of_lt_pi habs_pos (by linarith [Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos |u| :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1⟩
  have hcos_eq : |Real.cos u| = Real.cos |u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h] at hcos_nonneg ⊢; exact abs_of_nonneg hcos_nonneg
    · rw [abs_of_nonpos h] at hcos_nonneg ⊢
      rw [← Real.cos_neg u]; exact abs_of_nonneg hcos_nonneg
  have hsin_eq : |Real.sin u| = Real.sin |u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h] at hsin_pos ⊢; exact abs_of_pos hsin_pos
    · rw [abs_of_nonpos h] at hsin_pos ⊢
      rw [← abs_neg (Real.sin u), ← Real.sin_neg]; exact abs_of_pos hsin_pos
  rw [abs_div, hcos_eq, hsin_eq, div_le_div_iff₀ hsin_pos habs_pos, one_mul, mul_comm]
  exact mul_cos_le_sin habs_pos.le hu1

private lemma abs_cos_div_sin_le_inv_add_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 3 * Real.pi / 4) :
    |Real.cos u / Real.sin u| ≤ 1 / u + 1 := by
  by_cases hle : u ≤ Real.pi / 2
  · have h := abs_cos_div_sin_le_inv hu0.ne' (by rwa [abs_of_pos hu0])
    rw [abs_of_pos hu0] at h
    linarith
  · push Not at hle
    have hsin_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
    have h1 : |Real.cos u| ≤ Real.sin u := by
      have hcos_neg : Real.cos u ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ u - Real.pi / 2)
          (by linarith [Real.pi_pos])
        rw [Real.sin_sub_pi_div_two] at this
        linarith
      rw [abs_of_nonpos hcos_neg]
      have hstep : -Real.cos u = Real.sin (u - Real.pi / 2) := by
        rw [Real.sin_sub_pi_div_two]
      rw [hstep, ← Real.sin_pi_sub u]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
    have hdiv : |Real.cos u / Real.sin u| ≤ 1 := by
      rw [abs_div, abs_of_pos hsin_pos, div_le_one hsin_pos]
      exact h1
    have hinv : 0 ≤ 1 / u := by positivity
    linarith

private lemma sin_div_cos_sub_cos {ψ θ : ℝ} (hne : Real.cos θ ≠ Real.cos ψ) :
    Real.sin ψ / (Real.cos θ - Real.cos ψ) =
      (1 / 2) * (Real.cos ((ψ - θ) / 2) / Real.sin ((ψ - θ) / 2) +
        Real.cos ((ψ + θ) / 2) / Real.sin ((ψ + θ) / 2)) := by
  set A := (ψ - θ) / 2
  set B := (ψ + θ) / 2
  have hψ : ψ = A + B := by dsimp [A, B]; ring
  have hθ : θ = B - A := by dsimp [A, B]; ring
  have hcos : Real.cos θ - Real.cos ψ = 2 * Real.sin B * Real.sin A := by
    conv_lhs => rw [hθ, hψ]
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hsin : Real.sin ψ = Real.sin A * Real.cos B + Real.cos A * Real.sin B := by
    conv_lhs => rw [hψ]
    rw [Real.sin_add]
  have hne0 : 2 * Real.sin B * Real.sin A ≠ 0 := by
    rw [← hcos]; exact sub_ne_zero.mpr hne
  have hsinB : Real.sin B ≠ 0 := fun h => hne0 (by simp [h])
  have hsinA : Real.sin A ≠ 0 := fun h => hne0 (by simp [h])
  rw [hcos, hsin]
  field_simp [hsinA, hsinB]
  ring

private noncomputable def chebTermA (n : ℕ) (θ : ℝ) (k : Fin n) : ℝ :=
  |Real.cos ((n : ℝ) * θ)| / (2 * n) *
    |Real.cos ((chebAngle n k - θ) / 2) / Real.sin ((chebAngle n k - θ) / 2)|

private noncomputable def chebTermB (n : ℕ) (θ : ℝ) (k : Fin n) : ℝ :=
  |Real.cos ((n : ℝ) * θ)| / (2 * n) *
    |Real.cos ((chebAngle n k + θ) / 2) / Real.sin ((chebAngle n k + θ) / 2)|

private lemma cheb_split_le {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hnode : ∀ k : Fin n, Real.cos θ ≠ chebNode n k) :
    lebesgueFunction (chebNode n) (Real.cos θ) ≤
      (∑ k : Fin n, chebTermA n θ k) + (∑ k : Fin n, chebTermB n θ k) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [← Finset.sum_add_distrib]
  unfold lebesgueFunction
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_lagrange_chebNode_eval hn k θ (hnode k)]
  have hsin_pos : 0 < Real.sin (chebAngle n k) :=
    Real.sin_pos_of_pos_of_lt_pi (chebAngle_pos hn k) (chebAngle_lt_pi hn k)
  have htrig := congrArg abs (sin_div_cos_sub_cos (hnode k))
  rw [abs_div, abs_of_pos hsin_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htrig
  have htri : |Real.sin (chebAngle n k) / (Real.cos θ - Real.cos (chebAngle n k))| ≤
      (1 / 2) * (|Real.cos ((chebAngle n k - θ) / 2) / Real.sin ((chebAngle n k - θ) / 2)| +
        |Real.cos ((chebAngle n k + θ) / 2) / Real.sin ((chebAngle n k + θ) / 2)|) := by
    rw [abs_div, abs_of_pos hsin_pos, htrig]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  have hlhs : |Real.cos ((n : ℝ) * θ)| * Real.sin (chebAngle n k) /
      ((n : ℝ) * |Real.cos θ - Real.cos (chebAngle n k)|) =
      |Real.cos ((n : ℝ) * θ)| / n *
        |Real.sin (chebAngle n k) / (Real.cos θ - Real.cos (chebAngle n k))| := by
    rw [abs_div, abs_of_pos hsin_pos]; ring
  rw [hlhs]
  calc |Real.cos ((n : ℝ) * θ)| / n *
        |Real.sin (chebAngle n k) / (Real.cos θ - Real.cos (chebAngle n k))|
      ≤ |Real.cos ((n : ℝ) * θ)| / n *
          ((1 / 2) * (|Real.cos ((chebAngle n k - θ) / 2) / Real.sin ((chebAngle n k - θ) / 2)| +
            |Real.cos ((chebAngle n k + θ) / 2) / Real.sin ((chebAngle n k + θ) / 2)|)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = chebTermA n θ k + chebTermB n θ k := by unfold chebTermA chebTermB; ring

private lemma chebTermA_inv {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (hnode : ∀ k : Fin n, Real.cos θ ≠ chebNode n k) (k : Fin n) :
    chebTermA n θ k ≤ |Real.cos ((n : ℝ) * θ)| / (n * |chebAngle n k - θ|) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold chebTermA
  have hne_ang : (chebAngle n k - θ) / 2 ≠ 0 := by
    intro h
    have heq : chebAngle n k = θ := by linarith
    exact hnode k (by unfold chebNode; rw [heq])
  have habs_le : |(chebAngle n k - θ) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff_of_pos_right (by norm_num)]
    rw [abs_le]
    constructor
    · linarith [chebAngle_pos hn k]
    · linarith [chebAngle_lt_pi hn k]
  have hcot := abs_cos_div_sin_le_inv hne_ang habs_le
  have hrew : 1 / |(chebAngle n k - θ) / 2| = 2 / |chebAngle n k - θ| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; field_simp
  rw [hrew] at hcot
  calc |Real.cos ((n : ℝ) * θ)| / (2 * n) *
          |Real.cos ((chebAngle n k - θ) / 2) / Real.sin ((chebAngle n k - θ) / 2)|
      ≤ |Real.cos ((n : ℝ) * θ)| / (2 * n) * (2 / |chebAngle n k - θ|) :=
        mul_le_mul_of_nonneg_left hcot (by positivity)
    _ = |Real.cos ((n : ℝ) * θ)| / (n * |chebAngle n k - θ|) := by ring

private lemma chebTermA_le_one {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (hnode : ∀ k : Fin n, Real.cos θ ≠ chebNode n k) (k : Fin n) :
    chebTermA n θ k ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine le_trans (chebTermA_inv hn hθ0 hθ1 hnode k) ?_
  have hcos0 : Real.cos ((n : ℝ) * chebAngle n k) = 0 := by
    have h := chebNode_isRoot hn k
    unfold chebNode at h
    rw [Polynomial.Chebyshev.T_real_cos] at h
    simpa using h
  have hlip : |Real.cos ((n : ℝ) * θ)| ≤ (n : ℝ) * |chebAngle n k - θ| := by
    have h1 := Real.abs_cos_sub_cos_le ((n : ℝ) * θ) ((n : ℝ) * chebAngle n k)
    rw [hcos0, sub_zero] at h1
    have h2 : |(n : ℝ) * θ - (n : ℝ) * chebAngle n k| = (n : ℝ) * |chebAngle n k - θ| := by
      rw [← mul_sub, abs_mul, abs_of_pos hn_pos, abs_sub_comm]
    linarith
  have hne_ang : chebAngle n k - θ ≠ 0 := by
    intro h; exact hnode k (by unfold chebNode; rw [show chebAngle n k = θ by linarith])
  have hden_pos : 0 < (n : ℝ) * |chebAngle n k - θ| :=
    mul_pos hn_pos (abs_pos.mpr hne_ang)
  exact (div_le_one hden_pos).mpr hlip

private lemma cheb_sumA_left_bound {n m : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (hnode : ∀ k : Fin n, Real.cos θ ≠ chebNode n k)
    (hm_lower : (m : ℝ) * Real.pi / n ≤ θ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 + 2 ≤ m), chebTermA n θ k ≤
      (1 / Real.pi) * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set Sleft : Finset (Fin n) := Finset.univ.filter (fun k => k.1 + 2 ≤ m)
  rw [Finset.mul_sum]
  calc ∑ k ∈ Sleft, chebTermA n θ k
      ≤ ∑ k ∈ Sleft, (1 / Real.pi) * ((1 : ℝ) / ((m - k.1 - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine le_trans (chebTermA_inv hn hθ0 hθ1 hnode k) ?_
        have hcos_le : |Real.cos ((n : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
        have hdiff_ge : ((m - k.1 - 1 : ℕ) : ℝ) * Real.pi ≤ (n : ℝ) * |chebAngle n k - θ| := by
          have hmul_ψ : (n : ℝ) * chebAngle n k = ((k.1 : ℝ) + 1 / 2) * Real.pi := by
            unfold chebAngle; field_simp [hn_pos.ne']
          have hmul_θ : (m : ℝ) * Real.pi ≤ (n : ℝ) * θ := by
            have := (div_le_iff₀ hn_pos).mp hm_lower; linarith
          have hk_le : (k.1 : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hk
          have h1 : chebAngle n k < θ := by
            have : (n : ℝ) * chebAngle n k < (n : ℝ) * θ := by nlinarith
            exact lt_of_mul_lt_mul_left this hn_pos.le
          rw [abs_of_neg (sub_neg.mpr h1), neg_sub]
          have hcast : ((m - k.1 - 1 : ℕ) : ℝ) = (m : ℝ) - (k.1 : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
          rw [hcast]
          nlinarith [mul_sub (n : ℝ) θ (chebAngle n k)]
        have hj_pos : (0 : ℝ) < ((m - k.1 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hden_pos : 0 < (n : ℝ) * |chebAngle n k - θ| :=
          lt_of_lt_of_le (mul_pos hj_pos hpi) hdiff_ge
        calc |Real.cos ((n : ℝ) * θ)| / ((n : ℝ) * |chebAngle n k - θ|)
            ≤ 1 / ((n : ℝ) * |chebAngle n k - θ|) :=
              div_le_div_of_nonneg_right hcos_le hden_pos.le
          _ ≤ 1 / (((m - k.1 - 1 : ℕ) : ℝ) * Real.pi) :=
              one_div_le_one_div_of_le (mul_pos hj_pos hpi) hdiff_ge
          _ = (1 / Real.pi) * ((1 : ℝ) / ((m - k.1 - 1 : ℕ) : ℝ)) := by ring
    _ ≤ ∑ j ∈ Finset.Icc 1 m, (1 / Real.pi) * ((1 : ℝ) / (j : ℝ)) := by
        have hsub : Sleft.image (fun k : Fin n => m - k.1 - 1) ⊆ Finset.Icc 1 m := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_Icc]; omega
        calc ∑ k ∈ Sleft, (1 / Real.pi) * ((1 : ℝ) / ((m - k.1 - 1 : ℕ) : ℝ))
            = ∑ j ∈ Sleft.image (fun k : Fin n => m - k.1 - 1),
                (1 / Real.pi) * ((1 : ℝ) / (j : ℝ)) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              simp only [Finset.mem_coe, Sleft, Finset.mem_filter, Finset.mem_univ,
                true_and] at ha hb
              dsimp only at hab
              exact Fin.ext (by omega)
          _ ≤ ∑ j ∈ Finset.Icc 1 m, (1 / Real.pi) * ((1 : ℝ) / (j : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private lemma cheb_sumA_right_bound {n m : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (hnode : ∀ k : Fin n, Real.cos θ ≠ chebNode n k)
    (hm_upper : θ < ((m : ℝ) + 1) * Real.pi / n) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => m + 2 ≤ k.1), chebTermA n θ k ≤
      (1 / Real.pi) * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set Sright : Finset (Fin n) := Finset.univ.filter (fun k => m + 2 ≤ k.1)
  rw [Finset.mul_sum]
  calc ∑ k ∈ Sright, chebTermA n θ k
      ≤ ∑ k ∈ Sright, (1 / Real.pi) * ((1 : ℝ) / ((k.1 - m - 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine le_trans (chebTermA_inv hn hθ0 hθ1 hnode k) ?_
        have hcos_le : |Real.cos ((n : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
        have hdiff_ge : ((k.1 - m - 1 : ℕ) : ℝ) * Real.pi ≤ (n : ℝ) * |chebAngle n k - θ| := by
          have hmul_ψ : (n : ℝ) * chebAngle n k = ((k.1 : ℝ) + 1 / 2) * Real.pi := by
            unfold chebAngle; field_simp [hn_pos.ne']
          have hmul_θ : (n : ℝ) * θ < ((m : ℝ) + 1) * Real.pi := by
            have := (lt_div_iff₀ hn_pos).mp hm_upper; linarith
          have h1 : θ < chebAngle n k := by
            have hk_ge : (m : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast hk
            have : (n : ℝ) * θ < (n : ℝ) * chebAngle n k := by nlinarith
            exact lt_of_mul_lt_mul_left this hn_pos.le
          rw [abs_of_pos (sub_pos.mpr h1)]
          have hcast : ((k.1 - m - 1 : ℕ) : ℝ) = (k.1 : ℝ) - (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
          rw [hcast]
          nlinarith [mul_sub (n : ℝ) (chebAngle n k) θ]
        have hj_pos : (0 : ℝ) < ((k.1 - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hden_pos : 0 < (n : ℝ) * |chebAngle n k - θ| :=
          lt_of_lt_of_le (mul_pos hj_pos hpi) hdiff_ge
        calc |Real.cos ((n : ℝ) * θ)| / ((n : ℝ) * |chebAngle n k - θ|)
            ≤ 1 / ((n : ℝ) * |chebAngle n k - θ|) :=
              div_le_div_of_nonneg_right hcos_le hden_pos.le
          _ ≤ 1 / (((k.1 - m - 1 : ℕ) : ℝ) * Real.pi) :=
              one_div_le_one_div_of_le (mul_pos hj_pos hpi) hdiff_ge
          _ = (1 / Real.pi) * ((1 : ℝ) / ((k.1 - m - 1 : ℕ) : ℝ)) := by ring
    _ ≤ ∑ j ∈ Finset.Icc 1 n, (1 / Real.pi) * ((1 : ℝ) / (j : ℝ)) := by
        have hsub : Sright.image (fun k : Fin n => k.1 - m - 1) ⊆ Finset.Icc 1 n := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_Icc]; omega
        calc ∑ k ∈ Sright, (1 / Real.pi) * ((1 : ℝ) / ((k.1 - m - 1 : ℕ) : ℝ))
            = ∑ j ∈ Sright.image (fun k : Fin n => k.1 - m - 1),
                (1 / Real.pi) * ((1 : ℝ) / (j : ℝ)) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              simp only [Finset.mem_coe, Sright, Finset.mem_filter, Finset.mem_univ,
                true_and] at ha hb
              dsimp only at hab
              exact Fin.ext (by omega)
          _ ≤ ∑ j ∈ Finset.Icc 1 n, (1 / Real.pi) * ((1 : ℝ) / (j : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private lemma cheb_sumB_bound {n m : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (hm_lower : (m : ℝ) * Real.pi / n ≤ θ) :
    ∑ k : Fin n, chebTermB n θ k ≤
      1 + 1 / 2 + (1 / Real.pi) * ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have htermB_le : ∀ k : Fin n,
      chebTermB n θ k ≤ 1 / (n * (chebAngle n k + θ)) + 1 / (2 * n) := by
    intro k
    unfold chebTermB
    have hB_pos : 0 < (chebAngle n k + θ) / 2 := by linarith [chebAngle_pos hn k]
    have hB_le : (chebAngle n k + θ) / 2 ≤ 3 * Real.pi / 4 := by
      linarith [chebAngle_lt_pi hn k]
    have hcot := abs_cos_div_sin_le_inv_add_one hB_pos hB_le
    have hcos_le : |Real.cos ((n : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.cos ((n : ℝ) * θ)| / (2 * n) *
            |Real.cos ((chebAngle n k + θ) / 2) / Real.sin ((chebAngle n k + θ) / 2)|
        ≤ 1 / (2 * n) * (1 / ((chebAngle n k + θ) / 2) + 1) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hcos_le (by positivity)) hcot
            (abs_nonneg _) (by positivity)
      _ = 1 / (n * (chebAngle n k + θ)) + 1 / (2 * n) := by
          have hne' : chebAngle n k + θ ≠ 0 := by linarith [chebAngle_pos hn k]
          field_simp [hn_pos.ne', hne']
  have h1 : ∑ k : Fin n, chebTermB n θ k ≤
      (∑ k : Fin n, 1 / ((n : ℝ) * (chebAngle n k + θ))) + 1 / 2 := by
    calc ∑ k : Fin n, chebTermB n θ k
        ≤ ∑ k : Fin n, (1 / ((n : ℝ) * (chebAngle n k + θ)) + 1 / (2 * (n : ℝ))) :=
          Finset.sum_le_sum fun k _ => htermB_le k
      _ = (∑ k : Fin n, 1 / ((n : ℝ) * (chebAngle n k + θ))) +
            (∑ _k : Fin n, (1 : ℝ) / (2 * (n : ℝ))) := Finset.sum_add_distrib
      _ = (∑ k : Fin n, 1 / ((n : ℝ) * (chebAngle n k + θ))) + 1 / 2 := by
          simp [Finset.sum_const]
          field_simp [hn_pos.ne']
  let k0 : Fin n := ⟨0, by omega⟩
  have hk0_bound : 1 / ((n : ℝ) * (chebAngle n k0 + θ)) ≤ 1 := by
    have hmul_ψ : (n : ℝ) * chebAngle n k0 = Real.pi / 2 := by
      dsimp [k0]; unfold chebAngle; field_simp [hn_pos.ne']; ring
    have hge : Real.pi / 2 ≤ (n : ℝ) * (chebAngle n k0 + θ) := by
      have : 0 ≤ (n : ℝ) * θ := by positivity
      nlinarith [mul_add (n : ℝ) (chebAngle n k0) θ]
    have hgt1 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hrest_bound : ∑ k ∈ Finset.univ.erase k0, 1 / ((n : ℝ) * (chebAngle n k + θ)) ≤
      (1 / Real.pi) * ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / (j : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.univ.erase k0, 1 / ((n : ℝ) * (chebAngle n k + θ))
        ≤ ∑ k ∈ Finset.univ.erase k0, (1 / Real.pi) * ((1 : ℝ) / ((k.1 + m : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_pos : 1 ≤ k.1 := by
            have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
            have : k.1 ≠ 0 := fun h => hne (Fin.ext h)
            omega
          have hmul_ψ : (n : ℝ) * chebAngle n k = ((k.1 : ℝ) + 1 / 2) * Real.pi := by
            unfold chebAngle; field_simp [hn_pos.ne']
          have hmul_θ : (m : ℝ) * Real.pi ≤ (n : ℝ) * θ := by
            have := (div_le_iff₀ hn_pos).mp hm_lower; linarith
          have hge : ((k.1 + m : ℕ) : ℝ) * Real.pi ≤ (n : ℝ) * (chebAngle n k + θ) := by
            push_cast; nlinarith [mul_add (n : ℝ) (chebAngle n k) θ]
          have hj_pos : (0 : ℝ) < ((k.1 + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          calc 1 / ((n : ℝ) * (chebAngle n k + θ))
              ≤ 1 / (((k.1 + m : ℕ) : ℝ) * Real.pi) :=
                one_div_le_one_div_of_le (mul_pos hj_pos hpi) hge
            _ = (1 / Real.pi) * ((1 : ℝ) / ((k.1 + m : ℕ) : ℝ)) := by ring
      _ ≤ ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 / Real.pi) * ((1 : ℝ) / (j : ℝ)) := by
          have hsub : (Finset.univ.erase k0).image (fun k : Fin n => k.1 + m) ⊆
              Finset.Icc (m + 1) (n + m) := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
            have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
            have : k.1 ≠ 0 := fun h => hne (Fin.ext h)
            simp only [Finset.mem_Icc]; omega
          calc ∑ k ∈ Finset.univ.erase k0, (1 / Real.pi) * ((1 : ℝ) / ((k.1 + m : ℕ) : ℝ))
              = ∑ j ∈ (Finset.univ.erase k0).image (fun k : Fin n => k.1 + m),
                  (1 / Real.pi) * ((1 : ℝ) / (j : ℝ)) := by
                rw [Finset.sum_image]
                intro a _ b _ hab
                dsimp only at hab
                exact Fin.ext (by omega)
            _ ≤ ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 / Real.pi) * ((1 : ℝ) / (j : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hdecomp : ∑ k : Fin n, 1 / ((n : ℝ) * (chebAngle n k + θ)) =
      1 / ((n : ℝ) * (chebAngle n k0 + θ)) +
        ∑ k ∈ Finset.univ.erase k0, 1 / ((n : ℝ) * (chebAngle n k + θ)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k0)).symm
  linarith

private lemma lebesgueFunction_chebNode_bound_half {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    lebesgueFunction (chebNode n) (Real.cos θ) ≤ 2 / Real.pi * Real.log n + 9 := by
  by_cases hnode : ∃ k : Fin n, Real.cos θ = chebNode n k
  · rcases hnode with ⟨k, hk⟩
    rw [hk, lebesgueFunction_at_node (chebNode_injective hn) k]
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hpi : 0 < Real.pi := Real.pi_pos
    have : 0 ≤ 2 / Real.pi * Real.log (n : ℝ) := by positivity
    linarith
  · push Not at hnode
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpi : 0 < Real.pi := Real.pi_pos
    set m : ℕ := Nat.floor ((n : ℝ) * θ / Real.pi)
    have hm_nonneg : 0 ≤ (n : ℝ) * θ / Real.pi := by positivity
    have hm_le_n : m ≤ n := by
      have h1 : (n : ℝ) * θ / Real.pi ≤ (n : ℝ) := by rw [div_le_iff₀ hpi]; nlinarith
      exact Nat.floor_le_of_le h1
    have hm_lower : (m : ℝ) * Real.pi / n ≤ θ := by
      have h1 : (m : ℝ) ≤ (n : ℝ) * θ / Real.pi := Nat.floor_le hm_nonneg
      rw [div_le_iff₀ hn_pos]; rw [le_div_iff₀ hpi] at h1; linarith
    have hm_upper : θ < ((m : ℝ) + 1) * Real.pi / n := by
      have h1 : (n : ℝ) * θ / Real.pi < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [lt_div_iff₀ hn_pos]; rw [div_lt_iff₀ hpi] at h1; linarith
    have hsplit := cheb_split_le hn hnode
    let Sleft : Finset (Fin n) := Finset.univ.filter (fun k => k.1 + 2 ≤ m)
    let Sright : Finset (Fin n) := Finset.univ.filter (fun k => m + 2 ≤ k.1)
    let Smid : Finset (Fin n) := Finset.univ.filter (fun k => ¬(k.1 + 2 ≤ m) ∧ ¬(m + 2 ≤ k.1))
    have hsumA_split : ∑ k : Fin n, chebTermA n θ k =
        (∑ k ∈ Sleft, chebTermA n θ k) + (∑ k ∈ Smid, chebTermA n θ k) +
          (∑ k ∈ Sright, chebTermA n θ k) := by
      have hdisj1 : Disjoint Sleft Smid := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1
      have hdisj2 : Disjoint (Sleft ∪ Smid) Sright := by
        rw [Finset.disjoint_union_left]
        refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2⟩
      have hunion : Sleft ∪ Smid ∪ Sright = Finset.univ := by
        ext k
        simp only [Sleft, Smid, Sright, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        by_cases h1 : k.1 + 2 ≤ m <;> by_cases h2 : m + 2 ≤ k.1 <;> tauto
      rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
    have hSmid_bound : ∑ k ∈ Smid, chebTermA n θ k ≤ 3 := by
      have hcard : Smid.card ≤ 3 := by
        have hsub : Smid.image Fin.val ⊆ Finset.Icc (m - 1) (m + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          simp only [Smid, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_Icc]; omega
        calc Smid.card = (Smid.image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Icc (m - 1) (m + 1)).card := Finset.card_le_card hsub
          _ ≤ 3 := by rw [Nat.card_Icc]; omega
      calc ∑ k ∈ Smid, chebTermA n θ k ≤ ∑ _k ∈ Smid, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => chebTermA_le_one hn hθ0 hθ1 hnode k
        _ = (Smid.card : ℝ) := by simp
        _ ≤ 3 := by exact_mod_cast hcard
    have hSleft_bound := cheb_sumA_left_bound hn hθ0 hθ1 hnode hm_lower
    have hSright_bound := cheb_sumA_right_bound hn hθ0 hθ1 hnode hm_upper
    have hsumB_bound := cheb_sumB_bound hn hθ0 hθ1 hm_lower
    have hcomb : (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j) +
        (∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / j) ≤
        ∑ j ∈ Finset.Icc 1 (2 * n), (1 : ℝ) / j := by
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (n + m)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro j hj
      simp only [Finset.mem_union, Finset.mem_Icc] at hj ⊢
      omega
    have hH1 := harmonic_le_log_add_one n hn
    have hH2 := harmonic_le_log_add_one (2 * n) (by omega)
    have hlog2n : Real.log ((2 * n : ℕ) : ℝ) = Real.log 2 + Real.log (n : ℝ) := by
      push_cast; exact Real.log_mul (by norm_num) hn_pos.ne'
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h1 : (∑ k : Fin n, chebTermA n θ k) + (∑ k : Fin n, chebTermB n θ k) ≤
        9 / 2 + (1 / Real.pi) * ((∑ j ∈ Finset.Icc 1 (2 * n), (1 : ℝ) / j) +
          (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j)) := by
      have hstep : (1 / Real.pi) * ((∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / j) +
          (∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / j)) ≤
          (1 / Real.pi) * (∑ j ∈ Finset.Icc 1 (2 * n), (1 : ℝ) / j) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
      linarith [hsumA_split, hSmid_bound, hSleft_bound, hSright_bound, hsumB_bound]
    have h2 : (∑ j ∈ Finset.Icc 1 (2 * n), (1 : ℝ) / j) + (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j) ≤
        2 * Real.log (n : ℝ) + 3 := by
      linarith [hH1, hH2, hlog2n, hlog2_le]
    have h3 : (1 / Real.pi) * (2 * Real.log (n : ℝ) + 3) =
        2 / Real.pi * Real.log (n : ℝ) + 3 / Real.pi := by ring
    have h4 : 3 / Real.pi ≤ 1 := (div_le_one hpi).mpr Real.pi_gt_three.le
    have h5 : (1 / Real.pi) * ((∑ j ∈ Finset.Icc 1 (2 * n), (1 : ℝ) / j) +
        (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / j)) ≤
        (1 / Real.pi) * (2 * Real.log (n : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

theorem erdos_1129.variants.chebyshev_upper_bound :
    ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → ℝ), 1 ≤ n → IsChebyshevNodes x →
      lebesgueConstant x < 2 / Real.pi * Real.log n + C := by
  refine ⟨10, fun n x hn hx => ?_⟩
  rw [lebesgueConstant_eq_chebNode hn hx]
  have hle : lebesgueConstant (chebNode n) ≤ 2 / Real.pi * Real.log n + 9 := by
    rw [lebesgueConstant_le_iff]
    intro t ht
    set θ := Real.arccos t
    have ht_cos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg t
    have hθpi : θ ≤ Real.pi := Real.arccos_le_pi t
    rw [← ht_cos]
    by_cases hhalf : θ ≤ Real.pi / 2
    · exact lebesgueFunction_chebNode_bound_half hn hθ0 hhalf
    · push Not at hhalf
      have hsym : Real.cos θ = -Real.cos (Real.pi - θ) := by
        rw [Real.cos_pi_sub, neg_neg]
      rw [hsym, lebesgueFunction_chebNode_neg hn]
      exact lebesgueFunction_chebNode_bound_half hn (by linarith) (by linarith)
  linarith

/-! ### Part 4: Uncountably Many Free Minimisers (`erdos_1129.variants.free_nodes_not_unique`) -/

private lemma deriv_bound_of_degree_lt (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Polynomial ℝ), P.natDegree < n → ∀ M : ℝ,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ M) →
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.derivative.eval t| ≤ C * M := by
  let z : Fin n → ℝ := fun k => (k : ℝ) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hz_inj : Function.Injective z := by
    intro a b hab
    dsimp [z] at hab
    have h1 : (a : ℝ) = (b : ℝ) := (div_left_inj' hn_pos.ne').mp hab
    exact Fin.ext (Nat.cast_injective h1)
  have hz_mem : ∀ k : Fin n, z k ∈ Set.Icc (-1 : ℝ) 1 := fun k => by
    dsimp [z]
    constructor
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k.1
      have : 0 ≤ (k : ℝ) / n := by positivity
      linarith
    · rw [div_le_one hn_pos]
      exact_mod_cast k.2.le
  have hB : ∀ k : Fin n, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(Lagrange.basis Finset.univ z k).derivative.eval t| ≤ B := by
    intro k
    have hcont : Continuous (fun t => |(Lagrange.basis Finset.univ z k).derivative.eval t|) :=
      continuous_abs.comp (Lagrange.basis Finset.univ z k).derivative.continuous
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun t ht => ?_⟩
    have h1 := hB t ht
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact le_trans h1 (le_max_left _ _)
  choose B hB_nonneg hB_bound using hB
  refine ⟨1 + ∑ k : Fin n, B k, by
    have : 0 ≤ ∑ k : Fin n, B k := Finset.sum_nonneg fun k _ => hB_nonneg k
    linarith, fun P hP M hM t ht => ?_⟩
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 ⟨by norm_num, by norm_num⟩)
  have hdeg_lt : P.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_eq_natDegree hP0]; exact_mod_cast hP
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := z)
    (fun a _ b _ h => hz_inj h) hdeg_lt
  rw [Lagrange.interpolate_apply] at hinterp
  have hderiv : P.derivative =
      ∑ k : Fin n, Polynomial.C (P.eval (z k)) * (Lagrange.basis Finset.univ z k).derivative := by
    conv_lhs => rw [hinterp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_C_mul]
  rw [hderiv, Polynomial.eval_finsetSum]
  calc |∑ k : Fin n, (Polynomial.C (P.eval (z k)) *
          (Lagrange.basis Finset.univ z k).derivative).eval t|
      ≤ ∑ k : Fin n, |(Polynomial.C (P.eval (z k)) *
          (Lagrange.basis Finset.univ z k).derivative).eval t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, |P.eval (z k)| * |(Lagrange.basis Finset.univ z k).derivative.eval t| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    _ ≤ ∑ k : Fin n, M * B k :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul (hM (z k) (hz_mem k)) (hB_bound k t ht) (abs_nonneg _) hM_nonneg
    _ = (∑ k : Fin n, B k) * M := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (1 + ∑ k : Fin n, B k) * M := by nlinarith

private lemma canonical_gap_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Fin n → ℝ), IsCanonical x →
      ∀ (i j : Fin n), i < j → 1 / (C * lebesgueConstant x) ≤ x j - x i := by
  obtain ⟨C, hC_pos, hC⟩ := deriv_bound_of_degree_lt n (by omega)
  refine ⟨C, hC_pos, fun x hx i j hij => ?_⟩
  have hmono := hx.1.1
  have hmem := hx.1.2
  have hL_ge_one : 1 ≤ lebesgueConstant x := by
    have h1 := lebesgueFunction_at_node hmono.injective i
    rw [← h1]
    exact lebesgueFunction_le_lebesgueConstant x (hmem i)
  have hL_pos : 0 < lebesgueConstant x := by linarith
  let P := Lagrange.basis Finset.univ x i
  have hP_deg : P.natDegree < n := by
    have h := Lagrange.natDegree_basis (s := Finset.univ) (v := x)
      (fun a _ b _ h => hmono.injective h) (Finset.mem_univ i)
    rw [Finset.card_fin] at h
    dsimp only [P]
    omega
  have hP_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ lebesgueConstant x := fun t ht => by
    have h1 : |P.eval t| ≤ lebesgueFunction x t := by
      unfold lebesgueFunction
      exact Finset.single_le_sum (f := fun k => |(Lagrange.basis Finset.univ x k).eval t|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    exact le_trans h1 (lebesgueFunction_le_lebesgueConstant x ht)
  have hab : x i < x j := hmono hij
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
    (fun t => P.derivative.eval t) hab P.continuous.continuousOn (fun t _ => P.hasDerivAt t)
  have hPi : P.eval (x i) = 1 :=
    Lagrange.eval_basis_self (fun a _ b _ h => hmono.injective h) (Finset.mem_univ i)
  have hPj : P.eval (x j) = 0 :=
    Lagrange.eval_basis_of_ne (ne_of_lt hij) (Finset.mem_univ j)
  rw [hPi, hPj] at hξ_deriv
  have hξ_Icc : ξ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_trans (hmem i).1 hξ_mem.1.le, le_trans hξ_mem.2.le (hmem j).2⟩
  have hdb := hC P hP_deg (lebesgueConstant x) hP_bound ξ hξ_Icc
  rw [hξ_deriv, zero_sub, abs_div, abs_neg, abs_one, abs_of_pos (sub_pos.mpr hab)] at hdb
  rw [div_le_iff₀ (mul_pos hC_pos hL_pos)]
  have h1 := (div_le_iff₀ (sub_pos.mpr hab)).mp hdb
  linarith

private lemma continuousOn_lebesgueConstant_sep {n : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ContinuousOn (lebesgueConstant (n := n))
      {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ i j : Fin n, i < j → δ ≤ x j - x i} := by
  let K : Set (Fin n → ℝ) :=
    {x | (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ i j : Fin n, i < j → δ ≤ x j - x i}
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed {x : Fin n → ℝ | ∀ i j : Fin n, i < j → δ ≤ x j - x i} := by
      have heq : {x : Fin n → ℝ | ∀ i j : Fin n, i < j → δ ≤ x j - x i} =
          ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x : Fin n → ℝ | δ ≤ x j - x i} := by
        ext x; simp
      rw [heq]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply i))
    have hK_eq : K = (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) ∩
        {x : Fin n → ℝ | ∀ i j : Fin n, i < j → δ ≤ x j - x i} := by
      ext x
      simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [hK_eq]
    exact hbox.inter_right hclosed
  have hf_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => lebesgueFunction p.1 p.2)
      (K ×ˢ Set.Icc (-1 : ℝ) 1) := by
    have heq : (fun p : (Fin n → ℝ) × ℝ => lebesgueFunction p.1 p.2) =
        fun p => ∑ k : Fin n, |∏ i ∈ Finset.univ.erase k, (p.2 - p.1 i) / (p.1 k - p.1 i)| := by
      funext p; exact lebesgueFunction_eq p.1 p.2
    rw [heq]
    refine continuousOn_finsetSum _ fun k _ => continuous_abs.comp_continuousOn ?_
    refine continuousOn_finsetProd _ fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_snd.sub ((continuous_apply i).comp continuous_fst)).continuousOn
    · exact (((continuous_apply k).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_fst)).continuousOn
    · intro p hp
      have hpK : p.1 ∈ K := hp.1
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · have := hpK.2 i k hlt; linarith
      · have := hpK.2 k i hgt; linarith
  have hf_ucont : UniformContinuousOn (fun p : (Fin n → ℝ) × ℝ => lebesgueFunction p.1 p.2)
      (K ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (hK_compact.prod isCompact_Icc).uniformContinuousOn_of_continuous hf_cont
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rw [Metric.uniformContinuousOn_iff] at hf_ucont
  obtain ⟨η, hη_pos, hη⟩ := hf_ucont (ε / 2) (by linarith)
  refine ⟨η, hη_pos, fun y hy hdist => ?_⟩
  have hpoint : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |lebesgueFunction y t - lebesgueFunction x t| < ε / 2 := by
    intro t ht
    have h1 := hη (y, t) ⟨hy, ht⟩ (x, t) ⟨hx, ht⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist)
    simpa [Real.dist_eq] using h1
  have hle1 : lebesgueConstant y ≤ lebesgueConstant x + ε / 2 := by
    rw [lebesgueConstant_le_iff]
    intro t ht
    have h1 := (abs_lt.mp (hpoint t ht)).2
    have h2 := lebesgueFunction_le_lebesgueConstant x ht
    linarith
  have hle2 : lebesgueConstant x ≤ lebesgueConstant y + ε / 2 := by
    rw [lebesgueConstant_le_iff]
    intro t ht
    have h1 := (abs_lt.mp (hpoint t ht)).1
    have h2 := lebesgueFunction_le_lebesgueConstant y ht
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma exists_canonical_minimiser {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, IsCanonical x ∧ IsMinimiser x := by
  obtain ⟨C, hC_pos, hC_gap⟩ := canonical_gap_lower_bound (n := n) hn
  -- Equispaced canonical baseline x0
  let x0 : Fin n → ℝ := fun k => -1 + 2 * (k : ℝ) / ((n - 1 : ℕ) : ℝ)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0_mono : StrictMono x0 := fun i j hij => by
    dsimp [x0]
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have : 2 * (i : ℝ) / ((n - 1 : ℕ) : ℝ) < 2 * (j : ℝ) / ((n - 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hn1_pos
    linarith
  have hx0_0 : x0 ⟨0, by omega⟩ = -1 := by dsimp [x0]; simp
  have hx0_1 : x0 ⟨n - 1, by omega⟩ = 1 := by
    dsimp [x0]; field_simp [hn1_pos.ne']; ring
  have hx0_mem : ∀ i, x0 i ∈ Set.Icc (-1 : ℝ) 1 := fun i =>
    ⟨by rw [← hx0_0]; exact hx0_mono.monotone (Nat.zero_le i.1),
     by rw [← hx0_1]; exact hx0_mono.monotone (by show i.1 ≤ n - 1; omega)⟩
  have hx0_can : IsCanonical x0 := ⟨⟨hx0_mono, hx0_mem⟩, ⟨⟨0, by omega⟩, hx0_0⟩, ⟨⟨n - 1, by omega⟩, hx0_1⟩⟩
  set M0 := lebesgueConstant x0
  have hM0_ge : 1 ≤ M0 := by
    have := lebesgueFunction_at_node hx0_mono.injective ⟨0, by omega⟩
    rw [← this]
    exact lebesgueFunction_le_lebesgueConstant x0 (hx0_mem ⟨0, by omega⟩)
  set δ := 1 / (C * (M0 + 1))
  have hδ_pos : 0 < δ := by positivity
  let K : Set (Fin n → ℝ) :=
    {x | (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧ x ⟨0, by omega⟩ = -1 ∧ x ⟨n - 1, by omega⟩ = 1 ∧
      ∀ i j : Fin n, i < j → δ ≤ x j - x i}
  have hK_sub : K ⊆ {x : Fin n → ℝ | (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ i j : Fin n, i < j → δ ≤ x j - x i} := fun x hx => ⟨hx.1, hx.2.2.2⟩
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hc1 : IsClosed {x : Fin n → ℝ | x ⟨0, by omega⟩ = -1} :=
      isClosed_eq (continuous_apply _) continuous_const
    have hc2 : IsClosed {x : Fin n → ℝ | x ⟨n - 1, by omega⟩ = 1} :=
      isClosed_eq (continuous_apply _) continuous_const
    have hc3 : IsClosed {x : Fin n → ℝ | ∀ i j : Fin n, i < j → δ ≤ x j - x i} := by
      have heq : {x : Fin n → ℝ | ∀ i j : Fin n, i < j → δ ≤ x j - x i} =
          ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x : Fin n → ℝ | δ ≤ x j - x i} := by
        ext x; simp
      rw [heq]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const ((continuous_apply j).sub (continuous_apply i))
    have hK_eq : K = (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) ∩
        ({x : Fin n → ℝ | x ⟨0, by omega⟩ = -1} ∩
          ({x : Fin n → ℝ | x ⟨n - 1, by omega⟩ = 1} ∩
            {x : Fin n → ℝ | ∀ i j : Fin n, i < j → δ ≤ x j - x i})) := by
      ext x
      simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [hK_eq]
    exact hbox.inter_right (hc1.inter (hc2.inter hc3))
  have hx0_in_K : x0 ∈ K := by
    refine ⟨hx0_mem, hx0_0, hx0_1, fun i j hij => ?_⟩
    have h1 := hC_gap x0 hx0_can i j hij
    have h2 : δ ≤ 1 / (C * M0) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact le_trans h2 h1
  have hcont_K : ContinuousOn (lebesgueConstant (n := n)) K :=
    (continuousOn_lebesgueConstant_sep δ hδ_pos).mono hK_sub
  obtain ⟨xstar, hxstar_K, hxstar_min⟩ := hK_compact.exists_isMinOn ⟨x0, hx0_in_K⟩ hcont_K
  have hxstar_can : IsCanonical xstar := by
    refine ⟨⟨fun i j hij => by have := hxstar_K.2.2.2 i j hij; linarith, hxstar_K.1⟩,
      ⟨⟨0, by omega⟩, hxstar_K.2.1⟩, ⟨⟨n - 1, by omega⟩, hxstar_K.2.2.1⟩⟩
  refine ⟨xstar, hxstar_can, isMinimiser_of_canonical hn hxstar_can fun y hy => ?_⟩
  by_cases hM : M0 < lebesgueConstant y
  · exact le_trans (hxstar_min hx0_in_K) hM.le
  · push Not at hM
    have hy_in_K : y ∈ K := by
      obtain ⟨hy0, hy1⟩ := isCanonical_endpoints hn hy
      refine ⟨hy.1.2, hy0, hy1, fun i j hij => ?_⟩
      have h1 := hC_gap y hy i j hij
      have hy_pos : 0 < lebesgueConstant y := by
        have := lebesgueFunction_at_node hy.1.1.injective ⟨0, by omega⟩
        have := lebesgueFunction_le_lebesgueConstant y (hy.1.2 ⟨0, by omega⟩)
        linarith
      have h2 : δ ≤ 1 / (C * lebesgueConstant y) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact le_trans h2 h1
    exact hxstar_min hy_in_K

private lemma one_lt_lebesgueConstant_of_three_le {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : IsNodeSet x) : 1 < lebesgueConstant x := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  set t := (x i0 + x i1) / 2
  have h01 : x i0 < x i1 := hx.1 (show i0 < i1 by change 0 < 1; omega)
  have h12 : x i1 < x i2 := hx.1 (show i1 < i2 by change 1 < 2; omega)
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by dsimp [t]; linarith [(hx.2 i0).1, (hx.2 i1).1],
     by dsimp [t]; linarith [(hx.2 i0).2, (hx.2 i1).2]⟩
  have hl2_neg : (Lagrange.basis Finset.univ x i2).eval t < 0 := by
    have heval : (Lagrange.basis Finset.univ x i2).eval t =
        ∏ i ∈ Finset.univ.erase i2, (t - x i) / (x i2 - x i) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul]
    rw [heval]
    have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin n)).erase i2 :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega,
        Finset.mem_univ i1⟩
    rw [← Finset.mul_prod_erase _ _ hi1_mem]
    have hfac1 : (t - x i1) / (x i2 - x i1) < 0 :=
      div_neg_of_neg_of_pos (by dsimp [t]; linarith) (by linarith)
    have hprod_pos : 0 < ∏ i ∈ ((Finset.univ : Finset (Fin n)).erase i2).erase i1,
        (t - x i) / (x i2 - x i) := by
      refine Finset.prod_pos fun i hi => ?_
      have hi_ne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi_ne2 : i ≠ i2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      by_cases hi0 : i = i0
      · subst hi0
        exact div_pos (by dsimp [t]; linarith) (by linarith)
      · have hi_gt2 : i2 < i := by
          change 2 < i.1
          have hne0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          have hne1 : i.1 ≠ 1 := fun h => hi_ne1 (Fin.ext h)
          have hne2 : i.1 ≠ 2 := fun h => hi_ne2 (Fin.ext h)
          omega
        have hlt_xi : x i2 < x i := hx.1 hi_gt2
        exact div_pos_of_neg_of_neg (by dsimp [t]; linarith) (by linarith)
    exact mul_neg_of_neg_of_pos hfac1 hprod_pos
  have hsum1 := sum_lagrange_basis_eval (by omega) hx.1.injective t
  have hL_gt : 1 < lebesgueFunction x t := by
    unfold lebesgueFunction
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i2), abs_of_neg hl2_neg]
    have hrest : ∑ k ∈ Finset.univ.erase i2, (Lagrange.basis Finset.univ x k).eval t ≤
        ∑ k ∈ Finset.univ.erase i2, |(Lagrange.basis Finset.univ x k).eval t| :=
      Finset.sum_le_sum fun k _ => le_abs_self _
    have hsum_split : (Lagrange.basis Finset.univ x i2).eval t +
        ∑ k ∈ Finset.univ.erase i2, (Lagrange.basis Finset.univ x k).eval t = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun k => (Lagrange.basis Finset.univ x k).eval t)
        (Finset.mem_univ i2)]
      exact hsum1
    linarith
  exact lt_of_lt_of_le hL_gt (lebesgueFunction_le_lebesgueConstant x ht_mem)

theorem erdos_1129.variants.free_nodes_not_unique (n : ℕ) (hn : 3 ≤ n) :
    ¬ {x : Fin n → ℝ | IsMinimiser x}.Countable := by
  obtain ⟨xstar, hcan, hmin⟩ := exists_canonical_minimiser (n := n) (by omega)
  obtain ⟨hx0, hx1⟩ := isCanonical_endpoints (by omega) hcan
  have hL_gt : 1 < lebesgueConstant xstar := one_lt_lebesgueConstant_of_three_le hn hcan.1
  have hL_neg1 : lebesgueFunction xstar (-1) = 1 := by
    conv_lhs => rw [← hx0]
    exact lebesgueFunction_at_node hcan.1.1.injective ⟨0, by omega⟩
  have hL_pos1 : lebesgueFunction xstar 1 = 1 := by
    conv_lhs => rw [← hx1]
    exact lebesgueFunction_at_node hcan.1.1.injective ⟨n - 1, by omega⟩
  have hcont := continuous_lebesgueFunction xstar
  rw [Metric.continuous_iff] at hcont
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hcont (-1) (lebesgueConstant xstar - 1) (by linarith)
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hcont 1 (lebesgueConstant xstar - 1) (by linarith)
  set ε := min δ1 δ2 / 2
  have hε_pos : 0 < ε := by positivity
  let f : ℝ → (Fin n → ℝ) := fun τ i => xstar i / τ
  have hf_min : ∀ τ ∈ Set.Icc (1 : ℝ) (1 + ε), IsMinimiser (f τ) := by
    intro τ hτ
    have hτ_pos : 0 < τ := by linarith [hτ.1]
    have hf_node : IsNodeSet (f τ) := by
      refine ⟨fun i j hij => div_lt_div_of_pos_right (hcan.1.1 hij) hτ_pos, fun i => ?_⟩
      have hi := hcan.1.2 i
      constructor
      · rw [le_div_iff₀ hτ_pos]; linarith [hi.1, hτ.1]
      · rw [div_le_iff₀ hτ_pos]; linarith [hi.2, hτ.1]
    refine ⟨hf_node, fun y hy => le_trans ?_ (hmin.2 y hy)⟩
    rw [lebesgueConstant_le_iff]
    intro t ht
    have haff : lebesgueFunction (f τ) t = lebesgueFunction xstar (τ * t) := by
      have h1 := lebesgueFunction_affine xstar (inv_ne_zero hτ_pos.ne') 0 (τ * t)
      have hfun : (fun i => τ⁻¹ * xstar i + 0) = f τ := by
        funext i; dsimp [f]; ring
      have harg : τ⁻¹ * (τ * t) + 0 = t := by field_simp [hτ_pos.ne']; ring
      rw [hfun, harg] at h1
      exact h1
    rw [haff]
    by_cases h1 : 1 < τ * t
    · have hdist : dist (τ * t) 1 < δ2 := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have hle : τ * t ≤ 1 + ε := by nlinarith [ht.2, hτ.2]
        have hε_lt : ε < δ2 := by dsimp [ε]; linarith [min_le_right δ1 δ2]
        linarith
      have hval := hδ2 (τ * t) hdist
      rw [Real.dist_eq, hL_pos1, abs_lt] at hval
      linarith
    · push Not at h1
      by_cases h2 : τ * t < -1
      · have hdist : dist (τ * t) (-1) < δ1 := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have hge : -(1 + ε) ≤ τ * t := by nlinarith [ht.1, hτ.2]
          have hε_lt : ε < δ1 := by dsimp [ε]; linarith [min_le_left δ1 δ2]
          linarith
        have hval := hδ1 (τ * t) hdist
        rw [Real.dist_eq, hL_neg1, abs_lt] at hval
        linarith
      · push Not at h2
        exact lebesgueFunction_le_lebesgueConstant xstar ⟨h2, h1⟩
  have hf_inj : Set.InjOn f (Set.Icc (1 : ℝ) (1 + ε)) := by
    intro τ1 hτ1 τ2 hτ2 heq
    have h1 : f τ1 ⟨n - 1, by omega⟩ = f τ2 ⟨n - 1, by omega⟩ := congrFun heq ⟨n - 1, by omega⟩
    dsimp [f] at h1
    rw [hx1] at h1
    have hτ1_ne : τ1 ≠ 0 := by linarith [hτ1.1]
    have hτ2_ne : τ2 ≠ 0 := by linarith [hτ2.1]
    field_simp [hτ1_ne, hτ2_ne] at h1
    linarith
  intro hcount
  have hsub : f '' Set.Icc (1 : ℝ) (1 + ε) ⊆ {x : Fin n → ℝ | IsMinimiser x} := by
    rintro x ⟨τ, hτ, rfl⟩
    exact hf_min τ hτ
  have himg_count : (f '' Set.Icc (1 : ℝ) (1 + ε)).Countable := hcount.mono hsub
  have hIcc_count : (Set.Icc (1 : ℝ) (1 + ε)).Countable :=
    Set.countable_of_injective_of_countable_image hf_inj himg_count
  rw [Cardinal.Real.Icc_countable_iff] at hIcc_count
  linarith

end Erdos1129
