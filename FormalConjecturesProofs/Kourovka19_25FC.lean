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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Kourovka Problem 19.25 (Curtin–Pourgholi; disproved by van Doorn–Judin–Monticone–Morrison 2026)

Disproves the claim that if finite groups `G` and `H` satisfy `|G| = |H|` and
`∑ g : G, φ (orderOf g) = ∑ h : H, φ (orderOf h)` with `G` simple, then `H` must be simple.

Following [vDJMM26, Theorem 4.1], we construct:
- `G = SU(3, 3) ≅ PSU(3, 3)` (`|G| = 6048`, simple, `∑ φ(|g|) = 23984`), realized as
  `3 × 3` matrices over `𝔽₉ = 𝔽₃[i]` with `M^* M = I₃` and `det M = 1`.
- `H = C₆ × S₄ × (C₇ ⋊ C₆)` (`|H| = 6 · 24 · 42 = 6048`, non-simple via projection to `C₆`,
  `∑ φ(|h|) = 23984`).
-/

@[expose] public section

open scoped Nat Group

namespace Kourovka.«19.25»

section Counterexample

open Matrix

@[simp] private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
@[simp] private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl


/-! ### 1. The finite field `𝔽₉ = 𝔽₃[i]` with Frobenius involution -/

private structure F9 where
  re : ZMod 3
  im : ZMod 3
deriving DecidableEq

private def F9.equivProd : F9 ≃ ZMod 3 × ZMod 3 where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype F9 := Fintype.ofEquiv (ZMod 3 × ZMod 3) F9.equivProd.symm

private lemma F9.ext' {x y : F9} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private def F9.conj (x : F9) : F9 := ⟨x.re, -x.im⟩
private def F9.norm (x : F9) : ZMod 3 := x.re * x.re + x.im * x.im

private instance : Zero F9 := ⟨⟨0, 0⟩⟩
private instance : One F9 := ⟨⟨1, 0⟩⟩
private instance : Add F9 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Sub F9 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Neg F9 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Mul F9 := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance : Inv F9 := ⟨fun x => ⟨x.re * x.norm, -x.im * x.norm⟩⟩

@[simp] private lemma F9.zero_re : (0 : F9).re = 0 := rfl
@[simp] private lemma F9.zero_im : (0 : F9).im = 0 := rfl
@[simp] private lemma F9.one_re : (1 : F9).re = 1 := rfl
@[simp] private lemma F9.one_im : (1 : F9).im = 0 := rfl
@[simp] private lemma F9.add_re (x y : F9) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma F9.add_im (x y : F9) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma F9.sub_re (x y : F9) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma F9.sub_im (x y : F9) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma F9.neg_re (x : F9) : (-x).re = -x.re := rfl
@[simp] private lemma F9.neg_im (x : F9) : (-x).im = -x.im := rfl
@[simp] private lemma F9.mul_re (x y : F9) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma F9.mul_im (x y : F9) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] private lemma F9.conj_re (x : F9) : x.conj.re = x.re := rfl
@[simp] private lemma F9.conj_im (x : F9) : x.conj.im = -x.im := rfl

private instance : CommRing F9 where
  add_assoc a b c := by apply F9.ext' <;> simp <;> ring
  zero_add a := by apply F9.ext' <;> simp
  add_zero a := by apply F9.ext' <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply F9.ext' <;> simp
  add_comm a b := by apply F9.ext' <;> simp <;> ring
  sub_eq_add_neg a b := by apply F9.ext' <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply F9.ext' <;> simp <;> ring
  zero_mul a := by apply F9.ext' <;> simp
  mul_zero a := by apply F9.ext' <;> simp
  one_mul a := by apply F9.ext' <;> simp
  mul_one a := by apply F9.ext' <;> simp
  left_distrib a b c := by apply F9.ext' <;> simp <;> ring
  right_distrib a b c := by apply F9.ext' <;> simp <;> ring
  mul_comm a b := by apply F9.ext' <;> simp <;> ring

private lemma F9.mul_inv_cancel' : ∀ x : F9, x ≠ 0 → x * x⁻¹ = 1 := by decide
private lemma F9.inv_zero' : (0 : F9)⁻¹ = 0 := rfl

private instance : Field F9 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := F9.mul_inv_cancel'
  inv_zero := F9.inv_zero'
  nnqsmul := _
  qsmul := _

private lemma F9.conj_add (x y : F9) : (x + y).conj = x.conj + y.conj := by
  apply F9.ext' <;> simp; ring
private lemma F9.conj_sub (x y : F9) : (x - y).conj = x.conj - y.conj := by
  apply F9.ext' <;> simp; ring
private lemma F9.conj_neg (x : F9) : (-x).conj = -x.conj := by apply F9.ext' <;> simp
private lemma F9.conj_mul (x y : F9) : (x * y).conj = x.conj * y.conj := by
  apply F9.ext' <;> simp; ring
private lemma F9.conj_one : (1 : F9).conj = 1 := by apply F9.ext' <;> simp
private lemma F9.conj_zero : (0 : F9).conj = 0 := by apply F9.ext' <;> simp
private lemma F9.conj_conj (x : F9) : x.conj.conj = x := by apply F9.ext' <;> simp
private lemma F9.pow_nine : ∀ x : F9, x ^ 9 = x := by decide
private lemma F9.pow_27_eq_conj : ∀ x : F9, x ^ 27 = x.conj := by decide
private lemma F9.three_eq_zero : (3 : F9) = 0 := by decide
private lemma F9.pow_three_eq_one_iff : ∀ x : F9, x ^ 3 = 1 ↔ x = 1 := by decide
private lemma F9.mul_conj (x : F9) : x * x.conj = ⟨x.norm, 0⟩ := by
  apply F9.ext' <;> simp [F9.norm]; ring
private lemma F9.conj_mul_self (x : F9) : x.conj * x = ⟨x.norm, 0⟩ := by
  rw [mul_comm, F9.mul_conj]
private lemma F9.norm_eq_zero_iff : ∀ x : F9, x.norm = 0 ↔ x = 0 := by decide
private lemma F9.norm_conj (x : F9) : x.conj.norm = x.norm := by simp [F9.norm]
private lemma F9.norm_neg (x : F9) : (-x).norm = x.norm := by simp [F9.norm]
private lemma F9.norm_mul (x y : F9) : (x * y).norm = x.norm * y.norm := by
  simp [F9.norm]; ring
private lemma F9.mul_conj_of_norm_one : ∀ x : F9, x.norm = 1 → x * x.conj = 1 := by decide

private lemma F9.card_eq : Fintype.card F9 = 9 := by
  rw [Fintype.card_congr F9.equivProd]; decide

private abbrev Mu4 := {x : F9 // x.norm = 1}

private lemma card_Mu4 : Fintype.card Mu4 = 4 := by decide

private lemma card_norm_fiber (t : ZMod 3) :
    Fintype.card {x : F9 // x.norm = t} = if t = 0 then 1 else 4 := by
  fin_cases t <;> decide

/-! ### 2. `SU(3, 3)` via the standard Hermitian form `M^* M = I₃`, `det M = 1` -/

private def conjT (M : Matrix (Fin 3) (Fin 3) F9) : Matrix (Fin 3) (Fin 3) F9 :=
  fun i j => (M j i).conj

private lemma conjT_one : conjT (1 : Matrix (Fin 3) (Fin 3) F9) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjT, F9.conj_one, F9.conj_zero]

private lemma conjT_conjT (M : Matrix (Fin 3) (Fin 3) F9) : conjT (conjT M) = M := by
  ext i j; simp [conjT, F9.conj_conj]

private lemma conjT_add (A B : Matrix (Fin 3) (Fin 3) F9) :
    conjT (A + B) = conjT A + conjT B := by
  ext i j; simp [conjT, F9.conj_add]

private lemma conjT_smul (c : F9) (A : Matrix (Fin 3) (Fin 3) F9) :
    conjT (c • A) = c.conj • conjT A := by
  ext i j; simp [conjT, F9.conj_mul]

private lemma conjT_mul (A B : Matrix (Fin 3) (Fin 3) F9) :
    conjT (A * B) = conjT B * conjT A := by
  ext i j
  simp only [conjT, Matrix.mul_apply, Fin.sum_univ_three, F9.conj_add, F9.conj_mul]
  ring

private lemma det_conjT (M : Matrix (Fin 3) (Fin 3) F9) : (conjT M).det = M.det.conj := by
  simp only [Matrix.det_fin_three, conjT, F9.conj_add, F9.conj_sub, F9.conj_mul]
  ring

private structure SU33 where
  val : Matrix (Fin 3) (Fin 3) F9
  unit : conjT val * val = 1
  det_eq : val.det = 1
deriving DecidableEq

private lemma SU33.ext' {a b : SU33} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

private lemma SU33.mul_conjT (A : SU33) : A.val * conjT A.val = 1 := by
  have hu : IsUnit A.val.det := by rw [A.det_eq]; exact isUnit_one
  have hinv : A.val * A.val⁻¹ = 1 := Matrix.mul_nonsing_inv A.val hu
  have hEq : conjT A.val = A.val⁻¹ := by
    calc conjT A.val = conjT A.val * (A.val * A.val⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (conjT A.val * A.val) * A.val⁻¹ := by rw [Matrix.mul_assoc]
      _ = A.val⁻¹ := by rw [A.unit, one_mul]
  rw [hEq, hinv]

private instance : Group SU33 where
  one := ⟨1, by rw [conjT_one, one_mul], Matrix.det_one⟩
  mul A B := ⟨A.val * B.val, by
    rw [conjT_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (conjT A.val), A.unit, one_mul, B.unit],
    by rw [Matrix.det_mul, A.det_eq, B.det_eq, one_mul]⟩
  inv A := ⟨conjT A.val, by rw [conjT_conjT, A.mul_conjT],
    by rw [det_conjT, A.det_eq, F9.conj_one]⟩
  mul_assoc a b c := SU33.ext' (Matrix.mul_assoc a.val b.val c.val)
  one_mul a := SU33.ext' (one_mul a.val)
  mul_one a := SU33.ext' (mul_one a.val)
  inv_mul_cancel a := SU33.ext' a.unit

@[simp] private lemma SU33.val_one : (1 : SU33).val = 1 := rfl
@[simp] private lemma SU33.val_mul (a b : SU33) : (a * b).val = a.val * b.val := rfl
@[simp] private lemma SU33.val_inv (a : SU33) : a⁻¹.val = conjT a.val := rfl
@[simp] private lemma SU33.val_pow (a : SU33) (n : ℕ) : (a ^ n).val = a.val ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, SU33.val_mul, ih]

/-! ### 3. Orthonormal 2-frame bijection and `|SU(3, 3)| = 252 · 24 = 6048` -/

private def hdot (u v : Fin 3 → F9) : F9 :=
  (u 0).conj * v 0 + (u 1).conj * v 1 + (u 2).conj * v 2

private lemma hdot_self (u : Fin 3 → F9) :
    hdot u u = ⟨(u 0).norm + (u 1).norm + (u 2).norm, 0⟩ := by
  apply F9.ext' <;> simp [hdot, F9.norm]; ring

private def crossConj (u v : Fin 3 → F9) : Fin 3 → F9 :=
  ![(u 1 * v 2 - u 2 * v 1).conj,
    (u 2 * v 0 - u 0 * v 2).conj,
    (u 0 * v 1 - u 1 * v 0).conj]

private def matOfCols (u v w : Fin 3 → F9) : Matrix (Fin 3) (Fin 3) F9 :=
  fun i j => match j with
    | 0 => u i
    | 1 => v i
    | 2 => w i

private lemma hdot_crossConj_left (u v : Fin 3 → F9) : hdot u (crossConj u v) = 0 := by
  apply F9.ext' <;> simp [hdot, crossConj] <;> ring

private lemma hdot_crossConj_right (u v : Fin 3 → F9) : hdot v (crossConj u v) = 0 := by
  apply F9.ext' <;> simp [hdot, crossConj] <;> ring

private lemma hdot_crossConj_self (u v : Fin 3 → F9) :
    hdot (crossConj u v) (crossConj u v) = hdot u u * hdot v v - hdot u v * hdot v u := by
  apply F9.ext' <;> simp [hdot, crossConj] <;> ring

private lemma det_matOfCols_crossConj (u v : Fin 3 → F9) :
    (matOfCols u v (crossConj u v)).det = hdot (crossConj u v) (crossConj u v) := by
  apply F9.ext' <;> simp [matOfCols, Matrix.det_fin_three, hdot, crossConj] <;> ring

private lemma matOfCols_conjT_mul (u v w : Fin 3 → F9) :
    conjT (matOfCols u v w) * matOfCols u v w =
      ![![hdot u u, hdot u v, hdot u w],
        ![hdot v u, hdot v v, hdot v w],
        ![hdot w u, hdot w v, hdot w w]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjT, matOfCols, Matrix.mul_apply, Fin.sum_univ_three, hdot]

private lemma hdot_conj_symm (u v : Fin 3 → F9) : (hdot u v).conj = hdot v u := by
  apply F9.ext' <;> simp [hdot] <;> ring

private abbrev UnitVec := {u : Fin 3 → F9 // hdot u u = 1}
private abbrev PerpUnitVec (u : UnitVec) := {v : Fin 3 → F9 // hdot v v = 1 ∧ hdot u.1 v = 0}

private lemma matOfCols_crossConj_mem (u : UnitVec) (v : PerpUnitVec u) :
    conjT (matOfCols u.1 v.1 (crossConj u.1 v.1)) * matOfCols u.1 v.1 (crossConj u.1 v.1) = 1 ∧
    (matOfCols u.1 v.1 (crossConj u.1 v.1)).det = 1 := by
  have huv : hdot u.1 v.1 = 0 := v.2.2
  have hvu : hdot v.1 u.1 = 0 := by rw [← hdot_conj_symm, huv, F9.conj_zero]
  have hww : hdot (crossConj u.1 v.1) (crossConj u.1 v.1) = 1 := by
    rw [hdot_crossConj_self, u.2, v.2.1, huv, hvu]; ring
  have huw : hdot u.1 (crossConj u.1 v.1) = 0 := hdot_crossConj_left u.1 v.1
  have hvw : hdot v.1 (crossConj u.1 v.1) = 0 := hdot_crossConj_right u.1 v.1
  have hwu : hdot (crossConj u.1 v.1) u.1 = 0 := by rw [← hdot_conj_symm, huw, F9.conj_zero]
  have hwv : hdot (crossConj u.1 v.1) v.1 = 0 := by rw [← hdot_conj_symm, hvw, F9.conj_zero]
  constructor
  · rw [matOfCols_conjT_mul, u.2, v.2.1, huv, hvu, huw, hvw, hwu, hwv, hww]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [det_matOfCols_crossConj, hww]

private lemma su33_col2_unique (M : SU33) :
    (fun i => M.val i 2) = crossConj (fun i => M.val i 0) (fun i => M.val i 1) := by
  set u : Fin 3 → F9 := fun i => M.val i 0
  set v : Fin 3 → F9 := fun i => M.val i 1
  set z : Fin 3 → F9 := fun i => M.val i 2
  have hM : M.val = matOfCols u v z := by
    ext i j; fin_cases j <;> rfl
  have hU := M.unit
  rw [hM, matOfCols_conjT_mul] at hU
  have huu : hdot u u = 1 := congrFun (congrFun hU 0) 0
  have hvv : hdot v v = 1 := congrFun (congrFun hU 1) 1
  have huv : hdot u v = 0 := congrFun (congrFun hU 0) 1
  have huz : hdot u z = 0 := congrFun (congrFun hU 0) 2
  have hvz : hdot v z = 0 := congrFun (congrFun hU 1) 2
  set w := crossConj u v
  have hm0 := matOfCols_crossConj_mem ⟨u, huu⟩ ⟨v, hvv, huv⟩
  set M0 : SU33 := ⟨matOfCols u v w, hm0.1, hm0.2⟩
  have hprod : (M0⁻¹ * M).val = ![![1, 0, 0], ![0, 1, 0], ![0, 0, hdot w z]] := by
    ext i j
    have hvu : hdot v u = 0 := by rw [← hdot_conj_symm, huv, F9.conj_zero]
    have hwu : hdot w u = 0 := by rw [← hdot_conj_symm, hdot_crossConj_left, F9.conj_zero]
    have hwv : hdot w v = 0 := by rw [← hdot_conj_symm, hdot_crossConj_right, F9.conj_zero]
    fin_cases i <;> fin_cases j <;>
      simp only [SU33.val_mul, SU33.val_inv, M0, hM, conjT, matOfCols, Matrix.mul_apply,
        Fin.sum_univ_three, Fin.isValue] <;>
      change hdot _ _ = _
    · exact huu
    · exact huv
    · exact huz
    · exact hvu
    · exact hvv
    · exact hvz
    · exact hwu
    · exact hwv
    · rfl
  have hdet1 : (M0⁻¹ * M).val.det = 1 := (M0⁻¹ * M).det_eq
  rw [Matrix.det_fin_three] at hdet1
  have hE : ∀ i j : Fin 3, (M0⁻¹ * M).val i j =
      (![![1, 0, 0], ![0, 1, 0], ![0, 0, hdot w z]] : Matrix (Fin 3) (Fin 3) F9) i j :=
    fun i j => congrFun (congrFun hprod i) j
  simp only [hE, Fin.isValue, vec3_0, vec3_1, vec3_2,
    zero_mul, mul_zero, sub_zero, add_zero, one_mul] at hdet1
  have hEq : M0⁻¹ * M = 1 := by
    apply SU33.ext'
    rw [hprod, hdet1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMM0 : M = M0 := by
    calc M = M0 * (M0⁻¹ * M) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = M0 := by rw [hEq, mul_one]
  funext i
  exact congrFun (congrFun (congrArg SU33.val hMM0) i) 2

private def su33EquivFrames : SU33 ≃ Σ u : UnitVec, PerpUnitVec u where
  toFun M := by
    have hM : M.val = matOfCols (fun i => M.val i 0) (fun i => M.val i 1) (fun i => M.val i 2) := by
      ext i j; fin_cases j <;> rfl
    have hU := M.unit
    rw [hM, matOfCols_conjT_mul] at hU
    exact ⟨⟨fun i => M.val i 0, congrFun (congrFun hU 0) 0⟩,
           ⟨fun i => M.val i 1, congrFun (congrFun hU 1) 1, congrFun (congrFun hU 0) 1⟩⟩
  invFun p :=
    let h := matOfCols_crossConj_mem p.1 p.2
    ⟨matOfCols p.1.1 p.2.1 (crossConj p.1.1 p.2.1), h.1, h.2⟩
  left_inv M := by
    apply SU33.ext'
    ext i j
    fin_cases j
    · rfl
    · rfl
    · exact (congrFun (su33_col2_unique M) i).symm
  right_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨v, hv1, hv2⟩⟩
    rfl

private lemma finite_SU33 : Finite SU33 :=
  Finite.of_equiv (Σ u : UnitVec, PerpUnitVec u) su33EquivFrames.symm

private noncomputable instance : Fintype SU33 :=
  @Fintype.ofFinite SU33 finite_SU33

private lemma card_UnitVec : Fintype.card UnitVec = 252 := by
  let f : UnitVec → {t : ZMod 3 × ZMod 3 × ZMod 3 // t.1 + t.2.1 + t.2.2 = 1} :=
    fun u => ⟨((u.1 0).norm, (u.1 1).norm, (u.1 2).norm),
      congrArg F9.re (hdot_self u.1 ▸ u.2)⟩
  have heq : UnitVec ≃ Σ t : {t : ZMod 3 × ZMod 3 × ZMod 3 // t.1 + t.2.1 + t.2.2 = 1},
      {x : F9 // x.norm = t.1.1} × {x : F9 // x.norm = t.1.2.1} × {x : F9 // x.norm = t.1.2.2} :=
    { toFun := fun u => ⟨f u, ⟨u.1 0, rfl⟩, ⟨u.1 1, rfl⟩, ⟨u.1 2, rfl⟩⟩
      invFun := fun p => ⟨![p.2.1.1, p.2.2.1.1, p.2.2.2.1], by
        rw [hdot_self]; apply F9.ext'
        · simp [p.2.1.2, p.2.2.1.2, p.2.2.2.2, p.1.2]
        · rfl⟩
      left_inv := fun u => by
        apply Subtype.ext; funext i; fin_cases i <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨⟨a, b, c⟩, ht⟩, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
        dsimp only at hx hy hz
        cases hx; cases hy; cases hz; rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  simp only [Fintype.card_prod, card_norm_fiber]
  decide

private def e0 : UnitVec := ⟨![1, 0, 0], by apply F9.ext' <;> simp [hdot]⟩

private lemma card_PerpUnitVec_e0 : Fintype.card (PerpUnitVec e0) = 24 := by
  let e : PerpUnitVec e0 ≃ {p : F9 × F9 // p.1.norm + p.2.norm = 1} :=
    { toFun := fun v => ⟨(v.1 1, v.1 2), by
        have h0 : v.1 0 = 0 := by
          have hv := v.2.2
          simp [e0, hdot, F9.conj_one, F9.conj_zero] at hv
          exact hv
        have h1 := congrArg F9.re (hdot_self v.1 ▸ v.2.1)
        simp [h0, F9.norm] at h1
        exact h1⟩
      invFun := fun p => ⟨![0, p.1.1, p.1.2], by
        constructor
        · rw [hdot_self]; apply F9.ext'
          · simp [F9.norm]; exact p.2
          · rfl
        · simp [e0, hdot, F9.conj_one, F9.conj_zero]⟩
      left_inv := fun v => by
        have h0 : v.1 0 = 0 := by
          have hv := v.2.2
          simp [e0, hdot, F9.conj_one, F9.conj_zero] at hv
          exact hv
        apply Subtype.ext; funext i; fin_cases i
        · exact h0.symm
        · rfl
        · rfl
      right_inv := fun p => by rcases p with ⟨⟨x, y⟩, hp⟩; rfl }
  rw [Fintype.card_congr e]
  decide

private lemma exists_perpUnitVec (u : UnitVec) : Nonempty (PerpUnitVec u) := by
  by_cases h0 : u.1 0 = 0
  · exact ⟨⟨![1, 0, 0], by apply F9.ext' <;> simp [hdot], by simp [hdot, h0, F9.conj_zero]⟩⟩
  by_cases h1 : u.1 1 = 0
  · exact ⟨⟨![0, 1, 0], by apply F9.ext' <;> simp [hdot], by simp [hdot, h1, F9.conj_zero]⟩⟩
  by_cases h2 : u.1 2 = 0
  · exact ⟨⟨![0, 0, 1], by apply F9.ext' <;> simp [hdot], by simp [hdot, h2, F9.conj_zero]⟩⟩
  have hn0 : (u.1 0).norm ≠ 0 := fun h => h0 ((F9.norm_eq_zero_iff _).mp h)
  have hn1 : (u.1 1).norm ≠ 0 := fun h => h1 ((F9.norm_eq_zero_iff _).mp h)
  have hn2 : (u.1 2).norm ≠ 0 := fun h => h2 ((F9.norm_eq_zero_iff _).mp h)
  have hsum : (u.1 0).norm + (u.1 1).norm + (u.1 2).norm = 1 :=
    congrArg F9.re (hdot_self u.1 ▸ u.2)
  have htwo : ((u.1 0).norm = 1 ∧ (u.1 1).norm = 1) ∨
              ((u.1 0).norm = 1 ∧ (u.1 2).norm = 1) ∨
              ((u.1 1).norm = 1 ∧ (u.1 2).norm = 1) := by
    have haux : ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 1 →
        (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1) := by decide
    exact haux _ _ _ hn0 hn1 hn2 hsum
  let s : F9 := ⟨1, 1⟩
  have hs : s.norm = 2 := by decide
  have h22 : (2 : ZMod 3) * 1 + 2 * 1 + 0 = 1 := by decide
  rcases htwo with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · refine ⟨⟨![s * (u.1 1).conj, -(s * (u.1 0).conj), 0], ?_, ?_⟩⟩
    · rw [hdot_self]; apply F9.ext'
      · simp only [vec3_0, vec3_1, vec3_2,
          F9.norm_neg, F9.norm_mul, F9.norm_conj, hs, ha, hb, F9.one_re]
        have h0n : (0 : F9).norm = 0 := rfl
        rw [h0n]; exact h22
      · rfl
    · simp only [hdot, vec3_0, vec3_1, vec3_2, mul_zero, add_zero]
      ring
  · refine ⟨⟨![s * (u.1 2).conj, 0, -(s * (u.1 0).conj)], ?_, ?_⟩⟩
    · rw [hdot_self]; apply F9.ext'
      · simp only [vec3_0, vec3_1, vec3_2,
          F9.norm_neg, F9.norm_mul, F9.norm_conj, hs, ha, hc, F9.one_re]
        have h0n : (0 : F9).norm = 0 := rfl
        rw [h0n]; decide
      · rfl
    · simp only [hdot, vec3_0, vec3_1, vec3_2, mul_zero, add_zero]
      ring
  · refine ⟨⟨![0, s * (u.1 2).conj, -(s * (u.1 1).conj)], ?_, ?_⟩⟩
    · rw [hdot_self]; apply F9.ext'
      · simp only [vec3_0, vec3_1, vec3_2,
          F9.norm_neg, F9.norm_mul, F9.norm_conj, hs, hb, hc, F9.one_re]
        have h0n : (0 : F9).norm = 0 := rfl
        rw [h0n]; decide
      · rfl
    · simp only [hdot, vec3_0, vec3_1, vec3_2, mul_zero, zero_add]
      ring

private lemma hdot_mulVec (A : SU33) (x y : Fin 3 → F9) :
    hdot (A.val.mulVec x) (A.val.mulVec y) = hdot x y := by
  have h := A.unit
  have h1 : ∀ i j : Fin 3, (conjT A.val * A.val) i j = if i = j then 1 else 0 := fun i j => by
    rw [h]; simp [Matrix.one_apply]
  have h00 := h1 0 0; have h01 := h1 0 1; have h02 := h1 0 2
  have h10 := h1 1 0; have h11 := h1 1 1; have h12 := h1 1 2
  have h20 := h1 2 0; have h21 := h1 2 1; have h22 := h1 2 2
  simp only [conjT, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
    Fin.reduceEq] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp only [hdot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
    F9.conj_add, F9.conj_mul]
  linear_combination
    (x 0).conj * y 0 * h00 + (x 0).conj * y 1 * h01 + (x 0).conj * y 2 * h02 +
    (x 1).conj * y 0 * h10 + (x 1).conj * y 1 * h11 + (x 1).conj * y 2 * h12 +
    (x 2).conj * y 0 * h20 + (x 2).conj * y 1 * h21 + (x 2).conj * y 2 * h22

private lemma card_PerpUnitVec (u : UnitVec) : Fintype.card (PerpUnitVec u) = 24 := by
  obtain ⟨v0⟩ := exists_perpUnitVec u
  have hm := matOfCols_crossConj_mem u v0
  let A : SU33 := ⟨matOfCols u.1 v0.1 (crossConj u.1 v0.1), hm.1, hm.2⟩
  have hAe0 : A.val.mulVec e0.1 = u.1 := by
    funext i; simp [A, e0, matOfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hAinvu : A⁻¹.val.mulVec u.1 = e0.1 := by
    rw [← hAe0, Matrix.mulVec_mulVec, ← SU33.val_mul, inv_mul_cancel, SU33.val_one, Matrix.one_mulVec]
  let e : PerpUnitVec u ≃ PerpUnitVec e0 :=
    { toFun := fun v => ⟨A⁻¹.val.mulVec v.1, by
        rw [hdot_mulVec, v.2.1], by
        rw [← hAinvu, hdot_mulVec, v.2.2]⟩
      invFun := fun v => ⟨A.val.mulVec v.1, by
        rw [hdot_mulVec, v.2.1], by
        rw [← hAe0, hdot_mulVec, v.2.2]⟩
      left_inv := fun v => Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← SU33.val_mul, mul_inv_cancel, SU33.val_one, Matrix.one_mulVec])
      right_inv := fun v => Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← SU33.val_mul, inv_mul_cancel, SU33.val_one, Matrix.one_mulVec]) }
  rw [Fintype.card_congr e, card_PerpUnitVec_e0]

private lemma card_SU33 : Fintype.card SU33 = 6048 := by
  rw [Fintype.card_congr su33EquivFrames, Fintype.card_sigma]
  simp only [card_PerpUnitVec, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_UnitVec]

/-! ### 4. Conjugacy-invariant key and orbit-stabilizer machinery -/

private noncomputable def classKey (g : SU33) : ℕ × F9 × Bool :=
  (orderOf g, g.val.trace, decide ((g.val - 1) * (g.val - 1) = 0))

private lemma orderOf_conj_eq (x g : SU33) : orderOf (x * g * x⁻¹) = orderOf g := by
  have hpow : ∀ n : ℕ, (x * g * x⁻¹) ^ n = x * g ^ n * x⁻¹ := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih]; group
  rw [orderOf_eq_orderOf_iff]
  intro n
  rw [hpow n]
  constructor
  · intro h
    have h1 := congrArg (fun z => x⁻¹ * z * x) h
    simpa [mul_assoc] using h1
  · intro h; rw [h]; group

private lemma classKey_conj (x g : SU33) : classKey (x * g * x⁻¹) = classKey g := by
  unfold classKey
  refine Prod.ext (orderOf_conj_eq x g) (Prod.ext ?_ ?_)
  · simp only [SU33.val_mul, SU33.val_inv]
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc (conjT x.val),
      x.unit, one_mul]
  · rw [decide_eq_decide]
    have hsub : (x * g * x⁻¹).val - 1 = x.val * (g.val - 1) * conjT x.val := by
      simp only [SU33.val_mul, SU33.val_inv]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, x.mul_conjT]
    have hsq : ((x * g * x⁻¹).val - 1) * ((x * g * x⁻¹).val - 1) =
        x.val * ((g.val - 1) * (g.val - 1)) * conjT x.val := by
      rw [hsub]
      calc x.val * (g.val - 1) * conjT x.val * (x.val * (g.val - 1) * conjT x.val)
          = x.val * (g.val - 1) * (conjT x.val * x.val) * (g.val - 1) * conjT x.val := by
              simp only [Matrix.mul_assoc]
        _ = x.val * ((g.val - 1) * (g.val - 1)) * conjT x.val := by
              rw [x.unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsq]
    constructor
    · intro h0
      have h1 := congrArg (fun M => conjT x.val * M * x.val) h0
      simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
      calc (g.val - 1) * (g.val - 1)
          = (conjT x.val * x.val) * ((g.val - 1) * (g.val - 1)) * (conjT x.val * x.val) := by
              rw [x.unit, one_mul, Matrix.mul_one]
        _ = conjT x.val * (x.val * ((g.val - 1) * (g.val - 1)) * conjT x.val) * x.val := by
              simp only [Matrix.mul_assoc]
        _ = 0 := h1
    · intro h0; rw [h0, Matrix.mul_zero, Matrix.zero_mul]

private noncomputable def conjClassSet (g : SU33) : Finset SU33 :=
  Finset.univ.image (fun x : SU33 => x * g * x⁻¹)

private noncomputable def centralizerFinset (g : SU33) : Finset SU33 :=
  Finset.univ.filter (fun x : SU33 => x * g = g * x)

private lemma mem_conjClassSet_self (g : SU33) : g ∈ conjClassSet g :=
  Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩

private lemma classKey_of_mem_conjClassSet {g y : SU33} (hy : y ∈ conjClassSet g) :
    classKey y = classKey g := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
  exact classKey_conj x g

private lemma card_conjClass_mul_centralizer (g : SU33) :
    (conjClassSet g).card * (centralizerFinset g).card = 6048 := by
  classical
  have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct SU33) g
  have hcard : Fintype.card (ConjAct SU33) = 6048 := by
    rw [Fintype.card_congr ConjAct.ofConjAct.toEquiv, card_SU33]
  have horb : Fintype.card (MulAction.orbit (ConjAct SU33) g) = (conjClassSet g).card := by
    rw [← Set.toFinset_card]
    congr 1
    ext y
    simp only [Set.mem_toFinset, MulAction.mem_orbit_iff, conjClassSet, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨ConjAct.ofConjAct a, by simp [ConjAct.smul_def]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨ConjAct.toConjAct x, by simp [ConjAct.smul_def]⟩
  have hstab : Fintype.card (MulAction.stabilizer (ConjAct SU33) g) =
      (centralizerFinset g).card := by
    let e : MulAction.stabilizer (ConjAct SU33) g ≃ centralizerFinset g :=
      { toFun := fun a => ⟨ConjAct.ofConjAct a.1, by
          simp only [centralizerFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          have h := a.2
          rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def] at h
          exact eq_mul_inv_iff_mul_eq.mp h.symm |>.symm⟩
        invFun := fun x => ⟨ConjAct.toConjAct x.1, by
          rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def]
          have h := (Finset.mem_filter.mp x.2).2
          simp only [ConjAct.ofConjAct_toConjAct]
          exact mul_inv_eq_iff_eq_mul.mpr h⟩
        left_inv := fun a => Subtype.ext (ConjAct.toConjAct_ofConjAct a.1)
        right_inv := fun x => Subtype.ext (ConjAct.ofConjAct_toConjAct x.1) }
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [horb, hstab, hcard] at h1
  exact h1

private lemma card_conjClass_ge_of_centralizer_le {g : SU33} {c s : ℕ}
    (hcs : s * c = 6048) (hc : 0 < c) (hbd : (centralizerFinset g).card ≤ c) :
    s ≤ (conjClassSet g).card := by
  have hmul := card_conjClass_mul_centralizer g
  have hle : s * c ≤ (conjClassSet g).card * c := by
    calc s * c = 6048 := hcs
      _ = (conjClassSet g).card * (centralizerFinset g).card := hmul.symm
      _ ≤ (conjClassSet g).card * c := Nat.mul_le_mul_left _ hbd
  exact Nat.le_of_mul_le_mul_right hle hc

private lemma card_centralizer_le_of_inj {g : SU33} {α : Type*} [Fintype α]
    (f : {x : SU33 // x * g = g * x} → α) (hf : Function.Injective f) :
    (centralizerFinset g).card ≤ Fintype.card α := by
  have hle := Fintype.card_le_of_injective f hf
  have hcard : Fintype.card {x : SU33 // x * g = g * x} = (centralizerFinset g).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rwa [hcard] at hle

/-! ### 5. The 14 conjugacy class representatives and centralizer upper bounds -/

private def det3 (M : Matrix (Fin 3) (Fin 3) F9) : F9 :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private lemma det3_eq (M : Matrix (Fin 3) (Fin 3) F9) : M.det = det3 M := by
  rw [Matrix.det_fin_three]; unfold det3; ring

private def mkSU (M : Matrix (Fin 3) (Fin 3) F9)
    (h1 : conjT M * M = 1 := by decide) (h2 : det3 M = 1 := by decide) : SU33 :=
  ⟨M, h1, (det3_eq M).trans h2⟩

private def f9 (a b : ZMod 3) : F9 := ⟨a, b⟩

private def g1 : SU33 := 1
private def g2 : SU33 := mkSU ![![f9 1 0, 0, 0], ![0, f9 2 0, 0], ![0, 0, f9 2 0]]
private def g3 : SU33 := mkSU ![![0, f9 1 0, 0], ![0, 0, f9 1 0], ![f9 1 0, 0, 0]]
private def g4 : SU33 := mkSU ![![f9 1 0, 0, 0], ![0, f9 1 1, f9 1 1], ![0, f9 2 1, f9 1 2]]
private def g5 : SU33 := mkSU ![![f9 2 0, 0, 0], ![0, f9 0 2, 0], ![0, 0, f9 0 2]]
private def g6 : SU33 := mkSU ![![f9 2 0, 0, 0], ![0, f9 0 1, 0], ![0, 0, f9 0 1]]
private def g7 : SU33 := mkSU ![![f9 0 1, 0, 0], ![0, f9 0 2, 0], ![0, 0, f9 1 0]]
private def g8 : SU33 := mkSU ![![f9 2 1, f9 2 1, 0], ![f9 1 1, f9 2 2, 0], ![0, 0, f9 1 0]]
private def g9 : SU33 := mkSU ![![0, f9 1 1, f9 1 1], ![0, f9 1 1, f9 2 2], ![f9 0 1, 0, 0]]
private def g10 : SU33 := mkSU ![![0, f9 1 1, f9 2 1], ![0, f9 1 2, f9 2 2], ![f9 0 1, 0, 0]]
private def g11 : SU33 := mkSU ![![0, f9 1 0, 0], ![f9 0 1, 0, 0], ![0, 0, f9 0 1]]
private def g12 : SU33 := mkSU ![![0, f9 2 0, 0], ![f9 0 1, 0, 0], ![0, 0, f9 0 2]]
private def g13 : SU33 := mkSU ![![f9 1 2, f9 1 2, 0], ![f9 1 1, f9 2 2, 0], ![0, 0, f9 2 0]]
private def g14 : SU33 := mkSU ![![f9 1 1, f9 1 2, 0], ![f9 1 1, f9 2 1, 0], ![0, 0, f9 2 0]]

private lemma orderOf_eq_of_checks (g : SU33) (n : ℕ) (hn : 0 < n)
    (hpow : g.val ^ n = 1) (hne : ∀ k : Fin n, 0 < k.1 → g.val ^ k.1 ≠ 1) :
    orderOf g = n := by
  have hdvd : orderOf g ∣ n :=
    orderOf_dvd_of_pow_eq_one (SU33.ext' (by rw [SU33.val_pow, hpow, SU33.val_one]))
  have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd hn
  have hle : orderOf g ≤ n := Nat.le_of_dvd hn hdvd
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exfalso
    apply hne ⟨orderOf g, hlt⟩ hpos
    have h1 : (g ^ orderOf g).val = (1 : SU33).val := congrArg SU33.val (pow_orderOf_eq_one g)
    simpa only [SU33.val_pow, SU33.val_one] using h1

private lemma ord_g1 : orderOf g1 = 1 := orderOf_one
private lemma ord_g2 : orderOf g2 = 2 := orderOf_eq_of_checks g2 2 (by omega) (by decide) (by decide)
private lemma ord_g3 : orderOf g3 = 3 := orderOf_eq_of_checks g3 3 (by omega) (by decide) (by decide)
private lemma ord_g4 : orderOf g4 = 3 := orderOf_eq_of_checks g4 3 (by omega) (by decide) (by decide)
private lemma ord_g5 : orderOf g5 = 4 := orderOf_eq_of_checks g5 4 (by omega) (by decide) (by decide)
private lemma ord_g6 : orderOf g6 = 4 := orderOf_eq_of_checks g6 4 (by omega) (by decide) (by decide)
private lemma ord_g7 : orderOf g7 = 4 := orderOf_eq_of_checks g7 4 (by omega) (by decide) (by decide)
private lemma ord_g8 : orderOf g8 = 6 := orderOf_eq_of_checks g8 6 (by omega) (by decide) (by decide)
private lemma ord_g9 : orderOf g9 = 7 := orderOf_eq_of_checks g9 7 (by omega) (by decide) (by decide)
private lemma ord_g10 : orderOf g10 = 7 := orderOf_eq_of_checks g10 7 (by omega) (by decide) (by decide)
private lemma ord_g11 : orderOf g11 = 8 := orderOf_eq_of_checks g11 8 (by omega) (by decide) (by decide)
private lemma ord_g12 : orderOf g12 = 8 := orderOf_eq_of_checks g12 8 (by omega) (by decide) (by decide)
private lemma ord_g13 : orderOf g13 = 12 := orderOf_eq_of_checks g13 12 (by omega) (by decide) (by decide)
private lemma ord_g14 : orderOf g14 = 12 := orderOf_eq_of_checks g14 12 (by omega) (by decide) (by decide)

/-! #### 5a. Centralizers of `g2, g5, g6` (`diag(a, b, b)` with `a ≠ b`, `|C_G| ≤ 96`) -/

private lemma card_centralizer_diag_abb_le (g : SU33) (a b : F9) (hab : a ≠ b)
    (hg : g.val = ![![a, 0, 0], ![0, b, 0], ![0, 0, b]]) :
    (centralizerFinset g).card ≤ 96 := by
  have hcol0 : ∀ x : SU33, x * g = g * x →
      x.val 1 0 = 0 ∧ x.val 2 0 = 0 ∧ x.val 0 1 = 0 ∧ x.val 0 2 = 0 := by
    intro x hx
    have hM : x.val * g.val = g.val * x.val := congrArg SU33.val hx
    have e10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 0) hM
    have e20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 2 0) hM
    have e01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 1) hM
    have e02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 2) hM
    rw [Matrix.mul_apply, Matrix.mul_apply] at e10 e20 e01 e02
    simp only [Fin.sum_univ_three, Fin.isValue, hg, vec3_0, vec3_1, vec3_2,
      mul_zero, zero_mul, add_zero, zero_add] at e10 e20 e01 e02
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (a - b) * x.val 1 0 = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_left hab'
    · have : (a - b) * x.val 2 0 = 0 := by linear_combination e20
      exact (mul_eq_zero.mp this).resolve_left hab'
    · have : (b - a) * x.val 0 1 = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_left hba
    · have : (b - a) * x.val 0 2 = 0 := by linear_combination e02
      exact (mul_eq_zero.mp this).resolve_left hba
  let f : {x : SU33 // x * g = g * x} → Mu4 × PerpUnitVec e0 := fun x =>
    have h0 := hcol0 x.1 x.2
    have hU := x.1.unit
    have hU00 : (conjT x.1.val * x.1.val) 0 0 = 1 := by rw [hU]; rfl
    have hU11 : (conjT x.1.val * x.1.val) 1 1 = 1 := by rw [hU]; rfl
    have hnorm0 : (x.1.val 0 0).norm = 1 := by
      simp only [conjT, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, h0.1, h0.2.1,
        F9.conj_zero, zero_mul, add_zero] at hU00
      rw [F9.conj_mul_self] at hU00
      exact congrArg F9.re hU00
    have hcol1_unit : hdot (fun i => x.1.val i 1) (fun i => x.1.val i 1) = 1 := by
      simpa [hdot, conjT, Matrix.mul_apply, Fin.sum_univ_three] using hU11
    have hcol1_perp : hdot e0.1 (fun i => x.1.val i 1) = 0 := by
      simp [e0, hdot, h0.2.2.1, F9.conj_one, F9.conj_zero]
    (⟨x.1.val 0 0, hnorm0⟩, ⟨fun i => x.1.val i 1, hcol1_unit, hcol1_perp⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    have h00 : x.1.val 0 0 = y.1.val 0 0 := congrArg (fun p => p.1.1) hxy
    have hcol1 : (fun i => x.1.val i 1) = (fun i => y.1.val i 1) := congrArg (fun p => p.2.1) hxy
    have hx0 := hcol0 x.1 x.2
    have hy0 := hcol0 y.1 y.2
    have hcol0_eq : (fun i => x.1.val i 0) = (fun i => y.1.val i 0) := by
      funext i; fin_cases i
      · exact h00
      · change x.1.val 1 0 = y.1.val 1 0; rw [hx0.1, hy0.1]
      · change x.1.val 2 0 = y.1.val 2 0; rw [hx0.2.1, hy0.2.1]
    apply Subtype.ext; apply SU33.ext'; ext i j
    fin_cases j
    · exact congrFun hcol0_eq i
    · exact congrFun hcol1 i
    · change (fun r => x.1.val r 2) i = (fun r => y.1.val r 2) i
      rw [su33_col2_unique x.1, su33_col2_unique y.1, hcol0_eq, hcol1]
  have hbd := card_centralizer_le_of_inj f hf
  rw [Fintype.card_prod, card_Mu4, card_PerpUnitVec_e0] at hbd
  exact hbd

private lemma cent_g2 : (centralizerFinset g2).card ≤ 96 :=
  card_centralizer_diag_abb_le g2 (f9 1 0) (f9 2 0) (by decide) rfl
private lemma cent_g5 : (centralizerFinset g5).card ≤ 96 :=
  card_centralizer_diag_abb_le g5 (f9 2 0) (f9 0 2) (by decide) rfl
private lemma cent_g6 : (centralizerFinset g6).card ≤ 96 :=
  card_centralizer_diag_abb_le g6 (f9 2 0) (f9 0 1) (by decide) rfl

/-! #### 5b. Centralizer of `g7 = diag(i, -i, 1)` (`|C_G| ≤ 16`) -/

private lemma cent_g7 : (centralizerFinset g7).card ≤ 16 := by
  have hdiag : ∀ x : SU33, x * g7 = g7 * x →
      x.val 0 1 = 0 ∧ x.val 0 2 = 0 ∧ x.val 1 0 = 0 ∧
      x.val 1 2 = 0 ∧ x.val 2 0 = 0 ∧ x.val 2 1 = 0 := by
    intro x hx
    have hM : x.val * g7.val = g7.val * x.val := congrArg SU33.val hx
    have e01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 1) hM
    have e02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 2) hM
    have e10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 0) hM
    have e12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 2) hM
    have e20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 2 0) hM
    have e21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 2 1) hM
    rw [Matrix.mul_apply, Matrix.mul_apply] at e01 e02 e10 e12 e20 e21
    simp only [Fin.sum_univ_three, Fin.isValue, g7, mkSU, vec3_0, vec3_1, vec3_2,
      mul_zero, zero_mul, add_zero, zero_add] at e01 e02 e10 e12 e20 e21
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp (show (f9 0 2 - f9 0 1) * x.val 0 1 = 0 by linear_combination e01)).resolve_left (by decide)
    · exact (mul_eq_zero.mp (show (f9 1 0 - f9 0 1) * x.val 0 2 = 0 by linear_combination e02)).resolve_left (by decide)
    · exact (mul_eq_zero.mp (show (f9 0 1 - f9 0 2) * x.val 1 0 = 0 by linear_combination e10)).resolve_left (by decide)
    · exact (mul_eq_zero.mp (show (f9 1 0 - f9 0 2) * x.val 1 2 = 0 by linear_combination e12)).resolve_left (by decide)
    · exact (mul_eq_zero.mp (show (f9 0 1 - f9 1 0) * x.val 2 0 = 0 by linear_combination e20)).resolve_left (by decide)
    · exact (mul_eq_zero.mp (show (f9 0 2 - f9 1 0) * x.val 2 1 = 0 by linear_combination e21)).resolve_left (by decide)
  let f : {x : SU33 // x * g7 = g7 * x} → Mu4 × Mu4 := fun x =>
    have hd := hdiag x.1 x.2
    have hU := x.1.unit
    have hU00 : (conjT x.1.val * x.1.val) 0 0 = 1 := by rw [hU]; rfl
    have hU11 : (conjT x.1.val * x.1.val) 1 1 = 1 := by rw [hU]; rfl
    have hn0 : (x.1.val 0 0).norm = 1 := by
      simp only [conjT, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
        hd.2.2.1, hd.2.2.2.2.1, F9.conj_zero, zero_mul, add_zero] at hU00
      rw [F9.conj_mul_self] at hU00
      exact congrArg F9.re hU00
    have hn1 : (x.1.val 1 1).norm = 1 := by
      simp only [conjT, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
        hd.1, hd.2.2.2.2.2, F9.conj_zero, zero_mul, add_zero, zero_add] at hU11
      rw [F9.conj_mul_self] at hU11
      exact congrArg F9.re hU11
    (⟨x.1.val 0 0, hn0⟩, ⟨x.1.val 1 1, hn1⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    have h00 : x.1.val 0 0 = y.1.val 0 0 := congrArg (fun p => p.1.1) hxy
    have h11 : x.1.val 1 1 = y.1.val 1 1 := congrArg (fun p => p.2.1) hxy
    have hdx := hdiag x.1 x.2
    have hdy := hdiag y.1 y.2
    have hdetx : x.1.val 0 0 * x.1.val 1 1 * x.1.val 2 2 = 1 := by
      have h := x.1.det_eq
      rw [Matrix.det_fin_three, hdx.1, hdx.2.1, hdx.2.2.1, hdx.2.2.2.1, hdx.2.2.2.2.1,
        hdx.2.2.2.2.2] at h
      linear_combination h
    have hdety : y.1.val 0 0 * y.1.val 1 1 * y.1.val 2 2 = 1 := by
      have h := y.1.det_eq
      rw [Matrix.det_fin_three, hdy.1, hdy.2.1, hdy.2.2.1, hdy.2.2.2.1, hdy.2.2.2.2.1,
        hdy.2.2.2.2.2] at h
      linear_combination h
    have hne : x.1.val 0 0 * x.1.val 1 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdetx; exact zero_ne_one hdetx
    have h22 : x.1.val 2 2 = y.1.val 2 2 := by
      apply mul_left_cancel₀ hne
      rw [← h00, ← h11] at hdety
      rw [hdetx, hdety]
    apply Subtype.ext; apply SU33.ext'; ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · change x.1.val 0 1 = y.1.val 0 1; rw [hdx.1, hdy.1]
    · change x.1.val 0 2 = y.1.val 0 2; rw [hdx.2.1, hdy.2.1]
    · change x.1.val 1 0 = y.1.val 1 0; rw [hdx.2.2.1, hdy.2.2.1]
    · exact h11
    · change x.1.val 1 2 = y.1.val 1 2; rw [hdx.2.2.2.1, hdy.2.2.2.1]
    · change x.1.val 2 0 = y.1.val 2 0; rw [hdx.2.2.2.2.1, hdy.2.2.2.2.1]
    · change x.1.val 2 1 = y.1.val 2 1; rw [hdx.2.2.2.2.2, hdy.2.2.2.2.2]
    · exact h22
  have hbd := card_centralizer_le_of_inj f hf
  rw [Fintype.card_prod, card_Mu4] at hbd
  exact hbd

/-! #### 5c. Centralizer of `g3` (3-cycle permutation, circulant matrices, `|C_G| ≤ 9`) -/

private def circMat (a b : F9) : Matrix (Fin 3) (Fin 3) F9 :=
  let c := 1 - a - b
  ![![a, b, c], ![c, a, b], ![b, c, a]]

private lemma cent_g3 : (centralizerFinset g3).card ≤ 9 := by
  have hcirc : ∀ x : SU33, x * g3 = g3 * x → x.val = circMat (x.val 0 0) (x.val 0 1) := by
    intro x hx
    have hM : x.val * g3.val = g3.val * x.val := congrArg SU33.val hx
    have h1 : f9 1 0 = 1 := rfl
    have h11 : x.val 1 1 = x.val 0 0 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 1) hM
      rw [Matrix.mul_apply, Matrix.mul_apply] at e
      simp only [Fin.sum_univ_three, Fin.isValue, g3, mkSU, vec3_0, vec3_1, vec3_2,
        mul_zero, zero_mul, add_zero, zero_add, h1, mul_one, one_mul] at e
      exact e.symm
    have h22 : x.val 2 2 = x.val 0 0 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 2) hM
      rw [Matrix.mul_apply, Matrix.mul_apply] at e
      simp only [Fin.sum_univ_three, Fin.isValue, g3, mkSU, vec3_0, vec3_1, vec3_2,
        mul_zero, zero_mul, add_zero, zero_add, h1, mul_one, one_mul] at e
      rw [← h11]; exact e.symm
    have h12 : x.val 1 2 = x.val 0 1 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 2) hM
      rw [Matrix.mul_apply, Matrix.mul_apply] at e
      simp only [Fin.sum_univ_three, Fin.isValue, g3, mkSU, vec3_0, vec3_1, vec3_2,
        mul_zero, zero_mul, add_zero, zero_add, h1, mul_one, one_mul] at e
      exact e.symm
    have h20 : x.val 2 0 = x.val 0 1 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 0) hM
      rw [Matrix.mul_apply, Matrix.mul_apply] at e
      simp only [Fin.sum_univ_three, Fin.isValue, g3, mkSU, vec3_0, vec3_1, vec3_2,
        mul_zero, zero_mul, add_zero, zero_add, h1, mul_one, one_mul] at e
      rw [← h12]; exact e.symm
    have h10 : x.val 1 0 = x.val 0 2 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 0) hM
      rw [Matrix.mul_apply, Matrix.mul_apply] at e
      simp only [Fin.sum_univ_three, Fin.isValue, g3, mkSU, vec3_0, vec3_1, vec3_2,
        mul_zero, zero_mul, add_zero, zero_add, h1, mul_one, one_mul] at e
      exact e.symm
    have h21 : x.val 2 1 = x.val 0 2 := by
      have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 1) hM
      rw [Matrix.mul_apply, Matrix.mul_apply] at e
      simp only [Fin.sum_univ_three, Fin.isValue, g3, mkSU, vec3_0, vec3_1, vec3_2,
        mul_zero, zero_mul, add_zero, zero_add, h1, mul_one, one_mul] at e
      rw [← h10]; exact e.symm
    have hdet := x.det_eq
    rw [Matrix.det_fin_three, h11, h22, h12, h20, h10, h21] at hdet
    have hcube : (x.val 0 0 + x.val 0 1 + x.val 0 2) ^ 3 = 1 := by
      have h3 := F9.three_eq_zero
      linear_combination hdet +
        (x.val 0 0 ^ 2 * x.val 0 1 + x.val 0 0 * x.val 0 1 ^ 2 +
         x.val 0 0 ^ 2 * x.val 0 2 + x.val 0 0 * x.val 0 2 ^ 2 +
         x.val 0 1 ^ 2 * x.val 0 2 + x.val 0 1 * x.val 0 2 ^ 2 +
         3 * x.val 0 0 * x.val 0 1 * x.val 0 2) * h3
    have hsum : x.val 0 0 + x.val 0 1 + x.val 0 2 = 1 := (F9.pow_three_eq_one_iff _).mp hcube
    have hc : x.val 0 2 = 1 - x.val 0 0 - x.val 0 1 := by linear_combination hsum
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circMat, h11, h22, h12, h20, h10, h21, hc]
  let S := {p : F9 × F9 // conjT (circMat p.1 p.2) * circMat p.1 p.2 = 1}
  let f : {x : SU33 // x * g3 = g3 * x} → S := fun x =>
    ⟨(x.1.val 0 0, x.1.val 0 1), by rw [← hcirc x.1 x.2]; exact x.1.unit⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : x.1.val 0 0 = y.1.val 0 0 := congrArg (fun p => p.1.1) hxy
    have h2 : x.1.val 0 1 = y.1.val 0 1 := congrArg (fun p => p.1.2) hxy
    apply Subtype.ext; apply SU33.ext'
    rw [hcirc x.1 x.2, hcirc y.1 y.2, h1, h2]
  have hbd := card_centralizer_le_of_inj f hf
  have hcardS : Fintype.card S = 9 := by decide
  omega

/-! #### 5d. Centralizer of `g4` (root transvection, `|C_G| ≤ 108`) -/

private lemma cent_g4 : (centralizerFinset g4).card ≤ 108 := by
  let w1 : F9 := f9 1 1
  let w1c : F9 := f9 1 2
  let wi : F9 := f9 0 1
  have hparam : ∀ x : SU33, x * g4 = g4 * x →
      let lam := x.val 1 1 + w1 * x.val 1 2
      let u := x.val 2 0
      let c := x.val 1 2
      let z := c * lam.conj * w1
      lam.norm = 1 ∧
      x.val 0 0 = lam.conj * lam.conj ∧
      x.val 0 1 = -(w1 * (-(lam.conj * u.conj))) ∧
      x.val 0 2 = -(lam.conj * u.conj) ∧
      x.val 1 0 = -(w1c * u) ∧
      x.val 1 1 = lam - w1 * c ∧
      x.val 2 1 = wi * c ∧
      x.val 2 2 = lam + w1 * c ∧
      z.re = u.norm := by
    intro x hx
    have hM : x.val * g4.val = g4.val * x.val := congrArg SU33.val hx
    have e01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 1) hM
    have e10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 0) hM
    have e11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 1) hM
    have e12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 2) hM
    rw [Matrix.mul_apply, Matrix.mul_apply] at e01 e10 e11 e12
    simp only [Fin.sum_univ_three, Fin.isValue, g4, mkSU, vec3_0, vec3_1, vec3_2,
      mul_zero, zero_mul, add_zero, zero_add] at e01 e10 e11 e12
    have h01 : x.val 0 1 = -(w1 * x.val 0 2) := by
      have hc1 : f9 1 1 - f9 1 0 = wi := rfl
      have hc2 : f9 2 1 = wi * w1 := rfl
      have h1 : wi * (x.val 0 1 + w1 * x.val 0 2) = 0 := by
        linear_combination e01 - x.val 0 1 * hc1 - x.val 0 2 * hc2
      have h2 := (mul_eq_zero.mp h1).resolve_left (by decide : wi ≠ 0)
      linear_combination h2
    have h10 : x.val 1 0 = -(w1c * x.val 2 0) := by
      have hc1 : f9 1 1 - f9 1 0 = wi := rfl
      have hc2 : f9 1 1 = wi * w1c := rfl
      have h1 : wi * (x.val 1 0 + w1c * x.val 2 0) = 0 := by
        linear_combination -e10 - x.val 1 0 * hc1 - x.val 2 0 * hc2
      have h2 := (mul_eq_zero.mp h1).resolve_left (by decide : wi ≠ 0)
      linear_combination h2
    have h21 : x.val 2 1 = wi * x.val 1 2 := by
      have hc1 : f9 1 1 = w1 := rfl
      have hc2 : f9 2 1 = w1 * wi := rfl
      have h1 : w1 * (x.val 2 1 - wi * x.val 1 2) = 0 := by
        linear_combination -e11 - (x.val 2 1 - x.val 1 1 + x.val 1 1) * hc1 + x.val 1 2 * hc2
      have h2 := (mul_eq_zero.mp h1).resolve_left (by decide : w1 ≠ 0)
      linear_combination h2
    have h22 : x.val 2 2 = x.val 1 1 + (f9 2 2) * x.val 1 2 := by
      have hc1 : f9 1 1 = w1 := rfl
      have hc2 : f9 1 2 - f9 1 1 = w1 * f9 2 2 := rfl
      have h1 : w1 * (x.val 2 2 - x.val 1 1 - f9 2 2 * x.val 1 2) = 0 := by
        linear_combination -e12 - (x.val 2 2 - x.val 1 1) * hc1 + x.val 1 2 * hc2
      have h2 := (mul_eq_zero.mp h1).resolve_left (by decide : w1 ≠ 0)
      linear_combination h2
    set lam := x.val 1 1 + w1 * x.val 1 2
    set u := x.val 2 0
    set c := x.val 1 2
    set a := x.val 0 0
    set b := x.val 0 2
    have h11_eq : x.val 1 1 = lam - w1 * c := by ring
    have h22_eq : x.val 2 2 = lam + w1 * c := by
      have hc : f9 2 2 = w1 + w1 := rfl
      rw [h22, h11_eq, hc]; ring
    have hU := x.unit
    have u00 : (conjT x.val * x.val) 0 0 = 1 := by rw [hU]; rfl
    have u02 : (conjT x.val * x.val) 0 2 = 0 := by rw [hU]; rfl
    have u11 : (conjT x.val * x.val) 1 1 = 1 := by rw [hU]; rfl
    have u22 : (conjT x.val * x.val) 2 2 = 1 := by rw [hU]; rfl
    simp only [conjT, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      h01, h10, h11_eq, h21, h22_eq] at u00 u02 u11 u22
    have hdet := x.det_eq
    rw [Matrix.det_fin_three, h01, h10, h11_eq, h21, h22_eq] at hdet
    have hw1_norm : w1.conj * w1 = -1 := rfl
    have hw1c_norm : w1c.conj * w1c = -1 := rfl
    have hwi_norm : wi.conj * wi = 1 := rfl
    have hw1_sq : w1 * w1 = -wi := rfl
    have hw1_w1c : w1 * w1c = -1 := rfl
    have hw1c_wi : w1c * wi = w1 := rfl
    have hw1c_conj : w1c.conj = w1 := rfl
    have ha_norm : a.norm = 1 := by
      have h1 : a.conj * a = 1 := by
        simp only [F9.conj_neg, F9.conj_mul] at u00
        linear_combination u00 - u.conj * u * hw1c_norm
      rw [F9.conj_mul_self] at h1
      exact congrArg F9.re h1
    have ha_mul : a * a.conj = 1 := F9.mul_conj_of_norm_one a ha_norm
    have hdet_eq : a * lam * lam = 1 := by
      have h_id : a * (lam - w1 * c) * (lam + w1 * c) - a * c * (wi * c) -
          -(w1 * b) * -(w1c * u) * (lam + w1 * c) + -(w1 * b) * c * u +
          b * -(w1c * u) * (wi * c) - b * (lam - w1 * c) * u = a * lam * lam := by
        linear_combination -(a * c ^ 2) * hw1_sq - (b * u * lam + b * u * c * w1) * hw1_w1c -
          (b * u * c) * hw1c_wi
      exact h_id.symm.trans hdet
    have hlam_norm : lam.norm = 1 := by
      simp only [F9.conj_neg, F9.conj_add, F9.conj_sub, F9.conj_mul] at u11 u22
      have h2 : (2 : F9) * (lam.conj * lam) = 2 := by
        linear_combination u11 + u22 - (b.conj * b + 2 * (c.conj * c)) * hw1_norm -
          (c.conj * c) * hwi_norm
      have h3 : (3 : F9) = 0 := F9.three_eq_zero
      have h1 : lam.conj * lam = 1 := by
        linear_combination 2 * h2 - (lam.conj * lam - 1) * h3
      rw [F9.conj_mul_self] at h1
      exact congrArg F9.re h1
    have hlam_mul : lam * lam.conj = 1 := F9.mul_conj_of_norm_one lam hlam_norm
    have ha_eq : a = lam.conj * lam.conj := by
      calc a = (a * lam * lam) * (lam.conj * lam.conj) := by
            rw [show a * lam * lam * (lam.conj * lam.conj) = a * (lam * lam.conj) * (lam * lam.conj) by ring,
                hlam_mul]; ring
        _ = lam.conj * lam.conj := by rw [hdet_eq, one_mul]
    have hu02_simp : a.conj * b + u.conj * lam = 0 := by
      simp only [F9.conj_neg, F9.conj_mul] at u02
      linear_combination u02 + (u.conj * c) * hw1c_conj
    have hb_eq : b = -(lam.conj * u.conj) := by
      calc b = a * (a.conj * b) := by rw [← mul_assoc, ha_mul, one_mul]
        _ = a * (-(u.conj * lam)) := by
            rw [eq_neg_of_add_eq_zero_left hu02_simp]
        _ = -(lam.conj * (lam * lam.conj) * u.conj) := by rw [ha_eq]; ring
        _ = -(lam.conj * u.conj) := by rw [hlam_mul]; ring
    have hz_re : (c * lam.conj * w1).re = u.norm := by
      have hu22' : b.conj * b + c.conj * c + (lam + w1 * c).conj * (lam + w1 * c) = 1 := u22
      rw [hb_eq] at hu22'
      simp only [F9.conj_neg, F9.conj_add, F9.conj_mul, F9.conj_conj] at hu22'
      have hlm : lam.conj * lam = 1 := by rw [mul_comm]; exact hlam_mul
      have hsum : u.conj * u + (c * lam.conj * w1) + (c * lam.conj * w1).conj = 0 := by
        simp only [F9.conj_mul, F9.conj_conj]
        linear_combination hu22' - (u.conj * u + 1) * hlm - (c.conj * c) * hw1_norm
      have hre := congrArg F9.re hsum
      rw [F9.conj_mul_self] at hre
      simp only [F9.add_re, F9.conj_re, F9.zero_re] at hre
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination -hre + (c * lam.conj * w1).re * h3
    refine ⟨hlam_norm, ha_eq, ?_, hb_eq, h10, h11_eq, h21, h22_eq, hz_re⟩
    rw [h01, hb_eq]
  let f : {x : SU33 // x * g4 = g4 * x} → Mu4 × F9 × ZMod 3 := fun x =>
    let lam := x.1.val 1 1 + w1 * x.1.val 1 2
    let z := x.1.val 1 2 * lam.conj * w1
    (⟨lam, (hparam x.1 x.2).1⟩, x.1.val 2 0, z.im)
  have hf : Function.Injective f := by
    intro x y hxy
    have hpx := hparam x.1 x.2
    have hpy := hparam y.1 y.2
    dsimp only at hpx hpy
    set lx := x.1.val 1 1 + w1 * x.1.val 1 2
    set ly := y.1.val 1 1 + w1 * y.1.val 1 2
    have hl : lx = ly := congrArg (fun p => p.1.1) hxy
    have hu : x.1.val 2 0 = y.1.val 2 0 := congrArg (fun p => p.2.1) hxy
    have hzim : (x.1.val 1 2 * lx.conj * w1).im = (y.1.val 1 2 * ly.conj * w1).im :=
      congrArg (fun p => p.2.2) hxy
    have hzre : (x.1.val 1 2 * lx.conj * w1).re = (y.1.val 1 2 * ly.conj * w1).re := by
      rw [hpx.2.2.2.2.2.2.2.2, hpy.2.2.2.2.2.2.2.2, hu]
    have hz : x.1.val 1 2 * lx.conj * w1 = y.1.val 1 2 * ly.conj * w1 := F9.ext' hzre hzim
    rw [← hl] at hz
    have hc : x.1.val 1 2 = y.1.val 1 2 := by
      have hw1 : w1 ≠ 0 := by decide
      have hlx : lx.conj ≠ 0 := by
        intro h0
        have := F9.mul_conj_of_norm_one lx hpx.1
        rw [h0, mul_zero] at this
        exact zero_ne_one this
      exact mul_right_cancel₀ hlx (mul_right_cancel₀ hw1 hz)
    apply Subtype.ext; apply SU33.ext'; ext i j
    fin_cases i <;> fin_cases j
    · change x.1.val 0 0 = y.1.val 0 0; rw [hpx.2.1, hpy.2.1, hl]
    · change x.1.val 0 1 = y.1.val 0 1; rw [hpx.2.2.1, hpy.2.2.1, hl, hu]
    · change x.1.val 0 2 = y.1.val 0 2; rw [hpx.2.2.2.1, hpy.2.2.2.1, hl, hu]
    · change x.1.val 1 0 = y.1.val 1 0; rw [hpx.2.2.2.2.1, hpy.2.2.2.2.1, hu]
    · change x.1.val 1 1 = y.1.val 1 1; rw [hpx.2.2.2.2.2.1, hpy.2.2.2.2.2.1, hl, hc]
    · exact hc
    · exact hu
    · change x.1.val 2 1 = y.1.val 2 1; rw [hpx.2.2.2.2.2.2.1, hpy.2.2.2.2.2.2.1, hc]
    · change x.1.val 2 2 = y.1.val 2 2; rw [hpx.2.2.2.2.2.2.2.1, hpy.2.2.2.2.2.2.2.1, hl, hc]
  have hbd := card_centralizer_le_of_inj f hf
  rw [Fintype.card_prod, Fintype.card_prod, card_Mu4, F9.card_eq, ZMod.card] at hbd
  exact hbd

/-! #### 5e. Unified centralizer bound for the five `2×2 ⊕ 1×1` classes `g8, g11, g12, g13, g14` -/

private def block21Mat (a00 a01 a10 a11 : F9) (x00 x01 : F9) : Matrix (Fin 3) (Fin 3) F9 :=
  let x10 := a01⁻¹ * a10 * x01
  let x11 := x00 + a01⁻¹ * (a11 - a00) * x01
  let d := x00 * x11 - x01 * x10
  ![![x00, x01, 0], ![x10, x11, 0], ![0, 0, d⁻¹]]

private lemma card_centralizer_block21_le (g : SU33) (a00 a01 a10 a11 d : F9)
    (hg : g.val = ![![a00, a01, 0], ![a10, a11, 0], ![0, 0, d]])
    (ha01 : a01 ≠ 0)
    (hdet : (a00 - d) * (a11 - d) - a01 * a10 ≠ 0) :
    (centralizerFinset g).card ≤
      Fintype.card {p : F9 × F9 //
        let x00 := p.1; let x01 := p.2
        let x10 := a01⁻¹ * a10 * x01
        let x11 := x00 + a01⁻¹ * (a11 - a00) * x01
        let detB := x00 * x11 - x01 * x10
        detB.norm = 1 ∧
        x00.norm + x10.norm = 1 ∧
        x01.norm + x11.norm = 1 ∧
        x00.conj * x01 + x10.conj * x11 = 0} := by
  have hform : ∀ x : SU33, x * g = g * x →
      x.val = block21Mat a00 a01 a10 a11 (x.val 0 0) (x.val 0 1) := by
    intro x hx
    have hM : x.val * g.val = g.val * x.val := congrArg SU33.val hx
    have e02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 2) hM
    have e12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 1 2) hM
    have e20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 2 0) hM
    have e21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 2 1) hM
    have e00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 0) hM
    have e01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) F9 => M 0 1) hM
    rw [Matrix.mul_apply, Matrix.mul_apply] at e02 e12 e20 e21 e00 e01
    simp only [Fin.sum_univ_three, Fin.isValue, hg, vec3_0, vec3_1, vec3_2,
      mul_zero, zero_mul, add_zero, zero_add] at e02 e12 e20 e21 e00 e01
    have h02 : x.val 0 2 = 0 := by
      have hlin : ((a00 - d) * (a11 - d) - a01 * a10) * x.val 0 2 = 0 := by
        linear_combination -(a11 - d) * e02 + a01 * e12
      exact (mul_eq_zero.mp hlin).resolve_left hdet
    have h12 : x.val 1 2 = 0 := by
      have hlin : ((a00 - d) * (a11 - d) - a01 * a10) * x.val 1 2 = 0 := by
        linear_combination a10 * e02 - (a00 - d) * e12
      exact (mul_eq_zero.mp hlin).resolve_left hdet
    have h20 : x.val 2 0 = 0 := by
      have hlin : ((a00 - d) * (a11 - d) - a01 * a10) * x.val 2 0 = 0 := by
        linear_combination (a11 - d) * e20 - a10 * e21
      exact (mul_eq_zero.mp hlin).resolve_left hdet
    have h21 : x.val 2 1 = 0 := by
      have hlin : ((a00 - d) * (a11 - d) - a01 * a10) * x.val 2 1 = 0 := by
        linear_combination -a01 * e20 + (a00 - d) * e21
      exact (mul_eq_zero.mp hlin).resolve_left hdet
    have h10 : x.val 1 0 = a01⁻¹ * a10 * x.val 0 1 := by
      have h1 : a01 * x.val 1 0 = a10 * x.val 0 1 := by linear_combination -e00
      calc x.val 1 0 = a01⁻¹ * (a01 * x.val 1 0) := by rw [← mul_assoc, inv_mul_cancel₀ ha01, one_mul]
        _ = a01⁻¹ * (a10 * x.val 0 1) := by rw [h1]
        _ = a01⁻¹ * a10 * x.val 0 1 := by ring
    have h11 : x.val 1 1 = x.val 0 0 + a01⁻¹ * (a11 - a00) * x.val 0 1 := by
      have h1 : a01 * (x.val 1 1 - x.val 0 0) = (a11 - a00) * x.val 0 1 := by linear_combination -e01
      have h2 : x.val 1 1 - x.val 0 0 = a01⁻¹ * (a11 - a00) * x.val 0 1 := by
        calc x.val 1 1 - x.val 0 0
            = a01⁻¹ * (a01 * (x.val 1 1 - x.val 0 0)) := by
                rw [← mul_assoc, inv_mul_cancel₀ ha01, one_mul]
          _ = a01⁻¹ * ((a11 - a00) * x.val 0 1) := by rw [h1]
          _ = a01⁻¹ * (a11 - a00) * x.val 0 1 := by ring
      linear_combination h2
    have hdetx := x.det_eq
    rw [Matrix.det_fin_three, h02, h12, h20, h21] at hdetx
    have hdetB : (x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0) * x.val 2 2 = 1 := by
      linear_combination hdetx
    have hdetB_ne : x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdetB; exact zero_ne_one hdetB
    have h22 : x.val 2 2 = (x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0)⁻¹ := by
      apply mul_left_cancel₀ hdetB_ne
      rw [hdetB, mul_inv_cancel₀ hdetB_ne]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block21Mat, h02, h12, h20, h21, h10, h11, h22]
  let S := {p : F9 × F9 //
    let x00 := p.1; let x01 := p.2
    let x10 := a01⁻¹ * a10 * x01
    let x11 := x00 + a01⁻¹ * (a11 - a00) * x01
    let detB := x00 * x11 - x01 * x10
    detB.norm = 1 ∧
    x00.norm + x10.norm = 1 ∧
    x01.norm + x11.norm = 1 ∧
    x00.conj * x01 + x10.conj * x11 = 0}
  let f : {x : SU33 // x * g = g * x} → S := fun x =>
    ⟨(x.1.val 0 0, x.1.val 0 1), by
      have hx := hform x.1 x.2
      have hU := x.1.unit
      have hU00 : (conjT x.1.val * x.1.val) 0 0 = 1 := by rw [hU]; rfl
      have hU11 : (conjT x.1.val * x.1.val) 1 1 = 1 := by rw [hU]; rfl
      have hU01 : (conjT x.1.val * x.1.val) 0 1 = 0 := by rw [hU]; rfl
      have hU22 : (conjT x.1.val * x.1.val) 2 2 = 1 := by rw [hU]; rfl
      rw [Matrix.mul_apply] at hU00 hU11 hU01 hU22
      rw [hx] at hU00 hU11 hU01 hU22
      simp only [Fin.sum_univ_three, Fin.isValue, conjT, block21Mat,
        vec3_0, vec3_1, vec3_2, F9.conj_zero, mul_zero, add_zero, zero_add] at hU00 hU11 hU01 hU22
      rw [F9.conj_mul_self, F9.conj_mul_self] at hU00 hU11
      rw [F9.conj_mul_self] at hU22
      refine ⟨?_, congrArg F9.re hU00, congrArg F9.re hU11, hU01⟩
      set detB := x.1.val 0 0 * (x.1.val 0 0 + a01⁻¹ * (a11 - a00) * x.1.val 0 1) -
          x.1.val 0 1 * (a01⁻¹ * a10 * x.1.val 0 1)
      have hinvn : detB⁻¹.norm = 1 := congrArg F9.re hU22
      have hne0 : detB ≠ 0 := by
        intro h0; rw [h0, _root_.inv_zero] at hinvn; exact absurd hinvn (by decide)
      have h1 : detB.norm * detB⁻¹.norm = 1 := by
        rw [← F9.norm_mul, mul_inv_cancel₀ hne0]; rfl
      rwa [hinvn, mul_one] at h1⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : x.1.val 0 0 = y.1.val 0 0 := congrArg (fun p => p.1.1) hxy
    have h2 : x.1.val 0 1 = y.1.val 0 1 := congrArg (fun p => p.1.2) hxy
    apply Subtype.ext; apply SU33.ext'
    rw [hform x.1 x.2, hform y.1 y.2, h1, h2]
  exact card_centralizer_le_of_inj f hf

private lemma cent_g8 : (centralizerFinset g8).card ≤ 12 :=
  (card_centralizer_block21_le g8 (f9 2 1) (f9 2 1) (f9 1 1) (f9 2 2) (f9 1 0)
    rfl (by decide) (by decide)).trans (by decide)

private lemma cent_g11 : (centralizerFinset g11).card ≤ 8 :=
  (card_centralizer_block21_le g11 0 (f9 1 0) (f9 0 1) 0 (f9 0 1)
    rfl (by decide) (by decide)).trans (by decide)

private lemma cent_g12 : (centralizerFinset g12).card ≤ 8 :=
  (card_centralizer_block21_le g12 0 (f9 2 0) (f9 0 1) 0 (f9 0 2)
    rfl (by decide) (by decide)).trans (by decide)

private lemma cent_g13 : (centralizerFinset g13).card ≤ 12 :=
  (card_centralizer_block21_le g13 (f9 1 2) (f9 1 2) (f9 1 1) (f9 2 2) (f9 2 0)
    rfl (by decide) (by decide)).trans (by decide)

private lemma cent_g14 : (centralizerFinset g14).card ≤ 12 :=
  (card_centralizer_block21_le g14 (f9 1 1) (f9 1 2) (f9 1 1) (f9 2 1) (f9 2 0)
    rfl (by decide) (by decide)).trans (by decide)

/-! #### 5f. Unified Galois-algebra centralizer bound for the two order-7 classes `g9, g10` -/

private lemma matrix_char3_add_pow3 {A B : Matrix (Fin 3) (Fin 3) F9} (hAB : A * B = B * A) :
    (A + B) ^ 3 = A ^ 3 + B ^ 3 := by
  have h3 : (3 : F9) = 0 := F9.three_eq_zero
  have h3M : ∀ M : Matrix (Fin 3) (Fin 3) F9, M + M + M = 0 := fun M => by
    ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]
    calc M i j + M i j + M i j = (3 : F9) * M i j := by ring
      _ = 0 := by rw [h3, zero_mul]
  have h1 : A * B * A = A * A * B := by rw [Matrix.mul_assoc, ← hAB, ← Matrix.mul_assoc]
  have h2 : B * A * A = A * A * B := by rw [← hAB, Matrix.mul_assoc, ← hAB, ← Matrix.mul_assoc]
  have h3' : B * A * B = A * B * B := by rw [← hAB]
  have h4 : B * B * A = A * B * B := by rw [Matrix.mul_assoc, ← hAB, ← Matrix.mul_assoc, ← hAB]
  have hexp : (A + B) ^ 3 = A ^ 3 + (A * A * B + A * A * B + A * A * B) +
      (A * B * B + A * B * B + A * B * B) + B ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_add, Matrix.add_mul]
    rw [h1, h2, h3', h4]
    ext i j; simp only [Matrix.add_apply]; ring
  rw [hexp, h3M, h3M, add_zero, add_zero]

private lemma matrix_char3_add_pow9 {A B : Matrix (Fin 3) (Fin 3) F9} (hAB : A * B = B * A) :
    (A + B) ^ 9 = A ^ 9 + B ^ 9 := by
  have hAB3 : A ^ 3 * B ^ 3 = B ^ 3 * A ^ 3 := Commute.pow_pow hAB 3 3
  calc (A + B) ^ 9 = ((A + B) ^ 3) ^ 3 := by rw [← pow_mul]
    _ = (A ^ 3 + B ^ 3) ^ 3 := by rw [matrix_char3_add_pow3 hAB]
    _ = (A ^ 3) ^ 3 + (B ^ 3) ^ 3 := matrix_char3_add_pow3 hAB3
    _ = A ^ 9 + B ^ 9 := by rw [← pow_mul, ← pow_mul]

private lemma matrix_char3_add_pow27 {A B : Matrix (Fin 3) (Fin 3) F9} (hAB : A * B = B * A) :
    (A + B) ^ 27 = A ^ 27 + B ^ 27 := by
  have hAB9 : A ^ 9 * B ^ 9 = B ^ 9 * A ^ 9 := Commute.pow_pow hAB 9 9
  calc (A + B) ^ 27 = ((A + B) ^ 9) ^ 3 := by rw [← pow_mul]
    _ = (A ^ 9 + B ^ 9) ^ 3 := by rw [matrix_char3_add_pow9 hAB]
    _ = (A ^ 9) ^ 3 + (B ^ 9) ^ 3 := matrix_char3_add_pow3 hAB9
    _ = A ^ 27 + B ^ 27 := by rw [← pow_mul, ← pow_mul]

private lemma comm_ring_factor7 {R : Type*} [CommRing R] (X G : R)
    (hG7 : G ^ 7 = 1) (hsum : 1 + G + G ^ 2 + G ^ 3 + G ^ 4 + G ^ 5 + G ^ 6 = 0) :
    (X - 1) * (X - G) * (X - G ^ 2) * (X - G ^ 3) * (X - G ^ 4) * (X - G ^ 5) * (X - G ^ 6) =
      X ^ 7 - 1 := by
  set u1 := G + G ^ 6
  set u2 := G ^ 2 + G ^ 5
  set u3 := G ^ 3 + G ^ 4
  have hs1 : u1 + u2 + u3 + 1 = 0 := by linear_combination hsum
  have hs2 : u1 * u2 + u2 * u3 + u3 * u1 + 2 = 0 := by
    linear_combination 2 * hsum + (G ^ 4 + G ^ 3 + 2 * G ^ 2 + 2 * G) * hG7
  have hs3 : u1 * u2 * u3 - 1 = 0 := by
    linear_combination hsum + (G ^ 8 + G ^ 7 + G ^ 5 + G ^ 4 + G ^ 3 + G ^ 2 + G + 2) * hG7
  have hpair : (X - G) * (X - G ^ 6) = X ^ 2 - u1 * X + 1 := by linear_combination hG7
  have hpair2 : (X - G ^ 2) * (X - G ^ 5) = X ^ 2 - u2 * X + 1 := by linear_combination hG7
  have hpair3 : (X - G ^ 3) * (X - G ^ 4) = X ^ 2 - u3 * X + 1 := by linear_combination hG7
  have h6 : (X ^ 2 - u1 * X + 1) * (X ^ 2 - u2 * X + 1) * (X ^ 2 - u3 * X + 1) =
      X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    linear_combination (-X ^ 5 - 2 * X ^ 3 - X) * hs1 + (X ^ 4 + X ^ 2) * hs2 - X ^ 3 * hs3
  calc (X - 1) * (X - G) * (X - G ^ 2) * (X - G ^ 3) * (X - G ^ 4) * (X - G ^ 5) * (X - G ^ 6)
      = (X - 1) * (((X - G) * (X - G ^ 6)) * ((X - G ^ 2) * (X - G ^ 5)) * ((X - G ^ 3) * (X - G ^ 4))) := by ring
    _ = (X - 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by rw [hpair, hpair2, hpair3, h6]
    _ = X ^ 7 - 1 := by ring

/-- Commutative subring `{M : M₃(𝔽₉) | M * G = G * M ∧ ∃ a b c, M = a•1 + b•G + c•G²}`. -/
private structure Alg7 (G : Matrix (Fin 3) (Fin 3) F9) where
  mat : Matrix (Fin 3) (Fin 3) F9
  mem : ∃ a b c : F9, mat = a • 1 + b • G + c • G ^ 2

private lemma Alg7.ext' {G : Matrix (Fin 3) (Fin 3) F9} {x y : Alg7 G} (h : x.mat = y.mat) : x = y := by
  cases x; cases y; simp_all

@[instance_reducible] private def Alg7.instCommRing (G : Matrix (Fin 3) (Fin 3) F9)
    (hG3 : ∃ d0 d1 d2 : F9, G ^ 3 = d0 • 1 + d1 • G + d2 • G ^ 2) : CommRing (Alg7 G) := by
  have hG4 : ∃ e0 e1 e2 : F9, G ^ 4 = e0 • 1 + e1 • G + e2 • G ^ 2 := by
    obtain ⟨d0, d1, d2, hd⟩ := hG3
    refine ⟨d2 * d0, d0 + d2 * d1, d1 + d2 * d2, ?_⟩
    calc G ^ 4 = G ^ 3 * G := by rw [pow_succ]
      _ = (d0 • 1 + d1 • G + d2 • G ^ 2) * G := by rw [hd]
      _ = d0 • G + d1 • G ^ 2 + d2 • G ^ 3 := by
            simp only [Matrix.add_mul, Matrix.smul_mul, one_mul]
            rw [← pow_two, (pow_succ G 2).symm]
      _ = d0 • G + d1 • G ^ 2 + d2 • (d0 • 1 + d1 • G + d2 • G ^ 2) := by rw [hd]
      _ = (d2 * d0) • 1 + (d0 + d2 * d1) • G + (d1 + d2 * d2) • G ^ 2 := by
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hmul_mem : ∀ x y : Alg7 G, ∃ a b c : F9, x.mat * y.mat = a • 1 + b • G + c • G ^ 2 := by
    rintro ⟨_, a1, b1, c1, rfl⟩ ⟨_, a2, b2, c2, rfl⟩
    obtain ⟨d0, d1, d2, hd⟩ := hG3
    obtain ⟨e0, e1, e2, he⟩ := hG4
    refine ⟨a1 * a2 + (b1 * c2 + c1 * b2) * d0 + c1 * c2 * e0,
            a1 * b2 + b1 * a2 + (b1 * c2 + c1 * b2) * d1 + c1 * c2 * e1,
            a1 * c2 + b1 * b2 + c1 * a2 + (b1 * c2 + c1 * b2) * d2 + c1 * c2 * e2, ?_⟩
    have hG2_G : G ^ 2 * G = G ^ 3 := (pow_succ G 2).symm
    have hG_G2 : G * G ^ 2 = G ^ 3 := (pow_succ' G 2).symm
    have hG2_G2 : G ^ 2 * G ^ 2 = G ^ 4 := by rw [← pow_add]
    have hexp : (a1 • (1 : Matrix (Fin 3) (Fin 3) F9) + b1 • G + c1 • G ^ 2) *
        (a2 • 1 + b2 • G + c2 • G ^ 2) =
        (a1 * a2) • 1 + (a1 * b2 + b1 * a2) • G + (a1 * c2 + b1 * b2 + c1 * a2) • G ^ 2 +
        (b1 * c2 + c1 * b2) • G ^ 3 + (c1 * c2) • G ^ 4 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        one_mul, mul_one, hG2_G, hG_G2, hG2_G2]
      rw [show G * G = G ^ 2 by rw [pow_two]]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, hd, he]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hmul_comm : ∀ x y : Alg7 G, x.mat * y.mat = y.mat * x.mat := by
    rintro ⟨_, a1, b1, c1, rfl⟩ ⟨_, a2, b2, c2, rfl⟩
    have hG2_G : G ^ 2 * G = G ^ 3 := (pow_succ G 2).symm
    have hG_G2 : G * G ^ 2 = G ^ 3 := (pow_succ' G 2).symm
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, hG2_G, hG_G2]
    rw [show G * G = G ^ 2 by rw [pow_two]]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  letI : Zero (Alg7 G) := ⟨⟨0, ⟨0, 0, 0, by simp⟩⟩⟩
  letI : One (Alg7 G) := ⟨⟨1, ⟨1, 0, 0, by simp⟩⟩⟩
  letI : Add (Alg7 G) := ⟨fun x y => ⟨x.mat + y.mat, by
    rcases x.mem with ⟨a1, b1, c1, hx⟩; rcases y.mem with ⟨a2, b2, c2, hy⟩
    refine ⟨a1 + a2, b1 + b2, c1 + c2, ?_⟩
    rw [hx, hy]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩⟩
  letI : Neg (Alg7 G) := ⟨fun x => ⟨-x.mat, by
    rcases x.mem with ⟨a1, b1, c1, hx⟩
    refine ⟨-a1, -b1, -c1, ?_⟩
    rw [hx]; ext i j; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩⟩
  letI : Sub (Alg7 G) := ⟨fun x y => ⟨x.mat - y.mat, by
    rcases x.mem with ⟨a1, b1, c1, hx⟩; rcases y.mem with ⟨a2, b2, c2, hy⟩
    refine ⟨a1 - a2, b1 - b2, c1 - c2, ?_⟩
    rw [hx, hy]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩⟩
  letI : Mul (Alg7 G) := ⟨fun x y => ⟨x.mat * y.mat, hmul_mem x y⟩⟩
  exact
    { nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := fun a b c => Alg7.ext' (add_assoc a.mat b.mat c.mat)
      zero_add := fun a => Alg7.ext' (zero_add a.mat)
      add_zero := fun a => Alg7.ext' (add_zero a.mat)
      neg_add_cancel := fun a => Alg7.ext' (neg_add_cancel a.mat)
      add_comm := fun a b => Alg7.ext' (add_comm a.mat b.mat)
      sub_eq_add_neg := fun a b => Alg7.ext' (sub_eq_add_neg a.mat b.mat)
      mul_assoc := fun a b c => Alg7.ext' (Matrix.mul_assoc a.mat b.mat c.mat)
      zero_mul := fun a => Alg7.ext' (Matrix.zero_mul a.mat)
      mul_zero := fun a => Alg7.ext' (Matrix.mul_zero a.mat)
      one_mul := fun a => Alg7.ext' (one_mul a.mat)
      mul_one := fun a => Alg7.ext' (mul_one a.mat)
      left_distrib := fun a b c => Alg7.ext' (Matrix.mul_add a.mat b.mat c.mat)
      right_distrib := fun a b c => Alg7.ext' (Matrix.add_mul a.mat b.mat c.mat)
      mul_comm := fun a b => Alg7.ext' (hmul_comm a b) }

private lemma card_centralizer_ord7_le (g : SU33)
    (hg7 : g.val ^ 7 = 1)
    (hg27 : g.val ^ 27 = conjT g.val)
    (hg3 : ∃ d0 d1 d2 : F9, g.val ^ 3 = d0 • 1 + d1 • g.val + d2 • g.val ^ 2)
    (hcyc_det : det3 (matOfCols e0.1 (g.val.mulVec e0.1) ((g.val ^ 2).mulVec e0.1)) ≠ 0)
    (hnorm_id : ∀ a b c : F9,
      let X := a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g.val + c • (g.val ^ 2)
      let X1 := a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • (g.val ^ 2) + c • (g.val ^ 4)
      let X2 := a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • (g.val ^ 4) + c • g.val
      X * X1 * X2 = X.det • 1)
    (hdet_nz2 : ∀ a b : F9, det3 (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g.val + g.val ^ 2) ≠ 0)
    (hdet_nz1 : ∀ a : F9, det3 (a • (1 : Matrix (Fin 3) (Fin 3) F9) + g.val) ≠ 0)
    (hsum7 : (1 : Matrix (Fin 3) (Fin 3) F9) + g.val + g.val ^ 2 + g.val ^ 3 +
             g.val ^ 4 + g.val ^ 5 + g.val ^ 6 = 0) :
    (centralizerFinset g).card ≤ 7 := by
  let : CommRing (Alg7 g.val) := Alg7.instCommRing g.val hg3
  have hmat_zero : (0 : Alg7 g.val).mat = 0 := rfl
  have hmat_one : (1 : Alg7 g.val).mat = 1 := rfl
  have hmat_add : ∀ x y : Alg7 g.val, (x + y).mat = x.mat + y.mat := fun _ _ => rfl
  have hmat_sub : ∀ x y : Alg7 g.val, (x - y).mat = x.mat - y.mat := fun _ _ => rfl
  have hmat_mul : ∀ x y : Alg7 g.val, (x * y).mat = x.mat * y.mat := fun _ _ => rfl
  have hmat_pow : ∀ (x : Alg7 g.val) (n : ℕ), (x ^ n).mat = x.mat ^ n := fun x n => by
    induction n with
    | zero => exact hmat_one
    | succ k ih => rw [pow_succ, pow_succ, hmat_mul, ih]
  set C := matOfCols e0.1 (g.val.mulVec e0.1) ((g.val ^ 2).mulVec e0.1)
  have hCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr ((det3_eq C).symm ▸ hcyc_det))
  have hspan : ∀ X : Matrix (Fin 3) (Fin 3) F9, X * g.val = g.val * X →
      ∃ a b c : F9, X = a • 1 + b • g.val + c • g.val ^ 2 := by
    intro X hXg
    set v := C⁻¹.mulVec (X.mulVec e0.1)
    refine ⟨v 0, v 1, v 2, ?_⟩
    set Y : Matrix (Fin 3) (Fin 3) F9 := v 0 • 1 + v 1 • g.val + v 2 • g.val ^ 2
    have hYe0 : Y.mulVec e0.1 = X.mulVec e0.1 := by
      have hCv : C.mulVec v = X.mulVec e0.1 := by
        rw [Matrix.mulVec_mulVec, hCinv, Matrix.one_mulVec]
      rw [← hCv]
      change (v 0 • (1 : Matrix (Fin 3) (Fin 3) F9) + v 1 • g.val + v 2 • g.val ^ 2).mulVec e0.1 = C.mulVec v
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      funext i
      simp only [C, matOfCols, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hYg : Y * g.val = g.val * Y := by
      have h21 : g.val ^ 2 * g.val = g.val * g.val ^ 2 := by rw [← pow_succ, ← pow_succ']
      simp only [Y, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        one_mul, mul_one, h21]
    have hdiff_g : (X - Y) * g.val = g.val * (X - Y) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hXg, hYg]
    have hdiff_g2 : (X - Y) * g.val ^ 2 = g.val ^ 2 * (X - Y) := by
      rw [pow_two, ← Matrix.mul_assoc, hdiff_g, Matrix.mul_assoc, hdiff_g, ← Matrix.mul_assoc]
    have hdiff_e0 : (X - Y).mulVec e0.1 = 0 := by
      rw [Matrix.sub_mulVec, hYe0, sub_self]
    have hdiff_C : (X - Y) * C = 0 := by
      ext i j
      have hcol : ∀ k : Fin 3, ((X - Y) * C) i k = ((X - Y).mulVec (fun r => C r k)) i := fun k => by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcol j]
      fin_cases j
      · change ((X - Y).mulVec e0.1) i = 0; rw [hdiff_e0]; rfl
      · change ((X - Y).mulVec (g.val.mulVec e0.1)) i = 0
        rw [Matrix.mulVec_mulVec, hdiff_g, ← Matrix.mulVec_mulVec, hdiff_e0, Matrix.mulVec_zero]; rfl
      · change ((X - Y).mulVec ((g.val ^ 2).mulVec e0.1)) i = 0
        rw [Matrix.mulVec_mulVec, hdiff_g2, ← Matrix.mulVec_mulVec, hdiff_e0, Matrix.mulVec_zero]; rfl
    have hXY : X - Y = 0 := by
      calc X - Y = (X - Y) * (C * C⁻¹) := by rw [hCinv, Matrix.mul_one]
        _ = ((X - Y) * C) * C⁻¹ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hdiff_C, Matrix.zero_mul]
    exact sub_eq_zero.mp hXY
  have hdet_nz : ∀ a b c : F9, (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g.val + c • g.val ^ 2).det = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c hd0
    by_cases hc : c = 0
    · subst hc; simp only [zero_smul, add_zero] at hd0
      by_cases hb : b = 0
      · subst hb; simp only [zero_smul, add_zero, Matrix.det_smul, Fintype.card_fin,
          Matrix.det_one, mul_one] at hd0
        exact ⟨eq_zero_of_pow_eq_zero hd0, rfl, rfl⟩
      · exfalso
        apply hdet_nz1 (b⁻¹ * a)
        rw [← det3_eq]
        have hEq : b⁻¹ • (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g.val) =
            (b⁻¹ * a) • 1 + g.val := by
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
        rw [← hEq, Matrix.det_smul, hd0, mul_zero]
    · exfalso
      apply hdet_nz2 (c⁻¹ * a) (c⁻¹ * b)
      rw [← det3_eq]
      have hEq : c⁻¹ • (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g.val + c • g.val ^ 2) =
          (c⁻¹ * a) • 1 + (c⁻¹ * b) • g.val + g.val ^ 2 := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [← hEq, Matrix.det_smul, hd0, mul_zero]
  have hsmul_pow : ∀ (r : F9) (M : Matrix (Fin 3) (Fin 3) F9) (n : ℕ),
      (r • M) ^ n = r ^ n • M ^ n := fun r M n => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hpow7 : ∀ x : SU33, x * g = g * x → x.val ^ 7 = 1 := by
    intro x hx
    obtain ⟨a, b, c, hX⟩ := hspan x.val (congrArg SU33.val hx)
    have hcomm1 : (a • (1 : Matrix (Fin 3) (Fin 3) F9)) * (b • g.val) = (b • g.val) * (a • 1) := by
      simp [smul_smul, mul_comm]
    have hcomm2 : (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g.val) * (c • g.val ^ 2) =
        (c • g.val ^ 2) * (a • 1 + b • g.val) := by
      have h12 : g.val * g.val ^ 2 = g.val ^ 2 * g.val := by rw [← pow_succ', ← pow_succ]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, one_mul, mul_one, mul_comm a c, mul_comm b c, h12]
    have hg2_27 : (g.val ^ 2) ^ 27 = conjT (g.val ^ 2) := by
      calc (g.val ^ 2) ^ 27 = (g.val ^ 27) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = (conjT g.val) ^ 2 := by rw [hg27]
        _ = conjT (g.val ^ 2) := by rw [pow_two, pow_two, conjT_mul]
    have hx27 : x.val ^ 27 = conjT x.val := by
      rw [hX, matrix_char3_add_pow27 hcomm2, matrix_char3_add_pow27 hcomm1,
        hsmul_pow, hsmul_pow, hsmul_pow, one_pow, F9.pow_27_eq_conj, F9.pow_27_eq_conj,
        F9.pow_27_eq_conj, hg27, hg2_27, conjT_add, conjT_add, conjT_smul, conjT_smul, conjT_smul,
        conjT_one]
    have hx28 : x.val ^ 28 = 1 := by
      rw [show (28 : ℕ) = 27 + 1 by rfl, pow_succ, hx27, x.unit]
    have hg9 : g.val ^ 9 = g.val ^ 2 := by
      rw [show (9 : ℕ) = 7 + 2 by rfl, pow_add, hg7, one_mul]
    have hg18 : (g.val ^ 2) ^ 9 = g.val ^ 4 := by
      rw [← pow_mul, show 2 * 9 = 7 + 7 + 4 by rfl, pow_add, pow_add, hg7, one_mul, one_mul]
    have hg36 : (g.val ^ 4) ^ 9 = g.val := by
      rw [← pow_mul, show 4 * 9 = 7 * 5 + 1 by rfl, pow_add, pow_mul, hg7, one_pow, one_mul, pow_one]
    have hx9 : x.val ^ 9 = a • 1 + b • g.val ^ 2 + c • g.val ^ 4 := by
      rw [hX, matrix_char3_add_pow9 hcomm2, matrix_char3_add_pow9 hcomm1,
        hsmul_pow, hsmul_pow, hsmul_pow, one_pow, F9.pow_nine, F9.pow_nine, F9.pow_nine,
        hg9, hg18]
    have hcomm1' : (a • (1 : Matrix (Fin 3) (Fin 3) F9)) * (b • g.val ^ 2) = (b • g.val ^ 2) * (a • 1) := by
      simp [smul_smul, mul_comm]
    have hcomm2' : (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g.val ^ 2) * (c • g.val ^ 4) =
        (c • g.val ^ 4) * (a • 1 + b • g.val ^ 2) := by
      have h24 : g.val ^ 2 * g.val ^ 4 = g.val ^ 4 * g.val ^ 2 := by rw [← pow_add, ← pow_add, add_comm]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, one_mul, mul_one, mul_comm a c, mul_comm b c, h24]
    have hx81 : x.val ^ 81 = a • 1 + b • g.val ^ 4 + c • g.val := by
      rw [show (81 : ℕ) = 9 * 9 by rfl, pow_mul, hx9,
        matrix_char3_add_pow9 hcomm2', matrix_char3_add_pow9 hcomm1',
        hsmul_pow, hsmul_pow, hsmul_pow, one_pow, F9.pow_nine, F9.pow_nine, F9.pow_nine,
        hg18, hg36]
    have hx91 : x.val ^ 91 = 1 := by
      calc x.val ^ 91 = x.val * x.val ^ 9 * x.val ^ 81 := by
            rw [show (91 : ℕ) = (1 + 9) + 81 by rfl, pow_add, pow_add, pow_one]
        _ = (a • 1 + b • g.val + c • g.val ^ 2) *
            (a • 1 + b • g.val ^ 2 + c • g.val ^ 4) *
            (a • 1 + b • g.val ^ 4 + c • g.val) := by rw [← hX, hx9, hx81]
        _ = (a • 1 + b • g.val + c • g.val ^ 2).det • 1 := hnorm_id a b c
        _ = x.val.det • 1 := by rw [← hX]
        _ = 1 := by rw [x.det_eq, one_smul]
    calc x.val ^ 7 = x.val ^ 7 * (x.val ^ 28) ^ 3 := by rw [hx28, one_pow, mul_one]
      _ = x.val ^ 91 := by rw [← pow_mul, ← pow_add]
      _ = 1 := hx91
  have hmem_pows : ∀ x : SU33, x * g = g * x → ∃ k : Fin 7, x = g ^ k.1 := by
    intro x hx
    have hXg : x.val * g.val = g.val * x.val := congrArg SU33.val hx
    let X : Alg7 g.val := ⟨x.val, hspan x.val hXg⟩
    let G : Alg7 g.val := ⟨g.val, ⟨0, 1, 0, by simp⟩⟩
    have hG7_alg : G ^ 7 = 1 := Alg7.ext' (by rw [hmat_pow, hmat_one]; exact hg7)
    have hsum7_alg : 1 + G + G ^ 2 + G ^ 3 + G ^ 4 + G ^ 5 + G ^ 6 = 0 :=
      Alg7.ext' (by simp only [hmat_add, hmat_pow, hmat_one, hmat_zero]; exact hsum7)
    have hfac_alg := comm_ring_factor7 X G hG7_alg hsum7_alg
    have hfac : (x.val - 1) * (x.val - g.val) * (x.val - g.val ^ 2) * (x.val - g.val ^ 3) *
        (x.val - g.val ^ 4) * (x.val - g.val ^ 5) * (x.val - g.val ^ 6) = x.val ^ 7 - 1 := by
      have h := congrArg Alg7.mat hfac_alg
      simpa only [hmat_mul, hmat_sub, hmat_pow, hmat_one] using h
    rw [hpow7 x hx, sub_self] at hfac
    have hdet0 := congrArg Matrix.det hfac
    simp only [Matrix.det_mul, Matrix.det_zero] at hdet0
    have hex : ∃ k : Fin 7, (x.val - g.val ^ k.1).det = 0 := by
      rcases mul_eq_zero.mp hdet0 with h | h6
      · rcases mul_eq_zero.mp h with h | h5
        · rcases mul_eq_zero.mp h with h | h4
          · rcases mul_eq_zero.mp h with h | h3
            · rcases mul_eq_zero.mp h with h | h2
              · rcases mul_eq_zero.mp h with h0 | h1
                · exact ⟨0, by simpa using h0⟩
                · exact ⟨1, by simpa using h1⟩
              · exact ⟨2, h2⟩
            · exact ⟨3, h3⟩
          · exact ⟨4, h4⟩
        · exact ⟨5, h5⟩
      · exact ⟨6, h6⟩
    obtain ⟨k, hk⟩ := hex
    have hcomm_diff : (x.val - g.val ^ k.1) * g.val = g.val * (x.val - g.val ^ k.1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hXg, ← pow_succ, ← pow_succ']
    obtain ⟨a, b, c, hdiff⟩ := hspan (x.val - g.val ^ k.1) hcomm_diff
    rw [hdiff] at hk
    obtain ⟨ha, hb, hc⟩ := hdet_nz a b c hk
    rw [ha, hb, hc, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hdiff
    refine ⟨k, SU33.ext' ?_⟩
    rw [SU33.val_pow]
    exact sub_eq_zero.mp hdiff
  let f : {x : SU33 // x * g = g * x} → Fin 7 := fun x => Classical.choose (hmem_pows x.1 x.2)
  have hf : Function.Injective f := by
    intro x y hxy
    have hx := Classical.choose_spec (hmem_pows x.1 x.2)
    have hy := Classical.choose_spec (hmem_pows y.1 y.2)
    apply Subtype.ext
    have hxy' : Classical.choose (hmem_pows x.1 x.2) = Classical.choose (hmem_pows y.1 y.2) := hxy
    rw [hx, hy, hxy']
  have hbd := card_centralizer_le_of_inj f hf
  simpa using hbd

private def mul3Coeff (d0 d1 d2 a0 a1 a2 b0 b1 b2 : F9) : F9 × F9 × F9 :=
  (a0 * b0 + (a1 * b2 + a2 * b1) * d0 + a2 * b2 * (d2 * d0),
   a0 * b1 + a1 * b0 + (a1 * b2 + a2 * b1) * d1 + a2 * b2 * (d0 + d2 * d1),
   a0 * b2 + a1 * b1 + a2 * b0 + (a1 * b2 + a2 * b1) * d2 + a2 * b2 * (d1 + d2 * d2))

private lemma lin3_mul (G : Matrix (Fin 3) (Fin 3) F9) (d0 d1 d2 : F9)
    (hg3 : G ^ 3 = d0 • (1 : Matrix (Fin 3) (Fin 3) F9) + d1 • G + d2 • G ^ 2)
    (a0 a1 a2 b0 b1 b2 : F9) :
    (a0 • (1 : Matrix (Fin 3) (Fin 3) F9) + a1 • G + a2 • G ^ 2) *
    (b0 • 1 + b1 • G + b2 • G ^ 2) =
    (mul3Coeff d0 d1 d2 a0 a1 a2 b0 b1 b2).1 • 1 +
    (mul3Coeff d0 d1 d2 a0 a1 a2 b0 b1 b2).2.1 • G +
    (mul3Coeff d0 d1 d2 a0 a1 a2 b0 b1 b2).2.2 • G ^ 2 := by
  have h11 : G * G = G ^ 2 := (pow_two G).symm
  have h12 : G * G ^ 2 = G ^ 3 := by rw [← pow_succ']
  have h21 : G ^ 2 * G = G ^ 3 := by rw [← pow_succ]
  have h22 : G ^ 2 * G ^ 2 = G ^ 3 * G := by rw [← pow_add, ← pow_succ]
  simp only [mul3Coeff, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, h11, h12, h21, h22, hg3]
  module

private lemma g9_norm_id (a b c : F9) :
    (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g9.val + c • (g9.val ^ 2)) *
    (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • (g9.val ^ 2) + c • (g9.val ^ 4)) *
    (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • (g9.val ^ 4) + c • g9.val) =
    (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g9.val + c • (g9.val ^ 2)).det • 1 := by
  have hg3 : g9.val ^ 3 = (f9 1 0) • (1 : Matrix (Fin 3) (Fin 3) F9) +
      (f9 2 1) • g9.val + (f9 1 1) • g9.val ^ 2 := by decide
  have hg4 : g9.val ^ 4 = (f9 1 1) • (1 : Matrix (Fin 3) (Fin 3) F9) +
      f9 2 0 • g9.val + f9 2 0 • g9.val ^ 2 := by decide
  have hB : a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g9.val ^ 2 + c • g9.val ^ 4 =
      (a + c * (f9 1 1)) • 1 + (c * f9 2 0) • g9.val + (b + c * f9 2 0) • g9.val ^ 2 := by
    rw [hg4]; module
  have hC : a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g9.val ^ 4 + c • g9.val =
      (a + b * (f9 1 1)) • 1 + (c + b * f9 2 0) • g9.val + (b * f9 2 0) • g9.val ^ 2 := by
    rw [hg4]; module
  let wi : F9 := f9 0 1
  have h3 : (3 : F9) = 0 := F9.three_eq_zero
  have hwi2 : wi ^ 2 + 1 = 0 := by decide
  have c00 : f9 0 0 = 0 := by decide
  have c10 : f9 1 0 = 1 := by decide
  have c20 : f9 2 0 = -1 := by decide
  have c01 : f9 0 1 = wi := by decide
  have c02 : f9 0 2 = -wi := by decide
  have c11 : f9 1 1 = 1 + wi := by decide
  have c12 : f9 1 2 = 1 - wi := by decide
  have c21 : f9 2 1 = -1 + wi := by decide
  have c22 : f9 2 2 = -1 - wi := by decide
  have hdet : (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g9.val + c • g9.val ^ 2).det =
      a ^ 3 + (f9 1 1) * a ^ 2 * b + (f9 1 1) * a ^ 2 * c + (f9 1 2) * a * b ^ 2 + (f9 2 0) * a * b * c + (f9 1 2) * a * c ^ 2 + b ^ 3 + (f9 1 1) * b ^ 2 * c + (f9 1 2) * b * c ^ 2 + c ^ 3 := by
    have hg2 : (g9.val : Matrix (Fin 3) (Fin 3) F9) ^ 2 = Matrix.of
        ![![f9 2 1, f9 0 2, f9 0 1], ![f9 1 2, f9 0 2, f9 0 1], ![f9 0 0, f9 2 1, f9 2 1]] := by decide
    rw [det3_eq, hg2]
    simp only [det3, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul]
    simp only [g9, mkSU, vec3_0, vec3_1, vec3_2, ↓reduceIte, Fin.reduceEq,
      mul_one, mul_zero, add_zero, zero_add]
    rw [c00, c20, c01, c02, c11, c12, c21, c22]
    linear_combination ((8 : F9) * c ^ 3 + (-4 : F9) * c ^ 3 * wi + (-2 : F9) * b * c ^ 2 + (2 : F9) * b * c ^ 2 * wi + (2 : F9) * b ^ 2 * c + (2 : F9) * b ^ 2 * c * wi + (-4 : F9) * b ^ 3 + (-2 : F9) * b ^ 3 * wi + (-3 : F9) * a * c ^ 2 + (3 : F9) * a * b * c + -(a * b ^ 2)) * hwi2 + ((-3 : F9) * c ^ 3 + b * c ^ 2 + -(b * c ^ 2 * wi) + -(b ^ 2 * c) + -(b ^ 2 * c * wi) + b ^ 3 + a * c ^ 2 + a * c ^ 2 * wi + (-2 : F9) * a * b * c + -(a ^ 2 * c)) * h3
  rw [hB, hC, lin3_mul g9.val _ _ _ hg3, lin3_mul g9.val _ _ _ hg3, hdet]
  have hq1 : (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1)
      (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1) a b c
        (a + c * (f9 1 1)) (c * f9 2 0) (b + c * f9 2 0)).1
      (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1) a b c
        (a + c * (f9 1 1)) (c * f9 2 0) (b + c * f9 2 0)).2.1
      (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1) a b c
        (a + c * (f9 1 1)) (c * f9 2 0) (b + c * f9 2 0)).2.2
      (a + b * (f9 1 1)) (c + b * f9 2 0) (b * f9 2 0)).1 = a ^ 3 + (f9 1 1) * a ^ 2 * b + (f9 1 1) * a ^ 2 * c + (f9 1 2) * a * b ^ 2 + (f9 2 0) * a * b * c + (f9 1 2) * a * c ^ 2 + b ^ 3 + (f9 1 1) * b ^ 2 * c + (f9 1 2) * b * c ^ 2 + c ^ 3 := by
    dsimp only [mul3Coeff]; rw [c10, c20, c11, c12, c21]
    linear_combination (-(c ^ 3) + (6 : F9) * b * c ^ 2 + b * c ^ 2 * wi + (-4 : F9) * b ^ 2 * c + -(b ^ 2 * c * wi) + -(b ^ 3) + a * b * c) * hwi2 + (-(c ^ 3 * wi) + (-4 : F9) * b * c ^ 2 + (2 : F9) * b * c ^ 2 * wi + (2 : F9) * b ^ 2 * c + -(b ^ 3 * wi) + -(a * c ^ 2) + a * b * c + a * b * c * wi + -(a * b ^ 2)) * h3
  have hq2 : (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1)
      (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1) a b c
        (a + c * (f9 1 1)) (c * f9 2 0) (b + c * f9 2 0)).1
      (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1) a b c
        (a + c * (f9 1 1)) (c * f9 2 0) (b + c * f9 2 0)).2.1
      (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1) a b c
        (a + c * (f9 1 1)) (c * f9 2 0) (b + c * f9 2 0)).2.2
      (a + b * (f9 1 1)) (c + b * f9 2 0) (b * f9 2 0)).2.1 = 0 := by
    dsimp only [mul3Coeff]; rw [c10, c20, c11, c21]
    linear_combination ((-2 : F9) * c ^ 3 + -(c ^ 3 * wi) + (5 : F9) * b * c ^ 2 * wi + b * c ^ 2 * wi ^ 2 + (5 : F9) * b ^ 2 * c + (-3 : F9) * b ^ 2 * c * wi + -(b ^ 2 * c * wi ^ 2) + (-2 : F9) * b ^ 3 + -(b ^ 3 * wi) + -(a * c ^ 2) + a * b * c + -(a * b ^ 2)) * hwi2 + (c ^ 3 * wi + (2 : F9) * b * c ^ 2 + (-4 : F9) * b * c ^ 2 * wi + -(b ^ 2 * c) + (2 : F9) * b ^ 2 * c * wi + b ^ 3 * wi + a * c ^ 2 + -(a * b * c) + a * b ^ 2) * h3
  have hq3 : (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1)
      (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1) a b c
        (a + c * (f9 1 1)) (c * f9 2 0) (b + c * f9 2 0)).1
      (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1) a b c
        (a + c * (f9 1 1)) (c * f9 2 0) (b + c * f9 2 0)).2.1
      (mul3Coeff (f9 1 0) (f9 2 1) (f9 1 1) a b c
        (a + c * (f9 1 1)) (c * f9 2 0) (b + c * f9 2 0)).2.2
      (a + b * (f9 1 1)) (c + b * f9 2 0) (b * f9 2 0)).2.2 = 0 := by
    dsimp only [mul3Coeff]; rw [c10, c20, c11, c21]
    linear_combination ((-5 : F9) * c ^ 3 + -(c ^ 3 * wi) + (15 : F9) * b * c ^ 2 + (8 : F9) * b * c ^ 2 * wi + b * c ^ 2 * wi ^ 2 + (-4 : F9) * b ^ 2 * c + (-6 : F9) * b ^ 2 * c * wi + -(b ^ 2 * c * wi ^ 2) + (-5 : F9) * b ^ 3 + -(b ^ 3 * wi) + -(a * c ^ 2) + a * b * c + -(a * b ^ 2)) * hwi2 + ((2 : F9) * c ^ 3 + -(c ^ 3 * wi) + (-5 : F9) * b * c ^ 2 + (-2 : F9) * b * c ^ 2 * wi + (4 : F9) * b ^ 2 * c * wi + (2 : F9) * b ^ 3 + -(b ^ 3 * wi) + -(a * c ^ 2 * wi) + a * b * c * wi + -(a * b ^ 2 * wi)) * h3
  rw [hq1, hq2, hq3, zero_smul, zero_smul, add_zero, add_zero]

private lemma g10_norm_id (a b c : F9) :
    (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g10.val + c • (g10.val ^ 2)) *
    (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • (g10.val ^ 2) + c • (g10.val ^ 4)) *
    (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • (g10.val ^ 4) + c • g10.val) =
    (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g10.val + c • (g10.val ^ 2)).det • 1 := by
  have hg3 : g10.val ^ 3 = (f9 1 0) • (1 : Matrix (Fin 3) (Fin 3) F9) +
      (f9 2 2) • g10.val + (f9 1 2) • g10.val ^ 2 := by decide
  have hg4 : g10.val ^ 4 = (f9 1 2) • (1 : Matrix (Fin 3) (Fin 3) F9) +
      f9 2 0 • g10.val + f9 2 0 • g10.val ^ 2 := by decide
  have hB : a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g10.val ^ 2 + c • g10.val ^ 4 =
      (a + c * (f9 1 2)) • 1 + (c * f9 2 0) • g10.val + (b + c * f9 2 0) • g10.val ^ 2 := by
    rw [hg4]; module
  have hC : a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g10.val ^ 4 + c • g10.val =
      (a + b * (f9 1 2)) • 1 + (c + b * f9 2 0) • g10.val + (b * f9 2 0) • g10.val ^ 2 := by
    rw [hg4]; module
  let wi : F9 := f9 0 1
  have h3 : (3 : F9) = 0 := F9.three_eq_zero
  have hwi2 : wi ^ 2 + 1 = 0 := by decide
  have c00 : f9 0 0 = 0 := by decide
  have c10 : f9 1 0 = 1 := by decide
  have c20 : f9 2 0 = -1 := by decide
  have c01 : f9 0 1 = wi := by decide
  have c02 : f9 0 2 = -wi := by decide
  have c11 : f9 1 1 = 1 + wi := by decide
  have c12 : f9 1 2 = 1 - wi := by decide
  have c21 : f9 2 1 = -1 + wi := by decide
  have c22 : f9 2 2 = -1 - wi := by decide
  have hdet : (a • (1 : Matrix (Fin 3) (Fin 3) F9) + b • g10.val + c • g10.val ^ 2).det =
      a ^ 3 + (f9 1 2) * a ^ 2 * b + (f9 1 2) * a ^ 2 * c + (f9 1 1) * a * b ^ 2 + (f9 2 0) * a * b * c + (f9 1 1) * a * c ^ 2 + b ^ 3 + (f9 1 2) * b ^ 2 * c + (f9 1 1) * b * c ^ 2 + c ^ 3 := by
    have hg2 : (g10.val : Matrix (Fin 3) (Fin 3) F9) ^ 2 = Matrix.of
        ![![f9 2 2, f9 2 0, f9 0 1], ![f9 1 2, f9 0 1, f9 1 0], ![f9 0 0, f9 2 1, f9 2 2]] := by decide
    rw [det3_eq, hg2]
    simp only [det3, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul]
    simp only [g10, mkSU, vec3_0, vec3_1, vec3_2, ↓reduceIte, Fin.reduceEq,
      mul_one, mul_zero, add_zero, zero_add]
    rw [c00, c10, c20, c01, c11, c12, c21, c22]
    linear_combination ((6 : F9) * c ^ 3 + (-5 : F9) * b * c ^ 2 * wi + (2 : F9) * b ^ 2 * c + (-4 : F9) * b ^ 3 + -(a * c ^ 2) + (3 : F9) * a * b * c + -(a * b ^ 2)) * hwi2 + ((-3 : F9) * c ^ 3 + b * c ^ 2 + b * c ^ 2 * wi + -(b ^ 2 * c) + b ^ 2 * c * wi + b ^ 3 + a * c ^ 2 + -(a * c ^ 2 * wi) + (-2 : F9) * a * b * c + -(a ^ 2 * c)) * h3
  rw [hB, hC, lin3_mul g10.val _ _ _ hg3, lin3_mul g10.val _ _ _ hg3, hdet]
  have hq1 : (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2)
      (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2) a b c
        (a + c * (f9 1 2)) (c * f9 2 0) (b + c * f9 2 0)).1
      (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2) a b c
        (a + c * (f9 1 2)) (c * f9 2 0) (b + c * f9 2 0)).2.1
      (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2) a b c
        (a + c * (f9 1 2)) (c * f9 2 0) (b + c * f9 2 0)).2.2
      (a + b * (f9 1 2)) (c + b * f9 2 0) (b * f9 2 0)).1 = a ^ 3 + (f9 1 2) * a ^ 2 * b + (f9 1 2) * a ^ 2 * c + (f9 1 1) * a * b ^ 2 + (f9 2 0) * a * b * c + (f9 1 1) * a * c ^ 2 + b ^ 3 + (f9 1 2) * b ^ 2 * c + (f9 1 1) * b * c ^ 2 + c ^ 3 := by
    dsimp only [mul3Coeff]; rw [c10, c20, c11, c12, c22]
    linear_combination (-(c ^ 3) + (6 : F9) * b * c ^ 2 + -(b * c ^ 2 * wi) + (-4 : F9) * b ^ 2 * c + b ^ 2 * c * wi + -(b ^ 3) + a * b * c) * hwi2 + (c ^ 3 * wi + (-4 : F9) * b * c ^ 2 + (-2 : F9) * b * c ^ 2 * wi + (2 : F9) * b ^ 2 * c + b ^ 3 * wi + -(a * c ^ 2) + a * b * c + -(a * b * c * wi) + -(a * b ^ 2)) * h3
  have hq2 : (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2)
      (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2) a b c
        (a + c * (f9 1 2)) (c * f9 2 0) (b + c * f9 2 0)).1
      (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2) a b c
        (a + c * (f9 1 2)) (c * f9 2 0) (b + c * f9 2 0)).2.1
      (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2) a b c
        (a + c * (f9 1 2)) (c * f9 2 0) (b + c * f9 2 0)).2.2
      (a + b * (f9 1 2)) (c + b * f9 2 0) (b * f9 2 0)).2.1 = 0 := by
    dsimp only [mul3Coeff]; rw [c10, c20, c12, c22]
    linear_combination ((-2 : F9) * c ^ 3 + c ^ 3 * wi + (-5 : F9) * b * c ^ 2 * wi + b * c ^ 2 * wi ^ 2 + (5 : F9) * b ^ 2 * c + (3 : F9) * b ^ 2 * c * wi + -(b ^ 2 * c * wi ^ 2) + (-2 : F9) * b ^ 3 + b ^ 3 * wi + -(a * c ^ 2) + a * b * c + -(a * b ^ 2)) * hwi2 + (-(c ^ 3 * wi) + (2 : F9) * b * c ^ 2 + (4 : F9) * b * c ^ 2 * wi + -(b ^ 2 * c) + (-2 : F9) * b ^ 2 * c * wi + -(b ^ 3 * wi) + a * c ^ 2 + -(a * b * c) + a * b ^ 2) * h3
  have hq3 : (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2)
      (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2) a b c
        (a + c * (f9 1 2)) (c * f9 2 0) (b + c * f9 2 0)).1
      (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2) a b c
        (a + c * (f9 1 2)) (c * f9 2 0) (b + c * f9 2 0)).2.1
      (mul3Coeff (f9 1 0) (f9 2 2) (f9 1 2) a b c
        (a + c * (f9 1 2)) (c * f9 2 0) (b + c * f9 2 0)).2.2
      (a + b * (f9 1 2)) (c + b * f9 2 0) (b * f9 2 0)).2.2 = 0 := by
    dsimp only [mul3Coeff]; rw [c10, c20, c12, c22]
    linear_combination ((-5 : F9) * c ^ 3 + c ^ 3 * wi + (15 : F9) * b * c ^ 2 + (-8 : F9) * b * c ^ 2 * wi + b * c ^ 2 * wi ^ 2 + (-4 : F9) * b ^ 2 * c + (6 : F9) * b ^ 2 * c * wi + -(b ^ 2 * c * wi ^ 2) + (-5 : F9) * b ^ 3 + b ^ 3 * wi + -(a * c ^ 2) + a * b * c + -(a * b ^ 2)) * hwi2 + ((2 : F9) * c ^ 3 + c ^ 3 * wi + (-5 : F9) * b * c ^ 2 + (2 : F9) * b * c ^ 2 * wi + (-4 : F9) * b ^ 2 * c * wi + (2 : F9) * b ^ 3 + b ^ 3 * wi + a * c ^ 2 * wi + -(a * b * c * wi) + a * b ^ 2 * wi) * h3
  rw [hq1, hq2, hq3, zero_smul, zero_smul, add_zero, add_zero]

private lemma cent_g9 : (centralizerFinset g9).card ≤ 7 :=
  card_centralizer_ord7_le g9 (by decide) (by decide)
    ⟨f9 1 0, f9 2 1, f9 1 1, by decide⟩ (by decide) g9_norm_id
    (by decide) (by decide) (by decide)

private lemma cent_g10 : (centralizerFinset g10).card ≤ 7 :=
  card_centralizer_ord7_le g10 (by decide) (by decide)
    ⟨f9 1 0, f9 2 2, f9 1 2, by decide⟩ (by decide) g10_norm_id
    (by decide) (by decide) (by decide)

/-! ### 6. Exact 14-class partition, totient sum `23984`, and simplicity of `SU(3, 3)` -/

private def classRep : Fin 14 → SU33
  | 0 => g1   | 1 => g2   | 2 => g3   | 3 => g4
  | 4 => g5   | 5 => g6   | 6 => g7   | 7 => g8
  | 8 => g9   | 9 => g10  | 10 => g11 | 11 => g12
  | 12 => g13 | 13 => g14

private def classSize : Fin 14 → ℕ
  | 0 => 1    | 1 => 63   | 2 => 672  | 3 => 56
  | 4 => 63   | 5 => 63   | 6 => 378  | 7 => 504
  | 8 => 864  | 9 => 864  | 10 => 756 | 11 => 756
  | 12 => 504 | 13 => 504

private def classOrd : Fin 14 → ℕ
  | 0 => 1  | 1 => 2  | 2 => 3  | 3 => 3
  | 4 => 4  | 5 => 4  | 6 => 4  | 7 => 6
  | 8 => 7  | 9 => 7  | 10 => 8 | 11 => 8
  | 12 => 12 | 13 => 12

private lemma orderOf_classRep (i : Fin 14) : orderOf (classRep i) = classOrd i := by
  fin_cases i
  · exact ord_g1
  · exact ord_g2
  · exact ord_g3
  · exact ord_g4
  · exact ord_g5
  · exact ord_g6
  · exact ord_g7
  · exact ord_g8
  · exact ord_g9
  · exact ord_g10
  · exact ord_g11
  · exact ord_g12
  · exact ord_g13
  · exact ord_g14

private lemma classKey_classRep_injective :
    Function.Injective (fun i : Fin 14 => classKey (classRep i)) := by
  have hk : ∀ i : Fin 14, classKey (classRep i) =
      (classOrd i, (classRep i).val.trace,
       decide (((classRep i).val - 1) * ((classRep i).val - 1) = 0)) :=
    fun i => by simp only [classKey, orderOf_classRep]
  intro i j hij
  dsimp only at hij
  rw [hk i, hk j] at hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

private lemma card_conjClass_ge (i : Fin 14) : classSize i ≤ (conjClassSet (classRep i)).card := by
  fin_cases i
  · exact Finset.card_pos.mpr ⟨g1, mem_conjClassSet_self g1⟩
  · exact card_conjClass_ge_of_centralizer_le (c := 96) rfl (by omega) cent_g2
  · exact card_conjClass_ge_of_centralizer_le (c := 9) rfl (by omega) cent_g3
  · exact card_conjClass_ge_of_centralizer_le (c := 108) rfl (by omega) cent_g4
  · exact card_conjClass_ge_of_centralizer_le (c := 96) rfl (by omega) cent_g5
  · exact card_conjClass_ge_of_centralizer_le (c := 96) rfl (by omega) cent_g6
  · exact card_conjClass_ge_of_centralizer_le (c := 16) rfl (by omega) cent_g7
  · exact card_conjClass_ge_of_centralizer_le (c := 12) rfl (by omega) cent_g8
  · exact card_conjClass_ge_of_centralizer_le (c := 7) rfl (by omega) cent_g9
  · exact card_conjClass_ge_of_centralizer_le (c := 7) rfl (by omega) cent_g10
  · exact card_conjClass_ge_of_centralizer_le (c := 8) rfl (by omega) cent_g11
  · exact card_conjClass_ge_of_centralizer_le (c := 8) rfl (by omega) cent_g12
  · exact card_conjClass_ge_of_centralizer_le (c := 12) rfl (by omega) cent_g13
  · exact card_conjClass_ge_of_centralizer_le (c := 12) rfl (by omega) cent_g14

private lemma conjClass_disjoint {i j : Fin 14} (hij : i ≠ j) :
    Disjoint (conjClassSet (classRep i)) (conjClassSet (classRep j)) := by
  rw [Finset.disjoint_left]
  intro y hyi hyj
  have hki := classKey_of_mem_conjClassSet hyi
  have hkj := classKey_of_mem_conjClassSet hyj
  exact hij (classKey_classRep_injective (hki.symm.trans hkj))

private lemma biUnion_conjClass_eq_univ :
    (Finset.univ : Finset (Fin 14)).biUnion (fun i => conjClassSet (classRep i)) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun i _ j _ hij => conjClass_disjoint hij)]
  have hle : ∑ i : Fin 14, (conjClassSet (classRep i)).card ≤ 6048 := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => conjClass_disjoint hij), ← card_SU33]
    exact Finset.card_le_univ _
  have hge : 6048 ≤ ∑ i : Fin 14, (conjClassSet (classRep i)).card := by
    calc 6048 = ∑ i : Fin 14, classSize i := by decide
      _ ≤ ∑ i : Fin 14, (conjClassSet (classRep i)).card :=
        Finset.sum_le_sum (fun i _ => card_conjClass_ge i)
  rw [card_SU33]; omega

private lemma card_conjClass_eq (i : Fin 14) : (conjClassSet (classRep i)).card = classSize i := by
  have hsum : ∑ j : Fin 14, (conjClassSet (classRep j)).card = ∑ j : Fin 14, classSize j := by
    have h1 := congrArg Finset.card biUnion_conjClass_eq_univ
    rw [Finset.card_biUnion (fun a _ b _ hab => conjClass_disjoint hab),
      Finset.card_univ, card_SU33] at h1
    rw [h1]; decide
  by_contra hne
  have hlt : classSize i < (conjClassSet (classRep i)).card :=
    lt_of_le_of_ne (card_conjClass_ge i) (Ne.symm hne)
  have hgt : ∑ j : Fin 14, classSize j < ∑ j : Fin 14, (conjClassSet (classRep j)).card :=
    Finset.sum_lt_sum (fun j _ => card_conjClass_ge j) ⟨i, Finset.mem_univ i, hlt⟩
  omega

private lemma sum_totient_SU33 : ∑ g : SU33, φ (orderOf g) = 23984 := by
  rw [← biUnion_conjClass_eq_univ,
    Finset.sum_biUnion (fun a _ b _ hab => conjClass_disjoint hab)]
  have hconst : ∀ i : Fin 14,
      ∑ g ∈ conjClassSet (classRep i), φ (orderOf g) = classSize i * φ (classOrd i) := by
    intro i
    have h1 : ∀ g ∈ conjClassSet (classRep i), φ (orderOf g) = φ (classOrd i) := by
      intro g hg
      have hk := classKey_of_mem_conjClassSet hg
      have ho : orderOf g = orderOf (classRep i) := congrArg Prod.fst hk
      rw [ho, orderOf_classRep]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, card_conjClass_eq]
  simp only [hconst]
  decide

/-! #### Simplicity of `SU(3, 3)` directly from the 14 conjugacy class sizes -/

private lemma subset_sum_6048_eq_3024 (I : Finset (Fin 14))
    (h0 : (0 : Fin 14) ∈ I)
    (hdvd : (∑ i ∈ I, classSize i) ∣ 6048)
    (hgt : 1 < ∑ i ∈ I, classSize i)
    (hlt : ∑ i ∈ I, classSize i < 6048) :
    ∑ i ∈ I, classSize i = 3024 := by
  let c : Fin 14 → ℕ := fun i => if i ∈ I then 1 else 0
  have hsum : ∑ i ∈ I, classSize i =
      1 + 63 * c 1 + 672 * c 2 + 56 * c 3 + 63 * c 4 + 63 * c 5 + 378 * c 6 +
      504 * c 7 + 864 * c 8 + 864 * c 9 + 756 * c 10 + 756 * c 11 +
      504 * c 12 + 504 * c 13 := by
    have hI : Finset.univ.filter (fun i : Fin 14 => i ∈ I) = I := by ext x; simp
    have h1 : ∑ i ∈ I, classSize i = ∑ i : Fin 14, classSize i * c i := by
      rw [← hI, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c]; split_ifs <;> simp
    have hfin14 : ∀ f : Fin 14 → ℕ, ∑ i : Fin 14, f i =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 :=
      fun f => by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]
        change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
          (f 9 + (f 10 + (f 11 + (f 12 + f 13)))))))))))) = _
        ring
    rw [h1, hfin14]
    have hc0 : c 0 = 1 := by simp [c, h0]
    simp only [classSize, hc0, mul_one]
  have hcb : ∀ i : Fin 14, c i ≤ 1 := fun i => by simp only [c]; split_ifs <;> omega
  have hc1 := hcb 1; have hc2 := hcb 2; have hc3 := hcb 3; have hc4 := hcb 4
  have hc5 := hcb 5; have hc6 := hcb 6; have hc7 := hcb 7; have hc8 := hcb 8
  have hc9 := hcb 9; have hc10 := hcb 10; have hc11 := hcb 11; have hc12 := hcb 12; have hc13 := hcb 13
  set s := ∑ i ∈ I, classSize i
  by_cases h3 : c 3 = 0
  · have hcop3 : Nat.Coprime s 27 := by
      have hns : ¬ 3 ∣ s := by omega
      exact (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hns).symm).pow_right 3
    have hd224 : s ∣ 224 := hcop3.dvd_of_dvd_mul_left (by simpa [mul_comm] using hdvd)
    have hs224 : s ≤ 224 := Nat.le_of_dvd (by omega) hd224
    have z2 : c 2 = 0 := by omega
    have z6 : c 6 = 0 := by omega
    have z7 : c 7 = 0 := by omega
    have z8 : c 8 = 0 := by omega
    have z9 : c 9 = 0 := by omega
    have z10 : c 10 = 0 := by omega
    have z11 : c 11 = 0 := by omega
    have z12 : c 12 = 0 := by omega
    have z13 : c 13 = 0 := by omega
    have h64 : ¬ (64 ∣ 224) := by decide
    have h127 : ¬ (127 ∣ 224) := by decide
    have h190 : ¬ (190 ∣ 224) := by decide
    rcases (by omega : s = 64 ∨ s = 127 ∨ s = 190) with h | h | h <;> rw [h] at hd224 <;> contradiction
  · have hc3_1 : c 3 = 1 := by omega
    by_cases h2 : c 2 = 0
    · have hs3 : 3 ∣ s := by omega
      obtain ⟨t, ht⟩ := hs3
      have ht3 : ¬ 3 ∣ t := by omega
      have hcop9 : Nat.Coprime t 9 :=
        (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ht3).symm).pow_right 2
      have htd : t ∣ 224 := by
        have h1 : 3 * t ∣ 3 * (9 * 224) := by simpa [ht] using hdvd
        have h2' : t ∣ 9 * 224 := (mul_dvd_mul_iff_left (by omega : 3 ≠ 0)).mp h1
        exact hcop9.dvd_of_dvd_mul_left h2'
      have hs672 : s ≤ 672 := by have := Nat.le_of_dvd (by omega) htd; omega
      have z8 : c 8 = 0 := by omega
      have z9 : c 9 = 0 := by omega
      have hcop7 : Nat.Coprime t 7 := by
        have : ¬ 7 ∣ t := by omega
        exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr this).symm
      have ht32 : t ∣ 32 := hcop7.dvd_of_dvd_mul_left (by simpa [mul_comm] using htd)
      have ht_le : t ≤ 32 := Nat.le_of_dvd (by omega) ht32
      have z1 : c 1 = 0 := by omega
      have z4 : c 4 = 0 := by omega
      have z5 : c 5 = 0 := by omega
      have z6 : c 6 = 0 := by omega
      have z7 : c 7 = 0 := by omega
      have z10 : c 10 = 0 := by omega
      have z11 : c 11 = 0 := by omega
      have z12 : c 12 = 0 := by omega
      have z13 : c 13 = 0 := by omega
      have : t = 19 := by omega
      rw [this] at ht32
      exact absurd ht32 (by decide)
    · have hc2_1 : c 2 = 1 := by omega
      by_cases h89 : c 8 = 1 ∧ c 9 = 1
      · obtain ⟨k, hk⟩ := hdvd
        have hs_lb : 2457 ≤ s := by omega
        have hk2 : k = 2 := by nlinarith only [hs_lb, hlt, hk]
        rw [hk2] at hk
        omega
      · have hns7 : ¬ 7 ∣ s := by
          have h89' : c 8 + c 9 ≤ 1 := by omega
          omega
        have hcop7 : Nat.Coprime s 7 :=
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hns7).symm
        have hd864 : s ∣ 864 := hcop7.dvd_of_dvd_mul_left (by simpa [mul_comm] using hdvd)
        obtain ⟨k, hk⟩ := hd864
        have hs_lb : 729 ≤ s := by omega
        have hk1 : k = 1 := by nlinarith only [hs_lb, hk]
        rw [hk1, mul_one] at hk
        clear hdvd hgt hlt h3 h2 h89 hns7 hcop7 hs_lb hk1
        omega

private lemma isSimpleGroup_SU33 : IsSimpleGroup SU33 := by
  have : Nontrivial SU33 := ⟨⟨g1, g2, by decide⟩⟩
  refine ⟨fun N hN => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  by_cases htop : N = ⊤
  · exact Or.inr htop
  exfalso
  classical
  let I : Finset (Fin 14) := Finset.univ.filter (fun i => classRep i ∈ N)
  have h0 : (0 : Fin 14) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.one_mem⟩
  have hN_eq : (Finset.univ.filter (fun g : SU33 => g ∈ N)) =
      I.biUnion (fun i => conjClassSet (classRep i)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, I]
    constructor
    · intro hyN
      have hyU : y ∈ (Finset.univ : Finset (Fin 14)).biUnion (fun i => conjClassSet (classRep i)) := by
        rw [biUnion_conjClass_eq_univ]; exact Finset.mem_univ y
      obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.mp hyU
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hyi
      have hiN : classRep i ∈ N := by
        have hconj := hN.conj_mem _ hyN x⁻¹
        simpa [mul_assoc] using hconj
      exact ⟨i, hiN, hyi⟩
    · rintro ⟨i, hiN, hyi⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hyi
      exact hN.conj_mem _ hiN x
  have hcardN : Fintype.card N = ∑ i ∈ I, classSize i := by
    rw [Fintype.card_subtype, hN_eq, Finset.card_biUnion (fun a _ b _ hab => conjClass_disjoint hab)]
    exact Finset.sum_congr rfl (fun i _ => card_conjClass_eq i)
  have hdvd : (∑ i ∈ I, classSize i) ∣ 6048 := by
    rw [← hcardN, ← card_SU33]
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card N
  have hgt : 1 < ∑ i ∈ I, classSize i := by
    rw [← hcardN]
    by_contra hle
    have hle1 : Fintype.card N ≤ 1 := by omega
    apply hbot
    rw [eq_bot_iff]
    intro x hx
    have hsub : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp hle1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) ⟨1, N.one_mem⟩)
  have hlt : ∑ i ∈ I, classSize i < 6048 := by
    rw [← hcardN]
    by_contra hge
    have hle : Fintype.card N ≤ 6048 := by
      rw [← card_SU33]; exact Fintype.card_subtype_le _
    have heq : Fintype.card N = Fintype.card SU33 := by rw [card_SU33]; omega
    apply htop
    exact Subgroup.eq_top_of_card_eq N (by simpa [Nat.card_eq_fintype_card] using heq)
  have h3024 : ∑ i ∈ I, classSize i = 3024 := subset_sum_6048_eq_3024 I h0 hdvd hgt hlt
  have hindex2 : Fintype.card (SU33 ⧸ N) = 2 := by
    have hL := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      card_SU33, hcardN, h3024] at hL
    omega
  have hsq_mem : ∀ g : SU33, g ^ 2 ∈ N := fun g => by
    have hq : (QuotientGroup.mk g : SU33 ⧸ N) ^ 2 = 1 := by
      rw [← hindex2]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow] at hq
    exact (QuotientGroup.eq_one_iff _).mp hq
  have hmem_of_sq : ∀ (g : SU33) (k : Fin 14),
      classKey (g ^ 2) = classKey (classRep k) → k ∈ I := fun g k hkey' => by
    have hmemU : g ^ 2 ∈ (Finset.univ : Finset (Fin 14)).biUnion (fun i => conjClassSet (classRep i)) := by
      rw [biUnion_conjClass_eq_univ]; exact Finset.mem_univ _
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmemU
    have hjk : j = k := classKey_classRep_injective ((classKey_of_mem_conjClassSet hj).symm.trans hkey')
    subst hjk
    obtain ⟨x, hx⟩ := Finset.mem_image.mp hj
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsq := hsq_mem g
    rw [← hx.2] at hsq
    simpa [mul_assoc] using hN.conj_mem _ hsq x⁻¹
  have h2_mem : (2 : Fin 14) ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change g3 ∈ N
    have h : g3 = (g3 ^ 2) ^ 2 := SU33.ext' (by decide)
    rw [h]; exact hsq_mem _
  have h3_mem : (3 : Fin 14) ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change g4 ∈ N
    have h : g4 = (g4 ^ 2) ^ 2 := SU33.ext' (by decide)
    rw [h]; exact hsq_mem _
  have h8_mem : (8 : Fin 14) ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change g9 ∈ N
    have h : g9 = (g9 ^ 4) ^ 2 := SU33.ext' (by decide)
    rw [h]; exact hsq_mem _
  have h9_mem : (9 : Fin 14) ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change g10 ∈ N
    have h : g10 = (g10 ^ 4) ^ 2 := SU33.ext' (by decide)
    rw [h]; exact hsq_mem _
  have h7_mem : (7 : Fin 14) ∈ I := hmem_of_sq g13 7 (by
    have hord : orderOf (g13 ^ 2) = 6 := by rw [orderOf_pow, ord_g13]; norm_num
    unfold classKey
    rw [hord, orderOf_classRep]
    simp only [classOrd, classRep]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (simp only [SU33.val_pow]; decide))
  have h5_mem : (5 : Fin 14) ∈ I := hmem_of_sq g11 5 (by
    have hord : orderOf (g11 ^ 2) = 4 := by rw [orderOf_pow, ord_g11]; norm_num
    unfold classKey
    rw [hord, orderOf_classRep]
    simp only [classOrd, classRep]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (simp only [SU33.val_pow]; decide))
  have h4_mem : (4 : Fin 14) ∈ I := hmem_of_sq g12 4 (by
    have hord : orderOf (g12 ^ 2) = 4 := by rw [orderOf_pow, ord_g12]; norm_num
    unfold classKey
    rw [hord, orderOf_classRep]
    simp only [classOrd, classRep]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (simp only [SU33.val_pow]; decide))
  have h1_mem : (1 : Fin 14) ∈ I := hmem_of_sq (g11 ^ 2) 1 (by
    have hord : orderOf ((g11 ^ 2) ^ 2) = 2 := by
      rw [← pow_mul, orderOf_pow, ord_g11]; norm_num
    unfold classKey
    rw [hord, orderOf_classRep]
    simp only [classOrd, classRep]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (simp only [SU33.val_pow]; decide))
  have hsub : ({0, 1, 2, 3, 4, 5, 7, 8, 9} : Finset (Fin 14)) ⊆ I := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1_mem
    · exact h2_mem
    · exact h3_mem
    · exact h4_mem
    · exact h5_mem
    · exact h7_mem
    · exact h8_mem
    · exact h9_mem
  have hge3150 : 3150 ≤ ∑ i ∈ I, classSize i := by
    calc 3150 = ∑ i ∈ ({0, 1, 2, 3, 4, 5, 7, 8, 9} : Finset (Fin 14)), classSize i := by decide
      _ ≤ ∑ i ∈ I, classSize i := Finset.sum_le_sum_of_subset hsub
  omega

/-! ### 7. The non-simple counterpart `H = C₆ × S₄ × (C₇ ⋊ C₆)` -/

private structure F42 where
  a : ZMod 7
  b : ZMod 6
deriving DecidableEq

private def F42.equivProd : F42 ≃ ZMod 7 × ZMod 6 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Fintype F42 := Fintype.ofEquiv (ZMod 7 × ZMod 6) F42.equivProd.symm

private def pow3 (b : ZMod 6) : ZMod 7 := (3 : ZMod 7) ^ b.val

private lemma pow3_zero : pow3 0 = 1 := rfl
private lemma pow3_add : ∀ x y : ZMod 6, pow3 (x + y) = pow3 x * pow3 y := by decide

private lemma pow3_neg : ∀ x : ZMod 6, pow3 (-x) * pow3 x = 1 := by decide

private instance : Group F42 where
  one := ⟨0, 0⟩
  mul x y := ⟨x.a + pow3 x.b * y.a, x.b + y.b⟩
  inv x := ⟨-(pow3 (-x.b) * x.a), -x.b⟩
  mul_assoc x y z := by
    cases x with | mk a1 b1 =>
    cases y with | mk a2 b2 =>
    cases z with | mk a3 b3 =>
    show F42.mk ((a1 + pow3 b1 * a2) + pow3 (b1 + b2) * a3) ((b1 + b2) + b3) =
         F42.mk (a1 + pow3 b1 * (a2 + pow3 b2 * a3)) (b1 + (b2 + b3))
    rw [pow3_add]
    exact congrArg₂ F42.mk (by ring) (add_assoc b1 b2 b3)
  one_mul x := by
    cases x with | mk a b =>
    show F42.mk (0 + pow3 0 * a) (0 + b) = F42.mk a b
    rw [pow3_zero, one_mul, zero_add, zero_add]
  mul_one x := by
    cases x with | mk a b =>
    show F42.mk (a + pow3 b * 0) (b + 0) = F42.mk a b
    rw [mul_zero, add_zero, add_zero]
  inv_mul_cancel x := by
    cases x with | mk a b =>
    show F42.mk (-(pow3 (-b) * a) + pow3 (-b) * a) (-b + b) = F42.mk 0 0
    rw [neg_add_cancel, neg_add_cancel]

private abbrev HGroup : Type := Multiplicative (ZMod 6) × Equiv.Perm (Fin 4) × F42

private lemma card_HGroup : Fintype.card HGroup = 6048 := by
  simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card,
    Fintype.card_perm, Fintype.card_fin]
  have h42 : Fintype.card F42 = 42 := by rw [Fintype.card_congr F42.equivProd]; decide
  rw [h42]
  decide

private lemma not_isSimpleGroup_HGroup : ¬ IsSimpleGroup HGroup := by
  intro hS
  let N : Subgroup HGroup := (MonoidHom.fst (Multiplicative (ZMod 6)) (Equiv.Perm (Fin 4) × F42)).ker
  have : N.Normal := MonoidHom.normal_ker _
  rcases hS.eq_bot_or_eq_top_of_normal N with hbot | htop
  · have hmem : ((1 : Multiplicative (ZMod 6)), (1 : Equiv.Perm (Fin 4)), (⟨1, 0⟩ : F42)) ∈ N := rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    have h1 : (⟨1, 0⟩ : F42) = (⟨0, 0⟩ : F42) := congrArg (fun p => p.2.2) hmem
    exact absurd (congrArg F42.a h1) (by decide)
  · have hmem : (Multiplicative.ofAdd (1 : ZMod 6), (1 : Equiv.Perm (Fin 4)), (1 : F42)) ∈ N := by
      rw [htop]; trivial
    change Multiplicative.ofAdd (1 : ZMod 6) = 1 at hmem
    exact absurd hmem (by decide)

/-! #### Fast factorized totient sum on `H = C₆ × S₄ × F₄₂` -/

private def ordC6 (x : Multiplicative (ZMod 6)) : ℕ :=
  if x = 1 then 1 else if x ^ 2 = 1 then 2 else if x ^ 3 = 1 then 3 else 6

private lemma orderOf_C6 (x : Multiplicative (ZMod 6)) : orderOf x = ordC6 x := by
  have h6 : x ^ 6 = 1 := by
    have : ∀ y : Multiplicative (ZMod 6), y ^ 6 = 1 := by decide
    exact this x
  have hdvd : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : orderOf x ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  unfold ordC6
  split_ifs with h1 h2 h3
  · rw [h1, orderOf_one]
  · have hd2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have hne1 : orderOf x ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
    have : orderOf x ≤ 2 := Nat.le_of_dvd (by omega) hd2
    omega
  · have hd3 : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    have hne1 : orderOf x ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
    have hne2 : orderOf x ≠ 2 := fun h => h2 (h ▸ pow_orderOf_eq_one x)
    have : orderOf x ≤ 3 := Nat.le_of_dvd (by omega) hd3
    omega
  · have hne1 : orderOf x ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
    have hne2 : orderOf x ≠ 2 := fun h => h2 (h ▸ pow_orderOf_eq_one x)
    have hne3 : orderOf x ≠ 3 := fun h => h3 (h ▸ pow_orderOf_eq_one x)
    have h4 : ¬ (4 ∣ 6) := by decide
    have h5 : ¬ (5 ∣ 6) := by decide
    rcases (by omega : orderOf x = 4 ∨ orderOf x = 5 ∨ orderOf x = 6) with h | h | h
    · exact absurd (h ▸ hdvd) h4
    · exact absurd (h ▸ hdvd) h5
    · exact h

private def ordS4 (σ : Equiv.Perm (Fin 4)) : ℕ :=
  if σ = 1 then 1 else if σ ^ 2 = 1 then 2 else if σ ^ 3 = 1 then 3 else 4

private lemma orderOf_S4 (σ : Equiv.Perm (Fin 4)) : orderOf σ = ordS4 σ := by
  have hpow4 : ∀ τ : Equiv.Perm (Fin 4), τ ≠ 1 → τ ^ 2 ≠ 1 → τ ^ 3 ≠ 1 → τ ^ 4 = 1 := by decide
  unfold ordS4
  split_ifs with h1 h2 h3
  · rw [h1, orderOf_one]
  · have hd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have hpos : 0 < orderOf σ := Nat.pos_of_dvd_of_pos hd (by omega)
    have hne1 : orderOf σ ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
    have : orderOf σ ≤ 2 := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : orderOf σ ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    have hpos : 0 < orderOf σ := Nat.pos_of_dvd_of_pos hd (by omega)
    have hne1 : orderOf σ ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
    have hne2 : orderOf σ ≠ 2 := fun h => h2 (h ▸ pow_orderOf_eq_one σ)
    have : orderOf σ ≤ 3 := Nat.le_of_dvd (by omega) hd
    omega
  · have h4 : σ ^ 4 = 1 := hpow4 σ h1 h2 h3
    have hd : orderOf σ ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hpos : 0 < orderOf σ := Nat.pos_of_dvd_of_pos hd (by omega)
    have hne1 : orderOf σ ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
    have hne2 : orderOf σ ≠ 2 := fun h => h2 (h ▸ pow_orderOf_eq_one σ)
    have hne3 : orderOf σ ≠ 3 := fun h => h3 (h ▸ pow_orderOf_eq_one σ)
    have : orderOf σ ≤ 4 := Nat.le_of_dvd (by omega) hd
    omega

private def ordF42 (x : F42) : ℕ :=
  if x = 1 then 1 else if x.b = 0 then 7 else
  if x.b + x.b = 0 then 2 else if x.b + x.b + x.b = 0 then 3 else 6

private lemma orderOf_F42 (x : F42) : orderOf x = ordF42 x := by
  have hpow : ∀ y : F42, y ^ ordF42 y = 1 := by decide
  have hne : ∀ y : F42, ∀ k : Fin 8, 0 < k.1 → k.1 < ordF42 y → y ^ k.1 ≠ 1 := by decide
  have hpos_ord : ∀ y : F42, 0 < ordF42 y := by decide
  have hlt8 : ∀ y : F42, ordF42 y < 8 := by decide
  have hdvd : orderOf x ∣ ordF42 x := orderOf_dvd_of_pow_eq_one (hpow x)
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd (hpos_ord x)
  have hle : orderOf x ≤ ordF42 x := Nat.le_of_dvd (hpos_ord x) hdvd
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exfalso
    exact hne x ⟨orderOf x, lt_trans hlt (hlt8 x)⟩ hpos hlt (pow_orderOf_eq_one x)

private lemma sum_totient_HGroup : ∑ h : HGroup, φ (orderOf h) = 23984 := by
  change ∑ h : Multiplicative (ZMod 6) × Equiv.Perm (Fin 4) × F42, φ (orderOf h) = 23984
  simp only [Fintype.sum_prod_type, Prod.orderOf_mk, orderOf_C6, orderOf_S4, orderOf_F42]
  have hsum_F42 : ∀ a b : ℕ,
      ∑ z : F42, φ (Nat.lcm a (Nat.lcm b (ordF42 z))) =
      ∑ k : Fin 8, (Finset.univ.filter (fun z : F42 => ordF42 z = k.1)).card *
        φ (Nat.lcm a (Nat.lcm b k.1)) := fun a b => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : F42 => (⟨ordF42 z, by
      revert z; decide⟩ : Fin 8)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ z ∈ Finset.univ.filter (fun z : F42 => (⟨ordF42 z, by revert z; decide⟩ : Fin 8) = k),
        φ (Nat.lcm a (Nat.lcm b (ordF42 z))) = φ (Nat.lcm a (Nat.lcm b k.1)) := fun z hz => by
      have hzk : ordF42 z = k.1 := congrArg Fin.val (Finset.mem_filter.mp hz).2
      rw [hzk]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    congr 1
  have hsum_S4 : ∀ a : ℕ,
      ∑ y : Equiv.Perm (Fin 4), ∑ k : Fin 8,
        (Finset.univ.filter (fun z : F42 => ordF42 z = k.1)).card *
        φ (Nat.lcm a (Nat.lcm (ordS4 y) k.1)) =
      ∑ j : Fin 5, (Finset.univ.filter (fun y : Equiv.Perm (Fin 4) => ordS4 y = j.1)).card *
        ∑ k : Fin 8, (Finset.univ.filter (fun z : F42 => ordF42 z = k.1)).card *
        φ (Nat.lcm a (Nat.lcm j.1 k.1)) := fun a => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Equiv.Perm (Fin 4) => (⟨ordS4 y, by
      revert y; decide⟩ : Fin 5)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ y ∈ Finset.univ.filter (fun y : Equiv.Perm (Fin 4) => (⟨ordS4 y, by revert y; decide⟩ : Fin 5) = j),
        (∑ k : Fin 8, (Finset.univ.filter (fun z : F42 => ordF42 z = k.1)).card *
          φ (Nat.lcm a (Nat.lcm (ordS4 y) k.1))) =
        (∑ k : Fin 8, (Finset.univ.filter (fun z : F42 => ordF42 z = k.1)).card *
          φ (Nat.lcm a (Nat.lcm j.1 k.1))) := fun y hy => by
      have hyj : ordS4 y = j.1 := congrArg Fin.val (Finset.mem_filter.mp hy).2
      rw [hyj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    congr 1
  simp_rw [hsum_F42, hsum_S4]
  have hcF : ∀ k : Fin 8, (Finset.univ.filter (fun z : F42 => ordF42 z = k.1)).card =
      match k.1 with | 1 => 1 | 2 => 7 | 3 => 14 | 6 => 14 | 7 => 6 | _ => 0 := by decide
  have hcS : ∀ j : Fin 5, (Finset.univ.filter (fun y : Equiv.Perm (Fin 4) => ordS4 y = j.1)).card =
      match j.1 with | 1 => 1 | 2 => 9 | 3 => 8 | 4 => 6 | _ => 0 := by decide
  simp_rw [hcF, hcS]
  decide

end Counterexample

/--
Let $G$ and $H$ be finite groups of the same order with
$\sum_{g \in G} \phi(|g|) = \sum_{h \in H} \phi(|h|)$,
where $\phi$ is the Euler totient function. Suppose that $G$ is simple. Is
$H$ necessarily simple?

The answer is negative by [vDJMM26, Theorem 4.1]. The groups
$G = \operatorname{PSU}(3,3)$ and $H = C_6 \times S_4 \times (C_7 \rtimes C_6)$
both have order $6048$ and totient sum $23984$, but only $G$ is simple.
In the semidirect product, a generator of $C_6$ acts on $C_7$ by multiplication
by $3$ modulo $7$.
-/
theorem kourovka_19_25 :
    ¬ ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
       Fintype.card G = Fintype.card H →
       ∑ g : G, φ (orderOf g) = ∑ h : H, φ (orderOf h) →
       IsSimpleGroup G → IsSimpleGroup H := by
  intro hall
  exact not_isSimpleGroup_HGroup
    (hall SU33 HGroup (card_SU33.trans card_HGroup.symm)
      (sum_totient_SU33.trans sum_totient_HGroup.symm) isSimpleGroup_SU33)


end Kourovka.«19.25»
