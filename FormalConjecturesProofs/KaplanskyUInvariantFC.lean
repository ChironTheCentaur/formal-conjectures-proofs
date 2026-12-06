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

namespace QuadraticForm

variable (F : Type*) [Field F]

def anisotropicDims : Set ℕ :=
  {n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate}

end QuadraticForm

namespace KaplanskyUInvariant

open QuadraticForm

def IsUInvariant (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)), IsGreatest (anisotropicDims F) n

open QuadraticMap

section PrivateFieldHelpers

variable {F : Type*} [Field F]

private lemma anisotropic_of_equiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂}
    (e : Q₁.IsometryEquiv Q₂) (h : Q₁.Anisotropic) : Q₂.Anisotropic := by
  intro x hx
  have h1 : Q₁ (e.symm x) = 0 := by
    rw [← e.map_app, e.apply_symm_apply]
    exact hx
  have h2 : e.symm x = 0 := h _ h1
  simpa using congrArg e h2

private lemma weightedSumSquares_weights_ne_zero {n : ℕ} {w : Fin n → F}
    (hw : (weightedSumSquares F w).Anisotropic) : ∀ i, w i ≠ 0 := by
  intro i hwi
  have h0 : weightedSumSquares F w (Pi.single i (1 : F)) = 0 := by
    simp [weightedSumSquares_apply, Pi.single_apply, hwi]
  have hs := hw _ h0
  exact (one_ne_zero (α := F)) (by simpa using congrFun hs i)

private def hypWeights : (k : ℕ) → Fin (2 * k) → F
  | 0 => Fin.elim0
  | k + 1 => Fin.cons 1 (Fin.cons (-1) (hypWeights k))

private def hypEmb : (k : ℕ) → (Fin k → F) →ₗ[F] (Fin (2 * k) → F)
  | 0 => 0
  | k + 1 =>
    { toFun := fun y => Fin.cons (y 0) (Fin.cons (y 0) (hypEmb k (Fin.tail y)))
      map_add' := fun x y => by
        ext i
        refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun l => ?_) j) i
        have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := by ext m; rfl
        simp [htail]
      map_smul' := fun r x => by
        ext i
        refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun l => ?_) j) i
        have htail : Fin.tail (r • x) = r • Fin.tail x := by ext m; rfl
        simp [htail] }

private lemma hypEmb_injective : ∀ k : ℕ, Function.Injective (hypEmb (F := F) k)
  | 0 => fun x y _ => by ext i; exact Fin.elim0 i
  | k + 1 => fun x y hxy => by
    have h0 : x 0 = y 0 := by simpa [hypEmb] using congrFun hxy 0
    have ht : hypEmb (F := F) k (Fin.tail x) = hypEmb (F := F) k (Fin.tail y) := by
      ext l
      simpa [hypEmb] using congrFun hxy l.succ.succ
    have htail : Fin.tail x = Fin.tail y := hypEmb_injective k ht
    ext i
    refine Fin.cases h0 (fun j => ?_) i
    simpa [Fin.tail] using congrFun htail j

private lemma sum_fin_two_mul_succ {k : ℕ} (f : Fin (2 * (k + 1)) → F) :
    ∑ i : Fin (2 * (k + 1)), f i = f 0 + (f (Fin.succ 0) + ∑ i : Fin (2 * k), f i.succ.succ) := by
  change ∑ i : Fin ((2 * k + 1) + 1), f i = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]

private lemma fin_append_add {m n : ℕ} (a₁ a₂ : Fin m → F) (b₁ b₂ : Fin n → F) :
    Fin.append (a₁ + a₂) (b₁ + b₂) = Fin.append a₁ b₁ + Fin.append a₂ b₂ := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.add_apply, Fin.append_left]
  · simp only [Pi.add_apply, Fin.append_right]

private lemma fin_append_smul {m n : ℕ} (t : F) (a : Fin m → F) (b : Fin n → F) :
    Fin.append (t • a) (t • b) = t • Fin.append a b := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.smul_apply, Fin.append_left]
  · simp only [Pi.smul_apply, Fin.append_right]

private lemma hypEmb_iso : ∀ (k : ℕ) (y : Fin k → F),
    weightedSumSquares F (hypWeights (F := F) k) (hypEmb (F := F) k y) = 0
  | 0, _ => by simp [weightedSumSquares_apply]
  | k + 1, y => by
    simp only [hypWeights, hypEmb, LinearMap.coe_mk, AddHom.coe_mk, weightedSumSquares_apply,
      smul_eq_mul]
    rw [sum_fin_two_mul_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have ih := hypEmb_iso k (Fin.tail y)
    simp only [weightedSumSquares_apply, smul_eq_mul] at ih
    rw [ih]
    ring

private lemma hyp_has_totIso (k : ℕ) :
    ∃ U : Submodule F (Fin (2 * k) → F),
      Module.finrank F U = k ∧
      ∀ x ∈ U, weightedSumSquares F (hypWeights (F := F) k) x = 0 := by
  refine ⟨LinearMap.range (hypEmb (F := F) k), ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (hypEmb_injective k), Module.finrank_fin_fun]
  · rintro _ ⟨y, rfl⟩
    exact hypEmb_iso k y

private lemma equiv_append {m n : ℕ} {w₁ w₁' : Fin m → F} {w₂ w₂' : Fin n → F}
    (h₁ : (weightedSumSquares F w₁).Equivalent (weightedSumSquares F w₁'))
    (h₂ : (weightedSumSquares F w₂).Equivalent (weightedSumSquares F w₂')) :
    (weightedSumSquares F (Fin.append w₁ w₂)).Equivalent
      (weightedSumSquares F (Fin.append w₁' w₂')) := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  let split : (Fin (m + n) → F) ≃ₗ[F] ((Fin m → F) × (Fin n → F)) :=
    { toFun := fun x => (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
      invFun := fun p => Fin.append p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  let eTot : (Fin (m + n) → F) ≃ₗ[F] (Fin (m + n) → F) :=
    split.trans ((e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv).trans split.symm)
  refine ⟨{
    toLinearEquiv := eTot
    map_app' := fun x => by
      change weightedSumSquares F (Fin.append w₁' w₂') (eTot x) =
        weightedSumSquares F (Fin.append w₁ w₂) x
      have hsum : ∀ (u : Fin m → F) (v : Fin n → F) (y : Fin (m + n) → F),
          weightedSumSquares F (Fin.append u v) y =
            weightedSumSquares F u (fun i => y (Fin.castAdd n i)) +
            weightedSumSquares F v (fun j => y (Fin.natAdd m j)) := by
        intro u v y
        simp only [weightedSumSquares_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      rw [hsum w₁' w₂', hsum w₁ w₂]
      have hL : (fun i => eTot x (Fin.castAdd n i)) = e₁ (fun i => x (Fin.castAdd n i)) := by
        ext i; simp [eTot, split, Fin.append_left]
      have hR : (fun j => eTot x (Fin.natAdd m j)) = e₂ (fun j => x (Fin.natAdd m j)) := by
        ext j; simp [eTot, split, Fin.append_right]
      rw [hL, hR, e₁.map_app, e₂.map_app] }⟩

private lemma weightedSumSquares_equiv_perm {n : ℕ} (w : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    (weightedSumSquares F w).Equivalent (weightedSumSquares F (w ∘ σ)) := by
  refine ⟨{
    toLinearEquiv := LinearEquiv.funCongrLeft F F σ
    map_app' := fun x => by
      simp only [weightedSumSquares_apply, smul_eq_mul, Function.comp_apply]
      exact Equiv.sum_comp σ (fun i => w i * (x i * x i)) }⟩

private def quatNorm (a b : F) (p : Fin 4 → F) : F :=
  p 0 ^ 2 + a * p 1 ^ 2 + b * p 2 ^ 2 + a * b * p 3 ^ 2

private def quatConj (p : Fin 4 → F) : Fin 4 → F :=
  ![p 0, -p 1, -p 2, -p 3]

private def quatMul (a b : F) (p q : Fin 4 → F) : Fin 4 → F :=
  ![p 0 * q 0 - a * p 1 * q 1 - b * p 2 * q 2 - a * b * p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + b * p 2 * q 3 - b * p 3 * q 2,
    p 0 * q 2 - a * p 1 * q 3 + p 2 * q 0 + a * p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

private lemma quatNorm_conj (a b : F) (p : Fin 4 → F) :
    quatNorm a b (quatConj p) = quatNorm a b p := by
  simp only [quatNorm, quatConj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma quatNorm_mul (a b : F) (p q : Fin 4 → F) :
    quatNorm a b (quatMul a b p q) = quatNorm a b p * quatNorm a b q := by
  simp only [quatNorm, quatMul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma quatMul_mul_conj (a b : F) (r p : Fin 4 → F) :
    quatMul a b (quatMul a b r p) (quatConj p) = quatNorm a b p • r := by
  ext i
  fin_cases i <;>
    simp [quatMul, quatConj, quatNorm] <;>
    ring

private lemma quatConj_add (p q : Fin 4 → F) :
    quatConj (p + q) = quatConj p + quatConj q := by
  ext i; fin_cases i <;> simp [quatConj] <;> ring

private lemma quatConj_smul (t : F) (p : Fin 4 → F) :
    quatConj (t • p) = t • quatConj p := by
  ext i; fin_cases i <;> simp [quatConj]

private lemma quatMul_add_left (a b : F) (p₁ p₂ q : Fin 4 → F) :
    quatMul a b (p₁ + p₂) q = quatMul a b p₁ q + quatMul a b p₂ q := by
  ext i; fin_cases i <;> simp [quatMul] <;> ring

private lemma quatMul_add_right (a b : F) (p q₁ q₂ : Fin 4 → F) :
    quatMul a b p (q₁ + q₂) = quatMul a b p q₁ + quatMul a b p q₂ := by
  ext i; fin_cases i <;> simp [quatMul] <;> ring

private lemma quatMul_smul_left (a b t : F) (p q : Fin 4 → F) :
    quatMul a b (t • p) q = t • quatMul a b p q := by
  ext i; fin_cases i <;> simp [quatMul] <;> ring

private lemma quatMul_smul_right (a b t : F) (p q : Fin 4 → F) :
    quatMul a b p (t • q) = t • quatMul a b p q := by
  ext i; fin_cases i <;> simp [quatMul] <;> ring

end PrivateFieldHelpers

section PrivateHelpers

variable {F : Type*} [Field F] [NeZero (2 : F)]

private lemma two_ne_zero : (2 : F) ≠ 0 := NeZero.ne 2

private lemma nondegenerate_weightedSumSquares {n : ℕ} {w : Fin n → F} (hw : ∀ i, w i ≠ 0) :
    (weightedSumSquares F w).Nondegenerate := by
  let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
  have hEmpty : {i : Fin n | w i = 0} = ∅ := by
    ext i
    simp [hw i]
  rw [hEmpty]
  ext v
  simp [Pi.mem_spanSubset_iff, funext_iff]

private lemma diag_of_anisotropic {n : ℕ} (Q : QuadraticForm F (Fin n → F))
    (hQ : Q.Anisotropic) :
    ∃ w : Fin n → F, (∀ i, w i ≠ 0) ∧ Q.Equivalent (weightedSumSquares F w) := by
  let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
  obtain ⟨w0, ⟨e0⟩⟩ := Q.equivalent_weightedSumSquares
  let σ : Fin n ≃ Fin (Module.finrank F (Fin n → F)) :=
    finCongr (Module.finrank_fin_fun F).symm
  let w : Fin n → F := w0 ∘ σ
  let e1 : (weightedSumSquares F w0).IsometryEquiv (weightedSumSquares F w) :=
    { toLinearEquiv := LinearEquiv.funCongrLeft F F σ
      map_app' := fun x => by
        simp only [weightedSumSquares_apply, smul_eq_mul, w, Function.comp_apply]
        exact Equiv.sum_comp σ (fun i => w0 i * (x i * x i)) }
  have e : Q.IsometryEquiv (weightedSumSquares F w) := e0.trans e1
  exact ⟨w, weightedSumSquares_weights_ne_zero (anisotropic_of_equiv e hQ), ⟨e⟩⟩

private lemma exists_isotropic_weightedSumSquares {n m : ℕ}
    (hF : IsGreatest (anisotropicDims F) n) (hm : n < m)
    (w : Fin m → F) (hw : ∀ i, w i ≠ 0) :
    ∃ x : Fin m → F, x ≠ 0 ∧ weightedSumSquares F w x = 0 := by
  by_contra h
  push Not at h
  have haniso : (weightedSumSquares F w).Anisotropic := by
    intro x hx
    by_contra hx0
    exact h x hx0 hx
  have hmem : m ∈ anisotropicDims F :=
    ⟨weightedSumSquares F w, haniso, nondegenerate_weightedSumSquares hw⟩
  have hle : m ≤ n := hF.2 hmem
  omega

private lemma quad_add_eq {V : Type*} [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (x y : V) :
    letI : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
    Q (x + y) = Q x + Q y + 2 * QuadraticMap.associated (R := F) Q x y := by
  let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
  have hp := congrArg (fun f => f x y) (QuadraticMap.two_nsmul_associated (S := F) Q)
  simp only [LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] at hp
  linear_combination -hp

private lemma quad_sub_eq {V : Type*} [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (x y : V) :
    letI : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
    Q (x - y) = Q x + Q y - 2 * QuadraticMap.associated (R := F) Q x y := by
  let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
  rw [sub_eq_add_neg, quad_add_eq Q x (-y), QuadraticMap.map_neg, map_neg]
  ring

private lemma associated_weightedSumSquares_apply {n : ℕ} (w : Fin n → F)
    (x y : Fin n → F) :
    letI : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
    QuadraticMap.associated (R := F) (weightedSumSquares F w) x y =
      ∑ i, w i * (x i * y i) := by
  let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
  have h2 : (2 : F) * QuadraticMap.associated (R := F) (weightedSumSquares F w) x y =
      (2 : F) * ∑ i, w i * (x i * y i) := by
    have hp := congrArg (fun B => B x y)
      (QuadraticMap.two_nsmul_associated (S := F) (weightedSumSquares F w))
    simp only [LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      weightedSumSquares_apply, Pi.add_apply, smul_eq_mul] at hp
    rw [hp, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exact mul_left_cancel₀ (two_ne_zero (F := F)) h2

private lemma associated_map_isometryEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {Q₁ : QuadraticForm F M₁} {Q₂ : QuadraticForm F M₂}
    (e : Q₁.IsometryEquiv Q₂) (x y : M₁) :
    letI : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
    QuadraticMap.associated (R := F) Q₂ (e x) (e y) =
      QuadraticMap.associated (R := F) Q₁ x y := by
  let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
  simp only [QuadraticMap.associated_apply, ← map_add, e.map_app]

private lemma det_equiv_weightedSumSquares {n : ℕ} {a b : Fin n → F}
    (h : (weightedSumSquares F a).Equivalent (weightedSumSquares F b)) :
    ∃ t : F, t ≠ 0 ∧ ∏ i, b i = t ^ 2 * ∏ i, a i := by
  let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
  obtain ⟨e⟩ := h
  let M : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
  let M' : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearEquiv.toLinearMap
  have hMM' : M * M' = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearEquiv.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap =
        LinearMap.id := by
      ext x
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMM'
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hmat : M.transpose * Matrix.diagonal b * M = Matrix.diagonal a := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcol : ∀ k l, M k l = e (Pi.single l 1) k := fun _ _ => rfl
    have hL : ∑ x, M x i * b x * M x j =
        QuadraticMap.associated (R := F) (weightedSumSquares F b)
          (e (Pi.single i 1)) (e (Pi.single j 1)) := by
      rw [associated_weightedSumSquares_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcol k i, hcol k j]
      ring
    have hR : QuadraticMap.associated (R := F) (weightedSumSquares F a)
          (Pi.single i 1) (Pi.single j 1) = if i = j then a i else 0 := by
      rw [associated_weightedSumSquares_apply]
      by_cases hij : i = j
      · subst hij
        simp [Pi.single_apply]
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [Pi.single_apply, hki]
    rw [hL, associated_map_isometryEquiv, hR]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_diagonal] at hdet
  refine ⟨M.det⁻¹, inv_ne_zero hdet_ne, ?_⟩
  have hsq : M.det ^ 2 * ∏ i, b i = ∏ i, a i := by
    linear_combination hdet
  rw [inv_pow, ← hsq]
  field_simp [hdet_ne]

private lemma split_off_represented {n : ℕ} {Q : QuadraticForm F (Fin (n + 1) → F)}
    (hQ : Q.Anisotropic) {v : Fin (n + 1) → F} (hv : v ≠ 0) :
    ∃ b : Fin n → F, (∀ i, b i ≠ 0) ∧
      Q.Equivalent (weightedSumSquares F (Fin.cons (Q v) b)) := by
  let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
  have hc : Q v ≠ 0 := fun h => hv (hQ v h)
  let B := QuadraticMap.associated (R := F) Q
  have hBvv : B v v = Q v := QuadraticMap.associated_eq_self_apply F Q v
  let H : Submodule F (Fin (n + 1) → F) := LinearMap.ker (B v)
  let e1 : (F × H) ≃ₗ[F] (Fin (n + 1) → F) :=
    { toFun := fun p => p.1 • v + p.2.1
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add, smul_smul,
          smul_eq_mul, RingHom.id_apply]
      invFun := fun x =>
        (B v x / Q v,
          ⟨x - (B v x / Q v) • v, by
            simp only [H, LinearMap.mem_ker, map_sub, map_smul, hBvv, smul_eq_mul]
            field_simp [hc]
            ring⟩)
      left_inv := fun ⟨t, ⟨y, hy⟩⟩ => by
        have hBy : B v y = 0 := hy
        have h1 : B v (t • v + y) / Q v = t := by
          rw [map_add, map_smul, hBvv, hBy, add_zero, smul_eq_mul, mul_div_cancel_right₀ _ hc]
        refine Prod.ext h1 (Subtype.ext ?_)
        dsimp only
        rw [h1]
        abel
      right_inv := fun x => by
        dsimp only
        abel }
  have hfinH : Module.finrank F H = n := by
    have hprod := e1.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at hprod
    omega
  let QH : QuadraticForm F H := Q.comp H.subtype
  obtain ⟨b0, ⟨eH0⟩⟩ := QH.equivalent_weightedSumSquares
  let σ : Fin n ≃ Fin (Module.finrank F H) := finCongr hfinH.symm
  let b : Fin n → F := b0 ∘ σ
  let eH1 : (weightedSumSquares F b0).IsometryEquiv (weightedSumSquares F b) :=
    { toLinearEquiv := LinearEquiv.funCongrLeft F F σ
      map_app' := fun x => by
        simp only [weightedSumSquares_apply, smul_eq_mul, b, Function.comp_apply]
        exact Equiv.sum_comp σ (fun i => b0 i * (x i * x i)) }
  let eH : QH.IsometryEquiv (weightedSumSquares F b) := eH0.trans eH1
  let eFin : (F × (Fin n → F)) ≃ₗ[F] (Fin (n + 1) → F) :=
    { toFun := fun p => Fin.cons p.1 p.2
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun r p => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨t, y⟩ => by
        refine Prod.ext (by simp) (funext fun i => by simp [Fin.tail])
      right_inv := fun x => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
  let eTotal : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) :=
    e1.symm.trans ((LinearEquiv.refl F F).prodCongr eH.toLinearEquiv |>.trans eFin)
  have hQmap : ∀ x : Fin (n + 1) → F,
      weightedSumSquares F (Fin.cons (Q v) b) (eTotal x) = Q x := by
    intro x
    obtain ⟨⟨t, y⟩, rfl⟩ : ∃ p : F × H, e1 p = x := ⟨e1.symm x, e1.apply_symm_apply x⟩
    have heTotal : eTotal (e1 (t, y)) = Fin.cons t (eH y) := by
      simp [eTotal, eFin]
    rw [heTotal]
    simp only [weightedSumSquares_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      smul_eq_mul]
    have hsum : ∑ i : Fin n, b i * (eH y i * eH y i) = Q y.1 := by
      have hmap := eH.map_app y
      simp only [weightedSumSquares_apply, QH, comp_apply, Submodule.coe_subtype, smul_eq_mul] at hmap
      exact hmap
    rw [hsum]
    have hBty : B (t • v) y.1 = 0 := by
      rw [map_smul, LinearMap.smul_apply, y.2, smul_zero]
    dsimp only [e1, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [quad_add_eq Q (t • v) y.1, hBty, mul_zero, add_zero, QuadraticMap.map_smul, smul_eq_mul]
    ring
  let iso : Q.IsometryEquiv (weightedSumSquares F (Fin.cons (Q v) b)) :=
    { toLinearEquiv := eTotal
      map_app' := hQmap }
  have hbne : ∀ i, b i ≠ 0 := by
    intro i
    have hAll := weightedSumSquares_weights_ne_zero (anisotropic_of_equiv iso hQ)
    simpa using hAll i.succ
  exact ⟨b, hbne, ⟨iso⟩⟩

private lemma witt_cancel_one {n : ℕ} {c : F} {a b : Fin n → F} (hc : c ≠ 0)
    (h : (weightedSumSquares F (Fin.cons c a)).Equivalent
      (weightedSumSquares F (Fin.cons c b))) :
    (weightedSumSquares F a).Equivalent (weightedSumSquares F b) := by
  let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
  obtain ⟨e⟩ := h
  let Q₁ := weightedSumSquares F (Fin.cons c a)
  let Q₂ := weightedSumSquares F (Fin.cons c b)
  let B₁ := QuadraticMap.associated (R := F) Q₁
  let B₂ := QuadraticMap.associated (R := F) Q₂
  let reflOf : ∀ (u : Fin (n + 1) → F), Q₂ u ≠ 0 → Q₂.IsometryEquiv Q₂ := fun u hu =>
    { toFun := fun x => x - (2 * B₂ u x / Q₂ u) • u
      invFun := fun x => x - (2 * B₂ u x / Q₂ u) • u
      map_add' := fun x y => by
        simp only [map_add, mul_add, add_div, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
        congr 1
        congr 1
        field_simp [hu]
      left_inv := fun x => by
        dsimp only
        have hBuu : B₂ u u = Q₂ u := QuadraticMap.associated_eq_self_apply F Q₂ u
        have hB : B₂ u (x - (2 * B₂ u x / Q₂ u) • u) = -B₂ u x := by
          rw [map_sub, map_smul, hBuu, smul_eq_mul]
          field_simp [hu]
          ring
        rw [hB]
        have hEq : 2 * -B₂ u x / Q₂ u = -(2 * B₂ u x / Q₂ u) := by ring
        rw [hEq, neg_smul, sub_neg_eq_add, sub_add_cancel]
      right_inv := fun x => by
        dsimp only
        have hBuu : B₂ u u = Q₂ u := QuadraticMap.associated_eq_self_apply F Q₂ u
        have hB : B₂ u (x - (2 * B₂ u x / Q₂ u) • u) = -B₂ u x := by
          rw [map_sub, map_smul, hBuu, smul_eq_mul]
          field_simp [hu]
          ring
        rw [hB]
        have hEq : 2 * -B₂ u x / Q₂ u = -(2 * B₂ u x / Q₂ u) := by ring
        rw [hEq, neg_smul, sub_neg_eq_add, sub_add_cancel]
      map_app' := fun x => by
        set t : F := 2 * B₂ u x / Q₂ u
        rw [quad_sub_eq Q₂ x (t • u), QuadraticMap.map_smul, smul_eq_mul]
        have hBxtu : B₂ x (t • u) = t * B₂ u x := by
          rw [map_smul, smul_eq_mul, QuadraticMap.associated_isSymm F Q₂ x u]
        rw [hBxtu]
        simp only [t]
        field_simp [hu]
        ring }
  let negIso : Q₂.IsometryEquiv Q₂ :=
    { toLinearEquiv := LinearEquiv.neg F
      map_app' := fun x => by simp }
  let e0 : Fin (n + 1) → F := Pi.single 0 1
  have hQ1e0 : Q₁ e0 = c := by simp [Q₁, e0, weightedSumSquares_apply, Pi.single_apply]
  have hQ2e0 : Q₂ e0 = c := by simp [Q₂, e0, weightedSumSquares_apply, Pi.single_apply]
  set v : Fin (n + 1) → F := e e0
  have hQ2v : Q₂ v = c := by rw [← hQ1e0]; exact e.map_app e0
  have hsum4 : Q₂ (v - e0) + Q₂ (v + e0) = 4 * c := by
    rw [quad_sub_eq Q₂ v e0, quad_add_eq Q₂ v e0, hQ2v, hQ2e0]
    ring
  have h4c : (4 : F) * c ≠ 0 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero (mul_ne_zero (two_ne_zero (F := F)) (two_ne_zero (F := F))) hc
  have hdisj : Q₂ (v - e0) ≠ 0 ∨ Q₂ (v + e0) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rw [hboth.1, hboth.2, add_zero] at hsum4
    exact h4c hsum4.symm
  have hex : ∃ f : Q₁.IsometryEquiv Q₂, f e0 = e0 := by
    rcases hdisj with hsub | hadd
    · refine ⟨e.trans (reflOf (v - e0) hsub), ?_⟩
      change v - (2 * B₂ (v - e0) v / Q₂ (v - e0)) • (v - e0) = e0
      have hB : 2 * B₂ (v - e0) v = Q₂ (v - e0) := by
        rw [quad_sub_eq Q₂ v e0, map_sub, LinearMap.sub_apply,
          QuadraticMap.associated_eq_self_apply, QuadraticMap.associated_isSymm F Q₂ e0 v,
          hQ2v, hQ2e0]
        ring
      rw [hB, div_self hsub, one_smul, sub_sub_cancel]
    · refine ⟨(e.trans (reflOf (v + e0) hadd)).trans negIso, ?_⟩
      change -(v - (2 * B₂ (v + e0) v / Q₂ (v + e0)) • (v + e0)) = e0
      have hB : 2 * B₂ (v + e0) v = Q₂ (v + e0) := by
        rw [quad_add_eq Q₂ v e0, map_add, LinearMap.add_apply,
          QuadraticMap.associated_eq_self_apply, QuadraticMap.associated_isSymm F Q₂ e0 v,
          hQ2v, hQ2e0]
        ring
      rw [hB, div_self hadd, one_smul]
      abel
  obtain ⟨f, hfe0⟩ := hex
  have hf0 : ∀ x : Fin n → F, f (Fin.cons 0 x) 0 = 0 := by
    intro x
    have hB2 : B₂ e0 (f (Fin.cons 0 x)) = c * f (Fin.cons 0 x) 0 := by
      rw [associated_weightedSumSquares_apply]
      simp [e0, Pi.single_apply]
    have hB1 : B₁ e0 (Fin.cons 0 x) = 0 := by
      rw [associated_weightedSumSquares_apply]
      simp [e0, Pi.single_apply]
    have hEq : B₂ e0 (f (Fin.cons 0 x)) = B₁ e0 (Fin.cons 0 x) := by
      simpa [B₁, B₂, hfe0] using associated_map_isometryEquiv f e0 (Fin.cons 0 x)
    rw [hB2, hB1] at hEq
    exact (mul_eq_zero.mp hEq).resolve_left hc
  have hfsymm_e0 : f.symm e0 = e0 := f.symm_apply_eq.mpr hfe0.symm
  have hfsymm0 : ∀ y : Fin n → F, f.symm (Fin.cons 0 y) 0 = 0 := by
    intro y
    have hB1 : B₁ e0 (f.symm (Fin.cons 0 y)) = c * f.symm (Fin.cons 0 y) 0 := by
      rw [associated_weightedSumSquares_apply]
      simp [e0, Pi.single_apply]
    have hB2 : B₂ e0 (Fin.cons 0 y) = 0 := by
      rw [associated_weightedSumSquares_apply]
      simp [e0, Pi.single_apply]
    have hEq : B₁ e0 (f.symm (Fin.cons 0 y)) = B₂ e0 (Fin.cons 0 y) := by
      simpa [B₁, B₂, hfsymm_e0] using associated_map_isometryEquiv f.symm e0 (Fin.cons 0 y)
    rw [hB1, hB2] at hEq
    exact (mul_eq_zero.mp hEq).resolve_left hc
  have hcons_f : ∀ x : Fin n → F,
      Fin.cons 0 (Fin.tail (f (Fin.cons 0 x))) = f (Fin.cons 0 x) := by
    intro x
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [hf0 x]
    · intro j; rfl
  have hcons_fsymm : ∀ y : Fin n → F,
      Fin.cons 0 (Fin.tail (f.symm (Fin.cons 0 y))) = f.symm (Fin.cons 0 y) := by
    intro y
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [hfsymm0 y]
    · intro j; rfl
  refine ⟨{
    toFun := fun x => Fin.tail (f (Fin.cons 0 x))
    invFun := fun y => Fin.tail (f.symm (Fin.cons 0 y))
    map_add' := fun x y => by
      have hadd : (Fin.cons (0 : F) (x + y) : Fin (n + 1) → F) =
          (Fin.cons (0 : F) x : Fin (n + 1) → F) + (Fin.cons (0 : F) y : Fin (n + 1) → F) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hadd, map_add]
      ext i; rfl
    map_smul' := fun r x => by
      have hsmul : (Fin.cons (0 : F) (r • x) : Fin (n + 1) → F) =
          r • (Fin.cons (0 : F) x : Fin (n + 1) → F) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hsmul, map_smul]
      ext i; rfl
    left_inv := fun x => by
      dsimp only
      rw [hcons_f x, f.symm_apply_apply]
      ext i; rfl
    right_inv := fun y => by
      dsimp only
      rw [hcons_fsymm y, f.apply_symm_apply]
      ext i; rfl
    map_app' := fun x => by
      have h1 : weightedSumSquares F b (Fin.tail (f (Fin.cons 0 x))) =
          Q₂ (Fin.cons 0 (Fin.tail (f (Fin.cons 0 x)))) := by
        simp [Q₂, weightedSumSquares_apply, Fin.sum_univ_succ]
      rw [h1, hcons_f x, f.map_app]
      simp [Q₁, weightedSumSquares_apply, Fin.sum_univ_succ] }⟩

private lemma equiv_hyp_of_totally_isotropic :
    ∀ (k : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (Q : QuadraticForm F V),
      Module.finrank F V = 2 * k →
      Q.Nondegenerate →
      (∃ U : Submodule F V, Module.finrank F U = k ∧ ∀ x ∈ U, Q x = 0) →
      Q.Equivalent (weightedSumSquares F (hypWeights (F := F) k))
  | 0, V, _, _, _, Q, hfin, _, _ => by
    have hsub : Subsingleton V := (Module.finrank_zero_iff (R := F) (M := V)).mp (by omega)
    refine ⟨{
      toFun := fun _ => Fin.elim0
      invFun := fun _ => 0
      map_add' := fun _ _ => by ext i; exact Fin.elim0 i
      map_smul' := fun _ _ => by ext i; exact Fin.elim0 i
      left_inv := fun x => Subsingleton.elim 0 x
      right_inv := fun y => by ext i; exact Fin.elim0 i
      map_app' := fun x => by
        rw [Subsingleton.elim x 0, map_zero]
        simp [weightedSumSquares_apply] }⟩
  | k + 1, V, _, _, _, Q, hfin, hnd, ⟨U, hUfin, hUiso⟩ => by
    let : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero (F := F))
    let B := QuadraticMap.associated (R := F) Q
    have hBker : (LinearMap.ker B) = ⊥ := by
      rw [← QuadraticMap.radical_eq_ker_associated, ← QuadraticMap.nondegenerate_iff_radical_eq_bot]
      exact hnd
    have hBsep : ∀ x : V, (∀ y : V, B x y = 0) → x = 0 := by
      intro x hx
      have hmem : x ∈ LinearMap.ker B := LinearMap.ext hx
      rw [hBker, Submodule.mem_bot] at hmem
      exact hmem
    have hUne : U ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hUfin
      omega
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
    have hQu : Q u = 0 := hUiso u huU
    have hBuu : B u u = 0 := by rw [QuadraticMap.associated_eq_self_apply, hQu]
    have hexw : ∃ w : V, B u w ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (hBsep u h)
    obtain ⟨w, hBuw⟩ := hexw
    let w1 : V := (B u w)⁻¹ • w
    have hBuw1 : B u w1 = 1 := by
      simp [w1, map_smul, smul_eq_mul, inv_mul_cancel₀ hBuw]
    let v : V := w1 - (Q w1 / 2) • u
    have hBuv : B u v = 1 := by
      simp only [v, map_sub, map_smul, hBuw1, hBuu, smul_eq_mul, mul_zero, sub_zero]
    have hBvu : B v u = 1 := by
      rw [QuadraticMap.associated_isSymm F Q v u, hBuv]
    have hQv : Q v = 0 := by
      have hQsmul : Q ((Q w1 / 2) • u) = 0 := by
        rw [QuadraticMap.map_smul, hQu, smul_zero]
      have hBw1u : B w1 ((Q w1 / 2) • u) = Q w1 / 2 := by
        rw [map_smul, QuadraticMap.associated_isSymm F Q w1 u, hBuw1, smul_eq_mul, mul_one]
      change Q (w1 - (Q w1 / 2) • u) = 0
      rw [quad_sub_eq Q w1 ((Q w1 / 2) • u), hQsmul, add_zero]
      change Q w1 - 2 * B w1 ((Q w1 / 2) • u) = 0
      rw [hBw1u]
      have h2 := two_ne_zero (F := F)
      field_simp [h2]
      ring
    have hBvv : B v v = 0 := by rw [QuadraticMap.associated_eq_self_apply, hQv]
    let W : Submodule F V := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
    let e1 : (F × F × W) ≃ₗ[F] V :=
      { toFun := fun p => ((p.1 + p.2.1) / 2) • u + (p.1 - p.2.1) • v + p.2.2.1
        map_add' := fun p q => by
          have h1 : (p.1 + q.1 + (p.2.1 + q.2.1)) / 2 =
              (p.1 + p.2.1) / 2 + (q.1 + q.2.1) / 2 := by ring
          have h2 : p.1 + q.1 - (p.2.1 + q.2.1) = (p.1 - p.2.1) + (q.1 - q.2.1) := by ring
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, h1, h2, add_smul]
          abel
        map_smul' := fun r p => by
          have h1 : (r * p.1 + r * p.2.1) / 2 = r * ((p.1 + p.2.1) / 2) := by ring
          have h2 : r * p.1 - r * p.2.1 = r * (p.1 - p.2.1) := by ring
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul, RingHom.id_apply,
            h1, h2, smul_add, smul_smul]
        invFun := fun x =>
          (B v x + B u x / 2, B v x - B u x / 2,
            ⟨x - B v x • u - B u x • v, by
              refine ⟨?_, ?_⟩
              · change B u (x - B v x • u - B u x • v) = 0
                rw [map_sub, map_sub, map_smul, map_smul, hBuu, hBuv, smul_eq_mul, smul_eq_mul]
                ring
              · change B v (x - B v x • u - B u x • v) = 0
                rw [map_sub, map_sub, map_smul, map_smul, hBvu, hBvv, smul_eq_mul, smul_eq_mul]
                ring⟩)
        left_inv := fun ⟨s, t, ⟨z, hzu, hzv⟩⟩ => by
          have hBz1 : B u z = 0 := hzu
          have hBz2 : B v z = 0 := hzv
          have hBu : B u (((s + t) / 2) • u + (s - t) • v + z) = s - t := by
            simp only [map_add, map_smul, hBuu, hBuv, hBz1, smul_eq_mul]
            ring
          have hBv : B v (((s + t) / 2) • u + (s - t) • v + z) = (s + t) / 2 := by
            simp only [map_add, map_smul, hBvu, hBvv, hBz2, smul_eq_mul]
            ring
          have h2 := two_ne_zero (F := F)
          refine Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))
          · dsimp only; rw [hBu, hBv]; field_simp [h2]; ring
          · dsimp only; rw [hBu, hBv]; field_simp [h2]; ring
          · dsimp only; rw [hBu, hBv]; abel
        right_inv := fun x => by
          have h2 := two_ne_zero (F := F)
          have h1 : (B v x + B u x / 2 + (B v x - B u x / 2)) / 2 = B v x := by
            field_simp [h2]; ring
          have h3 : B v x + B u x / 2 - (B v x - B u x / 2) = B u x := by
            field_simp [h2]; ring
          dsimp only
          rw [h1, h3]
          abel }
    have hfinW : Module.finrank F W = 2 * k := by
      have hp := e1.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hfin] at hp
      omega
    have hWnd : (Q.comp W.subtype).Nondegenerate := by
      rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_associated,
        Submodule.eq_bot_iff]
      intro z hz
      apply Subtype.ext
      apply hBsep z.1
      intro x
      obtain ⟨⟨s, t, z'⟩, rfl⟩ : ∃ p : F × F × W, e1 p = x := ⟨e1.symm x, e1.apply_symm_apply x⟩
      have hzu : B z.1 u = 0 := by rw [QuadraticMap.associated_isSymm F Q z.1 u]; exact z.2.1
      have hzv : B z.1 v = 0 := by rw [QuadraticMap.associated_isSymm F Q z.1 v]; exact z.2.2
      have hzz' : B z.1 z'.1 = 0 := by
        have h1 := congrArg (fun f => f z') hz
        simpa [B, QuadraticMap.associated_comp] using h1
      dsimp only [e1, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_add, map_smul, hzu, hzv, hzz', smul_zero, add_zero]
    let φ : U →ₗ[F] F := (B v).comp U.subtype
    have hφsurj : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      refine ⟨r • ⟨u, huU⟩, ?_⟩
      simp [φ, map_smul, hBvu]
    have hkerfin : Module.finrank F (LinearMap.ker φ) = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφsurj, finrank_top, Module.finrank_self, hUfin] at hrn
      omega
    have hkerW : ∀ x : LinearMap.ker φ, x.1.1 ∈ W := by
      intro x
      refine ⟨?_, x.2⟩
      have hQx : Q x.1.1 = 0 := hUiso x.1.1 x.1.2
      have hQux : Q (u + x.1.1) = 0 := hUiso (u + x.1.1) (U.add_mem huU x.1.2)
      have hadd := quad_add_eq Q u x.1.1
      rw [hQux, hQu, hQx, zero_add, zero_add] at hadd
      exact (mul_eq_zero.mp hadd.symm).resolve_left (two_ne_zero (F := F))
    let ι : LinearMap.ker φ →ₗ[F] W :=
      { toFun := fun x => ⟨x.1.1, hkerW x⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hιinj : Function.Injective ι := by
      intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun z : W => z.1) hxy))
    have hU' : ∃ U' : Submodule F W, Module.finrank F U' = k ∧
        ∀ x ∈ U', (Q.comp W.subtype) x = 0 := by
      refine ⟨LinearMap.range ι, ?_, ?_⟩
      · rw [LinearMap.finrank_range_of_inj hιinj, hkerfin]
      · rintro _ ⟨x, rfl⟩
        exact hUiso x.1.1 x.1.2
    obtain ⟨eW⟩ := equiv_hyp_of_totally_isotropic k (Q.comp W.subtype) hfinW hWnd hU'
    let eFin : (F × F × (Fin (2 * k) → F)) ≃ₗ[F] (Fin (2 * (k + 1)) → F) :=
      { toFun := fun p => Fin.cons p.1 (Fin.cons p.2.1 p.2.2)
        map_add' := fun p q => by
          ext i
          refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun _ => by simp) j) i
        map_smul' := fun r p => by
          ext i
          refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun _ => by simp) j) i
        invFun := fun x => (x 0, x 1, Fin.tail (Fin.tail x))
        left_inv := fun ⟨s, t, y⟩ => by
          refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun i => by simp [Fin.tail]))
        right_inv := fun x => by
          ext i
          refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun l => by simp [Fin.tail]) j) i }
    let eTotal : V ≃ₗ[F] (Fin (2 * (k + 1)) → F) :=
      e1.symm.trans
        (((LinearEquiv.refl F F).prodCongr
          ((LinearEquiv.refl F F).prodCongr eW.toLinearEquiv)).trans eFin)
    refine ⟨{
      toLinearEquiv := eTotal
      map_app' := fun x => by
        change weightedSumSquares F (hypWeights (F := F) (k + 1)) (eTotal x) = Q x
        obtain ⟨⟨s, t, z⟩, rfl⟩ : ∃ p : F × F × W, e1 p = x := ⟨e1.symm x, e1.apply_symm_apply x⟩
        have heTotal : eTotal (e1 (s, t, z)) = Fin.cons s (Fin.cons t (eW z)) := by
          simp [eTotal, eFin]
        rw [heTotal]
        simp only [hypWeights, weightedSumSquares_apply, smul_eq_mul]
        rw [sum_fin_two_mul_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hsum : ∑ i : Fin (2 * k), hypWeights (F := F) k i * (eW z i * eW z i) = Q z.1 := by
          have hmap := eW.map_app z
          simp only [weightedSumSquares_apply, comp_apply, Submodule.coe_subtype, smul_eq_mul] at hmap
          exact hmap
        rw [hsum]
        dsimp only [e1, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        set a : F := (s + t) / 2
        set b : F := s - t
        have hBz : B (a • u + b • v) z.1 = 0 := by
          have hzu : B u z.1 = 0 := z.2.1
          have hzv : B v z.1 = 0 := z.2.2
          simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hzu, hzv,
            smul_zero, add_zero]
        rw [quad_add_eq Q (a • u + b • v) z.1, hBz, mul_zero, add_zero,
          quad_add_eq Q (a • u) (b • v), QuadraticMap.map_smul, QuadraticMap.map_smul,
          hQu, hQv, smul_zero, smul_zero, zero_add, zero_add]
        have hBab : B (a • u) (b • v) = a * b := by
          simp only [map_smul, LinearMap.smul_apply, hBuv, smul_eq_mul, mul_one]
          ring
        rw [hBab]
        simp only [a, b]
        have h2 := two_ne_zero (F := F)
        field_simp [h2]
        ring }⟩

private lemma pair_neg_equiv_hyp {c : F} (hc : c ≠ 0) :
    (weightedSumSquares F ![c, -c]).Equivalent (weightedSumSquares F (hypWeights (F := F) 1)) := by
  have hne : ∀ i : Fin 2, (![c, -c] : Fin 2 → F) i ≠ 0 := by
    intro i; fin_cases i <;> simp [hc]
  have hnd : (weightedSumSquares F ![c, -c]).Nondegenerate := nondegenerate_weightedSumSquares hne
  let T : (Fin 1 → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun y => ![y 0, y 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  have hTinj : Function.Injective T := by
    intro x y hxy
    ext i; fin_cases i
    simpa [T] using congrFun hxy 0
  refine equiv_hyp_of_totally_isotropic 1 (weightedSumSquares F ![c, -c])
    (by simp) hnd ⟨LinearMap.range T, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hTinj, Module.finrank_fin_fun]
  · rintro _ ⟨y, rfl⟩
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, weightedSumSquares_apply, Fin.sum_univ_two,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma pfister3_equiv_hyp {s a b c : F} (hs : s ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hiso : ∃ x : Fin 8 → F, x ≠ 0 ∧
      weightedSumSquares F ![s, s * a, s * b, s * (a * b),
        s * c, s * (c * a), s * (c * b), s * (c * (a * b))] x = 0) :
    (weightedSumSquares F ![s, s * a, s * b, s * (a * b),
        s * c, s * (c * a), s * (c * b), s * (c * (a * b))]).Equivalent
      (weightedSumSquares F (hypWeights (F := F) 4)) := by
  let w : Fin 8 → F := ![s, s * a, s * b, s * (a * b),
    s * c, s * (c * a), s * (c * b), s * (c * (a * b))]
  have hw_ne : ∀ i, w i ≠ 0 := by
    intro i; fin_cases i <;> simp [w, hs, ha, hb, hc]
  have hnd : (weightedSumSquares F w).Nondegenerate := nondegenerate_weightedSumSquares hw_ne
  have hQeq : ∀ y : Fin 8 → F,
      weightedSumSquares F w y =
        s * (quatNorm a b (fun i => y (Fin.castAdd 4 i)) +
             c * quatNorm a b (fun i => y (Fin.natAdd 4 i))) := by
    intro y
    simp only [w, quatNorm, weightedSumSquares_apply, Fin.sum_univ_eight, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change s * (y 0 * y 0) + s * a * (y 1 * y 1) + s * b * (y 2 * y 2) +
        s * (a * b) * (y 3 * y 3) + s * c * (y 4 * y 4) + s * (c * a) * (y 5 * y 5) +
        s * (c * b) * (y 6 * y 6) + s * (c * (a * b)) * (y 7 * y 7) =
      s * (y 0 ^ 2 + a * y 1 ^ 2 + b * y 2 ^ 2 + a * b * y 3 ^ 2 +
        c * (y 4 ^ 2 + a * y 5 ^ 2 + b * y 6 ^ 2 + a * b * y 7 ^ 2))
    ring
  obtain ⟨v, hv_ne, hv0⟩ := hiso
  let p : Fin 4 → F := fun i => v (Fin.castAdd 4 i)
  let q : Fin 4 → F := fun i => v (Fin.natAdd 4 i)
  have hpq0 : quatNorm a b p + c * quatNorm a b q = 0 := by
    have h := hv0
    rw [hQeq v] at h
    exact (mul_eq_zero.mp h).resolve_left hs
  suffices hU : ∃ U : Submodule F (Fin 8 → F),
      Module.finrank F U = 4 ∧ ∀ x ∈ U, weightedSumSquares F w x = 0 by
    exact equiv_hyp_of_totally_isotropic 4 (weightedSumSquares F w) (by simp) hnd hU
  by_cases hnp : quatNorm a b p ≠ 0
  · let T : (Fin 4 → F) →ₗ[F] (Fin 8 → F) :=
      { toFun := fun r => Fin.append (quatMul a b r p) (quatMul a b q (quatConj r))
        map_add' := fun r₁ r₂ => by
          rw [quatMul_add_left, quatConj_add, quatMul_add_right, fin_append_add]
        map_smul' := fun t r => by
          rw [quatMul_smul_left, quatConj_smul, quatMul_smul_right, fin_append_smul]
          rfl }
    have hTinj : Function.Injective T := by
      intro r₁ r₂ hEq
      have hdiff : quatMul a b (r₁ - r₂) p = 0 := by
        have hsub : T (r₁ - r₂) = 0 := by rw [map_sub, hEq, sub_self]
        ext i
        have := congrFun hsub (Fin.castAdd 4 i)
        simpa [T, Fin.append_left] using this
      have hmul := quatMul_mul_conj a b (r₁ - r₂) p
      rw [hdiff] at hmul
      have h0 : quatMul a b 0 (quatConj p) = 0 := by
        ext i; fin_cases i <;> simp [quatMul]
      rw [h0] at hmul
      have hsub0 : r₁ - r₂ = 0 := by
        ext i
        have := congrFun hmul.symm i
        simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
        exact (mul_eq_zero.mp this).resolve_left hnp
      exact sub_eq_zero.mp hsub0
    refine ⟨LinearMap.range T, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hTinj, Module.finrank_fin_fun]
    · rintro _ ⟨r, rfl⟩
      rw [hQeq]
      have hL : (fun i => T r (Fin.castAdd 4 i)) = quatMul a b r p :=
        funext fun i => Fin.append_left _ _ i
      have hR : (fun i => T r (Fin.natAdd 4 i)) = quatMul a b q (quatConj r) :=
        funext fun i => Fin.append_right _ _ i
      rw [hL, hR, quatNorm_mul, quatNorm_mul, quatNorm_conj]
      have : quatNorm a b r * quatNorm a b p + c * (quatNorm a b q * quatNorm a b r) =
          quatNorm a b r * (quatNorm a b p + c * quatNorm a b q) := by ring
      rw [this, hpq0, mul_zero, mul_zero]
  · push Not at hnp
    have hnq : quatNorm a b q = 0 := by
      rw [hnp, zero_add] at hpq0
      exact (mul_eq_zero.mp hpq0).resolve_left hc
    have hexz : ∃ z : Fin 4 → F, z ≠ 0 ∧ quatNorm a b z = 0 := by
      by_cases hp0 : p ≠ 0
      · exact ⟨p, hp0, hnp⟩
      · push Not at hp0
        refine ⟨q, ?_, hnq⟩
        intro hq0
        apply hv_ne
        ext i
        change v i = 0
        refine Fin.addCases (m := 4) (n := 4) (fun j => ?_) (fun j => ?_) i
        · exact congrFun hp0 j
        · exact congrFun hq0 j
    obtain ⟨z, hz_ne, hz0⟩ := hexz
    by_cases hz01 : z 0 ^ 2 + a * z 1 ^ 2 ≠ 0
    · let S : (Fin 2 → F) →ₗ[F] (Fin 4 → F) :=
        { toFun := fun t => quatMul a b ![t 0, t 1, 0, 0] z
          map_add' := fun t₁ t₂ => by
            have hadd : (![(t₁ + t₂) 0, (t₁ + t₂) 1, 0, 0] : Fin 4 → F) =
                ![t₁ 0, t₁ 1, 0, 0] + ![t₂ 0, t₂ 1, 0, 0] := by
              ext i; fin_cases i <;> simp
            rw [hadd, quatMul_add_left]
          map_smul' := fun r t => by
            have hsmul : (![(r • t) 0, (r • t) 1, 0, 0] : Fin 4 → F) =
                r • ![t 0, t 1, 0, 0] := by
              ext i; fin_cases i <;> simp
            rw [hsmul, quatMul_smul_left]
            rfl }
      have hSinj : Function.Injective S := by
        intro t₁ t₂ hEq
        have hsub : S (t₁ - t₂) = 0 := by rw [map_sub, hEq, sub_self]
        have h0 := congrFun hsub 0
        have h1 := congrFun hsub 1
        simp only [S, LinearMap.coe_mk, AddHom.coe_mk, quatMul, Pi.sub_apply, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1
        have hd0 : (z 0 ^ 2 + a * z 1 ^ 2) * (t₁ 0 - t₂ 0) = 0 := by
          linear_combination z 0 * h0 + a * z 1 * h1
        have hd1 : (z 0 ^ 2 + a * z 1 ^ 2) * (t₁ 1 - t₂ 1) = 0 := by
          linear_combination (-z 1) * h0 + z 0 * h1
        ext i
        fin_cases i
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hz01)
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hz01)
      have hSiso : ∀ t : Fin 2 → F, quatNorm a b (S t) = 0 := by
        intro t
        simp only [S, LinearMap.coe_mk, AddHom.coe_mk, quatNorm_mul, hz0, mul_zero]
      let T : (Fin 4 → F) →ₗ[F] (Fin 8 → F) :=
        { toFun := fun r => Fin.append (S ![r 0, r 1]) (S ![r 2, r 3])
          map_add' := fun r₁ r₂ => by
            have h1 : (![(r₁ + r₂) 0, (r₁ + r₂) 1] : Fin 2 → F) =
                ![r₁ 0, r₁ 1] + ![r₂ 0, r₂ 1] := by ext i; fin_cases i <;> simp
            have h2 : (![(r₁ + r₂) 2, (r₁ + r₂) 3] : Fin 2 → F) =
                ![r₁ 2, r₁ 3] + ![r₂ 2, r₂ 3] := by ext i; fin_cases i <;> simp
            rw [h1, h2, map_add, map_add, fin_append_add]
          map_smul' := fun k r => by
            have h1 : (![(k • r) 0, (k • r) 1] : Fin 2 → F) = k • ![r 0, r 1] := by
              ext i; fin_cases i <;> simp
            have h2 : (![(k • r) 2, (k • r) 3] : Fin 2 → F) = k • ![r 2, r 3] := by
              ext i; fin_cases i <;> simp
            rw [h1, h2, map_smul, map_smul, fin_append_smul]
            rfl }
      have hTinj : Function.Injective T := by
        intro r₁ r₂ hEq
        have hL : S ![r₁ 0, r₁ 1] = S ![r₂ 0, r₂ 1] :=
          funext fun j => by
            have h := congrFun hEq (Fin.castAdd 4 j)
            simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left] at h
            exact h
        have hR : S ![r₁ 2, r₁ 3] = S ![r₂ 2, r₂ 3] :=
          funext fun j => by
            have h := congrFun hEq (Fin.natAdd 4 j)
            simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right] at h
            exact h
        have hL' := hSinj hL
        have hR' := hSinj hR
        ext i
        fin_cases i
        · simpa using congrFun hL' 0
        · simpa using congrFun hL' 1
        · simpa using congrFun hR' 0
        · simpa using congrFun hR' 1
      refine ⟨LinearMap.range T, ?_, ?_⟩
      · rw [LinearMap.finrank_range_of_inj hTinj, Module.finrank_fin_fun]
      · rintro _ ⟨r, rfl⟩
        rw [hQeq]
        have hL : (fun i => T r (Fin.castAdd 4 i)) = S ![r 0, r 1] :=
          funext fun i => Fin.append_left _ _ i
        have hR : (fun i => T r (Fin.natAdd 4 i)) = S ![r 2, r 3] :=
          funext fun i => Fin.append_right _ _ i
        rw [hL, hR, hSiso, hSiso, mul_zero, add_zero, mul_zero]
    · push Not at hz01
      have hz23 : z 2 ^ 2 + a * z 3 ^ 2 = 0 := by
        have h : b * (z 2 ^ 2 + a * z 3 ^ 2) = 0 := by
          simp only [quatNorm] at hz0
          linear_combination hz0 - hz01
        exact (mul_eq_zero.mp h).resolve_left hb
      have hex2 : ∃ u0 u1 : F, (u0 ≠ 0 ∨ u1 ≠ 0) ∧ u0 ^ 2 + a * u1 ^ 2 = 0 := by
        by_cases h01 : z 0 ≠ 0 ∨ z 1 ≠ 0
        · exact ⟨z 0, z 1, h01, hz01⟩
        · push Not at h01
          refine ⟨z 2, z 3, ?_, hz23⟩
          by_contra h23
          push Not at h23
          apply hz_ne
          ext i
          fin_cases i
          · exact h01.1
          · exact h01.2
          · exact h23.1
          · exact h23.2
      obtain ⟨u0, u1, hu01, hu_sq⟩ := hex2
      let T : (Fin 4 → F) →ₗ[F] (Fin 8 → F) :=
        { toFun := fun r i => r ⟨i.val / 2, by omega⟩ * (if i.val % 2 = 0 then u0 else u1)
          map_add' := fun r₁ r₂ => by
            ext i
            dsimp only [Pi.add_apply]
            ring
          map_smul' := fun k r => by
            ext i
            dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      have hTinj : Function.Injective T := by
        intro r₁ r₂ hEq
        ext i
        rcases hu01 with hu0 | hu1
        · have h := congrFun hEq ⟨2 * i.val, by omega⟩
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at h
          have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin 4) = i := by
            ext; dsimp only; omega
          have hmod : (2 * i.val) % 2 = 0 := by omega
          simp only [hdiv, hmod, ↓reduceIte] at h
          exact mul_right_cancel₀ hu0 h
        · have h := congrFun hEq ⟨2 * i.val + 1, by omega⟩
          simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at h
          have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin 4) = i := by
            ext; dsimp only; omega
          have hmod : ¬ (2 * i.val + 1) % 2 = 0 := by omega
          simp only [hdiv, hmod, ↓reduceIte] at h
          exact mul_right_cancel₀ hu1 h
      refine ⟨LinearMap.range T, ?_, ?_⟩
      · rw [LinearMap.finrank_range_of_inj hTinj, Module.finrank_fin_fun]
      · rintro _ ⟨r, rfl⟩
        simp only [w, T, LinearMap.coe_mk, AddHom.coe_mk, weightedSumSquares_apply,
          Fin.sum_univ_eight, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        norm_num
        linear_combination s * (r 0 ^ 2 + b * r 1 ^ 2 + c * r 2 ^ 2 + b * c * r 3 ^ 2) * hu_sq

end PrivateHelpers

theorem u_invariant_values.variants.not_three : ¬ IsUInvariant 3 := by
  rintro ⟨F, _, _, hF⟩
  obtain ⟨Q, hQaniso, _⟩ := hF.1
  obtain ⟨a, ha_ne, ⟨eQ⟩⟩ := diag_of_anisotropic Q hQaniso
  have ha_aniso : (weightedSumSquares F a).Anisotropic := anisotropic_of_equiv eQ hQaniso
  have ha0 : a 0 ≠ 0 := ha_ne 0
  let u : F := a 1 / a 0
  let v : F := a 2 / a 0
  have hu : u ≠ 0 := div_ne_zero (ha_ne 1) ha0
  have hv : v ≠ 0 := div_ne_zero (ha_ne 2) ha0
  have h1uv_aniso : (weightedSumSquares F ![1, u, v]).Anisotropic := by
    intro x hx
    have hmul : weightedSumSquares F a x = 0 := by
      simp only [weightedSumSquares_apply, Fin.sum_univ_three, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx ⊢
      have h1 : a 1 = a 0 * u := by simp [u, mul_div_cancel₀ _ ha0]
      have h2 : a 2 = a 0 * v := by simp [v, mul_div_cancel₀ _ ha0]
      rw [h1, h2]
      linear_combination a 0 * hx
    exact ha_aniso x hmul
  let w4 : Fin 4 → F := ![1, u, v, u * v]
  have hw4_ne : ∀ i, w4 i ≠ 0 := by
    intro i
    fin_cases i <;> simp [w4, hu, hv]
  obtain ⟨x, hx_ne, hx0⟩ := exists_isotropic_weightedSumSquares hF (by omega) w4 hw4_ne
  simp only [weightedSumSquares_apply, Fin.sum_univ_four, smul_eq_mul, w4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx0
  set s : F := x 2 * x 2 + u * (x 3 * x 3)
  by_cases hs : s = 0
  · by_cases h23 : x 2 = 0 ∧ x 3 = 0
    · have h01 : ![x 0, x 1, (0 : F)] ≠ 0 := by
        intro h0
        apply hx_ne
        ext i
        fin_cases i
        · simpa using congrFun h0 0
        · simpa using congrFun h0 1
        · exact h23.1
        · exact h23.2
      have hval : weightedSumSquares F ![1, u, v] ![x 0, x 1, 0] = 0 := by
        simp only [weightedSumSquares_apply, Fin.sum_univ_three, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [h23.1, h23.2] at hx0
        linear_combination hx0
      exact h01 (h1uv_aniso _ hval)
    · have h23' : ![x 2, x 3, (0 : F)] ≠ 0 := by
        intro h0
        apply h23
        exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩
      have hval : weightedSumSquares F ![1, u, v] ![x 2, x 3, 0] = 0 := by
        simp only [weightedSumSquares_apply, Fin.sum_univ_three, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination hs
      exact h23' (h1uv_aniso _ hval)
  · let y : Fin 3 → F := ![x 0 * x 2 + u * x 1 * x 3, x 1 * x 2 - x 0 * x 3, s]
    have hy_ne : y ≠ 0 := by
      intro hy0
      exact hs (by simpa [y] using congrFun hy0 2)
    have hy_val : weightedSumSquares F ![1, u, v] y = 0 := by
      simp only [weightedSumSquares_apply, Fin.sum_univ_three, smul_eq_mul, y, s,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (x 2 * x 2 + u * (x 3 * x 3)) * hx0
    exact hy_ne (h1uv_aniso y hy_val)

theorem u_invariant_values.variants.not_five : ¬ IsUInvariant 5 := by
  rintro ⟨F, _, _, hF⟩
  obtain ⟨Q, hQaniso, _⟩ := hF.1
  obtain ⟨a, ha_ne, ⟨eQ⟩⟩ := diag_of_anisotropic Q hQaniso
  have ha_aniso : (weightedSumSquares F a).Anisotropic := anisotropic_of_equiv eQ hQaniso
  let d : F := ∏ i : Fin 5, a i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha_ne i
  have hw6_ne : ∀ i : Fin 6, (Fin.cons (-d) a : Fin 6 → F) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [hd]
    · intro j; simpa using ha_ne j
  obtain ⟨z, hz_ne, hz0⟩ :=
    exists_isotropic_weightedSumSquares hF (by omega) (Fin.cons (-d) a) hw6_ne
  have hz_head : z 0 ≠ 0 := by
    intro h0
    have htail_ne : Fin.tail z ≠ 0 := by
      intro ht
      apply hz_ne
      ext i
      refine Fin.cases h0 ?_ i
      intro j
      simpa [Fin.tail] using congrFun ht j
    have htail_val : weightedSumSquares F a (Fin.tail z) = 0 := by
      rw [weightedSumSquares_apply, Fin.sum_univ_succ] at hz0
      simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul, h0, mul_zero, zero_add] at hz0
      simpa only [weightedSumSquares_apply, Fin.tail, smul_eq_mul] using hz0
    exact htail_ne (ha_aniso _ htail_val)
  let v0 : Fin 5 → F := (z 0)⁻¹ • Fin.tail z
  have hv0_val : weightedSumSquares F a v0 = d := by
    rw [weightedSumSquares_apply, Fin.sum_univ_succ] at hz0
    simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul] at hz0
    have hsum : ∑ i : Fin 5, a i * (z i.succ * z i.succ) = d * (z 0 * z 0) := by
      linear_combination hz0
    simp only [weightedSumSquares_apply, v0, Pi.smul_apply, Fin.tail, smul_eq_mul]
    have hfac : ∑ i : Fin 5, a i * ((z 0)⁻¹ * z i.succ * ((z 0)⁻¹ * z i.succ)) =
        (z 0)⁻¹ ^ 2 * ∑ i : Fin 5, a i * (z i.succ * z i.succ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hfac, hsum]
    field_simp [hz_head]
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv0_val
    exact hd hv0_val.symm
  obtain ⟨b, hb_ne, hsplit⟩ := split_off_represented ha_aniso hv0_ne
  rw [hv0_val] at hsplit
  obtain ⟨eSplit⟩ := hsplit
  have hdb_aniso : (weightedSumSquares F (Fin.cons d b)).Anisotropic :=
    anisotropic_of_equiv eSplit ha_aniso
  obtain ⟨t, ht_ne, hdet⟩ := det_equiv_weightedSumSquares ⟨eSplit⟩
  rw [Fin.prod_univ_succ, Fin.cons_zero] at hdet
  simp only [Fin.cons_succ] at hdet
  have hprod_b : ∏ i : Fin 4, b i = t ^ 2 := by
    exact mul_left_cancel₀ hd (by linear_combination hdet)
  have hb0 : b 0 ≠ 0 := hb_ne 0
  have hb1 : b 1 ≠ 0 := hb_ne 1
  have hb2 : b 2 ≠ 0 := hb_ne 2
  have hb3 : b 3 ≠ 0 := hb_ne 3
  let u : F := b 1 / b 0
  let v : F := b 2 / b 0
  let c : F := d / b 0
  let k : F := t / (b 1 * b 2)
  have hu : u ≠ 0 := div_ne_zero hb1 hb0
  have hv : v ≠ 0 := div_ne_zero hb2 hb0
  have hc : c ≠ 0 := div_ne_zero hd hb0
  have hk : k ≠ 0 := div_ne_zero ht_ne (mul_ne_zero hb1 hb2)
  have hb3_eq : b 3 = b 0 * (u * v) * k ^ 2 := by
    rw [Fin.prod_univ_four] at hprod_b
    have hmul : b 0 * b 1 * b 2 * b 3 = t ^ 2 := by linear_combination hprod_b
    simp only [u, v, k]
    field_simp [hb0, hb1, hb2]
    linear_combination hmul
  have h5_aniso : (weightedSumSquares F ![1, u, v, u * v, c]).Anisotropic := by
    intro y hy
    let y' : Fin 5 → F := Fin.cons (y 4) ![y 0, y 1, y 2, y 3 / k]
    have hy'0 : weightedSumSquares F (Fin.cons d b) y' = 0 := by
      simp only [weightedSumSquares_apply, Fin.sum_univ_five, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy
      rw [weightedSumSquares_apply, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul, y']
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : b 1 = b 0 * u := by simp [u, mul_div_cancel₀ _ hb0]
      have h2 : b 2 = b 0 * v := by simp [v, mul_div_cancel₀ _ hb0]
      have hd' : d = b 0 * c := by simp [c, mul_div_cancel₀ _ hb0]
      rw [h1, h2, hd', hb3_eq]
      have h3 : b 0 * (u * v) * k ^ 2 * (y 3 / k * (y 3 / k)) = b 0 * (u * v) * (y 3 * y 3) := by
        field_simp [hk]
      rw [h3]
      linear_combination b 0 * hy
    have hy'eq := hdb_aniso y' hy'0
    ext i
    fin_cases i
    · simpa [y'] using congrFun hy'eq 1
    · simpa [y'] using congrFun hy'eq 2
    · simpa [y'] using congrFun hy'eq 3
    · have h30 : y 3 / k = 0 := by simpa [y'] using congrFun hy'eq 4
      exact (div_eq_zero_iff.mp h30).resolve_right hk
    · simpa [y'] using congrFun hy'eq 0
  let w6 : Fin 6 → F := ![1, u, v, u * v, c, c * u]
  have hw6_ne' : ∀ i, w6 i ≠ 0 := by
    intro i
    fin_cases i <;> simp [w6, hu, hv, hc]
  obtain ⟨x, hx_ne, hx0⟩ := exists_isotropic_weightedSumSquares hF (by omega) w6 hw6_ne'
  simp only [weightedSumSquares_apply, Fin.sum_univ_six, smul_eq_mul, w6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx0
  set s : F := x 4 * x 4 + u * (x 5 * x 5)
  by_cases hs : s = 0
  · by_cases h45 : x 4 = 0 ∧ x 5 = 0
    · have h03 : ![x 0, x 1, x 2, x 3, (0 : F)] ≠ 0 := by
        intro h0
        apply hx_ne
        ext i
        fin_cases i
        · simpa using congrFun h0 0
        · simpa using congrFun h0 1
        · simpa using congrFun h0 2
        · simpa using congrFun h0 3
        · exact h45.1
        · exact h45.2
      have hval : weightedSumSquares F ![1, u, v, u * v, c] ![x 0, x 1, x 2, x 3, 0] = 0 := by
        simp only [weightedSumSquares_apply, Fin.sum_univ_five, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [h45.1, h45.2] at hx0
        linear_combination hx0
      exact h03 (h5_aniso _ hval)
    · have h45' : ![x 4, x 5, (0 : F), 0, 0] ≠ 0 := by
        intro h0
        apply h45
        exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩
      have hval : weightedSumSquares F ![1, u, v, u * v, c] ![x 4, x 5, 0, 0, 0] = 0 := by
        simp only [weightedSumSquares_apply, Fin.sum_univ_five, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination hs
      exact h45' (h5_aniso _ hval)
  · let y : Fin 5 → F :=
      ![x 0 * x 4 + u * x 1 * x 5, x 1 * x 4 - x 0 * x 5,
        x 2 * x 4 + u * x 3 * x 5, x 3 * x 4 - x 2 * x 5, s]
    have hy_ne : y ≠ 0 := by
      intro hy0
      exact hs (by simpa [y] using congrFun hy0 4)
    have hy_val : weightedSumSquares F ![1, u, v, u * v, c] y = 0 := by
      simp only [weightedSumSquares_apply, Fin.sum_univ_five, smul_eq_mul, y, s,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (x 4 * x 4 + u * (x 5 * x 5)) * hx0
    exact hy_ne (h5_aniso y hy_val)

theorem u_invariant_values.variants.not_seven : ¬ IsUInvariant 7 := by
  rintro ⟨F, _, _, hF⟩
  obtain ⟨Q, hQaniso, _⟩ := hF.1
  obtain ⟨a, ha_ne, ⟨eQ⟩⟩ := diag_of_anisotropic Q hQaniso
  have ha_aniso : (weightedSumSquares F a).Anisotropic := anisotropic_of_equiv eQ hQaniso
  let d : F := ∏ i : Fin 7, a i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha_ne i
  have hw8_ne : ∀ i : Fin 8, (Fin.cons d a : Fin 8 → F) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [hd]
    · intro j; simpa using ha_ne j
  obtain ⟨z, hz_ne, hz0⟩ :=
    exists_isotropic_weightedSumSquares hF (by omega) (Fin.cons d a) hw8_ne
  have hz_head : z 0 ≠ 0 := by
    intro h0
    have htail_ne : Fin.tail z ≠ 0 := by
      intro ht
      apply hz_ne
      ext i
      refine Fin.cases h0 ?_ i
      intro j
      simpa [Fin.tail] using congrFun ht j
    have htail_val : weightedSumSquares F a (Fin.tail z) = 0 := by
      rw [weightedSumSquares_apply, Fin.sum_univ_succ] at hz0
      simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul, h0, mul_zero, zero_add] at hz0
      simpa only [weightedSumSquares_apply, Fin.tail, smul_eq_mul] using hz0
    exact htail_ne (ha_aniso _ htail_val)
  let v0 : Fin 7 → F := (z 0)⁻¹ • Fin.tail z
  have hv0_val : weightedSumSquares F a v0 = -d := by
    rw [weightedSumSquares_apply, Fin.sum_univ_succ] at hz0
    simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul] at hz0
    have hsum : ∑ i : Fin 7, a i * (z i.succ * z i.succ) = -d * (z 0 * z 0) := by
      linear_combination hz0
    simp only [weightedSumSquares_apply, v0, Pi.smul_apply, Fin.tail, smul_eq_mul]
    have hfac : ∑ i : Fin 7, a i * ((z 0)⁻¹ * z i.succ * ((z 0)⁻¹ * z i.succ)) =
        (z 0)⁻¹ ^ 2 * ∑ i : Fin 7, a i * (z i.succ * z i.succ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hfac, hsum]
    field_simp [hz_head]
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv0_val
    exact neg_ne_zero.mpr hd hv0_val.symm
  obtain ⟨b, hb_ne, hsplit⟩ := split_off_represented ha_aniso hv0_ne
  rw [hv0_val] at hsplit
  obtain ⟨eSplit⟩ := hsplit
  have hdb_aniso : (weightedSumSquares F (Fin.cons (-d) b)).Anisotropic :=
    anisotropic_of_equiv eSplit ha_aniso
  obtain ⟨t, ht_ne, hdet⟩ := det_equiv_weightedSumSquares ⟨eSplit⟩
  rw [Fin.prod_univ_succ, Fin.cons_zero] at hdet
  simp only [Fin.cons_succ] at hdet
  have hprod_b : ∏ i : Fin 6, b i = -(t ^ 2) := by
    exact mul_left_cancel₀ hd (by linear_combination -hdet)
  have hb0 : b 0 ≠ 0 := hb_ne 0
  have hb1 : b 1 ≠ 0 := hb_ne 1
  have hb2 : b 2 ≠ 0 := hb_ne 2
  have hb3 : b 3 ≠ 0 := hb_ne 3
  have hb4 : b 4 ≠ 0 := hb_ne 4
  have hb5 : b 5 ≠ 0 := hb_ne 5
  let c : F := b 0 * b 1 * b 2
  let x : F := d / b 0
  let u₁ : F := b 1 / b 0
  let v₁ : F := b 2 / b 0
  let u₂ : F := b 4 / b 3
  let v₂ : F := b 5 / b 3
  let k₂ : F := c * b 3 / t
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hb0 hb1) hb2
  have hx : x ≠ 0 := div_ne_zero hd hb0
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  have hu₁ : u₁ ≠ 0 := div_ne_zero hb1 hb0
  have hv₁ : v₁ ≠ 0 := div_ne_zero hb2 hb0
  have hu₂ : u₂ ≠ 0 := div_ne_zero hb4 hb3
  have hv₂ : v₂ ≠ 0 := div_ne_zero hb5 hb3
  have hk₂ : k₂ ≠ 0 := div_ne_zero (mul_ne_zero hc hb3) ht_ne
  let w₁₂ : Fin 12 → F := Fin.append b (fun i => -x * b i)
  let w₁ : Fin 8 → F := ![b 0, b 1, b 2, c, -x * b 0, -x * b 1, -x * b 2, -x * c]
  let w₂ : Fin 8 → F := ![b 3, b 4, b 5, -c, -x * b 3, -x * b 4, -x * b 5, x * c]
  let p₁ : Fin 8 → F :=
    ![b 0, b 0 * u₁, b 0 * v₁, b 0 * (u₁ * v₁),
      b 0 * (-x), b 0 * (-x * u₁), b 0 * (-x * v₁), b 0 * (-x * (u₁ * v₁))]
  let p₂ : Fin 8 → F :=
    ![b 3, b 3 * u₂, b 3 * v₂, b 3 * (u₂ * v₂),
      b 3 * (-x), b 3 * (-x * u₂), b 3 * (-x * v₂), b 3 * (-x * (u₂ * v₂))]
  have hw₁_equiv_p₁ : (weightedSumSquares F w₁).Equivalent (weightedSumSquares F p₁) := by
    let s₁ : Fin 8 → Fˣ := ![1, 1, 1, Units.mk0 (b 0) hb0, 1, 1, 1, Units.mk0 (b 0) hb0]
    refine ⟨QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares s₁ ?_⟩
    intro i
    fin_cases i <;>
      simp [w₁, p₁, s₁, u₁, v₁, c] <;>
      field_simp [hb0]
  have hw₂_equiv_p₂ : (weightedSumSquares F w₂).Equivalent (weightedSumSquares F p₂) := by
    let s₂ : Fin 8 → Fˣ := ![1, 1, 1, Units.mk0 k₂ hk₂, 1, 1, 1, Units.mk0 k₂ hk₂]
    refine ⟨QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares s₂ ?_⟩
    have hprod6 : c * b 3 * b 4 * b 5 = -(t ^ 2) := by
      rw [Fin.prod_univ_six] at hprod_b
      simp only [c]
      linear_combination hprod_b
    have hk3 : b 3 * (u₂ * v₂) * k₂ ^ 2 = -c := by
      have h1 : b 3 * (u₂ * v₂) * k₂ ^ 2 = c * (c * b 3 * b 4 * b 5) / t ^ 2 := by
        simp only [u₂, v₂, k₂]
        field_simp [hb3, ht_ne]
      rw [h1, hprod6]
      field_simp [ht_ne]
    have hk7 : b 3 * (-x * (u₂ * v₂)) * k₂ ^ 2 = x * c := by
      linear_combination (-x) * hk3
    intro i
    fin_cases i
    · simp [w₂, p₂, s₂]
    · simp [w₂, p₂, s₂, u₂, mul_div_cancel₀ _ hb3]
    · simp [w₂, p₂, s₂, v₂, mul_div_cancel₀ _ hb3]
    · simpa [w₂, p₂, s₂] using hk3
    · simp [w₂, p₂, s₂]; ring
    · simp [w₂, p₂, s₂, u₂]; field_simp [hb3]
    · simp [w₂, p₂, s₂, v₂]; field_simp [hb3]
    · simpa [w₂, p₂, s₂] using hk7
  have hp₁_ne : ∀ i, p₁ i ≠ 0 := by
    intro i; fin_cases i <;> simp [p₁, hb0, hu₁, hv₁, hx]
  have hp₂_ne : ∀ i, p₂ i ≠ 0 := by
    intro i; fin_cases i <;> simp [p₂, hb3, hu₂, hv₂, hx]
  have hp₁_hyp : (weightedSumSquares F p₁).Equivalent (weightedSumSquares F (hypWeights (F := F) 4)) :=
    pfister3_equiv_hyp hb0 hu₁ hv₁ hnx
      (exists_isotropic_weightedSumSquares hF (by omega) p₁ hp₁_ne)
  have hp₂_hyp : (weightedSumSquares F p₂).Equivalent (weightedSumSquares F (hypWeights (F := F) 4)) :=
    pfister3_equiv_hyp hb3 hu₂ hv₂ hnx
      (exists_isotropic_weightedSumSquares hF (by omega) p₂ hp₂_ne)
  have hw₁_hyp : (weightedSumSquares F w₁).Equivalent (weightedSumSquares F (hypWeights (F := F) 4)) :=
    hw₁_equiv_p₁.trans hp₁_hyp
  have hw₂_hyp : (weightedSumSquares F w₂).Equivalent (weightedSumSquares F (hypWeights (F := F) 4)) :=
    hw₂_equiv_p₂.trans hp₂_hyp
  let wL : Fin 16 → F := Fin.append ![c, -c] (Fin.append ![-x * c, x * c] w₁₂)
  let σ : Equiv.Perm (Fin 16) :=
    { toFun := ![4, 5, 6, 0, 10, 11, 12, 2, 7, 8, 9, 1, 13, 14, 15, 3]
      invFun := ![3, 11, 7, 15, 0, 1, 2, 8, 9, 10, 4, 5, 6, 12, 13, 14]
      left_inv := by decide
      right_inv := by decide }
  have hperm_eq : wL ∘ σ = Fin.append w₁ w₂ := by
    ext i
    fin_cases i <;>
      simp [wL, w₁₂, w₁, w₂, σ, Fin.append, Fin.addCases]
  have hwL_equiv_w12 : (weightedSumSquares F wL).Equivalent
      (weightedSumSquares F (Fin.append w₁ w₂)) := by
    refine (weightedSumSquares_equiv_perm wL σ).trans ?_
    exact ⟨QuadraticForm.weightedSumSquaresCongr hperm_eq⟩
  have hhyp1_c : (weightedSumSquares F (hypWeights (F := F) 1)).Equivalent
      (weightedSumSquares F ![c, -c]) := (pair_neg_equiv_hyp hc).symm
  have hhyp1_nxc : (weightedSumSquares F (hypWeights (F := F) 1)).Equivalent
      (weightedSumSquares F ![-x * c, x * c]) := by
    have h1 : (![-x * c, -(-x * c)] : Fin 2 → F) = ![-x * c, x * c] := by
      ext i; fin_cases i <;> simp
    refine (pair_neg_equiv_hyp (mul_ne_zero hnx hc)).symm.trans ?_
    exact ⟨QuadraticForm.weightedSumSquaresCongr h1⟩
  have hstep1 : (weightedSumSquares F (Fin.append (hypWeights (F := F) 1)
      (Fin.append (hypWeights (F := F) 1) w₁₂))).Equivalent
      (weightedSumSquares F wL) :=
    equiv_append hhyp1_c (equiv_append hhyp1_nxc (QuadraticMap.Equivalent.refl _))
  have hstep2 : (weightedSumSquares F (Fin.append w₁ w₂)).Equivalent
      (weightedSumSquares F (Fin.append (hypWeights (F := F) 4) (hypWeights (F := F) 4))) :=
    equiv_append hw₁_hyp hw₂_hyp
  have hcons4_eq : Fin.cons (1 : F) (Fin.cons (-1) (Fin.cons 1 (Fin.cons (-1) w₁₂))) =
      Fin.append (hypWeights (F := F) 1) (Fin.append (hypWeights (F := F) 1) w₁₂) := by
    ext i
    fin_cases i <;> rfl
  have hhyp8_eq : Fin.append (hypWeights (F := F) 4) (hypWeights (F := F) 4) =
      hypWeights (F := F) 8 := by
    ext i
    fin_cases i <;> rfl
  have h16 : (weightedSumSquares F (Fin.cons 1 (Fin.cons (-1) (Fin.cons 1 (Fin.cons (-1) w₁₂))))).Equivalent
      (weightedSumSquares F (hypWeights (F := F) 8)) := by
    have hcons4 : (weightedSumSquares F (Fin.cons (1 : F) (Fin.cons (-1) (Fin.cons 1 (Fin.cons (-1) w₁₂))))).Equivalent
        (weightedSumSquares F (Fin.append (hypWeights (F := F) 1)
          (Fin.append (hypWeights (F := F) 1) w₁₂))) :=
      ⟨QuadraticForm.weightedSumSquaresCongr hcons4_eq⟩
    exact hcons4.trans (hstep1.trans (hwL_equiv_w12.trans
      (hstep2.trans ⟨QuadraticForm.weightedSumSquaresCongr hhyp8_eq⟩)))
  have h12 : (weightedSumSquares F w₁₂).Equivalent
      (weightedSumSquares F (hypWeights (F := F) 6)) := by
    have hc1 := witt_cancel_one (one_ne_zero (α := F)) h16
    have hc2 := witt_cancel_one (neg_ne_zero.mpr (one_ne_zero (α := F))) hc1
    have hc3 := witt_cancel_one (one_ne_zero (α := F)) hc2
    exact witt_cancel_one (neg_ne_zero.mpr (one_ne_zero (α := F))) hc3
  obtain ⟨e12⟩ := h12
  obtain ⟨Uhyp, hUhyp_fin, hUhyp_iso⟩ := hyp_has_totIso (F := F) 6
  let U : Submodule F (Fin 12 → F) := Uhyp.map e12.symm.toLinearEquiv.toLinearMap
  have hUfin : Module.finrank F U = 6 := by
    rw [LinearEquiv.finrank_map_eq, hUhyp_fin]
  have hUiso : ∀ y ∈ U, weightedSumSquares F w₁₂ y = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    change weightedSumSquares F w₁₂ (e12.symm y) = 0
    rw [e12.symm.map_app]
    exact hUhyp_iso y hy
  let emb7 : (Fin 7 → F) →ₗ[F] (Fin 12 → F) :=
    { toFun := fun y i => if h : i.val < 7 then y ⟨i.val, h⟩ else 0
      map_add' := fun y₁ y₂ => by ext i; by_cases h : i.val < 7 <;> simp [h]
      map_smul' := fun r y => by ext i; by_cases h : i.val < 7 <;> simp [h] }
  have hemb7_inj : Function.Injective emb7 := by
    intro y₁ y₂ hEq
    ext j
    have := congrFun hEq ⟨j.val, by omega⟩
    simpa [emb7, j.isLt] using this
  let L : Submodule F (Fin 12 → F) := LinearMap.range emb7
  have hLfin : Module.finrank F L = 7 := by
    rw [LinearMap.finrank_range_of_inj hemb7_inj, Module.finrank_fin_fun]
  have hinf_pos : 0 < Module.finrank F (U ⊓ L : Submodule F (Fin 12 → F)) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U L
    have hle : Module.finrank F (U ⊔ L : Submodule F (Fin 12 → F)) ≤ 12 := by
      have := Submodule.finrank_le (U ⊔ L)
      rwa [Module.finrank_fin_fun] at this
    omega
  have hinf_ne : (U ⊓ L : Submodule F (Fin 12 → F)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨wvec, hwvec_mem, hwvec_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  obtain ⟨y, hy_eq⟩ := hwvec_mem.2
  let v7 : Fin 7 → F := Fin.cons (y 6) (fun i : Fin 6 => y i.castSucc)
  have hv7_ne : v7 ≠ 0 := by
    intro hv70
    apply hwvec_ne
    rw [← hy_eq]
    ext i
    simp only [emb7, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with hi
    · by_cases hi6 : i.val = 6
      · have h6 : y 6 = 0 := by simpa [v7] using congrFun hv70 0
        have heq : (⟨i.val, hi⟩ : Fin 7) = 6 := Fin.ext hi6
        rw [heq, h6]
      · have hlt : i.val < 6 := by omega
        have hj := congrFun hv70 (⟨i.val, hlt⟩ : Fin 6).succ
        simp only [v7, Fin.cons_succ, Pi.zero_apply] at hj
        exact hj
    · rfl
  have hv7_iso : weightedSumSquares F (Fin.cons (-d) b) v7 = 0 := by
    have hU0 : weightedSumSquares F w₁₂ (emb7 y) = 0 := by
      rw [hy_eq]
      exact hUiso wvec hwvec_mem.1
    have hxb0 : -x * b 0 = -d := by
      simp only [x]
      field_simp [hb0]
    have hLsum : ∑ i : Fin 6, b i * (emb7 y (Fin.castAdd 6 i) * emb7 y (Fin.castAdd 6 i)) =
        ∑ i : Fin 6, b i * (y i.castSucc * y i.castSucc) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (Fin.castAdd 6 i).val < 7 := by simp; omega
      have he : emb7 y (Fin.castAdd 6 i) = y i.castSucc := by
        simp only [emb7, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte]
        rfl
      rw [he]
    have hRsum : ∑ i : Fin 6, (-x * b i) * (emb7 y (Fin.natAdd 6 i) * emb7 y (Fin.natAdd 6 i)) =
        (-d) * (y 6 * y 6) := by
      rw [Fin.sum_univ_succ]
      have h0 : emb7 y (Fin.natAdd 6 (0 : Fin 6)) = y 6 := by
        simp [emb7]
      have hrest : ∑ j : Fin 5,
          (-x * b j.succ) * (emb7 y (Fin.natAdd 6 j.succ) * emb7 y (Fin.natAdd 6 j.succ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : ¬ (Fin.natAdd 6 j.succ).val < 7 := by simp
        simp only [emb7, LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte, mul_zero]
      rw [h0, hrest, add_zero, hxb0]
    have hU0' : (∑ i : Fin 6, b i * (y i.castSucc * y i.castSucc)) + (-d) * (y 6 * y 6) = 0 := by
      rw [weightedSumSquares_apply] at hU0
      change ∑ i : Fin (6 + 6), w₁₂ i * (emb7 y i * emb7 y i) = 0 at hU0
      rw [Fin.sum_univ_add] at hU0
      simp only [w₁₂, Fin.append_left, Fin.append_right] at hU0
      rw [hLsum, hRsum] at hU0
      exact hU0
    rw [weightedSumSquares_apply, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul, v7]
    linear_combination hU0'
  exact hv7_ne (hdb_aniso v7 hv7_iso)

end KaplanskyUInvariant
