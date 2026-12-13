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

public import FormalConjecturesProofs.Green93.MahlerLowerBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Equidistribution of Roots of `{0, 1}` Polynomials mod `p`: Large-Order Regime (Case 1)

Defines `monicPoly`, `zeroOneGood`, and `rootCountMod` (verbatim from `formal-conjectures`), and
proves the unified Fourier decay bound (`case1_fourier_prod_le`) and root-count upper bound
(`case1_avg_sum_le`) for all `r : ZMod p` of multiplicative order `> 8 * (Nat.log 2 p + 6)^2`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Matrix Polynomial
open scoped BigOperators Classical Matrix

namespace Green93

noncomputable section

/-! ### Part 1: Verbatim `{0, 1}` Polynomial & Mod-`p` Root Count Definitions -/

/-- `monicPoly a` is `X^n + ∑_{j < n} a_j X^j ∈ ℤ[X]`. -/
def monicPoly {n : ℕ} (a : Fin n → ℕ) : ℤ[X] :=
  X ^ n + ∑ j : Fin n, C (a j : ℤ) * X ^ (j : ℕ)

/-- Coefficient vectors `a : Fin n → {0, 1}` with nonzero constant term. -/
def zeroOneGood (n : ℕ) : Finset (Fin n → Fin (1 + 1)) :=
  Finset.univ.filter fun a : Fin n → Fin (1 + 1) =>
    (monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0

/-- The number of roots of `g` modulo `p`, counted with multiplicity. -/
def rootCountMod (p : Nat.Primes) (g : ℤ[X]) : ℕ :=
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  (g.map (Int.castRingHom (ZMod p))).roots.card

lemma degree_sum_fin_lt {R : Type*} [Semiring R] {n : ℕ} (c : Fin n → R) :
    (∑ j : Fin n, C (c j) * X ^ (j : ℕ)).degree < (n : WithBot ℕ) := by
  have hgen : ∀ s : Finset (Fin n),
      (∑ j ∈ s, C (c j) * X ^ (j : ℕ)).degree < (n : WithBot ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe n
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ih)
      refine (Polynomial.degree_C_mul_X_pow_le (a : ℕ) (c a)).trans_lt ?_
      exact_mod_cast a.isLt
  exact hgen Finset.univ

lemma coeff_sum_fin {R : Type*} [Semiring R] {n : ℕ} (c : Fin n → R) (k : ℕ) :
    (∑ j : Fin n, C (c j) * X ^ (j : ℕ)).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun hk => absurd (Fin.ext hk.symm) hb
    · simp
  · exact Finset.sum_eq_zero fun b _ => ite_eq_right_iff.mpr fun hk => absurd (hk ▸ b.2) h

lemma coeff_monicPoly {n : ℕ} (a : Fin n → ℕ) (k : ℕ) :
    (monicPoly a).coeff k =
      (if k = n then 1 else 0) + if h : k < n then ((a ⟨k, h⟩ : ℕ) : ℤ) else 0 := by
  simp only [monicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_sum_fin]

lemma monic_monicPoly {n : ℕ} (a : Fin n → ℕ) : (monicPoly a).Monic := by
  unfold monicPoly
  exact (Polynomial.monic_X_pow n).add_of_left
    (by rw [Polynomial.degree_X_pow]; exact degree_sum_fin_lt _)

lemma natDegree_monicPoly {n : ℕ} (a : Fin n → ℕ) : (monicPoly a).natDegree = n := by
  unfold monicPoly
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact degree_sum_fin_lt _

/-- Bijection between `Fin m → Fin 2` and `zeroOneGood (m + 1)`. -/
def consOne {m : ℕ} (b : Fin m → Fin 2) : Fin (m + 1) → Fin 2 :=
  Fin.cons (1 : Fin 2) b

lemma zeroOneGood_succ_eq_image (m : ℕ) :
    zeroOneGood (m + 1) = Finset.univ.image (consOne (m := m)) := by
  ext a
  simp only [zeroOneGood, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [coeff_monicPoly]
  have hne : (0 : ℕ) ≠ m + 1 := Nat.zero_ne_add_one m
  have hlt0 : (0 : ℕ) < m + 1 := Nat.zero_lt_succ m
  simp only [hne, ↓reduceIte, hlt0, ↓reduceDIte, zero_add]
  have h0eq : (⟨0, hlt0⟩ : Fin (m + 1)) = 0 := rfl
  rw [h0eq]
  constructor
  · intro ha0
    have ha0' : (a 0 : ℕ) ≠ 0 := by exact_mod_cast ha0
    refine ⟨fun j => a j.succ, ?_⟩
    funext k
    refine Fin.cases ?_ (fun j => by simp [consOne]) k
    have hlt := (a 0).isLt
    apply Fin.ext
    change (1 : ℕ) = (a 0 : ℕ)
    omega
  · rintro ⟨b, rfl⟩
    simp [consOne]

lemma consOne_injective (m : ℕ) : Function.Injective (consOne (m := m)) := by
  intro b₁ b₂ h
  funext j
  have := congr_fun h j.succ
  simpa [consOne] using this

lemma card_zeroOneGood_succ (m : ℕ) : (zeroOneGood (m + 1)).card = 2 ^ m := by
  rw [zeroOneGood_succ_eq_image, Finset.card_image_of_injective _ (consOne_injective m),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Polynomial `monicPoly (consOne b)` evaluated at `r : ZMod p`. -/
lemma eval_monicPoly_consOne {m p : ℕ} (b : Fin m → Fin 2) (r : ZMod p) :
    ((monicPoly fun j => (consOne b j : ℕ)).map (Int.castRingHom (ZMod p))).eval r =
      1 + r ^ (m + 1) + ∑ j : Fin m, ((b j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1) := by
  have h1 : (monicPoly fun j => (consOne b j : ℕ)).map (Int.castRingHom (ZMod p)) =
      X ^ (m + 1) + ∑ j : Fin (m + 1), C (((consOne b j : ℕ) : ZMod p)) * X ^ (j : ℕ) := by
    simp only [monicPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    simp
  rw [h1, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Fin.sum_univ_succ]
  simp only [consOne, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    show ((1 : Fin 2) : ℕ) = 1 from rfl, Nat.cast_one]
  ring

/-- `r * f'(r)` for `f = monicPoly (consOne b)` in `ZMod p`. -/
lemma mul_eval_deriv_monicPoly_consOne {m p : ℕ} (b : Fin m → Fin 2) (r : ZMod p) :
    r * ((monicPoly fun j => (consOne b j : ℕ)).map
        (Int.castRingHom (ZMod p))).derivative.eval r =
      ((m + 1 : ℕ) : ZMod p) * r ^ (m + 1) +
        ∑ j : Fin m, (((j : ℕ) + 1 : ℕ) : ZMod p) * ((b j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1) := by
  have h1 : (monicPoly fun j => (consOne b j : ℕ)).map (Int.castRingHom (ZMod p)) =
      X ^ (m + 1) + ∑ j : Fin (m + 1), C (((consOne b j : ℕ) : ZMod p)) * X ^ (j : ℕ) := by
    simp only [monicPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    simp
  rw [h1, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_sum,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_finsetSum, Fin.sum_univ_succ]
  simp only [consOne, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one,
    Polynomial.derivative_C, Polynomial.eval_zero, zero_add, Fin.val_succ,
    Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Nat.add_sub_cancel]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [pow_succ]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; ring

/-- Indicator upper bound on `rootCountMod` for `monicPoly (consOne b)`:
for `m + 2 < p`, `r = 0` and `r = 1` are never roots, and every other `r` contributes at most
`1_{f(r)=0} + (m + 1) * 1_{f(r)=0 ∧ f'(r)=0}`. -/
lemma rootCountMod_consOne_le {m : ℕ} {p : Nat.Primes} [NeZero (p : ℕ)]
    (hp_gt : m + 2 < (p : ℕ)) (b : Fin m → Fin 2) :
    (rootCountMod p (monicPoly fun j => (consOne b j : ℕ)) : ℝ) ≤
      ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (fun r => r ≠ 0 ∧ r ≠ 1),
        ((if ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) +
         ((m + 1 : ℕ) : ℝ) *
           (if ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).eval r = 0 ∧
               ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).derivative.eval r = 0
            then (1 : ℝ) else 0)) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  set f := (monicPoly fun j => (consOne b j : ℕ)).map (Int.castRingHom (ZMod p))
  have hf_mon : f.Monic := (monic_monicPoly _).map _
  have hf_deg : f.natDegree = m + 1 := by
    rw [(monic_monicPoly _).natDegree_map, natDegree_monicPoly]
  have hcard : (rootCountMod p (monicPoly fun j => (consOne b j : ℕ)) : ℝ) =
      ∑ r : ZMod p, (f.rootMultiplicity r : ℝ) := by
    unfold rootCountMod
    have hsum : f.roots.card = ∑ r : ZMod p, Multiset.count r f.roots := by
      rw [← Multiset.toFinset_sum_count_eq f.roots]
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      exact Multiset.count_eq_zero.mpr (by simpa using hr)
    simp_rw [Polynomial.count_roots] at hsum
    exact_mod_cast hsum
  rw [hcard]
  have hr0 : f.eval 0 ≠ 0 := by
    rw [eval_monicPoly_consOne]
    have hsum0 : ∑ j : Fin m, ((b j : ℕ) : ZMod p) * (0 : ZMod p) ^ ((j : ℕ) + 1) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    rw [zero_pow (Nat.succ_ne_zero m), add_zero, hsum0, add_zero]
    exact one_ne_zero
  have hr1 : f.eval 1 ≠ 0 := by
    rw [eval_monicPoly_consOne]
    have hval : (1 : ZMod p) + (1 : ZMod p) ^ (m + 1) +
        ∑ j : Fin m, ((b j : ℕ) : ZMod p) * (1 : ZMod p) ^ ((j : ℕ) + 1) =
        ((2 + ∑ j : Fin m, (b j : ℕ) : ℕ) : ZMod p) := by
      simp only [one_pow, mul_one, Nat.cast_add, Nat.cast_sum, Nat.cast_ofNat]
      ring
    rw [hval]
    have hle : ∑ j : Fin m, (b j : ℕ) ≤ m := by
      calc ∑ j : Fin m, (b j : ℕ) ≤ ∑ _j : Fin m, 1 :=
            Finset.sum_le_sum fun j _ => by have := (b j).isLt; omega
        _ = m := by simp
    have hlt_p : 2 + ∑ j : Fin m, (b j : ℕ) < (p : ℕ) := by omega
    have hpos : 0 < 2 + ∑ j : Fin m, (b j : ℕ) := by omega
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact (Nat.not_dvd_of_pos_of_lt hpos hlt_p) hdvd
  have hsplit : ∑ r : ZMod p, (f.rootMultiplicity r : ℝ) =
      ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (fun r => r ≠ 0 ∧ r ≠ 1),
        (f.rootMultiplicity r : ℝ) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hr
    have hne : f.eval r ≠ 0 := by
      rcases hr with rfl | rfl
      · exact hr0
      · exact hr1
    rw [Polynomial.rootMultiplicity_eq_zero hne, Nat.cast_zero]
  rw [hsplit]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases h1 : f.eval r = 0
  · by_cases h2 : f.derivative.eval r = 0
    · simp only [h1, h2, and_self, ↓reduceIte, mul_one]
      have hle : f.rootMultiplicity r ≤ m + 1 := by
        have h := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd f r)
          hf_mon.ne_zero
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hf_deg] at h
        exact h
      have hleR : (f.rootMultiplicity r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero, add_zero]
      have hle1 : f.rootMultiplicity r ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hdvd2 : (X - C r) ^ 2 ∣ f :=
          (pow_dvd_pow (X - C r) hgt).trans (Polynomial.pow_rootMultiplicity_dvd f r)
        rcases hdvd2 with ⟨u, hu⟩
        have hder := congr_arg Polynomial.derivative hu
        rw [sq, Polynomial.derivative_mul, Polynomial.derivative_mul] at hder
        have hev := congr_arg (Polynomial.eval r) hder
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, mul_zero, add_zero] at hev
        exact h2 hev
      exact_mod_cast hle1
  · simp only [h1, false_and, ↓reduceIte, mul_zero, add_zero,
      Polynomial.rootMultiplicity_eq_zero h1, Nat.cast_zero, le_refl]

/-! ### Part 2: Discrete Fourier on `ZMod p` & Balanced Lift Cosine Bound -/

/-- Additive character `e_p(x) = exp(2πi x.val / p)` on `ZMod p`. -/
def addCharP (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

lemma addCharP_zero {p : ℕ} [NeZero p] : addCharP p 0 = 1 := by
  simp [addCharP]

lemma addCharP_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    addCharP p (x + y) = addCharP p x * addCharP p y := by
  unfold addCharP
  rw [← Complex.exp_add]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) -
      (p : ℤ) * (((x.val + y.val) / p : ℕ) : ℤ) := by
    rw [ZMod.val_add]
    have := Nat.div_add_mod (x.val + y.val) p
    omega
  set q : ℤ := (((x.val + y.val) / p : ℕ) : ℤ)
  have harg : 2 * Real.pi * Complex.I * ((x + y).val : ℂ) / (p : ℂ) =
      (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) +
        2 * Real.pi * Complex.I * (y.val : ℂ) / (p : ℂ)) +
        (-q : ℤ) * (2 * Real.pi * Complex.I) := by
    have hc : (((x + y).val : ℂ)) = (x.val : ℂ) + (y.val : ℂ) - (p : ℂ) * (q : ℂ) := by
      exact_mod_cast hval
    rw [hc]
    field_simp [hp_ne]
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma addCharP_intCast {p : ℕ} [NeZero p] (k : ℤ) :
    addCharP p (k : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ)) := by
  unfold addCharP
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmod : (((k : ZMod p).val : ℕ) : ZMod p) = (k : ZMod p) := ZMod.natCast_zmod_val _
  have hdvd : (p : ℤ) ∣ (((k : ZMod p).val : ℤ) - k) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
      rw [Int.cast_sub, Int.cast_natCast, hmod, sub_self])
  rcases hdvd with ⟨q, hq⟩
  have harg : 2 * Real.pi * Complex.I * (((k : ZMod p).val : ℕ) : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ) + q * (2 * Real.pi * Complex.I) := by
    have hc : ((((k : ZMod p).val : ℕ) : ℂ)) = (k : ℂ) + (p : ℂ) * (q : ℂ) := by
      have : (((k : ZMod p).val : ℤ)) = k + (p : ℤ) * q := by linarith
      exact_mod_cast this
    rw [hc]
    field_simp [hp_ne]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma norm_addCharP (p : ℕ) (x : ZMod p) : ‖addCharP p x‖ = 1 := by
  unfold addCharP
  rw [show 2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma sum_addCharP {p : ℕ} [NeZero p] (x : ZMod p) :
    ∑ ξ : ZMod p, addCharP p (ξ * x) = if x = 0 then (p : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [addCharP_zero, ZMod.card]
  · simp only [hx, ↓reduceIte]
    have hshift : addCharP p x * (∑ ξ : ZMod p, addCharP p (ξ * x)) =
        ∑ ξ : ZMod p, addCharP p (ξ * x) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      rw [← addCharP_add]
      congr 1
      simp [add_mul]
    have hne1 : addCharP p x ≠ 1 := by
      unfold addCharP
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
      have hre := congr_arg Complex.im hn
      simp only [show 2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
          ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (n : ℂ) * (2 * Real.pi * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_I_im, Complex.ofReal_re] at hre
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hxn : (x.val : ℝ) = (n : ℝ) * (p : ℝ) := by
        have h1' : (x.val : ℝ) / (p : ℝ) = (n : ℝ) := by
          have : 2 * Real.pi * ((x.val : ℝ) / (p : ℝ)) = 2 * Real.pi * (n : ℝ) := by
            rw [← mul_div_assoc]; linarith
          exact mul_left_cancel₀ h2pi this
        exact (div_eq_iff hp_pos.ne').mp h1'
      have hpos_val : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
      have hlt_p : x.val < p := x.val_lt
      have hx_pos : (0 : ℝ) < (x.val : ℝ) := Nat.cast_pos.mpr hpos_val
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
      have hn_lt1 : (n : ℝ) < (1 : ℝ) := by
        have : (x.val : ℝ) < (p : ℝ) := by exact_mod_cast hlt_p
        nlinarith
      have hn1 : (0 : ℤ) < n := Int.cast_pos.mp hn_pos
      have hn0 : n < 1 := Int.cast_lt.mp (by simpa using hn_lt1 : (n : ℝ) < ((1 : ℤ) : ℝ))
      omega
    have hmul0 : (addCharP p x - 1) * (∑ ξ : ZMod p, addCharP p (ξ * x)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

/-- Balanced integer representative `balMod p x ∈ (-p/2, p/2]` of `x : ZMod p`. -/
def balMod (p : ℕ) (x : ZMod p) : ℤ :=
  if 2 * x.val ≤ p then (x.val : ℤ) else (x.val : ℤ) - (p : ℤ)

lemma balMod_cast {p : ℕ} [NeZero p] (x : ZMod p) : ((balMod p x : ℤ) : ZMod p) = x := by
  unfold balMod
  split_ifs <;> simp

lemma two_mul_abs_balMod_le {p : ℕ} [NeZero p] (x : ZMod p) :
    2 * |balMod p x| ≤ (p : ℤ) := by
  unfold balMod
  have hlt : x.val < p := x.val_lt
  split_ifs with h
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- Key cosine decay bound: `‖(1 + e_p(x)) / 2‖ ≤ exp(-2 * (balMod p x / p)^2)`. -/
lemma norm_one_add_addCharP_div_two_le_exp {p : ℕ} [NeZero p] (x : ZMod p) :
    ‖(1 + addCharP p x) / 2‖ ≤ Real.exp (-2 * ((balMod p x : ℝ) / (p : ℝ)) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hchar : addCharP p x =
      Complex.exp (((2 * Real.pi * ((balMod p x : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← balMod_cast x]
    rw [addCharP_intCast]
    congr 1; push_cast; ring
  set u : ℝ := (balMod p x : ℝ) / (p : ℝ)
  have hu_abs : |u| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    have h2 : (2 : ℝ) * |(balMod p x : ℝ)| ≤ (p : ℝ) := by
      exact_mod_cast two_mul_abs_balMod_le x
    linarith
  have hsq_norm : ‖(1 + addCharP p x) / 2‖ ^ 2 = 1 - Real.sin (Real.pi * |u|) ^ 2 := by
    rw [hchar, norm_div, Complex.norm_ofNat, div_pow, Complex.exp_mul_I]
    have h1 : ‖(1 : ℂ) + (Complex.cos ((2 * Real.pi * u : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        (1 + Real.cos (2 * Real.pi * u)) ^ 2 + Real.sin (2 * Real.pi * u) ^ 2 := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 : ℂ) + ((Real.cos (2 * Real.pi * u) : ℂ) +
          (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I)).re =
          1 + Real.cos (2 * Real.pi * u) := by
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]
      have him : ((1 : ℂ) + ((Real.cos (2 * Real.pi * u) : ℂ) +
          (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I)).im =
          Real.sin (2 * Real.pi * u) := by
        simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_I_im,
          Complex.ofReal_re, zero_add]
      rw [hre, him]; ring
    rw [h1]
    have htrig : ((1 + Real.cos (2 * Real.pi * u)) ^ 2 + Real.sin (2 * Real.pi * u) ^ 2) / 2 ^ 2 =
        1 - Real.sin (Real.pi * u) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
      have h2 := Real.cos_two_mul' (Real.pi * u)
      have h2' : Real.cos (2 * Real.pi * u) = 1 - 2 * Real.sin (Real.pi * u) ^ 2 := by
        rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, h2]
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
      nlinarith
    rw [htrig]
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg hu, mul_neg, Real.sin_neg, neg_sq]
  have hsin_ge : 2 * |u| ≤ Real.sin (Real.pi * |u|) := by
    have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |u|)
      (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [Real.pi_ne_zero]
    linarith
  have hsq_le : ‖(1 + addCharP p x) / 2‖ ^ 2 ≤ Real.exp (-4 * u ^ 2) := by
    rw [hsq_norm]
    have hsin_sq : 4 * u ^ 2 ≤ Real.sin (Real.pi * |u|) ^ 2 := by
      have := sq_le_sq' (by nlinarith [abs_nonneg u]) hsin_ge
      nlinarith [sq_abs u]
    have hexp := Real.add_one_le_exp (-4 * u ^ 2)
    linarith
  have hexp_sq : Real.exp (-2 * u ^ 2) ^ 2 = Real.exp (-4 * u ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← hexp_sq] at hsq_le
  nlinarith [norm_nonneg ((1 + addCharP p x) / 2), Real.exp_pos (-2 * u ^ 2)]

/-- Averaging `e_p(∑ b_j z_j)` over `b : Fin m → Fin 2` factors as `∏_j (1 + e_p(z_j)) / 2`. -/
lemma avg_addCharP_sum_fin {m p : ℕ} [NeZero p] (z : Fin m → ZMod p) :
    ((2 : ℂ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2, addCharP p (∑ j : Fin m, ((b j : ℕ) : ZMod p) * z j) =
      ∏ j : Fin m, (1 + addCharP p (z j)) / 2 := by
  have hprod : (∑ b : Fin m → Fin 2, addCharP p (∑ j : Fin m, ((b j : ℕ) : ZMod p) * z j)) =
      ∏ j : Fin m, (1 + addCharP p (z j)) := by
    have h1 : ∀ b : Fin m → Fin 2,
        addCharP p (∑ j : Fin m, ((b j : ℕ) : ZMod p) * z j) =
          ∏ j : Fin m, (if b j = 0 then (1 : ℂ) else addCharP p (z j)) := by
      intro b
      have hadd : ∀ s : Finset (Fin m),
          addCharP p (∑ j ∈ s, ((b j : ℕ) : ZMod p) * z j) =
            ∏ j ∈ s, addCharP p (((b j : ℕ) : ZMod p) * z j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [addCharP_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, addCharP_add, ih]
      rw [hadd]
      refine Finset.prod_congr rfl fun j _ => ?_
      rcases hb : b j with ⟨v, hv⟩
      have hcases : v = 0 ∨ v = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [addCharP_zero]
      · have hne : (⟨1, hv⟩ : Fin 2) ≠ 0 := fun h => one_ne_zero (congr_arg Fin.val h)
        simp only [hne, ↓reduceIte, Nat.cast_one, one_mul]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun j (v : Fin 2) => if v = 0 then (1 : ℂ) else addCharP p (z j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    simp
  rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_eq_inv_mul]

/-! ### Part 3: Pigeonhole Monic `{-1, 0, 1}` Annihilator & Infinite Recurrence Ideal -/

/-- Every complex root of a monic polynomial with coefficients in `{-1, 0, 1}` has norm `< 2`. -/
lemma norm_lt_two_of_monic_abs_coeff_le_one {H : ℤ[X]} (hH : H.Monic)
    (hcoeff : ∀ i : ℕ, |H.coeff i| ≤ 1) {z : ℂ} (hz : Polynomial.aeval z H = 0) :
    ‖z‖ < 2 := by
  by_contra hge
  push Not at hge
  set D := H.natDegree
  have hsum_eq : z ^ D = -∑ i ∈ Finset.range D, (H.coeff i : ℂ) * z ^ i := by
    have h1 : Polynomial.aeval z H = ∑ i ∈ Finset.range (D + 1), (H.coeff i : ℂ) * z ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]; rfl
    rw [hz, Finset.sum_range_succ, show H.coeff D = 1 from hH.leadingCoeff, Int.cast_one,
      one_mul] at h1
    linear_combination -h1
  have hbound : ‖z‖ ^ D ≤ ∑ i ∈ Finset.range D, ‖z‖ ^ i := by
    rw [← norm_pow, hsum_eq, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    have hc : |(H.coeff i : ℝ)| ≤ 1 := by exact_mod_cast hcoeff i
    nlinarith [pow_nonneg (norm_nonneg z) i]
  have hgeom : (‖z‖ - 1) * ∑ i ∈ Finset.range D, ‖z‖ ^ i = ‖z‖ ^ D - 1 := by
    rw [mul_comm]; exact geom_sum_mul ‖z‖ D
  have hle1 : ∑ i ∈ Finset.range D, ‖z‖ ^ i ≤ ‖z‖ ^ D - 1 := by
    have h1 : 1 * ∑ i ∈ Finset.range D, ‖z‖ ^ i ≤ (‖z‖ - 1) * ∑ i ∈ Finset.range D, ‖z‖ ^ i :=
      mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun i _ => by positivity)
    linarith
  linarith

/-- Pigeonhole construction of a monic `{-1, 0, 1}` polynomial `H` with `H(0) ≠ 0`,
`1 ≤ deg H < 2 * L`, and `H(r) = H'(r) = 0` in `ZMod p` whenever `p^2 < 2^(2 * L)`. -/
lemma exists_monic_small_double_annihilator {p L : ℕ} (hp : p.Prime) (h2L : p ^ 2 < 2 ^ (2 * L))
    {r : ZMod p} (hr0 : r ≠ 0) :
    ∃ H : ℤ[X], H.Monic ∧ H.coeff 0 ≠ 0 ∧ 1 ≤ H.natDegree ∧ H.natDegree < 2 * L ∧
      (∀ i : ℕ, |H.coeff i| ≤ 1) ∧
      Polynomial.aeval r H = 0 ∧ Polynomial.aeval r H.derivative = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let Φ : (Fin (2 * L) → Fin 2) → ZMod p × ZMod p := fun v =>
    (∑ i : Fin (2 * L), ((v i : ℕ) : ZMod p) * r ^ (i : ℕ),
     ∑ i : Fin (2 * L), ((i : ℕ) : ZMod p) * ((v i : ℕ) : ZMod p) * r ^ (i : ℕ))
  have hcard : Fintype.card (ZMod p × ZMod p) < Fintype.card (Fin (2 * L) → Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← sq]
    exact h2L
  obtain ⟨v, w, hne, hΦ⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard
  let H₀ : ℤ[X] := ∑ i : Fin (2 * L), C (((v i : ℕ) : ℤ) - ((w i : ℕ) : ℤ)) * X ^ (i : ℕ)
  have hH₀_coeff : ∀ k : ℕ, H₀.coeff k =
      if h : k < 2 * L then (((v ⟨k, h⟩ : ℕ) : ℤ) - ((w ⟨k, h⟩ : ℕ) : ℤ)) else 0 :=
    coeff_sum_fin _
  have hH₀_ne : H₀ ≠ 0 := by
    intro h0
    apply hne
    funext i
    have hi := congr_arg (fun P => P.coeff (i : ℕ)) h0
    rw [hH₀_coeff, Polynomial.coeff_zero] at hi
    simp only [i.isLt, ↓reduceDIte, Fin.eta] at hi
    exact Fin.ext (by omega)
  have hH₀_abs : ∀ k : ℕ, |H₀.coeff k| ≤ 1 := by
    intro k
    rw [hH₀_coeff]
    split_ifs with h
    · have hv := (v ⟨k, h⟩).isLt
      have hw := (w ⟨k, h⟩).isLt
      rw [abs_le]; omega
    · simp
  have hH₀_deg : H₀.natDegree < 2 * L := by
    have hlt : H₀.degree < ((2 * L : ℕ) : WithBot ℕ) := degree_sum_fin_lt _
    exact (Polynomial.natDegree_lt_iff_degree_lt hH₀_ne).mpr hlt
  have hH₀_lc : |H₀.leadingCoeff| = 1 := by
    have hle : |H₀.leadingCoeff| ≤ 1 := hH₀_abs H₀.natDegree
    have hne0 := Polynomial.leadingCoeff_ne_zero.mpr hH₀_ne
    have h1 := Int.one_le_abs hne0
    omega
  let H₂ : ℤ[X] := C H₀.leadingCoeff * H₀
  have hH₂_mon : H₂.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← sq, ← sq_abs,
      hH₀_lc, one_pow]
  have hH₂_abs : ∀ k : ℕ, |H₂.coeff k| ≤ 1 := by
    intro k
    rw [Polynomial.coeff_C_mul, abs_mul, hH₀_lc, one_mul]
    exact hH₀_abs k
  have hH₂_deg : H₂.natDegree < 2 * L := by
    have hlc_ne : H₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hH₀_ne
    have : H₂.natDegree = H₀.natDegree := by
      dsimp only [H₂]; rw [Polynomial.natDegree_C_mul hlc_ne]
    omega
  have hH₀_r : Polynomial.aeval r H₀ = 0 := by
    have h1 := congr_arg Prod.fst hΦ
    dsimp only [Φ] at h1
    have hterm : ∀ i : Fin (2 * L),
        Polynomial.aeval r (C (((v i : ℕ) : ℤ) - ((w i : ℕ) : ℤ)) * X ^ (i : ℕ)) =
          ((v i : ℕ) : ZMod p) * r ^ (i : ℕ) - ((w i : ℕ) : ZMod p) * r ^ (i : ℕ) := by
      intro i
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
      push_cast; ring
    dsimp only [H₀]
    rw [map_sum]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, h1, sub_self]
  have hH₀_dr : Polynomial.aeval r H₀.derivative = 0 := by
    have h2 := congr_arg Prod.snd hΦ
    dsimp only [Φ] at h2
    have hrmul : r * Polynomial.aeval r H₀.derivative =
        ∑ i : Fin (2 * L), ((i : ℕ) : ZMod p) *
          (((v i : ℕ) : ZMod p) - ((w i : ℕ) : ZMod p)) * r ^ (i : ℕ) := by
      dsimp only [H₀]
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hi : (i : ℕ) with _ | k
      · simp
      · simp only [Polynomial.derivative_C_mul_X_pow, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X_pow, Nat.add_sub_cancel]
        push_cast
        rw [pow_succ]; ring
    have hzero : r * Polynomial.aeval r H₀.derivative = 0 := by
      rw [hrmul]
      have hsub : (∑ i : Fin (2 * L), ((i : ℕ) : ZMod p) *
          (((v i : ℕ) : ZMod p) - ((w i : ℕ) : ZMod p)) * r ^ (i : ℕ)) =
          (∑ i : Fin (2 * L), ((i : ℕ) : ZMod p) * ((v i : ℕ) : ZMod p) * r ^ (i : ℕ)) -
          (∑ i : Fin (2 * L), ((i : ℕ) : ZMod p) * ((w i : ℕ) : ZMod p) * r ^ (i : ℕ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, h2, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left hr0
  have hH₂_r : Polynomial.aeval r H₂ = 0 := by
    dsimp only [H₂]; rw [map_mul, hH₀_r, mul_zero]
  have hH₂_dr : Polynomial.aeval r H₂.derivative = 0 := by
    dsimp only [H₂]; rw [Polynomial.derivative_C_mul, map_mul, hH₀_dr, mul_zero]
  let t : ℕ := H₂.natTrailingDegree
  let H : ℤ[X] := ∑ k ∈ Finset.range (H₂.natDegree - t + 1), C (H₂.coeff (k + t)) * X ^ k
  have ht_le : t ≤ H₂.natDegree := Polynomial.natTrailingDegree_le_natDegree H₂
  have hH_coeff : ∀ k : ℕ, H.coeff k = H₂.coeff (k + t) := by
    intro k
    dsimp only [H]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < H₂.natDegree - t + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h => absurd h.symm hj
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro j hj
        have hjlt := Finset.mem_range.mp hj
        exact ite_eq_right_iff.mpr fun h => by omega
  have hH₂_eq : H₂ = X ^ t * H := by
    ext k
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with h
    · rw [hH_coeff, Nat.sub_add_cancel h]
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  have hH_c0 : H.coeff 0 ≠ 0 := by
    rw [hH_coeff, zero_add]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hH₂_mon.ne_zero
  have hH_mon : H.Monic := by
    have h1 : H.natDegree ≤ H₂.natDegree - t := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [hH_coeff]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hlc : H.coeff (H₂.natDegree - t) = 1 := by
      rw [hH_coeff, Nat.sub_add_cancel ht_le]; exact hH₂_mon.leadingCoeff
    have hdeg_eq : H.natDegree = H₂.natDegree - t :=
      le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero (by rw [hlc]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hlc]
  have hH_deg : H.natDegree < 2 * L := by
    have h1 := congr_arg Polynomial.natDegree hH₂_eq
    rw [Polynomial.natDegree_mul (pow_ne_zero t X_ne_zero) hH_mon.ne_zero,
      Polynomial.natDegree_X_pow] at h1
    omega
  have hH_r : Polynomial.aeval r H = 0 := by
    have h1 := congr_arg (Polynomial.aeval r) hH₂_eq
    rw [hH₂_r, map_mul, Polynomial.aeval_X_pow] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero t hr0)
  have hH_dr : Polynomial.aeval r H.derivative = 0 := by
    have h1 := congr_arg (fun P => Polynomial.aeval r P.derivative) hH₂_eq
    rw [hH₂_dr, Polynomial.derivative_mul, map_add, map_mul, map_mul, hH_r, mul_zero, zero_add,
      Polynomial.aeval_X_pow] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero t hr0)
  have hH_deg_pos : 1 ≤ H.natDegree := by
    by_contra hlt
    have h0 : H.natDegree = 0 := by omega
    have h1 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hH_mon h0
    rw [h1, map_one] at hH_r
    exact one_ne_zero hH_r
  exact ⟨H, hH_mon, hH_c0, hH_deg_pos, hH_deg, fun k => hH_coeff k ▸ hH₂_abs (k + t), hH_r, hH_dr⟩

/-- Pure `Nat.rec` sliding window of length `D` for a monic recurrence `H ∈ ℤ[X]` (zero
`WellFounded.fix`, preventing `whnf` blowup). -/
def recWindow (H : ℤ[X]) (u₀ : ℕ → ℤ) : ℕ → Fin H.natDegree → ℤ
  | 0, j => u₀ (j : ℕ)
  | k + 1, j =>
    if hj : (j : ℕ) + 1 < H.natDegree then
      recWindow H u₀ k ⟨(j : ℕ) + 1, hj⟩
    else
      -∑ i : Fin H.natDegree, H.coeff (i : ℕ) * recWindow H u₀ k i

/-- Infinite integer sequence extending `u₀ : ℕ → ℤ` via monic `H` of degree `≥ 1`. -/
def recExt (H : ℤ[X]) (hD : 0 < H.natDegree) (u₀ : ℕ → ℤ) (k : ℕ) : ℤ :=
  recWindow H u₀ k ⟨0, hD⟩

lemma recWindow_eq_recExt {H : ℤ[X]} (hD : 0 < H.natDegree) (u₀ : ℕ → ℤ) (k : ℕ)
    (j : Fin H.natDegree) : recWindow H u₀ k j = recExt H hD u₀ (k + (j : ℕ)) := by
  induction hj : (j : ℕ) generalizing k j with
  | zero =>
    have hjeq : j = ⟨0, hD⟩ := Fin.ext hj
    rw [hjeq, recExt, add_zero]
  | succ t ih =>
    have hlt : t < H.natDegree := by omega
    have hstep := ih (k + 1) ⟨t, hlt⟩ rfl
    have hrec : recWindow H u₀ (k + 1) ⟨t, hlt⟩ = recWindow H u₀ k j := by
      simp only [recWindow]
      have hj' : t + 1 < H.natDegree := by omega
      simp only [hj', ↓reduceDIte]
      congr 1; exact Fin.ext hj.symm
    rw [← hrec, hstep, show k + 1 + t = k + (t + 1) by omega]

lemma recExt_lt {H : ℤ[X]} (hD : 0 < H.natDegree) {u₀ : ℕ → ℤ} {k : ℕ} (hk : k < H.natDegree) :
    recExt H hD u₀ k = u₀ k := by
  have h := recWindow_eq_recExt hD u₀ 0 ⟨k, hk⟩
  simpa [recWindow] using h.symm

lemma recExt_step {H : ℤ[X]} (hH : H.Monic) (hD : 0 < H.natDegree) (u₀ : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range (H.natDegree + 1), H.coeff i * recExt H hD u₀ (k + i) = 0 := by
  rw [Finset.sum_range_succ, hH.coeff_natDegree, one_mul]
  have hlast : recExt H hD u₀ (k + H.natDegree) =
      -∑ i : Fin H.natDegree, H.coeff (i : ℕ) * recExt H hD u₀ (k + (i : ℕ)) := by
    have h1 := recWindow_eq_recExt hD u₀ (k + 1) ⟨H.natDegree - 1, by omega⟩
    have hidx : k + 1 + (H.natDegree - 1) = k + H.natDegree := by omega
    rw [hidx] at h1
    rw [← h1]
    simp only [recWindow]
    have hnot : ¬(H.natDegree - 1 + 1 < H.natDegree) := by omega
    rw [dite_eq_right_iff.mpr fun h => absurd h hnot]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [recWindow_eq_recExt hD]
  rw [hlast, Fin.sum_univ_eq_sum_range (fun i => H.coeff i * recExt H hD u₀ (k + i)) H.natDegree]
  ring

lemma recExt_eq_on_block {H : ℤ[X]} (hH : H.Monic) (hD : 0 < H.natDegree) {u₀ : ℕ → ℤ} {K : ℕ}
    (hann : ∀ k : ℕ, k + H.natDegree < K →
      ∑ i ∈ Finset.range (H.natDegree + 1), H.coeff i * u₀ (k + i) = 0) :
    ∀ k : ℕ, k < K → recExt H hD u₀ k = u₀ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hlt : k < H.natDegree
    · exact recExt_lt hD hlt
    · have hk_eq : k - H.natDegree + H.natDegree = k := Nat.sub_add_cancel (by omega)
      have h1 := recExt_step hH hD u₀ (k - H.natDegree)
      have h2 := hann (k - H.natDegree) (by omega)
      rw [Finset.sum_range_succ, hH.coeff_natDegree, one_mul, hk_eq] at h1 h2
      have hsum_eq : ∑ i ∈ Finset.range H.natDegree,
          H.coeff i * recExt H hD u₀ (k - H.natDegree + i) =
          ∑ i ∈ Finset.range H.natDegree, H.coeff i * u₀ (k - H.natDegree + i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [ih (k - H.natDegree + i) (by omega) (by omega)]
      rw [hsum_eq] at h1
      linarith

/-- Polynomial shift action on an infinite sequence `w : ℕ → ℚ`. -/
def shiftAct (P : ℚ[X]) (w : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ P.support, P.coeff i * w (k + i)

lemma shiftAct_eq_sum_range {P : ℚ[X]} {w : ℕ → ℚ} {N : ℕ} (hN : P.natDegree < N) (k : ℕ) :
    shiftAct P w k = ∑ i ∈ Finset.range N, P.coeff i * w (k + i) := by
  unfold shiftAct
  refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt hN)) fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, zero_mul]

lemma shiftAct_zero (w : ℕ → ℚ) (k : ℕ) : shiftAct 0 w k = 0 := by
  simp [shiftAct]

lemma shiftAct_add (P Q : ℚ[X]) (w : ℕ → ℚ) (k : ℕ) :
    shiftAct (P + Q) w k = shiftAct P w k + shiftAct Q w k := by
  set N := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree < N := by omega
  have hQ : Q.natDegree < N := by omega
  have hPQ : (P + Q).natDegree < N := (Polynomial.natDegree_add_le P Q).trans_lt (by omega)
  rw [shiftAct_eq_sum_range hPQ, shiftAct_eq_sum_range hP, shiftAct_eq_sum_range hQ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_add, add_mul]

lemma shiftAct_X_mul (P : ℚ[X]) (w : ℕ → ℚ) (k : ℕ) :
    shiftAct (X * P) w k = shiftAct P w (k + 1) := by
  by_cases hP : P = 0
  · subst hP; simp [shiftAct]
  set N := P.natDegree + 1
  have hXP : (X * P).natDegree < N + 1 := by
    rw [Polynomial.natDegree_X_mul hP]; omega
  rw [shiftAct_eq_sum_range hXP, Finset.sum_range_succ', Polynomial.coeff_X_mul_zero, zero_mul,
    add_zero, shiftAct_eq_sum_range (show P.natDegree < N by omega)]
  refine Finset.sum_congr rfl fun i _ => by
    rw [Polynomial.coeff_X_mul, show k + (i + 1) = k + 1 + i by omega]

lemma shiftAct_C_mul (c : ℚ) (P : ℚ[X]) (w : ℕ → ℚ) (k : ℕ) :
    shiftAct (C c * P) w k = c * shiftAct P w k := by
  set N := P.natDegree + 1
  have hCP : (C c * P).natDegree < N := (Polynomial.natDegree_C_mul_le c P).trans_lt (by omega)
  rw [shiftAct_eq_sum_range hCP, shiftAct_eq_sum_range (show P.natDegree < N by omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul, mul_assoc]

lemma shiftAct_mul_eq_zero {P Q : ℚ[X]} {w : ℕ → ℚ}
    (hQ : ∀ k : ℕ, shiftAct Q w k = 0) (k : ℕ) : shiftAct (P * Q) w k = 0 := by
  induction P using Polynomial.induction_on' generalizing k with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, shiftAct_add, ih₁ k, ih₂ k, add_zero]
  | monomial n c =>
    induction n generalizing k with
    | zero =>
      rw [Polynomial.monomial_zero_left, shiftAct_C_mul, hQ k, mul_zero]
    | succ n ih =>
      have h1 : Polynomial.monomial (n + 1) c = X * Polynomial.monomial n c := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          pow_succ']; ring
      rw [h1, mul_assoc, shiftAct_X_mul, ih (k + 1)]

/-- Annihilator ideal of an infinite sequence `w : ℕ → ℚ` in `ℚ[X]`. -/
def annIdeal (w : ℕ → ℚ) : Ideal ℚ[X] where
  carrier := {P : ℚ[X] | ∀ k : ℕ, shiftAct P w k = 0}
  add_mem' {P Q} hP hQ k := by rw [shiftAct_add, hP k, hQ k, add_zero]
  zero_mem' k := shiftAct_zero w k
  smul_mem' P {Q} hQ k := shiftAct_mul_eq_zero hQ k

/-- Minimal monic integer polynomial `m ∣ H` annihilating an infinite integer sequence `u : ℕ → ℤ`
satisfying `H`, with nonsingular integer Hankel matrix `W₀(a, b) = u (a + b)`. -/
lemma exists_minimal_monic_annihilator {H : ℤ[X]} (hH : H.Monic) (hH0 : H.coeff 0 ≠ 0)
    {u : ℕ → ℤ}
    (hH_ann : ∀ k : ℕ, ∑ i ∈ Finset.range (H.natDegree + 1), H.coeff i * u (k + i) = 0)
    (hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0) :
    ∃ m : ℤ[X], m.Monic ∧ m ∣ H ∧ 1 ≤ m.natDegree ∧ m.coeff 0 ≠ 0 ∧
      (∀ k : ℕ, ∑ i ∈ Finset.range (m.natDegree + 1), m.coeff i * u (k + i) = 0) ∧
      (Matrix.of fun a b : Fin m.natDegree => u ((a : ℕ) + (b : ℕ))).det ≠ 0 := by
  let w : ℕ → ℚ := fun k => (u k : ℚ)
  let I : Ideal ℚ[X] := annIdeal w
  have hH_mem : H.map (algebraMap ℤ ℚ) ∈ I := by
    intro k
    have hdeg : (H.map (algebraMap ℤ ℚ)).natDegree = H.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int H
    rw [shiftAct_eq_sum_range (show (H.map (algebraMap ℤ ℚ)).natDegree < H.natDegree + 1 by omega)]
    have hstep : (∑ i ∈ Finset.range (H.natDegree + 1),
        ((H.coeff i : ℤ) : ℚ) * (u (k + i) : ℚ)) = 0 := by
      exact_mod_cast hH_ann k
    simpa [w] using hstep
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have : H.map (algebraMap ℤ ℚ) = 0 := by
      rw [hbot, Ideal.mem_bot] at hH_mem; exact hH_mem
    exact (hH.map (algebraMap ℤ ℚ)).ne_zero this
  let g₀ : ℚ[X] := Submodule.IsPrincipal.generator I
  have hg₀_ne : g₀ ≠ 0 := fun h0 => hI_ne (by
    rw [← Ideal.span_singleton_generator I]; change Ideal.span {g₀} = ⊥; rw [h0]; simp)
  let q : ℚ[X] := g₀ * C g₀.leadingCoeff⁻¹
  have hq_mon : q.Monic := Polynomial.monic_mul_leadingCoeff_inv hg₀_ne
  have hq_gen : ∀ P : ℚ[X], P ∈ I ↔ q ∣ P := by
    intro P
    have hspan : I = Ideal.span {g₀} := (Ideal.span_singleton_generator I).symm
    have hmem : P ∈ I ↔ g₀ ∣ P := by rw [hspan, Ideal.mem_span_singleton]
    rw [hmem]
    have hu : IsUnit (C g₀.leadingCoeff) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne))
    have hass : Associated q g₀ := by
      refine ⟨hu.unit, ?_⟩
      dsimp only [q]
      rw [IsUnit.unit_spec, mul_assoc, ← map_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne), map_one, mul_one]
    exact hass.symm.dvd_iff_dvd_left
  have hq_dvd_H : q ∣ H.map (algebraMap ℤ ℚ) := (hq_gen _).mp hH_mem
  obtain ⟨m, hm_eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := ℚ) hH hq_dvd_H
  rw [hq_mon.leadingCoeff, map_one, mul_one] at hm_eq
  have hm_mon : m.Monic := by
    have h1 := congr_arg Polynomial.leadingCoeff hm_eq
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℤ ℚ).injective_int,
      hq_mon.leadingCoeff] at h1
    exact (algebraMap ℤ ℚ).injective_int (by simpa using h1)
  have hm_dvd_H : m ∣ H := by
    rcases hq_dvd_H with ⟨uQ, huQ⟩
    have huQ_mon : uQ.Monic := by
      have h1 := congr_arg Polynomial.leadingCoeff huQ
      rw [(hH.map _).leadingCoeff, Polynomial.leadingCoeff_mul, hq_mon.leadingCoeff, one_mul] at h1
      exact h1.symm
    obtain ⟨uZ, huZ_eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := ℚ) hH
      ⟨q, by rw [mul_comm, huQ]⟩
    rw [huQ_mon.leadingCoeff, map_one, mul_one] at huZ_eq
    refine ⟨uZ, ?_⟩
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [Polynomial.map_mul, hm_eq, huZ_eq, huQ]
  have hm_c0 : m.coeff 0 ≠ 0 := by
    rcases hm_dvd_H with ⟨uZ, huZ⟩
    intro h0; exact hH0 (by rw [huZ, Polynomial.mul_coeff_zero, h0, zero_mul])
  have hm_ann : ∀ k : ℕ,
      ∑ i ∈ Finset.range (m.natDegree + 1), m.coeff i * u (k + i) = 0 := by
    intro k
    have hq_mem : q ∈ I := (hq_gen q).mpr dvd_rfl
    have h1 := hq_mem k
    have hdeg_q : q.natDegree = m.natDegree := by
      rw [← hm_eq, Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
    rw [shiftAct_eq_sum_range (show q.natDegree < m.natDegree + 1 by omega)] at h1
    have h2 : ∑ i ∈ Finset.range (m.natDegree + 1),
        ((m.coeff i : ℤ) : ℚ) * (u (k + i) : ℚ) = 0 := by
      simpa [← hm_eq, w] using h1
    exact_mod_cast h2
  have hm_deg_pos : 1 ≤ m.natDegree := by
    by_contra hlt
    have h0 : m.natDegree = 0 := by omega
    have hm1 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm_mon h0
    have hall0 : ∀ k : ℕ, u k = 0 := fun k => by
      have hk := hm_ann k
      simp [hm1] at hk
      exact hk
    rcases hu_nz with h00 | h01
    · exact h00 (hall0 0)
    · exact h01 (hall0 1)
  refine ⟨m, hm_mon, hm_dvd_H, hm_deg_pos, hm_c0, hm_ann, ?_⟩
  set d := m.natDegree
  let WZ : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun a b => u ((a : ℕ) + (b : ℕ))
  intro hdet0
  have hdetQ : (WZ.map (algebraMap ℤ ℚ)).det = 0 := by
    rw [show WZ.map (algebraMap ℤ ℚ) = (algebraMap ℤ ℚ).mapMatrix WZ from rfl,
      ← RingHom.map_det, hdet0, map_zero]
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  have hrow0 : ∀ a : Fin d, ∑ b : Fin d, w ((a : ℕ) + (b : ℕ)) * c b = 0 := by
    intro a
    have ha := congr_fun hc_mul a
    simpa [Matrix.mulVec, dotProduct, WZ, w] using ha
  have hall_a : ∀ a : ℕ, ∑ b : Fin d, c b * w (a + (b : ℕ)) = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases hlt : a < d
      · have := hrow0 ⟨a, hlt⟩
        simpa [mul_comm] using this
      · set k := a - d
        have ha_eq : k + d = a := Nat.sub_add_cancel (by omega)
        have hstep : ∀ b : Fin d,
            w (a + (b : ℕ)) = -∑ i ∈ Finset.range d, (m.coeff i : ℚ) * w (k + i + (b : ℕ)) := by
          intro b
          have h1 : ∑ i ∈ Finset.range (d + 1), (m.coeff i : ℚ) * w (k + (b : ℕ) + i) = 0 := by
            dsimp only [w]
            exact_mod_cast hm_ann (k + (b : ℕ))
          rw [Finset.sum_range_succ, hm_mon.coeff_natDegree, Int.cast_one, one_mul,
            show k + (b : ℕ) + d = a + (b : ℕ) by omega] at h1
          have hcomm : ∑ i ∈ Finset.range d, (m.coeff i : ℚ) * w (k + (b : ℕ) + i) =
              ∑ i ∈ Finset.range d, (m.coeff i : ℚ) * w (k + i + (b : ℕ)) :=
            Finset.sum_congr rfl fun i _ => by congr 2; omega
          rw [hcomm] at h1
          linarith
        calc ∑ b : Fin d, c b * w (a + (b : ℕ))
            = ∑ b : Fin d, c b * (-∑ i ∈ Finset.range d, (m.coeff i : ℚ) * w (k + i + (b : ℕ))) :=
              Finset.sum_congr rfl fun b _ => by rw [hstep b]
          _ = -∑ i ∈ Finset.range d, (m.coeff i : ℚ) * ∑ b : Fin d, c b * w (k + i + (b : ℕ)) := by
              simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
              rw [Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
          _ = 0 := by
              rw [neg_eq_zero]
              refine Finset.sum_eq_zero fun i hi => ?_
              have hi' := Finset.mem_range.mp hi
              rw [ih (k + i) (by omega), mul_zero]
  let P : ℚ[X] := ∑ b : Fin d, C (c b) * X ^ (b : ℕ)
  have hP_coeff : ∀ j : ℕ, P.coeff j = if h : j < d then c ⟨j, h⟩ else 0 := coeff_sum_fin c
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hc_ne
    funext b
    have := congr_arg (fun f => f.coeff (b : ℕ)) h0
    rw [hP_coeff, Polynomial.coeff_zero] at this
    simpa [b.isLt] using this
  have hP_deg : P.natDegree < d :=
    (Polynomial.natDegree_lt_iff_degree_lt hP_ne).mpr (degree_sum_fin_lt c)
  have hP_mem : P ∈ I := by
    intro a
    rw [shiftAct_eq_sum_range hP_deg, ← Fin.sum_univ_eq_sum_range]
    simpa [hP_coeff] using hall_a a
  have hq_dvd_P : q ∣ P := (hq_gen P).mp hP_mem
  have hle := Polynomial.natDegree_le_of_dvd hq_dvd_P hP_ne
  have hdeg_q : q.natDegree = d := by
    rw [← hm_eq, Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
  omega

/-! ### Part 4: Companion Matrix Mahler Measure Upper Bound & Unified Case 1 Decay -/

/-- Companion matrix of a monic polynomial `m ∈ ℤ[X]` of degree `d`. -/
def companionMat (m : ℤ[X]) : Matrix (Fin m.natDegree) (Fin m.natDegree) ℂ :=
  Matrix.of fun i j =>
    if (i : ℕ) + 1 < m.natDegree then
      if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
    else -(m.coeff (j : ℕ) : ℂ)

lemma companionMat_mul_hankel {m : ℤ[X]} (hm : m.Monic) {u : ℕ → ℤ}
    (hann : ∀ k : ℕ, ∑ i ∈ Finset.range (m.natDegree + 1), m.coeff i * u (k + i) = 0) (s : ℕ) :
    companionMat m *
      (Matrix.of fun i j : Fin m.natDegree => (u (s + (i : ℕ) + (j : ℕ)) : ℂ)) =
      Matrix.of fun i j : Fin m.natDegree => (u (s + 1 + (i : ℕ) + (j : ℕ)) : ℂ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [companionMat, Matrix.of_apply]
  by_cases hi : (i : ℕ) + 1 < m.natDegree
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hi⟩ : Fin m.natDegree)]
    · simp only [↓reduceIte, one_mul]
      congr 2; omega
    · intro k _ hk
      have hne : (k : ℕ) ≠ (i : ℕ) + 1 := fun h => hk (Fin.ext h)
      simp only [hne, ↓reduceIte, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hi, ↓reduceIte]
    have hi_eq : (i : ℕ) + 1 = m.natDegree := by omega
    have hstep : (∑ k ∈ Finset.range (m.natDegree + 1),
        (m.coeff k : ℂ) * (u (s + (j : ℕ) + k) : ℂ)) = 0 := by
      exact_mod_cast hann (s + (j : ℕ))
    rw [Finset.sum_range_succ, hm.coeff_natDegree, Int.cast_one, one_mul] at hstep
    rw [Fin.sum_univ_eq_sum_range (fun k => -(m.coeff k : ℂ) * (u (s + k + (j : ℕ)) : ℂ))
      m.natDegree]
    have hsum_eq : ∑ k ∈ Finset.range m.natDegree, -(m.coeff k : ℂ) * (u (s + k + (j : ℕ)) : ℂ) =
        -∑ k ∈ Finset.range m.natDegree, (m.coeff k : ℂ) * (u (s + (j : ℕ) + k) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by
        rw [neg_mul, show s + k + (j : ℕ) = s + (j : ℕ) + k by omega]
    rw [hsum_eq, show s + 1 + (i : ℕ) + (j : ℕ) = s + (j : ℕ) + m.natDegree by omega]
    linear_combination -hstep

lemma companionMat_pow_mul_hankel {m : ℤ[X]} (hm : m.Monic) {u : ℕ → ℤ}
    (hann : ∀ k : ℕ, ∑ i ∈ Finset.range (m.natDegree + 1), m.coeff i * u (k + i) = 0) (s : ℕ) :
    companionMat m ^ s *
      (Matrix.of fun i j : Fin m.natDegree => (u ((i : ℕ) + (j : ℕ)) : ℂ)) =
      Matrix.of fun i j : Fin m.natDegree => (u (s + (i : ℕ) + (j : ℕ)) : ℂ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, companionMat_mul_hankel hm hann s]

lemma companionMat_mulVec_root {m : ℤ[X]} (hm : m.Monic) {z : ℂ} (hz : Polynomial.aeval z m = 0) :
    companionMat m *ᵥ (fun i : Fin m.natDegree => z ^ (i : ℕ)) =
      z • (fun i : Fin m.natDegree => z ^ (i : ℕ)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, companionMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) + 1 < m.natDegree
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hi⟩ : Fin m.natDegree)]
    · simp only [↓reduceIte, one_mul, pow_succ']
    · intro k _ hk
      have hne : (k : ℕ) ≠ (i : ℕ) + 1 := fun h => hk (Fin.ext h)
      simp only [hne, ↓reduceIte, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hi, ↓reduceIte]
    have hi_eq : (i : ℕ) + 1 = m.natDegree := by omega
    have hev : ∑ k ∈ Finset.range (m.natDegree + 1), (m.coeff k : ℂ) * z ^ k = 0 := by
      have h1 : Polynomial.aeval z m =
          ∑ k ∈ Finset.range (m.natDegree + 1), (m.coeff k : ℂ) * z ^ k := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]; rfl
      rw [← h1]; exact hz
    rw [Finset.sum_range_succ, hm.coeff_natDegree, Int.cast_one, one_mul] at hev
    rw [Fin.sum_univ_eq_sum_range (fun k => -(m.coeff k : ℂ) * z ^ k) m.natDegree]
    have hsum_eq : ∑ k ∈ Finset.range m.natDegree, -(m.coeff k : ℂ) * z ^ k =
        -∑ k ∈ Finset.range m.natDegree, (m.coeff k : ℂ) * z ^ k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq, ← pow_succ', hi_eq]
    linear_combination -hev

lemma companionMat_pow_mulVec_root {m : ℤ[X]} (hm : m.Monic) {z : ℂ}
    (hz : Polynomial.aeval z m = 0) (s : ℕ) :
    (companionMat m ^ s) *ᵥ (fun i : Fin m.natDegree => z ^ (i : ℕ)) =
      (z ^ s) • (fun i : Fin m.natDegree => z ^ (i : ℕ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, companionMat_mulVec_root hm hz,
      smul_smul, pow_succ', mul_comm]

/-- Helper 1 for Case 1: if the Fourier product exceeds `p^(-3)`, then there exists a contiguous
block `[s₀, s₀ + K)` inside `[0, m)` where `(4 L + 2) * |y(s₀ + k)| < p`. -/
private lemma case1_small_block {m p : ℕ} (hp : p.Prime) [NeZero p]
    {z : ℕ → ZMod p}
    (hgt : ((p : ℝ) ^ 3)⁻¹ < ∏ j : Fin m, ‖(1 + addCharP p (z j)) / 2‖) :
    let L := Nat.log 2 p + 6
    let B := Nat.floor ((3 / 2 : ℝ) * ((4 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (p : ℝ))
    let K := m / (B + 1)
    0 < K →
    ∃ s₀ : ℕ, s₀ + K ≤ m ∧
      ∀ k : ℕ, k < K → ((4 * L + 2 : ℕ) : ℤ) * |balMod p (z (s₀ + k))| < (p : ℤ) := by
  intro L B K hK_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let y : ℕ → ℤ := fun j => balMod p (z j)
  have hsum_sq_lt : ∑ j : Fin m, ((y j : ℝ) / (p : ℝ)) ^ 2 < (3 / 2 : ℝ) * Real.log (p : ℝ) := by
    have hprod_le : (∏ j : Fin m, ‖(1 + addCharP p (z j)) / 2‖) ≤
        Real.exp (-2 * ∑ j : Fin m, ((y j : ℝ) / (p : ℝ)) ^ 2) := by
      calc ∏ j : Fin m, ‖(1 + addCharP p (z j)) / 2‖
          ≤ ∏ j : Fin m, Real.exp (-2 * ((y j : ℝ) / (p : ℝ)) ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun j _ => norm_one_add_addCharP_div_two_le_exp (z j))
        _ = Real.exp (∑ j : Fin m, (-2 * ((y j : ℝ) / (p : ℝ)) ^ 2)) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-2 * ∑ j : Fin m, ((y j : ℝ) / (p : ℝ)) ^ 2) := by
            rw [Finset.mul_sum]
    have hlt_exp : ((p : ℝ) ^ 3)⁻¹ < Real.exp (-2 * ∑ j : Fin m, ((y j : ℝ) / (p : ℝ)) ^ 2) :=
      hgt.trans_le hprod_le
    have hlog := Real.log_lt_log (by positivity) hlt_exp
    rw [Real.log_inv, Real.log_pow, Real.log_exp] at hlog
    linarith
  let Bad : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m => (p : ℤ) ≤ ((4 * L + 2 : ℕ) : ℤ) * |y j|
  have hBad_card : Bad.card ≤ B := by
    have h1 : (Bad.card : ℝ) / ((4 * L + 2 : ℕ) : ℝ) ^ 2 ≤
        ∑ j : Fin m, ((y j : ℝ) / (p : ℝ)) ^ 2 := by
      calc (Bad.card : ℝ) / ((4 * L + 2 : ℕ) : ℝ) ^ 2
          = ∑ _j ∈ Bad, (1 / ((4 * L + 2 : ℕ) : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ j ∈ Bad, ((y j : ℝ) / (p : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hjR : (p : ℝ) ≤ ((4 * L + 2 : ℕ) : ℝ) * |(y j : ℝ)| := by exact_mod_cast hj
            have hdiv : 1 / ((4 * L + 2 : ℕ) : ℝ) ≤ |(y j : ℝ)| / (p : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hp_pos]; linarith
            have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ((4 * L + 2 : ℕ) : ℝ))
              hdiv 2
            rw [div_pow, one_pow, div_pow, sq_abs, ← div_pow] at hsq
            exact hsq
        _ ≤ ∑ j : Fin m, ((y j : ℝ) / (p : ℝ)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hlt_R : (Bad.card : ℝ) <
        (3 / 2 : ℝ) * ((4 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (p : ℝ) := by
      have hpos : (0 : ℝ) < ((4 * L + 2 : ℕ) : ℝ) ^ 2 := by positivity
      have hlt2 := h1.trans_lt hsum_sq_lt
      rw [div_lt_iff₀ hpos] at hlt2
      linarith
    exact Nat.le_floor hlt_R.le
  by_contra hno
  push Not at hno
  have hbad_each : ∀ b : Fin (B + 1),
      ∃ j ∈ Bad, (b : ℕ) * K ≤ (j : ℕ) ∧ (j : ℕ) < ((b : ℕ) + 1) * K := by
    intro b
    have hle_m : (b : ℕ) * K + K ≤ m := by
      have h1 : ((b : ℕ) + 1) * K ≤ (B + 1) * K := Nat.mul_le_mul_right K b.isLt
      have h2 : (B + 1) * K ≤ m := Nat.mul_div_le m (B + 1)
      linarith
    obtain ⟨k, hk_lt, hk_ge⟩ := hno ((b : ℕ) * K) hle_m
    have hlt_m : (b : ℕ) * K + k < m := by omega
    refine ⟨⟨(b : ℕ) * K + k, hlt_m⟩, ?_, ?_, ?_⟩
    · simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk_ge
    · show (b : ℕ) * K ≤ (b : ℕ) * K + k; omega
    · show (b : ℕ) * K + k < ((b : ℕ) + 1) * K; nlinarith
  choose f hf_mem hf_lo hf_hi using hbad_each
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ heq
    have h1 := hf_lo b₁; have h2 := hf_hi b₁
    have h3 := hf_lo b₂; have h4 := hf_hi b₂
    rw [heq] at h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
    · have : ((b₁ : ℕ) + 1) * K ≤ (b₂ : ℕ) * K := Nat.mul_le_mul_right K hlt
      omega
    · have : ((b₂ : ℕ) + 1) * K ≤ (b₁ : ℕ) * K := Nat.mul_le_mul_right K hgt'
      omega
  have hcard_le : B + 1 ≤ Bad.card := by
    calc B + 1 = (Finset.univ : Finset (Fin (B + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ Bad.card := Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩; exact hf_mem b
  omega

/-- Helper 2 for Case 1: companion matrix + adjugate + Hadamard gives `M(mp) < 2^(1/(18 * d))`. -/
private lemma case1_companion_mahler_lt {p L K : ℕ} (hp : p.Prime)
    (hL_ge6 : 6 ≤ L) (h2L_gt : 32 * p < 2 ^ L) (hK_ge : 432 * L ^ 4 + 4 * L + 2 ≤ K)
    {H mp : ℤ[X]} (hH_mon : H.Monic) (hH_abs : ∀ i : ℕ, |H.coeff i| ≤ 1)
    (hmp_mon : mp.Monic) (hmp_dvd : mp ∣ H) (hmp_deg_pos : 1 ≤ mp.natDegree)
    (hd_lt : mp.natDegree < 2 * L) {u : ℕ → ℤ}
    (hmp_ann : ∀ k : ℕ, ∑ i ∈ Finset.range (mp.natDegree + 1), mp.coeff i * u (k + i) = 0)
    (hW_det_ne : (Matrix.of fun a b : Fin mp.natDegree => u ((a : ℕ) + (b : ℕ))).det ≠ 0)
    (hu_le_p : ∀ k : ℕ, k < K → ‖(u k : ℂ)‖ ≤ (p : ℝ)) :
    (mp.map (algebraMap ℤ ℂ)).mahlerMeasure <
      (2 : ℝ) ^ ((1 : ℝ) / (18 * (mp.natDegree : ℝ))) := by
  set d := mp.natDegree
  set s := K - 2 * d
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hs_ge : 432 * L ^ 4 + 2 ≤ s := by omega
  let W0 : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => (u ((i : ℕ) + (j : ℕ)) : ℂ)
  let Ws : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => (u (s + (i : ℕ) + (j : ℕ)) : ℂ)
  have hCW : companionMat mp ^ s * W0 = Ws := companionMat_pow_mul_hankel hmp_mon hmp_ann s
  have hW0_det_ge1 : (1 : ℝ) ≤ ‖W0.det‖ := by
    let WZ : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => u ((i : ℕ) + (j : ℕ))
    have hmap : W0 = (algebraMap ℤ ℂ).mapMatrix WZ := by ext i j; simp [W0, WZ]
    rw [hmap, ← RingHom.map_det, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hW_det_ne
  have hadj_bound : ∀ k j : Fin d, ‖W0.adjugate k j‖ ≤ ((d : ℝ) * (p : ℝ)) ^ d := by
    intro k j
    rw [Matrix.adjugate_apply]
    refine (norm_det_le_prod_row_norm _).trans ?_
    calc ∏ a : Fin d, Real.sqrt (∑ b : Fin d, ‖(W0.updateRow j (Pi.single k 1)) a b‖ ^ 2)
        ≤ ∏ _a : Fin d, ((d : ℝ) * (p : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun a _ => ?_
          have hterm : ∀ b : Fin d, ‖(W0.updateRow j (Pi.single k 1)) a b‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
            intro b
            by_cases haj : a = j
            · subst haj
              rw [Matrix.updateRow_self]
              by_cases hbk : b = k
              · subst hbk; simp only [Pi.single_eq_same, norm_one, one_pow]
                have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
                nlinarith
              · simp [Pi.single_eq_of_ne hbk]
            · rw [Matrix.updateRow_ne haj]
              have hle := hu_le_p ((a : ℕ) + (b : ℕ)) (by omega)
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
          calc Real.sqrt (∑ b : Fin d, ‖(W0.updateRow j (Pi.single k 1)) a b‖ ^ 2)
              ≤ Real.sqrt (∑ _b : Fin d, (p : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (Finset.sum_le_sum fun b _ => hterm b)
            _ = Real.sqrt (d : ℝ) * (p : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hp_pos.le]
            _ ≤ (d : ℝ) * (p : ℝ) := by
                have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmp_deg_pos
                have hsqd : Real.sqrt (d : ℝ) ≤ (d : ℝ) :=
                  calc Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) :=
                        Real.sqrt_le_sqrt (by nlinarith)
                    _ = (d : ℝ) := Real.sqrt_sq (by linarith)
                exact mul_le_mul_of_nonneg_right hsqd hp_pos.le
      _ = ((d : ℝ) * (p : ℝ)) ^ d := by simp
  have hCs_entry : ∀ j : Fin d,
      ‖(companionMat mp ^ s) ⟨0, hmp_deg_pos⟩ j‖ ≤ ((d : ℝ) * (p : ℝ)) ^ (d + 1) := by
    intro j
    have hmul : (companionMat mp ^ s) * (W0 * W0.adjugate) = Ws * W0.adjugate := by
      rw [← Matrix.mul_assoc, hCW]
    rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hmul
    have hentry := congr_fun (congr_fun hmul ⟨0, hmp_deg_pos⟩) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at hentry
    have hnorm := congr_arg norm hentry
    rw [norm_mul] at hnorm
    have hsum_le : ‖∑ k : Fin d, Ws ⟨0, hmp_deg_pos⟩ k * W0.adjugate k j‖ ≤
        ((d : ℝ) * (p : ℝ)) ^ (d + 1) := by
      calc ‖∑ k : Fin d, Ws ⟨0, hmp_deg_pos⟩ k * W0.adjugate k j‖
          ≤ ∑ k : Fin d, ‖Ws ⟨0, hmp_deg_pos⟩ k * W0.adjugate k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin d, (p : ℝ) * ((d : ℝ) * (p : ℝ)) ^ d := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hu_le_p (s + 0 + (k : ℕ)) (by omega))
              (hadj_bound k j) (norm_nonneg _) hp_pos.le
        _ = (d : ℝ) * ((p : ℝ) * ((d : ℝ) * (p : ℝ)) ^ d) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((d : ℝ) * (p : ℝ)) ^ (d + 1) := by rw [pow_succ']; ring
    have h1 : ‖(companionMat mp ^ s) ⟨0, hmp_deg_pos⟩ j‖ ≤
        ‖W0.det‖ * ‖(companionMat mp ^ s) ⟨0, hmp_deg_pos⟩ j‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hW0_det_ge1
    linarith
  have hroot_pow_le : ∀ z : ℂ, Polynomial.aeval z mp = 0 →
      (max 1 ‖z‖) ^ s ≤ (2 * (d : ℝ) * (p : ℝ)) ^ (d + 2) := by
    intro z hz
    have hdp_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) * (p : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmp_deg_pos
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
      nlinarith
    by_cases hz1 : ‖z‖ ≤ 1
    · rw [max_eq_left hz1, one_pow]
      exact one_le_pow₀ hdp_ge1
    · push Not at hz1
      rw [max_eq_right hz1.le]
      have hz_lt2 : ‖z‖ < 2 := by
        rcases hmp_dvd with ⟨u, hu⟩
        have hHz : Polynomial.aeval z H = 0 := by rw [hu, map_mul, hz, zero_mul]
        exact norm_lt_two_of_monic_abs_coeff_le_one hH_mon hH_abs hHz
      have heig := congr_fun (companionMat_pow_mulVec_root hmp_mon hz s) ⟨0, hmp_deg_pos⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, pow_zero, mul_one] at heig
      rw [← norm_pow, ← heig]
      calc ‖∑ j : Fin d, (companionMat mp ^ s) ⟨0, hmp_deg_pos⟩ j * z ^ (j : ℕ)‖
          ≤ ∑ j : Fin d, ‖(companionMat mp ^ s) ⟨0, hmp_deg_pos⟩ j * z ^ (j : ℕ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, ((d : ℝ) * (p : ℝ)) ^ (d + 1) * (2 : ℝ) ^ d := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_pow]
            have hzpow : ‖z‖ ^ (j : ℕ) ≤ (2 : ℝ) ^ d :=
              (pow_le_pow_left₀ (norm_nonneg z) hz_lt2.le (j : ℕ)).trans
                (pow_le_pow_right₀ (by norm_num) j.isLt.le)
            exact mul_le_mul (hCs_entry j) hzpow (by positivity) (by positivity)
        _ = (d : ℝ) * (((d : ℝ) * (p : ℝ)) ^ (d + 1) * (2 : ℝ) ^ d) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (2 * (d : ℝ) * (p : ℝ)) ^ (d + 2) := by
            have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hple : (d : ℝ) ≤ (d : ℝ) * (p : ℝ) :=
              le_mul_of_one_le_right (Nat.cast_nonneg d) (by exact_mod_cast hp.one_lt.le)
            have h1 : ((d : ℝ) * (p : ℝ)) ^ (d + 1) * (d : ℝ) ≤
                ((d : ℝ) * (p : ℝ)) ^ (d + 2) := by
              rw [pow_succ]; exact mul_le_mul_of_nonneg_left hple (by positivity)
            have hprod := mul_le_mul h2le h1 (by positivity) (by positivity)
            calc (d : ℝ) * (((d : ℝ) * (p : ℝ)) ^ (d + 1) * (2 : ℝ) ^ d)
                = (2 : ℝ) ^ d * (((d : ℝ) * (p : ℝ)) ^ (d + 1) * (d : ℝ)) := by ring
              _ ≤ (2 : ℝ) ^ (d + 2) * ((d : ℝ) * (p : ℝ)) ^ (d + 2) := hprod
              _ = (2 * (d : ℝ) * (p : ℝ)) ^ (d + 2) := by
                  rw [← mul_pow, mul_assoc]
  have hM_pow_le : (mp.map (algebraMap ℤ ℂ)).mahlerMeasure ^ s ≤
      (2 * (d : ℝ) * (p : ℝ)) ^ (d * (d + 2)) := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      (hmp_mon.map (algebraMap ℤ ℂ)).leadingCoeff, norm_one, one_mul]
    have hcard_r : (mp.map (algebraMap ℤ ℂ)).roots.card = d := by
      rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℂ).injective_int]
    have hpow_m : ∀ t : Multiset ℝ, (∀ x ∈ t, 0 ≤ x) →
        ∀ B₀ : ℝ, 0 ≤ B₀ → (∀ x ∈ t, x ^ s ≤ B₀) → t.prod ^ s ≤ B₀ ^ t.card := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro _ _ _ _; simp
      | cons a t ih =>
        intro hnn B₀ hB₀ hle
        rw [Multiset.prod_cons, mul_pow, Multiset.card_cons, pow_succ']
        exact mul_le_mul (hle a (Multiset.mem_cons_self a t))
          (ih (fun x hx => hnn x (Multiset.mem_cons_of_mem hx)) B₀ hB₀
            (fun x hx => hle x (Multiset.mem_cons_of_mem hx)))
          (pow_nonneg (Multiset.prod_nonneg fun x hx => hnn x (Multiset.mem_cons_of_mem hx)) s) hB₀
    have h1 := hpow_m ((mp.map (algebraMap ℤ ℂ)).roots.map fun z => max 1 ‖z‖)
      (fun x hx => by rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; positivity)
      ((2 * (d : ℝ) * (p : ℝ)) ^ (d + 2)) (by positivity)
      (fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
        have hroot : Polynomial.aeval z mp = 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
            (Polynomial.mem_roots (hmp_mon.map _).ne_zero).mp hz
        exact hroot_pow_le z hroot)
    rw [Multiset.card_map, hcard_r, ← pow_mul, mul_comm (d + 2) d] at h1
    exact h1
  have h4L_le : 4 * L ≤ 2 ^ L := by
    have hgen : ∀ k : ℕ, 4 ≤ k → 4 * k ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk
        by_cases hk4 : k = 3
        · subst hk4; norm_num
        · have := ih (by omega)
          rw [pow_succ]; omega
    exact hgen L (by omega)
  have h2dp_lt : 2 * d * p < 2 ^ (2 * L) := by
    have h1 : 2 * d < 2 ^ L := by omega
    have h2 : p < 2 ^ L := by omega
    rw [mul_comm 2 L, pow_mul, sq]
    exact Nat.mul_lt_mul'' h1 h2
  have hexp_lt : 2 * L * (18 * d * d * (d + 2)) < s := by
    have hd_le : d ≤ 2 * L := hd_lt.le
    have h1 : d + 2 ≤ 3 * L := by omega
    have h2 : 18 * d * d * (d + 2) ≤ 18 * (2 * L) * (2 * L) * (3 * L) := by
      have hdd : d * d ≤ (2 * L) * (2 * L) := Nat.mul_le_mul hd_le hd_le
      have h18 : 18 * d * d ≤ 18 * (2 * L) * (2 * L) := by
        calc 18 * d * d = 18 * (d * d) := by ring
          _ ≤ 18 * ((2 * L) * (2 * L)) := Nat.mul_le_mul_left 18 hdd
          _ = 18 * (2 * L) * (2 * L) := by ring
      exact Nat.mul_le_mul h18 h1
    calc 2 * L * (18 * d * d * (d + 2))
        ≤ 2 * L * (18 * (2 * L) * (2 * L) * (3 * L)) := Nat.mul_le_mul_left _ h2
      _ = 432 * L ^ 4 := by ring
      _ < s := by omega
  have hpow_strict : (2 * (d : ℝ) * (p : ℝ)) ^ (18 * d * d * (d + 2)) < (2 : ℝ) ^ s := by
    have h2dpR : 2 * (d : ℝ) * (p : ℝ) < (2 : ℝ) ^ (2 * L) := by exact_mod_cast h2dp_lt
    have hexp_pos : 0 < 18 * d * d * (d + 2) := by positivity
    calc (2 * (d : ℝ) * (p : ℝ)) ^ (18 * d * d * (d + 2))
        < ((2 : ℝ) ^ (2 * L)) ^ (18 * d * d * (d + 2)) :=
          pow_lt_pow_left₀ h2dpR (by positivity) hexp_pos.ne'
      _ = (2 : ℝ) ^ (2 * L * (18 * d * d * (d + 2))) := by rw [← pow_mul]
      _ < (2 : ℝ) ^ s := pow_lt_pow_right₀ (by norm_num) hexp_lt
  have hM_nn : 0 ≤ (mp.map (algebraMap ℤ ℂ)).mahlerMeasure := Polynomial.mahlerMeasure_nonneg _
  have hMs : ((mp.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (18 * d)) ^ s < (2 : ℝ) ^ s := by
    calc ((mp.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (18 * d)) ^ s
        = ((mp.map (algebraMap ℤ ℂ)).mahlerMeasure ^ s) ^ (18 * d) := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((2 * (d : ℝ) * (p : ℝ)) ^ (d * (d + 2))) ^ (18 * d) :=
          pow_le_pow_left₀ (pow_nonneg hM_nn s) hM_pow_le (18 * d)
      _ = (2 * (d : ℝ) * (p : ℝ)) ^ (18 * d * d * (d + 2)) := by
          rw [← pow_mul]; congr 1; ring
      _ < (2 : ℝ) ^ s := hpow_strict
  have hM18 : (mp.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (18 * d) < 2 := by
    by_contra hge
    push Not at hge
    exact hMs.not_ge (pow_le_pow_left₀ (by norm_num) hge s)
  have h18_pos : (0 : ℝ) < 18 * (d : ℝ) := by positivity
  have hr := Real.rpow_lt_rpow (pow_nonneg hM_nn (18 * d)) hM18 (inv_pos.mpr h18_pos)
  rw [← Real.rpow_natCast _ (18 * d), ← Real.rpow_mul hM_nn, Nat.cast_mul, Nat.cast_ofNat,
    mul_inv_cancel₀ h18_pos.ne', Real.rpow_one] at hr
  rwa [one_div]

/-- Linear-recurrence evaluation identity for `z_j = (ξ + (j + 1) η) r^{j + 1}` in `ZMod p`. -/
private lemma sum_coeff_mul_linear_geom {p : ℕ} (P : ℤ[X]) (hP_deg : 1 ≤ P.natDegree)
    (ξ η r : ZMod p) (a : ℕ) :
    ∑ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i : ZMod p) * ((ξ + ((a + i + 1 : ℕ) : ZMod p) * η) * r ^ (a + i + 1)) =
      r ^ (a + 1) * ((ξ + ((a + 1 : ℕ) : ZMod p) * η) * Polynomial.aeval r P +
        η * r * Polynomial.aeval r P.derivative) := by
  have hevP : Polynomial.aeval r P =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ZMod p) * r ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]; rfl
  have hevdP : Polynomial.aeval r P.derivative =
      ∑ i ∈ Finset.range (P.natDegree + 1), (i : ZMod p) * (P.coeff i : ZMod p) * r ^ (i - 1) := by
    have hlt : P.derivative.natDegree < P.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero,
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ (ZMod p)) hlt r]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_derivative]; simp; ring
  rw [hevP, hevdP, mul_add]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with _ | i
  · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    ring
  · simp only [Nat.add_sub_cancel]
    have hpow : r ^ (a + (i + 1) + 1) = r ^ (a + 1) * r ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    have hlin : ((a + (i + 1) + 1 : ℕ) : ZMod p) =
        ((a + 1 : ℕ) : ZMod p) + ((i + 1 : ℕ) : ZMod p) := by
      push_cast; ring
    rw [hpow, hlin, pow_succ' r i]; ring

set_option maxHeartbeats 600000 in
/-- **Unified Case 1 Fourier Decay Lemma**:
For any prime `p` with `L = Nat.log 2 p + 6`, `M = 8 * L^2`, block bound
`B = ⌊(3/2) (4 L + 2)^2 log p⌋`, `K = m / (B + 1)` satisfying `432 * L^4 + 4 * L + 2 ≤ K`,
any `r : ZMod p` with `r ≠ 0` and `∀ q ∈ [1, M], r ^ q ≠ 1`, and ANY `(ξ, η) ≠ (0, 0)` in
`(ZMod p)^2`:
`∏_{j < m} ‖(1 + e_p((ξ + (j + 1) η) r^{j + 1})) / 2‖ ≤ p ^ (-3)`. -/
theorem case1_fourier_prod_le {m p : ℕ} (hp : p.Prime)
    (hK_ge : 432 * (Nat.log 2 p + 6) ^ 4 + 4 * (Nat.log 2 p + 6) + 2 ≤
      m / (Nat.floor ((3 / 2 : ℝ) * ((4 * (Nat.log 2 p + 6) + 2 : ℕ) : ℝ) ^ 2 *
        Real.log (p : ℝ)) + 1))
    {r : ZMod p} (hr0 : r ≠ 0)
    (hord : ∀ q : ℕ, 1 ≤ q → q ≤ 8 * (Nat.log 2 p + 6) ^ 2 → r ^ q ≠ 1)
    {ξ η : ZMod p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ∏ j : Fin m, ‖(1 + addCharP p ((ξ + ((j : ℕ) + 1 : ℕ) * η) * r ^ ((j : ℕ) + 1))) / 2‖ ≤
      ((p : ℝ) ^ 3)⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set L := Nat.log 2 p + 6
  set B := Nat.floor ((3 / 2 : ℝ) * ((4 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (p : ℝ))
  set K := m / (B + 1)
  have hL_ge6 : 6 ≤ L := by omega
  have hK_pos : 0 < K := by omega
  have h2L_gt_32p : 32 * p < 2 ^ L := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    calc 32 * p < 32 * 2 ^ (Nat.log 2 p + 1) := Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
      _ = 2 ^ 5 * 2 ^ (Nat.log 2 p + 1) := by norm_num
      _ = 2 ^ L := by rw [← pow_add]; congr 1; omega
  have h2L_sq : p ^ 2 < 2 ^ (2 * L) := by
    rw [mul_comm 2 L, pow_mul, sq, sq]
    have hp_lt : p < 2 ^ L := by omega
    exact Nat.mul_lt_mul'' hp_lt hp_lt
  by_contra hgt
  push Not at hgt
  let z : ℕ → ZMod p := fun j => (ξ + ((j + 1 : ℕ) : ZMod p) * η) * r ^ (j + 1)
  obtain ⟨s₀, _, hs₀_small⟩ := case1_small_block hp (z := z) hgt hK_pos
  have hs₀_K : ∀ k < K, ((4 * L + 2 : ℕ) : ℤ) * |balMod p (z (s₀ + k))| < (p : ℤ) := hs₀_small
  obtain ⟨H, hH_mon, hH_c0, hH_deg_pos, hH_deg_lt, hH_abs, hH_r, hH_dr⟩ :=
    exists_monic_small_double_annihilator hp h2L_sq hr0
  let u₀ : ℕ → ℤ := fun k => balMod p (z (s₀ + k))
  have hH_ann_block : ∀ k : ℕ, k + H.natDegree < K →
      ∑ i ∈ Finset.range (H.natDegree + 1), H.coeff i * u₀ (k + i) = 0 := by
    intro k hk
    set S : ℤ := ∑ i ∈ Finset.range (H.natDegree + 1), H.coeff i * u₀ (k + i)
    have hS_mod : (S : ZMod p) = 0 := by
      have hcast : (S : ZMod p) =
          ∑ i ∈ Finset.range (H.natDegree + 1), (H.coeff i : ZMod p) * z (s₀ + k + i) := by
        simp only [S, u₀, Int.cast_sum, Int.cast_mul, balMod_cast, add_assoc]
      rw [hcast]
      have hsum := sum_coeff_mul_linear_geom H hH_deg_pos ξ η r (s₀ + k)
      rw [hH_r, hH_dr, mul_zero, mul_zero, add_zero, mul_zero] at hsum
      exact hsum
    have hS_lt : |S| < (p : ℤ) := by
      have h1 : ((4 * L + 2 : ℕ) : ℤ) * |S| < ((2 * L : ℕ) : ℤ) * (p : ℤ) := by
        calc ((4 * L + 2 : ℕ) : ℤ) * |S|
            ≤ ((4 * L + 2 : ℕ) : ℤ) *
              ∑ i ∈ Finset.range (H.natDegree + 1), |H.coeff i * u₀ (k + i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ = ∑ i ∈ Finset.range (H.natDegree + 1),
              |H.coeff i| * (((4 * L + 2 : ℕ) : ℤ) * |balMod p (z (s₀ + (k + i)))|) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by rw [abs_mul]; dsimp only [u₀]; ring
          _ ≤ ∑ i ∈ Finset.range (H.natDegree + 1),
              1 * (((4 * L + 2 : ℕ) : ℤ) * |balMod p (z (s₀ + (k + i)))|) := by
              refine Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right (hH_abs i) (by positivity)
          _ < ∑ _i ∈ Finset.range (H.natDegree + 1), (p : ℤ) := by
              refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩
                fun i hi => ?_
              have hi' := Finset.mem_range.mp hi
              rw [one_mul]
              exact hs₀_K (k + i) (by omega)
          _ = ((H.natDegree + 1 : ℕ) : ℤ) * (p : ℤ) := by simp
          _ ≤ ((2 * L : ℕ) : ℤ) * (p : ℤ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hH_deg_lt) (by positivity)
      push_cast at h1
      have hLpos : (0 : ℤ) < (L : ℤ) := by omega
      nlinarith only [h1, abs_nonneg S, hLpos]
    have hdvd : (p : ℤ) ∣ S := (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mp hS_mod
    rcases hdvd with ⟨q₀, hq₀⟩
    have : q₀ = 0 := by
      by_contra hq0
      have h1 : 1 ≤ |q₀| := Int.one_le_abs hq0
      have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      rw [hq₀, abs_mul, abs_of_pos hpZ] at hS_lt
      nlinarith only [h1, hS_lt, hpZ]
    rw [hq₀, this, mul_zero]
  have hu₀_nz : u₀ 0 ≠ 0 ∨ u₀ 1 ≠ 0 := by
    have : Fact p.Prime := ⟨hp⟩
    by_contra h0
    push Not at h0
    rcases h0 with ⟨h00, h01⟩
    have hz0 : z s₀ = 0 := by
      rw [← balMod_cast (z s₀)]; change ((u₀ 0 : ℤ) : ZMod p) = 0; simp [h00]
    have hz1 : z (s₀ + 1) = 0 := by
      rw [← balMod_cast (z (s₀ + 1))]; change ((u₀ 1 : ℤ) : ZMod p) = 0; simp [h01]
    have hlin0 : ξ + ((s₀ + 1 : ℕ) : ZMod p) * η = 0 :=
      (mul_eq_zero.mp hz0).resolve_right (pow_ne_zero _ hr0)
    have hlin1 : ξ + ((s₀ + 2 : ℕ) : ZMod p) * η = 0 :=
      (mul_eq_zero.mp hz1).resolve_right (pow_ne_zero _ hr0)
    have hη0 : η = 0 := by
      have hsub := congr_arg₂ (· - ·) hlin1 hlin0
      rw [sub_self] at hsub
      have hsimp : (ξ + ((s₀ + 2 : ℕ) : ZMod p) * η) - (ξ + ((s₀ + 1 : ℕ) : ZMod p) * η) = η := by
        push_cast; ring
      rwa [hsimp] at hsub
    have hξ0 : ξ = 0 := by rw [hη0, mul_zero, add_zero] at hlin0; exact hlin0
    rcases hξη with h | h <;> contradiction
  let uExt : ℕ → ℤ := recExt H hH_deg_pos u₀
  have hrec_eq : ∀ k : ℕ, k < K → uExt k = u₀ k :=
    recExt_eq_on_block hH_mon hH_deg_pos hH_ann_block
  have hrec_nz : uExt 0 ≠ 0 ∨ uExt 1 ≠ 0 := by
    rw [hrec_eq 0 (by omega), hrec_eq 1 (by omega)]
    exact hu₀_nz
  obtain ⟨mp, hmp_mon, hmp_dvd, hmp_deg_pos, hmp_c0, hmp_ann, hW_det_ne⟩ :=
    exists_minimal_monic_annihilator hH_mon hH_c0 (recExt_step hH_mon hH_deg_pos u₀) hrec_nz
  set d := mp.natDegree
  have hd_lt : d < 2 * L :=
    (Polynomial.natDegree_le_of_dvd hmp_dvd hH_mon.ne_zero).trans_lt hH_deg_lt
  have hmp_r : Polynomial.aeval r mp = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    have hstep_mod : ∀ k : ℕ, k + d < K →
        (ξ + ((s₀ + k + 1 : ℕ) : ZMod p) * η) * Polynomial.aeval r mp +
          η * r * Polynomial.aeval r mp.derivative = 0 := by
      intro k hk
      have h2 : ∑ i ∈ Finset.range (d + 1), mp.coeff i * u₀ (k + i) = 0 := by
        rw [← hmp_ann k]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hki : recExt H hH_deg_pos u₀ (k + i) = u₀ (k + i) :=
          hrec_eq (k + i) (by have := Finset.mem_range.mp hi; omega)
        rw [hki]
      have h3 : (∑ i ∈ Finset.range (d + 1), (mp.coeff i : ZMod p) * z (s₀ + k + i)) = 0 := by
        have hcast : ((∑ i ∈ Finset.range (d + 1), mp.coeff i * u₀ (k + i) : ℤ) : ZMod p) = 0 := by
          rw [h2, Int.cast_zero]
        simpa [u₀, balMod_cast, add_assoc] using hcast
      rw [sum_coeff_mul_linear_geom mp hmp_deg_pos ξ η r (s₀ + k)] at h3
      exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ hr0)
    have h0 := hstep_mod 0 (by omega)
    have h1 := hstep_mod 1 (by omega)
    by_cases hη0 : η = 0
    · have hξ0 : ξ ≠ 0 := hξη.resolve_right (not_not.mpr hη0)
      rw [hη0, mul_zero, add_zero, zero_mul, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hξ0
    · have hsub := congr_arg₂ (· - ·) h1 h0
      rw [sub_self] at hsub
      have hsimp : ((ξ + ((s₀ + 1 + 1 : ℕ) : ZMod p) * η) * Polynomial.aeval r mp +
            η * r * Polynomial.aeval r mp.derivative) -
          ((ξ + ((s₀ + 0 + 1 : ℕ) : ZMod p) * η) * Polynomial.aeval r mp +
            η * r * Polynomial.aeval r mp.derivative) = η * Polynomial.aeval r mp := by
        push_cast; ring
      rw [hsimp] at hsub
      exact (mul_eq_zero.mp hsub).resolve_left hη0
  have hu_le_p : ∀ k : ℕ, k < K → ‖(uExt k : ℂ)‖ ≤ (p : ℝ) := by
    intro k hk
    rw [hrec_eq k hk, Complex.norm_intCast]
    have hsm := hs₀_K k hk
    have h1 : (1 : ℤ) ≤ ((4 * L + 2 : ℕ) : ℤ) := by omega
    have hle : |balMod p (z (s₀ + k))| ≤ (p : ℤ) := by
      nlinarith only [hsm, h1, abs_nonneg (balMod p (z (s₀ + k)))]
    exact_mod_cast hle
  have hM_lt := case1_companion_mahler_lt hp hL_ge6 h2L_gt_32p hK_ge hH_mon hH_abs
    hmp_mon hmp_dvd hmp_deg_pos hd_lt hmp_ann hW_det_ne hu_le_p
  obtain ⟨q₀, hq₀_pos, hq₀_le, hr_pow⟩ :=
    exists_pow_eq_one_of_mahlerMeasure_lt hmp_mon hmp_deg_pos hmp_c0 hM_lt hp hmp_r
  have hq₀_le_M : q₀ ≤ 8 * L ^ 2 := by
    have hd_sq : d ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hd_lt.le 2
    calc q₀ ≤ 2 * d ^ 2 := hq₀_le
      _ ≤ 2 * (2 * L) ^ 2 := Nat.mul_le_mul_left 2 hd_sq
      _ = 8 * L ^ 2 := by ring
  exact hord q₀ hq₀_pos hq₀_le_M hr_pow

/-! ### Part 5: Case 1 Single-Root, Double-Root, and Total Contribution -/

private lemma case1_prob_single_le {m p : ℕ} [NeZero p] (hp : p.Prime)
    (hK_ge : 432 * (Nat.log 2 p + 6) ^ 4 + 4 * (Nat.log 2 p + 6) + 2 ≤
      m / (Nat.floor ((3 / 2 : ℝ) * ((4 * (Nat.log 2 p + 6) + 2 : ℕ) : ℝ) ^ 2 *
        Real.log (p : ℝ)) + 1))
    {r : ZMod p} (hr0 : r ≠ 0)
    (hord : ∀ q : ℕ, 1 ≤ q → q ≤ 8 * (Nat.log 2 p + 6) ^ 2 → r ^ q ≠ 1) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
      (if ((monicPoly fun j => (consOne b j : ℕ)).map
          (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) ≤
      (p : ℝ)⁻¹ + ((p : ℝ) ^ 3)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hC : ((((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
      (if ((monicPoly fun j => (consOne b j : ℕ)).map
          (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) =
      (p : ℂ)⁻¹ * ∑ ξ : ZMod p,
        addCharP p (ξ * (1 + r ^ (m + 1))) *
          ∏ j : Fin m, (1 + addCharP p (ξ * r ^ ((j : ℕ) + 1))) / 2 := by
    have hind : ∀ b : Fin m → Fin 2,
        ((if ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) =
        (p : ℂ)⁻¹ * ∑ ξ : ZMod p,
          addCharP p (ξ * (1 + r ^ (m + 1))) *
            addCharP p (∑ j : Fin m, ((b j : ℕ) : ZMod p) * (ξ * r ^ ((j : ℕ) + 1))) := by
      intro b
      rw [eval_monicPoly_consOne]
      have h1 := sum_addCharP (p := p)
        (1 + r ^ (m + 1) + ∑ j : Fin m, ((b j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1))
      have h2 : (p : ℂ)⁻¹ * ∑ ξ : ZMod p,
          addCharP p (ξ * (1 + r ^ (m + 1) +
            ∑ j : Fin m, ((b j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1))) =
          if 1 + r ^ (m + 1) +
            ∑ j : Fin m, ((b j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1) = 0 then 1 else 0 := by
        rw [h1]; split_ifs <;> simp [Nat.cast_ne_zero.mpr hp.ne_zero]
      have h3 : (if 1 + r ^ (m + 1) +
          ∑ j : Fin m, ((b j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1) = 0
          then (1 : ℂ) else 0) =
          ((if 1 + r ^ (m + 1) +
          ∑ j : Fin m, ((b j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1) = 0
          then (1 : ℝ) else 0 : ℝ) : ℂ) := by split_ifs <;> simp
      rw [← h3, ← h2]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [mul_add, addCharP_add, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun j _ => by ring
    push_cast
    simp_rw [hind, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← mul_assoc, mul_comm (((2 : ℂ) ^ m)⁻¹), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((2 : ℂ) ^ m)⁻¹), mul_assoc,
      avg_addCharP_sum_fin]
  have hnorm : ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
      (if ((monicPoly fun j => (consOne b j : ℕ)).map
          (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) =
      ‖(p : ℂ)⁻¹ * ∑ ξ : ZMod p,
        addCharP p (ξ * (1 + r ^ (m + 1))) *
          ∏ j : Fin m, (1 + addCharP p (ξ * r ^ ((j : ℕ) + 1))) / 2‖ := by
    rw [← hC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  rw [hnorm, norm_mul, norm_inv, Complex.norm_natCast]
  have hsplit0 : ∑ ξ : ZMod p, addCharP p (ξ * (1 + r ^ (m + 1))) *
        ∏ j : Fin m, (1 + addCharP p (ξ * r ^ ((j : ℕ) + 1))) / 2 =
      1 + ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), addCharP p (ξ * (1 + r ^ (m + 1))) *
        ∏ j : Fin m, (1 + addCharP p (ξ * r ^ ((j : ℕ) + 1))) / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    simp [addCharP_zero]
  rw [hsplit0]
  have htri : ‖(1 : ℂ) + ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        addCharP p (ξ * (1 + r ^ (m + 1))) *
          ∏ j : Fin m, (1 + addCharP p (ξ * r ^ ((j : ℕ) + 1))) / 2‖ ≤
      1 + (p : ℝ) * ((p : ℝ) ^ 3)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
          ‖addCharP p (ξ * (1 + r ^ (m + 1))) *
            ∏ j : Fin m, (1 + addCharP p (ξ * r ^ ((j : ℕ) + 1))) / 2‖
        ≤ ∑ _ξ ∈ Finset.univ.erase (0 : ZMod p), ((p : ℝ) ^ 3)⁻¹ := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          have hξ0 : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
          rw [norm_mul, norm_addCharP, one_mul, norm_prod]
          have hdec := case1_fourier_prod_le (m := m) hp hK_ge hr0 hord (ξ := ξ) (η := 0)
            (Or.inl hξ0)
          simp only [mul_zero, add_zero] at hdec
          exact hdec
      _ = ((Finset.univ.erase (0 : ZMod p)).card : ℝ) * ((p : ℝ) ^ 3)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * ((p : ℝ) ^ 3)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : (Finset.univ.erase (0 : ZMod p)).card ≤ p := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
            omega
          exact_mod_cast hle
  calc (p : ℝ)⁻¹ * ‖1 + ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
          addCharP p (ξ * (1 + r ^ (m + 1))) *
            ∏ j : Fin m, (1 + addCharP p (ξ * r ^ ((j : ℕ) + 1))) / 2‖
      ≤ (p : ℝ)⁻¹ * (1 + (p : ℝ) * ((p : ℝ) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (p : ℝ)⁻¹ + ((p : ℝ) ^ 3)⁻¹ := by
        rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]

private lemma case1_prob_double_le {m p : ℕ} [NeZero p] (hp : p.Prime)
    (hK_ge : 432 * (Nat.log 2 p + 6) ^ 4 + 4 * (Nat.log 2 p + 6) + 2 ≤
      m / (Nat.floor ((3 / 2 : ℝ) * ((4 * (Nat.log 2 p + 6) + 2 : ℕ) : ℝ) ^ 2 *
        Real.log (p : ℝ)) + 1))
    {r : ZMod p} (hr0 : r ≠ 0)
    (hord : ∀ q : ℕ, 1 ≤ q → q ≤ 8 * (Nat.log 2 p + 6) ^ 2 → r ^ q ≠ 1) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
      (if ((monicPoly fun j => (consOne b j : ℕ)).map
          (Int.castRingHom (ZMod p))).eval r = 0 ∧
          ((monicPoly fun j => (consOne b j : ℕ)).map
          (Int.castRingHom (ZMod p))).derivative.eval r = 0
        then (1 : ℝ) else 0) ≤
      ((p : ℝ) ^ 2)⁻¹ + ((p : ℝ) ^ 3)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hC : ((((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
      (if ((monicPoly fun j => (consOne b j : ℕ)).map
          (Int.castRingHom (ZMod p))).eval r = 0 ∧
          ((monicPoly fun j => (consOne b j : ℕ)).map
          (Int.castRingHom (ZMod p))).derivative.eval r = 0
        then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ q : ZMod p × ZMod p,
        addCharP p (q.1 * (1 + r ^ (m + 1)) + q.2 * (((m + 1 : ℕ) : ZMod p) * r ^ (m + 1))) *
          ∏ j : Fin m,
            (1 + addCharP p ((q.1 + ((j : ℕ) + 1 : ℕ) * q.2) * r ^ ((j : ℕ) + 1))) / 2 := by
    have hind : ∀ b : Fin m → Fin 2,
        ((if ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 ∧
            ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).derivative.eval r = 0
          then (1 : ℝ) else 0 : ℝ) : ℂ) =
        ((p : ℂ) ^ 2)⁻¹ * ∑ q : ZMod p × ZMod p,
          addCharP p (q.1 * (1 + r ^ (m + 1)) + q.2 * (((m + 1 : ℕ) : ZMod p) * r ^ (m + 1))) *
            addCharP p (∑ j : Fin m, ((b j : ℕ) : ZMod p) *
              ((q.1 + ((j : ℕ) + 1 : ℕ) * q.2) * r ^ ((j : ℕ) + 1))) := by
      intro b
      set f := (monicPoly fun j => (consOne b j : ℕ)).map (Int.castRingHom (ZMod p))
      have h1 := sum_addCharP (p := p) (f.eval r)
      have h2 := sum_addCharP (p := p) (r * f.derivative.eval r)
      have hprod_sum : (∑ q : ZMod p × ZMod p,
          addCharP p (q.1 * f.eval r + q.2 * (r * f.derivative.eval r))) =
          (∑ ξ : ZMod p, addCharP p (ξ * f.eval r)) *
            (∑ η : ZMod p, addCharP p (η * (r * f.derivative.eval r))) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ => addCharP_add _ _
      have hLHS : ((p : ℂ) ^ 2)⁻¹ * ∑ q : ZMod p × ZMod p,
          addCharP p (q.1 * f.eval r + q.2 * (r * f.derivative.eval r)) =
          ((if f.eval r = 0 ∧ f.derivative.eval r = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
        rw [hprod_sum, h1, h2]
        by_cases hf1 : f.eval r = 0
        · by_cases hf2 : f.derivative.eval r = 0
          · have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            simp only [hf1, hf2, mul_zero, ↓reduceIte, and_self, Complex.ofReal_one]
            field_simp [hpC]
          · have hrdf : r * f.derivative.eval r ≠ 0 := mul_ne_zero hr0 hf2
            simp [hf1, hf2, hrdf]
        · simp [hf1]
      rw [← hLHS]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← addCharP_add]
      congr 1
      dsimp only [f]
      rw [eval_monicPoly_consOne, mul_eval_deriv_monicPoly_consOne]
      simp only [mul_add, Finset.mul_sum]
      have hsum_combine :
          (∑ j : Fin m, q.1 * (((b j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1))) +
          (∑ j : Fin m, q.2 * ((((j : ℕ) + 1 : ℕ) : ZMod p) *
            ((b j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1))) =
          ∑ j : Fin m, ((b j : ℕ) : ZMod p) *
            ((q.1 + (((j : ℕ) + 1 : ℕ) : ZMod p) * q.2) * r ^ ((j : ℕ) + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linear_combination hsum_combine
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_sum]
    simp_rw [hind, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← mul_assoc, mul_comm (((2 : ℂ) ^ m)⁻¹), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((2 : ℂ) ^ m)⁻¹), mul_assoc,
      avg_addCharP_sum_fin]
  have hnorm : ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
      (if ((monicPoly fun j => (consOne b j : ℕ)).map
          (Int.castRingHom (ZMod p))).eval r = 0 ∧
          ((monicPoly fun j => (consOne b j : ℕ)).map
          (Int.castRingHom (ZMod p))).derivative.eval r = 0
        then (1 : ℝ) else 0) =
      ‖((p : ℂ) ^ 2)⁻¹ * ∑ q : ZMod p × ZMod p,
        addCharP p (q.1 * (1 + r ^ (m + 1)) + q.2 * (((m + 1 : ℕ) : ZMod p) * r ^ (m + 1))) *
          ∏ j : Fin m,
            (1 + addCharP p ((q.1 + ((j : ℕ) + 1 : ℕ) * q.2) * r ^ ((j : ℕ) + 1))) / 2‖ := by
    rw [← hC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  rw [hnorm, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsplit0 : ∑ q : ZMod p × ZMod p,
        addCharP p (q.1 * (1 + r ^ (m + 1)) + q.2 * (((m + 1 : ℕ) : ZMod p) * r ^ (m + 1))) *
          ∏ j : Fin m,
            (1 + addCharP p ((q.1 + ((j : ℕ) + 1 : ℕ) * q.2) * r ^ ((j : ℕ) + 1))) / 2 =
      1 + ∑ q ∈ Finset.univ.erase ((0, 0) : ZMod p × ZMod p),
        addCharP p (q.1 * (1 + r ^ (m + 1)) + q.2 * (((m + 1 : ℕ) : ZMod p) * r ^ (m + 1))) *
          ∏ j : Fin m,
            (1 + addCharP p ((q.1 + ((j : ℕ) + 1 : ℕ) * q.2) * r ^ ((j : ℕ) + 1))) / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : ZMod p × ZMod p))]
    congr 1
    simp [addCharP_zero]
  rw [hsplit0]
  have htri : ‖(1 : ℂ) + ∑ q ∈ Finset.univ.erase ((0, 0) : ZMod p × ZMod p),
        addCharP p (q.1 * (1 + r ^ (m + 1)) + q.2 * (((m + 1 : ℕ) : ZMod p) * r ^ (m + 1))) *
          ∏ j : Fin m,
            (1 + addCharP p ((q.1 + ((j : ℕ) + 1 : ℕ) * q.2) * r ^ ((j : ℕ) + 1))) / 2‖ ≤
      1 + (p : ℝ) ^ 2 * ((p : ℝ) ^ 3)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ Finset.univ.erase ((0, 0) : ZMod p × ZMod p),
          ‖addCharP p (q.1 * (1 + r ^ (m + 1)) +
              q.2 * (((m + 1 : ℕ) : ZMod p) * r ^ (m + 1))) *
            ∏ j : Fin m,
              (1 + addCharP p ((q.1 + ((j : ℕ) + 1 : ℕ) * q.2) * r ^ ((j : ℕ) + 1))) / 2‖
        ≤ ∑ _q ∈ Finset.univ.erase ((0, 0) : ZMod p × ZMod p), ((p : ℝ) ^ 3)⁻¹ := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq0 : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
            have hne := Finset.ne_of_mem_erase hq
            by_contra h0; push Not at h0
            exact hne (Prod.ext h0.1 h0.2)
          rw [norm_mul, norm_addCharP, one_mul, norm_prod]
          exact case1_fourier_prod_le hp hK_ge hr0 hord hq0
      _ = ((Finset.univ.erase ((0, 0) : ZMod p × ZMod p)).card : ℝ) * ((p : ℝ) ^ 3)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 3)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : (Finset.univ.erase ((0, 0) : ZMod p × ZMod p)).card ≤ p ^ 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_prod, ZMod.card, ← sq]
            omega
          exact_mod_cast hle
  calc ((p : ℝ) ^ 2)⁻¹ * ‖1 + ∑ q ∈ Finset.univ.erase ((0, 0) : ZMod p × ZMod p),
          addCharP p (q.1 * (1 + r ^ (m + 1)) + q.2 * (((m + 1 : ℕ) : ZMod p) * r ^ (m + 1))) *
            ∏ j : Fin m,
              (1 + addCharP p ((q.1 + ((j : ℕ) + 1 : ℕ) * q.2) * r ^ ((j : ℕ) + 1))) / 2‖
      ≤ ((p : ℝ) ^ 2)⁻¹ * (1 + (p : ℝ) ^ 2 * ((p : ℝ) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ((p : ℝ) ^ 2)⁻¹ + ((p : ℝ) ^ 3)⁻¹ := by
        rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hp_pos.ne'), one_mul]

/-- Total contribution of all large-order `r ∈ ZMod p` (`ord_p(r) > 8 * (Nat.log 2 p + 6)^2`)
to the average root count of `monicPoly (consOne b)`:
at most `1 + (m + 1) / p + (m + 2) / p^2`. -/
theorem case1_avg_sum_le {m p : ℕ} [NeZero p] (hp : p.Prime)
    (hK_ge : 432 * (Nat.log 2 p + 6) ^ 4 + 4 * (Nat.log 2 p + 6) + 2 ≤
      m / (Nat.floor ((3 / 2 : ℝ) * ((4 * (Nat.log 2 p + 6) + 2 : ℕ) : ℝ) ^ 2 *
        Real.log (p : ℝ)) + 1)) :
    let S1 : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter fun r =>
      r ≠ 0 ∧ r ≠ 1 ∧ ∀ q : ℕ, 1 ≤ q → q ≤ 8 * (Nat.log 2 p + 6) ^ 2 → r ^ q ≠ 1
    ((2 : ℝ) ^ m)⁻¹ *
      ∑ b : Fin m → Fin 2, ∑ r ∈ S1,
        ((if ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) +
         ((m + 1 : ℕ) : ℝ) *
           (if ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).eval r = 0 ∧
               ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).derivative.eval r = 0
            then (1 : ℝ) else 0)) ≤
      1 + ((m + 1 : ℕ) : ℝ) / (p : ℝ) + ((m + 2 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
  intro S1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [Finset.sum_comm, Finset.mul_sum]
  have hr_bound : ∀ r ∈ S1,
      ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
        ((if ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) +
         ((m + 1 : ℕ) : ℝ) *
           (if ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).eval r = 0 ∧
               ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).derivative.eval r = 0
            then (1 : ℝ) else 0)) ≤
        (p : ℝ)⁻¹ + ((p : ℝ) ^ 3)⁻¹ +
          ((m + 1 : ℕ) : ℝ) * (((p : ℝ) ^ 2)⁻¹ + ((p : ℝ) ^ 3)⁻¹) := by
    intro r hrS1
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hrS1
    rcases hrS1 with ⟨hr0, _, hord⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc, mul_comm (((2 : ℝ) ^ m)⁻¹),
      mul_assoc]
    have hP1 := case1_prob_single_le hp hK_ge hr0 hord
    have hP2 := case1_prob_double_le hp hK_ge hr0 hord
    have hmul := mul_le_mul_of_nonneg_left hP2 (Nat.cast_nonneg (m + 1))
    linarith
  calc ∑ r ∈ S1, ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2, _
      ≤ ∑ _r ∈ S1, ((p : ℝ)⁻¹ + ((p : ℝ) ^ 3)⁻¹ +
          ((m + 1 : ℕ) : ℝ) * (((p : ℝ) ^ 2)⁻¹ + ((p : ℝ) ^ 3)⁻¹)) :=
        Finset.sum_le_sum hr_bound
    _ = (S1.card : ℝ) * ((p : ℝ)⁻¹ + ((p : ℝ) ^ 3)⁻¹ +
          ((m + 1 : ℕ) : ℝ) * (((p : ℝ) ^ 2)⁻¹ + ((p : ℝ) ^ 3)⁻¹)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p : ℝ) * ((p : ℝ)⁻¹ + ((p : ℝ) ^ 3)⁻¹ +
          ((m + 1 : ℕ) : ℝ) * (((p : ℝ) ^ 2)⁻¹ + ((p : ℝ) ^ 3)⁻¹)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : S1.card ≤ p := by
          calc S1.card ≤ (Finset.univ : Finset (ZMod p)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = p := by rw [Finset.card_univ, ZMod.card]
        exact_mod_cast hle
    _ = 1 + ((m + 1 : ℕ) : ℝ) / (p : ℝ) + ((m + 2 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
        have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
        push_cast
        field_simp [hpne]
        ring

end

end Green93

