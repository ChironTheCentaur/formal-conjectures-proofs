/-
Erdős Problem 1132, variant `erdos_max` (Erdős 1961, Theorem 1): PARTIAL.

Statement source: google-deepmind/formal-conjectures @ 5df6107b116f,
`FormalConjectures/ErdosProblems/1132.lean` (Apache-2.0). The definitions `lagrangeBasis` and
`lebesgueFunction` below are copied verbatim.

Proved here (Mathlib only, no `sorry`):
* M. Riesz's interpolation identity in polynomial form (`riesz_identity`) and the sharp
  Bernstein inequality `√(1-x²)|p'(x)| ≤ m max|p|` (`bernstein`);
* Markov's inequality with factor two (`markov2`), from Mathlib's Chebyshev extremal property;
* Erdős's steps (19)–(20): at a maximum point `x₀` of `|ω|`,
  `L_n(x₀) ≥ (1/n) ∑ ρₙ(xₖ)/|x₀ - xₖ|` (`rho_sum_le_lebesgue`);
* `erdos_max_of_core`: the upstream conclusion of `erdos_1132.variants.erdos_max`, from the
  named Prop `ErdosCore` (Erdős's Lemmas 1–6 and the case split (21)–(26)), which is NOT proved.

Reference: P. Erdős, Problems and results on the theory of interpolation. II,
Acta Math. Acad. Sci. Hungar. 12 (1961), 235–244.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

open Polynomial Finset Complex

namespace Erdos1132


/-! ### M. Riesz interpolation identity, polynomial form -/

/-- Base point `α = exp(π i / (2m))`. -/
noncomputable def rAlpha (m : ℕ) : ℂ := Complex.exp (Real.pi * I / (2 * m))

/-- Primitive `2m`-th root of unity. -/
noncomputable def rMu (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / ((2 * m : ℕ) : ℂ))

/-- The `2m` roots of `X^(2m) + 1`. -/
noncomputable def rNode (m : ℕ) (k : ℕ) : ℂ := rMu m ^ k * rAlpha m

lemma rMu_prim {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (rMu m) (2 * m) :=
  Complex.isPrimitiveRoot_exp (2 * m) (by omega)

lemma rAlpha_pow {m : ℕ} (hm : 0 < m) : rAlpha m ^ (2 * m) = -1 := by
  rw [rAlpha, ← Complex.exp_nat_mul]
  have : ((2 * m : ℕ) : ℂ) * (Real.pi * I / (2 * m)) = Real.pi * I := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast; field_simp
  rw [this, Complex.exp_pi_mul_I]

lemma rNode_pow {m : ℕ} (hm : 0 < m) (k : ℕ) : rNode m k ^ (2 * m) = -1 := by
  rw [rNode, mul_pow, ← pow_mul, mul_comm k, pow_mul, (rMu_prim hm).pow_eq_one, one_pow, one_mul,
    rAlpha_pow hm]

lemma rNode_injOn {m : ℕ} (hm : 0 < m) :
    Set.InjOn (rNode m) (range (2 * m) : Finset ℕ) := by
  intro i hi j hj h
  have hα : rAlpha m ≠ 0 := Complex.exp_ne_zero _
  simp only [rNode] at h
  have := mul_right_cancel₀ hα h
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact (rMu_prim hm).pow_inj hi hj this

lemma nodal_rNode {m : ℕ} (hm : 0 < m) :
    Lagrange.nodal (range (2 * m)) (rNode m) = X ^ (2 * m) + 1 := by
  have h := X_pow_sub_C_eq_prod (rMu_prim hm) (by omega) (rAlpha_pow hm)
  rw [Lagrange.nodal]
  simp only [rNode]
  rw [← h, map_neg, map_one, sub_neg_eq_add]

lemma rNode_ne_one {m : ℕ} (hm : 0 < m) (k : ℕ) : rNode m k ≠ 1 := by
  intro h
  have := rNode_pow hm k
  rw [h, one_pow] at this
  norm_num at this

lemma norm_rNode {m : ℕ} (hm : 0 < m) (k : ℕ) : ‖rNode m k‖ = 1 := by
  have h : rNode m k ^ (4 * m) = 1 := by
    rw [show 4 * m = 2 * m * 2 by ring, pow_mul, rNode_pow hm]; norm_num
  exact norm_eq_one_of_pow_eq_one h (by omega)

/-- The functional `D f = f'(1) - m f(1)`. -/
noncomputable def rD (m : ℕ) (f : ℂ[X]) : ℂ := (derivative f).eval 1 - m * f.eval 1

/-- The Riesz weights. -/
noncomputable def rW (m : ℕ) (k : ℕ) : ℂ := rNode m k / (m * (1 - rNode m k) ^ 2)

lemma rD_basis {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : k ∈ range (2 * m)) :
    rD m (Lagrange.basis (range (2 * m)) (rNode m) k) = rW m k := by
  classical
  have hN := nodal_rNode hm
  have hid : Lagrange.basis (range (2 * m)) (rNode m) k * (X - C (rNode m k)) =
      C (Lagrange.nodalWeight (range (2 * m)) (rNode m) k) * (X ^ (2 * m) + 1) := by
    rw [← hN, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hk,
      ← Lagrange.nodal_erase_eq_nodal_div hk, Lagrange.nodal_eq_mul_nodal_erase hk]
    ring
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hp := rNode_pow hm k
  have hv0 : rNode m k ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hp; norm_num at hp
  have hw : Lagrange.nodalWeight (range (2 * m)) (rNode m) k = -(rNode m k) / (2 * m) := by
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hk, hN]
    simp only [derivative_add, derivative_X_pow, derivative_one, add_zero, eval_mul, eval_C,
      eval_pow, eval_X]
    have : rNode m k ^ (2 * m - 1) = -(rNode m k)⁻¹ := by
      have h2 : rNode m k ^ (2 * m) = rNode m k ^ (2 * m - 1) * rNode m k := by
        rw [← pow_succ]; congr 1; omega
      rw [h2] at hp
      field_simp
      linear_combination hp
    rw [this]
    push_cast
    field_simp
  have h0 := congrArg (eval 1) hid
  have h1 := congrArg (fun f => eval 1 (derivative f)) hid
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_pow, one_pow, eval_one] at h0
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
    derivative_add, derivative_X_pow, derivative_one, add_zero, zero_mul, zero_add, eval_add,
    eval_mul, eval_sub, eval_X, eval_C, eval_pow, one_pow] at h1
  have hne : (1 : ℂ) - rNode m k ≠ 0 := sub_ne_zero.mpr (Ne.symm (rNode_ne_one hm k))
  rw [hw] at h0 h1
  set b := eval 1 (Lagrange.basis (range (2 * m)) (rNode m) k)
  set d := eval 1 (derivative (Lagrange.basis (range (2 * m)) (rNode m) k))
  set v := rNode m k
  have h0' : (m : ℂ) * b * (1 - v) = -v := by
    have : b * (1 - v) = -v / m := by rw [h0]; field_simp; ring
    rw [mul_assoc, this]; field_simp
  have h1' : d * (1 - v) + b = -v := by
    rw [h1]; push_cast; field_simp
  rw [rD, rW, eq_div_iff (mul_ne_zero hm' (pow_ne_zero 2 hne))]
  linear_combination ((m : ℂ) * (1 - v)) * h1' - ((m : ℂ) * (1 - v) + 1) * h0'

lemma rD_add (m : ℕ) (f g : ℂ[X]) : rD m (f + g) = rD m f + rD m g := by
  simp only [rD, derivative_add, eval_add]; ring

lemma rD_C_mul (m : ℕ) (a : ℂ) (f : ℂ[X]) : rD m (C a * f) = a * rD m f := by
  simp only [rD, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]; ring

lemma rD_sum (m : ℕ) (s : Finset ℕ) (f : ℕ → ℂ[X]) :
    rD m (∑ i ∈ s, f i) = ∑ i ∈ s, rD m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rD]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, rD_add, ih]

lemma rD_nodal {m : ℕ} : rD m (X ^ (2 * m) + 1) = 0 := by
  simp only [rD, derivative_add, derivative_X_pow, derivative_one, add_zero, eval_mul, eval_C,
    eval_pow, eval_X, one_pow, eval_add, eval_one]
  push_cast; ring

/-- **M. Riesz's interpolation identity** in polynomial form: for `deg P ≤ 2m`,
`P'(1) - m P(1) = ∑ₖ wₖ P(ζₖ)` over the roots `ζₖ` of `X^(2m) + 1`. -/
theorem riesz_identity {m : ℕ} (hm : 0 < m) {P : ℂ[X]} (hP : P.natDegree ≤ 2 * m) :
    rD m P = ∑ k ∈ range (2 * m), rW m k * P.eval (rNode m k) := by
  classical
  set c := P.coeff (2 * m)
  set Q := P - C c * (X ^ (2 * m) + 1)
  have hQdeg : Q.degree < (range (2 * m)).card := by
    rw [card_range]
    have hdeg : (X ^ (2 * m) + 1 : ℂ[X]).natDegree = 2 * m := by
      rw [natDegree_add_eq_left_of_degree_lt] <;> simp; omega
    refine (degree_lt_iff_coeff_zero _ _).2 fun j hj => ?_
    have hj' : 2 * m ≤ j := by exact_mod_cast hj
    simp only [Q, coeff_sub, coeff_C_mul, coeff_add, coeff_X_pow, coeff_one]
    rcases hj'.lt_or_eq with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [show j ≠ 2 * m by omega, show j ≠ 0 by omega]
    · subst h; simp [c, show 2 * m ≠ 0 by omega]
  have hQ := Lagrange.eq_interpolate (rNode_injOn hm) hQdeg
  have hPQ : P = Q + C c * (X ^ (2 * m) + 1) := by simp [Q]
  have hval : ∀ k, Q.eval (rNode m k) = P.eval (rNode m k) := by
    intro k
    simp [Q, rNode_pow hm k]
  have h1 : rD m P = rD m Q := by
    conv_lhs => rw [hPQ]
    rw [rD_add, rD_C_mul, rD_nodal, mul_zero, add_zero]
  rw [h1]
  conv_lhs => rw [hQ]
  rw [Lagrange.interpolate_apply, rD_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [rD_C_mul, rD_basis hm hk, hval, mul_comm]

/-- The weights are real and negative: `wₖ = 1 / (m (2 Re ζₖ - 2))`. -/
lemma rW_eq {m : ℕ} (hm : 0 < m) (k : ℕ) :
    rW m k = ((1 / (m * (2 * (rNode m k).re - 2)) : ℝ) : ℂ) := by
  have hn := norm_rNode hm k
  set v := rNode m k
  have hv0 : v ≠ 0 := by intro h; rw [h] at hn; simp at hn
  have hinv : v⁻¹ = (starRingEnd ℂ) v := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
  have hre : (2 * (v.re : ℂ) - 2) = v + v⁻¹ - 2 := by
    rw [hinv, show v + (starRingEnd ℂ) v - 2 = (v + (starRingEnd ℂ) v) - 2 by ring, Complex.add_conj]
    push_cast; ring
  have hne : (1 : ℂ) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm (rNode_ne_one hm k))
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hden : (v + v⁻¹ - 2) ≠ 0 := by
    rw [show v + v⁻¹ - 2 = (1 - v) ^ 2 / v by field_simp; ring]
    exact div_ne_zero (pow_ne_zero 2 hne) hv0
  rw [rW]
  push_cast
  rw [hre]
  field_simp
  ring

lemma rNode_re_lt {m : ℕ} (hm : 0 < m) (k : ℕ) : (rNode m k).re < 1 := by
  have hn := norm_rNode hm k
  have hle : (rNode m k).re ≤ 1 := (Complex.re_le_norm _).trans hn.le
  refine hle.lt_of_ne fun h => rNode_ne_one hm k ?_
  have him : (rNode m k).im = 0 := by
    have := Complex.sq_norm (rNode m k)
    rw [hn, Complex.normSq_apply, h] at this
    nlinarith [sq_nonneg (rNode m k).im]
  exact Complex.ext h him

lemma rW_sum {m : ℕ} (hm : 0 < m) : ∑ k ∈ range (2 * m), rW m k = -m := by
  have h := riesz_identity hm (P := X ^ (2 * m)) (by simp)
  simp only [rD, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, one_pow,
    rNode_pow hm] at h
  have : ∑ k ∈ range (2 * m), rW m k * -1 = -∑ k ∈ range (2 * m), rW m k := by
    rw [← sum_neg_distrib]; simp
  rw [this] at h
  push_cast at h
  linear_combination h

/-- **Riesz–Bernstein bound**: if `deg P ≤ 2m` and `|P| ≤ M` at the roots of `X^(2m)+1`, then
`|P'(1) - m P(1)| ≤ m M`. -/
theorem riesz_bound {m : ℕ} (hm : 0 < m) {P : ℂ[X]} (hP : P.natDegree ≤ 2 * m) {M : ℝ}
    (hM : ∀ k, ‖P.eval (rNode m k)‖ ≤ M) : ‖rD m P‖ ≤ m * M := by
  rw [riesz_identity hm hP]
  set r : ℕ → ℝ := fun k => 1 / (m * (2 * (rNode m k).re - 2))
  have hr : ∀ k, r k < 0 := by
    intro k
    have := rNode_re_lt hm k
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    exact div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg hm0 (by linarith))
  have hsum : ∑ k ∈ range (2 * m), r k = -m := by
    have := rW_sum hm
    simp only [rW_eq hm] at this
    exact_mod_cast this
  calc ‖∑ k ∈ range (2 * m), rW m k * P.eval (rNode m k)‖
      ≤ ∑ k ∈ range (2 * m), ‖rW m k * P.eval (rNode m k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (2 * m), (-r k) * M := by
        refine sum_le_sum fun k _ => ?_
        rw [norm_mul, rW_eq hm, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (hr k)]
        exact mul_le_mul_of_nonneg_left (hM k) (by linarith [hr k])
    _ = m * M := by rw [← sum_mul, sum_neg_distrib, hsum, neg_neg]

/-! ### Bernstein's inequality for real algebraic polynomials -/

/-- The complex polynomial `z^m p((u z + u⁻¹ z⁻¹)/2)`. -/
noncomputable def liftPoly (p : ℝ[X]) (m : ℕ) (u : ℂ) : ℂ[X] :=
  ∑ i ∈ range (m + 1), C ((p.coeff i : ℂ) / 2 ^ i) * X ^ (m - i) * (C u * X ^ 2 + C u⁻¹) ^ i

lemma natDegree_liftPoly (p : ℝ[X]) (m : ℕ) (u : ℂ) : (liftPoly p m u).natDegree ≤ 2 * m := by
  unfold liftPoly
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  have hq : (C u * X ^ 2 + C u⁻¹ : ℂ[X]).natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  calc (C ((p.coeff i : ℂ) / 2 ^ i) * X ^ (m - i) * (C u * X ^ 2 + C u⁻¹) ^ i).natDegree
      ≤ (C ((p.coeff i : ℂ) / 2 ^ i) * X ^ (m - i)).natDegree
          + ((C u * X ^ 2 + C u⁻¹) ^ i).natDegree := natDegree_mul_le
    _ ≤ (m - i) + 2 * i := by
        gcongr
        · exact (natDegree_C_mul_le _ _).trans (by simp)
        · exact (natDegree_pow_le_of_le i hq).trans (le_of_eq (by ring))
    _ ≤ 2 * m := by omega

lemma eval_map_ofReal (p : ℝ[X]) (r : ℝ) :
    (p.map Complex.ofRealHom).eval (r : ℂ) = ((p.eval r : ℝ) : ℂ) := by
  rw [eval_map, show (r : ℂ) = Complex.ofRealHom r from rfl, eval₂_hom]
  rfl

lemma eval_liftPoly {p : ℝ[X]} {m : ℕ} (hdeg : p.natDegree ≤ m) (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (liftPoly p m u).eval z =
      z ^ m * (p.map Complex.ofRealHom).eval ((u * z + u⁻¹ * z⁻¹) / 2) := by
  have hlt : (p.map Complex.ofRealHom).natDegree < m + 1 := by
    rw [natDegree_map]; omega
  rw [eval_eq_sum_range' hlt, mul_sum, liftPoly, eval_finsetSum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, coeff_map, Complex.ofRealHom_eq_coe]
  have hzm : z ^ m = z ^ (m - i) * z ^ i := by rw [← pow_add]; congr 1; omega
  rw [hzm]
  have : u * z ^ 2 + u⁻¹ = z * (u * z + u⁻¹ * z⁻¹) := by field_simp
  rw [this, mul_pow, div_pow]
  ring

lemma rD_liftPoly {p : ℝ[X]} {m : ℕ} (hdeg : p.natDegree ≤ m) (u : ℂ) :
    rD m (liftPoly p m u) =
      (derivative (p.map Complex.ofRealHom)).eval ((u + u⁻¹) / 2) * ((u - u⁻¹) / 2) := by
  set pc := p.map Complex.ofRealHom
  set g : ℂ → ℂ := fun z => (u * z + u⁻¹ * z⁻¹) / 2
  have hg : HasDerivAt g ((u - u⁻¹) / 2) 1 := by
    have h1 : HasDerivAt (fun z : ℂ => u * z) u 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_mul u
    have h2 : HasDerivAt (fun z : ℂ => u⁻¹ * z⁻¹) (u⁻¹ * (-(1 ^ 2)⁻¹)) 1 :=
      (hasDerivAt_inv one_ne_zero).const_mul u⁻¹
    have := (h1.add h2).div_const 2
    convert this using 1
    simp; ring
  have hF : HasDerivAt (fun z => z ^ m * pc.eval (g z))
      (((m : ℂ) * 1 ^ (m - 1)) * pc.eval (g 1) +
        1 ^ m * ((derivative pc).eval (g 1) * ((u - u⁻¹) / 2))) 1 := by
    have hp : HasDerivAt (fun z => pc.eval (g z)) ((derivative pc).eval (g 1) * ((u - u⁻¹) / 2)) 1 :=
      (pc.hasDerivAt (g 1)).comp 1 hg
    exact (hasDerivAt_pow m 1).mul hp
  have hev : (fun z => (liftPoly p m u).eval z) =ᶠ[nhds 1] (fun z => z ^ m * pc.eval (g z)) := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with z hz
    exact eval_liftPoly hdeg u hz
  have hD := ((liftPoly p m u).hasDerivAt 1).congr_of_eventuallyEq hev.symm
  have hD' := hD.unique hF
  have hg1 : g 1 = (u + u⁻¹) / 2 := by simp [g]
  rw [rD, hD', eval_liftPoly hdeg u one_ne_zero, hg1]
  simp only [one_pow, mul_one, one_mul, inv_one]
  ring

lemma re_eq_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) : (w + w⁻¹) / 2 = ((w.re : ℝ) : ℂ) := by
  have hinv : w⁻¹ = (starRingEnd ℂ) w := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]; simp
  rw [hinv, Complex.add_conj]; push_cast; ring

/-- **Bernstein's inequality**: `|sin θ · p'(cos θ)| ≤ m · max_{[-1,1]} |p|` for `deg p ≤ m`. -/
theorem bernstein_sin {p : ℝ[X]} {m : ℕ} (hdeg : p.natDegree ≤ m) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) (θ : ℝ) :
    |Real.sin θ * (derivative p).eval (Real.cos θ)| ≤ m * M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [eq_C_of_natDegree_le_zero hdeg]
    simp
  set u : ℂ := Complex.exp (θ * I)
  have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hbound : ∀ k, ‖(liftPoly p m u).eval (rNode m k)‖ ≤ M := by
    intro k
    have hz := norm_rNode hm k
    have hz0 : rNode m k ≠ 0 := by intro h; rw [h] at hz; simp at hz
    rw [eval_liftPoly hdeg u hz0, norm_mul, norm_pow, hz, one_pow, one_mul]
    have hw : ‖u * rNode m k‖ = 1 := by rw [norm_mul, hu1, hz, one_mul]
    rw [show u * rNode m k + u⁻¹ * (rNode m k)⁻¹ = u * rNode m k + (u * rNode m k)⁻¹ by
      rw [mul_inv]]
    rw [re_eq_of_norm_one hw, eval_map_ofReal, Complex.norm_real, Real.norm_eq_abs]
    apply hM
    have := Complex.abs_re_le_norm (u * rNode m k)
    rw [hw] at this
    exact abs_le.mp this
  have hR := riesz_bound hm (natDegree_liftPoly p m u) hbound
  rw [rD_liftPoly hdeg u] at hR
  have hc : (u + u⁻¹) / 2 = ((Real.cos θ : ℝ) : ℂ) := by
    rw [re_eq_of_norm_one hu1, Complex.exp_ofReal_mul_I_re]
  have hs : (u - u⁻¹) / 2 = I * ((Real.sin θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg]
    simp only [u]
    ring_nf
    rw [I_sq]; ring
  rw [hc, hs, derivative_map, eval_map_ofReal, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hR
  rw [abs_mul]; linarith [mul_comm |(derivative p).eval (Real.cos θ)| |Real.sin θ|]

/-- Bernstein at a point of `[-1,1]`: `√(1-x²) |p'(x)| ≤ m M`. -/
theorem bernstein {p : ℝ[X]} {m : ℕ} (hdeg : p.natDegree ≤ m) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (1 - x ^ 2) * |(derivative p).eval x| ≤ m * M := by
  have h := bernstein_sin hdeg hM (Real.arccos x)
  rw [Real.sin_arccos, Real.cos_arccos hx.1 hx.2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  exact h

/-- Markov at the endpoint `1`, from Mathlib's Chebyshev extremal property. -/
lemma markov_one {p : ℝ[X]} {m : ℕ} (hdeg : p.natDegree ≤ m) {M : ℝ} (hMpos : 0 < M)
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) :
    |(derivative p).eval 1| ≤ (m : ℝ) ^ 2 * M := by
  have hdeg' : ∀ q : ℝ[X], q.natDegree ≤ m → q.degree ≤ (m : ℕ) := fun q hq =>
    (degree_le_natDegree).trans (by exact_mod_cast hq)
  have hT : (derivative (Polynomial.Chebyshev.T ℝ (m : ℤ))).eval 1 = (m : ℝ) ^ 2 := by
    rw [Polynomial.Chebyshev.derivative_T_eval_one]; push_cast; ring
  set P := C (1 / M) * p
  have hPdeg : P.natDegree ≤ m := (natDegree_C_mul_le _ _).trans hdeg
  have hPb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ 1 := by
    intro y hy
    rw [eval_mul, eval_C, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul,
      div_le_one hMpos]
    exact hM y hy
  have hnPb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(-P).eval y| ≤ 1 := by
    intro y hy; rw [eval_neg, abs_neg]; exact hPb y hy
  have h1 := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1)
    (le_refl (1 : ℝ)) (hdeg' P hPdeg) hPb
  have h2 := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1)
    (le_refl (1 : ℝ)) (hdeg' (-P) (by rwa [natDegree_neg])) hnPb
  simp only [Function.iterate_one, hT, derivative_neg, eval_neg] at h1 h2
  have hPd : (derivative P).eval 1 = (derivative p).eval 1 / M := by
    simp [P, derivative_mul]; ring
  rw [hPd] at h1 h2
  rw [abs_le]
  constructor
  · have := (div_le_iff₀ hMpos).mp (by rw [neg_div]; linarith : -( (derivative p).eval 1) / M ≤ (m : ℝ) ^ 2)
    linarith
  · have := (div_le_iff₀ hMpos).mp h1
    linarith

/-- One-sided Markov: `(1+x)/2 · |p'(x)| ≤ m² M` for `x ∈ [-1,1]`. -/
lemma markov_half {p : ℝ[X]} {m : ℕ} (hdeg : p.natDegree ≤ m) {M : ℝ} (hMpos : 0 < M)
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + x) / 2 * |(derivative p).eval x| ≤ (m : ℝ) ^ 2 * M := by
  set a := (1 + x) / 2
  set b := (x - 1) / 2
  set q := p.comp (C a * X + C b)
  have hqdeg : q.natDegree ≤ m := by
    refine natDegree_comp_le.trans ?_
    have : (C a * X + C b).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (natDegree_C_mul_le _ _).trans (by simp)
    calc p.natDegree * (C a * X + C b).natDegree ≤ m * 1 := Nat.mul_le_mul hdeg this
      _ = m := by ring
  have hqM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ M := by
    intro y hy
    rw [eval_comp]
    apply hM
    simp only [eval_add, eval_mul, eval_C, eval_X, a, b]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h := markov_one hqdeg hMpos hqM
  have hd : (derivative q).eval 1 = a * (derivative p).eval x := by
    simp only [q, derivative_comp, eval_mul, eval_comp, derivative_add, derivative_mul,
      derivative_C, zero_mul, derivative_X, mul_one, zero_add, add_zero, eval_C, eval_add, eval_X]
    rw [show a + b = x by simp only [a, b]; ring]
  rw [hd, abs_mul, abs_of_nonneg (by simp only [a]; linarith [hx.1])] at h
  exact h

/-- Markov with factor two: `|p'(x)| ≤ 2 m² M` on `[-1,1]`. -/
theorem markov2 {p : ℝ[X]} {m : ℕ} (hdeg : p.natDegree ≤ m) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative p).eval x| ≤ 2 * (m : ℝ) ^ 2 * M := by
  -- reduce to `M > 0` by an `ε` argument
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set M' := M + ε / (2 * ((m : ℝ) ^ 2 + 1))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hpos : 0 < ε / (2 * ((m : ℝ) ^ 2 + 1)) := by positivity
  have hM'pos : 0 < M' := by linarith
  have hM' : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M' := fun y hy => by
    linarith [hM y hy]
  have key : |(derivative p).eval x| ≤ 2 * (m : ℝ) ^ 2 * M' := by
    rcases le_total 0 x with h0 | h0
    · have h := markov_half hdeg hM'pos hM' hx
      have : 1 / 2 ≤ (1 + x) / 2 := by linarith
      nlinarith [abs_nonneg ((derivative p).eval x), sq_nonneg (m : ℝ)]
    · -- reflect
      set r := p.comp (-X)
      have hrdeg : r.natDegree ≤ m := by
        refine natDegree_comp_le.trans ?_
        simp only [natDegree_neg, natDegree_X, mul_one]; exact hdeg
      have hrM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |r.eval y| ≤ M' := by
        intro y hy; rw [eval_comp]; simp only [eval_neg, eval_X]
        exact hM' _ ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hx' : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h := markov_half hrdeg hM'pos hrM hx'
      have hd : (derivative r).eval (-x) = -(derivative p).eval x := by
        simp [r, derivative_comp]
      rw [hd, abs_neg] at h
      have : 1 / 2 ≤ (1 + -x) / 2 := by linarith
      nlinarith [abs_nonneg ((derivative p).eval x), sq_nonneg (m : ℝ)]
  have : 2 * (m : ℝ) ^ 2 * M' = 2 * (m : ℝ) ^ 2 * M + (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 + 1) * ε := by
    simp only [M']; field_simp
  have hfrac : (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-- The weight `ρₙ(x) = max(√(1-x²), 1/(2n))`. -/
noncomputable def rho (n : ℕ) (x : ℝ) : ℝ := max (Real.sqrt (1 - x ^ 2)) (1 / (2 * n))

/-- Combined Bernstein–Markov: `ρₘ(x) |p'(x)| ≤ m M` on `[-1,1]`, for `deg p ≤ m`, `m ≥ 1`. -/
theorem bernstein_markov {p : ℝ[X]} {m : ℕ} (hm : 0 < m) (hdeg : p.natDegree ≤ m) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    rho m x * |(derivative p).eval x| ≤ m * M := by
  rw [rho, max_mul_of_nonneg _ _ (abs_nonneg _)]
  refine max_le (bernstein hdeg hM hx) ?_
  have h := markov2 hdeg hM hx
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  calc 1 / (2 * m) * |(derivative p).eval x| ≤ 1 / (2 * m) * (2 * (m : ℝ) ^ 2 * M) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = m * M := by field_simp

/-! ### Upstream definitions (verbatim) and the node bridge -/

/-- (upstream, verbatim) -/
noncomputable def lagrangeBasis (n : ℕ) (x : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (∏ i ∈ (Finset.range n).erase k, (t - x i)) / ∏ i ∈ (Finset.range n).erase k, (x k - x i)

/-- (upstream, verbatim) -/
noncomputable def lebesgueFunction (n : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, |lagrangeBasis n x k t|

/-- The node polynomial `ω(t) = ∏_{i<n} (t - x i)`. -/
noncomputable def omega (n : ℕ) (x : ℕ → ℝ) : ℝ[X] := Lagrange.nodal (range n) x

lemma natDegree_omega (n : ℕ) (x : ℕ → ℝ) : (omega n x).natDegree = n := by
  simp [omega, Lagrange.natDegree_nodal]

lemma eval_omega_node {n : ℕ} {x : ℕ → ℝ} {k : ℕ} (hk : k < n) : (omega n x).eval (x k) = 0 :=
  Lagrange.eval_nodal_at_node (mem_range.mpr hk)

lemma derivative_omega_node {n : ℕ} {x : ℕ → ℝ} {k : ℕ} (hk : k < n) :
    (derivative (omega n x)).eval (x k) = ∏ i ∈ (range n).erase k, (x k - x i) := by
  classical
  rw [omega, Lagrange.eval_nodal_derivative_eval_node_eq (mem_range.mpr hk), Lagrange.eval_nodal]

lemma derivative_omega_node_ne {n : ℕ} {x : ℕ → ℝ} (hx : Set.InjOn x (Set.Iio n)) {k : ℕ}
    (hk : k < n) : (derivative (omega n x)).eval (x k) ≠ 0 := by
  rw [derivative_omega_node hk, prod_ne_zero_iff]
  intro i hi
  rw [mem_erase, mem_range] at hi
  exact sub_ne_zero.mpr fun h => hi.1 (hx (Set.mem_Iio.mpr hi.2) (Set.mem_Iio.mpr hk) h.symm)

/-- `|l_k(t)| = |ω(t)| / (|ω'(x_k)| |t - x_k|)` off the node `x_k`. -/
lemma abs_lagrangeBasis {n : ℕ} {x : ℕ → ℝ} {k : ℕ} (hk : k < n) {t : ℝ} (ht : t ≠ x k) :
    |lagrangeBasis n x k t| =
      |(omega n x).eval t| / (|(derivative (omega n x)).eval (x k)| * |t - x k|) := by
  classical
  have hnum : (omega n x).eval t = (t - x k) * ∏ i ∈ (range n).erase k, (t - x i) := by
    rw [omega, Lagrange.nodal_eq_mul_nodal_erase (mem_range.mpr hk), eval_mul, Lagrange.eval_nodal]
    simp
  rw [lagrangeBasis, derivative_omega_node hk, hnum, abs_div, abs_mul]
  have : |t - x k| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr ht)
  field_simp

/-- **Erdős (19)–(20)**: at a maximum point `x₀` of `|ω|` on `[-1,1]`,
`L_n(x₀) ≥ (1/n) ∑ₖ ρₙ(xₖ) / |x₀ - xₖ|`, from Bernstein–Markov applied to `ω`. -/
theorem rho_sum_le_lebesgue {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ}
    (hxI : ∀ k < n, x k ∈ Set.Icc (-1 : ℝ) 1) (hx : Set.InjOn x (Set.Iio n)) {x₀ : ℝ}
    (hmax : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(omega n x).eval y| ≤ |(omega n x).eval x₀|)
    (hne : (omega n x).eval x₀ ≠ 0) :
    (1 / n) * ∑ k ∈ range n, rho n (x k) / |x₀ - x k| ≤ lebesgueFunction n x x₀ := by
  rw [lebesgueFunction, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_range.mp hk
  have hxk : x₀ ≠ x k := fun h => hne (h ▸ eval_omega_node hk')
  rw [abs_lagrangeBasis hk' hxk]
  have hd := derivative_omega_node_ne hx hk'
  have hBM := bernstein_markov (by omega) (le_of_eq (natDegree_omega n x)) hmax (hxI k hk')
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hdpos : 0 < |(derivative (omega n x)).eval (x k)| := abs_pos.mpr hd
  have hdist : 0 < |x₀ - x k| := abs_pos.mpr (sub_ne_zero.mpr hxk)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 / n * rho n (x k) * (|(derivative (omega n x)).eval (x k)| * |x₀ - x k|)
      = (1 / n) * |x₀ - x k| * (rho n (x k) * |(derivative (omega n x)).eval (x k)|) := by ring
    _ ≤ (1 / n) * |x₀ - x k| * (n * |(omega n x).eval x₀|) :=
        mul_le_mul_of_nonneg_left hBM (by positivity)
    _ = |(omega n x).eval x₀| * |x₀ - x k| := by field_simp

/-- A maximum point of `|ω|` on `[-1,1]` exists and is not a node. -/
lemma exists_max_omega (n : ℕ) (x : ℕ → ℝ) :
    ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1, (∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |(omega n x).eval y| ≤ |(omega n x).eval x₀|) ∧ (omega n x).eval x₀ ≠ 0 := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    ((omega n x).continuous.abs.continuousOn)
  refine ⟨x₀, hx₀, fun y hy => isMaxOn_iff.mp hmax y hy, fun h0 => ?_⟩
  have hω : omega n x ≠ 0 := (Lagrange.nodal_monic).ne_zero
  apply hω
  refine eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_ (Set.Icc_infinite (by norm_num :
    (-1 : ℝ) < 1)))
  intro y hy
  have := isMaxOn_iff.mp hmax y hy
  rw [h0, abs_zero, abs_nonpos_iff] at this
  exact this

/-- The remaining core of Erdős's 1961 Theorem 1, after (19)–(20): at a maximum point `x₀` of
`|ω|`, either the weighted node sum is at least `(2/π) log n - C`, or the Lebesgue function
exceeds `(2/π) log n - C` somewhere (the Lemma 6 branch). -/
def ErdosCore : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ → ℝ, (∀ k < n, x k ∈ Set.Icc (-1 : ℝ) 1) →
    Set.InjOn x (Set.Iio n) → ∀ x₀ ∈ Set.Icc (-1 : ℝ) 1,
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, |(omega n x).eval y| ≤ |(omega n x).eval x₀|) →
      (2 / Real.pi * Real.log n - C < (1 / n) * ∑ k ∈ range n, rho n (x k) / |x₀ - x k|) ∨
      ∃ t ∈ Set.Icc (-1 : ℝ) 1, 2 / Real.pi * Real.log n - C < lebesgueFunction n x t

theorem erdos_max_of_core (h : ErdosCore) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ → ℝ, (∀ k < n, x k ∈ Set.Icc (-1 : ℝ) 1) →
      Set.InjOn x (Set.Iio n) →
        ∃ t ∈ Set.Icc (-1 : ℝ) 1, 2 / Real.pi * Real.log n - C < lebesgueFunction n x t := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n hn x hxI hx => ?_⟩
  obtain ⟨x₀, hx₀, hmax, hne⟩ := exists_max_omega n x
  rcases hC n hn x hxI hx x₀ hx₀ hmax with h1 | h2
  · exact ⟨x₀, hx₀, h1.trans_le (rho_sum_le_lebesgue hn hxI hx hmax hne)⟩
  · exact h2

end Erdos1132
