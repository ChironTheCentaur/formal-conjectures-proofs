module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Topology

namespace PompeiuProblem

variable {N : ℕ}

abbrev RigidMotion (N : ℕ) :=
  AffineIsometryEquiv ℝ (EuclideanSpace ℝ (Fin (N + 1))) (EuclideanSpace ℝ (Fin (N + 1)))

def HasPompeiuProperty (Ω : Set (EuclideanSpace ℝ (Fin (N + 1)))) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ, Continuous f →
    (∀ σ : RigidMotion N, (∫ x in Set.image σ Ω, f x) = 0) → ∀ x, f x = 0

def IsBall (Ω : Set (EuclideanSpace ℝ (Fin (N + 1)))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin (N + 1))) (r : ℝ), 0 < r ∧ Ω = Metric.ball c r

section ProofHelpers

open scoped Pointwise

private noncomputable def weight (N : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ ((N : ℝ) / 2)

private noncomputable def phi (N : ℕ) (α : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, Real.cos (α * t) * weight N t

private noncomputable def phi' (N : ℕ) (α : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, -(t * Real.sin (α * t) * weight N t)

private noncomputable def phi'' (N : ℕ) (α : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, -(t ^ 2 * Real.cos (α * t) * weight N t)

private lemma continuous_weight (N : ℕ) : Continuous (weight N) := by
  unfold weight
  refine (continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr ?_
  positivity

private lemma weight_nonneg {N : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ weight N t := by
  unfold weight
  apply Real.rpow_nonneg
  nlinarith [ht.1, ht.2]

private lemma weight_le_one {N : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    weight N t ≤ 1 := by
  unfold weight
  refine Real.rpow_le_one ?_ ?_ ?_
  · nlinarith [ht.1, ht.2]
  · nlinarith [ht.1, ht.2]
  · positivity

private lemma hasDerivAt_phi (N : ℕ) (α : ℝ) :
    HasDerivAt (phi N) (phi' N α) α := by
  have hF_cont : ∀ a : ℝ, Continuous (fun t => Real.cos (a * t) * weight N t) := fun a =>
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul (continuous_weight N)
  have hF'_cont : Continuous (fun t => -(t * Real.sin (α * t) * weight N t)) :=
    ((continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (continuous_weight N)).neg
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-1 : ℝ)) (b := 1) (x₀ := α) (s := Set.univ)
    (F := fun a t => Real.cos (a * t) * weight N t)
    (F' := fun a t => -(t * Real.sin (a * t) * weight N t))
    (bound := fun _ => (1 : ℝ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun a => (hF_cont a).aestronglyMeasurable)
    ((hF_cont α).intervalIntegrable (-1) 1)
    hF'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht a _ => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
      have hw0 : 0 ≤ weight N t := weight_nonneg htIcc
      have hw1 : weight N t ≤ 1 := weight_le_one htIcc
      have ht1 : |t| ≤ 1 := abs_le.mpr htIcc
      have hsin1 : |Real.sin (a * t)| ≤ 1 := Real.abs_sin_le_one (a * t)
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg hw0]
      have h1 : |t| * |Real.sin (a * t)| ≤ 1 := by
        nlinarith [abs_nonneg t, abs_nonneg (Real.sin (a * t))]
      nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (Real.sin (a * t)))])
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ a _ => by
      have hd : HasDerivAt (fun x => Real.cos (x * t) * weight N t)
          (-Real.sin (a * t) * (1 * t) * weight N t) a :=
        (((hasDerivAt_id a).mul_const t).cos).mul_const (weight N t)
      convert hd using 1
      ring)
  exact h.2

private lemma hasDerivAt_phi' (N : ℕ) (α : ℝ) :
    HasDerivAt (phi' N) (phi'' N α) α := by
  have hF_cont : ∀ a : ℝ, Continuous (fun t => -(t * Real.sin (a * t) * weight N t)) := fun a =>
    ((continuous_id.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (continuous_weight N)).neg
  have hF'_cont : Continuous (fun t => -(t ^ 2 * Real.cos (α * t) * weight N t)) :=
    (((continuous_pow 2).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (continuous_weight N)).neg
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (-1 : ℝ)) (b := 1) (x₀ := α) (s := Set.univ)
    (F := fun a t => -(t * Real.sin (a * t) * weight N t))
    (F' := fun a t => -(t ^ 2 * Real.cos (a * t) * weight N t))
    (bound := fun _ => (1 : ℝ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun a => (hF_cont a).aestronglyMeasurable)
    ((hF_cont α).intervalIntegrable (-1) 1)
    hF'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht a _ => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
      have hw0 : 0 ≤ weight N t := weight_nonneg htIcc
      have hw1 : weight N t ≤ 1 := weight_le_one htIcc
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [htIcc.1, htIcc.2]
      have hcos1 : |Real.cos (a * t)| ≤ 1 := Real.abs_cos_le_one (a * t)
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
        abs_of_nonneg hw0]
      have h1 : t ^ 2 * |Real.cos (a * t)| ≤ 1 := by
        nlinarith [sq_nonneg t, abs_nonneg (Real.cos (a * t))]
      nlinarith [mul_nonneg (sq_nonneg t) (abs_nonneg (Real.cos (a * t)))])
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ a _ => by
      have hd1 : HasDerivAt (fun x => Real.sin (x * t)) (Real.cos (a * t) * (1 * t)) a :=
        ((hasDerivAt_id a).mul_const t).sin
      have hd2 : HasDerivAt (fun x => -(t * Real.sin (x * t) * weight N t))
          (-(t * (Real.cos (a * t) * (1 * t)) * weight N t)) a :=
        ((hd1.const_mul t).mul_const (weight N t)).neg
      convert hd2 using 1
      ring)
  exact h.2

private lemma phi_ode (N : ℕ) (α : ℝ) :
    α * phi'' N α + ((N : ℝ) + 2) * phi' N α + α * phi N α = 0 := by
  let p : ℝ := (N : ℝ) / 2 + 1
  have hp1 : 1 ≤ p := by
    dsimp [p]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp0 : p ≠ 0 := by linarith
  let u : ℝ → ℝ := fun t => (1 - t ^ 2) ^ p
  let u' : ℝ → ℝ := fun t => -((N : ℝ) + 2) * t * weight N t
  let v : ℝ → ℝ := fun t => Real.sin (α * t)
  let v' : ℝ → ℝ := fun t => α * Real.cos (α * t)
  have hu : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (0 - (2 : ℕ) * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    have h2 : HasDerivAt (fun x : ℝ => x ^ p) (p * (1 - t ^ 2) ^ (p - 1)) (1 - t ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inr hp1)
    have h3 : HasDerivAt u (p * (1 - t ^ 2) ^ (p - 1) * (0 - (2 : ℕ) * t ^ (2 - 1))) t := by
      simpa only [u, Function.comp_def] using h2.comp t h1
    convert h3 using 1
    dsimp [u', weight, p]
    have hsub : (N : ℝ) / 2 + 1 - 1 = (N : ℝ) / 2 := by ring
    rw [hsub]
    ring
  have hv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => α * s) (α * 1) t := (hasDerivAt_id t).const_mul α
    have h2 : HasDerivAt v (Real.cos (α * t) * (α * 1)) t := h1.sin
    convert h2 using 1
    dsimp [v']
    ring
  have hu'int : IntervalIntegrable u' volume (-1) 1 := by
    have hcont : Continuous u' :=
      ((continuous_const.mul continuous_id).mul (continuous_weight N))
    exact hcont.intervalIntegrable (-1) 1
  have hv'int : IntervalIntegrable v' volume (-1) 1 := by
    have hcont : Continuous v' :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable (-1) 1
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu hv hu'int hv'int
  have hu1 : u 1 = 0 := by
    dsimp [u]
    norm_num [Real.zero_rpow hp0]
  have hum1 : u (-1) = 0 := by
    dsimp [u]
    norm_num [Real.zero_rpow hp0]
  rw [hu1, hum1] at hibp
  simp only [zero_mul, sub_self] at hibp
  have hu'v_int : IntervalIntegrable (fun t => u' t * v t) volume (-1) 1 :=
    hu'int.mul_continuousOn ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousOn)
  have huv'_int : IntervalIntegrable (fun t => u t * v' t) volume (-1) 1 := by
    have hu_cont : Continuous u :=
      (continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr (by linarith)
    exact hv'int.continuousOn_mul hu_cont.continuousOn
  rw [intervalIntegral.integral_add hu'v_int huv'_int] at hibp
  have hterm1 : (∫ t in (-1 : ℝ)..1, u' t * v t) = ((N : ℝ) + 2) * phi' N α := by
    dsimp [phi', u', v]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hterm2 : (∫ t in (-1 : ℝ)..1, u t * v' t) = α * (phi N α + phi'' N α) := by
    have hphi_int : IntervalIntegrable (fun t => Real.cos (α * t) * weight N t) volume (-1) 1 :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (continuous_weight N)).intervalIntegrable (-1) 1
    have hphi''_int : IntervalIntegrable
        (fun t => -(t ^ 2 * Real.cos (α * t) * weight N t)) volume (-1) 1 :=
      ((((continuous_pow 2).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (continuous_weight N)).neg).intervalIntegrable (-1) 1
    dsimp [phi, phi'']
    rw [← intervalIntegral.integral_add hphi_int hphi''_int,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hu_eq : u t = (1 - t ^ 2) * weight N t := by
      dsimp [u, weight, p]
      rcases eq_or_lt_of_le h1t with h0 | hpos
      · rw [← h0, Real.zero_rpow hp0, zero_mul]
      · rw [Real.rpow_add_one hpos.ne', mul_comm]
    rw [hu_eq]
    dsimp [v']
    ring
  rw [hterm1, hterm2] at hibp
  linarith

private lemma exists_pos_phi_eq_zero (N : ℕ) :
    ∃ α : ℝ, 0 < α ∧ phi N α = 0 := by
  by_contra hno
  push Not at hno
  let k : ℝ := ((N : ℝ) + 2) / 2
  let c : ℝ := k * (k - 1)
  let A : ℝ := (N : ℝ) + 2
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let ψ : ℝ → ℝ := fun α => α ^ k * phi N α
  let ψ' : ℝ → ℝ := fun α => α ^ k * phi' N α + k * α ^ (k - 1) * phi N α
  let ψ'' : ℝ → ℝ := fun α => -(1 - c / α ^ 2) * ψ α
  have hψ_deriv : ∀ α : ℝ, 0 < α → HasDerivAt ψ (ψ' α) α := fun α hα => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ k) (k * α ^ (k - 1)) α :=
      Real.hasDerivAt_rpow_const (Or.inl hα.ne')
    have h2 : HasDerivAt (phi N) (phi' N α) α := hasDerivAt_phi N α
    convert h1.mul h2 using 1
    dsimp [ψ']
    ring
  have hψ'_deriv : ∀ α : ℝ, 0 < α → HasDerivAt ψ' (ψ'' α) α := fun α hα => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ k) (k * α ^ (k - 1)) α :=
      Real.hasDerivAt_rpow_const (Or.inl hα.ne')
    have h2 : HasDerivAt (fun x : ℝ => x ^ (k - 1)) ((k - 1) * α ^ (k - 1 - 1)) α :=
      Real.hasDerivAt_rpow_const (Or.inl hα.ne')
    have h3 : HasDerivAt (phi N) (phi' N α) α := hasDerivAt_phi N α
    have h4 : HasDerivAt (phi' N) (phi'' N α) α := hasDerivAt_phi' N α
    have hsum := (h1.mul h4).add ((h2.const_mul k).mul h3)
    convert hsum using 1
    have hrpow1 : α ^ k = α * α ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by ring]
      rw [Real.rpow_add hα, Real.rpow_one]
    have hrpow2 : α ^ (k - 1 - 1) = α ^ k / α ^ 2 := by
      have heq : k - 1 - 1 = k - 2 := by ring
      rw [heq, Real.rpow_sub hα, Real.rpow_two]
    have hode := phi_ode N α
    have h2k : 2 * k = (N : ℝ) + 2 := by dsimp [k]; ring
    dsimp [ψ'', ψ, c]
    rw [hrpow2]
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
    have hmain : α ^ k * phi'' N α + 2 * k * α ^ (k - 1) * phi' N α = -(α ^ k * phi N α) := by
      calc α ^ k * phi'' N α + 2 * k * α ^ (k - 1) * phi' N α
          = α ^ (k - 1) * (α * phi'' N α + ((N : ℝ) + 2) * phi' N α) := by
              rw [hrpow1, ← h2k]; ring
        _ = α ^ (k - 1) * (-(α * phi N α)) := by
              congr 1; linarith
        _ = -(α ^ k * phi N α) := by
              rw [hrpow1]; ring
    field_simp [hα2]
    linarith [mul_eq_mul_right_iff.mpr (Or.inl hmain : _ ∨ α ^ 2 = 0)]
  have hψ_ne : ∀ α ∈ Set.Icc A (A + 2 * Real.pi), ψ α ≠ 0 := fun α hα => by
    have hαpos : 0 < α := lt_of_lt_of_le hA_pos hα.1
    exact mul_ne_zero (Real.rpow_pos_of_pos hαpos k).ne' (hno α hαpos)
  let s : ℝ := if 0 < ψ A then 1 else -1
  have hs_ne : s ≠ 0 := by
    dsimp [s]; split_ifs <;> norm_num
  let h : ℝ → ℝ := fun α => s * ψ α
  let h' : ℝ → ℝ := fun α => s * ψ' α
  let h'' : ℝ → ℝ := fun α => s * ψ'' α
  have hhA : 0 < h A := by
    have hne : ψ A ≠ 0 := hψ_ne A ⟨le_refl A, by linarith [Real.pi_pos]⟩
    dsimp [h, s]
    split_ifs with hpos
    · linarith
    · push Not at hpos
      have : ψ A < 0 := lt_of_le_of_ne hpos hne
      linarith
  have hh_cont : ContinuousOn h (Set.Icc A (A + 2 * Real.pi)) := fun α hα => by
    have hαpos : 0 < α := lt_of_lt_of_le hA_pos hα.1
    exact ((hψ_deriv α hαpos).const_mul s).continuousAt.continuousWithinAt
  have hh_pos : ∀ α ∈ Set.Icc A (A + 2 * Real.pi), 0 < h α := fun α hα => by
    by_contra hle
    push Not at hle
    have hne : h α ≠ 0 := mul_ne_zero hs_ne (hψ_ne α hα)
    have hlt : h α < 0 := lt_of_le_of_ne hle hne
    have hsub : Set.Icc A α ⊆ Set.Icc A (A + 2 * Real.pi) :=
      Set.Icc_subset_Icc_right hα.2
    have h0mem : (0 : ℝ) ∈ Set.Icc (h α) (h A) := ⟨hlt.le, hhA.le⟩
    obtain ⟨ξ, hξmem, hξ0⟩ := intermediate_value_Icc' hα.1 (hh_cont.mono hsub) h0mem
    exact mul_ne_zero hs_ne (hψ_ne ξ (hsub hξmem)) hξ0
  let g : ℝ → ℝ := fun α => Real.sin ((α - A) / 2)
  let g' : ℝ → ℝ := fun α => (1 / 2) * Real.cos ((α - A) / 2)
  have hg_deriv : ∀ α : ℝ, HasDerivAt g (g' α) α := fun α => by
    have h1 : HasDerivAt (fun x : ℝ => (x - A) / 2) (1 / 2) α :=
      ((hasDerivAt_id α).sub_const A).div_const 2
    convert h1.sin using 1
    dsimp [g']
    ring
  have hg'_deriv : ∀ α : ℝ, HasDerivAt g' (-(1 / 4) * g α) α := fun α => by
    have h1 : HasDerivAt (fun x : ℝ => (x - A) / 2) (1 / 2) α :=
      ((hasDerivAt_id α).sub_const A).div_const 2
    convert (h1.cos).const_mul (1 / 2) using 1
    dsimp [g]
    ring
  let W : ℝ → ℝ := fun α => h' α * g α - h α * g' α
  have hW_deriv : ∀ α : ℝ, 0 < α →
      HasDerivAt W (-(1 - c / α ^ 2 - 1 / 4) * h α * g α) α := fun α hα => by
    have hh1 : HasDerivAt h (h' α) α := (hψ_deriv α hα).const_mul s
    have hh2 : HasDerivAt h' (h'' α) α := (hψ'_deriv α hα).const_mul s
    have hW := (hh2.mul (hg_deriv α)).sub (hh1.mul (hg'_deriv α))
    convert hW using 1
    dsimp [h'', h, ψ'']
    ring
  have hW_cont : ContinuousOn W (Set.Icc A (A + 2 * Real.pi)) := fun α hα => by
    have hαpos : 0 < α := lt_of_lt_of_le hA_pos hα.1
    exact (hW_deriv α hαpos).continuousAt.continuousWithinAt
  have hW_anti : StrictAntiOn W (Set.Icc A (A + 2 * Real.pi)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc A (A + 2 * Real.pi)) hW_cont fun α hα => ?_
    rw [interior_Icc] at hα
    have hαpos : 0 < α := lt_of_lt_of_le hA_pos hα.1.le
    rw [(hW_deriv α hαpos).deriv]
    have hhα : 0 < h α := hh_pos α ⟨hα.1.le, hα.2.le⟩
    have hgα : 0 < g α := by
      dsimp [g]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
    have hc_le : c / α ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hαpos)]
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hA_le_α : A ≤ α := hα.1.le
      dsimp [c, k, A] at *
      nlinarith
    have hcoeff : 0 < 1 - c / α ^ 2 - 1 / 4 := by linarith
    nlinarith [mul_pos hcoeff hhα]
  have hW_lt : W (A + 2 * Real.pi) < W A :=
    hW_anti ⟨le_refl A, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], le_refl _⟩ (by linarith [Real.pi_pos])
  have hWA : W A < 0 := by
    have hgA : g A = 0 := by dsimp [g]; simp
    have hg'A : g' A = 1 / 2 := by dsimp [g']; simp
    dsimp [W]
    rw [hgA, hg'A]
    linarith
  have hWB : 0 < W (A + 2 * Real.pi) := by
    have hgB : g (A + 2 * Real.pi) = 0 := by
      dsimp [g]
      have : (A + 2 * Real.pi - A) / 2 = Real.pi := by ring
      rw [this, Real.sin_pi]
    have hg'B : g' (A + 2 * Real.pi) = -(1 / 2) := by
      dsimp [g']
      have : (A + 2 * Real.pi - A) / 2 = Real.pi := by ring
      rw [this, Real.cos_pi]
      ring
    have hhB : 0 < h (A + 2 * Real.pi) :=
      hh_pos (A + 2 * Real.pi) ⟨by linarith [Real.pi_pos], le_refl _⟩
    dsimp [W]
    rw [hgB, hg'B]
    linarith
  linarith

private noncomputable def splitEquiv (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin N) :=
  ((MeasurableEquiv.toLp 2 (Fin (N + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin N → ℝ)))

private lemma volume_preserving_splitEquiv (N : ℕ) :
    MeasurePreserving (splitEquiv N) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (N + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (N + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin N → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin N))
  exact h3.comp (h2.comp h1)

private lemma splitEquiv_fst (N : ℕ) (z : EuclideanSpace ℝ (Fin (N + 1))) :
    (splitEquiv N z).1 = z 0 := rfl

private lemma splitEquiv_norm_sq (N : ℕ) (z : EuclideanSpace ℝ (Fin (N + 1))) :
    ‖z‖ ^ 2 = (splitEquiv N z).1 ^ 2 + ‖(splitEquiv N z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private lemma integral_cos_unitBall (N : ℕ) (α : ℝ) :
    (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1, Real.cos (α * z 0)) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) * phi N α := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin N)) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1}
  have hpre : (splitEquiv N) ⁻¹' S = Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 := by
    ext z
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    rw [← splitEquiv_norm_sq N z]
    constructor
    · intro h
      nlinarith [norm_nonneg z]
    · intro h
      nlinarith [norm_nonneg z]
  have h1 : (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1, Real.cos (α * z 0)) =
      ∫ p in S, Real.cos (α * p.1) := by
    rw [← hpre]
    exact (volume_preserving_splitEquiv N).setIntegral_preimage_emb
      (splitEquiv N).measurableEmbedding (fun p => Real.cos (α * p.1)) S
  have hS_open : IsOpen S :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_norm.comp continuous_snd |>.pow 2))
      continuous_const
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hS_sub : S ⊆ Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin N)) 1 := by
    intro p hp
    simp only [S, Set.mem_ofPred_eq] at hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    constructor
    · rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖p.2‖]
    · nlinarith [sq_nonneg p.1, norm_nonneg p.2]
  have hf_int : Integrable (S.indicator (fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
      Real.cos (α * p.1))) volume := by
    rw [integrable_indicator_iff hS_meas]
    have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) => Real.cos (α * p.1)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_fst)
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin N)) 1)).mono_set hS_sub
  rw [h1, ← integral_indicator hS_meas, Measure.volume_eq_prod, integral_prod _ hf_int]
  have hinner : ∀ t : ℝ,
      (∫ w : EuclideanSpace ℝ (Fin N), S.indicator (fun p => Real.cos (α * p.1)) (t, w)) =
        (Set.Ioo (-1 : ℝ) 1).indicator
          (fun t => volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
            (Real.cos (α * t) * weight N t)) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsq : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
      have hslice : ∀ w : EuclideanSpace ℝ (Fin N),
          S.indicator (fun p => Real.cos (α * p.1)) (t, w) =
            (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt (1 - t ^ 2))).indicator
              (fun _ => Real.cos (α * t)) w := by
        intro w
        have hmem : (t, w) ∈ S ↔ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N))
            (Real.sqrt (1 - t ^ 2)) := by
          simp only [S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
          rw [Real.lt_sqrt (norm_nonneg w)]
          constructor <;> intro h <;> linarith
        by_cases hw : (t, w) ∈ S
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem.mp hw)]
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hmem.mpr hw)]
      simp_rw [hslice]
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      have hvol := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin N))) 0 hsq
      rw [finrank_euclideanSpace_fin] at hvol
      have hvol_real : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N))
          (Real.sqrt (1 - t ^ 2))) =
          weight N t * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
        rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ← measureReal_def]
        congr 1
        dsimp [weight]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1t.le]
        congr 1
        ring
      rw [hvol_real]
      ring
    · rw [Set.indicator_of_notMem ht]
      have h1t : 1 ≤ t ^ 2 := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
        rcases ht with hle | hge <;> nlinarith
      have hzero : ∀ w : EuclideanSpace ℝ (Fin N),
          S.indicator (fun p => Real.cos (α * p.1)) (t, w) = 0 := by
        intro w
        refine Set.indicator_of_notMem ?_ _
        simp only [S, Set.mem_ofPred_eq, not_lt]
        nlinarith [sq_nonneg ‖w‖]
      simp_rw [hzero]
      simp
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rfl

private lemma integral_sin_ball_zero (N : ℕ) (a r : ℝ) :
    (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r, Real.sin (a * y 0)) = 0 := by
  have h := Measure.setIntegral_comp_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))))
    (fun y => Real.sin (a * y 0))
    (Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r) (by norm_num : (-1 : ℝ) ≠ 0)
  rw [smul_ball (by norm_num : (-1 : ℝ) ≠ 0), smul_zero, Real.norm_eq_abs, abs_neg, abs_one,
    one_mul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul] at h
  have hfun : ∀ y : EuclideanSpace ℝ (Fin (N + 1)),
      Real.sin (a * ((-1 : ℝ) • y) 0) = -Real.sin (a * y 0) := by
    intro y
    simp [mul_neg, Real.sin_neg]
  simp_rw [hfun, integral_neg] at h
  linarith

private lemma integral_cos_ball (N : ℕ) (a : ℝ)
    (p : EuclideanSpace ℝ (Fin (N + 1))) (r : ℝ) :
    (∫ x in Metric.ball p r, Real.cos (a * x 0)) =
      Real.cos (a * p 0) *
        (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r, Real.cos (a * y 0)) := by
  have hadd : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin (N + 1)) => y + p) volume volume :=
    measurePreserving_add_right volume p
  have hpre : (fun y : EuclideanSpace ℝ (Fin (N + 1)) => y + p) ⁻¹' Metric.ball p r =
      Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm]
  have h1 := hadd.setIntegral_preimage_emb (MeasurableEquiv.addRight p).measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin (N + 1)) => Real.cos (a * x 0)) (Metric.ball p r)
  rw [hpre] at h1
  rw [← h1]
  have hexpand : ∀ y : EuclideanSpace ℝ (Fin (N + 1)),
      Real.cos (a * (y + p) 0) =
        Real.cos (a * p 0) * Real.cos (a * y 0) - Real.sin (a * p 0) * Real.sin (a * y 0) := by
    intro y
    have h0 : a * (y + p) 0 = a * y 0 + a * p 0 := by
      simp [PiLp.add_apply, mul_add]
    rw [h0, Real.cos_add]
    ring
  simp_rw [hexpand]
  have hproj : Continuous (fun y : EuclideanSpace ℝ (Fin (N + 1)) => y 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) 0
  have hcos_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (N + 1)) =>
      Real.cos (a * p 0) * Real.cos (a * y 0))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r) volume := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (N + 1)) =>
        Real.cos (a * p 0) * Real.cos (a * y 0)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hproj))
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) r)).mono_set
      Metric.ball_subset_closedBall
  have hsin_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (N + 1)) =>
      Real.sin (a * p 0) * Real.sin (a * y 0))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r) volume := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (N + 1)) =>
        Real.sin (a * p 0) * Real.sin (a * y 0)) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul hproj))
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1))) r)).mono_set
      Metric.ball_subset_closedBall
  rw [integral_sub hcos_int hsin_int, integral_const_mul, integral_const_mul,
    integral_sin_ball_zero, mul_zero, sub_zero]

private lemma integral_cos_ball_zero_scale (N : ℕ) (α r : ℝ) (hr : 0 < r) :
    (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1, Real.cos (α * z 0)) =
      |(r ^ (N + 1))⁻¹| *
        (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r, Real.cos ((α / r) * y 0)) := by
  have h := Measure.setIntegral_comp_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))))
    (fun y => Real.cos ((α / r) * y 0))
    (Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) hr.ne'
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have hsmul : r • Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r := by
    rw [smul_ball hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  rw [hsmul] at h
  have harg : ∀ z : EuclideanSpace ℝ (Fin (N + 1)),
      Real.cos ((α / r) * (r • z) 0) = Real.cos (α * z 0) := by
    intro z
    congr 1
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  simp_rw [harg] at h
  exact h

end ProofHelpers

theorem ball_not_hasPompeiuProperty (Ω : Set (EuclideanSpace ℝ (Fin (N + 1))))
    (hball : IsBall Ω) :
    ¬ HasPompeiuProperty Ω := by
  rcases hball with ⟨c, r, hr, rfl⟩
  intro hPomp
  obtain ⟨α, _hαpos, hφ0⟩ := exists_pos_phi_eq_zero N
  let a : ℝ := α / r
  let f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x => Real.cos (a * x 0)
  have hf_cont : Continuous f :=
    Real.continuous_cos.comp
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) 0))
  have hunit : (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) 1,
      Real.cos (α * z 0)) = 0 := by
    rw [integral_cos_unitBall, hφ0, mul_zero]
  have hball0 : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (N + 1))) r,
      Real.cos (a * y 0)) = 0 := by
    have hsc := integral_cos_ball_zero_scale N α r hr
    rw [hunit] at hsc
    have hcoeff : |(r ^ (N + 1))⁻¹| ≠ 0 :=
      abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero (N + 1) hr.ne'))
    exact (mul_eq_zero.mp hsc.symm).resolve_left hcoeff
  have hint0 : ∀ σ : RigidMotion N, (∫ x in Set.image σ (Metric.ball c r), f x) = 0 := by
    intro σ
    have himg : Set.image σ (Metric.ball c r) = Metric.ball (σ c) r :=
      σ.toIsometryEquiv.image_ball c r
    rw [himg, integral_cos_ball, hball0, mul_zero]
  have hf0 : f 0 = 0 := hPomp f hf_cont hint0 0
  have h1 : f 0 = 1 := by
    dsimp [f]
    simp
  linarith

end PompeiuProblem

