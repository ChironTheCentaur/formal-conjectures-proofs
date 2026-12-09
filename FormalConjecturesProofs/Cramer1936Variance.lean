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

public import FormalConjecturesProofs.Cramer1936GapsLayerA
public import FormalConjecturesProofs.Cramer1936Variance.Assembly

/-!
# Cramér (1936) prime gaps, Layer B: the short-interval variance under RH

`cramerShortIntervalVariance_of_RH` proves the Layer A seam `CramerShortIntervalVariance` from
Mathlib's `RiemannHypothesis`: there is `C` with
$$\int_X^{2X} \bigl(\psi(x + hx) - \psi(x) - hx\bigr)^2\,dx \le C\,h\,X^2 (\log X)^2
  \qquad (X \ge 4,\ 1/X \le h \le 1/2).$$
With Layer A this gives the two upstream statements `cramer_conditional_rh`
(`g_n = O(√p_n log p_n)`) and `erdos_233_upper_bound` (`∑_{n<N} g_n² = O(N (log N)⁴)`).

## Method (Selberg [Se43], with a smoothed Perron formula)

A pointwise bound on `ψ(x) - x` is not enough: at `h = 1/X` it gives `X² (log X)⁸`. The proof
works with the zeros directly.

1. *Smoothing* (`Cramer1936Variance.Perron`). The relative second difference `Sd δ` of the
   Cesàro sum `ψ₂` lies between `ψ(z)` and `ψ(z + 2δz)`; with `δ = 1/X` it differs from `ψ` by
   `O(log X)`. Its Perron integral `(1/2π) ∫ G(2 + iy) x^s w(s) dy`, `G = -ζ'/ζ`, converges
   absolutely: `w(s) = ((1 + h)^s - 1) κ_δ(s) ≪ min(h, 1/|s|, 1/(δ²|s|³))`
   (`Cramer1936Variance.Kernel`).
2. *Zeros near a height* (`Cramer1936Variance.LocalZeros`). For the entire function
   `zetaR = (s - 1) ζ(s)`, Jensen's formula bounds the zeros in a disk of radius `19/10` about
   `2 + iT` by `200 log (|T| + 5)`, and Landau's lemma (canonical decomposition, maximum
   principle, Borel–Carathéodory) gives `zetaR'/zetaR = ∑ m_ρ/(s - ρ) + O(log T)`.
3. *Truncated explicit formula* (`Cramer1936Variance.Explicit`). Under RH all zeros in
   `0 < Re s` lie on `Re s = 1/2`. The residue theorem on unit tiles `[1/4, 2] × [t_k, t_{k+1}]`,
   with heights chosen away from the zeros, moves the line `Re s = 2` to `Re s = 1/4`:
   `ψ(x + hx) - ψ(x) - hx = -∑_ρ m_ρ w(ρ) x^ρ + E(x) + O(log X)` for `x ∈ [X, 2X]`
   (`Cramer1936Variance.Assembly`).
4. *Mean square* (`Cramer1936Variance.Selberg`). With `x = e^u` and the triangle kernel,
   `∫ |∑ b_ρ x^ρ|² ≪ X² ∑_{ρ,ρ'} |b_ρ| |b_ρ'| / (4 + (γ - γ')²)`; the zero counts per unit
   window bound this by `h X² (log X)²`. The same lemma for integrals bounds `∫ |E|²` by
   `h X^{3/2} (log X)²`.

*References:*
- [Se43] A. Selberg (1943), Arch. Math. Naturvid. **47**, no. 6, 87–105.
- [SV77] B. Saffari and R. C. Vaughan (1977), Ann. Inst. Fourier (Grenoble) **27**, no. 2, 1–30.
- [Ti86] E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., §3.9 (Landau's
  lemma).
-/

@[expose] public section

set_option autoImplicit false

open Filter Real Asymptotics MeasureTheory Set

namespace Cramer1936

/-- **Layer B: Selberg's short-interval variance bound under RH.** For some `C`, all `X ≥ 4`
and `1/X ≤ h ≤ 1/2`, `∫_X^{2X} (ψ(x + hx) - ψ(x) - hx)² dx ≤ C h X² (log X)²`. -/
theorem cramerShortIntervalVariance_of_RH (hRH : RiemannHypothesis) :
    CramerShortIntervalVariance := by
  obtain ⟨TD⟩ := LayerB.nonempty_tileData
  refine ⟨4 * (1764 + LayerB.Cerr ^ 2 + LayerB.CZ + LayerB.CE), fun X hX h hh1 hh2 => ?_⟩
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh1
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hhX : X ≤ h * X ^ 2 := by
    have : 1 ≤ h * X := by rwa [div_le_iff₀ hX0] at hh1
    nlinarith
  have hCerr : 0 ≤ LayerB.Cerr := by unfold LayerB.Cerr; have := LayerB.BL_nonneg; positivity
  have hCZ : 0 ≤ LayerB.CZ := by unfold LayerB.CZ; positivity
  have hCE : 0 ≤ LayerB.CE := by unfold LayerB.CE; positivity
  set Z : ℝ → ℝ := fun x => ‖LayerB.Zx TD X h x‖ ^ 2 with hZ_def
  set E : ℝ → ℝ := fun x => ‖LayerB.Ex TD X h x‖ ^ 2 with hE_def
  have hZc : Continuous Z := ((LayerB.continuous_Zx TD hRH X h).norm.pow 2)
  have hEc : Continuous E := ((LayerB.continuous_Ex TD hRH hh0.le).norm.pow 2)
  set A : ℝ := 4 * (42 * Real.log X) ^ 2 + 4 * LayerB.Cerr ^ 2 with hA_def
  have hpt : ∀ x ∈ Icc X (2 * X), varIntegrand h x ≤ A + 4 * Z x + 4 * E x := by
    intro x hx
    have hd := LayerB.decomp_pointwise TD hRH hX hh1 hh2 hx.1 hx.2
    have hz0 : 0 ≤ ‖LayerB.Zx TD X h x‖ := norm_nonneg _
    have he0 : 0 ≤ ‖LayerB.Ex TD X h x‖ := norm_nonneg _
    have hl0 : 0 ≤ 42 * Real.log X := by linarith
    set S : ℝ := 42 * Real.log X + ‖LayerB.Zx TD X h x‖ + ‖LayerB.Ex TD X h x‖ + LayerB.Cerr
    have hS0 : 0 ≤ S := by positivity
    have hsq : varIntegrand h x ≤ S ^ 2 := by
      unfold varIntegrand
      have := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
      exact this
    have h4 : S ^ 2 ≤ 4 * (42 * Real.log X) ^ 2 + 4 * ‖LayerB.Zx TD X h x‖ ^ 2 +
        4 * ‖LayerB.Ex TD X h x‖ ^ 2 + 4 * LayerB.Cerr ^ 2 := by
      simp only [S]
      nlinarith [sq_nonneg (42 * Real.log X - ‖LayerB.Zx TD X h x‖),
        sq_nonneg (42 * Real.log X - ‖LayerB.Ex TD X h x‖),
        sq_nonneg (42 * Real.log X - LayerB.Cerr),
        sq_nonneg (‖LayerB.Zx TD X h x‖ - ‖LayerB.Ex TD X h x‖),
        sq_nonneg (‖LayerB.Zx TD X h x‖ - LayerB.Cerr),
        sq_nonneg (‖LayerB.Ex TD X h x‖ - LayerB.Cerr)]
    simp only [hA_def, hZ_def, hE_def]
    linarith
  have hAZ : Continuous fun x => A + 4 * Z x := continuous_const.add (hZc.const_mul 4)
  have hRc : Continuous fun x => A + 4 * Z x + 4 * E x := hAZ.add (hEc.const_mul 4)
  have hint : ∫ x in X..(2 * X), varIntegrand h x ≤ ∫ x in X..(2 * X), (A + 4 * Z x + 4 * E x) :=
    intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_varIntegrand hh0.le hX0.le (by linarith))
      (hRc.intervalIntegrable _ _) hpt
  have hsplit : ∫ x in X..(2 * X), (A + 4 * Z x + 4 * E x) =
      X * A + 4 * (∫ x in X..(2 * X), Z x) + 4 * ∫ x in X..(2 * X), E x := by
    rw [intervalIntegral.integral_add (f := fun x => A + 4 * Z x) (g := fun x => 4 * E x)
      (hAZ.intervalIntegrable _ _) ((hEc.const_mul 4).intervalIntegrable _ _),
      intervalIntegral.integral_add (f := fun _ => A) (g := fun x => 4 * Z x)
      intervalIntegrable_const ((hZc.const_mul 4).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  have hZb := LayerB.integral_Z_le TD hRH hX hh1 hh2
  have hEb := LayerB.integral_E_le TD hRH hX hh1 hh2
  have hlog2 : 1 ≤ Real.log X ^ 2 := by nlinarith
  have hXA : X * A ≤ (4 * 1764 + 4 * LayerB.Cerr ^ 2) * h * X ^ 2 * Real.log X ^ 2 := by
    simp only [hA_def]
    have hX2 : 0 ≤ h * X ^ 2 := by positivity
    have e1 : X * (4 * (42 * Real.log X) ^ 2) ≤ 4 * 1764 * (h * X ^ 2) * Real.log X ^ 2 := by
      have : X * (4 * (42 * Real.log X) ^ 2) = 4 * 1764 * X * Real.log X ^ 2 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hhX (by positivity : (0 : ℝ) ≤ Real.log X ^ 2)
      nlinarith
    have e2 : X * (4 * LayerB.Cerr ^ 2) ≤ 4 * LayerB.Cerr ^ 2 * (h * X ^ 2) * Real.log X ^ 2 := by
      have h1 : X * (4 * LayerB.Cerr ^ 2) ≤ h * X ^ 2 * (4 * LayerB.Cerr ^ 2) :=
        mul_le_mul_of_nonneg_right hhX (by positivity)
      have h2 : h * X ^ 2 * (4 * LayerB.Cerr ^ 2) ≤
          h * X ^ 2 * (4 * LayerB.Cerr ^ 2) * Real.log X ^ 2 :=
        le_mul_of_one_le_right (by positivity) hlog2
      nlinarith
    nlinarith
  calc ∫ x in X..(2 * X), (Chebyshev.psi (x + h * x) - Chebyshev.psi x - h * x) ^ 2
      = ∫ x in X..(2 * X), varIntegrand h x := rfl
    _ ≤ X * A + 4 * (∫ x in X..(2 * X), Z x) + 4 * ∫ x in X..(2 * X), E x := hsplit ▸ hint
    _ ≤ (4 * 1764 + 4 * LayerB.Cerr ^ 2) * h * X ^ 2 * Real.log X ^ 2 +
          4 * (LayerB.CZ * h * X ^ 2 * Real.log X ^ 2) +
          4 * (LayerB.CE * h * X ^ 2 * Real.log X ^ 2) := by
        gcongr
    _ = 4 * (1764 + LayerB.Cerr ^ 2 + LayerB.CZ + LayerB.CE) * h * X ^ 2 *
          Real.log X ^ 2 := by ring

/-- Upstream `CramerConjecture.cramer_conjecture.variants.conditional_rh`, verbatim: under RH,
`p_{n+1} - p_n = O(√p_n log p_n)`. -/
theorem cramer_conditional_rh (hRH : RiemannHypothesis) :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt (Nat.nth Nat.Prime n) * Real.log (Nat.nth Nat.Prime n)) :=
  cramer_conditional_rh_of_variance cramerShortIntervalVariance_of_RH hRH

/-- Upstream `Erdos233.erdos_233.variants.upper_bound`, verbatim: under RH,
`∑_{n<N} (p_{n+1} - p_n)² = O(N (log N)⁴)`. -/
theorem erdos_233_upper_bound (h : RiemannHypothesis) :
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[Filter.atTop]
      fun N => N * (Real.log N) ^ 4 :=
  erdos_233_upper_bound_of_variance cramerShortIntervalVariance_of_RH h

end Cramer1936
