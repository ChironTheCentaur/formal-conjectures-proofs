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

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.PSeries

/-!
# Challenge: Weak Riemann–von Mangoldt Zero Count and Density Hypothesis under RH

Statement-only module reproducing verbatim `Complex.zeroCountOn` and
`DensityHypothesis.zetaZeroCount` from `google-deepmind/formal-conjectures` @ `5df6107b116f`
(`FormalConjecturesForMathlib/NumberTheory/RiemannZetaZeros.lean` and
`FormalConjectures/Wikipedia/DensityHypothesis.lean`), together with:
- the unconditional bound `DensityHypothesisRH.zetaZeroCount_half_le_rpow`
  (`N(1/2, T) ≤ C T^{1+ε}`),
- the RH-conditional theorem `DensityHypothesis.density_hypothesis_zeta_zeros_of_riemannHypothesis`
  (proving the verbatim conclusion of `DensityHypothesis.density_hypothesis_zeta_zeros` under
  Mathlib's `RiemannHypothesis`).
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace Complex

/-- The multiplicity-weighted count of zeros of `f : ℂ → ℂ` in `S : Set ℂ`, summing
`analyticOrderNatAt f s` over `s ∈ S`. Points where `f s ≠ 0` or `f` is not analytic contribute
`0`. -/
noncomputable def zeroCountOn (f : ℂ → ℂ) (S : Set ℂ) : ℕ :=
  ∑ᶠ s ∈ S, analyticOrderNatAt f s

end Complex

namespace DensityHypothesis

/-- Multiplicity-weighted count $N(\sigma, T)$ of zeros of $\zeta(s)$ inside
$\{s \in \mathbb{C} \mid \sigma \le \operatorname{Re}(s) \le 1 \text{ and } 0 <
\operatorname{Im}(s) \le T\}$ (half the symmetric count $|\operatorname{Im}(s)| \le T$). -/
noncomputable abbrev zetaZeroCount (σ T : ℝ) : ℕ :=
  Complex.zeroCountOn riemannZeta
    {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}

end DensityHypothesis

namespace DensityHypothesisRH

open DensityHypothesis

/-- **Unconditional weak Riemann–von Mangoldt upper bound:** for every `ε > 0`, there is `C > 0`
such that `N(1/2, T) ≤ C T^{1+ε}` for all `T ≥ 2`. -/
theorem zetaZeroCount_half_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaZeroCount (1 / 2) T : ℝ) ≤ C * T ^ (1 + ε) := by
  sorry

end DensityHypothesisRH

namespace DensityHypothesis

/-- **RH ⇒ the density hypothesis**, with the conclusion of `density_hypothesis_zeta_zeros`
verbatim: under `RiemannHypothesis`, for every `ε > 0` there is `C > 0` with
`N(σ, T) ≤ C T^{2(1-σ)+ε}` for all `1/2 ≤ σ ≤ 1` and `T ≥ 2`. -/
theorem density_hypothesis_zeta_zeros_of_riemannHypothesis (hRH : RiemannHypothesis) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) := by
  sorry

end DensityHypothesis
