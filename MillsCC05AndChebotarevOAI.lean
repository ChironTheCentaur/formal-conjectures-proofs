/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream ERH/RH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import Palomar.MillsCC05AndChebotarevERH.Solution
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Unconditional Caldwell–Cheng Mills Bound & Effective Completely-Split Chebotarev via `openai/math`

Discharges `RiemannHypothesis` in `Mills.lower_bound_of_RH` and `ERH.ExtendedRiemannHypothesis` in
all four theorems of `ChebotarevSplitERH` using `openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`.
-/

namespace Mills

/-- **Caldwell–Cheng (2005) Mills' constant interval bound** `A ∈ (1.3063778838, 1.3063778839)`,
discharged via `openai/math` RH. -/
theorem lower_bound_via_oai_rh {A : ℝ} (hA : IsMinMills A) :
    A ∈ Set.Ioo (1.3063778838 : ℝ) 1.3063778839 :=
  lower_bound_of_RH OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hA

end Mills

namespace ChebotarevSplitERH

open NumberField

/-- Bridge from `openai/math` ERH to `ERH.ExtendedRiemannHypothesis`. -/
theorem oai_erh (K : Type*) [Field K] [NumberField K] :
    ERH.ExtendedRiemannHypothesis K := fun Z hZ s h0 h1 hs =>
  OAI.NumberTheory.ERH.extended_riemann_hypothesis K Z ⟨hZ.1, hZ.2⟩ s h0 h1 hs

theorem abs_splitTheta_sub_le_via_oai_erh {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {x : ℕ} (hx : 2 ≤ x) :
    |splitTheta K x - (x : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
      20000000 * Real.sqrt (x : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
          (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) :=
  abs_splitTheta_sub_le (oai_erh K) hx

theorem abs_splitPrimeCounting_sub_integral_le_via_oai_erh
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {x : ℕ} (hx : 2 ≤ x) :
    |(splitPrimeCounting K x : ℝ) -
        ∫ t in (2 : ℝ)..(x : ℝ), 1 / ((Module.finrank ℚ K : ℝ) * Real.log t)| ≤
      50000000 * Real.sqrt (x : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
          (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) :=
  abs_splitPrimeCounting_sub_integral_le (oai_erh K) hx

theorem abs_splitPrimeCounting_sub_primeCounting_div_le_via_oai_erh
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {x : ℕ} (hx : 2 ≤ x) :
    |(splitPrimeCounting K x : ℝ) - (Nat.primeCounting x : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
      100000000 * Real.sqrt (x : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
          (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) :=
  abs_splitPrimeCounting_sub_primeCounting_div_le (oai_erh K) (oai_erh ℚ) hx

theorem exists_splitsCompletely_le_via_oai_erh
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ p : ℕ, p.Prime ∧ splitsCompletely K p ∧
      (p : ℝ) ≤ 2 ^ 100 * ((Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)|) ^ 2 *
        (Real.log (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2)) ^ 8 :=
  exists_splitsCompletely_le (oai_erh K)

end ChebotarevSplitERH
