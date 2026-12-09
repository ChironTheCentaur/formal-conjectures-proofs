/-
Copyright 2025-2026 The Formal Conjectures Authors.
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

open MeasureTheory Filter Set

namespace LonelyRunnerConjecture

noncomputable def deltaTuple {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  sSup { δ : ℝ | ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n, δ ≤ dist (v i • t : AddCircle (1 : ℝ)) 0 }

noncomputable def deltaGap (n : ℕ) : ℝ :=
  sInf { d : ℝ | ∃ v : Fin n ↪ ℤ, (∀ i : Fin n, v i ≠ 0) ∧ d = deltaTuple v }

namespace Tao2017

abbrev T := AddCircle (1 : ℝ)

instance instFactLtRealOfNat_formalConjecturesProofs : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

def bohr (a : ℤ) (δ : ℝ) : Set T := { t | dist (a • t : T) 0 ≤ δ }

noncomputable def m2 {n : ℕ} (v : Fin n → ℤ) (δ : ℝ) (i j : Fin n) : ℝ :=
  (volume : Measure T).real (bohr (v i) δ ∩ bohr (v j) δ)

noncomputable def m3 {n : ℕ} (v : Fin n → ℤ) (δ : ℝ) (i j k : Fin n) : ℝ :=
  (volume : Measure T).real (bohr (v i) δ ∩ bohr (v j) δ ∩ bohr (v k) δ)

noncomputable def taoBound (c : ℝ) (n : ℕ) : ℝ :=
  (1 : ℝ) / (2 * (n : ℝ)) + c * Real.log (n : ℝ) /
    ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2)

/-- Named unproved hypothesis `TaoCore c` encoding the arithmetic core of Tao (2017) §3. -/
def TaoCore (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ v : Fin n → ℤ, Function.Injective v → (∀ i, v i ≠ 0) →
    ∀ δ : ℝ, 1 / (2 * (n : ℝ)) ≤ δ → δ < taoBound c n → (∀ t : T, ∃ i, t ∈ bohr (v i) δ) →
      ∀ i j, 5000 * (2 * n * δ - 1) * ∑ k, m3 v δ i j k < m2 v δ i j

end Tao2017

open Tao2017 in
/-- Conditional reduction of Tao (2017)'s lonely-runner bound from named hypothesis `TaoCore c₀`. -/
theorem lonely_runner_conjecture.variants.tao_2017_of_taoCore {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcore : TaoCore c₀) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        deltaGap n ≥
          ((1 : ℝ) / (2 * (n : ℝ))
            + c * Real.log (n : ℝ) /
                ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2))) := by
  sorry

end LonelyRunnerConjecture
