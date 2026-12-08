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

public import Mathlib

/-!
# Challenge: Breuillard–Varjú Irreducibility of Random `{0, 1}` Polynomials under ERH (Green #93)

Statement-only module reproducing verbatim `Green93.green_93.variants.breuillard_varju` from
`google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/93.lean` and
`FormalConjectures/Millennium/RiemannHypothesis.lean`) at commit
`18f6ef9d92b92f79bfa97afddfd781152d51db89`.
-/

@[expose] public section

namespace ERH

def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

end ERH

open Polynomial Filter
open scoped Topology

namespace Green93

noncomputable def monicPoly {n : ℕ} (a : Fin n → ℕ) : ℤ[X] :=
  X ^ n + ∑ j : Fin n, C (a j : ℤ) * X ^ (j : ℕ)

open scoped Classical in
noncomputable def irreducibleProb (M n : ℕ) : ℝ :=
  ((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
        Irreducible (monicPoly fun j ↦ (a j : ℕ))).card : ℝ) /
    (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card

def ZeroOneRootFieldsRH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : ℤ[X]) (a : K),
    f ≠ 0 → (∀ i, f.coeff i = 0 ∨ f.coeff i = 1) → aeval a f = 0 →
      IntermediateField.adjoin ℚ {a} = ⊤ → ERH.ExtendedRiemannHypothesis K

theorem green_93.variants.breuillard_varju :
    ZeroOneRootFieldsRH → Tendsto (fun n : ℕ ↦ irreducibleProb 1 n) atTop (𝓝 1) := by
  sorry

end Green93
