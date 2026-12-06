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
# Challenge: Catalytic Majorization (Open Quantum Problem #4) and Maximal Sum-Free Sets (Erdős #877)

Statement-only module reproducing verbatim six `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `OpenQuantumProblem4.catalytic_majorization_positive`
- `OpenQuantumProblem4.catalytic_majorization`
- `OpenQuantumProblem4.catalytic_majorization.variants.approximate`
- `OpenQuantumProblem4.catalytic_majorization.variants.approximate_majorizing`
- `Erdos877.erdos_877.variants.cameron_erdos`
- `Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown`

All definitions use only standard Mathlib primitives.
-/

@[expose] public section

section AdditiveDefs

open scoped Pointwise

def IsSumFree {M : Type*} [Add M] (S : Set M) : Prop :=
  @Disjoint (Set M)
    (@ChainCompletePartialOrder.toPartialOrder (Set M)
      (@ChainCompletePartialOrder.instOfCompleteLattice (Set M)
        (@CompleteBooleanAlgebra.toCompleteLattice (Set M)
          (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set M)
            Set.instCompleteAtomicBooleanAlgebra))))
    (@HeytingAlgebra.toOrderBot (Set M)
      (@Order.Frame.toHeytingAlgebra (Set M)
        (@CompleteDistribLattice.toFrame (Set M)
          (@CompleteBooleanAlgebra.toCompleteDistribLattice (Set M)
            (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set M)
              Set.instCompleteAtomicBooleanAlgebra)))))
    (S + S) S

end AdditiveDefs

namespace OpenQuantumProblem4

open scoped BigOperators Matrix

def IsProbabilityVector {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def tensorProd {ι κ : Type*} (p : ι → ℝ) (r : κ → ℝ) : ι × κ → ℝ :=
  fun x => p x.1 * r x.2

def Majorized {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) : Prop :=
  ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ q = p

def CatalyticallyMajorized {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) : Prop :=
  ∃ (c : ℕ) (r : Fin c → ℝ), IsProbabilityVector r ∧ Majorized (tensorProd p r) (tensorProd q r)

def IsPermEquivalent {ι : Type*} (p q : ι → ℝ) : Prop :=
  ∃ σ : Equiv.Perm ι, p = q ∘ σ

noncomputable def klimeshFn {d : ℕ} (r : ℝ) (p : Fin d → ℝ) : ℝ :=
  if 1 < r then
    Real.log (∑ i, p i ^ r)
  else if r = 1 then
    ∑ i, p i * Real.log (p i)
  else if 0 < r then
    -Real.log (∑ i, p i ^ r)
  else if r = 0 then
    -(∑ i, Real.log (p i)) / (d : ℝ)
  else
    Real.log (∑ i, p i ^ r)

noncomputable def klimeshFnEReal {d : ℕ} (r : ℝ) (p : Fin d → ℝ) : EReal :=
  if 0 < r then
    (klimeshFn r p : EReal)
  else if ∃ i, p i = 0 then
    ⊤
  else
    (klimeshFn r p : EReal)

theorem catalytic_majorization_positive {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hneq : ¬ IsPermEquivalent p q) :
    CatalyticallyMajorized p q ↔ ∀ r : ℝ, klimeshFn r p < klimeshFn r q := by
  sorry

theorem catalytic_majorization {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hzero : ¬ ((∃ i, p i = 0) ∧ (∃ i, q i = 0)))
    (hneq : ¬ IsPermEquivalent p q) :
    CatalyticallyMajorized p q ↔ ∀ r : ℝ, klimeshFnEReal r p < klimeshFnEReal r q := by
  sorry

theorem catalytic_majorization.variants.approximate {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    (∀ ε : ℝ, 0 < ε → ∃ p' : Fin d → ℝ, IsProbabilityVector p' ∧
      (∑ i, |p' i - p i|) < ε ∧ CatalyticallyMajorized p' q) ↔
      ∀ r : ℝ, klimeshFnEReal r p ≤ klimeshFnEReal r q := by
  sorry

theorem catalytic_majorization.variants.approximate_majorizing {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hzero : ¬ ((∃ i, p i = 0) ∧ (∃ i, q i = 0))) :
    (∀ ε : ℝ, 0 < ε → ∃ q' : Fin d → ℝ, IsProbabilityVector q' ∧
      (∑ i, |q' i - q i|) < ε ∧ CatalyticallyMajorized p q') ↔
      ∀ r : ℝ, klimeshFnEReal r p ≤ klimeshFnEReal r q := by
  sorry

end OpenQuantumProblem4

namespace Erdos877

open Filter Asymptotics Real

def IsMaximalSumFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ IsSumFree (A : Set ℕ) ∧
    ∀ B ⊆ Finset.Icc 1 n, IsSumFree (B : Set ℕ) → A ⊆ B → A = B

open scoped Classical in
noncomputable def fm (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsMaximalSumFree n A).card

theorem erdos_877.variants.cameron_erdos :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) / 4) < fm n := by
  sorry

theorem erdos_877.variants.balogh_liu_sharifzadeh_treglown :
    Tendsto (fun n : ℕ ↦ logb 2 (fm n) / n) atTop (nhds (1 / 4)) := by
  sorry

end Erdos877
