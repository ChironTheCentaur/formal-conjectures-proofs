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

/-!
# Challenge: Minimally Tough Graphs, the Cameron–Erdős Conjecture, and Chung–Graham Sequence Irregularities

Statement-only module reproducing verbatim six `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Mathoverflow210811.kriesell_conjecture.variants.katona_soltesz_varga`
- `Mathoverflow210811.generalized_kriesell_conjecture_false`
- `Erdos748.erdos_748.variants.{green_sapozhenko, asymptotic}`
- `Erdos480.erdos_480.variants.{chung_graham, chung_graham_best_possible}`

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

namespace Mathoverflow210811

open SimpleGraph

variable {V : Type*}

noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

theorem kriesell_conjecture.variants.katona_soltesz_varga (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) :
    ∃ v, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1 := by
  sorry

theorem generalized_kriesell_conjecture_false :
    ¬ ∀ t : ℝ, 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMinimallyTough G t → ∃ v, G.degree v = ⌈2 * t⌉₊ := by
  sorry

end Mathoverflow210811

namespace Erdos748

open Filter Real

open scoped Classical in
noncomputable def f (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsSumFree (A : Set ℕ)).card

theorem erdos_748.variants.green_sapozhenko :
    ∃ C : ℝ, ∀ n : ℕ, (f n : ℝ) ≤ C * 2 ^ ((n : ℝ) / 2) := by
  sorry

theorem erdos_748.variants.asymptotic :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m) : ℝ) / 2 ^ m) atTop (nhds c₀) ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m + 1) : ℝ) / 2 ^ ((2 * m + 1 : ℝ) / 2)) atTop
        (nhds c₁) := by
  sorry

end Erdos748

namespace Erdos480

open Filter

theorem erdos_480.variants.chung_graham :
    let c : ℝ := 1 + ∑' (k : ℕ+), (1 : ℝ) / (2*k : ℕ).fib
    ∀ (x : ℕ → ℝ), (∀ n, x n ∈ Set.Icc 0 1) →
    ⨅ (n : ℕ+), atTop.liminf (fun m => (n : ℕ) * |x (m + (n : ℕ)) - x m|) ≤ 1 / c := by
  sorry

theorem erdos_480.variants.chung_graham_best_possible :
    let c : ℝ := 1 + ∑' (k : ℕ+), (1 : ℝ) / (2*k : ℕ).fib
    ∀ ε > (0 : ℝ), ¬ (∀ (x : ℕ → ℝ), (∀ n, x n ∈ Set.Icc 0 1) →
    ⨅ (n : ℕ+), atTop.liminf (fun m => (n : ℕ) * |x (m + (n : ℕ)) - x m|) ≤ 1 / c - ε) := by
  sorry

end Erdos480
