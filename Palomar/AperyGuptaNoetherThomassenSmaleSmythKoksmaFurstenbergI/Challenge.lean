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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Card
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Challenge: Apéry, Gupta, Noether (n = 4), Thomassen, Smale, Smyth, Koksma, Furstenberg

Statement-only module reproducing verbatim 8 landmark theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b` (with canonical ASCII namespace `Arxiv2208_14736`
for `Arxiv.«2208.14736»`):
- `Arxiv2208_14736.zariski_cancellation_problem.variants.false_pos_card` (Gupta 2014)
- `NoetherProblem.noether_problem.variants.four` (Noether's problem for 4 indeterminates)
- `RiemannZetaValues.irrational_three` (Apéry 1979)
- `LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen` (Thomassen 1998)
- `MeanValueProblem.mean_value_problem_leq_4` (Smale 1981)
- `MultivariableMahlerMeasure.smyth_three_variable_linear_mahler_measure` (Smyth 1981)
- `Bugeaud61.problem_10_61.variants.almost_every` (Koksma 1935)
- `Bugeaud06.furstenberg_two_three` (Furstenberg 1967)
-/

@[expose] public section

namespace Arxiv2208_14736

open Polynomial

/-- A finitely generated `k`-algebra `A` is cancellative if for all finitely generated `k`-algebras
`B` such that `A[X] ≃ₐ[k] B[X]` we have `A ≃ₐ[k] B`. -/
def IsCancellative (k A : Type*) [Field k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] : Prop := ∀ {B : Type*}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B], Nonempty (A[X] ≃ₐ[k] B[X]) →
    Nonempty (A ≃ₐ[k] B)

/-- Gupta (2014): The positive-characteristic Zariski Cancellation Problem fails in dimension `3`
over `ZMod p` for every prime `p`. -/
theorem zariski_cancellation_problem.variants.false_pos_card
    (p : ℕ) [hp : Fact p.Prime] {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 3) :
    ¬ IsCancellative (ZMod p) (MvPolynomial ι (ZMod p)) := by
  sorry

end Arxiv2208_14736

namespace NoetherProblem

/-- A rational field extension is a field extension `L/K` isomorphic
to a field of rational functions (in some arbitrary number of indeterminates.) -/
class IsRationalExtension (K L ι : Type*)
    [Field K] [Field L] [Algebra K L] where
  pure_transcendental :
    Nonempty (L ≃ₐ[K] ((FractionRing (MvPolynomial ι K))))

/-- A rational extension `L/K` in indeterminates `ι` has the Noether property if the fixed field
`L^H` of every permutation subgroup `H` of the indeterminates is again rational over `K`. -/
def HasNoetherProperty (K L ι : Type) [Field K] [Field L] [Fintype ι]
    [Algebra K L] [IsRationalExtension K L ι] : Prop :=
  ∀ (e : L ≃ₐ[K] FractionRing (MvPolynomial ι K)) (H : Subgroup (L ≃ₐ[K] L)),
    (∀ h ∈ H, ∃ σ : Equiv.Perm ι, h = (AlgEquiv.autCongr e).symm
      (IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv K σ))) →
    ∃ ι' : Type, IsRationalExtension K (IntermediateField.fixedField H) ι'

/-- The Noether problem has a positive solution for groups permuting four indeterminates. -/
theorem noether_problem.variants.four {K L ι : Type}
    [Field K] [Field L] [Fintype ι] [Algebra K L]
    [IsRationalExtension K L ι] (hι : Fintype.card ι = 4) :
    HasNoetherProperty K L ι := by
  sorry

end NoetherProblem

namespace RiemannZetaValues

/-- Apéry (1979): `ζ(3)` is irrational. -/
theorem irrational_three : ∃ x, Irrational x ∧ riemannZeta 3 = x := by
  sorry

end RiemannZetaValues

namespace LovaszPlummerConjecture

open SimpleGraph

variable {V : Type*}

/-- A **Hamiltonian cycle** of `G`: a cycle passing through every vertex. -/
def IsHamiltonianCycle (G : SimpleGraph V) {v : V} (c : G.Walk v v) : Prop :=
  c.IsCycle ∧ ∀ w, w ∈ c.support

/-- Thomassen (1998): every `r`-regular Hamiltonian graph with `r ≥ 300` has a second
Hamiltonian cycle. -/
theorem sheehan_conjecture.variants.thomassen
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 300 ≤ r) (hreg : ∀ v, G.degree v = r)
    (v : V) (c : G.Walk v v) (hc : IsHamiltonianCycle G c) :
    ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
      c'.edges.toFinset ≠ c.edges.toFinset := by
  sorry

end LovaszPlummerConjecture

namespace MeanValueProblem

/-- Smale (1981): every complex polynomial `p` of degree `≥ 2` and every `z : ℂ` admit a critical
point `c` with `‖p(z) - p(c)‖ / ‖z - c‖ ≤ 4 * ‖p'(z)‖`. -/
lemma mean_value_problem_leq_4 (p : Polynomial ℂ) (hp : 2 ≤ p.degree) (z : ℂ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ 4 *‖p.derivative.eval z‖ := by
  sorry

end MeanValueProblem

namespace MvPolynomial

/-- Point `j ↦ exp (2π i θ j)` on the unit `n`-torus. -/
noncomputable def torusPoint {n : ℕ} (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (2 * Real.pi * θ j * Complex.I)

/-- Multivariable logarithmic Mahler measure `m(P) = ∫_{[0,1]^n} log ‖P(e^{2πiθ})‖ dθ`. -/
noncomputable def logMahlerMeasure {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : ℝ :=
  ∫ θ in Set.Icc (0 : Fin n → ℝ) 1, Real.log ‖eval (torusPoint θ) P‖

end MvPolynomial

namespace MultivariableMahlerMeasure

open MvPolynomial

/-- Smyth (1981): `m(1 + X_0 + X_1 + X_2) = (7 / (2 π^2)) * Re(ζ(3))`. -/
theorem smyth_three_variable_linear_mahler_measure :
    logMahlerMeasure
        (1 + MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) =
      7 / (2 * Real.pi ^ 2) * (riemannZeta 3).re := by
  sorry

end MultivariableMahlerMeasure

open scoped Topology in
/-- Equidistribution of a real sequence on `[a, b]`. -/
def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

/-- Equidistribution of a real sequence modulo 1. -/
def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

namespace Bugeaud61

/-- Koksma (1935): for every `α > 1`, `(ξ α^{n+1})_{n ≥ 0}` is equidistributed modulo 1 for
Lebesgue-almost every `ξ : ℝ`. -/
theorem problem_10_61.variants.almost_every (α : ℝ) (hα : 1 < α) :
    ∀ᵐ ξ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1) := by
  sorry

end Bugeaud61

namespace Bugeaud06

/-- Furstenberg (1967): for every irrational `ξ`, `{ξ * 2^m * 3^n mod 1 : m, n ≥ 1}` is dense in
`ℝ / ℤ`. -/
theorem furstenberg_two_three (ξ : ℝ) (hξ : Irrational ξ) :
    Dense {x : AddCircle (1 : ℝ) |
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = ↑(ξ * (2 ^ m * 3 ^ n : ℕ))} := by
  sorry

end Bugeaud06
