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

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Challenge: Group Schemes (SGA 3), Wedderburn–Albert Cyclicity, and Herstein–Jacobson

Statement-only module reproducing verbatim 5 theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b`:
- `FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.field` (SGA 3, Exp. VIIA, Prop. 8.5)
- `FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.reduced_base`
  (SGA 3, Exp. VIIA, Cor. 8.5.2)
- `AlbertCyclicityProblem.degree_two_isCyclicDivisionAlgebra` (Albert 1939)
- `AlbertCyclicityProblem.wedderburn_albert_degree_three_cyclic` (Wedderburn 1921; Albert 1939)
- `Jacobson.jacobson_conjecture_of_right_noetherian` (Herstein 1965)
-/

@[expose] public section

universe u v

/-- A semiring is right Noetherian if it is Noetherian as a right module over itself. -/
abbrev IsRightNoetherianRing (R : Type u) [Semiring R] : Prop :=
  IsNoetherian Rᵐᵒᵖ R

namespace FiniteLocallyFreeGroupSchemeExponent

open WithConv

/-- The group scheme `Spec A` of a commutative Hopf algebra `A` over `R` is killed by `m` when
the `m`-th convolution power of `AlgHom.id R A` is the convolution unit. -/
def IsKilledBy (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A]
    (m : ℕ) : Prop :=
  toConv (AlgHom.id R A) ^ m = 1

/-- SGA 3, Exp. VIIA, Prop. 8.5: every finite group scheme of rank `n` over a field is killed
by `n`. -/
theorem killed_by_rank.variants.field (n : ℕ+) (k : Type*) [Field k] (A : Type*) [CommRing A]
    [HopfAlgebra k A] [Module.Finite k A] (hn : Module.finrank k A = (n : ℕ)) :
    IsKilledBy k A n := by
  sorry

/-- SGA 3, Exp. VIIA, Cor. 8.5.2: every finite locally free group scheme of rank `n` over a reduced
commutative ring is killed by `n`. -/
theorem killed_by_rank.variants.reduced_base (n : ℕ+) (R : Type*) [CommRing R] [IsReduced R]
    (A : Type*) [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Projective R A]
    (hn : Module.rankAtStalk (R := R) A = fun _ ↦ (n : ℕ)) :
    IsKilledBy R A n := by
  sorry

end FiniteLocallyFreeGroupSchemeExponent

namespace AlbertCyclicityProblem

/-- A finite-dimensional division $K$-algebra $D$ is *cyclic* if it admits a $K$-algebra
embedding from a finite cyclic Galois extension $L / K$ with $[L : K]^2 = [D : K]$. -/
def IsCyclicDivisionAlgebra (K : Type u) [Field K] (D : Type u) [DivisionRing D]
    [Algebra K D] : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
    Nonempty (L →ₐ[K] D) ∧
    IsGalois K L ∧
    IsCyclic (L ≃ₐ[K] L) ∧
    Module.finrank K L ^ 2 = Module.finrank K D

/-- Every central division $K$-algebra of degree $2$ ($\dim_K D = 4$) is cyclic (Albert 1939). -/
theorem degree_two_isCyclicDivisionAlgebra
    (K D : Type) [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hdim : Module.finrank K D = 4) :
    IsCyclicDivisionAlgebra K D := by
  sorry

/-- Wedderburn–Albert theorem: every central division $K$-algebra of degree $3$ ($\dim_K D = 9$)
is cyclic in all characteristics (Wedderburn 1921; Albert 1939, Ch. XI). -/
theorem wedderburn_albert_degree_three_cyclic
    (K D : Type) [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hdim : Module.finrank K D = 9) :
    IsCyclicDivisionAlgebra K D := by
  sorry

end AlbertCyclicityProblem

namespace Jacobson

open Ring

/-- The Jacobson conjecture for a ring $R$: $\bigsqcap_{n : \mathbb{N}} J(R)^n = 0$. -/
def JacobsonConjectureFor (R : Type u) [Ring R] : Prop :=
  ⨅ n : ℕ, jacobson R ^ n = 0

/-- Herstein (1965): the Jacobson conjecture fails for right-Noetherian rings. -/
theorem jacobson_conjecture_of_right_noetherian :
    ¬ ∀ (R : Type) [Ring R] [IsRightNoetherianRing R], JacobsonConjectureFor R := by
  sorry

end Jacobson
