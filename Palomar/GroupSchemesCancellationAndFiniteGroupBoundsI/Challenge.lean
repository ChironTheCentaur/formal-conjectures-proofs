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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Challenge: Group Schemes, Zariski Cancellation (Dim 1), and Kourovka Finite Group Theorems

Statement-only module reproducing verbatim 4 theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b`:
- `FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.commutative` (Deligne / TO70)
- `Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one` (Abhyankar–Eakin–Heinzer)
- `Kourovka.«19.25».kourovka_19_25` (`PSU(3,3)` vs `C_6 × S_4 × (C_7 ⋊ C_6)`, vDJMM26)
- `Kourovka.«20.49».kourovka_20_49.variants.solvable` (2-gen same-exponent subgroup)
-/

@[expose] public section

namespace FiniteLocallyFreeGroupSchemeExponent

open WithConv

universe u v

/-- The group scheme `Spec A` of a commutative Hopf algebra `A` over `R` is killed by `m` when
the `m`-th convolution power of `AlgHom.id R A` is the convolution unit. -/
def IsKilledBy (R : Type u) [CommRing R] (A : Type v) [CommRing A] [HopfAlgebra R A]
    (m : ℕ) : Prop :=
  toConv (AlgHom.id R A) ^ m = 1

/-- Deligne's theorem: a finite locally free commutative group scheme of rank `n` over any
commutative ring is killed by `n`. -/
theorem killed_by_rank.variants.commutative (n : ℕ+) (R : Type*) [CommRing R] (A : Type*)
    [CommRing A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A] [Module.Finite R A]
    [Module.Projective R A]
    (hn : Module.rankAtStalk (R := R) A = fun _ ↦ (n : ℕ)) :
    IsKilledBy R A n := by
  sorry

end FiniteLocallyFreeGroupSchemeExponent

namespace Arxiv.«2208.14736»

open Polynomial

/-- A finitely generated `k`-algebra `A` is cancellative if for all finitely generated
`k`-algebras `B` such that `B[X] ≅ₖ A[X]` we have `B ≅ₖ A`. -/
def IsCancellative (k A : Type*) [Field k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] : Prop := ∀ {B : Type*}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B], Nonempty (A[X] ≃ₐ[k] B[X]) →
    Nonempty (A ≃ₐ[k] B)

/-- The single-variable polynomial ring `k[X]` is cancellative in any characteristic. -/
theorem zariski_cancellation_problem.variants.dim_one
    {k : Type*} [Field k] : IsCancellative k k[X] := by
  sorry

end Arxiv.«2208.14736»

namespace Kourovka.«19.25»

open scoped Nat

/-- Kourovka Problem 19.25 (refuted): there exist finite groups `G, H` of equal order and equal
sum of Euler totients of element orders with `G` simple (`PSU(3,3)`) and `H` non-simple. -/
theorem kourovka_19_25 :
    ¬ ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
       Fintype.card G = Fintype.card H →
       ∑ g : G, φ (orderOf g) = ∑ h : H, φ (orderOf h) →
       IsSimpleGroup G → IsSimpleGroup H := by
  sorry

end Kourovka.«19.25»

namespace Kourovka.«20.49»

/-- Kourovka Problem 20.49 (solvable case): any finite solvable group contains a 2-generated
subgroup with the same exponent. -/
theorem kourovka_20_49.variants.solvable :
    ∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G := by
  sorry

end Kourovka.«20.49»
