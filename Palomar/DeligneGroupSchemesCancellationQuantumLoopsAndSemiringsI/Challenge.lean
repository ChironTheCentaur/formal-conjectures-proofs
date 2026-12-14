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
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Challenge: Deligne Group Schemes, Cancellation, Kourovka, Quantum Orbits, Loops, and Semirings

Statement-only module reproducing 11 theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b` (with canonical ASCII namespaces
`Arxiv2208_14736`, `Kourovka19_25`, `Kourovka20_49` for guillemet-free Palomar compatibility):
- `FiniteLocallyFreeGroupSchemeExponent.killed_by_rank.variants.commutative` (Deligne / TO70)
- `Arxiv2208_14736.zariski_cancellation_problem.variants.dim_one` (Abhyankar–Eakin–Heinzer 1972)
- `Kourovka19_25.kourovka_19_25` (vDJMM26 refutation via `PSU(3,3)`)
- `Kourovka20_49.kourovka_20_49.variants.solvable` (Detomi–Lucchini–Roney-Dougal)
- `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.order_two` (Marcoux–Zhang 5.3)
- `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.strict_decrease` (MZ 5.1)
- `OpenQuantumProblem14.tough_error_models.variants.lower_bound_of_one_mem` (KLV 2000 Thm 4)
- `AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga` (Giuga 1950)
- `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp` (Sumner 1971)
- `Mathoverflow486451.exists_semiring_unique_left_maximal_not_unique_right_maximal` (MO 486451)
- `NiemenmaaConjecture.csorgo_abelian_inner_mapping_class_three` (Csörgő 2007)
-/

@[expose] public section

universe u v

namespace FiniteLocallyFreeGroupSchemeExponent

open WithConv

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

namespace Arxiv2208_14736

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

end Arxiv2208_14736

namespace Kourovka19_25

open scoped Nat

/-- Kourovka Problem 19.25 (refuted): there exist finite groups `G, H` of equal order and equal
sum of Euler totients of element orders with `G` simple (`PSU(3,3)`) and `H` non-simple. -/
theorem kourovka_19_25 :
    ¬ ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
       Fintype.card G = Fintype.card H →
       ∑ g : G, φ (orderOf g) = ∑ h : H, φ (orderOf h) →
       IsSimpleGroup G → IsSimpleGroup H := by
  sorry

end Kourovka19_25

namespace Kourovka20_49

/-- Kourovka Problem 20.49 (solvable case): any finite solvable group contains a 2-generated
subgroup with the same exponent. -/
theorem kourovka_20_49.variants.solvable :
    ∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G := by
  sorry

end Kourovka20_49

namespace UnitaryOrbitAmplification

open scoped Matrix Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator-norm distance from $A$ to the unitary similarity orbit of $B$. -/
noncomputable def orbitDist (A B : Mat ι) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Mat ι) * B * (U : Mat ι)‖

/-- Repeating a matrix in $k$ diagonal blocks as a unital star-algebra homomorphism. -/
def amplify (k : ℕ) : Mat ι →⋆ₐ[ℂ] Mat (ι × Fin k) where
  toRingHom := (Matrix.blockDiagonalRingHom ι (Fin k) ℂ).comp (Pi.constRingHom (Fin k) (Mat ι))
  commutes' z :=
    (congrArg Matrix.blockDiagonal
        (funext fun _ : Fin k ↦ Algebra.algebraMap_eq_smul_one z)).trans
      ((Matrix.blockDiagonal_smul z (1 : Fin k → Mat ι)).trans
        ((congrArg (z • ·) Matrix.blockDiagonal_one).trans
          (Algebra.algebraMap_eq_smul_one z).symm))
  map_star' A := (Matrix.blockDiagonal_conjTranspose (fun _ : Fin k ↦ A)).symm

/-- Marcoux and Zhang, Theorem 5.3: finite repetition preserves the orbit distance of two normal
matrices of order two. -/
theorem unitary_orbit_amplification.variants.order_two (k : ℕ) (hk : 0 < k)
    (A B : Mat (Fin 2)) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  sorry

/-- Marcoux and Zhang, Theorem 5.1: some pairs of complex matrices have strictly closer unitary
orbits after a finite repetition. -/
theorem unitary_orbit_amplification.variants.strict_decrease :
    ∃ n > 0, ∃ k > 0, ∃ A B : Mat (Fin n),
      orbitDist (amplify k A) (amplify k B) < orbitDist A B := by
  sorry

end UnitaryOrbitAmplification

namespace OpenQuantumProblem14

/-- The $n$-dimensional Hilbert space $\mathbb{C}^n$. -/
abbrev Hilb (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Operators on $\mathbb{C}^n$. -/
abbrev Op (n : ℕ) := Hilb n →L[ℂ] Hilb n

/-- The code `C` corrects the error model `E` (Knill–Laflamme condition). -/
noncomputable def CorrectsErrors {n : ℕ} (C : Submodule ℂ (Hilb n))
    (E : Submodule ℂ (Op n)) : Prop :=
  ∀ A ∈ E, ∀ B ∈ E, ∃ s : ℂ,
    C.starProjection * (star A * B) * C.starProjection = s • C.starProjection

/-- Knill–Laflamme–Viola (2000, Theorem 4): an $e$-dimensional error model containing the identity
is corrected by a quantum code of dimension at least $n / (e^2(e^2 + 1))$. -/
theorem tough_error_models.variants.lower_bound_of_one_mem (e n : ℕ) (E : Submodule ℂ (Op n))
    (hE : Module.finrank ℂ E = e) (h1 : (1 : Op n) ∈ E) :
    ∃ C : Submodule ℂ (Hilb n), CorrectsErrors C E ∧
      (n : ℝ) / (e ^ 2 * (e ^ 2 + 1)) ≤ Module.finrank ℂ C := by
  sorry

end OpenQuantumProblem14

abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace AgohGiuga

/-- A strong Giuga number is a composite `n` with `n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1)`. -/
def IsStrongGiuga (n : ℕ) : Prop :=
    n.Composite ∧ n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1)

/-- Giuga (1950): every strong Giuga number has at least 9 distinct prime factors. -/
theorem agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga
    (a : ℕ) (ha : IsStrongGiuga a) : 9 ≤ a.primeFactors.card := by
  sorry

end AgohGiuga

namespace Digraph

variable {V W : Type*}

/-- A tournament is a digraph in which every pair of distinct vertices has a unique arc. -/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/-- An orientation of an undirected simple graph `H`. -/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The type of digraph homomorphisms `D →g D'`. -/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

end Digraph

namespace SumnerUniversalTournamentConjecture

/-- An **oriented tree**: a digraph that is an orientation of a tree. -/
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

/-- The digraph `D` **embeds** in `D'`: there is an injective digraph homomorphism `D →g D'`. -/
def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f

/-- Sharpness of Sumner's universal tournament conjecture: `2n - 3` vertices do not suffice. -/
theorem sumner_conjecture.variants.sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Digraph W) (_ : DecidableRel D.Adj),
      Fintype.card W = n ∧ IsOrientedTree D ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * n - 3 ∧ G.IsTournament ∧ ¬ Embeds D G := by
  sorry

end SumnerUniversalTournamentConjecture

namespace Mathoverflow486451

/-- There exists a semiring with a unique left maximal ideal and at least two right maximal
ideals. -/
theorem exists_semiring_unique_left_maximal_not_unique_right_maximal :
    ∃ (R : Type) (_ : Semiring R), (∃! I : Ideal R, I.IsMaximal) ∧
      ∃ I J : Ideal Rᵐᵒᵖ, I.IsMaximal ∧ J.IsMaximal ∧ I ≠ J := by
  sorry

end Mathoverflow486451

namespace NiemenmaaConjecture

/-- A loop $(Q, \cdot, 1)$ is a set with a binary operation and two-sided neutral element $1$ in
which every left translation and every right translation is bijective. -/
structure IsLoop (Q : Type*) [Mul Q] [One Q] : Prop where
  one_mul : ∀ x : Q, 1 * x = x
  mul_one : ∀ x : Q, x * 1 = x
  leftMul_bijective : ∀ a : Q, Function.Bijective (a * ·)
  rightMul_bijective : ∀ a : Q, Function.Bijective (· * a)

/-- Multiplication group $\operatorname{Mlt}(Q) \le \operatorname{Perm}(Q)$ generated by left
translation maps and right translation maps on a loop $Q$. -/
noncomputable def loopMltGroup (Q : Type*) [Mul Q] [One Q] (hQ : IsLoop Q) :
    Subgroup (Equiv.Perm Q) :=
  Subgroup.closure
    ({Equiv.ofBijective (a * ·) (hQ.leftMul_bijective a) | a : Q} ∪
      {Equiv.ofBijective (· * a) (hQ.rightMul_bijective a) | a : Q})

/-- Inner mapping group $\operatorname{Inn}(Q) = \operatorname{Mlt}(Q)_1$. -/
noncomputable def loopInnGroup (Q : Type*) [Mul Q] [One Q] (hQ : IsLoop Q) :
    Subgroup (Equiv.Perm Q) :=
  loopMltGroup Q hQ ⊓ MulAction.stabilizer (Equiv.Perm Q) (1 : Q)

/-- Center $Z(Q)$ of a loop $(Q, \cdot, 1)$. -/
def loopCenter (Q : Type*) [Mul Q] [One Q] : Set Q :=
  {z : Q | (∀ x : Q, z * x = x * z) ∧
    ∀ x y : Q,
      z * (x * y) = (z * x) * y ∧
      x * (z * y) = (x * z) * y ∧
      x * (y * z) = (x * y) * z}

/-- Inductive predicate that $Q$ is a centrally nilpotent loop of class at most $c$. -/
def IsCentrallyNilpotentLoopLe : ℕ → ∀ (Q : Type u) [Mul Q] [One Q], Prop
  | 0, Q, _, _ => IsLoop Q ∧ Subsingleton Q
  | c + 1, Q, _, _ =>
      IsLoop Q ∧ ∃ (Q' : Type u) (_ : Mul Q') (_ : One Q') (f : Q →ₙ* Q'),
        Function.Surjective f ∧
          (∀ x : Q, f x = 1 → x ∈ loopCenter Q) ∧
          @IsCentrallyNilpotentLoopLe c Q' _ _

/-- Csörgő (2007): there exists a finite loop with abelian inner mapping group and exact central
nilpotency class 3. -/
theorem csorgo_abelian_inner_mapping_class_three :
    ∃ (Q : Type) (_ : Finite Q) (_ : Mul Q) (_ : One Q) (hQ : IsLoop Q),
      (∀ σ τ : loopInnGroup Q hQ, σ * τ = τ * σ) ∧
      IsCentrallyNilpotentLoopLe 3 Q ∧
      ¬ IsCentrallyNilpotentLoopLe 2 Q := by
  sorry

end NiemenmaaConjecture
