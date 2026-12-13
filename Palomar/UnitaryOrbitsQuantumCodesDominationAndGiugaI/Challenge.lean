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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Challenge: Unitary Orbit Amplification, Quantum Error Correction, Independent Domination, Giuga

Statement-only module reproducing verbatim 6 theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b`:
- `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.order_two` (Marcoux–Zhang 5.3)
- `UnitaryOrbitAmplification.unitary_orbit_amplification.variants.strict_decrease` (MZ 5.1)
- `OpenQuantumProblem14.tough_error_models.variants.lower_bound_of_one_mem` (KLV 2000 Thm 4)
- `Arxiv.«2107.00295».independentDominationEven` (Cho–Kim–Kim–Oum 2023 JCTB)
- `Arxiv.«2107.00295».independentDominationOdd` (Cho–Kim–Kim–Oum 2023 JCTB)
- `AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga` (Giuga 1950)
-/

@[expose] public section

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

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is in `D` or adjacent to `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The independent domination number `i(G)`. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

namespace Arxiv.«2107.00295»

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cho–Kim–Kim–Oum (2023 JCTB, Corollary 1.3, even case). -/
theorem independentDominationEven (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2)^2 * i ≤ (D^2 + 4) * n := by
  sorry

/-- Cho–Kim–Kim–Oum (2023 JCTB, Corollary 1.3, odd case). -/
theorem independentDominationOdd (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D^2 + 3) * n := by
  sorry

end Arxiv.«2107.00295»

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
