module

public import Mathlib

/-!
# Palomar Challenge Specification: RamseyWittPolynomialsAndGaps

Canonical standalone theorem statements for ten solved problems across combinatorial designs,
Ramsey theory, dilate gaps in finite fields, polynomial root angles, and strongly complete
rational sequences, matching `google-deepmind/formal-conjectures` at commit
`5df6107b116f0228108cccd7ef0a8158c8aa7234`:
- Large Witt design (`SteinerSystems.steiner_system_5_8_24`)
- Green #32 (`Green32.green_32.variants.{sh20_general, sh20_sqrt, finite_field}`)
- Erdős #351 (`Erdos351.erdos_351.variants.{X, X_sq}`)
- Small & Paley Ramsey numbers (`RamseyNumbers.{ramsey_number_three_six, ramsey_number_six_six_lower_bound}`)
- Erdős #990 (`Erdos990.erdos_990.variants.{hayman, counterexample}`)
-/

@[expose] public section

abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace SteinerSystems

structure SteinerSystem (t k n : ℕ) where
  blocks : Finset (Finset (Fin n))
  block_card : ∀ B ∈ blocks, B.card = k
  cover_unique : ∀ R : Finset (Fin n), R.card = t → (blocks.filter (R ⊆ ·)).card = 1

scoped notation "S(" t ", " k ", " n ")" => SteinerSystem t k n

theorem steiner_system_5_8_24 : Nonempty S(5, 8, 24) := by
  sorry

end SteinerSystems

namespace Green32

open Asymptotics Filter
open scoped Pointwise

def HasGap {p : ℕ} (A : Finset (ZMod p)) (L : ℕ) : Prop :=
  ∃ x : ZMod p, ∀ (i : ℕ), i < L → x + (i : ZMod p) ∉ A

theorem green_32.variants.sh20_general :
    ∀ (p : ℕ), p.Prime →
      ∀ A : Finset (ZMod p), 1 < A.card →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊2 * (p : ℝ) / A.card - 2⌋₊ := by
  sorry

theorem green_32.variants.sh20_sqrt :
    ∀ᶠ p in atTop, p.Prime →
      ∀ A : Finset (ZMod p), A.card = ⌊Real.sqrt p⌋₊ →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) (⌊2 * Real.sqrt p⌋₊ - 2) := by
  sorry

def HasCosetHole {n : ℕ} (A : Finset (𝔽₂ n)) (L : ℕ) : Prop :=
  ∃ W : Submodule (ZMod 2) (𝔽₂ n), ∃ v : 𝔽₂ n,
    L ≤ Nat.card W ∧ ∀ w : W, v + (w : 𝔽₂ n) ∉ A

theorem green_32.variants.finite_field :
    ∀ᶠ n in atTop,
      ∀ A : Finset (𝔽₂ n), A.card = ⌊Real.sqrt (2^n : ℝ)⌋₊ →
      HasCosetHole A ⌊100 * Real.sqrt (2^n : ℝ)⌋₊ := by
  sorry

end Green32

namespace Erdos351

open Polynomial

def imageSet {α : Type*} [Semifield α] (P : α[X]) : Set α :=
  Set.range (fun (n : ℕ) ↦ P.eval ↑n + 1 / n)

def IsStronglyComplete {α : Type*} [Semiring α] (A : Set α) : Prop :=
  ∀ B : Finset α,
    ∀ᶠ (m : ℕ) in Filter.atTop,
      ↑m ∈ { ∑ n ∈ X, n | (X : Finset α) (_ : ↑X ⊆ A \ B) }

def HasCompleteImage (P : ℚ[X]) : Prop := IsStronglyComplete (imageSet P)

protected theorem erdos_351.variants.X : HasCompleteImage X := by
  sorry

theorem erdos_351.variants.X_sq : HasCompleteImage (X ^ 2) := by
  sorry

end Erdos351

namespace RamseyNumbers

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

theorem ramsey_number_three_six : R(3, 6) = 18 := by
  sorry

theorem ramsey_number_six_six_lower_bound :
    ∃ G : SimpleGraph (Fin 101), G.CliqueFree 6 ∧ (Gᶜ).CliqueFree 6 := by
  sorry

end RamseyNumbers

namespace Erdos990

open Polynomial
open scoped Real

open scoped Classical in
noncomputable def rootArgCount (f : ℂ[X]) (I : Set ℝ) : ℕ :=
  f.roots.countP fun z =>
    (if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z) ∈ I

noncomputable def M (f : ℂ[X]) : ℝ :=
  (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) /
    Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖)

theorem erdos_990.variants.hayman :
    ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * π →
      |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (f.natDegree : ℝ)| ≤
        (f.support.card : ℝ) - 1 := by
  sorry

theorem erdos_990.variants.counterexample :
    ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧ M f < 3 ∧
      ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1 := by
  sorry

end Erdos990
