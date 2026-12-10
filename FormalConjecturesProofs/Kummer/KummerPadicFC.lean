module

public import FormalConjecturesProofs.IrregularPrimesFC
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Kummer's criterion, p-adic step (FC-P42, rung K7) -- PARTIAL skeleton
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace KummerPadicFC

/-- `B_{1,χ} = (1/p) ∑_{a=0}^{p-1} a χ(a)`. -/
noncomputable def bernoulliOne {p : ℕ} (χ : DirichletCharacter ℂ p) : ℂ :=
  (1 / (p : ℂ)) * ∑ a ∈ range p, (a : ℂ) * χ a

open scoped Classical in
/-- **The relative class number formula** for `ℚ(ζ_p)` (Washington, Thm 4.17, with `Q = 1`,
`w = 2p`): `h / h⁺ = 2p ∏_{χ odd} |B_{1,χ} / 2|`. Named Prop, not proved here. -/
def HMinusFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ((NumberField.classNumber (CyclotomicField p ℚ) : ℝ) /
      (NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) : ℝ)) =
    2 * p * ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd), ‖bernoulliOne χ / 2‖

theorem kummerCriterionMp_of_hMinusFormula (hH : HMinusFormula) :
    RegularPrimes.KummerCriterionMp := by
  sorry

end KummerPadicFC
