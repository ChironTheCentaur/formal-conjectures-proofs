/-
Copyright 2026 The Formal Conjectures Authors (statement) and google-deepmind/formal-papers-2026
contributors (ported proof, see `FormalConjecturesProofs/Green3FGY/`).
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import FormalConjecturesProofs.Green3FGY.TripleSumBound

/-!
# Ben Green's Open Problem 3 (FC-P55)

Statement copied verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/GreensOpenProblems/3.lean` (`Green3.green_3`).

Proof: Franchi–Gowers–Yip, *Product-free subsets of (0,1)*, arXiv:2607.06073 (CC BY 4.0),
Theorem 1.1: an open product-free subset of `(0,1)` has measure `< 1/3`. The Lean proof of
Theorem 1.1 is ported from `google-deepmind/formal-papers-2026` (`arxiv/2607.06073`, Apache-2.0,
rev `ef14dbec`), together with the two pieces it needs from `google-deepmind/formal-papers`
(PaperLib `Set.IsMulFree`/`Set.IsSumFree`, Apache-2.0) and `TauCetiProject/TauCeti`
(one-dimensional Brunn–Minkowski, Apache-2.0); see `FormalConjecturesProofs/Green3FGY/`.
Changes for Lean/Mathlib `v4.35.0`: module paths, a `strong_induction_on` case name, and a
reduced copy of PaperLib's sum-free file.

This file only supplies the last step: an open `A ⊆ [0,1]` lies in `(0,1)`, and if it had no
`x * y = z` it would be product-free, so its measure would be `< 1/3`.
-/

@[expose] public section

open Set MeasureTheory

namespace Green3

/-- Suppose that $A \subset [0,1]$ is open and has measure greater than $\frac{1}{3}$. Is there a
solution to $xy = z$ with $x, y, z \in A$?

The answer is yes. [FGY26] prove that an open product-free subset of $(0,1)$ has measure strictly
less than $\frac{1}{3}$. -/
theorem green_3 :
    ∀ A : Set ℝ,
      IsOpen A → A ⊆ Icc 0 1 → volume A > 1/3 →
        ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x * y = z := by
  intro A hAo hAI hvol
  by_contra hno
  have hAIoo : A ⊆ Ioo (0 : ℝ) 1 := by
    have := hAo.subset_interior_iff.mpr hAI
    rwa [interior_Icc] at this
  have hmf : Set.IsMulFree A := fun x hx y hy hxy => hno ⟨x, y, x * y, hx, hy, hxy, rfl⟩
  exact absurd hvol (not_lt.mpr
    (Papers.arxiv_2607_06073.volume_lt_one_third_of_isOpen_isMulFree hAo hAIoo hmf).le)

end Green3
