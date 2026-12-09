module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cilleruelo, Florian Luca, Lewis
   Baxter, "Every positive integer is a sum of three palindromes", arXiv:1602.06208v2,
   https://arxiv.org/abs/1602.06208v2. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import FormalConjecturesProofs.Green95CLB.AlgorithmFourTemp

/-!
# Algorithm IV: Central Adjustments and Three-Palindrome Representations

This module formalizes the complete twenty-two-branch central adjustment step of Algorithm IV
(Adjustments IV.1–IV.6), the final adjusted palindromes `p₁`, `p₂`, `p₃` of exact digit lengths
`2 * m`, `2 * m - 2`, and `2 * m - 3`, parameterized and canonical Type B correctness theorems
for `m ≥ 4` with central-digit bounds on `p₁`, and the B.1-style extended initial-configuration
corollary required by Algorithm V, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1602_06208.algIVAdjCore`, `Papers.arxiv_1602_06208.algIVAdjCoreInit`:
  twenty-two-way central digit adjustment rule returning
  `((x'_{m-2}, x'_{m-1}), (y'_{m-2}, y'_{m-1}), (z'_{m-2}, z'_{m-1}))`.
* `Papers.arxiv_1602_06208.algIVAdjXInit`, `Papers.arxiv_1602_06208.algIVAdjYInit`,
  `Papers.arxiv_1602_06208.algIVAdjZInit`, `Papers.arxiv_1602_06208.algIVP1Init`,
  `Papers.arxiv_1602_06208.algIVP2Init`, `Papers.arxiv_1602_06208.algIVP3Init`: parameterized
  adjusted half-word digit sequences and final palindromes of Algorithm IV.
* `Papers.arxiv_1602_06208.algIVAdjX`, `Papers.arxiv_1602_06208.algIVAdjY`,
  `Papers.arxiv_1602_06208.algIVAdjZ`, `Papers.arxiv_1602_06208.algIVP1`,
  `Papers.arxiv_1602_06208.algIVP2`, `Papers.arxiv_1602_06208.algIVP3`: canonical Type B
  adjusted half-word digit sequences and final palindromes of Algorithm IV.
* `Papers.arxiv_1602_06208.algIV_init_correct`: parameterized correctness of Algorithm IV
  establishing exact palindrome lengths `2 * m`, `2 * m - 2`, `2 * m - 3`, sum identity, and
  central-digit bounds `≤ g - 2` (and `≤ 2` whenever `δ_{m-1} ∈ {g - 1, g - 2}`).
* `Papers.arxiv_1602_06208.algIV_correct`,
  `Papers.arxiv_1602_06208.algIV_correct_of_isNormalNumber`,
  `Papers.arxiv_1602_06208.algIV_isSumOfThreePalindromes`: canonical Type B correctness and
  three-palindrome sum corollaries.
* `Papers.arxiv_1602_06208.algIV_b1_ext_correct`: extended B.1-style correctness on `2 * m`-digit
  inputs of the form `103…` or `102…` with `D(δ_0 - δ_{2m-3}) ≠ 0`.

## Source correspondence

* Section 3.3, Adjustments IV.1–IV.6 (all 22 subcases): `algIVAdjCore`, `algIVAdjXInit`–`algIVP3`.
* Section 3.3, correctness of Algorithm IV (`m ≥ 4`) and Section 3.4 central-digit interface:
  `algIV_init_correct`, `algIV_correct`, `algIV_correct_of_isNormalNumber`,
  `algIV_isSumOfThreePalindromes`.
* Section 3.4, Algorithm V Case ii (`103…` / `102…3` B.1-style Algorithm IV invocation):
  `algIV_b1_ext_correct`.
-/

@[expose] public section

namespace Papers.arxiv_1602_06208

/-! ### Central Adjustment Rule and Adjusted Palindromes (`m ≥ 4`) -/

/-- Twenty-two-branch central digit adjustment rule of Algorithm IV (`m ≥ 4`), mapping the
unadjusted central digits `(x_{m-2}, x_{m-1}, y_{m-2}, y_{m-1}, z_{m-2}, z_{m-1})` and carry
`c_{m-1}` in base `g` to the adjusted central six-tuple
`((x'_{m-2}, x'_{m-1}), (y'_{m-2}, y'_{m-1}), (z'_{m-2}, z'_{m-1}))` across Adjustments
IV.1–IV.6. -/
def algIVAdjCore (g xm2 xm1 ym2 ym1 zm2 zm1 cm1 : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  let s := xm1 + cm1
  if s = 1 then
    ((xm2, xm1), (ym2, ym1), (zm2, zm1))
  else if s = 0 then
    if ym1 ≠ g - 1 then
      if zm1 ≠ 0 then
        ((xm2, xm1), (ym2, ym1 + 1), (zm2, zm1 - 1))
      else if ym2 ≠ 0 then
        if ym1 ≠ 1 then
          if zm2 ≠ g - 1 then
            ((xm2, 1), (ym2 - 1, ym1 - 1), (zm2 + 1, 1))
          else
            ((xm2, 2), (ym2 - 1, ym1 - 2), (0, 3))
        else
          ((xm2, 1), (ym2 - 1, g - 1), (0, 3))
      else
        if zm2 ≠ g - 1 then
          ((xm2 - 1, 1), (g - 1, ym1 - 1), (zm2 + 1, 1))
        else if ym1 ≠ 1 then
          ((xm2 - 1, 2), (g - 1, ym1 - 2), (0, 3))
        else
          ((xm2 - 1, 1), (g - 1, g - 1), (0, 3))
    else
      ((xm2, 1), (ym2 - 1, g - 2), (zm2 + 1, 1))
  else if s = 2 then
    if xm1 = 0 then
      if zm1 ≠ g - 1 then
        ((xm2, 0), (ym2, ym1 - 1), (zm2, zm1 + 1))
      else if zm2 ≠ g - 1 then
        if ym2 ≠ 0 then
          ((xm2, 1), (ym2 - 1, ym1 - 2), (zm2 + 1, 1))
        else
          ((xm2 - 1, 1), (g - 1, ym1 - 2), (zm2 + 1, 1))
      else
        if ym1 ≠ g - 1 ∧ ym1 ≠ g - 2 then
          if ym2 ≠ g - 1 then
            ((xm2 - 1, g - 2), (ym2 + 1, ym1 + 2), (g - 2, g - 2))
          else
            ((xm2, g - 2), (0, ym1 + 2), (g - 2, g - 2))
        else
          if ym2 ≠ 0 then
            ((xm2, 2), (ym2 - 1, ym1 - 3), (0, 3))
          else
            ((xm2 - 1, 2), (g - 1, ym1 - 3), (0, 3))
    else
      if zm1 ≠ g - 1 then
        if ym1 ≠ 0 then
          ((xm2, 1), (ym2, ym1 - 1), (zm2, zm1 + 1))
        else
          ((xm2, 0), (ym2, g - 1), (zm2, zm1 + 1))
      else if zm2 ≠ 0 then
        if ym2 ≠ g - 1 then
          ((xm2, 0), (ym2 + 1, ym1 + 1), (zm2 - 1, g - 2))
        else if ym1 ≠ 0 ∧ ym1 ≠ 1 then
          ((xm2, 2), (g - 2, ym1 - 2), (zm2 + 1, 1))
        else if ym1 = 0 then
          ((xm2, 1), (g - 2, g - 2), (zm2 + 1, 1))
        else
          ((xm2, 1), (g - 2, g - 1), (zm2 + 1, 1))
      else if ym2 ≠ 0 then
        if ym1 ≠ 0 ∧ ym1 ≠ 1 then
          ((xm2, 2), (ym2 - 1, ym1 - 2), (1, 1))
        else if ym1 = 0 then
          ((xm2, 1), (ym2 - 1, g - 2), (1, 1))
        else
          ((xm2, 1), (ym2 - 1, g - 1), (1, 1))
      else
        if ym1 ≠ 0 ∧ ym1 ≠ 1 then
          ((xm2 - 1, 2), (g - 1, ym1 - 2), (1, 1))
        else if ym1 = 0 then
          ((xm2 - 1, 1), (g - 1, g - 2), (1, 1))
        else
          ((xm2 - 1, 1), (g - 1, g - 1), (1, 1))
  else
    ((xm2, xm1), (ym2, ym1 - 1), (zm2, 0))

/-- Parameterized central adjusted six-tuple
`((x'_{m-2}, x'_{m-1}), (y'_{m-2}, y'_{m-1}), (z'_{m-2}, z'_{m-1}))` for Algorithm IV from initial
digits `(x₁, y₁, z₁)`. -/
def algIVAdjCoreInit (g n m x₁ y₁ z₁ : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  algIVAdjCore g
    (algIVXInit g n m x₁ y₁ z₁ (m - 2)) (algIVXInit g n m x₁ y₁ z₁ (m - 1))
    (algIVYInit g n m x₁ y₁ z₁ (m - 2)) (algIVYInit g n m x₁ y₁ z₁ (m - 1))
    (algIVZInit g n m x₁ y₁ z₁ (m - 2)) (algIVZInit g n m x₁ y₁ z₁ (m - 1))
    (algIVCInit g n m x₁ y₁ z₁ (m - 1))

/-- Parameterized adjusted `1`-indexed half-word digit sequence `x'_i` (`1 ≤ i ≤ m - 1`) of `p₁`
in Algorithm IV from initial digits `(x₁, y₁, z₁)`. -/
def algIVAdjXInit (g n m x₁ y₁ z₁ i : ℕ) : ℕ :=
  if i = m - 1 then (algIVAdjCoreInit g n m x₁ y₁ z₁).1.2
  else if i = m - 2 then (algIVAdjCoreInit g n m x₁ y₁ z₁).1.1
  else algIVXInit g n m x₁ y₁ z₁ i

/-- Parameterized adjusted `1`-indexed half-word digit sequence `y'_i` (`1 ≤ i ≤ m - 1`) of `p₂`
in Algorithm IV from initial digits `(x₁, y₁, z₁)`. -/
def algIVAdjYInit (g n m x₁ y₁ z₁ i : ℕ) : ℕ :=
  if i = m - 1 then (algIVAdjCoreInit g n m x₁ y₁ z₁).2.1.2
  else if i = m - 2 then (algIVAdjCoreInit g n m x₁ y₁ z₁).2.1.1
  else algIVYInit g n m x₁ y₁ z₁ i

/-- Parameterized adjusted `1`-indexed half-word digit sequence `z'_i` (`1 ≤ i ≤ m - 1`) of `p₃`
in Algorithm IV from initial digits `(x₁, y₁, z₁)`. -/
def algIVAdjZInit (g n m x₁ y₁ z₁ i : ℕ) : ℕ :=
  if i = m - 1 then (algIVAdjCoreInit g n m x₁ y₁ z₁).2.2.2
  else if i = m - 2 then (algIVAdjCoreInit g n m x₁ y₁ z₁).2.2.1
  else algIVZInit g n m x₁ y₁ z₁ i

/-- Parameterized final even-length (`2 * m`) palindrome `p₁` produced by Algorithm IV from
initial digits `(x₁, y₁, z₁)`. -/
def algIVP1Init (g n m x₁ y₁ z₁ : ℕ) : ℕ :=
  mkEvenPalindrome g m (fun k ↦ if k = 0 then 1 else algIVAdjXInit g n m x₁ y₁ z₁ k)

/-- Parameterized final even-length (`2 * m - 2`) palindrome `p₂` produced by Algorithm IV from
initial digits `(x₁, y₁, z₁)`. -/
def algIVP2Init (g n m x₁ y₁ z₁ : ℕ) : ℕ :=
  mkEvenPalindrome g (m - 1) (fun k ↦ algIVAdjYInit g n m x₁ y₁ z₁ (k + 1))

/-- Parameterized final odd-length (`2 * m - 3`) palindrome `p₃` produced by Algorithm IV from
initial digits `(x₁, y₁, z₁)`. -/
def algIVP3Init (g n m x₁ y₁ z₁ : ℕ) : ℕ :=
  mkOddPalindrome g (m - 2) (fun k ↦ algIVAdjZInit g n m x₁ y₁ z₁ (k + 1))

/-- Canonical Type B adjusted `1`-indexed half-word digit sequence `x'_i` (`1 ≤ i ≤ m - 1`) of
`p₁` in Algorithm IV. -/
def algIVAdjX (g n m i : ℕ) : ℕ :=
  algIVAdjXInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i

/-- Canonical Type B adjusted `1`-indexed half-word digit sequence `y'_i` (`1 ≤ i ≤ m - 1`) of
`p₂` in Algorithm IV. -/
def algIVAdjY (g n m i : ℕ) : ℕ :=
  algIVAdjYInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i

/-- Canonical Type B adjusted `1`-indexed half-word digit sequence `z'_i` (`1 ≤ i ≤ m - 1`) of
`p₃` in Algorithm IV. -/
def algIVAdjZ (g n m i : ℕ) : ℕ :=
  algIVAdjZInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i

/-- Canonical final even-length (`2 * m`) palindrome `p₁` produced by Algorithm IV. -/
def algIVP1 (g n m : ℕ) : ℕ :=
  algIVP1Init g n m (initX1 g n) (initY1 g n) (initZ1 g n)

/-- Canonical final even-length (`2 * m - 2`) palindrome `p₂` produced by Algorithm IV. -/
def algIVP2 (g n m : ℕ) : ℕ :=
  algIVP2Init g n m (initX1 g n) (initY1 g n) (initZ1 g n)

/-- Canonical final odd-length (`2 * m - 3`) palindrome `p₃` produced by Algorithm IV. -/
def algIVP3 (g n m : ℕ) : ℕ :=
  algIVP3Init g n m (initX1 g n) (initY1 g n) (initZ1 g n)

/-- Definitional expansion of `algIVAdjCore`. -/
theorem algIVAdjCore_def (g xm2 xm1 ym2 ym1 zm2 zm1 cm1 : ℕ) :
    algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1 =
      let s := xm1 + cm1
      if s = 1 then
        ((xm2, xm1), (ym2, ym1), (zm2, zm1))
      else if s = 0 then
        if ym1 ≠ g - 1 then
          if zm1 ≠ 0 then
            ((xm2, xm1), (ym2, ym1 + 1), (zm2, zm1 - 1))
          else if ym2 ≠ 0 then
            if ym1 ≠ 1 then
              if zm2 ≠ g - 1 then
                ((xm2, 1), (ym2 - 1, ym1 - 1), (zm2 + 1, 1))
              else
                ((xm2, 2), (ym2 - 1, ym1 - 2), (0, 3))
            else
              ((xm2, 1), (ym2 - 1, g - 1), (0, 3))
          else
            if zm2 ≠ g - 1 then
              ((xm2 - 1, 1), (g - 1, ym1 - 1), (zm2 + 1, 1))
            else if ym1 ≠ 1 then
              ((xm2 - 1, 2), (g - 1, ym1 - 2), (0, 3))
            else
              ((xm2 - 1, 1), (g - 1, g - 1), (0, 3))
        else
          ((xm2, 1), (ym2 - 1, g - 2), (zm2 + 1, 1))
      else if s = 2 then
        if xm1 = 0 then
          if zm1 ≠ g - 1 then
            ((xm2, 0), (ym2, ym1 - 1), (zm2, zm1 + 1))
          else if zm2 ≠ g - 1 then
            if ym2 ≠ 0 then
              ((xm2, 1), (ym2 - 1, ym1 - 2), (zm2 + 1, 1))
            else
              ((xm2 - 1, 1), (g - 1, ym1 - 2), (zm2 + 1, 1))
          else
            if ym1 ≠ g - 1 ∧ ym1 ≠ g - 2 then
              if ym2 ≠ g - 1 then
                ((xm2 - 1, g - 2), (ym2 + 1, ym1 + 2), (g - 2, g - 2))
              else
                ((xm2, g - 2), (0, ym1 + 2), (g - 2, g - 2))
            else
              if ym2 ≠ 0 then
                ((xm2, 2), (ym2 - 1, ym1 - 3), (0, 3))
              else
                ((xm2 - 1, 2), (g - 1, ym1 - 3), (0, 3))
        else
          if zm1 ≠ g - 1 then
            if ym1 ≠ 0 then
              ((xm2, 1), (ym2, ym1 - 1), (zm2, zm1 + 1))
            else
              ((xm2, 0), (ym2, g - 1), (zm2, zm1 + 1))
          else if zm2 ≠ 0 then
            if ym2 ≠ g - 1 then
              ((xm2, 0), (ym2 + 1, ym1 + 1), (zm2 - 1, g - 2))
            else if ym1 ≠ 0 ∧ ym1 ≠ 1 then
              ((xm2, 2), (g - 2, ym1 - 2), (zm2 + 1, 1))
            else if ym1 = 0 then
              ((xm2, 1), (g - 2, g - 2), (zm2 + 1, 1))
            else
              ((xm2, 1), (g - 2, g - 1), (zm2 + 1, 1))
          else if ym2 ≠ 0 then
            if ym1 ≠ 0 ∧ ym1 ≠ 1 then
              ((xm2, 2), (ym2 - 1, ym1 - 2), (1, 1))
            else if ym1 = 0 then
              ((xm2, 1), (ym2 - 1, g - 2), (1, 1))
            else
              ((xm2, 1), (ym2 - 1, g - 1), (1, 1))
          else
            if ym1 ≠ 0 ∧ ym1 ≠ 1 then
              ((xm2 - 1, 2), (g - 1, ym1 - 2), (1, 1))
            else if ym1 = 0 then
              ((xm2 - 1, 1), (g - 1, g - 2), (1, 1))
            else
              ((xm2 - 1, 1), (g - 1, g - 1), (1, 1))
      else
        ((xm2, xm1), (ym2, ym1 - 1), (zm2, 0)) := by rfl

/-- Definitional expansion of `algIVAdjCoreInit`. -/
theorem algIVAdjCoreInit_def (g n m x₁ y₁ z₁ : ℕ) :
    algIVAdjCoreInit g n m x₁ y₁ z₁ =
      algIVAdjCore g
        (algIVXInit g n m x₁ y₁ z₁ (m - 2)) (algIVXInit g n m x₁ y₁ z₁ (m - 1))
        (algIVYInit g n m x₁ y₁ z₁ (m - 2)) (algIVYInit g n m x₁ y₁ z₁ (m - 1))
        (algIVZInit g n m x₁ y₁ z₁ (m - 2)) (algIVZInit g n m x₁ y₁ z₁ (m - 1))
        (algIVCInit g n m x₁ y₁ z₁ (m - 1)) := by rfl

/-- Definitional expansion of `algIVAdjXInit`. -/
theorem algIVAdjXInit_def (g n m x₁ y₁ z₁ i : ℕ) :
    algIVAdjXInit g n m x₁ y₁ z₁ i =
      if i = m - 1 then (algIVAdjCoreInit g n m x₁ y₁ z₁).1.2
      else if i = m - 2 then (algIVAdjCoreInit g n m x₁ y₁ z₁).1.1
      else algIVXInit g n m x₁ y₁ z₁ i := by rfl

/-- Definitional expansion of `algIVAdjYInit`. -/
theorem algIVAdjYInit_def (g n m x₁ y₁ z₁ i : ℕ) :
    algIVAdjYInit g n m x₁ y₁ z₁ i =
      if i = m - 1 then (algIVAdjCoreInit g n m x₁ y₁ z₁).2.1.2
      else if i = m - 2 then (algIVAdjCoreInit g n m x₁ y₁ z₁).2.1.1
      else algIVYInit g n m x₁ y₁ z₁ i := by rfl

/-- Definitional expansion of `algIVAdjZInit`. -/
theorem algIVAdjZInit_def (g n m x₁ y₁ z₁ i : ℕ) :
    algIVAdjZInit g n m x₁ y₁ z₁ i =
      if i = m - 1 then (algIVAdjCoreInit g n m x₁ y₁ z₁).2.2.2
      else if i = m - 2 then (algIVAdjCoreInit g n m x₁ y₁ z₁).2.2.1
      else algIVZInit g n m x₁ y₁ z₁ i := by rfl

/-- Definitional expansion of `algIVP1Init`. -/
theorem algIVP1Init_def (g n m x₁ y₁ z₁ : ℕ) :
    algIVP1Init g n m x₁ y₁ z₁ =
      mkEvenPalindrome g m (fun k ↦ if k = 0 then 1 else algIVAdjXInit g n m x₁ y₁ z₁ k) := by
  rfl

/-- Definitional expansion of `algIVP2Init`. -/
theorem algIVP2Init_def (g n m x₁ y₁ z₁ : ℕ) :
    algIVP2Init g n m x₁ y₁ z₁ =
      mkEvenPalindrome g (m - 1) (fun k ↦ algIVAdjYInit g n m x₁ y₁ z₁ (k + 1)) := by rfl

/-- Definitional expansion of `algIVP3Init`. -/
theorem algIVP3Init_def (g n m x₁ y₁ z₁ : ℕ) :
    algIVP3Init g n m x₁ y₁ z₁ =
      mkOddPalindrome g (m - 2) (fun k ↦ algIVAdjZInit g n m x₁ y₁ z₁ (k + 1)) := by rfl

/-- Definitional expansion of `algIVAdjX`. -/
theorem algIVAdjX_def (g n m i : ℕ) :
    algIVAdjX g n m i = algIVAdjXInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i := by rfl

/-- Definitional expansion of `algIVAdjY`. -/
theorem algIVAdjY_def (g n m i : ℕ) :
    algIVAdjY g n m i = algIVAdjYInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i := by rfl

/-- Definitional expansion of `algIVAdjZ`. -/
theorem algIVAdjZ_def (g n m i : ℕ) :
    algIVAdjZ g n m i = algIVAdjZInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i := by rfl

/-- Definitional expansion of `algIVP1`. -/
theorem algIVP1_def (g n m : ℕ) :
    algIVP1 g n m = algIVP1Init g n m (initX1 g n) (initY1 g n) (initZ1 g n) := by rfl

/-- Definitional expansion of `algIVP2`. -/
theorem algIVP2_def (g n m : ℕ) :
    algIVP2 g n m = algIVP2Init g n m (initX1 g n) (initY1 g n) (initZ1 g n) := by rfl

/-- Definitional expansion of `algIVP3`. -/
theorem algIVP3_def (g n m : ℕ) :
    algIVP3 g n m = algIVP3Init g n m (initX1 g n) (initY1 g n) (initZ1 g n) := by rfl

/-- Below index `m - 2`, `algIVAdjXInit` agrees with `algIVXInit`. -/
theorem algIVAdjXInit_of_ne {g n m x₁ y₁ z₁ i : ℕ} (hi1 : i ≠ m - 1) (hi2 : i ≠ m - 2) :
    algIVAdjXInit g n m x₁ y₁ z₁ i = algIVXInit g n m x₁ y₁ z₁ i := by
  simp [algIVAdjXInit, hi1, hi2]

/-- Below index `m - 2`, `algIVAdjYInit` agrees with `algIVYInit`. -/
theorem algIVAdjYInit_of_ne {g n m x₁ y₁ z₁ i : ℕ} (hi1 : i ≠ m - 1) (hi2 : i ≠ m - 2) :
    algIVAdjYInit g n m x₁ y₁ z₁ i = algIVYInit g n m x₁ y₁ z₁ i := by
  simp [algIVAdjYInit, hi1, hi2]

/-- Below index `m - 2`, `algIVAdjZInit` agrees with `algIVZInit`. -/
theorem algIVAdjZInit_of_ne {g n m x₁ y₁ z₁ i : ℕ} (hi1 : i ≠ m - 1) (hi2 : i ≠ m - 2) :
    algIVAdjZInit g n m x₁ y₁ z₁ i = algIVZInit g n m x₁ y₁ z₁ i := by
  simp [algIVAdjZInit, hi1, hi2]

/-- Below index `m - 2`, `algIVAdjX` agrees with `algIVX`. -/
theorem algIVAdjX_of_ne {g n m i : ℕ} (hi1 : i ≠ m - 1) (hi2 : i ≠ m - 2) :
    algIVAdjX g n m i = algIVX g n m i :=
  algIVAdjXInit_of_ne hi1 hi2

/-- Below index `m - 2`, `algIVAdjY` agrees with `algIVY`. -/
theorem algIVAdjY_of_ne {g n m i : ℕ} (hi1 : i ≠ m - 1) (hi2 : i ≠ m - 2) :
    algIVAdjY g n m i = algIVY g n m i :=
  algIVAdjYInit_of_ne hi1 hi2

/-- Below index `m - 2`, `algIVAdjZ` agrees with `algIVZ`. -/
theorem algIVAdjZ_of_ne {g n m i : ℕ} (hi1 : i ≠ m - 1) (hi2 : i ≠ m - 2) :
    algIVAdjZ g n m i = algIVZ g n m i :=
  algIVAdjZInit_of_ne hi1 hi2

/-! ### Verification of Adjustments IV.1–IV.6 -/

private def CoreValid (g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm : ℕ)
    (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  let xm2' := t.1.1
  let xm1' := t.1.2
  let ym2' := t.2.1.1
  let ym1' := t.2.1.2
  let zm2' := t.2.2.1
  let zm1' := t.2.2.2
  xm2' < g ∧ xm1' < g ∧ ym2' < g ∧ ym1' < g ∧ zm2' < g ∧ zm1' < g ∧
    xm1' ≤ g - 2 ∧
    ((dm1 = g - 1 ∨ dm1 = g - 2) → xm1' ≤ 2) ∧
    ∃ c_m2 c_m1 c_m c_m_succ : ℕ,
      xm3 + ym2' + zm2' + cm3 = dm3 + c_m2 * g ∧
      xm2' + ym1' + zm1' + c_m2 = dm2 + c_m1 * g ∧
      xm1' + ym1' + zm2' + c_m1 = dm1 + c_m * g ∧
      xm1' + ym2' + zm3 + c_m = dm + c_m_succ * g ∧
      xm2' + c_m_succ = xm2 + bm

private lemma coreValid_mk {g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm : ℕ}
    {xm2' xm1' ym2' ym1' zm2' zm1' : ℕ} (c_m2 c_m1 c_m c_m_succ : ℕ)
    (hb : xm2' < g ∧ xm1' < g ∧ ym2' < g ∧ ym1' < g ∧ zm2' < g ∧ zm1' < g ∧
      xm1' ≤ g - 2 ∧ ((dm1 = g - 1 ∨ dm1 = g - 2) → xm1' ≤ 2))
    (hc :
      xm3 + ym2' + zm2' + cm3 = dm3 + c_m2 * g ∧
      xm2' + ym1' + zm1' + c_m2 = dm2 + c_m1 * g ∧
      xm1' + ym1' + zm2' + c_m1 = dm1 + c_m * g ∧
      xm1' + ym2' + zm3 + c_m = dm + c_m_succ * g ∧
      xm2' + c_m_succ = xm2 + bm) :
    CoreValid g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm ((xm2', xm1'), (ym2', ym1'), (zm2', zm1')) :=
  ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2, c_m2, c_m1, c_m, c_m_succ, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

/-- Adjustment IV.1 (`x_{m-1} + c_{m-1} = 1`). -/
private lemma coreValid_iv1 {g dm3 dm2 dm1 dm xm3 xm2 xm1 ym2 ym1 zm3 zm2 zm1 cm3 cm2 cm1 bm : ℕ}
    (hg : 5 ≤ g) (hxm2 : xm2 < g) (hxm1 : xm1 ≤ 1) (hym2 : ym2 < g) (hym1 : ym1 < g)
    (hzm2 : zm2 < g) (hzm1 : zm1 < g)
    (hcol3 : xm3 + ym2 + zm2 + cm3 = dm3 + cm2 * g)
    (hcol2 : xm2 + ym1 + zm1 + cm2 = dm2 + cm1 * g)
    (hstep1 : ym1 + zm2 + 1 = dm1 + (1 - xm1) * g)
    (hstep2 : ym2 + zm3 + 1 = dm + bm * g)
    (hs1 : xm1 + cm1 = 1) :
    CoreValid g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1) := by
  rw [algIVAdjCore_def]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs1 h)]
  exact coreValid_mk cm2 cm1 (1 - xm1) bm (by omega) ⟨hcol3, hcol2, by omega, by omega, rfl⟩

/-- Adjustment IV.2 (`x_{m-1} = 0`, `c_{m-1} = 0`, `y_{m-1} ≠ g - 1`; subcases i, ii.a–c,
iii.a–c). -/
private lemma coreValid_iv2 {g dm3 dm2 dm1 dm xm3 xm2 ym2 ym1 zm3 zm2 zm1 cm3 cm2 bm : ℕ}
    (hg : 5 ≤ g) (hdm3 : dm3 < g) (hdm1_nz : dm1 ≠ 0)
    (hxm2 : xm2 < g) (hym2 : ym2 < g) (hym1 : ym1 < g) (hzm2 : zm2 < g) (hzm1 : zm1 < g)
    (hcm2 : cm2 ≤ 2) (hbm : bm ≤ 1)
    (hcol3 : xm3 + ym2 + zm2 + cm3 = dm3 + cm2 * g)
    (hcol2 : xm2 + ym1 + zm1 + cm2 = dm2 + 0 * g)
    (hstep1 : ym1 + zm2 + 1 = dm1 + 1 * g)
    (hstep2 : ym2 + zm3 + 1 = dm + bm * g)
    (hy2_zero : ym2 = 0 → zm3 + 1 = dm ∧ bm = 0 ∧ 1 ≤ xm2)
    (hym1_ne : ym1 ≠ g - 1) :
    CoreValid g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm (algIVAdjCore g xm2 0 ym2 ym1 zm2 zm1 0) := by
  have hym1_pos : 1 ≤ ym1 := by omega
  rw [algIVAdjCore_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hym1_ne h)]
  split_ifs
  · -- IV.2.i
    refine coreValid_mk cm2 0 1 bm (by omega) ?_
    rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
  · -- IV.2.ii.a
    refine coreValid_mk cm2 0 1 bm (by omega) ?_
    rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
  · -- IV.2.ii.b
    refine coreValid_mk (cm2 - 1) 0 0 bm (by omega) ?_
    rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
  · -- IV.2.ii.c
    refine coreValid_mk (cm2 - 1) 1 1 bm (by omega) ?_
    rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
  · -- IV.2.iii.a
    obtain ⟨_, rfl, _⟩ := hy2_zero (by omega)
    refine coreValid_mk (cm2 + 1) 0 1 1 (by omega) ?_
    rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
      simp only [Nat.reduceAdd] <;> omega
  · -- IV.2.iii.b
    obtain ⟨_, rfl, _⟩ := hy2_zero (by omega)
    refine coreValid_mk cm2 0 0 1 (by omega) ?_
    rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;> omega
  · -- IV.2.iii.c
    obtain ⟨_, rfl, _⟩ := hy2_zero (by omega)
    refine coreValid_mk cm2 1 1 1 (by omega) ?_
    rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;> omega

/-- Adjustment IV.3 (`x_{m-1} = 0`, `c_{m-1} = 0`, `y_{m-1} = g - 1`). -/
private lemma coreValid_iv3 {g dm3 dm2 dm1 dm xm3 xm2 ym2 zm3 zm2 zm1 cm3 cm2 bm : ℕ}
    (hg : 5 ≤ g) (hdm3 : dm3 < g) (hdm2 : dm2 < g)
    (hxm2 : xm2 < g) (hym2 : ym2 < g) (hzm2 : zm2 < g) (hbm : bm ≤ 1)
    (hcol3 : xm3 + ym2 + zm2 + cm3 = dm3 + cm2 * g)
    (hcol2 : xm2 + (g - 1) + zm1 + cm2 = dm2 + 0 * g)
    (hstep1 : (g - 1) + zm2 + 1 = dm1 + 1 * g)
    (hstep2 : ym2 + zm3 + 1 = dm + bm * g)
    (hy2_zero : ym2 = 0 → zm3 + 1 = dm ∧ bm = 0 ∧ 1 ≤ xm2) :
    CoreValid g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm
      (algIVAdjCore g xm2 0 ym2 (g - 1) zm2 zm1 0) := by
  have hxm2_0 : xm2 = 0 := by omega
  have hzm1_0 : zm1 = 0 := by omega
  have hcm2_0 : cm2 = 0 := by omega
  have hym2_pos : 1 ≤ ym2 := by
    by_contra h0
    have ⟨_, _, hpos⟩ := hy2_zero (by omega)
    omega
  subst hxm2_0 hzm1_0 hcm2_0
  have hzm2_lt : zm2 < g - 1 := by omega
  simp only [algIVAdjCore, Nat.add_zero, show (0 : ℕ) ≠ 1 by decide, ne_eq, not_true_eq_false,
    ↓reduceIte]
  refine coreValid_mk 0 0 1 bm (by omega) ?_
  rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega

/-- Adjustment IV.4 (`x_{m-1} = 0`, `c_{m-1} = 2`; subcases i, ii.a–b, iii.a, iii.b). -/
private lemma coreValid_iv4 {g dm3 dm2 dm1 dm xm3 xm2 ym2 ym1 zm3 zm2 zm1 cm3 cm2 bm : ℕ}
    (hg : 5 ≤ g) (hdm3 : dm3 < g) (hdm1_nz : dm1 ≠ 0)
    (hxm2 : xm2 < g) (hym2 : ym2 < g) (hym1 : ym1 < g) (hzm2 : zm2 < g) (hzm1 : zm1 < g)
    (hcm2 : cm2 ≤ 2) (hbm : bm ≤ 1)
    (hcol3 : xm3 + ym2 + zm2 + cm3 = dm3 + cm2 * g)
    (hcol2 : xm2 + ym1 + zm1 + cm2 = dm2 + 2 * g)
    (hstep1 : ym1 + zm2 + 1 = dm1 + 1 * g)
    (hstep2 : ym2 + zm3 + 1 = dm + bm * g)
    (hy2_zero : ym2 = 0 → zm3 + 1 = dm ∧ bm = 0 ∧ 1 ≤ xm2) :
    CoreValid g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm (algIVAdjCore g xm2 0 ym2 ym1 zm2 zm1 2) := by
  have hym1_pos : 1 ≤ ym1 := by omega
  rw [algIVAdjCore_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  split_ifs
  · -- IV.4.i
    exact coreValid_mk cm2 2 1 bm (by omega) (by omega)
  · -- IV.4.ii.a
    exact coreValid_mk cm2 1 1 bm (by omega) (by omega)
  · -- IV.4.ii.b
    obtain ⟨_, rfl, _⟩ := hy2_zero (by omega)
    refine coreValid_mk (cm2 + 1) 1 1 1 (by omega) ?_
    rw [Nat.add_mul, Nat.one_mul]; omega
  · -- IV.4.iii.a (`ym2 ≠ g - 1`)
    refine coreValid_mk cm2 2 2 (bm + 1) (by omega) ?_
    rw [Nat.add_mul, Nat.one_mul]; omega
  · -- IV.4.iii.a (`ym2 = g - 1`)
    refine coreValid_mk (cm2 - 1) 2 2 bm (by omega) ?_
    rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;> omega
  · -- IV.4.iii.b (`ym2 ≠ 0`)
    refine coreValid_mk (cm2 - 1) 1 0 bm (by omega) ?_
    rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;> omega
  · -- IV.4.iii.b (`ym2 = 0`)
    obtain ⟨_, rfl, _⟩ := hy2_zero (by omega)
    exact coreValid_mk cm2 1 0 1 (by omega) (by omega)

private lemma coreValid_iv5_nz {g dm3 dm2 dm1 dm xm3 xm2 ym2 ym1 zm3 zm2 zm1 cm3 cm2 bm : ℕ}
    (hg : 5 ≤ g) (hdm1 : dm1 < g)
    (hxm2 : xm2 < g) (hym2 : ym2 < g) (hym1 : ym1 < g) (hzm2 : zm2 < g) (hzm1 : zm1 < g)
    (hcm2 : cm2 ≤ 2) (hbm : bm ≤ 1)
    (hcol3 : xm3 + ym2 + zm2 + cm3 = dm3 + cm2 * g)
    (hcol2 : xm2 + ym1 + zm1 + cm2 = dm2 + 1 * g)
    (hstep1 : ym1 + zm2 + 1 = dm1 + 0 * g)
    (hstep2 : ym2 + zm3 + 1 = dm + bm * g)
    (hnz : zm1 ≠ g - 1 ∨ zm2 ≠ 0) :
    CoreValid g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm (algIVAdjCore g xm2 1 ym2 ym1 zm2 zm1 1) := by
  have hzm2_lt : zm2 < g - 1 := by omega
  have hym1_lt : ym1 < g - 1 := by omega
  rw [algIVAdjCore_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  by_cases hzm1_ne : zm1 ≠ g - 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzm1_ne h)]
    split_ifs
    · refine coreValid_mk cm2 1 0 bm (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
    · refine coreValid_mk cm2 2 1 bm (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
  · have hzm2_nz : zm2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzm1_ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd hzm2_nz h)]
    split_ifs
    · refine coreValid_mk cm2 1 0 bm (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
    · refine coreValid_mk cm2 0 0 bm (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
    · refine coreValid_mk cm2 1 1 bm (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
    · refine coreValid_mk cm2 1 1 bm (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega

/-- Adjustment IV.5 (`x_{m-1} = 1`, `c_{m-1} = 1`; subcases i, ii, iii.a–d, iv.a–c, v.a–c). -/
private lemma coreValid_iv5 {g dm3 dm2 dm1 dm xm3 xm2 ym2 ym1 zm3 zm2 zm1 cm3 cm2 bm : ℕ}
    (hg : 5 ≤ g) (hdm1 : dm1 < g)
    (hxm2 : xm2 < g) (hym2 : ym2 < g) (hym1 : ym1 < g) (hzm2 : zm2 < g) (hzm1 : zm1 < g)
    (hcm2 : cm2 ≤ 2) (hbm : bm ≤ 1)
    (hcol3 : xm3 + ym2 + zm2 + cm3 = dm3 + cm2 * g)
    (hcol2 : xm2 + ym1 + zm1 + cm2 = dm2 + 1 * g)
    (hstep1 : ym1 + zm2 + 1 = dm1 + 0 * g)
    (hstep2 : ym2 + zm3 + 1 = dm + bm * g)
    (hy2_zero : ym2 = 0 → zm3 + 1 = dm ∧ bm = 0 ∧ 1 ≤ xm2) :
    CoreValid g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm (algIVAdjCore g xm2 1 ym2 ym1 zm2 zm1 1) := by
  by_cases hnz : zm1 ≠ g - 1 ∨ zm2 ≠ 0
  · exact coreValid_iv5_nz hg hdm1 hxm2 hym2 hym1 hzm2 hzm1 hcm2 hbm hcol3 hcol2 hstep1 hstep2 hnz
  · have hzm1_eq : zm1 = g - 1 := by omega
    have hzm2_0 : zm2 = 0 := by omega
    have hym1_lt : ym1 < g - 1 := by omega
    subst hzm1_eq hzm2_0
    rw [algIVAdjCore_def]
    dsimp only
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    split_ifs
    · refine coreValid_mk cm2 0 0 bm (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
    · refine coreValid_mk cm2 1 1 bm (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
    · refine coreValid_mk cm2 1 1 bm (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega
    · obtain ⟨_, rfl, _⟩ := hy2_zero (by omega)
      refine coreValid_mk (cm2 + 1) 0 0 1 (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        simp only [Nat.reduceAdd] <;> omega
    · obtain ⟨_, rfl, _⟩ := hy2_zero (by omega)
      refine coreValid_mk (cm2 + 1) 1 1 1 (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        simp only [Nat.reduceAdd] <;> omega
    · obtain ⟨_, rfl, _⟩ := hy2_zero (by omega)
      refine coreValid_mk (cm2 + 1) 1 1 1 (by omega) ?_
      rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
        simp only [Nat.reduceAdd] <;> omega

/-- Adjustment IV.6 (`x_{m-1} + c_{m-1} = 3`, i.e., `x_{m-1} = 1` and `c_{m-1} = 2`). -/
private lemma coreValid_iv6 {g dm3 dm2 dm1 dm xm3 xm2 ym2 ym1 zm3 zm2 zm1 cm3 cm2 bm : ℕ}
    (hg : 5 ≤ g) (hxm2 : xm2 < g) (hym2 : ym2 < g) (hym1 : ym1 < g) (hzm2 : zm2 < g)
    (hcm2 : cm2 ≤ 2) (hbm : bm ≤ 1)
    (hcol3 : xm3 + ym2 + zm2 + cm3 = dm3 + cm2 * g)
    (hcol2 : xm2 + ym1 + zm1 + cm2 = dm2 + 2 * g)
    (hstep1 : ym1 + zm2 + 1 = dm1 + 0 * g)
    (hstep2 : ym2 + zm3 + 1 = dm + bm * g)
    (hym1_pos : 1 ≤ ym1) (hzm1_max : zm1 = g - 1) :
    CoreValid g dm3 dm2 dm1 dm xm3 xm2 zm3 cm3 bm (algIVAdjCore g xm2 1 ym2 ym1 zm2 zm1 2) := by
  subst hzm1_max
  simp only [algIVAdjCore, show 1 + 2 = 3 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
  refine coreValid_mk cm2 1 0 bm (by omega) ?_
  rcases (show cm2 = 0 ∨ cm2 = 1 ∨ cm2 = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show bm = 0 ∨ bm = 1 by omega) with rfl | rfl <;> omega

/-! ### Parameterized, Canonical Type B, and Extended B.1 Correctness Theorems -/

/-- Parameterized correctness of Algorithm IV (`5 ≤ g`, `4 ≤ m`): given valid initial digits
`(x₁, y₁, z₁)` satisfying the top-column and step-2 carry bounds together with `δ_{m-1} ≠ 0` and
`δ_m ≠ 0`, the adjusted palindromes `algIVP1Init`, `algIVP2Init`, `algIVP3Init` have exact base-`g`
digit lengths `2 * m`, `2 * m - 2`, `2 * m - 3`, sum to `n`, and have equal central `p₁` digits at
most `g - 2` (and at most `2` whenever `δ_{m-1} ∈ {g - 1, g - 2}`). -/
theorem algIV_init_correct {g n m x₁ y₁ z₁ : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hx1_le : x₁ ≤ 2) (hy1_pos : 1 ≤ y₁) (hy1_lt : y₁ < g)
    (hz1_pos : 1 ≤ z₁) (hz1_lt : z₁ < g) (hcol0 : (1 + y₁ + z₁) % g = digit g n 0)
    (hdl1 : digit g n (2 * m - 1) = 1) (hn_lt : n < g ^ (2 * m))
    (hy1_ne : y₁ ≠ digit g n (2 * m - 3))
    (hx2_b2_le :
      algIVXInit g n m x₁ y₁ z₁ 2 + (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1) ≤ 3)
    (hx12_b2_le :
      x₁ + algIVXInit g n m x₁ y₁ z₁ 2 + (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1) ≤ 4)
    (htop1 :
      (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) % g = digit g n (2 * m - 3))
    (htop2 :
      x₁ + (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) / g = digit g n (2 * m - 2))
    (hdm1 : digit g n (m - 1) ≠ 0) (hdm : digit g n m ≠ 0) :
    algIVP1Init g n m x₁ y₁ z₁ ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIVP2Init g n m x₁ y₁ z₁ ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      algIVP3Init g n m x₁ y₁ z₁ ∈ Nat.basePalindromesOfLength g (2 * m - 3) ∧
      n = algIVP1Init g n m x₁ y₁ z₁ + algIVP2Init g n m x₁ y₁ z₁ +
        algIVP3Init g n m x₁ y₁ z₁ ∧
      digit g (algIVP1Init g n m x₁ y₁ z₁) (m - 1) = digit g (algIVP1Init g n m x₁ y₁ z₁) m ∧
      digit g (algIVP1Init g n m x₁ y₁ z₁) (m - 1) ≤ g - 2 ∧
      ((digit g n (m - 1) = g - 1 ∨ digit g n (m - 1) = g - 2) →
        digit g (algIVP1Init g n m x₁ y₁ z₁) (m - 1) ≤ 2) := by
  have hg0 : 0 < g := by omega
  have hx1_lt : x₁ < g := by omega
  obtain ⟨hc_le, _, hcols⟩ := algIVCInit_spec (g := g) (n := n) (m := m) (by omega) hx1_lt hy1_lt
    hz1_lt hcol0
  have hcol3 := hcols (m - 2) (by omega) (by omega)
  rw [show m - 2 - 1 = m - 3 by omega] at hcol3
  have hcol2 := hcols (m - 1) (by omega) le_rfl
  rw [show m - 1 - 1 = m - 2 by omega] at hcol2
  have hstep1 := algIVYInit_m_sub_one_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁)
    (z₁ := z₁) hg0 hm hz1_lt
  have hstep2 := algIVYInit_m_sub_two_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁)
    (z₁ := z₁) hg0 hm hz1_lt
  set bm := if algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 ≤ digit g n m then 0 else 1
  have hbm_le : bm ≤ 1 := by dsimp [bm]; split_ifs <;> omega
  have hxm1_le1 : algIVXInit g n m x₁ y₁ z₁ (m - 1) ≤ 1 :=
    algIVXInit_le_one_of_ge_three (by omega) le_rfl
  have hcm2_le2 : algIVCInit g n m x₁ y₁ z₁ (m - 2) ≤ 2 := hc_le (m - 2) (by omega)
  have hcm1_le2 : algIVCInit g n m x₁ y₁ z₁ (m - 1) ≤ 2 := hc_le (m - 1) le_rfl
  have hxm2_lt : algIVXInit g n m x₁ y₁ z₁ (m - 2) < g :=
    algIVXInit_lt (by omega) hx1_lt (by omega) (by omega)
  have hym2_lt : algIVYInit g n m x₁ y₁ z₁ (m - 2) < g :=
    algIVYInit_lt hg0 hy1_lt (by omega) (by omega)
  have hym1_lt : algIVYInit g n m x₁ y₁ z₁ (m - 1) < g :=
    algIVYInit_lt hg0 hy1_lt (by omega) le_rfl
  have hzm2_lt : algIVZInit g n m x₁ y₁ z₁ (m - 2) < g :=
    algIVZInit_lt hg0 hz1_lt (by omega) (by omega)
  have hzm1_lt : algIVZInit g n m x₁ y₁ z₁ (m - 1) < g :=
    algIVZInit_lt hg0 hz1_lt (by omega) le_rfl
  have hdm3_lt : digit g n (m - 3) < g := digit_lt hg0 n (m - 3)
  have hdm2_lt : digit g n (m - 2) < g := digit_lt hg0 n (m - 2)
  have hdm1_lt : digit g n (m - 1) < g := digit_lt hg0 n (m - 1)
  have hy2_zero : algIVYInit g n m x₁ y₁ z₁ (m - 2) = 0 →
      algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 = digit g n m ∧ bm = 0 ∧
        1 ≤ algIVXInit g n m x₁ y₁ z₁ (m - 2) := fun hy0 ↦ by
    obtain ⟨hz_eq, hx_pos⟩ :=
      algIVXInit_m_sub_two_pos_of_y_eq_zero hg0 hm hy1_lt hz1_lt hy1_ne hdm hy0
    refine ⟨hz_eq, ?_, hx_pos⟩
    dsimp [bm]
    rw [ite_eq_left_iff.mpr (by omega)]
  set xm2 := algIVXInit g n m x₁ y₁ z₁ (m - 2)
  set xm1 := algIVXInit g n m x₁ y₁ z₁ (m - 1)
  set ym2 := algIVYInit g n m x₁ y₁ z₁ (m - 2)
  set ym1 := algIVYInit g n m x₁ y₁ z₁ (m - 1)
  set zm2 := algIVZInit g n m x₁ y₁ z₁ (m - 2)
  set zm1 := algIVZInit g n m x₁ y₁ z₁ (m - 1)
  set cm1 := algIVCInit g n m x₁ y₁ z₁ (m - 1)
  have hvalid : CoreValid g (digit g n (m - 3)) (digit g n (m - 2)) (digit g n (m - 1))
      (digit g n m) (algIVXInit g n m x₁ y₁ z₁ (m - 3)) xm2
      (algIVZInit g n m x₁ y₁ z₁ (m - 3)) (algIVCInit g n m x₁ y₁ z₁ (m - 3)) bm
      (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1) := by
    rcases (show xm1 + cm1 = 1 ∨ (xm1 = 0 ∧ cm1 = 0) ∨ (xm1 = 0 ∧ cm1 = 2) ∨
        (xm1 = 1 ∧ cm1 = 1) ∨ (xm1 = 1 ∧ cm1 = 2) by omega) with
      hs1 | ⟨hx0, hc0⟩ | ⟨hx0, hc2⟩ | ⟨hx1, hc1⟩ | ⟨hx1, hc2⟩
    · exact coreValid_iv1 hg hxm2_lt hxm1_le1 hym2_lt hym1_lt hzm2_lt hzm1_lt
        hcol3 hcol2 hstep1 hstep2 hs1
    · rw [hc0] at hcol2 ⊢
      rw [hx0, Nat.sub_zero] at hstep1
      rw [hx0]
      by_cases hym1_ne : ym1 ≠ g - 1
      · exact coreValid_iv2 hg hdm3_lt hdm1 hxm2_lt hym2_lt hym1_lt hzm2_lt hzm1_lt hcm2_le2
          hbm_le hcol3 hcol2 hstep1 hstep2 hy2_zero hym1_ne
      · push Not at hym1_ne
        rw [hym1_ne] at hcol2 hstep1 ⊢
        exact coreValid_iv3 hg hdm3_lt hdm2_lt hxm2_lt hym2_lt hzm2_lt hbm_le hcol3 hcol2 hstep1
          hstep2 hy2_zero
    · rw [hc2] at hcol2 ⊢
      rw [hx0, Nat.sub_zero] at hstep1
      rw [hx0]
      exact coreValid_iv4 hg hdm3_lt hdm1 hxm2_lt hym2_lt hym1_lt hzm2_lt hzm1_lt hcm2_le2 hbm_le
        hcol3 hcol2 hstep1 hstep2 hy2_zero
    · rw [hc1] at hcol2 ⊢
      rw [hx1, Nat.sub_self] at hstep1
      rw [hx1]
      exact coreValid_iv5 hg hdm1_lt hxm2_lt hym2_lt hym1_lt hzm2_lt hzm1_lt hcm2_le2 hbm_le
        hcol3 hcol2 hstep1 hstep2 hy2_zero
    · obtain ⟨hym1_pos, hzm1_max⟩ :=
        algIV_iv6_invariants hg hm hx1_le hy1_lt hz1_pos hz1_lt hcol0 hx2_b2_le hx12_b2_le hx1 hc2
      rw [hc2] at hcol2 ⊢
      rw [hx1, Nat.sub_self] at hstep1
      rw [hx1]
      exact coreValid_iv6 hg hxm2_lt hym2_lt hym1_lt hzm2_lt hcm2_le2 hbm_le hcol3 hcol2 hstep1
        hstep2 hym1_pos hzm1_max
  obtain ⟨hxm2'_lt, hxm1'_lt, hym2'_lt, hym1'_lt, hzm2'_lt, hzm1'_lt, hxm1'_le, hxm1'_le2,
    c_m2, c_m1, c_m, c_m_succ, hc3, hc2, hc1, hc0, hcout⟩ := hvalid
  have hx'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → algIVAdjXInit g n m x₁ y₁ z₁ i < g := fun i hi1 him ↦ by
    rw [algIVAdjXInit_def, algIVAdjCoreInit_def]
    split_ifs with h1 h2
    · exact hxm1'_lt
    · exact hxm2'_lt
    · exact algIVXInit_lt (by omega) hx1_lt hi1 him
  have hy'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → algIVAdjYInit g n m x₁ y₁ z₁ i < g := fun i hi1 him ↦ by
    rw [algIVAdjYInit_def, algIVAdjCoreInit_def]
    split_ifs with h1 h2
    · exact hym1'_lt
    · exact hym2'_lt
    · exact algIVYInit_lt hg0 hy1_lt hi1 him
  have hz'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → algIVAdjZInit g n m x₁ y₁ z₁ i < g := fun i hi1 him ↦ by
    rw [algIVAdjZInit_def, algIVAdjCoreInit_def]
    split_ifs with h1 h2
    · exact hzm1'_lt
    · exact hzm2'_lt
    · exact algIVZInit_lt hg0 hz1_lt hi1 him
  have hx'_m1 : algIVAdjXInit g n m x₁ y₁ z₁ (m - 1) =
      (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1).1.2 := by
    simp [algIVAdjXInit_def, algIVAdjCoreInit_def, xm2, xm1, ym2, ym1, zm2, zm1, cm1]
  have hx'_m2 : algIVAdjXInit g n m x₁ y₁ z₁ (m - 2) =
      (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1).1.1 := by
    rw [algIVAdjXInit_def, algIVAdjCoreInit_def]
    simp [show m - 2 ≠ m - 1 by omega, xm2, xm1, ym2, ym1, zm2, zm1, cm1]
  have hy'_m1 : algIVAdjYInit g n m x₁ y₁ z₁ (m - 1) =
      (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1).2.1.2 := by
    simp [algIVAdjYInit_def, algIVAdjCoreInit_def, xm2, xm1, ym2, ym1, zm2, zm1, cm1]
  have hy'_m2 : algIVAdjYInit g n m x₁ y₁ z₁ (m - 2) =
      (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1).2.1.1 := by
    rw [algIVAdjYInit_def, algIVAdjCoreInit_def]
    simp [show m - 2 ≠ m - 1 by omega, xm2, xm1, ym2, ym1, zm2, zm1, cm1]
  have hz'_m1 : algIVAdjZInit g n m x₁ y₁ z₁ (m - 1) =
      (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1).2.2.2 := by
    simp [algIVAdjZInit_def, algIVAdjCoreInit_def, xm2, xm1, ym2, ym1, zm2, zm1, cm1]
  have hz'_m2 : algIVAdjZInit g n m x₁ y₁ z₁ (m - 2) =
      (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1).2.2.1 := by
    rw [algIVAdjZInit_def, algIVAdjCoreInit_def]
    simp [show m - 2 ≠ m - 1 by omega, xm2, xm1, ym2, ym1, zm2, zm1, cm1]
  obtain ⟨hp1_mem, hp2_mem, hp3_mem, hsum⟩ :=
    algIV_adjusted_sum_eq_of_carries hg hm hx1_le hy1_pos hy1_lt hz1_pos hz1_lt hcol0 hdl1 hn_lt
      htop1 htop2 hx'_lt hy'_lt hz'_lt
      (fun i _ hi3 ↦ algIVAdjXInit_of_ne (by omega) (by omega))
      (fun i _ hi3 ↦ algIVAdjYInit_of_ne (by omega) (by omega))
      (fun i _ hi3 ↦ algIVAdjZInit_of_ne (by omega) (by omega))
      (c_m2 := c_m2) (c_m1 := c_m1) (c_m := c_m) (c_m_succ := c_m_succ)
      (by rwa [hy'_m2, hz'_m2])
      (by rwa [hx'_m2, hy'_m1, hz'_m1])
      (by rwa [hx'_m1, hy'_m1, hz'_m2])
      (by rwa [hx'_m1, hy'_m2])
      (by rwa [hx'_m2])
  have hfp1 : ∀ r < m, (if r = 0 then 1 else algIVAdjXInit g n m x₁ y₁ z₁ r) < g := fun r hr ↦ by
    split_ifs with h0
    · omega
    · exact hx'_lt r (by omega) (by omega)
  have hdp1_m1 : digit g (algIVP1Init g n m x₁ y₁ z₁) (m - 1) =
      (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1).1.2 := by
    rw [algIVP1Init_def, digit_mkEvenPalindrome hg0 hfp1, ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * m - 1 - (m - 1)) = m - 1 by omega, ite_eq_right_iff.mpr (by omega),
      hx'_m1]
  have hdp1_m : digit g (algIVP1Init g n m x₁ y₁ z₁) m =
      (algIVAdjCore g xm2 xm1 ym2 ym1 zm2 zm1 cm1).1.2 := by
    rw [algIVP1Init_def, digit_mkEvenPalindrome hg0 hfp1, ite_eq_left_iff.mpr (by omega),
      show min m (2 * m - 1 - m) = m - 1 by omega, ite_eq_right_iff.mpr (by omega), hx'_m1]
  exact ⟨hp1_mem, hp2_mem, hp3_mem, hsum, by rw [hdp1_m1, hdp1_m], by rw [hdp1_m1]; exact hxm1'_le,
    fun hor ↦ by rw [hdp1_m1]; exact hxm1'_le2 hor⟩

/-- Main correctness theorem for canonical Type B Algorithm IV (`5 ≤ g`, `4 ≤ m`,
`(classifyType g n).isTypeB = true`, `(Nat.digits g n).length = 2 * m`, `δ_{m-1} ≠ 0`, `δ_m ≠ 0`):
`algIVP1 g n m`, `algIVP2 g n m`, and `algIVP3 g n m` are base-`g` palindromes of exact lengths
`2 * m`, `2 * m - 2`, and `2 * m - 3` summing to `n`, whose central `p₁` digits at `m - 1` and `m`
are equal, at most `g - 2`, and at most `2` whenever `δ_{m-1} ∈ {g - 1, g - 2}`. -/
theorem algIV_correct {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m)
    (hdm1 : digit g n (m - 1) ≠ 0) (hdm : digit g n m ≠ 0) :
    algIVP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIVP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      algIVP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 3) ∧
      n = algIVP1 g n m + algIVP2 g n m + algIVP3 g n m ∧
      digit g (algIVP1 g n m) (m - 1) = digit g (algIVP1 g n m) m ∧
      digit g (algIVP1 g n m) (m - 1) ≤ g - 2 ∧
      ((digit g n (m - 1) = g - 1 ∨ digit g n (m - 1) = g - 2) →
        digit g (algIVP1 g n m) (m - 1) ≤ 2) := by
  obtain ⟨hx1_le, hy1, hz1, hcol0, hdl1, hn_lt, hy1_ne, hx2_b2, hx12_b2, htop1, htop2⟩ :=
    algIV_typeB_init_top hg hm hB hlen
  exact algIV_init_correct hg hm hx1_le hy1.1 hy1.2 hz1.1 hz1.2 hcol0 hdl1 hn_lt hy1_ne hx2_b2
    hx12_b2 htop1 htop2 hdm1 hdm

/-- Canonical Type B correctness of Algorithm IV phrased directly under `IsNormalNumber g n`. -/
theorem algIV_correct_of_isNormalNumber {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m)
    (hnorm : IsNormalNumber g n) :
    algIVP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIVP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      algIVP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 3) ∧
      n = algIVP1 g n m + algIVP2 g n m + algIVP3 g n m ∧
      digit g (algIVP1 g n m) (m - 1) = digit g (algIVP1 g n m) m ∧
      digit g (algIVP1 g n m) (m - 1) ≤ g - 2 ∧
      ((digit g n (m - 1) = g - 1 ∨ digit g n (m - 1) = g - 2) →
        digit g (algIVP1 g n m) (m - 1) ≤ 2) := by
  have hL : assocP1Len g n = 2 * m := by
    rw [assocP1Len_def]
    cases hc : classifyType g n <;>
      first | (simp [hc] at hB; done) | exact hlen
  have heven : Even (2 * m) := ⟨m, by omega⟩
  rw [isNormalNumber_iff, isSpecialNumber_iff, hL, show 2 * m / 2 = m by omega] at hnorm
  exact algIV_correct hg hm hB hlen (fun h0 ↦ hnorm ⟨heven, Or.inl h0⟩)
    (fun h0 ↦ hnorm ⟨heven, Or.inr h0⟩)

/-- Every normal `2 * m`-digit (`m ≥ 4`) Type B integer in base `g ≥ 5` is a sum of three base-`g`
palindromes via Algorithm IV. -/
theorem algIV_isSumOfThreePalindromes {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m)
    (hdm1 : digit g n (m - 1) ≠ 0) (hdm : digit g n m ≠ 0) :
    IsSumOfThreePalindromes g n := by
  have hg2 : 2 ≤ g := by omega
  obtain ⟨hp1, hp2, hp3, hsum, _⟩ := algIV_correct hg hm hB hlen hdm1 hdm
  rw [isSumOfThreePalindromes_iff]
  exact ⟨algIVP1 g n m, algIVP2 g n m, algIVP3 g n m,
    isBaseGPalindrome_of_isBasePalindrome
      ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2 (by omega)).mp hp1).1,
    isBaseGPalindrome_of_isBasePalindrome
      ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2 (by omega)).mp hp2).1,
    isBaseGPalindrome_of_isBasePalindrome
      ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2 (by omega)).mp hp3).1,
    hsum⟩

/-- Extended B.1-style Algorithm IV correctness for `2 * m`-digit (`m ≥ 4`) integers of the form
`103…` or `102…` (`δ_{2m-1} = 1`, `δ_{2m-2} = 0`, `δ_{2m-3} ∈ {2, 3}`, `D(δ_0 - δ_{2m-3}) ≠ 0`,
`δ_{m-1} ≠ 0`, `δ_m ≠ 0`), using `x₁ = 0`, `y₁ = δ_{2m-3} - 1`, and
`z₁ = D(δ_0 - δ_{2m-3})`. -/
theorem algIV_b1_ext_correct {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hlen : (Nat.digits g n).length = 2 * m)
    (hdl1 : digit g n (2 * m - 1) = 1)
    (hdl2 : digit g n (2 * m - 2) = 0)
    (hdl3_lo : 2 ≤ digit g n (2 * m - 3))
    (hdl3_hi : digit g n (2 * m - 3) ≤ 3)
    (hz1_ne : modDigit g ((digit g n 0 : ℤ) - (digit g n (2 * m - 3) : ℤ)) ≠ 0)
    (hdm1 : digit g n (m - 1) ≠ 0) (hdm : digit g n m ≠ 0) :
    let y₁ := digit g n (2 * m - 3) - 1
    let z₁ := modDigit g ((digit g n 0 : ℤ) - (digit g n (2 * m - 3) : ℤ))
    algIVP1Init g n m 0 y₁ z₁ ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIVP2Init g n m 0 y₁ z₁ ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      algIVP3Init g n m 0 y₁ z₁ ∈ Nat.basePalindromesOfLength g (2 * m - 3) ∧
      n = algIVP1Init g n m 0 y₁ z₁ + algIVP2Init g n m 0 y₁ z₁ + algIVP3Init g n m 0 y₁ z₁ ∧
      digit g (algIVP1Init g n m 0 y₁ z₁) (m - 1) = digit g (algIVP1Init g n m 0 y₁ z₁) m ∧
      digit g (algIVP1Init g n m 0 y₁ z₁) (m - 1) ≤ g - 2 ∧
      ((digit g n (m - 1) = g - 1 ∨ digit g n (m - 1) = g - 2) →
        digit g (algIVP1Init g n m 0 y₁ z₁) (m - 1) ≤ 2) := by
  dsimp only
  have hg0 : 0 < g := by omega
  set d3 := digit g n (2 * m - 3)
  set y₁ := d3 - 1
  set z₁ := modDigit g ((digit g n 0 : ℤ) - (d3 : ℤ))
  have hz1_lt : z₁ < g := modDigit_lt hg0 _
  have hd0_lt : digit g n 0 < g := digit_lt hg0 n 0
  obtain ⟨_, hn_lt⟩ := (Nat.length_digits_eq_iff (by omega) (by omega)).mp hlen
  have hcol0 : (1 + y₁ + z₁) % g = digit g n 0 := by
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg0).mp (rfl : z₁ = _)
    have hsum_eq : 1 + y₁ + z₁ = d3 + z₁ := by omega
    rw [hsum_eq]
    have hZ : ((d3 + z₁ : ℕ) : ℤ) = (digit g n 0 : ℤ) + (-k) * (g : ℤ) := by
      rw [Nat.cast_add, neg_mul]; omega
    have hmodZ : ((d3 + z₁ : ℕ) : ℤ) % (g : ℤ) = (digit g n 0 : ℤ) := by
      rw [hZ, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hd0_lt)]
    exact Nat.cast_inj (R := ℤ) |>.mp (by simpa [Int.natCast_emod] using hmodZ)
  set b₂ := if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1
  have hb2_le : b₂ ≤ 1 := by dsimp [b₂]; split_ifs <;> omega
  have hx2_eq : algIVXInit g n m 0 y₁ z₁ 2 = 1 - b₂ := by
    rw [algIVXInit_two]
    have h1 : modDigit g ((d3 : ℤ) - (y₁ : ℤ)) = 1 := by
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    have h2 : modDigit g ((d3 : ℤ) - (y₁ : ℤ) - 1) = 0 := by
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    dsimp [b₂]
    split_ifs <;> omega
  have hsum_top : algIVXInit g n m 0 y₁ z₁ 2 + y₁ + b₂ = d3 := by rw [hx2_eq]; omega
  refine algIV_init_correct hg hm (by decide) (by omega) (by omega) (by omega) hz1_lt hcol0 hdl1
    hn_lt (by omega) (by rw [hx2_eq]; omega) (by rw [hx2_eq]; omega) ?_ ?_ hdm1 hdm
  · rw [hsum_top, Nat.mod_eq_of_lt (by omega : d3 < g)]
  · rw [Nat.zero_add, hsum_top, Nat.div_eq_of_lt (by omega : d3 < g), hdl2]

end Papers.arxiv_1602_06208
