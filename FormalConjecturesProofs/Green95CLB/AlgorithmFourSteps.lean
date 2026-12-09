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

public import FormalConjecturesProofs.Green95CLB.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm IV: Step Recurrences, Column Identities, and Central Adjustment Invariants

This module formalizes the parameterized and canonical step-by-step digit and carry recurrences of
Algorithm IV (`m ≥ 4`), digit upper bounds, column equations, top-column compatibility for Type B
inputs, and the structural positivity/non-saturation invariants used by Adjustments IV.1–IV.6, under
standard Lean axioms.

To support both standard even-length Type B inputs (`classifyType g n` in `B.1`–`B.7`) and the
special `2 * m`-digit `103…` shift in Algorithm V Case ii (which runs Algorithm IV with B.1-style
initial digits even when `classifyType` is `.A5`), all step recurrences and central invariants are
developed first for general initial digits `(x₁, y₁, z₁)` and then specialized to canonical Type B
inputs.

## Main declarations

* `Papers.arxiv_1602_06208.algIVStepInit`, `Papers.arxiv_1602_06208.algIVXInit`,
  `Papers.arxiv_1602_06208.algIVYInit`, `Papers.arxiv_1602_06208.algIVZInit`,
  `Papers.arxiv_1602_06208.algIVCInit`: parameterized `1`-indexed step-by-step digit and carry
  sequences for Algorithm IV from initial digits `(x₁, y₁, z₁)`.
* `Papers.arxiv_1602_06208.algIVStep`, `Papers.arxiv_1602_06208.algIVX`,
  `Papers.arxiv_1602_06208.algIVY`, `Papers.arxiv_1602_06208.algIVZ`,
  `Papers.arxiv_1602_06208.algIVC`: canonical Type B step sequences specialized to
  `(initX1 g n, initY1 g n, initZ1 g n)`.
* `Papers.arxiv_1602_06208.algIVCInit_spec`, `Papers.arxiv_1602_06208.algIVC_spec`,
  `Papers.arxiv_1602_06208.algIV_typeB_init_top`,
  `Papers.arxiv_1602_06208.algIVXInit_ge_one_of_z_lt`,
  `Papers.arxiv_1602_06208.algIVXInit_m_sub_two_pos_of_y_eq_zero`,
  `Papers.arxiv_1602_06208.algIVYInit_m_sub_one_ne_zero_of_x_eq_zero`,
  `Papers.arxiv_1602_06208.algIVZInit_m_sub_two_eq_of_x_zero_y_one`,
  `Papers.arxiv_1602_06208.algIV_iv3_invariants`,
  `Papers.arxiv_1602_06208.algIV_iv4_iii_a_x_pos`,
  `Papers.arxiv_1602_06208.algIV_iv5_invariants`,
  `Papers.arxiv_1602_06208.algIV_iv6_invariants`: carry bounds, column equations, and central
  positivity/non-saturation lemmas for Adjustments IV.1–IV.6.

## Source correspondence

* Section 3.3, Steps 1–`m - 1`: `algIVStepInit`–`algIVC` and step expansion lemmas.
* Section 3.3, carry bounds, step identities, and structural invariants for Adjustments IV.1–IV.6:
  `algIVXInit_lt`–`algIVC_spec`.
-/

@[expose] public section

namespace Papers.arxiv_1602_06208
/-! ### Parameterized and Canonical Step Sequences (`m ≥ 4`) -/

/-- Parameterized `1`-indexed step state `(x_i, y_i, z_i, c_i)` of Algorithm IV for base `g`,
target `n`, half-length `m`, and initial digits `(x₁, y₁, z₁)`. For `i = 0` this returns
`(0, 0, 0, 0)`; for `i = 1` Step 1; for `i = 2` Step 2; for `3 ≤ i ≤ m - 2` Step `i`; and for
`i ≥ m - 1` Step `m - 1`. -/
def algIVStepInit (g n m x₁ y₁ z₁ : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | 1 => (x₁, y₁, z₁, (1 + y₁ + z₁) / g)
  | 2 =>
    let s1 := algIVStepInit g n m x₁ y₁ z₁ 1
    let y1 := s1.2.1
    let z1 := s1.2.2.1
    let c1 := s1.2.2.2
    let x2 :=
      if z1 + 1 ≤ digit g n (2 * m - 4) then
        modDigit g ((digit g n (2 * m - 3) : ℤ) - (y1 : ℤ))
      else
        modDigit g ((digit g n (2 * m - 3) : ℤ) - (y1 : ℤ) - 1)
    let y2 := modDigit g ((digit g n (2 * m - 4) : ℤ) - (z1 : ℤ) - 1)
    let z2 := modDigit g ((digit g n 1 : ℤ) - (x₁ : ℤ) - (y2 : ℤ) - (c1 : ℤ))
    let c2 := (x₁ + y2 + z2 + c1 - digit g n 1) / g
    (x2, y2, z2, c2)
  | k + 3 =>
    let prev := algIVStepInit g n m x₁ y₁ z₁ (k + 2)
    let x_prev := prev.1
    let z_prev := prev.2.2.1
    let c_prev := prev.2.2.2
    if k + 3 ≤ m - 2 then
      let i := k + 3
      let xi := if z_prev + 1 ≤ digit g n (2 * m - i - 2) then 1 else 0
      let yi := modDigit g ((digit g n (2 * m - i - 2) : ℤ) - (z_prev : ℤ) - 1)
      let zi := modDigit g ((digit g n (i - 1) : ℤ) - (x_prev : ℤ) - (yi : ℤ) - (c_prev : ℤ))
      let ci := (x_prev + yi + zi + c_prev - digit g n (i - 1)) / g
      (xi, yi, zi, ci)
    else
      let xm1 := if z_prev + 1 ≤ digit g n (m - 1) then 1 else 0
      let ym1 := modDigit g ((digit g n (m - 1) : ℤ) - (z_prev : ℤ) - 1)
      let zm1 := modDigit g ((digit g n (m - 2) : ℤ) - (x_prev : ℤ) - (ym1 : ℤ) - (c_prev : ℤ))
      let cm1 := (x_prev + ym1 + zm1 + c_prev - digit g n (m - 2)) / g
      (xm1, ym1, zm1, cm1)

/-- Parameterized `1`-indexed digit sequence `x_i` (`1 ≤ i ≤ m - 1`) of `p₁` in Algorithm IV. -/
def algIVXInit (g n m x₁ y₁ z₁ i : ℕ) : ℕ := (algIVStepInit g n m x₁ y₁ z₁ i).1

/-- Parameterized `1`-indexed digit sequence `y_i` (`1 ≤ i ≤ m - 1`) of `p₂` in Algorithm IV. -/
def algIVYInit (g n m x₁ y₁ z₁ i : ℕ) : ℕ := (algIVStepInit g n m x₁ y₁ z₁ i).2.1

/-- Parameterized `1`-indexed digit sequence `z_i` (`1 ≤ i ≤ m - 1`) of `p₃` in Algorithm IV. -/
def algIVZInit (g n m x₁ y₁ z₁ i : ℕ) : ℕ := (algIVStepInit g n m x₁ y₁ z₁ i).2.2.1

/-- Parameterized `1`-indexed carry sequence `c_i` (`1 ≤ i ≤ m - 1`) from column `i - 1` into
column `i` in Algorithm IV. -/
def algIVCInit (g n m x₁ y₁ z₁ i : ℕ) : ℕ := (algIVStepInit g n m x₁ y₁ z₁ i).2.2.2

/-- Canonical `1`-indexed step state `(x_i, y_i, z_i, c_i)` of Algorithm IV initialized with
`(initX1 g n, initY1 g n, initZ1 g n)`. -/
def algIVStep (g n m i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  algIVStepInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i

/-- Canonical `1`-indexed digit sequence `x_i` (`1 ≤ i ≤ m - 1`) of the temporary palindrome `p₁`
in Algorithm IV. -/
def algIVX (g n m i : ℕ) : ℕ :=
  algIVXInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i

/-- Canonical `1`-indexed digit sequence `y_i` (`1 ≤ i ≤ m - 1`) of the temporary palindrome `p₂`
in Algorithm IV. -/
def algIVY (g n m i : ℕ) : ℕ :=
  algIVYInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i

/-- Canonical `1`-indexed digit sequence `z_i` (`1 ≤ i ≤ m - 1`) of the temporary palindrome `p₃`
in Algorithm IV. -/
def algIVZ (g n m i : ℕ) : ℕ :=
  algIVZInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i

/-- Canonical `1`-indexed carry sequence `c_i` (`1 ≤ i ≤ m - 1`) from column `i - 1` into column `i`
in Algorithm IV. -/
def algIVC (g n m i : ℕ) : ℕ :=
  algIVCInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i

/-- Definitional expansion of `algIVXInit`. -/
theorem algIVXInit_def (g n m x₁ y₁ z₁ i : ℕ) :
    algIVXInit g n m x₁ y₁ z₁ i = (algIVStepInit g n m x₁ y₁ z₁ i).1 := by rfl
/-- Definitional expansion of `algIVYInit`. -/
theorem algIVYInit_def (g n m x₁ y₁ z₁ i : ℕ) :
    algIVYInit g n m x₁ y₁ z₁ i = (algIVStepInit g n m x₁ y₁ z₁ i).2.1 := by rfl
/-- Definitional expansion of `algIVZInit`. -/
theorem algIVZInit_def (g n m x₁ y₁ z₁ i : ℕ) :
    algIVZInit g n m x₁ y₁ z₁ i = (algIVStepInit g n m x₁ y₁ z₁ i).2.2.1 := by rfl
/-- Definitional expansion of `algIVCInit`. -/
theorem algIVCInit_def (g n m x₁ y₁ z₁ i : ℕ) :
    algIVCInit g n m x₁ y₁ z₁ i = (algIVStepInit g n m x₁ y₁ z₁ i).2.2.2 := by rfl
/-- Definitional expansion of `algIVStep`. -/
theorem algIVStep_def (g n m i : ℕ) :
    algIVStep g n m i = algIVStepInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i := by rfl
/-- Definitional expansion of `algIVX`. -/
theorem algIVX_def (g n m i : ℕ) :
    algIVX g n m i = algIVXInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i := by rfl
/-- Definitional expansion of `algIVY`. -/
theorem algIVY_def (g n m i : ℕ) :
    algIVY g n m i = algIVYInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i := by rfl
/-- Definitional expansion of `algIVZ`. -/
theorem algIVZ_def (g n m i : ℕ) :
    algIVZ g n m i = algIVZInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i := by rfl
/-- Definitional expansion of `algIVC`. -/
theorem algIVC_def (g n m i : ℕ) :
    algIVC g n m i = algIVCInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i := by rfl

@[simp] theorem algIVXInit_zero (g n m x₁ y₁ z₁ : ℕ) : algIVXInit g n m x₁ y₁ z₁ 0 = 0 := by rfl
@[simp] theorem algIVYInit_zero (g n m x₁ y₁ z₁ : ℕ) : algIVYInit g n m x₁ y₁ z₁ 0 = 0 := by rfl
@[simp] theorem algIVZInit_zero (g n m x₁ y₁ z₁ : ℕ) : algIVZInit g n m x₁ y₁ z₁ 0 = 0 := by rfl
@[simp] theorem algIVCInit_zero (g n m x₁ y₁ z₁ : ℕ) : algIVCInit g n m x₁ y₁ z₁ 0 = 0 := by rfl
@[simp] theorem algIVXInit_one (g n m x₁ y₁ z₁ : ℕ) : algIVXInit g n m x₁ y₁ z₁ 1 = x₁ := by rfl
@[simp] theorem algIVYInit_one (g n m x₁ y₁ z₁ : ℕ) : algIVYInit g n m x₁ y₁ z₁ 1 = y₁ := by rfl
@[simp] theorem algIVZInit_one (g n m x₁ y₁ z₁ : ℕ) : algIVZInit g n m x₁ y₁ z₁ 1 = z₁ := by rfl
@[simp] theorem algIVCInit_one (g n m x₁ y₁ z₁ : ℕ) :
    algIVCInit g n m x₁ y₁ z₁ 1 = (1 + y₁ + z₁) / g := by rfl

/-- Step 2 formula for `x₂` in parameterized Algorithm IV. -/
theorem algIVXInit_two (g n m x₁ y₁ z₁ : ℕ) :
    algIVXInit g n m x₁ y₁ z₁ 2 =
      if z₁ + 1 ≤ digit g n (2 * m - 4) then modDigit g ((digit g n (2 * m - 3) : ℤ) - (y₁ : ℤ))
      else modDigit g ((digit g n (2 * m - 3) : ℤ) - (y₁ : ℤ) - 1) := by rfl

/-- Step 2 formula for `y₂` in parameterized Algorithm IV. -/
theorem algIVYInit_two (g n m x₁ y₁ z₁ : ℕ) :
    algIVYInit g n m x₁ y₁ z₁ 2 = modDigit g ((digit g n (2 * m - 4) : ℤ) - (z₁ : ℤ) - 1) := by rfl

/-- Step 2 formula for `z₂` in parameterized Algorithm IV. -/
theorem algIVZInit_two (g n m x₁ y₁ z₁ : ℕ) :
    algIVZInit g n m x₁ y₁ z₁ 2 =
      modDigit g ((digit g n 1 : ℤ) - (x₁ : ℤ) - (algIVYInit g n m x₁ y₁ z₁ 2 : ℤ) -
        (algIVCInit g n m x₁ y₁ z₁ 1 : ℤ)) := by rfl

/-- Step 2 formula for `c₂` in parameterized Algorithm IV. -/
theorem algIVCInit_two (g n m x₁ y₁ z₁ : ℕ) :
    algIVCInit g n m x₁ y₁ z₁ 2 =
      (x₁ + algIVYInit g n m x₁ y₁ z₁ 2 + algIVZInit g n m x₁ y₁ z₁ 2 +
        algIVCInit g n m x₁ y₁ z₁ 1 - digit g n 1) / g := by rfl

/-- Uniform Step `i` (`3 ≤ i ≤ m - 1`) formula for `x_i` in parameterized Algorithm IV. -/
theorem algIVXInit_of_ge_three_le {g n m x₁ y₁ z₁ i : ℕ} (hi3 : 3 ≤ i) (him : i ≤ m - 1) :
    algIVXInit g n m x₁ y₁ z₁ i =
      if algIVZInit g n m x₁ y₁ z₁ (i - 1) + 1 ≤ digit g n (2 * m - i - 2) then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  rw [show k + 3 - 1 = k + 2 by omega]
  by_cases hle : k + 3 ≤ m - 2
  · simp [algIVXInit, algIVZInit, algIVStepInit, hle]
  · have hidx : 2 * m - (k + 3) - 2 = m - 1 := by omega
    rw [hidx]; simp [algIVXInit, algIVZInit, algIVStepInit, hle]

/-- Uniform Step `i` (`2 ≤ i ≤ m - 1`) formula for `y_i` in parameterized Algorithm IV. -/
theorem algIVYInit_of_ge_two_le {g n m x₁ y₁ z₁ i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    algIVYInit g n m x₁ y₁ z₁ i =
      modDigit g ((digit g n (2 * m - i - 2) : ℤ) -
        (algIVZInit g n m x₁ y₁ z₁ (i - 1) : ℤ) - 1) := by
  rcases eq_or_lt_of_le hi2 with rfl | hi3
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hi3)
    rw [show k + 3 - 1 = k + 2 by omega]
    by_cases hle : k + 3 ≤ m - 2
    · simp [algIVYInit, algIVZInit, algIVStepInit, hle]
    · have hidx : 2 * m - (k + 3) - 2 = m - 1 := by omega
      rw [hidx]; simp [algIVYInit, algIVZInit, algIVStepInit, hle]

/-- Uniform Step `i` (`2 ≤ i ≤ m - 1`) formula for `z_i` in parameterized Algorithm IV. -/
theorem algIVZInit_of_ge_two_le {g n m x₁ y₁ z₁ i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    algIVZInit g n m x₁ y₁ z₁ i =
      modDigit g ((digit g n (i - 1) : ℤ) - (algIVXInit g n m x₁ y₁ z₁ (i - 1) : ℤ) -
        (algIVYInit g n m x₁ y₁ z₁ i : ℤ) - (algIVCInit g n m x₁ y₁ z₁ (i - 1) : ℤ)) := by
  rcases eq_or_lt_of_le hi2 with rfl | hi3
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hi3)
    rw [algIVYInit_of_ge_two_le (by omega) him, show k + 3 - 1 = k + 2 by omega]
    by_cases hle : k + 3 ≤ m - 2
    · simp [algIVZInit, algIVXInit, algIVCInit, algIVStepInit, hle]
    · have hk2 : m - 2 = k + 2 := by omega
      have hidx : 2 * m - (k + 3) - 2 = m - 1 := by omega
      rw [hidx]; simp [algIVZInit, algIVXInit, algIVCInit, algIVStepInit, hk2]

/-- Uniform Step `i` (`2 ≤ i ≤ m - 1`) formula for `c_i` in parameterized Algorithm IV. -/
theorem algIVCInit_of_ge_two_le {g n m x₁ y₁ z₁ i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    algIVCInit g n m x₁ y₁ z₁ i =
      (algIVXInit g n m x₁ y₁ z₁ (i - 1) + algIVYInit g n m x₁ y₁ z₁ i +
        algIVZInit g n m x₁ y₁ z₁ i + algIVCInit g n m x₁ y₁ z₁ (i - 1) -
          digit g n (i - 1)) / g := by
  rcases eq_or_lt_of_le hi2 with rfl | hi3
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hi3)
    rw [algIVYInit_of_ge_two_le (by omega) him, algIVZInit_of_ge_two_le (by omega) him,
      algIVYInit_of_ge_two_le (by omega) him, show k + 3 - 1 = k + 2 by omega]
    by_cases hle : k + 3 ≤ m - 2
    · simp [algIVCInit, algIVXInit, algIVZInit, algIVStepInit, hle]
    · have hk2 : m - 2 = k + 2 := by omega
      have hidx : 2 * m - (k + 3) - 2 = m - 1 := by omega
      rw [hidx]; simp [algIVCInit, algIVXInit, algIVZInit, algIVStepInit, hk2]

@[simp] theorem algIVX_zero (g n m : ℕ) : algIVX g n m 0 = 0 := by rfl
@[simp] theorem algIVY_zero (g n m : ℕ) : algIVY g n m 0 = 0 := by rfl
@[simp] theorem algIVZ_zero (g n m : ℕ) : algIVZ g n m 0 = 0 := by rfl
@[simp] theorem algIVC_zero (g n m : ℕ) : algIVC g n m 0 = 0 := by rfl
/-- Step 1 formula for `x₁` in canonical Algorithm IV. -/
@[simp] theorem algIVX_one (g n m : ℕ) : algIVX g n m 1 = initX1 g n := by rfl
/-- Step 1 formula for `y₁` in canonical Algorithm IV. -/
@[simp] theorem algIVY_one (g n m : ℕ) : algIVY g n m 1 = initY1 g n := by rfl
/-- Step 1 formula for `z₁` in canonical Algorithm IV. -/
@[simp] theorem algIVZ_one (g n m : ℕ) : algIVZ g n m 1 = initZ1 g n := by rfl
/-- Step 1 formula for `c₁` in canonical Algorithm IV. -/
@[simp] theorem algIVC_one (g n m : ℕ) : algIVC g n m 1 = (1 + initY1 g n + initZ1 g n) / g := by
  rfl

/-- Step 2 formula for `x₂` in canonical Algorithm IV. -/
theorem algIVX_two (g n m : ℕ) :
    algIVX g n m 2 =
      if initZ1 g n + 1 ≤ digit g n (2 * m - 4) then
        modDigit g ((digit g n (2 * m - 3) : ℤ) - (initY1 g n : ℤ))
      else modDigit g ((digit g n (2 * m - 3) : ℤ) - (initY1 g n : ℤ) - 1) := by rfl

/-- Step 2 formula for `y₂` in canonical Algorithm IV. -/
theorem algIVY_two (g n m : ℕ) :
    algIVY g n m 2 = modDigit g ((digit g n (2 * m - 4) : ℤ) - (initZ1 g n : ℤ) - 1) := by rfl

/-- Step 2 formula for `z₂` in canonical Algorithm IV. -/
theorem algIVZ_two (g n m : ℕ) :
    algIVZ g n m 2 =
      modDigit g ((digit g n 1 : ℤ) - (initX1 g n : ℤ) - (algIVY g n m 2 : ℤ) -
        (algIVC g n m 1 : ℤ)) := by rfl

/-- Step 2 formula for `c₂` in canonical Algorithm IV. -/
theorem algIVC_two (g n m : ℕ) :
    algIVC g n m 2 =
      (initX1 g n + algIVY g n m 2 + algIVZ g n m 2 + algIVC g n m 1 - digit g n 1) / g := by rfl

/-- Step `i` (`3 ≤ i ≤ m - 1`) formula for `x_i` in canonical Algorithm IV. -/
theorem algIVX_of_ge_three_le {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i ≤ m - 1) :
    algIVX g n m i =
      if algIVZ g n m (i - 1) + 1 ≤ digit g n (2 * m - i - 2) then 1 else 0 :=
  algIVXInit_of_ge_three_le hi3 him

/-- Step `i` (`2 ≤ i ≤ m - 1`) formula for `y_i` in canonical Algorithm IV. -/
theorem algIVY_of_ge_two_le {g n m i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    algIVY g n m i =
      modDigit g ((digit g n (2 * m - i - 2) : ℤ) - (algIVZ g n m (i - 1) : ℤ) - 1) :=
  algIVYInit_of_ge_two_le hi2 him

/-- Step `i` (`2 ≤ i ≤ m - 1`) formula for `z_i` in canonical Algorithm IV. -/
theorem algIVZ_of_ge_two_le {g n m i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    algIVZ g n m i =
      modDigit g ((digit g n (i - 1) : ℤ) - (algIVX g n m (i - 1) : ℤ) -
        (algIVY g n m i : ℤ) - (algIVC g n m (i - 1) : ℤ)) :=
  algIVZInit_of_ge_two_le hi2 him

/-- Step `i` (`2 ≤ i ≤ m - 1`) formula for `c_i` in canonical Algorithm IV. -/
theorem algIVC_of_ge_two_le {g n m i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    algIVC g n m i =
      (algIVX g n m (i - 1) + algIVY g n m i + algIVZ g n m i + algIVC g n m (i - 1) -
        digit g n (i - 1)) / g :=
  algIVCInit_of_ge_two_le hi2 him

/-! ### Digit Bounds, Column Identities, and Central Adjustment Invariants -/

private lemma modDigit_step_eq {g d A : ℕ} (hg : 0 < g) (hd : d < g) :
    let z := modDigit g ((d : ℤ) - (A : ℤ))
    let c := (A + z - d) / g
    A + z = d + c * g ∧ (A + z) % g = d ∧ (A + z) / g = c := by
  dsimp only
  set z := modDigit g ((d : ℤ) - (A : ℤ))
  obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg).mp (rfl : z = z)
  have hk_le : k ≤ 0 := by
    by_contra hk_pos
    push Not at hk_pos
    have h1 : (g : ℤ) ≤ k * (g : ℤ) := by nlinarith
    linarith
  set q : ℕ := (-k).toNat
  have hq : k = -(q : ℤ) := by omega
  rw [hq] at hk
  have heqZ : (A : ℤ) + (z : ℤ) = (d : ℤ) + (q : ℤ) * (g : ℤ) := by linarith
  have heq : A + z = d + q * g := by exact_mod_cast heqZ
  have hsub : A + z - d = q * g := by omega
  have hc : (A + z - d) / g = q := by rw [hsub, Nat.mul_div_cancel _ hg]
  refine ⟨by rw [hc]; exact heq, ?_, ?_⟩
  · rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  · rw [hc, heq, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hd, Nat.zero_add]

private lemma y_step_identity {g d z_prev : ℕ} (hg : 0 < g) (hd : d < g) (hz : z_prev < g) :
    let b := if z_prev + 1 ≤ d then 0 else 1
    let y := modDigit g ((d : ℤ) - (z_prev : ℤ) - 1)
    y + z_prev + 1 = d + b * g := by
  dsimp only
  split_ifs with hle
  · have hy : modDigit g ((d : ℤ) - (z_prev : ℤ) - 1) = d - z_prev - 1 := by
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]
      omega
    rw [hy]
    omega
  · have hy : modDigit g ((d : ℤ) - (z_prev : ℤ) - 1) = g + d - z_prev - 1 :=
      (modDigit_eq_iff hg).mpr ⟨by omega, -1, by omega⟩
    rw [hy]
    omega

/-- Every `algIVXInit` digit (`1 ≤ i ≤ m - 1`) is strictly less than `g` whenever `2 ≤ g` and
`x₁ < g`. -/
theorem algIVXInit_lt {g n m x₁ y₁ z₁ i : ℕ} (hg : 2 ≤ g) (hx1_lt : x₁ < g)
    (hi1 : 1 ≤ i) (him : i ≤ m - 1) :
    algIVXInit g n m x₁ y₁ z₁ i < g := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simpa using hx1_lt
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · rw [algIVXInit_two]
      split_ifs <;> exact modDigit_lt (by omega) _
    · rw [algIVXInit_of_ge_three_le hi3 him]
      split_ifs <;> omega

/-- For `3 ≤ i ≤ m - 1`, `algIVXInit` lies in `{0, 1}`. -/
theorem algIVXInit_le_one_of_ge_three {g n m x₁ y₁ z₁ i : ℕ} (hi3 : 3 ≤ i) (him : i ≤ m - 1) :
    algIVXInit g n m x₁ y₁ z₁ i ≤ 1 := by
  rw [algIVXInit_of_ge_three_le hi3 him]
  split_ifs <;> omega

/-- Every `algIVXInit` digit (`1 ≤ i ≤ m - 1`) is at most `3` whenever `x₁ ≤ 2` and `x₂ ≤ 3`. -/
theorem algIVXInit_le_three {g n m x₁ y₁ z₁ i : ℕ} (hx1_le : x₁ ≤ 2)
    (hx2_le : algIVXInit g n m x₁ y₁ z₁ 2 ≤ 3) (hi1 : 1 ≤ i) (him : i ≤ m - 1) :
    algIVXInit g n m x₁ y₁ z₁ i ≤ 3 := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simpa using le_trans hx1_le (by decide)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · exact hx2_le
    · exact le_trans (algIVXInit_le_one_of_ge_three hi3 him) (by decide)

/-- Every `algIVYInit` digit (`1 ≤ i ≤ m - 1`) is strictly less than `g` whenever `0 < g` and
`y₁ < g`. -/
theorem algIVYInit_lt {g n m x₁ y₁ z₁ i : ℕ} (hg : 0 < g) (hy1_lt : y₁ < g)
    (hi1 : 1 ≤ i) (him : i ≤ m - 1) :
    algIVYInit g n m x₁ y₁ z₁ i < g := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simpa using hy1_lt
  · rw [algIVYInit_of_ge_two_le (Nat.succ_le_of_lt hi2) him]
    exact modDigit_lt hg _

/-- Every `algIVZInit` digit (`1 ≤ i ≤ m - 1`) is strictly less than `g` whenever `0 < g` and
`z₁ < g`. -/
theorem algIVZInit_lt {g n m x₁ y₁ z₁ i : ℕ} (hg : 0 < g) (hz1_lt : z₁ < g)
    (hi1 : 1 ≤ i) (him : i ≤ m - 1) :
    algIVZInit g n m x₁ y₁ z₁ i < g := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simpa using hz1_lt
  · rw [algIVZInit_of_ge_two_le (Nat.succ_le_of_lt hi2) him]
    exact modDigit_lt hg _

/-- Units-column carry `c₁ = (1 + y₁ + z₁) / g` is at most `1` whenever `y₁ < g` and `z₁ < g`. -/
theorem algIVCInit_one_le_one {g n m x₁ y₁ z₁ : ℕ} (hy1_lt : y₁ < g) (hz1_lt : z₁ < g) :
    algIVCInit g n m x₁ y₁ z₁ 1 ≤ 1 := by
  rw [algIVCInit_one]
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))

/-- Carry bounds (`c_i ≤ 2` for `i ≤ m - 1`) and exact column equations for parameterized
Algorithm IV (`2 ≤ g`, `x₁ < g`, `y₁ < g`, `z₁ < g`, `(1 + y₁ + z₁) % g = δ_0`). -/
theorem algIVCInit_spec {g n m x₁ y₁ z₁ : ℕ} (hg : 2 ≤ g) (hx1_lt : x₁ < g) (hy1_lt : y₁ < g)
    (hz1_lt : z₁ < g) (hcol0 : (1 + y₁ + z₁) % g = digit g n 0) :
    (∀ i ≤ m - 1, algIVCInit g n m x₁ y₁ z₁ i ≤ 2) ∧
      1 + y₁ + z₁ = digit g n 0 + algIVCInit g n m x₁ y₁ z₁ 1 * g ∧
      ∀ i, 2 ≤ i → i ≤ m - 1 →
        algIVXInit g n m x₁ y₁ z₁ (i - 1) + algIVYInit g n m x₁ y₁ z₁ i +
          algIVZInit g n m x₁ y₁ z₁ i + algIVCInit g n m x₁ y₁ z₁ (i - 1) =
            digit g n (i - 1) + algIVCInit g n m x₁ y₁ z₁ i * g := by
  have hg0 : 0 < g := by omega
  have hcol0_eq : 1 + y₁ + z₁ = digit g n 0 + algIVCInit g n m x₁ y₁ z₁ 1 * g := by
    have hdiv := (Nat.mod_add_div (1 + y₁ + z₁) g).symm
    rw [hcol0, mul_comm, ← algIVCInit_one g n m x₁ y₁ z₁] at hdiv
    exact hdiv
  have hstep : ∀ i, 2 ≤ i → i ≤ m - 1 →
      algIVCInit g n m x₁ y₁ z₁ (i - 1) ≤ 2 →
      algIVCInit g n m x₁ y₁ z₁ i ≤ 2 ∧
        algIVXInit g n m x₁ y₁ z₁ (i - 1) + algIVYInit g n m x₁ y₁ z₁ i +
          algIVZInit g n m x₁ y₁ z₁ i + algIVCInit g n m x₁ y₁ z₁ (i - 1) =
            digit g n (i - 1) + algIVCInit g n m x₁ y₁ z₁ i * g := by
    intro i hi2 him hc_prev
    have hx : algIVXInit g n m x₁ y₁ z₁ (i - 1) < g :=
      algIVXInit_lt hg hx1_lt (by omega) (by omega)
    have hy : algIVYInit g n m x₁ y₁ z₁ i < g := algIVYInit_lt hg0 hy1_lt (by omega) him
    have hz : algIVZInit g n m x₁ y₁ z₁ i < g := algIVZInit_lt hg0 hz1_lt (by omega) him
    have hd : digit g n (i - 1) < g := digit_lt hg0 n (i - 1)
    have hms := modDigit_step_eq hg0 hd
      (A := algIVXInit g n m x₁ y₁ z₁ (i - 1) + algIVYInit g n m x₁ y₁ z₁ i +
        algIVCInit g n m x₁ y₁ z₁ (i - 1))
    dsimp only at hms
    have hz_eq : algIVZInit g n m x₁ y₁ z₁ i = modDigit g ((digit g n (i - 1) : ℤ) -
        ((algIVXInit g n m x₁ y₁ z₁ (i - 1) + algIVYInit g n m x₁ y₁ z₁ i +
          algIVCInit g n m x₁ y₁ z₁ (i - 1) : ℕ) : ℤ)) := by
      rw [algIVZInit_of_ge_two_le hi2 him]; push_cast; ring_nf
    have hc_eq : algIVCInit g n m x₁ y₁ z₁ i =
        (algIVXInit g n m x₁ y₁ z₁ (i - 1) + algIVYInit g n m x₁ y₁ z₁ i +
          algIVCInit g n m x₁ y₁ z₁ (i - 1) + algIVZInit g n m x₁ y₁ z₁ i -
            digit g n (i - 1)) / g := by
      rw [algIVCInit_of_ge_two_le hi2 him]; ring_nf
    rw [← hz_eq] at hms
    rw [← hc_eq] at hms
    refine ⟨?_, by linarith [hms.1]⟩
    rw [← hms.2.2]
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have hbound : ∀ i ≤ m - 1, algIVCInit g n m x₁ y₁ z₁ i ≤ 2 := by
    intro i hi
    induction i with
    | zero => simp
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · exact le_trans (algIVCInit_one_le_one hy1_lt hz1_lt) (by decide)
      · exact (hstep (k + 1) (by omega) hi (ih (by omega))).1
  exact ⟨hbound, hcol0_eq, fun i hi2 him ↦ (hstep i hi2 him (hbound (i - 1) (by omega))).2⟩

/-- Exact Step `i` (`2 ≤ i ≤ m - 1`) relation between `y_i` and `z_{i-1}` against
`δ_{2 * m - i - 2}` (`0 < g`, `z₁ < g`). -/
theorem algIVYInit_step_eq {g n m x₁ y₁ z₁ i : ℕ} (hg : 0 < g) (hz1_lt : z₁ < g)
    (hi2 : 2 ≤ i) (him : i ≤ m - 1) :
    algIVYInit g n m x₁ y₁ z₁ i + algIVZInit g n m x₁ y₁ z₁ (i - 1) + 1 =
      digit g n (2 * m - i - 2) +
        (if algIVZInit g n m x₁ y₁ z₁ (i - 1) + 1 ≤ digit g n (2 * m - i - 2) then 0 else 1) *
          g := by
  rw [algIVYInit_of_ge_two_le hi2 him]
  exact y_step_identity hg (digit_lt hg n (2 * m - i - 2))
    (algIVZInit_lt hg hz1_lt (by omega) (by omega))

/-- At `i = m - 1` (`4 ≤ m`), `y_{m-1} + z_{m-2} + 1 = δ_{m-1} + (1 - x_{m-1}) * g`. -/
theorem algIVYInit_m_sub_one_eq {g n m x₁ y₁ z₁ : ℕ} (hg : 0 < g) (hm : 4 ≤ m) (hz1_lt : z₁ < g) :
    algIVYInit g n m x₁ y₁ z₁ (m - 1) + algIVZInit g n m x₁ y₁ z₁ (m - 2) + 1 =
      digit g n (m - 1) + (1 - algIVXInit g n m x₁ y₁ z₁ (m - 1)) * g := by
  have hy := algIVYInit_step_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
    (i := m - 1) hg hz1_lt (by omega) le_rfl
  have h1 : m - 1 - 1 = m - 2 := by omega
  have h2 : 2 * m - (m - 1) - 2 = m - 1 := by omega
  rw [h1, h2] at hy
  have hx := algIVXInit_of_ge_three_le (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁)
    (z₁ := z₁) (i := m - 1) (by omega) le_rfl
  rw [h1, h2] at hx
  rw [hy, hx]
  split_ifs <;> simp

/-- At `i = m - 2` (`4 ≤ m`, including `m = 4`),
`y_{m-2} + z_{m-3} + 1 = δ_m + (if z_{m-3} + 1 ≤ δ_m then 0 else 1) * g`. -/
theorem algIVYInit_m_sub_two_eq {g n m x₁ y₁ z₁ : ℕ} (hg : 0 < g) (hm : 4 ≤ m) (hz1_lt : z₁ < g) :
    algIVYInit g n m x₁ y₁ z₁ (m - 2) + algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 =
      digit g n m +
        (if algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 ≤ digit g n m then 0 else 1) * g := by
  have hy := algIVYInit_step_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
    (i := m - 2) hg hz1_lt (by omega) (by omega)
  have h1 : m - 2 - 1 = m - 3 := by omega
  have h2 : 2 * m - (m - 2) - 2 = m := by omega
  simpa [h1, h2] using hy

/-- Whenever `y₁ < g` and `y₁ ≠ δ_{2 * m - 3}`, if `z_{m-3} + 1 ≤ δ_m` then `1 ≤ x_{m-2}` for
every `m ≥ 4` (including `m = 4`, where `x_2 = D(δ_5 - y_1)`). -/
theorem algIVXInit_ge_one_of_z_lt {g n m x₁ y₁ z₁ : ℕ} (hg : 0 < g) (hm : 4 ≤ m)
    (hy1_lt : y₁ < g) (hy1_ne : y₁ ≠ digit g n (2 * m - 3))
    (hz_lt : algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 ≤ digit g n m) :
    1 ≤ algIVXInit g n m x₁ y₁ z₁ (m - 2) := by
  rcases eq_or_lt_of_le hm with rfl | hm5
  · simp only [show 4 - 3 = 1 by decide, show 4 - 2 = 2 by decide, algIVZInit_one] at hz_lt ⊢
    rw [algIVXInit_two, show 2 * 4 - 4 = 4 by decide, ite_eq_left_iff.mpr (fun h ↦ absurd hz_lt h)]
    by_contra h0
    have hzero : modDigit g ((digit g n (2 * 4 - 3) : ℤ) - (y₁ : ℤ)) = 0 := by omega
    obtain ⟨_, k, hk⟩ := (modDigit_eq_iff hg).mp hzero
    have hd_lt : digit g n (2 * 4 - 3) < g := digit_lt hg n (2 * 4 - 3)
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hneg | hpos
      · have : k * (g : ℤ) ≤ -(g : ℤ) := by nlinarith
        omega
      · have : (g : ℤ) ≤ k * (g : ℤ) := by nlinarith
        omega
    rw [hk0] at hk
    exact hy1_ne (by omega)
  · rw [algIVXInit_of_ge_three_le (by omega) (by omega),
      show m - 2 - 1 = m - 3 by omega, show 2 * m - (m - 2) - 2 = m by omega,
      ite_eq_left_iff.mpr (fun h ↦ absurd hz_lt h)]

/-- Whenever `δ_m ≠ 0`, `y_{m-2} = 0`, `y₁ < g`, `z₁ < g`, and `y₁ ≠ δ_{2 * m - 3}`, we have
`z_{m-3} + 1 = δ_m` and `1 ≤ x_{m-2}` (used across Adjustments IV.2.iii, IV.3, IV.4.ii.b, and
IV.5.v, including `m = 4`). -/
theorem algIVXInit_m_sub_two_pos_of_y_eq_zero {g n m x₁ y₁ z₁ : ℕ} (hg : 0 < g) (hm : 4 ≤ m)
    (hy1_lt : y₁ < g) (hz1_lt : z₁ < g) (hy1_ne : y₁ ≠ digit g n (2 * m - 3))
    (hdm : digit g n m ≠ 0) (hy_zero : algIVYInit g n m x₁ y₁ z₁ (m - 2) = 0) :
    algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 = digit g n m ∧
      1 ≤ algIVXInit g n m x₁ y₁ z₁ (m - 2) := by
  have hyeq := algIVYInit_m_sub_two_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
    hg hm hz1_lt
  rw [hy_zero, zero_add] at hyeq
  have hz_lt_g : algIVZInit g n m x₁ y₁ z₁ (m - 3) < g :=
    algIVZInit_lt hg hz1_lt (by omega) (by omega)
  have hle : algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 ≤ digit g n m := by
    by_contra hgt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt), one_mul] at hyeq
    omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), zero_mul, add_zero] at hyeq
  exact ⟨hyeq, algIVXInit_ge_one_of_z_lt hg hm hy1_lt hy1_ne hle⟩

/-- In Adjustments IV.2 and IV.4 (`x_{m-1} = 0` with `δ_{m-1} ≠ 0`), `y_{m-1} ≠ 0`. -/
theorem algIVYInit_m_sub_one_ne_zero_of_x_eq_zero {g n m x₁ y₁ z₁ : ℕ} (hg : 0 < g) (hm : 4 ≤ m)
    (hz1_lt : z₁ < g) (hdm1 : digit g n (m - 1) ≠ 0)
    (hx_zero : algIVXInit g n m x₁ y₁ z₁ (m - 1) = 0) :
    algIVYInit g n m x₁ y₁ z₁ (m - 1) ≠ 0 := by
  intro hy0
  have hyeq := algIVYInit_m_sub_one_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
    hg hm hz1_lt
  have hz_lt : algIVZInit g n m x₁ y₁ z₁ (m - 2) < g :=
    algIVZInit_lt hg hz1_lt (by omega) (by omega)
  rw [hy0, hx_zero] at hyeq
  omega

/-- In Adjustment IV.2.ii.c (and ruling out `y_{m-1} = 1` in IV.4.ii when `z_{m-2} ≠ g - 1`),
`x_{m-1} = 0`, `δ_{m-1} ≠ 0`, and `y_{m-1} = 1` force `z_{m-2} = g - 1` and `δ_{m-1} = 1`. -/
theorem algIVZInit_m_sub_two_eq_of_x_zero_y_one {g n m x₁ y₁ z₁ : ℕ} (hg : 0 < g) (hm : 4 ≤ m)
    (hz1_lt : z₁ < g) (hdm1 : digit g n (m - 1) ≠ 0)
    (hx_zero : algIVXInit g n m x₁ y₁ z₁ (m - 1) = 0)
    (hy_one : algIVYInit g n m x₁ y₁ z₁ (m - 1) = 1) :
    algIVZInit g n m x₁ y₁ z₁ (m - 2) = g - 1 ∧ digit g n (m - 1) = 1 := by
  have hyeq := algIVYInit_m_sub_one_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
    hg hm hz1_lt
  have hz_lt : algIVZInit g n m x₁ y₁ z₁ (m - 2) < g :=
    algIVZInit_lt hg hz1_lt (by omega) (by omega)
  rw [hy_one, hx_zero] at hyeq
  omega

/-- Structural invariants for Adjustment IV.3 (`x_{m-1} = 0`, `c_{m-1} = 0`, `y_{m-1} = g - 1`,
`δ_m ≠ 0`): `x_{m-2} = 0`, `z_{m-1} = 0`, `c_{m-2} = 0`, `y_{m-2} ≠ 0`, and `z_{m-2} ≠ g - 1`. -/
theorem algIV_iv3_invariants {g n m x₁ y₁ z₁ : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hx1_lt : x₁ < g) (hy1_lt : y₁ < g) (hz1_lt : z₁ < g)
    (hcol0 : (1 + y₁ + z₁) % g = digit g n 0)
    (hy1_ne : y₁ ≠ digit g n (2 * m - 3)) (hdm : digit g n m ≠ 0)
    (hc_zero : algIVCInit g n m x₁ y₁ z₁ (m - 1) = 0)
    (hy_max : algIVYInit g n m x₁ y₁ z₁ (m - 1) = g - 1) :
    algIVXInit g n m x₁ y₁ z₁ (m - 2) = 0 ∧
      algIVZInit g n m x₁ y₁ z₁ (m - 1) = 0 ∧
      algIVCInit g n m x₁ y₁ z₁ (m - 2) = 0 ∧
      algIVYInit g n m x₁ y₁ z₁ (m - 2) ≠ 0 ∧
      algIVZInit g n m x₁ y₁ z₁ (m - 2) ≠ g - 1 := by
  have hg0 : 0 < g := by omega
  obtain ⟨_, _, hcols⟩ := algIVCInit_spec (g := g) (n := n) (m := m) (by omega) hx1_lt hy1_lt
    hz1_lt hcol0
  have hcm1 := hcols (m - 1) (by omega) le_rfl
  rw [show m - 1 - 1 = m - 2 by omega, hc_zero, hy_max] at hcm1
  have hd_m2 : digit g n (m - 2) < g := digit_lt hg0 n (m - 2)
  have hx_m2 : algIVXInit g n m x₁ y₁ z₁ (m - 2) = 0 := by omega
  have hz_m1 : algIVZInit g n m x₁ y₁ z₁ (m - 1) = 0 := by omega
  have hc_m2 : algIVCInit g n m x₁ y₁ z₁ (m - 2) = 0 := by omega
  have hy_m2_ne : algIVYInit g n m x₁ y₁ z₁ (m - 2) ≠ 0 := by
    intro hy0
    have hpos := (algIVXInit_m_sub_two_pos_of_y_eq_zero hg0 hm hy1_lt hz1_lt hy1_ne hdm hy0).2
    omega
  have hcm2 := hcols (m - 2) (by omega) (by omega)
  rw [show m - 2 - 1 = m - 3 by omega, hc_m2] at hcm2
  have hd_m3 : digit g n (m - 3) < g := digit_lt hg0 n (m - 3)
  exact ⟨hx_m2, hz_m1, hc_m2, hy_m2_ne, by omega⟩

/-- In Adjustment IV.4.iii.a (`c_{m-1} = 2` and `y_{m-1} ≤ g - 3`), `1 ≤ x_{m-2}`. -/
theorem algIV_iv4_iii_a_x_pos {g n m x₁ y₁ z₁ : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hx1_lt : x₁ < g) (hy1_lt : y₁ < g) (hz1_lt : z₁ < g)
    (hcol0 : (1 + y₁ + z₁) % g = digit g n 0)
    (hc_two : algIVCInit g n m x₁ y₁ z₁ (m - 1) = 2)
    (hy_le : algIVYInit g n m x₁ y₁ z₁ (m - 1) ≤ g - 3) :
    1 ≤ algIVXInit g n m x₁ y₁ z₁ (m - 2) := by
  have hg0 : 0 < g := by omega
  obtain ⟨hc_le, _, hcols⟩ := algIVCInit_spec (g := g) (n := n) (m := m) (by omega) hx1_lt hy1_lt
    hz1_lt hcol0
  have hcm1 := hcols (m - 1) (by omega) le_rfl
  rw [show m - 1 - 1 = m - 2 by omega, hc_two] at hcm1
  have hz_lt : algIVZInit g n m x₁ y₁ z₁ (m - 1) < g :=
    algIVZInit_lt hg0 hz1_lt (by omega) le_rfl
  have hc_prev : algIVCInit g n m x₁ y₁ z₁ (m - 2) ≤ 2 := hc_le (m - 2) (by omega)
  omega

/-- In Adjustment IV.5 (`x_{m-1} = 1`), neither `z_{m-2}` nor `y_{m-1}` can equal `g - 1`. -/
theorem algIV_iv5_invariants {g n m x₁ y₁ z₁ : ℕ} (hg : 0 < g) (hm : 4 ≤ m) (hz1_lt : z₁ < g)
    (hx_one : algIVXInit g n m x₁ y₁ z₁ (m - 1) = 1) :
    algIVZInit g n m x₁ y₁ z₁ (m - 2) ≠ g - 1 ∧
      algIVYInit g n m x₁ y₁ z₁ (m - 1) ≠ g - 1 := by
  have hyeq := algIVYInit_m_sub_one_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
    hg hm hz1_lt
  rw [hx_one] at hyeq
  have hd_lt : digit g n (m - 1) < g := digit_lt hg n (m - 1)
  omega

/-- Structural invariants for Adjustment IV.6 (`x_{m-1} = 1` and `c_{m-1} = 2`): under the joint
initial-step bounds `x₁ ≤ 2`, `x₂ + b₂ ≤ 3`, and `x₁ + x₂ + b₂ ≤ 4` (satisfied by all Type B
configurations and by Algorithm V Case ii), `1 ≤ y_{m-1}` and `z_{m-1} = g - 1` for all `g ≥ 5`
and `m ≥ 4`. -/
theorem algIV_iv6_invariants {g n m x₁ y₁ z₁ : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hx1_le : x₁ ≤ 2) (hy1_lt : y₁ < g) (hz1_pos : 1 ≤ z₁) (hz1_lt : z₁ < g)
    (hcol0 : (1 + y₁ + z₁) % g = digit g n 0)
    (hx2_b2_le :
      algIVXInit g n m x₁ y₁ z₁ 2 + (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1) ≤ 3)
    (hx12_b2_le :
      x₁ + algIVXInit g n m x₁ y₁ z₁ 2 + (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1) ≤ 4)
    (hx_one : algIVXInit g n m x₁ y₁ z₁ (m - 1) = 1)
    (hc_two : algIVCInit g n m x₁ y₁ z₁ (m - 1) = 2) :
    1 ≤ algIVYInit g n m x₁ y₁ z₁ (m - 1) ∧
      algIVZInit g n m x₁ y₁ z₁ (m - 1) = g - 1 := by
  have hg0 : 0 < g := by omega
  obtain ⟨hc_le, _, hcols⟩ := algIVCInit_spec (g := g) (n := n) (m := m) (by omega)
    (show x₁ < g by omega) hy1_lt hz1_lt hcol0
  have hcm1 := hcols (m - 1) (by omega) le_rfl
  rw [show m - 1 - 1 = m - 2 by omega, hc_two] at hcm1
  have hx_m2_le3 : algIVXInit g n m x₁ y₁ z₁ (m - 2) ≤ 3 :=
    algIVXInit_le_three hx1_le (by omega) (by omega) (by omega)
  have hc_m2_le2 : algIVCInit g n m x₁ y₁ z₁ (m - 2) ≤ 2 := hc_le (m - 2) (by omega)
  have hz_m1_lt : algIVZInit g n m x₁ y₁ z₁ (m - 1) < g :=
    algIVZInit_lt hg0 hz1_lt (by omega) le_rfl
  have hyz_m1 : algIVYInit g n m x₁ y₁ z₁ (m - 1) + algIVZInit g n m x₁ y₁ z₁ (m - 2) + 1 =
      digit g n (m - 1) := by
    have h := algIVYInit_m_sub_one_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
      hg0 hm hz1_lt
    rw [hx_one] at h
    omega
  have hd_m1_lt : digit g n (m - 1) < g := digit_lt hg0 n (m - 1)
  have hy_pos : 1 ≤ algIVYInit g n m x₁ y₁ z₁ (m - 1) := by omega
  refine ⟨hy_pos, ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm5
  · have h42 : (4 - 2 : ℕ) = 2 := rfl
    have h41 : (4 - 1 : ℕ) = 3 := rfl
    rw [h41] at hcm1 hyz_m1 hz_m1_lt ⊢
    rw [h42] at hcm1 hc_m2_le2
    have hc1_le : algIVCInit g n 4 x₁ y₁ z₁ 1 ≤ 1 := algIVCInit_one_le_one hy1_lt hz1_lt
    have hc2_eq := hcols 2 le_rfl (by omega)
    rw [show (2 - 1 : ℕ) = 1 by decide, algIVXInit_one] at hc2_eq
    have hy2_eq := algIVYInit_step_eq (g := g) (n := n) (m := 4) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
      (i := 2) hg0 hz1_lt le_rfl (by omega)
    rw [show (2 - 1 : ℕ) = 1 by decide, show 2 * 4 - 2 - 2 = 4 by decide, algIVZInit_one] at hy2_eq
    rw [show 2 * 4 - 4 = 4 by decide] at hx2_b2_le hx12_b2_le
    have hd4_lt : digit g n 4 < g := digit_lt hg0 n 4
    have hd1_lt : digit g n 1 < g := digit_lt hg0 n 1
    have hd2_lt : digit g n 2 < g := digit_lt hg0 n 2
    have hd3_lt : digit g n 3 < g := digit_lt hg0 n 3
    have hy2_lt : algIVYInit g n 4 x₁ y₁ z₁ 2 < g :=
      algIVYInit_lt hg0 hy1_lt (by omega) (by omega)
    have hz2_lt : algIVZInit g n 4 x₁ y₁ z₁ 2 < g :=
      algIVZInit_lt hg0 hz1_lt (by omega) (by omega)
    set x2 := algIVXInit g n 4 x₁ y₁ z₁ 2
    set y2 := algIVYInit g n 4 x₁ y₁ z₁ 2
    set z2 := algIVZInit g n 4 x₁ y₁ z₁ 2
    set c1 := algIVCInit g n 4 x₁ y₁ z₁ 1
    set c2 := algIVCInit g n 4 x₁ y₁ z₁ 2
    set y3 := algIVYInit g n 4 x₁ y₁ z₁ 3
    set z3 := algIVZInit g n 4 x₁ y₁ z₁ 3
    by_contra hz3_ne
    have hz3_le : z3 ≤ g - 2 := by omega
    have hy3_le : y3 ≤ g - 2 := by omega
    split_ifs at hx2_b2_le hx12_b2_le hy2_eq with hb2
    · rw [Nat.zero_mul, Nat.add_zero] at hy2_eq
      have hy2_le : y2 ≤ g - 3 := by omega
      have hc2_le1 : c2 ≤ 1 := by
        by_contra hc2_ge
        have hc2_eq2 : c2 = 2 := by omega
        rw [hc2_eq2] at hc2_eq
        omega
      rcases (show c2 = 0 ∨ c2 = 1 by omega) with hc2_0 | hc2_1
      · omega
      · rw [hc2_1, Nat.one_mul] at hc2_eq
        omega
    · have hx2_le2 : x2 ≤ 2 := by omega
      have hc2_eq2 : c2 = 2 := by omega
      rw [hc2_eq2] at hc2_eq
      omega
  · have hx_le1 : algIVXInit g n m x₁ y₁ z₁ (m - 2) ≤ 1 :=
      algIVXInit_le_one_of_ge_three (by omega) (by omega)
    have hy_m1_lt : algIVYInit g n m x₁ y₁ z₁ (m - 1) < g :=
      algIVYInit_lt hg0 hy1_lt (by omega) le_rfl
    have hz_m2_lt : algIVZInit g n m x₁ y₁ z₁ (m - 2) < g :=
      algIVZInit_lt hg0 hz1_lt (by omega) (by omega)
    have hy_m1_le : algIVYInit g n m x₁ y₁ z₁ (m - 1) ≤ g - 2 := by omega
    by_contra hz_ne
    have hz_le : algIVZInit g n m x₁ y₁ z₁ (m - 1) ≤ g - 2 := by omega
    have hz_m2_zero : algIVZInit g n m x₁ y₁ z₁ (m - 2) = 0 := by omega
    have hc_m2_eq2 : algIVCInit g n m x₁ y₁ z₁ (m - 2) = 2 := by omega
    have hcm2 := hcols (m - 2) (by omega) (by omega)
    rw [show m - 2 - 1 = m - 3 by omega, hz_m2_zero, hc_m2_eq2] at hcm2
    have hx2_le3 : algIVXInit g n m x₁ y₁ z₁ 2 ≤ 3 := by
      split_ifs at hx2_b2_le <;> omega
    have hx_m3_le3 : algIVXInit g n m x₁ y₁ z₁ (m - 3) ≤ 3 :=
      algIVXInit_le_three hx1_le hx2_le3 (by omega) (by omega)
    have hy_m2_lt : algIVYInit g n m x₁ y₁ z₁ (m - 2) < g :=
      algIVYInit_lt hg0 hy1_lt (by omega) (by omega)
    have hc_m3_le2 : algIVCInit g n m x₁ y₁ z₁ (m - 3) ≤ 2 := hc_le (m - 3) (by omega)
    omega

/-- Unified initial and top-column package for canonical Type B inputs of even digit length `2 * m`
(`5 ≤ g`, `4 ≤ m`). -/
theorem algIV_typeB_init_top {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m) :
    let b₂ := if initZ1 g n + 1 ≤ digit g n (2 * m - 4) then 0 else 1
    initX1 g n ≤ 2 ∧
      (1 ≤ initY1 g n ∧ initY1 g n < g) ∧
      (1 ≤ initZ1 g n ∧ initZ1 g n < g) ∧
      (1 + initY1 g n + initZ1 g n) % g = digit g n 0 ∧
      digit g n (2 * m - 1) = 1 ∧
      n < g ^ (2 * m) ∧
      initY1 g n ≠ digit g n (2 * m - 3) ∧
      algIVX g n m 2 + b₂ ≤ 3 ∧
      initX1 g n + algIVX g n m 2 + b₂ ≤ 4 ∧
      (algIVX g n m 2 + initY1 g n + b₂) % g = digit g n (2 * m - 3) ∧
      initX1 g n + (algIVX g n m 2 + initY1 g n + b₂) / g = digit g n (2 * m - 2) := by
  have hg0 : 0 < g := by omega
  have hl3 : 3 ≤ (Nat.digits g n).length := by omega
  have hl4 : 4 ≤ (Nat.digits g n).length := by omega
  obtain ⟨hx1_le, hy1, hz1, hcol0, hdl1⟩ := typeB_init_valid hg hl3 hB
  rw [hlen] at hdl1
  obtain ⟨_, hn_lt⟩ := (Nat.length_digits_eq_iff (by omega) (by omega)).mp hlen
  set b₂ := if initZ1 g n + 1 ≤ digit g n (2 * m - 4) then 0 else 1
  have hb2_le : b₂ ≤ 1 := by dsimp [b₂]; split_ifs <;> omega
  have htop := typeB_top_columns (c := b₂) hg hl4 hB hb2_le
  dsimp only at htop ⊢
  have hx2_eq : algIVX g n m 2 =
      modDigit g ((digit g n ((Nat.digits g n).length - 3) : ℤ) - (initY1 g n : ℤ) - (b₂ : ℤ)) := by
    rw [hlen, algIVX_two]; dsimp [b₂]; split_ifs <;> simp
  rw [← hx2_eq, hlen] at htop
  have hextra : initY1 g n ≠ digit g n (2 * m - 3) ∧ algIVX g n m 2 + b₂ ≤ 3 ∧
      initX1 g n + algIVX g n m 2 + b₂ ≤ 4 := by
    have hspec := classifyType_spec hg hl3
    rw [initY1_def] at hx2_eq
    rw [initX1_def, initY1_def]
    dsimp only at hspec hx2_eq ⊢
    rw [hlen] at hspec hx2_eq ⊢
    have hdl3_lt : digit g n (2 * m - 3) < g := digit_lt hg0 n (2 * m - 3)
    have hdl2_lt : digit g n (2 * m - 2) < g := digit_lt hg0 n (2 * m - 2)
    cases hc : classifyType g n <;>
      first
      | (simp only [hc, PalindromeType.isTypeB_eq_not_isTypeA, PalindromeType.isTypeA_A1,
          PalindromeType.isTypeA_A2, PalindromeType.isTypeA_A3, PalindromeType.isTypeA_A4,
          PalindromeType.isTypeA_A5, PalindromeType.isTypeA_A6] at hB
         exact absurd hB (by decide))
      | (simp only [hc] at hspec hx2_eq ⊢)
    · -- B1: δ_{l-2} ≤ 2, δ_{l-3} ≥ 4, D(δ_0 - δ_{l-3}) ≠ 0
      obtain ⟨_, h2, h3, _⟩ := hspec
      have hx2_val : algIVX g n m 2 = 1 - b₂ := by
        rw [hx2_eq, Nat.cast_sub (by omega : 1 ≤ digit g n (2 * m - 3)),
          modDigit_of_nonneg_lt (by push_cast; omega) (by push_cast; omega)]
        push_cast; omega
      rw [hx2_val]
      refine ⟨by omega, by omega, by omega⟩
    · -- B2: δ_{l-2} ≤ 2, δ_{l-3} ≥ 3, D(δ_0 - δ_{l-3}) = 0
      obtain ⟨_, h2, h3, _⟩ := hspec
      have hx2_val : algIVX g n m 2 = 2 - b₂ := by
        rw [hx2_eq, Nat.cast_sub (by omega : 2 ≤ digit g n (2 * m - 3)),
          modDigit_of_nonneg_lt (by push_cast; omega) (by push_cast; omega)]
        push_cast; omega
      rw [hx2_val]
      refine ⟨by omega, by omega, by omega⟩
    · -- B3: δ_{l-2} ∈ {1, 2}, δ_{l-3} ≤ 1, δ_0 = 0
      obtain ⟨_, h2, h3, _⟩ := hspec
      have hx2_val : algIVX g n m 2 = digit g n (2 * m - 3) + 2 - b₂ := by
        rw [hx2_eq, Nat.cast_sub (by omega : 2 ≤ g)]
        exact (modDigit_eq_iff hg0).mpr ⟨by omega, -1, by push_cast; omega⟩
      rw [hx2_val]
      refine ⟨by omega, by omega, by omega⟩
    · -- B4: δ_{l-2} ∈ {1, 2}, δ_{l-3} ∈ {2, 3}, δ_0 = 0
      obtain ⟨_, h2, h3, _⟩ := hspec
      have hx2_val : algIVX g n m 2 = digit g n (2 * m - 3) - 1 - b₂ := by
        rw [hx2_eq, modDigit_of_nonneg_lt (by omega) (by omega)]; omega
      rw [hx2_val]
      refine ⟨by omega, by omega, by omega⟩
    · -- B5: δ_{l-2} ∈ {1, 2}, δ_{l-3} ≤ 2, δ_0 ≠ 0
      obtain ⟨_, h2, h3, _⟩ := hspec
      have hx2_val : algIVX g n m 2 = digit g n (2 * m - 3) + 1 - b₂ := by
        rw [hx2_eq, Nat.cast_sub (by omega : 1 ≤ g)]
        exact (modDigit_eq_iff hg0).mpr ⟨by omega, -1, by push_cast; omega⟩
      rw [hx2_val]
      refine ⟨by omega, by omega, by omega⟩
    · -- B6: δ_{l-2} ∈ {1, 2}, δ_{l-3} = 3, D(δ_0 - 3) ≠ 0
      obtain ⟨_, h2, h3, _⟩ := hspec
      have hx2_val : algIVX g n m 2 = 1 - b₂ := by
        rw [hx2_eq, h3, modDigit_of_nonneg_lt (by omega) (by omega)]; omega
      rw [hx2_val]
      refine ⟨by omega, by omega, by omega⟩
    · -- B7: δ_{l-2} ∈ {1, 2}, δ_{l-3} = 3, δ_0 = 3
      obtain ⟨_, h2, h3, _⟩ := hspec
      have hx2_val : algIVX g n m 2 = 2 - b₂ := by
        rw [hx2_eq, h3, modDigit_of_nonneg_lt (by omega) (by omega)]; omega
      rw [hx2_val]
      refine ⟨by omega, by omega, by omega⟩
  exact ⟨hx1_le, hy1, hz1, hcol0, hdl1, hn_lt, hextra.1, hextra.2.1, hextra.2.2, htop.2.1,
    htop.2.2⟩

/-- Carry bounds and column equations specialized to canonical Type B Algorithm IV (`5 ≤ g`,
`4 ≤ m`, `(Nat.digits g n).length = 2 * m`). -/
theorem algIVC_spec {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m) :
    (∀ i ≤ m - 1, algIVC g n m i ≤ 2) ∧
      1 + initY1 g n + initZ1 g n = digit g n 0 + algIVC g n m 1 * g ∧
      ∀ i, 2 ≤ i → i ≤ m - 1 →
        algIVX g n m (i - 1) + algIVY g n m i + algIVZ g n m i + algIVC g n m (i - 1) =
          digit g n (i - 1) + algIVC g n m i * g := by
  obtain ⟨hx1_le, hy1, hz1, hcol0, _⟩ := algIV_typeB_init_top hg hm hB hlen
  exact algIVCInit_spec (g := g) (n := n) (m := m) (by omega) (show initX1 g n < g by omega)
    hy1.2 hz1.2 hcol0


end Papers.arxiv_1602_06208
