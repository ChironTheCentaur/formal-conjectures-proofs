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
# Algorithm II: Temporary Configuration and Column Invariants

This module defines the `1`-indexed step-by-step digit and carry sequences (`algIIStep`,
`algIIX`, `algIIY`, `algIIZ`, `algIIC`) and temporary palindromes (`algIITempP1`, `algIITempP2`,
`algIITempP3`, `algIITempDelta`) of Algorithm II (`m ≥ 3`, Type A numbers in base `5 ≤ g`), and
proves Proposition 3.1 (digit matching on `0..m - 1`, central-column congruence mod `g`,
inductive upper-half propagation, and full-sum identity when `Δ_m = δ_m`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1602_06208.algIIStep`, `Papers.arxiv_1602_06208.algIIX`,
  `Papers.arxiv_1602_06208.algIIY`, `Papers.arxiv_1602_06208.algIIZ`,
  `Papers.arxiv_1602_06208.algIIC`: `1`-indexed step-by-step digit and carry sequences for
  Algorithm II (`m ≥ 3`).
* `Papers.arxiv_1602_06208.algIITempP1`, `Papers.arxiv_1602_06208.algIITempP2`,
  `Papers.arxiv_1602_06208.algIITempP3`, `Papers.arxiv_1602_06208.algIITempDelta`: temporary
  palindromes of lengths `2 * m`, `2 * m - 1`, `2 * m - 2` and positional digits `Δ_i` of their sum.
* `Papers.arxiv_1602_06208.algIIC_spec`: carry bound `c_i ≤ 2` and column carry-residue
  equations.
* `Papers.arxiv_1602_06208.algII_temp_digit_eq_of_lt`,
  `Papers.arxiv_1602_06208.algII_temp_carry_eq`,
  `Papers.arxiv_1602_06208.algII_temp_delta_m_mod`,
  `Papers.arxiv_1602_06208.algII_temp_digit_succ_eq`,
  `Papers.arxiv_1602_06208.algII_temp_sum_eq_of_digit_eq`: temporary-configuration digit matching
  on columns `0..m - 1`, inductive upper-half propagation on columns `m..2 * m - 1`, and full sum
  identity when `Δ_m = δ_m`.

## Source correspondence

* Section 3.1, Steps 1–`m` and temporary configuration: `algIIStep`, `algIIX`, `algIIY`, `algIIZ`,
  `algIIC`, `algIITempP1`, `algIITempP2`, `algIITempP3`, `algIITempDelta`.
* Section 3.1, Proposition 3.1 and corollary: `algII_temp_digit_eq_of_lt`,
  `algII_temp_carry_eq`, `algII_temp_delta_m_mod`, `algII_temp_digit_succ_eq`,
  `algII_temp_sum_eq_of_digit_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1602_06208
/-! ### Step-by-Step Digit and Carry Sequences (`m ≥ 3`) -/

/-- Recursive `1`-indexed state `(x_i, y_i, z_i, c_i)` of Algorithm II for base `g`, target `n`,
and half-length `m`. For `i = 0` this returns `(0, 0, 0, 0)`; for `i = 1` it computes Step 1; for
`i = 2` Step 2; for `3 ≤ i ≤ m - 1` Step `i`; and for `i ≥ m` Step `m` (with placeholder `z_m = 0`).
-/
def algIIStep (g n m : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | 1 =>
    let x1 : ℕ := initX1 g n
    let y1 : ℕ := initY1 g n
    let z1 : ℕ := initZ1 g n
    let c1 : ℕ := (x1 + y1 + z1) / g
    (x1, y1, z1, c1)
  | 2 =>
    let (_, y1, z1, c1) := algIIStep g n m 1
    let x2 : ℕ :=
      if z1 + 1 ≤ digit g n (2 * m - 3) then
        modDigit g ((digit g n (2 * m - 2) : ℤ) - (y1 : ℤ))
      else
        modDigit g ((digit g n (2 * m - 2) : ℤ) - (y1 : ℤ) - 1)
    let y2 : ℕ := modDigit g ((digit g n (2 * m - 3) : ℤ) - (z1 : ℤ) - 1)
    let z2 : ℕ := modDigit g ((digit g n 1 : ℤ) - (x2 : ℤ) - (y2 : ℤ) - (c1 : ℤ))
    let c2 : ℕ := (x2 + y2 + z2 + c1 - digit g n 1) / g
    (x2, y2, z2, c2)
  | k + 3 =>
    let (_, _, z_prev, c_prev) := algIIStep g n m (k + 2)
    if k + 3 < m then
      let i : ℕ := k + 3
      let xi : ℕ := if z_prev + 1 ≤ digit g n (2 * m - i - 1) then 1 else 0
      let yi : ℕ := modDigit g ((digit g n (2 * m - i - 1) : ℤ) - (z_prev : ℤ) - 1)
      let zi : ℕ := modDigit g ((digit g n (i - 1) : ℤ) - (xi : ℤ) - (yi : ℤ) - (c_prev : ℤ))
      let ci : ℕ := (xi + yi + zi + c_prev - digit g n (i - 1)) / g
      (xi, yi, zi, ci)
    else
      let xm : ℕ := 0
      let ym : ℕ := modDigit g ((digit g n (m - 1) : ℤ) - (z_prev : ℤ) - (c_prev : ℤ))
      let cm : ℕ := (xm + ym + z_prev + c_prev - digit g n (m - 1)) / g
      (xm, ym, 0, cm)

/-- `1`-indexed digit sequence `x_i` (`1 ≤ i ≤ m`) of the temporary palindrome `p₁` in
Algorithm II. -/
def algIIX (g n m i : ℕ) : ℕ := (algIIStep g n m i).1

/-- `1`-indexed digit sequence `y_i` (`1 ≤ i ≤ m`) of the temporary palindrome `p₂` in
Algorithm II. -/
def algIIY (g n m i : ℕ) : ℕ := (algIIStep g n m i).2.1

/-- `1`-indexed digit sequence `z_i` (`1 ≤ i ≤ m - 1`) of the temporary palindrome `p₃` in
Algorithm II. -/
def algIIZ (g n m i : ℕ) : ℕ := (algIIStep g n m i).2.2.1

/-- `1`-indexed carry sequence `c_i` (`1 ≤ i ≤ m`) from column `i - 1` into column `i` in
Algorithm II. -/
def algIIC (g n m i : ℕ) : ℕ := (algIIStep g n m i).2.2.2

/-- Definitional expansion of `algIIX`. -/
theorem algIIX_def (g n m i : ℕ) : algIIX g n m i = (algIIStep g n m i).1 := by rfl

/-- Definitional expansion of `algIIY`. -/
theorem algIIY_def (g n m i : ℕ) : algIIY g n m i = (algIIStep g n m i).2.1 := by rfl

/-- Definitional expansion of `algIIZ`. -/
theorem algIIZ_def (g n m i : ℕ) : algIIZ g n m i = (algIIStep g n m i).2.2.1 := by rfl

/-- Definitional expansion of `algIIC`. -/
theorem algIIC_def (g n m i : ℕ) : algIIC g n m i = (algIIStep g n m i).2.2.2 := by rfl

@[simp] theorem algIIX_zero (g n m : ℕ) : algIIX g n m 0 = 0 := by rfl
@[simp] theorem algIIY_zero (g n m : ℕ) : algIIY g n m 0 = 0 := by rfl
@[simp] theorem algIIZ_zero (g n m : ℕ) : algIIZ g n m 0 = 0 := by rfl
@[simp] theorem algIIC_zero (g n m : ℕ) : algIIC g n m 0 = 0 := by rfl

/-- Step 1 formula for `x₁` in Algorithm II. -/
@[simp] theorem algIIX_one (g n m : ℕ) : algIIX g n m 1 = initX1 g n := by rfl

/-- Step 1 formula for `y₁` in Algorithm II. -/
@[simp] theorem algIIY_one (g n m : ℕ) : algIIY g n m 1 = initY1 g n := by rfl

/-- Step 1 formula for `z₁` in Algorithm II. -/
@[simp] theorem algIIZ_one (g n m : ℕ) : algIIZ g n m 1 = initZ1 g n := by rfl

/-- Step 1 formula for `c₁` in Algorithm II. -/
@[simp]
theorem algIIC_one (g n m : ℕ) :
    algIIC g n m 1 = (initX1 g n + initY1 g n + initZ1 g n) / g := by rfl

/-- Step 2 formula for `x₂` in Algorithm II. -/
theorem algIIX_two (g n m : ℕ) :
    algIIX g n m 2 =
      if algIIZ g n m 1 + 1 ≤ digit g n (2 * m - 3) then
        modDigit g ((digit g n (2 * m - 2) : ℤ) - (algIIY g n m 1 : ℤ))
      else
        modDigit g ((digit g n (2 * m - 2) : ℤ) - (algIIY g n m 1 : ℤ) - 1) := by rfl

/-- Step 2 formula for `y₂` in Algorithm II. -/
theorem algIIY_two (g n m : ℕ) :
    algIIY g n m 2 = modDigit g ((digit g n (2 * m - 3) : ℤ) - (algIIZ g n m 1 : ℤ) - 1) := by rfl

/-- Step 2 formula for `z₂` in Algorithm II. -/
theorem algIIZ_two (g n m : ℕ) :
    algIIZ g n m 2 =
      modDigit g ((digit g n 1 : ℤ) - (algIIX g n m 2 : ℤ) - (algIIY g n m 2 : ℤ) -
        (algIIC g n m 1 : ℤ)) := by rfl

/-- Step 2 formula for `c₂` in Algorithm II. -/
theorem algIIC_two (g n m : ℕ) :
    algIIC g n m 2 =
      (algIIX g n m 2 + algIIY g n m 2 + algIIZ g n m 2 + algIIC g n m 1 - digit g n 1) / g := by
  rfl

/-- Step `i` (`3 ≤ i < m`) formula for `x_i` in Algorithm II. -/
theorem algIIX_of_ge_three_lt {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i < m) :
    algIIX g n m i =
      if algIIZ g n m (i - 1) + 1 ≤ digit g n (2 * m - i - 1) then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIIX, algIIZ, algIIStep, him]

/-- Step `i` (`3 ≤ i < m`) formula for `y_i` in Algorithm II. -/
theorem algIIY_of_ge_three_lt {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i < m) :
    algIIY g n m i =
      modDigit g ((digit g n (2 * m - i - 1) : ℤ) - (algIIZ g n m (i - 1) : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIIY, algIIZ, algIIStep, him]

/-- Step `i` (`3 ≤ i < m`) formula for `z_i` in Algorithm II. -/
theorem algIIZ_of_ge_three_lt {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i < m) :
    algIIZ g n m i =
      modDigit g ((digit g n (i - 1) : ℤ) - (algIIX g n m i : ℤ) - (algIIY g n m i : ℤ) -
        (algIIC g n m (i - 1) : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIIZ, algIIX, algIIY, algIIC, algIIStep, him]

/-- Step `i` (`3 ≤ i < m`) formula for `c_i` in Algorithm II. -/
theorem algIIC_of_ge_three_lt {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i < m) :
    algIIC g n m i =
      (algIIX g n m i + algIIY g n m i + algIIZ g n m i + algIIC g n m (i - 1) -
        digit g n (i - 1)) / g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIIC, algIIX, algIIY, algIIZ, algIIStep, him]

/-- Step `m` (`3 ≤ m`) formula for `x_m = 0` in Algorithm II. -/
theorem algIIX_m {g n m : ℕ} (hm : 3 ≤ m) : algIIX g n m m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [algIIX, algIIStep]

/-- Step `m` (`3 ≤ m`) formula for `y_m` in Algorithm II. -/
theorem algIIY_m {g n m : ℕ} (hm : 3 ≤ m) :
    algIIY g n m m =
      modDigit g ((digit g n (m - 1) : ℤ) - (algIIZ g n m (m - 1) : ℤ) -
        (algIIC g n m (m - 1) : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [algIIY, algIIZ, algIIC, algIIStep]

/-- Step `m` (`3 ≤ m`) formula for `c_m` in Algorithm II. -/
theorem algIIC_m {g n m : ℕ} (hm : 3 ≤ m) :
    algIIC g n m m =
      (algIIX g n m m + algIIY g n m m + algIIZ g n m (m - 1) + algIIC g n m (m - 1) -
        digit g n (m - 1)) / g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [algIIC, algIIX, algIIY, algIIZ, algIIStep]

/-! ### Temporary Palindromes and `Δ_i` Digits -/

/-- Temporary even-length (`2 * m`) palindrome `p₁` constructed after Step `m` of Algorithm II. -/
def algIITempP1 (g n m : ℕ) : ℕ :=
  mkEvenPalindrome g m (fun k ↦ algIIX g n m (k + 1))

/-- Temporary odd-length (`2 * m - 1`) palindrome `p₂` constructed after Step `m` of
Algorithm II. -/
def algIITempP2 (g n m : ℕ) : ℕ :=
  mkOddPalindrome g (m - 1) (fun k ↦ algIIY g n m (k + 1))

/-- Temporary even-length (`2 * m - 2`) palindrome `p₃` constructed after Step `m` of
Algorithm II. -/
def algIITempP3 (g n m : ℕ) : ℕ :=
  mkEvenPalindrome g (m - 1) (fun k ↦ algIIZ g n m (k + 1))

/-- Positional base-`g` digit `Δ_i` in column `i` of the temporary three-palindrome sum
`algIITempP1 g n m + algIITempP2 g n m + algIITempP3 g n m`. -/
def algIITempDelta (g n m i : ℕ) : ℕ :=
  digit g (algIITempP1 g n m + algIITempP2 g n m + algIITempP3 g n m) i

/-- Definitional expansion of `algIITempP1`. -/
theorem algIITempP1_def (g n m : ℕ) :
    algIITempP1 g n m = mkEvenPalindrome g m (fun k ↦ algIIX g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIITempP2`. -/
theorem algIITempP2_def (g n m : ℕ) :
    algIITempP2 g n m = mkOddPalindrome g (m - 1) (fun k ↦ algIIY g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIITempP3`. -/
theorem algIITempP3_def (g n m : ℕ) :
    algIITempP3 g n m = mkEvenPalindrome g (m - 1) (fun k ↦ algIIZ g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIITempDelta`. -/
theorem algIITempDelta_def (g n m i : ℕ) :
    algIITempDelta g n m i =
      digit g (algIITempP1 g n m + algIITempP2 g n m + algIITempP3 g n m) i := by rfl

/-! ### Internal Arithmetic, Digit Bounds, and Column Identities -/

lemma length_ge_of_assocP1Len {g n m : ℕ} (hm : 3 ≤ m) (hL : assocP1Len g n = 2 * m) :
    6 ≤ (Nat.digits g n).length := by
  have hle : assocP1Len g n ≤ (Nat.digits g n).length := by
    rw [assocP1Len_def]
    cases classifyType g n <;> simp
  omega

lemma algIIX_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (hi1 : 1 ≤ i) (him : i ≤ m) : algIIX g n m i < g := by
  have hl : 6 ≤ (Nat.digits g n).length := length_ge_of_assocP1Len hm hL
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact (typeA_init_valid hg (by omega) hA).1.2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · rw [algIIX_two]; split_ifs <;> exact modDigit_lt (by omega) _
    · rcases eq_or_lt_of_le him with rfl | hilt
      · rw [algIIX_m hm]; omega
      · rw [algIIX_of_ge_three_lt hi3 hilt]; split_ifs <;> omega

lemma algIIX_le_one_of_ge_three {g n m i : ℕ} (hm : 3 ≤ m)
    (hi3 : 3 ≤ i) (him : i ≤ m) : algIIX g n m i ≤ 1 := by
  rcases eq_or_lt_of_le him with rfl | hilt
  · rw [algIIX_m hm]; omega
  · rw [algIIX_of_ge_three_lt hi3 hilt]; split_ifs <;> omega

lemma algIIY_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (hi1 : 1 ≤ i) (him : i ≤ m) : algIIY g n m i < g := by
  have hl : 6 ≤ (Nat.digits g n).length := length_ge_of_assocP1Len hm hL
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact (typeA_init_valid hg (by omega) hA).2.1.2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · rw [algIIY_two]; exact modDigit_lt (by omega) _
    · rcases eq_or_lt_of_le him with rfl | hilt
      · rw [algIIY_m hm]; exact modDigit_lt (by omega) _
      · rw [algIIY_of_ge_three_lt hi3 hilt]; exact modDigit_lt (by omega) _

lemma algIIZ_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (hi1 : 1 ≤ i) (him : i ≤ m - 1) : algIIZ g n m i < g := by
  have hl : 6 ≤ (Nat.digits g n).length := length_ge_of_assocP1Len hm hL
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact (typeA_init_valid hg (by omega) hA).2.2.1.2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · rw [algIIZ_two]; exact modDigit_lt (by omega) _
    · rw [algIIZ_of_ge_three_lt hi3 (by omega)]; exact modDigit_lt (by omega) _

private lemma modDigit_step_eq {g d A : ℕ} (hg : 0 < g) (hd : d < g) :
    A + modDigit g ((d : ℤ) - (A : ℤ)) =
        d + (A + modDigit g ((d : ℤ) - (A : ℤ)) - d) / g * g ∧
      (A + modDigit g ((d : ℤ) - (A : ℤ))) % g = d ∧
      (A + modDigit g ((d : ℤ) - (A : ℤ))) / g =
        (A + modDigit g ((d : ℤ) - (A : ℤ)) - d) / g := by
  set z := modDigit g ((d : ℤ) - (A : ℤ))
  obtain ⟨hz_lt, k, hk⟩ := (modDigit_eq_iff hg).mp (rfl : z = z)
  have hk_le : k ≤ 0 := by
    by_contra hk_pos
    push Not at hk_pos
    have h1 : (g : ℤ) ≤ k * (g : ℤ) := by nlinarith
    linarith
  set q : ℕ := (-k).toNat
  have hq : k = -(q : ℤ) := by omega
  have heqZ : (A : ℤ) + (z : ℤ) = (d : ℤ) + (q : ℤ) * (g : ℤ) := by rw [hq] at hk; linarith
  have heq : A + z = d + q * g := by exact_mod_cast heqZ
  have hsub : A + z - d = q * g := by omega
  have hc : (A + z - d) / g = q := by rw [hsub, Nat.mul_div_cancel _ hg]
  refine ⟨by rw [hc]; exact heq, ?_, ?_⟩
  · rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  · rw [hc, heq, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hd, Nat.zero_add]

lemma y_step_identity {g d z_prev : ℕ} (hg : 0 < g) (hd : d < g) (hz : z_prev < g) :
    let b := if z_prev + 1 ≤ d then 0 else 1
    let y := modDigit g ((d : ℤ) - (z_prev : ℤ) - 1)
    y + z_prev + 1 = d + b * g := by
  dsimp only
  split_ifs with hle
  · have hy : modDigit g ((d : ℤ) - (z_prev : ℤ) - 1) = d - z_prev - 1 := by
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    rw [hy]; omega
  · have hy : modDigit g ((d : ℤ) - (z_prev : ℤ) - 1) = g + d - z_prev - 1 :=
      (modDigit_eq_iff hg).mpr ⟨by omega, -1, by omega⟩
    rw [hy]; omega

/-- Every carry `algIIC g n m i` (`i ≤ m`) lies in `{0, 1, 2}`, and column `i - 1`
(`1 ≤ i ≤ m - 1`) satisfies the exact carry-residue equation. -/
theorem algIIC_spec {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m) :
    (∀ i ≤ m, algIIC g n m i ≤ 2) ∧
      ∀ i, 1 ≤ i → i ≤ m - 1 →
        algIIX g n m i + algIIY g n m i + algIIZ g n m i + algIIC g n m (i - 1) =
          digit g n (i - 1) + algIIC g n m i * g := by
  have hg0 : 0 < g := by omega
  have hl : 6 ≤ (Nat.digits g n).length := length_ge_of_assocP1Len hm hL
  have hinit := typeA_init_valid hg (by omega) hA
  have hstep : ∀ i, 1 ≤ i → i ≤ m - 1 →
      algIIC g n m (i - 1) ≤ 2 →
      algIIC g n m i ≤ 2 ∧
        algIIX g n m i + algIIY g n m i + algIIZ g n m i + algIIC g n m (i - 1) =
          digit g n (i - 1) + algIIC g n m i * g := by
    intro i hi1 him hc_prev
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rw [algIIX_one, algIIY_one, algIIZ_one, algIIC_zero, algIIC_one, Nat.add_zero]
      have hmod := hinit.2.2.2
      have hdiv := (Nat.mod_add_div (initX1 g n + initY1 g n + initZ1 g n) g).symm
      rw [hmod, mul_comm] at hdiv
      have hx := hinit.1.2; have hy := hinit.2.1.2; have hz := hinit.2.2.1.2
      exact ⟨Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)), hdiv⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
      · have hx : algIIX g n m 2 < g := algIIX_lt hg hm hA hL (by omega) (by omega)
        have hy : algIIY g n m 2 < g := algIIY_lt hg hm hA hL (by omega) (by omega)
        have hz : algIIZ g n m 2 < g := algIIZ_lt hg hm hA hL (by omega) (by omega)
        have hd : digit g n 1 < g := digit_lt hg0 n 1
        have hms := modDigit_step_eq hg0 hd (A := algIIX g n m 2 + algIIY g n m 2 + algIIC g n m 1)
        have hz_eq : algIIZ g n m 2 = modDigit g ((digit g n 1 : ℤ) -
            ((algIIX g n m 2 + algIIY g n m 2 + algIIC g n m 1 : ℕ) : ℤ)) := by
          rw [algIIZ_two]; push_cast; ring_nf
        have hc_eq : algIIC g n m 2 =
            (algIIX g n m 2 + algIIY g n m 2 + algIIC g n m 1 + algIIZ g n m 2 -
              digit g n 1) / g := by
          rw [algIIC_two]; ring_nf
        rw [← hz_eq, ← hc_eq] at hms
        refine ⟨?_, by linarith [hms.1]⟩
        rw [← hms.2.2]
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by nlinarith))
      · have him' : i < m := by omega
        have hx : algIIX g n m i < g := algIIX_lt hg hm hA hL (by omega) (by omega)
        have hy : algIIY g n m i < g := algIIY_lt hg hm hA hL (by omega) (by omega)
        have hz : algIIZ g n m i < g := algIIZ_lt hg hm hA hL (by omega) him
        have hd : digit g n (i - 1) < g := digit_lt hg0 n (i - 1)
        have hms := modDigit_step_eq hg0 hd
          (A := algIIX g n m i + algIIY g n m i + algIIC g n m (i - 1))
        have hz_eq : algIIZ g n m i = modDigit g ((digit g n (i - 1) : ℤ) -
            ((algIIX g n m i + algIIY g n m i + algIIC g n m (i - 1) : ℕ) : ℤ)) := by
          rw [algIIZ_of_ge_three_lt hi3 him']; push_cast; ring_nf
        have hc_eq : algIIC g n m i =
            (algIIX g n m i + algIIY g n m i + algIIC g n m (i - 1) + algIIZ g n m i -
              digit g n (i - 1)) / g := by
          rw [algIIC_of_ge_three_lt hi3 him']; ring_nf
        rw [← hz_eq, ← hc_eq] at hms
        refine ⟨?_, by linarith [hms.1]⟩
        rw [← hms.2.2]
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by nlinarith))
  have hbound_lt : ∀ i ≤ m - 1, algIIC g n m i ≤ 2 := by
    intro i hi
    induction i with
    | zero => simp
    | succ k ih => exact (hstep (k + 1) (by omega) hi (ih (by omega))).1
  refine ⟨fun i hi ↦ ?_, fun i hi1 him ↦ (hstep i hi1 him (hbound_lt (i - 1) (by omega))).2⟩
  rcases eq_or_lt_of_le hi with rfl | hilt
  · have hc_prev : algIIC g n i (i - 1) ≤ 2 := hbound_lt (i - 1) le_rfl
    have hy : algIIY g n i i < g := algIIY_lt (i := i) hg hm hA hL (by omega) le_rfl
    have hz : algIIZ g n i (i - 1) < g := algIIZ_lt (i := i - 1) hg hm hA hL (by omega) le_rfl
    rw [algIIC_m hm, algIIX_m hm]
    have hsub : 0 + algIIY g n i i + algIIZ g n i (i - 1) + algIIC g n i (i - 1) -
        digit g n (i - 1) < g * 3 := by omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hsub)
  · exact hbound_lt i (by omega)

lemma step_m_eq (n : ℕ) {g m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m) :
    algIIY g n m m + algIIZ g n m (m - 1) + algIIC g n m (m - 1) =
      digit g n (m - 1) + algIIC g n m m * g := by
  have hg0 : 0 < g := by omega
  have hd : digit g n (m - 1) < g := digit_lt hg0 n (m - 1)
  have hms := modDigit_step_eq hg0 hd (A := algIIZ g n m (m - 1) + algIIC g n m (m - 1))
  have hy_eq : algIIY g n m m = modDigit g ((digit g n (m - 1) : ℤ) -
      ((algIIZ g n m (m - 1) + algIIC g n m (m - 1) : ℕ) : ℤ)) := by
    rw [algIIY_m hm]; push_cast; ring_nf
  have hc_eq : algIIC g n m m =
      (algIIZ g n m (m - 1) + algIIC g n m (m - 1) + algIIY g n m m - digit g n (m - 1)) / g := by
    rw [algIIC_m hm, algIIX_m hm]; ring_nf
  rw [← hy_eq, ← hc_eq] at hms
  linarith [hms.1]

/-- For any digit sequences `(x', y', z')` agreeing with `(algIIX, algIIY, algIIZ)` up to index
`k ≤ m - 1`, columns `0 .. k - 1` match `n` and `sumCarry3` at `k` equals `algIIC g n m k`. -/
lemma prefix_digits_and_carry {g n m k : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (hk : k ≤ m - 1) {x' y' z' : ℕ → ℕ}
    (hx_lt : ∀ i, 1 ≤ i → i ≤ m → x' i < g)
    (hy_lt : ∀ i, 1 ≤ i → i ≤ m → y' i < g)
    (hz_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g)
    (hx_eq : ∀ i, 1 ≤ i → i ≤ k → x' i = algIIX g n m i)
    (hy_eq : ∀ i, 1 ≤ i → i ≤ k → y' i = algIIY g n m i)
    (hz_eq : ∀ i, 1 ≤ i → i ≤ k → z' i = algIIZ g n m i) :
    let p₁ := mkEvenPalindrome g m (fun j ↦ x' (j + 1))
    let p₂ := mkOddPalindrome g (m - 1) (fun j ↦ y' (j + 1))
    let p₃ := mkEvenPalindrome g (m - 1) (fun j ↦ z' (j + 1))
    (∀ i < k, digit g (p₁ + p₂ + p₃) i = digit g n i) ∧
      sumCarry3 g p₁ p₂ p₃ k = algIIC g n m k := by
  dsimp only
  set p₁ := mkEvenPalindrome g m (fun j ↦ x' (j + 1))
  set p₂ := mkOddPalindrome g (m - 1) (fun j ↦ y' (j + 1))
  set p₃ := mkEvenPalindrome g (m - 1) (fun j ↦ z' (j + 1))
  have hg0 : 0 < g := by omega
  have hspec := (algIIC_spec hg hm hA hL).2
  induction k with
  | zero => exact ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), sumCarry3_zero hg0⟩
  | succ j ih =>
    obtain ⟨hdig, hcar⟩ := ih (by omega)
      (fun i h1 h2 ↦ hx_eq i h1 (by omega))
      (fun i h1 h2 ↦ hy_eq i h1 (by omega))
      (fun i h1 h2 ↦ hz_eq i h1 (by omega))
    have hd1 : digit g p₁ j = algIIX g n m (j + 1) := by
      rw [digit_mkEvenPalindrome hg0 (fun r hr ↦ hx_lt (r + 1) (by omega) (by omega)),
        ite_eq_left_iff.mpr (by omega), show min j (2 * m - 1 - j) = j by omega,
        hx_eq (j + 1) (by omega) le_rfl]
    have hd2 : digit g p₂ j = algIIY g n m (j + 1) := by
      rw [digit_mkOddPalindrome hg0 (fun r hr ↦ hy_lt (r + 1) (by omega) (by omega)),
        ite_eq_left_iff.mpr (by omega), show min j (2 * (m - 1) - j) = j by omega,
        hy_eq (j + 1) (by omega) le_rfl]
    have hd3 : digit g p₃ j = algIIZ g n m (j + 1) := by
      rw [digit_mkEvenPalindrome hg0 (fun r hr ↦ hz_lt (r + 1) (by omega) (by omega)),
        ite_eq_left_iff.mpr (by omega), show min j (2 * (m - 1) - 1 - j) = j by omega,
        hz_eq (j + 1) (by omega) le_rfl]
    have hcol := hspec (j + 1) (by omega) hk
    simp only [Nat.add_sub_cancel] at hcol
    have hd_lt : digit g n j < g := digit_lt hg0 n j
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hilt
      · rw [digit_add3_eq hg0, hd1, hd2, hd3, hcar, hcol, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hd_lt]
      · exact hdig i hilt
    · rw [sumCarry3_succ hg0, hd1, hd2, hd3, hcar, hcol, Nat.add_mul_div_right _ _ hg0,
        Nat.div_eq_of_lt hd_lt, Nat.zero_add]

/-! ### Temporary-Configuration Invariants and Upper-Half Propagation -/

private lemma temp_col_m1_digits {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m) :
    (∀ i < m - 1, algIITempDelta g n m i = digit g n i) ∧
      digit g (algIITempP1 g n m) (m - 1) = 0 ∧
      digit g (algIITempP2 g n m) (m - 1) = algIIY g n m m ∧
      digit g (algIITempP3 g n m) (m - 1) = algIIZ g n m (m - 1) ∧
      sumCarry3 g (algIITempP1 g n m) (algIITempP2 g n m) (algIITempP3 g n m) (m - 1) =
        algIIC g n m (m - 1) := by
  have hg0 : 0 < g := by omega
  have hpre := prefix_digits_and_carry hg hm hA hL (k := m - 1) le_rfl
    (fun _ h1 h2 ↦ algIIX_lt hg hm hA hL h1 h2)
    (fun _ h1 h2 ↦ algIIY_lt hg hm hA hL h1 h2)
    (fun _ h1 h2 ↦ algIIZ_lt hg hm hA hL h1 h2)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  dsimp only at hpre
  rw [← algIITempP1_def, ← algIITempP2_def, ← algIITempP3_def] at hpre
  refine ⟨fun i hi ↦ hpre.1 i hi, ?_, ?_, ?_, hpre.2⟩
  · rw [algIITempP1_def, digit_mkEvenPalindrome hg0
      (fun k hk ↦ algIIX_lt hg hm hA hL (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * m - 1 - (m - 1)) + 1 = m by omega, algIIX_m hm]
  · rw [algIITempP2_def, digit_mkOddPalindrome hg0
      (fun k hk ↦ algIIY_lt hg hm hA hL (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * (m - 1) - (m - 1)) + 1 = m by omega]
  · rw [algIITempP3_def, digit_mkEvenPalindrome hg0
      (fun k hk ↦ algIIZ_lt hg hm hA hL (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * (m - 1) - 1 - (m - 1)) + 1 = m - 1 by omega]

/-- Lower-half digit matching for the temporary configuration of Algorithm II: for `5 ≤ g`,
`3 ≤ m`, and Type A `n` with `assocP1Len g n = 2 * m`, every digit `Δ_i` (`i < m`) equals `δ_i`
(without requiring `δ_{m-1} ≠ 0` or `δ_m ≠ 0`). -/
theorem algII_temp_digit_eq_of_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m) (hi : i < m) :
    algIITempDelta g n m i = digit g n i := by
  have hg0 : 0 < g := by omega
  obtain ⟨hlow, hd1, hd2, hd3, hcar⟩ := temp_col_m1_digits hg hm hA hL
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hilt | rfl
  · exact hlow i hilt
  · rw [algIITempDelta_def, digit_add3_eq hg0, hd1, hd2, hd3, hcar, zero_add, step_m_eq n hg hm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]

/-- Carry synchronization up to column `m`: for `i ≤ m`, the three-summand carry of the temporary
palindromes into column `i` equals `algIIC g n m i`. -/
theorem algII_temp_carry_eq {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m) (hi : i ≤ m) :
    sumCarry3 g (algIITempP1 g n m) (algIITempP2 g n m) (algIITempP3 g n m) i =
      algIIC g n m i := by
  have hg0 : 0 < g := by omega
  rcases eq_or_lt_of_le hi with rfl | hilt
  · obtain ⟨_, hd1, hd2, hd3, hcar⟩ := temp_col_m1_digits hg hm hA hL
    have hsc : sumCarry3 g (algIITempP1 g n i) (algIITempP2 g n i) (algIITempP3 g n i) i =
        sumCarry3 g (algIITempP1 g n i) (algIITempP2 g n i) (algIITempP3 g n i)
          ((i - 1) + 1) := by congr 1; omega
    rw [hsc, sumCarry3_succ hg0, hd1, hd2, hd3, hcar, zero_add, step_m_eq n hg hm,
      Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (i - 1)), Nat.zero_add]
  · have hpre := prefix_digits_and_carry hg hm hA hL (k := i) (by omega)
      (fun _ h1 h2 ↦ algIIX_lt hg hm hA hL h1 h2)
      (fun _ h1 h2 ↦ algIIY_lt hg hm hA hL h1 h2)
      (fun _ h1 h2 ↦ algIIZ_lt hg hm hA hL h1 h2)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    dsimp only at hpre
    rw [← algIITempP1_def, ← algIITempP2_def, ← algIITempP3_def] at hpre
    exact hpre.2

/-- Central column-`m` congruence for the temporary configuration:
`Δ_m ≡ δ_m + c_m - 1 (mod g)` and `c_m ≤ 2`. -/
theorem algII_temp_delta_m_mod {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m) :
    (algIITempDelta g n m m : ℤ) ≡
      (digit g n m : ℤ) + (algIIC g n m m : ℤ) - 1 [ZMOD (g : ℤ)] ∧
      algIIC g n m m ≤ 2 := by
  have hg0 : 0 < g := by omega
  refine ⟨?_, (algIIC_spec hg hm hA hL).1 m le_rfl⟩
  have hd1 : digit g (algIITempP1 g n m) m = 0 := by
    rw [algIITempP1_def, digit_mkEvenPalindrome hg0
      (fun k hk ↦ algIIX_lt hg hm hA hL (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega), show min m (2 * m - 1 - m) + 1 = m by omega, algIIX_m hm]
  have hd2 : digit g (algIITempP2 g n m) m = algIIY g n m (m - 1) := by
    rw [algIITempP2_def, digit_mkOddPalindrome hg0
      (fun k hk ↦ algIIY_lt hg hm hA hL (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega), show min m (2 * (m - 1) - m) + 1 = m - 1 by omega]
  have hd3 : digit g (algIITempP3 g n m) m = algIIZ g n m (m - 2) := by
    rw [algIITempP3_def, digit_mkEvenPalindrome hg0
      (fun k hk ↦ algIIZ_lt hg hm hA hL (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega), show min m (2 * (m - 1) - 1 - m) + 1 = m - 2 by omega]
  have hy_eq : algIIY g n m (m - 1) =
      modDigit g ((digit g n m : ℤ) - (algIIZ g n m (m - 2) : ℤ) - 1) := by
    rcases eq_or_lt_of_le hm with rfl | hm4
    · simpa using algIIY_two g n 3
    · have h1 : 2 * m - (m - 1) - 1 = m := by omega
      have h2 : m - 1 - 1 = m - 2 := by omega
      simpa [h1, h2] using algIIY_of_ge_three_lt (g := g) (n := n) (m := m) (i := m - 1)
        (by omega) (by omega)
  have hys := y_step_identity hg0 (digit_lt hg0 n m)
    (algIIZ_lt (i := m - 2) hg hm hA hL (by omega) (by omega))
  dsimp only at hys
  rw [← hy_eq] at hys
  rw [algIITempDelta_def, digit_add3_eq hg0, hd1, hd2, hd3,
    algII_temp_carry_eq hg hm hA hL le_rfl, zero_add, Int.modEq_iff_dvd]
  set S := algIIY g n m (m - 1) + algIIZ g n m (m - 2) + algIIC g n m m
  have hmodZ : ((S % g : ℕ) : ℤ) = (S : ℤ) - ((S / g : ℕ) : ℤ) * (g : ℤ) := by
    have hZ : (S : ℤ) = (S % g : ℕ) + (g : ℤ) * (S / g : ℕ) := by
      exact_mod_cast (Nat.mod_add_div S g).symm
    linarith
  rw [hmodZ]
  set b := if algIIZ g n m (m - 2) + 1 ≤ digit g n m then 0 else 1
  have h1Z : (S : ℤ) + 1 = (digit g n m : ℤ) + (b : ℤ) * (g : ℤ) + (algIIC g n m m : ℤ) := by
    exact_mod_cast (show S + 1 = digit g n m + b * g + algIIC g n m m by omega)
  exact ⟨((S / g : ℕ) : ℤ) - (b : ℤ), by linarith⟩

/-- Single-column upper-half step (`0 ≤ i ≤ m - 2`) valid for any `(p₁, p₂, p₃)` whose upper-half
digits at columns `m + i` and `m + i + 1` match `(algIIX, algIIY, algIIZ)` (except possibly at
column `m` where `p₁` has `0`, `p₂` has `algIIY (m - 1)`, `p₃` has `algIIZ (m - 2)`): if
`digit (p₁ + p₂ + p₃) (m + i) = δ_{m + i}`, then `digit (p₁ + p₂ + p₃) (m + i + 1) = δ_{m + i + 1}`
(and at `i = m - 2`, the carry into `2 * m` equals `δ_{2 * m}`). -/
lemma upper_step_from_digit_eq {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m) (hi : i ≤ m - 2)
    {p₁ p₂ p₃ : ℕ}
    (hp1_i : i ≠ 0 → digit g p₁ (m + i) = algIIX g n m (m - i))
    (hp1_0 : i = 0 → digit g p₁ m = 0)
    (hp2_i : digit g p₂ (m + i) = algIIY g n m (m - 1 - i))
    (hp3_i : i < m - 2 → digit g p₃ (m + i) = algIIZ g n m (m - 2 - i))
    (hp3_top : i = m - 2 → digit g p₃ (m + i) = 0)
    (hp1_succ : digit g p₁ (m + i + 1) = algIIX g n m (m - 1 - i))
    (hp2_succ : i < m - 2 → digit g p₂ (m + i + 1) = algIIY g n m (m - 2 - i))
    (hp2_top : i = m - 2 → digit g p₂ (m + i + 1) = 0)
    (hp3_succ : i + 1 < m - 2 → digit g p₃ (m + i + 1) = algIIZ g n m (m - 3 - i))
    (hp3_succ_top : m - 2 ≤ i + 1 → digit g p₃ (m + i + 1) = 0)
    (heq : digit g (p₁ + p₂ + p₃) (m + i) = digit g n (m + i)) :
    digit g (p₁ + p₂ + p₃) (m + i + 1) = digit g n (m + i + 1) ∧
      (i = m - 2 → sumCarry3 g p₁ p₂ p₃ (2 * m) = digit g n (2 * m)) := by
  have hg0 : 0 < g := by omega
  have hl : 6 ≤ (Nat.digits g n).length := length_ge_of_assocP1Len hm hL
  have hc_le : sumCarry3 g p₁ p₂ p₃ (m + i) ≤ 2 := sumCarry3_le_two hg0
  rcases eq_or_lt_of_le hi with hi_eq | hilt
  · subst hi_eq
    have hcol : m + (m - 2) = 2 * m - 2 := by omega
    have hcol1 : m + (m - 2) + 1 = 2 * m - 1 := by omega
    have hm_sub : m - (m - 2) = 2 := by omega
    have hm1_sub : m - 1 - (m - 2) = 1 := by omega
    rw [hcol] at hc_le
    have hx2_eq : digit g p₁ (2 * m - 2) = algIIX g n m 2 := by
      simpa [hcol, hm_sub] using hp1_i (by omega)
    have hy1_eq : digit g p₂ (2 * m - 2) = initY1 g n := by simpa [hcol, hm1_sub] using hp2_i
    have hz_top : digit g p₃ (2 * m - 2) = 0 := by simpa [hcol] using hp3_top rfl
    set b := if initZ1 g n + 1 ≤ digit g n (2 * m - 3) then 0 else 1
    have htop := typeA_top_columns (c := b) hg (by omega) hA (by dsimp [b]; split_ifs <;> omega)
    dsimp only at htop
    have hx2_match : algIIX g n m 2 =
        modDigit g ((digit g n (assocP1Len g n - 2) : ℤ) - (initY1 g n : ℤ) - (b : ℤ)) := by
      rw [hL, algIIX_two, algIIY_one, algIIZ_one]; dsimp [b]; split_ifs <;> simp
    rw [← hx2_match, hL] at htop
    have heq' : (algIIX g n m 2 + initY1 g n + sumCarry3 g p₁ p₂ p₃ (2 * m - 2)) % g =
        digit g n (2 * m - 2) := by
      have hd := digit_add3_eq (g := g) (p₁ := p₁) (p₂ := p₂) (p₃ := p₃) (i := 2 * m - 2) hg0
      rw [hx2_eq, hy1_eq, hz_top, Nat.add_zero] at hd
      simpa [hcol, hd] using heq
    have hc_eq_b : sumCarry3 g p₁ p₂ p₃ (2 * m - 2) = b := by
      have hb_le : b ≤ 1 := by dsimp [b]; split_ifs <;> omega
      set c := sumCarry3 g p₁ p₂ p₃ (2 * m - 2)
      set A := algIIX g n m 2 + initY1 g n
      set d := digit g n (2 * m - 2)
      have hdiv1 := Nat.mod_add_div (A + c) g
      have hdiv2 := Nat.mod_add_div (A + b) g
      rw [heq'] at hdiv1; rw [htop.2.1] at hdiv2
      set q1 := (A + c) / g
      set q2 := (A + b) / g
      have hdiff : (c : ℤ) - (b : ℤ) = ((q1 : ℤ) - (q2 : ℤ)) * (g : ℤ) := by
        have h1 : (A + c : ℤ) = (d : ℤ) + (g : ℤ) * (q1 : ℤ) := by exact_mod_cast hdiv1.symm
        have h2 : (A + b : ℤ) = (d : ℤ) + (g : ℤ) * (q2 : ℤ) := by exact_mod_cast hdiv2.symm
        linarith
      have hq_eq : q1 = q2 := by
        rcases lt_trichotomy q1 q2 with hlt | heq12 | hgt
        · have h1 : A + c + (q2 - q1) * g = A + b := by
            have hmul : (q2 - q1) * g + q1 * g = q2 * g := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
            calc A + c + (q2 - q1) * g = d + g * q1 + (q2 - q1) * g := by rw [← hdiv1]
              _ = d + ((q2 - q1) * g + q1 * g) := by ring
              _ = d + g * q2 := by rw [hmul]; ring
              _ = A + b := hdiv2
          have hle_g : g ≤ (q2 - q1) * g := Nat.le_mul_of_pos_left g (by omega)
          omega
        · exact heq12
        · have h1 : A + b + (q1 - q2) * g = A + c := by
            have hmul : (q1 - q2) * g + q2 * g = q1 * g := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
            calc A + b + (q1 - q2) * g = d + g * q2 + (q1 - q2) * g := by rw [← hdiv2]
              _ = d + ((q1 - q2) * g + q2 * g) := by ring
              _ = d + g * q1 := by rw [hmul]; ring
              _ = A + c := hdiv1
          have hle_g : g ≤ (q1 - q2) * g := Nat.le_mul_of_pos_left g (by omega)
          omega
      rw [hq_eq] at hdiff; omega
    have hc_2m1 : sumCarry3 g p₁ p₂ p₃ (2 * m - 1) =
        (algIIX g n m 2 + initY1 g n + b) / g := by
      conv_lhs => rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega]
      rw [sumCarry3_succ hg0, hx2_eq, hy1_eq, hz_top, Nat.add_zero, hc_eq_b]
    have hx1_eq : digit g p₁ (2 * m - 1) = initX1 g n := by simpa [hcol1, hm1_sub] using hp1_succ
    have hy_top2 : digit g p₂ (2 * m - 1) = 0 := by simpa [hcol1] using hp2_top rfl
    have hz_top2 : digit g p₃ (2 * m - 1) = 0 := by simpa [hcol1] using hp3_succ_top (by omega)
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [hcol1, digit_add3_eq hg0, hx1_eq, hy_top2, hz_top2, hc_2m1]
      simpa only [Nat.add_zero] using htop.2.2.1
    · conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
      rw [sumCarry3_succ hg0, hx1_eq, hy_top2, hz_top2, hc_2m1]
      simpa only [Nat.add_zero] using htop.2.2.2.1
  · set x_prev := digit g p₁ (m + i)
    have hx_prev_le : x_prev ≤ 1 := by
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [x_prev, hp1_0 rfl]
      · rw [show x_prev = algIIX g n m (m - i) from hp1_i hi0]
        exact algIIX_le_one_of_ge_three hm (by omega) (by omega)
    have hy_i : algIIY g n m (m - 1 - i) =
        modDigit g ((digit g n (m + i) : ℤ) - (algIIZ g n m (m - 2 - i) : ℤ) - 1) := by
      rcases eq_or_lt_of_le (show 2 ≤ m - 1 - i by omega) with h2 | h3
      · have hmi : i = m - 3 := by omega
        subst hmi
        rw [← h2, show m + (m - 3) = 2 * m - 3 by omega,
          show m - 2 - (m - 3) = 1 by omega, algIIY_two]
      · rw [algIIY_of_ge_three_lt h3 (by omega),
          show 2 * m - (m - 1 - i) - 1 = m + i by omega,
          show m - 1 - i - 1 = m - 2 - i by omega]
    have hz_lt_i : algIIZ g n m (m - 2 - i) < g :=
      algIIZ_lt (i := m - 2 - i) hg hm hA hL (by omega) (by omega)
    have hd_lt_i : digit g n (m + i) < g := digit_lt hg0 n (m + i)
    have hys := y_step_identity hg0 hd_lt_i hz_lt_i
    dsimp only at hys; rw [← hy_i] at hys
    set b := if algIIZ g n m (m - 2 - i) + 1 ≤ digit g n (m + i) then 0 else 1
    have hS_mod : (x_prev + algIIY g n m (m - 1 - i) + algIIZ g n m (m - 2 - i) +
        sumCarry3 g p₁ p₂ p₃ (m + i)) % g = digit g n (m + i) := by
      have hd := digit_add3_eq (g := g) (p₁ := p₁) (p₂ := p₂) (p₃ := p₃) (i := m + i) hg0
      rw [hp2_i, hp3_i hilt] at hd; simpa [x_prev, hd] using heq
    have hxc_eq_one : x_prev + sumCarry3 g p₁ p₂ p₃ (m + i) = 1 ∧
        sumCarry3 g p₁ p₂ p₃ (m + i + 1) = b := by
      set u := x_prev + sumCarry3 g p₁ p₂ p₃ (m + i)
      have hu_le : u ≤ 3 := by omega
      set S := x_prev + algIIY g n m (m - 1 - i) + algIIZ g n m (m - 2 - i) +
        sumCarry3 g p₁ p₂ p₃ (m + i)
      have hS_rel : S + 1 = u + digit g n (m + i) + b * g := by omega
      have hdiv := Nat.mod_add_div S g
      rw [hS_mod] at hdiv
      have hb_le : b ≤ 1 := by dsimp [b]; split_ifs <;> omega
      set q := S / g
      have hq_diff : (u : ℤ) - 1 = ((q : ℤ) - (b : ℤ)) * (g : ℤ) := by
        have h1 : (S : ℤ) = (digit g n (m + i) : ℤ) + (g : ℤ) * (q : ℤ) := by
          exact_mod_cast hdiv.symm
        have h2 : (S : ℤ) + 1 = (u : ℤ) + (digit g n (m + i) : ℤ) + (b : ℤ) * (g : ℤ) := by
          exact_mod_cast hS_rel
        linarith
      have hu1 : u = 1 := by
        rcases lt_trichotomy q b with hlt | heq | hgt
        · have hle : ((q : ℤ) - (b : ℤ)) * (g : ℤ) ≤ -(g : ℤ) := by
            have hqb : (q : ℤ) - (b : ℤ) ≤ -1 := by omega
            nlinarith
          omega
        · rw [heq] at hq_diff; omega
        · have hge : (g : ℤ) ≤ ((q : ℤ) - (b : ℤ)) * (g : ℤ) := by
            have hqb : (1 : ℤ) ≤ (q : ℤ) - (b : ℤ) := by omega
            nlinarith
          omega
      have hqb : q = b := by
        rw [hu1] at hq_diff
        have hg_ne : (g : ℤ) ≠ 0 := by omega
        have h0 : (q : ℤ) - (b : ℤ) = 0 := by
          rcases mul_eq_zero.mp hq_diff.symm with h | h
          · exact h
          · exact absurd h hg_ne
        omega
      refine ⟨hu1, ?_⟩
      rw [sumCarry3_succ hg0, hp2_i, hp3_i hilt]
      exact hqb
    refine ⟨?_, fun h ↦ absurd h (by omega)⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hilt) with hi_pen | hi_mid
    · have hcol_next : m + i + 1 = 2 * m - 2 := by omega
      have hm1_next : m - 1 - i = 2 := by omega
      have hm2_next : m - 2 - i = 1 := by omega
      have hb_eq : b = if initZ1 g n + 1 ≤ digit g n (2 * m - 3) then 0 else 1 := by
        dsimp [b]; rw [hm2_next, algIIZ_one, show m + i = 2 * m - 3 by omega]
      have htop := typeA_top_columns (c := b) hg (by omega) hA (by dsimp [b]; split_ifs <;> omega)
      dsimp only at htop
      have hx2_match : algIIX g n m 2 =
          modDigit g ((digit g n (assocP1Len g n - 2) : ℤ) - (initY1 g n : ℤ) - (b : ℤ)) := by
        rw [hL, algIIX_two, algIIY_one, algIIZ_one, hb_eq]; split_ifs <;> simp
      rw [← hx2_match, hL] at htop
      rw [digit_add3_eq hg0, hp1_succ, hp2_succ hilt, hp3_succ_top (by omega), hxc_eq_one.2,
        hm1_next, hm2_next, algIIY_one, hcol_next, Nat.add_zero]
      exact htop.2.1
    · have hx_next : algIIX g n m (m - 1 - i) + b = 1 := by
        rw [algIIX_of_ge_three_lt (by omega) (by omega),
          show 2 * m - (m - 1 - i) - 1 = m + i by omega,
          show m - 1 - i - 1 = m - 2 - i by omega]
        dsimp [b]; split_ifs <;> omega
      have hy_next : algIIY g n m (m - 2 - i) =
          modDigit g ((digit g n (m + i + 1) : ℤ) - (algIIZ g n m (m - 3 - i) : ℤ) - 1) := by
        rcases eq_or_lt_of_le (show 2 ≤ m - 2 - i by omega) with h2 | h3
        · rw [← h2, show m + i + 1 = 2 * m - 3 by omega,
            show m - 3 - i = 1 by omega, algIIY_two]
        · rw [algIIY_of_ge_three_lt h3 (by omega),
            show 2 * m - (m - 2 - i) - 1 = m + i + 1 by omega,
            show m - 2 - i - 1 = m - 3 - i by omega]
      have hz_lt_next : algIIZ g n m (m - 3 - i) < g :=
        algIIZ_lt (i := m - 3 - i) hg hm hA hL (by omega) (by omega)
      have hd_lt_next : digit g n (m + i + 1) < g := digit_lt hg0 n (m + i + 1)
      have hys_next := y_step_identity hg0 hd_lt_next hz_lt_next
      dsimp only at hys_next; rw [← hy_next] at hys_next
      set b' := if algIIZ g n m (m - 3 - i) + 1 ≤ digit g n (m + i + 1) then 0 else 1
      rw [digit_add3_eq hg0, hp1_succ, hp2_succ hilt, hp3_succ hi_mid, hxc_eq_one.2]
      have hsum_next : algIIX g n m (m - 1 - i) + algIIY g n m (m - 2 - i) +
          algIIZ g n m (m - 3 - i) + b = digit g n (m + i + 1) + b' * g := by omega
      rw [hsum_next, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt_next]

/-- Upper-half inductive digit propagation for the temporary configuration of Algorithm II: for
`5 ≤ g`, `3 ≤ m`, Type A `n` with `assocP1Len g n = 2 * m`, and `i ≤ m - 2`, if
`Δ_{m + i} = δ_{m + i}` then `Δ_{m + i + 1} = δ_{m + i + 1}`. -/
theorem algII_temp_digit_succ_eq {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m) (hi : i ≤ m - 2)
    (h : algIITempDelta g n m (m + i) = digit g n (m + i)) :
    algIITempDelta g n m (m + i + 1) = digit g n (m + i + 1) := by
  have hg0 : 0 < g := by omega
  have hdp1 := digit_mkEvenPalindrome (g := g) (m := m) (f := fun k ↦ algIIX g n m (k + 1)) hg0
    (fun k hk ↦ algIIX_lt hg hm hA hL (by omega) (by omega))
  have hdp2 := digit_mkOddPalindrome (g := g) (m := m - 1) (f := fun k ↦ algIIY g n m (k + 1)) hg0
    (fun k hk ↦ algIIY_lt hg hm hA hL (by omega) (by omega))
  have hdp3 := digit_mkEvenPalindrome (g := g) (m := m - 1) (f := fun k ↦ algIIZ g n m (k + 1))
    hg0 (fun k hk ↦ algIIZ_lt hg hm hA hL (by omega) (by omega))
  exact (upper_step_from_digit_eq hg hm hA hL hi
    (fun _ ↦ by rw [algIITempP1_def, hdp1, ite_eq_left_iff.mpr (by omega)]; congr 1; omega)
    (fun hi0 ↦ by
      subst hi0
      rw [algIITempP1_def, hdp1, ite_eq_left_iff.mpr (by omega),
        show min m (2 * m - 1 - m) + 1 = m by omega, algIIX_m hm])
    (by rw [algIITempP2_def, hdp2, ite_eq_left_iff.mpr (by omega)]; congr 1; omega)
    (fun _ ↦ by rw [algIITempP3_def, hdp3, ite_eq_left_iff.mpr (by omega)]; congr 1; omega)
    (fun _ ↦ by rw [algIITempP3_def, hdp3, ite_eq_right_iff.mpr (by omega)])
    (by rw [algIITempP1_def, hdp1, ite_eq_left_iff.mpr (by omega)]; congr 1; omega)
    (fun _ ↦ by rw [algIITempP2_def, hdp2, ite_eq_left_iff.mpr (by omega)]; congr 1; omega)
    (fun _ ↦ by rw [algIITempP2_def, hdp2, ite_eq_right_iff.mpr (by omega)])
    (fun _ ↦ by rw [algIITempP3_def, hdp3, ite_eq_left_iff.mpr (by omega)]; congr 1; omega)
    (fun _ ↦ by rw [algIITempP3_def, hdp3, ite_eq_right_iff.mpr (by omega)])
    h).1

lemma pal_triple_lt_pow {g m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    {x' y' z' : ℕ → ℕ}
    (hx1 : 1 ≤ x' 1) (hy1 : 1 ≤ y' 1) (hz1 : 1 ≤ z' 1)
    (hx_lt : ∀ i, 1 ≤ i → i ≤ m → x' i < g)
    (hy_lt : ∀ i, 1 ≤ i → i ≤ m → y' i < g)
    (hz_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g) :
    let p₁ := mkEvenPalindrome g m (fun k ↦ x' (k + 1))
    let p₂ := mkOddPalindrome g (m - 1) (fun k ↦ y' (k + 1))
    let p₃ := mkEvenPalindrome g (m - 1) (fun k ↦ z' (k + 1))
    p₁ ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      p₂ ∈ Nat.basePalindromesOfLength g (2 * m - 1) ∧
      p₃ ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      p₁ + p₂ + p₃ < g ^ (2 * m + 1) := by
  dsimp only
  have hm1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have hm2 : 2 * (m - 1) = 2 * m - 2 := by omega
  have hp1 := mkEvenPalindrome_mem_basePalindromesOfLength (g := g) (m := m)
    (f := fun k ↦ x' (k + 1)) (by omega) (by omega) hx1
    (fun k hk ↦ hx_lt (k + 1) (by omega) (by omega))
  have hp2 := mkOddPalindrome_mem_basePalindromesOfLength (g := g) (m := m - 1)
    (f := fun k ↦ y' (k + 1)) (by omega) hy1
    (fun k hk ↦ hy_lt (k + 1) (by omega) (by omega))
  have hp3 := mkEvenPalindrome_mem_basePalindromesOfLength (g := g) (m := m - 1)
    (f := fun k ↦ z' (k + 1)) (by omega) (by omega) hz1
    (fun k hk ↦ hz_lt (k + 1) (by omega) (by omega))
  obtain ⟨_, h1, _⟩ :=
    (Nat.mem_basePalindromesOfLength_iff_digits_symm (by omega) (by omega)).mp hp1
  obtain ⟨_, h2, _⟩ :=
    (Nat.mem_basePalindromesOfLength_iff_digits_symm (by omega) (by omega)).mp hp2
  obtain ⟨_, h3, _⟩ :=
    (Nat.mem_basePalindromesOfLength_iff_digits_symm (by omega) (by omega)).mp hp3
  rw [hm1] at hp2 h2; rw [hm2] at hp3 h3
  have h2' := h2.trans (Nat.pow_lt_pow_right (by omega) (show 2 * m - 1 < 2 * m by omega))
  have h3' := h3.trans (Nat.pow_lt_pow_right (by omega) (show 2 * m - 2 < 2 * m by omega))
  refine ⟨hp1, hp2, hp3, ?_⟩
  rw [pow_succ]
  have hmul : g ^ (2 * m) * 3 ≤ g ^ (2 * m) * g := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Full-sum consequence for the temporary configuration of Algorithm II: if the central digit
`Δ_m` equals `δ_m`, then the temporary palindromes sum to `n`. -/
theorem algII_temp_sum_eq_of_digit_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (h : algIITempDelta g n m m = digit g n m) :
    algIITempP1 g n m + algIITempP2 g n m + algIITempP3 g n m = n := by
  have hg0 : 0 < g := by omega
  have hl : 6 ≤ (Nat.digits g n).length := length_ge_of_assocP1Len hm hL
  have hinit := typeA_init_valid hg (by omega) hA
  obtain ⟨_, _, _, hsum_lt⟩ := pal_triple_lt_pow hg hm
    (by rw [algIIX_one]; exact hinit.1.1)
    (by rw [algIIY_one]; exact hinit.2.1.1)
    (by rw [algIIZ_one]; exact hinit.2.2.1.1)
    (fun i h1 h2 ↦ algIIX_lt hg hm hA hL h1 h2)
    (fun i h1 h2 ↦ algIIY_lt hg hm hA hL h1 h2)
    (fun i h1 h2 ↦ algIIZ_lt hg hm hA hL h1 h2)
  rw [← algIITempP1_def, ← algIITempP2_def, ← algIITempP3_def] at hsum_lt
  set p₁ := algIITempP1 g n m
  set p₂ := algIITempP2 g n m
  set p₃ := algIITempP3 g n m
  have hupper : ∀ k ≤ m - 1, algIITempDelta g n m (m + k) = digit g n (m + k) := by
    intro k hk
    induction k with
    | zero => simpa using h
    | succ j ih =>
      rw [show m + (j + 1) = m + j + 1 by omega]
      exact algII_temp_digit_succ_eq hg hm hA hL (by omega) (ih (by omega))
  have hdp1 := digit_mkEvenPalindrome (g := g) (m := m) (f := fun k ↦ algIIX g n m (k + 1)) hg0
    (fun k hk ↦ algIIX_lt hg hm hA hL (by omega) (by omega))
  have hdp2 := digit_mkOddPalindrome (g := g) (m := m - 1) (f := fun k ↦ algIIY g n m (k + 1)) hg0
    (fun k hk ↦ algIIY_lt hg hm hA hL (by omega) (by omega))
  have hdp3 := digit_mkEvenPalindrome (g := g) (m := m - 1) (f := fun k ↦ algIIZ g n m (k + 1))
    hg0 (fun k hk ↦ algIIZ_lt hg hm hA hL (by omega) (by omega))
  have hc_top : sumCarry3 g p₁ p₂ p₃ (2 * m) = digit g n (2 * m) :=
    (upper_step_from_digit_eq (i := m - 2) hg hm hA hL le_rfl
      (fun _ ↦ by rw [algIITempP1_def, hdp1, ite_eq_left_iff.mpr (by omega)]; congr 1; omega)
      (fun hi0 ↦ absurd hi0 (by omega))
      (by rw [algIITempP2_def, hdp2, ite_eq_left_iff.mpr (by omega)]; congr 1; omega)
      (fun hilt ↦ absurd hilt (by omega))
      (fun _ ↦ by rw [algIITempP3_def, hdp3, ite_eq_right_iff.mpr (by omega)])
      (by rw [algIITempP1_def, hdp1, ite_eq_left_iff.mpr (by omega)]; congr 1; omega)
      (fun hilt ↦ absurd hilt (by omega))
      (fun _ ↦ by rw [algIITempP2_def, hdp2, ite_eq_right_iff.mpr (by omega)])
      (fun hilt ↦ absurd hilt (by omega))
      (fun _ ↦ by rw [algIITempP3_def, hdp3, ite_eq_right_iff.mpr (by omega)])
      (hupper (m - 2) (by omega))).2 rfl
  have hn_lt : n < g ^ (2 * m + 1) := by
    have ht := (typeA_top_columns (g := g) (n := n) (c := 0) hg (by omega) hA (by omega)).2.2.2.2
    rwa [hL] at ht
  apply eq_of_forall_digit_eq (show 2 ≤ g by omega)
  intro j
  rcases lt_or_ge j m with hjm | hmj
  · exact algII_temp_digit_eq_of_lt hg hm hA hL hjm
  · rcases lt_or_ge j (2 * m) with hj2m | hj2m
    · have hk := hupper (j - m) (by omega)
      rwa [show m + (j - m) = j by omega] at hk
    · rcases eq_or_lt_of_le hj2m with rfl | hjgt
      · dsimp only [p₁, p₂, p₃]
        rw [digit_add3_eq hg0, algIITempP1_def, hdp1, algIITempP2_def, hdp2, algIITempP3_def, hdp3,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ← algIITempP1_def, ← algIITempP2_def, ← algIITempP3_def,
          hc_top, zero_add, zero_add, zero_add, Nat.mod_eq_of_lt (digit_lt hg0 n (2 * m))]
      · rw [digit_eq_zero_of_lt (hsum_lt.trans_le (Nat.pow_le_pow_right hg0 hjgt)),
          digit_eq_zero_of_lt (hn_lt.trans_le (Nat.pow_le_pow_right hg0 hjgt))]


end Papers.arxiv_1602_06208
