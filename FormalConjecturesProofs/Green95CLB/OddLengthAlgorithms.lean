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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-Length Palindrome Representation: Algorithm I

This module formalizes Algorithm I for representing positive integers of Type A with odd associated
palindrome length as sums of three base-`g` palindromes, including its temporary-configuration
digit propagation, central adjustment steps (Adjustments I.1–I.3), and the twenty-one-digit decimal
worked example on the digits of $\pi$, under standard Lean axioms.

Algorithm I applies in base `5 ≤ g` with half-length `3 ≤ m` to positive integers `n` of Type A
(`A.1`–`A.4` of digit length `2 * m + 1` and `A.5`–`A.6` of digit length `2 * m + 2`) whose
associated leading palindrome has odd digit length `assocP1Len g n = 2 * m + 1` (so `n` is
automatically a normal number), producing base-`g` palindromes `p₁`, `p₂`, `p₃` of exact digit
lengths `2 * m + 1`, `2 * m`, and `2 * m - 1` with `n = p₁ + p₂ + p₃`.

## Main declarations

* `Papers.arxiv_1602_06208.isNormalNumber_of_assocP1Len_odd`: every integer with odd associated
  palindrome length `assocP1Len g n = 2 * m + 1` is a normal number.
* `Papers.arxiv_1602_06208.algIStep`, `Papers.arxiv_1602_06208.algIX`,
  `Papers.arxiv_1602_06208.algIY`, `Papers.arxiv_1602_06208.algIZ`,
  `Papers.arxiv_1602_06208.algIC`: `1`-indexed step-by-step digit and carry sequences of
  Algorithm I.
* `Papers.arxiv_1602_06208.algITempP1`, `Papers.arxiv_1602_06208.algITempP2`,
  `Papers.arxiv_1602_06208.algITempP3`, `Papers.arxiv_1602_06208.algITempDelta`,
  `Papers.arxiv_1602_06208.algI_temp_digit_eq_of_lt`,
  `Papers.arxiv_1602_06208.algI_temp_digit_succ_eq`,
  `Papers.arxiv_1602_06208.algI_temp_sum_eq_of_digit_eq`: temporary palindromes and inductive
  digit propagation for Algorithm I.
* `Papers.arxiv_1602_06208.algIAdjX`, `Papers.arxiv_1602_06208.algIAdjY`,
  `Papers.arxiv_1602_06208.algIAdjZ`, `Papers.arxiv_1602_06208.algIP1`,
  `Papers.arxiv_1602_06208.algIP2`, `Papers.arxiv_1602_06208.algIP3`,
  `Papers.arxiv_1602_06208.algI_correct`,
  `Papers.arxiv_1602_06208.algI_isSumOfThreePalindromes`: Adjustments I.1–I.3 and correctness of
  Algorithm I.
* `Papers.arxiv_1602_06208.algIExampleN`, `Papers.arxiv_1602_06208.algIExampleP1`,
  `Papers.arxiv_1602_06208.algIExampleP2`, `Papers.arxiv_1602_06208.algIExampleP3`,
  `Papers.arxiv_1602_06208.algI_example1_correct`,
  `Papers.arxiv_1602_06208.algI_example1_matches_algorithm`: twenty-one-digit decimal worked
  example on the digits of $\pi$.

## Source correspondence

* Section 2.4, Steps 1–`m + 1` and temporary configuration: `algIStep`, `algIX`, `algIY`, `algIZ`,
  `algIC`, `algITempP1`, `algITempP2`, `algITempP3`, `algITempDelta`.
* Section 2.5, Proposition 2.2 and Adjustments I.1–I.3: `algI_temp_digit_eq_of_lt`,
  `algI_temp_digit_succ_eq`, `algI_temp_sum_eq_of_digit_eq`, `algIAdjX`, `algIAdjY`, `algIAdjZ`,
  `algIP1`, `algIP2`, `algIP3`, `algI_correct`, `algI_isSumOfThreePalindromes`.
* Section 2.6, decimal worked example (`n = 314159265358979323846`): `algI_example1_correct`,
  `algI_example1_matches_algorithm`.

## Formalization Notes

* In Section 2.6 (`arXiv:1602.06208v2`, line 449), the worked decimal example
  $n = 314159265358979323846$ has leading digits $\delta_{20} = 3 \ne 1$ and
  $\delta_{19} = 1 \in \{0, 1, 2\}$ and trailing digit $\delta_0 = 6$ with
  $D(6 - 3 + 2) = 5 \ne 0$. Its initial configuration $(x_1, y_1, z_1) = (2, 9, 5)$ on line 450
  and all subsequent steps follow Type A.3 (`classifyType 10 algIExampleN = .A3`), whereas the
  prose on line 449 states "type A1" (`algI_example1_correct`).
-/

public section

namespace Papers.arxiv_1602_06208

/-! ### Arithmetic Helpers and Odd-Length Normal-Number Lemma -/

/-- Every integer whose associated leading palindrome has odd digit length `2 * m + 1` is a normal
number in base `g`. -/
theorem isNormalNumber_of_assocP1Len_odd {g n m : ℕ} (hL : assocP1Len g n = 2 * m + 1) :
    IsNormalNumber g n := by
  rw [isNormalNumber_iff, isSpecialNumber_iff, hL]
  rintro ⟨⟨k, hk⟩, _⟩
  omega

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
  rw [hq] at hk
  have heqZ : (A : ℤ) + (z : ℤ) = (d : ℤ) + (q : ℤ) * (g : ℤ) := by linarith
  have heq : A + z = d + q * g := by exact_mod_cast heqZ
  have hsub : A + z - d = q * g := by omega
  have hc : (A + z - d) / g = q := by rw [hsub, Nat.mul_div_cancel _ hg]
  refine ⟨by rw [hc]; exact heq, ?_, ?_⟩
  · rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  · rw [hc, heq, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hd, Nat.zero_add]

private lemma y_step_eq {g d z_prev : ℕ} (hg : 0 < g) (hd : d < g) (hz : z_prev < g) :
    modDigit g ((d : ℤ) - (z_prev : ℤ) - 1) + z_prev + 1 =
      d + (if z_prev + 1 ≤ d then 0 else 1) * g := by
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

private lemma eq_of_add_mod_eq_of_small {g A c b : ℕ} (hg : 5 ≤ g) (hc : c ≤ 2) (hb : b ≤ 1)
    (hmod : (A + c) % g = (A + b) % g) : c = b := by
  have hZ : ((A + c : ℕ) : ℤ) % (g : ℤ) = ((A + b : ℕ) : ℤ) % (g : ℤ) := by
    rw [← Int.natCast_emod, ← Int.natCast_emod, hmod]
  have hdvd : (g : ℤ) ∣ ((A + c : ℕ) : ℤ) - ((A + b : ℕ) : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ |> Int.dvd_of_emod_eq_zero
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (g : ℤ) * k ≤ -(g : ℤ) := by nlinarith
      omega
    · have h1 : (g : ℤ) ≤ (g : ℤ) * k := by nlinarith
      omega
  rw [hk0, mul_zero] at hk
  omega

private lemma sum_eq_one_of_mod_eq {g x yz c d b : ℕ} (hg : 5 ≤ g) (hd : d < g)
    (hx : x ≤ 1) (hc : c ≤ 2) (hyz : yz + 1 = d + b * g)
    (hmod : (x + yz + c) % g = d) :
    x + c = 1 ∧ (x + yz + c) / g = b := by
  have hZ : ((x + yz + c : ℕ) : ℤ) % (g : ℤ) = (d : ℤ) := by
    rw [← Int.natCast_emod, hmod]
  have hsub : ((x + yz + c : ℕ) : ℤ) - (d : ℤ) =
      ((x : ℤ) + (c : ℤ) - 1) + (b : ℤ) * (g : ℤ) := by omega
  have hdvd : (g : ℤ) ∣ ((x : ℤ) + (c : ℤ) - 1) + (b : ℤ) * (g : ℤ) := by
    rw [← hsub]
    refine Int.dvd_of_emod_eq_zero ?_
    have hdm : (d : ℤ) % (g : ℤ) = (d : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg d) (Nat.cast_lt.mpr hd)
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hZ.trans hdm.symm)
  have hdvd' : (g : ℤ) ∣ (x : ℤ) + (c : ℤ) - 1 := by
    have hmul : (g : ℤ) ∣ (b : ℤ) * (g : ℤ) := dvd_mul_left (g : ℤ) (b : ℤ)
    exact (Int.dvd_add_left hmul).mp hdvd
  obtain ⟨k, hk⟩ := hdvd'
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (g : ℤ) * k ≤ -(g : ℤ) := by nlinarith
      omega
    · have h1 : (g : ℤ) ≤ (g : ℤ) * k := by nlinarith
      omega
  rw [hk0, mul_zero] at hk
  have hxc : x + c = 1 := by omega
  have htot : x + yz + c = d + b * g := by omega
  refine ⟨hxc, ?_⟩
  rw [htot, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]

/-! ### Algorithm I (Type A, Odd Associated Length `2 * m + 1`, `m ≥ 3`) -/

/-- Recursive `1`-indexed step tuple `(x_i, y_i, z_i, c_i)` of Algorithm I for base `g`, target
`n`, and half-length `m`. Returns `(0, 0, 0, 0)` at `i = 0` and for `i ≥ m + 1` (so
`x_{m+1} = 0`), Step 1 at `i = 1`, Step 2 at `i = 2`, and Step `i` for `3 ≤ i ≤ m`. -/
def algIStep (g n m : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | 1 =>
    let x1 := initX1 g n
    let y1 := initY1 g n
    let z1 := initZ1 g n
    let c1 := (x1 + y1 + z1) / g
    (x1, y1, z1, c1)
  | 2 =>
    let (_, y1, z1, c1) := algIStep g n m 1
    let x2 :=
      if z1 + 1 ≤ digit g n (2 * m - 2) then
        modDigit g ((digit g n (2 * m - 1) : ℤ) - (y1 : ℤ))
      else
        modDigit g ((digit g n (2 * m - 1) : ℤ) - (y1 : ℤ) - 1)
    let y2 := modDigit g ((digit g n (2 * m - 2) : ℤ) - (z1 : ℤ) - 1)
    let z2 := modDigit g ((digit g n 1 : ℤ) - (x2 : ℤ) - (y2 : ℤ) - (c1 : ℤ))
    let c2 := (x2 + y2 + z2 + c1 - digit g n 1) / g
    (x2, y2, z2, c2)
  | k + 3 =>
    if k + 3 ≤ m then
      let (_, _, z_prev, c_prev) := algIStep g n m (k + 2)
      let i := k + 3
      let xi : ℕ := if z_prev + 1 ≤ digit g n (2 * m - i) then 1 else 0
      let yi := modDigit g ((digit g n (2 * m - i) : ℤ) - (z_prev : ℤ) - 1)
      let zi := modDigit g ((digit g n (i - 1) : ℤ) - (xi : ℤ) - (yi : ℤ) - (c_prev : ℤ))
      let ci := (xi + yi + zi + c_prev - digit g n (i - 1)) / g
      (xi, yi, zi, ci)
    else
      (0, 0, 0, 0)

/-- `1`-indexed digit sequence `x_i` (`1 ≤ i ≤ m + 1`) of the temporary palindrome `p₁` in
Algorithm I. -/
def algIX (g n m i : ℕ) : ℕ := (algIStep g n m i).1

/-- `1`-indexed digit sequence `y_i` (`1 ≤ i ≤ m`) of the temporary palindrome `p₂` in
Algorithm I. -/
def algIY (g n m i : ℕ) : ℕ := (algIStep g n m i).2.1

/-- `1`-indexed digit sequence `z_i` (`1 ≤ i ≤ m`) of the temporary palindrome `p₃` in
Algorithm I. -/
def algIZ (g n m i : ℕ) : ℕ := (algIStep g n m i).2.2.1

/-- `1`-indexed carry sequence `c_i` (`1 ≤ i ≤ m`) from column `i - 1` into column `i` in
Algorithm I. -/
def algIC (g n m i : ℕ) : ℕ := (algIStep g n m i).2.2.2

/-- Definitional expansion of `algIX`. -/
theorem algIX_def (g n m i : ℕ) : algIX g n m i = (algIStep g n m i).1 := by rfl

/-- Definitional expansion of `algIY`. -/
theorem algIY_def (g n m i : ℕ) : algIY g n m i = (algIStep g n m i).2.1 := by rfl

/-- Definitional expansion of `algIZ`. -/
theorem algIZ_def (g n m i : ℕ) : algIZ g n m i = (algIStep g n m i).2.2.1 := by rfl

/-- Definitional expansion of `algIC`. -/
theorem algIC_def (g n m i : ℕ) : algIC g n m i = (algIStep g n m i).2.2.2 := by rfl

@[simp] theorem algIX_zero (g n m : ℕ) : algIX g n m 0 = 0 := by rfl
@[simp] theorem algIY_zero (g n m : ℕ) : algIY g n m 0 = 0 := by rfl
@[simp] theorem algIZ_zero (g n m : ℕ) : algIZ g n m 0 = 0 := by rfl
@[simp] theorem algIC_zero (g n m : ℕ) : algIC g n m 0 = 0 := by rfl

/-- Step 1 formula for `x₁` in Algorithm I. -/
@[simp] theorem algIX_one (g n m : ℕ) : algIX g n m 1 = initX1 g n := by rfl

/-- Step 1 formula for `y₁` in Algorithm I. -/
@[simp] theorem algIY_one (g n m : ℕ) : algIY g n m 1 = initY1 g n := by rfl

/-- Step 1 formula for `z₁` in Algorithm I. -/
@[simp] theorem algIZ_one (g n m : ℕ) : algIZ g n m 1 = initZ1 g n := by rfl

/-- Step 1 formula for `c₁` in Algorithm I. -/
@[simp] theorem algIC_one (g n m : ℕ) :
    algIC g n m 1 = (initX1 g n + initY1 g n + initZ1 g n) / g := by rfl

/-- Step 2 formula for `x₂` in Algorithm I. -/
theorem algIX_two (g n m : ℕ) :
    algIX g n m 2 =
      if algIZ g n m 1 + 1 ≤ digit g n (2 * m - 2) then
        modDigit g ((digit g n (2 * m - 1) : ℤ) - (algIY g n m 1 : ℤ))
      else
        modDigit g ((digit g n (2 * m - 1) : ℤ) - (algIY g n m 1 : ℤ) - 1) := by rfl

/-- Step 2 formula for `y₂` in Algorithm I. -/
theorem algIY_two (g n m : ℕ) :
    algIY g n m 2 = modDigit g ((digit g n (2 * m - 2) : ℤ) - (algIZ g n m 1 : ℤ) - 1) := by rfl

/-- Step 2 formula for `z₂` in Algorithm I. -/
theorem algIZ_two (g n m : ℕ) :
    algIZ g n m 2 =
      modDigit g ((digit g n 1 : ℤ) - (algIX g n m 2 : ℤ) - (algIY g n m 2 : ℤ) -
        (algIC g n m 1 : ℤ)) := by rfl

/-- Step 2 formula for `c₂` in Algorithm I. -/
theorem algIC_two (g n m : ℕ) :
    algIC g n m 2 =
      (algIX g n m 2 + algIY g n m 2 + algIZ g n m 2 + algIC g n m 1 - digit g n 1) / g := by rfl

/-- Step `i` (`3 ≤ i ≤ m`) formula for `x_i` in Algorithm I. -/
theorem algIX_of_ge_three_le {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i ≤ m) :
    algIX g n m i =
      if algIZ g n m (i - 1) + 1 ≤ digit g n (2 * m - i) then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIX, algIZ, algIStep, him]

/-- Step `i` (`3 ≤ i ≤ m`) formula for `y_i` in Algorithm I. -/
theorem algIY_of_ge_three_le {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i ≤ m) :
    algIY g n m i =
      modDigit g ((digit g n (2 * m - i) : ℤ) - (algIZ g n m (i - 1) : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIY, algIZ, algIStep, him]

/-- Step `i` (`3 ≤ i ≤ m`) formula for `z_i` in Algorithm I. -/
theorem algIZ_of_ge_three_le {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i ≤ m) :
    algIZ g n m i =
      modDigit g ((digit g n (i - 1) : ℤ) - (algIX g n m i : ℤ) - (algIY g n m i : ℤ) -
        (algIC g n m (i - 1) : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIZ, algIX, algIY, algIC, algIStep, him]

/-- Step `i` (`3 ≤ i ≤ m`) formula for `c_i` in Algorithm I. -/
theorem algIC_of_ge_three_le {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i ≤ m) :
    algIC g n m i =
      (algIX g n m i + algIY g n m i + algIZ g n m i + algIC g n m (i - 1) -
        digit g n (i - 1)) / g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIC, algIX, algIY, algIZ, algIStep, him]

/-- Step `m + 1` (`3 ≤ m`) formula `x_{m+1} = 0` in Algorithm I. -/
theorem algIX_succ_m {g n m : ℕ} (hm : 3 ≤ m) : algIX g n m (m + 1) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hnot : ¬ (k + 4 ≤ k + 3) := by omega
  change (algIStep g n (k + 3) ((k + 1) + 3)).1 = 0
  simp [algIStep, hnot]

/-- Temporary odd-length (`2 * m + 1`) palindrome `p₁` produced after Step `m + 1` of
Algorithm I. -/
def algITempP1 (g n m : ℕ) : ℕ :=
  mkOddPalindrome g m (fun k ↦ algIX g n m (k + 1))

/-- Temporary even-length (`2 * m`) palindrome `p₂` produced after Step `m + 1` of Algorithm I. -/
def algITempP2 (g n m : ℕ) : ℕ :=
  mkEvenPalindrome g m (fun k ↦ algIY g n m (k + 1))

/-- Temporary odd-length (`2 * m - 1`) palindrome `p₃` produced after Step `m + 1` of
Algorithm I. -/
def algITempP3 (g n m : ℕ) : ℕ :=
  mkOddPalindrome g (m - 1) (fun k ↦ algIZ g n m (k + 1))

/-- Positional base-`g` digit `Δ_i` in column `i` of the temporary three-palindrome sum
`algITempP1 g n m + algITempP2 g n m + algITempP3 g n m`. -/
def algITempDelta (g n m i : ℕ) : ℕ :=
  digit g (algITempP1 g n m + algITempP2 g n m + algITempP3 g n m) i

/-- Definitional expansion of `algITempP1`. -/
theorem algITempP1_def (g n m : ℕ) :
    algITempP1 g n m = mkOddPalindrome g m (fun k ↦ algIX g n m (k + 1)) := by rfl

/-- Definitional expansion of `algITempP2`. -/
theorem algITempP2_def (g n m : ℕ) :
    algITempP2 g n m = mkEvenPalindrome g m (fun k ↦ algIY g n m (k + 1)) := by rfl

/-- Definitional expansion of `algITempP3`. -/
theorem algITempP3_def (g n m : ℕ) :
    algITempP3 g n m = mkOddPalindrome g (m - 1) (fun k ↦ algIZ g n m (k + 1)) := by rfl

/-- Definitional expansion of `algITempDelta`. -/
theorem algITempDelta_def (g n m i : ℕ) :
    algITempDelta g n m i =
      digit g (algITempP1 g n m + algITempP2 g n m + algITempP3 g n m) i := by rfl

private lemma algI_length_ge {g n m : ℕ} (hm : 3 ≤ m) (hL : assocP1Len g n = 2 * m + 1) :
    7 ≤ (Nat.digits g n).length := by
  cases hc : classifyType g n <;> simp [assocP1Len_def, hc] at hL <;> omega

private lemma algIX_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1)
    (hi1 : 1 ≤ i) (him : i ≤ m + 1) : algIX g n m i < g := by
  have hl : 7 ≤ (Nat.digits g n).length := algI_length_ge hm hL
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact (typeA_init_valid hg (by omega) hA).1.2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · rw [algIX_two]
      split_ifs <;> exact modDigit_lt (by omega) _
    · rcases eq_or_lt_of_le him with rfl | hilt
      · rw [algIX_succ_m hm]
        omega
      · rw [algIX_of_ge_three_le hi3 (by omega)]
        split_ifs <;> omega

private lemma algIY_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1)
    (hi1 : 1 ≤ i) (him : i ≤ m) : algIY g n m i < g := by
  have hl : 7 ≤ (Nat.digits g n).length := algI_length_ge hm hL
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact (typeA_init_valid hg (by omega) hA).2.1.2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · rw [algIY_two]
      exact modDigit_lt (by omega) _
    · rw [algIY_of_ge_three_le hi3 him]
      exact modDigit_lt (by omega) _

private lemma algIZ_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1)
    (hi1 : 1 ≤ i) (him : i ≤ m) : algIZ g n m i < g := by
  have hl : 7 ≤ (Nat.digits g n).length := algI_length_ge hm hL
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact (typeA_init_valid hg (by omega) hA).2.2.1.2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · rw [algIZ_two]
      exact modDigit_lt (by omega) _
    · rw [algIZ_of_ge_three_le hi3 him]
      exact modDigit_lt (by omega) _

private lemma algIY_ge_two_eq {g n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    algIY g n m k =
      modDigit g ((digit g n (2 * m - k) : ℤ) - (algIZ g n m (k - 1) : ℤ) - 1) := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · exact algIY_two g n m
  · exact algIY_of_ge_three_le hk3 hkm

private lemma algIC_spec {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1) :
    (∀ i ≤ m, algIC g n m i ≤ 2) ∧
      ∀ i, 1 ≤ i → i ≤ m →
        algIX g n m i + algIY g n m i + algIZ g n m i + algIC g n m (i - 1) =
          digit g n (i - 1) + algIC g n m i * g := by
  have hg0 : 0 < g := by omega
  have hl : 7 ≤ (Nat.digits g n).length := algI_length_ge hm hL
  have hinit := typeA_init_valid hg (by omega) hA
  have hstep : ∀ i, 1 ≤ i → i ≤ m → algIC g n m (i - 1) ≤ 2 →
      algIC g n m i ≤ 2 ∧
        algIX g n m i + algIY g n m i + algIZ g n m i + algIC g n m (i - 1) =
          digit g n (i - 1) + algIC g n m i * g := by
    intro i hi1 him hc_prev
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rw [algIX_one, algIY_one, algIZ_one, algIC_zero, algIC_one, Nat.add_zero]
      have hmod := hinit.2.2.2
      have hdiv := (Nat.mod_add_div (initX1 g n + initY1 g n + initZ1 g n) g).symm
      rw [hmod, mul_comm] at hdiv
      have hx := hinit.1.2
      have hy := hinit.2.1.2
      have hz := hinit.2.2.1.2
      exact ⟨Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)), hdiv⟩
    · rcases eq_or_ne i 2 with rfl | hi_ne2
      · have hc1 : algIC g n m 1 ≤ 2 := hc_prev
        have hx : algIX g n m 2 < g := algIX_lt hg hm hA hL (by omega) (by omega)
        have hy : algIY g n m 2 < g := algIY_lt hg hm hA hL (by omega) (by omega)
        have hz : algIZ g n m 2 < g := algIZ_lt hg hm hA hL (by omega) (by omega)
        have hd : digit g n 1 < g := digit_lt hg0 n 1
        have hms := modDigit_step_eq hg0 hd (A := algIX g n m 2 + algIY g n m 2 + algIC g n m 1)
        have hz_eq : algIZ g n m 2 = modDigit g ((digit g n 1 : ℤ) -
            ((algIX g n m 2 + algIY g n m 2 + algIC g n m 1 : ℕ) : ℤ)) := by
          rw [algIZ_two]; push_cast; ring_nf
        have hc_eq : algIC g n m 2 =
            (algIX g n m 2 + algIY g n m 2 + algIC g n m 1 + algIZ g n m 2 - digit g n 1) / g := by
          rw [algIC_two]; ring_nf
        rw [← hz_eq, ← hc_eq] at hms
        refine ⟨?_, by linarith [hms.1]⟩
        rw [← hms.2.2]
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      · have hi3 : 3 ≤ i := by omega
        have hx : algIX g n m i < g := algIX_lt hg hm hA hL (by omega) (by omega)
        have hy : algIY g n m i < g := algIY_lt hg hm hA hL (by omega) him
        have hz : algIZ g n m i < g := algIZ_lt hg hm hA hL (by omega) him
        have hd : digit g n (i - 1) < g := digit_lt hg0 n (i - 1)
        have hms := modDigit_step_eq hg0 hd
          (A := algIX g n m i + algIY g n m i + algIC g n m (i - 1))
        have hz_eq : algIZ g n m i = modDigit g ((digit g n (i - 1) : ℤ) -
            ((algIX g n m i + algIY g n m i + algIC g n m (i - 1) : ℕ) : ℤ)) := by
          rw [algIZ_of_ge_three_le hi3 him]; push_cast; ring_nf
        have hc_eq : algIC g n m i =
            (algIX g n m i + algIY g n m i + algIC g n m (i - 1) + algIZ g n m i -
              digit g n (i - 1)) / g := by
          rw [algIC_of_ge_three_le hi3 him]; ring_nf
        rw [← hz_eq, ← hc_eq] at hms
        refine ⟨?_, by linarith [hms.1]⟩
        rw [← hms.2.2]
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have hbound : ∀ i ≤ m, algIC g n m i ≤ 2 := by
    intro i hi
    induction i with
    | zero => simp
    | succ k ih => exact (hstep (k + 1) (by omega) hi (ih (by omega))).1
  exact ⟨hbound, fun i hi1 him ↦ (hstep i hi1 him (hbound (i - 1) (by omega))).2⟩

private lemma algI_top_step {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1) :
    let b2 := if initZ1 g n + 1 ≤ digit g n (2 * m - 2) then 0 else 1
    let c_top := (algIX g n m 2 + initY1 g n + b2) / g
    (algIX g n m 2 + initY1 g n + b2) % g = digit g n (2 * m - 1) ∧
      (initX1 g n + c_top) % g = digit g n (2 * m) ∧
      (initX1 g n + c_top) / g = digit g n (2 * m + 1) ∧
      n < g ^ (2 * m + 2) := by
  have hl : 7 ≤ (Nat.digits g n).length := algI_length_ge hm hL
  set b2 := if initZ1 g n + 1 ≤ digit g n (2 * m - 2) then 0 else 1
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have htop := typeA_top_columns hg (by omega) hA hb2
  dsimp only at htop
  rw [hL, show 2 * m + 1 - 2 = 2 * m - 1 by omega, show 2 * m + 1 - 1 = 2 * m by omega] at htop
  have hx2_eq : algIX g n m 2 =
      modDigit g ((digit g n (2 * m - 1) : ℤ) - (initY1 g n : ℤ) - (b2 : ℤ)) := by
    rw [algIX_two, algIY_one, algIZ_one]
    dsimp [b2]
    split_ifs <;> simp
  rw [← hx2_eq] at htop
  exact ⟨htop.2.1, htop.2.2.1, htop.2.2.2.1, htop.2.2.2.2⟩

/-- Reusable upper-half column propagation for any palindrome triple `(p₁, p₂, p₃)` whose outer
half-word digits `x'_1..x'_m`, `y'_1..y'_{m-1}`, `z'_1..z'_{m-1}` agree with `(algIX, algIY, algIZ)`
and whose carry entering column `m + 1` matches `if z_{m-1} + 1 ≤ δ_m then 0 else 1`. -/
private theorem algI_upper_from_carry {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1)
    {x' y' z' : ℕ → ℕ}
    (hx_lt : ∀ i, 1 ≤ i → i ≤ m + 1 → x' i < g)
    (hy_lt : ∀ i, 1 ≤ i → i ≤ m → y' i < g)
    (hz_lt : ∀ i, 1 ≤ i → i ≤ m → z' i < g)
    (hx_eq : ∀ i, 1 ≤ i → i ≤ m → x' i = algIX g n m i)
    (hy_eq : ∀ i, 1 ≤ i → i ≤ m - 1 → y' i = algIY g n m i)
    (hz_eq : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i = algIZ g n m i) :
    let p₁ := mkOddPalindrome g m (fun k ↦ x' (k + 1))
    let p₂ := mkEvenPalindrome g m (fun k ↦ y' (k + 1))
    let p₃ := mkOddPalindrome g (m - 1) (fun k ↦ z' (k + 1))
    sumCarry3 g p₁ p₂ p₃ (m + 1) =
        (if algIZ g n m (m - 1) + 1 ≤ digit g n m then 0 else 1) →
      ∀ j, m + 1 ≤ j → digit g (p₁ + p₂ + p₃) j = digit g n j := by
  dsimp only
  set p₁ := mkOddPalindrome g m (fun k ↦ x' (k + 1))
  set p₂ := mkEvenPalindrome g m (fun k ↦ y' (k + 1))
  set p₃ := mkOddPalindrome g (m - 1) (fun k ↦ z' (k + 1))
  have hg0 : 0 < g := by omega
  have hdp1 : ∀ j, digit g p₁ j =
      if j < 2 * m + 1 then x' (min j (2 * m - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ hx_lt (k + 1) (by omega) (by omega))
  have hdp2 : ∀ j, digit g p₂ j =
      if j < 2 * m then y' (min j (2 * m - 1 - j) + 1) else 0 :=
    digit_mkEvenPalindrome hg0 (fun k hk ↦ hy_lt (k + 1) (by omega) (by omega))
  have hdp3 : ∀ j, digit g p₃ j =
      if j < 2 * (m - 1) + 1 then z' (min j (2 * (m - 1) - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ hz_lt (k + 1) (by omega) (by omega))
  intro hcm1
  have hprop : ∀ t ≤ m - 2,
      sumCarry3 g p₁ p₂ p₃ (m + 1 + t) =
          (if algIZ g n m (m - 1 - t) + 1 ≤ digit g n (m + t) then 0 else 1) ∧
        ∀ s < t, digit g (p₁ + p₂ + p₃) (m + 1 + s) = digit g n (m + 1 + s) := by
    intro t ht
    induction t with
    | zero =>
      simpa using hcm1
    | succ t ih =>
      obtain ⟨hcarry, hprev⟩ := ih (by omega)
      set j := m + 1 + t
      set k := m - 1 - t
      have hk2 : 2 ≤ k := by omega
      have hkm1 : k ≤ m - 1 := by omega
      have hx_k1 : x' (k + 1) = algIX g n m (k + 1) := hx_eq (k + 1) (by omega) (by omega)
      have hy_k : y' k = algIY g n m k := hy_eq k (by omega) hkm1
      have hz_k1 : z' (k - 1) = algIZ g n m (k - 1) := hz_eq (k - 1) (by omega) (by omega)
      have hp1j : digit g p₁ j = algIX g n m (k + 1) := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega),
          show min j (2 * m - j) + 1 = k + 1 by omega, hx_k1]
      have hp2j : digit g p₂ j = algIY g n m k := by
        rw [hdp2, ite_eq_left_iff.mpr (by omega),
          show min j (2 * m - 1 - j) + 1 = k by omega, hy_k]
      have hp3j : digit g p₃ j = algIZ g n m (k - 1) := by
        rw [hdp3, ite_eq_left_iff.mpr (by omega),
          show min j (2 * (m - 1) - j) + 1 = k - 1 by omega, hz_k1]
      have hx_step : algIX g n m (k + 1) + sumCarry3 g p₁ p₂ p₃ j = 1 := by
        rw [algIX_of_ge_three_le (by omega) (by omega), hcarry,
          show k + 1 - 1 = m - 1 - t by omega, show 2 * m - (k + 1) = m + t by omega]
        split_ifs <;> omega
      have hyz : algIY g n m k + algIZ g n m (k - 1) + 1 =
          digit g n j + (if algIZ g n m (k - 1) + 1 ≤ digit g n j then 0 else 1) * g := by
        rw [algIY_ge_two_eq hk2 (by omega), show 2 * m - k = j by omega]
        exact y_step_eq hg0 (digit_lt hg0 n j) (algIZ_lt hg hm hA hL (by omega) (by omega))
      have htot : digit g p₁ j + digit g p₂ j + digit g p₃ j + sumCarry3 g p₁ p₂ p₃ j =
          digit g n j + (if algIZ g n m (k - 1) + 1 ≤ digit g n j then 0 else 1) * g := by
        rw [hp1j, hp2j, hp3j]
        linarith
      have hd_lt : digit g n j < g := digit_lt hg0 n j
      have hdj : digit g (p₁ + p₂ + p₃) j = digit g n j := by
        rw [digit_add3_eq hg0, htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt]
      have hcj : sumCarry3 g p₁ p₂ p₃ (j + 1) =
          if algIZ g n m (k - 1) + 1 ≤ digit g n j then 0 else 1 := by
        rw [sumCarry3_succ hg0, htot, Nat.add_mul_div_right _ _ hg0,
          Nat.div_eq_of_lt hd_lt, Nat.zero_add]
      refine ⟨?_, fun s hs ↦ ?_⟩
      · simpa [j, k, show m + 1 + (t + 1) = m + 1 + t + 1 by omega,
          show m - 1 - (t + 1) = m - 1 - t - 1 by omega,
          show m + (t + 1) = m + 1 + t by omega] using hcj
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hslt
        · exact hdj
        · exact hprev s hslt
  obtain ⟨hc_2m1, hmid⟩ := hprop (m - 2) le_rfl
  rw [show m + 1 + (m - 2) = 2 * m - 1 by omega, show m - 1 - (m - 2) = 1 by omega,
    show m + (m - 2) = 2 * m - 2 by omega, algIZ_one] at hc_2m1
  obtain ⟨htop1, htop2, htop3, hn_lt⟩ := algI_top_step hg hm hA hL
  set b2 := if initZ1 g n + 1 ≤ digit g n (2 * m - 2) then 0 else 1
  set c_top := (algIX g n m 2 + initY1 g n + b2) / g
  have hcol_2m1 : digit g p₁ (2 * m - 1) + digit g p₂ (2 * m - 1) + digit g p₃ (2 * m - 1) +
      sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = algIX g n m 2 + initY1 g n + b2 := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 1) (2 * m - (2 * m - 1)) + 1 = 2 by omega, hx_eq 2 (by omega) (by omega),
      hdp2, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 1) (2 * m - 1 - (2 * m - 1)) + 1 = 1 by omega,
      hy_eq 1 le_rfl (by omega), algIY_one,
      hdp3, ite_eq_right_iff.mpr (by omega), hc_2m1]
    omega
  have hd_2m1 : digit g (p₁ + p₂ + p₃) (2 * m - 1) = digit g n (2 * m - 1) := by
    rw [digit_add3_eq hg0, hcol_2m1, htop1]
  have hc_2m : sumCarry3 g p₁ p₂ p₃ (2 * m) = c_top := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega, sumCarry3_succ hg0, hcol_2m1]
  have hcol_2m : digit g p₁ (2 * m) + digit g p₂ (2 * m) + digit g p₃ (2 * m) +
      sumCarry3 g p₁ p₂ p₃ (2 * m) = initX1 g n + c_top := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega), show min (2 * m) (2 * m - 2 * m) + 1 = 1 by omega,
      hx_eq 1 le_rfl (by omega), algIX_one, hdp2, ite_eq_right_iff.mpr (by omega),
      hdp3, ite_eq_right_iff.mpr (by omega), hc_2m]
    omega
  have hd_2m : digit g (p₁ + p₂ + p₃) (2 * m) = digit g n (2 * m) := by
    rw [digit_add3_eq hg0, hcol_2m, htop2]
  have hc_2m1_top : sumCarry3 g p₁ p₂ p₃ (2 * m + 1) = digit g n (2 * m + 1) := by
    rw [sumCarry3_succ hg0, hcol_2m, htop3]
  have hd_2m1_top : digit g (p₁ + p₂ + p₃) (2 * m + 1) = digit g n (2 * m + 1) := by
    rw [digit_add3_eq hg0, hdp1, ite_eq_right_iff.mpr (by omega),
      hdp2, ite_eq_right_iff.mpr (by omega), hdp3, ite_eq_right_iff.mpr (by omega),
      hc_2m1_top, Nat.zero_add, Nat.mod_eq_of_lt (digit_lt hg0 n (2 * m + 1))]
  have hc_zero_above : ∀ r, sumCarry3 g p₁ p₂ p₃ (2 * m + 2 + r) = 0 := by
    intro r
    induction r with
    | zero =>
      rw [show 2 * m + 2 + 0 = (2 * m + 1) + 1 by omega, sumCarry3_succ hg0,
        hdp1, ite_eq_right_iff.mpr (by omega), hdp2, ite_eq_right_iff.mpr (by omega),
        hdp3, ite_eq_right_iff.mpr (by omega), hc_2m1_top, Nat.zero_add,
        Nat.div_eq_of_lt (digit_lt hg0 n (2 * m + 1))]
    | succ r ih =>
      rw [show 2 * m + 2 + (r + 1) = (2 * m + 2 + r) + 1 by omega, sumCarry3_succ hg0,
        hdp1, ite_eq_right_iff.mpr (by omega), hdp2, ite_eq_right_iff.mpr (by omega),
        hdp3, ite_eq_right_iff.mpr (by omega), ih]
      simp
  intro j hj
  rcases lt_or_ge j (2 * m - 1) with hj1 | hj1
  · have hsub : j = m + 1 + (j - (m + 1)) := by omega
    rw [hsub]
    exact hmid (j - (m + 1)) (by omega)
  · rcases eq_or_ne j (2 * m - 1) with rfl | hj2
    · exact hd_2m1
    · rcases eq_or_ne j (2 * m) with rfl | hj3
      · exact hd_2m
      · rcases eq_or_ne j (2 * m + 1) with rfl | hj4
        · exact hd_2m1_top
        · have hj_ge : 2 * m + 2 ≤ j := by omega
          have hcr := hc_zero_above (j - (2 * m + 2))
          rw [show 2 * m + 2 + (j - (2 * m + 2)) = j by omega] at hcr
          have hnj : n < g ^ j := hn_lt.trans_le (Nat.pow_le_pow_right hg0 hj_ge)
          rw [digit_add3_eq hg0, hdp1, ite_eq_right_iff.mpr (by omega),
            hdp2, ite_eq_right_iff.mpr (by omega), hdp3, ite_eq_right_iff.mpr (by omega),
            hcr, digit_eq_zero_of_lt hnj]
          simp

private lemma algI_temp_carry_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1) :
    ∀ i ≤ m, sumCarry3 g (algITempP1 g n m) (algITempP2 g n m) (algITempP3 g n m) i =
      algIC g n m i := by
  have hg0 : 0 < g := by omega
  obtain ⟨_, hstep⟩ := algIC_spec hg hm hA hL
  set p₁ := algITempP1 g n m
  set p₂ := algITempP2 g n m
  set p₃ := algITempP3 g n m
  have hdp1 : ∀ j, digit g p₁ j =
      if j < 2 * m + 1 then algIX g n m (min j (2 * m - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ algIX_lt hg hm hA hL (by omega) (by omega))
  have hdp2 : ∀ j, digit g p₂ j =
      if j < 2 * m then algIY g n m (min j (2 * m - 1 - j) + 1) else 0 :=
    digit_mkEvenPalindrome hg0 (fun k hk ↦ algIY_lt hg hm hA hL (by omega) (by omega))
  have hdp3 : ∀ j, digit g p₃ j =
      if j < 2 * (m - 1) + 1 then algIZ g n m (min j (2 * (m - 1) - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ algIZ_lt hg hm hA hL (by omega) (by omega))
  intro i hi
  induction i with
  | zero => simp [sumCarry3_zero hg0]
  | succ i ih =>
    rw [sumCarry3_succ hg0, ih (by omega),
      hdp1, ite_eq_left_iff.mpr (by omega), show min i (2 * m - i) + 1 = i + 1 by omega,
      hdp2, ite_eq_left_iff.mpr (by omega), show min i (2 * m - 1 - i) + 1 = i + 1 by omega,
      hdp3, ite_eq_left_iff.mpr (by omega), show min i (2 * (m - 1) - i) + 1 = i + 1 by omega]
    have hs := hstep (i + 1) (by omega) hi
    rw [Nat.add_sub_cancel] at hs
    rw [hs, Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n i), Nat.zero_add]

/-- Lower-half digit equality for Algorithm I's temporary configuration: `Δ_i = δ_i` for every
`i < m` (`5 ≤ g`, `3 ≤ m`, Type A with `assocP1Len g n = 2 * m + 1`). -/
theorem algI_temp_digit_eq_of_lt {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1) :
    ∀ i < m, algITempDelta g n m i = digit g n i := by
  have hg0 : 0 < g := by omega
  obtain ⟨_, hstep⟩ := algIC_spec hg hm hA hL
  have hcarry := algI_temp_carry_eq hg hm hA hL
  intro i hi
  rw [algITempDelta_def, digit_add3_eq hg0, hcarry i (by omega),
    algITempP1_def, digit_mkOddPalindrome hg0
      (fun k hk ↦ algIX_lt hg hm hA hL (by omega) (by omega)),
    ite_eq_left_iff.mpr (by omega), show min i (2 * m - i) + 1 = i + 1 by omega,
    algITempP2_def, digit_mkEvenPalindrome hg0
      (fun k hk ↦ algIY_lt hg hm hA hL (by omega) (by omega)),
    ite_eq_left_iff.mpr (by omega), show min i (2 * m - 1 - i) + 1 = i + 1 by omega,
    algITempP3_def, digit_mkOddPalindrome hg0
      (fun k hk ↦ algIZ_lt hg hm hA hL (by omega) (by omega)),
    ite_eq_left_iff.mpr (by omega), show min i (2 * (m - 1) - i) + 1 = i + 1 by omega]
  have hs := hstep (i + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hs
  rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (digit_lt hg0 n i)]

/-- Inductive upper-half digit propagation for Algorithm I's temporary configuration: for any
`i < m`, if `Δ_{m + i} = δ_{m + i}`, then `Δ_{m + i + 1} = δ_{m + i + 1}`. -/
theorem algI_temp_digit_succ_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1) :
    ∀ i < m, algITempDelta g n m (m + i) = digit g n (m + i) →
      algITempDelta g n m (m + i + 1) = digit g n (m + i + 1) := by
  have hg0 : 0 < g := by omega
  set p₁ := algITempP1 g n m
  set p₂ := algITempP2 g n m
  set p₃ := algITempP3 g n m
  have hdp1 : ∀ j, digit g p₁ j =
      if j < 2 * m + 1 then algIX g n m (min j (2 * m - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ algIX_lt hg hm hA hL (by omega) (by omega))
  have hdp2 : ∀ j, digit g p₂ j =
      if j < 2 * m then algIY g n m (min j (2 * m - 1 - j) + 1) else 0 :=
    digit_mkEvenPalindrome hg0 (fun k hk ↦ algIY_lt hg hm hA hL (by omega) (by omega))
  have hdp3 : ∀ j, digit g p₃ j =
      if j < 2 * (m - 1) + 1 then algIZ g n m (min j (2 * (m - 1) - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ algIZ_lt hg hm hA hL (by omega) (by omega))
  obtain ⟨htop1, htop2, _, _⟩ := algI_top_step hg hm hA hL
  intro i hi hmi
  rw [algITempDelta_def] at hmi ⊢
  rcases le_or_gt i (m - 2) with hi_le | hi_gt
  · -- Cases `0 ≤ i ≤ m - 2` (covers `i = 0`, `1 ≤ i ≤ m - 3`, and `i = m - 2` uniformly)
    set k := m - i
    have hk2 : 2 ≤ k := by omega
    have hkm : k ≤ m := by omega
    have hp1_cur : digit g p₁ (m + i) = algIX g n m (k + 1) := by
      rw [hdp1, ite_eq_left_iff.mpr (by omega),
        show min (m + i) (2 * m - (m + i)) + 1 = k + 1 by omega]
    have hp2_cur : digit g p₂ (m + i) = algIY g n m k := by
      rw [hdp2, ite_eq_left_iff.mpr (by omega),
        show min (m + i) (2 * m - 1 - (m + i)) + 1 = k by omega]
    have hp3_cur : digit g p₃ (m + i) = algIZ g n m (k - 1) := by
      rw [hdp3, ite_eq_left_iff.mpr (by omega),
        show min (m + i) (2 * (m - 1) - (m + i)) + 1 = k - 1 by omega]
    have hx_le : algIX g n m (k + 1) ≤ 1 := by
      rcases eq_or_lt_of_le hkm with hkeq | hklt
      · rw [hkeq, algIX_succ_m hm]; omega
      · rw [algIX_of_ge_three_le (by omega) (by omega)]; split_ifs <;> omega
    set bk := if algIZ g n m (k - 1) + 1 ≤ digit g n (m + i) then 0 else 1
    have hyz : algIY g n m k + algIZ g n m (k - 1) + 1 = digit g n (m + i) + bk * g := by
      rw [algIY_ge_two_eq hk2 hkm, show 2 * m - k = m + i by omega]
      exact y_step_eq hg0 (digit_lt hg0 n (m + i)) (algIZ_lt hg hm hA hL (by omega) (by omega))
    rw [digit_add3_eq hg0, hp1_cur, hp2_cur, hp3_cur] at hmi
    have hmod_cur : (algIX g n m (k + 1) + (algIY g n m k + algIZ g n m (k - 1)) +
        sumCarry3 g p₁ p₂ p₃ (m + i)) % g = digit g n (m + i) := by
      simpa [Nat.add_assoc] using hmi
    obtain ⟨_, hdiv_cur⟩ := sum_eq_one_of_mod_eq hg (digit_lt hg0 n (m + i)) hx_le
      (sumCarry3_le_two hg0) hyz hmod_cur
    have hc_next : sumCarry3 g p₁ p₂ p₃ (m + i + 1) = bk := by
      rw [sumCarry3_succ hg0, hp1_cur, hp2_cur, hp3_cur]
      simpa [Nat.add_assoc] using hdiv_cur
    rcases eq_or_lt_of_le hi_le with rfl | hi_lt
    · -- `i = m - 2`, column `2 * m - 1`
      have hidx : m + (m - 2) + 1 = 2 * m - 1 := by omega
      have hbk_eq : bk = (if initZ1 g n + 1 ≤ digit g n (2 * m - 2) then 0 else 1) := by
        dsimp [bk, k]
        rw [show m - (m - 2) - 1 = 1 by omega, show m + (m - 2) = 2 * m - 2 by omega, algIZ_one]
      have hc_2m1 : sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = bk := by
        rw [← hidx]; exact hc_next
      rw [hidx, digit_add3_eq hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 1) (2 * m - (2 * m - 1)) + 1 = 2 by omega,
        hdp2, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 1) (2 * m - 1 - (2 * m - 1)) + 1 = 1 by omega, algIY_one,
        hdp3, ite_eq_right_iff.mpr (by omega), hc_2m1, hbk_eq, Nat.add_zero]
      exact htop1
    · -- `0 ≤ i ≤ m - 3`, column `m + i + 1` (`k ≥ 3`)
      have hx_k : algIX g n m k + bk = 1 := by
        rw [algIX_of_ge_three_le (by omega) hkm, show 2 * m - k = m + i by omega]
        dsimp [bk]; split_ifs <;> omega
      have hyz_next : algIY g n m (k - 1) + algIZ g n m (k - 2) + 1 =
          digit g n (m + i + 1) +
            (if algIZ g n m (k - 2) + 1 ≤ digit g n (m + i + 1) then 0 else 1) * g := by
        rw [algIY_ge_two_eq (by omega) (by omega), show 2 * m - (k - 1) = m + i + 1 by omega,
          show k - 1 - 1 = k - 2 by omega]
        exact y_step_eq hg0 (digit_lt hg0 n (m + i + 1))
          (algIZ_lt hg hm hA hL (by omega) (by omega))
      rw [digit_add3_eq hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (m + i + 1) (2 * m - (m + i + 1)) + 1 = k by omega,
        hdp2, ite_eq_left_iff.mpr (by omega),
        show min (m + i + 1) (2 * m - 1 - (m + i + 1)) + 1 = k - 1 by omega,
        hdp3, ite_eq_left_iff.mpr (by omega),
        show min (m + i + 1) (2 * (m - 1) - (m + i + 1)) + 1 = k - 2 by omega, hc_next]
      have htot : algIX g n m k + algIY g n m (k - 1) + algIZ g n m (k - 2) + bk =
          digit g n (m + i + 1) +
            (if algIZ g n m (k - 2) + 1 ≤ digit g n (m + i + 1) then 0 else 1) * g := by
        linarith
      rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (digit_lt hg0 n (m + i + 1))]
  · -- Case `i = m - 1`, column `2 * m - 1` → `2 * m`
    have hi_eq : i = m - 1 := by omega
    subst hi_eq
    have hidx1 : m + (m - 1) = 2 * m - 1 := by omega
    have hidx2 : m + (m - 1) + 1 = 2 * m := by omega
    rw [hidx1, digit_add3_eq hg0,
      hdp1, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 1) (2 * m - (2 * m - 1)) + 1 = 2 by omega,
      hdp2, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 1) (2 * m - 1 - (2 * m - 1)) + 1 = 1 by omega, algIY_one,
      hdp3, ite_eq_right_iff.mpr (by omega), Nat.add_zero] at hmi
    set b2 := if initZ1 g n + 1 ≤ digit g n (2 * m - 2) then 0 else 1
    have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
    have hc_eq : sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = b2 :=
      eq_of_add_mod_eq_of_small hg (sumCarry3_le_two hg0) hb2 (hmi.trans htop1.symm)
    have hc_2m : sumCarry3 g p₁ p₂ p₃ (2 * m) = (algIX g n m 2 + initY1 g n + b2) / g := by
      rw [show 2 * m = (2 * m - 1) + 1 by omega, sumCarry3_succ hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 1) (2 * m - (2 * m - 1)) + 1 = 2 by omega,
        hdp2, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 1) (2 * m - 1 - (2 * m - 1)) + 1 = 1 by omega, algIY_one,
        hdp3, ite_eq_right_iff.mpr (by omega), hc_eq, Nat.add_zero]
    rw [hidx2, digit_add3_eq hg0,
      hdp1, ite_eq_left_iff.mpr (by omega),
      show min (2 * m) (2 * m - 2 * m) + 1 = 1 by omega, algIX_one,
      hdp2, ite_eq_right_iff.mpr (by omega),
      hdp3, ite_eq_right_iff.mpr (by omega), hc_2m]
    simp only [Nat.add_zero]
    exact htop2

/-- If the central digit `Δ_m` of Algorithm I's temporary configuration matches `δ_m`, then the
three temporary palindromes already sum to `n`. -/
theorem algI_temp_sum_eq_of_digit_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1)
    (hdm : algITempDelta g n m m = digit g n m) :
    n = algITempP1 g n m + algITempP2 g n m + algITempP3 g n m := by
  have hg0 : 0 < g := by omega
  set p₁ := algITempP1 g n m
  set p₂ := algITempP2 g n m
  set p₃ := algITempP3 g n m
  have hp1_m : digit g p₁ m = 0 := by
    dsimp only [p₁]
    rw [algITempP1_def, digit_mkOddPalindrome hg0
      (fun k hk ↦ algIX_lt hg hm hA hL (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega), show min m (2 * m - m) + 1 = m + 1 by omega,
      algIX_succ_m hm]
  have hp2_m : digit g p₂ m = algIY g n m m := by
    dsimp only [p₂]
    rw [algITempP2_def, digit_mkEvenPalindrome hg0
      (fun k hk ↦ algIY_lt hg hm hA hL (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega), show min m (2 * m - 1 - m) + 1 = m by omega]
  have hp3_m : digit g p₃ m = algIZ g n m (m - 1) := by
    dsimp only [p₃]
    rw [algITempP3_def, digit_mkOddPalindrome hg0
      (fun k hk ↦ algIZ_lt hg hm hA hL (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega), show min m (2 * (m - 1) - m) + 1 = m - 1 by omega]
  set bm := if algIZ g n m (m - 1) + 1 ≤ digit g n m then 0 else 1
  have hyz : algIY g n m m + algIZ g n m (m - 1) + 1 = digit g n m + bm * g := by
    rw [algIY_ge_two_eq (by omega) le_rfl, show 2 * m - m = m by omega]
    exact y_step_eq hg0 (digit_lt hg0 n m) (algIZ_lt hg hm hA hL (by omega) (by omega))
  rw [algITempDelta_def, digit_add3_eq hg0, hp1_m, hp2_m, hp3_m] at hdm
  have hmod_m : (0 + (algIY g n m m + algIZ g n m (m - 1)) + sumCarry3 g p₁ p₂ p₃ m) % g =
      digit g n m := by
    simpa [Nat.add_assoc] using hdm
  obtain ⟨_, hdiv_m⟩ := sum_eq_one_of_mod_eq (x := 0) hg (digit_lt hg0 n m) (Nat.zero_le 1)
    (sumCarry3_le_two hg0) hyz hmod_m
  have hcm1 : sumCarry3 g p₁ p₂ p₃ (m + 1) = bm := by
    rw [sumCarry3_succ hg0, hp1_m, hp2_m, hp3_m]
    simpa [Nat.add_assoc] using hdiv_m
  have hupper := algI_upper_from_carry hg hm hA hL
    (fun i hi1 him ↦ algIX_lt hg hm hA hL hi1 him)
    (fun i hi1 him ↦ algIY_lt hg hm hA hL hi1 him)
    (fun i hi1 him ↦ algIZ_lt hg hm hA hL hi1 him)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hcm1
  refine eq_of_forall_digit_eq (g := g) (by omega) fun j ↦ ?_
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · exact (algI_temp_digit_eq_of_lt hg hm hA hL j hlt).symm
  · rw [digit_add3_eq hg0, hp1_m, hp2_m, hp3_m]
    exact hdm.symm
  · exact (hupper j hgt).symm

/-! #### Adjustments I.1–I.3 and Final Palindromes for Algorithm I -/

/-- Adjusted `1`-indexed digit sequence `x'_i` (`1 ≤ i ≤ m + 1`) of `p₁` in Algorithm I: sets
`x'_{m+1} = 1` when `c_m = 0` (Adjustment I.2) or `c_m = 2` (Adjustment I.3), and keeps
`x'_{m+1} = 0` when `c_m = 1` (Adjustment I.1). -/
def algIAdjX (g n m i : ℕ) : ℕ :=
  if i = m + 1 then
    if algIC g n m m = 1 then 0 else 1
  else
    algIX g n m i

/-- Adjusted `1`-indexed digit sequence `y'_i` (`1 ≤ i ≤ m`) of `p₂` in Algorithm I: decrements
`y_m` by `1` when `c_m = 2` (Adjustment I.3). -/
def algIAdjY (g n m i : ℕ) : ℕ :=
  if i = m ∧ algIC g n m m = 2 then algIY g n m m - 1 else algIY g n m i

/-- Adjusted `1`-indexed digit sequence `z'_i` (`1 ≤ i ≤ m`) of `p₃` in Algorithm I: sets `z'_m` to
`0` when `c_m = 2` (Adjustment I.3). -/
def algIAdjZ (g n m i : ℕ) : ℕ :=
  if i = m ∧ algIC g n m m = 2 then 0 else algIZ g n m i

/-- Final odd-length (`2 * m + 1`) palindrome `p₁` produced by Algorithm I. -/
def algIP1 (g n m : ℕ) : ℕ :=
  mkOddPalindrome g m (fun k ↦ algIAdjX g n m (k + 1))

/-- Final even-length (`2 * m`) palindrome `p₂` produced by Algorithm I. -/
def algIP2 (g n m : ℕ) : ℕ :=
  mkEvenPalindrome g m (fun k ↦ algIAdjY g n m (k + 1))

/-- Final odd-length (`2 * m - 1`) palindrome `p₃` produced by Algorithm I. -/
def algIP3 (g n m : ℕ) : ℕ :=
  mkOddPalindrome g (m - 1) (fun k ↦ algIAdjZ g n m (k + 1))

/-- Definitional expansion of `algIAdjX`. -/
theorem algIAdjX_def (g n m i : ℕ) :
    algIAdjX g n m i =
      if i = m + 1 then (if algIC g n m m = 1 then 0 else 1) else algIX g n m i := by rfl

/-- Definitional expansion of `algIAdjY`. -/
theorem algIAdjY_def (g n m i : ℕ) :
    algIAdjY g n m i =
      if i = m ∧ algIC g n m m = 2 then algIY g n m m - 1 else algIY g n m i := by rfl

/-- Definitional expansion of `algIAdjZ`. -/
theorem algIAdjZ_def (g n m i : ℕ) :
    algIAdjZ g n m i =
      if i = m ∧ algIC g n m m = 2 then 0 else algIZ g n m i := by rfl

/-- Definitional expansion of `algIP1`. -/
theorem algIP1_def (g n m : ℕ) :
    algIP1 g n m = mkOddPalindrome g m (fun k ↦ algIAdjX g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIP2`. -/
theorem algIP2_def (g n m : ℕ) :
    algIP2 g n m = mkEvenPalindrome g m (fun k ↦ algIAdjY g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIP3`. -/
theorem algIP3_def (g n m : ℕ) :
    algIP3 g n m = mkOddPalindrome g (m - 1) (fun k ↦ algIAdjZ g n m (k + 1)) := by rfl

private lemma algI_cm_two_invariants {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1)
    (hcm : algIC g n m m = 2) :
    1 ≤ algIY g n m m ∧ algIZ g n m m = g - 1 := by
  have hg0 : 0 < g := by omega
  obtain ⟨hc_le, hstep⟩ := algIC_spec hg hm hA hL
  have hsm := hstep m (by omega) le_rfl
  rw [hcm] at hsm
  have hc_prev : algIC g n m (m - 1) ≤ 2 := hc_le (m - 1) (by omega)
  have hz_lt : algIZ g n m m < g := algIZ_lt hg hm hA hL (by omega) le_rfl
  have hy_lt : algIY g n m m < g := algIY_lt hg hm hA hL (by omega) le_rfl
  have hxy_le : algIX g n m m + algIY g n m m ≤ g - 1 := by
    rw [algIX_of_ge_three_le hm le_rfl, algIY_of_ge_three_le hm le_rfl,
      show 2 * m - m = m by omega]
    split_ifs with hle
    · have hy_eq : modDigit g ((digit g n m : ℤ) - (algIZ g n m (m - 1) : ℤ) - 1) =
          digit g n m - algIZ g n m (m - 1) - 1 := by
        have hd_lt : digit g n m < g := digit_lt hg0 n m
        rw [modDigit_of_nonneg_lt (by omega) (by omega)]
        omega
      have hd_lt : digit g n m < g := digit_lt hg0 n m
      rw [hy_eq]
      omega
    · have hmod_lt := modDigit_lt hg0 ((digit g n m : ℤ) - (algIZ g n m (m - 1) : ℤ) - 1)
      omega
  have hx_le : algIX g n m m ≤ 1 := by
    rw [algIX_of_ge_three_le hm le_rfl]
    split_ifs <;> omega
  omega

/-- Correctness of Algorithm I (`5 ≤ g`, `3 ≤ m`, Type A with `assocP1Len g n = 2 * m + 1`):
`algIP1`, `algIP2`, and `algIP3` are base-`g` palindromes of exact digit lengths `2 * m + 1`,
`2 * m`, and `2 * m - 1` whose sum equals `n`. -/
theorem algI_correct {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1) :
    algIP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m + 1) ∧
      algIP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 1) ∧
      n = algIP1 g n m + algIP2 g n m + algIP3 g n m := by
  have hg0 : 0 < g := by omega
  have hl : 7 ≤ (Nat.digits g n).length := algI_length_ge hm hL
  have hinit := typeA_init_valid hg (by omega) hA
  obtain ⟨hc_le, hstep⟩ := algIC_spec hg hm hA hL
  have hx_lt : ∀ i, 1 ≤ i → i ≤ m + 1 → algIAdjX g n m i < g := by
    intro i hi1 him
    rw [algIAdjX_def]
    split_ifs
    · omega
    · omega
    · exact algIX_lt hg hm hA hL hi1 him
  have hy_lt : ∀ i, 1 ≤ i → i ≤ m → algIAdjY g n m i < g := by
    intro i hi1 him
    rw [algIAdjY_def]
    split_ifs
    · have h := algIY_lt hg hm hA hL (by omega) le_rfl
      omega
    · exact algIY_lt hg hm hA hL hi1 him
  have hz_lt : ∀ i, 1 ≤ i → i ≤ m → algIAdjZ g n m i < g := by
    intro i hi1 him
    rw [algIAdjZ_def]
    split_ifs
    · omega
    · exact algIZ_lt hg hm hA hL hi1 him
  have hp1_mem : algIP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m + 1) := by
    rw [algIP1_def]
    refine mkOddPalindrome_mem_basePalindromesOfLength (by omega) ?_
      (fun k hk ↦ hx_lt (k + 1) (by omega) (by omega))
    rw [algIAdjX_def, ite_eq_right_iff.mpr (by omega), algIX_one]
    exact hinit.1.1
  have hp2_mem : algIP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m) := by
    rw [algIP2_def]
    refine mkEvenPalindrome_mem_basePalindromesOfLength (by omega) (by omega) ?_
      (fun k hk ↦ hy_lt (k + 1) (by omega) (by omega))
    rw [algIAdjY_def, ite_eq_right_iff.mpr (by omega), algIY_one]
    exact hinit.2.1.1
  have hp3_mem : algIP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 1) := by
    rw [algIP3_def, show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
    refine mkOddPalindrome_mem_basePalindromesOfLength (by omega) ?_
      (fun k hk ↦ hz_lt (k + 1) (by omega) (by omega))
    rw [algIAdjZ_def, ite_eq_right_iff.mpr (by omega), algIZ_one]
    exact hinit.2.2.1.1
  refine ⟨hp1_mem, hp2_mem, hp3_mem, ?_⟩
  set p₁ := algIP1 g n m
  set p₂ := algIP2 g n m
  set p₃ := algIP3 g n m
  have hdp1 : ∀ j, digit g p₁ j =
      if j < 2 * m + 1 then algIAdjX g n m (min j (2 * m - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ hx_lt (k + 1) (by omega) (by omega))
  have hdp2 : ∀ j, digit g p₂ j =
      if j < 2 * m then algIAdjY g n m (min j (2 * m - 1 - j) + 1) else 0 :=
    digit_mkEvenPalindrome hg0 (fun k hk ↦ hy_lt (k + 1) (by omega) (by omega))
  have hdp3 : ∀ j, digit g p₃ j =
      if j < 2 * (m - 1) + 1 then algIAdjZ g n m (min j (2 * (m - 1) - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ hz_lt (k + 1) (by omega) (by omega))
  -- Columns `0 .. m - 2` agree identically with Step `1 .. m - 1`
  have hlow : ∀ t ≤ m - 1,
      sumCarry3 g p₁ p₂ p₃ t = algIC g n m t ∧
        ∀ s < t, digit g (p₁ + p₂ + p₃) s = digit g n s := by
    intro t ht
    induction t with
    | zero => simp [sumCarry3_zero hg0]
    | succ t ih =>
      obtain ⟨hc_t, hd_prev⟩ := ih (by omega)
      have hp1_t : digit g p₁ t = algIX g n m (t + 1) := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega), show min t (2 * m - t) + 1 = t + 1 by omega,
          algIAdjX_def, ite_eq_right_iff.mpr (by omega)]
      have hp2_t : digit g p₂ t = algIY g n m (t + 1) := by
        rw [hdp2, ite_eq_left_iff.mpr (by omega), show min t (2 * m - 1 - t) + 1 = t + 1 by omega,
          algIAdjY_def, ite_eq_right_iff.mpr (by omega)]
      have hp3_t : digit g p₃ t = algIZ g n m (t + 1) := by
        rw [hdp3, ite_eq_left_iff.mpr (by omega),
          show min t (2 * (m - 1) - t) + 1 = t + 1 by omega,
          algIAdjZ_def, ite_eq_right_iff.mpr (by omega)]
      have hs := hstep (t + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hs
      have hd_t : digit g (p₁ + p₂ + p₃) t = digit g n t := by
        rw [digit_add3_eq hg0, hp1_t, hp2_t, hp3_t, hc_t, hs, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n t)]
      have hc_t1 : sumCarry3 g p₁ p₂ p₃ (t + 1) = algIC g n m (t + 1) := by
        rw [sumCarry3_succ hg0, hp1_t, hp2_t, hp3_t, hc_t, hs, Nat.add_mul_div_right _ _ hg0,
          Nat.div_eq_of_lt (digit_lt hg0 n t), Nat.zero_add]
      refine ⟨hc_t1, fun s hs_lt ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs_lt) with rfl | hslt
      · exact hd_t
      · exact hd_prev s hslt
  obtain ⟨hc_m1, hd_lt_m1⟩ := hlow (m - 1) le_rfl
  set bm := if algIZ g n m (m - 1) + 1 ≤ digit g n m then 0 else 1
  have hyz_m : algIY g n m m + algIZ g n m (m - 1) + 1 = digit g n m + bm * g := by
    rw [algIY_ge_two_eq (by omega) le_rfl, show 2 * m - m = m by omega]
    exact y_step_eq hg0 (digit_lt hg0 n m) (algIZ_lt hg hm hA hL (by omega) (by omega))
  -- Columns `m - 1` and `m` and carry into `m + 1` across `c_m ∈ {0, 1, 2}`
  have hmid : digit g (p₁ + p₂ + p₃) (m - 1) = digit g n (m - 1) ∧
      digit g (p₁ + p₂ + p₃) m = digit g n m ∧
      sumCarry3 g p₁ p₂ p₃ (m + 1) = bm := by
    have hcm_le : algIC g n m m ≤ 2 := hc_le m le_rfl
    have hsm := hstep m (by omega) le_rfl
    have hp1_m1 : digit g p₁ (m - 1) = algIX g n m m := by
      rw [hdp1, ite_eq_left_iff.mpr (by omega), show min (m - 1) (2 * m - (m - 1)) + 1 = m by omega,
        algIAdjX_def, ite_eq_right_iff.mpr (by omega)]
    have hp2_m1 : digit g p₂ (m - 1) = algIAdjY g n m m := by
      rw [hdp2, ite_eq_left_iff.mpr (by omega),
        show min (m - 1) (2 * m - 1 - (m - 1)) + 1 = m by omega]
    have hp3_m1 : digit g p₃ (m - 1) = algIAdjZ g n m m := by
      rw [hdp3, ite_eq_left_iff.mpr (by omega),
        show min (m - 1) (2 * (m - 1) - (m - 1)) + 1 = m by omega]
    have hp1_m : digit g p₁ m = algIAdjX g n m (m + 1) := by
      rw [hdp1, ite_eq_left_iff.mpr (by omega), show min m (2 * m - m) + 1 = m + 1 by omega]
    have hp2_m : digit g p₂ m = algIAdjY g n m m := by
      rw [hdp2, ite_eq_left_iff.mpr (by omega), show min m (2 * m - 1 - m) + 1 = m by omega]
    have hp3_m : digit g p₃ m = algIZ g n m (m - 1) := by
      rw [hdp3, ite_eq_left_iff.mpr (by omega),
        show min m (2 * (m - 1) - m) + 1 = m - 1 by omega,
        algIAdjZ_def, ite_eq_right_iff.mpr (by omega)]
    rcases (show algIC g n m m = 0 ∨ algIC g n m m = 1 ∨ algIC g n m m = 2 by omega) with
      hcm0 | hcm1 | hcm2
    · -- I.2: `c_m = 0`
      have hcol_m1 : digit g p₁ (m - 1) + digit g p₂ (m - 1) + digit g p₃ (m - 1) +
          sumCarry3 g p₁ p₂ p₃ (m - 1) = digit g n (m - 1) := by
        rw [hp1_m1, hp2_m1, hp3_m1, hc_m1, algIAdjY_def, algIAdjZ_def, hcm0]
        simp only [Nat.reduceEqDiff, and_false, ↓reduceIte]
        rw [hcm0] at hsm
        omega
      have hc_m : sumCarry3 g p₁ p₂ p₃ m = 0 := by
        rw [show m = (m - 1) + 1 by omega, sumCarry3_succ hg0, hcol_m1,
          Nat.div_eq_of_lt (digit_lt hg0 n (m - 1))]
      have hcol_m : digit g p₁ m + digit g p₂ m + digit g p₃ m + sumCarry3 g p₁ p₂ p₃ m =
          digit g n m + bm * g := by
        rw [hp1_m, hp2_m, hp3_m, hc_m, algIAdjX_def, algIAdjY_def, hcm0]
        simp only [↓reduceIte, Nat.reduceEqDiff, and_false]
        linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [digit_add3_eq hg0, hcol_m1, Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]
      · rw [digit_add3_eq hg0, hcol_m, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n m)]
      · rw [sumCarry3_succ hg0, hcol_m, Nat.add_mul_div_right _ _ hg0,
          Nat.div_eq_of_lt (digit_lt hg0 n m), Nat.zero_add]
    · -- I.1: `c_m = 1`
      have hcol_m1 : digit g p₁ (m - 1) + digit g p₂ (m - 1) + digit g p₃ (m - 1) +
          sumCarry3 g p₁ p₂ p₃ (m - 1) = digit g n (m - 1) + 1 * g := by
        rw [hp1_m1, hp2_m1, hp3_m1, hc_m1, algIAdjY_def, algIAdjZ_def, hcm1]
        simp only [Nat.reduceEqDiff, and_false, ↓reduceIte]
        rw [hcm1] at hsm
        exact hsm
      have hc_m : sumCarry3 g p₁ p₂ p₃ m = 1 := by
        rw [show m = (m - 1) + 1 by omega, sumCarry3_succ hg0, hcol_m1,
          Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 1)), Nat.zero_add]
      have hcol_m : digit g p₁ m + digit g p₂ m + digit g p₃ m + sumCarry3 g p₁ p₂ p₃ m =
          digit g n m + bm * g := by
        rw [hp1_m, hp2_m, hp3_m, hc_m, algIAdjX_def, algIAdjY_def, hcm1]
        simp only [↓reduceIte, Nat.reduceEqDiff, and_false]
        linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [digit_add3_eq hg0, hcol_m1, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]
      · rw [digit_add3_eq hg0, hcol_m, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n m)]
      · rw [sumCarry3_succ hg0, hcol_m, Nat.add_mul_div_right _ _ hg0,
          Nat.div_eq_of_lt (digit_lt hg0 n m), Nat.zero_add]
    · -- I.3: `c_m = 2`
      obtain ⟨hym_pos, hzm_eq⟩ := algI_cm_two_invariants hg hm hA hL hcm2
      have hcol_m1 : digit g p₁ (m - 1) + digit g p₂ (m - 1) + digit g p₃ (m - 1) +
          sumCarry3 g p₁ p₂ p₃ (m - 1) = digit g n (m - 1) + 1 * g := by
        rw [hp1_m1, hp2_m1, hp3_m1, hc_m1, algIAdjY_def, algIAdjZ_def, hcm2]
        simp only [and_self, ↓reduceIte]
        rw [hcm2, hzm_eq] at hsm
        omega
      have hc_m : sumCarry3 g p₁ p₂ p₃ m = 1 := by
        rw [show m = (m - 1) + 1 by omega, sumCarry3_succ hg0, hcol_m1,
          Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 1)), Nat.zero_add]
      have hcol_m : digit g p₁ m + digit g p₂ m + digit g p₃ m + sumCarry3 g p₁ p₂ p₃ m =
          digit g n m + bm * g := by
        rw [hp1_m, hp2_m, hp3_m, hc_m, algIAdjX_def, algIAdjY_def, hcm2]
        simp only [↓reduceIte, Nat.reduceEqDiff, and_self]
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [digit_add3_eq hg0, hcol_m1, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]
      · rw [digit_add3_eq hg0, hcol_m, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n m)]
      · rw [sumCarry3_succ hg0, hcol_m, Nat.add_mul_div_right _ _ hg0,
          Nat.div_eq_of_lt (digit_lt hg0 n m), Nat.zero_add]
  have hupper := algI_upper_from_carry hg hm hA hL hx_lt hy_lt hz_lt
    (fun i _ him ↦ by rw [algIAdjX_def, ite_eq_right_iff.mpr (by omega)])
    (fun i _ him ↦ by rw [algIAdjY_def, ite_eq_right_iff.mpr (by omega)])
    (fun i _ him ↦ by rw [algIAdjZ_def, ite_eq_right_iff.mpr (by omega)])
    hmid.2.2
  refine eq_of_forall_digit_eq (g := g) (by omega) fun j ↦ ?_
  rcases lt_or_ge j (m - 1) with hj1 | hj1
  · exact (hd_lt_m1 j hj1).symm
  · rcases eq_or_ne j (m - 1) with rfl | hj2
    · exact hmid.1.symm
    · rcases eq_or_ne j m with rfl | hj3
      · exact hmid.2.1.symm
      · exact (hupper j (by omega)).symm

/-- Every Type A integer `n` in base `5 ≤ g` with `assocP1Len g n = 2 * m + 1` (`3 ≤ m`) is a sum
of three base-`g` palindromes. -/
theorem algI_isSumOfThreePalindromes {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m + 1) :
    IsSumOfThreePalindromes g n := by
  obtain ⟨hp1, hp2, hp3, hsum⟩ := algI_correct hg hm hA hL
  have hb1 :=
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega) (by omega)).mp hp1).1
  have hb2 :=
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega) (by omega)).mp hp2).1
  have hb3 :=
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega) (by omega)).mp hp3).1
  rw [isSumOfThreePalindromes_iff]
  exact ⟨algIP1 g n m, algIP2 g n m, algIP3 g n m,
    isBaseGPalindrome_of_isBasePalindrome hb1,
    isBaseGPalindrome_of_isBasePalindrome hb2,
    isBaseGPalindrome_of_isBasePalindrome hb3, hsum⟩

/-! #### Worked Decimal Example 1 (First `21` Digits of $\pi$) -/

/-- Target `21`-digit decimal integer `n = 314159265358979323846` for Worked Example 1. -/
def algIExampleN : ℕ := 314159265358979323846

/-- First decimal palindrome `p₁ = 210100100111001001012` for Worked Example 1. -/
def algIExampleP1 : ℕ := 210100100111001001012

/-- Second decimal palindrome `p₂ = 98639929400492993689` for Worked Example 1. -/
def algIExampleP2 : ℕ := 98639929400492993689

/-- Third decimal palindrome `p₃ = 5419235847485329145` for Worked Example 1. -/
def algIExampleP3 : ℕ := 5419235847485329145

private lemma digits_algIExampleN :
    Nat.digits 10 algIExampleN =
      [6, 4, 8, 3, 2, 3, 9, 7, 9, 8, 5, 3, 5, 6, 2, 9, 5, 1, 4, 1, 3] := by
  have h : algIExampleN =
      Nat.ofDigits 10 [6, 4, 8, 3, 2, 3, 9, 7, 9, 8, 5, 3, 5, 6, 2, 9, 5, 1, 4, 1, 3] := by
    norm_num [algIExampleN, Nat.ofDigits]
  rw [h]
  exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)

private lemma digit_algIExampleN (i : ℕ) :
    digit 10 algIExampleN i = (314159265358979323846 / 10 ^ i) % 10 := by
  rw [digit_def, algIExampleN]

private lemma modDigit_of_emod_eq {g r : ℕ} {x : ℤ} (h : x % (g : ℤ) = (r : ℤ)) :
    modDigit g x = r := by
  rw [modDigit_def, h, Int.toNat_natCast]

private lemma classifyType_algIExampleN : classifyType 10 algIExampleN = .A3 := by
  have hlen : (Nat.digits 10 algIExampleN).length = 21 := by rw [digits_algIExampleN]; rfl
  have hspec := classifyType_spec (g := 10) (n := algIExampleN) (by decide) (by omega)
  dsimp only at hspec
  rw [hlen] at hspec
  have hd20 : digit 10 algIExampleN 20 = 3 := by rw [digit_algIExampleN]; norm_num
  have hd19 : digit 10 algIExampleN 19 = 1 := by rw [digit_algIExampleN]; norm_num
  have hd18 : digit 10 algIExampleN 18 = 4 := by rw [digit_algIExampleN]; norm_num
  have hd0 : digit 10 algIExampleN 0 = 6 := by rw [digit_algIExampleN]; norm_num
  have hm3 : modDigit 10 5 = 5 := modDigit_of_emod_eq (by norm_num)
  simp only [Nat.reduceSub, hd20, hd19, hd18, hd0] at hspec
  norm_num at hspec
  simp only [hm3] at hspec
  cases hc : classifyType 10 algIExampleN <;> rw [hc] at hspec <;> norm_num at hspec

private lemma algIStep_succ3 {g n m k xp yp zp cp : ℕ} (hkm : k + 3 ≤ m)
    (hprev : algIStep g n m (k + 2) = (xp, yp, zp, cp)) :
    algIStep g n m (k + 3) =
      let i := k + 3
      let xi : ℕ := if zp + 1 ≤ digit g n (2 * m - i) then 1 else 0
      let yi := modDigit g ((digit g n (2 * m - i) : ℤ) - (zp : ℤ) - 1)
      let zi := modDigit g ((digit g n (i - 1) : ℤ) - (xi : ℤ) - (yi : ℤ) - (cp : ℤ))
      let ci := (xi + yi + zi + cp - digit g n (i - 1)) / g
      (xi, yi, zi, ci) := by
  simp [algIStep, hkm, hprev]

private lemma algIStep_succ3_eval {g n m k xp yp zp cp d_up d_lo xi yi zi ci : ℕ}
    (hkm : k + 3 ≤ m) (hprev : algIStep g n m (k + 2) = (xp, yp, zp, cp))
    (hdu : digit g n (2 * m - (k + 3)) = d_up) (hdl : digit g n (k + 2) = d_lo)
    (hxi : (if zp + 1 ≤ d_up then 1 else 0) = xi)
    (hyi : modDigit g ((d_up : ℤ) - (zp : ℤ) - 1) = yi)
    (hzi : modDigit g ((d_lo : ℤ) - (xi : ℤ) - (yi : ℤ) - (cp : ℤ)) = zi)
    (hci : (xi + yi + zi + cp - d_lo) / g = ci) :
    algIStep g n m (k + 3) = (xi, yi, zi, ci) := by
  rw [algIStep_succ3 hkm hprev]
  dsimp only
  rw [hdu, show k + 3 - 1 = k + 2 by omega, hdl, hxi, hyi, hzi, hci]

private lemma mkOddPalindrome_ten_shift (g : ℕ) (f : ℕ → ℕ) :
    mkOddPalindrome g 10 (fun k ↦ f (k + 1)) =
      f 1 * (g ^ 20 + 1) + f 2 * (g ^ 19 + g) + f 3 * (g ^ 18 + g ^ 2) +
      f 4 * (g ^ 17 + g ^ 3) + f 5 * (g ^ 16 + g ^ 4) + f 6 * (g ^ 15 + g ^ 5) +
      f 7 * (g ^ 14 + g ^ 6) + f 8 * (g ^ 13 + g ^ 7) + f 9 * (g ^ 12 + g ^ 8) +
      f 10 * (g ^ 11 + g ^ 9) + f 11 * g ^ 10 := by
  rw [mkOddPalindrome_def]
  iterate 21 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]
  norm_num [Nat.min_def]
  ring

private lemma mkEvenPalindrome_ten_shift (g : ℕ) (f : ℕ → ℕ) :
    mkEvenPalindrome g 10 (fun k ↦ f (k + 1)) =
      f 1 * (g ^ 19 + 1) + f 2 * (g ^ 18 + g) + f 3 * (g ^ 17 + g ^ 2) +
      f 4 * (g ^ 16 + g ^ 3) + f 5 * (g ^ 15 + g ^ 4) + f 6 * (g ^ 14 + g ^ 5) +
      f 7 * (g ^ 13 + g ^ 6) + f 8 * (g ^ 12 + g ^ 7) + f 9 * (g ^ 11 + g ^ 8) +
      f 10 * (g ^ 10 + g ^ 9) := by
  rw [mkEvenPalindrome_def]
  iterate 20 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]
  norm_num [Nat.min_def]
  ring

private lemma mkOddPalindrome_nine_shift (g : ℕ) (f : ℕ → ℕ) :
    mkOddPalindrome g 9 (fun k ↦ f (k + 1)) =
      f 1 * (g ^ 18 + 1) + f 2 * (g ^ 17 + g) + f 3 * (g ^ 16 + g ^ 2) +
      f 4 * (g ^ 15 + g ^ 3) + f 5 * (g ^ 14 + g ^ 4) + f 6 * (g ^ 13 + g ^ 5) +
      f 7 * (g ^ 12 + g ^ 6) + f 8 * (g ^ 11 + g ^ 7) + f 9 * (g ^ 10 + g ^ 8) +
      f 10 * g ^ 9 := by
  rw [mkOddPalindrome_def]
  iterate 19 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]
  norm_num [Nat.min_def]
  ring

private lemma steps_algIExampleN :
    algIStep 10 algIExampleN 10 1 = (2, 9, 5, 1) ∧
      algIStep 10 algIExampleN 10 2 = (1, 8, 4, 1) ∧
      algIStep 10 algIExampleN 10 3 = (0, 6, 1, 0) ∧
      algIStep 10 algIExampleN 10 4 = (1, 3, 9, 1) ∧
      algIStep 10 algIExampleN 10 5 = (0, 9, 2, 1) ∧
      algIStep 10 algIExampleN 10 6 = (0, 9, 3, 1) ∧
      algIStep 10 algIExampleN 10 7 = (1, 2, 5, 0) ∧
      algIStep 10 algIExampleN 10 8 = (0, 9, 8, 1) ∧
      algIStep 10 algIExampleN 10 9 = (0, 4, 4, 0) ∧
      algIStep 10 algIExampleN 10 10 = (1, 0, 7, 0) := by
  have hlen : (Nat.digits 10 algIExampleN).length = 21 := by rw [digits_algIExampleN]; rfl
  have d0 : digit 10 algIExampleN 0 = 6 := by rw [digit_algIExampleN]; norm_num
  have d1 : digit 10 algIExampleN 1 = 4 := by rw [digit_algIExampleN]; norm_num
  have d2 : digit 10 algIExampleN 2 = 8 := by rw [digit_algIExampleN]; norm_num
  have d3 : digit 10 algIExampleN 3 = 3 := by rw [digit_algIExampleN]; norm_num
  have d4 : digit 10 algIExampleN 4 = 2 := by rw [digit_algIExampleN]; norm_num
  have d5 : digit 10 algIExampleN 5 = 3 := by rw [digit_algIExampleN]; norm_num
  have d6 : digit 10 algIExampleN 6 = 9 := by rw [digit_algIExampleN]; norm_num
  have d7 : digit 10 algIExampleN 7 = 7 := by rw [digit_algIExampleN]; norm_num
  have d8 : digit 10 algIExampleN 8 = 9 := by rw [digit_algIExampleN]; norm_num
  have d9 : digit 10 algIExampleN 9 = 8 := by rw [digit_algIExampleN]; norm_num
  have d10 : digit 10 algIExampleN 10 = 5 := by rw [digit_algIExampleN]; norm_num
  have d11 : digit 10 algIExampleN 11 = 3 := by rw [digit_algIExampleN]; norm_num
  have d12 : digit 10 algIExampleN 12 = 5 := by rw [digit_algIExampleN]; norm_num
  have d13 : digit 10 algIExampleN 13 = 6 := by rw [digit_algIExampleN]; norm_num
  have d14 : digit 10 algIExampleN 14 = 2 := by rw [digit_algIExampleN]; norm_num
  have d15 : digit 10 algIExampleN 15 = 9 := by rw [digit_algIExampleN]; norm_num
  have d16 : digit 10 algIExampleN 16 = 5 := by rw [digit_algIExampleN]; norm_num
  have d17 : digit 10 algIExampleN 17 = 1 := by rw [digit_algIExampleN]; norm_num
  have d18 : digit 10 algIExampleN 18 = 4 := by rw [digit_algIExampleN]; norm_num
  have d19 : digit 10 algIExampleN 19 = 1 := by rw [digit_algIExampleN]; norm_num
  have d20 : digit 10 algIExampleN 20 = 3 := by rw [digit_algIExampleN]; norm_num
  have hx1 : initX1 10 algIExampleN = 2 := by
    rw [initX1_def]; dsimp only
    rw [classifyType_algIExampleN, hlen, show 21 - 1 = 20 by rfl, d20]
  have hy1 : initY1 10 algIExampleN = 9 := by
    rw [initY1_def]; dsimp only; rw [classifyType_algIExampleN]
  have hz1 : initZ1 10 algIExampleN = 5 := by
    rw [initZ1_def]; dsimp only
    rw [classifyType_algIExampleN, hlen, show 21 - 1 = 20 by rfl, d0, d20]
    exact modDigit_of_emod_eq (by norm_num)
  have s1 : algIStep 10 algIExampleN 10 1 = (2, 9, 5, 1) := by
    simp [algIStep, hx1, hy1, hz1]
  have s2 : algIStep 10 algIExampleN 10 2 = (1, 8, 4, 1) := by
    unfold algIStep; rw [s1]; dsimp only
    rw [show 2 * 10 - 2 = 18 by rfl, show 2 * 10 - 1 = 19 by rfl, d18, d19, d1,
      show (if 5 + 1 ≤ 4 then _ else _) = modDigit 10 ((1 : ℤ) - 9 - 1) by rfl,
      modDigit_of_emod_eq (r := 1) (by norm_num), modDigit_of_emod_eq (r := 8) (by norm_num),
      modDigit_of_emod_eq (r := 4) (by norm_num)]
  have s3 : algIStep 10 algIExampleN 10 3 = (0, 6, 1, 0) :=
    algIStep_succ3_eval (by decide) s2 d17 d2 (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s4 : algIStep 10 algIExampleN 10 4 = (1, 3, 9, 1) :=
    algIStep_succ3_eval (by decide) s3 d16 d3 (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s5 : algIStep 10 algIExampleN 10 5 = (0, 9, 2, 1) :=
    algIStep_succ3_eval (by decide) s4 d15 d4 (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s6 : algIStep 10 algIExampleN 10 6 = (0, 9, 3, 1) :=
    algIStep_succ3_eval (by decide) s5 d14 d5 (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s7 : algIStep 10 algIExampleN 10 7 = (1, 2, 5, 0) :=
    algIStep_succ3_eval (by decide) s6 d13 d6 (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s8 : algIStep 10 algIExampleN 10 8 = (0, 9, 8, 1) :=
    algIStep_succ3_eval (by decide) s7 d12 d7 (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s9 : algIStep 10 algIExampleN 10 9 = (0, 4, 4, 0) :=
    algIStep_succ3_eval (by decide) s8 d11 d8 (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s10 : algIStep 10 algIExampleN 10 10 = (1, 0, 7, 0) :=
    algIStep_succ3_eval (by decide) s9 d10 d9 (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩

/-- Algorithm I applied to `algIExampleN` (`g = 10`, `m = 10`) produces the exact palindromes
`algIExampleP1`, `algIExampleP2`, and `algIExampleP3`. -/
theorem algI_example1_matches_algorithm :
    algIP1 10 algIExampleN 10 = algIExampleP1 ∧
      algIP2 10 algIExampleN 10 = algIExampleP2 ∧
      algIP3 10 algIExampleN 10 = algIExampleP3 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := steps_algIExampleN
  have hc10 : algIC 10 algIExampleN 10 10 = 0 := by rw [algIC_def, s10]
  have hx : ∀ k, k ≠ 11 → algIAdjX 10 algIExampleN 10 k = (algIStep 10 algIExampleN 10 k).1 :=
    fun k hk ↦ by rw [algIAdjX_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk, algIX_def]
  have hx11 : algIAdjX 10 algIExampleN 10 11 = 1 := by
    rw [algIAdjX_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hc10,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hy : ∀ k, algIAdjY 10 algIExampleN 10 k = (algIStep 10 algIExampleN 10 k).2.1 := fun k ↦ by
    rw [algIAdjY_def, hc10, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (by decide)), algIY_def]
  have hz : ∀ k, algIAdjZ 10 algIExampleN 10 k = (algIStep 10 algIExampleN 10 k).2.2.1 := fun k ↦ by
    rw [algIAdjZ_def, hc10, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (by decide)), algIZ_def]
  have x1 : algIAdjX 10 algIExampleN 10 1 = 2 := by rw [hx 1 (by decide), s1]
  have x2 : algIAdjX 10 algIExampleN 10 2 = 1 := by rw [hx 2 (by decide), s2]
  have x3 : algIAdjX 10 algIExampleN 10 3 = 0 := by rw [hx 3 (by decide), s3]
  have x4 : algIAdjX 10 algIExampleN 10 4 = 1 := by rw [hx 4 (by decide), s4]
  have x5 : algIAdjX 10 algIExampleN 10 5 = 0 := by rw [hx 5 (by decide), s5]
  have x6 : algIAdjX 10 algIExampleN 10 6 = 0 := by rw [hx 6 (by decide), s6]
  have x7 : algIAdjX 10 algIExampleN 10 7 = 1 := by rw [hx 7 (by decide), s7]
  have x8 : algIAdjX 10 algIExampleN 10 8 = 0 := by rw [hx 8 (by decide), s8]
  have x9 : algIAdjX 10 algIExampleN 10 9 = 0 := by rw [hx 9 (by decide), s9]
  have x10 : algIAdjX 10 algIExampleN 10 10 = 1 := by rw [hx 10 (by decide), s10]
  have y1 : algIAdjY 10 algIExampleN 10 1 = 9 := by rw [hy, s1]
  have y2 : algIAdjY 10 algIExampleN 10 2 = 8 := by rw [hy, s2]
  have y3 : algIAdjY 10 algIExampleN 10 3 = 6 := by rw [hy, s3]
  have y4 : algIAdjY 10 algIExampleN 10 4 = 3 := by rw [hy, s4]
  have y5 : algIAdjY 10 algIExampleN 10 5 = 9 := by rw [hy, s5]
  have y6 : algIAdjY 10 algIExampleN 10 6 = 9 := by rw [hy, s6]
  have y7 : algIAdjY 10 algIExampleN 10 7 = 2 := by rw [hy, s7]
  have y8 : algIAdjY 10 algIExampleN 10 8 = 9 := by rw [hy, s8]
  have y9 : algIAdjY 10 algIExampleN 10 9 = 4 := by rw [hy, s9]
  have y10 : algIAdjY 10 algIExampleN 10 10 = 0 := by rw [hy, s10]
  have z1 : algIAdjZ 10 algIExampleN 10 1 = 5 := by rw [hz, s1]
  have z2 : algIAdjZ 10 algIExampleN 10 2 = 4 := by rw [hz, s2]
  have z3 : algIAdjZ 10 algIExampleN 10 3 = 1 := by rw [hz, s3]
  have z4 : algIAdjZ 10 algIExampleN 10 4 = 9 := by rw [hz, s4]
  have z5 : algIAdjZ 10 algIExampleN 10 5 = 2 := by rw [hz, s5]
  have z6 : algIAdjZ 10 algIExampleN 10 6 = 3 := by rw [hz, s6]
  have z7 : algIAdjZ 10 algIExampleN 10 7 = 5 := by rw [hz, s7]
  have z8 : algIAdjZ 10 algIExampleN 10 8 = 8 := by rw [hz, s8]
  have z9 : algIAdjZ 10 algIExampleN 10 9 = 4 := by rw [hz, s9]
  have z10 : algIAdjZ 10 algIExampleN 10 10 = 7 := by rw [hz, s10]
  refine ⟨?_, ?_, ?_⟩
  · rw [algIP1_def, mkOddPalindrome_ten_shift, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, hx11]
    norm_num [algIExampleP1]
  · rw [algIP2_def, mkEvenPalindrome_ten_shift, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10]
    norm_num [algIExampleP2]
  · rw [algIP3_def, show (10 - 1 : ℕ) = 9 by rfl, mkOddPalindrome_nine_shift,
      z1, z2, z3, z4, z5, z6, z7, z8, z9, z10]
    norm_num [algIExampleP3]

/-- Verification of Worked Example 1: `algIExampleN` (`21` decimal digits, Type A.3 rather than
Type A.1, normal) equals `algIExampleP1 + algIExampleP2 + algIExampleP3`, where the three summands
are base-`10` palindromes of exact digit lengths `21`, `20`, and `19`. -/
theorem algI_example1_correct :
    (Nat.digits 10 algIExampleN).length = 21 ∧
      classifyType 10 algIExampleN = .A3 ∧
      classifyType 10 algIExampleN ≠ .A1 ∧
      IsNormalNumber 10 algIExampleN ∧
      algIExampleP1 ∈ Nat.basePalindromesOfLength 10 21 ∧
      algIExampleP2 ∈ Nat.basePalindromesOfLength 10 20 ∧
      algIExampleP3 ∈ Nat.basePalindromesOfLength 10 19 ∧
      algIExampleN = algIExampleP1 + algIExampleP2 + algIExampleP3 := by
  have hlen : (Nat.digits 10 algIExampleN).length = 21 := by
    rw [digits_algIExampleN]; rfl
  have hL : assocP1Len 10 algIExampleN = 2 * 10 + 1 := by
    rw [assocP1Len_def, classifyType_algIExampleN, hlen]
  have hA : (classifyType 10 algIExampleN).isTypeA = true := by
    simp [classifyType_algIExampleN]
  obtain ⟨hp1, hp2, hp3, hsum⟩ := algI_correct (by decide) (by decide) hA hL
  obtain ⟨e1, e2, e3⟩ := algI_example1_matches_algorithm
  rw [e1] at hp1 hsum
  rw [e2] at hp2 hsum
  rw [e3] at hp3 hsum
  exact ⟨hlen, classifyType_algIExampleN, by rw [classifyType_algIExampleN]; decide,
    isNormalNumber_of_assocP1Len_odd hL, hp1, hp2, hp3, hsum⟩

end Papers.arxiv_1602_06208
