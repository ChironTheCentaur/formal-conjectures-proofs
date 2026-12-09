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
# Odd-Length Palindrome Representation: Algorithm III

This module formalizes Algorithm III for representing positive integers of Type B with odd digit
length `2 * m + 1` (`3 ≤ m`, `5 ≤ g`) as sums of three base-`g` palindromes of exact digit lengths
`2 * m + 1`, `2 * m - 1`, and `2 * m - 2`, including its temporary-configuration digit propagation,
the `i = -1` index-range discrepancy counterexample, central adjustment steps (Adjustments
III.1–III.3 i–iv), and the twenty-one-digit decimal worked example on the digits of $\zeta(3)$,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1602_06208.assocP1Len_eq_length_of_isTypeB`,
  `Papers.arxiv_1602_06208.algIIIStep`, `Papers.arxiv_1602_06208.algIIIX`,
  `Papers.arxiv_1602_06208.algIIIY`, `Papers.arxiv_1602_06208.algIIIZ`,
  `Papers.arxiv_1602_06208.algIIIC`: Type B associated length and step sequences.
* `Papers.arxiv_1602_06208.algIIITempP1`, `Papers.arxiv_1602_06208.algIIITempP2`,
  `Papers.arxiv_1602_06208.algIIITempP3`, `Papers.arxiv_1602_06208.algIIITempDelta`,
  `Papers.arxiv_1602_06208.algIII_temp_digit_eq_of_lt`,
  `Papers.arxiv_1602_06208.algIII_temp_digit_succ_eq`,
  `Papers.arxiv_1602_06208.algIII_temp_sum_eq_of_digit_eq`,
  `Papers.arxiv_1602_06208.algIII_prop_neg_one_counterexample`: temporary palindromes, repaired
  digit propagation, and `i = -1` discrepancy counterexample.
* `Papers.arxiv_1602_06208.algIIIAdjX`, `Papers.arxiv_1602_06208.algIIIAdjY`,
  `Papers.arxiv_1602_06208.algIIIAdjZ`, `Papers.arxiv_1602_06208.algIIIP1`,
  `Papers.arxiv_1602_06208.algIIIP2`, `Papers.arxiv_1602_06208.algIIIP3`,
  `Papers.arxiv_1602_06208.algIII_correct`,
  `Papers.arxiv_1602_06208.algIII_isSumOfThreePalindromes`: Adjustments III.1–III.3 (i–iv) and
  correctness of Algorithm III.
* `Papers.arxiv_1602_06208.algIIIExampleN`, `Papers.arxiv_1602_06208.algIIIExampleP1`,
  `Papers.arxiv_1602_06208.algIIIExampleP2`, `Papers.arxiv_1602_06208.algIIIExampleP3`,
  `Papers.arxiv_1602_06208.algIII_example3_correct`,
  `Papers.arxiv_1602_06208.algIII_example3_matches_algorithm`: Worked Example 3 ($\zeta(3)$).

## Source correspondence

* Section 3.2: Steps 1–`m` (`algIIIStep`), Proposition 3.2 (`algIII_temp_digit_eq_of_lt`,
  `algIII_temp_digit_succ_eq`, `algIII_temp_sum_eq_of_digit_eq`,
  `algIII_prop_neg_one_counterexample`), Adjustments III.1–III.3 (`algIII_correct`), and Worked
  Example 3 (`algIII_example3_correct`, `algIII_example3_matches_algorithm`).

## Formalization Notes

* In Section 3.2 (`arXiv:1602.06208v2`, Proposition 3.2, lines 655–656), the index ranges are
  written as $0 \le i \le m - 2$ for the lower-half equality $\Delta_i = \delta_i$ and
  $-1 \le i \le m - 2$ for the inductive implication $\Delta_{m + i} = \delta_{m + i} \implies
  \Delta_{m + i + 1} = \delta_{m + i + 1}$. Because Step $m$ sets
  $y_m = D(\delta_{m-1} - z_{m-1} - x_{m-1} - c_{m-1})$, the lower-half equality holds for all
  $0 \le i \le m - 1$ (`algIII_temp_digit_eq_of_lt`), whereas at $i = -1$ the implication
  $\Delta_{m-1} = \delta_{m-1} \implies \Delta_m = \delta_m$ fails whenever $c_m \ne 1$: at
  $g = 5$, $m = 3$, $n = 24460 = 1240320_5$ (a normal `7`-digit integer of Type B.1),
  $\Delta_2 = 3 = \delta_2$ while $\Delta_3 = 4 \ne 0 = \delta_3$
  (`algIII_prop_neg_one_counterexample`). Shifting the inductive range to $0 \le i \le m - 2$ (and
  in fact $0 \le i \le m - 1$, proved in `algIII_temp_digit_succ_eq`) matches the corollary on
  line 658.
-/

public section

namespace Papers.arxiv_1602_06208

/-! ### Arithmetic Helpers and Type B Associated Length -/

/-- Every integer of Type B has `assocP1Len g n = (Nat.digits g n).length`. -/
theorem assocP1Len_eq_length_of_isTypeB {g n : ℕ}
    (hB : (classifyType g n).isTypeB = true) :
    assocP1Len g n = (Nat.digits g n).length := by
  rw [assocP1Len_def]
  cases hc : classifyType g n <;> simp_all

private lemma isNormalNumber_of_typeB_odd {g n m : ℕ}
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1) :
    IsNormalNumber g n := by
  rw [isNormalNumber_iff, isSpecialNumber_iff, assocP1Len_eq_length_of_isTypeB hB, hl]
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
      rw [modDigit_of_nonneg_lt (by omega) (by omega)]; omega
    rw [hy]; omega
  · have hy : modDigit g ((d : ℤ) - (z_prev : ℤ) - 1) = g + d - z_prev - 1 :=
      (modDigit_eq_iff hg).mpr ⟨by omega, -1, by omega⟩
    rw [hy]; omega

private lemma eq_of_add_mod_eq_of_small {g A c b : ℕ} (hg : 5 ≤ g) (hc : c ≤ 2) (hb : b ≤ 1)
    (hmod : (A + c) % g = (A + b) % g) : c = b := by
  have hZ : ((A + c : ℕ) : ℤ) % (g : ℤ) = ((A + b : ℕ) : ℤ) % (g : ℤ) := by
    rw [← Int.natCast_emod, ← Int.natCast_emod, hmod]
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hZ)
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (g : ℤ) * k ≤ -(g : ℤ) := by nlinarith
      omega
    · have : (g : ℤ) ≤ (g : ℤ) * k := by nlinarith
      omega
  rw [hk0, mul_zero] at hk; omega

private lemma sum_eq_one_of_mod_eq {g x yz c d b : ℕ} (hg : 5 ≤ g) (hd : d < g)
    (hx : x ≤ 1) (hc : c ≤ 2) (hyz : yz + 1 = d + b * g)
    (hmod : (x + yz + c) % g = d) :
    x + c = 1 ∧ (x + yz + c) / g = b := by
  have hZ : ((x + yz + c : ℕ) : ℤ) % (g : ℤ) = (d : ℤ) := by rw [← Int.natCast_emod, hmod]
  have hdm : (d : ℤ) % (g : ℤ) = (d : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg d) (Nat.cast_lt.mpr hd)
  have hdvd : (g : ℤ) ∣ ((x : ℤ) + (c : ℤ) - 1) + (b : ℤ) * (g : ℤ) := by
    rw [show ((x : ℤ) + (c : ℤ) - 1) + (b : ℤ) * (g : ℤ) = ((x + yz + c : ℕ) : ℤ) - (d : ℤ) by
      omega]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hZ.trans hdm.symm))
  obtain ⟨k, hk⟩ := (Int.dvd_add_left (dvd_mul_left (g : ℤ) (b : ℤ))).mp hdvd
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (g : ℤ) * k ≤ -(g : ℤ) := by nlinarith
      omega
    · have : (g : ℤ) ≤ (g : ℤ) * k := by nlinarith
      omega
  rw [hk0, mul_zero] at hk
  have htot : x + yz + c = d + b * g := by omega
  exact ⟨by omega, by
    rw [htot, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]⟩

/-! ### Steps 1–`m` and Temporary Palindromes of Algorithm III -/

/-- Recursive `1`-indexed step tuple `(x_i, y_i, z_i, c_i)` of Algorithm III. -/
def algIIIStep (g n m : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | 1 =>
    let x1 := initX1 g n; let y1 := initY1 g n; let z1 := initZ1 g n
    (x1, y1, z1, (1 + y1 + z1) / g)
  | 2 =>
    let (x1, y1, z1, c1) := algIIIStep g n m 1
    let x2 :=
      if z1 + 1 ≤ digit g n (2 * m - 3) then modDigit g ((digit g n (2 * m - 2) : ℤ) - (y1 : ℤ))
      else modDigit g ((digit g n (2 * m - 2) : ℤ) - (y1 : ℤ) - 1)
    let y2 := modDigit g ((digit g n (2 * m - 3) : ℤ) - (z1 : ℤ) - 1)
    let z2 := modDigit g ((digit g n 1 : ℤ) - (x1 : ℤ) - (y2 : ℤ) - (c1 : ℤ))
    (x2, y2, z2, (x1 + y2 + z2 + c1 - digit g n 1) / g)
  | k + 3 =>
    let (x_prev, _, z_prev, c_prev) := algIIIStep g n m (k + 2)
    let i := k + 3
    if i < m then
      let xi : ℕ := if z_prev + 1 ≤ digit g n (2 * m - i - 1) then 1 else 0
      let yi := modDigit g ((digit g n (2 * m - i - 1) : ℤ) - (z_prev : ℤ) - 1)
      let zi := modDigit g ((digit g n (i - 1) : ℤ) - (x_prev : ℤ) - (yi : ℤ) - (c_prev : ℤ))
      (xi, yi, zi, (x_prev + yi + zi + c_prev - digit g n (i - 1)) / g)
    else
      let ym := modDigit g ((digit g n (m - 1) : ℤ) - (z_prev : ℤ) - (x_prev : ℤ) - (c_prev : ℤ))
      (0, ym, 0, (ym + z_prev + x_prev + c_prev - digit g n (m - 1)) / g)

/-- `1`-indexed inner digit sequence `x_i` (`1 ≤ i ≤ m`) of temporary `p₁` in Algorithm III. -/
def algIIIX (g n m i : ℕ) : ℕ := (algIIIStep g n m i).1

/-- `1`-indexed digit sequence `y_i` (`1 ≤ i ≤ m`) of temporary `p₂` in Algorithm III. -/
def algIIIY (g n m i : ℕ) : ℕ := (algIIIStep g n m i).2.1

/-- `1`-indexed digit sequence `z_i` (`1 ≤ i ≤ m - 1`) of temporary `p₃` in Algorithm III. -/
def algIIIZ (g n m i : ℕ) : ℕ := (algIIIStep g n m i).2.2.1

/-- `1`-indexed carry sequence `c_i` (`1 ≤ i ≤ m`) in Algorithm III. -/
def algIIIC (g n m i : ℕ) : ℕ := (algIIIStep g n m i).2.2.2

/-- Definitional expansion of `algIIIX`. -/
theorem algIIIX_def (g n m i : ℕ) : algIIIX g n m i = (algIIIStep g n m i).1 := by rfl

/-- Definitional expansion of `algIIIY`. -/
theorem algIIIY_def (g n m i : ℕ) : algIIIY g n m i = (algIIIStep g n m i).2.1 := by rfl

/-- Definitional expansion of `algIIIZ`. -/
theorem algIIIZ_def (g n m i : ℕ) : algIIIZ g n m i = (algIIIStep g n m i).2.2.1 := by rfl

/-- Definitional expansion of `algIIIC`. -/
theorem algIIIC_def (g n m i : ℕ) : algIIIC g n m i = (algIIIStep g n m i).2.2.2 := by rfl

@[simp] theorem algIIIX_zero (g n m : ℕ) : algIIIX g n m 0 = 0 := by rfl
@[simp] theorem algIIIY_zero (g n m : ℕ) : algIIIY g n m 0 = 0 := by rfl
@[simp] theorem algIIIZ_zero (g n m : ℕ) : algIIIZ g n m 0 = 0 := by rfl
@[simp] theorem algIIIC_zero (g n m : ℕ) : algIIIC g n m 0 = 0 := by rfl
@[simp] theorem algIIIX_one (g n m : ℕ) : algIIIX g n m 1 = initX1 g n := by rfl
@[simp] theorem algIIIY_one (g n m : ℕ) : algIIIY g n m 1 = initY1 g n := by rfl
@[simp] theorem algIIIZ_one (g n m : ℕ) : algIIIZ g n m 1 = initZ1 g n := by rfl
@[simp] theorem algIIIC_one (g n m : ℕ) :
    algIIIC g n m 1 = (1 + initY1 g n + initZ1 g n) / g := by rfl

private lemma algIIIX_two (g n m : ℕ) :
    algIIIX g n m 2 =
      if algIIIZ g n m 1 + 1 ≤ digit g n (2 * m - 3) then
        modDigit g ((digit g n (2 * m - 2) : ℤ) - (algIIIY g n m 1 : ℤ))
      else modDigit g ((digit g n (2 * m - 2) : ℤ) - (algIIIY g n m 1 : ℤ) - 1) := by rfl

private lemma algIIIY_two (g n m : ℕ) :
    algIIIY g n m 2 = modDigit g ((digit g n (2 * m - 3) : ℤ) - (algIIIZ g n m 1 : ℤ) - 1) := by
  rfl

private lemma algIIIZ_two (g n m : ℕ) :
    algIIIZ g n m 2 = modDigit g ((digit g n 1 : ℤ) - (algIIIX g n m 1 : ℤ) -
      (algIIIY g n m 2 : ℤ) - (algIIIC g n m 1 : ℤ)) := by rfl

private lemma algIIIC_two (g n m : ℕ) :
    algIIIC g n m 2 = (algIIIX g n m 1 + algIIIY g n m 2 + algIIIZ g n m 2 +
      algIIIC g n m 1 - digit g n 1) / g := by rfl

private lemma algIIIX_of_ge_three_lt {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i < m) :
    algIIIX g n m i = if algIIIZ g n m (i - 1) + 1 ≤ digit g n (2 * m - i - 1) then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3; simp [algIIIX, algIIIZ, algIIIStep, him]

private lemma algIIIY_of_ge_three_lt {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i < m) :
    algIIIY g n m i =
      modDigit g ((digit g n (2 * m - i - 1) : ℤ) - (algIIIZ g n m (i - 1) : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3; simp [algIIIY, algIIIZ, algIIIStep, him]

private lemma algIIIZ_of_ge_three_lt {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i < m) :
    algIIIZ g n m i = modDigit g ((digit g n (i - 1) : ℤ) - (algIIIX g n m (i - 1) : ℤ) -
      (algIIIY g n m i : ℤ) - (algIIIC g n m (i - 1) : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIIIZ, algIIIX, algIIIY, algIIIC, algIIIStep, him]

private lemma algIIIC_of_ge_three_lt {g n m i : ℕ} (hi3 : 3 ≤ i) (him : i < m) :
    algIIIC g n m i = (algIIIX g n m (i - 1) + algIIIY g n m i + algIIIZ g n m i +
      algIIIC g n m (i - 1) - digit g n (i - 1)) / g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi3
  simp [algIIIC, algIIIX, algIIIY, algIIIZ, algIIIStep, him]

private lemma algIIIX_m {g n m : ℕ} (hm : 3 ≤ m) : algIIIX g n m m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp [algIIIX, algIIIStep]

private lemma algIIIY_m {g n m : ℕ} (hm : 3 ≤ m) :
    algIIIY g n m m = modDigit g ((digit g n (m - 1) : ℤ) - (algIIIZ g n m (m - 1) : ℤ) -
      (algIIIX g n m (m - 1) : ℤ) - (algIIIC g n m (m - 1) : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [algIIIY, algIIIZ, algIIIX, algIIIC, algIIIStep]

private lemma algIIIC_m {g n m : ℕ} (hm : 3 ≤ m) :
    algIIIC g n m m = (algIIIY g n m m + algIIIZ g n m (m - 1) + algIIIX g n m (m - 1) +
      algIIIC g n m (m - 1) - digit g n (m - 1)) / g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [algIIIC, algIIIY, algIIIZ, algIIIX, algIIIStep]

/-- Temporary odd-length (`2 * m + 1`) palindrome `p₁` produced after Step `m` of Algorithm III. -/
def algIIITempP1 (g n m : ℕ) : ℕ :=
  mkOddPalindrome g m (fun k ↦ if k = 0 then 1 else algIIIX g n m k)

/-- Temporary odd-length (`2 * m - 1`) palindrome `p₂` produced after Step `m` of Algorithm III. -/
def algIIITempP2 (g n m : ℕ) : ℕ := mkOddPalindrome g (m - 1) (fun k ↦ algIIIY g n m (k + 1))

/-- Temporary even-length (`2 * m - 2`) palindrome `p₃` produced after Step `m` of Algorithm III. -/
def algIIITempP3 (g n m : ℕ) : ℕ := mkEvenPalindrome g (m - 1) (fun k ↦ algIIIZ g n m (k + 1))

/-- Positional base-`g` digit `Δ_i` in column `i` of the temporary three-palindrome sum. -/
def algIIITempDelta (g n m i : ℕ) : ℕ :=
  digit g (algIIITempP1 g n m + algIIITempP2 g n m + algIIITempP3 g n m) i

/-- Definitional expansion of `algIIITempP1`. -/
theorem algIIITempP1_def (g n m : ℕ) :
    algIIITempP1 g n m = mkOddPalindrome g m (fun k ↦ if k = 0 then 1 else algIIIX g n m k) := by
  rfl

/-- Definitional expansion of `algIIITempP2`. -/
theorem algIIITempP2_def (g n m : ℕ) :
    algIIITempP2 g n m = mkOddPalindrome g (m - 1) (fun k ↦ algIIIY g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIIITempP3`. -/
theorem algIIITempP3_def (g n m : ℕ) :
    algIIITempP3 g n m = mkEvenPalindrome g (m - 1) (fun k ↦ algIIIZ g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIIITempDelta`. -/
theorem algIIITempDelta_def (g n m i : ℕ) :
    algIIITempDelta g n m i =
      digit g (algIIITempP1 g n m + algIIITempP2 g n m + algIIITempP3 g n m) i := by rfl

private lemma algIII_top_step {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1) :
    let b2 := if initZ1 g n + 1 ≤ digit g n (2 * m - 3) then 0 else 1
    let c_top := (algIIIX g n m 2 + initY1 g n + b2) / g
    algIIIX g n m 2 ≤ 3 ∧
      (algIIIX g n m 2 + initY1 g n + b2) % g = digit g n (2 * m - 2) ∧
      initX1 g n + c_top = digit g n (2 * m - 1) ∧
      digit g n (2 * m) = 1 ∧ n < g ^ (2 * m + 1) := by
  have hl4 : 4 ≤ (Nat.digits g n).length := by omega
  set b2 := if initZ1 g n + 1 ≤ digit g n (2 * m - 3) then 0 else 1
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have htop := typeB_top_columns hg hl4 hB hb2
  have hinit := typeB_init_valid hg (by omega) hB
  obtain ⟨_, hn_lt⟩ := (Nat.length_digits_eq_iff (by omega) (by omega)).mp hl
  dsimp only at htop
  rw [hl, show 2 * m + 1 - 3 = 2 * m - 2 by omega,
    show 2 * m + 1 - 2 = 2 * m - 1 by omega] at htop
  rw [hl, show 2 * m + 1 - 1 = 2 * m by omega] at hinit
  have hx2_eq : algIIIX g n m 2 =
      modDigit g ((digit g n (2 * m - 2) : ℤ) - (initY1 g n : ℤ) - (b2 : ℤ)) := by
    rw [algIIIX_two, algIIIY_one, algIIIZ_one]; dsimp [b2]; split_ifs <;> simp
  rw [← hx2_eq] at htop
  exact ⟨htop.1, htop.2.1, htop.2.2, hinit.2.2.2.2, hn_lt⟩

private lemma algIIIX_le_three {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1)
    (hi1 : 1 ≤ i) (him : i ≤ m) : algIIIX g n m i ≤ 3 := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · have h := (typeB_init_valid hg (by omega) hB).1; rw [algIIIX_one]; omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · exact (algIII_top_step hg hm hB hl).1
    · rcases eq_or_lt_of_le him with rfl | hilt
      · rw [algIIIX_m hm]; omega
      · rw [algIIIX_of_ge_three_lt hi3 hilt]; split_ifs <;> omega

private lemma algIIIX_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1)
    (hi1 : 1 ≤ i) (him : i ≤ m) : algIIIX g n m i < g := by
  have h := algIIIX_le_three hg hm hB hl hi1 him; omega

private lemma algIIIY_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1)
    (hi1 : 1 ≤ i) (him : i ≤ m) : algIIIY g n m i < g := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact (typeB_init_valid hg (by omega) hB).2.1.2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · rw [algIIIY_two]; exact modDigit_lt (by omega) _
    · rcases eq_or_lt_of_le him with rfl | hilt
      · rw [algIIIY_m hm]; exact modDigit_lt (by omega) _
      · rw [algIIIY_of_ge_three_lt hi3 hilt]; exact modDigit_lt (by omega) _

private lemma algIIIZ_lt {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1)
    (hi1 : 1 ≤ i) (him : i ≤ m - 1) : algIIIZ g n m i < g := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact (typeB_init_valid hg (by omega) hB).2.2.1.2
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
    · rw [algIIIZ_two]; exact modDigit_lt (by omega) _
    · rw [algIIIZ_of_ge_three_lt hi3 (by omega)]; exact modDigit_lt (by omega) _

private lemma algIIIY_ge_two_lt_eq {g n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) :
    algIIIY g n m k =
      modDigit g ((digit g n (2 * m - k - 1) : ℤ) - (algIIIZ g n m (k - 1) : ℤ) - 1) := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · exact algIIIY_two g n m
  · exact algIIIY_of_ge_three_lt hk3 hkm

private lemma algIIIZ_ge_two_lt_eq {g n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) :
    algIIIZ g n m k =
      modDigit g ((digit g n (k - 1) : ℤ) - (algIIIX g n m (k - 1) : ℤ) - (algIIIY g n m k : ℤ) -
        (algIIIC g n m (k - 1) : ℤ)) := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · exact algIIIZ_two g n m
  · exact algIIIZ_of_ge_three_lt hk3 hkm

private lemma algIIIC_ge_two_lt_eq {g n m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) :
    algIIIC g n m k =
      (algIIIX g n m (k - 1) + algIIIY g n m k + algIIIZ g n m k + algIIIC g n m (k - 1) -
        digit g n (k - 1)) / g := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · exact algIIIC_two g n m
  · exact algIIIC_of_ge_three_lt hk3 hkm

private lemma algIIIC_spec {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1) :
    (∀ i ≤ m, algIIIC g n m i ≤ 2) ∧
      ∀ i, 1 ≤ i → i ≤ m →
        (if i = 1 then 1 else algIIIX g n m (i - 1)) + algIIIY g n m i +
          (if i = m then algIIIZ g n m (m - 1) else algIIIZ g n m i) +
          algIIIC g n m (i - 1) = digit g n (i - 1) + algIIIC g n m i * g := by
  have hg0 : 0 < g := by omega
  have hinit := typeB_init_valid hg (by omega) hB
  have hstep : ∀ i, 1 ≤ i → i ≤ m → algIIIC g n m (i - 1) ≤ 2 →
      algIIIC g n m i ≤ 2 ∧
        (if i = 1 then 1 else algIIIX g n m (i - 1)) + algIIIY g n m i +
          (if i = m then algIIIZ g n m (m - 1) else algIIIZ g n m i) +
          algIIIC g n m (i - 1) = digit g n (i - 1) + algIIIC g n m i * g := by
    intro i hi1 him hc_prev
    rcases eq_or_lt_of_le hi1 with heq1 | hi2
    · subst heq1
      simp only [eq_self, ↓reduceIte, show (1 : ℕ) ≠ m by omega, algIIIY_one, algIIIZ_one,
        algIIIC_one]
      rw [show (1 - 1 : ℕ) = 0 by rfl, algIIIC_zero, Nat.add_zero]
      have hdiv := (Nat.mod_add_div (1 + initY1 g n + initZ1 g n) g).symm
      rw [hinit.2.2.2.1, mul_comm] at hdiv
      have hy := hinit.2.1.2; have hz := hinit.2.2.1.2
      exact ⟨Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)), hdiv⟩
    · rcases eq_or_lt_of_le him with heqm | hilt
      · subst heqm
        simp only [show i ≠ 1 by omega, eq_self, ↓reduceIte]
        have hx : algIIIX g n i (i - 1) < g := algIIIX_lt hg hm hB hl (by omega) (by omega)
        have hy : algIIIY g n i i < g := algIIIY_lt hg hm hB hl (by omega) le_rfl
        have hz : algIIIZ g n i (i - 1) < g := algIIIZ_lt hg hm hB hl (by omega) le_rfl
        have hd : digit g n (i - 1) < g := digit_lt hg0 n (i - 1)
        have hms := modDigit_step_eq hg0 hd
          (A := algIIIZ g n i (i - 1) + algIIIX g n i (i - 1) + algIIIC g n i (i - 1))
        have hy_eq : algIIIY g n i i = modDigit g ((digit g n (i - 1) : ℤ) -
            ((algIIIZ g n i (i - 1) + algIIIX g n i (i - 1) +
              algIIIC g n i (i - 1) : ℕ) : ℤ)) := by
          rw [algIIIY_m hm]; push_cast; ring_nf
        have hc_eq : algIIIC g n i i =
            (algIIIZ g n i (i - 1) + algIIIX g n i (i - 1) + algIIIC g n i (i - 1) +
              algIIIY g n i i - digit g n (i - 1)) / g := by
          rw [algIIIC_m hm]; ring_nf
        rw [← hy_eq, ← hc_eq] at hms
        exact ⟨by rw [← hms.2.2]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)),
          by linarith [hms.1]⟩
      · simp only [show i ≠ 1 by omega, show i ≠ m by omega, ↓reduceIte]
        have hx : algIIIX g n m (i - 1) < g := algIIIX_lt hg hm hB hl (by omega) (by omega)
        have hy : algIIIY g n m i < g := algIIIY_lt hg hm hB hl (by omega) (by omega)
        have hz : algIIIZ g n m i < g := algIIIZ_lt hg hm hB hl (by omega) (by omega)
        have hd : digit g n (i - 1) < g := digit_lt hg0 n (i - 1)
        have hms := modDigit_step_eq hg0 hd
          (A := algIIIX g n m (i - 1) + algIIIY g n m i + algIIIC g n m (i - 1))
        have hz_eq : algIIIZ g n m i = modDigit g ((digit g n (i - 1) : ℤ) -
            ((algIIIX g n m (i - 1) + algIIIY g n m i + algIIIC g n m (i - 1) : ℕ) : ℤ)) := by
          rw [algIIIZ_ge_two_lt_eq hi2 hilt]; push_cast; ring_nf
        have hc_eq : algIIIC g n m i =
            (algIIIX g n m (i - 1) + algIIIY g n m i + algIIIC g n m (i - 1) +
              algIIIZ g n m i - digit g n (i - 1)) / g := by
          rw [algIIIC_ge_two_lt_eq hi2 hilt]; ring_nf
        rw [← hz_eq, ← hc_eq] at hms
        exact ⟨by rw [← hms.2.2]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)),
          by linarith [hms.1]⟩
  have hbound : ∀ i ≤ m, algIIIC g n m i ≤ 2 := by
    intro i hi
    induction i with
    | zero => simp
    | succ k ih => exact (hstep (k + 1) (by omega) hi (ih (by omega))).1
  exact ⟨hbound, fun i hi1 him ↦ (hstep i hi1 him (hbound (i - 1) (by omega))).2⟩

/-! ### Repaired Digit Propagation and `i = -1` Discrepancy Counterexample -/

private lemma digit_algIIITemp {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1) :
    (∀ j, digit g (algIIITempP1 g n m) j =
      if j < 2 * m + 1 then
        (if min j (2 * m - j) = 0 then 1 else algIIIX g n m (min j (2 * m - j)))
      else 0) ∧
    (∀ j, digit g (algIIITempP2 g n m) j =
      if j < 2 * (m - 1) + 1 then algIIIY g n m (min j (2 * (m - 1) - j) + 1) else 0) ∧
    (∀ j, digit g (algIIITempP3 g n m) j =
      if j < 2 * (m - 1) then algIIIZ g n m (min j (2 * (m - 1) - 1 - j) + 1) else 0) := by
  have hg0 : 0 < g := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro j; rw [algIIITempP1_def]
    exact digit_mkOddPalindrome hg0 (fun k hk ↦ by
      split_ifs with hk0
      · omega
      · exact algIIIX_lt hg hm hB hl (by omega) hk) j
  · intro j; rw [algIIITempP2_def]
    exact digit_mkOddPalindrome hg0 (fun k hk ↦ algIIIY_lt hg hm hB hl (by omega) (by omega)) j
  · intro j; rw [algIIITempP3_def]
    exact digit_mkEvenPalindrome hg0 (fun k hk ↦ algIIIZ_lt hg hm hB hl (by omega) (by omega)) j

/-- Reusable upper-half column propagation (`j ≥ m + 1`) for any palindrome triple `(p₁, p₂, p₃)`
whose outer digits `1, x'_1..x'_{m-2}`, `y'_1..y'_{m-2}`, `z'_1..z'_{m-2}` agree with
`(algIIIX, algIIIY, algIIIZ)` and whose column-`m + 1` sum `digit g p₁ (m + 1) + carry_{m + 1}`
matches `algIIIX g n m (m - 1) + (if z_{m-2} + 1 ≤ δ_m then 0 else 1)`. -/
private theorem algIII_upper_from_carry {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1)
    {x' y' z' : ℕ → ℕ}
    (hx_lt : ∀ i, 1 ≤ i → i ≤ m → x' i < g)
    (hy_lt : ∀ i, 1 ≤ i → i ≤ m → y' i < g)
    (hz_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g)
    (hx_eq : ∀ i, 1 ≤ i → i ≤ m - 2 → x' i = algIIIX g n m i)
    (hy_eq : ∀ i, 1 ≤ i → i ≤ m - 2 → y' i = algIIIY g n m i)
    (hz_eq : ∀ i, 1 ≤ i → i ≤ m - 2 → z' i = algIIIZ g n m i) :
    let p₁ := mkOddPalindrome g m (fun k ↦ if k = 0 then 1 else x' k)
    let p₂ := mkOddPalindrome g (m - 1) (fun k ↦ y' (k + 1))
    let p₃ := mkEvenPalindrome g (m - 1) (fun k ↦ z' (k + 1))
    digit g p₁ (m + 1) + sumCarry3 g p₁ p₂ p₃ (m + 1) =
        algIIIX g n m (m - 1) +
          (if algIIIZ g n m (m - 2) + 1 ≤ digit g n m then 0 else 1) →
      ∀ j, m + 1 ≤ j → digit g (p₁ + p₂ + p₃) j = digit g n j := by
  dsimp only
  set p₁ := mkOddPalindrome g m (fun k ↦ if k = 0 then 1 else x' k)
  set p₂ := mkOddPalindrome g (m - 1) (fun k ↦ y' (k + 1))
  set p₃ := mkEvenPalindrome g (m - 1) (fun k ↦ z' (k + 1))
  have hg0 : 0 < g := by omega
  have hdp1 : ∀ j, digit g p₁ j =
      if j < 2 * m + 1 then
        (if min j (2 * m - j) = 0 then 1 else x' (min j (2 * m - j)))
      else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ by
      split_ifs with hk0
      · omega
      · exact hx_lt k (by omega) hk)
  have hdp2 : ∀ j, digit g p₂ j =
      if j < 2 * (m - 1) + 1 then y' (min j (2 * (m - 1) - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun k hk ↦ hy_lt (k + 1) (by omega) (by omega))
  have hdp3 : ∀ j, digit g p₃ j =
      if j < 2 * (m - 1) then z' (min j (2 * (m - 1) - 1 - j) + 1) else 0 :=
    digit_mkEvenPalindrome hg0 (fun k hk ↦ hz_lt (k + 1) (by omega) (by omega))
  intro hcm1
  have hprop : ∀ t ≤ m - 3,
      digit g p₁ (m + 1 + t) + sumCarry3 g p₁ p₂ p₃ (m + 1 + t) =
          algIIIX g n m (m - 1 - t) +
            (if algIIIZ g n m (m - 2 - t) + 1 ≤ digit g n (m + t) then 0 else 1) ∧
        ∀ s < t, digit g (p₁ + p₂ + p₃) (m + 1 + s) = digit g n (m + 1 + s) := by
    intro t ht
    induction t with
    | zero => simpa using hcm1
    | succ t ih =>
      obtain ⟨hsum_cur, hprev⟩ := ih (by omega)
      set j := m + 1 + t
      set k := m - 1 - t
      have hp2j : digit g p₂ j = algIIIY g n m (k - 1) := by
        rw [hdp2, ite_eq_left_iff.mpr (by omega),
          show min j (2 * (m - 1) - j) + 1 = k - 1 by omega, hy_eq (k - 1) (by omega) (by omega)]
      have hp3j : digit g p₃ j = algIIIZ g n m (k - 2) := by
        rw [hdp3, ite_eq_left_iff.mpr (by omega),
          show min j (2 * (m - 1) - 1 - j) + 1 = k - 2 by omega,
          hz_eq (k - 2) (by omega) (by omega)]
      have hx_one : digit g p₁ j + sumCarry3 g p₁ p₂ p₃ j = 1 := by
        rw [hsum_cur, algIIIX_of_ge_three_lt (by omega) (by omega),
          show k - 1 = m - 2 - t by omega, show 2 * m - k - 1 = m + t by omega]
        split_ifs <;> omega
      have hyz : algIIIY g n m (k - 1) + algIIIZ g n m (k - 2) + 1 =
          digit g n j + (if algIIIZ g n m (k - 2) + 1 ≤ digit g n j then 0 else 1) * g := by
        rw [algIIIY_ge_two_lt_eq (by omega) (by omega), show 2 * m - (k - 1) - 1 = j by omega,
          show k - 1 - 1 = k - 2 by omega]
        exact y_step_eq hg0 (digit_lt hg0 n j) (algIIIZ_lt hg hm hB hl (by omega) (by omega))
      have htot : digit g p₁ j + digit g p₂ j + digit g p₃ j + sumCarry3 g p₁ p₂ p₃ j =
          digit g n j + (if algIIIZ g n m (k - 2) + 1 ≤ digit g n j then 0 else 1) * g := by
        rw [hp2j, hp3j]; linarith
      have hd_lt : digit g n j < g := digit_lt hg0 n j
      have hdj : digit g (p₁ + p₂ + p₃) j = digit g n j := by
        rw [digit_add3_eq hg0, htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt]
      have hcj : sumCarry3 g p₁ p₂ p₃ (j + 1) =
          if algIIIZ g n m (k - 2) + 1 ≤ digit g n j then 0 else 1 := by
        rw [sumCarry3_succ hg0, htot, Nat.add_mul_div_right _ _ hg0,
          Nat.div_eq_of_lt hd_lt, Nat.zero_add]
      have hp1_next : digit g p₁ (j + 1) = algIIIX g n m (k - 1) := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega),
          show min (j + 1) (2 * m - (j + 1)) = k - 1 by omega,
          ite_eq_right_iff.mpr (by omega), hx_eq (k - 1) (by omega) (by omega)]
      refine ⟨?_, fun s hs ↦ ?_⟩
      · rw [show m + 1 + (t + 1) = j + 1 by omega, hp1_next, hcj,
          show m - 1 - (t + 1) = k - 1 by omega, show m - 2 - (t + 1) = k - 2 by omega,
          show m + (t + 1) = j by omega]
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hslt
        · exact hdj
        · exact hprev s hslt
  obtain ⟨hsum_2m2, hmid⟩ := hprop (m - 3) le_rfl
  rw [show m + 1 + (m - 3) = 2 * m - 2 by omega, show m - 1 - (m - 3) = 2 by omega,
    show m - 2 - (m - 3) = 1 by omega, show m + (m - 3) = 2 * m - 3 by omega,
    algIIIZ_one] at hsum_2m2
  obtain ⟨_, htop1, htop2, hd2m_one, hn_lt⟩ := algIII_top_step hg hm hB hl
  set b2 := if initZ1 g n + 1 ≤ digit g n (2 * m - 3) then 0 else 1
  set c_top := (algIIIX g n m 2 + initY1 g n + b2) / g
  have hcol_2m2 : digit g p₁ (2 * m - 2) + digit g p₂ (2 * m - 2) + digit g p₃ (2 * m - 2) +
      sumCarry3 g p₁ p₂ p₃ (2 * m - 2) = algIIIX g n m 2 + initY1 g n + b2 := by
    rw [hdp2, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 2) (2 * (m - 1) - (2 * m - 2)) + 1 = 1 by omega,
      hy_eq 1 le_rfl (by omega), algIIIY_one, hdp3, ite_eq_right_iff.mpr (by omega)]
    linarith [hsum_2m2]
  have hd_2m2 : digit g (p₁ + p₂ + p₃) (2 * m - 2) = digit g n (2 * m - 2) := by
    rw [digit_add3_eq hg0, hcol_2m2, htop1]
  have hc_2m1 : sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = c_top := by
    rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, sumCarry3_succ hg0, hcol_2m2]
  have hcol_2m1 : digit g p₁ (2 * m - 1) + digit g p₂ (2 * m - 1) + digit g p₃ (2 * m - 1) +
      sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = digit g n (2 * m - 1) := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 1) (2 * m - (2 * m - 1)) = 1 by omega, ite_eq_right_iff.mpr (by omega),
      hx_eq 1 le_rfl (by omega), algIIIX_one, hdp2, ite_eq_right_iff.mpr (by omega),
      hdp3, ite_eq_right_iff.mpr (by omega), hc_2m1]
    simp only [Nat.add_zero]
    exact htop2
  have hd_2m1 : digit g (p₁ + p₂ + p₃) (2 * m - 1) = digit g n (2 * m - 1) := by
    rw [digit_add3_eq hg0, hcol_2m1, Nat.mod_eq_of_lt (digit_lt hg0 n (2 * m - 1))]
  have hc_2m : sumCarry3 g p₁ p₂ p₃ (2 * m) = 0 := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega, sumCarry3_succ hg0, hcol_2m1,
      Nat.div_eq_of_lt (digit_lt hg0 n (2 * m - 1))]
  have hcol_2m : digit g p₁ (2 * m) + digit g p₂ (2 * m) + digit g p₃ (2 * m) +
      sumCarry3 g p₁ p₂ p₃ (2 * m) = 1 := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega), show min (2 * m) (2 * m - 2 * m) = 0 by omega,
      ite_eq_left_iff.mpr (by omega), hdp2, ite_eq_right_iff.mpr (by omega),
      hdp3, ite_eq_right_iff.mpr (by omega), hc_2m]
  have hd_2m : digit g (p₁ + p₂ + p₃) (2 * m) = digit g n (2 * m) := by
    rw [digit_add3_eq hg0, hcol_2m, hd2m_one, Nat.mod_eq_of_lt (by omega : 1 < g)]
  have hc_zero_above : ∀ r, sumCarry3 g p₁ p₂ p₃ (2 * m + 1 + r) = 0 := by
    intro r
    induction r with
    | zero =>
      rw [Nat.add_zero, sumCarry3_succ hg0, hcol_2m, Nat.div_eq_of_lt (by omega : 1 < g)]
    | succ r ih =>
      rw [show 2 * m + 1 + (r + 1) = (2 * m + 1 + r) + 1 by omega, sumCarry3_succ hg0,
        hdp1, ite_eq_right_iff.mpr (by omega), hdp2, ite_eq_right_iff.mpr (by omega),
        hdp3, ite_eq_right_iff.mpr (by omega), ih]
      simp
  intro j hj
  rcases lt_or_ge j (2 * m - 2) with hj1 | hj1
  · have hsub : j = m + 1 + (j - (m + 1)) := by omega
    rw [hsub]; exact hmid (j - (m + 1)) (by omega)
  · rcases eq_or_ne j (2 * m - 2) with rfl | hj2
    · exact hd_2m2
    · rcases eq_or_ne j (2 * m - 1) with rfl | hj3
      · exact hd_2m1
      · rcases eq_or_ne j (2 * m) with rfl | hj4
        · exact hd_2m
        · have hj_ge : 2 * m + 1 ≤ j := by omega
          have hcr := hc_zero_above (j - (2 * m + 1))
          rw [show 2 * m + 1 + (j - (2 * m + 1)) = j by omega] at hcr
          have hnj : n < g ^ j := hn_lt.trans_le (Nat.pow_le_pow_right hg0 hj_ge)
          rw [digit_add3_eq hg0, hdp1, ite_eq_right_iff.mpr (by omega),
            hdp2, ite_eq_right_iff.mpr (by omega), hdp3, ite_eq_right_iff.mpr (by omega),
            hcr, digit_eq_zero_of_lt hnj]
          simp

private lemma algIII_temp_col_sum {g n m i : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1)
    (hi : i < m) :
    digit g (algIIITempP1 g n m) i + digit g (algIIITempP2 g n m) i +
      digit g (algIIITempP3 g n m) i + algIIIC g n m i =
      digit g n i + algIIIC g n m (i + 1) * g := by
  obtain ⟨_, hstep⟩ := algIIIC_spec hg hm hB hl
  obtain ⟨hdp1, hdp2, hdp3⟩ := digit_algIIITemp hg hm hB hl
  have hs := hstep (i + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hs
  have hp1_i : digit g (algIIITempP1 g n m) i = if i + 1 = 1 then 1 else algIIIX g n m i := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega), show min i (2 * m - i) = i by omega]
    rcases eq_or_ne i 0 with rfl | hne
    · simp
    · simp [hne]
  have hp2_i : digit g (algIIITempP2 g n m) i = algIIIY g n m (i + 1) := by
    rw [hdp2, ite_eq_left_iff.mpr (by omega), show min i (2 * (m - 1) - i) + 1 = i + 1 by omega]
  have hp3_i : digit g (algIIITempP3 g n m) i =
      if i + 1 = m then algIIIZ g n m (m - 1) else algIIIZ g n m (i + 1) := by
    rw [hdp3, ite_eq_left_iff.mpr (by omega)]
    rcases eq_or_ne (i + 1) m with heq | hne
    · rw [ite_eq_left_iff.mpr (by omega), show min i (2 * (m - 1) - 1 - i) + 1 = m - 1 by omega]
    · rw [ite_eq_right_iff.mpr (by omega), show min i (2 * (m - 1) - 1 - i) + 1 = i + 1 by omega]
  rw [hp1_i, hp2_i, hp3_i, hs]

private lemma algIII_temp_carry_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1) :
    ∀ i ≤ m, sumCarry3 g (algIIITempP1 g n m) (algIIITempP2 g n m) (algIIITempP3 g n m) i =
      algIIIC g n m i := by
  have hg0 : 0 < g := by omega
  intro i hi
  induction i with
  | zero => simp [sumCarry3_zero hg0]
  | succ i ih =>
    rw [sumCarry3_succ hg0, ih (by omega), algIII_temp_col_sum hg hm hB hl hi,
      Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n i), Nat.zero_add]

/-- Lower-half digit equality for Algorithm III's temporary configuration: `Δ_i = δ_i` for every
`i < m` (`5 ≤ g`, `3 ≤ m`, Type B with `(Nat.digits g n).length = 2 * m + 1`). -/
theorem algIII_temp_digit_eq_of_lt {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1) :
    ∀ i < m, algIIITempDelta g n m i = digit g n i := by
  have hg0 : 0 < g := by omega
  intro i hi
  rw [algIIITempDelta_def, digit_add3_eq hg0, algIII_temp_carry_eq hg hm hB hl i (by omega),
    algIII_temp_col_sum hg hm hB hl hi, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (digit_lt hg0 n i)]

/-- Repaired inductive upper-half digit propagation for Algorithm III's temporary configuration:
for any `i < m` (`0 ≤ i ≤ m - 1`), if `Δ_{m + i} = δ_{m + i}`, then
`Δ_{m + i + 1} = δ_{m + i + 1}`. -/
theorem algIII_temp_digit_succ_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1) :
    ∀ i < m, algIIITempDelta g n m (m + i) = digit g n (m + i) →
      algIIITempDelta g n m (m + i + 1) = digit g n (m + i + 1) := by
  have hg0 : 0 < g := by omega
  obtain ⟨hdp1, hdp2, hdp3⟩ := digit_algIIITemp hg hm hB hl
  set p₁ := algIIITempP1 g n m
  set p₂ := algIIITempP2 g n m
  set p₃ := algIIITempP3 g n m
  obtain ⟨_, htop1, htop2, hd2m_one, _⟩ := algIII_top_step hg hm hB hl
  have hx1_le : initX1 g n ≤ 2 := (typeB_init_valid hg (by omega) hB).1
  have hp_2m2 : digit g p₁ (2 * m - 2) + digit g p₂ (2 * m - 2) + digit g p₃ (2 * m - 2) =
      algIIIX g n m 2 + initY1 g n := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 2) (2 * m - (2 * m - 2)) = 2 by omega, ite_eq_right_iff.mpr (by omega),
      hdp2, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 2) (2 * (m - 1) - (2 * m - 2)) + 1 = 1 by omega, algIIIY_one,
      hdp3, ite_eq_right_iff.mpr (by omega), Nat.add_zero]
  have hp_2m1 : digit g p₁ (2 * m - 1) + digit g p₂ (2 * m - 1) + digit g p₃ (2 * m - 1) =
      initX1 g n := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 1) (2 * m - (2 * m - 1)) = 1 by omega, ite_eq_right_iff.mpr (by omega),
      algIIIX_one, hdp2, ite_eq_right_iff.mpr (by omega), hdp3, ite_eq_right_iff.mpr (by omega)]
    simp only [Nat.add_zero]
  intro i hi hmi
  rw [algIIITempDelta_def] at hmi ⊢
  rcases le_or_gt i (m - 3) with hi_le | hi_gt
  · -- Cases `0 ≤ i ≤ m - 3`
    set k := m - 1 - i
    have hk2 : 2 ≤ k := by omega
    have hkm1 : k ≤ m - 1 := by omega
    have hp1_cur : digit g p₁ (m + i) = algIIIX g n m (k + 1) := by
      rw [hdp1, ite_eq_left_iff.mpr (by omega),
        show min (m + i) (2 * m - (m + i)) = k + 1 by omega, ite_eq_right_iff.mpr (by omega)]
    have hp2_cur : digit g p₂ (m + i) = algIIIY g n m k := by
      rw [hdp2, ite_eq_left_iff.mpr (by omega),
        show min (m + i) (2 * (m - 1) - (m + i)) + 1 = k by omega]
    have hp3_cur : digit g p₃ (m + i) = algIIIZ g n m (k - 1) := by
      rw [hdp3, ite_eq_left_iff.mpr (by omega),
        show min (m + i) (2 * (m - 1) - 1 - (m + i)) + 1 = k - 1 by omega]
    have hx_le : algIIIX g n m (k + 1) ≤ 1 := by
      rcases eq_or_lt_of_le hkm1 with heq | hklt
      · rw [heq, show m - 1 + 1 = m by omega, algIIIX_m hm]; omega
      · rw [algIIIX_of_ge_three_lt (by omega) (by omega)]; split_ifs <;> omega
    set bk := if algIIIZ g n m (k - 1) + 1 ≤ digit g n (m + i) then 0 else 1
    have hyz : algIIIY g n m k + algIIIZ g n m (k - 1) + 1 = digit g n (m + i) + bk * g := by
      rw [algIIIY_ge_two_lt_eq hk2 (by omega), show 2 * m - k - 1 = m + i by omega]
      exact y_step_eq hg0 (digit_lt hg0 n (m + i)) (algIIIZ_lt hg hm hB hl (by omega) (by omega))
    rw [digit_add3_eq hg0, hp1_cur, hp2_cur, hp3_cur] at hmi
    have hmod_cur : (algIIIX g n m (k + 1) + (algIIIY g n m k + algIIIZ g n m (k - 1)) +
        sumCarry3 g p₁ p₂ p₃ (m + i)) % g = digit g n (m + i) := by
      simpa [Nat.add_assoc] using hmi
    obtain ⟨_, hdiv_cur⟩ := sum_eq_one_of_mod_eq hg (digit_lt hg0 n (m + i)) hx_le
      (sumCarry3_le_two hg0) hyz hmod_cur
    have hc_next : sumCarry3 g p₁ p₂ p₃ (m + i + 1) = bk := by
      rw [sumCarry3_succ hg0, hp1_cur, hp2_cur, hp3_cur]
      simpa [Nat.add_assoc] using hdiv_cur
    rcases eq_or_lt_of_le hi_le with rfl | hi_lt
    · -- `i = m - 3`, column `2 * m - 2`
      have hidx : m + (m - 3) + 1 = 2 * m - 2 := by omega
      have hbk_eq : bk = (if initZ1 g n + 1 ≤ digit g n (2 * m - 3) then 0 else 1) := by
        dsimp [bk, k]
        rw [show m - 1 - (m - 3) - 1 = 1 by omega, show m + (m - 3) = 2 * m - 3 by omega,
          algIIIZ_one]
      have hc_2m2 : sumCarry3 g p₁ p₂ p₃ (2 * m - 2) = bk := by rw [← hidx]; exact hc_next
      rw [hidx, digit_add3_eq hg0, hp_2m2, hc_2m2, hbk_eq]
      exact htop1
    · -- `0 ≤ i < m - 3`, column `m + i + 1` (`k ≥ 3`)
      have hx_k : algIIIX g n m k + bk = 1 := by
        rw [algIIIX_of_ge_three_lt (by omega) (by omega), show 2 * m - k - 1 = m + i by omega]
        dsimp [bk]; split_ifs <;> omega
      have hyz_next : algIIIY g n m (k - 1) + algIIIZ g n m (k - 2) + 1 =
          digit g n (m + i + 1) +
            (if algIIIZ g n m (k - 2) + 1 ≤ digit g n (m + i + 1) then 0 else 1) * g := by
        rw [algIIIY_ge_two_lt_eq (by omega) (by omega),
          show 2 * m - (k - 1) - 1 = m + i + 1 by omega, show k - 1 - 1 = k - 2 by omega]
        exact y_step_eq hg0 (digit_lt hg0 n (m + i + 1))
          (algIIIZ_lt hg hm hB hl (by omega) (by omega))
      rw [digit_add3_eq hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (m + i + 1) (2 * m - (m + i + 1)) = k by omega, ite_eq_right_iff.mpr (by omega),
        hdp2, ite_eq_left_iff.mpr (by omega),
        show min (m + i + 1) (2 * (m - 1) - (m + i + 1)) + 1 = k - 1 by omega,
        hdp3, ite_eq_left_iff.mpr (by omega),
        show min (m + i + 1) (2 * (m - 1) - 1 - (m + i + 1)) + 1 = k - 2 by omega, hc_next]
      have htot : algIIIX g n m k + algIIIY g n m (k - 1) + algIIIZ g n m (k - 2) + bk =
          digit g n (m + i + 1) +
            (if algIIIZ g n m (k - 2) + 1 ≤ digit g n (m + i + 1) then 0 else 1) * g := by
        linarith
      rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (digit_lt hg0 n (m + i + 1))]
  · rcases eq_or_ne i (m - 2) with rfl | hi_ne
    · -- Case `i = m - 2`, column `2 * m - 2` → `2 * m - 1`
      rw [show m + (m - 2) = 2 * m - 2 by omega, digit_add3_eq hg0, hp_2m2] at hmi
      set b2 := if initZ1 g n + 1 ≤ digit g n (2 * m - 3) then 0 else 1
      have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
      have hc_eq : sumCarry3 g p₁ p₂ p₃ (2 * m - 2) = b2 :=
        eq_of_add_mod_eq_of_small hg (sumCarry3_le_two hg0) hb2 (hmi.trans htop1.symm)
      have hc_2m1 : sumCarry3 g p₁ p₂ p₃ (2 * m - 1) =
          (algIIIX g n m 2 + initY1 g n + b2) / g := by
        rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, sumCarry3_succ hg0, hp_2m2, hc_eq]
      rw [show m + (m - 2) + 1 = 2 * m - 1 by omega, digit_add3_eq hg0, hp_2m1, hc_2m1, htop2,
        Nat.mod_eq_of_lt (digit_lt hg0 n (2 * m - 1))]
    · -- Case `i = m - 1`, column `2 * m - 1` → `2 * m`
      have hi_eq : i = m - 1 := by omega
      subst hi_eq
      rw [show m + (m - 1) = 2 * m - 1 by omega, digit_add3_eq hg0, hp_2m1] at hmi
      have hc_le : sumCarry3 g p₁ p₂ p₃ (2 * m - 1) ≤ 2 := sumCarry3_le_two hg0
      have hsum_eq : initX1 g n + sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = digit g n (2 * m - 1) := by
        rwa [Nat.mod_eq_of_lt (by omega : initX1 g n + sumCarry3 g p₁ p₂ p₃ (2 * m - 1) < g)]
          at hmi
      have hc_2m : sumCarry3 g p₁ p₂ p₃ (2 * m) = 0 := by
        rw [show 2 * m = (2 * m - 1) + 1 by omega, sumCarry3_succ hg0, hp_2m1, hsum_eq,
          Nat.div_eq_of_lt (digit_lt hg0 n (2 * m - 1))]
      rw [show m + (m - 1) + 1 = 2 * m by omega, digit_add3_eq hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (2 * m) (2 * m - 2 * m) = 0 by omega, ite_eq_left_iff.mpr (by omega),
        hdp2, ite_eq_right_iff.mpr (by omega),
        hdp3, ite_eq_right_iff.mpr (by omega), hc_2m, hd2m_one,
        Nat.mod_eq_of_lt (by omega : 1 < g)]

/-- If the central digit `Δ_m` of Algorithm III's temporary configuration matches `δ_m`, then the
three temporary palindromes already sum to `n`. -/
theorem algIII_temp_sum_eq_of_digit_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1)
    (hdm : algIIITempDelta g n m m = digit g n m) :
    n = algIIITempP1 g n m + algIIITempP2 g n m + algIIITempP3 g n m := by
  have hg0 : 0 < g := by omega
  obtain ⟨hdp1, hdp2, hdp3⟩ := digit_algIIITemp hg hm hB hl
  set p₁ := algIIITempP1 g n m; set p₂ := algIIITempP2 g n m; set p₃ := algIIITempP3 g n m
  have hp1_m : digit g p₁ m = 0 := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega), show min m (2 * m - m) = m by omega,
      ite_eq_right_iff.mpr (by omega), algIIIX_m hm]
  have hp2_m : digit g p₂ m = algIIIY g n m (m - 1) := by
    rw [hdp2, ite_eq_left_iff.mpr (by omega), show min m (2 * (m - 1) - m) + 1 = m - 1 by omega]
  have hp3_m : digit g p₃ m = algIIIZ g n m (m - 2) := by
    rw [hdp3, ite_eq_left_iff.mpr (by omega),
      show min m (2 * (m - 1) - 1 - m) + 1 = m - 2 by omega]
  set bm := if algIIIZ g n m (m - 2) + 1 ≤ digit g n m then 0 else 1
  have hyz : algIIIY g n m (m - 1) + algIIIZ g n m (m - 2) + 1 = digit g n m + bm * g := by
    rw [algIIIY_ge_two_lt_eq (by omega) (by omega), show 2 * m - (m - 1) - 1 = m by omega,
      show m - 1 - 1 = m - 2 by omega]
    exact y_step_eq hg0 (digit_lt hg0 n m) (algIIIZ_lt hg hm hB hl (by omega) (by omega))
  rw [algIIITempDelta_def, digit_add3_eq hg0, hp1_m, hp2_m, hp3_m] at hdm
  have hmod_m : (0 + (algIIIY g n m (m - 1) + algIIIZ g n m (m - 2)) +
      sumCarry3 g p₁ p₂ p₃ m) % g = digit g n m := by simpa [Nat.add_assoc] using hdm
  obtain ⟨_, hdiv_m⟩ := sum_eq_one_of_mod_eq (x := 0) hg (digit_lt hg0 n m) (Nat.zero_le 1)
    (sumCarry3_le_two hg0) hyz hmod_m
  have hcm1 : sumCarry3 g p₁ p₂ p₃ (m + 1) = bm := by
    rw [sumCarry3_succ hg0, hp1_m, hp2_m, hp3_m]; simpa [Nat.add_assoc] using hdiv_m
  have hp1_m1 : digit g p₁ (m + 1) = algIIIX g n m (m - 1) := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (m + 1) (2 * m - (m + 1)) = m - 1 by omega, ite_eq_right_iff.mpr (by omega)]
  have hupper := algIII_upper_from_carry hg hm hB hl
    (fun _ ↦ algIIIX_lt hg hm hB hl) (fun _ ↦ algIIIY_lt hg hm hB hl)
    (fun _ ↦ algIIIZ_lt hg hm hB hl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (by rw [← algIIITempP1_def, ← algIIITempP2_def, ← algIIITempP3_def, hp1_m1, hcm1])
  refine eq_of_forall_digit_eq (g := g) (by omega) fun j ↦ ?_
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · exact (algIII_temp_digit_eq_of_lt hg hm hB hl j hlt).symm
  · rw [digit_add3_eq hg0, hp1_m, hp2_m, hp3_m]; exact hdm.symm
  · exact (hupper j hgt).symm

private lemma algIIIStep_succ3_lt {g n m k xp yp zp cp : ℕ} (hkm : k + 3 < m)
    (hprev : algIIIStep g n m (k + 2) = (xp, yp, zp, cp)) :
    algIIIStep g n m (k + 3) =
      let i := k + 3
      let xi : ℕ := if zp + 1 ≤ digit g n (2 * m - i - 1) then 1 else 0
      let yi := modDigit g ((digit g n (2 * m - i - 1) : ℤ) - (zp : ℤ) - 1)
      let zi := modDigit g ((digit g n (i - 1) : ℤ) - (xp : ℤ) - (yi : ℤ) - (cp : ℤ))
      (xi, yi, zi, (xp + yi + zi + cp - digit g n (i - 1)) / g) := by
  simp [algIIIStep, hkm, hprev]

private lemma algIIIStep_succ3_eq {g n m k xp yp zp cp : ℕ} (hkm : k + 3 = m)
    (hprev : algIIIStep g n m (k + 2) = (xp, yp, zp, cp)) :
    algIIIStep g n m (k + 3) =
      let ym := modDigit g ((digit g n (m - 1) : ℤ) - (zp : ℤ) - (xp : ℤ) - (cp : ℤ))
      (0, ym, 0, (ym + zp + xp + cp - digit g n (m - 1)) / g) := by
  simp [algIIIStep, hkm, hprev]

private lemma modDigit_of_emod_eq {g r : ℕ} {x : ℤ} (h : x % (g : ℤ) = (r : ℤ)) :
    modDigit g x = r := by
  rw [modDigit_def, h, Int.toNat_natCast]

/-- Counterexample witnessing that the `i = -1` inductive step `Δ_{m - 1} = δ_{m - 1} → Δ_m = δ_m`
fails for genuine Type B inputs: at `g = 5`, `m = 3`, `n = 24460 = 1240320_5`, `n` is a `7`-digit
normal integer of Type B.1 satisfying `Δ_2 = 3 = δ_2`, whereas `Δ_3 = 4 ≠ 0 = δ_3`. -/
theorem algIII_prop_neg_one_counterexample :
    (Nat.digits 5 24460).length = 7 ∧
      classifyType 5 24460 = .B1 ∧
      IsNormalNumber 5 24460 ∧
      algIIITempDelta 5 24460 3 2 = digit 5 24460 2 ∧
      algIIITempDelta 5 24460 3 3 ≠ digit 5 24460 3 := by
  have hdig : Nat.digits 5 24460 = [0, 2, 3, 0, 4, 2, 1] := by
    have h : (24460 : ℕ) = Nat.ofDigits 5 [0, 2, 3, 0, 4, 2, 1] := by norm_num [Nat.ofDigits]
    rw [h]
    exact Nat.digits_ofDigits 5 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hlen : (Nat.digits 5 24460).length = 7 := by rw [hdig]; rfl
  have hd0 : digit 5 24460 0 = 0 := by norm_num [digit_def]
  have hd1 : digit 5 24460 1 = 2 := by norm_num [digit_def]
  have hd2 : digit 5 24460 2 = 3 := by norm_num [digit_def]
  have hd3 : digit 5 24460 3 = 0 := by norm_num [digit_def]
  have hd4 : digit 5 24460 4 = 4 := by norm_num [digit_def]
  have hd5 : digit 5 24460 5 = 2 := by norm_num [digit_def]
  have hd6 : digit 5 24460 6 = 1 := by norm_num [digit_def]
  have htype : classifyType 5 24460 = .B1 := by
    have hspec := classifyType_spec (g := 5) (n := 24460) (by decide) (by omega)
    dsimp only at hspec; rw [hlen] at hspec
    have hm1 : modDigit 5 (-4) = 1 := modDigit_of_emod_eq (by norm_num)
    simp only [Nat.reduceSub, hd6, hd5, hd4, hd0] at hspec
    norm_num at hspec; simp only [hm1] at hspec
    cases hc : classifyType 5 24460 <;> rw [hc] at hspec <;> norm_num at hspec
  have hB : (classifyType 5 24460).isTypeB = true := by simp [htype]
  have hnorm : IsNormalNumber 5 24460 := isNormalNumber_of_typeB_odd (m := 3) hB hlen
  have hx1 : initX1 5 24460 = 2 := by
    rw [initX1_def]; dsimp only; rw [htype, hlen, show 7 - 2 = 5 by rfl, hd5]
  have hy1 : initY1 5 24460 = 3 := by
    rw [initY1_def]; dsimp only; rw [htype, hlen, show 7 - 3 = 4 by rfl, hd4]
  have hz1 : initZ1 5 24460 = 1 := by
    rw [initZ1_def]; dsimp only; rw [htype, hlen, show 7 - 3 = 4 by rfl, hd0, hd4]
    exact modDigit_of_emod_eq (by norm_num)
  have s1 : algIIIStep 5 24460 3 1 = (2, 3, 1, 1) := by simp [algIIIStep, hx1, hy1, hz1]
  have s2 : algIIIStep 5 24460 3 2 = (0, 3, 1, 1) := by
    unfold algIIIStep; rw [s1]; dsimp only
    rw [show 2 * 3 - 3 = 3 by rfl, show 2 * 3 - 2 = 4 by rfl, hd3, hd4, hd1,
      show (if 1 + 1 ≤ 0 then _ else _) = modDigit 5 ((4 : ℤ) - 3 - 1) by rfl,
      modDigit_of_emod_eq (r := 0) (by norm_num), modDigit_of_emod_eq (r := 3) (by norm_num),
      modDigit_of_emod_eq (r := 1) (by norm_num)]
  have s3 : algIIIStep 5 24460 3 3 = (0, 1, 0, 0) := by
    rw [algIIIStep_succ3_eq rfl s2]; dsimp only
    rw [show 3 - 1 = 2 by rfl, hd2, modDigit_of_emod_eq (r := 1) (by norm_num)]
  have hp1 : algIIITempP1 5 24460 3 = 21886 := by
    have h3 : ∀ g (f : ℕ → ℕ), mkOddPalindrome g 3 (fun k ↦ if k = 0 then 1 else f k) =
        (g ^ 6 + 1) + f 1 * (g ^ 5 + g) + f 2 * (g ^ 4 + g ^ 2) + f 3 * g ^ 3 := fun g f ↦ by
      rw [mkOddPalindrome_def]; iterate 7 rw [Finset.sum_range_succ]
      rw [Finset.sum_range_zero]; norm_num [Nat.min_def]; ring
    rw [algIIITempP1_def, h3, algIIIX_def, algIIIX_def, algIIIX_def, s1, s2, s3]
    dsimp only; norm_num
  have hp2 : algIIITempP2 5 24460 3 = 2293 := by
    have h2 : ∀ g (f : ℕ → ℕ), mkOddPalindrome g 2 (fun k ↦ f (k + 1)) =
        f 1 * (g ^ 4 + 1) + f 2 * (g ^ 3 + g) + f 3 * g ^ 2 := fun g f ↦ by
      rw [mkOddPalindrome_def]; iterate 5 rw [Finset.sum_range_succ]
      rw [Finset.sum_range_zero]; norm_num [Nat.min_def]; ring
    rw [algIIITempP2_def, show (3 - 1 : ℕ) = 2 by rfl, h2, algIIIY_def, algIIIY_def, algIIIY_def,
      s1, s2, s3]
    dsimp only; norm_num
  have hp3 : algIIITempP3 5 24460 3 = 156 := by
    have h2e : ∀ g (f : ℕ → ℕ), mkEvenPalindrome g 2 (fun k ↦ f (k + 1)) =
        f 1 * (g ^ 3 + 1) + f 2 * (g ^ 2 + g) := fun g f ↦ by
      rw [mkEvenPalindrome_def]; iterate 4 rw [Finset.sum_range_succ]
      rw [Finset.sum_range_zero]; norm_num [Nat.min_def]; ring
    rw [algIIITempP3_def, show (3 - 1 : ℕ) = 2 by rfl, h2e, algIIIZ_def, algIIIZ_def, s1, s2]
    dsimp only; norm_num
  refine ⟨hlen, htype, hnorm, ?_, ?_⟩ <;>
    (rw [algIIITempDelta_def, hp1, hp2, hp3]; norm_num [digit_def])

/-! ### Adjustments III.1–III.3 (i–iv) and Correctness of Algorithm III -/

/-- Adjusted `1`-indexed inner digit sequence `x'_i` (`1 ≤ i ≤ m`) of `p₁` in Algorithm III. -/
def algIIIAdjX (g n m i : ℕ) : ℕ :=
  if i = m then
    if algIIIC g n m m = 0 then 1
    else if algIIIC g n m m = 2 ∧ algIIIZ g n m (m - 1) = g - 1 then 1 else 0
  else if i = m - 1 ∧ algIIIC g n m m = 2 ∧ algIIIY g n m (m - 1) = 0 then
    algIIIX g n m (m - 1) - 1
  else algIIIX g n m i

/-- Adjusted `1`-indexed digit sequence `y'_i` (`1 ≤ i ≤ m`) of `p₂` in Algorithm III. -/
def algIIIAdjY (g n m i : ℕ) : ℕ :=
  if i = m then
    if algIIIC g n m m = 2 ∧ algIIIZ g n m (m - 1) ≠ g - 1 then algIIIY g n m m - 1
    else algIIIY g n m m
  else if i = m - 1 ∧ algIIIC g n m m = 2 then
    if algIIIY g n m (m - 1) = 0 then g - 1 else algIIIY g n m (m - 1) - 1
  else algIIIY g n m i

/-- Adjusted `1`-indexed digit sequence `z'_i` (`1 ≤ i ≤ m - 1`) of `p₃` in Algorithm III. -/
def algIIIAdjZ (g n m i : ℕ) : ℕ :=
  if i = m - 1 ∧ algIIIC g n m m = 2 then
    if algIIIZ g n m (m - 1) = g - 1 then 0 else algIIIZ g n m (m - 1) + 1
  else algIIIZ g n m i

/-- Final odd-length (`2 * m + 1`) palindrome `p₁` produced by Algorithm III. -/
def algIIIP1 (g n m : ℕ) : ℕ :=
  mkOddPalindrome g m (fun k ↦ if k = 0 then 1 else algIIIAdjX g n m k)

/-- Final odd-length (`2 * m - 1`) palindrome `p₂` produced by Algorithm III. -/
def algIIIP2 (g n m : ℕ) : ℕ := mkOddPalindrome g (m - 1) (fun k ↦ algIIIAdjY g n m (k + 1))

/-- Final even-length (`2 * m - 2`) palindrome `p₃` produced by Algorithm III. -/
def algIIIP3 (g n m : ℕ) : ℕ := mkEvenPalindrome g (m - 1) (fun k ↦ algIIIAdjZ g n m (k + 1))

/-- Definitional expansion of `algIIIAdjX`. -/
theorem algIIIAdjX_def (g n m i : ℕ) :
    algIIIAdjX g n m i =
      if i = m then
        if algIIIC g n m m = 0 then 1
        else if algIIIC g n m m = 2 ∧ algIIIZ g n m (m - 1) = g - 1 then 1 else 0
      else if i = m - 1 ∧ algIIIC g n m m = 2 ∧ algIIIY g n m (m - 1) = 0 then
        algIIIX g n m (m - 1) - 1
      else algIIIX g n m i := by rfl

/-- Definitional expansion of `algIIIAdjY`. -/
theorem algIIIAdjY_def (g n m i : ℕ) :
    algIIIAdjY g n m i =
      if i = m then
        if algIIIC g n m m = 2 ∧ algIIIZ g n m (m - 1) ≠ g - 1 then algIIIY g n m m - 1
        else algIIIY g n m m
      else if i = m - 1 ∧ algIIIC g n m m = 2 then
        if algIIIY g n m (m - 1) = 0 then g - 1 else algIIIY g n m (m - 1) - 1
      else algIIIY g n m i := by rfl

/-- Definitional expansion of `algIIIAdjZ`. -/
theorem algIIIAdjZ_def (g n m i : ℕ) :
    algIIIAdjZ g n m i =
      if i = m - 1 ∧ algIIIC g n m m = 2 then
        if algIIIZ g n m (m - 1) = g - 1 then 0 else algIIIZ g n m (m - 1) + 1
      else algIIIZ g n m i := by rfl

/-- Definitional expansion of `algIIIP1`. -/
theorem algIIIP1_def (g n m : ℕ) :
    algIIIP1 g n m = mkOddPalindrome g m (fun k ↦ if k = 0 then 1 else algIIIAdjX g n m k) := by
  rfl

/-- Definitional expansion of `algIIIP2`. -/
theorem algIIIP2_def (g n m : ℕ) :
    algIIIP2 g n m = mkOddPalindrome g (m - 1) (fun k ↦ algIIIAdjY g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIIIP3`. -/
theorem algIIIP3_def (g n m : ℕ) :
    algIIIP3 g n m = mkEvenPalindrome g (m - 1) (fun k ↦ algIIIAdjZ g n m (k + 1)) := by rfl

private lemma algIII_cm_two_invariants {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1)
    (hcm : algIIIC g n m m = 2) :
    1 ≤ algIIIY g n m m ∧
      (algIIIY g n m (m - 1) = 0 → 1 ≤ algIIIX g n m (m - 1)) ∧
      (algIIIY g n m (m - 1) ≠ 0 → algIIIZ g n m (m - 1) = g - 1 →
        1 ≤ algIIIC g n m (m - 1)) := by
  obtain ⟨hc_le, hstep⟩ := algIIIC_spec hg hm hB hl
  have hsm := hstep m (by omega) le_rfl
  simp only [show m ≠ 1 by omega, eq_self, ↓reduceIte, hcm] at hsm
  rw [show 2 * g = g + g by ring] at hsm
  have hsm1 := hstep (m - 1) (by omega) (by omega)
  simp only [show m - 1 ≠ 1 by omega, show m - 1 ≠ m by omega, ↓reduceIte,
    show m - 1 - 1 = m - 2 by omega] at hsm1
  have hcm1_mul : algIIIC g n m (m - 1) * g ≤ g + g := by
    have := Nat.mul_le_mul_right g (hc_le (m - 1) (by omega)); linarith
  have hx_m1_le : algIIIX g n m (m - 1) ≤ g - 2 := by
    rcases eq_or_lt_of_le hm with heq | hm4
    · subst heq; have h := algIIIX_le_three (i := 2) hg le_rfl hB hl (by omega) (by omega)
      rw [show (3 - 1 : ℕ) = 2 by rfl]; omega
    · rw [algIIIX_of_ge_three_lt (by omega) (by omega)]; split_ifs <;> omega
  have hx_m2_le : algIIIX g n m (m - 2) ≤ 3 := algIIIX_le_three hg hm hB hl (by omega) (by omega)
  have hz_m1_lt : algIIIZ g n m (m - 1) < g := algIIIZ_lt hg hm hB hl (by omega) le_rfl
  have hy_m_lt : algIIIY g n m m < g := algIIIY_lt hg hm hB hl (by omega) le_rfl
  have hc_m1_le : algIIIC g n m (m - 1) ≤ 2 := hc_le (m - 1) (by omega)
  have hc_m2_le : algIIIC g n m (m - 2) ≤ 2 := hc_le (m - 2) (by omega)
  have hd_m2_lt : digit g n (m - 2) < g := digit_lt (by omega) n (m - 2)
  refine ⟨by omega, fun hy0 ↦ ?_, fun _ hzg ↦ ?_⟩
  · by_contra hx0
    have hx_eq0 : algIIIX g n m (m - 1) = 0 := by omega
    rw [hx_eq0] at hsm
    have hc2 : algIIIC g n m (m - 1) = 2 := by omega
    rw [hy0, hc2, show 2 * g = g + g by ring] at hsm1; omega
  · by_contra hc0
    have hc_eq0 : algIIIC g n m (m - 1) = 0 := by omega
    rw [hzg, hc_eq0, Nat.zero_mul] at hsm1; omega

/-- Correctness of Algorithm III (`5 ≤ g`, `3 ≤ m`, Type B with
`(Nat.digits g n).length = 2 * m + 1`): `algIIIP1`, `algIIIP2`, and `algIIIP3` are base-`g`
palindromes of exact digit lengths `2 * m + 1`, `2 * m - 1`, and `2 * m - 2` whose sum equals `n`.
-/
theorem algIII_correct {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1) :
    algIIIP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m + 1) ∧
      algIIIP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 1) ∧
      algIIIP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      n = algIIIP1 g n m + algIIIP2 g n m + algIIIP3 g n m := by
  have hg0 : 0 < g := by omega
  have hinit := typeB_init_valid hg (by omega) hB
  obtain ⟨hc_le, hstep⟩ := algIIIC_spec hg hm hB hl
  have hx_lt : ∀ i, 1 ≤ i → i ≤ m → algIIIAdjX g n m i < g := fun i hi1 him ↦ by
    have := algIIIX_lt (i := m - 1) hg hm hB hl (by omega) (by omega)
    have := algIIIX_lt hg hm hB hl hi1 him; rw [algIIIAdjX_def]; split_ifs <;> omega
  have hy_lt : ∀ i, 1 ≤ i → i ≤ m → algIIIAdjY g n m i < g := fun i hi1 him ↦ by
    have := algIIIY_lt (i := m) hg hm hB hl (by omega) le_rfl
    have := algIIIY_lt (i := m - 1) hg hm hB hl (by omega) (by omega)
    have := algIIIY_lt hg hm hB hl hi1 him; rw [algIIIAdjY_def]; split_ifs <;> omega
  have hz_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → algIIIAdjZ g n m i < g := fun i hi1 him ↦ by
    have := algIIIZ_lt (i := m - 1) hg hm hB hl (by omega) le_rfl
    have := algIIIZ_lt hg hm hB hl hi1 him; rw [algIIIAdjZ_def]; split_ifs <;> omega
  have hp1_k_lt : ∀ k ≤ m, (if k = 0 then 1 else algIIIAdjX g n m k) < g := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte]; omega
    · simp only [hk0, ↓reduceIte]; exact hx_lt k (by omega) hk
  have hp1_mem : algIIIP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m + 1) := by
    rw [algIIIP1_def]
    exact mkOddPalindrome_mem_basePalindromesOfLength (by omega) (by simp) hp1_k_lt
  have hp2_mem : algIIIP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 1) := by
    rw [algIIIP2_def, show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
    refine mkOddPalindrome_mem_basePalindromesOfLength (by omega) ?_
      fun k hk ↦ hy_lt (k + 1) (by omega) (by omega)
    rw [algIIIAdjY_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      algIIIY_one]
    exact hinit.2.1.1
  have hp3_mem : algIIIP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 2) := by
    rw [algIIIP3_def, show 2 * m - 2 = 2 * (m - 1) by omega]
    refine mkEvenPalindrome_mem_basePalindromesOfLength (by omega) (by omega) ?_
      fun k hk ↦ hz_lt (k + 1) (by omega) (by omega)
    rw [algIIIAdjZ_def, ite_eq_right_iff.mpr (by omega), algIIIZ_one]; exact hinit.2.2.1.1
  refine ⟨hp1_mem, hp2_mem, hp3_mem, ?_⟩
  set p₁ := algIIIP1 g n m; set p₂ := algIIIP2 g n m; set p₃ := algIIIP3 g n m
  have hdp1 : ∀ j, digit g p₁ j =
      if j < 2 * m + 1 then
        (if min j (2 * m - j) = 0 then 1 else algIIIAdjX g n m (min j (2 * m - j))) else 0 :=
    digit_mkOddPalindrome hg0 hp1_k_lt
  have hdp2 : ∀ j, digit g p₂ j =
      if j < 2 * (m - 1) + 1 then algIIIAdjY g n m (min j (2 * (m - 1) - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 fun k hk ↦ hy_lt (k + 1) (by omega) (by omega)
  have hdp3 : ∀ j, digit g p₃ j =
      if j < 2 * (m - 1) then algIIIAdjZ g n m (min j (2 * (m - 1) - 1 - j) + 1) else 0 :=
    digit_mkEvenPalindrome hg0 fun k hk ↦ hz_lt (k + 1) (by omega) (by omega)
  have hlow : ∀ t ≤ m - 2,
      sumCarry3 g p₁ p₂ p₃ t = algIIIC g n m t ∧
        ∀ s < t, digit g (p₁ + p₂ + p₃) s = digit g n s := by
    intro t ht
    induction t with
    | zero => simp [sumCarry3_zero hg0]
    | succ t ih =>
      obtain ⟨hc_t, hd_prev⟩ := ih (by omega)
      have hp1_t : digit g p₁ t = if t + 1 = 1 then 1 else algIIIX g n m t := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega), show min t (2 * m - t) = t by omega]
        rcases eq_or_ne t 0 with rfl | hne
        · simp
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), algIIIAdjX_def,
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      have hp2_t : digit g p₂ t = algIIIY g n m (t + 1) := by
        rw [hdp2, ite_eq_left_iff.mpr (by omega),
          show min t (2 * (m - 1) - t) + 1 = t + 1 by omega,
          algIIIAdjY_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      have hp3_t : digit g p₃ t = algIIIZ g n m (t + 1) := by
        rw [hdp3, ite_eq_left_iff.mpr (by omega),
          show min t (2 * (m - 1) - 1 - t) + 1 = t + 1 by omega,
          algIIIAdjZ_def, ite_eq_right_iff.mpr (by omega)]
      have hs := hstep (t + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel, ite_eq_right_iff.mpr (show t + 1 = m → _ by omega)] at hs
      have hd_t : digit g (p₁ + p₂ + p₃) t = digit g n t := by
        rw [digit_add3_eq hg0, hp1_t, hp2_t, hp3_t, hc_t, hs, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n t)]
      have hc_t1 : sumCarry3 g p₁ p₂ p₃ (t + 1) = algIIIC g n m (t + 1) := by
        rw [sumCarry3_succ hg0, hp1_t, hp2_t, hp3_t, hc_t, hs, Nat.add_mul_div_right _ _ hg0,
          Nat.div_eq_of_lt (digit_lt hg0 n t), Nat.zero_add]
      exact ⟨hc_t1, fun s hs_lt ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs_lt) with rfl | hslt
        · exact hd_t
        · exact hd_prev s hslt⟩
  obtain ⟨hc_m2, hd_lt_m2⟩ := hlow (m - 2) le_rfl
  set bm := if algIIIZ g n m (m - 2) + 1 ≤ digit g n m then 0 else 1
  have hyz_m : algIIIY g n m (m - 1) + algIIIZ g n m (m - 2) + 1 = digit g n m + bm * g := by
    rw [algIIIY_ge_two_lt_eq (by omega) (by omega), show 2 * m - (m - 1) - 1 = m by omega,
      show m - 1 - 1 = m - 2 by omega]
    exact y_step_eq hg0 (digit_lt hg0 n m) (algIIIZ_lt hg hm hB hl (by omega) (by omega))
  have hmid : digit g (p₁ + p₂ + p₃) (m - 2) = digit g n (m - 2) ∧
      digit g (p₁ + p₂ + p₃) (m - 1) = digit g n (m - 1) ∧
      digit g (p₁ + p₂ + p₃) m = digit g n m ∧
      digit g p₁ (m + 1) + sumCarry3 g p₁ p₂ p₃ (m + 1) = algIIIX g n m (m - 1) + bm := by
    have hcm_le : algIIIC g n m m ≤ 2 := hc_le m le_rfl
    have hsm1 := hstep (m - 1) (by omega) (by omega)
    simp only [show m - 1 ≠ 1 by omega, show m - 1 ≠ m by omega, ↓reduceIte,
      show m - 1 - 1 = m - 2 by omega] at hsm1
    have hsm := hstep m (by omega) le_rfl
    simp only [show m ≠ 1 by omega, eq_self, ↓reduceIte] at hsm
    have hfinish : ∀ c_m1 c_m c_m1_up : ℕ,
        algIIIX g n m (m - 2) + algIIIAdjY g n m (m - 1) + algIIIAdjZ g n m (m - 1) +
            algIIIC g n m (m - 2) = digit g n (m - 2) + c_m1 * g →
          algIIIAdjX g n m (m - 1) + algIIIAdjY g n m m + algIIIAdjZ g n m (m - 1) + c_m1 =
            digit g n (m - 1) + c_m * g →
          algIIIAdjX g n m m + algIIIAdjY g n m (m - 1) + algIIIZ g n m (m - 2) + c_m =
            digit g n m + c_m1_up * g →
          algIIIAdjX g n m (m - 1) + c_m1_up = algIIIX g n m (m - 1) + bm →
          digit g (p₁ + p₂ + p₃) (m - 2) = digit g n (m - 2) ∧
            digit g (p₁ + p₂ + p₃) (m - 1) = digit g n (m - 1) ∧
            digit g (p₁ + p₂ + p₃) m = digit g n m ∧
            digit g p₁ (m + 1) + sumCarry3 g p₁ p₂ p₃ (m + 1) = algIIIX g n m (m - 1) + bm := by
      intro c_m1 c_m c_m1_up h1 h2 h3 h4
      have hcol_m2 : digit g p₁ (m - 2) + digit g p₂ (m - 2) + digit g p₃ (m - 2) +
          sumCarry3 g p₁ p₂ p₃ (m - 2) = digit g n (m - 2) + c_m1 * g := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega),
          show min (m - 2) (2 * m - (m - 2)) = m - 2 by omega, ite_eq_right_iff.mpr (by omega),
          algIIIAdjX_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          hdp2, ite_eq_left_iff.mpr (by omega),
          show min (m - 2) (2 * (m - 1) - (m - 2)) + 1 = m - 1 by omega,
          hdp3, ite_eq_left_iff.mpr (by omega),
          show min (m - 2) (2 * (m - 1) - 1 - (m - 2)) + 1 = m - 1 by omega, hc_m2, h1]
      have hsc_m1 : sumCarry3 g p₁ p₂ p₃ (m - 1) = c_m1 := by
        rw [show m - 1 = (m - 2) + 1 by omega, sumCarry3_succ hg0, hcol_m2,
          Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 2)), Nat.zero_add]
      have hcol_m1 : digit g p₁ (m - 1) + digit g p₂ (m - 1) + digit g p₃ (m - 1) +
          sumCarry3 g p₁ p₂ p₃ (m - 1) = digit g n (m - 1) + c_m * g := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega),
          show min (m - 1) (2 * m - (m - 1)) = m - 1 by omega, ite_eq_right_iff.mpr (by omega),
          hdp2, ite_eq_left_iff.mpr (by omega),
          show min (m - 1) (2 * (m - 1) - (m - 1)) + 1 = m by omega,
          hdp3, ite_eq_left_iff.mpr (by omega),
          show min (m - 1) (2 * (m - 1) - 1 - (m - 1)) + 1 = m - 1 by omega, hsc_m1, h2]
      have hsc_m : sumCarry3 g p₁ p₂ p₃ m = c_m := by
        rw [show m = (m - 1) + 1 by omega, sumCarry3_succ hg0, hcol_m1,
          Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 1)), Nat.zero_add]
      have hcol_m : digit g p₁ m + digit g p₂ m + digit g p₃ m + sumCarry3 g p₁ p₂ p₃ m =
          digit g n m + c_m1_up * g := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega), show min m (2 * m - m) = m by omega,
          ite_eq_right_iff.mpr (by omega), hdp2, ite_eq_left_iff.mpr (by omega),
          show min m (2 * (m - 1) - m) + 1 = m - 1 by omega, hdp3, ite_eq_left_iff.mpr (by omega),
          show min m (2 * (m - 1) - 1 - m) + 1 = m - 2 by omega, algIIIAdjZ_def,
          ite_eq_right_iff.mpr (by omega), hsc_m, h3]
      have hsc_up : sumCarry3 g p₁ p₂ p₃ (m + 1) = c_m1_up := by
        rw [sumCarry3_succ hg0, hcol_m, Nat.add_mul_div_right _ _ hg0,
          Nat.div_eq_of_lt (digit_lt hg0 n m), Nat.zero_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [digit_add3_eq hg0, hcol_m2, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n (m - 2))]
      · rw [digit_add3_eq hg0, hcol_m1, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]
      · rw [digit_add3_eq hg0, hcol_m, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n m)]
      · rw [hdp1, ite_eq_left_iff.mpr (by omega),
          show min (m + 1) (2 * m - (m + 1)) = m - 1 by omega, ite_eq_right_iff.mpr (by omega),
          hsc_up, h4]
    have hx_m : algIIIAdjX g n m m =
        if algIIIC g n m m = 0 then 1
        else if algIIIC g n m m = 2 ∧ algIIIZ g n m (m - 1) = g - 1 then 1 else 0 := by
      rw [algIIIAdjX_def, ite_eq_left_iff.mpr (by omega)]
    have hx_m1 : algIIIAdjX g n m (m - 1) =
        if algIIIC g n m m = 2 ∧ algIIIY g n m (m - 1) = 0 then algIIIX g n m (m - 1) - 1
        else algIIIX g n m (m - 1) := by
      rw [algIIIAdjX_def, ite_eq_right_iff.mpr (by omega)]; split_ifs <;> omega
    have hy_m : algIIIAdjY g n m m =
        if algIIIC g n m m = 2 ∧ algIIIZ g n m (m - 1) ≠ g - 1 then algIIIY g n m m - 1
        else algIIIY g n m m := by
      rw [algIIIAdjY_def, ite_eq_left_iff.mpr (by omega)]
    have hy_m1 : algIIIAdjY g n m (m - 1) =
        if algIIIC g n m m = 2 then
          (if algIIIY g n m (m - 1) = 0 then g - 1 else algIIIY g n m (m - 1) - 1)
        else algIIIY g n m (m - 1) := by
      rw [algIIIAdjY_def, ite_eq_right_iff.mpr (by omega)]; split_ifs <;> omega
    have hz_m1 : algIIIAdjZ g n m (m - 1) =
        if algIIIC g n m m = 2 then
          (if algIIIZ g n m (m - 1) = g - 1 then 0 else algIIIZ g n m (m - 1) + 1)
        else algIIIZ g n m (m - 1) := by
      rw [algIIIAdjZ_def]; split_ifs <;> omega
    rcases (show algIIIC g n m m = 0 ∨ algIIIC g n m m = 1 ∨ algIIIC g n m m = 2 by omega) with
      hcm0 | hcm1 | hcm2
    · rw [hcm0, Nat.zero_mul] at hsm
      simp only [hcm0, eq_self, Nat.reduceEqDiff, false_and,
        ↓reduceIte] at hx_m hx_m1 hy_m hy_m1 hz_m1
      refine hfinish (algIIIC g n m (m - 1)) 0 bm ?_ ?_ ?_ ?_ <;>
        simp only [hx_m, hx_m1, hy_m, hy_m1, hz_m1, Nat.zero_mul] <;> omega
    · rw [hcm1, Nat.one_mul] at hsm
      simp only [hcm1, Nat.reduceEqDiff, false_and, ↓reduceIte] at hx_m hx_m1 hy_m hy_m1 hz_m1
      refine hfinish (algIIIC g n m (m - 1)) 1 bm ?_ ?_ ?_ ?_ <;>
        simp only [hx_m, hx_m1, hy_m, hy_m1, hz_m1, Nat.one_mul] <;> omega
    · obtain ⟨hym_pos, hxm1_pos_of_y0, hcm1_pos_of_ynz⟩ :=
        algIII_cm_two_invariants hg hm hB hl hcm2
      rw [hcm2, show 2 * g = g + g by ring] at hsm
      simp only [hcm2, eq_self, Nat.reduceEqDiff, true_and,
        ↓reduceIte] at hx_m hx_m1 hy_m hy_m1 hz_m1
      by_cases hy0 : algIIIY g n m (m - 1) = 0
      · have hxm1_pos : 1 ≤ algIIIX g n m (m - 1) := hxm1_pos_of_y0 hy0
        simp only [hy0, eq_self, ↓reduceIte] at hsm1 hyz_m hx_m1 hy_m1
        by_cases hzg : algIIIZ g n m (m - 1) = g - 1
        · simp only [hzg, eq_self, ne_eq, not_true_eq_false, ↓reduceIte] at hsm hsm1 hx_m hy_m hz_m1
          refine hfinish (algIIIC g n m (m - 1)) 1 (bm + 1) ?_ ?_ ?_ ?_ <;>
            simp only [hx_m, hx_m1, hy_m, hy_m1, hz_m1, Nat.add_mul, Nat.one_mul] <;> omega
        · simp only [hzg, ne_eq, not_false_eq_true, ↓reduceIte] at hx_m hy_m hz_m1
          refine hfinish (algIIIC g n m (m - 1) + 1) 2 (bm + 1) ?_ ?_ ?_ ?_ <;>
            simp only [hx_m, hx_m1, hy_m, hy_m1, hz_m1, Nat.add_mul, Nat.one_mul,
              show 2 * g = g + g by ring] <;> omega
      · have hym1_pos : 1 ≤ algIIIY g n m (m - 1) := Nat.pos_of_ne_zero hy0
        simp only [hy0, ↓reduceIte] at hx_m1 hy_m1
        by_cases hzg : algIIIZ g n m (m - 1) = g - 1
        · have hcm1_pos : 1 ≤ algIIIC g n m (m - 1) := hcm1_pos_of_ynz hy0 hzg
          have hcg : g ≤ algIIIC g n m (m - 1) * g := by nlinarith
          simp only [hzg, eq_self, ne_eq, not_true_eq_false, ↓reduceIte] at hsm hsm1 hx_m hy_m hz_m1
          refine hfinish (algIIIC g n m (m - 1) - 1) 1 bm ?_ ?_ ?_ ?_ <;>
            simp only [hx_m, hx_m1, hy_m, hy_m1, hz_m1, Nat.sub_mul, Nat.one_mul] <;> omega
        · simp only [hzg, ne_eq, not_false_eq_true, ↓reduceIte] at hx_m hy_m hz_m1
          refine hfinish (algIIIC g n m (m - 1)) 2 bm ?_ ?_ ?_ ?_ <;>
            simp only [hx_m, hx_m1, hy_m, hy_m1, hz_m1, show 2 * g = g + g by ring] <;> omega
  have hupper := algIII_upper_from_carry hg hm hB hl hx_lt hy_lt hz_lt
    (fun _ _ _ ↦ by
      rw [algIIIAdjX_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)])
    (fun _ _ _ ↦ by
      rw [algIIIAdjY_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)])
    (fun _ _ _ ↦ by rw [algIIIAdjZ_def, ite_eq_right_iff.mpr (by omega)]) hmid.2.2.2
  refine eq_of_forall_digit_eq (g := g) (by omega) fun j ↦ ?_
  rcases lt_or_ge j (m - 2) with hj1 | hj1
  · exact (hd_lt_m2 j hj1).symm
  · rcases eq_or_ne j (m - 2) with rfl | hj2; · exact hmid.1.symm
    rcases eq_or_ne j (m - 1) with rfl | hj3; · exact hmid.2.1.symm
    rcases eq_or_ne j m with rfl | hj4; · exact hmid.2.2.1.symm
    exact (hupper j (by omega)).symm

/-- Every Type B integer `n` in base `5 ≤ g` with `(Nat.digits g n).length = 2 * m + 1` (`3 ≤ m`)
is a sum of three base-`g` palindromes. -/
theorem algIII_isSumOfThreePalindromes {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hl : (Nat.digits g n).length = 2 * m + 1) :
    IsSumOfThreePalindromes g n := by
  obtain ⟨hp1, hp2, hp3, hsum⟩ := algIII_correct hg hm hB hl
  have hb1 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega)
    (by omega)).mp hp1).1
  have hb2 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega)
    (by omega)).mp hp2).1
  have hb3 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega)
    (by omega)).mp hp3).1
  rw [isSumOfThreePalindromes_iff]
  exact ⟨algIIIP1 g n m, algIIIP2 g n m, algIIIP3 g n m, isBaseGPalindrome_of_isBasePalindrome hb1,
    isBaseGPalindrome_of_isBasePalindrome hb2, isBaseGPalindrome_of_isBasePalindrome hb3, hsum⟩

/-! ### Worked Decimal Example 3 (First `21` Digits of $\zeta(3)$) -/

/-- Target `21`-digit decimal integer `n = 120205690315959428539` for Worked Example 3. -/
def algIIIExampleN : ℕ := 120205690315959428539

/-- First decimal palindrome `p₁ = 110010100101001010011` for Worked Example 3. -/
def algIIIExampleP1 : ℕ := 110010100101001010011

/-- Second decimal palindrome `p₂ = 9200740505050470029` for Worked Example 3. -/
def algIIIExampleP2 : ℕ := 9200740505050470029

/-- Third decimal palindrome `p₃ = 994849709907948499` for Worked Example 3. -/
def algIIIExampleP3 : ℕ := 994849709907948499

private lemma digits_algIIIExampleN :
    Nat.digits 10 algIIIExampleN =
      [9, 3, 5, 8, 2, 4, 9, 5, 9, 5, 1, 3, 0, 9, 6, 5, 0, 2, 0, 2, 1] := by
  have h : algIIIExampleN =
      Nat.ofDigits 10 [9, 3, 5, 8, 2, 4, 9, 5, 9, 5, 1, 3, 0, 9, 6, 5, 0, 2, 0, 2, 1] := by
    norm_num [algIIIExampleN, Nat.ofDigits]
  rw [h]; exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)

private lemma digit_algIIIExampleN_eq {i r : ℕ}
    (h : 120205690315959428539 / 10 ^ i % 10 = r) : digit 10 algIIIExampleN i = r := by
  rw [digit_def, algIIIExampleN, h]

private lemma classifyType_algIIIExampleN : classifyType 10 algIIIExampleN = .B5 := by
  have hlen : (Nat.digits 10 algIIIExampleN).length = 21 := by rw [digits_algIIIExampleN]; rfl
  have hspec := classifyType_spec (g := 10) (n := algIIIExampleN) (by decide) (by omega)
  dsimp only at hspec; rw [hlen] at hspec
  have hd20 : digit 10 algIIIExampleN 20 = 1 := digit_algIIIExampleN_eq (by norm_num)
  have hd19 : digit 10 algIIIExampleN 19 = 2 := digit_algIIIExampleN_eq (by norm_num)
  have hd18 : digit 10 algIIIExampleN 18 = 0 := digit_algIIIExampleN_eq (by norm_num)
  have hd0 : digit 10 algIIIExampleN 0 = 9 := digit_algIIIExampleN_eq (by norm_num)
  simp only [Nat.reduceSub, hd20, hd19, hd18, hd0] at hspec; norm_num at hspec
  cases hc : classifyType 10 algIIIExampleN <;> rw [hc] at hspec <;> norm_num at hspec

private lemma algIIIStep_succ3_lt_eval {g n m k xp yp zp cp d_up d_lo xi yi zi ci : ℕ}
    (hkm : k + 3 < m) (hprev : algIIIStep g n m (k + 2) = (xp, yp, zp, cp))
    (hdu : digit g n (2 * m - (k + 3) - 1) = d_up) (hdl : digit g n (k + 2) = d_lo)
    (hxi : (if zp + 1 ≤ d_up then 1 else 0) = xi)
    (hyi : modDigit g ((d_up : ℤ) - (zp : ℤ) - 1) = yi)
    (hzi : modDigit g ((d_lo : ℤ) - (xp : ℤ) - (yi : ℤ) - (cp : ℤ)) = zi)
    (hci : (xp + yi + zi + cp - d_lo) / g = ci) :
    algIIIStep g n m (k + 3) = (xi, yi, zi, ci) := by
  rw [algIIIStep_succ3_lt hkm hprev]; dsimp only
  rw [hdu, show k + 3 - 1 = k + 2 by omega, hdl, hxi, hyi, hzi, hci]

private lemma mkOddPal_ten_one (g : ℕ) (f : ℕ → ℕ) :
    mkOddPalindrome g 10 (fun k ↦ if k = 0 then 1 else f k) =
      (g ^ 20 + 1) + f 1 * (g ^ 19 + g) + f 2 * (g ^ 18 + g ^ 2) + f 3 * (g ^ 17 + g ^ 3) +
      f 4 * (g ^ 16 + g ^ 4) + f 5 * (g ^ 15 + g ^ 5) + f 6 * (g ^ 14 + g ^ 6) +
      f 7 * (g ^ 13 + g ^ 7) + f 8 * (g ^ 12 + g ^ 8) + f 9 * (g ^ 11 + g ^ 9) + f 10 * g ^ 10 := by
  rw [mkOddPalindrome_def]; iterate 21 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]; norm_num [Nat.min_def]; ring

private lemma mkOddPal_nine_shift (g : ℕ) (f : ℕ → ℕ) :
    mkOddPalindrome g 9 (fun k ↦ f (k + 1)) =
      f 1 * (g ^ 18 + 1) + f 2 * (g ^ 17 + g) + f 3 * (g ^ 16 + g ^ 2) + f 4 * (g ^ 15 + g ^ 3) +
      f 5 * (g ^ 14 + g ^ 4) + f 6 * (g ^ 13 + g ^ 5) + f 7 * (g ^ 12 + g ^ 6) +
      f 8 * (g ^ 11 + g ^ 7) + f 9 * (g ^ 10 + g ^ 8) + f 10 * g ^ 9 := by
  rw [mkOddPalindrome_def]; iterate 19 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]; norm_num [Nat.min_def]; ring

private lemma mkEvenPal_nine_shift (g : ℕ) (f : ℕ → ℕ) :
    mkEvenPalindrome g 9 (fun k ↦ f (k + 1)) =
      f 1 * (g ^ 17 + 1) + f 2 * (g ^ 16 + g) + f 3 * (g ^ 15 + g ^ 2) + f 4 * (g ^ 14 + g ^ 3) +
      f 5 * (g ^ 13 + g ^ 4) + f 6 * (g ^ 12 + g ^ 5) + f 7 * (g ^ 11 + g ^ 6) +
      f 8 * (g ^ 10 + g ^ 7) + f 9 * (g ^ 9 + g ^ 8) := by
  rw [mkEvenPalindrome_def]; iterate 18 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]; norm_num [Nat.min_def]; ring

/-- Algorithm III applied to `algIIIExampleN` (`g = 10`, `m = 10`) produces the exact palindromes
`algIIIExampleP1`, `algIIIExampleP2`, and `algIIIExampleP3`. -/
theorem algIII_example3_matches_algorithm :
    algIIIP1 10 algIIIExampleN 10 = algIIIExampleP1 ∧
      algIIIP2 10 algIIIExampleN 10 = algIIIExampleP2 ∧
      algIIIP3 10 algIIIExampleN 10 = algIIIExampleP3 := by
  have hlen : (Nat.digits 10 algIIIExampleN).length = 21 := by rw [digits_algIIIExampleN]; rfl
  have hx1 : initX1 10 algIIIExampleN = 1 := by
    rw [initX1_def]; dsimp only; rw [classifyType_algIIIExampleN, hlen, show 21 - 2 = 19 by rfl,
      digit_algIIIExampleN_eq (i := 19) (r := 2) (by norm_num)]
  have hy1 : initY1 10 algIIIExampleN = 9 := by
    rw [initY1_def]; dsimp only; rw [classifyType_algIIIExampleN]
  have hz1 : initZ1 10 algIIIExampleN = 9 := by
    rw [initZ1_def]; dsimp only
    rw [classifyType_algIIIExampleN, digit_algIIIExampleN_eq (i := 0) (r := 9) (by norm_num)]
  have s1 : algIIIStep 10 algIIIExampleN 10 1 = (1, 9, 9, 1) := by simp [algIIIStep, hx1, hy1, hz1]
  have s2 : algIIIStep 10 algIIIExampleN 10 2 = (0, 2, 9, 1) := by
    unfold algIIIStep; rw [s1]; dsimp only
    rw [show 2 * 10 - 3 = 17 by rfl, show 2 * 10 - 2 = 18 by rfl,
      digit_algIIIExampleN_eq (i := 17) (r := 2) (by norm_num),
      digit_algIIIExampleN_eq (i := 18) (r := 0) (by norm_num),
      digit_algIIIExampleN_eq (i := 1) (r := 3) (by norm_num),
      show (if 9 + 1 ≤ 2 then _ else _) = modDigit 10 ((0 : ℤ) - 9 - 1) by rfl,
      modDigit_of_emod_eq (r := 0) (by norm_num), modDigit_of_emod_eq (r := 2) (by norm_num),
      modDigit_of_emod_eq (r := 9) (by norm_num)]
  have s3 : algIIIStep 10 algIIIExampleN 10 3 = (0, 0, 4, 0) :=
    algIIIStep_succ3_lt_eval (by decide) s2 (digit_algIIIExampleN_eq (r := 0) (by norm_num))
      (digit_algIIIExampleN_eq (r := 5) (by norm_num)) (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s4 : algIIIStep 10 algIIIExampleN 10 4 = (1, 0, 8, 0) :=
    algIIIStep_succ3_lt_eval (by decide) s3 (digit_algIIIExampleN_eq (r := 5) (by norm_num))
      (digit_algIIIExampleN_eq (r := 8) (by norm_num)) (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s5 : algIIIStep 10 algIIIExampleN 10 5 = (0, 7, 4, 1) :=
    algIIIStep_succ3_lt_eval (by decide) s4 (digit_algIIIExampleN_eq (r := 6) (by norm_num))
      (digit_algIIIExampleN_eq (r := 2) (by norm_num)) (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s6 : algIIIStep 10 algIIIExampleN 10 6 = (1, 4, 9, 1) :=
    algIIIStep_succ3_lt_eval (by decide) s5 (digit_algIIIExampleN_eq (r := 9) (by norm_num))
      (digit_algIIIExampleN_eq (r := 4) (by norm_num)) (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s7 : algIIIStep 10 algIIIExampleN 10 7 = (0, 0, 7, 0) :=
    algIIIStep_succ3_lt_eval (by decide) s6 (digit_algIIIExampleN_eq (r := 0) (by norm_num))
      (digit_algIIIExampleN_eq (r := 9) (by norm_num)) (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s8 : algIIIStep 10 algIIIExampleN 10 8 = (0, 5, 0, 0) :=
    algIIIStep_succ3_lt_eval (by decide) s7 (digit_algIIIExampleN_eq (r := 3) (by norm_num))
      (digit_algIIIExampleN_eq (r := 5) (by norm_num)) (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s9 : algIIIStep 10 algIIIExampleN 10 9 = (1, 0, 9, 0) :=
    algIIIStep_succ3_lt_eval (by decide) s8 (digit_algIIIExampleN_eq (r := 1) (by norm_num))
      (digit_algIIIExampleN_eq (r := 9) (by norm_num)) (by decide)
      (modDigit_of_emod_eq (by norm_num)) (modDigit_of_emod_eq (by norm_num)) (by norm_num)
  have s10 : algIIIStep 10 algIIIExampleN 10 10 = (0, 5, 0, 1) := by
    rw [algIIIStep_succ3_eq rfl s9]; dsimp only
    rw [show 10 - 1 = 9 by rfl, digit_algIIIExampleN_eq (i := 9) (r := 5) (by norm_num),
      modDigit_of_emod_eq (r := 5) (by norm_num)]
  have hc10 : algIIIC 10 algIIIExampleN 10 10 = 1 := by rw [algIIIC_def, s10]
  have hx : ∀ k, algIIIAdjX 10 algIIIExampleN 10 k = (algIIIStep 10 algIIIExampleN 10 k).1 :=
    fun k ↦ by
      rcases eq_or_ne k 10 with rfl | hk10
      · rw [algIIIAdjX_def, ite_eq_left_iff.mpr (by omega), hc10,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by decide)), s10]
      · rw [algIIIAdjX_def, ite_eq_right_iff.mpr (by omega), hc10,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 (by decide)), algIIIX_def]
  have hy : ∀ k, algIIIAdjY 10 algIIIExampleN 10 k = (algIIIStep 10 algIIIExampleN 10 k).2.1 :=
    fun k ↦ by
      rcases eq_or_ne k 10 with rfl | hk10
      · rw [algIIIAdjY_def, ite_eq_left_iff.mpr (by omega), hc10,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by decide)), algIIIY_def]
      · rw [algIIIAdjY_def, ite_eq_right_iff.mpr (by omega), hc10,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (by decide)), algIIIY_def]
  have hz : ∀ k, algIIIAdjZ 10 algIIIExampleN 10 k = (algIIIStep 10 algIIIExampleN 10 k).2.2.1 :=
    fun k ↦ by
      rw [algIIIAdjZ_def, hc10, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (by decide)), algIIIZ_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [algIIIP1_def, mkOddPal_ten_one, hx, hx, hx, hx, hx, hx, hx, hx, hx, hx,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]; dsimp only; norm_num [algIIIExampleP1]
  · rw [algIIIP2_def, show (10 - 1 : ℕ) = 9 by rfl, mkOddPal_nine_shift,
      hy, hy, hy, hy, hy, hy, hy, hy, hy, hy, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
    dsimp only; norm_num [algIIIExampleP2]
  · rw [algIIIP3_def, show (10 - 1 : ℕ) = 9 by rfl, mkEvenPal_nine_shift,
      hz, hz, hz, hz, hz, hz, hz, hz, hz, s1, s2, s3, s4, s5, s6, s7, s8, s9]
    dsimp only; norm_num [algIIIExampleP3]

/-- Verification of Worked Example 3: `algIIIExampleN` (`21` decimal digits, Type B.5, normal)
equals `algIIIExampleP1 + algIIIExampleP2 + algIIIExampleP3`, where the three summands are base-`10`
palindromes of exact digit lengths `21`, `19`, and `18`. -/
theorem algIII_example3_correct :
    (Nat.digits 10 algIIIExampleN).length = 21 ∧ classifyType 10 algIIIExampleN = .B5 ∧
      IsNormalNumber 10 algIIIExampleN ∧ algIIIExampleP1 ∈ Nat.basePalindromesOfLength 10 21 ∧
      algIIIExampleP2 ∈ Nat.basePalindromesOfLength 10 19 ∧
      algIIIExampleP3 ∈ Nat.basePalindromesOfLength 10 18 ∧
      algIIIExampleN = algIIIExampleP1 + algIIIExampleP2 + algIIIExampleP3 := by
  have hlen : (Nat.digits 10 algIIIExampleN).length = 21 := by rw [digits_algIIIExampleN]; rfl
  have hB : (classifyType 10 algIIIExampleN).isTypeB = true := by simp [classifyType_algIIIExampleN]
  obtain ⟨hp1, hp2, hp3, hsum⟩ := algIII_correct (m := 10) (by decide) (by decide) hB hlen
  obtain ⟨e1, e2, e3⟩ := algIII_example3_matches_algorithm
  rw [e1] at hp1 hsum; rw [e2] at hp2 hsum; rw [e3] at hp3 hsum
  exact ⟨hlen, classifyType_algIIIExampleN, isNormalNumber_of_typeB_odd (m := 10) hB hlen,
    hp1, hp2, hp3, hsum⟩

end Papers.arxiv_1602_06208
