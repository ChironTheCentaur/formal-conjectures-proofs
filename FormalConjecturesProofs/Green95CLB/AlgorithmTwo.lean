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

public import FormalConjecturesProofs.Green95CLB.AlgorithmTwoTemp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm II: Adjustments II.1–II.3 and Main Correctness Theorems

This module formalizes the six-way central adjustment step of Algorithm II (Adjustments II.1,
II.2.i, II.2.ii.a–c, and II.3), proves the main correctness theorems (`algII_correct`,
`algII_correct_of_isNormalNumber`, `isSumOfThreePalindromes_of_algII`) and the six-digit
non-normal specialization (`algII_six_digit_correct_of_not_exc`, `algII_m3_exceptional_temp_eq`),
and verifies the twenty-two-digit decimal worked example on the digits of $e$, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1602_06208.algIIAdjX`, `Papers.arxiv_1602_06208.algIIAdjY`,
  `Papers.arxiv_1602_06208.algIIAdjZ`, `Papers.arxiv_1602_06208.algIIP1`,
  `Papers.arxiv_1602_06208.algIIP2`, `Papers.arxiv_1602_06208.algIIP3`: adjusted half-word
  digit sequences and final palindromes implementing Adjustments II.1–II.3.
* `Papers.arxiv_1602_06208.algII_correct`,
  `Papers.arxiv_1602_06208.algII_correct_of_isNormalNumber`,
  `Papers.arxiv_1602_06208.isSumOfThreePalindromes_of_algII`,
  `Papers.arxiv_1602_06208.algII_six_digit_correct_of_not_exc`,
  `Papers.arxiv_1602_06208.algII_m3_exceptional_temp_eq`: main correctness theorems with exact
  palindrome lengths and central-digit bound `≤ 1`, plus six-digit non-normal corollaries.
* `Papers.arxiv_1602_06208.algIIExampleN`, `Papers.arxiv_1602_06208.algIIExampleP1`,
  `Papers.arxiv_1602_06208.algIIExampleP2`, `Papers.arxiv_1602_06208.algIIExampleP3`,
  `Papers.arxiv_1602_06208.algII_example2_matches_algorithm`,
  `Papers.arxiv_1602_06208.algII_example2_correct`: twenty-two-digit decimal worked example.

## Source correspondence

* Section 3.1, Adjustments II.1–II.3: `algIIAdjX`, `algIIAdjY`, `algIIAdjZ`, `algIIP1`, `algIIP2`,
  `algIIP3`, `algII_correct`, `algII_correct_of_isNormalNumber`, `isSumOfThreePalindromes_of_algII`.
* Section 4, Lemma 4.6 (`δ_5 ≠ 1` non-normal six-digit interface):
  `algII_six_digit_correct_of_not_exc`, `algII_m3_exceptional_temp_eq`.
* Section 3.1, worked decimal example (`n = 2718281828459045235360`):
  `algII_example2_matches_algorithm`, `algII_example2_correct`.
-/

public section

namespace Papers.arxiv_1602_06208

/-! ### Adjustments II.1–II.3 and Final Palindromes -/

/-- Adjusted `1`-indexed half-word digit sequence `x'_i` (`1 ≤ i ≤ m`) for `p₁` in Algorithm II,
implementing Adjustments II.1, II.2.i, II.2.ii.a–c, and II.3. -/
def algIIAdjX (g n m i : ℕ) : ℕ :=
  let cm := algIIC g n m m
  let ym := algIIY g n m m
  let ym1 := algIIY g n m (m - 1)
  let zm1 := algIIZ g n m (m - 1)
  if cm = 1 then
    algIIX g n m i
  else if cm = 0 then
    if ym ≠ 0 then
      if i = m then 1 else algIIX g n m i
    else if ym1 ≠ 0 then
      if i = m then 1 else algIIX g n m i
    else if zm1 ≠ 0 then
      algIIX g n m i
    else
      if i = m then 1 else if i = m - 1 then algIIX g n m (m - 1) - 1 else algIIX g n m i
  else
    if i = m then 1 else algIIX g n m i

/-- Adjusted `1`-indexed half-word digit sequence `y'_i` (`1 ≤ i ≤ m`) for `p₂` in Algorithm II,
implementing Adjustments II.1, II.2.i, II.2.ii.a–c, and II.3. -/
def algIIAdjY (g n m i : ℕ) : ℕ :=
  let cm := algIIC g n m m
  let ym := algIIY g n m m
  let ym1 := algIIY g n m (m - 1)
  let zm1 := algIIZ g n m (m - 1)
  if cm = 1 then
    algIIY g n m i
  else if cm = 0 then
    if ym ≠ 0 then
      if i = m then ym - 1 else algIIY g n m i
    else if ym1 ≠ 0 then
      if i = m then g - 2 else if i = m - 1 then ym1 - 1 else algIIY g n m i
    else if zm1 ≠ 0 then
      if i = m ∨ i = m - 1 then 1 else algIIY g n m i
    else
      if i = m then g - 4 else if i = m - 1 then g - 1 else algIIY g n m i
  else
    if i = m then g - 2 else if i = m - 1 then ym1 - 1 else algIIY g n m i

/-- Adjusted `1`-indexed half-word digit sequence `z'_i` (`1 ≤ i ≤ m - 1`) for `p₃` in
Algorithm II, implementing Adjustments II.1, II.2.i, II.2.ii.a–c, and II.3. -/
def algIIAdjZ (g n m i : ℕ) : ℕ :=
  let cm := algIIC g n m m
  let ym := algIIY g n m m
  let ym1 := algIIY g n m (m - 1)
  let zm1 := algIIZ g n m (m - 1)
  if cm = 1 then
    algIIZ g n m i
  else if cm = 0 then
    if ym ≠ 0 then
      algIIZ g n m i
    else if ym1 ≠ 0 then
      if i = m - 1 then zm1 + 1 else algIIZ g n m i
    else if zm1 ≠ 0 then
      if i = m - 1 then zm1 - 1 else algIIZ g n m i
    else
      if i = m - 1 then 2 else algIIZ g n m i
  else
    if i = m - 1 then 0 else algIIZ g n m i

/-- Final even-length (`2 * m`) palindrome `p₁` produced by Algorithm II. -/
def algIIP1 (g n m : ℕ) : ℕ :=
  mkEvenPalindrome g m (fun k ↦ algIIAdjX g n m (k + 1))

/-- Final odd-length (`2 * m - 1`) palindrome `p₂` produced by Algorithm II. -/
def algIIP2 (g n m : ℕ) : ℕ :=
  mkOddPalindrome g (m - 1) (fun k ↦ algIIAdjY g n m (k + 1))

/-- Final even-length (`2 * m - 2`) palindrome `p₃` produced by Algorithm II. -/
def algIIP3 (g n m : ℕ) : ℕ :=
  mkEvenPalindrome g (m - 1) (fun k ↦ algIIAdjZ g n m (k + 1))

/-- Definitional expansion of `algIIP1`. -/
theorem algIIP1_def (g n m : ℕ) :
    algIIP1 g n m = mkEvenPalindrome g m (fun k ↦ algIIAdjX g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIIP2`. -/
theorem algIIP2_def (g n m : ℕ) :
    algIIP2 g n m = mkOddPalindrome g (m - 1) (fun k ↦ algIIAdjY g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIIP3`. -/
theorem algIIP3_def (g n m : ℕ) :
    algIIP3 g n m = mkEvenPalindrome g (m - 1) (fun k ↦ algIIAdjZ g n m (k + 1)) := by rfl

/-! ### General Adjusted-Tuple Completion Lemma -/

/-- Unified completion lemma for Adjustments II.1, II.2.i, II.2.ii.a, II.2.ii.b, and II.3:
whenever `(x', y', z')` only modifies `(x'_m, y'_m, y'_{m-1}, z'_{m-1})`, matches digits
`m - 2` and `m - 1`, and gives exact column-`m` sum `y_{m-1} + z_{m-2} + 1`, the three palindromes
have exact lengths `2 * m`, `2 * m - 1`, `2 * m - 2` and sum to `n`. -/
private lemma adjusted_sum_eq_of_col_m {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    {x' y' z' : ℕ → ℕ}
    (hx_lt : ∀ i, 1 ≤ i → i ≤ m → x' i < g)
    (hy_lt : ∀ i, 1 ≤ i → i ≤ m → y' i < g)
    (hz_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g)
    (hx_eq : ∀ i, 1 ≤ i → i ≤ m - 1 → x' i = algIIX g n m i)
    (hy_eq : ∀ i, 1 ≤ i → i ≤ m - 2 → y' i = algIIY g n m i)
    (hz_eq : ∀ i, 1 ≤ i → i ≤ m - 2 → z' i = algIIZ g n m i)
    (hcol_m2 : algIIX g n m (m - 1) + y' (m - 1) + z' (m - 1) + algIIC g n m (m - 2) =
      digit g n (m - 2) + ((algIIX g n m (m - 1) + y' (m - 1) + z' (m - 1) +
        algIIC g n m (m - 2)) / g) * g)
    (hcol_m1 : (x' m + y' m + z' (m - 1) +
        (algIIX g n m (m - 1) + y' (m - 1) + z' (m - 1) + algIIC g n m (m - 2)) / g) % g =
      digit g n (m - 1))
    (hcol_m : x' m + y' (m - 1) + algIIZ g n m (m - 2) +
        (x' m + y' m + z' (m - 1) +
          (algIIX g n m (m - 1) + y' (m - 1) + z' (m - 1) + algIIC g n m (m - 2)) / g) / g =
      algIIY g n m (m - 1) + algIIZ g n m (m - 2) + 1) :
    let p₁ := mkEvenPalindrome g m (fun k ↦ x' (k + 1))
    let p₂ := mkOddPalindrome g (m - 1) (fun k ↦ y' (k + 1))
    let p₃ := mkEvenPalindrome g (m - 1) (fun k ↦ z' (k + 1))
    p₁ ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      p₂ ∈ Nat.basePalindromesOfLength g (2 * m - 1) ∧
      p₃ ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      n = p₁ + p₂ + p₃ := by
  dsimp only
  set p₁ := mkEvenPalindrome g m (fun k ↦ x' (k + 1))
  set p₂ := mkOddPalindrome g (m - 1) (fun k ↦ y' (k + 1))
  set p₃ := mkEvenPalindrome g (m - 1) (fun k ↦ z' (k + 1))
  have hg0 : 0 < g := by omega
  have hl : 6 ≤ (Nat.digits g n).length := length_ge_of_assocP1Len hm hL
  have hinit := typeA_init_valid hg (by omega) hA
  have hx1 : 1 ≤ x' 1 := by rw [hx_eq 1 le_rfl (by omega), algIIX_one]; exact hinit.1.1
  have hy1 : 1 ≤ y' 1 := by rw [hy_eq 1 le_rfl (by omega), algIIY_one]; exact hinit.2.1.1
  have hz1 : 1 ≤ z' 1 := by rw [hz_eq 1 le_rfl (by omega), algIIZ_one]; exact hinit.2.2.1.1
  obtain ⟨hp1_mem, hp2_mem, hp3_mem, hsum_lt⟩ :=
    pal_triple_lt_pow hg hm hx1 hy1 hz1 hx_lt hy_lt hz_lt
  refine ⟨hp1_mem, hp2_mem, hp3_mem, ?_⟩
  have hdp1 := digit_mkEvenPalindrome (g := g) (m := m) (f := fun k ↦ x' (k + 1)) hg0
    (fun k hk ↦ hx_lt (k + 1) (by omega) (by omega))
  have hdp2 := digit_mkOddPalindrome (g := g) (m := m - 1) (f := fun k ↦ y' (k + 1)) hg0
    (fun k hk ↦ hy_lt (k + 1) (by omega) (by omega))
  have hdp3 := digit_mkEvenPalindrome (g := g) (m := m - 1) (f := fun k ↦ z' (k + 1)) hg0
    (fun k hk ↦ hz_lt (k + 1) (by omega) (by omega))
  have hpre := prefix_digits_and_carry hg hm hA hL (k := m - 2) (by omega)
    hx_lt hy_lt hz_lt (fun i h1 h2 ↦ hx_eq i h1 (by omega)) hy_eq hz_eq
  have hd_m2 : digit g (p₁ + p₂ + p₃) (m - 2) = digit g n (m - 2) ∧
      sumCarry3 g p₁ p₂ p₃ (m - 1) =
        (algIIX g n m (m - 1) + y' (m - 1) + z' (m - 1) + algIIC g n m (m - 2)) / g := by
    have hp1_m2 : digit g p₁ (m - 2) = algIIX g n m (m - 1) := by
      rw [hdp1, ite_eq_left_iff.mpr (by omega),
        show min (m - 2) (2 * m - 1 - (m - 2)) + 1 = m - 1 by omega,
        hx_eq (m - 1) (by omega) le_rfl]
    have hp2_m2 : digit g p₂ (m - 2) = y' (m - 1) := by
      rw [hdp2, ite_eq_left_iff.mpr (by omega),
        show min (m - 2) (2 * (m - 1) - (m - 2)) + 1 = m - 1 by omega]
    have hp3_m2 : digit g p₃ (m - 2) = z' (m - 1) := by
      rw [hdp3, ite_eq_left_iff.mpr (by omega),
        show min (m - 2) (2 * (m - 1) - 1 - (m - 2)) + 1 = m - 1 by omega]
    refine ⟨?_, ?_⟩
    · rw [digit_add3_eq hg0, hp1_m2, hp2_m2, hp3_m2, hpre.2, hcol_m2, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (digit_lt hg0 n (m - 2))]
    · conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
      rw [sumCarry3_succ hg0, hp1_m2, hp2_m2, hp3_m2, hpre.2]
  have hd_m1 : digit g (p₁ + p₂ + p₃) (m - 1) = digit g n (m - 1) ∧
      sumCarry3 g p₁ p₂ p₃ m =
        (x' m + y' m + z' (m - 1) +
          (algIIX g n m (m - 1) + y' (m - 1) + z' (m - 1) + algIIC g n m (m - 2)) / g) / g := by
    have hp1_m1 : digit g p₁ (m - 1) = x' m := by
      rw [hdp1, ite_eq_left_iff.mpr (by omega),
        show min (m - 1) (2 * m - 1 - (m - 1)) + 1 = m by omega]
    have hp2_m1 : digit g p₂ (m - 1) = y' m := by
      rw [hdp2, ite_eq_left_iff.mpr (by omega),
        show min (m - 1) (2 * (m - 1) - (m - 1)) + 1 = m by omega]
    have hp3_m1 : digit g p₃ (m - 1) = z' (m - 1) := by
      rw [hdp3, ite_eq_left_iff.mpr (by omega),
        show min (m - 1) (2 * (m - 1) - 1 - (m - 1)) + 1 = m - 1 by omega]
    refine ⟨?_, ?_⟩
    · rw [digit_add3_eq hg0, hp1_m1, hp2_m1, hp3_m1, hd_m2.2, hcol_m1]
    · conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [sumCarry3_succ hg0, hp1_m1, hp2_m1, hp3_m1, hd_m2.2]
  have hy_m1_def : algIIY g n m (m - 1) =
      modDigit g ((digit g n m : ℤ) - (algIIZ g n m (m - 2) : ℤ) - 1) := by
    rcases eq_or_lt_of_le hm with rfl | hm4
    · simpa using algIIY_two g n 3
    · simpa [show 2 * m - (m - 1) - 1 = m by omega, show m - 1 - 1 = m - 2 by omega] using
        algIIY_of_ge_three_lt (g := g) (n := n) (m := m) (i := m - 1) (by omega) (by omega)
  have hys_m := y_step_identity hg0 (digit_lt hg0 n m)
    (algIIZ_lt (i := m - 2) hg hm hA hL (by omega) (by omega))
  dsimp only at hys_m; rw [← hy_m1_def] at hys_m
  set b := if algIIZ g n m (m - 2) + 1 ≤ digit g n m then 0 else 1
  have hd_m : digit g (p₁ + p₂ + p₃) m = digit g n m ∧ sumCarry3 g p₁ p₂ p₃ (m + 1) = b := by
    have hp1_m : digit g p₁ m = x' m := by
      rw [hdp1, ite_eq_left_iff.mpr (by omega), show min m (2 * m - 1 - m) + 1 = m by omega]
    have hp2_m : digit g p₂ m = y' (m - 1) := by
      rw [hdp2, ite_eq_left_iff.mpr (by omega), show min m (2 * (m - 1) - m) + 1 = m - 1 by omega]
    have hp3_m : digit g p₃ m = algIIZ g n m (m - 2) := by
      rw [hdp3, ite_eq_left_iff.mpr (by omega),
        show min m (2 * (m - 1) - 1 - m) + 1 = m - 2 by omega, hz_eq (m - 2) (by omega) le_rfl]
    refine ⟨?_, ?_⟩
    · rw [digit_add3_eq hg0, hp1_m, hp2_m, hp3_m, hd_m1.2, hcol_m, hys_m,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (digit_lt hg0 n m)]
    · rw [sumCarry3_succ hg0, hp1_m, hp2_m, hp3_m, hd_m1.2, hcol_m, hys_m,
        Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n m), Nat.zero_add]
  have hd_m_succ : digit g (p₁ + p₂ + p₃) (m + 1) = digit g n (m + 1) := by
    rcases eq_or_lt_of_le hm with rfl | hm4
    · have hb_eq : b = if initZ1 g n + 1 ≤ digit g n 3 then 0 else 1 := by
        dsimp [b]; rw [algIIZ_one]
      have htop := typeA_top_columns (g := g) (n := n) (c := b) hg (by omega) hA
        (by dsimp [b]; split_ifs <;> omega)
      dsimp only at htop
      have hx2_match : algIIX g n 3 2 =
          modDigit g ((digit g n (assocP1Len g n - 2) : ℤ) - (initY1 g n : ℤ) - (b : ℤ)) := by
        rw [hL, algIIX_two, algIIY_one, algIIZ_one, hb_eq]; split_ifs <;> simp
      rw [← hx2_match, hL] at htop
      have hp1_4 : digit g p₁ 4 = algIIX g n 3 2 := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega), show min 4 (2 * 3 - 1 - 4) + 1 = 2 by omega,
          hx_eq 2 (by omega) (by omega)]
      have hp2_4 : digit g p₂ 4 = initY1 g n := by
        rw [hdp2, ite_eq_left_iff.mpr (by omega),
          show min 4 (2 * (3 - 1) - 4) + 1 = 1 by omega, hy_eq 1 le_rfl (by omega), algIIY_one]
      have hp3_4 : digit g p₃ 4 = 0 := by rw [hdp3, ite_eq_right_iff.mpr (by omega)]
      rw [digit_add3_eq hg0, hp1_4, hp2_4, hp3_4, hd_m.2, Nat.add_zero]
      exact htop.2.1
    · have hx_m1 : algIIX g n m (m - 1) + b = 1 := by
        rw [algIIX_of_ge_three_lt (by omega) (by omega),
          show 2 * m - (m - 1) - 1 = m by omega, show m - 1 - 1 = m - 2 by omega]
        dsimp [b]; split_ifs <;> omega
      have hy_m2 : algIIY g n m (m - 2) =
          modDigit g ((digit g n (m + 1) : ℤ) - (algIIZ g n m (m - 3) : ℤ) - 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm4) with h4 | hm5
        · have hm_eq4 : m = 4 := h4.symm
          subst hm_eq4
          exact algIIY_two g n 4
        · rw [algIIY_of_ge_three_lt (by omega) (by omega),
            show 2 * m - (m - 2) - 1 = m + 1 by omega, show m - 2 - 1 = m - 3 by omega]
      have hys_next := y_step_identity hg0 (digit_lt hg0 n (m + 1))
        (algIIZ_lt (i := m - 3) hg hm hA hL (by omega) (by omega))
      dsimp only at hys_next; rw [← hy_m2] at hys_next
      set b' := if algIIZ g n m (m - 3) + 1 ≤ digit g n (m + 1) then 0 else 1
      have hp1_s : digit g p₁ (m + 1) = algIIX g n m (m - 1) := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega),
          show min (m + 1) (2 * m - 1 - (m + 1)) + 1 = m - 1 by omega,
          hx_eq (m - 1) (by omega) le_rfl]
      have hp2_s : digit g p₂ (m + 1) = algIIY g n m (m - 2) := by
        rw [hdp2, ite_eq_left_iff.mpr (by omega),
          show min (m + 1) (2 * (m - 1) - (m + 1)) + 1 = m - 2 by omega,
          hy_eq (m - 2) (by omega) le_rfl]
      have hp3_s : digit g p₃ (m + 1) = algIIZ g n m (m - 3) := by
        rw [hdp3, ite_eq_left_iff.mpr (by omega),
          show min (m + 1) (2 * (m - 1) - 1 - (m + 1)) + 1 = m - 3 by omega,
          hz_eq (m - 3) (by omega) (by omega)]
      rw [digit_add3_eq hg0, hp1_s, hp2_s, hp3_s, hd_m.2,
        show algIIX g n m (m - 1) + algIIY g n m (m - 2) + algIIZ g n m (m - 3) + b =
          digit g n (m + 1) + b' * g by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (digit_lt hg0 n (m + 1))]
  have hstep_i : ∀ i, 1 ≤ i → i ≤ m - 2 →
      digit g (p₁ + p₂ + p₃) (m + i) = digit g n (m + i) →
      digit g (p₁ + p₂ + p₃) (m + i + 1) = digit g n (m + i + 1) ∧
        (i = m - 2 → sumCarry3 g p₁ p₂ p₃ (2 * m) = digit g n (2 * m)) := by
    intro i hi1 hi2 heq_i
    exact upper_step_from_digit_eq hg hm hA hL hi2
      (fun _ ↦ by
        rw [hdp1, ite_eq_left_iff.mpr (by omega),
          show min (m + i) (2 * m - 1 - (m + i)) + 1 = m - i by omega,
          hx_eq (m - i) (by omega) (by omega)])
      (fun h0 ↦ absurd h0 (by omega))
      (by
        rw [hdp2, ite_eq_left_iff.mpr (by omega),
          show min (m + i) (2 * (m - 1) - (m + i)) + 1 = m - 1 - i by omega,
          hy_eq (m - 1 - i) (by omega) (by omega)])
      (fun hilt ↦ by
        rw [hdp3, ite_eq_left_iff.mpr (by omega),
          show min (m + i) (2 * (m - 1) - 1 - (m + i)) + 1 = m - 2 - i by omega,
          hz_eq (m - 2 - i) (by omega) (by omega)])
      (fun _ ↦ by rw [hdp3, ite_eq_right_iff.mpr (by omega)])
      (by
        rw [hdp1, ite_eq_left_iff.mpr (by omega),
          show min (m + i + 1) (2 * m - 1 - (m + i + 1)) + 1 = m - 1 - i by omega,
          hx_eq (m - 1 - i) (by omega) (by omega)])
      (fun hilt ↦ by
        rw [hdp2, ite_eq_left_iff.mpr (by omega),
          show min (m + i + 1) (2 * (m - 1) - (m + i + 1)) + 1 = m - 2 - i by omega,
          hy_eq (m - 2 - i) (by omega) (by omega)])
      (fun _ ↦ by rw [hdp2, ite_eq_right_iff.mpr (by omega)])
      (fun hilt ↦ by
        rw [hdp3, ite_eq_left_iff.mpr (by omega),
          show min (m + i + 1) (2 * (m - 1) - 1 - (m + i + 1)) + 1 = m - 3 - i by omega,
          hz_eq (m - 3 - i) (by omega) (by omega)])
      (fun _ ↦ by rw [hdp3, ite_eq_right_iff.mpr (by omega)])
      heq_i
  have hupper : ∀ k, 1 ≤ k → k ≤ m - 1 →
      digit g (p₁ + p₂ + p₃) (m + k) = digit g n (m + k) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · exact hd_m_succ
      · rw [show m + (r + 1) = m + r + 1 by omega]
        exact (hstep_i r hr_pos (by omega) (ih hr_pos (by omega))).1
  have hc_top : sumCarry3 g p₁ p₂ p₃ (2 * m) = digit g n (2 * m) :=
    (hstep_i (m - 2) (by omega) le_rfl (hupper (m - 2) (by omega) (by omega))).2 rfl
  have hn_lt : n < g ^ (2 * m + 1) := by
    have ht := (typeA_top_columns (g := g) (n := n) (c := 0) hg (by omega) hA (by omega)).2.2.2.2
    rwa [hL] at ht
  apply (eq_of_forall_digit_eq (show 2 ≤ g by omega) ?_).symm
  intro j
  rcases lt_or_ge j (m - 2) with hlt | hge
  · exact hpre.1 j hlt
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · exact hd_m2.1
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
      · simpa [show m - 2 + 1 = m - 1 by omega] using hd_m1.1
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with rfl | hgt3
        · simpa [show m - 2 + 1 + 1 = m by omega] using hd_m.1
        · rcases lt_or_ge j (2 * m) with hj2m | hj2m
          · have hk := hupper (j - m) (by omega) (by omega)
            rwa [show m + (j - m) = j by omega] at hk
          · rcases eq_or_lt_of_le hj2m with rfl | hjgt
            · rw [digit_add3_eq hg0, hdp1, hdp2, hdp3, ite_eq_right_iff.mpr (by omega),
                ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hc_top,
                zero_add, zero_add, zero_add, Nat.mod_eq_of_lt (digit_lt hg0 n (2 * m))]
            · rw [digit_eq_zero_of_lt (hsum_lt.trans_le (Nat.pow_le_pow_right hg0 hjgt)),
                digit_eq_zero_of_lt (hn_lt.trans_le (Nat.pow_le_pow_right hg0 hjgt))]

/-! ### Branch Verification for Adjustments II.1–II.3 -/

/-- Shared `m = 3` base-`g` identity when `c_3 = 0`, `y_3 = 0`, `y_2 = 0`, and `z_2 = 0`: adding
`g ^ 3` to the temporary three-palindrome sum recovers `n` (`c_2 = δ_2 ∈ {0, 1}`). -/
private lemma algII_temp_m3_add_cube_eq {g n : ℕ} (hg : 5 ≤ g)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 6)
    (hc3 : algIIC g n 3 3 = 0) (hy3 : algIIY g n 3 3 = 0)
    (hy2 : algIIY g n 3 2 = 0) (hz2 : algIIZ g n 3 2 = 0) :
    algIITempP1 g n 3 + algIITempP2 g n 3 + algIITempP3 g n 3 + g ^ 3 = n := by
  have hg0 : 0 < g := by omega
  have hl : 6 ≤ (Nat.digits g n).length := length_ge_of_assocP1Len (by decide : 3 ≤ 3) hL
  have hinit := typeA_init_valid hg (by omega) hA
  obtain ⟨_, hcol_spec⟩ := algIIC_spec hg (by decide : 3 ≤ 3) hA hL
  have hcol_m_step := step_m_eq n hg (by decide : 3 ≤ 3)
  have htemp_expand : algIITempP1 g n 3 + algIITempP2 g n 3 + algIITempP3 g n 3 + g ^ 3 =
      (initX1 g n + initY1 g n + initZ1 g n) + algIIX g n 3 2 * g +
        (initZ1 g n + 1) * g ^ 3 + (algIIX g n 3 2 + initY1 g n) * g ^ 4 +
        initX1 g n * g ^ 5 := by
    rw [algIITempP1_def, algIITempP2_def, algIITempP3_def]
    simp only [mkEvenPalindrome_def, mkOddPalindrome_def, Finset.sum_range_succ,
      Finset.sum_range_zero,
      show min 0 5 + 1 = 1 by rfl, show min 1 4 + 1 = 2 by rfl, show min 2 3 + 1 = 3 by rfl,
      show min 3 2 + 1 = 3 by rfl, show min 4 1 + 1 = 2 by rfl, show min 5 0 + 1 = 1 by rfl,
      show min 0 4 + 1 = 1 by rfl, show min 1 3 + 1 = 2 by rfl, show min 2 2 + 1 = 3 by rfl,
      show min 3 1 + 1 = 2 by rfl, show min 4 0 + 1 = 1 by rfl,
      show min 0 3 + 1 = 1 by rfl, show min 1 2 + 1 = 2 by rfl, show min 2 1 + 1 = 2 by rfl,
      show min 3 0 + 1 = 1 by rfl, Nat.reduceSub, Nat.reduceMul]
    rw [algIIX_one, algIIY_one, algIIZ_one, algIIX_m (by decide : 3 ≤ 3), hy3, hy2, hz2]
    ring
  have e0 : initX1 g n + initY1 g n + initZ1 g n = digit g n 0 + algIIC g n 3 1 * g := by
    simpa only [algIIX_one, algIIY_one, algIIZ_one, algIIC_zero, Nat.add_zero, Nat.sub_self] using
      hcol_spec 1 le_rfl (by decide)
  have hcol1 : algIIX g n 3 2 + algIIC g n 3 1 = digit g n 1 + algIIC g n 3 2 * g := by
    simpa [hy2, hz2] using hcol_spec 2 (by decide) le_rfl
  have hd2_eq : algIIC g n 3 2 = digit g n 2 := by
    have hstep3 : algIIY g n 3 3 + algIIZ g n 3 2 + algIIC g n 3 2 =
        digit g n 2 + algIIC g n 3 3 * g := hcol_m_step
    rw [hy3, hz2, hc3] at hstep3; omega
  have hys3 := y_step_identity hg0 (digit_lt hg0 n 3) hinit.2.2.1.2
  dsimp only at hys3
  have hy2_zero : modDigit g ((digit g n 3 : ℤ) - (initZ1 g n : ℤ) - 1) = 0 := by
    simpa [algIIY_two, algIIZ_one] using hy2
  rw [hy2_zero, zero_add] at hys3
  set b := if initZ1 g n + 1 ≤ digit g n 3 then 0 else 1
  have htop := typeA_top_columns (g := g) (n := n) (c := b) hg (by omega) hA
    (by dsimp [b]; split_ifs <;> omega)
  dsimp only at htop
  have hx2_match : algIIX g n 3 2 =
      modDigit g ((digit g n (assocP1Len g n - 2) : ℤ) - (initY1 g n : ℤ) - (b : ℤ)) := by
    rw [hL, algIIX_two, algIIY_one, algIIZ_one]; dsimp [b]; split_ifs <;> simp
  rw [← hx2_match, hL] at htop
  set c_top := (algIIX g n 3 2 + initY1 g n + b) / g
  have hcol4 : algIIX g n 3 2 + initY1 g n + b = digit g n 4 + c_top * g := by
    have h := (Nat.mod_add_div (algIIX g n 3 2 + initY1 g n + b) g).symm
    rw [htop.2.1, mul_comm] at h; exact h
  have hcol5 : initX1 g n + c_top = digit g n 5 + digit g n 6 * g := by
    have h := (Nat.mod_add_div (initX1 g n + c_top) g).symm
    rw [htop.2.2.1, htop.2.2.2.1, mul_comm] at h; exact h
  have hn_full : n = digit g n 0 * g ^ 0 + digit g n 1 * g ^ 1 + digit g n 2 * g ^ 2 +
      digit g n 3 * g ^ 3 + digit g n 4 * g ^ 4 + digit g n 5 * g ^ 5 +
      digit g n 6 * g ^ 6 := by
    have step : ∀ k, n % g ^ (k + 1) = n % g ^ k + digit g n k * g ^ k := fun k ↦ by
      have h1 := (Nat.mod_add_div (n % g ^ (k + 1)) (g ^ k)).symm
      rw [Nat.mod_mod_of_dvd n (pow_dvd_pow g (Nat.le_succ k)),
        show (n % g ^ (k + 1)) / g ^ k = digit g n k by
          rw [pow_succ, Nat.mod_mul_right_div_self, digit_def]] at h1
      linarith
    have hn_mod7 : n = n % g ^ 7 := (Nat.mod_eq_of_lt htop.2.2.2.2).symm
    have s0 := step 0; have s1 := step 1; have s2 := step 2; have s3 := step 3
    have s4 := step 4; have s5 := step 5; have s6 := step 6
    have m0 : n % g ^ 0 = 0 := Nat.mod_one n
    linarith
  calc algIITempP1 g n 3 + algIITempP2 g n 3 + algIITempP3 g n 3 + g ^ 3
      = (initX1 g n + initY1 g n + initZ1 g n) + algIIX g n 3 2 * g +
          (initZ1 g n + 1) * g ^ 3 + (algIIX g n 3 2 + initY1 g n) * g ^ 4 +
          initX1 g n * g ^ 5 := htemp_expand
    _ = (digit g n 0 + algIIC g n 3 1 * g) + algIIX g n 3 2 * g +
          (initZ1 g n + 1) * g ^ 3 + (algIIX g n 3 2 + initY1 g n) * g ^ 4 +
          initX1 g n * g ^ 5 := by rw [e0]
    _ = digit g n 0 + (algIIX g n 3 2 + algIIC g n 3 1) * g +
          (initZ1 g n + 1) * g ^ 3 + (algIIX g n 3 2 + initY1 g n) * g ^ 4 +
          initX1 g n * g ^ 5 := by ring
    _ = digit g n 0 + (digit g n 1 + digit g n 2 * g) * g +
          (digit g n 3 + b * g) * g ^ 3 + (algIIX g n 3 2 + initY1 g n) * g ^ 4 +
          initX1 g n * g ^ 5 := by rw [hcol1, hd2_eq, hys3]
    _ = digit g n 0 + digit g n 1 * g + digit g n 2 * g ^ 2 + digit g n 3 * g ^ 3 +
          (algIIX g n 3 2 + initY1 g n + b) * g ^ 4 + initX1 g n * g ^ 5 := by ring
    _ = digit g n 0 + digit g n 1 * g + digit g n 2 * g ^ 2 + digit g n 3 * g ^ 3 +
          (digit g n 4 + c_top * g) * g ^ 4 + initX1 g n * g ^ 5 := by rw [hcol4]
    _ = digit g n 0 + digit g n 1 * g + digit g n 2 * g ^ 2 + digit g n 3 * g ^ 3 +
          digit g n 4 * g ^ 4 + (initX1 g n + c_top) * g ^ 5 := by ring
    _ = digit g n 0 + digit g n 1 * g + digit g n 2 * g ^ 2 + digit g n 3 * g ^ 3 +
          digit g n 4 * g ^ 4 + (digit g n 5 + digit g n 6 * g) * g ^ 5 := by rw [hcol5]
    _ = n := by
        conv_rhs => rw [hn_full]
        have h6 : g ^ 6 = g * g ^ 5 := by ring
        rw [h6]; simp only [pow_zero, mul_one, pow_one]; ring

private lemma adjusted_non_corner_sum_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (hnot_c : ¬ (algIIC g n m m = 0 ∧ algIIY g n m m = 0 ∧
      algIIY g n m (m - 1) = 0 ∧ algIIZ g n m (m - 1) = 0))
    (hzm1_lt : algIIAdjZ g n m (m - 1) < g)
    (hcol_m2 : algIIX g n m (m - 1) + algIIAdjY g n m (m - 1) + algIIAdjZ g n m (m - 1) +
        algIIC g n m (m - 2) =
      digit g n (m - 2) + ((algIIX g n m (m - 1) + algIIAdjY g n m (m - 1) +
        algIIAdjZ g n m (m - 1) + algIIC g n m (m - 2)) / g) * g)
    (hcol_m1 : (algIIAdjX g n m m + algIIAdjY g n m m + algIIAdjZ g n m (m - 1) +
        (algIIX g n m (m - 1) + algIIAdjY g n m (m - 1) + algIIAdjZ g n m (m - 1) +
          algIIC g n m (m - 2)) / g) % g = digit g n (m - 1))
    (hcol_m : algIIAdjX g n m m + algIIAdjY g n m (m - 1) + algIIZ g n m (m - 2) +
        (algIIAdjX g n m m + algIIAdjY g n m m + algIIAdjZ g n m (m - 1) +
          (algIIX g n m (m - 1) + algIIAdjY g n m (m - 1) + algIIAdjZ g n m (m - 1) +
            algIIC g n m (m - 2)) / g) / g =
      algIIY g n m (m - 1) + algIIZ g n m (m - 2) + 1) :
    (∀ i, 1 ≤ i → i ≤ m → algIIAdjX g n m i < g) ∧
      algIIAdjX g n m m ≤ 1 ∧
      algIIP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIIP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 1) ∧
      algIIP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      n = algIIP1 g n m + algIIP2 g n m + algIIP3 g n m := by
  have hx_eq : ∀ i, 1 ≤ i → i ≤ m - 1 → algIIAdjX g n m i = algIIX g n m i := by
    intro i _ hi
    dsimp only [algIIAdjX]
    split_ifs with h1 h2 h3 h4 h5 <;> first | rfl | omega
  have hy_eq : ∀ i, 1 ≤ i → i ≤ m - 2 → algIIAdjY g n m i = algIIY g n m i := by
    intro i _ hi; dsimp only [algIIAdjY]; split_ifs <;> first | rfl | omega
  have hz_eq : ∀ i, 1 ≤ i → i ≤ m - 2 → algIIAdjZ g n m i = algIIZ g n m i := by
    intro i _ hi; dsimp only [algIIAdjZ]; split_ifs <;> first | rfl | omega
  have hx_lt : ∀ i, 1 ≤ i → i ≤ m → algIIAdjX g n m i < g := by
    intro i h1 h2
    have hxi := algIIX_lt hg hm hA hL h1 h2
    dsimp only [algIIAdjX]; split_ifs <;> omega
  have hxm_le : algIIAdjX g n m m ≤ 1 := by
    have hxm0 := algIIX_m (g := g) (n := n) hm
    dsimp only [algIIAdjX]; split_ifs <;> omega
  have hy_lt : ∀ i, 1 ≤ i → i ≤ m → algIIAdjY g n m i < g := by
    intro i h1 h2
    have hyi := algIIY_lt hg hm hA hL h1 h2
    have hym := algIIY_lt (i := m) hg hm hA hL (by omega) le_rfl
    have hym1 := algIIY_lt (i := m - 1) hg hm hA hL (by omega) (by omega)
    dsimp only [algIIAdjY]; split_ifs <;> omega
  have hz_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → algIIAdjZ g n m i < g := by
    intro i h1 h2
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact hzm1_lt
    · rw [hz_eq i h1 (by omega)]; exact algIIZ_lt hg hm hA hL h1 h2
  have hadj := adjusted_sum_eq_of_col_m hg hm hA hL hx_lt hy_lt hz_lt hx_eq hy_eq hz_eq
    hcol_m2 hcol_m1 hcol_m
  exact ⟨hx_lt, hxm_le, hadj.1, hadj.2.1, hadj.2.2.1, hadj.2.2.2⟩

/-- Core correctness theorem for Algorithm II under `(δ_{m-1} ≠ 0 ∨ l = 2 * m)` and the excluded
`m = 3` zero-carry corner `¬ (c_m = 0 ∧ y_m = 0 ∧ y_{m-1} = 0 ∧ z_{m-1} = 0 ∧ c_{m-1} = 0)`. -/
private theorem algII_correct_core {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (hno_c2_a56 : digit g n (m - 1) ≠ 0 ∨ (Nat.digits g n).length = 2 * m)
    (hnot_exc : ¬ (algIIC g n m m = 0 ∧ algIIY g n m m = 0 ∧ algIIY g n m (m - 1) = 0 ∧
      algIIZ g n m (m - 1) = 0 ∧ algIIC g n m (m - 1) = 0)) :
    algIIP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIIP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 1) ∧
      algIIP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      n = algIIP1 g n m + algIIP2 g n m + algIIP3 g n m ∧
      digit g (algIIP1 g n m) (m - 1) ≤ 1 ∧
      digit g (algIIP1 g n m) m ≤ 1 := by
  have hg0 : 0 < g := by omega
  have hl : 6 ≤ (Nat.digits g n).length := length_ge_of_assocP1Len hm hL
  obtain ⟨hc_le_all, hcol_spec⟩ := algIIC_spec hg hm hA hL
  have hcol_m_step := step_m_eq n hg hm
  have hc_m_le : algIIC g n m m ≤ 2 := hc_le_all m le_rfl
  have hc_m1_le : algIIC g n m (m - 1) ≤ 2 := hc_le_all (m - 1) (by omega)
  have hc_m2_le : algIIC g n m (m - 2) ≤ 2 := hc_le_all (m - 2) (by omega)
  have hcol_prev := hcol_spec (m - 1) (by omega) le_rfl
  simp only [show m - 1 - 1 = m - 2 by omega] at hcol_prev
  have hc_prev_div : (algIIX g n m (m - 1) + algIIY g n m (m - 1) + algIIZ g n m (m - 1) +
      algIIC g n m (m - 2)) / g = algIIC g n m (m - 1) := by
    rw [hcol_prev, Nat.add_mul_div_right _ _ hg0,
      Nat.div_eq_of_lt (digit_lt hg0 n (m - 2)), Nat.zero_add]
  have hzm1_lt : algIIZ g n m (m - 1) < g := algIIZ_lt (i := m - 1) hg hm hA hL (by omega) le_rfl
  have hm1_ne : m - 1 ≠ m := by omega
  suffices hmain :
      (∀ i, 1 ≤ i → i ≤ m → algIIAdjX g n m i < g) ∧
      algIIAdjX g n m m ≤ 1 ∧
      algIIP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIIP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 1) ∧
      algIIP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      n = algIIP1 g n m + algIIP2 g n m + algIIP3 g n m by
    obtain ⟨hx_lt, hxm_le, hp1, hp2, hp3, hsum⟩ := hmain
    have hdp1 := digit_mkEvenPalindrome (g := g) (m := m)
      (f := fun k ↦ algIIAdjX g n m (k + 1)) hg0 (fun k hk ↦ hx_lt (k + 1) (by omega) (by omega))
    have hc1 : digit g (algIIP1 g n m) (m - 1) = algIIAdjX g n m m := by
      rw [algIIP1_def, hdp1, ite_eq_left_iff.mpr (by omega),
        show min (m - 1) (2 * m - 1 - (m - 1)) + 1 = m by omega]
    have hc2 : digit g (algIIP1 g n m) m = algIIAdjX g n m m := by
      rw [algIIP1_def, hdp1, ite_eq_left_iff.mpr (by omega),
        show min m (2 * m - 1 - m) + 1 = m by omega]
    exact ⟨hp1, hp2, hp3, hsum, hc1 ▸ hxm_le, hc2 ▸ hxm_le⟩
  rcases eq_or_ne (algIIC g n m m) 1 with hcm1 | hcm_ne1
  · -- Case II.1: `c_m = 1`
    refine adjusted_non_corner_sum_eq hg hm hA hL (by omega)
      (by simp [algIIAdjZ, hcm1, hzm1_lt]) ?_ ?_ ?_
    · simp only [algIIAdjY, algIIAdjZ, hcm1, ↓reduceIte, hc_prev_div]; exact hcol_prev
    · simp only [algIIAdjX, algIIAdjY, algIIAdjZ, hcm1, ↓reduceIte, hc_prev_div, algIIX_m hm,
        zero_add, hcol_m_step, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]
    · simp only [algIIAdjX, algIIAdjY, algIIAdjZ, hcm1, ↓reduceIte, hc_prev_div, algIIX_m hm,
        zero_add, hcol_m_step, one_mul]
      rw [Nat.add_div_right _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 1)), Nat.zero_add]
  · rcases eq_or_ne (algIIC g n m m) 0 with hcm0 | hcm_ne0
    · by_cases hym : algIIY g n m m ≠ 0
      · -- Subcase II.2.i: `c_m = 0, y_m ≠ 0`
        have hsum_m1 : 1 + (algIIY g n m m - 1) + algIIZ g n m (m - 1) + algIIC g n m (m - 1) =
            digit g n (m - 1) := by rw [hcm0] at hcol_m_step; omega
        refine adjusted_non_corner_sum_eq hg hm hA hL (fun h ↦ hym h.2.1)
          (by simp [algIIAdjZ, hcm0, hym, hzm1_lt]) ?_ ?_ ?_
        · have hy_adj : algIIAdjY g n m (m - 1) = algIIY g n m (m - 1) := by
            simp [algIIAdjY, hcm0, hym, hm1_ne]
          have hz_adj : algIIAdjZ g n m (m - 1) = algIIZ g n m (m - 1) := by
            simp [algIIAdjZ, hcm0, hym]
          rw [hy_adj, hz_adj, hc_prev_div]
          exact hcol_prev
        · simp [algIIAdjX, algIIAdjY, algIIAdjZ, hcm0, hym, hm1_ne, hc_prev_div, hsum_m1,
            Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]
        · simp [algIIAdjX, algIIAdjY, algIIAdjZ, hcm0, hym, hm1_ne, hc_prev_div, hsum_m1,
            Nat.div_eq_of_lt (digit_lt hg0 n (m - 1))]
          omega
      · push Not at hym
        by_cases hym1 : algIIY g n m (m - 1) ≠ 0
        · -- Subcase II.2.ii.a: `c_m = 0, y_m = 0, y_{m-1} ≠ 0`
          have hzm1_lt_gm1 : algIIZ g n m (m - 1) + 1 < g := by
            have hd_lt := digit_lt hg0 n (m - 1); have hd_m2_lt := digit_lt hg0 n (m - 2)
            rw [hym, hcm0] at hcol_m_step
            by_contra hge
            have hzm1_eq : algIIZ g n m (m - 1) = g - 1 := by omega
            have hcm1_0 : algIIC g n m (m - 1) = 0 := by omega
            rw [hzm1_eq, hcm1_0] at hcol_prev; omega
          have hsum_m2 : algIIX g n m (m - 1) + (algIIY g n m (m - 1) - 1) +
              (algIIZ g n m (m - 1) + 1) + algIIC g n m (m - 2) =
              algIIX g n m (m - 1) + algIIY g n m (m - 1) + algIIZ g n m (m - 1) +
                algIIC g n m (m - 2) := by omega
          have hsum_m1 : 1 + (g - 2) + (algIIZ g n m (m - 1) + 1) + algIIC g n m (m - 1) =
              digit g n (m - 1) + g := by rw [hym, hcm0] at hcol_m_step; omega
          refine adjusted_non_corner_sum_eq hg hm hA hL (fun h ↦ hym1 h.2.2.1)
            (by simp [algIIAdjZ, hcm0, hym, hym1, hzm1_lt_gm1]) ?_ ?_ ?_
          · have hy_adj : algIIAdjY g n m (m - 1) = algIIY g n m (m - 1) - 1 := by
              simp [algIIAdjY, hcm0, hym, hym1, hm1_ne]
            have hz_adj : algIIAdjZ g n m (m - 1) = algIIZ g n m (m - 1) + 1 := by
              simp [algIIAdjZ, hcm0, hym, hym1]
            rw [hy_adj, hz_adj, hsum_m2, hc_prev_div]
            exact hcol_prev
          · simp [algIIAdjX, algIIAdjY, algIIAdjZ, hcm0, hym, hym1, hm1_ne, hsum_m2, hc_prev_div,
              hsum_m1, Nat.add_mod_right, Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]
          · simp [algIIAdjX, algIIAdjY, algIIAdjZ, hcm0, hym, hym1, hm1_ne, hsum_m2, hc_prev_div,
              hsum_m1, Nat.add_div_right _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 1))]
            omega
        · push Not at hym1
          by_cases hzm1 : algIIZ g n m (m - 1) ≠ 0
          · -- Subcase II.2.ii.b: `c_m = 0, y_m = 0, y_{m-1} = 0, z_{m-1} ≠ 0`
            have hsum_m2 : algIIX g n m (m - 1) + 1 + (algIIZ g n m (m - 1) - 1) +
                algIIC g n m (m - 2) =
                algIIX g n m (m - 1) + algIIY g n m (m - 1) + algIIZ g n m (m - 1) +
                  algIIC g n m (m - 2) := by omega
            have hsum_m1 : 0 + 1 + (algIIZ g n m (m - 1) - 1) + algIIC g n m (m - 1) =
                digit g n (m - 1) := by rw [hym, hcm0] at hcol_m_step; omega
            refine adjusted_non_corner_sum_eq hg hm hA hL (fun h ↦ hzm1 h.2.2.2)
              (by simp [algIIAdjZ, hcm0, hym, hym1, hzm1]; omega) ?_ ?_ ?_
            · have hy_adj : algIIAdjY g n m (m - 1) = 1 := by
                simp [algIIAdjY, hcm0, hym, hym1, hzm1]
              have hz_adj : algIIAdjZ g n m (m - 1) = algIIZ g n m (m - 1) - 1 := by
                simp [algIIAdjZ, hcm0, hym, hym1, hzm1]
              rw [hy_adj, hz_adj, hsum_m2, hc_prev_div]; exact hcol_prev
            · have hx_adj : algIIAdjX g n m m = 0 := by
                simp [algIIAdjX, hcm0, hym, hym1, hzm1, algIIX_m hm]
              have hy_adjm : algIIAdjY g n m m = 1 := by
                simp [algIIAdjY, hcm0, hym, hym1, hzm1]
              have hy_adjm1 : algIIAdjY g n m (m - 1) = 1 := by
                simp [algIIAdjY, hcm0, hym, hym1, hzm1]
              have hz_adj : algIIAdjZ g n m (m - 1) = algIIZ g n m (m - 1) - 1 := by
                simp [algIIAdjZ, hcm0, hym, hym1, hzm1]
              rw [hx_adj, hy_adjm, hy_adjm1, hz_adj, hsum_m2, hc_prev_div, hsum_m1,
                Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]
            · have hx_adj : algIIAdjX g n m m = 0 := by
                simp [algIIAdjX, hcm0, hym, hym1, hzm1, algIIX_m hm]
              have hy_adjm : algIIAdjY g n m m = 1 := by
                simp [algIIAdjY, hcm0, hym, hym1, hzm1]
              have hy_adjm1 : algIIAdjY g n m (m - 1) = 1 := by
                simp [algIIAdjY, hcm0, hym, hym1, hzm1]
              have hz_adj : algIIAdjZ g n m (m - 1) = algIIZ g n m (m - 1) - 1 := by
                simp [algIIAdjZ, hcm0, hym, hym1, hzm1]
              rw [hx_adj, hy_adjm, hy_adjm1, hz_adj, hsum_m2, hc_prev_div, hsum_m1,
                Nat.div_eq_of_lt (digit_lt hg0 n (m - 1)), hym1]
              omega
          · -- Subcase II.2.ii.c: `c_m = 0, y_m = 0, y_{m-1} = 0, z_{m-1} = 0, c_{m-1} ≠ 0`
            push Not at hzm1
            have hcm1_ne0 : algIIC g n m (m - 1) ≠ 0 :=
              fun hc0 ↦ hnot_exc ⟨hcm0, hym, hym1, hzm1, hc0⟩
            have hxm1_ge : g - 2 ≤ algIIX g n m (m - 1) := by
              have := Nat.le_mul_of_pos_left g (Nat.pos_of_ne_zero hcm1_ne0); omega
            have hm_eq3 : m = 3 := by
              by_contra hm_ne
              have := algIIX_le_one_of_ge_three (g := g) (n := n) hm (by omega) (i := m - 1)
                (by omega)
              omega
            subst hm_eq3
            have hx2_lt := algIIX_lt (i := 2) hg (by decide) hA hL (by decide) (by decide)
            have hx_eq : ∀ i, algIIAdjX g n 3 i =
                if i = 3 then 1 else if i = 2 then algIIX g n 3 2 - 1 else algIIX g n 3 i :=
              fun i ↦ by simp [algIIAdjX, hcm0, hym, hym1, hzm1]
            have hy_eq : ∀ i, algIIAdjY g n 3 i =
                if i = 3 then g - 4 else if i = 2 then g - 1 else algIIY g n 3 i :=
              fun i ↦ by simp [algIIAdjY, hcm0, hym, hym1, hzm1]
            have hz_eq : ∀ i, algIIAdjZ g n 3 i = if i = 2 then 2 else algIIZ g n 3 i :=
              fun i ↦ by simp [algIIAdjZ, hcm0, hym, hym1, hzm1]
            have hinit := typeA_init_valid hg (by omega) hA
            have hx_lt : ∀ i, 1 ≤ i → i ≤ 3 → algIIAdjX g n 3 i < g := by
              intro i h1 h2; rw [hx_eq]; split_ifs <;> try omega
              have hi1 : i = 1 := by omega
              subst hi1; simpa using hinit.1.2
            have hy_lt : ∀ i, 1 ≤ i → i ≤ 3 → algIIAdjY g n 3 i < g := by
              intro i h1 h2; rw [hy_eq]; split_ifs <;> try omega
              have hi1 : i = 1 := by omega
              subst hi1; simpa using hinit.2.1.2
            have hz_lt : ∀ i, 1 ≤ i → i ≤ 2 → algIIAdjZ g n 3 i < g := by
              intro i h1 h2; rw [hz_eq]; split_ifs <;> try omega
              have hi1 : i = 1 := by omega
              subst hi1; simpa using hinit.2.2.1.2
            obtain ⟨hp1_mem, hp2_mem, hp3_mem, _⟩ :=
              pal_triple_lt_pow hg (by decide : 3 ≤ 3)
                (by rw [hx_eq]; simp [hinit.1.1]) (by rw [hy_eq]; simp [hinit.2.1.1])
                (by rw [hz_eq]; simp [hinit.2.2.1.1]) hx_lt hy_lt hz_lt
            refine ⟨hx_lt, by rw [hx_eq]; simp, hp1_mem, hp2_mem, hp3_mem, ?_⟩
            have h1_le_x2 : 1 ≤ algIIX g n 3 2 := by
              have hxm1_ge' : g - 2 ≤ algIIX g n 3 2 := hxm1_ge
              omega
            have hpoly : algIIP1 g n 3 + algIIP2 g n 3 + algIIP3 g n 3 =
                algIITempP1 g n 3 + algIITempP2 g n 3 + algIITempP3 g n 3 + g ^ 3 := by
              rw [algIIP1_def, algIIP2_def, algIIP3_def,
                algIITempP1_def, algIITempP2_def, algIITempP3_def]
              simp only [mkEvenPalindrome_def, mkOddPalindrome_def, Finset.sum_range_succ,
                Finset.sum_range_zero, hx_eq, hy_eq, hz_eq,
                show min 0 5 + 1 = 1 by rfl, show min 1 4 + 1 = 2 by rfl,
                show min 2 3 + 1 = 3 by rfl, show min 3 2 + 1 = 3 by rfl,
                show min 4 1 + 1 = 2 by rfl, show min 5 0 + 1 = 1 by rfl,
                show min 0 4 + 1 = 1 by rfl, show min 1 3 + 1 = 2 by rfl,
                show min 2 2 + 1 = 3 by rfl, show min 3 1 + 1 = 2 by rfl,
                show min 4 0 + 1 = 1 by rfl, show min 0 3 + 1 = 1 by rfl,
                show min 1 2 + 1 = 2 by rfl, show min 2 1 + 1 = 2 by rfl,
                show min 3 0 + 1 = 1 by rfl, Nat.reduceSub, Nat.reduceMul]
              simp only [Nat.reduceEqDiff, ↓reduceIte]
              have hx3_zero : algIIX g n 3 3 = 0 := algIIX_m (by decide)
              have hy3_zero : algIIY g n 3 3 = 0 := hym
              have hy2_zero : algIIY g n 3 2 = 0 := hym1
              have hz2_zero : algIIZ g n 3 2 = 0 := hzm1
              rw [hx3_zero, hy3_zero, hy2_zero, hz2_zero]
              zify [h1_le_x2, show 4 ≤ g by omega, show 1 ≤ g by omega]
              ring
            rw [hpoly, algII_temp_m3_add_cube_eq hg hA hL hcm0 hym hym1 hzm1]
    · -- Case II.3: `c_m = 2`
      have hcm2 : algIIC g n m m = 2 := by omega
      have hym_lt : algIIY g n m m < g := algIIY_lt (i := m) hg hm hA hL (by omega) le_rfl
      have hcol_m2_eq : algIIY g n m m + algIIZ g n m (m - 1) + algIIC g n m (m - 1) =
          digit g n (m - 1) + 2 * g := by simpa [hcm2] using hcol_m_step
      have hdm1_zero : digit g n (m - 1) = 0 := by omega
      have hzm1_eq : algIIZ g n m (m - 1) = g - 1 := by omega
      have hcm1_eq : algIIC g n m (m - 1) = 2 := by omega
      rcases hno_c2_a56 with hdm1_ne | hl_eq
      · exact absurd hdm1_zero hdm1_ne
      · have hym1_pos : 1 ≤ algIIY g n m (m - 1) := by
          by_contra hy0
          have hy0' : algIIY g n m (m - 1) = 0 := by omega
          rw [hy0', hzm1_eq, hcm1_eq] at hcol_prev
          have hxm1_lt := algIIX_lt (i := m - 1) hg hm hA hL (by omega) (by omega)
          have hxm1_eq : algIIX g n m (m - 1) = g - 1 := by omega
          have hcm2_eq : algIIC g n m (m - 2) = 2 := by omega
          have hm_eq3 : m = 3 := by
            by_contra hm_ne
            have := algIIX_le_one_of_ge_three (g := g) (n := n) hm (by omega) (i := m - 1)
              (by omega)
            omega
          subst hm_eq3
          simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl] at hxm1_eq hcm2_eq
          have hspec := classifyType_spec hg (by omega : 3 ≤ (Nat.digits g n).length)
          dsimp only at hspec
          set b := if initZ1 g n + 1 ≤ digit g n 3 then 0 else 1
          have hb_le : b ≤ 1 := by dsimp [b]; split_ifs <;> omega
          have hx2_val : algIIX g n 3 2 =
              modDigit g ((digit g n 4 : ℤ) - (initY1 g n : ℤ) - (b : ℤ)) := by
            rw [algIIX_two, algIIY_one, algIIZ_one]; dsimp [b]; split_ifs <;> simp
          have hd4_lt := digit_lt hg0 n 4; have hd5_lt := digit_lt hg0 n 5
          cases htype : classifyType g n
          · simp only [htype, hl_eq] at hspec
            have hy1_eq : initY1 g n = digit g n 4 - 1 := by simp [initY1_def, htype, hl_eq]
            rw [hy1_eq] at hx2_val
            have hx2_le1 : algIIX g n 3 2 ≤ 1 := by
              have hd4_ge3 : 3 ≤ digit g n 4 := hspec.1
              have hsub1 : (digit g n 4 : ℤ) - ((digit g n 4 - 1 : ℕ) : ℤ) - (b : ℤ) =
                  (1 : ℤ) - (b : ℤ) := by omega
              rw [hx2_val, hsub1, modDigit_of_nonneg_lt (by omega) (by omega)]; omega
            omega
          · simp only [htype, hl_eq] at hspec
            have hy1_eq : initY1 g n = digit g n 4 - 2 := by simp [initY1_def, htype, hl_eq]
            rw [hy1_eq] at hx2_val
            have hx2_le2 : algIIX g n 3 2 ≤ 2 := by
              have hd4_ge3 : 3 ≤ digit g n 4 := hspec.1
              have hsub2 : (digit g n 4 : ℤ) - ((digit g n 4 - 2 : ℕ) : ℤ) - (b : ℤ) =
                  (2 : ℤ) - (b : ℤ) := by omega
              rw [hx2_val, hsub2, modDigit_of_nonneg_lt (by omega) (by omega)]; omega
            omega
          · simp only [htype, hl_eq] at hspec
            have hy1_eq : initY1 g n = g - 1 := by simp [initY1_def, htype]
            rw [hy1_eq] at hx2_val
            have hcongr : algIIX g n 3 2 = digit g n 4 + 1 - b := by
              have hd4_le2 : digit g n 4 ≤ 2 := hspec.1
              rw [hx2_val]
              exact (modDigit_eq_iff hg0).mpr ⟨by omega, -1, by omega⟩
            have hd4_le2 : digit g n 4 ≤ 2 := hspec.1
            omega
          · rw [algIIC_one, show initX1 g n = digit g n 5 - 1 by simp [initX1_def, htype, hl_eq],
              show initY1 g n = g - 2 by simp [initY1_def, htype],
              show initZ1 g n = 1 by simp [initZ1_def, htype]] at hcm2_eq
            have hlt2 := Nat.div_lt_of_lt_mul (show digit g n 5 - 1 + (g - 2) + 1 < g * 2 by omega)
            omega
          · rw [assocP1Len_def, htype, hl_eq] at hL; cases hL
          · rw [assocP1Len_def, htype, hl_eq] at hL; cases hL
          all_goals rw [htype] at hA; simp at hA
        have hsum_m2 : algIIX g n m (m - 1) + (algIIY g n m (m - 1) - 1) + 0 +
            algIIC g n m (m - 2) = digit g n (m - 2) + g := by
          rw [hzm1_eq, hcm1_eq] at hcol_prev; omega
        have hc_div1 : (algIIX g n m (m - 1) + (algIIY g n m (m - 1) - 1) + 0 +
            algIIC g n m (m - 2)) / g = 1 := by
          rw [hsum_m2, Nat.add_div_right _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 2)),
            Nat.zero_add]
        refine adjusted_non_corner_sum_eq hg hm hA hL (by omega)
          (by simp [algIIAdjZ, hcm2, hg0]) ?_ ?_ ?_
        · simp only [algIIAdjY, algIIAdjZ, hcm2, Nat.reduceEqDiff, ↓reduceIte, hm1_ne]
          rw [hc_div1, one_mul, hsum_m2]
        · simp only [algIIAdjX, algIIAdjY, algIIAdjZ, hcm2, Nat.reduceEqDiff, ↓reduceIte, hm1_ne]
          rw [hc_div1, show 1 + (g - 2) + 0 + 1 = g by omega, Nat.mod_self, hdm1_zero]
        · simp only [algIIAdjX, algIIAdjY, algIIAdjZ, hcm2, Nat.reduceEqDiff, ↓reduceIte, hm1_ne]
          rw [hc_div1, show 1 + (g - 2) + 0 + 1 = g by omega, Nat.div_self hg0]; omega

/-! ### Main Correctness Theorems and Six-Digit Non-Normal Interface -/

/-- Correctness of Algorithm II (`5 ≤ g`, `3 ≤ m`, Type A `n` with `assocP1Len g n = 2 * m` and
`δ_{m-1} ≠ 0`; note `δ_m ≠ 0` is not even required): `algIIP1`, `algIIP2`, and `algIIP3` are
base-`g` palindromes of exact digit lengths `2 * m`, `2 * m - 1`, and `2 * m - 2` summing to `n`,
and both central digits of `algIIP1` are at most `1`. -/
theorem algII_correct {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (hdm1 : digit g n (m - 1) ≠ 0) :
    algIIP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIIP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 1) ∧
      algIIP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      n = algIIP1 g n m + algIIP2 g n m + algIIP3 g n m ∧
      digit g (algIIP1 g n m) (m - 1) ≤ 1 ∧
      digit g (algIIP1 g n m) m ≤ 1 := by
  refine algII_correct_core hg hm hA hL (Or.inl hdm1) fun ⟨hc, hy, _, hz, hc1⟩ ↦ ?_
  have hstep := step_m_eq n hg hm
  rw [hy, hz, hc1, hc] at hstep
  exact hdm1 (by omega)

/-- Correctness of Algorithm II phrased directly for `IsNormalNumber g n` (`5 ≤ g`, `3 ≤ m`,
Type A `n` with `assocP1Len g n = 2 * m`). -/
theorem algII_correct_of_isNormalNumber {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (hnorm : IsNormalNumber g n) :
    algIIP1 g n m ∈ Nat.basePalindromesOfLength g (2 * m) ∧
      algIIP2 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 1) ∧
      algIIP3 g n m ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
      n = algIIP1 g n m + algIIP2 g n m + algIIP3 g n m ∧
      digit g (algIIP1 g n m) (m - 1) ≤ 1 ∧
      digit g (algIIP1 g n m) m ≤ 1 := by
  rw [isNormalNumber_iff, isSpecialNumber_iff] at hnorm
  refine algII_correct hg hm hA hL fun hd0 ↦ hnorm ⟨⟨m, by omega⟩, Or.inl ?_⟩
  rwa [hL, show 2 * m / 2 - 1 = m - 1 by omega]

/-- Every normal Type A integer `n` in base `5 ≤ g` with `assocP1Len g n = 2 * m` (`3 ≤ m`) is a
sum of three base-`g` palindromes. -/
theorem isSumOfThreePalindromes_of_algII {g n m : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hA : (classifyType g n).isTypeA = true) (hL : assocP1Len g n = 2 * m)
    (hnorm : IsNormalNumber g n) :
    IsSumOfThreePalindromes g n := by
  obtain ⟨hp1, hp2, hp3, hsum, _, _⟩ := algII_correct_of_isNormalNumber hg hm hA hL hnorm
  have hb1 :=
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega) (by omega)).mp hp1).1
  have hb2 :=
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega) (by omega)).mp hp2).1
  have hb3 :=
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega) (by omega)).mp hp3).1
  rw [isSumOfThreePalindromes_iff]
  exact ⟨algIIP1 g n m, algIIP2 g n m, algIIP3 g n m,
    isBaseGPalindrome_of_isBasePalindrome hb1,
    isBaseGPalindrome_of_isBasePalindrome hb2,
    isBaseGPalindrome_of_isBasePalindrome hb3, hsum⟩

private lemma six_digit_typeA_and_assocP1Len {g n : ℕ} (hg : 5 ≤ g)
    (hl : (Nat.digits g n).length = 6) (hd5 : digit g n 5 ≠ 1) :
    (classifyType g n).isTypeA = true ∧ assocP1Len g n = 6 := by
  have hspec := classifyType_spec hg (by omega : 3 ≤ (Nat.digits g n).length)
  dsimp only at hspec
  rw [assocP1Len_def]
  cases hc : classifyType g n
  · exact ⟨by simp, by simp [hl]⟩
  · exact ⟨by simp, by simp [hl]⟩
  · exact ⟨by simp, by simp [hl]⟩
  · exact ⟨by simp, by simp [hl]⟩
  all_goals simp only [hc, hl, Nat.reduceSub] at hspec; exact absurd hspec.1 hd5

/-- Six-digit non-normal Algorithm II correctness outside the zero-carry central corner: for any
six-digit base-`g` integer `n` (`5 ≤ g`) with leading digit `δ_5 ≠ 1` and
`¬ (c_3 = 0 ∧ y_3 = 0 ∧ y_2 = 0 ∧ z_2 = 0 ∧ c_2 = 0)`, `algIIP1 g n 3`, `algIIP2 g n 3`, and
`algIIP3 g n 3` are base-`g` palindromes of lengths `6`, `5`, and `4` summing to `n`. -/
theorem algII_six_digit_correct_of_not_exc {g n : ℕ} (hg : 5 ≤ g)
    (hl : (Nat.digits g n).length = 6) (hd5 : digit g n 5 ≠ 1)
    (hnot_exc : ¬ (algIIC g n 3 3 = 0 ∧ algIIY g n 3 3 = 0 ∧ algIIY g n 3 2 = 0 ∧
      algIIZ g n 3 2 = 0 ∧ algIIC g n 3 2 = 0)) :
    algIIP1 g n 3 ∈ Nat.basePalindromesOfLength g 6 ∧
      algIIP2 g n 3 ∈ Nat.basePalindromesOfLength g 5 ∧
      algIIP3 g n 3 ∈ Nat.basePalindromesOfLength g 4 ∧
      n = algIIP1 g n 3 + algIIP2 g n 3 + algIIP3 g n 3 := by
  obtain ⟨hA, hL⟩ := six_digit_typeA_and_assocP1Len hg hl hd5
  obtain ⟨hp1, hp2, hp3, hsum, _, _⟩ :=
    algII_correct_core hg (by decide : 3 ≤ 3) hA hL (Or.inr hl) hnot_exc
  exact ⟨hp1, hp2, hp3, hsum⟩

/-- Characterization of the six-digit `δ_5 ≠ 1` zero-carry corner
`c_3 = 0 ∧ y_3 = 0 ∧ y_2 = 0 ∧ z_2 = 0 ∧ c_2 = 0` at `m = 3`: `n` decomposes as
`pal6 g x_1 x_2 0 + pal5 g y_1 0 0 + pal4 g z_1 0 + g ^ 3` with valid outer digits, and whenever
`x_2 = 0` and `y_1 = g - 1`, one necessarily has `z_1 = g - 1` and `x_1 ≠ g - 1`. -/
theorem algII_m3_exceptional_temp_eq {g n : ℕ} (hg : 5 ≤ g)
    (hl : (Nat.digits g n).length = 6) (hd5 : digit g n 5 ≠ 1)
    (hexc : algIIC g n 3 3 = 0 ∧ algIIY g n 3 3 = 0 ∧ algIIY g n 3 2 = 0 ∧
      algIIZ g n 3 2 = 0 ∧ algIIC g n 3 2 = 0) :
    n = pal6 g (initX1 g n) (algIIX g n 3 2) 0 +
          pal5 g (initY1 g n) 0 0 +
          pal4 g (initZ1 g n) 0 + g ^ 3 ∧
      1 ≤ initX1 g n ∧ initX1 g n < g ∧
      1 ≤ initY1 g n ∧ initY1 g n < g ∧
      1 ≤ initZ1 g n ∧ initZ1 g n < g ∧
      algIIX g n 3 2 < g ∧
      (algIIX g n 3 2 = 0 → initY1 g n = g - 1 →
        initZ1 g n = g - 1 ∧ initX1 g n ≠ g - 1) := by
  obtain ⟨hc3, hy3, hy2, hz2, _⟩ := hexc
  obtain ⟨hA, hL⟩ := six_digit_typeA_and_assocP1Len hg hl hd5
  have hinit := typeA_init_valid hg (by omega) hA
  have hx2_lt : algIIX g n 3 2 < g :=
    algIIX_lt (i := 2) hg (by decide) hA hL (by decide) (by decide)
  have htemp := algII_temp_m3_add_cube_eq hg hA hL hc3 hy3 hy2 hz2
  have hpals : algIITempP1 g n 3 + algIITempP2 g n 3 + algIITempP3 g n 3 =
      pal6 g (initX1 g n) (algIIX g n 3 2) 0 +
        pal5 g (initY1 g n) 0 0 + pal4 g (initZ1 g n) 0 := by
    rw [algIITempP1_def, algIITempP2_def, algIITempP3_def, pal6_def, pal5_def, pal4_def]
    simp only [mkEvenPalindrome_def, mkOddPalindrome_def, Finset.sum_range_succ,
      Finset.sum_range_zero, show min 0 5 + 1 = 1 by rfl, show min 1 4 + 1 = 2 by rfl,
      show min 2 3 + 1 = 3 by rfl, show min 3 2 + 1 = 3 by rfl,
      show min 4 1 + 1 = 2 by rfl, show min 5 0 + 1 = 1 by rfl,
      show min 0 4 + 1 = 1 by rfl, show min 1 3 + 1 = 2 by rfl,
      show min 2 2 + 1 = 3 by rfl, show min 3 1 + 1 = 2 by rfl,
      show min 4 0 + 1 = 1 by rfl, show min 0 3 + 1 = 1 by rfl,
      show min 1 2 + 1 = 2 by rfl, show min 2 1 + 1 = 2 by rfl,
      show min 3 0 + 1 = 1 by rfl, Nat.reduceSub, Nat.reduceMul]
    rw [algIIX_one, algIIY_one, algIIZ_one, algIIX_m (by decide : 3 ≤ 3), hy3, hy2, hz2]
    ring
  have hn_eq : n = pal6 g (initX1 g n) (algIIX g n 3 2) 0 +
      pal5 g (initY1 g n) 0 0 + pal4 g (initZ1 g n) 0 + g ^ 3 := by rw [← hpals, htemp]
  refine ⟨hn_eq, hinit.1.1, hinit.1.2, hinit.2.1.1, hinit.2.1.2, hinit.2.2.1.1, hinit.2.2.1.2,
    hx2_lt, fun hx2_0 hy1_gm1 ↦ ?_⟩
  obtain ⟨_, hn_lt6⟩ := (Nat.length_digits_eq_iff (by omega) (by decide : 1 ≤ 6)).mp hl
  have hz1_gm1 : initZ1 g n = g - 1 := by
    have hz_lt := hinit.2.2.1.2
    by_contra hz_ne
    have hz_le : initZ1 g n + 1 ≤ g - 1 := by omega
    have hlow_lt : (initX1 g n + (g - 1) + initZ1 g n) + (initZ1 g n + 1) * g ^ 3 < g ^ 4 := by
      have hsmall : initX1 g n + (g - 1) + initZ1 g n < g ^ 3 := by
        have h3g : initX1 g n + (g - 1) + initZ1 g n < 3 * g := by have := hinit.1.2; omega
        have hg2 : 3 ≤ g ^ 2 := by nlinarith
        nlinarith
      have hmul : (initZ1 g n + 1) * g ^ 3 ≤ (g - 1) * g ^ 3 := Nat.mul_le_mul_right _ hz_le
      have hpow4 : g ^ 3 + (g - 1) * g ^ 3 = g ^ 4 := by zify [show 1 ≤ g by omega]; ring
      omega
    have hn_form : n = ((initX1 g n + (g - 1) + initZ1 g n) + (initZ1 g n + 1) * g ^ 3) +
        ((g - 1) + initX1 g n * g) * g ^ 4 := by
      conv_lhs => rw [hn_eq]
      rw [hx2_0, hy1_gm1, pal6_def, pal5_def, pal4_def]; ring
    have hd4_eq : digit g n 4 = g - 1 := by
      rw [digit_def, hn_form, Nat.add_mul_div_right _ _ (pow_pos (by omega) 4),
        Nat.div_eq_of_lt hlow_lt, Nat.zero_add, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have hspec := classifyType_spec hg (by omega : 3 ≤ (Nat.digits g n).length)
    dsimp only at hspec
    cases htype : classifyType g n
    · have : initY1 g n = digit g n 4 - 1 := by simp [initY1_def, htype, hl]
      omega
    · have : initY1 g n = digit g n 4 - 2 := by simp [initY1_def, htype, hl]
      omega
    · simp only [htype, hl, Nat.reduceSub] at hspec; omega
    · simp only [htype, hl, Nat.reduceSub] at hspec; omega
    all_goals simp only [htype, hl, Nat.reduceSub] at hspec; exact hd5 hspec.1
  refine ⟨hz1_gm1, fun hx1_gm1 ↦ ?_⟩
  have hn_ge : g ^ 6 ≤ n := by
    conv_rhs => rw [hn_eq]
    rw [hx2_0, hx1_gm1, hy1_gm1, hz1_gm1, pal6_def, pal5_def, pal4_def]
    zify [show 1 ≤ g by omega]
    have hident : ((g : ℤ) - 1) * g ^ 5 + ((g : ℤ) - 1) +
        (((g : ℤ) - 1) * g ^ 4 + ((g : ℤ) - 1)) +
        (((g : ℤ) - 1) * g ^ 3 + ((g : ℤ) - 1)) + g ^ 3 =
        g ^ 6 + 3 * ((g : ℤ) - 1) := by ring
    linarith
  omega

/-! ### Worked Decimal Example 2 (First `22` Digits of $e$) -/

/-- Target `22`-digit decimal integer `n = 2718281828459045235360` for Worked Example 2. -/
def algIIExampleN : ℕ := 2718281828459045235360

/-- First decimal palindrome `p₁ = 2011101001111001011102` for Worked Example 2. -/
def algIIExampleP1 : ℕ := 2011101001111001011102

/-- Second decimal palindrome `p₂ = 680031748181847130086` for Worked Example 2. -/
def algIIExampleP2 : ℕ := 680031748181847130086

/-- Third decimal palindrome `p₃ = 27149079166197094172` for Worked Example 2. -/
def algIIExampleP3 : ℕ := 27149079166197094172

private lemma digits_algIIExampleN :
    Nat.digits 10 algIIExampleN =
      [0, 6, 3, 5, 3, 2, 5, 4, 0, 9, 5, 4, 8, 2, 8, 1, 8, 2, 8, 1, 7, 2] := by
  have h : algIIExampleN = Nat.ofDigits 10
      [0, 6, 3, 5, 3, 2, 5, 4, 0, 9, 5, 4, 8, 2, 8, 1, 8, 2, 8, 1, 7, 2] := by
    norm_num [algIIExampleN, Nat.ofDigits]
  rw [h]
  exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)

private lemma digit_algIIExampleN (k : ℕ) :
    digit 10 algIIExampleN k =
      ([0, 6, 3, 5, 3, 2, 5, 4, 0, 9, 5, 4, 8, 2, 8, 1, 8, 2, 8, 1, 7, 2] : List ℕ).getD k 0 := by
  rw [digit_def, ← Nat.getD_digits algIIExampleN k (by decide), digits_algIIExampleN]

private lemma classifyType_algIIExampleN :
    (Nat.digits 10 algIIExampleN).length = 22 ∧ classifyType 10 algIIExampleN = .A1 := by
  have hlen : (Nat.digits 10 algIIExampleN).length = 22 := by rw [digits_algIIExampleN]; rfl
  refine ⟨hlen, ?_⟩
  have hspec := classifyType_spec (g := 10) (n := algIIExampleN) (by decide) (by rw [hlen]; decide)
  dsimp only at hspec
  have hd21 : digit 10 algIIExampleN 21 = 2 := by rw [digit_algIIExampleN]; rfl
  have hd20 : digit 10 algIIExampleN 20 = 7 := by rw [digit_algIIExampleN]; rfl
  have hd0 : digit 10 algIIExampleN 0 = 0 := by rw [digit_algIIExampleN]; rfl
  have hd19 : digit 10 algIIExampleN 19 = 1 := by rw [digit_algIIExampleN]; rfl
  have hmod1 : modDigit 10 (((0 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) - ((7 : ℕ) : ℤ) + 1) = 2 := by
    rw [modDigit_def]; norm_num
  cases hc : classifyType 10 algIIExampleN
  · rfl
  all_goals
    simp only [hc, hlen, Nat.reduceSub, hd21, hd20, hd19, hd0] at hspec
    try rw [hmod1] at hspec
    omega

private lemma example2_step_lt (i zp cp x y z c : ℕ) (hi3 : 3 ≤ i) (him : i < 11)
    (hzp : algIIZ 10 algIIExampleN 11 (i - 1) = zp)
    (hcp : algIIC 10 algIIExampleN 11 (i - 1) = cp)
    (hx : (if zp + 1 ≤ digit 10 algIIExampleN (22 - i - 1) then 1 else 0) = x)
    (hy : modDigit 10 ((digit 10 algIIExampleN (22 - i - 1) : ℤ) - (zp : ℤ) - 1) = y)
    (hz : modDigit 10 ((digit 10 algIIExampleN (i - 1) : ℤ) - (x : ℤ) - (y : ℤ) - (cp : ℤ)) = z)
    (hc : (x + y + z + cp - digit 10 algIIExampleN (i - 1)) / 10 = c) :
    algIIX 10 algIIExampleN 11 i = x ∧ algIIY 10 algIIExampleN 11 i = y ∧
      algIIZ 10 algIIExampleN 11 i = z ∧ algIIC 10 algIIExampleN 11 i = c := by
  have ex : algIIX 10 algIIExampleN 11 i = x := by
    rw [algIIX_of_ge_three_lt hi3 him, hzp]; exact hx
  have ey : algIIY 10 algIIExampleN 11 i = y := by
    rw [algIIY_of_ge_three_lt hi3 him, hzp]; exact hy
  have ez : algIIZ 10 algIIExampleN 11 i = z := by
    rw [algIIZ_of_ge_three_lt hi3 him, ex, ey, hcp]; exact hz
  have ec : algIIC 10 algIIExampleN 11 i = c := by
    rw [algIIC_of_ge_three_lt hi3 him, ex, ey, ez, hcp]; exact hc
  exact ⟨ex, ey, ez, ec⟩

/-- Running `algIIP1`, `algIIP2`, and `algIIP3` on `algIIExampleN` in base `10` with `m = 11`
produces the exact three decimal palindromes of Worked Example 2. -/
theorem algII_example2_matches_algorithm :
    algIIP1 10 algIIExampleN 11 = algIIExampleP1 ∧
      algIIP2 10 algIIExampleN 11 = algIIExampleP2 ∧
      algIIP3 10 algIIExampleN 11 = algIIExampleP3 := by
  obtain ⟨hlen, htype⟩ := classifyType_algIIExampleN
  have hx1 : algIIX 10 algIIExampleN 11 1 = 2 := by
    rw [algIIX_one, initX1_def, hlen, htype]; simp [digit_algIIExampleN]
  have hy1 : algIIY 10 algIIExampleN 11 1 = 6 := by
    rw [algIIY_one, initY1_def, hlen, htype]; simp [digit_algIIExampleN]
  have hz1 : algIIZ 10 algIIExampleN 11 1 = 2 := by
    have hd0 : digit 10 algIIExampleN 0 = 0 := by rw [digit_algIIExampleN]; rfl
    have hd20 : digit 10 algIIExampleN 20 = 7 := by rw [digit_algIIExampleN]; rfl
    have hd21 : digit 10 algIIExampleN 21 = 2 := by rw [digit_algIIExampleN]; rfl
    rw [algIIZ_one, initZ1_def, hlen, htype]
    dsimp only
    rw [hd0, hd20, hd21, modDigit_def]; norm_num
  have hc1 : algIIC 10 algIIExampleN 11 1 = 1 := by
    rw [algIIC_one, ← algIIX_one 10 algIIExampleN 11, ← algIIY_one 10 algIIExampleN 11,
      ← algIIZ_one 10 algIIExampleN 11, hx1, hy1, hz1]
  have hx2 : algIIX 10 algIIExampleN 11 2 = 0 := by
    rw [algIIX_two, hy1, hz1]; simp [digit_algIIExampleN, modDigit_def]
  have hy2 : algIIY 10 algIIExampleN 11 2 = 8 := by
    rw [algIIY_two, hz1]; simp [digit_algIIExampleN, modDigit_def]
  have hz2 : algIIZ 10 algIIExampleN 11 2 = 7 := by
    rw [algIIZ_two, hx2, hy2, hc1]; simp [digit_algIIExampleN, modDigit_def]
  have hc2 : algIIC 10 algIIExampleN 11 2 = 1 := by
    rw [algIIC_two, hx2, hy2, hz2, hc1]; simp [digit_algIIExampleN]
  obtain ⟨hx3, hy3, hz3, hc3⟩ := example2_step_lt 3 7 1 1 0 1 0 (by decide) (by decide) hz2 hc2
    (by simp [digit_algIIExampleN]) (by simp [digit_algIIExampleN, modDigit_def])
    (by simp [digit_algIIExampleN, modDigit_def]) (by simp [digit_algIIExampleN])
  obtain ⟨hx4, hy4, hz4, hc4⟩ := example2_step_lt 4 1 0 1 0 4 0 (by decide) (by decide) hz3 hc3
    (by simp [digit_algIIExampleN]) (by simp [digit_algIIExampleN, modDigit_def])
    (by simp [digit_algIIExampleN, modDigit_def]) (by simp [digit_algIIExampleN])
  obtain ⟨hx5, hy5, hz5, hc5⟩ := example2_step_lt 5 4 0 1 3 9 1 (by decide) (by decide) hz4 hc4
    (by simp [digit_algIIExampleN]) (by simp [digit_algIIExampleN, modDigit_def])
    (by simp [digit_algIIExampleN, modDigit_def]) (by simp [digit_algIIExampleN])
  obtain ⟨hx6, hy6, hz6, hc6⟩ := example2_step_lt 6 9 1 0 1 0 0 (by decide) (by decide) hz5 hc5
    (by simp [digit_algIIExampleN]) (by simp [digit_algIIExampleN, modDigit_def])
    (by simp [digit_algIIExampleN, modDigit_def]) (by simp [digit_algIIExampleN])
  obtain ⟨hx7, hy7, hz7, hc7⟩ := example2_step_lt 7 0 0 1 7 7 1 (by decide) (by decide) hz6 hc6
    (by simp [digit_algIIExampleN]) (by simp [digit_algIIExampleN, modDigit_def])
    (by simp [digit_algIIExampleN, modDigit_def]) (by simp [digit_algIIExampleN])
  obtain ⟨hx8, hy8, hz8, hc8⟩ := example2_step_lt 8 7 1 0 4 9 1 (by decide) (by decide) hz7 hc7
    (by simp [digit_algIIExampleN]) (by simp [digit_algIIExampleN, modDigit_def])
    (by simp [digit_algIIExampleN, modDigit_def]) (by simp [digit_algIIExampleN])
  obtain ⟨hx9, hy9, hz9, hc9⟩ := example2_step_lt 9 9 1 0 8 1 1 (by decide) (by decide) hz8 hc8
    (by simp [digit_algIIExampleN]) (by simp [digit_algIIExampleN, modDigit_def])
    (by simp [digit_algIIExampleN, modDigit_def]) (by simp [digit_algIIExampleN])
  obtain ⟨hx10, hy10, hz10, hc10⟩ := example2_step_lt 10 1 1 1 2 5 0 (by decide) (by decide) hz9 hc9
    (by simp [digit_algIIExampleN]) (by simp [digit_algIIExampleN, modDigit_def])
    (by simp [digit_algIIExampleN, modDigit_def]) (by simp [digit_algIIExampleN])
  have hx11 : algIIX 10 algIIExampleN 11 11 = 0 := algIIX_m (by decide)
  have hy11 : algIIY 10 algIIExampleN 11 11 = 0 := by
    rw [algIIY_m (by decide), hz10, hc10]; simp [digit_algIIExampleN, modDigit_def]
  have hc11 : algIIC 10 algIIExampleN 11 11 = 0 := by
    rw [algIIC_m (by decide), hx11, hy11, hz10, hc10]; simp [digit_algIIExampleN]
  have hx_lt : ∀ i, 1 ≤ i → i ≤ 11 → algIIAdjX 10 algIIExampleN 11 i < 10 := by
    intro i h1 h2
    interval_cases i <;>
      simp [algIIAdjX, hc11, hy11, hy10, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10]
  have hy_lt : ∀ i, 1 ≤ i → i ≤ 11 → algIIAdjY 10 algIIExampleN 11 i < 10 := by
    intro i h1 h2
    interval_cases i <;>
      simp [algIIAdjY, hc11, hy11, hy10, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9]
  have hz_lt : ∀ i, 1 ≤ i → i ≤ 10 → algIIAdjZ 10 algIIExampleN 11 i < 10 := by
    intro i h1 h2
    interval_cases i <;>
      simp [algIIAdjZ, hc11, hy11, hy10, hz10, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9]
  have hp1_d : ∀ i, digit 10 (algIIP1 10 algIIExampleN 11) i =
      if i < 22 then algIIAdjX 10 algIIExampleN 11 (min i (21 - i) + 1) else 0 := by
    rw [algIIP1_def]
    exact digit_mkEvenPalindrome (g := 10) (m := 11) (by decide)
      (fun k hk ↦ hx_lt (k + 1) (by omega) (by omega))
  have hp2_d : ∀ i, digit 10 (algIIP2 10 algIIExampleN 11) i =
      if i < 21 then algIIAdjY 10 algIIExampleN 11 (min i (20 - i) + 1) else 0 := by
    rw [algIIP2_def]
    exact digit_mkOddPalindrome (g := 10) (m := 10) (by decide)
      (fun k hk ↦ hy_lt (k + 1) (by omega) (by omega))
  have hp3_d : ∀ i, digit 10 (algIIP3 10 algIIExampleN 11) i =
      if i < 20 then algIIAdjZ 10 algIIExampleN 11 (min i (19 - i) + 1) else 0 := by
    rw [algIIP3_def]
    exact digit_mkEvenPalindrome (g := 10) (m := 10) (by decide)
      (fun k hk ↦ hz_lt (k + 1) (by omega) (by omega))
  have hp1_val : algIIExampleP1 =
      Nat.ofDigits 10 [2, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 2] := by
    norm_num [algIIExampleP1, Nat.ofDigits]
  have hp2_val : algIIExampleP2 =
      Nat.ofDigits 10 [6, 8, 0, 0, 3, 1, 7, 4, 8, 1, 8, 1, 8, 4, 7, 1, 3, 0, 0, 8, 6] := by
    norm_num [algIIExampleP2, Nat.ofDigits]
  have hp3_val : algIIExampleP3 =
      Nat.ofDigits 10 [2, 7, 1, 4, 9, 0, 7, 9, 1, 6, 6, 1, 9, 7, 0, 9, 4, 1, 7, 2] := by
    norm_num [algIIExampleP3, Nat.ofDigits]
  have hd_p1 : Nat.digits 10 algIIExampleP1 =
      [2, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 2] := by
    rw [hp1_val]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hd_p2 : Nat.digits 10 algIIExampleP2 =
      [6, 8, 0, 0, 3, 1, 7, 4, 8, 1, 8, 1, 8, 4, 7, 1, 3, 0, 0, 8, 6] := by
    rw [hp2_val]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hd_p3 : Nat.digits 10 algIIExampleP3 =
      [2, 7, 1, 4, 9, 0, 7, 9, 1, 6, 6, 1, 9, 7, 0, 9, 4, 1, 7, 2] := by
    rw [hp3_val]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · refine eq_of_forall_digit_eq (show 2 ≤ 10 by decide) fun i ↦ ?_
    rw [hp1_d i, digit_def, ← Nat.getD_digits algIIExampleP1 i (by decide), hd_p1]
    rcases lt_or_ge i 22 with hi | hi
    · interval_cases i <;>
        simp [algIIAdjX, hc11, hy11, hy10, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10]
    · simp only [not_lt.mpr hi, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
  · refine eq_of_forall_digit_eq (show 2 ≤ 10 by decide) fun i ↦ ?_
    rw [hp2_d i, digit_def, ← Nat.getD_digits algIIExampleP2 i (by decide), hd_p2]
    rcases lt_or_ge i 21 with hi | hi
    · interval_cases i <;>
        simp [algIIAdjY, hc11, hy11, hy10, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9]
    · simp only [not_lt.mpr hi, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
  · refine eq_of_forall_digit_eq (show 2 ≤ 10 by decide) fun i ↦ ?_
    rw [hp3_d i, digit_def, ← Nat.getD_digits algIIExampleP3 i (by decide), hd_p3]
    rcases lt_or_ge i 20 with hi | hi
    · interval_cases i <;>
        simp [algIIAdjZ, hc11, hy11, hy10, hz10, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9]
    · simp only [not_lt.mpr hi, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-- Verification of Worked Example 2: `algIIExampleN` (`22` decimal digits, Type A.1, normal)
equals `algIIExampleP1 + algIIExampleP2 + algIIExampleP3`, where the three summands are base-`10`
palindromes of exact lengths `22`, `21`, and `20`. -/
theorem algII_example2_correct :
    (Nat.digits 10 algIIExampleN).length = 22 ∧
      classifyType 10 algIIExampleN = .A1 ∧
      IsNormalNumber 10 algIIExampleN ∧
      algIIExampleP1 ∈ Nat.basePalindromesOfLength 10 22 ∧
      algIIExampleP2 ∈ Nat.basePalindromesOfLength 10 21 ∧
      algIIExampleP3 ∈ Nat.basePalindromesOfLength 10 20 ∧
      algIIExampleN = algIIExampleP1 + algIIExampleP2 + algIIExampleP3 := by
  obtain ⟨hlen, htype⟩ := classifyType_algIIExampleN
  have hL : assocP1Len 10 algIIExampleN = 22 := by rw [assocP1Len_def, htype, hlen]
  have hd10 : digit 10 algIIExampleN 10 ≠ 0 := by rw [digit_algIIExampleN]; decide
  have hd11 : digit 10 algIIExampleN 11 ≠ 0 := by rw [digit_algIIExampleN]; decide
  have hnorm : IsNormalNumber 10 algIIExampleN := by
    rw [isNormalNumber_iff, isSpecialNumber_iff, hL]
    rintro ⟨_, h0 | h0⟩
    · exact hd10 h0
    · exact hd11 h0
  obtain ⟨hp1, hp2, hp3, hsum, _, _⟩ :=
    algII_correct (m := 11) (by decide) (by decide) (by simp [htype]) hL hd10
  obtain ⟨e1, e2, e3⟩ := algII_example2_matches_algorithm
  rw [e1] at hp1 hsum; rw [e2] at hp2 hsum; rw [e3] at hp3 hsum
  exact ⟨hlen, htype, hnorm, hp1, hp2, hp3, hsum⟩

end Papers.arxiv_1602_06208
