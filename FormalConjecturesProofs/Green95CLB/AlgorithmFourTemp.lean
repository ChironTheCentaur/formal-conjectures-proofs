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

public import FormalConjecturesProofs.Green95CLB.AlgorithmFourSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm IV: Temporary Configuration and Adjusted-Sum Propagation

This module formalizes the temporary palindromes of Algorithm IV (`m ≥ 4`) of lengths `2 * m`,
`2 * m - 2`, and `2 * m - 3`, the temporary digit-matching and inductive upper-half propagation
theorems (Proposition 3.3 and its corollary), and general adjusted-sum propagation theorems for
central adjustments, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1602_06208.algIVTempP1Init`, `Papers.arxiv_1602_06208.algIVTempP2Init`,
  `Papers.arxiv_1602_06208.algIVTempP3Init`, `Papers.arxiv_1602_06208.algIVTempDeltaInit`,
  `Papers.arxiv_1602_06208.algIVTempP1`, `Papers.arxiv_1602_06208.algIVTempP2`,
  `Papers.arxiv_1602_06208.algIVTempP3`, `Papers.arxiv_1602_06208.algIVTempDelta`:
  temporary palindromes of lengths `2 * m`, `2 * m - 2`, `2 * m - 3` and column digits `Δ_i`.
* `Papers.arxiv_1602_06208.algIV_tempInit_carry_eq`,
  `Papers.arxiv_1602_06208.algIV_tempInit_digit_eq_of_le`,
  `Papers.arxiv_1602_06208.algIV_tempInit_delta_m_sub_one_mod`,
  `Papers.arxiv_1602_06208.algIV_tempInit_digit_succ_eq_nat`,
  `Papers.arxiv_1602_06208.algIV_tempInit_sum_eq_of_digit_eq`: parameterized temporary-sum
  digit matching and inductive upper-half propagation.
* `Papers.arxiv_1602_06208.algIV_temp_carry_eq`,
  `Papers.arxiv_1602_06208.algIV_temp_digit_eq_of_le`,
  `Papers.arxiv_1602_06208.algIV_temp_delta_m_sub_one_mod`,
  `Papers.arxiv_1602_06208.algIV_temp_digit_succ_eq`,
  `Papers.arxiv_1602_06208.algIV_temp_digit_succ_eq_nat`,
  `Papers.arxiv_1602_06208.algIV_temp_sum_eq_of_digit_eq`: canonical Type B temporary-sum
  theorems (Proposition 3.3 and corollary).
* `Papers.arxiv_1602_06208.AlgIVAdjustedTarget`,
  `Papers.arxiv_1602_06208.algIV_adjusted_sum_eq_of_carries`,
  `Papers.arxiv_1602_06208.algIV_adjusted_sum_eq`,
  `Papers.arxiv_1602_06208.algIV_typeB_adjusted_sum_eq_of_carries`,
  `Papers.arxiv_1602_06208.algIV_typeB_adjusted_sum_eq`: reusable central adjustment
  propagation theorems for Adjustments IV.1–IV.6 and Algorithm V Case ii.

## Source correspondence

* Section 3.3, temporary configuration: `algIVTempP1Init`–`algIVTempDelta`.
* Section 3.3, Proposition 3.3 and corollary: `algIV_temp_digit_eq_of_le`,
  `algIV_temp_delta_m_sub_one_mod`, `algIV_temp_digit_succ_eq`,
  `algIV_temp_digit_succ_eq_nat`, `algIV_temp_sum_eq_of_digit_eq`.
* Section 3.3, central adjustment propagation and Section 3.4 Case ii interface:
  `algIV_adjusted_sum_eq_of_carries`, `algIV_adjusted_sum_eq`,
  `algIV_typeB_adjusted_sum_eq_of_carries`, `algIV_typeB_adjusted_sum_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1602_06208

/-! ### Temporary Palindromes and `Δ_i` Digits -/

/-- Parameterized temporary even-length (`2 * m`) palindrome `p₁` of Algorithm IV with outer digit
`1` and interior half-word digits `x₁, …, x_{m-1}`. -/
def algIVTempP1Init (g n m x₁ y₁ z₁ : ℕ) : ℕ :=
  mkEvenPalindrome g m (fun k ↦ if k = 0 then 1 else algIVXInit g n m x₁ y₁ z₁ k)

/-- Parameterized temporary even-length (`2 * m - 2`) palindrome `p₂` of Algorithm IV with
half-word digits `y₁, …, y_{m-1}`. -/
def algIVTempP2Init (g n m x₁ y₁ z₁ : ℕ) : ℕ :=
  mkEvenPalindrome g (m - 1) (fun k ↦ algIVYInit g n m x₁ y₁ z₁ (k + 1))

/-- Parameterized temporary odd-length (`2 * m - 3`) palindrome `p₃` of Algorithm IV with
half-word digits `z₁, …, z_{m-1}`. -/
def algIVTempP3Init (g n m x₁ y₁ z₁ : ℕ) : ℕ :=
  mkOddPalindrome g (m - 2) (fun k ↦ algIVZInit g n m x₁ y₁ z₁ (k + 1))

/-- Positional base-`g` digit `Δ_i` of the parameterized temporary three-palindrome sum in
Algorithm IV. -/
def algIVTempDeltaInit (g n m x₁ y₁ z₁ i : ℕ) : ℕ :=
  digit g (algIVTempP1Init g n m x₁ y₁ z₁ + algIVTempP2Init g n m x₁ y₁ z₁ +
    algIVTempP3Init g n m x₁ y₁ z₁) i

/-- Canonical temporary even-length (`2 * m`) palindrome `p₁` of Algorithm IV. -/
def algIVTempP1 (g n m : ℕ) : ℕ :=
  algIVTempP1Init g n m (initX1 g n) (initY1 g n) (initZ1 g n)

/-- Canonical temporary even-length (`2 * m - 2`) palindrome `p₂` of Algorithm IV. -/
def algIVTempP2 (g n m : ℕ) : ℕ :=
  algIVTempP2Init g n m (initX1 g n) (initY1 g n) (initZ1 g n)

/-- Canonical temporary odd-length (`2 * m - 3`) palindrome `p₃` of Algorithm IV. -/
def algIVTempP3 (g n m : ℕ) : ℕ :=
  algIVTempP3Init g n m (initX1 g n) (initY1 g n) (initZ1 g n)

/-- Positional base-`g` digit `Δ_i` of `algIVTempP1 g n m + algIVTempP2 g n m + algIVTempP3 g n m`.
-/
def algIVTempDelta (g n m i : ℕ) : ℕ :=
  algIVTempDeltaInit g n m (initX1 g n) (initY1 g n) (initZ1 g n) i

/-- Definitional expansion of `algIVTempP1Init`. -/
theorem algIVTempP1Init_def (g n m x₁ y₁ z₁ : ℕ) :
    algIVTempP1Init g n m x₁ y₁ z₁ =
      mkEvenPalindrome g m (fun k ↦ if k = 0 then 1 else algIVXInit g n m x₁ y₁ z₁ k) := by rfl

/-- Definitional expansion of `algIVTempP2Init`. -/
theorem algIVTempP2Init_def (g n m x₁ y₁ z₁ : ℕ) :
    algIVTempP2Init g n m x₁ y₁ z₁ =
      mkEvenPalindrome g (m - 1) (fun k ↦ algIVYInit g n m x₁ y₁ z₁ (k + 1)) := by rfl

/-- Definitional expansion of `algIVTempP3Init`. -/
theorem algIVTempP3Init_def (g n m x₁ y₁ z₁ : ℕ) :
    algIVTempP3Init g n m x₁ y₁ z₁ =
      mkOddPalindrome g (m - 2) (fun k ↦ algIVZInit g n m x₁ y₁ z₁ (k + 1)) := by rfl

/-- Definitional expansion of `algIVTempDeltaInit`. -/
theorem algIVTempDeltaInit_def (g n m x₁ y₁ z₁ i : ℕ) :
    algIVTempDeltaInit g n m x₁ y₁ z₁ i =
      digit g (algIVTempP1Init g n m x₁ y₁ z₁ + algIVTempP2Init g n m x₁ y₁ z₁ +
        algIVTempP3Init g n m x₁ y₁ z₁) i := by rfl

/-- Definitional expansion of `algIVTempP1`. -/
theorem algIVTempP1_def (g n m : ℕ) :
    algIVTempP1 g n m =
      mkEvenPalindrome g m (fun k ↦ if k = 0 then 1 else algIVX g n m k) := by rfl

/-- Definitional expansion of `algIVTempP2`. -/
theorem algIVTempP2_def (g n m : ℕ) :
    algIVTempP2 g n m = mkEvenPalindrome g (m - 1) (fun k ↦ algIVY g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIVTempP3`. -/
theorem algIVTempP3_def (g n m : ℕ) :
    algIVTempP3 g n m = mkOddPalindrome g (m - 2) (fun k ↦ algIVZ g n m (k + 1)) := by rfl

/-- Definitional expansion of `algIVTempDelta`. -/
theorem algIVTempDelta_def (g n m i : ℕ) :
    algIVTempDelta g n m i =
      digit g (algIVTempP1 g n m + algIVTempP2 g n m + algIVTempP3 g n m) i := by rfl

/-! ### Prefix-Carry Synchronization and Upper-Half Propagation Engine -/

private lemma prefix_digits_and_carry {g n m x₁ y₁ z₁ k : ℕ} (hg : 2 ≤ g) (hm : 4 ≤ m)
    (hx1_lt : x₁ < g) (hy1_lt : y₁ < g) (hz1_lt : z₁ < g)
    (hcol0 : (1 + y₁ + z₁) % g = digit g n 0) (hk : k ≤ m - 1)
    {x' y' z' : ℕ → ℕ}
    (hx'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → x' i < g)
    (hy'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → y' i < g)
    (hz'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g)
    (hx'_eq : ∀ i, 1 ≤ i → i ≤ k - 1 → x' i = algIVXInit g n m x₁ y₁ z₁ i)
    (hy'_eq : ∀ i, 1 ≤ i → i ≤ k → y' i = algIVYInit g n m x₁ y₁ z₁ i)
    (hz'_eq : ∀ i, 1 ≤ i → i ≤ k → z' i = algIVZInit g n m x₁ y₁ z₁ i) :
    let p₁ := mkEvenPalindrome g m (fun r ↦ if r = 0 then 1 else x' r)
    let p₂ := mkEvenPalindrome g (m - 1) (fun r ↦ y' (r + 1))
    let p₃ := mkOddPalindrome g (m - 2) (fun r ↦ z' (r + 1))
    (∀ j < k, digit g (p₁ + p₂ + p₃) j = digit g n j) ∧
      sumCarry3 g p₁ p₂ p₃ k = algIVCInit g n m x₁ y₁ z₁ k := by
  dsimp only
  set p₁ := mkEvenPalindrome g m (fun r ↦ if r = 0 then 1 else x' r)
  set p₂ := mkEvenPalindrome g (m - 1) (fun r ↦ y' (r + 1))
  set p₃ := mkOddPalindrome g (m - 2) (fun r ↦ z' (r + 1))
  have hg0 : 0 < g := by omega
  obtain ⟨_, hcol0_eq, hcols⟩ := algIVCInit_spec (g := g) (n := n) (m := m) hg hx1_lt hy1_lt
    hz1_lt hcol0
  have hfp1 : ∀ r < m, (if r = 0 then 1 else x' r) < g := by
    intro r hr; split_ifs with h0
    · omega
    · exact hx'_lt r (by omega) (by omega)
  induction k with
  | zero =>
    exact ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      (sumCarry3_zero hg0).trans (algIVCInit_zero g n m x₁ y₁ z₁).symm⟩
  | succ j ih =>
    obtain ⟨hdig, hcar⟩ := ih (by omega)
      (fun i h1 h2 ↦ hx'_eq i h1 (by omega))
      (fun i h1 h2 ↦ hy'_eq i h1 (by omega))
      (fun i h1 h2 ↦ hz'_eq i h1 (by omega))
    have hd2 : digit g p₂ j = algIVYInit g n m x₁ y₁ z₁ (j + 1) := by
      rw [digit_mkEvenPalindrome hg0 (fun r hr ↦ hy'_lt (r + 1) (by omega) (by omega)),
        ite_eq_left_iff.mpr (by omega), show min j (2 * (m - 1) - 1 - j) = j by omega,
        hy'_eq (j + 1) (by omega) le_rfl]
    have hd3 : digit g p₃ j = algIVZInit g n m x₁ y₁ z₁ (j + 1) := by
      rw [digit_mkOddPalindrome hg0 (fun r hr ↦ hz'_lt (r + 1) (by omega) (by omega)),
        ite_eq_left_iff.mpr (by omega), show min j (2 * (m - 2) - j) = j by omega,
        hz'_eq (j + 1) (by omega) le_rfl]
    have hd_lt : digit g n j < g := digit_lt hg0 n j
    rcases eq_or_ne j 0 with rfl | hj0
    · have hd1 : digit g p₁ 0 = 1 := by
        rw [digit_mkEvenPalindrome hg0 hfp1, ite_eq_left_iff.mpr (by omega),
          show min 0 (2 * m - 1 - 0) = 0 by omega]
        simp
      have hcar0 : sumCarry3 g p₁ p₂ p₃ 0 = 0 := sumCarry3_zero hg0
      have hcalg0 : algIVCInit g n m x₁ y₁ z₁ 0 = 0 := algIVCInit_zero g n m x₁ y₁ z₁
      have htot : digit g p₁ 0 + digit g p₂ 0 + digit g p₃ 0 + sumCarry3 g p₁ p₂ p₃ 0 =
          digit g n 0 + algIVCInit g n m x₁ y₁ z₁ 1 * g := by
        rw [hd1, hd2, hd3, hcar0, algIVYInit_one, algIVZInit_one, Nat.add_zero, hcol0_eq]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        rw [digit_add3_eq hg0, htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt]
      · rw [sumCarry3_succ hg0, htot, Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt hd_lt,
          Nat.zero_add]
    · have hd1 : digit g p₁ j = algIVXInit g n m x₁ y₁ z₁ j := by
        rw [digit_mkEvenPalindrome hg0 hfp1, ite_eq_left_iff.mpr (by omega),
          show min j (2 * m - 1 - j) = j by omega, ite_eq_right_iff.mpr (by omega),
          hx'_eq j (by omega) (by omega)]
      have hcol := hcols (j + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at hcol
      have htot : digit g p₁ j + digit g p₂ j + digit g p₃ j + sumCarry3 g p₁ p₂ p₃ j =
          digit g n j + algIVCInit g n m x₁ y₁ z₁ (j + 1) * g := by
        rw [hd1, hd2, hd3, hcar, hcol]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hilt
        · rw [digit_add3_eq hg0, htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt]
        · exact hdig i hilt
      · rw [sumCarry3_succ hg0, htot, Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt hd_lt,
          Nat.zero_add]

private lemma sum_eq_one_and_div_eq_of_mod_eq {g d S u c b : ℕ} (hg : 5 ≤ g) (hd : d < g)
    (hu : u ≤ 1) (hc : c ≤ 2) (hb : b ≤ 1) (hS : S + 1 = d + b * g)
    (hmod : (u + S + c) % g = d) :
    u + c = 1 ∧ (u + S + c) / g = b := by
  have hdiv := Nat.mod_add_div (u + S + c) g
  rw [hmod] at hdiv
  set q := (u + S + c) / g
  have hq_le : q ≤ 2 := by
    have hlt : u + S + c < g * 3 := by
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have hdiffZ : (g : ℤ) * ((q : ℤ) - (b : ℤ)) = (u : ℤ) + (c : ℤ) - 1 := by
    have hdivZ : (d : ℤ) + (g : ℤ) * (q : ℤ) = (u : ℤ) + (S : ℤ) + (c : ℤ) := by
      exact_mod_cast hdiv
    have hSZ : (S : ℤ) + 1 = (d : ℤ) + (b : ℤ) * (g : ℤ) := by exact_mod_cast hS
    calc
      (g : ℤ) * ((q : ℤ) - (b : ℤ)) = (g : ℤ) * (q : ℤ) - (b : ℤ) * (g : ℤ) := by ring
      _ = (u : ℤ) + (c : ℤ) - 1 := by linarith
  have hqb : q = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (g : ℤ) * ((q : ℤ) - (b : ℤ)) ≤ -(g : ℤ) := by nlinarith
      omega
    · have : (g : ℤ) ≤ (g : ℤ) * ((q : ℤ) - (b : ℤ)) := by nlinarith
      omega
  have hdiff0 : (u : ℤ) + (c : ℤ) - 1 = 0 := by
    rw [hqb, sub_self, mul_zero] at hdiffZ
    exact hdiffZ.symm
  exact ⟨by omega, hqb⟩

private lemma eq_of_add_mod_eq_small {g A c b : ℕ} (hg : 5 ≤ g) (hc : c ≤ 2) (hb : b ≤ 1)
    (hmod : (A + c) % g = (A + b) % g) : c = b := by
  have h1 := Nat.mod_add_div (A + c) g
  have h2 := Nat.mod_add_div (A + b) g
  rw [hmod] at h1
  set q1 := (A + c) / g
  set q2 := (A + b) / g
  have hdiff : (A + c : ℤ) - (A + b : ℤ) = (g : ℤ) * ((q1 : ℤ) - (q2 : ℤ)) := by
    have h1Z : ((A + b) % g : ℤ) + (g : ℤ) * (q1 : ℤ) = (A + c : ℤ) := by exact_mod_cast h1
    have h2Z : ((A + b) % g : ℤ) + (g : ℤ) * (q2 : ℤ) = (A + b : ℤ) := by exact_mod_cast h2
    linarith
  have hq_eq : (q1 : ℤ) - (q2 : ℤ) = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (g : ℤ) * ((q1 : ℤ) - (q2 : ℤ)) ≤ -(g : ℤ) := by nlinarith
      omega
    · have : (g : ℤ) ≤ (g : ℤ) * ((q1 : ℤ) - (q2 : ℤ)) := by nlinarith
      omega
  rw [hq_eq, mul_zero] at hdiff
  omega

/-- Upper-half propagation from column `m + 1` to all columns `≥ m + 1` whenever `x', y', z'`
agree with `algIVXInit, algIVYInit, algIVZInit` on `1 .. m - 3` and satisfy the unified carry
boundary `x'_{m-2} + sumCarry3 (m + 1) = x_{m-2} + b_{m-2}` (`4 ≤ m`). -/
private lemma upper_digits_from_carry_m_add_one {g n m x₁ y₁ z₁ : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hz1_lt : z₁ < g) (hdl1 : digit g n (2 * m - 1) = 1) (hn_lt : n < g ^ (2 * m))
    (htop1 :
      (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) % g = digit g n (2 * m - 3))
    (htop2 :
      x₁ + (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) / g = digit g n (2 * m - 2))
    {x' y' z' : ℕ → ℕ}
    (hx'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → x' i < g)
    (hy'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → y' i < g)
    (hz'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g)
    (hx'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → x' i = algIVXInit g n m x₁ y₁ z₁ i)
    (hy'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → y' i = algIVYInit g n m x₁ y₁ z₁ i)
    (hz'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → z' i = algIVZInit g n m x₁ y₁ z₁ i)
    (hcarry_m1 :
      let p₁ := mkEvenPalindrome g m (fun r ↦ if r = 0 then 1 else x' r)
      let p₂ := mkEvenPalindrome g (m - 1) (fun r ↦ y' (r + 1))
      let p₃ := mkOddPalindrome g (m - 2) (fun r ↦ z' (r + 1))
      x' (m - 2) + sumCarry3 g p₁ p₂ p₃ (m + 1) =
        algIVXInit g n m x₁ y₁ z₁ (m - 2) +
          (if algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 ≤ digit g n m then 0 else 1)) :
    let p₁ := mkEvenPalindrome g m (fun r ↦ if r = 0 then 1 else x' r)
    let p₂ := mkEvenPalindrome g (m - 1) (fun r ↦ y' (r + 1))
    let p₃ := mkOddPalindrome g (m - 2) (fun r ↦ z' (r + 1))
    ∀ j, m + 1 ≤ j → digit g (p₁ + p₂ + p₃) j = digit g n j := by
  dsimp only at hcarry_m1 ⊢
  set p₁ := mkEvenPalindrome g m (fun r ↦ if r = 0 then 1 else x' r)
  set p₂ := mkEvenPalindrome g (m - 1) (fun r ↦ y' (r + 1))
  set p₃ := mkOddPalindrome g (m - 2) (fun r ↦ z' (r + 1))
  have hg0 : 0 < g := by omega
  have hfp1 : ∀ r < m, (if r = 0 then 1 else x' r) < g := by
    intro r hr; split_ifs with h0
    · omega
    · exact hx'_lt r (by omega) (by omega)
  have hdp1 : ∀ j, digit g p₁ j =
      if j < 2 * m then (if min j (2 * m - 1 - j) = 0 then 1 else x' (min j (2 * m - 1 - j)))
      else 0 := digit_mkEvenPalindrome hg0 hfp1
  have hdp2 : ∀ j, digit g p₂ j =
      if j < 2 * (m - 1) then y' (min j (2 * (m - 1) - 1 - j) + 1) else 0 :=
    digit_mkEvenPalindrome hg0 (fun r hr ↦ hy'_lt (r + 1) (by omega) (by omega))
  have hdp3 : ∀ j, digit g p₃ j =
      if j < 2 * (m - 2) + 1 then z' (min j (2 * (m - 2) - j) + 1) else 0 :=
    digit_mkOddPalindrome hg0 (fun r hr ↦ hz'_lt (r + 1) (by omega) (by omega))
  have hprop : ∀ t ≤ m - 4,
      (∀ s < t, digit g (p₁ + p₂ + p₃) (m + 1 + s) = digit g n (m + 1 + s)) ∧
        x' (m - 2 - t) + sumCarry3 g p₁ p₂ p₃ (m + 1 + t) =
          algIVXInit g n m x₁ y₁ z₁ (m - 2 - t) +
            (if algIVZInit g n m x₁ y₁ z₁ (m - 3 - t) + 1 ≤ digit g n (m + t) then 0 else 1) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun _ hs ↦ absurd hs (Nat.not_lt_zero _), ?_⟩
      simpa using hcarry_m1
    | succ t ih =>
      obtain ⟨hprev, hxt⟩ := ih (by omega)
      set j := m + 1 + t
      set k := m - 2 - t
      have hk3 : 3 ≤ k := by omega
      have hkm : k ≤ m - 2 := by omega
      have hxk_rhs : algIVXInit g n m x₁ y₁ z₁ k +
          (if algIVZInit g n m x₁ y₁ z₁ (m - 3 - t) + 1 ≤ digit g n (m + t) then 0 else 1) =
            1 := by
        rw [algIVXInit_of_ge_three_le hk3 (by omega),
          show k - 1 = m - 3 - t by omega, show 2 * m - k - 2 = m + t by omega]
        split_ifs <;> omega
      rw [hxk_rhs] at hxt
      have hp1_j : digit g p₁ j = x' k := by
        rw [hdp1, ite_eq_left_iff.mpr (by omega),
          show min j (2 * m - 1 - j) = k by omega, ite_eq_right_iff.mpr (by omega)]
      have hp2_j : digit g p₂ j = algIVYInit g n m x₁ y₁ z₁ (k - 1) := by
        rw [hdp2, ite_eq_left_iff.mpr (by omega),
          show min j (2 * (m - 1) - 1 - j) + 1 = k - 1 by omega,
          hy'_eq (k - 1) (by omega) (by omega)]
      have hp3_j : digit g p₃ j = algIVZInit g n m x₁ y₁ z₁ (k - 2) := by
        rw [hdp3, ite_eq_left_iff.mpr (by omega),
          show min j (2 * (m - 2) - j) + 1 = k - 2 by omega,
          hz'_eq (k - 2) (by omega) (by omega)]
      set bk1 := if algIVZInit g n m x₁ y₁ z₁ (k - 2) + 1 ≤ digit g n j then 0 else 1
      have hyz_j : algIVYInit g n m x₁ y₁ z₁ (k - 1) + algIVZInit g n m x₁ y₁ z₁ (k - 2) + 1 =
          digit g n j + bk1 * g := by
        have h := algIVYInit_step_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
          (i := k - 1) hg0 hz1_lt (by omega) (by omega)
        simpa [bk1, show k - 1 - 1 = k - 2 by omega,
          show 2 * m - (k - 1) - 2 = j by omega] using h
      have htot_j : digit g p₁ j + digit g p₂ j + digit g p₃ j + sumCarry3 g p₁ p₂ p₃ j =
          digit g n j + bk1 * g := by
        rw [hp1_j, hp2_j, hp3_j]
        linarith
      have hd_j : digit g (p₁ + p₂ + p₃) j = digit g n j := by
        rw [digit_add3_eq hg0, htot_j, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (digit_lt hg0 n j)]
      have hc_j1 : sumCarry3 g p₁ p₂ p₃ (j + 1) = bk1 := by
        rw [sumCarry3_succ hg0, htot_j, Nat.add_mul_div_right _ _ hg0,
          Nat.div_eq_of_lt (digit_lt hg0 n j), Nat.zero_add]
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hslt
        · exact hd_j
        · exact hprev s hslt
      · have hx_k1 : x' (k - 1) = algIVXInit g n m x₁ y₁ z₁ (k - 1) :=
          hx'_eq (k - 1) (by omega) (by omega)
        rw [show m - 2 - (t + 1) = k - 1 by omega, show m + 1 + (t + 1) = j + 1 by omega,
          show m - 3 - (t + 1) = k - 2 by omega, show m + (t + 1) = j by omega, hx_k1, hc_j1]
  obtain ⟨hmid_dig, hc_2m3⟩ := hprop (m - 4) le_rfl
  rw [show m - 2 - (m - 4) = 2 by omega, show m + 1 + (m - 4) = 2 * m - 3 by omega,
    show m - 3 - (m - 4) = 1 by omega, show m + (m - 4) = 2 * m - 4 by omega,
    algIVZInit_one] at hc_2m3
  set b₂ := if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1
  set c_top := (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ + b₂) / g
  have hcol_2m3 : digit g p₁ (2 * m - 3) + digit g p₂ (2 * m - 3) + digit g p₃ (2 * m - 3) +
      sumCarry3 g p₁ p₂ p₃ (2 * m - 3) = algIVXInit g n m x₁ y₁ z₁ 2 + y₁ + b₂ := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 3) (2 * m - 1 - (2 * m - 3)) = 2 by omega,
      ite_eq_right_iff.mpr (by omega),
      hdp2, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 3) (2 * (m - 1) - 1 - (2 * m - 3)) + 1 = 1 by omega,
      hy'_eq 1 le_rfl (by omega), algIVYInit_one,
      hdp3, ite_eq_right_iff.mpr (by omega), Nat.add_zero]
    linarith
  have hd_2m3 : digit g (p₁ + p₂ + p₃) (2 * m - 3) = digit g n (2 * m - 3) := by
    rw [digit_add3_eq hg0, hcol_2m3, htop1]
  have hc_2m2 : sumCarry3 g p₁ p₂ p₃ (2 * m - 2) = c_top := by
    rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega, sumCarry3_succ hg0, hcol_2m3]
  have hcol_2m2 : digit g p₁ (2 * m - 2) + digit g p₂ (2 * m - 2) + digit g p₃ (2 * m - 2) +
      sumCarry3 g p₁ p₂ p₃ (2 * m - 2) = digit g n (2 * m - 2) := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 2) (2 * m - 1 - (2 * m - 2)) = 1 by omega,
      ite_eq_right_iff.mpr (by omega), hx'_eq 1 le_rfl (by omega), algIVXInit_one,
      hdp2, ite_eq_right_iff.mpr (by omega),
      hdp3, ite_eq_right_iff.mpr (by omega), hc_2m2]
    simpa [Nat.add_zero] using htop2
  have hd_2m2 : digit g (p₁ + p₂ + p₃) (2 * m - 2) = digit g n (2 * m - 2) := by
    rw [digit_add3_eq hg0, hcol_2m2, Nat.mod_eq_of_lt (digit_lt hg0 n (2 * m - 2))]
  have hc_2m1 : sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = 0 := by
    rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, sumCarry3_succ hg0, hcol_2m2,
      Nat.div_eq_of_lt (digit_lt hg0 n (2 * m - 2))]
  have hcol_2m1 : digit g p₁ (2 * m - 1) + digit g p₂ (2 * m - 1) + digit g p₃ (2 * m - 1) +
      sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = 1 := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (2 * m - 1) (2 * m - 1 - (2 * m - 1)) = 0 by omega,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      hdp2, ite_eq_right_iff.mpr (by omega),
      hdp3, ite_eq_right_iff.mpr (by omega), hc_2m1]
  have hd_2m1 : digit g (p₁ + p₂ + p₃) (2 * m - 1) = digit g n (2 * m - 1) := by
    rw [digit_add3_eq hg0, hcol_2m1, hdl1, Nat.mod_eq_of_lt (by omega : 1 < g)]
  have hc_zero_above : ∀ r, sumCarry3 g p₁ p₂ p₃ (2 * m + r) = 0 := by
    intro r
    induction r with
    | zero =>
      rw [Nat.add_zero, show 2 * m = (2 * m - 1) + 1 by omega, sumCarry3_succ hg0, hcol_2m1,
        Nat.div_eq_of_lt (by omega : 1 < g)]
    | succ r ih =>
      rw [show 2 * m + (r + 1) = (2 * m + r) + 1 by omega, sumCarry3_succ hg0,
        hdp1, ite_eq_right_iff.mpr (by omega),
        hdp2, ite_eq_right_iff.mpr (by omega),
        hdp3, ite_eq_right_iff.mpr (by omega), ih]
      simp
  intro j hj
  rcases lt_or_ge j (2 * m - 3) with hj1 | hj1
  · have hsub : j = m + 1 + (j - (m + 1)) := by omega
    rw [hsub]
    exact hmid_dig (j - (m + 1)) (by omega)
  · rcases eq_or_lt_of_le hj1 with rfl | hj2
    · exact hd_2m3
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj2) with h2m2 | hj3
      · rw [← h2m2, show (2 * m - 3).succ = 2 * m - 2 by omega]; exact hd_2m2
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj3) with h2m1 | hj4
        · rw [← h2m1, show (2 * m - 3).succ.succ = 2 * m - 1 by omega]; exact hd_2m1
        · have hj_ge : 2 * m ≤ j := by omega
          have hcr := hc_zero_above (j - 2 * m)
          rw [show 2 * m + (j - 2 * m) = j by omega] at hcr
          have hnj : n < g ^ j := hn_lt.trans_le (Nat.pow_le_pow_right hg0 hj_ge)
          rw [digit_add3_eq hg0, hdp1, ite_eq_right_iff.mpr (by omega),
            hdp2, ite_eq_right_iff.mpr (by omega),
            hdp3, ite_eq_right_iff.mpr (by omega), hcr, digit_eq_zero_of_lt hnj]
          simp

/-! ### Temporary-Configuration Digit Equality and Inductive Upper-Half Propagation -/

/-- Carry synchronization up to column `m - 1` for parameterized temporary palindromes. -/
theorem algIV_tempInit_carry_eq {g n m x₁ y₁ z₁ i : ℕ} (hg : 2 ≤ g) (hm : 4 ≤ m)
    (hx1_lt : x₁ < g) (hy1_lt : y₁ < g) (hz1_lt : z₁ < g)
    (hcol0 : (1 + y₁ + z₁) % g = digit g n 0) (hi : i ≤ m - 1) :
    sumCarry3 g (algIVTempP1Init g n m x₁ y₁ z₁) (algIVTempP2Init g n m x₁ y₁ z₁)
      (algIVTempP3Init g n m x₁ y₁ z₁) i = algIVCInit g n m x₁ y₁ z₁ i :=
  (prefix_digits_and_carry hg hm hx1_lt hy1_lt hz1_lt hcol0 hi
    (fun j hj1 hj2 ↦ algIVXInit_lt hg hx1_lt hj1 hj2)
    (fun j hj1 hj2 ↦ algIVYInit_lt (by omega) hy1_lt hj1 hj2)
    (fun j hj1 hj2 ↦ algIVZInit_lt (by omega) hz1_lt hj1 hj2)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)).2

/-- Lower-half digit equality (`0 ≤ i ≤ m - 2`) for parameterized Algorithm IV temporary
palindromes. -/
theorem algIV_tempInit_digit_eq_of_le {g n m x₁ y₁ z₁ i : ℕ} (hg : 2 ≤ g) (hm : 4 ≤ m)
    (hx1_lt : x₁ < g) (hy1_lt : y₁ < g) (hz1_lt : z₁ < g)
    (hcol0 : (1 + y₁ + z₁) % g = digit g n 0) (hi : i ≤ m - 2) :
    algIVTempDeltaInit g n m x₁ y₁ z₁ i = digit g n i :=
  (prefix_digits_and_carry hg hm hx1_lt hy1_lt hz1_lt hcol0 (k := m - 1) le_rfl
    (fun j hj1 hj2 ↦ algIVXInit_lt hg hx1_lt hj1 hj2)
    (fun j hj1 hj2 ↦ algIVYInit_lt (by omega) hy1_lt hj1 hj2)
    (fun j hj1 hj2 ↦ algIVZInit_lt (by omega) hz1_lt hj1 hj2)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)).1 i (by omega)

/-- Column-`m - 1` residue formula for parameterized Algorithm IV temporary palindromes:
`Δ_{m-1} = (δ_{m-1} + x_{m-1} + g - 1 + c_{m-1}) % g` and
`Δ_{m-1} ≡ δ_{m-1} + x_{m-1} + c_{m-1} - 1 (mod g)`. -/
theorem algIV_tempInit_delta_m_sub_one_mod {g n m x₁ y₁ z₁ : ℕ} (hg : 2 ≤ g) (hm : 4 ≤ m)
    (hx1_lt : x₁ < g) (hy1_lt : y₁ < g) (hz1_lt : z₁ < g)
    (hcol0 : (1 + y₁ + z₁) % g = digit g n 0) :
    algIVTempDeltaInit g n m x₁ y₁ z₁ (m - 1) =
      (digit g n (m - 1) + algIVXInit g n m x₁ y₁ z₁ (m - 1) + g - 1 +
        algIVCInit g n m x₁ y₁ z₁ (m - 1)) % g ∧
      (algIVTempDeltaInit g n m x₁ y₁ z₁ (m - 1) : ℤ) ≡
        (digit g n (m - 1) : ℤ) + (algIVXInit g n m x₁ y₁ z₁ (m - 1) : ℤ) +
          (algIVCInit g n m x₁ y₁ z₁ (m - 1) : ℤ) - 1 [ZMOD (g : ℤ)] := by
  have hg0 : 0 < g := by omega
  have hfp1 : ∀ r < m, (if r = 0 then 1 else algIVXInit g n m x₁ y₁ z₁ r) < g := by
    intro r hr; split_ifs with h0
    · omega
    · exact algIVXInit_lt hg hx1_lt (by omega) (by omega)
  have hd1 : digit g (algIVTempP1Init g n m x₁ y₁ z₁) (m - 1) =
      algIVXInit g n m x₁ y₁ z₁ (m - 1) := by
    rw [algIVTempP1Init_def, digit_mkEvenPalindrome hg0 hfp1, ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * m - 1 - (m - 1)) = m - 1 by omega, ite_eq_right_iff.mpr (by omega)]
  have hd2 : digit g (algIVTempP2Init g n m x₁ y₁ z₁) (m - 1) =
      algIVYInit g n m x₁ y₁ z₁ (m - 1) := by
    rw [algIVTempP2Init_def,
      digit_mkEvenPalindrome hg0 (fun r hr ↦ algIVYInit_lt hg0 hy1_lt (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * (m - 1) - 1 - (m - 1)) + 1 = m - 1 by omega]
  have hd3 : digit g (algIVTempP3Init g n m x₁ y₁ z₁) (m - 1) =
      algIVZInit g n m x₁ y₁ z₁ (m - 2) := by
    rw [algIVTempP3Init_def,
      digit_mkOddPalindrome hg0 (fun r hr ↦ algIVZInit_lt hg0 hz1_lt (by omega) (by omega)),
      ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * (m - 2) - (m - 1)) + 1 = m - 2 by omega]
  have hcar := algIV_tempInit_carry_eq hg hm hx1_lt hy1_lt hz1_lt hcol0 (i := m - 1) le_rfl
  have hyeq := algIVYInit_m_sub_one_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
    hg0 hm hz1_lt
  have hx_le : algIVXInit g n m x₁ y₁ z₁ (m - 1) ≤ 1 :=
    algIVXInit_le_one_of_ge_three (by omega) le_rfl
  have hmod_eq : algIVTempDeltaInit g n m x₁ y₁ z₁ (m - 1) =
      (digit g n (m - 1) + algIVXInit g n m x₁ y₁ z₁ (m - 1) + g - 1 +
        algIVCInit g n m x₁ y₁ z₁ (m - 1)) % g := by
    rw [algIVTempDeltaInit_def, digit_add3_eq hg0, hd1, hd2, hd3, hcar]
    rcases (show algIVXInit g n m x₁ y₁ z₁ (m - 1) = 0 ∨
        algIVXInit g n m x₁ y₁ z₁ (m - 1) = 1 by omega) with hx0 | hx1
    · rw [hx0] at hyeq ⊢
      have heq : 0 + algIVYInit g n m x₁ y₁ z₁ (m - 1) + algIVZInit g n m x₁ y₁ z₁ (m - 2) +
          algIVCInit g n m x₁ y₁ z₁ (m - 1) =
            digit g n (m - 1) + 0 + g - 1 + algIVCInit g n m x₁ y₁ z₁ (m - 1) := by omega
      rw [heq]
    · rw [hx1] at hyeq ⊢
      have heq1 : 1 + algIVYInit g n m x₁ y₁ z₁ (m - 1) + algIVZInit g n m x₁ y₁ z₁ (m - 2) +
          algIVCInit g n m x₁ y₁ z₁ (m - 1) =
            digit g n (m - 1) + algIVCInit g n m x₁ y₁ z₁ (m - 1) := by omega
      have heq2 : digit g n (m - 1) + 1 + g - 1 + algIVCInit g n m x₁ y₁ z₁ (m - 1) =
          digit g n (m - 1) + algIVCInit g n m x₁ y₁ z₁ (m - 1) + g := by omega
      rw [heq1, heq2, Nat.add_mod_right]
  refine ⟨hmod_eq, ?_⟩
  rw [hmod_eq, Int.modEq_iff_dvd]
  set S := digit g n (m - 1) + algIVXInit g n m x₁ y₁ z₁ (m - 1) + g - 1 +
    algIVCInit g n m x₁ y₁ z₁ (m - 1)
  have hSZ : (S : ℤ) = (digit g n (m - 1) : ℤ) + (algIVXInit g n m x₁ y₁ z₁ (m - 1) : ℤ) +
      (algIVCInit g n m x₁ y₁ z₁ (m - 1) : ℤ) - 1 + (g : ℤ) := by
    have h1 : S + 1 = digit g n (m - 1) + algIVXInit g n m x₁ y₁ z₁ (m - 1) +
        algIVCInit g n m x₁ y₁ z₁ (m - 1) + g := by omega
    have h1Z : (S : ℤ) + 1 = (digit g n (m - 1) : ℤ) + (algIVXInit g n m x₁ y₁ z₁ (m - 1) : ℤ) +
        (algIVCInit g n m x₁ y₁ z₁ (m - 1) : ℤ) + (g : ℤ) := by exact_mod_cast h1
    linarith
  have hdivZ : (S : ℤ) = ((S % g : ℕ) : ℤ) + (g : ℤ) * ((S / g : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div S g).symm
  refine ⟨((S / g : ℕ) : ℤ) - 1, ?_⟩
  linarith

/-- Inductive upper-half propagation (`m - 1 ≤ j ≤ 2 * m - 2`) for parameterized Algorithm IV
temporary palindromes. -/
theorem algIV_tempInit_digit_succ_eq_nat {g n m x₁ y₁ z₁ j : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hx1_le : x₁ ≤ 2) (hy1_lt : y₁ < g) (hz1_lt : z₁ < g)
    (hdl1 : digit g n (2 * m - 1) = 1)
    (htop1 :
      (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) % g = digit g n (2 * m - 3))
    (htop2 :
      x₁ + (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) / g = digit g n (2 * m - 2))
    (hj_lo : m - 1 ≤ j) (hj_hi : j ≤ 2 * m - 2)
    (hdj : algIVTempDeltaInit g n m x₁ y₁ z₁ j = digit g n j) :
    algIVTempDeltaInit g n m x₁ y₁ z₁ (j + 1) = digit g n (j + 1) := by
  have hg0 : 0 < g := by omega
  set p₁ := algIVTempP1Init g n m x₁ y₁ z₁
  set p₂ := algIVTempP2Init g n m x₁ y₁ z₁
  set p₃ := algIVTempP3Init g n m x₁ y₁ z₁
  have hfp1 : ∀ r < m, (if r = 0 then 1 else algIVXInit g n m x₁ y₁ z₁ r) < g := by
    intro r hr; split_ifs with h0
    · omega
    · exact algIVXInit_lt (by omega) (by omega) (by omega) (by omega)
  have hdp1 : ∀ r, digit g p₁ r =
      if r < 2 * m then
        (if min r (2 * m - 1 - r) = 0 then 1 else algIVXInit g n m x₁ y₁ z₁ (min r (2 * m - 1 - r)))
      else 0 := fun r ↦ by
    change digit g (algIVTempP1Init g n m x₁ y₁ z₁) r = _
    rw [algIVTempP1Init_def]; exact digit_mkEvenPalindrome hg0 hfp1 r
  have hdp2 : ∀ r, digit g p₂ r =
      if r < 2 * (m - 1) then algIVYInit g n m x₁ y₁ z₁ (min r (2 * (m - 1) - 1 - r) + 1)
      else 0 := fun r ↦ by
    change digit g (algIVTempP2Init g n m x₁ y₁ z₁) r = _
    rw [algIVTempP2Init_def]
    exact digit_mkEvenPalindrome hg0 (fun s hs ↦ algIVYInit_lt hg0 hy1_lt (by omega) (by omega)) r
  have hdp3 : ∀ r, digit g p₃ r =
      if r < 2 * (m - 2) + 1 then algIVZInit g n m x₁ y₁ z₁ (min r (2 * (m - 2) - r) + 1)
      else 0 := fun r ↦ by
    change digit g (algIVTempP3Init g n m x₁ y₁ z₁) r = _
    rw [algIVTempP3Init_def]
    exact digit_mkOddPalindrome hg0 (fun s hs ↦ algIVZInit_lt hg0 hz1_lt (by omega) (by omega)) r
  rw [algIVTempDeltaInit_def] at hdj ⊢
  change digit g (p₁ + p₂ + p₃) j = digit g n j at hdj
  change digit g (p₁ + p₂ + p₃) (j + 1) = digit g n (j + 1)
  rcases le_or_gt j (2 * m - 4) with hj_mid | hj_top
  · set k := 2 * m - 2 - j
    have hk2 : 2 ≤ k := by omega
    have hkm : k ≤ m - 1 := by omega
    have hp1_le : digit g p₁ j ≤ 1 := by
      rw [hdp1, ite_eq_left_iff.mpr (by omega)]
      rcases eq_or_lt_of_le hj_lo with rfl | hj_gt
      · rw [show min (m - 1) (2 * m - 1 - (m - 1)) = m - 1 by omega,
          ite_eq_right_iff.mpr (by omega)]
        exact algIVXInit_le_one_of_ge_three (by omega) le_rfl
      · rw [show min j (2 * m - 1 - j) = k + 1 by omega, ite_eq_right_iff.mpr (by omega)]
        exact algIVXInit_le_one_of_ge_three (by omega) (by omega)
    have hp2_j : digit g p₂ j = algIVYInit g n m x₁ y₁ z₁ k := by
      rw [hdp2, ite_eq_left_iff.mpr (by omega),
        show min j (2 * (m - 1) - 1 - j) + 1 = k by omega]
    have hp3_j : digit g p₃ j = algIVZInit g n m x₁ y₁ z₁ (k - 1) := by
      rw [hdp3, ite_eq_left_iff.mpr (by omega),
        show min j (2 * (m - 2) - j) + 1 = k - 1 by omega]
    set bk := if algIVZInit g n m x₁ y₁ z₁ (k - 1) + 1 ≤ digit g n j then 0 else 1
    have hbk_le : bk ≤ 1 := by dsimp [bk]; split_ifs <;> omega
    have hyz_j : algIVYInit g n m x₁ y₁ z₁ k + algIVZInit g n m x₁ y₁ z₁ (k - 1) + 1 =
        digit g n j + bk * g := by
      have h := algIVYInit_step_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
        (i := k) hg0 hz1_lt hk2 hkm
      simpa [bk, show 2 * m - k - 2 = j by omega] using h
    rw [digit_add3_eq hg0, hp2_j, hp3_j] at hdj
    have hmod_j : (digit g p₁ j +
        (algIVYInit g n m x₁ y₁ z₁ k + algIVZInit g n m x₁ y₁ z₁ (k - 1)) +
          sumCarry3 g p₁ p₂ p₃ j) % g = digit g n j := by
      simpa [Nat.add_assoc] using hdj
    obtain ⟨_, hdiv_j⟩ := sum_eq_one_and_div_eq_of_mod_eq hg (digit_lt hg0 n j) hp1_le
      (sumCarry3_le_two hg0) hbk_le hyz_j hmod_j
    have hc_j1 : sumCarry3 g p₁ p₂ p₃ (j + 1) = bk := by
      rw [sumCarry3_succ hg0, hp2_j, hp3_j]
      simpa [Nat.add_assoc] using hdiv_j
    rcases eq_or_lt_of_le hj_mid with rfl | hj_lt
    · have hidx : 2 * m - 4 + 1 = 2 * m - 3 := by omega
      have hbk2 : bk = (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1) := by
        dsimp [bk, k]
        rw [show 2 * m - 2 - (2 * m - 4) - 1 = 1 by omega, algIVZInit_one]
      rw [hidx, digit_add3_eq hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 3) (2 * m - 1 - (2 * m - 3)) = 2 by omega,
        ite_eq_right_iff.mpr (by omega),
        hdp2, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 3) (2 * (m - 1) - 1 - (2 * m - 3)) + 1 = 1 by omega, algIVYInit_one,
        hdp3, ite_eq_right_iff.mpr (by omega), Nat.add_zero, ← hidx, hc_j1, hbk2]
      rw [hidx]; exact htop1
    · have hxk_bk : algIVXInit g n m x₁ y₁ z₁ k + bk = 1 := by
        rw [algIVXInit_of_ge_three_le (by omega) hkm, show 2 * m - k - 2 = j by omega]
        dsimp [bk]; split_ifs <;> omega
      set bk1 := if algIVZInit g n m x₁ y₁ z₁ (k - 2) + 1 ≤ digit g n (j + 1) then 0 else 1
      have hyz_next : algIVYInit g n m x₁ y₁ z₁ (k - 1) + algIVZInit g n m x₁ y₁ z₁ (k - 2) + 1 =
          digit g n (j + 1) + bk1 * g := by
        have h := algIVYInit_step_eq (g := g) (n := n) (m := m) (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
          (i := k - 1) hg0 hz1_lt (by omega) (by omega)
        simpa [bk1, show k - 1 - 1 = k - 2 by omega,
          show 2 * m - (k - 1) - 2 = j + 1 by omega] using h
      rw [digit_add3_eq hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (j + 1) (2 * m - 1 - (j + 1)) = k by omega, ite_eq_right_iff.mpr (by omega),
        hdp2, ite_eq_left_iff.mpr (by omega),
        show min (j + 1) (2 * (m - 1) - 1 - (j + 1)) + 1 = k - 1 by omega,
        hdp3, ite_eq_left_iff.mpr (by omega),
        show min (j + 1) (2 * (m - 2) - (j + 1)) + 1 = k - 2 by omega, hc_j1]
      have htot : algIVXInit g n m x₁ y₁ z₁ k + algIVYInit g n m x₁ y₁ z₁ (k - 1) +
          algIVZInit g n m x₁ y₁ z₁ (k - 2) + bk = digit g n (j + 1) + bk1 * g := by linarith
      rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (digit_lt hg0 n (j + 1))]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_top) with h2m3_succ | h2m2
    · have hj_eq : j = 2 * m - 3 := by omega
      subst hj_eq
      have hidx : 2 * m - 3 + 1 = 2 * m - 2 := by omega
      rw [digit_add3_eq hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 3) (2 * m - 1 - (2 * m - 3)) = 2 by omega,
        ite_eq_right_iff.mpr (by omega),
        hdp2, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 3) (2 * (m - 1) - 1 - (2 * m - 3)) + 1 = 1 by omega, algIVYInit_one,
        hdp3, ite_eq_right_iff.mpr (by omega), Nat.add_zero] at hdj
      set b₂ := if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1
      have hb2_le : b₂ ≤ 1 := by dsimp [b₂]; split_ifs <;> omega
      have hc_eq : sumCarry3 g p₁ p₂ p₃ (2 * m - 3) = b₂ :=
        eq_of_add_mod_eq_small hg (sumCarry3_le_two hg0) hb2_le (hdj.trans htop1.symm)
      have hc_2m2 : sumCarry3 g p₁ p₂ p₃ (2 * m - 2) =
          (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ + b₂) / g := by
        rw [← hidx, sumCarry3_succ hg0,
          hdp1, ite_eq_left_iff.mpr (by omega),
          show min (2 * m - 3) (2 * m - 1 - (2 * m - 3)) = 2 by omega,
          ite_eq_right_iff.mpr (by omega),
          hdp2, ite_eq_left_iff.mpr (by omega),
          show min (2 * m - 3) (2 * (m - 1) - 1 - (2 * m - 3)) + 1 = 1 by omega, algIVYInit_one,
          hdp3, ite_eq_right_iff.mpr (by omega), Nat.add_zero, hc_eq]
      rw [hidx, digit_add3_eq hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 2) (2 * m - 1 - (2 * m - 2)) = 1 by omega,
        ite_eq_right_iff.mpr (by omega), algIVXInit_one,
        hdp2, ite_eq_right_iff.mpr (by omega),
        hdp3, ite_eq_right_iff.mpr (by omega), hc_2m2]
      change (x₁ + 0 + 0 + (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ + b₂) / g) % g = digit g n (2 * m - 2)
      simpa [Nat.add_zero] using congrArg (· % g) htop2 |>.trans
        (Nat.mod_eq_of_lt (digit_lt hg0 n (2 * m - 2)))
    · have hj_eq : j = 2 * m - 2 := by omega
      subst hj_eq
      have hidx : 2 * m - 2 + 1 = 2 * m - 1 := by omega
      have hc_le : sumCarry3 g p₁ p₂ p₃ (2 * m - 2) ≤ 2 := sumCarry3_le_two hg0
      have hc_2m1 : sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = 0 := by
        rw [← hidx, sumCarry3_succ hg0,
          hdp1, ite_eq_left_iff.mpr (by omega),
          show min (2 * m - 2) (2 * m - 1 - (2 * m - 2)) = 1 by omega,
          ite_eq_right_iff.mpr (by omega), algIVXInit_one,
          hdp2, ite_eq_right_iff.mpr (by omega),
          hdp3, ite_eq_right_iff.mpr (by omega)]
        simpa [Nat.add_zero] using Nat.div_eq_of_lt
          (by omega : x₁ + sumCarry3 g p₁ p₂ p₃ (2 * m - 2) < g)
      rw [hidx, digit_add3_eq hg0,
        hdp1, ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 1) (2 * m - 1 - (2 * m - 1)) = 0 by omega,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hdp2, ite_eq_right_iff.mpr (by omega),
        hdp3, ite_eq_right_iff.mpr (by omega), hc_2m1, hdl1,
        Nat.mod_eq_of_lt (by omega : 1 < g)]

/-- Full sum corollary for parameterized Algorithm IV temporary palindromes: if `Δ_{m-1} = δ_{m-1}`
(equivalently `x_{m-1} + c_{m-1} = 1`), then `n = p₁ + p₂ + p₃`. -/
theorem algIV_tempInit_sum_eq_of_digit_eq {g n m x₁ y₁ z₁ : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hx1_le : x₁ ≤ 2) (hy1_lt : y₁ < g) (hz1_lt : z₁ < g)
    (hcol0 : (1 + y₁ + z₁) % g = digit g n 0)
    (hdl1 : digit g n (2 * m - 1) = 1) (hn_lt : n < g ^ (2 * m))
    (htop1 :
      (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) % g = digit g n (2 * m - 3))
    (htop2 :
      x₁ + (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) / g = digit g n (2 * m - 2))
    (hdm1 : algIVTempDeltaInit g n m x₁ y₁ z₁ (m - 1) = digit g n (m - 1)) :
    n = algIVTempP1Init g n m x₁ y₁ z₁ + algIVTempP2Init g n m x₁ y₁ z₁ +
      algIVTempP3Init g n m x₁ y₁ z₁ := by
  have hg0 : 0 < g := by omega
  have hall_le : ∀ t, m - 1 + t ≤ 2 * m - 1 →
      algIVTempDeltaInit g n m x₁ y₁ z₁ (m - 1 + t) = digit g n (m - 1 + t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hdm1
    | succ t ih =>
      intro ht
      rw [show m - 1 + (t + 1) = (m - 1 + t) + 1 by omega]
      exact algIV_tempInit_digit_succ_eq_nat hg hm hx1_le hy1_lt hz1_lt hdl1 htop1 htop2
        (by omega) (by omega) (ih (by omega))
  have hall_le' : ∀ j ≤ 2 * m - 1, algIVTempDeltaInit g n m x₁ y₁ z₁ j = digit g n j := by
    intro j hj
    rcases le_or_gt j (m - 2) with hlo | hhi
    · exact algIV_tempInit_digit_eq_of_le (by omega) hm (by omega) hy1_lt hz1_lt hcol0 hlo
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m - 1 ≤ j by omega)
      exact hall_le t hj
  set p₁ := algIVTempP1Init g n m x₁ y₁ z₁
  set p₂ := algIVTempP2Init g n m x₁ y₁ z₁
  set p₃ := algIVTempP3Init g n m x₁ y₁ z₁
  have hfp1 : ∀ r < m, (if r = 0 then 1 else algIVXInit g n m x₁ y₁ z₁ r) < g := by
    intro r hr; split_ifs with h0
    · omega
    · exact algIVXInit_lt (by omega) (by omega) (by omega) (by omega)
  have hdp1 : ∀ r, digit g p₁ r = if r < 2 * m then
      (if min r (2 * m - 1 - r) = 0 then 1 else algIVXInit g n m x₁ y₁ z₁ (min r (2 * m - 1 - r)))
      else 0 := fun r ↦ by
    change digit g (algIVTempP1Init g n m x₁ y₁ z₁) r = _
    rw [algIVTempP1Init_def]; exact digit_mkEvenPalindrome hg0 hfp1 r
  have hdp2 : ∀ r, digit g p₂ r = if r < 2 * (m - 1) then
      algIVYInit g n m x₁ y₁ z₁ (min r (2 * (m - 1) - 1 - r) + 1) else 0 := fun r ↦ by
    change digit g (algIVTempP2Init g n m x₁ y₁ z₁) r = _
    rw [algIVTempP2Init_def]
    exact digit_mkEvenPalindrome hg0 (fun s hs ↦ algIVYInit_lt hg0 hy1_lt (by omega) (by omega)) r
  have hdp3 : ∀ r, digit g p₃ r = if r < 2 * (m - 2) + 1 then
      algIVZInit g n m x₁ y₁ z₁ (min r (2 * (m - 2) - r) + 1) else 0 := fun r ↦ by
    change digit g (algIVTempP3Init g n m x₁ y₁ z₁) r = _
    rw [algIVTempP3Init_def]
    exact digit_mkOddPalindrome hg0 (fun s hs ↦ algIVZInit_lt hg0 hz1_lt (by omega) (by omega)) r
  have hc_2m1 : sumCarry3 g p₁ p₂ p₃ (2 * m - 1) = 0 := by
    have hc_le : sumCarry3 g p₁ p₂ p₃ (2 * m - 2) ≤ 2 := sumCarry3_le_two hg0
    rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, sumCarry3_succ hg0, hdp1,
      ite_eq_left_iff.mpr (by omega), show min (2 * m - 2) (2 * m - 1 - (2 * m - 2)) = 1 by omega,
      ite_eq_right_iff.mpr (by omega), algIVXInit_one, hdp2, ite_eq_right_iff.mpr (by omega),
      hdp3, ite_eq_right_iff.mpr (by omega)]
    change (x₁ + 0 + 0 + sumCarry3 g p₁ p₂ p₃ (2 * m - 2)) / g = 0
    exact Nat.div_eq_of_lt (by omega)
  have hc_zero_above : ∀ r, sumCarry3 g p₁ p₂ p₃ (2 * m + r) = 0 := by
    intro r
    induction r with
    | zero =>
      rw [Nat.add_zero, show 2 * m = (2 * m - 1) + 1 by omega, sumCarry3_succ hg0, hdp1,
        ite_eq_left_iff.mpr (by omega),
        show min (2 * m - 1) (2 * m - 1 - (2 * m - 1)) = 0 by omega,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hdp2, ite_eq_right_iff.mpr (by omega), hdp3,
        ite_eq_right_iff.mpr (by omega), hc_2m1]
      exact Nat.div_eq_of_lt (by omega : 1 + 0 + 0 + 0 < g)
    | succ r ih =>
      rw [show 2 * m + (r + 1) = (2 * m + r) + 1 by omega, sumCarry3_succ hg0, hdp1,
        ite_eq_right_iff.mpr (by omega), hdp2, ite_eq_right_iff.mpr (by omega), hdp3,
        ite_eq_right_iff.mpr (by omega), ih]; simp
  refine eq_of_forall_digit_eq (by omega : 2 ≤ g) fun j ↦ ?_
  rcases le_or_gt j (2 * m - 1) with hj | hj
  · exact (hall_le' j hj).symm
  · have hcr := hc_zero_above (j - 2 * m)
    rw [show 2 * m + (j - 2 * m) = j by omega] at hcr
    have hnj : n < g ^ j := hn_lt.trans_le (Nat.pow_le_pow_right hg0 (by omega))
    rw [digit_eq_zero_of_lt hnj, digit_add3_eq hg0, hdp1, ite_eq_right_iff.mpr (by omega), hdp2,
      ite_eq_right_iff.mpr (by omega), hdp3, ite_eq_right_iff.mpr (by omega), hcr]; simp

/-! ### Reusable Central Adjustment Propagation Theorems -/

/-- Carry synchronization up to column `m - 1` for canonical Type B temporary palindromes. -/
theorem algIV_temp_carry_eq {g n m i : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m)
    (hi : i ≤ m - 1) :
    sumCarry3 g (algIVTempP1 g n m) (algIVTempP2 g n m) (algIVTempP3 g n m) i = algIVC g n m i := by
  obtain ⟨hx1_le, hy1, hz1, hcol0, _⟩ := algIV_typeB_init_top hg hm hB hlen
  exact algIV_tempInit_carry_eq (by omega) hm (by omega) hy1.2 hz1.2 hcol0 hi

/-- Lower-half digit equality (`0 ≤ i ≤ m - 2`) for canonical Type B Algorithm IV temporary
palindromes. -/
theorem algIV_temp_digit_eq_of_le {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m) :
    ∀ i ≤ m - 2, algIVTempDelta g n m i = digit g n i := by
  obtain ⟨hx1_le, hy1, hz1, hcol0, _⟩ := algIV_typeB_init_top hg hm hB hlen
  exact fun i hi ↦ algIV_tempInit_digit_eq_of_le (by omega) hm (by omega) hy1.2 hz1.2 hcol0 hi

/-- Column-`m - 1` residue formula for canonical Type B Algorithm IV temporary palindromes:
`Δ_{m-1} = (δ_{m-1} + x_{m-1} + g - 1 + c_{m-1}) % g` and
`Δ_{m-1} ≡ δ_{m-1} + x_{m-1} + c_{m-1} - 1 (mod g)`. -/
theorem algIV_temp_delta_m_sub_one_mod {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m) :
    algIVTempDelta g n m (m - 1) =
      (digit g n (m - 1) + algIVX g n m (m - 1) + g - 1 + algIVC g n m (m - 1)) % g ∧
      (algIVTempDelta g n m (m - 1) : ℤ) ≡
        (digit g n (m - 1) : ℤ) + (algIVX g n m (m - 1) : ℤ) +
          (algIVC g n m (m - 1) : ℤ) - 1 [ZMOD (g : ℤ)] := by
  obtain ⟨hx1_le, hy1, hz1, hcol0, _⟩ := algIV_typeB_init_top hg hm hB hlen
  exact algIV_tempInit_delta_m_sub_one_mod (by omega) hm (by omega) hy1.2 hz1.2 hcol0

/-- Natural-indexed inductive upper-half propagation (`m - 1 ≤ j ≤ 2 * m - 2`) for canonical Type B
Algorithm IV temporary palindromes. -/
theorem algIV_temp_digit_succ_eq_nat {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m) :
    ∀ j, m - 1 ≤ j → j ≤ 2 * m - 2 → algIVTempDelta g n m j = digit g n j →
      algIVTempDelta g n m (j + 1) = digit g n (j + 1) := by
  obtain ⟨hx1_le, hy1, hz1, _, hdl1, _, _, _, _, htop1, htop2⟩ :=
    algIV_typeB_init_top hg hm hB hlen
  exact fun j hj_lo hj_hi hdj ↦
    algIV_tempInit_digit_succ_eq_nat hg hm hx1_le hy1.2 hz1.2 hdl1 htop1 htop2 hj_lo hj_hi hdj

/-- Signed-offset (`-1 ≤ i ≤ m - 3`) inductive upper-half propagation for canonical Type B
Algorithm IV temporary palindromes: if `Δ_{m + i} = δ_{m + i}`, then
`Δ_{m + i + 1} = δ_{m + i + 1}`. -/
theorem algIV_temp_digit_succ_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m) :
    ∀ i : ℤ, -1 ≤ i → i ≤ (m : ℤ) - 3 →
      algIVTempDelta g n m ((m : ℤ) + i).toNat = digit g n ((m : ℤ) + i).toNat →
        algIVTempDelta g n m ((m : ℤ) + i + 1).toNat = digit g n ((m : ℤ) + i + 1).toNat := by
  intro i hi_lo hi_hi hdi
  set j := ((m : ℤ) + i).toNat
  rw [show ((m : ℤ) + i + 1).toNat = j + 1 by omega]
  exact algIV_temp_digit_succ_eq_nat hg hm hB hlen j (by omega) (by omega) hdi

/-- Full sum corollary for canonical Type B Algorithm IV temporary palindromes: if
`Δ_{m-1} = δ_{m-1}`, then `n = algIVTempP1 g n m + algIVTempP2 g n m + algIVTempP3 g n m`. -/
theorem algIV_temp_sum_eq_of_digit_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m)
    (hdm1 : algIVTempDelta g n m (m - 1) = digit g n (m - 1)) :
    n = algIVTempP1 g n m + algIVTempP2 g n m + algIVTempP3 g n m := by
  obtain ⟨hx1_le, hy1, hz1, hcol0, hdl1, hn_lt, _, _, _, htop1, htop2⟩ :=
    algIV_typeB_init_top hg hm hB hlen
  exact algIV_tempInit_sum_eq_of_digit_eq hg hm hx1_le hy1.2 hz1.2 hcol0 hdl1 hn_lt htop1 htop2 hdm1

/-! ### Reusable Central Adjustment Propagation Theorems -/

/-- The 3-palindrome decomposition conclusion for Algorithm IV adjusted half-words `(x', y', z')`.
-/
abbrev AlgIVAdjustedTarget (g n m : ℕ) (x' y' z' : ℕ → ℕ) : Prop :=
  let p₁ := mkEvenPalindrome g m (fun k ↦ if k = 0 then 1 else x' k)
  let p₂ := mkEvenPalindrome g (m - 1) (fun k ↦ y' (k + 1))
  let p₃ := mkOddPalindrome g (m - 2) (fun k ↦ z' (k + 1))
  p₁ ∈ Nat.basePalindromesOfLength g (2 * m) ∧
    p₂ ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
    p₃ ∈ Nat.basePalindromesOfLength g (2 * m - 3) ∧
    n = p₁ + p₂ + p₃

/-- Linear carry-witness form of the central adjustment propagation theorem for parameterized
Algorithm IV (`5 ≤ g`, `4 ≤ m`): if `(x', y', z')` are valid base-`g` half-word digits agreeing
with `(algIVXInit, algIVYInit, algIVZInit)` on `1 ≤ i ≤ m - 3`, and if intermediate carries
`c_m2, c_m1, c_m, c_m_succ` satisfy the four central column equations at `m - 3, m - 2, m - 1, m`
together with `x'_{m-2} + c_m_succ = x_{m-2} + (if z_{m-3} + 1 ≤ δ_m then 0 else 1)`, then the
constructed `p₁, p₂, p₃` are base-`g` palindromes of exact lengths `2 * m`, `2 * m - 2`, and
`2 * m - 3` whose sum equals `n`. -/
theorem algIV_adjusted_sum_eq_of_carries {g n m x₁ y₁ z₁ : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hx1_le : x₁ ≤ 2) (hy1_pos : 1 ≤ y₁) (hy1_lt : y₁ < g)
    (hz1_pos : 1 ≤ z₁) (hz1_lt : z₁ < g) (hcol0 : (1 + y₁ + z₁) % g = digit g n 0)
    (hdl1 : digit g n (2 * m - 1) = 1) (hn_lt : n < g ^ (2 * m))
    (htop1 :
      (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) % g = digit g n (2 * m - 3))
    (htop2 :
      x₁ + (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) / g = digit g n (2 * m - 2))
    {x' y' z' : ℕ → ℕ}
    (hx'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → x' i < g)
    (hy'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → y' i < g)
    (hz'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g)
    (hx'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → x' i = algIVXInit g n m x₁ y₁ z₁ i)
    (hy'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → y' i = algIVYInit g n m x₁ y₁ z₁ i)
    (hz'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → z' i = algIVZInit g n m x₁ y₁ z₁ i)
    {c_m2 c_m1 c_m c_m_succ : ℕ}
    (hcol_m3 :
      algIVXInit g n m x₁ y₁ z₁ (m - 3) + y' (m - 2) + z' (m - 2) +
        algIVCInit g n m x₁ y₁ z₁ (m - 3) = digit g n (m - 3) + c_m2 * g)
    (hcol_m2 : x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2 = digit g n (m - 2) + c_m1 * g)
    (hcol_m1 : x' (m - 1) + y' (m - 1) + z' (m - 2) + c_m1 = digit g n (m - 1) + c_m * g)
    (hcol_m :
      x' (m - 1) + y' (m - 2) + algIVZInit g n m x₁ y₁ z₁ (m - 3) + c_m =
        digit g n m + c_m_succ * g)
    (hcarry_out :
      x' (m - 2) + c_m_succ = algIVXInit g n m x₁ y₁ z₁ (m - 2) +
        (if algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 ≤ digit g n m then 0 else 1)) :
    AlgIVAdjustedTarget g n m x' y' z' := by
  dsimp only [AlgIVAdjustedTarget]
  set p₁ := mkEvenPalindrome g m (fun k ↦ if k = 0 then 1 else x' k)
  set p₂ := mkEvenPalindrome g (m - 1) (fun k ↦ y' (k + 1))
  set p₃ := mkOddPalindrome g (m - 2) (fun k ↦ z' (k + 1))
  have hg0 : 0 < g := by omega
  have hfp1 : ∀ r < m, (if r = 0 then 1 else x' r) < g := fun r hr ↦ by
    split_ifs with h0
    · omega
    · exact hx'_lt r (by omega) (by omega)
  have hp1_mem : p₁ ∈ Nat.basePalindromesOfLength g (2 * m) :=
    mkEvenPalindrome_mem_basePalindromesOfLength (by omega) (by omega) (by simp) hfp1
  have hp2_mem : p₂ ∈ Nat.basePalindromesOfLength g (2 * m - 2) := by
    rw [show 2 * m - 2 = 2 * (m - 1) by omega]
    refine mkEvenPalindrome_mem_basePalindromesOfLength (by omega) (by omega) ?_
      (fun r hr ↦ hy'_lt (r + 1) (by omega) (by omega))
    rw [hy'_eq 1 le_rfl (by omega), algIVYInit_one]; exact hy1_pos
  have hp3_mem : p₃ ∈ Nat.basePalindromesOfLength g (2 * m - 3) := by
    rw [show 2 * m - 3 = 2 * (m - 2) + 1 by omega]
    refine mkOddPalindrome_mem_basePalindromesOfLength (by omega) ?_
      (fun r hr ↦ hz'_lt (r + 1) (by omega) (by omega))
    rw [hz'_eq 1 le_rfl (by omega), algIVZInit_one]; exact hz1_pos
  refine ⟨hp1_mem, hp2_mem, hp3_mem, ?_⟩
  have hdp1 := digit_mkEvenPalindrome (g := g) (m := m) hg0 hfp1
  have hdp2 := digit_mkEvenPalindrome (g := g) (m := m - 1) hg0 (f := fun k ↦ y' (k + 1))
    (fun r hr ↦ hy'_lt (r + 1) (by omega) (by omega))
  have hdp3 := digit_mkOddPalindrome (g := g) (m := m - 2) hg0 (f := fun k ↦ z' (k + 1))
    (fun r hr ↦ hz'_lt (r + 1) (by omega) (by omega))
  obtain ⟨hd_low, hc_m3⟩ := prefix_digits_and_carry (g := g) (n := n) (m := m)
    (x₁ := x₁) (y₁ := y₁) (z₁ := z₁) (k := m - 3)
    (by omega) hm (by omega) hy1_lt hz1_lt hcol0 (by omega)
    hx'_lt hy'_lt hz'_lt (fun i h1 h2 ↦ hx'_eq i h1 (by omega)) hy'_eq hz'_eq
  have htot_m3 : digit g p₁ (m - 3) + digit g p₂ (m - 3) + digit g p₃ (m - 3) +
      sumCarry3 g p₁ p₂ p₃ (m - 3) = digit g n (m - 3) + c_m2 * g := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (m - 3) (2 * m - 1 - (m - 3)) = m - 3 by omega, ite_eq_right_iff.mpr (by omega),
      hx'_eq (m - 3) (by omega) le_rfl, hdp2, ite_eq_left_iff.mpr (by omega),
      show min (m - 3) (2 * (m - 1) - 1 - (m - 3)) + 1 = m - 2 by omega,
      hdp3, ite_eq_left_iff.mpr (by omega),
      show min (m - 3) (2 * (m - 2) - (m - 3)) + 1 = m - 2 by omega, hc_m3, hcol_m3]
  have hd_m3 : digit g (p₁ + p₂ + p₃) (m - 3) = digit g n (m - 3) := by
    rw [digit_add3_eq hg0, htot_m3, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (digit_lt hg0 n (m - 3))]
  have hc_m2 : sumCarry3 g p₁ p₂ p₃ (m - 2) = c_m2 := by
    rw [show m - 2 = (m - 3) + 1 by omega, sumCarry3_succ hg0, htot_m3,
      Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 3)), Nat.zero_add]
  have htot_m2 : digit g p₁ (m - 2) + digit g p₂ (m - 2) + digit g p₃ (m - 2) +
      sumCarry3 g p₁ p₂ p₃ (m - 2) = digit g n (m - 2) + c_m1 * g := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (m - 2) (2 * m - 1 - (m - 2)) = m - 2 by omega, ite_eq_right_iff.mpr (by omega),
      hdp2, ite_eq_left_iff.mpr (by omega),
      show min (m - 2) (2 * (m - 1) - 1 - (m - 2)) + 1 = m - 1 by omega,
      hdp3, ite_eq_left_iff.mpr (by omega),
      show min (m - 2) (2 * (m - 2) - (m - 2)) + 1 = m - 1 by omega, hc_m2, hcol_m2]
  have hd_m2 : digit g (p₁ + p₂ + p₃) (m - 2) = digit g n (m - 2) := by
    rw [digit_add3_eq hg0, htot_m2, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (digit_lt hg0 n (m - 2))]
  have hc_m1 : sumCarry3 g p₁ p₂ p₃ (m - 1) = c_m1 := by
    rw [show m - 1 = (m - 2) + 1 by omega, sumCarry3_succ hg0, htot_m2,
      Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 2)), Nat.zero_add]
  have htot_m1 : digit g p₁ (m - 1) + digit g p₂ (m - 1) + digit g p₃ (m - 1) +
      sumCarry3 g p₁ p₂ p₃ (m - 1) = digit g n (m - 1) + c_m * g := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * m - 1 - (m - 1)) = m - 1 by omega, ite_eq_right_iff.mpr (by omega),
      hdp2, ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * (m - 1) - 1 - (m - 1)) + 1 = m - 1 by omega,
      hdp3, ite_eq_left_iff.mpr (by omega),
      show min (m - 1) (2 * (m - 2) - (m - 1)) + 1 = m - 2 by omega, hc_m1, hcol_m1]
  have hd_m1 : digit g (p₁ + p₂ + p₃) (m - 1) = digit g n (m - 1) := by
    rw [digit_add3_eq hg0, htot_m1, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (digit_lt hg0 n (m - 1))]
  have hc_m : sumCarry3 g p₁ p₂ p₃ m = c_m := by
    rw [show m = (m - 1) + 1 by omega, sumCarry3_succ hg0, htot_m1,
      Nat.add_mul_div_right _ _ hg0, Nat.div_eq_of_lt (digit_lt hg0 n (m - 1)), Nat.zero_add]
  have htot_m : digit g p₁ m + digit g p₂ m + digit g p₃ m + sumCarry3 g p₁ p₂ p₃ m =
      digit g n m + c_m_succ * g := by
    rw [hdp1, ite_eq_left_iff.mpr (by omega),
      show min m (2 * m - 1 - m) = m - 1 by omega, ite_eq_right_iff.mpr (by omega),
      hdp2, ite_eq_left_iff.mpr (by omega),
      show min m (2 * (m - 1) - 1 - m) + 1 = m - 2 by omega,
      hdp3, ite_eq_left_iff.mpr (by omega),
      show min m (2 * (m - 2) - m) + 1 = m - 3 by omega,
      hz'_eq (m - 3) (by omega) le_rfl, hc_m, hcol_m]
  have hd_m : digit g (p₁ + p₂ + p₃) m = digit g n m := by
    rw [digit_add3_eq hg0, htot_m, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (digit_lt hg0 n m)]
  have hc_m_succ : sumCarry3 g p₁ p₂ p₃ (m + 1) = c_m_succ := by
    rw [sumCarry3_succ hg0, htot_m, Nat.add_mul_div_right _ _ hg0,
      Nat.div_eq_of_lt (digit_lt hg0 n m), Nat.zero_add]
  have hupper := upper_digits_from_carry_m_add_one hg hm hz1_lt hdl1 hn_lt
    htop1 htop2 hx'_lt hy'_lt hz'_lt hx'_eq hy'_eq hz'_eq
    (by
      change x' (m - 2) + sumCarry3 g p₁ p₂ p₃ (m + 1) =
        algIVXInit g n m x₁ y₁ z₁ (m - 2) +
          (if algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 ≤ digit g n m then 0 else 1)
      rw [hc_m_succ]; exact hcarry_out)
  refine eq_of_forall_digit_eq (by omega : 2 ≤ g) fun j ↦ ?_
  rcases lt_or_ge j (m - 3) with hj1 | hj1
  · exact (hd_low j hj1).symm
  · rcases eq_or_lt_of_le hj1 with rfl | hj2
    · exact hd_m3.symm
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj2) with h_m2 | hj3
      · rw [← h_m2, show (m - 3).succ = m - 2 by omega]; exact hd_m2.symm
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj3) with h_m1 | hj4
        · rw [← h_m1, show (m - 3).succ.succ = m - 1 by omega]; exact hd_m1.symm
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj4) with h_m | hj5
          · rw [← h_m, show (m - 3).succ.succ.succ = m by omega]; exact hd_m.symm
          · exact (hupper j (by omega)).symm

/-- Quotient-residue form of the central adjustment propagation theorem for parameterized
Algorithm IV (`5 ≤ g`, `4 ≤ m`). -/
theorem algIV_adjusted_sum_eq {g n m x₁ y₁ z₁ : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hx1_le : x₁ ≤ 2) (hy1_pos : 1 ≤ y₁) (hy1_lt : y₁ < g)
    (hz1_pos : 1 ≤ z₁) (hz1_lt : z₁ < g) (hcol0 : (1 + y₁ + z₁) % g = digit g n 0)
    (hdl1 : digit g n (2 * m - 1) = 1) (hn_lt : n < g ^ (2 * m))
    (htop1 :
      (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) % g = digit g n (2 * m - 3))
    (htop2 :
      x₁ + (algIVXInit g n m x₁ y₁ z₁ 2 + y₁ +
        (if z₁ + 1 ≤ digit g n (2 * m - 4) then 0 else 1)) / g = digit g n (2 * m - 2))
    {x' y' z' : ℕ → ℕ}
    (hx'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → x' i < g)
    (hy'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → y' i < g)
    (hz'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g)
    (hx'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → x' i = algIVXInit g n m x₁ y₁ z₁ i)
    (hy'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → y' i = algIVYInit g n m x₁ y₁ z₁ i)
    (hz'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → z' i = algIVZInit g n m x₁ y₁ z₁ i)
    (hmod_m3 :
      (algIVXInit g n m x₁ y₁ z₁ (m - 3) + y' (m - 2) + z' (m - 2) +
        algIVCInit g n m x₁ y₁ z₁ (m - 3)) % g = digit g n (m - 3))
    (hmod_m2 :
      let c_m2 := (algIVXInit g n m x₁ y₁ z₁ (m - 3) + y' (m - 2) + z' (m - 2) +
        algIVCInit g n m x₁ y₁ z₁ (m - 3)) / g
      (x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2) % g = digit g n (m - 2))
    (hmod_m1 :
      let c_m2 := (algIVXInit g n m x₁ y₁ z₁ (m - 3) + y' (m - 2) + z' (m - 2) +
        algIVCInit g n m x₁ y₁ z₁ (m - 3)) / g
      let c_m1 := (x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2) / g
      (x' (m - 1) + y' (m - 1) + z' (m - 2) + c_m1) % g = digit g n (m - 1))
    (hmod_m :
      let c_m2 := (algIVXInit g n m x₁ y₁ z₁ (m - 3) + y' (m - 2) + z' (m - 2) +
        algIVCInit g n m x₁ y₁ z₁ (m - 3)) / g
      let c_m1 := (x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2) / g
      let c_m := (x' (m - 1) + y' (m - 1) + z' (m - 2) + c_m1) / g
      (x' (m - 1) + y' (m - 2) + algIVZInit g n m x₁ y₁ z₁ (m - 3) + c_m) % g = digit g n m)
    (hcarry_out :
      let c_m2 := (algIVXInit g n m x₁ y₁ z₁ (m - 3) + y' (m - 2) + z' (m - 2) +
        algIVCInit g n m x₁ y₁ z₁ (m - 3)) / g
      let c_m1 := (x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2) / g
      let c_m := (x' (m - 1) + y' (m - 1) + z' (m - 2) + c_m1) / g
      let c_m_succ := (x' (m - 1) + y' (m - 2) + algIVZInit g n m x₁ y₁ z₁ (m - 3) + c_m) / g
      x' (m - 2) + c_m_succ = algIVXInit g n m x₁ y₁ z₁ (m - 2) +
        (if algIVZInit g n m x₁ y₁ z₁ (m - 3) + 1 ≤ digit g n m then 0 else 1)) :
    AlgIVAdjustedTarget g n m x' y' z' := by
  dsimp only at hmod_m2 hmod_m1 hmod_m hcarry_out
  set S_m3 := algIVXInit g n m x₁ y₁ z₁ (m - 3) + y' (m - 2) + z' (m - 2) +
    algIVCInit g n m x₁ y₁ z₁ (m - 3)
  set S_m2 := x' (m - 2) + y' (m - 1) + z' (m - 1) + S_m3 / g
  set S_m1 := x' (m - 1) + y' (m - 1) + z' (m - 2) + S_m2 / g
  set S_m := x' (m - 1) + y' (m - 2) + algIVZInit g n m x₁ y₁ z₁ (m - 3) + S_m1 / g
  refine algIV_adjusted_sum_eq_of_carries hg hm hx1_le hy1_pos hy1_lt hz1_pos hz1_lt hcol0 hdl1
    hn_lt htop1 htop2 hx'_lt hy'_lt hz'_lt hx'_eq hy'_eq hz'_eq
    (c_m2 := S_m3 / g) (c_m1 := S_m2 / g) (c_m := S_m1 / g) (c_m_succ := S_m / g)
    ?_ ?_ ?_ ?_ hcarry_out
  · have h := (Nat.mod_add_div S_m3 g).symm; rw [hmod_m3, mul_comm] at h; exact h
  · have h := (Nat.mod_add_div S_m2 g).symm; rw [hmod_m2, mul_comm] at h; exact h
  · have h := (Nat.mod_add_div S_m1 g).symm; rw [hmod_m1, mul_comm] at h; exact h
  · have h := (Nat.mod_add_div S_m g).symm; rw [hmod_m, mul_comm] at h; exact h

/-- Canonical Type B specialization of `algIV_adjusted_sum_eq_of_carries` (`5 ≤ g`, `4 ≤ m`,
`(Nat.digits g n).length = 2 * m`). -/
theorem algIV_typeB_adjusted_sum_eq_of_carries {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m)
    {x' y' z' : ℕ → ℕ}
    (hx'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → x' i < g)
    (hy'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → y' i < g)
    (hz'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g)
    (hx'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → x' i = algIVX g n m i)
    (hy'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → y' i = algIVY g n m i)
    (hz'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → z' i = algIVZ g n m i)
    {c_m2 c_m1 c_m c_m_succ : ℕ}
    (hcol_m3 :
      algIVX g n m (m - 3) + y' (m - 2) + z' (m - 2) + algIVC g n m (m - 3) =
        digit g n (m - 3) + c_m2 * g)
    (hcol_m2 : x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2 = digit g n (m - 2) + c_m1 * g)
    (hcol_m1 : x' (m - 1) + y' (m - 1) + z' (m - 2) + c_m1 = digit g n (m - 1) + c_m * g)
    (hcol_m : x' (m - 1) + y' (m - 2) + algIVZ g n m (m - 3) + c_m = digit g n m + c_m_succ * g)
    (hcarry_out :
      x' (m - 2) + c_m_succ = algIVX g n m (m - 2) +
        (if algIVZ g n m (m - 3) + 1 ≤ digit g n m then 0 else 1)) :
    AlgIVAdjustedTarget g n m x' y' z' := by
  obtain ⟨hx1_le, hy1, hz1, hcol0, hdl1, hn_lt, _, _, _, htop1, htop2⟩ :=
    algIV_typeB_init_top hg hm hB hlen
  exact algIV_adjusted_sum_eq_of_carries hg hm hx1_le hy1.1 hy1.2 hz1.1 hz1.2 hcol0 hdl1 hn_lt
    htop1 htop2 hx'_lt hy'_lt hz'_lt hx'_eq hy'_eq hz'_eq hcol_m3 hcol_m2 hcol_m1 hcol_m
    hcarry_out

/-- Canonical Type B specialization of `algIV_adjusted_sum_eq` (`5 ≤ g`, `4 ≤ m`,
`(Nat.digits g n).length = 2 * m`). -/
theorem algIV_typeB_adjusted_sum_eq {g n m : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hB : (classifyType g n).isTypeB = true) (hlen : (Nat.digits g n).length = 2 * m)
    {x' y' z' : ℕ → ℕ}
    (hx'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → x' i < g)
    (hy'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → y' i < g)
    (hz'_lt : ∀ i, 1 ≤ i → i ≤ m - 1 → z' i < g)
    (hx'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → x' i = algIVX g n m i)
    (hy'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → y' i = algIVY g n m i)
    (hz'_eq : ∀ i, 1 ≤ i → i ≤ m - 3 → z' i = algIVZ g n m i)
    (hmod_m3 :
      (algIVX g n m (m - 3) + y' (m - 2) + z' (m - 2) + algIVC g n m (m - 3)) % g =
        digit g n (m - 3))
    (hmod_m2 :
      let c_m2 := (algIVX g n m (m - 3) + y' (m - 2) + z' (m - 2) + algIVC g n m (m - 3)) / g
      (x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2) % g = digit g n (m - 2))
    (hmod_m1 :
      let c_m2 := (algIVX g n m (m - 3) + y' (m - 2) + z' (m - 2) + algIVC g n m (m - 3)) / g
      let c_m1 := (x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2) / g
      (x' (m - 1) + y' (m - 1) + z' (m - 2) + c_m1) % g = digit g n (m - 1))
    (hmod_m :
      let c_m2 := (algIVX g n m (m - 3) + y' (m - 2) + z' (m - 2) + algIVC g n m (m - 3)) / g
      let c_m1 := (x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2) / g
      let c_m := (x' (m - 1) + y' (m - 1) + z' (m - 2) + c_m1) / g
      (x' (m - 1) + y' (m - 2) + algIVZ g n m (m - 3) + c_m) % g = digit g n m)
    (hcarry_out :
      let c_m2 := (algIVX g n m (m - 3) + y' (m - 2) + z' (m - 2) + algIVC g n m (m - 3)) / g
      let c_m1 := (x' (m - 2) + y' (m - 1) + z' (m - 1) + c_m2) / g
      let c_m := (x' (m - 1) + y' (m - 1) + z' (m - 2) + c_m1) / g
      let c_m_succ := (x' (m - 1) + y' (m - 2) + algIVZ g n m (m - 3) + c_m) / g
      x' (m - 2) + c_m_succ = algIVX g n m (m - 2) +
        (if algIVZ g n m (m - 3) + 1 ≤ digit g n m then 0 else 1)) :
    AlgIVAdjustedTarget g n m x' y' z' := by
  obtain ⟨hx1_le, hy1, hz1, hcol0, hdl1, hn_lt, _, _, _, htop1, htop2⟩ :=
    algIV_typeB_init_top hg hm hB hlen
  exact algIV_adjusted_sum_eq hg hm hx1_le hy1.1 hy1.2 hz1.1 hz1.2 hcol0 hdl1 hn_lt htop1 htop2
    hx'_lt hy'_lt hz'_lt hx'_eq hy'_eq hz'_eq hmod_m3 hmod_m2 hmod_m1 hmod_m hcarry_out

end Papers.arxiv_1602_06208
