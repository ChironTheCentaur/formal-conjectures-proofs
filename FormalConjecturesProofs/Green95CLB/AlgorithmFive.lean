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

public import FormalConjecturesProofs.Green95CLB.AlgorithmTwo
public import FormalConjecturesProofs.Green95CLB.AlgorithmFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm V: Special Numbers and Correctness

This module formalizes Algorithm V for special numbers with at least seven base-`g` digits
(`5 ≤ g`, `7 ≤ (Nat.digits g n).length`, `IsSpecialNumber g n`) and proves its main correctness
and three-palindrome representation theorems (`algV_correct`, `algV_isSumOfThreePalindromes`)
under standard Lean axioms.

The worked decimal example on the twenty-digit Fibonacci factorial constant (`algVExampleN`) and
witnesses for Section 3.4 proof remarks live in `AlgorithmFiveExamples`.

## Main declarations

* `Papers.arxiv_1602_06208.algVShift`, `Papers.arxiv_1602_06208.algVK`,
  `Papers.arxiv_1602_06208.algVShiftedN`: central shift unit `s = g ^ m + g ^ (m - 1)`, shift
  multiplier `k ∈ {1, 2}`, and normal shifted target `n' = n - k * s`.
* `Papers.arxiv_1602_06208.algVP1`, `Papers.arxiv_1602_06208.algVP2`,
  `Papers.arxiv_1602_06208.algVP3`: final three base-`g` palindromes produced by Algorithm V,
  dispatching between Algorithm II, canonical Type B Algorithm IV, and extended B.1-style
  Algorithm IV before adding `k * s` back to the central digits of `p₁'`.
* `Papers.arxiv_1602_06208.algV_correct`,
  `Papers.arxiv_1602_06208.algV_isSumOfThreePalindromes`: correctness of Algorithm V and
  three-palindrome representation for all special numbers with `7 ≤ (Nat.digits g n).length` in
  bases `5 ≤ g`.

## Source correspondence

* Section 3.4, Algorithm V (Case i and Case ii) and correctness for special numbers (`l ≥ 7`):
  `algVShift`, `algVK`, `algVShiftedN`, `algVP1`, `algVP2`, `algVP3`, `algV_correct`,
  `algV_isSumOfThreePalindromes`.

## Formalization Notes

Concrete witnesses for the two narrow proof remarks in Section 3.4 of `arXiv:1602.06208v2`
are formalized in `AlgorithmFiveExamples`.
-/

public section

namespace Papers.arxiv_1602_06208

/-! ### Shift Parameters and Final Palindromes of Algorithm V -/

/-- Central shift unit `s = g ^ m + g ^ (m - 1)` adding `1` to each of the two central digit
positions `m - 1` and `m` of a `2 * m`-digit base-`g` number. -/
def algVShift (g m : ℕ) : ℕ :=
  g ^ m + g ^ (m - 1)

/-- Definitional expansion of `algVShift`. -/
theorem algVShift_def (g m : ℕ) : algVShift g m = g ^ m + g ^ (m - 1) := by rfl

/-- Shift multiplier `k ∈ {1, 2}` in Algorithm V: `k = 1` if `n - s` already has both central
digits at `m - 1` and `m` nonzero (where `m = assocP1Len g n / 2`), and `k = 2` otherwise. -/
def algVK (g n : ℕ) : ℕ :=
  let m := assocP1Len g n / 2
  let n₁ := n - algVShift g m
  if digit g n₁ (m - 1) ≠ 0 ∧ digit g n₁ m ≠ 0 then 1 else 2

/-- Definitional expansion of `algVK`. -/
theorem algVK_def (g n : ℕ) :
    algVK g n =
      let m := assocP1Len g n / 2
      let n₁ := n - algVShift g m
      if digit g n₁ (m - 1) ≠ 0 ∧ digit g n₁ m ≠ 0 then 1 else 2 := by rfl

/-- Normal shifted target `n' = n - k * s` in Algorithm V, where `m = assocP1Len g n / 2`,
`s = algVShift g m`, and `k = algVK g n`. -/
def algVShiftedN (g n : ℕ) : ℕ :=
  n - algVK g n * algVShift g (assocP1Len g n / 2)

/-- Definitional expansion of `algVShiftedN`. -/
theorem algVShiftedN_def (g n : ℕ) :
    algVShiftedN g n = n - algVK g n * algVShift g (assocP1Len g n / 2) := by rfl

/-- First palindrome `p₁ = p₁' + k * s` produced by Algorithm V, obtained by decomposing
`n' = algVShiftedN g n` via Algorithm II (if `assocP1Len g n' = 2 * m` and `n'` is Type A),
canonical Type B Algorithm IV (if `assocP1Len g n' = 2 * m` and `n'` is Type B), or extended
B.1-style Algorithm IV (if `assocP1Len g n' = 2 * m - 1`), and adding `k * s` to the central
digits of `p₁'`. -/
def algVP1 (g n : ℕ) : ℕ :=
  let m := assocP1Len g n / 2
  let n' := algVShiftedN g n
  let p₁' :=
    if assocP1Len g n' = 2 * m then
      if (classifyType g n').isTypeA = true then algIIP1 g n' m else algIVP1 g n' m
    else
      let d := digit g n' (2 * m - 3)
      algIVP1Init g n' m 0 (d - 1) (modDigit g ((digit g n' 0 : ℤ) - (d : ℤ)))
  p₁' + algVK g n * algVShift g m

/-- Definitional expansion of `algVP1`. -/
theorem algVP1_def (g n : ℕ) :
    algVP1 g n =
      let m := assocP1Len g n / 2
      let n' := algVShiftedN g n
      let p₁' :=
        if assocP1Len g n' = 2 * m then
          if (classifyType g n').isTypeA = true then algIIP1 g n' m else algIVP1 g n' m
        else
          let d := digit g n' (2 * m - 3)
          algIVP1Init g n' m 0 (d - 1) (modDigit g ((digit g n' 0 : ℤ) - (d : ℤ)))
      p₁' + algVK g n * algVShift g m := by rfl

/-- Second palindrome `p₂` produced by Algorithm V on `n' = algVShiftedN g n`. -/
def algVP2 (g n : ℕ) : ℕ :=
  let m := assocP1Len g n / 2
  let n' := algVShiftedN g n
  if assocP1Len g n' = 2 * m then
    if (classifyType g n').isTypeA = true then algIIP2 g n' m else algIVP2 g n' m
  else
    let d := digit g n' (2 * m - 3)
    algIVP2Init g n' m 0 (d - 1) (modDigit g ((digit g n' 0 : ℤ) - (d : ℤ)))

/-- Definitional expansion of `algVP2`. -/
theorem algVP2_def (g n : ℕ) :
    algVP2 g n =
      let m := assocP1Len g n / 2
      let n' := algVShiftedN g n
      if assocP1Len g n' = 2 * m then
        if (classifyType g n').isTypeA = true then algIIP2 g n' m else algIVP2 g n' m
      else
        let d := digit g n' (2 * m - 3)
        algIVP2Init g n' m 0 (d - 1) (modDigit g ((digit g n' 0 : ℤ) - (d : ℤ))) := by rfl

/-- Third palindrome `p₃` produced by Algorithm V on `n' = algVShiftedN g n`. -/
def algVP3 (g n : ℕ) : ℕ :=
  let m := assocP1Len g n / 2
  let n' := algVShiftedN g n
  if assocP1Len g n' = 2 * m then
    if (classifyType g n').isTypeA = true then algIIP3 g n' m else algIVP3 g n' m
  else
    let d := digit g n' (2 * m - 3)
    algIVP3Init g n' m 0 (d - 1) (modDigit g ((digit g n' 0 : ℤ) - (d : ℤ)))

/-- Definitional expansion of `algVP3`. -/
theorem algVP3_def (g n : ℕ) :
    algVP3 g n =
      let m := assocP1Len g n / 2
      let n' := algVShiftedN g n
      if assocP1Len g n' = 2 * m then
        if (classifyType g n').isTypeA = true then algIIP3 g n' m else algIVP3 g n' m
      else
        let d := digit g n' (2 * m - 3)
        algIVP3Init g n' m 0 (d - 1) (modDigit g ((digit g n' 0 : ℤ) - (d : ℤ))) := by rfl

/-! ### Central-Digit Shift Arithmetic and Palindrome Central Addition -/

private lemma two_mul_algVShift_lt_pow {g m : ℕ} (hg : 5 ≤ g) (hm : 1 ≤ m) :
    2 * algVShift g m < g ^ (m + 1) := by
  have hm1 : g ^ m = g * g ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hm2 : g ^ (m + 1) = g * (g * g ^ (m - 1)) := by
    rw [pow_succ', hm1]
  have hP : 0 < g ^ (m - 1) := pow_pos (by omega) _
  have hquad : 2 * g + 2 < g * g := by nlinarith
  rw [algVShift_def, hm1, hm2]
  calc
    2 * (g * g ^ (m - 1) + g ^ (m - 1))
        = (2 * g + 2) * g ^ (m - 1) := by ring
    _ < (g * g) * g ^ (m - 1) := Nat.mul_lt_mul_of_pos_right hquad hP
    _ = g * (g * g ^ (m - 1)) := by ring

private lemma mul_pow_sub_one_decomp (g m x : ℕ) (hm : 1 ≤ m) :
    x = (x / g ^ (m + 1)) * g ^ (m + 1) + digit g x m * g ^ m +
      digit g x (m - 1) * g ^ (m - 1) + x % g ^ (m - 1) := by
  have h1 := (Nat.mod_add_div x (g ^ (m - 1))).symm
  set u := x / g ^ (m - 1)
  have h2 := (Nat.mod_add_div u g).symm
  have hu_div : u / g = x / g ^ m := by
    dsimp [u]
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hm]
  set v := x / g ^ m
  have h3 := (Nat.mod_add_div v g).symm
  have hv_div : v / g = x / g ^ (m + 1) := by
    dsimp [v]
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hm1 : g ^ (m - 1) * g = g ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  have hm2 : g ^ m * g = g ^ (m + 1) := (pow_succ g m).symm
  have hd_m1 : u % g = digit g x (m - 1) := by rw [digit_def]
  have hd_m : v % g = digit g x m := by rw [digit_def]
  calc
    x = x % g ^ (m - 1) + g ^ (m - 1) * u := h1
    _ = x % g ^ (m - 1) + g ^ (m - 1) * (digit g x (m - 1) + g * v) := by
      rw [h2, hd_m1, hu_div]
    _ = x % g ^ (m - 1) + g ^ (m - 1) *
        (digit g x (m - 1) + g * (digit g x m + g * (x / g ^ (m + 1)))) := by
      rw [h3, hd_m, hv_div]
    _ = (x / g ^ (m + 1)) * (g ^ (m - 1) * g * g) + digit g x m * (g ^ (m - 1) * g) +
        digit g x (m - 1) * g ^ (m - 1) + x % g ^ (m - 1) := by ring
    _ = (x / g ^ (m + 1)) * g ^ (m + 1) + digit g x m * g ^ m +
        digit g x (m - 1) * g ^ (m - 1) + x % g ^ (m - 1) := by rw [hm1, hm2]

private lemma mid_block_lt_pow_succ {g m A B R : ℕ} (hm : 1 ≤ m)
    (hA : A < g) (hB : B < g) (hR : R < g ^ (m - 1)) :
    A * g ^ m + B * g ^ (m - 1) + R < g ^ (m + 1) := by
  have hm1 : g * g ^ (m - 1) = g ^ m := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm]
  have hm2 : g * g ^ m = g ^ (m + 1) := by rw [mul_comm, ← pow_succ]
  have hBR : B * g ^ (m - 1) + R < g ^ m := by
    calc
      B * g ^ (m - 1) + R < B * g ^ (m - 1) + g ^ (m - 1) := Nat.add_lt_add_left hR _
      _ = (B + 1) * g ^ (m - 1) := by ring
      _ ≤ g * g ^ (m - 1) := Nat.mul_le_mul_right _ hB
      _ = g ^ m := hm1
  calc
    A * g ^ m + B * g ^ (m - 1) + R = A * g ^ m + (B * g ^ (m - 1) + R) := by ring
    _ < A * g ^ m + g ^ m := Nat.add_lt_add_left hBR _
    _ = (A + 1) * g ^ m := by ring
    _ ≤ g * g ^ m := Nat.mul_le_mul_right _ hA
    _ = g ^ (m + 1) := hm2

private lemma decomp_mid_digits {g m Q A B R : ℕ} (hg : 0 < g) (hm : 1 ≤ m)
    (hA : A < g) (hB : B < g) (hR : R < g ^ (m - 1)) :
    let x := Q * g ^ (m + 1) + A * g ^ m + B * g ^ (m - 1) + R
    x % g ^ (m - 1) = R ∧
      digit g x (m - 1) = B ∧
      digit g x m = A ∧
      x / g ^ (m + 1) = Q := by
  dsimp only
  set x := Q * g ^ (m + 1) + A * g ^ m + B * g ^ (m - 1) + R
  have hPm1 : 0 < g ^ (m - 1) := pow_pos hg _
  have hPm : 0 < g ^ m := pow_pos hg _
  have hPm1_succ : 0 < g ^ (m + 1) := pow_pos hg _
  have hm1 : g ^ m = g * g ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hm2 : g ^ (m + 1) = g * g ^ m := pow_succ' g m
  have hx_m1 : x = R + g ^ (m - 1) * (B + g * (A + g * Q)) := by
    dsimp [x]; rw [hm2, hm1]; ring
  have hmod_m1 : x % g ^ (m - 1) = R := by
    rw [hx_m1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]
  have hdiv_m1 : x / g ^ (m - 1) = B + g * (A + g * Q) := by
    rw [hx_m1, Nat.add_mul_div_left _ _ hPm1, Nat.div_eq_of_lt hR, Nat.zero_add]
  have hd_m1 : digit g x (m - 1) = B := by
    rw [digit_def, hdiv_m1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
  have hdiv_m : x / g ^ m = A + g * Q := by
    rw [← Nat.sub_add_cancel hm, pow_succ, ← Nat.div_div_eq_div_mul, hdiv_m1,
      Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hB, Nat.zero_add]
  have hd_m : digit g x m = A := by
    rw [digit_def, hdiv_m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  have hlt_succ : A * g ^ m + B * g ^ (m - 1) + R < g ^ (m + 1) :=
    mid_block_lt_pow_succ hm hA hB hR
  have hx_succ : x = (A * g ^ m + B * g ^ (m - 1) + R) + g ^ (m + 1) * Q := by dsimp [x]; ring
  have hdiv_succ : x / g ^ (m + 1) = Q := by
    rw [hx_succ, Nat.add_mul_div_left _ _ hPm1_succ, Nat.div_eq_of_lt hlt_succ, Nat.zero_add]
  exact ⟨hmod_m1, hd_m1, hd_m, hdiv_succ⟩

/-- Central-digit and borrow invariants of subtracting `k * (g ^ m + g ^ (m - 1))` (`k ∈ {1, 2}`)
from a number `n ≥ 2 * (g ^ m + g ^ (m - 1))` having at least one zero central digit. -/
private lemma algV_shift_central_digits {g n m : ℕ} (hg : 5 ≤ g) (hm : 2 ≤ m)
    (h2s : 2 * algVShift g m ≤ n)
    (hzero : digit g n (m - 1) = 0 ∨ digit g n m = 0) :
    let s := algVShift g m
    let n₁ := n - s
    let k := if digit g n₁ (m - 1) ≠ 0 ∧ digit g n₁ m ≠ 0 then 1 else 2
    let n' := n - k * s
    (k = 1 ∨ k = 2) ∧
      n = n' + k * s ∧
      (digit g n' (m - 1) ≠ 0 ∧ digit g n' m ≠ 0) ∧
      (k = 2 → digit g n' (m - 1) = g - 1 ∨ digit g n' (m - 1) = g - 2) ∧
      digit g n' 0 = digit g n 0 ∧
      (n' / g ^ (m + 1) = n / g ^ (m + 1) ∨ n' / g ^ (m + 1) + 1 = n / g ^ (m + 1)) := by
  dsimp only
  have hg0 : 0 < g := by omega
  have hm1 : 1 ≤ m := by omega
  set s := algVShift g m
  set q := n / g ^ (m + 1)
  set dm := digit g n m
  set dm1 := digit g n (m - 1)
  set r := n % g ^ (m - 1)
  have hdm_lt : dm < g := digit_lt hg0 n m
  have hdm1_lt : dm1 < g := digit_lt hg0 n (m - 1)
  have hr_lt : r < g ^ (m - 1) := Nat.mod_lt _ (pow_pos hg0 _)
  have hn_eq : n = q * g ^ (m + 1) + dm * g ^ m + dm1 * g ^ (m - 1) + r :=
    mul_pow_sub_one_decomp g m n hm1
  have hs_eq : s = g ^ m + g ^ (m - 1) := rfl
  have hpow_m : g ^ m = g * g ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
  have hpow_m1 : g ^ (m + 1) = g * g * g ^ (m - 1) := by
    rw [pow_succ', hpow_m, mul_assoc]
  have hT_ge : 2 * g + 2 ≤ q * (g * g) + dm * g + dm1 := by
    by_contra hlt
    have hle : q * (g * g) + dm * g + dm1 ≤ 2 * g + 1 := by omega
    have hn_lt : n < 2 * s := by
      calc
        n = (q * (g * g) + dm * g + dm1) * g ^ (m - 1) + r := by
          rw [hn_eq, hpow_m1, hpow_m]; ring
        _ < (q * (g * g) + dm * g + dm1) * g ^ (m - 1) + g ^ (m - 1) :=
          Nat.add_lt_add_left hr_lt _
        _ = (q * (g * g) + dm * g + dm1 + 1) * g ^ (m - 1) := by ring
        _ ≤ (2 * g + 2) * g ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * s := by rw [hs_eq, hpow_m]; ring
    omega
  have hd0_of_mod : ∀ x : ℕ, x % g ^ (m - 1) = r → digit g x 0 = digit g n 0 := by
    intro x hxr
    have hdvd : g ∣ g ^ (m - 1) := dvd_pow_self g (by omega : m - 1 ≠ 0)
    rw [digit_zero, digit_zero, ← Nat.mod_mod_of_dvd x hdvd, ← Nat.mod_mod_of_dvd n hdvd, hxr]
  -- Helper packaging the `k = 1` case once we exhibit `n = x₁ + s` with nonzero central digits.
  have finish_k1 : ∀ Q' A' B' : ℕ, A' < g → B' < g → A' ≠ 0 → B' ≠ 0 →
      (Q' = q ∨ Q' + 1 = q) →
      n = (Q' * g ^ (m + 1) + A' * g ^ m + B' * g ^ (m - 1) + r) + s →
      (let n₁ := n - s
       let k := if digit g n₁ (m - 1) ≠ 0 ∧ digit g n₁ m ≠ 0 then 1 else 2
       let n' := n - k * s
       (k = 1 ∨ k = 2) ∧ n = n' + k * s ∧ (digit g n' (m - 1) ≠ 0 ∧ digit g n' m ≠ 0) ∧
         (k = 2 → digit g n' (m - 1) = g - 1 ∨ digit g n' (m - 1) = g - 2) ∧
         digit g n' 0 = digit g n 0 ∧
         (n' / g ^ (m + 1) = q ∨ n' / g ^ (m + 1) + 1 = q)) := by
    intro Q' A' B' hA hB hAnz hBnz hQ hn1
    dsimp only
    set x₁ := Q' * g ^ (m + 1) + A' * g ^ m + B' * g ^ (m - 1) + r
    have hx1_eq : n - s = x₁ := by omega
    obtain ⟨hmod1, hdm1_1, hdm_1, hdiv1⟩ := decomp_mid_digits hg0 hm1 hA hB hr_lt
    rw [hx1_eq, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hdm1_1.symm ▸ hBnz, hdm_1.symm ▸ hAnz⟩ hnot]
    rw [Nat.one_mul, hx1_eq]
    exact ⟨Or.inl rfl, by omega, ⟨hdm1_1.symm ▸ hBnz, hdm_1.symm ▸ hAnz⟩,
      fun h12 ↦ absurd h12 (by decide), hd0_of_mod x₁ hmod1, hdiv1.symm ▸ hQ⟩
  rcases eq_or_ne dm1 0 with hdm1_0 | hdm1_ne0
  · -- `dm1 = 0`: split on `dm = 0`, `dm = 1`, `dm = 2`, or `3 ≤ dm`
    rcases lt_or_ge dm 2 with hdm_lt2 | hdm_ge2
    · rcases eq_or_ne dm 0 with hdm_eq0 | hdm_ne0
      · -- `(dm, dm1) = (0, 0)`: `q ≥ 1`, `n - s` has `(A', B') = (g - 2, g - 1)`
        have hq1 : 1 ≤ q := by
          by_contra hq0; simp [Nat.eq_zero_of_not_pos hq0, hdm_eq0, hdm1_0] at hT_ge
        refine finish_k1 (q - 1) (g - 2) (g - 1) (by omega) (by omega) (by omega) (by omega)
          (Or.inr (by omega)) ?_
        have hsub : q * (g * g) = (q - 1) * (g * g) + (g - 2) * g + (g - 1) + (g + 1) := by
          zify [hq1, (by omega : 2 ≤ g), (by omega : 1 ≤ g)]; ring
        calc
          n = (q * (g * g)) * g ^ (m - 1) + r := by
            rw [hn_eq, hdm_eq0, hdm1_0, hpow_m1]; ring
          _ = ((q - 1) * g ^ (m + 1) + (g - 2) * g ^ m + (g - 1) * g ^ (m - 1) + r) + s := by
            rw [hsub, hs_eq, hpow_m1, hpow_m]; ring
      · -- `(dm, dm1) = (1, 0)`: `q ≥ 1`, `n - s` has `(A', B') = (g - 1, g - 1)`
        have hdm_eq1 : dm = 1 := by omega
        have hq1 : 1 ≤ q := by
          by_contra hq0
          rw [Nat.eq_zero_of_not_pos hq0, hdm_eq1, hdm1_0] at hT_ge
          omega
        refine finish_k1 (q - 1) (g - 1) (g - 1) (by omega) (by omega) (by omega) (by omega)
          (Or.inr (by omega)) ?_
        have hsub : q * (g * g) + g = (q - 1) * (g * g) + (g - 1) * g + (g - 1) + (g + 1) := by
          zify [hq1, (by omega : 1 ≤ g)]; ring
        calc
          n = (q * (g * g) + g) * g ^ (m - 1) + r := by
            rw [hn_eq, hdm_eq1, hdm1_0, hpow_m1, hpow_m]; ring
          _ = ((q - 1) * g ^ (m + 1) + (g - 1) * g ^ m + (g - 1) * g ^ (m - 1) + r) + s := by
            rw [hsub, hs_eq, hpow_m1, hpow_m]; ring
    · rcases eq_or_ne dm 2 with hdm_eq2 | hdm_ne2
      · -- `(dm, dm1) = (2, 0)`: `n - s` has `A' = 0` (`k = 2`), `n - 2s` has `(g - 1, g - 2)`
        have hq1 : 1 ≤ q := by
          by_contra hq0
          rw [Nat.eq_zero_of_not_pos hq0, hdm_eq2, hdm1_0] at hT_ge
          omega
        set x₁ := q * g ^ (m + 1) + 0 * g ^ m + (g - 1) * g ^ (m - 1) + r
        have hn1 : n = x₁ + s := by
          have hsub : 2 * g = (g - 1) + (g + 1) := by omega
          dsimp [x₁]
          rw [hn_eq, hdm_eq2, hdm1_0, hs_eq, hpow_m]
          calc
            q * g ^ (m + 1) + 2 * (g * g ^ (m - 1)) + 0 * g ^ (m - 1) + r
                = q * g ^ (m + 1) + (2 * g) * g ^ (m - 1) + r := by ring
            _ = q * g ^ (m + 1) + ((g - 1) + (g + 1)) * g ^ (m - 1) + r := by rw [hsub]
            _ = q * g ^ (m + 1) + 0 * (g * g ^ (m - 1)) + (g - 1) * g ^ (m - 1) + r +
                (g * g ^ (m - 1) + g ^ (m - 1)) := by ring
        have hx1_eq : n - s = x₁ := by omega
        obtain ⟨_, _, hdm_1, _⟩ := decomp_mid_digits (Q := q) hg0 hm1 (by omega : 0 < g)
          (by omega : g - 1 < g) hr_lt
        set x₂ := (q - 1) * g ^ (m + 1) + (g - 1) * g ^ m + (g - 2) * g ^ (m - 1) + r
        have hn2 : n = x₂ + 2 * s := by
          have hsub : q * (g * g) + 2 * g =
              (q - 1) * (g * g) + (g - 1) * g + (g - 2) + 2 * (g + 1) := by
            zify [hq1, (by omega : 2 ≤ g), (by omega : 1 ≤ g)]; ring
          dsimp [x₂]
          calc
            n = (q * (g * g) + 2 * g) * g ^ (m - 1) + r := by
              rw [hn_eq, hdm_eq2, hdm1_0, hpow_m1, hpow_m]; ring
            _ = ((q - 1) * g ^ (m + 1) + (g - 1) * g ^ m + (g - 2) * g ^ (m - 1) + r) +
                2 * s := by
              rw [hsub, hs_eq, hpow_m1, hpow_m]; ring
        have hx2_eq : n - 2 * s = x₂ := by omega
        obtain ⟨hmod2, hdm1_2, hdm_2, hdiv2⟩ := decomp_mid_digits (Q := q - 1) hg0 hm1
          (by omega : g - 1 < g) (by omega : g - 2 < g) hr_lt
        rw [hx1_eq, ite_eq_right_iff.mpr fun h ↦ False.elim (h.2 hdm_1), hx2_eq]
        exact ⟨Or.inr rfl, hn2, ⟨by rw [hdm1_2]; omega, by rw [hdm_2]; omega⟩,
          fun _ ↦ Or.inr hdm1_2, hd0_of_mod x₂ hmod2, Or.inr (by rw [hdiv2]; omega)⟩
      · -- `3 ≤ dm`, `dm1 = 0`: `n - s` has `(A', B') = (dm - 2, g - 1)` without borrow from `q`
        have hdm_ge3 : 3 ≤ dm := by omega
        refine finish_k1 q (dm - 2) (g - 1) (by omega) (by omega) (by omega) (by omega)
          (Or.inl rfl) ?_
        have hsub : dm * g = (dm - 2) * g + (g - 1) + (g + 1) := by
          have hmul : (dm - 2) * g + 2 * g = dm * g := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          omega
        calc
          n = q * g ^ (m + 1) + (dm * g) * g ^ (m - 1) + r := by
            rw [hn_eq, hdm1_0, hpow_m]; ring
          _ = (q * g ^ (m + 1) + (dm - 2) * g ^ m + (g - 1) * g ^ (m - 1) + r) + s := by
            rw [hsub, hs_eq, hpow_m]; ring
  · -- `dm1 ≠ 0`, hence `dm = 0`: split on `dm1 = 1` or `2 ≤ dm1`
    have hdm_0 : dm = 0 := hzero.resolve_left hdm1_ne0
    rcases eq_or_ne dm1 1 with hdm1_1_eq | hdm1_ge2_ne
    · -- `(dm, dm1) = (0, 1)`: `n - s` has `B' = 0` (`k = 2`), `n - 2s` has `(g - 3, g - 1)`
      have hq1 : 1 ≤ q := by
        by_contra hq0
        rw [Nat.eq_zero_of_not_pos hq0, hdm_0, hdm1_1_eq] at hT_ge
        omega
      set x₁ := (q - 1) * g ^ (m + 1) + (g - 1) * g ^ m + 0 * g ^ (m - 1) + r
      have hn1 : n = x₁ + s := by
        have hsub : q * (g * g) + 1 = (q - 1) * (g * g) + (g - 1) * g + (g + 1) := by
          have h1 : (q - 1) * (g * g) + 1 * (g * g) = q * (g * g) := by
            rw [← add_mul, Nat.sub_add_cancel hq1]
          have h2 : (g - 1) * g + 1 * g = g * g := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          omega
        dsimp [x₁]
        calc
          n = (q * (g * g) + 1) * g ^ (m - 1) + r := by
            rw [hn_eq, hdm_0, hdm1_1_eq, hpow_m1]; ring
          _ = ((q - 1) * g ^ (m + 1) + (g - 1) * g ^ m + 0 * g ^ (m - 1) + r) + s := by
            rw [hsub, hs_eq, hpow_m1, hpow_m]; ring
      have hx1_eq : n - s = x₁ := by omega
      obtain ⟨_, hdm1_x1, _, _⟩ := decomp_mid_digits (Q := q - 1) hg0 hm1
        (by omega : g - 1 < g) (by omega : 0 < g) hr_lt
      set x₂ := (q - 1) * g ^ (m + 1) + (g - 3) * g ^ m + (g - 1) * g ^ (m - 1) + r
      have hn2 : n = x₂ + 2 * s := by
        have hsub : q * (g * g) + 1 =
            (q - 1) * (g * g) + (g - 3) * g + (g - 1) + 2 * (g + 1) := by
          have h1 : (q - 1) * (g * g) + 1 * (g * g) = q * (g * g) := by
            rw [← add_mul, Nat.sub_add_cancel hq1]
          have h2 : (g - 3) * g + 3 * g = g * g := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          omega
        dsimp [x₂]
        calc
          n = (q * (g * g) + 1) * g ^ (m - 1) + r := by
            rw [hn_eq, hdm_0, hdm1_1_eq, hpow_m1]; ring
          _ = ((q - 1) * g ^ (m + 1) + (g - 3) * g ^ m + (g - 1) * g ^ (m - 1) + r) +
              2 * s := by
            rw [hsub, hs_eq, hpow_m1, hpow_m]; ring
      have hx2_eq : n - 2 * s = x₂ := by omega
      obtain ⟨hmod2, hdm1_2, hdm_2, hdiv2⟩ := decomp_mid_digits (Q := q - 1) hg0 hm1
        (by omega : g - 3 < g) (by omega : g - 1 < g) hr_lt
      rw [hx1_eq, ite_eq_right_iff.mpr fun h ↦ False.elim (h.1 hdm1_x1), hx2_eq]
      exact ⟨Or.inr rfl, hn2, ⟨by rw [hdm1_2]; omega, by rw [hdm_2]; omega⟩,
        fun _ ↦ Or.inl hdm1_2, hd0_of_mod x₂ hmod2, Or.inr (by rw [hdiv2]; omega)⟩
    · -- `dm = 0`, `2 ≤ dm1`: `q ≥ 1`, `n - s` has `(A', B') = (g - 1, dm1 - 1)`
      have hdm1_ge2 : 2 ≤ dm1 := by omega
      have hq1 : 1 ≤ q := by
        by_contra hq0
        rw [Nat.eq_zero_of_not_pos hq0, hdm_0] at hT_ge
        omega
      refine finish_k1 (q - 1) (g - 1) (dm1 - 1) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) ?_
      have hsub : q * (g * g) + dm1 =
          (q - 1) * (g * g) + (g - 1) * g + (dm1 - 1) + (g + 1) := by
        have h1 : (q - 1) * (g * g) + 1 * (g * g) = q * (g * g) := by
          rw [← add_mul, Nat.sub_add_cancel hq1]
        have h2 : (g - 1) * g + 1 * g = g * g := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
        omega
      calc
        n = (q * (g * g) + dm1) * g ^ (m - 1) + r := by
          rw [hn_eq, hdm_0, hpow_m1]; ring
        _ = ((q - 1) * g ^ (m + 1) + (g - 1) * g ^ m + (dm1 - 1) * g ^ (m - 1) + r) + s := by
          rw [hsub, hs_eq, hpow_m1, hpow_m]; ring

/-- Positional digit formula for `p + k * algVShift g m` whenever adding `k` at the central
positions `m - 1` and `m` produces no carry (`digit g p (m - 1) + k < g` and
`digit g p m + k < g`). -/
theorem digit_add_mul_algVShift {g m p k : ℕ} (hg : 0 < g) (hm : 1 ≤ m)
    (hdm1 : digit g p (m - 1) + k < g) (hdm : digit g p m + k < g) (i : ℕ) :
    digit g (p + k * algVShift g m) i =
      if i = m - 1 ∨ i = m then digit g p i + k else digit g p i := by
  set Q := p / g ^ (m + 1)
  set A := digit g p m
  set B := digit g p (m - 1)
  set R := p % g ^ (m - 1)
  have hR_lt : R < g ^ (m - 1) := Nat.mod_lt _ (pow_pos hg _)
  have hp_eq : p = Q * g ^ (m + 1) + A * g ^ m + B * g ^ (m - 1) + R :=
    mul_pow_sub_one_decomp g m p hm
  set x := p + k * algVShift g m
  have hx_eq : x = Q * g ^ (m + 1) + (A + k) * g ^ m + (B + k) * g ^ (m - 1) + R := by
    dsimp [x]; rw [hp_eq, algVShift_def]; ring
  obtain ⟨hmod_x, hd_m1_x, hd_m_x, hdiv_x⟩ := decomp_mid_digits hg hm hdm hdm1 hR_lt
  rw [← hx_eq] at hmod_x hd_m1_x hd_m_x hdiv_x
  rcases lt_trichotomy i (m - 1) with hi_lt | rfl | hi_gt
  · rw [ite_eq_right_iff.mpr (by omega)]
    have hdvd : g ^ (i + 1) ∣ g ^ (m - 1) := pow_dvd_pow g (by omega)
    have hmod_eq : x % g ^ (i + 1) = p % g ^ (i + 1) := by
      rw [← Nat.mod_mod_of_dvd x hdvd, ← Nat.mod_mod_of_dvd p hdvd, hmod_x]
    rw [digit_def, digit_def, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
      ← pow_succ, hmod_eq]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h), hd_m1_x]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi_gt) with hi_m | hi_ge_succ
    · have him : i = m := by omega
      subst him
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), hd_m_x]
    · rw [ite_eq_right_iff.mpr (by omega)]
      have hi_add : i = (m + 1) + (i - (m + 1)) := by omega
      rw [digit_def, digit_def, hi_add, pow_add, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, hdiv_x]

/-- Adding `k * (g ^ m + g ^ (m - 1))` to a `2 * m`-digit base-`g` palindrome preserves exact
digit length `2 * m` and palindromicity whenever `digit g p (m - 1) + k < g` and
`digit g p m + k < g`. -/
private lemma add_mul_algVShift_mem_basePalindromesOfLength {g m p k : ℕ}
    (hg : 2 ≤ g) (hm : 2 ≤ m) (hp : p ∈ Nat.basePalindromesOfLength g (2 * m))
    (hdm1 : digit g p (m - 1) + k < g) (hdm : digit g p m + k < g) :
    p + k * algVShift g m ∈ Nat.basePalindromesOfLength g (2 * m) := by
  have hg0 : 0 < g := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hlo, hhi, hsym⟩ :=
    (Nat.mem_basePalindromesOfLength_iff_digits_symm hg (by omega)).mp hp
  rw [Nat.mem_basePalindromesOfLength_iff_digits_symm hg (by omega)]
  set x := p + k * algVShift g m
  refine ⟨le_trans hlo (Nat.le_add_right _ _), ?_, fun i hi ↦ ?_⟩
  · -- Upper bound `x < g ^ (2 * m)` via `x / g ^ (m + 1) = p / g ^ (m + 1)`
    have hx_eq : x = (p / g ^ (m + 1)) * g ^ (m + 1) + (digit g p m + k) * g ^ m +
        (digit g p (m - 1) + k) * g ^ (m - 1) + p % g ^ (m - 1) := by
      conv_lhs => dsimp [x]; rw [mul_pow_sub_one_decomp g m p hm1, algVShift_def]
      ring
    have hrem_lt : (digit g p m + k) * g ^ m + (digit g p (m - 1) + k) * g ^ (m - 1) +
        p % g ^ (m - 1) < g ^ (m + 1) :=
      mid_block_lt_pow_succ hm1 hdm hdm1 (Nat.mod_lt _ (pow_pos hg0 _))
    have hpow_split : g ^ (2 * m) = g ^ (2 * m - (m + 1)) * g ^ (m + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv_lt : p / g ^ (m + 1) < g ^ (2 * m - (m + 1)) :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hpow_split])
    calc
      x < (p / g ^ (m + 1)) * g ^ (m + 1) + g ^ (m + 1) := by
        rw [hx_eq, add_assoc, add_assoc]
        exact Nat.add_lt_add_left (by simpa [add_assoc] using hrem_lt) _
      _ = (p / g ^ (m + 1) + 1) * g ^ (m + 1) := by ring
      _ ≤ g ^ (2 * m - (m + 1)) * g ^ (m + 1) := Nat.mul_le_mul_right _ hdiv_lt
      _ = g ^ (2 * m) := hpow_split.symm
  · -- Symmetry `digit g x i = digit g x (2 * m - 1 - i)`
    rw [← digit_def, ← digit_def,
      digit_add_mul_algVShift hg0 hm1 hdm1 hdm i,
      digit_add_mul_algVShift hg0 hm1 hdm1 hdm (2 * m - 1 - i)]
    have hp_sym : digit g p i = digit g p (2 * m - 1 - i) := by
      rw [digit_def, digit_def]; exact hsym i hi
    by_cases hc : i = m - 1 ∨ i = m
    · have hc' : 2 * m - 1 - i = m - 1 ∨ 2 * m - 1 - i = m := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc' h), hp_sym]
    · have hc' : ¬ (2 * m - 1 - i = m - 1 ∨ 2 * m - 1 - i = m) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc'), hp_sym]

/-! ### Shifted Type Classification and Main Correctness of Algorithm V -/

private lemma quotient_shift_or_pred {P n n' δ : ℕ} (hP : 0 < P) (hn : n = n' + δ) (hδ : δ < P) :
    n' / P = n / P ∨ n' / P + 1 = n / P := by
  have h1 := (Nat.mod_add_div n' P).symm
  have hmod_lt : n' % P < P := Nat.mod_lt _ hP
  rcases lt_or_ge (n' % P + δ) P with hlt | hge
  · left
    have hdiv : n / P = n' / P := by
      have heq : n = (n' % P + δ) + P * (n' / P) := by linarith
      rw [heq, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact hdiv.symm
  · right
    have hlt2 : n' % P + δ - P < P := by omega
    have heq : n = (n' % P + δ - P) + P * (n' / P + 1) := by
      have hp1 : P * (n' / P + 1) = P * (n' / P) + P := by ring
      omega
    rw [heq, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlt2, Nat.zero_add]

/-- Top-digit classification when `n` has odd length `2 * m + 1` (`m ≥ 3`) and Type A.5 or A.6:
shifting by `k * s` (`0 < k * s < g ^ (m + 1)`) always yields a Type A integer `n'` with
`assocP1Len g n' = 2 * m`. -/
private lemma algV_odd_len_typeA {g n n' m δ : ℕ} (hg : 5 ≤ g) (hm : 3 ≤ m)
    (hl : (Nat.digits g n).length = 2 * m + 1)
    (htype : classifyType g n = .A5 ∨ classifyType g n = .A6)
    (hn_eq : n = n' + δ) (hδ_lt : δ < g ^ (m + 1)) (hd0 : digit g n' 0 = digit g n 0) :
    assocP1Len g n' = 2 * m ∧ (classifyType g n').isTypeA = true := by
  have hg0 : 0 < g := by omega
  have hg2 : 2 ≤ g := by omega
  have hl3 : 3 ≤ (Nat.digits g n).length := by omega
  have hspec := classifyType_spec hg hl3
  dsimp only at hspec
  obtain ⟨_, hn_lt⟩ := (Nat.length_digits_eq_iff hg2 (by omega)).mp hl
  have hdl1_n : digit g n (2 * m) = 1 ∧ digit g n (2 * m - 1) = 0 ∧
      digit g n (2 * m - 2) ≤ 3 ∧
      (digit g n (2 * m - 2) = 3 → modDigit g ((digit g n 0 : ℤ) - 3) ≠ 0) := by
    rcases htype with hc | hc
    · simp only [hc, hl, show 2 * m + 1 - 1 = 2 * m by omega,
        show 2 * m + 1 - 2 = 2 * m - 1 by omega,
        show 2 * m + 1 - 3 = 2 * m - 2 by omega] at hspec
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, fun h3 ↦ by simpa [h3] using hspec.2.2.2⟩
    · simp only [hc, hl, show 2 * m + 1 - 1 = 2 * m by omega,
        show 2 * m + 1 - 2 = 2 * m - 1 by omega,
        show 2 * m + 1 - 3 = 2 * m - 2 by omega] at hspec
      exact ⟨hspec.1, hspec.2.1, by omega, fun h3 ↦ absurd h3 (by omega)⟩
  obtain ⟨hd_2m, hd_2m1, hd_2m2_le, hd_2m2_three⟩ := hdl1_n
  -- Compute `n / g ^ (2 * m - 2) = g ^ 2 + digit g n (2 * m - 2)`
  set d := digit g n (2 * m - 2)
  have hQ_n : n / g ^ (2 * m - 2) = g ^ 2 + d := by
    have h1 := (Nat.mod_add_div (n / g ^ (2 * m - 2)) g).symm
    have hdiv1 : n / g ^ (2 * m - 2) / g = n / g ^ (2 * m - 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, show 2 * m - 2 + 1 = 2 * m - 1 by omega]
    have h2 := (Nat.mod_add_div (n / g ^ (2 * m - 1)) g).symm
    have hdiv2 : n / g ^ (2 * m - 1) / g = n / g ^ (2 * m) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
    have hdiv3_lt : n / g ^ (2 * m) < g :=
      Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    have hdiv3 : n / g ^ (2 * m) = 1 := by
      rw [digit_def, Nat.mod_eq_of_lt hdiv3_lt] at hd_2m; exact hd_2m
    have hm_2m1 : n / g ^ (2 * m - 1) % g = 0 := by rwa [← digit_def]
    have hm_2m2 : n / g ^ (2 * m - 2) % g = d := (digit_def g n _).symm
    rw [hdiv2, hdiv3, hm_2m1] at h2
    rw [hdiv1, h2, hm_2m2] at h1
    linarith [sq g]
  have hδ_top : δ < g ^ (2 * m - 2) :=
    lt_of_lt_of_le hδ_lt (Nat.pow_le_pow_right hg0 (by omega))
  have hQ_or := quotient_shift_or_pred (pow_pos hg0 (2 * m - 2)) hn_eq hδ_top
  rw [hQ_n] at hQ_or
  have finish_odd : ∀ d' ≤ 3, (d' = 3 → modDigit g ((digit g n 0 : ℤ) - 3) ≠ 0) →
      n' / g ^ (2 * m - 2) = g ^ 2 + d' →
      assocP1Len g n' = 2 * m ∧ (classifyType g n').isTypeA = true := by
    intro d' hd'_le hd'_three hQ'_eq
    have hn'_lo : g ^ (2 * m) ≤ n' := by
      have h1 : (g ^ 2 + d') * g ^ (2 * m - 2) ≤ n' := by
        rw [← hQ'_eq, mul_comm]; exact Nat.mul_div_le n' _
      calc
        g ^ (2 * m) = g ^ 2 * g ^ (2 * m - 2) := by
          rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
        _ ≤ (g ^ 2 + d') * g ^ (2 * m - 2) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        _ ≤ n' := h1
    have hn'_lt : n' < g ^ (2 * m + 1) := lt_of_le_of_lt (by omega : n' ≤ n) hn_lt
    have hl' : (Nat.digits g n').length = 2 * m + 1 :=
      (Nat.length_digits_eq_iff hg2 (by omega)).mpr
        ⟨by simpa [Nat.add_sub_cancel] using hn'_lo, hn'_lt⟩
    have hd'_2m2 : digit g n' (2 * m - 2) = d' := by
      rw [digit_def, hQ'_eq, sq, add_comm (g * g) d',
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv'_2m1 : n' / g ^ (2 * m - 1) = g := by
      rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul,
        hQ'_eq, sq, add_comm (g * g) d', Nat.add_mul_div_left _ _ hg0,
        Nat.div_eq_of_lt (by omega : d' < g), Nat.zero_add]
    have hd'_2m1 : digit g n' (2 * m - 1) = 0 := by
      rw [digit_def, hdiv'_2m1, Nat.mod_self]
    have hd'_2m : digit g n' (2 * m) = 1 := by
      rw [digit_def, show 2 * m = (2 * m - 1) + 1 by omega, pow_succ,
        ← Nat.div_div_eq_div_mul, hdiv'_2m1, Nat.div_self hg0, Nat.mod_eq_of_lt hg2]
    have hspec' := classifyType_spec hg (by omega : 3 ≤ (Nat.digits g n').length)
    dsimp only at hspec'
    rw [assocP1Len_def]
    cases hc' : classifyType g n'
    · simp only [hc', hl', show 2 * m + 1 - 2 = 2 * m - 1 by omega, hd'_2m1] at hspec'; omega
    · simp only [hc', hl', show 2 * m + 1 - 2 = 2 * m - 1 by omega, hd'_2m1] at hspec'; omega
    · simp only [hc', hl', show 2 * m + 1 - 1 = 2 * m by omega, hd'_2m] at hspec'; omega
    · simp only [hc', hl', show 2 * m + 1 - 1 = 2 * m by omega, hd'_2m] at hspec'; omega
    · exact ⟨by simp [hl'], by simp⟩
    · exact ⟨by simp [hl'], by simp⟩
    all_goals
      simp only [hc', hl', show 2 * m + 1 - 1 = 2 * m by omega,
        show 2 * m + 1 - 2 = 2 * m - 1 by omega,
        show 2 * m + 1 - 3 = 2 * m - 2 by omega,
        hd'_2m, hd'_2m1, hd'_2m2, hd0] at hspec'
      first
        | omega
        | (have h3 : d' = 3 := by omega
           subst h3
           exact absurd hspec'.2.2.2 (hd'_three rfl))
  rcases hQ_or with hQ_eq | hQ_pred
  · exact finish_odd d hd_2m2_le hd_2m2_three hQ_eq
  · rcases eq_or_ne d 0 with hd0_eq | hd_pos
    · -- `d = 0`: `n' / g ^ (2 * m - 2) = g ^ 2 - 1`, so `l' = 2 * m` and `dl2' = g - 1 ≥ 4 ≥ 3`
      have hg_sq25 : 25 ≤ g ^ 2 := by rw [sq]; exact Nat.mul_le_mul hg hg
      have hQ'_eq : n' / g ^ (2 * m - 2) = g ^ 2 - 1 := by
        rw [hd0_eq] at hQ_pred
        omega
      have hg_sq : g ≤ g ^ 2 - 1 := by
        have h5g : 5 * g ≤ g ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right g hg
        omega
      have hn'_lo : g ^ (2 * m - 1) ≤ n' := by
        have h1 : (g ^ 2 - 1) * g ^ (2 * m - 2) ≤ n' := by
          rw [← hQ'_eq, mul_comm]; exact Nat.mul_div_le n' _
        calc
          g ^ (2 * m - 1) = g * g ^ (2 * m - 2) := by
            rw [← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]
          _ ≤ (g ^ 2 - 1) * g ^ (2 * m - 2) := Nat.mul_le_mul_right _ hg_sq
          _ ≤ n' := h1
      have hn'_lt : n' < g ^ (2 * m) := by
        have h1 := (Nat.mod_add_div n' (g ^ (2 * m - 2))).symm
        have hmod_lt : n' % g ^ (2 * m - 2) < g ^ (2 * m - 2) :=
          Nat.mod_lt _ (pow_pos hg0 _)
        rw [hQ'_eq] at h1
        calc
          n' < g ^ (2 * m - 2) + g ^ (2 * m - 2) * (g ^ 2 - 1) := by linarith
          _ = g ^ (2 * m - 2) * ((g ^ 2 - 1) + 1) := by ring
          _ = g ^ (2 * m - 2) * g ^ 2 := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ g ^ 2)]
          _ = g ^ (2 * m) := by rw [← pow_add, show 2 * m - 2 + 2 = 2 * m by omega]
      have hl' : (Nat.digits g n').length = 2 * m :=
        (Nat.length_digits_eq_iff hg2 (by omega)).mpr ⟨hn'_lo, hn'_lt⟩
      have hd'_2m2 : digit g n' (2 * m - 2) = g - 1 := by
        have hgsq : g ^ 2 - 1 = (g - 1) + g * (g - 1) := by
          have hmul : g * (g - 1) + g * 1 = g ^ 2 := by
            rw [sq, ← mul_add, Nat.sub_add_cancel (by omega)]
          omega
        rw [digit_def, hQ'_eq, hgsq, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : g - 1 < g)]
      have hspec' := classifyType_spec hg (by omega : 3 ≤ (Nat.digits g n').length)
      dsimp only at hspec'
      rw [assocP1Len_def]
      cases hc' : classifyType g n'
      · exact ⟨by simp [hl'], by simp⟩
      · exact ⟨by simp [hl'], by simp⟩
      all_goals
        simp only [hc', hl', hd'_2m2] at hspec'
        omega
    · exact finish_odd (d - 1) (by omega) (fun h3 ↦ absurd h3 (by omega)) (by omega)

/-- Top-digit classification when `n` has even length `2 * m` (`m ≥ 4`) and `assocP1Len g n = 2 * m`
(`classifyType g n ∉ {.A5, .A6}`): shifting by `k * s` (`0 < k * s < g ^ (m + 1)`) preserves digit
length `2 * m`, and either `assocP1Len g n' = 2 * m` or `assocP1Len g n' = 2 * m - 1` with all
hypotheses of `algIV_b1_ext_correct`. -/
private lemma algV_even_len_cases {g n n' m δ : ℕ} (hg : 5 ≤ g) (hm : 4 ≤ m)
    (hl : (Nat.digits g n).length = 2 * m) (hL : assocP1Len g n = 2 * m)
    (hn_eq : n = n' + δ) (hδ_lt : δ < g ^ (m + 1)) (hd0 : digit g n' 0 = digit g n 0) :
    (Nat.digits g n').length = 2 * m ∧
      (assocP1Len g n' = 2 * m ∨
        (assocP1Len g n' = 2 * m - 1 ∧
          digit g n' (2 * m - 1) = 1 ∧
          digit g n' (2 * m - 2) = 0 ∧
          2 ≤ digit g n' (2 * m - 3) ∧
          digit g n' (2 * m - 3) ≤ 3 ∧
          modDigit g ((digit g n' 0 : ℤ) - (digit g n' (2 * m - 3) : ℤ)) ≠ 0)) := by
  have hg0 : 0 < g := by omega
  have hg2 : 2 ≤ g := by omega
  have hg_sq25 : 25 ≤ g ^ 2 := by rw [sq]; exact Nat.mul_le_mul hg hg
  obtain ⟨hn_lo, hn_lt⟩ := (Nat.length_digits_eq_iff hg2 (by omega)).mp hl
  have hnot_A56 : classifyType g n ≠ .A5 ∧ classifyType g n ≠ .A6 := by
    rw [assocP1Len_def] at hL
    cases hc : classifyType g n <;> simp_all <;> omega
  -- Decompose `Q_top := n / g ^ (2 * m - 3)` into its three base-`g` digits
  have hQ_decomp : ∀ x : ℕ, x < g ^ (2 * m) →
      x / g ^ (2 * m - 3) = digit g x (2 * m - 1) * g ^ 2 +
        digit g x (2 * m - 2) * g + digit g x (2 * m - 3) := by
    intro x hx_lt
    have h1 := (Nat.mod_add_div (x / g ^ (2 * m - 3)) g).symm
    have hdiv1 : x / g ^ (2 * m - 3) / g = x / g ^ (2 * m - 2) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, show 2 * m - 3 + 1 = 2 * m - 2 by omega]
    have h2 := (Nat.mod_add_div (x / g ^ (2 * m - 2)) g).symm
    have hdiv2 : x / g ^ (2 * m - 2) / g = x / g ^ (2 * m - 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, show 2 * m - 2 + 1 = 2 * m - 1 by omega]
    have hdiv3_lt : x / g ^ (2 * m - 1) < g :=
      Nat.div_lt_of_lt_mul (by rwa [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega])
    have hd1 : digit g x (2 * m - 1) = x / g ^ (2 * m - 1) := by
      rw [digit_def, Nat.mod_eq_of_lt hdiv3_lt]
    have hd2 : digit g x (2 * m - 2) = x / g ^ (2 * m - 2) % g := digit_def g x _
    have hd3 : digit g x (2 * m - 3) = x / g ^ (2 * m - 3) % g := digit_def g x _
    rw [hdiv2, ← hd1, ← hd2] at h2
    rw [hdiv1, h2, ← hd3] at h1
    linarith [sq g]
  have htop_10 : ∀ c ≤ 3, n / g ^ (2 * m - 3) ≤ g ^ 2 + c →
      digit g n (2 * m - 1) = 1 ∧ digit g n (2 * m - 2) = 0 := by
    intro c hc hle_c
    have hQ_eq := hQ_decomp n hn_lt
    have hd1_pos : 1 ≤ digit g n (2 * m - 1) := by
      simpa [hl] using digit_length_sub_one_pos hg2 (lt_of_lt_of_le (pow_pos hg0 _) hn_lo)
    have hd1_eq1 : digit g n (2 * m - 1) = 1 := by
      by_contra hne1
      have hmul : 2 * g ^ 2 ≤ digit g n (2 * m - 1) * g ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hd2_eq0 : digit g n (2 * m - 2) = 0 := by
      rw [hd1_eq1, one_mul] at hQ_eq
      by_contra hne0
      have hmul : 1 * g ≤ digit g n (2 * m - 2) * g :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    exact ⟨hd1_eq1, hd2_eq0⟩
  -- Prove `g ^ 2 + 3 ≤ n / g ^ (2 * m - 3)` since `n` is not of Type A.5 or A.6!
  have hQ_ge3 : g ^ 2 + 3 ≤ n / g ^ (2 * m - 3) := by
    by_contra hlt3
    obtain ⟨hd1_eq1, hd2_eq0⟩ := htop_10 2 (by decide) (by omega)
    have hQ_eq := hQ_decomp n hn_lt
    have hd3_le2 : digit g n (2 * m - 3) ≤ 2 := by
      rw [hd1_eq1, hd2_eq0] at hQ_eq; omega
    have hspec := classifyType_spec hg (by omega : 3 ≤ (Nat.digits g n).length)
    dsimp only at hspec
    cases hc : classifyType g n <;> first
      | exact hnot_A56.1 hc
      | exact hnot_A56.2 hc
      | (simp only [hc, hl, hd1_eq1, hd2_eq0, hd3_le2] at hspec; omega)
  -- Also if `n / g ^ (2 * m - 3) = g ^ 2 + 3`, then `modDigit g (d0 - 3) = 0`!
  have hQ_eq3_mod : n / g ^ (2 * m - 3) = g ^ 2 + 3 →
      modDigit g ((digit g n 0 : ℤ) - 3) = 0 := by
    intro hQ3
    obtain ⟨hd1_eq1, hd2_eq0⟩ := htop_10 3 (by decide) (by omega)
    have hQ_eq := hQ_decomp n hn_lt
    have hd3_eq3 : digit g n (2 * m - 3) = 3 := by
      rw [hQ3, hd1_eq1, hd2_eq0] at hQ_eq; omega
    have hspec := classifyType_spec hg (by omega : 3 ≤ (Nat.digits g n).length)
    dsimp only at hspec
    cases hc : classifyType g n <;> first
      | exact absurd hc hnot_A56.1
      | exact absurd hc hnot_A56.2
      | (simp only [hc, hl, hd1_eq1, hd2_eq0, hd3_eq3] at hspec; exact hspec.2.2.2)
      | (simp only [hc, hl, hd1_eq1, hd2_eq0, hd3_eq3] at hspec; omega)
  have hδ_top : δ < g ^ (2 * m - 3) :=
    lt_of_lt_of_le hδ_lt (Nat.pow_le_pow_right hg0 (by omega))
  have hQ_or := quotient_shift_or_pred (pow_pos hg0 (2 * m - 3)) hn_eq hδ_top
  have hQ'_ge2 : g ^ 2 + 2 ≤ n' / g ^ (2 * m - 3) := by omega
  have hn'_lo : g ^ (2 * m - 1) ≤ n' := by
    have h1 : (n' / g ^ (2 * m - 3)) * g ^ (2 * m - 3) ≤ n' := by
      rw [mul_comm]; exact Nat.mul_div_le n' _
    calc
      g ^ (2 * m - 1) = g ^ 2 * g ^ (2 * m - 3) := by
        rw [← pow_add, show 2 + (2 * m - 3) = 2 * m - 1 by omega]
      _ ≤ (n' / g ^ (2 * m - 3)) * g ^ (2 * m - 3) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n' := h1
  have hn'_lt : n' < g ^ (2 * m) := lt_of_le_of_lt (by omega : n' ≤ n) hn_lt
  have hl' : (Nat.digits g n').length = 2 * m :=
    (Nat.length_digits_eq_iff hg2 (by omega)).mpr ⟨hn'_lo, hn'_lt⟩
  refine ⟨hl', ?_⟩
  by_cases hL' : assocP1Len g n' = 2 * m
  · exact Or.inl hL'
  · right
    have hspec' := classifyType_spec hg (by omega : 3 ≤ (Nat.digits g n').length)
    dsimp only at hspec'
    have hQ'_eq := hQ_decomp n' hn'_lt
    rw [assocP1Len_def] at hL' ⊢
    cases hc' : classifyType g n'
    · exact absurd (by simp [hc', hl']) hL'
    · exact absurd (by simp [hc', hl']) hL'
    · exact absurd (by simp [hc', hl']) hL'
    · exact absurd (by simp [hc', hl']) hL'
    · -- `.A5`: `dl1' = 1`, `dl2' = 0`, `dl3' ≤ 3`, `modDigit g (d0' - dl3') ≠ 0`
      simp only [hc', hl'] at hspec'
      obtain ⟨h1, h2, h3, h4⟩ := hspec'
      have hd3_ge2 : 2 ≤ digit g n' (2 * m - 3) := by rw [h1, h2] at hQ'_eq; omega
      exact ⟨by simp [hl'], h1, h2, hd3_ge2, h3, h4⟩
    · -- `.A6`: impossible (`dl3' = 2`, `d0 = 2`, forcing `Q_top = g ^ 2 + 3` and `d0 = 3`)
      simp only [hc', hl'] at hspec'
      obtain ⟨h1, h2, h3, h4⟩ := hspec'
      have hd3_eq2 : digit g n' (2 * m - 3) = 2 := by rw [h1, h2] at hQ'_eq; omega
      have hQ'_val : n' / g ^ (2 * m - 3) = g ^ 2 + 2 := by rw [h1, h2, hd3_eq2] at hQ'_eq; omega
      have hmod_n := hQ_eq3_mod (by omega)
      rw [hd3_eq2, hd0] at h4
      obtain ⟨_, k1, hk1⟩ := (modDigit_eq_iff hg0).mp h4
      obtain ⟨_, k2, hk2⟩ := (modDigit_eq_iff hg0).mp hmod_n
      simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add] at hk1 hk2
      have hdvd1 : (g : ℤ) ∣ 1 := ⟨k1 - k2, by linarith⟩
      have hg_le1 : (g : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdvd1
      omega
    all_goals exact absurd (by simp [hc', hl']) hL'

/-- Main correctness theorem for Algorithm V (`5 ≤ g`, `7 ≤ (Nat.digits g n).length`,
`IsSpecialNumber g n`): `algVP1 g n` is a base-`g` palindrome of exact digit length
`assocP1Len g n`, `algVP2 g n` and `algVP3 g n` are positive base-`g` palindromes, and
`n = algVP1 g n + algVP2 g n + algVP3 g n`. -/
theorem algV_correct {g n : ℕ} (hg : 5 ≤ g) (hl : 7 ≤ (Nat.digits g n).length)
    (hspec_num : IsSpecialNumber g n) :
    algVP1 g n ∈ Nat.basePalindromesOfLength g (assocP1Len g n) ∧
      IsBaseGPalindrome g (algVP2 g n) ∧
      IsBaseGPalindrome g (algVP3 g n) ∧
      0 < algVP2 g n ∧
      0 < algVP3 g n ∧
      n = algVP1 g n + algVP2 g n + algVP3 g n := by
  have hg2 : 2 ≤ g := by omega
  obtain ⟨heven, hzero_raw⟩ := isSpecialNumber_iff.mp hspec_num
  set m := assocP1Len g n / 2
  have hL : assocP1Len g n = 2 * m := by obtain ⟨t, ht⟩ := heven; omega
  have hL_ge6 : 6 ≤ assocP1Len g n := by
    rw [assocP1Len_def]
    cases hc : classifyType g n <;> simp <;> omega
  have hm3 : 3 ≤ m := by omega
  have hzero : digit g n (m - 1) = 0 ∨ digit g n m = 0 := by simpa [m] using hzero_raw
  have h2s_lt : 2 * algVShift g m < g ^ (m + 1) := two_mul_algVShift_lt_pow hg (by omega)
  have hn_ge_pow : g ^ (2 * m - 1) ≤ n := by
    obtain ⟨hn_lo, _⟩ := (Nat.length_digits_eq_iff hg2 (by omega)).mp
      (rfl : (Nat.digits g n).length = _)
    have hle_len : 2 * m ≤ (Nat.digits g n).length := by
      rw [← hL, assocP1Len_def]
      cases hc : classifyType g n <;> simp
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn_lo
  have h2s_le : 2 * algVShift g m ≤ n := by
    have hpow_le : g ^ (m + 1) ≤ g ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨hk_or, hn_eq, ⟨hdm1', hdm'⟩, hk2_dm1, hd0_eq, _⟩ :=
    algV_shift_central_digits hg (by omega : 2 ≤ m) h2s_le hzero
  have hk_eq : algVK g n =
      (if digit g (n - algVShift g m) (m - 1) ≠ 0 ∧ digit g (n - algVShift g m) m ≠ 0
       then 1 else 2) := by rw [algVK_def]
  have hn'_eq : algVShiftedN g n = n - algVK g n * algVShift g m := by rw [algVShiftedN_def]
  set k := algVK g n
  set n' := algVShiftedN g n
  rw [← hk_eq] at hk_or hn_eq hdm1' hdm' hk2_dm1 hd0_eq
  rw [← hn'_eq] at hn_eq hdm1' hdm' hk2_dm1 hd0_eq
  have hks_lt : k * algVShift g m < g ^ (m + 1) := by
    rcases hk_or with hk1 | hk2
    · rw [hk1, Nat.one_mul]; exact lt_of_le_of_lt (by omega) h2s_lt
    · rw [hk2]; exact h2s_lt
  have finish_algII : assocP1Len g n' = 2 * m → (classifyType g n').isTypeA = true →
      algVP1 g n ∈ Nat.basePalindromesOfLength g (assocP1Len g n) ∧
        IsBaseGPalindrome g (algVP2 g n) ∧ IsBaseGPalindrome g (algVP3 g n) ∧
        0 < algVP2 g n ∧ 0 < algVP3 g n ∧ n = algVP1 g n + algVP2 g n + algVP3 g n := by
    intro hL' hA'
    obtain ⟨hp1', hp2, hp3, hsum', hc1, hc2⟩ := algII_correct hg hm3 hA' hL' hdm1'
    have hP1 : algVP1 g n = algIIP1 g n' m + k * algVShift g m := by
      rw [algVP1_def]; simp [m, n', k, hL', hA']
    have hP2 : algVP2 g n = algIIP2 g n' m := by rw [algVP2_def]; simp [m, n', hL', hA']
    have hP3 : algVP3 g n = algIIP3 g n' m := by rw [algVP3_def]; simp [m, n', hL', hA']
    have hp1_mem : algVP1 g n ∈ Nat.basePalindromesOfLength g (2 * m) := by
      rw [hP1]
      exact add_mul_algVShift_mem_basePalindromesOfLength hg2 (by omega) hp1'
        (by omega) (by omega)
    have hb2 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2 (by omega)).mp hp2).1
    have hb3 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2 (by omega)).mp hp3).1
    rw [hL, hP2, hP3]
    exact ⟨hp1_mem, isBaseGPalindrome_of_isBasePalindrome hb2,
      isBaseGPalindrome_of_isBasePalindrome hb3, hb2.pos, hb3.pos, by rw [hP1]; omega⟩
  have finish_algIV : ∀ p1' p2 p3 : ℕ, 4 ≤ m →
      algVP1 g n = p1' + k * algVShift g m → algVP2 g n = p2 → algVP3 g n = p3 →
      (p1' ∈ Nat.basePalindromesOfLength g (2 * m) ∧
        p2 ∈ Nat.basePalindromesOfLength g (2 * m - 2) ∧
        p3 ∈ Nat.basePalindromesOfLength g (2 * m - 3) ∧
        n' = p1' + p2 + p3 ∧
        digit g p1' (m - 1) = digit g p1' m ∧
        digit g p1' (m - 1) ≤ g - 2 ∧
        ((digit g n' (m - 1) = g - 1 ∨ digit g n' (m - 1) = g - 2) → digit g p1' (m - 1) ≤ 2)) →
      algVP1 g n ∈ Nat.basePalindromesOfLength g (assocP1Len g n) ∧
        IsBaseGPalindrome g (algVP2 g n) ∧ IsBaseGPalindrome g (algVP3 g n) ∧
        0 < algVP2 g n ∧ 0 < algVP3 g n ∧ n = algVP1 g n + algVP2 g n + algVP3 g n := by
    rintro p1' p2 p3 hm4 hP1 hP2 hP3 ⟨hp1', hp2, hp3, hsum', hceq, hcle, hc_k2⟩
    have hdm1_add_lt : digit g p1' (m - 1) + k < g := by
      rcases hk_or with hk1 | hk2
      · omega
      · have hle2 := hc_k2 (hk2_dm1 hk2); omega
    have hp1_mem : algVP1 g n ∈ Nat.basePalindromesOfLength g (2 * m) := by
      rw [hP1]
      exact add_mul_algVShift_mem_basePalindromesOfLength hg2 (by omega) hp1'
        hdm1_add_lt (by rw [← hceq]; exact hdm1_add_lt)
    have hb2 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2 (by omega)).mp hp2).1
    have hb3 := ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome hg2 (by omega)).mp hp3).1
    rw [hL, hP2, hP3]
    exact ⟨hp1_mem, isBaseGPalindrome_of_isBasePalindrome hb2,
      isBaseGPalindrome_of_isBasePalindrome hb3, hb2.pos, hb3.pos, by rw [hP1]; omega⟩
  by_cases hA56 : classifyType g n = .A5 ∨ classifyType g n = .A6
  · have hl_odd : (Nat.digits g n).length = 2 * m + 1 := by
      have hdef : assocP1Len g n = (Nat.digits g n).length - 1 := by
        rw [assocP1Len_def]
        rcases hA56 with hc | hc <;> simp [hc]
      omega
    obtain ⟨hL', hA'⟩ := algV_odd_len_typeA hg hm3 hl_odd hA56 hn_eq hks_lt hd0_eq
    exact finish_algII hL' hA'
  · have hl_even : (Nat.digits g n).length = 2 * m := by
      have hdef := assocP1Len_def g n
      cases hc : classifyType g n <;> first
        | exact absurd (Or.inl hc) hA56
        | exact absurd (Or.inr hc) hA56
        | (simp [hc] at hdef; omega)
    have hm4 : 4 ≤ m := by omega
    obtain ⟨hl', hcase⟩ := algV_even_len_cases hg hm4 hl_even hL hn_eq hks_lt hd0_eq
    rcases hcase with hL' | ⟨hL', hdl1', hdl2', hdl3_lo, hdl3_hi, hz1_ne⟩
    · by_cases hA' : (classifyType g n').isTypeA = true
      · exact finish_algII hL' hA'
      · have hB' : (classifyType g n').isTypeB = true := by
          rw [PalindromeType.isTypeB_eq_not_isTypeA]
          cases hb : (classifyType g n').isTypeA
          · rfl
          · exact absurd hb hA'
        exact finish_algIV _ _ _ hm4
          (by rw [algVP1_def]; simp [m, n', k, hL', hA'])
          (by rw [algVP2_def]; simp [m, n', hL', hA'])
          (by rw [algVP3_def]; simp [m, n', hL', hA'])
          (algIV_correct hg hm4 hB' hl' hdm1' hdm')
    · have hL'_ne : assocP1Len g n' ≠ 2 * m := by omega
      exact finish_algIV _ _ _ hm4
        (by rw [algVP1_def]; simp [m, n', k, hL'_ne])
        (by rw [algVP2_def]; simp [m, n', hL'_ne])
        (by rw [algVP3_def]; simp [m, n', hL'_ne])
        (algIV_b1_ext_correct hg hm4 hl' hdl1' hdl2' hdl3_lo hdl3_hi hz1_ne hdm1' hdm')

/-- Every special integer `n` with at least seven base-`g` digits in radix `5 ≤ g` is a sum of
three base-`g` palindromes via Algorithm V. -/
theorem algV_isSumOfThreePalindromes {g n : ℕ} (hg : 5 ≤ g) (hl : 7 ≤ (Nat.digits g n).length)
    (hspec_num : IsSpecialNumber g n) :
    IsSumOfThreePalindromes g n := by
  have hpos_len : 1 ≤ assocP1Len g n := by
    rw [assocP1Len_def]
    cases hc : classifyType g n <;> simp <;> omega
  obtain ⟨hp1, hp2, hp3, _, _, hsum⟩ := algV_correct hg hl hspec_num
  have hb1 :=
    ((Nat.mem_basePalindromesOfLength_iff_isBasePalindrome (by omega) hpos_len).mp hp1).1
  rw [isSumOfThreePalindromes_iff]
  exact ⟨algVP1 g n, algVP2 g n, algVP3 g n,
    isBaseGPalindrome_of_isBasePalindrome hb1, hp2, hp3, hsum⟩

end Papers.arxiv_1602_06208
