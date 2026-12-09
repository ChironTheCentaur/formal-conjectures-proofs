module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Factorization
public import FormalConjecturesProofs.Green95CLB.TauCetiBitField

import FormalConjecturesProofs.Green95CLB.TauCetiDigits

/-!
# Base-`b` Carries, Kummer's Digit-Sum Formula, and Radix Array Lenses

This module develops the arithmetic of positional addition carries in an arbitrary radix `b`,
proves the unconditional base-`b` digit-sum identity and three-way characterization of carry-free
addition, deduces Kummer's closed-form digit-sum theorem for prime valuations of binomial
coefficients, and constructs fixed-width radix-`b` array read/write lenses generalizing binary
bit-fields (`FormalConjecturesProofs.Green95CLB.TauCetiBitField`).

## Main declarations

* `Nat.radixCarry`: total number of positional carries when adding `m` and `n` in base `b`.
* `Nat.sub_one_mul_radixCarry_add_sum_digits_add`: universal base-`b` digit-sum identity
  `(b - 1) * radixCarry b m n + (digits b (m + n)).sum = (digits b m).sum + (digits b n).sum`.
* `Nat.sum_digits_add_le`: subadditivity of base-`b` digit sums for all `b, m, n : ℕ`.
* `Nat.IsCarryFree`: predicate asserting `2 ≤ b` and `radixCarry b m n = 0`.
* `Nat.isCarryFree_tfae`: three-way equivalence between carry-free addition, digit-sum additivity,
  and pointwise non-overflowing base-`b` digits.
* `Nat.factorization_choose_add_eq_radixCarry`,
  `Nat.sub_one_mul_factorization_choose_eq_sum_digits_sub`,
  `Nat.Prime.not_dvd_choose_iff_isCarryFree`: Kummer's carry and digit-sum formulas for
  `v_p(choose n k)`.
* `Nat.radixField`, `Nat.setRadixField`: fixed-width radix-`b` digit-block read and point-update
  operators satisfying all four array-lens axioms (`radixField_setRadixField`,
  `setRadixField_radixField`, `setRadixField_setRadixField_same`, `setRadixField_comm`) and
  specializing unconditionally at `b = 2` to `Nat.bitField` and `Nat.setBitField`.
* `Nat.radixFieldEquiv`: explicit bijection `Fin (b ^ (w * k)) ≃ (Fin k → Fin (b ^ w))` for
  `0 < b`.
-/

public section

namespace Nat

open Finset

/-! ### Base-`b` Carry Counts and the Exact Digit-Sum Law -/

/-- Total number of positional carries occurring when `m` and `n` are added in radix `b` (`0` for
degenerate bases `b < 2`). -/
def radixCarry (b m n : ℕ) : ℕ :=
  if 2 ≤ b then
    #{i ∈ Ico 1 (Nat.log b (m + n) + 2) | b ^ i ≤ m % b ^ i + n % b ^ i}
  else
    0

/-- Definitional expansion of `Nat.radixCarry`. -/
theorem radixCarry_def (b m n : ℕ) :
    radixCarry b m n =
      if 2 ≤ b then
        #{i ∈ Ico 1 (Nat.log b (m + n) + 2) | b ^ i ≤ m % b ^ i + n % b ^ i}
      else
        0 := by
  rfl

/-- Positional carry count vanishes for degenerate bases `b < 2`. -/
@[simp, grind =]
theorem radixCarry_of_lt_two {b : ℕ} (hb : b < 2) (m n : ℕ) : radixCarry b m n = 0 := by
  rw [radixCarry_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb)]

/-- Positional carry count in degenerate radix `0` is `0`. -/
@[grind =]
theorem radixCarry_zero_base (m n : ℕ) : radixCarry 0 m n = 0 :=
  radixCarry_of_lt_two (by decide) m n

/-- Positional carry count in unary radix `1` is `0`. -/
@[grind =]
theorem radixCarry_one_base (m n : ℕ) : radixCarry 1 m n = 0 :=
  radixCarry_of_lt_two (by decide) m n

/-- Evaluation of `Nat.radixCarry` for valid radices `2 ≤ b`. -/
theorem radixCarry_of_two_le {b : ℕ} (hb : 2 ≤ b) (m n : ℕ) :
    radixCarry b m n = #{i ∈ Ico 1 (Nat.log b (m + n) + 2) | b ^ i ≤ m % b ^ i + n % b ^ i} := by
  rw [radixCarry_def, ite_eq_left_iff.mpr fun h ↦ absurd hb h]

/-- Positional carry counts in base `b` are symmetric in `m` and `n`. -/
theorem radixCarry_comm (b m n : ℕ) : radixCarry b m n = radixCarry b n m := by
  by_cases hb : 2 ≤ b
  · rw [radixCarry_of_two_le hb, radixCarry_of_two_le hb, Nat.add_comm m n]
    congr 1
    ext i
    simp only [mem_filter, mem_Ico, Nat.add_comm (m % b ^ i)]
  · simp [Nat.lt_of_not_ge hb]

/-- Adding `0` on the left produces zero carries in every base `b`. -/
@[simp, grind =]
theorem radixCarry_zero_left (b n : ℕ) : radixCarry b 0 n = 0 := by
  by_cases hb : 2 ≤ b
  · rw [radixCarry_of_two_le hb, card_eq_zero, filter_eq_empty_iff]
    intro i _
    have hpos : 0 < b ^ i := pow_pos (by omega) i
    rw [Nat.zero_mod, Nat.zero_add, not_le]
    exact mod_lt n hpos
  · exact radixCarry_of_lt_two (Nat.lt_of_not_ge hb) 0 n

/-- Adding `0` on the right produces zero carries in every base `b`. -/
@[simp, grind =]
theorem radixCarry_zero_right (b m : ℕ) : radixCarry b m 0 = 0 := by
  rw [radixCarry_comm, radixCarry_zero_left]

/-- For `2 ≤ b`, the carry window stabilizes at every upper bound `B > Nat.log b (m + n)`. -/
theorem radixCarry_eq_card_Ico {b m n B : ℕ} (hb : 2 ≤ b) (hB : Nat.log b (m + n) < B) :
    radixCarry b m n = #{i ∈ Ico 1 B | b ^ i ≤ m % b ^ i + n % b ^ i} := by
  have hno {i : ℕ} (hi : Nat.log b (m + n) < i) : ¬ b ^ i ≤ m % b ^ i + n % b ^ i :=
    not_le.mpr ((Nat.add_le_add (mod_le m _) (mod_le n _)).trans_lt
      (Nat.lt_pow_of_log_lt hb hi))
  rw [radixCarry_of_two_le hb]
  congr 1
  ext i
  simp only [mem_filter, mem_Ico]
  refine ⟨fun ⟨⟨h1, _⟩, hc⟩ ↦ ⟨⟨h1, ?_⟩, hc⟩, fun ⟨⟨h1, _⟩, hc⟩ ↦ ⟨⟨h1, ?_⟩, hc⟩⟩
  · exact not_le.mp fun hge ↦ hno (hB.trans_le hge) hc
  · exact not_le.mp fun hge ↦ hno (by omega) hc

/-- Fixed-range floor-quotient sum identity: for `2 ≤ b` and `m + n < b ^ f`, summing
`(m + n) / b ^ (i + 1)` over `i < f` equals the sum of the individual floor quotients plus
`radixCarry b m n`. -/
theorem sum_div_pow_succ_add {b m n f : ℕ} (hb : 2 ≤ b) (hf : m + n < b ^ f) :
    ∑ i ∈ range f, (m + n) / b ^ (i + 1) =
      ∑ i ∈ range f, m / b ^ (i + 1) + ∑ i ∈ range f, n / b ^ (i + 1) + radixCarry b m n := by
  have hB : Nat.log b (m + n) < f + 1 := by
    rcases eq_or_ne (m + n) 0 with h0 | h0
    · simp [h0]
    · exact Nat.lt_succ_of_lt (log_lt_of_lt_pow h0 hf)
  rw [radixCarry_eq_card_Ico hb hB]
  have hstep : ∀ i ∈ range f, (m + n) / b ^ (i + 1) =
      m / b ^ (i + 1) + n / b ^ (i + 1) +
        if b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1) then 1 else 0 := by
    intro i _
    exact Nat.add_div (pow_pos (by omega) (i + 1))
  rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib]
  congr 1
  rw [← Ico_zero_eq_range,
    Finset.sum_Ico_add' (fun j ↦ if b ^ j ≤ m % b ^ j + n % b ^ j then 1 else 0) 0 f 1]
  simp [Finset.sum_boole]

/-- Universal base-`b` digit-sum law: for every radix `b : ℕ` (with no primality or `2 ≤ b`
restriction) and all `m, n : ℕ`,
`(b - 1) * radixCarry b m n + (digits b (m + n)).sum = (digits b m).sum + (digits b n).sum`. -/
theorem sub_one_mul_radixCarry_add_sum_digits_add (b m n : ℕ) :
    (b - 1) * radixCarry b m n + (digits b (m + n)).sum =
      (digits b m).sum + (digits b n).sum := by
  rcases b with _ | _ | b'
  · rcases m with _ | m <;> rcases n with _ | n
    · simp
    · simp
    · simp
    · rw [radixCarry_zero_base, Nat.mul_zero, Nat.zero_add,
        show m + 1 + (n + 1) = (m + n + 1) + 1 by omega]
      simp [digits_zero_succ]
      omega
  · simp
  · set b := b' + 2
    have hb : 2 ≤ b := by omega
    set f := Nat.log b (m + n) + 1
    have hmn : m + n < b ^ f := lt_pow_succ_log_self (by omega) (m + n)
    have hm : m < b ^ f := Nat.lt_of_le_of_lt (Nat.le_add_right m n) hmn
    have hn : n < b ^ f := Nat.lt_of_le_of_lt (Nat.le_add_left n m) hmn
    have hq := congrArg ((b - 1) * ·) (sum_div_pow_succ_add hb hmn)
    rw [Nat.mul_add, Nat.mul_add,
      sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits hmn,
      sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits hm,
      sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits hn] at hq
    have hsmn : (digits b (m + n)).sum ≤ m + n := digit_sum_le b (m + n)
    have hsm : (digits b m).sum ≤ m := digit_sum_le b m
    have hsn : (digits b n).sum ≤ n := digit_sum_le b n
    omega

/-- Base-`b` digit sums are subadditive for all `b, m, n : ℕ`. -/
theorem sum_digits_add_le (b m n : ℕ) :
    (digits b (m + n)).sum ≤ (digits b m).sum + (digits b n).sum := by
  have h := sub_one_mul_radixCarry_add_sum_digits_add b m n
  omega

/-! ### Carry-Free Addition and Kummer's Binomial Valuation Theorem -/

/-- The pair `(m, n)` is carry-free in base `b` if `2 ≤ b` and adding `m + n` in base `b`
produces zero positional carries. -/
def IsCarryFree (b m n : ℕ) : Prop :=
  2 ≤ b ∧ radixCarry b m n = 0

/-- Definitional expansion of `Nat.IsCarryFree`. -/
theorem isCarryFree_def (b m n : ℕ) :
    IsCarryFree b m n = (2 ≤ b ∧ radixCarry b m n = 0) := by
  rfl

/-- Logical equivalence characterizing `Nat.IsCarryFree`:
`IsCarryFree b m n ↔ 2 ≤ b ∧ radixCarry b m n = 0`. -/
@[simp, grind =]
theorem isCarryFree_iff {b m n : ℕ} :
    IsCarryFree b m n ↔ 2 ≤ b ∧ radixCarry b m n = 0 := by
  rfl

/-- Decidability of carry-free addition in base `b`. -/
instance instDecidableIsCarryFree (b m n : ℕ) : Decidable (IsCarryFree b m n) :=
  inferInstanceAs (Decidable (2 ≤ b ∧ radixCarry b m n = 0))

/-- Symmetry of carry-free addition in `m` and `n`. -/
theorem isCarryFree_comm {b m n : ℕ} : IsCarryFree b m n ↔ IsCarryFree b n m := by
  rw [isCarryFree_iff, isCarryFree_iff, radixCarry_comm]

/-- Symmetric direction of `Nat.IsCarryFree`. -/
theorem IsCarryFree.symm {b m n : ℕ} (h : IsCarryFree b m n) : IsCarryFree b n m :=
  isCarryFree_comm.mp h

/-- Adding `0` on the left is carry-free in base `b` if and only if `2 ≤ b`. -/
theorem isCarryFree_zero_left {b : ℕ} (n : ℕ) : IsCarryFree b 0 n ↔ 2 ≤ b := by
  simp

/-- Adding `0` on the right is carry-free in base `b` if and only if `2 ≤ b`. -/
theorem isCarryFree_zero_right {b : ℕ} (m : ℕ) : IsCarryFree b m 0 ↔ 2 ≤ b := by
  simp

/-- Non-vacuity witness: positive natural numbers `12` and `34` add without carries in base `10`. -/
theorem exists_pos_isCarryFree : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ IsCarryFree 10 m n :=
  ⟨12, 34, by decide, by decide, by decide⟩

/-- Non-tautology witness: positive natural numbers `5` and `6` produce a carry in base `10`. -/
theorem exists_pos_not_isCarryFree : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ¬ IsCarryFree 10 m n :=
  ⟨5, 6, by decide, by decide, by decide⟩

private lemma mod_pow_eq_sum_digits_slice (b x k : ℕ) :
    x % b ^ k = ∑ i ∈ range k, (x / b ^ i % b) * b ^ i := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    have h1 : x % b ^ (k + 1) = x % b ^ k + b ^ k * (x % b ^ (k + 1) / b ^ k) := by
      conv_lhs => rw [← mod_add_div (x % b ^ (k + 1)) (b ^ k)]
      rw [mod_mod_of_dvd x (pow_dvd_pow b (Nat.le_succ k))]
    have h2 : x % b ^ (k + 1) / b ^ k = x / b ^ k % b := by
      rw [pow_succ, mod_mul_right_div_self]
    rw [h1, h2, Nat.mul_comm (b ^ k)]

/-- For `2 ≤ b`, carry-free addition is equivalent to exact additivity of base-`b` digit sums. -/
theorem isCarryFree_iff_sum_digits_add_eq {b m n : ℕ} (hb : 2 ≤ b) :
    IsCarryFree b m n ↔ (digits b (m + n)).sum = (digits b m).sum + (digits b n).sum := by
  have hid := sub_one_mul_radixCarry_add_sum_digits_add b m n
  rw [isCarryFree_iff, and_iff_right hb]
  constructor
  · intro hc
    rw [hc, Nat.mul_zero, Nat.zero_add] at hid
    exact hid
  · intro hs
    have hmul : (b - 1) * radixCarry b m n = 0 := by omega
    rcases Nat.mul_eq_zero.mp hmul with hb1 | hc
    · omega
    · exact hc

/-- For `2 ≤ b`, carry-free addition is equivalent to pointwise non-overflow of all base-`b`
digit positions. -/
theorem isCarryFree_iff_forall_digit_add_lt {b m n : ℕ} (hb : 2 ≤ b) :
    IsCarryFree b m n ↔ ∀ i : ℕ, m / b ^ i % b + n / b ^ i % b < b := by
  rw [isCarryFree_iff, and_iff_right hb, radixCarry_of_two_le hb, card_eq_zero,
    filter_eq_empty_iff]
  constructor
  · intro hno i
    by_contra hge
    have hge' : b ≤ m / b ^ i % b + n / b ^ i % b := not_lt.mp hge
    have hxm : (m / b ^ i % b) * b ^ i ≤ m % b ^ (i + 1) := by
      rw [mod_pow_eq_sum_digits_slice b m (i + 1), sum_range_succ]
      exact Nat.le_add_left _ _
    have hxn : (n / b ^ i % b) * b ^ i ≤ n % b ^ (i + 1) := by
      rw [mod_pow_eq_sum_digits_slice b n (i + 1), sum_range_succ]
      exact Nat.le_add_left _ _
    have hcarry : b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1) := by
      calc
        b ^ (i + 1) = b * b ^ i := pow_succ'
        _ ≤ (m / b ^ i % b + n / b ^ i % b) * b ^ i := Nat.mul_le_mul_right (b ^ i) hge'
        _ = (m / b ^ i % b) * b ^ i + (n / b ^ i % b) * b ^ i := Nat.add_mul _ _ _
        _ ≤ m % b ^ (i + 1) + n % b ^ (i + 1) := Nat.add_le_add hxm hxn
    have hle_mn : b ^ (i + 1) ≤ m + n :=
      hcarry.trans (Nat.add_le_add (mod_le m _) (mod_le n _))
    have hilog : i + 1 ≤ Nat.log b (m + n) := le_log_of_pow_le (by omega) hle_mn
    have hmem : i + 1 ∈ Ico 1 (Nat.log b (m + n) + 2) := mem_Ico.mpr ⟨by omega, by omega⟩
    exact hno hmem hcarry
  · intro hdig k hk hcarry
    have hsum : m % b ^ k + n % b ^ k ≤ b ^ k - 1 := by
      rw [mod_pow_eq_sum_digits_slice b m k, mod_pow_eq_sum_digits_slice b n k,
        ← sum_add_distrib, ← geom_sum_mul_of_one_le (by omega : 1 ≤ b) k, Finset.sum_mul]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← Nat.add_mul, Nat.mul_comm (b ^ i)]
      exact Nat.mul_le_mul_right (b ^ i) (Nat.le_sub_one_of_lt (hdig i))
    have hpos : 0 < b ^ k := pow_pos (by omega) k
    have hle := hcarry.trans hsum
    omega

/-- Three-way characterization of carry-free addition in base `b ≥ 2`: vanishing carry count,
additivity of base-`b` digit sums, and pointwise digit sums strictly below `b`. -/
theorem isCarryFree_tfae {b m n : ℕ} (hb : 2 ≤ b) :
    List.TFAE
      [IsCarryFree b m n,
       (digits b (m + n)).sum = (digits b m).sum + (digits b n).sum,
       ∀ i : ℕ, m / b ^ i % b + n / b ^ i % b < b] := by
  tfae_have 1 ↔ 2 := isCarryFree_iff_sum_digits_add_eq hb
  tfae_have 1 ↔ 3 := isCarryFree_iff_forall_digit_add_lt hb
  tfae_finish

/-- Kummer's carry theorem in terms of `radixCarry`: for prime `p`, the `p`-adic valuation of
`(m + n).choose m` equals `radixCarry p m n`. -/
theorem factorization_choose_add_eq_radixCarry {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    ((m + n).choose m).factorization p = radixCarry p m n := by
  rw [radixCarry_of_two_le hp.two_le]
  have hlog : Nat.log p (n + m) < Nat.log p (m + n) + 2 := by
    rw [Nat.add_comm n m]
    omega
  simpa only [Nat.add_comm n m] using factorization_choose' hp hlog

/-- For prime `p` and `k ≤ n`, the `p`-adic valuation of `n.choose k` equals
`radixCarry p k (n - k)`. -/
theorem factorization_choose_eq_radixCarry {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    (n.choose k).factorization p = radixCarry p k (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hkn]
  exact factorization_choose_add_eq_radixCarry hp k (n - k)

/-- Kummer's digit-sum identity (additive form): for prime `p` and all `m, n : ℕ`,
`(p - 1) * ((m + n).choose m).factorization p + (digits p (m + n)).sum =
(digits p m).sum + (digits p n).sum`. -/
theorem sub_one_mul_factorization_choose_add_add_sum_digits {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    (p - 1) * ((m + n).choose m).factorization p + (digits p (m + n)).sum =
      (digits p m).sum + (digits p n).sum := by
  rw [factorization_choose_add_eq_radixCarry hp]
  exact sub_one_mul_radixCarry_add_sum_digits_add p m n

/-- Kummer's closed-form digit-sum formula: for prime `p` and `k ≤ n`,
`(p - 1) * (n.choose k).factorization p =
(digits p k).sum + (digits p (n - k)).sum - (digits p n).sum`. -/
theorem sub_one_mul_factorization_choose_eq_sum_digits_sub {p n k : ℕ} (hp : p.Prime)
    (hkn : k ≤ n) :
    (p - 1) * (n.choose k).factorization p =
      (digits p k).sum + (digits p (n - k)).sum - (digits p n).sum := by
  have h := sub_one_mul_factorization_choose_add_add_sum_digits hp k (n - k)
  rw [Nat.add_sub_of_le hkn] at h
  omega

/-- For prime `p` and `k ≤ n`, `p` does not divide `n.choose k` if and only if `(k, n - k)` is
carry-free in base `p`. -/
theorem Prime.not_dvd_choose_iff_isCarryFree {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    ¬ p ∣ n.choose k ↔ IsCarryFree p k (n - k) := by
  have hne : n.choose k ≠ 0 := (choose_pos hkn).ne'
  have hf0 : (n.choose k).factorization p = 0 ↔ ¬ p ∣ n.choose k := by
    rw [Nat.factorization_eq_zero_iff]
    simp [hp, hne]
  rw [isCarryFree_iff, and_iff_right hp.two_le, ← factorization_choose_eq_radixCarry hp hkn, hf0]

/-! ### Fixed-Width Radix-`b` Digit Fields and Array Lenses -/

/-- The `i`-th width-`w` radix-`b` digit block of a packed natural number `M`. -/
def radixField (b w M i : ℕ) : ℕ :=
  M / b ^ (w * i) % b ^ w

/-- Definitional expansion of `Nat.radixField`. -/
theorem radixField_def (b w M i : ℕ) :
    radixField b w M i = M / b ^ (w * i) % b ^ w := by
  rfl

/-- Point-update operator replacing the `i`-th width-`w` radix-`b` field of `M` by `v` when
`v < b ^ w`, and leaving `M` unchanged when `v ≥ b ^ w`. -/
def setRadixField (b w M i v : ℕ) : ℕ :=
  if v < b ^ w then M - radixField b w M i * b ^ (w * i) + v * b ^ (w * i) else M

/-- Definitional expansion of `Nat.setRadixField`. -/
theorem setRadixField_def (b w M i v : ℕ) :
    setRadixField b w M i v =
      if v < b ^ w then M - radixField b w M i * b ^ (w * i) + v * b ^ (w * i) else M := by
  rfl

/-- Every width-`w` radix-`b` field of `0` is `0`. -/
@[simp, grind =]
theorem radixField_zero (b w i : ℕ) : radixField b w 0 i = 0 := by
  simp [radixField_def]

/-- Updating field `i` with an out-of-range value `¬ v < b ^ w` leaves `M` unchanged. -/
@[simp]
theorem setRadixField_of_not_lt {b w M i v : ℕ} (hv : ¬ v < b ^ w) :
    setRadixField b w M i v = M := by
  rw [setRadixField_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv]

/-- Whenever `0 < b`, every width-`w` radix-`b` field lies strictly below `b ^ w`. -/
theorem radixField_lt {b : ℕ} (hb : 0 < b) (w M i : ℕ) :
    radixField b w M i < b ^ w :=
  mod_lt _ (pow_pos hb w)

/-- Unconditional three-slice radix decomposition of `M` around its `i`-th width-`w` field. -/
theorem eq_mod_add_radixField_mul_add_div_mul (b w M i : ℕ) :
    M = M % b ^ (w * i) + radixField b w M i * b ^ (w * i) +
      M / b ^ (w * (i + 1)) * b ^ (w * (i + 1)) := by
  set P := b ^ (w * i)
  set W := b ^ w
  have hPW : b ^ (w * (i + 1)) = P * W := by rw [Nat.mul_add, Nat.mul_one, pow_add]
  rw [radixField_def, hPW, ← Nat.div_div_eq_div_mul]
  have h1 : M = M % P + P * (M / P) := (mod_add_div M P).symm
  have h2 : M / P = M / P % W + W * (M / P / W) := (mod_add_div (M / P) W).symm
  calc
    M = M % P + P * (M / P) := h1
    _ = M % P + P * (M / P % W + W * (M / P / W)) := by rw [← h2]
    _ = M % P + M / P % W * P + M / P / W * (P * W) := by ring

/-- Three-slice expansion of `setRadixField b w M i v` whenever `v < b ^ w`. -/
theorem setRadixField_eq_mod_add_mul_add_div_mul {b w M i v : ℕ} (hv : v < b ^ w) :
    setRadixField b w M i v =
      M % b ^ (w * i) + v * b ^ (w * i) + M / b ^ (w * (i + 1)) * b ^ (w * (i + 1)) := by
  rw [setRadixField_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
  have hsub :
      M - radixField b w M i * b ^ (w * i) =
        M % b ^ (w * i) + M / b ^ (w * (i + 1)) * b ^ (w * (i + 1)) := by
    conv_lhs => enter [1]; rw [eq_mod_add_radixField_mul_add_div_mul b w M i]
    rw [Nat.add_right_comm (M % b ^ (w * i)), Nat.add_sub_cancel]
  rw [hsub]
  ring

private lemma low_add_mul_lt_next_pow {b w M i x : ℕ} (hb : 0 < b) (hx : x < b ^ w) :
    M % b ^ (w * i) + x * b ^ (w * i) < b ^ (w * (i + 1)) := by
  have hP : 0 < b ^ (w * i) := pow_pos hb (w * i)
  have hmod : M % b ^ (w * i) < b ^ (w * i) := mod_lt M hP
  have hx1 : x + 1 ≤ b ^ w := hx
  calc
    M % b ^ (w * i) + x * b ^ (w * i)
        < b ^ (w * i) + x * b ^ (w * i) := Nat.add_lt_add_right hmod _
    _ = (x + 1) * b ^ (w * i) := by ring
    _ ≤ b ^ w * b ^ (w * i) := Nat.mul_le_mul_right _ hx1
    _ = b ^ (w * (i + 1)) := by rw [← pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private lemma setRadixField_div_pow_eq {b w M i v K : ℕ} (hb : 0 < b) (hiK : i < K) :
    setRadixField b w M i v / b ^ (w * K) = M / b ^ (w * K) := by
  by_cases hv : v < b ^ w
  · have hM' := setRadixField_eq_mod_add_mul_add_div_mul (M := M) (i := i) hv
    have hlt_v : M % b ^ (w * i) + v * b ^ (w * i) < b ^ (w * (i + 1)) :=
      low_add_mul_lt_next_pow hb hv
    have hPW_pos : 0 < b ^ (w * (i + 1)) := pow_pos hb _
    have hdiv_M' : setRadixField b w M i v / b ^ (w * (i + 1)) = M / b ^ (w * (i + 1)) := by
      rw [hM', mul_comm (M / b ^ (w * (i + 1))), add_mul_div_left _ _ hPW_pos,
        div_eq_of_lt hlt_v, zero_add]
    have hle : w * (i + 1) ≤ w * K := Nat.mul_le_mul_left w hiK
    have hpow : b ^ (w * K) = b ^ (w * (i + 1)) * b ^ (w * K - w * (i + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_M']
  · rw [setRadixField_of_not_lt hv]

/-- **Get–Put lens law:** reading field `j` after updating field `i` with `v` returns `v` if
`i = j` and `v < b ^ w`, and returns the original field `j` otherwise. -/
@[simp]
theorem radixField_setRadixField {b : ℕ} (hb : 0 < b) (w M i v j : ℕ) :
    radixField b w (setRadixField b w M i v) j =
      if i = j ∧ v < b ^ w then v else radixField b w M j := by
  by_cases hv : v < b ^ w
  · by_cases hij : i = j
    · subst hij
      simp only [and_self, hv, ↓reduceIte]
      have hM' := setRadixField_eq_mod_add_mul_add_div_mul (M := M) (i := i) hv
      set P := b ^ (w * i)
      set W := b ^ w
      have hP : 0 < P := pow_pos hb (w * i)
      have hPW : b ^ (w * (i + 1)) = P * W := by rw [Nat.mul_add, Nat.mul_one, pow_add]
      have hdiv : setRadixField b w M i v / P = v + M / (P * W) * W := by
        rw [hM', hPW]
        have hrw : M % P + v * P + M / (P * W) * (P * W) =
            M % P + P * (v + M / (P * W) * W) := by ring
        rw [hrw, add_mul_div_left _ _ hP, div_eq_of_lt (mod_lt M hP), zero_add]
      rw [radixField_def, hdiv, add_mul_mod_self_right, mod_eq_of_lt hv]
    · simp only [hij, false_and, ↓reduceIte]
      rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
      · rw [radixField_def, radixField_def, setRadixField_div_pow_eq hb hij_lt]
      · have hle : w * (j + 1) ≤ w * i := Nat.mul_le_mul_left w hij_gt
        have hdvd1 : b ^ (w * (j + 1)) ∣ b ^ (w * i) := pow_dvd_pow b hle
        have hdvd2 : b ^ (w * (j + 1)) ∣ b ^ (w * (i + 1)) :=
          pow_dvd_pow b (hle.trans (Nat.mul_le_mul_left w (Nat.le_succ i)))
        obtain ⟨c1, hc1⟩ := hdvd1
        obtain ⟨c2, hc2⟩ := hdvd2
        have hmod_eq : setRadixField b w M i v % b ^ (w * (j + 1)) = M % b ^ (w * (j + 1)) := by
          have hM' := setRadixField_eq_mod_add_mul_add_div_mul (M := M) (i := i) hv
          have h1 : setRadixField b w M i v % b ^ (w * (j + 1)) =
              (M % b ^ (w * i)) % b ^ (w * (j + 1)) := by
            rw [hM', hc1, hc2]
            have hrw : M % (b ^ (w * (j + 1)) * c1) + v * (b ^ (w * (j + 1)) * c1) +
                M / (b ^ (w * (j + 1)) * c2) * (b ^ (w * (j + 1)) * c2) =
                M % (b ^ (w * (j + 1)) * c1) +
                  b ^ (w * (j + 1)) *
                    (v * c1 + M / (b ^ (w * (j + 1)) * c2) * c2) := by ring
            rw [hrw, add_mul_mod_self_left]
          rw [h1, mod_mod_of_dvd M ⟨c1, hc1⟩]
        have hJW : b ^ (w * (j + 1)) = b ^ (w * j) * b ^ w := by
          rw [Nat.mul_add, Nat.mul_one, pow_add]
        rw [radixField_def, radixField_def, ← mod_mul_right_div_self, ← mod_mul_right_div_self,
          ← hJW, hmod_eq]
  · simp [hv]

/-- **Put–Get lens law:** writing back the existing `i`-th radix-`b` field leaves `M` unchanged. -/
@[simp]
theorem setRadixField_radixField {b : ℕ} (hb : 0 < b) (w M i : ℕ) :
    setRadixField b w M i (radixField b w M i) = M := by
  rw [setRadixField_eq_mod_add_mul_add_div_mul (radixField_lt hb w M i),
    ← eq_mod_add_radixField_mul_add_div_mul b w M i]

private lemma eq_of_div_pow_eq_of_radixField_eq {b : ℕ} (hb : 0 < b) (w : ℕ) :
    ∀ K {X Y : ℕ}, X / b ^ (w * K) = Y / b ^ (w * K) →
      (∀ j < K, radixField b w X j = radixField b w Y j) → X = Y
  | 0, X, Y, hdiv, _ => by simpa using hdiv
  | K + 1, X, Y, hdiv, hfld => by
    have hdivK : X / b ^ (w * K) = Y / b ^ (w * K) := by
      have hPW : b ^ (w * (K + 1)) = b ^ (w * K) * b ^ w := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
      have hX := (mod_add_div (X / b ^ (w * K)) (b ^ w)).symm
      have hY := (mod_add_div (Y / b ^ (w * K)) (b ^ w)).symm
      rw [Nat.div_div_eq_div_mul, ← hPW] at hX hY
      have hfK : X / b ^ (w * K) % b ^ w = Y / b ^ (w * K) % b ^ w := hfld K (Nat.lt_succ_self K)
      rw [hX, hY, hfK, hdiv]
    exact eq_of_div_pow_eq_of_radixField_eq hb w K hdivK fun j hj ↦ hfld j (Nat.lt_succ_of_lt hj)

/-- **Put–Put lens law:** overwriting field `i` twice with a valid second value `v₂ < b ^ w`
discards the first write. -/
theorem setRadixField_setRadixField_same {b w M i v₁ v₂ : ℕ} (hb : 0 < b) (hv₂ : v₂ < b ^ w) :
    setRadixField b w (setRadixField b w M i v₁) i v₂ = setRadixField b w M i v₂ := by
  refine eq_of_div_pow_eq_of_radixField_eq hb w (i + 1) ?_ fun j _ ↦ ?_
  · rw [setRadixField_div_pow_eq hb (Nat.lt_succ_self i),
      setRadixField_div_pow_eq hb (Nat.lt_succ_self i),
      setRadixField_div_pow_eq hb (Nat.lt_succ_self i)]
  · simp only [radixField_setRadixField hb]
    by_cases hij : i = j
    · simp [hij, hv₂]
    · simp [hij]

/-- **Write commutativity lens law:** point updates at distinct field indices `i ≠ j` commute. -/
theorem setRadixField_comm {b w M i j v₁ v₂ : ℕ} (hb : 0 < b) (hij : i ≠ j) :
    setRadixField b w (setRadixField b w M i v₁) j v₂ =
      setRadixField b w (setRadixField b w M j v₂) i v₁ := by
  set K := max i j + 1
  have hiK : i < K := Nat.lt_succ_of_le (le_max_left i j)
  have hjK : j < K := Nat.lt_succ_of_le (le_max_right i j)
  refine eq_of_div_pow_eq_of_radixField_eq hb w K ?_ fun l _ ↦ ?_
  · rw [setRadixField_div_pow_eq hb hjK, setRadixField_div_pow_eq hb hiK,
      setRadixField_div_pow_eq hb hiK, setRadixField_div_pow_eq hb hjK]
  · simp only [radixField_setRadixField hb]
    by_cases hjl : j = l
    · subst hjl
      simp [hij]
    · by_cases hil : i = l
      · subst hil
        simp [hij.symm]
      · simp [hil, hjl]

/-- At `b = 2`, `radixField 2 w M i` agrees unconditionally with `Nat.bitField w M i`. -/
@[simp, grind =]
theorem radixField_two (w M i : ℕ) : radixField 2 w M i = bitField w M i := by
  rfl

/-- At `b = 2`, `setRadixField 2 w M i v` agrees unconditionally with the exclusive-or update
`Nat.setBitField w M i v`. -/
@[simp, grind =]
theorem setRadixField_two (w M i v : ℕ) : setRadixField 2 w M i v = setBitField w M i v := by
  by_cases hv : v < 2 ^ w
  · rcases eq_zero_or_pos w with rfl | hw
    · obtain rfl : v = 0 := by omega
      have hbf : bitField 0 M i = 0 := Nat.lt_one_iff.mp (bitField_lt 0 M i)
      have hrf : radixField 2 0 M i = 0 := hbf
      have hrhs : setBitField 0 M i 0 = M := by
        change (if 0 < 2 ^ 0 then M ^^^ ((bitField 0 M i ^^^ 0) * 2 ^ (0 * i)) else M) = M
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, hbf]
        simp
      rw [hrhs]
      have hlhs := setRadixField_radixField Nat.two_pos 0 M i
      rwa [hrf] at hlhs
    · set X := setRadixField 2 w M i v
      set Y := setBitField w M i v
      have h2w : 2 ≤ 2 ^ w := by
        have h1 : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
        simpa using h1
      set K := max X Y + 1
      have hpowK : ∀ z ≤ max X Y, z < 2 ^ (w * K) := by
        intro z hz
        calc
          z < K := Nat.lt_succ_of_le hz
          _ < 2 ^ K := K.lt_two_pow_self
          _ ≤ (2 ^ w) ^ K := Nat.pow_le_pow_left h2w K
          _ = 2 ^ (w * K) := (pow_mul 2 w K).symm
      refine eq_of_div_pow_eq_of_radixField_eq Nat.two_pos w K ?_ fun j _ ↦ ?_
      · rw [div_eq_of_lt (hpowK X (le_max_left X Y)),
          div_eq_of_lt (hpowK Y (le_max_right X Y))]
      · rw [radixField_two, radixField_two, bitField_setBitField,
          ← radixField_two, ← radixField_two,
          show radixField 2 w X j = radixField 2 w (setRadixField 2 w M i v) j from rfl,
          radixField_setRadixField Nat.two_pos]
  · rw [setRadixField_of_not_lt hv]
    change M = if v < 2 ^ w then M ^^^ ((bitField w M i ^^^ v) * 2 ^ (w * i)) else M
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hv).symm

/-- Explicit radix-array packing equivalence identifying natural numbers below `b ^ (w * k)` with
`k`-tuples of width-`w` radix-`b` fields when `0 < b`. -/
def radixFieldEquiv {b : ℕ} (hb : 0 < b) (w k : ℕ) :
    Fin (b ^ (w * k)) ≃ (Fin k → Fin (b ^ w)) where
  toFun M i := ⟨radixField b w M.val i.val, radixField_lt hb w M.val i.val⟩
  invFun x := ⟨∑ i : Fin k, (x i).val * b ^ (w * i.val), by
    simpa only [finFunctionFinEquiv_apply, pow_mul] using (finFunctionFinEquiv x).isLt⟩
  left_inv M := by
    apply Fin.ext
    have h := congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply (M.cast (pow_mul b w k)))
    simpa only [finFunctionFinEquiv_apply, finFunctionFinEquiv_symm_apply_val, Fin.val_cast,
      pow_mul, radixField_def] using h
  right_inv x := by
    ext j
    have h := congrArg (fun f ↦ (f j).val) (finFunctionFinEquiv.symm_apply_apply x)
    simpa only [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_apply, pow_mul,
      radixField_def] using h

/-- Forward evaluation of `Nat.radixFieldEquiv` at field index `i`. -/
@[simp]
theorem radixFieldEquiv_apply {b : ℕ} (hb : 0 < b) (w k : ℕ)
    (M : Fin (b ^ (w * k))) (i : Fin k) :
    radixFieldEquiv hb w k M i =
      ⟨radixField b w M.val i.val, radixField_lt hb w M.val i.val⟩ := by
  rfl

/-- Underlying natural-number evaluation of `Nat.radixFieldEquiv`. -/
theorem val_radixFieldEquiv_apply {b : ℕ} (hb : 0 < b) (w k : ℕ)
    (M : Fin (b ^ (w * k))) (i : Fin k) :
    (radixFieldEquiv hb w k M i).val = radixField b w M.val i.val := by
  rfl

/-- Inverse evaluation of `(Nat.radixFieldEquiv hb w k).symm` packing a tuple `x` into
`Fin (b ^ (w * k))`. -/
@[simp]
theorem radixFieldEquiv_symm_apply {b : ℕ} (hb : 0 < b) (w k : ℕ)
    (x : Fin k → Fin (b ^ w)) :
    (radixFieldEquiv hb w k).symm x =
      ⟨∑ i : Fin k, (x i).val * b ^ (w * i.val),
        by simpa only [finFunctionFinEquiv_apply, pow_mul] using (finFunctionFinEquiv x).isLt⟩ := by
  rfl

/-- Underlying natural-number evaluation of `(Nat.radixFieldEquiv hb w k).symm`. -/
theorem val_radixFieldEquiv_symm_apply {b : ℕ} (hb : 0 < b) (w k : ℕ)
    (x : Fin k → Fin (b ^ w)) :
    ((radixFieldEquiv hb w k).symm x).val = ∑ i : Fin k, (x i).val * b ^ (w * i.val) := by
  rfl

end Nat
