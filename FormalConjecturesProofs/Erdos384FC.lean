module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic

/-!
# Erdős Problem 384 (Ecklund 1969)

If `1 < k < n - 1` and `(n, k) ≠ (7, 3), (7, 4)`, then `n.choose k` is divisible by a prime
`p ≤ n / 2` (i.e. `2 * p ≤ n`).

## Proof overview

By symmetry `n.choose k = n.choose (n - k)` we reduce to `2 ≤ k`, `2 * k ≤ n`, `(n, k) ≠ (7, 3)`.
Assume for contradiction that every prime divisor `p` of `n.choose k` satisfies `n < 2 * p`.
Then for any `a` with `2 * a ≤ n` and any `b`, `a.choose b` is coprime to `n.choose k`.

1. Using Legendre's formula (`Nat.factorization_factorial`) and elementary term-by-term floor
   inequalities, we establish four exact binomial divisibilities (for `B ≤ A`):
   * `A.choose B ∣ (2 * A).choose (2 * B) * (2 * B).choose B`
   * `A.choose B ∣ (2 * A + 1).choose (2 * B) * (2 * B).choose B`
   * `A.choose (B + 1) ∣ (2 * A).choose (2 * B + 1) * (2 * B + 1).choose B` (for `B + 1 ≤ A`)
   * `A.choose B ∣ (2 * A + 1).choose (2 * B + 1) * (2 * B + 2).choose (B + 1)`
2. Canceling the coprime factor `n.choose k` collapses the first three parity classes of `(n, k)`
   to `n = 2 * k` or `n = 4 * B + 1` (all divisible by `2`), and collapses the odd-odd class
   `n = 2 * A + 1, k = 2 * B + 1` to `A = 2 * B + 1` (plus `(13, 3)` and the exception `(7, 3)`).
3. For the remaining one-parameter family `n = 2 * M - 1, k = M - 1` (`M = 2 * B + 2 ≥ 6` even),
   we split on `M % 6 ∈ {0, 2, 4}` and prove three 6-adic binomial divisibilities via Legendre's
   formula:
   * `(4 * m).choose (2 * m) ∣ (12 * m).choose (6 * m) * (3 * m).choose m`
   * `(4 * m).choose (2 * m) ∣ (12 * m + 4).choose (6 * m + 2) * (3 * m + 1).choose m`
   * `(4 * m + 1).choose (2 * m) ∣ 3 * (12 * m + 8).choose (6 * m + 4) * (3 * m + 2).choose m`
   Since `(2 * M).choose M = 2 * (2 * M - 1).choose (M - 1)`, coprimality yields an inequality
   between central-type and third-type binomials that fails by induction for `m ≥ 2` (resp. `m ≥ 3`),
   while the four small cases `(11, 5), (15, 7), (19, 9), (31, 15)` have explicit prime divisors
   `2, 3, 2, 3`.
-/

@[expose] public section


namespace Erdos384

private lemma dvd_of_prime_factorization_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, p.Prime → a.factorization p ≤ b.factorization p) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma factorization_choose_add (p n k : ℕ) (hkn : k ≤ n) :
    (n.choose k).factorization p + (k.factorial).factorization p +
      ((n - k).factorial).factorization p = (n.factorial).factorization p := by
  have h1 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkn
  have hc : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hk : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hnk : (n - k).factorial ≠ 0 := Nat.factorial_ne_zero (n - k)
  have hmul : n.choose k * k.factorial ≠ 0 := mul_ne_zero hc hk
  rw [← h1, Nat.factorization_mul hmul hnk, Nat.factorization_mul hc hk]
  simp

private lemma log_lt_succ_self {p n : ℕ} (hp : p.Prime) : Nat.log p n < n + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact Nat.log_lt_of_lt_pow hn (lt_of_lt_of_le Nat.lt_two_pow_self
      ((Nat.pow_le_pow_left hp.two_le n).trans (Nat.pow_le_pow_right hp.pos (Nat.le_succ n))))

private lemma div_add_mul_left (c q r d : ℕ) (hd : 0 < d) :
    (c * (q * d + r)) / d = c * q + (c * r) / d := by
  have : c * (q * d + r) = c * r + (c * q) * d := by ring
  rw [this, Nat.add_mul_div_right _ _ hd, Nat.add_comm]

private lemma div_add_mul_left_add (c a q r d : ℕ) (hd : 0 < d) :
    (c * (q * d + r) + a) / d = c * q + (c * r + a) / d := by
  have : c * (q * d + r) + a = (c * r + a) + (c * q) * d := by ring
  rw [this, Nat.add_mul_div_right _ _ hd, Nat.add_comm]

private lemma div_div_const (n c d : ℕ) (hc : 0 < c) : (c * n / d) / c = n / d := by
  rw [Nat.div_div_eq_div_mul, mul_comm d c]
  exact Nat.mul_div_mul_left n d hc

/-! ### Part 1: Four 2-adic binomial divisibilities -/

private lemma floor_I1 (x y d : ℕ) (hd : 0 < d) :
    (x + y) / d + (2 * x) / d + y / d ≤ (2 * (x + y)) / d + x / d := by
  set q1 := x / d; set r1 := x % d
  set q2 := y / d; set r2 := y % d
  have hx : x = q1 * d + r1 := by rw [mul_comm]; exact (Nat.div_add_mod x d).symm
  have hy : y = q2 * d + r2 := by rw [mul_comm]; exact (Nat.div_add_mod y d).symm
  have hr1 : r1 < d := Nat.mod_lt x hd
  have hr2 : r2 < d := Nat.mod_lt y hd
  have e1 : (x + y) / d = q1 + q2 + (r1 + r2) / d := by
    have : x + y = (r1 + r2) + (q1 + q2) * d := by rw [hx, hy]; ring
    rw [this, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
  have e2 : (2 * x) / d = 2 * q1 + (2 * r1) / d := by rw [hx]; exact div_add_mul_left 2 q1 r1 d hd
  have e3 : (2 * (x + y)) / d = 2 * (q1 + q2) + (2 * (r1 + r2)) / d := by
    have : 2 * (x + y) = 2 * (r1 + r2) + (2 * (q1 + q2)) * d := by rw [hx, hy]; ring
    rw [this, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
  rw [e1, e2, e3]
  have hkey : (r1 + r2) / d + (2 * r1) / d ≤ (2 * (r1 + r2)) / d := by
    by_cases h : d ≤ r1 + r2
    · have h1 : (r1 + r2) / d ≤ 1 := by
        have : r1 + r2 < 2 * d := by omega
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd).2 (by omega))
      have h2 : (2 * r1) / d ≤ 1 :=
        Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd).2 (by omega))
      have h3 : 2 ≤ (2 * (r1 + r2)) / d := (Nat.le_div_iff_mul_le hd).2 (by omega)
      omega
    · have h1 : (r1 + r2) / d = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (2 * r1) / d ≤ (2 * (r1 + r2)) / d := Nat.div_le_div_right (by omega)
      omega
  omega

private lemma dvd_I1 {A B : ℕ} (hBA : B ≤ A) :
    A.choose B ∣ (2 * A).choose (2 * B) * (2 * B).choose B := by
  have hL : A.choose B ≠ 0 := (Nat.choose_pos hBA).ne'
  have hR1 : (2 * A).choose (2 * B) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR2 : (2 * B).choose B ≠ 0 := (Nat.choose_pos (by omega)).ne'
  apply dvd_of_prime_factorization_le hL (mul_ne_zero hR1 hR2)
  intro p hp
  rw [Nat.factorization_mul hR1 hR2, Finsupp.coe_add, Pi.add_apply]
  have f1 := factorization_choose_add p A B hBA
  have f2 := factorization_choose_add p (2 * A) (2 * B) (by omega)
  have f3 := factorization_choose_add p (2 * B) B (by omega)
  rw [show 2 * A - 2 * B = 2 * (A - B) by omega] at f2
  rw [show 2 * B - B = B by omega] at f3
  set b := 2 * A + 1
  have hb : ∀ m, m ≤ 2 * A → (m.factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, m / p ^ i :=
    fun m hm => Nat.factorization_factorial hp (lt_of_lt_of_le (log_lt_succ_self hp) (by omega))
  have hsum : (A.factorial).factorization p + ((2 * (A - B)).factorial).factorization p +
      (B.factorial).factorization p ≤
      ((2 * A).factorial).factorization p + ((A - B).factorial).factorization p := by
    rw [hb A (by omega), hb (2 * (A - B)) (by omega), hb B (by omega),
      hb (2 * A) le_rfl, hb (A - B) (by omega)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := floor_I1 (A - B) B (p ^ i) (pow_pos hp.pos i)
    rwa [Nat.sub_add_cancel hBA] at h
  omega

private lemma floor_I2 (x y d : ℕ) (hd : 0 < d) :
    (x + y) / d + (2 * x + 1) / d + y / d ≤ (2 * (x + y) + 1) / d + x / d := by
  set q1 := x / d; set r1 := x % d
  set q2 := y / d; set r2 := y % d
  have hx : x = q1 * d + r1 := by rw [mul_comm]; exact (Nat.div_add_mod x d).symm
  have hy : y = q2 * d + r2 := by rw [mul_comm]; exact (Nat.div_add_mod y d).symm
  have hr1 : r1 < d := Nat.mod_lt x hd
  have hr2 : r2 < d := Nat.mod_lt y hd
  have e1 : (x + y) / d = q1 + q2 + (r1 + r2) / d := by
    have : x + y = (r1 + r2) + (q1 + q2) * d := by rw [hx, hy]; ring
    rw [this, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
  have e2 : (2 * x + 1) / d = 2 * q1 + (2 * r1 + 1) / d := by
    rw [hx]; exact div_add_mul_left_add 2 1 q1 r1 d hd
  have e3 : (2 * (x + y) + 1) / d = 2 * (q1 + q2) + (2 * (r1 + r2) + 1) / d := by
    have : 2 * (x + y) + 1 = (2 * (r1 + r2) + 1) + (2 * (q1 + q2)) * d := by rw [hx, hy]; ring
    rw [this, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
  rw [e1, e2, e3]
  have hkey : (r1 + r2) / d + (2 * r1 + 1) / d ≤ (2 * (r1 + r2) + 1) / d := by
    by_cases h : d ≤ r1 + r2
    · have h1 : (r1 + r2) / d ≤ 1 :=
        Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd).2 (by omega))
      have h2 : (2 * r1 + 1) / d ≤ 1 :=
        Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd).2 (by omega))
      have h3 : 2 ≤ (2 * (r1 + r2) + 1) / d := (Nat.le_div_iff_mul_le hd).2 (by omega)
      omega
    · have h1 : (r1 + r2) / d = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (2 * r1 + 1) / d ≤ (2 * (r1 + r2) + 1) / d := Nat.div_le_div_right (by omega)
      omega
  omega

private lemma dvd_I2 {A B : ℕ} (hBA : B ≤ A) :
    A.choose B ∣ (2 * A + 1).choose (2 * B) * (2 * B).choose B := by
  have hL : A.choose B ≠ 0 := (Nat.choose_pos hBA).ne'
  have hR1 : (2 * A + 1).choose (2 * B) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR2 : (2 * B).choose B ≠ 0 := (Nat.choose_pos (by omega)).ne'
  apply dvd_of_prime_factorization_le hL (mul_ne_zero hR1 hR2)
  intro p hp
  rw [Nat.factorization_mul hR1 hR2, Finsupp.coe_add, Pi.add_apply]
  have f1 := factorization_choose_add p A B hBA
  have f2 := factorization_choose_add p (2 * A + 1) (2 * B) (by omega)
  have f3 := factorization_choose_add p (2 * B) B (by omega)
  rw [show 2 * A + 1 - 2 * B = 2 * (A - B) + 1 by omega] at f2
  rw [show 2 * B - B = B by omega] at f3
  set b := 2 * A + 2
  have hb : ∀ m, m ≤ 2 * A + 1 → (m.factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, m / p ^ i :=
    fun m hm => Nat.factorization_factorial hp (lt_of_lt_of_le (log_lt_succ_self hp) (by omega))
  have hsum : (A.factorial).factorization p + ((2 * (A - B) + 1).factorial).factorization p +
      (B.factorial).factorization p ≤
      ((2 * A + 1).factorial).factorization p + ((A - B).factorial).factorization p := by
    rw [hb A (by omega), hb (2 * (A - B) + 1) (by omega), hb B (by omega),
      hb (2 * A + 1) le_rfl, hb (A - B) (by omega)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := floor_I2 (A - B) B (p ^ i) (pow_pos hp.pos i)
    rwa [Nat.sub_add_cancel hBA] at h
  omega

private lemma floor_I3 (x y d : ℕ) (hd : 0 < d) :
    (x + y + 1) / d + (2 * x + 1) / d + y / d ≤ (2 * (x + y + 1)) / d + x / d := by
  set q1 := x / d; set r1 := x % d
  set q2 := y / d; set r2 := y % d
  have hx : x = q1 * d + r1 := by rw [mul_comm]; exact (Nat.div_add_mod x d).symm
  have hy : y = q2 * d + r2 := by rw [mul_comm]; exact (Nat.div_add_mod y d).symm
  have hr1 : r1 < d := Nat.mod_lt x hd
  have hr2 : r2 < d := Nat.mod_lt y hd
  have e1 : (x + y + 1) / d = q1 + q2 + (r1 + r2 + 1) / d := by
    have : x + y + 1 = (r1 + r2 + 1) + (q1 + q2) * d := by rw [hx, hy]; ring
    rw [this, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
  have e2 : (2 * x + 1) / d = 2 * q1 + (2 * r1 + 1) / d := by
    rw [hx]; exact div_add_mul_left_add 2 1 q1 r1 d hd
  have e3 : (2 * (x + y + 1)) / d = 2 * (q1 + q2) + (2 * (r1 + r2 + 1)) / d := by
    have : 2 * (x + y + 1) = 2 * (r1 + r2 + 1) + (2 * (q1 + q2)) * d := by rw [hx, hy]; ring
    rw [this, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
  rw [e1, e2, e3]
  have hkey : (r1 + r2 + 1) / d + (2 * r1 + 1) / d ≤ (2 * (r1 + r2 + 1)) / d := by
    by_cases h : d ≤ r1 + r2 + 1
    · have h1 : (r1 + r2 + 1) / d ≤ 1 :=
        Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd).2 (by omega))
      have h2 : (2 * r1 + 1) / d ≤ 1 :=
        Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd).2 (by omega))
      have h3 : 2 ≤ (2 * (r1 + r2 + 1)) / d := (Nat.le_div_iff_mul_le hd).2 (by omega)
      omega
    · have h1 : (r1 + r2 + 1) / d = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (2 * r1 + 1) / d ≤ (2 * (r1 + r2 + 1)) / d := Nat.div_le_div_right (by omega)
      omega
  omega

private lemma dvd_I3 {A B : ℕ} (hBA : B + 1 ≤ A) :
    A.choose (B + 1) ∣ (2 * A).choose (2 * B + 1) * (2 * B + 1).choose B := by
  have hL : A.choose (B + 1) ≠ 0 := (Nat.choose_pos hBA).ne'
  have hR1 : (2 * A).choose (2 * B + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR2 : (2 * B + 1).choose B ≠ 0 := (Nat.choose_pos (by omega)).ne'
  apply dvd_of_prime_factorization_le hL (mul_ne_zero hR1 hR2)
  intro p hp
  rw [Nat.factorization_mul hR1 hR2, Finsupp.coe_add, Pi.add_apply]
  have f1 := factorization_choose_add p A (B + 1) hBA
  have f2 := factorization_choose_add p (2 * A) (2 * B + 1) (by omega)
  have f3 := factorization_choose_add p (2 * B + 1) B (by omega)
  rw [show 2 * A - (2 * B + 1) = 2 * (A - (B + 1)) + 1 by omega] at f2
  rw [show 2 * B + 1 - B = B + 1 by omega] at f3
  set b := 2 * A + 1
  have hb : ∀ m, m ≤ 2 * A → (m.factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, m / p ^ i :=
    fun m hm => Nat.factorization_factorial hp (lt_of_lt_of_le (log_lt_succ_self hp) (by omega))
  have hsum : (A.factorial).factorization p + ((2 * (A - (B + 1)) + 1).factorial).factorization p +
      (B.factorial).factorization p ≤
      ((2 * A).factorial).factorization p + ((A - (B + 1)).factorial).factorization p := by
    rw [hb A (by omega), hb (2 * (A - (B + 1)) + 1) (by omega), hb B (by omega),
      hb (2 * A) le_rfl, hb (A - (B + 1)) (by omega)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := floor_I3 (A - (B + 1)) B (p ^ i) (pow_pos hp.pos i)
    rwa [show A - (B + 1) + B + 1 = A by omega] at h
  omega

private lemma dvd_I4 {A B : ℕ} (hBA : B ≤ A) :
    A.choose B ∣ (2 * A + 1).choose (2 * B + 1) * (2 * B + 2).choose (B + 1) := by
  have h1 := dvd_I1 (A := A + 1) (B := B + 1) (by omega)
  rw [show 2 * (A + 1) = 2 * A + 2 by ring, show 2 * (B + 1) = 2 * B + 2 by ring] at h1
  have h2 : (B + 1) * (A + 1).choose (B + 1) ∣
      (B + 1) * ((2 * A + 2).choose (2 * B + 2) * (2 * B + 2).choose (B + 1)) :=
    mul_dvd_mul_left (B + 1) h1
  have hL : (B + 1) * (A + 1).choose (B + 1) = (A + 1) * A.choose B := by
    rw [mul_comm, ← Nat.add_one_mul_choose_eq]
  have hR : (B + 1) * (2 * A + 2).choose (2 * B + 2) = (A + 1) * (2 * A + 1).choose (2 * B + 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * A + 1) (2 * B + 1)
    have h2' : 2 * ((B + 1) * (2 * A + 2).choose (2 * B + 2)) =
        2 * ((A + 1) * (2 * A + 1).choose (2 * B + 1)) := by
      calc 2 * ((B + 1) * (2 * A + 2).choose (2 * B + 2))
          = (2 * A + 2).choose (2 * B + 2) * (2 * B + 1 + 1) := by ring
        _ = (2 * A + 1 + 1) * (2 * A + 1).choose (2 * B + 1) := h.symm
        _ = 2 * ((A + 1) * (2 * A + 1).choose (2 * B + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2'
  rw [hL, ← mul_assoc, hR, mul_assoc] at h2
  exact (mul_dvd_mul_iff_left (Nat.succ_ne_zero A)).1 h2

/-! ### Part 2: Three 6-adic binomial divisibilities -/

private lemma floor_J0 (m d : ℕ) (hd : 0 < d) :
    (4 * m) / d + 2 * ((6 * m) / d) + m / d ≤ (12 * m) / d + (3 * m) / d + (2 * m) / d := by
  set q := m / d; set r := m % d
  have hm : m = q * d + r := by rw [mul_comm]; exact (Nat.div_add_mod m d).symm
  have hr : r < d := Nat.mod_lt m hd
  rw [hm]
  rw [div_add_mul_left 4 q r d hd, div_add_mul_left 6 q r d hd,
    div_add_mul_left 12 q r d hd, div_add_mul_left 3 q r d hd, div_add_mul_left 2 q r d hd]
  set k := (12 * r) / d
  have hk : k < 12 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have h4 : (4 * r) / d = k / 3 := by
    have := div_div_const (4 * r) 3 d (by norm_num); rw [show 3 * (4 * r) = 12 * r by ring] at this
    exact this.symm
  have h6 : (6 * r) / d = k / 2 := by
    have := div_div_const (6 * r) 2 d (by norm_num); rw [show 2 * (6 * r) = 12 * r by ring] at this
    exact this.symm
  have h3 : (3 * r) / d = k / 4 := by
    have := div_div_const (3 * r) 4 d (by norm_num); rw [show 4 * (3 * r) = 12 * r by ring] at this
    exact this.symm
  have h2 : (2 * r) / d = k / 6 := by
    have := div_div_const (2 * r) 6 d (by norm_num); rw [show 6 * (2 * r) = 12 * r by ring] at this
    exact this.symm
  rw [h4, h6, h3, h2]
  interval_cases k <;> omega

private lemma dvd_J0 (m : ℕ) :
    (4 * m).choose (2 * m) ∣ (12 * m).choose (6 * m) * (3 * m).choose m := by
  have hL : (4 * m).choose (2 * m) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR1 : (12 * m).choose (6 * m) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR2 : (3 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  apply dvd_of_prime_factorization_le hL (mul_ne_zero hR1 hR2)
  intro p hp
  rw [Nat.factorization_mul hR1 hR2, Finsupp.coe_add, Pi.add_apply]
  have f1 := factorization_choose_add p (4 * m) (2 * m) (by omega)
  have f2 := factorization_choose_add p (12 * m) (6 * m) (by omega)
  have f3 := factorization_choose_add p (3 * m) m (by omega)
  rw [show 4 * m - 2 * m = 2 * m by omega] at f1
  rw [show 12 * m - 6 * m = 6 * m by omega] at f2
  rw [show 3 * m - m = 2 * m by omega] at f3
  set b := 12 * m + 1
  have hb : ∀ x, x ≤ 12 * m → (x.factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, x / p ^ i :=
    fun x hx => Nat.factorization_factorial hp (lt_of_lt_of_le (log_lt_succ_self hp) (by omega))
  have hsum : ((4 * m).factorial).factorization p + 2 * ((6 * m).factorial).factorization p +
      (m.factorial).factorization p ≤
      ((12 * m).factorial).factorization p + ((3 * m).factorial).factorization p +
      ((2 * m).factorial).factorization p := by
    rw [hb (4 * m) (by omega), hb (6 * m) (by omega), hb m (by omega),
      hb (12 * m) le_rfl, hb (3 * m) (by omega), hb (2 * m) (by omega)]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => floor_J0 m (p ^ i) (pow_pos hp.pos i)
  omega

private lemma floor_J2_rem (r d : ℕ) (hd : 0 < d) (hr : r < d) :
    (4 * r) / d + 2 * ((6 * r + 2) / d) + (2 * r + 1) / d ≤
      (12 * r + 4) / d + (3 * r + 1) / d + 2 * ((2 * r) / d) := by
  by_cases hd1 : d = 1
  · subst hd1; have : r = 0 := by omega
    subst this; norm_num
  by_cases hd2 : d = 2
  · subst hd2; interval_cases r <;> norm_num
  have hd3 : 3 ≤ d := by omega
  set w := (12 * r + 4) / d with hw_def
  set a := (4 * r) / d with ha_def
  set c := (2 * r + 1) / d with hc_def
  have h6 : (6 * r + 2) / d = w / 2 := by
    have := div_div_const (6 * r + 2) 2 d (by norm_num)
    rw [show 2 * (6 * r + 2) = 12 * r + 4 by ring] at this
    exact this.symm
  have h3 : (3 * r + 1) / d = w / 4 := by
    have := div_div_const (3 * r + 1) 4 d (by norm_num)
    rw [show 4 * (3 * r + 1) = 12 * r + 4 by ring] at this
    exact this.symm
  have h2 : (2 * r) / d = a / 2 := by
    have := div_div_const (2 * r) 2 d (by norm_num)
    rw [show 2 * (2 * r) = 4 * r by ring] at this
    exact this.symm
  rw [h6, h3, h2]
  have ha_lt : a < 4 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have hc_lt : c < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have hw_lo : w * d ≤ 12 * r + 4 := Nat.div_mul_le_self (12 * r + 4) d
  have hw_hi : 12 * r + 4 < (w + 1) * d := by
    have := Nat.lt_div_mul_add (a := 12 * r + 4) hd
    rw [add_mul, one_mul]; omega
  by_cases hw8 : 8 ≤ w
  · omega
  · -- w ≤ 7; case split on the small values of w
    have ha_lo : a * d ≤ 4 * r := Nat.div_mul_le_self (4 * r) d
    have ha_hi : 4 * r < (a + 1) * d := by
      have := Nat.lt_div_mul_add (a := 4 * r) hd
      rw [add_mul, one_mul]; omega
    have hc_lo : c * d ≤ 2 * r + 1 := Nat.div_mul_le_self (2 * r + 1) d
    interval_cases w <;> interval_cases a <;> interval_cases c <;> omega

private lemma floor_J2 (m d : ℕ) (hd : 0 < d) :
    (4 * m) / d + 2 * ((6 * m + 2) / d) + (2 * m + 1) / d + m / d ≤
      (12 * m + 4) / d + (3 * m + 1) / d + 2 * ((2 * m) / d) := by
  set q := m / d; set r := m % d
  have hm : m = q * d + r := by rw [mul_comm]; exact (Nat.div_add_mod m d).symm
  have hr : r < d := Nat.mod_lt m hd
  rw [hm]
  rw [div_add_mul_left 4 q r d hd, div_add_mul_left_add 6 2 q r d hd,
    div_add_mul_left_add 2 1 q r d hd, div_add_mul_left_add 12 4 q r d hd,
    div_add_mul_left_add 3 1 q r d hd, div_add_mul_left 2 q r d hd]
  have h := floor_J2_rem r d hd hr
  omega

private lemma dvd_J2 (m : ℕ) :
    (4 * m).choose (2 * m) ∣ (12 * m + 4).choose (6 * m + 2) * (3 * m + 1).choose m := by
  have hL : (4 * m).choose (2 * m) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR1 : (12 * m + 4).choose (6 * m + 2) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR2 : (3 * m + 1).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  apply dvd_of_prime_factorization_le hL (mul_ne_zero hR1 hR2)
  intro p hp
  rw [Nat.factorization_mul hR1 hR2, Finsupp.coe_add, Pi.add_apply]
  have f1 := factorization_choose_add p (4 * m) (2 * m) (by omega)
  have f2 := factorization_choose_add p (12 * m + 4) (6 * m + 2) (by omega)
  have f3 := factorization_choose_add p (3 * m + 1) m (by omega)
  rw [show 4 * m - 2 * m = 2 * m by omega] at f1
  rw [show 12 * m + 4 - (6 * m + 2) = 6 * m + 2 by omega] at f2
  rw [show 3 * m + 1 - m = 2 * m + 1 by omega] at f3
  set b := 12 * m + 5
  have hb : ∀ x, x ≤ 12 * m + 4 →
      (x.factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, x / p ^ i :=
    fun x hx => Nat.factorization_factorial hp (lt_of_lt_of_le (log_lt_succ_self hp) (by omega))
  have hsum : ((4 * m).factorial).factorization p + 2 * ((6 * m + 2).factorial).factorization p +
      ((2 * m + 1).factorial).factorization p + (m.factorial).factorization p ≤
      ((12 * m + 4).factorial).factorization p + ((3 * m + 1).factorial).factorization p +
      2 * ((2 * m).factorial).factorization p := by
    rw [hb (4 * m) (by omega), hb (6 * m + 2) (by omega), hb (2 * m + 1) (by omega),
      hb m (by omega), hb (12 * m + 4) le_rfl, hb (3 * m + 1) (by omega), hb (2 * m) (by omega)]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => floor_J2 m (p ^ i) (pow_pos hp.pos i)
  omega

private lemma floor_J4_rem (r d : ℕ) (hd : 0 < d) (hd3 : d ≠ 3) (hr : r < d) :
    (4 * r + 1) / d + 2 * ((6 * r + 4) / d) + (2 * r + 2) / d ≤
      (12 * r + 8) / d + (3 * r + 2) / d + (2 * r) / d + (2 * r + 1) / d := by
  by_cases hd1 : d = 1
  · subst hd1; have : r = 0 := by omega
    subst this; norm_num
  by_cases hd2 : d = 2
  · subst hd2; interval_cases r <;> norm_num
  by_cases hd4 : d = 4
  · subst hd4; interval_cases r <;> norm_num
  have hd5 : 5 ≤ d := by omega
  set w := (12 * r + 8) / d with hw_def
  set a := (4 * r + 1) / d with ha_def
  set b := (2 * r) / d with hb_def
  set c := (2 * r + 1) / d with hc_def
  set e := (2 * r + 2) / d with he_def
  have h6 : (6 * r + 4) / d = w / 2 := by
    have := div_div_const (6 * r + 4) 2 d (by norm_num)
    rw [show 2 * (6 * r + 4) = 12 * r + 8 by ring] at this
    exact this.symm
  have h3 : (3 * r + 2) / d = w / 4 := by
    have := div_div_const (3 * r + 2) 4 d (by norm_num)
    rw [show 4 * (3 * r + 2) = 12 * r + 8 by ring] at this
    exact this.symm
  rw [h6, h3]
  have hw_lt : w < 12 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have ha_lt : a < 4 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have hb_lt : b < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have hc_lt : c < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have he_lt : e < 3 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have hw_lo : w * d ≤ 12 * r + 8 := Nat.div_mul_le_self (12 * r + 8) d
  have hw_hi : 12 * r + 8 < (w + 1) * d := by
    have := Nat.lt_div_mul_add (a := 12 * r + 8) hd; rw [add_mul, one_mul]; omega
  have ha_lo : a * d ≤ 4 * r + 1 := Nat.div_mul_le_self (4 * r + 1) d
  have ha_hi : 4 * r + 1 < (a + 1) * d := by
    have := Nat.lt_div_mul_add (a := 4 * r + 1) hd; rw [add_mul, one_mul]; omega
  have hb_lo : b * d ≤ 2 * r := Nat.div_mul_le_self (2 * r) d
  have hb_hi : 2 * r < (b + 1) * d := by
    have := Nat.lt_div_mul_add (a := 2 * r) hd; rw [add_mul, one_mul]; omega
  have hc_lo : c * d ≤ 2 * r + 1 := Nat.div_mul_le_self (2 * r + 1) d
  have hc_hi : 2 * r + 1 < (c + 1) * d := by
    have := Nat.lt_div_mul_add (a := 2 * r + 1) hd; rw [add_mul, one_mul]; omega
  have he_lo : e * d ≤ 2 * r + 2 := Nat.div_mul_le_self (2 * r + 2) d
  -- First eliminate cases where a + e ≤ w % 2 + w / 4 + b + c trivially, then check remaining
  interval_cases b
  · -- b = 0: 2 * r < d, so a ≤ 1 and e ≤ 1
    have ha2 : a < 2 := by
      rcases Nat.lt_or_ge a 2 with h | h
      · exact h
      · exfalso; have : 2 * d ≤ a * d := Nat.mul_le_mul_right d h; omega
    have he2 : e < 2 := by
      rcases Nat.lt_or_ge e 2 with h | h
      · exact h
      · exfalso; have : 2 * d ≤ e * d := Nat.mul_le_mul_right d h; omega
    interval_cases a <;> interval_cases e <;> interval_cases c <;> interval_cases w <;> omega
  · -- b = 1: d ≤ 2 * r, so c = 1
    have hc1 : c = 1 := by interval_cases c <;> omega
    rw [hc1] at hc_lo hc_hi ⊢
    interval_cases a <;> interval_cases e <;> interval_cases w <;> omega

private lemma floor_J4 (m d : ℕ) (hd : 0 < d) (hd3 : d ≠ 3) :
    (4 * m + 1) / d + 2 * ((6 * m + 4) / d) + (2 * m + 2) / d + m / d ≤
      (12 * m + 8) / d + (3 * m + 2) / d + (2 * m) / d + (2 * m + 1) / d := by
  set q := m / d; set r := m % d
  have hm : m = q * d + r := by rw [mul_comm]; exact (Nat.div_add_mod m d).symm
  have hr : r < d := Nat.mod_lt m hd
  rw [hm]
  rw [div_add_mul_left_add 4 1 q r d hd, div_add_mul_left_add 6 4 q r d hd,
    div_add_mul_left_add 2 2 q r d hd, div_add_mul_left_add 12 8 q r d hd,
    div_add_mul_left_add 3 2 q r d hd, div_add_mul_left 2 q r d hd,
    div_add_mul_left_add 2 1 q r d hd]
  have h := floor_J4_rem r d hd hd3 hr
  omega

private lemma floor_J4_at3 (m : ℕ) :
    (4 * m + 1) / 3 + 2 * ((6 * m + 4) / 3) + (2 * m + 2) / 3 + m / 3 ≤
      1 + (12 * m + 8) / 3 + (3 * m + 2) / 3 + (2 * m) / 3 + (2 * m + 1) / 3 := by
  have hm : m = 3 * (m / 3) + m % 3 := by omega
  have hr : m % 3 < 3 := Nat.mod_lt m (by norm_num)
  set q := m / 3
  set r := m % 3
  rw [hm]
  interval_cases r <;> omega

private lemma dvd_J4 (m : ℕ) :
    (4 * m + 1).choose (2 * m) ∣ 3 * (12 * m + 8).choose (6 * m + 4) * (3 * m + 2).choose m := by
  have hL : (4 * m + 1).choose (2 * m) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR1 : (12 * m + 8).choose (6 * m + 4) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR2 : (3 * m + 2).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hR : 3 * (12 * m + 8).choose (6 * m + 4) * (3 * m + 2).choose m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hR1) hR2
  apply dvd_of_prime_factorization_le hL hR
  intro p hp
  rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hR1) hR2,
    Nat.factorization_mul (by norm_num) hR1]
  simp only [Finsupp.coe_add, Pi.add_apply]
  have f1 := factorization_choose_add p (4 * m + 1) (2 * m) (by omega)
  have f2 := factorization_choose_add p (12 * m + 8) (6 * m + 4) (by omega)
  have f3 := factorization_choose_add p (3 * m + 2) m (by omega)
  rw [show 4 * m + 1 - 2 * m = 2 * m + 1 by omega] at f1
  rw [show 12 * m + 8 - (6 * m + 4) = 6 * m + 4 by omega] at f2
  rw [show 3 * m + 2 - m = 2 * m + 2 by omega] at f3
  set b := 12 * m + 9
  have hb : ∀ x, x ≤ 12 * m + 8 →
      (x.factorial).factorization p = ∑ i ∈ Finset.Ico 1 b, x / p ^ i :=
    fun x hx => Nat.factorization_factorial hp (lt_of_lt_of_le (log_lt_succ_self hp) (by omega))
  have hsum : ((4 * m + 1).factorial).factorization p + 2 * ((6 * m + 4).factorial).factorization p +
      ((2 * m + 2).factorial).factorization p + (m.factorial).factorization p ≤
      (3 : ℕ).factorization p + (((12 * m + 8).factorial).factorization p +
      ((3 * m + 2).factorial).factorization p + ((2 * m).factorial).factorization p +
      ((2 * m + 1).factorial).factorization p) := by
    rw [hb (4 * m + 1) (by omega), hb (6 * m + 4) (by omega), hb (2 * m + 2) (by omega),
      hb m (by omega), hb (12 * m + 8) le_rfl, hb (3 * m + 2) (by omega), hb (2 * m) (by omega),
      hb (2 * m + 1) (by omega)]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    by_cases hp3 : p = 3
    · subst hp3
      have hfac3 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
      rw [hfac3]
      have h1b : 1 < b := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot h1b, Finset.sum_eq_sum_Ico_succ_bot h1b]
      have hbot := floor_J4_at3 m
      have htail : ∑ i ∈ Finset.Ico (1 + 1) b,
          ((4 * m + 1) / 3 ^ i + 2 * ((6 * m + 4) / 3 ^ i) + (2 * m + 2) / 3 ^ i + m / 3 ^ i) ≤
          ∑ i ∈ Finset.Ico (1 + 1) b,
          ((12 * m + 8) / 3 ^ i + (3 * m + 2) / 3 ^ i + (2 * m) / 3 ^ i + (2 * m + 1) / 3 ^ i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi2 : 2 ≤ i := (Finset.mem_Ico.1 hi).1
        have hne : 3 ^ i ≠ 3 := by
          have : 9 ≤ 3 ^ i := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) hi2
          omega
        exact floor_J4 m (3 ^ i) (pow_pos (by norm_num) i) hne
      simp only [pow_one] at *
      omega
    · have htail : ∑ i ∈ Finset.Ico 1 b,
          ((4 * m + 1) / p ^ i + 2 * ((6 * m + 4) / p ^ i) + (2 * m + 2) / p ^ i + m / p ^ i) ≤
          ∑ i ∈ Finset.Ico 1 b,
          ((12 * m + 8) / p ^ i + (3 * m + 2) / p ^ i + (2 * m) / p ^ i + (2 * m + 1) / p ^ i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
        have hne : p ^ i ≠ 3 := by
          intro h3
          have hpd : p ∣ 3 := by
            rw [← h3]; exact dvd_pow_self p (by omega)
          rcases (Nat.prime_three.dvd_iff_eq hp.ne_one).1 hpd with rfl
          exact hp3 rfl
        exact floor_J4 m (p ^ i) (pow_pos hp.pos i) hne
      omega
  omega

/-! ### Part 3: Elementary binomial inequalities and identities -/

private lemma choose_strictMono_left {k a b : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) (hab : a < b) :
    a.choose k < b.choose k := by
  have hab' : a + 1 ≤ b := hab
  induction b, hab' using Nat.le_induction with
  | base =>
    rw [Nat.choose_succ_left _ _ (by omega)]
    have hpos : 0 < a.choose (k - 1) := Nat.choose_pos (by omega)
    omega
  | succ c hac ih =>
    rw [Nat.choose_succ_left _ _ (by omega)]
    have hpos : 0 < c.choose (k - 1) := Nat.choose_pos (by omega)
    omega

private lemma two_mul_choose_pred (m : ℕ) (hm : 1 ≤ m) :
    2 * (2 * m - 1).choose (m - 1) = (2 * m).choose m := by
  have h := Nat.add_one_mul_choose_eq (2 * m - 1) (m - 1)
  rw [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega] at h
  have h2 : m * (2 * (2 * m - 1).choose (m - 1)) = m * (2 * m).choose m := by
    calc m * (2 * (2 * m - 1).choose (m - 1))
        = (2 * m) * (2 * m - 1).choose (m - 1) := by ring
      _ = (2 * m).choose m * m := h
      _ = m * (2 * m).choose m := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) h2

private lemma two_dvd_central (m : ℕ) (hm : 1 ≤ m) : 2 ∣ (2 * m).choose m := by
  rw [← two_mul_choose_pred m hm]
  exact dvd_mul_right 2 _

private lemma choose_step_3_1 (m : ℕ) : (3 * m + 4).choose (m + 1) ≤ 8 * (3 * m + 1).choose m := by
  have h1 := Nat.add_one_mul_choose_eq (3 * m + 3) m
  have h2 := Nat.choose_mul_succ_eq (3 * m + 2) m
  have h3 := Nat.choose_mul_succ_eq (3 * m + 1) m
  rw [show 3 * m + 2 + 1 - m = 2 * m + 3 by omega] at h2
  rw [show 3 * m + 1 + 1 - m = 2 * m + 2 by omega] at h3
  have heq : (m + 1) * (2 * m + 3) * (2 * m + 2) * (3 * m + 4).choose (m + 1) =
      (3 * m + 4) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1).choose m := by
    calc (m + 1) * (2 * m + 3) * (2 * m + 2) * (3 * m + 4).choose (m + 1)
        = (2 * m + 3) * (2 * m + 2) * ((3 * m + 4).choose (m + 1) * (m + 1)) := by ring
      _ = (2 * m + 3) * (2 * m + 2) * ((3 * m + 4) * (3 * m + 3).choose m) := by rw [← h1]
      _ = (3 * m + 4) * (2 * m + 2) * ((3 * m + 3).choose m * (2 * m + 3)) := by ring
      _ = (3 * m + 4) * (2 * m + 2) * ((3 * m + 2).choose m * (3 * m + 3)) := by rw [← h2]
      _ = (3 * m + 4) * (3 * m + 3) * ((3 * m + 2).choose m * (2 * m + 2)) := by ring
      _ = (3 * m + 4) * (3 * m + 3) * ((3 * m + 1).choose m * (3 * m + 2)) := by rw [← h3]
      _ = (3 * m + 4) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1).choose m := by ring
  have hcoef : (3 * m + 4) * (3 * m + 3) * (3 * m + 2) ≤
      (m + 1) * (2 * m + 3) * (2 * m + 2) * 8 := by
    have : (m + 1) * (2 * m + 3) * (2 * m + 2) * 8 =
        (3 * m + 4) * (3 * m + 3) * (3 * m + 2) + (m + 1) * (5 * m ^ 2 + 26 * m + 24) := by ring
    omega
  have hpos : 0 < (m + 1) * (2 * m + 3) * (2 * m + 2) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc (m + 1) * (2 * m + 3) * (2 * m + 2) * (3 * m + 4).choose (m + 1)
      = (3 * m + 4) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1).choose m := heq
    _ ≤ (m + 1) * (2 * m + 3) * (2 * m + 2) * 8 * (3 * m + 1).choose m :=
        Nat.mul_le_mul_right _ hcoef
    _ = (m + 1) * (2 * m + 3) * (2 * m + 2) * (8 * (3 * m + 1).choose m) := by ring

private lemma choose_step_4_0 (m : ℕ) (hm : 1 ≤ m) :
    8 * (4 * m).choose (2 * m) ≤ (4 * m + 4).choose (2 * m + 2) := by
  have h1 := Nat.add_one_mul_choose_eq (4 * m + 3) (2 * m + 1)
  have h2 := Nat.add_one_mul_choose_eq (4 * m + 2) (2 * m)
  have h3 := Nat.choose_mul_succ_eq (4 * m + 1) (2 * m)
  have h4 := Nat.choose_mul_succ_eq (4 * m) (2 * m)
  rw [show 4 * m + 1 + 1 - 2 * m = 2 * m + 2 by omega] at h3
  rw [show 4 * m + 1 - 2 * m = 2 * m + 1 by omega] at h4
  have heq : (2 * m + 2) * (2 * m + 1) * (2 * m + 2) * (2 * m + 1) * (4 * m + 4).choose (2 * m + 2) =
      (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) := by
    calc (2 * m + 2) * (2 * m + 1) * (2 * m + 2) * (2 * m + 1) * (4 * m + 4).choose (2 * m + 2)
        = (2 * m + 1) * (2 * m + 2) * (2 * m + 1) *
            ((4 * m + 4).choose (2 * m + 2) * (2 * m + 2)) := by ring
      _ = (2 * m + 1) * (2 * m + 2) * (2 * m + 1) *
            ((4 * m + 4) * (4 * m + 3).choose (2 * m + 1)) := by rw [← h1]
      _ = (4 * m + 4) * (2 * m + 2) * (2 * m + 1) *
            ((4 * m + 3).choose (2 * m + 1) * (2 * m + 1)) := by ring
      _ = (4 * m + 4) * (2 * m + 2) * (2 * m + 1) *
            ((4 * m + 3) * (4 * m + 2).choose (2 * m)) := by rw [← h2]
      _ = (4 * m + 4) * (4 * m + 3) * (2 * m + 1) *
            ((4 * m + 2).choose (2 * m) * (2 * m + 2)) := by ring
      _ = (4 * m + 4) * (4 * m + 3) * (2 * m + 1) *
            ((4 * m + 1).choose (2 * m) * (4 * m + 2)) := by rw [← h3]
      _ = (4 * m + 4) * (4 * m + 3) * (4 * m + 2) *
            ((4 * m + 1).choose (2 * m) * (2 * m + 1)) := by ring
      _ = (4 * m + 4) * (4 * m + 3) * (4 * m + 2) *
            ((4 * m).choose (2 * m) * (4 * m + 1)) := by rw [← h4]
      _ = (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) := by ring
  have hcoef : (2 * m + 2) * (2 * m + 1) * (2 * m + 2) * (2 * m + 1) * 8 ≤
      (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) := by
    have : (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) + 4 * (2 * m + 2) * (2 * m + 1) =
        (2 * m + 2) * (2 * m + 1) * (2 * m + 2) * (2 * m + 1) * 8 +
        4 * (2 * m + 2) * (2 * m + 1) * (8 * m ^ 2 + 4 * m) := by ring
    have hge : 1 ≤ 8 * m ^ 2 + 4 * m := by nlinarith
    have hmul := Nat.mul_le_mul_left (4 * (2 * m + 2) * (2 * m + 1)) hge
    omega
  have hpos : 0 < (2 * m + 2) * (2 * m + 1) * (2 * m + 2) * (2 * m + 1) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc (2 * m + 2) * (2 * m + 1) * (2 * m + 2) * (2 * m + 1) * (8 * (4 * m).choose (2 * m))
      = (2 * m + 2) * (2 * m + 1) * (2 * m + 2) * (2 * m + 1) * 8 * (4 * m).choose (2 * m) := by ring
    _ ≤ (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) :=
        Nat.mul_le_mul_right _ hcoef
    _ = (2 * m + 2) * (2 * m + 1) * (2 * m + 2) * (2 * m + 1) * (4 * m + 4).choose (2 * m + 2) :=
        heq.symm

private lemma ineq_J2 (m : ℕ) (hm : 2 ≤ m) :
    2 * (3 * m + 1).choose m < (4 * m).choose (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show 3 * (m + 1) + 1 = 3 * m + 4 by ring,
      show 4 * (m + 1) = 4 * m + 4 by ring, show 2 * (m + 1) = 2 * m + 2 by ring]
    calc 2 * (3 * m + 4).choose (m + 1)
        ≤ 2 * (8 * (3 * m + 1).choose m) := Nat.mul_le_mul_left 2 (choose_step_3_1 m)
      _ = 8 * (2 * (3 * m + 1).choose m) := by ring
      _ < 8 * (4 * m).choose (2 * m) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ ≤ (4 * m + 4).choose (2 * m + 2) := choose_step_4_0 m (by omega)

private lemma choose_step_3_2 (m : ℕ) : (3 * m + 5).choose (m + 1) ≤ 8 * (3 * m + 2).choose m := by
  have h1 := Nat.add_one_mul_choose_eq (3 * m + 4) m
  have h2 := Nat.choose_mul_succ_eq (3 * m + 3) m
  have h3 := Nat.choose_mul_succ_eq (3 * m + 2) m
  rw [show 3 * m + 3 + 1 - m = 2 * m + 4 by omega] at h2
  rw [show 3 * m + 2 + 1 - m = 2 * m + 3 by omega] at h3
  have heq : (m + 1) * (2 * m + 4) * (2 * m + 3) * (3 * m + 5).choose (m + 1) =
      (3 * m + 5) * (3 * m + 4) * (3 * m + 3) * (3 * m + 2).choose m := by
    calc (m + 1) * (2 * m + 4) * (2 * m + 3) * (3 * m + 5).choose (m + 1)
        = (2 * m + 4) * (2 * m + 3) * ((3 * m + 5).choose (m + 1) * (m + 1)) := by ring
      _ = (2 * m + 4) * (2 * m + 3) * ((3 * m + 5) * (3 * m + 4).choose m) := by rw [← h1]
      _ = (3 * m + 5) * (2 * m + 3) * ((3 * m + 4).choose m * (2 * m + 4)) := by ring
      _ = (3 * m + 5) * (2 * m + 3) * ((3 * m + 3).choose m * (3 * m + 4)) := by rw [← h2]
      _ = (3 * m + 5) * (3 * m + 4) * ((3 * m + 3).choose m * (2 * m + 3)) := by ring
      _ = (3 * m + 5) * (3 * m + 4) * ((3 * m + 2).choose m * (3 * m + 3)) := by rw [← h3]
      _ = (3 * m + 5) * (3 * m + 4) * (3 * m + 3) * (3 * m + 2).choose m := by ring
  have hcoef : (3 * m + 5) * (3 * m + 4) * (3 * m + 3) ≤
      (m + 1) * (2 * m + 4) * (2 * m + 3) * 8 := by
    have : (m + 1) * (2 * m + 4) * (2 * m + 3) * 8 =
        (3 * m + 5) * (3 * m + 4) * (3 * m + 3) + (m + 1) * (5 * m ^ 2 + 31 * m + 36) := by ring
    omega
  have hpos : 0 < (m + 1) * (2 * m + 4) * (2 * m + 3) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc (m + 1) * (2 * m + 4) * (2 * m + 3) * (3 * m + 5).choose (m + 1)
      = (3 * m + 5) * (3 * m + 4) * (3 * m + 3) * (3 * m + 2).choose m := heq
    _ ≤ (m + 1) * (2 * m + 4) * (2 * m + 3) * 8 * (3 * m + 2).choose m :=
        Nat.mul_le_mul_right _ hcoef
    _ = (m + 1) * (2 * m + 4) * (2 * m + 3) * (8 * (3 * m + 2).choose m) := by ring

private lemma choose_step_4_1 (m : ℕ) :
    8 * (4 * m + 1).choose (2 * m) ≤ (4 * m + 5).choose (2 * m + 2) := by
  have h1 := Nat.add_one_mul_choose_eq (4 * m + 4) (2 * m + 1)
  have h2 := Nat.add_one_mul_choose_eq (4 * m + 3) (2 * m)
  have h3 := Nat.choose_mul_succ_eq (4 * m + 2) (2 * m)
  have h4 := Nat.choose_mul_succ_eq (4 * m + 1) (2 * m)
  rw [show 4 * m + 2 + 1 - 2 * m = 2 * m + 3 by omega] at h3
  rw [show 4 * m + 1 + 1 - 2 * m = 2 * m + 2 by omega] at h4
  have heq : (2 * m + 2) * (2 * m + 1) * (2 * m + 3) * (2 * m + 2) * (4 * m + 5).choose (2 * m + 2) =
      (4 * m + 5) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1).choose (2 * m) := by
    calc (2 * m + 2) * (2 * m + 1) * (2 * m + 3) * (2 * m + 2) * (4 * m + 5).choose (2 * m + 2)
        = (2 * m + 1) * (2 * m + 3) * (2 * m + 2) *
            ((4 * m + 5).choose (2 * m + 2) * (2 * m + 2)) := by ring
      _ = (2 * m + 1) * (2 * m + 3) * (2 * m + 2) *
            ((4 * m + 5) * (4 * m + 4).choose (2 * m + 1)) := by rw [← h1]
      _ = (4 * m + 5) * (2 * m + 3) * (2 * m + 2) *
            ((4 * m + 4).choose (2 * m + 1) * (2 * m + 1)) := by ring
      _ = (4 * m + 5) * (2 * m + 3) * (2 * m + 2) *
            ((4 * m + 4) * (4 * m + 3).choose (2 * m)) := by rw [← h2]
      _ = (4 * m + 5) * (4 * m + 4) * (2 * m + 2) *
            ((4 * m + 3).choose (2 * m) * (2 * m + 3)) := by ring
      _ = (4 * m + 5) * (4 * m + 4) * (2 * m + 2) *
            ((4 * m + 2).choose (2 * m) * (4 * m + 3)) := by rw [← h3]
      _ = (4 * m + 5) * (4 * m + 4) * (4 * m + 3) *
            ((4 * m + 2).choose (2 * m) * (2 * m + 2)) := by ring
      _ = (4 * m + 5) * (4 * m + 4) * (4 * m + 3) *
            ((4 * m + 1).choose (2 * m) * (4 * m + 2)) := by rw [← h4]
      _ = (4 * m + 5) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1).choose (2 * m) := by
          ring
  have hcoef : (2 * m + 2) * (2 * m + 1) * (2 * m + 3) * (2 * m + 2) * 8 ≤
      (4 * m + 5) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) := by
    have : (4 * m + 5) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) =
        (2 * m + 2) * (2 * m + 1) * (2 * m + 3) * (2 * m + 2) * 8 +
        4 * (2 * m + 2) * (2 * m + 1) * (8 * m ^ 2 + 12 * m + 3) := by ring
    omega
  have hpos : 0 < (2 * m + 2) * (2 * m + 1) * (2 * m + 3) * (2 * m + 2) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc (2 * m + 2) * (2 * m + 1) * (2 * m + 3) * (2 * m + 2) * (8 * (4 * m + 1).choose (2 * m))
      = (2 * m + 2) * (2 * m + 1) * (2 * m + 3) * (2 * m + 2) * 8 * (4 * m + 1).choose (2 * m) := by
          ring
    _ ≤ (4 * m + 5) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1).choose (2 * m) :=
        Nat.mul_le_mul_right _ hcoef
    _ = (2 * m + 2) * (2 * m + 1) * (2 * m + 3) * (2 * m + 2) * (4 * m + 5).choose (2 * m + 2) :=
        heq.symm

private lemma ineq_J4 (m : ℕ) (hm : 3 ≤ m) :
    6 * (3 * m + 2).choose m < (4 * m + 1).choose (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show 3 * (m + 1) + 2 = 3 * m + 5 by ring,
      show 4 * (m + 1) + 1 = 4 * m + 5 by ring, show 2 * (m + 1) = 2 * m + 2 by ring]
    calc 6 * (3 * m + 5).choose (m + 1)
        ≤ 6 * (8 * (3 * m + 2).choose m) := Nat.mul_le_mul_left 6 (choose_step_3_2 m)
      _ = 8 * (6 * (3 * m + 2).choose m) := by ring
      _ < 8 * (4 * m + 1).choose (2 * m) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ ≤ (4 * m + 5).choose (2 * m + 2) := choose_step_4_1 m

/-! ### Part 4: Main proof -/

private lemma coprime_choose_of_no_small_prime {n k a b : ℕ}
    (hba : b ≤ a) (ha : 2 * a ≤ n)
    (hno : ∀ p, p.Prime → p ∣ n.choose k → n < 2 * p) :
    Nat.Coprime (a.choose b) (n.choose k) := by
  by_contra hnc
  set g := Nat.gcd (a.choose b) (n.choose k)
  have hg1 : g ≠ 1 := hnc
  set p := g.minFac
  have hp : p.Prime := Nat.minFac_prime hg1
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpa : p ∣ a.choose b := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ n.choose k := hpg.trans (Nat.gcd_dvd_right _ _)
  have ha0 : a.choose b ≠ 0 := (Nat.choose_pos hba).ne'
  have hpos : 0 < (a.choose b).factorization p := hp.factorization_pos_of_dvd ha0 hpa
  have hle : p ≤ a := by
    by_contra hgt
    have := Nat.factorization_choose_eq_zero_of_lt (k := b) (by omega : a < p)
    omega
  have := hno p hp hpn
  omega

private lemma erdos_384_half (n k : ℕ) (hk : 2 ≤ k) (h2k : 2 * k ≤ n) (h73 : (n, k) ≠ (7, 3)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p ≤ n := by
  by_contra hcon
  have hno : ∀ p, p.Prime → p ∣ n.choose k → n < 2 * p := by
    intro p hp hpd
    by_contra hle
    exact hcon ⟨p, hp, hpd, not_lt.1 hle⟩
  rcases Nat.even_or_odd' n with ⟨A', rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' k with ⟨B', rfl | rfl⟩
  · -- Case 1: n = 2 * A', k = 2 * B'
    have hB1 : 1 ≤ B' := by omega
    have hBA : 2 * B' ≤ A' := by omega
    have hdvd := dvd_I1 (A := A') (B := B') (by omega)
    have hcop := coprime_choose_of_no_small_prime (a := A') (b := B') (by omega) (by omega) hno
    have hdvd' : A'.choose B' ∣ (2 * B').choose B' := hcop.dvd_of_dvd_mul_left hdvd
    have hle : A'.choose B' ≤ (2 * B').choose B' :=
      Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd'
    have hAeq : A' = 2 * B' := by
      by_contra hne
      have := choose_strictMono_left hB1 (by omega : B' ≤ 2 * B') (by omega : 2 * B' < A')
      omega
    subst hAeq
    have h2 := two_dvd_central (2 * B') (by omega)
    rw [show 2 * (2 * B') = 2 * (2 * B') by rfl] at h2
    have := hno 2 Nat.prime_two h2
    omega
  · -- Case 3: n = 2 * A', k = 2 * B' + 1
    have hB1 : 1 ≤ B' := by omega
    have hBA : 2 * B' + 1 ≤ A' := by omega
    have hdvd := dvd_I3 (A := A') (B := B') (by omega)
    have hcop := coprime_choose_of_no_small_prime (a := A') (b := B' + 1) (by omega) (by omega) hno
    have hdvd' : A'.choose (B' + 1) ∣ (2 * B' + 1).choose B' := hcop.dvd_of_dvd_mul_left hdvd
    rw [show (2 * B' + 1).choose B' = (2 * B' + 1).choose (B' + 1) by
      rw [← Nat.choose_symm (by omega : B' ≤ 2 * B' + 1)]; congr 1; omega] at hdvd'
    have hle : A'.choose (B' + 1) ≤ (2 * B' + 1).choose (B' + 1) :=
      Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd'
    have hAeq : A' = 2 * B' + 1 := by
      by_contra hne
      have := choose_strictMono_left (by omega : 1 ≤ B' + 1) (by omega : B' + 1 ≤ 2 * B' + 1)
        (by omega : 2 * B' + 1 < A')
      omega
    subst hAeq
    have h2 := two_dvd_central (2 * B' + 1) (by omega)
    have := hno 2 Nat.prime_two h2
    omega
  · -- Case 2: n = 2 * A' + 1, k = 2 * B'
    have hB1 : 1 ≤ B' := by omega
    have hBA : 2 * B' ≤ A' := by omega
    have hdvd := dvd_I2 (A := A') (B := B') (by omega)
    have hcop := coprime_choose_of_no_small_prime (a := A') (b := B') (by omega) (by omega) hno
    have hdvd' : A'.choose B' ∣ (2 * B').choose B' := hcop.dvd_of_dvd_mul_left hdvd
    have hle : A'.choose B' ≤ (2 * B').choose B' :=
      Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd'
    have hAeq : A' = 2 * B' := by
      by_contra hne
      have := choose_strictMono_left hB1 (by omega : B' ≤ 2 * B') (by omega : 2 * B' < A')
      omega
    subst hAeq
    have hrec := Nat.choose_mul_succ_eq (4 * B') (2 * B')
    rw [show 4 * B' + 1 - 2 * B' = 2 * B' + 1 by omega] at hrec
    have h2c : 2 ∣ (4 * B').choose (2 * B') := by
      rw [show 4 * B' = 2 * (2 * B') by ring]; exact two_dvd_central (2 * B') (by omega)
    have h2mul : 2 ∣ (4 * B' + 1).choose (2 * B') * (2 * B' + 1) := by
      rw [← hrec]; exact dvd_mul_of_dvd_left h2c _
    have hcop2 : Nat.Coprime 2 (2 * B' + 1) := by
      rw [Nat.coprime_comm]; exact Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))
    have h2d : 2 ∣ (4 * B' + 1).choose (2 * B') := hcop2.dvd_of_dvd_mul_right h2mul
    have := hno 2 Nat.prime_two (by rwa [show 2 * (2 * B') + 1 = 4 * B' + 1 by ring])
    omega
  · -- Case 4: n = 2 * A' + 1, k = 2 * B' + 1
    have hB1 : 1 ≤ B' := by omega
    have hBA : 2 * B' + 1 ≤ A' := by omega
    have hdvd := dvd_I4 (A := A') (B := B') (by omega)
    have hcop := coprime_choose_of_no_small_prime (a := A') (b := B') (by omega) (by omega) hno
    have hdvd' : A'.choose B' ∣ (2 * B' + 2).choose (B' + 1) := hcop.dvd_of_dvd_mul_left hdvd
    by_cases hB_eq1 : B' = 1
    · subst hB_eq1
      simp only [Nat.choose_one_right] at hdvd'
      have hA6 : A' ∣ 6 := by simpa [show (2 * 1 + 2).choose (1 + 1) = 6 by decide] using hdvd'
      have hAle6 : A' ≤ 6 := Nat.le_of_dvd (by norm_num) hA6
      have hA36 : A' = 3 ∨ A' = 6 := by
        interval_cases A' <;> simp_all
      rcases hA36 with rfl | rfl
      · exact h73 rfl
      · have h2 : 2 ∣ (13 : ℕ).choose 3 := by decide
        have := hno 2 Nat.prime_two h2
        omega
    · have hB2 : 2 ≤ B' := by omega
      have hAeq : A' = 2 * B' + 1 := by
        by_contra hne
        by_cases hA2 : A' = 2 * B' + 2
        · subst hA2
          obtain ⟨q, hq⟩ := hdvd'
          have hstep := Nat.choose_succ_right_eq (2 * B' + 2) B'
          rw [show 2 * B' + 2 - B' = B' + 2 by omega] at hstep
          have heq : (2 * B' + 2).choose B' * (B' + 2) =
              (2 * B' + 2).choose B' * (q * (B' + 1)) := by
            calc (2 * B' + 2).choose B' * (B' + 2)
                = (2 * B' + 2).choose (B' + 1) * (B' + 1) := hstep.symm
              _ = (2 * B' + 2).choose B' * q * (B' + 1) := by rw [hq]
              _ = (2 * B' + 2).choose B' * (q * (B' + 1)) := by ring
          have hqeq : B' + 2 = q * (B' + 1) :=
            Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) heq
          have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
          rcases this with rfl | rfl | hq2 <;> nlinarith
        · have hA3 : 2 * B' + 3 ≤ A' := by omega
          have h1 := Nat.choose_succ_right_eq (2 * B' + 2) B'
          have h2 := Nat.choose_mul_succ_eq (2 * B' + 2) B'
          rw [show 2 * B' + 2 - B' = B' + 2 by omega] at h1
          rw [show 2 * B' + 2 + 1 - B' = B' + 3 by omega] at h2
          have hlt : (2 * B' + 2).choose (B' + 1) < (2 * B' + 3).choose B' := by
            have hmul : (B' + 2) * (B' + 3) * (2 * B' + 3).choose B' =
                (2 * B' + 3) * (B' + 1) * (2 * B' + 2).choose (B' + 1) := by
              calc (B' + 2) * (B' + 3) * (2 * B' + 3).choose B'
                  = (B' + 2) * ((2 * B' + 3).choose B' * (B' + 3)) := by ring
                _ = (B' + 2) * ((2 * B' + 2).choose B' * (2 * B' + 3)) := by rw [← h2]
                _ = (2 * B' + 3) * ((2 * B' + 2).choose B' * (B' + 2)) := by ring
                _ = (2 * B' + 3) * ((2 * B' + 2).choose (B' + 1) * (B' + 1)) := by rw [← h1]
                _ = (2 * B' + 3) * (B' + 1) * (2 * B' + 2).choose (B' + 1) := by ring
            have hcoef : (B' + 2) * (B' + 3) < (2 * B' + 3) * (B' + 1) := by nlinarith
            have hpos := Nat.choose_pos (show B' + 1 ≤ 2 * B' + 2 by omega)
            have hstrict : (B' + 2) * (B' + 3) * (2 * B' + 2).choose (B' + 1) <
                (B' + 2) * (B' + 3) * (2 * B' + 3).choose B' := by
              rw [hmul]; exact Nat.mul_lt_mul_of_pos_right hcoef hpos
            exact Nat.lt_of_mul_lt_mul_left hstrict
          have hle1 : (2 * B' + 3).choose B' ≤ A'.choose B' := Nat.choose_le_choose B' hA3
          have hle2 : A'.choose B' ≤ (2 * B' + 2).choose (B' + 1) :=
            Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd'
          omega
      subst hAeq
      -- Now n = 4 * B' + 3, k = 2 * B' + 1, with 2 ≤ B'.
      -- Let M = 2 * B' + 2 (even, ≥ 6), and split on M % 6 ∈ {0, 2, 4}.
      have hmod : (B' + 1) % 3 = 0 ∨ (B' + 1) % 3 = 1 ∨ (B' + 1) % 3 = 2 := by omega
      set m := (B' + 1) / 3
      rcases hmod with hm0 | hm1 | hm2
      · -- B' + 1 = 3 * m, so M = 6 * m, n = 12 * m - 1, k = 6 * m - 1
        have hBm : B' = 3 * m - 1 := by omega
        have hm1' : 1 ≤ m := by omega
        by_cases hmeq1 : m = 1
        · have hBval : B' = 2 := by omega
          subst hBval
          have h2 : 2 ∣ (11 : ℕ).choose 5 := by decide
          have := hno 2 Nat.prime_two h2
          omega
        · have hm2' : 2 ≤ m := by omega
          have hn_eq : 2 * (2 * B' + 1) + 1 = 12 * m - 1 := by omega
          have hk_eq : 2 * B' + 1 = 6 * m - 1 := by omega
          have hJ := dvd_J0 m
          have h2p := two_mul_choose_pred (6 * m) (by omega)
          rw [show 2 * (6 * m) = 12 * m by ring] at h2p
          rw [← h2p, ← hn_eq, ← hk_eq] at hJ
          have hJ' : (4 * m).choose (2 * m) ∣
              (2 * (2 * B' + 1) + 1).choose (2 * B' + 1) * (2 * (3 * m).choose m) := by
            simpa [mul_left_comm, mul_assoc] using hJ
          have hcop' := coprime_choose_of_no_small_prime (a := 4 * m) (b := 2 * m)
            (by omega) (by omega) hno
          have hdvd2 : (4 * m).choose (2 * m) ∣ 2 * (3 * m).choose m :=
            hcop'.dvd_of_dvd_mul_left hJ'
          have hle := Nat.le_of_dvd (Nat.mul_pos (by norm_num) (Nat.choose_pos (by omega))) hdvd2
          have hlt := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.choose_le_choose m (by omega : 3 * m ≤ 3 * m + 1)))
            (ineq_J2 m hm2')
          omega
      · -- B' + 1 = 3 * m + 1, so M = 6 * m + 2, n = 12 * m + 3, k = 6 * m + 1
        have hBm : B' = 3 * m := by omega
        have hm1' : 1 ≤ m := by omega
        by_cases hmeq1 : m = 1
        · have hBval : B' = 3 := by omega
          subst hBval
          have h3 : 3 ∣ (15 : ℕ).choose 7 := by decide
          have := hno 3 Nat.prime_three h3
          omega
        · have hm2' : 2 ≤ m := by omega
          have hn_eq : 2 * (2 * B' + 1) + 1 = 12 * m + 3 := by omega
          have hk_eq : 2 * B' + 1 = 6 * m + 1 := by omega
          have hJ := dvd_J2 m
          have h2p := two_mul_choose_pred (6 * m + 2) (by omega)
          rw [show 2 * (6 * m + 2) = 12 * m + 4 by ring,
            show 12 * m + 4 - 1 = 12 * m + 3 by omega,
            show 6 * m + 2 - 1 = 6 * m + 1 by omega] at h2p
          rw [← h2p, ← hn_eq, ← hk_eq] at hJ
          have hJ' : (4 * m).choose (2 * m) ∣
              (2 * (2 * B' + 1) + 1).choose (2 * B' + 1) * (2 * (3 * m + 1).choose m) := by
            simpa [mul_left_comm, mul_assoc] using hJ
          have hcop' := coprime_choose_of_no_small_prime (a := 4 * m) (b := 2 * m)
            (by omega) (by omega) hno
          have hdvd2 : (4 * m).choose (2 * m) ∣ 2 * (3 * m + 1).choose m :=
            hcop'.dvd_of_dvd_mul_left hJ'
          have hle := Nat.le_of_dvd (Nat.mul_pos (by norm_num) (Nat.choose_pos (by omega))) hdvd2
          have hlt := ineq_J2 m hm2'
          omega
      · -- B' + 1 = 3 * m + 2, so M = 6 * m + 4, n = 12 * m + 7, k = 6 * m + 3
        have hBm : B' = 3 * m + 1 := by omega
        have hm1' : 1 ≤ m := by omega
        by_cases hmeq1 : m = 1
        · have hBval : B' = 4 := by omega
          subst hBval
          have h2 : 2 ∣ (19 : ℕ).choose 9 := by decide
          have := hno 2 Nat.prime_two h2
          omega
        · by_cases hmeq2 : m = 2
          · have hBval : B' = 7 := by omega
            subst hBval
            have h3 : 3 ∣ (31 : ℕ).choose 15 := by decide
            have := hno 3 Nat.prime_three h3
            omega
          · have hm3' : 3 ≤ m := by omega
            have hn_eq : 2 * (2 * B' + 1) + 1 = 12 * m + 7 := by omega
            have hk_eq : 2 * B' + 1 = 6 * m + 3 := by omega
            have hJ := dvd_J4 m
            have h2p := two_mul_choose_pred (6 * m + 4) (by omega)
            rw [show 2 * (6 * m + 4) = 12 * m + 8 by ring,
              show 12 * m + 8 - 1 = 12 * m + 7 by omega,
              show 6 * m + 4 - 1 = 6 * m + 3 by omega] at h2p
            rw [← h2p, ← hn_eq, ← hk_eq] at hJ
            have hJ' : (4 * m + 1).choose (2 * m) ∣
                (2 * (2 * B' + 1) + 1).choose (2 * B' + 1) * (6 * (3 * m + 2).choose m) := by
              have : 3 * (2 * (2 * (2 * B' + 1) + 1).choose (2 * B' + 1)) * (3 * m + 2).choose m =
                  (2 * (2 * B' + 1) + 1).choose (2 * B' + 1) * (6 * (3 * m + 2).choose m) := by ring
              rwa [this] at hJ
            have hcop' := coprime_choose_of_no_small_prime (a := 4 * m + 1) (b := 2 * m)
              (by omega) (by omega) hno
            have hdvd6 : (4 * m + 1).choose (2 * m) ∣ 6 * (3 * m + 2).choose m :=
              hcop'.dvd_of_dvd_mul_left hJ'
            have hle := Nat.le_of_dvd (Nat.mul_pos (by norm_num) (Nat.choose_pos (by omega))) hdvd6
            have hlt := ineq_J4 m hm3'
            omega

theorem erdos_384 (n k : ℕ) (hk : 1 < k) (hkn : k < n - 1) (h₃ : (n, k) ≠ (7, 3))
    (h₄ : (n, k) ≠ (7, 4)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p ≤ n := by
  by_cases h2k : 2 * k ≤ n
  · exact erdos_384_half n k (by omega) h2k h₃
  · have hsym := Nat.choose_symm (show k ≤ n by omega)
    have h73' : (n, n - k) ≠ (7, 3) := by
      intro h
      have hn : n = 7 := congrArg Prod.fst h
      have hk' : n - k = 3 := congrArg Prod.snd h
      exact h₄ (Prod.ext hn (by omega))
    obtain ⟨p, hp, hpd, h2p⟩ := erdos_384_half n (n - k) (by omega) (by omega) h73'
    rw [hsym] at hpd
    exact ⟨p, hp, hpd, h2p⟩

end Erdos384
