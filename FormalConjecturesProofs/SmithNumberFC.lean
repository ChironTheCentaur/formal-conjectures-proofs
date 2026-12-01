module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace SmithNumber

def digitSum (b n : ℕ) : ℕ :=
  (Nat.digits b n).sum

def primeFactorsDigitSum (b n : ℕ) : ℕ :=
  (n.primeFactorsList.map (digitSum b)).sum

def IsSmithNumber (b n : ℕ) : Prop :=
  2 ≤ b ∧ n.Composite ∧ digitSum b n = primeFactorsDigitSum b n

private lemma digitSum_zero : digitSum 10 0 = 0 := by
  simp [digitSum]

private lemma digitSum_add_ten_mul (q r : ℕ) (hr : r < 10) :
    digitSum 10 (r + 10 * q) = r + digitSum 10 q := by
  by_cases h : r = 0 ∧ q = 0
  · rcases h with ⟨rfl, rfl⟩
    simp [digitSum]
  · have hne : r ≠ 0 ∨ q ≠ 0 := by tauto
    unfold digitSum
    rw [Nat.digits_add 10 (by omega) r q hr hne, List.sum_cons]

private lemma digitSum_mul_ten (n : ℕ) : digitSum 10 (10 * n) = digitSum 10 n := by
  simpa using digitSum_add_ten_mul n 0 (by omega)

private lemma digitSum_mul_ten_pow (n e : ℕ) : digitSum 10 (n * 10 ^ e) = digitSum 10 n := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (n * 10 ^ e) 10, digitSum_mul_ten, ih]

private lemma digitSum_add_mul_ten_pow (a : ℕ) :
    ∀ k b : ℕ, b < 10 ^ k → digitSum 10 (b + a * 10 ^ k) = digitSum 10 b + digitSum 10 a := by
  intro k
  induction k with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp [digitSum_zero]
  | succ k ih =>
    intro b hb
    have hq : b / 10 < 10 ^ k := by
      have : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
      omega
    have hsplit : b + a * 10 ^ (k + 1) = b % 10 + 10 * (b / 10 + a * 10 ^ k) := by
      have hdiv : b % 10 + 10 * (b / 10) = b := Nat.mod_add_div b 10
      have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
      conv_lhs => rw [← hdiv, hpow]
      ring
    have hb_split : digitSum 10 b = b % 10 + digitSum 10 (b / 10) := by
      conv_lhs => rw [← Nat.mod_add_div b 10]
      exact digitSum_add_ten_mul (b / 10) (b % 10) (Nat.mod_lt b (by omega))
    rw [hsplit, digitSum_add_ten_mul _ _ (Nat.mod_lt b (by omega)), ih (b / 10) hq, hb_split]
    omega

private lemma digitSum_complement :
    ∀ k x : ℕ, x < 10 ^ k → digitSum 10 (10 ^ k - 1 - x) + digitSum 10 x = 9 * k := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [digitSum_zero]
  | succ k ih =>
    intro x hx
    have hpow_pos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
    have hq : x / 10 < 10 ^ k := by omega
    have hr : x % 10 < 10 := Nat.mod_lt x (by omega)
    have hdiv : x % 10 + 10 * (x / 10) = x := Nat.mod_add_div x 10
    have hcomp : 10 ^ (k + 1) - 1 - x = (9 - x % 10) + 10 * (10 ^ k - 1 - x / 10) := by
      omega
    have hx_sum : digitSum 10 x = x % 10 + digitSum 10 (x / 10) := by
      conv_lhs => rw [← Nat.mod_add_div x 10]
      exact digitSum_add_ten_mul (x / 10) (x % 10) hr
    rw [hcomp, digitSum_add_ten_mul _ _ (by omega), hx_sum]
    have hih := ih (x / 10) hq
    omega

private lemma digitSum_mul_ten_pow_sub_one (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m < 10 ^ k) :
    digitSum 10 (m * (10 ^ k - 1)) = 9 * k := by
  have hpow_pos : 1 ≤ 10 ^ k := by omega
  have hrew : m * (10 ^ k - 1) = (10 ^ k - 1 - (m - 1)) + (m - 1) * 10 ^ k := by
    zify [hpow_pos, hm1, (show m - 1 ≤ 10 ^ k - 1 by omega)]
    ring
  rw [hrew, digitSum_add_mul_ten_pow (m - 1) k (10 ^ k - 1 - (m - 1)) (by omega)]
  exact digitSum_complement k (m - 1) (by omega)

private lemma primeFactorsDigitSum_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeFactorsDigitSum 10 (a * b) = primeFactorsDigitSum 10 a + primeFactorsDigitSum 10 b := by
  unfold primeFactorsDigitSum
  have hperm := (Nat.perm_primeFactorsList_mul ha hb).map (digitSum 10)
  rw [hperm.sum_eq, List.map_append, List.sum_append]

private lemma primeFactorsDigitSum_one : primeFactorsDigitSum 10 1 = 0 := by
  simp [primeFactorsDigitSum]

private lemma primeFactorsDigitSum_of_prime {p : ℕ} (hp : p.Prime) :
    primeFactorsDigitSum 10 p = digitSum 10 p := by
  rw [primeFactorsDigitSum, Nat.primeFactorsList_prime hp, List.map_singleton, List.sum_singleton]

private lemma primeFactorsDigitSum_ten_pow (e : ℕ) :
    primeFactorsDigitSum 10 (10 ^ e) = 7 * e := by
  induction e with
  | zero => simpa using primeFactorsDigitSum_one
  | succ e ih =>
    rw [pow_succ, primeFactorsDigitSum_mul (by positivity) (by omega), ih]
    have h10 : primeFactorsDigitSum 10 10 = 7 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, primeFactorsDigitSum_mul (by omega) (by omega),
          primeFactorsDigitSum_of_prime (by decide), primeFactorsDigitSum_of_prime (by decide)]
      decide
    omega

private lemma ten_pow_digitSum_le_succ_pow :
    ∀ n : ℕ, 10 ^ digitSum 10 n ≤ (n + 1) ^ 9 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 10
    · interval_cases n <;> decide
    · have hq_pos : 1 ≤ n / 10 := by omega
      have hq_lt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      have hr : n % 10 < 10 := Nat.mod_lt n (by omega)
      have hds : digitSum 10 n = n % 10 + digitSum 10 (n / 10) := by
        conv_lhs => rw [← Nat.mod_add_div n 10]
        exact digitSum_add_ten_mul (n / 10) (n % 10) hr
      have hih : 10 ^ digitSum 10 (n / 10) ≤ (n / 10 + 1) ^ 9 := ih (n / 10) hq_lt
      rw [hds, pow_add]
      have hstep : 10 ^ (n % 10) * (n / 10 + 1) ^ 9 ≤ (n + 1) ^ 9 := by
        set q := n / 10
        set r := n % 10
        have hn_eq : n = 10 * q + r := by omega
        rw [hn_eq]
        by_cases hr9 : r = 9
        · rw [hr9, ← mul_pow]
          exact Nat.pow_le_pow_left (by omega) 9
        · have hr8 : r ≤ 8 := by omega
          have hlin : (11 + r) * (q + 1) ≤ 2 * (10 * q + r + 1) := by
            have : (9 - r) * (q - 1) ≥ 0 := Nat.zero_le _
            zify [hq_pos, (show r ≤ 9 by omega)] at this ⊢
            nlinarith
          have hnum : 10 ^ r * 2 ^ 9 ≤ (11 + r) ^ 9 := by
            interval_cases r <;> norm_num
          have hmul : 2 ^ 9 * (10 ^ r * (q + 1) ^ 9) ≤ 2 ^ 9 * (10 * q + r + 1) ^ 9 := by
            calc 2 ^ 9 * (10 ^ r * (q + 1) ^ 9)
                = (10 ^ r * 2 ^ 9) * (q + 1) ^ 9 := by ring
              _ ≤ (11 + r) ^ 9 * (q + 1) ^ 9 := Nat.mul_le_mul_right _ hnum
              _ = ((11 + r) * (q + 1)) ^ 9 := by rw [← mul_pow]
              _ ≤ (2 * (10 * q + r + 1)) ^ 9 := Nat.pow_le_pow_left hlin 9
              _ = 2 ^ 9 * (10 * q + r + 1) ^ 9 := by rw [mul_pow]
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      calc 10 ^ (n % 10) * 10 ^ digitSum 10 (n / 10)
          ≤ 10 ^ (n % 10) * (n / 10 + 1) ^ 9 := Nat.mul_le_mul_left _ hih
        _ ≤ (n + 1) ^ 9 := hstep

private lemma small_non_mul9_bound :
    ∀ n : Fin 100, 2 ≤ n.val → n.val % 9 ≠ 0 → 10 ^ digitSum 10 n.val ≤ n.val ^ 9 := by
  decide

private lemma ten_pow_digitSum_le_pow :
    ∀ n : ℕ, 2 ≤ n → ¬ 9 ∣ n → 10 ^ digitSum 10 n ≤ n ^ 9 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h9
    by_cases hlt : n < 100
    · exact small_non_mul9_bound ⟨n, hlt⟩ hn (fun hm => h9 (Nat.dvd_of_mod_eq_zero hm))
    · have hq10 : 10 ≤ n / 10 := by omega
      have hq_lt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      have hr : n % 10 < 10 := Nat.mod_lt n (by omega)
      have hds : digitSum 10 n = n % 10 + digitSum 10 (n / 10) := by
        conv_lhs => rw [← Nat.mod_add_div n 10]
        exact digitSum_add_ten_mul (n / 10) (n % 10) hr
      rw [hds, pow_add]
      set q := n / 10
      set r := n % 10
      have h10q_le : 10 * q ≤ n := by omega
      by_cases h9q : 9 ∣ q
      · have hr8 : r ≤ 8 := by
          by_contra h
          have hr9 : r = 9 := by omega
          apply h9
          rcases h9q with ⟨t, ht⟩
          refine ⟨10 * t + 1, ?_⟩
          omega
        have hq_succ := ten_pow_digitSum_le_succ_pow q
        have h11 : 10 * (q + 1) ≤ 11 * q := by omega
        have hq_bound : (q + 1) ^ 9 ≤ 10 * q ^ 9 := by
          have h10_9 : 10 ^ 9 * (q + 1) ^ 9 ≤ 10 ^ 9 * (10 * q ^ 9) := by
            calc 10 ^ 9 * (q + 1) ^ 9
                = (10 * (q + 1)) ^ 9 := by rw [← mul_pow]
              _ ≤ (11 * q) ^ 9 := Nat.pow_le_pow_left h11 9
              _ = 11 ^ 9 * q ^ 9 := by rw [mul_pow]
              _ ≤ (10 ^ 9 * 10) * q ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
              _ = 10 ^ 9 * (10 * q ^ 9) := by ring
          exact Nat.le_of_mul_le_mul_left h10_9 (by positivity)
        calc 10 ^ r * 10 ^ digitSum 10 q
            ≤ 10 ^ 8 * (q + 1) ^ 9 :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hr8) hq_succ
          _ ≤ 10 ^ 8 * (10 * q ^ 9) := Nat.mul_le_mul_left _ hq_bound
          _ = (10 * q) ^ 9 := by ring
          _ ≤ n ^ 9 := Nat.pow_le_pow_left h10q_le 9
      · have hih := ih q hq_lt (by omega) h9q
        calc 10 ^ r * 10 ^ digitSum 10 q
            ≤ 10 ^ 9 * q ^ 9 :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hih
          _ = (10 * q) ^ 9 := by ring
          _ ≤ n ^ 9 := Nat.pow_le_pow_left h10q_le 9

private lemma ten_pow_list_digitSum_le (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    10 ^ (l.map (digitSum 10)).sum ≤ l.prod ^ 9 := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    have hp : p.Prime := hl p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hl q (by simp [hq])
    have hp9 : ¬ 9 ∣ p := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd 9 hd with h | h
      · omega
      · have : Nat.Prime 9 := h ▸ hp
        exact absurd this (by decide)
    have h1 : 10 ^ digitSum 10 p ≤ p ^ 9 := ten_pow_digitSum_le_pow p hp.two_le hp9
    have h2 : 10 ^ (ps.map (digitSum 10)).sum ≤ ps.prod ^ 9 := ih hps
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, mul_pow]
    exact Nat.mul_le_mul h1 h2

private lemma ten_pow_primeFactorsDigitSum_le (N : ℕ) (hN : N ≠ 0) :
    10 ^ primeFactorsDigitSum 10 N ≤ N ^ 9 := by
  unfold primeFactorsDigitSum
  have h := ten_pow_list_digitSum_le N.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
  rwa [Nat.prod_primeFactorsList hN] at h

private lemma dvd_99_ten_pow_two_mul (j : ℕ) : 99 ∣ 10 ^ (2 * j) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases ih with ⟨t, ht⟩
    have hpow_pos : 1 ≤ 10 ^ (2 * j) := Nat.one_le_pow _ 10 (by omega)
    refine ⟨100 * t + 1, ?_⟩
    have h1 : 10 ^ (2 * (j + 1)) = 100 * 10 ^ (2 * j) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
      ring
    omega

private lemma primeFactorsDigitSum_ten_pow_sub_one_le (j : ℕ) (hj : 1 ≤ j) :
    primeFactorsDigitSum 10 (10 ^ (2 * j) - 1) + 10 ≤ 9 * (2 * j) := by
  set k := 2 * j
  have hk2 : 2 ≤ k := by omega
  have hpow_ge : 100 ≤ 10 ^ k := by
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) hk2
  have hdvd : 99 ∣ 10 ^ k - 1 := dvd_99_ten_pow_two_mul j
  set N := (10 ^ k - 1) / 99
  have h99N : 99 * N = 10 ^ k - 1 := Nat.mul_div_cancel' hdvd
  have hN_ne : N ≠ 0 := by omega
  have hboundN := ten_pow_primeFactorsDigitSum_le N hN_ne
  have h10_17 : 10 ^ 17 < 99 ^ 9 := by norm_num
  have hlt : 10 ^ (17 + primeFactorsDigitSum 10 N) < 10 ^ (9 * k) := by
    calc 10 ^ (17 + primeFactorsDigitSum 10 N)
        = 10 ^ 17 * 10 ^ primeFactorsDigitSum 10 N := by rw [pow_add]
      _ < 99 ^ 9 * 10 ^ primeFactorsDigitSum 10 N :=
          Nat.mul_lt_mul_of_pos_right h10_17 (by positivity)
      _ ≤ 99 ^ 9 * N ^ 9 := Nat.mul_le_mul_left _ hboundN
      _ = (99 * N) ^ 9 := by rw [← mul_pow]
      _ = (10 ^ k - 1) ^ 9 := by rw [h99N]
      _ < (10 ^ k) ^ 9 := Nat.pow_lt_pow_left (by omega) (by omega)
      _ = 10 ^ (9 * k) := by rw [← pow_mul, mul_comm]
  have hlt_exp : 17 + primeFactorsDigitSum 10 N < 9 * k :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp hlt
  have hsplit : primeFactorsDigitSum 10 (10 ^ k - 1) =
      primeFactorsDigitSum 10 99 + primeFactorsDigitSum 10 N := by
    rw [← h99N, primeFactorsDigitSum_mul (by omega) hN_ne]
  have h99_sp : primeFactorsDigitSum 10 99 = 8 := by
    rw [show (99 : ℕ) = 3 * (3 * 11) by norm_num,
        primeFactorsDigitSum_mul (by omega) (by omega),
        primeFactorsDigitSum_mul (by omega) (by omega),
        primeFactorsDigitSum_of_prime (by decide),
        primeFactorsDigitSum_of_prime (by decide)]
    decide
  omega

private def chooseM (r : ℕ) : ℕ :=
  match r % 7 with
  | 0 => 1
  | 1 => 16
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | _ => 8

private lemma sp_two : primeFactorsDigitSum 10 2 = 2 := by
  rw [primeFactorsDigitSum_of_prime (by decide)]; decide

private lemma sp_three : primeFactorsDigitSum 10 3 = 3 := by
  rw [primeFactorsDigitSum_of_prime (by decide)]; decide

private lemma sp_five : primeFactorsDigitSum 10 5 = 5 := by
  rw [primeFactorsDigitSum_of_prime (by decide)]; decide

private lemma sp_four : primeFactorsDigitSum 10 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, primeFactorsDigitSum_mul (by omega) (by omega), sp_two]

private lemma sp_eight : primeFactorsDigitSum 10 8 = 6 := by
  rw [show (8 : ℕ) = 2 * 4 by norm_num, primeFactorsDigitSum_mul (by omega) (by omega), sp_two, sp_four]

private lemma sp_sixteen : primeFactorsDigitSum 10 16 = 8 := by
  rw [show (16 : ℕ) = 2 * 8 by norm_num, primeFactorsDigitSum_mul (by omega) (by omega), sp_two, sp_eight]

private lemma chooseM_props (r : ℕ) :
    1 ≤ chooseM r ∧ chooseM r ≤ 16 ∧ primeFactorsDigitSum 10 (chooseM r) ≤ 8 ∧
    primeFactorsDigitSum 10 (chooseM r) % 7 = r % 7 := by
  have hlt : r % 7 < 7 := Nat.mod_lt r (by omega)
  unfold chooseM
  generalize ht : r % 7 = t at hlt ⊢
  interval_cases t
  · simp [primeFactorsDigitSum_one]
  · simp [sp_sixteen]
  · simp [sp_two]
  · simp [sp_three]
  · simp [sp_four]
  · simp [sp_five]
  · simp [sp_eight]

/--
**McDaniel's Theorem (1987)**: Infinitely many base-$10$ Smith numbers exist.
-/
theorem mcdaniel_infinitely_many_smith_numbers :
    {n : ℕ | IsSmithNumber 10 n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  set j := M + 1
  have hj : 1 ≤ j := by omega
  set k := 2 * j
  have hk2 : 2 ≤ k := by omega
  have hpow_ge : 100 ≤ 10 ^ k := by
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) hk2
  have hpow_gt : M + 1 < 10 ^ k := by
    have hlt_pow : k < 10 ^ k := Nat.lt_pow_self (by omega)
    omega
  have hsp_le : primeFactorsDigitSum 10 (10 ^ k - 1) + 10 ≤ 9 * k :=
    primeFactorsDigitSum_ten_pow_sub_one_le j hj
  set diff := 9 * k - primeFactorsDigitSum 10 (10 ^ k - 1)
  have hdiff10 : 10 ≤ diff := by omega
  set m := chooseM diff
  have hchoose := chooseM_props diff
  have hm1 : 1 ≤ m := hchoose.1
  have hm16 : m ≤ 16 := hchoose.2.1
  have hm_sp8 : primeFactorsDigitSum 10 m ≤ 8 := hchoose.2.2.1
  have hm_mod : primeFactorsDigitSum 10 m % 7 = diff % 7 := hchoose.2.2.2
  have hmk : m < 10 ^ k := by omega
  set e := (diff - primeFactorsDigitSum 10 m) / 7
  have h7e : 7 * e = diff - primeFactorsDigitSum 10 m := by
    have hdvd7 : 7 ∣ diff - primeFactorsDigitSum 10 m := by omega
    exact Nat.mul_div_cancel' hdvd7
  set x := m * (10 ^ k - 1) * 10 ^ e
  have hx_ge : 10 ^ k - 1 ≤ x := by
    have h1 : 1 ≤ m * 10 ^ e := Nat.mul_pos (by omega) (by positivity)
    calc 10 ^ k - 1 = 1 * (10 ^ k - 1) := by ring
      _ ≤ (m * 10 ^ e) * (10 ^ k - 1) := Nat.mul_le_mul_right _ h1
      _ = x := by ring
  have hx_gt : M < x := by omega
  have hx_comp : x.Composite := by
    refine ⟨by omega, ?_⟩
    intro hprime
    have hdvd3 : 3 ∣ x := by
      have h99 : 99 ∣ 10 ^ k - 1 := dvd_99_ten_pow_two_mul j
      have h3_99 : 3 ∣ 99 := by decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h3_99 h99) m) (10 ^ e)
    rcases hprime.eq_one_or_self_of_dvd 3 hdvd3 with h | h <;> omega
  have hx_ds : digitSum 10 x = 9 * k := by
    dsimp [x]
    rw [digitSum_mul_ten_pow, digitSum_mul_ten_pow_sub_one k m hm1 hmk]
  have hx_sp : primeFactorsDigitSum 10 x = 9 * k := by
    dsimp [x]
    rw [primeFactorsDigitSum_mul (Nat.mul_ne_zero (by omega) (by omega)) (by positivity),
        primeFactorsDigitSum_mul (by omega) (by omega),
        primeFactorsDigitSum_ten_pow e]
    omega
  exact ⟨x, ⟨by omega, hx_comp, hx_ds.trans hx_sp.symm⟩, hx_gt⟩

end SmithNumber
