module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic

@[expose] public section

open Asymptotics Filter

open scoped ArithmeticFunction.Omega

namespace Erdos205

/--
`IsRepresentable f n` states that `n` can be written as `2 ^ k + m` for some `k ≥ 0` where the
number of prime divisors of `m`, counted with multiplicity, is less than `f m`.
-/
def IsRepresentable (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ k m : ℕ, n = 2 ^ k + m ∧ (Ω m : ℝ) < f m

private noncomputable def oddPrimeSeq : ℕ → {q : ℕ // q.Prime ∧ 3 ≤ q}
  | 0 => ⟨3, Nat.prime_three, le_rfl⟩
  | i + 1 =>
    let prev := oddPrimeSeq i
    have hne : prev.1 ≠ 0 := by have := prev.2.2; omega
    have h := Nat.exists_prime_lt_and_le_two_mul prev.1 hne
    ⟨h.choose, h.choose_spec.1, le_trans prev.2.2 (le_of_lt h.choose_spec.2.1)⟩

private noncomputable def oddPrime (i : ℕ) : ℕ := (oddPrimeSeq i).1

private lemma oddPrime_prime (i : ℕ) : (oddPrime i).Prime := (oddPrimeSeq i).2.1

private lemma oddPrime_ge_three (i : ℕ) : 3 ≤ oddPrime i := (oddPrimeSeq i).2.2

private lemma oddPrime_lt_succ (i : ℕ) : oddPrime i < oddPrime (i + 1) := by
  dsimp only [oddPrime, oddPrimeSeq]
  exact (Nat.exists_prime_lt_and_le_two_mul (oddPrimeSeq i).1
    (oddPrime_prime i).ne_zero).choose_spec.2.1

private lemma oddPrime_succ_le (i : ℕ) : oddPrime (i + 1) ≤ 2 * oddPrime i := by
  dsimp only [oddPrime, oddPrimeSeq]
  exact (Nat.exists_prime_lt_and_le_two_mul (oddPrimeSeq i).1
    (oddPrime_prime i).ne_zero).choose_spec.2.2

private lemma oddPrime_strictMono : StrictMono oddPrime :=
  strictMono_nat_of_lt_succ oddPrime_lt_succ

private lemma oddPrime_le_two_pow (i : ℕ) : oddPrime i ≤ 2 ^ (i + 2) := by
  induction i with
  | zero =>
    change 3 ≤ 2 ^ 2
    norm_num
  | succ i ih =>
    calc oddPrime (i + 1)
        ≤ 2 * oddPrime i := oddPrime_succ_le i
      _ ≤ 2 * 2 ^ (i + 2) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (i + 1 + 2) := by ring

private lemma oddPrime_coprime_two (i : ℕ) : Nat.Coprime 2 (oddPrime i) :=
  (Nat.coprime_primes Nat.prime_two (oddPrime_prime i)).2 (by have := oddPrime_ge_three i; omega)

private lemma oddPrime_pow_coprime {i j L : ℕ} (hij : i ≠ j) :
    Nat.Coprime ((oddPrime i) ^ L) ((oddPrime j) ^ L) :=
  ((Nat.coprime_primes (oddPrime_prime i) (oddPrime_prime j)).2
    (oddPrime_strictMono.injective.ne hij)).pow L L

private lemma le_cardFactors_of_prime_pow_dvd {p L m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hdvd : p ^ L ∣ m) : L ≤ Ω m := by
  obtain ⟨r, rfl⟩ := hdvd
  have hr : r ≠ 0 := right_ne_zero_of_mul hm
  rw [ArithmeticFunction.cardFactors_mul (pow_ne_zero L hp.ne_zero) hr,
    ArithmeticFunction.cardFactors_apply_prime_pow hp]
  exact Nat.le_add_right L (Ω r)

private lemma log_log_lt_of_le_two_pow {L n : ℕ} (hL : 50 ≤ L) (hn_pos : 1 < n)
    (hn_le : n ≤ 2 ^ (2 * L ^ 3)) :
    Real.log (Real.log (n : ℝ)) < (L : ℝ) := by
  have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hlog2 : Real.log 2 < 1 := by
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by positivity) h2_lt_exp1
      _ = 1 := Real.log_exp 1
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hn_cast : (n : ℝ) ≤ (2 : ℝ) ^ (2 * L ^ 3) := by exact_mod_cast hn_le
  have hlogn_le : Real.log (n : ℝ) ≤ (2 * (L : ℝ) ^ 3) * Real.log 2 := by
    calc Real.log (n : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (2 * L ^ 3)) := Real.log_le_log (by linarith) hn_cast
      _ = ((2 * L ^ 3 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * L ^ 3)
      _ = (2 * (L : ℝ) ^ 3) * Real.log 2 := by push_cast; ring
  have hlogn_lt : Real.log (n : ℝ) < 2 * (L : ℝ) ^ 3 := by
    calc Real.log (n : ℝ)
        ≤ (2 * (L : ℝ) ^ 3) * Real.log 2 := hlogn_le
      _ < (2 * (L : ℝ) ^ 3) * 1 := by gcongr
      _ = 2 * (L : ℝ) ^ 3 := mul_one _
  have h48 : (48 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 48 < L)
  have h_taylor : (L : ℝ) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (L : ℝ) := by
    calc (L : ℝ) ^ 4 / (Nat.factorial 4 : ℝ)
        ≤ ∑ i ∈ Finset.range 5, (L : ℝ) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i => (L : ℝ) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (by decide))
      _ ≤ Real.exp (L : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg L) 5
  have h_lt_exp : 2 * (L : ℝ) ^ 3 < Real.exp (L : ℝ) := by
    have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    calc 2 * (L : ℝ) ^ 3
        = (48 / 24) * (L : ℝ) ^ 3 := by ring
      _ < ((L : ℝ) / 24) * (L : ℝ) ^ 3 := by gcongr
      _ = (L : ℝ) ^ 4 / (Nat.factorial 4 : ℝ) := by rw [hfact]; ring
      _ ≤ Real.exp (L : ℝ) := h_taylor
  calc Real.log (Real.log (n : ℝ))
      < Real.log (2 * (L : ℝ) ^ 3) := Real.log_lt_log hlogn_pos hlogn_lt
    _ < Real.log (Real.exp (L : ℝ)) := Real.log_lt_log (by positivity) h_lt_exp
    _ = (L : ℝ) := Real.log_exp (L : ℝ)

private lemma log_log_lt_of_le {L m n : ℕ} (hL : 0 < L) (hmn : m ≤ n)
    (hlogn : Real.log (Real.log (n : ℝ)) < (L : ℝ)) :
    Real.log (Real.log (m : ℝ)) < (L : ℝ) := by
  by_cases hm : m ≤ 1
  · have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · simp only [Nat.cast_zero, Real.log_zero]
      exact_mod_cast hL
    · simp only [Nat.cast_one, Real.log_one, Real.log_zero]
      exact_mod_cast hL
  · have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hmn)
    exact lt_of_le_of_lt (Real.log_le_log hlogm_pos hlogm_le) hlogn

private theorem exists_counterexample (L : ℕ) (hL : 50 ≤ L) :
    ∃ n : ℕ, L ≤ n ∧ ∀ k m : ℕ, n = 2 ^ k + m →
      (L : ℝ) ≤ (Ω m : ℝ) ∧ Real.log (Real.log (m : ℝ)) < (L : ℝ) := by
  let s : ℕ → ℕ := fun i => (oddPrime i) ^ L
  let a : ℕ → ℕ := fun i => if i < L then (2 ^ (L - i)) ^ (Nat.totient (s i) - 1) else 0
  have hs : ∀ i ∈ Finset.range (L + 1), s i ≠ 0 :=
    fun i _ => pow_ne_zero L (oddPrime_prime i).ne_zero
  have pp : Set.Pairwise (Finset.range (L + 1) : Set ℕ) (Function.onFun Nat.Coprime s) :=
    fun _ _ _ _ hij => oddPrime_pow_coprime hij
  let crt := Nat.chineseRemainderOfFinset a s (Finset.range (L + 1)) hs pp
  let q : ℕ := crt.1
  have hq_mod : ∀ i ∈ Finset.range (L + 1), q ≡ a i [MOD s i] := crt.2
  have hq_lt : q < ∏ i ∈ Finset.range (L + 1), s i :=
    Nat.chineseRemainderOfFinset_lt_prod a s hs pp
  have ha_mul : ∀ i < L, 2 ^ (L - i) * a i ≡ 1 [MOD s i] := by
    intro i hi
    have hai : a i = (2 ^ (L - i)) ^ (Nat.totient (s i) - 1) := by simp [a, hi]
    rw [hai]
    have hcop : Nat.Coprime (2 ^ (L - i)) (s i) :=
      (oddPrime_coprime_two i).pow (L - i) L
    have hs_pos : 0 < s i := Nat.pos_of_ne_zero (pow_ne_zero L (oddPrime_prime i).ne_zero)
    have hphi_pos : 0 < Nat.totient (s i) := Nat.totient_pos.mpr hs_pos
    have hpow : 2 ^ (L - i) * (2 ^ (L - i)) ^ (Nat.totient (s i) - 1) =
        (2 ^ (L - i)) ^ Nat.totient (s i) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hphi_pos)]
    rw [hpow]
    exact Nat.ModEq.pow_totient hcop
  have hq_ne_zero : q ≠ 0 := by
    intro hq0
    have h0_mem : 0 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    have hmod0 : 2 ^ (L - 0) * q ≡ 1 [MOD s 0] :=
      ((hq_mod 0 h0_mem).mul_left (2 ^ (L - 0))).trans (ha_mul 0 (by omega))
    rw [hq0, mul_zero] at hmod0
    have hs0_gt : 1 < s 0 := by
      have h3 : 3 ≤ oddPrime 0 := oddPrime_ge_three 0
      calc 1 < 3 ^ 1 := by norm_num
        _ ≤ 3 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ (oddPrime 0) ^ L := Nat.pow_le_pow_left h3 L
    have h1 : 0 % s 0 = 1 % s 0 := hmod0
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hs0_gt] at h1
    omega
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq_ne_zero
  have hpL_dvd_q : oddPrime L ∣ q := by
    have hL_mem : L ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    have hmodL : q ≡ 0 [MOD s L] := by
      simpa [a] using hq_mod L hL_mem
    have hsL_dvd : (oddPrime L) ^ L ∣ q := Nat.modEq_zero_iff_dvd.mp hmodL
    exact dvd_trans (dvd_pow_self (oddPrime L) (by omega)) hsL_dvd
  let n : ℕ := 2 ^ L * q
  have hn_ge_pow : 2 ^ L ≤ n := Nat.le_mul_of_pos_right (2 ^ L) hq_pos
  have hL_le_n : L ≤ n := le_trans (le_of_lt Nat.lt_two_pow_self) hn_ge_pow
  have hn_gt_one : 1 < n := by
    have : 1 < 2 ^ L := one_lt_pow₀ (by norm_num) (by omega)
    omega
  have hprod_le : ∏ i ∈ Finset.range (L + 1), s i ≤ 2 ^ ((L + 2) * L * (L + 1)) := by
    calc ∏ i ∈ Finset.range (L + 1), (oddPrime i) ^ L
        ≤ ∏ _i ∈ Finset.range (L + 1), (2 ^ (L + 2)) ^ L := by
          refine Finset.prod_le_prod fun i hi => ?_
          have hi_le : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hp_le : oddPrime i ≤ 2 ^ (L + 2) :=
            le_trans (oddPrime_le_two_pow i) (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact Nat.pow_le_pow_left hp_le L
      _ = ((2 ^ (L + 2)) ^ L) ^ (L + 1) := by simp [Finset.prod_const, Finset.card_range]
      _ = 2 ^ ((L + 2) * L * (L + 1)) := by rw [← pow_mul, ← pow_mul, mul_assoc]
  have hexp_le : L + (L + 2) * L * (L + 1) ≤ 2 * L ^ 3 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ L by omega)
    have h : 2 * (4 + d) ^ 3 =
        ((4 + d) + (4 + d + 2) * (4 + d) * (4 + d + 1)) +
          (d ^ 3 + 9 * d ^ 2 + 21 * d + 4) := by ring
    omega
  have hn_le : n ≤ 2 ^ (2 * L ^ 3) := by
    calc n = 2 ^ L * q := rfl
      _ ≤ 2 ^ L * ∏ i ∈ Finset.range (L + 1), s i := Nat.mul_le_mul_left _ (le_of_lt hq_lt)
      _ ≤ 2 ^ L * 2 ^ ((L + 2) * L * (L + 1)) := Nat.mul_le_mul_left _ hprod_le
      _ = 2 ^ (L + (L + 2) * L * (L + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * L ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp_le
  have hlogn : Real.log (Real.log (n : ℝ)) < (L : ℝ) :=
    log_log_lt_of_le_two_pow hL hn_gt_one hn_le
  refine ⟨n, hL_le_n, fun k m hkm => ?_⟩
  have hmn : m ≤ n := hkm ▸ Nat.le_add_left m (2 ^ k)
  have hlogm : Real.log (Real.log (m : ℝ)) < (L : ℝ) :=
    log_log_lt_of_le (by omega) hmn hlogn
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, add_zero] at hkm
    have hdvd : oddPrime L ∣ 2 ^ k := by
      rw [← hkm]
      exact dvd_mul_of_dvd_right hpL_dvd_q (2 ^ L)
    have hdvd2 : oddPrime L ∣ 2 := (oddPrime_prime L).dvd_of_dvd_pow hdvd
    have hle2 : oddPrime L ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    have hge3 : 3 ≤ oddPrime L := oddPrime_ge_three L
    omega
  have hΩ : L ≤ Ω m := by
    by_cases hk : L ≤ k
    · have h2L_dvd_n : 2 ^ L ∣ n := dvd_mul_right (2 ^ L) q
      have h2L_dvd_2k : 2 ^ L ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
      have h2L_dvd_m : 2 ^ L ∣ m := (Nat.dvd_add_right h2L_dvd_2k).mp (hkm ▸ h2L_dvd_n)
      exact le_cardFactors_of_prime_pow_dvd Nat.prime_two hm_ne h2L_dvd_m
    · have hkL : k < L := Nat.lt_of_not_ge hk
      have hmul_pos : 1 ≤ 2 ^ (L - k) * q :=
        Nat.mul_pos (Nat.pow_pos (by norm_num)) hq_pos
      have hm_eq : m = 2 ^ k * (2 ^ (L - k) * q - 1) := by
        have hadd : 2 ^ k + 2 ^ k * (2 ^ (L - k) * q - 1) = n := by
          calc 2 ^ k + 2 ^ k * (2 ^ (L - k) * q - 1)
              = 2 ^ k * (1 + (2 ^ (L - k) * q - 1)) := by ring
            _ = 2 ^ k * (2 ^ (L - k) * q) := by rw [Nat.add_sub_of_le hmul_pos]
            _ = (2 ^ k * 2 ^ (L - k)) * q := by ring
            _ = 2 ^ (k + (L - k)) * q := by rw [← pow_add]
            _ = 2 ^ L * q := by rw [Nat.add_sub_of_le (le_of_lt hkL)]
            _ = n := rfl
        omega
      have hk_mem : k ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
      have hmodk : 2 ^ (L - k) * q ≡ 1 [MOD s k] :=
        ((hq_mod k hk_mem).mul_left (2 ^ (L - k))).trans (ha_mul k hkL)
      have hpk_dvd : (oddPrime k) ^ L ∣ 2 ^ (L - k) * q - 1 :=
        (Nat.modEq_iff_dvd' hmul_pos).mp hmodk.symm
      have hpk_dvd_m : (oddPrime k) ^ L ∣ m := by
        rw [hm_eq]
        exact dvd_mul_of_dvd_right hpk_dvd (2 ^ k)
      exact le_cardFactors_of_prime_pow_dvd (oddPrime_prime k) hm_ne hpk_dvd_m
  exact ⟨by exact_mod_cast hΩ, hlogm⟩

theorem erdos_205.parts.i :
    ¬ ∀ᶠ n : ℕ in atTop, IsRepresentable (fun m => Real.log (Real.log m)) n := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  obtain ⟨n, hn_ge, hn_prop⟩ := exists_counterexample (max 50 N) (le_max_left _ _)
  obtain ⟨k, m, hkm, hlt⟩ := hN n (le_trans (le_max_right _ _) hn_ge)
  obtain ⟨hΩ, hlog⟩ := hn_prop k m hkm
  linarith

theorem erdos_205.parts.ii :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      IsRepresentable (fun m => ε * Real.log (Real.log m)) n := by
  intro h
  have h1 := h 1 one_pos
  simp only [one_mul] at h1
  exact erdos_205.parts.i h1

theorem erdos_205.parts.iii :
    ¬ ∃ f : ℕ → ℝ, f =o[atTop] (fun m : ℕ => Real.log (Real.log m)) ∧
      ∀ᶠ n : ℕ in atTop, IsRepresentable f n := by
  rintro ⟨f, hf_o, hf_rep⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hf_o.bound one_pos)
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (Real.exp 1)
  let M : ℕ := max M₀ M₁
  have hf_large : ∀ m : ℕ, M ≤ m → f m ≤ Real.log (Real.log (m : ℝ)) := by
    intro m hm
    have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : M₁ ≤ m := le_trans (le_max_right _ _) hm
    have hexp_le : Real.exp 1 ≤ (m : ℝ) := le_trans hM₁ (by exact_mod_cast hm1)
    have hlog_ge : 1 ≤ Real.log (m : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp_le
    have hloglog_nonneg : 0 ≤ Real.log (Real.log (m : ℝ)) := by
      calc (0 : ℝ) = Real.log 1 := Real.log_one.symm
        _ ≤ Real.log (Real.log (m : ℝ)) := Real.log_le_log zero_lt_one hlog_ge
    have hb := hM₀ m hm0
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg hloglog_nonneg] at hb
    exact le_trans (le_abs_self (f m)) hb
  let B : ℝ := ∑ j ∈ Finset.range M, |f j|
  obtain ⟨B_nat, hB⟩ := exists_nat_ge B
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hf_rep
  let L : ℕ := max 50 (max N B_nat)
  obtain ⟨n, hn_ge, hn_prop⟩ := exists_counterexample L (le_max_left _ _)
  have hN_le_n : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  obtain ⟨k, m, hkm, hlt⟩ := hN n hN_le_n
  obtain ⟨hΩ, hlog⟩ := hn_prop k m hkm
  by_cases hm : m < M
  · have hfm_le_B : f m ≤ B := by
      calc f m ≤ |f m| := le_abs_self (f m)
        _ ≤ ∑ j ∈ Finset.range M, |f j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_range.mpr hm)
    have hB_le_L : (B_nat : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (le_trans (le_max_right N B_nat) (le_max_right 50 _))
    linarith
  · have hfm_le : f m ≤ Real.log (Real.log (m : ℝ)) := hf_large m (Nat.le_of_not_lt hm)
    linarith

end Erdos205
