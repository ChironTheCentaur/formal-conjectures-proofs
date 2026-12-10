module

public import Mathlib
public import FormalConjecturesProofs.Erdos121DivisorWindow
public import FormalConjecturesProofs.Erdos121SquareProductFC

/-!
# Erdős 121 `three`: the divisor-window bound, rung R3 (assembly)

Proves `Erdos121.DivisorWindowSparse` from the tools of `Erdos121DivisorWindow` (rungs R1, R2)
and wires `Erdos121.erdos_121.variants.three` (upstream statement, verbatim) with no named
hypothesis.

Route (own write-up). Parameters: `ℓ ≥ 1`, `u = e^{-4ℓ}`, `θ = e^{-5ℓ}`, `y = ⌊N^θ⌋`,
`K = ⌈(11/2)ℓ⌉`, `η = 2u`. An `n ≤ N` with a divisor `d`, `N^{1-2u} < d² ≤ N`, is in one of

* `B1`: the `y`-smooth part of `n` exceeds `N^u` (Markov, `card_smoothLog_gt_le`);
* `Bsq`: `p² ∣ n` for a prime `p > y` (`card_sq_large_le`);
* `B2`: `ω_{>y}(n) > K` (Rankin with `t = 11/10`, `card_omegaGt_gt_le`);
* `B3`: otherwise. Then the `y`-rough part `r` of `d` has `N^{1-4u} < r² ≤ N`, and
  `n = r·m` with `Ω(r) + Ω_{>y}(m) ≤ K`. Weighting by `(1/2)^{Ω}` and counting pairs `(r, m)`
  (Halberstam–Richert for the `m`-sum, dyadic blocks for the `r`-sum) gives
  `#B3 ≤ 2^K · C · N · (u + 1/log N)`.

With these parameters `#B1 + #B2 + #B3 ≤ N·(small in ℓ) + N·o_ℓ(1)`; the margins are
`5.5 log(11/10) > 1/2` (B2) and `5.5 log 2 < 4` (B3).
-/

@[expose] public section

open Finset Real Filter

namespace Erdos121DivisorWindow

/-! ### Rough and smooth parts of a divisor -/

/-- The `y`-rough part of `d`: `∏_{p > y} p^{v_p(d)}`. -/
noncomputable def roughPart (y d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p => y < p), p ^ d.factorization p

/-- The `y`-smooth part of `d`: `∏_{p ≤ y} p^{v_p(d)}`. -/
noncomputable def smoothPart (y d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (fun p => ¬ y < p), p ^ d.factorization p

lemma smoothPart_mul_roughPart (y : ℕ) {d : ℕ} (hd : d ≠ 0) :
    smoothPart y d * roughPart y d = d := by
  unfold smoothPart roughPart
  rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hd).symm

lemma roughPart_dvd (y : ℕ) {d : ℕ} (hd : d ≠ 0) : roughPart y d ∣ d :=
  Dvd.intro_left _ (smoothPart_mul_roughPart y hd)

lemma smoothPart_ne_zero (y d : ℕ) : smoothPart y d ≠ 0 := by
  unfold smoothPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).ne_zero

/-- On a `y`-rough number the weight of primes `≤ y` is irrelevant. -/
lemma primeWeight_roughPart (y d : ℕ) (a a' b : ℝ) :
    primeWeight y a b (roughPart y d) = primeWeight y a' b (roughPart y d) := by
  unfold roughPart
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Finset.mem_filter] at hp
  have hpp := Nat.prime_of_mem_primeFactors hp.1
  have hpy : ¬ p ≤ y := by omega
  simp only [map_pow, primeWeight_prime _ _ _ hpp, pw, hpy, ite_false]

/-- `log` of the smooth part of a divisor of `n` is at most `smoothLog y n`. -/
lemma log_smoothPart_le (y : ℕ) {d n : ℕ} (hn : n ≠ 0) (hdn : d ∣ n) :
    Real.log (smoothPart y d) ≤ smoothLog y n := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn
  have hlogp : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p := fun p hp =>
    Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  unfold smoothPart smoothLog
  rw [Nat.cast_prod, Real.log_prod]
  · calc ∑ p ∈ d.primeFactors.filter (fun p => ¬ y < p), Real.log ((p ^ d.factorization p : ℕ) : ℝ)
        = ∑ p ∈ d.primeFactors.filter (fun p => ¬ y < p),
            (d.factorization p : ℝ) * Real.log p := by
          apply Finset.sum_congr rfl; intro p _; rw [Nat.cast_pow, Real.log_pow]
      _ ≤ ∑ p ∈ d.primeFactors.filter (fun p => ¬ y < p),
            (n.factorization p : ℝ) * Real.log p := by
          apply Finset.sum_le_sum; intro p hp
          have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
          apply mul_le_mul_of_nonneg_right _ (hlogp p hpp)
          exact_mod_cast (Nat.factorization_le_iff_dvd hd hn).2 hdn p
      _ ≤ ∑ p ∈ Nat.primesLE y, (n.factorization p : ℝ) * Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Finset.mem_filter] at hp
            rw [Nat.mem_primesLE]
            exact ⟨by omega, Nat.prime_of_mem_primeFactors hp.1⟩
          · intro p hp _
            exact mul_nonneg (Nat.cast_nonneg _) (hlogp p (Nat.mem_primesLE.1 hp).2)
  · intro p hp
    have := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    have : 0 < p ^ d.factorization p := pow_pos this.pos _
    exact_mod_cast this.ne'

/-! ### The pointwise weight for `B3` -/

/-- The pair weight: `g(e) f(m)` for `e` in the rough window, else `0`. -/
noncomputable def G (N y : ℕ) (u : ℝ) (e m : ℕ) : ℝ :=
  if (N : ℝ) ^ (1 - 4 * u) < (e : ℝ) ^ 2 ∧ e ^ 2 ≤ N then
    primeWeight y 0 (1 / 2) e * primeWeight y 1 (1 / 2) m else 0

lemma G_nonneg (N y : ℕ) (u : ℝ) (e m : ℕ) : 0 ≤ G N y u e m := by
  unfold G
  split_ifs
  · exact mul_nonneg (primeWeight_nonneg le_rfl (by norm_num) _)
      (primeWeight_nonneg zero_le_one (by norm_num) _)
  · exact le_rfl

/-- **Pointwise bound on `B3`.** If `n ≤ N` has a divisor `d` with `N^{1-2u} < d² ≤ N`, its
`y`-smooth part is at most `N^u`, it has no square factor `p² ` with `p > y` and at most `K`
prime factors above `y`, then `(1/2)^K ≤ ∑_{e ∣ n} G(e, n/e)`. -/
theorem half_pow_le_sum_G (N y K : ℕ) {u : ℝ} (hN : 0 < N) {n : ℕ} (hn : n ≠ 0)
    (hd : ∃ d : ℕ, d ∈ n.divisors ∧ (N : ℝ) ^ (1 - 2 * u) < (d : ℝ) ^ 2 ∧ d ^ 2 ≤ N)
    (h1 : smoothLog y n ≤ u * Real.log N)
    (hsq : ∀ p, y < p → p.Prime → ¬ p ^ 2 ∣ n)
    (h2 : omegaGt y n ≤ K) :
    (1 / 2 : ℝ) ^ K ≤ ∑ e ∈ n.divisors, G N y u e (n / e) := by
  obtain ⟨d, hdn, hlow, hup⟩ := hd
  have hdn' : d ∣ n := Nat.dvd_of_mem_divisors hdn
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn'
  set r := roughPart y d with hr
  set s := smoothPart y d with hs
  have hsr : s * r = d := smoothPart_mul_roughPart y hd0
  have hrn : r ∣ n := (roughPart_dvd y hd0).trans hdn'
  have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hn hrn
  have hs0 : s ≠ 0 := smoothPart_ne_zero y d
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- the smooth part is at most `N^u`
  have hsle : (s : ℝ) ≤ (N : ℝ) ^ u := by
    have hs1 : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs0
    have := (log_smoothPart_le y hn hdn').trans h1
    rw [← Real.log_rpow hNr] at this
    exact (Real.log_le_log_iff hs1 (by positivity)).1 this
  -- window for the rough part
  have hwin : (N : ℝ) ^ (1 - 4 * u) < (r : ℝ) ^ 2 ∧ r ^ 2 ≤ N := by
    constructor
    · have hd2 : (d : ℝ) ^ 2 = (s : ℝ) ^ 2 * (r : ℝ) ^ 2 := by
        rw [← hsr]; push_cast; ring
      have hsq2 : (s : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * u) := by
        rw [show (2 * u) = u * 2 by ring, Real.rpow_mul hNr.le]
        rw [show ((N : ℝ) ^ u) ^ (2 : ℝ) = ((N : ℝ) ^ u) ^ (2 : ℕ) by norm_cast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsle 2
      have hsplit : (N : ℝ) ^ (1 - 2 * u) = (N : ℝ) ^ (1 - 4 * u) * (N : ℝ) ^ (2 * u) := by
        rw [← Real.rpow_add hNr]; ring_nf
      have hpos : 0 < (N : ℝ) ^ (2 * u) := by positivity
      have hr2 : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
      have : (N : ℝ) ^ (1 - 4 * u) * (N : ℝ) ^ (2 * u) < (r : ℝ) ^ 2 * (N : ℝ) ^ (2 * u) := by
        rw [← hsplit]
        calc (N : ℝ) ^ (1 - 2 * u) < (d : ℝ) ^ 2 := hlow
          _ = (s : ℝ) ^ 2 * (r : ℝ) ^ 2 := hd2
          _ ≤ (N : ℝ) ^ (2 * u) * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq2 hr2
          _ = (r : ℝ) ^ 2 * (N : ℝ) ^ (2 * u) := by ring
      exact lt_of_mul_lt_mul_right this hpos.le
    · have : r ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (roughPart_dvd y hd0)
      exact (Nat.pow_le_pow_left this 2).trans hup
  -- the weight identity
  have hval : G N y u r (n / r) = (1 / 2 : ℝ) ^ bigOmegaGt y n := by
    unfold G
    simp only [hwin, and_self, ite_true]
    rw [primeWeight_roughPart y d 0 1, ← map_mul, Nat.mul_div_cancel' hrn,
      primeWeight_one_eq y _ hn]
  have hΩ : bigOmegaGt y n ≤ K := (bigOmegaGt_eq_omegaGt y hsq).le.trans h2
  have hrmem : r ∈ n.divisors := Nat.mem_divisors.2 ⟨hrn, hn⟩
  calc (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ bigOmegaGt y n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hΩ
    _ = G N y u r (n / r) := hval.symm
    _ ≤ ∑ e ∈ n.divisors, G N y u e (n / e) :=
        Finset.single_le_sum (f := fun e => G N y u e (n / e))
          (fun e _ => G_nonneg N y u e _) hrmem

/-! ### The inner (`m`) and block (`d`) sums with weight `1/2` -/

lemma sum_f_le (y x : ℕ) (hy : 2 ≤ y) (hyx : y ≤ x) :
    (∑ m ∈ Ioc 0 x, primeWeight y 1 (1 / 2) m) * Real.log x
      ≤ (Real.log 4 + 5) * x * (Real.exp 9 * Real.sqrt (Real.log y * Real.log x)) := by
  have h := sum_small_mul_log_le y x hyx (w := 1 / 2) (by norm_num) (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hx : 2 ≤ x := hy.trans hyx
  have hly : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (P_pos y).le]
  rw [show Real.exp 9 * Real.sqrt (Real.log y * Real.log x)
      = Real.sqrt ((Real.exp 9 * Real.log y) * (Real.exp 9 * Real.log x)) by
    rw [show (Real.exp 9 * Real.log y) * (Real.exp 9 * Real.log x)
        = Real.exp 9 ^ 2 * (Real.log y * Real.log x) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ Real.exp 9 ^ 2 by positivity), Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (P_le y hy) (P_le x hx) (P_pos x).le (by positivity)

lemma sum_g_le (y x : ℕ) (hy : 2 ≤ y) (hyx : y ≤ x) :
    (∑ d ∈ Ioc 0 x, primeWeight y 0 (1 / 2) d) * Real.log x
      ≤ (Real.log 4 + 5) * x * Real.sqrt (Real.exp 9 * Real.log x / Real.log ((y : ℝ) + 1)) := by
  have h := sum_rough_mul_log_le y x hyx (w := 1 / 2) (by norm_num) (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  have hx : 2 ≤ x := hy.trans hyx
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hl : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by
    have : (2 : ℝ) ≤ y := by exact_mod_cast hy
    linarith)
  exact div_le_div₀ (by positivity) (P_le x hx) hl (log_le_P y)

/-- A finite set of naturals inside the real window `A < j + 1`, `j ≤ B` has at most
`B - A + 2` elements. -/
lemma card_le_of_bounds (J : Finset ℕ) {A B : ℝ} (hAB : A ≤ B)
    (h : ∀ j ∈ J, A < (j : ℝ) + 1 ∧ (j : ℝ) ≤ B) : (J.card : ℝ) ≤ B - A + 2 := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]; linarith
  · have hsub : J ⊆ Icc (J.min' hne) (J.max' hne) := fun j hj =>
      Finset.mem_Icc.2 ⟨J.min'_le j hj, J.le_max' j hj⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have hmin := (h _ (J.min'_mem hne)).1
    have hmax := (h _ (J.max'_mem hne)).2
    have hle : J.min' hne ≤ J.max' hne := J.min'_le _ (J.max'_mem hne)
    have hc : ((J.max' hne + 1 - J.min' hne : ℕ) : ℝ) = (J.max' hne : ℝ) + 1 - J.min' hne := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    calc (J.card : ℝ) ≤ ((J.max' hne + 1 - J.min' hne : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := hc
      _ ≤ B - A + 2 := by linarith

/-- The constant of the `B3` bound. -/
noncomputable def C3 : ℝ := 8 * (Real.log 4 + 5) ^ 2 * Real.exp 9 * Real.sqrt (Real.exp 9)

/-- **The pair count.** `∑_{n ≤ N} ∑_{e ∣ n} G(e, n/e) ≤ C3 · N · (2u/log 2 + 2/log N)`. -/
theorem sum_G_le (N y : ℕ) {u θ : ℝ} (hy : 2 ≤ y) (hN : 2 ≤ N) (hu : u ≤ 1 / 8)
    (hθ0 : 0 < θ) (hθu : θ ≤ u) (hyθ : Real.log y ≤ θ * Real.log N)
    (hy1θ : θ * Real.log N ≤ Real.log ((y : ℝ) + 1)) :
    ∑ n ∈ Ioc 0 N, ∑ e ∈ n.divisors, G N y u e (n / e)
      ≤ C3 * N * (2 * u / Real.log 2 + 2 / Real.log N) := by
  classical
  set C := Real.log 4 + 5 with hC
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC0 : 0 < C := by positivity
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hLN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ0
  have he9 : 0 < Real.sqrt (Real.exp 9) := Real.sqrt_pos.2 (Real.exp_pos 9)
  set W := (Ioc 0 N).filter (fun e : ℕ => (N : ℝ) ^ (1 - 4 * u) < (e : ℝ) ^ 2 ∧ e ^ 2 ≤ N) with hW
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  -- facts about window points
  have hfact : ∀ e ∈ W, (1 - 4 * u) * Real.log N < 2 * Real.log e ∧
      2 * Real.log e ≤ Real.log N ∧ y < e ∧ 0 < e ∧ e ≤ N / e := by
    intro e he
    rw [hW, Finset.mem_filter, Finset.mem_Ioc] at he
    obtain ⟨⟨he0, -⟩, hlo, hhi⟩ := he
    have he0r : (0 : ℝ) < e := by exact_mod_cast he0
    have h1 : (1 - 4 * u) * Real.log N < 2 * Real.log e := by
      have := Real.log_lt_log (by positivity) hlo
      rwa [Real.log_rpow (by linarith), Real.log_pow, Nat.cast_ofNat] at this
    have h2 : 2 * Real.log e ≤ Real.log N := by
      have := Real.log_le_log (by positivity) (show ((e : ℝ) ^ 2) ≤ N by exact_mod_cast hhi)
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have h3 : y < e := by
      have hle : Real.log y < Real.log e := by
        have : θ * Real.log N ≤ (1 / 8) * Real.log N :=
          mul_le_mul_of_nonneg_right (hθu.trans hu) hLN.le
        nlinarith
      exact_mod_cast (Real.log_lt_log_iff hy0 he0r).1 hle
    refine ⟨h1, h2, h3, he0, ?_⟩
    rw [Nat.le_div_iff_mul_le he0]
    nlinarith
  -- regroup and drop the non-window `e`
  rw [sum_divisors_regroup N (G N y u)]
  have hinner : ∀ e ∈ W, ∑ m ∈ Ioc 0 (N / e), G N y u e m
      ≤ 2 * C * Real.exp 9 * Real.sqrt θ * N * (primeWeight y 0 (1 / 2) e / e) := by
    intro e he
    obtain ⟨h1, h2, h3, he0, hex⟩ := hfact e he
    have hwin := (Finset.mem_filter.1 he).2
    have hG : ∑ m ∈ Ioc 0 (N / e), G N y u e m
        = primeWeight y 0 (1 / 2) e * ∑ m ∈ Ioc 0 (N / e), primeWeight y 1 (1 / 2) m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      unfold G
      simp only [hwin, and_self, ite_true]
    rw [hG]
    set x := N / e with hx
    have hyx : y ≤ x := (le_of_lt h3).trans hex
    have he0r : (0 : ℝ) < e := by exact_mod_cast he0
    have hlex : Real.log e ≤ Real.log x :=
      Real.log_le_log he0r (by exact_mod_cast hex)
    have hlx : (1 / 4) * Real.log N < Real.log x := by nlinarith
    have hlx0 : 0 < Real.log x := by linarith
    have hsq : Real.sqrt (Real.log y * Real.log x) ≤ 2 * Real.sqrt θ * Real.log x := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hθ0.le]
      have k0 : Real.log y * Real.log x ≤ θ * Real.log N * Real.log x :=
        mul_le_mul_of_nonneg_right hyθ hlx0.le
      have k1 : Real.log N ≤ 4 * Real.log x := by linarith
      have k2 : θ * Real.log N * Real.log x ≤ θ * (4 * Real.log x) * Real.log x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 hθ0.le) hlx0.le
      calc Real.log y * Real.log x ≤ θ * (4 * Real.log x) * Real.log x := k0.trans k2
        _ = 2 ^ 2 * θ * Real.log x ^ 2 := by ring
    have hf := sum_f_le y x hy hyx
    have hf' : (∑ m ∈ Ioc 0 x, primeWeight y 1 (1 / 2) m) * Real.log x
        ≤ (C * x * Real.exp 9 * 2 * Real.sqrt θ) * Real.log x := by
      refine hf.trans (le_of_eq_of_le rfl ?_)
      have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C * x * Real.exp 9 by positivity)
      nlinarith
    have hsum := le_of_mul_le_mul_right hf' hlx0
    have hxN : (x : ℝ) ≤ N / e := Nat.cast_div_le
    have hg0 := primeWeight_nonneg (y := y) (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2) e
    calc primeWeight y 0 (1 / 2) e * ∑ m ∈ Ioc 0 x, primeWeight y 1 (1 / 2) m
        ≤ primeWeight y 0 (1 / 2) e * (C * x * Real.exp 9 * 2 * Real.sqrt θ) :=
          mul_le_mul_of_nonneg_left hsum hg0
      _ ≤ primeWeight y 0 (1 / 2) e * (C * (N / e) * Real.exp 9 * 2 * Real.sqrt θ) := by
          apply mul_le_mul_of_nonneg_left _ hg0
          have : 0 ≤ C * Real.exp 9 * 2 * Real.sqrt θ := by positivity
          nlinarith
      _ = _ := by field_simp
  have hstep1 : ∑ e ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / e), G N y u e m
      ≤ ∑ e ∈ W, 2 * C * Real.exp 9 * Real.sqrt θ * N * (primeWeight y 0 (1 / 2) e / e) := by
    rw [hW, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro e he
    by_cases hw : (N : ℝ) ^ (1 - 4 * u) < (e : ℝ) ^ 2 ∧ e ^ 2 ≤ N
    · simp only [hw, and_self, ite_true]
      exact hinner e (Finset.mem_filter.2 ⟨he, hw⟩)
    · simp only [hw, ite_false]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro m _
      unfold G
      simp only [hw, ite_false]
  -- dyadic blocks
  set J := W.image (Nat.log 2) with hJ
  set Bo := 4 * C * Real.sqrt (Real.exp 9) / (Real.sqrt θ * Real.log N) with hBo
  have hblock : ∀ j ∈ J, ∑ e ∈ W.filter (fun e => Nat.log 2 e = j),
      primeWeight y 0 (1 / 2) e / e ≤ Bo := by
    intro j hj
    obtain ⟨e0, he0W, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨h1, h2, h3, he0, hex⟩ := hfact e0 he0W
    set j := Nat.log 2 e0 with hjdef
    set X := 2 ^ (j + 1) with hX
    have he0X : e0 < X := Nat.lt_pow_succ_log_self (by norm_num) e0
    have hyX : y ≤ X := (le_of_lt h3).trans he0X.le
    have hX0 : (0 : ℝ) < X := by positivity
    have hlogX : Real.log e0 ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast he0) (by exact_mod_cast he0X.le)
    have hlX : (1 / 4) * Real.log N < Real.log X := by nlinarith
    have hlX0 : 0 < Real.log X := by linarith
    have hpj : (0 : ℝ) < 2 ^ j := by positivity
    have hg0 : ∀ e, 0 ≤ primeWeight y 0 (1 / 2) e :=
      primeWeight_nonneg (y := y) (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsub : W.filter (fun e => Nat.log 2 e = j) ⊆ Ioc 0 X := by
      intro e he
      rw [Finset.mem_filter] at he
      have := (hfact e he.1).2.2.2.1
      rw [Finset.mem_Ioc]
      refine ⟨this, ?_⟩
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) e
      rw [he.2] at this
      exact this.le
    have hS := sum_g_le y X hy hyX
    have hSX : ∑ d ∈ Ioc 0 X, primeWeight y 0 (1 / 2) d
        ≤ C * X * Real.sqrt (Real.exp 9 * Real.log X / Real.log ((y : ℝ) + 1)) / Real.log X := by
      rw [le_div_iff₀ hlX0]; exact hS
    have hb : Real.log ((y : ℝ) + 1) ≥ θ * Real.log N := hy1θ
    have hb0 : 0 < Real.log ((y : ℝ) + 1) := lt_of_lt_of_le (by positivity) hb
    -- the square-root estimate
    have hroot : Real.sqrt (Real.exp 9 * Real.log X / Real.log ((y : ℝ) + 1)) / Real.log X
        ≤ 2 * Real.sqrt (Real.exp 9) / (Real.sqrt θ * Real.log N) := by
      have hl : 0 ≤ Real.sqrt (Real.exp 9 * Real.log X / Real.log ((y : ℝ) + 1)) / Real.log X := by
        positivity
      have hr : 0 ≤ 2 * Real.sqrt (Real.exp 9) / (Real.sqrt θ * Real.log N) := by positivity
      rw [← pow_le_pow_iff_left₀ hl hr (by norm_num : (2 : ℕ) ≠ 0)]
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hθ0.le]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hab : θ * Real.log N * Real.log N ≤ 4 * Real.log X * Real.log ((y : ℝ) + 1) := by
        have k1 : θ * Real.log N * Real.log N ≤ Real.log ((y : ℝ) + 1) * Real.log N :=
          mul_le_mul_of_nonneg_right hb hLN.le
        have k2 : Real.log ((y : ℝ) + 1) * Real.log N
            ≤ Real.log ((y : ℝ) + 1) * (4 * Real.log X) :=
          mul_le_mul_of_nonneg_left (by linarith) hb0.le
        linarith
      have he9' : 0 < Real.exp 9 := Real.exp_pos 9
      linarith [mul_le_mul_of_nonneg_left hab (by positivity : (0 : ℝ) ≤ Real.exp 9 * Real.log X)]
    calc ∑ e ∈ W.filter (fun e => Nat.log 2 e = j), primeWeight y 0 (1 / 2) e / e
        ≤ ∑ e ∈ W.filter (fun e => Nat.log 2 e = j), primeWeight y 0 (1 / 2) e / 2 ^ j := by
          apply Finset.sum_le_sum
          intro e he
          rw [Finset.mem_filter] at he
          have he0' := (hfact e he.1).2.2.2.1
          have : (2 : ℝ) ^ j ≤ e := by
            have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 he0')
            rw [he.2] at this
            exact_mod_cast this
          exact div_le_div_of_nonneg_left (hg0 e) hpj this
      _ = (∑ e ∈ W.filter (fun e => Nat.log 2 e = j), primeWeight y 0 (1 / 2) e) / 2 ^ j := by
          rw [Finset.sum_div]
      _ ≤ (∑ d ∈ Ioc 0 X, primeWeight y 0 (1 / 2) d) / 2 ^ j := by
          apply div_le_div_of_nonneg_right _ hpj.le
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hg0 e)
      _ ≤ (C * X * Real.sqrt (Real.exp 9 * Real.log X / Real.log ((y : ℝ) + 1)) / Real.log X)
            / 2 ^ j := div_le_div_of_nonneg_right hSX hpj.le
      _ = 2 * C * (Real.sqrt (Real.exp 9 * Real.log X / Real.log ((y : ℝ) + 1)) / Real.log X) := by
          rw [hX]; push_cast; field_simp; ring
      _ ≤ 2 * C * (2 * Real.sqrt (Real.exp 9) / (Real.sqrt θ * Real.log N)) :=
          mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = Bo := by rw [hBo]; ring
  have hcardJ : (J.card : ℝ) ≤ 2 * u * Real.log N / Real.log 2 + 2 := by
    have hAB : (1 - 4 * u) * Real.log N / (2 * Real.log 2) ≤ Real.log N / (2 * Real.log 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ u := le_trans hθ0.le hθu
      nlinarith
    have := card_le_of_bounds J hAB (fun j hj => by
      obtain ⟨e, heW, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨h1, h2, h3, he0, hex⟩ := hfact e heW
      have hlo := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 he0)
      have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) e
      have he0r : (0 : ℝ) < e := by exact_mod_cast he0
      have hlo' : (Nat.log 2 e : ℝ) * Real.log 2 ≤ Real.log e := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hlo)
      have hhi' : Real.log e < ((Nat.log 2 e : ℝ) + 1) * Real.log 2 := by
        rw [← Nat.cast_succ, ← Real.log_pow]
        exact Real.log_lt_log he0r (by exact_mod_cast hhi)
      constructor
      · rw [div_lt_iff₀ (by positivity)]; nlinarith
      · rw [le_div_iff₀ (by positivity)]; nlinarith)
    have he : Real.log N / (2 * Real.log 2) - (1 - 4 * u) * Real.log N / (2 * Real.log 2)
        = 2 * u * Real.log N / Real.log 2 := by field_simp; ring
    linarith
  have hstep2 : ∑ e ∈ W, primeWeight y 0 (1 / 2) e / e ≤ J.card * Bo := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.log 2) (t := J)
      (fun e he => Finset.mem_image_of_mem _ he)]
    have := Finset.sum_le_card_nsmul J _ Bo hblock
    rwa [nsmul_eq_mul] at this
  have hBo0 : 0 ≤ Bo := by positivity
  calc ∑ e ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / e), G N y u e m
      ≤ ∑ e ∈ W, 2 * C * Real.exp 9 * Real.sqrt θ * N * (primeWeight y 0 (1 / 2) e / e) := hstep1
    _ = 2 * C * Real.exp 9 * Real.sqrt θ * N * ∑ e ∈ W, primeWeight y 0 (1 / 2) e / e := by
        rw [Finset.mul_sum]
    _ ≤ 2 * C * Real.exp 9 * Real.sqrt θ * N * (J.card * Bo) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ ≤ 2 * C * Real.exp 9 * Real.sqrt θ * N * ((2 * u * Real.log N / Real.log 2 + 2) * Bo) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hcardJ hBo0
    _ = C3 * N * (2 * u / Real.log 2 + 2 / Real.log N) := by
        rw [hBo, C3, hC]; field_simp; ring

/-! ### Covering the window set -/

open Classical in
/-- **Decomposition.** The window set is covered by `B1 ∪ Bsq ∪ B2 ∪ B3`, and `#B3` is at most
`2^K` times the pair count. -/
theorem card_window_le (N y K : ℕ) {u θ : ℝ} (hy : 2 ≤ y) (hN : 2 ≤ N) (hu : u ≤ 1 / 8)
    (hθ0 : 0 < θ) (hθu : θ ≤ u) (hyθ : Real.log y ≤ θ * Real.log N)
    (hy1θ : θ * Real.log N ≤ Real.log ((y : ℝ) + 1)) :
    (#{n ∈ Icc 1 N | ∃ d : ℕ, d ∈ n.divisors ∧ (N : ℝ) ^ (1 - 2 * u) < (d : ℝ) ^ 2 ∧
        d ^ 2 ≤ N} : ℝ)
      ≤ ((Ioc 0 N).filter (fun n => u * Real.log N < smoothLog y n)).card
        + ((Ioc 0 N).filter (fun n => ∃ p, y < p ∧ p.Prime ∧ p ^ 2 ∣ n)).card
        + ((Ioc 0 N).filter (fun n => K < omegaGt y n)).card
        + 2 ^ K * (C3 * N * (2 * u / Real.log 2 + 2 / Real.log N)) := by
  classical
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc]
  set Wt := (Ioc 0 N).filter (fun n => ∃ d : ℕ, d ∈ n.divisors ∧
    (N : ℝ) ^ (1 - 2 * u) < (d : ℝ) ^ 2 ∧ d ^ 2 ≤ N) with hWt
  set B1 := (Ioc 0 N).filter (fun n => u * Real.log N < smoothLog y n) with hB1
  set Bsq := (Ioc 0 N).filter (fun n => ∃ p, y < p ∧ p.Prime ∧ p ^ 2 ∣ n) with hBsq
  set B2 := (Ioc 0 N).filter (fun n => K < omegaGt y n) with hB2
  set B3 := Wt.filter (fun n => ¬ (u * Real.log N < smoothLog y n) ∧
    ¬ (∃ p, y < p ∧ p.Prime ∧ p ^ 2 ∣ n) ∧ ¬ (K < omegaGt y n)) with hB3
  have hcover : Wt ⊆ B1 ∪ Bsq ∪ B2 ∪ B3 := by
    intro n hn
    have hn' := hn
    rw [hWt, Finset.mem_filter] at hn'
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, hB1, hBsq, hB2, hB3,
      Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : u * Real.log N < smoothLog y n
    · exact Or.inl (Or.inl (Or.inl ⟨hn'.1, h1⟩))
    by_cases h2 : ∃ p, y < p ∧ p.Prime ∧ p ^ 2 ∣ n
    · exact Or.inl (Or.inl (Or.inr ⟨hn'.1, h2⟩))
    by_cases h3 : K < omegaGt y n
    · exact Or.inl (Or.inr ⟨hn'.1, h3⟩)
    exact Or.inr ⟨hn, h1, h2, h3⟩
  have hcard : (Wt.card : ℝ) ≤ B1.card + Bsq.card + B2.card + B3.card := by
    have h := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    exact_mod_cast h
  have hB3le : (B3.card : ℝ) * (1 / 2) ^ K
      ≤ C3 * N * (2 * u / Real.log 2 + 2 / Real.log N) := by
    refine le_trans ?_ (sum_G_le N y hy hN hu hθ0 hθu hyθ hy1θ)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    calc ∑ n ∈ B3, ((1 : ℕ) : ℝ) * (1 / 2) ^ K
        ≤ ∑ n ∈ B3, ∑ e ∈ n.divisors, G N y u e (n / e) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Nat.cast_one, one_mul]
          rw [hB3, Finset.mem_filter, hWt, Finset.mem_filter, Finset.mem_Ioc] at hn
          obtain ⟨⟨⟨hn0, -⟩, hd⟩, h1, h2, h3⟩ := hn
          refine half_pow_le_sum_G N y K (by omega) (by omega) hd (not_lt.1 h1) ?_ (not_lt.1 h3)
          intro p hyp hp hdvd
          exact h2 ⟨p, hyp, hp, hdvd⟩
      _ ≤ ∑ n ∈ Ioc 0 N, ∑ e ∈ n.divisors, G N y u e (n / e) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rw [hB3, Finset.mem_filter, hWt, Finset.mem_filter] at hn
            exact hn.1.1
          · intro n _ _
            exact Finset.sum_nonneg fun e _ => G_nonneg _ _ _ _ _
  have hB3' : (B3.card : ℝ) ≤ 2 ^ K * (C3 * N * (2 * u / Real.log 2 + 2 / Real.log N)) := by
    have h2K : (0 : ℝ) < 2 ^ K := by positivity
    have hrw : (B3.card : ℝ) = 2 ^ K * ((B3.card : ℝ) * (1 / 2) ^ K) := by
      rw [mul_comm, mul_assoc, ← mul_pow]; norm_num
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hB3le h2K.le
  linarith

/-! ### Parameters -/

/-- Margin of `B2`: `(11/2) log(11/10) − 1/2`. -/
noncomputable def c2 : ℝ := 11 / 2 * Real.log (11 / 10) - 1 / 2

/-- Margin of `B3`: `4 − (11/2) log 2`. -/
noncomputable def c3 : ℝ := 4 - 11 / 2 * Real.log 2

lemma c2_pos : 0 < c2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 11) (by norm_num)
  have h2 : Real.log (11 / 10) = - Real.log (10 / 11) := by
    rw [← Real.log_inv]; norm_num
  unfold c2
  rw [h2]
  linarith

lemma c3_pos : 0 < c3 := by
  have := Real.log_two_lt_d9
  unfold c3
  norm_num at this ⊢
  linarith

lemma C3_pos : 0 < C3 := by
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold C3
  have := Real.sqrt_pos.2 (Real.exp_pos 9)
  positivity

/-- The part of the bound that does not tend to `0` with `N`. -/
noncomputable def A (ℓ : ℝ) : ℝ :=
  2 * Real.exp (-ℓ) + Real.exp (9 / 10 - c2 * ℓ)
    + C3 * (2 / Real.log 2) * Real.exp (Real.log 2 - c3 * ℓ)

open Classical in
/-- **The bound at parameter `ℓ`.** With `u = e^{-4ℓ}`, `θ = e^{-5ℓ}`, `y = ⌊N^θ⌋`,
`K = ⌈(11/2)ℓ⌉`: the window set with `η = 2u` has at most
`N (A(ℓ) + (2 log 4/u + 2 C3 2^K)/log N + 1/y)` elements. -/
theorem card_window_param (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (N : ℕ) (hN : 2 ≤ N)
    (hy : 2 ≤ ⌊(N : ℝ) ^ Real.exp (-5 * ℓ)⌋₊) :
    (#{n ∈ Icc 1 N | ∃ d : ℕ, d ∈ n.divisors ∧
        (N : ℝ) ^ (1 - 2 * Real.exp (-4 * ℓ)) < (d : ℝ) ^ 2 ∧ d ^ 2 ≤ N} : ℝ)
      ≤ N * (A ℓ + (2 * Real.log 4 / Real.exp (-4 * ℓ) + 2 * C3 * 2 ^ ⌈11 / 2 * ℓ⌉₊)
          / Real.log N + 1 / (⌊(N : ℝ) ^ Real.exp (-5 * ℓ)⌋₊ : ℝ)) := by
  set u := Real.exp (-4 * ℓ) with hu
  set θ := Real.exp (-5 * ℓ) with hθ
  set y := ⌊(N : ℝ) ^ θ⌋₊ with hydef
  set K := ⌈11 / 2 * ℓ⌉₊ with hK
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hLN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hu0 : 0 < u := Real.exp_pos _
  have hθ0 : 0 < θ := Real.exp_pos _
  have hθu : θ ≤ u := Real.exp_le_exp.2 (by linarith)
  have hu8 : u ≤ 1 / 8 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 : (9 : ℝ) ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
    have h5 : u ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    have h6 : Real.exp (-4) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 4) (by norm_num)]
      linarith
    linarith
  have hθ1 : θ ≤ 1 := hθu.trans (hu8.trans (by norm_num))
  have hyR : (y : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hyR1 : (N : ℝ) ^ θ < y + 1 := Nat.lt_floor_add_one _
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hyθ : Real.log y ≤ θ * Real.log N := by
    rw [← Real.log_rpow hN0]; exact Real.log_le_log hy0 hyR
  have hy1θ : θ * Real.log N ≤ Real.log ((y : ℝ) + 1) := by
    rw [← Real.log_rpow hN0]; exact (Real.log_lt_log (by positivity) hyR1).le
  have hyN : y ≤ N := by
    have : (N : ℝ) ^ θ ≤ N := by
      calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
        _ = N := Real.rpow_one _
    exact_mod_cast hyR.trans this
  have hmain := card_window_le N y K hy hN hu8 hθ0 hθu hyθ hy1θ
  -- B1
  have hB1 : (((Ioc 0 N).filter (fun n => u * Real.log N < smoothLog y n)).card : ℝ)
      ≤ N * (2 * Real.exp (-ℓ)) + N * (2 * Real.log 4 / u / Real.log N) := by
    have h := card_smoothLog_gt_le y N (by omega) (u * Real.log N)
    have hpos : 0 < u * Real.log N := by positivity
    rw [← le_div_iff₀ hpos] at h
    refine h.trans ?_
    have hθu' : θ / u = Real.exp (-ℓ) := by rw [hθ, hu, ← Real.exp_sub]; ring_nf
    rw [div_le_iff₀ hpos]
    have hrw : (N * (2 * Real.exp (-ℓ)) + N * (2 * Real.log 4 / u / Real.log N))
        * (u * Real.log N) = 2 * N * (θ * Real.log N) + 2 * N * Real.log 4 := by
      rw [← hθu']; field_simp
    rw [hrw]
    have := mul_le_mul_of_nonneg_left hyθ (by positivity : (0 : ℝ) ≤ 2 * N)
    linarith
  -- Bsq
  have hBsq := card_sq_large_le y N (by omega)
  -- B2
  have hB2 : (((Ioc 0 N).filter (fun n => K < omegaGt y n)).card : ℝ)
      ≤ N * Real.exp (9 / 10 - c2 * ℓ) := by
    have h := card_omegaGt_gt_le y N K hyN (t := 11 / 10) (by norm_num) (by norm_num)
    have hPN := P_le N hN
    have hPy := log_le_P y
    have hratio : P N / P y ≤ Real.exp (9 + 5 * ℓ) := by
      have hPy0 : 0 < θ * Real.log N := by positivity
      calc P N / P y ≤ (Real.exp 9 * Real.log N) / (θ * Real.log N) :=
            div_le_div₀ (by positivity) hPN hPy0 (hy1θ.trans hPy)
        _ = Real.exp 9 / θ := by field_simp
        _ = Real.exp (9 + 5 * ℓ) := by
            rw [hθ, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; ring_nf
    have hrpow : (P N / P y) ^ ((11 : ℝ) / 10 - 1) ≤ Real.exp ((9 + 5 * ℓ) * (1 / 10)) := by
      rw [Real.exp_mul, show (11 : ℝ) / 10 - 1 = 1 / 10 by norm_num]
      exact Real.rpow_le_rpow (div_nonneg (P_pos N).le (P_pos y).le) hratio (by norm_num)
    have hlt : 0 < Real.log (11 / 10) := Real.log_pos (by norm_num)
    have htK : Real.exp (11 / 2 * ℓ * Real.log (11 / 10)) ≤ (11 / 10 : ℝ) ^ K := by
      have : (11 / 10 : ℝ) ^ K = Real.exp (K * Real.log (11 / 10)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [this, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlt.le
    have hcard := h.trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg N))
    have hpos : 0 < Real.exp (11 / 2 * ℓ * Real.log (11 / 10)) := Real.exp_pos _
    have hc0 : (0 : ℝ) ≤ ((Ioc 0 N).filter (fun n => K < omegaGt y n)).card := Nat.cast_nonneg _
    have h3 : (((Ioc 0 N).filter (fun n => K < omegaGt y n)).card : ℝ)
        * Real.exp (11 / 2 * ℓ * Real.log (11 / 10)) ≤ N * Real.exp ((9 + 5 * ℓ) * (1 / 10)) :=
      (mul_le_mul_of_nonneg_left htK hc0).trans hcard
    rw [← le_div_iff₀ hpos] at h3
    refine h3.trans (le_of_eq ?_)
    rw [mul_div_assoc, ← Real.exp_sub]
    unfold c2
    ring_nf
  -- B3 term
  have h2K : (2 : ℝ) ^ K * u ≤ Real.exp (Real.log 2 - c3 * ℓ) := by
    have : (2 : ℝ) ^ K = Real.exp (K * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this, hu, ← Real.exp_add, Real.exp_le_exp]
    have hK1 : (K : ℝ) < 11 / 2 * ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
    have := mul_le_mul_of_nonneg_right hK1.le hlog2.le
    unfold c3
    nlinarith
  have hC3 := C3_pos
  have e1 : (2 : ℝ) ^ K * (C3 * N * (2 * u / Real.log 2 + 2 / Real.log N))
      = N * (C3 * (2 / Real.log 2)) * ((2 : ℝ) ^ K * u) + N * (2 * C3 * 2 ^ K / Real.log N) := by
    field_simp
  have e2 : N * (C3 * (2 / Real.log 2)) * ((2 : ℝ) ^ K * u)
      ≤ N * (C3 * (2 / Real.log 2)) * Real.exp (Real.log 2 - c3 * ℓ) :=
    mul_le_mul_of_nonneg_left h2K (by positivity)
  have e3 : (N : ℝ) * (A ℓ + (2 * Real.log 4 / u + 2 * C3 * 2 ^ K) / Real.log N + 1 / (y : ℝ))
      = N * (2 * Real.exp (-ℓ)) + N * Real.exp (9 / 10 - c2 * ℓ)
        + N * (C3 * (2 / Real.log 2)) * Real.exp (Real.log 2 - c3 * ℓ)
        + N * (2 * Real.log 4 / u / Real.log N) + N * (2 * C3 * 2 ^ K / Real.log N)
        + N / y := by
    unfold A; field_simp; ring
  rw [e3]
  rw [e1] at hmain
  linarith

/-! ### The limit -/

lemma tendsto_exp_sub (a c : ℝ) (hc : 0 < c) :
    Tendsto (fun ℓ : ℝ => Real.exp (a - c * ℓ)) atTop (nhds 0) := by
  apply Real.tendsto_exp_atBot.comp
  rw [tendsto_atBot]
  intro b
  filter_upwards [eventually_ge_atTop ((a - b) / c)] with ℓ hℓ
  rw [div_le_iff₀ hc] at hℓ
  linarith

lemma tendsto_A : Tendsto A atTop (nhds 0) := by
  have h1 := tendsto_exp_sub 0 1 one_pos
  have h2 := tendsto_exp_sub (9 / 10) c2 c2_pos
  have h3 := tendsto_exp_sub (Real.log 2) c3 c3_pos
  have h := ((h1.const_mul 2).add h2).add (h3.const_mul (C3 * (2 / Real.log 2)))
  simp only [mul_zero, add_zero] at h
  refine h.congr (fun ℓ => ?_)
  simp only [A, zero_sub, one_mul]

/-- **Erdős–Tenenbaum divisor window, proved.** The named input of
`Erdos121.erdos_121.variants.three_of_divisorWindowSparse` holds. -/
theorem divisorWindowSparse : Erdos121.DivisorWindowSparse := by
  intro ε hε
  obtain ⟨ℓ, hℓA, hℓ1⟩ := ((tendsto_A.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).and
    (eventually_ge_atTop 1)).exists
  refine ⟨2 * Real.exp (-4 * ℓ), by positivity, ?_⟩
  set θ := Real.exp (-5 * ℓ) with hθ
  set K := ⌈11 / 2 * ℓ⌉₊ with hK
  set M := 2 * Real.log 4 / Real.exp (-4 * ℓ) + 2 * C3 * 2 ^ K with hM
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC3 := C3_pos
  have hM0 : 0 ≤ M := by positivity
  have hy_tend : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ θ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (Real.exp_pos _)).comp tendsto_natCast_atTop_atTop)
  have hlog_tend : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hy_tend.eventually_ge_atTop (max 2 ⌈4 / ε⌉₊),
    hlog_tend.eventually_ge_atTop (4 * M / ε + 1)] with N hN hyN hlogN
  have hb := card_window_param ℓ hℓ1 N hN (le_trans (le_max_left _ _) hyN)
  have hq : 0 ≤ 4 * M / ε := by positivity
  have hlogpos : 0 < Real.log N := by linarith
  have h1 : M / Real.log N ≤ ε / 4 := by
    rw [div_le_iff₀ hlogpos]
    have : 4 * M / ε * ε = 4 * M := by field_simp
    nlinarith
  have hyε : (4 / ε : ℝ) ≤ (⌊(N : ℝ) ^ θ⌋₊ : ℝ) := by
    have h := le_trans (le_max_right _ _) hyN
    have h' : ((⌈4 / ε⌉₊ : ℕ) : ℝ) ≤ (⌊(N : ℝ) ^ θ⌋₊ : ℝ) := by exact_mod_cast h
    exact (Nat.le_ceil _).trans h'
  have hy0 : (0 : ℝ) < (⌊(N : ℝ) ^ θ⌋₊ : ℝ) := lt_of_lt_of_le (by positivity) hyε
  have h2 : 1 / (⌊(N : ℝ) ^ θ⌋₊ : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hy0]
    have : ε / 4 * (4 / ε) = 1 := by field_simp
    nlinarith
  calc _ ≤ N * (A ℓ + M / Real.log N + 1 / (⌊(N : ℝ) ^ θ⌋₊ : ℝ)) := hb
    _ ≤ N * ε := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = ε * N := mul_comm _ _

end Erdos121DivisorWindow

namespace Erdos121

open Filter Asymptotics

/-- Erdős, Sós, and Sárközy [ESS95] proved $F_3(N) = (1-o(1))N$. -/
theorem erdos_121.variants.three : (fun N : ℕ => (F 3 N : ℝ)) ~[atTop] fun N : ℕ => (N : ℝ) :=
  erdos_121.variants.three_of_divisorWindowSparse Erdos121DivisorWindow.divisorWindowSparse

end Erdos121
