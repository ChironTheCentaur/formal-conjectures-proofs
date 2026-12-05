module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

/--
The prime gap: the difference between the $n+1$-th and $n$-th prime.
-/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace Erdos5

open Filter Real

/--
The normalised prime gap $\frac{p_{n+1}-p_n}{\log n}$, where $p_n$ denotes the $n$-th prime.
-/
noncomputable def normalizedGap (n : ℕ) : ℝ := primeGap n / log n

/-! ### Elementary auxiliary lemmas for Westzynthius's theorem -/

private lemma exists_sum_inv_primes_ge_half_mul (k : ℕ) :
    ∃ w : ℕ, (k : ℝ) / 2 ≤ ∑ p ∈ Nat.primesLE w, (1 / (p : ℝ)) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    let w' : ℕ := 4 ^ ((w + 1).primesBelow.card + 1)
    let w₂ : ℕ := max w w'
    refine ⟨w₂, ?_⟩
    have hsub : Nat.primesLE w ⊆ Nat.primesLE w₂ := Nat.primesLE_mono (le_max_left w w')
    have hsplit : ∑ p ∈ Nat.primesLE w₂, (1 / (p : ℝ)) =
        ∑ p ∈ Nat.primesLE w, (1 / (p : ℝ)) +
        ∑ p ∈ Nat.primesLE w₂ \ Nat.primesLE w, (1 / (p : ℝ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    have htail_sub : (w' + 1).primesBelow \ (w + 1).primesBelow ⊆
        Nat.primesLE w₂ \ Nat.primesLE w := by
      intro p hp
      rw [Finset.mem_sdiff] at hp ⊢
      refine ⟨?_, ?_⟩
      · have hle : w' ≤ w₂ := le_max_right w w'
        exact Nat.primesLE_mono hle hp.1
      · exact hp.2
    have htail : (1 / 2 : ℝ) ≤ ∑ p ∈ Nat.primesLE w₂ \ Nat.primesLE w, (1 / (p : ℝ)) := by
      calc (1 / 2 : ℝ)
          ≤ ∑ p ∈ (w' + 1).primesBelow \ (w + 1).primesBelow, (1 / (p : ℝ)) :=
            one_half_le_sum_primes_ge_one_div (w + 1)
        _ ≤ ∑ p ∈ Nat.primesLE w₂ \ Nat.primesLE w, (1 / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg htail_sub fun p _ _ => by positivity
    rw [hsplit]
    push_cast
    linarith

private lemma exists_prod_one_sub_inv_primes_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ, ∏ p ∈ Nat.primesLE w, (1 - 1 / (p : ℝ)) < ε := by
  let k : ℕ := Nat.ceil (2 * (-Real.log ε + 1))
  obtain ⟨w, hw⟩ := exists_sum_inv_primes_ge_half_mul k
  refine ⟨w, ?_⟩
  have hk : -Real.log ε + 1 ≤ (k : ℝ) / 2 := by
    have h1 : 2 * (-Real.log ε + 1) ≤ (k : ℝ) := Nat.le_ceil _
    linarith
  have hsum : -Real.log ε + 1 ≤ ∑ p ∈ Nat.primesLE w, (1 / (p : ℝ)) := hk.trans hw
  have hprod_le : ∏ p ∈ Nat.primesLE w, (1 - 1 / (p : ℝ)) ≤
      ∏ p ∈ Nat.primesLE w, Real.exp (-(1 / (p : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  calc ∏ p ∈ Nat.primesLE w, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ Nat.primesLE w, Real.exp (-(1 / (p : ℝ))) := hprod_le
    _ = Real.exp (∑ p ∈ Nat.primesLE w, -(1 / (p : ℝ))) := (Real.exp_sum _ _).symm
    _ = Real.exp (-∑ p ∈ Nat.primesLE w, (1 / (p : ℝ))) := by rw [Finset.sum_neg_distrib]
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

private lemma exists_greedy_residues (P S : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    ∃ b : ℕ → ℕ, ∃ S' ⊆ S,
      (∀ m ∈ S, (∀ p ∈ P, ¬ m ≡ b p [MOD p]) → m ∈ S') ∧
      (S'.card : ℝ) ≤ (S.card : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, S, Finset.Subset.rfl, fun _ hm _ => hm, by simp⟩
  | @insert p P hpP ih =>
    have hp_pos : 0 < p := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, 0 < q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨b₀, S₁, hS₁_sub, hS₁_mem, hb₀⟩ := ih hP'
    have hsum_fib : ∑ r ∈ Finset.range p, (S₁.filter (fun m => m % p = r)).card = S₁.card := by
      have := Finset.card_eq_sum_card_fiberwise (s := S₁) (t := Finset.range p) (f := (· % p))
        (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m hp_pos))
      simpa using this.symm
    have hrange_ne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp_pos⟩
    have hex_r : ∃ r ∈ Finset.range p,
        (S₁.card : ℝ) / (p : ℝ) ≤ ((S₁.filter (fun m => m % p = r)).card : ℝ) := by
      by_contra! hlt
      have hsum_lt :
          ∑ r ∈ Finset.range p, ((S₁.filter (fun m => m % p = r)).card : ℝ) <
            ∑ _r ∈ Finset.range p, (S₁.card : ℝ) / (p : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hrange_ne hlt
      have hcast :
          ∑ r ∈ Finset.range p, ((S₁.filter (fun m => m % p = r)).card : ℝ) = (S₁.card : ℝ) := by
        exact_mod_cast hsum_fib
      rw [hcast, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      rw [mul_div_cancel₀ _ hp_ne] at hsum_lt
      exact lt_irrefl _ hsum_lt
    obtain ⟨r₀, hr₀_mem, hr₀⟩ := hex_r
    have hr₀_lt : r₀ < p := Finset.mem_range.mp hr₀_mem
    let b : ℕ → ℕ := Function.update b₀ p r₀
    let S₂ : Finset ℕ := S₁.filter (fun m => ¬ m % p = r₀)
    refine ⟨b, S₂, (Finset.filter_subset _ _).trans hS₁_sub, ?_, ?_⟩
    · intro m hmS hm_avoid
      rw [Finset.mem_filter]
      refine ⟨hS₁_mem m hmS fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := fun h => hpP (h ▸ hq)
        simpa [b, Function.update_of_ne hqp] using hm_avoid q (Finset.mem_insert_of_mem hq)
      · intro hmod
        apply hm_avoid p (Finset.mem_insert_self p P)
        simp only [b, Function.update_self, Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt]
        exact hmod
    · have hcard_add :
          (S₁.filter (fun m => m % p = r₀)).card + S₂.card = S₁.card :=
        Finset.card_filter_add_card_filter_not (s := S₁) (p := fun m => m % p = r₀)
      have hcard_add_real :
          ((S₁.filter (fun m => m % p = r₀)).card : ℝ) + (S₂.card : ℝ) = (S₁.card : ℝ) := by
        exact_mod_cast hcard_add
      have hstep : (S₂.card : ℝ) ≤ (S₁.card : ℝ) * (1 - 1 / (p : ℝ)) := by
        have : (S₁.card : ℝ) * (1 - 1 / (p : ℝ)) = (S₁.card : ℝ) - (S₁.card : ℝ) / (p : ℝ) := by
          ring
        linarith
      have hfac_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
        have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      calc (S₂.card : ℝ)
          ≤ (S₁.card : ℝ) * (1 - 1 / (p : ℝ)) := hstep
        _ ≤ ((S.card : ℝ) * ∏ q ∈ P, (1 - 1 / (q : ℝ))) * (1 - 1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hb₀ hfac_nonneg
        _ = (S.card : ℝ) * ∏ q ∈ insert p P, (1 - 1 / (q : ℝ)) := by
            rw [Finset.prod_insert hpP]; ring

private lemma exists_crt_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ → ℕ) :
    ∃ x : ℕ, x < ∏ p ∈ P, p ∧ ∀ p ∈ P, x ≡ a p [MOD p] := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨x₀, hx₀_lt, hx₀_mod⟩ := ih hP'
    have hcop : p.Coprime (∏ q ∈ P, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hP' q hq)).mpr fun h => hpP (h ▸ hq)
    have hprod_ne : (∏ q ∈ P, q) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr fun q hq => (hP' q hq).ne_zero
    let cr := Nat.chineseRemainder hcop (a p) x₀
    refine ⟨cr.val, ?_, ?_⟩
    · rw [Finset.prod_insert hpP]
      exact Nat.chineseRemainder_lt_mul hcop (a p) x₀ hp.ne_zero hprod_ne
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hqP
      · exact cr.prop.1
      · have hdvd : q ∣ ∏ r ∈ P, r := Finset.dvd_prod_of_mem id hqP
        exact (cr.prop.2.of_dvd hdvd).trans (hx₀_mod q hqP)

private lemma exists_chebyshev_upper :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ N₀, (Nat.primeCounting n : ℝ) ≤ 3 * (n : ℝ) / Real.log n := by
  have hev := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨max 2 (Nat.ceil X₀), le_max_left _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnX : X₀ ≤ (n : ℝ) := (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have h1 := hX₀ (n : ℝ) hnX
  rw [Nat.floor_natCast] at h1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog4 : Real.log 4 + 1 ≤ 3 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have h2 := Real.log_two_lt_d9
    linarith
  calc (Nat.primeCounting n : ℝ)
      ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log n := h1
    _ ≤ 3 * (n : ℝ) / Real.log n := by
        gcongr

private lemma primeCounting_ge_quarter {y : ℕ} (hy : 100 ≤ y) :
    (1 / 4 : ℝ) * (y : ℝ) / Real.log y ≤ (Nat.primeCounting y : ℝ) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hy1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  have hsqrt_pos : 0 < Real.sqrt ((y : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hlog_le : Real.log ((y : ℝ) + 1) ≤ 2 * Real.sqrt ((y : ℝ) + 1) := by
    have hsq : Real.sqrt ((y : ℝ) + 1) ^ 2 = (y : ℝ) + 1 := Real.sq_sqrt (by linarith)
    calc Real.log ((y : ℝ) + 1)
        = Real.log (Real.sqrt ((y : ℝ) + 1) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt ((y : ℝ) + 1)) := by rw [Real.log_pow]; ring
      _ ≤ 2 * (Real.sqrt ((y : ℝ) + 1) - 1) := by
          linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      _ ≤ 2 * Real.sqrt ((y : ℝ) + 1) := by linarith
  have hsqrt_le : 2 * Real.sqrt ((y : ℝ) + 1) ≤ (1 / 4 : ℝ) * (y : ℝ) := by
    have h1 : Real.sqrt ((y : ℝ) + 1) ≤ (y : ℝ) / 8 := by
      rw [Real.sqrt_le_left (by linarith)]
      have hy100 : (100 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      nlinarith
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpi := Chebyshev.pi_ge y
  have hnum : (1 / 4 : ℝ) * (y : ℝ) ≤ (y : ℝ) * Real.log 2 - Real.log ((y : ℝ) + 1) := by
    nlinarith
  calc (1 / 4 : ℝ) * (y : ℝ) / Real.log y
      ≤ ((y : ℝ) * Real.log 2 - Real.log ((y : ℝ) + 1)) / Real.log y :=
        div_le_div_of_nonneg_right hnum hlog_pos.le
    _ ≤ (Nat.primeCounting y : ℝ) := by simpa using hpi

private lemma large_primes_card_ge {N₀ y : ℕ}
    (hcheb : ∀ n ≥ N₀, (Nat.primeCounting n : ℝ) ≤ 3 * (n : ℝ) / Real.log n)
    (hy1 : 16384 ≤ y) (hy2 : 64 * N₀ + 64 ≤ y) :
    (1 / 8 : ℝ) * (y : ℝ) / Real.log y ≤
      ((Nat.primesLE y \ Nat.primesLE (y / 64)).card : ℝ) := by
  have hm_ge : N₀ ≤ y / 64 := by omega
  have hy100 : 100 ≤ y := by omega
  have hlog_y_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hm_cast_le : ((y / 64 : ℕ) : ℝ) ≤ (y : ℝ) / 64 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    exact_mod_cast Nat.div_mul_le_self y 64
  have hm_cast_ge : (y : ℝ) / 128 ≤ ((y / 64 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 128)]
    have : y ≤ (y / 64) * 128 := by omega
    exact_mod_cast this
  have hsqrt_le_m : Real.sqrt (y : ℝ) ≤ ((y / 64 : ℕ) : ℝ) := by
    refine le_trans ?_ hm_cast_ge
    rw [Real.sqrt_le_left (by positivity)]
    have hy16384 : (16384 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
    nlinarith
  have hlog_m_ge : Real.log (y : ℝ) / 2 ≤ Real.log ((y / 64 : ℕ) : ℝ) := by
    calc Real.log (y : ℝ) / 2
        = Real.log (Real.sqrt (y : ℝ)) := (Real.log_sqrt (by positivity)).symm
      _ ≤ Real.log ((y / 64 : ℕ) : ℝ) :=
          Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsqrt_le_m
  have hpi_m_le : (Nat.primeCounting (y / 64) : ℝ) ≤ (3 / 32 : ℝ) * (y : ℝ) / Real.log y := by
    calc (Nat.primeCounting (y / 64) : ℝ)
        ≤ 3 * ((y / 64 : ℕ) : ℝ) / Real.log ((y / 64 : ℕ) : ℝ) := hcheb (y / 64) hm_ge
      _ ≤ 3 * ((y : ℝ) / 64) / (Real.log (y : ℝ) / 2) := by
          gcongr
      _ = (3 / 32 : ℝ) * (y : ℝ) / Real.log y := by ring
  have hpi_y_ge := primeCounting_ge_quarter hy100
  have hsub : Nat.primesLE (y / 64) ⊆ Nat.primesLE y := Nat.primesLE_mono (Nat.div_le_self y 64)
  have hcard : (Nat.primesLE y \ Nat.primesLE (y / 64)).card =
      Nat.primeCounting y - Nat.primeCounting (y / 64) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  have hle_pi : Nat.primeCounting (y / 64) ≤ Nat.primeCounting y :=
    Nat.monotone_primeCounting (Nat.div_le_self y 64)
  rw [hcard, Nat.cast_sub hle_pi]
  have hdiff : (1 / 4 : ℝ) * (y : ℝ) / Real.log y - (3 / 32 : ℝ) * (y : ℝ) / Real.log y -
      (1 / 8 : ℝ) * (y : ℝ) / Real.log y = (1 / 32 : ℝ) * ((y : ℝ) / Real.log y) := by
    ring
  have hnonneg : 0 ≤ (y : ℝ) / Real.log y := div_nonneg (by positivity) hlog_y_pos.le
  linarith

private lemma smooth_card_le_sixteenth {K w y : ℕ} (hK : 1 ≤ K) (hy1 : 2 ≤ y)
    (hy2 : (64 * 2 ^ ((w + 1).primesBelow.card) * K) ^ 4 ≤ y) :
    ((Nat.smoothNumbersUpTo (K * y) (w + 1)).card : ℝ) ≤
      (1 / 16 : ℝ) * (y : ℝ) / Real.log y := by
  let Cw : ℕ := 2 ^ ((w + 1).primesBelow.card)
  let B : ℕ := 64 * Cw * K
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  let t : ℝ := Real.sqrt (Real.sqrt (y : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have ht_sq : t ^ 2 = Real.sqrt (y : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht_four : t ^ 4 = (y : ℝ) := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = Real.sqrt (y : ℝ) ^ 2 := by rw [ht_sq]
      _ = (y : ℝ) := Real.sq_sqrt (by positivity)
  have hB_le_t : (B : ℝ) ≤ t := by
    have hB4 : (B : ℝ) ^ 4 ≤ t ^ 4 := by
      rw [ht_four]
      exact_mod_cast hy2
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) ht_pos.le hB4
  have hlog_le : Real.log (y : ℝ) ≤ 4 * t := by
    calc Real.log (y : ℝ) = Real.log (t ^ 4) := by rw [ht_four]
      _ = 4 * Real.log t := by rw [Real.log_pow]; ring
      _ ≤ 4 * (t - 1) := by linarith [Real.log_le_sub_one_of_pos ht_pos]
      _ ≤ 4 * t := by linarith
  have hsqrt_Ky : ((Nat.sqrt (K * y) : ℕ) : ℝ) ≤ (K : ℝ) * t ^ 2 := by
    have h1 : ((Nat.sqrt (K * y) : ℕ) : ℝ) ≤ Real.sqrt ((K * y : ℕ) : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact_mod_cast Nat.sqrt_le (K * y)
    have h2 : Real.sqrt ((K * y : ℕ) : ℝ) = Real.sqrt (K : ℝ) * Real.sqrt (y : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    have hK_le : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith
    calc ((Nat.sqrt (K * y) : ℕ) : ℝ)
        ≤ Real.sqrt (K : ℝ) * Real.sqrt (y : ℝ) := h2 ▸ h1
      _ ≤ (K : ℝ) * Real.sqrt (y : ℝ) := mul_le_mul_of_nonneg_right hK_le (Real.sqrt_nonneg _)
      _ = (K : ℝ) * t ^ 2 := by rw [ht_sq]
  have hcard_le : ((Nat.smoothNumbersUpTo (K * y) (w + 1)).card : ℝ) ≤
      (Cw : ℝ) * ((Nat.sqrt (K * y) : ℕ) : ℝ) := by
    exact_mod_cast Nat.smoothNumbersUpTo_card_le (K * y) (w + 1)
  have hmul : ((Nat.smoothNumbersUpTo (K * y) (w + 1)).card : ℝ) * (16 * Real.log y) ≤ (y : ℝ) := by
    calc ((Nat.smoothNumbersUpTo (K * y) (w + 1)).card : ℝ) * (16 * Real.log y)
        ≤ ((Cw : ℝ) * ((Nat.sqrt (K * y) : ℕ) : ℝ)) * (16 * Real.log y) := by
          gcongr
      _ ≤ ((Cw : ℝ) * ((K : ℝ) * t ^ 2)) * (16 * (4 * t)) := by
          gcongr
      _ = (B : ℝ) * t ^ 3 := by
          simp only [B, Nat.cast_mul, Nat.cast_ofNat]
          ring
      _ ≤ t * t ^ 3 := by
          gcongr
      _ = (y : ℝ) := by
          rw [← ht_four]; ring
  rw [show (1 / 16 : ℝ) * (y : ℝ) / Real.log y = (y : ℝ) / (16 * Real.log y) by ring]
  exact (le_div_iff₀ (by positivity)).mpr hmul

private lemma exists_covering_of_bounds {K N₀ w y : ℕ}
    (hK : 1 ≤ K)
    (hcheb : ∀ n ≥ N₀, (Nat.primeCounting n : ℝ) ≤ 3 * (n : ℝ) / Real.log n)
    (hw : ∏ p ∈ Nat.primesLE w, (1 - 1 / (p : ℝ)) < 1 / (4096 * (K : ℝ) ^ 2))
    (hy16384 : 16384 ≤ y) (hy_N0 : 64 * N₀ + 64 ≤ y) (hw_le_div : w ≤ y / 64)
    (hy_smooth : (64 * 2 ^ ((w + 1).primesBelow.card) * K) ^ 4 ≤ y) :
    ∃ x : ℕ, y ≤ x ∧ x < 2 * 4 ^ y ∧
      ∀ m ∈ Finset.Icc 1 (K * y), ¬ (x + m).Prime := by
  classical
  have hy2 : 2 ≤ y := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hlog_y_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  let P₁ : Finset ℕ := Nat.primesLE w
  let P₂ : Finset ℕ := Nat.primesLE (y / 64) \ Nat.primesLE w
  let P₃ : Finset ℕ := Nat.primesLE y \ Nat.primesLE (y / 64)
  let T : Finset ℕ := (Finset.Icc 1 (K * y)).filter (fun m => ∃ q, q.Prime ∧ y / 64 < q ∧ q ∣ m)
  have hT_sub : T ⊆ (Finset.Icc 1 (64 * K)).biUnion
      (fun d => (Nat.primesLE (K * y)).image (· * d)) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmKy⟩, q, hq_prime, hq_gt, ⟨d, rfl⟩⟩
    rw [Finset.mem_biUnion]
    have hd_pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp at hm1
      · exact hd
    have h64q : y < 64 * q := by omega
    have hd_lt : d < 64 * K := by
      have h1 : y * d < (64 * q) * d := Nat.mul_lt_mul_of_pos_right h64q (by omega)
      have h2 : (64 * q) * d = 64 * (q * d) := by ring
      have h3 : 64 * (q * d) ≤ 64 * (K * y) := Nat.mul_le_mul_left 64 hmKy
      have h4 : y * d < y * (64 * K) := by
        calc y * d < 64 * (q * d) := h2 ▸ h1
          _ ≤ 64 * (K * y) := h3
          _ = y * (64 * K) := by ring
      exact Nat.lt_of_mul_lt_mul_left h4
    refine ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, le_of_lt hd_lt⟩, ?_⟩
    rw [Finset.mem_image]
    have hq_le : q ≤ K * y := le_trans (Nat.le_mul_of_pos_right q (by omega)) hmKy
    exact ⟨q, Nat.mem_primesLE.mpr ⟨hq_le, hq_prime⟩, rfl⟩
  have hT_card_nat : T.card ≤ 64 * K * Nat.primeCounting (K * y) := by
    calc T.card
        ≤ ((Finset.Icc 1 (64 * K)).biUnion
            (fun d => (Nat.primesLE (K * y)).image (· * d))).card := Finset.card_le_card hT_sub
      _ ≤ ∑ d ∈ Finset.Icc 1 (64 * K), ((Nat.primesLE (K * y)).image (· * d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.Icc 1 (64 * K), (Nat.primesLE (K * y)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = (Finset.Icc 1 (64 * K)).card * (Nat.primesLE (K * y)).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = 64 * K * Nat.primeCounting (K * y) := by
          rw [Nat.card_Icc, Nat.primesLE_card_eq_primeCounting, Nat.add_sub_cancel]
  have hKy_ge_N0 : N₀ ≤ K * y := by
    have : N₀ ≤ y := by omega
    exact le_trans this (Nat.le_mul_of_pos_left y (by omega))
  have hlog_Ky_ge : Real.log (y : ℝ) ≤ Real.log ((K * y : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.le_mul_of_pos_left y (by omega)
  have hT_card_real : (T.card : ℝ) ≤ 192 * (K : ℝ) ^ 2 * ((y : ℝ) / Real.log y) := by
    have hpi_Ky : (Nat.primeCounting (K * y) : ℝ) ≤ 3 * (K : ℝ) * (y : ℝ) / Real.log y := by
      calc (Nat.primeCounting (K * y) : ℝ)
          ≤ 3 * ((K * y : ℕ) : ℝ) / Real.log ((K * y : ℕ) : ℝ) := hcheb (K * y) hKy_ge_N0
        _ ≤ 3 * ((K * y : ℕ) : ℝ) / Real.log (y : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlog_y_pos hlog_Ky_ge
        _ = 3 * (K : ℝ) * (y : ℝ) / Real.log y := by push_cast; ring
    calc (T.card : ℝ)
        ≤ (64 * K * Nat.primeCounting (K * y) : ℕ) := by exact_mod_cast hT_card_nat
      _ = 64 * (K : ℝ) * (Nat.primeCounting (K * y) : ℝ) := by push_cast; ring
      _ ≤ 64 * (K : ℝ) * (3 * (K : ℝ) * (y : ℝ) / Real.log y) := by gcongr
      _ = 192 * (K : ℝ) ^ 2 * ((y : ℝ) / Real.log y) := by ring
  -- Zone 1: Greedy residue choice on P₁ = primesLE w
  obtain ⟨b₁, T', _, hT'_mem, hb₁⟩ := exists_greedy_residues P₁ T
    (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)
  have hT'_card : (T'.card : ℝ) ≤ (1 / 16 : ℝ) * (y : ℝ) / Real.log y := by
    have hprod_nonneg : 0 ≤ ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    have hnonneg : 0 ≤ (y : ℝ) / Real.log y := div_nonneg (by positivity) hlog_y_pos.le
    calc (T'.card : ℝ)
        ≤ (T.card : ℝ) * ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) := hb₁
      _ ≤ (192 * (K : ℝ) ^ 2 * ((y : ℝ) / Real.log y)) * (1 / (4096 * (K : ℝ) ^ 2)) :=
          mul_le_mul hT_card_real hw.le hprod_nonneg (by positivity)
      _ = (192 / 4096 : ℝ) * ((y : ℝ) / Real.log y) := by
          field_simp [hK_ne]
      _ ≤ (1 / 16 : ℝ) * ((y : ℝ) / Real.log y) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnonneg
      _ = (1 / 16 : ℝ) * (y : ℝ) / Real.log y := by ring
  -- Survivors after Zone 1 and Zone 2
  let R : Finset ℕ := (Finset.Icc 1 (K * y)).filter
    (fun m => (∀ p ∈ P₁, ¬ m ≡ b₁ p [MOD p]) ∧ (∀ p ∈ P₂, ¬ p ∣ m))
  have hR_sub : R ⊆ T' ∪ Nat.smoothNumbersUpTo (K * y) (w + 1) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmKy⟩, hmP₁, hmP₂⟩
    rw [Finset.mem_union]
    by_cases hsm : m ∈ Nat.smoothNumbers (w + 1)
    · exact Or.inr (Nat.mem_smoothNumbersUpTo.mpr ⟨hmKy, hsm⟩)
    · left
      rw [Nat.mem_smoothNumbers'] at hsm
      push Not at hsm
      obtain ⟨q, hq_prime, hq_dvd, hq_ge⟩ := hsm
      have hq_gt_div : y / 64 < q := by
        by_contra! hq_le
        have hqP₂ : q ∈ P₂ := by
          rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
          exact ⟨⟨hq_le, hq_prime⟩, fun h => by omega⟩
        exact hmP₂ q hqP₂ hq_dvd
      have hmT : m ∈ T := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm1, hmKy⟩, q, hq_prime, hq_gt_div, hq_dvd⟩
      exact hT'_mem m hmT hmP₁
  have hR_le_P3 : R.card ≤ P₃.card := by
    have hR_real : (R.card : ℝ) ≤ (P₃.card : ℝ) := by
      have hsm_le := smooth_card_le_sixteenth (K := K) (w := w) (y := y) hK hy2 hy_smooth
      have hP3_ge : (1 / 8 : ℝ) * (y : ℝ) / Real.log y ≤ (P₃.card : ℝ) :=
        large_primes_card_ge hcheb hy16384 hy_N0
      have hcard_union : (R.card : ℝ) ≤
          (T'.card : ℝ) + ((Nat.smoothNumbersUpTo (K * y) (w + 1)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
      have hsum : (1 / 16 : ℝ) * (y : ℝ) / Real.log y + (1 / 16 : ℝ) * (y : ℝ) / Real.log y =
          (1 / 8 : ℝ) * (y : ℝ) / Real.log y := by ring
      linarith
    exact_mod_cast hR_real
  -- Zone 3: inject R into P₃
  let eR : {r // r ∈ R} ≃ Fin R.card := R.equivFin
  let eP : {q // q ∈ P₃} ≃ Fin P₃.card := P₃.equivFin
  let f : {r // r ∈ R} → {q // q ∈ P₃} :=
    fun r => eP.symm ⟨(eR r).val, lt_of_lt_of_le (eR r).isLt hR_le_P3⟩
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have h1 := congrArg eP h
    simp only [f, Equiv.apply_symm_apply] at h1
    have h2 : (eR r₁).val = (eR r₂).val := by simpa [Fin.ext_iff] using h1
    exact eR.injective (Fin.ext h2)
  let b₃ : ℕ → ℕ := fun q =>
    if hq : ∃ r : {r // r ∈ R}, (f r).val = q then (Classical.choose hq).val else 0
  let b : ℕ → ℕ := fun p =>
    if p ∈ P₁ then b₁ p
    else if p ∈ P₂ then 0
    else b₃ p
  have hcover : ∀ m ∈ Finset.Icc 1 (K * y), ∃ p ∈ Nat.primesLE y, m ≡ b p [MOD p] := by
    intro m hm
    by_cases h1 : ∃ p ∈ P₁, m ≡ b₁ p [MOD p]
    · obtain ⟨p, hp, hmod⟩ := h1
      have hp_y : p ∈ Nat.primesLE y :=
        Nat.primesLE_mono (hw_le_div.trans (Nat.div_le_self y 64)) hp
      exact ⟨p, hp_y, by simpa [b, hp] using hmod⟩
    · push Not at h1
      by_cases h2 : ∃ p ∈ P₂, p ∣ m
      · obtain ⟨p, hp, hdvd⟩ := h2
        have hp_not1 : p ∉ P₁ := (Finset.mem_sdiff.mp hp).2
        have hp_y : p ∈ Nat.primesLE y :=
          Nat.primesLE_mono (Nat.div_le_self y 64) (Finset.mem_sdiff.mp hp).1
        refine ⟨p, hp_y, ?_⟩
        simp only [b, hp_not1, ↓reduceIte, hp]
        exact Nat.modEq_zero_iff_dvd.mpr hdvd
      · push Not at h2
        have hmR : m ∈ R := Finset.mem_filter.mpr ⟨hm, h1, h2⟩
        let r : {r // r ∈ R} := ⟨m, hmR⟩
        let q : ℕ := (f r).val
        have hqP3 : q ∈ P₃ := (f r).prop
        have hq_not_div : q ∉ Nat.primesLE (y / 64) := (Finset.mem_sdiff.mp hqP3).2
        have hq_not1 : q ∉ P₁ := fun h => hq_not_div (Nat.primesLE_mono hw_le_div h)
        have hq_not2 : q ∉ P₂ := fun h => hq_not_div (Finset.mem_sdiff.mp h).1
        have hq_y : q ∈ Nat.primesLE y := (Finset.mem_sdiff.mp hqP3).1
        have hq_ex : ∃ s : {r // r ∈ R}, (f s).val = q := ⟨r, rfl⟩
        have hchoose : Classical.choose hq_ex = r :=
          hf_inj (Subtype.ext (Classical.choose_spec hq_ex))
        have hb3 : b₃ q = m := by
          simp only [b₃, hq_ex, ↓reduceDIte, hchoose, r]
        refine ⟨q, hq_y, ?_⟩
        simp only [b, hq_not1, hq_not2, ↓reduceIte, hb3]
        rfl
  obtain ⟨x₀, hx₀_lt, hx₀_mod⟩ := exists_crt_primes (Nat.primesLE y)
    (fun p hp => Nat.prime_of_mem_primesLE hp) (fun p => p - b p % p)
  rw [← primorial_eq_prod_primesLE] at hx₀_lt
  let x : ℕ := x₀ + primorial y
  refine ⟨x, ?_, ?_, ?_⟩
  · exact le_trans le_primorial_self (Nat.le_add_left _ _)
  · calc x = x₀ + primorial y := rfl
      _ < primorial y + primorial y := Nat.add_lt_add_right hx₀_lt _
      _ = 2 * primorial y := by ring
      _ ≤ 2 * 4 ^ y := Nat.mul_le_mul_left 2 (primorial_le_four_pow y)
  · intro m hm
    obtain ⟨p, hp_mem, hmod⟩ := hcover m hm
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp_mem
    have hp_le_y : p ≤ y := Nat.le_of_mem_primesLE hp_mem
    have hp_dvd_prim : p ∣ primorial y := hp_prime.dvd_primorial_iff.mpr hp_le_y
    have hmod_x0 : x₀ ≡ p - b p % p [MOD p] := hx₀_mod p hp_mem
    have hmod_m : m ≡ b p % p [MOD p] := hmod.trans (Nat.mod_modEq (b p) p).symm
    have hmod_sum : x₀ + m ≡ 0 [MOD p] := by
      have h1 : x₀ + m ≡ (p - b p % p) + b p % p [MOD p] := hmod_x0.add hmod_m
      have h2 : (p - b p % p) + b p % p = p := Nat.sub_add_cancel (Nat.mod_lt (b p) hp_prime.pos).le
      rw [h2] at h1
      exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    have hp_dvd_x0m : p ∣ x₀ + m := Nat.modEq_zero_iff_dvd.mp hmod_sum
    have hp_dvd_xm : p ∣ x + m := by
      have : x + m = (x₀ + m) + primorial y := by ring
      rw [this]
      exact dvd_add hp_dvd_x0m hp_dvd_prim
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hp_lt : p < x + m := by
      have : y ≤ x := le_trans le_primorial_self (Nat.le_add_left _ _)
      omega
    intro hxm_prime
    rcases (Nat.dvd_prime hxm_prime).mp hp_dvd_xm with h1 | h2
    · exact hp_prime.ne_one h1
    · omega

private lemma exists_covering_shift (K X₀ : ℕ) (hK : 1 ≤ K) :
    ∃ y x : ℕ, X₀ ≤ x ∧ y ≤ x ∧ x < 2 * 4 ^ y ∧ 2 ≤ y ∧
      ∀ m ∈ Finset.Icc 1 (K * y), ¬ (x + m).Prime := by
  obtain ⟨N₀, _, hcheb⟩ := exists_chebyshev_upper
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  obtain ⟨w, hw⟩ := exists_prod_one_sub_inv_primes_lt (ε := 1 / (4096 * (K : ℝ) ^ 2)) (by positivity)
  set Y₁ : ℕ := max 16384 (64 * max N₀ (w + 1) + 64)
  set Y₂ : ℕ := (64 * 2 ^ ((w + 1).primesBelow.card) * K) ^ 4
  set y : ℕ := max (max Y₁ Y₂) X₀
  have hy_Y1 : Y₁ ≤ y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy_Y2 : Y₂ ≤ y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hy_X0 : X₀ ≤ y := le_max_right _ _
  have hy16384 : 16384 ≤ y := le_trans (le_max_left _ _) hy_Y1
  have hy_div_bound : 64 * max N₀ (w + 1) + 64 ≤ y := le_trans (le_max_right _ _) hy_Y1
  have hy_N0 : 64 * N₀ + 64 ≤ y := by
    have : N₀ ≤ max N₀ (w + 1) := le_max_left _ _
    omega
  have hw_le_div : w ≤ y / 64 := by
    have : w + 1 ≤ max N₀ (w + 1) := le_max_right _ _
    omega
  have hy2 : 2 ≤ y := by omega
  obtain ⟨x, hy_le_x, hx_lt, hcomp⟩ :=
    exists_covering_of_bounds hK hcheb hw hy16384 hy_N0 hw_le_div hy_Y2
  exact ⟨y, x, hy_X0.trans hy_le_x, hy_le_x, hx_lt, hy2, hcomp⟩

private lemma exists_large_normalizedGap (M : ℝ) (N₀ : ℕ) :
    ∃ n ≥ N₀, M ≤ normalizedGap n := by
  let K : ℕ := max 1 (Nat.ceil (3 * M))
  have hK : 1 ≤ K := le_max_left _ _
  let N₀' : ℕ := max N₀ 2
  obtain ⟨y, x, hx_ge, _, hx_lt, hy2, hcomp⟩ :=
    exists_covering_shift K (N₀'.nth Nat.Prime) hK
  have hpc_N0' : Nat.primeCounting (N₀'.nth Nat.Prime) = N₀' + 1 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
    simp only [Nat.prime_nth_prime, ↓reduceIte]
    exact congrArg (· + 1) (Nat.primeCounting'_nth_eq N₀')
  have hpc_x_ge : N₀' + 1 ≤ Nat.primeCounting x := by
    rw [← hpc_N0']
    exact Nat.monotone_primeCounting hx_ge
  let k : ℕ := Nat.primeCounting x - 1
  have hk_add : k + 1 = Nat.primeCounting x := Nat.sub_add_cancel (by omega)
  have hk_ge_N0' : N₀' ≤ k := by omega
  have hk_ge_N0 : N₀ ≤ k := (le_max_left N₀ 2).trans hk_ge_N0'
  have hk_ge_2 : 2 ≤ k := (le_max_right N₀ 2).trans hk_ge_N0'
  have hpk_le : k.nth Nat.Prime ≤ x := by
    have hlt : k < Nat.count Nat.Prime (x + 1) := by
      change k < Nat.primeCounting x
      omega
    have := Nat.nth_lt_of_lt_count hlt
    omega
  have hpk1_gt : x + K * y < (k + 1).nth Nat.Prime := by
    by_contra! hle
    have hx_lt_pk1 : x < (k + 1).nth Nat.Prime := by
      by_contra! hle_x
      have hpc_pk1 : Nat.primeCounting ((k + 1).nth Nat.Prime) = k + 2 := by
        rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
        simp only [Nat.prime_nth_prime, ↓reduceIte]
        exact congrArg (· + 1) (Nat.primeCounting'_nth_eq (k + 1))
      have := Nat.monotone_primeCounting hle_x
      omega
    let m : ℕ := (k + 1).nth Nat.Prime - x
    have hm_mem : m ∈ Finset.Icc 1 (K * y) := by
      rw [Finset.mem_Icc]
      omega
    have hxm : x + m = (k + 1).nth Nat.Prime := Nat.add_sub_cancel' hx_lt_pk1.le
    exact hcomp m hm_mem (hxm ▸ Nat.prime_nth_prime (k + 1))
  have hgap : K * y ≤ primeGap k := by
    unfold primeGap
    omega
  have hk_le_x : k ≤ x := le_trans (by have := Nat.add_two_le_nth_prime k; omega) hpk_le
  have hlog_k_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlog_k_le : Real.log (k : ℝ) ≤ 3 * (y : ℝ) := by
    have hkx_real : (k : ℝ) ≤ (2 * 4 ^ y : ℝ) := by
      have : k ≤ 2 * 4 ^ y := le_trans hk_le_x hx_lt.le
      exact_mod_cast this
    calc Real.log (k : ℝ)
        ≤ Real.log (2 * 4 ^ y : ℝ) := Real.log_le_log (by positivity) hkx_real
      _ = Real.log 2 + (y : ℝ) * Real.log 4 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ = Real.log 2 + 2 * (y : ℝ) * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      _ ≤ 3 * (y : ℝ) := by
          have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
          have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
          nlinarith
  refine ⟨k, hk_ge_N0, ?_⟩
  unfold normalizedGap
  have hM_le : M ≤ (K : ℝ) / 3 := by
    have h1 : 3 * M ≤ (K : ℝ) :=
      (Nat.le_ceil (3 * M)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (3 * M)))
    linarith
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  calc M ≤ (K : ℝ) / 3 := hM_le
    _ = ((K * y : ℕ) : ℝ) / (3 * (y : ℝ)) := by push_cast; field_simp
    _ ≤ ((K * y : ℕ) : ℝ) / Real.log (k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_k_pos hlog_k_le
    _ ≤ (primeGap k : ℝ) / Real.log (k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgap) hlog_k_pos.le

/--
$\infty \in S$ by Westzynthius's result [We31] on arbitrarily large normalized prime gaps.
-/
theorem erdos_5.variants.westzynthius :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop atTop := by
  let step : ℕ → ℕ := fun i =>
    Nat.rec
      (Classical.choose (exists_large_normalizedGap 0 0))
      (fun j prev => Classical.choose (exists_large_normalizedGap (j + 1 : ℝ) (prev + 1)))
      i
  have hstep_succ : ∀ i, step i + 1 ≤ step (i + 1) ∧ (i + 1 : ℝ) ≤ normalizedGap (step (i + 1)) := by
    intro i
    exact Classical.choose_spec (exists_large_normalizedGap (i + 1 : ℝ) (step i + 1))
  have hstep_zero : (0 : ℝ) ≤ normalizedGap (step 0) :=
    (Classical.choose_spec (exists_large_normalizedGap 0 0)).2
  refine ⟨step, strictMono_nat_of_lt_succ fun i => (hstep_succ i).1, ?_⟩
  refine tendsto_atTop_mono (fun i => ?_) tendsto_natCast_atTop_atTop
  cases i with
  | zero => simpa using hstep_zero
  | succ j =>
    push_cast
    exact (hstep_succ j).2

end Erdos5
