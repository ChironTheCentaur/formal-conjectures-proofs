module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic

/-!
# Erdős Problem 373: Finiteness of nontrivial factorial products `n! = a₁! ⋯ aₖ!`

Statements copied verbatim from `google-deepmind/formal-conjectures` @ `5df6107b`,
`FormalConjectures/ErdosProblems/373.lean` (using `Mathlib.Data.Nat.MaxPrimeFac`, which is
extensionally equal to `if n = 1 then 1 else n.primeFactorsList.getLastI` for all `n : ℕ`):

* `Erdos373.erdos_373.variants.of_lower_bound`
* `Erdos373.erdos_373.variants.of_limit`

Proof via Bertrand's postulate, Legendre's 2-adic valuation identity `v₂(m!) = m - s₂(m)`,
and a two-stage elementary Stirling/`v₂` bootstrap.
-/

@[expose] public section

open scoped Nat

namespace Erdos373

/--
Let `S` be the set of non-trivial solutions to the equation `n! = a₁! ··· aₖ!`
such that `a₁ ≥ ... ≥ aₖ` and `n-1 > a₁`.
-/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

private lemma list_factorial_prod_ne_zero (l : List ℕ) : (l.map Nat.factorial).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (Nat.factorial_ne_zero a) ih

private lemma list_factorial_prod_pos (l : List ℕ) : 0 < (l.map Nat.factorial).prod :=
  Nat.pos_of_ne_zero (list_factorial_prod_ne_zero l)

private lemma prime_dvd_list_factorial_prod {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, p ∣ (l.map Nat.factorial).prod → ∃ a ∈ l, p ∣ a !
  | [], h => absurd h hp.not_dvd_one
  | a :: t, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rcases prime_dvd_list_factorial_prod hp ht with ⟨b, hb, hpb⟩
      exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩

private lemma factorial_le_pow_self : ∀ m : ℕ, m ! ≤ m ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (m + 1) ?_
    exact (factorial_le_pow_self m).trans (Nat.pow_le_pow_left (Nat.le_succ m) m)

private lemma log_factorial_le_mul_log (m : ℕ) :
    Real.log ((m ! : ℕ) : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hle : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast factorial_le_pow_self m
    calc
      Real.log ((m ! : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ m) :=
        Real.log_le_log (by positivity) hle
      _ = (m : ℝ) * Real.log (m : ℝ) := Real.log_pow (m : ℝ) m

private lemma log_factorial_le_stirling :
    ∀ m : ℕ, Real.log ((m ! : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) - (m : ℝ)
  | 0 => by simp
  | m + 1 => by
    have ih := log_factorial_le_stirling m
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hfac : (((m + 1) ! : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hlog_step : 1 ≤ ((m : ℝ) + 2) * (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) := by
      rw [← Real.log_div hm2.ne' hm1.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm2 hm1)
      have h2 : 1 - (((m : ℝ) + 2) / ((m : ℝ) + 1))⁻¹ = 1 / ((m : ℝ) + 2) := by
        field_simp
        ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 hm2.le
      have h4 : ((m : ℝ) + 2) * (1 / ((m : ℝ) + 2)) = 1 := by field_simp
      linarith
    rw [hfac, Real.log_mul hm1.ne' (by positivity)]
    push_cast
    have hadd : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [hadd]
    linarith

private lemma factorial_mul_pow_le_factorial_add (a : ℕ) :
    ∀ D : ℕ, a ! * (a + 1) ^ D ≤ (a + D) !
  | 0 => by simp
  | D + 1 => by
    have ih := factorial_mul_pow_le_factorial_add a D
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    calc
      a ! * (a + 1) ^ D * (a + 1) ≤ (a + D) ! * (a + 1) := Nat.mul_le_mul_right _ ih
      _ ≤ (a + D) ! * (a + D + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (a + D + 1) * (a + D) ! := Nat.mul_comm _ _

private lemma padicValNat_two_factorial_list_prod (l : List ℕ) :
    padicValNat 2 ((l.map Nat.factorial).prod) =
      (l.map (fun a => padicValNat 2 (a !))).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [padicValNat.mul (Nat.factorial_ne_zero a) (list_factorial_prod_ne_zero t), ih]

private lemma le_three_mul_padicValNat_two_factorial {m : ℕ} (hm : 2 ≤ m) :
    m ≤ 3 * padicValNat 2 (m !) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : m / 2 ≤ padicValNat 2 (m !) := by
    rw [← padicValNat_mul_div_factorial (p := 2) m, padicValNat_factorial_mul]
    exact Nat.le_add_left _ _
  omega

private lemma list_sum_le_length_of_le_one :
    ∀ {ds : List ℕ}, (∀ d ∈ ds, d ≤ 1) → ds.sum ≤ ds.length
  | [], _ => by simp
  | d :: ds, h => by
    simp only [List.sum_cons, List.length_cons]
    have hd : d ≤ 1 := h d List.mem_cons_self
    have hds := list_sum_le_length_of_le_one (fun x hx => h x (List.mem_cons_of_mem d hx))
    omega

private lemma le_padicValNat_two_factorial_add_log {m n : ℕ} (hmn : m ≤ n) :
    m ≤ padicValNat 2 (m !) + (Nat.log 2 n + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hleg : padicValNat 2 (m !) = m - (Nat.digits 2 m).sum := by
    simpa using sub_one_mul_padicValNat_factorial (p := 2) m
  have hsum : (Nat.digits 2 m).sum ≤ (Nat.digits 2 m).length :=
    list_sum_le_length_of_le_one fun d hd =>
      Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
  have hlen : (Nat.digits 2 m).length ≤ Nat.log 2 n + 1 :=
    (Nat.digits_length_le_iff (by norm_num) m).mpr
      (lt_of_le_of_lt hmn (Nat.lt_pow_succ_log_self (by norm_num) n))
  omega

private lemma log_list_factorial_prod (l : List ℕ) :
    Real.log (((l.map Nat.factorial).prod : ℕ) : ℝ) =
      (l.map (fun a => Real.log ((a ! : ℕ) : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
    have h1 : ((a ! : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (((t.map Nat.factorial).prod : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (list_factorial_prod_ne_zero t)
    rw [Real.log_mul h1 h2, ih]

private lemma list_sum_log_le_mul_sum_val {t : List ℕ} {c : ℝ}
    (hc : ∀ a ∈ t, Real.log ((a ! : ℕ) : ℝ) ≤ c * (padicValNat 2 (a !) : ℝ)) :
    (t.map (fun a => Real.log ((a ! : ℕ) : ℝ))).sum ≤
      c * ((t.map (fun a => padicValNat 2 (a !))).sum : ℝ) := by
  induction t with
  | nil => simp
  | cons a t' ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have ha := hc a List.mem_cons_self
    have ht' := ih (fun b hb => hc b (List.mem_cons_of_mem a hb))
    linarith

private lemma nat_log_two_le_div_log_two {n : ℕ} (hn : n ≠ 0) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

private lemma nat_ge_of_log_ge {n : ℕ} (hlog : 4800 ≤ Real.log (n : ℝ)) : 4801 ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp at hlog
    linarith
  · have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
    have hreal : (4801 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

private lemma pass1_bound {n m : ℕ}
    (hlogn : 4800 ≤ Real.log (n : ℝ))
    (hm2 : 2 ≤ m)
    (hm_ub : (m : ℝ) ≤ (n : ℝ) / 2 + ((Nat.log 2 n + 1 : ℕ) : ℝ)) :
    Real.log ((m ! : ℕ) : ℝ) ≤
      (Real.log ((n : ℝ) / 2) - 1 / 2) * (padicValNat 2 (m !) : ℝ) := by
  set u : ℝ := Real.log (n : ℝ)
  set y : ℝ := Real.log ((n : ℝ) / 2)
  set L : ℕ := Nat.log 2 n + 1
  have hn_ge : 4801 ≤ n := nat_ge_of_log_ge hlogn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_le : Real.log 2 ≤ 1 := log_two_le_one
  have hy_eq : y = u - Real.log 2 := by
    simp only [y, u]
    exact Real.log_div hn_pos.ne' (by norm_num)
  have h3v : (m : ℝ) ≤ 3 * (padicValNat 2 (m !) : ℝ) := by
    exact_mod_cast le_three_mul_padicValNat_two_factorial hm2
  have hv_nonneg : (0 : ℝ) ≤ (padicValNat 2 (m !) : ℝ) := Nat.cast_nonneg _
  by_cases h4 : m ^ 4 ≤ n
  · -- Case 1a: m^4 ≤ n
    have hlogm4 : 4 * Real.log (m : ℝ) ≤ u := by
      have hle : (m : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast h4
      have h := Real.log_le_log (by positivity) hle
      simpa [Real.log_pow, u] using h
    have hfac : Real.log ((m ! : ℕ) : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) :=
      log_factorial_le_mul_log m
    have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have h1 : (m : ℝ) * Real.log (m : ℝ) ≤ (3 * (padicValNat 2 (m !) : ℝ)) * (u / 4) := by
      have hlm : Real.log (m : ℝ) ≤ u / 4 := by linarith
      calc
        (m : ℝ) * Real.log (m : ℝ) ≤ (3 * (padicValNat 2 (m !) : ℝ)) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right h3v hlogm_nonneg
        _ ≤ (3 * (padicValNat 2 (m !) : ℝ)) * (u / 4) :=
          mul_le_mul_of_nonneg_left hlm (by linarith)
    have hcoeff : 3 / 4 * u ≤ y - 1 / 2 := by linarith
    have h2 : (3 * (padicValNat 2 (m !) : ℝ)) * (u / 4) ≤ (y - 1 / 2) * (padicValNat 2 (m !) : ℝ) := by
      have : (3 * (padicValNat 2 (m !) : ℝ)) * (u / 4) = (3 / 4 * u) * (padicValNat 2 (m !) : ℝ) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hcoeff hv_nonneg
    linarith
  · -- Case 1b: n < m^4
    push Not at h4
    set t : ℝ := Real.log (m : ℝ)
    have hu_lt : u < 4 * t := by
      have hlt : (n : ℝ) < (m : ℝ) ^ 4 := by exact_mod_cast h4
      have h := Real.log_lt_log hn_pos hlt
      simpa [Real.log_pow, u, t] using h
    have ht_ge : 1200 ≤ t := by linarith
    have hL_ub : (L : ℝ) ≤ 2 * u + 1 := by
      have hnl : (Nat.log 2 n : ℝ) ≤ u / Real.log 2 :=
        nat_log_two_le_div_log_two (by omega)
      have hdiv : u / Real.log 2 ≤ 2 * u := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      simp only [L]
      push_cast
      linarith
    have hu2_le_n : u ^ 2 / 2 ≤ (n : ℝ) := by
      have h := Real.pow_div_factorial_le_exp u (by linarith) 2
      have hexp : Real.exp u = (n : ℝ) := Real.exp_log hn_pos
      have hfac2 : ((2 ! : ℕ) : ℝ) = 2 := by norm_num
      rw [hexp, hfac2] at h
      exact h
    have h2L_le_n : 2 * ((L : ℝ) + 1) ≤ (n : ℝ) := by nlinarith
    have hm_le_n_real : (m : ℝ) ≤ (n : ℝ) := by linarith
    have hm_le_n : m ≤ n := by exact_mod_cast hm_le_n_real
    have hmvL : (m : ℝ) ≤ (padicValNat 2 (m !) : ℝ) + (L : ℝ) := by
      exact_mod_cast le_padicValNat_two_factorial_add_log hm_le_n
    set ε : ℝ := 2 * ((L : ℝ) + 1) / (n : ℝ)
    have hε_pos : 0 < ε := by positivity
    have hε_le_one : ε ≤ 1 := by
      rw [div_le_one hn_pos]
      exact h2L_le_n
    have hm1_ub : (m : ℝ) + 1 ≤ ((n : ℝ) / 2) * (1 + ε) := by
      have hcalc : ((n : ℝ) / 2) * (1 + ε) = (n : ℝ) / 2 + (L : ℝ) + 1 := by
        simp only [ε]
        field_simp
        ring
      linarith
    have hlog_m1 : Real.log ((m : ℝ) + 1) ≤ y + ε := by
      have h1 : Real.log ((m : ℝ) + 1) ≤ Real.log (((n : ℝ) / 2) * (1 + ε)) :=
        Real.log_le_log (by positivity) hm1_ub
      rw [Real.log_mul (by positivity) (by linarith)] at h1
      have h2 : Real.log (1 + ε) ≤ ε := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε by linarith)
        linarith
      linarith
    have hstirling : Real.log ((m ! : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * (y + ε) - (m : ℝ) := by
      have h1 := log_factorial_le_stirling m
      have h2 : ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) * (y + ε) :=
        mul_le_mul_of_nonneg_left hlog_m1 (by positivity)
      linarith
    have hm_eps : (m : ℝ) * ε ≤ 2 * ((L : ℝ) + 1) := by
      calc
        (m : ℝ) * ε ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hm_le_n_real hε_pos.le
        _ = 2 * ((L : ℝ) + 1) := by
          simp only [ε]
          field_simp
    have ht3_le_m : t ^ 3 / 6 ≤ (m : ℝ) := by
      have h := Real.pow_div_factorial_le_exp t (by linarith) 3
      have hexp : Real.exp t = (m : ℝ) := Real.exp_log hm_pos
      have hfac3 : ((3 ! : ℕ) : ℝ) = 6 := by norm_num
      rw [hexp, hfac3] at h
      exact h
    have hy_ge1 : 1 ≤ y := by linarith
    have hy_ub : y ≤ 4 * t := by linarith
    have hL_ub_t : (L : ℝ) ≤ 8 * t + 1 := by linarith
    have hdiff :
        (y - 1 / 2) * (padicValNat 2 (m !) : ℝ) - (((m : ℝ) + 1) * (y + ε) - (m : ℝ)) =
          (1 / 2) * (padicValNat 2 (m !) : ℝ) +
            ((m : ℝ) - (padicValNat 2 (m !) : ℝ)) * (1 - y) -
            (m : ℝ) * ε - y - ε := by
      ring
    have hterm_mv : -((L : ℝ) * y) ≤ ((m : ℝ) - (padicValNat 2 (m !) : ℝ)) * (1 - y) := by
      have h1 : (L : ℝ) * (1 - y) ≤ ((m : ℝ) - (padicValNat 2 (m !) : ℝ)) * (1 - y) :=
        mul_le_mul_of_nonpos_right (by linarith) (by linarith)
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
      linarith
    have hLy : (L : ℝ) * y ≤ (8 * t + 1) * (4 * t) := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
      have hy_nn : 0 ≤ y := by linarith
      exact mul_le_mul hL_ub_t hy_ub hy_nn (by linarith)
    have hpoly : (L : ℝ) * y + 2 * ((L : ℝ) + 1) + y + ε ≤ (m : ℝ) / 6 := by
      nlinarith
    linarith

private lemma pass2_bound {n m : ℕ}
    (hlogn : 4800 ≤ Real.log (n : ℝ))
    (hm2 : 2 ≤ m)
    (hm_ub : (m : ℝ) ≤ 7 * (Real.log (n : ℝ)) ^ 2) :
    Real.log ((m ! : ℕ) : ℝ) ≤
      (1 / 4) * Real.log ((n : ℝ) / 2) * (padicValNat 2 (m !) : ℝ) := by
  set u : ℝ := Real.log (n : ℝ)
  set y : ℝ := Real.log ((n : ℝ) / 2)
  have hn_ge : 4801 ≤ n := nat_ge_of_log_ge hlogn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hu_pos : 0 < u := by linarith
  have hlog2_le : Real.log 2 ≤ 1 := log_two_le_one
  have hy_eq : y = u - Real.log 2 := by
    simp only [y, u]
    exact Real.log_div hn_pos.ne' (by norm_num)
  have hlogu_sq : (Real.log u) ^ 2 / 2 ≤ u := by
    have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    have h := Real.pow_div_factorial_le_exp (Real.log u) hlogu_nn 2
    have hexp : Real.exp (Real.log u) = u := Real.exp_log hu_pos
    have hfac2 : ((2 ! : ℕ) : ℝ) = 2 := by norm_num
    rw [hexp, hfac2] at h
    exact h
  have h24_logu : 24 * Real.log u ≤ u / 2 := by
    by_contra hlt
    push Not at hlt
    nlinarith
  have hlog7 : Real.log 7 ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    linarith
  have hlogm : Real.log (m : ℝ) ≤ Real.log 7 + 2 * Real.log u := by
    have h1 : Real.log (m : ℝ) ≤ Real.log (7 * u ^ 2) :=
      Real.log_le_log hm_pos hm_ub
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    simpa using h1
  have h3logm : 3 * Real.log (m : ℝ) ≤ (1 / 4) * y := by linarith
  have h3v : (m : ℝ) ≤ 3 * (padicValNat 2 (m !) : ℝ) := by
    exact_mod_cast le_three_mul_padicValNat_two_factorial hm2
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hv_nn : (0 : ℝ) ≤ (padicValNat 2 (m !) : ℝ) := Nat.cast_nonneg _
  calc
    Real.log ((m ! : ℕ) : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := log_factorial_le_mul_log m
    _ ≤ (3 * (padicValNat 2 (m !) : ℝ)) * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_right h3v hlogm_nn
    _ = (3 * Real.log (m : ℝ)) * (padicValNat 2 (m !) : ℝ) := by ring
    _ ≤ ((1 / 4) * y) * (padicValNat 2 (m !) : ℝ) :=
      mul_le_mul_of_nonneg_right h3logm hv_nn
    _ = (1 / 4) * y * (padicValNat 2 (m !) : ℝ) := by ring

private lemma no_large_solution {n : ℕ} {l : List ℕ}
    (hS : (n, l) ∈ S)
    (hlogn : 4800 ≤ Real.log (n : ℝ))
    (hH : 4 * Real.log (n : ℝ) < ((n * (n - 1 : ℕ)).maxPrimeFac : ℝ)) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hS with ⟨heq, hpair, hhead, hgt1⟩
  have hn_ge : 4801 ≤ n := nat_ge_of_log_ge hlogn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- l cannot be empty since n! ≥ 2
  cases l with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at heq
    have h2 : 2 ≤ n ! := by
      calc
        2 = 2 ! := by norm_num
        _ ≤ n ! := Nat.factorial_le (by omega)
    omega
  | cons a₁ t =>
    simp only [List.headI_cons] at hhead
    rcases List.pairwise_cons.mp hpair with ⟨ha₁_ge_t, ht_pair⟩
    have ha₁_gt1 : 1 < a₁ := hgt1 a₁ List.mem_cons_self
    have ht_gt1 : ∀ a ∈ t, 1 < a := fun a ha => hgt1 a (List.mem_cons_of_mem a₁ ha)
    have heq' : n ! = a₁ ! * (t.map Nat.factorial).prod := by
      simpa [List.map_cons, List.prod_cons] using heq
    -- Step 1 (Bertrand): n < 2 * a₁
    have hn_lt_2a₁ : n < 2 * a₁ := by
      by_contra hle
      push Not at hle
      obtain ⟨q, hq_prime, ha₁_lt_q, hq_le_2a₁⟩ :=
        Nat.exists_prime_lt_and_le_two_mul a₁ (by omega)
      have hq_dvd_nfac : q ∣ n ! := (Nat.Prime.dvd_factorial hq_prime).mpr (hq_le_2a₁.trans hle)
      rw [heq] at hq_dvd_nfac
      obtain ⟨a, ha_mem, hq_dvd_afac⟩ := prime_dvd_list_factorial_prod hq_prime hq_dvd_nfac
      have hq_le_a : q ≤ a := (Nat.Prime.dvd_factorial hq_prime).mp hq_dvd_afac
      have ha_le_a₁ : a ≤ a₁ := by
        rcases List.mem_cons.mp ha_mem with rfl | hat
        · exact le_rfl
        · exact ha₁_ge_t a hat
      omega
    -- Step 2: p = maxPrimeFac(n(n-1)) divides ∏_{a ∈ t} a!, so t = a₂ :: t' with p ≤ a₂
    set p : ℕ := (n * (n - 1 : ℕ)).maxPrimeFac
    have hnn1_gt1 : 1 < n * (n - 1 : ℕ) := by nlinarith
    have hp_prime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hnn1_gt1
    have hp_dvd_nn1 : p ∣ n * (n - 1 : ℕ) := Nat.maxPrimeFac_dvd
    have hnn1_dvd_tprod : n * (n - 1 : ℕ) ∣ (t.map Nat.factorial).prod := by
      have ha₁_le : a₁ ≤ n - 2 := by omega
      obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial ha₁_le
      have hnfac_eq : n ! = n * (n - 1) * (n - 2) ! := by
        have h1 : n = (n - 2) + 1 + 1 := by omega
        have h2 : n - 1 = (n - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
        rw [← h1, ← h2]
        ring
      have hmul : a₁ ! * (t.map Nat.factorial).prod = a₁ ! * (n * (n - 1) * c) := by
        rw [← heq', hnfac_eq, hc]
        ring
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a₁) hmul
      exact ⟨c, hcancel⟩
    have hp_dvd_tprod : p ∣ (t.map Nat.factorial).prod := hp_dvd_nn1.trans hnn1_dvd_tprod
    obtain ⟨a_wit, ha_wit_mem, hp_dvd_wit⟩ := prime_dvd_list_factorial_prod hp_prime hp_dvd_tprod
    have hp_le_wit : p ≤ a_wit := (Nat.Prime.dvd_factorial hp_prime).mp hp_dvd_wit
    cases t with
    | nil => cases ha_wit_mem
    | cons a₂ t' =>
      rcases List.pairwise_cons.mp ht_pair with ⟨ha₂_ge_t', _⟩
      have ha₂_ge_all : ∀ a ∈ a₂ :: t', a ≤ a₂ := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact le_rfl
        · exact ha₂_ge_t' a ha'
      have hp_le_a₂ : p ≤ a₂ := hp_le_wit.trans (ha₂_ge_all a_wit ha_wit_mem)
      have ha₂_le_a₁ : a₂ ≤ a₁ := ha₁_ge_t a₂ List.mem_cons_self
      -- Step 3: 2-adic valuation accounting
      set D : ℕ := n - a₁
      set L : ℕ := Nat.log 2 n + 1
      set V : ℕ := ((a₂ :: t').map (fun a => padicValNat 2 (a !))).sum
      have hD_add : a₁ + D = n := by omega
      have hvn_eq : padicValNat 2 (n !) = padicValNat 2 (a₁ !) + V := by
        rw [heq', padicValNat.mul (Nat.factorial_ne_zero a₁) (list_factorial_prod_ne_zero _),
          padicValNat_two_factorial_list_prod]
      have hvn_le : padicValNat 2 (n !) ≤ n := padicValNat_factorial_le 2 n
      have ha₁_val : a₁ ≤ padicValNat 2 (a₁ !) + L :=
        le_padicValNat_two_factorial_add_log (by omega)
      have ha₂_val : a₂ ≤ padicValNat 2 (a₂ !) + L :=
        le_padicValNat_two_factorial_add_log (by omega)
      have hva₂_le_V : padicValNat 2 (a₂ !) ≤ V := by
        simp only [V, List.map_cons, List.sum_cons]
        exact Nat.le_add_right _ _
      have hV_le : V ≤ D + L := by omega
      have ha₂_le_D2L : a₂ ≤ D + 2 * L := by omega
      have h2a₂_le : 2 * a₂ ≤ n + 2 * L := by omega
      -- Lower bound on log(∏_{a ∈ t} a!) ≥ D * log(n / 2)
      set u : ℝ := Real.log (n : ℝ)
      set y : ℝ := Real.log ((n : ℝ) / 2)
      have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlog2_le : Real.log 2 ≤ 1 := log_two_le_one
      have hy_eq : y = u - Real.log 2 := by
        simp only [y, u]
        exact Real.log_div hn_pos.ne' (by norm_num)
      have hy_pos : 0 < y := by linarith
      have hDy_le_sum :
          (D : ℝ) * y ≤ ((a₂ :: t').map (fun a => Real.log ((a ! : ℕ) : ℝ))).sum := by
        have hpow_le : (a₁ + 1) ^ D ≤ ((a₂ :: t').map Nat.factorial).prod := by
          have h1 := factorial_mul_pow_le_factorial_add a₁ D
          rw [hD_add, heq'] at h1
          exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos a₁)
        have hpow_real : ((n : ℝ) / 2) ^ D ≤ (((a₂ :: t').map Nat.factorial).prod : ℝ) := by
          have hbase : (n : ℝ) / 2 ≤ ((a₁ + 1 : ℕ) : ℝ) := by
            have : (n : ℝ) < 2 * (a₁ : ℝ) := by exact_mod_cast hn_lt_2a₁
            push_cast
            linarith
          have h1 : ((n : ℝ) / 2) ^ D ≤ (((a₁ + 1 : ℕ) : ℝ)) ^ D :=
            pow_le_pow_left₀ (by positivity) hbase D
          have h2 : (((a₁ + 1 : ℕ) : ℝ)) ^ D ≤ (((a₂ :: t').map Nat.factorial).prod : ℝ) := by
            exact_mod_cast hpow_le
          exact h1.trans h2
        have hlog_ineq : Real.log (((n : ℝ) / 2) ^ D) ≤
            Real.log ((((a₂ :: t').map Nat.factorial).prod : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) hpow_real
        rw [Real.log_pow, log_list_factorial_prod] at hlog_ineq
        exact hlog_ineq
      -- Step 4a (Pass 1): D ≤ 6 u^2 and a₂ ≤ 7 u^2
      have hpass1_sum :
          ((a₂ :: t').map (fun a => Real.log ((a ! : ℕ) : ℝ))).sum ≤ (y - 1 / 2) * (V : ℝ) := by
        refine list_sum_log_le_mul_sum_val fun a ha => ?_
        have ha2 : 2 ≤ a := by
          have := ht_gt1 a ha
          omega
        have ha_le_a₂ : a ≤ a₂ := ha₂_ge_all a ha
        have ha_ub : (a : ℝ) ≤ (n : ℝ) / 2 + (L : ℝ) := by
          have : (2 * a : ℝ) ≤ (n : ℝ) + 2 * (L : ℝ) := by
            exact_mod_cast (show 2 * a ≤ n + 2 * L by omega)
          linarith
        exact pass1_bound hlogn ha2 ha_ub
      have hL_ub : (L : ℝ) ≤ 2 * u + 1 := by
        have hnl : (Nat.log 2 n : ℝ) ≤ u / Real.log 2 :=
          nat_log_two_le_div_log_two (by omega)
        have hdiv : u / Real.log 2 ≤ 2 * u := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        simp only [L]
        push_cast
        linarith
      have hV_real : (V : ℝ) ≤ (D : ℝ) + (L : ℝ) := by exact_mod_cast hV_le
      have hD_pass1 : (D : ℝ) ≤ 6 * u ^ 2 := by
        have h1 : (D : ℝ) * y ≤ (y - 1 / 2) * ((D : ℝ) + (L : ℝ)) := by
          have h2 : (y - 1 / 2) * (V : ℝ) ≤ (y - 1 / 2) * ((D : ℝ) + (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hV_real (by linarith)
          linarith
        have h3 : (1 / 2) * (D : ℝ) ≤ (y - 1 / 2) * (L : ℝ) := by nlinarith
        nlinarith
      have ha₂_pass1 : (a₂ : ℝ) ≤ 7 * u ^ 2 := by
        have h1 : (a₂ : ℝ) ≤ (D : ℝ) + 2 * (L : ℝ) := by exact_mod_cast ha₂_le_D2L
        nlinarith
      -- Step 4b (Pass 2): D ≤ (1 / 3) * L
      have hpass2_sum :
          ((a₂ :: t').map (fun a => Real.log ((a ! : ℕ) : ℝ))).sum ≤ (1 / 4) * y * (V : ℝ) := by
        refine list_sum_log_le_mul_sum_val fun a ha => ?_
        have ha2 : 2 ≤ a := by
          have := ht_gt1 a ha
          omega
        have ha_ub : (a : ℝ) ≤ 7 * u ^ 2 := by
          have h1 : (a : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha₂_ge_all a ha
          exact h1.trans ha₂_pass1
        exact pass2_bound hlogn ha2 ha_ub
      have hD_le_V4 : (D : ℝ) ≤ (1 / 4) * (V : ℝ) := by
        have h1 : (D : ℝ) * y ≤ ((1 / 4) * (V : ℝ)) * y := by linarith
        exact le_of_mul_le_mul_right h1 hy_pos
      have hD_pass2 : (D : ℝ) ≤ (1 / 3) * (L : ℝ) := by linarith
      -- Step 5: Final contradiction with 4 * log n < p ≤ a₂ ≤ D + 2L ≤ (7/3) L
      have h4u_lt_a₂ : 4 * u < (a₂ : ℝ) := by
        have hp_real : (p : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast hp_le_a₂
        exact lt_of_lt_of_le hH hp_real
      have ha₂_ub_L : (a₂ : ℝ) ≤ (7 / 3) * (L : ℝ) := by
        have h1 : (a₂ : ℝ) ≤ (D : ℝ) + 2 * (L : ℝ) := by exact_mod_cast ha₂_le_D2L
        linarith
      have hL_sharp : (L : ℝ) ≤ u / Real.log 2 + 1 := by
        have hnl : (Nat.log 2 n : ℝ) ≤ u / Real.log 2 :=
          nat_log_two_le_div_log_two (by omega)
        simp only [L]
        push_cast
        linarith
      have hu_div : u / Real.log 2 < (100 / 69 : ℝ) * u := by
        have h1 : u / Real.log 2 < u / (69 / 100 : ℝ) :=
          div_lt_div_of_pos_left (by linarith) (by norm_num) (by linarith)
        have h2 : u / (69 / 100 : ℝ) = (100 / 69 : ℝ) * u := by ring
        linarith
      linarith

private lemma S_finite_of_bdd (N : ℕ) (hN : ∀ p ∈ S, p.1 ≤ N) : S.Finite := by
  let F : ℕ → Set (List ℕ) :=
    fun k => Set.range (fun f : Fin k → Fin (N + 1) => List.ofFn (fun i => (f i).val))
  have hF_fin : ∀ k, (F k).Finite := fun k => Set.finite_range _
  have hU_fin : (⋃ k ∈ Set.Iic (N !), F k).Finite :=
    (Set.finite_Iic (N !)).biUnion fun k _ => hF_fin k
  refine ((Set.finite_Iic N).prod hU_fin).subset ?_
  rintro ⟨n, l⟩ hS
  have hn_le : n ≤ N := hN (n, l) hS
  rcases hS with ⟨heq, hpair, hhead, hgt1⟩
  refine ⟨hn_le, ?_⟩
  have hlen : l.length ≤ N ! := by
    have hpow : ∀ ls : List ℕ, (∀ a ∈ ls, 1 < a) → 2 ^ ls.length ≤ (ls.map Nat.factorial).prod := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons a ts ih =>
        intro h
        simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
        have ha : 2 ≤ a ! := by
          have ha1 : 2 ≤ a := by
            have := h a List.mem_cons_self
            omega
          calc
            2 = 2 ! := by norm_num
            _ ≤ a ! := Nat.factorial_le ha1
        exact Nat.mul_le_mul ha (ih fun b hb => h b (List.mem_cons_of_mem a hb))
    have h1 : l.length ≤ 2 ^ l.length := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ l.length ≤ n ! := heq ▸ hpow l hgt1
    exact h1.trans (h2.trans (Nat.factorial_le hn_le))
  have hall_le : ∀ a ∈ l, a ≤ N := by
    cases l with
    | nil => intro a ha; cases ha
    | cons x xs =>
      simp only [List.headI_cons] at hhead
      rcases List.pairwise_cons.mp hpair with ⟨hx_ge, _⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hxs
      · omega
      · have := hx_ge a hxs
        omega
  refine Set.mem_biUnion hlen ?_
  refine ⟨fun i => ⟨l[i.val], Nat.lt_succ_of_le (hall_le _ (List.getElem_mem _))⟩, ?_⟩
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp

/--
Show that if `P(n(n−1)) > 4 log n` for large enough `n`, where `P(m)` denotes the
largest prime factor of `m`, then the equation `n!=a_1!a_2!···a_k!`, with
`n−1 > a_1 ≥ a_2 ≥ ··· ≥ a_k`, has only finitely many solutions.
-/
theorem erdos_373.variants.of_lower_bound
    (H : ∀ᶠ (n : ℕ) in Filter.atTop, 4*(n : ℝ).log < (n*(n-1 : ℕ)).maxPrimeFac) :
    S.Finite := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp H
  have hlog_tendsto : Filter.atTop.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlog_tendsto.eventually_ge_atTop 4800)
  refine S_finite_of_bdd (max N₁ N₂) fun ⟨n, l⟩ hS => ?_
  by_contra hgt
  push Not at hgt
  exact no_large_solution hS (hN₂ n (le_trans (le_max_right _ _) hgt.le))
    (hN₁ n (le_trans (le_max_left _ _) hgt.le))

/--
Show that if `P(n(n+1)) / log n → ∞` where `P(m)` denotes the largest prime factor of `m`, then
the equation `n!=a_1!a_2!···a_k!`, with `n−1 > a_1 ≥ a_2 ≥ ··· ≥ a_k`, has only
finitely many solutions.
-/
theorem erdos_373.variants.of_limit
    (H : Filter.atTop.Tendsto (fun (n : ℕ) => (n*(n+1)).maxPrimeFac / (n : ℝ).log) Filter.atTop) :
    S.Finite := by
  apply erdos_373.variants.of_lower_bound
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (H.eventually_ge_atTop 8)
  refine Filter.eventually_atTop.mpr ⟨max N₁ 4 + 1, fun n hn => ?_⟩
  set m : ℕ := n - 1
  have hm_ge1 : N₁ ≤ m := by omega
  have hm_ge4 : 4 ≤ m := by omega
  have hmul_eq : m * (m + 1) = n * (n - 1 : ℕ) := by
    have : m + 1 = n := by omega
    rw [this, mul_comm]
  have h8 : (8 : ℝ) ≤ ((n * (n - 1 : ℕ)).maxPrimeFac : ℝ) / Real.log (m : ℝ) := by
    simpa [hmul_eq] using hN₁ m hm_ge1
  have hlogm_pos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have h8log : 8 * Real.log (m : ℝ) ≤ ((n * (n - 1 : ℕ)).maxPrimeFac : ℝ) :=
    (le_div_iff₀ hlogm_pos).mp h8
  have hn_lt_m2 : (n : ℝ) < (m : ℝ) ^ 2 := by
    exact_mod_cast (show n < m ^ 2 by nlinarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_lt : Real.log (n : ℝ) < 2 * Real.log (m : ℝ) := by
    have h := Real.log_lt_log hn_pos hn_lt_m2
    simpa [Real.log_pow] using h
  linarith

end Erdos373
