module

public import Mathlib

/-!
# Erdős Problem 295: the Erdős–Straus estimate for `k(N)`

*Reference:* [erdosproblems.com/295](https://www.erdosproblems.com/295)

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/295.lean`, theorem `erdos_295.variants.erdos_straus` (and the helper
lemma `exists_k`). The definition `k` and both signatures are copied verbatim (the
`@[category]`/`@[AMS]`/`formal_proof` attributes are omitted, and the open question `erdos_295` is not
stated).

## Proof

*Lower bound.* If `N ≤ n₀ < ⋯ < n_{k-1}` and `∑ 1/nᵢ = 1`, then `nᵢ ≥ N + i`, so
`1 ≤ ∑_{i<k} 1/(N+i) ≤ log ((N-1+k)/(N-1))`, i.e. `k ≥ (e-1)(N-1) > (e-1)N - 2`.

*Upper bound* (our own route). Let `I = [N, m)` be the longest initial interval with
`∑_{n∈I} 1/n < 1`. Then `log (m/N) < 1`, so `|I| = m - N < (e-1)N`, and the remainder
`r = 1 - ∑_{n∈I} 1/n` satisfies `0 ≤ r ≤ 1/m`. With `b = lcm(1..m)` we have `r = a/b` with `a ∈ ℕ`,
and `log b = ψ(m) ≤ 6m ≤ 18N` (Chebyshev). Pick `L` with `b ≤ L!` and put `P = L!`. Write
`aP = qb + s` with `s < b`, so `r = q/P + s/(bP)`. In the factorial number system every `q < L!` is
a sum of at most `L` distinct divisors of `L!` (`exists_divisors_sum`). Hence `q/P` is a sum of at
most `L` distinct unit fractions `1/(P/d)` with `P/d ≥ m`, and `s/(bP)` is a sum of at most `L`
distinct unit fractions `1/(b·(P/e))` with denominators `> P`. Altogether `k(N) ≤ (e-1)N + 2L`, and
by Stirling `L = ⌈36 N / log N⌉` suffices, giving `k(N) - (e-1)N < 74 N / log N`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Real Nat
open Finset

namespace Erdos295

/--
Let $k(N)$ denote the smallest $k$ such that there exists
$N ≤ n_1 < ⋯ < n_k$ with $\frac 1 {n_1} + ... + \frac 1 {n_k} = 1$.

Such a $k$ exists by `exists_k`.
-/
noncomputable abbrev k (N : ℕ) : ℕ :=
  sInf {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1}

/-! ### Factorial number system -/

/-- Every `q < L!` is a sum of at most `L` distinct positive divisors of `L!`. -/
theorem exists_divisors_sum (L : ℕ) :
    ∀ q < L !, ∃ T : Finset ℕ, T.card ≤ L ∧ (∀ d ∈ T, 0 < d ∧ d ∣ L !) ∧ ∑ d ∈ T, d = q := by
  induction L with
  | zero =>
    intro q hq
    refine ⟨∅, by simp, by simp, ?_⟩
    simp only [Nat.factorial_zero, Nat.lt_one_iff] at hq
    simp [hq]
  | succ L ih =>
    intro q hq
    have hL : 0 < L + 1 := Nat.succ_pos L
    have h1 : q / (L + 1) < L ! := by
      rw [Nat.div_lt_iff_lt_mul hL]
      rw [Nat.factorial_succ] at hq
      linarith [mul_comm (L + 1) (L !)]
    obtain ⟨T, hTc, hTd, hTs⟩ := ih _ h1
    set c := q % (L + 1) with hc
    have hcL : c < L + 1 := Nat.mod_lt _ hL
    let f : ℕ ↪ ℕ := ⟨fun d => d * (L + 1), mul_left_injective₀ (Nat.succ_ne_zero L)⟩
    set T' := T.map f with hT'
    have hT'mem : ∀ x ∈ T', L + 1 ≤ x ∧ 0 < x ∧ x ∣ (L + 1)! := by
      intro x hx
      simp only [hT', Finset.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      obtain ⟨hd0, hdd⟩ := hTd d hd
      refine ⟨?_, ?_, ?_⟩
      · show L + 1 ≤ d * (L + 1)
        nlinarith
      · show 0 < d * (L + 1)
        positivity
      · show d * (L + 1) ∣ (L + 1)!
        rw [Nat.factorial_succ, mul_comm (L + 1)]
        exact mul_dvd_mul_right hdd _
    have hT'sum : ∑ x ∈ T', x = (q / (L + 1)) * (L + 1) := by
      simp only [hT', Finset.sum_map]
      show ∑ d ∈ T, d * (L + 1) = _
      rw [← Finset.sum_mul, hTs]
    have hT'card : T'.card = T.card := Finset.card_map _
    have hq : q = (q / (L + 1)) * (L + 1) + c := by
      rw [hc, mul_comm]; exact (Nat.div_add_mod q (L + 1)).symm
    by_cases hc0 : c = 0
    · refine ⟨T', by omega, fun x hx => (hT'mem x hx).2, ?_⟩
      rw [hT'sum]; omega
    · have hcnot : c ∉ T' := fun h => by have := (hT'mem c h).1; omega
      refine ⟨insert c T', ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hcnot]; omega
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · refine ⟨Nat.pos_of_ne_zero hc0, ?_⟩
          exact (Nat.dvd_factorial (Nat.pos_of_ne_zero hc0) (by omega)).trans
            (Nat.factorial_dvd_factorial (Nat.le_succ L))
        · exact (hT'mem x hx).2
      · rw [Finset.sum_insert hcnot, hT'sum]; omega

/-! ### Small remainders as short Egyptian fractions -/

/-- If `a / b ≤ 1 / (M + 1)` and `b ≤ L!`, then `a / b` is a sum of at most `2L` distinct unit
fractions, all with denominators `> M`. -/
theorem exists_unit_fractions (a b M L : ℕ) (hb : 0 < b) (hM : 1 ≤ M) (hbL : b ≤ L !)
    (hML : M < L !) (hab : a * (M + 1) ≤ b) :
    ∃ A : Finset ℕ, A.card ≤ 2 * L ∧ (∀ x ∈ A, M < x) ∧ ∑ x ∈ A, (1 / x : ℝ) = a / b := by
  set P := L ! with hP
  have hP0 : 0 < P := Nat.factorial_pos L
  set q := a * P / b with hq
  set s := a * P % b with hs
  have hdiv : b * q + s = a * P := Nat.div_add_mod _ _
  have hsb : s < b := Nat.mod_lt _ hb
  -- `q (M + 1) ≤ P`
  have hqM : q * (M + 1) ≤ P := by
    have h1 : q * b ≤ a * P := by rw [mul_comm]; omega
    have h2 : q * (M + 1) * b ≤ P * b := by
      calc q * (M + 1) * b = q * b * (M + 1) := by ring
        _ ≤ a * P * (M + 1) := Nat.mul_le_mul_right _ h1
        _ = a * (M + 1) * P := by ring
        _ ≤ b * P := Nat.mul_le_mul_right _ hab
        _ = P * b := by ring
    exact Nat.le_of_mul_le_mul_right h2 hb
  have hqP : q < P := by
    by_contra h
    push Not at h
    have : P * 2 ≤ q * (M + 1) := Nat.mul_le_mul h (by omega)
    omega
  obtain ⟨T1, hT1c, hT1d, hT1s⟩ := exists_divisors_sum L q hqP
  obtain ⟨T2, hT2c, hT2d, hT2s⟩ := exists_divisors_sum L s (by omega)
  have hT1le : ∀ d ∈ T1, d ≤ q := fun d hd => by
    rw [← hT1s]; exact Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
  have hT2le : ∀ e ∈ T2, e ≤ s := fun e he => by
    rw [← hT2s]; exact Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) he
  set A1 := T1.image (fun d => P / d) with hA1
  set A2 := T2.image (fun e => b * (P / e)) with hA2
  have hA1le : ∀ x ∈ A1, M < x ∧ x ≤ P := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hd0, hdd⟩ := hT1d d hd
    refine ⟨?_, Nat.div_le_self _ _⟩
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hd0, mul_comm]
    calc d * (M + 1) ≤ q * (M + 1) := Nat.mul_le_mul_right _ (hT1le d hd)
      _ ≤ P := hqM
  have hA2gt : ∀ x ∈ A2, P < x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨he0, hed⟩ := hT2d e he
    have hPe : 0 < P / e := Nat.div_pos (Nat.le_of_dvd hP0 hed) he0
    have heb : e < b := lt_of_le_of_lt (hT2le e he) hsb
    calc P = e * (P / e) := (Nat.mul_div_cancel' hed).symm
      _ < b * (P / e) := Nat.mul_lt_mul_of_pos_right heb hPe
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := (hA1le x h1).2
    have := hA2gt x h2
    omega
  have hinj1 : Set.InjOn (fun d => P / d) T1 := by
    intro d1 h1 d2 h2 h
    simp only at h
    rw [← Nat.div_div_self (hT1d d1 h1).2 hP0.ne', h, Nat.div_div_self (hT1d d2 h2).2 hP0.ne']
  have hinj2 : Set.InjOn (fun e => b * (P / e)) T2 := by
    intro e1 h1 e2 h2 h
    simp only at h
    have h' : P / e1 = P / e2 := Nat.eq_of_mul_eq_mul_left hb h
    rw [← Nat.div_div_self (hT2d e1 h1).2 hP0.ne', h', Nat.div_div_self (hT2d e2 h2).2 hP0.ne']
  refine ⟨A1 ∪ A2, ?_, ?_, ?_⟩
  · calc (A1 ∪ A2).card ≤ A1.card + A2.card := Finset.card_union_le _ _
      _ ≤ T1.card + T2.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 * L := by omega
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (hA1le x h).1
    · exact lt_trans hML (hA2gt x h)
  · rw [Finset.sum_union hdisj, hA1, hA2, Finset.sum_image hinj1, Finset.sum_image hinj2]
    have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have e1 : ∑ d ∈ T1, (1 / ((P / d : ℕ) : ℝ)) = (q : ℝ) / P := by
      rw [← hT1s, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hd0, hdd⟩ := hT1d d hd
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      rw [Nat.cast_div (hP ▸ hdd) hdR]
      field_simp
    have e2 : ∑ e ∈ T2, (1 / ((b * (P / e) : ℕ) : ℝ)) = (s : ℝ) / (b * P) := by
      rw [← hT2s, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨he0, hed⟩ := hT2d e he
      have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
      rw [Nat.cast_mul, Nat.cast_div (hP ▸ hed) heR]
      field_simp
    rw [e1, e2]
    have hdivR : (b : ℝ) * q + s = a * P := by exact_mod_cast hdiv
    field_simp
    linear_combination hdivR

/-! ### Harmonic sums against logarithms -/

theorem log_le_harmonic (N : ℕ) (hN : 1 ≤ N) :
    ∀ m, N ≤ m → Real.log (m / N) ≤ ∑ n ∈ Ico N m, (1 / n : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [div_self (show (N : ℝ) ≠ 0 by exact_mod_cast (show N ≠ 0 by omega))]
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hsplit : Real.log ((m + 1 : ℕ) / N) = Real.log (m / N) + Real.log ((m + 1) / m) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    have hstep : Real.log ((m + 1) / m) ≤ 1 / m := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m + 1) / m by positivity)
      have e : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
      linarith
    rw [hsplit]
    linarith

theorem harmonic_le_log (a : ℝ) (ha : 0 < a) :
    ∀ k : ℕ, ∑ i ∈ range k, (1 / (a + 1 + i) : ℝ) ≤ Real.log ((a + k) / a) := by
  intro k
  induction k with
  | zero => simp [div_self ha.ne']
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsplit : Real.log ((a + (k + 1 : ℕ)) / a) =
        Real.log ((a + k) / a) + Real.log ((a + k + 1) / (a + k)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have hstep : 1 / (a + 1 + k) ≤ Real.log ((a + k + 1) / (a + k)) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a + k) / (a + k + 1) by positivity)
      have e1 : Real.log ((a + k) / (a + k + 1)) = - Real.log ((a + k + 1) / (a + k)) := by
        rw [← Real.log_inv, inv_div]
      have e2 : (a + k) / (a + k + 1) - 1 = - (1 / (a + 1 + k)) := by
        field_simp; ring
      linarith
    rw [hsplit]
    linarith

/-! ### Lower bound -/

theorem lower_bound (N : ℕ) (hN : 2 ≤ N) (k₀ : ℕ) (n : Fin k₀ → ℕ) (hn : ∀ i, N ≤ n i)
    (hmono : StrictMono n) (hsum : ∑ i, (1 / n i : ℝ) = 1) :
    (Real.exp 1 - 1) * N - (Real.exp 1 - 1) ≤ k₀ := by
  have hge : ∀ j (hj : j < k₀), N + j ≤ n ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro hj; simpa using hn ⟨0, hj⟩
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : n ⟨j, by omega⟩ < n ⟨j + 1, hj⟩ := hmono (by simp [Fin.lt_def])
      omega
  have ha : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hle : ∑ i, (1 / n i : ℝ) ≤ ∑ i ∈ range k₀, (1 / (((N : ℝ) - 1) + 1 + i) : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (1 / (((N : ℝ) - 1) + 1 + i) : ℝ))]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hge i.1 i.2
    have h' : ((N : ℝ) - 1) + 1 + (i : ℕ) ≤ n i := by
      have : ((N + i.1 : ℕ) : ℝ) ≤ n i := by exact_mod_cast h
      push_cast at this
      linarith
    exact one_div_le_one_div_of_le (by positivity) h'
  have h1 : 1 ≤ Real.log ((((N : ℝ) - 1) + k₀) / ((N : ℝ) - 1)) := by
    rw [hsum] at hle
    exact hle.trans (harmonic_le_log _ ha k₀)
  have h2 : Real.exp 1 ≤ (((N : ℝ) - 1) + k₀) / ((N : ℝ) - 1) := by
    have hpos : 0 < (((N : ℝ) - 1) + k₀) / ((N : ℝ) - 1) := by positivity
    calc Real.exp 1 ≤ Real.exp (Real.log ((((N : ℝ) - 1) + k₀) / ((N : ℝ) - 1))) :=
          Real.exp_le_exp.2 h1
      _ = _ := Real.exp_log hpos
  rw [le_div_iff₀ ha] at h2
  nlinarith

/-! ### The construction -/

/-- A finite set of denominators `≥ N` with reciprocal sum `1` gives a member of the set defining
`k N`, of size its cardinality. -/
theorem card_mem (N : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, N ≤ x)
    (hsum : ∑ x ∈ S, (1 / x : ℝ) = 1) :
    S.card ∈ {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1} := by
  refine ⟨fun i => S.orderEmbOfFin rfl i, fun i => hS _ (S.orderEmbOfFin_mem rfl i),
    (S.orderEmbOfFin rfl).strictMono, ?_⟩
  refine Eq.trans ?_ hsum
  refine Finset.sum_bij (fun i _ => S.orderEmbOfFin rfl i) (fun i _ => S.orderEmbOfFin_mem rfl i)
    (fun i _ j _ h => (S.orderEmbOfFin rfl).injective h) (fun x hx => ?_) (fun _ _ => rfl)
  have : x ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := this
  exact ⟨i, Finset.mem_univ _, hi⟩

/-- The greedy interval plus the factorial-base remainder. For `N ≥ 2` there is `m` with
`N < m ≤ 3N` and `m < eN` such that, for every `L` with `lcm(1..m) ≤ L!`, `1` is a sum of at most
`m - N + 2L` distinct unit fractions with denominators `≥ N`. -/
theorem construction (N : ℕ) (hN : 2 ≤ N) :
    ∃ m : ℕ, N < m ∧ m ≤ 3 * N ∧ (m : ℝ) < Real.exp 1 * N ∧
      ∀ L, Nat.lcmUpto m ≤ L ! →
        ∃ S : Finset ℕ, S.card ≤ m - N + 2 * L ∧ (∀ x ∈ S, N ≤ x) ∧
          ∑ x ∈ S, (1 / x : ℝ) = 1 := by
  set H : ℕ → ℝ := fun m => ∑ n ∈ Ico N m, (1 / n : ℝ) with hH
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hex : ∃ m, 1 ≤ H m := by
    refine ⟨3 * N, ?_⟩
    have h := log_le_harmonic N (by omega) (3 * N) (by omega)
    have e : ((3 * N : ℕ) : ℝ) / N = 3 := by push_cast; field_simp
    rw [e] at h
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact he3
    exact le_trans h3.le h
  classical
  set m₀ := Nat.find hex with hm₀
  have hm₀spec : 1 ≤ H m₀ := Nat.find_spec hex
  have hm₀le : m₀ ≤ 3 * N := Nat.find_min' hex (by
    have h := log_le_harmonic N (by omega) (3 * N) (by omega)
    have e : ((3 * N : ℕ) : ℝ) / N = 3 := by push_cast; field_simp
    rw [e] at h
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact he3
    exact le_trans h3.le h)
  have hHsmall : ∀ m, m ≤ N + 1 → H m < 1 := by
    intro m hm
    have hsub : Ico N m ⊆ Ico N (N + 1) := Finset.Ico_subset_Ico_right hm
    have h1 : H m ≤ H (N + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : H (N + 1) = 1 / N := by simp [hH]
    have h3 : (1 : ℝ) / N < 1 := by
      rw [div_lt_one hN0]; exact_mod_cast (show 1 < N by omega)
    linarith
  have hm₀gt : N + 1 < m₀ := by
    by_contra h
    push Not at h
    have := hHsmall m₀ h
    linarith
  set m := m₀ - 1 with hm
  have hmm₀ : m₀ = m + 1 := by omega
  have hHm : H m < 1 := by
    have := Nat.find_min hex (show m < m₀ by omega)
    push Not at this
    exact this
  have hNm : N < m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hrem : 1 - H m ≤ 1 / m := by
    have h : H m₀ = H m + 1 / m := by
      rw [hmm₀]; simp only [hH]; rw [Finset.sum_Ico_succ_top (by omega)]
    linarith
  refine ⟨m, hNm, by omega, ?_, ?_⟩
  · -- `m < e N`
    have h := log_le_harmonic N (by omega) m hNm.le
    have h1 : Real.log (m / N) < 1 := lt_of_le_of_lt h hHm
    rw [Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hN0] at h1
    exact h1
  · intro L hbL
    set b := Nat.lcmUpto m with hb
    have hb0 : 0 < b := Nat.lcmUpto_pos m
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
    have hdvd : ∀ n, 1 ≤ n → n ≤ m → n ∣ b := by
      intro n h1 h2
      have : id n ∣ (Icc 1 m).lcm id := Finset.dvd_lcm (Finset.mem_Icc.2 ⟨h1, h2⟩)
      simpa [hb, Nat.lcmUpto] using this
    set c := ∑ n ∈ Ico N m, b / n with hc
    have hcR : (c : ℝ) = b * H m := by
      rw [hc, Nat.cast_sum, hH, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_Ico.1 hn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [Nat.cast_div (hdvd n (by omega) (by omega)) hnR]
      field_simp
    have hcb : c ≤ b := by
      have : (c : ℝ) ≤ b := by rw [hcR]; nlinarith
      exact_mod_cast this
    set a := b - c with ha
    have haR : (a : ℝ) = b * (1 - H m) := by
      rw [ha, Nat.cast_sub hcb, hcR]; ring
    have hM : 1 ≤ m - 1 := by omega
    have hMm : m - 1 + 1 = m := by omega
    have hab : a * (m - 1 + 1) ≤ b := by
      rw [hMm]
      have : (a : ℝ) * m ≤ b := by
        rw [haR]
        have := mul_le_mul_of_nonneg_left hrem hbR.le
        calc (b : ℝ) * (1 - H m) * m ≤ b * (1 / m) * m :=
              mul_le_mul_of_nonneg_right this hm0.le
          _ = b := by field_simp
      exact_mod_cast this
    have hmb : m ≤ b := Nat.le_of_dvd hb0 (hdvd m (by omega) le_rfl)
    obtain ⟨A, hAc, hAM, hAs⟩ :=
      exists_unit_fractions a b (m - 1) L hb0 hM hbL (by omega) hab
    have hdisj : Disjoint (Ico N m) A := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have := Finset.mem_Ico.1 h1
      have := hAM x h2
      omega
    refine ⟨Ico N m ∪ A, ?_, ?_, ?_⟩
    · calc (Ico N m ∪ A).card ≤ (Ico N m).card + A.card := Finset.card_union_le _ _
        _ ≤ m - N + 2 * L := by rw [Nat.card_Ico]; omega
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_Ico.1 h).1
      · have := hAM x h; omega
    · rw [Finset.sum_union hdisj, hAs, haR]
      show H m + _ = 1
      field_simp
      ring

/-! ### Size of the factorial -/

theorem log_le_half (y : ℝ) (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have h1 : y ≤ Real.exp (y / 2) := by
    have h := Real.add_one_le_exp (y / 4)
    have e : Real.exp (y / 2) = Real.exp (y / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e]
    nlinarith [sq_nonneg (1 - y / 4)]
  calc Real.log y ≤ Real.log (Real.exp (y / 2)) := Real.log_le_log hy h1
    _ = y / 2 := Real.log_exp _

theorem log_factorial_ge (L : ℕ) (hL : 1 ≤ L) :
    (L : ℝ) * Real.log (L / Real.exp 1) ≤ Real.log (L ! : ℝ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hs := Stirling.le_factorial_stirling L
  have h1 : (1 : ℝ) ≤ √(2 * π * L) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) < (L / Real.exp 1) ^ L := by positivity
  have h2 : ((L : ℝ) / Real.exp 1) ^ L ≤ (L ! : ℝ) := by
    calc ((L : ℝ) / Real.exp 1) ^ L ≤ √(2 * π * L) * (L / Real.exp 1) ^ L :=
          le_mul_of_one_le_left hpos.le h1
      _ ≤ _ := hs
  calc (L : ℝ) * Real.log (L / Real.exp 1) = Real.log ((L / Real.exp 1) ^ L) := by
        rw [Real.log_pow]
    _ ≤ Real.log (L ! : ℝ) := Real.log_le_log hpos h2

/-- `lcm(1..m) ≤ L!` for `m ≤ 3N` and `L = ⌈36 N / log N⌉`. -/
theorem lcmUpto_le_factorial (N m : ℕ) (hN : 2 ≤ N) (hm : m ≤ 3 * N) :
    Nat.lcmUpto m ≤ (⌈36 * N / Real.log N⌉₊)! := by
  set L := ⌈36 * N / Real.log N⌉₊ with hL
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set X := 36 * (N : ℝ) / Real.log N with hX
  have hX0 : 0 < X := by positivity
  have hXL : X ≤ L := Nat.le_ceil X
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le hX0 hXL
    exact_mod_cast this
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le hX0 hXL
  -- `log (X / e) ≥ log N / 2`
  have hlogX : Real.log N / 2 ≤ Real.log (X / Real.exp 1) := by
    have e : Real.log (X / Real.exp 1) =
        Real.log 36 + Real.log N - Real.log (Real.log N) - 1 := by
      rw [hX, Real.log_div (by positivity) (by positivity), Real.log_exp,
        Real.log_div (by positivity) hlogN.ne', Real.log_mul (by norm_num) hN0.ne']
    have h36 : 1 ≤ Real.log 36 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have := log_le_half _ hlogN
    rw [e]; linarith
  have hlogL : Real.log N / 2 ≤ Real.log (L / Real.exp 1) :=
    hlogX.trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hXL (by positivity)))
  have hfact : 18 * (N : ℝ) ≤ Real.log (L ! : ℝ) := by
    have h1 := log_factorial_ge L hL1
    have h2 : X * (Real.log N / 2) ≤ (L : ℝ) * Real.log (L / Real.exp 1) :=
      mul_le_mul hXL hlogL (by positivity) hL0.le
    have h3 : X * (Real.log N / 2) = 18 * N := by
      rw [hX]; field_simp; ring
    linarith
  have hpsi : Real.log (Nat.lcmUpto m : ℝ) ≤ 18 * N := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    have h1 := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) (Nat.cast_nonneg m)
    have h4 : Real.log 4 < 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_two_lt_d9]
    have hm' : (m : ℝ) ≤ 3 * N := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hb0 : (0 : ℝ) < Nat.lcmUpto m := by exact_mod_cast Nat.lcmUpto_pos m
  have hf0 : (0 : ℝ) < (L ! : ℝ) := by exact_mod_cast Nat.factorial_pos L
  have : (Nat.lcmUpto m : ℝ) ≤ (L ! : ℝ) :=
    (Real.log_le_log_iff hb0 hf0).1 (hpsi.trans hfact)
  exact_mod_cast this

/-! ### Main results -/

/--
Helper lemma: for each $N$, there exists $k$ and $n_1 < ... < n_k$ such that
$N ≤ n_1 < ⋯ < n_k$ with $\frac 1 {n_1} + ... + \frac 1 {n_k} = 1$.
-/
lemma exists_k (N : ℕ) : ∃ (k : ℕ) (n : Fin k → ℕ),
    (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1 := by
  obtain ⟨m, -, -, -, hcons⟩ := construction (max N 2) (le_max_right _ _)
  obtain ⟨S, -, hSN, hSs⟩ := hcons (Nat.lcmUpto m) (Nat.self_le_factorial _)
  exact ⟨S.card, card_mem N S (fun x hx => le_trans (le_max_left _ _) (hSN x hx)) hSs⟩

/--
Erdős and Straus have proved the existence of some constant $c>0$
such that $-c < k(N)-(e-1)N \ll \frac N {\log N}$
-/
theorem erdos_295.variants.erdos_straus :
    ∃ᵉ (C > 0) (O > 0), ∀ᶠ (N : ℕ) in Filter.atTop,
      (k N - (rexp 1 - 1)*N) ∈ Set.Ioc (-C) (O * N / (N : ℝ).log):= by
  refine ⟨2, by norm_num, 74, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  obtain ⟨m, hNm, hm3, hme, hcons⟩ := construction N hN
  set L := ⌈36 * N / Real.log N⌉₊ with hL
  obtain ⟨S, hSc, hSN, hSs⟩ := hcons L (lcmUpto_le_factorial N m hN hm3)
  have hmem := card_mem N S hSN hSs
  obtain ⟨n, hn1, hn2, hn3⟩ := Nat.sInf_mem ⟨_, hmem⟩
  have hlow := lower_bound N hN (k N) n hn1 hn2 hn3
  have hkS : k N ≤ S.card := Nat.sInf_le hmem
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  constructor
  · linarith
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hk : (k N : ℝ) ≤ (m : ℝ) - N + 2 * L := by
      have h1 : k N ≤ m - N + 2 * L := hkS.trans hSc
      have h2 : ((m - N : ℕ) : ℝ) = (m : ℝ) - N := by
        rw [Nat.cast_sub hNm.le]
      have h3 : ((k N : ℕ) : ℝ) ≤ ((m - N + 2 * L : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast [hNm.le] at h3
      linarith
    have hLX : (L : ℝ) < 36 * N / Real.log N + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hNlog : 1 ≤ (N : ℝ) / Real.log N := by
      rw [le_div_iff₀ hlogN, one_mul]
      have := Real.log_le_sub_one_of_pos hN0
      linarith
    have e : 74 * (N : ℝ) / Real.log N = 72 * (N / Real.log N) + 2 * (N / Real.log N) := by ring
    have e2 : 36 * (N : ℝ) / Real.log N = 36 * (N / Real.log N) := by ring
    rw [e]
    rw [e2] at hLX
    nlinarith

end Erdos295
