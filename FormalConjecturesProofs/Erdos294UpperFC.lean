module

public import Mathlib
public import FormalConjecturesProofs.AsymptoticsDefs

/-!
# Erdős Problem 294: the Erdős–Graham upper bound `t(N) ≪ N / log N`

We prove `Erdos294.erdos_294.variants.erdos_graham_upper` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/294.lean` @ `5df6107b116f`).
The definitions `HasUnitFractionSolution`, `t` and the statement are copied verbatim.

Proof (a `p`-adic obstruction; Mathlib only).
* **Key lemma** (`not_hasUnitFractionSolution_of_lcm`). Let `p ≤ N` be prime, `K = ⌊N/p⌋`, and
  suppose `K · lcm(1..K) < p`. Then there is no solution with least term `p`. Indeed, in a
  solution `s` the multiples of `p` are `p·j` with distinct `j ∈ [1, K]`, `j = 1` among them.
  With `L = lcm(1..K)` and `D = ∏_{n ∈ s, p ∤ n} n`, clearing denominators gives the identity
  `p·L·D = p·L·X + D·A` in `ℕ`, where `A = ∑ L / j`. So `p ∣ D·A`; but `p ∤ D`, and
  `0 < L ≤ A ≤ K·L < p`, a contradiction.
* **Choice of `p`.** For large `N` put `x = 24 N / log N` and take (Bertrand) a prime
  `⌊x⌋ < p ≤ 2⌊x⌋`. Then `K < log N / 24`, and by Chebyshev
  (`Chebyshev.psi_le_const_mul_self`, `ψ K = log lcm(1..K)`) `log (K · lcm(1..K)) < 6.4 K
  < log N / 3`, so `K · lcm(1..K) < N^{1/3} ≤ x < p`. Hence `t N ≤ p ≤ 48 N / log N`.

This is the classical argument; Liu–Sawhney [LiSa24, §4] give a proof of the same bound.
-/

@[expose] public section

open Filter

namespace Erdos294

/-- `HasUnitFractionSolution m N` says that $1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$ for some
integers $m=n_1<\cdots<n_k\leq N$: the $n_i$ form a finite set `s` whose least element is `m`. -/
def HasUnitFractionSolution (m N : ℕ) : Prop :=
  ∃ s : Finset ℕ, m ∈ s ∧ (∀ n ∈ s, m ≤ n ∧ n ≤ N) ∧ ∑ n ∈ s, (1 : ℚ) / n = 1

/-- $t(N)$: the least positive integer $t$ such that there is no solution to
$1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$ with $t=n_1<\cdots<n_k\leq N$. The set of candidates
contains $N+1$, so `sInf` is a true minimum. -/
noncomputable def t (N : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ HasUnitFractionSolution m N}

/-- The `p`-adic obstruction: if `p ≤ N` is prime and `⌊N/p⌋ · lcm(1..⌊N/p⌋) < p`, there is no
unit-fraction solution with least term `p` and all terms `≤ N`. -/
theorem not_hasUnitFractionSolution_of_lcm {p N : ℕ} (hp : p.Prime)
    (hlt : (N / p) * Nat.lcmUpto (N / p) < p) : ¬ HasUnitFractionSolution p N := by
  rintro ⟨s, hps, hall, hsum⟩
  set K := N / p with hK
  set L := Nat.lcmUpto K with hL
  have hp0 : 0 < p := hp.pos
  have hLpos : 0 < L := Nat.lcmUpto_pos K
  set s1 := s.filter (fun n => p ∣ n) with hs1
  set s2 := s.filter (fun n => ¬ p ∣ n) with hs2
  set D := ∏ n ∈ s2, n with hD
  -- every element of `s` is positive
  have hpos : ∀ n ∈ s, 0 < n := fun n hn => lt_of_lt_of_le hp0 (hall n hn).1
  -- elements of `s1` are `p * j` with `1 ≤ j ≤ K`
  have hj : ∀ n ∈ s1, 1 ≤ n / p ∧ n / p ≤ K := by
    intro n hn
    rw [hs1, Finset.mem_filter] at hn
    obtain ⟨hns, hdvd⟩ := hn
    refine ⟨?_, Nat.div_le_div_right (hall n hns).2⟩
    exact (Nat.one_le_div_iff hp0).2 (hall n hns).1
  have hjdvd : ∀ n ∈ s1, n / p ∣ L := by
    intro n hn
    obtain ⟨h1, h2⟩ := hj n hn
    exact Finset.dvd_lcm (s := Finset.Icc 1 K) (f := id) (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have hDdvd : ∀ n ∈ s2, n ∣ D := fun n hn => Finset.dvd_prod_of_mem _ hn
  set A := ∑ n ∈ s1, L / (n / p) with hA
  set X := ∑ n ∈ s2, D / n with hX
  -- the cleared identity
  have hDpos : 0 < D := Finset.prod_pos (fun n hn => hpos n (Finset.mem_filter.1 hn).1)
  have hsplit : ∑ n ∈ s1, (1 : ℚ) / n + ∑ n ∈ s2, (1 : ℚ) / n = 1 := by
    rw [hs1, hs2, Finset.sum_filter_add_sum_filter_not]; exact hsum
  have hid : (p * L * D : ℚ) = p * L * X + D * A := by
    have e1 : (p * L * D : ℚ) * ∑ n ∈ s1, (1 : ℚ) / n = D * A := by
      rw [hA, Finset.mul_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hpn : p ∣ n := (Finset.mem_filter.1 hn).2
      obtain ⟨j, rfl⟩ := hpn
      have hj1 : 0 < j := by
        have := (hj _ hn).1; rwa [Nat.mul_div_cancel_left _ hp0] at this
      have hjd := hjdvd _ hn
      rw [Nat.mul_div_cancel_left _ hp0] at hjd ⊢
      rw [Nat.cast_div hjd (by exact_mod_cast hj1.ne')]
      push_cast
      field_simp
    have e2 : (p * L * D : ℚ) * ∑ n ∈ s2, (1 : ℚ) / n = p * L * X := by
      rw [hX, Finset.mul_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : (n : ℚ) ≠ 0 := by
        exact_mod_cast (hpos n (Finset.mem_filter.1 hn).1).ne'
      rw [Nat.cast_div (hDdvd n hn) hn0]
      field_simp
    calc (p * L * D : ℚ) = (p * L * D : ℚ) * (∑ n ∈ s1, (1 : ℚ) / n + ∑ n ∈ s2, (1 : ℚ) / n) := by
          rw [hsplit, mul_one]
      _ = p * L * X + D * A := by rw [mul_add, e1, e2, add_comm]
  have hidN : p * L * D = p * L * X + D * A := by exact_mod_cast hid
  have hdvdDA : p ∣ D * A := by
    have : p ∣ p * L * X + D * A := hidN ▸ ⟨L * D, by ring⟩
    exact (Nat.dvd_add_right ⟨L * X, by ring⟩).1 this
  -- `p` does not divide `D`
  have hpD : ¬ p ∣ D := by
    rw [hD]
    intro h
    obtain ⟨n, hn, hpn⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    exact (Finset.mem_filter.1 hn).2 hpn
  -- `0 < A < p`
  have hps1 : p ∈ s1 := Finset.mem_filter.2 ⟨hps, dvd_refl p⟩
  have hApos : 0 < A := by
    rw [hA]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun n => L / (n / p))
      (fun _ _ => Nat.zero_le _) hps1)
    simp [Nat.div_self hp0, hLpos]
  have hcard : s1.card ≤ K := by
    have hsub : s1 ⊆ (Finset.Icc 1 K).image (fun j => p * j) := by
      intro n hn
      rw [Finset.mem_image]
      refine ⟨n / p, Finset.mem_Icc.2 (hj n hn), ?_⟩
      exact Nat.mul_div_cancel' (Finset.mem_filter.1 hn).2
    calc s1.card ≤ ((Finset.Icc 1 K).image (fun j => p * j)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 K).card := Finset.card_image_le
      _ = K := by simp
  have hAle : A ≤ K * L := by
    rw [hA]
    calc ∑ n ∈ s1, L / (n / p) ≤ ∑ _n ∈ s1, L :=
          Finset.sum_le_sum fun n _ => Nat.div_le_self _ _
      _ = s1.card * L := by simp
      _ ≤ K * L := Nat.mul_le_mul_right _ hcard
  have hpA : ¬ p ∣ A := fun h => absurd (Nat.le_of_dvd hApos h) (by omega)
  rcases (Nat.Prime.dvd_mul hp).1 hdvdDA with h | h
  · exact hpD h
  · exact hpA h

/-- Hence `t N ≤ p` for such a prime. -/
theorem t_le_of_lcm {p N : ℕ} (hp : p.Prime) (hlt : (N / p) * Nat.lcmUpto (N / p) < p) :
    t N ≤ p :=
  Nat.sInf_le ⟨hp.pos, not_hasUnitFractionSolution_of_lcm hp hlt⟩

/-- Chebyshev: `log (K · lcm(1..K)) < 6.4 K` for `K ≥ 1`. -/
theorem log_mul_lcmUpto_lt {K : ℕ} (hK : 1 ≤ K) :
    Real.log ((K : ℝ) * Nat.lcmUpto K) < 6.4 * K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hL0 : (0 : ℝ) < Nat.lcmUpto K := by exact_mod_cast Nat.lcmUpto_pos K
  rw [Real.log_mul hK0.ne' hL0.ne', ← Chebyshev.psi_eq_log_lcmUpto]
  have h1 := Chebyshev.psi_le_const_mul_self (x := (K : ℝ)) hK0.le
  have h2 : Real.log K < K := by
    have := Real.log_le_sub_one_of_pos hK0; linarith
  have h4 : Real.log 4 < 1.4 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  nlinarith

/--
Erdős and Graham [ErGr80, p. 35] could show that $t(N)\ll\frac{N}{\log N}$. They gave no proof;
one is in [LiSa24, Section 4].
-/
theorem erdos_294.variants.erdos_graham_upper :
    (fun N : ℕ => (t N : ℝ)) ≪ (fun N : ℕ => (N : ℝ) / Real.log N) := by
  refine Asymptotics.IsBigO.of_bound 48 ?_
  filter_upwards [eventually_ge_atTop ⌈Real.exp 48⌉₊] with N hN
  have hNe : Real.exp 48 ≤ N := Nat.ceil_le.1 hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe
  set Lg := Real.log N with hLg
  have hLg48 : 48 ≤ Lg := by
    rw [hLg, ← Real.log_exp 48]; exact Real.log_le_log (Real.exp_pos _) hNe
  have hLgpos : 0 < Lg := by linarith
  have hexpLg : Real.exp Lg = N := Real.exp_log hNpos
  set x := 24 * (N : ℝ) / Lg with hx
  have hxpos : 0 < x := by positivity
  -- `x ≥ 1`
  have hNLg : Lg ≤ N := by
    have := Real.add_one_le_exp Lg; rw [hexpLg] at this; linarith
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hLgpos]; linarith
  set M := ⌊x⌋₊ with hM
  have hM0 : M ≠ 0 := by
    have : 1 ≤ M := Nat.le_floor (by exact_mod_cast hx1)
    omega
  obtain ⟨p, hp, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M hM0
  have hpx : x < p := by
    have : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
    have h' : ((M + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hMp
    push_cast at h'; linarith
  have hple : (p : ℝ) ≤ 2 * x := by
    have h1 : (p : ℝ) ≤ 2 * M := by exact_mod_cast hp2M
    have h2 : (M : ℝ) ≤ x := Nat.floor_le hxpos.le
    linarith
  have hpN : p ≤ N := by
    have : (p : ℝ) ≤ N := by
      calc (p : ℝ) ≤ 2 * x := hple
        _ = 48 * N / Lg := by rw [hx]; ring
        _ ≤ N := by rw [div_le_iff₀ hLgpos]; nlinarith
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set K := N / p with hK
  have hK1 : 1 ≤ K := (Nat.one_le_div_iff hp.pos).2 hpN
  have hKlt : (K : ℝ) < Lg / 24 := by
    have h1 : (K : ℝ) ≤ N / p := Nat.cast_div_le
    have h2 : (N : ℝ) / p < N / x := div_lt_div_of_pos_left hNpos hxpos hpx
    have h3 : (N : ℝ) / x = Lg / 24 := by
      rw [hx]; field_simp
    linarith
  -- `K · lcm(1..K) < exp (Lg / 3) ≤ x < p`
  have hlog := log_mul_lcmUpto_lt hK1
  have hprod_pos : (0 : ℝ) < (K : ℝ) * Nat.lcmUpto K := by
    have : (0 : ℝ) < Nat.lcmUpto K := by exact_mod_cast Nat.lcmUpto_pos K
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    positivity
  have hprod_lt : (K : ℝ) * Nat.lcmUpto K < Real.exp (Lg / 3) := by
    rw [← Real.log_lt_iff_lt_exp hprod_pos]
    linarith
  have hexp_le : Real.exp (Lg / 3) ≤ x := by
    rw [hx, le_div_iff₀ hLgpos]
    have h1 : Lg / 3 + 1 ≤ Real.exp (Lg / 3) := Real.add_one_le_exp _
    have h2 : Real.exp (Lg / 3) * Real.exp (Lg / 3) * Real.exp (Lg / 3) = N := by
      rw [← Real.exp_add, ← Real.exp_add, ← hexpLg]; ring_nf
    have h3 : 0 < Real.exp (Lg / 3) := Real.exp_pos _
    nlinarith
  have hlt : K * Nat.lcmUpto K < p := by
    have : ((K * Nat.lcmUpto K : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast this
  have ht := t_le_of_lcm hp hlt
  have htR : (t N : ℝ) ≤ p := by exact_mod_cast ht
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (t N : ℝ) ≤ p := htR
    _ ≤ 2 * x := hple
    _ = 48 * (N / Lg) := by rw [hx]; ring

end Erdos294
