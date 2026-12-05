module

public import Mathlib

/-!
# Erdős Problem 121: square-product-free sets, the cases `k = 2` and `k = 3`

Formal Conjectures targets (`FormalConjectures/ErdosProblems/121.lean` @ `5df6107b116f`):
`Erdos121.erdos_121.variants.two` and `Erdos121.erdos_121.variants.three`.
The definition `F` and both docstrings are copied verbatim from upstream (Apache-2.0).

## What is proved

* `erdos_121.variants.two` (upstream statement, verbatim, **0 named hypotheses**):
  `F 2 N ~ (6/π²) N`. Route: `ab` is a square iff `a` and `b` have the same squarefree part,
  so `F 2 N` is exactly the number `Q N` of squarefree integers in `[1, N]` (`F_two_eq`).
  Then `Q N = ∑_{d ≤ N} μ(d) ⌊N/d²⌋` (`Q_eq`), the error against `N ∑ μ(d)/d²` is
  `≤ N ∑_d min(1/N, 1/d²) = o(N)` (Tannery), and `∑ μ(d)/d² = 1/ζ(2) = 6/π²`
  (`hasSum_moebius_div_sq`, from Mathlib's `L(1,s)·L(μ,s) = 1` and `ζ(2) = π²/6`).
* `erdos_121.variants.three_of_divisorWindowSparse` (PARTIAL): the upstream statement of
  `erdos_121.variants.three`, `F 3 N ~ N`, from one named hypothesis `DivisorWindowSparse`.
  Own route (the ESS95 paper was not consulted). Take
  `A = {n ≤ N : sf(n) > N^(1-δ), n has no divisor d with N^(1-2δ) < d² ≤ N}`.
  If `abc` is a square, the squarefree parts satisfy `s_a s_b = gcd(s_a, s_b)² s_c`
  (`sfp_triple`), so `s_a = g·k` with `g², k² > N^(1-2δ)` and `min(g², k²) ≤ N`: `a` has a
  divisor in the window (`triple_window`). Integers with `sf(n) ≤ N^(1-δ)` number
  `≤ N ∑_b min(N^(-δ), 1/b²) = o(N)` (`card_small_sfp`), and the window integers are the
  named input.

## The named hypothesis

`DivisorWindowSparse`: for every `ε > 0` there is `η > 0` such that, for large `N`, at most
`εN` integers `n ≤ N` have a divisor `d` with `N^(1-η) < d² ≤ N`. This is the Erdős–Tenenbaum
divisor-in-an-interval phenomenon; in the quantitative form of K. Ford (Ann. of Math. 2008,
`H(x, y, z)` with `y = x^((1-η)/2)`, `z = x^(1/2)`) the density is
`≍ u^0.086 (log 2/u)^(-3/2)` with `u = η/(1-η)`, which tends to `0` with `η`. It is not proved
here: an elementary proof needs Mertens' estimate `∑_{p≤x} 1/p = log log x + O(1)` (not in
Mathlib v4.35.0), large-deviation bounds for `ω(n)` and a Halberstam–Richert type bound.
-/

@[expose] public section

open Filter Asymptotics Finset

namespace Erdos121

/-- $F_k(N)$ is the size of the largest $A\subseteq \{1,\ldots,N\}$ such that the product of no
$k$ many distinct elements of $A$ is a square. -/
noncomputable def F (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}

/-- Two squarefree numbers whose product is a square are equal. -/
lemma sqf_eq_of_isSquare_mul {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (h : IsSquare (a * b)) : a = b := by
  obtain ⟨c, hc⟩ := h
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  apply Nat.eq_of_factorization_eq ha0 hb0
  intro p
  have h1 := congrArg (fun m => m.factorization p) hc
  simp only [Nat.factorization_mul ha0 hb0, Nat.factorization_mul hc0 hc0,
    Finsupp.add_apply] at h1
  have := ha.natFactorization_le_one p
  have := hb.natFactorization_le_one p
  omega

/-- `d² ∣ b² a` with `a` squarefree forces `d ∣ b`. -/
lemma dvd_of_sq_dvd {a b d : ℕ} (ha : Squarefree a) (hb : b ≠ 0) (h : d ^ 2 ∣ b ^ 2 * a) :
    d ∣ b := by
  have ha0 := ha.ne_zero
  have hn : b ^ 2 * a ≠ 0 := by positivity
  have hd : d ≠ 0 := by rintro rfl; simp at h; omega
  rw [← Nat.factorization_le_iff_dvd hd hb]
  have h2 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hn).2 h
  intro p
  have h3 := h2 p
  simp only [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero 2 hb) ha0,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h3
  have := ha.natFactorization_le_one p
  omega

/-- Möbius detects squarefreeness: for `n = b² a` with `a` squarefree,
`∑_{d² ∣ n} μ d = [b = 1] = [n squarefree]`. -/
lemma sum_moebius_sq_dvd (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors with d ^ 2 ∣ n, (ArithmeticFunction.moebius d : ℝ))
      = if Squarefree n then 1 else 0 := by
  obtain ⟨a, b, -, hbpos, hab, ha⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hb0 : b ≠ 0 := hbpos.ne'
  have hset : (n.divisors.filter fun d => d ^ 2 ∣ n) = b.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨dvd_of_sq_dvd ha hb0 (hab ▸ h), hb0⟩
    · rintro ⟨h, -⟩
      have h2 : d ^ 2 ∣ n := hab ▸ (pow_dvd_pow_of_dvd h 2).mul_right a
      exact ⟨⟨(dvd_pow_self d two_ne_zero).trans h2, hn.ne'⟩, h2⟩
  rw [hset]
  have key : (∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℤ)) = if b = 1 then 1 else 0 := by
    have := congrArg (fun f => f b) ArithmeticFunction.moebius_mul_coe_zeta
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using this
  have key' : (∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ)) = if b = 1 then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) key
    push_cast at this
    rw [this]
  rw [key']
  have hiff : b = 1 ↔ Squarefree n := by
    constructor
    · rintro rfl; rw [← hab]; simpa using ha
    · intro hs
      have : b * b ∣ n := ⟨a, by rw [← hab]; ring⟩
      exact Nat.isUnit_iff.1 (hs b this)
  by_cases h1 : b = 1
  · simp [h1, hiff.1 h1]
  · simp [h1, (not_congr hiff).1 h1]


/-- `∑ μ(d)/d² = 6/π²`, from `L(1,2) · L(μ,2) = 1` and `ζ(2) = π²/6`. -/
lemma hasSum_moebius_div_sq :
    HasSum (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
      (6 / Real.pi ^ 2) := by
  have hs : (1 : ℝ) < ((2 : ℂ)).re := by norm_num
  have hsum : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.2 hs
  have hL := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs, riemannZeta_two] at hL
  have hval : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2
      = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [eq_one_div_of_mul_eq_one_right hL]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  have h1 := hsum.LSeriesHasSum
  rw [hval] at h1
  rw [← Complex.hasSum_ofReal]
  unfold LSeriesHasSum at h1
  convert h1 using 2 with d
  rcases eq_or_ne d 0 with rfl | hd
  · simp [LSeries.term]
  · simp [LSeries.term, hd]


/-- Number of squarefree integers in `[1, N]`. -/
noncomputable def Q (N : ℕ) : ℕ := #{n ∈ Icc 1 N | Squarefree n}

lemma Q_eq (N : ℕ) : (Q N : ℝ) =
    ∑ d ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
  have h1 : (Q N : ℝ) = ∑ n ∈ Icc 1 N, (if Squarefree n then (1 : ℝ) else 0) := by
    simp [Q]
  have h2 : ∀ n ∈ Icc 1 N, (if Squarefree n then (1 : ℝ) else 0) =
      ∑ d ∈ Icc 1 N, if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [← sum_moebius_sq_dvd n (by omega), ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd, -⟩, h⟩
      have := Nat.pos_of_dvd_of_pos hd (by omega)
      have := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨by omega, by omega⟩, h⟩
    · rintro ⟨-, h⟩
      exact ⟨⟨(dvd_pow_self d two_ne_zero).trans h, by omega⟩, h⟩
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have : Icc 1 N = Ioc 0 N := by ext x; simp; omega
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]

/-- Tannery: `∑' b, min (c N) (1 / b²) → 0` when `c N → 0`. -/
lemma tendsto_tsum_min {c : ℕ → ℝ} (hc : Tendsto c atTop (nhds 0)) (hc0 : ∀ N, 0 ≤ c N) :
    Tendsto (fun N => ∑' b : ℕ, min (c N) (1 / (b : ℝ) ^ 2)) atTop (nhds 0) := by
  have hs : Summable (fun b : ℕ => 1 / (b : ℝ) ^ 2) := Real.summable_one_div_nat_pow.2 one_lt_two
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun N (b : ℕ) => min (c N) (1 / (b : ℝ) ^ 2)) (g := fun _ => (0:ℝ))
    (bound := fun b : ℕ => 1 / (b : ℝ) ^ 2) hs ?_ ?_
  · simpa using this
  · intro b
    have : Tendsto (fun N => min (c N) (1 / (b : ℝ) ^ 2)) atTop (nhds (min 0 (1 / (b:ℝ)^2))) :=
      hc.min tendsto_const_nhds
    rwa [min_eq_left (by positivity)] at this
  · refine Eventually.of_forall fun N b => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hc0 N) (by positivity))]
    exact min_le_right _ _

lemma sum_min_le_tsum {c : ℝ} (hc : 0 ≤ c) (s : Finset ℕ) :
    ∑ b ∈ s, min c (1 / (b : ℝ) ^ 2) ≤ ∑' b : ℕ, min c (1 / (b : ℝ) ^ 2) := by
  apply Summable.sum_le_tsum s (fun b _ => le_min hc (by positivity))
  exact (Real.summable_one_div_nat_pow.2 one_lt_two).of_nonneg_of_le
    (fun b => le_min hc (by positivity)) (fun b => min_le_right _ _)

/-- `Q N / N → 6/π²`. -/
lemma tendsto_Q : Tendsto (fun N : ℕ => (Q N : ℝ) / N) atTop (nhds (6 / Real.pi ^ 2)) := by
  set S : ℕ → ℝ := fun N => ∑ d ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  have hS : Tendsto S atTop (nhds (6 / Real.pi ^ 2)) := by
    have h := (hasSum_moebius_div_sq.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun N => ?_
    simp only [Function.comp, S]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hI : Ico 1 (N + 1) = Icc 1 N := by ext x; simp
    simp [hI]
  have herr : ∀ N : ℕ, 0 < N →
      |S N - (Q N : ℝ) / N| ≤ ∑' b : ℕ, min (1 / (N : ℝ)) (1 / (b : ℝ) ^ 2) := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    refine le_trans ?_ (sum_min_le_tsum (by positivity) (Icc 1 N))
    rw [Q_eq, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    rw [Finset.mem_Icc] at hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
    have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    have hd0' : 0 < d ^ 2 := by apply pow_pos; omega
    set q := N / d ^ 2 with hq
    have hdiv := Nat.div_add_mod N (d ^ 2)
    have hmod := Nat.mod_lt N hd0'
    have hNq : (N : ℝ) = (d : ℝ) ^ 2 * q + ((N % d ^ 2 : ℕ) : ℝ) := by
      have h' : ((d ^ 2 * q + N % d ^ 2 : ℕ) : ℝ) = N := by rw [hq]; exact_mod_cast hdiv
      push_cast at h'; linarith
    have hmodr : ((N % d ^ 2 : ℕ) : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast hmod
    have hmod0 : (0 : ℝ) ≤ ((N % d ^ 2 : ℕ) : ℝ) := by positivity
    have hexpr : (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        (ArithmeticFunction.moebius d : ℝ) * (q : ℝ) / N =
        (ArithmeticFunction.moebius d : ℝ) * (((N % d ^ 2 : ℕ) : ℝ) / ((d : ℝ) ^ 2 * N)) := by
      field_simp
      rw [hNq]; ring
    rw [hexpr, abs_mul]
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := d)
      exact_mod_cast this
    have hfrac0 : 0 ≤ ((N % d ^ 2 : ℕ) : ℝ) / ((d : ℝ) ^ 2 * N) := by positivity
    rw [abs_of_nonneg hfrac0]
    refine (mul_le_of_le_one_left hfrac0 hmu).trans (le_min ?_ ?_)
    · rw [div_le_div_iff₀ (by positivity) hNr]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) hd0]
      have : ((N % d ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.mod_le N _
      nlinarith
  have hc : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hT := tendsto_tsum_min hc (fun N => by positivity)
  have hdiff : Tendsto (fun N => S N - (Q N : ℝ) / N) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hT
    filter_upwards [eventually_gt_atTop 0] with N hN using herr N hN
  have := hS.sub hdiff
  simpa using this


lemma F_le {k N m : ℕ} (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) → A.card ≤ m) : F k N ≤ m := by
  apply csSup_le'
  rintro _ ⟨A, hA, hS, rfl⟩
  exact h A hA hS

lemma le_F {k N : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hS : ∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) : A.card ≤ F k N := by
  refine le_csSup (s := {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}) ⟨N, ?_⟩ ⟨A, hA, hS, rfl⟩
  rintro _ ⟨B, hB, -, rfl⟩
  simpa using Finset.card_le_card hB

lemma F_le_N (k N : ℕ) : F k N ≤ N :=
  F_le fun A hA _ => by simpa using Finset.card_le_card hA

/-- Squarefree part: `n = (sq n)² · sfp n` with `sfp n` squarefree (for `n > 0`). -/
noncomputable def sfp (n : ℕ) : ℕ :=
  if h : 0 < n then Classical.choose (Nat.sq_mul_squarefree_of_pos h) else 0

lemma sfp_spec {n : ℕ} (hn : 0 < n) :
    ∃ b, 0 < b ∧ b ^ 2 * sfp n = n ∧ Squarefree (sfp n) := by
  have := Classical.choose_spec (Nat.sq_mul_squarefree_of_pos hn)
  obtain ⟨b, -, hb, h1, h2⟩ := this
  refine ⟨b, hb, ?_, ?_⟩
  · simpa [sfp, hn] using h1
  · simpa [sfp, hn] using h2

lemma F_two_eq (N : ℕ) : F 2 N = Q N := by
  apply le_antisymm
  · apply F_le
    intro A hA hS
    have hinj : Set.InjOn sfp A := by
      intro a ha b hb hab
      by_contra hne
      have ha0 : 0 < a := by have := hA ha; simp at this; omega
      have hb0 : 0 < b := by have := hA hb; simp at this; omega
      obtain ⟨x, -, hx, -⟩ := sfp_spec ha0
      obtain ⟨y, -, hy, -⟩ := sfp_spec hb0
      apply hS {a, b} (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
        (Finset.card_pair hne)
      rw [Finset.prod_pair hne]
      rw [hab] at hx
      refine ⟨x * y * sfp b, ?_⟩
      calc a * b = (x ^ 2 * sfp b) * (y ^ 2 * sfp b) := by rw [hx, hy]
        _ = _ := by ring
    calc A.card = (A.image sfp).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q N := by
        apply Finset.card_le_card
        intro s hs
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
        have haI := hA ha
        simp only [Finset.mem_Icc] at haI
        obtain ⟨x, hx0, hx, hsq⟩ := sfp_spec (show 0 < a by omega)
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.one_le_iff_ne_zero.2 hsq.ne_zero, ?_⟩, hsq⟩
        have : sfp a ≤ a := by
          calc sfp a ≤ x ^ 2 * sfp a := Nat.le_mul_of_pos_left _ (by positivity)
            _ = a := hx
        omega
  · apply le_F
    · exact Finset.filter_subset _ _
    · intro S hS hcard hsq
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
      rw [Finset.prod_pair hab] at hsq
      have ha := (Finset.mem_filter.1 (hS (Finset.mem_insert_self a {b}))).2
      have hb := (Finset.mem_filter.1 (hS (by simp : b ∈ ({a, b} : Finset ℕ)))).2
      exact hab (sqf_eq_of_isSquare_mul ha hb hsq)

/-- Erdős, Sós, and Sárközy [ESS95] proved $F_2(N)=\left(\frac{6}{\pi^2}+o(1)\right)N$. -/
theorem erdos_121.variants.two :
    (fun N : ℕ => (F 2 N : ℝ)) ~[atTop] fun N : ℕ => 6 / Real.pi ^ 2 * N := by
  apply isEquivalent_of_tendsto_one
  have hc : (6 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have h := tendsto_Q.div_const (6 / Real.pi ^ 2)
  rw [div_self hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Pi.div_apply, F_two_eq]
  field_simp


/-- In a square product `abc`, the squarefree parts satisfy `s_a s_b = gcd(s_a,s_b)² s_c`. -/
lemma sfp_triple {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsSquare (a * b * c)) :
    sfp a * sfp b = (Nat.gcd (sfp a) (sfp b)) ^ 2 * sfp c := by
  obtain ⟨x, hx0, hx, hsa⟩ := sfp_spec ha
  obtain ⟨y, hy0, hy, hsb⟩ := sfp_spec hb
  obtain ⟨z, hz0, hz, hsc⟩ := sfp_spec hc
  obtain ⟨r, hr⟩ := h
  have hsa0 := hsa.ne_zero
  have hsb0 := hsb.ne_zero
  have hsc0 := hsc.ne_zero
  have hg0 : Nat.gcd (sfp a) (sfp b) ≠ 0 := Nat.gcd_ne_zero_left hsa0
  have hr0 : r ≠ 0 := by
    rintro rfl; simp at hr; omega
  apply Nat.eq_of_factorization_eq (mul_ne_zero hsa0 hsb0)
    (mul_ne_zero (pow_ne_zero 2 hg0) hsc0)
  intro p
  have e : (x * y * z) ^ 2 * (sfp a * sfp b * sfp c) = r ^ 2 := by
    calc (x * y * z) ^ 2 * (sfp a * sfp b * sfp c)
        = (x ^ 2 * sfp a) * (y ^ 2 * sfp b) * (z ^ 2 * sfp c) := by ring
      _ = r ^ 2 := by rw [hx, hy, hz, hr]; ring
  have hxyz : x * y * z ≠ 0 := by positivity
  have hpar := congrArg (fun m => m.factorization p) e
  rw [Nat.factorization_mul (pow_ne_zero 2 hxyz) (by positivity),
    Nat.factorization_mul (mul_ne_zero hsa0 hsb0) hsc0, Nat.factorization_mul hsa0 hsb0,
    Nat.factorization_pow, Nat.factorization_pow] at hpar
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hpar
  simp only [Nat.factorization_mul hsa0 hsb0, Nat.factorization_mul (pow_ne_zero 2 hg0) hsc0,
    Nat.factorization_pow, Nat.factorization_gcd hsa0 hsb0, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.inf_apply]
  have := hsa.natFactorization_le_one p
  have := hsb.natFactorization_le_one p
  have := hsc.natFactorization_le_one p
  omega


/-- Few `n ≤ N` have a small squarefree part. -/
lemma card_small_sfp (N : ℕ) (hN : 0 < N) (T : ℝ) (hT : 0 ≤ T) :
    (#{n ∈ Icc 1 N | (sfp n : ℝ) ≤ T} : ℝ) ≤
      N * ∑' b : ℕ, min (T / N) (1 / (b : ℝ) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set P := (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 ^ 2 * p.2 ≤ N ∧ (p.2 : ℝ) ≤ T)
  have hsub : (Icc 1 N).filter (fun n => (sfp n : ℝ) ≤ T) ⊆ P.image (fun p => p.1 ^ 2 * p.2) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨b, hb, hbn, hsq⟩ := sfp_spec (show 0 < n by omega)
    refine Finset.mem_image.2 ⟨(b, sfp n), ?_, hbn⟩
    have hs1 : 1 ≤ sfp n := Nat.one_le_iff_ne_zero.2 hsq.ne_zero
    have hsn : sfp n ≤ n := by
      calc sfp n ≤ b ^ 2 * sfp n := Nat.le_mul_of_pos_left _ (by positivity)
        _ = n := hbn
    have hbn' : b ≤ n := by
      calc b ≤ b ^ 2 := Nat.le_self_pow two_ne_zero b
        _ ≤ b ^ 2 * sfp n := Nat.le_mul_of_pos_right _ hs1
        _ = n := hbn
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hb, by omega⟩, ⟨hs1, by omega⟩⟩, by omega, hn.2⟩
  have h1 : (#{n ∈ Icc 1 N | (sfp n : ℝ) ≤ T} : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : (P.card : ℝ) = ∑ b ∈ Icc 1 N,
      (#{s ∈ Icc 1 N | b ^ 2 * s ≤ N ∧ (s : ℝ) ≤ T} : ℝ) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.card_filter]
    push_cast
    rfl
  have h3 : ∀ b ∈ Icc 1 N, (#{s ∈ Icc 1 N | b ^ 2 * s ≤ N ∧ (s : ℝ) ≤ T} : ℝ) ≤
      N * min (T / N) (1 / (b : ℝ) ^ 2) := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hb2 : 0 < b ^ 2 := by apply pow_pos; omega
    have hbr : (0 : ℝ) < (b : ℝ) ^ 2 := by exact_mod_cast hb2
    rw [mul_min_of_nonneg _ _ hNr.le, mul_div_cancel₀ _ hNr.ne']
    apply le_min
    · have hs : (Icc 1 N).filter (fun s => b ^ 2 * s ≤ N ∧ (s : ℝ) ≤ T) ⊆ Icc 1 ⌊T⌋₊ := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
        exact ⟨hs.1.1, Nat.le_floor hs.2.2⟩
      calc _ ≤ ((Icc 1 ⌊T⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
        _ = (⌊T⌋₊ : ℝ) := by simp
        _ ≤ T := Nat.floor_le hT
    · have hs : (Icc 1 N).filter (fun s => b ^ 2 * s ≤ N ∧ (s : ℝ) ≤ T) ⊆ Icc 1 (N / b ^ 2) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
        refine ⟨hs.1.1, (Nat.le_div_iff_mul_le hb2).2 ?_⟩
        rw [mul_comm]; exact hs.2.1
      calc _ ≤ ((Icc 1 (N / b ^ 2)).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
        _ = ((N / b ^ 2 : ℕ) : ℝ) := by simp
        _ ≤ (N : ℝ) / ((b ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = N * (1 / (b : ℝ) ^ 2) := by push_cast; ring
  calc _ ≤ (P.card : ℝ) := h1
    _ ≤ ∑ b ∈ Icc 1 N, N * min (T / N) (1 / (b : ℝ) ^ 2) := h2 ▸ Finset.sum_le_sum h3
    _ = N * ∑ b ∈ Icc 1 N, min (T / N) (1 / (b : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_min_le_tsum (by positivity) _) hNr.le


/-- **Named open input** (Erdős–Tenenbaum–Ford divisor-window bound, not proved here): integers
`n ≤ N` with a divisor `d` satisfying `N^(1-η) < d² ≤ N` have density tending to `0` as
`η → 0`. -/
def DivisorWindowSparse : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
    (#{n ∈ Icc 1 N | ∃ d : ℕ, d ∈ n.divisors ∧ (N : ℝ) ^ (1 - η) < (d : ℝ) ^ 2 ∧ d ^ 2 ≤ N} : ℝ)
      ≤ ε * N

lemma sfp_dvd {n : ℕ} (hn : 0 < n) : sfp n ∣ n := by
  obtain ⟨b, -, hb, -⟩ := sfp_spec hn
  exact Dvd.intro_left _ hb

lemma sfp_le {n : ℕ} (hn : 0 < n) : sfp n ≤ n := Nat.le_of_dvd hn (sfp_dvd hn)

/-- A square triple whose squarefree parts all exceed `N^(1-δ)` forces a divisor of `a` in
the window `N^(1-2δ) < d² ≤ N`. -/
lemma triple_window {N a b c : ℕ} (hN : 0 < N) {δ : ℝ}
    (ha : a ∈ Icc 1 N) (hb : b ∈ Icc 1 N) (hc : c ∈ Icc 1 N)
    (hsa : (N : ℝ) ^ (1 - δ) < sfp a) (hsb : (N : ℝ) ^ (1 - δ) < sfp b)
    (hsc : (N : ℝ) ^ (1 - δ) < sfp c) (h : IsSquare (a * b * c)) :
    ∃ d : ℕ, d ∈ a.divisors ∧ (N : ℝ) ^ (1 - 2 * δ) < (d : ℝ) ^ 2 ∧ d ^ 2 ≤ N := by
  rw [Finset.mem_Icc] at ha hb hc
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have key := sfp_triple ha0 hb0 hc0 h
  set sa := sfp a
  set sb := sfp b
  set sc := sfp c
  set g := Nat.gcd sa sb
  have hgd : g ∣ sa := Nat.gcd_dvd_left _ _
  set k := sa / g
  have hgk : g * k = sa := Nat.mul_div_cancel' hgd
  have hsa0 : 0 < sa := by
    have : (0 : ℝ) < sa := lt_of_le_of_lt (by positivity) hsa
    exact_mod_cast this
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hsa0
  have hk2 : k ^ 2 * sb = sa * sc := by
    have h1 : g * (k * sb) = g * (g * sc) := by
      calc g * (k * sb) = sa * sb := by rw [← hgk]; ring
        _ = g ^ 2 * sc := key
        _ = g * (g * sc) := by ring
    have h2 := Nat.eq_of_mul_eq_mul_left hg0 h1
    calc k ^ 2 * sb = k * (k * sb) := by ring
      _ = k * (g * sc) := by rw [h2]
      _ = sa * sc := by rw [← hgk]; ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsaN : (sa : ℝ) ≤ N := by exact_mod_cast (sfp_le ha0).trans ha.2
  have hsbN : (sb : ℝ) ≤ N := by exact_mod_cast (sfp_le hb0).trans hb.2
  have hscN : (sc : ℝ) ≤ N := by exact_mod_cast (sfp_le hc0).trans hc.2
  have hpow : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ (1 - δ) = (N : ℝ) ^ (1 - 2 * δ) * N := by
    rw [← Real.rpow_add hNr, ← Real.rpow_add_one hNr.ne']
    ring_nf
  have hP0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by positivity
  -- lower bounds
  have hglow : (N : ℝ) ^ (1 - 2 * δ) < (g : ℝ) ^ 2 := by
    have e : (sa : ℝ) * sb = (g : ℝ) ^ 2 * sc := by exact_mod_cast key
    have : (N : ℝ) ^ (1 - 2 * δ) * N < (g : ℝ) ^ 2 * N := by
      calc (N : ℝ) ^ (1 - 2 * δ) * N = (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ (1 - δ) := hpow.symm
        _ < (sa : ℝ) * sb := mul_lt_mul'' hsa hsb hP0 hP0
        _ = (g : ℝ) ^ 2 * sc := e
        _ ≤ (g : ℝ) ^ 2 * N := mul_le_mul_of_nonneg_left hscN (by positivity)
    exact lt_of_mul_lt_mul_right this hNr.le
  have hklow : (N : ℝ) ^ (1 - 2 * δ) < (k : ℝ) ^ 2 := by
    have e : (sa : ℝ) * sc = (k : ℝ) ^ 2 * sb := by exact_mod_cast hk2.symm
    have : (N : ℝ) ^ (1 - 2 * δ) * N < (k : ℝ) ^ 2 * N := by
      calc (N : ℝ) ^ (1 - 2 * δ) * N = (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ (1 - δ) := hpow.symm
        _ < (sa : ℝ) * sc := mul_lt_mul'' hsa hsc hP0 hP0
        _ = (k : ℝ) ^ 2 * sb := e
        _ ≤ (k : ℝ) ^ 2 * N := mul_le_mul_of_nonneg_left hsbN (by positivity)
    exact lt_of_mul_lt_mul_right this hNr.le
  have hsa_dvd : sa ∣ a := sfp_dvd ha0
  have haN : sa ≤ N := (sfp_le ha0).trans ha.2
  by_cases hg : g ^ 2 ≤ N
  · exact ⟨g, Nat.mem_divisors.2 ⟨hgd.trans hsa_dvd, by omega⟩, by exact_mod_cast hglow, hg⟩
  · refine ⟨k, Nat.mem_divisors.2 ⟨(Dvd.intro_left g hgk).trans hsa_dvd, by omega⟩,
      by exact_mod_cast hklow, ?_⟩
    by_contra hk
    push Not at hg hk
    have : (g * k) ^ 2 > N * N := by rw [mul_pow]; exact Nat.mul_lt_mul'' hg hk
    rw [hgk] at this
    nlinarith


lemma tendsto_rpow_div (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - δ) / N) atTop (nhds 0) := by
  have h := (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp]
  rw [Real.rpow_sub hNr, Real.rpow_one]
  field_simp
  rw [← Real.rpow_add hNr]; simp

/-- For every `ε > 0`, eventually `F 3 N ≥ (1 - ε) N`, given the divisor-window input. -/
lemma F_three_lower (hW : DivisorWindowSparse) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1 - ε) * N ≤ (F 3 N : ℝ) := by
  obtain ⟨η, hη, hev⟩ := hW (ε / 2) (by positivity)
  set δ := η / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have h2δ : 1 - 2 * δ = 1 - η := by rw [hδ]; ring
  have hT := tendsto_tsum_min (tendsto_rpow_div δ hδ0) (fun N => by positivity)
  have hsmall : ∀ᶠ N : ℕ in atTop,
      ∑' b : ℕ, min ((N : ℝ) ^ (1 - δ) / N) (1 / (b : ℝ) ^ 2) ≤ ε / 4 :=
    hT.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev, hsmall, eventually_gt_atTop 0] with N hN1 hN2 hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set bad1 := (Icc 1 N).filter (fun n => (sfp n : ℝ) ≤ (N : ℝ) ^ (1 - δ))
  set bad2 := (Icc 1 N).filter (fun n => ∃ d : ℕ, d ∈ n.divisors ∧
    (N : ℝ) ^ (1 - η) < (d : ℝ) ^ 2 ∧ d ^ 2 ≤ N)
  set A := (Icc 1 N).filter (fun n => (N : ℝ) ^ (1 - δ) < sfp n ∧ ¬ ∃ d : ℕ, d ∈ n.divisors ∧
    (N : ℝ) ^ (1 - η) < (d : ℝ) ^ 2 ∧ d ^ 2 ≤ N)
  have hA : A.card ≤ F 3 N := by
    apply le_F A (Finset.filter_subset _ _)
    intro S hS hcard hsq
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
    have hmem : ∀ x ∈ ({a, b, c} : Finset ℕ), x ∈ Icc 1 N ∧ (N : ℝ) ^ (1 - δ) < sfp x ∧
        ¬ ∃ d : ℕ, d ∈ x.divisors ∧ (N : ℝ) ^ (1 - η) < (d : ℝ) ^ 2 ∧ d ^ 2 ≤ N := by
      intro x hx
      have := hS hx
      simp only [A, Finset.mem_filter] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hprod : ∏ n ∈ ({a, b, c} : Finset ℕ), n = a * b * c := by
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, mul_assoc]
    rw [hprod] at hsq
    obtain ⟨d, hd, h1, h2⟩ := triple_window hN ha.1 hb.1 hc.1 ha.2.1 hb.2.1 hc.2.1 hsq
    rw [h2δ] at h1
    exact ha.2.2 ⟨d, hd, h1, h2⟩
  have hcover : Icc 1 N ⊆ A ∪ bad1 ∪ bad2 := by
    intro n hn
    simp only [A, bad1, bad2, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : (sfp n : ℝ) ≤ (N : ℝ) ^ (1 - δ)
    · exact Or.inl (Or.inr ⟨hn, h1⟩)
    · by_cases h2 : ∃ d : ℕ, d ∈ n.divisors ∧ (N : ℝ) ^ (1 - η) < (d : ℝ) ^ 2 ∧ d ^ 2 ≤ N
      · exact Or.inr ⟨hn, h2⟩
      · exact Or.inl (Or.inl ⟨hn, lt_of_not_ge h1, h2⟩)
  have hcard : (N : ℝ) ≤ A.card + bad1.card + bad2.card := by
    have := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  have hb1 : (bad1.card : ℝ) ≤ ε / 4 * N := by
    have := card_small_sfp N hN ((N : ℝ) ^ (1 - δ)) (by positivity)
    calc (bad1.card : ℝ) ≤ _ := this
      _ ≤ N * (ε / 4) := mul_le_mul_of_nonneg_left hN2 hNr.le
      _ = ε / 4 * N := by ring
  have hAF : (A.card : ℝ) ≤ F 3 N := by exact_mod_cast hA
  nlinarith

/-- Erdős, Sós, and Sárközy [ESS95] proved $F_3(N) = (1-o(1))N$.

PARTIAL: the upstream statement of `erdos_121.variants.three`, proved here under the single
named hypothesis `DivisorWindowSparse`. -/
theorem erdos_121.variants.three_of_divisorWindowSparse (hW : DivisorWindowSparse) :
    (fun N : ℕ => (F 3 N : ℝ)) ~[atTop] fun N : ℕ => (N : ℝ) := by
  apply isEquivalent_of_tendsto_one
  rw [tendsto_order]
  constructor
  · intro a ha
    have hε : 0 < (1 - a) / 2 := by linarith
    filter_upwards [F_three_lower hW hε, eventually_gt_atTop 0] with N h1 hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Pi.div_apply]
    rw [lt_div_iff₀ hNr]
    nlinarith
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Pi.div_apply]
    rw [div_lt_iff₀ hNr]
    have : (F 3 N : ℝ) ≤ N := by exact_mod_cast F_le_N 3 N
    nlinarith


end Erdos121
