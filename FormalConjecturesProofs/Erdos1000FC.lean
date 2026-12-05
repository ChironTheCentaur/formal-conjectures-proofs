module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Erdős Problem 1000: Cassels and Erdős on the relative totient `φ_A`

Statements copied verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/1000.lean`:

* `Erdos1000.erdos_1000.variants.liminf_eq_zero` (Cassels [Ca50b]),
* `Erdos1000.erdos_1000.variants.not_tendsto_zero` (Erdős [Er64b]),
* `Erdos1000.erdos_1000.variants.limsup_eq_one` (Erdős [Er64b]).

*References:*
- [erdosproblems.com/1000](https://www.erdosproblems.com/1000)
- [Ca50b] Cassels, J. W. S., *Some metrical theorems in Diophantine approximation. I*. Proc.
  Cambridge Philos. Soc. (1950), 209-218.
- [Er64b] Erdős, P., *Problems and results on diophantine approximations*. Compositio Math. (1964),
  52-65.

## Proof outline

`phiSeq n k = ∑ φ(d)` over the divisors `d ∣ n k` that divide no earlier term.

* `limsup_eq_one`: if the full power `p^a ∥ n k` divides no earlier term, every `m` prime to `p`
  is counted, so the ratio is at least `1 - 1/p` (`one_sub_inv_le_ratio`). If eventually all
  ratios are `≤ 1 - δ`, every prime `p > 1/δ` dividing a term therefore already divides one of
  finitely many initial terms, so all prime factors lie in a fixed finite set `F` and the ratio is
  at least `φ(n k)/n k ≥ ∏_{p ∈ F} (1 - 1/p) > 0` (`ratio_lower_bound`), contradicting
  `liminf = 0`. `not_tendsto_zero` is a corollary.
* `liminf_eq_zero`: block `t` of the sequence is `{R_t · ∏ S : S ⊆ P_t}` in increasing order,
  where `P_t` is a set of primes `> R_t` with `∑_{p ∈ P_t} 1/p ≥ t` (divergence of `∑ 1/p`) and
  `R_{t+1} = R_t ∏ P_t + 1`. Every proper "divisor step" of `R_t ∏ S` is an earlier term, so its
  ratio is at most `∏_{p ∈ S} (1 - 1/p)`; summing over `S ⊆ P_t` gives `∏ (2 - 1/p)`, and at the end
  of block `t` the Cesàro average is at most `3/t`.
-/

@[expose] public section

open Filter Topology

namespace Erdos1000

/--
Given an infinite sequence of positive integers $A = \{n_1 < n_2 < \cdots\}$, `phiSeq n k` is
$\phi_A(k)$: the number of $1\leq m\leq n_k$ such that $\frac{m}{n_k}$ cannot be written as
$\frac{b}{n_j}$ for any integer $b$ and any $1\leq j<k$; equivalently,
$$
\frac{n_k}{(m,n_k)}\nmid n_j
$$
for all $1\leq j<k$.
-/
def phiSeq (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.Icc 1 (n k)).filter fun m => ∀ j < k, ¬ (n k / Nat.gcd m (n k)) ∣ n j).card

/--
The average $\frac{1}{N}\sum_{k\leq N}\frac{\phi_A(k)}{n_k}$.
-/
noncomputable def phiAvg (n : ℕ → ℕ) (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N, (phiSeq n k : ℝ) / (n k : ℝ)) / (N : ℝ)

lemma phiSeq_le (n : ℕ → ℕ) (k : ℕ) : phiSeq n k ≤ n k := by
  unfold phiSeq
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma ratio_nonneg (n : ℕ → ℕ) (k : ℕ) : 0 ≤ (phiSeq n k : ℝ) / (n k : ℝ) := by positivity

lemma ratio_le_one (n : ℕ → ℕ) (k : ℕ) : (phiSeq n k : ℝ) / (n k : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos (n k) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast phiSeq_le n k

/-- Every `m` coprime to `n k` is counted, so `φ(n k) ≤ phiSeq n k`. -/
lemma pos_of_strictMono (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) (k : ℕ) : 0 < n k :=
  hn0.trans_le (hn.monotone (Nat.zero_le k))

/-- Every `m` coprime to `n k` is counted, so `φ(n k) ≤ phiSeq n k`. -/
lemma totient_le_phiSeq (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) (k : ℕ) :
    (n k).totient ≤ phiSeq n k := by
  rw [← Nat.filter_coprime_Ico_eq_totient (n k) 1, phiSeq]
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hm ⊢
  refine ⟨⟨hm.1.1, by omega⟩, fun j hj hdvd => ?_⟩
  have hg : Nat.gcd m (n k) = 1 := by rw [Nat.gcd_comm]; exact hm.2
  rw [hg, Nat.div_one] at hdvd
  exact absurd (Nat.le_of_dvd (pos_of_strictMono n hn hn0 j) hdvd) (by have := hn hj; omega)

/-- If the full power of `p` in `n k` divides no earlier term, every `m` prime to `p` is counted. -/
lemma sub_div_le_phiSeq (n : ℕ → ℕ) (k p : ℕ) (hp : p.Prime)
    (hnew : ∀ j < k, ¬ p ^ (n k).factorization p ∣ n j) :
    n k - n k / p ≤ phiSeq n k := by
  have hcard : ((Finset.Icc 1 (n k)).filter fun m => ¬ p ∣ m).card = n k - n k / p := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (n k))
      (p := fun m => p ∣ m)
    have h2 : (Finset.Icc 1 (n k)).filter (fun m => p ∣ m) =
        (Finset.Ioc 0 (n k)).filter (fun m => p ∣ m) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [h2, Nat.Ioc_filter_dvd_card_eq_div] at h1
    simp only [Nat.card_Icc, add_tsub_cancel_right] at h1
    omega
  rw [← hcard, phiSeq]
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, fun j hj hdvd => hnew j hj ?_⟩
  have hcop : Nat.Coprime (p ^ (n k).factorization p) (Nat.gcd m (n k)) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left m (n k))
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hm.2))
  have hmul : p ^ (n k).factorization p ∣ (n k / Nat.gcd m (n k)) * Nat.gcd m (n k) := by
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right m (n k))]; exact Nat.ordProj_dvd _ _
  exact (hcop.dvd_of_dvd_mul_right hmul).trans hdvd

lemma one_sub_inv_le_ratio (n : ℕ → ℕ) (k p : ℕ) (hp : p.Prime) (hk : 0 < n k)
    (hnew : ∀ j < k, ¬ p ^ (n k).factorization p ∣ n j) :
    1 - 1 / (p : ℝ) ≤ (phiSeq n k : ℝ) / (n k : ℝ) := by
  have h := sub_div_le_phiSeq n k p hp hnew
  have hle : n k / p ≤ n k := Nat.div_le_self _ _
  have hcast : ((n k - n k / p : ℕ) : ℝ) = (n k : ℝ) - ((n k / p : ℕ) : ℝ) := by
    push_cast [hle]; ring
  have hdiv : ((n k / p : ℕ) : ℝ) ≤ (n k : ℝ) / p := Nat.cast_div_le
  have hkR : (0 : ℝ) < n k := by exact_mod_cast hk
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [le_div_iff₀ hkR]
  have h' : ((n k - n k / p : ℕ) : ℝ) ≤ phiSeq n k := by exact_mod_cast h
  rw [hcast] at h'
  have : (1 - 1 / (p : ℝ)) * n k = n k - n k / p := by field_simp
  linarith

/-- `φ(m)/m ≥ ∏_{p ∈ F} (1 - 1/p)` whenever the prime factors of `m` lie in `F`. -/
lemma prod_le_totient_ratio (m : ℕ) (hm : 0 < m) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    (hsub : m.primeFactors ⊆ F) :
    ∏ p ∈ F, (1 - 1 / (p : ℝ)) ≤ (m.totient : ℝ) / m := by
  have key : (m.totient : ℝ) / m = ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
    have h := Nat.totient_mul_prod_primeFactors m
    have hprod : (0 : ℝ) < ∏ p ∈ m.primeFactors, (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hR : (m.totient : ℝ) * ∏ p ∈ m.primeFactors, (p : ℝ) =
        m * ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at this
      rw [this]; congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hE : ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) =
        (∏ p ∈ m.primeFactors, ((p : ℝ) - 1)) / ∏ p ∈ m.primeFactors, (p : ℝ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp
    rw [hE, div_eq_div_iff hmR.ne' hprod.ne']
    linarith
  rw [key, ← Finset.prod_sdiff hsub]
  have h1 : ∏ p ∈ F \ m.primeFactors, (1 - 1 / (p : ℝ)) ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp => by
      have : (1 : ℝ) / p ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (hF p (Finset.sdiff_subset hp)).pos)]
        exact_mod_cast (hF p (Finset.sdiff_subset hp)).one_le
      linarith) (fun p hp => by
      have : (0 : ℝ) < 1 / (p : ℝ) := by
        have := (hF p (Finset.sdiff_subset hp)).pos; positivity
      linarith)
  have h2 : 0 ≤ ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors hp
      have : (1 : ℝ) / p ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hp'.pos)]; exact_mod_cast hp'.one_le
      linarith
  nlinarith

/-- If from index `L` on every ratio is at most `1 - δ`, then all prime factors of all terms
lie in a fixed finite set, so the ratios are bounded below by a positive constant. -/
lemma ratio_lower_bound (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) (δ : ℝ) (hδ : 0 < δ)
    (L : ℕ) (hL : ∀ k ≥ L, (phiSeq n k : ℝ) / (n k : ℝ) ≤ 1 - δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ (phiSeq n k : ℝ) / (n k : ℝ) := by
  set B : ℕ := ⌈1 / δ⌉₊
  set F : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime ∪
    (Finset.range L).biUnion fun j => (n j).primeFactors with hFdef
  have hF : ∀ p ∈ F, p.Prime := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact (Finset.mem_filter.1 h).2
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h
      exact Nat.prime_of_mem_primeFactors hj
  -- a large prime dividing a term already divides one of the first `L` terms
  have hbig : ∀ p, p.Prime → B < p → ∀ k, p ∣ n k → ∃ j < L, p ∣ n j := by
    intro p hp hBp k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hpk
      by_cases hkL : k < L
      · exact ⟨k, hkL, hpk⟩
      · have hkpos := pos_of_strictMono n hn hn0 k
        have hex : ∃ j < k, p ^ (n k).factorization p ∣ n j := by
          by_contra hcon
          push Not at hcon
          have h1 := one_sub_inv_le_ratio n k p hp hkpos hcon
          have h2 := hL k (by omega)
          have hpB : (1 : ℝ) / δ < p := by
            have : (1 : ℝ) / δ ≤ B := Nat.le_ceil _
            have : (B : ℝ) < p := by exact_mod_cast hBp
            linarith
          have : 1 / (p : ℝ) < δ := by
            rw [div_lt_iff₀ (by exact_mod_cast hp.pos)]
            rw [div_lt_iff₀ hδ] at hpB
            linarith
          linarith
        obtain ⟨j, hjk, hj⟩ := hex
        have hfac : 1 ≤ (n k).factorization p :=
          hp.factorization_pos_of_dvd hkpos.ne' hpk
        exact ih j hjk ((dvd_pow_self p (by omega)).trans hj)
  have hsub : ∀ k, (n k).primeFactors ⊆ F := by
    intro k p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpk := Nat.dvd_of_mem_primeFactors hp
    rw [hFdef, Finset.mem_union]
    by_cases hpB : p ≤ B
    · left; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpp⟩
    · right
      obtain ⟨j, hj, hpj⟩ := hbig p hpp (by omega) k hpk
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
        Nat.mem_primeFactors.2 ⟨hpp, hpj, (pos_of_strictMono n hn hn0 j).ne'⟩⟩
  refine ⟨∏ p ∈ F, (1 - 1 / (p : ℝ)), Finset.prod_pos fun p hp => ?_, fun k => ?_⟩
  · have h2 := (hF p hp).two_le
    have : (1 : ℝ) / p < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast h2
    linarith
  · have hk := pos_of_strictMono n hn hn0 k
    refine (prod_le_totient_ratio (n k) hk F hF (hsub k)).trans ?_
    have hkR : (0 : ℝ) < n k := by exact_mod_cast hk
    exact div_le_div_of_nonneg_right (by exact_mod_cast totient_le_phiSeq n hn hn0 k) hkR.le

lemma ratio_bdd_above (n : ℕ → ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) :=
  isBoundedUnder_of ⟨1, fun k => ratio_le_one n k⟩

lemma ratio_bdd_below (n : ℕ → ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) :=
  isBoundedUnder_of ⟨0, fun k => ratio_nonneg n k⟩

/--
In fact he proved that if $\liminf \frac{\phi_A(k)}{n_k}=0$ then
$\limsup \frac{\phi_A(k)}{n_k}=1$.
-/
theorem erdos_1000.variants.limsup_eq_one (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0)
    (h : atTop.liminf (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 0) :
    atTop.limsup (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 1 := by
  apply le_antisymm
  · exact limsup_le_of_le (ratio_bdd_below n).isCoboundedUnder_flip
      (Eventually.of_forall fun k => ratio_le_one n k)
  · refine le_of_forall_sub_le fun δ hδ => ?_
    refine le_limsup_of_frequently_le ?_ (ratio_bdd_above n)
    by_contra hfr
    rw [not_frequently] at hfr
    obtain ⟨L, hL⟩ := eventually_atTop.1 hfr
    obtain ⟨c, hc, hck⟩ := ratio_lower_bound n hn hn0 δ hδ L fun k hk => by
      have := hL k hk; push Not at this; exact this.le
    have : c ≤ atTop.liminf (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) :=
      le_liminf_of_le (ratio_bdd_above n).isCoboundedUnder_flip (Eventually.of_forall hck)
    linarith

/--
Erdős [Er64b] proved that the limit of $\frac{\phi_A(k)}{n_k}$ as $k\to \infty$ cannot be $0$.
-/
theorem erdos_1000.variants.not_tendsto_zero (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) :
    ¬ Tendsto (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) atTop (𝓝 0) := by
  intro ht
  have h1 := erdos_1000.variants.limsup_eq_one n hn hn0 ht.liminf_eq
  rw [ht.limsup_eq] at h1
  exact zero_ne_one h1

/-! ### The construction for `liminf_eq_zero` -/

/-- For every `y` and `T` there is a finite set of primes, all larger than `y`, whose
reciprocals sum to at least `T` (divergence of `∑ 1/p`). -/
lemma exists_primes (y : ℕ) (T : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ y < p) ∧ T ≤ ∑ p ∈ P, 1 / (p : ℝ) := by
  by_contra hcon
  push Not at hcon
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := (y + 1 : ℝ) + T) (fun i => ?_) (fun N => ?_)
  · by_cases hi : i ∈ {p | Nat.Prime p}
    · rw [Set.indicator_of_mem hi]; positivity
    · rw [Set.indicator_of_notMem hi]
  · classical
    rw [Finset.sum_indicator_eq_sum_filter]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ≤ y)]
    have h1 : ∑ x ∈ ((Finset.range N).filter (fun x => x ∈ {p | Nat.Prime p})).filter
        (fun p => p ≤ y), 1 / (x : ℝ) ≤ y + 1 := by
      calc _ ≤ ∑ x ∈ ((Finset.range N).filter (fun x => x ∈ {p | Nat.Prime p})).filter
            (fun p => p ≤ y), (1 : ℝ) := Finset.sum_le_sum fun x hx => by
              have hp : x.Prime := by simpa using (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
              have : (1 : ℝ) / x ≤ 1 := by
                rw [div_le_one (by exact_mod_cast hp.pos)]; exact_mod_cast hp.one_le
              exact this
        _ = ((((Finset.range N).filter (fun x => x ∈ {p | Nat.Prime p})).filter
            (fun p => p ≤ y)).card : ℝ) := by simp
        _ ≤ ((Finset.range (y + 1)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun x hx => by
              simp only [Finset.mem_filter] at hx; simp only [Finset.mem_range]; omega
        _ = y + 1 := by simp
    have h2 := hcon (((Finset.range N).filter (fun x => x ∈ {p | Nat.Prime p})).filter
        (fun p => ¬ p ≤ y)) fun p hp => by
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hp
      exact ⟨hp.1.2, by omega⟩
    linarith

/-- The chosen prime set. -/
noncomputable def primeSet (y T : ℕ) : Finset ℕ := Classical.choose (exists_primes y T)

lemma primeSet_spec (y T : ℕ) :
    (∀ p ∈ primeSet y T, p.Prime ∧ y < p) ∧ (T : ℝ) ≤ ∑ p ∈ primeSet y T, 1 / (p : ℝ) :=
  Classical.choose_spec (exists_primes y T)

/-- Block bases: `blockBase 0 = 1`, `blockBase (t+1) = blockBase t * ∏ P_t + 1`. -/
noncomputable def blockBase : ℕ → ℕ
  | 0 => 1
  | t + 1 => blockBase t * ∏ p ∈ primeSet (blockBase t) t, p + 1

/-- The primes used in block `t`. -/
noncomputable def blockPrimes (t : ℕ) : Finset ℕ := primeSet (blockBase t) t

lemma blockPrimes_prime (t : ℕ) : ∀ p ∈ blockPrimes t, p.Prime := fun p hp => ((primeSet_spec _ _).1 p hp).1

lemma blockPrimes_gt (t : ℕ) : ∀ p ∈ blockPrimes t, blockBase t < p := fun p hp => ((primeSet_spec _ _).1 p hp).2

lemma blockPrimes_sum (t : ℕ) : (t : ℝ) ≤ ∑ p ∈ blockPrimes t, 1 / (p : ℝ) := (primeSet_spec _ _).2

lemma blockBase_succ (t : ℕ) : blockBase (t + 1) = blockBase t * ∏ p ∈ blockPrimes t, p + 1 := rfl

lemma prod_pos_of_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp => (hS p hp).pos

lemma blockBase_pos (t : ℕ) : 0 < blockBase t := by
  cases t with
  | zero => simp [blockBase]
  | succ t => rw [blockBase_succ]; omega

lemma blockBase_strictMono : StrictMono blockBase := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  rw [blockBase_succ]
  have := prod_pos_of_primes (blockPrimes t) (blockPrimes_prime t)
  have := blockBase_pos t
  nlinarith

/-- The underlying set: block `t` is `{blockBase t * ∏ S : S ⊆ P_t}`. -/
def seqSet : Set ℕ := {a | ∃ t, ∃ S ⊆ blockPrimes t, a = blockBase t * ∏ p ∈ S, p}

lemma block_bounds (t : ℕ) (S : Finset ℕ) (hS : S ⊆ blockPrimes t) :
    blockBase t ≤ blockBase t * ∏ p ∈ S, p ∧ blockBase t * ∏ p ∈ S, p < blockBase (t + 1) := by
  have h1 : 0 < ∏ p ∈ S, p := prod_pos_of_primes S fun p hp => blockPrimes_prime t p (hS hp)
  have h2 : ∏ p ∈ S, p ≤ ∏ p ∈ blockPrimes t, p :=
    Nat.le_of_dvd (prod_pos_of_primes _ (blockPrimes_prime t)) (Finset.prod_dvd_prod_of_subset _ _ _ hS)
  refine ⟨Nat.le_mul_of_pos_right _ h1, ?_⟩
  rw [blockBase_succ]
  have := Nat.mul_le_mul_left (blockBase t) h2
  omega

lemma mem_Aset_block {a t : ℕ} (ha : a ∈ seqSet) (h1 : blockBase t ≤ a) (h2 : a < blockBase (t + 1)) :
    ∃ S ⊆ blockPrimes t, a = blockBase t * ∏ p ∈ S, p := by
  obtain ⟨s, S, hS, rfl⟩ := ha
  obtain ⟨hb1, hb2⟩ := block_bounds s S hS
  rcases lt_trichotomy s t with hst | rfl | hst
  · have : blockBase (s + 1) ≤ blockBase t := blockBase_strictMono.monotone hst
    omega
  · exact ⟨S, hS, rfl⟩
  · have : blockBase (t + 1) ≤ blockBase s := blockBase_strictMono.monotone hst
    omega

lemma seqSet_pos {a : ℕ} (ha : a ∈ seqSet) : 0 < a := by
  obtain ⟨t, S, hS, rfl⟩ := ha
  exact Nat.mul_pos (blockBase_pos t) (prod_pos_of_primes S fun p hp => blockPrimes_prime t p (hS hp))

lemma blockBase_mem (t : ℕ) : blockBase t ∈ seqSet := ⟨t, ∅, Finset.empty_subset _, by simp⟩

lemma seqSet_infinite : (Set.ofPred (· ∈ seqSet)).Infinite := by
  have h : ∀ t, t + 1 ≤ blockBase t := fun t => by
    induction t with
    | zero => have := blockBase_pos 0; omega
    | succ t ih => have := blockBase_strictMono (show t < t + 1 by omega); omega
  exact Set.infinite_of_forall_exists_gt fun a => ⟨blockBase a, blockBase_mem a, by have := h a; omega⟩

/-- The sequence: the increasing enumeration of `seqSet`. -/
noncomputable def constrSeq : ℕ → ℕ := Nat.nth (· ∈ seqSet)

lemma constrSeq_strictMono : StrictMono constrSeq := Nat.nth_strictMono seqSet_infinite

lemma constrSeq_mem (k : ℕ) : constrSeq k ∈ seqSet := Nat.nth_mem_of_infinite seqSet_infinite k

lemma card_coprime_Ico (q r : ℕ) :
    ((Finset.Ico 1 (1 + r * q)).filter (Nat.Coprime q)).card = r * q.totient := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Ico 1 (1 + (r + 1) * q) =
        Finset.Ico 1 (1 + r * q) ∪ Finset.Ico (1 + r * q) (1 + r * q + q) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; ring
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

open Classical in
/-- In block `t`, the term `blockBase t * q` has `phiSeq ≤ blockBase t * φ(q)`. -/
lemma phiSeq_nseq_le (k t : ℕ) (S : Finset ℕ) (hS : S ⊆ blockPrimes t)
    (hk : constrSeq k = blockBase t * ∏ p ∈ S, p) :
    phiSeq constrSeq k ≤ blockBase t * (∏ p ∈ S, p).totient := by
  set q := ∏ p ∈ S, p with hq
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => blockPrimes_prime t p (hS hp)
  rw [← card_coprime_Ico q (blockBase t), phiSeq]
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
  refine ⟨⟨hm.1.1, by rw [hk] at hm; have := hm.1.2; rw [mul_comm] at this; omega⟩, ?_⟩
  by_contra hcop
  -- some prime `p ∈ S` divides `m`
  obtain ⟨p, hpS, hpm⟩ : ∃ p ∈ S, p ∣ m := by
    obtain ⟨p, hp, hpq, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
    refine ⟨p, ?_, hpm⟩
    have : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpq, (prod_pos_of_primes S hSprime).ne'⟩
    rwa [hq, Nat.primeFactors_prod hSprime] at this
  set a' := blockBase t * ∏ p ∈ S.erase p, p with ha'
  have hNa : constrSeq k = p * a' := by
    rw [hk, hq, ha', ← Finset.mul_prod_erase S (fun x => x) hpS]; ring
  have ha'mem : a' ∈ seqSet := ⟨t, S.erase p, (Finset.erase_subset _ _).trans hS, rfl⟩
  have ha'pos := seqSet_pos ha'mem
  have hp2 := (hSprime p hpS).two_le
  have ha'lt : a' < constrSeq k := by rw [hNa]; nlinarith
  -- `a'` is an earlier term
  have hj : Nat.count (· ∈ seqSet) a' < k := by
    have := Nat.count_strict_mono (p := (· ∈ seqSet)) ha'mem ha'lt
    rwa [constrSeq, Nat.count_nth_of_infinite seqSet_infinite] at this
  apply hm.2 _ hj
  rw [show constrSeq (Nat.count (· ∈ seqSet) a') = a' from Nat.nth_count ha'mem]
  -- `N / gcd(m, N)` divides `a'`
  have hpg : p ∣ Nat.gcd m (constrSeq k) := Nat.dvd_gcd hpm (by rw [hNa]; exact dvd_mul_right _ _)
  obtain ⟨g', hg'⟩ := hpg
  have hgpos : 0 < Nat.gcd m (constrSeq k) := Nat.gcd_pos_of_pos_right _ (seqSet_pos (constrSeq_mem k))
  set D := constrSeq k / Nat.gcd m (constrSeq k) with hDdef
  have h1 : D * Nat.gcd m (constrSeq k) = constrSeq k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  rw [hg'] at h1
  rw [hNa] at h1
  have hD : D * g' = a' := by
    have hp0 : 0 < p := by omega
    exact Nat.eq_of_mul_eq_mul_left hp0 (by rw [← h1]; ring)
  exact Dvd.intro _ hD

lemma totient_ratio_eq (m : ℕ) (hm : 0 < m) :
    (m.totient : ℝ) / m = ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := Nat.totient_mul_prod_primeFactors m
  have hprod : (0 : ℝ) < ∏ p ∈ m.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hR : (m.totient : ℝ) * ∏ p ∈ m.primeFactors, (p : ℝ) =
      m * ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    push_cast at this
    rw [this]; congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hE : ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ m.primeFactors, ((p : ℝ) - 1)) / ∏ p ∈ m.primeFactors, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp
  rw [hE, div_eq_div_iff hmR.ne' hprod.ne']
  linarith

lemma ratio_nseq_le (k t : ℕ) (S : Finset ℕ) (hS : S ⊆ blockPrimes t)
    (hk : constrSeq k = blockBase t * ∏ p ∈ S, p) :
    (phiSeq constrSeq k : ℝ) / (constrSeq k : ℝ) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => blockPrimes_prime t p (hS hp)
  have hq := prod_pos_of_primes S hSprime
  have hRt := blockBase_pos t
  have h := phiSeq_nseq_le k t S hS hk
  have hqR : (0 : ℝ) < ∏ p ∈ S, (p : ℕ) := by exact_mod_cast hq
  have hRR : (0 : ℝ) < blockBase t := by exact_mod_cast hRt
  rw [← Nat.primeFactors_prod hSprime, ← totient_ratio_eq _ hq, hk, Nat.cast_mul,
    div_le_div_iff₀ (mul_pos hRR hqR) hqR]
  have h' : (phiSeq constrSeq k : ℝ) ≤ (blockBase t : ℝ) * ((∏ p ∈ S, p).totient : ℝ) := by exact_mod_cast h
  nlinarith

open Classical in
/-- The number of terms below `blockBase (t+1)`, i.e. through the end of block `t`. -/
noncomputable def blockEnd (t : ℕ) : ℕ := Nat.count (· ∈ seqSet) (blockBase (t + 1))

open Classical in
lemma sum_ratio_le (t : ℕ) :
    ∑ k ∈ Finset.range (blockEnd t), (phiSeq constrSeq k : ℝ) / (constrSeq k : ℝ) ≤
      blockBase t + ∏ p ∈ blockPrimes t, (2 - 1 / (p : ℝ)) := by
  set C := Nat.count (· ∈ seqSet) (blockBase t) with hCdef
  have hC : C ≤ blockEnd t := Nat.count_monotone _ (blockBase_strictMono (Nat.lt_succ_self t)).le
  rw [← Finset.sum_range_add_sum_Ico _ hC]
  have h1 : ∑ k ∈ Finset.range C, (phiSeq constrSeq k : ℝ) / (constrSeq k : ℝ) ≤ blockBase t := by
    calc _ ≤ ∑ k ∈ Finset.range C, (1 : ℝ) := Finset.sum_le_sum fun k _ => ratio_le_one _ _
      _ = C := by simp
      _ ≤ blockBase t := by exact_mod_cast Nat.count_le _
  -- terms of the second range lie in block `t`
  have hblock : ∀ k ∈ Finset.Ico C (blockEnd t), ∃ S ⊆ blockPrimes t, constrSeq k = blockBase t * ∏ p ∈ S, p := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hlo : blockBase t ≤ constrSeq k := by
      by_contra hlt
      push Not at hlt
      have := Nat.count_strict_mono (p := (· ∈ seqSet)) (constrSeq_mem k) hlt
      rw [constrSeq, Nat.count_nth_of_infinite seqSet_infinite] at this
      omega
    have hhi : constrSeq k < blockBase (t + 1) := Nat.nth_lt_of_lt_count hk.2
    exact mem_Aset_block (constrSeq_mem k) hlo hhi
  set σ : ℕ → Finset ℕ := fun k => (constrSeq k / blockBase t).primeFactors with hσ
  have hσspec : ∀ k ∈ Finset.Ico C (blockEnd t), σ k ⊆ blockPrimes t ∧ constrSeq k = blockBase t * ∏ p ∈ σ k, p := by
    intro k hk
    obtain ⟨S, hS, hkS⟩ := hblock k hk
    have hSprime : ∀ p ∈ S, p.Prime := fun p hp => blockPrimes_prime t p (hS hp)
    have : σ k = S := by
      simp only [hσ, hkS, Nat.mul_div_cancel_left _ (blockBase_pos t), Nat.primeFactors_prod hSprime]
    rw [this]; exact ⟨hS, hkS⟩
  have hinj : Set.InjOn σ (Finset.Ico C (blockEnd t) : Set ℕ) := by
    intro a ha b hb hab
    have := (hσspec a ha).2
    rw [hab, ← (hσspec b hb).2] at this
    exact constrSeq_strictMono.injective this
  have h2 : ∑ k ∈ Finset.Ico C (blockEnd t), (phiSeq constrSeq k : ℝ) / (constrSeq k : ℝ) ≤
      ∏ p ∈ blockPrimes t, (2 - 1 / (p : ℝ)) := by
    calc _ ≤ ∑ k ∈ Finset.Ico C (blockEnd t), ∏ p ∈ σ k, (1 - 1 / (p : ℝ)) :=
          Finset.sum_le_sum fun k hk =>
            ratio_nseq_le k t (σ k) (hσspec k hk).1 (hσspec k hk).2
      _ = ∑ S ∈ (Finset.Ico C (blockEnd t)).image σ, ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
          (Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, (1 - 1 / (p : ℝ))) hinj).symm
      _ ≤ ∑ S ∈ (blockPrimes t).powerset, ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro S hS
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hS
            exact Finset.mem_powerset.2 (hσspec k hk).1
          · intro S hS _
            refine Finset.prod_nonneg fun p hp => ?_
            have hp' := blockPrimes_prime t p (Finset.mem_powerset.1 hS hp)
            have : (1 : ℝ) / p ≤ 1 := by
              rw [div_le_one (by exact_mod_cast hp'.pos)]; exact_mod_cast hp'.one_le
            linarith
      _ = ∏ p ∈ blockPrimes t, (2 - 1 / (p : ℝ)) := by
          rw [← Finset.prod_one_add]
          refine Finset.prod_congr rfl fun p _ => by ring
  linarith

open Classical in
lemma blockEnd_ge (t : ℕ) : 2 ^ (blockPrimes t).card ≤ blockEnd t := by
  rw [blockEnd, Nat.count_eq_card_filter_range, ← Finset.card_powerset]
  have hinj : Set.InjOn (fun S : Finset ℕ => blockBase t * ∏ p ∈ S, p) ((blockPrimes t).powerset : Set _) := by
    intro S1 h1 S2 h2 h
    have h1' : ∀ p ∈ S1, p.Prime := fun p hp =>
      blockPrimes_prime t p (Finset.mem_powerset.1 (Finset.mem_coe.1 h1) hp)
    have h2' : ∀ p ∈ S2, p.Prime := fun p hp =>
      blockPrimes_prime t p (Finset.mem_powerset.1 (Finset.mem_coe.1 h2) hp)
    have := Nat.eq_of_mul_eq_mul_left (blockBase_pos t) h
    rw [← Nat.primeFactors_prod h1', ← Nat.primeFactors_prod h2', this]
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 ha
  rw [Finset.mem_powerset] at hS
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (block_bounds t S hS).2, ⟨t, S, hS, rfl⟩⟩

lemma blockPrimes_card (t : ℕ) : (t : ℝ) * (blockBase t + 1) ≤ (blockPrimes t).card := by
  have hsum : ∑ p ∈ blockPrimes t, 1 / (p : ℝ) ≤ ∑ p ∈ blockPrimes t, 1 / ((blockBase t : ℝ) + 1) :=
    Finset.sum_le_sum fun p hp => by
      have : blockBase t + 1 ≤ p := blockPrimes_gt t p hp
      have : (blockBase t : ℝ) + 1 ≤ p := by exact_mod_cast this
      exact one_div_le_one_div_of_le (by positivity) this
  have := (blockPrimes_sum t).trans hsum
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity)] at this
  exact this

lemma le_Ps_card (t : ℕ) : t ≤ (blockPrimes t).card := by
  have h := blockPrimes_card t
  have : (t : ℝ) ≤ (blockPrimes t).card := by
    have : (0 : ℝ) ≤ blockBase t := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast this

lemma phiAvg_blockEnd_le (t : ℕ) (ht : 1 ≤ t) : phiAvg constrSeq (blockEnd t) ≤ 3 / t := by
  set c := (blockPrimes t).card
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hRt : (0 : ℝ) < blockBase t := by exact_mod_cast blockBase_pos t
  have hc : (t : ℝ) * (blockBase t + 1) ≤ c := blockPrimes_card t
  have hpow : (c : ℝ) < 2 ^ c := by exact_mod_cast Nat.lt_two_pow_self
  have hN : (2 : ℝ) ^ c ≤ blockEnd t := by exact_mod_cast blockEnd_ge t
  have hpos : (0 : ℝ) < 2 ^ c := by positivity
  -- the product term
  have hprod : (∏ p ∈ blockPrimes t, (2 - 1 / (p : ℝ))) / 2 ^ c ≤ 2 / t := by
    have e1 : (∏ p ∈ blockPrimes t, (2 - 1 / (p : ℝ))) / 2 ^ c = ∏ p ∈ blockPrimes t, (1 - 1 / (2 * (p : ℝ))) := by
      rw [show (2 : ℝ) ^ c = ∏ _p ∈ blockPrimes t, (2 : ℝ) by simp [c], ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (blockPrimes_prime t p hp).ne_zero
      field_simp
    rw [e1]
    have e2 : ∏ p ∈ blockPrimes t, (1 - 1 / (2 * (p : ℝ))) ≤ ∏ p ∈ blockPrimes t, Real.exp (-(1 / (2 * (p : ℝ)))) :=
      Finset.prod_le_prod₀ (fun p hp => by
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (blockPrimes_prime t p hp).one_le
        have : 1 / (2 * (p : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith) (fun p _ => by linarith [Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))])
    rw [← Real.exp_sum] at e2
    have e3 : ∑ p ∈ blockPrimes t, -(1 / (2 * (p : ℝ))) ≤ -(t / 2) := by
      have := blockPrimes_sum t
      have : ∑ p ∈ blockPrimes t, -(1 / (2 * (p : ℝ))) = -(∑ p ∈ blockPrimes t, 1 / (p : ℝ)) / 2 := by
        rw [Finset.sum_neg_distrib, neg_div, Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun p _ => ?_; field_simp
      rw [this]; linarith
    have e4 : Real.exp (-(t / 2 : ℝ)) ≤ 2 / t := by
      have h := Real.add_one_le_exp ((t : ℝ) / 2)
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), div_mul_eq_mul_div,
        le_div_iff₀ htR]
      nlinarith
    exact e2.trans ((Real.exp_le_exp.2 e3).trans e4)
  have hsum := sum_ratio_le t
  have hNpos : (0 : ℝ) < blockEnd t := lt_of_lt_of_le hpos hN
  unfold phiAvg
  rw [div_le_iff₀ hNpos]
  -- `blockBase t / 2^c ≤ 1 / t`
  have hR1 : (blockBase t : ℝ) ≤ 2 ^ c / t := by
    rw [le_div_iff₀ htR]; nlinarith
  have hP := hprod
  rw [div_le_iff₀ hpos] at hP
  calc _ ≤ (blockBase t : ℝ) + ∏ p ∈ blockPrimes t, (2 - 1 / (p : ℝ)) := hsum
    _ ≤ 2 ^ c / t + 2 / t * 2 ^ c := by linarith
    _ = 3 / t * 2 ^ c := by ring
    _ ≤ 3 / t * blockEnd t := by gcongr

lemma phiAvg_nonneg (n : ℕ → ℕ) (N : ℕ) : 0 ≤ phiAvg n N :=
  div_nonneg (Finset.sum_nonneg fun k _ => ratio_nonneg n k) (Nat.cast_nonneg _)

lemma phiAvg_le_one (n : ℕ → ℕ) (N : ℕ) : phiAvg n N ≤ 1 := by
  unfold phiAvg
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    calc _ ≤ ∑ k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun k _ => ratio_le_one n k
      _ = N := by simp

/--
The study of $\phi_A$ was introduced by Cassels [Ca50b], who proved that there exist sequences
such that
$$
\liminf_{N\to \infty}\frac{1}{N}\sum_{k\leq N}\frac{\phi_A(k)}{n_k}=0.
$$
-/
theorem erdos_1000.variants.liminf_eq_zero :
    ∃ n : ℕ → ℕ, StrictMono n ∧ 0 < n 0 ∧
      atTop.liminf (phiAvg n) = 0 := by
  refine ⟨constrSeq, constrSeq_strictMono, seqSet_pos (constrSeq_mem 0), le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    refine liminf_le_of_frequently_le ?_ (isBoundedUnder_of ⟨0, fun N => phiAvg_nonneg _ N⟩)
    rw [frequently_atTop]
    intro a
    obtain ⟨t, ht⟩ := exists_nat_gt (max (a : ℝ) (3 / ε))
    have ht1 : (a : ℝ) < t := lt_of_le_of_lt (le_max_left _ _) ht
    have ht2 : 3 / ε < t := lt_of_le_of_lt (le_max_right _ _) ht
    have htpos : (0 : ℝ) < t := lt_of_le_of_lt (by positivity) ht2
    have ht1' : 1 ≤ t := by exact_mod_cast (show (0 : ℝ) < t from htpos)
    refine ⟨blockEnd t, ?_, (phiAvg_blockEnd_le t ht1').trans ?_⟩
    · have h1 : a < t := by exact_mod_cast ht1
      have h2 : t < 2 ^ (blockPrimes t).card := by
        have hc : t ≤ (blockPrimes t).card := le_Ps_card t
        exact lt_of_le_of_lt hc Nat.lt_two_pow_self
      have := blockEnd_ge t
      omega
    · rw [div_le_iff₀ htpos]
      rw [div_lt_iff₀ hε] at ht2
      linarith
  · exact le_liminf_of_le (isBoundedUnder_of ⟨1, fun N => phiAvg_le_one _ N⟩).isCoboundedUnder_flip
      (Eventually.of_forall fun N => phiAvg_nonneg _ N)

end Erdos1000
