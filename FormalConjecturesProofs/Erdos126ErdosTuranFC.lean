module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Erdős Problem 126: the Erdős–Turán bounds `log n ≪ f(n) ≪ n / log n`

Formal Conjectures `FormalConjectures/ErdosProblems/126.lean` @ `5df6107b116f`,
theorem `Erdos126.erdos_126.variants.IsBigO`. The definition and the statement are copied
verbatim (the `@[category ...]` attributes and the `FormalConjecturesUtil` import are dropped,
as everywhere in this repository).

* Lower bound. Every positive element `a` of `A` gets a binary code indexed by the primes of
  `∏_{a ≠ b} (a + b)`: at an odd prime `p` the bit says which half of `ℤ/p` holds the `p`-free part
  of `a`, at `p = 2` which half of `ℤ/4` holds the odd part. If two positive elements had the same
  code, every prime power would cancel too little in `a + b`, so `a + b ∣ 2a` and `a + b ∣ 2b`,
  forcing `a = b`. Hence `|A| ≤ 2^ω + 1` and `f n ≥ log₂ (n - 1)`.
  This prime-code block (namespace `Erdos126ErdosTuranFC.PrimeCode`) is adapted from the
  Apache-2.0 repository `tadamcz/erdos126` @ `2516785f`
  (`Erdos126/Resolutions/Erdos126_104usd_15h.lean`, namespace `Erdos126PrimeCode`;
  Copyright 2026 Tom Adamczewski / Epoch AI, Lean proof written by GPT-6 Astra), ported to
  Lean v4.35.0.
* Upper bound. `A = {1, …, n}` has every pair sum `≤ 2n`, so `f n ≤ π(2n)`, and Mathlib's
  Chebyshev bound `Chebyshev.eventually_primeCounting_le` gives `π(2n) ≪ n / log n`.

Reference: [ErTu34] Erdős, Paul and Turán, Paul, *On a Problem in the Elementary Theory of
Numbers*. Amer. Math. Monthly (1934), 608-611.
-/

@[expose] public section

open Filter

namespace Erdos126

def IsMaximalAddFactorsCard (f : ℕ → ℕ) : Prop := ∀ n,
    IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)

end Erdos126

namespace Erdos126ErdosTuranFC

namespace PrimeCode

/-- The bit determined by the leading unit at `p`.  At two the modulus is four. -/
def primeColor (p a : ℕ) : Bool :=
  if p = 2 then decide (2 * (ordCompl[p] a % 4) < 4)
  else decide (2 * (ordCompl[p] a % p) < p)

/-- Opposite nonzero residues, neither at the midpoint, lie in different halves. -/
lemma half_colors_ne {m x y : ℕ} (hx : ¬ m ∣ x)
    (hmid : 2 * (x % m) ≠ m) (hxy : m ∣ x + y) :
    decide (2 * (x % m) < m) ≠ decide (2 * (y % m) < m) := by
  have hsum : x % m + y % m = m := by
    have h := Nat.add_mod_add_of_le_add_mod
      (Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hxy hx)
    rw [Nat.mod_eq_zero_of_dvd hxy, zero_add] at h
    exact h.symm
  intro h
  have hiff := decide_eq_decide.mp h
  by_cases hxlt : 2 * (x % m) < m
  · have hylt := hiff.mp hxlt
    omega
  · have hynlt : ¬ 2 * (y % m) < m := fun hy => hxlt (hiff.mpr hy)
    omega

/-- If the sum has higher `p`-valuation than one summand, both summands have
exactly the same `p`-valuation. -/
lemma factorization_eq_of_lt_sum {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.factorization p < (a + b).factorization p) :
    a.factorization p = b.factorization p := by
  have hsum0 : a + b ≠ 0 := by omega
  have hs : p ^ (a.factorization p + 1) ∣ a + b :=
    (hp.pow_dvd_iff_le_factorization hsum0).mpr h
  have ha0 : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
  have hb0 : p ^ a.factorization p ∣ b :=
    (Nat.dvd_add_iff_right ha0).mpr
      ((pow_dvd_pow p (by omega : a.factorization p ≤ a.factorization p + 1)).trans hs)
  have hle : a.factorization p ≤ b.factorization p :=
    (hp.pow_dvd_iff_le_factorization hb).mp hb0
  have hnle : ¬ a.factorization p + 1 ≤ b.factorization p := by
    intro hle'
    have hb1 : p ^ (a.factorization p + 1) ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb).mpr hle'
    have ha1 : p ^ (a.factorization p + 1) ∣ a :=
      (Nat.dvd_add_iff_left hb1).mpr hs
    have := (hp.pow_dvd_iff_le_factorization ha).mp ha1
    omega
  omega

/-- Cancel the common maximal prime power in a sum. -/
lemma pow_dvd_unit_sum {p a b k : ℕ} (hp : p.Prime)
    (hab : a.factorization p = b.factorization p)
    (h : p ^ (a.factorization p + k) ∣ a + b) :
    p ^ k ∣ ordCompl[p] a + ordCompl[p] b := by
  have hsum : a + b = p ^ a.factorization p * (ordCompl[p] a + ordCompl[p] b) := by
    calc
      a + b = p ^ a.factorization p * ordCompl[p] a +
          p ^ b.factorization p * ordCompl[p] b := by
        rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]
      _ = p ^ a.factorization p * (ordCompl[p] a + ordCompl[p] b) := by
        rw [← hab, mul_add]
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos)
  rw [← pow_add, ← hsum]
  exact h

/-- Equal bits prevent the valuation of a sum from exceeding that of `2 * a`. -/
lemma factorization_sum_le_of_color_eq {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : primeColor p a = primeColor p b) :
    (a + b).factorization p ≤ (2 * a).factorization p := by
  by_contra hle
  have hlt : (2 * a).factorization p < (a + b).factorization p := by omega
  have hfa : (2 * a).factorization p = (2 : ℕ).factorization p + a.factorization p := by
    rw [Nat.factorization_mul (by decide) ha, Finsupp.add_apply]
  have hva : a.factorization p < (a + b).factorization p := by omega
  have hab := factorization_eq_of_lt_sum hp ha hb hva
  have hsum0 : a + b ≠ 0 := by omega
  by_cases hp2 : p = 2
  · subst p
    have htwo : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
    have hd : 2 ^ (a.factorization 2 + 2) ∣ a + b :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hsum0).mpr (by omega)
    have h4 : 4 ∣ ordCompl[2] a + ordCompl[2] b := by
      simpa using pow_dvd_unit_sum Nat.prime_two hab hd
    have hn2 : ¬ 2 ∣ ordCompl[2] a := Nat.not_dvd_ordCompl Nat.prime_two ha
    have hn4 : ¬ 4 ∣ ordCompl[2] a := fun h => hn2 ((by decide : 2 ∣ 4).trans h)
    have hmid : 2 * (ordCompl[2] a % 4) ≠ 4 := by
      have hmod2 : ordCompl[2] a % 2 ≠ 0 := fun h => hn2 (Nat.dvd_of_mod_eq_zero h)
      have hmod4 := Nat.mod_mod_of_dvd (ordCompl[2] a) (by decide : 2 ∣ 4)
      omega
    exact half_colors_ne hn4 hmid h4 (by simpa [primeColor] using hc)
  · have hd : p ^ (a.factorization p + 1) ∣ a + b :=
      (hp.pow_dvd_iff_le_factorization hsum0).mpr hva
    have hunit : p ∣ ordCompl[p] a + ordCompl[p] b := by
      simpa using pow_dvd_unit_sum hp hab hd
    have hmid : 2 * (ordCompl[p] a % p) ≠ p := by
      have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
      omega
    exact half_colors_ne (Nat.not_dvd_ordCompl hp ha) hmid hunit
      (by simpa [primeColor, hp2] using hc)

/-- Agreement at every prime dividing the sum forces the sum to divide `2 * a`. -/
lemma sum_dvd_twice_of_colors_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ∀ p : ℕ, p.Prime → p ∣ a + b → primeColor p a = primeColor p b) :
    a + b ∣ 2 * a := by
  apply (Nat.factorization_prime_le_iff_dvd (by omega) (by omega)).mp
  intro p hp
  by_cases hd : p ∣ a + b
  · exact factorization_sum_le_of_color_eq hp ha hb (hc p hp hd)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

/-- Two positive vertices agreeing at all prime divisors of their sum are equal. -/
lemma eq_of_colors_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ∀ p : ℕ, p.Prime → p ∣ a + b → primeColor p a = primeColor p b) :
    a = b := by
  have h₁ := Nat.le_of_dvd (by omega : 0 < 2 * a)
    (sum_dvd_twice_of_colors_eq ha hb hc)
  have h₂ := Nat.le_of_dvd (by omega : 0 < 2 * b)
    (sum_dvd_twice_of_colors_eq hb ha (fun p hp hd =>
      (hc p hp (by simpa [Nat.add_comm] using hd)).symm))
  omega

/-- The product over ordered pairs of distinct vertices, as in the conjecture. -/
def sumProduct (A : Finset ℕ) : ℕ :=
  ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)

lemma sumProduct_ne_zero (A : Finset ℕ) : sumProduct A ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨a, b⟩ hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  dsimp
  omega

/-- Each prime divisor of a pair sum occurs among the indexing primes. -/
lemma prime_mem_sumProduct {A : Finset ℕ} {a b p : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hp : p.Prime) (hd : p ∣ a + b) :
    p ∈ (sumProduct A).primeFactors := by
  apply hp.mem_primeFactors _ (sumProduct_ne_zero A)
  exact hd.trans (Finset.dvd_prod_of_mem (fun q : ℕ × ℕ => q.1 + q.2)
    (show (a, b) ∈ A.offDiag from Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩))

/-- The binary code of a vertex, with coordinates indexed by a finite prime set. -/
def code (S : Finset ℕ) (a : ℕ) : S → Bool :=
  fun p => primeColor p a

/-- On the positive vertices, the code using the primes of the pair-sum product
is injective. -/
theorem code_injective (A : Finset ℕ) :
    Function.Injective (fun a : A.erase 0 => code (sumProduct A).primeFactors a) := by
  intro a b hcode
  apply Subtype.ext
  by_contra hne
  apply hne
  have ha := Finset.mem_erase.mp a.property
  have hb := Finset.mem_erase.mp b.property
  apply eq_of_colors_eq ha.1 hb.1
  intro p hp hd
  have hpS := prime_mem_sumProduct ha.2 hb.2 hne hp hd
  exact congrFun hcode ⟨p, hpS⟩

/-- The positive vertices fit into the space of binary codes. -/
theorem card_erase_zero_le (A : Finset ℕ) :
    (A.erase 0).card ≤ 2 ^ (sumProduct A).primeFactors.card := by
  have h := Fintype.card_le_of_injective
    (fun a : A.erase 0 => code (sumProduct A).primeFactors a) (code_injective A)
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using h

/-- Erdős–Turán-type exponential bound: `|A| ≤ 2 ^ ω(∏_{a ≠ b} (a + b)) + 1`. -/
theorem card_le_two_pow_primeFactors_card_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1 := by
  have h := card_erase_zero_le A
  change (A.erase 0).card ≤ 2 ^ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card at h
  by_cases hzero : 0 ∈ A
  · have hcard := Finset.card_erase_add_one hzero
    omega
  · rw [Finset.erase_eq_of_notMem hzero] at h
    omega

end PrimeCode

open Erdos126

/-- Every `n`-element set has at least `log₂ (n - 1)` primes in its pair-sum product. -/
theorem log_le_factorCount (n : ℕ) (A : Finset ℕ) (hA : A.card = n) :
    Nat.log 2 (n - 1) ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card := by
  have h := PrimeCode.card_le_two_pow_primeFactors_card_add_one A
  set k := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card
  rcases Nat.eq_zero_or_pos (n - 1) with h0 | hpos
  · rw [h0]; simp
  have hle : 2 ^ Nat.log 2 (n - 1) ≤ 2 ^ k :=
    (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle

/-- Lower bound for `f`. -/
theorem log_le_f {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) (n : ℕ) :
    Nat.log 2 (n - 1) ≤ f n :=
  (hf n).2 (fun A hA => log_le_factorCount n A hA)

/-- All prime factors of the pair-sum product of `{1, …, n}` are at most `2n`. -/
theorem primeFactors_Icc_subset (n : ℕ) :
    (∏ ⟨a, b⟩ ∈ (Finset.Icc 1 n).offDiag, (a + b)).primeFactors ⊆
      (Finset.range (2 * n + 1)).filter Nat.Prime := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨⟨a, b⟩, hab, hpab⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hdvd
  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
  rw [Finset.mem_Icc] at ha hb
  have hpos : 0 < a + b := by omega
  have := Nat.le_of_dvd hpos hpab
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hpp⟩

/-- Upper bound for `f` by the prime counting function. -/
theorem f_le_primeCounting {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) (n : ℕ) :
    f n ≤ Nat.primeCounting (2 * n) := by
  have h1 := (hf n).1 (Finset.Icc 1 n) (by simp)
  have h2 := Finset.card_le_card (primeFactors_Icc_subset n)
  have h3 : ((Finset.range (2 * n + 1)).filter Nat.Prime).card = Nat.primeCounting (2 * n) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  omega

end Erdos126ErdosTuranFC

namespace Erdos126

open Erdos126ErdosTuranFC

/--
Erdős and Turán proved [ErTu34] in their first joint paper that
$$
  \log n \ll f(n) \ll \frac{n}{\log n}
$$

[ErTu34] Erdős, Paul and Turan, Paul, _On a Problem in the Elementary Theory of Numbers_. Amer. Math. Monthly (1934), 608-611.
-/
theorem erdos_126.variants.IsBigO
    (f : ℕ → ℕ)
    (hf : IsMaximalAddFactorsCard f) :
    ((fun (n : ℕ) => Real.log n) =O[atTop] fun (n : ℕ) => (f n : ℝ)) ∧
      (fun (n : ℕ) => (f n : ℝ)) =O[atTop] fun (n : ℕ) => n / Real.log n := by
  constructor
  · -- `log n ≤ 3 log 2 · f n` for `n ≥ 3`.
    refine Asymptotics.IsBigO.of_bound (3 * Real.log 2) ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    set L := Nat.log 2 (n - 1)
    have hL : L ≤ f n := log_le_f hf n
    have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hlt : n - 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hn2 : n ≤ 2 ^ (L + 2) := by rw [pow_succ]; omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : Real.log n ≤ (L + 2 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hn2)
    have hLf : (L : ℝ) ≤ f n := by exact_mod_cast hL
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
    push_cast at hlogn
    nlinarith
  · -- `f n ≤ π (2n) ≤ (log 4 + 1) · 2n / log (2n) ≤ 2 (log 4 + 1) · n / log n`.
    have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
    have hcheb' : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting ⌊((2 * n : ℕ) : ℝ)⌋₊ : ℝ) ≤
        (Real.log 4 + 1) * ((2 * n : ℕ) : ℝ) / Real.log ((2 * n : ℕ) : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).eventually hcheb
    refine Asymptotics.IsBigO.of_bound (2 * (Real.log 4 + 1)) ?_
    filter_upwards [hcheb', eventually_ge_atTop 2] with n hn hn2
    rw [Nat.floor_natCast] at hn
    have hfle : (f n : ℝ) ≤ Nat.primeCounting (2 * n) := by
      exact_mod_cast f_le_primeCounting hf n
    have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hlogle : Real.log n ≤ Real.log ((2 * n : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith [(by exact_mod_cast hn2 : (2:ℝ) ≤ n)])
    have hlog4 : 0 < Real.log 4 + 1 := by positivity
    have hstep : (Real.log 4 + 1) * ((2 * n : ℕ) : ℝ) / Real.log ((2 * n : ℕ) : ℝ) ≤
        2 * (Real.log 4 + 1) * (n / Real.log n) := by
      rw [div_le_iff₀ (hlogpos.trans_le hlogle)]
      push_cast
      rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hlogpos]
      have h0 : 0 ≤ (Real.log 4 + 1) * (2 * n) := by positivity
      have hl : Real.log n ≤ Real.log (2 * (n : ℝ)) := by exact_mod_cast hlogle
      nlinarith [mul_le_mul_of_nonneg_left hl h0]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
end Erdos126
