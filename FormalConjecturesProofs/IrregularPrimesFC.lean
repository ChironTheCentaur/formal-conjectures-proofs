module

public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Infinitely many irregular primes (FC-P42)

Upstream: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/Wikipedia/RegularPrimes.lean`, theorem `infinitude_of_irregularprimes`.

Upstream defines regularity through the class group of `ℚ(ζ_p)`. This module proves, with no
hypotheses, **Jensen's theorem in Bernoulli form** (`IrregularPrimesFC.bernoulliIrregularPrimes_infinite`):
infinitely many primes `p` divide the numerator of some `B_k`, `k` even, `2 ≤ k ≤ p - 3`.
The route is Carlitz's (1954): Voronoi's congruence at modulus `p^s` (from Faulhaber's formula and
von Staudt–Clausen, both in Mathlib) gives Kummer's congruence `B_n / n ≡ B_m / m (mod p)`; then a
prime factor of the numerator of `B_n / n`, with `n` a large multiple of `2 ∏ (q - 1)`, is new.

The class-group statement is then derived from one named Prop,
`RegularPrimes.KummerCriterionMp`: the forward half of upstream's (sorried, "not in Mathlib")
`isRegularPrime_iff_Bernoulli`, i.e. `p ∣ B_k ⇒ p ∣ h(ℚ(ζ_p))`. Its proof needs the analytic class
number formula for `h⁻`, which Mathlib does not have.
-/

set_option autoImplicit false

@[expose] public section

open scoped NumberField
open Finset

namespace IrregularPrimesFC

variable {p : ℕ} [hp : Fact p.Prime]

lemma one_le_p : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le

lemma norm_natCast_eq_zpow (d : ℕ) (hd : d ≠ 0) :
    ‖(d : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p d : ℤ)) := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hd), Padic.valuation_natCast]

lemma norm_ratCast_eq_zpow (q : ℚ) (hq : q ≠ 0) :
    ‖(q : ℚ_[p])‖ = (p : ℝ) ^ (-padicValRat p q) := by
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq]; push_cast; rfl

/-- `p * B_i` is `p`-integral (from von Staudt–Clausen). -/
lemma norm_p_mul_bernoulli_le (i : ℕ) : ‖(p : ℚ_[p]) * (bernoulli i : ℚ_[p])‖ ≤ 1 := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | hodd
  · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    have hk : k + k = 2 * k := by ring
    rw [hk]
    have key : (bernoulli (2 * k) : ℚ) = z - ∑ q ∈ range (2 * k + 2) with
        Nat.Prime q ∧ q - 1 ∣ 2 * k, (1 : ℚ) / q := by rw [hz]; ring
    rw [key]
    push_cast
    rw [mul_sub, Finset.mul_sum]
    rw [sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [Padic.padicNormE.mul]
      have h1 : ‖(p : ℚ_[p])‖ ≤ 1 := by rw [Padic.norm_p]; exact inv_le_one_of_one_le₀ one_le_p
      have h2 := Padic.norm_int_le_one (p := p) z
      nlinarith [norm_nonneg (p : ℚ_[p]), norm_nonneg (z : ℚ_[p])]
    · rw [norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
      intro q hq
      simp only [Finset.mem_filter] at hq
      by_cases hqp : q = p
      · subst hqp
        have : (q : ℚ_[q]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
        rw [mul_one_div, div_self this, norm_one]
      · have hcop : p.Coprime q := (Nat.coprime_primes hp.out hq.2.1).mpr (Ne.symm hqp)
        rw [mul_one_div, norm_div, Padic.norm_natCast_eq_one_iff.mpr hcop, div_one, Padic.norm_p]
        exact inv_le_one_of_one_le₀ one_le_p
  · rcases eq_or_ne i 1 with rfl | h1
    · rw [bernoulli_one]; push_cast
      rcases eq_or_ne p 2 with h2 | h2
      · subst h2; norm_num
      · rw [Padic.padicNormE.mul]
        have h2' : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr h2
        have : ‖((-1 / 2 : ℚ) : ℚ_[p])‖ ≤ 1 := by
          rw [show ((-1 / 2 : ℚ) : ℚ_[p]) = -1 / (2 : ℕ) by push_cast; ring, norm_div, norm_neg,
            norm_one, Padic.norm_natCast_eq_one_iff.mpr h2']; norm_num
        have h1 : ‖(p : ℚ_[p])‖ ≤ 1 := by rw [Padic.norm_p]; exact inv_le_one_of_one_le₀ one_le_p
        push_cast at this
        nlinarith [norm_nonneg (p : ℚ_[p]), norm_nonneg ((-1 / 2 : ℚ_[p]))]
    · rw [bernoulli_eq_zero_of_odd hodd (by obtain ⟨j, rfl⟩ := hodd; omega)]; simp


omit hp in
lemma lt_five_pow (d : ℕ) (hd : 3 ≤ d) : d < 5 ^ (d - 2) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [show d + 1 - 2 = (d - 2) + 1 by omega, pow_succ]; omega

omit hp in
lemma padicValNat_le_sub_three (hp5 : 5 ≤ p) {d : ℕ} (hd : 3 ≤ d) :
    padicValNat p d ≤ d - 3 := by
  by_contra h
  push Not at h
  have h1 : p ^ padicValNat p d ≤ d :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h2 : 5 ^ (d - 2) ≤ p ^ padicValNat p d :=
    (Nat.pow_le_pow_left hp5 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := lt_five_pow d hd
  omega

lemma norm_p_le_one : ‖(p : ℚ_[p])‖ ≤ 1 := by
  rw [Padic.norm_p]; exact inv_le_one_of_one_le₀ one_le_p

lemma norm_bernoulli_le (i : ℕ) : ‖(bernoulli i : ℚ_[p])‖ ≤ p := by
  have h := norm_p_mul_bernoulli_le (p := p) i
  rw [Padic.padicNormE.mul, Padic.norm_p] at h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [inv_mul_le_iff₀ hp0, mul_one] at h
  exact h

lemma norm_bernoulli_odd_le (hp2 : p ≠ 2) {i : ℕ} (hi : Odd i) :
    ‖(bernoulli i : ℚ_[p])‖ ≤ 1 := by
  rcases eq_or_ne i 1 with rfl | h1
  · rw [bernoulli_one]
    have h2' : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
    rw [show ((-1 / 2 : ℚ) : ℚ_[p]) = -1 / (2 : ℕ) by push_cast; ring, norm_div, norm_neg,
      norm_one, Padic.norm_natCast_eq_one_iff.mpr h2']; norm_num
  · rw [bernoulli_eq_zero_of_odd hi (by obtain ⟨j, rfl⟩ := hi; omega)]; simp

lemma norm_pow_p (k : ℕ) : ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-(k : ℤ)) := Padic.norm_p_pow k

/-- One Faulhaber term is divisible by `p^(2s)`. -/
lemma norm_faulhaber_term_le (hp5 : 5 ≤ p) {s n i : ℕ} (hs : 1 ≤ s) (hn : Even n) (hi : i < n) :
    ‖(bernoulli i : ℚ_[p]) * (n.choose i : ℚ_[p]) * ((p : ℚ_[p]) ^ s) ^ (n + 1 - i) /
      ((n + 1 - i : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(2 * s : ℤ)) := by
  set d := n + 1 - i with hd
  have hd0 : d ≠ 0 := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hC : ‖(n.choose i : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) (n.choose i : ℤ)
  rw [norm_div, norm_mul, norm_mul, ← pow_mul, norm_pow_p, norm_natCast_eq_zpow d hd0,
    div_eq_mul_inv, ← zpow_neg, neg_neg]
  have hv := padicValNat p d
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · -- d = 2, so i = n - 1 is odd
    have hd2 : d = 2 := by omega
    have hodd : Odd i := by
      obtain ⟨j, hj⟩ := hn; exact ⟨j - 1, by omega⟩
    have hB := norm_bernoulli_odd_le (p := p) (by omega) hodd
    have hv0 : padicValNat p d = 0 := by
      rw [hd2]; exact padicValNat.eq_zero_of_not_dvd (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega)
    rw [hv0, hd2]
    simp only [Nat.cast_zero, zpow_zero, mul_one]
    have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (-((s * 2 : ℕ) : ℤ)) := by positivity
    calc ‖(bernoulli i : ℚ_[p])‖ * ‖(n.choose i : ℚ_[p])‖ * (p : ℝ) ^ (-((s * 2 : ℕ) : ℤ))
        ≤ 1 * 1 * (p : ℝ) ^ (-((s * 2 : ℕ) : ℤ)) := by gcongr
      _ = (p : ℝ) ^ (-(2 * s : ℤ)) := by push_cast; ring_nf
  · have hB := norm_bernoulli_le (p := p) i
    have hv := padicValNat_le_sub_three hp5 h3
    calc ‖(bernoulli i : ℚ_[p])‖ * ‖(n.choose i : ℚ_[p])‖ * (p : ℝ) ^ (-((s * d : ℕ) : ℤ)) *
          (p : ℝ) ^ ((padicValNat p d : ℕ) : ℤ)
        ≤ (p : ℝ) * 1 * (p : ℝ) ^ (-((s * d : ℕ) : ℤ)) * (p : ℝ) ^ ((padicValNat p d : ℕ) : ℤ) := by
          gcongr
      _ = (p : ℝ) ^ (1 - ((s * d : ℕ) : ℤ) + ((padicValNat p d : ℕ) : ℤ)) := by
          rw [zpow_add₀ hp0.ne', zpow_sub₀ hp0.ne', zpow_one, zpow_neg]; ring
      _ ≤ (p : ℝ) ^ (-(2 * s : ℤ)) := by
          apply zpow_le_zpow_right₀ one_le_p
          have h1 : ((padicValNat p d : ℕ) : ℤ) ≤ (d : ℤ) - 3 := by omega
          have h2 : ((s * d : ℕ) : ℤ) = (s : ℤ) * d := by push_cast; ring
          rw [h2]
          nlinarith

/-- Faulhaber at `N = p^s`: `∑_{k<N} k^n ≡ N B_n (mod p^(2s))`. -/
lemma norm_faulhaber_sub_le (hp5 : 5 ≤ p) {s n : ℕ} (hs : 1 ≤ s) (hn : Even n) :
    ‖(((∑ k ∈ range (p ^ s), (k : ℚ) ^ n : ℚ)) : ℚ_[p]) - (p : ℚ_[p]) ^ s * bernoulli n‖
      ≤ (p : ℝ) ^ (-(2 * s : ℤ)) := by
  rw [sum_range_pow, sum_range_succ]
  push_cast
  have hlast : (bernoulli n : ℚ_[p]) * (((n + 1).choose n : ℕ) : ℚ_[p]) *
      ((p : ℚ_[p]) ^ s) ^ (n + 1 - n) / ((n : ℚ_[p]) + 1) = (p : ℚ_[p]) ^ s * bernoulli n := by
    rw [Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, pow_one]
    have : (n : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast; field_simp
  rw [hlast, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro i hi
  rw [mem_range] at hi
  have hrw : (bernoulli i : ℚ_[p]) * (((n + 1).choose i : ℕ) : ℚ_[p]) *
      ((p : ℚ_[p]) ^ s) ^ (n + 1 - i) / ((n : ℚ_[p]) + 1) =
      (bernoulli i : ℚ_[p]) * (n.choose i : ℚ_[p]) * ((p : ℚ_[p]) ^ s) ^ (n + 1 - i) /
      ((n + 1 - i : ℕ) : ℚ_[p]) := by
    have hc := Nat.choose_mul_succ_eq n i
    have hc' : ((n.choose i : ℕ) : ℚ_[p]) * ((n : ℚ_[p]) + 1) =
        (((n + 1).choose i : ℕ) : ℚ_[p]) * ((n + 1 - i : ℕ) : ℚ_[p]) := by exact_mod_cast hc
    have h1 : (n : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : ((n + 1 - i : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (show n + 1 - i ≠ 0 by omega)
    rw [div_eq_div_iff h1 h2]
    linear_combination (-((bernoulli i : ℚ_[p]) * ((p : ℚ_[p]) ^ s) ^ (n + 1 - i))) * hc'
  have := norm_faulhaber_term_le (p := p) hp5 hs hn hi
  convert this using 2


lemma sum_mul_mod_perm (N a : ℕ) (ha : a.Coprime N) (f : ℕ → ℤ) :
    ∑ j ∈ range N, f (a * j % N) = ∑ j ∈ range N, f j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hinj : Set.InjOn (fun j => a * j % N) (range N : Set ℕ) := by
    intro j hj k hk hjk
    simp only [coe_range, Set.mem_Iio] at hj hk
    have h1 : a * j ≡ a * k [MOD N] := hjk
    have h2 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact ha) h1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at h2
  have himg : (range N).image (fun j => a * j % N) = range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨j, _, rfl⟩ := hx
      exact Nat.mod_lt _ hN
    · rw [card_image_of_injOn hinj]
  rw [← sum_image (f := f) (fun x hx y hy h => hinj hx hy h), himg]

lemma pow_add_expand (n : ℕ) (x y : ℤ) :
    ∃ k : ℤ, (x + y) ^ n = x ^ n + n * x ^ (n - 1) * y + k * y ^ 2 := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (Polynomial.X ^ n : Polynomial ℤ) x y
  refine ⟨k, ?_⟩
  simpa [Polynomial.derivative_X_pow] using hk

/-- The Voronoi identity, over `ℤ`. -/
lemma voronoi_int (N a n : ℕ) (ha : a.Coprime N) :
    ∃ X : ℤ, (a : ℤ) ^ n * (∑ j ∈ range N, (j : ℤ) ^ n) - ∑ j ∈ range N, (j : ℤ) ^ n =
      n * N * (∑ j ∈ range N, ((a * j / N : ℕ) : ℤ) * ((a * j % N : ℕ) : ℤ) ^ (n - 1)) +
      (N : ℤ) ^ 2 * X := by
  have hexp : ∀ j, ∃ k : ℤ, ((a * j : ℕ) : ℤ) ^ n = ((a * j % N : ℕ) : ℤ) ^ n +
      n * ((a * j % N : ℕ) : ℤ) ^ (n - 1) * (N * ((a * j / N : ℕ) : ℤ)) +
      k * (N * ((a * j / N : ℕ) : ℤ)) ^ 2 := by
    intro j
    obtain ⟨k, hk⟩ := pow_add_expand n ((a * j % N : ℕ) : ℤ) (N * ((a * j / N : ℕ) : ℤ))
    refine ⟨k, ?_⟩
    rw [← hk]
    congr 1
    have := Nat.mod_add_div (a * j) N
    exact_mod_cast this.symm
  choose k hk using hexp
  refine ⟨∑ j ∈ range N, k j * ((a * j / N : ℕ) : ℤ) ^ 2, ?_⟩
  have hperm := sum_mul_mod_perm N a ha (fun x => (x : ℤ) ^ n)
  have hsum : (a : ℤ) ^ n * (∑ j ∈ range N, (j : ℤ) ^ n) = ∑ j ∈ range N, ((a * j : ℕ) : ℤ) ^ n := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
  rw [hsum, sum_congr rfl fun j _ => hk j, ← hperm, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring


/-- The Voronoi sum `T = ∑_{j < p^s} ⌊a j / p^s⌋ (a j mod p^s)^(n-1)`. -/
noncomputable def vT (p a s n : ℕ) : ℤ :=
  ∑ j ∈ range (p ^ s), ((a * j / p ^ s : ℕ) : ℤ) * ((a * j % p ^ s : ℕ) : ℤ) ^ (n - 1)

/-- **Voronoi's congruence**: `(a^n - 1) B_n / n ≡ T (mod p)`. -/
lemma norm_voronoi_le (hp5 : 5 ≤ p) {s n : ℕ} (hs : 1 ≤ s) (hn : Even n) (hn0 : n ≠ 0)
    (hv : padicValNat p n < s) {a : ℕ} (ha : a.Coprime p) :
    ‖((a : ℚ_[p]) ^ n - 1) * (bernoulli n : ℚ_[p]) / (n : ℚ_[p]) - (vT p a s n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨X, hX⟩ := voronoi_int (p ^ s) a n (Nat.Coprime.pow_right s ha)
  have hF := norm_faulhaber_sub_le (p := p) hp5 hs hn
  set N : ℚ_[p] := (p : ℚ_[p]) ^ s with hN
  set S : ℚ_[p] := (((∑ k ∈ range (p ^ s), (k : ℚ) ^ n : ℚ)) : ℚ_[p]) with hS
  set B : ℚ_[p] := (bernoulli n : ℚ_[p])
  set T : ℚ_[p] := (vT p a s n : ℚ_[p]) with hT
  set R : ℚ_[p] := S - N * B with hR
  clear_value R B T S N
  have hX' : ((a : ℚ_[p]) ^ n - 1) * S = n * N * T + N ^ 2 * (X : ℚ_[p]) := by
    have := congrArg (fun z : ℤ => (z : ℚ_[p])) hX
    rw [hS, hT, hN, vT]; push_cast at this ⊢
    linear_combination this
  have hN0 : N ≠ 0 := by rw [hN]; exact pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hn0' : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn0
  have key : ((a : ℚ_[p]) ^ n - 1) * B / n - T =
      N * X / n - ((a : ℚ_[p]) ^ n - 1) * R / (n * N) := by
    rw [hR]
    field_simp
    linear_combination hX'
  rw [key]
  have hnn : ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := norm_natCast_eq_zpow n hn0
  have hNn : ‖N‖ = (p : ℝ) ^ (-(s : ℤ)) := by rw [hN]; exact norm_pow_p s
  have hX1 : ‖(X : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one X
  have ha1 : ‖(a : ℚ_[p]) ^ n - 1‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := p) ((a : ℤ) ^ n - 1); push_cast at this; exact this
  have hexp : (p : ℝ) ^ (-(s : ℤ)) / (p : ℝ) ^ (-(padicValNat p n : ℤ)) ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rw [← zpow_sub₀ hp0.ne']
    exact zpow_le_zpow_right₀ one_le_p (by omega)
  have hpos1 : (0 : ℝ) < (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by positivity
  rw [sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [norm_div, norm_mul, hnn, hNn]
    calc (p : ℝ) ^ (-(s : ℤ)) * ‖(X : ℚ_[p])‖ / (p : ℝ) ^ (-(padicValNat p n : ℤ))
        ≤ (p : ℝ) ^ (-(s : ℤ)) * 1 / (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by gcongr
      _ ≤ _ := by rw [mul_one]; exact hexp
  · rw [norm_neg, norm_div, norm_mul, norm_mul, hnn, hNn]
    have hF' : ‖R‖ ≤ (p : ℝ) ^ (-(2 * s : ℤ)) := hF
    calc ‖(a : ℚ_[p]) ^ n - 1‖ * ‖R‖ / ((p : ℝ) ^ (-(padicValNat p n : ℤ)) * (p : ℝ) ^ (-(s : ℤ)))
        ≤ 1 * (p : ℝ) ^ (-(2 * s : ℤ)) /
          ((p : ℝ) ^ (-(padicValNat p n : ℤ)) * (p : ℝ) ^ (-(s : ℤ))) := by gcongr
      _ = (p : ℝ) ^ (-(s : ℤ)) / (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
        rw [one_mul, div_mul_eq_div_div_swap, ← zpow_sub₀ hp0.ne']
        congr 2; ring
      _ ≤ _ := hexp


lemma norm_sub_le_max (x y : ℚ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact Padic.nonarchimedean _ _

lemma norm_le_inv_of_lt_one {x : ℚ_[p]} (h : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
  rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one]; simpa using h

omit hp in
lemma zmod_pow_eq_pow (x : ZMod p) [Fact p.Prime] {e f : ℕ} (he : 1 ≤ e) (hf : 1 ≤ f)
    (h : e ≡ f [MOD p - 1]) : x ^ e = x ^ f := by
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by omega), zero_pow (by omega)]
  · have h1 := ZMod.pow_card_sub_one_eq_one hx
    rw [pow_eq_pow_mod e h1, pow_eq_pow_mod f h1, h]

lemma dvd_vT_sub {a s n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (h : n ≡ m [MOD p - 1]) :
    (p : ℤ) ∣ vT p a s n - vT p a s m := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, vT, vT]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  congr 1
  apply zmod_pow_eq_pow _ (by omega) (by omega)
  exact Nat.ModEq.add_right_cancel' 1 (by rwa [Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel (by omega)])

/-- **Kummer's congruence mod `p`**, in the form needed: if `p ∣ B_n / n` with `p - 1 ∤ n`,
then `p` divides the numerator of `B_m`, `m = n mod (p - 1)`. -/
theorem dvd_num_bernoulli_mod (hp5 : 5 ≤ p) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hpn : ¬ (p - 1) ∣ n) (hdiv : ‖((bernoulli n / n : ℚ) : ℚ_[p])‖ < 1) :
    (p : ℤ) ∣ (bernoulli (n % (p - 1))).num := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  set m := n % (p - 1) with hm
  have hm0 : m ≠ 0 := fun h => hpn (Nat.dvd_of_mod_eq_zero h)
  have hmlt : m < p - 1 := Nat.mod_lt _ (by omega)
  have hev : Even (p - 1) := hp.out.even_sub_one (by omega)
  have hmev : Even m := by
    rw [hm, Nat.even_iff, Nat.mod_mod_of_dvd n (even_iff_two_dvd.mp hev)]
    exact Nat.even_iff.mp hn
  have hm2 : 2 ≤ m := by obtain ⟨j, hj⟩ := hmev; omega
  have hn2 : 2 ≤ n := by obtain ⟨j, hj⟩ := hn; omega
  -- a primitive root
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  set a := (g : ZMod p).val with ha
  have hacast : (a : ZMod p) = g := ZMod.natCast_zmod_val _
  have hacop : a.Coprime p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hdvd
    have : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hdvd
    rw [hacast] at this; exact g.ne_zero this
  have hgm : ¬ (p : ℤ) ∣ (a : ℤ) ^ m - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hacast, sub_eq_zero]
    intro h1
    have : g ^ m = 1 := Units.ext (by push_cast; exact h1)
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one this)
    omega
  set s := padicValNat p n + 1
  have hs : 1 ≤ s := by omega
  have hVn := norm_voronoi_le (p := p) hp5 hs hn hn0 (by omega) hacop
  have hvm : padicValNat p m < s := by
    rw [padicValNat.eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by omega) h; omega)]
    omega
  have hVm := norm_voronoi_le (p := p) hp5 hs hmev hm0 hvm hacop
  have hBn : ‖((a : ℚ_[p]) ^ n - 1) * (bernoulli n : ℚ_[p]) / (n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have h1 : ‖(a : ℚ_[p]) ^ n - 1‖ ≤ 1 := by
      have := Padic.norm_int_le_one (p := p) ((a : ℤ) ^ n - 1); push_cast at this; exact this
    have h2 := norm_le_inv_of_lt_one hdiv
    push_cast at h2
    rw [mul_div_assoc, norm_mul]
    calc ‖(a : ℚ_[p]) ^ n - 1‖ * ‖(bernoulli n : ℚ_[p]) / n‖ ≤ 1 * (p : ℝ) ^ (-1 : ℤ) := by
          gcongr
      _ = _ := one_mul _
  have hTn : ‖(vT p a s n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have := norm_sub_le_max (((a : ℚ_[p]) ^ n - 1) * (bernoulli n : ℚ_[p]) / (n : ℚ_[p]))
      (((a : ℚ_[p]) ^ n - 1) * (bernoulli n : ℚ_[p]) / (n : ℚ_[p]) - (vT p a s n : ℚ_[p]))
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hBn hVn)
  have hTnm : ‖((vT p a s n - vT p a s m : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have := (Padic.norm_int_le_pow_iff_dvd (p := p) (vT p a s n - vT p a s m) 1).mpr
      (by rw [pow_one]; exact dvd_vT_sub hn2 hm2 (Nat.mod_modEq n (p - 1)).symm)
    simpa using this
  have hTm : ‖(vT p a s m : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have := norm_sub_le_max (vT p a s n : ℚ_[p]) ((vT p a s n - vT p a s m : ℤ) : ℚ_[p])
    push_cast at this
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hTn (by simpa using hTnm))
  have hBm : ‖((a : ℚ_[p]) ^ m - 1) * (bernoulli m : ℚ_[p]) / (m : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have := norm_sub_le_max (((a : ℚ_[p]) ^ m - 1) * (bernoulli m : ℚ_[p]) / (m : ℚ_[p]) - (vT p a s m : ℚ_[p]))
      (-(vT p a s m : ℚ_[p]))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    exact this.trans (max_le hVm hTm)
  have hu : ‖(a : ℚ_[p]) ^ m - 1‖ = 1 := by
    have h1 := Padic.norm_int_le_one (p := p) ((a : ℤ) ^ m - 1)
    have h2 : ¬ ‖(((a : ℤ) ^ m - 1 : ℤ) : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact hgm
    push_cast at h1 h2
    exact le_antisymm h1 (not_lt.mp h2)
  have hmn : ‖(m : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hp.out]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  rw [mul_div_assoc, norm_mul, hu, one_mul, norm_div, hmn, div_one] at hBm
  have hlt : ‖(bernoulli m : ℚ_[p])‖ < 1 :=
    lt_of_le_of_lt hBm (zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by norm_num))
  rw [← Padic.norm_intCast_lt_one_iff]
  have hnum : (((bernoulli m).num : ℤ) : ℚ_[p]) =
      (bernoulli m : ℚ_[p]) * (((bernoulli m).den : ℕ) : ℚ_[p]) := by
    have := Rat.num_div_den (bernoulli m)
    have hd : ((bernoulli m).den : ℚ) ≠ 0 := by exact_mod_cast (bernoulli m).den_nz
    have h2 : ((bernoulli m).num : ℚ) = bernoulli m * (bernoulli m).den := by
      field_simp at this ⊢; linarith
    exact_mod_cast congrArg (fun q : ℚ => (q : ℚ_[p])) h2
  rw [hnum, norm_mul]
  have hd1 : ‖(((bernoulli m).den : ℕ) : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) ((bernoulli m).den : ℤ)
  calc ‖(bernoulli m : ℚ_[p])‖ * ‖(((bernoulli m).den : ℕ) : ℚ_[p])‖ ≤ ‖(bernoulli m : ℚ_[p])‖ * 1 := by
        gcongr
    _ < 1 := by rw [mul_one]; exact hlt


/-! ### Growth of Bernoulli numbers -/

open Real in
lemma factorial_div_le_abs_bernoulli {k : ℕ} (hk : k ≠ 0) :
    ((2 * k).factorial : ℝ) / (2 ^ (2 * k - 1) * π ^ (2 * k)) ≤ |(bernoulli (2 * k) : ℝ)| := by
  have hs := hasSum_zeta_nat hk
  have h1 := le_hasSum hs 1 (fun j _ => by positivity)
  simp only [Nat.cast_one, one_pow, div_one] at h1
  have hfac : (0 : ℝ) < (2 * k).factorial := by exact_mod_cast Nat.factorial_pos _
  have hpos : (0 : ℝ) < 2 ^ (2 * k - 1) * π ^ (2 * k) := by positivity
  rw [div_le_iff₀ hpos]
  have h2 : (1 : ℝ) ≤ |(-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * π ^ (2 * k) * bernoulli (2 * k) /
      (2 * k).factorial| := h1.trans (le_abs_self _)
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * k - 1)), abs_of_pos (by positivity : (0 : ℝ) < π ^ (2 * k)),
    abs_of_pos hfac, le_div_iff₀ hfac, one_mul] at h2
  linarith

open Real in
lemma eventually_lt_abs_bernoulli : ∃ K : ℕ, ∀ k ≥ K, ((2 * k : ℕ) : ℝ) < |(bernoulli (2 * k) : ℝ)| := by
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (4 * π)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
  refine ⟨N + 1, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have h1 := hN (2 * k) (by omega)
  have hfac : (0 : ℝ) < (2 * k).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_lt_one hfac] at h1
  refine lt_of_lt_of_le ?_ (factorial_div_le_abs_bernoulli hk0)
  have hpos : (0 : ℝ) < 2 ^ (2 * k - 1) * π ^ (2 * k) := by positivity
  rw [lt_div_iff₀ hpos]
  have h2 : ((2 * k : ℕ) : ℝ) < 2 ^ (2 * k) := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : (2 : ℝ) ^ (2 * k - 1) ≤ 2 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (4 * π) ^ (2 * k) = 2 ^ (2 * k) * (2 * π) ^ (2 * k) := by
    rw [← mul_pow]; ring_nf
  have hpi : (0 : ℝ) < π ^ (2 * k) := by positivity
  calc ((2 * k : ℕ) : ℝ) * (2 ^ (2 * k - 1) * π ^ (2 * k))
      ≤ ((2 * k : ℕ) : ℝ) * (2 ^ (2 * k) * π ^ (2 * k)) := by gcongr
    _ < 2 ^ (2 * k) * (2 ^ (2 * k) * π ^ (2 * k)) := by gcongr
    _ = (4 * π) ^ (2 * k) := by rw [h4, mul_pow]
    _ < _ := h1

/-! ### Jensen's theorem in Bernoulli form (Carlitz's argument) -/

/-- Primes `p` dividing the numerator of some `B_k`, `k` even, `2 ≤ k ≤ p - 3`
(irregular in the sense of Kummer's criterion). -/
def bernoulliIrregularPrimes : Set ℕ :=
  { p | p.Prime ∧ ∃ k ∈ Finset.Icc 2 (p - 3), Even k ∧ (p : ℤ) ∣ (bernoulli' k).num }

/-- **Jensen (1915)**: infinitely many primes divide the numerator of some `B_k`,
`k` even, `2 ≤ k ≤ p - 3`. Proof after Carlitz (1954). -/
theorem bernoulliIrregularPrimes_infinite : bernoulliIrregularPrimes.Infinite := by
  intro hfin
  set S := hfin.toFinset
  set L := ∏ q ∈ S, (q - 1) with hL
  have hL0 : 0 < L := by
    apply Finset.prod_pos
    intro q hq
    have := ((hfin.mem_toFinset).mp hq).1.two_le; omega
  obtain ⟨K, hK⟩ := eventually_lt_abs_bernoulli
  set k := L * (K + 1) with hk
  have hkK : K ≤ k := by nlinarith
  have hk0 : 0 < k := by positivity
  set n := 2 * k with hn
  have hn0 : n ≠ 0 := by omega
  have hnev : Even n := even_two_mul k
  set x : ℚ := bernoulli n / n with hx
  have hxabs : 1 < |x| := by
    have h' : ((n : ℕ) : ℝ) < |(bernoulli n : ℝ)| := hK k hkK
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have : (1 : ℝ) < |((x : ℚ) : ℝ)| := by
      rw [hx]; push_cast
      rw [abs_div, Nat.abs_cast, one_lt_div hnpos]; exact h'
    exact_mod_cast this
  -- a prime factor of the numerator of `x`
  have hnum1 : x.num.natAbs ≠ 1 := by
    intro h1
    have : |x| ≤ 1 := by
      rw [← Rat.num_div_den x, abs_div]
      have hden : (1 : ℚ) ≤ |(x.den : ℚ)| := by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast x.den_pos
      have hn1 : |(x.num : ℚ)| = 1 := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, h1]; simp
      rw [hn1]; exact div_le_one_of_le₀ hden (by positivity)
    linarith
  obtain ⟨ℓ, hℓ, hℓdvd⟩ := Int.exists_prime_and_dvd hnum1
  set p := ℓ.natAbs with hpdef
  have hpp : p.Prime := Int.prime_iff_natAbs_prime.mp hℓ
  have : Fact p.Prime := ⟨hpp⟩
  have hpdvd : (p : ℤ) ∣ x.num := by
    rw [hpdef, Int.natCast_natAbs]; exact (abs_dvd _ _).mpr hℓdvd
  -- `‖x‖_p < 1`
  have hxnorm : ‖((x : ℚ) : ℚ_[p])‖ < 1 := by
    have hden : ‖((x.den : ℕ) : ℚ_[p])‖ = 1 := by
      rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hpp]
      intro hd
      have h1 : p ∣ x.num.natAbs := Int.ofNat_dvd_left.mp hpdvd
      exact Nat.not_coprime_of_dvd_of_dvd hpp.one_lt h1 hd x.reduced
    rw [← Rat.num_div_den x]
    push_cast
    rw [norm_div, hden, div_one]
    exact Padic.norm_intCast_lt_one_iff.mpr hpdvd
  -- `p - 1 ∤ n`
  have hpn : ¬ (p - 1) ∣ n := by
    intro hd
    have hv := Bernoulli.padicValRat_bernoulli (p := p) hk0 hd
    have hB0 : bernoulli n ≠ 0 := by
      intro h0; rw [← hn, h0] at hv; simp at hv
    have hBn : ‖((bernoulli n : ℚ) : ℚ_[p])‖ = p := by
      have hv' : padicValRat p (bernoulli n) = -1 := hv
      rw [norm_ratCast_eq_zpow _ hB0, hv']; simp
    have hnn : ‖((n : ℚ) : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (p := p) (n : ℤ)
    have : ‖((x : ℚ) : ℚ_[p])‖ ≥ p := by
      rw [hx]; push_cast; rw [norm_div]
      push_cast at hBn hnn
      rw [hBn]
      have hnpos : 0 < ‖(n : ℚ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hn0)
      rw [ge_iff_le, le_div_iff₀ hnpos]
      nlinarith
    have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    linarith
  have hp5 : 5 ≤ p := by
    have h2 := hpp.two_le
    have hne2 : p ≠ 2 := by intro h; rw [h] at hpn; exact hpn (by simp)
    have hne3 : p ≠ 3 := by intro h; rw [h] at hpn; exact hpn (by simpa using hnev.two_dvd)
    have hne4 : p ≠ 4 := by intro h; rw [h] at hpp; exact absurd hpp (by decide)
    omega
  have hmain := dvd_num_bernoulli_mod (p := p) hp5 hnev hn0 hpn (by rw [← hx]; exact hxnorm)
  -- `m = n mod (p - 1)` is an admissible index
  set m := n % (p - 1) with hm
  have hm0 : m ≠ 0 := fun h => hpn (Nat.dvd_of_mod_eq_zero h)
  have hmlt : m < p - 1 := Nat.mod_lt _ (by omega)
  have hev : Even (p - 1) := hpp.even_sub_one (by omega)
  have hmev : Even m := by
    rw [hm, Nat.even_iff, Nat.mod_mod_of_dvd n (even_iff_two_dvd.mp hev)]
    exact Nat.even_iff.mp hnev
  have hm2 : 2 ≤ m := by obtain ⟨j, hj⟩ := hmev; omega
  have hm3 : m ≤ p - 3 := by
    obtain ⟨j, hj⟩ := hmev; obtain ⟨i, hi⟩ := hev; omega
  have hpS : p ∈ S := by
    rw [hfin.mem_toFinset]
    refine ⟨hpp, m, Finset.mem_Icc.mpr ⟨hm2, hm3⟩, hmev, ?_⟩
    rw [bernoulli'_eq_bernoulli, Even.neg_one_pow hmev, one_mul]
    exact hmain
  have hdvdL : (p - 1) ∣ L := Finset.dvd_prod_of_mem _ hpS
  have hLn : L ∣ n := by
    show L ∣ 2 * (L * (K + 1))
    exact Dvd.intro (2 * (K + 1)) (by ring)
  exact hpn (hdvdL.trans hLn)

end IrregularPrimesFC

/-! ### Upstream statement (verbatim definitions) -/

variable (p : ℕ)

namespace RegularPrimes

/-- A natural prime number `p` is regular if `p` is coprime with the order of the class group
of the `p`-th cyclotomic field. -/
noncomputable def IsRegularPrime [Fact p.Prime] : Prop :=
  p.Coprime <| Fintype.card <| ClassGroup (𝓞 <| CyclotomicField p ℚ)

/-- The set of regular primes. -/
def regularPrimes : Set ℕ := { p | ∃ (hp : Nat.Prime p), @IsRegularPrime p ⟨hp⟩ }

/-- The set of irregular primes. -/
def irregularPrimes : Set ℕ := { p | ∃ (hp : Nat.Prime p), ¬ @IsRegularPrime p ⟨hp⟩ }

/-- **Kummer's criterion, forward half** (named Prop, not proved here): a regular prime divides no
numerator of `B_k`, `k = 2, 4, …, p - 3`. This is the `→` direction of upstream's
`isRegularPrime_iff_Bernoulli`, stated with the same right-hand side. -/
def KummerCriterionMp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], IsRegularPrime p →
    ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num

/-- Every Bernoulli-irregular prime is irregular, given Kummer's criterion. -/
theorem bernoulliIrregularPrimes_subset_irregularPrimes (hK : KummerCriterionMp) :
    IrregularPrimesFC.bernoulliIrregularPrimes ⊆ irregularPrimes := by
  rintro q ⟨hq, k, hk, hke, hdvd⟩
  exact ⟨hq, fun hreg => @hK q ⟨hq⟩ hreg k hk hke hdvd⟩

/-- The set of irregular primes is infinite: upstream's `infinitude_of_irregularprimes`, from the
forward half of Kummer's criterion. -/
theorem infinitude_of_irregularprimes_of_kummerCriterionMp (hK : KummerCriterionMp) :
    irregularPrimes.Infinite :=
  IrregularPrimesFC.bernoulliIrregularPrimes_infinite.mono
    (bernoulliIrregularPrimes_subset_irregularPrimes hK)

end RegularPrimes
