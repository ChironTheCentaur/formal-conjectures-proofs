/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import FormalConjecturesProofs.Erdos12DivisibilityFC

/-!
# Erdős Problem 377: primes not dividing the central binomial coefficient

This file proves the three solved distributional theorems of Erdős, Graham, Ruzsa, and Straus
(1975) for
$$f(n) = \sum_{\substack{p \le n \\ p \nmid \binom{2n}{n}}} \frac{1}{p}$$
and $\gamma_0 = \sum_{k=2}^\infty \frac{\log k}{2^k}$:
- `Erdos377.erdos_377.variants.limit.i`: $\frac{1}{x}\sum_{n=1}^x f(n) \to \gamma_0$,
- `Erdos377.erdos_377.variants.limit.ii`: $\frac{1}{x}\sum_{n=1}^x f(n)^2 \to \gamma_0^2$,
- `Erdos377.erdos_377.variants.ae`: for every $\varepsilon > 0$,
  $\{n \in \mathbb{N} : |f(n) - \gamma_0| < \varepsilon\}$ has natural density $1$.

*References:*
- [erdosproblems.com/377](https://www.erdosproblems.com/377)
- [EGRS75] P. Erdős, R. L. Graham, I. Z. Ruzsa, and E. G. Straus,
  *On the prime factors of $\binom{2n}{n}$*, Math. Comp. 29 (1975), 83–92.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos377

/--
The sum of the inverses of all primes smaller than $n$, which don't divide the central
binom coefficient.
-/
noncomputable abbrev sumInvPrimesNotDvdCentralBinom (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 n with p.Prime, if p ∣ n.centralBinom then 0 else (1 : ℝ) / p

/-! ## Section 1: Kummer's digit criterion and base-$p$ counting -/

section KummerCounting

/-- Decomposition of `n % p ^ (j + 1)` into the `j`-th base-`p` digit and lower remainder. -/
private lemma mod_pow_succ_eq (n p j : ℕ) :
    n % p ^ (j + 1) = (n / p ^ j % p) * p ^ j + n % p ^ j := by
  have h1 : n % p ^ (j + 1) / p ^ j = n / p ^ j % p := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  have h2 : n % p ^ (j + 1) % p ^ j = n % p ^ j :=
    Nat.mod_mod_of_dvd n (pow_dvd_pow p (Nat.le_succ j))
  have h3 := Nat.div_add_mod (n % p ^ (j + 1)) (p ^ j)
  rw [h1, h2, mul_comm] at h3
  exact h3.symm

/-- Arithmetic step for base-`p` carry-free induction. -/
private lemma carry_free_step {p d r P : ℕ}
    (hd : 2 * d < p) (hr : 2 * r < P) :
    2 * (d * P + r) < p * P := by
  have h1 : 2 * d + 1 ≤ p := hd
  have h2 : 2 * r + 1 ≤ P := hr
  nlinarith

/-- Kummer's divisibility criterion for `n.centralBinom` in remainder form. -/
private lemma not_dvd_centralBinom_iff_mod {p n : ℕ} (hp : p.Prime) :
    ¬ p ∣ n.centralBinom ↔ ∀ i ≥ 1, 2 * (n % p ^ i) < p ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_ne : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hcb_eq : n.centralBinom = Nat.choose (n + n) n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  have hdvd : p ∣ n.centralBinom ↔ 1 ≤ padicValNat p n.centralBinom := by
    simpa [pow_one] using (padicValNat_dvd_iff_le (p := p) (n := 1) hcb_ne)
  set b := Nat.log p (n + n) + 1
  have hval : padicValNat p n.centralBinom =
      (Finset.filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) (Finset.Ico 1 b)).card := by
    rw [hcb_eq, padicValNat_choose' (Nat.lt_succ_self _)]
  rw [hdvd, hval, Nat.one_le_iff_ne_zero, not_not, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i hi
    by_cases hib : i < b
    · have := h (Finset.mem_Ico.mpr ⟨hi, hib⟩)
      omega
    · by_cases hn : n = 0
      · subst hn
        rw [Nat.zero_mod, mul_zero]
        exact pow_pos hp.pos i
      · have hlt : n + n < p ^ i :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt (n + n))
            (Nat.pow_le_pow_right hp.pos (by omega))
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  · intro h i hi
    have := h i (Finset.mem_Ico.mp hi).1
    omega

/-- Kummer's digit criterion: `p ∤ centralBinom n` iff every base-`p` digit of `n` is `< p / 2`. -/
private lemma not_dvd_centralBinom_iff_digits {p n : ℕ} (hp : p.Prime) :
    ¬ p ∣ n.centralBinom ↔ ∀ j : ℕ, 2 * (n / p ^ j % p) < p := by
  rw [not_dvd_centralBinom_iff_mod hp]
  constructor
  · intro h j
    have hi := h (j + 1) (Nat.succ_pos j)
    rw [mod_pow_succ_eq] at hi
    have hmul : 2 * (n / p ^ j % p) * p ^ j < p * p ^ j := by
      calc 2 * (n / p ^ j % p) * p ^ j
          ≤ 2 * ((n / p ^ j % p) * p ^ j + n % p ^ j) := by
            rw [mul_add, mul_assoc]; exact Nat.le_add_right _ _
        _ < p ^ (j + 1) := hi
        _ = p * p ^ j := by rw [pow_succ, mul_comm]
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
  · intro h
    have hall : ∀ i : ℕ, 2 * (n % p ^ i) < p ^ i := by
      intro i
      induction i with
      | zero => simp [Nat.mod_one]
      | succ k ih =>
        rw [mod_pow_succ_eq, pow_succ, mul_comm (p ^ k) p]
        exact carry_free_step (h k) ih
    intro i _
    exact hall i

/-- For every `n ≥ 1`, `2 ∣ n.centralBinom`. -/
private lemma two_dvd_centralBinom {n : ℕ} (hn : 1 ≤ n) : 2 ∣ n.centralBinom := by
  by_contra h
  rw [not_dvd_centralBinom_iff_digits Nat.prime_two] at h
  set j := Nat.log 2 n
  have h1 : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hdiv : n / 2 ^ j = 1 := by
    have hpos : 0 < 2 ^ j := pow_pos (by decide) j
    have hge : 1 ≤ n / 2 ^ j := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h1)
    have hlt : n / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by
      simpa [pow_succ, mul_comm] using h2)
    omega
  have hj := h j
  rw [hdiv] at hj
  omega

/-- The predicate that the bottom `m` base-`p` digits of `n` are all `< p / 2`. -/
private def GoodDigits (p m n : ℕ) : Prop :=
  ∀ j < m, 2 * (n / p ^ j % p) < p

private instance (p m n : ℕ) : Decidable (GoodDigits p m n) :=
  Nat.decidableBallLT m (fun j _ => 2 * (n / p ^ j % p) < p)

/-- Equivalence of `GoodDigits p m n` with the remainder inequalities for `1 ≤ i ≤ m`. -/
private lemma goodDigits_iff_mod {p m n : ℕ} :
    GoodDigits p m n ↔ ∀ i ∈ Finset.Icc 1 m, 2 * (n % p ^ i) < p ^ i := by
  constructor
  · intro h
    have hall : ∀ i ≤ m, 2 * (n % p ^ i) < p ^ i := by
      intro i
      induction i with
      | zero => intro _; simp [Nat.mod_one]
      | succ k ih =>
        intro hk
        rw [mod_pow_succ_eq, pow_succ, mul_comm (p ^ k) p]
        exact carry_free_step (h k (by omega)) (ih (by omega))
    intro i hi
    exact hall i (Finset.mem_Icc.mp hi).2
  · intro h j hj
    have hi := h (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩)
    rw [mod_pow_succ_eq] at hi
    have hmul : 2 * (n / p ^ j % p) * p ^ j < p * p ^ j := by
      calc 2 * (n / p ^ j % p) * p ^ j
          ≤ 2 * ((n / p ^ j % p) * p ^ j + n % p ^ j) := by
            rw [mul_add, mul_assoc]; exact Nat.le_add_right _ _
        _ < p ^ (j + 1) := hi
        _ = p * p ^ j := by rw [pow_succ, mul_comm]
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

/-- Fractional part of `n / p ^ i` equals `(n % p ^ i) / p ^ i`. -/
private lemma fract_nat_div_pow {p i n : ℕ} (hp : 1 ≤ p) :
    Int.fract ((n : ℝ) / (p : ℝ) ^ i) = ((n % p ^ i : ℕ) : ℝ) / (p : ℝ) ^ i := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ i := pow_pos hp_pos i
  have hdiv : (n : ℝ) / (p : ℝ) ^ i =
      ((n % p ^ i : ℕ) : ℝ) / (p : ℝ) ^ i + ((n / p ^ i : ℕ) : ℤ) := by
    have hnat : n = n % p ^ i + p ^ i * (n / p ^ i) := by
      rw [add_comm]
      exact (Nat.div_add_mod n (p ^ i)).symm
    have hcast : (n : ℝ) = ((n % p ^ i : ℕ) : ℝ) + (p : ℝ) ^ i * ((n / p ^ i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast, add_div, mul_div_cancel_left₀ _ hpow_pos.ne']
    norm_cast
  rw [hdiv, Int.fract_add_intCast, Int.fract_eq_self]
  constructor
  · positivity
  · rw [div_lt_one hpow_pos]
    exact_mod_cast Nat.mod_lt n (pow_pos hp i)

/-- Equivalence of `GoodDigits p m n` with fractional parts `< 1 / 2`. -/
private lemma goodDigits_iff_fract {p m n : ℕ} (hp : 1 ≤ p) :
    GoodDigits p m n ↔ ∀ i ∈ Finset.Icc 1 m, Int.fract ((n : ℝ) / (p : ℝ) ^ i) < (1 : ℝ) / 2 := by
  rw [goodDigits_iff_mod]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  constructor <;> intro h i hi
  · rw [fract_nat_div_pow hp]
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ i := pow_pos hp_pos i
    rw [div_lt_div_iff₀ hpow_pos (by norm_num)]
    have := h i hi
    have hcast : (2 : ℝ) * ((n % p ^ i : ℕ) : ℝ) < (p : ℝ) ^ i := by exact_mod_cast this
    linarith
  · have hfr := h i hi
    rw [fract_nat_div_pow hp] at hfr
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ i := pow_pos hp_pos i
    rw [div_lt_div_iff₀ hpow_pos (by norm_num)] at hfr
    have hcast : ((2 * (n % p ^ i) : ℕ) : ℝ) < ((p ^ i : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast

/-- If `p ∤ centralBinom n`, then `GoodDigits p m n` holds for every `m`. -/
private lemma not_dvd_centralBinom_imp_goodDigits {p m n : ℕ} (hp : p.Prime)
    (h : ¬ p ∣ n.centralBinom) : GoodDigits p m n := by
  rw [not_dvd_centralBinom_iff_digits hp] at h
  intro j _
  exact h j

/-- Exact equivalence `¬ p ∣ centralBinom n ↔ GoodDigits p m n` whenever `2 * n < p ^ (m + 1)`. -/
private lemma not_dvd_centralBinom_iff_goodDigits_of_lt {p m n : ℕ} (hp : p.Prime)
    (hlt : 2 * n < p ^ (m + 1)) : ¬ p ∣ n.centralBinom ↔ GoodDigits p m n := by
  rw [not_dvd_centralBinom_iff_digits hp]
  constructor
  · intro h j _
    exact h j
  · intro h j
    by_cases hjm : j < m
    · exact h j hjm
    · by_cases hjeq : j = m
      · rw [hjeq]
        have h1 : 2 * (n / p ^ m) < p := by
          have : 2 * (n / p ^ m) * p ^ m < p * p ^ m := by
            calc 2 * (n / p ^ m) * p ^ m
                = 2 * (p ^ m * (n / p ^ m)) := by ring
              _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mul_div_le n (p ^ m))
              _ < p ^ (m + 1) := hlt
              _ = p * p ^ m := by rw [pow_succ, mul_comm]
          exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
        rw [Nat.mod_eq_of_lt (by omega)]
        exact h1
      · have hgt : m + 1 ≤ j := by omega
        have hnp : n < p ^ j :=
          lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right hp.pos hgt)
        rw [Nat.div_eq_of_lt hnp, Nat.zero_mod, mul_zero]
        exact hp.pos

/-- `GoodDigits p m` is periodic with period `p ^ m`. -/
private lemma goodDigits_add_mul_pow {p m n q : ℕ} (hp : 1 ≤ p) :
    GoodDigits p m (n + q * p ^ m) ↔ GoodDigits p m n := by
  unfold GoodDigits
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  have hpow : p ^ m = p ^ j * p ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj)]
  have hmul : q * p ^ m = (q * p ^ (m - j)) * p ^ j := by
    rw [hpow]; ring
  rw [hmul, Nat.add_mul_div_right _ _ (pow_pos hp j)]
  have hdvd : p ∣ q * p ^ (m - j) :=
    dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, Nat.add_mul_mod_self_left]

/-- Exact count of `r < p ^ m` satisfying `GoodDigits p m r`. -/
private lemma card_goodDigits_range_pow (p m : ℕ) (hp : 1 ≤ p) :
    ((Finset.range (p ^ m)).filter (GoodDigits p m)).card = ((p + 1) / 2) ^ m := by
  induction m with
  | zero =>
    have hfilt : (Finset.range (p ^ 0)).filter (GoodDigits p 0) = {0} := by
      ext x
      simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, GoodDigits]
      constructor
      · intro ⟨hx, _⟩; omega
      · rintro rfl; exact ⟨by omega, fun _ hj => by omega⟩
    rw [hfilt, Finset.card_singleton, pow_zero]
  | succ m ih =>
    set S := (Finset.range (p ^ m)).filter (GoodDigits p m)
    set D := Finset.range ((p + 1) / 2)
    have hcard_prod : (D ×ˢ S).card = ((p + 1) / 2) ^ (m + 1) := by
      rw [Finset.card_product, Finset.card_range, ih, pow_succ, mul_comm]
    rw [← hcard_prod]
    refine Finset.card_bij (fun n _ => (n / p ^ m, n % p ^ m)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      rcases hn with ⟨hn_lt, hgd⟩
      simp only [Finset.mem_product, D, S, Finset.mem_filter, Finset.mem_range]
      have hpm_pos : 0 < p ^ m := pow_pos hp m
      have hq_lt : n / p ^ m < p := (Nat.div_lt_iff_lt_mul hpm_pos).mpr (by
        simpa [pow_succ, mul_comm] using hn_lt)
      have hqm : 2 * (n / p ^ m) < p := by
        have := hgd m (Nat.lt_succ_self m)
        rwa [Nat.mod_eq_of_lt hq_lt] at this
      refine ⟨by omega, Nat.mod_lt n hpm_pos, fun j hj => ?_⟩
      have hdiv : n = n % p ^ m + (n / p ^ m) * p ^ m := by
        rw [mul_comm, add_comm]
        exact (Nat.div_add_mod n (p ^ m)).symm
      have hgd_m : GoodDigits p m n := fun i hi => hgd i (Nat.lt_succ_of_lt hi)
      rw [hdiv, goodDigits_add_mul_pow hp] at hgd_m
      exact hgd_m j hj
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have ha := Nat.div_add_mod a (p ^ m)
      have hb := Nat.div_add_mod b (p ^ m)
      rw [hab.1, hab.2] at ha
      omega
    · intro ⟨d, r⟩ hdr
      simp only [Finset.mem_product, D, S, Finset.mem_filter, Finset.mem_range] at hdr
      rcases hdr with ⟨hd, hr_lt, hr_gd⟩
      refine ⟨r + d * p ^ m, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hd_lt_p : d < p := by omega
        constructor
        · calc r + d * p ^ m
              < p ^ m + d * p ^ m := by omega
            _ = (d + 1) * p ^ m := by ring
            _ ≤ p * p ^ m := Nat.mul_le_mul_right _ (by omega)
            _ = p ^ (m + 1) := by rw [pow_succ, mul_comm]
        · intro j hj
          by_cases hjm : j < m
          · exact (goodDigits_add_mul_pow hp).mpr hr_gd j hjm
          · have hjeq : j = m := by omega
            rw [hjeq]
            have hq : (r + d * p ^ m) / p ^ m = d := by
              rw [Nat.add_mul_div_right _ _ (pow_pos hp m), Nat.div_eq_of_lt hr_lt, zero_add]
            rw [hq, Nat.mod_eq_of_lt hd_lt_p]
            omega
      · simp only [Prod.mk.injEq]
        have hpm_pos : 0 < p ^ m := pow_pos hp m
        constructor
        · rw [Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt hr_lt, zero_add]
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]

/-- Block count on `[q * p ^ m, (q + 1) * p ^ m)`. -/
private lemma card_goodDigits_block (p m q : ℕ) (hp : 1 ≤ p) :
    ((Finset.Ico (q * p ^ m) ((q + 1) * p ^ m)).filter (GoodDigits p m)).card =
      ((p + 1) / 2) ^ m := by
  rw [← card_goodDigits_range_pow p m hp]
  refine Finset.card_bij (fun n _ => n - q * p ^ m) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    rcases hn with ⟨⟨h1, h2⟩, hgd⟩
    have hlen : (q + 1) * p ^ m = q * p ^ m + p ^ m := by ring
    refine ⟨by omega, ?_⟩
    have heq : n = (n - q * p ^ m) + q * p ^ m := by omega
    rw [heq, goodDigits_add_mul_pow hp] at hgd
    exact hgd
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨r + q * p ^ m, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hlen : (q + 1) * p ^ m = q * p ^ m + p ^ m := by ring
    exact ⟨⟨by omega, by omega⟩, (goodDigits_add_mul_pow hp).mpr hr.2⟩

/-- Exact count of `GoodDigits p m` on `[0, Q * p ^ m)`. -/
private lemma card_goodDigits_range_mul_pow (p m Q : ℕ) (hp : 1 ≤ p) :
    ((Finset.range (Q * p ^ m)).filter (GoodDigits p m)).card = Q * ((p + 1) / 2) ^ m := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hsplit : Finset.range ((Q + 1) * p ^ m) =
        Finset.range (Q * p ^ m) ∪ Finset.Ico (Q * p ^ m) ((Q + 1) * p ^ m) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have : Q * p ^ m ≤ (Q + 1) * p ^ m := Nat.mul_le_mul_right _ (Nat.le_succ Q)
      omega
    have hdisj : Disjoint (Finset.range (Q * p ^ m))
        (Finset.Ico (Q * p ^ m) ((Q + 1) * p ^ m)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj),
      ih, card_goodDigits_block p m Q hp]
    ring

/-- Upper and lower bounds for the count of `GoodDigits p m` on `Finset.range (x + 1)`. -/
private lemma card_goodDigits_range_bounds (p m x : ℕ) (hp : 1 ≤ p) :
    ((x + 1) / p ^ m) * ((p + 1) / 2) ^ m ≤
      ((Finset.range (x + 1)).filter (GoodDigits p m)).card ∧
    ((Finset.range (x + 1)).filter (GoodDigits p m)).card ≤
      ((x + 1) / p ^ m + 1) * ((p + 1) / 2) ^ m := by
  set Q := (x + 1) / p ^ m with hQ_def
  have hpm_pos : 0 < p ^ m := pow_pos hp m
  have hle1 : Q * p ^ m ≤ x + 1 := by
    rw [mul_comm]
    exact Nat.mul_div_le (x + 1) (p ^ m)
  have hle2 : x + 1 ≤ (Q + 1) * p ^ m := by
    have hlt := Nat.lt_div_mul_add (a := x + 1) hpm_pos
    rw [← hQ_def] at hlt
    have hring : (Q + 1) * p ^ m = Q * p ^ m + p ^ m := by ring
    omega
  constructor
  · rw [← card_goodDigits_range_mul_pow p m Q hp]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle1))
  · rw [← card_goodDigits_range_mul_pow p m (Q + 1) hp]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle2))

/-- Count of `n ∈ [p, x]` such that `p ∤ n.centralBinom`. -/
private def goodCount (p x : ℕ) : ℕ :=
  ((Finset.Icc p x).filter (fun n => ¬ p ∣ n.centralBinom)).card

/-- General real upper bound on `goodCount p x / x` using the bottom `m` base-`p` digits. -/
private lemma goodCount_div_le_of_pow_le {p m x : ℕ} (hp : p.Prime) (hpm : p ^ m ≤ x) :
    (goodCount p x : ℝ) / (x : ℝ) ≤
      (1 + (2 : ℝ) * (p : ℝ) ^ m / (x : ℝ)) * (((p + 1) / 2 : ℕ) : ℝ) ^ m / (p : ℝ) ^ m := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have : 0 < p ^ m := pow_pos hp.pos m
    exact_mod_cast lt_of_lt_of_le this hpm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
  have hsub : (Finset.Icc p x).filter (fun n => ¬ p ∣ n.centralBinom) ⊆
      (Finset.range (x + 1)).filter (GoodDigits p m) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
    exact ⟨by omega, not_dvd_centralBinom_imp_goodDigits hp hn.2⟩
  have hcard : goodCount p x ≤ ((x + 1) / p ^ m + 1) * ((p + 1) / 2) ^ m :=
    (Finset.card_le_card hsub).trans (card_goodDigits_range_bounds p m x hp.pos).2
  have hQ_le : (((x + 1) / p ^ m : ℕ) : ℝ) ≤ ((x : ℝ) + 1) / (p : ℝ) ^ m := by
    rw [le_div_iff₀ hpm_pos]
    exact_mod_cast Nat.div_mul_le_self (x + 1) (p ^ m)
  have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ m := by
    have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    exact_mod_cast this
  have hcardR : (goodCount p x : ℝ) ≤
      ((x : ℝ) / (p : ℝ) ^ m + 2) * (((p + 1) / 2 : ℕ) : ℝ) ^ m := by
    have h1 : (goodCount p x : ℝ) ≤
        ((((x + 1) / p ^ m : ℕ) : ℝ) + 1) * (((p + 1) / 2 : ℕ) : ℝ) ^ m := by
      exact_mod_cast hcard
    have h2 : (((x + 1) / p ^ m : ℕ) : ℝ) + 1 ≤ (x : ℝ) / (p : ℝ) ^ m + 2 := by
      have : ((x : ℝ) + 1) / (p : ℝ) ^ m = (x : ℝ) / (p : ℝ) ^ m + 1 / (p : ℝ) ^ m := by
        rw [add_div]
      have : 1 / (p : ℝ) ^ m ≤ 1 := by
        rw [div_le_one hpm_pos]; exact h1_le
      linarith
    have hnn : (0 : ℝ) ≤ (((p + 1) / 2 : ℕ) : ℝ) ^ m := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hnn)
  rw [div_le_iff₀ hxpos]
  calc (goodCount p x : ℝ)
      ≤ ((x : ℝ) / (p : ℝ) ^ m + 2) * (((p + 1) / 2 : ℕ) : ℝ) ^ m := hcardR
    _ = (1 + (2 : ℝ) * (p : ℝ) ^ m / (x : ℝ)) * (((p + 1) / 2 : ℕ) : ℝ) ^ m /
          (p : ℝ) ^ m * (x : ℝ) := by
        field_simp [hxpos.ne', hpm_pos.ne']

/-- For odd prime `p`, `(((p + 1) / 2 : ℕ) : ℝ) = ((p : ℝ) + 1) / 2`. -/
private lemma cast_add_one_div_two_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (((p + 1) / 2 : ℕ) : ℝ) = ((p : ℝ) + 1) / 2 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hodd
  have hdiv : (p + 1) / 2 = t + 1 := by omega
  rw [hdiv]
  have hcast : (p : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
  push_cast
  linarith

/-- For odd prime `p` with `p ^ (m + 1) ≤ x`, `goodCount p x / x ≤ 2 * (2 / 3) ^ m`. -/
private lemma goodCount_div_le_two_thirds {p m x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpm1 : p ^ (m + 1) ≤ x) :
    (goodCount p x : ℝ) / (x : ℝ) ≤ 2 * ((2 : ℝ) / 3) ^ m := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpm : p ^ m ≤ x := le_trans (Nat.pow_le_pow_right hp.pos (Nat.le_succ m)) hpm1
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have : 0 < p ^ m := pow_pos hp.pos m
    exact_mod_cast lt_of_lt_of_le this hpm
  have h3pm : 3 * p ^ m ≤ x := by
    calc 3 * p ^ m ≤ p * p ^ m := Nat.mul_le_mul_right _ hp3
      _ = p ^ (m + 1) := by rw [pow_succ, mul_comm]
      _ ≤ x := hpm1
  have h3pmR : 3 * (p : ℝ) ^ m ≤ (x : ℝ) := by exact_mod_cast h3pm
  have hfac : 1 + 2 * (p : ℝ) ^ m / (x : ℝ) ≤ 2 := by
    have : 2 * (p : ℝ) ^ m / (x : ℝ) ≤ 1 := by
      rw [div_le_one hxpos]
      have : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
      linarith
    linarith
  have hbase : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ (2 : ℝ) / 3 := by
    rw [cast_add_one_div_two_of_odd_prime hp hp2, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hstep := goodCount_div_le_of_pow_le hp hpm
  have hdivpow : (((p + 1) / 2 : ℕ) : ℝ) ^ m / (p : ℝ) ^ m =
      ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ m := (div_pow _ _ m).symm
  calc (goodCount p x : ℝ) / (x : ℝ)
      ≤ (1 + 2 * (p : ℝ) ^ m / (x : ℝ)) * (((p + 1) / 2 : ℕ) : ℝ) ^ m / (p : ℝ) ^ m := hstep
    _ = (1 + 2 * (p : ℝ) ^ m / (x : ℝ)) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ m := by
        rw [mul_div_assoc, hdivpow]
    _ ≤ 2 * ((2 : ℝ) / 3) ^ m := by
        gcongr

/-- Bulk estimate for `goodCount p x / x` when `p` is an odd prime with `2 * x < p ^ (k + 1)`
and `p ^ k ≤ x`. -/
private lemma abs_goodCount_div_sub_pow_le {p k x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hlo : p ^ k ≤ x) (hhi : 2 * x < p ^ (k + 1)) :
    |(goodCount p x : ℝ) / (x : ℝ) - (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k| ≤
      ((p : ℝ) ^ k + (p : ℝ) + 1) / (x : ℝ) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have : 0 < p ^ k := pow_pos hp.pos k
    exact_mod_cast lt_of_lt_of_le this hlo
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
  have hcast_half := cast_add_one_div_two_of_odd_prime hp hp2
  have hratio : (((p + 1) / 2 : ℕ) : ℝ) ^ k / (p : ℝ) ^ k =
      (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k := by
    rw [← div_pow, hcast_half, div_div]
  have hratio_le_one : (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hhalf_le_p : (((p + 1) / 2 : ℕ) : ℝ) ^ k ≤ (p : ℝ) ^ k := by
    have : (p + 1) / 2 ≤ p := by
      have := hp.two_le
      omega
    exact_mod_cast Nat.pow_le_pow_left this k
  have hheq : (Finset.Icc p x).filter (fun n => ¬ p ∣ n.centralBinom) =
      (Finset.Icc p x).filter (GoodDigits p k) := by
    refine Finset.filter_congr fun n hn => ?_
    have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
    exact not_dvd_centralBinom_iff_goodDigits_of_lt hp (by omega)
  have hbounds := card_goodDigits_range_bounds p k x hp.pos
  have hsub_range : (Finset.Icc p x).filter (GoodDigits p k) ⊆
      (Finset.range (x + 1)).filter (GoodDigits p k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
    exact ⟨by omega, hn.2⟩
  have hdiff_le : ((Finset.range (x + 1)).filter (GoodDigits p k)).card ≤
      ((Finset.Icc p x).filter (GoodDigits p k)).card + p := by
    have hcov : (Finset.range (x + 1)).filter (GoodDigits p k) ⊆
        (Finset.Icc p x).filter (GoodDigits p k) ∪ Finset.range p := by
      intro n hn
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      by_cases hnp : n < p
      · exact Or.inr hnp
      · exact Or.inl ⟨⟨by omega, by omega⟩, hn.2⟩
    calc ((Finset.range (x + 1)).filter (GoodDigits p k)).card
        ≤ ((Finset.Icc p x).filter (GoodDigits p k) ∪ Finset.range p).card :=
          Finset.card_le_card hcov
      _ ≤ ((Finset.Icc p x).filter (GoodDigits p k)).card + (Finset.range p).card :=
          Finset.card_union_le _ _
      _ = ((Finset.Icc p x).filter (GoodDigits p k)).card + p := by rw [Finset.card_range]
  have hQ_le : (((x + 1) / p ^ k : ℕ) : ℝ) ≤ ((x : ℝ) + 1) / (p : ℝ) ^ k := by
    rw [le_div_iff₀ hpk_pos]
    exact_mod_cast Nat.div_mul_le_self (x + 1) (p ^ k)
  have hQ_ge : (x : ℝ) / (p : ℝ) ^ k - 1 ≤ (((x + 1) / p ^ k : ℕ) : ℝ) := by
    have hlt : x + 1 < ((x + 1) / p ^ k + 1) * p ^ k := by
      have := Nat.lt_div_mul_add (a := x + 1) (pow_pos hp.pos k)
      have h1 : ((x + 1) / p ^ k + 1) * p ^ k = (x + 1) / p ^ k * p ^ k + p ^ k := by ring
      omega
    have hltR : (x : ℝ) + 1 < ((((x + 1) / p ^ k : ℕ) : ℝ) + 1) * (p : ℝ) ^ k := by
      exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hpk_pos]
    linarith
  have hupper : (goodCount p x : ℝ) / (x : ℝ) - (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k ≤
      ((p : ℝ) ^ k + (p : ℝ) + 1) / (x : ℝ) := by
    have h1 : (goodCount p x : ℝ) ≤
        ((((x + 1) / p ^ k : ℕ) : ℝ) + 1) * (((p + 1) / 2 : ℕ) : ℝ) ^ k := by
      unfold goodCount
      rw [hheq]
      exact_mod_cast (Finset.card_le_card hsub_range).trans hbounds.2
    have h2 : (goodCount p x : ℝ) ≤
        ((x : ℝ) + 1) * (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k + (p : ℝ) ^ k := by
      calc (goodCount p x : ℝ)
          ≤ (((x : ℝ) + 1) / (p : ℝ) ^ k + 1) * (((p + 1) / 2 : ℕ) : ℝ) ^ k :=
            h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        _ = ((x : ℝ) + 1) * ((((p + 1) / 2 : ℕ) : ℝ) ^ k / (p : ℝ) ^ k) +
              (((p + 1) / 2 : ℕ) : ℝ) ^ k := by ring
        _ ≤ ((x : ℝ) + 1) * (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k + (p : ℝ) ^ k := by
            rw [hratio]; linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hxpos]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
    calc (goodCount p x : ℝ)
        ≤ ((x : ℝ) + 1) * (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k + (p : ℝ) ^ k := h2
      _ ≤ (x : ℝ) * (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k + 1 + (p : ℝ) ^ k + (p : ℝ) := by
          nlinarith
      _ = (((p : ℝ) ^ k + (p : ℝ) + 1) / (x : ℝ) +
            (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k) * (x : ℝ) := by
          field_simp [hxpos.ne']
          ring
  have hlower : -(((p : ℝ) ^ k + (p : ℝ) + 1) / (x : ℝ)) ≤
      (goodCount p x : ℝ) / (x : ℝ) - (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k := by
    have h1 : (((x + 1) / p ^ k : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ k ≤
        (goodCount p x : ℝ) + (p : ℝ) := by
      unfold goodCount
      rw [hheq]
      exact_mod_cast hbounds.1.trans hdiff_le
    have h2 : (x : ℝ) * (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k - (p : ℝ) ^ k ≤
        (goodCount p x : ℝ) + (p : ℝ) := by
      calc (x : ℝ) * (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k - (p : ℝ) ^ k
          = (x : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) ^ k / (p : ℝ) ^ k) - (p : ℝ) ^ k := by
            rw [hratio]
        _ ≤ (x : ℝ) / (p : ℝ) ^ k * (((p + 1) / 2 : ℕ) : ℝ) ^ k -
              (((p + 1) / 2 : ℕ) : ℝ) ^ k := by
            have : (x : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) ^ k / (p : ℝ) ^ k) =
                (x : ℝ) / (p : ℝ) ^ k * (((p + 1) / 2 : ℕ) : ℝ) ^ k := by ring
            linarith
        _ = ((x : ℝ) / (p : ℝ) ^ k - 1) * (((p + 1) / 2 : ℕ) : ℝ) ^ k := by ring
        _ ≤ (((x + 1) / p ^ k : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hQ_ge (by positivity)
        _ ≤ (goodCount p x : ℝ) + (p : ℝ) := h1
    have h3 : (x : ℝ) * (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k -
        ((p : ℝ) ^ k + (p : ℝ) + 1) ≤ (goodCount p x : ℝ) := by linarith
    have h4 := (div_le_div_iff_of_pos_right hxpos).mpr h3
    have h5 : ((x : ℝ) * (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k -
        ((p : ℝ) ^ k + (p : ℝ) + 1)) / (x : ℝ) =
        (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k - ((p : ℝ) ^ k + (p : ℝ) + 1) / (x : ℝ) := by
      field_simp [hxpos.ne']
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

end KummerCounting

/-! ## Section 2: Elementary Mertens' first and second theorems -/

section Mertens

/-- The sum `∑_{p ≤ N} log p / p`. -/
private noncomputable def sumLogDivPrime (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- The sum `∑_{M < p ≤ N} 1 / p` over primes. -/
private noncomputable def sumInvPrimesIoc (M N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- The sum `∑_{A < p ≤ B} 1 / p` over primes for real endpoints `A, B`. -/
private noncomputable def sumInvPrimesReal (A B : ℝ) : ℝ :=
  sumInvPrimesIoc ⌊A⌋₊ ⌊B⌋₊

/-- Elementary Stirling-free bounds `N log N - N ≤ log (N!) ≤ N log N`. -/
private lemma log_factorial_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log ((Nat.factorial N : ℕ) : ℝ) ∧
    Real.log ((Nat.factorial N : ℕ) : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_pos : (0 : ℝ) < ((Nat.factorial N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos N
  constructor
  · have hexp : (N : ℝ) ^ N / ((Nat.factorial N : ℕ) : ℝ) ≤ Real.exp (N : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) by positivity) (N + 1)
      refine le_trans ?_ hsum
      exact Finset.single_le_sum (f := fun i : ℕ => (N : ℝ) ^ i / ((Nat.factorial i : ℕ) : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
    have hmul : (N : ℝ) ^ N ≤ Real.exp (N : ℝ) * ((Nat.factorial N : ℕ) : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp
    have hlog := Real.log_le_log (pow_pos hNpos N) hmul
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
    linarith
  · have hle : Nat.factorial N ≤ N ^ N := Nat.factorial_le_pow N
    have hleR : ((Nat.factorial N : ℕ) : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast hle
    have hlog := Real.log_le_log hfac_pos hleR
    rwa [Real.log_pow] at hlog

/-- Expression of `log (N!)` as a sum over primes `p ≤ N` weighted by `padicValNat p (N!)`. -/
private lemma log_factorial_eq_sum_padic (N : ℕ) :
    Real.log ((Nat.factorial N : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (padicValNat p (Nat.factorial N) : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : Nat.factorial N ≠ 0 := Nat.factorial_ne_zero N
  have hprod : ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (Nat.factorial N).factorization p =
      Nat.factorial N := by
    have hsub : (Nat.factorial N).factorization.support ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ Nat.factorial N := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ N := hp_prime.dvd_factorial.mp hp_dvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.pos, hp_le⟩, hp_prime⟩
    have h1 := Nat.prod_factorization_pow_eq_self hfac_ne
    rw [Finsupp.prod] at h1
    conv_rhs => rw [← h1]
    exact (Finset.prod_subset (f := fun p => p ^ (Nat.factorial N).factorization p) hsub
      fun p _ hp_not => by
        have : (Nat.factorial N).factorization p = 0 := Finsupp.notMem_support_iff.mp hp_not
        rw [this, pow_zero]).symm
  have hcast : ((Nat.factorial N : ℕ) : ℝ) =
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (Nat.factorial N).factorization p) := by
    exact_mod_cast hprod.symm
  rw [hcast, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [Real.log_pow, Nat.factorization_def _ hp_prime]
  · intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    exact (pow_pos hp_pos _).ne'

/-- Elementary telescoping bound `∑_{n=2}^N log n / (n (n - 1)) ≤ 8`. -/
private lemma sum_log_div_mul_pred_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 8 := by
  have hterm : ∀ n ∈ Finset.Icc 2 N,
      Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsp_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq : (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      conv_lhs => rw [hsq, Real.log_pow]
      have := Real.log_le_sub_one_of_pos hsn_pos
      push_cast
      linarith
    have hsub : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
    have h1 : Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
        4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have hden1 : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden2 : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
      nlinarith
    have hdiff_id : 1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ) =
        1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) := by
      have hsq_diff : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
        have h1s := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by linarith)
        have h2s := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)
        nlinarith
      have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) := by positivity
      field_simp [hsp_pos.ne', hsn_pos.ne', hsum_pos.ne']
      linarith
    have hle_sqrt : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hden_le : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
      have hprod : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        calc Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ)
            ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
          _ = (n : ℝ) := hsq
      have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by
        linarith
      calc Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))
          ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := by gcongr
        _ = 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
    have h2 : 4 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        8 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) := by
      rw [hdiff_id]
      have hden_pos : 0 < Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) := by positivity
      have h1div : 1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ)) ≤
          1 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) :=
        one_div_le_one_div_of_le hden_pos hden_le
      have : 8 * (1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ))) = 4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        ring
      linarith
    exact h1.trans h2
  calc ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
      ≤ ∑ n ∈ Finset.Icc 2 N, 8 * (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 8 * ∑ n ∈ Finset.Icc 2 N, (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 8 * 1 := by
        gcongr
        by_cases hN2 : N < 2
        · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]; norm_num
        · push Not at hN2
          have htele : ∑ n ∈ Finset.Icc 2 N,
              (1 / Real.sqrt ((n : ℝ) - 1) - 1 / Real.sqrt (n : ℝ)) =
              1 / Real.sqrt 1 - 1 / Real.sqrt (N : ℝ) := by
            clear hterm
            induction N with
            | zero => omega
            | succ k ih =>
              by_cases hk : k < 2
              · have hk1 : k = 1 := by omega
                subst hk1
                norm_num
              · push Not at hk
                rw [Finset.sum_Icc_succ_top (by omega), ih hk]
                push_cast
                ring
          rw [htele, Real.sqrt_one, div_one]
          have : (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by positivity
          linarith
    _ = 8 := by ring

/-- Mertens' First Theorem: `|∑_{p ≤ N} log p / p - log N| ≤ 9` for all `N ≥ 1`. -/
private lemma mertens_first {N : ℕ} (hN : 1 ≤ N) :
    |sumLogDivPrime N - Real.log (N : ℝ)| ≤ 9 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_bds := log_factorial_bounds hN
  have hfac_eq := log_factorial_eq_sum_padic N
  -- Upper bound on `log (N!)`: `log (N!) ≤ N * sumLogDivPrime N + 8 * N`
  have hfac_le : Real.log ((Nat.factorial N : ℕ) : ℝ) ≤ (N : ℝ) * sumLogDivPrime N + 8 * (N : ℝ) := by
    rw [hfac_eq]
    have hprime_le : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (padicValNat p (Nat.factorial N) : ℝ) * Real.log (p : ℝ) ≤
          (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      set b := Nat.log p N + 2
      have hval : padicValNat p (Nat.factorial N) = ∑ i ∈ Finset.Ico 1 b, N / p ^ i :=
        padicValNat_factorial (by omega)
      have hvalR : (padicValNat p (Nat.factorial N) : ℝ) ≤
          (N : ℝ) / (p : ℝ) + (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [hval]
        push_cast
        have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
          ext i
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1 : ((N / p ^ 1 : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
          simpa using (Nat.cast_div_le (m := N) (n := p) (α := ℝ))
        have h2 : ∑ i ∈ Finset.Ico 2 b, ((N / p ^ i : ℕ) : ℝ) ≤
            (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hle_each : ∀ i ∈ Finset.Ico 2 b,
              ((N / p ^ i : ℕ) : ℝ) ≤ (N : ℝ) * ((1 / (p : ℝ)) ^ i) := by
            intro i _
            have := Nat.cast_div_le (m := N) (n := p ^ i) (α := ℝ)
            push_cast at this
            simpa [div_eq_mul_inv, inv_pow] using this
          calc ∑ i ∈ Finset.Ico 2 b, ((N / p ^ i : ℕ) : ℝ)
              ≤ ∑ i ∈ Finset.Ico 2 b, (N : ℝ) * ((1 / (p : ℝ)) ^ i) :=
                Finset.sum_le_sum hle_each
            _ = (N : ℝ) * ∑ i ∈ Finset.Ico 2 b, (1 / (p : ℝ)) ^ i := by rw [← Finset.mul_sum]
            _ = (N : ℝ) * ∑ j ∈ Finset.range (b - 2), (1 / (p : ℝ)) ^ (j + 2) := by
                congr 1
                refine Finset.sum_bij (fun i _ => i - 2) ?_ ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
                · intro a ha b' hb' h; simp only [Finset.mem_Ico] at ha hb'; omega
                · intro j hj
                  refine ⟨j + 2, ?_, by omega⟩
                  simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
                · intro i hi
                  have := (Finset.mem_Ico.mp hi).1
                  congr 1; omega
            _ = (N : ℝ) * ((1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (b - 2), (1 / (p : ℝ)) ^ j) := by
                congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [pow_add, mul_comm]
            _ ≤ (N : ℝ) * ((1 / (p : ℝ)) ^ 2 * (1 / (1 - 1 / (p : ℝ)))) := by
                have hlt1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
                have hne1 : 1 / (p : ℝ) ≠ 1 := ne_of_lt hlt1
                rw [geom_sum_eq hne1]
                have hpos_den : 0 < 1 - 1 / (p : ℝ) := by linarith
                have hpow_nn : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (b - 2) := by positivity
                have hgeom_le : ((1 / (p : ℝ)) ^ (b - 2) - 1) / (1 / (p : ℝ) - 1) ≤
                    1 / (1 - 1 / (p : ℝ)) := by
                  have : ((1 / (p : ℝ)) ^ (b - 2) - 1) / (1 / (p : ℝ) - 1) =
                      (1 - (1 / (p : ℝ)) ^ (b - 2)) / (1 - 1 / (p : ℝ)) := by
                    rw [← neg_div_neg_eq]; congr 1 <;> ring
                  rw [this]
                  exact div_le_div_of_nonneg_right (by linarith) hpos_den.le
                gcongr
            _ = (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
                field_simp [hp_pos.ne', hp1_ne]
        linarith
      calc (padicValNat p (Nat.factorial N) : ℝ) * Real.log (p : ℝ)
          ≤ ((N : ℝ) / (p : ℝ) + (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hvalR hlog_nn
        _ = (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (padicValNat p (Nat.factorial N) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            ((N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
          Finset.sum_le_sum hprime_le
      _ = (N : ℝ) * sumLogDivPrime N +
            (N : ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ ≤ (N : ℝ) * sumLogDivPrime N + (N : ℝ) * 8 := by
          gcongr
          have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ Finset.Icc 2 N := by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            exact ⟨hp.2.two_le, hp.1.2⟩
          calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
                  Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
              ≤ ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
                  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                  have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
                  have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
                  positivity
            _ ≤ 8 := sum_log_div_mul_pred_le N
      _ = (N : ℝ) * sumLogDivPrime N + 8 * (N : ℝ) := by ring
  -- Lower bound on `log (N!)`: `N * sumLogDivPrime N - log 4 * N ≤ log (N!)`
  have hfac_ge : (N : ℝ) * sumLogDivPrime N - Real.log 4 * (N : ℝ) ≤ Real.log ((Nat.factorial N : ℕ) : ℝ) := by
    rw [hfac_eq]
    have hprime_ge : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) ≤
          (padicValNat p (Nat.factorial N) : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.pos)
      set b := Nat.log p N + 2
      have hval : padicValNat p (Nat.factorial N) = ∑ i ∈ Finset.Ico 1 b, N / p ^ i :=
        padicValNat_factorial (by omega)
      have hdiv_le : N / p ≤ padicValNat p (Nat.factorial N) := by
        rw [hval]
        have h1mem : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by dsimp [b]; omega⟩
        simpa [pow_one] using Finset.single_le_sum (f := fun i => N / p ^ i)
          (fun _ _ => Nat.zero_le _) h1mem
      have hdiv_ge : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
        have hlt := Nat.lt_div_mul_add (a := N) hp_prime.pos
        have hltR : (N : ℝ) < ((N / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        linarith
      have hval_ge : (N : ℝ) / (p : ℝ) - 1 ≤ (padicValNat p (Nat.factorial N) : ℝ) :=
        hdiv_ge.trans (by exact_mod_cast hdiv_le)
      calc (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
          = ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
        _ ≤ (padicValNat p (Nat.factorial N) : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hval_ge hlog_nn
    have htheta_eq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) =
        Chebyshev.theta (N : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨Nat.zero_le _, h2⟩, hp⟩
      · intro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.pos, h2⟩, hp⟩
    have htheta_le : Chebyshev.theta (N : ℝ) ≤ Real.log 4 * (N : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    calc (N : ℝ) * sumLogDivPrime N - Real.log 4 * (N : ℝ)
        ≤ (N : ℝ) * sumLogDivPrime N -
            ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) := by
          rw [htheta_eq]; linarith
      _ = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            ((N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            (padicValNat p (Nat.factorial N) : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum hprime_ge
  have hlog4_le : Real.log 4 ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlow : -9 ≤ sumLogDivPrime N - Real.log (N : ℝ) := by
    have : (N : ℝ) * (Real.log (N : ℝ) - 9) ≤ (N : ℝ) * sumLogDivPrime N := by linarith
    have := le_of_mul_le_mul_left this hNpos
    linarith
  have hhigh : sumLogDivPrime N - Real.log (N : ℝ) ≤ 9 := by
    have : (N : ℝ) * sumLogDivPrime N ≤ (N : ℝ) * (Real.log (N : ℝ) + 9) := by nlinarith
    have := le_of_mul_le_mul_left this hNpos
    linarith
  exact abs_le.mpr ⟨hlow, hhigh⟩

/-- Discrete Abel summation identity for `sumInvPrimesIoc M N`. -/
private lemma sumInvPrimesIoc_eq_abel {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    sumInvPrimesIoc M N =
      sumLogDivPrime N / Real.log (N : ℝ) - sumLogDivPrime M / Real.log (M : ℝ) +
        ∑ n ∈ Finset.Ico M N,
          sumLogDivPrime n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp [sumInvPrimesIoc]
  | succ k hk ih =>
    have hlogk1_pos : 0 < Real.log ((k : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
    have hstep_inv : sumInvPrimesIoc M (k + 1) =
        sumInvPrimesIoc M k + if (k + 1).Prime then (1 : ℝ) / ((k : ℝ) + 1) else 0 := by
      unfold sumInvPrimesIoc
      have hIoc : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp)]
        push_cast; ring
      · ring
    have hstep_log : sumLogDivPrime (k + 1) =
        sumLogDivPrime k + if (k + 1).Prime then Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1) else 0 := by
      unfold sumLogDivPrime
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.sum_insert (by simp)]
        push_cast; ring
      · ring
    rw [hstep_inv, ih, Finset.sum_Ico_succ_top hk]
    push_cast
    rw [hstep_log]
    split_ifs with hp
    · field_simp [hlogk1_pos.ne']
      ring
    · ring

/-- Elementary log-ratio comparison: for `0 < u ≤ v`,
`0 ≤ (log v - log u) - (1 - u / v) ≤ (v - u) * (1 / u - 1 / v)`. -/
private lemma log_sub_bounds {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    0 ≤ (Real.log v - Real.log u) - (1 - u / v) ∧
    (Real.log v - Real.log u) - (1 - u / v) ≤ (v - u) * (1 / u - 1 / v) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have h1 : 1 - u / v ≤ Real.log v - Real.log u := by
    have := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at this
    linarith
  have h2 : Real.log v - Real.log u ≤ v / u - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at this
    exact this
  constructor
  · linarith
  · have : (v / u - 1) - (1 - u / v) = (v - u) * (1 / u - 1 / v) := by
      field_simp [hu.ne', hv.ne']
    linarith

/-- Mertens' Second Theorem on integer intervals `[M + 1, N]` for `2 ≤ M ≤ N`. -/
private lemma mertens_second_nat {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    |sumInvPrimesIoc M N - Real.log (Real.log (N : ℝ) / Real.log (M : ℝ))| ≤
      19 / Real.log (M : ℝ) := by
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let R : ℕ → ℝ := fun n => sumLogDivPrime n - Real.log (n : ℝ)
  have hR_le : ∀ n ≥ 1, |R n| ≤ 9 := fun n hn => mertens_first hn
  have htele_inv : ∑ n ∈ Finset.Ico M N,
      (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) =
      1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ) := by
    clear hlogN_pos hlogM_pos
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      push_cast; ring
  have htele_loglog : ∑ n ∈ Finset.Ico M N,
      (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) =
      Real.log (Real.log (N : ℝ) / Real.log (M : ℝ)) := by
    rw [Real.log_div hlogN_pos.ne' hlogM_pos.ne']
    clear hlogN_pos hlogM_pos htele_inv
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      push_cast; ring
  have hsplit : sumInvPrimesIoc M N =
      (∑ n ∈ Finset.Ico M N, (1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1))) +
        (R N / Real.log (N : ℝ) - R M / Real.log (M : ℝ) +
          ∑ n ∈ Finset.Ico M N,
            R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))) := by
    rw [sumInvPrimesIoc_eq_abel hM hMN]
    have hlogM_ne : Real.log (M : ℝ) ≠ 0 := hlogM_pos.ne'
    have hlogN_ne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
    have hsum_split :
        ∑ n ∈ Finset.Ico M N,
          sumLogDivPrime n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) =
        (∑ n ∈ Finset.Ico M N, (1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1))) +
        (∑ n ∈ Finset.Ico M N, R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := le_trans hM (Finset.mem_Ico.mp hn).1
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
      have hlogn1_ne : Real.log ((n : ℝ) + 1) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))).ne'
      have hdef : sumLogDivPrime n = Real.log (n : ℝ) + R n := by simp [R]
      rw [hdef]
      field_simp [hlogn_ne, hlogn1_ne]
    rw [hsum_split]
    have hNdef : sumLogDivPrime N = Real.log (N : ℝ) + R N := by simp [R]
    have hMdef : sumLogDivPrime M = Real.log (M : ℝ) + R M := by simp [R]
    rw [hNdef, hMdef]
    field_simp [hlogM_ne, hlogN_ne]
    ring
  -- Bound the `R`-part by `18 / log M`
  have hR_bound :
      |R N / Real.log (N : ℝ) - R M / Real.log (M : ℝ) +
        ∑ n ∈ Finset.Ico M N, R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))| ≤
      18 / Real.log (M : ℝ) := by
    have hsum_R :
        |∑ n ∈ Finset.Ico M N, R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))| ≤
        9 * (1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ)) := by
      calc |∑ n ∈ Finset.Ico M N, R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))|
          ≤ ∑ n ∈ Finset.Ico M N, |R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico M N, 9 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := le_trans hM (Finset.mem_Ico.mp hn).1
            have hln : 0 < Real.log (n : ℝ) :=
              Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            have hle : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
              Real.log_le_log (by positivity) (by linarith)
            have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := by
              have := one_div_le_one_div_of_le hln hle
              linarith
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hR_le n (by omega)) hdiff_nn
        _ = 9 * ∑ n ∈ Finset.Ico M N, (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := by
            rw [← Finset.mul_sum]
        _ = 9 * (1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ)) := by rw [htele_inv]
    have hRN : |R N / Real.log (N : ℝ)| ≤ 9 / Real.log (N : ℝ) := by
      rw [abs_div, abs_of_pos hlogN_pos]
      exact div_le_div_of_nonneg_right (hR_le N (by omega)) hlogN_pos.le
    have hRM : |R M / Real.log (M : ℝ)| ≤ 9 / Real.log (M : ℝ) := by
      rw [abs_div, abs_of_pos hlogM_pos]
      exact div_le_div_of_nonneg_right (hR_le M (by omega)) hlogM_pos.le
    calc |R N / Real.log (N : ℝ) - R M / Real.log (M : ℝ) +
            ∑ n ∈ Finset.Ico M N, R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))|
        ≤ |R N / Real.log (N : ℝ) - R M / Real.log (M : ℝ)| +
            |∑ n ∈ Finset.Ico M N, R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))| :=
          abs_add_le _ _
      _ ≤ |R N / Real.log (N : ℝ)| + |R M / Real.log (M : ℝ)| +
            9 * (1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ)) := by
          linarith [abs_sub (R N / Real.log (N : ℝ)) (R M / Real.log (M : ℝ))]
      _ ≤ 9 / Real.log (N : ℝ) + 9 / Real.log (M : ℝ) +
            9 * (1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ)) := by linarith
      _ = 18 / Real.log (M : ℝ) := by ring
  -- Bound the main-term difference by `1 / log M`
  have hmain_bound :
      |(∑ n ∈ Finset.Ico M N, (1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1))) -
        Real.log (Real.log (N : ℝ) / Real.log (M : ℝ))| ≤ 1 / Real.log (M : ℝ) := by
    rw [← htele_loglog, abs_sub_comm, ← Finset.sum_sub_distrib]
    have hnn_and_le : ∀ n ∈ Finset.Ico M N,
        0 ≤ (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) -
              (1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1)) ∧
        (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) -
              (1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1)) ≤
          1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := by
      intro n hn
      have hn2 : 2 ≤ n := le_trans hM (Finset.mem_Ico.mp hn).1
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hle : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hsub := log_sub_bounds hln hle
      refine ⟨hsub.1, ?_⟩
      have hdiff_log : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < (n : ℝ) + 1 by linarith)
          (show (0 : ℝ) < (n : ℝ) by linarith))
        have : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
        have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hinv_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := by
        have := one_div_le_one_div_of_le hln hle
        linarith
      calc (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) -
              (1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1))
          ≤ (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := hsub.2
        _ ≤ 1 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hdiff_log hinv_nn
        _ = 1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := one_mul _
    rw [abs_of_nonneg (Finset.sum_nonneg fun n hn => (hnn_and_le n hn).1)]
    calc ∑ n ∈ Finset.Ico M N,
            ((Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) -
              (1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1)))
        ≤ ∑ n ∈ Finset.Ico M N, (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) :=
          Finset.sum_le_sum fun n hn => (hnn_and_le n hn).2
      _ = 1 / Real.log (M : ℝ) - 1 / Real.log (N : ℝ) := htele_inv
      _ ≤ 1 / Real.log (M : ℝ) := by
          have : 0 < 1 / Real.log (N : ℝ) := by positivity
          linarith
  rw [hsplit]
  have hrearr :
      ((∑ n ∈ Finset.Ico M N, (1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1))) +
        (R N / Real.log (N : ℝ) - R M / Real.log (M : ℝ) +
          ∑ n ∈ Finset.Ico M N,
            R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)))) -
      Real.log (Real.log (N : ℝ) / Real.log (M : ℝ)) =
      ((∑ n ∈ Finset.Ico M N, (1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1))) -
        Real.log (Real.log (N : ℝ) / Real.log (M : ℝ))) +
      (R N / Real.log (N : ℝ) - R M / Real.log (M : ℝ) +
        ∑ n ∈ Finset.Ico M N,
          R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))) := by ring
  rw [hrearr]
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ 1 / Real.log (M : ℝ) + 18 / Real.log (M : ℝ) := add_le_add hmain_bound hR_bound
    _ = 19 / Real.log (M : ℝ) := by ring

/-- For every real `A ≥ 2`, `(1 / 2) * Real.log A ≤ Real.log (⌊A⌋₊ : ℝ)`. -/
private lemma half_log_le_log_floor {A : ℝ} (hA : 2 ≤ A) :
    (1 / 2 : ℝ) * Real.log A ≤ Real.log (⌊A⌋₊ : ℝ) := by
  have hfl_ge2 : (2 : ℝ) ≤ (⌊A⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor hA)
  have hsq : A ≤ (⌊A⌋₊ : ℝ) ^ 2 := by
    by_cases h4 : A < 4
    · nlinarith
    · push Not at h4
      have h1 : A - 1 < (⌊A⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one A]
      nlinarith
  have hlog := Real.log_le_log (by linarith) hsq
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Mertens' Second Theorem on real intervals `(A, B]` for `2 ≤ A ≤ B`. -/
private lemma mertens_second_real {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |sumInvPrimesReal A B - Real.log (Real.log B / Real.log A)| ≤ 42 / Real.log A := by
  have hM : 2 ≤ ⌊A⌋₊ := Nat.le_floor hA
  have hMN : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hAB
  have hnat := mertens_second_nat hM hMN
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hlogM_pos : 0 < Real.log (⌊A⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < ⌊A⌋₊ by omega))
  have hlogN_pos : 0 < Real.log (⌊B⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < ⌊B⌋₊ by omega))
  have hhalf := half_log_le_log_floor hA
  have hfloor_err : ∀ x : ℝ, 2 ≤ x →
      |Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊ : ℝ))| ≤ 1 / Real.log (⌊x⌋₊ : ℝ) := by
    intro x hx
    have hfl2 : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor hx)
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hlx_pos : 0 < Real.log (⌊x⌋₊ : ℝ) := Real.log_pos (by linarith)
    have hle : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hfl_le
    have hdiff : Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have hpos_ratio : 0 < x / (⌊x⌋₊ : ℝ) :=
        div_pos (show (0 : ℝ) < x by linarith) (show (0 : ℝ) < (⌊x⌋₊ : ℝ) by linarith)
      have := Real.log_le_sub_one_of_pos hpos_ratio
      have hq : x / (⌊x⌋₊ : ℝ) - 1 ≤ 1 := by
        have hx2 : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hsub := log_sub_bounds hlx_pos hle
    have hnn : 0 ≤ Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊ : ℝ)) := by
      have := Real.log_le_log hlx_pos hle; linarith
    rw [abs_of_nonneg hnn]
    have hupper : Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊ : ℝ)) ≤
        (Real.log x - Real.log (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) := by
      rw [← Real.log_div (by linarith) hlx_pos.ne']
      have := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlx_pos hle) hlx_pos)
      have heq : Real.log x / Real.log (⌊x⌋₊ : ℝ) - 1 =
          (Real.log x - Real.log (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) := by
        field_simp [hlx_pos.ne']
      linarith
    exact hupper.trans (div_le_div_of_nonneg_right hdiff hlx_pos.le)
  have hEA := hfloor_err A hA
  have hEB := hfloor_err B (hA.trans hAB)
  have hN_ge_M : Real.log (⌊A⌋₊ : ℝ) ≤ Real.log (⌊B⌋₊ : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < ⌊A⌋₊ by omega)) (by exact_mod_cast hMN)
  have hEB' : |Real.log (Real.log B) - Real.log (Real.log (⌊B⌋₊ : ℝ))| ≤
      1 / Real.log (⌊A⌋₊ : ℝ) :=
    hEB.trans (one_div_le_one_div_of_le hlogM_pos hN_ge_M)
  have hlogdiff :
      |Real.log (Real.log (⌊B⌋₊ : ℝ) / Real.log (⌊A⌋₊ : ℝ)) -
        Real.log (Real.log B / Real.log A)| ≤ 2 / Real.log (⌊A⌋₊ : ℝ) := by
    rw [Real.log_div hlogN_pos.ne' hlogM_pos.ne', Real.log_div hlogB_pos.ne' hlogA_pos.ne']
    have heq : (Real.log (Real.log (⌊B⌋₊ : ℝ)) - Real.log (Real.log (⌊A⌋₊ : ℝ))) -
        (Real.log (Real.log B) - Real.log (Real.log A)) =
        (Real.log (Real.log A) - Real.log (Real.log (⌊A⌋₊ : ℝ))) -
        (Real.log (Real.log B) - Real.log (Real.log (⌊B⌋₊ : ℝ))) := by ring
    rw [heq]
    calc _ ≤ |Real.log (Real.log A) - Real.log (Real.log (⌊A⌋₊ : ℝ))| +
              |Real.log (Real.log B) - Real.log (Real.log (⌊B⌋₊ : ℝ))| := abs_sub _ _
      _ ≤ 1 / Real.log (⌊A⌋₊ : ℝ) + 1 / Real.log (⌊A⌋₊ : ℝ) := add_le_add hEA hEB'
      _ = 2 / Real.log (⌊A⌋₊ : ℝ) := by ring
  have hinv_le : 1 / Real.log (⌊A⌋₊ : ℝ) ≤ 2 / Real.log A := by
    rw [div_le_div_iff₀ hlogM_pos hlogA_pos]
    linarith
  unfold sumInvPrimesReal
  calc |sumInvPrimesIoc ⌊A⌋₊ ⌊B⌋₊ - Real.log (Real.log B / Real.log A)|
      = |(sumInvPrimesIoc ⌊A⌋₊ ⌊B⌋₊ - Real.log (Real.log (⌊B⌋₊ : ℝ) / Real.log (⌊A⌋₊ : ℝ))) +
          (Real.log (Real.log (⌊B⌋₊ : ℝ) / Real.log (⌊A⌋₊ : ℝ)) -
            Real.log (Real.log B / Real.log A))| := by congr 1; ring
    _ ≤ |sumInvPrimesIoc ⌊A⌋₊ ⌊B⌋₊ - Real.log (Real.log (⌊B⌋₊ : ℝ) / Real.log (⌊A⌋₊ : ℝ))| +
          |Real.log (Real.log (⌊B⌋₊ : ℝ) / Real.log (⌊A⌋₊ : ℝ)) -
            Real.log (Real.log B / Real.log A)| := abs_add_le _ _
    _ ≤ 19 / Real.log (⌊A⌋₊ : ℝ) + 2 / Real.log (⌊A⌋₊ : ℝ) := add_le_add hnat hlogdiff
    _ = 21 * (1 / Real.log (⌊A⌋₊ : ℝ)) := by ring
    _ ≤ 21 * (2 / Real.log A) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    _ = 42 / Real.log A := by ring

/-- Limit of `sumInvPrimesReal ((c₁ * x) ^ α) ((c₂ * x) ^ β)` as `x → ∞`. -/
private lemma mertens_power_interval_tendsto {c₁ c₂ α β : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α) (hαβ : α ≤ β)
    (hord : α < β ∨ c₁ ≤ c₂) :
    Tendsto (fun x : ℕ => sumInvPrimesReal ((c₁ * (x : ℝ)) ^ α) ((c₂ * (x : ℝ)) ^ β))
      atTop (𝓝 (Real.log (β / α))) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hlog_atTop : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA_atTop : Tendsto (fun x : ℕ => Real.log ((c₁ * (x : ℝ)) ^ α)) atTop atTop := by
    have hev : ∀ᶠ x : ℕ in atTop,
        α * (Real.log c₁ + Real.log (x : ℝ)) = Real.log ((c₁ * (x : ℝ)) ^ α) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      rw [Real.log_rpow (mul_pos hc₁ hxR), Real.log_mul hc₁.ne' hxR.ne']
    rw [← tendsto_congr' hev]
    have hadd : Tendsto (fun x : ℕ => Real.log c₁ + Real.log (x : ℝ)) atTop atTop :=
      (hlog_atTop.atTop_add tendsto_const_nhds).congr fun x => add_comm _ _
    exact hadd.const_mul_atTop hα
  have hratio_tendsto :
      Tendsto (fun x : ℕ => Real.log ((c₂ * (x : ℝ)) ^ β) / Real.log ((c₁ * (x : ℝ)) ^ α))
        atTop (𝓝 (β / α)) := by
    have hev : ∀ᶠ x : ℕ in atTop,
        (β * (Real.log c₂ / Real.log (x : ℝ) + 1)) /
        (α * (Real.log c₁ / Real.log (x : ℝ) + 1)) =
        Real.log ((c₂ * (x : ℝ)) ^ β) / Real.log ((c₁ * (x : ℝ)) ^ α) := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have hlx : Real.log (x : ℝ) ≠ 0 := (Real.log_pos hxR).ne'
      rw [Real.log_rpow (mul_pos hc₂ (by linarith)), Real.log_rpow (mul_pos hc₁ (by linarith)),
        Real.log_mul hc₂.ne' (by linarith), Real.log_mul hc₁.ne' (by linarith)]
      field_simp [hlx]
    rw [← tendsto_congr' hev]
    have hinv : Tendsto (fun x : ℕ => (Real.log (x : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog_atTop
    have hnum : Tendsto (fun x : ℕ => β * (Real.log c₂ / Real.log (x : ℝ) + 1))
        atTop (𝓝 (β * (0 + 1))) := by
      refine Tendsto.const_mul β (Tendsto.add ?_ tendsto_const_nhds)
      simpa [div_eq_mul_inv] using hinv.const_mul (Real.log c₂)
    have hden : Tendsto (fun x : ℕ => α * (Real.log c₁ / Real.log (x : ℝ) + 1))
        atTop (𝓝 (α * (0 + 1))) := by
      refine Tendsto.const_mul α (Tendsto.add ?_ tendsto_const_nhds)
      simpa [div_eq_mul_inv] using hinv.const_mul (Real.log c₁)
    have hdiv := hnum.div hden (show α * (0 + 1) ≠ 0 by positivity)
    have hlim_eq : β * (0 + 1) / (α * (0 + 1)) = β / α := by ring
    rwa [hlim_eq] at hdiv
  have hmain_tendsto :
      Tendsto (fun x : ℕ =>
        Real.log (Real.log ((c₂ * (x : ℝ)) ^ β) / Real.log ((c₁ * (x : ℝ)) ^ α)))
        atTop (𝓝 (Real.log (β / α))) :=
    (Real.continuousAt_log (div_pos hβ hα).ne').tendsto.comp hratio_tendsto
  have herr_tendsto :
      Tendsto (fun x : ℕ => 42 / Real.log ((c₁ * (x : ℝ)) ^ α)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hA_atTop).const_mul 42
  have hev_bds : ∀ᶠ x : ℕ in atTop,
      2 ≤ (c₁ * (x : ℝ)) ^ α ∧ (c₁ * (x : ℝ)) ^ α ≤ (c₂ * (x : ℝ)) ^ β := by
    have h1 : ∀ᶠ x : ℕ in atTop, 2 ≤ (c₁ * (x : ℝ)) ^ α := by
      filter_upwards [hA_atTop.eventually_ge_atTop (Real.log 2)] with x hx
      by_cases hpos : 0 < (c₁ * (x : ℝ)) ^ α
      · exact (Real.log_le_log_iff (by norm_num) hpos).mp hx
      · exfalso
        have : Real.log ((c₁ * (x : ℝ)) ^ α) ≤ 0 := by
          have : (c₁ * (x : ℝ)) ^ α = 0 := le_antisymm (not_lt.mp hpos) (by positivity)
          rw [this, Real.log_zero]
        linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have h2 : ∀ᶠ x : ℕ in atTop, (c₁ * (x : ℝ)) ^ α ≤ (c₂ * (x : ℝ)) ^ β := by
      rcases hord with hlt | hle
      · have hlog_diff : Tendsto (fun x : ℕ =>
            Real.log ((c₂ * (x : ℝ)) ^ β) - Real.log ((c₁ * (x : ℝ)) ^ α)) atTop atTop := by
          have hev : ∀ᶠ x : ℕ in atTop,
              (β - α) * Real.log (x : ℝ) + (β * Real.log c₂ - α * Real.log c₁) =
              Real.log ((c₂ * (x : ℝ)) ^ β) - Real.log ((c₁ * (x : ℝ)) ^ α) := by
            filter_upwards [eventually_gt_atTop 0] with x hx
            have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
            rw [Real.log_rpow (mul_pos hc₂ hxR), Real.log_rpow (mul_pos hc₁ hxR),
              Real.log_mul hc₂.ne' hxR.ne', Real.log_mul hc₁.ne' hxR.ne']
            ring
          rw [← tendsto_congr' hev]
          exact (hlog_atTop.const_mul_atTop (sub_pos.mpr hlt)).atTop_add tendsto_const_nhds
        filter_upwards [eventually_gt_atTop 0, hlog_diff.eventually_ge_atTop 0] with x hx hdiff
        have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
        exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (mul_pos hc₁ hxR) α)
          (Real.rpow_pos_of_pos (mul_pos hc₂ hxR) β)).mp (by linarith)
      · filter_upwards [eventually_gt_atTop 0,
            (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂).eventually_ge_atTop 1] with x hx hge1
        have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
        calc (c₁ * (x : ℝ)) ^ α
            ≤ (c₂ * (x : ℝ)) ^ α :=
              Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hle hxR.le) hα.le
          _ ≤ (c₂ * (x : ℝ)) ^ β := Real.rpow_le_rpow_of_exponent_le hge1 hαβ
    exact h1.and h2
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hmain_tendsto (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := herr_tendsto (ε / 2) (half_pos hε)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev_bds
  refine ⟨max N₁ (max N₂ N₃), fun x hx => ?_⟩
  have hx1 : N₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : N₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : N₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h1 := hN₁ x hx1
  have h2 := hN₂ x hx2
  have ⟨hA2, hAB⟩ := hN₃ x hx3
  rw [Real.dist_eq] at h1 h2 ⊢
  have hm := mertens_second_real hA2 hAB
  have hpos_err : 0 ≤ 42 / Real.log ((c₁ * (x : ℝ)) ^ α) :=
    div_nonneg (by norm_num) (Real.log_pos (by linarith)).le
  rw [sub_zero, abs_of_nonneg hpos_err] at h2
  have htri : |sumInvPrimesReal ((c₁ * (x : ℝ)) ^ α) ((c₂ * (x : ℝ)) ^ β) - Real.log (β / α)| ≤
      |sumInvPrimesReal ((c₁ * (x : ℝ)) ^ α) ((c₂ * (x : ℝ)) ^ β) -
        Real.log (Real.log ((c₂ * (x : ℝ)) ^ β) / Real.log ((c₁ * (x : ℝ)) ^ α))| +
      |Real.log (Real.log ((c₂ * (x : ℝ)) ^ β) / Real.log ((c₁ * (x : ℝ)) ^ α)) -
        Real.log (β / α)| := by
    calc _ = |(sumInvPrimesReal ((c₁ * (x : ℝ)) ^ α) ((c₂ * (x : ℝ)) ^ β) -
                Real.log (Real.log ((c₂ * (x : ℝ)) ^ β) / Real.log ((c₁ * (x : ℝ)) ^ α))) +
              (Real.log (Real.log ((c₂ * (x : ℝ)) ^ β) / Real.log ((c₁ * (x : ℝ)) ^ α)) -
                Real.log (β / α))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith

/-- Uniform bound on `∑_{Q₀ / 2 ≤ q ≤ 2 Q₀} 1 / q ≤ 100 / log Q₀` for `Q₀ ≥ 4`. -/
private lemma mertens_bad_interval_le {Q₀ : ℝ} (hQ : 4 ≤ Q₀) :
    ∑ q ∈ (Finset.Icc ⌈Q₀ / 2⌉₊ ⌊2 * Q₀⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      100 / Real.log Q₀ := by
  have hA : 2 ≤ Q₀ / 2 := by linarith
  have hAB : Q₀ / 2 ≤ 2 * Q₀ := by linarith
  have hlogQ_pos : 0 < Real.log Q₀ := Real.log_pos (by linarith)
  have hlogA_pos : 0 < Real.log (Q₀ / 2) := Real.log_pos (by linarith)
  have hhalfQ : (1 / 2 : ℝ) * Real.log Q₀ ≤ Real.log (Q₀ / 2) := by
    have hsq : Q₀ ≤ (Q₀ / 2) ^ 2 := by nlinarith
    have hlog := Real.log_le_log (by linarith) hsq
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hsub : (Finset.Icc ⌈Q₀ / 2⌉₊ ⌊2 * Q₀⌋₊).filter Nat.Prime ⊆
      insert ⌊Q₀ / 2⌋₊ ((Finset.Ioc ⌊Q₀ / 2⌋₊ ⌊2 * Q₀⌋₊).filter Nat.Prime) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc] at hq ⊢
    by_cases hgt : ⌊Q₀ / 2⌋₊ < q
    · exact Or.inr ⟨⟨hgt, hq.1.2⟩, hq.2⟩
    · left
      have hceil : ⌊Q₀ / 2⌋₊ ≤ ⌈Q₀ / 2⌉₊ := Nat.floor_le_ceil (Q₀ / 2)
      omega
  have hsum_le :
      ∑ q ∈ (Finset.Icc ⌈Q₀ / 2⌉₊ ⌊2 * Q₀⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      1 / (⌊Q₀ / 2⌋₊ : ℝ) + sumInvPrimesReal (Q₀ / 2) (2 * Q₀) := by
    calc _ ≤ ∑ q ∈ insert ⌊Q₀ / 2⌋₊ ((Finset.Ioc ⌊Q₀ / 2⌋₊ ⌊2 * Q₀⌋₊).filter Nat.Prime),
              (1 : ℝ) / (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 / (⌊Q₀ / 2⌋₊ : ℝ) + sumInvPrimesIoc ⌊Q₀ / 2⌋₊ ⌊2 * Q₀⌋₊ := by
            by_cases hmem : ⌊Q₀ / 2⌋₊ ∈ (Finset.Ioc ⌊Q₀ / 2⌋₊ ⌊2 * Q₀⌋₊).filter Nat.Prime
            · simp at hmem
            · rw [Finset.sum_insert hmem]; rfl
  have hm := mertens_second_real hA hAB
  have hlogratio : Real.log (Real.log (2 * Q₀) / Real.log (Q₀ / 2)) ≤
      4 / Real.log (Q₀ / 2) := by
    have hle := Real.log_le_sub_one_of_pos
      (div_pos (Real.log_pos (show (1 : ℝ) < 2 * Q₀ by linarith)) hlogA_pos)
    have hdiff : Real.log (2 * Q₀) - Real.log (Q₀ / 2) = Real.log 4 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      congr 1; field_simp [show Q₀ ≠ 0 by linarith]; ring
    have hlog4 : Real.log 4 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have heq : Real.log (2 * Q₀) / Real.log (Q₀ / 2) - 1 =
        Real.log 4 / Real.log (Q₀ / 2) := by
      rw [← hdiff]; field_simp [hlogA_pos.ne']
    calc Real.log (Real.log (2 * Q₀) / Real.log (Q₀ / 2))
        ≤ Real.log 4 / Real.log (Q₀ / 2) := by linarith
      _ ≤ 4 / Real.log (Q₀ / 2) := div_le_div_of_nonneg_right hlog4 hlogA_pos.le
  have hfl_ge : Q₀ / 4 ≤ (⌊Q₀ / 2⌋₊ : ℝ) := by
    have h1 : Q₀ / 2 - 1 < (⌊Q₀ / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (Q₀ / 2)]
    linarith
  have h1fl : 1 / (⌊Q₀ / 2⌋₊ : ℝ) ≤ 4 / Real.log Q₀ := by
    have hlogQ_le : Real.log Q₀ ≤ Q₀ := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < Q₀ by linarith)]
    calc 1 / (⌊Q₀ / 2⌋₊ : ℝ)
        ≤ 1 / (Q₀ / 4) := one_div_le_one_div_of_le (by linarith) hfl_ge
      _ = 4 / Q₀ := by ring
      _ ≤ 4 / Real.log Q₀ := div_le_div_of_nonneg_left (by norm_num) hlogQ_pos hlogQ_le
  have hinvA : 1 / Real.log (Q₀ / 2) ≤ 2 / Real.log Q₀ := by
    rw [div_le_div_iff₀ hlogA_pos hlogQ_pos]
    linarith
  have hm_upper : sumInvPrimesReal (Q₀ / 2) (2 * Q₀) ≤ 92 / Real.log Q₀ := by
    have h1 : sumInvPrimesReal (Q₀ / 2) (2 * Q₀) ≤
        Real.log (Real.log (2 * Q₀) / Real.log (Q₀ / 2)) + 42 / Real.log (Q₀ / 2) :=
      (abs_le.mp hm).2 |> fun h => by linarith
    calc sumInvPrimesReal (Q₀ / 2) (2 * Q₀)
        ≤ 4 / Real.log (Q₀ / 2) + 42 / Real.log (Q₀ / 2) := by linarith
      _ = 46 * (1 / Real.log (Q₀ / 2)) := by ring
      _ ≤ 46 * (2 / Real.log Q₀) := mul_le_mul_of_nonneg_left hinvA (by norm_num)
      _ = 92 / Real.log Q₀ := by ring
  calc ∑ q ∈ (Finset.Icc ⌈Q₀ / 2⌉₊ ⌊2 * Q₀⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)
      ≤ 1 / (⌊Q₀ / 2⌋₊ : ℝ) + sumInvPrimesReal (Q₀ / 2) (2 * Q₀) := hsum_le
    _ ≤ 4 / Real.log Q₀ + 92 / Real.log Q₀ := add_le_add h1fl hm_upper
    _ = 96 / Real.log Q₀ := by ring
    _ ≤ 100 / Real.log Q₀ := div_le_div_of_nonneg_right (by norm_num) hlogQ_pos.le

end Mertens

/-! ## Section 3: Series identity for $\gamma_0$ and dyadic tail bounds -/

section SeriesAndTail

/-- Finite union subadditivity for nonnegative sums. -/
private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

/-- Finite `biUnion` subadditivity for nonnegative sums. -/
private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {g : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion g, f b ≤ ∑ a ∈ s, ∑ b ∈ g a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

/-- The series defining `γ₀` is summable. -/
private lemma summable_gamma0_terms :
    Summable (fun k : ℕ => Real.log ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 2)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num)).mul_left
      (2 * (3 / 4 : ℝ) ^ 2))
  · exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity)
  · have hlog : Real.log ((k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) + 2 by positivity)]
    have hpow : ((k : ℝ) + 2) ≤ 2 * ((3 / 2 : ℝ) ^ (k + 2)) := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) (k + 2)
      push_cast at this
      linarith
    calc Real.log ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 2)
        ≤ (2 * ((3 / 2 : ℝ) ^ (k + 2))) / (2 : ℝ) ^ (k + 2) :=
          div_le_div_of_nonneg_right (hlog.trans hpow) (by positivity)
      _ = 2 * (3 / 4 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k := by
          rw [pow_add, pow_add, mul_div_assoc]
          have : (3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k = (3 / 4 : ℝ) ^ k := by
            rw [← div_pow]; norm_num
          have h2 : (3 / 2 : ℝ) ^ 2 / (2 : ℝ) ^ 2 = (3 / 4 : ℝ) ^ 2 := by norm_num
          calc 2 * ((3 / 2 : ℝ) ^ k * (3 / 2 : ℝ) ^ 2 / ((2 : ℝ) ^ k * (2 : ℝ) ^ 2))
              = 2 * ((3 / 2 : ℝ) ^ 2 / (2 : ℝ) ^ 2) * ((3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k) := by ring
            _ = 2 * (3 / 4 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k := by rw [this, h2]

/-- Exact partial sum identity connecting `∑_{k=1}^K log((k+1)/k) / 2^k` to `γ₀`. -/
private lemma partial_gamma0_identity {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k =
      (∑ j ∈ Finset.range (K - 1), Real.log ((j : ℝ) + 2) / (2 : ℝ) ^ (j + 2)) +
        Real.log ((K : ℝ) + 1) / (2 : ℝ) ^ K := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, Finset.sum_range_succ]
    have hm_cast : (((m - 1 : ℕ) : ℝ) + 2) = (m : ℝ) + 1 := by
      have : (m - 1 : ℕ) + 2 = m + 1 := by omega
      exact_mod_cast this
    have hm_exp : (m - 1) + 2 = m + 1 := by omega
    rw [hm_cast, hm_exp, Real.log_div (by positivity) (by positivity)]
    push_cast
    rw [pow_succ]
    ring

/-- The partial sums `∑_{k=1}^K log((k+1)/k) / 2^k` converge to `γ₀`. -/
private lemma tendsto_partial_gamma0 :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k)
      atTop (𝓝 (∑' k : ℕ, Real.log ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 2))) := by
  have h1 : Tendsto (fun K : ℕ =>
      ∑ j ∈ Finset.range (K - 1), Real.log ((j : ℝ) + 2) / (2 : ℝ) ^ (j + 2))
      atTop (𝓝 (∑' k : ℕ, Real.log ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 2))) :=
    summable_gamma0_terms.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩)
  have h2 : Tendsto (fun K : ℕ => Real.log ((K : ℝ) + 1) / (2 : ℝ) ^ K) atTop (𝓝 0) := by
    refine squeeze_zero
      (fun K => div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])) (by positivity))
      (fun K => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        (show (3 / 4 : ℝ) < 1 by norm_num)).const_mul 3)
    have hlog : Real.log ((K : ℝ) + 1) ≤ (K : ℝ) + 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (K : ℝ) + 1 by positivity)]
    have hpow : (K : ℝ) + 1 ≤ 3 * (3 / 2 : ℝ) ^ K := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) K
      linarith
    calc Real.log ((K : ℝ) + 1) / (2 : ℝ) ^ K
        ≤ (3 * (3 / 2 : ℝ) ^ K) / (2 : ℝ) ^ K :=
          div_le_div_of_nonneg_right (hlog.trans hpow) (by positivity)
      _ = 3 * (3 / 4 : ℝ) ^ K := by
          rw [mul_div_assoc, ← div_pow]; norm_num
  have hsum : Tendsto (fun K : ℕ =>
      (∑ j ∈ Finset.range (K - 1), Real.log ((j : ℝ) + 2) / (2 : ℝ) ^ (j + 2)) +
        Real.log ((K : ℝ) + 1) / (2 : ℝ) ^ K)
      atTop (𝓝 (∑' k : ℕ, Real.log ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 2))) := by
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  exact (partial_gamma0_identity hK).symm

/-- Contribution of a prime set `S` to `sumInvPrimesNotDvdCentralBinom n`. -/
private noncomputable def partialPrimeSum (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, if p ≤ n ∧ ¬ p ∣ n.centralBinom then (1 : ℝ) / (p : ℝ) else 0

/-- Sum interchange for `partialPrimeSum S n` over `n ∈ [1, x]`. -/
private lemma sum_partialPrimeSum_eq (S : Finset ℕ) (x : ℕ)
    (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ x) :
    ∑ n ∈ Finset.Icc 1 x, partialPrimeSum S n =
      ∑ p ∈ S, (1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ) := by
  unfold partialPrimeSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have ⟨hp1, hpx⟩ := hS p hp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  unfold goodCount
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- For `1 ≤ n ≤ x`, `sumInvPrimesNotDvdCentralBinom n` equals the `partialPrimeSum` over odd primes
`3 ≤ p ≤ x`. -/
private lemma f_eq_partialPrimeSum_odd {n x : ℕ} (hn1 : 1 ≤ n) (hnx : n ≤ x) :
    sumInvPrimesNotDvdCentralBinom n =
      partialPrimeSum ((Finset.Icc 3 x).filter Nat.Prime) n := by
  have hlhs : sumInvPrimesNotDvdCentralBinom n =
      ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom), (1 : ℝ) / (p : ℝ) := by
    unfold sumInvPrimesNotDvdCentralBinom
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> by_cases hd : p ∣ n.centralBinom <;> simp [hp, hd]
  have hrhs : partialPrimeSum ((Finset.Icc 3 x).filter Nat.Prime) n =
      ∑ p ∈ ((Finset.Icc 3 x).filter Nat.Prime).filter (fun p => p ≤ n ∧ ¬ p ∣ n.centralBinom),
        (1 : ℝ) / (p : ℝ) := by
    unfold partialPrimeSum
    exact (Finset.sum_filter (fun p => p ≤ n ∧ ¬ p ∣ n.centralBinom)
      (fun p => (1 : ℝ) / (p : ℝ))).symm
  rw [hlhs, hrhs]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hpn⟩, hprime, hndvd⟩
    have hp3 : 3 ≤ p := by
      have hp2 := hprime.two_le
      by_contra hlt
      have : p = 2 := by omega
      subst this
      exact hndvd (two_dvd_centralBinom hn1)
    exact ⟨⟨⟨hp3, le_trans hpn hnx⟩, hprime⟩, hpn, hndvd⟩
  · rintro ⟨⟨⟨hp3, _⟩, hprime⟩, hpn, hndvd⟩
    exact ⟨⟨by omega, hpn⟩, hprime, hndvd⟩

/-- Sum interchange for `sumInvPrimesNotDvdCentralBinom n` over `n ∈ [1, x]`. -/
private lemma sum_f_eq_sum_goodCount (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n =
      ∑ p ∈ (Finset.Icc 3 x).filter Nat.Prime, (1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ) := by
  have hfg : ∀ n ∈ Finset.Icc 1 x,
      sumInvPrimesNotDvdCentralBinom n =
        partialPrimeSum ((Finset.Icc 3 x).filter Nat.Prime) n := fun n hn =>
    f_eq_partialPrimeSum_odd (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  rw [Finset.sum_congr rfl hfg]
  exact sum_partialPrimeSum_eq _ x fun p hp => by
    have := (Finset.mem_filter.mp hp).1
    simp only [Finset.mem_Icc] at this
    omega

/-- Tiny primes `3 ≤ p ≤ ⌊log x⌋₊`. -/
private noncomputable def tinyPrimes (x : ℕ) : Finset ℕ :=
  (Finset.Icc 3 ⌊Real.log (x : ℝ)⌋₊).filter Nat.Prime

/-- Medium tail primes `⌊log x⌋₊ < p ≤ ⌊x ^ (1 / 2 ^ J)⌋₊`. -/
private noncomputable def medPrimes (J x : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.log (x : ℝ)⌋₊ ⌊(x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ))⌋₊).filter Nat.Prime

/-- Eventually `(Real.log (Real.log x)) ^ 2 / Real.log x → 0`, hence
`2 + 12 * log (log x) ≤ log x / log (log x)`. -/
private lemma eventually_tiny_exp_bound :
    ∀ᶠ x : ℕ in atTop,
      (3 : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ (x : ℝ) ∧
      2 + 12 * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hsmall : Tendsto (fun t : ℝ => Real.log t / t ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    exact this.tendsto_div_nhds_zero
  have hsq : Tendsto (fun x : ℕ => (Real.log (Real.log (x : ℝ))) ^ 2 / Real.log (x : ℝ))
      atTop (𝓝 0) := by
    have hcomp : Tendsto (fun x : ℕ => (Real.log (Real.log (x : ℝ)) /
        (Real.log (x : ℝ)) ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
      (hsmall.comp hlog).pow 2
    rw [zero_pow (by norm_num)] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with x hx
    rw [div_pow, ← Real.rpow_natCast ((Real.log (x : ℝ)) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hx.le]
    norm_num
  filter_upwards [hlog.eventually_ge_atTop 3, hll.eventually_ge_atTop 1,
      hsq.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 14 by norm_num)),
      eventually_gt_atTop 0] with x hx3 hll1 hq hx0
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  refine ⟨hx3, by linarith [Real.log_le_sub_one_of_pos hxR], ?_⟩
  have h14 : 14 * (Real.log (Real.log (x : ℝ))) ^ 2 < Real.log (x : ℝ) :=
    (div_lt_iff₀ (by linarith)).mp hq |> fun h => by linarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- First and second moment of tiny primes `3 ≤ p ≤ log x` both vanish as `x → ∞`. -/
private lemma tendsto_tinyPrimes_moments :
    Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
      partialPrimeSum (tinyPrimes x) n) atTop (𝓝 0) ∧
    Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
      partialPrimeSum (tinyPrimes x) n ^ 2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ x : ℕ in atTop,
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n ≤
        2 / (Real.log (x : ℝ)) ^ 2 ∧
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n ^ 2 ≤
        2 / Real.log (x : ℝ) := by
    filter_upwards [eventually_tiny_exp_bound, eventually_gt_atTop 0] with x ⟨hx3, hlog_le, hexp⟩ hx0
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos (by linarith)
    -- Pointwise bound `partialPrimeSum (tinyPrimes x) n ≤ log x`
    have hpw : ∀ n, partialPrimeSum (tinyPrimes x) n ≤ Real.log (x : ℝ) := by
      intro n
      unfold partialPrimeSum
      calc ∑ p ∈ tinyPrimes x, (if p ≤ n ∧ ¬ p ∣ n.centralBinom then (1 : ℝ) / (p : ℝ) else 0)
          ≤ ∑ p ∈ tinyPrimes x, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            split_ifs
            · have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
              exact div_le_one_of_le₀ this (by positivity)
            · norm_num
        _ = ((tinyPrimes x).card : ℝ) := by simp
        _ ≤ (⌊Real.log (x : ℝ)⌋₊ : ℝ) := by
            have hsub : tinyPrimes x ⊆ Finset.Icc 1 ⌊Real.log (x : ℝ)⌋₊ := by
              intro p hp
              have := (Finset.mem_filter.mp hp).1
              simp only [Finset.mem_Icc] at this ⊢; omega
            have hcard := Finset.card_le_card hsub
            rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
            exact_mod_cast hcard
        _ ≤ Real.log (x : ℝ) := Nat.floor_le hlog_pos.le
    -- Each prime `p ∈ tinyPrimes x` satisfies `goodCount p x / x ≤ 2 / (log x)^3`
    have hgc : ∀ p ∈ tinyPrimes x,
        (goodCount p x : ℝ) / (x : ℝ) ≤ 2 / (Real.log (x : ℝ)) ^ 3 := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_prime : p.Prime := hp_mem.2
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp_mem.1).1
      have hp_le_log : (p : ℝ) ≤ Real.log (x : ℝ) :=
        (Nat.le_floor_iff hlog_pos.le).mp (Finset.mem_Icc.mp hp_mem.1).2
      have hp2 : p ≠ 2 := by omega
      have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
      have hlog_p_le : Real.log (p : ℝ) ≤ Real.log (Real.log (x : ℝ)) :=
        Real.log_le_log (by positivity) hp_le_log
      set k := Nat.log p x
      have hk_ge2 : 2 ≤ k := by
        have hlt : x < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp_prime.one_lt x
        have hltR : (x : ℝ) < (p : ℝ) ^ (k + 1) := by exact_mod_cast hlt
        have hlog_lt : Real.log (x : ℝ) < ((k : ℝ) + 1) * Real.log (p : ℝ) := by
          have := Real.log_lt_log hxpos hltR
          rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
        have hratio : Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)) ≤
            Real.log (x : ℝ) / Real.log (p : ℝ) :=
          div_le_div_of_nonneg_left hlog_pos.le hlog_p_pos hlog_p_le
        have hlt' : Real.log (x : ℝ) / Real.log (p : ℝ) < (k : ℝ) + 1 :=
          (div_lt_iff₀ hlog_p_pos).mpr hlog_lt
        have : (2 : ℝ) < (k : ℝ) + 1 := by linarith
        exact_mod_cast (show 1 < k by
          have : (1 : ℝ) < (k : ℝ) := by linarith
          exact_mod_cast this)
      set m := k - 1
      have hm1 : m + 1 = k := by omega
      have hpm1 : p ^ (m + 1) ≤ x := by
        rw [hm1]; exact Nat.pow_log_le_self p hx0.ne'
      have hstep := goodCount_div_le_two_thirds hp_prime hp2 hpm1
      have hm_ge : 12 * Real.log (Real.log (x : ℝ)) ≤ (m : ℝ) := by
        have hlt : x < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp_prime.one_lt x
        have hltR : (x : ℝ) < (p : ℝ) ^ (k + 1) := by exact_mod_cast hlt
        have hlog_lt : Real.log (x : ℝ) < ((k : ℝ) + 1) * Real.log (p : ℝ) := by
          have := Real.log_lt_log hxpos hltR
          rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
        have hratio : Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)) ≤
            Real.log (x : ℝ) / Real.log (p : ℝ) :=
          div_le_div_of_nonneg_left hlog_pos.le hlog_p_pos hlog_p_le
        have hlt' : Real.log (x : ℝ) / Real.log (p : ℝ) < (k : ℝ) + 1 :=
          (div_lt_iff₀ hlog_p_pos).mpr hlog_lt
        have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by
          have : m + 1 = k := hm1
          have : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hpow_le : ((2 : ℝ) / 3) ^ m ≤ 1 / (Real.log (x : ℝ)) ^ 3 := by
        have h32 : (1 : ℝ) ≤ 4 * Real.log (3 / 2 : ℝ) := by
          have h1 : Real.exp 1 < (3 / 2 : ℝ) ^ 4 := by
            have := Real.exp_one_lt_d9
            norm_num at this ⊢
            linarith
          have h2 := Real.log_lt_log (Real.exp_pos 1) h1
          rw [Real.log_exp, Real.log_pow] at h2
          push_cast at h2
          linarith
        have hlog_lhs : Real.log (((2 : ℝ) / 3) ^ m) ≤ Real.log (1 / (Real.log (x : ℝ)) ^ 3) := by
          rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num),
            Real.log_div one_ne_zero (pow_pos hlog_pos 3).ne', Real.log_one, zero_sub,
            Real.log_pow]
          have hlog32 : Real.log 2 - Real.log 3 = -Real.log (3 / 2 : ℝ) := by
            rw [Real.log_div (by norm_num) (by norm_num)]; ring
          rw [hlog32]
          push_cast
          nlinarith
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_lhs
      calc (goodCount p x : ℝ) / (x : ℝ)
          ≤ 2 * ((2 : ℝ) / 3) ^ m := hstep
        _ ≤ 2 * (1 / (Real.log (x : ℝ)) ^ 3) := by gcongr
        _ = 2 / (Real.log (x : ℝ)) ^ 3 := by ring
    have hfirst : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
        partialPrimeSum (tinyPrimes x) n ≤ 2 / (Real.log (x : ℝ)) ^ 2 := by
      rw [sum_partialPrimeSum_eq _ x fun p hp => by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1)
        refine ⟨by omega, ?_⟩
        exact_mod_cast le_trans (Nat.floor_le hlog_pos.le) hlog_le |> fun h =>
          le_trans (show (p : ℝ) ≤ (⌊Real.log (x : ℝ)⌋₊ : ℝ) by exact_mod_cast h1.2) h]
      rw [Finset.mul_sum]
      calc ∑ p ∈ tinyPrimes x, (1 : ℝ) / (x : ℝ) * ((1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ))
          = ∑ p ∈ tinyPrimes x, (1 : ℝ) / (p : ℝ) * ((goodCount p x : ℝ) / (x : ℝ)) := by
            refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ ∑ p ∈ tinyPrimes x, (1 : ℝ) * (2 / (Real.log (x : ℝ)) ^ 3) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            have h1p : (1 : ℝ) / (p : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by positivity)
            exact mul_le_mul h1p (hgc p hp) (by positivity) (by norm_num)
        _ = ((tinyPrimes x).card : ℝ) * (2 / (Real.log (x : ℝ)) ^ 3) := by simp
        _ ≤ Real.log (x : ℝ) * (2 / (Real.log (x : ℝ)) ^ 3) := by
            gcongr
            have hsub : tinyPrimes x ⊆ Finset.Icc 1 ⌊Real.log (x : ℝ)⌋₊ := by
              intro p hp
              have := (Finset.mem_filter.mp hp).1
              simp only [Finset.mem_Icc] at this ⊢; omega
            have hcard := Finset.card_le_card hsub
            rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
            exact (show ((tinyPrimes x).card : ℝ) ≤ (⌊Real.log (x : ℝ)⌋₊ : ℝ) by
              exact_mod_cast hcard).trans (Nat.floor_le hlog_pos.le)
        _ = 2 / (Real.log (x : ℝ)) ^ 2 := by field_simp [hlog_pos.ne']
    have hsecond : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
        partialPrimeSum (tinyPrimes x) n ^ 2 ≤ 2 / Real.log (x : ℝ) := by
      have hsq_le : ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n ^ 2 ≤
          Real.log (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have hnn : 0 ≤ partialPrimeSum (tinyPrimes x) n :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have := hpw n
        nlinarith
      calc (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n ^ 2
          ≤ (1 : ℝ) / (x : ℝ) * (Real.log (x : ℝ) *
              ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = Real.log (x : ℝ) * ((1 : ℝ) / (x : ℝ) *
              ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n) := by ring
        _ ≤ Real.log (x : ℝ) * (2 / (Real.log (x : ℝ)) ^ 2) := by gcongr
        _ = 2 / Real.log (x : ℝ) := by field_simp [hlog_pos.ne']
    exact ⟨hfirst, hsecond⟩
  have hlim1 : Tendsto (fun x : ℕ => 2 / (Real.log (x : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp hlog).pow 2).const_mul 2
  have hlim2 : Tendsto (fun x : ℕ => 2 / Real.log (x : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlog).const_mul 2
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
      (hbound.mono fun x hx => hx.1) hlim1
  · refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (hbound.mono fun x hx => hx.2) hlim2

/-- Uniform dyadic tail bounds for medium tail primes `log x < p ≤ x ^ (1 / 2^J)`
(both first and second moment!). -/
private lemma eventually_medPrimes_moments (J : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n ≤
        12 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) ∧
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n ^ 2 ≤
        240 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [hlog.eventually_ge_atTop 3, hll.eventually_ge_atTop 42,
      eventually_gt_atTop 1] with x hx3 hll42 hx1
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  -- Choose `L` so `x ^ (1 / 2 ^ (J + L)) ≤ log x`
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + L) : ℕ)) ≤ Real.log (x : ℝ) := by
    have ht : Tendsto (fun L : ℕ => Real.log (x : ℝ) / (2 : ℝ) ^ (J + L)) atTop (𝓝 0) := by
      have : Tendsto (fun L : ℕ => (1 / 2 : ℝ) ^ L) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := this.const_mul (Real.log (x : ℝ) / (2 : ℝ) ^ J)
      rw [mul_zero] at h2
      refine h2.congr fun L => ?_
      rw [pow_add, one_div_pow]; ring
    obtain ⟨L, hL⟩ := (ht.eventually (Iic_mem_nhds hll_pos)).exists
    refine ⟨L, ?_⟩
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hxpos _) hlog_pos, Real.log_rpow hxpos]
    push_cast at hL ⊢
    linarith [show (1 : ℝ) / (2 : ℝ) ^ (J + L) * Real.log (x : ℝ) =
      Real.log (x : ℝ) / (2 : ℝ) ^ (J + L) by ring]
  -- Define dyadic blocks `B t` for `t ∈ range L`
  let B : ℕ → Finset ℕ := fun t =>
    (Finset.Ioc
      ⌊max (Real.log (x : ℝ)) ((x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t + 1) : ℕ)))⌋₊
      ⌊(x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t) : ℕ))⌋₊).filter Nat.Prime
  -- Coverage: `medPrimes J x ⊆ (Finset.range L).biUnion B`
  have hcov : medPrimes J x ⊆ (Finset.range L).biUnion B := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := hp_mem.2
    have hp_lo : ⌊Real.log (x : ℝ)⌋₊ < p := (Finset.mem_Ioc.mp hp_mem.1).1
    have hp_hi : p ≤ ⌊(x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ))⌋₊ := (Finset.mem_Ioc.mp hp_mem.1).2
    have hlog_lt_p : Real.log (x : ℝ) < (p : ℝ) := (Nat.floor_lt hlog_pos.le).mp hp_lo
    have hex : ∃ t < L, (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t + 1) : ℕ)) < (p : ℝ) ∧
        (p : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t) : ℕ)) := by
      -- Take largest `t < L` such that `p ≤ x ^ (1 / 2 ^ (J + t))`
      have h0 : (p : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + 0) : ℕ)) := by
        simpa using (Nat.le_floor_iff (by positivity)).mp hp_hi
      have hL_lt : (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + L) : ℕ)) < (p : ℝ) := lt_of_le_of_lt hL hlog_lt_p
      -- Induction on `L` to find the crossing index
      clear hL
      induction L with
      | zero => exfalso; linarith
      | succ L' ih =>
        by_cases hmid : (p : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + L') : ℕ))
        · exact ⟨L', Nat.lt_succ_self L', hL_lt, hmid⟩
        · push Not at hmid
          obtain ⟨t, ht, h1, h2⟩ := ih hmid
          exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2⟩
    obtain ⟨t, htL, h1, h2⟩ := hex
    rw [Finset.mem_biUnion]
    refine ⟨t, Finset.mem_range.mpr htL, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, Nat.le_floor h2⟩, hp_prime⟩
    exact (Nat.floor_lt (by positivity)).mpr (max_lt hlog_lt_p h1)
  -- Per-block sum of `1 / p` is at most `2`
  have hB_inv_le : ∀ t, ∑ p ∈ B t, (1 : ℝ) / (p : ℝ) ≤ 2 := by
    intro t
    set A := max (Real.log (x : ℝ)) ((x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t + 1) : ℕ)))
    set U := (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t) : ℕ))
    by_cases hAU : A ≤ U
    · have hA2 : 2 ≤ A := le_trans (by linarith) (le_max_left _ _)
      have hm := mertens_second_real hA2 hAU
      have hsum_eq : ∑ p ∈ B t, (1 : ℝ) / (p : ℝ) = sumInvPrimesReal A U := rfl
      rw [hsum_eq]
      have hlogA_ge_ll : Real.log (Real.log (x : ℝ)) ≤ Real.log A :=
        Real.log_le_log hlog_pos (le_max_left _ _)
      have hlog_ratio : Real.log U / Real.log A ≤ 2 := by
        have hlogA_ge_pow : Real.log (x : ℝ) / (2 ^ (J + t + 1) : ℕ) ≤ Real.log A := by
          have hle : Real.log ((x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t + 1) : ℕ))) ≤ Real.log A :=
            Real.log_le_log (Real.rpow_pos_of_pos hxpos _)
              (le_max_right (Real.log (x : ℝ)) ((x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t + 1) : ℕ))))
          rw [Real.log_rpow hxpos] at hle
          linarith [show (1 : ℝ) / (2 ^ (J + t + 1) : ℕ) * Real.log (x : ℝ) =
            Real.log (x : ℝ) / (2 ^ (J + t + 1) : ℕ) by ring]
        have hlogU : Real.log U = Real.log (x : ℝ) / (2 ^ (J + t) : ℕ) := by
          rw [Real.log_rpow hxpos]; ring
        rw [hlogU, div_le_iff₀ (Real.log_pos (by linarith))]
        have : 2 * (Real.log (x : ℝ) / (2 ^ (J + t + 1) : ℕ)) =
            Real.log (x : ℝ) / (2 ^ (J + t) : ℕ) := by
          push_cast; rw [pow_succ]; ring
        linarith
      have hloglog : Real.log (Real.log U / Real.log A) ≤ Real.log 2 :=
        Real.log_le_log (div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))) hlog_ratio
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have herr : 42 / Real.log A ≤ 1 := by
        rw [div_le_one (Real.log_pos (by linarith))]
        linarith
      have hupper : sumInvPrimesReal A U ≤
          Real.log (Real.log U / Real.log A) + 42 / Real.log A :=
        (abs_le.mp hm).2 |> fun h => by linarith
      linarith
    · push Not at hAU
      have hempty : B t = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hIoc := (Finset.mem_filter.mp hp).1
        have h1 : ⌊A⌋₊ < p := (Finset.mem_Ioc.mp hIoc).1
        have h2 : p ≤ ⌊U⌋₊ := (Finset.mem_Ioc.mp hIoc).2
        have hmono : ⌊U⌋₊ ≤ ⌊A⌋₊ := Nat.floor_mono hAU.le
        omega
      rw [hempty, Finset.sum_empty]; norm_num
  -- Per-block first and second moment bounds
  have hB_moments : ∀ t,
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n ≤
        4 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1) ∧
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n ^ 2 ≤
        8 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1) := by
    intro t
    have hpw : ∀ n, partialPrimeSum (B t) n ≤ 2 := by
      intro n
      unfold partialPrimeSum
      calc ∑ p ∈ B t, (if p ≤ n ∧ ¬ p ∣ n.centralBinom then (1 : ℝ) / (p : ℝ) else 0)
          ≤ ∑ p ∈ B t, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum fun p _ => by split_ifs; exact le_rfl; positivity
        _ ≤ 2 := hB_inv_le t
    have hB_le_x : ∀ p ∈ B t, 1 ≤ p ∧ p ≤ x := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have hp_prime := hp_mem.2
      have h2 := (Finset.mem_Ioc.mp hp_mem.1).2
      have hU_le : (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t) : ℕ)) ≤ (x : ℝ) := by
        have h2pow_ge1 : (1 : ℝ) ≤ ((2 ^ (J + t) : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow (J + t) 2 (by decide)
        calc (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t) : ℕ))
            ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega))
                (div_le_one_of_le₀ h2pow_ge1 (by positivity))
          _ = (x : ℝ) := Real.rpow_one _
      refine ⟨hp_prime.pos, ?_⟩
      have : (p : ℝ) ≤ (x : ℝ) := ((Nat.le_floor_iff (by positivity)).mp h2).trans hU_le
      exact_mod_cast this
    have hfirst : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n ≤
        4 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1) := by
      rw [sum_partialPrimeSum_eq _ x hB_le_x, Finset.mul_sum]
      calc ∑ p ∈ B t, (1 : ℝ) / (x : ℝ) * ((1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ))
          = ∑ p ∈ B t, (1 : ℝ) / (p : ℝ) * ((goodCount p x : ℝ) / (x : ℝ)) := by
            refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ ∑ p ∈ B t, (1 : ℝ) / (p : ℝ) * (2 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hp_mem := Finset.mem_filter.mp hp
            have hp_prime := hp_mem.2
            have hp_gt2 : 2 < p := by
              have h1 := (Finset.mem_Ioc.mp hp_mem.1).1
              have hfl : 3 ≤ ⌊max (Real.log (x : ℝ)) ((x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t + 1) : ℕ)))⌋₊ :=
                Nat.le_floor (le_trans hx3 (le_max_left _ _))
              omega
            have hp_le_U : (p : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t) : ℕ)) :=
              (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hp_mem.1).2
            have hpow_le : p ^ (2 ^ (J + t)) ≤ x := by
              have hR : (p : ℝ) ^ (2 ^ (J + t)) ≤ (x : ℝ) := by
                calc (p : ℝ) ^ (2 ^ (J + t))
                    ≤ ((x : ℝ) ^ ((1 : ℝ) / (2 ^ (J + t) : ℕ))) ^ (2 ^ (J + t)) :=
                      pow_le_pow_left₀ (by positivity) hp_le_U _
                  _ = (x : ℝ) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
                      have hne : ((2 ^ (J + t) : ℕ) : ℝ) ≠ 0 := by positivity
                      rw [one_div_mul_cancel hne, Real.rpow_one]
              exact_mod_cast hR
            have hpow_succ : p ^ ((2 ^ (J + t) - 1) + 1) ≤ x := by
              have h1 : 1 ≤ 2 ^ (J + t) := Nat.one_le_pow _ 2 (by decide)
              rwa [Nat.sub_add_cancel h1]
            exact goodCount_div_le_two_thirds hp_prime (by omega) hpow_succ
        _ = (∑ p ∈ B t, (1 : ℝ) / (p : ℝ)) * (2 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1)) := by
            rw [← Finset.sum_mul]
        _ ≤ 2 * (2 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1)) := by
            gcongr; exact hB_inv_le t
        _ = 4 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1) := by ring
    have hsecond : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n ^ 2 ≤
        8 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1) := by
      have hsq : ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n ^ 2 ≤
          2 * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have hnn : 0 ≤ partialPrimeSum (B t) n :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have := hpw n
        nlinarith
      calc (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n ^ 2
          ≤ 2 * ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n) := by
            have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 / (x : ℝ) by positivity)
            linarith
        _ ≤ 2 * (4 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1)) := by gcongr
        _ = 8 * ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1) := by ring
    exact ⟨hfirst, hsecond⟩
  -- Pointwise domination `partialPrimeSum (medPrimes J x) n ≤ ∑ t ∈ range L, partialPrimeSum (B t) n`
  have hdom : ∀ n, partialPrimeSum (medPrimes J x) n ≤
      ∑ t ∈ Finset.range L, partialPrimeSum (B t) n := by
    intro n
    unfold partialPrimeSum
    calc ∑ p ∈ medPrimes J x, (if p ≤ n ∧ ¬ p ∣ n.centralBinom then (1 : ℝ) / (p : ℝ) else 0)
        ≤ ∑ p ∈ (Finset.range L).biUnion B,
            (if p ≤ n ∧ ¬ p ∣ n.centralBinom then (1 : ℝ) / (p : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by split_ifs <;> positivity
      _ ≤ ∑ t ∈ Finset.range L, ∑ p ∈ B t,
            (if p ≤ n ∧ ¬ p ∣ n.centralBinom then (1 : ℝ) / (p : ℝ) else 0) :=
          sum_biUnion_le_of_nonneg fun _ => by split_ifs <;> positivity
  -- Helper exponent inequality `2 ^ (J + t) - 1 ≥ (2 ^ J - 1) + t`
  have hexp_ge : ∀ t : ℕ, (2 ^ J - 1) + t ≤ 2 ^ (J + t) - 1 := by
    intro t
    have h1 : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by decide)
    have h2 : 2 ^ J + t ≤ 2 ^ (J + t) := by
      induction t with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc J k 1, pow_succ]
        have : 1 ≤ 2 ^ (J + k) := Nat.one_le_pow _ 2 (by decide)
        omega
    omega
  have hpow_step : ∀ t : ℕ,
      ((2 : ℝ) / 3) ^ (2 ^ (J + t) - 1) ≤ ((2 : ℝ) / 3) ^ (2 ^ J - 1) * ((2 : ℝ) / 3) ^ t := by
    intro t
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hexp_ge t)
  -- Geometric series helper `∑ t ∈ range L, r ^ t ≤ 1 / (1 - r)` for `0 ≤ r < 1`
  have hgeom : ∀ (r : ℝ), 0 ≤ r → r < 1 → ∑ t ∈ Finset.range L, r ^ t ≤ 1 / (1 - r) := by
    intro r hr0 hr1
    rw [geom_sum_eq (ne_of_lt hr1)]
    have heq : (r ^ L - 1) / (r - 1) = (1 - r ^ L) / (1 - r) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 L]) (by linarith)
  constructor
  · -- First moment
    calc (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n
        ≤ (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
            ∑ t ∈ Finset.range L, partialPrimeSum (B t) n := by
          gcongr with n _
          exact hdom n
      _ = ∑ t ∈ Finset.range L,
            ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ t ∈ Finset.range L, 4 * (((2 : ℝ) / 3) ^ (2 ^ J - 1) * ((2 : ℝ) / 3) ^ t) := by
          refine Finset.sum_le_sum fun t _ => (hB_moments t).1.trans ?_
          gcongr; exact hpow_step t
      _ = 4 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) * ∑ t ∈ Finset.range L, ((2 : ℝ) / 3) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ 4 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) * (1 / (1 - (2 : ℝ) / 3)) := by
          gcongr; exact hgeom (2 / 3) (by norm_num) (by norm_num)
      _ = 12 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) := by ring
  · -- Second moment via weighted Cauchy–Schwarz with weight `(5 / 6) ^ t`
    have hcs_pw : ∀ n, (partialPrimeSum (medPrimes J x) n) ^ 2 ≤
        6 * ∑ t ∈ Finset.range L, (partialPrimeSum (B t) n) ^ 2 / ((5 : ℝ) / 6) ^ t := by
      intro n
      have hnn : 0 ≤ partialPrimeSum (medPrimes J x) n :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have h1 : (partialPrimeSum (medPrimes J x) n) ^ 2 ≤
          (∑ t ∈ Finset.range L, partialPrimeSum (B t) n) ^ 2 :=
        pow_le_pow_left₀ hnn (hdom n) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L)
        (fun t => Real.sqrt (((5 : ℝ) / 6) ^ t))
        (fun t => partialPrimeSum (B t) n / Real.sqrt (((5 : ℝ) / 6) ^ t))
      have hlhs : ∑ t ∈ Finset.range L,
          Real.sqrt (((5 : ℝ) / 6) ^ t) *
            (partialPrimeSum (B t) n / Real.sqrt (((5 : ℝ) / 6) ^ t)) =
          ∑ t ∈ Finset.range L, partialPrimeSum (B t) n := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hpos : 0 < Real.sqrt (((5 : ℝ) / 6) ^ t) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hpos.ne']
      have hrhs1 : ∑ t ∈ Finset.range L, (Real.sqrt (((5 : ℝ) / 6) ^ t)) ^ 2 =
          ∑ t ∈ Finset.range L, ((5 : ℝ) / 6) ^ t := by
        refine Finset.sum_congr rfl fun t _ => Real.sq_sqrt (by positivity)
      have hrhs2 : ∑ t ∈ Finset.range L,
          (partialPrimeSum (B t) n / Real.sqrt (((5 : ℝ) / 6) ^ t)) ^ 2 =
          ∑ t ∈ Finset.range L, (partialPrimeSum (B t) n) ^ 2 / ((5 : ℝ) / 6) ^ t := by
        refine Finset.sum_congr rfl fun t _ => by
          rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [hlhs, hrhs1, hrhs2] at hcs
      have h56 : ∑ t ∈ Finset.range L, ((5 : ℝ) / 6) ^ t ≤ 6 := by
        calc _ ≤ 1 / (1 - (5 : ℝ) / 6) := hgeom (5 / 6) (by norm_num) (by norm_num)
          _ = 6 := by norm_num
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range L,
          (partialPrimeSum (B t) n) ^ 2 / ((5 : ℝ) / 6) ^ t :=
        Finset.sum_nonneg fun _ _ => by positivity
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right h56 hsum_nn))
    calc (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n ^ 2
        ≤ (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
            (6 * ∑ t ∈ Finset.range L, (partialPrimeSum (B t) n) ^ 2 / ((5 : ℝ) / 6) ^ t) := by
          gcongr with n _
          exact hcs_pw n
      _ = 6 * ∑ t ∈ Finset.range L,
            ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (B t) n ^ 2) /
              ((5 : ℝ) / 6) ^ t := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm ((1 : ℝ) / (x : ℝ)) 6,
            mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_div]; ring
      _ ≤ 6 * ∑ t ∈ Finset.range L,
            (8 * (((2 : ℝ) / 3) ^ (2 ^ J - 1) * ((2 : ℝ) / 3) ^ t)) / ((5 : ℝ) / 6) ^ t := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by norm_num)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact (hB_moments t).2.trans (mul_le_mul_of_nonneg_left (hpow_step t) (by norm_num))
      _ = 48 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) * ∑ t ∈ Finset.range L, ((4 : ℝ) / 5) ^ t := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have : ((2 : ℝ) / 3) ^ t / ((5 : ℝ) / 6) ^ t = ((4 : ℝ) / 5) ^ t := by
            rw [← div_pow]; norm_num
          calc 6 * (8 * (((2 : ℝ) / 3) ^ (2 ^ J - 1) * ((2 : ℝ) / 3) ^ t) / ((5 : ℝ) / 6) ^ t)
              = 48 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) * (((2 : ℝ) / 3) ^ t / ((5 : ℝ) / 6) ^ t) := by
                ring
            _ = 48 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) * ((4 : ℝ) / 5) ^ t := by rw [this]
      _ ≤ 48 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) * (1 / (1 - (4 : ℝ) / 5)) := by
          gcongr; exact hgeom (4 / 5) (by norm_num) (by norm_num)
      _ = 240 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) := by ring

end SeriesAndTail

/-! ## Section 4: First moment (`erdos_377.variants.limit.i`) -/

section FirstMoment

/-- Core bulk prime block for index `k`: primes in `((2x)^(1/(k+1)), (x/M)^(1/k)]`. -/
private noncomputable def coreBlock (M : ℝ) (x k : ℕ) : Finset ℕ :=
  (Finset.Ioc
    ⌊(2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1))⌋₊
    ⌊((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime

/-- Union of core bulk blocks for `1 ≤ k ≤ K`. -/
private noncomputable def corePrimes (K : ℕ) (M : ℝ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).biUnion (coreBlock M x)

/-- Edge strip primes in `(x^(1/(K+1)), x] \ corePrimes K M x`. -/
private noncomputable def edgePrimes (K : ℕ) (M : ℝ) (x : ℕ) : Finset ℕ :=
  ((Finset.Ioc ⌊(x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))⌋₊ x).filter Nat.Prime) \ corePrimes K M x

/-- Pairwise disjointness of `coreBlock M x k` for `1 ≤ k ≤ K` (when `M ≥ 1`, `x ≥ 1`). -/
private lemma coreBlock_pairwiseDisjoint {K : ℕ} {M : ℝ} (hM : 1 ≤ M) {x : ℕ} (hx : 1 ≤ x) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) (coreBlock M x) := by
  intro k₁ hk₁ k₂ hk₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1)
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1)
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hk₂ hk₁ hne.symm hp₂ hp₁ h2 h1 (by omega)
  have hk₁1 : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
  have hk₁_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
  have hp_gt : (2 * (x : ℝ)) ^ ((1 : ℝ) / ((k₁ : ℝ) + 1)) < (p : ℝ) :=
    (Nat.floor_lt (by positivity)).mp h1.1
  have hp_le : (p : ℝ) ≤ ((x : ℝ) / M) ^ ((1 : ℝ) / (k₂ : ℝ)) :=
    (Nat.le_floor_iff (by positivity)).mp h2.2
  have hcmp : ((x : ℝ) / M) ^ ((1 : ℝ) / (k₂ : ℝ)) ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / ((k₁ : ℝ) + 1)) := by
    have hxm_le : (x : ℝ) / M ≤ 2 * (x : ℝ) := by
      have : (x : ℝ) / M ≤ (x : ℝ) := div_le_self (by linarith) hM
      linarith
    calc ((x : ℝ) / M) ^ ((1 : ℝ) / (k₂ : ℝ))
        ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / (k₂ : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hxm_le (by positivity)
      _ ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / ((k₁ : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (one_div_le_one_div_of_le (by positivity) hk₁_le)
  linarith

/-- Total reciprocal sum over `edgePrimes K M x` tends to `0` as `x → ∞`. -/
private lemma tendsto_sum_inv_edgePrimes (K : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    Tendsto (fun x : ℕ => ∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ)) atTop (𝓝 0) := by
  have hcov : ∀ x ≥ 1,
      ∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 K,
          (sumInvPrimesReal ((x : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)))
            ((2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1))) +
           sumInvPrimesReal (((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ)))
            ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) := by
    intro x hx
    have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    let strip1 : ℕ → Finset ℕ := fun k =>
      (Finset.Ioc ⌊(x : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1))⌋₊
        ⌊(2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1))⌋₊).filter Nat.Prime
    let strip2 : ℕ → Finset ℕ := fun k =>
      (Finset.Ioc ⌊((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ))⌋₊
        ⌊(x : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime
    have hsub : edgePrimes K M x ⊆ (Finset.Icc 1 K).biUnion (fun k => strip1 k ∪ strip2 k) := by
      intro p hp
      simp only [edgePrimes, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨⟨hgt, hle⟩, hp_prime⟩, hnotcore⟩
      have hp_gt : (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) < (p : ℝ) :=
        (Nat.floor_lt (by positivity)).mp hgt
      have hp_le_x : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hle
      -- Find `k ∈ [1, K]` with `x ^ (1 / (k + 1)) < p ≤ x ^ (1 / k)`
      have hex : ∃ k ∈ Finset.Icc 1 K,
          (x : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) < (p : ℝ) ∧
          (p : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        clear hnotcore hgt
        induction K with
        | zero =>
          simp at hp_gt
          linarith
        | succ K' ih =>
          by_cases hmid : (x : ℝ) ^ ((1 : ℝ) / ((K' : ℝ) + 1)) < (p : ℝ)
          · by_cases hK'0 : K' = 0
            · subst hK'0
              simp at hmid
              linarith
            · obtain ⟨k, hk, h1, h2⟩ := ih hmid
              exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
                have := (Finset.mem_Icc.mp hk).2; omega⟩, h1, h2⟩
          · push Not at hmid
            refine ⟨K' + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_, ?_⟩
            · exact hp_gt
            · push_cast; exact hmid
      obtain ⟨k, hk, h1, h2⟩ := hex
      rw [Finset.mem_biUnion]
      refine ⟨k, hk, ?_⟩
      simp only [Finset.mem_union, strip1, strip2, Finset.mem_filter, Finset.mem_Ioc]
      by_cases hlow : p ≤ ⌊(2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1))⌋₊
      · exact Or.inl ⟨⟨(Nat.floor_lt (by positivity)).mpr h1, hlow⟩, hp_prime⟩
      · push Not at hlow
        have hhigh : ⌊((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p := by
          by_contra hle_core
          push Not at hle_core
          apply hnotcore
          rw [corePrimes, Finset.mem_biUnion]
          exact ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlow, hle_core⟩, hp_prime⟩⟩
        exact Or.inr ⟨⟨hhigh, Nat.le_floor h2⟩, hp_prime⟩
    calc ∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 K).biUnion (fun k => strip1 k ∪ strip2 k), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ strip1 k ∪ strip2 k, (1 : ℝ) / (p : ℝ) :=
          sum_biUnion_le_of_nonneg fun _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            (∑ p ∈ strip1 k, (1 : ℝ) / (p : ℝ) + ∑ p ∈ strip2 k, (1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact sum_union_le_of_nonneg fun _ => by positivity
      _ = _ := rfl
  have hlim : Tendsto (fun x : ℕ =>
      ∑ k ∈ Finset.Icc 1 K,
        (sumInvPrimesReal ((x : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)))
          ((2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1))) +
         sumInvPrimesReal (((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ)))
          ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ))))) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ k ∈ Finset.Icc 1 K, ((0 : ℝ) + 0) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have ht1 := mertens_power_interval_tendsto (c₁ := 1) (c₂ := 2)
      (α := 1 / ((k : ℝ) + 1)) (β := 1 / ((k : ℝ) + 1))
      (by norm_num) (by norm_num) (by positivity) le_rfl (Or.inr (by norm_num))
    have ht2 := mertens_power_interval_tendsto (c₁ := 1 / M) (c₂ := 1)
      (α := 1 / (k : ℝ)) (β := 1 / (k : ℝ))
      (by positivity) (by norm_num) (by positivity) le_rfl
      (Or.inr (div_le_one_of_le₀ hM (by linarith)))
    simp only [one_mul, div_self (show (1 : ℝ) / ((k : ℝ) + 1) ≠ 0 by positivity),
      div_self (show (1 : ℝ) / (k : ℝ) ≠ 0 by positivity), Real.log_one] at ht1 ht2
    have ht2' : Tendsto (fun x : ℕ =>
        sumInvPrimesReal (((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ))) ((x : ℝ) ^ ((1 : ℝ) / (k : ℝ))))
        atTop (𝓝 0) := by
      refine ht2.congr fun x => ?_
      simp [div_eq_mul_inv, mul_comm]
    exact ht1.add ht2'
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity)
    (eventually_ge_atTop 1 |>.mono hcov) hlim

/-- Partition of odd primes `3 ≤ p ≤ x` into four pairwise disjoint sets:
`tinyPrimes`, `medPrimes`, `corePrimes`, and `edgePrimes` (with `K = 2 ^ J - 1`). -/
private lemma oddPrimes_partition {J : ℕ} {M : ℝ} (hM : 1 ≤ M) {x : ℕ}
    (hx_log3 : (3 : ℝ) ≤ Real.log (x : ℝ))
    (hx_log_le : Real.log (x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ))) :
    let K := 2 ^ J - 1
    (Finset.Icc 3 x).filter Nat.Prime =
      tinyPrimes x ∪ medPrimes J x ∪ corePrimes K M x ∪ edgePrimes K M x ∧
    Disjoint (tinyPrimes x) (medPrimes J x) ∧
    Disjoint (tinyPrimes x ∪ medPrimes J x) (corePrimes K M x) ∧
    Disjoint (tinyPrimes x ∪ medPrimes J x ∪ corePrimes K M x) (edgePrimes K M x) := by
  intro K
  have h2J1 : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by decide)
  have hK1_nat : K + 1 = 2 ^ J := Nat.sub_add_cancel h2J1
  have hK1 : ((K : ℝ) + 1) = ((2 ^ J : ℕ) : ℝ) := by exact_mod_cast hK1_nat
  have hx1 : 1 ≤ x := by
    by_contra h0
    have : x = 0 := by omega
    subst this
    simp at hx_log3
    linarith
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hpow_le_x : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (x : ℝ) ^ r ≤ (x : ℝ) := fun r _ hr1 => by
    calc (x : ℝ) ^ r ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxR hr1
      _ = (x : ℝ) := Real.rpow_one _
  have hfl_log3 : 3 ≤ ⌊Real.log (x : ℝ)⌋₊ := Nat.le_floor hx_log3
  have hfl_pow3 : 3 ≤ ⌊(x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ))⌋₊ :=
    Nat.le_floor (hx_log3.trans hx_log_le)
  have hcore_gt : ∀ p ∈ corePrimes K M x,
      ⌊(x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ))⌋₊ < p ∧ p ≤ x ∧ p.Prime := by
    intro p hp
    rw [corePrimes, Finset.mem_biUnion] at hp
    obtain ⟨k, hk, hpk⟩ := hp
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hmem := Finset.mem_filter.mp hpk
    have hIoc := Finset.mem_Ioc.mp hmem.1
    have hlo_le : (x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ)) ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rw [← hK1]
      calc (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))
          ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / ((K : ℝ) + 1)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show k + 1 ≤ K + 1 by omega)))
    have hhi_le : ((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ)) ≤ (x : ℝ) := by
      calc ((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ))
          ≤ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (div_le_self (by linarith) hM) (by positivity)
        _ ≤ (x : ℝ) := hpow_le_x _ (by positivity)
            (div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity))
    refine ⟨lt_of_le_of_lt (Nat.floor_mono hlo_le) hIoc.1, ?_, hmem.2⟩
    have : (p : ℝ) ≤ (x : ℝ) := ((Nat.le_floor_iff (by positivity)).mp hIoc.2).trans hhi_le
    exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      tinyPrimes, medPrimes, edgePrimes, Finset.mem_sdiff]
    constructor
    · intro ⟨⟨hp3, hpx⟩, hp_prime⟩
      by_cases h1 : p ≤ ⌊Real.log (x : ℝ)⌋₊
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hp3, h1⟩, hp_prime⟩))
      · push Not at h1
        by_cases h2 : p ≤ ⌊(x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ))⌋₊
        · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, hp_prime⟩))
        · push Not at h2
          by_cases h3 : p ∈ corePrimes K M x
          · exact Or.inl (Or.inr h3)
          · exact Or.inr ⟨⟨⟨by rwa [hK1], hpx⟩, hp_prime⟩, h3⟩
    · rintro (((⟨⟨hp3, h1⟩, hp_prime⟩ | ⟨⟨h1, h2⟩, hp_prime⟩) | hcore) | ⟨⟨⟨hgt, hpx⟩, hp_prime⟩, _⟩)
      · have hfl_le : (⌊Real.log (x : ℝ)⌋₊ : ℝ) ≤ (x : ℝ) :=
          le_trans (Nat.floor_le (Real.log_nonneg hxR))
            (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (x : ℝ) by linarith)])
        have hpx : p ≤ x := by exact_mod_cast le_trans (show (p : ℝ) ≤ _ by exact_mod_cast h1) hfl_le
        exact ⟨⟨hp3, hpx⟩, hp_prime⟩
      · have hfl_le : (⌊(x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ))⌋₊ : ℝ) ≤ (x : ℝ) :=
          le_trans (Nat.floor_le (by positivity))
            (hpow_le_x _ (by positivity) (div_le_one_of_le₀ (by exact_mod_cast h2J1) (by positivity)))
        have hpx : p ≤ x := by exact_mod_cast le_trans (show (p : ℝ) ≤ _ by exact_mod_cast h2) hfl_le
        exact ⟨⟨by omega, hpx⟩, hp_prime⟩
      · obtain ⟨hgt, hpx, hp_prime⟩ := hcore_gt p hcore
        exact ⟨⟨by omega, hpx⟩, hp_prime⟩
      · rw [hK1] at hgt
        exact ⟨⟨by omega, hpx⟩, hp_prime⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  · rw [Finset.disjoint_left]
    intro p h1 h2
    have hgt := (hcore_gt p h2).1
    rcases Finset.mem_union.mp h1 with ht | hm
    · have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
      have hmono : ⌊Real.log (x : ℝ)⌋₊ ≤ ⌊(x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ))⌋₊ :=
        Nat.floor_mono hx_log_le
      omega
    · have a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
      omega
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [edgePrimes, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc] at h2
    rcases Finset.mem_union.mp h1 with htm | hc
    · rw [hK1] at h2
      rcases Finset.mem_union.mp htm with ht | hm
      · have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
        have hmono : ⌊Real.log (x : ℝ)⌋₊ ≤ ⌊(x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ))⌋₊ :=
          Nat.floor_mono hx_log_le
        omega
      · have a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
        omega
    · exact h2.2 hc

/-- Elementary binomial perturbation bound: for `0 ≤ u ≤ 1`, `(1 + u)^k - 1 ≤ k * 2^k * u`. -/
private lemma pow_one_add_sub_one_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    (1 + u) ^ k - 1 ≤ (k : ℝ) * (2 : ℝ) ^ k * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 + u) ^ (k + 1) - 1 = (1 + u) * ((1 + u) ^ k - 1) + u := by
      rw [pow_succ]; ring
    have h2 : (1 + u) * ((1 + u) ^ k - 1) ≤ 2 * ((k : ℝ) * (2 : ℝ) ^ k * u) := by
      have hnn : 0 ≤ (1 + u) ^ k - 1 := by
        have : (1 : ℝ) ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
        linarith
      exact mul_le_mul (by linarith) ih hnn (by norm_num)
    rw [h1, pow_succ]
    push_cast
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith

/-- Perturbation bound `|((p + 1) / (2 * p))^k - 1 / 2^k| ≤ k / p` for `p ≥ 1`. -/
private lemma abs_half_plus_inv_pow_sub_le {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    |(((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k - 1 / (2 : ℝ) ^ k| ≤ (k : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have heq : (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k - 1 / (2 : ℝ) ^ k =
      (1 / (2 : ℝ) ^ k) * ((1 + 1 / (p : ℝ)) ^ k - 1) := by
    have hinner : ((p : ℝ) + 1) / (2 * (p : ℝ)) = (1 / 2) * (1 + 1 / (p : ℝ)) := by
      field_simp [hp_pos.ne']
    rw [hinner, mul_pow, one_div_pow]
    ring
  rw [heq]
  have hu0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hu1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 hp_pos.le
  have hnn : 0 ≤ (1 / (2 : ℝ) ^ k) * ((1 + 1 / (p : ℝ)) ^ k - 1) := by
    have : (1 : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ k := one_le_pow₀ (by linarith)
    exact mul_nonneg (by positivity) (by linarith)
  rw [abs_of_nonneg hnn]
  calc (1 / (2 : ℝ) ^ k) * ((1 + 1 / (p : ℝ)) ^ k - 1)
      ≤ (1 / (2 : ℝ) ^ k) * ((k : ℝ) * (2 : ℝ) ^ k * (1 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left (pow_one_add_sub_one_le hu0 hu1 k) (by positivity)
    _ = (k : ℝ) / (p : ℝ) := by
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2k]

/-- Eventually `log x ≤ x ^ (1 / 2^J)` for any fixed `J`. -/
private lemma eventually_log_le_rpow (J : ℕ) :
    ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ)) := by
  have hpos : (0 : ℝ) < (1 : ℝ) / (2 ^ J : ℕ) := by positivity
  have hlim : Tendsto (fun t : ℝ => Real.log t / t ^ ((1 : ℝ) / (2 ^ J : ℕ))) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hpos).tendsto_div_nhds_zero
  have hcomp := hlim.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
      hcomp.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx0 hlt
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  dsimp only [Function.comp_apply] at hlt
  rw [div_lt_one (Real.rpow_pos_of_pos hxR _)] at hlt
  exact hlt.le

/-- Core block first-moment approximation: for fixed `K ≥ 1` and `M ≥ 4`,
`(1 / x) * ∑ n ∈ Icc 1 x, partialPrimeSum (corePrimes K M x) n` is eventually within
`4 / M * (log (K + 1) + 1)` of `∑ k ∈ Icc 1 K, log ((k + 1) / k) / 2^k`. -/
private lemma eventually_core_first_moment_close {K : ℕ} (hK : 1 ≤ K) {M : ℝ} (hM : 4 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      |(1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n -
        ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k| ≤
      3 / M * (∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ))) + δ := by
  have hM1 : 1 ≤ M := by linarith
  -- Limit of `∑ p ∈ coreBlock M x k, 1 / p` is `log ((k + 1) / k)`
  have hcore_tendsto : ∀ k ∈ Finset.Icc 1 K,
      Tendsto (fun x : ℕ => ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ))
        atTop (𝓝 (Real.log (((k : ℝ) + 1) / (k : ℝ)))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hα : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hβ : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have hlt : 1 / ((k : ℝ) + 1) < 1 / (k : ℝ) :=
      one_div_lt_one_div_of_lt (by exact_mod_cast hk1) (by linarith)
    have ht := mertens_power_interval_tendsto (c₁ := 2) (c₂ := 1 / M)
      (α := 1 / ((k : ℝ) + 1)) (β := 1 / (k : ℝ))
      (by norm_num) (by positivity) hα hlt.le (Or.inl hlt)
    have hrat : (1 / (k : ℝ)) / (1 / ((k : ℝ) + 1)) = ((k : ℝ) + 1) / (k : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_ne, hk1_ne]
    rw [hrat] at ht
    refine ht.congr fun x => ?_
    unfold coreBlock sumInvPrimesReal sumInvPrimesIoc
    congr 2
    · congr 2; ring
  have hsum_tendsto :
      Tendsto (fun x : ℕ => ∑ k ∈ Finset.Icc 1 K,
        (1 / (2 : ℝ) ^ k) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)))
        atTop (𝓝 (∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k)) := by
    refine tendsto_finsetSum _ fun k hk => ?_
    have := (hcore_tendsto k hk).const_mul (1 / (2 : ℝ) ^ k)
    simpa [div_eq_mul_inv, mul_comm] using this
  have htotal_inv_tendsto :
      Tendsto (fun x : ℕ => ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ))
        atTop (𝓝 (∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)))) :=
    tendsto_finsetSum _ hcore_tendsto
  have hS_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) :=
    Finset.sum_nonneg fun k hk => Real.log_nonneg (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      rw [one_le_div (by linarith)]; linarith)
  have hpow_atTop : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hKdiv_zero : Tendsto (fun x : ℕ => (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hpow_atTop).const_mul (K : ℝ)
  set η := min 1 (δ / (3 * (3 / M + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη2 : 0 < δ / (3 * (∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) + 1)) := by
    positivity
  filter_upwards [eventually_ge_atTop (Nat.ceil M + 1),
      hpow_atTop.eventually_ge_atTop 3,
      hsum_tendsto.eventually (Metric.ball_mem_nhds _ (show 0 < δ / 3 by positivity)),
      htotal_inv_tendsto.eventually (Metric.ball_mem_nhds _ hη),
      hKdiv_zero.eventually (Iio_mem_nhds hη2)] with x hxM hxpow3 hsum_ball htot_ball hKdiv
  have hx1 : 1 ≤ x := by omega
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hM_le_x : M ≤ (x : ℝ) := le_trans (Nat.le_ceil M) (by exact_mod_cast (show Nat.ceil M ≤ x by omega))
  -- Rewrite sum over `corePrimes K M x` via `sum_partialPrimeSum_eq` and pairwise disjointness
  have hcore_le_x : ∀ p ∈ corePrimes K M x, 1 ≤ p ∧ p ≤ x := by
    intro p hp
    rw [corePrimes, Finset.mem_biUnion] at hp
    obtain ⟨k, hk, hpk⟩ := hp
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmem := Finset.mem_filter.mp hpk
    have h2 := (Finset.mem_Ioc.mp hmem.1).2
    refine ⟨hmem.2.pos, ?_⟩
    have hle : ((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ)) ≤ (x : ℝ) := by
      calc ((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ))
          ≤ (x : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (div_le_self (by linarith) hM1) (by positivity)
        _ ≤ (x : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hxR
              (div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity))
        _ = (x : ℝ) := Real.rpow_one _
    exact_mod_cast ((Nat.le_floor_iff (by positivity)).mp h2).trans hle
  rw [sum_partialPrimeSum_eq _ x hcore_le_x, corePrimes,
    Finset.sum_biUnion (coreBlock_pairwiseDisjoint hM1 hx1), Finset.mul_sum]
  -- Pointwise bound on each `coreBlock M x k`
  have hblk_err : ∀ k ∈ Finset.Icc 1 K,
      |(1 : ℝ) / (x : ℝ) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ) -
        (1 / (2 : ℝ) ^ k) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)| ≤
      (3 / M + (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) *
        ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hlhs : (1 : ℝ) / (x : ℝ) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ) -
        (1 / (2 : ℝ) ^ k) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) *
          ((goodCount p x : ℝ) / (x : ℝ) - 1 / (2 : ℝ) ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hlhs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hmem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := hmem.2
    have hIoc := Finset.mem_Ioc.mp hmem.1
    have hp_gt : (2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) < (p : ℝ) :=
      (Nat.floor_lt (by positivity)).mp hIoc.1
    have hp_le : (p : ℝ) ≤ ((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ)) :=
      (Nat.le_floor_iff (by positivity)).mp hIoc.2
    have hp_gt_xpow : (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) < (p : ℝ) := by
      calc (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))
          ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / ((K : ℝ) + 1)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              (one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast (show k + 1 ≤ K + 1 by omega)))
        _ < (p : ℝ) := hp_gt
    have hp2 : p ≠ 2 := by
      have : (3 : ℝ) < (p : ℝ) := lt_of_le_of_lt hxpow3 hp_gt_xpow
      have : 3 < p := by exact_mod_cast this
      omega
    have hpk_le_xM : (p : ℝ) ^ k ≤ (x : ℝ) / M := by
      calc (p : ℝ) ^ k
          ≤ (((x : ℝ) / M) ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) hp_le k
        _ = (x : ℝ) / M := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    have hpk_le : p ^ k ≤ x := by
      have : (p : ℝ) ^ k ≤ (x : ℝ) := hpk_le_xM.trans (div_le_self (by linarith) hM1)
      exact_mod_cast this
    have hhi : 2 * x < p ^ (k + 1) := by
      have hR : 2 * (x : ℝ) < (p : ℝ) ^ (k + 1) := by
        calc 2 * (x : ℝ)
            = ((2 * (x : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ (k + 1) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              push_cast
              rw [one_div_mul_cancel (by positivity), Real.rpow_one]
          _ < (p : ℝ) ^ (k + 1) := pow_lt_pow_left₀ hp_gt (by positivity) (by omega)
      exact_mod_cast hR
    have hgc := abs_goodCount_div_sub_pow_le hp_prime hp2 hpk_le hhi
    have hpert := abs_half_plus_inv_pow_sub_le hp_prime.pos k
    have hp_le_pk : (p : ℝ) ≤ (p : ℝ) ^ k :=
      le_self_pow₀ (by exact_mod_cast hp_prime.pos) (by omega)
    have h1_le_xM : (1 : ℝ) ≤ (x : ℝ) / M := (one_le_div (by linarith)).mpr hM_le_x
    have hbulk_err : ((p : ℝ) ^ k + (p : ℝ) + 1) / (x : ℝ) ≤ 3 / M := by
      have hnum : (p : ℝ) ^ k + (p : ℝ) + 1 ≤ 3 * ((x : ℝ) / M) := by linarith
      calc ((p : ℝ) ^ k + (p : ℝ) + 1) / (x : ℝ)
          ≤ (3 * ((x : ℝ) / M)) / (x : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 3 / M := by field_simp [show (x : ℝ) ≠ 0 by linarith]
    have hkp_err : (k : ℝ) / (p : ℝ) ≤ (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) := by
      calc (k : ℝ) / (p : ℝ)
          ≤ (K : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hkK) (by positivity)
        _ ≤ (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hp_gt_xpow.le
    have hcomb : |(goodCount p x : ℝ) / (x : ℝ) - 1 / (2 : ℝ) ^ k| ≤
        3 / M + (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) := by
      calc |(goodCount p x : ℝ) / (x : ℝ) - 1 / (2 : ℝ) ^ k|
          = |((goodCount p x : ℝ) / (x : ℝ) - (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k) +
              ((((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k - 1 / (2 : ℝ) ^ k)| := by congr 1; ring
        _ ≤ |(goodCount p x : ℝ) / (x : ℝ) - (((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k| +
              |(((p : ℝ) + 1) / (2 * (p : ℝ))) ^ k - 1 / (2 : ℝ) ^ k| := abs_add_le _ _
        _ ≤ 3 / M + (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) := by linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ))]
    calc (1 : ℝ) / (p : ℝ) * |(goodCount p x : ℝ) / (x : ℝ) - 1 / (2 : ℝ) ^ k|
        ≤ (1 : ℝ) / (p : ℝ) * (3 / M + (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (3 / M + (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) * ((1 : ℝ) / (p : ℝ)) := by ring
  -- Combine over all `k ∈ Icc 1 K`
  have h1 : |∑ k ∈ Finset.Icc 1 K,
        (1 : ℝ) / (x : ℝ) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ) -
      ∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)| ≤
      (3 / M + (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) *
        ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hblk_err)
  rw [Real.dist_eq] at hsum_ball htot_ball
  set T := ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)
  set S := ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ))
  have hT_le : T ≤ S + η := by linarith [(abs_le.mp htot_ball.le).2]
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le2 : η ≤ δ / (3 * (3 / M + 1)) := min_le_right _ _
  have h3M_err : (3 / M) * η ≤ δ / 3 := by
    have h1' : (3 / M) * η ≤ (3 / M + 1) * η := by nlinarith
    have h2' : (3 / M + 1) * η ≤ (3 / M + 1) * (δ / (3 * (3 / M + 1))) :=
      mul_le_mul_of_nonneg_left hη_le2 (by positivity)
    have h3' : (3 / M + 1) * (δ / (3 * (3 / M + 1))) = δ / 3 := by
      field_simp [show (3 / M + 1 : ℝ) ≠ 0 by positivity]
    linarith
  have hKdiv_err : ((K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) * T ≤ δ / 3 := by
    have hT_le_S1 : T ≤ S + 1 := by linarith
    have hKdiv_nn : 0 ≤ (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) := by positivity
    calc ((K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) * T
        ≤ (δ / (3 * (S + 1))) * (S + 1) :=
          mul_le_mul hKdiv.le hT_le_S1 hT_nn (by positivity)
      _ = δ / 3 := by field_simp [show S + 1 ≠ 0 by linarith]
  have hprod_le : (3 / M + (K : ℝ) / (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) * T ≤
      3 / M * S + 2 * (δ / 3) := by
    have h3M_T : 3 / M * T ≤ 3 / M * S + δ / 3 := by
      calc 3 / M * T ≤ 3 / M * (S + η) := mul_le_mul_of_nonneg_left hT_le (by positivity)
        _ = 3 / M * S + (3 / M) * η := by ring
        _ ≤ 3 / M * S + δ / 3 := by linarith
    linarith
  calc |∑ k ∈ Finset.Icc 1 K,
          (1 : ℝ) / (x : ℝ) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ) -
        ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k|
      = |(∑ k ∈ Finset.Icc 1 K,
            (1 : ℝ) / (x : ℝ) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ) -
          ∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) +
         (∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) -
          ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k)| := by
        congr 1; ring
    _ ≤ |∑ k ∈ Finset.Icc 1 K,
            (1 : ℝ) / (x : ℝ) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) * (goodCount p x : ℝ) -
          ∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)| +
        |∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ k) * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) -
          ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k| :=
        abs_add_le _ _
    _ ≤ (3 / M * S + 2 * (δ / 3)) + δ / 3 := by linarith
    _ = 3 / M * S + δ := by ring

/-- First moment theorem of Erdős, Graham, Ruzsa, and Straus (1975):
$\lim_{x\to\infty} \frac{1}{x}\sum_{n=1}^x f(n) = \gamma_0$. -/
theorem erdos_377.variants.limit.i (γ₀ : ℝ)
    (hγ₀ : γ₀ = ∑' (k : ℕ), (k + 2 : ℝ).log / 2 ^ (k + 2)) :
    Tendsto (fun (x : ℕ) => (1 : ℝ) / x * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n)
      atTop (𝓝 γ₀) := by
  subst hγ₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: pick `J ≥ 2` so partial sum is within `ε / 4` of `γ₀` and dyadic tail `< ε / 4`
  have h2pow_atTop : Tendsto (fun J : ℕ => 2 ^ J - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun J hJ => ?_⟩
    have : J < 2 ^ J := Nat.lt_two_pow_self
    omega
  have hpart_J := tendsto_partial_gamma0.comp h2pow_atTop
  have htail_J : Tendsto (fun J : ℕ => 12 * ((2 : ℝ) / 3) ^ (2 ^ J - 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (2 : ℝ) / 3 < 1 by norm_num)).comp h2pow_atTop
    simpa using h1.const_mul 12
  obtain ⟨J, hJ2, hJ_part, hJ_tail⟩ : ∃ J : ℕ, 2 ≤ J ∧
      |∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ J - 1), Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k -
        ∑' k : ℕ, Real.log ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 2)| < ε / 4 ∧
      12 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) < ε / 4 := by
    have hev := (eventually_ge_atTop 2).and
      ((hpart_J.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))).and
       (htail_J.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity))))
    obtain ⟨J, h1, h2, h3⟩ := hev.exists
    dsimp only [Function.comp_apply] at h2 h3
    rw [Real.dist_eq] at h2
    exact ⟨J, h1, h2, h3⟩
  set K := 2 ^ J - 1
  have hK1 : 1 ≤ K := by
    have : 4 ≤ 2 ^ J := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hJ2)
    omega
  set S := ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ))
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k hk => Real.log_nonneg (by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [one_le_div (by linarith)]; linarith)
  -- Step 2: pick `M ≥ 4` so `3 / M * S < ε / 4`
  set M : ℝ := max 4 (12 * (S + 1) / ε + 1)
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by linarith
  have h3MS : 3 / M * S < ε / 4 := by
    have hM_gt : 12 * (S + 1) / ε < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1 : 12 * (S + 1) < M * ε := (div_lt_iff₀ hε).mp hM_gt
    have hMpos : 0 < M := by linarith
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hMpos (by norm_num)]
    nlinarith
  -- Step 3: combine all eventual bounds as `x → ∞`
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_all : ∀ᶠ x : ℕ in atTop,
      1 ≤ x ∧
      (3 : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / (2 ^ J : ℕ)) ∧
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n < ε / 12 ∧
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n ≤
        12 * ((2 : ℝ) / 3) ^ (2 ^ J - 1) ∧
      ∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ) < ε / 12 ∧
      |(1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n -
        ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k| ≤
        3 / M * S + ε / 12 := by
    filter_upwards [eventually_ge_atTop 1,
        hlog.eventually_ge_atTop 3,
        eventually_log_le_rpow J,
        tendsto_tinyPrimes_moments.1.eventually (Iio_mem_nhds (show 0 < ε / 12 by positivity)),
        eventually_medPrimes_moments J,
        (tendsto_sum_inv_edgePrimes K hM1).eventually (Iio_mem_nhds (show 0 < ε / 12 by positivity)),
        eventually_core_first_moment_close hK1 hM4 (show 0 < ε / 12 by positivity)]
      with x hx1 hx3 hxlog htiny hmed hedge hcore
    exact ⟨hx1, hx3, hxlog, htiny, hmed.1, hedge, hcore⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨N₀, fun x hx => ?_⟩
  obtain ⟨hx1, hx3, hxlog, htiny, hmed, hedge, hcore⟩ := hN₀ x hx
  rw [Real.dist_eq]
  have ⟨hpart, hd1, hd2, hd3⟩ := oddPrimes_partition hM1 hx3 hxlog
  -- Express `(1/x) * ∑ f(n)` as sum of the four pieces
  have hsplit : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n =
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n +
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n +
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n +
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n := by
    have hmem_le : ∀ S' : Finset ℕ, S' ⊆ (Finset.Icc 3 x).filter Nat.Prime →
        ∀ p ∈ S', 1 ≤ p ∧ p ≤ x := fun S' hS' p hp => by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS' hp)).1)
      omega
    have hsub_tiny : tinyPrimes x ⊆ (Finset.Icc 3 x).filter Nat.Prime := by
      rw [hpart]; intro p hp; simp [hp]
    have hsub_med : medPrimes J x ⊆ (Finset.Icc 3 x).filter Nat.Prime := by
      rw [hpart]; intro p hp; simp [hp]
    have hsub_core : corePrimes K M x ⊆ (Finset.Icc 3 x).filter Nat.Prime := by
      rw [hpart]; intro p hp; simp [K, hp]
    have hsub_edge : edgePrimes K M x ⊆ (Finset.Icc 3 x).filter Nat.Prime := by
      rw [hpart]; intro p hp; simp [K, hp]
    rw [sum_f_eq_sum_goodCount, sum_partialPrimeSum_eq _ x (hmem_le _ hsub_tiny),
      sum_partialPrimeSum_eq _ x (hmem_le _ hsub_med),
      sum_partialPrimeSum_eq _ x (hmem_le _ hsub_core),
      sum_partialPrimeSum_eq _ x (hmem_le _ hsub_edge)]
    rw [hpart, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    ring
  have hedge_le : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n ≤
      ∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ) := by
    have hpw : ∀ n ∈ Finset.Icc 1 x,
        partialPrimeSum (edgePrimes K M x) n ≤ ∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ) := by
      intro n _
      unfold partialPrimeSum
      exact Finset.sum_le_sum fun p _ => by split_ifs; exact le_rfl; positivity
    calc (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n
        ≤ (1 : ℝ) / (x : ℝ) * ∑ _n ∈ Finset.Icc 1 x,
            ∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpw) (by positivity)
      _ = (1 : ℝ) / (x : ℝ) * ((x : ℝ) * ∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = ∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ) := by
          field_simp [show (x : ℝ) ≠ 0 by exact_mod_cast (show x ≠ 0 by omega)]
  have hnn_tiny : 0 ≤ (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hnn_med : 0 ≤ (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hnn_edge : 0 ≤ (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  rw [hsplit]
  set A_core := (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n
  set P_K := ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k
  set γ := ∑' k : ℕ, Real.log ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 2)
  set A_rem :=
    (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n +
    (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n +
    (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n
  have hrearr :
      ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n +
       (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n +
       A_core +
       (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n) - γ =
      ((A_core - P_K) + (P_K - γ)) + A_rem := by
    dsimp only [A_rem]
    ring
  rw [hrearr]
  have hrem_abs : |A_rem| < ε / 12 + ε / 4 + ε / 12 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ A_rem)]
    dsimp only [A_rem]
    linarith
  calc |((A_core - P_K) + (P_K - γ)) + A_rem|
      ≤ |(A_core - P_K) + (P_K - γ)| + |A_rem| := abs_add_le _ _
    _ ≤ |A_core - P_K| + |P_K - γ| + |A_rem| := by linarith [abs_add_le (A_core - P_K) (P_K - γ)]
    _ < (3 / M * S + ε / 12) + ε / 4 + (ε / 12 + ε / 4 + ε / 12) := by linarith
    _ < ε := by linarith

end FirstMoment

/-! ## Section 5: Fejér trigonometric majorant and exponential sum bounds -/

section FejerAndExpSums

/-- Complex exponential `e(t) = exp(2πit)`. -/
private noncomputable def eC (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

private lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma eC_zero : eC 0 = 1 := by
  simp [eC]

private lemma eC_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eC_sub (a b : ℝ) : eC (a - b) = eC a * eC (-b) := by
  rw [sub_eq_add_neg, eC_add]

private lemma conj_eC (t : ℝ) : starRingEnd ℂ (eC t) = eC (-t) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma eC_add_int (t : ℝ) (k : ℤ) : eC (t + (k : ℝ)) = eC t := by
  rw [eC_add, eC_int, mul_one]

private lemma eC_nat_mul (n : ℕ) (t : ℝ) : eC ((n : ℝ) * t) = (eC t) ^ n := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma eC_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eC (∑ i ∈ s, f i) = ∏ i ∈ s, eC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eC_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, eC_add, ih]

private lemma continuous_eC : Continuous eC := by
  unfold eC
  fun_prop

/-- Exact chord length `‖e(t) - 1‖ = 2 * |sin(πt)|`. -/
private lemma norm_eC_sub_one (t : ℝ) : ‖eC t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hfact : eC t - 1 = eC (t / 2) * (eC (t / 2) - eC (-(t / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have h1 : t / 2 + t / 2 = t := by ring
    have h2 : t / 2 + -(t / 2) = 0 := by ring
    rw [h1, h2, eC_zero]
  have hdiff : eC (t / 2) - eC (-(t / 2)) =
      ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    unfold eC
    have ha : (2 * Real.pi * (t / 2) : ℝ) = Real.pi * t := by ring
    have hb : (2 * Real.pi * -(t / 2) : ℝ) = -(Real.pi * t) := by ring
    rw [ha, hb, Complex.exp_mul_I, Complex.ofReal_neg, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [hfact, hdiff, norm_mul, norm_eC, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- Lower bound `4 * |t| ≤ ‖e(t) - 1‖` for `|t| ≤ 1 / 2`. -/
private lemma four_mul_abs_le_norm_eC_sub_one {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖eC t - 1‖ := by
  rw [norm_eC_sub_one]
  have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg h0])
    · rw [abs_of_neg h0]
      have hneg : Real.sin (Real.pi * -t) = -Real.sin (Real.pi * t) := by
        rw [mul_neg, Real.sin_neg]
      have hnn : 0 ≤ Real.sin (Real.pi * -t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_neg h0])
      rw [← abs_neg, ← hneg, abs_of_nonneg hnn]
  rw [hsin_eq]
  have h1 : 2 / Real.pi * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have h2 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp [Real.pi_pos.ne']
  linarith

/-- Lower bound `4 * δ ≤ ‖e(t) - 1‖` for `t ∈ [δ, 1 - δ]` with `0 < δ ≤ 1 / 2`. -/
private lemma four_mul_le_norm_eC_sub_one_of_mem_Icc {δ t : ℝ} (hδ0 : 0 < δ)
    (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    4 * δ ≤ ‖eC t - 1‖ := by
  by_cases hhalf : t ≤ 1 / 2
  · have habs : |t| ≤ 1 / 2 := by rw [abs_of_nonneg (by linarith)]; exact hhalf
    have := four_mul_abs_le_norm_eC_sub_one habs
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  · push Not at hhalf
    have hper : eC (t - 1) = eC t := by
      have heq : (t - 1) + ((1 : ℤ) : ℝ) = t := by push_cast; ring
      conv_rhs => rw [← heq]
      exact (eC_add_int (t - 1) 1).symm
    rw [← hper]
    have habs : |t - 1| ≤ 1 / 2 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have := four_mul_abs_le_norm_eC_sub_one habs
    rw [abs_of_nonpos (by linarith)] at this
    linarith

/-- Geometric sum bound `‖∑ r < N, e(r * t)‖ ≤ 2 / ‖e(t) - 1‖` whenever `e(t) ≠ 1`. -/
private lemma norm_sum_eC_range_le {N : ℕ} {t : ℝ} (hne : eC t ≠ 1) :
    ‖∑ r ∈ Finset.range N, eC ((r : ℝ) * t)‖ ≤ 2 / ‖eC t - 1‖ := by
  have hsum : ∑ r ∈ Finset.range N, eC ((r : ℝ) * t) = ((eC t) ^ N - 1) / (eC t - 1) := by
    have : ∑ r ∈ Finset.range N, eC ((r : ℝ) * t) = ∑ r ∈ Finset.range N, (eC t) ^ r :=
      Finset.sum_congr rfl fun r _ => eC_nat_mul r t
    rw [this, geom_sum_eq hne]
  rw [hsum, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖(eC t) ^ N - 1‖
      ≤ ‖(eC t) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖eC t‖ ^ N + 1 := by rw [norm_pow, norm_one]
    _ = 2 := by rw [norm_eC, one_pow]; norm_num

/-- Exponential sum bound on `Finset.Icc 1 x`: `‖(1/x) ∑_{n=1}^x e(n * θ)‖ ≤ 1 / (2 x |θ|)`
whenever `0 < |θ| ≤ 1 / 2`. -/
private lemma norm_avg_expSum_le {x : ℕ} (hx : 1 ≤ x) {θ : ℝ}
    (hθ0 : 0 < |θ|) (hθ1 : |θ| ≤ 1 / 2) :
    ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x, eC ((n : ℝ) * θ)‖ ≤ 1 / (2 * (x : ℝ) * |θ|) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hch : 4 * |θ| ≤ ‖eC θ - 1‖ := four_mul_abs_le_norm_eC_sub_one hθ1
  have hne : eC θ ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at hch
    linarith
  have hshift : ∑ n ∈ Finset.Icc 1 x, eC ((n : ℝ) * θ) =
      eC θ * ∑ r ∈ Finset.range x, eC ((r : ℝ) * θ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
    · intro r hr
      refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hr; omega⟩, by omega⟩
    · intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [← eC_add]
      congr 1
      have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hn1
      rw [← hcast]
      ring
  rw [hshift, norm_mul, norm_mul, norm_eC, one_mul, norm_div, norm_one,
    Complex.norm_natCast]
  have hgeom := norm_sum_eC_range_le (N := x) hne
  have hinv : 2 / ‖eC θ - 1‖ ≤ 1 / (2 * |θ|) := by
    calc 2 / ‖eC θ - 1‖
        ≤ 2 / (4 * |θ|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hch
      _ = 1 / (2 * |θ|) := by field_simp [hθ0.ne']; ring
  calc 1 / (x : ℝ) * ‖∑ r ∈ Finset.range x, eC ((r : ℝ) * θ)‖
      ≤ 1 / (x : ℝ) * (1 / (2 * |θ|)) :=
        mul_le_mul_of_nonneg_left (hgeom.trans hinv) (by positivity)
    _ = 1 / (2 * (x : ℝ) * |θ|) := by ring

/-- Trivial bound `‖(1/x) ∑_{n=1}^x e(n * θ)‖ ≤ 1`. -/
private lemma norm_avg_expSum_le_one {x : ℕ} (hx : 1 ≤ x) (θ : ℝ) :
    ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x, eC ((n : ℝ) * θ)‖ ≤ 1 := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hsum : ‖∑ n ∈ Finset.Icc 1 x, eC ((n : ℝ) * θ)‖ ≤ (x : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 x, eC ((n : ℝ) * θ)‖
        ≤ ∑ n ∈ Finset.Icc 1 x, ‖eC ((n : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc 1 x, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_eC _
      _ = (x : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  calc 1 / (x : ℝ) * ‖∑ n ∈ Finset.Icc 1 x, eC ((n : ℝ) * θ)‖
      ≤ 1 / (x : ℝ) * (x : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := one_div_mul_cancel hxpos.ne'

/-- The real Fejér kernel `F_N(t) = (1 / N) * ‖∑_{r=0}^{N-1} e(r t)‖^2`. -/
private noncomputable def fejerReal (N : ℕ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ r ∈ Finset.range N, eC ((r : ℝ) * t)‖ ^ 2

private lemma fejerReal_nonneg (N : ℕ) (t : ℝ) : 0 ≤ fejerReal N t := by
  unfold fejerReal
  positivity

private lemma continuous_fejerReal (N : ℕ) : Continuous (fejerReal N) := by
  unfold fejerReal
  refine continuous_const.mul ((Continuous.norm ?_).pow 2)
  exact continuous_finsetSum _ fun r _ => continuous_eC.comp (continuous_const.mul continuous_id)

private lemma fejerReal_periodic (N : ℕ) (t : ℝ) (k : ℤ) :
    fejerReal N (t + (k : ℝ)) = fejerReal N t := by
  unfold fejerReal
  congr 3
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_add]
  have : ((r : ℝ) * (k : ℝ)) = (((r : ℤ) * k : ℤ) : ℝ) := by push_cast; ring
  rw [this, eC_add_int]

/-- Fiber cardinality: for `h ∈ (-N, N)`, there are exactly `N - h.natAbs` pairs
`(r, s) ∈ range N ×ˢ range N` with `(r : ℤ) - (s : ℤ) = h`. -/
private lemma card_sub_eq_fiber (N : ℕ) {h : ℤ} (hh : h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ)) :
    ((Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
      N - h.natAbs := by
  simp only [Finset.mem_Ioo] at hh
  by_cases h0 : 0 ≤ h
  · have hnat : (h.natAbs : ℤ) = h := Int.natAbs_of_nonneg h0
    rw [← Finset.card_range (N - h.natAbs)]
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha hb
      ext <;> omega
    · intro s hs
      rw [Finset.mem_range] at hs
      refine ⟨(s + h.natAbs, s), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  · push Not at h0
    have hnat : -(h.natAbs : ℤ) = h := by omega
    rw [← Finset.card_range (N - h.natAbs)]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha hb
      ext <;> omega
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨(r, r + h.natAbs), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega

/-- Fourier expansion of `fejerReal N t` as a finite trigonometric polynomial. -/
private lemma fejerReal_eq_trigSum {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ((fejerReal N t : ℝ) : ℂ) =
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ((1 - (|h| : ℝ) / (N : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * t) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsq : ((‖∑ r ∈ Finset.range N, eC ((r : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      (∑ r ∈ Finset.range N, eC ((r : ℝ) * t)) *
        (∑ s ∈ Finset.range N, eC (-((s : ℝ) * t))) := by
    have hmc := RCLike.mul_conj (∑ r ∈ Finset.range N, eC ((r : ℝ) * t))
    rw [map_sum] at hmc
    have hconj : ∑ s ∈ Finset.range N, (starRingEnd ℂ) (eC ((s : ℝ) * t)) =
        ∑ s ∈ Finset.range N, eC (-((s : ℝ) * t)) :=
      Finset.sum_congr rfl fun s _ => conj_eC _
    rw [hconj] at hmc
    simpa using hmc.symm
  have hprod : (∑ r ∈ Finset.range N, eC ((r : ℝ) * t)) *
        (∑ s ∈ Finset.range N, eC (-((s : ℝ) * t))) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, eC ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← eC_add]
    congr 1
    push_cast
    ring
  have hgroup : ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        eC ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) =
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ((N - h.natAbs : ℕ) : ℂ) * eC ((h : ℝ) * t) := by
    have hmaps : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
        ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hp ⊢
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hcongr : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
          eC ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) =
        ∑ _p ∈ (Finset.range N ×ˢ Finset.range N).filter
          (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h), eC ((h : ℝ) * t) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have heq := (Finset.mem_filter.mp hp).2
      rw [heq]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_sub_eq_fiber N hh]
  unfold fejerReal
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    hsq, hprod, hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hle : h.natAbs ≤ N := by
    simp only [Finset.mem_Ioo] at hh
    omega
  have hcoef : (1 / (N : ℂ)) * ((N - h.natAbs : ℕ) : ℂ) =
      ((1 - (|h| : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
    have habs_eq : (h.natAbs : ℝ) = (|h| : ℝ) := by simp
    have hreal : (1 / (N : ℝ)) * ((N - h.natAbs : ℕ) : ℝ) = 1 - (|h| : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hle, habs_eq]
      field_simp [hNpos.ne']
    rw [← hreal]
    push_cast
    rfl
  rw [← mul_assoc, hcoef]

/-- Orthogonality: `∫ t in 0..1, e(h * t) = if h = 0 then 1 else 0`. -/
private lemma integral_eC_zero_one (h : ℤ) :
    ∫ t in (0 : ℝ)..1, eC ((h : ℝ) * t) = if h = 0 then 1 else 0 := by
  split_ifs with hh
  · subst hh
    simp [eC_zero]
  · have hc : (2 * Real.pi * (h : ℂ) * Complex.I) ≠ 0 := by
      have h1 : (2 : ℂ) ≠ 0 := by norm_num
      have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have h3 : (h : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hh
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) Complex.I_ne_zero
    have hfn : (fun t : ℝ => eC ((h : ℝ) * t)) =
        fun t : ℝ => Complex.exp ((2 * Real.pi * (h : ℂ) * Complex.I) * (t : ℂ)) := by
      ext t
      unfold eC
      congr 1
      push_cast
      ring
    rw [hfn, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * (h : ℂ) * Complex.I) * (1 : ℝ)) = 1 := by
      have : (2 * Real.pi * (h : ℂ) * Complex.I) * ((1 : ℝ) : ℂ) =
          (h : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I h
    have h0 : Complex.exp ((2 * Real.pi * (h : ℂ) * Complex.I) * (0 : ℝ)) = 1 := by
      simp
    rw [h1, h0, sub_self, zero_div]

/-- The Fejér kernel has integral `1` over `[0, 1]`. -/
private lemma integral_fejerReal_zero_one {N : ℕ} (hN : 1 ≤ N) :
    ∫ t in (0 : ℝ)..1, fejerReal N t = 1 := by
  have hC : ((∫ t in (0 : ℝ)..1, fejerReal N t : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    have hcongr : (fun t : ℝ => ((fejerReal N t : ℝ) : ℂ)) =
        fun t : ℝ => ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ((1 - (|h| : ℝ) / (N : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * t) :=
      funext (fejerReal_eq_trigSum hN)
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · have hterm : ∀ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ∫ t in (0 : ℝ)..1, ((1 - (|h| : ℝ) / (N : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * t) =
            if h = 0 then 1 else 0 := by
        intro h _
        rw [intervalIntegral.integral_const_mul, integral_eC_zero_one]
        split_ifs with hh
        · subst hh; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Ioo]; omega
      simp [h0mem]
    · intro h _
      exact (continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  exact_mod_cast hC

/-- Pointwise off-peak bound `fejerReal N t ≤ 1 / (4 N δ^2)` for `t ∈ [δ, 1 - δ]`. -/
private lemma fejerReal_le_of_mem_Icc {N : ℕ} (hN : 1 ≤ N) {δ t : ℝ} (hδ0 : 0 < δ)
    (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    fejerReal N t ≤ 1 / (4 * (N : ℝ) * δ ^ 2) := by
  have hch : 4 * δ ≤ ‖eC t - 1‖ := four_mul_le_norm_eC_sub_one_of_mem_Icc hδ0 ht1 ht2
  have hne : eC t ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at hch
    linarith
  have hsum : ‖∑ r ∈ Finset.range N, eC ((r : ℝ) * t)‖ ≤ 1 / (2 * δ) := by
    calc ‖∑ r ∈ Finset.range N, eC ((r : ℝ) * t)‖
        ≤ 2 / ‖eC t - 1‖ := norm_sum_eC_range_le hne
      _ ≤ 2 / (4 * δ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hch
      _ = 1 / (2 * δ) := by field_simp [hδ0.ne']; ring
  unfold fejerReal
  calc 1 / (N : ℝ) * ‖∑ r ∈ Finset.range N, eC ((r : ℝ) * t)‖ ^ 2
      ≤ 1 / (N : ℝ) * (1 / (2 * δ)) ^ 2 := by
        gcongr
    _ = 1 / (4 * (N : ℝ) * δ ^ 2) := by ring

/-- Mass concentration of `fejerReal N` on `[-δ, δ]`:
`1 - 1 / (4 N δ^2) ≤ ∫ t in (-δ)..δ, fejerReal N t`. -/
private lemma integral_fejerReal_neg_delta_delta {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    1 - 1 / (4 * (N : ℝ) * δ ^ 2) ≤ ∫ t in (-δ)..δ, fejerReal N t := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fejerReal N) MeasureTheory.volume a b :=
    fun a b => (continuous_fejerReal N).intervalIntegrable a b
  have hshift : ∫ t in (-δ)..0, fejerReal N t = ∫ t in (1 - δ)..1, fejerReal N t := by
    have h1 := intervalIntegral.integral_comp_add_right (f := fejerReal N) (a := -δ) (b := 0) (1 : ℝ)
    have heq : (fun t : ℝ => fejerReal N (t + 1)) = fejerReal N := by
      ext t; simpa using fejerReal_periodic N t 1
    rw [heq] at h1
    have ha : -δ + 1 = 1 - δ := by ring
    have hb : (0 : ℝ) + 1 = 1 := by ring
    rw [ha, hb] at h1
    exact h1
  have hsplit1 : ∫ t in (-δ)..δ, fejerReal N t =
      (∫ t in (-δ)..0, fejerReal N t) + (∫ t in (0 : ℝ)..δ, fejerReal N t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hsplit2 : (∫ t in (0 : ℝ)..δ, fejerReal N t) + (∫ t in δ..(1 - δ), fejerReal N t) +
      (∫ t in (1 - δ)..1, fejerReal N t) = ∫ t in (0 : ℝ)..1, fejerReal N t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hmid : ∫ t in δ..(1 - δ), fejerReal N t ≤ 1 / (4 * (N : ℝ) * δ ^ 2) := by
    have hle : δ ≤ 1 - δ := by linarith
    calc ∫ t in δ..(1 - δ), fejerReal N t
        ≤ ∫ _t in δ..(1 - δ), (1 / (4 * (N : ℝ) * δ ^ 2)) :=
          intervalIntegral.integral_mono_on hle (hint _ _) intervalIntegrable_const fun t ht =>
            fejerReal_le_of_mem_Icc hN hδ0 ht.1 ht.2
      _ = ((1 - δ) - δ) * (1 / (4 * (N : ℝ) * δ ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 1 * (1 / (4 * (N : ℝ) * δ ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (4 * (N : ℝ) * δ ^ 2) := one_mul _
  have htot := integral_fejerReal_zero_one hN
  linarith

/-- Trigonometric majorant `T_{δ, N}(u) = ∫_{-δ}^{1/2+δ} F_N(u - t) dt + 1 / (4 N δ^2)`. -/
private noncomputable def trigMajReal (δ : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  (∫ t in (-δ)..(1 / 2 + δ), fejerReal N (u - t)) + 1 / (4 * (N : ℝ) * δ ^ 2)

/-- Fourier coefficients of `trigMajReal δ N`. -/
private noncomputable def trigCoeff (δ : ℝ) (N : ℕ) (h : ℤ) : ℂ :=
  if h = 0 then
    (((1 / 2 + 2 * δ + 1 / (4 * (N : ℝ) * δ ^ 2)) : ℝ) : ℂ)
  else
    ((1 - (|h| : ℝ) / (N : ℝ) : ℝ) : ℂ) * ∫ t in (-δ)..(1 / 2 + δ), eC (-(h : ℝ) * t)

private lemma trigMajReal_nonneg {δ : ℝ} (hδ0 : 0 < δ) (N : ℕ) (u : ℝ) :
    0 ≤ trigMajReal δ N u := by
  unfold trigMajReal
  have hint : 0 ≤ ∫ t in (-δ)..(1 / 2 + δ), fejerReal N (u - t) :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => fejerReal_nonneg N (u - t)
  have h2 : 0 ≤ 1 / (4 * (N : ℝ) * δ ^ 2) := by positivity
  linarith

/-- Pointwise majorant property: `1 ≤ trigMajReal δ N u` whenever `Int.fract u < 1 / 2`. -/
private lemma one_le_trigMajReal_of_fract_lt_half {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : Int.fract u < 1 / 2) :
    1 ≤ trigMajReal δ N u := by
  unfold trigMajReal
  set v := Int.fract u
  have hv0 : 0 ≤ v := Int.fract_nonneg u
  have hv1 : v < 1 / 2 := hu
  have hper : ∀ t : ℝ, fejerReal N (u - t) = fejerReal N (v - t) := by
    intro t
    have hdiff : u - t = (v - t) + (⌊u⌋ : ℤ) := by
      dsimp only [v]
      linarith [Int.fract_add_floor u]
    rw [hdiff]
    exact fejerReal_periodic N (v - t) ⌊u⌋
  have hcongr : ∫ t in (-δ)..(1 / 2 + δ), fejerReal N (u - t) =
      ∫ t in (-δ)..(1 / 2 + δ), fejerReal N (v - t) :=
    intervalIntegral.integral_congr fun t _ => hper t
  have hsub : ∫ t in (-δ)..(1 / 2 + δ), fejerReal N (v - t) =
      ∫ s in (v - (1 / 2 + δ))..(v + δ), fejerReal N s := by
    have := intervalIntegral.integral_comp_sub_left (f := fejerReal N) (a := -δ) (b := 1 / 2 + δ) v
    rwa [sub_neg_eq_add] at this
  have hint : ∀ a b : ℝ, IntervalIntegrable (fejerReal N) MeasureTheory.volume a b :=
    fun a b => (continuous_fejerReal N).intervalIntegrable a b
  have hmono : ∫ s in (-δ)..δ, fejerReal N s ≤
      ∫ s in (v - (1 / 2 + δ))..(v + δ), fejerReal N s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint (v - (1 / 2 + δ)) (-δ)) (hint (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint (v - (1 / 2 + δ)) δ) (hint δ (v + δ))
    have hnn1 : 0 ≤ ∫ s in (v - (1 / 2 + δ))..(-δ), fejerReal N s :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => fejerReal_nonneg N _
    have hnn2 : 0 ≤ ∫ s in δ..(v + δ), fejerReal N s :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => fejerReal_nonneg N _
    linarith
  have hmass := integral_fejerReal_neg_delta_delta hN hδ0 hδ
  rw [hcongr, hsub]
  linarith

/-- Exact finite trigonometric polynomial representation of `trigMajReal δ N u`. -/
private lemma trigMajReal_eq_sum {δ : ℝ} {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    ((trigMajReal δ N u : ℝ) : ℂ) =
      ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), trigCoeff δ N h * eC ((h : ℝ) * u) := by
  unfold trigMajReal
  push_cast
  rw [← intervalIntegral.integral_ofReal]
  have hcongr : (fun t : ℝ => ((fejerReal N (u - t) : ℝ) : ℂ)) =
      fun t : ℝ => ∑ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((1 - (|h| : ℝ) / (N : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * u)) * eC (-(h : ℝ) * t) := by
    ext t
    rw [fejerReal_eq_trigSum hN]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_sub, eC_sub]
    have hneg : -((h : ℝ) * t) = -(h : ℝ) * t := by ring
    rw [hneg]
    ring
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · have hpull : ∀ h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ∫ t in (-δ)..(1 / 2 + δ),
          (((1 - (|h| : ℝ) / (N : ℝ) : ℝ) : ℂ) * eC ((h : ℝ) * u)) * eC (-(h : ℝ) * t) =
        (((1 - (|h| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          ∫ t in (-δ)..(1 / 2 + δ), eC (-(h : ℝ) * t)) * eC ((h : ℝ) * u) := by
      intro h _
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [Finset.sum_congr rfl hpull]
    have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Ioo]; omega
    rw [← Finset.add_sum_erase _ _ h0mem]
    symm
    rw [← Finset.add_sum_erase _ _ h0mem]
    have hrest : ∑ h ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0, trigCoeff δ N h * eC ((h : ℝ) * u) =
        ∑ h ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
          (((1 - (|h| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            ∫ t in (-δ)..(1 / 2 + δ), eC (-(h : ℝ) * t)) * eC ((h : ℝ) * u) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      have hne : h ≠ 0 := (Finset.mem_erase.mp hh).1
      simp [trigCoeff, hne]
    rw [hrest]
    have h0term : trigCoeff δ N 0 * eC ((0 : ℤ) * u) =
        (((1 - (|(0 : ℤ)| : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          ∫ t in (-δ)..(1 / 2 + δ), eC (-((0 : ℤ) : ℝ) * t)) * eC ((0 : ℤ) * u) +
        1 / (4 * (N : ℂ) * (δ : ℂ) ^ 2) := by
      simp only [trigCoeff, ite_true, Int.cast_zero, zero_mul, neg_zero, eC_zero, mul_one,
        abs_zero, zero_div, sub_zero, intervalIntegral.integral_const, Complex.real_smul]
      push_cast
      ring
    rw [h0term]
    ring
  · intro h _
    exact (continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- Coefficient bounds: for `0 < δ < 1 / 8` and `1 / (4 * δ ^ 3) ≤ N`,
`‖trigCoeff δ N h‖ ≤ 1` for all `h ∈ (-N, N)` and `trigCoeff δ N 0 = ((c₀ : ℝ) : ℂ)` with
`c₀ ≤ 1 / 2 + 3 * δ`. -/
private lemma norm_trigCoeff_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    {N : ℕ} (hN : 1 ≤ N) (hN_big : 1 / (4 * δ ^ 3) ≤ (N : ℝ))
    {h : ℤ} (hh : h ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ)) :
    ‖trigCoeff δ N h‖ ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have herr_le : 1 / (4 * (N : ℝ) * δ ^ 2) ≤ δ := by
    have hmul : 1 ≤ (N : ℝ) * (4 * δ ^ 3) := (div_le_iff₀ (by positivity)).mp hN_big
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold trigCoeff
  split_ifs with h0
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs_le : (|h| : ℝ) ≤ (N : ℝ) := by
      simp only [Finset.mem_Ioo] at hh
      have : |h| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast this
    have hfac_nn : 0 ≤ 1 - (|h| : ℝ) / (N : ℝ) := by
      have : (|h| : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr habs_le
      linarith
    have hfac_le1 : |1 - (|h| : ℝ) / (N : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg hfac_nn]
      have : 0 ≤ (|h| : ℝ) / (N : ℝ) := by positivity
      linarith
    have hint_le : ‖∫ t in (-δ)..(1 / 2 + δ), eC (-(h : ℝ) * t)‖ ≤ 1 := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := 1 / 2 + δ)
        (C := 1) (f := fun t : ℝ => eC (-(h : ℝ) * t)) fun t _ => by rw [norm_eC]
      rw [one_mul, abs_of_nonneg (by linarith)] at h1
      linarith
    calc |1 - (|h| : ℝ) / (N : ℝ)| * ‖∫ t in (-δ)..(1 / 2 + δ), eC (-(h : ℝ) * t)‖
        ≤ 1 * 1 := mul_le_mul hfac_le1 hint_le (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

/-- Geometric tail helper `∑ r ∈ range k, (1 / p) ^ r ≤ 2` for `p ≥ 2`. -/
private lemma geom_inv_prime_le_two {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∑ r ∈ Finset.range k, (1 / (p : ℝ)) ^ r ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlt1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
  rw [geom_sum_eq (ne_of_lt hlt1)]
  have heq : ((1 / (p : ℝ)) ^ k - 1) / (1 / (p : ℝ) - 1) =
      (1 - (1 / (p : ℝ)) ^ k) / (1 - 1 / (p : ℝ)) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [heq]
  have hden : 1 / 2 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hnum : 1 - (1 / (p : ℝ)) ^ k ≤ 1 := by
    have : 0 ≤ (1 / (p : ℝ)) ^ k := by positivity
    linarith
  calc (1 - (1 / (p : ℝ)) ^ k) / (1 - 1 / (p : ℝ))
      ≤ 1 / (1 / 2) := div_le_div₀ (by norm_num) hnum (by norm_num) hden
    _ = 2 := by norm_num

/-- Total frequency magnitude bound: `|∑ j : Fin k, h j / p^(j+1)| ≤ 2 * N / p`. -/
private lemma freq_total_bound {k N p : ℕ} (hp : 2 ≤ p)
    {h : Fin k → ℤ} (hbd : ∀ j : Fin k, |h j| ≤ (N : ℤ)) :
    |∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)| ≤ 2 * (N : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  calc |∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)|
      ≤ ∑ j : Fin k, |(h j : ℝ) / (p : ℝ) ^ (j.1 + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, (N : ℝ) / (p : ℝ) * (1 / (p : ℝ)) ^ j.1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_div, abs_of_pos (pow_pos hp_pos _)]
        have hhj : |(h j : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hbd j
        rw [pow_succ', one_div_pow]
        calc |(h j : ℝ)| / ((p : ℝ) * (p : ℝ) ^ j.1)
            ≤ (N : ℝ) / ((p : ℝ) * (p : ℝ) ^ j.1) := div_le_div_of_nonneg_right hhj (by positivity)
          _ = (N : ℝ) / (p : ℝ) * (1 / (p : ℝ) ^ j.1) := by ring
    _ = (N : ℝ) / (p : ℝ) * ∑ j : Fin k, (1 / (p : ℝ)) ^ j.1 := by rw [← Finset.mul_sum]
    _ = (N : ℝ) / (p : ℝ) * ∑ r ∈ Finset.range k, (1 / (p : ℝ)) ^ r := by
        congr 1; exact Fin.sum_univ_eq_sum_range (fun r => (1 / (p : ℝ)) ^ r) k
    _ ≤ (N : ℝ) / (p : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (geom_inv_prime_le_two hp k) (by positivity)
    _ = 2 * (N : ℝ) / (p : ℝ) := by ring

/-- Leading tail bound for finite base-`p` frequency sums:
`|∑_{j > s} h j / p^(j+1)| ≤ (2 * N / p) * (|h s| / p^(s+1))`. -/
private lemma freq_tail_bound {k N p : ℕ} (hp : 2 ≤ p)
    {h : Fin k → ℤ} (hbd : ∀ j : Fin k, |h j| ≤ (N : ℤ))
    {s : Fin k} (hs_ne : h s ≠ 0) :
    |∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1),
        (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)| ≤
      (2 * (N : ℝ) / (p : ℝ)) * (|(h s : ℝ)| / (p : ℝ) ^ (s.1 + 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hs1 : (1 : ℝ) ≤ |(h s : ℝ)| := by
    have : (1 : ℤ) ≤ |h s| := Int.one_le_abs hs_ne
    exact_mod_cast this
  have hsum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1),
        (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)| ≤
      (N : ℝ) / (p : ℝ) ^ (s.1 + 2) * ∑ r ∈ Finset.range k, (1 / (p : ℝ)) ^ r := by
    calc |∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1),
            (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)|
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1),
            |(h j : ℝ) / (p : ℝ) ^ (j.1 + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1),
            (N : ℝ) / (p : ℝ) ^ (s.1 + 2) * (1 / (p : ℝ)) ^ (j.1 - (s.1 + 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hgt : s.1 < j.1 := (Finset.mem_filter.mp hj).2
          rw [abs_div, abs_of_pos (pow_pos hp_pos _)]
          have hhj : |(h j : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hbd j
          have hexp : j.1 + 1 = (s.1 + 2) + (j.1 - (s.1 + 1)) := by omega
          rw [hexp, pow_add, one_div_pow]
          calc |(h j : ℝ)| / ((p : ℝ) ^ (s.1 + 2) * (p : ℝ) ^ (j.1 - (s.1 + 1)))
              ≤ (N : ℝ) / ((p : ℝ) ^ (s.1 + 2) * (p : ℝ) ^ (j.1 - (s.1 + 1))) :=
                div_le_div_of_nonneg_right hhj (by positivity)
            _ = (N : ℝ) / (p : ℝ) ^ (s.1 + 2) * (1 / (p : ℝ) ^ (j.1 - (s.1 + 1))) := by ring
      _ = (N : ℝ) / (p : ℝ) ^ (s.1 + 2) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1),
              (1 / (p : ℝ)) ^ (j.1 - (s.1 + 1)) := by rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) / (p : ℝ) ^ (s.1 + 2) * ∑ r ∈ Finset.range k, (1 / (p : ℝ)) ^ r := by
          gcongr
          set F := Finset.univ.filter (fun j : Fin k => s.1 < j.1)
          have hinj : Set.InjOn (fun j : Fin k => j.1 - (s.1 + 1)) (F : Set (Fin k)) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha' : s.1 < a.1 := (Finset.mem_filter.mp ha).2
            have hb' : s.1 < b.1 := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          have hsub : F.image (fun j : Fin k => j.1 - (s.1 + 1)) ⊆ Finset.range k := by
            intro r hr
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
            rw [Finset.mem_range]
            omega
          rw [← Finset.sum_image (f := fun r => (1 / (p : ℝ)) ^ r) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  calc |∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1),
          (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)|
      ≤ (N : ℝ) / (p : ℝ) ^ (s.1 + 2) * 2 :=
        hsum_le.trans (mul_le_mul_of_nonneg_left (geom_inv_prime_le_two hp k) (by positivity))
    _ = (2 * (N : ℝ) / (p : ℝ)) * (1 / (p : ℝ) ^ (s.1 + 1)) := by
        rw [pow_succ]; ring
    _ ≤ (2 * (N : ℝ) / (p : ℝ)) * (|(h s : ℝ)| / (p : ℝ) ^ (s.1 + 1)) := by
        gcongr

/-- Decomposition of a nonzero frequency vector `h : Fin k → ℤ` at its smallest nonzero index. -/
private lemma exists_min_nonzero {k : ℕ} {h : Fin k → ℤ} (hne : h ≠ 0) :
    ∃ s : Fin k, h s ≠ 0 ∧ ∀ j : Fin k, j.1 < s.1 → h j = 0 := by
  have hex : ∃ j : Fin k, h j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  set S := (Finset.univ.filter (fun j : Fin k => h j ≠ 0))
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  set s := S.min' hS
  have hs_mem : s ∈ S := Finset.min'_mem S hS
  refine ⟨s, (Finset.mem_filter.mp hs_mem).2, fun j hj => ?_⟩
  by_contra hne_j
  have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
  have hle : s ≤ j := Finset.min'_le S j hj_mem
  have : s.1 ≤ j.1 := hle
  omega

/-- Splitting `∑ j : Fin k, h j / p^(j+1)` at the smallest nonzero index `s`. -/
private lemma freq_sum_split_at_min {k : ℕ} {h : Fin k → ℤ} {s : Fin k}
    (hmin : ∀ j : Fin k, j.1 < s.1 → h j = 0) (p : ℕ) :
    ∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1) =
      (h s : ℝ) / (p : ℝ) ^ (s.1 + 1) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1),
        (h j : ℝ) / (p : ℝ) ^ (j.1 + 1) := by
  have h1 : ∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 ≤ j.1),
        (h j : ℝ) / (p : ℝ) ^ (j.1 + 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    rw [hmin j hnot, Int.cast_zero, zero_div]
  have h2 : Finset.univ.filter (fun j : Fin k => s.1 ≤ j.1) =
      insert s (Finset.univ.filter (fun j : Fin k => s.1 < j.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h1, h2, Finset.sum_insert]
  simp

/-- Reverse triangle inequality `|a| - |b| ≤ |a + b|`. -/
private lemma abs_sub_abs_le_abs_add_real (a b : ℝ) : |a| - |b| ≤ |a + b| := by
  have h := abs_add_le (a + b) (-b)
  simp only [add_neg_cancel_right, abs_neg] at h
  linarith

/-- Product of reals `≥ 1` is `≥ 1`. -/
private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Product of reals in `[0, 1]` is `≤ 1`. -/
private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have h1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hp0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hp1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Basic bounds for `p ∈ coreBlock M x d` when `1 ≤ d ≤ K`. -/
private lemma coreBlock_mem_props {K d N x p : ℕ} {M : ℝ}
    (hd1 : 1 ≤ d) (hdK : d ≤ K) (hM : 1 ≤ M) (hx : 1 ≤ x)
    (hx_big : max 16 (16 * (N : ℝ) + 1) ≤ (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)))
    (hp : p ∈ coreBlock M x d) :
    (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) < (p : ℝ) ∧
    16 * (N : ℝ) < (p : ℝ) ∧ 2 ≤ p ∧ (p : ℝ) ^ d ≤ (x : ℝ) / M := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpow_gt16N : 16 * (N : ℝ) < (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hx_big)
  have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  have hp_gt : (2 * (x : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) + 1)) < (p : ℝ) :=
    (Nat.floor_lt (by positivity)).mp hIoc.1
  have hp_le : (p : ℝ) ≤ ((x : ℝ) / M) ^ ((1 : ℝ) / (d : ℝ)) :=
    (Nat.le_floor_iff (by positivity)).mp hIoc.2
  have hgt_xpow : (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) < (p : ℝ) := by
    calc (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))
        ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / ((K : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (2 * (x : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (show d + 1 ≤ K + 1 by omega)))
      _ < (p : ℝ) := hp_gt
  have hp_pd : (p : ℝ) ^ d ≤ (x : ℝ) / M := by
    calc (p : ℝ) ^ d
        ≤ (((x : ℝ) / M) ^ ((1 : ℝ) / (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) hp_le d
      _ = (x : ℝ) / M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  exact ⟨hgt_xpow, lt_trans hxpow_gt16N hgt_xpow, (Finset.mem_filter.mp hp).2.two_le, hp_pd⟩

/-- Single nonzero frequency sum lower bound: `M / (4 * x) ≤ |∑ j : Fin k, h j / p^(j+1)|`. -/
private lemma single_freq_abs_ge {k N p x : ℕ} {M : ℝ}
    (hp2 : 2 ≤ p) (hp16 : 16 * (N : ℝ) < (p : ℝ)) (hpk : (p : ℝ) ^ k ≤ (x : ℝ) / M)
    (hM : 1 ≤ M) (hx : 1 ≤ x)
    {h : Fin k → ℤ} (hbd : ∀ j : Fin k, |h j| ≤ (N : ℤ)) (hh : h ≠ 0) :
    M / (4 * (x : ℝ)) ≤ |∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)| := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  obtain ⟨s, hs_ne, hs_min⟩ := exists_min_nonzero hh
  rw [freq_sum_split_at_min hs_min p]
  have htail := freq_tail_bound hp2 hbd hs_ne
  have hratio : 2 * (N : ℝ) / (p : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hs1 : (1 : ℝ) ≤ |(h s : ℝ)| := by exact_mod_cast Int.one_le_abs hs_ne
  have hp_pow_le : (p : ℝ) ^ (s.1 + 1) ≤ (x : ℝ) / M :=
    le_trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)) hpk
  have htri := abs_sub_abs_le_abs_add_real ((h s : ℝ) / (p : ℝ) ^ (s.1 + 1))
    (∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1), (h j : ℝ) / (p : ℝ) ^ (j.1 + 1))
  rw [abs_div, abs_of_pos (pow_pos (by positivity : (0 : ℝ) < p) _)] at htri
  have hnn : 0 ≤ |(h s : ℝ)| / (p : ℝ) ^ (s.1 + 1) := by positivity
  have h1 : (1 / 2) * (|(h s : ℝ)| / (p : ℝ) ^ (s.1 + 1)) ≤
      |(h s : ℝ) / (p : ℝ) ^ (s.1 + 1) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1),
          (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)| := by nlinarith
  have h2 : M / (x : ℝ) ≤ |(h s : ℝ)| / (p : ℝ) ^ (s.1 + 1) := by
    calc M / (x : ℝ) = 1 / ((x : ℝ) / M) := by field_simp [hxpos.ne', show M ≠ 0 by linarith]
      _ ≤ 1 / (p : ℝ) ^ (s.1 + 1) := one_div_le_one_div_of_le (by positivity) hp_pow_le
      _ ≤ |(h s : ℝ)| / (p : ℝ) ^ (s.1 + 1) := div_le_div_of_nonneg_right hs1 (by positivity)
  have h3 : M / (4 * (x : ℝ)) = (1 / 4) * (M / (x : ℝ)) := by ring
  have h4 : 0 ≤ M / (x : ℝ) := by positivity
  linarith

/-- Two nonzero frequencies separated by at least a factor of `2` in leading term satisfy
`M / (4 * x) ≤ |θ|`. -/
private lemma both_freq_abs_ge {k l N p q x : ℕ} {M : ℝ}
    (hp2 : 2 ≤ p) (hp16 : 16 * (N : ℝ) < (p : ℝ)) (hpk : (p : ℝ) ^ k ≤ (x : ℝ) / M)
    (hq2 : 2 ≤ q) (hq16 : 16 * (N : ℝ) < (q : ℝ)) (hql : (q : ℝ) ^ l ≤ (x : ℝ) / M)
    (hM : 1 ≤ M) (hx : 1 ≤ x)
    {h : Fin k → ℤ} {m : Fin l → ℤ}
    (hbd : ∀ j : Fin k, |h j| ≤ (N : ℤ)) (mbd : ∀ i : Fin l, |m i| ≤ (N : ℤ))
    {s : Fin k} (hs_ne : h s ≠ 0) (hs_min : ∀ j : Fin k, j.1 < s.1 → h j = 0)
    {r : Fin l} (hr_ne : m r ≠ 0) (hr_min : ∀ i : Fin l, i.1 < r.1 → m i = 0)
    {Q₀ : ℝ} (hQ₀_pos : 0 < Q₀)
    (hQ₀_pow : Q₀ ^ (r.1 + 1) = |(m r : ℝ)| / |(h s : ℝ)| * (p : ℝ) ^ (s.1 + 1))
    (hsep : (q : ℝ) < Q₀ / 2 ∨ 2 * Q₀ < (q : ℝ)) :
    M / (4 * (x : ℝ)) ≤
      |(∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
       (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))| := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hs1 : (1 : ℝ) ≤ |(h s : ℝ)| := by exact_mod_cast Int.one_le_abs hs_ne
  have hr1 : (1 : ℝ) ≤ |(m r : ℝ)| := by exact_mod_cast Int.one_le_abs hr_ne
  set A := |(h s : ℝ)| / (p : ℝ) ^ (s.1 + 1)
  set B := |(m r : ℝ)| / (q : ℝ) ^ (r.1 + 1)
  set t₁ := ∑ j ∈ Finset.univ.filter (fun j : Fin k => s.1 < j.1), (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)
  set t₂ := ∑ i ∈ Finset.univ.filter (fun i : Fin l => r.1 < i.1), (m i : ℝ) / (q : ℝ) ^ (i.1 + 1)
  have hθ_eq : (∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
      (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1)) =
      ((h s : ℝ) / (p : ℝ) ^ (s.1 + 1) + (m r : ℝ) / (q : ℝ) ^ (r.1 + 1)) + (t₁ + t₂) := by
    rw [freq_sum_split_at_min hs_min p, freq_sum_split_at_min hr_min q]; ring
  have ht1 : |t₁| ≤ (1 / 8) * A := by
    have h1 := freq_tail_bound hp2 hbd hs_ne
    have h2 : 2 * (N : ℝ) / (p : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have ht2 : |t₂| ≤ (1 / 8) * B := by
    have h1 := freq_tail_bound hq2 mbd hr_ne
    have h2 : 2 * (N : ℝ) / (q : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have htri : |(h s : ℝ) / (p : ℝ) ^ (s.1 + 1) + (m r : ℝ) / (q : ℝ) ^ (r.1 + 1)| -
      (|t₁| + |t₂|) ≤
      |(∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
       (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))| := by
    rw [hθ_eq]
    have h1 := abs_sub_abs_le_abs_add_real
      ((h s : ℝ) / (p : ℝ) ^ (s.1 + 1) + (m r : ℝ) / (q : ℝ) ^ (r.1 + 1)) (t₁ + t₂)
    have h2 := abs_add_le t₁ t₂
    linarith
  rcases hsep with hlt | hgt
  · -- `q < Q₀ / 2` ⇒ `A < B / 2`
    have hqpow : (q : ℝ) ^ (r.1 + 1) < (1 / 2) * Q₀ ^ (r.1 + 1) := by
      calc (q : ℝ) ^ (r.1 + 1)
          < (Q₀ / 2) ^ (r.1 + 1) := pow_lt_pow_left₀ hlt (by positivity) (by omega)
        _ = (1 / 2) ^ (r.1 + 1) * Q₀ ^ (r.1 + 1) := by rw [div_eq_mul_inv, mul_pow]; ring
        _ ≤ (1 / 2) * Q₀ ^ (r.1 + 1) := by
            gcongr
            calc (1 / 2 : ℝ) ^ (r.1 + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              _ = 1 / 2 := pow_one _
    rw [hQ₀_pow] at hqpow
    have hAB : A < (1 / 2) * B := by
      dsimp only [A, B]
      rw [div_lt_iff₀ (by positivity)]
      have hpos_hs : 0 < |(h s : ℝ)| := by linarith
      have h1 : |(h s : ℝ)| * (q : ℝ) ^ (r.1 + 1) <
          (1 / 2) * |(m r : ℝ)| * (p : ℝ) ^ (s.1 + 1) := by
        have := mul_lt_mul_of_pos_left hqpow hpos_hs
        have heq : |(h s : ℝ)| * ((1 / 2) * (|(m r : ℝ)| / |(h s : ℝ)| * (p : ℝ) ^ (s.1 + 1))) =
            (1 / 2) * |(m r : ℝ)| * (p : ℝ) ^ (s.1 + 1) := by field_simp [hpos_hs.ne']
        linarith
      have h2 : (1 / 2) * (|(m r : ℝ)| / (q : ℝ) ^ (r.1 + 1)) * (p : ℝ) ^ (s.1 + 1) =
          ((1 / 2) * |(m r : ℝ)| * (p : ℝ) ^ (s.1 + 1)) / (q : ℝ) ^ (r.1 + 1) := by ring
      rw [h2, lt_div_iff₀ (by positivity)]
      linarith
    have hlead : B - A ≤ |(h s : ℝ) / (p : ℝ) ^ (s.1 + 1) + (m r : ℝ) / (q : ℝ) ^ (r.1 + 1)| := by
      have := abs_sub_abs_le_abs_add_real ((m r : ℝ) / (q : ℝ) ^ (r.1 + 1))
        ((h s : ℝ) / (p : ℝ) ^ (s.1 + 1))
      rw [abs_div, abs_div, abs_of_pos (pow_pos (by positivity : (0 : ℝ) < q) _),
        abs_of_pos (pow_pos (by positivity : (0 : ℝ) < p) _),
        add_comm ((m r : ℝ) / (q : ℝ) ^ (r.1 + 1))] at this
      exact this
    have hq_le : (q : ℝ) ^ (r.1 + 1) ≤ (x : ℝ) / M :=
      le_trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega)) (by omega)) hql
    have hB_low : M / (x : ℝ) ≤ B := by
      dsimp only [B]
      calc M / (x : ℝ) = 1 / ((x : ℝ) / M) := by field_simp [hxpos.ne', show M ≠ 0 by linarith]
        _ ≤ 1 / (q : ℝ) ^ (r.1 + 1) := one_div_le_one_div_of_le (by positivity) hq_le
        _ ≤ |(m r : ℝ)| / (q : ℝ) ^ (r.1 + 1) := div_le_div_of_nonneg_right hr1 (by positivity)
    have h4 : M / (4 * (x : ℝ)) = (1 / 4) * (M / (x : ℝ)) := by ring
    have hMx_nn : 0 ≤ M / (x : ℝ) := by positivity
    linarith
  · -- `2 * Q₀ < q` ⇒ `B < A / 2`
    have hqpow : 2 * Q₀ ^ (r.1 + 1) < (q : ℝ) ^ (r.1 + 1) := by
      calc 2 * Q₀ ^ (r.1 + 1)
          ≤ (2 : ℝ) ^ (r.1 + 1) * Q₀ ^ (r.1 + 1) := by
            gcongr
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (2 : ℝ) ^ (r.1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (2 * Q₀) ^ (r.1 + 1) := (mul_pow 2 Q₀ _).symm
        _ < (q : ℝ) ^ (r.1 + 1) := pow_lt_pow_left₀ hgt (by positivity) (by omega)
    rw [hQ₀_pow] at hqpow
    have hBA : B < (1 / 2) * A := by
      dsimp only [A, B]
      rw [div_lt_iff₀ (by positivity)]
      have hpos_hs : 0 < |(h s : ℝ)| := by linarith
      have h1 : 2 * |(m r : ℝ)| * (p : ℝ) ^ (s.1 + 1) <
          |(h s : ℝ)| * (q : ℝ) ^ (r.1 + 1) := by
        have := mul_lt_mul_of_pos_left hqpow hpos_hs
        have heq : |(h s : ℝ)| * (2 * (|(m r : ℝ)| / |(h s : ℝ)| * (p : ℝ) ^ (s.1 + 1))) =
            2 * |(m r : ℝ)| * (p : ℝ) ^ (s.1 + 1) := by field_simp [hpos_hs.ne']
        linarith
      have h2 : (1 / 2) * (|(h s : ℝ)| / (p : ℝ) ^ (s.1 + 1)) * (q : ℝ) ^ (r.1 + 1) =
          ((1 / 2) * |(h s : ℝ)| * (q : ℝ) ^ (r.1 + 1)) / (p : ℝ) ^ (s.1 + 1) := by ring
      rw [h2, lt_div_iff₀ (by positivity)]
      linarith
    have hlead : A - B ≤ |(h s : ℝ) / (p : ℝ) ^ (s.1 + 1) + (m r : ℝ) / (q : ℝ) ^ (r.1 + 1)| := by
      have := abs_sub_abs_le_abs_add_real ((h s : ℝ) / (p : ℝ) ^ (s.1 + 1))
        ((m r : ℝ) / (q : ℝ) ^ (r.1 + 1))
      rw [abs_div, abs_div, abs_of_pos (pow_pos (by positivity : (0 : ℝ) < q) _),
        abs_of_pos (pow_pos (by positivity : (0 : ℝ) < p) _)] at this
      exact this
    have hp_le : (p : ℝ) ^ (s.1 + 1) ≤ (x : ℝ) / M :=
      le_trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by omega)) hpk
    have hA_low : M / (x : ℝ) ≤ A := by
      dsimp only [A]
      calc M / (x : ℝ) = 1 / ((x : ℝ) / M) := by field_simp [hxpos.ne', show M ≠ 0 by linarith]
        _ ≤ 1 / (p : ℝ) ^ (s.1 + 1) := one_div_le_one_div_of_le (by positivity) hp_le
        _ ≤ |(h s : ℝ)| / (p : ℝ) ^ (s.1 + 1) := div_le_div_of_nonneg_right hs1 (by positivity)
    have h4 : M / (4 * (x : ℝ)) = (1 / 4) * (M / (x : ℝ)) := by ring
    have hMx_nn : 0 ≤ M / (x : ℝ) := by positivity
    linarith

/-- Uniform bound on bad `q ∈ coreBlock M x l` with `Q₀ / 2 ≤ q ≤ 2 * Q₀`. -/
private lemma bad_q_sum_le {K l N x : ℕ} {M Q₀ : ℝ}
    [DecidablePred (fun q : ℕ => Q₀ / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q₀)]
    (hl1 : 1 ≤ l) (hlK : l ≤ K) (hM : 1 ≤ M) (hx : 1 ≤ x)
    (hx_big : max 16 (16 * (N : ℝ) + 1) ≤ (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) :
    ∑ q ∈ (coreBlock M x l).filter (fun q : ℕ => Q₀ / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q₀),
      (1 : ℝ) / (q : ℝ) ≤ 200 * ((K : ℝ) + 1) / Real.log (x : ℝ) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hxpow_ge16 : (16 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) :=
    le_trans (le_max_left _ _) hx_big
  have hlogx_pos : 0 < Real.log (x : ℝ) := by
    have hgt1 : (1 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) := by linarith
    have hl := Real.log_pos hgt1
    rw [Real.log_rpow hxpos] at hl
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hl
  let isBad : ℕ → Prop := fun q => Q₀ / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q₀
  change ∑ q ∈ (coreBlock M x l).filter isBad, (1 : ℝ) / (q : ℝ) ≤ _
  by_cases hemp : ((coreBlock M x l).filter isBad).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hemp
    have hq₀_core : q₀ ∈ coreBlock M x l := (Finset.mem_filter.mp hq₀).1
    have hq₀_bad : isBad q₀ := (Finset.mem_filter.mp hq₀).2
    obtain ⟨hq₀_gt, _, _, _⟩ := coreBlock_mem_props hl1 hlK hM hx hx_big hq₀_core
    have h2Q_gt : (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) < 2 * Q₀ := lt_of_lt_of_le hq₀_gt hq₀_bad.2
    have hQ4 : 4 ≤ Q₀ := by linarith
    have hsub : (coreBlock M x l).filter isBad ⊆
        (Finset.Icc ⌈Q₀ / 2⌉₊ ⌊2 * Q₀⌋₊).filter Nat.Prime := by
      intro q hq
      have hq1 := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hq1.2.1,
        Nat.le_floor hq1.2.2⟩, (Finset.mem_filter.mp hq1.1).2⟩
    have hlogQ_ge : (1 / 2) * (1 / ((K : ℝ) + 1)) * Real.log (x : ℝ) ≤ Real.log Q₀ := by
      set u := (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))
      have hsq : u ≤ Q₀ ^ 2 := by nlinarith
      have hlog := Real.log_le_log (by linarith) hsq
      rw [Real.log_pow, Real.log_rpow hxpos] at hlog
      push_cast at hlog
      linarith
    calc ∑ q ∈ (coreBlock M x l).filter isBad, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ (Finset.Icc ⌈Q₀ / 2⌉₊ ⌊2 * Q₀⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 100 / Real.log Q₀ := mertens_bad_interval_le hQ4
      _ ≤ 100 / ((1 / 2) * (1 / ((K : ℝ) + 1)) * Real.log (x : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogQ_ge
      _ = 200 * ((K : ℝ) + 1) / Real.log (x : ℝ) := by
          field_simp [hlogx_pos.ne', show (K : ℝ) + 1 ≠ 0 by positivity]
          ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty]
    positivity

/-- Weighted pair sum of exponential sums for a fixed nonzero frequency pair `(h, m)`. -/
private lemma pair_expSum_bound {K k l N x : ℕ} {M : ℝ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hl1 : 1 ≤ l) (hlK : l ≤ K)
    (hM : 1 ≤ M) (hx : 1 ≤ x)
    (hx_big : (max 16 (16 * (N : ℝ) + 1)) ≤ (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)))
    {h : Fin k → ℤ} {m : Fin l → ℤ}
    (hbd : ∀ j : Fin k, |h j| ≤ (N : ℤ))
    (mbd : ∀ i : Fin l, |m i| ≤ (N : ℤ))
    (hnonzero : h ≠ 0 ∨ m ≠ 0) :
    ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
      (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
        ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
          eC ((n : ℝ) * ((∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                         (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))))‖ ≤
      (2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
        (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
      (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
        (200 * ((K : ℝ) + 1) / Real.log (x : ℝ)) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := by
    have hgt1 : (1 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) :=
      lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hx_big)
    have hl := Real.log_pos hgt1
    rw [Real.log_rpow hxpos] at hl
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hl
  have hθ_small : ∀ p ∈ coreBlock M x k, ∀ q ∈ coreBlock M x l,
      |(∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
       (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))| ≤ 1 / 2 := by
    intro p hp q hq
    obtain ⟨_, hp16, hp2, _⟩ := coreBlock_mem_props hk1 hkK hM hx hx_big hp
    obtain ⟨_, hq16, hq2, _⟩ := coreBlock_mem_props hl1 hlK hM hx hx_big hq
    have h1 := freq_total_bound hp2 hbd
    have h2 := freq_total_bound hq2 mbd
    have h1' : 2 * (N : ℝ) / (p : ℝ) < 1 / 8 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have h2' : 2 * (N : ℝ) / (q : ℝ) < 1 / 8 := by rw [div_lt_iff₀ (by positivity)]; linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hfrom_ge : ∀ {θ : ℝ}, M / (4 * (x : ℝ)) ≤ |θ| → |θ| ≤ 1 / 2 →
      ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x, eC ((n : ℝ) * θ)‖ ≤ 2 / M := by
    intro θ hge hle
    have hθ_pos : 0 < |θ| := lt_of_lt_of_le (by positivity) hge
    calc ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x, eC ((n : ℝ) * θ)‖
        ≤ 1 / (2 * (x : ℝ) * |θ|) := norm_avg_expSum_le hx hθ_pos hle
      _ ≤ 1 / (2 * (x : ℝ) * (M / (4 * (x : ℝ)))) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hge (by positivity))
      _ = 2 / M := by field_simp [hxpos.ne', show M ≠ 0 by linarith]; ring
  have hfactor : ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
      (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) * (2 / M) =
      (2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
        (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hnn_bad : 0 ≤ (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
      (200 * ((K : ℝ) + 1) / Real.log (x : ℝ)) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  by_cases hh : h = 0
  · have hm : m ≠ 0 := hnonzero.resolve_left (not_not.mpr hh)
    have hle : ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
        (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
          ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
            eC ((n : ℝ) * ((∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                           (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))))‖ ≤
        ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
          (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) * (2 / M) := by
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
        mul_le_mul_of_nonneg_left (hfrom_ge ?_ (hθ_small p hp q hq)) (by positivity)
      obtain ⟨_, hq16, hq2, hql⟩ := coreBlock_mem_props hl1 hlK hM hx hx_big hq
      rw [hh]
      simp only [Pi.zero_apply, Int.cast_zero, zero_div, Finset.sum_const_zero, zero_add]
      exact single_freq_abs_ge hq2 hq16 hql hM hx mbd hm
    linarith
  · by_cases hm : m = 0
    · have hle : ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
          (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
            ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
              eC ((n : ℝ) * ((∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                             (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))))‖ ≤
          ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
            (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) * (2 / M) := by
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_left (hfrom_ge ?_ (hθ_small p hp q hq)) (by positivity)
        obtain ⟨_, hp16, hp2, hpk⟩ := coreBlock_mem_props hk1 hkK hM hx hx_big hp
        rw [hm]
        simp only [Pi.zero_apply, Int.cast_zero, zero_div, Finset.sum_const_zero, add_zero]
        exact single_freq_abs_ge hp2 hp16 hpk hM hx hbd hh
      linarith
    · -- Both `h ≠ 0` and `m ≠ 0`
      obtain ⟨s, hs_ne, hs_min⟩ := exists_min_nonzero hh
      obtain ⟨r, hr_ne, hr_min⟩ := exists_min_nonzero hm
      have hinner : ∀ p ∈ coreBlock M x k,
          ∑ q ∈ coreBlock M x l,
            (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
              ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                eC ((n : ℝ) * ((∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                               (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))))‖ ≤
          (1 : ℝ) / (p : ℝ) * ((2 / M) * (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
            200 * ((K : ℝ) + 1) / Real.log (x : ℝ)) := by
        intro p hp
        obtain ⟨_, hp16, hp2, hpk⟩ := coreBlock_mem_props hk1 hkK hM hx hx_big hp
        have hs1 : (1 : ℝ) ≤ |(h s : ℝ)| := by exact_mod_cast Int.one_le_abs hs_ne
        have hr1 : (1 : ℝ) ≤ |(m r : ℝ)| := by exact_mod_cast Int.one_le_abs hr_ne
        set Q₀ : ℝ := (|(m r : ℝ)| / |(h s : ℝ)| * (p : ℝ) ^ (s.1 + 1)) ^
            ((1 : ℝ) / ((r.1 + 1 : ℕ) : ℝ))
        have hQ₀_pos : 0 < Q₀ := Real.rpow_pos_of_pos (by positivity) _
        have hQ₀_pow : Q₀ ^ (r.1 + 1) = |(m r : ℝ)| / |(h s : ℝ)| * (p : ℝ) ^ (s.1 + 1) := by
          dsimp only [Q₀]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          rw [one_div_mul_cancel (by positivity), Real.rpow_one]
        let isBad : ℕ → Prop := fun q => Q₀ / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q₀
        classical
        rw [← Finset.sum_filter_add_sum_filter_not (coreBlock M x l) isBad]
        have hbad_part : ∑ q ∈ (coreBlock M x l).filter isBad,
            (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
              ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                eC ((n : ℝ) * ((∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                               (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))))‖ ≤
            (1 : ℝ) / (p : ℝ) * (200 * ((K : ℝ) + 1) / Real.log (x : ℝ)) := by
          calc _ ≤ ∑ q ∈ (coreBlock M x l).filter isBad,
                (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) * 1 :=
              Finset.sum_le_sum fun q _ =>
                mul_le_mul_of_nonneg_left (norm_avg_expSum_le_one hx _) (by positivity)
            _ = (1 : ℝ) / (p : ℝ) * ∑ q ∈ (coreBlock M x l).filter isBad, (1 : ℝ) / (q : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ (1 : ℝ) / (p : ℝ) * (200 * ((K : ℝ) + 1) / Real.log (x : ℝ)) :=
                mul_le_mul_of_nonneg_left (bad_q_sum_le hl1 hlK hM hx hx_big) (by positivity)
        have hgood_part : ∑ q ∈ (coreBlock M x l).filter (fun q => ¬ isBad q),
            (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
              ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                eC ((n : ℝ) * ((∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                               (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))))‖ ≤
            (1 : ℝ) / (p : ℝ) * ((2 / M) * ∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) := by
          calc _ ≤ ∑ q ∈ (coreBlock M x l).filter (fun q => ¬ isBad q),
                (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) * (2 / M) := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hq' := Finset.mem_filter.mp hq
                obtain ⟨_, hq16, hq2, hql⟩ := coreBlock_mem_props hl1 hlK hM hx hx_big hq'.1
                have hsep : (q : ℝ) < Q₀ / 2 ∨ 2 * Q₀ < (q : ℝ) := by
                  dsimp only [isBad] at hq'
                  by_cases h1 : (q : ℝ) < Q₀ / 2
                  · exact Or.inl h1
                  · exact Or.inr (by linarith [not_and.mp hq'.2 (not_lt.mp h1)])
                refine mul_le_mul_of_nonneg_left (hfrom_ge ?_ (hθ_small p hp q hq'.1)) (by positivity)
                exact both_freq_abs_ge hp2 hp16 hpk hq2 hq16 hql hM hx hbd mbd
                  hs_ne hs_min hr_ne hr_min hQ₀_pos hQ₀_pow hsep
            _ ≤ ∑ q ∈ coreBlock M x l, (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) * (2 / M) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by positivity
            _ = (1 : ℝ) / (p : ℝ) * ((2 / M) * ∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => by ring
        linarith
      calc _ ≤ ∑ p ∈ coreBlock M x k,
              (1 : ℝ) / (p : ℝ) * ((2 / M) * (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
                200 * ((K : ℝ) + 1) / Real.log (x : ℝ)) := Finset.sum_le_sum hinner
        _ = (2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
              (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
            (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
              (200 * ((K : ℝ) + 1) / Real.log (x : ℝ)) := by
            rw [← Finset.sum_mul]; ring

/-- Core second-moment upper bound for a pair of blocks `(k, l)` using `trigMajReal δ N`. -/
private lemma coreBlock_pair_second_moment_le {K k l N x : ℕ} {δ M : ℝ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hl1 : 1 ≤ l) (hlK : l ≤ K)
    (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    (hN : 1 ≤ N) (hN_big : 1 / (4 * δ ^ 3) ≤ (N : ℝ))
    (hM : 1 ≤ M) (hx : 1 ≤ x)
    (hx_big : (max 16 (16 * (N : ℝ) + 1)) ≤ (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) :
    (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
        partialPrimeSum (coreBlock M x k) n * partialPrimeSum (coreBlock M x l) n ≤
      (1 / 2 + 3 * δ) ^ (k + l) *
        (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
        (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
      ((2 * N : ℝ) ^ (k + l)) *
        ((2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
          (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
         (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
          (200 * ((K : ℝ) + 1) / Real.log (x : ℝ))) := by
  have hδ2 : δ < 1 / 2 := by linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  set I_N : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
  set c₀ : ℝ := 1 / 2 + 2 * δ + 1 / (4 * (N : ℝ) * δ ^ 2)
  have hc₀_le : c₀ ≤ 1 / 2 + 3 * δ := by
    have hmul : 1 ≤ (N : ℝ) * (4 * δ ^ 3) := (div_le_iff₀ (by positivity)).mp hN_big
    have herr : 1 / (4 * (N : ℝ) * δ ^ 2) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    dsimp only [c₀]; linarith
  have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  -- Pointwise domination of `partialPrimeSum` by product of `trigMajReal`
  have hpw : ∀ (d : ℕ) (p : ℕ), p.Prime → ∀ n : ℕ,
      (if p ≤ n ∧ ¬ p ∣ n.centralBinom then (1 : ℝ) / (p : ℝ) else 0) ≤
      (1 : ℝ) / (p : ℝ) * ∏ j : Fin d, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1)) := by
    intro d p hp n
    have hprod_nn : 0 ≤ ∏ j : Fin d, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1)) :=
      Finset.prod_nonneg fun _ _ => trigMajReal_nonneg hδ0 N _
    split_ifs with hcond
    · have hgd : GoodDigits p d n := not_dvd_centralBinom_imp_goodDigits hp hcond.2
      rw [goodDigits_iff_fract hp.pos] at hgd
      have h1 : 1 ≤ ∏ j : Fin d, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1)) :=
        one_le_finset_prod _ _ fun j _ =>
          one_le_trigMajReal_of_fract_lt_half hδ0 hδ2 hN
            (hgd (j.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩))
      calc (1 : ℝ) / (p : ℝ) = (1 : ℝ) / (p : ℝ) * 1 := (mul_one _).symm
        _ ≤ (1 : ℝ) / (p : ℝ) * ∏ j : Fin d, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    · exact mul_nonneg (by positivity) hprod_nn
  -- Step 1: bound LHS by the trigonometric majorant average
  have hstep1 : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
      partialPrimeSum (coreBlock M x k) n * partialPrimeSum (coreBlock M x l) n ≤
      ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
        (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
          ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
            (∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
            (∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)))) := by
    have hmul_le : ∀ n ∈ Finset.Icc 1 x,
        partialPrimeSum (coreBlock M x k) n * partialPrimeSum (coreBlock M x l) n ≤
        ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
          (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
            ((∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
             (∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)))) := by
      intro n _
      have h1 : partialPrimeSum (coreBlock M x k) n ≤
          ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) *
            ∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1)) :=
        Finset.sum_le_sum fun p hp => hpw k p (Finset.mem_filter.mp hp).2 n
      have h2 : partialPrimeSum (coreBlock M x l) n ≤
          ∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ) *
            ∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)) :=
        Finset.sum_le_sum fun q hq => hpw l q (Finset.mem_filter.mp hq).2 n
      have hnn1 : 0 ≤ partialPrimeSum (coreBlock M x k) n :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hnn2 : 0 ≤ partialPrimeSum (coreBlock M x l) n :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hnn_rhs2 : 0 ≤ ∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ) *
          ∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)) :=
        hnn2.trans h2
      calc partialPrimeSum (coreBlock M x k) n * partialPrimeSum (coreBlock M x l) n
          ≤ (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) *
              ∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
            (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ) *
              ∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1))) :=
            mul_le_mul h1 h2 hnn2 (hnn1.trans h1)
        _ = ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
              (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
                ((∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
                 (∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)))) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    calc (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
            partialPrimeSum (coreBlock M x k) n * partialPrimeSum (coreBlock M x l) n
        ≤ (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
            (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
              ((∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
               (∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmul_le) (by positivity)
      _ = ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
            (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
              ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
                (∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
                (∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)))) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_sum]; ring
  -- Step 2: expand the trigonometric product in `ℂ` over `Fintype.piFinset`
  set Pk : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k => I_N
  set Pl : Finset (Fin l → ℤ) := Fintype.piFinset fun _ : Fin l => I_N
  have hexpand : ∀ p q : ℕ,
      ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
          (∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
          (∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)))) =
      (∑ h ∈ Pk, ∑ m ∈ Pl,
        (∏ j : Fin k, trigCoeff δ N (h j)) * (∏ i : Fin l, trigCoeff δ N (m i)) *
          ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
            eC ((n : ℝ) * ((∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                           (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re := by
    intro p q
    have hC : ((((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
          (∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
          (∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)))) : ℝ) : ℂ) =
        ∑ h ∈ Pk, ∑ m ∈ Pl,
          (∏ j : Fin k, trigCoeff δ N (h j)) * (∏ i : Fin l, trigCoeff δ N (m i)) *
            ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
              eC ((n : ℝ) * ((∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                             (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1))))) := by
      push_cast
      have hterm : ∀ n ∈ Finset.Icc 1 x,
          (∏ j : Fin k, ((trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1)) : ℝ) : ℂ)) *
          (∏ i : Fin l, ((trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)) : ℝ) : ℂ)) =
          ∑ h ∈ Pk, ∑ m ∈ Pl,
            (∏ j : Fin k, trigCoeff δ N (h j)) * (∏ i : Fin l, trigCoeff δ N (m i)) *
              eC ((n : ℝ) * ((∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                             (∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1)))) := by
        intro n _
        have hk_eq : (∏ j : Fin k, ((trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1)) : ℝ) : ℂ)) =
            ∑ h ∈ Pk, (∏ j : Fin k, trigCoeff δ N (h j)) *
              eC ((n : ℝ) * ∑ j : Fin k, (h j : ℝ) / (p : ℝ) ^ (j.1 + 1)) := by
          have h1 : (∏ j : Fin k, ((trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1)) : ℝ) : ℂ)) =
              ∏ j : Fin k, ∑ h ∈ I_N, trigCoeff δ N h *
                eC ((h : ℝ) * ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) :=
            Finset.prod_congr rfl fun j _ => trigMajReal_eq_sum hN _
          rw [h1, ← Finset.sum_prod_piFinset]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.prod_mul_distrib, Finset.mul_sum, eC_sum]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          congr 1; ring
        have hl_eq : (∏ i : Fin l, ((trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)) : ℝ) : ℂ)) =
            ∑ m ∈ Pl, (∏ i : Fin l, trigCoeff δ N (m i)) *
              eC ((n : ℝ) * ∑ i : Fin l, (m i : ℝ) / (q : ℝ) ^ (i.1 + 1)) := by
          have h1 : (∏ i : Fin l, ((trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)) : ℝ) : ℂ)) =
              ∏ i : Fin l, ∑ m ∈ I_N, trigCoeff δ N m *
                eC ((m : ℝ) * ((n : ℝ) / (q : ℝ) ^ (i.1 + 1))) :=
            Finset.prod_congr rfl fun i _ => trigMajReal_eq_sum hN _
          rw [h1, ← Finset.sum_prod_piFinset]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.prod_mul_distrib, Finset.mul_sum, eC_sum]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1; ring
        rw [hk_eq, hl_eq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => ?_
        rw [mul_add, eC_add]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]; ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    exact hre
  -- Step 3: swap `(p, q)` with `(h, m)` and split `(h, m) = (0, 0)` vs `(h, m) ≠ (0, 0)`
  have hswap : ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
      (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
        ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
          (∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
          (∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)))) =
      ∑ hm ∈ Pk ×ˢ Pl,
        ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
          (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
            ((∏ j : Fin k, trigCoeff δ N (hm.1 j)) * (∏ i : Fin l, trigCoeff δ N (hm.2 i)) *
              ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                               (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re := by
    have h1 : ∀ p q : ℕ,
        (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
          ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
            (∏ j : Fin k, trigMajReal δ N ((n : ℝ) / (p : ℝ) ^ (j.1 + 1))) *
            (∏ i : Fin l, trigMajReal δ N ((n : ℝ) / (q : ℝ) ^ (i.1 + 1)))) =
        ∑ hm ∈ Pk ×ˢ Pl,
          (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
            ((∏ j : Fin k, trigCoeff δ N (hm.1 j)) * (∏ i : Fin l, trigCoeff δ N (hm.2 i)) *
              ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                               (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re := by
      intro p q
      rw [hexpand p q, Complex.re_sum]
      simp_rw [Complex.re_sum]
      rw [← Finset.sum_product', Finset.mul_sum]
    simp_rw [h1]
    have hinner_comm : ∀ p : ℕ,
        ∑ q ∈ coreBlock M x l, ∑ hm ∈ Pk ×ˢ Pl,
          (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
            ((∏ j : Fin k, trigCoeff δ N (hm.1 j)) * (∏ i : Fin l, trigCoeff δ N (hm.2 i)) *
              ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                               (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re =
        ∑ hm ∈ Pk ×ˢ Pl, ∑ q ∈ coreBlock M x l,
          (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
            ((∏ j : Fin k, trigCoeff δ N (hm.1 j)) * (∏ i : Fin l, trigCoeff δ N (hm.2 i)) *
              ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                               (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re :=
      fun _ => Finset.sum_comm
    simp_rw [hinner_comm]
    exact Finset.sum_comm
  have h00_mem : ((0 : Fin k → ℤ), (0 : Fin l → ℤ)) ∈ Pk ×ˢ Pl := by
    have h0I : (0 : ℤ) ∈ I_N := by simp only [I_N, Finset.mem_Ioo]; omega
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ => h0I,
      Fintype.mem_piFinset.mpr fun _ => h0I⟩
  have h00_val :
      ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
        (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
          ((∏ j : Fin k, trigCoeff δ N ((0 : Fin k → ℤ) j)) *
           (∏ i : Fin l, trigCoeff δ N ((0 : Fin l → ℤ) i)) *
            ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
              eC ((n : ℝ) * ((∑ j : Fin k, ((0 : Fin k → ℤ) j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                             (∑ i : Fin l, ((0 : Fin l → ℤ) i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re =
      c₀ ^ (k + l) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
        (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) := by
    have hinner0 : ∀ p q : ℕ,
        ((∏ j : Fin k, trigCoeff δ N ((0 : Fin k → ℤ) j)) *
         (∏ i : Fin l, trigCoeff δ N ((0 : Fin l → ℤ) i)) *
          ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
            eC ((n : ℝ) * ((∑ j : Fin k, ((0 : Fin k → ℤ) j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                           (∑ i : Fin l, ((0 : Fin l → ℤ) i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re =
        c₀ ^ (k + l) := by
      intro p q
      simp only [Pi.zero_apply, Int.cast_zero, zero_div, Finset.sum_const_zero, add_zero,
        mul_zero, eC_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        mul_one, trigCoeff, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hxC : (1 / (x : ℂ)) * (x : ℂ) = 1 :=
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
      rw [hxC, mul_one]
      have hcast : ((c₀ : ℂ) ^ k * (c₀ : ℂ) ^ l) = ((c₀ ^ (k + l) : ℝ) : ℂ) := by
        rw [← pow_add]; push_cast; rfl
      change ((c₀ : ℂ) ^ k * (c₀ : ℂ) ^ l).re = c₀ ^ (k + l)
      rw [hcast, Complex.ofReal_re]
    simp_rw [hinner0]
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  -- Bound each nonzero `(h, m) ∈ (Pk ×ˢ Pl).erase (0, 0)`
  have hrest_le :
      ∑ hm ∈ (Pk ×ˢ Pl).erase ((0 : Fin k → ℤ), (0 : Fin l → ℤ)),
        ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
          (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
            ((∏ j : Fin k, trigCoeff δ N (hm.1 j)) * (∏ i : Fin l, trigCoeff δ N (hm.2 i)) *
              ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                               (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re ≤
      ((2 * N : ℝ) ^ (k + l)) *
        ((2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
          (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
         (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
          (200 * ((K : ℝ) + 1) / Real.log (x : ℝ))) := by
    set E := (2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
        (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
      (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
        (200 * ((K : ℝ) + 1) / Real.log (x : ℝ))
    have hE_nn : 0 ≤ E := by
      have hlogx_pos : 0 < Real.log (x : ℝ) := by
        have hgt1 : (1 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) :=
          lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hx_big)
        have hl := Real.log_pos hgt1
        rw [Real.log_rpow hxpos] at hl
        exact (mul_pos_iff_of_pos_left (by positivity)).mp hl
      have hsp : 0 ≤ ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hsq : 0 ≤ ∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      dsimp only [E]
      positivity
    have heach : ∀ hm ∈ (Pk ×ˢ Pl).erase ((0 : Fin k → ℤ), (0 : Fin l → ℤ)),
        ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
          (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
            ((∏ j : Fin k, trigCoeff δ N (hm.1 j)) * (∏ i : Fin l, trigCoeff δ N (hm.2 i)) *
              ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                               (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re ≤ E := by
      intro hm hhm
      have hne0 : hm ≠ ((0 : Fin k → ℤ), (0 : Fin l → ℤ)) := (Finset.mem_erase.mp hhm).1
      have hmem := Finset.mem_product.mp (Finset.mem_erase.mp hhm).2
      have hmem1 : ∀ j : Fin k, hm.1 j ∈ I_N := Fintype.mem_piFinset.mp hmem.1
      have hmem2 : ∀ i : Fin l, hm.2 i ∈ I_N := Fintype.mem_piFinset.mp hmem.2
      have hbd1 : ∀ j : Fin k, |hm.1 j| ≤ (N : ℤ) := fun j => by
        have := Finset.mem_Ioo.mp (hmem1 j)
        exact abs_le.mpr ⟨by omega, by omega⟩
      have hbd2 : ∀ i : Fin l, |hm.2 i| ≤ (N : ℤ) := fun i => by
        have := Finset.mem_Ioo.mp (hmem2 i)
        exact abs_le.mpr ⟨by omega, by omega⟩
      have hnz : hm.1 ≠ 0 ∨ hm.2 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne0 (Prod.ext hall.1 hall.2)
      have hcoef_le : ‖(∏ j : Fin k, trigCoeff δ N (hm.1 j)) *
          (∏ i : Fin l, trigCoeff δ N (hm.2 i))‖ ≤ 1 := by
        rw [norm_mul, norm_prod, norm_prod]
        have h1 : ∏ j : Fin k, ‖trigCoeff δ N (hm.1 j)‖ ≤ 1 :=
          finset_prod_le_one _ _ (fun _ _ => norm_nonneg _) fun j _ =>
            norm_trigCoeff_le_one hδ0 hδ8 hN hN_big (hmem1 j)
        have h2 : ∏ i : Fin l, ‖trigCoeff δ N (hm.2 i)‖ ≤ 1 :=
          finset_prod_le_one _ _ (fun _ _ => norm_nonneg _) fun i _ =>
            norm_trigCoeff_le_one hδ0 hδ8 hN hN_big (hmem2 i)
        have h1_nn : 0 ≤ ∏ j : Fin k, ‖trigCoeff δ N (hm.1 j)‖ :=
          Finset.prod_nonneg fun _ _ => norm_nonneg _
        have h2_nn : 0 ≤ ∏ i : Fin l, ‖trigCoeff δ N (hm.2 i)‖ :=
          Finset.prod_nonneg fun _ _ => norm_nonneg _
        nlinarith
      calc _ ≤ ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
              (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
                ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                  eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                                 (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1))))‖ := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ‖(∏ j : Fin k, trigCoeff δ N (hm.1 j)) *
                    (∏ i : Fin l, trigCoeff δ N (hm.2 i)) *
                    ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                      eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                                     (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))‖ :=
                  Complex.re_le_norm _
              _ = ‖(∏ j : Fin k, trigCoeff δ N (hm.1 j)) *
                    (∏ i : Fin l, trigCoeff δ N (hm.2 i))‖ *
                    ‖(1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                      eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                                     (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1))))‖ :=
                  norm_mul _ _
              _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)
              _ = _ := one_mul _
        _ ≤ E := pair_expSum_bound hk1 hkK hl1 hlK hM hx hx_big hbd1 hbd2 hnz
    have hcard_I : I_N.card ≤ 2 * N := by
      dsimp only [I_N]
      rw [Int.card_Ioo]
      omega
    have hcard_prod : ((Pk ×ˢ Pl).erase ((0 : Fin k → ℤ), (0 : Fin l → ℤ))).card ≤
        (2 * N) ^ (k + l) := by
      calc ((Pk ×ˢ Pl).erase _).card
          ≤ (Pk ×ˢ Pl).card := Finset.card_erase_le
        _ = Pk.card * Pl.card := Finset.card_product _ _
        _ = I_N.card ^ k * I_N.card ^ l := by
            rw [Fintype.card_piFinset_const, Fintype.card_piFinset_const]
        _ = I_N.card ^ (k + l) := (pow_add _ _ _).symm
        _ ≤ (2 * N) ^ (k + l) := Nat.pow_le_pow_left hcard_I (k + l)
    calc _ ≤ ∑ _hm ∈ (Pk ×ˢ Pl).erase ((0 : Fin k → ℤ), (0 : Fin l → ℤ)), E :=
          Finset.sum_le_sum heach
      _ = (((Pk ×ˢ Pl).erase _).card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * N : ℝ) ^ (k + l)) * E := by
          gcongr
          exact_mod_cast hcard_prod
  -- Combine Step 1, Step 3, `h00_val`, and `hrest_le`
  calc (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
          partialPrimeSum (coreBlock M x k) n * partialPrimeSum (coreBlock M x l) n
      ≤ ∑ hm ∈ Pk ×ˢ Pl,
          ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
            (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
              ((∏ j : Fin k, trigCoeff δ N (hm.1 j)) * (∏ i : Fin l, trigCoeff δ N (hm.2 i)) *
                ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                  eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                                 (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re := by
        rw [← hswap]; exact hstep1
    _ = c₀ ^ (k + l) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
          (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
        ∑ hm ∈ (Pk ×ˢ Pl).erase ((0 : Fin k → ℤ), (0 : Fin l → ℤ)),
          ∑ p ∈ coreBlock M x k, ∑ q ∈ coreBlock M x l,
            (1 : ℝ) / (p : ℝ) * ((1 : ℝ) / (q : ℝ)) *
              ((∏ j : Fin k, trigCoeff δ N (hm.1 j)) * (∏ i : Fin l, trigCoeff δ N (hm.2 i)) *
                ((1 / (x : ℂ)) * ∑ n ∈ Finset.Icc 1 x,
                  eC ((n : ℝ) * ((∑ j : Fin k, (hm.1 j : ℝ) / (p : ℝ) ^ (j.1 + 1)) +
                                 (∑ i : Fin l, (hm.2 i : ℝ) / (q : ℝ) ^ (i.1 + 1)))))).re := by
        rw [← Finset.add_sum_erase _ _ h00_mem, h00_val]
    _ ≤ (1 / 2 + 3 * δ) ^ (k + l) *
          (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
          (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
        ((2 * N : ℝ) ^ (k + l)) *
          ((2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
            (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
           (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
            (200 * ((K : ℝ) + 1) / Real.log (x : ℝ))) := by
        have hsp : 0 ≤ ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hsq : 0 ≤ ∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hpow_le : c₀ ^ (k + l) ≤ (1 / 2 + 3 * δ) ^ (k + l) :=
          pow_le_pow_left₀ hc₀_nn hc₀_le (k + l)
        have hmain : c₀ ^ (k + l) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
            (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) ≤
            (1 / 2 + 3 * δ) ^ (k + l) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
            (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) := by
          gcongr
        linarith

end FejerAndExpSums

/-! ## Section 6: Second moment (`erdos_377.variants.limit.ii`) and density one (`erdos_377.variants.ae`) -/

section SecondMomentAndAE

/-- Core bulk second-moment eventual upper bound: for any `K ≥ 1` and `ε₁ > 0`, there exists
`M ≥ 4` such that eventually
`(1 / x) * ∑ n ∈ Icc 1 x, partialPrimeSum (corePrimes K M x) n ^ 2 ≤ (∑_{k=1}^K log((k+1)/k)/2^k)^2 + ε₁`. -/
private lemma exists_M_core_second_moment_upper {K : ℕ} (hK : 1 ≤ K) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ M : ℝ, 4 ≤ M ∧ ∀ᶠ x : ℕ in atTop,
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n ^ 2 ≤
        (∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k) ^ 2 + ε₁ := by
  set P_K := ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k
  set S_K := ∑ k ∈ Finset.Icc 1 K, Real.log (((k : ℝ) + 1) / (k : ℝ))
  have hS_nn : 0 ≤ S_K := Finset.sum_nonneg fun k hk => Real.log_nonneg (by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [one_le_div (by linarith)]; linarith)
  -- Pick `δ ∈ (0, 1/8)` so `(∑ k ∈ Icc 1 K, (1/2 + 3*δ)^k * log((k+1)/k))^2 < P_K^2 + ε₁ / 3`
  have hcont : Continuous (fun δ : ℝ =>
      (∑ k ∈ Finset.Icc 1 K, (1 / 2 + 3 * δ) ^ k * Real.log (((k : ℝ) + 1) / (k : ℝ))) ^ 2) := by
    refine (continuous_finsetSum _ fun k _ => ?_).pow 2
    exact ((continuous_const.add (continuous_const.mul continuous_id)).pow k).mul continuous_const
  have hat0 : (∑ k ∈ Finset.Icc 1 K, (1 / 2 + 3 * (0 : ℝ)) ^ k *
      Real.log (((k : ℝ) + 1) / (k : ℝ))) ^ 2 = P_K ^ 2 := by
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_zero, add_zero, one_div_pow]; ring
  have hnhds : ∀ᶠ δ in 𝓝 (0 : ℝ),
      (∑ k ∈ Finset.Icc 1 K, (1 / 2 + 3 * δ) ^ k * Real.log (((k : ℝ) + 1) / (k : ℝ))) ^ 2 <
        P_K ^ 2 + ε₁ / 3 := by
    have hmem : Set.Iio (P_K ^ 2 + ε₁ / 3) ∈ 𝓝
        ((∑ k ∈ Finset.Icc 1 K, (1 / 2 + 3 * (0 : ℝ)) ^ k *
          Real.log (((k : ℝ) + 1) / (k : ℝ))) ^ 2) := by
      rw [hat0]; exact Iio_mem_nhds (by linarith)
    exact hcont.continuousAt.tendsto.eventually hmem
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hnhds
  set δ : ℝ := min (1 / 16) (r / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hr_pos)
  have hδ8 : δ < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_main : (∑ k ∈ Finset.Icc 1 K, (1 / 2 + 3 * δ) ^ k *
      Real.log (((k : ℝ) + 1) / (k : ℝ))) ^ 2 < P_K ^ 2 + ε₁ / 3 := by
    apply hr
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  -- Fix `N ≥ max 1 ⌈1 / (4 * δ ^ 3)⌉₊`
  set N : ℕ := max 1 (Nat.ceil (1 / (4 * δ ^ 3)))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_big : 1 / (4 * δ ^ 3) ≤ (N : ℝ) := by
    have hle : Nat.ceil (1 / (4 * δ ^ 3)) ≤ N := le_max_right _ _
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
  -- Fix `M ≥ 4` large enough that `(2 * N)^(2 * K) * (2 / M) * S_K^2 < ε₁ / 3`
  set C_N : ℝ := (2 * (N : ℝ)) ^ (2 * K)
  have hCN_pos : 0 < C_N := by positivity
  set M : ℝ := max 4 (6 * C_N * (S_K ^ 2 + 1) / ε₁ + 1)
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by linarith
  have hM_err : C_N * (2 / M) * S_K ^ 2 < ε₁ / 3 := by
    have hM_gt : 6 * C_N * (S_K ^ 2 + 1) / ε₁ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1 : 6 * C_N * (S_K ^ 2 + 1) < M * ε₁ := (div_lt_iff₀ hε₁).mp hM_gt
    have hMpos : 0 < M := by linarith
    have heq : C_N * (2 / M) * S_K ^ 2 = (2 * C_N * S_K ^ 2) / M := by ring
    rw [heq, div_lt_div_iff₀ hMpos (by norm_num)]
    nlinarith
  refine ⟨M, hM4, ?_⟩
  -- Limits of `∑ p ∈ coreBlock M x k, 1 / p`
  have hcore_tendsto : ∀ k ∈ Finset.Icc 1 K,
      Tendsto (fun x : ℕ => ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ))
        atTop (𝓝 (Real.log (((k : ℝ) + 1) / (k : ℝ)))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hα : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : 1 / ((k : ℝ) + 1) < 1 / (k : ℝ) :=
      one_div_lt_one_div_of_lt (by exact_mod_cast hk1) (by linarith)
    have ht := mertens_power_interval_tendsto (c₁ := 2) (c₂ := 1 / M)
      (α := 1 / ((k : ℝ) + 1)) (β := 1 / (k : ℝ))
      (by norm_num) (by positivity) hα hlt.le (Or.inl hlt)
    have hrat : (1 / (k : ℝ)) / (1 / ((k : ℝ) + 1)) = ((k : ℝ) + 1) / (k : ℝ) := by
      field_simp [show (k : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]
    rw [hrat] at ht
    refine ht.congr fun x => ?_
    unfold coreBlock sumInvPrimesReal sumInvPrimesIoc
    congr 2; congr 2; ring
  have hmain_tendsto :
      Tendsto (fun x : ℕ =>
        (∑ k ∈ Finset.Icc 1 K, (1 / 2 + 3 * δ) ^ k * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) ^ 2)
        atTop (𝓝 ((∑ k ∈ Finset.Icc 1 K, (1 / 2 + 3 * δ) ^ k *
          Real.log (((k : ℝ) + 1) / (k : ℝ))) ^ 2)) := by
    refine (tendsto_finsetSum _ fun k hk => ?_).pow 2
    exact (hcore_tendsto k hk).const_mul _
  have htot_tendsto :
      Tendsto (fun x : ℕ => ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ))
        atTop (𝓝 S_K) :=
    tendsto_finsetSum _ hcore_tendsto
  have herr_tendsto :
      Tendsto (fun x : ℕ =>
        C_N * ((2 / M) * (∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) ^ 2 +
          (K : ℝ) * (∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
            (200 * ((K : ℝ) + 1) / Real.log (x : ℝ))))
        atTop (𝓝 (C_N * ((2 / M) * S_K ^ 2 + (K : ℝ) * S_K * 0))) := by
    have hlog_inv : Tendsto (fun x : ℕ => 200 * ((K : ℝ) + 1) / Real.log (x : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
          (200 * ((K : ℝ) + 1))
    exact (((htot_tendsto.pow 2).const_mul (2 / M)).add
      ((htot_tendsto.const_mul (K : ℝ)).mul hlog_inv)).const_mul C_N
  simp only [mul_zero, add_zero] at herr_tendsto
  have hpow_atTop : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
      hpow_atTop.eventually_ge_atTop (max 16 (16 * (N : ℝ) + 1)),
      hmain_tendsto.eventually (Iio_mem_nhds (show _ < P_K ^ 2 + ε₁ / 3 + ε₁ / 6 by linarith)),
      herr_tendsto.eventually (Iio_mem_nhds (show C_N * ((2 / M) * S_K ^ 2) < ε₁ / 3 + ε₁ / 6 by
        linarith [show C_N * ((2 / M) * S_K ^ 2) = C_N * (2 / M) * S_K ^ 2 by ring]))]
      with x hx1 hx_big hmain_lt herr_lt
  -- Expand `(partialPrimeSum (corePrimes K M x) n)^2` across pairwise-disjoint blocks `coreBlock M x k`
  have hsplit_pw : ∀ n : ℕ, partialPrimeSum (corePrimes K M x) n =
      ∑ k ∈ Finset.Icc 1 K, partialPrimeSum (coreBlock M x k) n := fun n =>
    Finset.sum_biUnion (coreBlock_pairwiseDisjoint hM1 hx1)
  have hsq_eq : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n ^ 2 =
      ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
        (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
          partialPrimeSum (coreBlock M x k) n * partialPrimeSum (coreBlock M x l) n := by
    have hpw_sq : ∀ n : ℕ, partialPrimeSum (corePrimes K M x) n ^ 2 =
        ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
          partialPrimeSum (coreBlock M x k) n * partialPrimeSum (coreBlock M x l) n := by
      intro n
      rw [hsplit_pw n, sq, Finset.sum_mul_sum]
    simp_rw [hpw_sq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hsq_eq]
  have hCN_ge : ∀ k ∈ Finset.Icc 1 K, ∀ l ∈ Finset.Icc 1 K,
      (2 * (N : ℝ)) ^ (k + l) ≤ C_N := by
    intro k hk l hl
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hlK : l ≤ K := (Finset.mem_Icc.mp hl).2
    have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    exact pow_le_pow_right₀ h2N (by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := by
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
    have hgt1 : (1 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) :=
      lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hx_big)
    have hl := Real.log_pos hgt1
    rw [Real.log_rpow hxpos] at hl
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hl
  calc ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
        (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
          partialPrimeSum (coreBlock M x k) n * partialPrimeSum (coreBlock M x l) n
      ≤ ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
          ((1 / 2 + 3 * δ) ^ (k + l) *
            (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
            (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
           C_N * ((2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
              (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
            (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
              (200 * ((K : ℝ) + 1) / Real.log (x : ℝ)))) := by
        refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hlK : l ≤ K := (Finset.mem_Icc.mp hl).2
        refine (coreBlock_pair_second_moment_le hk1 hkK hl1 hlK hδ0 hδ8 hN1 hN_big hM1 hx1 hx_big).trans ?_
        have hE_nn : 0 ≤ (2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
            (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
            (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
              (200 * ((K : ℝ) + 1) / Real.log (x : ℝ)) := by
          have hsp : 0 ≤ ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hsq : 0 ≤ ∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          positivity
        gcongr
        exact hCN_ge k hk l hl
    _ = (∑ k ∈ Finset.Icc 1 K, (1 / 2 + 3 * δ) ^ k * ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) ^ 2 +
        C_N * ((2 / M) * (∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) ^ 2 +
          (K : ℝ) * (∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
            (200 * ((K : ℝ) + 1) / Real.log (x : ℝ))) := by
        simp_rw [Finset.sum_add_distrib]
        have h1 : ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
            (1 / 2 + 3 * δ) ^ (k + l) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
              (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) =
            (∑ k ∈ Finset.Icc 1 K, (1 / 2 + 3 * δ) ^ k *
              ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [pow_add]; ring
        have h2 : ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
            C_N * ((2 / M) * (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
                (∑ q ∈ coreBlock M x l, (1 : ℝ) / (q : ℝ)) +
              (∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
                (200 * ((K : ℝ) + 1) / Real.log (x : ℝ))) =
            C_N * ((2 / M) * (∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) ^ 2 +
              (K : ℝ) * (∑ k ∈ Finset.Icc 1 K, ∑ p ∈ coreBlock M x k, (1 : ℝ) / (p : ℝ)) *
                (200 * ((K : ℝ) + 1) / Real.log (x : ℝ))) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1
          congr 1
          · symm
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          · simp_rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            rw [← Finset.mul_sum, ← Finset.sum_mul]
            ring
        rw [h1, h2]
    _ ≤ P_K ^ 2 + ε₁ := by linarith

/-- Second moment theorem of Erdős, Graham, Ruzsa, and Straus (1975):
$\lim_{x\to\infty} \frac{1}{x}\sum_{n=1}^x f(n)^2 = \gamma_0^2$. -/
theorem erdos_377.variants.limit.ii (γ₀ : ℝ)
    (hγ₀ : γ₀ = ∑' (k : ℕ), (k + 2 : ℝ).log / 2 ^ (k + 2)) :
    Tendsto (fun (x : ℕ) =>
      (1 : ℝ) / x * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2)
      atTop (𝓝 (γ₀ ^ 2)) := by
  have hfirst := erdos_377.variants.limit.i γ₀ hγ₀
  have hγ₀_nn : 0 ≤ γ₀ := by
    rw [hγ₀]
    exact tsum_nonneg fun k => div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity)
  -- Lower bound by Cauchy–Schwarz: `((1/x) ∑ f)^2 ≤ (1/x) ∑ f^2`
  have hcs_lower : ∀ x : ℕ, 1 ≤ x →
      ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n) ^ 2 ≤
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2 := by
    intro x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 x)
      (fun _ => (1 : ℝ)) (fun n => sumInvPrimesNotDvdCentralBinom n)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one] at hcs
    calc ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n) ^ 2
        = ((∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n) ^ 2) / (x : ℝ) ^ 2 := by ring
      _ ≤ ((x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2) / (x : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcs (by positivity)
      _ = (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2 := by
          field_simp [hxpos.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Eventual lower bound `γ₀^2 - ε < (1/x) ∑ f^2`
  have hlow_ev : ∀ᶠ x : ℕ in atTop,
      γ₀ ^ 2 - ε < (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2 := by
    have hsq := hfirst.pow 2
    filter_upwards [eventually_ge_atTop 1,
        hsq.eventually (Ioi_mem_nhds (show γ₀ ^ 2 - ε < γ₀ ^ 2 by linarith))] with x hx1 hlt
    exact lt_of_lt_of_le hlt (hcs_lower x hx1)
  -- Eventual upper bound `(1/x) ∑ f^2 < γ₀^2 + ε`
  have hhigh_ev : ∀ᶠ x : ℕ in atTop,
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2 < γ₀ ^ 2 + ε := by
    -- Pick `η ∈ (0, 1)` so `η * (γ₀^2 + 1) < ε / 4`
    set η : ℝ := min (1 / 2) (ε / (8 * (γ₀ ^ 2 + 1)))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_mul : η * (γ₀ ^ 2 + 1) < ε / 4 := by
      have hle : η ≤ ε / (8 * (γ₀ ^ 2 + 1)) := min_le_right _ _
      have h1 : η * (γ₀ ^ 2 + 1) ≤ ε / 8 := by
        calc η * (γ₀ ^ 2 + 1)
            ≤ (ε / (8 * (γ₀ ^ 2 + 1))) * (γ₀ ^ 2 + 1) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ε / 8 := by field_simp [show γ₀ ^ 2 + 1 ≠ 0 by positivity]
      linarith
    -- Pick `J ≥ 2` so `P_{2^J-1}^2 < γ₀^2 + min 1 (ε / 4)` and `3 * (1 + 1/η) * 240 * (2/3)^(2^J - 1) < ε / 4`
    have h2pow_atTop : Tendsto (fun J : ℕ => 2 ^ J - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b + 1, fun J hJ => ?_⟩
      have : J < 2 ^ J := Nat.lt_two_pow_self
      omega
    have hP_sq := (tendsto_partial_gamma0.comp h2pow_atTop).pow 2
    rw [← hγ₀] at hP_sq
    have htail_J : Tendsto (fun J : ℕ =>
        3 * (1 + 1 / η) * (240 * ((2 : ℝ) / 3) ^ (2 ^ J - 1))) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
        (show (2 : ℝ) / 3 < 1 by norm_num)).comp h2pow_atTop
      simpa using (h1.const_mul 240).const_mul (3 * (1 + 1 / η))
    set δ₁ := min (1 / 2) (ε / 8)
    have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
    obtain ⟨J, hJ2, hJP, hJtail⟩ : ∃ J : ℕ, 2 ≤ J ∧
        (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ J - 1),
          Real.log (((k : ℝ) + 1) / (k : ℝ)) / (2 : ℝ) ^ k) ^ 2 < γ₀ ^ 2 + δ₁ ∧
        3 * (1 + 1 / η) * (240 * ((2 : ℝ) / 3) ^ (2 ^ J - 1)) < ε / 4 := by
      have hev := (eventually_ge_atTop 2).and
        ((hP_sq.eventually (Iio_mem_nhds (show γ₀ ^ 2 < γ₀ ^ 2 + δ₁ by linarith))).and
         (htail_J.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))))
      obtain ⟨J, h1, h2, h3⟩ := hev.exists
      exact ⟨J, h1, h2, h3⟩
    set K := 2 ^ J - 1
    have hK1 : 1 ≤ K := by
      have : 4 ≤ 2 ^ J := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hJ2)
      omega
    -- Pick `M ≥ 4` via `exists_M_core_second_moment_upper` with tolerance `δ₁`
    obtain ⟨M, hM4, hcore_ev⟩ := exists_M_core_second_moment_upper hK1 hδ₁_pos
    have hM1 : 1 ≤ M := by linarith
    have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    set Cη := 3 * (1 + 1 / η)
    have hCη_pos : 0 < Cη := by positivity
    filter_upwards [eventually_ge_atTop 1,
        hlog.eventually_ge_atTop 3,
        eventually_log_le_rpow J,
        hcore_ev,
        tendsto_tinyPrimes_moments.2.eventually (Iio_mem_nhds (show 0 < ε / (8 * Cη) by positivity)),
        eventually_medPrimes_moments J,
        ((tendsto_sum_inv_edgePrimes K hM1).pow 2).eventually
          (Iio_mem_nhds (show 0 ^ 2 < ε / (8 * Cη) by norm_num; positivity))]
      with x hx1 hx3 hxlog hcore htiny hmed hedge
    have ⟨hpart, hd1, hd2, hd3⟩ := oddPrimes_partition hM1 hx3 hxlog
    -- Pointwise decomposition `f(n) = core(n) + (tiny(n) + med(n) + edge(n))`
    have hpw_split : ∀ n ∈ Finset.Icc 1 x,
        sumInvPrimesNotDvdCentralBinom n =
        partialPrimeSum (corePrimes K M x) n +
        (partialPrimeSum (tinyPrimes x) n + partialPrimeSum (medPrimes J x) n +
          partialPrimeSum (edgePrimes K M x) n) := by
      intro n hn
      rw [f_eq_partialPrimeSum_odd (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2]
      unfold partialPrimeSum
      rw [hpart, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
      ring
    -- Elementary quadratic inequality `(a + (b + c + d))^2 ≤ (1 + η) a^2 + 3 * (1 + 1/η) * (b^2 + c^2 + d^2)`
    have hquad : ∀ a b c d : ℝ,
        (a + (b + c + d)) ^ 2 ≤ (1 + η) * a ^ 2 + Cη * (b ^ 2 + c ^ 2 + d ^ 2) := by
      intro a b c d
      have h1 : 2 * a * (b + c + d) ≤ η * a ^ 2 + (1 / η) * (b + c + d) ^ 2 := by
        have hsq : 0 ≤ (η * a - (b + c + d)) ^ 2 / η := by positivity
        have heq : (η * a - (b + c + d)) ^ 2 / η =
            η * a ^ 2 - 2 * a * (b + c + d) + (1 / η) * (b + c + d) ^ 2 := by
          field_simp [hη_pos.ne']; ring
        linarith
      have h2 : (b + c + d) ^ 2 ≤ 3 * (b ^ 2 + c ^ 2 + d ^ 2) := by
        nlinarith [sq_nonneg (b - c), sq_nonneg (c - d), sq_nonneg (d - b)]
      have h3 : (1 + 1 / η) * (b + c + d) ^ 2 ≤ Cη * (b ^ 2 + c ^ 2 + d ^ 2) := by
        dsimp only [Cη]
        have : 0 ≤ 1 + 1 / η := by positivity
        nlinarith
      nlinarith
    have hedge_sq : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
        partialPrimeSum (edgePrimes K M x) n ^ 2 ≤
        (∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ)) ^ 2 := by
      have hpw : ∀ n ∈ Finset.Icc 1 x,
          partialPrimeSum (edgePrimes K M x) n ^ 2 ≤
            (∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ)) ^ 2 := by
        intro n _
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) ?_ 2
        exact Finset.sum_le_sum fun _ _ => by split_ifs; exact le_rfl; positivity
      calc (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n ^ 2
          ≤ (1 : ℝ) / (x : ℝ) * ∑ _n ∈ Finset.Icc 1 x,
              (∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpw) (by positivity)
        _ = (1 : ℝ) / (x : ℝ) * ((x : ℝ) * (∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ)) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = (∑ p ∈ edgePrimes K M x, (1 : ℝ) / (p : ℝ)) ^ 2 := by
            field_simp [show (x : ℝ) ≠ 0 by exact_mod_cast (show x ≠ 0 by omega)]
    have hsum_le : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2 ≤
        (1 + η) * ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n ^ 2) +
        Cη * ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n ^ 2) +
        Cη * ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n ^ 2) +
        Cη * ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n ^ 2) := by
      have hpw_le : ∀ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2 ≤
          (1 + η) * partialPrimeSum (corePrimes K M x) n ^ 2 +
          Cη * partialPrimeSum (tinyPrimes x) n ^ 2 +
          Cη * partialPrimeSum (medPrimes J x) n ^ 2 +
          Cη * partialPrimeSum (edgePrimes K M x) n ^ 2 := by
        intro n hn
        rw [hpw_split n hn]
        have := hquad (partialPrimeSum (corePrimes K M x) n)
          (partialPrimeSum (tinyPrimes x) n) (partialPrimeSum (medPrimes J x) n)
          (partialPrimeSum (edgePrimes K M x) n)
        linarith
      calc (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2
          ≤ (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x,
              ((1 + η) * partialPrimeSum (corePrimes K M x) n ^ 2 +
               Cη * partialPrimeSum (tinyPrimes x) n ^ 2 +
               Cη * partialPrimeSum (medPrimes J x) n ^ 2 +
               Cη * partialPrimeSum (edgePrimes K M x) n ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpw_le) (by positivity)
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
    have hcore_bound : (1 + η) * ((1 : ℝ) / (x : ℝ) *
        ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n ^ 2) <
        γ₀ ^ 2 + ε / 2 := by
      have h1 : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n ^ 2 <
          γ₀ ^ 2 + 2 * δ₁ := by
        dsimp only [K] at hcore
        linarith
      have hδ1_le1 : 2 * δ₁ ≤ 1 := by linarith [min_le_left (1 / 2 : ℝ) (ε / 8)]
      have hδ1_le2 : 2 * δ₁ ≤ ε / 4 := by linarith [min_le_right (1 / 2 : ℝ) (ε / 8)]
      have h2 : (1 + η) * (γ₀ ^ 2 + 2 * δ₁) ≤ (γ₀ ^ 2 + 2 * δ₁) + η * (γ₀ ^ 2 + 1) := by
        nlinarith
      have h3 : (1 + η) * ((1 : ℝ) / (x : ℝ) *
          ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (corePrimes K M x) n ^ 2) <
          (1 + η) * (γ₀ ^ 2 + 2 * δ₁) :=
        mul_lt_mul_of_pos_left h1 (by linarith)
      linarith
    have htiny_bound : Cη * ((1 : ℝ) / (x : ℝ) *
        ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (tinyPrimes x) n ^ 2) < ε / 8 := by
      have := mul_lt_mul_of_pos_left htiny hCη_pos
      have heq : Cη * (ε / (8 * Cη)) = ε / 8 := by field_simp [hCη_pos.ne']
      linarith
    have hmed_bound : Cη * ((1 : ℝ) / (x : ℝ) *
        ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (medPrimes J x) n ^ 2) < ε / 4 := by
      have := mul_le_mul_of_nonneg_left hmed.2 hCη_pos.le
      dsimp only [Cη] at this ⊢
      linarith
    have hedge_bound : Cη * ((1 : ℝ) / (x : ℝ) *
        ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n ^ 2) < ε / 8 := by
      have h1 : (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, partialPrimeSum (edgePrimes K M x) n ^ 2 <
          ε / (8 * Cη) := lt_of_le_of_lt hedge_sq hedge
      have := mul_lt_mul_of_pos_left h1 hCη_pos
      have heq : Cη * (ε / (8 * Cη)) = ε / 8 := by field_simp [hCη_pos.ne']
      linarith
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlow_ev.and hhigh_ev)
  refine ⟨N₀, fun x hx => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨h1, h2⟩ := hN₀ x hx
  exact ⟨by linarith, by linarith⟩

/-- Almost-everywhere concentration theorem of Erdős, Graham, Ruzsa, and Straus (1975):
for every $\varepsilon > 0$, $\{n : |f(n) - \gamma_0| < \varepsilon\}$ has natural density $1$. -/
theorem erdos_377.variants.ae (γ₀ : ℝ) (hγ₀ : γ₀ = ∑' (k : ℕ), (k + 2 : ℝ).log / 2 ^ (k + 2)) :
    ∀ ε > (0 : ℝ), {n : ℕ | |sumInvPrimesNotDvdCentralBinom n - γ₀| < ε}.HasDensity 1 := by
  intro ε hε
  classical
  have h1 := erdos_377.variants.limit.i γ₀ hγ₀
  have h2 := erdos_377.variants.limit.ii γ₀ hγ₀
  set S : Set ℕ := {n : ℕ | |sumInvPrimesNotDvdCentralBinom n - γ₀| < ε}
  unfold Set.HasDensity Set.partialDensity
  -- Variance average tends to `0`
  have hvar : Tendsto (fun x : ℕ =>
      (1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2)
      atTop (𝓝 0) := by
    have hcomb : Tendsto (fun x : ℕ =>
        ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2) -
        2 * γ₀ * ((1 : ℝ) / (x : ℝ) * ∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n) +
        γ₀ ^ 2) atTop (𝓝 (γ₀ ^ 2 - 2 * γ₀ * γ₀ + γ₀ ^ 2)) :=
      (h2.sub (h1.const_mul (2 * γ₀))).add tendsto_const_nhds
    have hzero : γ₀ ^ 2 - 2 * γ₀ * γ₀ + γ₀ ^ 2 = 0 := by ring
    rw [hzero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx1
    have hx_ne : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    have hexp : ∑ n ∈ Finset.Icc 1 x, (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2 =
        (∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n ^ 2) -
        2 * γ₀ * (∑ n ∈ Finset.Icc 1 x, sumInvPrimesNotDvdCentralBinom n) +
        (x : ℝ) * γ₀ ^ 2 := by
      have hsq : ∀ n, (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2 =
          sumInvPrimesNotDvdCentralBinom n ^ 2 - 2 * γ₀ * sumInvPrimesNotDvdCentralBinom n + γ₀ ^ 2 :=
        fun _ => by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hexp]
    field_simp [hx_ne]
  -- Upper bound on `1 - S.partialDensity Set.univ b` for `b ≥ 2`
  have hupper : Tendsto (fun b : ℕ =>
      (1 : ℝ) / (b : ℝ) +
      (1 / ε ^ 2) * ((1 : ℝ) / ((b - 1 : ℕ) : ℝ) *
        ∑ n ∈ Finset.Icc 1 (b - 1), (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2))
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun b : ℕ => (1 : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun b => (one_div _).symm
    have ht2 : Tendsto (fun b : ℕ =>
        (1 / ε ^ 2) * ((1 : ℝ) / ((b - 1 : ℕ) : ℝ) *
          ∑ n ∈ Finset.Icc 1 (b - 1), (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2))
        atTop (𝓝 0) := by
      have hshift : Tendsto (fun b : ℕ => b - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun m => ⟨m + 1, fun b hb => by omega⟩
      have hmul := (hvar.comp hshift).const_mul (1 / ε ^ 2)
      rw [mul_zero] at hmul
      exact hmul
    have hadd := ht1.add ht2
    rwa [add_zero] at hadd
  -- Show `1 - partialDensity → 0`, hence `partialDensity → 1`
  have hcomp_zero : Tendsto (fun b : ℕ =>
      1 - (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 1] with b hb
      have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
        have : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by ext n; simp
        rw [this, Set.ncard_coe_finset, Finset.card_range]
      have hnum_le : ((S ∩ Set.univ) ∩ Set.Iio b).ncard ≤ b := by
        have hsub : (S ∩ Set.univ) ∩ Set.Iio b ⊆ ↑(Finset.range b) := by
          intro n hn; simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_range] at hn ⊢
          exact hn.2
        calc ((S ∩ Set.univ) ∩ Set.Iio b).ncard
            ≤ (↑(Finset.range b) : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
          _ = b := by rw [Set.ncard_coe_finset, Finset.card_range]
      rw [hden]
      have hdiv_le : (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast hnum_le) (by positivity)
      linarith
    · filter_upwards [eventually_ge_atTop 2] with b hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 by omega)
      have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
        have : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by ext n; simp
        rw [this, Set.ncard_coe_finset, Finset.card_range]
      have hnum : ((S ∩ Set.univ) ∩ Set.Iio b).ncard =
          ((Finset.range b).filter (fun n => n ∈ S)).card := by
        have : ((S ∩ Set.univ) ∩ Set.Iio b : Set ℕ) = ↑((Finset.range b).filter (fun n => n ∈ S)) := by
          ext n; simp [and_comm]
        rw [this, Set.ncard_coe_finset]
      rw [hden, hnum]
      set B_fin := (Finset.range b).filter (fun n => ¬ n ∈ S)
      have hcompl : ((Finset.range b).filter (fun n => n ∈ S)).card + B_fin.card = b := by
        have hdisj : Disjoint ((Finset.range b).filter (fun n => n ∈ S)) B_fin := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : (Finset.range b).filter (fun n => n ∈ S) ∪ B_fin = Finset.range b := by
          ext n
          simp only [B_fin, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
      have h1_sub : 1 - (((Finset.range b).filter (fun n => n ∈ S)).card : ℝ) / (b : ℝ) =
          (B_fin.card : ℝ) / (b : ℝ) := by
        have hcast : (((Finset.range b).filter (fun n => n ∈ S)).card : ℝ) + (B_fin.card : ℝ) =
            (b : ℝ) := by exact_mod_cast hcompl
        field_simp [hb_pos.ne']
        linarith
      rw [h1_sub]
      set Bad1 := (Finset.Icc 1 (b - 1)).filter (fun n => ε ≤ |sumInvPrimesNotDvdCentralBinom n - γ₀|)
      have hB_sub : B_fin ⊆ insert 0 Bad1 := by
        intro n hn
        simp only [B_fin, Bad1, S, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq,
          Finset.mem_insert, Finset.mem_Icc, not_lt] at hn ⊢
        by_cases hn0 : n = 0
        · exact Or.inl hn0
        · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
      have hB_card : B_fin.card ≤ 1 + Bad1.card := by
        calc B_fin.card ≤ (insert 0 Bad1).card := Finset.card_le_card hB_sub
          _ ≤ Bad1.card + 1 := Finset.card_insert_le _ _
          _ = 1 + Bad1.card := Nat.add_comm _ _
      have hcheb : ε ^ 2 * (Bad1.card : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 (b - 1), (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2 := by
        calc ε ^ 2 * (Bad1.card : ℝ)
            = ∑ _n ∈ Bad1, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ n ∈ Bad1, (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2 := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hge := (Finset.mem_filter.mp hn).2
              calc ε ^ 2 ≤ |sumInvPrimesNotDvdCentralBinom n - γ₀| ^ 2 :=
                    pow_le_pow_left₀ hε.le hge 2
                _ = (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2 := sq_abs _
          _ ≤ ∑ n ∈ Finset.Icc 1 (b - 1), (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => sq_nonneg _
      have hBad1_le : (Bad1.card : ℝ) / (b : ℝ) ≤
          (1 / ε ^ 2) * ((1 : ℝ) / ((b - 1 : ℕ) : ℝ) *
            ∑ n ∈ Finset.Icc 1 (b - 1), (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2) := by
        have hle_b : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b 1
        have h1 : (Bad1.card : ℝ) ≤
            (1 / ε ^ 2) * ∑ n ∈ Finset.Icc 1 (b - 1), (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2 := by
          rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos hε 2)]
          linarith
        calc (Bad1.card : ℝ) / (b : ℝ)
            ≤ (Bad1.card : ℝ) / ((b - 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb1_pos hle_b
          _ ≤ ((1 / ε ^ 2) * ∑ n ∈ Finset.Icc 1 (b - 1),
                (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2) / ((b - 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right h1 hb1_pos.le
          _ = (1 / ε ^ 2) * ((1 : ℝ) / ((b - 1 : ℕ) : ℝ) *
                ∑ n ∈ Finset.Icc 1 (b - 1), (sumInvPrimesNotDvdCentralBinom n - γ₀) ^ 2) := by
              ring
      have hB_cast : (B_fin.card : ℝ) ≤ 1 + (Bad1.card : ℝ) := by exact_mod_cast hB_card
      calc (B_fin.card : ℝ) / (b : ℝ)
          ≤ (1 + (Bad1.card : ℝ)) / (b : ℝ) := div_le_div_of_nonneg_right hB_cast hb_pos.le
        _ = (1 : ℝ) / (b : ℝ) + (Bad1.card : ℝ) / (b : ℝ) := add_div _ _ _
        _ ≤ _ := add_le_add le_rfl hBad1_le
  have hfinal := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hcomp_zero
  simp only [sub_zero, sub_sub_cancel] at hfinal
  exact hfinal

end SecondMomentAndAE

end Erdos377
