/-
Copyright 2026 The Formal Conjectures Proofs Authors.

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

/-!
# Upper sieve for the medium primes (Lonely runner, Tao 2017, rung R6d)

Tao's union-bound improvement (arXiv:1701.02048v4, end of Section 3) needs: among the integers
`|m| ≤ X`, at most `≪ (log y / log z) X` have no prime factor in `(y, z]`, with
`y = log¹⁰ n`, `z = n^{1/10}`, `X ≍ A₁ n`.

Brun's *pure* sieve is not enough here: its error `z^r` with `r ≍ log log z` forces
`z ≤ X^{1/(C log log X)}`, which costs one `log log n` and breaks the `(log log n)²` exponent of
the theorem. We use instead an elementary Chebyshev-weight argument (own route):

* `log X ≤ X/m + log m` and `log m = ∑_{d ∣ m} Λ(d)`; a divisor `k` of a sifted `m` is sifted, so
  `#S · log X ≤ X ∑_{m∈S} 1/m + ∑_{k∈S} ψ(X/k) ≤ (5 + log 4) X ∑_{m∈S} 1/m`
  (Mathlib's `Chebyshev.psi_le_const_mul_self`);
* `∑_{m∈S} 1/m ≤ ∏_{p ≤ X, p ∉ (y,z]} (1 - 1/p)⁻¹` (Mathlib's Euler product over factored numbers);
* that product is `∏_{p≤X} (1-1/p)⁻¹ · ∏_{y<p≤z} (1-1/p) ≤ e^{B+2} log X · C log y / log z`.

The two Mertens inputs are taken as hypotheses `MertensSumInv B` and `MertensProd C`, whose
bodies are verbatim the statements of `LonelyRunnerMertens.sum_inv_le` and
`LonelyRunnerMertens.prod_one_sub_inv_le` (contract in the lonely-runner HANDOFF, constants
`mertensB = 8`, `mertensC = exp 9`), so they discharge by name once that module lands.

Main results: `card_siftedSet_le` (positive integers), `card_int_sifted_le` (all `|m| ≤ X`) and
`card_keys_sifted_le` (injective integer keys, the form the R6e assembly uses).
-/

@[expose] public section

open Finset Real

namespace LonelyRunnerSieve

/-- Statement shape of `LonelyRunnerMertens.sum_inv_le` (Mertens 2, upper), constant `B`. -/
def MertensSumInv (B : ℝ) : Prop :=
  ∀ x : ℕ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic x).filter Nat.Prime, (p : ℝ)⁻¹ ≤ Real.log (Real.log x) + B

/-- Statement shape of `LonelyRunnerMertens.prod_one_sub_inv_le`, constant `C`. -/
def MertensProd (C : ℝ) : Prop :=
  ∀ y z : ℕ, 2 ≤ y → y ≤ z →
    ∏ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≤ C * Real.log y / Real.log z

/-- The positive integers `m ≤ X` with no prime factor in `(y, z]`. -/
def siftedSet (y z X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun m => ∀ p ∈ (Ioc y z).filter Nat.Prime, ¬ p ∣ m)

lemma mem_siftedSet {y z X m : ℕ} :
    m ∈ siftedSet y z X ↔ (1 ≤ m ∧ m ≤ X) ∧ ∀ p ∈ (Ioc y z).filter Nat.Prime, ¬ p ∣ m := by
  simp [siftedSet]

/-- Step 1: `log X ≤ X/m + log m` summed over `S`. -/
lemma card_mul_log_le (S : Finset ℕ) (X : ℕ) (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ X) :
    (S.card : ℝ) * log X ≤ X * ∑ m ∈ S, (m : ℝ)⁻¹ + ∑ m ∈ S, log m := by
  rw [mul_sum, ← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨h1, h2⟩ := hS m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h1
  have hX0 : (0 : ℝ) < X := by exact_mod_cast lt_of_lt_of_le h1 h2
  have hlog : log (X / m) ≤ X / m - 1 := log_le_sub_one_of_pos (div_pos hX0 hm0)
  rw [log_div hX0.ne' hm0.ne'] at hlog
  have : (X : ℝ) * (m : ℝ)⁻¹ = X / m := by ring
  push_cast
  rw [this]
  linarith

/-- Step 2: `∑_{m∈S} log m ≤ ∑_{k∈S} ψ(X/k)` (divisors of sifted numbers are sifted). -/
lemma sum_log_le_sum_psi (y z X : ℕ) :
    ∑ m ∈ siftedSet y z X, log m ≤ ∑ k ∈ siftedSet y z X, Chebyshev.psi ((X : ℝ) / k) := by
  set S := siftedSet y z X with hSdef
  have h1 : ∑ m ∈ S, log (m : ℝ) =
      ∑ m ∈ S, ∑ k ∈ m.divisors, ArithmeticFunction.vonMangoldt (m / k) := by
    refine sum_congr rfl fun m _ => ?_
    rw [Nat.sum_div_divisors m (fun d => ArithmeticFunction.vonMangoldt d),
      ArithmeticFunction.vonMangoldt_sum]
  have h2 : ∑ m ∈ S, ∑ k ∈ m.divisors, ArithmeticFunction.vonMangoldt (m / k) =
      ∑ k ∈ S, ∑ m ∈ S.filter (k ∣ ·), ArithmeticFunction.vonMangoldt (m / k) := by
    refine sum_comm' fun m k => ?_
    simp only [hSdef, mem_siftedSet, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hm1, hmX⟩, hms⟩, hkm, -⟩
      have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkm hm1
      refine ⟨⟨⟨⟨hm1, hmX⟩, hms⟩, hkm⟩, ⟨hk0, (Nat.le_of_dvd hm1 hkm).trans hmX⟩, ?_⟩
      intro p hp hpk
      exact hms p hp (hpk.trans hkm)
    · rintro ⟨⟨⟨⟨hm1, hmX⟩, hms⟩, hkm⟩, -⟩
      exact ⟨⟨⟨hm1, hmX⟩, hms⟩, hkm, by omega⟩
  rw [h1, h2]
  refine sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := ((mem_siftedSet.mp hk).1).1
  rw [Chebyshev.psi]
  have hinj : Set.InjOn (· / k) ((S.filter (k ∣ ·)) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp (mem_coe.mp ha)).2
    have hb' := (mem_filter.mp (mem_coe.mp hb)).2
    have := congrArg (· * k) hab
    simp only at this
    rwa [Nat.div_mul_cancel ha', Nat.div_mul_cancel hb'] at this
  rw [← sum_image (f := fun j => ArithmeticFunction.vonMangoldt j) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro j hj
  simp only [mem_image, mem_filter] at hj
  obtain ⟨m, ⟨hmS, hkm⟩, rfl⟩ := hj
  obtain ⟨⟨hm1, hmX⟩, -⟩ := mem_siftedSet.mp hmS
  simp only [mem_Ioc]
  refine ⟨Nat.div_pos (Nat.le_of_dvd hm1 hkm) hk1, ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  apply Nat.le_floor
  rw [le_div_iff₀ hk0]
  have : ((m / k : ℕ) : ℝ) * k = m := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hkm]
  rw [this]
  exact_mod_cast hmX

/-- Steps 1 + 2 + Chebyshev: `#S log X ≤ (5 + log 4) X ∑_{m∈S} 1/m`. -/
lemma card_mul_log_le_sum_inv (y z X : ℕ) :
    ((siftedSet y z X).card : ℝ) * log X ≤
      (5 + log 4) * X * ∑ m ∈ siftedSet y z X, (m : ℝ)⁻¹ := by
  set S := siftedSet y z X
  have hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ X := fun m hm => (mem_siftedSet.mp hm).1
  have hpsi : ∑ k ∈ S, Chebyshev.psi ((X : ℝ) / k) ≤ (log 4 + 4) * X * ∑ m ∈ S, (m : ℝ)⁻¹ := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have := Chebyshev.psi_le_const_mul_self (x := (X : ℝ) / k) (by positivity)
    calc _ ≤ _ := this
      _ = _ := by ring
  have h := card_mul_log_le S X hS
  have h2 := sum_log_le_sum_psi y z X
  have hnn : 0 ≤ (X : ℝ) * ∑ m ∈ S, (m : ℝ)⁻¹ := by positivity
  nlinarith

/-- The multiplicative function `n ↦ 1/n` as a monoid hom `ℕ →* ℝ`. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by push_cast; rw [mul_inv]

/-- Step 3: the harmonic sum over sifted numbers is at most the Euler product over the primes
`≤ X` outside `(y, z]`. -/
lemma sum_inv_le_prod (y z X : ℕ) :
    ∑ m ∈ siftedSet y z X, (m : ℝ)⁻¹ ≤
      ∏ p ∈ (Iic X).filter Nat.Prime \ (Ioc y z).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
  set Q := (Iic X).filter Nat.Prime \ (Ioc y z).filter Nat.Prime with hQ
  have hQp : Q.filter Nat.Prime = Q := by
    refine filter_true_of_mem fun p hp => ?_
    exact (mem_filter.mp (mem_sdiff.mp hp).1).2
  obtain ⟨-, hsum⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := invHom) (fun {p} hp => by
      simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk, norm_inv, Real.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) Q
  rw [hQp] at hsum
  simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk] at hsum
  -- the sifted numbers are `Q`-factored
  have hmem : ∀ m ∈ siftedSet y z X, m ∈ Nat.factoredNumbers Q := by
    intro m hm
    obtain ⟨⟨hm1, hmX⟩, hms⟩ := mem_siftedSet.mp hm
    rw [Nat.mem_factoredNumbers']
    intro p hp hpm
    rw [hQ, mem_sdiff, mem_filter, mem_filter, mem_Iic, mem_Ioc]
    refine ⟨⟨(Nat.le_of_dvd hm1 hpm).trans hmX, hp⟩, fun ⟨hpyz, _⟩ => ?_⟩
    exact hms p (mem_filter.mpr ⟨mem_Ioc.mpr hpyz, hp⟩) hpm
  set T : Finset (Nat.factoredNumbers Q) :=
    (siftedSet y z X).subtype (· ∈ Nat.factoredNumbers Q) with hT
  have hTsum : ∑ m ∈ T, ((m : ℕ) : ℝ)⁻¹ = ∑ m ∈ siftedSet y z X, (m : ℝ)⁻¹ := by
    rw [hT, sum_subtype_of_mem (fun m : ℕ => (m : ℝ)⁻¹) hmem]
  rw [← hTsum]
  exact sum_le_hasSum T (fun _ _ => by positivity) hsum

/-- Splitting off the medium primes: for `z ≤ X`,
`∏_{p≤X, p∉(y,z]} (1-1/p)⁻¹ = ∏_{p≤X} (1-1/p)⁻¹ · ∏_{y<p≤z} (1-1/p)`. -/
lemma prod_sdiff_eq (y z X : ℕ) (hzX : z ≤ X) :
    ∏ p ∈ (Iic X).filter Nat.Prime \ (Ioc y z).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ =
      (∏ p ∈ (Iic X).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹) *
        ∏ p ∈ (Ioc y z).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have hsub : (Ioc y z).filter Nat.Prime ⊆ (Iic X).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Ioc, mem_Iic] at hp ⊢
    exact ⟨hp.1.2.trans hzX, hp.2⟩
  have hne : ∀ p ∈ (Ioc y z).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≠ 0 := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hone : (∏ p ∈ (Ioc y z).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹) *
      ∏ p ∈ (Ioc y z).filter Nat.Prime, (1 - (p : ℝ)⁻¹) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hne p hp)
  rw [← prod_sdiff hsub, mul_assoc, hone, mul_one]

/-- `(1 - t)⁻¹ ≤ exp (t + 2t²)` for `0 ≤ t ≤ 1/2`. -/
lemma inv_one_sub_le_exp {t : ℝ} (_h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ exp (t + 2 * t ^ 2) := by
  have hpos : 0 < 1 - t := by linarith
  have e1 : (1 - t)⁻¹ = t / (1 - t) + 1 := by field_simp; ring
  rw [e1]
  refine (add_one_le_exp _).trans (exp_le_exp.mpr ?_)
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]

/-- Step 4: `∏_{p ≤ X} (1 - 1/p)⁻¹ ≤ e^{B+2} log X` from Mertens 2 (upper). -/
lemma prod_inv_le {B : ℝ} (hB : MertensSumInv B) {X : ℕ} (hX : 2 ≤ X) :
    ∏ p ∈ (Iic X).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ ≤ exp (B + 2) * log X := by
  set P := (Iic X).filter Nat.Prime
  have hfac : ∀ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ ≤ exp ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have := inv_one_sub_le_exp (t := (p : ℝ)⁻¹) (by positivity)
      (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
    simpa [inv_pow] using this
  have hprod : ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ ≤ ∏ p ∈ P, exp ((p : ℝ)⁻¹ + 2 * ((p : ℝ) ^ 2)⁻¹) := by
    refine prod_le_prod₀ (fun p hp => ?_) hfac
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    exact inv_nonneg.mpr (by linarith)
  rw [← exp_sum, sum_add_distrib, ← mul_sum] at hprod
  have hsq : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    have hsub : P ⊆ Ioo 1 (X + 1) := by
      intro p hp
      simp only [P, mem_filter, mem_Iic] at hp
      simp only [mem_Ioo]
      exact ⟨hp.2.one_lt, by omega⟩
    calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ p ∈ Ioo 1 (X + 1), ((p : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 / ((1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 1 (X + 1)
      _ = 1 := by norm_num
  have hlogX : 0 < log (X : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < X))
  have hS := hB X hX
  calc ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹
      ≤ exp (∑ p ∈ P, (p : ℝ)⁻¹ + 2 * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹) := hprod
    _ ≤ exp (log (log X) + B + 2) := exp_le_exp.mpr (by linarith)
    _ = exp (B + 2) * log X := by
        rw [show log (log (X : ℝ)) + B + 2 = log (log X) + (B + 2) by ring, exp_add,
          exp_log hlogX, mul_comm]

/-- **Upper sieve for medium primes.** Given Mertens 2 (upper, constant `B`) and the Mertens
product bound (constant `C`): for `2 ≤ y ≤ z ≤ X`, the number of `1 ≤ m ≤ X` with no prime factor
in `(y, z]` is at most `(5 + log 4) e^{B+2} C · X log y / log z`. -/
theorem card_siftedSet_le {B C : ℝ} (hB : MertensSumInv B) (hC : MertensProd C)
    {y z X : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z) (hzX : z ≤ X) :
    ((siftedSet y z X).card : ℝ) ≤ (5 + log 4) * exp (B + 2) * C * X * (log y / log z) := by
  have hX : 2 ≤ X := hy.trans (hyz.trans hzX)
  have hlogX : 0 < log (X : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < X))
  have h1 := card_mul_log_le_sum_inv y z X
  have h2 := sum_inv_le_prod y z X
  rw [prod_sdiff_eq y z X hzX] at h2
  have h3 := prod_inv_le hB hX
  have h4 := hC y z hy hyz
  have hA0 : 0 ≤ ∏ p ∈ (Ioc y z).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
    refine prod_nonneg fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hE : 0 ≤ exp (B + 2) * log X := by positivity
  -- ∑ 1/m ≤ e^{B+2} log X · C log y / log z
  have h5 : ∑ m ∈ siftedSet y z X, (m : ℝ)⁻¹ ≤ exp (B + 2) * log X * (C * log y / log z) :=
    h2.trans (mul_le_mul h3 h4 hA0 hE)
  have hK : 0 ≤ (5 + log 4) * (X : ℝ) := by positivity
  have h6 := h1.trans (mul_le_mul_of_nonneg_left h5 hK)
  have key : ((siftedSet y z X).card : ℝ) * log X ≤
      ((5 + log 4) * exp (B + 2) * C * X * (log y / log z)) * log X := by
    calc _ ≤ _ := h6
      _ = _ := by ring
  exact le_of_mul_le_mul_right key hlogX

/-- Integer form: the number of `m ∈ [-X, X]` with no prime factor in `(y, z]` is at most twice
the bound of `card_siftedSet_le`, plus one (for `m = 0`, which is only counted when `(y, z]`
contains no prime). -/
theorem card_int_sifted_le {B C : ℝ} (hB : MertensSumInv B) (hC : MertensProd C)
    {y z X : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z) (hzX : z ≤ X) :
    (((Icc (-(X : ℤ)) X).filter
        (fun m : ℤ => ∀ p ∈ (Ioc y z).filter Nat.Prime, ¬ (p : ℤ) ∣ m)).card : ℝ) ≤
      2 * ((5 + log 4) * exp (B + 2) * C * X * (log y / log z)) + 1 := by
  set S := siftedSet y z X
  have hsub : (Icc (-(X : ℤ)) X).filter
        (fun m : ℤ => ∀ p ∈ (Ioc y z).filter Nat.Prime, ¬ (p : ℤ) ∣ m) ⊆
      insert 0 (S.image (fun k : ℕ => (k : ℤ)) ∪ S.image (fun k : ℕ => -(k : ℤ))) := by
    intro m hm
    rw [mem_filter, mem_Icc] at hm
    obtain ⟨⟨hlo, hhi⟩, hms⟩ := hm
    rcases eq_or_ne m 0 with h0 | h0
    · exact mem_insert.mpr (Or.inl h0)
    refine mem_insert.mpr (Or.inr ?_)
    have hkS : m.natAbs ∈ S := by
      rw [mem_siftedSet]
      refine ⟨⟨Int.natAbs_pos.mpr h0, by omega⟩, fun p hp hpd => hms p hp ?_⟩
      exact Int.natCast_dvd.mpr hpd
    rcases Int.natAbs_eq m with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨_, hkS, h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_, hkS, h.symm⟩)
  have hcard := (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) 1))
  have hmain := card_siftedSet_le hB hC hy hyz hzX
  have : ((((Icc (-(X : ℤ)) X).filter
        (fun m : ℤ => ∀ p ∈ (Ioc y z).filter Nat.Prime, ¬ (p : ℤ) ∣ m)).card : ℕ) : ℝ) ≤
      (S.card : ℝ) + S.card + 1 := by exact_mod_cast hcard
  linarith

/-- Form used in the R6e assembly: for an injective integer key on `S` with `|key k| ≤ X`, the
indices whose key has no prime factor in `(y, z]` obey the same bound. -/
theorem card_keys_sifted_le {ι : Type*} {B C : ℝ} (hB : MertensSumInv B) (hC : MertensProd C)
    {y z X : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z) (hzX : z ≤ X)
    (S : Finset ι) (key : ι → ℤ) (hinj : Set.InjOn key S) (hX : ∀ k ∈ S, |key k| ≤ X) :
    ((S.filter (fun k => ∀ p ∈ (Ioc y z).filter Nat.Prime, ¬ (p : ℤ) ∣ key k)).card : ℝ) ≤
      2 * ((5 + log 4) * exp (B + 2) * C * X * (log y / log z)) + 1 := by
  refine le_trans ?_ (card_int_sifted_le hB hC hy hyz hzX)
  have := card_le_card_of_injOn key (s := S.filter
      (fun k => ∀ p ∈ (Ioc y z).filter Nat.Prime, ¬ (p : ℤ) ∣ key k))
    (t := (Icc (-(X : ℤ)) X).filter
      (fun m : ℤ => ∀ p ∈ (Ioc y z).filter Nat.Prime, ¬ (p : ℤ) ∣ m))
    (fun k hk => by
      rw [coe_filter] at hk
      obtain ⟨hkS, hks⟩ := hk
      rw [coe_filter]
      exact ⟨mem_Icc.mpr (abs_le.mp (hX k hkS)), hks⟩)
    (hinj.mono (fun k hk => (mem_filter.mp (mem_coe.mp hk)).1))
  exact_mod_cast this

end LonelyRunnerSieve
