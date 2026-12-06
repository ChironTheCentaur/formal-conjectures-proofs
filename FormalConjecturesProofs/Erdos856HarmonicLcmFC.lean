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

set_option autoImplicit false

@[expose] public section

open Filter Asymptotics

namespace Erdos856

/-- A finite set `A` of natural numbers contains `k` distinct elements with the same pairwise least
common multiple: there is a subset `S ⊆ A` of size `k` and a number `L` such that
`lcm a b = L` for all distinct `a, b ∈ S`. -/
def HasEqualLcmTuple (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧ ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L

/-- $f_k(N)$ is the maximum of $\sum_{n \in A} 1/n$ over all $A \subseteq \{1, \ldots, N\}$ that
contain no `k` distinct elements with the same pairwise least common multiple.

The set of values is finite and contains `0` (for `A = ∅`) when `k ≥ 1`, so the `sSup` is a
maximum. -/
noncomputable def f (k N : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
    s = ∑ n ∈ A, (n : ℝ)⁻¹}

/-- The exponent $c_k = \frac{k-2}{e\,((k-2)!)^{1/(k-2)}}$ of [TaZh25b, Theorem 1.2] (called $b_k$
on the problem page, where $c_k$ denotes the upper exponent). -/
noncomputable def tangZhangExponent (k : ℕ) : ℝ :=
  ((k : ℝ) - 2) / (Real.exp 1 * ((Nat.factorial (k - 2) : ℕ) : ℝ) ^ (1 / ((k : ℝ) - 2)))

/-! ### Section 1: Basic API for `f` and `HasEqualLcmTuple` -/

private lemma not_hasEqualLcmTuple_empty {k : ℕ} (hk : 1 ≤ k) : ¬ HasEqualLcmTuple k ∅ := by
  rintro ⟨S, hS, hcard, -⟩
  rw [Finset.subset_empty.mp hS, Finset.card_empty] at hcard
  omega

private lemma f_set_finite (k N : ℕ) :
    {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
      s = ∑ n ∈ A, (n : ℝ)⁻¹}.Finite := by
  refine ((Finset.Icc 1 N).powerset.finite_toSet.image
    (fun A : Finset ℕ => ∑ n ∈ A, (n : ℝ)⁻¹)).subset ?_
  rintro s ⟨B, hB, -, rfl⟩
  exact ⟨B, Finset.mem_coe.2 (Finset.mem_powerset.2 hB), rfl⟩

private lemma f_set_nonempty {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
      s = ∑ n ∈ A, (n : ℝ)⁻¹}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, not_hasEqualLcmTuple_empty hk, by simp⟩

private lemma sum_le_f_aux {k N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hfree : ¬ HasEqualLcmTuple k A) : ∑ n ∈ A, (n : ℝ)⁻¹ ≤ f k N :=
  le_csSup (f_set_finite k N).bddAbove ⟨A, hA, hfree, rfl⟩

private lemma f_le_of_forall {k N : ℕ} (hk : 1 ≤ k) {B : ℝ}
    (hB : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → ¬ HasEqualLcmTuple k A →
      ∑ n ∈ A, (n : ℝ)⁻¹ ≤ B) :
    f k N ≤ B := by
  refine csSup_le (f_set_nonempty hk N) ?_
  rintro s ⟨A, hA, hfree, rfl⟩
  exact hB A hA hfree

/-! ### Section 2: Elementary Mertens Bounds -/

private lemma sum_Icc_inv_eq_harmonic (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private lemma log_add_one_le_sum_Icc_inv (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ := by
  rw [sum_Icc_inv_eq_harmonic]
  simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic n

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ ≤ 1 + Real.log n := by
  rw [sum_Icc_inv_eq_harmonic]
  exact harmonic_le_one_add_log n

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; norm_num
  linarith

private lemma sum_Icc_inv_mul_sqrt_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, ((m : ℝ) * Real.sqrt m)⁻¹ ≤ 2 := by
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      ((m : ℝ) * Real.sqrt m)⁻¹ ≤
        2 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 2 / Real.sqrt (m : ℝ) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      positivity
    have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsm1 : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hdiff : Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) =
        1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      have hne : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hne]
      have hsq : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) =
          (m : ℝ) - ((m - 1 : ℕ) : ℝ) := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le]
      rw [hsq, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      ring
    have hrhs : 2 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 2 / Real.sqrt (m : ℝ) =
        2 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
      rw [div_sub_div _ _ hsm1.ne' hsm.ne']
      calc (2 * Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) * 2) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ))
        _ = 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = 2 * (1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by rw [hdiff]
        _ = 2 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by field_simp
    rw [hrhs, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le m 1))
    have h1 : Real.sqrt ((m - 1 : ℕ) : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤ 2 * (m : ℝ) := by
      calc Real.sqrt ((m - 1 : ℕ) : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))
        _ ≤ Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) := by gcongr
        _ = 2 * (Real.sqrt (m : ℝ) ^ 2) := by ring
        _ = 2 * (m : ℝ) := by rw [Real.sq_sqrt hm_pos.le]
    nlinarith
  calc ∑ m ∈ Finset.Icc 2 n, ((m : ℝ) * Real.sqrt m)⁻¹
    _ ≤ ∑ m ∈ Finset.Icc 2 n, (2 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 2 / Real.sqrt (m : ℝ)) :=
      Finset.sum_le_sum hterm
    _ ≤ 2 := by
      by_cases hn : n = 0
      · subst hn; simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have htel : ∀ t : ℕ, 1 ≤ t →
            ∑ m ∈ Finset.Icc 2 t, (2 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 2 / Real.sqrt (m : ℝ)) =
              2 - 2 / Real.sqrt (t : ℝ) := by
          intro t ht
          induction t with
          | zero => omega
          | succ r ihr =>
            by_cases hr : r = 0
            · subst hr; simp
            · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
              have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hs, Finset.sum_insert (by simp), ihr hr1]
              simp only [Nat.add_sub_cancel]
              ring
        rw [htel n hn1]
        have hpos : 0 ≤ 2 / Real.sqrt (n : ℝ) := by positivity
        linarith

private lemma sum_primesLE_log_div_mul_sub_one_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
  have hnonneg : ∀ m ∈ Finset.Icc 2 n, 0 ≤ Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have h2 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  calc ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
    _ ≤ ∑ m ∈ Finset.Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnonneg m hm)
    _ ≤ ∑ m ∈ Finset.Icc 2 n, 4 * ((m : ℝ) * Real.sqrt m)⁻¹ := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hm1_ge : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hlog : Real.log m ≤ 2 * Real.sqrt m := log_le_two_mul_sqrt hm_pos
      have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      calc Real.log m * ((m : ℝ) * Real.sqrt m)
        _ ≤ (2 * Real.sqrt m) * ((m : ℝ) * Real.sqrt m) := by gcongr
        _ = 2 * (m : ℝ) * (Real.sqrt m ^ 2) := by ring
        _ = 2 * (m : ℝ) * (m : ℝ) := by rw [Real.sq_sqrt hm_pos.le]
        _ = 4 * ((m : ℝ) * ((m : ℝ) / 2)) := by ring
        _ ≤ 4 * ((m : ℝ) * ((m : ℝ) - 1)) := by gcongr
    _ = 4 * ∑ m ∈ Finset.Icc 2 n, ((m : ℝ) * Real.sqrt m)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ 4 * 2 := by gcongr; exact sum_Icc_inv_mul_sqrt_le n
    _ = 8 := by norm_num

private lemma log_factorial_eq_sum_primesLE (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (padicValNat p n.factorial : ℝ) * Real.log p := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hfac : n.factorial = ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) :=
    Nat.prod_primeFactors_pow_factorization hne
  have hpf : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    refine ⟨fun ⟨hp, hdvd, _⟩ => ⟨hp.dvd_factorial.mp hdvd, hp⟩,
      fun ⟨hle, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle, hne⟩⟩
  rw [hpf] at hfac
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ Nat.primesLE n, (p : ℝ) ^ (n.factorial.factorization p) := by
    conv_lhs => rw [hfac]
    push_cast
    rfl
  rw [hcast, Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primesLE hp⟩
  rw [Real.log_pow, Nat.factorization_def _ (Nat.prime_of_mem_primesLE hp)]

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hpow : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have hlog : Real.log ((n : ℝ) ^ n / (n.factorial : ℝ)) ≤ n := by
    calc Real.log ((n : ℝ) ^ n / (n.factorial : ℝ))
      _ ≤ Real.log (Real.exp n) := Real.log_le_log (by positivity) hpow
      _ = n := Real.log_exp n
  rw [Real.log_div (pow_ne_zero n hn_pos.ne') hfac_pos.ne', Real.log_pow] at hlog
  linarith

private lemma log_factorial_le (n : ℕ) (_hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hle : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have hcast : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast hle
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  calc Real.log (n.factorial : ℝ)
    _ ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos hcast
    _ = (n : ℝ) * Real.log n := Real.log_pow (n : ℝ) n

private lemma mertens_first_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 9 ≤ ∑ p ∈ Nat.primesLE n, Real.log p / p := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hne : n ≠ 0 := by omega
  have h1 : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := by
    rw [log_factorial_eq_sum_primesLE, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
    have : Fact p.Prime := ⟨hprime⟩
    have hlt : (p - 1) * padicValNat p n.factorial < n :=
      sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hne
    have hcast : ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) := by
      have hle : (p - 1) * padicValNat p n.factorial ≤ n := le_of_lt hlt
      have hcast' : ((p - 1 : ℕ) : ℝ) * (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hle
      rwa [Nat.cast_sub hprime.one_le, Nat.cast_one] at hcast'
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      linarith
    have hdiv : (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
      rwa [le_div_iff₀ hp1, mul_comm]
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc (padicValNat p n.factorial : ℝ) * Real.log p
      _ ≤ ((n : ℝ) / ((p : ℝ) - 1)) * Real.log p := by gcongr
      _ = (n : ℝ) * (Real.log p / ((p : ℝ) - 1)) := by ring
  have h2 : ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) =
      (∑ p ∈ Nat.primesLE n, Real.log p / p) +
        ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < p := by
      have := Nat.two_le_of_mem_primesLE hp; positivity
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
      linarith
    field_simp
    ring
  have h3 := log_factorial_ge n hn
  have h4 := sum_primesLE_log_div_mul_sub_one_le n
  have h5 : (n : ℝ) * (Real.log n - 1) ≤
      (n : ℝ) * ((∑ p ∈ Nat.primesLE n, Real.log p / p) + 8) := by
    calc (n : ℝ) * (Real.log n - 1)
      _ = (n : ℝ) * Real.log n - n := by ring
      _ ≤ Real.log (n.factorial : ℝ) := h3
      _ ≤ (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := h1
      _ = (n : ℝ) * ((∑ p ∈ Nat.primesLE n, Real.log p / p) +
            ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by rw [h2]
      _ ≤ (n : ℝ) * ((∑ p ∈ Nat.primesLE n, Real.log p / p) + 8) := by gcongr
  have h6 : Real.log n - 1 ≤ (∑ p ∈ Nat.primesLE n, Real.log p / p) + 8 :=
    le_of_mul_le_mul_left h5 hn_pos
  linarith

private lemma mertens_first_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p) -
      ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_primesLE, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
    have : Fact p.Prime := ⟨hprime⟩
    have hdiv_le : n / p ≤ padicValNat p n.factorial := by
      rw [padicValNat_factorial (b := max 2 (Nat.log p n + 1)) (by omega)]
      have hmem : 1 ∈ Finset.Ico 1 (max 2 (Nat.log p n + 1)) := by
        simp only [Finset.mem_Ico]; omega
      calc n / p = n / p ^ 1 := by simp
        _ ≤ ∑ i ∈ Finset.Ico 1 (max 2 (Nat.log p n + 1)), n / p ^ i :=
          Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    have hfloor : (n : ℝ) / p - 1 ≤ (n / p : ℕ) := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
      have hmod : n < (n / p + 1) * p := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hprime.pos
        nlinarith
      have hcast : (n : ℝ) < ((n / p : ℕ) + 1) * (p : ℝ) := by exact_mod_cast hmod
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have hv : (n : ℝ) / p - 1 ≤ (padicValNat p n.factorial : ℝ) :=
      hfloor.trans (by exact_mod_cast hdiv_le)
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc (n : ℝ) * (Real.log p / p) - Real.log p
      _ = ((n : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ (padicValNat p n.factorial : ℝ) * Real.log p := by gcongr
  have htheta : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log n]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hfac := log_factorial_le n hn
  have hcomb : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p) ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

private lemma sum_Icc_inv_sq_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, ((m : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      ((m : ℝ) ^ 2)⁻¹ ≤ (((m - 1 : ℕ) : ℝ))⁻¹ - ((m : ℝ))⁻¹ := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      positivity
    rw [inv_sub_inv hm1_pos.ne' hm_pos.ne', Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hnum : (m : ℝ) - ((m : ℝ) - 1) = 1 := by ring
    have hm1_pos' : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    rw [hnum, inv_eq_one_div, div_le_div_iff₀ (by positivity) (mul_pos hm1_pos' hm_pos)]
    have hle : ((m : ℝ) - 1) ≤ m := by linarith
    nlinarith
  calc ∑ m ∈ Finset.Icc 2 n, ((m : ℝ) ^ 2)⁻¹
    _ ≤ ∑ m ∈ Finset.Icc 2 n, ((((m - 1 : ℕ) : ℝ))⁻¹ - ((m : ℝ))⁻¹) :=
      Finset.sum_le_sum hterm
    _ ≤ 1 := by
      by_cases hn : n = 0
      · subst hn; simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have htel : ∀ t : ℕ, 1 ≤ t →
            ∑ m ∈ Finset.Icc 2 t, ((((m - 1 : ℕ) : ℝ))⁻¹ - ((m : ℝ))⁻¹) =
              1 - ((t : ℝ))⁻¹ := by
          intro t ht
          induction t with
          | zero => omega
          | succ r ihr =>
            by_cases hr : r = 0
            · subst hr; simp
            · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
              have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hs, Finset.sum_insert (by simp), ihr hr1]
              simp only [Nat.add_sub_cancel]
              ring
        rw [htel n hn1]
        have hpos : (0 : ℝ) ≤ ((n : ℝ))⁻¹ := by positivity
        linarith

private lemma prime_recip_abel_identity (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹ =
      (∑ p ∈ Nat.primesLE n, Real.log p / p) / Real.log n +
      ∑ m ∈ Finset.Icc 2 (n - 1),
        (∑ p ∈ Nat.primesLE m, Real.log p / p) *
          ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      have hp2 : Nat.primesLE 2 = {2} := by decide
      simp [hp2, div_eq_mul_inv, mul_comm]
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    · have hk2 : 2 ≤ k := by omega
      have hsplit_Icc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem_k : k ∉ Finset.Icc 2 (k - 1) := by
        simp only [Finset.mem_Icc]; omega
      have hsplit_p : Nat.primesLE (k + 1) =
          if (k + 1).Prime then insert (k + 1) (Nat.primesLE k) else Nat.primesLE k := by
        ext p
        by_cases hkp : (k + 1).Prime
        · simp only [hkp, ↓reduceIte, Finset.mem_insert, Nat.mem_primesLE]
          constructor
          · rintro ⟨hle, hp⟩
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, hp⟩
          · rintro (rfl | ⟨hle, hp⟩)
            · exact ⟨le_rfl, hkp⟩
            · exact ⟨Nat.le_succ_of_le hle, hp⟩
        · simp only [hkp, ↓reduceIte, Nat.mem_primesLE]
          constructor
          · rintro ⟨hle, hp⟩
            refine ⟨?_, hp⟩
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · exact absurd hp hkp
            · exact Nat.lt_succ_iff.mp hlt
          · rintro ⟨hle, hp⟩
            exact ⟨Nat.le_succ_of_le hle, hp⟩
      have hnotmem_p : k + 1 ∉ Nat.primesLE k := by
        rw [Nat.mem_primesLE]; omega
      simp only [Nat.add_sub_cancel]
      rw [hsplit_Icc, Finset.sum_insert hnotmem_k]
      have ih' := ih hk2
      by_cases hkp : (k + 1).Prime
      · rw [hsplit_p, ite_eq_left_iff.mpr (fun h => absurd hkp h), Finset.sum_insert hnotmem_p, Finset.sum_insert hnotmem_p, ih']
        have hlogk1 : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 := by
          refine (Real.log_pos ?_).ne'
          exact_mod_cast (by omega : 1 < k + 1)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        field_simp
        ring
      · rw [hsplit_p, ite_eq_right_iff.mpr (fun h => absurd h hkp), ih']
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring

private lemma mertens_second_bounds :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 3 ≤ n →
      Real.log (Real.log n) - C₂ ≤ ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹ ∧
      ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹ ≤ Real.log (Real.log n) + C₂ := by
  refine ⟨50, by norm_num, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have h2 := Real.exp_one_lt_d9
      have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn_ge_log2 : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlog4_le : Real.log (4 : ℝ) ≤ 2 := by
    have : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  have hM_err : ∀ m : ℕ, 1 ≤ m →
      Real.log m - 9 ≤ (∑ p ∈ Nat.primesLE m, Real.log p / p) ∧
      (∑ p ∈ Nat.primesLE m, Real.log p / p) ≤ Real.log m + 9 := by
    intro m hm
    exact ⟨mertens_first_lower m hm, (mertens_first_upper m hm).trans (by linarith)⟩
  have hd_nonneg : ∀ m ∈ Finset.Icc 2 (n - 1),
      0 ≤ (Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹ := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hle : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ m)
    exact sub_nonneg.mpr (inv_anti₀ hlm hle)
  have hsum_d : ∑ m ∈ Finset.Icc 2 (n - 1),
      ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) =
      (Real.log (2 : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹ := by
    have htel : ∀ t : ℕ, 2 ≤ t →
        ∑ m ∈ Finset.Icc 2 (t - 1),
          ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) =
          (Real.log (2 : ℝ))⁻¹ - (Real.log (t : ℝ))⁻¹ := by
      intro t ht
      induction t with
      | zero => omega
      | succ r ihr =>
        by_cases hr : r = 1
        · subst hr; simp
        · have hr2 : 2 ≤ r := by omega
          have hs : Finset.Icc 2 r = insert r (Finset.Icc 2 (r - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          simp only [Nat.add_sub_cancel]
          rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihr hr2]
          ring
    exact htel n hn2
  have hsum_d_le : ∑ m ∈ Finset.Icc 2 (n - 1),
      ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) ≤ 2 := by
    rw [hsum_d]
    have h1 : (Real.log (2 : ℝ))⁻¹ < 2 := by
      rw [inv_lt_comm₀ hlog2_pos (by norm_num)]
      linarith
    have h2 : 0 ≤ (Real.log (n : ℝ))⁻¹ := by positivity
    linarith
  have htel_loglog : ∑ m ∈ Finset.Icc 2 (n - 1),
      (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) =
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
    have htel : ∀ t : ℕ, 2 ≤ t →
        ∑ m ∈ Finset.Icc 2 (t - 1),
          (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) =
          Real.log (Real.log (t : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
      intro t ht
      induction t with
      | zero => omega
      | succ r ihr =>
        by_cases hr : r = 1
        · subst hr; simp
        · have hr2 : 2 ≤ r := by omega
          have hs : Finset.Icc 2 r = insert r (Finset.Icc 2 (r - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          simp only [Nat.add_sub_cancel]
          rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihr hr2]
          ring
    exact htel n hn2
  have hmain_upper : ∑ m ∈ Finset.Icc 2 (n - 1),
      Real.log m * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) ≤
      Real.log (Real.log n) - Real.log (Real.log 2) := by
    rw [← htel_loglog]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hu : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hv : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
    have h1 : Real.log (Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) ≤
        Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at h1
    have h2 : Real.log m * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) =
        1 - Real.log m / Real.log ((m + 1 : ℕ) : ℝ) := by
      field_simp
    linarith
  have hmain_lower : Real.log (Real.log n) - Real.log (Real.log 2) - 4 ≤
      ∑ m ∈ Finset.Icc 2 (n - 1),
        Real.log m * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) := by
    have hdiff : ∑ m ∈ Finset.Icc 2 (n - 1),
        ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
          Real.log m * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹)) ≤ 4 := by
      calc ∑ m ∈ Finset.Icc 2 (n - 1),
            ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) -
              Real.log m * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹))
        _ ≤ ∑ m ∈ Finset.Icc 2 (n - 1), 4 * ((m : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < m := by positivity
          have hu : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
          have hv : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
          have huv : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
            Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
          have hlog_vu : Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) ≤
              (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (m : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
            rw [Real.log_div hv.ne' hu.ne'] at h1
            have h2 : Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) - 1 =
                (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (m : ℝ) := by
              field_simp
            linarith
          have hterm_eq : Real.log m * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) =
              (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log ((m + 1 : ℕ) : ℝ) := by
            field_simp
          have hsub_eq : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (m : ℝ) -
              (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log ((m + 1 : ℕ) : ℝ) =
              (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
                (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
            field_simp
          have hstep : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (m : ℝ)⁻¹ := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)) hm_pos)
            rw [Real.log_div (by positivity) hm_pos.ne'] at h1
            have h2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = (m : ℝ)⁻¹ := by
              rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
            linarith
          have hstep_nonneg : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := sub_nonneg.mpr huv
          have hden_ge : (1 / 4 : ℝ) ≤ Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
            have hu2 : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
              hlog2_gt.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm2))
            have hv2 : (1 / 2 : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := hu2.trans huv
            nlinarith
          have hsq_le : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 ≤ ((m : ℝ) ^ 2)⁻¹ := by
            rw [← inv_pow]
            exact pow_le_pow_left₀ hstep_nonneg hstep 2
          have hquot : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2 /
              (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤ 4 * ((m : ℝ) ^ 2)⁻¹ := by
            rw [div_le_iff₀ (mul_pos hu hv)]
            calc (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ^ 2
              _ ≤ ((m : ℝ) ^ 2)⁻¹ := hsq_le
              _ = 4 * ((m : ℝ) ^ 2)⁻¹ * (1 / 4) := by ring
              _ ≤ 4 * ((m : ℝ) ^ 2)⁻¹ * (Real.log (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
                gcongr
          linarith
        _ = 4 * ∑ m ∈ Finset.Icc 2 (n - 1), ((m : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ 4 * 1 := by gcongr; exact sum_Icc_inv_sq_le (n - 1)
        _ = 4 := by norm_num
    rw [Finset.sum_sub_distrib, htel_loglog] at hdiff
    linarith
  have hll2_neg : Real.log (Real.log (2 : ℝ)) ≤ 0 := by
    refine Real.log_nonpos hlog2_pos.le ?_
    have : Real.log (2 : ℝ) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  have hll2_ge : -1 ≤ Real.log (Real.log (2 : ℝ)) := by
    have h1 : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    exact (Real.le_log_iff_exp_le hlog2_pos).mpr (h1.trans hlog2_gt.le)
  have hMn := hM_err n (by omega)
  have hMn_div_low : -18 ≤ (∑ p ∈ Nat.primesLE n, Real.log p / p) / Real.log n := by
    rw [le_div_iff₀ hlogn_pos]
    have : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := hlog2_gt.le.trans hlogn_ge_log2
    linarith [hMn.1]
  have hMn_div_high : (∑ p ∈ Nat.primesLE n, Real.log p / p) / Real.log n ≤ 20 := by
    rw [div_le_iff₀ hlogn_pos]
    have : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := hlog2_gt.le.trans hlogn_ge_log2
    linarith [hMn.2]
  rw [prime_recip_abel_identity n hn2]
  have hsum_low : ∑ m ∈ Finset.Icc 2 (n - 1),
      (Real.log m - 9) * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) ≤
      ∑ m ∈ Finset.Icc 2 (n - 1),
        (∑ p ∈ Nat.primesLE m, Real.log p / p) *
          ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) := by
    refine Finset.sum_le_sum fun m hm => ?_
    exact mul_le_mul_of_nonneg_right (hM_err m (by have := (Finset.mem_Icc.mp hm).1; omega)).1
      (hd_nonneg m hm)
  have hsum_high : ∑ m ∈ Finset.Icc 2 (n - 1),
      (∑ p ∈ Nat.primesLE m, Real.log p / p) *
        ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) ≤
      ∑ m ∈ Finset.Icc 2 (n - 1),
        (Real.log m + 9) * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) := by
    refine Finset.sum_le_sum fun m hm => ?_
    exact mul_le_mul_of_nonneg_right (hM_err m (by have := (Finset.mem_Icc.mp hm).1; omega)).2
      (hd_nonneg m hm)
  have hexp_low : ∑ m ∈ Finset.Icc 2 (n - 1),
      (Real.log m - 9) * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) =
      (∑ m ∈ Finset.Icc 2 (n - 1), Real.log m * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹)) -
      9 * ∑ m ∈ Finset.Icc 2 (n - 1), ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) := by
    rw [Finset.sum_congr rfl (fun m _ => sub_mul _ _ _), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexp_high : ∑ m ∈ Finset.Icc 2 (n - 1),
      (Real.log m + 9) * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) =
      (∑ m ∈ Finset.Icc 2 (n - 1), Real.log m * ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹)) +
      9 * ∑ m ∈ Finset.Icc 2 (n - 1), ((Real.log m)⁻¹ - (Real.log ((m + 1 : ℕ) : ℝ))⁻¹) := by
    rw [Finset.sum_congr rfl (fun m _ => add_mul _ _ _), Finset.sum_add_distrib, ← Finset.mul_sum]
  constructor <;> linarith

/-! ### Section 3: Erdős Upper Bound (`erdos_856.variants.erdos_upper`) -/

private lemma lcm_eq_of_mul_prime {n₁ n₂ p₁ p₂ L : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hnd₁ : ¬ p₁ ∣ n₁)
    (heq₁ : n₁ * p₁ = L) (heq₂ : n₂ * p₂ = L) (hne : p₁ ≠ p₂) :
    Nat.lcm n₁ n₂ = L := by
  have hdvd_L : Nat.lcm n₁ n₂ ∣ L := Nat.lcm_dvd ⟨p₁, heq₁.symm⟩ ⟨p₂, heq₂.symm⟩
  have hp₁_dvd_n₂ : p₁ ∣ n₂ := by
    have h1 : p₁ ∣ n₂ * p₂ := by rw [heq₂, ← heq₁]; exact dvd_mul_left p₁ n₁
    rcases hp₁.dvd_mul.mp h1 with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h) hne
  have hcop : Nat.Coprime n₁ p₁ := (hp₁.coprime_iff_not_dvd.mpr hnd₁).symm
  have hL_dvd : L ∣ Nat.lcm n₁ n₂ := by
    rw [← heq₁]
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left n₁ n₂)
      (dvd_trans hp₁_dvd_n₂ (Nat.dvd_lcm_right n₁ n₂))
  exact Nat.dvd_antisymm hdvd_L hL_dvd

private lemma fiber_card_lt_of_not_hasEqualLcmTuple {k N K : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : ¬ HasEqualLcmTuple k A) (L : ℕ) :
    ((A ×ˢ Nat.primesLE K).filter (fun np => ¬ np.2 ∣ np.1 ∧ np.1 * np.2 = L)).card < k := by
  by_contra hge
  push Not at hge
  set F := (A ×ˢ Nat.primesLE K).filter (fun np => ¬ np.2 ∣ np.1 ∧ np.1 * np.2 = L)
  obtain ⟨T, hTF, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hinj : Set.InjOn Prod.fst (T : Set (ℕ × ℕ)) := by
    rintro ⟨n₁, p₁⟩ h₁ ⟨n₂, p₂⟩ h₂ (hEq : n₁ = n₂)
    subst hEq
    have hf₁ := Finset.mem_filter.mp (hTF h₁)
    have hf₂ := Finset.mem_filter.mp (hTF h₂)
    have hn_pos : 0 < n₁ := (Finset.mem_Icc.mp (hA (Finset.mem_product.mp hf₁.1).1)).1
    have hp_eq : p₁ = p₂ := mul_left_cancel₀ hn_pos.ne' (hf₁.2.2.trans hf₂.2.2.symm)
    subst hp_eq; rfl
  refine hfree ⟨T.image Prod.fst, ?_, ?_, L, ?_⟩
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨⟨a, p⟩, hmem, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (hTF hmem)).1).1
  · rw [Finset.card_image_of_injOn hinj, hTcard]
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨⟨a', p₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨⟨b', p₂⟩, h₂, rfl⟩
    have hf₁ := Finset.mem_filter.mp (hTF h₁)
    have hf₂ := Finset.mem_filter.mp (hTF h₂)
    have hp₁ : p₁.Prime := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hf₁.1).2
    have hp₂ : p₂.Prime := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hf₂.1).2
    have hp_ne : p₁ ≠ p₂ := by
      intro hEq; subst hEq
      exact hab (mul_right_cancel₀ hp₁.ne_zero (hf₁.2.2.trans hf₂.2.2.symm))
    exact lcm_eq_of_mul_prime hp₁ hp₂ hf₁.2.1 hf₁.2.2 hf₂.2.2 hp_ne

private lemma sum_primeFactors_inv_le {N n : ℕ} (hN : 3 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {C₂ : ℝ} (hC₂ : ∀ m : ℕ, 3 ≤ m → ∑ p ∈ Nat.primesLE m, (p : ℝ)⁻¹ ≤ Real.log (Real.log m) + C₂) :
    ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ ≤
      Real.log (Real.log ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ)) + C₂ + 2 := by
  set T : ℕ := max 3 ⌈Real.log N⌉₊
  have hT3 : 3 ≤ T := le_max_left 3 _
  have hT_ge_logN : Real.log N ≤ (T : ℝ) :=
    (Nat.le_ceil (Real.log N)).trans (by exact_mod_cast le_max_right 3 ⌈Real.log N⌉₊)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsplit : ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ =
      (∑ p ∈ n.primeFactors.filter (· ≤ T), (p : ℝ)⁻¹) +
      (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ T), (p : ℝ)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not n.primeFactors (· ≤ T) _).symm
  rw [hsplit]
  have hpart1 : ∑ p ∈ n.primeFactors.filter (· ≤ T), (p : ℝ)⁻¹ ≤
      Real.log (Real.log T) + C₂ := by
    have hsub : n.primeFactors.filter (· ≤ T) ⊆ Nat.primesLE T := by
      intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      exact Nat.mem_primesLE.mpr ⟨hp.2, hp.1.1⟩
    calc ∑ p ∈ n.primeFactors.filter (· ≤ T), (p : ℝ)⁻¹
      _ ≤ ∑ p ∈ Nat.primesLE T, (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.log (Real.log T) + C₂ := hC₂ T hT3
  set S := n.primeFactors.filter (fun p => ¬ p ≤ T)
  have hpart2 : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 2 := by
    have hprod_le : 2 ^ S.card ≤ N := by
      have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p := by
        calc 2 ^ S.card = ∏ _p ∈ S, (2 : ℕ) := by simp
          _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      have h2 : ∏ p ∈ S, p ∣ n :=
        dvd_trans (Finset.prod_dvd_prod_of_subset S n.primeFactors id (Finset.filter_subset _ _))
          (Nat.prod_primeFactors_dvd n)
      exact h1.trans ((Nat.le_of_dvd (by omega) h2).trans hnN)
    have hcard_le : (S.card : ℝ) * Real.log 2 ≤ Real.log N := by
      have hcast : ((2 : ℝ) ^ S.card) ≤ (N : ℝ) := by exact_mod_cast hprod_le
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card) hcast
      rwa [Real.log_pow] at hlog
    have hlog2_gt : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by
      have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
        have h2 := Real.exp_one_lt_d9
        have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
    have hcard_bound : (S.card : ℝ) ≤ 2 * Real.log N := by nlinarith
    calc ∑ p ∈ S, (p : ℝ)⁻¹
      _ ≤ ∑ _p ∈ S, (Real.log N)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt : T < p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
        have hp_ge : Real.log N ≤ (p : ℝ) := hT_ge_logN.trans (by exact_mod_cast hgt.le)
        exact inv_anti₀ hlogN_pos hp_ge
      _ = (S.card : ℝ) * (Real.log N)⁻¹ := by simp
      _ ≤ (2 * Real.log N) * (Real.log N)⁻¹ := by gcongr
      _ = 2 := by field_simp
  linarith

private lemma tendsto_log_log_nat : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_log_log_div_bound (C₂ : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧
      1 < Real.log (N : ℝ) ∧
      2 ≤ Real.log (Real.log (N : ℝ)) ∧
      3 ≤ ⌊Real.exp (Real.log N / Real.log (Real.log N))⌋₊ ∧
      (1 / 2 : ℝ) * Real.log (Real.log N) ≤
        Real.log (Real.log (⌊Real.exp (Real.log N / Real.log (Real.log N))⌋₊ : ℕ)) - C₂ -
          (Real.log (Real.log ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ)) + C₂ + 2) := by
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop := tendsto_log_log_nat
  have hlll_div : Tendsto (fun N : ℕ =>
      Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h0.comp hll
  have hlog_div : Tendsto (fun N : ℕ =>
      Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) atTop atTop := by
    have h0 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x / x)⁻¹) atTop atTop := by
        refine Tendsto.inv_tendsto_nhdsGT_zero ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero, ?_⟩
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
      rw [inv_div]
    exact h0.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [
    eventually_ge_atTop 100,
    hll.eventually_ge_atTop (max 10 (16 * (|C₂| + 10))),
    hlog_div.eventually_ge_atTop 10,
    hlll_div.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))
  ] with N hN100 hll_big hld_big hlll_small
  have hN3 : 3 ≤ N := by omega
  have hlogN_ge : (4 : ℝ) ≤ Real.log (N : ℝ) := by
    have h100 : Real.exp 4 ≤ (100 : ℝ) := by
      have he := Real.exp_one_lt_d9
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
      rw [h4]; nlinarith [sq_nonneg (Real.exp 1)]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (h100.trans (by exact_mod_cast hN100))
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by linarith
  have hll_ge10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    (le_max_left _ _).trans hll_big
  have hll_geC : 16 * (|C₂| + 10) ≤ Real.log (Real.log (N : ℝ)) :=
    (le_max_right _ _).trans hll_big
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  set y : ℝ := Real.log N / Real.log (Real.log N)
  have hy_ge10 : 10 ≤ y := hld_big
  have hexpy_ge : (100 : ℝ) ≤ Real.exp y := by
    have h2 : Real.exp 10 ≤ Real.exp y := Real.exp_le_exp.mpr hy_ge10
    have h3 : (100 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    have h4 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := by gcongr
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  set K : ℕ := ⌊Real.exp y⌋₊
  have hK_ge3 : 3 ≤ K := Nat.le_floor (by norm_num; linarith)
  have hK_ge_half : Real.exp y / 2 ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp y)
    linarith
  have hlogK_ge : y / 2 ≤ Real.log (K : ℝ) := by
    have h1 : Real.exp (y / 2) ≤ Real.exp y / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp (y / 2) := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact this.trans (Real.exp_le_exp.mpr (by linarith))
      have h3 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (y / 2)]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (h1.trans hK_ge_half)
  have hloglogK_ge : Real.log (Real.log N) - Real.log (Real.log (Real.log N)) - 1 ≤
      Real.log (Real.log (K : ℝ)) := by
    have h1 : Real.log (y / 2) ≤ Real.log (Real.log (K : ℝ)) :=
      Real.log_le_log (by positivity) hlogK_ge
    have h2 : Real.log (y / 2) =
        Real.log (Real.log N) - Real.log (Real.log (Real.log N)) - Real.log 2 := by
      dsimp only [y]
      rw [Real.log_div (div_ne_zero (by linarith) hll_pos.ne') (by norm_num),
        Real.log_div (by linarith) hll_pos.ne']
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    linarith
  have hT_le : ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ) ≤ 2 * Real.log N := by
    have hc : (⌈Real.log N⌉₊ : ℝ) < Real.log N + 1 := Nat.ceil_lt_add_one (by linarith)
    rcases le_total 3 ⌈Real.log N⌉₊ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; norm_num; linarith
  have hlogT_le : Real.log ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ) ≤ 2 * Real.log (Real.log N) := by
    have h1 : Real.log ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * Real.log N) :=
      Real.log_le_log (by positivity) hT_le
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    linarith
  have hllT_le : Real.log (Real.log ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ)) ≤
      Real.log (Real.log (Real.log N)) + 1 := by
    have hT_gt1 : (1 : ℝ) < ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ) := by
      have : 3 ≤ max 3 ⌈Real.log N⌉₊ := le_max_left 3 _
      exact_mod_cast (by omega : 1 < max 3 ⌈Real.log N⌉₊)
    have h1 : Real.log (Real.log ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ)) ≤
        Real.log (2 * Real.log (Real.log N)) :=
      Real.log_le_log (Real.log_pos hT_gt1) hlogT_le
    rw [Real.log_mul (by norm_num) hll_pos.ne'] at h1
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    linarith
  have hlll_bound : Real.log (Real.log (Real.log (N : ℝ))) ≤ (1 / 8 : ℝ) * Real.log (Real.log N) := by
    have hlt : Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log N) < 1 / 8 := hlll_small
    exact ((div_lt_iff₀ hll_pos).mp hlt).le
  refine ⟨hN3, hlogN_gt1, by linarith, hK_ge3, ?_⟩
  have hC₂_le : C₂ ≤ |C₂| := le_abs_self C₂
  linarith

/--
Erdős [Er70, p. 127] notes that
$$f_k(N) \ll \frac{\log N}{\log\log N}.$$

The implied constant depends on $k$.
-/
theorem erdos_856.variants.erdos_upper (k : ℕ) (hk : 3 ≤ k) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, f k N ≤ C * (Real.log N / Real.log (Real.log N)) := by
  obtain ⟨C₂, hC₂_pos, hM2⟩ := mertens_second_bounds
  refine ⟨4 * (k : ℝ) + 2, by positivity, ?_⟩
  filter_upwards [eventually_log_log_div_bound C₂] with N ⟨hN3, hlogN_gt1, hll_ge2, hK_ge3, hgap⟩
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  set K : ℕ := ⌊Real.exp (Real.log N / Real.log (Real.log N))⌋₊
  have hK_pos : 0 < K := by omega
  set M : ℕ := N / K
  refine f_le_of_forall (by omega : 1 ≤ k) fun A hA hfree => ?_
  set A_low := A.filter (· ≤ M)
  set A_high := A.filter (fun n => ¬ n ≤ M)
  have hsplit : ∑ n ∈ A, (n : ℝ)⁻¹ = (∑ n ∈ A_low, (n : ℝ)⁻¹) + ∑ n ∈ A_high, (n : ℝ)⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not A (· ≤ M) _).symm
  rw [hsplit]
  have hhigh : ∑ n ∈ A_high, (n : ℝ)⁻¹ ≤ 2 * (Real.log N / Real.log (Real.log N)) := by
    have hsub : A_high ⊆ Finset.Icc (M + 1) N := by
      intro n hn
      rw [Finset.mem_filter] at hn
      have hIcc := Finset.mem_Icc.mp (hA hn.1)
      exact Finset.mem_Icc.mpr ⟨by omega, hIcc.2⟩
    have hIcc_split : (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) +
        (∑ n ∈ Finset.Icc (M + 1) N, (n : ℝ)⁻¹) = ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
      have hMN : M ≤ N := Nat.div_le_self N K
      have hM0 : 0 ≤ M := Nat.zero_le M
      have hunion : Finset.Icc 1 M ∪ Finset.Icc (M + 1) N = Finset.Icc 1 N := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [← Finset.sum_union hdisj, hunion]
    have h1 : ∑ n ∈ Finset.Icc (M + 1) N, (n : ℝ)⁻¹ ≤ 1 + Real.log N - Real.log ((M : ℝ) + 1) := by
      have hu := sum_Icc_inv_le_one_add_log N
      have hl := log_add_one_le_sum_Icc_inv M
      linarith
    have hN_lt : (N : ℝ) < ((M : ℝ) + 1) * (K : ℝ) := by
      have hnat : N < (M + 1) * K := by
        have := Nat.lt_mul_div_succ N hK_pos
        simpa [M, Nat.mul_comm] using this
      exact_mod_cast hnat
    have hK_le : (K : ℝ) ≤ Real.exp (Real.log N / Real.log (Real.log N)) :=
      Nat.floor_le (Real.exp_nonneg _)
    have hlog_diff : Real.log N - Real.log ((M : ℝ) + 1) ≤ Real.log N / Real.log (Real.log N) := by
      have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hdiv : (N : ℝ) / ((M : ℝ) + 1) ≤ Real.exp (Real.log N / Real.log (Real.log N)) := by
        rw [div_le_iff₀ hM1_pos]
        exact hN_lt.le.trans ((mul_le_mul_of_nonneg_left hK_le hM1_pos.le).trans_eq (mul_comm _ _))
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) / ((M : ℝ) + 1)) hdiv
      rwa [Real.log_div (by positivity) hM1_pos.ne', Real.log_exp] at hlog
    have hsum_le : ∑ n ∈ A_high, (n : ℝ)⁻¹ ≤ ∑ n ∈ Finset.Icc (M + 1) N, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h1_le_ratio : (1 : ℝ) ≤ Real.log N / Real.log (Real.log N) := by
      rw [le_div_iff₀ hll_pos, one_mul]
      exact (Real.log_le_sub_one_of_pos hlogN_pos).trans (by linarith)
    linarith
  have hlow : ∑ n ∈ A_low, (n : ℝ)⁻¹ ≤ 4 * (k : ℝ) * (Real.log N / Real.log (Real.log N)) := by
    have hinner : ∀ n ∈ A_low,
        (1 / 2 : ℝ) * Real.log (Real.log N) ≤
          ∑ p ∈ (Nat.primesLE K).filter (fun p => ¬ p ∣ n), (p : ℝ)⁻¹ := by
      intro n hn
      have hnA : n ∈ A := (Finset.mem_filter.mp hn).1
      have hnIcc := Finset.mem_Icc.mp (hA hnA)
      have hsplit_p : (∑ p ∈ (Nat.primesLE K).filter (fun p => ¬ p ∣ n), (p : ℝ)⁻¹) +
          (∑ p ∈ (Nat.primesLE K).filter (fun p => p ∣ n), (p : ℝ)⁻¹) =
          ∑ p ∈ Nat.primesLE K, (p : ℝ)⁻¹ := by
        rw [add_comm]
        exact Finset.sum_filter_add_sum_filter_not (Nat.primesLE K) (fun p => p ∣ n) _
      have hdvd_sub : (Nat.primesLE K).filter (fun p => p ∣ n) ⊆ n.primeFactors := by
        intro p hp
        rw [Finset.mem_filter] at hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp.1, hp.2, by omega⟩
      have hdvd_le : ∑ p ∈ (Nat.primesLE K).filter (fun p => p ∣ n), (p : ℝ)⁻¹ ≤
          Real.log (Real.log ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ)) + C₂ + 2 := by
        calc ∑ p ∈ (Nat.primesLE K).filter (fun p => p ∣ n), (p : ℝ)⁻¹
          _ ≤ ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hdvd_sub (fun _ _ _ => by positivity)
          _ ≤ Real.log (Real.log ((max 3 ⌈Real.log N⌉₊ : ℕ) : ℝ)) + C₂ + 2 :=
            sum_primeFactors_inv_le hN3 hnIcc.1 hnIcc.2 (fun m hm => (hM2 m hm).2)
      have hK_low := (hM2 K hK_ge3).1
      linarith
    set Pset := (A_low ×ˢ Nat.primesLE K).filter (fun np => ¬ np.2 ∣ np.1)
    have hdc_low : (1 / 2 : ℝ) * Real.log (Real.log N) * (∑ n ∈ A_low, (n : ℝ)⁻¹) ≤
        ∑ np ∈ Pset, ((np.1 : ℝ) * (np.2 : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      have hsum_eq : ∑ np ∈ Pset, ((np.1 : ℝ) * (np.2 : ℝ))⁻¹ =
          ∑ n ∈ A_low, (n : ℝ)⁻¹ * ∑ p ∈ (Nat.primesLE K).filter (fun p => ¬ p ∣ n), (p : ℝ)⁻¹ := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp [mul_comm]
      rw [hsum_eq]
      refine Finset.sum_le_sum fun n hn => ?_
      calc (1 / 2 : ℝ) * Real.log (Real.log N) * (n : ℝ)⁻¹
        _ = (n : ℝ)⁻¹ * ((1 / 2 : ℝ) * Real.log (Real.log N)) := by ring
        _ ≤ (n : ℝ)⁻¹ * ∑ p ∈ (Nat.primesLE K).filter (fun p => ¬ p ∣ n), (p : ℝ)⁻¹ := by
          gcongr; exact hinner n hn
    have hdc_high : ∑ np ∈ Pset, ((np.1 : ℝ) * (np.2 : ℝ))⁻¹ ≤ (k : ℝ) * (1 + Real.log N) := by
      have hmaps : ∀ np ∈ Pset, np.1 * np.2 ∈ Finset.Icc 1 N := by
        intro ⟨n, p⟩ hnp
        rw [Finset.mem_filter, Finset.mem_product] at hnp
        have hnM : n ≤ M := (Finset.mem_filter.mp hnp.1.1).2
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hnp.1.1).1)).1
        have hpK : p ≤ K := Nat.le_of_mem_primesLE hnp.1.2
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primesLE hnp.1.2).one_le
        refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hn1 hp1, ?_⟩
        exact (Nat.mul_le_mul hnM hpK).trans (Nat.div_mul_le_self N K)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      calc ∑ L ∈ Finset.Icc 1 N, ∑ np ∈ Pset.filter (fun np => np.1 * np.2 = L),
            ((np.1 : ℝ) * (np.2 : ℝ))⁻¹
        _ = ∑ L ∈ Finset.Icc 1 N,
            ((Pset.filter (fun np => np.1 * np.2 = L)).card : ℝ) * (L : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun L _ => ?_
          have hcongr : ∀ np ∈ Pset.filter (fun np => np.1 * np.2 = L),
              ((np.1 : ℝ) * (np.2 : ℝ))⁻¹ = (L : ℝ)⁻¹ := by
            intro np hnp
            have heq : np.1 * np.2 = L := (Finset.mem_filter.mp hnp).2
            rw [← Nat.cast_mul, heq]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ L ∈ Finset.Icc 1 N, (k : ℝ) * (L : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun L _ => ?_
          have hsub : Pset.filter (fun np => np.1 * np.2 = L) ⊆
              (A ×ˢ Nat.primesLE K).filter (fun np => ¬ np.2 ∣ np.1 ∧ np.1 * np.2 = L) := by
            intro np hnp
            simp only [Pset, A_low, Finset.mem_filter, Finset.mem_product] at hnp ⊢
            exact ⟨⟨hnp.1.1.1.1, hnp.1.1.2⟩, hnp.1.2, hnp.2⟩
          have hcard : (Pset.filter (fun np => np.1 * np.2 = L)).card ≤ k :=
            (Finset.card_le_card hsub).trans
              (le_of_lt (fiber_card_lt_of_not_hasEqualLcmTuple hA hfree L))
          gcongr
        _ = (k : ℝ) * ∑ L ∈ Finset.Icc 1 N, (L : ℝ)⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ (k : ℝ) * (1 + Real.log N) := by gcongr; exact sum_Icc_inv_le_one_add_log N
    have h1 : (1 / 2 : ℝ) * Real.log (Real.log N) * (∑ n ∈ A_low, (n : ℝ)⁻¹) ≤
        (k : ℝ) * (2 * Real.log N) := by
      have : (1 + Real.log N) ≤ 2 * Real.log N := by linarith
      nlinarith
    rw [← mul_div_assoc, le_div_iff₀ hll_pos]
    linarith
  linarith

/-! ### Section 4: Shared Lower-Bound Lifting Engine -/

private def HasEqualUnionTuple (k : ℕ) {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) : Prop :=
  ∃ T : Finset (Finset α), T ⊆ ℱ ∧ T.card = k ∧
    ∃ U : Finset α, ∀ A ∈ T, ∀ B ∈ T, A ≠ B → A ∪ B = U

private def IsAntichainFamily {α : Type*} (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ⊆ B → A = B

private lemma isAntichainFamily_of_uniform {α : Type*} {ℱ : Finset (Finset α)} {W : ℕ}
    (hunif : ∀ A ∈ ℱ, A.card = W) : IsAntichainFamily ℱ := by
  intro A hA B hB hsub
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hunif A hA, hunif B hB])

private def piToProdSet {m D : ℕ} (g : Fin m → Finset (Fin D)) : Finset (Fin m × Fin D) :=
  Finset.univ.biUnion fun t => (g t).image (fun j => (t, j))

private lemma mem_piToProdSet {m D : ℕ} (g : Fin m → Finset (Fin D)) (p : Fin m × Fin D) :
    p ∈ piToProdSet g ↔ p.2 ∈ g p.1 := by
  rcases p with ⟨t, j⟩
  simp [piToProdSet]

private lemma piToProdSet_injective {m D : ℕ} : Function.Injective (@piToProdSet m D) := by
  intro g₁ g₂ h
  funext t
  ext j
  have hmem := Finset.ext_iff.mp h (t, j)
  simpa [mem_piToProdSet] using hmem

private lemma card_piToProdSet_of_uniform {m D W : ℕ} (g : Fin m → Finset (Fin D))
    (hunif : ∀ t, (g t).card = W) : (piToProdSet g).card = m * W := by
  unfold piToProdSet
  rw [Finset.card_biUnion]
  · calc ∑ t : Fin m, ((g t).image (fun j => (t, j))).card
      _ = ∑ t : Fin m, (g t).card := by
        refine Finset.sum_congr rfl fun t _ => Finset.card_image_of_injective _ ?_
        intro j₁ j₂ hEq; exact (Prod.mk.inj hEq).2
      _ = ∑ _t : Fin m, W := Finset.sum_congr rfl fun t _ => hunif t
      _ = m * W := by simp
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

private def tensorPow {D : ℕ} (ℱ : Finset (Finset (Fin D))) (m : ℕ) :
    Finset (Finset (Fin m × Fin D)) :=
  (Fintype.piFinset (fun _ : Fin m => ℱ)).image piToProdSet

private lemma card_tensorPow {D : ℕ} (ℱ : Finset (Finset (Fin D))) (m : ℕ) :
    (tensorPow ℱ m).card = ℱ.card ^ m := by
  unfold tensorPow
  rw [Finset.card_image_of_injective _ piToProdSet_injective, Fintype.card_piFinset]
  simp

private lemma tensorPow_uniform {D W : ℕ} {ℱ : Finset (Finset (Fin D))}
    (hunif : ∀ A ∈ ℱ, A.card = W) (m : ℕ) :
    ∀ X ∈ tensorPow ℱ m, X.card = m * W := by
  intro X hX
  rcases Finset.mem_image.mp hX with ⟨g, hg, rfl⟩
  rw [Fintype.mem_piFinset] at hg
  exact card_piToProdSet_of_uniform g fun t => hunif (g t) (hg t)

private def sliceProd {m D : ℕ} (t : Fin m) (X : Finset (Fin m × Fin D)) : Finset (Fin D) :=
  (X.filter (fun p => p.1 = t)).image Prod.snd

private lemma mem_sliceProd {m D : ℕ} (t : Fin m) (X : Finset (Fin m × Fin D)) (j : Fin D) :
    j ∈ sliceProd t X ↔ (t, j) ∈ X := by
  simp only [sliceProd, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨t', j'⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro hmem; exact ⟨(t, j), ⟨hmem, rfl⟩, rfl⟩

private lemma sliceProd_piToProdSet {m D : ℕ} (t : Fin m) (g : Fin m → Finset (Fin D)) :
    sliceProd t (piToProdSet g) = g t := by
  ext j; rw [mem_sliceProd, mem_piToProdSet]

private lemma sliceProd_union {m D : ℕ} (t : Fin m) (X Y : Finset (Fin m × Fin D)) :
    sliceProd t (X ∪ Y) = sliceProd t X ∪ sliceProd t Y := by
  ext j; simp [mem_sliceProd]

private lemma tensorPow_not_hasEqualUnionTuple {k D : ℕ} (hk : 2 ≤ k)
    {ℱ : Finset (Finset (Fin D))} (hanti : IsAntichainFamily ℱ)
    (hfree : ¬ HasEqualUnionTuple k ℱ) (m : ℕ) :
    ¬ HasEqualUnionTuple k (tensorPow ℱ m) := by
  rintro ⟨T, hT, hcard, U, hU⟩
  have h1lt : 1 < T.card := by omega
  obtain ⟨X₀, hX₀, Y₀, hY₀, hXY₀⟩ := Finset.one_lt_card.mp h1lt
  have hmem_slice : ∀ X ∈ T, ∀ t : Fin m, sliceProd t X ∈ ℱ := by
    intro X hX t
    rcases Finset.mem_image.mp (hT hX) with ⟨g, hg, rfl⟩
    rw [Fintype.mem_piFinset] at hg
    rw [sliceProd_piToProdSet]; exact hg t
  have hex_t : ∃ t : Fin m, sliceProd t X₀ ≠ sliceProd t Y₀ := by
    by_contra hall
    push Not at hall
    apply hXY₀
    ext ⟨t, j⟩
    have := Finset.ext_iff.mp (hall t) j
    simpa [mem_sliceProd] using this
  obtain ⟨t, ht⟩ := hex_t
  have hinj : Set.InjOn (sliceProd t) (T : Set (Finset (Fin m × Fin D))) := by
    intro X₁ hX₁ X₂ hX₂ heq
    by_contra hne
    have hU_eq : sliceProd t U = sliceProd t X₁ := by
      rw [← hU X₁ hX₁ X₂ hX₂ hne, sliceProd_union, heq, Finset.union_idempotent]
    have hall_eq : ∀ X ∈ T, sliceProd t X = sliceProd t X₁ := by
      intro X hX
      by_cases hXX₁ : X = X₁
      · subst hXX₁; rfl
      · have hsub : sliceProd t X ⊆ sliceProd t X₁ := by
          rw [← hU_eq, ← hU X hX X₁ hX₁ hXX₁, sliceProd_union]
          exact Finset.subset_union_left
        exact hanti _ (hmem_slice X hX t) _ (hmem_slice X₁ hX₁ t) hsub
    exact ht ((hall_eq X₀ hX₀).trans (hall_eq Y₀ hY₀).symm)
  refine hfree ⟨T.image (sliceProd t), ?_, ?_, sliceProd t U, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨X, hX, rfl⟩
    exact hmem_slice X hX t
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨X, hX, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨Y, hY, rfl⟩
    have hXY : X ≠ Y := fun h => hAB (congrArg (sliceProd t) h)
    rw [← sliceProd_union, hU X hX Y hY hXY]

private lemma exists_prefix_harmonic (l : List ℕ) (s η : ℝ) (hs : 0 < s) (_hη : 0 < η)
    (hsmall : ∀ p ∈ l, (p : ℝ)⁻¹ ≤ η)
    (hsum : s ≤ (l.map (fun (p : ℕ) => (p : ℝ)⁻¹)).sum) :
    ∃ pref rest : List ℕ, l = pref ++ rest ∧
      s ≤ (pref.map (fun (p : ℕ) => (p : ℝ)⁻¹)).sum ∧
      (pref.map (fun (p : ℕ) => (p : ℝ)⁻¹)).sum < s + η := by
  induction l generalizing s with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hsum
    linarith
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    by_cases ha : s ≤ (a : ℝ)⁻¹
    · refine ⟨[a], t, rfl, by simpa using ha, ?_⟩
      have ha_le : (a : ℝ)⁻¹ ≤ η := hsmall a List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith
    · push Not at ha
      have hs' : 0 < s - (a : ℝ)⁻¹ := by linarith
      have hsum' : s - (a : ℝ)⁻¹ ≤ (t.map (fun (p : ℕ) => (p : ℝ)⁻¹)).sum := by linarith
      have hsmall' : ∀ p ∈ t, (p : ℝ)⁻¹ ≤ η := fun p hp => hsmall p (List.mem_cons_of_mem a hp)
      obtain ⟨pref, rest, hcat, hge, hlt⟩ := ih (s - (a : ℝ)⁻¹) hs' hsmall' hsum'
      refine ⟨a :: pref, rest, by simp [hcat], ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; linarith
      · simp only [List.map_cons, List.sum_cons]; linarith

private lemma partition_list_harmonic (l : List ℕ) (hl : l.Nodup) (s η : ℝ)
    (hs : 0 < s) (hη : 0 < η) (hsmall : ∀ p ∈ l, (p : ℝ)⁻¹ ≤ η)
    (L : ℕ) (hsum : (L : ℝ) * (s + η) ≤ (l.map (fun (p : ℕ) => (p : ℝ)⁻¹)).sum) :
    ∃ buckets : Fin L → Finset ℕ,
      (∀ i p, p ∈ buckets i → p ∈ l) ∧
      Pairwise (fun i j => Disjoint (buckets i) (buckets j)) ∧
      ∀ i, s ≤ ∑ p ∈ buckets i, (p : ℝ)⁻¹ := by
  induction L generalizing l with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ L ih =>
    have hs_le : s ≤ (l.map (fun (p : ℕ) => (p : ℝ)⁻¹)).sum := by
      have hL : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
      nlinarith
    obtain ⟨pref, rest, hcat, hpref_ge, hpref_lt⟩ :=
      exists_prefix_harmonic l s η hs hη hsmall hs_le
    rw [hcat] at hl hsum hsmall
    have hnodup := List.nodup_append.mp hl
    have hrest_sum : (L : ℝ) * (s + η) ≤ (rest.map (fun (p : ℕ) => (p : ℝ)⁻¹)).sum := by
      rw [List.map_append, List.sum_append] at hsum
      push_cast at hsum
      linarith
    have hrest_small : ∀ p ∈ rest, (p : ℝ)⁻¹ ≤ η :=
      fun p hp => hsmall p (List.mem_append_right pref hp)
    obtain ⟨bRest, hb_sub, hb_disj, hb_sum⟩ := ih rest hnodup.2.1 hrest_small hrest_sum
    refine ⟨Fin.cons pref.toFinset bRest, ?_, ?_, ?_⟩
    · intro i p hp
      refine Fin.cases ?_ (fun j => ?_) i hp
      · intro hp'
        rw [hcat]
        exact List.mem_append_left rest (List.mem_toFinset.mp hp')
      · intro hp'
        rw [hcat]
        exact List.mem_append_right pref (hb_sub j p hp')
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
        dsimp only
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hnodup.2.2 p (List.mem_toFinset.mp hp₁) p (hb_sub j' p hp₂) rfl
      · refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j
        · dsimp only
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hnodup.2.2 p (List.mem_toFinset.mp hp₂) p (hb_sub i' p hp₁) rfl
        · exact hb_disj (fun hEq => h (congrArg Fin.succ hEq))
    · intro i
      refine Fin.cases ?_ (fun j => hb_sum j) i
      simpa [List.sum_toFinset _ hnodup.1] using hpref_ge

private lemma prime_dvd_prod_bucket_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Finset ℕ}
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    {S : Finset ι} {g : (i : S) → ℕ} (hg : ∀ i : S, g i ∈ P i.1)
    {i₀ : ι} {p : ℕ} (hp : p ∈ P i₀) :
    p ∣ (∏ i : S, g i) ↔ ∃ hi : i₀ ∈ S, g ⟨i₀, hi⟩ = p := by
  have hp_prime : p.Prime := hprime i₀ p hp
  constructor
  · intro hdvd
    rw [hp_prime.prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨j, _, hj_dvd⟩
    have hgj_prime : (g j).Prime := hprime j.1 (g j) (hg j)
    have hp_eq : p = g j := (Nat.prime_dvd_prime_iff_eq hp_prime hgj_prime).mp hj_dvd
    have hi_eq : i₀ = j.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hp (hp_eq ▸ hg j)
    subst hi_eq
    exact ⟨j.2, hp_eq.symm⟩
  · rintro ⟨hi, rfl⟩
    exact Finset.dvd_prod_of_mem g (Finset.mem_univ (⟨i₀, hi⟩ : S))

private lemma prime_bucket_lifting {k N W : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hk : 3 ≤ k)
    {ℱ : Finset (Finset ι)} (hunif : ∀ S ∈ ℱ, S.card = W)
    (hfree : ¬ HasEqualUnionTuple k ℱ)
    {P : ι → Finset ℕ} (X : ℕ) (hXW : X ^ W ≤ N)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime ∧ p ≤ X)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    {s : ℝ} (hs : 0 ≤ s) (hsum : ∀ i, s ≤ ∑ p ∈ P i, (p : ℝ)⁻¹) :
    (ℱ.card : ℝ) * s ^ W ≤ f k N := by
  classical
  have hprime' : ∀ i, ∀ p ∈ P i, p.Prime := fun i p hp => (hprime i p hp).1
  let block : Finset ι → Finset ℕ := fun S =>
    (Fintype.piFinset (fun i : S => P i.1)).image (fun g => ∏ i : S, g i)
  let A : Finset ℕ := ℱ.biUnion block
  let supp : ℕ → Finset ι := fun n => Finset.univ.filter (fun i => ∃ p ∈ P i, p ∣ n)
  have hsupp_block : ∀ (S : Finset ι) (g : (i : S) → ℕ), (∀ i, g i ∈ P i.1) →
      supp (∏ i : S, g i) = S := by
    intro S g hg
    ext i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, hdvd⟩
      exact ((prime_dvd_prod_bucket_iff hprime' hdisj hg hp).mp hdvd).1
    · intro hi
      exact ⟨g ⟨i, hi⟩, hg ⟨i, hi⟩, Finset.dvd_prod_of_mem g (Finset.mem_univ (⟨i, hi⟩ : S))⟩
  have hA_sub : A ⊆ Finset.Icc 1 N := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨S, hS, hnb⟩
    rcases Finset.mem_image.mp hnb with ⟨g, hg, rfl⟩
    rw [Fintype.mem_piFinset] at hg
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Finset.prod_pos fun i _ => (hprime' i.1 (g i) (hg i)).pos
    · calc ∏ i : S, g i
        _ ≤ ∏ _i : S, X := Finset.prod_le_prod fun i _ => (hprime i.1 (g i) (hg i)).2
        _ = X ^ S.card := by simp
        _ = X ^ W := by rw [hunif S hS]
        _ ≤ N := hXW
  have hblock_disj : Set.PairwiseDisjoint (ℱ : Set (Finset ι)) block := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_image.mp hn₁ with ⟨g₁, hg₁, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨g₂, hg₂, heq⟩
    rw [Fintype.mem_piFinset] at hg₁ hg₂
    have h1 := hsupp_block S₁ g₁ hg₁
    have h2 := hsupp_block S₂ g₂ hg₂
    rw [heq] at h2
    exact hne (h1.symm.trans h2)
  have hprod_inj : ∀ S : Finset ι,
      Set.InjOn (fun g : (i : S) → ℕ => ∏ i : S, g i)
        (Fintype.piFinset (fun i : S => P i.1) : Set ((i : S) → ℕ)) := by
    intro S g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hg₁ hg₂
    dsimp only at heq
    funext i
    have hdvd : g₁ i ∣ ∏ j : S, g₂ j := by
      rw [← heq]
      exact Finset.dvd_prod_of_mem g₁ (Finset.mem_univ i)
    obtain ⟨_, hEq⟩ := (prime_dvd_prod_bucket_iff hprime' hdisj hg₂ (hg₁ i)).mp hdvd
    exact hEq.symm
  have hA_free : ¬ HasEqualLcmTuple k A := by
    rintro ⟨T, hTA, hTcard, L₀, hL₀⟩
    have hclaim1 : ∀ p, p.Prime → ∀ a ∈ T, p ∣ a →
        ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ¬ p ∣ b → ¬ p ∣ c → False := by
      intro p hp a ha hpa b hb c hc hbc hnb hnc
      have hL_eq : Nat.lcm b c = L₀ := hL₀ b hb c hc hbc
      have hp_dvd_L : p ∣ L₀ := by
        by_cases hab : a = b
        · subst hab; exact absurd hpa hnb
        · rw [← hL₀ a ha b hb hab]
          exact dvd_trans hpa (Nat.dvd_lcm_left a b)
      rw [← hL_eq] at hp_dvd_L
      have hp_dvd_mul : p ∣ b * c := dvd_trans hp_dvd_L (Nat.lcm_dvd_mul b c)
      rcases hp.dvd_mul.mp hp_dvd_mul with h | h
      · exact hnb h
      · exact hnc h
    have huniq_prime : ∀ a ∈ T, ∀ i, ∀ p₁ ∈ P i, ∀ p₂ ∈ P i, p₁ ∣ a → p₂ ∣ a → p₁ = p₂ := by
      intro a ha i p₁ hp₁ p₂ hp₂ hd₁ hd₂
      rcases Finset.mem_biUnion.mp (hTA ha) with ⟨S, _, hnb⟩
      rcases Finset.mem_image.mp hnb with ⟨g, hg, rfl⟩
      rw [Fintype.mem_piFinset] at hg
      obtain ⟨_, hEq₁⟩ := (prime_dvd_prod_bucket_iff hprime' hdisj hg hp₁).mp hd₁
      obtain ⟨_, hEq₂⟩ := (prime_dvd_prod_bucket_iff hprime' hdisj hg hp₂).mp hd₂
      exact hEq₁.symm.trans hEq₂
    have hclaim2 : ∀ a ∈ T, ∀ b ∈ T, ∀ i, ∀ p₁ ∈ P i, ∀ p₂ ∈ P i, p₁ ∣ a → p₂ ∣ b → p₁ = p₂ := by
      intro a ha b hb i p₁ hp₁ p₂ hp₂ hd₁ hd₂
      by_contra hne
      have hnb₁ : ¬ p₁ ∣ b := fun h => hne (huniq_prime b hb i p₁ hp₁ p₂ hp₂ h hd₂)
      have hna₂ : ¬ p₂ ∣ a := fun h => hne (huniq_prime a ha i p₁ hp₁ p₂ hp₂ hd₁ h)
      have hcard_er : 1 ≤ ((T.erase a).erase b).card := by
        have h1 : (T.erase a).card = k - 1 := by rw [Finset.card_erase_of_mem ha, hTcard]
        have h2 : (T.erase a).card - 1 ≤ ((T.erase a).erase b).card := Finset.pred_card_le_card_erase
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_er
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcT : c ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have hpc₁ : p₁ ∣ c := by
        by_contra hnc₁
        exact hclaim1 p₁ (hprime' i p₁ hp₁) a ha hd₁ b hb c hcT hcb.symm hnb₁ hnc₁
      have hnc₂ : ¬ p₂ ∣ c := fun h => hne (huniq_prime c hcT i p₁ hp₁ p₂ hp₂ hpc₁ h)
      exact hclaim1 p₂ (hprime' i p₂ hp₂) b hb hd₂ a ha c hcT hca.symm hna₂ hnc₂
    have hinj_supp : Set.InjOn supp (T : Set ℕ) := by
      intro a ha b hb hEq
      rcases Finset.mem_biUnion.mp (hTA ha) with ⟨Sa, _, hna⟩
      rcases Finset.mem_image.mp hna with ⟨ga, hga, rfl⟩
      rcases Finset.mem_biUnion.mp (hTA hb) with ⟨Sb, _, hnb⟩
      rcases Finset.mem_image.mp hnb with ⟨gb, hgb, rfl⟩
      rw [Fintype.mem_piFinset] at hga hgb
      have hSa : supp (∏ i : Sa, ga i) = Sa := hsupp_block Sa ga hga
      have hSb : supp (∏ i : Sb, gb i) = Sb := hsupp_block Sb gb hgb
      have hSS : Sa = Sb := by rw [← hSa, ← hSb, hEq]
      subst hSS
      congr 1
      funext i
      exact hclaim2 _ ha _ hb i.1 (ga i) (hga i) (gb i) (hgb i)
        (Finset.dvd_prod_of_mem ga (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem gb (Finset.mem_univ i))
    refine hfree ⟨T.image supp, ?_, ?_, supp L₀, ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨a, ha, rfl⟩
      rcases Finset.mem_biUnion.mp (hTA ha) with ⟨Sa, hSa, hna⟩
      rcases Finset.mem_image.mp hna with ⟨ga, hga, rfl⟩
      rw [Fintype.mem_piFinset] at hga
      rwa [hsupp_block Sa ga hga]
    · rw [Finset.card_image_of_injOn hinj_supp, hTcard]
    · intro S₁ hS₁ S₂ hS₂ hne
      rcases Finset.mem_image.mp hS₁ with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hne (congrArg supp h)
      ext i
      simp only [supp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hL₀ a ha b hb hab]
      constructor
      · rintro (⟨p, hp, hpa⟩ | ⟨p, hp, hpb⟩)
        · exact ⟨p, hp, dvd_trans hpa (Nat.dvd_lcm_left a b)⟩
        · exact ⟨p, hp, dvd_trans hpb (Nat.dvd_lcm_right a b)⟩
      · rintro ⟨p, hp, hpL⟩
        have hmul : p ∣ a * b := dvd_trans hpL (Nat.lcm_dvd_mul a b)
        rcases (hprime' i p hp).dvd_mul.mp hmul with h | h
        · exact Or.inl ⟨p, hp, h⟩
        · exact Or.inr ⟨p, hp, h⟩
  have hsum_A : (ℱ.card : ℝ) * s ^ W ≤ ∑ n ∈ A, (n : ℝ)⁻¹ := by
    rw [Finset.sum_biUnion hblock_disj]
    calc (ℱ.card : ℝ) * s ^ W
      _ = ∑ _S ∈ ℱ, s ^ W := by simp
      _ ≤ ∑ S ∈ ℱ, ∑ n ∈ block S, (n : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun S hS => ?_
        dsimp only [block]
        rw [Finset.sum_image (hprod_inj S)]
        have hprod_inv : ∀ g : (i : S) → ℕ, ((∏ i : S, g i : ℕ) : ℝ)⁻¹ = ∏ i : S, (g i : ℝ)⁻¹ := by
          intro g; rw [Nat.cast_prod, Finset.prod_inv_distrib]
        simp_rw [hprod_inv]
        rw [← Finset.prod_univ_sum (fun i : S => P i.1) (fun _ p => (p : ℝ)⁻¹)]
        calc s ^ W = s ^ S.card := by rw [hunif S hS]
          _ = ∏ _i : S, s := by simp
          _ ≤ ∏ i : S, ∑ p ∈ P i.1, (p : ℝ)⁻¹ := by gcongr with i _; exact hsum i.1
  exact hsum_A.trans (sum_le_f_aux hA_sub hA_free)

private lemma lifting_params_pointwise (D W N P₀ : ℕ) (hD : 1 ≤ D) (hW : 1 ≤ W)
    (s M δ C₂ γ η B : ℝ) (hs : 0 < s) (hM : 1 < M) (hδ : 0 < δ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hη_pos : 0 < η)
    (hB_eq : B = (W : ℝ) / ((D : ℝ) * s))
    (hrate : Real.log M / ((D : ℝ) * s) - δ / 2 ≤ ((1 - γ) * Real.log M) / ((D : ℝ) * (s + η)))
    (hN100 : 100 ≤ N)
    (hll_ge10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hll_C : (4 / γ) * (|Real.log (2 * B)| + |C₂| + (P₀ : ℝ) + 4) ≤ Real.log (Real.log (N : ℝ)))
    (hll_m : 4 * (D : ℝ) * (s + η) ≤ Real.log (Real.log (N : ℝ)))
    (hll_δ : 4 * Real.log M / δ ≤ Real.log (Real.log (N : ℝ)))
    (h20 : 20 * B ≤ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))
    (hlll_small : Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)) < γ / 4) :
    let m : ℕ := ⌊((1 - γ) * Real.log (Real.log (N : ℝ))) / ((D : ℝ) * (s + η))⌋₊
    let X : ℕ := ⌊(N : ℝ) ^ (1 / ((m * W : ℕ) : ℝ))⌋₊
    1 ≤ m ∧ 3 ≤ X ∧ X ^ (m * W) ≤ N ∧
    ((m * D : ℕ) : ℝ) * (s + η) ≤ Real.log (Real.log (X : ℝ)) - C₂ - (P₀ : ℝ) ∧
    Real.log (N : ℝ) ^ (Real.log M / ((D : ℝ) * s) - δ) ≤ M ^ m := by
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  have hD_pos : (0 : ℝ) < D := by positivity
  have hW_pos : (0 : ℝ) < W := by positivity
  have hB_pos : 0 < B := by rw [hB_eq]; exact div_pos hW_pos (mul_pos hD_pos hs)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  dsimp only
  set m : ℕ := ⌊((1 - γ) * Real.log (Real.log (N : ℝ))) / ((D : ℝ) * (s + η))⌋₊
  have hm_ge1 : 1 ≤ m := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div (mul_pos hD_pos (by linarith))]
    nlinarith
  have hm_le_real : (m : ℝ) ≤ ((1 - γ) * Real.log (Real.log (N : ℝ))) / ((D : ℝ) * (s + η)) :=
    Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hll_pos.le) (mul_pos hD_pos (by linarith)).le)
  have hm_ge_real : ((1 - γ) * Real.log (Real.log (N : ℝ))) / ((D : ℝ) * (s + η)) - 1 < (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (((1 - γ) * Real.log (Real.log (N : ℝ))) / ((D : ℝ) * (s + η)))]
  have hmW_pos : 0 < m * W := Nat.mul_pos hm_ge1 hW
  have hmW_le : ((m * W : ℕ) : ℝ) ≤ B * Real.log (Real.log (N : ℝ)) := by
    rw [Nat.cast_mul]
    have h1 : (m : ℝ) ≤ Real.log (Real.log (N : ℝ)) / ((D : ℝ) * s) := by
      refine hm_le_real.trans ?_
      rw [div_le_div_iff₀ (mul_pos hD_pos (by linarith)) (mul_pos hD_pos hs)]
      have hsub : (1 - γ) * s ≤ s + η := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsub (mul_pos hD_pos hll_pos).le
      linarith
    calc (m : ℝ) * (W : ℝ) ≤ (Real.log (Real.log (N : ℝ)) / ((D : ℝ) * s)) * (W : ℝ) := by gcongr
      _ = B * Real.log (Real.log (N : ℝ)) := by rw [hB_eq]; ring
  set X : ℕ := ⌊(N : ℝ) ^ (1 / ((m * W : ℕ) : ℝ))⌋₊
  have hXW_le : X ^ (m * W) ≤ N := by
    have h1 : (X : ℝ) ≤ (N : ℝ) ^ (1 / ((m * W : ℕ) : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    have h2 : (X : ℝ) ^ (m * W) ≤ (N : ℝ) := by
      calc (X : ℝ) ^ (m * W)
        _ ≤ ((N : ℝ) ^ (1 / ((m * W : ℕ) : ℝ))) ^ (m * W) := by gcongr
        _ = ((N : ℝ) ^ (1 / ((m * W : ℕ) : ℝ))) ^ ((m * W : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        _ = (N : ℝ) ^ ((1 / ((m * W : ℕ) : ℝ)) * ((m * W : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul hN_pos.le]
        _ = (N : ℝ) ^ (1 : ℝ) := by
          have hne : ((m * W : ℕ) : ℝ) ≠ 0 := by positivity
          rw [one_div_mul_cancel hne]
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast h2
  set z : ℝ := Real.log (N : ℝ) / ((m * W : ℕ) : ℝ)
  have hz_ge : Real.log (N : ℝ) / (B * Real.log (Real.log (N : ℝ))) ≤ z :=
    div_le_div_of_nonneg_left hlogN_pos.le (by positivity) hmW_le
  have hz_ge20 : 20 ≤ z := by
    have h1 : 20 ≤ Real.log (N : ℝ) / (B * Real.log (Real.log (N : ℝ))) := by
      rw [le_div_iff₀ (mul_pos hB_pos hll_pos)]
      have := (le_div_iff₀ hll_pos).mp h20
      linarith
    linarith
  have hNrpow_eq : (N : ℝ) ^ (1 / ((m * W : ℕ) : ℝ)) = Real.exp z := by
    rw [Real.rpow_def_of_pos hN_pos]
    congr 1; dsimp only [z]; ring
  have hexpz_ge : (100 : ℝ) ≤ Real.exp z := by
    have h1 : Real.exp 10 ≤ Real.exp z := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      calc (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := by gcongr
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (100 : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num]
  have hX_ge3 : 3 ≤ X := Nat.le_floor (by rw [hNrpow_eq]; norm_num; linarith)
  have hX_ge_half : Real.exp z / 2 ≤ (X : ℝ) := by
    have hlt : (N : ℝ) ^ (1 / ((m * W : ℕ) : ℝ)) < (X : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hNrpow_eq] at hlt
    linarith
  have hlogX_ge : z / 2 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (z / 2) ≤ Real.exp z / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp (z / 2) := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact this.trans (Real.exp_le_exp.mpr (by linarith))
      have h3 : Real.exp (z / 2) * Real.exp (z / 2) = Real.exp z := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (z / 2)]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (h1.trans hX_ge_half)
  have hloglogX_ge : Real.log (Real.log (N : ℝ)) - Real.log (Real.log (Real.log (N : ℝ))) -
      |Real.log (2 * B)| ≤ Real.log (Real.log (X : ℝ)) := by
    have h1 : Real.log (N : ℝ) / (2 * B * Real.log (Real.log (N : ℝ))) ≤ Real.log (X : ℝ) := by
      have hdiv : Real.log (N : ℝ) / (2 * B * Real.log (Real.log (N : ℝ))) =
          (Real.log (N : ℝ) / (B * Real.log (Real.log (N : ℝ)))) / 2 := by ring
      rw [hdiv]; linarith
    have h2 : Real.log (Real.log (N : ℝ) / (2 * B * Real.log (Real.log (N : ℝ)))) ≤
        Real.log (Real.log (X : ℝ)) := Real.log_le_log (by positivity) h1
    rw [Real.log_div hlogN_pos.ne' (by positivity),
      Real.log_mul (by positivity) hll_pos.ne'] at h2
    have habs : Real.log (2 * B) ≤ |Real.log (2 * B)| := le_abs_self _
    linarith
  have hmD_bound : ((m * D : ℕ) : ℝ) * (s + η) ≤ Real.log (Real.log (X : ℝ)) - C₂ - (P₀ : ℝ) := by
    have hlll_bound : Real.log (Real.log (Real.log (N : ℝ))) ≤ (γ / 4) * Real.log (Real.log (N : ℝ)) := by
      have hlt : Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)) < γ / 4 := hlll_small
      exact ((div_lt_iff₀ hll_pos).mp hlt).le
    have hconst_bound : |Real.log (2 * B)| + |C₂| + (P₀ : ℝ) ≤ (γ / 4) * Real.log (Real.log (N : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_left hll_C (show (0 : ℝ) ≤ γ / 4 by positivity)
      have h4 : (γ / 4) * ((4 / γ) * (|Real.log (2 * B)| + |C₂| + (P₀ : ℝ) + 4)) =
          |Real.log (2 * B)| + |C₂| + (P₀ : ℝ) + 4 := by field_simp
      linarith
    have hmD_le : ((m * D : ℕ) : ℝ) * (s + η) ≤ (1 - γ) * Real.log (Real.log (N : ℝ)) := by
      rw [Nat.cast_mul]
      have h1 := (le_div_iff₀ (mul_pos hD_pos (by linarith))).mp hm_le_real
      linarith
    have hC₂_le : C₂ ≤ |C₂| := le_abs_self C₂
    have hγ_ll : 0 ≤ γ * Real.log (Real.log (N : ℝ)) := mul_nonneg hγ_pos.le hll_pos.le
    linarith
  have hpow_le : Real.log (N : ℝ) ^ (Real.log M / ((D : ℝ) * s) - δ) ≤ M ^ m := by
    have hexp_le : (Real.log M / ((D : ℝ) * s) - δ) * Real.log (Real.log (N : ℝ)) ≤
        (m : ℝ) * Real.log M := by
      have h1 : (Real.log M / ((D : ℝ) * s) - δ / 2) * Real.log (Real.log (N : ℝ)) - Real.log M ≤
          (m : ℝ) * Real.log M := by
        have h2 : (((1 - γ) * Real.log (Real.log (N : ℝ))) / ((D : ℝ) * (s + η)) - 1) * Real.log M ≤
            (m : ℝ) * Real.log M := by gcongr
        have h3 : (((1 - γ) * Real.log (Real.log (N : ℝ))) / ((D : ℝ) * (s + η))) * Real.log M =
            (((1 - γ) * Real.log M) / ((D : ℝ) * (s + η))) * Real.log (Real.log (N : ℝ)) := by ring
        have h4 : (Real.log M / ((D : ℝ) * s) - δ / 2) * Real.log (Real.log (N : ℝ)) ≤
            (((1 - γ) * Real.log M) / ((D : ℝ) * (s + η))) * Real.log (Real.log (N : ℝ)) := by gcongr
        linarith
      have h2 : Real.log M ≤ (δ / 2) * Real.log (Real.log (N : ℝ)) := by
        have := (div_le_iff₀ hδ).mp hll_δ
        linarith
      linarith
    rw [Real.rpow_def_of_pos hlogN_pos]
    calc Real.exp (Real.log (Real.log (N : ℝ)) * (Real.log M / ((D : ℝ) * s) - δ))
      _ = Real.exp ((Real.log M / ((D : ℝ) * s) - δ) * Real.log (Real.log (N : ℝ))) := by rw [mul_comm]
      _ ≤ Real.exp ((m : ℝ) * Real.log M) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp (Real.log M)) ^ m := by rw [Real.exp_nat_mul]
      _ = M ^ m := by rw [Real.exp_log (by linarith)]
  exact ⟨hm_ge1, hX_ge3, hXW_le, hmD_bound, hpow_le⟩

private lemma eventually_lifting_params (D W : ℕ) (hD : 1 ≤ D) (hW : 1 ≤ W)
    (s M δ C₂ : ℝ) (hs : 0 < s) (hM : 1 < M) (hδ : 0 < δ) :
    ∃ γ η : ℝ, ∃ P₀ : ℕ, 0 < γ ∧ 0 < η ∧
      (∀ p : ℕ, P₀ ≤ p → (p : ℝ)⁻¹ ≤ η) ∧
      ∀ᶠ N : ℕ in atTop,
        let m : ℕ := ⌊((1 - γ) * Real.log (Real.log (N : ℝ))) / ((D : ℝ) * (s + η))⌋₊
        let X : ℕ := ⌊(N : ℝ) ^ (1 / ((m * W : ℕ) : ℝ))⌋₊
        1 ≤ m ∧ 3 ≤ X ∧ X ^ (m * W) ≤ N ∧
        ((m * D : ℕ) : ℝ) * (s + η) ≤ Real.log (Real.log (X : ℝ)) - C₂ - (P₀ : ℝ) ∧
        Real.log (N : ℝ) ^ (Real.log M / ((D : ℝ) * s) - δ) ≤ M ^ m := by
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM
  have hD_pos : (0 : ℝ) < D := by positivity
  set α : ℝ := Real.log M / ((D : ℝ) * s)
  have hα_pos : 0 < α := div_pos hlogM_pos (mul_pos hD_pos hs)
  set γ : ℝ := min (1 / 4) (δ / (8 * α))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hγ_le : γ ≤ 1 / 4 := min_le_left _ _
  have hγ_δ : γ ≤ δ / (8 * α) := min_le_right _ _
  set η : ℝ := s * γ
  have hη_pos : 0 < η := mul_pos hs hγ_pos
  set P₀ : ℕ := ⌈η⁻¹⌉₊ + 2
  refine ⟨γ, η, P₀, hγ_pos, hη_pos, ?_, ?_⟩
  · intro p hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have h1 : η⁻¹ ≤ (p : ℝ) :=
      (Nat.le_ceil η⁻¹).trans (by exact_mod_cast (by omega : ⌈η⁻¹⌉₊ ≤ p))
    exact (inv_le_comm₀ hp_pos hη_pos).mpr h1
  have hrate : Real.log M / ((D : ℝ) * s) - δ / 2 ≤ ((1 - γ) * Real.log M) / ((D : ℝ) * (s + η)) := by
    have hsη : s + η = s * (1 + γ) := by dsimp only [η]; ring
    rw [hsη]
    have h1 : ((1 - γ) * Real.log M) / ((D : ℝ) * (s * (1 + γ))) = α * ((1 - γ) / (1 + γ)) := by
      dsimp only [α]; field_simp
    rw [h1]
    have h2 : 1 - 2 * γ ≤ (1 - γ) / (1 + γ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h3 : 2 * γ * α ≤ δ / 4 := by
      have : γ * (8 * α) ≤ δ := (le_div_iff₀ (by positivity)).mp hγ_δ
      linarith
    change α - δ / 2 ≤ α * ((1 - γ) / (1 + γ))
    nlinarith
  set B : ℝ := (W : ℝ) / ((D : ℝ) * s)
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop := tendsto_log_log_nat
  have hlll_div : Tendsto (fun N : ℕ =>
      Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ))) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h0.comp hll
  have hlog_div : Tendsto (fun N : ℕ =>
      Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) atTop atTop := by
    have h0 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x / x)⁻¹) atTop atTop := by
        refine Tendsto.inv_tendsto_nhdsGT_zero ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero, ?_⟩
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
      rw [inv_div]
    exact h0.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [
    eventually_ge_atTop 100,
    hll.eventually_ge_atTop (max 10 (max ((4 / γ) * (|Real.log (2 * B)| + |C₂| + (P₀ : ℝ) + 4))
      (max (4 * (D : ℝ) * (s + η)) (4 * Real.log M / δ)))),
    hlog_div.eventually_ge_atTop (max 20 (20 * B)),
    hlll_div.eventually (gt_mem_nhds (show (0 : ℝ) < γ / 4 by positivity))
  ] with N hN100 hll_big hld_big hlll_small
  exact lifting_params_pointwise D W N P₀ hD hW s M δ C₂ γ η B hs hM hδ hγ_pos hγ_le hη_pos
    rfl hrate hN100
    ((le_max_left _ _).trans hll_big)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hll_big))
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hll_big)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hll_big)))
    ((le_max_right _ _).trans hld_big)
    hlll_small


private lemma uniform_lifting_lower_bound {k D W : ℕ}
    (hk : 3 ≤ k) (hD : 1 ≤ D) (hW : 1 ≤ W)
    {ℱ : Finset (Finset (Fin D))} (hunif : ∀ S ∈ ℱ, S.card = W)
    (hfree : ¬ HasEqualUnionTuple k ℱ)
    {s : ℝ} (hs : 0 < s) (hMs : 1 < (ℱ.card : ℝ) * s ^ W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      Real.log N ^ (Real.log ((ℱ.card : ℝ) * s ^ W) / ((D : ℝ) * s) - δ) ≤ f k N := by
  obtain ⟨C₂, _, hM2⟩ := mertens_second_bounds
  obtain ⟨γ, η, P₀, _, hη_pos, hsmall_P₀, hev⟩ :=
    eventually_lifting_params D W hD hW s ((ℱ.card : ℝ) * s ^ W) δ C₂ hs hMs hδ
  filter_upwards [hev] with N hN
  dsimp only at hN
  rcases hN with ⟨hm_ge1, hX_ge3, hXW_le, hmD_bound, hpow_le⟩
  set m : ℕ := ⌊((1 - γ) * Real.log (Real.log (N : ℝ))) / ((D : ℝ) * (s + η))⌋₊
  set X : ℕ := ⌊(N : ℝ) ^ (1 / ((m * W : ℕ) : ℝ))⌋₊
  set Pset := (Nat.primesLE X).filter (P₀ ≤ ·)
  have hPset_sum : ((m * D : ℕ) : ℝ) * (s + η) ≤ ∑ p ∈ Pset, (p : ℝ)⁻¹ := by
    have hsplit : (∑ p ∈ Pset, (p : ℝ)⁻¹) +
        (∑ p ∈ (Nat.primesLE X).filter (fun p => ¬ P₀ ≤ p), (p : ℝ)⁻¹) =
        ∑ p ∈ Nat.primesLE X, (p : ℝ)⁻¹ :=
      Finset.sum_filter_add_sum_filter_not (Nat.primesLE X) (P₀ ≤ ·) _
    have hsmall_sum : ∑ p ∈ (Nat.primesLE X).filter (fun p => ¬ P₀ ≤ p), (p : ℝ)⁻¹ ≤ (P₀ : ℝ) := by
      have hsub : (Nat.primesLE X).filter (fun p => ¬ P₀ ≤ p) ⊆ Finset.range P₀ := by
        intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_range.mpr (Nat.lt_of_not_le hp.2)
      calc ∑ p ∈ (Nat.primesLE X).filter (fun p => ¬ P₀ ≤ p), (p : ℝ)⁻¹
        _ ≤ ∑ p ∈ (Nat.primesLE X).filter (fun p => ¬ P₀ ≤ p), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : (1 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le
          exact inv_le_one_of_one_le₀ hp1
        _ = (((Nat.primesLE X).filter (fun p => ¬ P₀ ≤ p)).card : ℝ) := by simp
        _ ≤ ((Finset.range P₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (P₀ : ℝ) := by simp
    have hM2X := (hM2 X hX_ge3).1
    linarith
  have hlist_sum : ((m * D : ℕ) : ℝ) * (s + η) ≤
      (Pset.toList.map (fun (p : ℕ) => (p : ℝ)⁻¹)).sum := by
    simpa [Finset.sum_toList] using hPset_sum
  have hlist_small : ∀ p ∈ Pset.toList, (p : ℝ)⁻¹ ≤ η := by
    intro p hp
    exact hsmall_P₀ p (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
  obtain ⟨buckets, hb_sub, hb_disj, hb_sum⟩ :=
    partition_list_harmonic Pset.toList Pset.nodup_toList s η hs hη_pos hlist_small (m * D) hlist_sum
  let P : Fin m × Fin D → Finset ℕ := fun ij => buckets (finProdFinEquiv ij)
  have hP_prime : ∀ ij, ∀ p ∈ P ij, p.Prime ∧ p ≤ X := by
    intro ij p hp
    have hmem : p ∈ Pset := Finset.mem_toList.mp (hb_sub (finProdFinEquiv ij) p hp)
    have hpX := Finset.mem_filter.mp hmem
    exact ⟨Nat.prime_of_mem_primesLE hpX.1, Nat.le_of_mem_primesLE hpX.1⟩
  have hP_disj : Pairwise (fun ij₁ ij₂ => Disjoint (P ij₁) (P ij₂)) := by
    intro ij₁ ij₂ hne
    exact hb_disj (fun h => hne (finProdFinEquiv.injective h))
  have hP_sum : ∀ ij, s ≤ ∑ p ∈ P ij, (p : ℝ)⁻¹ := fun ij => hb_sum (finProdFinEquiv ij)
  have hlift := prime_bucket_lifting hk (tensorPow_uniform hunif m)
    (tensorPow_not_hasEqualUnionTuple (by omega) (isAntichainFamily_of_uniform hunif) hfree m)
    X hXW_le hP_prime hP_disj hs.le hP_sum
  rw [card_tensorPow, Nat.cast_pow, show s ^ (m * W) = (s ^ W) ^ m by rw [mul_comm, pow_mul], ← mul_pow] at hlift
  exact hpow_le.trans hlift

/-! ### Section 5: Tang–Zhang General Lower Bound (`erdos_856.variants.tang_zhang_lower`) -/

private lemma powersetCard_not_hasEqualUnionTuple {k D : ℕ} (hk : 3 ≤ k) :
    ¬ HasEqualUnionTuple k ((Finset.univ : Finset (Fin D)).powersetCard (k - 2)) := by
  rintro ⟨T, hT, hTcard, U, hU⟩
  have h1lt : 1 < T.card := by omega
  obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀⟩ := Finset.one_lt_card.mp h1lt
  have hcardA : ∀ A ∈ T, A.card = k - 2 := fun A hA => (Finset.mem_powersetCard.mp (hT hA)).2
  have hsubU : ∀ A ∈ T, A ⊆ U := by
    intro A hA
    obtain ⟨B, hB, hBA⟩ := Finset.exists_mem_ne h1lt A
    rw [← hU A hA B hB hBA.symm]
    exact Finset.subset_union_left
  have hU_ge : k - 1 ≤ U.card := by
    have hnot : ¬ B₀ ⊆ A₀ := fun hsub =>
      hAB₀ (Finset.eq_of_subset_of_card_le hsub (by rw [hcardA A₀ hA₀, hcardA B₀ hB₀])).symm
    obtain ⟨x, hxB, hxA⟩ := Finset.not_subset.mp hnot
    have hssub : A₀ ⊂ U := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsubU A₀ hA₀, fun heq => hxA ?_⟩
      rw [heq]; exact hsubU B₀ hB₀ hxB
    have hlt := Finset.card_lt_card hssub
    rw [hcardA A₀ hA₀] at hlt
    omega
  have hdisj : Set.PairwiseDisjoint (T : Set (Finset (Fin D))) (fun A => U \ A) := by
    intro A hA B hB hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_sdiff] at hxA hxB
    have hxU : x ∈ A ∪ B := by rw [hU A hA B hB hne]; exact hxA.1
    rcases Finset.mem_union.mp hxU with h | h
    · exact hxA.2 h
    · exact hxB.2 h
  have hbi_sub : T.biUnion (fun A => U \ A) ⊆ U := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, _, hxA⟩
    exact (Finset.mem_sdiff.mp hxA).1
  have hcard_le : k * (U.card - (k - 2)) ≤ U.card := by
    calc k * (U.card - (k - 2))
      _ = ∑ _A ∈ T, (U.card - (k - 2)) := by rw [Finset.sum_const, smul_eq_mul, hTcard]
      _ = ∑ A ∈ T, (U \ A).card := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [Finset.card_sdiff_of_subset (hsubU A hA), hcardA A hA]
      _ = (T.biUnion (fun A => U \ A)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ U.card := Finset.card_le_card hbi_sub
  have hmul : k * (U.card - (k - 2)) + k * (k - 2) = k * U.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hcontra : (k - 1) * U.card ≤ k * (k - 2) := by
    have h1 : U.card + (k - 1) * U.card = k * U.card := by
      have : 1 + (k - 1) = k := by omega
      calc U.card + (k - 1) * U.card = (1 + (k - 1)) * U.card := by ring
        _ = k * U.card := by rw [this]
    omega
  have hbig : k * (k - 2) < (k - 1) * U.card := by
    calc k * (k - 2) < (k - 1) * (k - 1) := by
          have : k = (k - 2) + 2 := by omega
          have : k - 1 = (k - 2) + 1 := by omega
          nlinarith
      _ ≤ (k - 1) * U.card := Nat.mul_le_mul_left (k - 1) hU_ge
  omega

private lemma tendsto_choose_div_pow (w : ℕ) :
    Tendsto (fun D : ℕ => ((D.choose w : ℝ) / (D : ℝ) ^ w)) atTop (nhds ((w.factorial : ℝ)⁻¹)) := by
  have hprod : Tendsto (fun D : ℕ =>
      ∏ i ∈ Finset.range w, ((D - i : ℕ) : ℝ) / (D : ℝ)) atTop (nhds (∏ _i ∈ Finset.range w, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have h1 : Tendsto (fun D : ℕ => 1 - (i : ℝ) / (D : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with D hD
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    rw [Nat.cast_sub (by omega : i ≤ D), sub_div, div_self hD_pos.ne']
  rw [Finset.prod_const_one] at hprod
  have hmul : Tendsto (fun D : ℕ =>
      (w.factorial : ℝ)⁻¹ * ∏ i ∈ Finset.range w, ((D - i : ℕ) : ℝ) / (D : ℝ))
      atTop (nhds ((w.factorial : ℝ)⁻¹ * 1)) :=
    tendsto_const_nhds.mul hprod
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (w + 1)] with D hD
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hfac_ne : (w.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w)
  have hdesc : (D.choose w : ℝ) * (w.factorial : ℝ) =
      ∏ i ∈ Finset.range w, ((D - i : ℕ) : ℝ) := by
    have hnat : D.choose w * w.factorial = ∏ i ∈ Finset.range w, (D - i) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    exact_mod_cast hnat
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← hdesc]
  field_simp

/--
Tang and Zhang [TaZh25b, Theorem 1.2] proved that, for fixed $k\geq 3$ and as $N\to\infty$,
$$f_k(N) \geq (\log N)^{c_k - o(1)}, \qquad c_k = \frac{k-2}{e\,((k-2)!)^{1/(k-2)}}.$$

The $o(1)$ is stated with an arbitrary $\varepsilon > 0$.
-/
theorem erdos_856.variants.tang_zhang_lower (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.log N ^ (tangZhangExponent k - ε) ≤ f k N := by
  set w : ℕ := k - 2
  have hw_pos : 1 ≤ w := by omega
  have hw_real : ((w : ℕ) : ℝ) = (k : ℝ) - 2 := by
    dsimp only [w]; rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  have hw_rpos : (0 : ℝ) < (w : ℝ) := by positivity
  have hlim : Tendsto (fun D : ℕ =>
      (w : ℝ) * ((D.choose w : ℝ) / (D : ℝ) ^ w) ^ (1 / (w : ℝ)) / Real.exp 1)
      atTop (nhds (tangZhangExponent k)) := by
    have h1 := tendsto_choose_div_pow w
    have h2 : Tendsto (fun D : ℕ => ((D.choose w : ℝ) / (D : ℝ) ^ w) ^ (1 / (w : ℝ)))
        atTop (nhds (((w.factorial : ℝ)⁻¹) ^ (1 / (w : ℝ)))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).tendsto.comp h1
    have h3 := (tendsto_const_nhds (x := (w : ℝ)).mul h2).div_const (Real.exp 1)
    have heq : (w : ℝ) * ((w.factorial : ℝ)⁻¹) ^ (1 / (w : ℝ)) / Real.exp 1 = tangZhangExponent k := by
      unfold tangZhangExponent
      rw [← hw_real, Real.inv_rpow (by positivity)]
      dsimp only [w]
      field_simp
    rwa [heq] at h3
  have hex_D : ∃ D : ℕ, max (w + 1) 1 ≤ D ∧
      tangZhangExponent k - ε / 2 <
        (w : ℝ) * ((D.choose w : ℝ) / (D : ℝ) ^ w) ^ (1 / (w : ℝ)) / Real.exp 1 := by
    have hev := (eventually_ge_atTop (max (w + 1) 1)).and
      (hlim.eventually (lt_mem_nhds (show tangZhangExponent k - ε / 2 < tangZhangExponent k by linarith)))
    exact hev.exists
  obtain ⟨D, hD_big, hD_rate⟩ := hex_D
  have hD1 : 1 ≤ D := (le_max_right _ _).trans hD_big
  have hDw : w ≤ D := by have := (le_max_left _ _).trans hD_big; omega
  have hD_pos : (0 : ℝ) < D := by positivity
  set ℱ : Finset (Finset (Fin D)) := (Finset.univ : Finset (Fin D)).powersetCard w
  have hℱ_card : ℱ.card = D.choose w := by simp [ℱ]
  have hchoose_pos : (0 : ℝ) < (D.choose w : ℝ) := by exact_mod_cast Nat.choose_pos hDw
  set s : ℝ := Real.exp 1 / (D.choose w : ℝ) ^ (1 / (w : ℝ))
  have hs_pos : 0 < s := div_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hchoose_pos _)
  have hMs_eq : (ℱ.card : ℝ) * s ^ w = Real.exp (w : ℝ) := by
    rw [hℱ_card]
    dsimp only [s]
    rw [div_pow, ← Real.exp_nat_mul, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul hchoose_pos.le, one_div_mul_cancel hw_rpos.ne', Real.rpow_one]
    field_simp
  have hMs_gt1 : 1 < (ℱ.card : ℝ) * s ^ w := by
    rw [hMs_eq]
    exact Real.one_lt_exp_iff.mpr hw_rpos
  have hrate_eq : Real.log ((ℱ.card : ℝ) * s ^ w) / ((D : ℝ) * s) =
      (w : ℝ) * ((D.choose w : ℝ) / (D : ℝ) ^ w) ^ (1 / (w : ℝ)) / Real.exp 1 := by
    rw [hMs_eq, Real.log_exp]
    dsimp only [s]
    rw [Real.div_rpow hchoose_pos.le (by positivity), ← Real.rpow_natCast (D : ℝ) w,
      ← Real.rpow_mul hD_pos.le, mul_one_div_cancel hw_rpos.ne', Real.rpow_one]
    field_simp
  have hunif : ∀ S ∈ ℱ, S.card = w := fun S hS => (Finset.mem_powersetCard.mp hS).2
  have hfree : ¬ HasEqualUnionTuple k ℱ := powersetCard_not_hasEqualUnionTuple hk
  have hlift := uniform_lifting_lower_bound hk hD1 hw_pos hunif hfree hs_pos hMs_gt1 (half_pos hε)
  filter_upwards [hlift, eventually_ge_atTop 3] with N hN hN3
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hexp_le : tangZhangExponent k - ε ≤ Real.log ((ℱ.card : ℝ) * s ^ w) / ((D : ℝ) * s) - ε / 2 := by
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hexp_le).trans hN


/-! ### Section 6: Tang–Zhang `k = 3` Lower Bound (`erdos_856.variants.tang_zhang_three_lower`) -/

private def brickMasks : List ℕ :=
  [23, 27, 39, 45, 57, 62, 75, 77, 85, 94, 99, 110, 113, 118,
   122, 124, 129, 142, 156, 170, 178, 180, 198, 210, 216, 228, 232]

private lemma brickMasks_nodup : brickMasks.Nodup := by decide

private lemma brickMasks_lt : ∀ m ∈ brickMasks, m < 256 := by
  have h : brickMasks.all (fun m => decide (m < 256)) = true := by decide
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp h m hm)

private def maskToFinset (m : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter (fun i : Fin 8 => m.testBit i.1)

private lemma mem_maskToFinset (m : ℕ) (i : Fin 8) :
    i ∈ maskToFinset m ↔ m.testBit i.1 = true := by
  simp [maskToFinset]

private lemma maskToFinset_land (a b : ℕ) :
    maskToFinset (a &&& b) = maskToFinset a ∩ maskToFinset b := by
  ext i
  simp [maskToFinset, Nat.testBit_and]

private lemma maskToFinset_inj {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (h : maskToFinset a = maskToFinset b) : a = b := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < 8
  · have hmem : (⟨k, hk⟩ : Fin 8) ∈ maskToFinset a ↔ (⟨k, hk⟩ : Fin 8) ∈ maskToFinset b := by
      rw [h]
    simp only [mem_maskToFinset] at hmem
    cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp_all
  · have h2k : 256 ≤ 2 ^ k := by
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private lemma maskToFinset_subset_iff {a b : ℕ} (ha : a < 256) (_hb : b < 256) :
    maskToFinset a ⊆ maskToFinset b ↔ (a &&& b) = a := by
  rw [← Finset.inter_eq_left, ← maskToFinset_land]
  constructor
  · intro h
    exact maskToFinset_inj (lt_of_le_of_lt Nat.and_le_left ha) ha h
  · intro h
    rw [h]

private def checkPairs (x : ℕ) : List ℕ → Bool
  | [] => true
  | y :: ys => (x &&& y != x) && (x &&& y != y) && checkPairs x ys

private def checkSpernerList : List ℕ → Bool
  | [] => true
  | x :: xs => checkPairs x xs && checkSpernerList xs

private lemma checkPairs_sound (x : ℕ) : ∀ l : List ℕ, checkPairs x l = true →
    ∀ y ∈ l, (x &&& y) ≠ x ∧ (x &&& y) ≠ y
  | [], _, _, hy => absurd hy (List.not_mem_nil)
  | z :: zs, h, y, hy => by
    simp only [checkPairs, Bool.and_eq_true, bne_iff_ne] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact checkPairs_sound x zs h.2 y hy'

private lemma checkSpernerList_sound : ∀ l : List ℕ, checkSpernerList l = true →
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → (x &&& y) ≠ x
  | [], _, _, hx, _, _, _ => absurd hx List.not_mem_nil
  | a :: t, h, x, hx, y, hy, hxy => by
    simp only [checkSpernerList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · exact (checkPairs_sound x t h.1 y hy').1
    · rw [Nat.and_comm]
      exact (checkPairs_sound y t h.1 x hx').2
    · exact checkSpernerList_sound t h.2 x hx' y hy' hxy

private lemma brickMasks_sperner : checkSpernerList brickMasks = true := by decide

private def checkTriplesWith (x y : ℕ) : List ℕ → Bool
  | [] => true
  | z :: zs => (!((x &&& y == x &&& z) && (x &&& y == y &&& z))) && checkTriplesWith x y zs

private def checkTriplesPair (x : ℕ) : List ℕ → Bool
  | [] => true
  | y :: ys => checkTriplesWith x y ys && checkTriplesPair x ys

private def checkSF3List : List ℕ → Bool
  | [] => true
  | x :: xs => checkTriplesPair x xs && checkSF3List xs

private lemma checkTriplesWith_sound (x y : ℕ) : ∀ l : List ℕ, checkTriplesWith x y l = true →
    ∀ z ∈ l, ¬ ((x &&& y) = (x &&& z) ∧ (x &&& y) = (y &&& z))
  | [], _, _, hz => absurd hz List.not_mem_nil
  | w :: ws, h, z, hz => by
    simp only [checkTriplesWith, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
    rcases List.mem_cons.mp hz with rfl | hz'
    · rintro ⟨h1, h2⟩
      rcases h.1 with hne | hne
      · exact hne h1
      · exact hne h2
    · exact checkTriplesWith_sound x y ws h.2 z hz'

private lemma checkTriplesPair_sound (x : ℕ) : ∀ l : List ℕ, checkTriplesPair x l = true →
    ∀ y ∈ l, ∀ z ∈ l, y ≠ z → ¬ ((x &&& y) = (x &&& z) ∧ (x &&& y) = (y &&& z))
  | [], _, _, hy, _, _, _ => absurd hy List.not_mem_nil
  | a :: t, h, y, hy, z, hz, hyz => by
    simp only [checkTriplesPair, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with rfl | hy' <;> rcases List.mem_cons.mp hz with rfl | hz'
    · exact absurd rfl hyz
    · exact checkTriplesWith_sound x y t h.1 z hz'
    · intro ⟨h1, h2⟩
      refine checkTriplesWith_sound x z t h.1 y hy' ⟨h1.symm, ?_⟩
      rw [Nat.and_comm z y]
      exact h1.symm.trans h2
    · exact checkTriplesPair_sound x t h.2 y hy' z hz' hyz

private lemma checkSF3List_sound : ∀ l : List ℕ, checkSF3List l = true →
    ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x ≠ y → x ≠ z → y ≠ z →
      ¬ ((x &&& y) = (x &&& z) ∧ (y &&& z) = (x &&& z))
  | [], _, _, hx, _, _, _, _, _, _, _ => absurd hx List.not_mem_nil
  | a :: t, h, x, hx, y, hy, z, hz, hxy, hxz, hyz => by
    simp only [checkSF3List, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact absurd rfl hxz
        · intro ⟨h1, h2⟩
          exact checkTriplesPair_sound x t h.1 y hy' z hz' hyz ⟨h1, h1.trans h2.symm⟩
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact absurd rfl hyz
        · intro ⟨h1, h2⟩
          refine checkTriplesPair_sound y t h.1 x hx' z hz' hxz ⟨?_, ?_⟩
          · rw [Nat.and_comm y x]; exact h1.trans h2.symm
          · rw [Nat.and_comm y x]; exact h1
      · rcases List.mem_cons.mp hz with rfl | hz'
        · intro ⟨h1, h2⟩
          refine checkTriplesPair_sound z t h.1 x hx' y hy' hxy ⟨?_, ?_⟩
          · rw [Nat.and_comm z x, Nat.and_comm z y]; exact h2.symm
          · rw [Nat.and_comm z x]; exact h1.symm
        · exact checkSF3List_sound t h.2 x hx' y hy' z hz' hxy hxz hyz

private lemma brickMasks_sf3 : checkSF3List brickMasks = true := by decide

private def cnt3 {α : Type*} [DecidableEq α] (X Y Z : Finset α) (x : α) : ℕ :=
  (if x ∈ X then 1 else 0) + (if x ∈ Y then 1 else 0) + (if x ∈ Z then 1 else 0)

private lemma cnt3_ne_two_iff {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    (∀ x, cnt3 X Y Z x ≠ 2) ↔ (X ∩ Y = X ∩ Z ∧ Y ∩ Z = X ∩ Z) := by
  constructor
  · intro h
    constructor
    · ext x; simp only [Finset.mem_inter]; specialize h x; unfold cnt3 at h
      by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> by_cases hz : x ∈ Z <;> simp_all
    · ext x; simp only [Finset.mem_inter]; specialize h x; unfold cnt3 at h
      by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> by_cases hz : x ∈ Z <;> simp_all
  · rintro ⟨h1, h2⟩ x
    have h1x : x ∈ X ∩ Y ↔ x ∈ X ∩ Z := by rw [h1]
    have h2x : x ∈ Y ∩ Z ↔ x ∈ X ∩ Z := by rw [h2]
    simp only [Finset.mem_inter] at h1x h2x
    unfold cnt3
    by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> by_cases hz : x ∈ Z <;> simp_all

private def brickFinset : Finset (Finset (Fin 8)) :=
  brickMasks.toFinset.image maskToFinset

private lemma brickFinset_sperner :
    ∀ A ∈ brickFinset, ∀ B ∈ brickFinset, A ⊆ B → A = B := by
  intro A hA B hB hAB
  rcases Finset.mem_image.mp hA with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨b, hb, rfl⟩
  rw [List.mem_toFinset] at ha hb
  by_contra hne
  have hab : a ≠ b := fun h => hne (congrArg maskToFinset h)
  have hand : (a &&& b) = a :=
    (maskToFinset_subset_iff (brickMasks_lt a ha) (brickMasks_lt b hb)).mp hAB
  exact checkSpernerList_sound brickMasks brickMasks_sperner a ha b hb hab hand

private lemma brickFinset_sf3 :
    ∀ A ∈ brickFinset, ∀ B ∈ brickFinset, ∀ C ∈ brickFinset,
      (∀ i : Fin 8, cnt3 A B C i ≠ 2) → A = B ∧ B = C := by
  intro A hA B hB C hC hcnt
  have hpair_eq : ∀ X ∈ brickFinset, ∀ Y ∈ brickFinset,
      (∀ i : Fin 8, cnt3 X X Y i ≠ 2) → X = Y := by
    intro X hX Y hY h
    by_contra hXY
    have hnsub : ¬ X ⊆ Y := fun hsub => hXY (brickFinset_sperner X hX Y hY hsub)
    obtain ⟨i, hiX, hiY⟩ := Finset.not_subset.mp hnsub
    have := h i
    simp [cnt3, hiX, hiY] at this
  by_cases hAB : A = B
  · subst hAB
    exact ⟨rfl, hpair_eq A hA C hC hcnt⟩
  · by_cases hAC : A = C
    · subst hAC
      have hcnt' : ∀ i : Fin 8, cnt3 A A B i ≠ 2 := by
        intro i; have := hcnt i; unfold cnt3 at this ⊢; omega
      exact absurd (hpair_eq A hA B hB hcnt') hAB
    · by_cases hBC : B = C
      · subst hBC
        have hcnt' : ∀ i : Fin 8, cnt3 B B A i ≠ 2 := by
          intro i; have := hcnt i; unfold cnt3 at this ⊢; omega
        exact absurd (hpair_eq B hB A hA hcnt').symm hAB
      · exfalso
        rcases Finset.mem_image.mp hA with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hB with ⟨b, hb, rfl⟩
        rcases Finset.mem_image.mp hC with ⟨c, hc, rfl⟩
        rw [List.mem_toFinset] at ha hb hc
        have hab : a ≠ b := fun h => hAB (congrArg maskToFinset h)
        have hac : a ≠ c := fun h => hAC (congrArg maskToFinset h)
        have hbc : b ≠ c := fun h => hBC (congrArg maskToFinset h)
        obtain ⟨h1, h2⟩ := (cnt3_ne_two_iff _ _ _).mp hcnt
        rw [← maskToFinset_land, ← maskToFinset_land] at h1 h2
        have h1' := maskToFinset_inj (lt_of_le_of_lt Nat.and_le_left (brickMasks_lt a ha))
          (lt_of_le_of_lt Nat.and_le_left (brickMasks_lt a ha)) h1
        have h2' := maskToFinset_inj (lt_of_le_of_lt Nat.and_le_left (brickMasks_lt b hb))
          (lt_of_le_of_lt Nat.and_le_left (brickMasks_lt a ha)) h2
        exact checkSF3List_sound brickMasks brickMasks_sf3 a ha b hb c hc hab hac hbc ⟨h1', h2'⟩

private lemma card_brickFinset_filter (p : ℕ → Bool) (q : Finset (Fin 8) → Prop) [DecidablePred q]
    (hpq : ∀ m ∈ brickMasks, q (maskToFinset m) ↔ p m = true) :
    (brickFinset.filter q).card = (brickMasks.filter p).length := by
  have heq : brickFinset.filter q = (brickMasks.filter p).toFinset.image maskToFinset := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, brickFinset, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, hq⟩
      exact ⟨m, ⟨hm, (hpq m hm).mp hq⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hp⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, (hpq m hm).mpr hp⟩
  rw [heq, Finset.card_image_of_injOn]
  · exact List.toFinset_card_of_nodup (brickMasks_nodup.filter p)
  · intro a ha b hb h
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
    exact maskToFinset_inj (brickMasks_lt a ha.1) (brickMasks_lt b hb.1) h

private lemma brick_card_00 :
    (brickFinset.filter (fun A => (0 : Fin 8) ∉ A ∧ (7 : Fin 8) ∉ A)).card = 6 := by
  rw [card_brickFinset_filter (fun m => !m.testBit 0 && !m.testBit 7)]
  · decide
  · intro m _; simp [mem_maskToFinset]

private lemma brick_card_01 :
    (brickFinset.filter (fun A => (0 : Fin 8) ∉ A ∧ (7 : Fin 8) ∈ A)).card = 10 := by
  rw [card_brickFinset_filter (fun m => !m.testBit 0 && m.testBit 7)]
  · decide
  · intro m _; simp [mem_maskToFinset]

private lemma brick_card_r0 :
    (brickFinset.filter (fun A => (7 : Fin 8) ∉ A)).card = 16 := by
  rw [card_brickFinset_filter (fun m => !m.testBit 7)]
  · decide
  · intro m _; simp [mem_maskToFinset]

private lemma brick_card_r1 :
    (brickFinset.filter (fun A => (7 : Fin 8) ∈ A)).card = 11 := by
  rw [card_brickFinset_filter (fun m => m.testBit 7)]
  · decide
  · intro m _; simp [mem_maskToFinset]

private def chainDim (n : ℕ) : ℕ := 7 * n + 8

private def rightEnd (n : ℕ) : Fin (chainDim n) :=
  ⟨7 * n + 7, by dsimp [chainDim]; omega⟩

private def embL (n : ℕ) : Fin (chainDim n) ↪ Fin (chainDim (n + 1)) :=
  ⟨fun i => ⟨i.1, by dsimp [chainDim]; omega⟩,
   fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private def embR (n : ℕ) : Fin 8 ↪ Fin (chainDim (n + 1)) :=
  ⟨fun j => ⟨7 * n + 7 + j.1, by dsimp [chainDim]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private def joint (n : ℕ) : Fin (chainDim (n + 1)) :=
  ⟨7 * n + 7, by dsimp [chainDim]; omega⟩

private def glue (n : ℕ) (X₁ : Finset (Fin (chainDim n))) (A : Finset (Fin 8)) :
    Finset (Fin (chainDim (n + 1))) :=
  X₁.map (embL n) ∪ A.map (embR n)

private lemma embL_rightEnd (n : ℕ) : embL n (rightEnd n) = joint n := by
  ext; rfl

private lemma embL_val (n : ℕ) (i : Fin (chainDim n)) : (embL n i).1 = i.1 := rfl

private lemma embR_val (n : ℕ) (j : Fin 8) : (embR n j).1 = 7 * n + 7 + j.1 := rfl

private lemma embR_zero (n : ℕ) : embR n 0 = joint n := by
  ext; change 7 * n + 7 + 0 = 7 * n + 7; omega

private lemma embR_seven (n : ℕ) : embR n 7 = rightEnd (n + 1) := by
  ext; change 7 * n + 7 + 7 = 7 * (n + 1) + 7; omega

private lemma mem_glue_embL_of_ne (n : ℕ) (X₁ : Finset (Fin (chainDim n))) (A : Finset (Fin 8))
    {i : Fin (chainDim n)} (hi : i ≠ rightEnd n) :
    embL n i ∈ glue n X₁ A ↔ i ∈ X₁ := by
  simp only [glue, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨i', hi', h⟩ | ⟨j, _, h⟩)
    · exact (embL n).injective h ▸ hi'
    · exfalso
      have hv := congrArg Fin.val h
      rw [embL_val, embR_val] at hv
      have : i.1 = 7 * n + 7 := by have := i.2; dsimp [chainDim] at this; omega
      exact hi (Fin.ext this)
  · intro hi'; exact Or.inl ⟨i, hi', rfl⟩

private lemma mem_glue_embR_of_ne (n : ℕ) (X₁ : Finset (Fin (chainDim n))) (A : Finset (Fin 8))
    {j : Fin 8} (hj : j ≠ 0) :
    embR n j ∈ glue n X₁ A ↔ j ∈ A := by
  simp only [glue, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨i, _, h⟩ | ⟨j', hj', h⟩)
    · exfalso
      have hv := congrArg Fin.val h
      rw [embR_val, embL_val] at hv
      have hi := i.2
      dsimp [chainDim] at hi
      have : j.1 = 0 := by omega
      exact hj (Fin.ext this)
    · exact (embR n).injective h ▸ hj'
  · intro hj'; exact Or.inr ⟨j, hj', rfl⟩

private lemma mem_glue_joint (n : ℕ) (X₁ : Finset (Fin (chainDim n))) (A : Finset (Fin 8)) :
    joint n ∈ glue n X₁ A ↔ rightEnd n ∈ X₁ ∨ (0 : Fin 8) ∈ A := by
  simp only [glue, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
    · left
      have : i = rightEnd n := (embL n).injective (h.trans (embL_rightEnd n).symm)
      exact this ▸ hi
    · right
      have : j = 0 := (embR n).injective (h.trans (embR_zero n).symm)
      exact this ▸ hj
  · rintro (h | h)
    · exact Or.inl ⟨rightEnd n, h, embL_rightEnd n⟩
    · exact Or.inr ⟨0, h, embR_zero n⟩

private lemma mem_glue_rightEnd (n : ℕ) (X₁ : Finset (Fin (chainDim n))) (A : Finset (Fin 8)) :
    rightEnd (n + 1) ∈ glue n X₁ A ↔ (7 : Fin 8) ∈ A := by
  rw [← embR_seven n]
  exact mem_glue_embR_of_ne n X₁ A (by decide)

private def validPairs (n : ℕ) (F : Finset (Finset (Fin (chainDim n)))) :
    Finset (Finset (Fin (chainDim n)) × Finset (Fin 8)) :=
  (F ×ˢ brickFinset).filter (fun p => ¬ (rightEnd n ∈ p.1 ∧ (0 : Fin 8) ∈ p.2))

private def chainFam : (n : ℕ) → Finset (Finset (Fin (chainDim n)))
  | 0 => brickFinset
  | n + 1 => (validPairs n (chainFam n)).image (fun p => glue n p.1 p.2)

private lemma chainFam_sperner : ∀ n : ℕ,
    ∀ X ∈ chainFam n, ∀ Y ∈ chainFam n, X ⊆ Y → X = Y
  | 0 => brickFinset_sperner
  | n + 1 => by
    intro X hX Y hY hXY
    rcases Finset.mem_image.mp hX with ⟨⟨X₁, A⟩, hXA, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨⟨Y₁, B⟩, hYB, rfl⟩
    simp only [validPairs, Finset.mem_filter, Finset.mem_product] at hXA hYB
    have hAB_pos : ∀ j : Fin 8, j ≠ 0 → j ∈ A → j ∈ B := by
      intro j hj hjA
      have h1 : embR n j ∈ glue n X₁ A := (mem_glue_embR_of_ne n X₁ A hj).mpr hjA
      exact (mem_glue_embR_of_ne n Y₁ B hj).mp (hXY h1)
    have hXY_lt : ∀ i : Fin (chainDim n), i ≠ rightEnd n → i ∈ X₁ → i ∈ Y₁ := by
      intro i hi hiX
      have h1 : embL n i ∈ glue n X₁ A := (mem_glue_embL_of_ne n X₁ A hi).mpr hiX
      exact (mem_glue_embL_of_ne n Y₁ B hi).mp (hXY h1)
    have hA_sub_B : A ⊆ B := by
      intro j hjA
      by_cases hj : j = 0
      · subst hj
        by_contra h0B
        have hjnt : joint n ∈ glue n Y₁ B := hXY ((mem_glue_joint n X₁ A).mpr (Or.inr hjA))
        have hrY : rightEnd n ∈ Y₁ := by
          rcases (mem_glue_joint n Y₁ B).mp hjnt with h | h
          · exact h
          · exact absurd h h0B
        have hrX : rightEnd n ∉ X₁ := fun hr => hXA.2 ⟨hr, hjA⟩
        have hX₁_sub : X₁ ⊆ Y₁ := by
          intro i hiX
          by_cases hi : i = rightEnd n
          · exact absurd (hi ▸ hiX) hrX
          · exact hXY_lt i hi hiX
        exact hrX (chainFam_sperner n X₁ hXA.1.1 Y₁ hYB.1.1 hX₁_sub ▸ hrY)
      · exact hAB_pos j hj hjA
    have hAB : A = B := brickFinset_sperner A hXA.1.2 B hYB.1.2 hA_sub_B
    subst hAB
    have hX₁_sub : X₁ ⊆ Y₁ := by
      intro i hiX
      by_cases hi : i = rightEnd n
      · subst hi
        have h0A : (0 : Fin 8) ∉ A := fun h0 => hXA.2 ⟨hiX, h0⟩
        have hjnt : joint n ∈ glue n Y₁ A := hXY ((mem_glue_joint n X₁ A).mpr (Or.inl hiX))
        rcases (mem_glue_joint n Y₁ A).mp hjnt with h | h
        · exact h
        · exact absurd h h0A
      · exact hXY_lt i hi hiX
    have hXY₁ : X₁ = Y₁ := chainFam_sperner n X₁ hXA.1.1 Y₁ hYB.1.1 hX₁_sub
    rw [hXY₁]

private lemma glue_injOn (n : ℕ) :
    Set.InjOn (fun p : Finset (Fin (chainDim n)) × Finset (Fin 8) => glue n p.1 p.2)
      ↑(validPairs n (chainFam n)) := by
  rintro ⟨X₁, A⟩ hXA ⟨Y₁, B⟩ hYB heq
  dsimp only at heq
  simp only [Finset.mem_coe, validPairs, Finset.mem_filter, Finset.mem_product] at hXA hYB
  have hXY_lt : ∀ i : Fin (chainDim n), i ≠ rightEnd n → (i ∈ X₁ ↔ i ∈ Y₁) := by
    intro i hi
    rw [← mem_glue_embL_of_ne n X₁ A hi, ← mem_glue_embL_of_ne n Y₁ B hi, heq]
  have hXY₁ : X₁ = Y₁ := by
    by_cases hrX : rightEnd n ∈ X₁
    · by_cases hrY : rightEnd n ∈ Y₁
      · ext i
        by_cases hi : i = rightEnd n
        · subst hi; simp [hrX, hrY]
        · exact hXY_lt i hi
      · have hsub : Y₁ ⊆ X₁ := by
          intro i hiY
          by_cases hi : i = rightEnd n
          · exact absurd (hi ▸ hiY) hrY
          · exact (hXY_lt i hi).mpr hiY
        exact (chainFam_sperner n Y₁ hYB.1.1 X₁ hXA.1.1 hsub).symm
    · have hsub : X₁ ⊆ Y₁ := by
        intro i hiX
        by_cases hi : i = rightEnd n
        · exact absurd (hi ▸ hiX) hrX
        · exact (hXY_lt i hi).mp hiX
      exact chainFam_sperner n X₁ hXA.1.1 Y₁ hYB.1.1 hsub
  subst hXY₁
  have hAB : A = B := by
    ext j
    by_cases hj : j = 0
    · subst hj
      by_cases hrX : rightEnd n ∈ X₁
      · have h0A : (0 : Fin 8) ∉ A := fun h => hXA.2 ⟨hrX, h⟩
        have h0B : (0 : Fin 8) ∉ B := fun h => hYB.2 ⟨hrX, h⟩
        simp [h0A, h0B]
      · have hjnt : joint n ∈ glue n X₁ A ↔ joint n ∈ glue n X₁ B := by rw [heq]
        simp only [mem_glue_joint, hrX, false_or] at hjnt
        exact hjnt
    · rw [← mem_glue_embR_of_ne n X₁ A hj, ← mem_glue_embR_of_ne n X₁ B hj, heq]
  rw [hAB]

private lemma cnt3_eq_zero_or_three {α : Type*} [DecidableEq α] (X : Finset α) (x : α) :
    cnt3 X X X x = 0 ∨ cnt3 X X X x = 3 := by
  unfold cnt3
  by_cases h : x ∈ X <;> simp [h]

private lemma chainFam_sf3 : ∀ n : ℕ,
    ∀ X ∈ chainFam n, ∀ Y ∈ chainFam n, ∀ Z ∈ chainFam n,
      (∀ x : Fin (chainDim n), cnt3 X Y Z x ≠ 2) → X = Y ∧ Y = Z
  | 0 => brickFinset_sf3
  | n + 1 => by
    intro X hX Y hY Z hZ hcnt
    rcases Finset.mem_image.mp hX with ⟨⟨X₁, A⟩, hXA, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨⟨Y₁, B⟩, hYB, rfl⟩
    rcases Finset.mem_image.mp hZ with ⟨⟨Z₁, C⟩, hZC, rfl⟩
    simp only [validPairs, Finset.mem_filter, Finset.mem_product] at hXA hYB hZC
    have hL_ne : ∀ i : Fin (chainDim n), i ≠ rightEnd n → cnt3 X₁ Y₁ Z₁ i ≠ 2 := by
      intro i hi
      have := hcnt (embL n i)
      simpa only [cnt3, mem_glue_embL_of_ne n _ _ hi] using this
    have hR_ne : ∀ j : Fin 8, j ≠ 0 → cnt3 A B C j ≠ 2 := by
      intro j hj
      have := hcnt (embR n j)
      simpa only [cnt3, mem_glue_embR_of_ne n _ _ hj] using this
    have hjoint_sum : cnt3 (glue n X₁ A) (glue n Y₁ B) (glue n Z₁ C) (joint n) =
        cnt3 X₁ Y₁ Z₁ (rightEnd n) + cnt3 A B C 0 := by
      have hind : ∀ (P : Finset (Fin (chainDim n))) (Q : Finset (Fin 8)),
          ¬ (rightEnd n ∈ P ∧ (0 : Fin 8) ∈ Q) →
          (if joint n ∈ glue n P Q then (1 : ℕ) else 0) =
            (if rightEnd n ∈ P then 1 else 0) + (if (0 : Fin 8) ∈ Q then 1 else 0) := by
        intro P Q hPQ
        simp only [mem_glue_joint]
        by_cases h1 : rightEnd n ∈ P <;> by_cases h2 : (0 : Fin 8) ∈ Q <;> simp_all
      unfold cnt3
      rw [hind X₁ A hXA.2, hind Y₁ B hYB.2, hind Z₁ C hZC.2]
      omega
    have hjnt_ne2 : cnt3 X₁ Y₁ Z₁ (rightEnd n) + cnt3 A B C 0 ≠ 2 := by
      rw [← hjoint_sum]; exact hcnt (joint n)
    have hjnt_le3 : cnt3 X₁ Y₁ Z₁ (rightEnd n) + cnt3 A B C 0 ≤ 3 := by
      rw [← hjoint_sum]; unfold cnt3
      split_ifs <;> omega
    have hcL_ne2 : cnt3 X₁ Y₁ Z₁ (rightEnd n) ≠ 2 := by
      intro h2
      have hcR1 : cnt3 A B C 0 = 1 := by omega
      have hR_all : ∀ j : Fin 8, cnt3 A B C j ≠ 2 := by
        intro j
        by_cases hj : j = 0
        · subst hj; omega
        · exact hR_ne j hj
      obtain ⟨hAB, hBC⟩ := brickFinset_sf3 A hXA.1.2 B hYB.1.2 C hZC.1.2 hR_all
      subst hAB; subst hBC
      rcases cnt3_eq_zero_or_three A 0 with h0 | h3 <;> omega
    have hcR_ne2 : cnt3 A B C 0 ≠ 2 := by
      intro h2
      have hcL1 : cnt3 X₁ Y₁ Z₁ (rightEnd n) = 1 := by omega
      have hL_all : ∀ i : Fin (chainDim n), cnt3 X₁ Y₁ Z₁ i ≠ 2 := by
        intro i
        by_cases hi : i = rightEnd n
        · subst hi; omega
        · exact hL_ne i hi
      obtain ⟨hXY₁, hYZ₁⟩ := chainFam_sf3 n X₁ hXA.1.1 Y₁ hYB.1.1 Z₁ hZC.1.1 hL_all
      subst hXY₁; subst hYZ₁
      rcases cnt3_eq_zero_or_three X₁ (rightEnd n) with h0 | h3 <;> omega
    have hL_all : ∀ i : Fin (chainDim n), cnt3 X₁ Y₁ Z₁ i ≠ 2 := by
      intro i
      by_cases hi : i = rightEnd n
      · subst hi; exact hcL_ne2
      · exact hL_ne i hi
    have hR_all : ∀ j : Fin 8, cnt3 A B C j ≠ 2 := by
      intro j
      by_cases hj : j = 0
      · subst hj; exact hcR_ne2
      · exact hR_ne j hj
    obtain ⟨hXY₁, hYZ₁⟩ := chainFam_sf3 n X₁ hXA.1.1 Y₁ hYB.1.1 Z₁ hZC.1.1 hL_all
    obtain ⟨hAB, hBC⟩ := brickFinset_sf3 A hXA.1.2 B hYB.1.2 C hZC.1.2 hR_all
    exact ⟨by rw [hXY₁, hAB], by rw [hYZ₁, hBC]⟩

private def chainU (n : ℕ) : ℕ := ((chainFam n).filter (fun X => rightEnd n ∉ X)).card
private def chainW (n : ℕ) : ℕ := ((chainFam n).filter (fun X => rightEnd n ∈ X)).card

private lemma chainFam_card_eq (n : ℕ) : (chainFam n).card = chainU n + chainW n := by
  unfold chainU chainW
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext X; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro X h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private lemma chainU_zero : chainU 0 = 16 := brick_card_r0
private lemma chainW_zero : chainW 0 = 11 := brick_card_r1

private lemma chainU_succ (n : ℕ) : chainU (n + 1) = 16 * chainU n + 6 * chainW n := by
  unfold chainU
  have heq : (chainFam (n + 1)).filter (fun X => rightEnd (n + 1) ∉ X) =
      ((validPairs n (chainFam n)).filter (fun p => (7 : Fin 8) ∉ p.2)).image
        (fun p => glue n p.1 p.2) := by
    ext X
    simp only [chainFam, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hnr⟩
      exact ⟨p, ⟨hp, by rwa [mem_glue_rightEnd] at hnr⟩, rfl⟩
    · rintro ⟨p, ⟨hp, h7⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by rwa [mem_glue_rightEnd]⟩
  rw [heq, Finset.card_image_of_injOn ((glue_injOn n).mono (by
    intro p hp; exact (Finset.mem_filter.mp hp).1))]
  have hpart : (validPairs n (chainFam n)).filter (fun p => (7 : Fin 8) ∉ p.2) =
      ((chainFam n).filter (fun X => rightEnd n ∉ X) ×ˢ
        brickFinset.filter (fun A => (7 : Fin 8) ∉ A)) ∪
      ((chainFam n).filter (fun X => rightEnd n ∈ X) ×ˢ
        brickFinset.filter (fun A => (0 : Fin 8) ∉ A ∧ (7 : Fin 8) ∉ A)) := by
    ext ⟨X₁, A⟩
    simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  have hdisj : Disjoint
      ((chainFam n).filter (fun X => rightEnd n ∉ X) ×ˢ
        brickFinset.filter (fun A => (7 : Fin 8) ∉ A))
      ((chainFam n).filter (fun X => rightEnd n ∈ X) ×ˢ
        brickFinset.filter (fun A => (0 : Fin 8) ∉ A ∧ (7 : Fin 8) ∉ A)) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
    exact hp₁.1.2 hp₂.1.2
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    brick_card_r0, brick_card_00]
  unfold chainW
  ring

private lemma chainW_succ (n : ℕ) : chainW (n + 1) = 11 * chainU n + 10 * chainW n := by
  unfold chainW
  have heq : (chainFam (n + 1)).filter (fun X => rightEnd (n + 1) ∈ X) =
      ((validPairs n (chainFam n)).filter (fun p => (7 : Fin 8) ∈ p.2)).image
        (fun p => glue n p.1 p.2) := by
    ext X
    simp only [chainFam, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hr⟩
      exact ⟨p, ⟨hp, by rwa [mem_glue_rightEnd] at hr⟩, rfl⟩
    · rintro ⟨p, ⟨hp, h7⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by rwa [mem_glue_rightEnd]⟩
  rw [heq, Finset.card_image_of_injOn ((glue_injOn n).mono (by
    intro p hp; exact (Finset.mem_filter.mp hp).1))]
  have hpart : (validPairs n (chainFam n)).filter (fun p => (7 : Fin 8) ∈ p.2) =
      ((chainFam n).filter (fun X => rightEnd n ∉ X) ×ˢ
        brickFinset.filter (fun A => (7 : Fin 8) ∈ A)) ∪
      ((chainFam n).filter (fun X => rightEnd n ∈ X) ×ˢ
        brickFinset.filter (fun A => (0 : Fin 8) ∉ A ∧ (7 : Fin 8) ∈ A)) := by
    ext ⟨X₁, A⟩
    simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  have hdisj : Disjoint
      ((chainFam n).filter (fun X => rightEnd n ∉ X) ×ˢ
        brickFinset.filter (fun A => (7 : Fin 8) ∈ A))
      ((chainFam n).filter (fun X => rightEnd n ∈ X) ×ˢ
        brickFinset.filter (fun A => (0 : Fin 8) ∉ A ∧ (7 : Fin 8) ∈ A)) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
    exact hp₁.1.2 hp₂.1.2
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    brick_card_r1, brick_card_01]
  unfold chainU
  ring

private lemma chainFam_card_lower (n : ℕ) :
    (108 / 5 : ℝ) ^ (n + 1) ≤ ((chainFam n).card : ℝ) := by
  have hlin : ∀ k : ℕ, (35 : ℝ) * (108 / 5 : ℝ) ^ (k + 1) ≤
      (35 * (chainU k : ℝ) + 18 * (chainW k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      rw [chainU_zero, chainW_zero]
      norm_num
    | succ k ih =>
      have hU : (chainU (k + 1) : ℝ) = 16 * (chainU k : ℝ) + 6 * (chainW k : ℝ) := by
        exact_mod_cast chainU_succ k
      have hW : (chainW (k + 1) : ℝ) = 11 * (chainU k : ℝ) + 10 * (chainW k : ℝ) := by
        exact_mod_cast chainW_succ k
      rw [hU, hW, pow_succ]
      have hnonnegU : (0 : ℝ) ≤ chainU k := Nat.cast_nonneg _
      have hnonnegW : (0 : ℝ) ≤ chainW k := Nat.cast_nonneg _
      linarith
  have h1 := hlin n
  have hcard : ((chainFam n).card : ℝ) = (chainU n : ℝ) + (chainW n : ℝ) := by
    exact_mod_cast chainFam_card_eq n
  have hnonnegW : (0 : ℝ) ≤ chainW n := Nat.cast_nonneg _
  linarith

private lemma exists_uniform_complement_chain (n : ℕ) :
    ∃ W : ℕ, ∃ ℱ : Finset (Finset (Fin (chainDim n))),
      (∀ S ∈ ℱ, S.card = W) ∧
      ¬ HasEqualUnionTuple 3 ℱ ∧
      (108 / 5 : ℝ) ^ (n + 1) / ((chainDim n + 1 : ℕ) : ℝ) ≤ (ℱ.card : ℝ) := by
  have hsum : ∑ w ∈ Finset.range (chainDim n + 1),
      ((chainFam n).filter (fun X => X.card = w)).card = (chainFam n).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext X
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hX, _⟩; exact hX
      · intro hX
        refine ⟨X.card, ?_, hX, rfl⟩
        have := Finset.card_le_univ X
        simp only [Fintype.card_fin] at this
        omega
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro X h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hex : ∃ w ∈ Finset.range (chainDim n + 1),
      (chainFam n).card ≤ (chainDim n + 1) * ((chainFam n).filter (fun X => X.card = w)).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ w ∈ Finset.range (chainDim n + 1),
        (chainDim n + 1) * ((chainFam n).filter (fun X => X.card = w)).card <
        ∑ _w ∈ Finset.range (chainDim n + 1), (chainFam n).card := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hall
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    exact Nat.lt_irrefl _ hlt
  obtain ⟨w, hw_range, hw_le⟩ := hex
  set ℱ₀ : Finset (Finset (Fin (chainDim n))) := (chainFam n).filter (fun X => X.card = w)
  set ℱ : Finset (Finset (Fin (chainDim n))) := ℱ₀.image (fun X => Finset.univ \ X)
  have hcomp_inj : Function.Injective (fun X : Finset (Fin (chainDim n)) => Finset.univ \ X) := by
    intro X Y h
    have h1 := congrArg (fun S => Finset.univ \ S) h
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1
  refine ⟨chainDim n - w, ℱ, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨X, hX, rfl⟩
    have hXw : X.card = w := (Finset.mem_filter.mp hX).2
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hXw]
  · rintro ⟨T, hT, hTcard, U, hU⟩
    obtain ⟨S₁, S₂, S₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
    have hS₁ : S₁ ∈ ℱ := hT (by simp)
    have hS₂ : S₂ ∈ ℱ := hT (by simp)
    have hS₃ : S₃ ∈ ℱ := hT (by simp)
    rcases Finset.mem_image.mp hS₁ with ⟨X, hX, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨Y, hY, rfl⟩
    rcases Finset.mem_image.mp hS₃ with ⟨Z, hZ, rfl⟩
    have hXY_ne : X ≠ Y := fun h => h12 (congrArg (fun A => Finset.univ \ A) h)
    have hU12 : (Finset.univ \ X) ∪ (Finset.univ \ Y) = U := hU _ (by simp) _ (by simp) h12
    have hU13 : (Finset.univ \ X) ∪ (Finset.univ \ Z) = U := hU _ (by simp) _ (by simp) h13
    have hU23 : (Finset.univ \ Y) ∪ (Finset.univ \ Z) = U := hU _ (by simp) _ (by simp) h23
    have hdem : ∀ A B : Finset (Fin (chainDim n)),
        Finset.univ \ ((Finset.univ \ A) ∪ (Finset.univ \ B)) = A ∩ B := by
      intro A B; ext i; simp
    have h1 : X ∩ Y = X ∩ Z := by rw [← hdem X Y, ← hdem X Z, hU12, hU13]
    have h2 : Y ∩ Z = X ∩ Z := by rw [← hdem Y Z, ← hdem X Z, hU23, hU13]
    have hcnt : ∀ x : Fin (chainDim n), cnt3 X Y Z x ≠ 2 :=
      (cnt3_ne_two_iff X Y Z).mpr ⟨h1, h2⟩
    have ⟨hXY, _⟩ := chainFam_sf3 n X (Finset.mem_filter.mp hX).1
      Y (Finset.mem_filter.mp hY).1 Z (Finset.mem_filter.mp hZ).1 hcnt
    exact hXY_ne hXY
  · rw [Finset.card_image_of_injective _ hcomp_inj]
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((chainFam n).card : ℝ) ≤ ((chainDim n + 1 : ℕ) : ℝ) * (ℱ₀.card : ℝ) := by
      exact_mod_cast hw_le
    linarith [chainFam_card_lower n]

theorem erdos_856.variants.tang_zhang_three_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.log N ^ (Real.log 1.551 - ε) ≤ f 3 N := by
  have hbase_lt : (1.551 : ℝ) ^ 7 < 108 / 5 := by norm_num
  have hlog_lt : Real.log 1.551 < Real.log (108 / 5) / 7 := by
    have h1 : Real.log ((1.551 : ℝ) ^ 7) < Real.log (108 / 5) :=
      Real.log_lt_log (by positivity) hbase_lt
    rw [Real.log_pow] at h1
    linarith
  have hlog108_pos : 0 < Real.log (108 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hgap_pos : 0 < Real.log (108 / 5) / 7 - Real.log 1.551 := by linarith
  have hlim_log : Tendsto (fun n : ℕ => Real.log ((7 * n + 9 : ℕ) : ℝ) / ((7 * n + 8 : ℕ) : ℝ))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun n : ℕ => ((7 * n + 9 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (by omega : n ≤ 7 * n + 9)
    have h2 : Tendsto (fun n : ℕ => Real.log ((7 * n + 9 : ℕ) : ℝ) / ((7 * n + 9 : ℕ) : ℝ))
        atTop (nhds 0) := h0.comp h1
    have h3 : Tendsto (fun n : ℕ => ((7 * n + 9 : ℕ) : ℝ) / ((7 * n + 8 : ℕ) : ℝ))
        atTop (nhds 1) := by
      have hinv : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / ((7 * n + 8 : ℕ) : ℝ)) atTop (nhds (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have hden : Tendsto (fun n : ℕ => ((7 * n + 8 : ℕ) : ℝ)) atTop atTop :=
          tendsto_atTop_mono (fun n => by exact_mod_cast (by omega : n ≤ 7 * n + 8))
            tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hden
      rw [add_zero] at hinv
      refine hinv.congr fun n => ?_
      have hpos : ((7 * n + 8 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcast : ((7 * n + 9 : ℕ) : ℝ) = ((7 * n + 8 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; field_simp
    have h4 := h2.mul h3
    rw [zero_mul] at h4
    refine h4.congr fun n => ?_
    have hpos : ((7 * n + 9 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hlim_rem : Tendsto (fun n : ℕ => Real.log (108 / 5) / (7 * ((7 * n + 8 : ℕ) : ℝ)))
      atTop (nhds 0) := by
    have hden : Tendsto (fun n : ℕ => 7 * ((7 * n + 8 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      have : (n : ℝ) ≤ ((7 * n + 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 7 * n + 8)
      linarith
    exact tendsto_const_nhds.div_atTop hden
  set gap : ℝ := Real.log (108 / 5) / 7 - Real.log 1.551
  have hex_n : ∃ n : ℕ, 1 ≤ n ∧
      Real.log ((7 * n + 9 : ℕ) : ℝ) / ((7 * n + 8 : ℕ) : ℝ) < gap / 2 ∧
      Real.log (108 / 5) / (7 * ((7 * n + 8 : ℕ) : ℝ)) < gap / 2 := by
    have hev := ((eventually_ge_atTop 1).and
      (hlim_log.eventually (gt_mem_nhds (half_pos hgap_pos)))).and
      (hlim_rem.eventually (gt_mem_nhds (half_pos hgap_pos)))
    obtain ⟨n, ⟨hn1, h1⟩, h2⟩ := hev.exists
    exact ⟨n, hn1, h1, h2⟩
  obtain ⟨n, _hn1, hlog_small, hrem_small⟩ := hex_n
  obtain ⟨W, ℱ, hunif, hfree, hcard_ge⟩ := exists_uniform_complement_chain n
  have hD_pos : (0 : ℝ) < (chainDim n : ℝ) := by dsimp [chainDim]; positivity
  have hD1 : 1 ≤ chainDim n := by dsimp [chainDim]; omega
  have hratio_gt : Real.log 1.551 <
      Real.log ((108 / 5 : ℝ) ^ (n + 1) / ((chainDim n + 1 : ℕ) : ℝ)) / (chainDim n : ℝ) := by
    have hden_eq : (chainDim n : ℝ) = ((7 * n + 8 : ℕ) : ℝ) := rfl
    have hden1_eq : ((chainDim n + 1 : ℕ) : ℝ) = ((7 * n + 9 : ℕ) : ℝ) := rfl
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, hden1_eq, hden_eq]
    have hsplit : ((n + 1 : ℕ) : ℝ) * Real.log (108 / 5) / ((7 * n + 8 : ℕ) : ℝ) =
        Real.log (108 / 5) / 7 - Real.log (108 / 5) / (7 * ((7 * n + 8 : ℕ) : ℝ)) := by
      have hne : ((7 * n + 8 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [sub_div, hsplit]
    dsimp only [gap] at hlog_small hrem_small
    linarith
  have hlog1551_pos : (0 : ℝ) < Real.log 1.551 := Real.log_pos (by norm_num)
  have hratio_pos : 0 < Real.log ((108 / 5 : ℝ) ^ (n + 1) / ((chainDim n + 1 : ℕ) : ℝ)) := by
    have h1 : 0 < Real.log ((108 / 5 : ℝ) ^ (n + 1) / ((chainDim n + 1 : ℕ) : ℝ)) / (chainDim n : ℝ) :=
      lt_trans hlog1551_pos hratio_gt
    exact (div_pos_iff_of_pos_right hD_pos).mp h1
  have hlb_gt1 : (1 : ℝ) < (108 / 5 : ℝ) ^ (n + 1) / ((chainDim n + 1 : ℕ) : ℝ) :=
    (Real.log_pos_iff (by positivity)).mp hratio_pos
  have hℱ_gt1 : (1 : ℝ) < (ℱ.card : ℝ) := lt_of_lt_of_le hlb_gt1 hcard_ge
  have hW1 : 1 ≤ W := by
    by_contra hW0
    have hWz : W = 0 := by omega
    have hsub : ℱ ⊆ {∅} := by
      intro S hS
      rw [Finset.mem_singleton, ← Finset.card_eq_zero, hunif S hS, hWz]
    have hle : ℱ.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    have hleR : (ℱ.card : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith
  have hrate_gt : Real.log 1.551 < Real.log ((ℱ.card : ℝ) * (1 : ℝ) ^ W) / ((chainDim n : ℝ) * 1) := by
    rw [one_pow, mul_one, mul_one]
    have hlog_mono : Real.log ((108 / 5 : ℝ) ^ (n + 1) / ((chainDim n + 1 : ℕ) : ℝ)) ≤
        Real.log (ℱ.card : ℝ) := Real.log_le_log (by positivity) hcard_ge
    exact lt_of_lt_of_le hratio_gt (div_le_div_of_nonneg_right hlog_mono hD_pos.le)
  have hMs_gt1 : (1 : ℝ) < (ℱ.card : ℝ) * (1 : ℝ) ^ W := by simpa using hℱ_gt1
  have hlift := uniform_lifting_lower_bound (by omega : 3 ≤ 3) hD1 hW1 hunif hfree
    zero_lt_one hMs_gt1 hε
  filter_upwards [hlift, eventually_ge_atTop 3] with N hN hN3
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hexp_le : Real.log 1.551 - ε ≤
      Real.log ((ℱ.card : ℝ) * (1 : ℝ) ^ W) / ((chainDim n : ℝ) * 1) - ε := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hexp_le).trans hN


/-! ### Section 7: Tang–Zhang `k = 3` Upper Bound (`erdos_856.variants.tang_zhang_three_upper`) -/

private lemma exists_mem_card_support_ge_finrank {S : Type*} [Fintype S] [DecidableEq S]
    (V : Submodule ℝ (S → ℝ)) :
    ∃ v ∈ V, Module.finrank ℝ V ≤ (Finset.univ.filter (fun x : S => v x ≠ 0)).card := by
  classical
  set K : Finset ℕ := (Finset.range (Fintype.card S + 1)).filter
    (fun k => ∃ v ∈ V, (Finset.univ.filter (fun x : S => v x ≠ 0)).card = k)
  have h0K : 0 ∈ K := by
    simp only [K, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos _, 0, V.zero_mem, by simp⟩
  set k : ℕ := K.max' ⟨0, h0K⟩
  have hk_mem : k ∈ K := Finset.max'_mem K ⟨0, h0K⟩
  obtain ⟨v, hvV, hvk⟩ := (Finset.mem_filter.mp hk_mem).2
  refine ⟨v, hvV, ?_⟩
  by_contra hlt
  push Not at hlt
  set supp : Finset S := Finset.univ.filter (fun x : S => v x ≠ 0)
  let res : V →ₗ[ℝ] (supp → ℝ) :=
    { toFun := fun w i => w.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrk := LinearMap.finrank_range_add_finrank_ker res
  have hrng : Module.finrank ℝ (LinearMap.range res) ≤ k := by
    calc Module.finrank ℝ (LinearMap.range res)
      _ ≤ Module.finrank ℝ (supp → ℝ) := Submodule.finrank_le _
      _ = Fintype.card supp := Module.finrank_pi ℝ
      _ = supp.card := Fintype.card_coe supp
      _ = k := hvk
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker res) := by omega
  have hker_ne : LinearMap.ker res ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨⟨w, hwV⟩, hw_ker, hw_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_ne : w ≠ 0 := fun h => hw_ne0 (Subtype.ext h)
  have hw_supp : ∀ x ∈ supp, w x = 0 := by
    intro x hx
    have := congrFun (LinearMap.mem_ker.mp hw_ker) ⟨x, hx⟩
    exact this
  have hex_x0 : ∃ x₀ : S, w x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw_ne (funext hall)
  obtain ⟨x₀, hx₀⟩ := hex_x0
  have hx₀_not : x₀ ∉ supp := fun h => hx₀ (hw_supp x₀ h)
  have hvx₀ : v x₀ = 0 := by
    by_contra hne
    exact hx₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hvw_sub : insert x₀ supp ⊆ Finset.univ.filter (fun x : S => (v + w) x ≠ 0) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [hvx₀, zero_add]; exact hx₀
    · rw [hw_supp x hx', add_zero]
      exact (Finset.mem_filter.mp hx').2
  set k' : ℕ := (Finset.univ.filter (fun x : S => (v + w) x ≠ 0)).card
  have hk'_gt : k < k' := by
    have h1 : (insert x₀ supp).card ≤ k' := Finset.card_le_card hvw_sub
    rw [Finset.card_insert_of_notMem hx₀_not, hvk] at h1
    omega
  have hk'_mem : k' ∈ K := by
    simp only [K, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, v + w, V.add_mem hvV hwV, rfl⟩
    have := Finset.card_le_univ (Finset.univ.filter (fun x : S => (v + w) x ≠ 0))
    omega
  exact Nat.not_lt.mpr (Finset.le_max' K k' hk'_mem) hk'_gt

private lemma slice_rank_diag_le {S ι₁ ι₂ ι₃ : Type*}
    [Fintype S] [DecidableEq S] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (T : S → S → S → ℝ)
    (hdiag_ne : ∀ a, T a a a ≠ 0)
    (hoff : ∀ a b c, ¬ (a = b ∧ b = c) → T a b c = 0)
    (f : ι₁ → S → ℝ) (G : ι₁ → S → S → ℝ)
    (g : ι₂ → S → ℝ) (H : ι₂ → S → S → ℝ)
    (h : ι₃ → S → ℝ) (K : ι₃ → S → S → ℝ)
    (hdecomp : ∀ a b c, T a b c =
      (∑ i : ι₁, f i a * G i b c) + (∑ j : ι₂, g j b * H j a c) + (∑ l : ι₃, h l c * K l a b)) :
    Fintype.card S ≤ Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ := by
  let Φ : (S → ℝ) →ₗ[ℝ] (ι₁ → ℝ) :=
    { toFun := fun v i => ∑ a : S, v a * f i a
      map_add' := fun v w => funext fun i => by
        simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => funext fun i => by
        simp [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] }
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hS_eq : Module.finrank ℝ (S → ℝ) = Fintype.card S := Module.finrank_pi ℝ
  have hrng_le : Module.finrank ℝ (LinearMap.range Φ) ≤ Fintype.card ι₁ := by
    calc Module.finrank ℝ (LinearMap.range Φ)
      _ ≤ Module.finrank ℝ (ι₁ → ℝ) := Submodule.finrank_le _
      _ = Fintype.card ι₁ := Module.finrank_pi ℝ
  obtain ⟨v, hv_ker, hv_supp⟩ := exists_mem_card_support_ge_finrank (LinearMap.ker Φ)
  have hv_orth : ∀ i : ι₁, ∑ a : S, v a * f i a = 0 := fun i =>
    congrFun (LinearMap.mem_ker.mp hv_ker) i
  set D : Finset S := Finset.univ.filter (fun x : S => v x ≠ 0)
  let u : D → (S → ℝ) := fun c b => ∑ a : S, v a * T a b c.1
  have hu_diag : ∀ (c : D) (b : S), u c b = if b = c.1 then v c.1 * T c.1 c.1 c.1 else 0 := by
    intro c b
    dsimp only [u]
    by_cases hbc : b = c.1
    · rw [hbc, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      refine Finset.sum_eq_single c.1 (fun a _ hab => ?_) (fun hc => absurd (Finset.mem_univ c.1) hc)
      rw [hoff a c.1 c.1 (fun h => hab h.1), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hbc)]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hoff a b c.1 (fun h => hbc h.2), mul_zero]
  have hu_indep : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ c₀
    have h0 := congrFun hμ c₀.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hsum : ∑ c : D, μ c * u c c₀.1 = μ c₀ * (v c₀.1 * T c₀.1 c₀.1 c₀.1) := by
      calc ∑ c : D, μ c * u c c₀.1
        _ = μ c₀ * u c₀ c₀.1 := by
          refine Finset.sum_eq_single c₀ (fun c _ hne => ?_) (fun h => absurd (Finset.mem_univ c₀) h)
          rw [hu_diag c c₀.1, ite_eq_right_iff.mpr (fun heq => absurd (Subtype.ext heq.symm) hne), mul_zero]
        _ = μ c₀ * (v c₀.1 * T c₀.1 c₀.1 c₀.1) := by simp [hu_diag]
    rw [hsum] at h0
    have hvne : v c₀.1 ≠ 0 := (Finset.mem_filter.mp c₀.2).2
    have hprod_ne : v c₀.1 * T c₀.1 c₀.1 c₀.1 ≠ 0 := mul_ne_zero hvne (hdiag_ne c₀.1)
    exact (mul_eq_zero.mp h0).resolve_right hprod_ne
  let basisVec : ι₂ ⊕ ι₃ → (S → ℝ) :=
    Sum.elim g (fun l b => ∑ a : S, v a * K l a b)
  let Ψ : ((ι₂ ⊕ ι₃) → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun μ => ∑ x : ι₂ ⊕ ι₃, μ x • basisVec x
      map_add' := fun μ₁ μ₂ => by
        simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r μ => by
        simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hu_mem : ∀ c : D, u c ∈ LinearMap.range Ψ := by
    intro c
    refine ⟨Sum.elim (fun j => ∑ a : S, v a * H j a c.1) (fun l => h l c.1), ?_⟩
    ext b
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      basisVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [u]
    have hsplit : ∑ a : S, v a * T a b c.1 =
        (∑ a : S, v a * ∑ i : ι₁, f i a * G i b c.1) +
        (∑ a : S, v a * ∑ j : ι₂, g j b * H j a c.1) +
        (∑ a : S, v a * ∑ l : ι₃, h l c.1 * K l a b) := by
      simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have hterm1 : ∑ a : S, v a * ∑ i : ι₁, f i a * G i b c.1 = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ∑ a : S, v a * (f i a * G i b c.1) = (∑ a : S, v a * f i a) * G i b c.1 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [this, hv_orth i, zero_mul]
    have hterm2 : ∑ a : S, v a * ∑ j : ι₂, g j b * H j a c.1 =
        ∑ j : ι₂, (∑ a : S, v a * H j a c.1) * g j b := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hterm3 : ∑ a : S, v a * ∑ l : ι₃, h l c.1 * K l a b =
        ∑ l : ι₃, h l c.1 * ∑ a : S, v a * K l a b := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hterm1, zero_add, hterm2, hterm3]
  let u' : D → LinearMap.range Ψ := fun c => ⟨u c, hu_mem c⟩
  have hu'_indep : LinearIndependent ℝ u' :=
    LinearIndependent.of_comp (LinearMap.range Ψ).subtype hu_indep
  have hD_le : D.card ≤ Fintype.card ι₂ + Fintype.card ι₃ := by
    calc D.card
      _ = Fintype.card D := (Fintype.card_coe D).symm
      _ ≤ Module.finrank ℝ (LinearMap.range Ψ) := hu'_indep.fintype_card_le_finrank
      _ ≤ Module.finrank ℝ ((ι₂ ⊕ ι₃) → ℝ) := LinearMap.finrank_range_le Ψ
      _ = Fintype.card (ι₂ ⊕ ι₃) := Module.finrank_pi ℝ
      _ = Fintype.card ι₂ + Fintype.card ι₃ := Fintype.card_sum
  omega

private def nsInd (A : Finset ℕ) (p : ℕ) : ℝ := if p ∈ A then 1 else 0

private def nsTerm (A B C : Finset ℕ) (p : ℕ) (t : Fin 4) : ℝ :=
  if t.1 = 0 then 2 else if t.1 = 1 then -nsInd A p else if t.1 = 2 then -nsInd B p else -nsInd C p

private def nsTermNot1 (B C : Finset ℕ) (p : ℕ) (t : Fin 4) : ℝ :=
  if t.1 = 0 then 2 else if t.1 = 1 then 1 else if t.1 = 2 then -nsInd B p else -nsInd C p

private def nsTermNot2 (A C : Finset ℕ) (p : ℕ) (t : Fin 4) : ℝ :=
  if t.1 = 0 then 2 else if t.1 = 1 then -nsInd A p else if t.1 = 2 then 1 else -nsInd C p

private def nsTermNot3 (A B : Finset ℕ) (p : ℕ) (t : Fin 4) : ℝ :=
  if t.1 = 0 then 2 else if t.1 = 1 then -nsInd A p else if t.1 = 2 then -nsInd B p else 1

private lemma nsTerm_sum (A B C : Finset ℕ) (p : ℕ) :
    ∑ t : Fin 4, nsTerm A B C p t = 2 - nsInd A p - nsInd B p - nsInd C p := by
  rw [Fin.sum_univ_four]
  simp only [nsTerm]
  norm_num
  ring

private lemma naslund_sawin_uniform_sf3 (R : Finset ℕ) (r : ℕ) (ℱ : Finset (Finset ℕ))
    (hsub : ∀ A ∈ ℱ, A ⊆ R)
    (hunif : ∀ A ∈ ℱ, A.card = r)
    (hsf : ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ, A ≠ B → A ≠ C → B ≠ C →
      ¬ (A ∩ B = A ∩ C ∧ B ∩ C = A ∩ C)) :
    ℱ.card ≤ 3 * (R.powerset.filter (fun I => I.card ≤ R.card / 3)).card := by
  set R₃ : Finset (Finset ℕ) := R.powerset.filter (fun I => I.card ≤ R.card / 3)
  let S := ↥ℱ
  let ι := ↥R₃
  let T : S → S → S → ℝ := fun A B C =>
    ∏ p ∈ R, (2 - nsInd A.1 p - nsInd B.1 p - nsInd C.1 p)
  have hdiag : ∀ A : S, T A A A ≠ 0 := by
    intro A
    refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
    unfold nsInd
    by_cases hp : p ∈ A.1
    · simp [hp]; norm_num
    · simp [hp]
  have hoff : ∀ A B C : S, ¬ (A = B ∧ B = C) → T A B C = 0 := by
    intro A B C hne
    have hex : ∃ p ∈ R, cnt3 A.1 B.1 C.1 p = 2 := by
      have hdiff : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, X ≠ Y → ∃ p ∈ R, p ∈ X ∧ p ∉ Y := by
        intro X hX Y hY hXY
        have hnsub : ¬ X ⊆ Y := fun hsub' =>
          hXY (Finset.eq_of_subset_of_card_le hsub' (by rw [hunif X hX, hunif Y hY]))
        obtain ⟨p, hpX, hpY⟩ := Finset.not_subset.mp hnsub
        exact ⟨p, hsub X hX hpX, hpX, hpY⟩
      by_cases hAB : A = B
      · subst hAB
        have hAC : A.1 ≠ C.1 := fun h => hne ⟨rfl, Subtype.ext h⟩
        obtain ⟨p, hpR, hpA, hpC⟩ := hdiff A.1 A.2 C.1 C.2 hAC
        exact ⟨p, hpR, by simp [cnt3, hpA, hpC]⟩
      · by_cases hAC : A = C
        · subst hAC
          obtain ⟨p, hpR, hpA, hpB⟩ := hdiff A.1 A.2 B.1 B.2 (fun h => hAB (Subtype.ext h))
          exact ⟨p, hpR, by simp [cnt3, hpA, hpB]⟩
        · by_cases hBC : B = C
          · subst hBC
            obtain ⟨p, hpR, hpB, hpA⟩ := hdiff B.1 B.2 A.1 A.2 (fun h => hAB (Subtype.ext h.symm))
            exact ⟨p, hpR, by simp [cnt3, hpA, hpB]⟩
          · have hnot := hsf A.1 A.2 B.1 B.2 C.1 C.2
              (fun h => hAB (Subtype.ext h)) (fun h => hAC (Subtype.ext h))
              (fun h => hBC (Subtype.ext h))
            have hnotall : ¬ ∀ p, cnt3 A.1 B.1 C.1 p ≠ 2 := fun hall =>
              hnot ((cnt3_ne_two_iff A.1 B.1 C.1).mp hall)
            push Not at hnotall
            obtain ⟨p, hp2⟩ := hnotall
            have hpR : p ∈ R := by
              by_cases h1 : p ∈ A.1
              · exact hsub A.1 A.2 h1
              · by_cases h2 : p ∈ B.1
                · exact hsub B.1 B.2 h2
                · unfold cnt3 at hp2; by_cases h3 : p ∈ C.1 <;> simp [h1, h2, h3] at hp2
            exact ⟨p, hpR, hp2⟩
    obtain ⟨p, hpR, hp2⟩ := hex
    refine Finset.prod_eq_zero hpR ?_
    unfold cnt3 at hp2
    unfold nsInd
    by_cases h1 : p ∈ A.1 <;> by_cases h2 : p ∈ B.1 <;> by_cases h3 : p ∈ C.1 <;>
      simp_all <;> norm_num
  let fib (k : Fin 4) (σ : R → Fin 4) : Finset ℕ :=
    (Finset.univ.filter (fun p : R => σ p = k)).image Subtype.val
  have hfib_sub : ∀ k σ, fib k σ ⊆ R := by
    intro k σ q hq
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    exact p.2
  have hfib_card : ∀ k σ, (fib k σ).card = (Finset.univ.filter (fun p : R => σ p = k)).card := by
    intro k σ
    exact Finset.card_image_of_injective _ Subtype.val_injective
  let S₁ : Finset (R → Fin 4) := Finset.univ.filter (fun σ => (fib 1 σ).card ≤ R.card / 3)
  let S₂ : Finset (R → Fin 4) := Finset.univ.filter (fun σ =>
    R.card / 3 < (fib 1 σ).card ∧ (fib 2 σ).card ≤ R.card / 3)
  let S₃ : Finset (R → Fin 4) := Finset.univ.filter (fun σ =>
    R.card / 3 < (fib 1 σ).card ∧ R.card / 3 < (fib 2 σ).card)
  have hS₃_le : ∀ σ ∈ S₃, (fib 3 σ).card ≤ R.card / 3 := by
    intro σ hσ
    simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    set s1 := Finset.univ.filter (fun p : R => σ p = 1)
    set s2 := Finset.univ.filter (fun p : R => σ p = 2)
    set s3 := Finset.univ.filter (fun p : R => σ p = 3)
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact absurd e2 (by decide)
    have hd123 : Disjoint (s1 ∪ s2) s3 := by
      rw [Finset.disjoint_left]; intro p h12 h3
      have e3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have e1 := (Finset.mem_filter.mp h1).2; rw [e1] at e3; exact absurd e3 (by decide)
      · have e2 := (Finset.mem_filter.mp h2).2; rw [e2] at e3; exact absurd e3 (by decide)
    have hle : (s1 ∪ s2 ∪ s3).card ≤ R.card := by
      calc (s1 ∪ s2 ∪ s3).card ≤ Fintype.card R := Finset.card_le_univ _
        _ = R.card := Fintype.card_coe R
    rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12] at hle
    dsimp only [s1, s2, s3] at hle
    rw [hfib_card 1 σ, hfib_card 2 σ] at hσ
    rw [hfib_card 3 σ]
    omega
  let f : ι → S → ℝ := fun I A => ∏ q ∈ I.1, (-nsInd A.1 q)
  let G : ι → S → S → ℝ := fun I B C =>
    ∑ σ ∈ S₁.filter (fun σ => fib 1 σ = I.1), ∏ p : R, nsTermNot1 B.1 C.1 p.1 (σ p)
  let g : ι → S → ℝ := fun I B => ∏ q ∈ I.1, (-nsInd B.1 q)
  let H : ι → S → S → ℝ := fun I A C =>
    ∑ σ ∈ S₂.filter (fun σ => fib 2 σ = I.1), ∏ p : R, nsTermNot2 A.1 C.1 p.1 (σ p)
  let h : ι → S → ℝ := fun I C => ∏ q ∈ I.1, (-nsInd C.1 q)
  let K : ι → S → S → ℝ := fun I A B =>
    ∑ σ ∈ S₃.filter (fun σ => fib 3 σ = I.1), ∏ p : R, nsTermNot3 A.1 B.1 p.1 (σ p)
  have hdecomp : ∀ A B C : S, T A B C =
      (∑ I : ι, f I A * G I B C) + (∑ I : ι, g I B * H I A C) + (∑ I : ι, h I C * K I A B) := by
    intro A B C
    have hT_exp : T A B C = ∑ σ : R → Fin 4, ∏ p : R, nsTerm A.1 B.1 C.1 p.1 (σ p) := by
      dsimp only [T]
      rw [← Finset.prod_coe_sort R]
      simp_rw [← nsTerm_sum]
      exact Fintype.prod_sum (fun p : R => fun t : Fin 4 => nsTerm A.1 B.1 C.1 p.1 t)
    have hpart_univ : (Finset.univ : Finset (R → Fin 4)) = S₁ ∪ S₂ ∪ S₃ := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter, true_and, true_iff]
      omega
    have hd12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
    have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]; intro σ h12 h3
      simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter] at h12 h3; omega
    rw [hT_exp, hpart_univ, Finset.sum_union hd123, Finset.sum_union hd12]
    have hfac1 : ∀ σ : R → Fin 4,
        ∏ p : R, nsTerm A.1 B.1 C.1 p.1 (σ p) =
          (∏ q ∈ fib 1 σ, (-nsInd A.1 q)) * (∏ p : R, nsTermNot1 B.1 C.1 p.1 (σ p)) := by
      intro σ
      have h1 : ∏ q ∈ fib 1 σ, (-nsInd A.1 q) =
          ∏ p : R, (if σ p = 1 then -nsInd A.1 p.1 else 1) := by
        rw [Finset.prod_image (fun x _ y _ hxy => Subtype.val_injective hxy), Finset.prod_filter]
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold nsTerm nsTermNot1
      by_cases h0 : (σ p).1 = 0
      · have hne1 : σ p ≠ 1 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h0, hne1]
      · by_cases h1' : (σ p).1 = 1
        · have heq1 : σ p = 1 := Fin.ext h1'
          simp [heq1]
        · have hne1 : σ p ≠ 1 := fun h => h1' (congrArg Fin.val h)
          simp [h0, h1', hne1]
    have hfac2 : ∀ σ : R → Fin 4,
        ∏ p : R, nsTerm A.1 B.1 C.1 p.1 (σ p) =
          (∏ q ∈ fib 2 σ, (-nsInd B.1 q)) * (∏ p : R, nsTermNot2 A.1 C.1 p.1 (σ p)) := by
      intro σ
      have h2 : ∏ q ∈ fib 2 σ, (-nsInd B.1 q) =
          ∏ p : R, (if σ p = 2 then -nsInd B.1 p.1 else 1) := by
        rw [Finset.prod_image (fun x _ y _ hxy => Subtype.val_injective hxy), Finset.prod_filter]
      rw [h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold nsTerm nsTermNot2
      by_cases h0 : (σ p).1 = 0
      · have hne2 : σ p ≠ 2 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h0, hne2]
      · by_cases h1' : (σ p).1 = 1
        · have hne2 : σ p ≠ 2 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1', hne2]
        · by_cases h2' : (σ p).1 = 2
          · have heq2 : σ p = 2 := Fin.ext h2'
            simp [heq2]
          · have hne2 : σ p ≠ 2 := fun h => h2' (congrArg Fin.val h)
            simp [h0, h1', h2', hne2]
    have hfac3 : ∀ σ : R → Fin 4,
        ∏ p : R, nsTerm A.1 B.1 C.1 p.1 (σ p) =
          (∏ q ∈ fib 3 σ, (-nsInd C.1 q)) * (∏ p : R, nsTermNot3 A.1 B.1 p.1 (σ p)) := by
      intro σ
      have h3 : ∏ q ∈ fib 3 σ, (-nsInd C.1 q) =
          ∏ p : R, (if σ p = 3 then -nsInd C.1 p.1 else 1) := by
        rw [Finset.prod_image (fun x _ y _ hxy => Subtype.val_injective hxy), Finset.prod_filter]
      rw [h3, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold nsTerm nsTermNot3
      by_cases h0 : (σ p).1 = 0
      · have hne3 : σ p ≠ 3 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h0, hne3]
      · by_cases h1' : (σ p).1 = 1
        · have hne3 : σ p ≠ 3 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1', hne3]
        · by_cases h2' : (σ p).1 = 2
          · have hne3 : σ p ≠ 3 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [h2', hne3]
          · have heq3 : σ p = 3 := Fin.ext (by have := (σ p).2; omega)
            simp [heq3]
    congr 1
    · congr 1
      · rw [← Finset.sum_fiberwise_of_maps_to (t := R.powerset.filter (fun I => I.card ≤ R.card / 3))
          (g := fib 1)]
        · rw [← Finset.sum_coe_sort (R.powerset.filter (fun I => I.card ≤ R.card / 3))]
          refine Finset.sum_congr rfl fun I _ => ?_
          dsimp only [f, G]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [hfac1 σ, (Finset.mem_filter.mp hσ).2]
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hfib_sub 1 σ, (Finset.mem_filter.mp hσ).2⟩
      · rw [← Finset.sum_fiberwise_of_maps_to (t := R.powerset.filter (fun I => I.card ≤ R.card / 3))
          (g := fib 2)]
        · rw [← Finset.sum_coe_sort (R.powerset.filter (fun I => I.card ≤ R.card / 3))]
          refine Finset.sum_congr rfl fun I _ => ?_
          dsimp only [g, H]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [hfac2 σ, (Finset.mem_filter.mp hσ).2]
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hfib_sub 2 σ, (Finset.mem_filter.mp hσ).2.2⟩
    · rw [← Finset.sum_fiberwise_of_maps_to (t := R.powerset.filter (fun I => I.card ≤ R.card / 3))
        (g := fib 3)]
      · rw [← Finset.sum_coe_sort (R.powerset.filter (fun I => I.card ≤ R.card / 3))]
        refine Finset.sum_congr rfl fun I _ => ?_
        dsimp only [h, K]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [hfac3 σ, (Finset.mem_filter.mp hσ).2]
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hfib_sub 3 σ, hS₃_le σ hσ⟩
  have hsr := slice_rank_diag_le T hdiag hoff f G g H h K hdecomp
  simp only [S, ι, Fintype.card_coe] at hsr
  omega

private lemma card_powerset_le_third (R : Finset ℕ) :
    ((R.powerset.filter (fun I => I.card ≤ R.card / 3)).card : ℝ) ≤
      (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ R.card := by
  have hsum_all : ∑ I ∈ R.powerset, ((1 / 2 : ℝ) ^ I.card) = (3 / 2 : ℝ) ^ R.card := by
    have h1 := Finset.prod_add (f := fun _ : ℕ => (1 / 2 : ℝ)) (g := fun _ : ℕ => (1 : ℝ)) R
    simp only [Finset.prod_const, one_pow, mul_one] at h1
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h1
    exact h1.symm
  have hlower : ((R.powerset.filter (fun I => I.card ≤ R.card / 3)).card : ℝ) *
      (1 / 2 : ℝ) ^ ((R.card : ℝ) / 3) ≤
      ∑ I ∈ R.powerset.filter (fun I => I.card ≤ R.card / 3), ((1 / 2 : ℝ) ^ I.card) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun I hI => ?_
    have hI_le : (I.card : ℝ) ≤ (R.card : ℝ) / 3 := by
      have h1 : I.card ≤ R.card / 3 := (Finset.mem_filter.mp hI).2
      have h2 : 3 * (R.card / 3) ≤ R.card := Nat.mul_div_le R.card 3
      have h3 : (I.card : ℝ) * 3 ≤ (R.card : ℝ) := by exact_mod_cast (by omega : I.card * 3 ≤ R.card)
      linarith
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hI_le
  have hsub_sum : ∑ I ∈ R.powerset.filter (fun I => I.card ≤ R.card / 3), ((1 / 2 : ℝ) ^ I.card) ≤
      ∑ I ∈ R.powerset, ((1 / 2 : ℝ) ^ I.card) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hcomb : ((R.powerset.filter (fun I => I.card ≤ R.card / 3)).card : ℝ) *
      (1 / 2 : ℝ) ^ ((R.card : ℝ) / 3) ≤ (3 / 2 : ℝ) ^ R.card :=
    hlower.trans (hsub_sum.trans hsum_all.le)
  have hdiv : ((R.powerset.filter (fun I => I.card ≤ R.card / 3)).card : ℝ) ≤
      (3 / 2 : ℝ) ^ R.card / (1 / 2 : ℝ) ^ ((R.card : ℝ) / 3) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr hcomb
  refine hdiv.trans_eq ?_
  have h2pos : (0 : ℝ) < 2 := by norm_num
  rw [div_pow, div_pow, one_div, Real.inv_rpow h2pos.le, div_inv_eq_mul,
    ← Real.rpow_natCast (2 : ℝ) R.card, ← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) R.card,
    ← Real.rpow_mul h2pos.le]
  have hexp : (2 : ℝ) / 3 * (R.card : ℝ) = (R.card : ℝ) - (R.card : ℝ) / 3 := by ring
  rw [hexp, Real.rpow_sub h2pos]
  field_simp

private lemma naslund_sawin_equal_union (R : Finset ℕ) (ℱ : Finset (Finset ℕ))
    (hsub : ∀ A ∈ ℱ, A ⊆ R)
    (hfree : ¬ HasEqualUnionTuple 3 ℱ) :
    (ℱ.card : ℝ) ≤ 3 * ((R.card : ℝ) + 1) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ R.card := by
  set 𝒢 : Finset (Finset ℕ) := ℱ.image (fun A => R \ A)
  have hcomp_inj : Set.InjOn (fun A : Finset ℕ => R \ A) ↑ℱ := by
    intro A hA B hB h
    have h1 := congrArg (fun X => R \ X) h
    dsimp only at h1
    rw [Finset.sdiff_sdiff_eq_self (hsub A hA), Finset.sdiff_sdiff_eq_self (hsub B hB)] at h1
    exact h1
  have h𝒢_card : 𝒢.card = ℱ.card := Finset.card_image_of_injOn hcomp_inj
  have h𝒢_sub : ∀ B ∈ 𝒢, B ⊆ R := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, _, rfl⟩
    exact Finset.sdiff_subset
  have h𝒢_sf3 : ∀ X ∈ 𝒢, ∀ Y ∈ 𝒢, ∀ Z ∈ 𝒢, X ≠ Y → X ≠ Z → Y ≠ Z →
      ¬ (X ∩ Y = X ∩ Z ∧ Y ∩ Z = X ∩ Z) := by
    intro X hX Y hY Z hZ hXY hXZ hYZ ⟨h1, h2⟩
    rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
    rcases Finset.mem_image.mp hZ with ⟨C, hC, rfl⟩
    have hAB : A ≠ B := fun h => hXY (by rw [h])
    have hAC : A ≠ C := fun h => hXZ (by rw [h])
    have hBC : B ≠ C := fun h => hYZ (by rw [h])
    have hdem : ∀ U V : Finset ℕ, U ⊆ R → V ⊆ R → R \ ((R \ U) ∩ (R \ V)) = U ∪ V := by
      intro U V hU hV; ext p
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      constructor
      · intro ⟨hpR, hnot⟩
        by_cases hpU : p ∈ U
        · exact Or.inl hpU
        · by_cases hpV : p ∈ V
          · exact Or.inr hpV
          · exfalso; exact hnot ⟨⟨hpR, hpU⟩, ⟨hpR, hpV⟩⟩
      · rintro (hpU | hpV)
        · exact ⟨hU hpU, fun h => h.1.2 hpU⟩
        · exact ⟨hV hpV, fun h => h.2.2 hpV⟩
    have hU12 : A ∪ B = A ∪ C := by
      rw [← hdem A B (hsub A hA) (hsub B hB), ← hdem A C (hsub A hA) (hsub C hC), h1]
    have hU23 : B ∪ C = A ∪ C := by
      rw [← hdem B C (hsub B hB) (hsub C hC), ← hdem A C (hsub A hA) (hsub C hC), h2]
    refine hfree ⟨{A, B, C}, ?_, ?_, A ∪ C, ?_⟩
    · intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hAB, hAC]),
        Finset.card_insert_of_notMem (by simp [hBC]), Finset.card_singleton]
    · intro S₁ hS₁ S₂ hS₂ hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS₁ hS₂
      rcases hS₁ with rfl | rfl | rfl <;> rcases hS₂ with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hU12
      · rfl
      · rw [Finset.union_comm]; exact hU12
      · exact absurd rfl hne
      · exact hU23
      · rw [Finset.union_comm]
      · rw [Finset.union_comm]; exact hU23
      · exact absurd rfl hne
  have hsum : 𝒢.card = ∑ r ∈ Finset.range (R.card + 1), (𝒢.filter (fun B => B.card = r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext B
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hB
        exact ⟨B.card, Nat.lt_succ_of_le (Finset.card_le_card (h𝒢_sub B hB)), hB, rfl⟩
      · rintro ⟨_, _, hB, _⟩; exact hB
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro B h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← h𝒢_card, hsum, Nat.cast_sum]
  calc ∑ r ∈ Finset.range (R.card + 1), ((𝒢.filter (fun B => B.card = r)).card : ℝ)
    _ ≤ ∑ _r ∈ Finset.range (R.card + 1), (3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ R.card) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have h1 := naslund_sawin_uniform_sf3 R r (𝒢.filter (fun B => B.card = r))
        (fun B hB => h𝒢_sub B (Finset.mem_filter.mp hB).1)
        (fun B hB => (Finset.mem_filter.mp hB).2)
        (fun X hX Y hY Z hZ => h𝒢_sf3 X (Finset.mem_filter.mp hX).1
          Y (Finset.mem_filter.mp hY).1 Z (Finset.mem_filter.mp hZ).1)
      have h1R : ((𝒢.filter (fun B => B.card = r)).card : ℝ) ≤
          3 * ((R.powerset.filter (fun I => I.card ≤ R.card / 3)).card : ℝ) := by
        exact_mod_cast h1
      linarith [card_powerset_le_third R]
    _ = 3 * ((R.card : ℝ) + 1) * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ R.card := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring

private noncomputable def primeWeight (P R : Finset ℕ) : ℝ :=
  (∏ p ∈ R, (p : ℝ)⁻¹) * (∏ p ∈ P \ R, (1 - (p : ℝ)⁻¹))

private lemma primeWeight_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (R : Finset ℕ) :
    0 ≤ primeWeight P R := by
  unfold primeWeight
  refine mul_nonneg (Finset.prod_nonneg fun p _ => by positivity) (Finset.prod_nonneg fun p hp => ?_)
  have hp_prime : p.Prime := hP p (Finset.mem_sdiff.mp hp).1
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
  have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  linarith

private lemma sum_primeWeight_powerset_mul (P : Finset ℕ) (c : ℝ) :
    ∑ R ∈ P.powerset, primeWeight P R * c ^ R.card =
      ∏ p ∈ P, (1 + (c - 1) * (p : ℝ)⁻¹) := by
  have h1 := Finset.prod_add (f := fun p : ℕ => c * (p : ℝ)⁻¹)
    (g := fun p : ℕ => 1 - (p : ℝ)⁻¹) P
  have h2 : ∏ p ∈ P, (c * (p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹)) =
      ∏ p ∈ P, (1 + (c - 1) * (p : ℝ)⁻¹) :=
    Finset.prod_congr rfl fun p _ => by ring
  rw [h2] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun R _ => ?_
  unfold primeWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  ring

private lemma sum_primeWeight_supset {P T : Finset ℕ} (hTP : T ⊆ P) :
    ∑ R ∈ P.powerset.filter (fun R => T ⊆ R), primeWeight P R = ∏ p ∈ T, (p : ℝ)⁻¹ := by
  have hbij : ∑ R ∈ P.powerset.filter (fun R => T ⊆ R), primeWeight P R =
      ∑ U ∈ (P \ T).powerset, (∏ p ∈ T, (p : ℝ)⁻¹) * primeWeight (P \ T) U := by
    refine (Finset.sum_bij (fun U _ => T ∪ U) ?_ ?_ ?_ ?_).symm
    · intro U hU
      have hUsub : U ⊆ P \ T := Finset.mem_powerset.mp hU
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hTP (hUsub.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have hd1 : Disjoint T U₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
      have hd2 : Disjoint T U₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
      have h1 : (T ∪ U₁) \ T = (T ∪ U₂) \ T := congrArg (· \ T) heq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h1
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_powerset] at hR
      refine ⟨R \ T, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hR.1 (Finset.Subset.refl T)),
        Finset.union_sdiff_of_subset hR.2⟩
    · intro U hU
      have hd : Disjoint T U := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU)
      have hsdiff : P \ (T ∪ U) = (P \ T) \ U := by ext x; simp; tauto
      unfold primeWeight
      rw [Finset.prod_union hd, hsdiff]
      ring
  rw [hbij, ← Finset.mul_sum]
  have hsum1 := sum_primeWeight_powerset_mul (P \ T) 1
  simp only [one_pow, mul_one, sub_self, zero_mul, add_zero, Finset.prod_const_one] at hsum1
  rw [hsum1, mul_one]

private lemma lcm_eq_prod_union_primeFactors {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Nat.lcm a b = ∏ p ∈ a.primeFactors ∪ b.primeFactors, p := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hsq : Squarefree (Nat.lcm a b) := by
    rw [Nat.squarefree_iff_factorization_le_one hlcm0]
    intro p
    rw [Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply]
    exact max_le ((Nat.squarefree_iff_factorization_le_one ha0).mp ha p)
      ((Nat.squarefree_iff_factorization_le_one hb0).mp hb p)
  have hpf : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, hlcm0, ha0, hb0, ne_eq,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      have hmul : p ∣ a * b := hdvd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
      rcases hp.dvd_mul.mp hmul with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩
  rw [← hpf, Nat.prod_primeFactors_of_squarefree hsq]

private lemma nat_add_one_le_mul_pow (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    ((m : ℝ) + 1) ≤ ((1 + δ) / δ) * (1 + δ) ^ m := by
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have hmul : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hsq : 0 ≤ (k : ℝ) * δ * δ := by positivity
      linarith
  have h1 := hbern (m + 1)
  rw [pow_succ, Nat.cast_succ] at h1
  have h2 : ((m : ℝ) + 1) * δ ≤ (1 + δ) ^ m * (1 + δ) := by linarith
  have h3 : ((m : ℝ) + 1) ≤ ((1 + δ) ^ m * (1 + δ)) / δ := (le_div_iff₀ hδ).mpr h2
  linarith [show ((1 + δ) ^ m * (1 + δ)) / δ = ((1 + δ) / δ) * (1 + δ) ^ m by ring]

private lemma squarefree_harmonic_upper {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hsq : ∀ n ∈ S, Squarefree n)
    (hfree : ¬ HasEqualLcmTuple 3 S) {δ : ℝ} (hδ : 0 < δ) :
    let c : ℝ := 3 / (2 : ℝ) ^ ((2 : ℝ) / 3)
    let c' : ℝ := c * (1 + δ)
    ∑ n ∈ S, (n : ℝ)⁻¹ ≤
      (3 * (1 + δ) / δ) * Real.exp ((c' - 1) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) := by
  intro c c'
  set P : Finset ℕ := Nat.primesLE N
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hpf_sub : ∀ n ∈ S, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hmem := Nat.mem_primeFactors.mp hp
    have hn_le : n ≤ N := (Finset.mem_Icc.mp (hS hn)).2
    have hp_le : p ≤ N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hmem.2.2) hmem.2.1).trans hn_le
    exact Nat.mem_primesLE.mpr ⟨hp_le, hmem.1⟩
  have hinv_eq : ∀ n ∈ S, (n : ℝ)⁻¹ = ∏ p ∈ n.primeFactors, (p : ℝ)⁻¹ := by
    intro n hn
    have hprod := Nat.prod_primeFactors_of_squarefree (hsq n hn)
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, hprod]
    rw [hcast, Finset.prod_inv_distrib]
  have hswap : ∑ n ∈ S, (n : ℝ)⁻¹ =
      ∑ R ∈ P.powerset, primeWeight P R * ((S.filter (fun n => n.primeFactors ⊆ R)).card : ℝ) := by
    calc ∑ n ∈ S, (n : ℝ)⁻¹
      _ = ∑ n ∈ S, ∏ p ∈ n.primeFactors, (p : ℝ)⁻¹ := Finset.sum_congr rfl hinv_eq
      _ = ∑ n ∈ S, ∑ R ∈ P.powerset.filter (fun R => n.primeFactors ⊆ R), primeWeight P R :=
        Finset.sum_congr rfl fun n hn => (sum_primeWeight_supset (hpf_sub n hn)).symm
      _ = ∑ n ∈ S, ∑ R ∈ P.powerset, (if n.primeFactors ⊆ R then primeWeight P R else 0) :=
        Finset.sum_congr rfl fun n _ => by rw [Finset.sum_filter]
      _ = ∑ R ∈ P.powerset, ∑ n ∈ S, (if n.primeFactors ⊆ R then primeWeight P R else 0) :=
        Finset.sum_comm
      _ = ∑ R ∈ P.powerset, primeWeight P R * ((S.filter (fun n => n.primeFactors ⊆ R)).card : ℝ) := by
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_bound : ∀ R ∈ P.powerset,
      ((S.filter (fun n => n.primeFactors ⊆ R)).card : ℝ) ≤ (3 * (1 + δ) / δ) * c' ^ R.card := by
    intro R _
    set SR : Finset ℕ := S.filter (fun n => n.primeFactors ⊆ R)
    set ℱ : Finset (Finset ℕ) := SR.image Nat.primeFactors
    have hinj : Set.InjOn Nat.primeFactors ↑SR := by
      intro a ha b hb h
      have haS := (Finset.mem_filter.mp ha).1
      have hbS := (Finset.mem_filter.mp hb).1
      rw [← Nat.prod_primeFactors_of_squarefree (hsq a haS),
        ← Nat.prod_primeFactors_of_squarefree (hsq b hbS), h]
    have hℱ_card : ℱ.card = SR.card := Finset.card_image_of_injOn hinj
    have hℱ_sub : ∀ A ∈ ℱ, A ⊆ R := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨n, hn, rfl⟩
      exact (Finset.mem_filter.mp hn).2
    have hℱ_free : ¬ HasEqualUnionTuple 3 ℱ := by
      rintro ⟨T, hT, hTcard, U, hU⟩
      obtain ⟨A₁, A₂, A₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
      have hA₁ : A₁ ∈ ℱ := hT (by simp)
      have hA₂ : A₂ ∈ ℱ := hT (by simp)
      have hA₃ : A₃ ∈ ℱ := hT (by simp)
      rcases Finset.mem_image.mp hA₁ with ⟨n₁, hn₁, rfl⟩
      rcases Finset.mem_image.mp hA₂ with ⟨n₂, hn₂, rfl⟩
      rcases Finset.mem_image.mp hA₃ with ⟨n₃, hn₃, rfl⟩
      have hn12 : n₁ ≠ n₂ := fun h => h12 (by rw [h])
      have hn13 : n₁ ≠ n₃ := fun h => h13 (by rw [h])
      have hn23 : n₂ ≠ n₃ := fun h => h23 (by rw [h])
      have hU12 : n₁.primeFactors ∪ n₂.primeFactors = U := hU _ (by simp) _ (by simp) h12
      have hU13 : n₁.primeFactors ∪ n₃.primeFactors = U := hU _ (by simp) _ (by simp) h13
      have hU23 : n₂.primeFactors ∪ n₃.primeFactors = U := hU _ (by simp) _ (by simp) h23
      have hs1 : Squarefree n₁ := hsq n₁ (Finset.mem_filter.mp hn₁).1
      have hs2 : Squarefree n₂ := hsq n₂ (Finset.mem_filter.mp hn₂).1
      have hs3 : Squarefree n₃ := hsq n₃ (Finset.mem_filter.mp hn₃).1
      refine hfree ⟨{n₁, n₂, n₃}, ?_, ?_, ∏ p ∈ U, p, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp hn₁).1
        · exact (Finset.mem_filter.mp hn₂).1
        · exact (Finset.mem_filter.mp hn₃).1
      · rw [Finset.card_insert_of_notMem (by simp [hn12, hn13]),
          Finset.card_insert_of_notMem (by simp [hn23]), Finset.card_singleton]
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · rw [lcm_eq_prod_union_primeFactors hs1 hs2, hU12]
        · rw [lcm_eq_prod_union_primeFactors hs1 hs3, hU13]
        · rw [Nat.lcm_comm, lcm_eq_prod_union_primeFactors hs1 hs2, hU12]
        · exact absurd rfl hab
        · rw [lcm_eq_prod_union_primeFactors hs2 hs3, hU23]
        · rw [Nat.lcm_comm, lcm_eq_prod_union_primeFactors hs1 hs3, hU13]
        · rw [Nat.lcm_comm, lcm_eq_prod_union_primeFactors hs2 hs3, hU23]
        · exact absurd rfl hab
    have hns := naslund_sawin_equal_union R ℱ hℱ_sub hℱ_free
    rw [hℱ_card] at hns
    have hbern := nat_add_one_le_mul_pow δ hδ R.card
    have hc_pos : 0 < c := div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    calc (SR.card : ℝ)
      _ ≤ 3 * ((R.card : ℝ) + 1) * c ^ R.card := hns
      _ ≤ 3 * (((1 + δ) / δ) * (1 + δ) ^ R.card) * c ^ R.card := by gcongr
      _ = (3 * (1 + δ) / δ) * c' ^ R.card := by
        dsimp only [c']; rw [mul_pow]; ring
  have hc_gt1 : 1 < c := by
    dsimp only [c]
    rw [one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)]
    have hpow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_contra hle
    push Not at hle
    have : (3 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by gcongr
    linarith
  have hc'_gt1 : 1 < c' := by
    dsimp only [c']
    nlinarith
  rw [hswap]
  calc ∑ R ∈ P.powerset, primeWeight P R * ((S.filter (fun n => n.primeFactors ⊆ R)).card : ℝ)
    _ ≤ ∑ R ∈ P.powerset, primeWeight P R * ((3 * (1 + δ) / δ) * c' ^ R.card) := by
      refine Finset.sum_le_sum fun R hR =>
        mul_le_mul_of_nonneg_left (hcard_bound R hR) (primeWeight_nonneg hP_prime R)
    _ = (3 * (1 + δ) / δ) * ∑ R ∈ P.powerset, primeWeight P R * c' ^ R.card := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R _ => by ring
    _ = (3 * (1 + δ) / δ) * ∏ p ∈ P, (1 + (c' - 1) * (p : ℝ)⁻¹) := by
      rw [sum_primeWeight_powerset_mul]
    _ ≤ (3 * (1 + δ) / δ) * ∏ p ∈ P, Real.exp ((c' - 1) * (p : ℝ)⁻¹) := by
      gcongr with p _
      linarith [Real.add_one_le_exp ((c' - 1) * (p : ℝ)⁻¹)]
    _ = (3 * (1 + δ) / δ) * Real.exp ((c' - 1) * ∑ p ∈ P, (p : ℝ)⁻¹) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]

private def sqfreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

private def sqfullPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ (n.factorization p)

private def sqfullA (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p),
    p ^ ((n.factorization p - if Odd (n.factorization p) then 3 else 0) / 2)

private def sqfullB (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p ∧ Odd (n.factorization p)), p

private lemma sqfreePart_mul_sqfullPart {n : ℕ} (hn : n ≠ 0) :
    sqfreePart n * sqfullPart n = n := by
  set T₁ := n.primeFactors.filter (fun p => n.factorization p = 1)
  set T₂ := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hunion : T₁ ∪ T₂ = n.primeFactors := by
    ext p
    simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hpos : 0 < n.factorization p := by
        rw [← Nat.support_factorization] at hp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      by_cases h1 : n.factorization p = 1
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, by omega⟩
  have hT₁ : sqfreePart n = ∏ p ∈ T₁, p ^ (n.factorization p) := by
    unfold sqfreePart
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  rw [hT₁, sqfullPart, ← Finset.prod_union hdisj, hunion]
  have hfac := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at hfac

private lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes ha_p (hs_p p hp)).mpr (fun heq => ha (heq ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩

private lemma squarefree_sqfreePart (n : ℕ) : Squarefree (sqfreePart n) :=
  squarefree_prod_primes fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma sqfullPart_eq_sq_mul_cube (n : ℕ) :
    sqfullA n ^ 2 * sqfullB n ^ 3 = sqfullPart n := by
  set T₂ := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
  have hB : sqfullB n ^ 3 = ∏ p ∈ T₂, p ^ (if Odd (n.factorization p) then 3 else 0) := by
    unfold sqfullB
    rw [← Finset.prod_pow]
    have heq : n.primeFactors.filter (fun p => 2 ≤ n.factorization p ∧ Odd (n.factorization p)) =
        T₂.filter (fun p => Odd (n.factorization p)) := by
      ext p; simp [T₂, and_assoc]
    rw [heq, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have hA : sqfullA n ^ 2 =
      ∏ p ∈ T₂, p ^ (2 * ((n.factorization p - if Odd (n.factorization p) then 3 else 0) / 2)) := by
    unfold sqfullA
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hA, hB, ← Finset.prod_mul_distrib]
  unfold sqfullPart
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_add]
  congr 1
  have he2 : 2 ≤ n.factorization p := (Finset.mem_filter.mp hp).2
  by_cases hodd : Odd (n.factorization p)
  · simp only [hodd, ite_true]
    rcases hodd with ⟨k, hk⟩
    omega
  · simp only [hodd, ite_false]
    rw [Nat.not_odd_iff_even] at hodd
    rcases hodd with ⟨k, hk⟩
    omega

private lemma lcm_mul_right_eq (a b q : ℕ) : Nat.lcm (a * q) (b * q) = Nat.lcm a b * q := by
  by_cases hq : q = 0
  · subst hq; simp
  · by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have h1 := Nat.gcd_mul_lcm (a * q) (b * q)
        have h2 := Nat.gcd_mul_lcm a b
        rw [Nat.gcd_mul_right] at h1
        have hg_pos : 0 < Nat.gcd a b * q :=
          Nat.mul_pos (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)) (Nat.pos_of_ne_zero hq)
        have h3 : Nat.gcd a b * q * Nat.lcm (a * q) (b * q) =
            Nat.gcd a b * q * (Nat.lcm a b * q) := by
          calc Nat.gcd a b * q * Nat.lcm (a * q) (b * q)
            _ = a * q * (b * q) := h1
            _ = a * b * q * q := by ring
            _ = Nat.gcd a b * Nat.lcm a b * q * q := by rw [h2]
            _ = Nat.gcd a b * q * (Nat.lcm a b * q) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos h3

private lemma sum_Icc_one_inv_sq_le_two (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ 2)⁻¹ ≤ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hpart : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hpart, Finset.sum_insert (by simp)]
    norm_num
    linarith [sum_Icc_inv_sq_le N]

private lemma harmonic_upper_three {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : ¬ HasEqualLcmTuple 3 A) {δ : ℝ} (hδ : 0 < δ) :
    let c : ℝ := 3 / (2 : ℝ) ^ ((2 : ℝ) / 3)
    let c' : ℝ := c * (1 + δ)
    ∑ n ∈ A, (n : ℝ)⁻¹ ≤
      4 * (3 * (1 + δ) / δ) * Real.exp ((c' - 1) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) := by
  intro c c'
  set B : ℝ := (3 * (1 + δ) / δ) * Real.exp ((c' - 1) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹)
  have hB_nonneg : 0 ≤ B := mul_nonneg (by positivity) (Real.exp_pos _).le
  set Q : Finset ℕ := A.image sqfullPart
  have hpart : ∑ n ∈ A, (n : ℝ)⁻¹ =
      ∑ q ∈ Q, ∑ n ∈ A.filter (fun n => sqfullPart n = q), (n : ℝ)⁻¹ :=
    (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem sqfullPart hn) _).symm
  have hfiber_le : ∀ q ∈ Q,
      ∑ n ∈ A.filter (fun n => sqfullPart n = q), (n : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ * B := by
    intro q hq
    set Aq : Finset ℕ := A.filter (fun n => sqfullPart n = q)
    set Sq : Finset ℕ := Aq.image sqfreePart
    have hq_pos : 0 < q := by
      rcases Finset.mem_image.mp hq with ⟨n₀, hn₀, rfl⟩
      have hn₀_pos : 0 < n₀ := (Finset.mem_Icc.mp (hA hn₀)).1
      have hmul := sqfreePart_mul_sqfullPart hn₀_pos.ne'
      by_contra h0
      have : sqfullPart n₀ = 0 := by omega
      rw [this, mul_zero] at hmul; omega
    have hinj : Set.InjOn sqfreePart ↑Aq := by
      intro x hx y hy heq
      have hxA := (Finset.mem_filter.mp hx).1
      have hyA := (Finset.mem_filter.mp hy).1
      have hx0 : x ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA hxA)).1
      have hy0 : y ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA hyA)).1
      rw [← sqfreePart_mul_sqfullPart hx0, ← sqfreePart_mul_sqfullPart hy0,
        (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, heq]
    have hsum_eq : ∑ n ∈ Aq, (n : ℝ)⁻¹ = (q : ℝ)⁻¹ * ∑ s ∈ Sq, (s : ℝ)⁻¹ := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnA := (Finset.mem_filter.mp hn).1
      have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA hnA)).1
      have hfac := sqfreePart_mul_sqfullPart hn0
      rw [(Finset.mem_filter.mp hn).2] at hfac
      have hcast : (n : ℝ) = (sqfreePart n : ℝ) * (q : ℝ) := by exact_mod_cast hfac.symm
      rw [hcast, mul_inv, mul_comm]
    have hSq_sub : Sq ⊆ Finset.Icc 1 N := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨n, hn, rfl⟩
      have hnIcc := Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hn).1)
      have hfac := sqfreePart_mul_sqfullPart (Nat.pos_iff_ne_zero.mp hnIcc.1)
      rw [(Finset.mem_filter.mp hn).2] at hfac
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra h0
        have : sqfreePart n = 0 := by omega
        rw [this, zero_mul] at hfac; omega
      · calc sqfreePart n ≤ sqfreePart n * q := Nat.le_mul_of_pos_right _ hq_pos
          _ = n := hfac
          _ ≤ N := hnIcc.2
    have hSq_sq : ∀ s ∈ Sq, Squarefree s := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨n, _, rfl⟩
      exact squarefree_sqfreePart n
    have hSq_free : ¬ HasEqualLcmTuple 3 Sq := by
      rintro ⟨T, hT, hTcard, L, hL⟩
      refine hfree ⟨T.image (· * q), ?_, ?_, L * q, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp (hT hs) with ⟨n, hn, rfl⟩
        have hnA := (Finset.mem_filter.mp hn).1
        have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (hA hnA)).1
        have hfac := sqfreePart_mul_sqfullPart hn0
        rw [(Finset.mem_filter.mp hn).2] at hfac
        rwa [hfac]
      · rw [Finset.card_image_of_injective _ (mul_left_injective₀ hq_pos.ne'), hTcard]
      · intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨s₂, hs₂, rfl⟩
        have hs12 : s₁ ≠ s₂ := fun h => hab (by rw [h])
        rw [lcm_mul_right_eq, hL s₁ hs₁ s₂ hs₂ hs12]
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left (squarefree_harmonic_upper hSq_sub hSq_sq hSq_free hδ) (by positivity)
  have hQ_sub : Q ⊆ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image (fun p => p.1 ^ 2 * p.2 ^ 3) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
    have hnIcc := Finset.mem_Icc.mp (hA hn)
    have hfac := sqfreePart_mul_sqfullPart (Nat.pos_iff_ne_zero.mp hnIcc.1)
    have hsf_pos : 0 < sqfullPart n := by
      by_contra h0
      have : sqfullPart n = 0 := by omega
      rw [this, mul_zero] at hfac; omega
    have hsf_le : sqfullPart n ≤ N := by
      have hsf_pos1 : 0 < sqfreePart n := by
        by_contra h0
        have : sqfreePart n = 0 := by omega
        rw [this, zero_mul] at hfac; omega
      calc sqfullPart n ≤ sqfreePart n * sqfullPart n := Nat.le_mul_of_pos_left _ hsf_pos1
        _ = n := hfac
        _ ≤ N := hnIcc.2
    have hab_eq := sqfullPart_eq_sq_mul_cube n
    have ha_pos : 0 < sqfullA n := by
      by_contra h0
      have : sqfullA n = 0 := by omega
      rw [this] at hab_eq; simp at hab_eq; omega
    have hb_pos : 0 < sqfullB n := by
      by_contra h0
      have : sqfullB n = 0 := by omega
      rw [this] at hab_eq; simp at hab_eq; omega
    have ha_le : sqfullA n ≤ N := by
      calc sqfullA n ≤ sqfullA n ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ sqfullA n ^ 2 * sqfullB n ^ 3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hb_pos)
        _ = sqfullPart n := hab_eq
        _ ≤ N := hsf_le
    have hb_le : sqfullB n ≤ N := by
      calc sqfullB n ≤ sqfullB n ^ 3 := Nat.le_self_pow (by norm_num) _
        _ ≤ sqfullA n ^ 2 * sqfullB n ^ 3 := Nat.le_mul_of_pos_left _ (Nat.pow_pos ha_pos)
        _ = sqfullPart n := hab_eq
        _ ≤ N := hsf_le
    exact Finset.mem_image.mpr ⟨(sqfullA n, sqfullB n),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩,
      hab_eq⟩
  have hQ_sum : ∑ q ∈ Q, (q : ℝ)⁻¹ ≤ 4 := by
    calc ∑ q ∈ Q, (q : ℝ)⁻¹
      _ ≤ ∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image (fun p : ℕ × ℕ => p.1 ^ 2 * p.2 ^ 3), (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, ((p.1 ^ 2 * p.2 ^ 3 : ℕ) : ℝ)⁻¹ :=
        Finset.sum_image_le_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) (fun _ _ => by positivity)
      _ = (∑ a ∈ Finset.Icc 1 N, ((a : ℝ) ^ 2)⁻¹) * (∑ b ∈ Finset.Icc 1 N, ((b : ℝ) ^ 3)⁻¹) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast; rw [mul_inv]
      _ ≤ 2 * 2 := by
        have hsq2 := sum_Icc_one_inv_sq_le_two N
        have hcube2 : ∑ b ∈ Finset.Icc 1 N, ((b : ℝ) ^ 3)⁻¹ ≤ 2 := by
          refine (Finset.sum_le_sum fun b hb => ?_).trans hsq2
          have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
          have hpow : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := by nlinarith
          exact inv_anti₀ (by positivity) hpow
        exact mul_le_mul hsq2 hcube2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      _ = 4 := by norm_num
  calc ∑ n ∈ A, (n : ℝ)⁻¹
    _ = ∑ q ∈ Q, ∑ n ∈ A.filter (fun n => sqfullPart n = q), (n : ℝ)⁻¹ := hpart
    _ ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ * B := Finset.sum_le_sum hfiber_le
    _ = (∑ q ∈ Q, (q : ℝ)⁻¹) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 4 * B := mul_le_mul_of_nonneg_right hQ_sum hB_nonneg
    _ = 4 * (3 * (1 + δ) / δ) * Real.exp ((c' - 1) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) := by
      dsimp only [B]; ring

theorem erdos_856.variants.tang_zhang_three_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, f 3 N ≤ Real.log N ^ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3) - 1 + ε) := by
  set c : ℝ := 3 / (2 : ℝ) ^ ((2 : ℝ) / 3)
  have hc_pos : 0 < c := div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  set δ : ℝ := ε / (2 * c)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  set c' : ℝ := c * (1 + δ)
  have hc'_eq : c' - 1 = c - 1 + ε / 2 := by
    dsimp only [c', δ]; field_simp; ring
  have hc'_gt1 : 1 < c' := by
    have hc_gt1 : 1 < c := by
      dsimp only [c]
      rw [one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)]
      have hpow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      by_contra hle
      push Not at hle
      have : (3 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by gcongr
      linarith
    dsimp only [c']; nlinarith
  obtain ⟨C₂, _hC₂_pos, hC₂⟩ := mertens_second_bounds
  set K : ℝ := 4 * (3 * (1 + δ) / δ) * Real.exp ((c' - 1) * C₂)
  have hpow_top : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3, hpow_top.eventually_ge_atTop K] with N hN3 hK_le
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  refine f_le_of_forall (by omega) fun A hA hfree => ?_
  have hup := harmonic_upper_three hA hfree hδ_pos
  have hmert := (hC₂ N hN3).2
  have hexp_le : Real.exp ((c' - 1) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) ≤
      Real.exp ((c' - 1) * C₂) * Real.log (N : ℝ) ^ (c' - 1) := by
    have h1 : (c' - 1) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ ≤
        (c' - 1) * (Real.log (Real.log (N : ℝ)) + C₂) :=
      mul_le_mul_of_nonneg_left hmert (by linarith)
    calc Real.exp ((c' - 1) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹)
      _ ≤ Real.exp ((c' - 1) * (Real.log (Real.log (N : ℝ)) + C₂)) := Real.exp_le_exp.mpr h1
      _ = Real.exp ((c' - 1) * C₂) * Real.exp (Real.log (Real.log (N : ℝ)) * (c' - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp ((c' - 1) * C₂) * Real.log (N : ℝ) ^ (c' - 1) := by
        rw [Real.rpow_def_of_pos hlogN_pos]
  calc ∑ n ∈ A, (n : ℝ)⁻¹
    _ ≤ 4 * (3 * (1 + δ) / δ) * Real.exp ((c' - 1) * ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) := hup
    _ ≤ 4 * (3 * (1 + δ) / δ) * (Real.exp ((c' - 1) * C₂) * Real.log (N : ℝ) ^ (c' - 1)) := by
      gcongr
    _ = K * Real.log (N : ℝ) ^ (c' - 1) := by dsimp only [K]; ring
    _ ≤ Real.log (N : ℝ) ^ (ε / 2) * Real.log (N : ℝ) ^ (c' - 1) := by
      gcongr
    _ = Real.log (N : ℝ) ^ (c - 1 + ε) := by
      rw [← Real.rpow_add hlogN_pos, hc'_eq]
      congr 1; ring

end Erdos856
