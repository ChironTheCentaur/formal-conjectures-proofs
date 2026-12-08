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

public import FormalConjecturesProofs.Artin.Defs

/-!
# Target 1 Layer A (H6): Hooley's Elementary Bound for Large `q`

For `|a| ≥ 2`, `x : ℕ`, and threshold `ξ > 0`, every prime `p < x` splitting in `K_q` for some
prime `q > ξ` satisfies `p ∣ |a|^(2m) - 1` with `1 ≤ m ≤ ⌊x / ξ⌋₊`. Summing the prime-factor
counts over `1 ≤ m ≤ M` yields the unconditional bound
`#largeRangeSet a x ξ ≤ M * (M + 1) * (Nat.log 2 a.natAbs + 1)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace ArtinLayerA

/-- Primes `p < x` satisfying `splitsInKummer a q p` for some prime `q > ξ`. -/
noncomputable def largeRangeSet (a : ℤ) (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  open scoped Classical in
  (Finset.range x).filter fun p => ∃ q : ℕ, q.Prime ∧ ξ < (q : ℝ) ∧ splitsInKummer a q p

private lemma card_primeFactors_le_log2 {N : ℕ} (hN : 0 < N) :
    N.primeFactors.card ≤ Nat.log 2 N := by
  have h1 : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  exact Nat.le_log_of_pow_le (by norm_num) h1

private lemma log2_pow_le (b e : ℕ) :
    Nat.log 2 (b ^ e) ≤ e * (Nat.log 2 b + 1) := by
  have hlt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have hpow : b ^ e ≤ 2 ^ (e * (Nat.log 2 b + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hlt.le e
  calc Nat.log 2 (b ^ e)
      ≤ Nat.log 2 (2 ^ (e * (Nat.log 2 b + 1))) := Nat.log_mono_right hpow
    _ = e * (Nat.log 2 b + 1) := Nat.log_pow (by norm_num) _

/-- **H6 (Hooley's large-`q` bound)**: for `|a| ≥ 2`, `ξ > 0`, and `M = ⌊x / ξ⌋₊`,
the number of primes `p < x` splitting in `K_q` for some prime `q > ξ` is at most
`M * (M + 1) * (Nat.log 2 a.natAbs + 1)`. -/
theorem card_largeRangeSet_le {a : ℤ} (ha : 2 ≤ a.natAbs) (x : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    (largeRangeSet a x ξ).card ≤
      ⌊(x : ℝ) / ξ⌋₊ * (⌊(x : ℝ) / ξ⌋₊ + 1) * (Nat.log 2 a.natAbs + 1) := by
  classical
  set M : ℕ := ⌊(x : ℝ) / ξ⌋₊
  have hsub : largeRangeSet a x ξ ⊆
      (Finset.Icc 1 M).biUnion (fun m => (a.natAbs ^ (2 * m) - 1).primeFactors) := by
    intro p hp
    rw [largeRangeSet, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hpx, q, hq, hξq, hpp, _, hqd, hqpow⟩
    set m : ℕ := (p - 1) / q
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hpp.one_lt
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hp1 hqd) hq.pos
    have hm_mul : m * q = p - 1 := Nat.div_mul_cancel hqd
    have hm_le : m ≤ M := by
      apply Nat.le_floor
      rw [le_div_iff₀ hξ]
      have h1 : (m : ℝ) * ξ ≤ (m : ℝ) * (q : ℝ) := by gcongr
      have h2 : (m : ℝ) * (q : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hm_mul
      have h3 : ((p - 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show p - 1 ≤ x by omega)
      linarith
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, ?_⟩
    have hpow2 : (a : ZMod p) ^ (2 * m) = 1 := by
      rw [mul_comm, pow_mul, hqpow, one_pow]
    have hpow_abs : ((a.natAbs ^ (2 * m) : ℕ) : ℤ) = a ^ (2 * m) := by
      push_cast
      rw [pow_mul, pow_mul, sq_abs]
    have hge1 : 1 ≤ a.natAbs ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
    have hgt1 : 1 < a.natAbs ^ (2 * m) :=
      lt_of_lt_of_le (Nat.one_lt_pow (by omega) (by norm_num)) (Nat.pow_le_pow_left ha _)
    have hdvdZ : (p : ℤ) ∣ ((a.natAbs ^ (2 * m) - 1 : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_sub hge1, hpow_abs]
      push_cast
      rw [hpow2, sub_self]
    have hdvdN : p ∣ a.natAbs ^ (2 * m) - 1 := Int.ofNat_dvd.mp hdvdZ
    exact Nat.mem_primeFactors.mpr ⟨hpp, hdvdN, by omega⟩
  calc (largeRangeSet a x ξ).card
      ≤ ((Finset.Icc 1 M).biUnion (fun m => (a.natAbs ^ (2 * m) - 1).primeFactors)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (a.natAbs ^ (2 * m) - 1).primeFactors.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.Icc 1 M, 2 * m * (Nat.log 2 a.natAbs + 1) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hgt1 : 1 < a.natAbs ^ (2 * m) :=
          lt_of_lt_of_le (Nat.one_lt_pow (by omega) (by norm_num)) (Nat.pow_le_pow_left ha _)
        calc (a.natAbs ^ (2 * m) - 1).primeFactors.card
            ≤ Nat.log 2 (a.natAbs ^ (2 * m) - 1) := card_primeFactors_le_log2 (by omega)
          _ ≤ Nat.log 2 (a.natAbs ^ (2 * m)) := Nat.log_mono_right (Nat.sub_le _ _)
          _ ≤ 2 * m * (Nat.log 2 a.natAbs + 1) := log2_pow_le a.natAbs (2 * m)
    _ = (∑ m ∈ Finset.Icc 1 M, 2 * m) * (Nat.log 2 a.natAbs + 1) := by
        rw [Finset.sum_mul]
    _ = M * (M + 1) * (Nat.log 2 a.natAbs + 1) := by
        congr 1
        induction M with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          ring

end ArtinLayerA
