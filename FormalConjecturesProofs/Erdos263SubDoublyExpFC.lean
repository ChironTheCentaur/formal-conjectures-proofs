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
public import FormalConjecturesProofs.Erdos263IrrationalitySeqFC

@[expose] public section

open Filter
open scoped Topology

namespace Erdos263

/-!
# Erdős Problem 263: Sub-Doubly-Exponential Criterion of Kovač and Tao

We prove `Erdos263.erdos_263.variants.sub_doubly_exponential`: if `a : ℕ → ℕ` is a strictly
increasing sequence with `∑ 1 / a n < ∞` and `a (n + 1) / (a n) ^ 2 → 0`, then `a` is not an
irrationality sequence.

## Proof Overview

Assuming `IsIrrationalitySequence a`, we construct a positive integer sequence `b : ℕ → ℕ` with
`a n / b n → 1` whose reciprocal series converges to a rational number, yielding a contradiction.

For each `k`, we set `M k := ⌊(1 + ε k) * a k⌋₊`, where `ε (m + 1) := 8 * a (m + 1) / (a m)^2 +
4 / a (m + 1) → 0`. For `k` past a threshold `N` where `ε ≤ 1`, the interval
`[1 / M (k + 1), 1 / a (k + 1)]` has width at least `1 / (a k)^2`, exceeding the maximum gap
`1 / (c * (c + 1)) ≤ 1 / (a k)^2` between consecutive reciprocals `1 / c` with `a k ≤ c ≤ M k`.
Consequently, the tail sum intervals `[L n, R n]` satisfy a covering property: any `x ∈ [L n, R n]`
has some `c ∈ [a n, M n]` with `x - 1 / c ∈ [L (n + 1), R (n + 1)]`. Starting from a rational
`q ∈ (L N, R N)` and iterating greedily yields a sequence `b` with `a n ≤ b n ≤ M n` for `n ≥ N`
and `∑' n, 1 / b n ∈ ℚ`.
-/

/-- Width lower bound for `[1 / M, 1 / B]` when `M = ⌊(1 + E) * B⌋₊`, `E ≤ 1`, and
`E = 8 * (B / A^2) + 4 / B`. -/
private lemma recip_gap_ge_inv_sq {A B : ℝ} {M : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hBM : B ≤ (M : ℝ))
    (hE_le : 8 * (B / A ^ 2) + 4 / B ≤ 1)
    (hM_le : (M : ℝ) ≤ (1 + (8 * (B / A ^ 2) + 4 / B)) * B)
    (hM_gt : (1 + (8 * (B / A ^ 2) + 4 / B)) * B - 1 < (M : ℝ)) :
    1 / A ^ 2 ≤ 1 / B - 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hB hBM
  have hM_le_2B : (M : ℝ) ≤ 2 * B := by nlinarith
  have hEB : (8 * (B / A ^ 2) + 4 / B) * B = 8 * B ^ 2 / A ^ 2 + 4 := by
    field_simp [hA.ne', hB.ne']
  have hdiff_gt : 8 * B ^ 2 / A ^ 2 + 3 < (M : ℝ) - B := by linarith
  have hA2_pos : (0 : ℝ) < A ^ 2 := by positivity
  have hdiff_mul : 8 * B ^ 2 ≤ ((M : ℝ) - B) * A ^ 2 := by
    have h1 : (8 * B ^ 2 / A ^ 2) * A ^ 2 < ((M : ℝ) - B) * A ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) hA2_pos
    rw [div_mul_cancel₀ _ hA2_pos.ne'] at h1
    exact le_of_lt h1
  have hBM_le : B * (M : ℝ) ≤ 2 * B ^ 2 := by nlinarith
  have hsub : 1 / B - 1 / (M : ℝ) = ((M : ℝ) - B) / (B * (M : ℝ)) := by
    field_simp [hB.ne', hM_pos.ne']
  rw [hsub, div_le_div_iff₀ hA2_pos (mul_pos hB hM_pos)]
  nlinarith

/-- Consecutive reciprocals starting at `c ≥ a > 0` differ by at most `1 / a^2`. -/
private lemma consec_recip_sub_le {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) :
    1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ) ≤ 1 / (a : ℝ) ^ 2 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hc_ge : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac
  have hc_pos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le ha_pos hc_ge
  have hc1_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
  have hsub :
      1 / (c : ℝ) - 1 / ((c + 1 : ℕ) : ℝ) = 1 / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp [hc_pos.ne', (show (c : ℝ) + 1 ≠ 0 by positivity)]
    ring
  rw [hsub]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hc1_ge : (a : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  nlinarith

/-- Greedy single-step covering lemma for tail reciprocal intervals. -/
private lemma greedy_step {a M : ℕ} {L R L' R' x : ℝ}
    (ha : 0 < a) (haM : a ≤ M)
    (hL_eq : L = 1 / (M : ℝ) + L')
    (hR_eq : R = 1 / (a : ℝ) + R')
    (hwidth : 1 / (a : ℝ) ^ 2 ≤ R' - L')
    (hxL : L ≤ x) (hxR : x ≤ R) :
    ∃ c : ℕ, a ≤ c ∧ c ≤ M ∧ L' ≤ x - 1 / (c : ℝ) ∧ x - 1 / (c : ℝ) ≤ R' := by
  let S : Finset ℕ := (Finset.Icc a M).filter (fun c => x ≤ 1 / (c : ℝ) + R')
  have ha_mem : a ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, haM⟩, by linarith⟩
  have hS_ne : S.Nonempty := ⟨a, ha_mem⟩
  let c : ℕ := S.max' hS_ne
  have hc_mem : c ∈ S := Finset.max'_mem S hS_ne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hc_mem
  obtain ⟨⟨hac, hcM⟩, hcx⟩ := hc_mem
  refine ⟨c, hac, hcM, ?_, by linarith⟩
  rcases eq_or_lt_of_le hcM with hce | hlt
  · rw [hce]
    linarith
  · have hc1_not_mem : c + 1 ∉ S := by
      intro hmem
      have hle : c + 1 ≤ c := Finset.le_max' S (c + 1) hmem
      omega
    have hc1_icc : c + 1 ∈ Finset.Icc a M := by
      simp only [Finset.mem_Icc]
      omega
    have hc1_lt : 1 / ((c + 1 : ℕ) : ℝ) + R' < x :=
      lt_of_not_ge (fun hle => hc1_not_mem (Finset.mem_filter.mpr ⟨hc1_icc, hle⟩))
    have hgap := consec_recip_sub_le ha hac
    linarith

/--
Kovač and Tao [KoTa24] proved that any strictly increasing sequence $a_n$ such that
$\sum \frac{1}{a_n}$ converges and $\lim \frac{a_{n+1}}{a_n^2} = 0$ is not
an irrationality sequence in the above sense.

[KoTa24] Kovač, V. and Tao T., On several irrationality problems for Ahmes series.
         arXiv:2406.17593 (2024).
-/
theorem erdos_263.variants.sub_doubly_exponential (a: ℕ -> ℕ)
    (ha' : StrictMono a)
    (ha'' : Summable (fun n : ℕ => 1 / (a n : ℝ)))
    (ha''' : atTop.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n ^ 2) (𝓝 0)) :
    ¬ IsIrrationalitySequence a := by
  intro h_irr
  have _ := ha'
  have ha_pos : ∀ n : ℕ, 0 < a n := h_irr.1
  have h_all := h_irr.2.2
  -- Define the relative margin sequence `ε` tending to 0.
  let ε : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => 8 * ((a (m + 1) : ℝ) / (a m : ℝ) ^ 2) + 4 / (a (m + 1) : ℝ)
  have hε_nonneg : ∀ k : ℕ, 0 ≤ ε k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ m => positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 : Tendsto (fun m : ℕ => 8 * ((a (m + 1) : ℝ) / (a m : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => (a (m + 1) : ℝ) / (a m : ℝ) ^ 2) atTop (𝓝 0) := by
        simpa [Nat.cast_pow] using ha'''
      simpa using h0.const_mul (8 : ℝ)
    have h2 : Tendsto (fun m : ℕ => 4 / (a (m + 1) : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => 1 / (a (m + 1) : ℝ)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mpr ha''.tendsto_atTop_zero
      simpa [div_eq_mul_inv] using h0.const_mul (4 : ℝ)
    simpa [ε] using h1.add h2
  -- Choose threshold `N` past which `ε k ≤ 1`.
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_tendsto 1 (by norm_num)
  have hε_le_one : ∀ k : ℕ, N ≤ k → ε k ≤ 1 := by
    intro k hk
    have hdist := hN k hk
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith
  -- Define upper endpoints `M k := ⌊(1 + ε k) * a k⌋₊`.
  let M : ℕ → ℕ := fun k => ⌊(1 + ε k) * (a k : ℝ)⌋₊
  have ha_le_M : ∀ k : ℕ, a k ≤ M k := by
    intro k
    refine Nat.le_floor ?_
    have hεk := hε_nonneg k
    have hak : (0 : ℝ) ≤ (a k : ℝ) := by positivity
    nlinarith
  have hM_le : ∀ k : ℕ, (M k : ℝ) ≤ (1 + ε k) * (a k : ℝ) := by
    intro k
    exact Nat.floor_le (mul_nonneg (by linarith [hε_nonneg k]) (by positivity))
  have hM_gt : ∀ k : ℕ, (1 + ε k) * (a k : ℝ) - 1 < (M k : ℝ) := by
    intro k
    linarith [Nat.lt_floor_add_one ((1 + ε k) * (a k : ℝ))]
  -- Define lower and upper term sequences `u` and `v`, and tail sums `L` and `R`.
  let v : ℕ → ℝ := fun k => 1 / (a k : ℝ)
  let u : ℕ → ℝ := fun k => 1 / (M k : ℝ)
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k => by positivity
  have hu_le_v : ∀ k : ℕ, u k ≤ v k := by
    intro k
    exact one_div_le_one_div_of_le (by exact_mod_cast ha_pos k) (by exact_mod_cast ha_le_M k)
  have hu_sum : Summable u := Summable.of_nonneg_of_le hu_nonneg hu_le_v ha''
  have hu_shift : ∀ n : ℕ, Summable (fun j => u (j + n)) :=
    fun n => (summable_nat_add_iff n).mpr hu_sum
  have hv_shift : ∀ n : ℕ, Summable (fun j => v (j + n)) :=
    fun n => (summable_nat_add_iff n).mpr ha''
  let L : ℕ → ℝ := fun n => ∑' j, u (j + n)
  let R : ℕ → ℝ := fun n => ∑' j, v (j + n)
  have hL_nonneg : ∀ n : ℕ, 0 ≤ L n := fun n => tsum_nonneg (fun j => hu_nonneg _)
  have hL_le_R : ∀ n : ℕ, L n ≤ R n :=
    fun n => (hu_shift n).tsum_le_tsum (fun j => hu_le_v _) (hv_shift n)
  have hL_succ : ∀ n : ℕ, L n = u n + L (n + 1) := by
    intro n
    have h := (hu_shift n).tsum_eq_zero_add
    simpa [L, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hR_succ : ∀ n : ℕ, R n = v n + R (n + 1) := by
    intro n
    have h := (hv_shift n).tsum_eq_zero_add
    simpa [R, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hwidth : ∀ n : ℕ, N ≤ n → 1 / (a n : ℝ) ^ 2 ≤ R (n + 1) - L (n + 1) := by
    intro n hn
    have hgap : 1 / (a n : ℝ) ^ 2 ≤ v (n + 1) - u (n + 1) :=
      recip_gap_ge_inv_sq
        (by exact_mod_cast ha_pos n)
        (by exact_mod_cast ha_pos (n + 1))
        (by exact_mod_cast ha_le_M (n + 1))
        (hε_le_one (n + 1) (by omega))
        (hM_le (n + 1))
        (hM_gt (n + 1))
    have hLR2 := hL_le_R (n + 2)
    have hR1 := hR_succ (n + 1)
    have hL1 := hL_succ (n + 1)
    linarith
  have hR_tendsto : Tendsto R atTop (𝓝 0) := by
    have hpart : Tendsto (fun n => ∑ i ∈ Finset.range n, v i) atTop (𝓝 (∑' i, v i)) :=
      ha''.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun n => (∑' i, v i) - ∑ i ∈ Finset.range n, v i) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' i, v i)).sub hpart
    refine hsub.congr (fun n => ?_)
    have hEq := ha''.sum_add_tsum_nat_add n
    change (∑ i ∈ Finset.range n, v i) + R n = ∑' i, v i at hEq
    linarith
  -- Pick a rational target `q ∈ (L N, R N)`.
  have hLN_lt_RN : L N < R N := by
    have h1 := hL_succ N
    have h2 := hR_succ N
    have h3 := hu_le_v N
    have h4 := hwidth N le_rfl
    have h5 : (0 : ℝ) < 1 / (a N : ℝ) ^ 2 := by
      have : (0 : ℝ) < (a N : ℝ) := by exact_mod_cast ha_pos N
      positivity
    linarith
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hLN_lt_RN
  -- Iteratively build the greedy remainders `rem k ∈ [L (N + k), R (N + k)]` and denominators `c k`.
  have one_step : ∀ (k : ℕ) (x : ℝ), L (N + k) ≤ x ∧ x ≤ R (N + k) →
      ∃ c : ℕ, a (N + k) ≤ c ∧ c ≤ M (N + k) ∧
        L (N + (k + 1)) ≤ x - 1 / (c : ℝ) ∧ x - 1 / (c : ℝ) ≤ R (N + (k + 1)) := by
    intro k x ⟨hxL, hxR⟩
    have hstep := greedy_step
      (ha_pos (N + k)) (ha_le_M (N + k))
      (hL_succ (N + k)) (hR_succ (N + k))
      (hwidth (N + k) (Nat.le_add_right N k))
      hxL hxR
    simpa [Nat.add_assoc] using hstep
  let stepFn : (k : ℕ) → { x : ℝ // L (N + k) ≤ x ∧ x ≤ R (N + k) } →
      { x : ℝ // L (N + (k + 1)) ≤ x ∧ x ≤ R (N + (k + 1)) } :=
    fun k prev =>
      let h := one_step k prev.1 prev.2
      let c₀ : ℕ := Classical.choose h
      ⟨prev.1 - 1 / (c₀ : ℝ),
        (Classical.choose_spec h).2.2.1,
        (Classical.choose_spec h).2.2.2⟩
  let recState : (k : ℕ) → { x : ℝ // L (N + k) ≤ x ∧ x ≤ R (N + k) } :=
    Nat.rec ⟨(q : ℝ), le_of_lt hq_gt, le_of_lt hq_lt⟩ stepFn
  let rem : ℕ → ℝ := fun k => (recState k).1
  let c : ℕ → ℕ := fun k => Classical.choose (one_step k (recState k).1 (recState k).2)
  have hc_ge : ∀ k : ℕ, a (N + k) ≤ c k :=
    fun k => (Classical.choose_spec (one_step k (recState k).1 (recState k).2)).1
  have hc_le : ∀ k : ℕ, c k ≤ M (N + k) :=
    fun k => (Classical.choose_spec (one_step k (recState k).1 (recState k).2)).2.1
  have hrem_zero : rem 0 = (q : ℝ) := rfl
  have hrem_succ : ∀ k : ℕ, rem (k + 1) = rem k - 1 / (c k : ℝ) := fun _ => rfl
  have hpartial : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / (c i : ℝ)) = (q : ℝ) - rem k := by
    intro k
    induction k with
    | zero => simp [hrem_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hrem_succ]
      ring
  have hrem_tendsto : Tendsto rem atTop (𝓝 0) := by
    have hR_shift : Tendsto (fun k => R (N + k)) atTop (𝓝 0) := by
      have h := (tendsto_add_atTop_iff_nat N).mpr hR_tendsto
      simpa [Nat.add_comm] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_shift
      (fun k => le_trans (hL_nonneg (N + k)) (recState k).2.1)
      (fun k => (recState k).2.2)
  have hc_hasSum : HasSum (fun i : ℕ => 1 / (c i : ℝ)) (q : ℝ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
    have h : Tendsto (fun k => (q : ℝ) - rem k) atTop (𝓝 (q : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (q : ℝ))).sub hrem_tendsto
    exact h.congr (fun k => (hpartial k).symm)
  -- Assemble the full perturbation sequence `b : ℕ → ℕ`.
  let b : ℕ → ℕ := fun n => if n < N then a n else c (n - N)
  have hb_ge : ∀ n : ℕ, N ≤ n → b n = c (n - N) := by
    intro n hn
    simp [b, show ¬ n < N by omega]
  have hb_pos : ∀ n : ℕ, 0 < b n := by
    intro n
    dsimp only [b]
    split_ifs with hn
    · exact ha_pos n
    · have hge := hc_ge (n - N)
      have hadd : N + (n - N) = n := by omega
      rw [hadd] at hge
      exact lt_of_lt_of_le (ha_pos n) hge
  have hb_tendsto : Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) atTop (𝓝 1) := by
    have hlow_tendsto : Tendsto (fun n : ℕ => 1 / (1 + ε n)) atTop (𝓝 1) := by
      have hden : Tendsto (fun n : ℕ => 1 + ε n) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hε_tendsto
      simpa [one_div] using hden.inv₀ (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
    · refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hadd : N + (n - N) = n := by omega
      have hb_le_M : b n ≤ M n := by
        rw [hb_ge n hn]
        simpa [hadd] using hc_le (n - N)
      have hbn_le : (b n : ℝ) ≤ (1 + ε n) * (a n : ℝ) :=
        le_trans (by exact_mod_cast hb_le_M) (hM_le n)
      have h1ε_pos : (0 : ℝ) < 1 + ε n := by linarith [hε_nonneg n]
      have hb_rpos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb_pos n
      rw [div_le_div_iff₀ h1ε_pos hb_rpos]
      linarith
    · refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hadd : N + (n - N) = n := by omega
      have ha_le_b : a n ≤ b n := by
        rw [hb_ge n hn]
        simpa [hadd] using hc_ge (n - N)
      have hb_rpos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb_pos n
      exact (div_le_one hb_rpos).mpr (by exact_mod_cast ha_le_b)
  -- Show `∑' n, 1 / (b n : ℝ)` is rational, contradicting `IsIrrationalitySequence a`.
  have hb_shift_hasSum : HasSum (fun k : ℕ => 1 / (b (k + N) : ℝ)) (q : ℝ) := by
    refine hc_hasSum.congr_fun (fun k => ?_)
    have hbk : b (k + N) = c k := by
      rw [hb_ge (k + N) (Nat.le_add_left N k)]
      simp
    rw [hbk]
  have hb_summable : Summable (fun n : ℕ => 1 / (b n : ℝ)) :=
    (summable_nat_add_iff N).mp hb_shift_hasSum.summable
  have htsum_eq :
      (∑' n : ℕ, 1 / (b n : ℝ)) = (∑ i ∈ Finset.range N, 1 / (b i : ℝ)) + (q : ℝ) := by
    have hsplit := hb_summable.sum_add_tsum_nat_add N
    rw [hb_shift_hasSum.tsum_eq] at hsplit
    exact hsplit.symm
  let r : ℚ := (∑ i ∈ Finset.range N, (1 / (b i : ℚ))) + q
  have hr_eq : (r : ℝ) = ∑' n : ℕ, 1 / (b n : ℝ) := by
    rw [htsum_eq]
    simp [r]
  exact h_all b ⟨hb_pos, hb_tendsto⟩ ⟨r, hr_eq⟩

end Erdos263
