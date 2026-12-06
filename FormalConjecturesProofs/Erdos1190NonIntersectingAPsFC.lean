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

open Filter Real

open scoped Topology

/-- The scale $L(n)=\exp(\sqrt{\log n\log\log n})$. -/
noncomputable def scaleL (n : ℕ) : ℝ := exp (sqrt (log n * log (log n)))

namespace Erdos1190

/--
$\epsilon_m$ is the supremum of $\sum \frac{1}{n_i}$ over all finite sequences
$m<n_1<\cdots<n_k$ for which there exist congruences $a_i\pmod{n_i}$ such that no integer
satisfies two such congruences.
-/
noncomputable def eps (m : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, m < n) ∧
    (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) ∧
    (∑ n ∈ S, (n : ℝ)⁻¹) = s}

/-! ### Section 1: Basic congruence, CRT, and `eps` helpers -/

private lemma card_modEq_range {M d : ℕ} (hd : 0 < d) (hdM : d ∣ M) (a : ℤ) :
    ((Finset.range M).filter (fun x : ℕ => (x : ℤ) ≡ a [ZMOD (d : ℤ)])).card = M / d := by
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  let r : ℕ := (a % (d : ℤ)).toNat
  have hr_nonneg : (0 : ℤ) ≤ a % (d : ℤ) := Int.emod_nonneg a (ne_of_gt hdZ)
  have hr_cast : (r : ℤ) = a % (d : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < d := by
    have h1 : (r : ℤ) < (d : ℤ) := hr_cast ▸ Int.emod_lt_of_pos a hdZ
    exact Int.ofNat_lt.mp h1
  have hr_mod : (r : ℤ) ≡ a [ZMOD (d : ℤ)] := by
    rw [Int.ModEq, hr_cast, Int.emod_emod]
  have hM : d * (M / d) = M := Nat.mul_div_cancel' hdM
  rw [← Finset.card_range (M / d)]
  refine Finset.card_bij (fun (x : ℕ) _ => x / d) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact Nat.div_lt_of_lt_mul (by rw [hM]; exact hx.1)
  · intro x₁ hx₁ x₂ hx₂ hdiv
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have hmod : (x₁ : ℤ) ≡ (x₂ : ℤ) [ZMOD (d : ℤ)] := hx₁.2.trans hx₂.2.symm
    have hrem : x₁ % d = x₂ % d := by
      have := Int.ModEq.eq hmod
      exact Int.ofNat.inj (by simpa [Int.natCast_emod] using this)
    have hx₁_eq := (Nat.div_add_mod x₁ d).symm
    have hx₂_eq := (Nat.div_add_mod x₂ d).symm
    rw [hx₁_eq, hx₂_eq, hdiv, hrem]
  · intro q hq
    simp only [Finset.mem_range] at hq
    refine ⟨q * d + r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · calc q * d + r < q * d + d := Nat.add_lt_add_left hr_lt (q * d)
          _ = (q + 1) * d := by ring
          _ ≤ (M / d) * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hq)
          _ = M := by rw [mul_comm, hM]
      · have h1 : ((q * d + r : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (d : ℤ)] := by
          rw [Int.ModEq]
          push_cast
          simp [Int.add_emod]
        exact h1.trans hr_mod
    · rw [mul_comm q d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr_lt, add_zero]

private lemma card_modEq_inter_range {k M : ℕ} (d : Fin k → ℕ) (a : Fin k → ℤ)
    (hd : ∀ i, 0 < d i) (hdM : ∀ i, d i ∣ M) :
    ((Finset.range M).filter (fun x : ℕ => ∀ i, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)])).card ≤
      M / (Finset.univ.lcm d) := by
  set L : ℕ := Finset.univ.lcm d
  have hL_pos : 0 < L := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have := Finset.lcm_eq_zero_iff.mp h0
    rcases this with ⟨i, _, hi⟩
    exact (hd i).ne' hi
  have hLM : L ∣ M := Finset.lcm_dvd (fun i _ => hdM i)
  set S := (Finset.range M).filter (fun x : ℕ => ∀ i, (x : ℤ) ≡ a i [ZMOD (d i : ℤ)])
  by_cases hS : S.Nonempty
  · rcases hS with ⟨x₀, hx₀⟩
    have hx₀_mod : ∀ i, (x₀ : ℤ) ≡ a i [ZMOD (d i : ℤ)] := (Finset.mem_filter.mp hx₀).2
    have hsub : S ⊆ (Finset.range M).filter (fun x : ℕ => (x : ℤ) ≡ (x₀ : ℤ) [ZMOD (L : ℤ)]) := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_range] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rw [Int.modEq_iff_dvd]
      have hdiv_all : ∀ i ∈ (Finset.univ : Finset (Fin k)), (d i : ℤ) ∣ ((x₀ : ℤ) - (x : ℤ)) := by
        intro i _
        exact Int.modEq_iff_dvd.mp ((hx.2 i).trans (hx₀_mod i).symm)
      have hnat_div : ∀ i ∈ (Finset.univ : Finset (Fin k)), d i ∣ Int.natAbs ((x₀ : ℤ) - (x : ℤ)) := by
        intro i hi
        exact Int.ofNat_dvd_left.mp (hdiv_all i hi)
      have hL_dvd : L ∣ Int.natAbs ((x₀ : ℤ) - (x : ℤ)) := Finset.lcm_dvd hnat_div
      exact Int.ofNat_dvd_left.mpr hL_dvd
    calc S.card
        ≤ ((Finset.range M).filter (fun x : ℕ => (x : ℤ) ≡ (x₀ : ℤ) [ZMOD (L : ℤ)])).card :=
          Finset.card_le_card hsub
      _ = M / L := card_modEq_range hL_pos hLM (x₀ : ℤ)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private lemma exists_modEq_of_gcd_dvd {n₁ n₂ : ℕ} {a₁ a₂ : ℤ}
    (h : (Nat.gcd n₁ n₂ : ℤ) ∣ (a₂ - a₁)) :
    ∃ x : ℤ, x ≡ a₁ [ZMOD (n₁ : ℤ)] ∧ x ≡ a₂ [ZMOD (n₂ : ℤ)] := by
  rcases h with ⟨t, ht⟩
  let u : ℤ := Nat.gcdA n₁ n₂
  let v : ℤ := Nat.gcdB n₁ n₂
  have hbez : (Nat.gcd n₁ n₂ : ℤ) = (n₁ : ℤ) * u + (n₂ : ℤ) * v := Nat.gcd_eq_gcd_ab n₁ n₂
  refine ⟨a₁ + (n₁ : ℤ) * (u * t), ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨-(u * t), by ring⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨v * t, ?_⟩
    have : a₂ - (a₁ + (n₁ : ℤ) * (u * t)) = (a₂ - a₁) - (n₁ : ℤ) * u * t := by ring
    rw [this, ht, hbez]
    ring

private lemma exists_crt_fin : ∀ {k : ℕ} (q r : Fin k → ℕ),
    (∀ i j, i ≠ j → Nat.Coprime (q i) (q j)) →
    ∃ a : ℤ, ∀ i : Fin k, a ≡ (r i : ℤ) [ZMOD (q i : ℤ)]
  | 0, _, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | k + 1, q, r, hcop => by
    have hcop' : ∀ i j : Fin k, i ≠ j → Nat.Coprime (q i.succ) (q j.succ) := by
      intro i j hij
      exact hcop i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    rcases exists_crt_fin (fun i => q i.succ) (fun i => r i.succ) hcop' with ⟨a', ha'⟩
    let Q : ℕ := ∏ i : Fin k, q i.succ
    have hQ_cop : Nat.Coprime (q 0) Q := by
      refine Nat.Coprime.prod_right (fun i _ => ?_)
      exact hcop 0 i.succ (Fin.succ_ne_zero i).symm
    have hgcd : (Nat.gcd (q 0) Q : ℤ) ∣ (a' - (r 0 : ℤ)) := by
      rw [hQ_cop.gcd_eq_one]
      simp
    rcases exists_modEq_of_gcd_dvd hgcd with ⟨x, hx0, hxQ⟩
    refine ⟨x, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · exact hx0
    · intro j
      have hdvd : (q j.succ : ℤ) ∣ (Q : ℤ) :=
        Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      exact (Int.ModEq.of_dvd hdvd hxQ).trans (ha' j)

private lemma sum_inv_le_one (S : Finset ℕ) (a : ℕ → ℤ) (hpos : ∀ n ∈ S, 0 < n)
    (hdisj : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) :
    ∑ n ∈ S, (n : ℝ)⁻¹ ≤ 1 := by
  let M : ℕ := S.lcm id
  have hM_pos : 0 < M := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨n, hn, hn0⟩
    exact (hpos n hn).ne' hn0
  let C : ℕ → Finset ℕ := fun n => (Finset.range M).filter (fun x : ℕ => (x : ℤ) ≡ a n [ZMOD (n : ℤ)])
  have hpair : (S : Set ℕ).PairwiseDisjoint C := by
    intro n hn n' hn' hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [C, Finset.mem_filter] at hx hx'
    exact hdisj n hn n' hn' hne ⟨(x : ℤ), hx.2, hx'.2⟩
  have hcard_union : (S.biUnion C).card ≤ M := by
    calc (S.biUnion C).card
        ≤ (Finset.range M).card := by
          refine Finset.card_le_card ?_
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨n, _, hxn⟩
          exact (Finset.mem_filter.mp hxn).1
      _ = M := Finset.card_range M
  have hsum_card : ∑ n ∈ S, (C n).card ≤ M := by
    rw [← Finset.card_biUnion hpair]
    exact hcard_union
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsum_real : ∑ n ∈ S, ((M : ℝ) * (n : ℝ)⁻¹) ≤ (M : ℝ) := by
    have hterm : ∀ n ∈ S, ((C n).card : ℝ) = (M : ℝ) * (n : ℝ)⁻¹ := by
      intro n hn
      have hdM : n ∣ M := Finset.dvd_lcm hn
      rw [card_modEq_range (hpos n hn) hdM (a n)]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos n hn).ne'
      rw [Nat.cast_div hdM hn_ne, div_eq_mul_inv]
    calc ∑ n ∈ S, ((M : ℝ) * (n : ℝ)⁻¹)
        = ∑ n ∈ S, ((C n).card : ℝ) := Finset.sum_congr rfl (fun n hn => (hterm n hn).symm)
      _ = ((∑ n ∈ S, (C n).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (M : ℝ) := Nat.cast_le.mpr hsum_card
  rw [← Finset.mul_sum] at hsum_real
  nlinarith

private lemma validSet_nonempty (m : ℕ) :
    ({s : ℝ | ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, m < n) ∧
      (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) ∧
      (∑ n ∈ S, (n : ℝ)⁻¹) = s}).Nonempty := by
  exact ⟨0, ∅, fun _ => 0, by simp, by simp, by simp⟩

private lemma validSet_bddAbove (m : ℕ) :
    BddAbove {s : ℝ | ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, m < n) ∧
      (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) ∧
      (∑ n ∈ S, (n : ℝ)⁻¹) = s} := by
  refine ⟨1, ?_⟩
  rintro s ⟨S, a, hS, hdisj, rfl⟩
  exact sum_inv_le_one S a (fun n hn => Nat.zero_lt_of_lt (hS n hn)) hdisj

private lemma eps_nonneg (m : ℕ) : 0 ≤ eps m := by
  refine le_csSup (validSet_bddAbove m) ?_
  exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩

private lemma le_eps_of_valid {m : ℕ} {S : Finset ℕ} {a : ℕ → ℤ}
    (hS : ∀ n ∈ S, m < n)
    (hdisj : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) :
    ∑ n ∈ S, (n : ℝ)⁻¹ ≤ eps m :=
  le_csSup (validSet_bddAbove m) ⟨S, a, hS, hdisj, rfl⟩

/-! ### Section 2: Elementary logarithm and Chebyshev prime-sum bounds -/

private lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h2 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h3 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
      linarith
    linarith

private lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    log x ≤ 4 * sqrt (sqrt x) := by
  have h1 : 0 < sqrt (sqrt x) := sqrt_pos.mpr (sqrt_pos.mpr hx)
  have h2 : log (sqrt (sqrt x)) ≤ sqrt (sqrt x) :=
    (log_le_sub_one_of_pos h1).trans (by linarith)
  have h3 : log (sqrt (sqrt x)) = log x / 4 := by
    rw [log_sqrt (sqrt_nonneg x), log_sqrt hx.le]
    ring
  linarith

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    log x ≤ 2 * sqrt x := by
  have h1 : 0 < sqrt x := sqrt_pos.mpr hx
  have h2 : log (sqrt x) ≤ sqrt x := (log_le_sub_one_of_pos h1).trans (by linarith)
  rw [log_sqrt hx.le] at h2
  linarith

private lemma primeCounting_le_four_mul_div_log {n : ℕ} (hn : 10000 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ 4 * (n : ℝ) / log (n : ℝ) := by
  have hn_real : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < log (n : ℝ) := log_pos hn_gt1
  have hpi := Chebyshev.pi_le_log4_mul_div hn_gt1
  rw [Nat.floor_natCast] at hpi
  have hlog4 : log (4 : ℝ) ≤ 1.4 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, log_mul two_ne_zero two_ne_zero]
    linarith [Real.log_two_lt_d9]
  have hlog_sqrt : log (sqrt (n : ℝ)) = log (n : ℝ) / 2 := log_sqrt hn_pos.le
  have hterm1 : log 4 * (n : ℝ) / log (sqrt (n : ℝ)) ≤ 2.8 * (n : ℝ) / log (n : ℝ) := by
    rw [hlog_sqrt]
    have : log 4 * (n : ℝ) / (log (n : ℝ) / 2) = 2 * log 4 * (n : ℝ) / log (n : ℝ) := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by nlinarith) hlog_pos.le
  have hss : (10 : ℝ) ≤ sqrt (sqrt (n : ℝ)) := by
    have h1 : (100 : ℝ) ≤ sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]
      linarith
    rw [Real.le_sqrt (by norm_num) (sqrt_nonneg _)]
    linarith
  have hterm2 : sqrt (n : ℝ) ≤ 1.2 * (n : ℝ) / log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hlog_bd : log (n : ℝ) ≤ 4 * sqrt (sqrt (n : ℝ)) := log_le_four_sqrt_sqrt hn_pos
    have hmul : sqrt (n : ℝ) * log (n : ℝ) ≤ sqrt (n : ℝ) * (4 * sqrt (sqrt (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hlog_bd (sqrt_nonneg _)
    have hsq : sqrt (sqrt (n : ℝ)) * sqrt (sqrt (n : ℝ)) = sqrt (n : ℝ) :=
      mul_self_sqrt (sqrt_nonneg _)
    have hsq2 : sqrt (n : ℝ) * sqrt (n : ℝ) = (n : ℝ) := mul_self_sqrt hn_pos.le
    have h4le : 4 * sqrt (sqrt (n : ℝ)) ≤ 1.2 * sqrt (n : ℝ) := by nlinarith
    nlinarith [sqrt_nonneg (n : ℝ)]
  calc (Nat.primeCounting n : ℝ)
      ≤ log 4 * (n : ℝ) / log (sqrt (n : ℝ)) + sqrt (n : ℝ) := hpi
    _ ≤ 2.8 * (n : ℝ) / log (n : ℝ) + 1.2 * (n : ℝ) / log (n : ℝ) := add_le_add hterm1 hterm2
    _ = 4 * (n : ℝ) / log (n : ℝ) := by ring

private lemma sum_log_primes_Ioc_eq_theta_sub (a b : ℕ) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, log (p : ℝ) =
      Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log b, Chebyshev.theta_eq_sum_primesLE_log a]
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
  have hsdiff : Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hpb, hp⟩, hna⟩
      have hgt : a < p := by
        by_contra h
        exact hna ⟨by omega, hp⟩
      exact ⟨⟨hgt, hpb⟩, hp⟩
    · rintro ⟨⟨hap, hpb⟩, hp⟩
      exact ⟨⟨hpb, hp⟩, fun h => by omega⟩
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

private lemma sum_inv_primes_Ioc_ge {n : ℕ} (hn : 10000 ≤ n) :
    (1 : ℝ) / (25 * log ((25 * n : ℕ) : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc n (25 * n)).filter Nat.Prime, ((p : ℝ))⁻¹ := by
  have hn_real : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h25n_pos : (0 : ℝ) < ((25 * n : ℕ) : ℝ) := by push_cast; linarith
  have h25n_gt1 : (1 : ℝ) < ((25 * n : ℕ) : ℝ) := by push_cast; linarith
  have hlog25_pos : 0 < log ((25 * n : ℕ) : ℝ) := log_pos h25n_gt1
  have hth_hi := Chebyshev.theta_ge (25 * n)
  have hth_lo := Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hlog2 : (0.69 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 : log (4 : ℝ) ≤ 1.4 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, log_mul two_ne_zero two_ne_zero]
    linarith [Real.log_two_lt_d9]
  have hss : (10 : ℝ) ≤ sqrt (sqrt (n : ℝ)) := by
    have h1 : (100 : ℝ) ≤ sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
    rw [Real.le_sqrt (by norm_num) (sqrt_nonneg _)]; linarith
  have hsqn : (100 : ℝ) ≤ sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
  have hsqrt25n : sqrt ((25 * n : ℕ) : ℝ) = 5 * sqrt (n : ℝ) := by
    push_cast
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 25)]
    have : sqrt 25 = 5 := by rw [show (25 : ℝ) = 5 * 5 by norm_num, sqrt_mul_self (by norm_num)]
    rw [this]
  have hlog25_bd : log ((25 * n : ℕ) : ℝ) ≤ 10 * sqrt (sqrt (n : ℝ)) := by
    have h1 : log ((25 * n : ℕ) : ℝ) ≤ 4 * sqrt (sqrt ((25 * n : ℕ) : ℝ)) :=
      log_le_four_sqrt_sqrt h25n_pos
    rw [hsqrt25n] at h1
    have h3 : sqrt (5 * sqrt (n : ℝ)) ≤ 2.5 * sqrt (sqrt (n : ℝ)) := by
      rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
      have : sqrt 5 ≤ 2.5 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [sqrt_nonneg (sqrt (n : ℝ))]
    linarith
  have hlog25p1 : log (((25 * n : ℕ) : ℝ) + 1) ≤ 12 * sqrt (n : ℝ) := by
    have h1 : log (((25 * n : ℕ) : ℝ) + 1) ≤ 2 * sqrt (((25 * n : ℕ) : ℝ) + 1) :=
      log_le_two_sqrt (by linarith)
    have h2 : sqrt (((25 * n : ℕ) : ℝ) + 1) ≤ 6 * sqrt (n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      push_cast
      rw [mul_pow, sq_sqrt hn_pos.le]
      linarith
    linarith
  have hdiff : (n : ℝ) ≤ Chebyshev.theta ((25 * n : ℕ) : ℝ) - Chebyshev.theta (n : ℝ) := by
    have hsq1 : sqrt (sqrt (n : ℝ)) * sqrt (sqrt (n : ℝ)) = sqrt (n : ℝ) :=
      mul_self_sqrt (sqrt_nonneg _)
    have hsq2 : sqrt (n : ℝ) * sqrt (n : ℝ) = (n : ℝ) := mul_self_sqrt hn_pos.le
    have hterm_b : 2 * sqrt ((25 * n : ℕ) : ℝ) * log ((25 * n : ℕ) : ℝ) ≤ 10 * (n : ℝ) := by
      rw [hsqrt25n]
      have h1 : 10 * sqrt (n : ℝ) * log ((25 * n : ℕ) : ℝ) ≤
          10 * sqrt (n : ℝ) * (10 * sqrt (sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog25_bd (by positivity)
      have h2 : 10 * sqrt (sqrt (n : ℝ)) ≤ sqrt (n : ℝ) := by nlinarith
      nlinarith [sqrt_nonneg (n : ℝ)]
    have hterm_c : log (((25 * n : ℕ) : ℝ) + 1) ≤ (n : ℝ) := by nlinarith
    have h25cast : ((25 * n : ℕ) : ℝ) = 25 * (n : ℝ) := by push_cast; ring
    have hth_hi' : 25 * (n : ℝ) * log 2 - log (((25 * n : ℕ) : ℝ) + 1) -
        2 * sqrt ((25 * n : ℕ) : ℝ) * log ((25 * n : ℕ) : ℝ) ≤
        Chebyshev.theta ((25 * n : ℕ) : ℝ) := by
      simpa [h25cast] using hth_hi
    nlinarith
  have hsum_log :
      ∑ p ∈ (Finset.Ioc n (25 * n)).filter Nat.Prime, log (p : ℝ) ≤
        ((25 * n : ℕ) : ℝ) * log ((25 * n : ℕ) : ℝ) *
          ∑ p ∈ (Finset.Ioc n (25 * n)).filter Nat.Prime, ((p : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hp.1.1)
    have hp_le : (p : ℝ) ≤ ((25 * n : ℕ) : ℝ) := Nat.cast_le.mpr hp.1.2
    have hlog_le : log (p : ℝ) ≤ log ((25 * n : ℕ) : ℝ) := log_le_log hp_pos hp_le
    have hmul : (p : ℝ) * log (p : ℝ) ≤ ((25 * n : ℕ) : ℝ) * log ((25 * n : ℕ) : ℝ) :=
      mul_le_mul hp_le hlog_le (log_nonneg (by exact_mod_cast hp.2.one_lt.le)) h25n_pos.le
    calc log (p : ℝ) = (p : ℝ) * log (p : ℝ) * ((p : ℝ))⁻¹ := by field_simp
      _ ≤ ((25 * n : ℕ) : ℝ) * log ((25 * n : ℕ) : ℝ) * ((p : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hp_pos.le)
  rw [sum_log_primes_Ioc_eq_theta_sub n (25 * n) (by omega)] at hsum_log
  have hprod_pos : 0 < ((25 * n : ℕ) : ℝ) * log ((25 * n : ℕ) : ℝ) :=
    mul_pos h25n_pos hlog25_pos
  have hdiv : (n : ℝ) / (((25 * n : ℕ) : ℝ) * log ((25 * n : ℕ) : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc n (25 * n)).filter Nat.Prime, ((p : ℝ))⁻¹ := by
    rw [div_le_iff₀ hprod_pos]
    linarith
  have heq : (n : ℝ) / (((25 * n : ℕ) : ℝ) * log ((25 * n : ℕ) : ℝ)) =
      (1 : ℝ) / (25 * log ((25 * n : ℕ) : ℝ)) := by
    push_cast
    field_simp
  rwa [heq] at hdiv

private lemma sum_inv_primes_dyadic_le {a : ℕ} (ha : 2 ≤ a) :
    ∑ p ∈ (Finset.Ioc a (2 * a)).filter Nat.Prime, ((p : ℝ))⁻¹ ≤ 3 / log (a : ℝ) := by
  have ha_real : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hlog_pos : 0 < log (a : ℝ) := log_pos (by linarith)
  have hstep :
      ((a : ℝ) * log (a : ℝ)) *
          ∑ p ∈ (Finset.Ioc a (2 * a)).filter Nat.Prime, ((p : ℝ))⁻¹ ≤
        ∑ p ∈ (Finset.Ioc a (2 * a)).filter Nat.Prime, log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hp.1.1)
    have ha_le_p : (a : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.1.1.le
    have hlog_le : log (a : ℝ) ≤ log (p : ℝ) := log_le_log ha_pos ha_le_p
    have h1 : (a : ℝ) * log (a : ℝ) ≤ (p : ℝ) * log (p : ℝ) :=
      mul_le_mul ha_le_p hlog_le hlog_pos.le hp_pos.le
    calc (a : ℝ) * log (a : ℝ) * ((p : ℝ))⁻¹
        ≤ (p : ℝ) * log (p : ℝ) * ((p : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hp_pos.le)
      _ = log (p : ℝ) := by field_simp
  rw [sum_log_primes_Ioc_eq_theta_sub a (2 * a) (by omega)] at hstep
  have hth_hi := Chebyshev.theta_le_log4_mul_x (by positivity : (0 : ℝ) ≤ ((2 * a : ℕ) : ℝ))
  have hth_lo := Chebyshev.theta_nonneg (a : ℝ)
  have hlog4 : log (4 : ℝ) ≤ 1.5 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, log_mul two_ne_zero two_ne_zero]
    linarith [Real.log_two_lt_d9]
  have hbound : Chebyshev.theta ((2 * a : ℕ) : ℝ) - Chebyshev.theta (a : ℝ) ≤ 3 * (a : ℝ) := by
    have h2a : ((2 * a : ℕ) : ℝ) = 2 * (a : ℝ) := by push_cast; ring
    rw [h2a] at hth_hi ⊢
    nlinarith
  have hprod_pos : 0 < (a : ℝ) * log (a : ℝ) := mul_pos ha_pos hlog_pos
  have hdiv : ∑ p ∈ (Finset.Ioc a (2 * a)).filter Nat.Prime, ((p : ℝ))⁻¹ ≤
      (3 * (a : ℝ)) / ((a : ℝ) * log (a : ℝ)) := by
    rw [le_div_iff₀ hprod_pos]
    linarith
  have heq : (3 * (a : ℝ)) / ((a : ℝ) * log (a : ℝ)) = 3 / log (a : ℝ) := by
    field_simp
  rwa [heq] at hdiv

private lemma sum_inv_range_le_log_add_one (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, ((r : ℝ))⁻¹ ≤ log (N : ℝ) + 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) := by
        rw [← log_div hn1_pos.ne' hn_pos.ne']
        have h1 : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          have := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
          rwa [inv_div] at this
        have h2 : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        linarith
      linarith

private lemma sum_inv_primes_le {x : ℕ} (hx : 4 ≤ x) :
    ∑ p ∈ Nat.primesLE x, ((p : ℝ))⁻¹ ≤ 6 * log (log (x : ℝ)) + 12 := by
  set R : ℕ := Nat.log 2 x
  have hR_ge : 2 ≤ R := by
    have h2 : 2 ^ 2 ≤ x := by omega
    exact Nat.le_log_of_pow_le (by norm_num) h2
  have hR_pos : 0 < R := by omega
  have hsub : Nat.primesLE x ⊆ insert 2 ((Finset.Icc 1 R).biUnion
      (fun r => (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime)) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    by_cases hp2 : p = 2
    · subst hp2; simp
    · refine Finset.mem_insert_of_mem ?_
      rw [Finset.mem_biUnion]
      set r := Nat.log 2 p
      have hr_ge : 1 ≤ r := by
        have : 2 ^ 1 ≤ p := by have := hp.2.two_le; omega
        exact Nat.le_log_of_pow_le (by norm_num) this
      have hr_le : r ≤ R := Nat.log_mono_right hp.1
      have hp_gt : 2 ^ r < p := by
        have hle : 2 ^ r ≤ p := Nat.pow_log_le_self 2 hp.2.ne_zero
        by_contra h
        have heq : p = 2 ^ r := by omega
        have h2dvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega)
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp h2dvd
        exact hp2 this.symm
      have hp_le : p ≤ 2 * 2 ^ r := by
        have hlt : p < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
        rw [pow_succ'] at hlt
        omega
      refine ⟨r, Finset.mem_Icc.mpr ⟨hr_ge, hr_le⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp_gt, hp_le⟩, hp.2⟩
  have hsum_le :
      ∑ p ∈ Nat.primesLE x, ((p : ℝ))⁻¹ ≤
        (2 : ℝ)⁻¹ + ∑ r ∈ Finset.Icc 1 R,
          ∑ p ∈ (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime, ((p : ℝ))⁻¹ := by
    calc ∑ p ∈ Nat.primesLE x, ((p : ℝ))⁻¹
        ≤ ∑ p ∈ insert 2 ((Finset.Icc 1 R).biUnion
            (fun r => (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime)), ((p : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (2 : ℝ)⁻¹ + ∑ p ∈ (Finset.Icc 1 R).biUnion
            (fun r => (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime), ((p : ℝ))⁻¹ := by
          by_cases h2m : 2 ∈ (Finset.Icc 1 R).biUnion
              (fun r => (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime)
          · rw [Finset.insert_eq_of_mem h2m]; linarith
          · rw [Finset.sum_insert h2m]; push_cast; linarith
      _ ≤ (2 : ℝ)⁻¹ + ∑ r ∈ Finset.Icc 1 R,
            ∑ p ∈ (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime, ((p : ℝ))⁻¹ := by
          gcongr
          exact sum_biUnion_le_sum_sum _ _ _ (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hterm : ∀ r ∈ Finset.Icc 1 R,
      ∑ p ∈ (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime, ((p : ℝ))⁻¹ ≤
        5 * ((r : ℝ))⁻¹ := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have h2r : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
    have hd := sum_inv_primes_dyadic_le h2r
    have hlog2r : log ((2 ^ r : ℕ) : ℝ) = (r : ℝ) * log 2 := by
      push_cast; rw [log_pow]
    rw [hlog2r] at hd
    have hlog2 : (0.6 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ∑ p ∈ (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime, ((p : ℝ))⁻¹
        ≤ 3 / ((r : ℝ) * log 2) := hd
      _ ≤ 3 / ((r : ℝ) * 0.6) := by
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = 5 * ((r : ℝ))⁻¹ := by field_simp; ring
  have hR_bound : (R : ℝ) ≤ log (x : ℝ) / log 2 := by
    have hpow : ((2 ^ R : ℕ) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
    have hlog := log_le_log (by positivity) hpow
    push_cast at hlog
    rw [log_pow] at hlog
    rw [le_div_iff₀ (log_pos one_lt_two)]
    exact hlog
  have hlogR : log (R : ℝ) ≤ log (log (x : ℝ)) + 1 := by
    have hx_pos : (0 : ℝ) < log (x : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < x))
    have hR_posR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
    calc log (R : ℝ)
        ≤ log (log (x : ℝ) / log 2) := log_le_log hR_posR hR_bound
      _ = log (log (x : ℝ)) - log (log 2) := log_div hx_pos.ne' (log_pos one_lt_two).ne'
      _ ≤ log (log (x : ℝ)) + 1 := by
          have : -(1 : ℝ) ≤ log (log 2) := by
            have h1 : (0.5 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
            have h2 : log (0.5 : ℝ) ≤ log (log 2) := log_le_log (by norm_num) h1
            have h3 : log (0.5 : ℝ) = -log 2 := by
              rw [show (0.5 : ℝ) = (2 : ℝ)⁻¹ by norm_num, log_inv]
            linarith [Real.log_two_lt_d9]
          linarith
  have hsum_r : ∑ r ∈ Finset.Icc 1 R, 5 * ((r : ℝ))⁻¹ ≤ 5 * (log (log (x : ℝ)) + 2) := by
    rw [← Finset.mul_sum]
    have := sum_inv_range_le_log_add_one R
    linarith
  have h1 : ∑ r ∈ Finset.Icc 1 R,
      ∑ p ∈ (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime, ((p : ℝ))⁻¹ ≤
      ∑ r ∈ Finset.Icc 1 R, 5 * ((r : ℝ))⁻¹ := Finset.sum_le_sum hterm
  have hloglog_nonneg : 0 ≤ log (log (x : ℝ)) := by
    apply log_nonneg
    have h4 : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog4 : (1 : ℝ) ≤ log 4 := by
      have : (4 : ℝ) = 2 * 2 := by norm_num
      rw [this, log_mul two_ne_zero two_ne_zero]
      linarith [Real.log_two_gt_d9]
    exact hlog4.trans (log_le_log (by norm_num) h4)
  linarith

/-! ### Section 3: Lower bound (`erdos_1190.variants.lower_bound`) -/

private def rankIn (S : Finset ℕ) (x : ℕ) : ℕ :=
  (S.filter (· < x)).card

private lemma rankIn_lt_card {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    rankIn S x < S.card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have : x ∈ S.filter (· < x) := h.symm ▸ hx
  exact Nat.lt_irrefl x (Finset.mem_filter.mp this).2

private lemma rankIn_lt_of_lt {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hxy : x < y) :
    rankIn S x < rankIn S y := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩
  · intro h
    have hx_in : x ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← h] at hx_in
    exact Nat.lt_irrefl x (Finset.mem_filter.mp hx_in).2

private lemma rankIn_injOn {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (heq : rankIn S x = rankIn S y) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (rankIn_lt_of_lt hx hlt))
  · rfl
  · exact absurd heq (ne_of_gt (rankIn_lt_of_lt hy hgt))

private lemma prod_prime_chain_inj {k : ℕ} {P : Fin k → Finset ℕ} {A B : Fin k → ℕ}
    (hP : ∀ i, ∀ p ∈ P i, p.Prime ∧ A i < p ∧ p ≤ B i)
    (hsep : ∀ i j : Fin k, i < j → B i ≤ A j)
    {f g : Fin k → ℕ} (hf : f ∈ Fintype.piFinset P) (hg : g ∈ Fintype.piFinset P)
    (heq : ∏ i : Fin k, f i = ∏ i : Fin k, g i) : f = g := by
  funext i
  have hfi_mem : f i ∈ P i := Fintype.mem_piFinset.mp hf i
  have hfi := hP i (f i) hfi_mem
  have hdvd : f i ∣ ∏ j : Fin k, g j := heq ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  rcases (Prime.dvd_finsetProd_iff hfi.1.prime _).mp hdvd with ⟨j, _, hfj⟩
  have hgj_mem : g j ∈ P j := Fintype.mem_piFinset.mp hg j
  have hgj := hP j (g j) hgj_mem
  have hfeq : f i = g j := (Nat.prime_dvd_prime_iff_eq hfi.1 hgj.1).mp hfj
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := hsep i j hlt
      omega
    · rfl
    · have := hsep j i hgt
      omega
  subst hij
  exact hfeq

private lemma chain_valid {m m₀ k : ℕ} (hk : 0 < k) (hm₀ : m₀.Prime)
    (P : Fin k → Finset ℕ) (A B : Fin k → ℕ)
    (hP : ∀ i, ∀ p ∈ P i, p.Prime ∧ A i < p ∧ p ≤ B i)
    (hm₀_lt : m₀ ≤ A ⟨0, hk⟩)
    (hsep : ∀ i j : Fin k, i < j → B i ≤ A j)
    (hcard0 : (P ⟨0, hk⟩).card ≤ m₀)
    (hcard_step : ∀ (j : ℕ) (hj : j + 1 < k), (P ⟨j + 1, hj⟩).card ≤ A ⟨j, by omega⟩)
    (hgt_m : ∀ f ∈ Fintype.piFinset P, m < m₀ * ∏ i : Fin k, f i) :
    (m₀ : ℝ)⁻¹ * ∏ i : Fin k, ∑ p ∈ P i, ((p : ℝ))⁻¹ ≤ eps m := by
  classical
  let I : Finset (Fin k → ℕ) := Fintype.piFinset P
  let prodMod : (Fin k → ℕ) → ℕ := fun f => m₀ * ∏ i : Fin k, f i
  have hinj : Set.InjOn prodMod (I : Set (Fin k → ℕ)) := by
    intro f hf g hg heq
    have heq' : ∏ i : Fin k, f i = ∏ i : Fin k, g i :=
      Nat.eq_of_mul_eq_mul_left hm₀.pos heq
    exact prod_prime_chain_inj hP hsep hf hg heq'
  have hcrt : ∀ f ∈ I, ∃ a : ℤ,
      a ≡ (rankIn (P ⟨0, hk⟩) (f ⟨0, hk⟩) : ℤ) [ZMOD (m₀ : ℤ)] ∧
      (∀ (j : ℕ) (hj : j + 1 < k),
        a ≡ (rankIn (P ⟨j + 1, hj⟩) (f ⟨j + 1, hj⟩) : ℤ) [ZMOD (f ⟨j, by omega⟩ : ℤ)]) := by
    intro f hf
    let q : Fin (k + 1) → ℕ := fun t =>
      if h0 : t.1 = 0 then m₀ else f ⟨t.1 - 1, by omega⟩
    let r : Fin (k + 1) → ℕ := fun t =>
      if hlt : t.1 < k then rankIn (P ⟨t.1, hlt⟩) (f ⟨t.1, hlt⟩) else 0
    have hq_strict : ∀ t₁ t₂ : Fin (k + 1), t₁ < t₂ → q t₁ < q t₂ := by
      intro t₁ t₂ hlt
      by_cases h1 : t₁.1 = 0
      · have h2 : t₂.1 ≠ 0 := by omega
        simp only [q, h1, h2, ↓reduceDIte]
        have hf2 := hP ⟨t₂.1 - 1, by omega⟩ (f ⟨t₂.1 - 1, by omega⟩) (Fintype.mem_piFinset.mp hf _)
        by_cases hz : t₂.1 - 1 = 0
        · have hidx : (⟨t₂.1 - 1, by omega⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext hz
          rw [hidx] at hf2 ⊢
          omega
        · have hlt0 : (⟨0, hk⟩ : Fin k) < ⟨t₂.1 - 1, by omega⟩ := by
            change 0 < t₂.1 - 1; omega
          have h0_le : A ⟨0, hk⟩ < B ⟨0, hk⟩ := by
            have h0 := hP ⟨0, hk⟩ (f ⟨0, hk⟩) (Fintype.mem_piFinset.mp hf _)
            omega
          have hB := hsep ⟨0, hk⟩ ⟨t₂.1 - 1, by omega⟩ hlt0
          exact lt_of_le_of_lt (le_trans (le_trans hm₀_lt h0_le.le) hB) hf2.2.1
      · have h2 : t₂.1 ≠ 0 := by omega
        simp only [q, h1, h2, ↓reduceDIte]
        have hlt' : (⟨t₁.1 - 1, by omega⟩ : Fin k) < ⟨t₂.1 - 1, by omega⟩ := by
          change t₁.1 - 1 < t₂.1 - 1; omega
        have hf1 := hP ⟨t₁.1 - 1, by omega⟩ (f ⟨t₁.1 - 1, by omega⟩) (Fintype.mem_piFinset.mp hf _)
        have hf2 := hP ⟨t₂.1 - 1, by omega⟩ (f ⟨t₂.1 - 1, by omega⟩) (Fintype.mem_piFinset.mp hf _)
        have hB := hsep ⟨t₁.1 - 1, by omega⟩ ⟨t₂.1 - 1, by omega⟩ hlt'
        omega
    have hq_prime : ∀ t : Fin (k + 1), (q t).Prime := by
      intro t
      by_cases h0 : t.1 = 0
      · simp only [q, h0, ↓reduceDIte]; exact hm₀
      · simp only [q, h0, ↓reduceDIte]
        exact (hP _ _ (Fintype.mem_piFinset.mp hf _)).1
    have hcop : ∀ t₁ t₂ : Fin (k + 1), t₁ ≠ t₂ → Nat.Coprime (q t₁) (q t₂) := by
      intro t₁ t₂ hne
      have hne_val : q t₁ ≠ q t₂ := by
        rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
        · exact ne_of_lt (hq_strict t₁ t₂ hlt)
        · exact absurd heq hne
        · exact ne_of_gt (hq_strict t₂ t₁ hgt)
      exact (Nat.coprime_primes (hq_prime t₁) (hq_prime t₂)).mpr hne_val
    rcases exists_crt_fin q r hcop with ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · have h0 := ha ⟨0, Nat.zero_lt_succ k⟩
      simpa [q, r, hk] using h0
    · intro j hj
      have hj' := ha ⟨j + 1, Nat.succ_lt_succ (by omega : j < k)⟩
      have hne0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simpa [q, r, hne0, hj] using hj'
  choose aFun haFun_0 haFun_step using hcrt
  let a : ℕ → ℤ := fun n =>
    if h : ∃ f ∈ I, prodMod f = n then aFun (Classical.choose h) (Classical.choose_spec h).1 else 0
  have ha_eq : ∀ f (hf : f ∈ I), a (prodMod f) = aFun f hf := by
    intro f hf
    have hex : ∃ g ∈ I, prodMod g = prodMod f := ⟨f, hf, rfl⟩
    simp only [a, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hfg : Classical.choose hex = f := hinj hspec.1 hf hspec.2
    congr 1
  let S : Finset ℕ := I.image prodMod
  have hS_gt : ∀ n ∈ S, m < n := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨f, hf, rfl⟩
    exact hgt_m f hf
  have hdisj : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' →
      ¬ ∃ x : ℤ, x ≡ a n [ZMOD (n : ℤ)] ∧ x ≡ a n' [ZMOD (n' : ℤ)] := by
    intro n hn n' hn' hne ⟨x, hx, hx'⟩
    rcases Finset.mem_image.mp hn with ⟨f, hf, rfl⟩
    rcases Finset.mem_image.mp hn' with ⟨g, hg, rfl⟩
    rw [ha_eq f hf] at hx
    rw [ha_eq g hg] at hx'
    have hfg_all : ∀ j : ℕ, (hj : j < k) → f ⟨j, hj⟩ = g ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero =>
        intro hj
        have h0_eq : (⟨0, hj⟩ : Fin k) = ⟨0, hk⟩ := rfl
        rw [h0_eq]
        have hm₀_f : (m₀ : ℤ) ∣ (prodMod f : ℤ) := Int.ofNat_dvd.mpr (dvd_mul_right m₀ _)
        have hm₀_g : (m₀ : ℤ) ∣ (prodMod g : ℤ) := Int.ofNat_dvd.mpr (dvd_mul_right m₀ _)
        have hmod : (rankIn (P ⟨0, hk⟩) (f ⟨0, hk⟩) : ℤ) ≡
            (rankIn (P ⟨0, hk⟩) (g ⟨0, hk⟩) : ℤ) [ZMOD (m₀ : ℤ)] :=
          ((Int.ModEq.of_dvd hm₀_f hx).trans (haFun_0 f hf)).symm.trans
            ((Int.ModEq.of_dvd hm₀_g hx').trans (haFun_0 g hg))
        have hlt_f : rankIn (P ⟨0, hk⟩) (f ⟨0, hk⟩) < m₀ :=
          lt_of_lt_of_le (rankIn_lt_card (Fintype.mem_piFinset.mp hf _)) hcard0
        have hlt_g : rankIn (P ⟨0, hk⟩) (g ⟨0, hk⟩) < m₀ :=
          lt_of_lt_of_le (rankIn_lt_card (Fintype.mem_piFinset.mp hg _)) hcard0
        have hr_eq : rankIn (P ⟨0, hk⟩) (f ⟨0, hk⟩) = rankIn (P ⟨0, hk⟩) (g ⟨0, hk⟩) := by
          have hmodN : rankIn (P ⟨0, hk⟩) (f ⟨0, hk⟩) % m₀ =
              rankIn (P ⟨0, hk⟩) (g ⟨0, hk⟩) % m₀ := by
            have := Int.ModEq.eq hmod
            exact Int.ofNat.inj (by simpa [Int.natCast_emod] using this)
          rwa [Nat.mod_eq_of_lt hlt_f, Nat.mod_eq_of_lt hlt_g] at hmodN
        exact rankIn_injOn (Fintype.mem_piFinset.mp hf _) (Fintype.mem_piFinset.mp hg _) hr_eq
      | succ j ih =>
        intro hj
        have hprev : f ⟨j, by omega⟩ = g ⟨j, by omega⟩ := ih (by omega)
        set p := f ⟨j, by omega⟩
        have hp_f : (p : ℤ) ∣ (prodMod f : ℤ) := by
          refine Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right ?_ m₀)
          exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
        have hp_g : (p : ℤ) ∣ (prodMod g : ℤ) := by
          refine Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right ?_ m₀)
          rw [hprev]
          exact Finset.dvd_prod_of_mem g (Finset.mem_univ _)
        have hstep_f := haFun_step f hf j hj
        have hstep_g := haFun_step g hg j hj
        rw [← hprev] at hstep_g
        have hmod : (rankIn (P ⟨j + 1, hj⟩) (f ⟨j + 1, hj⟩) : ℤ) ≡
            (rankIn (P ⟨j + 1, hj⟩) (g ⟨j + 1, hj⟩) : ℤ) [ZMOD (p : ℤ)] :=
          ((Int.ModEq.of_dvd hp_f hx).trans hstep_f).symm.trans
            ((Int.ModEq.of_dvd hp_g hx').trans hstep_g)
        have hA_lt_p : A ⟨j, by omega⟩ < p := (hP _ _ (Fintype.mem_piFinset.mp hf _)).2.1
        have hlt_f : rankIn (P ⟨j + 1, hj⟩) (f ⟨j + 1, hj⟩) < p :=
          lt_trans (lt_of_lt_of_le (rankIn_lt_card (Fintype.mem_piFinset.mp hf _)) (hcard_step j hj)) hA_lt_p
        have hlt_g : rankIn (P ⟨j + 1, hj⟩) (g ⟨j + 1, hj⟩) < p :=
          lt_trans (lt_of_lt_of_le (rankIn_lt_card (Fintype.mem_piFinset.mp hg _)) (hcard_step j hj)) hA_lt_p
        have hr_eq : rankIn (P ⟨j + 1, hj⟩) (f ⟨j + 1, hj⟩) =
            rankIn (P ⟨j + 1, hj⟩) (g ⟨j + 1, hj⟩) := by
          have hmodN : rankIn (P ⟨j + 1, hj⟩) (f ⟨j + 1, hj⟩) % p =
              rankIn (P ⟨j + 1, hj⟩) (g ⟨j + 1, hj⟩) % p := by
            have := Int.ModEq.eq hmod
            exact Int.ofNat.inj (by simpa [Int.natCast_emod] using this)
          rwa [Nat.mod_eq_of_lt hlt_f, Nat.mod_eq_of_lt hlt_g] at hmodN
        exact rankIn_injOn (Fintype.mem_piFinset.mp hf _) (Fintype.mem_piFinset.mp hg _) hr_eq
    have hfg : f = g := funext (fun i => hfg_all i.1 i.2)
    exact hne (congrArg prodMod hfg)
  have hsum_eq : ∑ n ∈ S, ((n : ℝ))⁻¹ =
      (m₀ : ℝ)⁻¹ * ∏ i : Fin k, ∑ p ∈ P i, ((p : ℝ))⁻¹ := by
    rw [Finset.sum_image hinj]
    have h1 : ∀ f ∈ I, ((prodMod f : ℝ))⁻¹ = (m₀ : ℝ)⁻¹ * ∏ i : Fin k, ((f i : ℝ))⁻¹ := by
      intro f _
      simp only [prodMod]
      push_cast
      rw [mul_inv, Finset.prod_inv_distrib]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    simpa [I] using (Finset.prod_univ_sum P (fun (_ : Fin k) (p : ℕ) => ((p : ℝ))⁻¹)).symm
  rw [← hsum_eq]
  exact le_eps_of_valid hS_gt hdisj

private lemma tendsto_log_nat : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat : Tendsto (fun m : ℕ => log (log (m : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private lemma eventually_log_le_rpow {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * log x ≤ x ^ c := by
  have h0 : Tendsto (fun x : ℝ => log x / x ^ c) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ => C * (log x / x ^ c)) atTop (𝓝 0) := by
    simpa using h0.const_mul C
  filter_upwards [h1.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  have hpow_pos : 0 < x ^ c := rpow_pos_of_pos hxpos c
  have : C * log x / x ^ c < 1 := by simpa [mul_div_assoc] using hx
  exact le_of_lt ((div_lt_one hpow_pos).mp this)

private lemma tendsto_scale_exp :
    Tendsto (fun m : ℕ => sqrt (log (m : ℝ) * log (log (m : ℝ)))) atTop atTop := by
  have hprod : Tendsto (fun m : ℕ => log (m : ℝ) * log (log (m : ℝ))) atTop atTop :=
    tendsto_log_nat.atTop_mul_atTop₀ tendsto_log_log_nat
  have hsq : Tendsto (fun t : ℝ => sqrt t) atTop atTop := by
    refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr (fun t => ?_)
    exact (sqrt_eq_rpow t).symm
  exact hsq.comp hprod

private lemma lower_bound_exponent_ineq {ε δ L LL T : ℝ} {k : ℕ}
    (_hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_le10 : δ ≤ 1 / 10) (hδ_le_eps : δ ≤ ε / 10)
    (hL : 1000 ≤ L) (hLL : 1000 ≤ LL) (hLL_eq : LL = log L) (hT_eq : T = sqrt (L * LL))
    (hk_le : (k : ℝ) ≤ sqrt (2 * L / ((1 / 2 - δ) * LL)) + 2)
    (herr1 : (log 100 + log LL) * (10 / sqrt LL) ≤ ε / 10)
    (herr2 : 2 + 3 * log (100 * T) ≤ (ε / 10) * T) :
    log 4 + δ * T + (k : ℝ) * log (100 * T) < (1 + ε) * T := by
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hT_pos : 0 < T := by rw [hT_eq]; exact sqrt_pos.mpr (mul_pos hL_pos hLL_pos)
  have h1m2δ_pos : 0 < 1 - 2 * δ := by linarith
  have hinv_sqrt_le : 1 / sqrt (1 - 2 * δ) ≤ 1 + 2 * δ := by
    rw [div_le_iff₀ (sqrt_pos.mpr h1m2δ_pos)]
    have hsq : 1 ≤ (1 + 2 * δ) ^ 2 * (1 - 2 * δ) := by
      have : (1 + 2 * δ) ^ 2 * (1 - 2 * δ) - 1 = 2 * δ * (1 - 2 * δ - 4 * δ ^ 2) := by ring
      nlinarith
    have h1 : (1 : ℝ) ≤ sqrt ((1 + 2 * δ) ^ 2 * (1 - 2 * δ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    rw [sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)] at h1
    linarith
  have hlog4_le : log (4 : ℝ) ≤ 2 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, log_mul two_ne_zero two_ne_zero]
    linarith [Real.log_two_lt_d9]
  have hlog100T : log (100 * T) ≤ log 100 + LL / 2 + log LL / 2 := by
    have h1 : log (100 * T) = log 100 + log T := log_mul (by norm_num) hT_pos.ne'
    have h2 : log T = (log L + log LL) / 2 := by
      rw [hT_eq, log_sqrt (by positivity), log_mul hL_pos.ne' hLL_pos.ne']
    rw [h1, h2, ← hLL_eq]
    linarith
  have hsqrt_k : sqrt (2 * L / ((1 / 2 - δ) * LL)) = (2 / sqrt (1 - 2 * δ)) * sqrt (L / LL) := by
    have h1 : 2 * L / ((1 / 2 - δ) * LL) = (4 / (1 - 2 * δ)) * (L / LL) := by
      field_simp; ring
    rw [h1, sqrt_mul (by positivity), sqrt_div (by norm_num),
      show sqrt 4 = 2 by rw [show (4 : ℝ) = 2 * 2 by norm_num, sqrt_mul_self (by norm_num)]]
  have hmain_prod : sqrt (2 * L / ((1 / 2 - δ) * LL)) * (LL / 2) ≤ (1 + 2 * δ) * T := by
    rw [hsqrt_k]
    have hsq_eq : sqrt (L / LL) * LL = T := by
      rw [sqrt_div hL_pos.le, hT_eq, sqrt_mul hL_pos.le]
      have hsqLL : sqrt LL * sqrt LL = LL := mul_self_sqrt hLL_pos.le
      have hsqLL_pos : 0 < sqrt LL := sqrt_pos.mpr hLL_pos
      field_simp
      nlinarith
    have h1 : (2 / sqrt (1 - 2 * δ)) * sqrt (L / LL) * (LL / 2) =
        (1 / sqrt (1 - 2 * δ)) * T := by
      calc (2 / sqrt (1 - 2 * δ)) * sqrt (L / LL) * (LL / 2)
          = (1 / sqrt (1 - 2 * δ)) * (sqrt (L / LL) * LL) := by ring
        _ = (1 / sqrt (1 - 2 * δ)) * T := by rw [hsq_eq]
    rw [h1]
    exact mul_le_mul_of_nonneg_right hinv_sqrt_le hT_pos.le
  have hrem_prod : sqrt (2 * L / ((1 / 2 - δ) * LL)) * (log 100 + log LL / 2) ≤ (ε / 10) * T := by
    rw [hsqrt_k]
    have hcoef : 2 / sqrt (1 - 2 * δ) ≤ 10 := by
      have : 2 / sqrt (1 - 2 * δ) = 2 * (1 / sqrt (1 - 2 * δ)) := by ring
      linarith
    have hsq_div : sqrt (L / LL) = T / LL := by
      rw [sqrt_div hL_pos.le, hT_eq, sqrt_mul hL_pos.le]
      have hsqLL : sqrt LL * sqrt LL = LL := mul_self_sqrt hLL_pos.le
      have hsqLL_pos : 0 < sqrt LL := sqrt_pos.mpr hLL_pos
      field_simp
      nlinarith
    have hlogLL_nonneg : 0 ≤ log LL := log_nonneg (by linarith)
    have hlog100_nonneg : 0 ≤ log 100 := log_nonneg (by norm_num)
    have h1 : (2 / sqrt (1 - 2 * δ)) * sqrt (L / LL) * (log 100 + log LL / 2) ≤
        10 * (T / LL) * (log 100 + log LL) := by
      have hle1 : 2 / sqrt (1 - 2 * δ) * sqrt (L / LL) ≤ 10 * (T / LL) := by
        rw [hsq_div]
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      exact mul_le_mul hle1 (by linarith) (by positivity) (by positivity)
    have h2 : 10 * (T / LL) * (log 100 + log LL) ≤
        (log 100 + log LL) * (10 / sqrt LL) * T := by
      have hsqLL_le : sqrt LL ≤ LL := by rw [Real.sqrt_le_left hLL_pos.le]; nlinarith
      have hdiv_le : 10 / LL ≤ 10 / sqrt LL :=
        div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr hLL_pos) hsqLL_le
      have heq1 : 10 * (T / LL) * (log 100 + log LL) = (log 100 + log LL) * (10 / LL) * T := by ring
      rw [heq1]
      have : 0 ≤ (log 100 + log LL) * T := by positivity
      nlinarith
    have h3 : (log 100 + log LL) * (10 / sqrt LL) * T ≤ (ε / 10) * T :=
      mul_le_mul_of_nonneg_right herr1 hT_pos.le
    linarith
  have hlog100T_pos : 0 ≤ log (100 * T) := log_nonneg (by
    have : (1000 : ℝ) ≤ T := by rw [hT_eq, Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
    linarith)
  have hk_prod : (k : ℝ) * log (100 * T) ≤
      sqrt (2 * L / ((1 / 2 - δ) * LL)) * (LL / 2) +
      sqrt (2 * L / ((1 / 2 - δ) * LL)) * (log 100 + log LL / 2) +
      2 * log (100 * T) := by
    calc (k : ℝ) * log (100 * T)
        ≤ (sqrt (2 * L / ((1 / 2 - δ) * LL)) + 2) * log (100 * T) :=
          mul_le_mul_of_nonneg_right hk_le hlog100T_pos
      _ = sqrt (2 * L / ((1 / 2 - δ) * LL)) * log (100 * T) + 2 * log (100 * T) := by ring
      _ ≤ sqrt (2 * L / ((1 / 2 - δ) * LL)) * (log 100 + LL / 2 + log LL / 2) + 2 * log (100 * T) := by
          gcongr
      _ = sqrt (2 * L / ((1 / 2 - δ) * LL)) * (LL / 2) +
          sqrt (2 * L / ((1 / 2 - δ) * LL)) * (log 100 + log LL / 2) +
          2 * log (100 * T) := by ring
  have herr2' : log 4 + 2 * log (100 * T) ≤ (ε / 10) * T := by linarith
  nlinarith

private lemma lower_bound_geom_chain {m m₀ A₀ k : ℕ} {α r T δ : ℝ}
    (hk_pos : 0 < k) (hm₀_prime : m₀.Prime) (hA₀_ge_10000 : 10000 ≤ A₀)
    (hA₀_lt_m₀ : A₀ < m₀) (hm₀_le : m₀ ≤ 2 * A₀)
    (hδ_pos : 0 < δ) (hT_pos : 0 < T) (hα_pos : 0 < α)
    (hr_eq : r = exp α) (hr_ge : 1000 ≤ r)
    (hA₀_ge_exp : exp (δ * T) ≤ (A₀ : ℝ)) (hA₀_le : (A₀ : ℝ) ≤ 2 * exp (δ * T))
    (hrT : 200 * r ≤ δ * T)
    (hgt_exp : (m : ℝ) < exp ((k : ℝ) ^ 2 / 2 * α))
    (hlog_bk : log 100 + δ * T + (k : ℝ) * α ≤ 4 * T) :
    (m₀ : ℝ)⁻¹ * (100 * T)⁻¹ ^ k ≤ eps m := by
  have hA₀_pos : 0 < A₀ := by omega
  have hr_pos : 0 < r := by linarith
  let A : Fin k → ℕ := fun i => ⌈(A₀ : ℝ) * r ^ (i.1 + 1)⌉₊
  let B : Fin k → ℕ := fun i => 25 * A i
  let P : Fin k → Finset ℕ := fun i => (Finset.Ioc (A i) (B i)).filter Nat.Prime
  have hA_ge : ∀ i : Fin k, (A₀ : ℝ) * r ^ (i.1 + 1) ≤ (A i : ℝ) := fun i => Nat.le_ceil _
  have hA_le : ∀ i : Fin k, (A i : ℝ) ≤ 2 * (A₀ : ℝ) * r ^ (i.1 + 1) := by
    intro i
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (A₀ : ℝ) * r ^ (i.1 + 1))
    have h1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_pos
    have h2 : (1 : ℝ) ≤ r ^ (i.1 + 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hA_ge_10000 : ∀ i : Fin k, 10000 ≤ A i := by
    intro i
    have h1 : (10000 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_ge_10000
    have h2 : (1 : ℝ) ≤ r ^ (i.1 + 1) := one_le_pow₀ (by linarith)
    have h3 : (10000 : ℝ) ≤ (A i : ℝ) := by nlinarith [hA_ge i]
    exact_mod_cast h3
  have hm₀_le_A0 : m₀ ≤ A ⟨0, hk_pos⟩ := by
    have h1 : (m₀ : ℝ) ≤ 2 * (A₀ : ℝ) := by exact_mod_cast hm₀_le
    have h2 : (A₀ : ℝ) * r ≤ (A ⟨0, hk_pos⟩ : ℝ) := by simpa using hA_ge ⟨0, hk_pos⟩
    have h3 : (m₀ : ℝ) ≤ (A ⟨0, hk_pos⟩ : ℝ) := by nlinarith
    exact_mod_cast h3
  have hsep : ∀ i j : Fin k, i < j → B i ≤ A j := by
    intro i j hij
    have hpow : r ^ (i.1 + 1) * r ≤ r ^ (j.1 + 1) := by
      calc r ^ (i.1 + 1) * r = r ^ (i.1 + 2) := (pow_succ r (i.1 + 1)).symm
        _ ≤ r ^ (j.1 + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h1 : (B i : ℝ) ≤ 50 * (A₀ : ℝ) * r ^ (i.1 + 1) := by
      have := hA_le i; simp only [B]; push_cast; linarith
    have h2 : (B i : ℝ) ≤ (A j : ℝ) := by
      have := hA_ge j
      have hpow_pos : 0 ≤ (A₀ : ℝ) * r ^ (i.1 + 1) := by positivity
      nlinarith
    exact_mod_cast h2
  have hcard_le_aux : ∀ i : Fin k, ((P i).card : ℝ) ≤ (A₀ : ℝ) * r ^ i.1 := by
    intro i
    have hsub : P i ⊆ Nat.primesLE (B i) := fun p hp => by
      simp only [P, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.2, hp.2⟩
    have hcard_pi : ((P i).card : ℝ) ≤ (Nat.primeCounting (B i) : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hBi_ge : 10000 ≤ B i := by have := hA_ge_10000 i; simp only [B]; omega
    have hpi := primeCounting_le_four_mul_div_log hBi_ge
    have hBi_le : (B i : ℝ) ≤ 50 * (A₀ : ℝ) * r ^ (i.1 + 1) := by
      simp only [B]; push_cast; linarith [hA_le i]
    have hlogBi_ge : δ * T ≤ log (B i : ℝ) := by
      have h2 : (A₀ : ℝ) ≤ (A i : ℝ) := by
        have : (1 : ℝ) ≤ r ^ (i.1 + 1) := one_le_pow₀ (by linarith)
        nlinarith [hA_ge i]
      have h3 : (A i : ℝ) ≤ (B i : ℝ) := by simp only [B]; push_cast; linarith
      calc δ * T = log (exp (δ * T)) := (log_exp _).symm
        _ ≤ log (B i : ℝ) := log_le_log (exp_pos _) (by linarith)
    have hlogBi_pos : 0 < log (B i : ℝ) := lt_of_lt_of_le (mul_pos hδ_pos hT_pos) hlogBi_ge
    have hdiv : 4 * (B i : ℝ) / log (B i : ℝ) ≤ 200 * (A₀ : ℝ) * r ^ (i.1 + 1) / (δ * T) := by
      calc 4 * (B i : ℝ) / log (B i : ℝ)
          ≤ (200 * (A₀ : ℝ) * r ^ (i.1 + 1)) / log (B i : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlogBi_pos.le
        _ ≤ (200 * (A₀ : ℝ) * r ^ (i.1 + 1)) / (δ * T) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hδ_pos hT_pos) hlogBi_ge
    have hfinal : 200 * (A₀ : ℝ) * r ^ (i.1 + 1) / (δ * T) ≤ (A₀ : ℝ) * r ^ i.1 := by
      rw [div_le_iff₀ (mul_pos hδ_pos hT_pos), pow_succ]
      have h0 : 0 ≤ (A₀ : ℝ) * r ^ i.1 := by positivity
      calc 200 * (A₀ : ℝ) * (r ^ i.1 * r) = ((A₀ : ℝ) * r ^ i.1) * (200 * r) := by ring
        _ ≤ ((A₀ : ℝ) * r ^ i.1) * (δ * T) := mul_le_mul_of_nonneg_left hrT h0
    linarith
  have hcard0 : (P ⟨0, hk_pos⟩).card ≤ m₀ := by
    have h1 := hcard_le_aux ⟨0, hk_pos⟩
    simp only [pow_zero, mul_one] at h1
    have h2 : (A₀ : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hA₀_lt_m₀.le
    exact_mod_cast (h1.trans h2)
  have hcard_step : ∀ (j : ℕ) (hj : j + 1 < k), (P ⟨j + 1, hj⟩).card ≤ A ⟨j, by omega⟩ := fun j hj =>
    by exact_mod_cast ((hcard_le_aux ⟨j + 1, hj⟩).trans (hA_ge ⟨j, by omega⟩))
  have hgt_m : ∀ f ∈ Fintype.piFinset P, m < m₀ * ∏ i : Fin k, f i := by
    intro f hf
    have hfi_ge : ∀ i : Fin k, exp (((i.1 + 1 : ℕ) : ℝ) * α) ≤ (f i : ℝ) := by
      intro i
      have hgt : A i < f i := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).1).1
      have h1 : (A₀ : ℝ) * r ^ (i.1 + 1) ≤ (f i : ℝ) := (hA_ge i).trans (Nat.cast_le.mpr hgt.le)
      have hA0_1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_pos
      have hrpow : r ^ (i.1 + 1) = exp (((i.1 + 1 : ℕ) : ℝ) * α) := by
        rw [hr_eq, ← exp_nat_mul]
      calc exp (((i.1 + 1 : ℕ) : ℝ) * α) = 1 * r ^ (i.1 + 1) := by rw [one_mul, hrpow]
        _ ≤ (A₀ : ℝ) * r ^ (i.1 + 1) := mul_le_mul_of_nonneg_right hA0_1 (pow_nonneg hr_pos.le _)
        _ ≤ (f i : ℝ) := h1
    have hsum_idx : ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      have hnat : 2 * ∑ i : Fin k, (i.1 + 1) = k * (k + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) k]
        have := Finset.sum_range_id_mul_two (k + 1)
        rw [Finset.sum_range_succ'] at this
        simpa [add_comm, mul_comm] using this
      have hreal : (2 : ℝ) * ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
        exact_mod_cast hnat
      linarith
    have hquad : (k : ℝ) ^ 2 / 2 * α ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 * α := by
      refine mul_le_mul_of_nonneg_right ?_ hα_pos.le
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith [show (k : ℝ) * ((k : ℝ) + 1) / 2 - (k : ℝ) ^ 2 / 2 = (k : ℝ) / 2 by ring]
    have hprod_exp : exp ((k : ℝ) ^ 2 / 2 * α) ≤ ∏ i : Fin k, (f i : ℝ) := by
      calc exp ((k : ℝ) ^ 2 / 2 * α)
          ≤ exp ((k : ℝ) * ((k : ℝ) + 1) / 2 * α) := exp_le_exp.mpr hquad
        _ = exp (∑ i : Fin k, ((i.1 + 1 : ℕ) : ℝ) * α) := by rw [← Finset.sum_mul, hsum_idx]
        _ = ∏ i : Fin k, exp (((i.1 + 1 : ℕ) : ℝ) * α) := exp_sum _ _
        _ ≤ ∏ i : Fin k, (f i : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => (exp_pos (((i.1 + 1 : ℕ) : ℝ) * α)).le) (fun i _ => hfi_ge i)
    have hprod_ge : exp ((k : ℝ) ^ 2 / 2 * α) ≤ ((m₀ * ∏ i : Fin k, f i : ℕ) : ℝ) := by
      push_cast
      have hm₀_1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_prime.pos
      calc exp ((k : ℝ) ^ 2 / 2 * α) = 1 * exp ((k : ℝ) ^ 2 / 2 * α) := (one_mul _).symm
        _ ≤ (m₀ : ℝ) * ∏ i : Fin k, (f i : ℝ) :=
            mul_le_mul hm₀_1 hprod_exp (exp_pos _).le (by positivity)
    exact_mod_cast lt_of_lt_of_le hgt_exp hprod_ge
  have hvalid := chain_valid hk_pos hm₀_prime P A B
    (fun i p hp => by
      simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact ⟨hp.2, hp.1.1, hp.1.2⟩)
    hm₀_le_A0 hsep hcard0 hcard_step hgt_m
  have hBk_log : ∀ i : Fin k, log (B i : ℝ) ≤ 4 * T := by
    intro i
    have hBi_le : (B i : ℝ) ≤ 100 * exp (δ * T) * r ^ k := by
      have h1 : (B i : ℝ) ≤ 50 * (A₀ : ℝ) * r ^ (i.1 + 1) := by
        simp only [B]; push_cast; linarith [hA_le i]
      have h2 : r ^ (i.1 + 1) ≤ r ^ k := pow_le_pow_right₀ (by linarith) i.2
      calc (B i : ℝ) ≤ 50 * (A₀ : ℝ) * r ^ (i.1 + 1) := h1
        _ ≤ 50 * (2 * exp (δ * T)) * r ^ k :=
            mul_le_mul (by linarith) h2 (pow_nonneg hr_pos.le _) (by positivity)
        _ = 100 * exp (δ * T) * r ^ k := by ring
    have hBi_pos : (0 : ℝ) < (B i : ℝ) := by
      have := hA_ge_10000 i; simp only [B]; positivity
    have hlog_le : log (B i : ℝ) ≤ log 100 + δ * T + (k : ℝ) * α := by
      calc log (B i : ℝ)
          ≤ log (100 * exp (δ * T) * r ^ k) := log_le_log hBi_pos hBi_le
        _ = log (100 * exp (δ * T)) + log (r ^ k) :=
            log_mul (by positivity) (pow_pos hr_pos k).ne'
        _ = log 100 + log (exp (δ * T)) + (k : ℝ) * log r := by
            rw [log_mul (by norm_num) (exp_pos _).ne', log_pow]
        _ = log 100 + δ * T + (k : ℝ) * α := by rw [hr_eq, log_exp, log_exp]
    exact hlog_le.trans hlog_bk
  have hprod_lb : (100 * T)⁻¹ ^ k ≤ ∏ i : Fin k, ∑ p ∈ P i, ((p : ℝ))⁻¹ := by
    have hterm_lb : ∀ i : Fin k, (100 * T)⁻¹ ≤ ∑ p ∈ P i, ((p : ℝ))⁻¹ := by
      intro i
      have hge := sum_inv_primes_Ioc_ge (hA_ge_10000 i)
      have hlog_pos : 0 < log (B i : ℝ) := by
        have h1 : (10000 : ℝ) ≤ (B i : ℝ) := by
          have := hA_ge_10000 i; simp only [B]; exact_mod_cast (by omega : 10000 ≤ 25 * A i)
        exact log_pos (by linarith)
      have hinv : (100 * T)⁻¹ ≤ (1 : ℝ) / (25 * log (B i : ℝ)) := by
        rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        linarith [hBk_log i]
      exact hinv.trans hge
    calc (100 * T)⁻¹ ^ k = ∏ _i : Fin k, (100 * T)⁻¹ := by simp
      _ ≤ ∏ i : Fin k, ∑ p ∈ P i, ((p : ℝ))⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hterm_lb i)
  exact (mul_le_mul_of_nonneg_left hprod_lb (by positivity)).trans hvalid

private lemma lower_bound_pointwise {m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_le10 : δ ≤ 1 / 10) (hδ_le_eps : δ ≤ ε / 10)
    (hlog : 1000 ≤ log (m : ℝ))
    (hllog : 1000 ≤ log (log (m : ℝ)))
    (hr_lb : 1000 ≤ exp ((1 / 2 - δ) * log (log (m : ℝ))))
    (hrT : 200 * (log (m : ℝ)) ^ (1 / 2 - δ) ≤ δ * sqrt (log (m : ℝ) * log (log (m : ℝ))))
    (hA0_lb : 10000 ≤ exp (δ * sqrt (log (m : ℝ) * log (log (m : ℝ)))))
    (herr1 : (log 100 + log (log (log (m : ℝ)))) * (10 / sqrt (log (log (m : ℝ)))) ≤ ε / 10)
    (herr2 : 2 + 3 * log (100 * sqrt (log (m : ℝ) * log (log (m : ℝ)))) ≤
      (ε / 10) * sqrt (log (m : ℝ) * log (log (m : ℝ)))) :
    scaleL m ^ (-1 - ε : ℝ) < eps m := by
  set L : ℝ := log (m : ℝ)
  set LL : ℝ := log (log (m : ℝ))
  set T : ℝ := sqrt (L * LL)
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hT_pos : 0 < T := sqrt_pos.mpr (mul_pos hL_pos hLL_pos)
  set α : ℝ := (1 / 2 - δ) * LL
  have hα_pos : 0 < α := mul_pos (by linarith) hLL_pos
  set r : ℝ := exp α
  have hr_eq_rpow : r = L ^ (1 / 2 - δ) := by
    rw [rpow_def_of_pos hL_pos]
    show exp ((1 / 2 - δ) * log L) = exp (log L * (1 / 2 - δ))
    ring_nf
  set A₀ : ℕ := ⌈exp (δ * T)⌉₊
  have hA₀_ge_exp : exp (δ * T) ≤ (A₀ : ℝ) := Nat.le_ceil _
  have hA₀_ge_10000 : 10000 ≤ A₀ := by exact_mod_cast (hA0_lb.trans hA₀_ge_exp)
  have hA₀_le : (A₀ : ℝ) ≤ 2 * exp (δ * T) := by
    have hlt := Nat.ceil_lt_add_one (exp_nonneg (δ * T))
    linarith
  rcases Nat.exists_prime_lt_and_le_two_mul A₀ (by omega) with ⟨m₀, hm₀_prime, hA₀_lt_m₀, hm₀_le⟩
  set k : ℕ := ⌈sqrt (2 * L / α)⌉₊ + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_gt : sqrt (2 * L / α) < (k : ℝ) := by
    have hle : sqrt (2 * L / α) ≤ (⌈sqrt (2 * L / α)⌉₊ : ℝ) := Nat.le_ceil _
    push_cast [k]; linarith
  have hk_le : (k : ℝ) ≤ sqrt (2 * L / α) + 2 := by
    have hlt := Nat.ceil_lt_add_one (sqrt_nonneg (2 * L / α))
    push_cast [k]; linarith
  have hexp_gt : (m : ℝ) < exp ((k : ℝ) ^ 2 / 2 * α) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      by_contra h
      have hm0 : m = 0 := by exact_mod_cast le_antisymm (not_lt.mp h) (Nat.cast_nonneg m)
      subst hm0; simp [L] at hlog; norm_num at hlog
    have hsq : 2 * L / α < (k : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hk_gt (sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [sq_sqrt (by positivity)] at h1
    have hL_lt : L < (k : ℝ) ^ 2 / 2 * α := by
      have := mul_lt_mul_of_pos_right hsq hα_pos
      have heq : 2 * L / α * α = 2 * L := div_mul_cancel₀ _ hα_pos.ne'
      linarith
    calc (m : ℝ) = exp L := (exp_log hm_pos).symm
      _ < exp ((k : ℝ) ^ 2 / 2 * α) := exp_lt_exp.mpr hL_lt
  have hlog_bk : log 100 + δ * T + (k : ℝ) * α ≤ 4 * T := by
    have hkα : (k : ℝ) * α ≤ T + 2 * α := by
      have h1 : sqrt (2 * L / α) * α = sqrt (2 * L * α) := by
        calc sqrt (2 * L / α) * α = sqrt (2 * L / α) * sqrt (α ^ 2) := by rw [sqrt_sq hα_pos.le]
          _ = sqrt (2 * L / α * α ^ 2) := (sqrt_mul (by positivity) _).symm
          _ = sqrt (2 * L * α) := by congr 1; field_simp
      have h2 : sqrt (2 * L * α) ≤ T := by
        apply Real.sqrt_le_sqrt
        have : 2 * L * α = (1 - 2 * δ) * (L * LL) := by simp only [α]; ring
        rw [this]
        nlinarith [mul_pos hL_pos hLL_pos]
      have h3 : (k : ℝ) * α ≤ (sqrt (2 * L / α) + 2) * α :=
        mul_le_mul_of_nonneg_right hk_le hα_pos.le
      linarith
    have hlog100 : log 100 ≤ T := by
      have h1 : log 100 ≤ 100 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h2 : (1000 : ℝ) ≤ T := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
      linarith
    have h2α : 2 * α ≤ T := by
      have hLL_le_L : LL ≤ L := (log_le_sub_one_of_pos hL_pos).trans (by linarith)
      have h1 : LL ≤ T := by rw [Real.le_sqrt hLL_pos.le (by positivity)]; nlinarith
      have : α ≤ LL / 2 := by simp only [α]; nlinarith
      linarith
    nlinarith
  have hchain := lower_bound_geom_chain hk_pos hm₀_prime hA₀_ge_10000 hA₀_lt_m₀ hm₀_le
    hδ_pos hT_pos hα_pos rfl hr_lb hA₀_ge_exp hA₀_le (by rw [← hr_eq_rpow] at hrT; exact hrT)
    hexp_gt hlog_bk
  have hm₀_ub : (m₀ : ℝ) ≤ 4 * exp (δ * T) := by
    have : (m₀ : ℝ) ≤ 2 * (A₀ : ℝ) := by exact_mod_cast hm₀_le
    linarith
  have hscale_eq : scaleL m ^ (-1 - ε : ℝ) = exp ((-1 - ε) * T) := by
    simp only [scaleL, T]; rw [← exp_mul]; congr 1; ring
  have hprod_exp : exp (-(log 4 + δ * T + (k : ℝ) * log (100 * T))) ≤
      (m₀ : ℝ)⁻¹ * (100 * T)⁻¹ ^ k := by
    have hm₀_posR : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_prime.pos
    have h100T_pos : 0 < 100 * T := by positivity
    have hpow : (exp ((k : ℝ) * log (100 * T)))⁻¹ = (100 * T)⁻¹ ^ k := by
      rw [mul_comm, ← rpow_def_of_pos h100T_pos, rpow_natCast, inv_pow]
    have hlhs : exp (-(log 4 + δ * T + (k : ℝ) * log (100 * T))) =
        (4 * exp (δ * T))⁻¹ * (100 * T)⁻¹ ^ k := by
      rw [neg_add, neg_add, exp_add, exp_add, exp_neg, exp_neg, exp_neg,
        exp_log (by norm_num : (0 : ℝ) < 4), hpow, mul_inv (4 : ℝ)]
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm₀_posR hm₀_ub) (by positivity)
  have hexp_lt : log 4 + δ * T + (k : ℝ) * log (100 * T) < (1 + ε) * T :=
    lower_bound_exponent_ineq hε hδ_pos hδ_le10 hδ_le_eps hlog hllog rfl rfl hk_le herr1 herr2
  calc scaleL m ^ (-1 - ε : ℝ)
      = exp ((-1 - ε) * T) := hscale_eq
    _ < exp (-(log 4 + δ * T + (k : ℝ) * log (100 * T))) := exp_lt_exp.mpr (by linarith)
    _ ≤ (m₀ : ℝ)⁻¹ * (100 * T)⁻¹ ^ k := hprod_exp
    _ ≤ eps m := hchain

private lemma eventually_lower_bound_const (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, scaleL m ^ (-1 - ε : ℝ) < eps m := by
  let δ : ℝ := min (1 / 10) (ε / 10)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le10 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 10 := min_le_right _ _
  have hev_log : ∀ᶠ m : ℕ in atTop, (1000 : ℝ) ≤ log (m : ℝ) :=
    tendsto_log_nat.eventually (eventually_ge_atTop 1000)
  have hev_llog : ∀ᶠ m : ℕ in atTop, (1000 : ℝ) ≤ log (log (m : ℝ)) :=
    tendsto_log_log_nat.eventually (eventually_ge_atTop 1000)
  have hev_r : ∀ᶠ m : ℕ in atTop, (1000 : ℝ) ≤ exp ((1 / 2 - δ) * log (log (m : ℝ))) := by
    filter_upwards [hev_llog] with m hm
    have h1 : (10 : ℝ) ≤ (1 / 2 - δ) * log (log (m : ℝ)) := by nlinarith
    have h2 : exp 10 ≤ exp ((1 / 2 - δ) * log (log (m : ℝ))) := exp_le_exp.mpr h1
    have h3 : (1000 : ℝ) ≤ exp 10 := by
      have : (2 : ℝ) ^ 10 ≤ exp 10 := by
        calc (2 : ℝ) ^ 10 ≤ (exp 1) ^ 10 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
          _ = exp 10 := by rw [← exp_nat_mul]; norm_num
      linarith [show (1000 : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num]
    linarith
  have hev_r_div_T : ∀ᶠ m : ℕ in atTop,
      200 * (log (m : ℝ)) ^ (1 / 2 - δ) ≤ δ * sqrt (log (m : ℝ) * log (log (m : ℝ))) := by
    have hbig_ev : ∀ᶠ m : ℕ in atTop, (200 / δ) ^ (1 / δ) ≤ log (m : ℝ) :=
      tendsto_log_nat.eventually (eventually_ge_atTop ((200 / δ) ^ (1 / δ)))
    filter_upwards [hev_log, hev_llog, hbig_ev] with m hm hlm hbig
    have hlog_pos : 0 < log (m : ℝ) := by linarith
    have hll_ge1 : (1 : ℝ) ≤ sqrt (log (log (m : ℝ))) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h200 : 200 / δ ≤ (log (m : ℝ)) ^ δ := by
      have hpos : 0 < 200 / δ := div_pos (by norm_num) hδ_pos
      calc 200 / δ = ((200 / δ) ^ (1 / δ)) ^ δ := by
            rw [← rpow_mul hpos.le, one_div_mul_cancel hδ_pos.ne', rpow_one]
        _ ≤ (log (m : ℝ)) ^ δ := rpow_le_rpow (rpow_nonneg hpos.le _) hbig hδ_pos.le
    have hmul : 200 / δ * (log (m : ℝ)) ^ (1 / 2 - δ) ≤ sqrt (log (m : ℝ)) := by
      calc 200 / δ * (log (m : ℝ)) ^ (1 / 2 - δ)
          ≤ (log (m : ℝ)) ^ δ * (log (m : ℝ)) ^ (1 / 2 - δ) :=
            mul_le_mul_of_nonneg_right h200 (rpow_nonneg hlog_pos.le _)
        _ = (log (m : ℝ)) ^ (δ + (1 / 2 - δ)) := (rpow_add hlog_pos _ _).symm
        _ = (log (m : ℝ)) ^ (1 / 2 : ℝ) := by ring_nf
        _ = sqrt (log (m : ℝ)) := (sqrt_eq_rpow _).symm
    have hmul2 : 200 * (log (m : ℝ)) ^ (1 / 2 - δ) ≤ δ * sqrt (log (m : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hmul hδ_pos.le
      have heq : δ * (200 / δ * (log (m : ℝ)) ^ (1 / 2 - δ)) = 200 * (log (m : ℝ)) ^ (1 / 2 - δ) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hδ_pos.ne']
      linarith
    rw [sqrt_mul hlog_pos.le]
    have hmul3 : δ * sqrt (log (m : ℝ)) ≤ δ * (sqrt (log (m : ℝ)) * sqrt (log (log (m : ℝ)))) := by
      have h0 : 0 ≤ δ * sqrt (log (m : ℝ)) := mul_nonneg hδ_pos.le (sqrt_nonneg _)
      calc δ * sqrt (log (m : ℝ)) = δ * sqrt (log (m : ℝ)) * 1 := (mul_one _).symm
        _ ≤ δ * sqrt (log (m : ℝ)) * sqrt (log (log (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hll_ge1 h0
        _ = δ * (sqrt (log (m : ℝ)) * sqrt (log (log (m : ℝ)))) := by ring
    linarith
  have hev_A0 : ∀ᶠ m : ℕ in atTop,
      (10000 : ℝ) ≤ exp (δ * sqrt (log (m : ℝ) * log (log (m : ℝ)))) := by
    have hT : Tendsto (fun m : ℕ => δ * sqrt (log (m : ℝ) * log (log (m : ℝ)))) atTop atTop :=
      Tendsto.const_mul_atTop hδ_pos tendsto_scale_exp
    filter_upwards [hT.eventually (eventually_ge_atTop (log 10000))] with m hm
    calc (10000 : ℝ) = exp (log 10000) := (exp_log (by norm_num)).symm
      _ ≤ exp (δ * sqrt (log (m : ℝ) * log (log (m : ℝ)))) := exp_le_exp.mpr hm
  have hev_err1 : ∀ᶠ m : ℕ in atTop,
      (log 100 + log (log (log (m : ℝ)))) * (10 / sqrt (log (log (m : ℝ)))) ≤ ε / 10 := by
    have h1 := tendsto_log_log_nat.eventually (eventually_log_le_rpow (c := 1 / 4) (by norm_num) 2)
    have h2 : ∀ᶠ m : ℕ in atTop, log 100 ≤ (log (log (m : ℝ))) ^ (1 / 4 : ℝ) :=
      tendsto_log_log_nat.eventually
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (eventually_ge_atTop (log 100)))
    have h3 : ∀ᶠ m : ℕ in atTop, 20 / (log (log (m : ℝ))) ^ (1 / 4 : ℝ) ≤ ε / 10 := by
      have ht : Tendsto (fun t : ℝ => 20 / t ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
      exact tendsto_log_log_nat.eventually
        ((ht.eventually (gt_mem_nhds (by linarith))).mono (fun _ h => le_of_lt h))
    filter_upwards [h1, h2, h3, hev_llog] with m ha hb hc hll
    have ht_pos : 0 < log (log (m : ℝ)) := by linarith
    have hlll_nonneg : 0 ≤ log (log (log (m : ℝ))) := log_nonneg (by linarith)
    have hsum : log 100 + log (log (log (m : ℝ))) ≤ 2 * (log (log (m : ℝ))) ^ (1 / 4 : ℝ) := by
      linarith
    have hsq_eq : sqrt (log (log (m : ℝ))) =
        (log (log (m : ℝ))) ^ (1 / 4 : ℝ) * (log (log (m : ℝ))) ^ (1 / 4 : ℝ) := by
      rw [← rpow_add ht_pos, sqrt_eq_rpow]
      norm_num
    have hpow_pos : 0 < (log (log (m : ℝ))) ^ (1 / 4 : ℝ) := rpow_pos_of_pos ht_pos _
    calc (log 100 + log (log (log (m : ℝ)))) * (10 / sqrt (log (log (m : ℝ))))
        ≤ (2 * (log (log (m : ℝ))) ^ (1 / 4 : ℝ)) * (10 / sqrt (log (log (m : ℝ)))) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = 20 / (log (log (m : ℝ))) ^ (1 / 4 : ℝ) := by rw [hsq_eq]; field_simp; ring
      _ ≤ ε / 10 := hc
  have hev_err2 : ∀ᶠ m : ℕ in atTop,
      2 + 3 * log (100 * sqrt (log (m : ℝ) * log (log (m : ℝ)))) ≤
        (ε / 10) * sqrt (log (m : ℝ) * log (log (m : ℝ))) := by
    have hsub : ∀ᶠ T : ℝ in atTop, 2 + 3 * log (100 * T) ≤ (ε / 10) * T := by
      have hlim : Tendsto (fun T : ℝ => (2 + 3 * log (100 * T)) / T) atTop (𝓝 0) := by
        have h1 : Tendsto (fun T : ℝ => 2 / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
        have h2 : Tendsto (fun T : ℝ => 3 * log 100 / T) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h3 : Tendsto (fun T : ℝ => 3 * (log T / T)) atTop (𝓝 0) := by
          simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.congr'
            (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; simp [rpow_one])).const_mul 3
        have hsum : Tendsto (fun T : ℝ => 2 / T + 3 * log 100 / T + 3 * (log T / T)) atTop (𝓝 0) := by
          simpa using (h1.add h2).add h3
        refine hsum.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [log_mul (by norm_num) hT.ne']
        ring
      filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 10)),
          eventually_gt_atTop (0 : ℝ)] with T hT hTpos
      exact le_of_lt ((div_lt_iff₀ hTpos).mp hT)
    exact tendsto_scale_exp.eventually hsub
  filter_upwards [hev_log, hev_llog, hev_r, hev_r_div_T, hev_A0, hev_err1, hev_err2] with
    m hlog hllog hr hrT hA0_lb herr1 herr2
  exact lower_bound_pointwise hε hδ_pos hδ_le10 hδ_le_eps hlog hllog hr hrT hA0_lb herr1 herr2

/--
The work of de la Bretèche, Ford, and Vandehey [BFV13] implies
$$L(m)^{-1+o(1)}< \epsilon_m < L(m)^{-\sqrt{3}/2+o(1)},$$
where $L(m)=\exp(\sqrt{\log m\log\log m})$. The lower bound is implicit in their construction.
-/
theorem erdos_1190.variants.lower_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    scaleL m ^ (-1 - ε : ℝ) < eps m :=
  eventually_lower_bound_const

/-! ### Section 4A: Factorization into prime-interval parts (`intervalPart`) -/

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private noncomputable def intervalPart (lo hi : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => lo < (p : ℝ) ∧ (p : ℝ) ≤ hi), p ^ n.factorization p

private lemma intervalPart_pos (lo hi : ℝ) (n : ℕ) : 0 < intervalPart lo hi n := by
  classical
  refine Finset.prod_pos (fun p hp => ?_)
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact pow_pos hpr.pos _

private lemma intervalPart_dvd {lo hi : ℝ} {n : ℕ} (hn : n ≠ 0) :
    intervalPart lo hi n ∣ n := by
  classical
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_primeFactors_pow_eq_self hn
  conv_rhs => rw [← hprod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

private lemma intervalPart_primeFactors_mem {lo hi : ℝ} {n p : ℕ}
    (hp : p ∈ (intervalPart lo hi n).primeFactors) :
    lo < (p : ℝ) ∧ (p : ℝ) ≤ hi := by
  classical
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ intervalPart lo hi n := Nat.dvd_of_mem_primeFactors hp
  rcases (Prime.dvd_finsetProd_iff hpr.prime _).mp hdvd with ⟨q, hq, hpq⟩
  have hq_mem := Finset.mem_filter.mp hq
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hp_dvd_q : p ∣ q := hpr.dvd_of_dvd_pow hpq
  have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp hp_dvd_q
  subst hp_eq
  exact hq_mem.2

private lemma intervalPart_mul_eq {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) :
    intervalPart a b n * intervalPart b c n = intervalPart a c n := by
  classical
  simp only [intervalPart]
  rw [← Finset.prod_union]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩)
      · exact ⟨hp, h1, h2.trans hbc⟩
      · exact ⟨hp, lt_of_le_of_lt hab h1, h2⟩
    · rintro ⟨hp, h1, h2⟩
      by_cases hpb : (p : ℝ) ≤ b
      · exact Or.inl ⟨hp, h1, hpb⟩
      · exact Or.inr ⟨hp, not_le.mp hpb, h2⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2.2
    have h2 := (Finset.mem_filter.mp hp2).2.1
    linarith

private lemma intervalPart_coprime {a b c d : ℝ} (hbc : b ≤ c) (m n : ℕ) :
    Nat.Coprime (intervalPart a b m) (intervalPart c d n) := by
  refine Nat.coprime_of_dvd (fun p hp hpm hpn => ?_)
  have hm_ne : intervalPart a b m ≠ 0 := (intervalPart_pos a b m).ne'
  have hn_ne : intervalPart c d n ≠ 0 := (intervalPart_pos c d n).ne'
  have h1 := (intervalPart_primeFactors_mem (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm_ne⟩)).2
  have h2 := (intervalPart_primeFactors_mem (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn_ne⟩)).1
  linarith

private lemma intervalPart_eq_self {hi : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hhi : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ hi) :
    intervalPart 0 hi n = n := by
  classical
  have hfilt : n.primeFactors.filter (fun p : ℕ => (0 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ hi) = n.primeFactors := by
    rw [Finset.filter_eq_self]
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact ⟨Nat.cast_pos.mpr hpr.pos, hhi p hp⟩
  simp only [intervalPart, hfilt]
  exact prod_primeFactors_pow_eq_self hn

private lemma intervalPart_split_x {y : ℝ} {n x : ℕ} (hn : n ≠ 0) (hnx : n ≤ x)
    (hy : 0 ≤ y) (hyx : y ≤ (x : ℝ)) :
    intervalPart 0 y n * intervalPart y (x : ℝ) n = n := by
  rw [intervalPart_mul_eq hy hyx n]
  refine intervalPart_eq_self hn (fun p hp => ?_)
  have hle : p ≤ n := Nat.le_of_mem_primeFactors hp
  exact_mod_cast hle.trans hnx

private lemma intervalPart_eq_one_of_forall {lo hi : ℝ} {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, ¬ (lo < (p : ℝ) ∧ (p : ℝ) ≤ hi)) :
    intervalPart lo hi n = 1 := by
  classical
  simp only [intervalPart]
  have hempty : n.primeFactors.filter (fun p : ℕ => lo < (p : ℝ) ∧ (p : ℝ) ≤ hi) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact h
  rw [hempty, Finset.prod_empty]

/-! ### Section 4B: Weighted prime sum and Rankin's trick -/

private lemma sum_rpow_primes_le {y : ℕ} {σ : ℝ} (hy : 16 ≤ y) (hσ_pos : 0 < σ)
    (hσ_le : σ ≤ 1 / 10) :
    ∑ p ∈ Nat.primesLE y, (p : ℝ) ^ (σ - 1) ≤
      40 * (y : ℝ) ^ σ / (σ * log (y : ℝ)) +
        (y : ℝ) ^ (σ / 2) * (6 * log (log (y : ℝ)) + 12) := by
  have hy_real : (16 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hlog_pos : 0 < log (y : ℝ) := log_pos (by linarith)
  set s : ℕ := ⌊sqrt (y : ℝ)⌋₊
  have hs_le_y : s ≤ y := by
    have h1 : (s : ℝ) ≤ sqrt (y : ℝ) := Nat.floor_le (sqrt_nonneg _)
    have h2 : sqrt (y : ℝ) ≤ (y : ℝ) := by rw [Real.sqrt_le_left hy_pos.le]; nlinarith
    exact_mod_cast h1.trans h2
  have hsub_s : Nat.primesLE s ⊆ Nat.primesLE y := Nat.primesLE_mono hs_le_y
  have hsplit : ∑ p ∈ Nat.primesLE y, (p : ℝ) ^ (σ - 1) =
      (∑ p ∈ Nat.primesLE s, (p : ℝ) ^ (σ - 1)) +
      (∑ p ∈ Nat.primesLE y \ Nat.primesLE s, (p : ℝ) ^ (σ - 1)) := by
    rw [← Finset.sum_sdiff hsub_s, add_comm]
  -- Part A: p ≤ √y
  have hpartA : ∑ p ∈ Nat.primesLE s, (p : ℝ) ^ (σ - 1) ≤
      (y : ℝ) ^ (σ / 2) * (6 * log (log (y : ℝ)) + 12) := by
    have hterm : ∀ p ∈ Nat.primesLE s, (p : ℝ) ^ (σ - 1) ≤ (y : ℝ) ^ (σ / 2) * ((p : ℝ))⁻¹ := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
      have hp_le : (p : ℝ) ≤ sqrt (y : ℝ) :=
        (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le (sqrt_nonneg _))
      have hrpow_eq : (p : ℝ) ^ (σ - 1) = (p : ℝ) ^ σ * ((p : ℝ))⁻¹ := by
        rw [sub_eq_add_neg, rpow_add hp_pos, rpow_neg hp_pos.le, rpow_one]
      have hpow_le : (p : ℝ) ^ σ ≤ (y : ℝ) ^ (σ / 2) := by
        calc (p : ℝ) ^ σ ≤ (sqrt (y : ℝ)) ^ σ := rpow_le_rpow hp_pos.le hp_le hσ_pos.le
          _ = ((y : ℝ) ^ (1 / 2 : ℝ)) ^ σ := by rw [sqrt_eq_rpow]
          _ = (y : ℝ) ^ (σ / 2) := by rw [← rpow_mul hy_pos.le]; congr 1; ring
      rw [hrpow_eq]
      exact mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hp_pos.le)
    calc ∑ p ∈ Nat.primesLE s, (p : ℝ) ^ (σ - 1)
        ≤ ∑ p ∈ Nat.primesLE s, (y : ℝ) ^ (σ / 2) * ((p : ℝ))⁻¹ := Finset.sum_le_sum hterm
      _ = (y : ℝ) ^ (σ / 2) * ∑ p ∈ Nat.primesLE s, ((p : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (y : ℝ) ^ (σ / 2) * ∑ p ∈ Nat.primesLE y, ((p : ℝ))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hy_pos.le _)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s
            (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (y : ℝ) ^ (σ / 2) * (6 * log (log (y : ℝ)) + 12) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_le (by omega)) (rpow_nonneg hy_pos.le _)
  -- Part B: √y < p ≤ y
  have hpartB : ∑ p ∈ Nat.primesLE y \ Nat.primesLE s, (p : ℝ) ^ (σ - 1) ≤
      40 * (y : ℝ) ^ σ / (σ * log (y : ℝ)) := by
    set R : ℕ := Nat.log 2 y
    let B : Finset ℕ := Nat.primesLE y \ Nat.primesLE s
    have hB_cover : B ⊆ (Finset.range (R + 1)).biUnion
        (fun r => (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter (fun p => p ∈ B)) := by
      intro p hp
      have hp_y := (Finset.mem_sdiff.mp hp).1
      have hp_ns := (Finset.mem_sdiff.mp hp).2
      have hpr := Nat.prime_of_mem_primesLE hp_y
      have hgt_s : s < p := by
        by_contra h
        exact hp_ns (Nat.mem_primesLE.mpr ⟨by omega, hpr⟩)
      have hs_ge4 : 4 ≤ s := by
        have h4 : (4 : ℝ) ≤ sqrt (y : ℝ) := by rw [Real.le_sqrt (by norm_num) hy_pos.le]; linarith
        exact Nat.le_floor h4
      have hp_gt2 : 2 < p := by omega
      set r := Nat.log 2 p
      have hr_le : r ≤ R := Nat.log_mono_right (Nat.le_of_mem_primesLE hp_y)
      have hp_gt : 2 ^ r < p := by
        have hle : 2 ^ r ≤ p := Nat.pow_log_le_self 2 hpr.ne_zero
        by_contra h
        have heq : p = 2 ^ r := by omega
        have hr_pos : 0 < r := by
          have : 2 ^ 1 ≤ p := by omega
          exact Nat.le_log_of_pow_le (by norm_num) this
        have h2dvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega)
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2dvd
        omega
      have hp_le : p ≤ 2 * 2 ^ r := by
        have hlt : p < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
        rw [pow_succ'] at hlt; omega
      rw [Finset.mem_biUnion]
      exact ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩, hp⟩⟩
    have hblock : ∀ r ∈ Finset.range (R + 1),
        ∑ p ∈ (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter (fun p => p ∈ B), (p : ℝ) ^ (σ - 1) ≤
          (6 / log (y : ℝ)) * ((2 : ℝ) ^ σ) ^ (r + 1) := by
      intro r _
      let blk := (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter (fun p => p ∈ B)
      have hterm : ∀ p ∈ blk, (p : ℝ) ^ (σ - 1) ≤
          ((2 : ℝ) ^ σ) ^ (r + 1) * (2 / (((2 ^ r : ℕ) : ℝ) * log (y : ℝ))) * log (p : ℝ) := by
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hIoc := Finset.mem_Ioc.mp hmem.1
        have hp_y := (Finset.mem_sdiff.mp hmem.2).1
        have hp_ns := (Finset.mem_sdiff.mp hmem.2).2
        have hpr := Nat.prime_of_mem_primesLE hp_y
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hgt_s : s < p := by
          by_contra h
          exact hp_ns (Nat.mem_primesLE.mpr ⟨by omega, hpr⟩)
        have hp_gt_sq : sqrt (y : ℝ) < (p : ℝ) :=
          lt_of_lt_of_le (Nat.lt_floor_add_one (sqrt (y : ℝ))) (by exact_mod_cast hgt_s)
        have hlogp_ge : log (y : ℝ) / 2 ≤ log (p : ℝ) := by
          rw [← log_sqrt hy_pos.le]
          exact log_le_log (sqrt_pos.mpr hy_pos) hp_gt_sq.le
        have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
        have hp_le_2r1 : (p : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
          have : p ≤ 2 ^ (r + 1) := by rw [pow_succ']; exact hIoc.2
          exact_mod_cast this
        have hpow_le : (p : ℝ) ^ σ ≤ ((2 : ℝ) ^ σ) ^ (r + 1) := by
          calc (p : ℝ) ^ σ ≤ ((2 : ℝ) ^ (r + 1)) ^ σ := rpow_le_rpow hp_pos.le hp_le_2r1 hσ_pos.le
            _ = (2 : ℝ) ^ ((r + 1 : ℕ) * σ) := by rw [← rpow_natCast, ← rpow_mul (by norm_num)]
            _ = (2 : ℝ) ^ (σ * (r + 1 : ℕ)) := by rw [mul_comm]
            _ = ((2 : ℝ) ^ σ) ^ (r + 1) := by rw [rpow_mul (by norm_num), rpow_natCast]
        have hinv_le : ((p : ℝ))⁻¹ ≤ (2 / (((2 ^ r : ℕ) : ℝ) * log (y : ℝ))) * log (p : ℝ) := by
          have h1 : (1 : ℝ) ≤ (2 / log (y : ℝ)) * log (p : ℝ) := by
            rw [div_mul_eq_mul_div, one_le_div hlog_pos]; linarith
          have h2 : ((p : ℝ))⁻¹ ≤ (((2 ^ r : ℕ) : ℝ))⁻¹ :=
            inv_anti₀ h2r_pos (by exact_mod_cast hIoc.1.le)
          calc ((p : ℝ))⁻¹ ≤ (((2 ^ r : ℕ) : ℝ))⁻¹ * ((2 / log (y : ℝ)) * log (p : ℝ)) := by
                calc ((p : ℝ))⁻¹ ≤ (((2 ^ r : ℕ) : ℝ))⁻¹ := h2
                  _ = (((2 ^ r : ℕ) : ℝ))⁻¹ * 1 := (mul_one _).symm
                  _ ≤ (((2 ^ r : ℕ) : ℝ))⁻¹ * ((2 / log (y : ℝ)) * log (p : ℝ)) :=
                      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2r_pos.le)
            _ = (2 / (((2 ^ r : ℕ) : ℝ) * log (y : ℝ))) * log (p : ℝ) := by ring
        have hrpow_eq : (p : ℝ) ^ (σ - 1) = (p : ℝ) ^ σ * ((p : ℝ))⁻¹ := by
          rw [sub_eq_add_neg, rpow_add hp_pos, rpow_neg hp_pos.le, rpow_one]
        rw [hrpow_eq, mul_assoc]
        exact mul_le_mul hpow_le hinv_le (inv_nonneg.mpr hp_pos.le) (by positivity)
      have hsub_pr : blk ⊆ (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime := by
        intro p hp
        have h := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h.1, Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp h.2).1⟩
      have hlog_sum : ∑ p ∈ blk, log (p : ℝ) ≤ 3 * ((2 ^ r : ℕ) : ℝ) := by
        calc ∑ p ∈ blk, log (p : ℝ)
            ≤ ∑ p ∈ (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime, log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_pr
                (fun p hp _ => log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
          _ = Chebyshev.theta ((2 * 2 ^ r : ℕ) : ℝ) - Chebyshev.theta ((2 ^ r : ℕ) : ℝ) :=
              sum_log_primes_Ioc_eq_theta_sub (2 ^ r) (2 * 2 ^ r) (by omega)
          _ ≤ log 4 * ((2 * 2 ^ r : ℕ) : ℝ) - 0 :=
              sub_le_sub (Chebyshev.theta_le_log4_mul_x (by positivity)) (Chebyshev.theta_nonneg _)
          _ ≤ 3 * ((2 ^ r : ℕ) : ℝ) := by
              have hlog4 : log (4 : ℝ) ≤ 1.5 := by
                rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul two_ne_zero two_ne_zero]
                linarith [Real.log_two_lt_d9]
              push_cast
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]
      calc ∑ p ∈ blk, (p : ℝ) ^ (σ - 1)
          ≤ ∑ p ∈ blk, (((2 : ℝ) ^ σ) ^ (r + 1) * (2 / (((2 ^ r : ℕ) : ℝ) * log (y : ℝ)))) * log (p : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (((2 : ℝ) ^ σ) ^ (r + 1) * (2 / (((2 ^ r : ℕ) : ℝ) * log (y : ℝ)))) * ∑ p ∈ blk, log (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (((2 : ℝ) ^ σ) ^ (r + 1) * (2 / (((2 ^ r : ℕ) : ℝ) * log (y : ℝ)))) * (3 * ((2 ^ r : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sum (by positivity)
        _ = (6 / log (y : ℝ)) * ((2 : ℝ) ^ σ) ^ (r + 1) := by
            have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
            ring
    have hgeom : ∑ r ∈ Finset.range (R + 1), ((2 : ℝ) ^ σ) ^ (r + 1) ≤ (20 / 3 : ℝ) * (y : ℝ) ^ σ / σ := by
      set q : ℝ := (2 : ℝ) ^ σ
      have hq_eq : q = exp (σ * log 2) := by
        simp only [q, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have hq_sub : 0.6 * σ ≤ q - 1 := by
        have h1 : 1 + σ * log 2 ≤ exp (σ * log 2) := by linarith [Real.add_one_le_exp (σ * log 2)]
        have h2 : (0.6 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
        rw [hq_eq]; nlinarith
      have hq_gt1 : 1 < q := by linarith
      have hsum_eq : ∑ r ∈ Finset.range (R + 1), q ^ (r + 1) = q * ((q ^ (R + 1) - 1) / (q - 1)) := by
        have h1 : ∑ r ∈ Finset.range (R + 1), q ^ (r + 1) = q * ∑ r ∈ Finset.range (R + 1), q ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => by rw [pow_succ'])
        rw [h1, geom_sum_eq (ne_of_gt hq_gt1)]
      have hq2_le : q ^ 2 ≤ 2 := by
        have h1 : q ^ 2 = (2 : ℝ) ^ (2 * σ) := by
          simp only [q]; rw [← rpow_natCast, ← rpow_mul (by norm_num)]; congr 1; ring
        rw [h1]
        calc (2 : ℝ) ^ (2 * σ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := rpow_one 2
      have hqR_le : q ^ R ≤ (y : ℝ) ^ σ := by
        have h2R : ((2 ^ R : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
        have hqR : q ^ R = ((2 ^ R : ℕ) : ℝ) ^ σ := by
          simp only [q]; push_cast
          rw [← rpow_natCast (2 : ℝ) R, ← rpow_mul (by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num), mul_comm]
        rw [hqR]
        exact rpow_le_rpow (by positivity) h2R hσ_pos.le
      rw [hsum_eq]
      have hnum : q * (q ^ (R + 1) - 1) ≤ 2 * (y : ℝ) ^ σ := by
        have h1 : q * (q ^ (R + 1) - 1) ≤ q * q ^ (R + 1) := by nlinarith
        have h2 : q * q ^ (R + 1) = q ^ 2 * q ^ R := by ring
        rw [h2] at h1
        have h3 : q ^ 2 * q ^ R ≤ 2 * (y : ℝ) ^ σ :=
          mul_le_mul hq2_le hqR_le (pow_nonneg (by linarith) R) (by norm_num)
        linarith
      calc q * ((q ^ (R + 1) - 1) / (q - 1)) = (q * (q ^ (R + 1) - 1)) / (q - 1) := by ring
        _ ≤ (2 * (y : ℝ) ^ σ) / (q - 1) := div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (2 * (y : ℝ) ^ σ) / (0.6 * σ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hq_sub
        _ = (10 / 3 : ℝ) * (y : ℝ) ^ σ / σ := by ring
        _ ≤ (20 / 3 : ℝ) * (y : ℝ) ^ σ / σ := by
            have : 0 ≤ (y : ℝ) ^ σ / σ := by positivity
            rw [mul_div_assoc, mul_div_assoc]; linarith
    calc ∑ p ∈ B, (p : ℝ) ^ (σ - 1)
        ≤ ∑ p ∈ (Finset.range (R + 1)).biUnion
            (fun r => (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter (fun p => p ∈ B)), (p : ℝ) ^ (σ - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_cover (fun p _ _ => rpow_nonneg (Nat.cast_nonneg p) _)
      _ ≤ ∑ r ∈ Finset.range (R + 1),
            ∑ p ∈ (Finset.Ioc (2 ^ r) (2 * 2 ^ r)).filter (fun p => p ∈ B), (p : ℝ) ^ (σ - 1) :=
          sum_biUnion_le_sum_sum _ _ _ (fun p => rpow_nonneg (Nat.cast_nonneg p) _)
      _ ≤ ∑ r ∈ Finset.range (R + 1), (6 / log (y : ℝ)) * ((2 : ℝ) ^ σ) ^ (r + 1) :=
          Finset.sum_le_sum hblock
      _ = (6 / log (y : ℝ)) * ∑ r ∈ Finset.range (R + 1), ((2 : ℝ) ^ σ) ^ (r + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (6 / log (y : ℝ)) * ((20 / 3 : ℝ) * (y : ℝ) ^ σ / σ) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 40 * (y : ℝ) ^ σ / (σ * log (y : ℝ)) := by ring
  linarith

private noncomputable def intervalNums (lo hi : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, lo < (p : ℝ) ∧ (p : ℝ) ≤ hi)

private lemma two_rpow_neg_nine_tenths_lt : (2 : ℝ) ^ (-(9 / 10 : ℝ)) ≤ 3 / 4 := by
  have h1 : (2 : ℝ) ^ (-(9 / 10 : ℝ)) = ((2 : ℝ) ^ (9 / 10 : ℝ))⁻¹ := rpow_neg (by norm_num) _
  rw [h1, inv_le_comm₀ (rpow_pos_of_pos (by norm_num) _) (by norm_num)]
  have hpow : ((4 / 3 : ℝ) ^ (10 : ℕ)) ≤ ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℕ) := by
    rw [← rpow_natCast ((2 : ℝ) ^ (9 / 10 : ℝ)) 10, ← rpow_mul (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (9 / 10 : ℝ) := rpow_nonneg (by norm_num) _
  exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) hpos (by simpa using hpow)

private lemma three_rpow_neg_nine_tenths_le : (3 : ℝ) ^ (-(9 / 10 : ℝ)) ≤ 1 / 2 := by
  have h1 : (3 : ℝ) ^ (-(9 / 10 : ℝ)) = ((3 : ℝ) ^ (9 / 10 : ℝ))⁻¹ := rpow_neg (by norm_num) _
  rw [h1, inv_le_comm₀ (rpow_pos_of_pos (by norm_num) _) (by norm_num)]
  have hpow : ((2 : ℝ) ^ (10 : ℕ)) ≤ ((3 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℕ) := by
    rw [← rpow_natCast ((3 : ℝ) ^ (9 / 10 : ℝ)) 10, ← rpow_mul (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (9 / 10 : ℝ) := rpow_nonneg (by norm_num) _
  exact le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) hpos (by simpa using hpow)

private lemma sum_intervalNums_rpow_le (lo hi : ℝ) (N : ℕ) {σ : ℝ}
    (_hσ_nn : 0 ≤ σ) (hσ_le : σ ≤ 1 / 10) :
    ∑ n ∈ intervalNums lo hi N, (n : ℝ) ^ (σ - 1) ≤
      4 * exp (2 * ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ (σ - 1)) := by
  classical
  set P : Finset ℕ := Nat.primesLE ⌊hi⌋₊
  set E : ℕ := Nat.log 2 N
  let J : Finset (P → ℕ) := Fintype.piFinset (fun _ : P => Finset.range (E + 1))
  let φ : ℕ → (P → ℕ) := fun n p => n.factorization p.1
  have hφ_mem : ∀ n ∈ intervalNums lo hi N, φ n ∈ J := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro ⟨p, hp⟩
    rw [Finset.mem_range]
    have hn_le : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hn_pos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hpow : 2 ^ n.factorization p ≤ n := by
      calc 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hpr.two_le _
        _ ≤ n := Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
    have hlog : n.factorization p ≤ E := Nat.le_log_of_pow_le (by norm_num) (hpow.trans hn_le)
    show n.factorization p < E + 1
    omega
  have hφ_inj : Set.InjOn φ (intervalNums lo hi N : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hn₁_pos : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega
    have hn₂_pos : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega
    have hsub₁ : n₁.primeFactors ⊆ P := fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hle := ((Finset.mem_filter.mp hn₁).2 p hp).2
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hpr⟩
    have hsub₂ : n₂.primeFactors ⊆ P := fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hle := ((Finset.mem_filter.mp hn₂).2 p hp).2
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hpr⟩
    have hfac : n₁.factorization = n₂.factorization := by
      ext p
      by_cases hp : p ∈ P
      · exact congrFun heq ⟨p, hp⟩
      · have h1 : p ∉ n₁.factorization.support := by
          rw [Nat.support_factorization]; exact fun h => hp (hsub₁ h)
        have h2 : p ∉ n₂.factorization.support := by
          rw [Nat.support_factorization]; exact fun h => hp (hsub₂ h)
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    exact Nat.factorization_inj hn₁_pos hn₂_pos hfac
  have hrpow_prod : ∀ n ∈ intervalNums lo hi N,
      (n : ℝ) ^ (σ - 1) = ∏ p : P, ((p.1 : ℝ) ^ (σ - 1)) ^ (φ n p) := by
    intro n hn
    have hn_pos : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
    have hsub : n.primeFactors ⊆ P := fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hle := ((Finset.mem_filter.mp hn).2 p hp).2
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hpr⟩
    have hprod_nat : ∏ p : P, p.1 ^ (φ n p) = n := by
      rw [Finset.prod_coe_sort P (fun p => p ^ n.factorization p)]
      rw [← Finset.prod_subset hsub (fun p _ hp => by
        have hns : p ∉ n.factorization.support := by rwa [Nat.support_factorization]
        simp [Finsupp.notMem_support_iff.mp hns])]
      exact prod_primeFactors_pow_eq_self hn_pos
    have hprod_real : (n : ℝ) = ∏ p : P, ((p.1 : ℝ) ^ (φ n p)) := by
      conv_lhs => rw [← hprod_nat]
      push_cast; rfl
    rw [hprod_real, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE p.2).pos
    rw [← rpow_natCast (p.1 : ℝ), ← rpow_mul hp_pos.le, mul_comm, rpow_mul hp_pos.le, rpow_natCast]
  have hsum_le_prod : ∑ n ∈ intervalNums lo hi N, (n : ℝ) ^ (σ - 1) ≤
      ∏ p ∈ P, ∑ e ∈ Finset.range (E + 1), ((p : ℝ) ^ (σ - 1)) ^ e := by
    have h1 : ∑ n ∈ intervalNums lo hi N, (n : ℝ) ^ (σ - 1) =
        ∑ f ∈ (intervalNums lo hi N).image φ, ∏ p : P, ((p.1 : ℝ) ^ (σ - 1)) ^ (f p) := by
      rw [Finset.sum_image hφ_inj]
      exact Finset.sum_congr rfl hrpow_prod
    have h2 : (intervalNums lo hi N).image φ ⊆ J := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩
      exact hφ_mem n hn
    calc ∑ n ∈ intervalNums lo hi N, (n : ℝ) ^ (σ - 1)
        = ∑ f ∈ (intervalNums lo hi N).image φ, ∏ p : P, ((p.1 : ℝ) ^ (σ - 1)) ^ (f p) := h1
      _ ≤ ∑ f ∈ J, ∏ p : P, ((p.1 : ℝ) ^ (σ - 1)) ^ (f p) :=
          Finset.sum_le_sum_of_subset_of_nonneg h2 (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
      _ = ∏ p : P, ∑ e ∈ Finset.range (E + 1), ((p.1 : ℝ) ^ (σ - 1)) ^ e := by
          simpa [J] using (Finset.prod_univ_sum (fun _ : P => Finset.range (E + 1))
            (fun (p : P) (e : ℕ) => ((p.1 : ℝ) ^ (σ - 1)) ^ e)).symm
      _ = ∏ p ∈ P, ∑ e ∈ Finset.range (E + 1), ((p : ℝ) ^ (σ - 1)) ^ e :=
          Finset.prod_coe_sort P (fun p => ∑ e ∈ Finset.range (E + 1), ((p : ℝ) ^ (σ - 1)) ^ e)
  have hfactor : ∀ p ∈ P, ∑ e ∈ Finset.range (E + 1), ((p : ℝ) ^ (σ - 1)) ^ e ≤
      (if p = 2 then (4 : ℝ) else 1) * exp (2 * (p : ℝ) ^ (σ - 1)) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_ge2 : 2 ≤ p := hpr.two_le
    set r : ℝ := (p : ℝ) ^ (σ - 1)
    have hr_nn : 0 ≤ r := rpow_nonneg (Nat.cast_nonneg p) _
    by_cases hp2 : p = 2
    · subst hp2
      have hr_le : r ≤ 3 / 4 := by
        calc (2 : ℝ) ^ (σ - 1) ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ)) :=
              rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ 3 / 4 := two_rpow_neg_nine_tenths_lt
      have hgeom : ∑ e ∈ Finset.range (E + 1), r ^ e ≤ 4 := by
        calc ∑ e ∈ Finset.range (E + 1), r ^ e
            ≤ ∑ e ∈ Finset.range (E + 1), (3 / 4 : ℝ) ^ e :=
              Finset.sum_le_sum (fun e _ => pow_le_pow_left₀ hr_nn hr_le e)
          _ = (1 - (3 / 4 : ℝ) ^ (E + 1)) / (1 - 3 / 4) := by
              rw [geom_sum_eq (by norm_num)]; ring
          _ ≤ 1 / (1 - 3 / 4) := by
              refine div_le_div_of_nonneg_right ?_ (by norm_num)
              linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (E + 1)]
          _ = 4 := by norm_num
      have hexp1 : (1 : ℝ) ≤ exp (2 * r) := one_le_exp (by linarith)
      simp only [↓reduceIte]; nlinarith
    · have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hr_le : r ≤ 1 / 2 := by
        calc (p : ℝ) ^ (σ - 1) ≤ (3 : ℝ) ^ (σ - 1) :=
              rpow_le_rpow_of_nonpos (by norm_num) hp_ge3 (by linarith)
          _ ≤ (3 : ℝ) ^ (-(9 / 10 : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ 1 / 2 := three_rpow_neg_nine_tenths_le
      have hgeom : ∑ e ∈ Finset.range (E + 1), r ^ e ≤ 1 + 2 * r := by
        have hlt1 : r < 1 := by linarith
        rw [geom_sum_eq (ne_of_lt hlt1)]
        have h1 : (r ^ (E + 1) - 1) / (r - 1) = (1 - r ^ (E + 1)) / (1 - r) := by
          have hne1 : r - 1 ≠ 0 := by linarith
          have hne2 : 1 - r ≠ 0 := by linarith
          field_simp; ring
        rw [h1]
        calc (1 - r ^ (E + 1)) / (1 - r) ≤ 1 / (1 - r) := by
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              linarith [pow_nonneg hr_nn (E + 1)]
          _ ≤ 1 + 2 * r := by
              rw [div_le_iff₀ (by linarith)]
              nlinarith
      simp only [hp2, ↓reduceIte, one_mul]
      exact hgeom.trans (by linarith [Real.add_one_le_exp (2 * r)])
  have hprod_4 : ∏ p ∈ P, (if p = 2 then (4 : ℝ) else 1) ≤ 4 := by
    by_cases h2 : 2 ∈ P
    · rw [Finset.prod_eq_single 2 (fun p _ hp2 => by simp [hp2]) (fun h => absurd h2 h)]
      simp
    · rw [Finset.prod_eq_one (fun p hp => by
        have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
        simp [hne])]
      norm_num
  calc ∑ n ∈ intervalNums lo hi N, (n : ℝ) ^ (σ - 1)
      ≤ ∏ p ∈ P, ∑ e ∈ Finset.range (E + 1), ((p : ℝ) ^ (σ - 1)) ^ e := hsum_le_prod
    _ ≤ ∏ p ∈ P, ((if p = 2 then (4 : ℝ) else 1) * exp (2 * (p : ℝ) ^ (σ - 1))) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) hfactor
    _ = (∏ p ∈ P, if p = 2 then (4 : ℝ) else 1) * ∏ p ∈ P, exp (2 * (p : ℝ) ^ (σ - 1)) :=
        Finset.prod_mul_distrib
    _ = (∏ p ∈ P, if p = 2 then (4 : ℝ) else 1) * exp (2 * ∑ p ∈ P, (p : ℝ) ^ (σ - 1)) := by
        rw [← exp_sum, ← Finset.mul_sum]
    _ ≤ 4 * exp (2 * ∑ p ∈ P, (p : ℝ) ^ (σ - 1)) :=
        mul_le_mul_of_nonneg_right hprod_4 (exp_nonneg _)

private lemma rankin_interval_sum_le (lo hi R : ℝ) (N : ℕ) {σ : ℝ}
    (hR : 1 ≤ R) (hσ_nn : 0 ≤ σ) (hσ_le : σ ≤ 1 / 10) :
    ∑ n ∈ (intervalNums lo hi N).filter (fun n : ℕ => R ≤ (n : ℝ)), ((n : ℝ))⁻¹ ≤
      4 * R ^ (-σ) * exp (2 * ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ (σ - 1)) := by
  have hR_pos : 0 < R := by linarith
  have h1 : ∑ n ∈ (intervalNums lo hi N).filter (fun n : ℕ => R ≤ (n : ℝ)), ((n : ℝ))⁻¹ ≤
      R ^ (-σ) * ∑ n ∈ intervalNums lo hi N, (n : ℝ) ^ (σ - 1) := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ (intervalNums lo hi N).filter (fun n : ℕ => R ≤ (n : ℝ)), ((n : ℝ))⁻¹
        ≤ ∑ n ∈ (intervalNums lo hi N).filter (fun n : ℕ => R ≤ (n : ℝ)), R ^ (-σ) * (n : ℝ) ^ (σ - 1) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hRn : R ≤ (n : ℝ) := (Finset.mem_filter.mp hn).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hR_pos hRn
          have hpow : (1 : ℝ) ≤ R ^ (-σ) * (n : ℝ) ^ σ := by
            rw [rpow_neg hR_pos.le, ← div_eq_inv_mul, one_le_div (rpow_pos_of_pos hR_pos σ)]
            exact rpow_le_rpow hR_pos.le hRn hσ_nn
          have heq : R ^ (-σ) * (n : ℝ) ^ (σ - 1) = (R ^ (-σ) * (n : ℝ) ^ σ) * ((n : ℝ))⁻¹ := by
            rw [sub_eq_add_neg, rpow_add hn_pos, rpow_neg hn_pos.le, rpow_one]; ring
          rw [heq]
          calc ((n : ℝ))⁻¹ = 1 * ((n : ℝ))⁻¹ := (one_mul _).symm
            _ ≤ (R ^ (-σ) * (n : ℝ) ^ σ) * ((n : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hn_pos.le)
      _ ≤ ∑ n ∈ intervalNums lo hi N, R ^ (-σ) * (n : ℝ) ^ (σ - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (rpow_nonneg hR_pos.le _) (rpow_nonneg (Nat.cast_nonneg _) _))
  have h2 := sum_intervalNums_rpow_le lo hi N hσ_nn hσ_le
  have h3 : R ^ (-σ) * ∑ n ∈ intervalNums lo hi N, (n : ℝ) ^ (σ - 1) ≤
      R ^ (-σ) * (4 * exp (2 * ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ (σ - 1))) :=
    mul_le_mul_of_nonneg_left h2 (rpow_nonneg hR_pos.le _)
  linarith

/-! ### Section 4C: The `k`-th LCM moment bound (`lcmMoment`) -/

private noncomputable def lcmMoment (k x : ℕ) : ℝ :=
  ∑ d : Fin k → Finset.Icc 1 x, (((Finset.univ.lcm (fun i => (d i : ℕ)) : ℕ) : ℝ))⁻¹

private lemma lcm_primeFactors_le {k x : ℕ} (d : Fin k → Finset.Icc 1 x) {p : ℕ}
    (hp : p ∈ (Finset.univ.lcm (fun i => (d i : ℕ))).primeFactors) :
    p ≤ x ∧ (Finset.univ.lcm (fun i => (d i : ℕ))).factorization p ≤ Nat.log 2 x := by
  set L := Finset.univ.lcm (fun i => (d i : ℕ))
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hd_pos : ∀ i : Fin k, 0 < (d i : ℕ) := fun i => (Finset.mem_Icc.mp (d i).2).1
  have hL_pos : 0 < L := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨i, _, hi⟩
    exact (hd_pos i).ne' hi
  have hex : ∃ i : Fin k, p ^ L.factorization p ∣ (d i : ℕ) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ i : Fin k, (d i : ℕ).factorization p < L.factorization p := by
      intro i
      by_contra hge
      push Not at hge
      have hdvd : p ^ L.factorization p ∣ (d i : ℕ) :=
        (Nat.pow_dvd_pow p hge).trans (Nat.ordProj_dvd (d i : ℕ) p)
      exact hno i hdvd
    have he_pos : 0 < L.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hL_pos.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have hdiv_all : ∀ i ∈ (Finset.univ : Finset (Fin k)), (d i : ℕ) ∣ L / p := by
      intro i _
      have hd_dvd : (d i : ℕ) ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
      have hp_dvd_L : p ∣ L := Nat.dvd_of_mem_primeFactors hp
      rw [← Nat.factorization_le_iff_dvd (hd_pos i).ne' (Nat.div_pos (Nat.le_of_dvd hL_pos hp_dvd_L) hpr.pos).ne']
      intro q
      rw [Nat.factorization_div hp_dvd_L]
      by_cases hqp : q = p
      · subst hqp
        simp only [Finsupp.tsub_apply, hpr.factorization_self]
        have := hlt i; omega
      · rw [Finsupp.tsub_apply, hpr.factorization, Finsupp.single_apply]
        split_ifs with h
        · exact absurd h.symm hqp
        · simp only [tsub_zero]
          exact (Nat.factorization_le_iff_dvd (hd_pos i).ne' hL_pos.ne').mpr hd_dvd q
    have hL_dvd : L ∣ L / p := Finset.lcm_dvd hdiv_all
    have hL_le : L ≤ L / p := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.dvd_of_mem_primeFactors hp)) hpr.pos) hL_dvd
    have hL_lt : L / p < L := Nat.div_lt_self hL_pos hpr.one_lt
    omega
  rcases hex with ⟨i, hi⟩
  have hdi_le : (d i : ℕ) ≤ x := (Finset.mem_Icc.mp (d i).2).2
  have hpe_le : p ^ L.factorization p ≤ x := (Nat.le_of_dvd (hd_pos i) hi).trans hdi_le
  have he_pos : 0 < L.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hL_pos.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  have hp_le : p ≤ x := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ L.factorization p := Nat.pow_le_pow_right hpr.pos he_pos
      _ ≤ x := hpe_le
  have h2e_le : 2 ^ L.factorization p ≤ x :=
    (Nat.pow_le_pow_left hpr.two_le _).trans hpe_le
  exact ⟨hp_le, Nat.le_log_of_pow_le (by norm_num) h2e_le⟩

private lemma lcmMoment_le_euler (k x : ℕ) (_hx : 1 ≤ x) :
    lcmMoment k x ≤ ∏ p ∈ Nat.primesLE x,
      (1 + ∑ e ∈ Finset.Icc 1 (Nat.log 2 x), (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e)) := by
  classical
  set P : Finset ℕ := Nat.primesLE x
  set E : ℕ := Nat.log 2 x
  let lcmOf : (Fin k → Finset.Icc 1 x) → ℕ := fun d => Finset.univ.lcm (fun i => (d i : ℕ))
  let Lset : Finset ℕ := Finset.univ.image lcmOf
  have hL_props : ∀ L ∈ Lset, 0 < L ∧ (∀ p ∈ L.primeFactors, p ∈ P ∧ L.factorization p ≤ E) := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨d, _, rfl⟩
    refine ⟨?_, fun p hp => ?_⟩
    · rw [Nat.pos_iff_ne_zero]
      intro h0
      rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨i, _, hi⟩
      have h1 := (Finset.mem_Icc.mp (d i).2).1; omega
    · have ⟨hp_le, he_le⟩ := lcm_primeFactors_le d hp
      exact ⟨Nat.mem_primesLE.mpr ⟨hp_le, Nat.prime_of_mem_primeFactors hp⟩, he_le⟩
  have hfiber_card : ∀ L ∈ Lset,
      ((Finset.univ.filter (fun d : Fin k → Finset.Icc 1 x => lcmOf d = L)).card : ℝ) ≤
        ((L.divisors.card : ℝ)) ^ k := by
    intro L hL
    have hL_pos : 0 < L := (hL_props L hL).1
    let g : (Fin k → Finset.Icc 1 x) → (Fin k → ℕ) := fun d i => (d i : ℕ)
    have hginj : Set.InjOn g (Finset.univ.filter (fun d => lcmOf d = L) : Set _) := by
      intro d₁ _ d₂ _ heq
      funext i
      exact Subtype.ext (congrFun heq i)
    have hgmem : (Finset.univ.filter (fun d => lcmOf d = L)).image g ⊆
        Fintype.piFinset (fun _ : Fin k => L.divisors) := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨d, hd, rfl⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Nat.mem_divisors]
      refine ⟨?_, hL_pos.ne'⟩
      have heqL : lcmOf d = L := (Finset.mem_filter.mp hd).2
      rw [← heqL]
      exact Finset.dvd_lcm (Finset.mem_univ i)
    have hnat : (Finset.univ.filter (fun d => lcmOf d = L)).card ≤ L.divisors.card ^ k := by
      calc (Finset.univ.filter (fun d => lcmOf d = L)).card
          = ((Finset.univ.filter (fun d => lcmOf d = L)).image g).card :=
            (Finset.card_image_of_injOn hginj).symm
        _ ≤ (Fintype.piFinset (fun _ : Fin k => L.divisors)).card := Finset.card_le_card hgmem
        _ = L.divisors.card ^ k := by simp [Fintype.card_piFinset]
    exact_mod_cast hnat
  have hsum_fiber : lcmMoment k x ≤ ∑ L ∈ Lset, ((L.divisors.card : ℝ)) ^ k * ((L : ℝ))⁻¹ := by
    unfold lcmMoment
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Lset) (g := lcmOf)
      (fun d _ => Finset.mem_image_of_mem lcmOf (Finset.mem_univ d))]
    refine Finset.sum_le_sum (fun L hL => ?_)
    have hconst : ∑ d ∈ Finset.univ.filter (fun d => lcmOf d = L), (((lcmOf d : ℕ) : ℝ))⁻¹ =
        ((Finset.univ.filter (fun d => lcmOf d = L)).card : ℝ) * ((L : ℝ))⁻¹ := by
      rw [Finset.sum_congr rfl (fun d hd => by rw [(Finset.mem_filter.mp hd).2])]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (hfiber_card L hL) (inv_nonneg.mpr (Nat.cast_nonneg L))
  let F : ℕ → ℕ → ℝ := fun p e => if e = 0 then 1 else ((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e
  have hL_prod : ∀ L ∈ Lset, ((L.divisors.card : ℝ)) ^ k * ((L : ℝ))⁻¹ =
      ∏ p : P, F p.1 (L.factorization p.1) := by
    intro L hL
    have hL_pos : 0 < L := (hL_props L hL).1
    have hsub : L.primeFactors ⊆ P := fun p hp => ((hL_props L hL).2 p hp).1
    have hdiv_card : L.divisors.card = ∏ p ∈ L.primeFactors, (L.factorization p + 1) := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hL_pos.ne'
    have hL_eq : L = ∏ p ∈ L.primeFactors, p ^ L.factorization p :=
      (prod_primeFactors_pow_eq_self hL_pos.ne').symm
    have h1 : ((L.divisors.card : ℝ)) ^ k * ((L : ℝ))⁻¹ =
        ∏ p ∈ L.primeFactors, (((L.factorization p + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ L.factorization p) := by
      rw [hdiv_card]
      conv_lhs => rhs; rw [hL_eq]
      push_cast
      rw [← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p _ => by rw [div_eq_mul_inv])
    rw [h1, Finset.prod_coe_sort P (fun p => F p (L.factorization p))]
    rw [← Finset.prod_subset hsub (fun p _ hp => by
      have hns : p ∉ L.factorization.support := by rwa [Nat.support_factorization]
      simp [F, Finsupp.notMem_support_iff.mp hns])]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hne : L.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
    simp [F, hne]
  let J : Finset (P → ℕ) := Fintype.piFinset (fun _ : P => Finset.range (E + 1))
  let ψ : ℕ → (P → ℕ) := fun L p => L.factorization p.1
  have hψ_inj : Set.InjOn ψ (Lset : Set ℕ) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h1_pos : L₁ ≠ 0 := (hL_props L₁ hL₁).1.ne'
    have h2_pos : L₂ ≠ 0 := (hL_props L₂ hL₂).1.ne'
    have hsub₁ : L₁.primeFactors ⊆ P := fun p hp => ((hL_props L₁ hL₁).2 p hp).1
    have hsub₂ : L₂.primeFactors ⊆ P := fun p hp => ((hL_props L₂ hL₂).2 p hp).1
    have hfac : L₁.factorization = L₂.factorization := by
      ext p
      by_cases hp : p ∈ P
      · exact congrFun heq ⟨p, hp⟩
      · have h1 : p ∉ L₁.factorization.support := by rw [Nat.support_factorization]; exact fun h => hp (hsub₁ h)
        have h2 : p ∉ L₂.factorization.support := by rw [Nat.support_factorization]; exact fun h => hp (hsub₂ h)
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    exact Nat.factorization_inj h1_pos h2_pos hfac
  have hψ_mem : Lset.image ψ ⊆ J := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨L, hL, rfl⟩
    rw [Fintype.mem_piFinset]
    intro ⟨p, hp⟩
    rw [Finset.mem_range]
    by_cases hmem : p ∈ L.primeFactors
    · have := ((hL_props L hL).2 p hmem).2; show L.factorization p < E + 1; omega
    · have hns : p ∉ L.factorization.support := by rwa [Nat.support_factorization]
      show L.factorization p < E + 1
      rw [Finsupp.notMem_support_iff.mp hns]; omega
  have hF_nn : ∀ p e, 0 ≤ F p e := fun p e => by
    unfold F; split_ifs <;> positivity
  have hfactor_eq : ∀ p ∈ P, ∑ e ∈ Finset.range (E + 1), F p e =
      1 + ∑ e ∈ Finset.Icc 1 E, (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e) := by
    intro p _
    have hsplit : Finset.range (E + 1) = insert 0 (Finset.Icc 1 E) := by
      ext e; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [F, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl (fun e he => ?_)
    have hne : e ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
    simp [hne]
  calc lcmMoment k x
      ≤ ∑ L ∈ Lset, ((L.divisors.card : ℝ)) ^ k * ((L : ℝ))⁻¹ := hsum_fiber
    _ = ∑ f ∈ Lset.image ψ, ∏ p : P, F p.1 (f p) := by
        rw [Finset.sum_image hψ_inj]
        exact Finset.sum_congr rfl hL_prod
    _ ≤ ∑ f ∈ J, ∏ p : P, F p.1 (f p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hψ_mem (fun _ _ _ => Finset.prod_nonneg (fun _ _ => hF_nn _ _))
    _ = ∏ p : P, ∑ e ∈ Finset.range (E + 1), F p.1 e := by
        simpa [J] using (Finset.prod_univ_sum (fun _ : P => Finset.range (E + 1))
          (fun (p : P) (e : ℕ) => F p.1 e)).symm
    _ = ∏ p ∈ P, ∑ e ∈ Finset.range (E + 1), F p e :=
        Finset.prod_coe_sort P (fun p => ∑ e ∈ Finset.range (E + 1), F p e)
    _ = ∏ p ∈ P, (1 + ∑ e ∈ Finset.Icc 1 E, (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e)) :=
        Finset.prod_congr rfl hfactor_eq

private lemma euler_factor_small_le {p k E : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    1 + ∑ e ∈ Finset.Icc 1 E, (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e) ≤ (20 * (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog32 : (1 / 3 : ℝ) ≤ log (3 / 2 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith [show 1 - (3 / 2 : ℝ)⁻¹ = 1 / 3 by norm_num]
  have hterm : ∀ e ∈ Finset.Icc 1 E,
      (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e) ≤ (6 * (k : ℝ)) ^ k * (3 / 4 : ℝ) ^ e := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpow_le : (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e) ≤ (((e + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ e) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by norm_num) hp_ge2 e)
    have h32_ge : ((e : ℝ) / 3) ^ k / (k.factorial : ℝ) ≤ (3 / 2 : ℝ) ^ e := by
      have h1 : (e : ℝ) / 3 ≤ (e : ℝ) * log (3 / 2 : ℝ) := by nlinarith
      have h2 : exp ((e : ℝ) / 3) ≤ (3 / 2 : ℝ) ^ e := by
        calc exp ((e : ℝ) / 3) ≤ exp ((e : ℝ) * log (3 / 2 : ℝ)) := exp_le_exp.mpr h1
          _ = (3 / 2 : ℝ) ^ e := by rw [← rpow_natCast, rpow_def_of_pos (by norm_num), mul_comm]
      exact (Real.pow_div_factorial_le_exp ((e : ℝ) / 3) (by positivity) k).trans h2
    have hfac_le : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have he_add : ((e + 1 : ℕ) : ℝ) ≤ 2 * (e : ℝ) := by push_cast; linarith [show (1 : ℝ) ≤ (e : ℝ) by exact_mod_cast he1]
    have hratio : ((e + 1 : ℕ) : ℝ) ^ k / (3 / 2 : ℝ) ^ e ≤ (6 * (k : ℝ)) ^ k := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : ((e + 1 : ℕ) : ℝ) ^ k ≤ (2 * (e : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) he_add k
      have h2 : (2 * (e : ℝ)) ^ k = (6 * (k : ℝ)) ^ k * (((e : ℝ) / 3) ^ k / (k : ℝ) ^ k) := by
        rw [← mul_div_assoc, ← mul_pow, ← div_pow]
        congr 1
        have hkne : (k : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have h3 : ((e : ℝ) / 3) ^ k / (k : ℝ) ^ k ≤ ((e : ℝ) / 3) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac_le
      calc ((e + 1 : ℕ) : ℝ) ^ k ≤ (6 * (k : ℝ)) ^ k * (((e : ℝ) / 3) ^ k / (k : ℝ) ^ k) := by linarith
        _ ≤ (6 * (k : ℝ)) ^ k * ((3 / 2 : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_left (h3.trans h32_ge) (by positivity)
    have hsplit_2 : (((e + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ e) =
        (((e + 1 : ℕ) : ℝ) ^ k / (3 / 2 : ℝ) ^ e) * (3 / 4 : ℝ) ^ e := by
      have : (2 : ℝ) ^ e = (3 / 2 : ℝ) ^ e / (3 / 4 : ℝ) ^ e := by
        rw [← div_pow]; norm_num
      rw [this, div_div_eq_mul_div, mul_div_right_comm]
    exact hpow_le.trans (by rw [hsplit_2]; exact mul_le_mul_of_nonneg_right hratio (by positivity))
  have hgeom : ∑ e ∈ Finset.Icc 1 E, (3 / 4 : ℝ) ^ e ≤ 3 := by
    have hsub : Finset.Icc 1 E ⊆ Finset.range (E + 1) := fun e he => by
      simp only [Finset.mem_Icc, Finset.mem_range] at he ⊢; omega
    have h0 : (0 : ℕ) ∈ Finset.range (E + 1) := Finset.mem_range.mpr (Nat.succ_pos E)
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 E := by simp
    have hins : insert 0 (Finset.Icc 1 E) = Finset.range (E + 1) := by
      ext e; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]; omega
    have htot : ∑ e ∈ Finset.range (E + 1), (3 / 4 : ℝ) ^ e ≤ 4 := by
      rw [geom_sum_eq (by norm_num)]
      have : ((3 / 4 : ℝ) ^ (E + 1) - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ (E + 1)) := by ring
      rw [this]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (E + 1)]
    rw [← hins, Finset.sum_insert h0_not, pow_zero] at htot
    linarith
  have h1le : (1 : ℝ) ≤ (6 * (k : ℝ)) ^ k := one_le_pow₀ (by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have h4le : 4 * (6 * (k : ℝ)) ^ k ≤ (20 * (k : ℝ)) ^ k := by
    have h6_20 : 4 * (6 : ℝ) ^ k ≤ (20 : ℝ) ^ k := by
      have hk2 : 2 ≤ k := hk
      have hpow : (6 : ℝ) ^ (k - 2) ≤ (20 : ℝ) ^ (k - 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (k - 2)
      have h6_eq : (6 : ℝ) ^ k = (6 : ℝ) ^ 2 * (6 : ℝ) ^ (k - 2) := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      have h20_eq : (20 : ℝ) ^ k = (20 : ℝ) ^ 2 * (20 : ℝ) ^ (k - 2) := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      rw [h6_eq, h20_eq]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (k - 2)]
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h6_20 (by positivity)
  calc 1 + ∑ e ∈ Finset.Icc 1 E, (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e)
      ≤ (6 * (k : ℝ)) ^ k + ∑ e ∈ Finset.Icc 1 E, ((6 * (k : ℝ)) ^ k * (3 / 4 : ℝ) ^ e) :=
        add_le_add h1le (Finset.sum_le_sum hterm)
    _ = (6 * (k : ℝ)) ^ k * (1 + ∑ e ∈ Finset.Icc 1 E, (3 / 4 : ℝ) ^ e) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (6 * (k : ℝ)) ^ k * 4 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * (6 * (k : ℝ)) ^ k := by ring
    _ ≤ (20 * (k : ℝ)) ^ k := h4le

private lemma euler_factor_large_le {p k E : ℕ} (hp : 2 ^ (k + 1) < p) :
    1 + ∑ e ∈ Finset.Icc 1 E, (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e) ≤
      exp ((2 ^ (k + 1) : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by have := Nat.one_le_two_pow (n := k + 1); omega)
  set r : ℝ := (2 : ℝ) ^ k / (p : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / 2 := by
    simp only [r]
    rw [div_le_iff₀ hp_pos]
    have hp_real : (2 : ℝ) ^ (k + 1) < (p : ℝ) := by exact_mod_cast hp
    rw [pow_succ] at hp_real
    linarith
  have he_le_pow : ∀ e : ℕ, 1 ≤ e → e + 1 ≤ 2 ^ e := by
    intro e
    induction e with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      by_cases hn : n = 0
      · subst hn; norm_num
      · have h1 := ih (by omega)
        rw [pow_succ]; omega
  have hterm : ∀ e ∈ Finset.Icc 1 E, (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e) ≤ r ^ e := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have h1 : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast he_le_pow e he1
    have h2 : ((e + 1 : ℕ) : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ e := by
      calc ((e + 1 : ℕ) : ℝ) ^ k ≤ ((2 : ℝ) ^ e) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = (2 : ℝ) ^ (e * k) := (pow_mul _ _ _).symm
        _ = (2 : ℝ) ^ (k * e) := by rw [mul_comm]
        _ = ((2 : ℝ) ^ k) ^ e := pow_mul _ _ _
    simp only [r, div_pow]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hgeom : ∑ e ∈ Finset.Icc 1 E, r ^ e ≤ 2 * r := by
    have h1 : ∑ e ∈ Finset.Icc 1 E, r ^ e = ∑ e ∈ Finset.range E, r ^ (e + 1) := by
      refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
      · intro e he; simp only [Finset.mem_Icc, Finset.mem_range] at he ⊢; omega
      · intro e₁ he₁ e₂ he₂ heq; simp only [Finset.mem_Icc] at he₁ he₂; omega
      · intro b hb; refine ⟨b + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega
      · intro e he; simp only [Finset.mem_Icc] at he; congr 1; omega
    rw [h1]
    have h2 : ∑ e ∈ Finset.range E, r ^ (e + 1) = r * ∑ e ∈ Finset.range E, r ^ e := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun e _ => by rw [pow_succ'])
    rw [h2]
    have h3 : ∑ e ∈ Finset.range E, r ^ e ≤ 2 := by
      have hlt1 : r < 1 := by linarith
      rw [geom_sum_eq (ne_of_lt hlt1)]
      have hrewrite : (r ^ E - 1) / (r - 1) = (1 - r ^ E) / (1 - r) := by
        have hne1 : r - 1 ≠ 0 := by linarith
        have hne2 : 1 - r ≠ 0 := by linarith
        field_simp; ring
      rw [hrewrite]
      calc (1 - r ^ E) / (1 - r) ≤ 1 / (1 - r) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn E]) (by linarith)
        _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have h2r : 2 * r = (2 ^ (k + 1) : ℝ) / (p : ℝ) := by
    simp only [r, pow_succ]; ring
  calc 1 + ∑ e ∈ Finset.Icc 1 E, (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e)
      ≤ 1 + ∑ e ∈ Finset.Icc 1 E, r ^ e := add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ ≤ 1 + 2 * r := by linarith
    _ = 1 + (2 ^ (k + 1) : ℝ) / (p : ℝ) := by rw [h2r]
    _ ≤ exp ((2 ^ (k + 1) : ℝ) / (p : ℝ)) := by linarith [Real.add_one_le_exp ((2 ^ (k + 1) : ℝ) / (p : ℝ))]

private lemma lcmMoment_rpow_le {k x : ℕ} (hk : 2 ≤ k) (hx : 4 ≤ x) :
    (lcmMoment k x) ^ ((k : ℝ)⁻¹) ≤
      (20 * (k : ℝ)) ^ (2 ^ (k + 1)) *
        exp (((2 ^ (k + 1) : ℝ) / (k : ℝ)) * (6 * log (log (x : ℝ)) + 12)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase : lcmMoment k x ≤
      ((20 * (k : ℝ)) ^ k) ^ (2 ^ (k + 1)) *
        exp ((2 ^ (k + 1) : ℝ) * (6 * log (log (x : ℝ)) + 12)) := by
    set P := Nat.primesLE x
    set Psmall := P.filter (fun p : ℕ => p ≤ 2 ^ (k + 1))
    set Plarge := P.filter (fun p : ℕ => ¬ p ≤ 2 ^ (k + 1))
    let f : ℕ → ℝ := fun p => 1 + ∑ e ∈ Finset.Icc 1 (Nat.log 2 x), (((e + 1 : ℕ) : ℝ) ^ k / (p : ℝ) ^ e)
    have hsplit : ∏ p ∈ P, f p = (∏ p ∈ Psmall, f p) * (∏ p ∈ Plarge, f p) :=
      (Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ => p ≤ 2 ^ (k + 1)) f).symm
    have hsmall : ∏ p ∈ Psmall, f p ≤ ((20 * (k : ℝ)) ^ k) ^ (2 ^ (k + 1)) := by
      have hcard : Psmall.card ≤ 2 ^ (k + 1) := by
        have hsub : Psmall ⊆ Finset.Icc 1 (2 ^ (k + 1)) := fun p hp => by
          have hm := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hm.1).pos, hm.2⟩
        calc Psmall.card ≤ (Finset.Icc 1 (2 ^ (k + 1))).card := Finset.card_le_card hsub
          _ = 2 ^ (k + 1) := by simp
      calc ∏ p ∈ Psmall, f p
          ≤ ∏ _p ∈ Psmall, (20 * (k : ℝ)) ^ k :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity)
              (fun p hp => euler_factor_small_le (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).two_le hk)
        _ = ((20 * (k : ℝ)) ^ k) ^ Psmall.card := Finset.prod_const _
        _ ≤ ((20 * (k : ℝ)) ^ k) ^ (2 ^ (k + 1)) :=
            pow_le_pow_right₀ (one_le_pow₀ (by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])) hcard
    have hlarge : ∏ p ∈ Plarge, f p ≤ exp ((2 ^ (k + 1) : ℝ) * (6 * log (log (x : ℝ)) + 12)) := by
      calc ∏ p ∈ Plarge, f p
          ≤ ∏ p ∈ Plarge, exp ((2 ^ (k + 1) : ℝ) / (p : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => by
              have hgt : 2 ^ (k + 1) < p := not_le.mp (Finset.mem_filter.mp hp).2
              exact euler_factor_large_le hgt)
        _ = exp (∑ p ∈ Plarge, (2 ^ (k + 1) : ℝ) / (p : ℝ)) := (exp_sum _ _).symm
        _ = exp ((2 ^ (k + 1) : ℝ) * ∑ p ∈ Plarge, ((p : ℝ))⁻¹) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by rw [div_eq_mul_inv])
        _ ≤ exp ((2 ^ (k + 1) : ℝ) * ∑ p ∈ P, ((p : ℝ))⁻¹) := by
            apply exp_le_exp.mpr
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ exp ((2 ^ (k + 1) : ℝ) * (6 * log (log (x : ℝ)) + 12)) := by
            apply exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left (sum_inv_primes_le hx) (by positivity)
    calc lcmMoment k x ≤ ∏ p ∈ P, f p := lcmMoment_le_euler k x (by omega)
      _ = (∏ p ∈ Psmall, f p) * (∏ p ∈ Plarge, f p) := hsplit
      _ ≤ ((20 * (k : ℝ)) ^ k) ^ (2 ^ (k + 1)) * exp ((2 ^ (k + 1) : ℝ) * (6 * log (log (x : ℝ)) + 12)) :=
          mul_le_mul hsmall hlarge (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
  have hmom_nn : 0 ≤ lcmMoment k x := Finset.sum_nonneg (fun _ _ => by positivity)
  have hrhs_rpow : (((20 * (k : ℝ)) ^ k) ^ (2 ^ (k + 1)) *
      exp ((2 ^ (k + 1) : ℝ) * (6 * log (log (x : ℝ)) + 12))) ^ ((k : ℝ)⁻¹) =
      (20 * (k : ℝ)) ^ (2 ^ (k + 1)) *
        exp (((2 ^ (k + 1) : ℝ) / (k : ℝ)) * (6 * log (log (x : ℝ)) + 12)) := by
    rw [mul_rpow (by positivity) (exp_nonneg _), ← exp_mul]
    congr 1
    · rw [← pow_mul, ← rpow_natCast, ← rpow_mul (by positivity), Nat.cast_mul, mul_assoc,
        mul_comm ((2 ^ (k + 1) : ℕ) : ℝ), ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul, rpow_natCast]
    · congr 1; ring
  rw [← hrhs_rpow]
  exact rpow_le_rpow hmom_nn hbase (inv_nonneg.mpr hk_pos.le)

/-! ### Section 4D: Core Hölder + Intersecting Family Lemma (`holder_rough_bound`) -/

private lemma holder_rough_bound {x k : ℕ} {y R K_int : ℝ} {Bset Q : Finset ℕ} {a : ℕ → ℤ}
    (hx : 2 ≤ x) (hk : 2 ≤ k) (hy : 1 ≤ y) (hyx : y ≤ (x : ℝ)) (hR : 0 < R) (hK_nn : 0 ≤ K_int)
    (hB_gt1 : ∀ b ∈ Bset, 1 < b) (hB_R : ∀ b ∈ Bset, R ≤ (b : ℝ))
    (hQ_le : ∀ q ∈ Q, 0 < q ∧ q ≤ x ∧ intervalPart y (x : ℝ) q ∈ Bset)
    (hdisj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ¬ ∃ z : ℤ, z ≡ a q [ZMOD (q : ℤ)] ∧ z ≡ a q' [ZMOD (q' : ℤ)])
    (hinter : ∀ C : Finset ℕ, C ⊆ Bset → (∀ b₁ ∈ C, ∀ b₂ ∈ C, 1 < Nat.gcd b₁ b₂) → (C.card : ℝ) ≤ K_int) :
    (Q.card : ℝ) ≤ (x : ℝ) / R * K_int ^ (1 - ((k : ℝ))⁻¹) *
      ((Bset.card : ℝ) * lcmMoment k x) ^ ((k : ℝ)⁻¹) := by
  classical
  have hy0 : 0 ≤ y := by linarith
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  let smoothSet : Finset ℕ := (Finset.Icc 1 x).filter (fun d : ℕ => ∀ p ∈ d.primeFactors, (p : ℝ) ≤ y)
  let M : ℕ := smoothSet.lcm id
  have hM_pos : 0 < M := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨d, hd, hd0⟩
    simp only [id_eq] at hd0
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    omega
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let D : ℕ → Finset ℕ := fun b =>
    (Q.filter (fun q => intervalPart y (x : ℝ) q = b)).image (intervalPart 0 y)
  have hD_props : ∀ b ∈ Bset, ∀ d ∈ D b,
      0 < d ∧ d ≤ x ∧ d ∣ M ∧ d * b ∈ Q ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ y) ∧
      intervalPart 0 y (d * b) = d ∧ intervalPart y (x : ℝ) (d * b) = b := by
    intro b _ d hd
    rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    have hqb : intervalPart y (x : ℝ) q = b := (Finset.mem_filter.mp hq).2
    have ⟨hq_pos, hq_le, _⟩ := hQ_le q hqQ
    have hsplit : intervalPart 0 y q * b = q := by rw [← hqb]; exact intervalPart_split_x hq_pos.ne' hq_le hy0 hyx
    have hd_pos : 0 < intervalPart 0 y q := intervalPart_pos 0 y q
    have hd_le : intervalPart 0 y q ≤ x := (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hq_le
    have hd_pf : ∀ p ∈ (intervalPart 0 y q).primeFactors, (p : ℝ) ≤ y :=
      fun p hp => (intervalPart_primeFactors_mem hp).2
    have hd_mem_sm : intervalPart 0 y q ∈ smoothSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_pf⟩
    exact ⟨hd_pos, hd_le, Finset.dvd_lcm hd_mem_sm, by rwa [hsplit], hd_pf, by rw [hsplit], by rw [hsplit, hqb]⟩
  have hQ_card_eq : Q.card = ∑ b ∈ Bset, (D b).card := by
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (s := Q) (t := Bset) (g := intervalPart y (x : ℝ))
        (fun q hq => (hQ_le q hq).2.2)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.card_eq_sum_ones]
    have hinj : Set.InjOn (intervalPart 0 y) (Q.filter (fun q => intervalPart y (x : ℝ) q = b) : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := Finset.mem_filter.mp hq₁
      have h2 := Finset.mem_filter.mp hq₂
      have hs1 := intervalPart_split_x (hQ_le q₁ h1.1).1.ne' (hQ_le q₁ h1.1).2.1 hy0 hyx
      have hs2 := intervalPart_split_x (hQ_le q₂ h2.1).1.ne' (hQ_le q₂ h2.1).2.1 hy0 hyx
      rw [← hs1, ← hs2, heq, h1.2, h2.2]
    exact (Finset.card_image_of_injOn hinj).symm
  -- Indicator functions f(b, X) and u(b, X)
  let f : ℕ → ℕ → ℝ := fun b X =>
    ∑ d ∈ D b, if (X : ℤ) ≡ a (d * b) [ZMOD (d : ℤ)] then (1 : ℝ) else 0
  let u : ℕ → ℕ → ℝ := fun b X => if 0 < f b X then (1 : ℝ) else 0
  have hf_nn : ∀ b X, 0 ≤ f b X := fun b X =>
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hu_nn : ∀ b X, 0 ≤ u b X := fun b X => by simp only [u]; split_ifs <;> norm_num
  -- Lower bound on ∑_{(b, X)} u(b, X) * f(b, X)
  have hlhs : (M : ℝ) * (R / (x : ℝ)) * (Q.card : ℝ) ≤
      ∑ p ∈ Bset ×ˢ Finset.range M, u p.1 p.2 * f p.1 p.2 := by
    have huf : ∀ b X, u b X * f b X = f b X := by
      intro b X
      simp only [u]
      split_ifs with hpos
      · rw [one_mul]
      · have h0 : f b X = 0 := le_antisymm (not_lt.mp hpos) (hf_nn b X)
        rw [h0, mul_zero]
    have hsum_X : ∀ b ∈ Bset, ∑ X ∈ Finset.range M, f b X = (M : ℝ) * ∑ d ∈ D b, ((d : ℝ))⁻¹ := by
      intro b hb
      simp only [f]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have ⟨hd_pos, _, hdM, _, _, _, _⟩ := hD_props b hb d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_modEq_range hd_pos hdM (a (d * b))]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [Nat.cast_div hdM hd_ne, div_eq_mul_inv]
    have hinv_ge : ∀ b ∈ Bset, ∑ d ∈ D b, ((d : ℝ))⁻¹ ≥ (R / (x : ℝ)) * ((D b).card : ℝ) := by
      intro b hb
      calc (R / (x : ℝ)) * ((D b).card : ℝ)
          = ∑ _d ∈ D b, (R / (x : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ d ∈ D b, ((d : ℝ))⁻¹ := by
            refine Finset.sum_le_sum (fun d hd => ?_)
            have ⟨hd_pos, _, _, hdbQ, _, _, _⟩ := hD_props b hb d hd
            have hdb_le : (d : ℝ) * (b : ℝ) ≤ (x : ℝ) := by exact_mod_cast (hQ_le (d * b) hdbQ).2.1
            have hb_ge : R ≤ (b : ℝ) := hB_R b hb
            have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
            have hR_le : (d : ℝ) * R ≤ (x : ℝ) := (mul_le_mul_of_nonneg_left hb_ge hd_posR.le).trans hdb_le
            rw [div_le_iff₀ hx_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hd_posR]
            linarith
    calc (M : ℝ) * (R / (x : ℝ)) * (Q.card : ℝ)
        = (M : ℝ) * ∑ b ∈ Bset, (R / (x : ℝ)) * ((D b).card : ℝ) := by
          rw [hQ_card_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (M : ℝ) * ∑ b ∈ Bset, ∑ d ∈ D b, ((d : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b hb => hinv_ge b hb)) hM_real.le
      _ = ∑ b ∈ Bset, ∑ X ∈ Finset.range M, f b X := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun b hb => (hsum_X b hb).symm)
      _ = ∑ p ∈ Bset ×ˢ Finset.range M, u p.1 p.2 * f p.1 p.2 := by
          rw [Finset.sum_product]
          exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun X _ => (huf b X).symm))
  -- Upper bound on ∑_{(b, X)} u(b, X) via pairwise non-coprime intersecting family
  have hu_sum : ∑ p ∈ Bset ×ˢ Finset.range M, u p.1 p.2 ≤ (M : ℝ) * K_int := by
    rw [Finset.sum_product_right]
    have hforX : ∀ X ∈ Finset.range M, ∑ b ∈ Bset, u b X ≤ K_int := by
      intro X _
      set C := Bset.filter (fun b => 0 < f b X)
      have hsum_eq : ∑ b ∈ Bset, u b X = (C.card : ℝ) := by
        simp only [u, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, C]
      rw [hsum_eq]
      refine hinter C (Finset.filter_subset _ _) (fun b₁ hb₁ b₂ hb₂ => ?_)
      have hb₁_B : b₁ ∈ Bset := (Finset.mem_filter.mp hb₁).1
      have hb₂_B : b₂ ∈ Bset := (Finset.mem_filter.mp hb₂).1
      by_cases hbe : b₁ = b₂
      · subst hbe; rw [Nat.gcd_self]; exact hB_gt1 b₁ hb₁_B
      · have hpos1 : 0 < f b₁ X := (Finset.mem_filter.mp hb₁).2
        have hpos2 : 0 < f b₂ X := (Finset.mem_filter.mp hb₂).2
        have hex1 : ∃ d₁ ∈ D b₁, (X : ℤ) ≡ a (d₁ * b₁) [ZMOD (d₁ : ℤ)] := by
          by_contra hno; push Not at hno
          have h0 : f b₁ X = 0 := Finset.sum_eq_zero (fun d hd => by simp [hno d hd])
          linarith
        have hex2 : ∃ d₂ ∈ D b₂, (X : ℤ) ≡ a (d₂ * b₂) [ZMOD (d₂ : ℤ)] := by
          by_contra hno; push Not at hno
          have h0 : f b₂ X = 0 := Finset.sum_eq_zero (fun d hd => by simp [hno d hd])
          linarith
        rcases hex1 with ⟨d₁, hd₁, hmod₁⟩
        rcases hex2 with ⟨d₂, hd₂, hmod₂⟩
        have hP1 := hD_props b₁ hb₁_B d₁ hd₁
        have hP2 := hD_props b₂ hb₂_B d₂ hd₂
        have hne_q : d₁ * b₁ ≠ d₂ * b₂ := fun heq => hbe (by rw [← hP1.2.2.2.2.2.2, heq, hP2.2.2.2.2.2.2])
        by_contra hgcd_le
        have hgcd_pos : 0 < Nat.gcd b₁ b₂ := Nat.gcd_pos_of_pos_left b₂ (by have := hB_gt1 b₁ hb₁_B; omega)
        have hcop_b : Nat.Coprime b₁ b₂ := by
          rw [Nat.Coprime]; omega
        have hcop_d1b2 : Nat.Coprime d₁ b₂ := by
          rw [← hP1.2.2.2.2.2.1, ← hP2.2.2.2.2.2.2]
          exact intervalPart_coprime le_rfl (d₁ * b₁) (d₂ * b₂)
        have hcop_d2b1 : Nat.Coprime d₂ b₁ := by
          rw [← hP2.2.2.2.2.2.1, ← hP1.2.2.2.2.2.2]
          exact intervalPart_coprime le_rfl (d₂ * b₂) (d₁ * b₁)
        have hgcd_eq : Nat.gcd (d₁ * b₁) (d₂ * b₂) = Nat.gcd d₁ d₂ := by
          refine Nat.dvd_antisymm ?_
            (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d₁ d₂) b₁)
              (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d₁ d₂) b₂))
          have hcg1 : Nat.Coprime (Nat.gcd (d₁ * b₁) (d₂ * b₂)) b₁ :=
            (hcop_d2b1.mul_left hcop_b.symm).coprime_dvd_left (Nat.gcd_dvd_right _ _)
          have hcg2 : Nat.Coprime (Nat.gcd (d₁ * b₁) (d₂ * b₂)) b₂ :=
            (hcop_d1b2.mul_left hcop_b).coprime_dvd_left (Nat.gcd_dvd_left _ _)
          exact Nat.dvd_gcd (hcg1.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
            (hcg2.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
        have hdiv_diff : (Nat.gcd (d₁ * b₁) (d₂ * b₂) : ℤ) ∣ (a (d₂ * b₂) - a (d₁ * b₁)) := by
          rw [hgcd_eq]
          have hd1 : (Nat.gcd d₁ d₂ : ℤ) ∣ (d₁ : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₁ d₂)
          have hd2 : (Nat.gcd d₁ d₂ : ℤ) ∣ (d₂ : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₁ d₂)
          have hm : a (d₁ * b₁) ≡ a (d₂ * b₂) [ZMOD (Nat.gcd d₁ d₂ : ℤ)] :=
            (Int.ModEq.of_dvd hd1 hmod₁).symm.trans (Int.ModEq.of_dvd hd2 hmod₂)
          exact Int.modEq_iff_dvd.mp hm
        exact hdisj (d₁ * b₁) hP1.2.2.2.1 (d₂ * b₂) hP2.2.2.2.1 hne_q (exists_modEq_of_gcd_dvd hdiv_diff)
    calc ∑ X ∈ Finset.range M, ∑ b ∈ Bset, u b X
        ≤ ∑ _X ∈ Finset.range M, K_int := Finset.sum_le_sum hforX
      _ = (M : ℝ) * K_int := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Upper bound on ∑_{(b, X)} f(b, X)^k via lcmMoment
  have hf_sum : ∑ p ∈ Bset ×ˢ Finset.range M, f p.1 p.2 ^ k ≤ (M : ℝ) * (Bset.card : ℝ) * lcmMoment k x := by
    rw [Finset.sum_product]
    have hforb : ∀ b ∈ Bset, ∑ X ∈ Finset.range M, f b X ^ k ≤ (M : ℝ) * lcmMoment k x := by
      intro b hb
      have hpow_expand : ∀ X, f b X ^ k =
          ∑ d ∈ Fintype.piFinset (fun _ : Fin k => D b),
            if ∀ i : Fin k, (X : ℤ) ≡ a (d i * b) [ZMOD (d i : ℤ)] then (1 : ℝ) else 0 := by
        intro X
        simp only [f]
        rw [Finset.sum_pow']
        refine Finset.sum_congr rfl (fun d _ => ?_)
        by_cases hall : ∀ i : Fin k, (X : ℤ) ≡ a (d i * b) [ZMOD (d i : ℤ)]
        · simp [hall]
        · simp only [hall, ↓reduceIte]
          push Not at hall
          rcases hall with ⟨i, hi⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [Finset.sum_congr rfl (fun X _ => hpow_expand X), Finset.sum_comm]
      have hterm : ∀ d ∈ Fintype.piFinset (fun _ : Fin k => D b),
          ∑ X ∈ Finset.range M,
              (if ∀ i : Fin k, (X : ℤ) ≡ a (d i * b) [ZMOD (d i : ℤ)] then (1 : ℝ) else 0) ≤
            (M : ℝ) * (((Finset.univ.lcm d : ℕ) : ℝ))⁻¹ := by
        intro d hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hd_pos : ∀ i, 0 < d i := fun i => (hD_props b hb (d i) (Fintype.mem_piFinset.mp hd i)).1
        have hdM : ∀ i, d i ∣ M := fun i => (hD_props b hb (d i) (Fintype.mem_piFinset.mp hd i)).2.2.1
        have hle := card_modEq_inter_range d (fun i => a (d i * b)) hd_pos hdM
        have hL_pos : 0 < Finset.univ.lcm d := by
          rw [Nat.pos_iff_ne_zero]; intro h0
          rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨i, _, hi⟩
          exact (hd_pos i).ne' hi
        have hLM : Finset.univ.lcm d ∣ M := Finset.lcm_dvd (fun i _ => hdM i)
        calc (((Finset.range M).filter (fun X : ℕ => ∀ i, (X : ℤ) ≡ a (d i * b) [ZMOD (d i : ℤ)])).card : ℝ)
            ≤ ((M / Finset.univ.lcm d : ℕ) : ℝ) := Nat.cast_le.mpr hle
          _ = (M : ℝ) * (((Finset.univ.lcm d : ℕ) : ℝ))⁻¹ := by
              rw [Nat.cast_div hLM (Nat.cast_ne_zero.mpr hL_pos.ne'), div_eq_mul_inv]
      calc ∑ d ∈ Fintype.piFinset (fun _ : Fin k => D b),
              ∑ X ∈ Finset.range M,
                (if ∀ i : Fin k, (X : ℤ) ≡ a (d i * b) [ZMOD (d i : ℤ)] then (1 : ℝ) else 0)
          ≤ ∑ d ∈ Fintype.piFinset (fun _ : Fin k => D b), (M : ℝ) * (((Finset.univ.lcm d : ℕ) : ℝ))⁻¹ :=
            Finset.sum_le_sum hterm
        _ = (M : ℝ) * ∑ d ∈ Fintype.piFinset (fun _ : Fin k => D b), (((Finset.univ.lcm d : ℕ) : ℝ))⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (M : ℝ) * lcmMoment k x := by
            refine mul_le_mul_of_nonneg_left ?_ hM_real.le
            let ι : (Fin k → ℕ) → (Fin k → Finset.Icc 1 x) := fun d i =>
              if h : d i ∈ Finset.Icc 1 x then ⟨d i, h⟩ else ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
            have hι_inj : Set.InjOn ι (Fintype.piFinset (fun _ : Fin k => D b) : Set _) := by
              intro d₁ hd₁ d₂ hd₂ heq
              funext i
              have h1 : d₁ i ∈ Finset.Icc 1 x := by
                have hp := hD_props b hb (d₁ i) (Fintype.mem_piFinset.mp hd₁ i)
                exact Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩
              have h2 : d₂ i ∈ Finset.Icc 1 x := by
                have hp := hD_props b hb (d₂ i) (Fintype.mem_piFinset.mp hd₂ i)
                exact Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩
              have hi := congrArg Subtype.val (congrFun heq i)
              dsimp only [ι] at hi
              split_ifs at hi
              exact hi
            have hι_lcm : ∀ d ∈ Fintype.piFinset (fun _ : Fin k => D b),
                Finset.univ.lcm (fun i => ((ι d i : Finset.Icc 1 x) : ℕ)) = Finset.univ.lcm d := by
              intro d hd
              congr 1; funext i
              have h1 : d i ∈ Finset.Icc 1 x := by
                have hp := hD_props b hb (d i) (Fintype.mem_piFinset.mp hd i)
                exact Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩
              dsimp only [ι]; split_ifs; rfl
            unfold lcmMoment
            calc ∑ d ∈ Fintype.piFinset (fun _ : Fin k => D b), (((Finset.univ.lcm d : ℕ) : ℝ))⁻¹
                = ∑ d ∈ (Fintype.piFinset (fun _ : Fin k => D b)).image ι,
                    (((Finset.univ.lcm (fun i => (d i : ℕ)) : ℕ) : ℝ))⁻¹ := by
                  rw [Finset.sum_image hι_inj]
                  exact Finset.sum_congr rfl (fun d hd => by rw [hι_lcm d hd])
              _ ≤ ∑ d : Fin k → Finset.Icc 1 x, (((Finset.univ.lcm (fun i => (d i : ℕ)) : ℕ) : ℝ))⁻¹ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    calc ∑ b ∈ Bset, ∑ X ∈ Finset.range M, f b X ^ k
        ≤ ∑ _b ∈ Bset, ((M : ℝ) * lcmMoment k x) := Finset.sum_le_sum hforb
      _ = (M : ℝ) * (Bset.card : ℝ) * lcmMoment k x := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Apply Hölder's inequality with p = k / (k - 1), q = k
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  have hpq : Real.HolderConjugate p (k : ℝ) := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · simp only [p]
      rw [lt_div_iff₀ (by linarith)]
      linarith
    · simp only [p]
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
  have h1divp : 1 / p = 1 - ((k : ℝ))⁻¹ := by
    simp only [p]
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Bset ×ˢ Finset.range M)
    (f := fun q => u q.1 q.2) (g := fun q => f q.1 q.2) hpq
    (fun q _ => hu_nn q.1 q.2) (fun q _ => hf_nn q.1 q.2)
  have hu_pow : ∀ q ∈ Bset ×ˢ Finset.range M, u q.1 q.2 ^ p = u q.1 q.2 := by
    intro q _
    simp only [u]
    split_ifs
    · exact one_rpow p
    · exact zero_rpow hpq.pos.ne'
  have hf_pow : ∀ q ∈ Bset ×ˢ Finset.range M, f q.1 q.2 ^ (k : ℝ) = f q.1 q.2 ^ k :=
    fun q _ => rpow_natCast _ k
  rw [Finset.sum_congr rfl hu_pow, Finset.sum_congr rfl hf_pow, h1divp, one_div] at hholder
  have h1m_nn : 0 ≤ 1 - ((k : ℝ))⁻¹ := by
    have : ((k : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hbound : (M : ℝ) * (R / (x : ℝ)) * (Q.card : ℝ) ≤
      ((M : ℝ) * K_int) ^ (1 - ((k : ℝ))⁻¹) * ((M : ℝ) * (Bset.card : ℝ) * lcmMoment k x) ^ ((k : ℝ)⁻¹) := by
    calc (M : ℝ) * (R / (x : ℝ)) * (Q.card : ℝ)
        ≤ ∑ q ∈ Bset ×ˢ Finset.range M, u q.1 q.2 * f q.1 q.2 := hlhs
      _ ≤ (∑ q ∈ Bset ×ˢ Finset.range M, u q.1 q.2) ^ (1 - ((k : ℝ))⁻¹) *
            (∑ q ∈ Bset ×ˢ Finset.range M, f q.1 q.2 ^ k) ^ ((k : ℝ)⁻¹) := hholder
      _ ≤ ((M : ℝ) * K_int) ^ (1 - ((k : ℝ))⁻¹) *
            ((M : ℝ) * (Bset.card : ℝ) * lcmMoment k x) ^ ((k : ℝ)⁻¹) :=
          mul_le_mul
            (rpow_le_rpow (Finset.sum_nonneg (fun q _ => hu_nn q.1 q.2)) hu_sum h1m_nn)
            (rpow_le_rpow (Finset.sum_nonneg (fun q _ => pow_nonneg (hf_nn q.1 q.2) k)) hf_sum (inv_nonneg.mpr hk_pos.le))
            (rpow_nonneg (Finset.sum_nonneg (fun q _ => pow_nonneg (hf_nn q.1 q.2) k)) _)
            (rpow_nonneg (by positivity) _)
  have hrhs_M : ((M : ℝ) * K_int) ^ (1 - ((k : ℝ))⁻¹) *
      ((M : ℝ) * (Bset.card : ℝ) * lcmMoment k x) ^ ((k : ℝ)⁻¹) =
      (M : ℝ) * (K_int ^ (1 - ((k : ℝ))⁻¹) * ((Bset.card : ℝ) * lcmMoment k x) ^ ((k : ℝ)⁻¹)) := by
    have hmom_nn : 0 ≤ lcmMoment k x := Finset.sum_nonneg (fun _ _ => by positivity)
    rw [mul_rpow hM_real.le hK_nn, mul_assoc (M : ℝ), mul_rpow hM_real.le (mul_nonneg (Nat.cast_nonneg _) hmom_nn)]
    have hM_exp : (M : ℝ) ^ (1 - ((k : ℝ))⁻¹) * (M : ℝ) ^ ((k : ℝ)⁻¹) = (M : ℝ) := by
      rw [← rpow_add hM_real]; norm_num
    calc (M : ℝ) ^ (1 - ((k : ℝ))⁻¹) * K_int ^ (1 - ((k : ℝ))⁻¹) *
            ((M : ℝ) ^ ((k : ℝ)⁻¹) * ((Bset.card : ℝ) * lcmMoment k x) ^ ((k : ℝ)⁻¹))
        = ((M : ℝ) ^ (1 - ((k : ℝ))⁻¹) * (M : ℝ) ^ ((k : ℝ)⁻¹)) *
            (K_int ^ (1 - ((k : ℝ))⁻¹) * ((Bset.card : ℝ) * lcmMoment k x) ^ ((k : ℝ)⁻¹)) := by ring
      _ = (M : ℝ) * (K_int ^ (1 - ((k : ℝ))⁻¹) * ((Bset.card : ℝ) * lcmMoment k x) ^ ((k : ℝ)⁻¹)) := by
            rw [hM_exp]
  rw [hrhs_M] at hbound
  have hcancel : (R / (x : ℝ)) * (Q.card : ℝ) ≤
      K_int ^ (1 - ((k : ℝ))⁻¹) * ((Bset.card : ℝ) * lcmMoment k x) ^ ((k : ℝ)⁻¹) := by
    nlinarith
  have hRx_pos : 0 < R / (x : ℝ) := div_pos hR hx_pos
  have hfinal := mul_le_mul_of_nonneg_left hcancel (by positivity : (0 : ℝ) ≤ (x : ℝ) / R)
  have hleft_eq : (x : ℝ) / R * (R / (x : ℝ) * (Q.card : ℝ)) = (Q.card : ℝ) := by field_simp
  rw [hleft_eq] at hfinal
  linarith

/-! ## Section 5: Four-level smooth/rough decomposition and the upper bound -/

private lemma card_primeFactors_le_log2 {n x : ℕ} (hn : 0 < n) (hnx : n ≤ x) :
    n.primeFactors.card ≤ Nat.log 2 x := by
  have h2 : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_le_prod (fun p hp => ?_)
          have hpr := Nat.prime_of_mem_primeFactors hp
          have he : 1 ≤ n.factorization p :=
            Nat.Prime.factorization_pos_of_dvd hpr hn.ne' (Nat.dvd_of_mem_primeFactors hp)
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpr.pos he
      _ = n := prod_primeFactors_pow_eq_self hn.ne'
  exact Nat.le_log_of_pow_le (by norm_num) (h2.trans hnx)

private def GoodXk (k x : ℕ) : Prop :=
  100 ≤ x ∧
  (10 : ℝ) ^ 16 ≤ log (log (x : ℝ)) ∧
  (10 : ℝ) ^ 12 * log (log (x : ℝ)) ^ 6 ≤ log (x : ℝ) ∧
  1000 * (20 * (k : ℝ)) ^ (2 ^ (k + 1)) *
    exp ((((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 6 + 10) * log (log (x : ℝ)) +
      ((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 12) ≤
    exp (sqrt (log (x : ℝ) * log (log (x : ℝ))) / 10000)

private def GoodX (x : ℕ) : Prop :=
  100 ≤ x ∧
  (10 : ℝ) ^ 16 ≤ log (log (x : ℝ)) ∧
  (10 : ℝ) ^ 12 * log (log (x : ℝ)) ^ 6 ≤ log (x : ℝ) ∧
  1000 * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp (log (log (x : ℝ))) *
    (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) ≤
    exp (sqrt (log (x : ℝ) * log (log (x : ℝ))) / 10000)

private lemma eventually_goodXk (k : ℕ) (hk : 2 ≤ k) : ∀ᶠ x : ℕ in atTop, GoodXk k x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let C0 : ℝ := 1000 * (20 * (k : ℝ)) ^ (2 ^ (k + 1))
  let A : ℝ := log C0 + ((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 12
  let B : ℝ := ((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 6 + 10
  let M : ℝ := max ((10 : ℝ) ^ 16) (20000 * (max A 0 + B) + 1)
  have h1 : ∀ᶠ x : ℕ in atTop, 100 ≤ x := eventually_ge_atTop 100
  have h2 : ∀ᶠ x : ℕ in atTop, M ≤ log (log (x : ℝ)) :=
    tendsto_log_log_nat.eventually_ge_atTop M
  filter_upwards [h1, h2] with x hx hM
  set L : ℝ := log (x : ℝ)
  set LL : ℝ := log L
  set T : ℝ := sqrt (L * LL)
  have hLL16 : (10 : ℝ) ^ 16 ≤ LL := le_trans (le_max_left _ _) hM
  have hLL_M : 20000 * (max A 0 + B) + 1 ≤ LL := le_trans (le_max_right _ _) hM
  have hL_pos : 0 < L := log_pos (by exact_mod_cast (by omega : 1 < x))
  have hLL_pos : 0 < LL := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 16 by positivity]
  have hL_ge : (10 : ℝ) ^ 12 * LL ^ 6 ≤ L := by
    have hexp : LL ^ 7 / (Nat.factorial 7 : ℝ) ≤ exp LL :=
      Real.pow_div_factorial_le_exp LL hLL_pos.le 7
    rw [exp_log hL_pos] at hexp
    have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hfac] at hexp
    have h1 : (10 : ℝ) ^ 12 * LL ^ 6 ≤ LL ^ 7 / 5040 := by
      have hpow : LL ^ 7 = LL ^ 6 * LL := by ring
      rw [hpow, mul_div_assoc, mul_comm ((10 : ℝ) ^ 12)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    exact h1.trans hexp
  have hT_ge : LL ^ 2 ≤ T := by
    have hsq : (LL ^ 2) ^ 2 ≤ L * LL := by
      have hLL4 : LL ^ 4 ≤ (10 : ℝ) ^ 12 * LL ^ 6 := by
        have h1 : 1 ≤ (10 : ℝ) ^ 12 * LL ^ 2 := by nlinarith
        nlinarith [pow_nonneg hLL_pos.le 4]
      have h1 : LL ^ 4 ≤ L := hLL4.trans hL_ge
      have h2 : L ≤ L * LL := by nlinarith
      nlinarith
    exact le_sqrt_of_sq_le hsq
  have hC0_pos : 0 < C0 := mul_pos (by norm_num) (pow_pos (by positivity) _)
  have hB_nn : 0 ≤ B := by positivity
  have hexp_bound : A + B * LL ≤ T / 10000 := by
    have hA_le : A ≤ max A 0 := le_max_left _ _
    have hmax_nn : 0 ≤ max A 0 := le_max_right _ _
    have h1 : A + B * LL ≤ (max A 0 + B) * LL := by nlinarith
    have h2 : (max A 0 + B) * LL ≤ LL ^ 2 / 20000 := by nlinarith
    have hLL2_nn : 0 ≤ LL ^ 2 := sq_nonneg LL
    linarith
  have h4 : C0 * exp (B * LL + ((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 12) ≤ exp (T / 10000) := by
    have hlhs : C0 * exp (B * LL + ((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 12) = exp (A + B * LL) := by
      rw [← exp_log hC0_pos, ← exp_add]
      congr 1; simp only [A]; ring
    rw [hlhs]
    exact exp_le_exp.mpr hexp_bound
  exact ⟨hx, hLL16, hL_ge, h4⟩

private lemma goodX_facts_core {x : ℕ} (hx100 : 100 ≤ x)
    (hLL16 : (10 : ℝ) ^ 16 ≤ log (log (x : ℝ)))
    (hL_ge : (10 : ℝ) ^ 12 * log (log (x : ℝ)) ^ 6 ≤ log (x : ℝ)) :
    let L := log (x : ℝ)
    let LL := log L
    let T := sqrt (L * LL)
    0 < L ∧ 0 < LL ∧ (10 : ℝ) ^ 6 * LL ^ 3 ≤ sqrt L ∧ sqrt L ≤ T ∧ T ≤ L ∧
    T ^ 2 = L * LL ∧ ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 2 * L ∧
    log LL ≤ 2 * LL / (10 : ℝ) ^ 8 := by
  set L : ℝ := log (x : ℝ)
  set LL : ℝ := log L
  set T : ℝ := sqrt (L * LL)
  have hL_pos : 0 < L := log_pos (by exact_mod_cast (by omega : 1 < x))
  have hLL_pos : 0 < LL := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 16 by positivity]
  have hsqrtL : (10 : ℝ) ^ 6 * LL ^ 3 ≤ sqrt L := by
    refine le_sqrt_of_sq_le ?_
    have : ((10 : ℝ) ^ 6 * LL ^ 3) ^ 2 = (10 : ℝ) ^ 12 * LL ^ 6 := by ring
    linarith
  have hsqrt_le_T : sqrt L ≤ T :=
    sqrt_le_sqrt (by nlinarith)
  have hLL_le_L : LL ≤ L := by
    have hLL_ge1 : (1 : ℝ) ≤ LL := by linarith
    have hpow : LL ≤ LL ^ 6 := by
      calc LL = LL ^ 1 := (pow_one LL).symm
        _ ≤ LL ^ 6 := pow_le_pow_right₀ hLL_ge1 (by norm_num)
    nlinarith
  have hT_le_L : T ≤ L := by
    rw [sqrt_le_iff]
    exact ⟨hL_pos.le, by nlinarith⟩
  have hT_sq : T ^ 2 = L * LL := sq_sqrt (by positivity)
  have hlog2x : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have hpow : ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ (x : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
    have hlg := log_le_log (by positivity) hpow
    push_cast at hlg
    rw [log_pow] at hlg
    have hlog2 : (0.6 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (Nat.log 2 x : ℝ) ≤ (5 / 3 : ℝ) * L := by
      have hnn : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hL10 : (10 : ℝ) ≤ L := by nlinarith
    push_cast
    linarith
  have hlogLL : log LL ≤ 2 * LL / (10 : ℝ) ^ 8 := by
    have h1 := log_le_two_sqrt hLL_pos
    have h2 : (10 : ℝ) ^ 8 ≤ sqrt LL := by
      refine le_sqrt_of_sq_le ?_
      norm_num at hLL16 ⊢
      linarith
    have h3 : sqrt LL ≤ LL / (10 : ℝ) ^ 8 := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : sqrt LL * sqrt LL = LL := mul_self_sqrt hLL_pos.le
      nlinarith
    linarith
  exact ⟨hL_pos, hLL_pos, hsqrtL, hsqrt_le_T, hT_le_L, hT_sq, hlog2x, hlogLL⟩

private lemma goodX_error_budget_k {k x : ℕ} (hk : 2 ≤ k) (hG : GoodXk k x) :
    1000 * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp (log (log (x : ℝ))) *
      (lcmMoment k x) ^ ((k : ℝ)⁻¹) ≤
      exp (sqrt (log (x : ℝ) * log (log (x : ℝ))) / 10000) := by
  have ⟨hL_pos, hLL_pos, _, _, _, _, hlog2x, _⟩ := goodX_facts_core hG.1 hG.2.1 hG.2.2.1
  rcases hG with ⟨hx100, hLL16, _, h4⟩
  set L : ℝ := log (x : ℝ)
  set LL : ℝ := log L
  have hL_eq : L = exp LL := (exp_log hL_pos).symm
  have hfac1 : ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * exp (4 * LL) := by
    have h1 : ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * L) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hlog2x 4
    have h2 : (2 * L) ^ 4 = 16 * exp (4 * LL) := by
      rw [hL_eq, mul_pow, ← exp_nat_mul]; ring_nf
    linarith
  have hfac2 : (Nat.log 2 x : ℝ) ≤ 2 * exp LL := by
    have h1 : (Nat.log 2 x : ℝ) ≤ ((Nat.log 2 x + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [← hL_eq]; linarith
  have hfac3 : 32 ≤ exp (4 * LL) := by
    have h := Real.add_one_le_exp (4 * LL)
    linarith [show (10 : ℝ) ^ 16 ≤ LL from hLL16]
  have hpref : 1000 * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp LL ≤
      1000 * exp (10 * LL) := by
    have hprod : ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 * (Nat.log 2 x : ℝ) ≤
        (16 * exp (4 * LL)) * (2 * exp LL) :=
      mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    have hprod2 : 1000 * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp LL ≤
        1000 * (32 * exp (6 * LL)) := by
      have hexp6 : (16 * exp (4 * LL)) * (2 * exp LL) * exp LL = 32 * exp (6 * LL) := by
        rw [show (6 : ℝ) * LL = 4 * LL + LL + LL by ring, exp_add, exp_add]; ring
      nlinarith [exp_pos LL]
    have h32 : 32 * exp (6 * LL) ≤ exp (10 * LL) := by
      calc 32 * exp (6 * LL) ≤ exp (4 * LL) * exp (6 * LL) :=
            mul_le_mul_of_nonneg_right hfac3 (exp_nonneg _)
        _ = exp (10 * LL) := by rw [← exp_add]; congr 1; ring
    linarith
  have hmom := lcmMoment_rpow_le (k := k) (x := x) hk (by omega)
  have hmom_nn : 0 ≤ (lcmMoment k x) ^ ((k : ℝ)⁻¹) :=
    rpow_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) _
  calc 1000 * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp LL *
          (lcmMoment k x) ^ ((k : ℝ)⁻¹)
      ≤ (1000 * exp (10 * LL)) *
          ((20 * (k : ℝ)) ^ (2 ^ (k + 1)) *
            exp (((2 ^ (k + 1) : ℝ) / (k : ℝ)) * (6 * LL + 12))) :=
        mul_le_mul hpref hmom hmom_nn (by positivity)
    _ = 1000 * (20 * (k : ℝ)) ^ (2 ^ (k + 1)) *
          exp ((((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 6 + 10) * LL +
            ((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 12) := by
        have hcomb : exp (10 * LL) * exp (((2 ^ (k + 1) : ℝ) / (k : ℝ)) * (6 * LL + 12)) =
            exp ((((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 6 + 10) * LL +
              ((2 ^ (k + 1) : ℝ) / (k : ℝ)) * 12) := by
          rw [← exp_add]; congr 1; ring
        calc (1000 * exp (10 * LL)) *
                ((20 * (k : ℝ)) ^ (2 ^ (k + 1)) *
                  exp (((2 ^ (k + 1) : ℝ) / (k : ℝ)) * (6 * LL + 12)))
            = 1000 * (20 * (k : ℝ)) ^ (2 ^ (k + 1)) *
                (exp (10 * LL) * exp (((2 ^ (k + 1) : ℝ) / (k : ℝ)) * (6 * LL + 12))) := by ring
          _ = _ := by rw [hcomb]
    _ ≤ exp (sqrt (L * LL) / 10000) := h4

private lemma eventually_goodX : ∀ᶠ x : ℕ in atTop, GoodX x :=
  (eventually_goodXk 200 (by norm_num)).mono (fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, goodX_error_budget_k (by norm_num) h⟩)

private lemma goodX_facts {x : ℕ} (hG : GoodX x) :
    let L := log (x : ℝ)
    let LL := log L
    let T := sqrt (L * LL)
    0 < L ∧ 0 < LL ∧ (10 : ℝ) ^ 6 * LL ^ 3 ≤ sqrt L ∧ sqrt L ≤ T ∧ T ≤ L ∧
    T ^ 2 = L * LL ∧ ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 2 * L ∧
    log LL ≤ 2 * LL / (10 : ℝ) ^ 8 :=
  goodX_facts_core hG.1 hG.2.1 hG.2.2.1

private lemma goodX_error_budget {x : ℕ} (hG : GoodX x) :
    1000 * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp (log (log (x : ℝ))) *
      (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) ≤
      exp (sqrt (log (x : ℝ) * log (log (x : ℝ))) / 10000) :=
  hG.2.2.2

private lemma rankin_level_bound {x : ℕ} (hG : GoodX x) (lo a R : ℝ)
    (ha1 : 1 / 5 ≤ a) (ha2 : a ≤ 1) (hR1 : 1 ≤ R) (hRx : R ≤ (x : ℝ)) :
    ∑ n ∈ (intervalNums lo (exp (a * sqrt (log (x : ℝ) * log (log (x : ℝ))))) x).filter
        (fun n : ℕ => R ≤ (n : ℝ)), ((n : ℝ))⁻¹ ≤
      exp (-(log R / (2 * a * log (x : ℝ))) * sqrt (log (x : ℝ) * log (log (x : ℝ))) +
        sqrt (log (x : ℝ) * log (log (x : ℝ))) / 10000) := by
  have ⟨hL_pos, hLL_pos, hsqrtL, hsqrt_le_T, hT_le_L, hT_sq, _, hlogLL⟩ := goodX_facts hG
  have hx100 : 100 ≤ x := hG.1
  have hLL16 : (10 : ℝ) ^ 16 ≤ log (log (x : ℝ)) := hG.2.1
  have hL_ge : (10 : ℝ) ^ 12 * log (log (x : ℝ)) ^ 6 ≤ log (x : ℝ) := hG.2.2.1
  clear hG
  set L : ℝ := log (x : ℝ)
  set LL : ℝ := log L
  set T : ℝ := sqrt (L * LL)
  set hi : ℝ := exp (a * T)
  have hT_pos : 0 < T := lt_of_lt_of_le (sqrt_pos.mpr hL_pos) hsqrt_le_T
  have ha_pos : 0 < a := by linarith
  have haT_ge : 100 ≤ a * T := by
    have hT_big : (10 : ℝ) ^ 6 ≤ T := by
      have h1 : (1 : ℝ) ≤ LL ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith
  have hhi_ge32 : 32 ≤ hi := by
    have h := Real.add_one_le_exp (a * T)
    linarith
  have hhi_le_x : hi ≤ (x : ℝ) := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    rw [← exp_log hx_pos]
    exact exp_le_exp.mpr (by nlinarith)
  have hfloor16 : 16 ≤ ⌊hi⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hfloor_le : (⌊hi⌋₊ : ℝ) ≤ hi := Nat.floor_le (by linarith)
  have hfloor_ge : hi / 2 ≤ (⌊hi⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one hi
    linarith
  have hfloor_le_x : ⌊hi⌋₊ ≤ x := Nat.floor_le_of_le hhi_le_x
  have hlog_floor_le : log (⌊hi⌋₊ : ℝ) ≤ L := by
    have hfl_pos : (0 : ℝ) < (⌊hi⌋₊ : ℝ) := by linarith
    exact log_le_log hfl_pos (hfloor_le.trans hhi_le_x)
  have hlog_log_floor : log (log (⌊hi⌋₊ : ℝ)) ≤ LL := by
    have hlog_fl_pos : 0 < log (⌊hi⌋₊ : ℝ) := log_pos (by linarith)
    exact log_le_log hlog_fl_pos hlog_floor_le
  set u : ℝ := log R / (a * T)
  have hlogR_nn : 0 ≤ log R := log_nonneg hR1
  have hlogR_le : log R ≤ L := log_le_log (by linarith) hRx
  have hu_nn : 0 ≤ u := div_nonneg hlogR_nn (by positivity)
  have hu_eq_main : u * (LL / 2) = (log R / (2 * a * L)) * T := by
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hT_ne : T ≠ 0 := hT_pos.ne'
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hLL_eq : LL = T ^ 2 / L := by rw [hT_sq]; field_simp
    simp only [u]
    rw [hLL_eq]
    field_simp
  have hT_div_LL_ge : (10 : ℝ) ^ 6 * LL ^ 2 ≤ T / LL := by
    rw [le_div_iff₀ hLL_pos]
    nlinarith
  have hT_div_LL_le_sqrt : T / LL ≤ sqrt L := by
    rw [div_le_iff₀ hLL_pos]
    have hsq : T ^ 2 ≤ (sqrt L * LL) ^ 2 := by
      rw [hT_sq, mul_pow, sq_sqrt hL_pos.le]
      have h1 : (1 : ℝ) ≤ LL := by linarith
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hu_le_TLL : u ≤ 5 * T / LL := by
    simp only [u]
    rw [div_le_div_iff₀ (by positivity) hLL_pos]
    have h1 : log R * LL ≤ L * LL := mul_le_mul_of_nonneg_right hlogR_le hLL_pos.le
    rw [← hT_sq] at h1
    nlinarith
  have hu_le_sqrt : u ≤ 5 * sqrt L := by
    have : 5 * T / LL = 5 * (T / LL) := by ring
    linarith [mul_le_mul_of_nonneg_left hT_div_LL_le_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hlog4 : log 4 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  by_cases hsmall : u ≤ sqrt L / LL ^ 2
  · -- Regime 1: small u, take σ = 0
    have hrank := rankin_interval_sum_le lo hi R x hR1 le_rfl (by norm_num)
    have hsum_inv : ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ ((0 : ℝ) - 1) ≤ 6 * LL + 12 := by
      have heq : ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ ((0 : ℝ) - 1) =
          ∑ p ∈ Nat.primesLE ⌊hi⌋₊, ((p : ℝ))⁻¹ :=
        Finset.sum_congr rfl (fun p _ => by rw [zero_sub, rpow_neg_one])
      rw [heq]
      exact (sum_inv_primes_le (by omega)).trans (by linarith)
    have hrhs1 : 4 * R ^ (-(0 : ℝ)) * exp (2 * ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ ((0 : ℝ) - 1)) ≤
        exp (log 4 + 12 * LL + 24) := by
      rw [neg_zero, rpow_zero, mul_one]
      calc 4 * exp (2 * ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ ((0 : ℝ) - 1))
          = exp (log 4) * exp (2 * ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ ((0 : ℝ) - 1)) := by
            rw [exp_log (by norm_num)]
        _ = exp (log 4 + 2 * ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ ((0 : ℝ) - 1)) := (exp_add _ _).symm
        _ ≤ exp (log 4 + 12 * LL + 24) := exp_le_exp.mpr (by linarith only [hsum_inv])
    have hexp_le : log 4 + 12 * LL + 24 ≤ -u * (LL / 2) + T / 10000 := by
      have hu_term : u * (LL / 2) ≤ T / (2 * LL) := by
        have h1 : u * (LL / 2) ≤ (sqrt L / LL ^ 2) * (LL / 2) :=
          mul_le_mul_of_nonneg_right hsmall (by positivity)
        have h2 : (sqrt L / LL ^ 2) * (LL / 2) = sqrt L / (2 * LL) := by field_simp
        have h3 : sqrt L / (2 * LL) ≤ T / (2 * LL) :=
          div_le_div_of_nonneg_right hsqrt_le_T (by positivity)
        linarith
      have hconst : log 4 + 12 * LL + 24 ≤ T / (2 * LL) := by
        have h1 : (13 : ℝ) * LL ≤ T / (2 * LL) := by
          have hhalf : T / (2 * LL) = (T / LL) / 2 := by ring
          rw [hhalf]
          nlinarith only [hT_div_LL_ge, hLL16]
        linarith only [h1, hlog4, hLL16]
      have hTLL : T / LL ≤ T / 10000 :=
        div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith only [hLL16])
      have hsum_half : T / (2 * LL) + T / (2 * LL) = T / LL := by ring
      linarith only [hu_term, hconst, hTLL, hsum_half]
    rw [neg_mul, ← hu_eq_main, ← neg_mul]
    calc ∑ n ∈ (intervalNums lo hi x).filter (fun n : ℕ => R ≤ (n : ℝ)), ((n : ℝ))⁻¹
        ≤ 4 * R ^ (-(0 : ℝ)) * exp (2 * ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ ((0 : ℝ) - 1)) := hrank
      _ ≤ exp (log 4 + 12 * LL + 24) := hrhs1
      _ ≤ exp (-u * (LL / 2) + T / 10000) := exp_le_exp.mpr hexp_le
  · -- Regime 2: large u > sqrt L / LL^2, take σ = log u / (a * T)
    have hu_gt : sqrt L / LL ^ 2 < u := not_le.mp hsmall
    have hu_ge_big : (10 : ℝ) ^ 6 * LL ≤ u := by
      have h1 : (10 : ℝ) ^ 6 * LL ≤ sqrt L / LL ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h3 : (10 : ℝ) ^ 6 * LL * LL ^ 2 = (10 : ℝ) ^ 6 * LL ^ 3 := by ring
        linarith only [hsqrtL, h3]
      linarith only [hu_gt, h1]
    have hu_gt1 : 1 < u := by linarith only [hu_ge_big, hLL16]
    have hu_pos : 0 < u := by linarith only [hu_gt1]
    have hlogu_pos : 0 < log u := log_pos hu_gt1
    have hu_le_L : u ≤ L := by
      have h5 : 5 * sqrt L ≤ L := by
        have h1 : 5 ≤ sqrt L := by
          have hpow : (1 : ℝ) ≤ LL ^ 3 := one_le_pow₀ (by linarith only [hLL16])
          nlinarith only [hsqrtL, hpow]
        have hsq : sqrt L * sqrt L = L := mul_self_sqrt hL_pos.le
        nlinarith only [h1, hsq, sqrt_nonneg L]
      linarith only [hu_le_sqrt, h5]
    have hlogu_le_LL : log u ≤ LL := log_le_log hu_pos hu_le_L
    set σ : ℝ := log u / (a * T)
    have hσ_pos : 0 < σ := div_pos hlogu_pos (by positivity)
    have hσ_le : σ ≤ 1 / 10 := by
      simp only [σ]
      rw [div_le_iff₀ (by positivity)]
      have hT_big : 50 * LL ≤ T := by
        have h1 : (1 : ℝ) ≤ LL ^ 2 := one_le_pow₀ (by linarith only [hLL16])
        nlinarith only [hsqrtL, hsqrt_le_T, h1, hLL_pos]
      nlinarith only [hT_big, ha1, hlogu_le_LL, hT_pos]
    have hrank := rankin_interval_sum_le lo hi R x hR1 hσ_pos.le hσ_le
    have hprimes := sum_rpow_primes_le (y := ⌊hi⌋₊) hfloor16 hσ_pos hσ_le
    have hhi_σ : hi ^ σ = u := by
      simp only [hi, σ]
      rw [← exp_mul]
      have haT_ne : a * T ≠ 0 := by positivity
      have : a * T * (log u / (a * T)) = log u := by field_simp
      rw [this, exp_log hu_pos]
    have hhi_σ2 : hi ^ (σ / 2) = sqrt u := by
      simp only [hi, σ]
      rw [← exp_mul, sqrt_eq_rpow, rpow_def_of_pos hu_pos]
      congr 1
      have haT_ne : a * T ≠ 0 := by positivity
      field_simp
    have hfl_σ : (⌊hi⌋₊ : ℝ) ^ σ ≤ u :=
      (rpow_le_rpow (by positivity) hfloor_le hσ_pos.le).trans hhi_σ.le
    have hfl_σ2 : (⌊hi⌋₊ : ℝ) ^ (σ / 2) ≤ sqrt u :=
      (rpow_le_rpow (by positivity) hfloor_le (by positivity)).trans hhi_σ2.le
    have hlog_fl_ge : (1 / 2 : ℝ) * (a * T) ≤ log (⌊hi⌋₊ : ℝ) := by
      have h1 : log (hi / 2) ≤ log (⌊hi⌋₊ : ℝ) := log_le_log (by positivity) hfloor_ge
      rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at h1
      have hlog2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith only [h1, hlog2, haT_ge]
    have hσ_log_fl : log u / 2 ≤ σ * log (⌊hi⌋₊ : ℝ) := by
      have h1 : σ * ((1 / 2 : ℝ) * (a * T)) ≤ σ * log (⌊hi⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_fl_ge hσ_pos.le
      have h2 : σ * ((1 / 2 : ℝ) * (a * T)) = log u / 2 := by
        simp only [σ]; field_simp
      linarith only [h1, h2]
    have hlogu_lb : LL / 2 - 2 * log LL ≤ log u := by
      have h1 : log (sqrt L / LL ^ 2) ≤ log u := log_le_log (by positivity) hu_gt.le
      rw [log_div (sqrt_pos.mpr hL_pos).ne' (by positivity), log_sqrt hL_pos.le, log_pow] at h1
      push_cast at h1; linarith only [h1]
    have hlogu_ge1 : 1 ≤ log u := by linarith only [hlogu_lb, hlogLL, hLL16]
    have hterm1 : 2 * ((⌊hi⌋₊ : ℝ) ^ (σ / 2) * (6 * log (log (⌊hi⌋₊ : ℝ)) + 12)) ≤ T / LL := by
      have h1 : 2 * ((⌊hi⌋₊ : ℝ) ^ (σ / 2) * (6 * log (log (⌊hi⌋₊ : ℝ)) + 12)) ≤
          2 * sqrt u * (7 * LL) := by
        have h612 : 6 * log (log (⌊hi⌋₊ : ℝ)) + 12 ≤ 7 * LL := by linarith only [hlog_log_floor, hLL16]
        have hll_fl_nn : 0 ≤ log (log (⌊hi⌋₊ : ℝ)) := log_nonneg (by linarith only [hlog_fl_ge, haT_ge])
        have hmul := mul_le_mul hfl_σ2 h612 (by linarith only [hll_fl_nn]) (sqrt_nonneg u)
        linarith only [hmul]
      have hsq : (2 * sqrt u * (7 * LL)) ^ 2 ≤ (T / LL) ^ 2 := by
        have hlhs : (2 * sqrt u * (7 * LL)) ^ 2 = 196 * u * LL ^ 2 := by
          rw [mul_pow, mul_pow, sq_sqrt hu_pos.le]; ring
        have hrhs : (T / LL) ^ 2 = L / LL := by
          rw [div_pow, hT_sq]; field_simp
        rw [hlhs, hrhs, le_div_iff₀ hLL_pos]
        have h980 : 196 * u * LL ^ 2 * LL ≤ 980 * sqrt L * LL ^ 3 := by
          have hpow3 : 0 ≤ LL ^ 3 := pow_nonneg hLL_pos.le 3
          have heq1 : 196 * u * LL ^ 2 * LL = (196 * u) * LL ^ 3 := by ring
          have heq2 : 980 * sqrt L * LL ^ 3 = (196 * (5 * sqrt L)) * LL ^ 3 := by ring
          rw [heq1, heq2]
          exact mul_le_mul_of_nonneg_right (by linarith only [hu_le_sqrt]) hpow3
        have hbig : 980 * sqrt L * LL ^ 3 ≤ L := by
          have hsqL : sqrt L * sqrt L = L := mul_self_sqrt hL_pos.le
          have h2 : 980 * LL ^ 3 ≤ sqrt L := by nlinarith only [hsqrtL, pow_nonneg hLL_pos.le 3]
          nlinarith only [hsqL, h2, sqrt_nonneg L]
        linarith only [h980, hbig]
      exact h1.trans (le_of_sq_le_sq hsq (by positivity))
    have hterm2 : 2 * (40 * (⌊hi⌋₊ : ℝ) ^ σ / (σ * log (⌊hi⌋₊ : ℝ))) ≤ 800 * T / LL := by
      have h1 : 40 * (⌊hi⌋₊ : ℝ) ^ σ / (σ * log (⌊hi⌋₊ : ℝ)) ≤ 40 * u / (log u / 2) :=
        div_le_div₀ (by positivity) (by linarith only [hfl_σ]) (by positivity) hσ_log_fl
      have h2 : 40 * u / (log u / 2) = 80 * u / log u := by ring
      have h3 : 80 * u / log u ≤ 80 * u := by
        rw [div_le_iff₀ hlogu_pos]; nlinarith only [hlogu_ge1, hu_pos]
      have h4 : 80 * u ≤ 400 * T / LL := by
        have h5 : 80 * (5 * T / LL) = 400 * T / LL := by ring
        linarith only [hu_le_TLL, h5]
      have h6 : 2 * (400 * T / LL) = 800 * T / LL := by ring
      linarith only [h1, h2, h3, h4, h6]
    have hRpow : R ^ (-σ) = exp (-u * log u) := by
      rw [rpow_def_of_pos (by linarith only [hR1])]
      congr 1
      simp only [σ, u]
      ring
    have hfinal_exp : log 4 + (-u * log u) + (T / LL + 800 * T / LL) ≤ -u * (LL / 2) + T / 10000 := by
      have hu_err : u * (2 * log LL) ≤ 20 * T / (10 : ℝ) ^ 8 := by
        have h1 : u * (2 * log LL) ≤ (5 * T / LL) * (4 * LL / (10 : ℝ) ^ 8) := by
          have hlogLL_nn : 0 ≤ log LL := log_nonneg (by linarith only [hLL16])
          exact mul_le_mul hu_le_TLL (by linarith only [hlogLL]) (by linarith only [hlogLL_nn]) (by positivity)
        have h2 : (5 * T / LL) * (4 * LL / (10 : ℝ) ^ 8) = 20 * T / (10 : ℝ) ^ 8 := by
          have hLL_ne : LL ≠ 0 := hLL_pos.ne'
          calc (5 * T / LL) * (4 * LL / (10 : ℝ) ^ 8) = (20 * T / (10 : ℝ) ^ 8) * (LL / LL) := by ring
            _ = 20 * T / (10 : ℝ) ^ 8 := by rw [div_self hLL_ne, mul_one]
        linarith only [h1, h2]
      have hlog4_le : log 4 ≤ T / LL := by
        have h1 : (1 : ℝ) ≤ LL ^ 2 := one_le_pow₀ (by linarith only [hLL16])
        nlinarith only [hT_div_LL_ge, h1, hlog4]
      have hTLL_le : 802 * T / LL ≤ 802 * T / (10 : ℝ) ^ 16 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hLL16
      have hul : -u * log u ≤ -u * (LL / 2) + u * (2 * log LL) := by
        nlinarith only [hlogu_lb, hu_pos]
      have h802 : 20 * T / (10 : ℝ) ^ 8 + 802 * T / (10 : ℝ) ^ 16 ≤ T / 10000 := by
        have hnum : (20 : ℝ) / (10 : ℝ) ^ 8 + 802 / (10 : ℝ) ^ 16 ≤ 1 / 10000 := by norm_num
        nlinarith only [hnum, hT_pos]
      have hsumT : T / LL + (T / LL + 800 * T / LL) = 802 * T / LL := by ring
      linarith only [hu_err, hlog4_le, hTLL_le, hul, h802, hsumT]
    rw [neg_mul, ← hu_eq_main, ← neg_mul]
    calc ∑ n ∈ (intervalNums lo hi x).filter (fun n : ℕ => R ≤ (n : ℝ)), ((n : ℝ))⁻¹
        ≤ 4 * R ^ (-σ) * exp (2 * ∑ p ∈ Nat.primesLE ⌊hi⌋₊, (p : ℝ) ^ (σ - 1)) := hrank
      _ ≤ 4 * exp (-u * log u) *
            exp (2 * ((⌊hi⌋₊ : ℝ) ^ (σ / 2) * (6 * log (log (⌊hi⌋₊ : ℝ)) + 12) +
              40 * (⌊hi⌋₊ : ℝ) ^ σ / (σ * log (⌊hi⌋₊ : ℝ)))) := by
          rw [hRpow]
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hprimes])) (by positivity)
      _ ≤ exp (log 4) * exp (-u * log u) * exp (T / LL + 800 * T / LL) := by
          rw [exp_log (by norm_num)]
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
          linarith only [hterm1, hterm2]
      _ = exp (log 4 + (-u * log u) + (T / LL + 800 * T / LL)) := by
          rw [← exp_add, ← exp_add]
      _ ≤ exp (-u * (LL / 2) + T / 10000) := exp_le_exp.mpr hfinal_exp

private lemma card_intervalNums_dyadic {x : ℕ} (hG : GoodX x) (lo a R : ℝ)
    (ha1 : 1 / 5 ≤ a) (ha2 : a ≤ 1) (hR1 : 1 ≤ R) (hRx : R ≤ (x : ℝ)) :
    (((intervalNums lo (exp (a * sqrt (log (x : ℝ) * log (log (x : ℝ))))) x).filter
        (fun n : ℕ => R ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R)).card : ℝ) ≤
      2 * R * exp (-(log R / (2 * a * log (x : ℝ))) * sqrt (log (x : ℝ) * log (log (x : ℝ))) +
        sqrt (log (x : ℝ) * log (log (x : ℝ))) / 10000) := by
  set hi : ℝ := exp (a * sqrt (log (x : ℝ) * log (log (x : ℝ))))
  set S := (intervalNums lo hi x).filter (fun n : ℕ => R ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R)
  have h1 : (S.card : ℝ) ≤ 2 * R * ∑ n ∈ S, ((n : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    calc (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ S, 2 * R * ((n : ℝ))⁻¹ := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hlt : (n : ℝ) < 2 * R := (Finset.mem_filter.mp hn).2.2
          have hpos : (0 : ℝ) < (n : ℝ) := by linarith [(Finset.mem_filter.mp hn).2.1]
          rw [← div_eq_mul_inv, one_le_div hpos]
          linarith
  have hsub : S ⊆ (intervalNums lo hi x).filter (fun n : ℕ => R ≤ (n : ℝ)) := by
    intro n hn
    have hm := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
  have h2 : ∑ n ∈ S, ((n : ℝ))⁻¹ ≤
      ∑ n ∈ (intervalNums lo hi x).filter (fun n : ℕ => R ≤ (n : ℝ)), ((n : ℝ))⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  calc (S.card : ℝ) ≤ 2 * R * ∑ n ∈ S, ((n : ℝ))⁻¹ := h1
    _ ≤ 2 * R * ∑ n ∈ (intervalNums lo hi x).filter (fun n : ℕ => R ≤ (n : ℝ)), ((n : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 2 * R * exp (-(log R / (2 * a * log (x : ℝ))) * sqrt (log (x : ℝ) * log (log (x : ℝ))) +
          sqrt (log (x : ℝ) * log (log (x : ℝ))) / 10000) :=
        mul_le_mul_of_nonneg_left (rankin_level_bound hG lo a R ha1 ha2 hR1 hRx) (by positivity)

private lemma card_intervalNums_dyadic_div_prime {x p : ℕ} (hG : GoodX x) (lo a R : ℝ)
    (ha1 : 1 / 5 ≤ a) (ha2 : a ≤ 1) (hR1 : 1 ≤ R) (hRx : R ≤ (x : ℝ))
    (hp : p.Prime) (hp_le : (p : ℝ) ≤ exp (a * sqrt (log (x : ℝ) * log (log (x : ℝ))))) :
    (((intervalNums lo (exp (a * sqrt (log (x : ℝ) * log (log (x : ℝ))))) x).filter
        (fun n : ℕ => R ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R ∧ p ∣ n)).card : ℝ) ≤
      (2 * R / (p : ℝ)) *
        exp (-(log R / (2 * a * log (x : ℝ))) * sqrt (log (x : ℝ) * log (log (x : ℝ))) +
          sqrt (log (x : ℝ) * log (log (x : ℝ))) / 10000 + log (log (x : ℝ))) := by
  have ⟨hL_pos, hLL_pos, _, hsqrt_le_T, _, hT_sq, _, _⟩ := goodX_facts hG
  set L : ℝ := log (x : ℝ)
  set LL : ℝ := log L
  set T : ℝ := sqrt (L * LL)
  set hi : ℝ := exp (a * T)
  set S := (intervalNums lo hi x).filter (fun n : ℕ => R ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R ∧ p ∣ n)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ha_pos : 0 < a := by linarith
  by_cases h2R : 2 * R ≤ (p : ℝ)
  · have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      have hm := Finset.mem_filter.mp hn
      have hn_pos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm.1).1).1
      have hple : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hn_pos hm.2.2.2)
      linarith [hm.2.2.1]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hp_lt_2R : (p : ℝ) < 2 * R := not_le.mp h2R
    have hinj : Set.InjOn (fun n : ℕ => n / p) (S : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : p ∣ n₁ := (Finset.mem_filter.mp hn₁).2.2.2
      have h2 : p ∣ n₂ := (Finset.mem_filter.mp hn₂).2.2.2
      dsimp only at heq
      rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
    by_cases hRp : R < (p : ℝ)
    · -- Quotient m = n / p satisfies 1 ≤ m < 2, so m = 1, hence |S| ≤ 1
      have himg_sub : S.image (fun n : ℕ => n / p) ⊆ {1} := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hnf := Finset.mem_filter.mp hn
        have hn_pos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnf.1).1).1
        have hpn : p ∣ n := hnf.2.2.2
        have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hpn) hp.pos
        have hlt2 : ((n / p : ℕ) : ℝ) < 2 := by
          rw [Nat.cast_div hpn hp_pos.ne', div_lt_iff₀ hp_pos]
          linarith [hnf.2.2.1]
        have hlt2_nat : n / p < 2 := by exact_mod_cast hlt2
        exact Finset.mem_singleton.mpr (by omega)
      have hcard1 : (S.card : ℝ) ≤ 1 := by
        have hnat : S.card ≤ 1 := by
          calc S.card = (S.image (fun n : ℕ => n / p)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ ({1} : Finset ℕ).card := Finset.card_le_card himg_sub
            _ = 1 := Finset.card_singleton 1
        exact_mod_cast hnat
      have h1le_ratio : 1 ≤ 2 * R / (p : ℝ) := by
        rw [one_le_div hp_pos]; linarith
      have hlogR_le_aT : log R ≤ a * T := by
        have h1 : log R ≤ log (p : ℝ) := log_le_log (by linarith) hRp.le
        have h2 : log (p : ℝ) ≤ log hi := log_le_log hp_pos hp_le
        rw [log_exp] at h2; linarith
      have hexp_nn : 0 ≤ -(log R / (2 * a * L)) * T + T / 10000 + LL := by
        have h1 : (log R / (2 * a * L)) * T ≤ LL / 2 := by
          have h2 : (log R / (2 * a * L)) * T ≤ ((a * T) / (2 * a * L)) * T :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlogR_le_aT (by positivity))
              (sqrt_nonneg _)
          have h3 : ((a * T) / (2 * a * L)) * T = LL / 2 := by
            have hL_ne : L ≠ 0 := hL_pos.ne'
            have ha_ne : a ≠ 0 := ha_pos.ne'
            calc ((a * T) / (2 * a * L)) * T = T ^ 2 / (2 * L) := by field_simp
              _ = (L * LL) / (2 * L) := by rw [hT_sq]
              _ = LL / 2 := by field_simp
          linarith
        have hT_nn : 0 ≤ T := sqrt_nonneg _
        linarith
      have hexp_ge1 : (1 : ℝ) ≤ exp (-(log R / (2 * a * L)) * T + T / 10000 + LL) :=
        one_le_exp hexp_nn
      nlinarith
    · -- R ≥ p, so R' = R / p ∈ [1, x]
      have hp_le_R : (p : ℝ) ≤ R := not_lt.mp hRp
      set R' : ℝ := R / (p : ℝ)
      have hR'1 : 1 ≤ R' := (one_le_div hp_pos).mpr hp_le_R
      have hR'x : R' ≤ (x : ℝ) := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
        exact (div_le_self (by linarith) hp1).trans hRx
      have himg_sub : S.image (fun n : ℕ => n / p) ⊆
          (intervalNums lo hi x).filter (fun m : ℕ => R' ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R') := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hnf := Finset.mem_filter.mp hn
        have hni := Finset.mem_filter.mp hnf.1
        have hn_pos : 0 < n := (Finset.mem_Icc.mp hni.1).1
        have hn_le : n ≤ x := (Finset.mem_Icc.mp hni.1).2
        have hpn : p ∣ n := hnf.2.2.2
        have hm_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hpn) hp.pos
        have hm_le : n / p ≤ x := (Nat.div_le_self n p).trans hn_le
        have hm_pf : ∀ q ∈ (n / p).primeFactors, lo < (q : ℝ) ∧ (q : ℝ) ≤ hi := by
          intro q hq
          have hq_dvd_n : q ∣ n := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hpn)
          exact hni.2 q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hq_dvd_n, hn_pos.ne'⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩, ?_, ?_⟩
        · rw [Nat.cast_div hpn hp_pos.ne']
          exact div_le_div_of_nonneg_right hnf.2.1 hp_pos.le
        · rw [Nat.cast_div hpn hp_pos.ne', show 2 * R' = (2 * R) / (p : ℝ) by ring]
          exact div_lt_div_of_pos_right hnf.2.2.1 hp_pos
      have hcard_le : (S.card : ℝ) ≤
          (((intervalNums lo hi x).filter (fun m : ℕ => R' ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R')).card : ℝ) := by
        have hnat : S.card ≤ ((intervalNums lo hi x).filter (fun m : ℕ => R' ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R')).card := by
          calc S.card = (S.image (fun n : ℕ => n / p)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card himg_sub
        exact_mod_cast hnat
      have hdyad := card_intervalNums_dyadic hG lo a R' ha1 ha2 hR'1 hR'x
      have hlogR' : log R - a * T ≤ log R' := by
        simp only [R']
        rw [log_div (by linarith) hp_pos.ne']
        have hlp : log (p : ℝ) ≤ a * T := by
          have := log_le_log hp_pos hp_le
          rwa [log_exp] at this
        linarith
      have hexp_le : -(log R' / (2 * a * L)) * T + T / 10000 ≤
          -(log R / (2 * a * L)) * T + T / 10000 + LL := by
        have h1 : -log R' ≤ -log R + a * T := by linarith
        have h2 : -(log R' / (2 * a * L)) * T ≤ (-(log R) + a * T) / (2 * a * L) * T := by
          rw [← neg_div]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity)) (sqrt_nonneg _)
        have h3 : (-(log R) + a * T) / (2 * a * L) * T =
            -(log R / (2 * a * L)) * T + LL / 2 := by
          have hL_ne : L ≠ 0 := hL_pos.ne'
          have ha_ne : a ≠ 0 := ha_pos.ne'
          calc (-(log R) + a * T) / (2 * a * L) * T
              = -(log R / (2 * a * L)) * T + T ^ 2 / (2 * L) := by field_simp
            _ = -(log R / (2 * a * L)) * T + (L * LL) / (2 * L) := by rw [hT_sq]
            _ = -(log R / (2 * a * L)) * T + LL / 2 := by field_simp
        linarith
      calc (S.card : ℝ) ≤ 2 * R' * exp (-(log R' / (2 * a * L)) * T + T / 10000) := hcard_le.trans hdyad
        _ = (2 * R / (p : ℝ)) * exp (-(log R' / (2 * a * L)) * T + T / 10000) := by
            simp only [R']; ring
        _ ≤ (2 * R / (p : ℝ)) * exp (-(log R / (2 * a * L)) * T + T / 10000 + LL) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_le) (by positivity)

private lemma dyadic_gt_y4_bound {x : ℕ} {Q : Finset ℕ} {a : ℕ → ℤ}
    (hG : GoodX x)
    (hQ : ∀ q ∈ Q, x / 2 < q ∧ q ≤ x)
    (hdisj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ¬ ∃ z : ℤ, z ≡ a q [ZMOD (q : ℤ)] ∧ z ≡ a q' [ZMOD (q' : ℤ)]) :
    ((Q.filter (fun q : ℕ => ∃ p ∈ q.primeFactors,
        exp ((9 / 10 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ)))) < (p : ℝ))).card : ℝ) ≤
      (1 / 2 : ℝ) * (x : ℝ) * scaleL x ^ (-(88 / 100 : ℝ)) := by
  have ⟨hL_pos, hLL_pos, hsqrtL, hsqrt_le_T, hT_le_L, _, _, _⟩ := goodX_facts hG
  have hbud := goodX_error_budget hG
  rcases hG with ⟨hx100, hLL16, _, _⟩
  set L : ℝ := log (x : ℝ)
  set LL : ℝ := log L
  set T : ℝ := sqrt (L * LL)
  set y₄ : ℝ := exp ((9 / 10 : ℝ) * T)
  set Q_large := Q.filter (fun q : ℕ => ∃ p ∈ q.primeFactors, y₄ < (p : ℝ))
  set K : ℕ := Nat.log 2 x + 1
  have hT_big : (10 : ℝ) ^ 6 ≤ T := by
    have : (1 : ℝ) ≤ LL ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hy4_ge10 : 10 ≤ y₄ := by
    have := Real.add_one_le_exp ((9 / 10 : ℝ) * T)
    linarith
  have hy4_le_x : y₄ ≤ (x : ℝ) := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    rw [← exp_log hx_pos]
    exact exp_le_exp.mpr (by nlinarith)
  let cell : ℕ × ℕ → Finset ℕ := fun er =>
    Q_large.filter (fun q : ℕ =>
      (∀ p ∈ q.primeFactors, (p : ℝ) ≤ 2 * (2 ^ er.1 : ℝ)) ∧
      1 < intervalPart (2 ^ er.1 : ℝ) (x : ℝ) q ∧
      (2 ^ er.2 : ℝ) ≤ (intervalPart (2 ^ er.1 : ℝ) (x : ℝ) q : ℝ) ∧
      (intervalPart (2 ^ er.1 : ℝ) (x : ℝ) q : ℝ) < 2 * (2 ^ er.2 : ℝ))
  set idx := ((Finset.range K) ×ˢ (Finset.range K)).filter
    (fun er : ℕ × ℕ => y₄ / 2 < (2 ^ er.1 : ℝ) ∧ (2 ^ er.1 : ℝ) ≤ (x : ℝ))
  have hcover : Q_large ⊆ idx.biUnion cell := by
    intro q hq
    have hqL := Finset.mem_filter.mp hq
    have hq_bounds := hQ q hqL.1
    have hq_pos : 0 < q := by omega
    rcases hqL.2 with ⟨p₀, hp₀, hp₀_gt⟩
    have hpf_ne : q.primeFactors.Nonempty := ⟨p₀, hp₀⟩
    set p_max := q.primeFactors.max' hpf_ne
    have hp_mem : p_max ∈ q.primeFactors := Finset.max'_mem q.primeFactors hpf_ne
    have hp_pr : p_max.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_gt_y4 : y₄ < (p_max : ℝ) :=
      lt_of_lt_of_le hp₀_gt (Nat.cast_le.mpr (Finset.le_max' _ p₀ hp₀))
    have hp_le_x : p_max ≤ x := (Nat.le_of_dvd hq_pos (Nat.dvd_of_mem_primeFactors hp_mem)).trans hq_bounds.2
    set e := Nat.log 2 p_max
    have he_lt_K : e < K := by
      have : e ≤ Nat.log 2 x := Nat.log_mono_right hp_le_x
      omega
    have h2e_le : 2 ^ e ≤ p_max := Nat.pow_log_le_self 2 hp_pr.ne_zero
    have h2e_lt : 2 ^ e < p_max := by
      by_contra h
      have heq : p_max = 2 ^ e := by omega
      have hge1 : 1 ≤ e := by
        have hgt2 : 2 < p_max := by
          have : (2 : ℝ) < (p_max : ℝ) := by linarith
          exact_mod_cast this
        exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      have h2dvd : 2 ∣ p_max := heq ▸ dvd_pow_self 2 (by omega)
      have hp2 : p_max = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h2dvd |>.symm
      have : (p_max : ℝ) = 2 := by exact_mod_cast hp2
      linarith
    have hp_lt_2P : p_max < 2 * 2 ^ e := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p_max
      rw [pow_succ'] at this; exact this
    have h2e_gt_y4 : y₄ / 2 < (2 ^ e : ℝ) := by
      have : (p_max : ℝ) < 2 * (2 ^ e : ℝ) := by exact_mod_cast hp_lt_2P
      linarith
    have h2e_le_x : (2 ^ e : ℝ) ≤ (x : ℝ) := by exact_mod_cast h2e_le.trans hp_le_x
    set b := intervalPart (2 ^ e : ℝ) (x : ℝ) q
    have hp_dvd_b : p_max ∣ b := by
      have hp_dvd_fac : p_max ^ q.factorization p_max ∣ b := by
        refine Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp_mem, ?_, ?_⟩)
        · exact_mod_cast h2e_lt
        · exact_mod_cast hp_le_x
      have hge1 : 1 ≤ q.factorization p_max :=
        Nat.Prime.factorization_pos_of_dvd hp_pr hq_pos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
      exact (dvd_pow_self p_max (by omega)).trans hp_dvd_fac
    have hb_pos : 0 < b := intervalPart_pos _ _ q
    have hb_gt1 : 1 < b := lt_of_lt_of_le hp_pr.one_lt (Nat.le_of_dvd hb_pos hp_dvd_b)
    have hb_le_x : b ≤ x := (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hq_bounds.2
    set r := Nat.log 2 b
    have hr_lt_K : r < K := by
      have : r ≤ Nat.log 2 x := Nat.log_mono_right hb_le_x
      omega
    have h2r_le : (2 ^ r : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hb_pos.ne'
    have hb_lt_2r : (b : ℝ) < 2 * (2 ^ r : ℝ) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
      rw [pow_succ'] at this
      exact_mod_cast this
    refine Finset.mem_biUnion.mpr ⟨(e, r), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt_K, Finset.mem_range.mpr hr_lt_K⟩,
        h2e_gt_y4, h2e_le_x⟩
    · refine Finset.mem_filter.mpr ⟨hq, fun p hp => ?_, hb_gt1, h2r_le, hb_lt_2r⟩
      have hple : p ≤ p_max := Finset.le_max' _ p hp
      have : (p : ℝ) ≤ (p_max : ℝ) := Nat.cast_le.mpr hple
      have : (p_max : ℝ) < 2 * (2 ^ e : ℝ) := by exact_mod_cast hp_lt_2P
      linarith
  have hcell_bound : ∀ er ∈ idx, ((cell er).card : ℝ) ≤
      2 * (x : ℝ) * (Nat.log 2 x : ℝ) * (2 ^ er.1 : ℝ) ^ (-(199 / 200 : ℝ)) *
        (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := by
    intro er her
    have her_f := Finset.mem_filter.mp her
    set P : ℝ := (2 ^ er.1 : ℝ)
    set R : ℝ := (2 ^ er.2 : ℝ)
    have hP_pos : 0 < P := by positivity
    have hP_ge1 : 1 ≤ P := by simp only [P]; exact_mod_cast Nat.one_le_pow er.1 2 (by norm_num)
    have hP_le_x : P ≤ (x : ℝ) := her_f.2.2
    have hR_pos : 0 < R := by positivity
    set Bset := (intervalNums P (2 * P) x).filter
      (fun b : ℕ => 1 < b ∧ R ≤ (b : ℝ) ∧ (b : ℝ) < 2 * R)
    have hB_card : (Bset.card : ℝ) ≤ 2 * R := by
      have hsub : Bset ⊆ Finset.Icc 1 (2 * 2 ^ er.2) := by
        intro b hb
        have hbf := Finset.mem_filter.mp hb
        have hb_lt : b < 2 * 2 ^ er.2 := by have h := hbf.2.2.2; simp only [R] at h; exact_mod_cast h
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hnat : Bset.card ≤ 2 * 2 ^ er.2 := (Finset.card_le_card hsub).trans (by simp)
      simp only [R]; exact_mod_cast hnat
    set K_int : ℝ := (Nat.log 2 x : ℝ) * (2 * R / P)
    have hinter : ∀ C : Finset ℕ, C ⊆ Bset → (∀ b₁ ∈ C, ∀ b₂ ∈ C, 1 < Nat.gcd b₁ b₂) →
        (C.card : ℝ) ≤ K_int := by
      intro C hCB hgcd
      by_cases hCe : C = ∅
      · rw [hCe, Finset.card_empty, Nat.cast_zero]; positivity
      · rcases Finset.nonempty_iff_ne_empty.mpr hCe with ⟨b₀, hb₀⟩
        have hb₀_B := hCB hb₀
        have hb₀_int := Finset.mem_filter.mp (Finset.mem_filter.mp hb₀_B).1
        have hb₀_pos : 0 < b₀ := (Finset.mem_Icc.mp hb₀_int.1).1
        have hb₀_le_x : b₀ ≤ x := (Finset.mem_Icc.mp hb₀_int.1).2
        have hC_cov : C ⊆ b₀.primeFactors.biUnion (fun p => C.filter (fun b => p ∣ b)) := by
          intro b hb
          have hg := hgcd b₀ hb₀ b hb
          rcases Nat.exists_prime_and_dvd (by omega : Nat.gcd b₀ b ≠ 1) with ⟨p, hp_pr, hp_g⟩
          have hp_b0 : p ∣ b₀ := hp_g.trans (Nat.gcd_dvd_left b₀ b)
          have hp_b : p ∣ b := hp_g.trans (Nat.gcd_dvd_right b₀ b)
          exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_b0, hb₀_pos.ne'⟩,
            Finset.mem_filter.mpr ⟨hb, hp_b⟩⟩
        have hper_p : ∀ p ∈ b₀.primeFactors,
            ((C.filter (fun b => p ∣ b)).card : ℝ) ≤ 2 * R / P := by
          intro p hp
          have hp_gt_P : P < (p : ℝ) := (hb₀_int.2 p hp).1
          have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans hP_pos hp_gt_P
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hinj : Set.InjOn (fun b : ℕ => b / p) ((C.filter (fun b => p ∣ b)) : Set ℕ) := by
            intro b₁ hb₁ b₂ hb₂ heq
            have h1 := (Finset.mem_filter.mp hb₁).2
            have h2 := (Finset.mem_filter.mp hb₂).2
            dsimp only at heq
            rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
          have himg : (C.filter (fun b => p ∣ b)).image (fun b : ℕ => b / p) ⊆
              Finset.Icc 1 ⌊2 * R / P⌋₊ := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨b, hb, rfl⟩
            have hbf := Finset.mem_filter.mp hb
            have hb_B := Finset.mem_filter.mp (hCB hbf.1)
            have hb_pos : 0 < b := by omega
            refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb_pos hbf.2) hp_pr.pos, ?_⟩
            refine Nat.le_floor ?_
            rw [Nat.cast_div hbf.2 hp_pos.ne']
            calc (b : ℝ) / (p : ℝ) ≤ (2 * R) / (p : ℝ) :=
                  div_le_div_of_nonneg_right hb_B.2.2.2.le hp_pos.le
              _ ≤ 2 * R / P := div_le_div_of_nonneg_left (by positivity) hP_pos hp_gt_P.le
          have hnat : (C.filter (fun b => p ∣ b)).card ≤ ⌊2 * R / P⌋₊ := by
            calc (C.filter (fun b => p ∣ b)).card
                = ((C.filter (fun b => p ∣ b)).image (fun b : ℕ => b / p)).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.Icc 1 ⌊2 * R / P⌋₊).card := Finset.card_le_card himg
              _ = ⌊2 * R / P⌋₊ := by simp
          exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
        have hsum_le : (C.card : ℝ) ≤ ∑ p ∈ b₀.primeFactors, ((C.filter (fun b => p ∣ b)).card : ℝ) := by
          have hnat : C.card ≤ ∑ p ∈ b₀.primeFactors, (C.filter (fun b => p ∣ b)).card :=
            (Finset.card_le_card hC_cov).trans Finset.card_biUnion_le
          exact_mod_cast hnat
        calc (C.card : ℝ) ≤ ∑ p ∈ b₀.primeFactors, ((C.filter (fun b => p ∣ b)).card : ℝ) := hsum_le
          _ ≤ ∑ _p ∈ b₀.primeFactors, (2 * R / P) := Finset.sum_le_sum hper_p
          _ = (b₀.primeFactors.card : ℝ) * (2 * R / P) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.log 2 x : ℝ) * (2 * R / P) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_primeFactors_le_log2 hb₀_pos hb₀_le_x))
                (by positivity)
    have hcell_Q : ∀ q ∈ cell er, 0 < q ∧ q ≤ x ∧ intervalPart P (x : ℝ) q ∈ Bset := by
      intro q hq
      have hqf := Finset.mem_filter.mp hq
      have hqQ := (Finset.mem_filter.mp hqf.1).1
      have hqb := hQ q hqQ
      have hq_pos : 0 < q := by omega
      have hb_pos : 0 < intervalPart P (x : ℝ) q := intervalPart_pos _ _ q
      have hb_le : intervalPart P (x : ℝ) q ≤ x :=
        (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hqb.2
      refine ⟨hq_pos, hqb.2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩,
        fun p hp => ?_⟩, hqf.2.2.1, hqf.2.2.2.1, hqf.2.2.2.2⟩⟩
      have hpm := intervalPart_primeFactors_mem hp
      have hp_dvd_q : p ∣ q := (Nat.dvd_of_mem_primeFactors hp).trans (intervalPart_dvd hq_pos.ne')
      have hp_q : p ∈ q.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hp_dvd_q, hq_pos.ne'⟩
      exact ⟨hpm.1, hqf.2.1 p hp_q⟩
    have hcell_disj : ∀ q ∈ cell er, ∀ q' ∈ cell er, q ≠ q' →
        ¬ ∃ z : ℤ, z ≡ a q [ZMOD (q : ℤ)] ∧ z ≡ a q' [ZMOD (q' : ℤ)] :=
      fun q hq q' hq' hne =>
        hdisj q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          q' (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).1 hne
    have hhold := holder_rough_bound (x := x) (k := 200) (y := P) (R := R) (K_int := K_int)
      (Bset := Bset) (Q := cell er) (a := a)
      (by omega) (by norm_num) hP_ge1 hP_le_x hR_pos (by positivity)
      (fun b hb => (Finset.mem_filter.mp hb).2.1)
      (fun b hb => (Finset.mem_filter.mp hb).2.2.1)
      hcell_Q hcell_disj hinter
    have hmom_nn : 0 ≤ lcmMoment 200 x := Finset.sum_nonneg (fun _ _ => by positivity)
    have hlog2_ge1 : (1 : ℝ) ≤ (Nat.log 2 x : ℝ) := by
      have : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact_mod_cast this
    have h200 : (((200 : ℕ) : ℝ)) = (200 : ℝ) := by norm_num
    have h199 : (1 : ℝ) - ((200 : ℝ))⁻¹ = 199 / 200 := by norm_num
    rw [h200, h199] at hhold
    have hK_split : K_int ^ (199 / 200 : ℝ) =
        (2 * R) ^ (199 / 200 : ℝ) * (Nat.log 2 x : ℝ) ^ (199 / 200 : ℝ) * P ^ (-(199 / 200 : ℝ)) := by
      simp only [K_int]
      have h1 : (Nat.log 2 x : ℝ) * (2 * R / P) = (2 * R) * (Nat.log 2 x : ℝ) * P⁻¹ := by ring
      rw [h1, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
        rpow_neg hP_pos.le, inv_rpow hP_pos.le]
    have hB_split : ((Bset.card : ℝ) * lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) ≤
        (2 * R) ^ ((200 : ℝ)⁻¹) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := by
      calc ((Bset.card : ℝ) * lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)
          ≤ ((2 * R) * lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) :=
            rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hB_card hmom_nn) (by positivity)
        _ = (2 * R) ^ ((200 : ℝ)⁻¹) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) :=
            mul_rpow (by positivity) hmom_nn
    have h2R_comb : (2 * R) ^ (199 / 200 : ℝ) * (2 * R) ^ ((200 : ℝ)⁻¹) = 2 * R := by
      rw [← rpow_add (by positivity)]; norm_num
    have hlog_le : (Nat.log 2 x : ℝ) ^ (199 / 200 : ℝ) ≤ (Nat.log 2 x : ℝ) := by
      calc (Nat.log 2 x : ℝ) ^ (199 / 200 : ℝ) ≤ (Nat.log 2 x : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le hlog2_ge1 (by norm_num)
        _ = (Nat.log 2 x : ℝ) := rpow_one _
    calc ((cell er).card : ℝ)
        ≤ (x : ℝ) / R * K_int ^ (199 / 200 : ℝ) * ((Bset.card : ℝ) * lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := hhold
      _ ≤ (x : ℝ) / R * K_int ^ (199 / 200 : ℝ) *
            ((2 * R) ^ ((200 : ℝ)⁻¹) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hB_split (by positivity)
      _ = ((x : ℝ) / R * ((2 * R) ^ (199 / 200 : ℝ) * (2 * R) ^ ((200 : ℝ)⁻¹))) *
            (Nat.log 2 x : ℝ) ^ (199 / 200 : ℝ) * P ^ (-(199 / 200 : ℝ)) *
            (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := by rw [hK_split]; ring
      _ = 2 * (x : ℝ) * (Nat.log 2 x : ℝ) ^ (199 / 200 : ℝ) * P ^ (-(199 / 200 : ℝ)) *
            (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := by
          rw [h2R_comb]; field_simp
      _ ≤ 2 * (x : ℝ) * (Nat.log 2 x : ℝ) * P ^ (-(199 / 200 : ℝ)) *
            (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := by
          have hnn : 0 ≤ P ^ (-(199 / 200 : ℝ)) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) :=
            mul_nonneg (rpow_nonneg hP_pos.le _) (rpow_nonneg hmom_nn _)
          have := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 2 * (x : ℝ))
          have := mul_le_mul_of_nonneg_right this hnn
          linarith
  have hP_rpow : ∀ er ∈ idx, (2 ^ er.1 : ℝ) ^ (-(199 / 200 : ℝ)) ≤ 2 * exp (-(0.8955 : ℝ) * T) := by
    intro er her
    have hgt : y₄ / 2 < (2 ^ er.1 : ℝ) := (Finset.mem_filter.mp her).2.1
    have h1 : (2 ^ er.1 : ℝ) ^ (-(199 / 200 : ℝ)) ≤ (y₄ / 2) ^ (-(199 / 200 : ℝ)) :=
      rpow_le_rpow_of_nonpos (by positivity) hgt.le (by norm_num)
    have h2 : (y₄ / 2) ^ (-(199 / 200 : ℝ)) = y₄ ^ (-(199 / 200 : ℝ)) * (2 : ℝ) ^ (199 / 200 : ℝ) := by
      rw [div_rpow (by positivity) (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num), neg_neg]
    have h3 : (2 : ℝ) ^ (199 / 200 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (199 / 200 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have h4 : y₄ ^ (-(199 / 200 : ℝ)) = exp (-(0.8955 : ℝ) * T) := by
      simp only [y₄]; rw [← exp_mul]; congr 1; ring
    rw [h2, h4] at h1
    nlinarith [exp_pos (-(0.8955 : ℝ) * T)]
  have hidx_card : (idx.card : ℝ) ≤ (K : ℝ) ^ 2 := by
    have hnat : idx.card ≤ K * K := by
      calc idx.card ≤ ((Finset.range K) ×ˢ (Finset.range K)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = K * K := by simp
    have hcast : (idx.card : ℝ) ≤ ((K * K : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast; linarith [sq (K : ℝ)]
  have hpref_budget : 4 * (K : ℝ) ^ 2 * (Nat.log 2 x : ℝ) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) ≤
      exp (T / 10000) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    have hK24 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
    have hexp1 : (1 : ℝ) ≤ exp LL := one_le_exp hLL_pos.le
    have hmom_nn : 0 ≤ (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) :=
      rpow_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) _
    have h1 : 4 * (K : ℝ) ^ 2 * (Nat.log 2 x : ℝ) ≤
        1000 * (K : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp LL := by
      have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) := Nat.cast_nonneg _
      have h2 : 4 * (K : ℝ) ^ 2 ≤ 1000 * (K : ℝ) ^ 4 := by nlinarith
      have h3 : 4 * (K : ℝ) ^ 2 * (Nat.log 2 x : ℝ) ≤ 1000 * (K : ℝ) ^ 4 * (Nat.log 2 x : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hlog_nn
      exact h3.trans (le_mul_of_one_le_right (by positivity) hexp1)
    exact (mul_le_mul_of_nonneg_right h1 hmom_nn).trans hbud
  have hsum_card : (Q_large.card : ℝ) ≤ ∑ er ∈ idx, ((cell er).card : ℝ) := by
    have hnat : Q_large.card ≤ ∑ er ∈ idx, (cell er).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hscale_eq : scaleL x ^ (-(88 / 100 : ℝ)) = exp (-(88 / 100 : ℝ) * T) := by
    unfold scaleL; rw [← exp_mul]; congr 1; ring
  rw [hscale_eq]
  calc (Q_large.card : ℝ)
      ≤ ∑ er ∈ idx, ((cell er).card : ℝ) := hsum_card
    _ ≤ ∑ _er ∈ idx, (4 * (x : ℝ) * (Nat.log 2 x : ℝ) * exp (-(0.8955 : ℝ) * T) *
          (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)) := by
        refine Finset.sum_le_sum (fun er her => ?_)
        have h1 := hcell_bound er her
        have h2 := hP_rpow er her
        have hmom_nn : 0 ≤ (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) :=
          rpow_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) _
        have h3 : 2 * (x : ℝ) * (Nat.log 2 x : ℝ) * (2 ^ er.1 : ℝ) ^ (-(199 / 200 : ℝ)) ≤
            2 * (x : ℝ) * (Nat.log 2 x : ℝ) * (2 * exp (-(0.8955 : ℝ) * T)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 hmom_nn
        linarith
    _ = (idx.card : ℝ) * (4 * (x : ℝ) * (Nat.log 2 x : ℝ) * exp (-(0.8955 : ℝ) * T) *
          (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) ^ 2 * (4 * (x : ℝ) * (Nat.log 2 x : ℝ) * exp (-(0.8955 : ℝ) * T) *
          (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right hidx_card (mul_nonneg (by positivity)
          (rpow_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) _))
    _ = (x : ℝ) * (4 * (K : ℝ) ^ 2 * (Nat.log 2 x : ℝ) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)) *
          exp (-(0.8955 : ℝ) * T) := by ring
    _ ≤ (x : ℝ) * exp (T / 10000) * exp (-(0.8955 : ℝ) * T) := by
        have h1 := mul_le_mul_of_nonneg_left hpref_budget (by positivity : (0 : ℝ) ≤ (x : ℝ))
        exact mul_le_mul_of_nonneg_right h1 (exp_nonneg _)
    _ = (x : ℝ) * exp (T / 10000 + -(0.8955 : ℝ) * T) := by rw [mul_assoc, ← exp_add]
    _ ≤ (1 / 2 : ℝ) * (x : ℝ) * exp (-(88 / 100 : ℝ) * T) := by
        have h2le : (2 : ℝ) ≤ exp ((0.01 : ℝ) * T) := by
          have := Real.add_one_le_exp ((0.01 : ℝ) * T); linarith
        have hexp : 2 * exp (T / 10000 + -(0.8955 : ℝ) * T) ≤ exp (-(88 / 100 : ℝ) * T) := by
          calc 2 * exp (T / 10000 + -(0.8955 : ℝ) * T)
              ≤ exp ((0.01 : ℝ) * T) * exp (T / 10000 + -(0.8955 : ℝ) * T) :=
                mul_le_mul_of_nonneg_right h2le (exp_nonneg _)
            _ = exp ((0.01 : ℝ) * T + (T / 10000 + -(0.8955 : ℝ) * T)) := (exp_add _ _).symm
            _ ≤ exp (-(88 / 100 : ℝ) * T) := exp_le_exp.mpr (by linarith)
        nlinarith [show (0 : ℝ) ≤ (x : ℝ) by positivity]

private lemma level_holder_bound {x m : ℕ} {y_cut a_cut : ℝ}
    {lo_s a_s R_s : Fin m → ℝ} {Q : Finset ℕ} {a : ℕ → ℤ}
    (hG : GoodX x) (hm3 : m ≤ 3)
    (ha_cut1 : 1 / 5 ≤ a_cut) (ha_cut2 : a_cut ≤ 1)
    (hy_cut : y_cut = exp (a_cut * sqrt (log (x : ℝ) * log (log (x : ℝ)))))
    (hlo_ge : ∀ s : Fin m, y_cut ≤ lo_s s)
    (ha_s : ∀ s : Fin m, 1 / 5 ≤ a_s s ∧ a_s s ≤ 1)
    (hR_s : ∀ s : Fin m, 1 ≤ R_s s ∧ R_s s ≤ (x : ℝ))
    (hdisj_int : ∀ s t : Fin m, s ≠ t →
      ∀ p : ℝ, ¬ ((lo_s s < p ∧ p ≤ exp (a_s s * sqrt (log (x : ℝ) * log (log (x : ℝ))))) ∧
                  (lo_s t < p ∧ p ≤ exp (a_s t * sqrt (log (x : ℝ) * log (log (x : ℝ)))))))
    (hRB_ge2 : (2 : ℝ) ≤ ∏ s : Fin m, R_s s)
    (hQ : ∀ q ∈ Q, 0 < q ∧ q ≤ x ∧
      intervalPart y_cut (x : ℝ) q =
        ∏ s : Fin m, intervalPart (lo_s s) (exp (a_s s * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q ∧
      ∀ s : Fin m,
        R_s s ≤ (intervalPart (lo_s s) (exp (a_s s * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) ∧
        (intervalPart (lo_s s) (exp (a_s s * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) < 2 * R_s s)
    (hdisj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ¬ ∃ z : ℤ, z ≡ a q [ZMOD (q : ℤ)] ∧ z ≡ a q' [ZMOD (q' : ℤ)]) :
    (Q.card : ℝ) ≤ (x : ℝ) *
      exp (-((199 / 200 : ℝ) * a_cut +
        ∑ s : Fin m, (log (R_s s) / (2 * a_s s * log (x : ℝ)))) *
          sqrt (log (x : ℝ) * log (log (x : ℝ))) +
        sqrt (log (x : ℝ) * log (log (x : ℝ))) / 1000) := by
  classical
  have ⟨hL_pos, hLL_pos, hsqrtL, hsqrt_le_T, hT_le_L, _, _, _⟩ := goodX_facts hG
  have hbud := goodX_error_budget hG
  have hx100 : 100 ≤ x := hG.1
  set L : ℝ := log (x : ℝ)
  set LL : ℝ := log L
  set T : ℝ := sqrt (L * LL)
  have hT_pos : 0 < T := lt_of_lt_of_le (sqrt_pos.mpr hL_pos) hsqrt_le_T
  have hy_ge1 : 1 ≤ y_cut := by rw [hy_cut]; exact one_le_exp (by positivity)
  have hy_le_x : y_cut ≤ (x : ℝ) := by
    rw [hy_cut]
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    rw [← exp_log hx_pos]
    exact exp_le_exp.mpr (by nlinarith)
  let A : Fin m → Finset ℕ := fun s =>
    (intervalNums (lo_s s) (exp (a_s s * T)) x).filter
      (fun n : ℕ => R_s s ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R_s s)
  let Bset : Finset ℕ :=
    ((Fintype.piFinset A).image (fun f => ∏ s : Fin m, f s)).filter (fun b : ℕ => b ≤ x)
  set R_B : ℝ := ∏ s : Fin m, R_s s
  set E_B : ℝ := ∏ s : Fin m, exp (-(log (R_s s) / (2 * a_s s * L)) * T + T / 10000)
  have hE_eq : E_B = exp (-(∑ s : Fin m, log (R_s s) / (2 * a_s s * L)) * T + (m : ℝ) * (T / 10000)) := by
    simp only [E_B]
    rw [← exp_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
  have hA_card : ∀ s : Fin m, ((A s).card : ℝ) ≤
      2 * R_s s * exp (-(log (R_s s) / (2 * a_s s * L)) * T + T / 10000) := fun s =>
    card_intervalNums_dyadic hG (lo_s s) (a_s s) (R_s s) (ha_s s).1 (ha_s s).2 (hR_s s).1 (hR_s s).2
  have h2m_le : (2 : ℝ) ^ m ≤ 8 := by
    calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hm3
      _ = 8 := by norm_num
  have hB_card : (Bset.card : ℝ) ≤ 8 * R_B * E_B := by
    have hnat : Bset.card ≤ ∏ s : Fin m, (A s).card := by
      calc Bset.card ≤ ((Fintype.piFinset A).image (fun f => ∏ s : Fin m, f s)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ (Fintype.piFinset A).card := Finset.card_image_le
        _ = ∏ s : Fin m, (A s).card := Fintype.card_piFinset A
    have hcast : (Bset.card : ℝ) ≤ ∏ s : Fin m, ((A s).card : ℝ) := by
      exact_mod_cast hnat
    have hprod : ∏ s : Fin m, ((A s).card : ℝ) ≤ (2 : ℝ) ^ m * R_B * E_B := by
      calc ∏ s : Fin m, ((A s).card : ℝ)
          ≤ ∏ s : Fin m, (2 * R_s s * exp (-(log (R_s s) / (2 * a_s s * L)) * T + T / 10000)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun s _ => hA_card s)
        _ = (∏ _s : Fin m, (2 : ℝ)) * (∏ s : Fin m, R_s s) *
              (∏ s : Fin m, exp (-(log (R_s s) / (2 * a_s s * L)) * T + T / 10000)) := by
            simp only [Finset.prod_mul_distrib]
        _ = (2 : ℝ) ^ m * R_B * E_B := by simp [Finset.prod_const, R_B, E_B]
    have hRB_nn : 0 ≤ R_B := Finset.prod_nonneg (fun s _ => by linarith [(hR_s s).1])
    have hEB_nn : 0 ≤ E_B := Finset.prod_nonneg (fun _ _ => exp_nonneg _)
    calc (Bset.card : ℝ) ≤ (2 : ℝ) ^ m * R_B * E_B := hcast.trans hprod
      _ ≤ 8 * R_B * E_B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2m_le hRB_nn) hEB_nn
  have hB_R : ∀ b ∈ Bset, R_B ≤ (b : ℝ) := by
    intro b hb
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hb).1 with ⟨f, hf, rfl⟩
    rw [Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun s _ => by linarith [(hR_s s).1]) (fun s _ => ?_)
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf s)).2.1
  have hB_gt1 : ∀ b ∈ Bset, 1 < b := by
    intro b hb
    have : (2 : ℝ) ≤ (b : ℝ) := hRB_ge2.trans (hB_R b hb)
    have : 2 ≤ b := by exact_mod_cast this
    omega
  set K_int : ℝ := (Nat.log 2 x : ℝ) * exp LL * (8 * R_B / y_cut) * E_B
  have hinter : ∀ C : Finset ℕ, C ⊆ Bset → (∀ b₁ ∈ C, ∀ b₂ ∈ C, 1 < Nat.gcd b₁ b₂) →
      (C.card : ℝ) ≤ K_int := by
    intro C hCB hgcd
    by_cases hCe : C = ∅
    · rw [hCe, Finset.card_empty, Nat.cast_zero]
      have hRB_nn : 0 ≤ R_B := Finset.prod_nonneg (fun s _ => by linarith [(hR_s s).1])
      have hEB_nn : 0 ≤ E_B := Finset.prod_nonneg (fun _ _ => exp_nonneg _)
      positivity
    · rcases Finset.nonempty_iff_ne_empty.mpr hCe with ⟨b₀, hb₀⟩
      have hb₀_B := hCB hb₀
      have hb₀_le_x : b₀ ≤ x := (Finset.mem_filter.mp hb₀_B).2
      have hb₀_pos : 0 < b₀ := by have := hB_gt1 b₀ hb₀_B; omega
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hb₀_B).1 with ⟨f₀, hf₀, hb₀_eq⟩
      have hC_cov : C ⊆ b₀.primeFactors.biUnion (fun p => C.filter (fun b => p ∣ b)) := by
        intro b hb
        have hg := hgcd b₀ hb₀ b hb
        rcases Nat.exists_prime_and_dvd (by omega : Nat.gcd b₀ b ≠ 1) with ⟨p, hp_pr, hp_g⟩
        exact Finset.mem_biUnion.mpr ⟨p,
          Nat.mem_primeFactors.mpr ⟨hp_pr, hp_g.trans (Nat.gcd_dvd_left b₀ b), hb₀_pos.ne'⟩,
          Finset.mem_filter.mpr ⟨hb, hp_g.trans (Nat.gcd_dvd_right b₀ b)⟩⟩
      have hper_p : ∀ p ∈ b₀.primeFactors,
          ((C.filter (fun b => p ∣ b)).card : ℝ) ≤ exp LL * (8 * R_B / y_cut) * E_B := by
        intro p hp
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd_prod : p ∣ ∏ s : Fin m, f₀ s := hb₀_eq ▸ Nat.dvd_of_mem_primeFactors hp
        rcases (hp_pr.prime.dvd_finsetProd_iff _).mp hp_dvd_prod with ⟨t, _, hpt⟩
        have hf0t := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf₀ t)
        have hf0t_i := Finset.mem_filter.mp hf0t.1
        have hf0t_pos : 0 < f₀ t := (Finset.mem_Icc.mp hf0t_i.1).1
        have hp_int_t : lo_s t < (p : ℝ) ∧ (p : ℝ) ≤ exp (a_s t * T) :=
          hf0t_i.2 p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpt, hf0t_pos.ne'⟩)
        have hp_gt_y : y_cut < (p : ℝ) := lt_of_le_of_lt (hlo_ge t) hp_int_t.1
        let A' : Fin m → Finset ℕ := fun s => if s = t then (A s).filter (fun n => p ∣ n) else A s
        have hsub : C.filter (fun b => p ∣ b) ⊆ (Fintype.piFinset A').image (fun f => ∏ s : Fin m, f s) := by
          intro b hb
          have hbf := Finset.mem_filter.mp hb
          rcases Finset.mem_image.mp (Finset.mem_filter.mp (hCB hbf.1)).1 with ⟨f, hf, rfl⟩
          have hp_dvd_f : p ∣ ∏ s : Fin m, f s := hbf.2
          rcases (hp_pr.prime.dvd_finsetProd_iff _).mp hp_dvd_f with ⟨t', _, hpt'⟩
          have ht'_eq : t' = t := by
            by_contra hne
            have hft' := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf t')
            have hft'_i := Finset.mem_filter.mp hft'.1
            have hft'_pos : 0 < f t' := (Finset.mem_Icc.mp hft'_i.1).1
            have hp_int_t' := hft'_i.2 p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpt', hft'_pos.ne'⟩)
            exact hdisj_int t' t hne (p : ℝ) ⟨hp_int_t', hp_int_t⟩
          subst ht'_eq
          refine Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr (fun s => ?_), rfl⟩
          simp only [A']
          split_ifs with hst
          · subst hst; exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hf s, hpt'⟩
          · exact Fintype.mem_piFinset.mp hf s
        have hnat : (C.filter (fun b => p ∣ b)).card ≤ ∏ s : Fin m, (A' s).card := by
          calc (C.filter (fun b => p ∣ b)).card
              ≤ ((Fintype.piFinset A').image (fun f => ∏ s : Fin m, f s)).card := Finset.card_le_card hsub
            _ ≤ (Fintype.piFinset A').card := Finset.card_image_le
            _ = ∏ s : Fin m, (A' s).card := Fintype.card_piFinset A'
        have hcast : ((C.filter (fun b => p ∣ b)).card : ℝ) ≤ ∏ s : Fin m, ((A' s).card : ℝ) := by
          exact_mod_cast hnat
        have hA'_t : ((A' t).card : ℝ) ≤ (2 * R_s t / (p : ℝ)) *
            exp (-(log (R_s t) / (2 * a_s t * L)) * T + T / 10000 + LL) := by
          simp only [A', ↓reduceIte, A]
          have hfilt_eq : ((intervalNums (lo_s t) (exp (a_s t * T)) x).filter
              (fun n : ℕ => R_s t ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R_s t)).filter (fun n : ℕ => p ∣ n) =
              (intervalNums (lo_s t) (exp (a_s t * T)) x).filter
                (fun n : ℕ => R_s t ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R_s t ∧ p ∣ n) := by
            ext n; simp [and_assoc]
          rw [hfilt_eq]
          exact card_intervalNums_dyadic_div_prime hG (lo_s t) (a_s t) (R_s t)
            (ha_s t).1 (ha_s t).2 (hR_s t).1 (hR_s t).2 hp_pr hp_int_t.2
        have hprod_bound : ∏ s : Fin m, ((A' s).card : ℝ) ≤
            (exp LL / (p : ℝ)) * ((2 : ℝ) ^ m * R_B * E_B) := by
          have hsplit : ∏ s : Fin m, ((A' s).card : ℝ) ≤
              ∏ s : Fin m, ((if s = t then exp LL / (p : ℝ) else 1) *
                (2 * R_s s * exp (-(log (R_s s) / (2 * a_s s * L)) * T + T / 10000))) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun s _ => ?_)
            split_ifs with hst
            · subst hst
              rw [exp_add] at hA'_t
              calc ((A' s).card : ℝ)
                  ≤ (2 * R_s s / (p : ℝ)) *
                      (exp (-(log (R_s s) / (2 * a_s s * L)) * T + T / 10000) * exp LL) := hA'_t
                _ = (exp LL / (p : ℝ)) *
                      (2 * R_s s * exp (-(log (R_s s) / (2 * a_s s * L)) * T + T / 10000)) := by ring
            · simp only [A', hst, ↓reduceIte, one_mul]
              exact hA_card s
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ t] at hsplit
          simp only [Finset.mem_univ, ↓reduceIte] at hsplit
          have hrest : ∏ s : Fin m, (2 * R_s s * exp (-(log (R_s s) / (2 * a_s s * L)) * T + T / 10000)) =
              (2 : ℝ) ^ m * R_B * E_B := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, R_B, E_B]
          rwa [hrest] at hsplit
        have hRB_nn : 0 ≤ R_B := Finset.prod_nonneg (fun s _ => by linarith [(hR_s s).1])
        have hEB_nn : 0 ≤ E_B := Finset.prod_nonneg (fun _ _ => exp_nonneg _)
        have hinv_le : (1 : ℝ) / (p : ℝ) ≤ 1 / y_cut :=
          one_div_le_one_div_of_le (by linarith) hp_gt_y.le
        calc ((C.filter (fun b => p ∣ b)).card : ℝ)
            ≤ (exp LL / (p : ℝ)) * ((2 : ℝ) ^ m * R_B * E_B) := hcast.trans hprod_bound
          _ ≤ (exp LL / (p : ℝ)) * (8 * R_B * E_B) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2m_le hRB_nn) hEB_nn) (by positivity)
          _ = exp LL * (8 * R_B * (1 / (p : ℝ))) * E_B := by ring
          _ ≤ exp LL * (8 * R_B * (1 / y_cut)) * E_B := by
              have : 8 * R_B * (1 / (p : ℝ)) ≤ 8 * R_B * (1 / y_cut) :=
                mul_le_mul_of_nonneg_left hinv_le (by positivity)
              have := mul_le_mul_of_nonneg_left this (exp_nonneg LL)
              exact mul_le_mul_of_nonneg_right this hEB_nn
          _ = exp LL * (8 * R_B / y_cut) * E_B := by ring
      have hsum_le : (C.card : ℝ) ≤ ∑ p ∈ b₀.primeFactors, ((C.filter (fun b => p ∣ b)).card : ℝ) := by
        have hnat : C.card ≤ ∑ p ∈ b₀.primeFactors, (C.filter (fun b => p ∣ b)).card :=
          (Finset.card_le_card hC_cov).trans Finset.card_biUnion_le
        exact_mod_cast hnat
      have hRB_nn : 0 ≤ R_B := Finset.prod_nonneg (fun s _ => by linarith [(hR_s s).1])
      have hEB_nn : 0 ≤ E_B := Finset.prod_nonneg (fun _ _ => exp_nonneg _)
      calc (C.card : ℝ)
          ≤ ∑ p ∈ b₀.primeFactors, ((C.filter (fun b => p ∣ b)).card : ℝ) := hsum_le
        _ ≤ ∑ _p ∈ b₀.primeFactors, (exp LL * (8 * R_B / y_cut) * E_B) := Finset.sum_le_sum hper_p
        _ = (b₀.primeFactors.card : ℝ) * (exp LL * (8 * R_B / y_cut) * E_B) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.log 2 x : ℝ) * (exp LL * (8 * R_B / y_cut) * E_B) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_primeFactors_le_log2 hb₀_pos hb₀_le_x))
              (by positivity)
        _ = K_int := by simp only [K_int]; ring
  have hQ_mem : ∀ q ∈ Q, 0 < q ∧ q ≤ x ∧ intervalPart y_cut (x : ℝ) q ∈ Bset := by
    intro q hq
    have ⟨hq_pos, hq_le, hprod_eq, hbounds⟩ := hQ q hq
    refine ⟨hq_pos, hq_le, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨fun s => intervalPart (lo_s s) (exp (a_s s * T)) q, Fintype.mem_piFinset.mpr (fun s => ?_),
        hprod_eq.symm⟩, (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hq_le⟩⟩
    have hp_pos := intervalPart_pos (lo_s s) (exp (a_s s * T)) q
    have hp_le : intervalPart (lo_s s) (exp (a_s s * T)) q ≤ x :=
      (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hq_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pos, hp_le⟩,
      fun p hp => intervalPart_primeFactors_mem hp⟩, hbounds s⟩
  have hRB_pos : 0 < R_B := by linarith
  have hEB_pos : 0 < E_B := Finset.prod_pos (fun _ _ => exp_pos _)
  have hK_nn : 0 ≤ K_int := by positivity
  have hhold := holder_rough_bound (x := x) (k := 200) (y := y_cut) (R := R_B) (K_int := K_int)
    (Bset := Bset) (Q := Q) (a := a)
    (by omega) (by norm_num) hy_ge1 hy_le_x hRB_pos hK_nn hB_gt1 hB_R hQ_mem hdisj hinter
  have h200 : (((200 : ℕ) : ℝ)) = (200 : ℝ) := by norm_num
  have h199 : (1 : ℝ) - ((200 : ℝ))⁻¹ = 199 / 200 := by norm_num
  rw [h200, h199] at hhold
  have hmom_nn : 0 ≤ lcmMoment 200 x := Finset.sum_nonneg (fun _ _ => by positivity)
  have hK_split : K_int ^ (199 / 200 : ℝ) =
      (8 * R_B * E_B) ^ (199 / 200 : ℝ) * ((Nat.log 2 x : ℝ) * exp LL) ^ (199 / 200 : ℝ) *
        y_cut ^ (-(199 / 200 : ℝ)) := by
    have h1 : K_int = (8 * R_B * E_B) * ((Nat.log 2 x : ℝ) * exp LL) * y_cut⁻¹ := by
      simp only [K_int]; ring
    rw [h1, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
      rpow_neg (by linarith), inv_rpow (by linarith)]
  have hB_split : ((Bset.card : ℝ) * lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) ≤
      (8 * R_B * E_B) ^ ((200 : ℝ)⁻¹) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := by
    calc ((Bset.card : ℝ) * lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)
        ≤ ((8 * R_B * E_B) * lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) :=
          rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hB_card hmom_nn) (by positivity)
      _ = (8 * R_B * E_B) ^ ((200 : ℝ)⁻¹) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) :=
          mul_rpow (by positivity) hmom_nn
  have h8RB_comb : (8 * R_B * E_B) ^ (199 / 200 : ℝ) * (8 * R_B * E_B) ^ ((200 : ℝ)⁻¹) = 8 * R_B * E_B := by
    rw [← rpow_add (by positivity)]; norm_num
  have hlog2_ge1 : (1 : ℝ) ≤ (Nat.log 2 x : ℝ) * exp LL := by
    have h1 : (1 : ℝ) ≤ (Nat.log 2 x : ℝ) := by
      have : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ exp LL := one_le_exp hLL_pos.le
    nlinarith
  have hlog_le : ((Nat.log 2 x : ℝ) * exp LL) ^ (199 / 200 : ℝ) ≤ (Nat.log 2 x : ℝ) * exp LL := by
    calc ((Nat.log 2 x : ℝ) * exp LL) ^ (199 / 200 : ℝ)
        ≤ ((Nat.log 2 x : ℝ) * exp LL) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hlog2_ge1 (by norm_num)
      _ = (Nat.log 2 x : ℝ) * exp LL := rpow_one _
  have hpref_budget : 8 * ((Nat.log 2 x : ℝ) * exp LL) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) ≤
      exp (T / 10000) := by
    have hK1 : (1 : ℝ) ≤ ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ Nat.log 2 x + 1 by omega))
    have h1 : 8 * ((Nat.log 2 x : ℝ) * exp LL) ≤
        1000 * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp LL := by
      nlinarith [show (0 : ℝ) ≤ (Nat.log 2 x : ℝ) * exp LL by positivity]
    exact (mul_le_mul_of_nonneg_right h1 (rpow_nonneg hmom_nn _)).trans hbud
  have hy_rpow : y_cut ^ (-(199 / 200 : ℝ)) = exp (-((199 / 200 : ℝ) * a_cut) * T) := by
    rw [hy_cut, ← exp_mul]; congr 1; ring
  calc (Q.card : ℝ)
      ≤ (x : ℝ) / R_B * K_int ^ (199 / 200 : ℝ) * ((Bset.card : ℝ) * lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := hhold
    _ ≤ (x : ℝ) / R_B * K_int ^ (199 / 200 : ℝ) *
          ((8 * R_B * E_B) ^ ((200 : ℝ)⁻¹) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hB_split (by positivity)
    _ = ((x : ℝ) / R_B * ((8 * R_B * E_B) ^ (199 / 200 : ℝ) * (8 * R_B * E_B) ^ ((200 : ℝ)⁻¹))) *
          ((Nat.log 2 x : ℝ) * exp LL) ^ (199 / 200 : ℝ) * y_cut ^ (-(199 / 200 : ℝ)) *
          (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := by rw [hK_split]; ring
    _ = (x : ℝ) * (8 * ((Nat.log 2 x : ℝ) * exp LL) ^ (199 / 200 : ℝ) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)) *
          (E_B * y_cut ^ (-(199 / 200 : ℝ))) := by
        rw [h8RB_comb]; field_simp
    _ ≤ (x : ℝ) * (8 * ((Nat.log 2 x : ℝ) * exp LL) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹)) *
          (E_B * y_cut ^ (-(199 / 200 : ℝ))) := by
        have h1 : 8 * ((Nat.log 2 x : ℝ) * exp LL) ^ (199 / 200 : ℝ) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) ≤
            8 * ((Nat.log 2 x : ℝ) * exp LL) * (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) (rpow_nonneg hmom_nn _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    _ ≤ (x : ℝ) * exp (T / 10000) * (E_B * y_cut ^ (-(199 / 200 : ℝ))) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref_budget (by positivity)) (by positivity)
    _ = (x : ℝ) * exp (T / 10000 +
          (-(∑ s : Fin m, log (R_s s) / (2 * a_s s * L)) * T + (m : ℝ) * (T / 10000)) +
          (-((199 / 200 : ℝ) * a_cut) * T)) := by
        rw [hE_eq, hy_rpow, mul_assoc, ← exp_add, ← exp_add, ← add_assoc]
    _ ≤ (x : ℝ) * exp (-((199 / 200 : ℝ) * a_cut +
          ∑ s : Fin m, (log (R_s s) / (2 * a_s s * L))) * T + T / 1000) := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        have hmR : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
        nlinarith only [hmR, hT_pos]

private lemma four_level_cell_bound {x e₁ e₂ e₃ e₄ : ℕ} {Q : Finset ℕ} {a : ℕ → ℤ}
    (hG : GoodX x)
    (he₁ : e₁ ≤ Nat.log 2 x) (he₂ : e₂ ≤ Nat.log 2 x) (he₃ : e₃ ≤ Nat.log 2 x) (he₄ : e₄ ≤ Nat.log 2 x)
    (hQ : ∀ q ∈ Q, x / 2 < q ∧ q ≤ x ∧
      (∀ p ∈ q.primeFactors, (p : ℝ) ≤ exp ((9 / 10 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))) ∧
      (2 ^ e₁ : ℝ) ≤ (intervalPart 0 (exp ((1 / 4 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) ∧
      (intervalPart 0 (exp ((1 / 4 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) < 2 * (2 ^ e₁ : ℝ) ∧
      (2 ^ e₂ : ℝ) ≤ (intervalPart (exp ((1 / 4 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ)))))
        (exp ((1 / 2 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) ∧
      (intervalPart (exp ((1 / 4 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ)))))
        (exp ((1 / 2 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) < 2 * (2 ^ e₂ : ℝ) ∧
      (2 ^ e₃ : ℝ) ≤ (intervalPart (exp ((1 / 2 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ)))))
        (exp ((3 / 4 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) ∧
      (intervalPart (exp ((1 / 2 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ)))))
        (exp ((3 / 4 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) < 2 * (2 ^ e₃ : ℝ) ∧
      (2 ^ e₄ : ℝ) ≤ (intervalPart (exp ((3 / 4 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ)))))
        (exp ((9 / 10 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) ∧
      (intervalPart (exp ((3 / 4 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ)))))
        (exp ((9 / 10 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))) q : ℝ) < 2 * (2 ^ e₄ : ℝ))
    (hdisj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ¬ ∃ z : ℤ, z ≡ a q [ZMOD (q : ℤ)] ∧ z ≡ a q' [ZMOD (q' : ℤ)]) :
    (Q.card : ℝ) ≤ (x : ℝ) * exp (-(0.885 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ)))) := by
  by_cases hQe : Q = ∅
  · rw [hQe, Finset.card_empty, Nat.cast_zero]; positivity
  rcases Finset.nonempty_iff_ne_empty.mpr hQe with ⟨q₀, hq₀⟩
  have ⟨hL_pos, hLL_pos, hsqrtL, hsqrt_le_T, hT_le_L, _, _, _⟩ := goodX_facts hG
  have hx100 : 100 ≤ x := hG.1
  have hLL16 : (10 : ℝ) ^ 16 ≤ log (log (x : ℝ)) := hG.2.1
  have hL_ge : (10 : ℝ) ^ 12 * log (log (x : ℝ)) ^ 6 ≤ log (x : ℝ) := hG.2.2.1
  set L : ℝ := log (x : ℝ)
  set LL : ℝ := log L
  set T : ℝ := sqrt (L * LL)
  set y₁ : ℝ := exp ((1 / 4 : ℝ) * T)
  set y₂ : ℝ := exp ((1 / 2 : ℝ) * T)
  set y₃ : ℝ := exp ((3 / 4 : ℝ) * T)
  set y₄ : ℝ := exp ((9 / 10 : ℝ) * T)
  set R₁ : ℝ := (2 ^ e₁ : ℝ)
  set R₂ : ℝ := (2 ^ e₂ : ℝ)
  set R₃ : ℝ := (2 ^ e₃ : ℝ)
  set R₄ : ℝ := (2 ^ e₄ : ℝ)
  set θ₁ : ℝ := log R₁ / L
  set θ₂ : ℝ := log R₂ / L
  set θ₃ : ℝ := log R₃ / L
  set θ₄ : ℝ := log R₄ / L
  have hT_pos : 0 < T := lt_of_lt_of_le (sqrt_pos.mpr hL_pos) hsqrt_le_T
  have hT_big : (10 : ℝ) ^ 6 ≤ T := by
    have : (1 : ℝ) ≤ LL ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hy01 : (0 : ℝ) ≤ y₁ := exp_nonneg _
  have hy12 : y₁ ≤ y₂ := exp_le_exp.mpr (by linarith)
  have hy23 : y₂ ≤ y₃ := exp_le_exp.mpr (by linarith)
  have hy34 : y₃ ≤ y₄ := exp_le_exp.mpr (by linarith)
  have hy4x : y₄ ≤ (x : ℝ) := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    rw [← exp_log hx_pos]
    exact exp_le_exp.mpr (by nlinarith)
  have hR1_bounds : 1 ≤ R₁ ∧ R₁ ≤ (x : ℝ) :=
    ⟨by simp only [R₁]; exact_mod_cast Nat.one_le_pow e₁ 2 (by norm_num),
     by simp only [R₁]; exact_mod_cast (Nat.pow_le_pow_right (by norm_num) he₁).trans (Nat.pow_log_le_self 2 (by omega))⟩
  have hR2_bounds : 1 ≤ R₂ ∧ R₂ ≤ (x : ℝ) :=
    ⟨by simp only [R₂]; exact_mod_cast Nat.one_le_pow e₂ 2 (by norm_num),
     by simp only [R₂]; exact_mod_cast (Nat.pow_le_pow_right (by norm_num) he₂).trans (Nat.pow_log_le_self 2 (by omega))⟩
  have hR3_bounds : 1 ≤ R₃ ∧ R₃ ≤ (x : ℝ) :=
    ⟨by simp only [R₃]; exact_mod_cast Nat.one_le_pow e₃ 2 (by norm_num),
     by simp only [R₃]; exact_mod_cast (Nat.pow_le_pow_right (by norm_num) he₃).trans (Nat.pow_log_le_self 2 (by omega))⟩
  have hR4_bounds : 1 ≤ R₄ ∧ R₄ ≤ (x : ℝ) :=
    ⟨by simp only [R₄]; exact_mod_cast Nat.one_le_pow e₄ 2 (by norm_num),
     by simp only [R₄]; exact_mod_cast (Nat.pow_le_pow_right (by norm_num) he₄).trans (Nat.pow_log_le_self 2 (by omega))⟩
  have hfac_eq : ∀ q ∈ Q,
      intervalPart 0 y₁ q * intervalPart y₁ y₂ q * intervalPart y₂ y₃ q * intervalPart y₃ y₄ q = q := by
    intro q hq
    have hq_info := hQ q hq
    have hq_pos : 0 < q := by omega
    rw [intervalPart_mul_eq hy01 hy12, intervalPart_mul_eq (hy01.trans hy12) hy23,
      intervalPart_mul_eq ((hy01.trans hy12).trans hy23) hy34]
    exact intervalPart_eq_self hq_pos.ne' hq_info.2.2.1
  have htail_eq1 : ∀ q ∈ Q,
      intervalPart y₁ (x : ℝ) q = intervalPart y₁ y₂ q * intervalPart y₂ y₃ q * intervalPart y₃ y₄ q := by
    intro q hq
    have hq_info := hQ q hq
    have h4x_one : intervalPart y₄ (x : ℝ) q = 1 :=
      intervalPart_eq_one_of_forall (fun p hp h => by linarith [hq_info.2.2.1 p hp, h.1])
    calc intervalPart y₁ (x : ℝ) q
        = intervalPart y₁ y₄ q * intervalPart y₄ (x : ℝ) q :=
          (intervalPart_mul_eq (hy12.trans (hy23.trans hy34)) hy4x q).symm
      _ = intervalPart y₁ y₄ q := by rw [h4x_one, mul_one]
      _ = intervalPart y₁ y₃ q * intervalPart y₃ y₄ q := (intervalPart_mul_eq (hy12.trans hy23) hy34 q).symm
      _ = intervalPart y₁ y₂ q * intervalPart y₂ y₃ q * intervalPart y₃ y₄ q := by
          rw [← intervalPart_mul_eq hy12 hy23 q]
  have htail_eq2 : ∀ q ∈ Q,
      intervalPart y₂ (x : ℝ) q = intervalPart y₂ y₃ q * intervalPart y₃ y₄ q := by
    intro q hq
    have hq_info := hQ q hq
    have h4x_one : intervalPart y₄ (x : ℝ) q = 1 :=
      intervalPart_eq_one_of_forall (fun p hp h => by linarith [hq_info.2.2.1 p hp, h.1])
    calc intervalPart y₂ (x : ℝ) q
        = intervalPart y₂ y₄ q * intervalPart y₄ (x : ℝ) q :=
          (intervalPart_mul_eq (hy23.trans hy34) hy4x q).symm
      _ = intervalPart y₂ y₄ q := by rw [h4x_one, mul_one]
      _ = intervalPart y₂ y₃ q * intervalPart y₃ y₄ q := (intervalPart_mul_eq hy23 hy34 q).symm
  have htail_eq3 : ∀ q ∈ Q, intervalPart y₃ (x : ℝ) q = intervalPart y₃ y₄ q := by
    intro q hq
    have hq_info := hQ q hq
    have h4x_one : intervalPart y₄ (x : ℝ) q = 1 :=
      intervalPart_eq_one_of_forall (fun p hp h => by linarith [hq_info.2.2.1 p hp, h.1])
    calc intervalPart y₃ (x : ℝ) q
        = intervalPart y₃ y₄ q * intervalPart y₄ (x : ℝ) q := (intervalPart_mul_eq hy34 hy4x q).symm
      _ = intervalPart y₃ y₄ q := by rw [h4x_one, mul_one]
  -- Product of R_i compared to x
  have hRprod_le : R₁ * R₂ * R₃ * R₄ ≤ (x : ℝ) := by
    have h0 := hQ q₀ hq₀
    have h1 := hfac_eq q₀ hq₀
    have hq0_le : (q₀ : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr h0.2.1
    have hq0_eq : (q₀ : ℝ) = (intervalPart 0 y₁ q₀ : ℝ) * (intervalPart y₁ y₂ q₀ : ℝ) *
        (intervalPart y₂ y₃ q₀ : ℝ) * (intervalPart y₃ y₄ q₀ : ℝ) := by exact_mod_cast h1.symm
    have hm1 : R₁ * R₂ ≤ (intervalPart 0 y₁ q₀ : ℝ) * (intervalPart y₁ y₂ q₀ : ℝ) :=
      mul_le_mul h0.2.2.2.1 h0.2.2.2.2.2.1 (by positivity) (by positivity)
    have hm2 : R₁ * R₂ * R₃ ≤ (intervalPart 0 y₁ q₀ : ℝ) * (intervalPart y₁ y₂ q₀ : ℝ) *
        (intervalPart y₂ y₃ q₀ : ℝ) :=
      mul_le_mul hm1 h0.2.2.2.2.2.2.2.1 (by positivity) (by positivity)
    have hm3 : R₁ * R₂ * R₃ * R₄ ≤ (intervalPart 0 y₁ q₀ : ℝ) * (intervalPart y₁ y₂ q₀ : ℝ) *
        (intervalPart y₂ y₃ q₀ : ℝ) * (intervalPart y₃ y₄ q₀ : ℝ) :=
      mul_le_mul hm2 h0.2.2.2.2.2.2.2.2.2.1 (by positivity) (by positivity)
    linarith
  have htheta_sum : 0.9999 ≤ θ₁ + θ₂ + θ₃ + θ₄ := by
    have h0 := hQ q₀ hq₀
    have h1 := hfac_eq q₀ hq₀
    have hq0_gt : (x : ℝ) / 2 < (q₀ : ℝ) := by
      have : x < 2 * q₀ := by omega
      have : (x : ℝ) < 2 * (q₀ : ℝ) := by exact_mod_cast this
      linarith
    have hq0_eq : (q₀ : ℝ) = (intervalPart 0 y₁ q₀ : ℝ) * (intervalPart y₁ y₂ q₀ : ℝ) *
        (intervalPart y₂ y₃ q₀ : ℝ) * (intervalPart y₃ y₄ q₀ : ℝ) := by exact_mod_cast h1.symm
    have hlt1 : (intervalPart 0 y₁ q₀ : ℝ) * (intervalPart y₁ y₂ q₀ : ℝ) < (2 * R₁) * (2 * R₂) :=
      mul_lt_mul'' h0.2.2.2.2.1 h0.2.2.2.2.2.2.1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hlt2 : (intervalPart 0 y₁ q₀ : ℝ) * (intervalPart y₁ y₂ q₀ : ℝ) * (intervalPart y₂ y₃ q₀ : ℝ) <
        (2 * R₁) * (2 * R₂) * (2 * R₃) :=
      mul_lt_mul'' hlt1 h0.2.2.2.2.2.2.2.2.1 (by positivity) (Nat.cast_nonneg _)
    have hlt3 : (q₀ : ℝ) < 16 * (R₁ * R₂ * R₃ * R₄) := by
      have := mul_lt_mul'' hlt2 h0.2.2.2.2.2.2.2.2.2.2 (by positivity) (Nat.cast_nonneg _)
      linarith
    have hprod_gt : (x : ℝ) / 32 < R₁ * R₂ * R₃ * R₄ := by linarith
    have hlg := log_le_log (by positivity : (0 : ℝ) < (x : ℝ) / 32) hprod_gt.le
    rw [log_div (by exact_mod_cast (by omega : x ≠ 0)) (by norm_num),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)] at hlg
    have hlog32 : log 32 ≤ 32 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)]
    have hL_big : (10 : ℝ) ^ 12 ≤ L := by
      have hpow : (1 : ℝ) ≤ LL ^ 6 := one_le_pow₀ (by linarith only [hLL16])
      nlinarith only [hL_ge, hpow]
    have hdiv : (L - log 32) / L ≤ θ₁ + θ₂ + θ₃ + θ₄ := by
      simp only [θ₁, θ₂, θ₃, θ₄]
      rw [← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hlg hL_pos.le
    have h32L : 0.9999 ≤ (L - log 32) / L := by
      rw [le_div_iff₀ hL_pos]; linarith only [hlog32, hL_big]
    linarith only [hdiv, h32L]
  -- Bound 0: pure Rankin product
  have hB0 : (Q.card : ℝ) ≤ (x : ℝ) * exp (-(2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + T / 1000) := by
    let A₁ := (intervalNums 0 y₁ x).filter (fun n : ℕ => R₁ ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R₁)
    let A₂ := (intervalNums y₁ y₂ x).filter (fun n : ℕ => R₂ ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R₂)
    let A₃ := (intervalNums y₂ y₃ x).filter (fun n : ℕ => R₃ ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R₃)
    let A₄ := (intervalNums y₃ y₄ x).filter (fun n : ℕ => R₄ ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R₄)
    let φ : ℕ → ℕ × ℕ × ℕ × ℕ := fun q =>
      (intervalPart 0 y₁ q, intervalPart y₁ y₂ q, intervalPart y₂ y₃ q, intervalPart y₃ y₄ q)
    have hφ_inj : Set.InjOn φ (Q : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun p => p.2.1) heq
      have h3 := congrArg (fun p => p.2.2.1) heq
      have h4 := congrArg (fun p => p.2.2.2) heq
      dsimp only [φ] at h1 h2 h3 h4
      rw [← hfac_eq q₁ hq₁, ← hfac_eq q₂ hq₂, h1, h2, h3, h4]
    have hφ_sub : Q.image φ ⊆ A₁ ×ˢ (A₂ ×ˢ (A₃ ×ˢ A₄)) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨q, hq, rfl⟩
      have hqi := hQ q hq
      have hq_pos : 0 < q := by omega
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨intervalPart_pos _ _ q,
          (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hqi.2.1⟩,
          fun _ hp => intervalPart_primeFactors_mem hp⟩, hqi.2.2.2.1, hqi.2.2.2.2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨intervalPart_pos _ _ q,
          (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hqi.2.1⟩,
          fun _ hp => intervalPart_primeFactors_mem hp⟩, hqi.2.2.2.2.2.1, hqi.2.2.2.2.2.2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨intervalPart_pos _ _ q,
          (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hqi.2.1⟩,
          fun _ hp => intervalPart_primeFactors_mem hp⟩, hqi.2.2.2.2.2.2.2.1, hqi.2.2.2.2.2.2.2.2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨intervalPart_pos _ _ q,
          (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hqi.2.1⟩,
          fun _ hp => intervalPart_primeFactors_mem hp⟩, hqi.2.2.2.2.2.2.2.2.2.1, hqi.2.2.2.2.2.2.2.2.2.2⟩
    have hcard_prod : (Q.card : ℝ) ≤ (A₁.card : ℝ) * (A₂.card : ℝ) * (A₃.card : ℝ) * (A₄.card : ℝ) := by
      have hnat : Q.card ≤ A₁.card * (A₂.card * (A₃.card * A₄.card)) := by
        calc Q.card = (Q.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
          _ ≤ (A₁ ×ˢ (A₂ ×ˢ (A₃ ×ˢ A₄))).card := Finset.card_le_card hφ_sub
          _ = A₁.card * (A₂.card * (A₃.card * A₄.card)) := by simp [Finset.card_product]
      have hcast : (Q.card : ℝ) ≤ ((A₁.card * (A₂.card * (A₃.card * A₄.card)) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast; linarith
    have hA1 := card_intervalNums_dyadic hG 0 (1 / 4) R₁ (by norm_num) (by norm_num) hR1_bounds.1 hR1_bounds.2
    have hA2 := card_intervalNums_dyadic hG y₁ (1 / 2) R₂ (by norm_num) (by norm_num) hR2_bounds.1 hR2_bounds.2
    have hA3 := card_intervalNums_dyadic hG y₂ (3 / 4) R₃ (by norm_num) (by norm_num) hR3_bounds.1 hR3_bounds.2
    have hA4 := card_intervalNums_dyadic hG y₃ (9 / 10) R₄ (by norm_num) (by norm_num) hR4_bounds.1 hR4_bounds.2
    have h12 := mul_le_mul hA1 hA2 (Nat.cast_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 hA3 (Nat.cast_nonneg _) (by positivity)
    have h1234 := mul_le_mul h123 hA4 (Nat.cast_nonneg _) (by positivity)
    have h16le : (16 : ℝ) ≤ exp (T / 10000) := by
      have := Real.add_one_le_exp (T / 10000); linarith
    have hexp_simp :
        (2 * R₁ * exp (-(log R₁ / (2 * (1 / 4) * L)) * T + T / 10000)) *
        (2 * R₂ * exp (-(log R₂ / (2 * (1 / 2) * L)) * T + T / 10000)) *
        (2 * R₃ * exp (-(log R₃ / (2 * (3 / 4) * L)) * T + T / 10000)) *
        (2 * R₄ * exp (-(log R₄ / (2 * (9 / 10) * L)) * T + T / 10000)) =
        16 * (R₁ * R₂ * R₃ * R₄) *
          exp (-(2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + 4 * (T / 10000)) := by
      have hmul : 16 * (R₁ * R₂ * R₃ * R₄) *
          (exp (-(log R₁ / (2 * (1 / 4) * L)) * T + T / 10000) *
           exp (-(log R₂ / (2 * (1 / 2) * L)) * T + T / 10000) *
           exp (-(log R₃ / (2 * (3 / 4) * L)) * T + T / 10000) *
           exp (-(log R₄ / (2 * (9 / 10) * L)) * T + T / 10000)) =
          (2 * R₁ * exp (-(log R₁ / (2 * (1 / 4) * L)) * T + T / 10000)) *
          (2 * R₂ * exp (-(log R₂ / (2 * (1 / 2) * L)) * T + T / 10000)) *
          (2 * R₃ * exp (-(log R₃ / (2 * (3 / 4) * L)) * T + T / 10000)) *
          (2 * R₄ * exp (-(log R₄ / (2 * (9 / 10) * L)) * T + T / 10000)) := by ring
      rw [← hmul, ← exp_add, ← exp_add, ← exp_add]
      congr 2
      simp only [θ₁, θ₂, θ₃, θ₄]
      field_simp; ring
    calc (Q.card : ℝ) ≤ 16 * (R₁ * R₂ * R₃ * R₄) *
            exp (-(2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + 4 * (T / 10000)) := by
          linarith [hcard_prod.trans h1234]
      _ ≤ 16 * (x : ℝ) *
            exp (-(2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + 4 * (T / 10000)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRprod_le (by norm_num)) (exp_nonneg _)
      _ ≤ (x : ℝ) * (exp (T / 10000) *
            exp (-(2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + 4 * (T / 10000))) := by
          have h1 : 16 * (x : ℝ) * exp (-(2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + 4 * (T / 10000)) =
              (x : ℝ) * (16 * exp (-(2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + 4 * (T / 10000))) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16le (exp_nonneg _)) (by positivity)
      _ = (x : ℝ) * exp (-(2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + 5 * (T / 10000)) := by
          rw [← exp_add]; congr 2; ring
      _ ≤ (x : ℝ) * exp (-(2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + T / 1000) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  -- Helper Bound 1 (when 1 ≤ e₂ ∨ 1 ≤ e₃ ∨ 1 ≤ e₄)
  have hB1 : (1 ≤ e₂ ∨ 1 ≤ e₃ ∨ 1 ≤ e₄) →
      (Q.card : ℝ) ≤ (x : ℝ) * exp (-((199 / 200 : ℝ) * (1 / 4) + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + T / 1000) := by
    intro hne
    let lo_s : Fin 3 → ℝ := fun s => if s.1 = 0 then y₁ else if s.1 = 1 then y₂ else y₃
    let a_s : Fin 3 → ℝ := fun s => if s.1 = 0 then 1 / 2 else if s.1 = 1 then 3 / 4 else 9 / 10
    let R_s : Fin 3 → ℝ := fun s => if s.1 = 0 then R₂ else if s.1 = 1 then R₃ else R₄
    have hRB : (2 : ℝ) ≤ ∏ s : Fin 3, R_s s := by
      rw [Fin.prod_univ_three]
      simp only [R_s, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one]
      rcases hne with h2 | h3 | h4
      · have h2R : (2 : ℝ) ≤ R₂ := by simp only [R₂]; exact_mod_cast (show 2 ≤ 2 ^ e₂ by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by norm_num) h2)
        have h34 : 1 ≤ R₃ * R₄ := by nlinarith only [hR3_bounds.1, hR4_bounds.1]
        nlinarith only [h2R, h34]
      · have h3R : (2 : ℝ) ≤ R₃ := by simp only [R₃]; exact_mod_cast (show 2 ≤ 2 ^ e₃ by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ e₃ := Nat.pow_le_pow_right (by norm_num) h3)
        have h24 : 1 ≤ R₂ * R₄ := by nlinarith only [hR2_bounds.1, hR4_bounds.1]
        nlinarith only [h3R, h24]
      · have h4R : (2 : ℝ) ≤ R₄ := by simp only [R₄]; exact_mod_cast (show 2 ≤ 2 ^ e₄ by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ e₄ := Nat.pow_le_pow_right (by norm_num) h4)
        have h23 : 1 ≤ R₂ * R₃ := by nlinarith only [hR2_bounds.1, hR3_bounds.1]
        nlinarith only [h4R, h23]
    have hhold := level_holder_bound (x := x) (m := 3) (y_cut := y₁) (a_cut := 1 / 4)
      (lo_s := lo_s) (a_s := a_s) (R_s := R_s) (Q := Q) (a := a) hG le_rfl (by norm_num) (by norm_num) rfl
      (fun s => by
        rcases s with ⟨s, hs⟩
        simp only [lo_s]
        split_ifs <;> [exact le_rfl; exact hy12; exact hy12.trans hy23])
      (fun s => by
        rcases s with ⟨s, hs⟩
        simp only [a_s]; split_ifs <;> norm_num)
      (fun s => by
        rcases s with ⟨s, hs⟩
        simp only [R_s]; split_ifs <;> [exact hR2_bounds; exact hR3_bounds; exact hR4_bounds])
      (fun s t hst p hp => by
        rcases s with ⟨s, hs⟩; rcases t with ⟨t, ht⟩
        have hne' : s ≠ t := fun h => hst (Fin.ext h)
        simp only [lo_s, a_s] at hp
        have hcases : (s = 0 ∨ s = 1 ∨ s = 2) ∧ (t = 0 ∨ t = 1 ∨ t = 2) := by omega
        rcases hcases with ⟨hs0 | hs1 | hs2, ht0 | ht1 | ht2⟩ <;> subst_vars <;>
          simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hp <;>
          first | exact hne' rfl | linarith [hy12, hy23, hy34])
      hRB
      (fun q hq => by
        have hqi := hQ q hq
        refine ⟨by omega, hqi.2.1, ?_, fun s => ?_⟩
        · rw [htail_eq1 q hq, Fin.prod_univ_three]
          simp only [lo_s, a_s, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero,
            OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, y₁, y₂, y₃, y₄, T, LL, L]
        · rcases s with ⟨s, hs⟩
          have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hcases with rfl | rfl | rfl <;>
            simp only [lo_s, a_s, R_s, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
              y₁, y₂, y₃, R₂, R₃, R₄, T, LL, L]
          · exact ⟨hqi.2.2.2.2.2.1, hqi.2.2.2.2.2.2.1⟩
          · exact ⟨hqi.2.2.2.2.2.2.2.1, hqi.2.2.2.2.2.2.2.2.1⟩
          · exact ⟨hqi.2.2.2.2.2.2.2.2.2.1, hqi.2.2.2.2.2.2.2.2.2.2⟩)
      hdisj
    have hsum_eq : ∑ s : Fin 3, log (R_s s) / (2 * a_s s * L) = θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ := by
      rw [Fin.sum_univ_three]
      simp only [R_s, a_s, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, θ₂, θ₃, θ₄]
      field_simp; ring
    change (Q.card : ℝ) ≤ (x : ℝ) * exp (-((199 / 200 : ℝ) * (1 / 4) +
      ∑ s : Fin 3, log (R_s s) / (2 * a_s s * L)) * T + T / 1000) at hhold
    rwa [hsum_eq, ← add_assoc, ← add_assoc] at hhold
  -- Helper Bound 2 (when 1 ≤ e₃ ∨ 1 ≤ e₄)
  have hB2 : (1 ≤ e₃ ∨ 1 ≤ e₄) →
      (Q.card : ℝ) ≤ (x : ℝ) * exp (-((199 / 200 : ℝ) * (1 / 2) + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄) * T + T / 1000) := by
    intro hne
    let lo_s : Fin 2 → ℝ := fun s => if s.1 = 0 then y₂ else y₃
    let a_s : Fin 2 → ℝ := fun s => if s.1 = 0 then 3 / 4 else 9 / 10
    let R_s : Fin 2 → ℝ := fun s => if s.1 = 0 then R₃ else R₄
    have hRB : (2 : ℝ) ≤ ∏ s : Fin 2, R_s s := by
      rw [Fin.prod_univ_two]
      simp only [R_s, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      rcases hne with h3 | h4
      · have h3R : (2 : ℝ) ≤ R₃ := by simp only [R₃]; exact_mod_cast (show 2 ≤ 2 ^ e₃ by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ e₃ := Nat.pow_le_pow_right (by norm_num) h3)
        nlinarith only [h3R, hR4_bounds.1]
      · have h4R : (2 : ℝ) ≤ R₄ := by simp only [R₄]; exact_mod_cast (show 2 ≤ 2 ^ e₄ by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ e₄ := Nat.pow_le_pow_right (by norm_num) h4)
        nlinarith only [h4R, hR3_bounds.1]
    have hhold := level_holder_bound (x := x) (m := 2) (y_cut := y₂) (a_cut := 1 / 2)
      (lo_s := lo_s) (a_s := a_s) (R_s := R_s) (Q := Q) (a := a) hG (by norm_num) (by norm_num) (by norm_num) rfl
      (fun s => by rcases s with ⟨s, hs⟩; simp only [lo_s]; split_ifs <;> [exact le_rfl; exact hy23])
      (fun s => by rcases s with ⟨s, hs⟩; simp only [a_s]; split_ifs <;> norm_num)
      (fun s => by rcases s with ⟨s, hs⟩; simp only [R_s]; split_ifs <;> [exact hR3_bounds; exact hR4_bounds])
      (fun s t hst p hp => by
        rcases s with ⟨s, hs⟩; rcases t with ⟨t, ht⟩
        have hne' : s ≠ t := fun h => hst (Fin.ext h)
        simp only [lo_s, a_s] at hp
        have hcases : (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by omega
        rcases hcases with ⟨hs0 | hs1, ht0 | ht1⟩ <;> subst_vars <;>
          simp only [↓reduceIte, one_ne_zero] at hp <;>
          first | exact hne' rfl | linarith [hy23, hy34])
      hRB
      (fun q hq => by
        have hqi := hQ q hq
        refine ⟨by omega, hqi.2.1, ?_, fun s => ?_⟩
        · rw [htail_eq2 q hq, Fin.prod_univ_two]
          simp only [lo_s, a_s, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, y₂, y₃, y₄, T, LL, L]
        · rcases s with ⟨s, hs⟩
          have hcases : s = 0 ∨ s = 1 := by omega
          rcases hcases with rfl | rfl <;>
            simp only [lo_s, a_s, R_s, ↓reduceIte, one_ne_zero, y₂, y₃, R₃, R₄, T, LL, L]
          · exact ⟨hqi.2.2.2.2.2.2.2.1, hqi.2.2.2.2.2.2.2.2.1⟩
          · exact ⟨hqi.2.2.2.2.2.2.2.2.2.1, hqi.2.2.2.2.2.2.2.2.2.2⟩)
      hdisj
    have hsum_eq : ∑ s : Fin 2, log (R_s s) / (2 * a_s s * L) = (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ := by
      rw [Fin.sum_univ_two]
      simp only [R_s, a_s, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, θ₃, θ₄]
      field_simp; ring
    change (Q.card : ℝ) ≤ (x : ℝ) * exp (-((199 / 200 : ℝ) * (1 / 2) +
      ∑ s : Fin 2, log (R_s s) / (2 * a_s s * L)) * T + T / 1000) at hhold
    rwa [hsum_eq, ← add_assoc] at hhold
  -- Helper Bound 3 (when 1 ≤ e₄)
  have hB3 : 1 ≤ e₄ →
      (Q.card : ℝ) ≤ (x : ℝ) * exp (-((199 / 200 : ℝ) * (3 / 4) + (5 / 9 : ℝ) * θ₄) * T + T / 1000) := by
    intro h4
    let lo_s : Fin 1 → ℝ := fun _ => y₃
    let a_s : Fin 1 → ℝ := fun _ => 9 / 10
    let R_s : Fin 1 → ℝ := fun _ => R₄
    have hRB : (2 : ℝ) ≤ ∏ s : Fin 1, R_s s := by
      rw [Fin.prod_univ_one]; simp only [R_s, R₄]
      exact_mod_cast (show 2 ≤ 2 ^ e₄ by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e₄ := Nat.pow_le_pow_right (by norm_num) h4)
    have hhold := level_holder_bound (x := x) (m := 1) (y_cut := y₃) (a_cut := 3 / 4)
      (lo_s := lo_s) (a_s := a_s) (R_s := R_s) (Q := Q) (a := a) hG (by norm_num) (by norm_num) (by norm_num) rfl
      (fun _ => le_rfl)
      (fun _ => by norm_num)
      (fun _ => hR4_bounds)
      (fun s t hst => absurd (Subsingleton.elim s t) hst)
      hRB
      (fun q hq => by
        have hqi := hQ q hq
        refine ⟨by omega, hqi.2.1, ?_, fun _ => ⟨hqi.2.2.2.2.2.2.2.2.2.1, hqi.2.2.2.2.2.2.2.2.2.2⟩⟩
        rw [htail_eq3 q hq, Fin.prod_univ_one])
      hdisj
    have hsum_eq : ∑ s : Fin 1, log (R_s s) / (2 * a_s s * L) = (5 / 9 : ℝ) * θ₄ := by
      rw [Fin.sum_univ_one]; simp only [R_s, a_s, θ₄]; field_simp; ring
    change (Q.card : ℝ) ≤ (x : ℝ) * exp (-((199 / 200 : ℝ) * (3 / 4) +
      ∑ s : Fin 1, log (R_s s) / (2 * a_s s * L)) * T + T / 1000) at hhold
    rwa [hsum_eq] at hhold
  -- Combine via convex combinations depending on largest active level
  have hstep : ∀ M : ℝ, 0.886 ≤ M →
      (Q.card : ℝ) ≤ (x : ℝ) * exp (-M * T + T / 1000) →
      (Q.card : ℝ) ≤ (x : ℝ) * exp (-(0.885 : ℝ) * T) := by
    intro M hM hle
    exact hle.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [hM, hT_pos])) (by positivity))
  by_cases he4_pos : 1 ≤ e₄
  · have hmax : 0.886 ≤ 2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ ∨
        0.886 ≤ (199 / 200 : ℝ) * (1 / 4) + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ ∨
        0.886 ≤ (199 / 200 : ℝ) * (1 / 2) + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ ∨
        0.886 ≤ (199 / 200 : ℝ) * (3 / 4) + (5 / 9 : ℝ) * θ₄ := by
      by_contra h
      push Not at h
      linarith
    rcases hmax with h | h | h | h
    · exact hstep _ h hB0
    · exact hstep _ h (hB1 (Or.inr (Or.inr he4_pos)))
    · exact hstep _ h (hB2 (Or.inr he4_pos))
    · exact hstep _ h (hB3 he4_pos)
  · have hθ4_zero : θ₄ = 0 := by
      have he4_zero : e₄ = 0 := by omega
      simp [θ₄, R₄, he4_zero]
    by_cases he3_pos : 1 ≤ e₃
    · have hmax : 0.886 ≤ 2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ ∨
          0.886 ≤ (199 / 200 : ℝ) * (1 / 4) + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ ∨
          0.886 ≤ (199 / 200 : ℝ) * (1 / 2) + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ := by
        by_contra h
        push Not at h
        linarith
      rcases hmax with h | h | h
      · exact hstep _ h hB0
      · exact hstep _ h (hB1 (Or.inr (Or.inl he3_pos)))
      · exact hstep _ h (hB2 (Or.inl he3_pos))
    · have hθ3_zero : θ₃ = 0 := by
        have he3_zero : e₃ = 0 := by omega
        simp [θ₃, R₃, he3_zero]
      by_cases he2_pos : 1 ≤ e₂
      · have hmax : 0.886 ≤ 2 * θ₁ + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ ∨
            0.886 ≤ (199 / 200 : ℝ) * (1 / 4) + θ₂ + (2 / 3 : ℝ) * θ₃ + (5 / 9 : ℝ) * θ₄ := by
          by_contra h
          push Not at h
          linarith
        rcases hmax with h | h
        · exact hstep _ h hB0
        · exact hstep _ h (hB1 (Or.inl he2_pos))
      · have hθ2_zero : θ₂ = 0 := by
          have he2_zero : e₂ = 0 := by omega
          simp [θ₂, R₂, he2_zero]
        exact hstep _ (by linarith) hB0

private lemma dyadic_le_y4_bound {x : ℕ} {Q : Finset ℕ} {a : ℕ → ℤ}
    (hG : GoodX x)
    (hQ : ∀ q ∈ Q, x / 2 < q ∧ q ≤ x)
    (hdisj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ¬ ∃ z : ℤ, z ≡ a q [ZMOD (q : ℤ)] ∧ z ≡ a q' [ZMOD (q' : ℤ)]) :
    ((Q.filter (fun q : ℕ => ∀ p ∈ q.primeFactors,
        (p : ℝ) ≤ exp ((9 / 10 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ)))))).card : ℝ) ≤
      (1 / 2 : ℝ) * (x : ℝ) * scaleL x ^ (-(88 / 100 : ℝ)) := by
  have ⟨hL_pos, hLL_pos, hsqrtL, hsqrt_le_T, _, _, _, _⟩ := goodX_facts hG
  have hbud := goodX_error_budget hG
  have hx100 : 100 ≤ x := hG.1
  have hLL16 : (10 : ℝ) ^ 16 ≤ log (log (x : ℝ)) := hG.2.1
  set L : ℝ := log (x : ℝ)
  set LL : ℝ := log L
  set T : ℝ := sqrt (L * LL)
  set y₁ : ℝ := exp ((1 / 4 : ℝ) * T)
  set y₂ : ℝ := exp ((1 / 2 : ℝ) * T)
  set y₃ : ℝ := exp ((3 / 4 : ℝ) * T)
  set y₄ : ℝ := exp ((9 / 10 : ℝ) * T)
  set Q_sm := Q.filter (fun q : ℕ => ∀ p ∈ q.primeFactors, (p : ℝ) ≤ y₄)
  set K : ℕ := Nat.log 2 x + 1
  set idx := (Finset.range K) ×ˢ ((Finset.range K) ×ˢ ((Finset.range K) ×ˢ (Finset.range K)))
  let cell : ℕ × ℕ × ℕ × ℕ → Finset ℕ := fun e =>
    Q_sm.filter (fun q : ℕ =>
      (2 ^ e.1 : ℝ) ≤ (intervalPart 0 y₁ q : ℝ) ∧ (intervalPart 0 y₁ q : ℝ) < 2 * (2 ^ e.1 : ℝ) ∧
      (2 ^ e.2.1 : ℝ) ≤ (intervalPart y₁ y₂ q : ℝ) ∧ (intervalPart y₁ y₂ q : ℝ) < 2 * (2 ^ e.2.1 : ℝ) ∧
      (2 ^ e.2.2.1 : ℝ) ≤ (intervalPart y₂ y₃ q : ℝ) ∧ (intervalPart y₂ y₃ q : ℝ) < 2 * (2 ^ e.2.2.1 : ℝ) ∧
      (2 ^ e.2.2.2 : ℝ) ≤ (intervalPart y₃ y₄ q : ℝ) ∧ (intervalPart y₃ y₄ q : ℝ) < 2 * (2 ^ e.2.2.2 : ℝ))
  have hcover : Q_sm ⊆ idx.biUnion cell := by
    intro q hq
    have hqf := Finset.mem_filter.mp hq
    have hqb := hQ q hqf.1
    have hq_pos : 0 < q := by omega
    have hpart_spec : ∀ lo hi : ℝ,
        Nat.log 2 (intervalPart lo hi q) < K ∧
        (2 ^ Nat.log 2 (intervalPart lo hi q) : ℝ) ≤ (intervalPart lo hi q : ℝ) ∧
        (intervalPart lo hi q : ℝ) < 2 * (2 ^ Nat.log 2 (intervalPart lo hi q) : ℝ) := by
      intro lo hi
      set r := intervalPart lo hi q
      have hr_pos : 0 < r := intervalPart_pos lo hi q
      have hr_le : r ≤ x := (Nat.le_of_dvd hq_pos (intervalPart_dvd hq_pos.ne')).trans hqb.2
      refine ⟨by have := Nat.log_mono_right (b := 2) hr_le; omega,
        by exact_mod_cast Nat.pow_log_le_self 2 hr_pos.ne', ?_⟩
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r
      rw [pow_succ'] at this
      exact_mod_cast this
    have h1 := hpart_spec 0 y₁
    have h2 := hpart_spec y₁ y₂
    have h3 := hpart_spec y₂ y₃
    have h4 := hpart_spec y₃ y₄
    refine Finset.mem_biUnion.mpr ⟨(Nat.log 2 (intervalPart 0 y₁ q), Nat.log 2 (intervalPart y₁ y₂ q),
      Nat.log 2 (intervalPart y₂ y₃ q), Nat.log 2 (intervalPart y₃ y₄ q)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1.1,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr h2.1,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr h3.1, Finset.mem_range.mpr h4.1⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨hq, h1.2.1, h1.2.2, h2.2.1, h2.2.2, h3.2.1, h3.2.2, h4.2.1, h4.2.2⟩
  have hcell_bound : ∀ e ∈ idx, ((cell e).card : ℝ) ≤ (x : ℝ) * exp (-(0.885 : ℝ) * T) := by
    intro e he
    have he1 : e.1 ≤ Nat.log 2 x := by have := Finset.mem_range.mp (Finset.mem_product.mp he).1; omega
    have he2 : e.2.1 ≤ Nat.log 2 x := by
      have := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp he).2).1; omega
    have he3 : e.2.2.1 ≤ Nat.log 2 x := by
      have := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp he).2).2).1
      omega
    have he4 : e.2.2.2 ≤ Nat.log 2 x := by
      have := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp he).2).2).2
      omega
    exact four_level_cell_bound hG he1 he2 he3 he4
      (fun q hq => by
        have hqf := Finset.mem_filter.mp hq
        have hqsm := Finset.mem_filter.mp hqf.1
        have hqb := hQ q hqsm.1
        exact ⟨hqb.1, hqb.2, hqsm.2, hqf.2⟩)
      (fun q hq q' hq' hne =>
        hdisj q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          q' (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).1 hne)
  have hK4_budget : 2 * (K : ℝ) ^ 4 ≤ exp (T / 10000) := by
    have hlog2_ge1 : (1 : ℝ) ≤ (Nat.log 2 x : ℝ) := by
      have : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact_mod_cast this
    have hexp1 : (1 : ℝ) ≤ exp LL := one_le_exp hLL_pos.le
    have hmom_ge1 : (1 : ℝ) ≤ (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := by
      have h1 : (1 : ℝ) ≤ lcmMoment 200 x := by
        unfold lcmMoment
        let d0 : Fin 200 → Finset.Icc 1 x := fun _ => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        have hterm1 : (((Finset.univ.lcm (fun i : Fin 200 => (d0 i : ℕ)) : ℕ) : ℝ))⁻¹ = 1 := by
          have hlcm1 : Finset.univ.lcm (fun i : Fin 200 => (d0 i : ℕ)) = 1 :=
            Nat.dvd_one.mp (Finset.lcm_dvd (fun _ _ => dvd_refl 1))
          rw [hlcm1]; norm_num
        rw [← hterm1]
        exact Finset.single_le_sum (f := fun d : Fin 200 → Finset.Icc 1 x => (((Finset.univ.lcm (fun i => (d i : ℕ)) : ℕ) : ℝ))⁻¹) (fun _ _ => by positivity) (Finset.mem_univ d0)
      exact one_le_rpow h1 (by positivity)
    have h1 : 2 * (K : ℝ) ^ 4 ≤ 1000 * (K : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp LL := by
      have hK4_nn : 0 ≤ (K : ℝ) ^ 4 := by positivity
      have h2 : 2 * (K : ℝ) ^ 4 ≤ 1000 * (K : ℝ) ^ 4 := by linarith
      have h3 : (1 : ℝ) ≤ (Nat.log 2 x : ℝ) * exp LL := by nlinarith
      nlinarith
    have h2 : 2 * (K : ℝ) ^ 4 ≤ 1000 * (K : ℝ) ^ 4 * (Nat.log 2 x : ℝ) * exp LL *
        (lcmMoment 200 x) ^ ((200 : ℝ)⁻¹) := h1.trans (le_mul_of_one_le_right (by positivity) hmom_ge1)
    exact h2.trans hbud
  have hsum_card : (Q_sm.card : ℝ) ≤ ∑ e ∈ idx, ((cell e).card : ℝ) := by
    have hnat : Q_sm.card ≤ ∑ e ∈ idx, (cell e).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hidx_card : (idx.card : ℝ) = (K : ℝ) ^ 4 := by
    simp only [idx, Finset.card_product, Finset.card_range, Nat.cast_mul]
    ring
  have hscale_eq : scaleL x ^ (-(88 / 100 : ℝ)) = exp (-(88 / 100 : ℝ) * T) := by
    unfold scaleL; rw [← exp_mul]; congr 1; ring
  rw [hscale_eq]
  calc (Q_sm.card : ℝ)
      ≤ ∑ e ∈ idx, ((cell e).card : ℝ) := hsum_card
    _ ≤ ∑ _e ∈ idx, ((x : ℝ) * exp (-(0.885 : ℝ) * T)) := Finset.sum_le_sum hcell_bound
    _ = (K : ℝ) ^ 4 * ((x : ℝ) * exp (-(0.885 : ℝ) * T)) := by
        simp [Finset.sum_const, nsmul_eq_mul, hidx_card]
    _ = (1 / 2 : ℝ) * (x : ℝ) * ((2 * (K : ℝ) ^ 4) * exp (-(0.885 : ℝ) * T)) := by ring
    _ ≤ (1 / 2 : ℝ) * (x : ℝ) * (exp (T / 10000) * exp (-(0.885 : ℝ) * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK4_budget (exp_nonneg _)) (by positivity)
    _ = (1 / 2 : ℝ) * (x : ℝ) * exp (T / 10000 + -(0.885 : ℝ) * T) := by rw [← exp_add]
    _ ≤ (1 / 2 : ℝ) * (x : ℝ) * exp (-(88 / 100 : ℝ) * T) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sqrt_nonneg (L * LL)])) (by positivity)

private lemma card_disjoint_dyadic :
    ∃ X₀ : ℕ, 100 ≤ X₀ ∧ ∀ x : ℕ, X₀ ≤ x → ∀ (Q : Finset ℕ) (a : ℕ → ℤ),
      (∀ q ∈ Q, x / 2 < q ∧ q ≤ x) →
      (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ¬ ∃ z : ℤ, z ≡ a q [ZMOD (q : ℤ)] ∧ z ≡ a q' [ZMOD (q' : ℤ)]) →
      (Q.card : ℝ) ≤ (x : ℝ) * scaleL x ^ (-(88 / 100 : ℝ)) := by
  rcases Filter.eventually_atTop.mp eventually_goodX with ⟨X₁, hX₁⟩
  refine ⟨max X₁ 100, le_max_right _ _, fun x hx Q a hQ hdisj => ?_⟩
  have hG : GoodX x := hX₁ x (le_trans (le_max_left _ _) hx)
  set y₄ : ℝ := exp ((9 / 10 : ℝ) * sqrt (log (x : ℝ) * log (log (x : ℝ))))
  have hsplit : Q.card =
      (Q.filter (fun q : ℕ => ∀ p ∈ q.primeFactors, (p : ℝ) ≤ y₄)).card +
      (Q.filter (fun q : ℕ => ∃ p ∈ q.primeFactors, y₄ < (p : ℝ))).card := by
    have hfilt_eq : Q.filter (fun q : ℕ => ∃ p ∈ q.primeFactors, y₄ < (p : ℝ)) =
        Q.filter (fun q : ℕ => ¬ ∀ p ∈ q.primeFactors, (p : ℝ) ≤ y₄) := by
      ext q; simp only [Finset.mem_filter, not_forall, not_le, exists_prop]
    rw [hfilt_eq, Finset.card_eq_sum_ones,
      ← Finset.sum_filter_add_sum_filter_not Q (fun q : ℕ => ∀ p ∈ q.primeFactors, (p : ℝ) ≤ y₄),
      ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones]
  have h1 := dyadic_le_y4_bound hG hQ hdisj
  have h2 := dyadic_gt_y4_bound hG hQ hdisj
  have hcast : (Q.card : ℝ) =
      ((Q.filter (fun q : ℕ => ∀ p ∈ q.primeFactors, (p : ℝ) ≤ y₄)).card : ℝ) +
      ((Q.filter (fun q : ℕ => ∃ p ∈ q.primeFactors, y₄ < (p : ℝ))).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (((j : ℝ) ^ 2))⁻¹ ≤ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    have haux : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 (k + 1), (((j : ℝ) ^ 2))⁻¹ ≤ 2 - (((k + 1 : ℕ) : ℝ))⁻¹ := by
      intro k
      induction k with
      | zero => norm_num
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
        rw [hIcc, Finset.sum_insert hnm]
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have hstep : (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (((m + 1 : ℕ) : ℝ))⁻¹ - (((m + 2 : ℕ) : ℝ))⁻¹ := by
          have hsub : (((m + 1 : ℕ) : ℝ))⁻¹ - (((m + 2 : ℕ) : ℝ))⁻¹ =
              (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))⁻¹ := by
            have : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
            field_simp; linarith
          rw [hsub]
          refine inv_anti₀ (by positivity) ?_
          have : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
        linarith
    have := haux n
    have hpos : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith

private lemma scaleL_mono {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) : scaleL a ≤ scaleL b := by
  unfold scaleL
  apply exp_le_exp.mpr
  apply sqrt_le_sqrt
  have ha_real : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hab_real : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hlog_a_ge1 : 1 ≤ log (a : ℝ) := by
    have h3 : exp 1 ≤ (a : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := log_le_log (exp_pos 1) h3
    rwa [log_exp] at this
  have hlog_le : log (a : ℝ) ≤ log (b : ℝ) := log_le_log (by linarith) hab_real
  have hll_nn : 0 ≤ log (log (a : ℝ)) := log_nonneg hlog_a_ge1
  have hll_le : log (log (a : ℝ)) ≤ log (log (b : ℝ)) := log_le_log (by linarith) hlog_le
  exact mul_le_mul hlog_le hll_le hll_nn (by linarith)

private lemma eps_lt_scaleL_neg :
    ∀ᶠ m : ℕ in atTop, eps m < scaleL m ^ (-(87 / 100 : ℝ)) := by
  rcases card_disjoint_dyadic with ⟨X₀, hX₀100, hdyad⟩
  have h1 : ∀ᶠ m : ℕ in atTop, max X₀ 100 ≤ m := eventually_ge_atTop (max X₀ 100)
  have h2 : ∀ᶠ m : ℕ in atTop, (200000 : ℝ) ≤ log (log (m : ℝ)) :=
    tendsto_log_log_nat.eventually_ge_atTop 200000
  filter_upwards [h1, h2] with m hm hLL_big
  have hm_X0 : X₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm_100 : 100 ≤ m := le_trans (le_max_right _ _) hm
  have hsc_pos : 0 < scaleL m := exp_pos _
  set L : ℝ := log (m : ℝ)
  set LL : ℝ := log L
  set T : ℝ := sqrt (L * LL)
  have hL_pos : 0 < L := log_pos (by exact_mod_cast (by omega : 1 < m))
  have hLL_pos : 0 < LL := by linarith
  have hL_ge_LL : 100000 * LL ≤ L := by
    have hsq := Real.pow_div_factorial_le_exp LL hLL_pos.le 2
    rw [exp_log hL_pos] at hsq
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac] at hsq
    nlinarith
  have hL_big : 1000 ≤ L := by nlinarith
  have hLL_le_L : LL ≤ L := by linarith
  have hT_le_L : T ≤ L := by
    rw [sqrt_le_iff]; exact ⟨hL_pos.le, by nlinarith⟩
  set K : ℕ := ⌈L ^ 2⌉₊ + 1
  have hK_ge : L ^ 2 < (K : ℝ) := by
    have := Nat.le_ceil (L ^ 2)
    simp only [K]; push_cast; linarith
  have hK_le : (K : ℝ) ≤ L ^ 2 + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L ^ 2)
    simp only [K]; push_cast; linarith
  -- Uniform bound for any valid pair (S, a)
  have hbound_valid : ∀ s ∈ {s : ℝ | ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, m < n) ∧
      (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) ∧
      (∑ n ∈ S, (n : ℝ)⁻¹) = s},
      s ≤ ((2 * (K : ℝ) + 4) * scaleL m ^ (-(88 / 100 : ℝ))) := by
    intro s hs
    rcases hs with ⟨S, a, hS_gt, hdisj, rfl⟩
    by_cases hSe : S = ∅
    · rw [hSe, Finset.sum_empty]; positivity
    rcases Finset.nonempty_iff_ne_empty.mpr hSe with ⟨n₀, hn₀⟩
    set M_max := S.max' ⟨n₀, hn₀⟩
    set J := Nat.log 2 M_max + 2
    let shell : ℕ → Finset ℕ := fun j => S.filter (fun n => 2 ^ j * m < n ∧ n ≤ 2 ^ (j + 1) * m)
    have hcov : S ⊆ (Finset.range J).biUnion shell := by
      intro n hn
      have hnm : m < n := hS_gt n hn
      have hn_le : n ≤ M_max := Finset.le_max' S n hn
      set q := (n - 1) / m
      have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
      set j := Nat.log 2 q
      have hj_lt : j < J := by
        have h1 : q ≤ M_max := (Nat.div_le_self (n - 1) m).trans (by omega)
        have h2 : j ≤ Nat.log 2 M_max := Nat.log_mono_right h1
        omega
      have h2j_le : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hq_lt : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
      have hlo : 2 ^ j * m < n := by
        have hmul : 2 ^ j * m ≤ q * m := Nat.mul_le_mul_right m h2j_le
        have hdiv : q * m ≤ n - 1 := Nat.div_mul_le_self (n - 1) m
        omega
      have hhi : n ≤ 2 ^ (j + 1) * m := by
        have hq_le : q + 1 ≤ 2 ^ (j + 1) := by omega
        have hlt : n - 1 < (q + 1) * m := by
          have := Nat.lt_div_mul_add (a := n - 1) (b := m) (by omega)
          rw [add_mul, one_mul]; exact this
        have hmul : (q + 1) * m ≤ 2 ^ (j + 1) * m := Nat.mul_le_mul_right m hq_le
        omega
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
        Finset.mem_filter.mpr ⟨hn, hlo, hhi⟩⟩
    have hshell_sum : ∀ j : ℕ, ∑ n ∈ shell j, ((n : ℝ))⁻¹ ≤
        2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ)) := by
      intro j
      set xj := 2 ^ (j + 1) * m
      have hxj_ge : X₀ ≤ xj := by
        have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
        calc X₀ ≤ m := hm_X0
          _ = 1 * m := (one_mul m).symm
          _ ≤ 2 ^ (j + 1) * m := Nat.mul_le_mul_right m this
      have hxj_half : xj / 2 = 2 ^ j * m := by
        simp only [xj, pow_succ', mul_assoc]
        exact Nat.mul_div_cancel_left (2 ^ j * m) (by norm_num)
      have hcard := hdyad xj hxj_ge (shell j) a
        (fun n hn => by
          have hf := (Finset.mem_filter.mp hn).2
          rw [hxj_half]; exact hf)
        (fun n hn n' hn' hne =>
          hdisj n (Finset.mem_filter.mp hn).1 n' (Finset.mem_filter.mp hn').1 hne)
      have hxj_pos : (0 : ℝ) < (xj : ℝ) := by exact_mod_cast (show 0 < xj by omega)
      have hterm : ∀ n ∈ shell j, ((n : ℝ))⁻¹ ≤ 2 / (xj : ℝ) := by
        intro n hn
        have hgt : 2 ^ j * m < n := (Finset.mem_filter.mp hn).2.1
        have hxj_lt : xj < 2 * n := by
          have : xj = 2 * (2 ^ j * m) := by simp only [xj, pow_succ']; ring
          omega
        have hxj_ltR : (xj : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hxj_lt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [inv_eq_one_div, div_le_div_iff₀ hn_pos hxj_pos]
        linarith
      calc ∑ n ∈ shell j, ((n : ℝ))⁻¹
          ≤ ∑ _n ∈ shell j, (2 / (xj : ℝ)) := Finset.sum_le_sum hterm
        _ = ((shell j).card : ℝ) * (2 / (xj : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((xj : ℝ) * scaleL xj ^ (-(88 / 100 : ℝ))) * (2 / (xj : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * scaleL xj ^ (-(88 / 100 : ℝ)) := by field_simp
    have htail_decay : ∀ j : ℕ, K ≤ j →
        scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ)) ≤
          scaleL m ^ (-(88 / 100 : ℝ)) * (((j : ℝ) ^ 2))⁻¹ := by
      intro j hjK
      have hj_pos : (0 : ℝ) < (j : ℝ) := by
        have : 1 ≤ j := by omega
        exact_mod_cast this
      have hj_ge_L2 : L ^ 2 ≤ (j : ℝ) := by
        have : (K : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hjK
        linarith
      have hT_le_sqrtj : T ≤ sqrt (j : ℝ) :=
        hT_le_L.trans (le_sqrt_of_sq_le hj_ge_L2)
      set Tj : ℝ := sqrt (log ((2 ^ (j + 1) * m : ℕ) : ℝ) * log (log ((2 ^ (j + 1) * m : ℕ) : ℝ)))
      have hlogj_ge : 0.6 * (j : ℝ) ≤ log ((2 ^ (j + 1) * m : ℕ) : ℝ) := by
        have hcast : ((2 ^ (j + 1) * m : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) * (m : ℝ) := by push_cast; ring
        rw [hcast, log_mul (by positivity) (by positivity), log_pow]
        have hlog2 : (0.6 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
        push_cast; nlinarith
      have hllj_ge : 100 ≤ log (log ((2 ^ (j + 1) * m : ℕ) : ℝ)) := by
        have h1 : (m : ℝ) ≤ ((2 ^ (j + 1) * m : ℕ) : ℝ) := by
          have : m ≤ 2 ^ (j + 1) * m := Nat.le_mul_of_pos_left m (by positivity)
          exact_mod_cast this
        have h2 : L ≤ log ((2 ^ (j + 1) * m : ℕ) : ℝ) := log_le_log (by positivity) h1
        have h3 : LL ≤ log (log ((2 ^ (j + 1) * m : ℕ) : ℝ)) := log_le_log hL_pos h2
        linarith
      have hTj_ge : 7 * sqrt (j : ℝ) ≤ Tj := by
        refine le_sqrt_of_sq_le ?_
        have hsq : (7 * sqrt (j : ℝ)) ^ 2 = 49 * (j : ℝ) := by rw [mul_pow, sq_sqrt hj_pos.le]; ring
        rw [hsq]
        have h60 : 60 * (j : ℝ) ≤ log ((2 ^ (j + 1) * m : ℕ) : ℝ) * log (log ((2 ^ (j + 1) * m : ℕ) : ℝ)) := by
          have := mul_le_mul hlogj_ge hllj_ge (by norm_num) (by linarith)
          linarith
        linarith
      have hdiff : 5 * sqrt (j : ℝ) ≤ (88 / 100 : ℝ) * (Tj - T) := by linarith [sqrt_nonneg (j : ℝ)]
      have hexp_ge : (j : ℝ) ^ 2 ≤ exp ((88 / 100 : ℝ) * (Tj - T)) := by
        have h1 := Real.pow_div_factorial_le_exp (5 * sqrt (j : ℝ)) (by positivity) 4
        have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [hfac4] at h1
        have hpow4 : (5 * sqrt (j : ℝ)) ^ 4 = 625 * (j : ℝ) ^ 2 := by
          have hsq : sqrt (j : ℝ) ^ 2 = (j : ℝ) := sq_sqrt hj_pos.le
          calc (5 * sqrt (j : ℝ)) ^ 4 = 625 * (sqrt (j : ℝ) ^ 2) ^ 2 := by ring
            _ = 625 * (j : ℝ) ^ 2 := by rw [hsq]
        rw [hpow4] at h1
        have h2 : (j : ℝ) ^ 2 ≤ 625 * (j : ℝ) ^ 2 / 24 := by nlinarith
        exact (h2.trans h1).trans (exp_le_exp.mpr hdiff)
      have hLHS : scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ)) = exp (-(88 / 100 : ℝ) * Tj) := by
        unfold scaleL; rw [← exp_mul]; congr 1; ring
      have hRHS : scaleL m ^ (-(88 / 100 : ℝ)) = exp (-(88 / 100 : ℝ) * T) := by
        unfold scaleL; rw [← exp_mul]; congr 1; ring
      rw [hLHS, hRHS, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc exp (-(88 / 100 : ℝ) * Tj) * (j : ℝ) ^ 2
          ≤ exp (-(88 / 100 : ℝ) * Tj) * exp ((88 / 100 : ℝ) * (Tj - T)) :=
            mul_le_mul_of_nonneg_left hexp_ge (exp_nonneg _)
        _ = exp (-(88 / 100 : ℝ) * T) := by rw [← exp_add]; congr 1; ring
    have hhead_le : ∀ j : ℕ, scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ)) ≤ scaleL m ^ (-(88 / 100 : ℝ)) := by
      intro j
      have hm_le : m ≤ 2 ^ (j + 1) * m := Nat.le_mul_of_pos_left m (by positivity)
      exact rpow_le_rpow_of_nonpos (exp_pos _) (scaleL_mono (by omega) hm_le) (by norm_num)
    have hsum_shells : ∑ n ∈ S, ((n : ℝ))⁻¹ ≤
        ∑ j ∈ Finset.range J, 2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ)) := by
      calc ∑ n ∈ S, ((n : ℝ))⁻¹
          ≤ ∑ n ∈ (Finset.range J).biUnion shell, ((n : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ ∑ j ∈ Finset.range J, ∑ n ∈ shell j, ((n : ℝ))⁻¹ :=
            sum_biUnion_le_sum_sum _ _ _ (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ ∑ j ∈ Finset.range J, 2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ)) :=
            Finset.sum_le_sum (fun j _ => hshell_sum j)
    have hsplit_sum : ∑ j ∈ Finset.range J, 2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ)) =
        (∑ j ∈ (Finset.range J).filter (fun j : ℕ => j < K), 2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ))) +
        (∑ j ∈ (Finset.range J).filter (fun j : ℕ => ¬ j < K), 2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j : ℕ => j < K) _).symm
    have hpart1 : ∑ j ∈ (Finset.range J).filter (fun j : ℕ => j < K),
        2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ)) ≤ 2 * (K : ℝ) * scaleL m ^ (-(88 / 100 : ℝ)) := by
      have hcard : (((Finset.range J).filter (fun j : ℕ => j < K)).card : ℝ) ≤ (K : ℝ) := by
        have hsub : (Finset.range J).filter (fun j : ℕ => j < K) ⊆ Finset.range K :=
          fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      calc ∑ j ∈ (Finset.range J).filter (fun j : ℕ => j < K),
              2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ))
          ≤ ∑ _j ∈ (Finset.range J).filter (fun j : ℕ => j < K), (2 * scaleL m ^ (-(88 / 100 : ℝ))) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hhead_le j) (by norm_num))
        _ = (((Finset.range J).filter (fun j : ℕ => j < K)).card : ℝ) * (2 * scaleL m ^ (-(88 / 100 : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (2 * scaleL m ^ (-(88 / 100 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (K : ℝ) * scaleL m ^ (-(88 / 100 : ℝ)) := by ring
    have hpart2 : ∑ j ∈ (Finset.range J).filter (fun j : ℕ => ¬ j < K),
        2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ)) ≤ 4 * scaleL m ^ (-(88 / 100 : ℝ)) := by
      have hsub : (Finset.range J).filter (fun j : ℕ => ¬ j < K) ⊆ Finset.Icc 1 J := by
        intro j hj
        have hjm := Finset.mem_filter.mp hj
        have hlt : j < J := Finset.mem_range.mp hjm.1
        have hge : K ≤ j := not_lt.mp hjm.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ j ∈ (Finset.range J).filter (fun j : ℕ => ¬ j < K),
              2 * scaleL (2 ^ (j + 1) * m) ^ (-(88 / 100 : ℝ))
          ≤ ∑ j ∈ (Finset.range J).filter (fun j : ℕ => ¬ j < K),
              (2 * scaleL m ^ (-(88 / 100 : ℝ))) * (((j : ℝ) ^ 2))⁻¹ := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hge : K ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
            have := mul_le_mul_of_nonneg_left (htail_decay j hge) (by norm_num : (0 : ℝ) ≤ 2)
            linarith
        _ = (2 * scaleL m ^ (-(88 / 100 : ℝ))) *
              ∑ j ∈ (Finset.range J).filter (fun j : ℕ => ¬ j < K), (((j : ℝ) ^ 2))⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * scaleL m ^ (-(88 / 100 : ℝ))) * ∑ j ∈ Finset.Icc 1 J, (((j : ℝ) ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
              (by positivity)
        _ ≤ (2 * scaleL m ^ (-(88 / 100 : ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_two J) (by positivity)
        _ = 4 * scaleL m ^ (-(88 / 100 : ℝ)) := by ring
    linarith
  have heps_le : eps m ≤ (2 * (K : ℝ) + 4) * scaleL m ^ (-(88 / 100 : ℝ)) := by
    unfold eps
    exact csSup_le (validSet_nonempty m) hbound_valid
  have h2K_lt : 2 * (K : ℝ) + 4 < scaleL m ^ (1 / 100 : ℝ) := by
    have hT_div : 3 * LL ≤ T / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      refine le_sqrt_of_sq_le ?_
      have hsq : (3 * LL * 100) ^ 2 = 90000 * LL ^ 2 := by ring
      rw [hsq]
      nlinarith
    have hL3_le : L ^ 3 ≤ scaleL m ^ (1 / 100 : ℝ) := by
      have h1 : scaleL m ^ (1 / 100 : ℝ) = exp (T / 100) := by
        unfold scaleL; rw [← exp_mul]; congr 1; ring
      rw [h1]
      have hL3_eq : L ^ 3 = exp (3 * LL) := by
        rw [show (3 : ℝ) * LL = ((3 : ℕ) : ℝ) * LL by norm_num, exp_nat_mul, exp_log hL_pos]
      rw [hL3_eq]
      exact exp_le_exp.mpr hT_div
    have hpoly : 2 * (K : ℝ) + 4 < L ^ 3 := by nlinarith
    linarith
  have hcomb : scaleL m ^ (1 / 100 : ℝ) * scaleL m ^ (-(88 / 100 : ℝ)) = scaleL m ^ (-(87 / 100 : ℝ)) := by
    rw [← rpow_add hsc_pos]; congr 1; norm_num
  have hstrict : (2 * (K : ℝ) + 4) * scaleL m ^ (-(88 / 100 : ℝ)) < scaleL m ^ (-(87 / 100 : ℝ)) := by
    rw [← hcomb]
    exact mul_lt_mul_of_pos_right h2K_lt (rpow_pos_of_pos (exp_pos _) _)
  linarith

/--
The work of de la Bretèche, Ford, and Vandehey [BFV13] implies
$$L(m)^{-1+o(1)}< \epsilon_m < L(m)^{-\sqrt{3}/2+o(1)},$$
where $L(m)=\exp(\sqrt{\log m\log\log m})$. The upper bound follows immediately from their upper
bound as reported in [202] and partial summation.
-/
theorem erdos_1190.variants.upper_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    eps m < scaleL m ^ (-(sqrt 3 / 2) + ε : ℝ) := by
  intro ε hε
  have h1 := eps_lt_scaleL_neg
  have h2 : ∀ᶠ m : ℕ in atTop, 1 < scaleL m := by
    have hll := tendsto_log_log_nat.eventually_gt_atTop (0 : ℝ)
    have hm := eventually_ge_atTop 4
    filter_upwards [hll, hm] with m hllm hm4
    unfold scaleL
    exact one_lt_exp_iff.mpr (sqrt_pos.mpr (mul_pos (log_pos (by exact_mod_cast (by omega : 1 < m))) hllm))
  have hexp_lt : -(87 / 100 : ℝ) < -(sqrt 3 / 2) + ε := by
    have hsq3 : sqrt 3 / 2 < 87 / 100 := by
      have hsq : (sqrt 3 / 2) ^ 2 < (87 / 100 : ℝ) ^ 2 := by
        rw [div_pow, sq_sqrt (by norm_num)]; norm_num
      nlinarith [sqrt_nonneg 3]
    linarith
  filter_upwards [h1, h2] with m hm hsc
  exact hm.trans (rpow_lt_rpow_of_exponent_lt hsc hexp_lt)

/--
He could not even decide whether $\epsilon_m\to 0$ as $m\to \infty$.
-/
theorem erdos_1190.variants.tendsto_zero : Tendsto eps atTop (𝓝 0) := by
  have hT_inf : Tendsto (fun m : ℕ => sqrt (log (m : ℝ) * log (log (m : ℝ)))) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have h1 := tendsto_log_nat.eventually_ge_atTop (max B 0 ^ 2 + 1)
    have h2 := tendsto_log_log_nat.eventually_ge_atTop 1
    rcases Filter.eventually_atTop.mp (h1.and h2) with ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    have ⟨hl, hll⟩ := hN m hm
    have hsq : (max B 0) ^ 2 ≤ log (m : ℝ) * log (log (m : ℝ)) := by nlinarith
    exact (le_max_left B 0).trans (le_sqrt_of_sq_le hsq)
  have hdecay : Tendsto (fun m : ℕ => scaleL m ^ (-(87 / 100 : ℝ))) atTop (𝓝 0) := by
    have heq : (fun m : ℕ => scaleL m ^ (-(87 / 100 : ℝ))) =
        fun m : ℕ => exp (-(87 / 100 : ℝ) * sqrt (log (m : ℝ) * log (log (m : ℝ)))) := by
      ext m; unfold scaleL; rw [← exp_mul]; congr 1; ring
    rw [heq]
    have hneg : Tendsto (fun m : ℕ => -(87 / 100 : ℝ) * sqrt (log (m : ℝ) * log (log (m : ℝ)))) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) hT_inf
    exact tendsto_exp_atBot.comp hneg
  exact squeeze_zero' (Eventually.of_forall eps_nonneg)
    (eps_lt_scaleL_neg.mono (fun _ h => h.le)) hdecay

end Erdos1190
