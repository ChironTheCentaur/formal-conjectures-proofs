/-
Copyright 2026 The Formal Conjectures Authors.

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

open MeasureTheory Filter Asymptotics Set

/-- Say a sequence is lacunary if there exists some $\lambda > 1$ such that
$a_{n+1}/a_n > \lambda$ for all sufficiently large $n$. -/
def IsLacunary (n : ℕ → ℕ) : Prop := ∃ c > (1 : ℝ), ∀ᶠ k in atTop, c * n k < n (k + 1)

namespace Erdos995

/-- The partial sum $S_N(\alpha) = \sum_{k < N} f(\{\alpha n_k\})$. -/
noncomputable def partialSum (n : ℕ → ℕ) (f : ℝ → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, f (Int.fract (α * (n k : ℝ)))

/-! ### Part 1: Rademacher Functions and Exact Dyadic Evaluation -/

private noncomputable abbrev μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private lemma μ₀_eq_Ico : μ₀ = volume.restrict (Ico (0 : ℝ) 1) :=
  (Measure.restrict_congr_set Ico_ae_eq_Icc).symm

private lemma μ₀_eq_Ioc : μ₀ = volume.restrict (Ioc (0 : ℝ) 1) :=
  (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm

private lemma μ₀_univ : μ₀ Set.univ = 1 := by
  simp [μ₀, Real.volume_Icc]

private instance instIsProbabilityMeasure_μ₀ : IsProbabilityMeasure μ₀ :=
  ⟨μ₀_univ⟩

private lemma integral_Icc_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← μ₀_eq_Ioc]

/-- The `m`-th Rademacher function on `ℝ`, 1-periodic with values in `{-1, 1}`. -/
private noncomputable def rademacher (m : ℕ) (x : ℝ) : ℝ :=
  if Int.fract ((2 : ℝ) ^ m * x) < 1 / 2 then 1 else -1

private def signBool (b : Bool) : ℝ := if b then 1 else -1

private lemma signBool_not (b : Bool) : signBool (!b) = -signBool b := by
  cases b <;> simp [signBool]

private lemma signBool_sq (b : Bool) : signBool b ^ 2 = 1 := by
  cases b <;> simp [signBool]

private lemma measurable_fract_real : Measurable (Int.fract : ℝ → ℝ) := by
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (Int.cast_mono.comp Int.floor_mono).measurable
  have hsub : (Int.fract : ℝ → ℝ) = fun x => x - (⌊x⌋ : ℝ) := by
    ext x; rfl
  rw [hsub]
  exact measurable_id.sub hfl

private lemma rademacher_measurable (m : ℕ) : Measurable (rademacher m) := by
  unfold rademacher
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (measurable_fract_real.comp (measurable_const.mul measurable_id))
    measurable_const

private lemma rademacher_abs (m : ℕ) (x : ℝ) : |rademacher m x| = 1 := by
  unfold rademacher
  split_ifs <;> norm_num

private lemma rademacher_fract_two_pow (m e : ℕ) (x : ℝ) :
    rademacher m (Int.fract (x * ((2 ^ e : ℕ) : ℝ))) = rademacher (m + e) x := by
  unfold rademacher
  have hfract : Int.fract ((2 : ℝ) ^ m * Int.fract (x * ((2 ^ e : ℕ) : ℝ))) =
      Int.fract ((2 : ℝ) ^ (m + e) * x) := by
    have hmul : (2 : ℝ) ^ m * Int.fract (x * ((2 ^ e : ℕ) : ℝ)) =
        (2 : ℝ) ^ (m + e) * x - (((2 ^ m : ℕ) : ℤ) * ⌊x * ((2 ^ e : ℕ) : ℝ)⌋ : ℤ) := by
      rw [Int.fract, mul_sub]
      push_cast
      rw [pow_add]
      ring
    rw [hmul, Int.fract_sub_intCast]
  rw [hfract]

private def dyadicIco (M a : ℕ) : Set ℝ :=
  Ico ((a : ℝ) / (2 : ℝ) ^ M) (((a : ℝ) + 1) / (2 : ℝ) ^ M)

private lemma dyadicIco_measurable (M a : ℕ) : MeasurableSet (dyadicIco M a) :=
  measurableSet_Ico

private lemma volume_dyadicIco (M a : ℕ) :
    volume (dyadicIco M a) = ENNReal.ofReal (1 / (2 : ℝ) ^ M) := by
  unfold dyadicIco
  rw [Real.volume_Ico]
  congr 1
  ring

private lemma dyadicIco_disjoint {M a b : ℕ} (hab : a ≠ b) :
    Disjoint (dyadicIco M a) (dyadicIco M b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    have h1 : x < ((a : ℝ) + 1) / (2 : ℝ) ^ M := hxa.2
    have h2 : (b : ℝ) / (2 : ℝ) ^ M ≤ x := hxb.1
    have h3 : ((a : ℝ) + 1) / (2 : ℝ) ^ M ≤ (b : ℝ) / (2 : ℝ) ^ M :=
      div_le_div_of_nonneg_right hle hpos.le
    linarith
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
    have h1 : x < ((b : ℝ) + 1) / (2 : ℝ) ^ M := hxb.2
    have h2 : (a : ℝ) / (2 : ℝ) ^ M ≤ x := hxa.1
    have h3 : ((b : ℝ) + 1) / (2 : ℝ) ^ M ≤ (a : ℝ) / (2 : ℝ) ^ M :=
      div_le_div_of_nonneg_right hle hpos.le
    linarith

private lemma iUnion_dyadicIco (M : ℕ) :
    (⋃ a ∈ Finset.range (2 ^ M), dyadicIco M a) = Ico (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, dyadicIco, Set.mem_Ico]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    constructor
    · exact le_trans (by positivity) h1
    · have ha1 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ M := by
        have : a + 1 ≤ 2 ^ M := ha
        exact_mod_cast this
      exact lt_of_lt_of_le h2 ((div_le_one hpos).mpr ha1)
  · rintro ⟨hx0, hx1⟩
    refine ⟨⌊(2 : ℝ) ^ M * x⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity)]
      have : (2 : ℝ) ^ M * x < (2 : ℝ) ^ M * 1 := mul_lt_mul_of_pos_left hx1 hpos
      simpa using this
    · rw [div_le_iff₀ hpos, mul_comm]
      exact Nat.floor_le (by positivity)
    · rw [lt_div_iff₀ hpos, mul_comm]
      exact Nat.lt_floor_add_one _

/-- Mapping a binary index `a < 2^M` to its `M` binary bits (MSB first). -/
private def natToBits (M a : ℕ) : Fin M → Bool :=
  fun i => decide ((a / 2 ^ (M - 1 - i.1)) % 2 = 0)

/-- Inverse mapping from `Fin M → Bool` to `ℕ`. -/
private def bitsToNat (M : ℕ) (b : Fin M → Bool) : ℕ :=
  ∑ i : Fin M, if b i then 0 else 2 ^ (M - 1 - i.1)

private lemma rademacher_eq_signBool_natToBits {M m a : ℕ} (hm : m < M) {x : ℝ}
    (hx : x ∈ dyadicIco M a) :
    rademacher m x = signBool (natToBits M a ⟨m, hm⟩) := by
  set d := M - 1 - m
  have hM : m + 1 + d = M := by omega
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2M_eq : (2 : ℝ) ^ M = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ d := by
    rw [← pow_add, hM]
  set q := a / 2 ^ d
  have hq_le : q * 2 ^ d ≤ a := Nat.div_mul_le_self a (2 ^ d)
  have hq_gt : a + 1 ≤ (q + 1) * 2 ^ d := by
    have hlt := Nat.lt_mul_div_succ a (by positivity : 0 < 2 ^ d)
    rw [mul_comm] at hlt
    exact hlt
  have hq_lo : (q : ℝ) ≤ (2 : ℝ) ^ (m + 1) * x := by
    have h1 : (a : ℝ) / (2 : ℝ) ^ M ≤ x := hx.1
    rw [h2M_eq] at h1
    have h2 : (a : ℝ) / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (m + 1) * x := by
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have := mul_le_mul_of_nonneg_left h1 hp1.le
      rwa [mul_div_assoc', mul_div_mul_left _ _ hp1.ne'] at this
    have h3 : (q : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ d := by
      rw [le_div_iff₀ h2d_pos]
      exact_mod_cast hq_le
    exact le_trans h3 h2
  have hq_hi : (2 : ℝ) ^ (m + 1) * x < (q : ℝ) + 1 := by
    have h1 : x < ((a : ℝ) + 1) / (2 : ℝ) ^ M := hx.2
    rw [h2M_eq] at h1
    have h2 : (2 : ℝ) ^ (m + 1) * x < ((a : ℝ) + 1) / (2 : ℝ) ^ d := by
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have := mul_lt_mul_of_pos_left h1 hp1
      rwa [mul_div_assoc', mul_div_mul_left _ _ hp1.ne'] at this
    have h3 : ((a : ℝ) + 1) / (2 : ℝ) ^ d ≤ (q : ℝ) + 1 := by
      rw [div_le_iff₀ h2d_pos]
      exact_mod_cast hq_gt
    exact lt_of_lt_of_le h2 h3
  have hpow : (2 : ℝ) ^ (m + 1) * x = 2 * ((2 : ℝ) ^ m * x) := by
    rw [pow_succ]; ring
  rw [hpow] at hq_lo hq_hi
  set p := q / 2
  unfold rademacher signBool natToBits
  dsimp only
  change (if Int.fract ((2 : ℝ) ^ m * x) < 1 / 2 then (1 : ℝ) else -1) =
    if decide (q % 2 = 0) then 1 else -1
  rcases Nat.mod_two_eq_zero_or_one q with hmod | hmod
  · have hq_eq : (q : ℝ) = 2 * (p : ℝ) := by exact_mod_cast (by omega : q = 2 * p)
    have hlo : (p : ℝ) ≤ (2 : ℝ) ^ m * x := by linarith
    have hhi : (2 : ℝ) ^ m * x < (p : ℝ) + 1 / 2 := by linarith
    have hfl : ⌊(2 : ℝ) ^ m * x⌋ = (p : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor
      · exact_mod_cast hlo
      · push_cast; linarith
    have hfr : Int.fract ((2 : ℝ) ^ m * x) < 1 / 2 := by
      rw [Int.fract, hfl]; push_cast; linarith
    simp only [hfr, ↓reduceIte, hmod, decide_true]
  · have hq_eq : (q : ℝ) = 2 * (p : ℝ) + 1 := by exact_mod_cast (by omega : q = 2 * p + 1)
    have hlo : (p : ℝ) + 1 / 2 ≤ (2 : ℝ) ^ m * x := by linarith
    have hhi : (2 : ℝ) ^ m * x < (p : ℝ) + 1 := by linarith
    have hfl : ⌊(2 : ℝ) ^ m * x⌋ = (p : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast; linarith
      · exact_mod_cast hhi
    have hfr : ¬ (Int.fract ((2 : ℝ) ^ m * x) < 1 / 2) := by
      rw [Int.fract, hfl]; push_cast; linarith
    simp only [hfr, ↓reduceIte, hmod, Nat.one_ne_zero, decide_false, Bool.false_eq_true]

private lemma sum_range_two_pow_eq (n : ℕ) : ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

private lemma bitsToNat_lt (M : ℕ) (b : Fin M → Bool) : bitsToNat M b < 2 ^ M := by
  unfold bitsToNat
  have hle : ∑ i : Fin M, (if b i then 0 else 2 ^ (M - 1 - i.1)) ≤
      ∑ i : Fin M, 2 ^ (M - 1 - i.1) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
  have hbij : ∑ i : Fin M, 2 ^ (M - 1 - i.1) = ∑ j ∈ Finset.range M, 2 ^ j := by
    refine Finset.sum_bij (fun (i : Fin M) _ => M - 1 - i.1) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_range]; omega
    · intro i₁ _ i₂ _ h; ext; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨⟨M - 1 - j, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only; omega
    · intro i _; rfl
  have hsum : ∑ i : Fin M, 2 ^ (M - 1 - i.1) = 2 ^ M - 1 := by
    rw [hbij, sum_range_two_pow_eq]
  have hpos : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  omega

private lemma natToBits_bitsToNat (M : ℕ) (b : Fin M → Bool) :
    natToBits M (bitsToNat M b) = b := by
  ext i
  unfold natToBits bitsToNat
  set d := M - 1 - i.1
  have hsplit : ∑ j : Fin M, (if b j then 0 else 2 ^ (M - 1 - j.1)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < i.1),
        if b j then 0 else 2 ^ (M - 1 - j.1)) +
      (if b i then 0 else 2 ^ d) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => i.1 < j.1),
        if b j then 0 else 2 ^ (M - 1 - j.1)) := by
    have h1 : (Finset.univ : Finset (Fin M)) =
        Finset.univ.filter (fun j : Fin M => j.1 < i.1) ∪
        ({i} ∪ Finset.univ.filter (fun j : Fin M => i.1 < j.1)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy j.1 i.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter (fun j : Fin M => j.1 < i.1))
        ({i} ∪ Finset.univ.filter (fun j : Fin M => i.1 < j.1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hj1 hj2
      rcases hj2 with rfl | hj2 <;> omega
    have hd2 : Disjoint ({i} : Finset (Fin M))
        (Finset.univ.filter (fun j : Fin M => i.1 < j.1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_singleton, Finset.mem_filter] at hj1 hj2
      subst hj1; omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
  set hi := ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < i.1),
      if b j then 0 else 2 ^ (M - 1 - j.1)
  set lo := ∑ j ∈ Finset.univ.filter (fun j : Fin M => i.1 < j.1),
      if b j then 0 else 2 ^ (M - 1 - j.1)
  have hlo_lt : lo < 2 ^ d := by
    have hle : lo ≤ ∑ j ∈ Finset.range d, 2 ^ j := by
      have h1 : lo ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => i.1 < j.1),
          2 ^ (M - 1 - j.1) := by
        apply Finset.sum_le_sum; intro j _
        split_ifs
        · exact Nat.zero_le _
        · exact le_rfl
      refine le_trans h1 ?_
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => i.1 < j.1), 2 ^ (M - 1 - j.1) =
          ∑ k ∈ Finset.range d, 2 ^ k := by
        refine Finset.sum_bij (fun (j : Fin M) _ => M - 1 - j.1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_range]; omega
        · intro j₁ _ j₂ _ h; ext; omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨M - 1 - k, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · dsimp only; omega
        · intro j _; rfl
      rw [h2]
    rw [sum_range_two_pow_eq] at hle
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hhi_dvd : 2 ^ (d + 1) ∣ hi := by
    apply Finset.dvd_sum
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    split_ifs
    · exact dvd_zero _
    · exact Nat.pow_dvd_pow 2 (by omega)
  rcases hhi_dvd with ⟨t, ht⟩
  have hdiv : (hi + (if b i then 0 else 2 ^ d) + lo) / 2 ^ d =
      2 * t + (if b i then 0 else 1) := by
    rw [ht]
    have hpow : 2 ^ (d + 1) * t = (2 * t) * 2 ^ d := by rw [pow_succ]; ring
    rw [hpow]
    cases hbi : b i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : 2 * t * 2 ^ d + 2 ^ d + lo = lo + (2 * t + 1) * 2 ^ d := by ring
      rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
    · simp only [↓reduceIte, add_zero]
      rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [hsplit, hdiv]
  cases hbi : b i <;> simp

private lemma bitsToNat_equiv (M : ℕ) :
    Function.Bijective (fun b : Fin M → Bool => (⟨bitsToNat M b, bitsToNat_lt M b⟩ : Fin (2 ^ M))) := by
  have hinj : Function.Injective (fun b : Fin M → Bool =>
      (⟨bitsToNat M b, bitsToNat_lt M b⟩ : Fin (2 ^ M))) := by
    intro b₁ b₂ h
    have hval : bitsToNat M b₁ = bitsToNat M b₂ := congrArg Fin.val h
    have := congrArg (natToBits M) hval
    rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by simp [Fintype.card_pi]⟩

private lemma sum_range_two_pow_eq_sum_bits {α : Type*} [AddCommMonoid α] (M : ℕ)
    (v : (Fin M → Bool) → α) :
    ∑ a ∈ Finset.range (2 ^ M), v (natToBits M a) = ∑ b : Fin M → Bool, v b := by
  symm
  refine Finset.sum_bij (fun b _ => bitsToNat M b) ?_ ?_ ?_ ?_
  · intro b _; exact Finset.mem_range.mpr (bitsToNat_lt M b)
  · intro b₁ _ b₂ _ h
    have := congrArg (natToBits M) h
    rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this
  · intro a ha
    rw [Finset.mem_range] at ha
    obtain ⟨b, hb⟩ := (bitsToNat_equiv M).2 ⟨a, ha⟩
    exact ⟨b, Finset.mem_univ _, congrArg Fin.val hb⟩
  · intro b _; rw [natToBits_bitsToNat]

/-- Integral of a function determined by the first `M` Rademacher bits. -/
private lemma integral_of_bits (M : ℕ) (g : ℝ → ℝ) (v : (Fin M → Bool) → ℝ)
    (hg : ∀ a < 2 ^ M, ∀ x ∈ dyadicIco M a, g x = v (natToBits M a)) :
    ∫ x, g x ∂μ₀ = (1 / (2 : ℝ) ^ M) * ∑ b : Fin M → Bool, v b := by
  rw [μ₀_eq_Ico, ← iUnion_dyadicIco M]
  have hdisj : PairwiseDisjoint (↑(Finset.range (2 ^ M)) : Set ℕ) (dyadicIco M) := by
    intro a _ b _ hab
    exact dyadicIco_disjoint hab
  have hint : ∀ a ∈ Finset.range (2 ^ M), IntegrableOn g (dyadicIco M a) volume := by
    intro a ha
    rw [Finset.mem_range] at ha
    have hcongr : Set.EqOn g (fun _ => v (natToBits M a)) (dyadicIco M a) :=
      fun x hx => hg a ha x hx
    rw [integrableOn_congr_fun hcongr (dyadicIco_measurable M a)]
    exact integrableOn_const (by rw [volume_dyadicIco]; exact ENNReal.ofReal_ne_top)
  rw [integral_biUnion_finset (Finset.range (2 ^ M)) (fun a _ => dyadicIco_measurable M a) hdisj hint]
  have hterm : ∀ a ∈ Finset.range (2 ^ M),
      ∫ x in dyadicIco M a, g x = (1 / (2 : ℝ) ^ M) * v (natToBits M a) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [setIntegral_congr_fun (dyadicIco_measurable M a) (fun x hx => hg a ha x hx),
      setIntegral_const, smul_eq_mul, Measure.real, volume_dyadicIco,
      ENNReal.toReal_ofReal (by positivity)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range_two_pow_eq_sum_bits]

/-- Measure of a set determined by the first `M` Rademacher bits. -/
private lemma measure_of_bits (M : ℕ) (P : ℝ → Prop) (Q : (Fin M → Bool) → Prop)
    [DecidablePred Q]
    (hP : ∀ a < 2 ^ M, ∀ x ∈ dyadicIco M a, P x ↔ Q (natToBits M a)) :
    μ₀ { x | P x } =
      ENNReal.ofReal (((Finset.univ.filter Q).card : ℝ) / (2 : ℝ) ^ M) := by
  rw [μ₀_eq_Ico, Measure.restrict_apply' measurableSet_Ico]
  have hset : { x | P x } ∩ Ico (0 : ℝ) 1 =
      ⋃ a ∈ (Finset.range (2 ^ M)).filter (fun a => Q (natToBits M a)), dyadicIco M a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨hPx, hxIco⟩
      rw [← iUnion_dyadicIco M] at hxIco
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hxIco
      rcases hxIco with ⟨a, ha, hxa⟩
      exact ⟨a, ⟨ha, (hP a ha x hxa).mp hPx⟩, hxa⟩
    · rintro ⟨a, ⟨ha, hQa⟩, hxa⟩
      refine ⟨(hP a ha x hxa).mpr hQa, ?_⟩
      rw [← iUnion_dyadicIco M]
      exact Set.mem_biUnion (Finset.mem_range.mpr ha) hxa
  rw [hset]
  have hdisj : PairwiseDisjoint
      (↑((Finset.range (2 ^ M)).filter (fun a => Q (natToBits M a))) : Set ℕ) (dyadicIco M) := by
    intro a _ b _ hab
    exact dyadicIco_disjoint hab
  rw [measure_biUnion_finset hdisj (fun a _ => dyadicIco_measurable M a)]
  have hcard : ((Finset.range (2 ^ M)).filter (fun a => Q (natToBits M a))).card =
      (Finset.univ.filter Q).card := by
    have h1 := sum_range_two_pow_eq_sum_bits M (fun b => if Q b then (1 : ℕ) else 0)
    simpa [Finset.sum_boole] using h1
  simp only [volume_dyadicIco, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]

/-! ### Part 2: Finite Rademacher Combinatorics (Parseval, Independence, Symmetry, Binomial Tail) -/

private lemma sum_signBool_eq_zero (M : ℕ) (i : Fin M) :
    ∑ b : Fin M → Bool, signBool (b i) = 0 := by
  let flip : (Fin M → Bool) → (Fin M → Bool) := fun b j => if j = i then !(b j) else b j
  have hinv : Function.Involutive flip := by
    intro b; ext j; simp only [flip]; split_ifs <;> simp
  have hsum : ∑ b : Fin M → Bool, signBool (b i) =
      ∑ b : Fin M → Bool, signBool ((flip b) i) :=
    (Fintype.sum_equiv hinv.toPerm _ _ (fun _ => rfl)).symm
  have hneg : ∑ b : Fin M → Bool, signBool ((flip b) i) =
      - ∑ b : Fin M → Bool, signBool (b i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [flip, signBool_not]
  linarith

private lemma sum_signBool_mul_eq_zero (M : ℕ) {i j : Fin M} (hij : i ≠ j) :
    ∑ b : Fin M → Bool, signBool (b i) * signBool (b j) = 0 := by
  let flip : (Fin M → Bool) → (Fin M → Bool) := fun b k => if k = i then !(b k) else b k
  have hinv : Function.Involutive flip := by
    intro b; ext k; simp only [flip]; split_ifs <;> simp
  have hsum : ∑ b : Fin M → Bool, signBool (b i) * signBool (b j) =
      ∑ b : Fin M → Bool, signBool ((flip b) i) * signBool ((flip b) j) :=
    (Fintype.sum_equiv hinv.toPerm _ _ (fun _ => rfl)).symm
  have hneg : ∑ b : Fin M → Bool, signBool ((flip b) i) * signBool ((flip b) j) =
      - ∑ b : Fin M → Bool, signBool (b i) * signBool (b j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hji : j ≠ i := hij.symm
    simp [flip, hji, signBool_not]
  linarith

/-- Parseval identity for finite Rademacher polynomials on `Fin M → Bool`. -/
private lemma sum_sq_rademacher_poly (M : ℕ) (c : Fin M → ℝ) :
    ∑ b : Fin M → Bool, (∑ i : Fin M, c i * signBool (b i)) ^ 2 =
      (2 : ℝ) ^ M * ∑ i : Fin M, (c i) ^ 2 := by
  have hexp : ∀ b : Fin M → Bool,
      (∑ i : Fin M, c i * signBool (b i)) ^ 2 =
        ∑ i : Fin M, ∑ j : Fin M, (c i * c j) * (signBool (b i) * signBool (b j)) := by
    intro b
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin M,
      ∑ b : Fin M → Bool, ∑ j : Fin M, (c i * c j) * (signBool (b i) * signBool (b j)) =
        (2 : ℝ) ^ M * (c i) ^ 2 := by
    intro i
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · simp_rw [← Finset.mul_sum, ← sq, signBool_sq, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp [sq, mul_comm]
    · intro j _ hji
      rw [← Finset.mul_sum, sum_signBool_mul_eq_zero M hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, ← Finset.mul_sum]

private lemma sum_fin_eq_sum_finset {M : ℕ} (S : Finset ℕ) (hM : ∀ m ∈ S, m < M)
    (F : ℕ → ℝ) :
    ∑ i : Fin M, (if i.1 ∈ S then F i.1 else 0) = ∑ m ∈ S, F m := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (i : Fin M) _ => i.1) ?_ ?_ ?_ ?_
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro m hm; exact ⟨⟨m, hM m hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  · intro i _; rfl

private lemma rademacher_sum_eq_bits_poly {M : ℕ} (S : Finset ℕ) (hM : ∀ m ∈ S, m < M)
    (c : ℕ → ℝ) (a : ℕ) {x : ℝ} (hx : x ∈ dyadicIco M a) :
    ∑ m ∈ S, c m * rademacher m x =
      ∑ i : Fin M, (if i.1 ∈ S then c i.1 else 0) * signBool (natToBits M a i) := by
  have h1 : ∑ i : Fin M, (if i.1 ∈ S then c i.1 else 0) * signBool (natToBits M a i) =
      ∑ i : Fin M, if i.1 ∈ S then c i.1 * signBool (natToBits M a i) else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> ring
  rw [h1, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (i : Fin M) _ => i.1) ?_ ?_ ?_ ?_
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro m hm; exact ⟨⟨m, hM m hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  · intro i hi
    have hm : i.1 ∈ S := (Finset.mem_filter.mp hi).2
    rw [rademacher_eq_signBool_natToBits (hM i.1 hm) hx]

/-- Integral of a finite Rademacher linear combination on `μ₀` is `0`. -/
private lemma integral_rademacher_sum (S : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x, (∑ m ∈ S, c m * rademacher m x) ∂μ₀ = 0 := by
  let M := S.sup id + 1
  have hM : ∀ m ∈ S, m < M := fun m hm => Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
  let c' : Fin M → ℝ := fun i => if i.1 ∈ S then c i.1 else 0
  have hrepr : ∀ a < 2 ^ M, ∀ x ∈ dyadicIco M a,
      (∑ m ∈ S, c m * rademacher m x) = ∑ i : Fin M, c' i * signBool (natToBits M a i) :=
    fun a _ _ hx => rademacher_sum_eq_bits_poly S hM c a hx
  rw [integral_of_bits M (fun x => ∑ m ∈ S, c m * rademacher m x)
      (fun b => ∑ i : Fin M, c' i * signBool (b i)) hrepr]
  have hzero : ∑ b : Fin M → Bool, ∑ i : Fin M, c' i * signBool (b i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [← Finset.mul_sum, sum_signBool_eq_zero M i, mul_zero]
  rw [hzero, mul_zero]

/-- Parseval identity for a finite Rademacher linear combination on `μ₀`. -/
private lemma integral_sq_rademacher_sum (S : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x, (∑ m ∈ S, c m * rademacher m x) ^ 2 ∂μ₀ = ∑ m ∈ S, (c m) ^ 2 := by
  let M := S.sup id + 1
  have hM : ∀ m ∈ S, m < M := fun m hm => Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
  let c' : Fin M → ℝ := fun i => if i.1 ∈ S then c i.1 else 0
  have hrepr : ∀ a < 2 ^ M, ∀ x ∈ dyadicIco M a,
      (∑ m ∈ S, c m * rademacher m x) ^ 2 =
        (∑ i : Fin M, c' i * signBool (natToBits M a i)) ^ 2 :=
    fun a _ _ hx => by rw [rademacher_sum_eq_bits_poly S hM c a hx]
  rw [integral_of_bits M (fun x => (∑ m ∈ S, c m * rademacher m x) ^ 2)
      (fun b => (∑ i : Fin M, c' i * signBool (b i)) ^ 2) hrepr, sum_sq_rademacher_poly]
  have h2pos : (2 : ℝ) ^ M ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel_left₀ h2pos]
  have hcsq : ∑ i : Fin M, (c' i) ^ 2 = ∑ i : Fin M, if i.1 ∈ S then (c i.1) ^ 2 else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_); simp only [c']; split_ifs <;> ring
  rw [hcsq, sum_fin_eq_sum_finset S hM (fun m => (c m) ^ 2)]

/-- `eLpNorm` of a finite Rademacher linear combination on `μ₀`. -/
private lemma eLpNorm_rademacher_sum (S : Finset ℕ) (c : ℕ → ℝ) :
    eLpNorm (fun x => ∑ m ∈ S, c m * rademacher m x) 2 μ₀ =
      ENNReal.ofReal (Real.sqrt (∑ m ∈ S, (c m) ^ 2)) := by
  have hmeas : Measurable (fun x => ∑ m ∈ S, c m * rademacher m x) :=
    Finset.measurable_sum S (fun m _ => measurable_const.mul (rademacher_measurable m))
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas.aestronglyMeasurable, eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  have hbound : ∀ x, ‖∑ m ∈ S, c m * rademacher m x‖ ≤ ∑ m ∈ S, |c m| := fun x => by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun m _ => ?_))
    rw [Real.norm_eq_abs, abs_mul, rademacher_abs, mul_one]
  have hint_sq : Integrable (fun x => (∑ m ∈ S, c m * rademacher m x) ^ 2) μ₀ := by
    refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable ((∑ m ∈ S, |c m|) ^ 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
  have hlint : ∫⁻ x, ‖∑ m ∈ S, c m * rademacher m x‖ₑ ^ (2 : ℝ) ∂μ₀ =
      ENNReal.ofReal (∑ m ∈ S, (c m) ^ 2) := by
    have heq : (fun x => ‖∑ m ∈ S, c m * rademacher m x‖ₑ ^ (2 : ℝ)) =
        fun x => ENNReal.ofReal ((∑ m ∈ S, c m * rademacher m x) ^ 2) := by
      ext x
      rw [Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, sq_abs]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ (fun x => sq_nonneg _)),
      integral_sq_rademacher_sum]
  rw [hlint,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.sqrt_eq_rpow]

/-- Exact 2-set independence on `Fin M → Bool`. -/
private lemma card_filter_and_of_disjoint_support {M : ℕ}
    (S₁ S₂ : Finset (Fin M)) (hdisj : Disjoint S₁ S₂)
    (P₁ P₂ : (Fin M → Bool) → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hP₁ : ∀ b₁ b₂, (∀ i ∈ S₁, b₁ i = b₂ i) → (P₁ b₁ ↔ P₁ b₂))
    (hP₂ : ∀ b₁ b₂, (∀ i ∈ S₂, b₁ i = b₂ i) → (P₂ b₁ ↔ P₂ b₂)) :
    (Finset.univ.filter (fun b => P₁ b ∧ P₂ b)).card * 2 ^ M =
      (Finset.univ.filter P₁).card * (Finset.univ.filter P₂).card := by
  let e : (Fin M → Bool) ≃ (({i : Fin M // i ∈ S₁} → Bool) × ({i : Fin M // i ∉ S₁} → Bool)) :=
    Equiv.piEquivPiSubtypeProd (fun i : Fin M => i ∈ S₁) (fun _ => Bool)
  let Q₁ : ({i : Fin M // i ∈ S₁} → Bool) → Prop :=
    fun b₁ => P₁ (e.symm (b₁, fun _ => false))
  let Q₂ : ({i : Fin M // i ∉ S₁} → Bool) → Prop :=
    fun b₂ => P₂ (e.symm (fun _ => false, b₂))
  let _ : DecidablePred Q₁ := fun b₁ => inferInstanceAs (Decidable (P₁ _))
  let _ : DecidablePred Q₂ := fun b₂ => inferInstanceAs (Decidable (P₂ _))
  have hQ₁ : ∀ b : Fin M → Bool, P₁ b ↔ Q₁ (e b).1 := by
    intro b
    apply hP₁
    intro i hi
    have h2 : e.symm ((e b).1, fun _ => false) i = (e b).1 ⟨i, hi⟩ := by
      simp [e, Equiv.piEquivPiSubtypeProd, hi]
    have h3 : (e b).1 ⟨i, hi⟩ = b i := rfl
    rw [h2, h3]
  have hQ₂ : ∀ b : Fin M → Bool, P₂ b ↔ Q₂ (e b).2 := by
    intro b
    apply hP₂
    intro i hi
    have hi' : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
    have h2 : e.symm (fun _ => false, (e b).2) i = (e b).2 ⟨i, hi'⟩ := by
      simp [e, Equiv.piEquivPiSubtypeProd, hi']
    have h3 : (e b).2 ⟨i, hi'⟩ = b i := rfl
    rw [h2, h3]
  have hcard12 : (Finset.univ.filter (fun b => P₁ b ∧ P₂ b)).card =
      (Finset.univ.filter Q₁).card * (Finset.univ.filter Q₂).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ₁ b).mp hb.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ₂ b).mp hb.2⟩⟩
    · intro b₁ _ b₂ _ h; exact e.injective h
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2 ⊢
      exact ⟨(hQ₁ (e.symm p)).mpr (by simpa using hp1),
             (hQ₂ (e.symm p)).mpr (by simpa using hp2)⟩
  have hcard1 : (Finset.univ.filter P₁).card =
      (Finset.univ.filter Q₁).card * Fintype.card ({i : Fin M // i ∉ S₁} → Bool) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ₁ b).mp hb⟩,
        Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ h; exact e.injective h
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 ⊢
      exact (hQ₁ (e.symm p)).mpr (by simpa using hp1)
  have hcard2 : (Finset.univ.filter P₂).card =
      Fintype.card ({i : Fin M // i ∈ S₁} → Bool) * (Finset.univ.filter Q₂).card := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ₂ b).mp hb⟩⟩
    · intro b₁ _ b₂ _ h; exact e.injective h
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp2 ⊢
      exact (hQ₂ (e.symm p)).mpr (by simpa using hp2)
  have htot : Fintype.card ({i : Fin M // i ∈ S₁} → Bool) *
      Fintype.card ({i : Fin M // i ∉ S₁} → Bool) = 2 ^ M := by
    rw [← Fintype.card_prod, ← Fintype.card_congr e]
    simp [Fintype.card_pi]
  rw [hcard12, hcard1, hcard2]
  calc (Finset.univ.filter Q₁).card * (Finset.univ.filter Q₂).card * 2 ^ M
      = (Finset.univ.filter Q₁).card * (Finset.univ.filter Q₂).card *
        (Fintype.card ({i : Fin M // i ∈ S₁} → Bool) *
         Fintype.card ({i : Fin M // i ∉ S₁} → Bool)) := by rw [htot]
    _ = (Finset.univ.filter Q₁).card * Fintype.card ({i : Fin M // i ∉ S₁} → Bool) *
        (Fintype.card ({i : Fin M // i ∈ S₁} → Bool) * (Finset.univ.filter Q₂).card) := by ring

/-- Exact multi-set independence on `Fin M → Bool`. -/
private lemma prob_forall_of_pairwise_disjoint {M : ℕ} (I : Finset ℕ)
    (S : ℕ → Finset (Fin M)) (hdisj : PairwiseDisjoint (↑I : Set ℕ) S)
    (P : ℕ → (Fin M → Bool) → Prop) [∀ s, DecidablePred (P s)]
    (hP : ∀ s ∈ I, ∀ b₁ b₂, (∀ i ∈ S s, b₁ i = b₂ i) → (P s b₁ ↔ P s b₂)) :
    ((Finset.univ.filter (fun b => ∀ s ∈ I, P s b)).card : ℝ) / (2 : ℝ) ^ M =
      ∏ s ∈ I, (((Finset.univ.filter (P s)).card : ℝ) / (2 : ℝ) ^ M) := by
  classical
  induction I using Finset.induction with
  | empty =>
    simp [Fintype.card_pi]
  | @insert s₀ J hs₀ ih =>
    have hdisjJ : PairwiseDisjoint (↑J : Set ℕ) S := by
      intro a ha b hb hab
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ha))
                  (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) hab
    have hPJ : ∀ s ∈ J, ∀ b₁ b₂, (∀ i ∈ S s, b₁ i = b₂ i) → (P s b₁ ↔ P s b₂) :=
      fun s hs => hP s (Finset.mem_insert_of_mem hs)
    have hdisj_union : Disjoint (S s₀) (J.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro s hs
      have hne : s₀ ≠ s := fun h => hs₀ (h ▸ hs)
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self s₀ J))
                  (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hs)) hne
    have hP_tail : ∀ b₁ b₂, (∀ i ∈ J.biUnion S, b₁ i = b₂ i) →
        ((∀ s ∈ J, P s b₁) ↔ (∀ s ∈ J, P s b₂)) := by
      intro b₁ b₂ heq
      constructor <;> intro h s hs
      · exact (hPJ s hs b₁ b₂ (fun i hi => heq i (Finset.mem_biUnion.mpr ⟨s, hs, hi⟩))).mp (h s hs)
      · exact (hPJ s hs b₁ b₂ (fun i hi => heq i (Finset.mem_biUnion.mpr ⟨s, hs, hi⟩))).mpr (h s hs)
    have h2 := card_filter_and_of_disjoint_support (S s₀) (J.biUnion S) hdisj_union
      (P s₀) (fun b => ∀ s ∈ J, P s b) (hP s₀ (Finset.mem_insert_self s₀ J)) hP_tail
    have h2R : ((Finset.univ.filter (fun b => P s₀ b ∧ ∀ s ∈ J, P s b)).card : ℝ) * (2 : ℝ) ^ M =
        ((Finset.univ.filter (P s₀)).card : ℝ) *
        ((Finset.univ.filter (fun b => ∀ s ∈ J, P s b)).card : ℝ) := by
      exact_mod_cast h2
    have hfilt : Finset.univ.filter (fun b => ∀ s ∈ insert s₀ J, P s b) =
        Finset.univ.filter (fun b => P s₀ b ∧ ∀ s ∈ J, P s b) := by
      ext b; simp [Finset.mem_insert]
    rw [hfilt, Finset.prod_insert hs₀, ← ih hdisjJ hPJ]
    have h2pos : (2 : ℝ) ^ M ≠ 0 := by positivity
    field_simp [h2pos]
    linarith

/-- Symmetry: any linear combination of Rademachers is `≥ 0` on at least half of all bit vectors. -/
private lemma card_linear_nonneg_ge_half {M : ℕ} (c : Fin M → ℝ) :
    (1 / 2 : ℝ) ≤
      ((Finset.univ.filter (fun b : Fin M → Bool =>
        0 ≤ ∑ i : Fin M, c i * signBool (b i))).card : ℝ) / (2 : ℝ) ^ M := by
  let neg : (Fin M → Bool) → (Fin M → Bool) := fun b i => !(b i)
  have hinv : Function.Involutive neg := fun b => by ext i; simp [neg]
  let A := Finset.univ.filter (fun b : Fin M → Bool => 0 ≤ ∑ i : Fin M, c i * signBool (b i))
  let B := Finset.univ.filter (fun b : Fin M → Bool => 0 ≤ ∑ i : Fin M, c i * signBool (neg b i))
  have hcardB : B.card = A.card := by
    refine Finset.card_bij (fun b _ => neg b) ?_ ?_ ?_
    · intro b hb; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
    · intro b₁ _ b₂ _ h; exact hinv.injective h
    · intro b hb
      refine ⟨neg b, ?_, hinv b⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rwa [hinv b]
  have hcover : (Finset.univ : Finset (Fin M → Bool)) ⊆ A ∪ B := by
    intro b _
    rw [Finset.mem_union]
    have hneg : ∑ i : Fin M, c i * signBool (neg b i) = - ∑ i : Fin M, c i * signBool (b i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [neg, signBool_not]
    by_cases h : 0 ≤ ∑ i : Fin M, c i * signBool (b i)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hle : 2 ^ M ≤ 2 * A.card := by
    have h1 : (Finset.univ : Finset (Fin M → Bool)).card ≤ (A ∪ B).card :=
      Finset.card_le_card hcover
    have h2 : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
    have h3 : (Finset.univ : Finset (Fin M → Bool)).card = 2 ^ M := by simp [Fintype.card_pi]
    omega
  have hleR : (2 : ℝ) ^ M ≤ 2 * (A.card : ℝ) := by exact_mod_cast hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
  linarith

/-- Elementary inequality `Real.exp (-2 * u) ≤ 1 - u` for `0 ≤ u ≤ 1 / 2`. -/
private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hsum : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hprod : 1 ≤ Real.exp (2 * u) * (1 - u) := by
    have h1 : 1 ≤ (1 + 2 * u + 2 * u ^ 2) * (1 - u) := by
      nlinarith [sq_nonneg u]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hsum (by linarith))
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
  have hexp_pos : 0 < Real.exp (2 * u) := Real.exp_pos _
  rwa [inv_le_iff_one_le_mul₀' hexp_pos]

/-- Telescoping ratio for central-shifted binomial coefficients. -/
private lemma choose_shift_eq_mul_prod (m j k : ℕ) (hjk : j + k ≤ m) :
    (Nat.choose (2 * m) (m + j + k) : ℝ) =
      (Nat.choose (2 * m) (m + j) : ℝ) *
        ∏ i ∈ Finset.range k, (((m - j - i : ℕ) : ℝ) / ((m + j + i + 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
    have hstep : (m + j + k + 1) * Nat.choose (2 * m) (m + j + k + 1) =
        (m - j - k) * Nat.choose (2 * m) (m + j + k) := by
      have hsub : 2 * m - (m + j + k) = m - j - k := by omega
      have h2 := (Nat.choose_succ_right_eq (2 * m) (m + j + k)).symm
      rw [hsub] at h2
      linarith
    have hstepR : ((m + j + k + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) (m + j + k + 1) : ℝ) =
        ((m - j - k : ℕ) : ℝ) * (Nat.choose (2 * m) (m + j + k) : ℝ) := by
      exact_mod_cast hstep
    have hden : ((m + j + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show m + j + (k + 1) = m + j + k + 1 by omega]
    field_simp [hden]
    linarith

/-- Number of bit vectors in `Fin n → Bool` with exactly `r` `true` entries is `choose n r`. -/
private lemma card_bits_with_count (n r : ℕ) :
    (Finset.univ.filter (fun b : Fin n → Bool =>
      (Finset.univ.filter (fun i : Fin n => b i = true)).card = r)).card =
      Nat.choose n r := by
  have h1 : (Finset.powersetCard r (Finset.univ : Finset (Fin n))).card = Nat.choose n r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← h1]
  refine Finset.card_bij (fun b _ => Finset.univ.filter (fun i : Fin n => b i = true)) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb⟩
  · intro b₁ _ b₂ _ h
    ext i
    have hi := Finset.ext_iff.mp h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all
  · intro A hA
    rcases Finset.mem_powersetCard.mp hA with ⟨_, hcard⟩
    let b : Fin n → Bool := fun i => decide (i ∈ A)
    have hfilt : Finset.univ.filter (fun i : Fin n => b i = true) = A := by
      ext i; simp [b]
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfilt]; exact hcard⟩, hfilt⟩

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

/-- Sum of signs on `Fin (2 * m) → Bool` expressed via the count of `true` bits. -/
private lemma sum_signBool_eq_two_mul_count_sub (m : ℕ) (b : Fin (2 * m) → Bool) :
    ∑ i : Fin (2 * m), signBool (b i) =
      2 * ((Finset.univ.filter (fun i : Fin (2 * m) => b i = true)).card : ℝ) - (2 * m : ℝ) := by
  have hsplit : ∑ i : Fin (2 * m), signBool (b i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => b i = true), (1 : ℝ)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => b i ≠ true), (-1 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) => b i = true)]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [signBool, hi]
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [signBool, hi]
  rw [hsplit]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have hcards : (Finset.univ.filter (fun i : Fin (2 * m) => b i = true)).card +
      (Finset.univ.filter (fun i : Fin (2 * m) => b i ≠ true)).card = 2 * m := by
    simpa [Fintype.card_fin] using card_filter_add_not (Finset.univ : Finset (Fin (2 * m)))
      (fun i => b i = true)
  have hcardsR : ((Finset.univ.filter (fun i : Fin (2 * m) => b i = true)).card : ℝ) +
      ((Finset.univ.filter (fun i : Fin (2 * m) => b i ≠ true)).card : ℝ) = (2 * m : ℝ) := by
    exact_mod_cast hcards
  linarith

/-- Elementary Gaussian-type lower tail bound for `2 * m` fair Rademacher coin flips. -/
private lemma rademacher_tail_lower_bound_fin {m : ℕ} {T : ℝ}
    (hm_pos : 1 ≤ m) (hT : 2 ≤ T) (hm : 16 * (T + 3) ^ 2 ≤ (m : ℝ)) :
    (1 / 4 : ℝ) * Real.exp (-16 * T ^ 2) ≤
      ((Finset.univ.filter (fun b : Fin (2 * m) → Bool =>
        2 * T * Real.sqrt m ≤ ∑ i : Fin (2 * m), signBool (b i))).card : ℝ) /
        (2 : ℝ) ^ (2 * m) := by
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hsqrt_ge : 4 * (T + 3) ≤ Real.sqrt (m : ℝ) := by
    have h1 : (4 * (T + 3)) ^ 2 ≤ (m : ℝ) := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by linarith)] at h2
  let X : (Fin (2 * m) → Bool) → ℝ := fun b => ∑ i : Fin (2 * m), signBool (b i)
  have hvar : ∑ b : Fin (2 * m) → Bool, (X b) ^ 2 = (2 : ℝ) ^ (2 * m) * (2 * m : ℝ) := by
    have h := sum_sq_rademacher_poly (2 * m) (fun _ => (1 : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  let A := Finset.univ.filter (fun b : Fin (2 * m) → Bool => |X b| < 2 * Real.sqrt m)
  have hA_card : (2 : ℝ) ^ (2 * m) / 2 ≤ (A.card : ℝ) := by
    let Ac := Finset.univ.filter (fun b : Fin (2 * m) → Bool => ¬ |X b| < 2 * Real.sqrt m)
    have hAc_le : (4 * (m : ℝ)) * (Ac.card : ℝ) ≤ ∑ b : Fin (2 * m) → Bool, (X b) ^ 2 := by
      calc (4 * (m : ℝ)) * (Ac.card : ℝ)
          = ∑ _b ∈ Ac, (4 * (m : ℝ)) := by simp [mul_comm]
        _ ≤ ∑ b ∈ Ac, (X b) ^ 2 := by
            refine Finset.sum_le_sum (fun b hb => ?_)
            simp only [Ac, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb
            have hsq := pow_le_pow_left₀ (by positivity) hb 2
            rw [sq_abs] at hsq
            have h4m : (2 * Real.sqrt m) ^ 2 = 4 * (m : ℝ) := by
              rw [mul_pow, Real.sq_sqrt hmR_pos.le]; ring
            linarith
        _ ≤ ∑ b : Fin (2 * m) → Bool, (X b) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    rw [hvar] at hAc_le
    have hAc_bound : (Ac.card : ℝ) ≤ (2 : ℝ) ^ (2 * m) / 2 := by nlinarith
    have hsum_card : (A.card : ℝ) + (Ac.card : ℝ) = (2 : ℝ) ^ (2 * m) := by
      have h := card_filter_add_not (Finset.univ : Finset (Fin (2 * m) → Bool))
        (fun b => |X b| < 2 * Real.sqrt m)
      have htot : (Finset.univ : Finset (Fin (2 * m) → Bool)).card = 2 ^ (2 * m) := by
        simp [Fintype.card_pi]
      rw [htot] at h
      exact_mod_cast h
    linarith
  let B := Finset.univ.filter (fun b : Fin (2 * m) → Bool => 0 ≤ X b ∧ X b < 2 * Real.sqrt m)
  have hB_card : (2 : ℝ) ^ (2 * m) / 4 ≤ (B.card : ℝ) := by
    let neg : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool) := fun b i => !(b i)
    have hinv : Function.Involutive neg := fun b => by ext i; simp [neg]
    have hXneg : ∀ b, X (neg b) = - X b := fun b => by
      simp only [X, neg, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => signBool_not (b i))
    let Bneg := Finset.univ.filter (fun b : Fin (2 * m) → Bool =>
      0 ≤ X (neg b) ∧ X (neg b) < 2 * Real.sqrt m)
    have hBneg_card : Bneg.card = B.card := by
      refine Finset.card_bij (fun b _ => neg b) ?_ ?_ ?_
      · intro b hb; simp only [B, Bneg, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
      · intro b₁ _ b₂ _ h; exact hinv.injective h
      · intro b hb
        refine ⟨neg b, ?_, hinv b⟩
        simp only [B, Bneg, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rwa [hinv b]
    have hsub : A ⊆ B ∪ Bneg := by
      intro b hb
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, abs_lt] at hb
      rw [Finset.mem_union]
      by_cases h0 : 0 ≤ X b
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hb.2⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hXneg]; linarith,
          by rw [hXneg]; linarith⟩)
    have hle : A.card ≤ 2 * B.card := by
      calc A.card ≤ (B ∪ Bneg).card := Finset.card_le_card hsub
        _ ≤ B.card + Bneg.card := Finset.card_union_le _ _
        _ = 2 * B.card := by omega
    have hleR : (A.card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hle
    linarith
  set J := Nat.ceil (Real.sqrt (m : ℝ))
  set k := Nat.ceil (T * Real.sqrt (m : ℝ))
  have hB_le_sum : (B.card : ℝ) ≤ ∑ j ∈ Finset.range J, (Nat.choose (2 * m) (m + j) : ℝ) := by
    have hsub : B ⊆ (Finset.range J).biUnion (fun j =>
        Finset.univ.filter (fun b : Fin (2 * m) → Bool =>
          (Finset.univ.filter (fun i : Fin (2 * m) => b i = true)).card = m + j)) := by
      intro b hb
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      set c := (Finset.univ.filter (fun i : Fin (2 * m) => b i = true)).card
      have hXb : X b = 2 * (c : ℝ) - (2 * m : ℝ) := sum_signBool_eq_two_mul_count_sub m b
      have hc_ge : m ≤ c := by
        have : (m : ℝ) ≤ (c : ℝ) := by linarith
        exact_mod_cast this
      refine Finset.mem_biUnion.mpr ⟨c - m, ?_, ?_⟩
      · rw [Finset.mem_range, Nat.lt_ceil]
        have hcm : ((c - m : ℕ) : ℝ) = (c : ℝ) - (m : ℝ) := Nat.cast_sub hc_ge
        linarith
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    have hcard_le : B.card ≤ ∑ j ∈ Finset.range J, Nat.choose (2 * m) (m + j) := by
      calc B.card ≤ ((Finset.range J).biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.range J, (Finset.univ.filter (fun b : Fin (2 * m) → Bool =>
              (Finset.univ.filter (fun i : Fin (2 * m) => b i = true)).card = m + j)).card :=
            Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.range J, Nat.choose (2 * m) (m + j) := by
            refine Finset.sum_congr rfl (fun j _ => card_bits_with_count (2 * m) (m + j))
    exact_mod_cast hcard_le
  have hJ_le : (J : ℝ) ≤ Real.sqrt m + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hk_ge : T * Real.sqrt m ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ T * Real.sqrt m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hJk_le : (J : ℝ) + (k : ℝ) ≤ (T + 2) * Real.sqrt m := by nlinarith
  have h4Jk : 4 * (J + k) ≤ m := by
    have h4JkR : (4 * ((J + k : ℕ) : ℝ)) ≤ (m : ℝ) := by
      push_cast
      have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hmR_pos.le
      nlinarith
    exact_mod_cast h4JkR
  have hexp_bound : 4 * (k : ℝ) * ((J : ℝ) + (k : ℝ)) / (m : ℝ) ≤ 16 * T ^ 2 := by
    have hk_le2 : (k : ℝ) ≤ (3 / 2) * T * Real.sqrt m := by nlinarith
    have hJk_le2 : (J : ℝ) + (k : ℝ) ≤ 2 * T * Real.sqrt m := by nlinarith
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hmR_pos.le
    rw [div_le_iff₀ hmR_pos]
    nlinarith
  have hshift_term : ∀ j ∈ Finset.range J,
      Real.exp (-16 * T ^ 2) * (Nat.choose (2 * m) (m + j) : ℝ) ≤
        (Nat.choose (2 * m) (m + j + k) : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [choose_shift_eq_mul_prod m j k (by omega), mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hfactor : ∀ i ∈ Finset.range k,
        Real.exp (-4 * ((J : ℝ) + (k : ℝ)) / (m : ℝ)) ≤
          ((m - j - i : ℕ) : ℝ) / ((m + j + i + 1 : ℕ) : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      set u := (2 * (j : ℝ) + 2 * (i : ℝ) + 1) / ((m : ℝ) + (j : ℝ) + (i : ℝ) + 1)
      have hden_pos : (0 : ℝ) < (m : ℝ) + (j : ℝ) + (i : ℝ) + 1 := by positivity
      have hquot : ((m - j - i : ℕ) : ℝ) / ((m + j + i + 1 : ℕ) : ℝ) = 1 - u := by
        have hsub : ((m - j - i : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) - (i : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [hsub]
        push_cast
        simp only [u]
        field_simp [hden_pos.ne']
        ring
      have hu_nonneg : 0 ≤ u := by positivity
      have hu_le : u ≤ 2 * ((J : ℝ) + (k : ℝ)) / (m : ℝ) := by
        have hj1 : (j : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast hj
        have hi1 : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hi
        have hnum : 2 * (j : ℝ) + 2 * (i : ℝ) + 1 ≤ 2 * ((J : ℝ) + (k : ℝ)) := by linarith
        have h1 : u ≤ (2 * ((J : ℝ) + (k : ℝ))) / ((m : ℝ) + (j : ℝ) + (i : ℝ) + 1) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
        have h2 : (2 * ((J : ℝ) + (k : ℝ))) / ((m : ℝ) + (j : ℝ) + (i : ℝ) + 1) ≤
            (2 * ((J : ℝ) + (k : ℝ))) / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hmR_pos (by linarith)
        exact le_trans h1 h2
      have hu_half : u ≤ 1 / 2 := by
        have h4JkR : 4 * ((J : ℝ) + (k : ℝ)) ≤ (m : ℝ) := by exact_mod_cast h4Jk
        have : 2 * ((J : ℝ) + (k : ℝ)) / (m : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hmR_pos (by norm_num)]; linarith
        exact le_trans hu_le this
      have h2u : -4 * ((J : ℝ) + (k : ℝ)) / (m : ℝ) ≤ -2 * u := by
        have heq : -4 * ((J : ℝ) + (k : ℝ)) / (m : ℝ) =
            -2 * (2 * ((J : ℝ) + (k : ℝ)) / (m : ℝ)) := by ring
        linarith
      rw [hquot]
      calc Real.exp (-4 * ((J : ℝ) + (k : ℝ)) / (m : ℝ))
          ≤ Real.exp (-2 * u) := Real.exp_le_exp.mpr h2u
        _ ≤ 1 - u := exp_neg_two_mul_le_one_sub hu_nonneg hu_half
    have hprod_ge : ∏ _i ∈ Finset.range k, Real.exp (-4 * ((J : ℝ) + (k : ℝ)) / (m : ℝ)) ≤
        ∏ i ∈ Finset.range k, (((m - j - i : ℕ) : ℝ) / ((m + j + i + 1 : ℕ) : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hfactor
    rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul] at hprod_ge
    refine le_trans ?_ hprod_ge
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (-4 * ((J : ℝ) + (k : ℝ)) / (m : ℝ)) =
        -(4 * (k : ℝ) * ((J : ℝ) + (k : ℝ)) / (m : ℝ)) := by ring
    linarith
  have hsum_le_tail : ∑ j ∈ Finset.range J, (Nat.choose (2 * m) (m + j + k) : ℝ) ≤
      ((Finset.univ.filter (fun b : Fin (2 * m) → Bool =>
        2 * T * Real.sqrt m ≤ X b)).card : ℝ) := by
    have hdisj : PairwiseDisjoint (↑(Finset.range J) : Set ℕ) (fun j =>
        Finset.univ.filter (fun b : Fin (2 * m) → Bool =>
          (Finset.univ.filter (fun i : Fin (2 * m) => b i = true)).card = m + j + k)) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      omega
    have hsub : (Finset.range J).biUnion (fun j =>
        Finset.univ.filter (fun b : Fin (2 * m) → Bool =>
          (Finset.univ.filter (fun i : Fin (2 * m) => b i = true)).card = m + j + k)) ⊆
        Finset.univ.filter (fun b : Fin (2 * m) → Bool => 2 * T * Real.sqrt m ≤ X b) := by
      intro b hb
      rcases Finset.mem_biUnion.mp hb with ⟨j, _, hbj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbj ⊢
      have hXb : X b = 2 * ((m + j + k : ℕ) : ℝ) - (2 * m : ℝ) := by
        rw [← hbj]; exact sum_signBool_eq_two_mul_count_sub m b
      push_cast at hXb
      linarith
    have hcard_eq : ((Finset.range J).biUnion (fun j =>
        Finset.univ.filter (fun b : Fin (2 * m) → Bool =>
          (Finset.univ.filter (fun i : Fin (2 * m) => b i = true)).card = m + j + k))).card =
        ∑ j ∈ Finset.range J, Nat.choose (2 * m) (m + j + k) := by
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl (fun j _ => card_bits_with_count (2 * m) (m + j + k))
    have hle : ∑ j ∈ Finset.range J, Nat.choose (2 * m) (m + j + k) ≤
        (Finset.univ.filter (fun b : Fin (2 * m) → Bool => 2 * T * Real.sqrt m ≤ X b)).card := by
      rw [← hcard_eq]
      exact Finset.card_le_card hsub
    exact_mod_cast hle
  have hcomb : Real.exp (-16 * T ^ 2) * ((2 : ℝ) ^ (2 * m) / 4) ≤
      ((Finset.univ.filter (fun b : Fin (2 * m) → Bool =>
        2 * T * Real.sqrt m ≤ X b)).card : ℝ) := by
    calc Real.exp (-16 * T ^ 2) * ((2 : ℝ) ^ (2 * m) / 4)
        ≤ Real.exp (-16 * T ^ 2) * (B.card : ℝ) :=
          mul_le_mul_of_nonneg_left hB_card (Real.exp_pos _).le
      _ ≤ Real.exp (-16 * T ^ 2) * ∑ j ∈ Finset.range J, (Nat.choose (2 * m) (m + j) : ℝ) :=
          mul_le_mul_of_nonneg_left hB_le_sum (Real.exp_pos _).le
      _ = ∑ j ∈ Finset.range J, Real.exp (-16 * T ^ 2) * (Nat.choose (2 * m) (m + j) : ℝ) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range J, (Nat.choose (2 * m) (m + j + k) : ℝ) :=
          Finset.sum_le_sum hshift_term
      _ ≤ _ := hsum_le_tail
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  rw [le_div_iff₀ h2pos]
  linarith

/-- Lift `rademacher_tail_lower_bound_fin` to any subset `S : Finset (Fin M)` of card `2 * m`. -/
private lemma rademacher_tail_lower_bound_subset {M m : ℕ} {T : ℝ}
    (S : Finset (Fin M)) (hS : S.card = 2 * m)
    (hm_pos : 1 ≤ m) (hT : 2 ≤ T) (hm : 16 * (T + 3) ^ 2 ≤ (m : ℝ)) :
    (1 / 4 : ℝ) * Real.exp (-16 * T ^ 2) ≤
      ((Finset.univ.filter (fun b : Fin M → Bool =>
        2 * T * Real.sqrt m ≤ ∑ i ∈ S, signBool (b i))).card : ℝ) / (2 : ℝ) ^ M := by
  let e : (Fin M → Bool) ≃ (({i : Fin M // i ∈ S} → Bool) × ({i : Fin M // i ∉ S} → Bool)) :=
    Equiv.piEquivPiSubtypeProd (fun i : Fin M => i ∈ S) (fun _ => Bool)
  let eS : {i : Fin M // i ∈ S} ≃ Fin (2 * m) :=
    (Fintype.equivFinOfCardEq (by simp [hS]))
  have hsum_eq : ∀ b : Fin M → Bool,
      ∑ i ∈ S, signBool (b i) = ∑ j : Fin (2 * m), signBool ((e b).1 (eS.symm j)) := by
    intro b
    refine Finset.sum_bij (fun i hi => eS ⟨i, hi⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have := eS.injective h
      exact congrArg Subtype.val this
    · intro j _
      exact ⟨(eS.symm j).1, (eS.symm j).2, by simp⟩
    · intro i hi
      simp only [Equiv.symm_apply_apply]
      rfl
  let Q : (Fin (2 * m) → Bool) → Prop :=
    fun c => 2 * T * Real.sqrt m ≤ ∑ j : Fin (2 * m), signBool (c j)
  let e1 : ({i : Fin M // i ∈ S} → Bool) ≃ (Fin (2 * m) → Bool) :=
    Equiv.arrowCongr eS (Equiv.refl Bool)
  have hcard_eq : (Finset.univ.filter (fun b : Fin M → Bool =>
      2 * T * Real.sqrt m ≤ ∑ i ∈ S, signBool (b i))).card =
      (Finset.univ.filter Q).card * Fintype.card ({i : Fin M // i ∉ S} → Bool) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun b _ => (e1 (e b).1, (e b).2)) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      simpa [Q, e1, hsum_eq b] using hb
    · intro b₁ _ b₂ _ h
      have h1 : (e b₁).1 = (e b₂).1 := e1.injective (Prod.mk.inj h).1
      have h2 : (e b₁).2 = (e b₂).2 := (Prod.mk.inj h).2
      exact e.injective (Prod.ext h1 h2)
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
      refine ⟨e.symm (e1.symm p.1, p.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 ⊢
        rw [hsum_eq]
        simpa [Q, e1] using hp1
      · simp
  have htot : (2 : ℝ) ^ M =
      (2 : ℝ) ^ (2 * m) * (Fintype.card ({i : Fin M // i ∉ S} → Bool) : ℝ) := by
    have h1 : Fintype.card (Fin M → Bool) =
        Fintype.card ({i : Fin M // i ∈ S} → Bool) *
        Fintype.card ({i : Fin M // i ∉ S} → Bool) := by
      rw [← Fintype.card_prod]; exact Fintype.card_congr e
    have h2 : Fintype.card ({i : Fin M // i ∈ S} → Bool) = 2 ^ (2 * m) := by
      rw [Fintype.card_congr e1]; simp [Fintype.card_pi]
    have h3 : Fintype.card (Fin M → Bool) = 2 ^ M := by simp [Fintype.card_pi]
    rw [h3, h2] at h1
    exact_mod_cast h1
  rw [hcard_eq, Nat.cast_mul, htot]
  have hpos_compl : (0 : ℝ) < (Fintype.card ({i : Fin M // i ∉ S} → Bool) : ℝ) := by
    rw [Fintype.card_pi]; positivity
  rw [mul_div_mul_right _ _ hpos_compl.ne']
  exact rademacher_tail_lower_bound_fin hm_pos hT hm

/-! ### Part 3: Recursive Block Parameters and the Lacunary Sequence -/

private structure StageState where
  W : ℕ
  K0 : ℕ
  Lprev : ℕ
  A0 : ℕ

private def stageExp (r : ℕ) (st : StageState) : ℕ :=
  2 * (100 * (r + 1) * st.W) ^ (r + 1) + st.Lprev + st.K0 + 2 * r + 400

private def stageM (r : ℕ) (st : StageState) : ℕ :=
  2 ^ (stageExp r st)

private def stageQ (r : ℕ) (st : StageState) : ℕ :=
  (stageM r st) ^ 4

private def stageK (r : ℕ) (st : StageState) (s : ℕ) : ℕ :=
  (stageQ r st + 1) ^ s * (st.K0 + st.Lprev) - st.Lprev

private def stageB (r : ℕ) (st : StageState) (s : ℕ) : ℕ :=
  stageQ r st * (stageK r st s + st.Lprev)

private def stageEnd (r : ℕ) (st : StageState) : ℕ :=
  stageK r st (stageM r st)

private def stageL (r : ℕ) (st : StageState) : ℕ :=
  4 * stageEnd r st

private def nextState (r : ℕ) (st : StageState) : StageState where
  W := max (2 * st.W) (2 * (stageM r st) ^ 2)
  K0 := stageEnd r st
  Lprev := stageL r st
  A0 := st.A0 + stageM r st * (2 * stageL r st)

private def stSeq : ℕ → StageState
  | 0 => ⟨1, 0, 1, 0⟩
  | r + 1 => nextState r (stSeq r)

private def Wp (r : ℕ) : ℕ := (stSeq r).W
private def K0p (r : ℕ) : ℕ := (stSeq r).K0
private def Lprevp (r : ℕ) : ℕ := (stSeq r).Lprev
private def A0p (r : ℕ) : ℕ := (stSeq r).A0
private def Eexpp (r : ℕ) : ℕ := stageExp r (stSeq r)
private def Mp (r : ℕ) : ℕ := stageM r (stSeq r)
private def Qp (r : ℕ) : ℕ := stageQ r (stSeq r)
private def Kp (r s : ℕ) : ℕ := stageK r (stSeq r) s
private def Bp (r s : ℕ) : ℕ := stageB r (stSeq r) s
private def Np (r s : ℕ) : ℕ := Kp r (s + 1)
private def mHalfp (r : ℕ) : ℕ := stageEnd r (stSeq r)
private def Lp (r : ℕ) : ℕ := stageL r (stSeq r)
private def Ap (r s : ℕ) : ℕ := A0p r + s * (2 * Lp r)

private lemma Eexpp_ge (r : ℕ) : 2 * r + 400 ≤ Eexpp r := by
  unfold Eexpp stageExp; omega

private lemma Mp_ge_pow (r : ℕ) : 2 ^ (2 * r + 400) ≤ Mp r :=
  Nat.pow_le_pow_right (by norm_num) (Eexpp_ge r)

private lemma Mp_ge_100 (r : ℕ) : 100 ≤ Mp r := by
  have h1 := Mp_ge_pow r
  have h2 : 100 ≤ 2 ^ 7 := by norm_num
  have h3 : 2 ^ 7 ≤ 2 ^ (2 * r + 400) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma K0p_add_Lprevp_le_Mp (r : ℕ) : K0p r + Lprevp r ≤ Mp r := by
  have h1 : K0p r + Lprevp r ≤ Eexpp r := by unfold K0p Lprevp Eexpp stageExp; omega
  have h2 : Eexpp r < 2 ^ Eexpp r := Nat.lt_two_pow_self
  change K0p r + Lprevp r ≤ 2 ^ Eexpp r
  exact le_trans h1 h2.le

private lemma Wp_pos (r : ℕ) : 1 ≤ Wp r := by
  induction r with
  | zero => simp [Wp, stSeq]
  | succ r ih =>
    have : 2 * Wp r ≤ Wp (r + 1) := le_max_left _ _
    omega

private lemma Wp_succ_ge_two_mul (r : ℕ) : 2 * Wp r ≤ Wp (r + 1) := le_max_left _ _

private lemma Wp_succ_ge_two_Mp_sq (r : ℕ) : 2 * (Mp r) ^ 2 ≤ Wp (r + 1) := le_max_right _ _

private lemma K0p_succ (r : ℕ) : K0p (r + 1) = mHalfp r := by
  simp only [K0p, stSeq, nextState, mHalfp]

private lemma Lprevp_succ (r : ℕ) : Lprevp (r + 1) = Lp r := by
  simp only [Lprevp, stSeq, nextState, Lp]

private lemma A0p_succ (r : ℕ) : A0p (r + 1) = A0p r + Mp r * (2 * Lp r) := by
  simp only [A0p, stSeq, nextState, Mp, Lp]

private lemma mHalfp_eq_Kp (r : ℕ) : mHalfp r = Kp r (Mp r) := rfl

private lemma Lp_eq (r : ℕ) : Lp r = 4 * mHalfp r := rfl

private lemma Qp_eq (r : ℕ) : Qp r = (Mp r) ^ 4 := rfl

private lemma Bp_eq (r s : ℕ) : Bp r s = Qp r * (Kp r s + Lprevp r) := rfl

private lemma Mp_eq_two_pow (r : ℕ) : Mp r = 2 ^ Eexpp r := rfl

private lemma Eexpp_ge_target_pow (r : ℕ) : 2 * (100 * (r + 1) * Wp r) ^ (r + 1) ≤ Eexpp r := by
  unfold Eexpp stageExp Wp; omega

private lemma K0p_zero : K0p 0 = 0 := rfl

private lemma Wp_zero : Wp 0 = 1 := rfl

private lemma Lprevp_zero : Lprevp 0 = 1 := rfl

private lemma Ap_eq (r s : ℕ) : Ap r s = A0p r + s * (2 * Lp r) := rfl

private lemma Np_eq (r s : ℕ) : Np r s = Kp r (s + 1) := rfl

private lemma Kp_add_Lprevp_eq (r s : ℕ) :
    Kp r s + Lprevp r = (Qp r + 1) ^ s * (K0p r + Lprevp r) := by
  change ((Qp r + 1) ^ s * (K0p r + Lprevp r) - Lprevp r) + Lprevp r =
    (Qp r + 1) ^ s * (K0p r + Lprevp r)
  have h1 : 1 ≤ (Qp r + 1) ^ s := Nat.one_le_pow s _ (by omega)
  have hle : Lprevp r ≤ (Qp r + 1) ^ s * (K0p r + Lprevp r) :=
    calc Lprevp r = 1 * Lprevp r := (one_mul _).symm
      _ ≤ (Qp r + 1) ^ s * (K0p r + Lprevp r) := Nat.mul_le_mul h1 (by omega)
  exact Nat.sub_add_cancel hle

attribute [irreducible] stageExp stageM stageQ stageK stageB stageEnd stageL nextState stSeq
  Wp K0p Lprevp A0p Eexpp Mp Qp Kp Bp Np mHalfp Lp Ap

private lemma Qp_pos (r : ℕ) : 1 ≤ Qp r := by
  rw [Qp_eq]
  exact Nat.one_le_pow 4 (Mp r) (by have := Mp_ge_100 r; omega)

private lemma Kp_zero (r : ℕ) : Kp r 0 = K0p r := by
  have h := Kp_add_Lprevp_eq r 0
  simp only [pow_zero, one_mul] at h
  omega

private lemma Kp_succ (r s : ℕ) : Kp r (s + 1) = Kp r s + Bp r s := by
  have h1 := Kp_add_Lprevp_eq r (s + 1)
  have h0 := Kp_add_Lprevp_eq r s
  have hB : Bp r s = Qp r * (Kp r s + Lprevp r) := Bp_eq r s
  rw [pow_succ', mul_assoc, ← h0] at h1
  have hmul : (Qp r + 1) * (Kp r s + Lprevp r) =
      Kp r s + Qp r * (Kp r s + Lprevp r) + Lprevp r := by ring
  rw [hmul, ← hB] at h1
  omega

private lemma Lprevp_pos (r : ℕ) : 1 ≤ Lprevp r := by
  induction r with
  | zero => rw [Lprevp_zero]
  | succ r ih =>
    rw [Lprevp_succ, Lp_eq, mHalfp_eq_Kp]
    have hM1 : 1 ≤ Mp r := by have := Mp_ge_100 r; omega
    have hQ : 1 ≤ Qp r := Qp_pos r
    have hpow : 2 ≤ (Qp r + 1) ^ Mp r :=
      calc 2 ≤ Qp r + 1 := by omega
        _ = (Qp r + 1) ^ 1 := (pow_one _).symm
        _ ≤ (Qp r + 1) ^ Mp r := Nat.pow_le_pow_right (by omega) hM1
    have hKM := Kp_add_Lprevp_eq r (Mp r)
    have h2 : 2 * Lprevp r ≤ (Qp r + 1) ^ Mp r * (K0p r + Lprevp r) :=
      Nat.mul_le_mul hpow (by omega)
    omega

private lemma Bp_pos (r s : ℕ) : 1 ≤ Bp r s := by
  rw [Bp_eq]
  have hQ : 1 ≤ Qp r := Qp_pos r
  have hL : 1 ≤ Lprevp r := Lprevp_pos r
  exact Nat.mul_pos hQ (by omega)

private lemma Bp_ge_100_pow_4 (r s : ℕ) : 100 ^ 4 ≤ Bp r s := by
  rw [Bp_eq, Qp_eq]
  have hM : 100 ≤ Mp r := Mp_ge_100 r
  have hL : 1 ≤ Lprevp r := Lprevp_pos r
  have hQ : 100 ^ 4 ≤ (Mp r) ^ 4 := Nat.pow_le_pow_left hM 4
  calc 100 ^ 4 = 100 ^ 4 * 1 := (mul_one _).symm
    _ ≤ (Mp r) ^ 4 * (Kp r s + Lprevp r) := Nat.mul_le_mul hQ (by omega)

private lemma Kp_strictMono (r : ℕ) : StrictMono (Kp r) :=
  strictMono_nat_of_lt_succ (fun s => by rw [Kp_succ]; have := Bp_pos r s; omega)

private lemma K0p_strictMono : StrictMono K0p :=
  strictMono_nat_of_lt_succ (fun r => by
    rw [K0p_succ, mHalfp_eq_Kp, ← Kp_zero r]
    exact Kp_strictMono r (by have := Mp_ge_100 r; omega))

private lemma mHalfp_ge_Bp {r s : ℕ} (hs : s < Mp r) : Bp r s ≤ mHalfp r := by
  rw [mHalfp_eq_Kp]
  have h1 : Kp r (s + 1) ≤ Kp r (Mp r) := (Kp_strictMono r).monotone hs
  rw [Kp_succ] at h1
  omega

private lemma Lp_ge_Lprevp (r : ℕ) : Lprevp r ≤ Lp r := by
  rw [Lp_eq]
  have h0 : Bp r 0 ≤ mHalfp r := mHalfp_ge_Bp (by have := Mp_ge_100 r; omega)
  have hB0 : Lprevp r ≤ Bp r 0 := by
    rw [Bp_eq]
    have hQ : 1 ≤ Qp r := Qp_pos r
    calc Lprevp r = 1 * Lprevp r := (one_mul _).symm
      _ ≤ Qp r * (Kp r 0 + Lprevp r) := Nat.mul_le_mul hQ (by omega)
  omega

private lemma Lprevp_mono : Monotone Lprevp :=
  monotone_nat_of_le_succ (fun r => by rw [Lprevp_succ]; exact Lp_ge_Lprevp r)

private lemma Lp_le_Lprevp_of_lt {r' r : ℕ} (h : r' < r) : Lp r' ≤ Lprevp r := by
  rw [← Lprevp_succ r']
  exact Lprevp_mono h

private lemma Np_le_Mp_pow {r s : ℕ} (hs : s < Mp r) :
    Np r s ≤ (Mp r) ^ (6 * Mp r) := by
  have h1 : Np r s ≤ (Qp r + 1) ^ (s + 1) * (K0p r + Lprevp r) := by
    rw [Np_eq]
    have := Kp_add_Lprevp_eq r (s + 1)
    omega
  have hQ1 : Qp r + 1 ≤ (Mp r) ^ 5 := by
    rw [Qp_eq]
    have hM : 100 ≤ Mp r := Mp_ge_100 r
    have h5 : (Mp r) ^ 5 = (Mp r) ^ 4 * Mp r := by ring
    have h4 : 1 ≤ (Mp r) ^ 4 := Nat.one_le_pow 4 (Mp r) (by omega)
    nlinarith
  have h2 : (Qp r + 1) ^ (s + 1) ≤ ((Mp r) ^ 5) ^ (Mp r) := by
    calc (Qp r + 1) ^ (s + 1)
        ≤ ((Mp r) ^ 5) ^ (s + 1) := Nat.pow_le_pow_left hQ1 _
      _ ≤ ((Mp r) ^ 5) ^ (Mp r) :=
          Nat.pow_le_pow_right (Nat.one_le_pow 5 (Mp r) (by have := Mp_ge_100 r; omega)) hs
  have h3 : K0p r + Lprevp r ≤ Mp r := K0p_add_Lprevp_le_Mp r
  have hM : 100 ≤ Mp r := Mp_ge_100 r
  calc Np r s ≤ ((Mp r) ^ 5) ^ (Mp r) * Mp r := le_trans h1 (Nat.mul_le_mul h2 h3)
    _ = (Mp r) ^ (5 * Mp r + 1) := by rw [← pow_mul, pow_succ]
    _ ≤ (Mp r) ^ (6 * Mp r) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2) ≤ 2 := by
    have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact hexp1
    nlinarith [Real.exp_pos (1 / 2)]
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private lemma log_Mp_ge_half_Eexpp (r : ℕ) : (Eexpp r : ℝ) / 2 ≤ Real.log (Mp r : ℝ) := by
  have hM : (Mp r : ℝ) = (2 : ℝ) ^ (Eexpp r) := by rw [Mp_eq_two_pow]; norm_cast
  rw [hM, Real.log_pow]
  nlinarith [half_le_log_two]

private lemma log_Mp_ge_200 (r : ℕ) : (200 : ℝ) ≤ Real.log (Mp r : ℝ) := by
  have h1 : (400 : ℝ) ≤ (Eexpp r : ℝ) := by
    have := Eexpp_ge r; exact_mod_cast (show 400 ≤ Eexpp r by omega)
  linarith [log_Mp_ge_half_Eexpp r]

private lemma log_Mp_ge_target_pow (r : ℕ) :
    ((100 * (r + 1) * Wp r : ℕ) : ℝ) ^ (r + 1) ≤ Real.log (Mp r : ℝ) := by
  have h1R : 2 * ((100 * (r + 1) * Wp r : ℕ) : ℝ) ^ (r + 1) ≤ (Eexpp r : ℝ) := by
    exact_mod_cast Eexpp_ge_target_pow r
  linarith [log_Mp_ge_half_Eexpp r]

private lemma log_log_Np_bounds {r s : ℕ} (hs : s < Mp r) :
    1 ≤ Real.log (Real.log (Np r s : ℝ)) ∧
    Real.log (Real.log (Np r s : ℝ)) ≤ 3 * Real.log (Mp r : ℝ) := by
  have hN_ge : (100 ^ 4 : ℝ) ≤ (Np r s : ℝ) := by
    have h1 : 100 ^ 4 ≤ Np r s := by
      rw [Np_eq, Kp_succ]; have := Bp_ge_100_pow_4 r s; omega
    exact_mod_cast h1
  have hN_pos : (0 : ℝ) < (Np r s : ℝ) := by linarith
  have hlogN_ge_e : Real.exp 1 ≤ Real.log (Np r s : ℝ) := by
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp2 : Real.exp (Real.exp 1) ≤ (Np r s : ℝ) := by
      have h1 : Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr hexp1.le
      have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (Real.exp 1) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le hexp1.le 3
      linarith
    have := Real.log_le_log (Real.exp_pos _) hexp2
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log (Np r s : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hlogN_ge_e
  constructor
  · have := Real.log_le_log (Real.exp_pos 1) hlogN_ge_e
    rwa [Real.log_exp] at this
  · have hN_le : (Np r s : ℝ) ≤ (Mp r : ℝ) ^ (6 * Mp r) := by exact_mod_cast Np_le_Mp_pow hs
    have hM_ge : (100 : ℝ) ≤ (Mp r : ℝ) := by exact_mod_cast Mp_ge_100 r
    have hM_pos : (0 : ℝ) < (Mp r : ℝ) := by linarith
    have hlogN_le : Real.log (Np r s : ℝ) ≤ (Mp r : ℝ) ^ 3 := by
      have h1 : Real.log (Np r s : ℝ) ≤ Real.log ((Mp r : ℝ) ^ (6 * Mp r)) :=
        Real.log_le_log hN_pos hN_le
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
      have hlogM_le : Real.log (Mp r : ℝ) ≤ (Mp r : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hM_pos]
      have h6sq : 6 * (Mp r : ℝ) ^ 2 ≤ (Mp r : ℝ) ^ 3 := by
        have h3 : (Mp r : ℝ) ^ 3 = (Mp r : ℝ) ^ 2 * (Mp r : ℝ) := by ring
        nlinarith [sq_nonneg (Mp r : ℝ)]
      have hmul : 6 * (Mp r : ℝ) * Real.log (Mp r : ℝ) ≤ 6 * (Mp r : ℝ) ^ 2 := by
        nlinarith
      linarith
    have h2 : Real.log (Real.log (Np r s : ℝ)) ≤ Real.log ((Mp r : ℝ) ^ 3) :=
      Real.log_le_log hlogN_pos hlogN_le
    rw [Real.log_pow] at h2
    simpa using h2

/-- Stage and sub-block locator for an index `k : ℕ`. -/
private lemma exists_K0p_gt (k : ℕ) : ∃ r, k < K0p r :=
  ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k) (K0p_strictMono.id_le (k + 1))⟩

private lemma exists_Kp_gt (r k : ℕ) : ∃ s, k < Kp r s :=
  ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k) ((Kp_strictMono r).id_le (k + 1))⟩

private noncomputable def stageOf (k : ℕ) : ℕ :=
  Nat.find (exists_K0p_gt k) - 1

private noncomputable def subBlockOf (r k : ℕ) : ℕ :=
  Nat.find (exists_Kp_gt r k) - 1

private lemma stageOf_spec (k : ℕ) : K0p (stageOf k) ≤ k ∧ k < K0p (stageOf k + 1) := by
  set t := Nat.find (exists_K0p_gt k)
  have ht : k < K0p t := Nat.find_spec (exists_K0p_gt k)
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, K0p_zero] at ht
    omega
  have hprev : ¬ (k < K0p (t - 1)) := Nat.find_min (exists_K0p_gt k) (by omega)
  have hsucc : t - 1 + 1 = t := by omega
  change K0p (t - 1) ≤ k ∧ k < K0p (t - 1 + 1)
  rw [hsucc]
  exact ⟨by omega, ht⟩

private lemma stageOf_unique {k r : ℕ} (h1 : K0p r ≤ k) (h2 : k < K0p (r + 1)) :
    stageOf k = r := by
  have hs := stageOf_spec k
  rcases lt_trichotomy (stageOf k) r with hlt | heq | hgt
  · have : K0p (stageOf k + 1) ≤ K0p r := K0p_strictMono.monotone hlt
    omega
  · exact heq
  · have : K0p (r + 1) ≤ K0p (stageOf k) := K0p_strictMono.monotone hgt
    omega

private lemma subBlockOf_spec {r k : ℕ} (hk : K0p r ≤ k) :
    Kp r (subBlockOf r k) ≤ k ∧ k < Kp r (subBlockOf r k + 1) := by
  set t := Nat.find (exists_Kp_gt r k)
  have ht : k < Kp r t := Nat.find_spec (exists_Kp_gt r k)
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, Kp_zero] at ht
    omega
  have hprev : ¬ (k < Kp r (t - 1)) := Nat.find_min (exists_Kp_gt r k) (by omega)
  have hsucc : t - 1 + 1 = t := by omega
  change Kp r (t - 1) ≤ k ∧ k < Kp r (t - 1 + 1)
  rw [hsucc]
  exact ⟨by omega, ht⟩

private lemma subBlockOf_unique {r k s : ℕ} (h1 : Kp r s ≤ k) (h2 : k < Kp r (s + 1)) :
    subBlockOf r k = s := by
  have hk0 : K0p r ≤ k := le_trans (by rw [← Kp_zero r]; exact (Kp_strictMono r).monotone (Nat.zero_le s)) h1
  have hs := subBlockOf_spec hk0
  rcases lt_trichotomy (subBlockOf r k) s with hlt | heq | hgt
  · have : Kp r (subBlockOf r k + 1) ≤ Kp r s := (Kp_strictMono r).monotone hlt
    omega
  · exact heq
  · have : Kp r (s + 1) ≤ Kp r (subBlockOf r k) := (Kp_strictMono r).monotone hgt
    omega

private noncomputable def expSeq (k : ℕ) : ℕ :=
  let r := stageOf k
  let s := subBlockOf r k
  Ap r s + (k - Kp r s)

private lemma expSeq_on_block {r s i : ℕ} (hs : s < Mp r) (hi : i < Bp r s) :
    expSeq (Kp r s + i) = Ap r s + i := by
  have hk1 : K0p r ≤ Kp r s + i := by
    have : K0p r ≤ Kp r s := by rw [← Kp_zero r]; exact (Kp_strictMono r).monotone (Nat.zero_le s)
    omega
  have hk2 : Kp r s + i < K0p (r + 1) := by
    have h1 : Kp r s + i < Kp r (s + 1) := by rw [Kp_succ]; omega
    have h2 : Kp r (s + 1) ≤ Kp r (Mp r) := (Kp_strictMono r).monotone hs
    rw [K0p_succ, mHalfp_eq_Kp]; omega
  have hr : stageOf (Kp r s + i) = r := stageOf_unique hk1 hk2
  have hsub : subBlockOf r (Kp r s + i) = s := subBlockOf_unique (by omega) (by rw [Kp_succ]; omega)
  dsimp only [expSeq]
  rw [hr, hsub]
  omega

private lemma expSeq_strictMono : StrictMono expSeq := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  set r := stageOf k
  have hr : K0p r ≤ k ∧ k < K0p (r + 1) := stageOf_spec k
  set s := subBlockOf r k
  have hs : Kp r s ≤ k ∧ k < Kp r (s + 1) := subBlockOf_spec hr.1
  have hs_lt : s < Mp r := by
    by_contra hge
    have h1 : Kp r (Mp r) ≤ Kp r s := (Kp_strictMono r).monotone (by omega)
    have h2 : K0p (r + 1) = Kp r (Mp r) := by rw [K0p_succ, mHalfp_eq_Kp]
    omega
  have hB_lt_2L : Bp r s < 2 * Lp r := by
    have h1 : Bp r s ≤ mHalfp r := mHalfp_ge_Bp hs_lt
    have h2 : Lp r = 4 * mHalfp r := Lp_eq r
    have h3 : 1 ≤ Bp r s := Bp_pos r s
    omega
  have hexp_k : expSeq k = Ap r s + (k - Kp r s) := rfl
  by_cases hsame : k + 1 < Kp r (s + 1)
  · have h1 : expSeq (k + 1) = Ap r s + (k + 1 - Kp r s) := by
      have hi : k + 1 - Kp r s < Bp r s := by rw [Kp_succ] at hsame; omega
      have hblk := expSeq_on_block hs_lt hi
      have hadd : Kp r s + (k + 1 - Kp r s) = k + 1 := by omega
      rwa [hadd] at hblk
    rw [hexp_k, h1]
    omega
  · have hkeq : k + 1 = Kp r (s + 1) := by omega
    have hk_lt_end : expSeq k < Ap r s + 2 * Lp r := by
      rw [hexp_k]
      have : k - Kp r s < Bp r s := by rw [Kp_succ] at hs; omega
      omega
    by_cases hnext_s : s + 1 < Mp r
    · have h1 : expSeq (k + 1) = Ap r (s + 1) := by
        have := expSeq_on_block hnext_s (Bp_pos r (s + 1))
        simpa [hkeq] using this
      rw [h1]
      have hA : Ap r (s + 1) = Ap r s + 2 * Lp r := by rw [Ap_eq, Ap_eq]; ring
      omega
    · have hs_eq : s + 1 = Mp r := by omega
      have hkeq' : k + 1 = Kp (r + 1) 0 := by
        rw [Kp_zero, K0p_succ, mHalfp_eq_Kp, hkeq, hs_eq]
      have h1 : expSeq (k + 1) = Ap (r + 1) 0 := by
        have := expSeq_on_block (by have := Mp_ge_100 (r + 1); omega : 0 < Mp (r + 1))
          (Bp_pos (r + 1) 0)
        simpa [hkeq'] using this
      rw [h1]
      have hA : Ap (r + 1) 0 = Ap r s + 2 * Lp r := by
        rw [Ap_eq, Ap_eq, A0p_succ, ← hs_eq]
        ring
      omega

private noncomputable def nSeq (k : ℕ) : ℕ := 2 ^ (expSeq k)

private lemma nSeq_isLacunary : IsLacunary nSeq := by
  refine ⟨3 / 2, by norm_num, Filter.Eventually.of_forall (fun k => ?_)⟩
  have hlt : expSeq k + 1 ≤ expSeq (k + 1) := expSeq_strictMono (Nat.lt_succ_self k)
  have hpow : 2 * nSeq k ≤ nSeq (k + 1) := by
    unfold nSeq
    calc 2 * 2 ^ expSeq k = 2 ^ (expSeq k + 1) := by rw [pow_succ']
      _ ≤ 2 ^ expSeq (k + 1) := Nat.pow_le_pow_right (by norm_num) hlt
  have hpos : (0 : ℝ) < (nSeq k : ℝ) := by unfold nSeq; positivity
  have hpowR : 2 * (nSeq k : ℝ) ≤ (nSeq (k + 1) : ℝ) := by exact_mod_cast hpow
  linarith

/-! ### Part 4: The Function `f`, `L²` Summability, and Measure Bounds -/

private noncomputable def wp (r : ℕ) : ℝ := 1 / (Wp r : ℝ)

private lemma wp_pos (r : ℕ) : 0 < wp r := by
  unfold wp; have := Wp_pos r; positivity

private lemma wp_succ_le_half (r : ℕ) : wp (r + 1) ≤ wp r / 2 := by
  unfold wp
  have h1 : (2 : ℝ) * (Wp r : ℝ) ≤ (Wp (r + 1) : ℝ) := by exact_mod_cast Wp_succ_ge_two_mul r
  have hp1 : (0 : ℝ) < (Wp r : ℝ) := by have := Wp_pos r; positivity
  have hp2 : (0 : ℝ) < (Wp (r + 1) : ℝ) := by have := Wp_pos (r + 1); positivity
  rw [div_div, div_le_div_iff₀ hp2 (by positivity)]
  linarith

private lemma wp_le_half_pow (r : ℕ) : wp r ≤ (1 / 2 : ℝ) ^ r := by
  induction r with
  | zero => simp [wp, Wp_zero]
  | succ r ih =>
    calc wp (r + 1) ≤ wp r / 2 := wp_succ_le_half r
      _ ≤ (1 / 2 : ℝ) ^ r / 2 := by linarith
      _ = (1 / 2 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring

private lemma wp_shift_le (r k : ℕ) : wp (k + r) ≤ wp r * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) + r = (k + r) + 1 by omega]
    calc wp (k + r + 1) ≤ wp (k + r) / 2 := wp_succ_le_half (k + r)
      _ ≤ wp r * (1 / 2 : ℝ) ^ k / 2 := by linarith
      _ = wp r * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma summable_wp : Summable wp :=
  Summable.of_nonneg_of_le (fun r => (wp_pos r).le) wp_le_half_pow
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma tsum_wp_le_two : ∑' r, wp r ≤ 2 := by
  have hgeo : ∑' r : ℕ, (1 / 2 : ℝ) ^ r = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [← hgeo]
  exact Summable.tsum_le_tsum wp_le_half_pow summable_wp
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma tsum_wp_tail_le (r : ℕ) :
    ∑' k, wp (k + (r + 1)) ≤ 1 / (Mp r : ℝ) ^ 2 := by
  have hbound : ∑' k, wp (k + (r + 1)) ≤ ∑' k, wp (r + 1) * (1 / 2 : ℝ) ^ k := by
    refine Summable.tsum_le_tsum (fun k => wp_shift_le (r + 1) k) ?_ ?_
    · exact (summable_nat_add_iff (r + 1)).mpr summable_wp
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hbound
  have htwo : wp (r + 1) * (1 - 1 / 2 : ℝ)⁻¹ = 2 * wp (r + 1) := by ring
  rw [htwo] at hbound
  refine le_trans hbound ?_
  unfold wp
  have hW : 2 * (Mp r : ℝ) ^ 2 ≤ (Wp (r + 1) : ℝ) := by exact_mod_cast Wp_succ_ge_two_Mp_sq r
  have hMpos : (0 : ℝ) < (Mp r : ℝ) ^ 2 := by have := Mp_ge_100 r; positivity
  have hWpos : (0 : ℝ) < (Wp (r + 1) : ℝ) := by have := Wp_pos (r + 1); positivity
  rw [mul_one_div, div_le_div_iff₀ hWpos hMpos]
  linarith

/-- The `r`-th Rademacher block function `f_r(x) = L_r^{-1/2} ∑_{j < L_r} r_j(x)`. -/
private noncomputable def fPiece (r : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt (Lp r : ℝ)) * ∑ j ∈ Finset.range (Lp r), rademacher j x

/-- Our target mean-zero `L²([0, 1])` function `f(x) = ∑' r, w_r * f_r(x)`. -/
private noncomputable def fFunc (x : ℝ) : ℝ :=
  ∑' r, wp r * fPiece r x

private lemma Lp_pos (r : ℕ) : 1 ≤ Lp r := by
  have := Lprevp_pos (r + 1); rwa [Lprevp_succ] at this

private lemma fPiece_shift (r e : ℕ) (x : ℝ) :
    fPiece r (Int.fract (x * ((2 ^ e : ℕ) : ℝ))) =
      ∑ m ∈ (Finset.range (Lp r)).image (· + e),
        (1 / Real.sqrt (Lp r : ℝ)) * rademacher m x := by
  unfold fPiece
  rw [Finset.mul_sum]
  rw [Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [rademacher_fract_two_pow]

private lemma fPiece_shift_measurable (r e : ℕ) :
    Measurable (fun x => fPiece r (Int.fract (x * ((2 ^ e : ℕ) : ℝ)))) := by
  have heq : (fun x => fPiece r (Int.fract (x * ((2 ^ e : ℕ) : ℝ)))) =
      fun x => ∑ m ∈ (Finset.range (Lp r)).image (· + e),
        (1 / Real.sqrt (Lp r : ℝ)) * rademacher m x := by
    ext x; exact fPiece_shift r e x
  rw [heq]
  exact Finset.measurable_sum _ (fun m _ => measurable_const.mul (rademacher_measurable m))

private lemma fPiece_measurable (r : ℕ) : Measurable (fPiece r) := by
  unfold fPiece
  exact measurable_const.mul (Finset.measurable_sum _ (fun j _ => rademacher_measurable j))

private lemma fPiece_integral_zero (r : ℕ) : ∫ x, fPiece r x ∂μ₀ = 0 := by
  have heq : fPiece r = fun x => ∑ m ∈ Finset.range (Lp r),
      (1 / Real.sqrt (Lp r : ℝ)) * rademacher m x := by
    ext x; unfold fPiece; rw [Finset.mul_sum]
  rw [heq]
  exact integral_rademacher_sum _ _

private lemma fPiece_eLpNorm_one (r : ℕ) : eLpNorm (fPiece r) 2 μ₀ = 1 := by
  have heq : fPiece r = fun x => ∑ m ∈ Finset.range (Lp r),
      (1 / Real.sqrt (Lp r : ℝ)) * rademacher m x := by
    ext x; unfold fPiece; rw [Finset.mul_sum]
  rw [heq, eLpNorm_rademacher_sum]
  have hLpos : (0 : ℝ) < (Lp r : ℝ) := by have := Lp_pos r; positivity
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, inv_pow,
    Real.sq_sqrt hLpos.le]
  rw [mul_inv_cancel₀ hLpos.ne', Real.sqrt_one, ENNReal.ofReal_one]

private lemma fPiece_shift_eLpNorm_one (r e : ℕ) :
    eLpNorm (fun x => fPiece r (Int.fract (x * ((2 ^ e : ℕ) : ℝ)))) 2 μ₀ = 1 := by
  have heq : (fun x => fPiece r (Int.fract (x * ((2 ^ e : ℕ) : ℝ)))) =
      fun x => ∑ m ∈ (Finset.range (Lp r)).image (· + e),
        (1 / Real.sqrt (Lp r : ℝ)) * rademacher m x := by
    ext x; exact fPiece_shift r e x
  rw [heq, eLpNorm_rademacher_sum]
  have hcard : ((Finset.range (Lp r)).image (· + e)).card = Lp r := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hLpos : (0 : ℝ) < (Lp r : ℝ) := by have := Lp_pos r; positivity
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, one_div, inv_pow, Real.sq_sqrt hLpos.le]
  rw [mul_inv_cancel₀ hLpos.ne', Real.sqrt_one, ENNReal.ofReal_one]

private lemma eLpNorm_const_mul (c : ℝ) (f : ℝ → ℝ) :
    eLpNorm (fun x => c * f x) 2 μ₀ = ‖c‖ₑ * eLpNorm f 2 μ₀ := by
  have h : (fun x => c * f x) = c • f := rfl
  rw [h, eLpNorm_const_smul]

private lemma eLpNorm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    eLpNorm (fun x => ∑ i ∈ s, f i x) 2 μ₀ ≤ ∑ i ∈ s, eLpNorm (f i) 2 μ₀ := by
  have h : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  rw [h]
  exact eLpNorm_sum_le (by norm_num)

/-- Reusable `L²(μ₀)` countable-sum lemma (a.e. summability, `MemLp 2`, norm bound, integral). -/
private lemma l2_tsum_props (g : ℕ → ℝ → ℝ) (a : ℕ → ℝ)
    (hmeas : ∀ r, Measurable (g r))
    (ha : ∀ r, 0 ≤ a r)
    (hsum : Summable a)
    (hnorm : ∀ r, eLpNorm (g r) 2 μ₀ ≤ ENNReal.ofReal (a r)) :
    (∀ᵐ x ∂μ₀, Summable (fun r => g r x)) ∧
    MemLp (fun x => ∑' r, g r x) 2 μ₀ ∧
    eLpNorm (fun x => ∑' r, g r x) 2 μ₀ ≤ ENNReal.ofReal (∑' r, a r) ∧
    ∫ x, (∑' r, g r x) ∂μ₀ = ∑' r, ∫ x, g r x ∂μ₀ := by
  have hl1 : ∀ r, ∫⁻ x, ‖g r x‖ₑ ∂μ₀ ≤ ENNReal.ofReal (a r) := fun r => by
    have h1 : ∫⁻ x, ‖g r x‖ₑ ∂μ₀ = eLpNorm (g r) 1 μ₀ :=
      (eLpNorm_one_eq_lintegral_enorm (hmeas r).aestronglyMeasurable).symm
    rw [h1]
    have h2 : eLpNorm (g r) 1 μ₀ ≤ eLpNorm (g r) 2 μ₀ :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ENNReal) ≤ 2)
    exact le_trans h2 (hnorm r)
  have htsum_l1_le : ∑' r, ∫⁻ x, ‖g r x‖ₑ ∂μ₀ ≤ ENNReal.ofReal (∑' r, a r) := by
    calc ∑' r, ∫⁻ x, ‖g r x‖ₑ ∂μ₀
        ≤ ∑' r, ENNReal.ofReal (a r) := ENNReal.tsum_le_tsum hl1
      _ = ENNReal.ofReal (∑' r, a r) := (ENNReal.ofReal_tsum_of_nonneg ha hsum).symm
  have htsum_l1_ne_top : ∑' r, ∫⁻ x, ‖g r x‖ₑ ∂μ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_l1_le
  have hlint_tsum : ∫⁻ x, ∑' r, ‖g r x‖ₑ ∂μ₀ ≠ ⊤ := by
    rwa [lintegral_tsum (fun r => (hmeas r).enorm.aemeasurable)]
  have hae_fin : ∀ᵐ x ∂μ₀, ∑' r, ‖g r x‖ₑ < ⊤ :=
    ae_lt_top (Measurable.tsum (fun r => (hmeas r).enorm)) hlint_tsum
  have hae_sum : ∀ᵐ x ∂μ₀, Summable (fun r => g r x) := by
    filter_upwards [hae_fin] with x hx
    have hnn : Summable (fun r => ‖g r x‖₊) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne
    have h1 : Summable (fun r => ‖g r x‖) := NNReal.summable_coe.mpr hnn
    exact h1.of_norm
  let S : ℕ → ℝ → ℝ := fun K x => ∑ r ∈ Finset.range K, g r x
  have hS_meas : ∀ K, Measurable (S K) := fun K =>
    Finset.measurable_sum _ (fun r _ => hmeas r)
  have hS_norm : ∀ K, eLpNorm (S K) 2 μ₀ ≤ ENNReal.ofReal (∑' r, a r) := fun K => by
    calc eLpNorm (S K) 2 μ₀
        ≤ ∑ r ∈ Finset.range K, eLpNorm (g r) 2 μ₀ := eLpNorm_finset_sum_le (Finset.range K) g
      _ ≤ ∑ r ∈ Finset.range K, ENNReal.ofReal (a r) := Finset.sum_le_sum (fun r _ => hnorm r)
      _ = ENNReal.ofReal (∑ r ∈ Finset.range K, a r) :=
          (ENNReal.ofReal_sum_of_nonneg (fun r _ => ha r)).symm
      _ ≤ ENNReal.ofReal (∑' r, a r) :=
          ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum (Finset.range K) (fun r _ => ha r))
  have hae_tendsto : ∀ᵐ x ∂μ₀, Tendsto (fun K => S K x) atTop (nhds (∑' r, g r x)) := by
    filter_upwards [hae_sum] with x hx
    exact hx.hasSum.tendsto_sum_nat
  have haesm : AEStronglyMeasurable (fun x => ∑' r, g r x) μ₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun K => (hS_meas K).aestronglyMeasurable) hae_tendsto
  have hnorm_tsum : eLpNorm (fun x => ∑' r, g r x) 2 μ₀ ≤ ENNReal.ofReal (∑' r, a r) := by
    have hliminf := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
      (fun K => (hS_meas K).aestronglyMeasurable)
      (fun x => ∑' r, g r x) haesm hae_tendsto
    refine le_trans hliminf ?_
    exact Filter.liminf_le_of_le (by isBoundedDefault) (fun b hb => by
      rcases hb.exists with ⟨K, hK⟩
      exact le_trans hK (hS_norm K))
  have hmem : MemLp (fun x => ∑' r, g r x) 2 μ₀ :=
    lt_of_le_of_lt hnorm_tsum ENNReal.ofReal_lt_top
  have hint : ∫ x, (∑' r, g r x) ∂μ₀ = ∑' r, ∫ x, g r x ∂μ₀ :=
    integral_tsum (fun r => (hmeas r).aestronglyMeasurable) htsum_l1_ne_top
  exact ⟨hae_sum, hmem, hnorm_tsum, hint⟩

private lemma fFunc_memLp : MemLp fFunc 2 μ₀ := by
  have h := l2_tsum_props (fun r x => wp r * fPiece r x) wp
    (fun r => measurable_const.mul (fPiece_measurable r))
    (fun r => (wp_pos r).le) summable_wp
    (fun r => by
      rw [eLpNorm_const_mul, fPiece_eLpNorm_one, mul_one, Real.enorm_eq_ofReal (wp_pos r).le])
  exact h.2.1

private lemma fFunc_integral_zero : ∫ x in (0 : ℝ)..1, fFunc x = 0 := by
  rw [integral_Icc_eq_intervalIntegral]
  unfold fFunc
  have h := l2_tsum_props (fun r x => wp r * fPiece r x) wp
    (fun r => measurable_const.mul (fPiece_measurable r))
    (fun r => (wp_pos r).le) summable_wp
    (fun r => by
      rw [eLpNorm_const_mul, fPiece_eLpNorm_one, mul_one, Real.enorm_eq_ofReal (wp_pos r).le])
  rw [h.2.2.2]
  have hzero : ∀ r, ∫ x, wp r * fPiece r x ∂μ₀ = 0 := fun r => by
    rw [integral_const_mul, fPiece_integral_zero, mul_zero]
  simp [hzero]

private lemma fFunc_shift_props (e : ℕ) :
    (∀ᵐ x ∂μ₀, Summable (fun r => wp r * fPiece r (Int.fract (x * ((2 ^ e : ℕ) : ℝ))))) ∧
    AEStronglyMeasurable (fun x => fFunc (Int.fract (x * ((2 ^ e : ℕ) : ℝ)))) μ₀ ∧
    eLpNorm (fun x => fFunc (Int.fract (x * ((2 ^ e : ℕ) : ℝ)))) 2 μ₀ ≤ ENNReal.ofReal 2 := by
  have h := l2_tsum_props (fun r x => wp r * fPiece r (Int.fract (x * ((2 ^ e : ℕ) : ℝ)))) wp
    (fun r => measurable_const.mul (fPiece_shift_measurable r e))
    (fun r => (wp_pos r).le) summable_wp
    (fun r => by
      rw [eLpNorm_const_mul, fPiece_shift_eLpNorm_one, mul_one,
        Real.enorm_eq_ofReal (wp_pos r).le])
  exact ⟨h.1, h.2.1.aestronglyMeasurable, le_trans h.2.2.1 (ENNReal.ofReal_le_ofReal tsum_wp_le_two)⟩

/-- Markov inequality in `L²(μ₀)` for threshold `1`. -/
private lemma measure_one_le_abs_le_sq (h : ℝ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hnorm : eLpNorm h 2 μ₀ ≤ ENNReal.ofReal C) :
    μ₀ { x | 1 ≤ |h x| } ≤ ENNReal.ofReal (C ^ 2) := by
  have hmk := mul_meas_ge_le_pow_eLpNorm' μ₀ (by norm_num : (2 : ENNReal) ≠ 0)
    (by norm_num : (2 : ENNReal) ≠ ⊤) (f := h) 1
  simp only [ENNReal.toReal_ofNat, ENNReal.one_rpow, one_mul] at hmk
  have hset : { x | 1 ≤ |h x| } = { x | (1 : ENNReal) ≤ ‖h x‖ₑ } := by
    ext x
    simp only [Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  rw [hset]
  calc μ₀ { x | (1 : ENNReal) ≤ ‖h x‖ₑ }
      ≤ eLpNorm h 2 μ₀ ^ (2 : ℝ) := hmk
    _ ≤ (ENNReal.ofReal C) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hnorm (by norm_num)
    _ = ENNReal.ofReal (C ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]

/-! ### Part 5: Controlling the Three Error Pieces and Main Term Lower Bound -/

/-- Piece 1: Prefix partial sum `S_{K(r, s)}(α) / N(r, s)` is `≤ 1` uniformly over `s < M r`. -/
private lemma measure_bad1_le (r : ℕ) :
    μ₀ { α | ∃ s < Mp r,
      1 ≤ |partialSum nSeq fFunc α (Kp r s) / (Np r s : ℝ)| } ≤
      ENNReal.ofReal (4 / (Mp r : ℝ) ^ 3) := by
  have hsub : { α | ∃ s < Mp r, 1 ≤ |partialSum nSeq fFunc α (Kp r s) / (Np r s : ℝ)| } =
      ⋃ s ∈ Finset.range (Mp r), { α | 1 ≤ |partialSum nSeq fFunc α (Kp r s) / (Np r s : ℝ)| } := by
    ext α; simp
  rw [hsub]
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  have hterm : ∀ s ∈ Finset.range (Mp r),
      μ₀ { α | 1 ≤ |partialSum nSeq fFunc α (Kp r s) / (Np r s : ℝ)| } ≤
        ENNReal.ofReal (4 / (Mp r : ℝ) ^ 4) := by
    intro s _
    have hNpos : (0 : ℝ) < (Np r s : ℝ) := by
      have : 1 ≤ Np r s := by rw [Np_eq, Kp_succ]; have := Bp_pos r s; omega
      positivity
    have hnorm_sum : eLpNorm (fun α => partialSum nSeq fFunc α (Kp r s)) 2 μ₀ ≤
        ENNReal.ofReal (2 * (Kp r s : ℝ)) := by
      unfold partialSum
      calc eLpNorm (fun α => ∑ k ∈ Finset.range (Kp r s),
              fFunc (Int.fract (α * ((2 ^ expSeq k : ℕ) : ℝ)))) 2 μ₀
          ≤ ∑ k ∈ Finset.range (Kp r s),
              eLpNorm (fun α => fFunc (Int.fract (α * ((2 ^ expSeq k : ℕ) : ℝ)))) 2 μ₀ :=
            eLpNorm_finset_sum_le (Finset.range (Kp r s))
              (fun k α => fFunc (Int.fract (α * ((2 ^ expSeq k : ℕ) : ℝ))))
        _ ≤ ∑ _k ∈ Finset.range (Kp r s), ENNReal.ofReal 2 :=
            Finset.sum_le_sum (fun k _ => (fFunc_shift_props (expSeq k)).2.2)
        _ = ENNReal.ofReal (2 * (Kp r s : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
    have hK_div_N : (Kp r s : ℝ) / (Np r s : ℝ) ≤ 1 / (Mp r : ℝ) ^ 2 := by
      have hM_ge : 1 ≤ Mp r := by have := Mp_ge_100 r; omega
      have h1 : (Mp r) ^ 2 * Kp r s ≤ Np r s := by
        rw [Np_eq, Kp_succ]
        have hB : (Mp r) ^ 4 * Kp r s ≤ Bp r s := by
          rw [Bp_eq, Qp_eq]
          exact Nat.mul_le_mul_left _ (by omega)
        have h24 : (Mp r) ^ 2 ≤ (Mp r) ^ 4 := Nat.pow_le_pow_right hM_ge (by norm_num)
        calc (Mp r) ^ 2 * Kp r s ≤ (Mp r) ^ 4 * Kp r s := Nat.mul_le_mul_right _ h24
          _ ≤ Bp r s := hB
          _ ≤ Kp r s + Bp r s := by omega
      have h1R : (Mp r : ℝ) ^ 2 * (Kp r s : ℝ) ≤ (Np r s : ℝ) := by exact_mod_cast h1
      rw [div_le_div_iff₀ hNpos (by positivity)]
      linarith
    have hnorm_div : eLpNorm (fun α => partialSum nSeq fFunc α (Kp r s) / (Np r s : ℝ)) 2 μ₀ ≤
        ENNReal.ofReal (2 / (Mp r : ℝ) ^ 2) := by
      have heq : (fun α => partialSum nSeq fFunc α (Kp r s) / (Np r s : ℝ)) =
          fun α => ((Np r s : ℝ)⁻¹) * partialSum nSeq fFunc α (Kp r s) := by
        ext α; simp [div_eq_inv_mul]
      rw [heq, eLpNorm_const_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr hNpos.le)]
      calc ENNReal.ofReal (Np r s : ℝ)⁻¹ * eLpNorm (fun α => partialSum nSeq fFunc α (Kp r s)) 2 μ₀
          ≤ ENNReal.ofReal (Np r s : ℝ)⁻¹ * ENNReal.ofReal (2 * (Kp r s : ℝ)) := by gcongr
        _ = ENNReal.ofReal (2 * ((Kp r s : ℝ) / (Np r s : ℝ))) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le)]; congr 1; ring
        _ ≤ ENNReal.ofReal (2 / (Mp r : ℝ) ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            calc 2 * ((Kp r s : ℝ) / (Np r s : ℝ))
                ≤ 2 * (1 / (Mp r : ℝ) ^ 2) := by linarith
              _ = 2 / (Mp r : ℝ) ^ 2 := by ring
    have hsq : (2 / (Mp r : ℝ) ^ 2) ^ 2 = 4 / (Mp r : ℝ) ^ 4 := by ring
    rw [← hsq]
    exact measure_one_le_abs_le_sq _ (by positivity) hnorm_div
  calc ∑ s ∈ Finset.range (Mp r), μ₀ { α | 1 ≤ |partialSum nSeq fFunc α (Kp r s) / (Np r s : ℝ)| }
      ≤ ∑ _s ∈ Finset.range (Mp r), ENNReal.ofReal (4 / (Mp r : ℝ) ^ 4) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (4 / (Mp r : ℝ) ^ 3) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have hMpos : (Mp r : ℝ) ≠ 0 := by have := Mp_ge_100 r; positivity
        field_simp [hMpos]

/-- Block sum of a single piece `f_{r'}` over sub-block `(r, s)`. -/
private noncomputable def blockPieceSum (r s r' : ℕ) (α : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Bp r s), fPiece r' (Int.fract (α * ((2 ^ (Ap r s + i) : ℕ) : ℝ)))

private lemma blockPieceSum_eq_range_sum {r s r' : ℕ} (hs : s < Mp r) (α : ℝ) :
    blockPieceSum r s r' α =
      ∑ k ∈ Finset.Ico (Kp r s) (Np r s), fPiece r' (Int.fract (α * (nSeq k : ℝ))) := by
  unfold blockPieceSum
  rw [Np_eq, Kp_succ]
  refine Finset.sum_bij (fun i _ => Kp r s + i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
  · intro i₁ _ i₂ _ h; omega
  · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k - Kp r s, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    unfold nSeq
    rw [expSeq_on_block hs hi]

/-- Rewrite `blockPieceSum r s r' α` as a single Rademacher sum over `t < B(r, s) + L(r')`. -/
private noncomputable def convCoeff (B L t : ℕ) : ℝ :=
  (((Finset.range B).filter (fun i => i ≤ t ∧ t - i < L)).card : ℝ) / Real.sqrt (L : ℝ)

private lemma blockPieceSum_eq_rademacher_sum (r s r' : ℕ) (α : ℝ) :
    blockPieceSum r s r' α =
      ∑ t ∈ Finset.range (Bp r s + Lp r'),
        convCoeff (Bp r s) (Lp r') t * rademacher (Ap r s + t) α := by
  unfold blockPieceSum fPiece
  simp_rw [Finset.mul_sum]
  have h1 : ∑ i ∈ Finset.range (Bp r s), ∑ j ∈ Finset.range (Lp r'),
      (1 / Real.sqrt (Lp r' : ℝ)) * rademacher j (Int.fract (α * ((2 ^ (Ap r s + i) : ℕ) : ℝ))) =
      ∑ p ∈ (Finset.range (Bp r s)) ×ˢ (Finset.range (Lp r')),
        (1 / Real.sqrt (Lp r' : ℝ)) * rademacher (Ap r s + (p.1 + p.2)) α := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [rademacher_fract_two_pow, show j + (Ap r s + i) = Ap r s + (i + j) by omega]
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : ℕ × ℕ => p.1 + p.2)
    (t := Finset.range (Bp r s + Lp r'))
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2 ⊢; omega)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have hconst : ∑ p ∈ ((Finset.range (Bp r s)) ×ˢ (Finset.range (Lp r'))).filter
      (fun p => p.1 + p.2 = t),
      (1 / Real.sqrt (Lp r' : ℝ)) * rademacher (Ap r s + (p.1 + p.2)) α =
      (((Finset.range (Bp r s) ×ˢ Finset.range (Lp r')).filter
        (fun p => p.1 + p.2 = t)).card : ℝ) *
      ((1 / Real.sqrt (Lp r' : ℝ)) * rademacher (Ap r s + t) α) := by
    rw [Finset.sum_congr rfl (fun p hp => by
      have heq : p.1 + p.2 = t := (Finset.mem_filter.mp hp).2
      rw [heq])]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcard : ((Finset.range (Bp r s) ×ˢ Finset.range (Lp r')).filter
      (fun p => p.1 + p.2 = t)).card =
      ((Finset.range (Bp r s)).filter (fun i => i ≤ t ∧ t - i < Lp r')).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨hp.1.1, by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter] at hp₁ hp₂
      ext
      · exact h
      · omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨(i, t - i), by simp [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
  rw [hcard]
  unfold convCoeff
  ring

/-- Piece 2: Earlier functions `r' < r` on sub-block `(r, s)` have tiny `L²` norm. -/
private lemma blockPieceSum_earlier_eLpNorm {r s r' : ℕ} (hr' : r' < r) :
    eLpNorm (fun α => blockPieceSum r s r' α / (Np r s : ℝ)) 2 μ₀ ≤
      ENNReal.ofReal (Real.sqrt 2 / (Mp r : ℝ) ^ 2) := by
  have heq : (fun α => blockPieceSum r s r' α) =
      fun α => ∑ m ∈ (Finset.range (Bp r s + Lp r')).image (fun t => Ap r s + t),
        convCoeff (Bp r s) (Lp r') (m - Ap r s) * rademacher m α := by
    ext α
    rw [blockPieceSum_eq_rademacher_sum, Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Nat.add_sub_cancel_left]
  have hnorm_sum : eLpNorm (fun α => blockPieceSum r s r' α) 2 μ₀ ≤
      ENNReal.ofReal (Real.sqrt (2 * (Bp r s : ℝ) * (Lp r' : ℝ))) := by
    rw [heq, eLpNorm_rademacher_sum]
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
    have hcoeff_sq : ∀ t ∈ Finset.range (Bp r s + Lp r'),
        (convCoeff (Bp r s) (Lp r') (Ap r s + t - Ap r s)) ^ 2 ≤ (Lp r' : ℝ) := by
      intro t _
      rw [Nat.add_sub_cancel_left]
      unfold convCoeff
      have hcard_le : ((Finset.range (Bp r s)).filter (fun i => i ≤ t ∧ t - i < Lp r')).card ≤
          Lp r' := by
        have hinj : ((Finset.range (Bp r s)).filter (fun i => i ≤ t ∧ t - i < Lp r')).card ≤
            (Finset.range (Lp r')).card := by
          refine Finset.card_le_card_of_injOn (fun i => t - i) ?_ ?_
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact hi.2.2
          · intro i₁ hi₁ i₂ hi₂ h
            simp only [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
            dsimp only at h
            omega
        simpa using hinj
      have hcardR : (((Finset.range (Bp r s)).filter (fun i => i ≤ t ∧ t - i < Lp r')).card : ℝ) ≤
          (Lp r' : ℝ) := by exact_mod_cast hcard_le
      have hLpos : (0 : ℝ) < (Lp r' : ℝ) := by have := Lp_pos r'; positivity
      rw [div_pow, Real.sq_sqrt hLpos.le, div_le_iff₀ hLpos]
      nlinarith
    calc ∑ t ∈ Finset.range (Bp r s + Lp r'),
            (convCoeff (Bp r s) (Lp r') (Ap r s + t - Ap r s)) ^ 2
        ≤ ∑ _t ∈ Finset.range (Bp r s + Lp r'), (Lp r' : ℝ) := Finset.sum_le_sum hcoeff_sq
      _ = ((Bp r s + Lp r' : ℕ) : ℝ) * (Lp r' : ℝ) := by simp
      _ ≤ 2 * (Bp r s : ℝ) * (Lp r' : ℝ) := by
          have hL_le_B : Lp r' ≤ Bp r s := by
            have h1 : Lp r' ≤ Lprevp r := Lp_le_Lprevp_of_lt hr'
            have h2 : Lprevp r ≤ Bp r s := by
              rw [Bp_eq]
              have hQ : 1 ≤ Qp r := Qp_pos r
              calc Lprevp r = 1 * Lprevp r := (one_mul _).symm
                _ ≤ Qp r * (Kp r s + Lprevp r) := Nat.mul_le_mul hQ (by omega)
            omega
          have hL_le_BR : (Lp r' : ℝ) ≤ (Bp r s : ℝ) := by exact_mod_cast hL_le_B
          push_cast
          nlinarith
  have hNpos : (0 : ℝ) < (Np r s : ℝ) := by
    have : 1 ≤ Np r s := by rw [Np_eq, Kp_succ]; have := Bp_pos r s; omega
    positivity
  have hBpos : (0 : ℝ) < (Bp r s : ℝ) := by have := Bp_pos r s; positivity
  have hB_le_N : (Bp r s : ℝ) ≤ (Np r s : ℝ) := by
    have : Bp r s ≤ Np r s := by rw [Np_eq, Kp_succ]; omega
    exact_mod_cast this
  have hratio : Real.sqrt (2 * (Bp r s : ℝ) * (Lp r' : ℝ)) / (Np r s : ℝ) ≤
      Real.sqrt 2 / (Mp r : ℝ) ^ 2 := by
    have hL_le : (Mp r : ℝ) ^ 4 * (Lp r' : ℝ) ≤ (Bp r s : ℝ) := by
      have h1 : Lp r' ≤ Lprevp r := Lp_le_Lprevp_of_lt hr'
      have h2 : (Mp r) ^ 4 * Lp r' ≤ Bp r s := by
        rw [Bp_eq, Qp_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast h2
    have h1 : Real.sqrt (2 * (Bp r s : ℝ) * (Lp r' : ℝ)) / (Np r s : ℝ) ≤
        Real.sqrt (2 * (Bp r s : ℝ) * (Lp r' : ℝ)) / (Bp r s : ℝ) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hBpos hB_le_N
    refine le_trans h1 ?_
    have hMpos : (0 : ℝ) < (Mp r : ℝ) ^ 2 := by have := Mp_ge_100 r; positivity
    rw [div_le_div_iff₀ hBpos hMpos]
    have hsq : (Real.sqrt (2 * (Bp r s : ℝ) * (Lp r' : ℝ)) * (Mp r : ℝ) ^ 2) ^ 2 ≤
        (Real.sqrt 2 * (Bp r s : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      have hM4 : ((Mp r : ℝ) ^ 2) ^ 2 = (Mp r : ℝ) ^ 4 := by ring
      rw [hM4]
      nlinarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle
  have hsmul : (fun α => blockPieceSum r s r' α / (Np r s : ℝ)) =
      fun α => ((Np r s : ℝ)⁻¹) * blockPieceSum r s r' α := by
    ext α; simp [div_eq_inv_mul]
  rw [hsmul, eLpNorm_const_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr hNpos.le)]
  calc ENNReal.ofReal (Np r s : ℝ)⁻¹ * eLpNorm (fun α => blockPieceSum r s r' α) 2 μ₀
      ≤ ENNReal.ofReal (Np r s : ℝ)⁻¹ *
          ENNReal.ofReal (Real.sqrt (2 * (Bp r s : ℝ) * (Lp r' : ℝ))) := by gcongr
    _ = ENNReal.ofReal (Real.sqrt (2 * (Bp r s : ℝ) * (Lp r' : ℝ)) / (Np r s : ℝ)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le), inv_mul_eq_div]
    _ ≤ ENNReal.ofReal (Real.sqrt 2 / (Mp r : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hratio

private lemma measure_bad2_le (r : ℕ) :
    μ₀ { α | ∃ s < Mp r,
      1 ≤ |(∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ)| } ≤
      ENNReal.ofReal (8 / (Mp r : ℝ) ^ 3) := by
  have hsub : { α | ∃ s < Mp r,
      1 ≤ |(∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ)| } =
      ⋃ s ∈ Finset.range (Mp r),
        { α | 1 ≤ |(∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ)| } := by
    ext α; simp
  rw [hsub]
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  have hterm : ∀ s ∈ Finset.range (Mp r),
      μ₀ { α | 1 ≤ |(∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ)| } ≤
        ENNReal.ofReal (8 / (Mp r : ℝ) ^ 4) := by
    intro s _
    have hrew : (fun α => (∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ)) =
        fun α => ∑ r' ∈ Finset.range r, wp r' * (blockPieceSum r s r' α / (Np r s : ℝ)) := by
      ext α; rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun r' _ => by ring)
    have hnorm_tot : eLpNorm
        (fun α => (∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ)) 2 μ₀ ≤
        ENNReal.ofReal (2 * Real.sqrt 2 / (Mp r : ℝ) ^ 2) := by
      rw [hrew]
      calc eLpNorm (fun α => ∑ r' ∈ Finset.range r, wp r' * (blockPieceSum r s r' α / (Np r s : ℝ))) 2 μ₀
          ≤ ∑ r' ∈ Finset.range r,
              eLpNorm (fun α => wp r' * (blockPieceSum r s r' α / (Np r s : ℝ))) 2 μ₀ :=
            eLpNorm_finset_sum_le (Finset.range r)
              (fun r' α => wp r' * (blockPieceSum r s r' α / (Np r s : ℝ)))
        _ ≤ ∑ r' ∈ Finset.range r, ENNReal.ofReal (wp r' * (Real.sqrt 2 / (Mp r : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum (fun r' hr' => ?_)
            rw [eLpNorm_const_mul, Real.enorm_eq_ofReal (wp_pos r').le,
              ENNReal.ofReal_mul (wp_pos r').le]
            have h := blockPieceSum_earlier_eLpNorm (r := r) (s := s) (Finset.mem_range.mp hr')
            gcongr
        _ = ENNReal.ofReal ((∑ r' ∈ Finset.range r, wp r') * (Real.sqrt 2 / (Mp r : ℝ) ^ 2)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun r' _ => by have := wp_pos r'; positivity),
              ← Finset.sum_mul]
        _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 / (Mp r : ℝ) ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have hsum_le : ∑ r' ∈ Finset.range r, wp r' ≤ 2 :=
              le_trans (summable_wp.sum_le_tsum (Finset.range r) (fun r' _ => (wp_pos r').le))
                tsum_wp_le_two
            have hfac : 0 ≤ Real.sqrt 2 / (Mp r : ℝ) ^ 2 := by positivity
            calc (∑ r' ∈ Finset.range r, wp r') * (Real.sqrt 2 / (Mp r : ℝ) ^ 2)
                ≤ 2 * (Real.sqrt 2 / (Mp r : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hsum_le hfac
              _ = 2 * Real.sqrt 2 / (Mp r : ℝ) ^ 2 := by ring
    have hsq : (2 * Real.sqrt 2 / (Mp r : ℝ) ^ 2) ^ 2 = 8 / (Mp r : ℝ) ^ 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [← hsq]
    exact measure_one_le_abs_le_sq _ (by positivity) hnorm_tot
  calc ∑ s ∈ Finset.range (Mp r),
          μ₀ { α | 1 ≤ |(∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ)| }
      ≤ ∑ _s ∈ Finset.range (Mp r), ENNReal.ofReal (8 / (Mp r : ℝ) ^ 4) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (8 / (Mp r : ℝ) ^ 3) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have hMpos : (Mp r : ℝ) ≠ 0 := by have := Mp_ge_100 r; positivity
        field_simp [hMpos]

/-- Piece 3: Later functions `r' = k + (r + 1)` on sub-block `(r, s)` have tiny `L²` norm. -/
private lemma measure_bad3_le (r : ℕ) :
    μ₀ { α | ∃ s < Mp r,
      1 ≤ |∑' k, wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ))| } ≤
      ENNReal.ofReal (1 / (Mp r : ℝ) ^ 3) := by
  have hsub : { α | ∃ s < Mp r,
      1 ≤ |∑' k, wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ))| } =
      ⋃ s ∈ Finset.range (Mp r),
        { α | 1 ≤ |∑' k, wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ))| } := by
    ext α; simp
  rw [hsub]
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  have hterm : ∀ s ∈ Finset.range (Mp r),
      μ₀ { α | 1 ≤ |∑' k, wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ))| } ≤
        ENNReal.ofReal (1 / (Mp r : ℝ) ^ 4) := by
    intro s _
    have hNpos : (0 : ℝ) < (Np r s : ℝ) := by
      have : 1 ≤ Np r s := by rw [Np_eq, Kp_succ]; have := Bp_pos r s; omega
      positivity
    have hB_le_N : (Bp r s : ℝ) ≤ (Np r s : ℝ) := by
      have : Bp r s ≤ Np r s := by rw [Np_eq, Kp_succ]; omega
      exact_mod_cast this
    have hpiece_norm : ∀ r', eLpNorm (fun α => blockPieceSum r s r' α / (Np r s : ℝ)) 2 μ₀ ≤ 1 := by
      intro r'
      have hsum_le : eLpNorm (fun α => blockPieceSum r s r' α) 2 μ₀ ≤ ENNReal.ofReal (Bp r s : ℝ) := by
        unfold blockPieceSum
        calc eLpNorm (fun α => ∑ i ∈ Finset.range (Bp r s),
                fPiece r' (Int.fract (α * ((2 ^ (Ap r s + i) : ℕ) : ℝ)))) 2 μ₀
            ≤ ∑ i ∈ Finset.range (Bp r s),
                eLpNorm (fun α => fPiece r' (Int.fract (α * ((2 ^ (Ap r s + i) : ℕ) : ℝ)))) 2 μ₀ :=
              eLpNorm_finset_sum_le (Finset.range (Bp r s))
                (fun i α => fPiece r' (Int.fract (α * ((2 ^ (Ap r s + i) : ℕ) : ℝ))))
          _ = ∑ _i ∈ Finset.range (Bp r s), (1 : ENNReal) :=
              Finset.sum_congr rfl (fun i _ => fPiece_shift_eLpNorm_one r' (Ap r s + i))
          _ = ENNReal.ofReal (Bp r s : ℝ) := by simp
      have hsmul : (fun α => blockPieceSum r s r' α / (Np r s : ℝ)) =
          fun α => ((Np r s : ℝ)⁻¹) * blockPieceSum r s r' α := by
        ext α; simp [div_eq_inv_mul]
      rw [hsmul, eLpNorm_const_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr hNpos.le)]
      calc ENNReal.ofReal (Np r s : ℝ)⁻¹ * eLpNorm (fun α => blockPieceSum r s r' α) 2 μ₀
          ≤ ENNReal.ofReal (Np r s : ℝ)⁻¹ * ENNReal.ofReal (Bp r s : ℝ) := by gcongr
        _ = ENNReal.ofReal ((Bp r s : ℝ) / (Np r s : ℝ)) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le), inv_mul_eq_div]
        _ ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal ((div_le_one hNpos).mpr hB_le_N)
        _ = 1 := ENNReal.ofReal_one
    have hl2 := l2_tsum_props
      (fun k α => wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ)))
      (fun k => wp (k + (r + 1)))
      (fun k => measurable_const.mul ((Finset.measurable_sum _
        (fun i _ => fPiece_shift_measurable (k + (r + 1)) (Ap r s + i))).div_const _))
      (fun k => (wp_pos (k + (r + 1))).le)
      ((summable_nat_add_iff (r + 1)).mpr summable_wp)
      (fun k => by
        rw [eLpNorm_const_mul, Real.enorm_eq_ofReal (wp_pos (k + (r + 1))).le]
        have hp := hpiece_norm (k + (r + 1))
        calc ENNReal.ofReal (wp (k + (r + 1))) *
              eLpNorm (fun α => blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ)) 2 μ₀
            ≤ ENNReal.ofReal (wp (k + (r + 1))) * 1 := by gcongr
          _ = ENNReal.ofReal (wp (k + (r + 1))) := mul_one _)
    have hnorm_le : eLpNorm
        (fun α => ∑' k, wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ))) 2 μ₀ ≤
        ENNReal.ofReal (1 / (Mp r : ℝ) ^ 2) :=
      le_trans hl2.2.2.1 (ENNReal.ofReal_le_ofReal (tsum_wp_tail_le r))
    have hsq : (1 / (Mp r : ℝ) ^ 2) ^ 2 = 1 / (Mp r : ℝ) ^ 4 := by ring
    rw [← hsq]
    exact measure_one_le_abs_le_sq _ (by positivity) hnorm_le
  calc ∑ s ∈ Finset.range (Mp r),
          μ₀ { α | 1 ≤ |∑' k, wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ))| }
      ≤ ∑ _s ∈ Finset.range (Mp r), ENNReal.ofReal (1 / (Mp r : ℝ) ^ 4) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (1 / (Mp r : ℝ) ^ 3) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have hMpos : (Mp r : ℝ) ≠ 0 := by have := Mp_ge_100 r; positivity
        field_simp [hMpos]

/-- Main term threshold `T_r = (1/6) √(log M_r)`. -/
private noncomputable def Tp (r : ℕ) : ℝ :=
  (1 / 6 : ℝ) * Real.sqrt (Real.log (Mp r : ℝ))

private lemma Tp_ge_two (r : ℕ) : 2 ≤ Tp r := by
  unfold Tp
  have h1 : (144 : ℝ) ≤ Real.log (Mp r : ℝ) := le_trans (by norm_num) (log_Mp_ge_200 r)
  have h2 := Real.sqrt_le_sqrt h1
  have h12 : Real.sqrt 144 = 12 := by
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma mHalfp_ge_16_Tp (r : ℕ) : 16 * (Tp r + 3) ^ 2 ≤ (mHalfp r : ℝ) := by
  have hlog_le : Real.log (Mp r : ℝ) ≤ (Mp r : ℝ) := by
    have hMpos : (0 : ℝ) < (Mp r : ℝ) := by have := Mp_ge_100 r; positivity
    linarith [Real.log_le_sub_one_of_pos hMpos]
  have hT_sq : (Tp r) ^ 2 = (1 / 36 : ℝ) * Real.log (Mp r : ℝ) := by
    unfold Tp
    rw [mul_pow, Real.sq_sqrt (by linarith [log_Mp_ge_200 r])]
    ring
  have hT_ge : 2 ≤ Tp r := Tp_ge_two r
  have hM_ge : (100 : ℝ) ≤ (Mp r : ℝ) := by exact_mod_cast Mp_ge_100 r
  have hm_ge_M4 : (Mp r : ℝ) ^ 4 ≤ (mHalfp r : ℝ) := by
    have h1 : Bp r 0 ≤ mHalfp r := mHalfp_ge_Bp (by have := Mp_ge_100 r; omega)
    have h2 : (Mp r) ^ 4 ≤ Bp r 0 := by
      rw [Bp_eq, Qp_eq]
      have hL : 1 ≤ Lprevp r := Lprevp_pos r
      calc (Mp r) ^ 4 = (Mp r) ^ 4 * 1 := (mul_one _).symm
        _ ≤ (Mp r) ^ 4 * (Kp r 0 + Lprevp r) := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast le_trans h2 h1
  have h1 : 16 * (Tp r + 3) ^ 2 ≤ 32 * (Tp r) ^ 2 + 288 := by
    nlinarith [sq_nonneg (Tp r - 3)]
  have h2 : 32 * (Tp r) ^ 2 + 288 ≤ (Mp r : ℝ) + 288 := by linarith
  have h3 : (Mp r : ℝ) + 288 ≤ (Mp r : ℝ) ^ 4 := by
    have hsq : (Mp r : ℝ) ^ 2 ≥ 100 * (Mp r : ℝ) := by nlinarith
    have h4 : (Mp r : ℝ) ^ 4 = ((Mp r : ℝ) ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (Mp r : ℝ)]
  linarith

/-- Helper: bit index upper bound for sub-block `(r, s)` in stage `r`. -/
private lemma subblock_bit_lt {r s t : ℕ} (hs : s < Mp r) (ht : t < Bp r s + Lp r) :
    Ap r s + t < A0p (r + 1) := by
  have hB_le : Bp r s ≤ mHalfp r := mHalfp_ge_Bp hs
  have hL_eq : Lp r = 4 * mHalfp r := Lp_eq r
  have hBL : Bp r s + Lp r < 2 * Lp r := by
    have := Lp_pos r; omega
  have h1 : Ap r s + t < A0p r + (s + 1) * (2 * Lp r) := by
    rw [Ap_eq]; nlinarith
  have h2 : A0p r + (s + 1) * (2 * Lp r) ≤ A0p (r + 1) := by
    rw [A0p_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
  omega

/-- Bit-level evaluation of `blockPieceSum r s r α / B(r, s)` on `Fin (A0p (r + 1)) → Bool`. -/
private noncomputable def subblockYbits (r s : ℕ) (b : Fin (A0p (r + 1)) → Bool) : ℝ :=
  if hs : s < Mp r then
    ∑ t ∈ (Finset.range (Bp r s + Lp r)).attach,
      (convCoeff (Bp r s) (Lp r) t.1 / (Bp r s : ℝ)) *
        signBool (b ⟨Ap r s + t.1, subblock_bit_lt hs (Finset.mem_range.mp t.2)⟩)
  else 0

/-- Support of `subblockYbits r s` inside `Fin (A0p (r + 1))`. -/
private def subblockSupp (r s : ℕ) : Finset (Fin (A0p (r + 1))) :=
  if hs : s < Mp r then
    (Finset.range (Bp r s + Lp r)).attach.image
      (fun t => (⟨Ap r s + t.1, subblock_bit_lt hs (Finset.mem_range.mp t.2)⟩ : Fin (A0p (r + 1))))
  else ∅

/-- Single-subblock failure probability bound: `P(Y_{r, s} < T_r) ≤ exp(-1 / (8 √M_r))`. -/
private lemma single_subblock_prob_le {r s : ℕ} (hs' : s < Mp r) :
    ((Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => subblockYbits r s b < Tp r)).card : ℝ) /
      (2 : ℝ) ^ (A0p (r + 1)) ≤ Real.exp (-(1 / (8 * Real.sqrt (Mp r : ℝ)))) := by
  have hB_le : Bp r s ≤ mHalfp r := mHalfp_ge_Bp hs'
  let CoreT : Finset ℕ := Finset.Ico (Bp r s) (Bp r s + 2 * mHalfp r)
  have hCore_sub : CoreT ⊆ Finset.range (Bp r s + Lp r) := by
    intro t ht
    simp only [CoreT, Finset.mem_Ico] at ht
    rw [Finset.mem_range]
    have := Lp_eq r; omega
  let CoreFin : Finset (Fin (A0p (r + 1))) :=
    CoreT.attach.image (fun t =>
      (⟨Ap r s + t.1, subblock_bit_lt hs' (Finset.mem_range.mp (hCore_sub t.2))⟩ : Fin (A0p (r + 1))))
  have hCoreFin_card : CoreFin.card = 2 * mHalfp r := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by
      ext; have hv := congrArg Fin.val h; dsimp only at hv; omega), Finset.card_attach]
    simp [CoreT]
  let RestFin : Finset (Fin (A0p (r + 1))) := (subblockSupp r s) \ CoreFin
  have hdisj_CR : Disjoint CoreFin RestFin := disjoint_sdiff_self_right
  have hcoeff_core : ∀ t ∈ CoreT,
      convCoeff (Bp r s) (Lp r) t / (Bp r s : ℝ) = 1 / (2 * Real.sqrt (mHalfp r : ℝ)) := by
    intro t ht
    simp only [CoreT, Finset.mem_Ico] at ht
    have hfilt_eq : (Finset.range (Bp r s)).filter (fun i => i ≤ t ∧ t - i < Lp r) =
        Finset.range (Bp r s) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hi
      have := Lp_eq r
      omega
    unfold convCoeff
    rw [hfilt_eq, Finset.card_range]
    have hBpos : (Bp r s : ℝ) ≠ 0 := by have := Bp_pos r s; positivity
    have hL_eq : Real.sqrt (Lp r : ℝ) = 2 * Real.sqrt (mHalfp r : ℝ) := by
      have h4 : (Lp r : ℝ) = 4 * (mHalfp r : ℝ) := by rw [Lp_eq]; push_cast; ring
      rw [h4, Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    rw [hL_eq]
    field_simp [hBpos]
  let cRest : Fin (A0p (r + 1)) → ℝ := fun i =>
    if i ∈ RestFin then convCoeff (Bp r s) (Lp r) (i.1 - Ap r s) / (Bp r s : ℝ) else 0
  have hY_split : ∀ b : Fin (A0p (r + 1)) → Bool,
      subblockYbits r s b =
        (1 / (2 * Real.sqrt (mHalfp r : ℝ))) * (∑ i ∈ CoreFin, signBool (b i)) +
        (∑ i : Fin (A0p (r + 1)), cRest i * signBool (b i)) := by
    intro b
    simp only [subblockYbits, hs', ↓reduceDIte]
    have h1 : ∑ t ∈ (Finset.range (Bp r s + Lp r)).attach,
        (convCoeff (Bp r s) (Lp r) t.1 / (Bp r s : ℝ)) *
          signBool (b ⟨Ap r s + t.1, subblock_bit_lt hs' (Finset.mem_range.mp t.2)⟩) =
        ∑ i ∈ subblockSupp r s,
          (convCoeff (Bp r s) (Lp r) (i.1 - Ap r s) / (Bp r s : ℝ)) * signBool (b i) := by
      simp only [subblockSupp, hs', ↓reduceDIte]
      rw [Finset.sum_image (by intro t₁ _ t₂ _ h; ext; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp
    rw [h1]
    have hCore_sub_Supp : CoreFin ⊆ subblockSupp r s := by
      intro i hi
      simp only [CoreFin, subblockSupp, hs', ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hi ⊢
      rcases hi with ⟨t, ht, rfl⟩
      exact ⟨t, hCore_sub ht, rfl⟩
    rw [← Finset.sum_sdiff hCore_sub_Supp]
    have hrest_eq : ∑ i : Fin (A0p (r + 1)), cRest i * signBool (b i) =
        ∑ i ∈ RestFin,
          (convCoeff (Bp r s) (Lp r) (i.1 - Ap r s) / (Bp r s : ℝ)) * signBool (b i) := by
      have hstep : ∑ i : Fin (A0p (r + 1)), cRest i * signBool (b i) =
          ∑ i : Fin (A0p (r + 1)),
            if i ∈ RestFin then
              (convCoeff (Bp r s) (Lp r) (i.1 - Ap r s) / (Bp r s : ℝ)) * signBool (b i)
            else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_); simp only [cRest]; split_ifs <;> ring
      rw [hstep, ← Finset.sum_filter]
      congr 1; ext i; simp
    have hcore_eq : ∑ i ∈ CoreFin,
        (convCoeff (Bp r s) (Lp r) (i.1 - Ap r s) / (Bp r s : ℝ)) * signBool (b i) =
        (1 / (2 * Real.sqrt (mHalfp r : ℝ))) * ∑ i ∈ CoreFin, signBool (b i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [CoreFin, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi
      rcases hi with ⟨t, ht, rfl⟩
      simp only [Nat.add_sub_cancel_left]
      rw [hcoeff_core t ht]
    rw [hrest_eq, hcore_eq, add_comm]
  let PCore : (Fin (A0p (r + 1)) → Bool) → Prop :=
    fun b => 2 * Tp r * Real.sqrt (mHalfp r : ℝ) ≤ ∑ i ∈ CoreFin, signBool (b i)
  let PRest : (Fin (A0p (r + 1)) → Bool) → Prop :=
    fun b => 0 ≤ ∑ i : Fin (A0p (r + 1)), cRest i * signBool (b i)
  have hPCore_dep : ∀ b₁ b₂, (∀ i ∈ CoreFin, b₁ i = b₂ i) → (PCore b₁ ↔ PCore b₂) := by
    intro b₁ b₂ heq
    have h : ∑ i ∈ CoreFin, signBool (b₁ i) = ∑ i ∈ CoreFin, signBool (b₂ i) :=
      Finset.sum_congr rfl (fun i hi => by rw [heq i hi])
    simp only [PCore, h]
  have hPRest_dep : ∀ b₁ b₂, (∀ i ∈ RestFin, b₁ i = b₂ i) → (PRest b₁ ↔ PRest b₂) := by
    intro b₁ b₂ heq
    have h : ∑ i : Fin (A0p (r + 1)), cRest i * signBool (b₁ i) =
        ∑ i : Fin (A0p (r + 1)), cRest i * signBool (b₂ i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i ∈ RestFin
      · rw [heq i hi]
      · simp [cRest, hi]
    simp only [PRest, h]
  have h_and_imp : ∀ b, PCore b ∧ PRest b → Tp r ≤ subblockYbits r s b := by
    intro b ⟨hc, hr⟩
    rw [hY_split b]
    have hm_pos : (0 : ℝ) < Real.sqrt (mHalfp r : ℝ) := by
      have : 1 ≤ mHalfp r := by
        have := Bp_pos r 0; have := mHalfp_ge_Bp (by have := Mp_ge_100 r; omega : 0 < Mp r); omega
      exact Real.sqrt_pos.mpr (by exact_mod_cast this)
    have h1 : Tp r ≤ (1 / (2 * Real.sqrt (mHalfp r : ℝ))) * ∑ i ∈ CoreFin, signBool (b i) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
      linarith
    linarith
  have h_indep := card_filter_and_of_disjoint_support CoreFin RestFin hdisj_CR
    PCore PRest hPCore_dep hPRest_dep
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (A0p (r + 1)) := pow_pos (by norm_num) _
  have h_ge_prob : (1 / (8 * Real.sqrt (Mp r : ℝ))) ≤
      ((Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => Tp r ≤ subblockYbits r s b)).card : ℝ) /
        (2 : ℝ) ^ (A0p (r + 1)) := by
    have hsub_f : Finset.univ.filter (fun b => PCore b ∧ PRest b) ⊆
        Finset.univ.filter (fun b => Tp r ≤ subblockYbits r s b) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact h_and_imp b hb
    have hle_f : ((Finset.univ.filter (fun b => PCore b ∧ PRest b)).card : ℝ) ≤
        ((Finset.univ.filter (fun b => Tp r ≤ subblockYbits r s b)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_f)
    have hindR : ((Finset.univ.filter (fun b => PCore b ∧ PRest b)).card : ℝ) / (2 : ℝ) ^ (A0p (r + 1)) =
        (((Finset.univ.filter PCore).card : ℝ) / (2 : ℝ) ^ (A0p (r + 1))) *
        (((Finset.univ.filter PRest).card : ℝ) / (2 : ℝ) ^ (A0p (r + 1))) := by
      have h : ((Finset.univ.filter (fun b => PCore b ∧ PRest b)).card : ℝ) * (2 : ℝ) ^ (A0p (r + 1)) =
          ((Finset.univ.filter PCore).card : ℝ) * ((Finset.univ.filter PRest).card : ℝ) := by
        exact_mod_cast h_indep
      field_simp [h2pos.ne']
      linarith
    have hm1 : 1 ≤ mHalfp r := by
      have := Bp_pos r 0; have := mHalfp_ge_Bp (by have := Mp_ge_100 r; omega : 0 < Mp r); omega
    have hcore_lb := rademacher_tail_lower_bound_subset CoreFin hCoreFin_card
      hm1 (Tp_ge_two r) (mHalfp_ge_16_Tp r)
    have hrest_lb := card_linear_nonneg_ge_half cRest
    have hexp_ge : 1 / Real.sqrt (Mp r : ℝ) ≤ Real.exp (-16 * (Tp r) ^ 2) := by
      have hMpos : (0 : ℝ) < (Mp r : ℝ) := by have := Mp_ge_100 r; positivity
      have hsq_eq : 16 * (Tp r) ^ 2 = (4 / 9 : ℝ) * Real.log (Mp r : ℝ) := by
        unfold Tp
        rw [mul_pow, Real.sq_sqrt (by linarith [log_Mp_ge_200 r])]
        ring
      have hlog_pos : 0 ≤ Real.log (Mp r : ℝ) := by linarith [log_Mp_ge_200 r]
      have hle : -(1 / 2 : ℝ) * Real.log (Mp r : ℝ) ≤ -16 * (Tp r) ^ 2 := by
        linarith [hsq_eq, hlog_pos]
      have h1 : Real.exp (-(1 / 2 : ℝ) * Real.log (Mp r : ℝ)) = 1 / Real.sqrt (Mp r : ℝ) := by
        rw [show -(1 / 2 : ℝ) * Real.log (Mp r : ℝ) = -((1 / 2 : ℝ) * Real.log (Mp r : ℝ)) by ring,
          Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hMpos, mul_comm, one_div]
        simp [one_div]
      rw [← h1]
      exact Real.exp_le_exp.mpr hle
    have hcore_nn : 0 ≤ ((Finset.univ.filter PCore).card : ℝ) / (2 : ℝ) ^ (A0p (r + 1)) :=
      div_nonneg (Nat.cast_nonneg _) h2pos.le
    calc 1 / (8 * Real.sqrt (Mp r : ℝ))
        = ((1 / 4 : ℝ) * (1 / Real.sqrt (Mp r : ℝ))) * (1 / 2 : ℝ) := by ring
      _ ≤ ((1 / 4 : ℝ) * Real.exp (-16 * (Tp r) ^ 2)) * (1 / 2 : ℝ) := by
          gcongr
      _ ≤ (((Finset.univ.filter PCore).card : ℝ) / (2 : ℝ) ^ (A0p (r + 1))) *
          (((Finset.univ.filter PRest).card : ℝ) / (2 : ℝ) ^ (A0p (r + 1))) :=
          mul_le_mul hcore_lb hrest_lb (by norm_num) hcore_nn
      _ = ((Finset.univ.filter (fun b => PCore b ∧ PRest b)).card : ℝ) / (2 : ℝ) ^ (A0p (r + 1)) :=
          hindR.symm
      _ ≤ ((Finset.univ.filter (fun b => Tp r ≤ subblockYbits r s b)).card : ℝ) /
            (2 : ℝ) ^ (A0p (r + 1)) :=
          div_le_div_of_nonneg_right hle_f h2pos.le
  have hcomp : ((Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => subblockYbits r s b < Tp r)).card : ℝ) +
      ((Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => Tp r ≤ subblockYbits r s b)).card : ℝ) =
      (2 : ℝ) ^ (A0p (r + 1)) := by
    have h := card_filter_add_not (Finset.univ : Finset (Fin (A0p (r + 1)) → Bool))
      (fun b => subblockYbits r s b < Tp r)
    have htot : (Finset.univ : Finset (Fin (A0p (r + 1)) → Bool)).card = 2 ^ (A0p (r + 1)) := by
      simp [Fintype.card_pi]
    have hnot : Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => ¬ subblockYbits r s b < Tp r) =
        Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => Tp r ≤ subblockYbits r s b) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hnot, htot] at h
    exact_mod_cast h
  have hcompl_eq : ((Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => subblockYbits r s b < Tp r)).card : ℝ) /
      (2 : ℝ) ^ (A0p (r + 1)) =
      1 - ((Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => Tp r ≤ subblockYbits r s b)).card : ℝ) /
        (2 : ℝ) ^ (A0p (r + 1)) := by
    field_simp [h2pos.ne']; linarith
  rw [hcompl_eq]
  calc 1 - ((Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => Tp r ≤ subblockYbits r s b)).card : ℝ) /
          (2 : ℝ) ^ (A0p (r + 1))
      ≤ 1 - 1 / (8 * Real.sqrt (Mp r : ℝ)) := by linarith
    _ = -(1 / (8 * Real.sqrt (Mp r : ℝ))) + 1 := by ring
    _ ≤ Real.exp (-(1 / (8 * Real.sqrt (Mp r : ℝ)))) := Real.add_one_le_exp _

/-- Main term failure event `Bad0 r`: for every `s < M_r`, `blockPieceSum r s r α / B(r, s) < T_r`. -/
private lemma measure_bad0_le (r : ℕ) :
    μ₀ { α | ∀ s < Mp r, blockPieceSum r s r α / (Bp r s : ℝ) < Tp r } ≤
      ENNReal.ofReal ((Real.exp (-1)) ^ r) := by
  have hrepr_Y : ∀ a < 2 ^ (A0p (r + 1)), ∀ α ∈ dyadicIco (A0p (r + 1)) a,
      (∀ s < Mp r, blockPieceSum r s r α / (Bp r s : ℝ) < Tp r) ↔
        (∀ s ∈ Finset.range (Mp r), subblockYbits r s (natToBits (A0p (r + 1)) a) < Tp r) := by
    intro a _ α hα
    have hYs : ∀ s (hs : s < Mp r),
        blockPieceSum r s r α / (Bp r s : ℝ) = subblockYbits r s (natToBits (A0p (r + 1)) a) := by
      intro s hs
      rw [blockPieceSum_eq_rademacher_sum, Finset.sum_div]
      simp only [subblockYbits, hs, ↓reduceDIte]
      rw [← Finset.sum_attach (s := Finset.range (Bp r s + Lp r))
        (f := fun t => convCoeff (Bp r s) (Lp r) t * rademacher (Ap r s + t) α / (Bp r s : ℝ))]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [rademacher_eq_signBool_natToBits (subblock_bit_lt hs (Finset.mem_range.mp t.2)) hα]
      ring
    constructor
    · intro h s hs
      have hs' := Finset.mem_range.mp hs
      rw [← hYs s hs']; exact h s hs'
    · intro h s hs
      rw [hYs s hs]; exact h s (Finset.mem_range.mpr hs)
  rw [measure_of_bits (A0p (r + 1))
      (fun α => ∀ s < Mp r, blockPieceSum r s r α / (Bp r s : ℝ) < Tp r)
      (fun b => ∀ s ∈ Finset.range (Mp r), subblockYbits r s b < Tp r)
      hrepr_Y]
  apply ENNReal.ofReal_le_ofReal
  have hSupp_disj : PairwiseDisjoint (↑(Finset.range (Mp r)) : Set ℕ) (subblockSupp r) := by
    intro s₁ hs₁ s₂ hs₂ hne
    have hs₁' := Finset.mem_range.mp (Finset.mem_coe.mp hs₁)
    have hs₂' := Finset.mem_range.mp (Finset.mem_coe.mp hs₂)
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [subblockSupp, hs₁', hs₂', ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_range] at hi₁ hi₂
    rcases hi₁ with ⟨t₁, ht₁, h1⟩
    rcases hi₂ with ⟨t₂, ht₂, h2⟩
    have heq : Ap r s₁ + t₁ = Ap r s₂ + t₂ := congrArg Fin.val (h1.trans h2.symm)
    have hBL₁ : Bp r s₁ + Lp r < 2 * Lp r := by
      have := mHalfp_ge_Bp hs₁'; have := Lp_eq r; have := Lp_pos r; omega
    have hBL₂ : Bp r s₂ + Lp r < 2 * Lp r := by
      have := mHalfp_ge_Bp hs₂'; have := Lp_eq r; have := Lp_pos r; omega
    rw [Ap_eq, Ap_eq] at heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (s₁ + 1) * (2 * Lp r) ≤ s₂ * (2 * Lp r) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (s₂ + 1) * (2 * Lp r) ≤ s₁ * (2 * Lp r) := Nat.mul_le_mul_right _ hgt
      nlinarith
  have hY_dep : ∀ s ∈ Finset.range (Mp r), ∀ b₁ b₂ : Fin (A0p (r + 1)) → Bool,
      (∀ i ∈ subblockSupp r s, b₁ i = b₂ i) →
        (subblockYbits r s b₁ < Tp r ↔ subblockYbits r s b₂ < Tp r) := by
    intro s hs b₁ b₂ heq
    have hs' := Finset.mem_range.mp hs
    have hval : subblockYbits r s b₁ = subblockYbits r s b₂ := by
      simp only [subblockYbits, hs', ↓reduceDIte]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hmem : (⟨Ap r s + t.1, subblock_bit_lt hs' (Finset.mem_range.mp t.2)⟩ : Fin (A0p (r + 1))) ∈
          subblockSupp r s := by
        simp only [subblockSupp, hs', ↓reduceDIte, Finset.mem_image]
        exact ⟨t, Finset.mem_attach _ t, rfl⟩
      rw [heq _ hmem]
    rw [hval]
  rw [prob_forall_of_pairwise_disjoint (Finset.range (Mp r)) (subblockSupp r) hSupp_disj
      (fun s b => subblockYbits r s b < Tp r) hY_dep]
  have hprod : ∏ s ∈ Finset.range (Mp r),
      (((Finset.univ.filter (fun b : Fin (A0p (r + 1)) → Bool => subblockYbits r s b < Tp r)).card : ℝ) /
        (2 : ℝ) ^ (A0p (r + 1))) ≤
      ∏ _s ∈ Finset.range (Mp r), Real.exp (-(1 / (8 * Real.sqrt (Mp r : ℝ)))) :=
    Finset.prod_le_prod₀
      (fun _ _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
      (fun s hs => single_subblock_prob_le (Finset.mem_range.mp hs))
  refine le_trans hprod ?_
  rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hMpos : (0 : ℝ) < (Mp r : ℝ) := by have := Mp_ge_100 r; positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (Mp r : ℝ) := Real.sqrt_pos.mpr hMpos
  have hM_div_sqrt : (Mp r : ℝ) * -(1 / (8 * Real.sqrt (Mp r : ℝ))) =
      -(Real.sqrt (Mp r : ℝ) / 8) := by
    have hsq : Real.sqrt (Mp r : ℝ) * Real.sqrt (Mp r : ℝ) = (Mp r : ℝ) :=
      Real.mul_self_sqrt hMpos.le
    field_simp [hsqrt_pos.ne']
    linarith
  rw [hM_div_sqrt]
  have hsqrt_ge : 8 * (r : ℝ) ≤ Real.sqrt (Mp r : ℝ) := by
    have hpow : 2 ^ (2 * (r + 3)) ≤ Mp r := by
      have := Mp_ge_pow r
      have hle : 2 * (r + 3) ≤ 2 * r + 400 := by omega
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hle) this
    have hsq_nat : (2 ^ (r + 3)) ^ 2 ≤ Mp r := by
      rwa [← pow_mul, mul_comm (r + 3) 2]
    have hsq : ((2 : ℝ) ^ (r + 3)) ^ 2 ≤ (Mp r : ℝ) := by
      have hcast : (((2 ^ (r + 3)) ^ 2 : ℕ) : ℝ) ≤ (Mp r : ℝ) := Nat.cast_le.mpr hsq_nat
      simpa using hcast
    have hle1 : (2 : ℝ) ^ (r + 3) ≤ Real.sqrt (Mp r : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (pow_nonneg (by norm_num) _)] at h1
    have hle2 : 8 * (r : ℝ) ≤ (2 : ℝ) ^ (r + 3) := by
      have hnat : 8 * r ≤ 2 ^ (r + 3) := by
        have hr1 : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
        calc 8 * r = 2 ^ 3 * r := by norm_num
          _ ≤ 2 ^ 3 * 2 ^ r := Nat.mul_le_mul_left _ hr1
          _ = 2 ^ (r + 3) := by rw [← pow_add, add_comm]
      have hcast : ((8 * r : ℕ) : ℝ) ≤ ((2 ^ (r + 3) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa using hcast
    linarith
  linarith

/-! ### Part 6: Putting Everything Together via First Borel–Cantelli -/

private lemma summable_bad_measures :
    Summable (fun r => (Real.exp (-1)) ^ r) ∧
    Summable (fun r => (1 : ℝ) / (Mp r : ℝ) ^ 3) := by
  constructor
  · refine summable_geometric_of_lt_one (Real.exp_pos _).le ?_
    rw [Real.exp_lt_one_iff]; norm_num
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have h1 : 2 ^ r ≤ (Mp r) ^ 3 := by
      have hM := Mp_ge_pow r
      have h2 : 2 ^ r ≤ Mp r := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hM
      calc 2 ^ r ≤ Mp r := h2
        _ ≤ (Mp r) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h1R : (2 : ℝ) ^ r ≤ (Mp r : ℝ) ^ 3 := by exact_mod_cast h1
    have hMpos : (0 : ℝ) < (Mp r : ℝ) := by have := Mp_ge_100 r; positivity
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    exact h1R

private lemma ae_eventually_good :
    ∀ᵐ α ∂μ₀,
      (∀ k : ℕ, Summable (fun r => wp r * fPiece r (Int.fract (α * (nSeq k : ℝ))))) ∧
      (∀ᶠ r in atTop,
        (∃ s < Mp r, Tp r ≤ blockPieceSum r s r α / (Bp r s : ℝ)) ∧
        (∀ s < Mp r, |partialSum nSeq fFunc α (Kp r s) / (Np r s : ℝ)| < 1) ∧
        (∀ s < Mp r, |(∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ)| < 1) ∧
        (∀ s < Mp r, |∑' k, wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ))| < 1)) := by
  have hae_sum : ∀ᵐ α ∂μ₀,
      ∀ k : ℕ, Summable (fun r => wp r * fPiece r (Int.fract (α * (nSeq k : ℝ)))) :=
    ae_all_iff.mpr (fun k => (fFunc_shift_props (expSeq k)).1)
  have hbc : ∀ (E : ℕ → Set ℝ) (b : ℕ → ℝ),
      (∀ r, 0 ≤ b r) → Summable b → (∀ r, μ₀ (E r) ≤ ENNReal.ofReal (b r)) →
      ∀ᵐ α ∂μ₀, ∀ᶠ r in atTop, α ∉ E r := by
    intro E b hb0 hsb hle
    have hne : ∑' r, μ₀ (E r) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (?_ : ∑' r, μ₀ (E r) ≤ ENNReal.ofReal (∑' r, b r))
      calc ∑' r, μ₀ (E r) ≤ ∑' r, ENNReal.ofReal (b r) := ENNReal.tsum_le_tsum hle
        _ = ENNReal.ofReal (∑' r, b r) := (ENNReal.ofReal_tsum_of_nonneg hb0 hsb).symm
    exact ae_eventually_notMem hne
  have h0 := hbc
    (fun r => { α | ∀ s < Mp r, blockPieceSum r s r α / (Bp r s : ℝ) < Tp r })
    (fun r => (Real.exp (-1)) ^ r)
    (fun r => pow_nonneg (Real.exp_pos _).le r)
    summable_bad_measures.1 measure_bad0_le
  have h1 := hbc
    (fun r => { α | ∃ s < Mp r, 1 ≤ |partialSum nSeq fFunc α (Kp r s) / (Np r s : ℝ)| })
    (fun r => 4 * (1 / (Mp r : ℝ) ^ 3))
    (fun _ => by positivity)
    (summable_bad_measures.2.mul_left 4)
    (fun r => by rw [mul_one_div]; exact measure_bad1_le r)
  have h2 := hbc
    (fun r => { α | ∃ s < Mp r,
      1 ≤ |(∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ)| })
    (fun r => 8 * (1 / (Mp r : ℝ) ^ 3))
    (fun _ => by positivity)
    (summable_bad_measures.2.mul_left 8)
    (fun r => by rw [mul_one_div]; exact measure_bad2_le r)
  have h3 := hbc
    (fun r => { α | ∃ s < Mp r,
      1 ≤ |∑' k, wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ))| })
    (fun r => 1 / (Mp r : ℝ) ^ 3)
    (fun _ => by positivity)
    summable_bad_measures.2 measure_bad3_le
  filter_upwards [hae_sum, h0, h1, h2, h3] with α hsum h0α h1α h2α h3α
  refine ⟨hsum, ?_⟩
  filter_upwards [h0α, h1α, h2α, h3α] with r hr0 hr1 hr2 hr3
  simp only [not_forall, not_lt, not_exists, not_and, not_le] at hr0 hr1 hr2 hr3
  rcases hr0 with ⟨s, hs, hY⟩
  exact ⟨⟨s, hs, hY⟩, hr1, hr2, hr3⟩

private lemma eral_eq_top_of_forall_coe_le {x : EReal} (h : ∀ C : ℝ, (C : EReal) ≤ x) :
    x = ⊤ := by
  cases x with
  | bot =>
    have h0 := h 0
    exact absurd h0 (by simp)
  | coe r =>
    have h1 := h (r + 1)
    rw [EReal.coe_le_coe_iff] at h1
    linarith
  | top => rfl

/--
Erdős [Er49] showed the growth cannot be pushed below $N (\log\log N)^{1/2}$ by more than an
arbitrarily small power: there is a lacunary sequence and a mean-zero $f \in L^2([0,1])$ such
that for every $\varepsilon > 0$, for almost all $\alpha$,
$$\limsup_{N \to \infty} \frac{\sum_{k < N} f(\{\alpha n_k\})}{N (\log\log N)^{1/2 - \varepsilon}}
  = \infty.$$
-/
theorem erdos_995.variants.erdos_lower_bound :
    ∃ (n : ℕ → ℕ), IsLacunary n ∧ ∃ (f : ℝ → ℝ),
      MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
      ∫ x in (0 : ℝ)..1, f x = 0 ∧
      ∀ ε > (0 : ℝ),
        ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)),
          atTop.limsup (fun N => (((partialSum n f α N) /
            ((N : ℝ) * (Real.log (Real.log N)) ^ ((1 : ℝ) / 2 - ε)) : ℝ) : EReal)) = ⊤ := by
  refine ⟨nSeq, nSeq_isLacunary, fFunc, fFunc_memLp, fFunc_integral_zero, ?_⟩
  intro ε hε
  filter_upwards [ae_eventually_good] with α ⟨hsum_α, hgood_α⟩
  apply eral_eq_top_of_forall_coe_le
  intro C
  apply Filter.le_limsup_of_frequently_le
  swap
  · exact isBoundedUnder_of ⟨⊤, fun _ => le_top⟩
  rw [Filter.frequently_atTop]
  intro N₀
  rw [Filter.eventually_atTop] at hgood_α
  rcases hgood_α with ⟨R₁, hR₁⟩
  -- Pick r large enough that r ≥ R₁, r ≥ 1, 1/(r+1) ≤ ε, K0p r ≥ N₀, and r ≥ C
  obtain ⟨R₂, hR₂⟩ := exists_nat_gt (1 / ε)
  obtain ⟨R₃, hR₃⟩ := exists_nat_gt C
  set r := max (max R₁ 1) (max (max R₂ R₃) N₀)
  have hr_R1 : R₁ ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr_1 : 1 ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr_R2 : R₂ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hr_R3 : R₃ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hr_N0 : N₀ ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases hR₁ r hr_R1 with ⟨⟨s, hs, hY_ge⟩, hP1, hP2, hP3⟩
  refine ⟨Np r s, ?_, ?_⟩
  · have h1 : N₀ ≤ K0p r := le_trans hr_N0 (K0p_strictMono.id_le r)
    have h2 : K0p r ≤ Np r s := by
      rw [Np_eq, ← Kp_zero r]; exact (Kp_strictMono r).monotone (Nat.zero_le _)
    exact le_trans h1 h2
  · rw [EReal.coe_le_coe_iff]
    -- Split partialSum at Np r s into prefix Kp r s + block [Kp r s, Np r s)
    have hsplit_N : partialSum nSeq fFunc α (Np r s) =
        partialSum nSeq fFunc α (Kp r s) +
        ∑ k ∈ Finset.Ico (Kp r s) (Np r s), fFunc (Int.fract (α * (nSeq k : ℝ))) := by
      unfold partialSum
      have hle : Kp r s ≤ Np r s := by rw [Np_eq, Kp_succ]; omega
      rw [← Finset.sum_range_add_sum_Ico _ hle]
    -- Expand block sum as tsum over r'
    have hblock_tsum : ∑ k ∈ Finset.Ico (Kp r s) (Np r s), fFunc (Int.fract (α * (nSeq k : ℝ))) =
        ∑' r', wp r' * blockPieceSum r s r' α := by
      have h1 : ∑ k ∈ Finset.Ico (Kp r s) (Np r s), fFunc (Int.fract (α * (nSeq k : ℝ))) =
          ∑' r', ∑ k ∈ Finset.Ico (Kp r s) (Np r s),
            wp r' * fPiece r' (Int.fract (α * (nSeq k : ℝ))) := by
        unfold fFunc
        exact (Summable.tsum_finsetSum (fun k _ => hsum_α k)).symm
      rw [h1]
      congr 1; ext r'
      rw [← Finset.mul_sum, ← blockPieceSum_eq_range_sum hs]
    -- Split tsum over r' into (r' < r) + (r' = r) + (k + (r + 1))
    have hsum_block : Summable (fun r' => wp r' * blockPieceSum r s r' α) := by
      have h1 : (fun r' => wp r' * blockPieceSum r s r' α) =
          fun r' => ∑ k ∈ Finset.Ico (Kp r s) (Np r s),
            wp r' * fPiece r' (Int.fract (α * (nSeq k : ℝ))) := by
        ext r'; rw [← Finset.mul_sum, ← blockPieceSum_eq_range_sum hs]
      rw [h1]
      exact summable_sum (fun k _ => hsum_α k)
    have hNpos : (0 : ℝ) < (Np r s : ℝ) := by
      have : 1 ≤ Np r s := by rw [Np_eq, Kp_succ]; have := Bp_pos r s; omega
      positivity
    have hsplit_r : (∑' r', wp r' * blockPieceSum r s r' α) / (Np r s : ℝ) =
        (∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α) / (Np r s : ℝ) +
        wp r * (blockPieceSum r s r α / (Np r s : ℝ)) +
        ∑' k, wp (k + (r + 1)) * (blockPieceSum r s (k + (r + 1)) α / (Np r s : ℝ)) := by
      have hsum_div : Summable (fun r' => wp r' * (blockPieceSum r s r' α / (Np r s : ℝ))) := by
        have heq : (fun r' => wp r' * (blockPieceSum r s r' α / (Np r s : ℝ))) =
            fun r' => (wp r' * blockPieceSum r s r' α) / (Np r s : ℝ) := by ext r'; ring
        rw [heq]; exact hsum_block.div_const _
      have htsum_div : (∑' r', wp r' * blockPieceSum r s r' α) / (Np r s : ℝ) =
          ∑' r', wp r' * (blockPieceSum r s r' α / (Np r s : ℝ)) := by
        rw [← tsum_div_const]
        congr 1; ext r'; ring
      rw [htsum_div, ← hsum_div.sum_add_tsum_nat_add (r + 1), Finset.sum_range_succ, Finset.sum_div]
      have hfin_eq : ∑ r' ∈ Finset.range r, wp r' * (blockPieceSum r s r' α / (Np r s : ℝ)) =
          ∑ r' ∈ Finset.range r, wp r' * blockPieceSum r s r' α / (Np r s : ℝ) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hfin_eq]
    -- Lower bound on the main term: wp r * (blockPieceSum r s r α / Np r s) ≥ (1/12) * wp r * √(log M r)
    have hB_div_N : (1 / 2 : ℝ) ≤ (Bp r s : ℝ) / (Np r s : ℝ) := by
      have h1 : Kp r s ≤ Bp r s := by
        rw [Bp_eq]
        have hQ : 1 ≤ Qp r := Qp_pos r
        calc Kp r s = 1 * Kp r s := (one_mul _).symm
          _ ≤ Qp r * (Kp r s + Lprevp r) := Nat.mul_le_mul hQ (by omega)
      have h2 : Np r s ≤ 2 * Bp r s := by rw [Np_eq, Kp_succ]; omega
      have h2R : (Np r s : ℝ) ≤ 2 * (Bp r s : ℝ) := by exact_mod_cast h2
      rw [div_le_div_iff₀ (by norm_num) hNpos]
      linarith
    have hmain_ge : (1 / 12 : ℝ) * wp r * Real.sqrt (Real.log (Mp r : ℝ)) ≤
        wp r * (blockPieceSum r s r α / (Np r s : ℝ)) := by
      have hBpos : (0 : ℝ) < (Bp r s : ℝ) := by have := Bp_pos r s; positivity
      have heq : blockPieceSum r s r α / (Np r s : ℝ) =
          ((Bp r s : ℝ) / (Np r s : ℝ)) * (blockPieceSum r s r α / (Bp r s : ℝ)) := by
        field_simp [hBpos.ne', hNpos.ne']
      rw [heq]
      have h1 : (1 / 2 : ℝ) * Tp r ≤
          ((Bp r s : ℝ) / (Np r s : ℝ)) * (blockPieceSum r s r α / (Bp r s : ℝ)) :=
        mul_le_mul hB_div_N hY_ge (by linarith [Tp_ge_two r]) (by positivity)
      have h2 : (1 / 12 : ℝ) * Real.sqrt (Real.log (Mp r : ℝ)) = (1 / 2 : ℝ) * Tp r := by
        unfold Tp; ring
      have h3 := mul_le_mul_of_nonneg_left (h2 ▸ h1) (wp_pos r).le
      linarith
    -- Lower bound on partialSum / Np r s
    have havg_ge : (1 / 12 : ℝ) * wp r * Real.sqrt (Real.log (Mp r : ℝ)) - 3 ≤
        partialSum nSeq fFunc α (Np r s) / (Np r s : ℝ) := by
      rw [hsplit_N, add_div, hblock_tsum, hsplit_r]
      have ha1 := (abs_lt.mp (hP1 s hs)).1
      have ha2 := (abs_lt.mp (hP2 s hs)).1
      have ha3 := (abs_lt.mp (hP3 s hs)).1
      linarith
    -- Compare (1/12) * wp r * √(log M r) with (log M r)^(1/2 - 1/(r+1))
    have hlogM_pos : 0 < Real.log (Mp r : ℝ) := by linarith [log_Mp_ge_200 r]
    have hlogM_ge_one : 1 ≤ Real.log (Mp r : ℝ) := by linarith [log_Mp_ge_200 r]
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hpow_ge : 100 * ((r : ℝ) + 1) ≤
        wp r * (Real.log (Mp r : ℝ)) ^ (1 / ((r : ℝ) + 1)) := by
      have hbase := log_Mp_ge_target_pow r
      have hbase_nn : (0 : ℝ) ≤ ((100 * (r + 1) * Wp r : ℕ) : ℝ) := by positivity
      have hrpow := Real.rpow_le_rpow (pow_nonneg hbase_nn (r + 1)) hbase
        (show 0 ≤ 1 / ((r : ℝ) + 1) by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, Nat.cast_add, Nat.cast_one,
        mul_one_div_cancel hr1_pos.ne', Real.rpow_one] at hrpow
      have hWpos : (0 : ℝ) < (Wp r : ℝ) := by have := Wp_pos r; positivity
      have hmul := mul_le_mul_of_nonneg_left hrpow (wp_pos r).le
      unfold wp at hmul ⊢
      push_cast at hmul
      have hcancel : (1 / (Wp r : ℝ)) * (100 * ((r : ℝ) + 1) * (Wp r : ℝ)) =
          100 * ((r : ℝ) + 1) := by field_simp [hWpos.ne']
      linarith
    have hmain_rpow : 8 * ((r : ℝ) + 1) *
        (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) ≤
        (1 / 12 : ℝ) * wp r * Real.sqrt (Real.log (Mp r : ℝ)) := by
      have hsqrt_split : Real.sqrt (Real.log (Mp r : ℝ)) =
          (Real.log (Mp r : ℝ)) ^ (1 / ((r : ℝ) + 1)) *
          (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlogM_pos]
        congr 1; ring
      rw [hsqrt_split]
      have hfac_pos : 0 ≤ (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) :=
        Real.rpow_nonneg hlogM_pos.le _
      have h1 : (1 / 12 : ℝ) * (100 * ((r : ℝ) + 1)) ≤
          (1 / 12 : ℝ) * (wp r * (Real.log (Mp r : ℝ)) ^ (1 / ((r : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
      have h2 : 8 * ((r : ℝ) + 1) ≤ (1 / 12 : ℝ) * (100 * ((r : ℝ) + 1)) := by linarith
      have h3 : 8 * ((r : ℝ) + 1) * (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) ≤
          (1 / 12 : ℝ) * (wp r * (Real.log (Mp r : ℝ)) ^ (1 / ((r : ℝ) + 1))) *
          (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (le_trans h2 h1) hfac_pos
      linarith
    -- Upper bound on denominator (log log Np r s)^(1/2 - ε) ≤ 2 * (log M r)^(1/2 - 1/(r+1))
    have hll := log_log_Np_bounds hs
    have hll_pos : 0 < Real.log (Real.log (Np r s : ℝ)) := lt_of_lt_of_le (by norm_num) hll.1
    have hden_pos : 0 < (Real.log (Real.log (Np r s : ℝ))) ^ ((1 : ℝ) / 2 - ε) :=
      Real.rpow_pos_of_pos hll_pos _
    have hinv_r_le_eps : 1 / ((r : ℝ) + 1) ≤ ε := by
      have h1 : 1 / ε < (R₂ : ℝ) := hR₂
      have h2 : (R₂ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_R2
      have h3 : 1 / ε < (r : ℝ) + 1 := by linarith
      rw [div_le_iff₀ hr1_pos]
      rw [div_lt_iff₀ hε] at h3
      linarith
    have hexp_nonneg : 0 ≤ (1 : ℝ) / 2 - 1 / ((r : ℝ) + 1) := by
      have hr1 : (2 : ℝ) ≤ (r : ℝ) + 1 := by
        have : 2 ≤ r + 1 := by omega
        exact_mod_cast this
      have : 1 / ((r : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr1
      linarith
    have hlogM_rpow_ge_one : 1 ≤ (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) :=
      Real.one_le_rpow hlogM_ge_one hexp_nonneg
    have hden_le : (Real.log (Real.log (Np r s : ℝ))) ^ ((1 : ℝ) / 2 - ε) ≤
        2 * (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) := by
      by_cases heps : (1 : ℝ) / 2 - ε ≤ 0
      · have h1 : (Real.log (Real.log (Np r s : ℝ))) ^ ((1 : ℝ) / 2 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hll.1 heps
        linarith
      · push Not at heps
        have h1 : (Real.log (Real.log (Np r s : ℝ))) ^ ((1 : ℝ) / 2 - ε) ≤
            (3 * Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - ε) :=
          Real.rpow_le_rpow hll_pos.le hll.2 heps.le
        rw [Real.mul_rpow (by norm_num) hlogM_pos.le] at h1
        have h3_le : (3 : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ 2 := by
          have h3a : (3 : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (3 : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h3b : (3 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
            rw [← Real.sqrt_eq_rpow]
            have hsq : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            linarith
          exact le_trans h3a h3b
        have hM_le : (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - ε) ≤
            (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hlogM_ge_one (by linarith)
        have hprod : (3 : ℝ) ^ ((1 : ℝ) / 2 - ε) * (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - ε) ≤
            2 * (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) :=
          mul_le_mul h3_le hM_le (Real.rpow_nonneg hlogM_pos.le _) (by norm_num)
        exact le_trans h1 hprod
    -- Final division!
    rw [div_mul_eq_div_div, le_div_iff₀ hden_pos]
    have hC_le : C ≤ (r : ℝ) := by
      have : (R₃ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_R3
      linarith
    have hnum_ge : 2 * (r : ℝ) * (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) ≤
        partialSum nSeq fFunc α (Np r s) / (Np r s : ℝ) := by
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_1
      nlinarith
    have hC_mul : C * (Real.log (Real.log (Np r s : ℝ))) ^ ((1 : ℝ) / 2 - ε) ≤
        2 * (r : ℝ) * (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) := by
      by_cases hC0 : 0 ≤ C
      · calc C * (Real.log (Real.log (Np r s : ℝ))) ^ ((1 : ℝ) / 2 - ε)
            ≤ (r : ℝ) * (2 * (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1))) :=
              mul_le_mul hC_le hden_le hden_pos.le (by positivity)
          _ = 2 * (r : ℝ) * (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) := by ring
      · push Not at hC0
        have hneg : C * (Real.log (Real.log (Np r s : ℝ))) ^ ((1 : ℝ) / 2 - ε) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hC0.le hden_pos.le
        have hpos : 0 ≤ 2 * (r : ℝ) * (Real.log (Mp r : ℝ)) ^ ((1 : ℝ) / 2 - 1 / ((r : ℝ) + 1)) := by
          positivity
        linarith
    exact le_trans hC_mul hnum_ge

end Erdos995
