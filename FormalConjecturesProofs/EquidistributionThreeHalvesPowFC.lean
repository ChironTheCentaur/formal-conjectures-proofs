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

@[expose] public section

open scoped Topology

def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

namespace Equidistribution

def IsAccumulationPoint (x : ℝ) (s : ℕ → ℝ) : Prop :=
  x ∈ closure (Set.range s \ {x})

/-! ### Part 1: Transcendental non-equidistributed counterexample via a nested-interval Cantor set -/

private noncomputable def cantorR : ℝ := (3 / 2 : ℝ) ^ 10

private lemma cantorR_pos : 0 < cantorR := by
  unfold cantorR
  positivity

private lemma cantorR_ge : (41 : ℝ) ≤ cantorR := by
  unfold cantorR
  norm_num

private noncomputable def cantorK (ω : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | j + 1 => ⌈(cantorK ω j : ℝ) * cantorR⌉ + if ω j then 1 else 0

private noncomputable def cantorA (ω : ℕ → Bool) (j : ℕ) : ℝ :=
  (cantorK ω j : ℝ) / cantorR ^ j

private noncomputable def cantorB (ω : ℕ → Bool) (j : ℕ) : ℝ :=
  ((cantorK ω j : ℝ) + 1 / 20) / cantorR ^ j

private lemma cantorA_le_succ (ω : ℕ → Bool) (j : ℕ) :
    cantorA ω j ≤ cantorA ω (j + 1) := by
  unfold cantorA
  have hr : 0 < cantorR := cantorR_pos
  have hrj : 0 < cantorR ^ j := pow_pos hr j
  rw [pow_succ, div_le_div_iff₀ hrj (mul_pos hrj hr)]
  have hceil : (cantorK ω j : ℝ) * cantorR ≤ (cantorK ω (j + 1) : ℝ) := by
    simp only [cantorK]
    have h1 : (cantorK ω j : ℝ) * cantorR ≤ (⌈(cantorK ω j : ℝ) * cantorR⌉ : ℝ) :=
      Int.le_ceil _
    cases ω j <;> simp <;> linarith
  have hmul : (cantorK ω j : ℝ) * (cantorR ^ j * cantorR) =
      ((cantorK ω j : ℝ) * cantorR) * cantorR ^ j := by ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hceil hrj.le

private lemma cantorB_succ_le (ω : ℕ → Bool) (j : ℕ) :
    cantorB ω (j + 1) ≤ cantorB ω j := by
  unfold cantorB
  have hr : 0 < cantorR := cantorR_pos
  have hrj : 0 < cantorR ^ j := pow_pos hr j
  rw [pow_succ, div_le_div_iff₀ (mul_pos hrj hr) hrj]
  have hstep : (cantorK ω (j + 1) : ℝ) + 1 / 20 ≤
      (cantorK ω j : ℝ) * cantorR + cantorR / 20 := by
    simp only [cantorK]
    have h1 : (⌈(cantorK ω j : ℝ) * cantorR⌉ : ℝ) < (cantorK ω j : ℝ) * cantorR + 1 :=
      Int.ceil_lt_add_one _
    have hR : (41 : ℝ) ≤ cantorR := cantorR_ge
    cases ω j <;> simp <;> linarith
  have hmul : ((cantorK ω j : ℝ) + 1 / 20) * (cantorR ^ j * cantorR) =
      ((cantorK ω j : ℝ) * cantorR + cantorR / 20) * cantorR ^ j := by ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hstep hrj.le

private lemma cantorA_mono (ω : ℕ → Bool) : Monotone (cantorA ω) :=
  monotone_nat_of_le_succ (cantorA_le_succ ω)

private lemma cantorB_anti (ω : ℕ → Bool) : Antitone (cantorB ω) :=
  antitone_nat_of_succ_le (cantorB_succ_le ω)

private lemma cantorA_le_cantorB (ω : ℕ → Bool) (i j : ℕ) :
    cantorA ω i ≤ cantorB ω j := by
  calc cantorA ω i
      ≤ cantorA ω (max i j) := cantorA_mono ω (le_max_left i j)
    _ ≤ cantorB ω (max i j) := by
        unfold cantorA cantorB
        have hpos : 0 < cantorR ^ max i j := pow_pos cantorR_pos _
        exact div_le_div_of_nonneg_right (by linarith) hpos.le
    _ ≤ cantorB ω j := cantorB_anti ω (le_max_right i j)

private noncomputable def cantorX (ω : ℕ → Bool) : ℝ :=
  sSup (Set.range (cantorA ω))

private lemma cantorX_bounds (ω : ℕ → Bool) (j : ℕ) :
    cantorA ω j ≤ cantorX ω ∧ cantorX ω ≤ cantorB ω j := by
  have hbdd : BddAbove (Set.range (cantorA ω)) := by
    refine ⟨cantorB ω 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact cantorA_le_cantorB ω i 0
  refine ⟨le_csSup hbdd ⟨j, rfl⟩, csSup_le ⟨cantorA ω 0, ⟨0, rfl⟩⟩ ?_⟩
  rintro _ ⟨i, rfl⟩
  exact cantorA_le_cantorB ω i j

private lemma cantorK_eq_of_eq_lt {ω₁ ω₂ : ℕ → Bool} {j : ℕ}
    (h : ∀ i < j, ω₁ i = ω₂ i) : cantorK ω₁ j = cantorK ω₂ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev : cantorK ω₁ j = cantorK ω₂ j :=
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    simp only [cantorK, hprev, h j (Nat.lt_succ_self j)]

private lemma cantorX_injective : Function.Injective cantorX := by
  classical
  intro ω₁ ω₂ hEq
  by_contra hne
  have hex : ∃ n, ω₁ n ≠ ω₂ n := Function.ne_iff.mp hne
  let j := Nat.find hex
  have hj : ω₁ j ≠ ω₂ j := Nat.find_spec hex
  have hk : cantorK ω₁ j = cantorK ω₂ j :=
    cantorK_eq_of_eq_lt fun i hi => by
      by_contra h'
      exact Nat.find_min hex hi h'
  have hpos : 0 < cantorR ^ (j + 1) := pow_pos cantorR_pos (j + 1)
  cases h1 : ω₁ j <;> cases h2 : ω₂ j
  · exact hj (h1.trans h2.symm)
  · have hle1 : cantorX ω₁ ≤ cantorB ω₁ (j + 1) := (cantorX_bounds ω₁ (j + 1)).2
    have hle2 : cantorA ω₂ (j + 1) ≤ cantorX ω₂ := (cantorX_bounds ω₂ (j + 1)).1
    have hlt : cantorB ω₁ (j + 1) < cantorA ω₂ (j + 1) := by
      unfold cantorB cantorA
      rw [div_lt_div_iff_of_pos_right hpos]
      simp only [cantorK, hk, h1, h2]
      norm_num
    linarith
  · have hle1 : cantorA ω₁ (j + 1) ≤ cantorX ω₁ := (cantorX_bounds ω₁ (j + 1)).1
    have hle2 : cantorX ω₂ ≤ cantorB ω₂ (j + 1) := (cantorX_bounds ω₂ (j + 1)).2
    have hlt : cantorB ω₂ (j + 1) < cantorA ω₁ (j + 1) := by
      unfold cantorB cantorA
      rw [div_lt_div_iff_of_pos_right hpos]
      simp only [cantorK, hk, h1, h2]
      norm_num
    linarith
  · exact hj (h1.trans h2.symm)

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have h := congrFun hn n
  cases hfn : f n n <;> simp [hfn] at h

private lemma countable_polynomial_rat : Countable (Polynomial ℚ) := by
  let f : Polynomial ℚ → List ℚ := fun p =>
    List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i
  refine Function.Injective.countable (f := f) ?_
  intro p q h
  have hlen : p.natDegree = q.natDegree := by
    have h0 := congrArg List.length h
    simp only [f, List.length_ofFn] at h0
    omega
  ext n
  by_cases hn : n < p.natDegree + 1
  · have hn' : n < q.natDegree + 1 := by omega
    have hget := congrArg (fun l : List ℚ => l[n]?) h
    dsimp only [f] at hget
    rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
    simp only [hn, hn', ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  · have hp : p.natDegree < n := by omega
    have hq : q.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp,
      Polynomial.coeff_eq_zero_of_natDegree_lt hq]

private lemma countable_isAlgebraic_rat : ({x : ℝ | IsAlgebraic ℚ x}).Countable := by
  have : Countable (Polynomial ℚ) := countable_polynomial_rat
  have hsub : {x : ℝ | IsAlgebraic ℚ x} ⊆
      ⋃ p : {p : Polynomial ℚ // p ≠ 0},
        {x : ℝ | Polynomial.aeval x p.1 = 0} := by
    rintro x ⟨p, hp0, hpx⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpx⟩
  refine (Set.countable_iUnion fun p => ?_).mono hsub
  have hmap : p.1.map (algebraMap ℚ ℝ) ≠ 0 :=
    Polynomial.map_ne_zero p.2
  have hfin : ({x : ℝ | Polynomial.aeval x p.1 = 0}).Finite := by
    refine (p.1.map (algebraMap ℚ ℝ)).roots.toFinset.finite_toSet.subset ?_
    intro x hx
    change Polynomial.aeval x p.1 = 0 at hx
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap]
    exact hx
  exact hfin.countable

private lemma exists_transcendental_cantorX :
    ∃ ω : ℕ → Bool, Transcendental ℚ (cantorX ω) := by
  by_contra hall
  push Not at hall
  have hsub : Set.range cantorX ⊆ {x : ℝ | IsAlgebraic ℚ x} := by
    rintro _ ⟨ω, rfl⟩
    exact not_not.mp (hall ω)
  have hc : (Set.range cantorX).Countable := countable_isAlgebraic_rat.mono hsub
  have : Countable (Set.range cantorX) := hc.to_subtype
  have hcb : Countable (ℕ → Bool) :=
    Function.Injective.countable
      (f := fun ω => (⟨cantorX ω, ⟨ω, rfl⟩⟩ : Set.range cantorX))
      (fun _ _ h => cantorX_injective (congrArg Subtype.val h))
  exact not_countable_nat_bool hcb

private lemma cantorX_fract_mem (ω : ℕ → Bool) (j : ℕ) :
    Int.fract (cantorX ω * (3 / 2 : ℝ) ^ (10 * j)) ∈ Set.Icc (0 : ℝ) (1 / 20) := by
  have hpow : (3 / 2 : ℝ) ^ (10 * j) = cantorR ^ j := by
    unfold cantorR
    rw [pow_mul]
  rw [hpow]
  obtain ⟨hlo, hhi⟩ := cantorX_bounds ω j
  unfold cantorA at hlo
  unfold cantorB at hhi
  have hpos : 0 < cantorR ^ j := pow_pos cantorR_pos j
  have hlo' : (cantorK ω j : ℝ) ≤ cantorX ω * cantorR ^ j :=
    (div_le_iff₀ hpos).mp hlo
  have hhi' : cantorX ω * cantorR ^ j ≤ (cantorK ω j : ℝ) + 1 / 20 :=
    (le_div_iff₀ hpos).mp hhi
  have hfl : ⌊cantorX ω * cantorR ^ j⌋ = cantorK ω j := by
    rw [Int.floor_eq_iff]
    exact ⟨hlo', by linarith⟩
  rw [Int.fract, hfl]
  exact ⟨by linarith, by linarith⟩

theorem isEquidistributedModuloOne_transcendental_three_halves_pow :
    ¬ ∀ x : ℝ, Transcendental ℚ x →
      IsEquidistributedModuloOne (fun n ↦ x * (3 / 2 : ℝ) ^ n) := by
  intro hall
  obtain ⟨ω, htr⟩ := exists_transcendental_cantorX
  have heq := hall (cantorX ω) htr 0 (1 / 20) (by norm_num)
    (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hlt : ((1 / 20 : ℝ) - 0) / (1 - 0) < 1 / 10 := by norm_num
  have hev := heq.eventually (gt_mem_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let N : ℕ := M + 1
  have hNM : M ≤ 10 * N := by omega
  have hupper : (((Finset.range (10 * N)).filter
      fun m => Int.fract (cantorX ω * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 20)).card : ℝ) /
      ((10 * N : ℕ) : ℝ) < 1 / 10 := hM (10 * N) hNM
  have hcard : N ≤ ((Finset.range (10 * N)).filter
      fun m => Int.fract (cantorX ω * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 20)).card := by
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ ≤ ((Finset.range (10 * N)).filter
            fun m => Int.fract (cantorX ω * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 20)).card := by
          refine Finset.card_le_card_of_injOn (fun j => 10 * j) ?_ ?_
          · intro j hj
            rw [Finset.mem_coe, Finset.mem_range] at hj
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
            dsimp only
            exact ⟨by omega, cantorX_fract_mem ω j⟩
          · intro j₁ _ j₂ _ h
            exact Nat.eq_of_mul_eq_mul_left (by omega) h
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlower : (1 / 10 : ℝ) ≤
      (((Finset.range (10 * N)).filter
        fun m => Int.fract (cantorX ω * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 20)).card : ℝ) /
        ((10 * N : ℕ) : ℝ) := by
    have hcardR : (N : ℝ) ≤
        (((Finset.range (10 * N)).filter
          fun m => Int.fract (cantorX ω * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 20)).card : ℝ) := by
      exact_mod_cast hcard
    have hden : ((10 * N : ℕ) : ℝ) = 10 * (N : ℝ) := by push_cast; ring
    rw [hden, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-! ### Part 2: Infinitely many accumulation points of `Int.fract ((3 / 2) ^ n)` -/

private noncomputable def fracPow (n : ℕ) : ℝ :=
  Int.fract ((3 / 2 : ℝ) ^ n)

private lemma fracPow_mem_Icc (n : ℕ) : fracPow n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private lemma fracPow_injective : Function.Injective fracPow := by
  intro m n h
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hz : (3 / 2 : ℝ) ^ n - (3 / 2 : ℝ) ^ m =
      ((⌊(3 / 2 : ℝ) ^ n⌋ - ⌊(3 / 2 : ℝ) ^ m⌋ : ℤ) : ℝ) := by
    have hsub : Int.fract ((3 / 2 : ℝ) ^ n) = Int.fract ((3 / 2 : ℝ) ^ m) := h.symm
    simp only [Int.fract] at hsub
    push_cast
    linarith
  set z : ℤ := ⌊(3 / 2 : ℝ) ^ n⌋ - ⌊(3 / 2 : ℝ) ^ m⌋
  have hkeyR : ((3 : ℤ) ^ n - 3 ^ m * 2 ^ (n - m) : ℝ) = (z : ℝ) * (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hm : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    have e1 : (3 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = (3 : ℝ) ^ n := by
      rw [div_pow, div_mul_cancel₀ _ h2]
    have e2 : (3 / 2 : ℝ) ^ m * (2 : ℝ) ^ n = (3 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
      rw [hm, ← mul_assoc, div_pow, div_mul_cancel₀ _ (by positivity)]
    push_cast
    rw [← e1, ← e2, ← sub_mul, hz]
  have hkey : (3 : ℤ) ^ n - 3 ^ m * 2 ^ (n - m) = z * 2 ^ n := by
    exact_mod_cast hkeyR
  have h3eq : (3 : ℤ) ^ n = z * 2 ^ n + 3 ^ m * 2 ^ (n - m) := by linarith
  have hdvd1 : (2 : ℤ) ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have hdvd2 : (2 : ℤ) ∣ 2 ^ (n - m) := dvd_pow_self 2 (by omega)
  have heven : Even ((3 : ℤ) ^ n) := by
    rw [even_iff_two_dvd, h3eq]
    exact dvd_add (dvd_mul_of_dvd_right hdvd1 z) (dvd_mul_of_dvd_right hdvd2 _)
  have hodd : Odd ((3 : ℤ) ^ n) := Odd.pow ⟨1, by norm_num⟩
  exact (Int.not_even_iff_odd.mpr hodd) heven

private lemma isAccumulationPoint_mem_Icc {x : ℝ}
    (hx : IsAccumulationPoint x fracPow) : x ∈ Set.Icc (0 : ℝ) 1 := by
  have hsub : Set.range fracPow \ {x} ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨⟨n, rfl⟩, -⟩
    exact fracPow_mem_Icc n
  exact (isClosed_Icc.closure_subset_iff.mpr hsub) hx

private lemma fracPow_succ_eq (n : ℕ) :
    ∃ b k : ℤ, (b = 0 ∨ b = 1) ∧
      fracPow (n + 1) = (3 / 2 : ℝ) * fracPow n + (b : ℝ) / 2 - (k : ℝ) := by
  let q : ℤ := ⌊(3 / 2 : ℝ) ^ n⌋
  let t : ℤ := q / 2
  let b : ℤ := q % 2
  let k : ℤ := ⌊(3 / 2 : ℝ) ^ (n + 1)⌋ - 3 * t - b
  refine ⟨b, k, Int.emod_two_eq_zero_or_one q, ?_⟩
  have hq : (q : ℝ) = 2 * (t : ℝ) + (b : ℝ) := by
    have hdiv : q = 2 * t + b := by omega
    exact_mod_cast hdiv
  have hpow : (3 / 2 : ℝ) ^ (n + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n := pow_succ' _ n
  have hcur : (3 / 2 : ℝ) ^ n = (q : ℝ) + fracPow n := by
    dsimp only [fracPow, q]
    rw [Int.fract]
    ring
  have hsucc : fracPow (n + 1) = (3 / 2 : ℝ) ^ (n + 1) - (⌊(3 / 2 : ℝ) ^ (n + 1)⌋ : ℝ) := rfl
  have hk : (k : ℝ) = (⌊(3 / 2 : ℝ) ^ (n + 1)⌋ : ℝ) - 3 * (t : ℝ) - (b : ℝ) := by
    dsimp only [k]
    push_cast
    ring
  linarith

private lemma eventually_near_accPts {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p, IsAccumulationPoint p fracPow ∧ |fracPow n - p| < δ := by
  by_contra hall
  push Not at hall
  let A : Set ℕ := {n : ℕ | ∀ p, IsAccumulationPoint p fracPow → δ ≤ |fracPow n - p|}
  have hAinf : A.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨n, hn, hdist⟩ := hall (N + 1)
    exact ⟨n, hdist, by omega⟩
  have himgInf : (fracPow '' A).Infinite := hAinf.image fracPow_injective.injOn
  have hsub : fracPow '' A ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨n, -, rfl⟩
    exact fracPow_mem_Icc n
  obtain ⟨x, -, hx⟩ := himgInf.exists_accPt_of_subset_isCompact isCompact_Icc hsub
  have hxcl : x ∈ closure (fracPow '' A \ {x}) :=
    mem_closure_iff_clusterPt.2 (accPt_principal_iff_clusterPt.1 hx)
  have hxAcc : IsAccumulationPoint x fracPow := by
    have hmono : fracPow '' A \ {x} ⊆ Set.range fracPow \ {x} :=
      Set.sdiff_subset_sdiff_left (Set.image_subset_range _ _)
    exact closure_mono hmono hxcl
  obtain ⟨y, hyball, ⟨⟨n, hnA, rfl⟩, -⟩⟩ :=
    mem_closure_iff_nhds.1 hxcl (Metric.ball x δ) (Metric.ball_mem_nhds x hδ)
  rw [Metric.mem_ball, Real.dist_eq] at hyball
  have hge : δ ≤ |fracPow n - x| := hnA x hxAcc
  linarith

private lemma three_halves_pow_ge (k : ℕ) : 1 + (k : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ']
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith

theorem isAccumulationPoint_three_halves_pow_infinite :
    {x | IsAccumulationPoint x (fun n => Int.fract <| (3 / 2 : ℝ)^n)}.Infinite := by
  classical
  change {x | IsAccumulationPoint x fracPow}.Infinite
  by_contra hnotinf
  have hfin : ({x | IsAccumulationPoint x fracPow}).Finite := Set.not_infinite.mp hnotinf
  let S : Finset ℝ := hfin.toFinset
  have hS_mem : ∀ x, x ∈ S ↔ IsAccumulationPoint x fracPow := fun x =>
    Set.Finite.mem_toFinset hfin
  let Bset : Finset ℤ := {0, 1}
  let Kset : Finset ℤ := {-1, 0, 1, 2}
  let T : Finset ℝ :=
    S ∪ S.biUnion fun p => Bset.biUnion fun (b : ℤ) =>
      Kset.image fun (k : ℤ) => (3 / 2 : ℝ) * p + (b : ℝ) / 2 - (k : ℝ)
  let D : Finset ℝ :=
    insert (1 / 4 : ℝ)
      (((T ×ˢ T).filter fun xy => xy.1 ≠ xy.2).image fun xy => |xy.1 - xy.2|)
  have hDne : D.Nonempty := Finset.insert_nonempty _ _
  let Δ : ℝ := D.min' hDne
  have hΔ_pos : 0 < Δ := by
    have hmem : Δ ∈ D := Finset.min'_mem D hDne
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · rw [h1]; norm_num
    · obtain ⟨⟨u, v⟩, huv, hEq⟩ := Finset.mem_image.mp h2
      have hne : u ≠ v := (Finset.mem_filter.mp huv).2
      rw [← hEq]
      exact abs_sub_pos.mpr hne
  have hΔ_le : Δ ≤ 1 / 4 := Finset.min'_le D (1 / 4) (Finset.mem_insert_self _ _)
  have hT_sep : ∀ u ∈ T, ∀ v ∈ T, |u - v| < Δ → u = v := by
    intro u hu v hv hlt
    by_contra hne
    have hmem : |u - v| ∈ D := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hne⟩, rfl⟩
    have hle : Δ ≤ |u - v| := Finset.min'_le D _ hmem
    linarith
  let δ : ℝ := Δ / 3
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := eventually_near_accPts hδ_pos
  have hp_ex : ∀ k : ℕ, ∃ q, IsAccumulationPoint q fracPow ∧ |fracPow (N + k) - q| < δ :=
    fun k => hN (N + k) (Nat.le_add_right N k)
  let p : ℕ → ℝ := fun k => (hp_ex k).choose
  have hp_acc : ∀ k, IsAccumulationPoint (p k) fracPow := fun k => (hp_ex k).choose_spec.1
  have hp_dist : ∀ k, |fracPow (N + k) - p k| < δ := fun k => (hp_ex k).choose_spec.2
  let ε : ℕ → ℝ := fun k => fracPow (N + k) - p k
  have hε_step : ∀ k, ε (k + 1) = (3 / 2 : ℝ) * ε k := by
    intro k
    obtain ⟨b, c, hb, hrec⟩ := fracPow_succ_eq (N + k)
    have hεk : |ε k| < δ := hp_dist k
    have hεk1 : |ε (k + 1)| < δ := hp_dist (k + 1)
    have hdiff : ((3 / 2 : ℝ) * p k + (b : ℝ) / 2 - (c : ℝ)) - p (k + 1) =
        ε (k + 1) - (3 / 2 : ℝ) * ε k := by
      have h1 : fracPow (N + (k + 1)) = p (k + 1) + ε (k + 1) := by
        simp only [ε]; ring
      have h2 : fracPow (N + k) = p k + ε k := by
        simp only [ε]; ring
      have h3 : N + k + 1 = N + (k + 1) := by omega
      rw [h3, h1, h2] at hrec
      linarith
    have habs : |((3 / 2 : ℝ) * p k + (b : ℝ) / 2 - (c : ℝ)) - p (k + 1)| < Δ := by
      rw [hdiff]
      have htri : |ε (k + 1) - (3 / 2 : ℝ) * ε k| ≤ |ε (k + 1)| + (3 / 2 : ℝ) * |ε k| := by
        calc |ε (k + 1) - (3 / 2 : ℝ) * ε k|
            = |ε (k + 1) + (-((3 / 2 : ℝ) * ε k))| := by ring_nf
          _ ≤ |ε (k + 1)| + |-((3 / 2 : ℝ) * ε k)| := abs_add_le _ _
          _ = |ε (k + 1)| + (3 / 2 : ℝ) * |ε k| := by
              rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith [show δ = Δ / 3 from rfl]
    have hpk_Icc := isAccumulationPoint_mem_Icc (hp_acc k)
    have hpk1_Icc := isAccumulationPoint_mem_Icc (hp_acc (k + 1))
    have hb_bounds : (0 : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) ≤ 1 := by
      rcases hb with rfl | rfl <;> norm_num
    have hc_mem : c ∈ Kset := by
      have hlt_q : |((3 / 2 : ℝ) * p k + (b : ℝ) / 2 - (c : ℝ)) - p (k + 1)| < 1 / 4 :=
        lt_of_lt_of_le habs hΔ_le
      rw [abs_lt] at hlt_q
      have hlo : (-2 : ℝ) < (c : ℝ) := by linarith [hpk_Icc.1, hpk1_Icc.2, hb_bounds.1]
      have hhi : (c : ℝ) < 3 := by linarith [hpk_Icc.2, hpk1_Icc.1, hb_bounds.2]
      have hloZ : (-2 : ℤ) < c := by exact_mod_cast hlo
      have hhiZ : c < (3 : ℤ) := by exact_mod_cast hhi
      have hc_cases : c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 := by omega
      simp only [Kset, Finset.mem_insert, Finset.mem_singleton]
      exact hc_cases
    have hb_mem : b ∈ Bset := by
      simp only [Bset, Finset.mem_insert, Finset.mem_singleton]
      exact hb
    have hpk_S : p k ∈ S := (hS_mem _).mpr (hp_acc k)
    have hpk1_S : p (k + 1) ∈ S := (hS_mem _).mpr (hp_acc (k + 1))
    have hu_T : (3 / 2 : ℝ) * p k + (b : ℝ) / 2 - (c : ℝ) ∈ T := by
      refine Finset.mem_union_right _ ?_
      refine Finset.mem_biUnion.mpr ⟨p k, hpk_S, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨b, hb_mem, ?_⟩
      exact Finset.mem_image.mpr ⟨c, hc_mem, rfl⟩
    have hv_T : p (k + 1) ∈ T := Finset.mem_union_left _ hpk1_S
    have heq : (3 / 2 : ℝ) * p k + (b : ℝ) / 2 - (c : ℝ) = p (k + 1) :=
      hT_sep _ hu_T _ hv_T habs
    linarith
  have hε_pow : ∀ k, ε k = (3 / 2 : ℝ) ^ k * ε 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hε_step k, ih, pow_succ']; ring
  have hε0 : ε 0 = 0 := by
    by_contra hne
    have hpos : 0 < |ε 0| := abs_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (δ / |ε 0|))
    have hlt : |ε k| < δ := hp_dist k
    rw [hε_pow k, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ k)] at hlt
    have hbound : (3 / 2 : ℝ) ^ k < δ / |ε 0| := (lt_div_iff₀ hpos).mpr hlt
    have hge := three_halves_pow_ge k
    linarith
  have hsub : Set.range (fun k : ℕ => fracPow (N + k)) ⊆ {x | IsAccumulationPoint x fracPow} := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hεk : ε k = 0 := by rw [hε_pow k, hε0, mul_zero]
    have heq : fracPow (N + k) = p k := sub_eq_zero.mp hεk
    rw [heq]
    exact hp_acc k
  have hshift_inj : Function.Injective (fun k : ℕ => fracPow (N + k)) := fun a b h =>
    Nat.add_left_cancel (fracPow_injective h)
  exact (Set.infinite_range_of_injective hshift_inj) (hfin.subset hsub)

end Equidistribution
