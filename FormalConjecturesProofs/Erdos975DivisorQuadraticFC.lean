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

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

/-- Sum of $\tau(f(n))$ from `0` to `⌊x⌋` for a polynomial $f \in \mathbb{Z}[X]$.

Here $\tau$ is the divisor counting function, which is `σ 0` in mathlib.
Also, for simplicity, we use `Nat.floor` to convert rational values to natural numbers, instead of
dealing with negative values. -/
noncomputable def Erdos975Sum (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, σ 0 ⌊f.eval ↑n⌋₊

/-! ### Step 1: Exact hyperbola split for `σ 0 (n ^ 2 + 1)` -/

private lemma floor_eval_X_sq_add_one (n : ℕ) :
    ⌊((X ^ 2 + 1 : ℤ[X]).eval (n : ℤ))⌋₊ = n ^ 2 + 1 := by
  have h : ((X ^ 2 + 1 : ℤ[X]).eval (n : ℤ)) = ((n ^ 2 + 1 : ℕ) : ℤ) := by
    simp
  rw [h, Nat.floor_natCast]

private lemma sigma_zero_sq_add_one {n : ℕ} (hn : 1 ≤ n) :
    σ 0 (n ^ 2 + 1) = 2 * ((n ^ 2 + 1).divisors.filter (· ≤ n)).card := by
  rw [ArithmeticFunction.sigma_zero_apply]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (n ^ 2 + 1).divisors) (p := (· ≤ n))
  have hbij : ((n ^ 2 + 1).divisors.filter (fun d => ¬ d ≤ n)).card =
      ((n ^ 2 + 1).divisors.filter (· ≤ n)).card := by
    refine Finset.card_bij (fun d _ => (n ^ 2 + 1) / d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, hne⟩, hgt⟩
      have hmul : d * ((n ^ 2 + 1) / d) = n ^ 2 + 1 := Nat.mul_div_cancel' hdvd
      refine ⟨⟨⟨d, by rw [mul_comm, hmul]⟩, hne⟩, ?_⟩
      by_contra hq
      push Not at hq hgt
      have h1 : (n + 1) * (n + 1) ≤ d * ((n ^ 2 + 1) / d) := Nat.mul_le_mul hgt hq
      rw [hmul] at h1
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have hm1 : d₁ * ((n ^ 2 + 1) / d₁) = n ^ 2 + 1 := Nat.mul_div_cancel' hd₁.1.1
      have hm2 : d₂ * ((n ^ 2 + 1) / d₂) = n ^ 2 + 1 := Nat.mul_div_cancel' hd₂.1.1
      have hqpos : 0 < (n ^ 2 + 1) / d₁ :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm1; exact Nat.succ_ne_zero _ hm1.symm
      rw [heq] at hm1
      exact Nat.eq_of_mul_eq_mul_right (heq ▸ hqpos) (hm1.trans hm2.symm)
    · intro b hb
      rw [Finset.mem_filter, Nat.mem_divisors] at hb
      rcases hb with ⟨⟨hbvd, hne⟩, hble⟩
      refine ⟨(n ^ 2 + 1) / b, ?_, ?_⟩
      · rw [Finset.mem_filter, Nat.mem_divisors]
        have hmul : b * ((n ^ 2 + 1) / b) = n ^ 2 + 1 := Nat.mul_div_cancel' hbvd
        refine ⟨⟨⟨b, by rw [mul_comm, hmul]⟩, hne⟩, ?_⟩
        intro hq
        have h1 : b * ((n ^ 2 + 1) / b) ≤ n * n := Nat.mul_le_mul hble hq
        rw [hmul] at h1
        nlinarith
      · have hmul : b * ((n ^ 2 + 1) / b) = n ^ 2 + 1 := Nat.mul_div_cancel' hbvd
        have hqpos : 0 < (n ^ 2 + 1) / b :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; exact Nat.succ_ne_zero _ hmul.symm
        exact Nat.div_eq_of_eq_mul_left hqpos hmul.symm
  omega

private lemma sum_sigma_zero_sq_add_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, σ 0 (n ^ 2 + 1) =
      2 * ∑ d ∈ Finset.Icc 1 N, ((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, σ 0 (n ^ 2 + 1) =
      ∑ n ∈ Finset.Icc 1 N, 2 * ((n ^ 2 + 1).divisors.filter (· ≤ n)).card := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact sigma_zero_sq_add_one (Finset.mem_Icc.mp hn).1
  rw [h1, ← Finset.mul_sum]
  congr 1
  have h2 : ∀ n ∈ Finset.Icc 1 N,
      ((n ^ 2 + 1).divisors.filter (· ≤ n)).card =
        ∑ d ∈ Finset.Icc 1 N, if d ≤ n ∧ d ∣ n ^ 2 + 1 then 1 else 0 := by
    intro n hn
    have hset : (n ^ 2 + 1).divisors.filter (· ≤ n) =
        (Finset.Icc 1 N).filter (fun d => d ≤ n ∧ d ∣ n ^ 2 + 1) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hdle⟩
        have hdpos : 1 ≤ d := by
          by_contra h0
          have h0' : d = 0 := by omega
          rw [h0', zero_dvd_iff] at hdvd
          omega
        exact ⟨⟨hdpos, le_trans hdle (Finset.mem_Icc.mp hn).2⟩, hdle, hdvd⟩
      · rintro ⟨_, hdle, hdvd⟩
        exact ⟨⟨hdvd, by positivity⟩, hdle⟩
    rw [hset, Finset.card_filter]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.card_filter]
  have h3 : (∑ n ∈ Finset.Icc 1 N, if d ≤ n ∧ d ∣ n ^ 2 + 1 then 1 else 0) =
      ∑ n ∈ Finset.Icc 1 N, if d ≤ n then (if d ∣ n ^ 2 + 1 then 1 else 0) else 0 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp_all
  rw [h3, ← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hd1 := (Finset.mem_Icc.mp hd).1
  omega

private lemma erdos975Sum_X_sq_add_one (x : ℝ) :
    Erdos975Sum (X ^ 2 + 1) x =
      1 + 2 * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        (((Finset.Icc d ⌊x⌋₊).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) := by
  unfold Erdos975Sum
  have hIic : Finset.Iic ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIic, Finset.sum_insert (by simp)]
  simp_rw [floor_eval_X_sq_add_one]
  have h0 : ((σ 0 (0 ^ 2 + 1) : ℕ) : ℝ) = 1 := by simp
  rw [h0]
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (σ 0 (n ^ 2 + 1) : ℝ)) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, σ 0 (n ^ 2 + 1) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hsum, sum_sigma_zero_sq_add_one]
  push_cast
  rfl

/-! ### Step 2: Residue count `rho` and exact periodicity -/

private def rho (d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun r => d ∣ r ^ 2 + 1)).card

private lemma dvd_sq_add_one_mod_iff {d n : ℕ} :
    d ∣ n ^ 2 + 1 ↔ d ∣ (n % d) ^ 2 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

private lemma card_Ico_add_eq_rho {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    ((Finset.Ico a (a + d)).filter (fun n => d ∣ n ^ 2 + 1)).card = rho d := by
  unfold rho
  refine Finset.card_bij (fun n _ => n % d) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), dvd_sq_add_one_mod_iff.mp hn.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have h1 := Nat.div_add_mod n₁ d
    have h2 := Nat.div_add_mod n₂ d
    have hdiv : n₁ / d = n₂ / d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : d * (n₁ / d) + d ≤ d * (n₂ / d) := by
          have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlt)
          linarith
        omega
      · have : d * (n₂ / d) + d ≤ d * (n₁ / d) := by
          have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hgt)
          linarith
        omega
    rw [← h1, ← h2, hdiv, heq]
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    let k := (r + d - a % d) % d
    have hamod : a % d < d := Nat.mod_lt _ (by omega)
    have hklt : k < d := Nat.mod_lt _ (by omega)
    have hmod : (a + k) % d = r := by
      calc (a + k) % d
          = (a % d + k % d) % d := Nat.add_mod a k d
        _ = (a % d + (r + d - a % d) % d) % d := by dsimp only [k]; rw [Nat.mod_mod]
        _ = (a % d + (r + d - a % d)) % d := by rw [Nat.add_mod_mod]
        _ = (r + d) % d := by congr 1; omega
        _ = r % d := Nat.add_mod_right r d
        _ = r := Nat.mod_eq_of_lt hr.1
    refine ⟨a + k, ?_, hmod⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, dvd_sq_add_one_mod_iff.mpr (hmod.symm ▸ hr.2)⟩

private lemma card_Ico_mul_eq_mul_rho {d : ℕ} (hd : 1 ≤ d) (a q : ℕ) :
    ((Finset.Ico a (a + q * d)).filter (fun n => d ∣ n ^ 2 + 1)).card = q * rho d := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico a (a + (q + 1) * d) =
        Finset.Ico a (a + q * d) ∪ Finset.Ico (a + q * d) (a + q * d + d) := by
      have hle1 : a ≤ a + q * d := Nat.le_add_right a (q * d)
      have hle2 : a + q * d ≤ a + q * d + d := Nat.le_add_right _ d
      rw [show a + (q + 1) * d = a + q * d + d by ring]
      exact (Finset.Ico_union_Ico_eq_Ico hle1 hle2).symm
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [ih, card_Ico_add_eq_rho hd]
      ring
    · exact (Finset.Ico_disjoint_Ico_consecutive a (a + q * d) (a + q * d + d)).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma abs_card_Icc_sub_approx {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    |(((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
        (N : ℝ) * (rho d : ℝ) / (d : ℝ)| ≤ 2 * (rho d : ℝ) := by
  let L := N + 1 - d
  let q := L / d
  let rem := L % d
  have hL : d + q * d + rem = N + 1 := by
    have h1 : q * d + rem = L := by
      dsimp only [q, rem]
      rw [mul_comm]
      exact Nat.div_add_mod L d
    have h2 : d + L = N + 1 := by
      dsimp only [L]
      omega
    omega
  have hrem : rem < d := Nat.mod_lt L (by omega)
  have hIcc : Finset.Icc d N =
      Finset.Ico d (d + q * d) ∪ Finset.Ico (d + q * d) (d + q * d + rem) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← hL]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right d (q * d))
      (Nat.le_add_right (d + q * d) rem)).symm
  have hcard : ((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card =
      q * rho d + ((Finset.Ico (d + q * d) (d + q * d + rem)).filter
        (fun n => d ∣ n ^ 2 + 1)).card := by
    rw [hIcc, Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [card_Ico_mul_eq_mul_rho hd]
    · exact (Finset.Ico_disjoint_Ico_consecutive d (d + q * d) (d + q * d + rem)).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let R := ((Finset.Ico (d + q * d) (d + q * d + rem)).filter (fun n => d ∣ n ^ 2 + 1)).card
  have hR_le : R ≤ rho d := by
    calc R
        ≤ ((Finset.Ico (d + q * d) (d + q * d + d)).filter (fun n => d ∣ n ^ 2 + 1)).card := by
          apply Finset.card_le_card
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
          exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
      _ = rho d := card_Ico_add_eq_rho hd (d + q * d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hq_le : (q : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast (by omega : q * d ≤ N)
  have hq_ge : (N : ℝ) / (d : ℝ) - 2 ≤ (q : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    have hnat : N ≤ (q + 2) * d := by nlinarith
    have hcast : (N : ℝ) ≤ ((q + 2 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hrho_nn : (0 : ℝ) ≤ (rho d : ℝ) := Nat.cast_nonneg _
  have hR_le_R : (R : ℝ) ≤ (rho d : ℝ) := by exact_mod_cast hR_le
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have hcard_R : (((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) =
      (q : ℝ) * (rho d : ℝ) + (R : ℝ) := by
    exact_mod_cast hcard
  rw [hcard_R, abs_sub_le_iff]
  have hmul1 : (q : ℝ) * (rho d : ℝ) ≤ ((N : ℝ) / (d : ℝ)) * (rho d : ℝ) :=
    mul_le_mul_of_nonneg_right hq_le hrho_nn
  have hmul2 : ((N : ℝ) / (d : ℝ) - 2) * (rho d : ℝ) ≤ (q : ℝ) * (rho d : ℝ) :=
    mul_le_mul_of_nonneg_right hq_ge hrho_nn
  have hdivmul : ((N : ℝ) / (d : ℝ)) * (rho d : ℝ) = (N : ℝ) * (rho d : ℝ) / (d : ℝ) := by ring
  rw [hdivmul] at hmul1
  constructor <;> linarith

private lemma abs_erdos975Sum_sub_rho_sum (x : ℝ) :
    |Erdos975Sum (X ^ 2 + 1) x -
        2 * (⌊x⌋₊ : ℝ) * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (rho d : ℝ) / (d : ℝ)| ≤
      1 + 4 * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (rho d : ℝ) := by
  rw [erdos975Sum_X_sq_add_one]
  set N := ⌊x⌋₊
  have hrew : (1 + 2 * ∑ d ∈ Finset.Icc 1 N,
        (((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ)) -
        2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) =
      1 + 2 * ∑ d ∈ Finset.Icc 1 N,
        ((((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
          (N : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
    rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    have hmul : 2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) =
        2 * ∑ d ∈ Finset.Icc 1 N, (N : ℝ) * (rho d : ℝ) / (d : ℝ) := by
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hmul, ← Finset.mul_sum]
    ring
  rw [hrew]
  calc |1 + 2 * ∑ d ∈ Finset.Icc 1 N,
          ((((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
            (N : ℝ) * (rho d : ℝ) / (d : ℝ))|
      ≤ |1| + |2 * ∑ d ∈ Finset.Icc 1 N,
          ((((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
            (N : ℝ) * (rho d : ℝ) / (d : ℝ))| := abs_add_le _ _
    _ = 1 + 2 * |∑ d ∈ Finset.Icc 1 N,
          ((((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
            (N : ℝ) * (rho d : ℝ) / (d : ℝ))| := by
        rw [abs_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    _ ≤ 1 + 2 * ∑ d ∈ Finset.Icc 1 N,
          |(((Finset.Icc d N).filter (fun n => d ∣ n ^ 2 + 1)).card : ℝ) -
            (N : ℝ) * (rho d : ℝ) / (d : ℝ)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 + 2 * ∑ d ∈ Finset.Icc 1 N, (2 * (rho d : ℝ)) := by
        gcongr with d hd
        exact abs_card_Icc_sub_approx (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
    _ = 1 + 4 * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) := by
        rw [← Finset.mul_sum]; ring

/-! ### Step 3: Exact arithmetic convolution identity `rho = muSq * fChi` -/

private def chi4AF : ArithmeticFunction ℤ where
  toFun n := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
  map_zero' := by simp

private lemma chi4AF_apply (n : ℕ) :
    chi4AF n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := rfl

private lemma chi4AF_mul (m n : ℕ) : chi4AF (m * n) = chi4AF m * chi4AF n := by
  simp only [chi4AF_apply]
  by_cases hm : m % 2 = 0
  · have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hm]; simp
    simp [hm, hmn]
  · by_cases hn : n % 2 = 0
    · have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hn]; simp
      simp [hn, hmn]
    · have hm1 : m % 2 = 1 := by omega
      have hn1 : n % 2 = 1 := by omega
      have hmn : (m * n) % 2 ≠ 0 := by rw [Nat.mul_mod, hm1, hn1]; norm_num
      have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
      have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases hm4 with hm4 | hm4 <;> rcases hn4 with hn4 | hn4 <;>
        · have hmn4 : (m * n) % 4 = ((m % 4) * (n % 4)) % 4 := Nat.mul_mod m n 4
          simp [hm, hn, hmn, hm4, hn4, hmn4]

private lemma chi4AF_pow (p j : ℕ) : chi4AF (p ^ j) = (chi4AF p) ^ j := by
  induction j with
  | zero => simp [chi4AF_apply]
  | succ j ih => rw [pow_succ, chi4AF_mul, ih, pow_succ]

private lemma chi4AF_isMultiplicative : chi4AF.IsMultiplicative := by
  refine ⟨by decide, fun {m n} _ => chi4AF_mul m n⟩

private def fChi : ArithmeticFunction ℤ :=
  chi4AF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

private lemma fChi_apply (n : ℕ) : fChi n = ∑ d ∈ n.divisors, chi4AF d := by
  unfold fChi
  exact ArithmeticFunction.coe_mul_zeta_apply

private lemma fChi_isMultiplicative : fChi.IsMultiplicative :=
  chi4AF_isMultiplicative.mul ArithmeticFunction.isMultiplicative_zeta.natCast

private def muSq : ArithmeticFunction ℤ where
  toFun n := if (Nat.sqrt n) ^ 2 = n then ArithmeticFunction.moebius (Nat.sqrt n) else 0
  map_zero' := by simp

private lemma muSq_apply (n : ℕ) :
    muSq n = if (Nat.sqrt n) ^ 2 = n then ArithmeticFunction.moebius (Nat.sqrt n) else 0 := rfl

private lemma muSq_sq (k : ℕ) : muSq (k ^ 2) = ArithmeticFunction.moebius k := by
  rw [muSq_apply, show k ^ 2 = k * k from sq k, Nat.sqrt_eq]
  simp [sq]

private lemma isSquare_of_mul_coprime {m n c : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : m.Coprime n) (hsq : m * n = c ^ 2) : (Nat.sqrt m) ^ 2 = m := by
  let a := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have ha_sq : a ^ 2 = m := by
    calc a ^ 2
        = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2)) ^ 2 := (Finset.prod_pow _ _ _).symm
      _ = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [← pow_mul]
          congr 1
          have hpn : n.factorization p = 0 := by
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hdvd
            have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
            have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
            exact hprime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hdvd)
          have hfac : m.factorization p = 2 * c.factorization p := by
            have h1 := congr_arg (fun k => k.factorization p) hsq
            rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hpn, add_zero,
              Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
            exact h1
          omega
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  rw [← ha_sq, show a ^ 2 = a * a from sq a, Nat.sqrt_eq, sq]

private lemma muSq_isMultiplicative : muSq.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [muSq_apply], fun {m n} hm hn hcop => ?_⟩
  simp only [muSq_apply]
  by_cases hms : (Nat.sqrt m) ^ 2 = m <;> by_cases hns : (Nat.sqrt n) ^ 2 = n
  · have hprod : (Nat.sqrt m * Nat.sqrt n) ^ 2 = m * n := by
      rw [mul_pow, hms, hns]
    have hsqrt : Nat.sqrt (m * n) = Nat.sqrt m * Nat.sqrt n := by
      rw [← hprod, show (Nat.sqrt m * Nat.sqrt n) ^ 2 =
        (Nat.sqrt m * Nat.sqrt n) * (Nat.sqrt m * Nat.sqrt n) from sq _, Nat.sqrt_eq]
    have hcop_s : (Nat.sqrt m).Coprime (Nat.sqrt n) := by
      have hm_dvd : Nat.sqrt m ∣ m := ⟨Nat.sqrt m, by rw [← sq, hms]⟩
      have hn_dvd : Nat.sqrt n ∣ n := ⟨Nat.sqrt n, by rw [← sq, hns]⟩
      exact (hcop.coprime_dvd_left hm_dvd).coprime_dvd_right hn_dvd
    simp only [hms, hns, hsqrt, hprod, ↓reduceIte]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_s
  · have hmn : (Nat.sqrt (m * n)) ^ 2 ≠ m * n := fun h =>
      hns (isSquare_of_mul_coprime hn hm hcop.symm (by rw [mul_comm, h]))
    simp only [hmn, hms, hns, ↓reduceIte, mul_zero]
  · have hmn : (Nat.sqrt (m * n)) ^ 2 ≠ m * n := fun h =>
      hms (isSquare_of_mul_coprime hm hn hcop h.symm)
    simp only [hmn, hms, ↓reduceIte, zero_mul]
  · have hmn : (Nat.sqrt (m * n)) ^ 2 ≠ m * n := fun h =>
      hms (isSquare_of_mul_coprime hm hn hcop h.symm)
    simp only [hmn, hms, ↓reduceIte, zero_mul]

private def rhoAF : ArithmeticFunction ℤ where
  toFun d := (rho d : ℤ)
  map_zero' := by simp [rho]

private lemma rho_eq_card_zmod {d : ℕ} [NeZero d] :
    rho d = (Finset.univ.filter (fun x : ZMod d => x ^ 2 + 1 = 0)).card := by
  unfold rho
  refine Finset.card_bij (fun r _ => (r : ZMod d)) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcast : ((r : ZMod d) ^ 2 + 1) = (((r ^ 2 + 1 : ℕ) : ZMod d)) := by push_cast; rfl
    rw [hcast, ZMod.natCast_eq_zero_iff]
    exact hr.2
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have h1 := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hr₁.1, ZMod.val_natCast_of_lt hr₂.1] at h1
    exact h1
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : (((x.val ^ 2 + 1 : ℕ) : ZMod d)) = (x.val : ZMod d) ^ 2 + 1 := by push_cast; rfl
    rw [hcast, ZMod.natCast_zmod_val]
    exact hx.2

private lemma rho_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    rho (m * n) = rho m * rho n := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [rho_eq_card_zmod, rho_eq_card_zmod, rho_eq_card_zmod, ← Finset.card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have h0 : e (x ^ 2 + 1) = 0 := by rw [hx.2, map_zero]
    rw [map_add, map_pow, map_one] at h0
    have h1 : (e x).1 ^ 2 + 1 = 0 := congr_arg Prod.fst h0
    have h2 : (e x).2 ^ 2 + 1 = 0 := congr_arg Prod.snd h0
    exact ⟨⟨Finset.mem_univ _, h1⟩, ⟨Finset.mem_univ _, h2⟩⟩
  · intro x₁ _ x₂ _ heq
    exact e.injective heq
  · intro y hy
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply e.injective
    rw [map_add, map_pow, map_one, map_zero, e.apply_symm_apply]
    ext
    · exact hy.1.2
    · exact hy.2.2

private lemma rhoAF_isMultiplicative : rhoAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by decide, fun {m n} hm hn hcop => ?_⟩
  simp only [rhoAF, ArithmeticFunction.coe_mk]
  exact_mod_cast rho_mul_of_coprime hm hn hcop

private lemma rho_two_pow {e : ℕ} (he : 2 ≤ e) : rho (2 ^ e) = 0 := by
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hdvd
  have h4 : 4 ∣ 2 ^ e := by
    have : 2 ^ 2 ∣ 2 ^ e := Nat.pow_dvd_pow 2 he
    simpa using this
  have h4r : 4 ∣ r ^ 2 + 1 := dvd_trans h4 hdvd
  have hmod : (r ^ 2 + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4r
  have hrmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
  rcases hrmod with hr | hr
  · have : r ^ 2 % 4 = 0 := by
      have : 2 ∣ r := Nat.dvd_of_mod_eq_zero hr
      rcases this with ⟨k, rfl⟩
      ring_nf; omega
    omega
  · have : r ^ 2 % 4 = 1 := by
      have : r = 2 * (r / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    omega

private lemma rho_prime_pow_mod4_eq_3 {p e : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (he : 1 ≤ e) :
    rho (p ^ e) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hdvd
  have hpr : p ∣ r ^ 2 + 1 := dvd_trans (dvd_pow_self p (by omega)) hdvd
  have hz : ((r : ZMod p) ^ 2 + 1) = 0 := by
    have hcast : ((r : ZMod p) ^ 2 + 1) = (((r ^ 2 + 1 : ℕ) : ZMod p)) := by push_cast; rfl
    rw [hcast, ZMod.natCast_eq_zero_iff]
    exact hpr
  have hsq : IsSquare (-1 : ZMod p) := ⟨(r : ZMod p), by linear_combination -hz⟩
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  exact hne3 hp3

private lemma rho_prime_mod4_eq_1 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) : rho p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [rho_eq_card_zmod]
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  rcases hsq with ⟨a, ha⟩
  have ha2 : a ^ 2 = -1 := by rw [sq, ← ha]
  have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 + 1 = 0) = {a, -a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hprod : (x - a) * (x + a) = 0 := by
        calc (x - a) * (x + a) = x ^ 2 - a ^ 2 := by ring
          _ = x ^ 2 + 1 := by rw [ha2]; ring
          _ = 0 := hx
      rcases mul_eq_zero.mp hprod with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    · rintro (rfl | rfl)
      · rw [ha2]; ring
      · rw [neg_sq, ha2]; ring
  rw [hset, Finset.card_pair]
  intro heq
  have h2a : (2 : ZMod p) * a = 0 := by
    calc (2 : ZMod p) * a = a + a := by ring
      _ = a + (-a) := by nth_rw 2 [heq]
      _ = 0 := add_neg_cancel a
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have := hp.two_le
    omega
  have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left h2ne
  rw [ha0, zero_pow (by norm_num)] at ha2
  have h10 : (1 : ZMod p) = 0 := by linear_combination ha2
  exact one_ne_zero h10

private lemma rho_prime_pow_succ_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    rho (p ^ (e + 1)) = rho (p ^ e) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold rho
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have := hp.two_le
    omega
  have hlift_iff : ∀ r₀ t : ℕ, p ^ e ∣ r₀ ^ 2 + 1 →
      (p ^ (e + 1) ∣ (r₀ + t * p ^ e) ^ 2 + 1 ↔
        (((r₀ ^ 2 + 1) / p ^ e : ℕ) : ZMod p) + (2 : ZMod p) * (r₀ : ZMod p) * (t : ZMod p) = 0) := by
    intro r₀ t hr₀
    set q := (r₀ ^ 2 + 1) / p ^ e
    have hq : r₀ ^ 2 + 1 = q * p ^ e := (Nat.div_mul_cancel hr₀).symm
    have hexp : (r₀ + t * p ^ e) ^ 2 + 1 =
        (q + 2 * r₀ * t + t ^ 2 * p ^ e) * p ^ e := by
      have : (r₀ + t * p ^ e) ^ 2 + 1 = (r₀ ^ 2 + 1) + 2 * r₀ * t * p ^ e + t ^ 2 * p ^ e * p ^ e := by
        ring
      rw [this, hq]
      ring
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    rw [hexp, pow_succ', Nat.mul_dvd_mul_iff_right hpe_pos]
    rw [← ZMod.natCast_eq_zero_iff]
    have hpz : ((p ^ e : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self p (by omega)
    push_cast
    rw [show ((p : ZMod p) ^ e) = 0 by simpa using hpz]
    simp [mul_assoc]
  have hr₀_ne : ∀ r₀ : ℕ, p ^ e ∣ r₀ ^ 2 + 1 → (r₀ : ZMod p) ≠ 0 := by
    intro r₀ hr₀ hz
    have hpr : p ∣ r₀ := (ZMod.natCast_eq_zero_iff r₀ p).mp hz
    have hpr1 : p ∣ r₀ ^ 2 + 1 := dvd_trans (dvd_pow_self p (by omega)) hr₀
    have hpr2 : p ∣ r₀ ^ 2 := dvd_trans hpr (dvd_pow_self r₀ (by norm_num))
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpr2).mp hpr1
    exact hp.not_dvd_one hp1
  refine Finset.card_bij (fun r _ => r % p ^ e) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ (pow_pos hp.pos e), ?_⟩
    exact dvd_sq_add_one_mod_iff.mp (dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ e)) hr.2)
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    set r₀ := r₁ % p ^ e
    set t₁ := r₁ / p ^ e
    set t₂ := r₂ / p ^ e
    have h1 : r₁ = r₀ + t₁ * p ^ e := by
      have hdiv := Nat.div_add_mod r₁ (p ^ e)
      dsimp only [r₀, t₁]
      linarith [mul_comm (p ^ e) (r₁ / p ^ e)]
    have h2 : r₂ = r₀ + t₂ * p ^ e := by
      have hdiv := Nat.div_add_mod r₂ (p ^ e)
      rw [← heq] at hdiv
      dsimp only [r₀, t₂] at hdiv ⊢
      linarith [mul_comm (p ^ e) (r₂ / p ^ e)]
    have hr₀ : p ^ e ∣ r₀ ^ 2 + 1 :=
      dvd_sq_add_one_mod_iff.mp (dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ e)) hr₁.2)
    have hz1 := (hlift_iff r₀ t₁ hr₀).mp (h1 ▸ hr₁.2)
    have hz2 := (hlift_iff r₀ t₂ hr₀).mp (h2 ▸ hr₂.2)
    have hdiff : ((2 : ZMod p) * (r₀ : ZMod p)) * ((t₁ : ZMod p) - (t₂ : ZMod p)) = 0 := by
      linear_combination hz1 - hz2
    have hne : (2 : ZMod p) * (r₀ : ZMod p) ≠ 0 := mul_ne_zero h2ne (hr₀_ne r₀ hr₀)
    have hteq : (t₁ : ZMod p) = (t₂ : ZMod p) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
    have ht1 : t₁ < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)]
      simpa [pow_succ'] using hr₁.1
    have ht2 : t₂ < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)]
      simpa [pow_succ'] using hr₂.1
    have ht : t₁ = t₂ := by
      have hv := congr_arg ZMod.val hteq
      rwa [ZMod.val_natCast_of_lt ht1, ZMod.val_natCast_of_lt ht2] at hv
    rw [h1, h2, ht]
  · intro r₀ hr₀
    rw [Finset.mem_filter, Finset.mem_range] at hr₀
    set q := (r₀ ^ 2 + 1) / p ^ e
    let u : ZMod p := (2 : ZMod p) * (r₀ : ZMod p)
    have hu : u ≠ 0 := mul_ne_zero h2ne (hr₀_ne r₀ hr₀.2)
    let tZ : ZMod p := -(q : ZMod p) * u⁻¹
    let t := tZ.val
    have ht_lt : t < p := ZMod.val_lt tZ
    refine ⟨r₀ + t * p ^ e, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · calc r₀ + t * p ^ e < p ^ e + t * p ^ e := by omega
          _ = (t + 1) * p ^ e := by ring
          _ ≤ p * p ^ e := Nat.mul_le_mul_right _ ht_lt
          _ = p ^ (e + 1) := by rw [pow_succ']
      · rw [hlift_iff r₀ t hr₀.2]
        have htc : (t : ZMod p) = tZ := ZMod.natCast_zmod_val tZ
        rw [htc]
        change (q : ZMod p) + u * (-(q : ZMod p) * u⁻¹) = 0
        rw [show u * (-(q : ZMod p) * u⁻¹) = -(q : ZMod p) * (u * u⁻¹) by ring,
          mul_inv_cancel₀ hu, mul_one, add_neg_cancel]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀.1]

private lemma rho_prime_pow_mod4_eq_1 {p e : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (he : 1 ≤ e) :
    rho (p ^ e) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  induction k with
  | zero => simpa using rho_prime_mod4_eq_1 hp hp1
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl,
      rho_prime_pow_succ_odd hp (by omega) (by omega)]
    exact ih (by omega)

private lemma muSq_prime_pow {p j : ℕ} (hp : p.Prime) :
    muSq (p ^ j) = if j = 0 then 1 else if j = 2 then -1 else 0 := by
  by_cases hj0 : j = 0
  · subst hj0; simp [muSq_apply]
  · by_cases hj2 : j = 2
    · subst hj2
      simp only [hj0, ↓reduceIte, muSq_sq, ArithmeticFunction.moebius_apply_prime hp]
    · simp only [hj0, hj2, ↓reduceIte, muSq_apply]
      split_ifs with hsq
      · have hfac := congr_arg (fun n => n.factorization p) hsq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hfac
        set k := (Nat.sqrt (p ^ j)).factorization p
        have hj_eq : j = 2 * k := by omega
        have hsqrt_eq : Nat.sqrt (p ^ j) = p ^ k := by
          rw [hj_eq, show p ^ (2 * k) = (p ^ k) * (p ^ k) by rw [← sq, ← pow_mul, mul_comm],
            Nat.sqrt_eq]
        rw [hsqrt_eq, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
        simp [show k ≠ 1 by omega]
      · rfl

private lemma fChi_prime_pow {p k : ℕ} (hp : p.Prime) :
    fChi (p ^ k) = ∑ j ∈ Finset.range (k + 1), (chi4AF p) ^ j := by
  rw [fChi_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  exact chi4AF_pow p j

private lemma muSq_mul_fChi_prime_pow {p e : ℕ} (hp : p.Prime) :
    (muSq * fChi) (p ^ e) =
      if e = 0 then 1
      else if e = 1 then fChi p
      else fChi (p ^ e) - fChi (p ^ (e - 2)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => muSq a * fChi b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hdiv : ∀ j ∈ Finset.range (e + 1), p ^ e / p ^ j = p ^ (e - j) := fun j hj =>
    Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp.pos
  have hsum : (∑ j ∈ Finset.range (e + 1), muSq (p ^ j) * fChi (p ^ e / p ^ j)) =
      ∑ j ∈ Finset.range (e + 1),
        (if j = 0 then 1 else if j = 2 then -1 else 0) * fChi (p ^ (e - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [muSq_prime_pow hp, hdiv j hj]
  rw [hsum]
  rcases e with _ | _ | e'
  · simp [fChi_apply, chi4AF_apply]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show e' + 2 ≠ 1 by omega]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : (∑ k ∈ Finset.range e',
        (if k + 1 + 1 + 1 = 0 then (1 : ℤ) else if k + 1 + 1 + 1 = 2 then -1 else 0) *
          fChi (p ^ (e' + 2 - (k + 1 + 1 + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [show k + 1 + 1 + 1 ≠ 2 by omega]
    simp only [Nat.sub_zero]
    rw [hrest]
    simp [show e' + 1 + 1 - 2 = e' by omega]
    ring

private lemma rhoAF_eq_muSq_mul_fChi : rhoAF = muSq * fChi := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers rhoAF rhoAF_isMultiplicative
    (muSq * fChi) (muSq_isMultiplicative.mul fChi_isMultiplicative)]
  intro p e hp
  rw [muSq_mul_fChi_prime_pow hp]
  rcases e with _ | _ | e'
  · simp [rhoAF, rho]
  · simp only [Nat.zero_add, pow_one, Nat.one_ne_zero, ↓reduceIte]
    have hf1 : fChi p = 1 + chi4AF p := by
      have := fChi_prime_pow (k := 1) hp
      rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at this
      exact this
    rw [hf1]
    by_cases hp2 : p = 2
    · subst hp2; decide
    · have hp_odd : p % 2 ≠ 0 := by
        intro h2
        have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with hp1 | hp3
      · have hchi : chi4AF p = 1 := by simp [chi4AF_apply, hp_odd, hp1]
        rw [hchi]; simp [rhoAF, rho_prime_mod4_eq_1 hp hp1]
      · have hchi : chi4AF p = -1 := by simp [chi4AF_apply, hp_odd, hp3]
        rw [hchi]; simp [rhoAF, show rho p = 0 by simpa using rho_prime_pow_mod4_eq_3 hp hp3 le_rfl]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show e' + 2 ≠ 1 by omega, show e' + 2 - 2 = e' by omega]
    rw [fChi_prime_pow hp, fChi_prime_pow hp,
      show e' + 2 + 1 = (e' + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hdiff : ((∑ j ∈ Finset.range (e' + 1), chi4AF p ^ j) + chi4AF p ^ (e' + 1) +
        chi4AF p ^ (e' + 1 + 1)) - ∑ j ∈ Finset.range (e' + 1), chi4AF p ^ j =
        chi4AF p ^ (e' + 1) + chi4AF p ^ (e' + 2) := by ring
    rw [hdiff]
    by_cases hp2 : p = 2
    · subst hp2
      have hchi : chi4AF 2 = 0 := by decide
      rw [hchi, zero_pow (by omega), zero_pow (by omega)]
      simp [rhoAF, rho_two_pow (show 2 ≤ e' + 2 by omega)]
    · have hp_odd : p % 2 ≠ 0 := by
        intro h2
        have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with hp1 | hp3
      · have hchi : chi4AF p = 1 := by simp [chi4AF_apply, hp_odd, hp1]
        rw [hchi, one_pow, one_pow]
        simp [rhoAF, rho_prime_pow_mod4_eq_1 hp hp1 (show 1 ≤ e' + 2 by omega)]
      · have hchi : chi4AF p = -1 := by simp [chi4AF_apply, hp_odd, hp3]
        have hzero : (-1 : ℤ) ^ (e' + 1) + (-1 : ℤ) ^ (e' + 2) = 0 := by
          rw [show e' + 2 = (e' + 1) + 1 by omega, pow_succ]; ring
        rw [hchi, hzero]
        simp [rhoAF, rho_prime_pow_mod4_eq_3 hp hp3 (show 1 ≤ e' + 2 by omega)]

private lemma sum_rho_mul_weight (N : ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) * w d =
      ∑ k ∈ Finset.Icc 1 (Nat.sqrt N), (ArithmeticFunction.moebius k : ℝ) *
        ∑ m ∈ Finset.Icc 1 (N / k ^ 2), (fChi m : ℝ) * w (k ^ 2 * m) := by
  have h1 : ∀ d ∈ Finset.Icc 1 N,
      (rho d : ℝ) * w d =
        ∑ x ∈ d.divisorsAntidiagonal, (muSq x.1 : ℝ) * (fChi x.2 : ℝ) * w (x.1 * x.2) := by
    intro d _
    have hrho : (rho d : ℤ) = ∑ x ∈ d.divisorsAntidiagonal, muSq x.1 * fChi x.2 := by
      have := congr_arg (fun f : ArithmeticFunction ℤ => f d) rhoAF_eq_muSq_mul_fChi
      simpa [rhoAF, ArithmeticFunction.mul_apply] using this
    have hrhoR : (rho d : ℝ) = ∑ x ∈ d.divisorsAntidiagonal, (muSq x.1 : ℝ) * (fChi x.2 : ℝ) := by
      exact_mod_cast hrho
    rw [hrhoR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
  rw [Finset.sum_congr rfl h1]
  -- Swap sum over `(d, (a, b))` with `a * b = d ≤ N` to `a ∈ Icc 1 N`, `b ∈ Icc 1 (N / a)`.
  have hswap :
      (∑ d ∈ Finset.Icc 1 N, ∑ x ∈ d.divisorsAntidiagonal,
          (muSq x.1 : ℝ) * (fChi x.2 : ℝ) * w (x.1 * x.2)) =
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
          (muSq a : ℝ) * (fChi b : ℝ) * w (a * b) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      rcases hp with ⟨⟨hd1, hdN⟩, hab, _⟩
      have ha1 : 1 ≤ p.2.1 := by
        by_contra h0; have : p.2.1 = 0 := by omega
        rw [this, zero_mul] at hab; omega
      have hb1 : 1 ≤ p.2.2 := by
        by_contra h0; have : p.2.2 = 0 := by omega
        rw [this, mul_zero] at hab; omega
      have haN : p.2.1 ≤ N := by nlinarith
      have hbN : p.2.2 ≤ N / p.2.1 := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
      cases p₁ with | mk d₁ x₁ =>
      cases p₂ with | mk d₂ x₂ =>
      cases x₁ with | mk a₁ b₁ =>
      cases x₂ with | mk a₂ b₂ =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simp only [Sigma.mk.inj_iff, and_true, heq_eq_eq]
      exact hp₁.2.1.symm.trans hp₂.2.1
    · intro q hq
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
      rcases hq with ⟨⟨ha1, _⟩, ⟨hb1, hbN⟩⟩
      refine ⟨⟨q.1 * q.2, (q.1, q.2)⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
      have hprod : q.1 * q.2 ≤ N := by
        have := Nat.mul_le_mul_left q.1 hbN
        exact le_trans this (Nat.mul_div_le N q.1)
      exact ⟨⟨by nlinarith, hprod⟩, rfl, by nlinarith⟩
    · intro p _; rfl
  rw [hswap]
  -- Keep only square `a = k ^ 2`, `k ∈ Icc 1 (Nat.sqrt N)`.
  let sqImg : Finset ℕ := (Finset.Icc 1 (Nat.sqrt N)).image (fun k => k ^ 2)
  have hsub : sqImg ⊆ Finset.Icc 1 N := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk ⊢
    exact ⟨by nlinarith, by simpa [sq] using Nat.le_sqrt.mp hk.2⟩
  have hzero : ∀ a ∈ Finset.Icc 1 N, a ∉ sqImg →
      (∑ b ∈ Finset.Icc 1 (N / a), (muSq a : ℝ) * (fChi b : ℝ) * w (a * b)) = 0 := by
    intro a ha hna
    have hnsq : (Nat.sqrt a) ^ 2 ≠ a := by
      intro hsq
      apply hna
      rw [Finset.mem_image]
      refine ⟨Nat.sqrt a, ?_, hsq⟩
      rw [Finset.mem_Icc] at ha ⊢
      refine ⟨?_, Nat.sqrt_le_sqrt ha.2⟩
      by_contra h0
      have : Nat.sqrt a = 0 := by omega
      rw [this] at hsq
      omega
    have hmu0 : muSq a = 0 := by simp [muSq_apply, hnsq]
    simp [hmu0]
  rw [← Finset.sum_subset hsub hzero]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [muSq_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  · intro x _ y _ hxy
    nlinarith

/-! ### Step 4: Hyperbola method estimate for `F Y = ∑ m ∈ Icc 1 Y, fChi m` -/

private noncomputable def Fsum (Y : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 Y, (fChi m : ℝ)

private lemma sum_Icc_chi4AF (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, chi4AF k = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, chi4AF_apply]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;>
      · simp [show (n + 1) % 4 = (n % 4 + 1) % 4 by omega,
          show (n + 1) % 2 = (n % 4 + 1) % 2 by omega, h]

private lemma abs_sum_Ioc_chi4AF_le_one (a b : ℕ) :
    |∑ k ∈ Finset.Ioc a b, (chi4AF k : ℝ)| ≤ 1 := by
  by_cases hab : a ≤ b
  · have hsplit : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1
      rw [Finset.mem_Ioc] at hk2
      omega
    have hZ : ∑ k ∈ Finset.Ioc a b, chi4AF k =
        (∑ k ∈ Finset.Icc 1 b, chi4AF k) - ∑ k ∈ Finset.Icc 1 a, chi4AF k := by
      have := Finset.sum_union hdisj (f := fun k => chi4AF k)
      rw [← hsplit] at this
      linarith
    have hR : (∑ k ∈ Finset.Ioc a b, (chi4AF k : ℝ)) =
        ((∑ k ∈ Finset.Ioc a b, chi4AF k : ℤ) : ℝ) := by push_cast; rfl
    rw [hR, hZ, sum_Icc_chi4AF, sum_Icc_chi4AF]
    split_ifs <;> norm_num
  · have : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this]; simp

private lemma sum_Icc_chi4AF_div_eq (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) / (d : ℝ) =
      ∑ i ∈ Finset.range ((M + 1) / 2), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    by_cases hpar : (M + 1) % 2 = 0
    · have hchi : (chi4AF (M + 1) : ℝ) = 0 := by
        simp [chi4AF_apply, hpar]
      have hdiv : (M + 1 + 1) / 2 = (M + 1) / 2 := by omega
      rw [hchi, zero_div, add_zero, hdiv]
    · set j := M / 2
      have hM : M = 2 * j := by omega
      have hdiv1 : (M + 1) / 2 = j := by omega
      have hdiv2 : (M + 1 + 1) / 2 = j + 1 := by omega
      rw [hdiv1, hdiv2, Finset.sum_range_succ]
      congr 1
      have hcast : ((M + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by
        rw [hM]; push_cast; ring
      rw [hcast]
      congr 1
      simp only [chi4AF_apply, hpar, ↓reduceIte]
      by_cases hj : j % 2 = 0
      · have hm4 : (M + 1) % 4 = 1 := by omega
        have heven : Even j := Nat.even_iff.mpr hj
        simp only [hm4, ↓reduceIte, heven.neg_one_pow]
        norm_num
      · have hm4 : (M + 1) % 4 ≠ 1 := by omega
        have hodd : Odd j := Nat.odd_iff.mpr (by omega)
        simp only [hm4, ↓reduceIte, hodd.neg_one_pow]
        norm_num

private lemma abs_sum_chi4AF_div_sub_pi_div_four (M : ℕ) :
    |∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) / (d : ℝ) - π / 4| ≤ 1 / ((M : ℝ) + 1) := by
  rw [sum_Icc_chi4AF_div_eq]
  set k := (M + 1) / 2
  let f : ℕ → ℝ := fun i => (2 * (i : ℝ) + 1)⁻¹
  have hfa : Antitone f := antitone_iff_forall_lt.mpr fun i j hij => by
    dsimp [f]
    gcongr
  have hfl : Tendsto (fun n => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * f i) atTop (𝓝 (π / 4)) := by
    simpa [f, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  have hrew : ∀ n, (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) =
      ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * f i := fun n => by
    simp [f, div_eq_mul_inv]
  rw [hrew k]
  have hstep : |∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * f i - π / 4| ≤ f k := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk2m : k = 2 * m := by omega
      rw [hk2m]
      have hle : ∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i * f i ≤ π / 4 :=
        hfa.alternating_series_le_tendsto hfl m
      have hge : π / 4 ≤ ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * f i :=
        hfa.tendsto_le_alternating_series hfl m
      rw [Finset.sum_range_succ, Even.neg_one_pow (even_two_mul m), one_mul] at hge
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · rw [hm]
      have hge : π / 4 ≤ ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * f i :=
        hfa.tendsto_le_alternating_series hfl m
      have hle : ∑ i ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ i * f i ≤ π / 4 :=
        hfa.alternating_series_le_tendsto hfl (m + 1)
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
        Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul] at hle
      rw [abs_sub_le_iff]
      constructor <;> linarith
  calc |∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * f i - π / 4|
      ≤ f k := hstep
    _ = 1 / (2 * (k : ℝ) + 1) := by simp [f, one_div]
    _ ≤ 1 / ((M : ℝ) + 1) := by
        have hk : M + 1 ≤ 2 * k + 1 := by omega
        have hkR : (M : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hk
        exact one_div_le_one_div_of_le (by positivity) hkR

private lemma sum_Icc_fChi_hyperbola (Y : ℕ) :
    ∑ m ∈ Finset.Icc 1 Y, fChi m =
      (∑ d ∈ Finset.Icc 1 (Nat.sqrt Y), chi4AF d * ((Y / d : ℕ) : ℤ)) +
        ∑ q ∈ Finset.Icc 1 (Nat.sqrt Y), ∑ d ∈ Finset.Ioc (Nat.sqrt Y) (Y / q), chi4AF d := by
  have hIoc : Finset.Icc 1 Y = Finset.Ioc 0 Y := by ext k; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIoc]
  have h1 : ∑ m ∈ Finset.Ioc 0 Y, fChi m = ∑ d ∈ Finset.Ioc 0 Y, chi4AF d * ((Y / d : ℕ) : ℤ) := by
    unfold fChi
    exact ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum chi4AF Y
  rw [h1]
  set M := Nat.sqrt Y
  have hMY : M ≤ Y := Nat.sqrt_le_self Y
  have hsplit : Finset.Ioc 0 Y = Finset.Icc 1 M ∪ Finset.Ioc M Y := by
    ext d; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M Y) := by
    rw [Finset.disjoint_left]; intro d hd1 hd2
    rw [Finset.mem_Icc] at hd1; rw [Finset.mem_Ioc] at hd2; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  have htail : ∀ d ∈ Finset.Ioc M Y,
      chi4AF d * ((Y / d : ℕ) : ℤ) =
        ∑ q ∈ Finset.Icc 1 M, if q ≤ Y / d then chi4AF d else 0 := by
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hYd_le : Y / d ≤ M := by
      by_contra hgt
      have h1 : M + 1 ≤ Y / d := by omega
      have h2 : M + 1 ≤ d := by omega
      have h3 : (M + 1) * (M + 1) ≤ d * (Y / d) := Nat.mul_le_mul h2 h1
      have h4 : d * (Y / d) ≤ Y := Nat.mul_div_le Y d
      have h5 : Y < (M + 1) * (M + 1) := Nat.lt_succ_sqrt Y
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hflt : (Finset.Icc 1 M).filter (· ≤ Y / d) = Finset.Icc 1 (Y / d) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    simp [hflt, Nat.card_Icc]
  rw [Finset.sum_congr rfl htail, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_Icc] at hq
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hMd, _⟩, hqle⟩
    exact ⟨hMd, (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hqle)⟩
  · rintro ⟨hMd, hdle⟩
    have hdY : d ≤ Y := le_trans hdle (Nat.div_le_self Y q)
    exact ⟨⟨hMd, hdY⟩, (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hdle)⟩

private lemma abs_Fsum_sub_main (Y : ℕ) :
    |Fsum Y - (π / 4) * (Y : ℝ)| ≤ 3 * Real.sqrt (Y : ℝ) := by
  unfold Fsum
  have hcast : (∑ m ∈ Finset.Icc 1 Y, (fChi m : ℝ)) =
      ((∑ m ∈ Finset.Icc 1 Y, fChi m : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, sum_Icc_fChi_hyperbola]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  set M := Nat.sqrt Y
  have hrew :
      ((∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * ((Y / d : ℕ) : ℝ)) +
        ∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Ioc M (Y / q), (chi4AF d : ℝ)) -
        (π / 4) * (Y : ℝ) =
      (∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ))) +
        (Y : ℝ) * ((∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) / (d : ℝ)) - π / 4) +
        ∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Ioc M (Y / q), (chi4AF d : ℝ) := by
    have hmul : (Y : ℝ) * (∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * ((Y : ℝ) / (d : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    have hsub : (∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ))) =
        (∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * ((Y / d : ℕ) : ℝ)) -
          ∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * ((Y : ℝ) / (d : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsub, mul_sub, hmul]
    ring
  rw [hrew]
  have hM_le : (M : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg M) (Nat.cast_nonneg Y)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le Y : M ^ 2 ≤ Y)
  have hsqrt_le : Real.sqrt (Y : ℝ) ≤ (M : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hlt : Y < (M + 1) * (M + 1) := Nat.lt_succ_sqrt Y
    have hle : (Y : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hlt.le
    push_cast at hle
    linarith [sq ((M : ℝ) + 1)]
  have hb1 : |∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ))| ≤
      Real.sqrt (Y : ℝ) := by
    calc |∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 M, |(chi4AF d : ℝ) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul]
          have hchi : |(chi4AF d : ℝ)| ≤ 1 := by
            rw [chi4AF_apply]; split_ifs <;> norm_num
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hq1 : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_pos]
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le Y d)
          have hq2 : (Y : ℝ) / (d : ℝ) ≤ ((Y / d : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ hd_pos]
            have hnat : Y ≤ (Y / d + 1) * d := by
              have := Nat.lt_mul_div_succ Y (Finset.mem_Icc.mp hd).1
              nlinarith
            have hc : (Y : ℝ) ≤ ((Y / d + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hnat
            push_cast at hc
            exact hc
          have hfrac : |((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ)| ≤ 1 := by
            rw [abs_sub_le_iff]; constructor <;> linarith
          nlinarith [abs_nonneg (chi4AF d : ℝ), abs_nonneg (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ))]
      _ = (M : ℝ) := by simp
      _ ≤ Real.sqrt (Y : ℝ) := hM_le
  have hb2 : |(Y : ℝ) * ((∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) / (d : ℝ)) - π / 4)| ≤
      Real.sqrt (Y : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Y)]
    calc (Y : ℝ) * |∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) / (d : ℝ) - π / 4|
        ≤ (Y : ℝ) * (1 / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (abs_sum_chi4AF_div_sub_pi_div_four M) (Nat.cast_nonneg Y)
      _ ≤ Real.sqrt (Y : ℝ) := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          have hsq : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg Y)
          nlinarith [Real.sqrt_nonneg (Y : ℝ)]
  have hb3 : |∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Ioc M (Y / q), (chi4AF d : ℝ)| ≤
      Real.sqrt (Y : ℝ) := by
    calc |∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Ioc M (Y / q), (chi4AF d : ℝ)|
        ≤ ∑ q ∈ Finset.Icc 1 M, |∑ d ∈ Finset.Ioc M (Y / q), (chi4AF d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Finset.Icc 1 M, (1 : ℝ) :=
          Finset.sum_le_sum fun q _ => abs_sum_Ioc_chi4AF_le_one M (Y / q)
      _ = (M : ℝ) := by simp
      _ ≤ Real.sqrt (Y : ℝ) := hM_le
  calc |(∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ))) +
          (Y : ℝ) * ((∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) / (d : ℝ)) - π / 4) +
          ∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Ioc M (Y / q), (chi4AF d : ℝ)|
      ≤ |(∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ))) +
          (Y : ℝ) * ((∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) / (d : ℝ)) - π / 4)| +
          |∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Ioc M (Y / q), (chi4AF d : ℝ)| := abs_add_le _ _
    _ ≤ |∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ))| +
          |(Y : ℝ) * ((∑ d ∈ Finset.Icc 1 M, (chi4AF d : ℝ) / (d : ℝ)) - π / 4)| +
          |∑ q ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Ioc M (Y / q), (chi4AF d : ℝ)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 3 * Real.sqrt (Y : ℝ) := by linarith

private lemma abs_Fsum_le (Y : ℕ) : |Fsum Y| ≤ 4 * (Y : ℝ) := by
  have hmain := abs_Fsum_sub_main Y
  have hpi : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
  have hsqrt : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) := by
    rcases eq_or_ne Y 0 with rfl | hY
    · simp
    · have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hY)
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
  have htri : |Fsum Y| ≤ |Fsum Y - (π / 4) * (Y : ℝ)| + |(π / 4) * (Y : ℝ)| := by
    simpa [sub_add_cancel] using abs_add_le (Fsum Y - (π / 4) * (Y : ℝ)) ((π / 4) * (Y : ℝ))
  have hpos : |(π / 4) * (Y : ℝ)| = (π / 4) * (Y : ℝ) :=
    abs_of_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg Y))
  nlinarith [Nat.cast_nonneg (α := ℝ) Y]

/-! ### Step 5: Abel summation for `G Y = ∑ m ∈ Icc 1 Y, fChi m / m` -/

private noncomputable def Gsum (Y : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 Y, (fChi m : ℝ) / (m : ℝ)

private lemma sum_sqrt_div_mul_succ_le (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, Real.sqrt (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 2 := by
  have hterm : ∀ m ∈ Finset.Icc 1 K,
      Real.sqrt (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) ≤
        2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m : ℝ) + 1)) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    set a := Real.sqrt (m : ℝ)
    set b := Real.sqrt ((m : ℝ) + 1)
    have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have ha2 : a ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hdiff : 2 * (1 / a - 1 / b) - a / ((m : ℝ) * ((m : ℝ) + 1)) =
        (2 * b * (b - a) - 1) / (a * b ^ 2) := by
      rw [← hb2, ← ha2]
      field_simp
    have hnum : 0 ≤ 2 * b * (b - a) - 1 := by
      have : b ^ 2 - a ^ 2 = 1 := by linarith
      nlinarith
    have hden : 0 < a * b ^ 2 := by positivity
    have hge : 0 ≤ 2 * (1 / a - 1 / b) - a / ((m : ℝ) * ((m : ℝ) + 1)) := by
      rw [hdiff]; exact div_nonneg hnum hden.le
    linarith
  calc ∑ m ∈ Finset.Icc 1 K, Real.sqrt (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))
      ≤ ∑ m ∈ Finset.Icc 1 K, 2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ m ∈ Finset.Icc 1 K, (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * 1 := by
        gcongr
        have htele : ∀ n : ℕ,
            ∑ m ∈ Finset.Icc 1 n, (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m : ℝ) + 1)) =
              1 - 1 / Real.sqrt ((n : ℝ) + 1) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            push_cast
            ring
        rw [htele K]
        have : 0 ≤ 1 / Real.sqrt ((K : ℝ) + 1) := by positivity
        linarith
    _ = 2 := by ring

private lemma abel_summation_Gsum {Y : ℕ} (hY : 1 ≤ Y) :
    Gsum Y = Fsum Y / (Y : ℝ) +
      ∑ m ∈ Finset.Icc 1 (Y - 1), Fsum m / ((m : ℝ) * ((m : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hY
  induction k with
  | zero =>
    simp [Gsum, Fsum]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    specialize ih hk1
    have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hsub2 : k + 1 - 1 = k := by omega
    rw [hsub1]
    rw [hsub2] at ih
    unfold Gsum at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    have hFsucc : Fsum (k + 1 + 1) = Fsum (k + 1) + (fChi (k + 1 + 1) : ℝ) := by
      unfold Fsum
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hFsucc]
    have hpos1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos2 : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hpos2 ⊢
    field_simp
    ring

private lemma abs_Gsum_sub_main {Y : ℕ} (hY : 1 ≤ Y) :
    |Gsum Y - (π / 4) * Real.log (Y : ℝ)| ≤ 10 := by
  let E : ℕ → ℝ := fun m => Fsum m - (π / 4) * (m : ℝ)
  have hE : ∀ m, |E m| ≤ 3 * Real.sqrt (m : ℝ) := abs_Fsum_sub_main
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hG : Gsum Y = (π / 4) * (harmonic Y : ℝ) + E Y / (Y : ℝ) +
      ∑ m ∈ Finset.Icc 1 (Y - 1), E m / ((m : ℝ) * ((m : ℝ) + 1)) := by
    rw [abel_summation_Gsum hY]
    have hharm : (harmonic Y : ℝ) = 1 + ∑ m ∈ Finset.Icc 1 (Y - 1), 1 / ((m : ℝ) + 1) := by
      have haux : ∀ k : ℕ, (harmonic (k + 1) : ℝ) = 1 + ∑ m ∈ Finset.Icc 1 k, 1 / ((m : ℝ) + 1) := by
        intro k
        rw [harmonic_eq_sum_Icc]
        push_cast
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
          push_cast
          ring
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hY
      simpa [show k + 1 - 1 = k by omega] using haux k
    have hF : ∀ m, Fsum m = (π / 4) * (m : ℝ) + E m := fun m => by dsimp [E]; ring
    rw [hharm, hF Y]
    have hsum : (∑ m ∈ Finset.Icc 1 (Y - 1), Fsum m / ((m : ℝ) * ((m : ℝ) + 1))) =
        (π / 4) * (∑ m ∈ Finset.Icc 1 (Y - 1), 1 / ((m : ℝ) + 1)) +
          ∑ m ∈ Finset.Icc 1 (Y - 1), E m / ((m : ℝ) * ((m : ℝ) + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmpos : (m : ℝ) ≠ 0 := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : m ≠ 0)
      rw [hF m]
      field_simp
    rw [hsum]
    field_simp
    ring
  rw [hG]
  have hrew : ((π / 4) * (harmonic Y : ℝ) + E Y / (Y : ℝ) +
        ∑ m ∈ Finset.Icc 1 (Y - 1), E m / ((m : ℝ) * ((m : ℝ) + 1))) -
      (π / 4) * Real.log (Y : ℝ) =
      (π / 4) * ((harmonic Y : ℝ) - Real.log (Y : ℝ)) + E Y / (Y : ℝ) +
        ∑ m ∈ Finset.Icc 1 (Y - 1), E m / ((m : ℝ) * ((m : ℝ) + 1)) := by ring
  rw [hrew]
  have hb1 : |(π / 4) * ((harmonic Y : ℝ) - Real.log (Y : ℝ))| ≤ 1 := by
    have hlo : Real.log (Y : ℝ) ≤ (harmonic Y : ℝ) := by
      calc Real.log (Y : ℝ)
          ≤ Real.log ((Y + 1 : ℕ) : ℝ) := Real.log_le_log hYpos (by exact_mod_cast Nat.le_succ Y)
        _ ≤ (harmonic Y : ℝ) := log_add_one_le_harmonic Y
    have hhi : (harmonic Y : ℝ) ≤ 1 + Real.log (Y : ℝ) := harmonic_le_one_add_log Y
    have hpi : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ π / 4),
      abs_of_nonneg (by linarith)]
    nlinarith [Real.pi_pos]
  have hb2 : |E Y / (Y : ℝ)| ≤ 3 := by
    rw [abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos]
    have hsqrt : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) := by
      have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith [hE Y]
  have hb3 : |∑ m ∈ Finset.Icc 1 (Y - 1), E m / ((m : ℝ) * ((m : ℝ) + 1))| ≤ 6 := by
    calc |∑ m ∈ Finset.Icc 1 (Y - 1), E m / ((m : ℝ) * ((m : ℝ) + 1))|
        ≤ ∑ m ∈ Finset.Icc 1 (Y - 1), |E m / ((m : ℝ) * ((m : ℝ) + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 (Y - 1), 3 * (Real.sqrt (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hden : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by
            have := (Finset.mem_Icc.mp hm).1; positivity
          rw [abs_div, abs_of_pos hden, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hE m) hden.le
      _ = 3 * ∑ m ∈ Finset.Icc 1 (Y - 1), Real.sqrt (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * 2 := mul_le_mul_of_nonneg_left (sum_sqrt_div_mul_succ_le (Y - 1)) (by norm_num)
      _ = 6 := by ring
  calc |(π / 4) * ((harmonic Y : ℝ) - Real.log (Y : ℝ)) + E Y / (Y : ℝ) +
          ∑ m ∈ Finset.Icc 1 (Y - 1), E m / ((m : ℝ) * ((m : ℝ) + 1))|
      ≤ |(π / 4) * ((harmonic Y : ℝ) - Real.log (Y : ℝ)) + E Y / (Y : ℝ)| +
          |∑ m ∈ Finset.Icc 1 (Y - 1), E m / ((m : ℝ) * ((m : ℝ) + 1))| := abs_add_le _ _
    _ ≤ |(π / 4) * ((harmonic Y : ℝ) - Real.log (Y : ℝ))| + |E Y / (Y : ℝ)| +
          |∑ m ∈ Finset.Icc 1 (Y - 1), E m / ((m : ℝ) * ((m : ℝ) + 1))| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 10 := by linarith

/-! ### Step 6: Series bounds and evaluation of `∑ rho d` and `∑ rho d / d` -/

private lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  cases K with
  | zero => simp
  | succ K' =>
    have htele : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤
        2 - 1 / ((n + 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp; norm_num
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
            1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
          have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := hpos1
          have hb : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by linarith
          rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have hpos : (0 : ℝ) ≤ 1 / ((K' + 1 : ℕ) : ℝ) := by positivity
    linarith [htele K']

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

private lemma sum_log_div_sq_le_eight (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤ 8 := by
  calc ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Icc 1 K, 4 * (Real.sqrt (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := log_le_two_sqrt (by linarith)
        have hsq : ((k : ℝ) * ((k : ℝ) + 1)) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
        calc Real.log (k : ℝ) / (k : ℝ) ^ 2
            ≤ (2 * Real.sqrt (k : ℝ)) / (k : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hlog (by positivity)
          _ ≤ 4 * (Real.sqrt (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
              rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [Real.sqrt_nonneg (k : ℝ)]
    _ = 4 * ∑ k ∈ Finset.Icc 1 K, Real.sqrt (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (sum_sqrt_div_mul_succ_le K) (by norm_num)
    _ = 8 := by ring

private lemma sum_rho_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) ≤ 8 * (N : ℝ) := by
  have h1 := sum_rho_mul_weight N (fun _ => 1)
  simp only [mul_one] at h1
  rw [h1]
  calc ∑ k ∈ Finset.Icc 1 (Nat.sqrt N), (ArithmeticFunction.moebius k : ℝ) * Fsum (N / k ^ 2)
      ≤ ∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
          |(ArithmeticFunction.moebius k : ℝ) * Fsum (N / k ^ 2)| :=
        Finset.sum_le_sum fun _ _ => le_abs_self _
    _ ≤ ∑ k ∈ Finset.Icc 1 (Nat.sqrt N), 4 * (N : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul]
        have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
        have hF : |Fsum (N / k ^ 2)| ≤ 4 * ((N / k ^ 2 : ℕ) : ℝ) := abs_Fsum_le (N / k ^ 2)
        have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by
          have := (Finset.mem_Icc.mp hk).1; positivity
        have hdiv : ((N / k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) ^ 2 := by
          rw [le_div_iff₀ hkpos]
          have : (N / k ^ 2) * k ^ 2 ≤ N := by rw [mul_comm]; exact Nat.mul_div_le N (k ^ 2)
          exact_mod_cast this
        calc |(ArithmeticFunction.moebius k : ℝ)| * |Fsum (N / k ^ 2)|
            ≤ 1 * (4 * ((N / k ^ 2 : ℕ) : ℝ)) :=
              mul_le_mul hmu hF (abs_nonneg _) zero_le_one
          _ ≤ 4 * ((N : ℝ) / (k : ℝ) ^ 2) := by linarith
          _ = 4 * (N : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
    _ = 4 * (N : ℝ) * ∑ k ∈ Finset.Icc 1 (Nat.sqrt N), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * (N : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le_two (Nat.sqrt N)) (by positivity)
    _ = 8 * (N : ℝ) := by ring

private lemma summable_moebius_div_sq :
    Summable (fun k : ℕ => (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2)
    hasSum_zeta_two.summable fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
  have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
  exact div_le_div_of_nonneg_right hmu (sq_nonneg _)

private lemma tsum_moebius_div_sq :
    (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) = 6 / π ^ 2 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hmul : LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) 2 *
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = 1 :=
    ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  have hzeta : LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) 2 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two]
    push_cast; rfl
  have hmu : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 =
      ((∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    refine tsum_congr fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [LSeries.term_of_ne_zero hk]
      have hcpow : (k : ℂ) ^ (2 : ℂ) = ((k : ℝ) ^ 2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast; rfl
      rw [hcpow]
      push_cast; rfl
  rw [hzeta, hmu, ← Complex.ofReal_mul, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    Complex.ofReal_inj] at hmul
  have hpi : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp at hmul ⊢
  linarith

private lemma abs_sum_moebius_div_sq_sub_tsum {K : ℕ} (hK : 1 ≤ K) :
    |∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 - 6 / π ^ 2| ≤
      1 / (K : ℝ) := by
  rw [← tsum_moebius_div_sq]
  have hrange : (∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.range (K + 1), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ']
    have h0 : (ArithmeticFunction.moebius 0 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [h0, add_zero]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [show k - 1 + 1 = k by omega]
  rw [hrange]
  have hsplit := summable_moebius_div_sq.sum_add_tsum_nat_add (K + 1)
  have hdiff : (∑ k ∈ Finset.range (K + 1), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
      (∑' k : ℕ, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) =
      -(∑' j : ℕ, (ArithmeticFunction.moebius (j + (K + 1)) : ℝ) / ((j + (K + 1) : ℕ) : ℝ) ^ 2) := by
    linarith
  rw [hdiff, abs_neg]
  have hsum_tail : Summable (fun j : ℕ => (1 : ℝ) / ((j + (K + 1) : ℕ) : ℝ) ^ 2) :=
    hasSum_zeta_two.summable.comp_injective (add_left_injective (K + 1))
  have hsum_mu_tail : Summable (fun j : ℕ =>
      (ArithmeticFunction.moebius (j + (K + 1)) : ℝ) / ((j + (K + 1) : ℕ) : ℝ) ^ 2) :=
    summable_moebius_div_sq.comp_injective (add_left_injective (K + 1))
  calc |∑' j : ℕ, (ArithmeticFunction.moebius (j + (K + 1)) : ℝ) / ((j + (K + 1) : ℕ) : ℝ) ^ 2|
      ≤ ∑' j : ℕ, |(ArithmeticFunction.moebius (j + (K + 1)) : ℝ)| / ((j + (K + 1) : ℕ) : ℝ) ^ 2 := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_mu_tail.norm
    _ ≤ ∑' j : ℕ, (1 : ℝ) / ((j + (K + 1) : ℕ) : ℝ) ^ 2 := by
        have hsum_abs : Summable (fun j : ℕ =>
            |(ArithmeticFunction.moebius (j + (K + 1)) : ℝ)| / ((j + (K + 1) : ℕ) : ℝ) ^ 2) := by
          refine hsum_mu_tail.abs.congr fun j => ?_
          rw [abs_div, abs_of_nonneg (sq_nonneg ((j + (K + 1) : ℕ) : ℝ))]
        refine Summable.tsum_le_tsum (fun j => ?_) hsum_abs hsum_tail
        have hmu : |(ArithmeticFunction.moebius (j + (K + 1)) : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := j + (K + 1)))
        exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
    _ ≤ 1 / (K : ℝ) := by
        refine hsum_tail.tsum_le_of_sum_range_le fun n => ?_
        have htele : ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + (K + 1) : ℕ) : ℝ) ^ 2 ≤
            1 / (K : ℝ) - 1 / ((n + K : ℕ) : ℝ) := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ]
            have ha : (0 : ℝ) < ((n + K : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < n + K)
            have hcast : ((n + (K + 1) : ℕ) : ℝ) = ((n + K : ℕ) : ℝ) + 1 := by push_cast; ring
            have hcast2 : ((n + 1 + K : ℕ) : ℝ) = ((n + K : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hcast, hcast2]
            have hb : (0 : ℝ) < ((n + K : ℕ) : ℝ) + 1 := by linarith
            have hstep : (1 : ℝ) / (((n + K : ℕ) : ℝ) + 1) ^ 2 ≤
                1 / ((n + K : ℕ) : ℝ) - 1 / (((n + K : ℕ) : ℝ) + 1) := by
              rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
        have hnn : (0 : ℝ) ≤ 1 / ((n + K : ℕ) : ℝ) := by positivity
        linarith

private lemma abs_sum_rho_div_sub_main {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) - (3 / (2 * π)) * Real.log (N : ℝ)| ≤ 42 := by
  set K := Nat.sqrt N
  have hK : 1 ≤ K := by
    have : 1 ≤ Nat.sqrt 1 := by decide
    exact le_trans this (Nat.sqrt_le_sqrt hN)
  have h1 : ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) =
      ∑ k ∈ Finset.Icc 1 K,
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) * Gsum (N / k ^ 2) := by
    have hw := sum_rho_mul_weight N (fun d => 1 / (d : ℝ))
    simp only [mul_one_div] at hw
    rw [hw]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Gsum
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast; ring
  rw [h1]
  have hconst : (3 / (2 * π)) * Real.log (N : ℝ) =
      (π / 4) * Real.log (N : ℝ) * (6 / π ^ 2) := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  rw [hconst]
  have hrew :
      (∑ k ∈ Finset.Icc 1 K,
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) * Gsum (N / k ^ 2)) -
        (π / 4) * Real.log (N : ℝ) * (6 / π ^ 2) =
      (∑ k ∈ Finset.Icc 1 K,
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
            (Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ))) +
        (π / 4) * Real.log (N : ℝ) *
          ((∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) - 6 / π ^ 2) := by
    rw [mul_sub, Finset.mul_sum]
    have hsum_sub :
        (∑ k ∈ Finset.Icc 1 K,
            ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
              (Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ))) =
          (∑ k ∈ Finset.Icc 1 K,
              ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) * Gsum (N / k ^ 2)) -
            ∑ k ∈ Finset.Icc 1 K,
              (π / 4) * Real.log (N : ℝ) * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_sub]
    ring
  rw [hrew]
  have hb1 : |∑ k ∈ Finset.Icc 1 K,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
        (Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ))| ≤ 38 := by
    have hterm : ∀ k ∈ Finset.Icc 1 K,
        |((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
          (Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ))| ≤
          11 * ((1 : ℝ) / (k : ℝ) ^ 2) + 2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2_le : k ^ 2 ≤ N := by
        have hle := Nat.mul_le_mul hk.2 hk.2
        exact le_trans (by simpa [sq] using hle) (Nat.sqrt_le N)
      have hq1 : 1 ≤ N / k ^ 2 := (Nat.le_div_iff_mul_le (pow_pos (by omega) 2)).mpr (by simpa using hk2_le)
      have hG := abs_Gsum_sub_main hq1
      have hqpos : (0 : ℝ) < ((N / k ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / k ^ 2)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hrat_lo : ((N / k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hkpos 2)]
        have : (N / k ^ 2) * k ^ 2 ≤ N := by rw [mul_comm]; exact Nat.mul_div_le N (k ^ 2)
        exact_mod_cast this
      have hrat_hi : (N : ℝ) / (k : ℝ) ^ 2 ≤ 2 * ((N / k ^ 2 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (pow_pos hkpos 2)]
        have hlt := Nat.lt_mul_div_succ N (pow_pos (show 0 < k by omega) 2)
        have hnat : N ≤ 2 * (N / k ^ 2) * k ^ 2 := by nlinarith
        exact_mod_cast hnat
      have hlog_diff : |Real.log ((N / k ^ 2 : ℕ) : ℝ) - (Real.log (N : ℝ) - 2 * Real.log (k : ℝ))| ≤ 1 := by
        have hlog_div : Real.log ((N : ℝ) / (k : ℝ) ^ 2) = Real.log (N : ℝ) - 2 * Real.log (k : ℝ) := by
          rw [Real.log_div hNpos.ne' (pow_ne_zero 2 hkpos.ne'), Real.log_pow]
          push_cast; rfl
        rw [← hlog_div]
        have hlo : Real.log ((N / k ^ 2 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / (k : ℝ) ^ 2) :=
          Real.log_le_log hqpos hrat_lo
        have hhi : Real.log ((N : ℝ) / (k : ℝ) ^ 2) ≤ Real.log ((N / k ^ 2 : ℕ) : ℝ) + 1 := by
          calc Real.log ((N : ℝ) / (k : ℝ) ^ 2)
              ≤ Real.log (2 * ((N / k ^ 2 : ℕ) : ℝ)) := Real.log_le_log (by positivity) hrat_hi
            _ = Real.log 2 + Real.log ((N / k ^ 2 : ℕ) : ℝ) := Real.log_mul (by norm_num) hqpos.ne'
            _ ≤ 1 + Real.log ((N / k ^ 2 : ℕ) : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ = Real.log ((N / k ^ 2 : ℕ) : ℝ) + 1 := by ring
        rw [abs_sub_le_iff]; constructor <;> linarith
      have hGdiff : |Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ)| ≤
          11 + 2 * Real.log (k : ℝ) := by
        have hsplit_G : Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ) =
            (Gsum (N / k ^ 2) - (π / 4) * Real.log ((N / k ^ 2 : ℕ) : ℝ)) +
              (π / 4) * (Real.log ((N / k ^ 2 : ℕ) : ℝ) - (Real.log (N : ℝ) - 2 * Real.log (k : ℝ))) -
              (π / 2) * Real.log (k : ℝ) := by ring
        rw [hsplit_G]
        have hpi4 : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
        have hpi2 : π / 2 ≤ 2 := by linarith [Real.pi_lt_four]
        have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk.1)
        have htri1 : |(Gsum (N / k ^ 2) - (π / 4) * Real.log ((N / k ^ 2 : ℕ) : ℝ)) +
            (π / 4) * (Real.log ((N / k ^ 2 : ℕ) : ℝ) - (Real.log (N : ℝ) - 2 * Real.log (k : ℝ))) -
            (π / 2) * Real.log (k : ℝ)| ≤
            |Gsum (N / k ^ 2) - (π / 4) * Real.log ((N / k ^ 2 : ℕ) : ℝ)| +
            |(π / 4) * (Real.log ((N / k ^ 2 : ℕ) : ℝ) - (Real.log (N : ℝ) - 2 * Real.log (k : ℝ)))| +
            |(π / 2) * Real.log (k : ℝ)| := by
          calc _ ≤ |(Gsum (N / k ^ 2) - (π / 4) * Real.log ((N / k ^ 2 : ℕ) : ℝ)) +
                (π / 4) * (Real.log ((N / k ^ 2 : ℕ) : ℝ) - (Real.log (N : ℝ) - 2 * Real.log (k : ℝ)))| +
                |(π / 2) * Real.log (k : ℝ)| := by
                  simpa [sub_eq_add_neg, abs_neg] using
                    abs_add_le ((Gsum (N / k ^ 2) - (π / 4) * Real.log ((N / k ^ 2 : ℕ) : ℝ)) +
                      (π / 4) * (Real.log ((N / k ^ 2 : ℕ) : ℝ) - (Real.log (N : ℝ) - 2 * Real.log (k : ℝ))))
                      (-((π / 2) * Real.log (k : ℝ)))
            _ ≤ _ := by gcongr; exact abs_add_le _ _
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ π / 4),
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ π / 2),
          abs_of_nonneg hlogk] at htri1
        nlinarith [Real.pi_pos]
      rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
      have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
      have hcoeff : |(ArithmeticFunction.moebius k : ℝ)| / (k : ℝ) ^ 2 ≤ 1 / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hmu (sq_nonneg _)
      calc |(ArithmeticFunction.moebius k : ℝ)| / (k : ℝ) ^ 2 *
            |Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ)|
          ≤ (1 / (k : ℝ) ^ 2) * (11 + 2 * Real.log (k : ℝ)) :=
            mul_le_mul hcoeff hGdiff (abs_nonneg _) (by positivity)
        _ = 11 * ((1 : ℝ) / (k : ℝ) ^ 2) + 2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2) := by ring
    calc |∑ k ∈ Finset.Icc 1 K,
            ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
              (Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ))|
        ≤ ∑ k ∈ Finset.Icc 1 K,
            |((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
              (Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            (11 * ((1 : ℝ) / (k : ℝ) ^ 2) + 2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = 11 * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2) +
            2 * (∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 11 * 2 + 2 * 8 := by
          gcongr
          · exact sum_inv_sq_le_two K
          · exact sum_log_div_sq_le_eight K
      _ = 38 := by norm_num
  have hb2 : |(π / 4) * Real.log (N : ℝ) *
      ((∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) - 6 / π ^ 2)| ≤ 4 := by
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ π / 4),
      abs_of_nonneg hlogN_nn]
    have hpi4 : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    have hsqrt_lt : Real.sqrt (N : ℝ) ≤ 2 * (K : ℝ) := by
      have h1 : N < (K + 1) * (K + 1) := Nat.lt_succ_sqrt N
      have h2 : (K + 1) * (K + 1) ≤ (2 * K) * (2 * K) := by nlinarith
      have h3 : (N : ℝ) ≤ (2 * (K : ℝ)) ^ 2 := by
        have : N ≤ (2 * K) * (2 * K) := le_trans h1.le h2
        exact_mod_cast (by simpa [sq] using this)
      rw [Real.sqrt_le_left (by positivity)]
      exact h3
    have hlogN : Real.log (N : ℝ) ≤ 4 * (K : ℝ) := by
      linarith [log_le_two_sqrt hNpos]
    calc (π / 4) * Real.log (N : ℝ) *
          |∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 - 6 / π ^ 2|
        ≤ 1 * (4 * (K : ℝ)) * (1 / (K : ℝ)) := by
          have h1 : (π / 4) * Real.log (N : ℝ) ≤ 1 * (4 * (K : ℝ)) :=
            mul_le_mul hpi4 hlogN hlogN_nn zero_le_one
          exact mul_le_mul h1 (abs_sum_moebius_div_sq_sub_tsum hK) (abs_nonneg _) (by positivity)
      _ = 4 := by field_simp
  calc _ ≤ |∑ k ∈ Finset.Icc 1 K,
            ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) *
              (Gsum (N / k ^ 2) - (π / 4) * Real.log (N : ℝ))| +
          |(π / 4) * Real.log (N : ℝ) *
            ((∑ k ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) - 6 / π ^ 2)| :=
        abs_add_le _ _
    _ ≤ 42 := by linarith

/-! ### Step 7: Main theorems -/

/--
More concrete example for $f(n) = n^2 + 1$, where the asymptote is
$\sum_{n \le x} \tau(n^2 + 1) \sim \frac{3}{\pi} x \log x + O(x)$. See Tao's blog [T].
-/
theorem erdos_975.variants.n2_plus_1_strong :
    (fun x ↦ Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * log x) =O[atTop] id := by
  refine Asymptotics.IsBigO.of_bound 119 ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ x by linarith)]
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN1 : 1 ≤ N := by omega
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h3pi : 3 / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hdecomp :
      Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * log x =
        (Erdos975Sum (X ^ 2 + 1) x - 2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ)) +
        (2 * (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) - (3 / (2 * π)) * log (N : ℝ))) +
        ((3 / π) * ((N : ℝ) - x) * log (N : ℝ)) +
        ((3 / π) * x * (log (N : ℝ) - log x)) := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hdecomp]
  have hb1 : |Erdos975Sum (X ^ 2 + 1) x -
      2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ)| ≤ 33 * x := by
    have h1 := abs_erdos975Sum_sub_rho_sum x
    have h2 := sum_rho_le N
    linarith
  have hb2 : |2 * (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) -
      (3 / (2 * π)) * log (N : ℝ))| ≤ 84 * x := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]
    have h1 := abs_sum_rho_div_sub_main hN1
    nlinarith
  have hb3 : |(3 / π) * ((N : ℝ) - x) * log (N : ℝ)| ≤ x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / π)]
    have hdiff : |(N : ℝ) - x| ≤ 1 := by rw [abs_sub_le_iff]; constructor <;> linarith
    have hlog_nn : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hlog_le : log (N : ℝ) ≤ x := by linarith [Real.log_le_sub_one_of_pos hNpos]
    rw [abs_of_nonneg hlog_nn]
    have h1 : (3 / π) * |(N : ℝ) - x| ≤ 1 * 1 :=
      mul_le_mul h3pi hdiff (abs_nonneg _) zero_le_one
    nlinarith
  have hb4 : |(3 / π) * x * (log (N : ℝ) - log x)| ≤ x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / π),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
    have hlog_lo : log (N : ℝ) ≤ log x := Real.log_le_log hNpos hNx
    have hlog_hi : log x ≤ log (N : ℝ) + 1 := by
      have hx2N : x ≤ 2 * (N : ℝ) := by
        have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      calc log x ≤ log (2 * (N : ℝ)) := Real.log_le_log (by linarith) hx2N
        _ = log 2 + log (N : ℝ) := Real.log_mul (by norm_num) hNpos.ne'
        _ ≤ 1 + log (N : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = log (N : ℝ) + 1 := by ring
    have hlog_diff : |log (N : ℝ) - log x| ≤ 1 := by
      rw [abs_sub_le_iff]; constructor <;> linarith
    have h1 : (3 / π) * |log (N : ℝ) - log x| ≤ 1 * 1 :=
      mul_le_mul h3pi hlog_diff (abs_nonneg _) zero_le_one
    nlinarith
  calc _ ≤ |(Erdos975Sum (X ^ 2 + 1) x - 2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ)) +
            (2 * (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) - (3 / (2 * π)) * log (N : ℝ))) +
            ((3 / π) * ((N : ℝ) - x) * log (N : ℝ))| +
          |(3 / π) * x * (log (N : ℝ) - log x)| := abs_add_le _ _
    _ ≤ |(Erdos975Sum (X ^ 2 + 1) x - 2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ)) +
            (2 * (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) - (3 / (2 * π)) * log (N : ℝ)))| +
          |(3 / π) * ((N : ℝ) - x) * log (N : ℝ)| +
          |(3 / π) * x * (log (N : ℝ) - log x)| := by gcongr; exact abs_add_le _ _
    _ ≤ |Erdos975Sum (X ^ 2 + 1) x - 2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ)| +
          |2 * (N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (rho d : ℝ) / (d : ℝ) - (3 / (2 * π)) * log (N : ℝ))| +
          |(3 / π) * ((N : ℝ) - x) * log (N : ℝ)| +
          |(3 / π) * x * (log (N : ℝ) - log x)| := by gcongr; exact abs_add_le _ _
    _ ≤ 119 * x := by linarith

/-- Asymptotics for `Erdos975Sum` with $f(X) = X^2 + 1$. -/
theorem erdos_975.variants.n2_plus_1 :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum (X ^ 2 + 1) x / (x * log x)) atTop (𝓝 c) := by
  refine ⟨3 / π, by positivity, ?_⟩
  obtain ⟨C, hC⟩ := erdos_975.variants.n2_plus_1_strong.bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun x : ℝ => max C 0 / log x) ?_ ?_
  · filter_upwards [hC, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 < log x := Real.log_pos hx1
    have hxpos : 0 < x := by linarith
    have hrew : Erdos975Sum (X ^ 2 + 1) x / (x * log x) - 3 / π =
        (Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * log x) / (x * log x) := by
      field_simp
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos (mul_pos hxpos hlog),
      div_le_div_iff₀ (mul_pos hxpos hlog) hlog]
    rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hxpos] at hx
    have hle : C * x ≤ max C 0 * x := mul_le_mul_of_nonneg_right (le_max_left C 0) hxpos.le
    nlinarith
  · simpa using tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

end Erdos975
