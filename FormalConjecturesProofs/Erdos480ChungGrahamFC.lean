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

/-!
# Erdős Problem 480 (Chung–Graham Theorem and Sharpness)

We prove both Chung–Graham variants of Erdős Problem 480 (1981/1984):
- `Erdos480.erdos_480.variants.chung_graham`: For every sequence `x : ℕ → [0, 1]`,
  `⨅ (n : ℕ+), liminf_{m → ∞} n |x (m + n) - x m| ≤ 1 / c`,
  where `c = 1 + ∑' (k : ℕ+), 1 / F_{2k}`.
- `Erdos480.erdos_480.variants.chung_graham_best_possible`: This constant `1 / c` is sharp,
  witnessed by the Chung–Graham even-Fibonacci digit expansion sequence
  `x_m = (1 / c) ∑ d_i(m) / F_{2i}`.
-/

@[expose] public section

namespace Erdos480

open Filter

/-! ### Section 1: Fibonacci Identities and Convergence of `c` -/

private lemma fib_two_mul_ge_pow : ∀ k : ℕ, 2 ^ k ≤ Nat.fib (2 * (k + 1))
  | 0 => by decide
  | k + 1 => by
    have ih := fib_two_mul_ge_pow k
    have h1 : Nat.fib (2 * (k + 1) + 2) =
        Nat.fib (2 * (k + 1)) + Nat.fib (2 * (k + 1) + 1) := Nat.fib_add_two
    have h2 : Nat.fib (2 * (k + 1)) ≤ Nat.fib (2 * (k + 1) + 1) :=
      Nat.fib_mono (by omega)
    have h3 : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
    rw [h3, h1, pow_succ']
    omega

private lemma summable_inv_fib_even_nat :
    Summable (fun k : ℕ => (1 : ℝ) / (Nat.fib (2 * (k + 1)) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hpow : (2 : ℝ) ^ k ≤ (Nat.fib (2 * (k + 1)) : ℝ) := by
    exact_mod_cast fib_two_mul_ge_pow k
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [one_div_pow]
  exact one_div_le_one_div_of_le hpos hpow

private noncomputable def cConst : ℝ :=
  1 + ∑' (k : ℕ+), (1 : ℝ) / (2 * k : ℕ).fib

private noncomputable def cPartial (t : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range t, (1 : ℝ) / (Nat.fib (2 * (k + 1)) : ℝ)

private lemma cConst_eq_tsum_nat :
    cConst = 1 + ∑' (k : ℕ), (1 : ℝ) / (Nat.fib (2 * (k + 1)) : ℝ) := by
  unfold cConst
  congr 1
  simpa using (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (1 : ℝ) / ((2 * n).fib : ℝ)))

private lemma tendsto_cPartial : Tendsto cPartial atTop (nhds cConst) := by
  rw [cConst_eq_tsum_nat]
  exact tendsto_const_nhds.add summable_inv_fib_even_nat.hasSum.tendsto_sum_nat

private lemma cPartial_le_cConst (t : ℕ) : cPartial t ≤ cConst := by
  rw [cConst_eq_tsum_nat]
  unfold cPartial
  gcongr
  exact summable_inv_fib_even_nat.sum_le_tsum (Finset.range t) (fun _ _ => by positivity)

private lemma two_le_cConst : (2 : ℝ) ≤ cConst := by
  have h := cPartial_le_cConst 1
  unfold cPartial at h
  norm_num [Nat.fib] at h
  linarith

private lemma cConst_pos : (0 : ℝ) < cConst := by
  linarith [two_le_cConst]

/-- Simultaneous Cassini identities in `ℕ`:
`F_{2k+1}^2 = F_{2k} * F_{2k+2} + 1` and `F_{2k+2}^2 + 1 = F_{2k+1} * F_{2k+3}`. -/
private lemma cassini_pair : ∀ k : ℕ,
    (Nat.fib (2 * k + 1)) ^ 2 = Nat.fib (2 * k) * Nat.fib (2 * k + 2) + 1 ∧
    (Nat.fib (2 * k + 2)) ^ 2 + 1 = Nat.fib (2 * k + 1) * Nat.fib (2 * k + 3)
  | 0 => by decide
  | k + 1 => by
    obtain ⟨_, h2⟩ := cassini_pair k
    have hf0 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
    have hf1 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
    have hf2 : Nat.fib (2 * k + 5) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := Nat.fib_add_two
    have hidx1 : 2 * (k + 1) = 2 * k + 2 := by omega
    have hidx2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hidx3 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    have hidx4 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
    rw [hidx4, hidx3, hidx2, hidx1]
    have hp1 : (Nat.fib (2 * k + 3)) ^ 2 = Nat.fib (2 * k + 2) * Nat.fib (2 * k + 4) + 1 := by
      zify at h2 hf0 hf1 ⊢
      nlinarith
    have hp2 : (Nat.fib (2 * k + 4)) ^ 2 + 1 = Nat.fib (2 * k + 3) * Nat.fib (2 * k + 5) := by
      zify at hp1 hf1 hf2 ⊢
      nlinarith
    exact ⟨hp1, hp2⟩

private lemma cassini_odd (k : ℕ) :
    (Nat.fib (2 * k + 1) : ℝ) ^ 2 =
      (Nat.fib (2 * k) : ℝ) * (Nat.fib (2 * k + 2) : ℝ) + 1 := by
  exact_mod_cast (cassini_pair k).1

/-! ### Section 2: Finite Block Span Bound and Proof of `chung_graham` -/

private noncomputable def Ustar (n : ℕ) : ℝ :=
  if n % 2 = 1 then cPartial (n / 2 - 1)
  else cPartial (n / 2 - 2) + 1 / (Nat.fib (n - 1) : ℝ)

private lemma Ustar_odd (t : ℕ) :
    Ustar (2 * t + 1) = cPartial (t - 1) := by
  unfold Ustar
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [h1, h2]

private lemma Ustar_even (t : ℕ) (_ht : 1 ≤ t) :
    Ustar (2 * t + 2) = cPartial (t - 1) + 1 / (Nat.fib (2 * t + 1) : ℝ) := by
  unfold Ustar
  have h1 : (2 * t + 2) % 2 = 0 := by omega
  have h3 : 2 * t + 2 - 1 = 2 * t + 1 := by omega
  simp [h1, h3]

private lemma cPartial_succ (t : ℕ) :
    cPartial (t + 1) = cPartial t + 1 / (Nat.fib (2 * (t + 1)) : ℝ) := by
  unfold cPartial
  rw [Finset.sum_range_succ, add_assoc]

private lemma Ustar_odd_step (t : ℕ) (ht : 2 ≤ t) :
    Ustar (2 * t + 1) = Ustar (2 * t - 1) + 1 / (Nat.fib (2 * t - 2) : ℝ) := by
  have h1 : 2 * t - 1 = 2 * (t - 1) + 1 := by omega
  have h2 : 2 * t - 2 = 2 * ((t - 2) + 1) := by omega
  rw [Ustar_odd t, h1, Ustar_odd (t - 1), h2]
  have h4 : t - 1 - 1 = t - 2 := by omega
  have h3 : t - 1 = (t - 2) + 1 := by omega
  rw [h4, h3, cPartial_succ]

private lemma Ustar_even_step (t : ℕ) (ht : 1 ≤ t) :
    Ustar (2 * t + 2) = Ustar (2 * t + 1) + 1 / (Nat.fib (2 * t + 1) : ℝ) := by
  rw [Ustar_even t ht, Ustar_odd t]

private lemma Ustar_even_two_step (t : ℕ) (ht : 2 ≤ t) :
    Ustar (2 * t + 2) = Ustar (2 * t) +
      1 / (Nat.fib (2 * t - 2) : ℝ) - 1 / (Nat.fib (2 * t - 1) : ℝ) +
      1 / (Nat.fib (2 * t + 1) : ℝ) := by
  have hprev : Ustar (2 * t) = cPartial (t - 2) + 1 / (Nat.fib (2 * t - 1) : ℝ) := by
    have h1 : 2 * t = 2 * (t - 1) + 2 := by omega
    conv_lhs => rw [h1, Ustar_even (t - 1) (by omega)]
    rw [show t - 1 - 1 = t - 2 by omega, show 2 * (t - 1) + 1 = 2 * t - 1 by omega]
  have hstep : cPartial (t - 1) = cPartial (t - 2) + 1 / (Nat.fib (2 * t - 2) : ℝ) := by
    rw [show t - 1 = (t - 2) + 1 by omega, cPartial_succ,
        show 2 * (t - 2 + 1) = 2 * t - 2 by omega]
  rw [Ustar_even t (by omega), hprev, hstep]
  ring

private lemma ineq_O1a (t : ℕ) (ht : 2 ≤ t) :
    1 / (Nat.fib (2 * t - 2) : ℝ) ≤
      1 / (Nat.fib (2 * t - 1) : ℝ) + 1 / ((Nat.fib (2 * t) : ℝ) - 1) := by
  set a : ℝ := (Nat.fib (2 * t - 2) : ℝ)
  set b : ℝ := (Nat.fib (2 * t - 1) : ℝ)
  have hf : (Nat.fib (2 * t) : ℝ) = a + b := by
    have : 2 * t = (2 * t - 2) + 2 := by omega
    rw [this, Nat.fib_add_two]; push_cast; simp [a, b, show 2 * t - 2 + 1 = 2 * t - 1 by omega]
  have hcas : b ^ 2 = a * (a + b) + 1 := by
    have h := cassini_odd (t - 1)
    have e1 : 2 * (t - 1) + 1 = 2 * t - 1 := by omega
    have e2 : 2 * (t - 1) = 2 * t - 2 := by omega
    have e3 : 2 * (t - 1) + 2 = 2 * t := by omega
    rw [e3, e1, e2, hf] at h
    exact h
  have ha : 1 ≤ a := by
    change (1 : ℝ) ≤ (Nat.fib (2 * t - 2) : ℝ)
    have : 1 ≤ Nat.fib (2 * t - 2) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast this
  have hba : a + 1 ≤ b := by
    change (Nat.fib (2 * t - 2) : ℝ) + 1 ≤ (Nat.fib (2 * t - 1) : ℝ)
    have hstep : Nat.fib (2 * t - 1) = Nat.fib (2 * t - 3) + Nat.fib (2 * t - 2) := by
      have : 2 * t - 1 = (2 * t - 3) + 2 := by omega
      rw [this, Nat.fib_add_two]; rw [show 2 * t - 3 + 1 = 2 * t - 2 by omega]
    have hpos : 1 ≤ Nat.fib (2 * t - 3) := Nat.fib_pos.mpr (by omega)
    have : Nat.fib (2 * t - 2) + 1 ≤ Nat.fib (2 * t - 1) := by omega
    exact_mod_cast this
  rw [hf]
  have h1 : 0 < a := by linarith
  have h2 : 0 < b := by linarith
  have h3 : 0 < a + b - 1 := by linarith
  rw [div_le_iff₀ h1]
  have hmul : (1 / b + 1 / (a + b - 1)) * a = (a * (a + b - 1) + a * b) / (b * (a + b - 1)) := by
    field_simp
  rw [hmul, le_div_iff₀ (mul_pos h2 h3)]
  nlinarith

private lemma ineq_O1b (t : ℕ) (ht : 2 ≤ t) :
    1 / (Nat.fib (2 * t - 2) : ℝ) ≤
      1 / ((Nat.fib (2 * t - 1) : ℝ) - 1) + 1 / (Nat.fib (2 * t) : ℝ) := by
  set a : ℝ := (Nat.fib (2 * t - 2) : ℝ)
  set b : ℝ := (Nat.fib (2 * t - 1) : ℝ)
  have hf : (Nat.fib (2 * t) : ℝ) = a + b := by
    have : 2 * t = (2 * t - 2) + 2 := by omega
    rw [this, Nat.fib_add_two]; push_cast; simp [a, b, show 2 * t - 2 + 1 = 2 * t - 1 by omega]
  have hcas : b ^ 2 = a * (a + b) + 1 := by
    have h := cassini_odd (t - 1)
    have e1 : 2 * (t - 1) + 1 = 2 * t - 1 := by omega
    have e2 : 2 * (t - 1) = 2 * t - 2 := by omega
    have e3 : 2 * (t - 1) + 2 = 2 * t := by omega
    rw [e3, e1, e2, hf] at h
    exact h
  have ha : 1 ≤ a := by
    change (1 : ℝ) ≤ (Nat.fib (2 * t - 2) : ℝ)
    have : 1 ≤ Nat.fib (2 * t - 2) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast this
  have hb : 2 ≤ b := by
    change (2 : ℝ) ≤ (Nat.fib (2 * t - 1) : ℝ)
    have : 2 ≤ Nat.fib (2 * t - 1) := by
      calc 2 = Nat.fib 3 := by decide
        _ ≤ Nat.fib (2 * t - 1) := Nat.fib_mono (by omega)
    exact_mod_cast this
  rw [hf]
  have h1 : 0 < a := by linarith
  have h2 : 0 < b - 1 := by linarith
  have h3 : 0 < a + b := by linarith
  rw [div_le_iff₀ h1]
  have hmul : (1 / (b - 1) + 1 / (a + b)) * a =
      (a * (a + b) + a * (b - 1)) / ((b - 1) * (a + b)) := by
    field_simp
  rw [hmul, le_div_iff₀ (mul_pos h2 h3)]
  nlinarith

private lemma ineq_O4 (t : ℕ) (ht : 2 ≤ t) :
    1 / (Nat.fib (2 * t - 2) : ℝ) ≤
      2 / ((Nat.fib (2 * t) : ℝ) - 1) + 1 / ((Nat.fib (2 * t + 1) : ℝ) - 1) := by
  set a : ℝ := (Nat.fib (2 * t - 2) : ℝ)
  set b : ℝ := (Nat.fib (2 * t - 1) : ℝ)
  have hf0 : (Nat.fib (2 * t) : ℝ) = a + b := by
    have : 2 * t = (2 * t - 2) + 2 := by omega
    rw [this, Nat.fib_add_two]; push_cast; simp [a, b, show 2 * t - 2 + 1 = 2 * t - 1 by omega]
  have hf1 : (Nat.fib (2 * t + 1) : ℝ) = a + 2 * b := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.fib_add_two]
    have e : 2 * t - 1 + 1 = 2 * t := by omega
    rw [e]; push_cast; rw [hf0]; change b + (a + b) = a + 2 * b; ring
  have hcas : b ^ 2 = a * (a + b) + 1 := by
    have h := cassini_odd (t - 1)
    have e1 : 2 * (t - 1) + 1 = 2 * t - 1 := by omega
    have e2 : 2 * (t - 1) = 2 * t - 2 := by omega
    have e3 : 2 * (t - 1) + 2 = 2 * t := by omega
    rw [e3, e1, e2, hf0] at h
    exact h
  have ha : 1 ≤ a := by
    change (1 : ℝ) ≤ (Nat.fib (2 * t - 2) : ℝ)
    have : 1 ≤ Nat.fib (2 * t - 2) := Nat.fib_pos.mpr (by omega)
    exact_mod_cast this
  have hba : a + 1 ≤ b := by
    change (Nat.fib (2 * t - 2) : ℝ) + 1 ≤ (Nat.fib (2 * t - 1) : ℝ)
    have hstep : Nat.fib (2 * t - 1) = Nat.fib (2 * t - 3) + Nat.fib (2 * t - 2) := by
      have : 2 * t - 1 = (2 * t - 3) + 2 := by omega
      rw [this, Nat.fib_add_two]; rw [show 2 * t - 3 + 1 = 2 * t - 2 by omega]
    have hpos : 1 ≤ Nat.fib (2 * t - 3) := Nat.fib_pos.mpr (by omega)
    have : Nat.fib (2 * t - 2) + 1 ≤ Nat.fib (2 * t - 1) := by omega
    exact_mod_cast this
  rw [hf0, hf1]
  have h1 : 0 < a := by linarith
  have h2 : 0 < a + b - 1 := by linarith
  have h3 : 0 < a + 2 * b - 1 := by linarith
  rw [div_le_iff₀ h1]
  have hmul : (2 / (a + b - 1) + 1 / (a + 2 * b - 1)) * a =
      (2 * a * (a + 2 * b - 1) + a * (a + b - 1)) / ((a + b - 1) * (a + 2 * b - 1)) := by
    field_simp
  rw [hmul, le_div_iff₀ (mul_pos h2 h3)]
  nlinarith

private lemma ineq_E4 (t : ℕ) (ht : 3 ≤ t) :
    1 / (Nat.fib (2 * t - 2) : ℝ) - 1 / (Nat.fib (2 * t - 1) : ℝ) +
      1 / (Nat.fib (2 * t + 1) : ℝ) ≤
      2 / ((Nat.fib (2 * t + 1) : ℝ) - 1) + 1 / ((Nat.fib (2 * t + 2) : ℝ) - 1) := by
  set a : ℝ := (Nat.fib (2 * t - 2) : ℝ)
  set b : ℝ := (Nat.fib (2 * t - 1) : ℝ)
  have hf0 : (Nat.fib (2 * t) : ℝ) = a + b := by
    have : 2 * t = (2 * t - 2) + 2 := by omega
    rw [this, Nat.fib_add_two]; push_cast; simp [a, b, show 2 * t - 2 + 1 = 2 * t - 1 by omega]
  have hf1 : (Nat.fib (2 * t + 1) : ℝ) = a + 2 * b := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.fib_add_two]
    have e : 2 * t - 1 + 1 = 2 * t := by omega
    rw [e]; push_cast; rw [hf0]; change b + (a + b) = a + 2 * b; ring
  have hf2 : (Nat.fib (2 * t + 2) : ℝ) = 2 * a + 3 * b := by
    have : 2 * t + 2 = (2 * t) + 2 := by omega
    rw [this, Nat.fib_add_two]; push_cast; rw [hf0, hf1]; ring
  have hcas : b ^ 2 = a * (a + b) + 1 := by
    have h := cassini_odd (t - 1)
    have e1 : 2 * (t - 1) + 1 = 2 * t - 1 := by omega
    have e2 : 2 * (t - 1) = 2 * t - 2 := by omega
    have e3 : 2 * (t - 1) + 2 = 2 * t := by omega
    rw [e3, e1, e2, hf0] at h
    exact h
  have ha : 3 ≤ a := by
    change (3 : ℝ) ≤ (Nat.fib (2 * t - 2) : ℝ)
    have : 3 ≤ Nat.fib (2 * t - 2) := by
      calc 3 = Nat.fib 4 := by decide
        _ ≤ Nat.fib (2 * t - 2) := Nat.fib_mono (by omega)
    exact_mod_cast this
  have hb : 5 ≤ b := by
    change (5 : ℝ) ≤ (Nat.fib (2 * t - 1) : ℝ)
    have : 5 ≤ Nat.fib (2 * t - 1) := by
      calc 5 = Nat.fib 5 := by decide
        _ ≤ Nat.fib (2 * t - 1) := Nat.fib_mono (by omega)
    exact_mod_cast this
  rw [hf1, hf2]
  have h1 : 0 < a := by linarith
  have h2 : 0 < b := by linarith
  have h3 : 0 < a + 2 * b := by linarith
  have h4 : 0 < a + 2 * b - 1 := by linarith
  have h5 : 0 < 2 * a + 3 * b - 1 := by linarith
  have hden : 0 < a * b * (a + 2 * b) * (a + 2 * b - 1) * (2 * a + 3 * b - 1) := by positivity
  rw [← sub_nonneg]
  have hcomb :
      (2 / (a + 2 * b - 1) + 1 / (2 * a + 3 * b - 1)) -
      (1 / a - 1 / b + 1 / (a + 2 * b)) =
      (2 * a * b * (a + 2 * b) * (2 * a + 3 * b - 1) +
       a * b * (a + 2 * b) * (a + 2 * b - 1) -
       b * (a + 2 * b) * (a + 2 * b - 1) * (2 * a + 3 * b - 1) +
       a * (a + 2 * b) * (a + 2 * b - 1) * (2 * a + 3 * b - 1) -
       a * b * (a + 2 * b - 1) * (2 * a + 3 * b - 1)) /
      (a * b * (a + 2 * b) * (a + 2 * b - 1) * (2 * a + 3 * b - 1)) := by
    rw [eq_div_iff hden.ne']
    set d1 : ℝ := a + 2 * b
    set d2 : ℝ := a + 2 * b - 1
    set d3 : ℝ := 2 * a + 3 * b - 1
    have hd1 : d1 ≠ 0 := h3.ne'
    have hd2 : d2 ≠ 0 := h4.ne'
    have hd3 : d3 ≠ 0 := h5.ne'
    field_simp [h1.ne', h2.ne', hd1, hd2, hd3]
    ring
  rw [hcomb]
  refine div_nonneg ?_ hden.le
  have hb2 : b ^ 2 = a * b + a ^ 2 + 1 := by linarith
  have hb3 : b ^ 3 = (2 * a ^ 2 + 1) * b + (a ^ 3 + a) := by
    calc b ^ 3 = b * b ^ 2 := by ring
      _ = b * (a * b + a ^ 2 + 1) := by rw [hb2]
      _ = a * b ^ 2 + (a ^ 2 + 1) * b := by ring
      _ = a * (a * b + a ^ 2 + 1) + (a ^ 2 + 1) * b := by rw [hb2]
      _ = (2 * a ^ 2 + 1) * b + (a ^ 3 + a) := by ring
  have hb4 : b ^ 4 = (3 * a ^ 3 + 2 * a) * b + (2 * a ^ 4 + 3 * a ^ 2 + 1) := by
    calc b ^ 4 = b * b ^ 3 := by ring
      _ = b * ((2 * a ^ 2 + 1) * b + (a ^ 3 + a)) := by rw [hb3]
      _ = (2 * a ^ 2 + 1) * b ^ 2 + (a ^ 3 + a) * b := by ring
      _ = (2 * a ^ 2 + 1) * (a * b + a ^ 2 + 1) + (a ^ 3 + a) * b := by rw [hb2]
      _ = (3 * a ^ 3 + 2 * a) * b + (2 * a ^ 4 + 3 * a ^ 2 + 1) := by ring
  have hred :
      2 * a * b * (a + 2 * b) * (2 * a + 3 * b - 1) +
      a * b * (a + 2 * b) * (a + 2 * b - 1) -
      b * (a + 2 * b) * (a + 2 * b - 1) * (2 * a + 3 * b - 1) +
      a * (a + 2 * b) * (a + 2 * b - 1) * (2 * a + 3 * b - 1) -
      a * b * (a + 2 * b - 1) * (2 * a + 3 * b - 1) =
      a ^ 2 * (7 * a - 15) + 12 * a * b * (a - 2) + 10 * (a + b) - 14 := by
    have hexp :
        2 * a * b * (a + 2 * b) * (2 * a + 3 * b - 1) +
        a * b * (a + 2 * b) * (a + 2 * b - 1) -
        b * (a + 2 * b) * (a + 2 * b - 1) * (2 * a + 3 * b - 1) +
        a * (a + 2 * b) * (a + 2 * b - 1) * (2 * a + 3 * b - 1) -
        a * b * (a + 2 * b - 1) * (2 * a + 3 * b - 1) =
        -12 * b ^ 4 + (2 * a + 10) * b ^ 3 + (20 * a ^ 2 - 2) * b ^ 2 +
        (12 * a ^ 3 - 8 * a ^ 2) * b + (2 * a ^ 4 - 3 * a ^ 3 + a ^ 2) := by
      ring
    rw [hexp, hb4, hb3, hb2]
    ring
  rw [hred]
  nlinarith

/-- Separation predicate for a sequence `y : ℕ → ℝ` on `{0, ..., N - 1}`. -/
private def WellSep (N : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → j < N → 1 / ((j - i : ℕ) : ℝ) ≤ |y j - y i|

private lemma WellSep.abs_ge {N : ℕ} {y : ℕ → ℝ} (hy : WellSep N y)
    {i j : ℕ} (hi : i < N) (hj : j < N) (hne : i ≠ j) {d : ℕ}
    (hd : (i ≤ j ∧ j - i ≤ d) ∨ (j ≤ i ∧ i - j ≤ d)) :
    1 / (d : ℝ) ≤ |y j - y i| := by
  rcases hd with ⟨hle, hle'⟩ | ⟨hle, hle'⟩
  · have hlt : i < j := lt_of_le_of_ne hle hne
    have h1 := hy i j hlt hj
    have hpos : (0 : ℝ) < ((j - i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    have hleR : ((j - i : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle'
    exact le_trans (one_div_le_one_div_of_le hpos hleR) h1
  · have hlt : j < i := lt_of_le_of_ne hle hne.symm
    have h1 := hy j i hlt hi
    rw [abs_sub_comm] at h1
    have hpos : (0 : ℝ) < ((i - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    have hleR : ((i - j : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle'
    exact le_trans (one_div_le_one_div_of_le hpos hleR) h1

private lemma WellSep.sub_ge_of_le {N : ℕ} {y : ℕ → ℝ} (hy : WellSep N y)
    {i j : ℕ} (hi : i < N) (hj : j < N) (hne : i ≠ j) (hle : y i ≤ y j) {d : ℕ}
    (hd : (i ≤ j ∧ j - i ≤ d) ∨ (j ≤ i ∧ i - j ≤ d)) :
    1 / (d : ℝ) ≤ y j - y i := by
  have h := hy.abs_ge hi hj hne hd
  rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at h

private lemma WellSep.shift {N : ℕ} {y : ℕ → ℝ} (hy : WellSep N y)
    {a M : ℕ} (hM : a + M ≤ N) : WellSep M (fun i => y (a + i)) := by
  intro i j hij hj
  have h := hy (a + i) (a + j) (by omega) (by omega)
  rwa [show a + j - (a + i) = j - i by omega] at h

private lemma WellSep.reflect {N : ℕ} {y : ℕ → ℝ} (hy : WellSep N y) :
    WellSep N (fun i => y (N - 1 - i)) := by
  intro i j hij hj
  have h := hy (N - 1 - j) (N - 1 - i) (by omega) (by omega)
  rw [abs_sub_comm]
  rwa [show N - 1 - i - (N - 1 - j) = j - i by omega] at h

private lemma WellSep.neg {N : ℕ} {y : ℕ → ℝ} (hy : WellSep N y) :
    WellSep N (fun i => -y i) := by
  intro i j hij hj
  have h := hy i j hij hj
  rw [show -y j - -y i = -(y j - y i) by ring, abs_neg]
  exact h

private lemma exists_min_max_range {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) :
    ∃ u < N, ∃ v < N, (∀ i < N, y u ≤ y i) ∧ (∀ i < N, y i ≤ y v) := by
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN.ne'
  obtain ⟨u, hu, humin⟩ := Finset.exists_min_image (Finset.range N) y hne
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image (Finset.range N) y hne
  exact ⟨u, Finset.mem_range.mp hu, v, Finset.mem_range.mp hv,
    fun i hi => humin i (Finset.mem_range.mpr hi),
    fun i hi => hvmax i (Finset.mem_range.mpr hi)⟩

private lemma span_three {y : ℕ → ℝ} (hy : WellSep 3 y) :
    ∃ p < 3, ∃ q < 3, (3 / 2 : ℝ) ≤ y q - y p := by
  have h01 : (1 : ℝ) ≤ |y 1 - y 0| := by simpa using hy 0 1 (by omega) (by omega)
  have h12 : (1 : ℝ) ≤ |y 2 - y 1| := by simpa using hy 1 2 (by omega) (by omega)
  have h02 : (1 / 2 : ℝ) ≤ |y 2 - y 0| := by simpa using hy 0 2 (by omega) (by omega)
  rcases le_total (y 0) (y 1) with h01' | h10' <;>
    rcases le_total (y 1) (y 2) with h12' | h21' <;>
    rcases le_total (y 0) (y 2) with h02' | h20'
  · rw [abs_of_nonneg (by linarith)] at h01 h12
    exact ⟨0, by omega, 2, by omega, by linarith⟩
  · rw [abs_of_nonneg (by linarith)] at h01 h12
    exact ⟨0, by omega, 2, by omega, by linarith⟩
  · rw [abs_of_nonneg (by linarith)] at h02
    rw [abs_of_nonpos (by linarith)] at h12
    exact ⟨0, by omega, 1, by omega, by linarith⟩
  · rw [abs_of_nonneg (by linarith)] at h01
    rw [abs_of_nonpos (by linarith)] at h02
    exact ⟨2, by omega, 1, by omega, by linarith⟩
  · rw [abs_of_nonpos (by linarith)] at h01
    rw [abs_of_nonneg (by linarith)] at h02
    exact ⟨1, by omega, 2, by omega, by linarith⟩
  · rw [abs_of_nonneg (by linarith)] at h12
    rw [abs_of_nonpos (by linarith)] at h02
    exact ⟨1, by omega, 0, by omega, by linarith⟩
  · rw [abs_of_nonpos (by linarith)] at h01 h12
    exact ⟨2, by omega, 0, by omega, by linarith⟩
  · rw [abs_of_nonpos (by linarith)] at h01 h12
    exact ⟨2, by omega, 0, by omega, by linarith⟩

private lemma span_six_mid {y : ℕ → ℝ} (hy : WellSep 8 y)
    (hmin : ∀ i < 8, y 3 ≤ y i) (hmax : ∀ i < 8, y i ≤ y 4) :
    (11 / 5 : ℝ) ≤ y 4 - y 3 := by
  obtain ⟨mL, hmL, ML, hML, hmL_le, hML_ge⟩ := exists_min_max_range (by omega : 0 < 3) y
  have hyL : WellSep 3 y := fun i j hij hj => hy i j hij (by omega)
  obtain ⟨pL, hpL, qL, hqL, hspanL⟩ := span_three hyL
  have hL : (3 / 2 : ℝ) ≤ y ML - y mL := by
    have := hmL_le pL hpL; have := hML_ge qL hqL; linarith
  obtain ⟨mR, hmR, MR, hMR, hmR_le, hMR_ge⟩ :=
    exists_min_max_range (by omega : 0 < 3) (fun i => y (5 + i))
  obtain ⟨pR, hpR, qR, hqR, hspanR⟩ := span_three (hy.shift (a := 5) (M := 3) (by omega))
  have hR : (3 / 2 : ℝ) ≤ y (5 + MR) - y (5 + mR) := by
    have := hmR_le pR hpR; have := hMR_ge qR hqR; linarith
  have hML_ne_mL : ML ≠ mL := by
    intro h; rw [h] at hL; linarith
  by_cases hmL0 : mL = 0
  · have hML_pos : 1 ≤ ML := by omega
    rcases le_total (y ML) (y (5 + MR)) with hcmp | hcmp
    · have h1 : (1 / (3 : ℕ) : ℝ) ≤ y mL - y 3 :=
        hy.sub_ge_of_le (by omega) (by omega) (by omega) (hmin mL (by omega))
          (d := 3) (Or.inr ⟨by omega, by omega⟩)
      have h2 : (1 / (7 : ℕ) : ℝ) ≤ y (5 + MR) - y ML :=
        hy.sub_ge_of_le (by omega) (by omega) (by omega) hcmp
          (d := 7) (Or.inl ⟨by omega, by omega⟩)
      have h3 : (1 / (3 : ℕ) : ℝ) ≤ y 4 - y (5 + MR) :=
        hy.sub_ge_of_le (by omega) (by omega) (by omega) (hmax (5 + MR) (by omega))
          (d := 3) (Or.inr ⟨by omega, by omega⟩)
      norm_num at h1 h2 h3
      linarith
    · have h1 : (1 / (4 : ℕ) : ℝ) ≤ y (5 + mR) - y 3 :=
        hy.sub_ge_of_le (by omega) (by omega) (by omega) (hmin (5 + mR) (by omega))
          (d := 4) (Or.inl ⟨by omega, by omega⟩)
      have h2 : (1 / (6 : ℕ) : ℝ) ≤ y ML - y (5 + MR) :=
        hy.sub_ge_of_le (by omega) (by omega) (by omega) hcmp
          (d := 6) (Or.inr ⟨by omega, by omega⟩)
      have h3 : (1 / (3 : ℕ) : ℝ) ≤ y 4 - y ML :=
        hy.sub_ge_of_le (by omega) (by omega) (by omega) (hmax ML (by omega))
          (d := 3) (Or.inl ⟨by omega, by omega⟩)
      norm_num at h1 h2 h3
      linarith
  · have h1 : (1 / (2 : ℕ) : ℝ) ≤ y mL - y 3 :=
      hy.sub_ge_of_le (by omega) (by omega) (by omega) (hmin mL (by omega))
        (d := 2) (Or.inr ⟨by omega, by omega⟩)
    have h2 : (1 / (4 : ℕ) : ℝ) ≤ y 4 - y ML :=
      hy.sub_ge_of_le (by omega) (by omega) (by omega) (hmax ML (by omega))
        (d := 4) (Or.inl ⟨by omega, by omega⟩)
    norm_num at h1 h2
    linarith

/-- Core Chung–Graham finite block lower bound: every well-separated sequence of length `F_n`
(`n ≥ 3`) spans at least `Ustar n`. -/
private lemma finite_block_span :
    ∀ n : ℕ, 3 ≤ n → ∀ y : ℕ → ℝ, WellSep (Nat.fib n) y →
      ∃ p < Nat.fib n, ∃ q < Nat.fib n, Ustar n ≤ y q - y p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn y hy
    by_cases h3 : n = 3
    · subst h3
      have hU : Ustar 3 = 1 := by
        rw [Ustar_odd 1]; unfold cPartial; norm_num
      have h01 : (1 : ℝ) ≤ |y 1 - y 0| := by simpa using hy 0 1 (by omega) (by decide)
      rw [hU]
      rcases le_total (y 0) (y 1) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h01
        exact ⟨0, by decide, 1, by decide, h01⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h01
        exact ⟨1, by decide, 0, by decide, by linarith⟩
    by_cases h4 : n = 4
    · subst h4
      have hU : Ustar 4 = 3 / 2 := by
        rw [Ustar_even 1 (by omega)]; unfold cPartial; norm_num [Nat.fib]
      rw [hU]
      exact span_three (by simpa [show Nat.fib 4 = 3 by decide] using hy)
    have hn5 : 5 ≤ n := by omega
    have hFn_pos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
    have hFrec : Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
      have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this, Nat.fib_add_two]
      rw [show n - 2 + 1 = n - 1 by omega]
    have hFrec1 : Nat.fib (n - 1) = Nat.fib (n - 3) + Nat.fib (n - 2) := by
      have : n - 1 = (n - 3) + 2 := by omega
      conv_lhs => rw [this, Nat.fib_add_two]
      rw [show n - 3 + 1 = n - 2 by omega]
    have h_left_min :
        ∀ (z : ℕ → ℝ), WellSep (Nat.fib n) z →
          ∀ u < Nat.fib (n - 2), (∀ i < Nat.fib n, z u ≤ z i) →
            ∃ p < Nat.fib n, ∃ q < Nat.fib n, Ustar n ≤ z q - z p := by
      intro z hz u hu_lt humin
      have hB_le : (u + 1) + Nat.fib (n - 1) ≤ Nat.fib n := by omega
      have hFn1_pos : 0 < Nat.fib (n - 1) := Nat.fib_pos.mpr (by omega)
      obtain ⟨mB, hmB, MB, hMB, hmB_le, hMB_ge⟩ :=
        exists_min_max_range hFn1_pos (fun i => z (u + 1 + i))
      obtain ⟨pB, hpB, qB, hqB, hspanB⟩ :=
        ih (n - 1) (by omega) (by omega) (fun i => z (u + 1 + i)) (hz.shift hB_le)
      have hB_span : Ustar (n - 1) ≤ z (u + 1 + MB) - z (u + 1 + mB) := by
        have := hmB_le pB hpB; have := hMB_ge qB hqB; linarith
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨t, ht⟩
      · have hk3 : 3 ≤ k := by omega
        have hn_eq : n = 2 * (k - 1) + 2 := by omega
        have hstep : Ustar n = Ustar (n - 1) + 1 / (Nat.fib (n - 1) : ℝ) := by
          rw [hn_eq, show 2 * (k - 1) + 2 - 1 = 2 * (k - 1) + 1 by omega]
          exact Ustar_even_step (k - 1) (by omega)
        have hgap : 1 / (Nat.fib (n - 1) : ℝ) ≤ z (u + 1 + mB) - z u :=
          hz.sub_ge_of_le (by omega) (by omega) (by omega) (humin _ (by omega))
            (Or.inl ⟨by omega, by omega⟩)
        exact ⟨u, by omega, u + 1 + MB, by omega, by linarith⟩
      · have ht2 : 2 ≤ t := by omega
        have hstep : Ustar n = Ustar (n - 2) + 1 / (Nat.fib (n - 3) : ℝ) := by
          rw [ht, show 2 * t + 1 - 2 = 2 * t - 1 by omega, show 2 * t + 1 - 3 = 2 * t - 2 by omega]
          exact Ustar_odd_step t ht2
        have hstep1 : Ustar (n - 1) = Ustar (n - 2) + 1 / (Nat.fib (n - 2) : ℝ) := by
          rw [ht, show 2 * t + 1 - 1 = 2 * (t - 1) + 2 by omega,
              show 2 * t + 1 - 2 = 2 * (t - 1) + 1 by omega]
          exact Ustar_even_step (t - 1) (by omega)
        by_cases hmB_last : mB = Nat.fib (n - 1) - 1
        · have hFn2_pos : 0 < Nat.fib (n - 2) := Nat.fib_pos.mpr (by omega)
          have hFn3_pos : 0 < Nat.fib (n - 3) := Nat.fib_pos.mpr (by omega)
          have hB''_le : (u + Nat.fib (n - 3)) + Nat.fib (n - 2) ≤ Nat.fib n := by omega
          obtain ⟨m2, hm2, M2, hM2, hm2_le, hM2_ge⟩ :=
            exists_min_max_range hFn2_pos (fun i => z (u + Nat.fib (n - 3) + i))
          obtain ⟨p2, hp2, q2, hq2, hspan2⟩ :=
            ih (n - 2) (by omega) (by omega) (fun i => z (u + Nat.fib (n - 3) + i))
              (hz.shift hB''_le)
          have h2_span : Ustar (n - 2) ≤
              z (u + Nat.fib (n - 3) + M2) - z (u + Nat.fib (n - 3) + m2) := by
            have := hm2_le p2 hp2; have := hM2_ge q2 hq2; linarith
          by_cases hm2_zero : m2 = 0
          · have hgap : 1 / (Nat.fib (n - 3) : ℝ) ≤ z (u + Nat.fib (n - 3) + m2) - z u :=
              hz.sub_ge_of_le (by omega) (by omega) (by omega) (humin _ (by omega))
                (Or.inl ⟨by omega, by omega⟩)
            exact ⟨u, by omega, u + Nat.fib (n - 3) + M2, by omega, by linarith⟩
          · have hm2_in_B : u + Nat.fib (n - 3) + m2 = u + 1 + (Nat.fib (n - 3) + m2 - 1) := by
              omega
            have hle_B : z (u + 1 + mB) ≤ z (u + Nat.fib (n - 3) + m2) := by
              rw [hm2_in_B]
              exact hmB_le (Nat.fib (n - 3) + m2 - 1) (by omega)
            have hgap1 : 1 / (Nat.fib (n - 1) : ℝ) ≤ z (u + 1 + mB) - z u :=
              hz.sub_ge_of_le (by omega) (by omega) (by omega) (humin _ (by omega))
                (Or.inl ⟨by omega, by omega⟩)
            have hgap2 : 1 / ((Nat.fib (n - 2) - 1 : ℕ) : ℝ) ≤
                z (u + Nat.fib (n - 3) + m2) - z (u + 1 + mB) :=
              hz.sub_ge_of_le (by omega) (by omega) (by omega) hle_B
                (Or.inr ⟨by omega, by omega⟩)
            have hFn2_ge2 : 2 ≤ Nat.fib (n - 2) := by
              calc 2 = Nat.fib 3 := by decide
                _ ≤ Nat.fib (n - 2) := Nat.fib_mono (by omega)
            have hcast : ((Nat.fib (n - 2) - 1 : ℕ) : ℝ) = (Nat.fib (n - 2) : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [hcast] at hgap2
            have hineq := ineq_O1b t ht2
            have e1 : 2 * t - 2 = n - 3 := by omega
            have e2 : 2 * t - 1 = n - 2 := by omega
            have e3 : 2 * t = n - 1 := by omega
            rw [e1, e2, e3] at hineq
            exact ⟨u, by omega, u + Nat.fib (n - 3) + M2, by omega, by linarith⟩
        · have hgap : 1 / ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) ≤ z (u + 1 + mB) - z u :=
            hz.sub_ge_of_le (by omega) (by omega) (by omega) (humin _ (by omega))
              (Or.inl ⟨by omega, by omega⟩)
          have hFn1_ge2 : 2 ≤ Nat.fib (n - 1) := by
            calc 2 = Nat.fib 3 := by decide
              _ ≤ Nat.fib (n - 1) := Nat.fib_mono (by omega)
          have hcast : ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) = (Nat.fib (n - 1) : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast] at hgap
          have hineq := ineq_O1a t ht2
          have e1 : 2 * t - 2 = n - 3 := by omega
          have e2 : 2 * t - 1 = n - 2 := by omega
          have e3 : 2 * t = n - 1 := by omega
          rw [e1, e2, e3] at hineq
          exact ⟨u, by omega, u + 1 + MB, by omega, by linarith⟩
    obtain ⟨u, hu, v, hv, humin, hvmax⟩ := exists_min_max_range hFn_pos y
    by_cases hu_left : u < Nat.fib (n - 2)
    · exact h_left_min y hy u hu_left humin
    by_cases hu_right : Nat.fib (n - 1) ≤ u
    · obtain ⟨p, hp, q, hq, hspan⟩ := h_left_min (fun i => y (Nat.fib n - 1 - i)) hy.reflect
        (Nat.fib n - 1 - u) (by omega) (fun i hi => by
          have := humin (Nat.fib n - 1 - i) (by omega)
          rwa [show Nat.fib n - 1 - (Nat.fib n - 1 - u) = u by omega])
      exact ⟨Nat.fib n - 1 - p, by omega, Nat.fib n - 1 - q, by omega, hspan⟩
    by_cases hv_left : v < Nat.fib (n - 2)
    · obtain ⟨p, hp, q, hq, hspan⟩ := h_left_min (fun i => -y i) hy.neg v hv_left
        (fun i hi => neg_le_neg (hvmax i hi))
      exact ⟨q, hq, p, hp, by linarith⟩
    by_cases hv_right : Nat.fib (n - 1) ≤ v
    · obtain ⟨p, hp, q, hq, hspan⟩ :=
        h_left_min (fun i => -y (Nat.fib n - 1 - i)) hy.reflect.neg
          (Nat.fib n - 1 - v) (by omega) (fun i hi => by
            have := hvmax (Nat.fib n - 1 - i) (by omega)
            rw [show Nat.fib n - 1 - (Nat.fib n - 1 - v) = v by omega]
            exact neg_le_neg this)
      exact ⟨Nat.fib n - 1 - q, by omega, Nat.fib n - 1 - p, by omega, by linarith⟩
    by_cases h6 : n = 6
    · subst h6
      have hU : Ustar 6 = 11 / 5 := by
        rw [Ustar_even 2 (by omega)]; unfold cPartial; norm_num [Nat.fib]
      have hF6 : Nat.fib 6 = 8 := by decide
      have hF5 : Nat.fib 5 = 5 := by decide
      have hF4 : Nat.fib 4 = 3 := by decide
      rw [hF6] at hy hu hv humin hvmax ⊢
      rw [hF4] at hu_left hv_left; rw [hF5] at hu_right hv_right
      have huv_ne : u ≠ v := by
        intro heq
        have h01 : (1 : ℝ) ≤ |y 1 - y 0| := by simpa using hy 0 1 (by omega) (by omega)
        have : y 0 = y 1 := by
          have := humin 0 (by omega); have := humin 1 (by omega)
          have := hvmax 0 (by omega); have := hvmax 1 (by omega)
          rw [heq] at *
          linarith
        rw [this, sub_self, abs_zero] at h01; linarith
      rw [hU]
      have huv_cases : (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by omega
      rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨3, by omega, 4, by omega, span_six_mid hy humin hvmax⟩
      · have hmid := span_six_mid hy.reflect
          (fun i hi => by simpa [show 7 - 3 = 4 by omega] using humin (7 - i) (by omega))
          (fun i hi => by simpa [show 7 - 4 = 3 by omega] using hvmax (7 - i) (by omega))
        exact ⟨4, by omega, 3, by omega, by simpa using hmid⟩
    have hFn2_pos : 0 < Nat.fib (n - 2) := Nat.fib_pos.mpr (by omega)
    obtain ⟨mL, hmL, ML, hML, hmL_le, hML_ge⟩ := exists_min_max_range hFn2_pos y
    have hyL : WellSep (Nat.fib (n - 2)) y := fun i j hij hj => hy i j hij (by omega)
    obtain ⟨pL, hpL, qL, hqL, hspanL⟩ := ih (n - 2) (by omega) (by omega) y hyL
    have hL : Ustar (n - 2) ≤ y ML - y mL := by
      have := hmL_le pL hpL; have := hML_ge qL hqL; linarith
    obtain ⟨mR, hmR, MR, hMR, hmR_le, hMR_ge⟩ :=
      exists_min_max_range hFn2_pos (fun i => y (Nat.fib (n - 1) + i))
    obtain ⟨pR, hpR, qR, hqR, hspanR⟩ :=
      ih (n - 2) (by omega) (by omega) (fun i => y (Nat.fib (n - 1) + i))
        (hy.shift (a := Nat.fib (n - 1)) (M := Nat.fib (n - 2)) (by omega))
    have hR : Ustar (n - 2) ≤ y (Nat.fib (n - 1) + MR) - y (Nat.fib (n - 1) + mR) := by
      have := hmR_le pR hpR; have := hMR_ge qR hqR; linarith
    have hcombine :
        Ustar (n - 2) + 2 / ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) +
          1 / ((Nat.fib n - 1 : ℕ) : ℝ) ≤ y v - y u := by
      have htwo : 2 / ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) =
          1 / ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) + 1 / ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) := by ring
      rcases le_total (y ML) (y (Nat.fib (n - 1) + MR)) with hcmp | hcmp
      · have h1 : 1 / ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) ≤ y mL - y u :=
          hy.sub_ge_of_le (by omega) (by omega) (by omega) (humin mL (by omega))
            (Or.inr ⟨by omega, by omega⟩)
        have h2 : 1 / ((Nat.fib n - 1 : ℕ) : ℝ) ≤ y (Nat.fib (n - 1) + MR) - y ML :=
          hy.sub_ge_of_le (by omega) (by omega) (by omega) hcmp
            (Or.inl ⟨by omega, by omega⟩)
        have h3 : 1 / ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) ≤ y v - y (Nat.fib (n - 1) + MR) :=
          hy.sub_ge_of_le (by omega) (by omega) (by omega) (hvmax _ (by omega))
            (Or.inr ⟨by omega, by omega⟩)
        linarith
      · have h1 : 1 / ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) ≤ y (Nat.fib (n - 1) + mR) - y u :=
          hy.sub_ge_of_le (by omega) (by omega) (by omega) (humin _ (by omega))
            (Or.inl ⟨by omega, by omega⟩)
        have h2 : 1 / ((Nat.fib n - 1 : ℕ) : ℝ) ≤ y ML - y (Nat.fib (n - 1) + MR) :=
          hy.sub_ge_of_le (by omega) (by omega) (by omega) hcmp
            (Or.inr ⟨by omega, by omega⟩)
        have h3 : 1 / ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) ≤ y v - y ML :=
          hy.sub_ge_of_le (by omega) (by omega) (by omega) (hvmax ML (by omega))
            (Or.inl ⟨by omega, by omega⟩)
        linarith
    have hFn1_ge2 : 2 ≤ Nat.fib (n - 1) := by
      calc 2 = Nat.fib 3 := by decide
        _ ≤ Nat.fib (n - 1) := Nat.fib_mono (by omega)
    have hFn_ge2 : 2 ≤ Nat.fib n := by
      calc 2 = Nat.fib 3 := by decide
        _ ≤ Nat.fib n := Nat.fib_mono (by omega)
    have hc1 : ((Nat.fib (n - 1) - 1 : ℕ) : ℝ) = (Nat.fib (n - 1) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hc2 : ((Nat.fib n - 1 : ℕ) : ℝ) = (Nat.fib n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hc1, hc2] at hcombine
    refine ⟨u, hu, v, hv, ?_⟩
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨t, ht⟩
    · have hk4 : 4 ≤ k := by omega
      set t' : ℕ := k - 1
      have ht'3 : 3 ≤ t' := by omega
      have hn_eq : n = 2 * t' + 2 := by omega
      have hstep : Ustar n = Ustar (n - 2) +
          1 / (Nat.fib (2 * t' - 2) : ℝ) - 1 / (Nat.fib (2 * t' - 1) : ℝ) +
          1 / (Nat.fib (2 * t' + 1) : ℝ) := by
        rw [hn_eq, show 2 * t' + 2 - 2 = 2 * t' by omega]
        exact Ustar_even_two_step t' (by omega)
      have hineq := ineq_E4 t' ht'3
      have e1 : 2 * t' + 1 = n - 1 := by omega
      have e2 : 2 * t' + 2 = n := by omega
      rw [e2, e1] at hineq
      rw [e1] at hstep
      linarith
    · have ht2 : 2 ≤ t := by omega
      have hstep : Ustar n = Ustar (n - 2) + 1 / (Nat.fib (2 * t - 2) : ℝ) := by
        rw [ht, show 2 * t + 1 - 2 = 2 * t - 1 by omega]
        exact Ustar_odd_step t ht2
      have hineq := ineq_O4 t ht2
      have e0 : 2 * t - 2 = n - 3 := by omega
      have e1 : 2 * t = n - 1 := by omega
      have e2 : 2 * t + 1 = n := by omega
      rw [e2, e0, e1] at hineq
      rw [e0] at hstep
      linarith

/-- Helper: for any `x : ℕ → [0, 1]` and `n : ℕ+`, the terms `n * |x (m + n) - x m|` lie in `[0, n]`. -/
private lemma term_mem_Icc {x : ℕ → ℝ} (hx : ∀ m, x m ∈ Set.Icc (0 : ℝ) 1) (n : ℕ+) (m : ℕ) :
    0 ≤ ((n : ℕ) : ℝ) * |x (m + (n : ℕ)) - x m| ∧
    ((n : ℕ) : ℝ) * |x (m + (n : ℕ)) - x m| ≤ ((n : ℕ) : ℝ) := by
  have h1 := hx (m + (n : ℕ))
  have h2 := hx m
  have habs : |x (m + (n : ℕ)) - x m| ≤ 1 :=
    abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  refine ⟨by positivity, ?_⟩
  calc ((n : ℕ) : ℝ) * |x (m + (n : ℕ)) - x m| ≤ ((n : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = ((n : ℕ) : ℝ) := mul_one _

/--
This was proved by Chung and Graham \cite{ChGr84}, who in fact prove that
$$\inf_n \liminf_{m\to \infty} n \lvert x_{m+n}-x_m\rvert\leq \frac{1}{c}\approx 0.3944$$
where
$$c=1+\sum_{k\geq 1}\frac{1}{F_{2k}}=2.5353705\cdots$$
and $F_m$ is the $m$th Fibonacci number.
-/
theorem erdos_480.variants.chung_graham :
    let c : ℝ := 1 + ∑' (k : ℕ+), (1 : ℝ) / (2*k : ℕ).fib
    ∀ (x : ℕ → ℝ), (∀ n, x n ∈ Set.Icc 0 1) →
    ⨅ (n : ℕ+), atTop.liminf (fun m => (n : ℕ) * |x (m + (n : ℕ)) - x m|) ≤ 1 / c := by
  intro c x hx
  change ⨅ (n : ℕ+), atTop.liminf (fun m => (n : ℕ) * |x (m + (n : ℕ)) - x m|) ≤ 1 / cConst
  set g : ℕ+ → ℝ := fun n => atTop.liminf (fun m => ((n : ℕ) : ℝ) * |x (m + (n : ℕ)) - x m|)
  have hg_nonneg : ∀ n : ℕ+, 0 ≤ g n := by
    intro n
    exact Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_le atTop (fun m => (term_mem_Icc hx n m).2))
      (Eventually.of_forall (fun m => (term_mem_Icc hx n m).1))
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hg_nonneg n⟩
  set I : ℝ := ⨅ (n : ℕ+), g n
  by_contra hle
  have hlt : 1 / cConst < I := lt_of_not_ge hle
  set α : ℝ := (1 / cConst + I) / 2 with hα_def
  have hα_gt : 1 / cConst < α := by linarith [hα_def]
  have hα_lt : α < I := by linarith [hα_def]
  have hα_pos : 0 < α := lt_trans (one_div_pos.mpr cConst_pos) hα_gt
  have hinv_lt : 1 / α < cConst := by
    rw [div_lt_iff₀ hα_pos]
    have h1 := (div_lt_iff₀ cConst_pos).mp hα_gt
    linarith
  have hev_c := (tendsto_order.mp tendsto_cPartial).1 (1 / α) hinv_lt
  obtain ⟨t, ht⟩ := hev_c.exists
  set N : ℕ := Nat.fib (2 * t + 3)
  have hM_exists : ∀ d : ℕ, 1 ≤ d → d < N →
      ∃ M : ℕ, ∀ m ≥ M, α < (d : ℝ) * |x (m + d) - x m| := by
    intro d hd1 hdN
    let dp : ℕ+ := ⟨d, hd1⟩
    have hgd : α < g dp := lt_of_lt_of_le hα_lt (ciInf_le hbdd dp)
    have hbu : IsBoundedUnder (· ≥ ·) atTop
        (fun m => ((dp : ℕ) : ℝ) * |x (m + (dp : ℕ)) - x m|) :=
      Filter.isBoundedUnder_of ⟨0, fun m => (term_mem_Icc hx dp m).1⟩
    have hev := Filter.eventually_lt_of_lt_liminf hgd hbu
    exact Filter.eventually_atTop.mp hev
  choose Mfun hMfun using fun (d : ℕ) (h : 1 ≤ d ∧ d < N) => hM_exists d h.1 h.2
  let S := Finset.Ico 1 N
  set M₀ : ℕ := S.sup (fun d => if h : 1 ≤ d ∧ d < N then Mfun d h else 0)
  have hsep : WellSep N (fun i => x (M₀ + i) / α) := by
    intro i j hij hjN
    have hd : 1 ≤ j - i ∧ j - i < N := ⟨by omega, by omega⟩
    have hmem : j - i ∈ S := Finset.mem_Ico.mpr hd
    have hleM : Mfun (j - i) hd ≤ M₀ := by
      have := Finset.le_sup (f := fun d => if h : 1 ≤ d ∧ d < N then Mfun d h else 0) hmem
      simpa [hd] using this
    have hgap := hMfun (j - i) hd (M₀ + i) (by omega)
    rw [show M₀ + i + (j - i) = M₀ + j by omega] at hgap
    have hd_pos : (0 : ℝ) < ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - i)
    rw [← sub_div, abs_div, abs_of_pos hα_pos, le_div_iff₀ hα_pos, div_mul_eq_mul_div,
        div_le_iff₀ hd_pos, one_mul]
    linarith
  obtain ⟨p, hp, q, hq, hspan⟩ := finite_block_span (2 * t + 3) (by omega)
    (fun i => x (M₀ + i) / α) hsep
  have hU : Ustar (2 * t + 3) = cPartial t := by
    have : 2 * t + 3 = 2 * (t + 1) + 1 := by omega
    rw [this, Ustar_odd (t + 1)]
    simp
  rw [hU] at hspan
  have hxq := hx (M₀ + q)
  have hxp := hx (M₀ + p)
  have hdiff : x (M₀ + q) / α - x (M₀ + p) / α ≤ 1 / α := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [hxq.2, hxp.1]) hα_pos.le
  linarith

/-! ### Section 3: Chung–Graham Expansion and Sharpness (`chung_graham_best_possible`) -/

private def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def psi : ℝ := (1 - Real.sqrt 5) / 2
private noncomputable def rGold : ℝ := psi ^ 2

private lemma sq_sqrt_five : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma sqrt_five_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [sq_sqrt_five]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  have h : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [sq_sqrt_five]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have hs := sq_sqrt_five
  nlinarith

private lemma psi_sq : psi ^ 2 = psi + 1 := by
  unfold psi
  have hs := sq_sqrt_five
  nlinarith

private lemma phi_mul_psi : phi * psi = -1 := by
  unfold phi psi
  have hs := sq_sqrt_five
  nlinarith

private lemma rGold_eq : rGold = (3 - Real.sqrt 5) / 2 := by
  unfold rGold psi
  have hs := sq_sqrt_five
  nlinarith

private lemma phi_sq_mul_rGold : phi ^ 2 * rGold = 1 := by
  unfold rGold
  calc phi ^ 2 * psi ^ 2 = (phi * psi) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [phi_mul_psi]
    _ = 1 := by ring

private lemma rGold_pos : (0 : ℝ) < rGold := by
  rw [rGold_eq]; linarith [sqrt_five_lt_three]

private lemma rGold_lt_half : rGold < 1 / 2 := by
  rw [rGold_eq]; linarith [sqrt_five_gt_two]

private lemma rGold_add_div_one_sub : rGold + rGold / (1 - rGold) = 1 := by
  have h1 : 1 - rGold ≠ 0 := by linarith [rGold_lt_half]
  field_simp [h1]
  rw [rGold_eq]
  have hs := sq_sqrt_five
  nlinarith

private lemma lucas_fib_binet : ∀ n : ℕ,
    2 * phi ^ n = (lucas n : ℝ) + (Nat.fib n : ℝ) * Real.sqrt 5 ∧
    2 * psi ^ n = (lucas n : ℝ) - (Nat.fib n : ℝ) * Real.sqrt 5 ∧
    2 * phi ^ (n + 1) = (lucas (n + 1) : ℝ) + (Nat.fib (n + 1) : ℝ) * Real.sqrt 5 ∧
    2 * psi ^ (n + 1) = (lucas (n + 1) : ℝ) - (Nat.fib (n + 1) : ℝ) * Real.sqrt 5
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lucas, Nat.fib, phi, psi] <;> ring
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := lucas_fib_binet n
    refine ⟨h3, h4, ?_, ?_⟩
    · have hrec : 2 * phi ^ (n + 2) = 2 * phi ^ n + 2 * phi ^ (n + 1) := by
        calc 2 * phi ^ (n + 2) = 2 * phi ^ n * phi ^ 2 := by ring
          _ = 2 * phi ^ n * (phi + 1) := by rw [phi_sq]
          _ = 2 * phi ^ n + 2 * phi ^ (n + 1) := by ring
      rw [hrec, h1, h3, lucas, Nat.fib_add_two]
      push_cast
      ring
    · have hrec : 2 * psi ^ (n + 2) = 2 * psi ^ n + 2 * psi ^ (n + 1) := by
        calc 2 * psi ^ (n + 2) = 2 * psi ^ n * psi ^ 2 := by ring
          _ = 2 * psi ^ n * (psi + 1) := by rw [psi_sq]
          _ = 2 * psi ^ n + 2 * psi ^ (n + 1) := by ring
      rw [hrec, h2, h4, lucas, Nat.fib_add_two]
      push_cast
      ring

private lemma lucas_add_fib_even_pair : ∀ n : ℕ,
    lucas n + Nat.fib n = 2 * Nat.fib (n + 1) ∧
    lucas (n + 1) + Nat.fib (n + 1) = 2 * Nat.fib (n + 2)
  | 0 => by decide
  | n + 1 => by
    obtain ⟨h1, h2⟩ := lucas_add_fib_even_pair n
    refine ⟨h2, ?_⟩
    change lucas (n + 2) + Nat.fib (n + 2) = 2 * Nat.fib (n + 3)
    have hf : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have hl : lucas (n + 2) = lucas n + lucas (n + 1) := rfl
    have hf2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    omega

private lemma lucas_fib_step2_pair : ∀ n : ℕ,
    (lucas n + 3 * Nat.fib n = 2 * Nat.fib (n + 2) ∧
     3 * lucas n + 5 * Nat.fib n = 2 * lucas (n + 2)) ∧
    (lucas (n + 1) + 3 * Nat.fib (n + 1) = 2 * Nat.fib (n + 3) ∧
     3 * lucas (n + 1) + 5 * Nat.fib (n + 1) = 2 * lucas (n + 3))
  | 0 => by decide
  | n + 1 => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := lucas_fib_step2_pair n
    refine ⟨⟨h3, h4⟩, ?_, ?_⟩
    · change lucas (n + 2) + 3 * Nat.fib (n + 2) = 2 * Nat.fib (n + 4)
      have hl : lucas (n + 2) = lucas n + lucas (n + 1) := rfl
      have hf : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have hf4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
      omega
    · change 3 * lucas (n + 2) + 5 * Nat.fib (n + 2) = 2 * lucas (n + 4)
      have hl : lucas (n + 2) = lucas n + lucas (n + 1) := rfl
      have hf : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have hl4 : lucas (n + 4) = lucas (n + 2) + lucas (n + 3) := rfl
      omega

private lemma sq_ne_five_mul_sq_nat : ∀ q p : ℕ, 0 < q → p ^ 2 ≠ 5 * q ^ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hq h
    have h5p : 5 ∣ p :=
      (by decide : Nat.Prime 5).dvd_of_dvd_pow (⟨q ^ 2, h⟩ : 5 ∣ p ^ 2)
    obtain ⟨p', rfl⟩ := h5p
    have hq2 : q ^ 2 = 5 * p' ^ 2 := by nlinarith
    have h5q : 5 ∣ q :=
      (by decide : Nat.Prime 5).dvd_of_dvd_pow (⟨p' ^ 2, hq2⟩ : 5 ∣ q ^ 2)
    obtain ⟨q', rfl⟩ := h5q
    have hp'2 : p' ^ 2 = 5 * q' ^ 2 := by nlinarith
    exact ih q' (by omega) p' (by omega) hp'2

private lemma pell_five_four : ∀ q p : ℕ, p ^ 2 = 5 * q ^ 2 + 4 →
    ∃ m : ℕ, q = Nat.fib (2 * m) ∧ p = lucas (2 * m) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hpq
    by_cases hq0 : q = 0
    · subst hq0
      have hp2 : p = 2 := by nlinarith
      exact ⟨0, rfl, hp2⟩
    have hqpos : 1 ≤ q := by omega
    have hmod : p % 2 = q % 2 := by
      have h2 : (p * p) % 2 = (5 * (q * q) + 4) % 2 := by
        simpa only [sq] using congrArg (· % 2) hpq
      have hp2 : (p * p) % 2 = p % 2 := by
        rw [Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h]
      have hqq : (q * q) % 2 = q % 2 := by
        rw [Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]
      have hq2 : (5 * (q * q) + 4) % 2 = q % 2 := by
        rw [Nat.add_mod, Nat.mul_mod, hqq]
        omega
      omega
    have hle1 : p ≤ 3 * q := by nlinarith
    have hle2 : 5 * q ≤ 3 * p := by nlinarith
    have hlt_qp : q < p := by nlinarith
    set q' : ℕ := (3 * q - p) / 2
    set p' : ℕ := (3 * p - 5 * q) / 2
    have h2q' : 2 * q' = 3 * q - p := by omega
    have h2p' : 2 * p' = 3 * p - 5 * q := by omega
    have hq'_lt : q' < q := by omega
    have hp'q' : p' ^ 2 = 5 * q' ^ 2 + 4 := by
      zify [hle1, hle2] at h2q' h2p' hpq ⊢
      nlinarith
    obtain ⟨m, hq'm, hp'm⟩ := ih q' hq'_lt p' hp'q'
    have hrec_q : 2 * q = p' + 3 * q' := by omega
    have hrec_p : 2 * p = 3 * p' + 5 * q' := by omega
    obtain ⟨hstep_f, hstep_l⟩ := (lucas_fib_step2_pair (2 * m)).1
    refine ⟨m + 1, ?_, ?_⟩
    · rw [hq'm, hp'm] at hrec_q
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this]; omega
    · rw [hq'm, hp'm] at hrec_p
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this]; omega

/-- Chung–Graham validity predicate for a digit sequence `d : ℕ → ℕ`:
every digit is `≤ 2`, and between any two `2`s there is a `0`. -/
private def CGValid (d : ℕ → ℕ) : Prop :=
  (∀ i, d i ≤ 2) ∧ ∀ i j, i < j → d i = 2 → d j = 2 → ∃ l, i < l ∧ l < j ∧ d l = 0

/-- Greedy top-down Chung–Graham expansion into even-indexed Fibonacci numbers `F_{2i+2}`. -/
private def cgExpandAux : ℕ → Bool → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | m + 1, true, n, i =>
    let f := Nat.fib (2 * m + 2)
    if n < f then
      if i = m then 0 else cgExpandAux m false n i
    else
      if i = m then 1 else cgExpandAux m true (n - f) i
  | m + 1, false, n, i =>
    let f := Nat.fib (2 * m + 2)
    if n < f then
      if i = m then 0 else cgExpandAux m false n i
    else if n < 2 * f then
      if i = m then 1 else cgExpandAux m false (n - f) i
    else
      if i = m then 2 else cgExpandAux m true (n - 2 * f) i

private lemma cgExpandAux_spec :
    ∀ (M : ℕ) (seen2 : Bool) (n : ℕ),
      (if seen2 then n < Nat.fib (2 * M + 1) else n < Nat.fib (2 * M + 2)) →
      let d := cgExpandAux M seen2 n
      (∀ i ≥ M, d i = 0) ∧
      CGValid d ∧
      (seen2 = true → ∀ j < M, d j = 2 → ∃ l, j < l ∧ l < M ∧ d l = 0) ∧
      ∑ i ∈ Finset.range M, d i * Nat.fib (2 * i + 2) = n := by
  intro M
  induction M with
  | zero =>
    intro seen2 n hn
    have hn0 : n = 0 := by
      cases seen2 <;> simp [Nat.fib] at hn <;> omega
    refine ⟨fun _ _ => rfl, ⟨fun _ => by simp [cgExpandAux], fun _ _ _ h => by simp [cgExpandAux] at h⟩,
      fun _ _ hj => by omega, ?_⟩
    simp [hn0]
  | succ m ih =>
    intro seen2 n hn
    set f : ℕ := Nat.fib (2 * m + 2)
    have hf_rec1 : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 1) + f := by
      have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [this, Nat.fib_add_two]
    have hf_rec2 : Nat.fib (2 * (m + 1) + 2) = 2 * f + Nat.fib (2 * m + 1) := by
      have : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
      rw [this, Nat.fib_add_two, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, hf_rec1]
      omega
    cases seen2 with
    | true =>
      simp only [↓reduceIte] at hn
      by_cases hlt : n < f
      · have hsub := ih false n (by simpa [f] using hlt)
        obtain ⟨hsupp, ⟨hle2, hvalid⟩, _, hsum⟩ := hsub
        dsimp only
        have hd_eq : ∀ i, cgExpandAux (m + 1) true n i =
            if i = m then 0 else cgExpandAux m false n i := by
          intro i; simp [cgExpandAux, f, hlt]
        refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
        · intro i hi
          rw [hd_eq]; by_cases him : i = m
          · simp [him]
          · simp [him, hsupp i (by omega)]
        · intro i
          rw [hd_eq]; by_cases him : i = m
          · simp [him]
          · simp [him, hle2 i]
        · intro i j hij hi hj
          rw [hd_eq] at hi hj
          have him : i ≠ m := by intro heq; simp [heq] at hi
          have hjm : j ≠ m := by intro heq; simp [heq] at hj
          simp [him] at hi; simp [hjm] at hj
          obtain ⟨l, h1, h2, hl0⟩ := hvalid i j hij hi hj
          refine ⟨l, h1, h2, ?_⟩
          rw [hd_eq]; by_cases hlm : l = m
          · simp [hlm]
          · simp [hlm, hl0]
        · intro _ j hj hj2
          rw [hd_eq] at hj2
          have hjm : j ≠ m := by intro heq; simp [heq] at hj2
          exact ⟨m, by omega, by omega, by simp [hd_eq]⟩
        · rw [Finset.sum_range_succ, hd_eq m]
          simp only [↓reduceIte, zero_mul, add_zero]
          have : ∑ i ∈ Finset.range m, cgExpandAux (m + 1) true n i * Nat.fib (2 * i + 2) =
              ∑ i ∈ Finset.range m, cgExpandAux m false n i * Nat.fib (2 * i + 2) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
            simp [hd_eq, him]
          rw [this, hsum]
      · have hsub := ih true (n - f) (by simp only [↓reduceIte]; omega)
        obtain ⟨hsupp, ⟨hle2, hvalid⟩, htop, hsum⟩ := hsub
        dsimp only
        have hd_eq : ∀ i, cgExpandAux (m + 1) true n i =
            if i = m then 1 else cgExpandAux m true (n - f) i := by
          intro i; simp [cgExpandAux, f, hlt]
        refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
        · intro i hi
          rw [hd_eq]; by_cases him : i = m
          · omega
          · simp [him, hsupp i (by omega)]
        · intro i
          rw [hd_eq]; by_cases him : i = m
          · simp [him]
          · simp [him, hle2 i]
        · intro i j hij hi hj
          rw [hd_eq] at hi hj
          have him : i ≠ m := by intro heq; simp [heq] at hi
          have hjm : j ≠ m := by intro heq; simp [heq] at hj
          simp [him] at hi; simp [hjm] at hj
          obtain ⟨l, h1, h2, hl0⟩ := hvalid i j hij hi hj
          have hlm : l ≠ m := by
            have hj_lt : j < m := by
              by_contra hge; exact (by omega : 0 ≠ 2) (hsupp j (by omega) ▸ hj)
            omega
          exact ⟨l, h1, h2, by simp [hd_eq, hlm, hl0]⟩
        · intro _ j hj hj2
          rw [hd_eq] at hj2
          have hjm : j ≠ m := by intro heq; simp [heq] at hj2
          simp [hjm] at hj2
          obtain ⟨l, h1, h2, hl0⟩ := htop rfl j (by omega) hj2
          have hlm : l ≠ m := by omega
          exact ⟨l, h1, by omega, by simp [hd_eq, hlm, hl0]⟩
        · rw [Finset.sum_range_succ, hd_eq m]
          simp only [↓reduceIte, one_mul]
          have : ∑ i ∈ Finset.range m, cgExpandAux (m + 1) true n i * Nat.fib (2 * i + 2) =
              ∑ i ∈ Finset.range m, cgExpandAux m true (n - f) i * Nat.fib (2 * i + 2) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
            simp [hd_eq, him]
          rw [this, hsum]; change n - f + f = n; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hn
      by_cases hlt1 : n < f
      · have hsub := ih false n (by simpa [f] using hlt1)
        obtain ⟨hsupp, ⟨hle2, hvalid⟩, _, hsum⟩ := hsub
        dsimp only
        have hd_eq : ∀ i, cgExpandAux (m + 1) false n i =
            if i = m then 0 else cgExpandAux m false n i := by
          intro i; simp [cgExpandAux, f, hlt1]
        refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
        · intro i hi
          rw [hd_eq]; by_cases him : i = m
          · simp [him]
          · simp [him, hsupp i (by omega)]
        · intro i
          rw [hd_eq]; by_cases him : i = m
          · simp [him]
          · simp [him, hle2 i]
        · intro i j hij hi hj
          rw [hd_eq] at hi hj
          have him : i ≠ m := by intro heq; simp [heq] at hi
          have hjm : j ≠ m := by intro heq; simp [heq] at hj
          simp [him] at hi; simp [hjm] at hj
          obtain ⟨l, h1, h2, hl0⟩ := hvalid i j hij hi hj
          refine ⟨l, h1, h2, ?_⟩
          rw [hd_eq]; by_cases hlm : l = m
          · simp [hlm]
          · simp [hlm, hl0]
        · intro h; exact Bool.noConfusion h
        · rw [Finset.sum_range_succ, hd_eq m]
          simp only [↓reduceIte, zero_mul, add_zero]
          have : ∑ i ∈ Finset.range m, cgExpandAux (m + 1) false n i * Nat.fib (2 * i + 2) =
              ∑ i ∈ Finset.range m, cgExpandAux m false n i * Nat.fib (2 * i + 2) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
            simp [hd_eq, him]
          rw [this, hsum]
      · by_cases hlt2 : n < 2 * f
        · have hsub := ih false (n - f) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          obtain ⟨hsupp, ⟨hle2, hvalid⟩, _, hsum⟩ := hsub
          dsimp only
          have hd_eq : ∀ i, cgExpandAux (m + 1) false n i =
              if i = m then 1 else cgExpandAux m false (n - f) i := by
            intro i; simp [cgExpandAux, f, hlt1, hlt2]
          refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
          · intro i hi
            rw [hd_eq]; by_cases him : i = m
            · omega
            · simp [him, hsupp i (by omega)]
          · intro i
            rw [hd_eq]; by_cases him : i = m
            · simp [him]
            · simp [him, hle2 i]
          · intro i j hij hi hj
            rw [hd_eq] at hi hj
            have him : i ≠ m := by intro heq; simp [heq] at hi
            have hjm : j ≠ m := by intro heq; simp [heq] at hj
            simp [him] at hi; simp [hjm] at hj
            obtain ⟨l, h1, h2, hl0⟩ := hvalid i j hij hi hj
            have hlm : l ≠ m := by
              have hj_lt : j < m := by
                by_contra hge; exact (by omega : 0 ≠ 2) (hsupp j (by omega) ▸ hj)
              omega
            exact ⟨l, h1, h2, by simp [hd_eq, hlm, hl0]⟩
          · intro h; exact Bool.noConfusion h
          · rw [Finset.sum_range_succ, hd_eq m]
            simp only [↓reduceIte, one_mul]
            have : ∑ i ∈ Finset.range m, cgExpandAux (m + 1) false n i * Nat.fib (2 * i + 2) =
                ∑ i ∈ Finset.range m, cgExpandAux m false (n - f) i * Nat.fib (2 * i + 2) := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
              simp [hd_eq, him]
            rw [this, hsum]; change n - f + f = n; omega
        · have hsub := ih true (n - 2 * f) (by simp only [↓reduceIte]; omega)
          obtain ⟨hsupp, ⟨hle2, hvalid⟩, htop, hsum⟩ := hsub
          dsimp only
          have hd_eq : ∀ i, cgExpandAux (m + 1) false n i =
              if i = m then 2 else cgExpandAux m true (n - 2 * f) i := by
            intro i; simp [cgExpandAux, f, hlt1, hlt2]
          refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
          · intro i hi
            rw [hd_eq]; by_cases him : i = m
            · omega
            · simp [him, hsupp i (by omega)]
          · intro i
            rw [hd_eq]; by_cases him : i = m
            · simp [him]
            · simp [him, hle2 i]
          · intro i j hij hi hj
            rw [hd_eq] at hi hj
            by_cases hjm : j = m
            · subst hjm
              have him : i ≠ j := by omega
              simp [him] at hi
              obtain ⟨l, h1, h2, hl0⟩ := htop rfl i hij hi
              have hlj : l ≠ j := by omega
              exact ⟨l, h1, h2, by simp [hd_eq, hlj, hl0]⟩
            · simp [hjm] at hj
              have hj_lt : j < m := by
                by_contra hge; exact (by omega : 0 ≠ 2) (hsupp j (by omega) ▸ hj)
              have him : i ≠ m := by omega
              simp [him] at hi
              obtain ⟨l, h1, h2, hl0⟩ := hvalid i j hij hi hj
              have hlm : l ≠ m := by omega
              exact ⟨l, h1, h2, by simp [hd_eq, hlm, hl0]⟩
          · intro h; exact Bool.noConfusion h
          · rw [Finset.sum_range_succ, hd_eq m]
            simp only [↓reduceIte]
            have : ∑ i ∈ Finset.range m, cgExpandAux (m + 1) false n i * Nat.fib (2 * i + 2) =
                ∑ i ∈ Finset.range m, cgExpandAux m true (n - 2 * f) i * Nat.fib (2 * i + 2) := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
              simp [hd_eq, him]
            rw [this, hsum]; change n - 2 * f + 2 * f = n; omega

private lemma lt_fib_two_mul_add_two (n : ℕ) : n < Nat.fib (2 * n + 2) := by
  calc n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ Nat.fib (2 * (n + 1)) := fib_two_mul_ge_pow n
    _ = Nat.fib (2 * n + 2) := by ring_nf

private def cgDigit (n : ℕ) : ℕ → ℕ := cgExpandAux n false n

private noncomputable def cgY (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (cgDigit n i : ℝ) / (Nat.fib (2 * i + 2) : ℝ)

private lemma cgDigit_supp (n i : ℕ) (hi : n ≤ i) : cgDigit n i = 0 :=
  (cgExpandAux_spec n false n (by simpa using lt_fib_two_mul_add_two n)).1 i hi

private lemma cgDigit_valid (n : ℕ) : CGValid (cgDigit n) :=
  (cgExpandAux_spec n false n (by simpa using lt_fib_two_mul_add_two n)).2.1

private lemma cgDigit_sum_eq (n N : ℕ) (hN : n ≤ N) :
    ∑ i ∈ Finset.range N, cgDigit n i * Nat.fib (2 * i + 2) = n := by
  have h0 : ∑ i ∈ Finset.range n, cgDigit n i * Nat.fib (2 * i + 2) = n :=
    (cgExpandAux_spec n false n (by simpa using lt_fib_two_mul_add_two n)).2.2.2
  have hsub : ∑ i ∈ Finset.range n, cgDigit n i * Nat.fib (2 * i + 2) =
      ∑ i ∈ Finset.range N, cgDigit n i * Nat.fib (2 * i + 2) :=
    Finset.sum_subset (Finset.range_mono hN) (fun i _ hi => by
      have : n ≤ i := by simpa [Finset.mem_range] using hi
      simp [cgDigit_supp n i this])
  rw [← hsub, h0]

private lemma cgY_eq_sum (n N : ℕ) (hN : n ≤ N) :
    cgY n = ∑ i ∈ Finset.range N, (cgDigit n i : ℝ) / (Nat.fib (2 * i + 2) : ℝ) := by
  unfold cgY
  refine Finset.sum_subset (Finset.range_mono hN) ?_
  intro i _ hi
  have : n ≤ i := by simpa [Finset.mem_range] using hi
  simp [cgDigit_supp n i this]

/-- Universal monotone upper bound for CG-valid digit sequences. -/
private lemma cg_weighted_sum_aux {d : ℕ → ℕ} (hd : CGValid d) {u : ℕ → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hu_anti : ∀ i, u (i + 1) ≤ u i) :
    ∀ len k : ℕ,
      ((∀ j, k ≤ j → j < k + len → d j = 2 → ∃ l, k ≤ l ∧ l < j ∧ d l = 0) →
        ∑ i ∈ Finset.Ico k (k + len), (d i : ℝ) * u i ≤ ∑ i ∈ Finset.Ico k (k + len), u i) ∧
      (∑ i ∈ Finset.Ico k (k + len), (d i : ℝ) * u i ≤
        u k + ∑ i ∈ Finset.Ico k (k + len), u i) := by
  intro len
  induction len with
  | zero =>
    intro k
    simp [hu_nn k]
  | succ m ih =>
    intro k
    have hsplit : Finset.Ico k (k + (m + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hk_nmem : k ∉ Finset.Ico (k + 1) (k + 1 + m) := by simp
    have hsum_d : ∑ i ∈ Finset.Ico k (k + (m + 1)), (d i : ℝ) * u i =
        (d k : ℝ) * u k + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + m), (d i : ℝ) * u i := by
      rw [hsplit, Finset.sum_insert hk_nmem]
    have hsum_u : ∑ i ∈ Finset.Ico k (k + (m + 1)), u i =
        u k + ∑ i ∈ Finset.Ico (k + 1) (k + 1 + m), u i := by
      rw [hsplit, Finset.sum_insert hk_nmem]
    obtain ⟨ih1, ih2⟩ := ih (k + 1)
    have hdk_le : d k ≤ 2 := hd.1 k
    have hanti := hu_anti k
    refine ⟨?_, ?_⟩
    · intro hno2
      rw [hsum_d, hsum_u]
      have hdk_ne2 : d k ≠ 2 := by
        intro h2; obtain ⟨l, h1, h2', _⟩ := hno2 k (le_refl k) (by omega) h2; omega
      have hdk_cases : d k = 0 ∨ d k = 1 := by omega
      rcases hdk_cases with h0 | h1
      · rw [h0]; norm_num; linarith
      · have hno2' : ∀ j, k + 1 ≤ j → j < k + 1 + m → d j = 2 →
            ∃ l, k + 1 ≤ l ∧ l < j ∧ d l = 0 := by
          intro j hj1 hj2 hj
          obtain ⟨l, hl1, hl2, hl0⟩ := hno2 j (by omega) (by omega) hj
          have hlk : l ≠ k := by intro heq; rw [heq, h1] at hl0; omega
          exact ⟨l, by omega, hl2, hl0⟩
        have htail := ih1 hno2'
        rw [h1]; norm_num; linarith
    · rw [hsum_d, hsum_u]
      have hdk_cases : d k = 0 ∨ d k = 1 ∨ d k = 2 := by omega
      rcases hdk_cases with h0 | h1 | h2
      · rw [h0]; norm_num; linarith [hu_nn k]
      · rw [h1]; norm_num; linarith
      · have hno2' : ∀ j, k + 1 ≤ j → j < k + 1 + m → d j = 2 →
            ∃ l, k + 1 ≤ l ∧ l < j ∧ d l = 0 := by
          intro j hj1 hj2 hj
          obtain ⟨l, hl1, hl2, hl0⟩ := hd.2 k j (by omega) h2 hj
          exact ⟨l, by omega, hl2, hl0⟩
        have htail := ih1 hno2'
        rw [h2]; push_cast; linarith

private lemma cg_weighted_sum_le {d : ℕ → ℕ} (hd : CGValid d) {u : ℕ → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hu_anti : ∀ i, u (i + 1) ≤ u i) (k N : ℕ) :
    ∑ i ∈ Finset.Ico k N, (d i : ℝ) * u i ≤ u k + ∑ i ∈ Finset.Ico k N, u i := by
  by_cases h : k ≤ N
  · have := (cg_weighted_sum_aux hd hu_nn hu_anti (N - k) k).2
    rwa [show k + (N - k) = N by omega] at this
  · have hemp : Finset.Ico k N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp]; simp [hu_nn k]

private lemma cgY_mem_Icc (n : ℕ) : 0 ≤ cgY n ∧ cgY n ≤ cConst := by
  refine ⟨?_, ?_⟩
  · unfold cgY
    exact Finset.sum_nonneg (fun i _ => by positivity)
  · have hbound := cg_weighted_sum_le (cgDigit_valid n)
      (u := fun i => (1 : ℝ) / (Nat.fib (2 * i + 2) : ℝ))
      (fun i => by positivity)
      (fun i => one_div_le_one_div_of_le
        (by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < 2 * i + 2))
        (by exact_mod_cast Nat.fib_mono (by omega : 2 * i + 2 ≤ 2 * (i + 1) + 2)))
      0 n
    have heq : cgY n = ∑ i ∈ Finset.range n, (cgDigit n i : ℝ) * (1 / (Nat.fib (2 * i + 2) : ℝ)) := by
      unfold cgY
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [heq]
    have hF2 : (1 : ℝ) / (Nat.fib (2 * 0 + 2) : ℝ) = 1 := by norm_num [Nat.fib]
    rw [hF2, Nat.Ico_zero_eq_range] at hbound
    have hpart : 1 + ∑ i ∈ Finset.range n, (1 : ℝ) / (Nat.fib (2 * i + 2) : ℝ) = cPartial n := by
      unfold cPartial
      rfl
    rw [hpart] at hbound
    exact le_trans hbound (cPartial_le_cConst n)

private lemma cg_rGold_sum_lt {d : ℕ → ℕ} (hd : CGValid d) (k N : ℕ) :
    ∑ i ∈ Finset.Ico k N, (d i : ℝ) * rGold ^ (i + 1) < rGold ^ k := by
  have hle := cg_weighted_sum_le hd (u := fun i => rGold ^ (i + 1))
    (fun i => pow_nonneg rGold_pos.le _)
    (fun i => by
      rw [pow_succ]
      nlinarith [rGold_lt_half, pow_pos rGold_pos (i + 1)])
    k N
  have hgeom : ∑ i ∈ Finset.Ico k N, rGold ^ (i + 1) < rGold ^ (k + 1) / (1 - rGold) := by
    have h1r : 0 < 1 - rGold := by linarith [rGold_lt_half]
    by_cases h : k ≤ N
    · have hshift : ∑ i ∈ Finset.Ico k N, rGold ^ (i + 1) =
          rGold ^ (k + 1) * ∑ j ∈ Finset.range (N - k), rGold ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => i - k) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
        · intro i1 hi1 i2 hi2 heq
          rw [Finset.mem_Ico] at hi1 hi2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨k + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; rw [Finset.mem_Ico] at hi
          rw [← pow_add, show k + 1 + (i - k) = i + 1 by omega]
      rw [hshift, geom_sum_eq (by linarith [rGold_lt_half] : rGold ≠ 1)]
      have hsub : (rGold ^ (N - k) - 1) / (rGold - 1) = (1 - rGold ^ (N - k)) / (1 - rGold) := by
        field_simp [h1r.ne', (by linarith [rGold_lt_half] : rGold - 1 ≠ 0)]
        ring
      rw [hsub, mul_div_assoc', div_lt_div_iff_of_pos_right h1r]
      have hp1 : 0 < rGold ^ (k + 1) := pow_pos rGold_pos _
      have hp2 : 0 < rGold ^ (N - k) := pow_pos rGold_pos _
      nlinarith
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact div_pos (pow_pos rGold_pos _) h1r
  have htot : rGold ^ (k + 1) + rGold ^ (k + 1) / (1 - rGold) = rGold ^ k := by
    calc rGold ^ (k + 1) + rGold ^ (k + 1) / (1 - rGold)
        = rGold ^ k * (rGold + rGold / (1 - rGold)) := by ring
      _ = rGold ^ k * 1 := by rw [rGold_add_div_one_sub]
      _ = rGold ^ k := mul_one _
  linarith

private noncomputable def wErr (i : ℕ) : ℝ :=
  rGold ^ (2 * i + 2) / (Nat.fib (2 * i + 2) : ℝ)

private lemma wErr_pos (i : ℕ) : 0 < wErr i := by
  unfold wErr
  exact div_pos (pow_pos rGold_pos _) (by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < 2 * i + 2))

private lemma inv_fib_eq_add_wErr (i : ℕ) :
    1 / (Nat.fib (2 * i + 2) : ℝ) = Real.sqrt 5 * rGold ^ (i + 1) + wErr i := by
  obtain ⟨h1, h2, _, _⟩ := lucas_fib_binet (2 * i + 2)
  have hfib : (Nat.fib (2 * i + 2) : ℝ) * Real.sqrt 5 =
      (phi ^ 2) ^ (i + 1) - rGold ^ (i + 1) := by
    have hp1 : phi ^ (2 * i + 2) = (phi ^ 2) ^ (i + 1) := by
      rw [show 2 * i + 2 = 2 * (i + 1) by omega, pow_mul]
    have hp2 : psi ^ (2 * i + 2) = rGold ^ (i + 1) := by
      unfold rGold; rw [show 2 * i + 2 = 2 * (i + 1) by omega, pow_mul]
    linarith
  have hmul : Real.sqrt 5 * rGold ^ (i + 1) * (Nat.fib (2 * i + 2) : ℝ) =
      1 - rGold ^ (2 * i + 2) := by
    calc Real.sqrt 5 * rGold ^ (i + 1) * (Nat.fib (2 * i + 2) : ℝ)
        = rGold ^ (i + 1) * ((Nat.fib (2 * i + 2) : ℝ) * Real.sqrt 5) := by ring
      _ = rGold ^ (i + 1) * ((phi ^ 2) ^ (i + 1) - rGold ^ (i + 1)) := by rw [hfib]
      _ = (phi ^ 2 * rGold) ^ (i + 1) - rGold ^ (2 * i + 2) := by
            rw [mul_sub, mul_comm (rGold ^ (i + 1)) ((phi ^ 2) ^ (i + 1)), ← mul_pow, ← pow_add]
            congr 2; omega
      _ = 1 - rGold ^ (2 * i + 2) := by rw [phi_sq_mul_rGold, one_pow]
  have hfpos : (0 : ℝ) < (Nat.fib (2 * i + 2) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < 2 * i + 2)
  unfold wErr
  field_simp [hfpos.ne']
  linarith

private lemma wErr_succ_le (i : ℕ) : wErr (i + 1) ≤ (1 / 4 : ℝ) * wErr i := by
  unfold wErr
  have hf1 : (0 : ℝ) < (Nat.fib (2 * i + 2) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < 2 * i + 2)
  have hf2 : (Nat.fib (2 * i + 2) : ℝ) ≤ (Nat.fib (2 * (i + 1) + 2) : ℝ) := by
    exact_mod_cast Nat.fib_mono (by omega : 2 * i + 2 ≤ 2 * (i + 1) + 2)
  have hr2 : rGold ^ 2 ≤ 1 / 4 := by nlinarith [rGold_pos, rGold_lt_half]
  have hp : rGold ^ (2 * (i + 1) + 2) = rGold ^ 2 * rGold ^ (2 * i + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hp]
  calc rGold ^ 2 * rGold ^ (2 * i + 2) / (Nat.fib (2 * (i + 1) + 2) : ℝ)
      ≤ rGold ^ 2 * rGold ^ (2 * i + 2) / (Nat.fib (2 * i + 2) : ℝ) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (pow_nonneg rGold_pos.le _) (pow_nonneg rGold_pos.le _)) hf1 hf2
    _ ≤ (1 / 4) * rGold ^ (2 * i + 2) / (Nat.fib (2 * i + 2) : ℝ) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr2 (pow_nonneg rGold_pos.le _)) hf1.le
    _ = (1 / 4 : ℝ) * (rGold ^ (2 * i + 2) / (Nat.fib (2 * i + 2) : ℝ)) := by ring

private lemma wErr_le_of_le {i j : ℕ} (hij : i ≤ j) : wErr j ≤ wErr i := by
  induction hij with
  | refl => exact le_refl _
  | @step m _ ih =>
    have h1 := wErr_succ_le m
    linarith [wErr_pos m]

private lemma wErr_add_le_pow (k : ℕ) : ∀ j : ℕ, wErr (k + 1 + j) ≤ (1 / 4 : ℝ) ^ (j + 1) * wErr k
  | 0 => by simpa using wErr_succ_le k
  | j + 1 => by
    have ih := wErr_add_le_pow k j
    have h1 := wErr_succ_le (k + 1 + j)
    have h2 : k + 1 + (j + 1) = (k + 1 + j) + 1 := by omega
    rw [h2, pow_succ']
    nlinarith

private lemma cg_wErr_tail_le {d : ℕ → ℕ} (hd : CGValid d) (k N : ℕ) :
    ∑ i ∈ Finset.Ico (k + 1) N, (d i : ℝ) * wErr i ≤ (7 / 12 : ℝ) * wErr k := by
  have hle := cg_weighted_sum_le hd (u := wErr)
    (fun i => (wErr_pos i).le)
    (fun i => by linarith [wErr_succ_le i, wErr_pos i])
    (k + 1) N
  have h1 : wErr (k + 1) ≤ (1 / 4 : ℝ) * wErr k := wErr_succ_le k
  have h2 : ∑ i ∈ Finset.Ico (k + 1) N, wErr i ≤ (1 / 3 : ℝ) * wErr k := by
    by_cases h : k + 1 ≤ N
    · have hshift : ∑ i ∈ Finset.Ico (k + 1) N, wErr i =
          ∑ j ∈ Finset.range (N - (k + 1)), wErr (k + 1 + j) := by
        refine Finset.sum_bij (fun i _ => i - (k + 1)) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
        · intro i1 hi1 i2 hi2 heq; rw [Finset.mem_Ico] at hi1 hi2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨k + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; rw [Finset.mem_Ico] at hi; congr 1; omega
      rw [hshift]
      calc ∑ j ∈ Finset.range (N - (k + 1)), wErr (k + 1 + j)
          ≤ ∑ j ∈ Finset.range (N - (k + 1)), ((1 / 4 : ℝ) ^ (j + 1) * wErr k) :=
            Finset.sum_le_sum (fun j _ => wErr_add_le_pow k j)
        _ = (1 / 4 : ℝ) * wErr k * ∑ j ∈ Finset.range (N - (k + 1)), (1 / 4 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ']; ring)
        _ = (1 / 4 : ℝ) * wErr k * (((1 / 4 : ℝ) ^ (N - (k + 1)) - 1) / ((1 / 4 : ℝ) - 1)) := by
            rw [geom_sum_eq (by norm_num)]
        _ = (1 / 3 : ℝ) * wErr k * (1 - (1 / 4 : ℝ) ^ (N - (k + 1))) := by ring
        _ ≤ (1 / 3 : ℝ) * wErr k := by
            have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (N - (k + 1)) := by positivity
            nlinarith [wErr_pos k]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      linarith [wErr_pos k]
  linarith

/-- If two CG-valid digit sequences have equal `rGold`-weighted tail sums on `[s, N)`,
then their digits coincide everywhere on `[s, N)`. -/
private lemma cg_rGold_tail_eq_zero {da db : ℕ → ℕ} (hda : CGValid da) (hdb : CGValid db)
    (s N : ℕ)
    (hzero : ∑ i ∈ Finset.Ico s N, (((da i : ℤ) - (db i : ℤ) : ℤ) : ℝ) * rGold ^ (i + 1) = 0) :
    ∀ i, s ≤ i → i < N → (da i : ℤ) - (db i : ℤ) = 0 := by
  set Δ : ℕ → ℤ := fun i => (da i : ℤ) - (db i : ℤ)
  by_contra hex
  push Not at hex
  have hex' : ∃ j, s ≤ j ∧ j < N ∧ Δ j ≠ 0 := by
    obtain ⟨j, hj1, hj2, hj3⟩ := hex; exact ⟨j, hj1, hj2, hj3⟩
  classical
  set j := Nat.find hex'
  obtain ⟨hj1, hj2, hjne⟩ : s ≤ j ∧ j < N ∧ Δ j ≠ 0 := Nat.find_spec hex'
  have hpre_j : ∀ i, s ≤ i → i < j → Δ i = 0 := by
    intro i hi1 hi2
    by_contra hne
    exact Nat.find_min hex' hi2 ⟨hi1, by omega, hne⟩
  have hsum_j : ∑ i ∈ Finset.Ico s N, (Δ i : ℝ) * rGold ^ (i + 1) =
      (Δ j : ℝ) * rGold ^ (j + 1) + ∑ i ∈ Finset.Ico (j + 1) N, (Δ i : ℝ) * rGold ^ (i + 1) := by
    rw [← Finset.sum_Ico_consecutive (fun i => (Δ i : ℝ) * rGold ^ (i + 1)) hj1 (by omega : j ≤ N)]
    have hz : ∑ i ∈ Finset.Ico s j, (Δ i : ℝ) * rGold ^ (i + 1) = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [Finset.mem_Ico] at hi; simp [hpre_j i hi.1 hi.2])
    rw [hz, zero_add, Finset.sum_eq_sum_Ico_succ_bot hj2]
  rw [hzero] at hsum_j
  rcases lt_or_gt_of_ne hjne with hneg_j | hpos_j
  · have h1 : (Δ j : ℝ) ≤ -1 := by exact_mod_cast (by omega : Δ j ≤ -1)
    have htail_le : ∑ i ∈ Finset.Ico (j + 1) N, (Δ i : ℝ) * rGold ^ (i + 1) ≤
        ∑ i ∈ Finset.Ico (j + 1) N, (da i : ℝ) * rGold ^ (i + 1) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have : (Δ i : ℝ) ≤ (da i : ℝ) := by
        simp only [Δ, Int.cast_sub, Int.cast_natCast]
        linarith [Nat.cast_nonneg (α := ℝ) (db i)]
      exact mul_le_mul_of_nonneg_right this (pow_nonneg rGold_pos.le _)
    have hlt := cg_rGold_sum_lt hda (j + 1) N
    have hpow := pow_pos rGold_pos (j + 1)
    have hmul : (Δ j : ℝ) * rGold ^ (j + 1) ≤ -rGold ^ (j + 1) := by nlinarith only [h1, hpow]
    linarith only [hsum_j, hmul, htail_le, hlt]
  · have h1 : (1 : ℝ) ≤ (Δ j : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ j)
    have htail_ge : -(∑ i ∈ Finset.Ico (j + 1) N, (db i : ℝ) * rGold ^ (i + 1)) ≤
        ∑ i ∈ Finset.Ico (j + 1) N, (Δ i : ℝ) * rGold ^ (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← neg_mul]
      have : -((db i : ℝ)) ≤ (Δ i : ℝ) := by
        simp only [Δ, Int.cast_sub, Int.cast_natCast]
        linarith [Nat.cast_nonneg (α := ℝ) (da i)]
      exact mul_le_mul_of_nonneg_right this (pow_nonneg rGold_pos.le _)
    have hlt := cg_rGold_sum_lt hdb (j + 1) N
    have hpow := pow_pos rGold_pos (j + 1)
    have hmul : rGold ^ (j + 1) ≤ (Δ j : ℝ) * rGold ^ (j + 1) := by nlinarith only [h1, hpow]
    linarith only [hsum_j, hmul, htail_ge, hlt]

/-- Core gap lemma for the ordered pair `(a, b)` where `da` exceeds `db` at the least differing index. -/
private lemma cgY_gap_bound_ordered {a b : ℕ} (hab : a ≠ b)
    (k : ℕ) (hpre : ∀ i < k, cgDigit a i = cgDigit b i) (hk : cgDigit b k < cgDigit a k) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| * |cgY a - cgY b| := by
  set N : ℕ := max a b
  have haN : a ≤ N := le_max_left a b
  have hbN : b ≤ N := le_max_right a b
  have hkN : k < N := by
    by_contra hge
    have h1 := cgDigit_supp a k (by omega)
    have h2 := cgDigit_supp b k (by omega)
    rw [h1, h2] at hk
    omega
  set da : ℕ → ℕ := cgDigit a
  set db : ℕ → ℕ := cgDigit b
  set Δ : ℕ → ℤ := fun i => (da i : ℤ) - (db i : ℤ)
  have hΔ_zero : ∀ i < k, Δ i = 0 := fun i hi => by
    simp only [Δ, da, db, hpre i hi, sub_self]
  have hΔ_k : 1 ≤ Δ k := by
    change 1 ≤ (da k : ℤ) - (db k : ℤ)
    omega
  set p : ℤ := ∑ i ∈ Finset.range N, Δ i * (lucas (2 * i + 2) : ℤ)
  set q : ℤ := ∑ i ∈ Finset.range N, Δ i * (Nat.fib (2 * i + 2) : ℤ)
  have hq_eq : q = (a : ℤ) - (b : ℤ) := by
    have ha_sum : (a : ℤ) = ∑ i ∈ Finset.range N, (da i : ℤ) * (Nat.fib (2 * i + 2) : ℤ) := by
      exact_mod_cast (cgDigit_sum_eq a N haN).symm
    have hb_sum : (b : ℤ) = ∑ i ∈ Finset.range N, (db i : ℤ) * (Nat.fib (2 * i + 2) : ℤ) := by
      exact_mod_cast (cgDigit_sum_eq b N hbN).symm
    rw [ha_sum, hb_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by simp only [Δ]; ring)
  have hq_ne : q ≠ 0 := by rw [hq_eq]; omega
  have h2_dvd : (2 : ℤ) ∣ (p - q) := by
    have hsub : p - q = ∑ i ∈ Finset.range N,
        Δ i * ((lucas (2 * i + 2) : ℤ) - (Nat.fib (2 * i + 2) : ℤ)) := by
      simp only [p, q, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsub]
    refine Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right ?_ _)
    have hev : (lucas (2 * i + 2) : ℤ) + (Nat.fib (2 * i + 2) : ℤ) =
        2 * (Nat.fib (2 * i + 3) : ℤ) := by
      exact_mod_cast (lucas_add_fib_even_pair (2 * i + 2)).1
    exact ⟨(Nat.fib (2 * i + 3) : ℤ) - (Nat.fib (2 * i + 2) : ℤ), by omega⟩
  have h4_dvd : (4 : ℤ) ∣ (p ^ 2 - 5 * q ^ 2) := by
    obtain ⟨m, hm⟩ := h2_dvd
    have hp : p = q + 2 * m := by linarith
    rw [hp]
    exact ⟨m ^ 2 + m * q - q ^ 2, by ring⟩
  obtain ⟨normZ, hnormZ⟩ := h4_dvd
  set A : ℝ := ((p : ℝ) + (q : ℝ) * Real.sqrt 5) / 2
  set B : ℝ := ((p : ℝ) - (q : ℝ) * Real.sqrt 5) / 2
  have hAB : A * B = (normZ : ℝ) := by
    have h4 : (p : ℝ) ^ 2 - 5 * (q : ℝ) ^ 2 = 4 * (normZ : ℝ) := by exact_mod_cast hnormZ
    have hs := sq_sqrt_five
    change (((p : ℝ) + (q : ℝ) * Real.sqrt 5) / 2) * (((p : ℝ) - (q : ℝ) * Real.sqrt 5) / 2) =
      (normZ : ℝ)
    nlinarith only [h4, hs]
  have hB_sum : B = ∑ i ∈ Finset.range N, (Δ i : ℝ) * rGold ^ (i + 1) := by
    change ((p : ℝ) - (q : ℝ) * Real.sqrt 5) / 2 = _
    simp only [p, q, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hbin := (lucas_fib_binet (2 * i + 2)).2.1
    have hr : psi ^ (2 * i + 2) = rGold ^ (i + 1) := by
      unfold rGold; rw [show 2 * i + 2 = 2 * (i + 1) by omega, pow_mul]
    rw [hr] at hbin
    calc ((Δ i : ℝ) * (lucas (2 * i + 2) : ℝ) -
            (Δ i : ℝ) * (Nat.fib (2 * i + 2) : ℝ) * Real.sqrt 5) / 2
        = (Δ i : ℝ) * (((lucas (2 * i + 2) : ℝ) -
            (Nat.fib (2 * i + 2) : ℝ) * Real.sqrt 5) / 2) := by ring
      _ = (Δ i : ℝ) * rGold ^ (i + 1) := by rw [← hbin]; ring
  have hsplit_range : ∀ f : ℕ → ℝ, (∀ i < k, f i = 0) →
      ∑ i ∈ Finset.range N, f i = f k + ∑ i ∈ Finset.Ico (k + 1) N, f i := by
    intro f hf0
    have h1 : ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.Ico k N, f i := by
      rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive f (Nat.zero_le k) (by omega : k ≤ N)]
      have hz : ∑ i ∈ Finset.Ico 0 k, f i = 0 :=
        Finset.sum_eq_zero (fun i hi => hf0 i (Finset.mem_Ico.mp hi).2)
      rw [hz, zero_add]
    rw [h1, Finset.sum_eq_sum_Ico_succ_bot hkN]
  have hB_pos : 0 < B := by
    rw [hB_sum, hsplit_range _ (fun i hi => by simp [hΔ_zero i hi])]
    have hk_term : rGold ^ (k + 1) ≤ (Δ k : ℝ) * rGold ^ (k + 1) := by
      have h1 : (1 : ℝ) ≤ (Δ k : ℝ) := by exact_mod_cast hΔ_k
      have hp := pow_pos rGold_pos (k + 1)
      nlinarith only [h1, hp]
    have htail_ge : -(∑ i ∈ Finset.Ico (k + 1) N, (db i : ℝ) * rGold ^ (i + 1)) ≤
        ∑ i ∈ Finset.Ico (k + 1) N, (Δ i : ℝ) * rGold ^ (i + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← neg_mul]
      have : -((db i : ℝ)) ≤ (Δ i : ℝ) := by
        simp only [Δ, Int.cast_sub, Int.cast_natCast]; linarith [Nat.cast_nonneg (α := ℝ) (da i)]
      exact mul_le_mul_of_nonneg_right this (pow_nonneg rGold_pos.le _)
    have htail_lt := cg_rGold_sum_lt (cgDigit_valid b) (k + 1) N
    linarith only [hk_term, htail_ge, htail_lt]
  have hB_lt_one : B < 1 := by
    rw [hB_sum]
    have hle : ∑ i ∈ Finset.range N, (Δ i : ℝ) * rGold ^ (i + 1) ≤
        ∑ i ∈ Finset.Ico 0 N, (da i : ℝ) * rGold ^ (i + 1) := by
      rw [Nat.Ico_zero_eq_range]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have : (Δ i : ℝ) ≤ (da i : ℝ) := by
        simp only [Δ, Int.cast_sub, Int.cast_natCast]; linarith [Nat.cast_nonneg (α := ℝ) (db i)]
      exact mul_le_mul_of_nonneg_right this (pow_nonneg rGold_pos.le _)
    have hlt := cg_rGold_sum_lt (cgDigit_valid a) 0 N
    simpa using lt_of_le_of_lt hle hlt
  have hdy_eq : cgY a - cgY b =
      Real.sqrt 5 * B + ∑ i ∈ Finset.range N, (Δ i : ℝ) * wErr i := by
    rw [cgY_eq_sum a N haN, cgY_eq_sum b N hbN, ← Finset.sum_sub_distrib, hB_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hinv := inv_fib_eq_add_wErr i
    have hΔR : (da i : ℝ) - (db i : ℝ) = (Δ i : ℝ) := by simp [Δ]
    calc (da i : ℝ) / (Nat.fib (2 * i + 2) : ℝ) - (db i : ℝ) / (Nat.fib (2 * i + 2) : ℝ)
        = (Δ i : ℝ) * (1 / (Nat.fib (2 * i + 2) : ℝ)) := by rw [← sub_div, hΔR]; ring
      _ = (Δ i : ℝ) * (Real.sqrt 5 * rGold ^ (i + 1) + wErr i) := by rw [hinv]
      _ = Real.sqrt 5 * ((Δ i : ℝ) * rGold ^ (i + 1)) + (Δ i : ℝ) * wErr i := by ring
  have hw_sum_pos : (5 / 12 : ℝ) * wErr k ≤ ∑ i ∈ Finset.range N, (Δ i : ℝ) * wErr i := by
    rw [hsplit_range _ (fun i hi => by simp [hΔ_zero i hi])]
    have hk_term : wErr k ≤ (Δ k : ℝ) * wErr k := by
      have h1 : (1 : ℝ) ≤ (Δ k : ℝ) := by exact_mod_cast hΔ_k
      have hp := wErr_pos k
      nlinarith only [h1, hp]
    have htail_ge : -(∑ i ∈ Finset.Ico (k + 1) N, (db i : ℝ) * wErr i) ≤
        ∑ i ∈ Finset.Ico (k + 1) N, (Δ i : ℝ) * wErr i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← neg_mul]
      have : -((db i : ℝ)) ≤ (Δ i : ℝ) := by
        simp only [Δ, Int.cast_sub, Int.cast_natCast]; linarith [Nat.cast_nonneg (α := ℝ) (da i)]
      exact mul_le_mul_of_nonneg_right this (wErr_pos i).le
    have htail_le := cg_wErr_tail_le (cgDigit_valid b) k N
    linarith only [hk_term, htail_ge, htail_le]
  have hdy_gt : Real.sqrt 5 * B < cgY a - cgY b := by
    have hwk := wErr_pos k
    linarith only [hdy_eq, hw_sum_pos, hwk]
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := by linarith only [sqrt_five_gt_two]
  have hdy_pos : 0 < cgY a - cgY b :=
    lt_trans (mul_pos hs5_pos hB_pos) hdy_gt
  have hqR : (a : ℝ) - (b : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq.symm
  rw [hqR, abs_of_pos hdy_pos]
  have hq_AB : (q : ℝ) * Real.sqrt 5 = A - B := by
    change (q : ℝ) * Real.sqrt 5 =
      ((p : ℝ) + (q : ℝ) * Real.sqrt 5) / 2 - ((p : ℝ) - (q : ℝ) * Real.sqrt 5) / 2
    ring
  have hnorm_ne : normZ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnormZ
    have hsq : p.natAbs ^ 2 = 5 * q.natAbs ^ 2 := by
      have : (p ^ 2 : ℤ) = 5 * q ^ 2 := by omega
      have h1 : ((p.natAbs : ℤ) ^ 2) = p ^ 2 := Int.natAbs_sq p
      have h2 : ((q.natAbs : ℤ) ^ 2) = q ^ 2 := Int.natAbs_sq q
      exact_mod_cast (by linarith : ((p.natAbs : ℤ) ^ 2) = 5 * ((q.natAbs : ℤ) ^ 2))
    exact sq_ne_five_mul_sq_nat q.natAbs p.natAbs (Int.natAbs_pos.mpr hq_ne) hsq
  by_cases hneg : normZ ≤ -1
  · have hAB_le : A * B ≤ -1 := by rw [hAB]; exact_mod_cast hneg
    have hA_neg : A < 0 := by nlinarith only [hAB_le, hB_pos]
    have hq_neg : (q : ℝ) < 0 := by nlinarith only [hq_AB, hA_neg, hB_pos, hs5_pos]
    rw [abs_of_neg hq_neg]
    have h1 : -A / Real.sqrt 5 ≤ -(q : ℝ) := by
      rw [div_le_iff₀ hs5_pos]; linarith only [hq_AB, hB_pos]
    have h2 : (-A / Real.sqrt 5) * (Real.sqrt 5 * B) = -(normZ : ℝ) := by
      field_simp [hs5_pos.ne']
      linarith only [hAB]
    have h3 : (1 : ℝ) ≤ -(normZ : ℝ) := by exact_mod_cast (by omega : 1 ≤ -normZ)
    have h4 : (-A / Real.sqrt 5) * (Real.sqrt 5 * B) ≤ -(q : ℝ) * (cgY a - cgY b) :=
      mul_le_mul h1 hdy_gt.le (mul_pos hs5_pos hB_pos).le (by linarith only [hq_neg])
    linarith only [h2, h3, h4]
  · by_cases hge2 : 2 ≤ normZ
    · have hAB2 : (2 : ℝ) ≤ A * B := by rw [hAB]; exact_mod_cast hge2
      have hA_gt_B : B < A := by nlinarith only [hAB2, hB_pos, hB_lt_one]
      have hq_pos : 0 < (q : ℝ) := by nlinarith only [hq_AB, hA_gt_B, hs5_pos]
      rw [abs_of_pos hq_pos]
      have h1 : (q : ℝ) * (Real.sqrt 5 * B) = (normZ : ℝ) - B ^ 2 := by
        calc (q : ℝ) * (Real.sqrt 5 * B) = ((q : ℝ) * Real.sqrt 5) * B := by ring
          _ = (A - B) * B := by rw [hq_AB]
          _ = A * B - B ^ 2 := by ring
          _ = (normZ : ℝ) - B ^ 2 := by rw [hAB]
      have h2 : (q : ℝ) * (Real.sqrt 5 * B) ≤ (q : ℝ) * (cgY a - cgY b) :=
        mul_le_mul_of_nonneg_left hdy_gt.le hq_pos.le
      have h3 : (2 : ℝ) ≤ (normZ : ℝ) := by exact_mod_cast hge2
      have hB2 : B ^ 2 < 1 := by nlinarith only [hB_pos, hB_lt_one]
      linarith only [h1, h2, h3, hB2]
    · have hnorm1 : normZ = 1 := by omega
      have hAB1 : A * B = 1 := by rw [hAB, hnorm1]; norm_num
      have hA_gt1 : 1 < A := by nlinarith only [hAB1, hB_pos, hB_lt_one]
      have hq_pos : 0 < (q : ℝ) := by nlinarith only [hq_AB, hA_gt1, hB_lt_one, hs5_pos]
      have hp_pos : 0 < (p : ℝ) := by
        have hp_eq : (p : ℝ) = A + B := by
          change (p : ℝ) =
            ((p : ℝ) + (q : ℝ) * Real.sqrt 5) / 2 + ((p : ℝ) - (q : ℝ) * Real.sqrt 5) / 2
          ring
        linarith only [hp_eq, hA_gt1, hB_pos]
      have hq_int_pos : 0 < q := by exact_mod_cast hq_pos
      have hp_int_pos : 0 < p := by exact_mod_cast hp_pos
      have hpell : p.toNat ^ 2 = 5 * q.toNat ^ 2 + 4 := by
        have h1 : p ^ 2 = 5 * q ^ 2 + 4 := by omega
        have hp_eq : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
        have hq_eq' : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
        zify; rw [hp_eq, hq_eq']; exact h1
      obtain ⟨m', hqm', hpm'⟩ := pell_five_four q.toNat p.toNat hpell
      have hm'_pos : 1 ≤ m' := by
        by_contra h0
        have : m' = 0 := by omega
        rw [this] at hqm'
        simp [Nat.fib] at hqm'
        omega
      set m : ℕ := m' - 1
      have h2m : 2 * m' = 2 * m + 2 := by omega
      rw [h2m] at hqm' hpm'
      have hq_fib : (q : ℝ) = (Nat.fib (2 * m + 2) : ℝ) := by
        have : q = (Nat.fib (2 * m + 2) : ℤ) := by
          have := Int.toNat_of_nonneg (by omega : 0 ≤ q)
          rw [hqm'] at this; exact this.symm
        exact_mod_cast this
      have hp_luc : (p : ℝ) = (lucas (2 * m + 2) : ℝ) := by
        have : p = (lucas (2 * m + 2) : ℤ) := by
          have := Int.toNat_of_nonneg (by omega : 0 ≤ p)
          rw [hpm'] at this; exact this.symm
        exact_mod_cast this
      have hB_eq_rm : B = rGold ^ (m + 1) := by
        have hbin := (lucas_fib_binet (2 * m + 2)).2.1
        have hr : psi ^ (2 * m + 2) = rGold ^ (m + 1) := by
          unfold rGold; rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]
        rw [hr] at hbin
        change ((p : ℝ) - (q : ℝ) * Real.sqrt 5) / 2 = rGold ^ (m + 1)
        rw [hp_luc, hq_fib]
        linarith only [hbin]
      rw [abs_of_pos hq_pos, hq_fib]
      have hfpos : (0 : ℝ) < (Nat.fib (2 * m + 2) : ℝ) := by
        exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < 2 * m + 2)
      suffices hgoal : 1 / (Nat.fib (2 * m + 2) : ℝ) ≤ cgY a - cgY b by
        calc (1 : ℝ) = (Nat.fib (2 * m + 2) : ℝ) * (1 / (Nat.fib (2 * m + 2) : ℝ)) := by
              field_simp [hfpos.ne']
          _ ≤ (Nat.fib (2 * m + 2) : ℝ) * (cgY a - cgY b) :=
              mul_le_mul_of_nonneg_left hgoal hfpos.le
      rw [inv_fib_eq_add_wErr m, hdy_eq, hB_eq_rm]
      suffices hw_goal : wErr m ≤ ∑ i ∈ Finset.range N, (Δ i : ℝ) * wErr i by
        linarith only [hw_goal]
      rcases lt_trichotomy k m with hkm | hkm_eq | hmk
      · have hm_le : wErr m ≤ wErr (k + 1) := wErr_le_of_le (by omega)
        have hk1_le : wErr (k + 1) ≤ (1 / 4 : ℝ) * wErr k := wErr_succ_le k
        have hwk := wErr_pos k
        linarith only [hm_le, hk1_le, hw_sum_pos, hwk]
      · rw [← hkm_eq] at hB_eq_rm ⊢
        have hB_split : rGold ^ (k + 1) =
            (Δ k : ℝ) * rGold ^ (k + 1) +
              ∑ i ∈ Finset.Ico (k + 1) N, (Δ i : ℝ) * rGold ^ (i + 1) := by
          conv_lhs => rw [← hB_eq_rm, hB_sum, hsplit_range _ (fun i hi => by simp [hΔ_zero i hi])]
        have hΔk_eq1 : Δ k = 1 := by
          by_contra hne1
          have hge2' : (2 : ℝ) ≤ (Δ k : ℝ) := by exact_mod_cast (by omega : 2 ≤ Δ k)
          have htail_ge : -(∑ i ∈ Finset.Ico (k + 1) N, (db i : ℝ) * rGold ^ (i + 1)) ≤
              ∑ i ∈ Finset.Ico (k + 1) N, (Δ i : ℝ) * rGold ^ (i + 1) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [← neg_mul]
            have : -((db i : ℝ)) ≤ (Δ i : ℝ) := by
              simp only [Δ, Int.cast_sub, Int.cast_natCast]
              linarith [Nat.cast_nonneg (α := ℝ) (da i)]
            exact mul_le_mul_of_nonneg_right this (pow_nonneg rGold_pos.le _)
          have htail_lt := cg_rGold_sum_lt (cgDigit_valid b) (k + 1) N
          have hpow := pow_pos rGold_pos (k + 1)
          have hmul : 2 * rGold ^ (k + 1) ≤ (Δ k : ℝ) * rGold ^ (k + 1) := by
            nlinarith only [hge2', hpow]
          linarith only [hB_split, hmul, htail_ge, htail_lt]
        have htail_zero : ∑ i ∈ Finset.Ico (k + 1) N, (Δ i : ℝ) * rGold ^ (i + 1) = 0 := by
          rw [hΔk_eq1] at hB_split
          have h1 : ((1 : ℤ) : ℝ) * rGold ^ (k + 1) = rGold ^ (k + 1) := by norm_num
          rw [h1] at hB_split
          linarith only [hB_split]
        have hall_zero := cg_rGold_tail_eq_zero (cgDigit_valid a) (cgDigit_valid b) (k + 1) N htail_zero
        rw [hsplit_range _ (fun i hi => by simp [hΔ_zero i hi]), hΔk_eq1]
        have hz : ∑ i ∈ Finset.Ico (k + 1) N, (Δ i : ℝ) * wErr i = 0 :=
          Finset.sum_eq_zero (fun i hi => by
            rw [Finset.mem_Ico] at hi
            have hi0 : Δ i = 0 := hall_zero i hi.1 hi.2
            simp [hi0])
        rw [hz]; norm_num
      · exfalso
        have hB_le : B ≤ ∑ i ∈ Finset.Ico k N, (da i : ℝ) * rGold ^ (i + 1) := by
          rw [hB_sum]
          have h1 : ∑ i ∈ Finset.range N, (Δ i : ℝ) * rGold ^ (i + 1) =
              ∑ i ∈ Finset.Ico k N, (Δ i : ℝ) * rGold ^ (i + 1) := by
            rw [← Nat.Ico_zero_eq_range,
                ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ N)]
            have hz : ∑ i ∈ Finset.Ico 0 k, (Δ i : ℝ) * rGold ^ (i + 1) = 0 :=
              Finset.sum_eq_zero (fun i hi => by simp [hΔ_zero i (Finset.mem_Ico.mp hi).2])
            rw [hz, zero_add]
          rw [h1]
          refine Finset.sum_le_sum (fun i _ => ?_)
          have : (Δ i : ℝ) ≤ (da i : ℝ) := by
            simp only [Δ, Int.cast_sub, Int.cast_natCast]
            linarith [Nat.cast_nonneg (α := ℝ) (db i)]
          exact mul_le_mul_of_nonneg_right this (pow_nonneg rGold_pos.le _)
        have hB_lt : B < rGold ^ k := lt_of_le_of_lt hB_le (cg_rGold_sum_lt (cgDigit_valid a) k N)
        have hpow_le : rGold ^ k ≤ rGold ^ (m + 1) :=
          pow_le_pow_of_le_one rGold_pos.le (by linarith only [rGold_lt_half]) (by omega)
        linarith only [hB_lt, hpow_le, hB_eq_rm]

private lemma cgY_gap_bound {a b : ℕ} (hab : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| * |cgY a - cgY b| := by
  have hex : ∃ i, cgDigit a i ≠ cgDigit b i := by
    by_contra hall
    push Not at hall
    set N := max a b
    have ha := cgDigit_sum_eq a N (le_max_left a b)
    have hb := cgDigit_sum_eq b N (le_max_right a b)
    have heq : ∑ i ∈ Finset.range N, cgDigit a i * Nat.fib (2 * i + 2) =
        ∑ i ∈ Finset.range N, cgDigit b i * Nat.fib (2 * i + 2) :=
      Finset.sum_congr rfl (fun i _ => by rw [hall i])
    omega
  classical
  let k := Nat.find hex
  have hk_ne : cgDigit a k ≠ cgDigit b k := Nat.find_spec hex
  have hpre : ∀ i < k, cgDigit a i = cgDigit b i := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex hi hne
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · have h := cgY_gap_bound_ordered hab.symm k (fun i hi => (hpre i hi).symm) hlt
    rwa [abs_sub_comm (b : ℝ), abs_sub_comm (cgY b)] at h
  · exact cgY_gap_bound_ordered hab k hpre hgt

/--
They also prove that this constant is best possible.
-/
theorem erdos_480.variants.chung_graham_best_possible :
    let c : ℝ := 1 + ∑' (k : ℕ+), (1 : ℝ) / (2*k : ℕ).fib
    ∀ ε > (0 : ℝ), ¬ (∀ (x : ℕ → ℝ), (∀ n, x n ∈ Set.Icc 0 1) →
    ⨅ (n : ℕ+), atTop.liminf (fun m => (n : ℕ) * |x (m + (n : ℕ)) - x m|) ≤ 1 / c - ε) := by
  intro c ε hε hcontra
  let x : ℕ → ℝ := fun m => cgY m / cConst
  have hx : ∀ m, x m ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    obtain ⟨h0, h1⟩ := cgY_mem_Icc m
    exact ⟨div_nonneg h0 cConst_pos.le, (div_le_one cConst_pos).mpr h1⟩
  have hle : ⨅ (n : ℕ+), atTop.liminf (fun m => ((n : ℕ) : ℝ) * |x (m + (n : ℕ)) - x m|) ≤
      1 / cConst - ε := hcontra x hx
  have hge : 1 / cConst ≤
      ⨅ (n : ℕ+), atTop.liminf (fun m => ((n : ℕ) : ℝ) * |x (m + (n : ℕ)) - x m|) := by
    refine le_ciInf (fun n => ?_)
    refine Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_le atTop (fun m => (term_mem_Icc hx n m).2))
      (Eventually.of_forall (fun m => ?_))
    have hne : m + (n : ℕ) ≠ m := by have := n.pos; omega
    have hgap := cgY_gap_bound hne
    have hdiff : |((m + (n : ℕ) : ℕ) : ℝ) - (m : ℝ)| = ((n : ℕ) : ℝ) := by
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hdiff] at hgap
    change 1 / cConst ≤ ((n : ℕ) : ℝ) * |cgY (m + (n : ℕ)) / cConst - cgY m / cConst|
    rw [← sub_div, abs_div, abs_of_pos cConst_pos, mul_div_assoc']
    exact div_le_div_of_nonneg_right hgap cConst_pos.le
  linarith

end Erdos480
