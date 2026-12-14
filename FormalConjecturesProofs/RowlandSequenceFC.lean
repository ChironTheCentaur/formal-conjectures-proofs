/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Rowland's GCD Prime-Generating Recurrence (Rowland 2008)

Proves `RowlandSequence.rowland_diff_eq_one_or_prime`: for every `n ≥ 2`, the step increment
`rowlandDiff n = rowlandSeq n - rowlandSeq (n - 1)` is either `1` or prime.
-/

@[expose] public section

namespace RowlandSequence

/-- Rowland's sequence (`OEIS A106108`), starting at $a(1) = 7$ with recurrence
$a(n) = a(n - 1) + \gcd(n, a(n - 1))$ for $n \ge 2$ (and $a(0) = 0$). -/
def rowlandSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | n + 2 =>
    let prev := rowlandSeq (n + 1)
    prev + Nat.gcd (n + 2) prev

/-- Step increment $d(n) = a(n) - a(n - 1)$ of `rowlandSeq` (meaningful for $n \ge 2$; shifted by
one from `OEIS A132199`, where `A132199(n) = rowlandDiff (n + 1)`). -/
def rowlandDiff (n : ℕ) : ℕ :=
  rowlandSeq n - rowlandSeq (n - 1)

private lemma rowlandSeq_succ (n : ℕ) (hn : 1 ≤ n) :
    rowlandSeq (n + 1) = rowlandSeq n + Nat.gcd (n + 1) (rowlandSeq n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

private lemma rowlandDiff_succ (n : ℕ) (hn : 1 ≤ n) :
    rowlandDiff (n + 1) = Nat.gcd (n + 1) (rowlandSeq n) := by
  unfold rowlandDiff
  rw [Nat.add_sub_cancel, rowlandSeq_succ n hn, Nat.add_sub_cancel_left]

private lemma gcd_rowland_shift (n₁ j : ℕ) (h1 : 1 ≤ n₁) :
    Nat.gcd (n₁ + j) (3 * n₁ + j - 1) = Nat.gcd (n₁ + j) (2 * n₁ - 1) := by
  have hEq : 3 * n₁ + j - 1 = (2 * n₁ - 1) + (n₁ + j) := by omega
  rw [hEq, Nat.gcd_add_self_right]

private lemma rowland_step_block (n₁ : ℕ) (hn₁ : 3 ≤ n₁) (ha : rowlandSeq n₁ = 3 * n₁) :
    let p := (2 * n₁ - 1).minFac
    let k := (p - 1) / 2
    1 ≤ k ∧
    rowlandSeq (n₁ + k) = 3 * (n₁ + k) ∧
    ∀ j, 1 ≤ j → j ≤ k → rowlandDiff (n₁ + j) = 1 ∨ (rowlandDiff (n₁ + j)).Prime := by
  intro p k
  have hm_ge : 5 ≤ 2 * n₁ - 1 := by omega
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ 2 * n₁ - 1 := Nat.minFac_dvd (2 * n₁ - 1)
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    omega
  have hp_ge3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp_prime.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
    · exact h1
  have hk_pos : 1 ≤ k := by omega
  have h2k : 2 * k + 1 = p := by omega
  have hprefix : ∀ j, j < k → rowlandSeq (n₁ + j) = 3 * n₁ + j ∧
      (1 ≤ j → rowlandDiff (n₁ + j) = 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨by simpa using ha, by omega⟩
    | succ j ih =>
      intro hjk
      have ih' := ih (by omega)
      have hj1 : 1 ≤ n₁ + j := by omega
      have hdiff : rowlandDiff (n₁ + (j + 1)) = Nat.gcd (n₁ + (j + 1)) (2 * n₁ - 1) := by
        rw [show n₁ + (j + 1) = (n₁ + j) + 1 by omega, rowlandDiff_succ _ hj1, ih'.1]
        have hEq : 3 * n₁ + j = 3 * n₁ + (j + 1) - 1 := by omega
        rw [hEq, show n₁ + j + 1 = n₁ + (j + 1) by omega, gcd_rowland_shift n₁ (j + 1) (by omega)]
      have hgcd1 : Nat.gcd (n₁ + (j + 1)) (2 * n₁ - 1) = 1 := by
        by_contra hne
        set g := Nat.gcd (n₁ + (j + 1)) (2 * n₁ - 1)
        set q := g.minFac
        have hq_prime : q.Prime := Nat.minFac_prime hne
        have hq_dvd_g : q ∣ g := Nat.minFac_dvd g
        have hq_dvd_a : q ∣ n₁ + (j + 1) := hq_dvd_g.trans (Nat.gcd_dvd_left _ _)
        have hq_dvd_b : q ∣ 2 * n₁ - 1 := hq_dvd_g.trans (Nat.gcd_dvd_right _ _)
        have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_b
        have hq_dvd_2a : q ∣ 2 * (n₁ + (j + 1)) := hq_dvd_a.mul_left 2
        have hsub : 2 * (n₁ + (j + 1)) = (2 * n₁ - 1) + (2 * (j + 1) + 1) := by omega
        rw [hsub] at hq_dvd_2a
        have hq_dvd_rem : q ∣ 2 * (j + 1) + 1 := (Nat.dvd_add_right hq_dvd_b).mp hq_dvd_2a
        have hq_le : q ≤ 2 * (j + 1) + 1 := Nat.le_of_dvd (by omega) hq_dvd_rem
        omega
      have hseq : rowlandSeq (n₁ + (j + 1)) = 3 * n₁ + (j + 1) := by
        rw [show n₁ + (j + 1) = (n₁ + j) + 1 by omega, rowlandSeq_succ _ hj1, ih'.1]
        have hEq : 3 * n₁ + j = 3 * n₁ + (j + 1) - 1 := by omega
        rw [hEq, show n₁ + j + 1 = n₁ + (j + 1) by omega,
          gcd_rowland_shift n₁ (j + 1) (by omega), hgcd1]
        omega
      exact ⟨hseq, fun _ => hdiff.trans hgcd1⟩
  have hprev := (hprefix (k - 1) (by omega)).1
  have hnk_pred : n₁ + k = (n₁ + (k - 1)) + 1 := by omega
  have hdiff_k : rowlandDiff (n₁ + k) = p := by
    rw [hnk_pred, rowlandDiff_succ _ (by omega), hprev]
    have hEq : 3 * n₁ + (k - 1) = 3 * n₁ + k - 1 := by omega
    rw [hEq, ← hnk_pred, gcd_rowland_shift n₁ k (by omega)]
    have hsum : 2 * (n₁ + k) = (2 * n₁ - 1) + p := by omega
    have hp_dvd_2 : p ∣ 2 * (n₁ + k) := by
      rw [hsum]
      exact Nat.dvd_add hp_dvd (dvd_refl p)
    have hcop : Nat.Coprime p 2 :=
      hp_prime.coprime_iff_not_dvd.mpr (by
        intro h
        rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2 <;> omega)
    have hp_dvd_nk : p ∣ n₁ + k := hcop.dvd_of_dvd_mul_left hp_dvd_2
    have hp_dvd_gcd : p ∣ Nat.gcd (n₁ + k) (2 * n₁ - 1) := Nat.dvd_gcd hp_dvd_nk hp_dvd
    have hgcd_dvd_p : Nat.gcd (n₁ + k) (2 * n₁ - 1) ∣ p := by
      have h1 : Nat.gcd (n₁ + k) (2 * n₁ - 1) ∣ 2 * (n₁ + k) :=
        (Nat.gcd_dvd_left _ _).mul_left 2
      have h2 : Nat.gcd (n₁ + k) (2 * n₁ - 1) ∣ 2 * n₁ - 1 := Nat.gcd_dvd_right _ _
      rw [hsum] at h1
      exact (Nat.dvd_add_right h2).mp h1
    exact Nat.dvd_antisymm hgcd_dvd_p hp_dvd_gcd
  have hseq_k : rowlandSeq (n₁ + k) = 3 * (n₁ + k) := by
    rw [hnk_pred, rowlandSeq_succ _ (by omega), hprev]
    have hgcd_eq : Nat.gcd (n₁ + (k - 1) + 1) (3 * n₁ + (k - 1)) = p := by
      rw [← hnk_pred]
      have h1 := rowlandDiff_succ (n₁ + (k - 1)) (by omega)
      rw [← hnk_pred, hprev] at h1
      rw [← h1]
      exact hdiff_k
    rw [hgcd_eq]
    omega
  refine ⟨hk_pos, hseq_k, ?_⟩
  intro j hj1 hjk
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact Or.inr (hdiff_k.symm ▸ hp_prime)
  · exact Or.inl ((hprefix j hlt).2 hj1)

private def milestone : ℕ → ℕ
  | 0 => 3
  | t + 1 =>
    let n := milestone t
    n + ((2 * n - 1).minFac - 1) / 2

private lemma milestone_spec (t : ℕ) :
    3 + t ≤ milestone t ∧
    rowlandSeq (milestone t) = 3 * milestone t ∧
    ∀ n, 2 ≤ n → n ≤ milestone t → rowlandDiff n = 1 ∨ (rowlandDiff n).Prime := by
  induction t with
  | zero =>
    refine ⟨le_refl 3, by decide, ?_⟩
    intro n h2 h3
    dsimp only [milestone] at h3
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl <;> exact Or.inl (by decide)
  | succ t ih =>
    rcases ih with ⟨hge, hseq, hall⟩
    have hblock := rowland_step_block (milestone t) (by omega) hseq
    rcases hblock with ⟨hk_pos, hseq', hrange⟩
    change 3 + (t + 1) ≤ milestone t + ((2 * milestone t - 1).minFac - 1) / 2 ∧
      rowlandSeq (milestone t + ((2 * milestone t - 1).minFac - 1) / 2) =
        3 * (milestone t + ((2 * milestone t - 1).minFac - 1) / 2) ∧
      ∀ n, 2 ≤ n → n ≤ milestone t + ((2 * milestone t - 1).minFac - 1) / 2 →
        rowlandDiff n = 1 ∨ (rowlandDiff n).Prime
    refine ⟨by omega, hseq', ?_⟩
    intro n h2 hle
    by_cases hlt : n ≤ milestone t
    · exact hall n h2 hlt
    · have hsub : n = milestone t + (n - milestone t) := by omega
      rw [hsub]
      exact hrange (n - milestone t) (by omega) (by omega)

/--
Rowland's theorem (2008): for every $n \ge 2$, the step $d(n) = a(n) - a(n - 1)$ equals $1$ or is
prime.
-/
theorem rowland_diff_eq_one_or_prime {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = 1 ∨ (rowlandDiff n).Prime := by
  rcases milestone_spec n with ⟨hge, _, hall⟩
  exact hall n hn (by omega)

end RowlandSequence
