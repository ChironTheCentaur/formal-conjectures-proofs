/-
Copyright 2025 The Formal Conjectures Authors.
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

public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Selfridge's Theorem on Integer Complexity of Powers of 3 (MathOverflow 75792)

Proves `Mathoverflow75792.complexity_three_pow`: for every `n > 0`, the Mahler–Popken integer
complexity of `3 ^ n` is `3 * n`.
-/

@[expose] public section

namespace Mathoverflow75792

/-- The inductively defined predicate that `m` is reachable in `n` steps. -/
inductive Reachable : ℕ → ℕ → Prop
  | one : Reachable 1 1
  | add {m n a b} : Reachable m a → Reachable n b → Reachable (m + n) (a + b)
  | mul {m n a b} : Reachable m a → Reachable n b → Reachable (m * n) (a + b)

theorem Reachable.self (n : ℕ) (hn : 0 < n) : Reachable n n :=
  Nat.le_induction .one (fun _ _ ih ↦ .add ih .one) n hn

theorem not_reachable_zero_fst (n : ℕ) : ¬ Reachable 0 n := by
  intro h; generalize hm : 0 = m at h; induction h with
  | one => exact absurd hm (by decide)
  | add h₁ h₂ ih₁ _ =>
    rw [eq_comm, Nat.add_eq_zero_iff] at hm
    exact ih₁ hm.1.symm
  | mul h₁ h₂ ih₁ ih₂ =>
    rw [eq_comm, Nat.mul_eq_zero] at hm
    rcases hm with h | h
    · exact ih₁ h.symm
    · exact ih₂ h.symm

theorem not_reachable_zero_snd (m : ℕ) : ¬ Reachable m 0 := by
  intro h; generalize hn : 0 = n at h; induction h with
  | one => exact absurd hn (by decide)
  | add h₁ h₂ ih₁ _ =>
    rw [eq_comm, Nat.add_eq_zero_iff] at hn
    exact ih₁ hn.1.symm
  | mul h₁ h₂ ih₁ _ =>
    rw [eq_comm, Nat.add_eq_zero_iff] at hn
    exact ih₁ hn.1.symm

theorem Reachable.dec {m n : ℕ} (h : Reachable m n) :
    ∃ m' n', m' + 1 = m ∧ n' + 1 = n := by
  obtain _ | m := m
  · exact absurd h (not_reachable_zero_fst _)
  obtain _ | n := n
  · exact absurd h (not_reachable_zero_snd _)
  exact ⟨_, _, rfl, rfl⟩

theorem Reachable.le {m n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (hm : Reachable m n₁) : Reachable m n₂ := by
  induction hn with
  | refl => exact hm
  | step _ ih => convert ih.mul .one; simp

theorem reachable_iff_of_two_le (m n : ℕ) (hm : 2 ≤ m) :
    Reachable m n ↔ ∃ m₁, ∃ _ : m₁ < m, ∃ m₂, ∃ _ : m₂ < m, ∃ n₁, ∃ _ : n₁ < n, ∃ n₂, ∃ _ : n₂ < n,
      n₁ + n₂ = n ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧ (m₁ + m₂ = m ∨ m₁ * m₂ = m) := by
  refine ⟨fun hmn ↦ ?_, fun ⟨m₁, _, m₂, _, n₁, _, n₂, _, h₁, h₂, h₃, h₄⟩ ↦
    h₁ ▸ h₄.casesOn (· ▸ .add h₂ h₃) (· ▸ .mul h₂ h₃)⟩
  induction hmn with
  | one => exact absurd hm (by decide)
  | @add m₃ m₄ n₃ n₄ h₁ h₂ _ _ =>
      obtain ⟨m₃, n₃, rfl, rfl⟩ := h₁.dec
      obtain ⟨m₄, n₄, rfl, rfl⟩ := h₂.dec
      refine ⟨m₃ + 1, ?_, m₄ + 1, ?_, n₃ + 1, ?_, n₄ + 1, ?_, rfl, h₁, h₂, .inl rfl⟩ <;> omega
  | @mul m₃ m₄ n₃ n₄ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨m₃, n₃, rfl, rfl⟩ := h₁.dec
      obtain ⟨m₄, n₄, rfl, rfl⟩ := h₂.dec
      obtain _ | m₃ := m₃
      · obtain ⟨m₅, hm₅, m₆, hm₆, n₅, hn₅, n₆, hn₆, h₃, h₄, h₅, h₆⟩ := ih₂ (by omega)
        refine ⟨m₅, ?_, m₆, ?_, n₅ + n₃ + 1, ?_, n₆, ?_, by rw [← h₃]; ring, h₄.le ?_, h₅, ?_⟩
        all_goals omega
      obtain _ | m₄ := m₄
      · obtain ⟨m₅, hm₅, m₆, hm₆, n₅, hn₅, n₆, hn₆, h₃, h₄, h₅, h₆⟩ := ih₁ (by omega)
        refine ⟨m₅, ?_, m₆, ?_, n₅, ?_, n₆ + n₄ + 1, ?_, by rw [← h₃]; ring, h₄, h₅.le ?_, ?_⟩
        all_goals omega
      refine ⟨m₃ + 2, ?_, m₄ + 2, ?_, _, ?_, _, ?_, rfl, h₁, h₂, .inr rfl⟩
      · refine (Nat.lt_mul_iff_one_lt_right ?_).2 ?_ <;> omega
      · refine (Nat.lt_mul_iff_one_lt_left ?_).2 ?_ <;> omega
      all_goals omega

def Reachable.decAux : ∀ (f m n : ℕ), m ≤ f → Decidable (Reachable m n)
  |     _,     0,     n,  _ => isFalse (not_reachable_zero_fst n)
  |     _,     1,     0,  _ => isFalse (not_reachable_zero_snd 1)
  |     _,     1, n + 1,  _ => isTrue (Reachable.one.le (Nat.succ_le_succ (Nat.zero_le n)))
  |     0, m + 2,     _, hf => absurd hf (Nat.not_succ_le_zero (m + 1))
  | f + 1, m + 2,     n, hf =>
      let d : ∀ {m₁} (_ : m₁ < m + 2) {n}, Decidable (Reachable m₁ n) :=
        fun hm₁ ↦ Reachable.decAux f _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm₁ hf))
      @decidable_of_iff' _ _ (reachable_iff_of_two_le (m + 2) n (Nat.le_add_left 2 m))
        (Nat.decidableExistsLT' (I := fun _ hm₁ ↦
          Nat.decidableExistsLT' (I := fun _ hm₂ ↦
            Nat.decidableExistsLT' (I := fun _ _ ↦
              Nat.decidableExistsLT' (I := fun _ _ ↦
                instDecidableAnd (dp := instDecidableEqNat _ _)
                  (dq := instDecidableAnd (dp := d hm₁)
                    (dq := instDecidableAnd (dp := d hm₂)
                      (dq := instDecidableOr (dp := instDecidableEqNat _ _)
                        (dq := instDecidableEqNat _ _)))))))))
  termination_by structural f => f

instance Reachable.decide (m n : ℕ) : Decidable (Reachable m n) := Reachable.decAux m m n le_rfl

/--
The [(Mahler-Popken) complexity of `n`](https://en.wikipedia.org/wiki/Integer_complexity):
the minimum number of `1`s needed to express a given number using only addition and
multiplication. E.g. `2 = 1 + 1`, so `complexity 2 = 2`.
-/
def complexity (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else Nat.find ⟨n, Reachable.self n <| n.pos_of_ne_zero h⟩

private theorem Reachable.complexity_le {m n : ℕ} (h : Reachable m n) : complexity m ≤ n := by
  unfold complexity
  split_ifs with h'
  · subst h'; exact absurd h (not_reachable_zero_fst n)
  exact Nat.find_min' _ h

private theorem Reachable.complexity_eq {m n : ℕ} (h : Reachable m n)
    (min : ∀ n' < n, ¬ Reachable m n') : complexity m = n := by
  refine le_antisymm h.complexity_le ?_
  unfold complexity
  split_ifs with h'
  · subst h'; exact absurd h (not_reachable_zero_fst n)
  exact (Nat.le_find_iff _ _).2 min

private theorem Reachable.pow (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Reachable (m ^ n) (m * n) := by
  induction hn with
  | refl => convert Reachable.self m hm <;> simp
  | step _ ih => exact .mul ih (.self m hm)

private lemma add_cube_le_three_pow {m₁ m₂ a b : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ha : 0 < a) (hb : 0 < b)
    (h₁ : m₁ ^ 3 ≤ 3 ^ a) (h₂ : m₂ ^ 3 ≤ 3 ^ b) :
    (m₁ + m₂) ^ 3 ≤ 3 ^ (a + b) := by
  by_cases hge : 2 ≤ m₁ ∧ 2 ≤ m₂
  · have hsum : m₁ + m₂ ≤ m₁ * m₂ := by nlinarith
    calc (m₁ + m₂) ^ 3 ≤ (m₁ * m₂) ^ 3 := Nat.pow_le_pow_left hsum 3
      _ = m₁ ^ 3 * m₂ ^ 3 := mul_pow m₁ m₂ 3
      _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul h₁ h₂
      _ = 3 ^ (a + b) := (pow_add 3 a b).symm
  · have hcase : ∀ {x y p q : ℕ}, x = 1 → 0 < y → 0 < p → 0 < q →
        y ^ 3 ≤ 3 ^ q → (x + y) ^ 3 ≤ 3 ^ (p + q) := by
      intro x y p q hx hy hp hq hyq
      subst hx
      rcases lt_or_ge y 3 with hy3 | hy3
      · interval_cases y
        · have h2 : 2 ≤ p + q := by omega
          calc (1 + 1) ^ 3 = 8 := by norm_num
            _ ≤ 3 ^ 2 := by norm_num
            _ ≤ 3 ^ (p + q) := Nat.pow_le_pow_right (by omega) h2
        · have hq2 : 2 ≤ q := by
            by_contra hlt
            have hq1 : q = 1 := by omega
            subst hq1
            norm_num at hyq
          have h3 : 3 ≤ p + q := by omega
          calc (1 + 2) ^ 3 = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ (p + q) := Nat.pow_le_pow_right (by omega) h3
      · have h3y : (1 + y) ^ 3 ≤ 3 * y ^ 3 := by
          have hy2 : 9 ≤ y ^ 2 := by nlinarith
          have h1 : (1 + y) ^ 3 = y ^ 3 + 3 * y ^ 2 + 3 * y + 1 := by ring
          have h2 : 3 * y ^ 2 + 3 * y + 1 ≤ 2 * y ^ 3 := by nlinarith
          omega
        have h3p : 3 ≤ 3 ^ p := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < 3) hp
        calc (1 + y) ^ 3 ≤ 3 * y ^ 3 := h3y
          _ ≤ 3 ^ p * 3 ^ q := Nat.mul_le_mul h3p hyq
          _ = 3 ^ (p + q) := (pow_add 3 p q).symm
    rcases not_and_or.mp hge with h1 | h2
    · exact hcase (by omega) hm₂ ha hb h₂
    · rw [add_comm m₁ m₂, add_comm a b]
      exact hcase (by omega) hm₁ hb ha h₁

private theorem reachable_cube_le_three_pow {m k : ℕ} (h : Reachable m k) : m ^ 3 ≤ 3 ^ k := by
  induction h with
  | one => norm_num
  | mul _ _ ih₁ ih₂ =>
    calc _ = _ ^ 3 * _ ^ 3 := mul_pow _ _ 3
      _ ≤ 3 ^ _ * 3 ^ _ := Nat.mul_le_mul ih₁ ih₂
      _ = 3 ^ (_ + _) := (pow_add 3 _ _).symm
  | add h₁ h₂ ih₁ ih₂ =>
    obtain ⟨m₁', a', rfl, rfl⟩ := h₁.dec
    obtain ⟨m₂', b', rfl, rfl⟩ := h₂.dec
    exact add_cube_le_three_pow (Nat.succ_pos _) (Nat.succ_pos _)
      (Nat.succ_pos _) (Nat.succ_pos _) ih₁ ih₂

/-- Is `3n` the complexity of `3^n` for `0 < n`? Answer: Yes, by John Selfridge.

Reference: https://arxiv.org/abs/1207.4841
-/
theorem complexity_three_pow : ∀ n : ℕ, 0 < n → complexity (3 ^ n) = 3 * n := by
  intro n hn
  refine (Reachable.pow 3 n (by omega) hn).complexity_eq fun k hk hreach => ?_
  have hle := reachable_cube_le_three_pow hreach
  rw [← pow_mul, mul_comm n 3] at hle
  have hlt : 3 ^ k < 3 ^ (3 * n) := Nat.pow_lt_pow_right (by omega) hk
  omega


end Mathoverflow75792
