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

theorem not_reachable_zero_fst (n : ℕ) : ¬ Reachable 0 n :=
  fun h =>
    @Reachable.rec (fun m _ _ => m = 0 → False)
      (fun h1 => Nat.noConfusion h1)
      (fun _ _ ih₁ _ hm => ih₁ (Nat.add_eq_zero_iff.mp hm).1)
      (fun _ _ ih₁ ih₂ hm => (Nat.mul_eq_zero.mp hm).elim ih₁ ih₂)
      0 n h rfl

theorem not_reachable_zero_snd (m : ℕ) : ¬ Reachable m 0 :=
  fun h =>
    @Reachable.rec (fun _ n _ => n = 0 → False)
      (fun h1 => Nat.noConfusion h1)
      (fun _ _ ih₁ _ hn => ih₁ (Nat.add_eq_zero_iff.mp hn).1)
      (fun _ _ ih₁ _ hn => ih₁ (Nat.add_eq_zero_iff.mp hn).1)
      m 0 h rfl

theorem Reachable.dec {m n : ℕ} (h : Reachable m n) :
    ∃ m' n', m' + 1 = m ∧ n' + 1 = n :=
  Nat.casesOn (motive := fun m => Reachable m n → ∃ m' n', m' + 1 = m ∧ n' + 1 = n) m
    (fun h0 => False.elim (not_reachable_zero_fst n h0))
    (fun m' hm =>
      Nat.casesOn
        (motive := fun n => Reachable (m' + 1) n → ∃ m'' n', m'' + 1 = m' + 1 ∧ n' + 1 = n) n
        (fun h0 => False.elim (not_reachable_zero_snd (m' + 1) h0))
        (fun n' _ => ⟨m', n', rfl, rfl⟩) hm)
    h

theorem Reachable.le {m n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (hm : Reachable m n₁) : Reachable m n₂ :=
  @Nat.le.rec n₁ (fun n₂ _ => Reachable m n₂) hm
    (fun _ ih => Nat.mul_one m ▸ ih.mul .one) n₂ hn

theorem reachable_iff_of_two_le (m n : ℕ) (hm : 2 ≤ m) :
    Reachable m n ↔ ∃ m₁, ∃ _ : m₁ < m, ∃ m₂, ∃ _ : m₂ < m, ∃ n₁, ∃ _ : n₁ < n, ∃ n₂,
      ∃ _ : n₂ < n, n₁ + n₂ = n ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧
      (m₁ + m₂ = m ∨ m₁ * m₂ = m) :=
  ⟨fun hmn =>
    @Reachable.rec
      (fun m n _ => 2 ≤ m →
        ∃ m₁, ∃ _ : m₁ < m, ∃ m₂, ∃ _ : m₂ < m, ∃ n₁, ∃ _ : n₁ < n, ∃ n₂,
          ∃ _ : n₂ < n, n₁ + n₂ = n ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧
          (m₁ + m₂ = m ∨ m₁ * m₂ = m))
      (fun h2 => False.elim (Nat.not_succ_le_self 1 h2))
      (fun {m₃ m₄ n₃ n₄} h₁ h₂ _ _ _ =>
        Exists.elim h₁.dec fun m₃' h => Exists.elim h fun n₃' hmn₃ =>
        Exists.elim h₂.dec fun m₄' h => Exists.elim h fun n₄' hmn₄ =>
          ⟨m₃, hmn₄.1 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos m₄'),
           m₄, hmn₃.1 ▸ Nat.lt_add_of_pos_left (Nat.succ_pos m₃'),
           n₃, hmn₄.2 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos n₄'),
           n₄, hmn₃.2 ▸ Nat.lt_add_of_pos_left (Nat.succ_pos n₃'),
           rfl, h₁, h₂, Or.inl rfl⟩)
      (fun {m₃ m₄ n₃ n₄} h₁ h₂ ih₁ ih₂ h2 =>
        Exists.elim h₁.dec fun m₃' h => Exists.elim h fun n₃' hmn₃ =>
        Exists.elim h₂.dec fun m₄' h => Exists.elim h fun n₄' hmn₄ =>
          Nat.casesOn
            (motive := fun m₃' => m₃' + 1 = m₃ →
              ∃ m₁, ∃ _ : m₁ < m₃ * m₄, ∃ m₂, ∃ _ : m₂ < m₃ * m₄,
                ∃ n₁, ∃ _ : n₁ < n₃ + n₄, ∃ n₂, ∃ _ : n₂ < n₃ + n₄,
                  n₁ + n₂ = n₃ + n₄ ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧
                  (m₁ + m₂ = m₃ * m₄ ∨ m₁ * m₂ = m₃ * m₄))
            m₃'
            (fun hm₃0 =>
              have hm31 : m₃ = 1 := hm₃0.symm
              have hm4_eq : m₃ * m₄ = m₄ := hm31.symm ▸ Nat.one_mul m₄
              have h2' : 2 ≤ m₄ := hm4_eq ▸ h2
              Exists.elim (ih₂ h2') fun m₅ h => Exists.elim h fun hm₅ h =>
              Exists.elim h fun m₆ h => Exists.elim h fun hm₆ h =>
              Exists.elim h fun n₅ h => Exists.elim h fun hn₅ h =>
              Exists.elim h fun n₆ h => Exists.elim h fun hn₆ hr =>
                have hn_pos : 0 < n₃ := hmn₃.2 ▸ Nat.succ_pos n₃'
                ⟨m₅, hm4_eq.symm ▸ hm₅, m₆, hm4_eq.symm ▸ hm₆,
                 n₃ + n₅, Nat.add_lt_add_left hn₅ n₃,
                 n₆, Nat.lt_trans hn₆ (Nat.lt_add_of_pos_left hn_pos),
                 (Nat.add_assoc n₃ n₅ n₆).trans (congrArg (n₃ + ·) hr.1),
                 hr.2.1.le (Nat.le_add_left n₅ n₃), hr.2.2.1, hm4_eq.symm ▸ hr.2.2.2⟩)
            (fun m₃'' hm₃s =>
              Nat.casesOn
                (motive := fun m₄' => m₄' + 1 = m₄ →
                  ∃ m₁, ∃ _ : m₁ < m₃ * m₄, ∃ m₂, ∃ _ : m₂ < m₃ * m₄,
                    ∃ n₁, ∃ _ : n₁ < n₃ + n₄, ∃ n₂, ∃ _ : n₂ < n₃ + n₄,
                      n₁ + n₂ = n₃ + n₄ ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧
                      (m₁ + m₂ = m₃ * m₄ ∨ m₁ * m₂ = m₃ * m₄))
                m₄'
                (fun hm₄0 =>
                  have hm41 : m₄ = 1 := hm₄0.symm
                  have hm3_eq : m₃ * m₄ = m₃ := hm41.symm ▸ Nat.mul_one m₃
                  have h2' : 2 ≤ m₃ := hm3_eq ▸ h2
                  Exists.elim (ih₁ h2') fun m₅ h => Exists.elim h fun hm₅ h =>
                  Exists.elim h fun m₆ h => Exists.elim h fun hm₆ h =>
                  Exists.elim h fun n₅ h => Exists.elim h fun hn₅ h =>
                  Exists.elim h fun n₆ h => Exists.elim h fun hn₆ hr =>
                    have hn_pos : 0 < n₄ := hmn₄.2 ▸ Nat.succ_pos n₄'
                    ⟨m₅, hm3_eq.symm ▸ hm₅, m₆, hm3_eq.symm ▸ hm₆,
                     n₅, Nat.lt_trans hn₅ (Nat.lt_add_of_pos_right hn_pos),
                     n₆ + n₄, Nat.add_lt_add_right hn₆ n₄,
                     (Nat.add_assoc n₅ n₆ n₄).symm.trans (congrArg (· + n₄) hr.1),
                     hr.2.1, hr.2.2.1.le (Nat.le_add_right n₆ n₄), hm3_eq.symm ▸ hr.2.2.2⟩)
                (fun m₄'' hm₄s =>
                  have hm3_pos : 0 < m₃ := hm₃s ▸ Nat.succ_pos (m₃'' + 1)
                  have hm4_pos : 0 < m₄ := hm₄s ▸ Nat.succ_pos (m₄'' + 1)
                  have hm3_gt1 : 1 < m₃ := hm₃s ▸ Nat.succ_lt_succ (Nat.succ_pos m₃'')
                  have hm4_gt1 : 1 < m₄ := hm₄s ▸ Nat.succ_lt_succ (Nat.succ_pos m₄'')
                  ⟨m₃, (Nat.lt_mul_iff_one_lt_right hm3_pos).2 hm4_gt1,
                   m₄, (Nat.lt_mul_iff_one_lt_left hm4_pos).2 hm3_gt1,
                   n₃, hmn₄.2 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos n₄'),
                   n₄, hmn₃.2 ▸ Nat.lt_add_of_pos_left (Nat.succ_pos n₃'),
                   rfl, h₁, h₂, Or.inr rfl⟩)
                hmn₄.1)
            hmn₃.1)
      m n hmn hm,
   fun h =>
     Exists.elim h fun _ h => Exists.elim h fun _ h =>
     Exists.elim h fun _ h => Exists.elim h fun _ h =>
     Exists.elim h fun _ h => Exists.elim h fun _ h =>
     Exists.elim h fun _ h => Exists.elim h fun _ hr =>
       hr.1 ▸ hr.2.2.2.casesOn (· ▸ .add hr.2.1 hr.2.2.1) (· ▸ .mul hr.2.1 hr.2.2.1)⟩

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

/-- **Selfridge's general integer-complexity lower bound:** For every positive integer `m`,
`m ^ 3 ≤ 3 ^ complexity m` (equivalently `3 log_3 m ≤ complexity m`). -/
theorem selfridge_lower_bound (m : ℕ) (hm : 0 < m) : m ^ 3 ≤ 3 ^ complexity m := by
  have hne : m ≠ 0 := Nat.ne_of_gt hm
  have hreach : Reachable m (complexity m) := by
    unfold complexity
    rw [dite_eq_right hne]
    exact Nat.find_spec ⟨m, Reachable.self m hm⟩
  exact reachable_cube_le_three_pow hreach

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
