/-
Erdős Problem 455 (Richter's liminf bound), ported for formal-conjectures-proofs.

The statement of `Erdos455.erdos_455.variants.liminf` and its docstring are from
`google-deepmind/formal-conjectures` @ 5df6107b116f (Copyright 2026 The Formal Conjectures
Authors, Apache License 2.0).

The proof is from BeaconLight-Research/palomar-erdos-455 (rev 95e347c7eed8), used under the
MIT License, whose notice follows.

MIT License

Copyright (c) 2026 Drew Garman / BeaconLight Research

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Finiteness
public import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 455: Richter's lower bound (`erdos_455.variants.liminf`)

Statement copied verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/455.lean` (Apache-2.0); the `@[category ...]` attribute is dropped.

*References:*
- [erdosproblems.com/455](https://www.erdosproblems.com/455)
- [Ri76] Richter, Bernd, Über die Monotonie von Differenzenfolgen. Acta Arith. (1976), 225-227.

## Provenance

The proof is ported unchanged from `BeaconLight-Research/palomar-erdos-455`
(`Erdos455.lean`, rev `95e347c7eed8`, MIT License, Copyright (c) 2026 Drew Garman /
BeaconLight Research; notice reproduced at the top of this file). It already targets
Lean `v4.35.0` with the Mathlib revision pinned by this repository.

## Proof outline

Write `gap q n = q (n+1) - q n`; the hypothesis makes it monotone.
* `run_bound`: equal gaps `t` at `a ≤ b` force `q a, q a + t, …` to be primes in arithmetic
  progression, so for a prime `p ∤ t` the run has length `< p - 2` once `q a > p`
  (and `< 2p` always).
* `gap_growth`: counting indices `12 ≤ k ≤ n` by their gap, split over multiples of
  `2, 6, 30, 210, 2310` (`sum_step`), with a Bertrand tail (`tail_bound`) beyond `11`,
  gives `4n ≤ 5·gap q n + 48`.
* Summing: `2n² ≤ 5 q n + 50 n`, so `q n / n² ≥ 3/8 > 0.352` for `n ≥ 400`.
-/

@[expose] public section

open Filter ENNReal Finset
open scoped NNReal

namespace Erdos455

private def gap (q : ℕ → ℕ) (n : ℕ) := q (n + 1) - q n

private theorem hits_multiple {p t : ℕ} (hp : p.Prime) (ht : ¬ p ∣ t) (a : ℕ) :
    ∃ j < p, p ∣ a + j * t := by
  let : Fact p.Prime := ⟨hp⟩
  let x := -(a : ZMod p) / (t : ZMod p)
  refine ⟨x.val, x.val_lt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  have ht' : (t : ZMod p) ≠ 0 := fun h => ht ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simp [x, ht']

/-- Equal gaps at the ends force an arithmetic progression all the way through
the term following the last gap. -/
private theorem progression {q : ℕ → ℕ} (hq : StrictMono q) (hm : Monotone (gap q))
    {a b t : ℕ} (ha : gap q a = t) (hb : gap q b = t) {j : ℕ} (hj : a + j ≤ b + 1) :
    q (a + j) = q a + j * t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hab : a + j ≤ b := by omega
    have hi := ih (by omega)
    have hg : gap q (a + j) = t :=
      le_antisymm ((hm hab).trans_eq hb) (ha ▸ hm (Nat.le_add_right a j))
    have hle := (hq (Nat.lt_succ_self (a + j))).le
    calc
      q (a + (j + 1)) = q (a + j) + gap q (a + j) := (Nat.add_sub_of_le hle).symm
      _ = _ := by rw [hg, hi, Nat.succ_mul, Nat.add_assoc]

/-- A prime missing from the common gap bounds the length of a constant run.
Once the first term exceeds the prime, the first complete residue cycle suffices. -/
private theorem run_bound {q : ℕ → ℕ} (hq : StrictMono q) (hm : Monotone (gap q))
    (hprime : ∀ n, (q n).Prime) {a b t p : ℕ} (ha : gap q a = t) (hb : gap q b = t)
    (hp : p.Prime) (ht : ¬ p ∣ t) :
    b < a + (if p < q a then p - 2 else 2 * p) := by
  obtain ⟨j, hj, hd⟩ := hits_multiple hp ht (q a)
  have miss (i : ℕ) (hi : p ∣ q a + i * t) (hlt : p < q (a + i)) : b + 1 < a + i := by
    by_contra! h
    rw [← progression hq hm ha hb h] at hi
    rcases (hprime _).eq_one_or_self_of_dvd p hi with he | he <;> have := hp.two_le <;> omega
  split_ifs with h
  · have := miss j hd (h.trans_le (hq.monotone (Nat.le_add_right a j)))
    omega
  · have hd' : p ∣ q a + (j + p) * t := by
      rw [add_mul, ← Nat.add_assoc]
      exact dvd_add hd (dvd_mul_right _ _)
    have hlt : p < q (a + (j + p)) := by
      have hbase := (hprime 0).two_le
      have hinc := hq.add_le_nat (n := 0) (a + (j + p))
      rw [Nat.add_zero] at hinc
      omega
    have := miss (j + p) hd' hlt
    omega

private def weight (q : ℕ → ℕ) (n t : ℕ) :=
  ((Icc 12 n).filter fun k => gap q k = t).card

private theorem weight_bound {q : ℕ → ℕ} (hq : StrictMono q) (hm : Monotone (gap q))
    (hprime : ∀ n, (q n).Prime) {t p : ℕ} (hp : p.Prime) (ht : ¬ p ∣ t) (n : ℕ) :
    weight q n t ≤ (if p ≤ 11 then p - 2 else 2 * p) := by
  let s := (Icc 12 n).filter fun k => gap q k = t
  change s.card ≤ _
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha := mem_filter.mp (s.min'_mem hs)
    have hstart := (mem_Icc.mp ha.1).1
    change 12 ≤ a at hstart
    have hqa : a ≤ q a := hq.id_le a
    let B := if p ≤ 11 then p - 2 else 2 * p
    have sub : s ⊆ Ico a (a + B) := by
      intro b hb
      refine mem_Ico.mpr ⟨s.min'_le b hb, ?_⟩
      have h := run_bound (a := a) hq hm hprime ha.2 (mem_filter.mp hb).2 hp ht
      change b < a + B
      dsimp only [B]
      split_ifs at * <;> omega
    exact (card_le_card sub).trans (by simp [Nat.card_Ico, B])
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Split a sum at the multiples of a prime, charging at most a fixed amount
for each argument outside those multiples. -/
private theorem sum_step (w : ℕ → ℕ) {p b : ℕ} (h : ∀ i, ¬ p ∣ i → w i ≤ b) (N : ℕ) :
    ∑ i ∈ Icc 1 N, w i ≤ N * b + ∑ i ∈ Icc 1 (N / p), w (p * i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), Nat.succ_mul]
    by_cases hd : p ∣ N + 1
    · have he := Nat.mul_div_cancel' hd
      rw [Nat.succ_div_of_dvd hd] at he ⊢
      rw [sum_Icc_succ_top (show 1 ≤ N / p + 1 from Nat.succ_le_succ (Nat.zero_le _)), he]
      omega
    · rw [Nat.succ_div_of_not_dvd hd]
      have := h _ hd
      omega

/-- Bertrand's postulate controls the remaining multiples. Passing from a
prime to the next one at most doubles the run bound and divides the number
of candidate gaps by at least four. -/
private theorem tail_bound (N p : ℕ) (w : ℕ → ℕ) (hp : p.Prime) (hfour : 4 ≤ p)
    (hw : ∀ l, l.Prime → p ≤ l → ∀ i, ¬ l ∣ i → w i ≤ 2 * l) :
    ∑ i ∈ Icc 1 N, w i ≤ 4 * p * N := by
  induction N using Nat.strong_induction_on generalizing p w with
  | h N ih =>
    by_cases hn : N = 0
    · simp [hn]
    obtain ⟨r, hr, hpr, hrle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have hrec := ih (N / p) (Nat.div_lt_self (by omega) (by omega)) r (fun i => w (p * i))
      hr (by omega) (by
        intro l hl hrl i hi
        apply hw l hl (by omega)
        rw [hl.dvd_mul]
        exact not_or.mpr ⟨fun h => (Nat.le_of_dvd hp.pos h).not_gt (by omega), hi⟩)
    have hbudget : 4 * r ≤ 2 * p * p := by nlinarith
    calc
      _ ≤ N * (2 * p) + ∑ i ∈ Icc 1 (N / p), w (p * i) := sum_step w (hw p hp le_rfl) N
      _ ≤ N * (2 * p) + 4 * r * (N / p) := Nat.add_le_add_left hrec _
      _ ≤ N * (2 * p) + 2 * p * (p * (N / p)) := by
        rw [← mul_assoc (2 * p)]
        gcongr
      _ ≤ N * (2 * p) + 2 * p * N := by gcongr; exact Nat.mul_div_le _ _
      _ = _ := by ring

private def mass (w : ℕ → ℕ) (M D : ℕ) := ∑ i ∈ Icc 1 (D / M), w (M * i)

private theorem mass_step (w : ℕ → ℕ) {M p b : ℕ} (D : ℕ)
    (h : ∀ i, ¬ p ∣ i → w (M * i) ≤ b) :
    mass w M D ≤ D / M * b + mass w (M * p) D := by
  simpa only [mass, Nat.div_div_eq_div_mul, Nat.mul_assoc] using
    sum_step (fun i => w (M * i)) h (D / M)

/-- Counting the gaps in the successive classes of multiples of
2, 6, 30, 210, and 2310 gives a linear lower bound for the last gap. -/
private theorem gap_growth {q : ℕ → ℕ} (hq : StrictMono q) (hm : Monotone (gap q))
    (hprime : ∀ n, (q n).Prime) (n : ℕ) : 4 * n ≤ 5 * gap q n + 48 := by
  let D := gap q n
  let w := weight q n
  have count : n + 1 - 12 = mass w 1 D := by
    rw [← Nat.card_Icc, mass, Nat.div_one]
    simp only [Nat.one_mul]
    apply card_eq_sum_card_fiberwise
    intro k hk
    obtain ⟨_, hkn⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hq (Nat.lt_succ_self k)), hm hkn⟩
  have heven : ∀ i, ¬ 2 ∣ i → w (1 * i) ≤ 0 := by
    intro i hi
    simp only [one_mul, w, weight, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro k hk heq
    have hk' := (mem_Icc.mp hk).1
    have h₁ : k ≤ q k := hq.id_le k
    have h₂ : q k < q (k + 1) := hq (Nat.lt_succ_self k)
    obtain ⟨u, hu⟩ := (hprime k).odd_of_ne_two (by omega)
    obtain ⟨v, hv⟩ := (hprime (k + 1)).odd_of_ne_two (by omega)
    apply hi
    refine ⟨v - u, ?_⟩
    unfold gap at heq
    omega
  have step (M p : ℕ) (hp : p.Prime) (hsmall : p ≤ 11) (hcop : ¬ p ∣ M) :
      mass w M D ≤ D / M * (p - 2) + mass w (M * p) D := by
    apply mass_step
    intro i hi
    simpa only [ite_eq_left hsmall] using weight_bound hq hm hprime hp
      (mt hp.dvd_mul.mp (not_or.mpr ⟨hcop, hi⟩)) n
  have s₀ := mass_step w D heven
  have s₁ := step 2 3 (by decide) (by decide) (by decide)
  have s₂ := step 6 5 (by decide) (by decide) (by decide)
  have s₃ := step 30 7 (by decide) (by decide) (by decide)
  have s₄ := step 210 11 (by decide) (by decide) (by decide)
  have tail : mass w 2310 D ≤ 4 * 13 * (D / 2310) := by
    apply tail_bound _ _ _ (by decide) (by decide)
    intro l hl hl' i hi
    have hcop : ¬ l ∣ 2310 := by
      intro hd
      have := hl.dvd_factorial.mp (hd.trans (show 2310 ∣ Nat.factorial 11 by decide))
      omega
    simpa only [ite_eq_right (show ¬ l ≤ 11 by omega)] using weight_bound hq hm hprime hl
      (mt hl.dvd_mul.mp (not_or.mpr ⟨hcop, hi⟩)) n
  norm_num only [Nat.reduceMul, Nat.reduceSub, mul_zero, zero_add] at s₀ s₁ s₂ s₃ s₄ tail
  change 4 * n ≤ 5 * D + 48
  omega

/--  Let `q : ℕ → ℕ` be a strictly increasing sequence of primes such that
`q (n + 2) - q (n + 1) ≥ q (n + 1) - q n`. Then `liminf q n / (n ^ 2) > 0.352`, and this is proved in
[Ri76]. -/
theorem erdos_455.variants.liminf : ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    liminf (fun n : ℕ => (q n : ℝ≥0∞) / n ^ 2) atTop > 0.352 := by
  intro q hq h
  have hm : Monotone (gap q) := monotone_nat_of_le_succ fun k => (h k).2
  have quadratic (n : ℕ) : 2 * n ^ 2 ≤ 5 * q n + 50 * n := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hg := gap_growth hq hm (fun i => (h i).1) k
      have he : q k + gap q k = q (k + 1) :=
        Nat.add_sub_of_le (hq (Nat.lt_succ_self k)).le
      nlinarith
  have eventual : ∀ᶠ n : ℕ in atTop, (3 / 8 : ℝ≥0∞) ≤ (q n : ℝ≥0∞) / n ^ 2 := by
    filter_upwards [eventually_ge_atTop 400] with n hn
    have hsq : 400 * n ≤ n ^ 2 := by nlinarith
    have hb : 3 * n ^ 2 ≤ 8 * q n := by linarith [quadratic n]
    have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    apply (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hn')) (Or.inl (by finiteness))).2
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    apply (ENNReal.div_le_iff (by norm_num) (by finiteness)).2
    rw [mul_comm (q n : ℝ≥0∞)]
    exact_mod_cast hb
  refine lt_of_lt_of_le ?_ (le_liminf_of_le (by isBoundedDefault) eventual)
  change ((0.352 : ℝ≥0) : ℝ≥0∞) < ((3 : ℝ≥0) : ℝ≥0∞) / ((8 : ℝ≥0) : ℝ≥0∞)
  rw [← ENNReal.coe_div (by norm_num)]
  exact_mod_cast (by norm_num : (0.352 : NNReal) < 3 / 8)

end Erdos455
