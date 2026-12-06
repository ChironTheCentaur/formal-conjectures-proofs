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
# Hankel determinants of OEIS A228304 and an auxiliary sequence modulo odd primes

Statements copied verbatim from `google-deepmind/formal-conjectures` @ `3c015386985e`,
`FormalConjectures/OEIS/228304.lean`:

* `OeisA228304.conjecture_1`
* `OeisA228304.conjecture_2`

*References:*
- [A228304](https://oeis.org/A228304)
- [arXiv:2608.11941](https://arxiv.org/abs/2608.11941)
-/

@[expose] public section

namespace OeisA228304

open Matrix

/-- Alternating sum of fourth powers of binomial coefficients:
$$a(n) = \sum_{k=0}^n \binom{n}{k}^4 (-1)^k.$$ -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 4

/-- Auxiliary sequence:
$$c(n) = \sum_{k=0}^n (-1)^k \binom{n}{k}^2 \binom{2k}{k} \binom{2(n-k)}{n-k}.$$ -/
def c (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((2 * k).choose k : ℤ) *
      ((2 * (n - k)).choose (n - k) : ℤ)

private lemma sign_revPerm : ∀ n : ℕ, Equiv.Perm.sign (Fin.revPerm (n := n)) = (-1 : ℤˣ) ^ (n / 2)
  | 0 => by
    have h : (Fin.revPerm (n := 0)) = 1 := Subsingleton.elim _ _
    simp [h]
  | 1 => by
    have h : (Fin.revPerm (n := 1)) = 1 := Subsingleton.elim _ _
    simp [h]
  | n + 2 => by
    let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (Fin.last (n + 1))
    let g : Equiv.Perm (Fin (n + 2)) := τ * Fin.revPerm
    have h0last : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap h0last
    have hg_step : ∀ x : Fin n, g x.succ.castSucc = (Fin.revPerm x).succ.castSucc := by
      intro x
      have hrev : Fin.revPerm x.succ.castSucc = (Fin.revPerm x).succ.castSucc := by
        apply Fin.ext
        simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
        omega
      have hne0 : (Fin.revPerm x).succ.castSucc ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      have hnelast : (Fin.revPerm x).succ.castSucc ≠ Fin.last (n + 1) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hv
        omega
      change τ (Fin.revPerm x.succ.castSucc) = (Fin.revPerm x).succ.castSucc
      rw [hrev]
      exact Equiv.swap_apply_of_ne_of_ne hne0 hnelast
    have hg0 : g 0 = 0 := by
      change τ (Fin.revPerm 0) = 0
      have hrev0 : Fin.revPerm (0 : Fin (n + 2)) = Fin.last (n + 1) := by
        apply Fin.ext; simp [Fin.revPerm_apply]
      rw [hrev0]
      exact Equiv.swap_apply_right 0 (Fin.last (n + 1))
    have hglast : g (Fin.last (n + 1)) = Fin.last (n + 1) := by
      change τ (Fin.revPerm (Fin.last (n + 1))) = Fin.last (n + 1)
      have hrevl : Fin.revPerm (Fin.last (n + 1)) = (0 : Fin (n + 2)) := by
        apply Fin.ext; simp [Fin.revPerm_apply]
      rw [hrevl]
      exact Equiv.swap_apply_left 0 (Fin.last (n + 1))
    have hsign_eq : Equiv.Perm.sign (Fin.revPerm (n := n)) = Equiv.Perm.sign g := by
      refine Equiv.Perm.sign_bij (fun x _ => x.succ.castSucc) ?_ ?_ ?_
      · intro x _ _
        exact (hg_step x).symm
      · intro x₁ x₂ _ _ h
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      · intro y hy
        have hy0 : y ≠ 0 := fun h => hy (by rw [h, hg0])
        have hylast : y ≠ Fin.last (n + 1) := fun h => hy (by rw [h, hglast])
        have hy_gt : 0 < y.val :=
          Nat.pos_of_ne_zero fun h => hy0 (Fin.ext (by rw [h, Fin.val_zero]))
        have hy_lt : y.val < n + 1 := by
          by_contra h
          exact hylast (Fin.ext (by simp; omega))
        let x : Fin n := ⟨y.val - 1, by omega⟩
        have hx_eq : x.succ.castSucc = y := by
          apply Fin.ext
          simp only [Fin.val_castSucc, Fin.val_succ, x]
          omega
        refine ⟨x, ?_, hx_eq⟩
        intro hfx
        apply hy
        rw [← hx_eq, hg_step, hfx]
    have hmul : Equiv.Perm.sign g = -Equiv.Perm.sign (Fin.revPerm (n := n + 2)) := by
      change Equiv.Perm.sign (τ * Fin.revPerm) = _
      rw [map_mul, hτ, neg_one_mul]
    have hih := sign_revPerm n
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [hdiv, pow_succ', neg_one_mul, ← hih, hsign_eq, hmul, neg_neg]

private lemma det_hankel_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (f : ℕ → ZMod p)
    (hzero : ∀ r < p, f (p + r) = 0) :
    (Matrix.of fun i j : Fin p => f (i.val + j.val)).det =
      (-1 : ZMod p) ^ ((p - 1) / 2) * f (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Matrix (Fin p) (Fin p) (ZMod p) := Matrix.of fun i j => f (i.val + j.val)
  let N : Matrix (Fin p) (Fin p) (ZMod p) := M.submatrix id Fin.revPerm
  have hN_ut : N.IsUpperTriangular := by
    intro i j hij
    have hlt : j.val < i.val := hij
    have hsum : i.val + (Fin.revPerm j).val = p + (i.val - j.val - 1) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    have hr : i.val - j.val - 1 < p := by omega
    change f (i.val + (Fin.revPerm j).val) = 0
    rw [hsum]
    exact hzero _ hr
  have hN_det : N.det = f (p - 1) := by
    rw [Matrix.det_of_isUpperTriangular hN_ut]
    have hdiag : ∀ i : Fin p, N i i = f (p - 1) := by
      intro i
      change f (i.val + (Fin.revPerm i).val) = f (p - 1)
      have hsum : i.val + (Fin.revPerm i).val = p - 1 := by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
      rw [hsum]
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ZMod.pow_card (f (p - 1))
  have hperm : N.det = (Equiv.Perm.sign (Fin.revPerm (n := p)) : ZMod p) * M.det :=
    Matrix.det_permute' Fin.revPerm M
  have hodd_p : Odd p := hp.odd_of_ne_two hodd
  have hdiv : p / 2 = (p - 1) / 2 := by
    rcases hodd_p with ⟨m, rfl⟩
    omega
  have hsign : ((Equiv.Perm.sign (Fin.revPerm (n := p)) : ℤ) : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) := by
    rw [sign_revPerm, hdiv]
    push_cast
    rfl
  have hsign_sq : ((-1 : ZMod p) ^ ((p - 1) / 2)) * ((-1 : ZMod p) ^ ((p - 1) / 2)) = 1 := by
    rw [← mul_pow]
    simp
  rw [hN_det, hsign] at hperm
  calc M.det = 1 * M.det := (one_mul _).symm
    _ = ((-1 : ZMod p) ^ ((p - 1) / 2) * (-1 : ZMod p) ^ ((p - 1) / 2)) * M.det := by
      rw [hsign_sq]
    _ = (-1 : ZMod p) ^ ((p - 1) / 2) * (((-1 : ZMod p) ^ ((p - 1) / 2)) * M.det) := by
      rw [mul_assoc]
    _ = (-1 : ZMod p) ^ ((p - 1) / 2) * f (p - 1) := by rw [← hperm]

private lemma choose_pred_prime_zmod {p : ℕ} (hp : p.Prime) :
    ∀ {k : ℕ}, k < p → (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have hih := choose_pred_prime_zmod hp (k := k) (by omega)
    have hpascal : p.choose (k + 1) = (p - 1).choose k + (p - 1).choose (k + 1) := by
      have hp1 : p = (p - 1) + 1 := by
        have := hp.pos
        omega
      conv_lhs => rw [hp1]
      exact Nat.choose_succ_succ (p - 1) k
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk
    have hzero : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hpascal, Nat.cast_add, hih] at hzero
    rw [pow_succ']
    linear_combination hzero

private lemma lucas_zmod {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    ((n.choose k : ℕ) : ZMod p) =
      (((n % p).choose (k % p) : ℕ) : ZMod p) * (((n / p).choose (k / p) : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := n) (k := k)
  rw [← ZMod.intCast_eq_intCast_iff] at h
  simpa using h

private lemma choose_add_prime_lt {p : ℕ} (hp : p.Prime) {r k : ℕ} (hr : r < p) (hk : k < p) :
    (((p + r).choose k : ℕ) : ZMod p) = ((r.choose k : ℕ) : ZMod p) := by
  rw [lucas_zmod hp (p + r) k]
  have h1 : (p + r) % p = r := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  have h2 : (p + r) / p = 1 := by
    rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt hr]
  have h3 : k % p = k := Nat.mod_eq_of_lt hk
  have h4 : k / p = 0 := Nat.div_eq_of_lt hk
  rw [h1, h2, h3, h4]
  simp

private lemma choose_add_prime_add_prime {p : ℕ} (hp : p.Prime) {r t : ℕ} (hr : r < p)
    (ht : t < p) :
    (((p + r).choose (p + t) : ℕ) : ZMod p) = ((r.choose t : ℕ) : ZMod p) := by
  rw [lucas_zmod hp (p + r) (p + t)]
  have h1 : (p + r) % p = r := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  have h2 : (p + r) / p = 1 := by
    rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt hr]
  have h3 : (p + t) % p = t := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt ht]
  have h4 : (p + t) / p = 1 := by
    rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt ht]
  rw [h1, h2, h3, h4]
  simp

private lemma choose_two_mul_eq_zero_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (hk1 : p ≤ 2 * k)
    (hk2 : k < p) :
    (((2 * k).choose k : ℕ) : ZMod p) = 0 := by
  rw [lucas_zmod hp (2 * k) k]
  have hmod : (2 * k) % p = 2 * k - p := by
    have hlt : 2 * k - p < p := by omega
    have heq : 2 * k = p + (2 * k - p) := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  have hkm : k % p = k := Nat.mod_eq_of_lt hk2
  rw [hmod, hkm, Nat.choose_eq_zero_of_lt (by omega)]
  simp

private lemma choose_two_mul_add_prime_zmod {p : ℕ} (hp : p.Prime) {s : ℕ} (hs : s < p) :
    (((2 * (p + s)).choose (p + s) : ℕ) : ZMod p) =
      2 * (((2 * s).choose s : ℕ) : ZMod p) := by
  by_cases h2s : 2 * s < p
  · rw [lucas_zmod hp (2 * (p + s)) (p + s)]
    have hnum : 2 * (p + s) = p * 2 + 2 * s := by omega
    have h1 : (2 * (p + s)) % p = 2 * s := by
      rw [hnum, Nat.mul_add_mod, Nat.mod_eq_of_lt h2s]
    have h2 : (2 * (p + s)) / p = 2 := by
      rw [hnum, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h2s]
    have h3 : (p + s) % p = s := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs]
    have h4 : (p + s) / p = 1 := by
      rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt hs]
    rw [h1, h2, h3, h4]
    norm_num
    ring
  · have hge : p ≤ 2 * s := by omega
    rw [choose_two_mul_eq_zero_zmod hp hge hs, mul_zero]
    rw [lucas_zmod hp (2 * (p + s)) (p + s)]
    have hlt : 2 * s - p < p := by omega
    have hnum : 2 * (p + s) = p * 3 + (2 * s - p) := by omega
    have h1 : (2 * (p + s)) % p = 2 * s - p := by
      rw [hnum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have h3 : (p + s) % p = s := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs]
    rw [h1, h3, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma sum_neg_one_pow_odd {R : Type*} [Ring R] :
    ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m + 1), (-1 : R) ^ k = 1
  | 0 => by simp
  | m + 1 => by
    have h : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, sum_neg_one_pow_odd m]
    have h1 : (-1 : R) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : R) ^ (2 * m + 1 + 1) = 1 := by
      have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [this, pow_mul]; norm_num
    rw [h1, h2, add_neg_cancel, zero_add]

private lemma neg_one_pow_odd {R : Type*} [Ring R] {p : ℕ} (hodd : Odd p) :
    (-1 : R) ^ p = -1 := by
  rcases hodd with ⟨m, rfl⟩
  rw [pow_succ, pow_mul]
  norm_num

private lemma a_pred_prime_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    (a (p - 1) : ZMod p) = 1 := by
  unfold a
  have hp1 : p - 1 + 1 = p := by have := hp.pos; omega
  rw [hp1]
  push_cast
  have hterm : ∀ k ∈ Finset.range p,
      (-1 : ZMod p) ^ k * (((p - 1).choose k : ℕ) : ZMod p) ^ 4 = (-1 : ZMod p) ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [choose_pred_prime_zmod hp hk, ← pow_mul, mul_comm k 4, pow_mul]
    norm_num
  rw [Finset.sum_congr rfl hterm]
  rcases hp.odd_of_ne_two hodd with ⟨m, rfl⟩
  exact sum_neg_one_pow_odd m

private lemma a_add_prime_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {r : ℕ} (hr : r < p) :
    (a (p + r) : ZMod p) = 0 := by
  unfold a
  have hrange : p + r + 1 = p + (r + 1) := by omega
  rw [hrange]
  push_cast
  rw [Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range p,
      (-1 : ZMod p) ^ k * (((p + r).choose k : ℕ) : ZMod p) ^ 4 =
      ∑ k ∈ Finset.range (r + 1),
      (-1 : ZMod p) ^ k * ((r.choose k : ℕ) : ZMod p) ^ 4 := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ p))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [choose_add_prime_lt hp hr (by omega)]
    · intro k hk hkr
      rw [Finset.mem_range] at hk hkr
      rw [choose_add_prime_lt hp hr hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have h2 : ∑ t ∈ Finset.range (r + 1),
      (-1 : ZMod p) ^ (p + t) * (((p + r).choose (p + t) : ℕ) : ZMod p) ^ 4 =
      -(∑ t ∈ Finset.range (r + 1),
      (-1 : ZMod p) ^ t * ((r.choose t : ℕ) : ZMod p) ^ 4) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [pow_add, neg_one_pow_odd (hp.odd_of_ne_two hodd),
      choose_add_prime_add_prime hp hr (by omega)]
    ring
  rw [h1, h2, add_neg_cancel]

private lemma c_pred_prime_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    (c (p - 1) : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  unfold c
  have hp1 : p - 1 + 1 = p := by have := hp.pos; omega
  rw [hp1]
  push_cast
  rcases hp.odd_of_ne_two hodd with ⟨m, hm⟩
  have hm_eq : (p - 1) / 2 = m := by omega
  rw [hm_eq]
  rw [Finset.sum_eq_single m]
  · have h2m : 2 * m = p - 1 := by omega
    have hsub : p - 1 - m = m := by omega
    rw [hsub, h2m, choose_pred_prime_zmod hp (by omega)]
    have hpow : ((-1 : ZMod p) ^ m) ^ 2 * (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m = 1 := by
      have h1 : ((-1 : ZMod p) ^ m) ^ 2 * (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ m =
          ((-1 : ZMod p) ^ m) ^ 4 := by ring
      have h4 : (-1 : ZMod p) ^ 4 = 1 := by ring
      rw [h1, ← pow_mul, mul_comm m 4, pow_mul, h4, one_pow]
    rw [mul_assoc, mul_assoc, ← mul_assoc (((-1 : ZMod p) ^ m) ^ 2), hpow, mul_one]
  · intro k hk hkm
    rw [Finset.mem_range] at hk
    by_cases hlt : k < m
    · have h1 : p ≤ 2 * (p - 1 - k) := by omega
      have h2 : p - 1 - k < p := by omega
      rw [choose_two_mul_eq_zero_zmod hp h1 h2, mul_zero]
    · have h1 : p ≤ 2 * k := by omega
      rw [choose_two_mul_eq_zero_zmod hp h1 hk, mul_zero, zero_mul]
  · intro hm_not
    exfalso
    exact hm_not (Finset.mem_range.mpr (by omega))

private lemma c_add_prime_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {r : ℕ} (hr : r < p) :
    (c (p + r) : ZMod p) = 0 := by
  unfold c
  have hrange : p + r + 1 = p + (r + 1) := by omega
  rw [hrange]
  push_cast
  rw [Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range p,
      (-1 : ZMod p) ^ k * (((p + r).choose k : ℕ) : ZMod p) ^ 2 *
        (((2 * k).choose k : ℕ) : ZMod p) *
        (((2 * (p + r - k)).choose (p + r - k) : ℕ) : ZMod p) =
      ∑ k ∈ Finset.range (r + 1),
      2 * ((-1 : ZMod p) ^ k * ((r.choose k : ℕ) : ZMod p) ^ 2 *
        (((2 * k).choose k : ℕ) : ZMod p) *
        (((2 * (r - k)).choose (r - k) : ℕ) : ZMod p)) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ p))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hsub : p + r - k = p + (r - k) := by omega
      rw [choose_add_prime_lt hp hr (by omega), hsub,
        choose_two_mul_add_prime_zmod hp (by omega)]
      ring
    · intro k hk hkr
      rw [Finset.mem_range] at hk hkr
      rw [choose_add_prime_lt hp hr hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have h2 : ∑ t ∈ Finset.range (r + 1),
      (-1 : ZMod p) ^ (p + t) * (((p + r).choose (p + t) : ℕ) : ZMod p) ^ 2 *
        (((2 * (p + t)).choose (p + t) : ℕ) : ZMod p) *
        (((2 * (p + r - (p + t))).choose (p + r - (p + t)) : ℕ) : ZMod p) =
      -(∑ t ∈ Finset.range (r + 1),
      2 * ((-1 : ZMod p) ^ t * ((r.choose t : ℕ) : ZMod p) ^ 2 *
        (((2 * t).choose t : ℕ) : ZMod p) *
        (((2 * (r - t)).choose (r - t) : ℕ) : ZMod p))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hsub : p + r - (p + t) = r - t := by omega
    rw [pow_add, neg_one_pow_odd (hp.odd_of_ne_two hodd),
      choose_add_prime_add_prime hp hr (by omega),
      choose_two_mul_add_prime_zmod hp (by omega), hsub]
    ring
  rw [h1, h2, add_neg_cancel]

/--
Conjecture: Let $p$ be any odd prime, and let $A(p)$ be the $p \times p$ determinant with
$(i,j)$-entry equal to $a(i+j)$ for all $i, j = 0, \dots, p-1$. Then
$A(p) \equiv (-1)^{(p-1)/2} \pmod p$.

Proved in [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let A : Matrix (Fin p) (Fin p) ℤ := fun i j => a (i.val + j.val)
    A.det ≡ (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD p] := by
  intro A
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_det]
  have hmap : (A.map fun x => (x : ZMod p)) =
      Matrix.of fun i j : Fin p => (a (i.val + j.val) : ZMod p) := rfl
  rw [hmap,
    det_hankel_zmod hp hodd (fun n => (a n : ZMod p)) (fun r hr => a_add_prime_zmod hp hodd hr),
    a_pred_prime_zmod hp hodd, mul_one]
  push_cast
  rfl

/--
Conjecture: Let $p$ be any odd prime, and let $C(p)$ be the $p \times p$ determinant with
$(i,j)$-entry equal to $c(i+j)$ for all $i, j = 0, \dots, p-1$. Then $C(p) \equiv 1 \pmod p$.

Proved in [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
theorem conjecture_2 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let C : Matrix (Fin p) (Fin p) ℤ := fun i j => c (i.val + j.val)
    C.det ≡ 1 [ZMOD p] := by
  intro C
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_det]
  have hmap : (C.map fun x => (x : ZMod p)) =
      Matrix.of fun i j : Fin p => (c (i.val + j.val) : ZMod p) := rfl
  rw [hmap,
    det_hankel_zmod hp hodd (fun n => (c n : ZMod p)) (fun r hr => c_add_prime_zmod hp hodd hr),
    c_pred_prime_zmod hp hodd, ← mul_pow]
  norm_num

end OeisA228304
