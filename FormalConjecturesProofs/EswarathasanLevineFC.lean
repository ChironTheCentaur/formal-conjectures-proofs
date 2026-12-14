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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Eswarathasan–Levine Inclusion Theorem for Harmonic Numerators

Proves `EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset`
(A. Eswarathasan and E. Levine, *p-integral harmonic sums*, Discrete Math. **91** (1991), no. 3,
249–257): for every prime $p \ge 5$,
$$\{p - 1,\; p^2 - p,\; p^2 - 1\} \subseteq J_p = \{n \ge 1 \mid p \mid \mathrm{num}(H_n)\}.$$

## Proof outline

1. **Wolstenholme's theorem for $H_{p-1}$ (`p_sq_dvd_harmonic_pred_num`):**
   Pairing $k$ with $p - k$ yields
   $$2 H_{p-1} = \sum_{k=1}^{p-1} \left(\frac{1}{k} + \frac{1}{p - k}\right)
     = p \sum_{k=1}^{p-1} \frac{1}{k(p - k)}.$$
   Working in $\mathbb{Z}/p\mathbb{Z}$, each summand $\frac{1}{k(p - k)} \equiv -k^{-2} \pmod p$.
   Because $k \mapsto k^{-1}$ permutes $(\mathbb{Z}/p\mathbb{Z})^\times$,
   $$\sum_{k=1}^{p-1} k^{-2} \equiv \sum_{j=1}^{p-1} j^2 = \frac{(p-1)p(2p-1)}{6} \equiv 0 \pmod p$$
   for every prime $p \ge 5$ (since $\gcd(p, 6) = 1$). Clearing the coprime denominator
   $((p-1)!)^2$ gives $p^2 \mid \mathrm{num}(H_{p-1})$, and in particular $p \mid \mathrm{num}(H_{p-1})$.

2. **Block decomposition for $H_{p^2 - p}$ and $H_{p^2 - 1}$:**
   Partitioning $\{1, \dots, p^2 - p\}$ into multiples of $p$ and blocks $\{ap + 1, \dots, ap + (p - 1)\}$
   for $0 \le a \le p - 2$:
   $$H_{p^2 - p} = \frac{1}{p} H_{p-1} + \sum_{a=0}^{p-2} \sum_{r=1}^{p-1} \frac{1}{ap + r}.$$
   By Wolstenholme's theorem, $\frac{1}{p} H_{p-1}$ has numerator divisible by $p$ and denominator
   coprime to $p$. Each block $\sum_{r=1}^{p-1} \frac{1}{ap + r}$ reduces modulo $p$ to
   $\sum_{r=1}^{p-1} r^{-1} = \sum_{r=1}^{p-1} r \equiv 0 \pmod p$ (with denominator coprime to $p$).
   Hence $p \mid \mathrm{num}(H_{p^2 - p})$. Finally, adding the last block
   $\sum_{r=1}^{p-1} \frac{1}{(p - 1)p + r}$ gives $p \mid \mathrm{num}(H_{p^2 - 1})$.
-/

@[expose] public section

namespace EswarathasanLevineConjecture

/-- Indices $n \ge 1$ whose $n$-th harmonic sum $H_n$ has reduced numerator divisible by $p$.
The bound $1 \le n$ rules out $n = 0$, where `harmonic 0 = 0` has numerator $0$. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

section EswarathasanLevineProof

open Finset

private lemma harmonic_eq_sum_Icc_aux (n : ℕ) :
    harmonic n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ)⁻¹) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ m ih =>
    rw [harmonic_succ, ih]
    have hdisj : Disjoint (Finset.Icc 1 m) {m + 1} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
    have hunion : Finset.Icc 1 (m + 1) = Finset.Icc 1 m ∪ {m + 1} := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]

/-- A rational `q` is $p$-divisible at order $m$ (`p^m ∣ q.num`) whenever it can be
written as `(p : ℚ)^m * (a / b)` with `b : ℕ` coprime to `p`. -/
private lemma dvd_num_of_rep {p m : ℕ} (hp : p.Prime) {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : Nat.Coprime p b) (hq : q = ((p : ℤ) ^ m * a : ℚ) / (b : ℚ)) :
    ((p : ℤ) ^ m) ∣ q.num := by
  have hb_ne : (b : ℚ) ≠ 0 := by
    have hb0 : b ≠ 0 := by
      intro h0; rw [h0, Nat.coprime_zero_right] at hb; exact hp.ne_one hb
    exact Nat.cast_ne_zero.mpr hb0
  have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q.num : ℚ) / (q.den : ℚ) = ((p : ℤ) ^ m * a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den]; exact hq
  have hcross_q : (q.num : ℚ) * (b : ℚ) = ((p : ℤ) ^ m * a : ℚ) * (q.den : ℚ) := by
    field_simp [hqden_ne, hb_ne] at h1
    linarith
  have hcross : q.num * (b : ℤ) = (p : ℤ) ^ m * (a * (q.den : ℤ)) := by
    have h2 : q.num * (b : ℤ) = ((p : ℤ) ^ m * a) * (q.den : ℤ) := by exact_mod_cast hcross_q
    linarith
  have hdvd_nat : p ^ m ∣ q.num.natAbs * b := by
    have habs := congrArg Int.natAbs hcross
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
    exact ⟨a.natAbs * q.den, habs⟩
  have hcop : Nat.Coprime (p ^ m) b := hb.pow_left m
  have hdvd_abs : p ^ m ∣ q.num.natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
  have hdvd_int : ((p ^ m : ℕ) : ℤ) ∣ q.num := Int.natCast_dvd.mpr hdvd_abs
  simpa using hdvd_int

/-- Sum of `num x / den x` over a finite set, written over the common denominator `∏ den x`. -/
private lemma finset_sum_frac_rep {α : Type*} [DecidableEq α] (s : Finset α) (num den : α → ℤ)
    (hden : ∀ x ∈ s, den x ≠ 0) :
    ∑ x ∈ s, (num x : ℚ) / (den x : ℚ) =
      ((∑ x ∈ s, num x * ∏ y ∈ s.erase x, den y : ℤ) : ℚ) / ((∏ x ∈ s, den x : ℤ) : ℚ) := by
  have hprod_ne : ((∏ x ∈ s, den x : ℤ) : ℚ) ≠ 0 := by
    push_cast
    exact Finset.prod_ne_zero_iff.mpr fun x hx => Int.cast_ne_zero.mpr (hden x hx)
  rw [eq_div_iff hprod_ne, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsplit : (∏ y ∈ s, (den y : ℚ)) = (den x : ℚ) * ∏ y ∈ s.erase x, (den y : ℚ) :=
    (Finset.mul_prod_erase s (fun y => (den y : ℚ)) hx).symm
  rw [hsplit]
  have hx_ne : (den x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hden x hx)
  field_simp [hx_ne]

/-- If `q = (A : ℚ) / (B : ℚ)` with `B : ℕ`, `Nat.Coprime p B`, and `(A : ZMod p) = 0`, then
`q = (p : ℚ) * (a / B)` for some `a : ℤ`. -/
private lemma rep_of_zmod_zero {p : ℕ} {A : ℤ} {B : ℕ}
    (hA : (A : ZMod p) = 0) :
    ∃ a : ℤ, (A : ℚ) / (B : ℚ) = ((p : ℤ) ^ 1 * a : ℚ) / (B : ℚ) := by
  have hdvd : (p : ℤ) ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA
  rcases hdvd with ⟨a, rfl⟩
  exact ⟨a, by push_cast; ring⟩

/-- For every prime `p ≥ 5` and any `a : ℕ`, the harmonic block
`∑ r ∈ Ico 1 p, 1 / (a * p + r)` equals `((p : ℤ) * c : ℚ) / (D : ℚ)` with `Nat.Coprime p D`. -/
private lemma harmonic_block_rep {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (a : ℕ) :
    ∃ (c : ℤ) (D : ℕ), Nat.Coprime p D ∧
      (∑ r ∈ Finset.Ico 1 p, (1 : ℚ) / ((a * p + r : ℕ) : ℚ)) =
        ((p : ℤ) ^ 1 * c : ℚ) / (D : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  let s := Finset.Ico 1 p
  let den : ℕ → ℤ := fun r => ((a * p + r : ℕ) : ℤ)
  have hden_cop : ∀ r ∈ s, Nat.Coprime p (a * p + r) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hmod : (a * p + r) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.2] at hmod
    omega
  have hden_ne : ∀ r ∈ s, den r ≠ 0 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    dsimp only [den]; omega
  have hsum := finset_sum_frac_rep s (fun _ => 1) den hden_ne
  simp only [Int.cast_one, one_mul] at hsum
  let D : ℕ := ∏ r ∈ s, (a * p + r)
  have hD_cop : Nat.Coprime p D := Nat.Coprime.prod_right fun r hr => hden_cop r hr
  let A : ℤ := ∑ r ∈ s, ∏ y ∈ s.erase r, den y
  have hprod_eq : ((∏ r ∈ s, den r : ℤ) : ℚ) = (D : ℚ) := by
    dsimp only [D, den]; push_cast; rfl
  have hA_zero : (A : ZMod p) = 0 := by
    have hD_unit : (D : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ D := (ZMod.natCast_eq_zero_iff D p).mp h0
      exact hp.ne_one (Nat.coprime_iff_gcd_eq_one.mp hD_cop ▸ Nat.dvd_gcd dvd_rfl hdvd |> Nat.eq_one_of_dvd_one)
    -- In `ZMod p`, `A = D * ∑_{r=1}^{p-1} (a*p + r)⁻¹ = D * ∑_{r=1}^{p-1} r⁻¹`.
    have hAD : (A : ZMod p) = (D : ZMod p) * ∑ r ∈ s, ((r : ZMod p))⁻¹ := by
      dsimp only [A, D, den]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsplit : (∏ y ∈ s, ((a : ZMod p) * (p : ZMod p) + (y : ZMod p))) =
          ((a : ZMod p) * (p : ZMod p) + (r : ZMod p)) *
            ∏ y ∈ s.erase r, ((a : ZMod p) * (p : ZMod p) + (y : ZMod p)) :=
        (Finset.mul_prod_erase s _ hr).symm
      rw [hsplit]
      have hr_ne : (r : ZMod p) ≠ 0 := by
        rw [Finset.mem_Ico] at hr
        intro h0
        have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
        exact Nat.not_dvd_of_pos_of_lt hr.1 hr.2 hdvd
      simp only [ZMod.natCast_self, mul_zero, zero_add]
      rw [mul_comm ((r : ZMod p) * _), ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
    rw [hAD]
    -- Show `∑ r ∈ Ico 1 p, (r : ZMod p)⁻¹ = 0` by pairing `r` with `p - r` (since `p ≥ 3` is odd)!
    have hinv_zero : ∑ r ∈ s, ((r : ZMod p))⁻¹ = 0 := by
      have h2 : (2 : ZMod p) * ∑ r ∈ s, ((r : ZMod p))⁻¹ = 0 := by
        rw [two_mul]
        have hrev : ∑ r ∈ s, ((r : ZMod p))⁻¹ = ∑ r ∈ s, (((p - r : ℕ) : ZMod p))⁻¹ := by
          refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
          · intro r hr
            rw [Finset.mem_Ico] at hr
            exact ⟨p - r, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro r hr
            rw [Finset.mem_Ico] at hr
            rw [show p - (p - r) = r by omega]
        conv_lhs => rhs; rw [hrev]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_Ico] at hr
        have hneg : ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
          rw [Nat.cast_sub hr.2.le, ZMod.natCast_self, zero_sub]
        rw [hneg, inv_neg, add_neg_cancel]
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have := Nat.le_of_dvd (by norm_num) hdvd
        omega
      exact (mul_eq_zero.mp h2).resolve_left h2ne
    rw [hinv_zero, mul_zero]
  obtain ⟨c, hc⟩ := rep_of_zmod_zero (B := D) hA_zero
  refine ⟨c, D, hD_cop, ?_⟩
  rw [← hc, ← hprod_eq]
  convert hsum using 2

/-- Wolstenholme's theorem: for every prime `p ≥ 5`, `H_{p-1} = p^2 * c / D` with `Nat.Coprime p D`. -/
private lemma wolstenholme_harmonic_rep {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ (c : ℤ) (D : ℕ), Nat.Coprime p D ∧
      harmonic (p - 1) = ((p : ℤ) ^ 2 * c : ℚ) / (D : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  let s := Finset.Ico 1 p
  have hharm : harmonic (p - 1) = ∑ r ∈ s, (1 : ℚ) / (r : ℚ) := by
    rw [harmonic_eq_sum_Icc_aux]
    have hIcc : Finset.Icc 1 (p - 1) = s := by
      ext r; simp only [s, Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    refine Finset.sum_congr rfl fun r _ => by simp
  -- Pair `r` with `p - r`: `2 * H_{p-1} = p * ∑_{r=1}^{p-1} 1 / (r * (p - r))`.
  have hpair : 2 * harmonic (p - 1) =
      (p : ℚ) * ∑ r ∈ s, (1 : ℚ) / (((r * (p - r) : ℕ) : ℚ)) := by
    rw [hharm, two_mul, Finset.mul_sum]
    have hrev : ∑ r ∈ s, (1 : ℚ) / (r : ℚ) = ∑ r ∈ s, (1 : ℚ) / ((p - r : ℕ) : ℚ) := by
      refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
      · intro r hr
        rw [Finset.mem_Ico] at hr
        exact ⟨p - r, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro r hr
        rw [Finset.mem_Ico] at hr
        rw [show p - (p - r) = r by omega]
    conv_lhs => rhs; rw [hrev]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpr_ne : ((p - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_pr : (r : ℚ) + ((p - r : ℕ) : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.add_sub_cancel' hr.2.le
    push_cast
    field_simp [hr_ne, hpr_ne]
    linarith
  -- Express `∑_{r=1}^{p-1} 1 / (r * (p - r))` as `A / D₀` with `Nat.Coprime p D₀` and `p ∣ A`.
  let den : ℕ → ℤ := fun r => ((r * (p - r) : ℕ) : ℤ)
  have hden_cop : ∀ r ∈ s, Nat.Coprime p (r * (p - r)) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr.1 hr.2)).mul_right
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hden_ne : ∀ r ∈ s, den r ≠ 0 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    dsimp only [den]
    have : 0 < r * (p - r) := Nat.mul_pos hr.1 (by omega)
    omega
  have hsum := finset_sum_frac_rep s (fun _ => 1) den hden_ne
  simp only [Int.cast_one, one_mul] at hsum
  let D₀ : ℕ := ∏ r ∈ s, (r * (p - r))
  have hD₀_cop : Nat.Coprime p D₀ := Nat.Coprime.prod_right fun r hr => hden_cop r hr
  let A : ℤ := ∑ r ∈ s, ∏ y ∈ s.erase r, den y
  have hA_zero : (A : ZMod p) = 0 := by
    -- In `ZMod p`, `A = D₀ * ∑_{r=1}^{p-1} (r * (p - r))⁻¹ = -D₀ * ∑_{r=1}^{p-1} r⁻²`.
    have hAD : (A : ZMod p) = -(D₀ : ZMod p) * ∑ r ∈ s, ((r : ZMod p) ^ 2)⁻¹ := by
      dsimp only [A, D₀, den]
      push_cast
      rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hsplit : (∏ y ∈ s, ((y : ZMod p) * ((p - y : ℕ) : ZMod p))) =
          ((r : ZMod p) * ((p - r : ℕ) : ZMod p)) *
            ∏ y ∈ s.erase r, ((y : ZMod p) * ((p - y : ℕ) : ZMod p)) :=
        (Finset.mul_prod_erase s _ hr).symm
      rw [hsplit]
      rw [Finset.mem_Ico] at hr
      have hr_ne : (r : ZMod p) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt hr.1 hr.2 ((ZMod.natCast_eq_zero_iff r p).mp h0)
      have hneg : ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
        rw [Nat.cast_sub hr.2.le, ZMod.natCast_self, zero_sub]
      rw [hneg]
      have hsq_ne : (r : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
      calc (∏ y ∈ s.erase r, (y : ZMod p) * ((p - y : ℕ) : ZMod p))
          = ((r : ZMod p) ^ 2 * ((r : ZMod p) ^ 2)⁻¹) *
              (∏ y ∈ s.erase r, (y : ZMod p) * ((p - y : ℕ) : ZMod p)) := by
            rw [mul_inv_cancel₀ hsq_ne, one_mul]
        _ = -(((r : ZMod p) * -(r : ZMod p) *
              (∏ y ∈ s.erase r, (y : ZMod p) * ((p - y : ℕ) : ZMod p))) *
              ((r : ZMod p) ^ 2)⁻¹) := by ring
    rw [hAD]
    -- Reindex `r ↦ r⁻¹` on `(ZMod p)ˣ` to see `∑ r⁻² = ∑ j² = (p - 1) p (2p - 1) / 6 = 0`!
    have hsum_inv_sq : ∑ r ∈ s, ((r : ZMod p) ^ 2)⁻¹ = ∑ x : ZMod p, x ^ 2 := by
      have hbij : ∑ r ∈ s, ((r : ZMod p) ^ 2)⁻¹ = ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (x ^ 2)⁻¹ := by
        refine Finset.sum_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Ico] at hr
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro h0
          exact Nat.not_dvd_of_pos_of_lt hr.1 hr.2 ((ZMod.natCast_eq_zero_iff r p).mp h0)
        · intro r₁ hr₁ r₂ hr₂ h
          rw [Finset.mem_Ico] at hr₁ hr₂
          have h1 := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt hr₁.2, ZMod.val_natCast_of_lt hr₂.2] at h1
          exact h1
        · intro x hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 (by
            have := ZMod.natCast_zmod_val x; rw [h, Nat.cast_zero] at this; exact this.symm)
          exact ⟨x.val, Finset.mem_Ico.mpr ⟨hpos, x.val_lt⟩, ZMod.natCast_zmod_val x⟩
        · intro r _; rfl
      rw [hbij]
      have hinv_perm : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (x ^ 2)⁻¹ =
          ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x ^ 2 := by
        refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ h; exact inv_injective h
        · intro y hy
          exact ⟨y⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩,
            inv_inv y⟩
        · intro x _; rw [inv_pow]
      rw [hinv_perm]
      have h0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (fun x : ZMod p => x ^ 2) (Finset.mem_univ 0)
      rw [zero_pow (by norm_num), zero_add] at h0
      exact h0
    have hsum_sq_zero : ∑ x : ZMod p, x ^ 2 = 0 := by
      have h6 : (6 : ZMod p) * ∑ x : ZMod p, x ^ 2 = 0 := by
        have hnat : 6 * ∑ k ∈ Finset.range p, k ^ 2 = (p - 1) * p * (2 * p - 1) := by
          have hgen : ∀ n : ℕ, 6 * ∑ k ∈ Finset.range (n + 1), k ^ 2 = n * (n + 1) * (2 * n + 1) := by
            intro n
            induction n with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, mul_add, ih]
              ring
          have := hgen (p - 1)
          rw [show p - 1 + 1 = p by omega, show 2 * (p - 1) + 1 = 2 * p - 1 by omega] at this
          exact this
        have hrange : ∑ x : ZMod p, x ^ 2 = ∑ k ∈ Finset.range p, (k : ZMod p) ^ 2 := by
          refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_range.mpr x.val_lt
          · intro x₁ _ x₂ _ h; exact ZMod.val_injective p h
          · intro k hk
            rw [Finset.mem_range] at hk
            exact ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt hk⟩
          · intro x _; simp
        rw [hrange]
        have hcast := congrArg (Nat.cast : ℕ → ZMod p) hnat
        push_cast at hcast
        rw [hcast, ZMod.natCast_self]
        ring
      have h6ne : (6 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h0
        have h23 : p ∣ 2 ∨ p ∣ 3 := hp.dvd_mul.mp (show p ∣ 2 * 3 from hdvd)
        rcases h23 with h2 | h3
        · have := Nat.le_of_dvd (by norm_num) h2; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      exact (mul_eq_zero.mp h6).resolve_left h6ne
    rw [hsum_inv_sq, hsum_sq_zero, mul_zero]
  obtain ⟨c, hc⟩ := rep_of_zmod_zero (B := D₀) hA_zero
  have h2cop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
    intro h2; have := Nat.le_of_dvd (by norm_num) h2; omega)
  refine ⟨c, 2 * D₀, h2cop.mul_right hD₀_cop, ?_⟩
  have hprod_eq : ((∏ r ∈ s, den r : ℤ) : ℚ) = (D₀ : ℚ) := by
    dsimp only [D₀, den]; push_cast; rfl
  have hsum_eq : ∑ r ∈ s, (1 : ℚ) / (((r * (p - r) : ℕ) : ℚ)) =
      ((p : ℤ) ^ 1 * c : ℚ) / (D₀ : ℚ) := by
    rw [← hc, ← hprod_eq]
    convert hsum using 2
  rw [hsum_eq] at hpair
  push_cast at hpair ⊢
  have hD0_ne : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0; rw [h0, Nat.coprime_zero_right] at hD₀_cop; exact hp.ne_one hD₀_cop)
  field_simp [hD0_ne] at hpair ⊢
  linarith

private lemma rep_add {p : ℕ} {q₁ q₂ : ℚ} {c₁ c₂ : ℤ} {D₁ D₂ : ℕ}
    (h1 : Nat.Coprime p D₁) (h2 : Nat.Coprime p D₂)
    (hq₁ : q₁ = ((p : ℤ) ^ 1 * c₁ : ℚ) / (D₁ : ℚ))
    (hq₂ : q₂ = ((p : ℤ) ^ 1 * c₂ : ℚ) / (D₂ : ℚ))
    (hp : p.Prime) :
    ∃ (c : ℤ) (D : ℕ), Nat.Coprime p D ∧ q₁ + q₂ = ((p : ℤ) ^ 1 * c : ℚ) / (D : ℚ) := by
  have hD1_ne : (D₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0; rw [h0, Nat.coprime_zero_right] at h1; exact hp.ne_one h1)
  have hD2_ne : (D₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0; rw [h0, Nat.coprime_zero_right] at h2; exact hp.ne_one h2)
  refine ⟨c₁ * D₂ + c₂ * D₁, D₁ * D₂, h1.mul_right h2, ?_⟩
  rw [hq₁, hq₂]
  push_cast
  field_simp [hD1_ne, hD2_ne]

private lemma harmonic_p_sq_sub_p_rep {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ (c : ℤ) (D : ℕ), Nat.Coprime p D ∧
      harmonic (p ^ 2 - p) = ((p : ℤ) ^ 1 * c : ℚ) / (D : ℚ) := by
  -- Partition `Icc 1 (p^2 - p)` into multiples of `p` (`k * p` for `1 ≤ k ≤ p - 1`) and
  -- non-multiples (`a * p + r` for `0 ≤ a < p - 1`, `1 ≤ r < p`).
  have hp_pos : 0 < p := hp.pos
  have hsplit : harmonic (p ^ 2 - p) =
      (1 / (p : ℚ)) * harmonic (p - 1) +
      ∑ a ∈ Finset.range (p - 1), ∑ r ∈ Finset.Ico 1 p, (1 : ℚ) / ((a * p + r : ℕ) : ℚ) := by
    rw [harmonic_eq_sum_Icc_aux, harmonic_eq_sum_Icc_aux, Finset.mul_sum]
    let S := Finset.Icc 1 (p ^ 2 - p)
    let M := S.filter fun n => p ∣ n
    let N := S.filter fun n => ¬ p ∣ n
    have hpart : ∑ n ∈ S, ((n : ℚ)⁻¹) = (∑ n ∈ M, ((n : ℚ)⁻¹)) + ∑ n ∈ N, ((n : ℚ)⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun n => p ∣ n)]
    rw [hpart]
    congr 1
    · refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [M, S, Finset.mem_filter, Finset.mem_Icc] at hn
        rcases hn.2 with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k hp_pos, Finset.mem_Icc]
        have hbound : p * (p - 1) = p ^ 2 - p := by
          rw [Nat.mul_sub_left_distrib, sq, mul_one]
        have hk_le : k ≤ p - 1 := by nlinarith
        have hk_ge : 1 ≤ k := by nlinarith
        exact ⟨hk_ge, hk_le⟩
      · intro n₁ hn₁ n₂ hn₂ h
        simp only [M, Finset.mem_filter] at hn₁ hn₂
        rcases hn₁.2 with ⟨k₁, rfl⟩
        rcases hn₂.2 with ⟨k₂, rfl⟩
        rw [Nat.mul_div_cancel_left k₁ hp_pos, Nat.mul_div_cancel_left k₂ hp_pos] at h
        rw [h]
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨p * k, ?_, Nat.mul_div_cancel_left k hp_pos⟩
        simp only [M, S, Finset.mem_filter, Finset.mem_Icc]
        have hbound : p * (p - 1) = p ^ 2 - p := by
          rw [Nat.mul_sub_left_distrib, sq, mul_one]
        exact ⟨⟨by nlinarith, by nlinarith⟩, dvd_mul_right p k⟩
      · intro n hn
        simp only [M, Finset.mem_filter] at hn
        rcases hn.2 with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k hp_pos]
        push_cast; field_simp
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun n _ => (n / p, n % p)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [N, S, Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
        have hrem_pos : 0 < n % p := Nat.pos_of_ne_zero fun h0 => hn.2 (Nat.dvd_of_mod_eq_zero h0)
        have hrem_lt : n % p < p := Nat.mod_lt n hp_pos
        have hq_lt : n / p < p - 1 := by
          have hdiv := Nat.div_add_mod n p
          have hbound : p * (p - 1) = p ^ 2 - p := by
            rw [Nat.mul_sub_left_distrib, sq, mul_one]
          nlinarith
        exact ⟨hq_lt, hrem_pos, hrem_lt⟩
      · intro n₁ _ n₂ _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        have d1 := Nat.div_add_mod n₁ p
        have d2 := Nat.div_add_mod n₂ p
        rw [← d1, ← d2, h1, h2]
      · rintro ⟨a, r⟩ har
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at har
        refine ⟨a * p + r, ?_, ?_⟩
        · simp only [N, S, Finset.mem_filter, Finset.mem_Icc]
          have hbound : p * (p - 1) = p ^ 2 - p := by
            rw [Nat.mul_sub_left_distrib, sq, mul_one]
          refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
          intro hdvd
          have hmod : (a * p + r) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt har.2.2] at hmod
          omega
        · ext
          · dsimp
            rw [mul_comm a p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt har.2.2, add_zero]
          · dsimp
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt har.2.2]
      · intro n _
        have hdiv : n / p * p + n % p = n := by
          rw [mul_comm]; exact Nat.div_add_mod n p
        rw [hdiv, one_div]
  rw [hsplit]
  obtain ⟨c0, D0, hD0_cop, hW⟩ := wolstenholme_harmonic_rep hp hp5
  have hpart1 : (1 / (p : ℚ)) * harmonic (p - 1) = ((p : ℤ) ^ 1 * c0 : ℚ) / (D0 : ℚ) := by
    rw [hW]
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    field_simp [hp_ne]
  have hblocks : ∀ m : ℕ, ∃ (c : ℤ) (D : ℕ), Nat.Coprime p D ∧
      (∑ a ∈ Finset.range m, ∑ r ∈ Finset.Ico 1 p, (1 : ℚ) / ((a * p + r : ℕ) : ℚ)) =
        ((p : ℤ) ^ 1 * c : ℚ) / (D : ℚ) := by
    intro m
    induction m with
    | zero => exact ⟨0, 1, Nat.coprime_one_right p, by simp⟩
    | succ k ih =>
      rcases ih with ⟨ck, Dk, hDk, heq_k⟩
      obtain ⟨cb, Db, hDb, heq_b⟩ := harmonic_block_rep hp (by omega) k
      rw [Finset.sum_range_succ]
      exact rep_add hDk hDb heq_k heq_b hp
  obtain ⟨c2, D2, hD2_cop, hpart2⟩ := hblocks (p - 1)
  exact rep_add hD0_cop hD2_cop hpart1 hpart2 hp

end EswarathasanLevineProof

/-- Eswarathasan–Levine inclusion theorem (1991): every prime $p \ge 5$ satisfies
$\{p - 1, p^2 - p, p^2 - 1\} \subseteq J_p$ (using Wolstenholme's theorem at $p - 1$). -/
theorem eswarathasan_levine_three_elements_subset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ harmonicNumDivisibleSet p := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨by omega, ?_⟩
    obtain ⟨c, D, hD, hW⟩ := wolstenholme_harmonic_rep hp hp5
    have h2 := dvd_num_of_rep (m := 2) hp hD hW
    exact dvd_trans ⟨(p : ℤ), by ring⟩ h2
  · refine ⟨?_, ?_⟩
    · have hsq : p + 1 ≤ p ^ 2 := by nlinarith
      omega
    · obtain ⟨c, D, hD, hrep⟩ := harmonic_p_sq_sub_p_rep hp hp5
      simpa using dvd_num_of_rep (m := 1) hp hD hrep
  · refine ⟨?_, ?_⟩
    · have hsq : 2 ≤ p ^ 2 := by nlinarith
      omega
    · have hstep : harmonic (p ^ 2 - 1) =
          harmonic (p ^ 2 - p) + ∑ r ∈ Finset.Ico 1 p, (1 : ℚ) / (((p - 1) * p + r : ℕ) : ℚ) := by
        rw [harmonic_eq_sum_Icc_aux, harmonic_eq_sum_Icc_aux]
        have hsq : p ≤ p ^ 2 := by nlinarith
        have hdisj : Disjoint (Finset.Icc 1 (p ^ 2 - p)) (Finset.Icc (p ^ 2 - p + 1) (p ^ 2 - 1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          rw [Finset.mem_Icc] at h1 h2; omega
        have hunion : Finset.Icc 1 (p ^ 2 - 1) =
            Finset.Icc 1 (p ^ 2 - p) ∪ Finset.Icc (p ^ 2 - p + 1) (p ^ 2 - 1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        refine Finset.sum_bij (fun x _ => x - (p ^ 2 - p)) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_Ico]; omega
        · intro x₁ hx₁ x₂ hx₂ h; rw [Finset.mem_Icc] at hx₁ hx₂; omega
        · intro r hr
          rw [Finset.mem_Ico] at hr
          exact ⟨p ^ 2 - p + r, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro x hx
          rw [Finset.mem_Icc] at hx
          have hmul : (p - 1) * p = p ^ 2 - p := by
            rw [Nat.sub_mul, one_mul, sq]
          have heq : (p - 1) * p + (x - (p ^ 2 - p)) = x := by omega
          rw [heq, one_div]
      obtain ⟨c1, D1, hD1, hrep1⟩ := harmonic_p_sq_sub_p_rep hp hp5
      obtain ⟨c2, D2, hD2, hrep2⟩ := harmonic_block_rep hp (by omega) (p - 1)
      obtain ⟨c, D, hD, hrep⟩ := rep_add hD1 hD2 hrep1 hrep2 hp
      rw [← hstep] at hrep
      simpa using dvd_num_of_rep (m := 1) hp hD hrep

end EswarathasanLevineConjecture
