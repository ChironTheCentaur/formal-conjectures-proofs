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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Furstenberg's $\times 2, \times 3$ density theorem (1967)

Self-contained proof of `Bugeaud06.furstenberg_two_three` following Boshernitzan's elementary
1994 approach (*Proc. Amer. Math. Soc.* 122 (1994), 67–70):
for every irrational $\xi \in \mathbb{R}$, the orbit
$\{\xi \cdot 2^m 3^n \pmod 1 : m, n \ge 1\}$ is dense in $\mathbb{R}/\mathbb{Z}$.

*Proof outline:*
1. **Non-lacunarity of $S(p, q) = \{p^a q^b : a, b \in \mathbb{N}\}$** for coprime $p, q \ge 2$:
   since $\log q / \log p$ is irrational, pigeonhole yields $R > 0$ such that every interval
   $[t, (1+\delta)t]$ ($t \ge R$) contains some $p^a q^b$.
2. **Limit point at $0$ implies full circle**: any closed $S(p, q)$-invariant subset
   $F \subseteq \mathbb{R}/\mathbb{Z}$ with $0$ as a limit point equals $\mathbb{R}/\mathbb{Z}$.
3. **Rational limit point implies full circle** (Boshernitzan Lemma 2.1): if $F$ is closed,
   $S(2, 3)$-invariant, and has a rational limit point $a/q$, then $q \cdot F$ has $0$ as a limit
   point, so $q \cdot F = \mathbb{R}/\mathbb{Z}$; Baire category gives $F$ nonempty interior, and
   iterated $\times 2$ expands an open arc to all of $\mathbb{R}/\mathbb{Z}$.
4. **Every nonempty closed $S(2, 3)$-invariant set contains a rational point** (Boshernitzan
   Lemma 2.2): if $M$ contained no rational point, then for every $q = 5^m$ with
   $d = \varphi(q)$ and $p_1 = 2^d, p_2 = 3^d \equiv 1 \pmod q$, the nested sets
   $N_0 = M$, $N_{k+1} = \{x \in N_k : x + 1/q \in N_k\}$ stay closed, $S(p_1, p_2)$-invariant,
   and infinite (hence $N_k - N_k = \mathbb{R}/\mathbb{Z}$, forcing $N_{k+1}$ nonempty),
   making $M$ $(1/5^m)$-dense for every $m$ and hence $0 \in M$, contradiction.
5. For irrational $\xi$, the orbit closure $F = \overline{\{\xi \cdot 2^m 3^n\}}$ contains a
   rational point by (4), which cannot lie in the orbit itself and is thus a rational limit point,
   so $F = \mathbb{R}/\mathbb{Z}$ by (3).

*References:*
- [Fur67] Furstenberg, H. "Disjointness in ergodic theory, minimal sets, and a problem in
  diophantine approximation." *Math. Systems Theory* 1 (1967), 1–49.
- [Bos94] Boshernitzan, M. D. "Elementary proof of Furstenberg's Diophantine result."
  *Proc. Amer. Math. Soc.* 122 (1994), 67–70.
-/

@[expose] public section

namespace Bugeaud06

section Helpers

/-- Notation for the circle `ℝ / ℤ`. -/
private abbrev Circle1 : Type := AddCircle (1 : ℝ)

private lemma coe_add_int (x : ℝ) (k : ℤ) :
    ((x + (k : ℝ) : ℝ) : Circle1) = (x : Circle1) := by
  rw [QuotientAddGroup.eq]
  exact ⟨-k, by simp⟩

private lemma coe_nsmul (n : ℕ) (x : ℝ) :
    n • (x : Circle1) = (((n : ℝ) * x : ℝ) : Circle1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih, Nat.cast_succ, add_mul, one_mul]
    exact (QuotientAddGroup.mk_add _ _ _).symm

private lemma eq_univ_of_closed_approx {F : Set Circle1} (hF : IsClosed F)
    (happrox : ∀ y : ℝ, ∀ ε > 0, ∃ z : ℝ, (z : Circle1) ∈ F ∧ |z - y| < ε) :
    F = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hpre_closed : IsClosed ((fun r : ℝ => (r : Circle1)) ⁻¹' F) :=
    hF.preimage (AddCircle.continuous_mk' 1)
  have hy_mem : y ∈ closure ((fun r : ℝ => (r : Circle1)) ⁻¹' F) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hzF, hzy⟩ := happrox y ε hε
    exact ⟨z, hzF, by rw [Real.dist_eq, abs_sub_comm]; exact hzy⟩
  rw [hpre_closed.closure_eq] at hy_mem
  exact hy_mem

/-! ### Step 1: Non-lacunarity of `S(p, q) = {p^a * q^b}` for coprime `p, q ≥ 2` -/

private lemma irrational_log_div_log {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    Irrational (Real.log q / Real.log p) := by
  intro ⟨r, hr⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp1
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
  have hr_pos : 0 < (r : ℝ) := by
    rw [hr]; exact div_pos hlogq_pos hlogp_pos
  have hr_num_pos : 0 < r.num := by
    have : (0 : ℚ) < r := by exact_mod_cast hr_pos
    exact Rat.num_pos.mpr this
  have hden_pos : 0 < r.den := r.pos
  have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [hcast] at hr
  have heq_log : (r.den : ℝ) * Real.log q = (r.num : ℝ) * Real.log p := by
    have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hlogp_ne : Real.log p ≠ 0 := hlogp_pos.ne'
    have h1 := (div_eq_div_iff hden_ne hlogp_ne).mp hr
    linarith
  set a : ℕ := r.num.toNat
  have ha_pos : 0 < a := by omega
  have ha_cast : (a : ℝ) = (r.num : ℝ) := by
    dsimp [a]; exact_mod_cast Int.toNat_of_nonneg hr_num_pos.le
  rw [← ha_cast] at heq_log
  have hpow_r : ((q : ℝ) ^ r.den) = ((p : ℝ) ^ a) := by
    have h1 : Real.log ((q : ℝ) ^ r.den) = Real.log ((p : ℝ) ^ a) := by
      rw [Real.log_pow, Real.log_pow]; exact heq_log
    exact Real.log_injOn_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _) h1
  have hpow_nat : q ^ r.den = p ^ a := by exact_mod_cast hpow_r
  have hdvd : p ∣ q ^ r.den := by
    rw [hpow_nat]
    exact dvd_pow_self p ha_pos.ne'
  have hcop_pow : Nat.Coprime p (q ^ r.den) := hcop.pow_right r.den
  have hp_dvd_one : p ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl p) hdvd
    rwa [hcop_pow.gcd_eq_one] at this
  have hp_le1 : p ≤ 1 := Nat.le_of_dvd one_pos hp_dvd_one
  omega

/-- Elementary pigeonhole Kronecker density: if `θ` is irrational and `ε > 0`, there exists `M : ℕ`
such that for every `u : ℝ` there is `b < M` with `Int.fract (b * θ - u) < ε`. -/
private lemma exists_nat_fract_sub_lt {θ : ℝ} (hθ : Irrational θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ u : ℝ, ∃ b < M, Int.fract ((b : ℝ) * θ - u) < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    have : (0 : ℝ) < 1 / ε := by positivity
    linarith
  have hK_inv : (1 : ℝ) / (K : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)]
    rw [div_lt_iff₀ hε] at hK
    linarith
  -- Pigeonhole on `b ∈ Fin (K + 1)` into bins `⌊K * fract(b * θ)⌋₊ ∈ Fin K`.
  let bin : Fin (K + 1) → Fin K := fun b =>
    ⟨⌊(K : ℝ) * Int.fract ((b.val : ℝ) * θ)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))]
      calc (K : ℝ) * Int.fract ((b.val : ℝ) * θ) < (K : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (Int.fract_lt_one _) (Nat.cast_pos.mpr hK_pos)
        _ = (K : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨i, j, hij, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hpair : ∃ b₁ b₂ : ℕ, b₁ < b₂ ∧
      ⌊(K : ℝ) * Int.fract ((b₁ : ℝ) * θ)⌋₊ = ⌊(K : ℝ) * Int.fract ((b₂ : ℝ) * θ)⌋₊ := by
    have hval : ⌊(K : ℝ) * Int.fract ((i.val : ℝ) * θ)⌋₊ = ⌊(K : ℝ) * Int.fract ((j.val : ℝ) * θ)⌋₊ :=
      congrArg Fin.val hbin_eq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.val, j.val, hlt, hval⟩
    · exact ⟨j.val, i.val, hgt, hval.symm⟩
  obtain ⟨b₁, b₂, hb12, hfl_eq⟩ := hpair
  set d : ℕ := b₂ - b₁
  have hd_pos : 0 < d := by omega
  -- `|fract(b₂ * θ) - fract(b₁ * θ)| < 1 / K < ε`, and it is nonzero since `θ` is irrational!
  set f₁ := Int.fract ((b₁ : ℝ) * θ)
  set f₂ := Int.fract ((b₂ : ℝ) * θ)
  set δ₀ := f₂ - f₁
  have hδ₀_abs : |δ₀| < 1 / (K : ℝ) := by
    set m := ⌊(K : ℝ) * f₁⌋₊
    have h1a : (m : ℝ) ≤ (K : ℝ) * f₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
    have h1b : (K : ℝ) * f₁ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2a : (m : ℝ) ≤ (K : ℝ) * f₂ := by
      rw [hfl_eq]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
    have h2b : (K : ℝ) * f₂ < (m : ℝ) + 1 := by
      rw [hfl_eq]; exact Nat.lt_floor_add_one _
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    rw [abs_lt, lt_div_iff₀ hKpos, ← neg_div, div_lt_iff₀ hKpos]
    constructor <;> dsimp [δ₀] <;> linarith
  have hδ₀_eq : ∃ z : ℤ, (d : ℝ) * θ = δ₀ + (z : ℝ) := by
    refine ⟨⌊(b₂ : ℝ) * θ⌋ - ⌊(b₁ : ℝ) * θ⌋, ?_⟩
    have hd_cast : (d : ℝ) = (b₂ : ℝ) - (b₁ : ℝ) := by
      dsimp [d]; exact Nat.cast_sub hb12.le
    dsimp [δ₀, f₁, f₂]
    rw [hd_cast, Int.fract, Int.fract]
    push_cast
    ring
  obtain ⟨z₀, hz₀⟩ := hδ₀_eq
  have hδ₀_ne : δ₀ ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hz₀
    apply hθ
    refine ⟨(z₀ : ℚ) / (d : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hd_pos.ne')]
    linarith
  have hδ₀_abs_pos : 0 < |δ₀| := abs_pos.mpr hδ₀_ne
  have hδ₀_lt_ε : |δ₀| < ε := lt_trans hδ₀_abs hK_inv
  -- Step by `δ₀` (size `< ε`) around `[0, 1)` in at most `L = ⌈1 / |δ₀|⌉₊ + 2` steps!
  set L : ℕ := ⌈1 / |δ₀|⌉₊ + 2
  refine ⟨L * d, mul_pos (by omega) hd_pos, fun u => ?_⟩
  have hL_ge : 1 / |δ₀| ≤ (⌈1 / |δ₀|⌉₊ : ℝ) := Nat.le_ceil _
  -- Find `k < L` such that `Int.fract (k * δ₀ - u) < ε`!
  have hstep : ∃ k < L, Int.fract ((k : ℝ) * δ₀ - u) < ε := by
    set w := Int.fract (-u)
    have hw0 : 0 ≤ w := Int.fract_nonneg _
    have hw1 : w < 1 := Int.fract_lt_one _
    have hfr_shift : ∀ k : ℕ, Int.fract ((k : ℝ) * δ₀ - u) = Int.fract (w + (k : ℝ) * δ₀) := fun k => by
      have : (k : ℝ) * δ₀ - u = (w + (k : ℝ) * δ₀) + (⌊-u⌋ : ℤ) := by
        dsimp [w]; rw [Int.fract]; ring
      rw [this, Int.fract_add_intCast]
    rcases lt_or_gt_of_ne hδ₀_ne with hneg | hpos
    · -- `δ₀ < 0`: let `s := -δ₀ > 0`, step downward from `w` (if `w = 0`, `k = 0` works!).
      set s := -δ₀
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hs_lt : s < ε := by
        have : |δ₀| = s := abs_of_neg hneg
        linarith
      set k := ⌊w / s⌋₊
      have hk_lt : k < L := by
        have hk_le : (k : ℝ) ≤ w / s := Nat.floor_le (div_nonneg hw0 hs_pos.le)
        have hws_lt : w / s < 1 / |δ₀| := by
          rw [abs_of_neg hneg]
          exact div_lt_div_of_pos_right hw1 hs_pos
        have hk_lt_r : (k : ℝ) < (L : ℝ) := by
          have : (⌈1 / |δ₀|⌉₊ : ℝ) + 2 = (L : ℝ) := by dsimp [L]; push_cast; rfl
          linarith
        exact_mod_cast hk_lt_r
      refine ⟨k, hk_lt, ?_⟩
      rw [hfr_shift]
      have hk_le : (k : ℝ) * s ≤ w := (le_div_iff₀ hs_pos).mp (Nat.floor_le (div_nonneg hw0 hs_pos.le))
      have hlt_k1 : w < ((k : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one (w / s))
      have hval : w + (k : ℝ) * δ₀ = w - (k : ℝ) * s := by dsimp [s]; ring
      have hks_nn : 0 ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs_pos.le
      rw [hval, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      linarith
    · -- `δ₀ > 0`: step upward from `w` to `1` (if `w < ε`, `k = 0`; else `k = ⌈(1 - w) / δ₀⌉₊`).
      have hδ_lt : δ₀ < ε := by rwa [abs_of_pos hpos] at hδ₀_lt_ε
      by_cases hw_small : w < ε
      · refine ⟨0, by omega, ?_⟩
        rw [hfr_shift]; simp [w, Int.fract_fract, hw_small]
      · push Not at hw_small
        set k := ⌈(1 - w) / δ₀⌉₊
        have hk_lt : k < L := by
          have h1 : (1 - w) / δ₀ ≤ 1 / |δ₀| := by
            rw [abs_of_pos hpos]
            exact div_le_div_of_nonneg_right (by linarith) hpos.le
          have hk_le : k ≤ ⌈1 / |δ₀|⌉₊ := Nat.ceil_mono h1
          omega
        refine ⟨k, hk_lt, ?_⟩
        rw [hfr_shift]
        have hk_ge : 1 - w ≤ (k : ℝ) * δ₀ := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
        have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos (by linarith) hpos)
        have hk_lt1 : (k : ℝ) - 1 < (1 - w) / δ₀ := by
          have h := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ 1 - w) hpos.le)
          linarith
        have hlt_up : (k : ℝ) * δ₀ < (1 - w) + δ₀ := by
          have := (lt_div_iff₀ hpos).mp hk_lt1
          linarith
        have hsub1 : w + (k : ℝ) * δ₀ = (w + (k : ℝ) * δ₀ - 1) + (1 : ℤ) := by push_cast; ring
        have hlt_one : w + (k : ℝ) * δ₀ - 1 < 1 := by
          have hδ1 : δ₀ < 1 := by
            have h1K : (1 : ℝ) / (K : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK_pos) (Nat.cast_nonneg K)
            rw [abs_of_pos hpos] at hδ₀_abs
            linarith
          linarith
        rw [hsub1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, hlt_one⟩]
        linarith
  obtain ⟨k, hkL, hk_fr⟩ := hstep
  refine ⟨k * d, Nat.mul_lt_mul_of_pos_right hkL hd_pos, ?_⟩
  have hcast : ((k * d : ℕ) : ℝ) * θ - u = ((k : ℝ) * δ₀ - u) + ((k : ℤ) * z₀ : ℤ) := by
    push_cast
    rw [mul_assoc, hz₀]
    ring
  rw [hcast, Int.fract_add_intCast]
  exact hk_fr

/-- Non-lacunarity of `S(p, q) = {p^a * q^b}`: for coprime `p, q ≥ 2` and any `δ > 0`, there is
`R ≥ 1` such that every interval `[t, (1 + δ) * t]` (`t ≥ R`) contains `p^a * q^b` for some `a, b : ℕ`. -/
private lemma nonlacunary_semigroup {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t : ℝ, R ≤ t →
      ∃ a b : ℕ, t ≤ ((p ^ a * q ^ b : ℕ) : ℝ) ∧ ((p ^ a * q ^ b : ℕ) : ℝ) < (1 + δ) * t := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp1
  set θ := Real.log q / Real.log p
  set ε := Real.log (1 + δ) / Real.log p
  have hε_pos : 0 < ε := div_pos (Real.log_pos (by linarith)) hlogp_pos
  obtain ⟨M, hM_pos, hM⟩ := exists_nat_fract_sub_lt (irrational_log_div_log hp hq hcop) hε_pos
  refine ⟨(q : ℝ) ^ M, one_le_pow₀ hq1.le, fun t ht => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (pow_pos (by linarith) M) ht
  set u := Real.log t / Real.log p
  obtain ⟨b, hbM, hfr_lt⟩ := hM u
  set k : ℤ := ⌊(b : ℝ) * θ - u⌋
  set r : ℝ := Int.fract ((b : ℝ) * θ - u)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hlog_ge : (M : ℝ) * θ ≤ u := by
    dsimp [u, θ]
    rw [← mul_div_assoc, ← Real.log_pow]
    exact div_le_div_of_nonneg_right (Real.log_le_log (pow_pos (by linarith) M) ht) hlogp_pos.le
  have hθ_pos : 0 < θ := div_pos (Real.log_pos hq1) hlogp_pos
  have hbu_neg : (b : ℝ) * θ - u < 0 := by
    have hbM_r : (b : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hbM
    have : (b : ℝ) * θ < (M : ℝ) * θ := mul_lt_mul_of_pos_right hbM_r hθ_pos
    linarith
  have hk_neg : k < 0 := Int.floor_lt.mpr (by simpa using hbu_neg)
  set a : ℕ := (-k).toNat
  have ha_cast : (a : ℝ) = -(k : ℝ) := by
    dsimp [a]
    have hnonneg : 0 ≤ -k := by omega
    have h1 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hnonneg
    exact_mod_cast h1
  refine ⟨a, b, ?_, ?_⟩
  · have hlog_eq : Real.log ((p ^ a * q ^ b : ℕ) : ℝ) = Real.log t + r * Real.log p := by
      push_cast
      rw [Real.log_mul (pow_pos (by linarith) a).ne' (pow_pos (by linarith) b).ne',
        Real.log_pow, Real.log_pow, ha_cast]
      have hfr_def : r = (b : ℝ) * θ - u - (k : ℝ) := rfl
      rw [hfr_def]
      dsimp [θ, u]
      field_simp [hlogp_pos.ne']
      ring
    have hlog_le : Real.log t ≤ Real.log ((p ^ a * q ^ b : ℕ) : ℝ) := by
      rw [hlog_eq]
      have : 0 ≤ r * Real.log p := mul_nonneg hr0 hlogp_pos.le
      linarith
    have hpos_pq : (0 : ℝ) < ((p ^ a * q ^ b : ℕ) : ℝ) := by
      push_cast; exact mul_pos (pow_pos (by linarith) a) (pow_pos (by linarith) b)
    exact (Real.log_le_log_iff ht_pos hpos_pq).mp hlog_le
  · have hlog_eq : Real.log ((p ^ a * q ^ b : ℕ) : ℝ) = Real.log t + r * Real.log p := by
      push_cast
      rw [Real.log_mul (pow_pos (by linarith) a).ne' (pow_pos (by linarith) b).ne',
        Real.log_pow, Real.log_pow, ha_cast]
      have hfr_def : r = (b : ℝ) * θ - u - (k : ℝ) := rfl
      rw [hfr_def]
      dsimp [θ, u]
      field_simp [hlogp_pos.ne']
      ring
    have hrp_lt : r * Real.log p < Real.log (1 + δ) := by
      have := mul_lt_mul_of_pos_right hfr_lt hlogp_pos
      dsimp [ε] at this
      rwa [div_mul_cancel₀ _ hlogp_pos.ne'] at this
    have hlog_lt : Real.log ((p ^ a * q ^ b : ℕ) : ℝ) < Real.log ((1 + δ) * t) := by
      rw [hlog_eq, Real.log_mul (by linarith) ht_pos.ne']
      linarith
    have hpos_pq : (0 : ℝ) < ((p ^ a * q ^ b : ℕ) : ℝ) := by
      push_cast; exact mul_pos (pow_pos (by linarith) a) (pow_pos (by linarith) b)
    exact (Real.log_lt_log_iff hpos_pq (mul_pos (by linarith) ht_pos)).mp hlog_lt

/-! ### Step 2: Limit point at `0` implies `F = Set.univ` -/

private def IsSemigroupInv (p q : ℕ) (F : Set Circle1) : Prop :=
  (∀ x ∈ F, p • x ∈ F) ∧ (∀ x ∈ F, q • x ∈ F)

private lemma isSemigroupInv_pow_mul {p q : ℕ} {F : Set Circle1} (hinv : IsSemigroupInv p q F)
    (a b : ℕ) {x : Circle1} (hx : x ∈ F) :
    (p ^ a * q ^ b) • x ∈ F := by
  have hpow : ∀ (m k : ℕ), (∀ y ∈ F, m • y ∈ F) → ∀ y ∈ F, m ^ k • y ∈ F := by
    intro m k hm
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
      intro y hy
      rw [pow_succ', mul_nsmul']
      exact hm _ (ih y hy)
  rw [mul_nsmul']
  exact hpow p a hinv.1 _ (hpow q b hinv.2 x hx)

private lemma eq_univ_of_zero_limitPoint {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {F : Set Circle1} (hF : IsClosed F) (hinv : IsSemigroupInv p q F)
    (h0lim : ∀ ε > 0, ∃ r : ℝ, (r : Circle1) ∈ F ∧ 0 < |r| ∧ |r| < ε) :
    F = Set.univ := by
  have h0F : (0 : Circle1) ∈ F := by
    have hpre_closed : IsClosed ((fun r : ℝ => (r : Circle1)) ⁻¹' F) :=
      hF.preimage (AddCircle.continuous_mk' 1)
    have h0_cl : (0 : ℝ) ∈ closure ((fun r : ℝ => (r : Circle1)) ⁻¹' F) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, hrF, _, hr_lt⟩ := h0lim ε hε
      exact ⟨r, hrF, by simpa [Real.dist_eq] using hr_lt⟩
    rw [hpre_closed.closure_eq] at h0_cl
    exact h0_cl
  refine eq_univ_of_closed_approx hF fun y ε hε => ?_
  set δ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
  have hδ_4 : δ ≤ 1 / 4 := min_le_right _ _
  set y₀ := Int.fract y
  have hy₀_0 : 0 ≤ y₀ := Int.fract_nonneg y
  have hy₀_1 : y₀ < 1 := Int.fract_lt_one y
  have hy_decomp : y = y₀ + (⌊y⌋ : ℝ) := by dsimp [y₀]; rw [Int.fract]; ring
  -- If `y₀ < δ` or `1 - δ < y₀`, the integer point `0 ∈ F` is already within `δ < ε` of `y`!
  by_cases hy_lo : y₀ < δ
  · refine ⟨(⌊y⌋ : ℝ), ?_, ?_⟩
    · have : ((⌊y⌋ : ℝ) : Circle1) = (0 : Circle1) := by
        have h := coe_add_int 0 ⌊y⌋; rw [zero_add] at h; exact h
      rw [this]; exact h0F
    · have hsub : (⌊y⌋ : ℝ) - y = -y₀ := by linarith [hy_decomp]
      rw [hsub, abs_neg, abs_of_nonneg hy₀_0]
      linarith
  · by_cases hy_hi : 1 - δ < y₀
    · refine ⟨(⌊y⌋ : ℝ) + 1, ?_, ?_⟩
      · have : (((⌊y⌋ : ℝ) + 1 : ℝ) : Circle1) = (0 : Circle1) := by
          have h := coe_add_int 0 (⌊y⌋ + 1)
          rw [zero_add, Int.cast_add, Int.cast_one] at h
          exact h
        rw [this]; exact h0F
      · have hsub : (⌊y⌋ : ℝ) + 1 - y = 1 - y₀ := by linarith [hy_decomp]
        rw [hsub, abs_of_pos (by linarith)]
        linarith
    · push Not at hy_lo hy_hi
      obtain ⟨R, hR1, hR⟩ := nonlacunary_semigroup hp hq hcop hδ_pos
      obtain ⟨r, hrF, hr_pos_abs, hr_lt⟩ := h0lim (δ / R) (div_pos hδ_pos (by linarith))
      rcases lt_or_gt_of_ne (abs_pos.mp hr_pos_abs) with hr_neg | hr_pos
      · -- `r < 0`: stretch `-r > 0` to approximate `1 - y₀`, then shift by `⌊y⌋ + 1`!
        set r' := -r
        have hr'_pos : 0 < r' := by dsimp [r']; linarith
        have hr'_lt : r' < δ / R := by dsimp [r']; rw [abs_of_neg hr_neg] at hr_lt; exact hr_lt
        have ht_ge : R ≤ (1 - y₀) / r' := by
          rw [le_div_iff₀ hr'_pos]
          have h1 : R * r' < δ := by
            have := mul_lt_mul_of_pos_left hr'_lt (by linarith : 0 < R)
            rwa [mul_div_cancel₀ _ (by linarith : R ≠ 0)] at this
          linarith
        obtain ⟨a, b, hab_ge, hab_lt⟩ := hR ((1 - y₀) / r') ht_ge
        set s : ℕ := p ^ a * q ^ b
        have hs_mem : (((s : ℝ) * r : ℝ) : Circle1) ∈ F := by
          rw [← coe_nsmul]
          exact isSemigroupInv_pow_mul hinv a b hrF
        refine ⟨(s : ℝ) * r + (⌊y⌋ : ℝ) + 1, ?_, ?_⟩
        · have : ((s : ℝ) * r + (⌊y⌋ : ℝ) + 1 : ℝ) = (s : ℝ) * r + ((⌊y⌋ + 1 : ℤ) : ℝ) := by
            push_cast; ring
          rw [this, coe_add_int]
          exact hs_mem
        · have hge_r : 1 - y₀ ≤ (s : ℝ) * r' := (div_le_iff₀ hr'_pos).mp hab_ge
          have hlt_r : (s : ℝ) * r' < (1 + δ) * (1 - y₀) := by
            have := mul_lt_mul_of_pos_right hab_lt hr'_pos
            rwa [mul_assoc, div_mul_cancel₀ _ hr'_pos.ne'] at this
          have hdiff : (s : ℝ) * r + (⌊y⌋ : ℝ) + 1 - y = (1 - y₀) - (s : ℝ) * r' := by
            have hr_eq : r = -r' := by dsimp [r']; ring
            rw [hr_eq]; linarith [hy_decomp]
          rw [hdiff, abs_sub_comm, abs_of_nonneg (by linarith)]
          have : δ * (1 - y₀) ≤ δ := by nlinarith
          linarith
      · -- `r > 0`: stretch `r` to approximate `y₀`, then shift by `⌊y⌋`!
        have hr_lt' : r < δ / R := by rw [abs_of_pos hr_pos] at hr_lt; exact hr_lt
        have ht_ge : R ≤ y₀ / r := by
          rw [le_div_iff₀ hr_pos]
          have h1 : R * r < δ := by
            have := mul_lt_mul_of_pos_left hr_lt' (by linarith : 0 < R)
            rwa [mul_div_cancel₀ _ (by linarith : R ≠ 0)] at this
          linarith
        obtain ⟨a, b, hab_ge, hab_lt⟩ := hR (y₀ / r) ht_ge
        set s : ℕ := p ^ a * q ^ b
        have hs_mem : (((s : ℝ) * r : ℝ) : Circle1) ∈ F := by
          rw [← coe_nsmul]
          exact isSemigroupInv_pow_mul hinv a b hrF
        refine ⟨(s : ℝ) * r + (⌊y⌋ : ℝ), ?_, ?_⟩
        · rw [coe_add_int]; exact hs_mem
        · have hge_r : y₀ ≤ (s : ℝ) * r := (div_le_iff₀ hr_pos).mp hab_ge
          have hlt_r : (s : ℝ) * r < (1 + δ) * y₀ := by
            have := mul_lt_mul_of_pos_right hab_lt hr_pos
            rwa [mul_assoc, div_mul_cancel₀ _ hr_pos.ne'] at this
          have hdiff : (s : ℝ) * r + (⌊y⌋ : ℝ) - y = (s : ℝ) * r - y₀ := by linarith [hy_decomp]
          rw [hdiff, abs_of_nonneg (by linarith)]
          have : δ * y₀ ≤ δ := by nlinarith
          linarith

/-! ### Step 3 & 4: Rational limit point implies `F = Set.univ` (Boshernitzan Lemma 2.1) -/

private lemma eq_univ_of_mul_eq_univ {F : Set Circle1} (hF : IsClosed F)
    (h2 : ∀ x ∈ F, (2 : ℕ) • x ∈ F) {q : ℕ} (hq : 0 < q)
    (hsurj : (fun x : Circle1 => q • x) '' F = Set.univ) :
    F = Set.univ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  -- Cover `Circle1` by the `q` closed translates `F + k / q` (`k : Fin q`).
  let T : Fin q → Set Circle1 := fun k => (fun x : Circle1 => x + (((k.val : ℝ) / (q : ℝ) : ℝ) : Circle1)) '' F
  have hT_closed : ∀ k : Fin q, IsClosed (T k) := fun k => by
    have heq : T k = (fun x : Circle1 => x - (((k.val : ℝ) / (q : ℝ) : ℝ) : Circle1)) ⁻¹' F := by
      ext y
      simp only [T, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨y - (((k.val : ℝ) / (q : ℝ) : ℝ) : Circle1), hy, sub_add_cancel _ _⟩
    rw [heq]
    exact hF.preimage (continuous_id.sub continuous_const)
  have hT_union : (⋃ k : Fin q, T k) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    have hqy : q • y ∈ (fun x : Circle1 => q • x) '' F := by rw [hsurj]; trivial
    obtain ⟨x, hxF, hqx⟩ := hqy
    dsimp only at hqx
    obtain ⟨r, hr_mem, hr_eq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (y - x)
    have hq_zero : q • (y - x) = 0 := by rw [smul_sub, hqx, sub_self]
    rw [← hr_eq, coe_nsmul] at hq_zero
    have hqr_int : ∃ z : ℤ, (q : ℝ) * r = (z : ℝ) := by
      have h0 : (((q : ℝ) * r : ℝ) : Circle1) = ((0 : ℝ) : Circle1) := hq_zero
      rw [QuotientAddGroup.eq] at h0
      obtain ⟨z, hz⟩ := h0
      refine ⟨-z, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hz
      have : (z : ℝ) = 0 - (q : ℝ) * r := by simpa using hz
      push_cast; linarith
    obtain ⟨z, hz⟩ := hqr_int
    have hz_nn : 0 ≤ z := by
      have : (0 : ℝ) ≤ (z : ℝ) := by rw [← hz]; exact mul_nonneg (Nat.cast_nonneg q) hr_mem.1
      exact_mod_cast this
    have hz_lt : z.toNat < q := by
      have h1 : (z : ℝ) < (q : ℝ) := by
        rw [← hz]
        calc (q : ℝ) * r < (q : ℝ) * 1 := mul_lt_mul_of_pos_left hr_mem.2 (Nat.cast_pos.mpr hq)
          _ = (q : ℝ) := mul_one _
      have h2' : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_nn
      exact_mod_cast (h2'.symm ▸ h1)
    refine ⟨⟨z.toNat, hz_lt⟩, x, hxF, ?_⟩
    dsimp only
    have hr_val : r = (z.toNat : ℝ) / (q : ℝ) := by
      have h2' : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_nn
      rw [h2', ← hz, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne')]
    rw [← hr_val, hr_eq, add_sub_cancel]
  -- By Baire category on compact Hausdorff `Circle1`, some `T k` (hence `F`) has nonempty interior!
  obtain ⟨k, hTk_int⟩ := nonempty_interior_of_iUnion_of_closed hT_closed hT_union
  obtain ⟨y₀, hy₀_int⟩ := hTk_int
  set c : Circle1 := (((k.val : ℝ) / (q : ℝ) : ℝ) : Circle1)
  have hF_int : (interior F).Nonempty := by
    refine ⟨y₀ - c, ?_⟩
    have hTk_eq : T k = (fun x : Circle1 => x - c) ⁻¹' F := by
      ext z
      simp only [T, c, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hz; exact ⟨z - (((k.val : ℝ) / (q : ℝ) : ℝ) : Circle1), hz, sub_add_cancel _ _⟩
    have hopen : IsOpen ((fun x : Circle1 => x + c) ⁻¹' interior (T k)) :=
      isOpen_interior.preimage (continuous_id.add continuous_const)
    have hsubF : (fun x : Circle1 => x + c) ⁻¹' interior (T k) ⊆ F := fun z hz => by
      have hzT : z + c ∈ T k := interior_subset hz
      rw [hTk_eq] at hzT
      simpa using hzT
    exact interior_maximal hsubF hopen (by simpa using hy₀_int)
  obtain ⟨x₀, hx₀_int⟩ := hF_int
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  have hpre_open : IsOpen ((fun r : ℝ => (r : Circle1)) ⁻¹' interior F) :=
    isOpen_interior.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open r₀ hx₀_int
  -- Choose `m : ℕ` with `1 / 2^m < ε`; then `2^m • (r₀ - ε, r₀ + ε)` covers all of `Circle1`!
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have h2m_gt : 1 / ε < (2 : ℝ) ^ m := by
    have hnat : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hinv_lt : 1 / (2 : ℝ) ^ m < ε := by
    rw [div_lt_iff₀ h2m_pos]
    rw [div_lt_iff₀ hε] at h2m_gt
    linarith
  have hpow2 : ∀ (j : ℕ) (x : Circle1), x ∈ F → (2 ^ j : ℕ) • x ∈ F := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [pow_succ', mul_nsmul']
      exact h2 _ (ih x hx)
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨ry, rfl⟩ := QuotientAddGroup.mk_surjective y
  set s := Int.fract (ry - (2 : ℝ) ^ m * r₀)
  set t := r₀ + s / (2 : ℝ) ^ m
  have ht_ball : t ∈ Metric.ball r₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hs0 : 0 ≤ s := Int.fract_nonneg _
    have hs1 : s < 1 := Int.fract_lt_one _
    have hdiff : t - r₀ = s / (2 : ℝ) ^ m := by dsimp [t]; ring
    rw [hdiff, abs_of_nonneg (div_nonneg hs0 h2m_pos.le)]
    calc s / (2 : ℝ) ^ m < 1 / (2 : ℝ) ^ m := div_lt_div_of_pos_right hs1 h2m_pos
      _ < ε := hinv_lt
  have htF : (t : Circle1) ∈ F := interior_subset (hball ht_ball)
  have h2mtF : (2 ^ m : ℕ) • (t : Circle1) ∈ F := hpow2 m _ htF
  have h2mt_eq : (2 ^ m : ℕ) • (t : Circle1) = (ry : Circle1) := by
    rw [coe_nsmul]
    have hcalc : ((2 ^ m : ℕ) : ℝ) * t = ry + ((-⌊ry - (2 : ℝ) ^ m * r₀⌋ : ℤ) : ℝ) := by
      dsimp [t, s]
      push_cast
      rw [mul_add, mul_div_cancel₀ _ h2m_pos.ne', Int.fract]
      ring
    rw [hcalc]
    exact coe_add_int ry (-⌊ry - (2 : ℝ) ^ m * r₀⌋)
  rwa [h2mt_eq] at h2mtF

private lemma eq_univ_of_rational_limitPoint {F : Set Circle1} (hF : IsClosed F)
    (hinv : IsSemigroupInv 2 3 F) {q : ℕ} (hq : 0 < q) {x₀ : Circle1}
    (hx₀_rat : q • x₀ = 0)
    (hlim : ∀ ε > 0, ∃ x ∈ F, ∃ r : ℝ, x - x₀ = (r : Circle1) ∧ 0 < |r| ∧ |r| < ε) :
    F = Set.univ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set G : Set Circle1 := (fun x : Circle1 => q • x) '' F
  have hG_closed : IsClosed G :=
    (hF.isCompact.image (continuous_nsmul q)).isClosed
  have hG_inv : IsSemigroupInv 2 3 G := by
    constructor <;> rintro _ ⟨x, hxF, rfl⟩
    · exact ⟨2 • x, hinv.1 x hxF, by rw [← mul_nsmul, mul_comm, mul_nsmul]⟩
    · exact ⟨3 • x, hinv.2 x hxF, by rw [← mul_nsmul, mul_comm, mul_nsmul]⟩
  have hG_0lim : ∀ ε > 0, ∃ r : ℝ, (r : Circle1) ∈ G ∧ 0 < |r| ∧ |r| < ε := by
    intro ε hε
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    obtain ⟨x, hxF, r, hxr, hr_pos, hr_lt⟩ := hlim (ε / (q : ℝ)) (div_pos hε hq_pos)
    refine ⟨(q : ℝ) * r, ?_, ?_, ?_⟩
    · refine ⟨x, hxF, ?_⟩
      dsimp only
      have h1 : q • (x - x₀) = q • x := by rw [smul_sub, hx₀_rat, sub_zero]
      rw [← h1, hxr, coe_nsmul]
    · rw [abs_mul, abs_of_pos hq_pos]; exact mul_pos hq_pos hr_pos
    · rw [abs_mul, abs_of_pos hq_pos]
      have := mul_lt_mul_of_pos_left hr_lt hq_pos
      rwa [mul_div_cancel₀ _ hq_pos.ne'] at this
  have hG_univ : G = Set.univ :=
    eq_univ_of_zero_limitPoint (p := 2) (q := 3) (by omega) (by omega) (by decide) hG_closed hG_inv hG_0lim
  exact eq_univ_of_mul_eq_univ hF hinv.1 hq hG_univ

/-! ### Step 5: Every nonempty closed `S(2, 3)`-invariant subset contains a rational (Boshernitzan Lemma 2.2) -/

/-- If `N ⊆ Circle1` is closed, infinite, and `S(p, q)`-invariant (with coprime `p, q ≥ 2`),
then `N - N = Set.univ`. -/
private lemma diff_eq_univ_of_infinite {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {N : Set Circle1} (hN_closed : IsClosed N) (hN_inf : N.Infinite) (hinv : IsSemigroupInv p q N) :
    (fun z : Circle1 × Circle1 => z.1 - z.2) '' (N ×ˢ N) = Set.univ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set D : Set Circle1 := (fun z : Circle1 × Circle1 => z.1 - z.2) '' (N ×ˢ N)
  have hD_closed : IsClosed D :=
    ((hN_closed.isCompact.prod hN_closed.isCompact).image (continuous_fst.sub continuous_snd)).isClosed
  have hD_inv : IsSemigroupInv p q D := by
    constructor <;> rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    · exact ⟨(p • u, p • v), ⟨hinv.1 u hu, hinv.1 v hv⟩, (smul_sub p u v).symm⟩
    · exact ⟨(q • u, q • v), ⟨hinv.2 u hu, hinv.2 v hv⟩, (smul_sub q u v).symm⟩
  have hD_0lim : ∀ ε > 0, ∃ r : ℝ, (r : Circle1) ∈ D ∧ 0 < |r| ∧ |r| < ε := by
    intro ε hε
    obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε)
    have hL_pos : 0 < L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      rw [hL0, Nat.cast_zero] at hL
      have : (0 : ℝ) < 1 / ε := by positivity
      linarith
    have hL_inv : (1 : ℝ) / (L : ℝ) < ε := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hL_pos)]
      rw [div_lt_iff₀ hε] at hL
      linarith
    -- Pick `L + 1` distinct points in `N`, lift each to `[0, 1)`, apply pigeonhole to `L` bins!
    obtain ⟨S, hSN, hScard⟩ := hN_inf.exists_subset_card_eq (L + 1)
    have hEquiv : Fin (L + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
    let lift : Circle1 → ℝ := fun x => (AddCircle.equivIco (1 : ℝ) 0 x).1
    have hlift_mem : ∀ x : Circle1, lift x ∈ Set.Ico (0 : ℝ) 1 := fun x => by
      have := (AddCircle.equivIco (1 : ℝ) 0 x).2
      simpa using this
    have hlift_coe : ∀ x : Circle1, (lift x : Circle1) = x := fun x =>
      AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x)
    let bin : Fin (L + 1) → Fin L := fun i =>
      ⟨⌊(L : ℝ) * lift (hEquiv i).1⌋₊, by
        rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg L) (hlift_mem _).1)]
        calc (L : ℝ) * lift (hEquiv i).1 < (L : ℝ) * 1 :=
              mul_lt_mul_of_pos_left (hlift_mem _).2 (Nat.cast_pos.mpr hL_pos)
          _ = (L : ℝ) := mul_one _⟩
    have hcard : Fintype.card (Fin L) < Fintype.card (Fin (L + 1)) := by simp
    obtain ⟨i, j, hij, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
    set u : Circle1 := (hEquiv i).1
    set v : Circle1 := (hEquiv j).1
    have huN : u ∈ N := hSN (hEquiv i).2
    have hvN : v ∈ N := hSN (hEquiv j).2
    have huv_ne : u ≠ v := fun h => hij (hEquiv.injective (Subtype.ext h))
    have hlift_ne : lift u ≠ lift v := fun h => huv_ne (by rw [← hlift_coe u, ← hlift_coe v, h])
    refine ⟨lift u - lift v, ?_, abs_pos.mpr (sub_ne_zero.mpr hlift_ne), ?_⟩
    · refine ⟨(u, v), ⟨huN, hvN⟩, ?_⟩
      dsimp only
      conv_lhs => rw [← hlift_coe u, ← hlift_coe v]
      exact (QuotientAddGroup.mk_sub _ _ _).symm
    · have hfl : ⌊(L : ℝ) * lift u⌋₊ = ⌊(L : ℝ) * lift v⌋₊ := congrArg Fin.val hbin_eq
      set m := ⌊(L : ℝ) * lift u⌋₊
      have h1a : (m : ℝ) ≤ (L : ℝ) * lift u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (hlift_mem u).1)
      have h1b : (L : ℝ) * lift u < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2a : (m : ℝ) ≤ (L : ℝ) * lift v := by
        rw [hfl]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (hlift_mem v).1)
      have h2b : (L : ℝ) * lift v < (m : ℝ) + 1 := by
        rw [hfl]; exact Nat.lt_floor_add_one _
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have habs : |lift u - lift v| < 1 / (L : ℝ) := by
        rw [abs_lt, lt_div_iff₀ hLpos, ← neg_div, div_lt_iff₀ hLpos]
        constructor <;> linarith
      exact lt_trans habs hL_inv
  exact eq_univ_of_zero_limitPoint hp hq hcop hD_closed hD_inv hD_0lim

/-- **Boshernitzan Lemma 2.2**: every nonempty closed `S(2, 3)`-invariant subset of `Circle1`
contains a rational point (a torsion element `q • x = 0`, `q > 0`). -/
private lemma exists_rational_mem_of_closed_invariant {M : Set Circle1}
    (hM_closed : IsClosed M) (hM_ne : M.Nonempty) (hM_inv : IsSemigroupInv 2 3 M) :
    ∃ q : ℕ, 0 < q ∧ ∃ x ∈ M, q • x = 0 := by
  by_contra hno_rat
  push Not at hno_rat
  -- Show `M = Set.univ` by proving `M` is `1 / 5^m`-dense for every `m : ℕ`!
  have hM_univ : M = Set.univ := by
    refine eq_univ_of_closed_approx hM_closed fun y ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    set q : ℕ := 5 ^ m
    have hq_pos : 0 < q := pow_pos (by omega) m
    have h5m_gt : 1 / ε < (q : ℝ) := by
      have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      have h5 : (2 : ℝ) ^ m ≤ (5 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      dsimp [q]; push_cast; linarith
    have hinv_q : 1 / (q : ℝ) < ε := by
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      rw [div_lt_iff₀ hq_r]; rw [div_lt_iff₀ hε] at h5m_gt; linarith
    -- Euler's theorem for `2` and `3` modulo `q = 5^m`: `p₁ = 2^φ(q) ≡ 1`, `p₂ = 3^φ(q) ≡ 1 [MOD q]`.
    set d : ℕ := Nat.totient q
    have hd_pos : 0 < d := Nat.totient_pos.mpr hq_pos
    have hcop2q : Nat.Coprime 2 q := (by decide : Nat.Coprime 2 5).pow_right m
    have hcop3q : Nat.Coprime 3 q := (by decide : Nat.Coprime 3 5).pow_right m
    have h2d_mod : 2 ^ d ≡ 1 [MOD q] := Nat.ModEq.pow_totient hcop2q
    have h3d_mod : 3 ^ d ≡ 1 [MOD q] := Nat.ModEq.pow_totient hcop3q
    set p₁ : ℕ := 2 ^ d
    set p₂ : ℕ := 3 ^ d
    have hp₁ : 2 ≤ p₁ := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd_pos; omega
    have hp₂ : 2 ≤ p₂ := by
      have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by omega) hd_pos; omega
    have hcop12 : Nat.Coprime p₁ p₂ := ((by decide : Nat.Coprime 2 3).pow_left d).pow_right d
    have hM_inv_d : IsSemigroupInv p₁ p₂ M := by
      constructor
      · intro x hx; simpa using isSemigroupInv_pow_mul hM_inv d 0 hx
      · intro x hx; simpa using isSemigroupInv_pow_mul hM_inv 0 d hx
    -- Helper: multiplying `1 / q : Circle1` by `p₁` or `p₂` fixes it!
    set step : Circle1 := (((1 : ℝ) / (q : ℝ) : ℝ) : Circle1)
    have hfix_step : ∀ p : ℕ, 1 ≤ p → p ≡ 1 [MOD q] → p • step = step := fun p hp1 hmod => by
      have hdvd : q ∣ p - 1 := by
        have := (Nat.modEq_iff_dvd' hp1).mp hmod.symm
        exact this
      obtain ⟨t, ht⟩ := hdvd
      have hp_eq : (p : ℝ) = 1 + (q : ℝ) * (t : ℝ) := by
        have : p = 1 + q * t := by omega
        exact_mod_cast this
      dsimp [step]
      have hcalc : (p : ℝ) * (1 / (q : ℝ)) = 1 / (q : ℝ) + ((t : ℤ) : ℝ) := by
        rw [hp_eq]
        have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        push_cast
        field_simp [hqne]
      rw [coe_nsmul, hcalc, coe_add_int]
    have hp₁_step : p₁ • step = step := hfix_step p₁ (by omega) h2d_mod
    have hp₂_step : p₂ • step = step := hfix_step p₂ (by omega) h3d_mod
    -- Build nested sets `N 0 = M`, `N (k + 1) = {x ∈ N k | x + step ∈ N k}`.
    let N : ℕ → Set Circle1 := Nat.rec M fun _ prev => prev ∩ (fun x => x + step) ⁻¹' prev
    have hN_prop : ∀ k : ℕ, IsClosed (N k) ∧ (N k).Nonempty ∧ IsSemigroupInv p₁ p₂ (N k) ∧ N k ⊆ M := by
      intro k
      induction k with
      | zero => exact ⟨hM_closed, hM_ne, hM_inv_d, Set.Subset.rfl⟩
      | succ k ih =>
        obtain ⟨hNk_cl, hNk_ne, hNk_inv, hNk_sub⟩ := ih
        have hcl : IsClosed (N (k + 1)) :=
          hNk_cl.inter (hNk_cl.preimage (continuous_id.add continuous_const))
        have hsub : N (k + 1) ⊆ M := fun x hx => hNk_sub hx.1
        have hinv_next : IsSemigroupInv p₁ p₂ (N (k + 1)) := by
          constructor
          · intro x ⟨hx1, hx2⟩
            refine ⟨hNk_inv.1 x hx1, ?_⟩
            show p₁ • x + step ∈ N k
            rw [← hp₁_step, ← smul_add]
            exact hNk_inv.1 _ hx2
          · intro x ⟨hx1, hx2⟩
            refine ⟨hNk_inv.2 x hx1, ?_⟩
            show p₂ • x + step ∈ N k
            rw [← hp₂_step, ← smul_add]
            exact hNk_inv.2 _ hx2
        -- `N k` must be infinite (any finite `×p₁`-invariant subset contains a rational point!).
        have hNk_inf : (N k).Infinite := by
          intro hfin
          obtain ⟨x₀, hx₀⟩ := hNk_ne
          have horb : ∀ j : ℕ, (p₁ ^ j) • x₀ ∈ N k := fun j => by
            simpa using isSemigroupInv_pow_mul hNk_inv j 0 hx₀
          let S := hfin.toFinset
          let f : Fin (S.card + 1) → S := fun n => ⟨(p₁ ^ n.val) • x₀, hfin.mem_toFinset.mpr (horb n.val)⟩
          obtain ⟨i', j', hij', heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
          set i := i'.val
          set j := j'.val
          have hij : i ≠ j := Fin.val_ne_of_ne hij'
          have hval : (p₁ ^ i) • x₀ = (p₁ ^ j) • x₀ := congrArg Subtype.val heq
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hlt_p : p₁ ^ i < p₁ ^ j := Nat.pow_lt_pow_right (by omega) hlt
            have hsub0 : (p₁ ^ j - p₁ ^ i) • x₀ = 0 := by
              have hadd : (p₁ ^ j - p₁ ^ i) • x₀ + (p₁ ^ i) • x₀ = (p₁ ^ j) • x₀ := by
                rw [← add_nsmul, Nat.sub_add_cancel hlt_p.le]
              rw [hval] at hadd
              simpa using hadd
            exact hno_rat (p₁ ^ j - p₁ ^ i) (by omega) x₀ (hNk_sub hx₀) hsub0
          · have hlt_p : p₁ ^ j < p₁ ^ i := Nat.pow_lt_pow_right (by omega) hgt
            have hsub0 : (p₁ ^ i - p₁ ^ j) • x₀ = 0 := by
              have hadd : (p₁ ^ i - p₁ ^ j) • x₀ + (p₁ ^ j) • x₀ = (p₁ ^ i) • x₀ := by
                rw [← add_nsmul, Nat.sub_add_cancel hlt_p.le]
              rw [← hval] at hadd
              simpa using hadd
            exact hno_rat (p₁ ^ i - p₁ ^ j) (by omega) x₀ (hNk_sub hx₀) hsub0
        have hdiff := diff_eq_univ_of_infinite hp₁ hp₂ hcop12 hNk_cl hNk_inf hNk_inv
        have hstep_mem : step ∈ (fun z : Circle1 × Circle1 => z.1 - z.2) '' (N k ×ˢ N k) := by
          rw [hdiff]; trivial
        obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ := hstep_mem
        dsimp only at huv
        have hne_next : (N (k + 1)).Nonempty := by
          refine ⟨v, hv, ?_⟩
          show v + step ∈ N k
          have : v + step = u := by rw [← huv]; abel
          rwa [this]
        exact ⟨hcl, hne_next, hinv_next, hsub⟩
    -- Every `x ∈ N k` has `x + j • step ∈ M` for all `j ≤ k`.
    have hN_chain : ∀ k : ℕ, ∀ x ∈ N k, ∀ j ≤ k, x + j • step ∈ M := by
      intro k
      induction k with
      | zero =>
        intro x hx j hj
        have hj0 : j = 0 := by omega
        subst hj0
        dsimp only [N] at hx
        simpa using hx
      | succ k ih =>
        intro x hx j hj
        cases j with
        | zero => simpa using (hN_prop (k + 1)).2.2.2 hx
        | succ j' =>
          have h1 : x + step ∈ N k := hx.2
          have h2 := ih (x + step) h1 j' (by omega)
          have heq : x + (j' + 1) • step = (x + step) + j' • step := by
            rw [succ_nsmul]; abel
          rwa [heq]
    obtain ⟨x, hx⟩ := (hN_prop (q - 1)).2.1
    obtain ⟨r_x, rfl⟩ := QuotientAddGroup.mk_surjective x
    set t := Int.fract (y - r_x)
    set j := ⌊(q : ℝ) * t⌋₊
    have hj_lt : j < q := by
      rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg _))]
      calc (q : ℝ) * t < (q : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) (Nat.cast_pos.mpr hq_pos)
        _ = (q : ℝ) := mul_one _
    have hx_jM : (r_x : Circle1) + j • step ∈ M := hN_chain (q - 1) _ hx j (by omega)
    refine ⟨r_x + (j : ℝ) / (q : ℝ) + (⌊y - r_x⌋ : ℝ), ?_, ?_⟩
    · rw [coe_add_int]
      have heq : ((r_x + (j : ℝ) / (q : ℝ) : ℝ) : Circle1) = (r_x : Circle1) + j • step := by
        dsimp [step]
        rw [coe_nsmul, mul_one_div]
      rw [heq]; exact hx_jM
    · have hj_le : (j : ℝ) ≤ (q : ℝ) * t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg _))
      have ht_lt : (q : ℝ) * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hdiff : r_x + (j : ℝ) / (q : ℝ) + (⌊y - r_x⌋ : ℝ) - y = (j : ℝ) / (q : ℝ) - t := by
        dsimp [t]; rw [Int.fract]; ring
      rw [hdiff, abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ hq_r]; linarith)]
      have hlt_q : t - (j : ℝ) / (q : ℝ) < 1 / (q : ℝ) := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hq_r]; linarith
      exact lt_trans hlt_q hinv_q
  have h0M : (0 : Circle1) ∈ M := by rw [hM_univ]; trivial
  exact hno_rat 1 one_pos 0 h0M (by simp)

end Helpers

/-- **Furstenberg's theorem** [Fur67] (the $\times 2, \times 3$ case). For every irrational
number $\xi$, the two-parameter family $(\{\xi \, 2^m 3^n\})_{m, n \ge 1}$ is dense modulo
one. -/
theorem furstenberg_two_three (ξ : ℝ) (hξ : Irrational ξ) :
    Dense {x : AddCircle (1 : ℝ) |
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = ↑(ξ * (2 ^ m * 3 ^ n : ℕ))} := by
  set A : Set Circle1 := {x : Circle1 | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = ↑(ξ * (2 ^ m * 3 ^ n : ℕ))}
  set F : Set Circle1 := closure A
  have hA_inv : IsSemigroupInv 2 3 A := by
    constructor
    · rintro _ ⟨m, n, hm, hn, rfl⟩
      refine ⟨m + 1, n, by omega, hn, ?_⟩
      rw [coe_nsmul]
      congr 1
      push_cast
      ring
    · rintro _ ⟨m, n, hm, hn, rfl⟩
      refine ⟨m, n + 1, hm, by omega, ?_⟩
      rw [coe_nsmul]
      congr 1
      push_cast
      ring
  have hF_inv : IsSemigroupInv 2 3 F := by
    constructor
    · intro x hx
      have hmap : (2 : ℕ) • x ∈ (fun y : Circle1 => (2 : ℕ) • y) '' closure A := ⟨x, hx, rfl⟩
      have hsub := image_closure_subset_closure_image (continuous_nsmul (2 : ℕ)) (s := A)
      have himg : (fun y : Circle1 => (2 : ℕ) • y) '' A ⊆ A := by
        rintro _ ⟨y, hy, rfl⟩; exact hA_inv.1 y hy
      exact closure_mono himg (hsub hmap)
    · intro x hx
      have hmap : (3 : ℕ) • x ∈ (fun y : Circle1 => (3 : ℕ) • y) '' closure A := ⟨x, hx, rfl⟩
      have hsub := image_closure_subset_closure_image (continuous_nsmul (3 : ℕ)) (s := A)
      have himg : (fun y : Circle1 => (3 : ℕ) • y) '' A ⊆ A := by
        rintro _ ⟨y, hy, rfl⟩; exact hA_inv.2 y hy
      exact closure_mono himg (hsub hmap)
  have hF_ne : F.Nonempty := ⟨↑(ξ * (2 ^ 1 * 3 ^ 1 : ℕ)), subset_closure ⟨1, 1, one_pos, one_pos, rfl⟩⟩
  -- Boshernitzan Lemma 2.2 gives a rational point `x₀ ∈ F` (`q • x₀ = 0`, `q > 0`).
  obtain ⟨q, hq, x₀, hx₀F, hx₀_rat⟩ := exists_rational_mem_of_closed_invariant isClosed_closure hF_ne hF_inv
  -- No point of `A` can equal `x₀`, since `ξ` is irrational!
  have hx₀_not_A : x₀ ∉ A := by
    rintro ⟨m, n, _, _, rfl⟩
    rw [coe_nsmul] at hx₀_rat
    have h0 : ((((q : ℝ) * (ξ * ((2 ^ m * 3 ^ n : ℕ) : ℝ)) : ℝ)) : Circle1) = ((0 : ℝ) : Circle1) := hx₀_rat
    rw [QuotientAddGroup.eq] at h0
    obtain ⟨z, hz⟩ := h0
    simp only [zsmul_eq_mul, mul_one] at hz
    have hden_pos : 0 < q * (2 ^ m * 3 ^ n) := mul_pos hq (mul_pos (pow_pos two_pos m) (pow_pos (by omega) n))
    apply hξ
    refine ⟨(-z : ℚ) / ((q * (2 ^ m * 3 ^ n) : ℕ) : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff (by positivity)]
    have : (z : ℝ) = 0 - (q : ℝ) * (ξ * ((2 : ℝ) ^ m * (3 : ℝ) ^ n)) := by simpa using hz
    linarith
  -- Therefore `x₀` is a rational limit point of `F`, so `F = Set.univ` by Boshernitzan Lemma 2.1!
  have hx₀_lim : ∀ ε > 0, ∃ x ∈ F, ∃ r : ℝ, x - x₀ = (r : Circle1) ∧ 0 < |r| ∧ |r| < ε := by
    intro ε hε
    obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
    have hopen : IsOpen ((fun t : ℝ => (t : Circle1)) '' Metric.ball r₀ ε) :=
      QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
    have hmem : (r₀ : Circle1) ∈ (fun t : ℝ => (t : Circle1)) '' Metric.ball r₀ ε :=
      ⟨r₀, Metric.mem_ball_self hε, rfl⟩
    obtain ⟨x, ⟨t, ht_ball, rfl⟩, hxA⟩ := mem_closure_iff.mp hx₀F _ hopen hmem
    refine ⟨(t : Circle1), subset_closure hxA, t - r₀, ?_, ?_, ?_⟩
    · exact (QuotientAddGroup.mk_sub _ t r₀).symm
    · refine abs_pos.mpr fun h0 => ?_
      have htr : t = r₀ := sub_eq_zero.mp h0
      exact hx₀_not_A (htr ▸ hxA)
    · simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
  have hF_univ : F = Set.univ := eq_univ_of_rational_limitPoint isClosed_closure hF_inv hq hx₀_rat hx₀_lim
  exact dense_iff_closure_eq.mpr hF_univ

end Bugeaud06
