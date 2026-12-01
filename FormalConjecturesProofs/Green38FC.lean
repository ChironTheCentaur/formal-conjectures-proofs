module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p
abbrev 𝔽₇ (n : ℕ) := 𝔽 7 n

open Filter Set
open scoped Pointwise

namespace Green38

def IntersectsOnlyAtZero {n : ℕ} (A : Finset (𝔽₇ n)) : Prop :=
  ∀ a ∈ A - A, (∀ i, a i ∈ ({-1, 0, 1} : Finset (ZMod 7))) → a = 0

def ValidCardinalities (n : ℕ) : Set ℕ :=
  { (A.card) | (A : Finset (𝔽₇ n)) (_ : IntersectsOnlyAtZero A) }

noncomputable def LargestAdmissibleCardinality : ℕ → ℝ := fun n ↦
  (sSup (ValidCardinalities n) : ℕ)

noncomputable def C₂ : ℝ := (7 * Real.cos (Real.pi / 7)) / (1 + Real.cos (Real.pi / 7))

section Proof

private lemma cos_pi_div_seven_pos : 0 < Real.cos (Real.pi / 7) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma C₂_pos : 0 < C₂ := by
  have hc := cos_pi_div_seven_pos
  unfold C₂
  positivity

private lemma cos_two_pi_mul_div_seven_ge_of_le_three {k : ℕ} (hk : k ≤ 3) :
    -Real.cos (Real.pi / 7) ≤ Real.cos (2 * Real.pi * (k : ℝ) / 7) := by
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have h6 : Real.cos (6 * Real.pi / 7) = -Real.cos (Real.pi / 7) := by
    rw [show (6 * Real.pi / 7 : ℝ) = Real.pi - Real.pi / 7 by ring, Real.cos_pi_sub]
  have hle6 : 2 * Real.pi * (k : ℝ) / 7 ≤ 6 * Real.pi / 7 := by
    have h1 : 2 * Real.pi * (k : ℝ) / 7 ≤ 2 * Real.pi * 3 / 7 := by gcongr
    linarith
  rw [← h6]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by linarith⟩
    ⟨by positivity, by linarith⟩
    hle6

private lemma cos_two_pi_mul_div_seven_ge (j : ZMod 7) :
    -Real.cos (Real.pi / 7) ≤ Real.cos (2 * Real.pi * (j.val : ℝ) / 7) := by
  have hj : j.val < 7 := j.val_lt
  by_cases h : j.val ≤ 3
  · exact cos_two_pi_mul_div_seven_ge_of_le_three h
  · have hcast : ((7 - j.val : ℕ) : ℝ) = 7 - (j.val : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have heq :
        2 * Real.pi * (j.val : ℝ) / 7 =
          2 * Real.pi - 2 * Real.pi * ((7 - j.val : ℕ) : ℝ) / 7 := by
      rw [hcast]
      ring
    rw [heq, Real.cos_two_pi_sub]
    exact cos_two_pi_mul_div_seven_ge_of_le_three (by omega)

private lemma cos_two_pi_mul_div_seven_lt_one_of_le_three {m : ℕ} (hm0 : 0 < m) (hm3 : m ≤ 3) :
    Real.cos (2 * Real.pi * (m : ℝ) / 7) < 1 := by
  have hm0' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hm3' : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
  have hpi := Real.pi_pos
  have hle6 : 2 * Real.pi * (m : ℝ) / 7 ≤ 6 * Real.pi / 7 := by
    have h1 : 2 * Real.pi * (m : ℝ) / 7 ≤ 2 * Real.pi * 3 / 7 := by gcongr
    linarith
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos
    ⟨le_rfl, by linarith⟩
    ⟨by positivity, by linarith⟩
    (by positivity)

private lemma cos_two_pi_mul_div_seven_lt_one {k : ZMod 7} (hk : k ≠ 0) :
    Real.cos (2 * Real.pi * (k.val : ℝ) / 7) < 1 := by
  have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h => hk ((ZMod.val_eq_zero k).mp h)
  have hklt : k.val < 7 := k.val_lt
  by_cases h : k.val ≤ 3
  · exact cos_two_pi_mul_div_seven_lt_one_of_le_three hk0 h
  · have hcast : ((7 - k.val : ℕ) : ℝ) = 7 - (k.val : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have heq :
        2 * Real.pi * (k.val : ℝ) / 7 =
          2 * Real.pi - 2 * Real.pi * ((7 - k.val : ℕ) : ℝ) / 7 := by
      rw [hcast]
      ring
    rw [heq, Real.cos_two_pi_sub]
    exact cos_two_pi_mul_div_seven_lt_one_of_le_three (by omega) (by omega)

private noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private lemma ω_pow_seven : ω ^ 7 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : ((7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 7) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma ω_pow_mod (m : ℕ) : ω ^ (m % 7) = ω ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 7]
  rw [pow_add, pow_mul, ω_pow_seven, one_pow, one_mul]

private lemma star_ω_mul_ω : starRingEnd ℂ ω * ω = 1 := by
  unfold ω
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : starRingEnd ℂ (2 * Real.pi * Complex.I / 7) + 2 * Real.pi * Complex.I / 7 = 0 := by
    simp [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
    ring
  rw [h, Complex.exp_zero]

private noncomputable def ψ (j x : ZMod 7) : ℂ := ω ^ (j * x).val

private lemma ψ_zero_right (j : ZMod 7) : ψ j 0 = 1 := by
  simp [ψ]

private lemma ψ_zero_left (x : ZMod 7) : ψ 0 x = 1 := by
  simp [ψ]

private lemma ψ_comm (j x : ZMod 7) : ψ j x = ψ x j := by
  simp [ψ, mul_comm]

private lemma ψ_add_right (j x y : ZMod 7) : ψ j (x + y) = ψ j x * ψ j y := by
  simp only [ψ, mul_add, ZMod.val_add, ω_pow_mod, pow_add]

private lemma ψ_add_left (j k x : ZMod 7) : ψ (j + k) x = ψ j x * ψ k x := by
  rw [ψ_comm, ψ_add_right, ψ_comm x j, ψ_comm x k]

private lemma star_ψ (j x : ZMod 7) : starRingEnd ℂ (ψ j x) = ψ j (-x) := by
  have hmul : starRingEnd ℂ (ψ j x) * ψ j x = 1 := by
    simp only [ψ, map_pow, ← mul_pow, star_ω_mul_ω, one_pow]
  calc starRingEnd ℂ (ψ j x)
      = starRingEnd ℂ (ψ j x) * 1 := (mul_one _).symm
    _ = starRingEnd ℂ (ψ j x) * (ψ j x * ψ j (-x)) := by
        rw [← ψ_add_right, add_neg_cancel, ψ_zero_right]
    _ = (starRingEnd ℂ (ψ j x) * ψ j x) * ψ j (-x) := by ring
    _ = ψ j (-x) := by rw [hmul, one_mul]

private lemma ψ_sub_right (j x y : ZMod 7) :
    ψ j (x - y) = ψ j x * starRingEnd ℂ (ψ j y) := by
  rw [sub_eq_add_neg, ψ_add_right, star_ψ]

private lemma ψ_one_right_eq_exp (j : ZMod 7) :
    ψ j 1 = Complex.exp (((2 * Real.pi * (j.val : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
  simp only [ψ, mul_one, ω, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma ψ_one_add_neg_one (j : ZMod 7) :
    ψ j 1 + ψ j (-1) = ((2 * Real.cos (2 * Real.pi * (j.val : ℝ) / 7) : ℝ) : ℂ) := by
  rw [← star_ψ, Complex.add_conj, ψ_one_right_eq_exp, Complex.exp_ofReal_mul_I_re]

private lemma ψ_one_left_ne_one {k : ZMod 7} (hk : k ≠ 0) : ψ 1 k ≠ 1 := by
  intro h
  have hre : (ψ 1 k).re = (1 : ℂ).re := congrArg Complex.re h
  rw [ψ_comm, ψ_one_right_eq_exp, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  linarith [cos_two_pi_mul_div_seven_lt_one hk]

private lemma sum_ψ (k : ZMod 7) : ∑ j : ZMod 7, ψ j k = if k = 0 then 7 else 0 := by
  split_ifs with hk
  · subst hk
    simp [ψ_zero_right]
  · have hshift : ∑ j : ZMod 7, ψ j k = ψ 1 k * ∑ j : ZMod 7, ψ j k := by
      calc ∑ j : ZMod 7, ψ j k
          = ∑ j : ZMod 7, ψ (1 + j) k :=
            (Fintype.sum_equiv (Equiv.addLeft (1 : ZMod 7)) _ _ (fun _ => rfl)).symm
        _ = ∑ j : ZMod 7, ψ 1 k * ψ j k :=
            Finset.sum_congr rfl fun j _ => ψ_add_left 1 j k
        _ = ψ 1 k * ∑ j : ZMod 7, ψ j k := (Finset.mul_sum _ _ _).symm
    have hmul : (ψ 1 k - 1) * ∑ j : ZMod 7, ψ j k = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (ψ_one_left_ne_one hk))

private noncomputable def M (d : ZMod 7) : ℝ :=
  if d = 0 then 1
  else if d = 1 ∨ d = -1 then 1 / (2 * Real.cos (Real.pi / 7))
  else 0

private noncomputable def chat (j : ZMod 7) : ℝ :=
  (1 / 7 : ℝ) * (1 + Real.cos (2 * Real.pi * (j.val : ℝ) / 7) / Real.cos (Real.pi / 7))

private lemma chat_nonneg (j : ZMod 7) : 0 ≤ chat j := by
  unfold chat
  have hc := cos_pi_div_seven_pos
  have hge := cos_two_pi_mul_div_seven_ge j
  have hdiv : -1 ≤ Real.cos (2 * Real.pi * (j.val : ℝ) / 7) / Real.cos (Real.pi / 7) := by
    rw [le_div_iff₀ hc]
    linarith
  linarith

private lemma chat_zero : chat 0 = 1 / C₂ := by
  unfold chat C₂
  have hc : Real.cos (Real.pi / 7) ≠ 0 := ne_of_gt cos_pi_div_seven_pos
  have hc1 : 1 + Real.cos (Real.pi / 7) ≠ 0 := by linarith [cos_pi_div_seven_pos]
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
  field_simp
  ring

private lemma fourier_inversion (d : ZMod 7) :
    (M d : ℂ) = ∑ j : ZMod 7, (chat j : ℂ) * ψ j d := by
  have hc : (Real.cos (Real.pi / 7) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt cos_pi_div_seven_pos
  have hterm : ∀ j : ZMod 7,
      (chat j : ℂ) * ψ j d =
        (1 / 7 : ℂ) * (ψ j d + (ψ j (d + 1) + ψ j (d - 1)) /
          (2 * (Real.cos (Real.pi / 7) : ℂ))) := by
    intro j
    have hsum := ψ_one_add_neg_one j
    have hadd1 : ψ j (d + 1) = ψ j d * ψ j 1 := ψ_add_right j d 1
    have hsub1 : ψ j (d - 1) = ψ j d * ψ j (-1) := by
      rw [sub_eq_add_neg, ψ_add_right]
    rw [hadd1, hsub1, ← mul_add, hsum]
    unfold chat
    push_cast
    field_simp
  have hsum : ∑ j : ZMod 7, (chat j : ℂ) * ψ j d =
      (1 / 7 : ℂ) * ((∑ j : ZMod 7, ψ j d) +
        ((∑ j : ZMod 7, ψ j (d + 1)) + (∑ j : ZMod 7, ψ j (d - 1))) /
          (2 * (Real.cos (Real.pi / 7) : ℂ))) := by
    calc ∑ j : ZMod 7, (chat j : ℂ) * ψ j d
        = ∑ j : ZMod 7, (1 / 7 : ℂ) * (ψ j d + (ψ j (d + 1) + ψ j (d - 1)) /
            (2 * (Real.cos (Real.pi / 7) : ℂ))) :=
          Finset.sum_congr rfl fun j _ => hterm j
      _ = (1 / 7 : ℂ) * ∑ j : ZMod 7, (ψ j d + (ψ j (d + 1) + ψ j (d - 1)) /
            (2 * (Real.cos (Real.pi / 7) : ℂ))) := (Finset.mul_sum _ _ _).symm
      _ = (1 / 7 : ℂ) * ((∑ j : ZMod 7, ψ j d) +
            ∑ j : ZMod 7, (ψ j (d + 1) + ψ j (d - 1)) /
              (2 * (Real.cos (Real.pi / 7) : ℂ))) := by
          rw [Finset.sum_add_distrib]
      _ = (1 / 7 : ℂ) * ((∑ j : ZMod 7, ψ j d) +
            ((∑ j : ZMod 7, ψ j (d + 1)) + (∑ j : ZMod 7, ψ j (d - 1))) /
              (2 * (Real.cos (Real.pi / 7) : ℂ))) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [hsum, sum_ψ d, sum_ψ (d + 1), sum_ψ (d - 1)]
  by_cases h0 : d = 0
  · subst h0
    have h1 : (1 : ZMod 7) ≠ 0 := by decide
    simp only [M, zero_add, zero_sub, neg_eq_zero, h1, ↓reduceIte, add_zero, zero_div]
    norm_num
  · by_cases h1 : d = 1
    · subst h1
      have h2 : (1 + 1 : ZMod 7) ≠ 0 := by decide
      simp only [M, h0, ↓reduceIte, true_or, h2, sub_self, zero_add]
      push_cast
      field_simp
    · by_cases hm1 : d = -1
      · subst hm1
        have hm2 : (-1 - 1 : ZMod 7) ≠ 0 := by decide
        simp only [M, h0, ↓reduceIte, or_true, neg_add_cancel, hm2, add_zero, zero_add]
        push_cast
        field_simp
      · have hd1 : d + 1 ≠ 0 := fun h => hm1 (eq_neg_of_add_eq_zero_left h)
        have hdm1 : d - 1 ≠ 0 := sub_ne_zero.mpr h1
        simp [M, h0, h1, hm1, hd1, hdm1]

private lemma prod_M_eq {n : ℕ} {A : Finset (𝔽₇ n)} (hA : IntersectsOnlyAtZero A)
    {a b : 𝔽₇ n} (ha : a ∈ A) (hb : b ∈ A) :
    ∏ i : Fin n, (M (a i - b i) : ℂ) = if a = b then 1 else 0 := by
  split_ifs with hab
  · subst hab
    simp [M]
  · have hsub_mem : a - b ∈ A - A := Finset.sub_mem_sub ha hb
    have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hnot : ¬ ∀ i, (a - b) i ∈ ({-1, 0, 1} : Finset (ZMod 7)) :=
      fun h => hsub_ne (hA (a - b) hsub_mem h)
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hnot
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [Pi.sub_apply, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [M, hi.1, hi.2.1, hi.2.2]

private lemma card_le_C₂_pow {n : ℕ} {A : Finset (𝔽₇ n)} (hA : IntersectsOnlyAtZero A) :
    (A.card : ℝ) ≤ C₂ ^ n := by
  let S : 𝔽₇ n → ℂ := fun v => ∑ a ∈ A, ∏ i : Fin n, ψ (v i) (a i)
  have hcomplex : (A.card : ℂ) =
      ∑ v : 𝔽₇ n, ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) * (S v * starRingEnd ℂ (S v)) := by
    have hlhs : (A.card : ℂ) = ∑ a ∈ A, ∑ b ∈ A, ∏ i : Fin n, (M (a i - b i) : ℂ) := by
      calc (A.card : ℂ)
          = ∑ _a ∈ A, (1 : ℂ) := by simp
        _ = ∑ a ∈ A, ∑ b ∈ A, (if a = b then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            simp [ha]
        _ = ∑ a ∈ A, ∑ b ∈ A, ∏ i : Fin n, (M (a i - b i) : ℂ) :=
            Finset.sum_congr rfl fun a ha =>
              Finset.sum_congr rfl fun b hb => (prod_M_eq hA ha hb).symm
    have hexpand : ∀ a b : 𝔽₇ n,
        ∏ i : Fin n, (M (a i - b i) : ℂ) =
          ∑ v : 𝔽₇ n, ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) *
            ((∏ i : Fin n, ψ (v i) (a i)) * starRingEnd ℂ (∏ i : Fin n, ψ (v i) (b i))) := by
      intro a b
      calc ∏ i : Fin n, (M (a i - b i) : ℂ)
          = ∏ i : Fin n, ∑ j : ZMod 7, (chat j : ℂ) * ψ j (a i - b i) :=
            Finset.prod_congr rfl fun i _ => fourier_inversion (a i - b i)
        _ = ∑ v : 𝔽₇ n, ∏ i : Fin n, ((chat (v i) : ℂ) * ψ (v i) (a i - b i)) :=
            Fintype.prod_sum (fun i j => (chat j : ℂ) * ψ j (a i - b i))
        _ = ∑ v : 𝔽₇ n, ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) *
              ((∏ i : Fin n, ψ (v i) (a i)) * starRingEnd ℂ (∏ i : Fin n, ψ (v i) (b i))) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            simp_rw [ψ_sub_right, Finset.prod_mul_distrib, map_prod, Complex.ofReal_prod]
    rw [hlhs]
    simp_rw [hexpand]
    calc ∑ a ∈ A, ∑ b ∈ A, ∑ v : 𝔽₇ n,
            ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) *
              ((∏ i : Fin n, ψ (v i) (a i)) * starRingEnd ℂ (∏ i : Fin n, ψ (v i) (b i)))
        = ∑ a ∈ A, ∑ v : 𝔽₇ n, ∑ b ∈ A,
            ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) *
              ((∏ i : Fin n, ψ (v i) (a i)) * starRingEnd ℂ (∏ i : Fin n, ψ (v i) (b i))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v : 𝔽₇ n, ∑ a ∈ A, ∑ b ∈ A,
            ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) *
              ((∏ i : Fin n, ψ (v i) (a i)) * starRingEnd ℂ (∏ i : Fin n, ψ (v i) (b i))) :=
          Finset.sum_comm
      _ = ∑ v : 𝔽₇ n, ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) * (S v * starRingEnd ℂ (S v)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          calc ∑ a ∈ A, ∑ b ∈ A,
                  ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) *
                    ((∏ i : Fin n, ψ (v i) (a i)) *
                      starRingEnd ℂ (∏ i : Fin n, ψ (v i) (b i)))
              = ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) *
                  ∑ a ∈ A, ∑ b ∈ A,
                    (∏ i : Fin n, ψ (v i) (a i)) *
                      starRingEnd ℂ (∏ i : Fin n, ψ (v i) (b i)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
            _ = ((∏ i : Fin n, chat (v i) : ℝ) : ℂ) * (S v * starRingEnd ℂ (S v)) := by
                congr 1
                simp only [S, map_sum, Finset.sum_mul_sum]
  have hreal : (A.card : ℝ) = ∑ v : 𝔽₇ n, (∏ i : Fin n, chat (v i)) * Complex.normSq (S v) := by
    have hre := congrArg Complex.re hcomplex
    simp only [Complex.natCast_re, Complex.re_sum, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hre
    exact hre
  have hsingle : (∏ i : Fin n, chat ((0 : 𝔽₇ n) i)) * Complex.normSq (S 0) ≤ (A.card : ℝ) := by
    rw [hreal]
    exact Finset.single_le_sum
      (fun v _ => mul_nonneg (Finset.prod_nonneg fun i _ => chat_nonneg (v i))
        (Complex.normSq_nonneg _))
      (Finset.mem_univ (0 : 𝔽₇ n))
  have hprod0 : (∏ i : Fin n, chat ((0 : 𝔽₇ n) i)) = (1 / C₂) ^ n := by
    simp [chat_zero]
  have hS0 : S 0 = (A.card : ℂ) := by
    simp [S, ψ_zero_left]
  rw [hprod0, hS0, Complex.normSq_natCast] at hsingle
  by_cases hcard : A.card = 0
  · rw [hcard, Nat.cast_zero]
    exact pow_nonneg (le_of_lt C₂_pos) n
  · have hposA : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hposC : (0 : ℝ) < C₂ ^ n := pow_pos C₂_pos n
    have hinv : C₂ ^ n * (1 / C₂) ^ n = 1 := by
      rw [← mul_pow, mul_one_div_cancel (ne_of_gt C₂_pos), one_pow]
    have h1 := mul_le_mul_of_nonneg_left hsingle (le_of_lt hposC)
    have hmul : (A.card : ℝ) * (A.card : ℝ) ≤ C₂ ^ n * (A.card : ℝ) := by
      have hl : C₂ ^ n * ((1 / C₂) ^ n * ((A.card : ℝ) * (A.card : ℝ))) =
          (A.card : ℝ) * (A.card : ℝ) := by
        rw [← mul_assoc, hinv, one_mul]
      linarith
    exact le_of_mul_le_mul_right hmul hposA

private lemma largestAdmissibleCardinality_le (n : ℕ) :
    LargestAdmissibleCardinality n ≤ C₂ ^ n := by
  have hne : (ValidCardinalities n).Nonempty :=
    ⟨0, ∅, by simp [IntersectsOnlyAtZero], rfl⟩
  have hbdd : BddAbove (ValidCardinalities n) := by
    refine ⟨7 ^ n, ?_⟩
    rintro _ ⟨A, _, rfl⟩
    calc A.card
        ≤ Fintype.card (𝔽₇ n) := A.card_le_univ
      _ = 7 ^ n := by simp
  obtain ⟨A, hA, hcard⟩ := Nat.sSup_mem hne hbdd
  unfold LargestAdmissibleCardinality
  rw [← hcard]
  exact card_le_C₂_pow hA

end Proof

theorem green_38.variants.best_upper :
    ∀ ε > 0, ∀ᶠ n in atTop, LargestAdmissibleCardinality n ≤ (C₂ + ε) ^ n := by
  intro ε hε
  refine Eventually.of_forall fun n => ?_
  exact (largestAdmissibleCardinality_le n).trans
    (pow_le_pow_left₀ (le_of_lt C₂_pos) (by linarith) n)

end Green38
