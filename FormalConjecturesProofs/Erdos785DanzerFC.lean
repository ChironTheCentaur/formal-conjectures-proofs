module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Filter Pointwise
open scoped Topology

def IsAdditiveComplement (A B : Set ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, n ∈ A + B

namespace Erdos785

noncomputable def counting (A : Set ℕ) (x : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 x).ncard

def IsExactAdditiveComplement (A B : Set ℕ) : Prop :=
  IsAdditiveComplement A B ∧
    Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) / (x : ℝ)) atTop (𝓝 1)

/-!
## Part 1: Danzer's Theorem (1964) — Existence of Exact Additive Complements

We construct explicit infinite sets `danzerA, danzerB ⊆ ℕ \ {0}` as follows:
- Let `dR j = (j + 2) ^ 6`, `dA 0 = 1`, `dA (j + 1) = dR j * dA j`, and `danzerA = Set.range dA`.
- For `k ≥ 4`, let `dM k = ⌊√k⌋`, `dT k = k - dM k`, and `dY k = k ^ 2 * dA (k - 1)`.
  Then `dY k < dY k + dA (k - 1) < dA k < dY (k + 1)`.
- On each interval `[dY k, dY (k + 1))` (`k ≥ 4`), we place `b ∈ danzerB` iff either:
  1. `b < dY k + dA (k - 1)` (a short transition patch of density `≤ 1 / k ^ 2`),
  2. `dG k b = 0`, where `dG k b = (∑ i < dT k - 1, i * dDigit (dM k + i) b + (dT k - 1) * (b / dA (k - 1))) % dT k`
     has exact density `1 / dT k` on every block of length `dT k * dA (k - 1)`, or
  3. `∃ i < dT k - 1, dDigit (dM k + i) (b + 1) = 0` (boundary-borrow patch of density `≤ 1 / k ^ 2`).

Every `n ≥ dY 4 + dA 3` lies in `danzerA + danzerB`, and for `dA (k - 1) ≤ x < dA k` (`k ≥ 6`),
`counting danzerA x = k` while `counting danzerB x / x` is trapped between `(1 - O(1/k)) / dT k`
and `(1 + O(1/k)) / dT (k - 1)`, yielding `counting danzerA x * counting danzerB x / x → 1`.
-/

private def dR (j : ℕ) : ℕ := (j + 2) ^ 6

private def dA : ℕ → ℕ
  | 0 => 1
  | j + 1 => dR j * dA j

private def dY (k : ℕ) : ℕ := k ^ 2 * dA (k - 1)

private def dM (k : ℕ) : ℕ := Nat.sqrt k

private def dT (k : ℕ) : ℕ := k - dM k

private def dDigit (j n : ℕ) : ℕ := (n / dA j) % dR j

private def dLowerSum (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (dT k - 1), i * dDigit (dM k + i) n

private def dG (k n : ℕ) : ℕ :=
  (dLowerSum k n + (dT k - 1) * (n / dA (k - 1))) % dT k

private def danzerA : Set ℕ := Set.range dA

private def stageB (k b : ℕ) : Prop :=
  b < dY k + dA (k - 1) ∨
  dG k b = 0 ∨
  ∃ i < dT k - 1, dDigit (dM k + i) (b + 1) = 0

private def danzerB : Set ℕ :=
  {b : ℕ | ∃ k ≥ 4, dY k ≤ b ∧ b < dY (k + 1) ∧ stageB k b}

private lemma dR_ge (j : ℕ) : 64 ≤ dR j := by
  unfold dR
  have h : 2 ≤ j + 2 := by omega
  calc 64 = 2 ^ 6 := by norm_num
    _ ≤ (j + 2) ^ 6 := Nat.pow_le_pow_left h 6

private lemma dR_pos (j : ℕ) : 0 < dR j := lt_of_lt_of_le (by norm_num) (dR_ge j)

private lemma dA_pos (j : ℕ) : 0 < dA j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j ih =>
    simp only [dA]
    exact Nat.mul_pos (dR_pos j) ih

private lemma dA_lt_succ (j : ℕ) : dA j < dA (j + 1) := by
  simp only [dA]
  have hR : 2 ≤ dR j := le_trans (by norm_num) (dR_ge j)
  have hA : 0 < dA j := dA_pos j
  nlinarith

private lemma dA_strictMono : StrictMono dA := strictMono_nat_of_lt_succ dA_lt_succ

private lemma dA_ge_id (j : ℕ) : j + 1 ≤ dA j := by
  induction j with
  | zero => simp [dA]
  | succ j ih =>
    have hlt := dA_lt_succ j
    omega

private lemma dA_dvd_of_le {i j : ℕ} (h : i ≤ j) : dA i ∣ dA j := by
  induction h with
  | refl => exact dvd_refl _
  | @step m _ ih =>
    simp only [dA]
    exact dvd_mul_of_dvd_right ih (dR m)

private lemma dA_succ_dvd_of_lt {i j : ℕ} (h : i < j) : dA (i + 1) ∣ dA j :=
  dA_dvd_of_le h

private lemma dY_add_dA_lt_dA {k : ℕ} (hk : 1 ≤ k) : dY k + dA (k - 1) < dA k := by
  have hk' : k = (k - 1) + 1 := by omega
  conv_rhs => rw [hk', dA]
  unfold dY dR
  have hA : 0 < dA (k - 1) := dA_pos (k - 1)
  have h1 : k - 1 + 2 = k + 1 := by omega
  rw [h1]
  have hpoly : k ^ 2 + 1 < (k + 1) ^ 6 := by
    calc k ^ 2 + 1 < (k + 1) ^ 2 := by nlinarith
      _ = (k + 1) ^ 2 * 1 := by ring
      _ ≤ (k + 1) ^ 2 * (k + 1) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow 4 (k + 1) (by omega))
      _ = (k + 1) ^ 6 := by ring
  calc k ^ 2 * dA (k - 1) + dA (k - 1)
      = (k ^ 2 + 1) * dA (k - 1) := by ring
    _ < (k + 1) ^ 6 * dA (k - 1) := Nat.mul_lt_mul_of_pos_right hpoly hA

private lemma dA_lt_dY_succ {k : ℕ} (hk : 1 ≤ k) : dA k < dY (k + 1) := by
  unfold dY
  simp only [Nat.add_sub_cancel]
  have hA : 0 < dA k := dA_pos k
  have hsq : 1 < (k + 1) ^ 2 := by nlinarith
  nlinarith

private lemma dY_lt_succ {k : ℕ} (hk : 1 ≤ k) : dY k < dY (k + 1) := by
  calc dY k < dY k + dA (k - 1) := Nat.lt_add_of_pos_right (dA_pos (k - 1))
    _ < dA k := dY_add_dA_lt_dA hk
    _ < dY (k + 1) := dA_lt_dY_succ hk

private lemma dY_strictMono_ge {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h : k₁ < k₂) : dY k₁ < dY k₂ := by
  induction h with
  | refl => exact dY_lt_succ h1
  | @step m hm ih => exact lt_trans ih (dY_lt_succ (le_trans h1 (le_of_lt hm)))

private lemma dY_mono_ge {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h : k₁ ≤ k₂) : dY k₁ ≤ dY k₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (dY_strictMono_ge h1 hlt)

private lemma dM_le_sub_two {k : ℕ} (hk : 4 ≤ k) : dM k + 2 ≤ k := by
  unfold dM
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have hlt : m + 4 < (m + 3) ^ 2 := by nlinarith
  have hsq : Nat.sqrt (m + 4) < m + 3 := Nat.sqrt_lt'.2 hlt
  omega

private lemma two_le_dT {k : ℕ} (hk : 4 ≤ k) : 2 ≤ dT k := by
  unfold dT
  have := dM_le_sub_two hk
  omega

private lemma dT_pos {k : ℕ} (hk : 4 ≤ k) : 0 < dT k :=
  lt_of_lt_of_le (by norm_num) (two_le_dT hk)

private lemma dM_add_dT {k : ℕ} (hk : 4 ≤ k) : dM k + dT k = k := by
  unfold dT
  have := dM_le_sub_two hk
  omega

private lemma dT_mono_step (k : ℕ) : dT k ≤ dT (k + 1) := by
  unfold dT dM
  have h1 : k < (Nat.sqrt k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt k
  have hsq : (Nat.sqrt k + 1) ^ 2 < (Nat.sqrt k + 2) ^ 2 := by
    rw [sq, sq]; nlinarith
  have h2 : k + 1 < (Nat.sqrt k + 2) ^ 2 := by omega
  have h3 : Nat.sqrt (k + 1) < Nat.sqrt k + 2 := Nat.sqrt_lt'.2 h2
  omega

private lemma dT_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : dT k₁ ≤ dT k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (dT_mono_step m)

private lemma k_cube_le_dR_self {k j : ℕ} (hj : dM k ≤ j) : k ^ 3 ≤ dR j := by
  unfold dR dM at *
  have h1 : k < (Nat.sqrt k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt k
  have h2 : k ≤ (j + 2) ^ 2 := by
    have h3 : Nat.sqrt k + 1 ≤ j + 2 := by omega
    have h4 : (Nat.sqrt k + 1) ^ 2 ≤ (j + 2) ^ 2 := Nat.pow_le_pow_left h3 2
    omega
  calc k ^ 3 ≤ ((j + 2) ^ 2) ^ 3 := Nat.pow_le_pow_left h2 3
    _ = (j + 2) ^ 6 := by ring

/-! ### Digit arithmetic under subtraction and addition of `dA` multiples -/

private lemma dDigit_add_mul_dvd {j p m n : ℕ} (hjp : j < p) :
    dDigit j (n + m * dA p) = dDigit j n := by
  unfold dDigit
  obtain ⟨c, hc⟩ := dA_succ_dvd_of_lt hjp
  have hmul : m * dA p = (m * c * dR j) * dA j := by
    rw [hc, dA]
    ring
  rw [hmul, Nat.add_mul_div_right _ _ (dA_pos j)]
  exact Nat.add_mul_mod_self_right (n / dA j) (m * c) (dR j)

private lemma dDigit_sub_of_lt {j p n : ℕ} (hjp : j < p) (hle : dA p ≤ n) :
    dDigit j (n - dA p) = dDigit j n := by
  have h := dDigit_add_mul_dvd (j := j) (p := p) (m := 1) (n := n - dA p) hjp
  rw [one_mul, Nat.sub_add_cancel hle] at h
  exact h.symm

private lemma dA_le_mod_succ_of_digit_pos {p n : ℕ} (hd : 1 ≤ dDigit p n) :
    dA p ≤ n % dA (p + 1) := by
  unfold dDigit at hd
  have hA : 0 < dA p := dA_pos p
  have hrem_lt : (n % dA (p + 1)) / dA p < dR p := by
    rw [Nat.div_lt_iff_lt_mul hA]
    simpa [dA] using Nat.mod_lt n (dA_pos (p + 1))
  have hmod_eq : (n / dA p) % dR p = (n % dA (p + 1)) / dA p := by
    have hsplit : n = n % dA (p + 1) + (n / dA (p + 1) * dR p) * dA p := by
      have h0 := Nat.div_add_mod' n (dA (p + 1))
      rw [dA] at h0 ⊢
      linarith
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_div_right _ _ hA, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod_eq] at hd
  have h1 : 1 * dA p ≤ ((n % dA (p + 1)) / dA p) * dA p := Nat.mul_le_mul_right _ hd
  have h2 := Nat.div_mul_le_self (n % dA (p + 1)) (dA p)
  omega

private lemma div_sub_dA_of_gt {p j n : ℕ} (hpj : p < j) (hd : 1 ≤ dDigit p n) :
    (n - dA p) / dA j = n / dA j := by
  have h1 : dA p ≤ n % dA (p + 1) := dA_le_mod_succ_of_digit_pos hd
  obtain ⟨c, hc⟩ := dA_succ_dvd_of_lt hpj
  have h2 : dA p ≤ n % dA j := by
    have hmod : (n % dA j) % dA (p + 1) = n % dA (p + 1) :=
      Nat.mod_mod_of_dvd n ⟨c, hc⟩
    have hle : (n % dA j) % dA (p + 1) ≤ n % dA j := Nat.mod_le _ _
    omega
  have hlt : n % dA j - dA p < dA j :=
    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt n (dA_pos j))
  have hsub : n - dA p = (n % dA j - dA p) + (n / dA j) * dA j := by
    have h0 := Nat.div_add_mod' n (dA j)
    omega
  rw [hsub, Nat.add_mul_div_right _ _ (dA_pos j), Nat.div_eq_of_lt hlt, zero_add]

private lemma dDigit_sub_of_gt {j p n : ℕ} (hpj : p < j) (hd : 1 ≤ dDigit p n) :
    dDigit j (n - dA p) = dDigit j n := by
  unfold dDigit
  rw [div_sub_dA_of_gt hpj hd]

private lemma dDigit_sub_self {p n : ℕ} (hd : 1 ≤ dDigit p n) :
    dDigit p (n - dA p) = dDigit p n - 1 := by
  unfold dDigit at hd ⊢
  have hA : 0 < dA p := dA_pos p
  have hle : dA p ≤ n :=
    le_trans (dA_le_mod_succ_of_digit_pos hd) (Nat.mod_le _ _)
  have hdiv : (n - dA p) / dA p = n / dA p - 1 := by
    have hpos : 1 ≤ n / dA p := by
      rw [Nat.le_div_iff_mul_le hA, one_mul]
      exact hle
    have hsplit : n - dA p = n % dA p + (n / dA p - 1) * dA p := by
      have h0 := Nat.div_add_mod' n (dA p)
      have h1 : (n / dA p - 1) * dA p + dA p = (n / dA p) * dA p := by
        cases hq : n / dA p with
        | zero => omega
        | succ q => simp [Nat.succ_mul]
      omega
    rw [hsplit, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt (Nat.mod_lt n hA), zero_add]
  rw [hdiv]
  set q := n / dA p
  set r := dR p
  have hr : 0 < r := dR_pos p
  have hsplit : q - 1 = (q % r - 1) + (q / r) * r := by
    have h0 := Nat.div_add_mod' q r
    omega
  rw [hsplit, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt q hr))]

private lemma dLowerSum_sub_dA {k i n : ℕ} (hi : i < dT k - 1)
    (hd : 1 ≤ dDigit (dM k + i) n) :
    dLowerSum k (n - dA (dM k + i)) + i = dLowerSum k n := by
  unfold dLowerSum
  have hle : dA (dM k + i) ≤ n :=
    le_trans (dA_le_mod_succ_of_digit_pos hd) (Nat.mod_le _ _)
  have hmem : i ∈ Finset.range (dT k - 1) := Finset.mem_range.2 hi
  rw [← Finset.add_sum_erase _ _ hmem]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hmem]
  have herase :
      ∑ x ∈ (Finset.range (dT k - 1)).erase i, x * dDigit (dM k + x) (n - dA (dM k + i)) =
      ∑ x ∈ (Finset.range (dT k - 1)).erase i, x * dDigit (dM k + x) n := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ i := (Finset.mem_erase.1 hx).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [dDigit_sub_of_lt (by omega) hle]
    · rw [dDigit_sub_of_gt (by omega) hd]
  rw [herase, dDigit_sub_self hd]
  have hterm : i * (dDigit (dM k + i) n - 1) + i = i * dDigit (dM k + i) n := by
    cases hd0 : dDigit (dM k + i) n with
    | zero => omega
    | succ d => simp [Nat.mul_succ]
  omega

private lemma dLowerSum_sub_top {k n : ℕ} (hk : 4 ≤ k) (hle : dA (k - 1) ≤ n) :
    dLowerSum k (n - dA (k - 1)) = dLowerSum k n := by
  unfold dLowerSum
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x < dT k - 1 := Finset.mem_range.1 hx
  have hlt : dM k + x < k - 1 := by
    have := dM_add_dT hk
    have := two_le_dT hk
    omega
  rw [dDigit_sub_of_lt hlt hle]

private lemma mod_eq_zero_of_add_mod_eq {s i t : ℕ} (hi : i < t) (h : (s + i) % t = i) :
    s % t = 0 := by
  have ht : 0 < t := lt_of_le_of_lt (Nat.zero_le _) hi
  have h1 : (s % t + i) % t = i := by
    rwa [Nat.mod_add_mod]
  have hlt : s % t < t := Nat.mod_lt s ht
  by_cases hsum : s % t + i < t
  · rw [Nat.mod_eq_of_lt hsum] at h1
    omega
  · have hsub : s % t + i - t < t := by omega
    have hmod : (s % t + i) % t = s % t + i - t := by
      have h2 : s % t + i = (s % t + i - t) + 1 * t := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
    omega

private lemma dG_sub_dA_eq_zero {k i n : ℕ} (hk : 4 ≤ k) (hi : i < dT k - 1)
    (hd : 1 ≤ dDigit (dM k + i) n) (hg : dG k n = i) :
    dG k (n - dA (dM k + i)) = 0 := by
  unfold dG at hg ⊢
  have hlt : dM k + i < k - 1 := by
    have := dM_add_dT hk
    have := two_le_dT hk
    omega
  have hdiv : (n - dA (dM k + i)) / dA (k - 1) = n / dA (k - 1) :=
    div_sub_dA_of_gt hlt hd
  have hsum := dLowerSum_sub_dA hi hd
  rw [hdiv]
  apply mod_eq_zero_of_add_mod_eq (i := i) (by omega)
  have heq :
      dLowerSum k (n - dA (dM k + i)) + (dT k - 1) * (n / dA (k - 1)) + i =
      dLowerSum k n + (dT k - 1) * (n / dA (k - 1)) := by omega
  rw [heq, hg]

private lemma dG_sub_top_eq_zero {k n : ℕ} (hk : 4 ≤ k) (hle : dA (k - 1) ≤ n)
    (hg : dG k n = dT k - 1) :
    dG k (n - dA (k - 1)) = 0 := by
  unfold dG at hg ⊢
  have ht : 2 ≤ dT k := two_le_dT hk
  have hA : 0 < dA (k - 1) := dA_pos (k - 1)
  have hq : 1 ≤ n / dA (k - 1) := by
    rw [Nat.le_div_iff_mul_le hA, one_mul]
    exact hle
  have hdiv : (n - dA (k - 1)) / dA (k - 1) = n / dA (k - 1) - 1 := by
    have hsplit : n - dA (k - 1) = n % dA (k - 1) + (n / dA (k - 1) - 1) * dA (k - 1) := by
      have h0 := Nat.div_add_mod' n (dA (k - 1))
      have h1 : (n / dA (k - 1) - 1) * dA (k - 1) + dA (k - 1) = (n / dA (k - 1)) * dA (k - 1) := by
        cases hq0 : n / dA (k - 1) with
        | zero => omega
        | succ q => simp [Nat.succ_mul]
      omega
    rw [hsplit, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt (Nat.mod_lt n hA), zero_add]
  rw [dLowerSum_sub_top hk hle, hdiv]
  apply mod_eq_zero_of_add_mod_eq (i := dT k - 1) (by omega)
  have hmul : (dT k - 1) * (n / dA (k - 1) - 1) + (dT k - 1) = (dT k - 1) * (n / dA (k - 1)) := by
    cases hq0 : n / dA (k - 1) with
    | zero => omega
    | succ q => simp [Nat.mul_succ]
  have heq :
      dLowerSum k n + (dT k - 1) * (n / dA (k - 1) - 1) + (dT k - 1) =
      dLowerSum k n + (dT k - 1) * (n / dA (k - 1)) := by omega
  rw [heq, hg]

/-! ### Block counting lemmas for `dG k` and `dDigit` -/

private lemma dLowerSum_add_mul_top {k m u : ℕ} (hk : 4 ≤ k) :
    dLowerSum k (u + m * dA (k - 1)) = dLowerSum k u := by
  unfold dLowerSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < dT k - 1 := Finset.mem_range.1 hi
  have hlt : dM k + i < k - 1 := by
    have := dM_add_dT hk
    have := two_le_dT hk
    omega
  rw [dDigit_add_mul_dvd hlt]

private lemma dG_block_eq_zero_iff {k q c u : ℕ} (hk : 4 ≤ k) (hc : c < dT k)
    (hu : u < dA (k - 1)) :
    dG k ((q * dT k + c) * dA (k - 1) + u) = 0 ↔ c = dLowerSum k u % dT k := by
  unfold dG
  have ht2 : 2 ≤ dT k := two_le_dT hk
  have hA : 0 < dA (k - 1) := dA_pos (k - 1)
  have hcomm : (q * dT k + c) * dA (k - 1) + u = u + (q * dT k + c) * dA (k - 1) := by ring
  rw [hcomm, dLowerSum_add_mul_top hk, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hu, zero_add]
  set S := dLowerSum k u
  set t := dT k
  have hmod_q : (S + (t - 1) * (q * t + c)) % t = (S + (t - 1) * c) % t := by
    have heq : S + (t - 1) * (q * t + c) = (S + (t - 1) * c) + ((t - 1) * q) * t := by ring
    rw [heq, Nat.add_mul_mod_self_right]
  rw [hmod_q]
  constructor
  · intro h0
    have hadd : (S + (t - 1) * c) + c = S + c * t := by
      have : (t - 1) * c + c = t * c := by
        cases ht0 : t with
        | zero => omega
        | succ t' => simp [Nat.succ_mul]
      linarith
    have hmod1 : ((S + (t - 1) * c) + c) % t = c := by
      rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc]
    have hmod2 : (S + c * t) % t = S % t := Nat.add_mul_mod_self_right S c t
    rw [hadd, hmod2] at hmod1
    exact hmod1.symm
  · intro hceq
    rw [hceq]
    have hdiv := Nat.div_add_mod' S t
    have heq : S + (t - 1) * (S % t) = (S / t + S % t) * t := by
      have h1 : S % t + (t - 1) * (S % t) = t * (S % t) := by
        cases ht0 : t with
        | zero => omega
        | succ t' => simp [Nat.succ_mul]; ring
      linarith
    rw [heq, Nat.mul_mod_left]

private lemma card_dG_block {k q : ℕ} (hk : 4 ≤ k) :
    ((Finset.Ico (q * (dT k * dA (k - 1))) ((q + 1) * (dT k * dA (k - 1)))).filter
      (fun b => dG k b = 0)).card = dA (k - 1) := by
  set t := dT k
  set A := dA (k - 1)
  set P := t * A
  have ht : 0 < t := dT_pos hk
  have hA : 0 < A := dA_pos (k - 1)
  let f : ℕ → ℕ := fun u => (q * t + dLowerSum k u % t) * A + u
  have hcard : ((Finset.range A).image f).card = A := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro u₁ hu₁ u₂ hu₂ hfeq
    have hu₁' : u₁ < A := Finset.mem_range.1 hu₁
    have hu₂' : u₂ < A := Finset.mem_range.1 hu₂
    have hmod := congrArg (· % A) hfeq
    simp only [f] at hmod
    rw [Nat.add_comm _ u₁, Nat.add_comm _ u₂,
      Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hu₁', Nat.mod_eq_of_lt hu₂'] at hmod
    exact hmod
  rw [← hcard]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hb1, hb2⟩, hgb⟩
    set u := b % A
    set m := b / A
    have hu : u < A := Nat.mod_lt b hA
    have hqm1 : q * t ≤ m := by
      rw [Nat.le_div_iff_mul_le hA]
      have : q * P = (q * t) * A := by ring
      omega
    have hqm2 : m < (q + 1) * t := by
      rw [Nat.div_lt_iff_lt_mul hA]
      have : (q + 1) * P = ((q + 1) * t) * A := by ring
      omega
    set c := m - q * t
    have hc : c < t := by
      have hqt : (q + 1) * t = q * t + t := by ring
      omega
    have hb_eq : b = (q * t + c) * A + u := by
      have hmc : q * t + c = m := by omega
      rw [hmc]
      exact (Nat.div_add_mod' b A).symm
    rw [hb_eq, dG_block_eq_zero_iff hk hc hu] at hgb
    refine ⟨u, hu, ?_⟩
    dsimp only [f]
    rw [← hgb]
    exact hb_eq.symm
  · rintro ⟨u, hu, rfl⟩
    have hc : dLowerSum k u % t < t := Nat.mod_lt _ ht
    dsimp only [f]
    refine ⟨⟨?_, ?_⟩, (dG_block_eq_zero_iff hk hc hu).2 rfl⟩
    · have h1 : q * P = (q * t) * A := by ring
      have h2 : (q * t) * A ≤ (q * t + dLowerSum k u % t) * A :=
        Nat.mul_le_mul_right A (Nat.le_add_right _ _)
      omega
    · have h1 : (q + 1) * P = (q * t + t) * A := by ring
      have h2 : (q * t + dLowerSum k u % t) * A + A ≤ (q * t + t) * A := by
        have hle : q * t + dLowerSum k u % t + 1 ≤ q * t + t := by omega
        calc (q * t + dLowerSum k u % t) * A + A
            = (q * t + dLowerSum k u % t + 1) * A := by ring
          _ ≤ (q * t + t) * A := Nat.mul_le_mul_right A hle
      omega

private lemma card_filter_Ico_mul_blocks {P c : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (hblock : ∀ q, ((Finset.Ico (q * P) ((q + 1) * P)).filter p).card = c)
    (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ico (a * P) (b * P)).filter p).card = (b - a) * c := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.1 hlt
      have hdisj : Disjoint (Finset.Ico (a * P) (b * P)) (Finset.Ico (b * P) ((b + 1) * P)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        omega
      have hunion : Finset.Ico (a * P) ((b + 1) * P) =
          Finset.Ico (a * P) (b * P) ∪ Finset.Ico (b * P) ((b + 1) * P) := by
        have hle1 : a * P ≤ b * P := Nat.mul_le_mul_right P hab'
        have hle2 : b * P ≤ (b + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ b)
        exact (Finset.Ico_union_Ico_eq_Ico hle1 hle2).symm
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih hab', hblock b]
      have hsub : b + 1 - a = (b - a) + 1 := by omega
      rw [hsub, Nat.succ_mul]

private lemma card_dG_Ico_bounds {k L R : ℕ} (hk : 4 ≤ k) (hLR : L ≤ R) :
    ((R - L : ℕ) : ℝ) / (dT k : ℝ) - 2 * (dA (k - 1) : ℝ) ≤
      (((Finset.Ico L R).filter (fun b => dG k b = 0)).card : ℝ) ∧
    (((Finset.Ico L R).filter (fun b => dG k b = 0)).card : ℝ) ≤
      ((R - L : ℕ) : ℝ) / (dT k : ℝ) + 2 * (dA (k - 1) : ℝ) := by
  set t := dT k
  set A := dA (k - 1)
  set P := t * A
  set qL := L / P
  set qR := R / P
  have ht : 0 < t := dT_pos hk
  have hA : 0 < A := dA_pos (k - 1)
  have hP : 0 < P := Nat.mul_pos ht hA
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hPeq : (P : ℝ) = (t : ℝ) * (A : ℝ) := by exact_mod_cast rfl
  have hdivL : qL * P ≤ L ∧ L < (qL + 1) * P :=
    ⟨Nat.div_mul_le_self L P, by
      rw [Nat.succ_mul]
      have h1 : qL * P + L % P = L := Nat.div_add_mod' L P
      have h2 := Nat.mod_lt L hP
      omega⟩
  have hdivR : qR * P ≤ R ∧ R < (qR + 1) * P :=
    ⟨Nat.div_mul_le_self R P, by
      rw [Nat.succ_mul]
      have h1 : qR * P + R % P = R := Nat.div_add_mod' R P
      have h2 := Nat.mod_lt R hP
      omega⟩
  have hRL_real : ((R - L : ℕ) : ℝ) = (R : ℝ) - (L : ℝ) := Nat.cast_sub hLR
  constructor
  · -- Lower bound
    by_cases hq : qL + 1 ≤ qR
    · have hsub : Finset.Ico ((qL + 1) * P) (qR * P) ⊆ Finset.Ico L R := by
        intro x hx
        simp only [Finset.mem_Ico] at hx ⊢
        omega
      have hcard_le : ((Finset.Ico ((qL + 1) * P) (qR * P)).filter (fun b => dG k b = 0)).card ≤
          ((Finset.Ico L R).filter (fun b => dG k b = 0)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      rw [card_filter_Ico_mul_blocks _ (fun q => card_dG_block hk) _ _ hq] at hcard_le
      have hcast : (((qR - (qL + 1) : ℕ) : ℝ)) * (A : ℝ) ≤
          (((Finset.Ico L R).filter (fun b => dG k b = 0)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hdiff_real : ((qR - (qL + 1) : ℕ) : ℝ) = (qR : ℝ) - ((qL : ℝ) + 1) := by
        rw [Nat.cast_sub hq, Nat.cast_add, Nat.cast_one]
      have hL0 : (qL : ℝ) * (P : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdivL.1
      have hR1 : (R : ℝ) < ((qR : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hdivR.2
      have hdiffP : (R : ℝ) - (L : ℝ) - 2 * (P : ℝ) ≤ ((qR : ℝ) - ((qL : ℝ) + 1)) * (P : ℝ) := by
        nlinarith
      have hdiv_ineq : ((R : ℝ) - (L : ℝ)) / (t : ℝ) - 2 * (A : ℝ) ≤
          ((qR : ℝ) - ((qL : ℝ) + 1)) * (A : ℝ) := by
        rw [hPeq] at hdiffP
        have h1 : ((R : ℝ) - (L : ℝ) - 2 * ((t : ℝ) * (A : ℝ))) / (t : ℝ) ≤
            (((qR : ℝ) - ((qL : ℝ) + 1)) * ((t : ℝ) * (A : ℝ))) / (t : ℝ) :=
          div_le_div_of_nonneg_right hdiffP (le_of_lt htR)
        have hl : ((R : ℝ) - (L : ℝ) - 2 * ((t : ℝ) * (A : ℝ))) / (t : ℝ) =
            ((R : ℝ) - (L : ℝ)) / (t : ℝ) - 2 * (A : ℝ) := by field_simp
        have hr : (((qR : ℝ) - ((qL : ℝ) + 1)) * ((t : ℝ) * (A : ℝ))) / (t : ℝ) =
            ((qR : ℝ) - ((qL : ℝ) + 1)) * (A : ℝ) := by field_simp
        linarith
      rw [hRL_real]
      rw [hdiff_real] at hcast
      linarith
    · have hsmall : R - L < 2 * P := by
        have h2 : R < (qL + 1) * P := lt_of_lt_of_le hdivR.2 (Nat.mul_le_mul_right P (by omega))
        have h4 : (qL + 1) * P = qL * P + P := by rw [Nat.succ_mul]
        omega
      have hsmallR : ((R - L : ℕ) : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast le_of_lt hsmall
      have hle0 : ((R - L : ℕ) : ℝ) / (t : ℝ) - 2 * (A : ℝ) ≤ 0 := by
        rw [hPeq] at hsmallR
        have h1 : ((R - L : ℕ) : ℝ) / (t : ℝ) ≤ (2 * ((t : ℝ) * (A : ℝ))) / (t : ℝ) :=
          div_le_div_of_nonneg_right hsmallR (le_of_lt htR)
        have h2 : (2 * ((t : ℝ) * (A : ℝ))) / (t : ℝ) = 2 * (A : ℝ) := by field_simp
        linarith
      exact le_trans hle0 (Nat.cast_nonneg _)
  · -- Upper bound
    have hq : qL ≤ qR + 1 := le_trans (Nat.div_le_div_right hLR) (Nat.le_succ _)
    have hsub : Finset.Ico L R ⊆ Finset.Ico (qL * P) ((qR + 1) * P) := by
      intro x hx
      simp only [Finset.mem_Ico] at hx ⊢
      omega
    have hcard_le : ((Finset.Ico L R).filter (fun b => dG k b = 0)).card ≤
        ((Finset.Ico (qL * P) ((qR + 1) * P)).filter (fun b => dG k b = 0)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    rw [card_filter_Ico_mul_blocks _ (fun q => card_dG_block hk) _ _ hq] at hcard_le
    have hcast : (((Finset.Ico L R).filter (fun b => dG k b = 0)).card : ℝ) ≤
        (((qR + 1 - qL : ℕ) : ℝ)) * (A : ℝ) := by
      exact_mod_cast hcard_le
    have hdiff_real : ((qR + 1 - qL : ℕ) : ℝ) = ((qR : ℝ) + 1) - (qL : ℝ) := by
      rw [Nat.cast_sub hq, Nat.cast_add, Nat.cast_one]
    have hL1 : (L : ℝ) < ((qL : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hdivL.2
    have hR0 : (qR : ℝ) * (P : ℝ) ≤ (R : ℝ) := by exact_mod_cast hdivR.1
    have hdiffP : (((qR : ℝ) + 1) - (qL : ℝ)) * (P : ℝ) ≤ (R : ℝ) - (L : ℝ) + 2 * (P : ℝ) := by
      nlinarith
    have hdiv_ineq : (((qR : ℝ) + 1) - (qL : ℝ)) * (A : ℝ) ≤
        ((R : ℝ) - (L : ℝ)) / (t : ℝ) + 2 * (A : ℝ) := by
      rw [hPeq] at hdiffP
      have h1 : ((((qR : ℝ) + 1) - (qL : ℝ)) * ((t : ℝ) * (A : ℝ))) / (t : ℝ) ≤
          ((R : ℝ) - (L : ℝ) + 2 * ((t : ℝ) * (A : ℝ))) / (t : ℝ) :=
        div_le_div_of_nonneg_right hdiffP (le_of_lt htR)
      have hl : ((((qR : ℝ) + 1) - (qL : ℝ)) * ((t : ℝ) * (A : ℝ))) / (t : ℝ) =
          (((qR : ℝ) + 1) - (qL : ℝ)) * (A : ℝ) := by field_simp
      have hr : ((R : ℝ) - (L : ℝ) + 2 * ((t : ℝ) * (A : ℝ))) / (t : ℝ) =
          ((R : ℝ) - (L : ℝ)) / (t : ℝ) + 2 * (A : ℝ) := by field_simp
      linarith
    rw [hRL_real]
    rw [hdiff_real] at hcast
    linarith

private lemma card_dDigit_zero_block (j q : ℕ) :
    ((Finset.Ico (q * dA (j + 1)) ((q + 1) * dA (j + 1))).filter
      (fun n => dDigit j n = 0)).card = dA j := by
  have hA : 0 < dA j := dA_pos j
  have hR : 0 < dR j := dR_pos j
  have hmul : (q * dR j) * dA j = q * dA (j + 1) := by rw [dA]; ring
  have hsub : (Finset.Ico (q * dA (j + 1)) ((q + 1) * dA (j + 1))).filter (fun n => dDigit j n = 0) =
      Finset.Ico (q * dA (j + 1)) (q * dA (j + 1) + dA j) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, hd0⟩
      refine ⟨hn1, ?_⟩
      unfold dDigit at hd0
      have hsplit : n = (n - q * dA (j + 1)) + (q * dR j) * dA j := by
        rw [hmul]; omega
      have hdiv : n / dA j = (n - q * dA (j + 1)) / dA j + q * dR j := by
        conv_lhs => rw [hsplit]
        rw [Nat.add_mul_div_right _ _ hA]
      have hrem_lt : (n - q * dA (j + 1)) / dA j < dR j := by
        rw [Nat.div_lt_iff_lt_mul hA]
        have hstep : (q + 1) * dA (j + 1) = q * dA (j + 1) + dR j * dA j := by rw [dA]; ring
        omega
      rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt] at hd0
      have hltA : n - q * dA (j + 1) < dA j := by
        by_contra hge
        push Not at hge
        have : 1 ≤ (n - q * dA (j + 1)) / dA j := by
          rw [Nat.le_div_iff_mul_le hA, one_mul]; exact hge
        omega
      omega
    · rintro ⟨hn1, hn2⟩
      have hlt2 : n < (q + 1) * dA (j + 1) := by
        have hstep : (q + 1) * dA (j + 1) = q * dA (j + 1) + dR j * dA j := by rw [dA]; ring
        have h1 : dA j ≤ dR j * dA j := Nat.le_mul_of_pos_left _ hR
        omega
      refine ⟨⟨hn1, hlt2⟩, ?_⟩
      unfold dDigit
      have hsplit : n = (n - q * dA (j + 1)) + (q * dR j) * dA j := by
        rw [hmul]; omega
      rw [hsplit, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt (by omega), zero_add,
        Nat.mul_mod_left]
  rw [hsub, Nat.card_Ico]
  omega

private lemma card_dDigit_zero_shift_Ico_le {j L R : ℕ} (hLR : L ≤ R) :
    (((Finset.Ico L R).filter (fun b => dDigit j (b + 1) = 0)).card : ℝ) ≤
      ((R - L : ℕ) : ℝ) / (dR j : ℝ) + 2 * (dA j : ℝ) := by
  have hshift : ((Finset.Ico L R).filter (fun b => dDigit j (b + 1) = 0)).card =
      ((Finset.Ico (L + 1) (R + 1)).filter (fun n => dDigit j n = 0)).card := by
    refine Finset.card_bij (fun b _ => b + 1) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Ico] at hb ⊢
      omega
    · intro b₁ _ b₂ _ h; omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      refine ⟨n - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : n - 1 + 1 = n := by omega
      rw [h1]
      exact hn.2
  rw [hshift]
  set L' := L + 1
  set R' := R + 1
  set P := dA (j + 1)
  set qL := L' / P
  set qR := R' / P
  have hLR' : L' ≤ R' := by omega
  have hP : 0 < P := dA_pos (j + 1)
  have hRpos : (0 : ℝ) < (dR j : ℝ) := by exact_mod_cast dR_pos j
  have hPeq : (P : ℝ) = (dR j : ℝ) * (dA j : ℝ) := by
    simp only [P, dA, Nat.cast_mul]
  have hq : qL ≤ qR + 1 := le_trans (Nat.div_le_div_right hLR') (Nat.le_succ _)
  have hdivL : qL * P ≤ L' ∧ L' < (qL + 1) * P :=
    ⟨Nat.div_mul_le_self L' P, by
      rw [Nat.succ_mul]
      have h1 : qL * P + L' % P = L' := Nat.div_add_mod' L' P
      have h2 := Nat.mod_lt L' hP
      omega⟩
  have hdivR : qR * P ≤ R' ∧ R' < (qR + 1) * P :=
    ⟨Nat.div_mul_le_self R' P, by
      rw [Nat.succ_mul]
      have h1 : qR * P + R' % P = R' := Nat.div_add_mod' R' P
      have h2 := Nat.mod_lt R' hP
      omega⟩
  have hsub : Finset.Ico L' R' ⊆ Finset.Ico (qL * P) ((qR + 1) * P) := by
    intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  have hcard_le : ((Finset.Ico L' R').filter (fun n => dDigit j n = 0)).card ≤
      ((Finset.Ico (qL * P) ((qR + 1) * P)).filter (fun n => dDigit j n = 0)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  rw [card_filter_Ico_mul_blocks _ (fun q => card_dDigit_zero_block j q) _ _ hq] at hcard_le
  have hcast : (((Finset.Ico L' R').filter (fun n => dDigit j n = 0)).card : ℝ) ≤
      (((qR + 1 - qL : ℕ) : ℝ)) * (dA j : ℝ) := by
    exact_mod_cast hcard_le
  have hRL_eq : R' - L' = R - L := by omega
  have hRL_real : ((R - L : ℕ) : ℝ) = (R' : ℝ) - (L' : ℝ) := by
    rw [← hRL_eq, Nat.cast_sub hLR']
  have hdiff_real : ((qR + 1 - qL : ℕ) : ℝ) = ((qR : ℝ) + 1) - (qL : ℝ) := by
    rw [Nat.cast_sub hq, Nat.cast_add, Nat.cast_one]
  have hL1 : (L' : ℝ) < ((qL : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hdivL.2
  have hR0 : (qR : ℝ) * (P : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hdivR.1
  have hdiffP : (((qR : ℝ) + 1) - (qL : ℝ)) * (P : ℝ) ≤ (R' : ℝ) - (L' : ℝ) + 2 * (P : ℝ) := by
    nlinarith
  have hdiv_ineq : (((qR : ℝ) + 1) - (qL : ℝ)) * (dA j : ℝ) ≤
      ((R' : ℝ) - (L' : ℝ)) / (dR j : ℝ) + 2 * (dA j : ℝ) := by
    rw [hPeq] at hdiffP
    have h1 : ((((qR : ℝ) + 1) - (qL : ℝ)) * ((dR j : ℝ) * (dA j : ℝ))) / (dR j : ℝ) ≤
        ((R' : ℝ) - (L' : ℝ) + 2 * ((dR j : ℝ) * (dA j : ℝ))) / (dR j : ℝ) :=
      div_le_div_of_nonneg_right hdiffP (le_of_lt hRpos)
    have hl : ((((qR : ℝ) + 1) - (qL : ℝ)) * ((dR j : ℝ) * (dA j : ℝ))) / (dR j : ℝ) =
        (((qR : ℝ) + 1) - (qL : ℝ)) * (dA j : ℝ) := by field_simp
    have hr : ((R' : ℝ) - (L' : ℝ) + 2 * ((dR j : ℝ) * (dA j : ℝ))) / (dR j : ℝ) =
        ((R' : ℝ) - (L' : ℝ)) / (dR j : ℝ) + 2 * (dA j : ℝ) := by field_simp
    linarith
  rw [hRL_real]
  rw [hdiff_real] at hcast
  linarith

/-! ### Basic properties & Additive Complementarity of `danzerA`, `danzerB` -/

private lemma danzerA_infinite : danzerA.Infinite :=
  Set.infinite_range_of_injective dA_strictMono.injective

private lemma zero_not_mem_danzerA : (0 : ℕ) ∉ danzerA := by
  rintro ⟨j, hj⟩
  have := dA_pos j
  omega

private lemma zero_not_mem_danzerB : (0 : ℕ) ∉ danzerB := by
  rintro ⟨k, hk, hle, _, _⟩
  have hA := dA_pos (k - 1)
  have hY : 0 < dY k := by unfold dY; positivity
  omega

private lemma danzerB_infinite : danzerB.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  refine ⟨dY (N + 4), ?_, ?_⟩
  · refine ⟨N + 4, by omega, le_rfl, dY_lt_succ (by omega), Or.inl ?_⟩
    exact Nat.lt_add_of_pos_right (dA_pos (N + 3))
  · have hA : N + 4 ≤ dA (N + 3) := dA_ge_id (N + 3)
    unfold dY
    simp only [show N + 4 - 1 = N + 3 by omega]
    nlinarith

private lemma mem_danzerB_iff_stageB {k b : ℕ} (hk : 4 ≤ k) (hb1 : dY k ≤ b) (hb2 : b < dY (k + 1)) :
    b ∈ danzerB ↔ stageB k b := by
  constructor
  · rintro ⟨k', hk', h1, h2, hst⟩
    have hkeq : k' = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : dY (k' + 1) ≤ dY k := dY_mono_ge (by omega) hlt
        omega
      · have : dY (k + 1) ≤ dY k' := dY_mono_ge (by omega) hgt
        omega
    rwa [← hkeq]
  · intro hst
    exact ⟨k, hk, hb1, hb2, hst⟩

private lemma exists_interval_dY_add {n : ℕ} (hn : dY 4 + dA 3 ≤ n) :
    ∃ k ≥ 4, dY k + dA (k - 1) ≤ n ∧ n < dY (k + 1) + dA k := by
  have hex : ∃ m, n < dY (m + 1) + dA m := by
    refine ⟨n + 4, ?_⟩
    have h1 : n + 5 ≤ dA (n + 4) := dA_ge_id (n + 4)
    omega
  let k := Nat.find hex
  have hk_lt : n < dY (k + 1) + dA k := Nat.find_spec hex
  have hk_ge : 4 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk_le : k ≤ 3 := by omega
    have h1 : dY (k + 1) ≤ dY 4 := dY_mono_ge (by omega) (by omega)
    have h2 : dA k ≤ dA 3 := dA_strictMono.monotone hk_le
    omega
  refine ⟨k, hk_ge, ?_, hk_lt⟩
  have hprev := Nat.find_min hex (show k - 1 < k by omega)
  push Not at hprev
  have hk' : k - 1 + 1 = k := by omega
  rwa [hk'] at hprev

private lemma danzer_isAdditiveComplement : IsAdditiveComplement danzerA danzerB := by
  rw [IsAdditiveComplement, Filter.eventually_atTop]
  refine ⟨dY 4 + dA 3, fun n hn => ?_⟩
  obtain ⟨k, hk, hn1, hn2⟩ := exists_interval_dY_add hn
  by_cases hmid : n ≤ dY (k + 1)
  · by_cases hbad : ∃ i < dT k - 1, dDigit (dM k + i) n = 0
    · refine ⟨dA 0, ⟨0, rfl⟩, n - 1, ?_, ?_⟩
      · have h1 : dY k ≤ n - 1 := by have := dA_pos (k - 1); omega
        have h2 : n - 1 < dY (k + 1) := by have := dA_pos (k - 1); omega
        rw [mem_danzerB_iff_stageB hk h1 h2]
        right; right
        have hsucc : n - 1 + 1 = n := by have := dA_pos (k - 1); omega
        rwa [hsucc]
      · change dA 0 + (n - 1) = n
        simp only [dA]
        have := dA_pos (k - 1)
        omega
    · push Not at hbad
      set i := dG k n
      have hi_lt : i < dT k := Nat.mod_lt _ (dT_pos hk)
      have hp_le : dM k + i ≤ k - 1 := by
        have := dM_add_dT hk
        omega
      have ha_le : dA (dM k + i) ≤ dA (k - 1) := dA_strictMono.monotone hp_le
      have ha_pos : 0 < dA (dM k + i) := dA_pos (dM k + i)
      refine ⟨dA (dM k + i), ⟨dM k + i, rfl⟩, n - dA (dM k + i), ?_, ?_⟩
      · have hb1 : dY k ≤ n - dA (dM k + i) := by omega
        have hb2 : n - dA (dM k + i) < dY (k + 1) := by omega
        rw [mem_danzerB_iff_stageB hk hb1 hb2]
        right; left
        by_cases hi_top : i < dT k - 1
        · have hd_pos : 1 ≤ dDigit (dM k + i) n := by
            have := hbad i hi_top
            omega
          exact dG_sub_dA_eq_zero hk hi_top hd_pos rfl
        · have hi_eq : i = dT k - 1 := by omega
          have hp_eq : dM k + i = k - 1 := by
            have := dM_add_dT hk
            omega
          rw [hp_eq]
          exact dG_sub_top_eq_zero hk (by omega) hi_eq
      · change dA (dM k + i) + (n - dA (dM k + i)) = n
        omega
  · push Not at hmid
    refine ⟨dA 0, ⟨0, rfl⟩, n - 1, ?_, ?_⟩
    · have hb1 : dY (k + 1) ≤ n - 1 := by omega
      have hb2 : n - 1 < dY (k + 1) + dA k := by omega
      have hb3 : n - 1 < dY (k + 2) := lt_trans hb2
        (lt_trans (dY_add_dA_lt_dA (by omega)) (dA_lt_dY_succ (by omega)))
      rw [mem_danzerB_iff_stageB (by omega) hb1 hb3]
      left
      simpa using hb2
    · change dA 0 + (n - 1) = n
      simp only [dA]; omega

/-! ### Counting functions and `A(x) * B(x) / x → 1` -/

private lemma counting_danzerA {k x : ℕ} (hk : 1 ≤ k) (hx1 : dA (k - 1) ≤ x) (hx2 : x < dA k) :
    counting danzerA x = k := by
  unfold counting danzerA
  have heq : Set.range dA ∩ Set.Icc 1 x = ↑((Finset.range k).image dA) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Icc, Finset.mem_coe,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, rfl⟩, _, hjx⟩
      refine ⟨j, ?_, rfl⟩
      by_contra hge
      push Not at hge
      have := dA_strictMono.monotone hge
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, rfl⟩, dA_pos j, ?_⟩
      exact le_trans (dA_strictMono.monotone (by omega)) hx1
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ dA_strictMono.injective,
    Finset.card_range]

open Classical in
private lemma card_stageB_Ico_upper {k L R : ℕ} (hk : 4 ≤ k)
    (hL : dY k ≤ L) (hLR : L ≤ R) :
    (((Finset.Ico L R).filter (fun b => stageB k b)).card : ℝ) ≤
      (dA (k - 1) : ℝ) +
      (((R - L : ℕ) : ℝ) / (dT k : ℝ) + 2 * (dA (k - 1) : ℝ)) +
      (k : ℝ) * (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (dA (k - 2) : ℝ)) := by
  set S := Finset.Ico L R
  have hsub : S.filter (fun b => stageB k b) ⊆
      Finset.Ico (dY k) (dY k + dA (k - 1)) ∪
      S.filter (fun b => dG k b = 0) ∪
      (Finset.range (dT k - 1)).biUnion (fun i => S.filter (fun b => dDigit (dM k + i) (b + 1) = 0)) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico, Finset.mem_biUnion,
      Finset.mem_range, S] at hb ⊢
    rcases hb.2 with h1 | h2 | ⟨i, hi, h3⟩
    · left; left; exact ⟨by omega, h1⟩
    · left; right; exact ⟨hb.1, h2⟩
    · right; exact ⟨i, hi, hb.1, h3⟩
  have hcard1 : (S.filter (fun b => stageB k b)).card ≤
      (Finset.Ico (dY k) (dY k + dA (k - 1))).card +
      (S.filter (fun b => dG k b = 0)).card +
      ∑ i ∈ Finset.range (dT k - 1), (S.filter (fun b => dDigit (dM k + i) (b + 1) = 0)).card := by
    calc (S.filter (fun b => stageB k b)).card
        ≤ (Finset.Ico (dY k) (dY k + dA (k - 1)) ∪
            S.filter (fun b => dG k b = 0) ∪
            (Finset.range (dT k - 1)).biUnion (fun i => S.filter (fun b => dDigit (dM k + i) (b + 1) = 0))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Ico (dY k) (dY k + dA (k - 1)) ∪ S.filter (fun b => dG k b = 0)).card +
            ((Finset.range (dT k - 1)).biUnion (fun i => S.filter (fun b => dDigit (dM k + i) (b + 1) = 0))).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Ico (dY k) (dY k + dA (k - 1))).card + (S.filter (fun b => dG k b = 0)).card +
            ∑ i ∈ Finset.range (dT k - 1), (S.filter (fun b => dDigit (dM k + i) (b + 1) = 0)).card := by
          have h1 := Finset.card_union_le (Finset.Ico (dY k) (dY k + dA (k - 1))) (S.filter (fun b => dG k b = 0))
          have h2 := Finset.card_biUnion_le (s := Finset.range (dT k - 1))
            (t := fun i => S.filter (fun b => dDigit (dM k + i) (b + 1) = 0))
          omega
  have hpatch : (Finset.Ico (dY k) (dY k + dA (k - 1))).card = dA (k - 1) := by
    rw [Nat.card_Ico]; omega
  have hG := (card_dG_Ico_bounds hk hLR).2
  have hbad_sum : (∑ i ∈ Finset.range (dT k - 1),
      ((S.filter (fun b => dDigit (dM k + i) (b + 1) = 0)).card : ℝ)) ≤
      (k : ℝ) * (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (dA (k - 2) : ℝ)) := by
    have hterm : ∀ i ∈ Finset.range (dT k - 1),
        ((S.filter (fun b => dDigit (dM k + i) (b + 1) = 0)).card : ℝ) ≤
        ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (dA (k - 2) : ℝ) := by
      intro i hi
      have hi' : i < dT k - 1 := Finset.mem_range.1 hi
      have h1 := card_dDigit_zero_shift_Ico_le (j := dM k + i) hLR
      have hR_lb : (k : ℝ) ^ 3 ≤ (dR (dM k + i) : ℝ) := by
        exact_mod_cast k_cube_le_dR_self (k := k) (j := dM k + i) (by omega)
      have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        positivity
      have hdiv : ((R - L : ℕ) : ℝ) / (dR (dM k + i) : ℝ) ≤ ((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk3 hR_lb
      have hAle : dA (dM k + i) ≤ dA (k - 2) := by
        apply dA_strictMono.monotone
        have := dM_add_dT hk
        have := two_le_dT hk
        omega
      have hAleR : (dA (dM k + i) : ℝ) ≤ (dA (k - 2) : ℝ) := by exact_mod_cast hAle
      linarith
    calc ∑ i ∈ Finset.range (dT k - 1),
            ((S.filter (fun b => dDigit (dM k + i) (b + 1) = 0)).card : ℝ)
        ≤ ∑ _i ∈ Finset.range (dT k - 1),
            (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (dA (k - 2) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((dT k - 1 : ℕ) : ℝ) * (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (dA (k - 2) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (((R - L : ℕ) : ℝ) / ((k : ℝ) ^ 3) + 2 * (dA (k - 2) : ℝ)) := by
          have htk : ((dT k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
            have : dT k - 1 ≤ k := by unfold dT; omega
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right htk (by positivity)
  have hcast1 : ((S.filter (fun b => stageB k b)).card : ℝ) ≤
      (dA (k - 1) : ℝ) + ((S.filter (fun b => dG k b = 0)).card : ℝ) +
      ∑ i ∈ Finset.range (dT k - 1), ((S.filter (fun b => dDigit (dM k + i) (b + 1) = 0)).card : ℝ) := by
    rw [hpatch] at hcard1
    exact_mod_cast hcard1
  linarith

open Classical in
private lemma counting_danzerB_eq_Ico (x : ℕ) :
    counting danzerB x = ((Finset.Ico 1 (x + 1)).filter (fun b => b ∈ danzerB)).card := by
  unfold counting
  have heq : danzerB ∩ Set.Icc 1 x = ↑((Finset.Ico 1 (x + 1)).filter (fun b => b ∈ danzerB)) := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨hb, h1, h2⟩ => ⟨⟨h1, by omega⟩, hb⟩, fun ⟨⟨h1, h2⟩, hb⟩ => ⟨hb, h1, by omega⟩⟩
  rw [heq, Set.ncard_coe_finset]

private lemma real_pow_ge_self {k : ℝ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) : k ≤ k ^ n := by
  calc k = k ^ 1 := (pow_one k).symm
    _ ≤ k ^ n := pow_le_pow_right₀ hk hn

open Classical in
private lemma danzer_ratio_bounds_lt_dY {k x : ℕ} (hk : 6 ≤ k)
    (hx1 : dA (k - 1) ≤ x) (hxY : x < dY k) :
    1 - 10 / (k : ℝ) ≤ ((k : ℝ) * (counting danzerB x : ℝ)) / (x : ℝ) ∧
    ((k : ℝ) * (counting danzerB x : ℝ)) / (x : ℝ) ≤ (k : ℝ) / (dT (k - 1) : ℝ) + 20 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast lt_of_lt_of_le (dA_pos (k - 1)) hx1
  have ht1_pos : (0 : ℝ) < (dT (k - 1) : ℝ) := by exact_mod_cast dT_pos (by omega)
  have ht1_le_k : (dT (k - 1) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show dT (k - 1) ≤ k by unfold dT; omega)
  have hA_step : dA (k - 1) = k ^ 6 * dA (k - 2) := by
    have h1 : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [h1, dA]
    unfold dR
    rw [show k - 2 + 2 = k by omega]
  have hA2_le_x : (k : ℝ) ^ 6 * (dA (k - 2) : ℝ) ≤ (x : ℝ) := by
    have : k ^ 6 * dA (k - 2) ≤ x := by omega
    exact_mod_cast this
  have hA2_div : (dA (k - 2) : ℝ) ≤ (x : ℝ) / (k : ℝ) ^ 6 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hY1_le : dY (k - 1) ≤ k ^ 2 * dA (k - 2) := by
    unfold dY
    rw [show k - 1 - 1 = k - 2 by omega]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
  have hY1_le_x : (dY (k - 1) : ℝ) ≤ (x : ℝ) / (k : ℝ) ^ 4 := by
    have h1 : (dY (k - 1) : ℝ) ≤ (k : ℝ) ^ 2 * (dA (k - 2) : ℝ) := by exact_mod_cast hY1_le
    rw [le_div_iff₀ (by positivity)]
    calc (dY (k - 1) : ℝ) * (k : ℝ) ^ 4
        ≤ ((k : ℝ) ^ 2 * (dA (k - 2) : ℝ)) * (k : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (k : ℝ) ^ 6 * (dA (k - 2) : ℝ) := by ring
      _ ≤ (x : ℝ) := hA2_le_x
  have hY1_lt_A1 : dY (k - 1) < dA (k - 1) :=
    lt_trans (Nat.lt_add_of_pos_right (dA_pos (k - 2))) (dY_add_dA_lt_dA (by omega))
  have h1_le_Y1 : 1 ≤ dY (k - 1) := by
    unfold dY
    have h1 := dA_pos (k - 1 - 1)
    have h2 : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow 2 (k - 1) (by omega)
    nlinarith
  have hB_eq := counting_danzerB_eq_Ico x
  have hk1_eq : k - 1 + 1 = k := by omega
  have hkm1 : k - 1 - 1 = k - 2 := by omega
  constructor
  · -- Lower bound
    have hsub : (Finset.Ico (dY (k - 1)) (x + 1)).filter (fun b => dG (k - 1) b = 0) ⊆
        (Finset.Ico 1 (x + 1)).filter (fun b => b ∈ danzerB) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_Ico] at hb ⊢
      refine ⟨⟨by omega, hb.1.2⟩, ?_⟩
      have hb_lt : b < dY (k - 1 + 1) := by rw [hk1_eq]; omega
      rw [mem_danzerB_iff_stageB (k := k - 1) (by omega) hb.1.1 hb_lt]
      exact Or.inr (Or.inl hb.2)
    have hB_lb : (((Finset.Ico (dY (k - 1)) (x + 1)).filter (fun b => dG (k - 1) b = 0)).card : ℝ) ≤
        (counting danzerB x : ℝ) := by
      rw [hB_eq]; exact_mod_cast Finset.card_le_card hsub
    have hG_lb := (card_dG_Ico_bounds (k := k - 1) (L := dY (k - 1)) (R := x + 1) (by omega) (by omega)).1
    have hsub_eq : (((x + 1) - dY (k - 1) : ℕ) : ℝ) = (x : ℝ) + 1 - (dY (k - 1) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hsub_eq, hkm1] at hG_lb
    have hB_lb2 : ((x : ℝ) - (dY (k - 1) : ℝ)) / (dT (k - 1) : ℝ) - 2 * (dA (k - 2) : ℝ) ≤
        (counting danzerB x : ℝ) := by
      have hstep : ((x : ℝ) - (dY (k - 1) : ℝ)) / (dT (k - 1) : ℝ) ≤
          ((x : ℝ) + 1 - (dY (k - 1) : ℝ)) / (dT (k - 1) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt ht1_pos)
      linarith
    have h1_le_kt : (1 : ℝ) ≤ (k : ℝ) / (dT (k - 1) : ℝ) := (one_le_div ht1_pos).2 ht1_le_k
    have hmul := mul_le_mul_of_nonneg_left hB_lb2 (le_of_lt hkpos)
    have hterm1 : (x : ℝ) - (x : ℝ) / (k : ℝ) ^ 4 ≤ (x : ℝ) - (dY (k - 1) : ℝ) := by linarith
    have hnonneg : (0 : ℝ) ≤ (x : ℝ) - (x : ℝ) / (k : ℝ) ^ 4 := by
      have hdiv_le : (x : ℝ) / (k : ℝ) ^ 4 ≤ (x : ℝ) :=
        div_le_self (le_of_lt hxpos) (le_trans hk1 (real_pow_ge_self hk1 (by norm_num)))
      linarith
    have hterm2 : (x : ℝ) - (x : ℝ) / (k : ℝ) ^ 4 ≤
        (k : ℝ) * (((x : ℝ) - (dY (k - 1) : ℝ)) / (dT (k - 1) : ℝ)) := by
      have hrew : (k : ℝ) * (((x : ℝ) - (dY (k - 1) : ℝ)) / (dT (k - 1) : ℝ)) =
          ((k : ℝ) / (dT (k - 1) : ℝ)) * ((x : ℝ) - (dY (k - 1) : ℝ)) := by ring
      rw [hrew]
      calc (x : ℝ) - (x : ℝ) / (k : ℝ) ^ 4
          = 1 * ((x : ℝ) - (x : ℝ) / (k : ℝ) ^ 4) := by ring
        _ ≤ ((k : ℝ) / (dT (k - 1) : ℝ)) * ((x : ℝ) - (dY (k - 1) : ℝ)) :=
            mul_le_mul h1_le_kt hterm1 hnonneg (by positivity)
    have hterm3 : 2 * (k : ℝ) * (dA (k - 2) : ℝ) ≤ 2 * (x : ℝ) / (k : ℝ) ^ 5 := by
      have := mul_le_mul_of_nonneg_left hA2_div (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
      have heq : 2 * (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) = 2 * (x : ℝ) / (k : ℝ) ^ 5 := by field_simp
      linarith
    have h4 : (x : ℝ) / (k : ℝ) ^ 4 ≤ (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hxpos) hkpos (real_pow_ge_self hk1 (by norm_num))
    have h5 : 2 * (x : ℝ) / (k : ℝ) ^ 5 ≤ 2 * (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hkpos (real_pow_ge_self hk1 (by norm_num))
    have h3_10 : (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) ≤ 10 / (k : ℝ) * (x : ℝ) := by
      have hl : (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) = 3 * ((x : ℝ) / (k : ℝ)) := by ring
      have hr : 10 / (k : ℝ) * (x : ℝ) = 10 * ((x : ℝ) / (k : ℝ)) := by ring
      have hpos : 0 ≤ (x : ℝ) / (k : ℝ) := by positivity
      linarith
    have hlhs : (1 - 10 / (k : ℝ)) * (x : ℝ) = (x : ℝ) - 10 / (k : ℝ) * (x : ℝ) := by ring
    have hmul_expand : (k : ℝ) * (((x : ℝ) - (dY (k - 1) : ℝ)) / (dT (k - 1) : ℝ) - 2 * (dA (k - 2) : ℝ)) =
        (k : ℝ) * (((x : ℝ) - (dY (k - 1) : ℝ)) / (dT (k - 1) : ℝ)) - 2 * (k : ℝ) * (dA (k - 2) : ℝ) := by ring
    rw [le_div_iff₀ hxpos]
    linarith
  · -- Upper bound
    have hIco_eq :
        (Finset.Ico (dY (k - 1)) (x + 1)).filter (fun b => b ∈ danzerB) =
        (Finset.Ico (dY (k - 1)) (x + 1)).filter (fun b => stageB (k - 1) b) := by
      refine Finset.filter_congr fun b hb => ?_
      simp only [Finset.mem_Ico] at hb
      have hb_lt : b < dY (k - 1 + 1) := by rw [hk1_eq]; omega
      exact mem_danzerB_iff_stageB (by omega) hb.1 hb_lt
    have hunion : Finset.Ico 1 (x + 1) =
        Finset.Ico 1 (dY (k - 1)) ∪ Finset.Ico (dY (k - 1)) (x + 1) :=
      (Finset.Ico_union_Ico_eq_Ico h1_le_Y1 (by omega)).symm
    have hB_ub1 : ((Finset.Ico 1 (x + 1)).filter (fun b => b ∈ danzerB)).card ≤
        dY (k - 1) + ((Finset.Ico (dY (k - 1)) (x + 1)).filter (fun b => stageB (k - 1) b)).card := by
      rw [hunion, Finset.filter_union, hIco_eq]
      have h1 := Finset.card_union_le
        ((Finset.Ico 1 (dY (k - 1))).filter (fun b => b ∈ danzerB))
        ((Finset.Ico (dY (k - 1)) (x + 1)).filter (fun b => stageB (k - 1) b))
      have h2 : ((Finset.Ico 1 (dY (k - 1))).filter (fun b => b ∈ danzerB)).card ≤ dY (k - 1) := by
        have := Finset.card_le_card (Finset.filter_subset (fun b => b ∈ danzerB) (Finset.Ico 1 (dY (k - 1))))
        rw [Nat.card_Ico] at this; omega
      omega
    have hst := card_stageB_Ico_upper (k := k - 1) (L := dY (k - 1)) (R := x + 1) (by omega) le_rfl (by omega)
    have hA3_le : (dA (k - 1 - 2) : ℝ) ≤ (dA (k - 2) : ℝ) := by
      exact_mod_cast dA_strictMono.monotone (by omega)
    have hRL_le : (((x + 1) - dY (k - 1) : ℕ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast (show x + 1 - dY (k - 1) ≤ x by omega)
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hk1_cube : (k : ℝ) ^ 3 / 2 ≤ ((k : ℝ) - 1) ^ 3 := by
      have : 2 * ((k : ℝ) - 1) ^ 3 - (k : ℝ) ^ 3 = (k : ℝ) ^ 2 * ((k : ℝ) - 6) + 6 * (k : ℝ) - 2 := by ring
      nlinarith [sq_nonneg (k : ℝ)]
    have hdiv_cube : (x : ℝ) / ((k : ℝ) - 1) ^ 3 ≤ 2 * (x : ℝ) / (k : ℝ) ^ 3 := by
      have h1 : (x : ℝ) / ((k : ℝ) - 1) ^ 3 ≤ (x : ℝ) / ((k : ℝ) ^ 3 / 2) :=
        div_le_div_of_nonneg_left (le_of_lt hxpos) (by positivity) hk1_cube
      have h2 : (x : ℝ) / ((k : ℝ) ^ 3 / 2) = 2 * (x : ℝ) / (k : ℝ) ^ 3 := by field_simp
      linarith
    have hB_ub2 : (counting danzerB x : ℝ) ≤
        (x : ℝ) / (dT (k - 1) : ℝ) + (x : ℝ) / (k : ℝ) ^ 4 + 3 * (dA (k - 2) : ℝ) +
        (k : ℝ) * (2 * (x : ℝ) / (k : ℝ) ^ 3 + 2 * (dA (k - 2) : ℝ)) := by
      rw [hB_eq]
      have hcast : (((Finset.Ico 1 (x + 1)).filter (fun b => b ∈ danzerB)).card : ℝ) ≤
          (dY (k - 1) : ℝ) + (((Finset.Ico (dY (k - 1)) (x + 1)).filter (fun b => stageB (k - 1) b)).card : ℝ) := by
        exact_mod_cast hB_ub1
      rw [hkm1, hkm1_cast] at hst
      have h1 : (((x + 1) - dY (k - 1) : ℕ) : ℝ) / (dT (k - 1) : ℝ) ≤ (x : ℝ) / (dT (k - 1) : ℝ) :=
        div_le_div_of_nonneg_right hRL_le (le_of_lt ht1_pos)
      have h2 : (((x + 1) - dY (k - 1) : ℕ) : ℝ) / ((k : ℝ) - 1) ^ 3 ≤ (x : ℝ) / ((k : ℝ) - 1) ^ 3 :=
        div_le_div_of_nonneg_right hRL_le (by positivity)
      have h3 : ((k : ℝ) - 1) * ((((x + 1) - dY (k - 1) : ℕ) : ℝ) / ((k : ℝ) - 1) ^ 3 + 2 * (dA (k - 1 - 2) : ℝ)) ≤
          (k : ℝ) * (2 * (x : ℝ) / (k : ℝ) ^ 3 + 2 * (dA (k - 2) : ℝ)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (le_of_lt hkpos)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hB_ub2 (le_of_lt hkpos)
    have hmain : (k : ℝ) * ((x : ℝ) / (dT (k - 1) : ℝ)) = ((k : ℝ) / (dT (k - 1) : ℝ)) * (x : ℝ) := by ring
    have he1 : (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 4) = (x : ℝ) / (k : ℝ) ^ 3 := by field_simp
    have he2 : (k : ℝ) * (3 * (dA (k - 2) : ℝ)) ≤ 3 * (x : ℝ) / (k : ℝ) ^ 5 := by
      have := mul_le_mul_of_nonneg_left hA2_div (show (0 : ℝ) ≤ 3 * (k : ℝ) by positivity)
      have heq : 3 * (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) = 3 * (x : ℝ) / (k : ℝ) ^ 5 := by field_simp
      linarith
    have he3 : (k : ℝ) * ((k : ℝ) * (2 * (x : ℝ) / (k : ℝ) ^ 3)) = 2 * (x : ℝ) / (k : ℝ) := by field_simp
    have he4 : (k : ℝ) * ((k : ℝ) * (2 * (dA (k - 2) : ℝ))) ≤ 2 * (x : ℝ) / (k : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hA2_div (show (0 : ℝ) ≤ 2 * (k : ℝ) * (k : ℝ) by positivity)
      have heq : 2 * (k : ℝ) * (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) = 2 * (x : ℝ) / (k : ℝ) ^ 4 := by field_simp
      linarith
    have hp3 : (x : ℝ) / (k : ℝ) ^ 3 ≤ (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hxpos) hkpos (real_pow_ge_self hk1 (by norm_num))
    have hp4 : 2 * (x : ℝ) / (k : ℝ) ^ 4 ≤ 2 * (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hkpos (real_pow_ge_self hk1 (by norm_num))
    have hp5 : 3 * (x : ℝ) / (k : ℝ) ^ 5 ≤ 3 * (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hkpos (real_pow_ge_self hk1 (by norm_num))
    have h8_20 : (x : ℝ) / (k : ℝ) + 3 * (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) ≤
        20 / (k : ℝ) * (x : ℝ) := by
      have hl : (x : ℝ) / (k : ℝ) + 3 * (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) =
          8 * ((x : ℝ) / (k : ℝ)) := by ring
      have hr : 20 / (k : ℝ) * (x : ℝ) = 20 * ((x : ℝ) / (k : ℝ)) := by ring
      have hpos : 0 ≤ (x : ℝ) / (k : ℝ) := by positivity
      linarith
    have hexpand : (k : ℝ) * ((x : ℝ) / (dT (k - 1) : ℝ) + (x : ℝ) / (k : ℝ) ^ 4 + 3 * (dA (k - 2) : ℝ) +
        (k : ℝ) * (2 * (x : ℝ) / (k : ℝ) ^ 3 + 2 * (dA (k - 2) : ℝ))) =
        (k : ℝ) * ((x : ℝ) / (dT (k - 1) : ℝ)) + (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 4) +
        (k : ℝ) * (3 * (dA (k - 2) : ℝ)) + (k : ℝ) * ((k : ℝ) * (2 * (x : ℝ) / (k : ℝ) ^ 3)) +
        (k : ℝ) * ((k : ℝ) * (2 * (dA (k - 2) : ℝ))) := by ring
    have hrhs : ((k : ℝ) / (dT (k - 1) : ℝ) + 20 / (k : ℝ)) * (x : ℝ) =
        ((k : ℝ) / (dT (k - 1) : ℝ)) * (x : ℝ) + 20 / (k : ℝ) * (x : ℝ) := by ring
    rw [div_le_iff₀ hxpos]
    linarith only [hmul, hmain, he1, he2, he3, he4, hp3, hp4, hp5, h8_20, hexpand, hrhs]

open Classical in
private lemma danzer_ratio_bounds_ge_dY {k x : ℕ} (hk : 6 ≤ k)
    (hx1 : dA (k - 1) ≤ x) (hx2 : x < dA k) (hxY : dY k ≤ x) :
    1 - 10 / (k : ℝ) ≤ ((k : ℝ) * (counting danzerB x : ℝ)) / (x : ℝ) ∧
    ((k : ℝ) * (counting danzerB x : ℝ)) / (x : ℝ) ≤ (k : ℝ) / (dT (k - 1) : ℝ) + 20 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast lt_of_lt_of_le (dA_pos (k - 1)) hx1
  have ht1_pos : (0 : ℝ) < (dT (k - 1) : ℝ) := by exact_mod_cast dT_pos (by omega)
  have ht_pos : (0 : ℝ) < (dT k : ℝ) := by exact_mod_cast dT_pos (by omega)
  have ht_le : (dT (k - 1) : ℝ) ≤ (dT k : ℝ) := by exact_mod_cast dT_mono (by omega)
  have ht_le_k : (dT k : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show dT k ≤ k by unfold dT; omega)
  have hA_step : dA (k - 1) = k ^ 6 * dA (k - 2) := by
    have h1 : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [h1, dA]
    unfold dR
    rw [show k - 2 + 2 = k by omega]
  have hA2_le_x : (k : ℝ) ^ 6 * (dA (k - 2) : ℝ) ≤ (x : ℝ) := by
    have : k ^ 6 * dA (k - 2) ≤ x := by omega
    exact_mod_cast this
  have hA2_div : (dA (k - 2) : ℝ) ≤ (x : ℝ) / (k : ℝ) ^ 6 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hA1_le_x : (k : ℝ) ^ 2 * (dA (k - 1) : ℝ) ≤ (x : ℝ) := by
    have : k ^ 2 * dA (k - 1) ≤ x := hxY
    exact_mod_cast this
  have hA1_div : (dA (k - 1) : ℝ) ≤ (x : ℝ) / (k : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hY1_le : dY (k - 1) ≤ k ^ 2 * dA (k - 2) := by
    unfold dY
    rw [show k - 1 - 1 = k - 2 by omega]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
  have hY1_le_x : (dY (k - 1) : ℝ) ≤ (x : ℝ) / (k : ℝ) ^ 4 := by
    have h1 : (dY (k - 1) : ℝ) ≤ (k : ℝ) ^ 2 * (dA (k - 2) : ℝ) := by exact_mod_cast hY1_le
    rw [le_div_iff₀ (by positivity)]
    calc (dY (k - 1) : ℝ) * (k : ℝ) ^ 4
        ≤ ((k : ℝ) ^ 2 * (dA (k - 2) : ℝ)) * (k : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (k : ℝ) ^ 6 * (dA (k - 2) : ℝ) := by ring
      _ ≤ (x : ℝ) := hA2_le_x
  have h1_le_Y1 : 1 ≤ dY (k - 1) := by
    unfold dY
    have h1 := dA_pos (k - 1 - 1)
    have h2 : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow 2 (k - 1) (by omega)
    nlinarith
  have hY1_le_Yk : dY (k - 1) ≤ dY k := dY_mono_ge (by omega) (by omega)
  have hYk_le_x1 : dY k ≤ x + 1 := by omega
  have hA_lt_Ysucc : dA k < dY (k + 1) := dA_lt_dY_succ (by omega)
  have hB_eq := counting_danzerB_eq_Ico x
  have hk1_eq : k - 1 + 1 = k := by omega
  have hkm1 : k - 1 - 1 = k - 2 := by omega
  constructor
  · -- Lower bound
    have hdisj : Disjoint
        ((Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => dG (k - 1) b = 0))
        ((Finset.Ico (dY k) (x + 1)).filter (fun b => dG k b = 0)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hb1 hb2
      omega
    have hsub :
        (Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => dG (k - 1) b = 0) ∪
        (Finset.Ico (dY k) (x + 1)).filter (fun b => dG k b = 0) ⊆
        (Finset.Ico 1 (x + 1)).filter (fun b => b ∈ danzerB) := by
      intro b hb
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hb ⊢
      rcases hb with ⟨⟨h1, h2⟩, hg⟩ | ⟨⟨h1, h2⟩, hg⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hb_lt : b < dY (k - 1 + 1) := by rw [hk1_eq]; omega
        rw [mem_danzerB_iff_stageB (k := k - 1) (by omega) h1 hb_lt]
        exact Or.inr (Or.inl hg)
      · refine ⟨⟨by omega, h2⟩, ?_⟩
        rw [mem_danzerB_iff_stageB (k := k) (by omega) h1 (by omega)]
        exact Or.inr (Or.inl hg)
    have hB_lb :
        (((Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => dG (k - 1) b = 0)).card : ℝ) +
        (((Finset.Ico (dY k) (x + 1)).filter (fun b => dG k b = 0)).card : ℝ) ≤
        (counting danzerB x : ℝ) := by
      rw [hB_eq]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at h1
      exact_mod_cast h1
    have hG1 := (card_dG_Ico_bounds (k := k - 1) (L := dY (k - 1)) (R := dY k) (by omega) hY1_le_Yk).1
    have hG2 := (card_dG_Ico_bounds (k := k) (L := dY k) (R := x + 1) (by omega) hYk_le_x1).1
    rw [hkm1] at hG1
    have hG1' : ((dY k - dY (k - 1) : ℕ) : ℝ) / (dT k : ℝ) - 2 * (dA (k - 2) : ℝ) ≤
        (((Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => dG (k - 1) b = 0)).card : ℝ) := by
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (dY k - dY (k - 1))) ht1_pos ht_le
      linarith
    have htelescope : ((dY k - dY (k - 1) : ℕ) : ℝ) + ((x + 1 - dY k : ℕ) : ℝ) =
        (x : ℝ) + 1 - (dY (k - 1) : ℝ) := by
      rw [Nat.cast_sub hY1_le_Yk, Nat.cast_sub hYk_le_x1, Nat.cast_add, Nat.cast_one]
      ring
    have hB_lb2 : ((x : ℝ) - (dY (k - 1) : ℝ)) / (dT k : ℝ) - 2 * (dA (k - 2) : ℝ) - 2 * (dA (k - 1) : ℝ) ≤
        (counting danzerB x : ℝ) := by
      have hsum_div : ((dY k - dY (k - 1) : ℕ) : ℝ) / (dT k : ℝ) + ((x + 1 - dY k : ℕ) : ℝ) / (dT k : ℝ) =
          ((x : ℝ) + 1 - (dY (k - 1) : ℝ)) / (dT k : ℝ) := by
        rw [← add_div, htelescope]
      have hstep : ((x : ℝ) - (dY (k - 1) : ℝ)) / (dT k : ℝ) ≤
          ((x : ℝ) + 1 - (dY (k - 1) : ℝ)) / (dT k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt ht_pos)
      linarith
    have h1_le_kt : (1 : ℝ) ≤ (k : ℝ) / (dT k : ℝ) := (one_le_div ht_pos).2 ht_le_k
    have hmul := mul_le_mul_of_nonneg_left hB_lb2 (le_of_lt hkpos)
    have hnonneg : (0 : ℝ) ≤ (x : ℝ) - (x : ℝ) / (k : ℝ) ^ 4 := by
      have hdiv_le : (x : ℝ) / (k : ℝ) ^ 4 ≤ (x : ℝ) :=
        div_le_self (le_of_lt hxpos) (le_trans hk1 (real_pow_ge_self hk1 (by norm_num)))
      linarith
    have hterm2 : (x : ℝ) - (x : ℝ) / (k : ℝ) ^ 4 ≤
        (k : ℝ) * (((x : ℝ) - (dY (k - 1) : ℝ)) / (dT k : ℝ)) := by
      have hrew : (k : ℝ) * (((x : ℝ) - (dY (k - 1) : ℝ)) / (dT k : ℝ)) =
          ((k : ℝ) / (dT k : ℝ)) * ((x : ℝ) - (dY (k - 1) : ℝ)) := by ring
      rw [hrew]
      calc (x : ℝ) - (x : ℝ) / (k : ℝ) ^ 4
          = 1 * ((x : ℝ) - (x : ℝ) / (k : ℝ) ^ 4) := by ring
        _ ≤ ((k : ℝ) / (dT k : ℝ)) * ((x : ℝ) - (dY (k - 1) : ℝ)) :=
            mul_le_mul h1_le_kt (by linarith) hnonneg (by positivity)
    have hA2_err : 2 * (k : ℝ) * (dA (k - 2) : ℝ) ≤ 2 * (x : ℝ) / (k : ℝ) ^ 5 := by
      have := mul_le_mul_of_nonneg_left hA2_div (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
      have heq : 2 * (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) = 2 * (x : ℝ) / (k : ℝ) ^ 5 := by field_simp
      linarith
    have hA1_err : 2 * (k : ℝ) * (dA (k - 1) : ℝ) ≤ 2 * (x : ℝ) / (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hA1_div (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
      have heq : 2 * (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 2) = 2 * (x : ℝ) / (k : ℝ) := by field_simp
      linarith
    have h4 : (x : ℝ) / (k : ℝ) ^ 4 ≤ (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hxpos) hkpos (real_pow_ge_self hk1 (by norm_num))
    have h5 : 2 * (x : ℝ) / (k : ℝ) ^ 5 ≤ 2 * (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hkpos (real_pow_ge_self hk1 (by norm_num))
    have h5_10 : (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) ≤
        10 / (k : ℝ) * (x : ℝ) := by
      have hl : (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) + 2 * (x : ℝ) / (k : ℝ) =
          5 * ((x : ℝ) / (k : ℝ)) := by ring
      have hr : 10 / (k : ℝ) * (x : ℝ) = 10 * ((x : ℝ) / (k : ℝ)) := by ring
      have hpos : 0 ≤ (x : ℝ) / (k : ℝ) := by positivity
      linarith
    have hlhs : (1 - 10 / (k : ℝ)) * (x : ℝ) = (x : ℝ) - 10 / (k : ℝ) * (x : ℝ) := by ring
    have hexpand : (k : ℝ) * (((x : ℝ) - (dY (k - 1) : ℝ)) / (dT k : ℝ) - 2 * (dA (k - 2) : ℝ) - 2 * (dA (k - 1) : ℝ)) =
        (k : ℝ) * (((x : ℝ) - (dY (k - 1) : ℝ)) / (dT k : ℝ)) - 2 * (k : ℝ) * (dA (k - 2) : ℝ) -
        2 * (k : ℝ) * (dA (k - 1) : ℝ) := by ring
    rw [le_div_iff₀ hxpos]
    linarith
  · -- Upper bound
    have hIco1_eq :
        (Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => b ∈ danzerB) =
        (Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => stageB (k - 1) b) := by
      refine Finset.filter_congr fun b hb => ?_
      simp only [Finset.mem_Ico] at hb
      have hb_lt : b < dY (k - 1 + 1) := by rw [hk1_eq]; omega
      exact mem_danzerB_iff_stageB (by omega) hb.1 hb_lt
    have hIco2_eq :
        (Finset.Ico (dY k) (x + 1)).filter (fun b => b ∈ danzerB) =
        (Finset.Ico (dY k) (x + 1)).filter (fun b => stageB k b) := by
      refine Finset.filter_congr fun b hb => ?_
      simp only [Finset.mem_Ico] at hb
      exact mem_danzerB_iff_stageB (by omega) hb.1 (by omega)
    have hunion1 : Finset.Ico 1 (x + 1) =
        Finset.Ico 1 (dY (k - 1)) ∪ Finset.Ico (dY (k - 1)) (dY k) ∪ Finset.Ico (dY k) (x + 1) := by
      rw [Finset.Ico_union_Ico_eq_Ico h1_le_Y1 hY1_le_Yk,
        Finset.Ico_union_Ico_eq_Ico (le_trans h1_le_Y1 hY1_le_Yk) hYk_le_x1]
    have hB_ub1 : ((Finset.Ico 1 (x + 1)).filter (fun b => b ∈ danzerB)).card ≤
        dY (k - 1) +
        ((Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => stageB (k - 1) b)).card +
        ((Finset.Ico (dY k) (x + 1)).filter (fun b => stageB k b)).card := by
      rw [hunion1, Finset.filter_union, Finset.filter_union, hIco1_eq, hIco2_eq]
      have h1 := Finset.card_union_le
        ((Finset.Ico 1 (dY (k - 1))).filter (fun b => b ∈ danzerB) ∪
          (Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => stageB (k - 1) b))
        ((Finset.Ico (dY k) (x + 1)).filter (fun b => stageB k b))
      have h2 := Finset.card_union_le
        ((Finset.Ico 1 (dY (k - 1))).filter (fun b => b ∈ danzerB))
        ((Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => stageB (k - 1) b))
      have h3 : ((Finset.Ico 1 (dY (k - 1))).filter (fun b => b ∈ danzerB)).card ≤ dY (k - 1) := by
        have := Finset.card_le_card (Finset.filter_subset (fun b => b ∈ danzerB) (Finset.Ico 1 (dY (k - 1))))
        rw [Nat.card_Ico] at this; omega
      omega
    have hst1 := card_stageB_Ico_upper (k := k - 1) (L := dY (k - 1)) (R := dY k) (by omega) le_rfl hY1_le_Yk
    have hst2 := card_stageB_Ico_upper (k := k) (L := dY k) (R := x + 1) (by omega) le_rfl hYk_le_x1
    have hA3_le : (dA (k - 1 - 2) : ℝ) ≤ (dA (k - 2) : ℝ) := by
      exact_mod_cast dA_strictMono.monotone (by omega)
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmain2_le : ((x + 1 - dY k : ℕ) : ℝ) / (dT k : ℝ) ≤
        ((x + 1 - dY k : ℕ) : ℝ) / (dT (k - 1) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht1_pos ht_le
    have htel_le : ((dY k - dY (k - 1) : ℕ) : ℝ) + ((x + 1 - dY k : ℕ) : ℝ) ≤ (x : ℝ) := by
      have h1 : (dY k - dY (k - 1)) + (x + 1 - dY k) ≤ x := by omega
      exact_mod_cast h1
    have hmain_sum :
        ((dY k - dY (k - 1) : ℕ) : ℝ) / (dT (k - 1) : ℝ) +
        ((x + 1 - dY k : ℕ) : ℝ) / (dT k : ℝ) ≤ (x : ℝ) / (dT (k - 1) : ℝ) := by
      have h1 : ((dY k - dY (k - 1) : ℕ) : ℝ) / (dT (k - 1) : ℝ) +
          ((x + 1 - dY k : ℕ) : ℝ) / (dT (k - 1) : ℝ) =
          (((dY k - dY (k - 1) : ℕ) : ℝ) + ((x + 1 - dY k : ℕ) : ℝ)) / (dT (k - 1) : ℝ) := by
        rw [add_div]
      have h2 := div_le_div_of_nonneg_right htel_le (le_of_lt ht1_pos)
      linarith
    have hlen1_le : ((dY k - dY (k - 1) : ℕ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast (show dY k - dY (k - 1) ≤ x by omega)
    have hlen2_le : ((x + 1 - dY k : ℕ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast (show x + 1 - dY k ≤ x by omega)
    have hk1_cube : (k : ℝ) ^ 3 / 2 ≤ ((k : ℝ) - 1) ^ 3 := by
      have : 2 * ((k : ℝ) - 1) ^ 3 - (k : ℝ) ^ 3 = (k : ℝ) ^ 2 * ((k : ℝ) - 6) + 6 * (k : ℝ) - 2 := by ring
      nlinarith [sq_nonneg (k : ℝ)]
    have hdiv_cube : (x : ℝ) / ((k : ℝ) - 1) ^ 3 ≤ 2 * (x : ℝ) / (k : ℝ) ^ 3 := by
      have h1 : (x : ℝ) / ((k : ℝ) - 1) ^ 3 ≤ (x : ℝ) / ((k : ℝ) ^ 3 / 2) :=
        div_le_div_of_nonneg_left (le_of_lt hxpos) (by positivity) hk1_cube
      have h2 : (x : ℝ) / ((k : ℝ) ^ 3 / 2) = 2 * (x : ℝ) / (k : ℝ) ^ 3 := by field_simp
      linarith
    have hB_ub2 : (counting danzerB x : ℝ) ≤
        (x : ℝ) / (dT (k - 1) : ℝ) + (x : ℝ) / (k : ℝ) ^ 4 +
        3 * (dA (k - 2) : ℝ) + 3 * (dA (k - 1) : ℝ) +
        (k : ℝ) * (3 * (x : ℝ) / (k : ℝ) ^ 3 + 4 * (dA (k - 2) : ℝ)) := by
      rw [hB_eq]
      have hcast : (((Finset.Ico 1 (x + 1)).filter (fun b => b ∈ danzerB)).card : ℝ) ≤
          (dY (k - 1) : ℝ) +
          (((Finset.Ico (dY (k - 1)) (dY k)).filter (fun b => stageB (k - 1) b)).card : ℝ) +
          (((Finset.Ico (dY k) (x + 1)).filter (fun b => stageB k b)).card : ℝ) := by
        exact_mod_cast hB_ub1
      rw [hkm1, hkm1_cast] at hst1
      have hbad1 : ((k : ℝ) - 1) * (((dY k - dY (k - 1) : ℕ) : ℝ) / ((k : ℝ) - 1) ^ 3 + 2 * (dA (k - 1 - 2) : ℝ)) ≤
          (k : ℝ) * (2 * (x : ℝ) / (k : ℝ) ^ 3 + 2 * (dA (k - 2) : ℝ)) := by
        have h1 : ((dY k - dY (k - 1) : ℕ) : ℝ) / ((k : ℝ) - 1) ^ 3 ≤ (x : ℝ) / ((k : ℝ) - 1) ^ 3 :=
          div_le_div_of_nonneg_right hlen1_le (by positivity)
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (le_of_lt hkpos)
      have hbad2 : (k : ℝ) * (((x + 1 - dY k : ℕ) : ℝ) / (k : ℝ) ^ 3 + 2 * (dA (k - 2) : ℝ)) ≤
          (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 3 + 2 * (dA (k - 2) : ℝ)) := by
        have h1 : ((x + 1 - dY k : ℕ) : ℝ) / (k : ℝ) ^ 3 ≤ (x : ℝ) / (k : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hlen2_le (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hkpos)
      have hcomb : (k : ℝ) * (2 * (x : ℝ) / (k : ℝ) ^ 3 + 2 * (dA (k - 2) : ℝ)) +
          (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 3 + 2 * (dA (k - 2) : ℝ)) =
          (k : ℝ) * (3 * (x : ℝ) / (k : ℝ) ^ 3 + 4 * (dA (k - 2) : ℝ)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hB_ub2 (le_of_lt hkpos)
    have hmain : (k : ℝ) * ((x : ℝ) / (dT (k - 1) : ℝ)) = ((k : ℝ) / (dT (k - 1) : ℝ)) * (x : ℝ) := by ring
    have he1 : (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 4) = (x : ℝ) / (k : ℝ) ^ 3 := by field_simp
    have he2 : (k : ℝ) * (3 * (dA (k - 2) : ℝ)) ≤ 3 * (x : ℝ) / (k : ℝ) ^ 5 := by
      have := mul_le_mul_of_nonneg_left hA2_div (show (0 : ℝ) ≤ 3 * (k : ℝ) by positivity)
      have heq : 3 * (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) = 3 * (x : ℝ) / (k : ℝ) ^ 5 := by field_simp
      linarith
    have he3 : (k : ℝ) * (3 * (dA (k - 1) : ℝ)) ≤ 3 * (x : ℝ) / (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hA1_div (show (0 : ℝ) ≤ 3 * (k : ℝ) by positivity)
      have heq : 3 * (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 2) = 3 * (x : ℝ) / (k : ℝ) := by field_simp
      linarith
    have he4 : (k : ℝ) * ((k : ℝ) * (3 * (x : ℝ) / (k : ℝ) ^ 3)) = 3 * (x : ℝ) / (k : ℝ) := by field_simp
    have he5 : (k : ℝ) * ((k : ℝ) * (4 * (dA (k - 2) : ℝ))) ≤ 4 * (x : ℝ) / (k : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hA2_div (show (0 : ℝ) ≤ 4 * (k : ℝ) * (k : ℝ) by positivity)
      have heq : 4 * (k : ℝ) * (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 6) = 4 * (x : ℝ) / (k : ℝ) ^ 4 := by field_simp
      linarith
    have hp3 : (x : ℝ) / (k : ℝ) ^ 3 ≤ (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hxpos) hkpos (real_pow_ge_self hk1 (by norm_num))
    have hp4 : 4 * (x : ℝ) / (k : ℝ) ^ 4 ≤ 4 * (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hkpos (real_pow_ge_self hk1 (by norm_num))
    have hp5 : 3 * (x : ℝ) / (k : ℝ) ^ 5 ≤ 3 * (x : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hkpos (real_pow_ge_self hk1 (by norm_num))
    have h14_20 : (x : ℝ) / (k : ℝ) + 3 * (x : ℝ) / (k : ℝ) + 3 * (x : ℝ) / (k : ℝ) +
        3 * (x : ℝ) / (k : ℝ) + 4 * (x : ℝ) / (k : ℝ) ≤ 20 / (k : ℝ) * (x : ℝ) := by
      have hl : (x : ℝ) / (k : ℝ) + 3 * (x : ℝ) / (k : ℝ) + 3 * (x : ℝ) / (k : ℝ) +
          3 * (x : ℝ) / (k : ℝ) + 4 * (x : ℝ) / (k : ℝ) = 14 * ((x : ℝ) / (k : ℝ)) := by ring
      have hr : 20 / (k : ℝ) * (x : ℝ) = 20 * ((x : ℝ) / (k : ℝ)) := by ring
      have hpos : 0 ≤ (x : ℝ) / (k : ℝ) := by positivity
      linarith
    have hexpand : (k : ℝ) * ((x : ℝ) / (dT (k - 1) : ℝ) + (x : ℝ) / (k : ℝ) ^ 4 +
        3 * (dA (k - 2) : ℝ) + 3 * (dA (k - 1) : ℝ) +
        (k : ℝ) * (3 * (x : ℝ) / (k : ℝ) ^ 3 + 4 * (dA (k - 2) : ℝ))) =
        (k : ℝ) * ((x : ℝ) / (dT (k - 1) : ℝ)) + (k : ℝ) * ((x : ℝ) / (k : ℝ) ^ 4) +
        (k : ℝ) * (3 * (dA (k - 2) : ℝ)) + (k : ℝ) * (3 * (dA (k - 1) : ℝ)) +
        (k : ℝ) * ((k : ℝ) * (3 * (x : ℝ) / (k : ℝ) ^ 3)) +
        (k : ℝ) * ((k : ℝ) * (4 * (dA (k - 2) : ℝ))) := by ring
    have hrhs : ((k : ℝ) / (dT (k - 1) : ℝ) + 20 / (k : ℝ)) * (x : ℝ) =
        ((k : ℝ) / (dT (k - 1) : ℝ)) * (x : ℝ) + 20 / (k : ℝ) * (x : ℝ) := by ring
    rw [div_le_iff₀ hxpos]
    linarith only [hmul, hmain, he1, he2, he3, he4, he5, hp3, hp4, hp5, h14_20, hexpand, hrhs]

private lemma danzer_ratio_bounds {k x : ℕ} (hk : 6 ≤ k) (hx1 : dA (k - 1) ≤ x) (hx2 : x < dA k) :
    1 - 10 / (k : ℝ) ≤ (counting danzerA x * counting danzerB x : ℝ) / (x : ℝ) ∧
    (counting danzerA x * counting danzerB x : ℝ) / (x : ℝ) ≤ (k : ℝ) / (dT (k - 1) : ℝ) + 20 / (k : ℝ) := by
  rw [counting_danzerA (by omega) hx1 hx2]
  by_cases hxY : x < dY k
  · exact danzer_ratio_bounds_lt_dY hk hx1 hxY
  · push Not at hxY
    exact danzer_ratio_bounds_ge_dY hk hx1 hx2 hxY

private lemma exists_interval_dA {x : ℕ} (hx : dA 5 ≤ x) :
    ∃ k ≥ 6, dA (k - 1) ≤ x ∧ x < dA k := by
  have hex : ∃ m, x < dA m := ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) (dA_ge_id x)⟩
  let k := Nat.find hex
  have hk_lt : x < dA k := Nat.find_spec hex
  have hk_ge : 6 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : dA k ≤ dA 5 := dA_strictMono.monotone (by omega)
    omega
  refine ⟨k, hk_ge, ?_, hk_lt⟩
  have hprev := Nat.find_min hex (show k - 1 < k by omega)
  push Not at hprev
  exact hprev

private lemma danzer_tendsto :
    Tendsto (fun x : ℕ => (counting danzerA x * counting danzerB x : ℝ) / (x : ℝ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (40 / ε)
  let K : ℕ := max 6 (N + 4) ^ 2
  refine ⟨dA (K - 1), fun x hx => ?_⟩
  have hK6 : 6 ≤ K := by
    have : 6 ≤ max 6 (N + 4) := le_max_left _ _
    have hsq : max 6 (N + 4) ≤ max 6 (N + 4) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hx5 : dA 5 ≤ x := le_trans (dA_strictMono.monotone (by omega)) hx
  obtain ⟨k, hk6, hx1, hx2⟩ := exists_interval_dA hx5
  have hKk : K ≤ k := by
    by_contra hlt
    push Not at hlt
    have : dA k ≤ dA (K - 1) := dA_strictMono.monotone (by omega)
    omega
  obtain ⟨hlb, hub⟩ := danzer_ratio_bounds hk6 hx1 hx2
  rw [Real.dist_eq, abs_lt]
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h40_pos : (0 : ℝ) < 40 / ε := by positivity
  have hN_le_k : (N : ℝ) + 4 ≤ (k : ℝ) := by
    have h1 : N + 4 ≤ max 6 (N + 4) := le_max_right _ _
    have h2 : max 6 (N + 4) ≤ max 6 (N + 4) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h3 : N + 4 ≤ k := by omega
    exact_mod_cast h3
  have hk_gt40 : 40 / ε < (k : ℝ) := by linarith
  have h10_lt : 10 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hkR_pos]
    have h1 : 40 < ε * (k : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hk_gt40
    linarith
  have h20_lt : 20 / (k : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hkR_pos]
    have h1 : 40 < ε * (k : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hk_gt40
    linarith
  have hM_sq : (dM (k - 1) : ℝ) ^ 2 ≤ (k : ℝ) := by
    have h1 : dM (k - 1) ^ 2 ≤ k - 1 := by simpa [dM, sq] using Nat.sqrt_le (k - 1)
    have h2 : dM (k - 1) ^ 2 ≤ k := by omega
    exact_mod_cast h2
  have hM_half : (dM (k - 1) : ℝ) + 1 ≤ (k : ℝ) / 2 := by
    have hk36 : (36 : ℝ) ≤ (k : ℝ) := by
      have : 36 ≤ K := by
        have h1 : 6 ≤ max 6 (N + 4) := le_max_left _ _
        calc 36 = 6 ^ 2 := by norm_num
          _ ≤ max 6 (N + 4) ^ 2 := Nat.pow_le_pow_left h1 2
      exact_mod_cast le_trans this hKk
    have hM0 : (0 : ℝ) ≤ (dM (k - 1) : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((dM (k - 1) : ℝ) - 1)]
  have hM_eps : 4 * ((dM (k - 1) : ℝ) + 1) < ε * (k : ℝ) := by
    have hN2_le_k : (N : ℝ) ^ 2 ≤ (k : ℝ) := by
      have h1 : N ^ 2 ≤ K := by
        have : N ≤ max 6 (N + 4) := le_trans (by omega) (le_max_right _ _)
        exact Nat.pow_le_pow_left this 2
      exact_mod_cast le_trans h1 hKk
    have h40sq : (40 / ε) ^ 2 < (N : ℝ) ^ 2 := by nlinarith
    have heps2k : 1600 < ε ^ 2 * (k : ℝ) := by
      have h1 : (40 / ε) ^ 2 = 1600 / ε ^ 2 := by field_simp; norm_num
      rw [h1] at h40sq
      have h2 : 1600 / ε ^ 2 < (k : ℝ) := lt_of_lt_of_le h40sq hN2_le_k
      have h3 := (div_lt_iff₀ (show (0 : ℝ) < ε ^ 2 by positivity)).1 h2
      linarith
    have hsq_lt : (4 * ((dM (k - 1) : ℝ) + 1)) ^ 2 < (ε * (k : ℝ)) ^ 2 := by
      have hM0 : (0 : ℝ) ≤ (dM (k - 1) : ℝ) := Nat.cast_nonneg _
      have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      have h1 : ((dM (k - 1) : ℝ) + 1) ^ 2 ≤ 2 * (k : ℝ) + 2 := by
        nlinarith [sq_nonneg ((dM (k - 1) : ℝ) - 1)]
      have h2 : (4 * ((dM (k - 1) : ℝ) + 1)) ^ 2 ≤ 32 * (k : ℝ) + 32 := by nlinarith
      have h3 : 32 * (k : ℝ) + 32 < 1600 * (k : ℝ) := by nlinarith
      have h4 : 1600 * (k : ℝ) < (ε * (k : ℝ)) ^ 2 := by
        have heq : (ε * (k : ℝ)) ^ 2 = (ε ^ 2 * (k : ℝ)) * (k : ℝ) := by ring
        rw [heq]
        exact mul_lt_mul_of_pos_right heps2k hkR_pos
      linarith
    nlinarith [sq_nonneg (4 * ((dM (k - 1) : ℝ) + 1) - ε * (k : ℝ))]
  have hkt_lt : (k : ℝ) / (dT (k - 1) : ℝ) - 1 < ε / 2 := by
    have ht1_eq : (dT (k - 1) : ℝ) = (k : ℝ) - 1 - (dM (k - 1) : ℝ) := by
      unfold dT
      have h1 : dM (k - 1) ≤ k - 1 := Nat.sqrt_le_self (k - 1)
      rw [Nat.cast_sub h1, Nat.cast_sub (by omega), Nat.cast_one]
    have ht1_pos : (0 : ℝ) < (dT (k - 1) : ℝ) := by exact_mod_cast dT_pos (by omega)
    have hdiff : (k : ℝ) / (dT (k - 1) : ℝ) - 1 = ((dM (k - 1) : ℝ) + 1) / (dT (k - 1) : ℝ) := by
      rw [div_sub_one (ne_of_gt ht1_pos), ht1_eq]
      ring
    rw [hdiff, div_lt_iff₀ ht1_pos]
    have ht1_ge : (k : ℝ) / 2 ≤ (dT (k - 1) : ℝ) := by linarith
    nlinarith
  exact ⟨by linarith, by linarith⟩

theorem erdos_785.variants.danzer :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧ IsExactAdditiveComplement A B :=
  ⟨danzerA, danzerB, danzerA_infinite, danzerB_infinite,
    zero_not_mem_danzerA, zero_not_mem_danzerB,
    danzer_isAdditiveComplement, danzer_tendsto⟩

/-!
## Part 2: Chen–Fang (2011) Sharp `3/2` Construction

Let `cfEncode : ℕ → ℕ` expand a natural number from base `2` into base `4` (keeping only even bits),
and define:
- `cfA = Set.range (fun n => cfEncode n + 1)`
- `cfB = Set.range (fun n => 2 * cfEncode n + 1)`

Then:
1. Every `n ≥ 2` belongs to `cfA + cfB` by splitting the binary expansion of `n - 2` into even/odd bits.
2. For all `n`, `n ^ 2 + 2 * n ≤ 3 * cfEncode n` (an immediate binary induction), which gives
   `2 * counting cfA x * counting cfB x ≤ 3 * x` for EVERY `x ≥ 1`.
3. Along `x_m = 4 ^ m + cfEncode (2 ^ m - 1) + 1`, we have
   `counting cfA x_m * counting cfB x_m / x_m = 6 * 4 ^ m / (4 * 4 ^ m + 2) → 3 / 2`,
   hence `limsup = 3 / 2`.
4. Along `x_m = 4 ^ m - 1` (`m ≥ 1`), `counting cfA x_m = counting cfB x_m = 2 ^ m`,
   so `counting cfA x_m * counting cfB x_m - x_m = 1` infinitely often.
-/

private def cfEncode (n : ℕ) : ℕ :=
  if n = 0 then 0 else 4 * cfEncode (n / 2) + n % 2

private lemma cfEncode_zero : cfEncode 0 = 0 := by simp [cfEncode]

private lemma cfEncode_eq {n : ℕ} (hn : n ≠ 0) :
    cfEncode n = 4 * cfEncode (n / 2) + n % 2 := by
  rw [cfEncode]
  simp only [hn, ↓reduceIte]

private lemma cfEncode_two_mul_add (q r : ℕ) (hr : r < 2) :
    cfEncode (2 * q + r) = 4 * cfEncode q + r := by
  by_cases h0 : 2 * q + r = 0
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp [cfEncode_zero]
  · rw [cfEncode_eq h0]
    have hdiv : (2 * q + r) / 2 = q := by omega
    have hmod : (2 * q + r) % 2 = r := by omega
    rw [hdiv, hmod]

private lemma cfEncode_strictMono : StrictMono cfEncode := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    by_cases hdiv : a / 2 < b / 2
    · have hlt : cfEncode (a / 2) < cfEncode (b / 2) := ih (b / 2) (by omega) hdiv
      have ha : cfEncode a = 4 * cfEncode (a / 2) + a % 2 := by
        by_cases ha0 : a = 0
        · subst ha0; simp [cfEncode_zero]
        · exact cfEncode_eq ha0
      have hb : cfEncode b = 4 * cfEncode (b / 2) + b % 2 := cfEncode_eq (by omega)
      have hmod : a % 2 < 2 := Nat.mod_lt a (by norm_num)
      omega
    · have hdeq : a / 2 = b / 2 := by omega
      have hmod_lt : a % 2 < b % 2 := by omega
      have ha : cfEncode a = 4 * cfEncode (a / 2) + a % 2 := by
        by_cases ha0 : a = 0
        · subst ha0; simp [cfEncode_zero]
        · exact cfEncode_eq ha0
      have hb : cfEncode b = 4 * cfEncode (b / 2) + b % 2 := cfEncode_eq (by omega)
      rw [ha, hb, hdeq]
      omega

private lemma cfEncode_ge_self (n : ℕ) : n ≤ cfEncode n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [cfEncode_zero]
    · rw [cfEncode_eq h0]
      have := ih (n / 2) (by omega)
      omega

private lemma cfEncode_pow_two (m : ℕ) : cfEncode (2 ^ m) = 4 ^ m := by
  induction m with
  | zero =>
    change cfEncode (2 * 0 + 1) = 1
    rw [cfEncode_two_mul_add 0 1 (by norm_num), cfEncode_zero]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m + 0 := by ring
    rw [h1, cfEncode_two_mul_add _ 0 (by norm_num), ih]
    ring

private lemma cfEncode_add_pow_two {m r : ℕ} (hr : r < 2 ^ m) :
    cfEncode (2 ^ m + r) = 4 ^ m + cfEncode r := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simpa [cfEncode_zero] using cfEncode_pow_two 0
  | succ m ih =>
    have hq : r / 2 < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hmod : r % 2 < 2 := Nat.mod_lt r (by norm_num)
    have h1 : 2 ^ (m + 1) + r = 2 * (2 ^ m + r / 2) + r % 2 := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have h2 : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
    rw [h1, cfEncode_two_mul_add _ _ hmod, ih hq]
    conv_rhs => rw [h2, cfEncode_two_mul_add _ _ hmod]
    ring

private lemma three_mul_cfEncode_ge (n : ℕ) : n ^ 2 + 2 * n ≤ 3 * cfEncode n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [cfEncode_zero]
    · rw [cfEncode_eq h0]
      have hq := ih (n / 2) (by omega)
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      rcases hmod with hr | hr
      · rw [hr] at hdiv ⊢
        nlinarith
      · rw [hr] at hdiv ⊢
        nlinarith

private lemma three_mul_cfEncode_pred_pow_two (m : ℕ) :
    3 * cfEncode (2 ^ m - 1) = 4 ^ m - 1 := by
  induction m with
  | zero => simp [cfEncode_zero]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    rw [h1, cfEncode_two_mul_add _ 1 (by norm_num)]
    have hpos4 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
    omega

private lemma exists_cf_decomp (n : ℕ) : ∃ u v, n = cfEncode u + 2 * cfEncode v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · exact ⟨0, 0, by simp [h0, cfEncode_zero]⟩
    · obtain ⟨u', v', hq⟩ := ih (n / 4) (by omega)
      set r := n % 4
      set r0 := r % 2
      set r1 := r / 2
      refine ⟨2 * u' + r0, 2 * v' + r1, ?_⟩
      have hr0 : r0 < 2 := Nat.mod_lt r (by norm_num)
      have hr1 : r1 < 2 := by omega
      rw [cfEncode_two_mul_add _ _ hr0, cfEncode_two_mul_add _ _ hr1]
      omega

private def cfA : Set ℕ := Set.range (fun n => cfEncode n + 1)

private def cfB : Set ℕ := Set.range (fun n => 2 * cfEncode n + 1)

private def cfCount (z : ℕ) : ℕ :=
  ((Finset.range (z + 1)).filter (fun n => cfEncode n ≤ z)).card

private lemma cfCount_spec (z : ℕ) :
    (Finset.range (z + 1)).filter (fun n => cfEncode n ≤ z) = Finset.range (cfCount z) := by
  set S := (Finset.range (z + 1)).filter (fun n => cfEncode n ≤ z)
  have hdown : ∀ {a b}, b ∈ S → a < b → a ∈ S := by
    intro a b hb hab
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨by omega, le_of_lt (lt_of_lt_of_le (cfEncode_strictMono hab) hb.2)⟩
  have hsub : S ⊆ Finset.range S.card := by
    intro b hb
    rw [Finset.mem_range]
    have hlt : Finset.range (b + 1) ⊆ S := by
      intro a ha
      rw [Finset.mem_range] at ha
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 ha) with rfl | hlt
      · exact hb
      · exact hdown hb hlt
    have hcard := Finset.card_le_card hlt
    rw [Finset.card_range] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range]; exact le_rfl)

private lemma cfEncode_le_iff_lt_cfCount (z n : ℕ) : cfEncode n ≤ z ↔ n < cfCount z := by
  have hmem : n ∈ (Finset.range (z + 1)).filter (fun k => cfEncode k ≤ z) ↔ n < cfCount z := by
    rw [cfCount_spec z, Finset.mem_range]
  rw [← hmem, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨Nat.lt_succ_of_le (le_trans (cfEncode_ge_self n) h), h⟩, fun h => h.2⟩

private lemma cfCount_pos (z : ℕ) : 1 ≤ cfCount z := by
  have : 0 < cfCount z := (cfEncode_le_iff_lt_cfCount z 0).1 (by simp [cfEncode_zero])
  omega

private lemma cfCount_sq_le (z : ℕ) : (cfCount z) ^ 2 ≤ 3 * z + 1 := by
  have hpos : 1 ≤ cfCount z := cfCount_pos z
  have hle : cfEncode (cfCount z - 1) ≤ z := (cfEncode_le_iff_lt_cfCount z (cfCount z - 1)).2 (by omega)
  have h3 := three_mul_cfEncode_ge (cfCount z - 1)
  have hsq : (cfCount z - 1) ^ 2 + 2 * (cfCount z - 1) + 1 = (cfCount z) ^ 2 := by
    cases hc : cfCount z with
    | zero => omega
    | succ c => simp; ring
  omega

private lemma cfCount_le_pow_two {m z : ℕ} (hz : z < 4 ^ m) : cfCount z ≤ 2 ^ m := by
  by_contra hgt
  push Not at hgt
  have hle := (cfEncode_le_iff_lt_cfCount z (2 ^ m)).2 hgt
  rw [cfEncode_pow_two] at hle
  omega

private lemma cfCount_eq_pow_two {m z : ℕ} (hz1 : cfEncode (2 ^ m - 1) ≤ z) (hz2 : z < 4 ^ m) :
    cfCount z = 2 ^ m := by
  apply le_antisymm (cfCount_le_pow_two hz2)
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hlt := (cfEncode_le_iff_lt_cfCount z (2 ^ m - 1)).1 hz1
  omega

private lemma cfCount_add_pow_four {m y : ℕ} (hy : y < 4 ^ m) :
    cfCount (4 ^ m + y) = 2 ^ m + cfCount y := by
  have hlt1 : cfCount y ≤ 2 ^ m := cfCount_le_pow_two hy
  have hpos : 1 ≤ cfCount y := cfCount_pos y
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hle := (cfEncode_le_iff_lt_cfCount (4 ^ m + y) (2 ^ m + cfCount y)).2 hgt
    by_cases hcy : cfCount y < 2 ^ m
    · rw [cfEncode_add_pow_two hcy] at hle
      have hbad : cfEncode (cfCount y) ≤ y := by omega
      have := (cfEncode_le_iff_lt_cfCount y (cfCount y)).1 hbad
      omega
    · have hceq : cfCount y = 2 ^ m := by omega
      have h2m : 2 ^ m + cfCount y = 2 ^ (m + 1) := by rw [hceq]; ring
      rw [h2m, cfEncode_pow_two] at hle
      have : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
      omega
  · have hlt : cfCount y - 1 < 2 ^ m := by omega
    have hle_y : cfEncode (cfCount y - 1) ≤ y :=
      (cfEncode_le_iff_lt_cfCount y (cfCount y - 1)).2 (by omega)
    have hle_sum : cfEncode (2 ^ m + (cfCount y - 1)) ≤ 4 ^ m + y := by
      rw [cfEncode_add_pow_two hlt]
      omega
    have hlt_c := (cfEncode_le_iff_lt_cfCount (4 ^ m + y) (2 ^ m + (cfCount y - 1))).1 hle_sum
    omega

private lemma counting_cfA (z : ℕ) : counting cfA (z + 1) = cfCount z := by
  unfold counting cfA cfCount
  have heq : Set.range (fun n => cfEncode n + 1) ∩ Set.Icc 1 (z + 1) =
      ↑(((Finset.range (z + 1)).filter (fun n => cfEncode n ≤ z)).image (fun n => cfEncode n + 1)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Icc, Finset.mem_coe,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨n, rfl⟩, _, hle⟩
      refine ⟨n, ⟨?_, by omega⟩, rfl⟩
      have := cfEncode_ge_self n
      omega
    · rintro ⟨n, ⟨_, hle⟩, rfl⟩
      exact ⟨⟨n, rfl⟩, by omega, by omega⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective]
  intro a b h
  dsimp only at h
  exact cfEncode_strictMono.injective (by omega)

private lemma counting_cfB (z : ℕ) : counting cfB (z + 1) = cfCount (z / 2) := by
  unfold counting cfB cfCount
  have heq : Set.range (fun n => 2 * cfEncode n + 1) ∩ Set.Icc 1 (z + 1) =
      ↑(((Finset.range (z / 2 + 1)).filter (fun n => cfEncode n ≤ z / 2)).image (fun n => 2 * cfEncode n + 1)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Icc, Finset.mem_coe,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨n, rfl⟩, _, hle⟩
      refine ⟨n, ⟨?_, by omega⟩, rfl⟩
      have := cfEncode_ge_self n
      omega
    · rintro ⟨n, ⟨_, hle⟩, rfl⟩
      exact ⟨⟨n, rfl⟩, by omega, by omega⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective]
  intro a b h
  dsimp only at h
  exact cfEncode_strictMono.injective (by omega)

private lemma exists_pow_four_interval {z : ℕ} (hz : 1 ≤ z) :
    ∃ m, 4 ^ m ≤ z ∧ z < 4 ^ (m + 1) := by
  have hex : ∃ m, z < 4 ^ m := ⟨z, Nat.lt_pow_self (by norm_num)⟩
  let k := Nat.find hex
  have hk_lt : z < 4 ^ k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this] at hk_lt
    omega
  refine ⟨k - 1, ?_, ?_⟩
  · have hprev := Nat.find_min hex (show k - 1 < k by omega)
    push Not at hprev
    exact hprev
  · have : k - 1 + 1 = k := by omega
    rwa [this]

private lemma cf_two_mul_le_three_mul (x : ℕ) (hx : 1 ≤ x) :
    2 * (counting cfA x * counting cfB x) ≤ 3 * x := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  rw [counting_cfA, counting_cfB]
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : cfCount 0 = 1 := by
      have h1 : cfEncode (2 ^ 0 - 1) ≤ 0 := by simp [cfEncode_zero]
      exact cfCount_eq_pow_two (m := 0) h1 (by norm_num)
    rw [h0]
    norm_num
  · obtain ⟨m, hm1, hm2⟩ := exists_pow_four_interval (show 1 ≤ z by omega)
    by_cases hhalf : z < 2 * 4 ^ m
    · set y := z - 4 ^ m
      have hy : y < 4 ^ m := by omega
      have hzy : z = 4 ^ m + y := by omega
      have hA : cfCount z = 2 ^ m + cfCount y := by rw [hzy]; exact cfCount_add_pow_four hy
      have hB : cfCount (z / 2) ≤ 2 ^ m := cfCount_le_pow_two (by omega)
      have hsq : (cfCount y) ^ 2 ≤ 3 * y + 1 := cfCount_sq_le y
      have h4eq : (2 ^ m : ℤ) ^ 2 = (4 ^ m : ℤ) := by
        have : (2 ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact_mod_cast this
      have hstep : 2 * ((2 ^ m + cfCount y) * 2 ^ m) ≤ 3 * (4 ^ m + y + 1) := by
        zify
        nlinarith [sq_nonneg ((2 ^ m : ℤ) - (cfCount y : ℤ)), h4eq]
      calc 2 * (cfCount z * cfCount (z / 2))
          ≤ 2 * ((2 ^ m + cfCount y) * 2 ^ m) := by
            rw [hA]
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hB)
        _ ≤ 3 * (z + 1) := by omega
    · push Not at hhalf
      have hA : cfCount z ≤ 2 ^ (m + 1) := cfCount_le_pow_two hm2
      have hz2_lo : 4 ^ m ≤ z / 2 := by omega
      have hz2_hi : z / 2 < 2 * 4 ^ m := by
        have : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
        omega
      set y := z / 2 - 4 ^ m
      have hy : y < 4 ^ m := by omega
      have hz2_eq : z / 2 = 4 ^ m + y := by omega
      have hB : cfCount (z / 2) = 2 ^ m + cfCount y := by rw [hz2_eq]; exact cfCount_add_pow_four hy
      have hsq : (cfCount y) ^ 2 ≤ 3 * y + 1 := cfCount_sq_le y
      have h4eq : (2 ^ m : ℤ) ^ 2 = (4 ^ m : ℤ) := by
        have : (2 ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact_mod_cast this
      have h2succ : (2 ^ (m + 1) : ℤ) = 2 * (2 ^ m : ℤ) := by ring
      have hstep : 2 * (2 ^ (m + 1) * (2 ^ m + cfCount y)) ≤ 3 * (2 * (4 ^ m + y) + 1) := by
        zify
        nlinarith [sq_nonneg ((2 ^ m : ℤ) - (cfCount y : ℤ)), h4eq, h2succ]
      calc 2 * (cfCount z * cfCount (z / 2))
          ≤ 2 * (2 ^ (m + 1) * (2 ^ m + cfCount y)) := by
            rw [hB]
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hA)
        _ ≤ 3 * (z + 1) := by omega

private lemma cf_ratio_le (x : ℕ) (hx : 1 ≤ x) :
    (counting cfA x * counting cfB x : ℝ) / (x : ℝ) ≤ (3 / 2 : ℝ) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have h := cf_two_mul_le_three_mul x hx
  have hR : 2 * ((counting cfA x : ℝ) * (counting cfB x : ℝ)) ≤ 3 * (x : ℝ) := by exact_mod_cast h
  rw [div_le_iff₀ hxpos]
  linarith

private lemma cf_peak_eval {m : ℕ} (hm : 1 ≤ m) :
    let x := 4 ^ m + cfEncode (2 ^ m - 1) + 1
    counting cfA x = 2 ^ (m + 1) ∧ counting cfB x = 2 ^ m ∧ 3 * x = 4 * 4 ^ m + 2 := by
  set y := cfEncode (2 ^ m - 1)
  set z := 4 ^ m + y
  have hy3 : 3 * y = 4 ^ m - 1 := three_mul_cfEncode_pred_pow_two m
  have h4pos : 4 ≤ 4 ^ m := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hy_lt : y < 4 ^ m := by omega
  have hcy : cfCount y = 2 ^ m := cfCount_eq_pow_two le_rfl hy_lt
  have hcz : cfCount z = 2 ^ (m + 1) := by
    rw [cfCount_add_pow_four hy_lt, hcy]
    ring
  have hz2_hi : z / 2 < 4 ^ m := by omega
  have hz2_lo : y ≤ z / 2 := by omega
  have hcz2 : cfCount (z / 2) = 2 ^ m := cfCount_eq_pow_two hz2_lo hz2_hi
  refine ⟨?_, ?_, ?_⟩
  · simpa [z, y] using (counting_cfA z).trans hcz
  · simpa [z, y] using (counting_cfB z).trans hcz2
  · omega

private lemma cf_diff_one_eval {m : ℕ} (hm : 1 ≤ m) :
    (counting cfA (4 ^ m - 1) * counting cfB (4 ^ m - 1) : ℝ) - ((4 ^ m - 1 : ℕ) : ℝ) = 1 := by
  have h4ge : 4 ≤ 4 ^ m := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  set z := 4 ^ m - 2
  have hxeq : 4 ^ m - 1 = z + 1 := by omega
  have hy3 : 3 * cfEncode (2 ^ m - 1) = 4 ^ m - 1 := three_mul_cfEncode_pred_pow_two m
  have hz1 : cfEncode (2 ^ m - 1) ≤ z := by omega
  have hz2 : z < 4 ^ m := by omega
  have hcz : cfCount z = 2 ^ m := cfCount_eq_pow_two hz1 hz2
  have hz2_1 : cfEncode (2 ^ m - 1) ≤ z / 2 := by omega
  have hz2_2 : z / 2 < 4 ^ m := by omega
  have hcz2 : cfCount (z / 2) = 2 ^ m := cfCount_eq_pow_two hz2_1 hz2_2
  rw [hxeq, counting_cfA, counting_cfB, hcz, hcz2]
  have hmul : 2 ^ m * 2 ^ m = 4 ^ m := by
    rw [← mul_pow]; norm_num
  have hcast1 : ((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) = ((4 ^ m : ℕ) : ℝ) := by
    exact_mod_cast hmul
  have hcast2 : ((z + 1 : ℕ) : ℝ) = ((4 ^ m : ℕ) : ℝ) - 1 := by
    have : z + 1 = 4 ^ m - 1 := by omega
    rw [this, Nat.cast_sub (by omega)]
    norm_num
  linarith

theorem erdos_785.variants.chen_fang_sharp :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧ IsAdditiveComplement A B ∧
      limsup (fun x : ℕ => ((counting A x * counting B x : ℝ) / (x : ℝ) : EReal)) atTop
          = ((3 / 2 : ℝ) : EReal) ∧
      ∃ᶠ x : ℕ in atTop, (counting A x * counting B x : ℝ) - (x : ℝ) = 1 := by
  refine ⟨cfA, cfB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.infinite_range_of_injective fun a b h => cfEncode_strictMono.injective (by omega)
  · refine Set.infinite_range_of_injective fun a b h => cfEncode_strictMono.injective (by omega)
  · rintro ⟨n, hn⟩; dsimp only at hn; omega
  · rintro ⟨n, hn⟩; dsimp only at hn; omega
  · rw [IsAdditiveComplement, Filter.eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    obtain ⟨u, v, huv⟩ := exists_cf_decomp (n - 2)
    refine ⟨cfEncode u + 1, ⟨u, rfl⟩, 2 * cfEncode v + 1, ⟨v, rfl⟩, ?_⟩
    change (cfEncode u + 1) + (2 * cfEncode v + 1) = n
    omega
  · set f : ℕ → EReal := fun x => ((counting cfA x * counting cfB x : ℝ) / (x : ℝ) : EReal)
    apply le_antisymm
    · refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      rw [Filter.eventually_atTop]
      refine ⟨1, fun x hx => EReal.coe_le_coe_iff.2 (cf_ratio_le x hx)⟩
    · by_contra hlt
      push Not at hlt
      have hnot_top : limsup f atTop < ⊤ := lt_trans hlt (EReal.coe_lt_top _)
      have hreal : ∃ q : ℝ, limsup f atTop < (q : EReal) ∧ q < 3 / 2 := by
        by_cases hbot : limsup f atTop = ⊥
        · exact ⟨0, by rw [hbot]; exact EReal.bot_lt_coe 0, by norm_num⟩
        · have hne_top : limsup f atTop ≠ ⊤ := ne_of_lt hnot_top
          set L : ℝ := (limsup f atTop).toReal
          have hLeq : (L : EReal) = limsup f atTop := EReal.coe_toReal hne_top hbot
          have hLlt : L < 3 / 2 := by
            rw [← hLeq] at hlt
            exact EReal.coe_lt_coe_iff.1 hlt
          refine ⟨(L + 3 / 2) / 2, ?_, by linarith⟩
          rw [← hLeq]
          exact EReal.coe_lt_coe_iff.2 (by linarith)
      obtain ⟨q, hq1, hq2⟩ := hreal
      have hle : (q : EReal) ≤ limsup f atTop := by
        refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨M, hM⟩ := exists_nat_gt (2 * q / (3 - 2 * q))
        set m := max (max 1 N) M
        have hm1 : 1 ≤ m := le_trans (le_max_left 1 N) (le_max_left _ _)
        set x := 4 ^ m + cfEncode (2 ^ m - 1) + 1
        refine ⟨x, ?_, ?_⟩
        · have hNm : N ≤ m := le_trans (le_max_right 1 N) (le_max_left _ _)
          have hm4 : m ≤ 4 ^ m := le_of_lt (Nat.lt_pow_self (by norm_num))
          omega
        · obtain ⟨hA, hB, h3x⟩ := cf_peak_eval hm1
          have hprod : counting cfA x * counting cfB x = 2 * 4 ^ m := by
            rw [hA, hB]
            have h1 : 2 ^ (m + 1) * 2 ^ m = 2 * (2 ^ m * 2 ^ m) := by ring
            have h2 : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
            omega
          have hq_le : q ≤ (counting cfA x * counting cfB x : ℝ) / (x : ℝ) := by
            have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
            rw [le_div_iff₀ hxpos]
            have h3xR : 3 * (x : ℝ) = 4 * (4 ^ m : ℝ) + 2 := by exact_mod_cast h3x
            have hprodR : (counting cfA x : ℝ) * (counting cfB x : ℝ) = 2 * (4 ^ m : ℝ) := by
              exact_mod_cast hprod
            have h4m_gt : (M : ℝ) ≤ (4 ^ m : ℝ) := by
              have hMm : M ≤ m := le_max_right _ _
              have hm4 : m ≤ 4 ^ m := le_of_lt (Nat.lt_pow_self (by norm_num))
              exact_mod_cast le_trans hMm hm4
            have hdiff_pos : 0 < 3 - 2 * q := by linarith
            have hMq : 2 * q < (3 - 2 * q) * (4 ^ m : ℝ) := by
              have h1 := (div_lt_iff₀ hdiff_pos).1 hM
              nlinarith
            nlinarith
          exact EReal.coe_le_coe_iff.2 hq_le
      exact not_lt_of_ge hle hq1
  · rw [Filter.frequently_atTop]
    intro N
    set m := N + 1
    refine ⟨4 ^ m - 1, ?_, cf_diff_one_eval (by omega)⟩
    have hlt : m < 4 ^ m := Nat.lt_pow_self (by norm_num)
    omega

end Erdos785
