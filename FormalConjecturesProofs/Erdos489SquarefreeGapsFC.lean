module

public import Mathlib

/-!
# Erdős Problems 489 (squarefree variant) and 145 (`0 ≤ α ≤ 2`): Moments of squarefree gaps

Clean-room proofs of:
* `Erdos489.erdos_489.variants.squarefree` from `google-deepmind/formal-conjectures` @ `5df6107b`
  (`FormalConjectures/ErdosProblems/489.lean`), and
* `Erdos145.erdos_145.variants.le_two` from `google-deepmind/formal-conjectures` @ `5df6107b`
  (`FormalConjectures/ErdosProblems/145.lean`):

> For every `α ∈ [0, 2]`, the normalized moment `(1 / x) ∑_{s_n ≤ x} (s_{n+1} - s_n)^α`
> converges as `x → ∞`, where `s_0 < s_1 < ...` enumerates the squarefree positive integers
> (Erdős 1951).

## Proof Overview (100% elementary, Mathlib-only)

1. **Exact summation-by-parts decomposition**: Using telescoping weights
   `w_α(0) = 1`, `w_α(k) = (k + 1)^α - k^α` (`k ≥ 1`), for every `K ≥ 1`, `x : ℕ`, and `α ∈ [0, 2]`,
   `∑_{i < C(x)} (b_{i+1} - b_i)^α = ∑_{k < K} w_α(k) N_k(x) + R^α_K(x)`,
   where `N_k(x)` counts `n < x` with `n` squarefree and `n + 1, ..., n + k` non-squarefree, and
   `0 ≤ R^α_K(x) ≤ ∑_{i < C(x), b_{i+1} - b_i > K} (b_{i+1} - b_i)²`.
2. **Density of each gap pattern `S_k`**: Truncating primes at `y` produces a periodic set
   modulo `Q_y = ∏_{p ≤ y} p²` whose symmetric difference with `S_k` on `[0, x)` has size at most
   `(k + 1)(x + k) / y`. Letting `x → ∞` then `y → ∞` shows `N_k(x) / x` is Cauchy and converges.
3. **Maximal squarefree gap `O(x^{1/3})`**: For `z³ ≤ m < (z + 1)³` with `z ≥ 30` and `H = 10(z + 1)`,
   primes `p ≤ z` cover at most `(3/5) H + z < 7(z + 1)` elements of `(m, m + H]`, while for
   primes `p > z` the cofactor map `n ↦ n / p²` is injective on `(m, m + H]` (since `H² ≤ 4m`)
   with values `< 2(z + 1)`. Hence `(m, m + H]` must contain a squarefree integer.
4. **Uniform `L²` tail bound `tailSq K x / x ≤ o_K(1) + o_x(1)`**: For large `x` with
   `Z³ ≤ x < (Z + 1)³`, every interior gap `I_i = (b_i, b_{i+1})` of length `L_i ≥ K ≥ 64` has at
   least `L_i / 5` elements hit by pairwise distinct primes `p > L_i / 5`. Splitting at `Z`:
   - *Type 2* (`≥ L_i / 10` primes `> Z`): total contribution `≤ 1440 x / log Z` via
     `∑_{p > Z} 1/p² ≤ 6 / (Z log Z)` (dyadic sum from Mathlib's `Chebyshev.theta_le_log4_mul_x`).
   - *Type 1* (`≥ L_i / 10` primes in `(L_i / 5, Z]`): dyadic blocks `H = 2^m ≤ L_i < 2H` with
     pair counting on `(n₁, n₂) ∈ I_i²` (`p₁² ∣ n₁`, `p₂² ∣ n₁ + d`) give total contribution
     `≤ 640000 x / K + 1920000 x / (log Z)²` via `Chebyshev.pi_le_log4_mul_div`.
5. **Cauchy criterion & real-parameter transfer**: Combining (1), (2), and (4) shows the discrete
   normalized `α`-moment is Cauchy in `ℝ` for every `α ∈ [0, 2]`, proving both
   `Erdos489.erdos_489.variants.squarefree` (`α = 2`) and `Erdos145.erdos_145.variants.le_two`
   (after passing from `N = ⌊x⌋₊ + 1` to `x : ℝ` via `(⌊x⌋₊ + 1) / x → 1`).
-/

@[expose] public section

namespace Erdos489

open Filter
open scoped Topology

/-- The set of positive integers not divisible by any element of `A`. -/
def sievedSet (A : Set ℕ) : Set ℕ := {n : ℕ | 0 < n ∧ ∀ a ∈ A, ¬(a ∣ n)}

/-- The squared-gap sum `∑_{b_i < x} (b_{i+1} - b_i)²`, where `b_i` enumerates the positive
integers not divisible by any element of `A`. -/
noncomputable def GapSumSq (A : Set ℕ) (x : ℕ) : ℝ :=
  open scoped Classical in
  letI B := sievedSet A
  let b := Nat.nth (· ∈ B)
  ∑ i < Nat.count (· ∈ B) x, ((b (i + 1) : ℝ) - b i) ^ 2

end Erdos489

namespace Erdos489SquarefreeAux

open Filter Finset
open scoped Topology

/-! ### Section 1: Elementary Reciprocal-Square, Modular Cardinality, and Chebyshev Bounds -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg (fun x _ => hf x)
      linarith
    linarith

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simpa using (Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ)))

private lemma sum_inv_sq_Icc_le_sub (a m : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Icc (a + 1) m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) - 1 / ((max a m : ℕ) : ℝ) := by
  induction m with
  | zero =>
    have h1 : Icc (a + 1) 0 = ∅ := by simp
    rw [h1, sum_empty, max_eq_left (Nat.zero_le a), sub_self]
  | succ m ih =>
    by_cases hma : m < a
    · have h1 : Icc (a + 1) (m + 1) = ∅ := by
        rw [Finset.Icc_eq_empty_iff]
        omega
      rw [h1, sum_empty, max_eq_left (by omega : m + 1 ≤ a), sub_self]
    · push Not at hma
      have hIcc : Icc (a + 1) (m + 1) = insert (m + 1) (Icc (a + 1) m) := by
        ext k
        simp only [mem_Icc, mem_insert]
        omega
      have hnotmem : m + 1 ∉ Icc (a + 1) m := by
        simp only [mem_Icc]
        omega
      rw [hIcc, sum_insert hnotmem]
      rw [max_eq_right hma] at ih
      rw [max_eq_right (by omega : a ≤ m + 1)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have hsub : (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
            1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        rw [hsub]
        apply one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hm1_pos.le
      linarith

private lemma sum_inv_sq_Icc_le (a m : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Icc (a + 1) m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  have h := sum_inv_sq_Icc_le_sub a m ha
  have hnn : (0 : ℝ) ≤ 1 / ((max a m : ℕ) : ℝ) := by positivity
  linarith

private lemma sum_primesLE_inv_sq_le_three_fifths (m : ℕ) :
    ∑ p ∈ Nat.primesLE m, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / 5 := by
  let small : Finset ℕ := {2, 3, 5}
  rw [← sum_filter_add_sum_filter_not (Nat.primesLE m) (· ∈ small)]
  have h1 : ∑ p ∈ (Nat.primesLE m).filter (· ∈ small), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ p ∈ small, (1 : ℝ) / (p : ℝ) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro p _ _
      positivity
  have h1_val : ∑ p ∈ small, (1 : ℝ) / (p : ℝ) ^ 2 = 1 / 4 + 1 / 9 + 1 / 25 := by
    simp [small]
    norm_num
  have h2 : ∑ p ∈ (Nat.primesLE m).filter (· ∉ small), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ k ∈ Icc 7 m, (1 : ℝ) / (k : ℝ) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [mem_filter] at hp
      rw [Nat.mem_primesLE] at hp
      rw [mem_Icc]
      refine ⟨?_, hp.1.1⟩
      have hpr := hp.1.2
      have hge2 : 2 ≤ p := hpr.two_le
      have hns : p ∉ ({2, 3, 5} : Finset ℕ) := hp.2
      simp only [mem_insert, mem_singleton, not_or] at hns
      by_contra hlt
      have hle6 : p ≤ 6 := by omega
      interval_cases p
      · exact hns.1 rfl
      · exact hns.2.1 rfl
      · exact absurd hpr (by decide)
      · exact hns.2.2 rfl
      · exact absurd hpr (by decide)
    · intro k _ _
      positivity
  have h2_bound : ∑ k ∈ Icc 7 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 6 :=
    sum_inv_sq_Icc_le 6 m (by norm_num)
  linarith

private lemma primeCounting_le_five_div_log {Z : ℕ} (hZ : 2 ≤ Z) :
    (Nat.primeCounting Z : ℝ) ≤ 5 * (Z : ℝ) / Real.log (Z : ℝ) := by
  have hZ1 : (1 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 1 < Z by omega)
  have hZpos : (0 : ℝ) < (Z : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (Z : ℝ) := Real.log_pos hZ1
  have hpi := Chebyshev.pi_le_log4_mul_div hZ1
  rw [Nat.floor_natCast] at hpi
  have hlog_sqrt : Real.log (√(Z : ℝ)) = Real.log (Z : ℝ) / 2 := Real.log_sqrt hZpos.le
  have hlog4 : Real.log (4 : ℝ) ≤ 3 / 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have h2 := Real.log_two_lt_d9
    push_cast
    linarith
  have hterm1 : Real.log 4 * (Z : ℝ) / Real.log (√(Z : ℝ)) ≤ 3 * (Z : ℝ) / Real.log (Z : ℝ) := by
    rw [hlog_sqrt, div_div_eq_mul_div, mul_comm (Real.log 4 * (Z : ℝ)) 2]
    apply div_le_div_of_nonneg_right _ hlog_pos.le
    nlinarith
  have hterm2 : √(Z : ℝ) ≤ 2 * (Z : ℝ) / Real.log (Z : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hls : Real.log (√(Z : ℝ)) ≤ √(Z : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hZpos)
      linarith
    have hsq : √(Z : ℝ) * √(Z : ℝ) = (Z : ℝ) := Real.mul_self_sqrt hZpos.le
    have hlz : Real.log (Z : ℝ) = 2 * Real.log (√(Z : ℝ)) := by linarith [hlog_sqrt]
    rw [hlz]
    nlinarith [Real.sqrt_nonneg (Z : ℝ)]
  have hadd : 3 * (Z : ℝ) / Real.log (Z : ℝ) + 2 * (Z : ℝ) / Real.log (Z : ℝ) =
      5 * (Z : ℝ) / Real.log (Z : ℝ) := by ring
  linarith

private lemma geom_sum_half_le_two (n : ℕ) :
    ∑ j ∈ range n, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  have h := geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1) n
  rw [h]
  have hpow : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
  have hsimp : (((1 : ℝ) / 2) ^ n - 1) / (1 / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ n := by ring
  linarith

private lemma sum_primes_gt_inv_sq_le {Z : ℕ} (hZ : 2 ≤ Z) (N : ℕ) :
    ∑ p ∈ (Nat.primesLE N).filter (Z < ·), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      6 / ((Z : ℝ) * Real.log (Z : ℝ)) := by
  have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hZ1 : (1 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 1 < Z by omega)
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos hZ1
  let B_j : ℕ → Finset ℕ := fun j => (Nat.primesLE (2 ^ (j + 1) * Z)).filter (2 ^ j * Z < ·)
  have hsub : (Nat.primesLE N).filter (Z < ·) ⊆ (range (N + 1)).biUnion B_j := by
    intro p hp
    rw [mem_filter, Nat.mem_primesLE] at hp
    rw [mem_biUnion]
    set q := (p - 1) / Z with hq_def
    have hq_pos : 1 ≤ q := by
      rw [hq_def]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < Z)).mpr (by omega)
    let j := Nat.log 2 q
    refine ⟨j, ?_, ?_⟩
    · rw [mem_range]
      have hj_le : j ≤ q := Nat.log_le_self 2 q
      have hq_le : q ≤ p - 1 := Nat.div_le_self (p - 1) Z
      omega
    · rw [mem_filter, Nat.mem_primesLE]
      have hlow : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hhigh : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
      have hmul_low : 2 ^ j * Z ≤ p - 1 := by
        calc 2 ^ j * Z ≤ q * Z := Nat.mul_le_mul_right Z hlow
          _ ≤ p - 1 := Nat.div_mul_le_self (p - 1) Z
      have hmul_high : p - 1 < 2 ^ (j + 1) * Z := by
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < Z)).mp hhigh
      exact ⟨⟨by omega, hp.1.2⟩, by omega⟩
  have hle1 : ∑ p ∈ (Nat.primesLE N).filter (Z < ·), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ j ∈ range (N + 1), ∑ p ∈ B_j j, (1 : ℝ) / (p : ℝ) ^ 2 := by
    calc ∑ p ∈ (Nat.primesLE N).filter (Z < ·), (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ (range (N + 1)).biUnion B_j, (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ j ∈ range (N + 1), ∑ p ∈ B_j j, (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_biUnion_le_of_nonneg (fun _ => by positivity)
  have hpiece : ∀ j ∈ range (N + 1),
      ∑ p ∈ B_j j, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        (2 * Real.log 4 / ((Z : ℝ) * Real.log (Z : ℝ))) * ((1 : ℝ) / 2) ^ j := by
    intro j _
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 * Real.log (Z : ℝ) := by positivity
    have hterm : ∀ p ∈ B_j j,
        (1 : ℝ) / (p : ℝ) ^ 2 ≤
          Real.log (p : ℝ) / (((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 * Real.log (Z : ℝ)) := by
      intro p hp
      rw [mem_filter, Nat.mem_primesLE] at hp
      have hp_gt : ((2 ^ j * Z : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp.2
      have hp_geZ : (Z : ℝ) ≤ (p : ℝ) := by
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have h2 : Z ≤ 2 ^ j * Z := Nat.le_mul_of_pos_left Z (by omega)
        exact_mod_cast (le_of_lt (lt_of_le_of_lt h2 hp.2))
      have hlog_le : Real.log (Z : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hZpos hp_geZ
      have hp_sq : ((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by
        have h' : (2 : ℝ) ^ j * (Z : ℝ) ≤ (p : ℝ) := by
          push_cast at hp_gt
          exact hp_gt.le
        nlinarith [mul_nonneg h2j_pos.le hZpos.le]
      have hstep1 : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hp_sq
      have hstep2 : (1 : ℝ) / ((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 ≤
          Real.log (p : ℝ) / (((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 * Real.log (Z : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith [sq_nonneg ((2 : ℝ) ^ j * (Z : ℝ))]
      exact hstep1.trans hstep2
    calc ∑ p ∈ B_j j, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ B_j j, Real.log (p : ℝ) / (((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 * Real.log (Z : ℝ)) :=
          sum_le_sum hterm
      _ = (∑ p ∈ B_j j, Real.log (p : ℝ)) / (((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 * Real.log (Z : ℝ)) := by
          rw [sum_div]
      _ ≤ (∑ p ∈ Nat.primesLE (2 ^ (j + 1) * Z), Real.log (p : ℝ)) /
            (((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 * Real.log (Z : ℝ)) := by
          apply div_le_div_of_nonneg_right _ hden_pos.le
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
      _ = Chebyshev.theta ((2 ^ (j + 1) * Z : ℕ) : ℝ) /
            (((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 * Real.log (Z : ℝ)) := by
          rw [Chebyshev.theta_eq_sum_primesLE_log]
      _ ≤ (Real.log 4 * ((2 ^ (j + 1) * Z : ℕ) : ℝ)) /
            (((2 : ℝ) ^ j * (Z : ℝ)) ^ 2 * Real.log (Z : ℝ)) := by
          apply div_le_div_of_nonneg_right
            (Chebyshev.theta_le_log4_mul_x (by positivity)) hden_pos.le
      _ = (2 * Real.log 4 / ((Z : ℝ) * Real.log (Z : ℝ))) * ((1 : ℝ) / 2) ^ j := by
          push_cast
          rw [pow_succ, one_div_pow]
          field_simp
  have hsum := sum_le_sum hpiece
  rw [← mul_sum] at hsum
  have hlog4_pos : 0 ≤ 2 * Real.log 4 / ((Z : ℝ) * Real.log (Z : ℝ)) := by
    have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hgeom := mul_le_mul_of_nonneg_left (geom_sum_half_le_two (N + 1)) hlog4_pos
  have hconst : 2 * Real.log 4 / ((Z : ℝ) * Real.log (Z : ℝ)) * 2 ≤
      6 / ((Z : ℝ) * Real.log (Z : ℝ)) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  exact hle1.trans (hsum.trans (hgeom.trans hconst))

/-- Master cardinality bound for a finite set of naturals in `[a, b]` whose pairwise differences
are all divisible by `d > 0`. -/
private lemma card_le_div_add_one_of_dvd_sub {S : Finset ℕ} {a b d : ℕ}
    (hS : ∀ n ∈ S, a ≤ n ∧ n ≤ b)
    (hdvd : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → d ∣ y - x) :
    S.card ≤ (b - a) / d + 1 := by
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm_mem : m ∈ S := min'_mem S hne
    have hm_ge : a ≤ m := (hS m hm_mem).1
    have hmaps : Set.MapsTo (fun y => (y - m) / d) (S : Set ℕ)
        (range ((b - a) / d + 1) : Set ℕ) := by
      intro y hy
      rw [mem_coe, mem_range]
      have hy_le : y ≤ b := (hS y hy).2
      have hsub : y - m ≤ b - a := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hsub)
    have hinj : Set.InjOn (fun y => (y - m) / d) (S : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hmx : m ≤ x := min'_le S x hx
      have hmy : m ≤ y := min'_le S y hy
      have hdx : d ∣ x - m := hdvd m hm_mem x hx hmx
      have hdy : d ∣ y - m := hdvd m hm_mem y hy hmy
      have heq : x - m = y - m := by
        calc x - m = d * ((x - m) / d) := (Nat.mul_div_cancel' hdx).symm
          _ = d * ((y - m) / d) := by rw [hxy]
          _ = y - m := Nat.mul_div_cancel' hdy
      omega
    calc S.card ≤ (range ((b - a) / d + 1)).card := card_le_card_of_injOn _ hmaps hinj
      _ = (b - a) / d + 1 := card_range _
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

private lemma card_multiples_Ioc_le (a L d : ℕ) :
    ((Ioc a (a + L)).filter (d ∣ ·)).card ≤ L / d + 1 := by
  have h := card_le_div_add_one_of_dvd_sub (S := (Ioc a (a + L)).filter (d ∣ ·))
    (a := a) (b := a + L) (d := d)
    (fun n hn => by
      rw [mem_filter, mem_Ioc] at hn
      exact ⟨le_of_lt hn.1.1, hn.1.2⟩)
    (fun x hx y hy _ => by
      rw [mem_filter] at hx hy
      exact Nat.dvd_sub hy.2 hx.2)
  simpa only [Nat.add_sub_cancel_left] using h

private lemma card_multiples_Ioo_zero_le (x d : ℕ) (hd : 0 < d) :
    ((Ioo 0 x).filter (d ∣ ·)).card ≤ x / d := by
  have hmaps : Set.MapsTo (fun n => n / d) (((Ioo 0 x).filter (d ∣ ·)) : Set ℕ)
      ((Icc 1 (x / d)) : Set ℕ) := by
    intro n hn
    rw [mem_coe, mem_filter, mem_Ioo] at hn
    rw [mem_coe, mem_Icc]
    have hq_pos : 1 ≤ n / d := by
      rcases hn.2 with ⟨k, rfl⟩
      have hk : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hn
        · omega
      rw [Nat.mul_div_cancel_left k hd]
      exact hk
    exact ⟨hq_pos, Nat.div_le_div_right (le_of_lt hn.1.2)⟩
  have hinj : Set.InjOn (fun n => n / d) (((Ioo 0 x).filter (d ∣ ·)) : Set ℕ) := by
    intro u hu v hv huv
    dsimp only at huv
    rw [mem_coe, mem_filter] at hu hv
    calc u = d * (u / d) := (Nat.mul_div_cancel' hu.2).symm
      _ = d * (v / d) := by rw [huv]
      _ = v := Nat.mul_div_cancel' hv.2
  calc ((Ioo 0 x).filter (d ∣ ·)).card
      ≤ (Icc 1 (x / d)).card := card_le_card_of_injOn _ hmaps hinj
    _ = x / d := by simp

/-! ### Section 2: Squarefree Enumeration and Exact Tail Decomposition -/

private def sqPrimes : Set ℕ := {n | ∃ p, Nat.Prime p ∧ n = p ^ 2}

private def B : Set ℕ := Erdos489.sievedSet sqPrimes

private lemma mem_B_iff_squarefree (n : ℕ) : n ∈ B ↔ Squarefree n := by
  constructor
  · rintro ⟨hn_pos, hndvd⟩
    intro k hk
    by_contra hnu
    have hk_ne_one : k ≠ 1 := by
      intro h1
      exact hnu (h1 ▸ isUnit_one)
    have hk_ne_zero : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_dvd_iff] at hk
      omega
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk_ne_one
    have hp2 : p ^ 2 ∣ n := by
      rw [sq]
      exact (mul_dvd_mul hpk hpk).trans hk
    exact hndvd (p ^ 2) ⟨p, hp, rfl⟩ hp2
  · intro hsf
    refine ⟨Nat.pos_of_ne_zero hsf.ne_zero, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ hpdvd
    rw [sq] at hpdvd
    exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hpdvd))

private lemma B_infinite : B.Infinite := by
  refine Nat.infinite_setOfPred_prime.mono ?_
  intro p hp
  rw [mem_B_iff_squarefree]
  exact hp.squarefree

private noncomputable def b : ℕ → ℕ := Nat.nth (· ∈ B)

private noncomputable def C (x : ℕ) : ℕ :=
  open scoped Classical in Nat.count (· ∈ B) x

private lemma b_mem (i : ℕ) : b i ∈ B :=
  Nat.nth_mem_of_infinite B_infinite i

private lemma b_pos (i : ℕ) : 0 < b i :=
  (b_mem i).1

private lemma b_strictMono : StrictMono b :=
  Nat.nth_strictMono B_infinite

private lemma b_lt_b_succ (i : ℕ) : b i < b (i + 1) :=
  b_strictMono (Nat.lt_succ_self i)

private lemma lt_C_iff_b_lt (i x : ℕ) : i < C x ↔ b i < x := by
  unfold C b
  open scoped Classical in
  exact @Nat.lt_nth_iff_count_lt (· ∈ B) _ B_infinite i x

private lemma C_b (i : ℕ) : C (b i) = i := by
  unfold C b
  open scoped Classical in
  exact @Nat.count_nth_of_infinite (· ∈ B) _ B_infinite i

private lemma b_C {n : ℕ} (hn : n ∈ B) : b (C n) = n := by
  unfold C b
  open scoped Classical in
  exact @Nat.nth_count (· ∈ B) _ n hn

private lemma not_mem_B_of_between {i n : ℕ} (h1 : b i < n) (h2 : n < b (i + 1)) : n ∉ B := by
  intro hn
  have hle := (Nat.nth_add_one_le_iff B_infinite hn).mpr h1
  exact absurd hle (not_le.mpr h2)

private lemma b_succ_le_of_mem_B {i n : ℕ} (hn : n ∈ B) (h1 : b i < n) : b (i + 1) ≤ n :=
  (Nat.nth_add_one_le_iff B_infinite hn).mpr h1

/-- `S_pat k` is the set of squarefree integers followed by at least `k` consecutive non-squarefree
integers. -/
private def S_pat (k : ℕ) : Set ℕ :=
  {n | n ∈ B ∧ ∀ j ∈ Icc 1 k, n + j ∉ B}

private noncomputable def N_pat (k x : ℕ) : ℕ :=
  open scoped Classical in ((range x).filter (· ∈ S_pat k)).card

private lemma card_gap_gt_eq_N_pat (k x : ℕ) :
    open scoped Classical in
    ((range (C x)).filter (fun i => k < b (i + 1) - b i)).card = N_pat k x := by
  classical
  unfold N_pat
  refine Finset.card_bij (fun i _ => b i) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter, mem_range] at hi ⊢
    refine ⟨(lt_C_iff_b_lt i x).mp hi.1, b_mem i, ?_⟩
    intro j hj
    rw [mem_Icc] at hj
    have hlt1 : b i < b i + j := by omega
    have hlt2 : b i + j < b (i + 1) := by
      have hbi : b i < b (i + 1) := b_lt_b_succ i
      omega
    exact not_mem_B_of_between hlt1 hlt2
  · intro i₁ _ i₂ _ h
    exact b_strictMono.injective h
  · intro n hn
    rw [mem_filter, mem_range] at hn
    obtain ⟨hnx, hnB, hgap⟩ := hn
    refine ⟨C n, ?_, b_C hnB⟩
    rw [mem_filter, mem_range]
    refine ⟨(lt_C_iff_b_lt (C n) x).mpr (by rw [b_C hnB]; exact hnx), ?_⟩
    rw [b_C hnB]
    by_contra hle
    push Not at hle
    have hlt : n < b (C n + 1) := by
      have := b_lt_b_succ (C n)
      rwa [b_C hnB] at this
    set j := b (C n + 1) - n with hj_def
    have hj_mem : j ∈ Icc 1 k := by
      rw [mem_Icc]
      omega
    have heq : n + j = b (C n + 1) := by omega
    exact hgap j hj_mem (heq ▸ b_mem (C n + 1))

private noncomputable def weightRpow (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else ((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α

private lemma sum_weightRpow_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range n, weightRpow α k = (n : ℝ) ^ α := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [weightRpow]
    · rw [sum_range_succ, ih (by omega)]
      simp only [weightRpow, hm, ↓reduceIte]
      ring

private noncomputable def gapSumRpow (α : ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ range (C x), ((b (i + 1) - b i : ℕ) : ℝ) ^ α

private noncomputable def tailSq (K x : ℕ) : ℝ :=
  open scoped Classical in
  ∑ i ∈ (range (C x)).filter (fun i => K < b (i + 1) - b i),
    ((b (i + 1) - b i : ℕ) : ℝ) ^ 2

private noncomputable def R_tail_rpow (α : ℝ) (K x : ℕ) : ℝ :=
  open scoped Classical in
  ∑ i ∈ (range (C x)).filter (fun i => K < b (i + 1) - b i),
    (((b (i + 1) - b i : ℕ) : ℝ) ^ α - (K : ℝ) ^ α)

private lemma R_tail_rpow_nonneg {α : ℝ} (hα0 : 0 ≤ α) (K x : ℕ) : 0 ≤ R_tail_rpow α K x := by
  classical
  unfold R_tail_rpow
  apply sum_nonneg
  intro i hi
  rw [mem_filter] at hi
  have hle : (K : ℝ) ≤ ((b (i + 1) - b i : ℕ) : ℝ) := by exact_mod_cast le_of_lt hi.2
  have hrpow : (K : ℝ) ^ α ≤ ((b (i + 1) - b i : ℕ) : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hle hα0
  linarith

private lemma R_tail_rpow_le_tailSq {α : ℝ} (hα : α ∈ Set.Icc 0 2) (K x : ℕ) :
    R_tail_rpow α K x ≤ tailSq K x := by
  classical
  unfold R_tail_rpow tailSq
  apply sum_le_sum
  intro i _
  have hKnn : (0 : ℝ) ≤ (K : ℝ) ^ α := Real.rpow_nonneg (by positivity) α
  have hg1 : (1 : ℝ) ≤ ((b (i + 1) - b i : ℕ) : ℝ) := by
    have := b_lt_b_succ i
    exact_mod_cast (show 1 ≤ b (i + 1) - b i by omega)
  have hle2 : ((b (i + 1) - b i : ℕ) : ℝ) ^ α ≤ ((b (i + 1) - b i : ℕ) : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hg1 hα.2
  rw [Real.rpow_two] at hle2
  linarith

private lemma gapSumSq_eq_gapSumRpow_two (x : ℕ) :
    Erdos489.GapSumSq sqPrimes x = gapSumRpow 2 x := by
  classical
  unfold Erdos489.GapSumSq gapSumRpow
  change ∑ i ∈ Iio (C x), ((b (i + 1) : ℝ) - (b i : ℝ)) ^ 2 =
    ∑ i ∈ range (C x), ((b (i + 1) - b i : ℕ) : ℝ) ^ (2 : ℝ)
  rw [Nat.Iio_eq_range]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_sub (le_of_lt (b_lt_b_succ i)), Real.rpow_two]

private lemma gapSumRpow_decomp (α : ℝ) {K : ℕ} (hK : 1 ≤ K) (x : ℕ) :
    gapSumRpow α x =
      (∑ k ∈ range K, weightRpow α k * (N_pat k x : ℝ)) + R_tail_rpow α K x := by
  classical
  unfold gapSumRpow
  have hmain : ∑ k ∈ range K, weightRpow α k * (N_pat k x : ℝ) =
      ∑ i ∈ range (C x), ((min K (b (i + 1) - b i) : ℕ) : ℝ) ^ α := by
    have h1 : ∀ k ∈ range K,
        weightRpow α k * (N_pat k x : ℝ) =
          ∑ i ∈ range (C x), if k < b (i + 1) - b i then weightRpow α k else 0 := by
      intro k _
      rw [← card_gap_gt_eq_N_pat k x, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    have hfilt : (range K).filter (fun k => k < b (i + 1) - b i) =
        range (min K (b (i + 1) - b i)) := by
      ext k
      simp only [mem_filter, mem_range, lt_min_iff]
    rw [hfilt]
    have hmin_ge1 : 1 ≤ min K (b (i + 1) - b i) := by
      have := b_lt_b_succ i
      omega
    exact sum_weightRpow_eq α hmin_ge1
  rw [hmain]
  unfold R_tail_rpow
  rw [← sum_filter_add_sum_filter_not (range (C x)) (fun i => K < b (i + 1) - b i)]
  rw [← sum_filter_add_sum_filter_not (range (C x)) (fun i => K < b (i + 1) - b i)]
  have hgt : ∑ i ∈ (range (C x)).filter (fun i => K < b (i + 1) - b i),
      ((min K (b (i + 1) - b i) : ℕ) : ℝ) ^ α +
      ∑ i ∈ (range (C x)).filter (fun i => K < b (i + 1) - b i),
        (((b (i + 1) - b i : ℕ) : ℝ) ^ α - (K : ℝ) ^ α) =
      ∑ i ∈ (range (C x)).filter (fun i => K < b (i + 1) - b i),
        ((b (i + 1) - b i : ℕ) : ℝ) ^ α := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mem_filter] at hi
    rw [min_eq_left (le_of_lt hi.2)]
    ring
  have hle : ∑ i ∈ (range (C x)).filter (fun i => ¬ K < b (i + 1) - b i),
      ((min K (b (i + 1) - b i) : ℕ) : ℝ) ^ α =
      ∑ i ∈ (range (C x)).filter (fun i => ¬ K < b (i + 1) - b i),
        ((b (i + 1) - b i : ℕ) : ℝ) ^ α := by
    apply sum_congr rfl
    intro i hi
    rw [mem_filter] at hi
    rw [min_eq_right (not_lt.mp hi.2)]
  linarith

/-! ### Section 3: Density of Each Gap Pattern `S_pat k` -/

private def B_trunc (y : ℕ) : Set ℕ :=
  {n | ∀ p ∈ Nat.primesLE y, ¬ p ^ 2 ∣ n}

private def S_trunc (k y : ℕ) : Set ℕ :=
  {n | n ∈ B_trunc y ∧ ∀ j ∈ Icc 1 k, n + j ∉ B_trunc y}

private def Q_mod (y : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE y, p ^ 2

private lemma Q_mod_pos (y : ℕ) : 0 < Q_mod y := by
  unfold Q_mod
  apply Finset.prod_pos
  intro p hp
  have hp2 := (Nat.mem_primesLE.mp hp).2.pos
  positivity

private lemma B_trunc_periodic (y n : ℕ) :
    n + Q_mod y ∈ B_trunc y ↔ n ∈ B_trunc y := by
  unfold B_trunc
  simp only [Set.mem_ofPred_eq]
  apply forall₂_congr
  intro p hp
  have hdvd : p ^ 2 ∣ Q_mod y := Finset.dvd_prod_of_mem (fun q => q ^ 2) hp
  rw [Nat.dvd_add_left hdvd]

private lemma S_trunc_periodic (k y n : ℕ) :
    n + Q_mod y ∈ S_trunc k y ↔ n ∈ S_trunc k y := by
  unfold S_trunc
  simp only [Set.mem_ofPred_eq]
  refine and_congr (B_trunc_periodic y n) ?_
  apply forall₂_congr
  intro j _
  have heq : n + Q_mod y + j = (n + j) + Q_mod y := by omega
  rw [heq, B_trunc_periodic]

private lemma periodic_add_mul (P : ℕ → Prop) (Q : ℕ) (hper : ∀ n, P (n + Q) ↔ P n) (q r : ℕ) :
    P (r + q * Q) ↔ P r := by
  induction q with
  | zero => simp
  | succ m ihm =>
    have : r + (m + 1) * Q = (r + m * Q) + Q := by ring
    rw [this, hper, ihm]

private lemma periodic_count_mul (P : ℕ → Prop) [DecidablePred P] (Q : ℕ)
    (hper : ∀ n, P (n + Q) ↔ P n) (q : ℕ) :
    ((range (q * Q)).filter P).card = q * ((range Q).filter P).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : (range ((q + 1) * Q)).filter P =
        (range (q * Q)).filter P ∪ (Ico (q * Q) ((q + 1) * Q)).filter P := by
      ext n
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      constructor
      · intro ⟨hn, hP⟩
        by_cases h : n < q * Q
        · exact Or.inl ⟨h, hP⟩
        · exact Or.inr ⟨⟨not_lt.mp h, hn⟩, hP⟩
      · rintro (⟨h, hP⟩ | ⟨⟨_, h⟩, hP⟩)
        · exact ⟨lt_of_lt_of_le h (Nat.mul_le_mul_right Q (Nat.le_succ q)), hP⟩
        · exact ⟨h, hP⟩
    have hdisj : Disjoint ((range (q * Q)).filter P) ((Ico (q * Q) ((q + 1) * Q)).filter P) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [mem_filter, mem_range] at h1
      rw [mem_filter, mem_Ico] at h2
      omega
    have hshift : ((Ico (q * Q) ((q + 1) * Q)).filter P).card = ((range Q).filter P).card := by
      have hmul : (q + 1) * Q = q * Q + Q := by ring
      refine Finset.card_bij (fun n _ => n - q * Q) ?_ ?_ ?_
      · intro n hn
        rw [mem_filter, mem_Ico] at hn
        rw [mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        have heq : n = (n - q * Q) + q * Q := by omega
        exact (periodic_add_mul P Q hper q (n - q * Q)).mp (heq ▸ hn.2)
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [mem_filter, mem_Ico] at hn₁ hn₂
        omega
      · intro r hr
        rw [mem_filter, mem_range] at hr
        refine ⟨r + q * Q, ?_, by omega⟩
        rw [mem_filter, mem_Ico]
        exact ⟨⟨by omega, by omega⟩, (periodic_add_mul P Q hper q r).mpr hr.2⟩
    rw [hsplit, card_union_of_disjoint hdisj, ih, hshift]
    ring

private lemma periodic_density_error (P : ℕ → Prop) [DecidablePred P] {Q x : ℕ}
    (hQ : 0 < Q) (hx : 0 < x) (hper : ∀ n, P (n + Q) ↔ P n) :
    |(((range x).filter P).card : ℝ) / (x : ℝ) -
      (((range Q).filter P).card : ℝ) / (Q : ℝ)| ≤ (Q : ℝ) / (x : ℝ) := by
  let q := x / Q
  have hlow_nat : q * Q ≤ x := Nat.div_mul_le_self x Q
  have hhigh_nat : x ≤ (q + 1) * Q := by
    have h1 := Nat.lt_div_mul_add (a := x) hQ
    have h2 : (q + 1) * Q = x / Q * Q + Q := by simp only [q]; ring
    omega
  have hcard_low : q * ((range Q).filter P).card ≤ ((range x).filter P).card := by
    rw [← periodic_count_mul P Q hper q]
    exact card_le_card (filter_subset_filter P (range_mono hlow_nat))
  have hcard_high : ((range x).filter P).card ≤ (q + 1) * ((range Q).filter P).card := by
    rw [← periodic_count_mul P Q hper (q + 1)]
    exact card_le_card (filter_subset_filter P (range_mono hhigh_nat))
  have hcardQ_le : (((range Q).filter P).card : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (card_filter_le (range Q) P).trans (by simp)
  set c : ℝ := (((range Q).filter P).card : ℝ) / (Q : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_le_one : c ≤ 1 := by
    exact (div_le_one (by exact_mod_cast hQ : (0 : ℝ) < Q)).mpr hcardQ_le
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h1 : (q : ℝ) * (Q : ℝ) ≤ (x : ℝ) := by exact_mod_cast hlow_nat
  have h2 : (x : ℝ) ≤ ((q : ℝ) + 1) * (Q : ℝ) := by exact_mod_cast hhigh_nat
  have hcQ : c * (Q : ℝ) = (((range Q).filter P).card : ℝ) := div_mul_cancel₀ _ hQ_pos.ne'
  have hlow_R : c * (x : ℝ) - (Q : ℝ) ≤ (((range x).filter P).card : ℝ) := by
    have hcl : (q : ℝ) * (((range Q).filter P).card : ℝ) ≤ (((range x).filter P).card : ℝ) := by
      exact_mod_cast hcard_low
    have : c * ((q : ℝ) * (Q : ℝ)) = (q : ℝ) * (((range Q).filter P).card : ℝ) := by
      rw [← mul_assoc, mul_comm c (q : ℝ), mul_assoc, hcQ]
    nlinarith
  have hhigh_R : (((range x).filter P).card : ℝ) ≤ c * (x : ℝ) + (Q : ℝ) := by
    have hch : (((range x).filter P).card : ℝ) ≤ ((q : ℝ) + 1) * (((range Q).filter P).card : ℝ) := by
      exact_mod_cast hcard_high
    have : c * (((q : ℝ) + 1) * (Q : ℝ)) = ((q : ℝ) + 1) * (((range Q).filter P).card : ℝ) := by
      rw [← mul_assoc, mul_comm c ((q : ℝ) + 1), mul_assoc, hcQ]
    nlinarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hx_pos]
    have : (-((Q : ℝ) / (x : ℝ)) + c) * (x : ℝ) = c * (x : ℝ) - (Q : ℝ) := by
      field_simp
      ring
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hx_pos]
    have : ((Q : ℝ) / (x : ℝ) + c) * (x : ℝ) = c * (x : ℝ) + (Q : ℝ) := by
      field_simp
      ring
    linarith

private noncomputable def N_trunc (k y x : ℕ) : ℕ :=
  open scoped Classical in ((range x).filter (· ∈ S_trunc k y)).card

private lemma N_pat_sub_N_trunc_le (k : ℕ) {y : ℕ} (hy : 2 ≤ y) (x : ℕ) :
    |(N_pat k x : ℝ) - (N_trunc k y x : ℝ)| ≤
      ((k + 1 : ℕ) : ℝ) * ((x + k : ℕ) : ℝ) / (y : ℝ) := by
  classical
  let A_set := (range x).filter (· ∈ S_pat k)
  let B_set := (range x).filter (· ∈ S_trunc k y)
  let Diff := (range x).filter (fun n => ¬ (n ∈ S_pat k ↔ n ∈ S_trunc k y))
  have hcard_diff_le : |(A_set.card : ℝ) - (B_set.card : ℝ)| ≤ (Diff.card : ℝ) := by
    have hAB : A_set ⊆ B_set ∪ Diff := by
      intro n hn
      rw [mem_filter] at hn
      rw [mem_union, mem_filter, mem_filter]
      by_cases h : n ∈ S_trunc k y
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨hn.1, fun hiff => h (hiff.mp hn.2)⟩
    have hBA : B_set ⊆ A_set ∪ Diff := by
      intro n hn
      rw [mem_filter] at hn
      rw [mem_union, mem_filter, mem_filter]
      by_cases h : n ∈ S_pat k
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨hn.1, fun hiff => h (hiff.mpr hn.2)⟩
    have h1 : (A_set.card : ℝ) ≤ (B_set.card : ℝ) + (Diff.card : ℝ) := by
      exact_mod_cast (card_le_card hAB).trans (card_union_le B_set Diff)
    have h2 : (B_set.card : ℝ) ≤ (A_set.card : ℝ) + (Diff.card : ℝ) := by
      exact_mod_cast (card_le_card hBA).trans (card_union_le A_set Diff)
    rw [abs_le]
    constructor <;> linarith
  have hDiff_sub : Diff ⊆ (range (k + 1)).biUnion (fun j =>
      (Icc (y + 1) (x + k)).biUnion (fun m =>
        (range x).filter (fun n => 0 < n + j ∧ m ^ 2 ∣ n + j))) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    have h0 : n ≠ 0 := by
      intro h0
      subst h0
      have hnot1 : 0 ∉ S_pat k := fun h => by have := h.1.1; omega
      have hnot2 : 0 ∉ S_trunc k y := by
        intro h
        have h2mem : 2 ∈ Nat.primesLE y := Nat.mem_primesLE.mpr ⟨hy, Nat.prime_two⟩
        exact h.1 2 h2mem (dvd_zero _)
      exact hn.2 ⟨fun h => absurd h hnot1, fun h => absurd h hnot2⟩
    have hex : ∃ j ∈ range (k + 1), ¬ (n + j ∈ B ↔ n + j ∈ B_trunc y) := by
      by_contra hall
      push Not at hall
      apply hn.2
      have h0iff : n ∈ B ↔ n ∈ B_trunc y := by
        simpa using hall 0 (mem_range.mpr (Nat.zero_lt_succ k))
      unfold S_pat S_trunc
      simp only [Set.mem_ofPred_eq]
      refine and_congr h0iff ?_
      apply forall₂_congr
      intro j hj
      rw [mem_Icc] at hj
      exact not_congr (hall j (mem_range.mpr (by omega)))
    obtain ⟨j, hj, hdiffj⟩ := hex
    have hnj_pos : 0 < n + j := by omega
    have hsub_B : n + j ∈ B → n + j ∈ B_trunc y := by
      intro hB p hp
      exact hB.2 (p ^ 2) ⟨p, (Nat.mem_primesLE.mp hp).2, rfl⟩
    have hnotB : n + j ∉ B := fun hB => hdiffj ⟨fun _ => hsub_B hB, fun _ => hB⟩
    have hBt : n + j ∈ B_trunc y := by
      by_contra hnt
      exact hdiffj ⟨fun hB => absurd hB hnotB, fun h => absurd h hnt⟩
    have hex_p : ∃ p, Nat.Prime p ∧ p ^ 2 ∣ n + j := by
      by_contra hno
      push Not at hno
      apply hnotB
      refine ⟨hnj_pos, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hno p hp
    obtain ⟨p, hp, hpdvd⟩ := hex_p
    have hp_gt : y < p := by
      by_contra hle
      push Not at hle
      exact hBt p (Nat.mem_primesLE.mpr ⟨hle, hp⟩) hpdvd
    have hp_le : p ≤ x + k := by
      have hle1 : p ^ 2 ≤ n + j := Nat.le_of_dvd hnj_pos hpdvd
      have hle2 : p ≤ p ^ 2 := by nlinarith
      rw [mem_range] at hj
      omega
    rw [mem_biUnion]
    refine ⟨j, hj, ?_⟩
    rw [mem_biUnion]
    refine ⟨p, mem_Icc.mpr ⟨by omega, hp_le⟩, ?_⟩
    rw [mem_filter, mem_range]
    exact ⟨hn.1, hnj_pos, hpdvd⟩
  have hDiff_card : (Diff.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((x + k : ℕ) : ℝ) / (y : ℝ) := by
    have h1 : Diff.card ≤ ∑ j ∈ range (k + 1),
        ∑ m ∈ Icc (y + 1) (x + k),
          ((range x).filter (fun n => 0 < n + j ∧ m ^ 2 ∣ n + j)).card := by
      calc Diff.card
          ≤ ((range (k + 1)).biUnion (fun j =>
              (Icc (y + 1) (x + k)).biUnion (fun m =>
                (range x).filter (fun n => 0 < n + j ∧ m ^ 2 ∣ n + j)))).card :=
            card_le_card hDiff_sub
        _ ≤ ∑ j ∈ range (k + 1),
              ((Icc (y + 1) (x + k)).biUnion (fun m =>
                (range x).filter (fun n => 0 < n + j ∧ m ^ 2 ∣ n + j))).card :=
            card_biUnion_le
        _ ≤ ∑ j ∈ range (k + 1), ∑ m ∈ Icc (y + 1) (x + k),
              ((range x).filter (fun n => 0 < n + j ∧ m ^ 2 ∣ n + j)).card :=
            sum_le_sum (fun _ _ => card_biUnion_le)
    have hinner : ∀ j ∈ range (k + 1), ∀ m ∈ Icc (y + 1) (x + k),
        ((range x).filter (fun n => 0 < n + j ∧ m ^ 2 ∣ n + j)).card ≤ (x + k) / m ^ 2 := by
      intro j hj m hm
      rw [mem_range] at hj
      rw [mem_Icc] at hm
      have hm_pos : 0 < m ^ 2 := by nlinarith
      have hmaps : Set.MapsTo (fun n => n + j)
          (((range x).filter (fun n => 0 < n + j ∧ m ^ 2 ∣ n + j)) : Set ℕ)
          (((Ioo 0 (x + k)).filter (m ^ 2 ∣ ·)) : Set ℕ) := by
        intro n hn
        rw [mem_coe, mem_filter, mem_range] at hn
        rw [mem_coe, mem_filter, mem_Ioo]
        dsimp only
        exact ⟨⟨hn.2.1, by omega⟩, hn.2.2⟩
      have hinj : Set.InjOn (fun n => n + j)
          (((range x).filter (fun n => 0 < n + j ∧ m ^ 2 ∣ n + j)) : Set ℕ) :=
        fun _ _ _ _ h => Nat.add_right_cancel h
      exact (card_le_card_of_injOn _ hmaps hinj).trans (card_multiples_Ioo_zero_le (x + k) (m ^ 2) hm_pos)
    have h2 : (Diff.card : ℝ) ≤
        ∑ _j ∈ range (k + 1), ∑ m ∈ Icc (y + 1) (x + k), ((x + k : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
      calc (Diff.card : ℝ)
          ≤ ∑ j ∈ range (k + 1), ∑ m ∈ Icc (y + 1) (x + k),
              (((range x).filter (fun n => 0 < n + j ∧ m ^ 2 ∣ n + j)).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ j ∈ range (k + 1), ∑ m ∈ Icc (y + 1) (x + k), (((x + k) / m ^ 2 : ℕ) : ℝ) := by
            apply sum_le_sum
            intro j hj
            apply sum_le_sum
            intro m hm
            exact_mod_cast hinner j hj m hm
        _ ≤ ∑ _j ∈ range (k + 1), ∑ m ∈ Icc (y + 1) (x + k), ((x + k : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
            apply sum_le_sum
            intro _ _
            apply sum_le_sum
            intro m _
            exact_mod_cast Nat.cast_div_le (α := ℝ) (m := x + k) (n := m ^ 2)
    have h3 : ∑ m ∈ Icc (y + 1) (x + k), ((x + k : ℕ) : ℝ) / (m : ℝ) ^ 2 ≤
        ((x + k : ℕ) : ℝ) / (y : ℝ) := by
      have heq : ∑ m ∈ Icc (y + 1) (x + k), ((x + k : ℕ) : ℝ) / (m : ℝ) ^ 2 =
          ((x + k : ℕ) : ℝ) * ∑ m ∈ Icc (y + 1) (x + k), (1 : ℝ) / (m : ℝ) ^ 2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro m _
        ring
      rw [heq, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le y (x + k) (by omega)) (by positivity)
    calc (Diff.card : ℝ)
        ≤ ∑ _j ∈ range (k + 1), ((x + k : ℕ) : ℝ) / (y : ℝ) :=
          h2.trans (sum_le_sum (fun _ _ => h3))
      _ = ((k + 1 : ℕ) : ℝ) * ((x + k : ℕ) : ℝ) / (y : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc]
  exact hcard_diff_le.trans hDiff_card

private lemma exists_density_S_pat (k : ℕ) :
    ∃ δ : ℝ, Tendsto (fun x : ℕ => (N_pat k x : ℝ) / (x : ℝ)) atTop (𝓝 δ) := by
  classical
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨y, hy_gt⟩ := exists_nat_gt (8 * ((k + 1 : ℕ) : ℝ) / ε)
  let Y := max 2 y
  have hY2 : 2 ≤ Y := le_max_left 2 y
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY_bound : 2 * ((k + 1 : ℕ) : ℝ) / (Y : ℝ) < ε / 4 := by
    have h1 : 8 * ((k + 1 : ℕ) : ℝ) / ε < (Y : ℝ) :=
      lt_of_lt_of_le hy_gt (by exact_mod_cast le_max_right 2 y)
    rw [div_lt_iff₀ hY_pos]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  obtain ⟨X_q, hXq⟩ := exists_nat_gt (4 * (Q_mod Y : ℝ) / ε)
  let X := max (max 1 k) X_q
  refine ⟨X, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  let c : ℝ := (N_trunc k Y (Q_mod Y) : ℝ) / (Q_mod Y : ℝ)
  have herr : ∀ z : ℕ, X ≤ z → |(N_pat k z : ℝ) / (z : ℝ) - c| < ε / 2 := by
    intro z hz
    have hz1 : 1 ≤ z := le_trans (le_trans (le_max_left 1 k) (le_max_left _ _)) hz
    have hzk : k ≤ z := le_trans (le_trans (le_max_right 1 k) (le_max_left _ _)) hz
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hdiff := N_pat_sub_N_trunc_le k hY2 z
    have hdiff_div : |(N_pat k z : ℝ) / (z : ℝ) - (N_trunc k Y z : ℝ) / (z : ℝ)| ≤
        2 * ((k + 1 : ℕ) : ℝ) / (Y : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hz_pos]
      have hstep : |(N_pat k z : ℝ) - (N_trunc k Y z : ℝ)| / (z : ℝ) ≤
          (((k + 1 : ℕ) : ℝ) * ((z + k : ℕ) : ℝ) / (Y : ℝ)) / (z : ℝ) :=
        div_le_div_of_nonneg_right hdiff hz_pos.le
      have hzk_R : ((z + k : ℕ) : ℝ) ≤ 2 * (z : ℝ) := by
        exact_mod_cast (show z + k ≤ 2 * z by omega)
      have hstep2 : (((k + 1 : ℕ) : ℝ) * ((z + k : ℕ) : ℝ) / (Y : ℝ)) / (z : ℝ) ≤
          2 * ((k + 1 : ℕ) : ℝ) / (Y : ℝ) := by
        rw [div_div, div_le_div_iff₀ (by positivity) hY_pos]
        have hkY : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Y : ℝ) := by positivity
        nlinarith
      exact hstep.trans hstep2
    have hper : |(N_trunc k Y z : ℝ) / (z : ℝ) - c| ≤ (Q_mod Y : ℝ) / (z : ℝ) :=
      periodic_density_error (· ∈ S_trunc k Y) (Q_mod_pos Y) (by omega) (S_trunc_periodic k Y)
    have hQ_small : (Q_mod Y : ℝ) / (z : ℝ) < ε / 4 := by
      have h1 : 4 * (Q_mod Y : ℝ) / ε < (z : ℝ) :=
        lt_of_lt_of_le hXq (by exact_mod_cast (le_trans (le_max_right _ _) hz))
      rw [div_lt_iff₀ hz_pos]
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    have htri : |(N_pat k z : ℝ) / (z : ℝ) - c| ≤
        |(N_pat k z : ℝ) / (z : ℝ) - (N_trunc k Y z : ℝ) / (z : ℝ)| +
        |(N_trunc k Y z : ℝ) / (z : ℝ) - c| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le ((N_pat k z : ℝ) / (z : ℝ) - (N_trunc k Y z : ℝ) / (z : ℝ))
          ((N_trunc k Y z : ℝ) / (z : ℝ) - c)
    linarith
  have hm_err := herr m hm
  have hn_err := herr n hn
  have htri : |(N_pat k m : ℝ) / (m : ℝ) - (N_pat k n : ℝ) / (n : ℝ)| ≤
      |(N_pat k m : ℝ) / (m : ℝ) - c| + |(N_pat k n : ℝ) / (n : ℝ) - c| := by
    have heq : (N_pat k m : ℝ) / (m : ℝ) - (N_pat k n : ℝ) / (n : ℝ) =
        ((N_pat k m : ℝ) / (m : ℝ) - c) - ((N_pat k n : ℝ) / (n : ℝ) - c) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith

/-! ### Section 4: Maximal Squarefree Gap `O(x^{1/3})` -/

private lemma exists_cbrt_bounds (m : ℕ) : ∃ z : ℕ, z ^ 3 ≤ m ∧ m < (z + 1) ^ 3 := by
  induction m with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ m ih =>
    obtain ⟨z, h1, h2⟩ := ih
    by_cases hlt : m + 1 < (z + 1) ^ 3
    · exact ⟨z, le_trans h1 (Nat.le_succ m), hlt⟩
    · refine ⟨z + 1, by omega, ?_⟩
      have hge : (z + 1) ^ 3 = m + 1 := by omega
      have hstrict : (z + 1) ^ 3 < (z + 1 + 1) ^ 3 := by nlinarith
      omega

private lemma exists_squarefree_in_Ioc {m z : ℕ} (hm : 1 ≤ m)
    (hz1 : z ^ 3 ≤ m) (hz2 : m < (z + 1) ^ 3) :
    ∃ n ∈ B, m < n ∧ n ≤ m + max 27000 (10 * (z + 1)) := by
  by_cases hz30 : z < 30
  · have hm_lt : m < 27000 := by
      have : (z + 1) ^ 3 ≤ 30 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    refine ⟨p, (mem_B_iff_squarefree p).mpr hp.squarefree, hmp, ?_⟩
    have hmax : 27000 ≤ max 27000 (10 * (z + 1)) := le_max_left _ _
    omega
  · push Not at hz30
    let H := 10 * (z + 1)
    have hH_le_max : H ≤ max 27000 (10 * (z + 1)) := le_max_right _ _
    suffices hex : ∃ n ∈ Ioc m (m + H), n ∈ B by
      obtain ⟨n, hn, hnB⟩ := hex
      rw [mem_Ioc] at hn
      exact ⟨n, hnB, hn.1, le_trans hn.2 (Nat.add_le_add_left hH_le_max m)⟩
    by_contra hno
    push Not at hno
    classical
    let A_small := (Ioc m (m + H)).filter (fun n => ∃ p ∈ Nat.primesLE z, p ^ 2 ∣ n)
    let A_large := (Ioc m (m + H)).filter (fun n => ∃ p, Nat.Prime p ∧ z < p ∧ p ^ 2 ∣ n)
    have hcov : Ioc m (m + H) ⊆ A_small ∪ A_large := by
      intro n hn
      have hn_notB : n ∉ B := hno n hn
      have hn_pos : 0 < n := by rw [mem_Ioc] at hn; omega
      have hex_p : ∃ p, Nat.Prime p ∧ p ^ 2 ∣ n := by
        by_contra hall
        push Not at hall
        apply hn_notB
        refine ⟨hn_pos, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        exact hall p hp
      obtain ⟨p, hp, hpdvd⟩ := hex_p
      rw [mem_union, mem_filter, mem_filter]
      by_cases hpz : p ≤ z
      · exact Or.inl ⟨hn, p, Nat.mem_primesLE.mpr ⟨hpz, hp⟩, hpdvd⟩
      · exact Or.inr ⟨hn, p, hp, not_le.mp hpz, hpdvd⟩
    have hsmall : (A_small.card : ℝ) ≤ 7 * ((z + 1 : ℕ) : ℝ) := by
      have hsub : A_small ⊆ (Nat.primesLE z).biUnion (fun p => (Ioc m (m + H)).filter (p ^ 2 ∣ ·)) := by
        intro n hn
        rw [mem_filter] at hn
        obtain ⟨hnI, p, hp, hpdvd⟩ := hn
        exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hnI, hpdvd⟩⟩
      have h1 : A_small.card ≤ ∑ p ∈ Nat.primesLE z, ((Ioc m (m + H)).filter (p ^ 2 ∣ ·)).card :=
        (card_le_card hsub).trans card_biUnion_le
      have h2 : (A_small.card : ℝ) ≤
          ∑ p ∈ Nat.primesLE z, ((H : ℝ) / (p : ℝ) ^ 2 + 1) := by
        calc (A_small.card : ℝ)
            ≤ ∑ p ∈ Nat.primesLE z, (((Ioc m (m + H)).filter (p ^ 2 ∣ ·)).card : ℝ) := by
              exact_mod_cast h1
          _ ≤ ∑ p ∈ Nat.primesLE z, ((H / p ^ 2 + 1 : ℕ) : ℝ) := by
              apply sum_le_sum
              intro p _
              exact_mod_cast card_multiples_Ioc_le m H (p ^ 2)
          _ ≤ ∑ p ∈ Nat.primesLE z, ((H : ℝ) / (p : ℝ) ^ 2 + 1) := by
              apply sum_le_sum
              intro p _
              push_cast
              have : ((H / p ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) ^ 2 := by
                exact_mod_cast Nat.cast_div_le (α := ℝ) (m := H) (n := p ^ 2)
              linarith
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h2
      have hsum_eq : ∑ p ∈ Nat.primesLE z, (H : ℝ) / (p : ℝ) ^ 2 =
          (H : ℝ) * ∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p _
        ring
      rw [hsum_eq] at h2
      have h35 : ∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / 5 :=
        sum_primesLE_inv_sq_le_three_fifths z
      have hcard_z : ((Nat.primesLE z).card : ℝ) ≤ (z : ℝ) := by
        have hsub_z : Nat.primesLE z ⊆ Icc 1 z := by
          intro p hp
          rw [Nat.mem_primesLE] at hp
          exact mem_Icc.mpr ⟨hp.2.one_le, hp.1⟩
        exact_mod_cast (card_le_card hsub_z).trans (by simp)
      have hH_eq : (H : ℝ) = 10 * ((z + 1 : ℕ) : ℝ) := by
        simp only [H]
        push_cast
        ring
      have hH_nn : (0 : ℝ) ≤ (H : ℝ) := by positivity
      have hmul : (H : ℝ) * ∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (H : ℝ) * (3 / 5) :=
        mul_le_mul_of_nonneg_left h35 hH_nn
      have hz_le : (z : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ z
      linarith
    have hlarge : A_large.card ≤ 2 * (z + 1) := by
      have hchoose : ∀ n ∈ A_large, ∃ p, Nat.Prime p ∧ z < p ∧ p ^ 2 ∣ n :=
        fun n hn => (mem_filter.mp hn).2
      let p_fn : ℕ → ℕ := fun n => if h : n ∈ A_large then Classical.choose (hchoose n h) else 1
      let k_fn : ℕ → ℕ := fun n => n / (p_fn n) ^ 2
      have hp_spec : ∀ n (hn : n ∈ A_large),
          Nat.Prime (p_fn n) ∧ z < p_fn n ∧ (p_fn n) ^ 2 ∣ n := by
        intro n hn
        simp only [p_fn, dite_eq_left hn]
        exact Classical.choose_spec (hchoose n hn)
      have hHsq_le : H ^ 2 ≤ 4 * m := by
        have h1 : H ^ 2 = 100 * (z + 1) ^ 2 := by simp only [H]; ring
        have h2 : 100 * (z + 1) ^ 2 ≤ 4 * z ^ 3 := by
          have : 0 ≤ 4 * (z - 30) ^ 3 + 260 * (z - 30) ^ 2 + 4600 * (z - 30) + 11900 := Nat.zero_le _
          have hz_eq : z = (z - 30) + 30 := by omega
          nlinarith
        nlinarith
      have hmaps : Set.MapsTo k_fn (A_large : Set ℕ) (range (2 * (z + 1)) : Set ℕ) := by
        intro n hn
        rw [mem_coe] at hn ⊢
        rw [mem_range]
        obtain ⟨_, hp_gt, hpdvd⟩ := hp_spec n hn
        have hn_le : n ≤ m + H := (mem_Ioc.mp (mem_filter.mp hn).1).2
        have hlt_2z3 : n < 2 * (z + 1) ^ 3 := by
          have hH_lt : H < (z + 1) ^ 3 := by
            simp only [H]
            nlinarith
          omega
        have hkmul : k_fn n * (z + 1) ^ 2 < 2 * (z + 1) * (z + 1) ^ 2 := by
          have h1 : (z + 1) ^ 2 ≤ (p_fn n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          calc k_fn n * (z + 1) ^ 2
              ≤ k_fn n * (p_fn n) ^ 2 := Nat.mul_le_mul_left _ h1
            _ = n := Nat.div_mul_cancel hpdvd
            _ < 2 * (z + 1) ^ 3 := hlt_2z3
            _ = 2 * (z + 1) * (z + 1) ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_right hkmul
      have hinj : Set.InjOn k_fn (A_large : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hkeq
        rw [mem_coe] at hn₁ hn₂
        by_contra hne
        suffices hcontra : ∀ u v, u ∈ A_large → v ∈ A_large → k_fn u = k_fn v → u < v → False by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hcontra n₁ n₂ hn₁ hn₂ hkeq hlt
          · exact hcontra n₂ n₁ hn₂ hn₁ hkeq.symm hgt
        intro u v hu hv hkuv huv
        obtain ⟨_, _, hdu⟩ := hp_spec u hu
        obtain ⟨_, _, hdv⟩ := hp_spec v hv
        set k := k_fn u
        have hu_eq : u = k * (p_fn u) ^ 2 := (Nat.div_mul_cancel hdu).symm
        have hv_eq : v = k * (p_fn v) ^ 2 := by rw [hkuv]; exact (Nat.div_mul_cancel hdv).symm
        have hu_gt_m : m < u := (mem_Ioc.mp (mem_filter.mp hu).1).1
        have hv_le : v ≤ m + H := (mem_Ioc.mp (mem_filter.mp hv).1).2
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', zero_mul] at hu_eq
          omega
        have hp_lt : p_fn u < p_fn v := by
          by_contra hge
          push Not at hge
          have : k * (p_fn v) ^ 2 ≤ k * (p_fn u) ^ 2 :=
            Nat.mul_le_mul_left k (Nat.pow_le_pow_left hge 2)
          omega
        have hdiff_le : v - u ≤ H := by omega
        have hdiff_gt : 2 * k * p_fn u < v - u := by
          have hpv : p_fn u + 1 ≤ p_fn v := hp_lt
          have hsq : (p_fn u + 1) ^ 2 ≤ (p_fn v) ^ 2 := Nat.pow_le_pow_left hpv 2
          have h1 : k * ((p_fn u + 1) ^ 2 - (p_fn u) ^ 2) ≤ k * ((p_fn v) ^ 2 - (p_fn u) ^ 2) :=
            Nat.mul_le_mul_left k (Nat.sub_le_sub_right hsq _)
          have h2 : k * ((p_fn v) ^ 2 - (p_fn u) ^ 2) = v - u := by
            rw [Nat.mul_sub_left_distrib, ← hu_eq, ← hv_eq]
          have h3 : (p_fn u + 1) ^ 2 - (p_fn u) ^ 2 = 2 * p_fn u + 1 := by
            have h3' : (p_fn u + 1) ^ 2 = (p_fn u) ^ 2 + (2 * p_fn u + 1) := by ring
            rw [h3', Nat.add_sub_cancel_left]
          nlinarith
        have hH_gt : 2 * k * p_fn u < H := lt_of_lt_of_le hdiff_gt hdiff_le
        have hsq_gt : 4 * k * u < H ^ 2 := by
          have : (2 * k * p_fn u) ^ 2 < H ^ 2 := Nat.pow_lt_pow_left hH_gt (by norm_num)
          have heq : (2 * k * p_fn u) ^ 2 = 4 * k * (k * (p_fn u) ^ 2) := by ring
          rw [heq, ← hu_eq] at this
          exact this
        have h4m_lt : 4 * m < 4 * k * u := by nlinarith
        omega
      calc A_large.card ≤ (range (2 * (z + 1))).card := card_le_card_of_injOn _ hmaps hinj
        _ = 2 * (z + 1) := card_range _
    have htot : (H : ℝ) ≤ (A_small.card : ℝ) + (A_large.card : ℝ) := by
      have hcard : H ≤ A_small.card + A_large.card := by
        calc H = (Ioc m (m + H)).card := by simp
          _ ≤ (A_small ∪ A_large).card := card_le_card hcov
          _ ≤ A_small.card + A_large.card := card_union_le _ _
      exact_mod_cast hcard
    have hlarge_R : (A_large.card : ℝ) ≤ 2 * ((z + 1 : ℕ) : ℝ) := by exact_mod_cast hlarge
    have hH_eq : (H : ℝ) = 10 * ((z + 1 : ℕ) : ℝ) := by simp only [H]; push_cast; ring
    have hz1_pos : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma gap_le_twelve_mul_Z {x Z : ℕ} (hZ : 27000 ≤ Z) (hx2 : x < (Z + 1) ^ 3)
    {i : ℕ} (hi : i < C x) : b (i + 1) - b i ≤ 12 * Z := by
  have hbi_lt : b i < x := (lt_C_iff_b_lt i x).mp hi
  obtain ⟨z, hz1, hz2⟩ := exists_cbrt_bounds (b i)
  have hz_le_Z : z ≤ Z := by
    by_contra hgt
    push Not at hgt
    have hpow : (Z + 1) ^ 3 ≤ z ^ 3 := Nat.pow_le_pow_left hgt 3
    omega
  obtain ⟨n, hnB, hgt, hle⟩ := exists_squarefree_in_Ioc (b_pos i) hz1 hz2
  have hnext : b (i + 1) ≤ n := b_succ_le_of_mem_B hnB hgt
  have hmax_le : max 27000 (10 * (z + 1)) ≤ 12 * Z := by
    rw [max_le_iff]
    omega
  omega

/-! ### Section 5: Uniform Tail Bound via Prime-Size Decomposition and Pair Counting -/

private noncomputable def gapInterval (i : ℕ) : Finset ℕ := Ioo (b i) (b (i + 1))

private noncomputable def gapLen (i : ℕ) : ℕ := b (i + 1) - b i - 1

private lemma gapInterval_card (i : ℕ) : (gapInterval i).card = gapLen i := by
  unfold gapInterval gapLen
  simp

private lemma gapInterval_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (gapInterval i) (gapInterval j) := by
  rw [Finset.disjoint_left]
  intro n hi hj
  unfold gapInterval at hi hj
  rw [mem_Ioo] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : b (i + 1) ≤ b j := b_strictMono.monotone hlt
    omega
  · have : b (j + 1) ≤ b i := b_strictMono.monotone hgt
    omega

private noncomputable def gapUncovered (i : ℕ) : Finset ℕ :=
  open scoped Classical in
  (gapInterval i).filter (fun n => ¬ ∃ p ∈ Nat.primesLE (gapLen i / 5), p ^ 2 ∣ n)

private lemma card_gapUncovered_ge {i : ℕ} :
    ((gapLen i : ℝ) / 5) ≤ ((gapUncovered i).card : ℝ) := by
  classical
  set L := gapLen i
  let S_small := (gapInterval i).filter (fun n => ∃ p ∈ Nat.primesLE (L / 5), p ^ 2 ∣ n)
  have hpart : S_small.card + (gapUncovered i).card = L := by
    change S_small.card + ((gapInterval i).filter
      (fun n => ¬ ∃ p ∈ Nat.primesLE (L / 5), p ^ 2 ∣ n)).card = gapLen i
    rw [← gapInterval_card i]
    exact card_filter_add_not (gapInterval i) (fun n => ∃ p ∈ Nat.primesLE (L / 5), p ^ 2 ∣ n)
  have hsub : S_small ⊆ (Nat.primesLE (L / 5)).biUnion
      (fun p => (Ioc (b i) (b i + L)).filter (p ^ 2 ∣ ·)) := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hnI, p, hp, hpdvd⟩ := hn
    rw [mem_biUnion]
    refine ⟨p, hp, mem_filter.mpr ⟨?_, hpdvd⟩⟩
    unfold gapInterval at hnI
    rw [mem_Ioo] at hnI
    rw [mem_Ioc]
    have hbi := b_lt_b_succ i
    have hL_def : L = b (i + 1) - b i - 1 := rfl
    exact ⟨hnI.1, by omega⟩
  have h1 : S_small.card ≤
      ∑ p ∈ Nat.primesLE (L / 5), ((Ioc (b i) (b i + L)).filter (p ^ 2 ∣ ·)).card :=
    (card_le_card hsub).trans card_biUnion_le
  have h2 : (S_small.card : ℝ) ≤
      ∑ p ∈ Nat.primesLE (L / 5), ((L : ℝ) / (p : ℝ) ^ 2 + 1) := by
    calc (S_small.card : ℝ)
        ≤ ∑ p ∈ Nat.primesLE (L / 5), (((Ioc (b i) (b i + L)).filter (p ^ 2 ∣ ·)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ p ∈ Nat.primesLE (L / 5), ((L / p ^ 2 + 1 : ℕ) : ℝ) := by
          apply sum_le_sum
          intro p _
          exact_mod_cast card_multiples_Ioc_le (b i) L (p ^ 2)
      _ ≤ ∑ p ∈ Nat.primesLE (L / 5), ((L : ℝ) / (p : ℝ) ^ 2 + 1) := by
          apply sum_le_sum
          intro p _
          push_cast
          have : ((L / p ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) / (p : ℝ) ^ 2 := by
            exact_mod_cast Nat.cast_div_le (α := ℝ) (m := L) (n := p ^ 2)
          linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h2
  have hsum_eq : ∑ p ∈ Nat.primesLE (L / 5), (L : ℝ) / (p : ℝ) ^ 2 =
      (L : ℝ) * ∑ p ∈ Nat.primesLE (L / 5), (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hsum_eq] at h2
  have h35 : ∑ p ∈ Nat.primesLE (L / 5), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / 5 :=
    sum_primesLE_inv_sq_le_three_fifths (L / 5)
  have hcard_L5 : ((Nat.primesLE (L / 5)).card : ℝ) ≤ (L : ℝ) / 5 := by
    have hsub1 : Nat.primesLE (L / 5) ⊆ Icc 1 (L / 5) := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact mem_Icc.mpr ⟨hp.2.one_le, hp.1⟩
    have hc1 : ((Nat.primesLE (L / 5)).card : ℝ) ≤ ((L / 5 : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card hsub1).trans (by simp)
    have hc2 : ((L / 5 : ℕ) : ℝ) ≤ (L : ℝ) / 5 := by
      exact_mod_cast Nat.cast_div_le (α := ℝ) (m := L) (n := 5)
    exact hc1.trans hc2
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := by positivity
  have hmul : (L : ℝ) * ∑ p ∈ Nat.primesLE (L / 5), (1 : ℝ) / (p : ℝ) ^ 2 ≤ (L : ℝ) * (3 / 5) :=
    mul_le_mul_of_nonneg_left h35 hL_nn
  have hpart_R : (S_small.card : ℝ) + ((gapUncovered i).card : ℝ) = (L : ℝ) := by
    exact_mod_cast hpart
  linarith

private lemma exists_large_prime_of_mem_gapUncovered {i n : ℕ} (hn : n ∈ gapUncovered i) :
    ∃ p, Nat.Prime p ∧ gapLen i / 5 < p ∧ p ^ 2 ∣ n := by
  classical
  unfold gapUncovered at hn
  rw [mem_filter] at hn
  obtain ⟨hnI, hnot_small⟩ := hn
  unfold gapInterval at hnI
  rw [mem_Ioo] at hnI
  have hn_pos : 0 < n := lt_trans (b_pos i) hnI.1
  have hn_notB : n ∉ B := not_mem_B_of_between hnI.1 hnI.2
  have hex_p : ∃ p, Nat.Prime p ∧ p ^ 2 ∣ n := by
    by_contra hall
    push Not at hall
    apply hn_notB
    refine ⟨hn_pos, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hall p hp
  obtain ⟨p, hp, hpdvd⟩ := hex_p
  refine ⟨p, hp, ?_, hpdvd⟩
  by_contra hle
  push Not at hle
  exact hnot_small ⟨p, Nat.mem_primesLE.mpr ⟨hle, hp⟩, hpdvd⟩

private noncomputable def gapPrime (i n : ℕ) : ℕ :=
  open scoped Classical in
  if h : n ∈ gapUncovered i then
    Classical.choose (exists_large_prime_of_mem_gapUncovered h)
  else 1

private lemma gapPrime_spec {i n : ℕ} (hn : n ∈ gapUncovered i) :
    Nat.Prime (gapPrime i n) ∧ gapLen i / 5 < gapPrime i n ∧ (gapPrime i n) ^ 2 ∣ n := by
  classical
  simp only [gapPrime, dite_eq_left hn]
  exact Classical.choose_spec (exists_large_prime_of_mem_gapUncovered hn)

private lemma gapPrime_injOn {i : ℕ} (hL : 25 ≤ gapLen i) :
    Set.InjOn (gapPrime i) ((gapUncovered i) : Set ℕ) := by
  intro n₁ hn₁ n₂ hn₂ hpeq
  rw [mem_coe] at hn₁ hn₂
  obtain ⟨_, hp_gt, hd1⟩ := gapPrime_spec hn₁
  obtain ⟨_, _, hd2⟩ := gapPrime_spec hn₂
  rw [← hpeq] at hd2
  set p := gapPrime i n₁
  have hp_sq_ge : gapLen i ≤ p ^ 2 := by
    have h1 : gapLen i < 5 * p := by omega
    have h2 : gapLen i * gapLen i < 25 * p ^ 2 := by nlinarith
    nlinarith
  have hn1I : n₁ ∈ gapInterval i := (mem_filter.mp hn₁).1
  have hn2I : n₂ ∈ gapInterval i := (mem_filter.mp hn₂).1
  unfold gapInterval at hn1I hn2I
  rw [mem_Ioo] at hn1I hn2I
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub_dvd : p ^ 2 ∣ n₂ - n₁ := Nat.dvd_sub hd2 hd1
    have hsub_pos : 0 < n₂ - n₁ := by omega
    have hsub_lt : n₂ - n₁ < gapLen i := by unfold gapLen; omega
    have := Nat.le_of_dvd hsub_pos hsub_dvd
    omega
  · have hsub_dvd : p ^ 2 ∣ n₁ - n₂ := Nat.dvd_sub hd1 hd2
    have hsub_pos : 0 < n₁ - n₂ := by omega
    have hsub_lt : n₁ - n₂ < gapLen i := by unfold gapLen; omega
    have := Nat.le_of_dvd hsub_pos hsub_dvd
    omega

/-- Type 2 gaps (`≥ L_i / 10` uncovered elements hit by primes `> Z`) contribute at most
`1440 x / log Z`. -/
private lemma type2_sum_bound {x Z : ℕ} (hZ : 27000 ≤ Z) (hx2 : x < (Z + 1) ^ 3)
    (G₂ : Finset ℕ)
    (hG₂_lt : ∀ i ∈ G₂, i + 1 < C x)
    (hG₂_pos : ∀ i ∈ G₂, 1 ≤ gapLen i)
    (hG₂_type2 : ∀ i ∈ G₂, (gapLen i : ℝ) / 10 ≤
      (((gapUncovered i).filter (fun n => Z < gapPrime i n)).card : ℝ)) :
    ∑ i ∈ G₂, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤ 1440 * (x : ℝ) / Real.log (Z : ℝ) := by
  classical
  let U₂ : ℕ → Finset ℕ := fun i => (gapUncovered i).filter (fun n => Z < gapPrime i n)
  have hterm : ∀ i ∈ G₂,
      ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤ 240 * (Z : ℝ) * ((U₂ i).card : ℝ) := by
    intro i hi
    have hi_lt : i < C x := lt_trans (Nat.lt_succ_self i) (hG₂_lt i hi)
    have hgap_le : b (i + 1) - b i ≤ 12 * Z := gap_le_twelve_mul_Z hZ hx2 hi_lt
    have htype := hG₂_type2 i hi
    have hLpos := hG₂_pos i hi
    have hbi_lt := b_lt_b_succ i
    have hbi_eq : b (i + 1) - b i = gapLen i + 1 := by unfold gapLen; omega
    have hgap_le_2L : ((b (i + 1) - b i : ℕ) : ℝ) ≤ 2 * (gapLen i : ℝ) := by
      exact_mod_cast (show b (i + 1) - b i ≤ 2 * gapLen i by omega)
    have hgap_le_12Z : ((b (i + 1) - b i : ℕ) : ℝ) ≤ 12 * (Z : ℝ) := by exact_mod_cast hgap_le
    nlinarith
  have hdisj : (G₂ : Set ℕ).PairwiseDisjoint U₂ := by
    intro i _ j _ hij
    exact (gapInterval_disjoint hij).mono
      ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  have hU₂_sub : G₂.biUnion U₂ ⊆ ((Nat.primesLE x).filter (Z < ·)).biUnion
      (fun p => (Ioo 0 x).filter (p ^ 2 ∣ ·)) := by
    intro n hn
    rw [mem_biUnion] at hn ⊢
    obtain ⟨i, hiG, hnU⟩ := hn
    rw [mem_filter] at hnU
    obtain ⟨hnUnc, hp_gt⟩ := hnU
    obtain ⟨hp_prime, _, hpdvd⟩ := gapPrime_spec hnUnc
    have hnI : n ∈ gapInterval i := (mem_filter.mp hnUnc).1
    unfold gapInterval at hnI
    rw [mem_Ioo] at hnI
    have hbi1_lt : b (i + 1) < x := (lt_C_iff_b_lt (i + 1) x).mp (hG₂_lt i hiG)
    have hn_pos : 0 < n := lt_trans (b_pos i) hnI.1
    have hn_lt : n < x := lt_trans hnI.2 hbi1_lt
    have hp_le_x : gapPrime i n ≤ x := by
      have h1 : (gapPrime i n) ^ 2 ≤ n := Nat.le_of_dvd hn_pos hpdvd
      have h2 : gapPrime i n ≤ (gapPrime i n) ^ 2 := by nlinarith
      omega
    refine ⟨gapPrime i n, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le_x, hp_prime⟩, hp_gt⟩, ?_⟩
    rw [mem_filter, mem_Ioo]
    exact ⟨⟨hn_pos, hn_lt⟩, hpdvd⟩
  have hcard_bound : ((G₂.biUnion U₂).card : ℝ) ≤ 6 * (x : ℝ) / ((Z : ℝ) * Real.log (Z : ℝ)) := by
    have h1 : (G₂.biUnion U₂).card ≤
        ∑ p ∈ (Nat.primesLE x).filter (Z < ·), ((Ioo 0 x).filter (p ^ 2 ∣ ·)).card :=
      (card_le_card hU₂_sub).trans card_biUnion_le
    have h2 : ((G₂.biUnion U₂).card : ℝ) ≤
        (x : ℝ) * ∑ p ∈ (Nat.primesLE x).filter (Z < ·), (1 : ℝ) / (p : ℝ) ^ 2 := by
      calc ((G₂.biUnion U₂).card : ℝ)
          ≤ ∑ p ∈ (Nat.primesLE x).filter (Z < ·), (((Ioo 0 x).filter (p ^ 2 ∣ ·)).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ p ∈ (Nat.primesLE x).filter (Z < ·), ((x / p ^ 2 : ℕ) : ℝ) := by
            apply sum_le_sum
            intro p hp
            have hp2 : 0 < p ^ 2 := by
              have := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
              positivity
            exact_mod_cast card_multiples_Ioo_zero_le x (p ^ 2) hp2
        _ ≤ ∑ p ∈ (Nat.primesLE x).filter (Z < ·), (x : ℝ) / (p : ℝ) ^ 2 := by
            apply sum_le_sum
            intro p _
            exact_mod_cast Nat.cast_div_le (α := ℝ) (m := x) (n := p ^ 2)
        _ = (x : ℝ) * ∑ p ∈ (Nat.primesLE x).filter (Z < ·), (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [mul_sum]
            apply sum_congr rfl
            intro p _
            ring
    have h3 := sum_primes_gt_inv_sq_le (Z := Z) (by omega) x
    calc ((G₂.biUnion U₂).card : ℝ)
        ≤ (x : ℝ) * (6 / ((Z : ℝ) * Real.log (Z : ℝ))) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = 6 * (x : ℝ) / ((Z : ℝ) * Real.log (Z : ℝ)) := by ring
  have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  calc ∑ i ∈ G₂, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2
      ≤ ∑ i ∈ G₂, 240 * (Z : ℝ) * ((U₂ i).card : ℝ) := sum_le_sum hterm
    _ = 240 * (Z : ℝ) * ∑ i ∈ G₂, ((U₂ i).card : ℝ) := by rw [← mul_sum]
    _ = 240 * (Z : ℝ) * ((G₂.biUnion U₂).card : ℝ) := by
        rw [card_biUnion hdisj, Nat.cast_sum]
    _ ≤ 240 * (Z : ℝ) * (6 * (x : ℝ) / ((Z : ℝ) * Real.log (Z : ℝ))) :=
        mul_le_mul_of_nonneg_left hcard_bound (by positivity)
    _ = 1440 * (x : ℝ) / Real.log (Z : ℝ) := by
        have hZne : (Z : ℝ) ≠ 0 := hZpos.ne'
        field_simp
        ring

private lemma two_mul_card_ordered_pairs_add (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter (fun q : ℕ × ℕ => q.1 < q.2)).card + S.card = S.card * S.card := by
  let ltSet := (S ×ˢ S).filter (fun q : ℕ × ℕ => q.1 < q.2)
  let eqSet := (S ×ˢ S).filter (fun q : ℕ × ℕ => q.1 = q.2)
  let gtSet := (S ×ˢ S).filter (fun q : ℕ × ℕ => q.2 < q.1)
  have heq_card : eqSet.card = S.card := by
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq
      rw [mem_filter, mem_product] at hq
      exact hq.1.1
    · intro q₁ hq₁ q₂ hq₂ h
      rw [mem_filter] at hq₁ hq₂
      exact Prod.ext h (hq₁.2.symm.trans (h.trans hq₂.2))
    · intro a ha
      exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hgt_card : gtSet.card = ltSet.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      rw [mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro q₁ _ q₂ _ h
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      exact Prod.ext h2 h1
    · intro q hq
      rw [mem_filter, mem_product] at hq
      exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have hunion : S ×ˢ S = ltSet ∪ (eqSet ∪ gtSet) := by
    ext ⟨a, c⟩
    simp only [ltSet, eqSet, gtSet, mem_union, mem_filter, mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a c with h1 | h2 | h3
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr (Or.inl ⟨h, h2⟩)
      · exact Or.inr (Or.inr ⟨h, h3⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint ltSet (eqSet ∪ gtSet) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [ltSet, eqSet, gtSet, mem_union, mem_filter] at h1 h2
    rcases h2 with h2 | h2 <;> omega
  have hd2 : Disjoint eqSet gtSet := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [eqSet, gtSet, mem_filter] at h1 h2
    omega
  have htot := congr_arg Finset.card hunion
  rw [card_product, card_union_of_disjoint hd1, card_union_of_disjoint hd2, heq_card, hgt_card] at htot
  change 2 * ltSet.card + S.card = S.card * S.card
  omega

/-- Single dyadic block bound for Type 1 gaps (`H ≤ L_i < 2H`). -/
private lemma type1_dyadic_block_bound {x Z H : ℕ} (hZ : 2 ≤ Z) (hH : 64 ≤ H)
    (G₁H : Finset ℕ)
    (hG_lt : ∀ i ∈ G₁H, i + 1 < C x)
    (hG_len : ∀ i ∈ G₁H, H ≤ gapLen i ∧ gapLen i < 2 * H)
    (hG_type1 : ∀ i ∈ G₁H, (gapLen i : ℝ) / 10 ≤
      (((gapUncovered i).filter (fun n => gapPrime i n ≤ Z)).card : ℝ)) :
    ∑ i ∈ G₁H, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤
      320000 * (x : ℝ) / (H : ℝ) +
      80000 * (H : ℝ) * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2 := by
  classical
  let U₁ : ℕ → Finset ℕ := fun i => (gapUncovered i).filter (fun n => gapPrime i n ≤ Z)
  let pairsOf : ℕ → Finset (ℕ × ℕ) := fun i =>
    (U₁ i ×ˢ U₁ i).filter (fun q : ℕ × ℕ => q.1 < q.2)
  have hpairs_lower : ∀ i ∈ G₁H, (H : ℝ) ^ 2 / 400 ≤ ((pairsOf i).card : ℝ) := by
    intro i hi
    have hL_ge : (H : ℝ) ≤ (gapLen i : ℝ) := by exact_mod_cast (hG_len i hi).1
    have hU_ge : (H : ℝ) / 10 ≤ ((U₁ i).card : ℝ) := by linarith [hG_type1 i hi]
    have hH64 : (64 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hid : 2 * ((pairsOf i).card : ℝ) + ((U₁ i).card : ℝ) =
        ((U₁ i).card : ℝ) * ((U₁ i).card : ℝ) := by
      exact_mod_cast two_mul_card_ordered_pairs_add (U₁ i)
    nlinarith
  have hpairs_disj : (G₁H : Set ℕ).PairwiseDisjoint pairsOf := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    rw [mem_filter, mem_product] at hqi hqj
    have h1 : q.1 ∈ gapInterval i := (mem_filter.mp (mem_filter.mp hqi.1.1).1).1
    have h2 : q.1 ∈ gapInterval j := (mem_filter.mp (mem_filter.mp hqj.1.1).1).1
    exact Finset.disjoint_left.mp (gapInterval_disjoint hij) h1 h2
  let P_H : Finset ℕ := (Nat.primesLE Z).filter (H / 5 < ·)
  let Triples : Finset (ℕ × ℕ × ℕ) :=
    (P_H ×ˢ (P_H ×ˢ Ioo 0 (2 * H))).filter (fun t => t.1 ≠ t.2.1)
  let Fiber : ℕ × ℕ × ℕ → Finset (ℕ × ℕ) := fun t =>
    ((range x).filter (fun n₁ => t.1 ^ 2 ∣ n₁ ∧ t.2.1 ^ 2 ∣ n₁ + t.2.2)).image
      (fun n₁ => (n₁, n₁ + t.2.2))
  have hcov : G₁H.biUnion pairsOf ⊆ Triples.biUnion Fiber := by
    intro q hq
    rw [mem_biUnion] at hq ⊢
    obtain ⟨i, hiG, hqp⟩ := hq
    rw [mem_filter, mem_product] at hqp
    obtain ⟨⟨hn1U, hn2U⟩, hlt12⟩ := hqp
    rw [mem_filter] at hn1U hn2U
    obtain ⟨hn1Unc, hp1_leZ⟩ := hn1U
    obtain ⟨hn2Unc, hp2_leZ⟩ := hn2U
    obtain ⟨hp1_pr, hp1_gt, hp1_dvd⟩ := gapPrime_spec hn1Unc
    obtain ⟨hp2_pr, hp2_gt, hp2_dvd⟩ := gapPrime_spec hn2Unc
    set p₁ := gapPrime i q.1
    set p₂ := gapPrime i q.2
    set d := q.2 - q.1
    have hL_bounds := hG_len i hiG
    have hH5_le : H / 5 ≤ gapLen i / 5 := Nat.div_le_div_right hL_bounds.1
    have hp1_mem : p₁ ∈ P_H :=
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp1_leZ, hp1_pr⟩, lt_of_le_of_lt hH5_le hp1_gt⟩
    have hp2_mem : p₂ ∈ P_H :=
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp2_leZ, hp2_pr⟩, lt_of_le_of_lt hH5_le hp2_gt⟩
    have hp_ne : p₁ ≠ p₂ := by
      intro heq
      have hqeq := gapPrime_injOn (by omega : 25 ≤ gapLen i) hn1Unc hn2Unc heq
      omega
    have hn1I : q.1 ∈ gapInterval i := (mem_filter.mp hn1Unc).1
    have hn2I : q.2 ∈ gapInterval i := (mem_filter.mp hn2Unc).1
    unfold gapInterval at hn1I hn2I
    rw [mem_Ioo] at hn1I hn2I
    have hd_mem : d ∈ Ioo 0 (2 * H) := by
      rw [mem_Ioo]
      unfold gapLen at hL_bounds
      omega
    refine ⟨(p₁, p₂, d), ?_, ?_⟩
    · rw [mem_filter, mem_product, mem_product]
      exact ⟨⟨hp1_mem, hp2_mem, hd_mem⟩, hp_ne⟩
    · rw [mem_image]
      refine ⟨q.1, ?_, ?_⟩
      · rw [mem_filter, mem_range]
        have hbi1_lt : b (i + 1) < x := (lt_C_iff_b_lt (i + 1) x).mp (hG_lt i hiG)
        have hq2_eq : q.1 + d = q.2 := by omega
        exact ⟨lt_trans hn1I.2 hbi1_lt, hp1_dvd, hq2_eq.symm ▸ hp2_dvd⟩
      · exact Prod.ext rfl (by dsimp only; omega)
  have hfiber_bound : ∀ t ∈ Triples,
      ((Fiber t).card : ℝ) ≤ (x : ℝ) / ((t.1 : ℝ) ^ 2 * (t.2.1 : ℝ) ^ 2) + 1 := by
    intro t ht
    rw [mem_filter, mem_product, mem_product] at ht
    obtain ⟨⟨hp1m, hp2m, _⟩, hne⟩ := ht
    have hp1 : Nat.Prime t.1 := (Nat.mem_primesLE.mp (mem_filter.mp hp1m).1).2
    have hp2 : Nat.Prime t.2.1 := (Nat.mem_primesLE.mp (mem_filter.mp hp2m).1).2
    have hcop : Nat.Coprime (t.1 ^ 2) (t.2.1 ^ 2) :=
      ((Nat.coprime_primes hp1 hp2).mpr hne).pow 2 2
    let S_t := (range x).filter (fun n₁ => t.1 ^ 2 ∣ n₁ ∧ t.2.1 ^ 2 ∣ n₁ + t.2.2)
    have hS_card : S_t.card ≤ x / (t.1 ^ 2 * t.2.1 ^ 2) + 1 := by
      have h := card_le_div_add_one_of_dvd_sub (S := S_t) (a := 0) (b := x) (d := t.1 ^ 2 * t.2.1 ^ 2)
        (fun n hn => ⟨Nat.zero_le n, le_of_lt (mem_range.mp (mem_filter.mp hn).1)⟩)
        (fun u hu v hv huv => by
          rw [mem_filter] at hu hv
          have hd1 : t.1 ^ 2 ∣ v - u := Nat.dvd_sub hv.2.1 hu.2.1
          have hd2 : t.2.1 ^ 2 ∣ v - u := by
            have heq : (v + t.2.2) - (u + t.2.2) = v - u := by omega
            rw [← heq]
            exact Nat.dvd_sub hv.2.2 hu.2.2
          exact hcop.mul_dvd_of_dvd_of_dvd hd1 hd2)
      simpa only [Nat.sub_zero] using h
    have hF_le : (Fiber t).card ≤ x / (t.1 ^ 2 * t.2.1 ^ 2) + 1 :=
      card_image_le.trans hS_card
    calc ((Fiber t).card : ℝ)
        ≤ ((x / (t.1 ^ 2 * t.2.1 ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hF_le
      _ ≤ (x : ℝ) / ((t.1 : ℝ) ^ 2 * (t.2.1 : ℝ) ^ 2) + 1 := by
          push_cast
          have : ((x / (t.1 ^ 2 * t.2.1 ^ 2) : ℕ) : ℝ) ≤
              (x : ℝ) / ((t.1 ^ 2 * t.2.1 ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.cast_div_le (α := ℝ) (m := x) (n := t.1 ^ 2 * t.2.1 ^ 2)
          push_cast at this
          linarith
  have hsum_PH : ∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 10 / (H : ℝ) := by
    have hsub : P_H ⊆ Icc (H / 5 + 1) Z := by
      intro p hp
      rw [mem_filter, Nat.mem_primesLE] at hp
      rw [mem_Icc]
      exact ⟨by omega, hp.1.1⟩
    have h1 : ∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ k ∈ Icc (H / 5 + 1) Z, (1 : ℝ) / (k : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ k ∈ Icc (H / 5 + 1) Z, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((H / 5 : ℕ) : ℝ) :=
      sum_inv_sq_Icc_le (H / 5) Z (by omega)
    have h3 : (1 : ℝ) / ((H / 5 : ℕ) : ℝ) ≤ 10 / (H : ℝ) := by
      have hpos1 : (0 : ℝ) < ((H / 5 : ℕ) : ℝ) := by exact_mod_cast (show 0 < H / 5 by omega)
      have hpos2 : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
      rw [div_le_div_iff₀ hpos1 hpos2]
      have hnat : H ≤ 10 * (H / 5) := by omega
      exact_mod_cast (show 1 * H ≤ 10 * (H / 5) by omega)
    exact h1.trans (h2.trans h3)
  have hcard_PH : (P_H.card : ℝ) ≤ 5 * (Z : ℝ) / Real.log (Z : ℝ) := by
    have h1 : P_H.card ≤ Nat.primeCounting Z := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card (filter_subset _ _)
    exact (by exact_mod_cast h1 : (P_H.card : ℝ) ≤ (Nat.primeCounting Z : ℝ)).trans
      (primeCounting_le_five_div_log hZ)
  have hTriples_sum : ((G₁H.biUnion pairsOf).card : ℝ) ≤
      200 * (x : ℝ) / (H : ℝ) +
      50 * (H : ℝ) * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2 := by
    have h1 : ((G₁H.biUnion pairsOf).card : ℝ) ≤ ∑ t ∈ Triples, ((Fiber t).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    have h2 : ∑ t ∈ Triples, ((Fiber t).card : ℝ) ≤
        ∑ t ∈ P_H ×ˢ (P_H ×ˢ Ioo 0 (2 * H)),
          ((x : ℝ) / ((t.1 : ℝ) ^ 2 * (t.2.1 : ℝ) ^ 2) + 1) := by
      calc ∑ t ∈ Triples, ((Fiber t).card : ℝ)
          ≤ ∑ t ∈ Triples, ((x : ℝ) / ((t.1 : ℝ) ^ 2 * (t.2.1 : ℝ) ^ 2) + 1) :=
            sum_le_sum hfiber_bound
        _ ≤ ∑ t ∈ P_H ×ˢ (P_H ×ˢ Ioo 0 (2 * H)),
              ((x : ℝ) / ((t.1 : ℝ) ^ 2 * (t.2.1 : ℝ) ^ 2) + 1) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have hprod_eval :
        ∑ t ∈ P_H ×ˢ (P_H ×ˢ Ioo 0 (2 * H)),
          ((x : ℝ) / ((t.1 : ℝ) ^ 2 * (t.2.1 : ℝ) ^ 2) + 1) =
        ((Ioo 0 (2 * H)).card : ℝ) *
          ((x : ℝ) * (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 + (P_H.card : ℝ) ^ 2) := by
      have hA : ∑ p₁ ∈ P_H, ∑ q ∈ P_H ×ˢ Ioo 0 (2 * H),
          (x : ℝ) / ((p₁ : ℝ) ^ 2 * (q.1 : ℝ) ^ 2) =
          ((Ioo 0 (2 * H)).card : ℝ) * ((x : ℝ) * (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2) := by
        simp_rw [sum_product, sum_const, nsmul_eq_mul]
        calc ∑ p₁ ∈ P_H, ∑ p₂ ∈ P_H,
              ((Ioo 0 (2 * H)).card : ℝ) * ((x : ℝ) / ((p₁ : ℝ) ^ 2 * (p₂ : ℝ) ^ 2))
            = ∑ p₁ ∈ P_H, (((Ioo 0 (2 * H)).card : ℝ) * (x : ℝ) * ((1 : ℝ) / (p₁ : ℝ) ^ 2)) *
                ∑ p₂ ∈ P_H, (1 : ℝ) / (p₂ : ℝ) ^ 2 := by
              apply sum_congr rfl
              intro p₁ _
              rw [mul_sum]
              apply sum_congr rfl
              intro p₂ _
              ring
          _ = (((Ioo 0 (2 * H)).card : ℝ) * (x : ℝ) * ∑ p₁ ∈ P_H, (1 : ℝ) / (p₁ : ℝ) ^ 2) *
                ∑ p₂ ∈ P_H, (1 : ℝ) / (p₂ : ℝ) ^ 2 := by
              rw [← sum_mul, ← mul_sum]
          _ = ((Ioo 0 (2 * H)).card : ℝ) * ((x : ℝ) * (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2) := by
              ring
      have hB : ∑ _p₁ ∈ P_H, ∑ _q ∈ P_H ×ˢ Ioo 0 (2 * H), (1 : ℝ) =
          ((Ioo 0 (2 * H)).card : ℝ) * (P_H.card : ℝ) ^ 2 := by
        simp only [sum_const, card_product, nsmul_eq_mul, mul_one, Nat.cast_mul]
        ring
      rw [sum_add_distrib, sum_product, sum_product, hA, hB]
      ring
    have hIoo_le : ((Ioo 0 (2 * H)).card : ℝ) ≤ 2 * (H : ℝ) := by
      have : (Ioo 0 (2 * H)).card ≤ 2 * H := by simp
      exact_mod_cast this
    have hsq1 : (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 ≤ (10 / (H : ℝ)) ^ 2 := by
      have hnn : 0 ≤ ∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2 := sum_nonneg (fun _ _ => by positivity)
      nlinarith
    have hsq2 : (P_H.card : ℝ) ^ 2 ≤ (5 * (Z : ℝ) / Real.log (Z : ℝ)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (P_H.card : ℝ) := by positivity
      nlinarith
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have h3 : ((Ioo 0 (2 * H)).card : ℝ) *
          ((x : ℝ) * (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 + (P_H.card : ℝ) ^ 2) ≤
        2 * (H : ℝ) * ((x : ℝ) * (10 / (H : ℝ)) ^ 2 + (5 * (Z : ℝ) / Real.log (Z : ℝ)) ^ 2) := by
      have hinner : (x : ℝ) * (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 + (P_H.card : ℝ) ^ 2 ≤
          (x : ℝ) * (10 / (H : ℝ)) ^ 2 + (5 * (Z : ℝ) / Real.log (Z : ℝ)) ^ 2 := by
        have hxnn : (0 : ℝ) ≤ (x : ℝ) := by positivity
        nlinarith
      have hnn_in : 0 ≤ (x : ℝ) * (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 + (P_H.card : ℝ) ^ 2 := by
        positivity
      have hnn_rhs : 0 ≤ (x : ℝ) * (10 / (H : ℝ)) ^ 2 + (5 * (Z : ℝ) / Real.log (Z : ℝ)) ^ 2 := by
        positivity
      nlinarith
    have h4 : 2 * (H : ℝ) * ((x : ℝ) * (10 / (H : ℝ)) ^ 2 + (5 * (Z : ℝ) / Real.log (Z : ℝ)) ^ 2) =
        200 * (x : ℝ) / (H : ℝ) + 50 * (H : ℝ) * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2 := by
      have hHne : (H : ℝ) ≠ 0 := hH_pos.ne'
      field_simp
      ring
    linarith
  have hlower : (G₁H.card : ℝ) * ((H : ℝ) ^ 2 / 400) ≤ ((G₁H.biUnion pairsOf).card : ℝ) := by
    rw [card_biUnion hpairs_disj, Nat.cast_sum]
    calc (G₁H.card : ℝ) * ((H : ℝ) ^ 2 / 400)
        = ∑ _i ∈ G₁H, ((H : ℝ) ^ 2 / 400) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ G₁H, ((pairsOf i).card : ℝ) := sum_le_sum hpairs_lower
  have hsum_gaps : ∑ i ∈ G₁H, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤
      (G₁H.card : ℝ) * (4 * (H : ℝ) ^ 2) := by
    calc ∑ i ∈ G₁H, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2
        ≤ ∑ _i ∈ G₁H, (4 * (H : ℝ) ^ 2) := by
          apply sum_le_sum
          intro i hi
          have hL_lt := (hG_len i hi).2
          have hbi := b_lt_b_succ i
          have hle : b (i + 1) - b i ≤ 2 * H := by unfold gapLen at hL_lt; omega
          have hleR : ((b (i + 1) - b i : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hle
          nlinarith
      _ = (G₁H.card : ℝ) * (4 * (H : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
  have hmul1 : (G₁H.card : ℝ) * (4 * (H : ℝ) ^ 2) =
      1600 * ((G₁H.card : ℝ) * ((H : ℝ) ^ 2 / 400)) := by ring
  have hmul2 : 1600 * (200 * (x : ℝ) / (H : ℝ) +
      50 * (H : ℝ) * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2) =
      320000 * (x : ℝ) / (H : ℝ) +
      80000 * (H : ℝ) * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2 := by ring
  linarith

private lemma sum_two_pow_Icc_le (m₀ M : ℕ) :
    ∑ m ∈ Icc m₀ M, ((2 : ℝ) ^ m) ≤ 2 * (2 : ℝ) ^ M := by
  have hsub : Icc m₀ M ⊆ range (M + 1) := by
    intro m hm
    rw [mem_Icc] at hm
    rw [mem_range]
    omega
  have h1 : ∑ m ∈ Icc m₀ M, ((2 : ℝ) ^ m) ≤ ∑ m ∈ range (M + 1), ((2 : ℝ) ^ m) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ m ∈ range (M + 1), ((2 : ℝ) ^ m) = (2 : ℝ) ^ (M + 1) - 1 := by
    have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (M + 1)
    rw [h]
    ring
  rw [h2, pow_succ] at h1
  linarith

private lemma sum_inv_two_pow_Icc_le (m₀ M : ℕ) :
    ∑ m ∈ Icc m₀ M, (1 : ℝ) / ((2 : ℝ) ^ m) ≤ 2 / ((2 : ℝ) ^ m₀) := by
  by_cases hle : m₀ ≤ M
  · have hbij : ∑ m ∈ Icc m₀ M, (1 : ℝ) / ((2 : ℝ) ^ m) =
        ∑ j ∈ range (M - m₀ + 1), (1 : ℝ) / ((2 : ℝ) ^ m₀) * ((1 : ℝ) / 2) ^ j := by
      refine Finset.sum_bij (fun m _ => m - m₀) ?_ ?_ ?_ ?_
      · intro m hm
        rw [mem_Icc] at hm
        rw [mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        rw [mem_Icc] at hm₁ hm₂
        omega
      · intro j hj
        rw [mem_range] at hj
        exact ⟨m₀ + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [mem_Icc] at hm
        have hm_eq : m = m₀ + (m - m₀) := by omega
        conv_lhs => rw [hm_eq, pow_add]
        rw [one_div_pow]
        ring
    rw [hbij, ← mul_sum]
    have hgeom := geom_sum_half_le_two (M - m₀ + 1)
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ m₀) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hgeom hnn
    have hring : (1 : ℝ) / ((2 : ℝ) ^ m₀) * 2 = 2 / ((2 : ℝ) ^ m₀) := by ring
    linarith
  · have hemp : Icc m₀ M = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hemp, sum_empty]
    positivity

/-- Total Type 1 contribution summed over all dyadic scales `H = 2^m` with `K = 2^{m₀} ≤ H ≤ 12Z`. -/
private lemma type1_sum_bound {x Z m₀ : ℕ} (hZ : 27000 ≤ Z) (hx1 : Z ^ 3 ≤ x)
    (hx2 : x < (Z + 1) ^ 3) (hm₀ : 6 ≤ m₀)
    (G₁ : Finset ℕ)
    (hG₁_lt : ∀ i ∈ G₁, i + 1 < C x)
    (hG₁_geK : ∀ i ∈ G₁, 2 ^ m₀ ≤ gapLen i)
    (hG₁_type1 : ∀ i ∈ G₁, (gapLen i : ℝ) / 10 ≤
      (((gapUncovered i).filter (fun n => gapPrime i n ≤ Z)).card : ℝ)) :
    ∑ i ∈ G₁, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤
      640000 * (x : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) +
      1920000 * (x : ℝ) / (Real.log (Z : ℝ)) ^ 2 := by
  classical
  let M₁ := Nat.log 2 (12 * Z)
  let block : ℕ → Finset ℕ := fun m =>
    G₁.filter (fun i => 2 ^ m ≤ gapLen i ∧ gapLen i < 2 * 2 ^ m)
  have hcov : G₁ ⊆ (Icc m₀ M₁).biUnion block := by
    intro i hi
    rw [mem_biUnion]
    have hi_lt : i < C x := lt_trans (Nat.lt_succ_self i) (hG₁_lt i hi)
    have hgap_le : b (i + 1) - b i ≤ 12 * Z := gap_le_twelve_mul_Z hZ hx2 hi_lt
    have hL_ge : 2 ^ m₀ ≤ gapLen i := hG₁_geK i hi
    have hL_pos : 0 < gapLen i := lt_of_lt_of_le (by positivity) hL_ge
    have hL_le : gapLen i ≤ 12 * Z := by unfold gapLen; omega
    let m := Nat.log 2 (gapLen i)
    refine ⟨m, ?_, ?_⟩
    · rw [mem_Icc]
      refine ⟨?_, Nat.log_mono_right hL_le⟩
      have h1 : m₀ = Nat.log 2 (2 ^ m₀) := (Nat.log_pow (by norm_num : 1 < 2) m₀).symm
      rw [h1]
      exact Nat.log_mono_right hL_ge
    · rw [mem_filter]
      refine ⟨hi, Nat.pow_log_le_self 2 (by omega), ?_⟩
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (gapLen i)
      rw [pow_succ'] at hlt
      exact hlt
  have h1 : ∑ i ∈ G₁, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤
      ∑ m ∈ Icc m₀ M₁, ∑ i ∈ block m, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 := by
    calc ∑ i ∈ G₁, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2
        ≤ ∑ i ∈ (Icc m₀ M₁).biUnion block, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ ∑ m ∈ Icc m₀ M₁, ∑ i ∈ block m, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 :=
          sum_biUnion_le_of_nonneg (fun _ => by positivity)
  have h2 : ∑ m ∈ Icc m₀ M₁, ∑ i ∈ block m, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤
      ∑ m ∈ Icc m₀ M₁, (320000 * (x : ℝ) / ((2 ^ m : ℕ) : ℝ) +
        80000 * ((2 ^ m : ℕ) : ℝ) * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2) := by
    apply sum_le_sum
    intro m hm
    rw [mem_Icc] at hm
    have h2m_ge : 64 ≤ 2 ^ m := by
      have : 2 ^ 6 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this
      exact this
    exact type1_dyadic_block_bound (by omega) h2m_ge (block m)
      (fun i hi => hG₁_lt i (mem_filter.mp hi).1)
      (fun i hi => (mem_filter.mp hi).2)
      (fun i hi => hG₁_type1 i (mem_filter.mp hi).1)
  rw [sum_add_distrib] at h2
  have hpart1 : ∑ m ∈ Icc m₀ M₁, 320000 * (x : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤
      640000 * (x : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) := by
    have heq : ∑ m ∈ Icc m₀ M₁, 320000 * (x : ℝ) / ((2 ^ m : ℕ) : ℝ) =
        320000 * (x : ℝ) * ∑ m ∈ Icc m₀ M₁, (1 : ℝ) / ((2 : ℝ) ^ m) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      push_cast
      ring
    rw [heq]
    have hsum := sum_inv_two_pow_Icc_le m₀ M₁
    have hnn : (0 : ℝ) ≤ 320000 * (x : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum hnn
    push_cast
    have hring : 320000 * (x : ℝ) * (2 / (2 : ℝ) ^ m₀) = 640000 * (x : ℝ) / (2 : ℝ) ^ m₀ := by ring
    linarith
  have hpart2 : ∑ m ∈ Icc m₀ M₁,
        80000 * ((2 ^ m : ℕ) : ℝ) * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2 ≤
      1920000 * (x : ℝ) / (Real.log (Z : ℝ)) ^ 2 := by
    have heq : ∑ m ∈ Icc m₀ M₁,
          80000 * ((2 ^ m : ℕ) : ℝ) * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2 =
        (80000 * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2) * ∑ m ∈ Icc m₀ M₁, ((2 : ℝ) ^ m) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      push_cast
      ring
    rw [heq]
    have hM1_le : ((2 ^ M₁ : ℕ) : ℝ) ≤ 12 * (Z : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 12 * Z ≠ 0)
    have hsum : ∑ m ∈ Icc m₀ M₁, ((2 : ℝ) ^ m) ≤ 24 * (Z : ℝ) := by
      have hs := sum_two_pow_Icc_le m₀ M₁
      push_cast at hM1_le
      linarith
    have hZ3_le : (Z : ℝ) ^ 3 ≤ (x : ℝ) := by exact_mod_cast hx1
    have hcoeff_nn : (0 : ℝ) ≤ 80000 * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2 := by positivity
    have hstep1 := mul_le_mul_of_nonneg_left hsum hcoeff_nn
    have hstep2 : (80000 * (Z : ℝ) ^ 2 / (Real.log (Z : ℝ)) ^ 2) * (24 * (Z : ℝ)) =
        1920000 * (Z : ℝ) ^ 3 / (Real.log (Z : ℝ)) ^ 2 := by ring
    have hstep3 : 1920000 * (Z : ℝ) ^ 3 / (Real.log (Z : ℝ)) ^ 2 ≤
        1920000 * (x : ℝ) / (Real.log (Z : ℝ)) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    linarith
  linarith

/-- Explicit uniform `L²` tail bound on `tailSq (2 ^ m₀) x / x`. -/
private lemma tailSq_bound_explicit {x Z m₀ : ℕ} (hZ : 27000 ≤ Z) (hx1 : Z ^ 3 ≤ x)
    (hx2 : x < (Z + 1) ^ 3) (hm₀ : 6 ≤ m₀) :
    tailSq (2 ^ m₀) x / (x : ℝ) ≤
      144 / (Z : ℝ) + 1440 / Real.log (Z : ℝ) +
      640000 / ((2 ^ m₀ : ℕ) : ℝ) + 1920000 / (Real.log (Z : ℝ)) ^ 2 := by
  classical
  set K := 2 ^ m₀
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have : 0 < x := by nlinarith
    exact_mod_cast this
  have hK64 : 64 ≤ K := by
    have : 2 ^ 6 ≤ 2 ^ m₀ := Nat.pow_le_pow_right (by norm_num) hm₀
    norm_num at this
    exact this
  let All := (range (C x)).filter (fun i => K < b (i + 1) - b i)
  let Last := All.filter (fun i => ¬ i + 1 < C x)
  let IntG := All.filter (fun i => i + 1 < C x)
  let G₁ := IntG.filter (fun i => (gapLen i : ℝ) / 10 ≤
      (((gapUncovered i).filter (fun n => gapPrime i n ≤ Z)).card : ℝ))
  let G₂ := IntG.filter (fun i => ¬ (gapLen i : ℝ) / 10 ≤
      (((gapUncovered i).filter (fun n => gapPrime i n ≤ Z)).card : ℝ))
  have hsplit : ∑ i ∈ All, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 =
      ∑ i ∈ Last, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 +
      ∑ i ∈ G₁, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 +
      ∑ i ∈ G₂, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 := by
    have h1 := (sum_filter_add_sum_filter_not All (fun i => i + 1 < C x)
      (f := fun i => ((b (i + 1) - b i : ℕ) : ℝ) ^ 2)).symm
    have h2 := (sum_filter_add_sum_filter_not IntG
      (fun i => (gapLen i : ℝ) / 10 ≤
        (((gapUncovered i).filter (fun n => gapPrime i n ≤ Z)).card : ℝ))
      (f := fun i => ((b (i + 1) - b i : ℕ) : ℝ) ^ 2)).symm
    linarith
  have hLast : ∑ i ∈ Last, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤ 144 * (x : ℝ) / (Z : ℝ) := by
    have hcard_le1 : Last.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      rw [mem_filter, mem_filter, mem_range] at hi hj
      omega
    have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
    have hZ3_le : (Z : ℝ) ^ 3 ≤ (x : ℝ) := by exact_mod_cast hx1
    have h144 : (12 * (Z : ℝ)) ^ 2 ≤ 144 * (x : ℝ) / (Z : ℝ) := by
      rw [le_div_iff₀ hZpos]
      nlinarith
    calc ∑ i ∈ Last, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2
        ≤ ∑ _i ∈ Last, (12 * (Z : ℝ)) ^ 2 := by
          apply sum_le_sum
          intro i hi
          have hi_lt : i < C x := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
          have hle : ((b (i + 1) - b i : ℕ) : ℝ) ≤ 12 * (Z : ℝ) := by
            exact_mod_cast gap_le_twelve_mul_Z hZ hx2 hi_lt
          nlinarith
      _ = (Last.card : ℝ) * (12 * (Z : ℝ)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * (12 * (Z : ℝ)) ^ 2 := by
          have hc : (Last.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
          nlinarith
      _ ≤ 144 * (x : ℝ) / (Z : ℝ) := by linarith
  have hG₁_bound : ∑ i ∈ G₁, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤
      640000 * (x : ℝ) / (K : ℝ) + 1920000 * (x : ℝ) / (Real.log (Z : ℝ)) ^ 2 := by
    apply type1_sum_bound hZ hx1 hx2 hm₀ G₁
    · intro i hi
      exact (mem_filter.mp (mem_filter.mp hi).1).2
    · intro i hi
      have hgt : K < b (i + 1) - b i := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
      unfold gapLen
      omega
    · intro i hi
      exact (mem_filter.mp hi).2
  have hG₂_bound : ∑ i ∈ G₂, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 ≤
      1440 * (x : ℝ) / Real.log (Z : ℝ) := by
    apply type2_sum_bound hZ hx2 G₂
    · intro i hi
      exact (mem_filter.mp (mem_filter.mp hi).1).2
    · intro i hi
      have hgt : K < b (i + 1) - b i := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
      unfold gapLen
      omega
    · intro i hi
      have hnot1 : ¬ (gapLen i : ℝ) / 10 ≤
          (((gapUncovered i).filter (fun n => gapPrime i n ≤ Z)).card : ℝ) :=
        (mem_filter.mp hi).2
      have htot := card_gapUncovered_ge (i := i)
      have hpart : ((gapUncovered i).filter (fun n => gapPrime i n ≤ Z)).card +
          ((gapUncovered i).filter (fun n => Z < gapPrime i n)).card =
          (gapUncovered i).card := by
        have heq : (gapUncovered i).filter (fun n => Z < gapPrime i n) =
            (gapUncovered i).filter (fun n => ¬ gapPrime i n ≤ Z) := by
          ext n
          simp only [mem_filter, not_le]
        rw [heq]
        exact card_filter_add_not (gapUncovered i) (fun n => gapPrime i n ≤ Z)
      have hpart_R : (((gapUncovered i).filter (fun n => gapPrime i n ≤ Z)).card : ℝ) +
          (((gapUncovered i).filter (fun n => Z < gapPrime i n)).card : ℝ) =
          ((gapUncovered i).card : ℝ) := by
        exact_mod_cast hpart
      linarith
  have htot : tailSq K x ≤
      (144 / (Z : ℝ) + 1440 / Real.log (Z : ℝ) +
       640000 / (K : ℝ) + 1920000 / (Real.log (Z : ℝ)) ^ 2) * (x : ℝ) := by
    have htail_eq : tailSq K x = ∑ i ∈ All, ((b (i + 1) - b i : ℕ) : ℝ) ^ 2 := rfl
    have hrhs : (144 / (Z : ℝ) + 1440 / Real.log (Z : ℝ) +
        640000 / (K : ℝ) + 1920000 / (Real.log (Z : ℝ)) ^ 2) * (x : ℝ) =
        144 * (x : ℝ) / (Z : ℝ) + 1440 * (x : ℝ) / Real.log (Z : ℝ) +
        640000 * (x : ℝ) / (K : ℝ) + 1920000 * (x : ℝ) / (Real.log (Z : ℝ)) ^ 2 := by
      ring
    linarith
  exact (div_le_iff₀ hx_pos).mpr htot

/-! ### Section 6: Final Cauchy Proofs for All `0 ≤ α ≤ 2` (Erdős 489 & Erdős 145) -/

private lemma exists_limit_gapSumRpow_div {α : ℝ} (hα : α ∈ Set.Icc 0 2) :
    ∃ L : ℝ, Tendsto (fun x : ℕ => gapSumRpow α x / (x : ℝ)) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m_raw, hm_raw⟩ := exists_nat_gt (5120000 / ε)
  let m₀ := max 6 m_raw
  have hm₀_ge6 : 6 ≤ m₀ := le_max_left 6 m_raw
  set K := 2 ^ m₀
  have hK_ge1 : 1 ≤ K := Nat.one_le_two_pow
  have hK_small : 640000 / (K : ℝ) < ε / 8 := by
    have hm_lt : 5120000 / ε < (m₀ : ℝ) :=
      lt_of_lt_of_le hm_raw (by exact_mod_cast le_max_right 6 m_raw)
    have hm_le_pow : (m₀ : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (le_of_lt (Nat.lt_two_pow_self (n := m₀)))
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    rw [div_lt_iff₀ hK_pos]
    have h2 := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hm_lt hm_le_pow)
    linarith
  -- Choose `N₀ ≥ 27000` so that the `Z`-dependent error terms are `< ε / 8`
  have hZ_tendsto : Tendsto (fun N : ℕ =>
      144 / (N : ℝ) + 1440 / Real.log (N : ℝ) + 1920000 / (Real.log (N : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hN
    have hlog2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog
    have h1 : Tendsto (fun N : ℕ => (144 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    have h2 : Tendsto (fun N : ℕ => (1440 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have h3 : Tendsto (fun N : ℕ => (1920000 : ℝ) / (Real.log (N : ℝ)) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog2
    simpa using (h1.add h2).add h3
  have hZ_ev : ∀ᶠ N : ℕ in atTop,
      144 / (N : ℝ) + 1440 / Real.log (N : ℝ) + 1920000 / (Real.log (N : ℝ)) ^ 2 < ε / 8 :=
    (tendsto_order.mp hZ_tendsto).2 (ε / 8) (by linarith)
  rw [Filter.eventually_atTop] at hZ_ev
  obtain ⟨N₁, hN₁⟩ := hZ_ev
  let N₀ := max 27000 N₁
  have htail_ev : ∀ x : ℕ, N₀ ^ 3 ≤ x → R_tail_rpow α K x / (x : ℝ) < ε / 4 := by
    intro x hx
    obtain ⟨Z, hZ1, hZ2⟩ := exists_cbrt_bounds x
    have hN₀_le_Z : N₀ ≤ Z := by
      by_contra hlt
      push Not at hlt
      have hpow : (Z + 1) ^ 3 ≤ N₀ ^ 3 := Nat.pow_le_pow_left hlt 3
      omega
    have hZ27 : 27000 ≤ Z := le_trans (le_max_left 27000 N₁) hN₀_le_Z
    have hZN1 : N₁ ≤ Z := le_trans (le_max_right 27000 N₁) hN₀_le_Z
    have hRle : R_tail_rpow α K x / (x : ℝ) ≤ tailSq K x / (x : ℝ) :=
      div_le_div_of_nonneg_right (R_tail_rpow_le_tailSq hα K x) (by positivity)
    have hexp := tailSq_bound_explicit hZ27 hZ1 hZ2 hm₀_ge6
    have hZerr := hN₁ Z hZN1
    linarith
  -- Convergence of the finite main sum `F_K(x) = ∑_{k < K} weightRpow α k * (N_pat k x / x)`
  choose δ hδ using exists_density_S_pat
  let F_K : ℕ → ℝ := fun x =>
    ∑ k ∈ range K, weightRpow α k * ((N_pat k x : ℝ) / (x : ℝ))
  let L_K : ℝ := ∑ k ∈ range K, weightRpow α k * δ k
  have hF_tendsto : Tendsto F_K atTop (𝓝 L_K) := by
    apply tendsto_finsetSum
    intro k _
    exact (hδ k).const_mul (weightRpow α k)
  have hF_ev : ∀ᶠ x : ℕ in atTop, |F_K x - L_K| < ε / 4 := by
    have hball := (Metric.tendsto_atTop.mp hF_tendsto) (ε / 4) (by linarith)
    rw [Filter.eventually_atTop]
    obtain ⟨X₂, hX₂⟩ := hball
    exact ⟨X₂, fun x hx => by simpa [Real.dist_eq] using hX₂ x hx⟩
  rw [Filter.eventually_atTop] at hF_ev
  obtain ⟨X₂, hX₂⟩ := hF_ev
  let X₀ := max (max 1 (N₀ ^ 3)) X₂
  refine ⟨X₀, fun x hx y hy => ?_⟩
  rw [Real.dist_eq]
  have hdecomp : ∀ z : ℕ, 1 ≤ z →
      gapSumRpow α z / (z : ℝ) = F_K z + R_tail_rpow α K z / (z : ℝ) := by
    intro z _
    rw [gapSumRpow_decomp α hK_ge1 z, add_div, sum_div]
    congr 1
    apply sum_congr rfl
    intro k _
    ring
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left 1 _) (le_max_left _ _)) hx
  have hy1 : 1 ≤ y := le_trans (le_trans (le_max_left 1 _) (le_max_left _ _)) hy
  have hxN : N₀ ^ 3 ≤ x := le_trans (le_trans (le_max_right 1 _) (le_max_left _ _)) hx
  have hyN : N₀ ^ 3 ≤ y := le_trans (le_trans (le_max_right 1 _) (le_max_left _ _)) hy
  have hx2 : X₂ ≤ x := le_trans (le_max_right _ _) hx
  have hy2 : X₂ ≤ y := le_trans (le_max_right _ _) hy
  rw [hdecomp x hx1, hdecomp y hy1]
  have hRx_nn : 0 ≤ R_tail_rpow α K x / (x : ℝ) :=
    div_nonneg (R_tail_rpow_nonneg hα.1 K x) (by positivity)
  have hRy_nn : 0 ≤ R_tail_rpow α K y / (y : ℝ) :=
    div_nonneg (R_tail_rpow_nonneg hα.1 K y) (by positivity)
  have hRx_lt : R_tail_rpow α K x / (x : ℝ) < ε / 4 := htail_ev x hxN
  have hRy_lt : R_tail_rpow α K y / (y : ℝ) < ε / 4 := htail_ev y hyN
  have hFx_lt : |F_K x - L_K| < ε / 4 := hX₂ x hx2
  have hFy_lt : |F_K y - L_K| < ε / 4 := hX₂ y hy2
  rw [abs_lt] at hFx_lt hFy_lt ⊢
  constructor <;> linarith

private lemma exists_limit_gapSumSq_div :
    ∃ L : ℝ, Tendsto (fun x : ℕ => Erdos489.GapSumSq sqPrimes x / (x : ℝ)) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_limit_gapSumRpow_div (α := 2) (by norm_num)
  refine ⟨L, hL.congr (fun x => ?_)⟩
  rw [gapSumSq_eq_gapSumRpow_two]

/-- There are infinitely many squarefree natural numbers. -/
lemma squarefree_infinite : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
  Nat.infinite_setOfPred_prime.mono (fun _ hp => hp.squarefree)

end Erdos489SquarefreeAux

namespace Erdos489

open Filter
open scoped Topology

/-- When $A = \{p^2 : p \textrm{ prime}\}$, $B$ is the set of squarefree numbers, and the
existence of this limit was proved by Erdős. This is the $\alpha = 2$ case of Erdős Problem 145. -/
theorem erdos_489.variants.squarefree :
    ∃ L : ℝ, Tendsto
      (fun x : ℕ => GapSumSq {n | ∃ p, Nat.Prime p ∧ n = p ^ 2} x / (x : ℝ))
      atTop (𝓝 L) :=
  Erdos489SquarefreeAux.exists_limit_gapSumSq_div

end Erdos489

/-- There are infinitely many squarefree natural numbers. -/
theorem Nat.squarefree_infinite : Set.Infinite { n : ℕ | Squarefree n } :=
  Set.Infinite.mono (fun _ hp ↦ hp.squarefree) Nat.infinite_setOfPred_prime

namespace Erdos145

open Filter
open scoped Topology

/-- Let $s_1 < s_2 < \cdots$ be the sequence of squarefree numbers. -/
noncomputable abbrev s (n : ℕ) : ℕ := Nat.nth Squarefree n

/-- Let $A(x)$ denote the set of indices $n$ for which $s_n \leq x$. -/
noncomputable abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (Nat.nth_injective Nat.squarefree_infinite).injOn

/--
Erdős [Er51] proved this for all $0\leq \alpha\leq 2$.

[Er51] Erdös, P., Some problems and results in elementary number theory.
  Publ. Math. Debrecen (1951), 103-109.
-/
theorem erdos_145.variants.le_two {α : ℝ} (hα : α ∈ Set.Icc 0 2) :
    ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) := by
  obtain ⟨β, hβ⟩ := Erdos489SquarefreeAux.exists_limit_gapSumRpow_div hα
  have hs_eq_b : ∀ n, s n = Erdos489SquarefreeAux.b n := by
    intro n
    unfold s Erdos489SquarefreeAux.b
    congr 1
    funext m
    exact propext (Erdos489SquarefreeAux.mem_B_iff_squarefree m).symm
  have hA_eq : ∀ x : ℝ, A x = Finset.range (Erdos489SquarefreeAux.C (⌊x⌋₊ + 1)) := by
    intro x
    ext n
    simp only [A, Finset.mem_preimage, Finset.mem_Icc, Finset.mem_range, hs_eq_b,
      Erdos489SquarefreeAux.lt_C_iff_b_lt]
    omega
  have hsum_eq : ∀ x : ℝ,
      ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α = Erdos489SquarefreeAux.gapSumRpow α (⌊x⌋₊ + 1) := by
    intro x
    rw [hA_eq x]
    unfold Erdos489SquarefreeAux.gapSumRpow
    apply Finset.sum_congr rfl
    intro n _
    rw [hs_eq_b (n + 1), hs_eq_b n, Nat.cast_sub (le_of_lt (Erdos489SquarefreeAux.b_lt_b_succ n))]
  have hfloor_top : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨(M : ℝ), fun x hx => ?_⟩
    have hM : M ≤ ⌊x⌋₊ := Nat.le_floor hx
    omega
  have hratio : Tendsto (fun x : ℝ => ((⌊x⌋₊ + 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
    have hupper : Tendsto (fun x : ℝ => (1 : ℝ) + 1 / x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      rw [one_le_div hx_pos]
      push_cast
      exact le_of_lt (Nat.lt_floor_add_one x)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x + 1 := by push_cast; linarith
      have h2 : (x + 1) / x = 1 + 1 / x := by field_simp
      rw [← h2]
      exact div_le_div_of_nonneg_right h1 hx_pos.le
  refine ⟨β, ?_⟩
  have hmul : Tendsto (fun x : ℝ =>
      (Erdos489SquarefreeAux.gapSumRpow α (⌊x⌋₊ + 1) / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) *
      (((⌊x⌋₊ + 1 : ℕ) : ℝ) / x)) atTop (𝓝 β) := by
    simpa using (hβ.comp hfloor_top).mul hratio
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [hsum_eq x]
  have hN_ne : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hx_ne : x ≠ 0 := by linarith
  field_simp

end Erdos145
