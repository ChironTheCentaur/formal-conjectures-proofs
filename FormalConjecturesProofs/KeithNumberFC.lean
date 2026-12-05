module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-!
# Keith numbers: the Klazar–Luca counting bound

Proof of `KeithNumber.klazar_luca_keith_counting_bound` from `formal-conjectures`
(`FormalConjectures/Wikipedia/KeithNumber.lean`): the number of base-10 Keith integers `N ≤ x`
is `O(x / √(log x))`.

The argument (our own route to Klazar–Luca, Theorem 1.2):

1. **Window identity.** Let `F = kbonacci k` be the `k`-step Fibonacci sequence with
   `F (k-1) = 1` and `F n = 0` below. For any window `w` of length `k` and `r ≥ 0`, the last entry
   after `r + 1` steps is `∑_{j<k} F (r + k - 1 - j) * (w.drop j).sum`.
   Hence a `k`-digit Keith integer `N` with digit sum `S` reached at index `n ≥ k` satisfies
   `F (n-1) * S ≤ N ≤ F n * S`, and `N = ∑_t d_t * c_t` where `c_t` is antitone in the digit
   position `t`, so the coefficients `10^t - c_t` are strictly increasing.
2. **Few indices.** `F` grows by a factor `≥ 3/2` per step, so when `4 S ≥ k` the index `n` lies
   in a window `[n₀, n₀ + 15]` depending only on `k`.
3. **Anticoncentration.** For an injective coefficient vector `e`, the number of digit vectors
   `d ∈ {0..9}^k` with `∑ e_t d_t = 0` is at most `2 · 5^k · C(k, k/2)` (split `d = 2q + r` and
   apply Sperner's theorem to the parity vector after flipping the signs), which is
   `≪ 10^k / √k`.
4. **Small digit sums** (`4 S < k`) are exponentially rare (a Chernoff bound with base `2`).
-/

@[expose] public section

namespace KeithNumber

/-- Advances the sliding $k$-term recurrence window by dropping its oldest entry and appending the
window sum. -/
def keithWindowStep (w : List ℕ) : List ℕ :=
  w.tail ++ [w.sum]

/-- Predicate asserting that $N \ge b$ in base $b \ge 2$ appears in the $k$-step recurrence seeded
by its base-$b$ digits (most-significant digit first). -/
def IsKeithNumberBase (b N : ℕ) : Prop :=
  2 ≤ b ∧ b ≤ N ∧
    ∃ m : ℕ, 1 ≤ m ∧ ((keithWindowStep^[m]) (Nat.digits b N).reverse).getLast? = some N

/-- Base-$10$ Keith integers (`OEIS A007629`), requiring $N \ge 10$ to exclude single-digit
integers. -/
abbrev IsKeithNumber : ℕ → Prop := IsKeithNumberBase 10

/-- `keithWindowStep` preserves the length of every nonempty window. -/
theorem keithWindowStep_length {w : List ℕ} (hw : w ≠ []) :
    (keithWindowStep w).length = w.length := by
  rcases w with _ | ⟨_, _⟩
  · exact False.elim (hw rfl)
  · simp [keithWindowStep]

open Finset

/-! ### The `k`-step Fibonacci sequence -/

/-- `kbonacci k n`: `0` for `n < k - 1`, `1` at `n = k - 1`, and afterwards the sum of the
previous `k` terms. -/
def kbonacci (k : ℕ) : ℕ → ℕ
  | n => if h : n < k then (if n + 1 = k then 1 else 0)
    else ∑ j : Fin k, kbonacci k (n - 1 - j)
decreasing_by have := j.isLt; omega

lemma kbonacci_of_lt {k n : ℕ} (h : n < k) : kbonacci k n = if n + 1 = k then 1 else 0 := by
  rw [kbonacci]
  simp [h]

lemma kbonacci_of_le {k n : ℕ} (h : k ≤ n) :
    kbonacci k n = ∑ j ∈ range k, kbonacci k (n - 1 - j) := by
  rw [kbonacci]
  simp only [show ¬ n < k by omega, ↓reduceDIte]
  exact Fin.sum_univ_eq_sum_range (fun j => kbonacci k (n - 1 - j)) k

lemma kbonacci_le_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : kbonacci k n ≤ kbonacci k (n + 1) := by
  by_cases h : n + 1 < k
  · rw [kbonacci_of_lt (by omega : n < k)]
    simp [show n + 1 ≠ k by omega]
  · rw [kbonacci_of_le (k := k) (n := n + 1) (by omega)]
    have h0 : kbonacci k n = kbonacci k (n + 1 - 1 - 0) := by simp
    rw [h0]
    exact Finset.single_le_sum (f := fun j => kbonacci k (n + 1 - 1 - j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))

lemma kbonacci_mono {k : ℕ} (hk : 1 ≤ k) : Monotone (kbonacci k) :=
  monotone_nat_of_le_succ (kbonacci_le_succ hk)

lemma kbonacci_pred_self {k : ℕ} (hk : 1 ≤ k) : kbonacci k (k - 1) = 1 := by
  rw [kbonacci_of_lt (by omega)]
  simp [show k - 1 + 1 = k by omega]

lemma kbonacci_growth {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    3 * kbonacci k n ≤ 2 * kbonacci k (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 := kbonacci_of_le (k := m + 2) (n := n + 1) (by omega)
  have h0 := kbonacci_of_le (k := m + 2) (n := n) hn
  rw [Finset.sum_range_succ'] at h1
  rw [Finset.sum_range_succ] at h0
  have hB : ∑ j ∈ range (m + 1), kbonacci (m + 2) (n + 1 - 1 - (j + 1)) =
      ∑ j ∈ range (m + 1), kbonacci (m + 2) (n - 1 - j) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    omega
  have hlast : kbonacci (m + 2) (n - 1 - (m + 1)) ≤
      ∑ j ∈ range (m + 1), kbonacci (m + 2) (n - 1 - j) := by
    calc kbonacci (m + 2) (n - 1 - (m + 1)) ≤ kbonacci (m + 2) (n - 1 - 0) :=
          kbonacci_mono (by omega) (by omega)
      _ ≤ _ := Finset.single_le_sum (f := fun j => kbonacci (m + 2) (n - 1 - j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have h00 : kbonacci (m + 2) (n + 1 - 1 - 0) = kbonacci (m + 2) n := by
    congr 1
  omega

lemma kbonacci_growth_pow {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (g : ℕ) :
    3 ^ g * kbonacci k n ≤ 2 ^ g * kbonacci k (n + g) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have := kbonacci_growth hk (show k ≤ n + g by omega)
    calc 3 ^ (g + 1) * kbonacci k n = 3 * (3 ^ g * kbonacci k n) := by ring
      _ ≤ 3 * (2 ^ g * kbonacci k (n + g)) := by gcongr
      _ = 2 ^ g * (3 * kbonacci k (n + g)) := by ring
      _ ≤ 2 ^ g * (2 * kbonacci k (n + g + 1)) := by gcongr
      _ = 2 ^ (g + 1) * kbonacci k (n + (g + 1)) := by rw [← add_assoc]; ring

/-! ### The window identity -/

lemma keithWindowStep_drop_sum (w : List ℕ) {j : ℕ} (hj : j < w.length) :
    ((keithWindowStep w).drop j).sum = (w.drop (j + 1)).sum + w.sum := by
  rcases w with _ | ⟨a, t⟩
  · simp at hj
  · simp only [keithWindowStep, List.tail_cons]
    rw [List.drop_append_of_le_length (by simp at hj; omega)]
    simp [List.sum_append]

lemma keith_last_eq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : ∀ w : List ℕ, w.length = k →
    ((keithWindowStep^[r + 1]) w).getLast? =
      some (∑ j ∈ range k, kbonacci k (r + k - 1 - j) * (w.drop j).sum) := by
  induction r with
  | zero =>
    intro w hw
    simp only [zero_add, Function.iterate_one, keithWindowStep, List.getLast?_concat]
    rw [Finset.sum_eq_single 0]
    · simp [kbonacci_pred_self hk]
    · intro j hj hj0
      rw [kbonacci_of_lt (by omega)]
      simp at hj
      simp
      intro h
      omega
    · intro h
      simp at h
      omega
  | succ r ih =>
    intro w hw
    have hne : w ≠ [] := by
      rintro rfl
      simp at hw
      omega
    rw [Function.iterate_succ_apply, ih (keithWindowStep w) (by rw [keithWindowStep_length hne, hw])]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hstep : ∀ j ∈ range (m + 1), kbonacci (m + 1) (r + (m + 1) - 1 - j) *
        ((keithWindowStep w).drop j).sum =
        kbonacci (m + 1) (r + (m + 1) - 1 - j) * (w.drop (j + 1)).sum +
          kbonacci (m + 1) (r + (m + 1) - 1 - j) * w.sum := by
      intro j hj
      rw [keithWindowStep_drop_sum w (by simp at hj; omega), mul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← kbonacci_of_le (show m + 1 ≤ r + (m + 1) by omega)]
    have hdrop : (w.drop (m + 1)).sum = 0 := by
      rw [List.drop_eq_nil_of_le (by omega)]
      simp
    have e1 : ∑ j ∈ range (m + 1), kbonacci (m + 1) (r + (m + 1) - 1 - j) * (w.drop (j + 1)).sum =
        ∑ j ∈ range m, kbonacci (m + 1) (r + (m + 1) - 1 - j) * (w.drop (j + 1)).sum := by
      rw [Finset.sum_range_succ, hdrop, mul_zero, add_zero]
    have e2 : ∑ j ∈ range (m + 1), kbonacci (m + 1) (r + 1 + (m + 1) - 1 - j) * (w.drop j).sum =
        ∑ j ∈ range m, kbonacci (m + 1) (r + (m + 1) - 1 - j) * (w.drop (j + 1)).sum +
          kbonacci (m + 1) (r + (m + 1)) * w.sum := by
      rw [Finset.sum_range_succ']
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        congr 2
        omega
      · simp only [List.drop_zero]
        congr 2
        omega
    rw [e1, e2]

lemma drop_sum_le (w : List ℕ) (j : ℕ) : (w.drop j).sum ≤ w.sum := by
  have := List.sum_take_add_sum_drop w j
  omega

lemma window_lower {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (w : List ℕ) :
    kbonacci k (n - 1) * w.sum ≤ ∑ j ∈ range k, kbonacci k (n - 1 - j) * (w.drop j).sum := by
  have := Finset.single_le_sum (f := fun j => kbonacci k (n - 1 - j) * (w.drop j).sum)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : 0 < k))
  simpa using this

lemma window_upper {k n : ℕ} (hn : k ≤ n) (w : List ℕ) :
    ∑ j ∈ range k, kbonacci k (n - 1 - j) * (w.drop j).sum ≤ kbonacci k n * w.sum := by
  rw [kbonacci_of_le hn, Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (drop_sum_le w j))

/-! ### Digits -/

/-- The base-10 digit of `N` at position `t` (least significant first). -/
def dg (N t : ℕ) : ℕ := N / 10 ^ t % 10

lemma dg_lt (N t : ℕ) : dg N t < 10 := Nat.mod_lt _ (by norm_num)

lemma take_sum_eq (l : List ℕ) (m : ℕ) : (l.take m).sum = ∑ t ∈ range m, l.getD t 0 := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [List.take_succ_cons, List.sum_cons, ih, Finset.sum_range_succ']
      simp [add_comm]

lemma digits_rev_drop_sum (N k j : ℕ) (hlen : (Nat.digits 10 N).length = k) :
    ((Nat.digits 10 N).reverse.drop j).sum = ∑ t ∈ range (k - j), dg N t := by
  rw [List.drop_reverse, List.sum_reverse, take_sum_eq, hlen]
  apply Finset.sum_congr rfl
  intro t _
  exact Nat.getD_digits N t (by norm_num)

lemma eq_sum_dg {N k : ℕ} (h : N < 10 ^ k) : N = ∑ t ∈ range k, dg N t * 10 ^ t := by
  have key : ∀ k, N % 10 ^ k = ∑ t ∈ range k, dg N t * 10 ^ t := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, Nat.mod_pow_succ]
      simp only [dg]
      ring
  rw [← key, Nat.mod_eq_of_lt h]

lemma digits_length_eq {N k : ℕ} (hk : 1 ≤ k) (hlo : 10 ^ (k - 1) ≤ N) (hhi : N < 10 ^ k) :
    (Nat.digits 10 N).length = k := by
  have h1 := (Nat.digits_length_le_iff (b := 10) (k := k) (by norm_num) N).2 hhi
  have h2 := (Nat.lt_digits_length_iff (b := 10) (k := k - 1) (by norm_num) N).2 hlo
  omega

lemma sum_swap (k : ℕ) (F g : ℕ → ℕ) :
    ∑ j ∈ range k, F j * ∑ t ∈ range (k - j), g t =
      ∑ t ∈ range k, g t * ∑ j ∈ range (k - t), F j := by
  have h1 : ∀ j ∈ range k, F j * ∑ t ∈ range (k - j), g t =
      ∑ t ∈ range k, if t + j < k then F j * g t else 0 := by
    intro j _
    rw [Finset.mul_sum, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have h2 : ∀ t ∈ range k, g t * ∑ j ∈ range (k - t), F j =
      ∑ j ∈ range k, if t + j < k then F j * g t else 0 := by
    intro t _
    rw [Finset.mul_sum, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => by ring)
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- The coefficient of digit `t` in the value reached at index `n`. -/
def coef (k n t : ℕ) : ℕ := ∑ j ∈ range (k - t), kbonacci k (n - 1 - j)

lemma keith_repr {N k : ℕ} (hk : 1 ≤ k) (hlo : 10 ^ (k - 1) ≤ N) (hhi : N < 10 ^ k)
    (hK : IsKeithNumber N) :
    ∃ n, k ≤ n ∧ N = ∑ t ∈ range k, dg N t * coef k n t ∧
      kbonacci k (n - 1) * (∑ t ∈ range k, dg N t) ≤ N ∧
      N ≤ kbonacci k n * ∑ t ∈ range k, dg N t := by
  obtain ⟨-, -, m, hm, hlast⟩ := hK
  have hlen := digits_length_eq hk hlo hhi
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [keith_last_eq hk r _ (by simp [hlen])] at hlast
  have hN := (Option.some.inj hlast).symm
  have hS : (Nat.digits 10 N).reverse.sum = ∑ t ∈ range k, dg N t := by
    have := digits_rev_drop_sum N k 0 hlen
    simpa using this
  refine ⟨r + k, by omega, ?_, ?_, ?_⟩
  · have hrw : ∀ j ∈ range k, kbonacci k (r + k - 1 - j) * ((Nat.digits 10 N).reverse.drop j).sum
        = kbonacci k (r + k - 1 - j) * ∑ t ∈ range (k - j), dg N t := by
      intro j _
      rw [digits_rev_drop_sum N k j hlen]
    conv_lhs => rw [hN]
    rw [Finset.sum_congr rfl hrw, sum_swap k (fun j => kbonacci k (r + k - 1 - j)) (dg N)]
    rfl
  · have := window_lower hk (r + k) (Nat.digits 10 N).reverse
    rw [hS] at this
    calc _ ≤ _ := this
      _ = N := hN.symm
  · have := window_upper (show k ≤ r + k by omega) (Nat.digits 10 N).reverse
    rw [hS] at this
    calc N = _ := hN
      _ ≤ _ := this

/-! ### Anticoncentration via Sperner -/

lemma centralBinom_sq_le (m : ℕ) : (Nat.centralBinom m) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    set c := Nat.centralBinom m
    set c' := Nat.centralBinom (m + 1)
    have hpoly : 16 * (m + 1) ^ 2 * (3 * m + 1) = 4 * (2 * m + 1) ^ 2 * (3 * m + 4) + 4 * m := by
      ring
    have key : (m + 1) ^ 2 * (c' ^ 2 * (3 * (m + 1) + 1)) ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * (c' ^ 2 * (3 * (m + 1) + 1))
          = ((m + 1) * c') ^ 2 * (3 * m + 4) := by ring
        _ = c ^ 2 * (4 * (2 * m + 1) ^ 2 * (3 * m + 4)) := by rw [h]; ring
        _ ≤ c ^ 2 * (16 * (m + 1) ^ 2 * (3 * m + 1)) := by
          apply Nat.mul_le_mul_left
          rw [hpoly]
          exact Nat.le_add_right _ _
        _ = (m + 1) ^ 2 * (16 * (c ^ 2 * (3 * m + 1))) := by ring
        _ ≤ (m + 1) ^ 2 * (16 * 16 ^ m) := by gcongr
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

lemma choose_half_sq_le (k : ℕ) : (k.choose (k / 2)) ^ 2 * (k + 1) ≤ 4 ^ k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h := centralBinom_sq_le m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    rw [show 2 * m / 2 = m by omega, show (4 : ℕ) ^ (2 * m) = 16 ^ m by
      rw [pow_mul]; norm_num]
    calc _ ≤ ((2 * m).choose m) ^ 2 * (3 * m + 1) := by gcongr; omega
      _ ≤ _ := h
  · have h := centralBinom_sq_le (m + 1)
    have hc : Nat.centralBinom (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
        Nat.choose_succ_succ]
      have : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        have := Nat.choose_symm_add (a := m) (b := m + 1)
        rw [show m + (m + 1) = 2 * m + 1 by ring] at this
        exact this.symm
      rw [this]
      ring
    rw [hc] at h
    rw [show (2 * m + 1) / 2 = m by omega]
    have h4 : (4 : ℕ) ^ (2 * m + 1) * 4 = 16 ^ (m + 1) := by
      rw [pow_succ, pow_mul, pow_succ]; norm_num; ring
    have : ((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1) * 4 ≤ 4 ^ (2 * m + 1) * 4 := by
      rw [h4]
      calc ((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1) * 4
          ≤ (2 * (2 * m + 1).choose m) ^ 2 * (3 * (m + 1) + 1) := by
            have : (2 * m + 1 + 1) ≤ (3 * (m + 1) + 1) := by omega
            calc ((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1) * 4
                = (2 * (2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1) := by ring
              _ ≤ _ := by gcongr
        _ ≤ _ := h
    omega

lemma lo_bound {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective e) :
    (univ.filter (fun d : Fin k → Fin 10 => ∑ t, e t * ((d t : ℕ) : ℤ) = 0)).card ≤
      2 * 5 ^ k * k.choose (k / 2) := by
  classical
  set Sol := univ.filter (fun d : Fin k → Fin 10 => ∑ t, e t * ((d t : ℕ) : ℤ) = 0) with hSol
  set Z : Finset (Fin k) := univ.filter (fun t => e t = 0) with hZ
  let κ : (Fin k → Fin 10) → (Fin k → ℕ) × Finset (Fin k) := fun d =>
    (fun t => (d t : ℕ) / 2, univ.filter (fun t => e t = 0 ∧ (d t : ℕ) % 2 = 1))
  let μ : (Fin k → Fin 10) → Finset (Fin k) := fun d =>
    univ.filter (fun t => e t ≠ 0 ∧ ((d t : ℕ) % 2 = 1 ↔ 0 < e t))
  have hZcard : Z.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact he (ha.trans hb.symm)
  have himg : (Sol.image κ).card ≤ 2 * 5 ^ k := by
    calc (Sol.image κ).card
        ≤ ((Fintype.piFinset fun _ : Fin k => range 5) ×ˢ Z.powerset).card := by
          apply Finset.card_le_card
          intro v hv
          obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hv
          simp only [κ, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range,
            Finset.mem_powerset]
          refine ⟨fun t => by have := (d t).isLt; omega, ?_⟩
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ht.1
      _ = 5 ^ k * 2 ^ Z.card := by
          simp [Finset.card_product, Fintype.card_piFinset, Finset.card_powerset]
      _ ≤ 5 ^ k * 2 ^ 1 := by gcongr
      _ = 2 * 5 ^ k := by ring
  -- the pieces of a digit
  have hsplit : ∀ x : ℕ, x = 2 * (x / 2) + x % 2 := fun x => (Nat.div_add_mod x 2).symm
  have hfib : ∀ v ∈ Sol.image κ, (Sol.filter (fun d => κ d = v)).card ≤ k.choose (k / 2) := by
    intro v _
    set Fv := Sol.filter (fun d => κ d = v) with hFv
    have hmem : ∀ d ∈ Fv, (∑ t, e t * ((d t : ℕ) : ℤ) = 0) ∧ κ d = v := by
      intro d hd
      simp only [hFv, hSol, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact hd
    -- parity facts from equal `κ`
    have hhalf : ∀ d₁ ∈ Fv, ∀ d₂ ∈ Fv, ∀ t, (d₁ t : ℕ) / 2 = (d₂ t : ℕ) / 2 := by
      intro d₁ h₁ d₂ h₂ t
      have := congrArg (fun p => p.1 t) ((hmem d₁ h₁).2.trans (hmem d₂ h₂).2.symm)
      simpa [κ] using this
    have hzero : ∀ d₁ ∈ Fv, ∀ d₂ ∈ Fv, ∀ t, e t = 0 → (d₁ t : ℕ) % 2 = (d₂ t : ℕ) % 2 := by
      intro d₁ h₁ d₂ h₂ t ht
      have hz := congrArg (fun p => t ∈ p.2) ((hmem d₁ h₁).2.trans (hmem d₂ h₂).2.symm)
      simp only [κ, Finset.mem_filter, Finset.mem_univ, true_and, ht] at hz
      have := Nat.mod_two_eq_zero_or_one (d₁ t : ℕ)
      have := Nat.mod_two_eq_zero_or_one (d₂ t : ℕ)
      simp only [eq_iff_iff] at hz
      omega
    have hinj : Set.InjOn μ (Fv : Set (Fin k → Fin 10)) := by
      intro d₁ h₁ d₂ h₂ hμ
      funext t
      apply Fin.ext
      have hh := hhalf d₁ h₁ d₂ h₂ t
      have hp : (d₁ t : ℕ) % 2 = (d₂ t : ℕ) % 2 := by
        by_cases ht : e t = 0
        · exact hzero d₁ h₁ d₂ h₂ t ht
        · have hm := congrArg (fun s => t ∈ s) hμ
          simp only [μ, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at hm
          have r1 := Nat.mod_two_eq_zero_or_one (d₁ t : ℕ)
          have r2 := Nat.mod_two_eq_zero_or_one (d₂ t : ℕ)
          by_cases hpos : 0 < e t
          · simp only [hpos, iff_true, ne_eq, ht, not_false_eq_true, true_and] at hm
            omega
          · simp only [hpos, iff_false, ne_eq, ht, not_false_eq_true, true_and] at hm
            omega
      rw [hsplit (d₁ t : ℕ), hsplit (d₂ t : ℕ), hh, hp]
    have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (Fv.image μ)) := by
      intro a ha b hb hab hsub
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨d₁, h₁, rfl⟩ := ha
      obtain ⟨d₂, h₂, rfl⟩ := hb
      apply hab
      -- the signed parity differences
      set δ : Fin k → ℤ := fun t =>
        e t * ((((d₂ t : ℕ) % 2 : ℕ) : ℤ) - (((d₁ t : ℕ) % 2 : ℕ) : ℤ)) with hδ
      have hdiff : ∀ t, ((d₂ t : ℕ) : ℤ) - ((d₁ t : ℕ) : ℤ) =
          (((d₂ t : ℕ) % 2 : ℕ) : ℤ) - (((d₁ t : ℕ) % 2 : ℕ) : ℤ) := by
        intro t
        have hh := hhalf d₁ h₁ d₂ h₂ t
        have e1 := hsplit (d₁ t : ℕ)
        have e2 := hsplit (d₂ t : ℕ)
        omega
      have hsum : ∑ t, δ t = 0 := by
        have h1 := (hmem d₁ h₁).1
        have h2 := (hmem d₂ h₂).1
        have : ∑ t, δ t = ∑ t, e t * ((d₂ t : ℕ) : ℤ) - ∑ t, e t * ((d₁ t : ℕ) : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro t _
          rw [hδ]
          simp only
          rw [← hdiff t]
          ring
        rw [this, h1, h2, sub_zero]
      have hnonneg : ∀ t ∈ univ, 0 ≤ δ t := by
        intro t _
        have hs := hsub
        have hm : t ∈ μ d₁ → t ∈ μ d₂ := fun h => hs h
        simp only [μ, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have r1 := Nat.mod_two_eq_zero_or_one (d₁ t : ℕ)
        have r2 := Nat.mod_two_eq_zero_or_one (d₂ t : ℕ)
        simp only [hδ]
        rcases lt_trichotomy (e t) 0 with hneg | hz | hpos
        · rcases r1 with r1 | r1
          · have := hm ⟨hneg.ne, by simp [r1, hneg.le.not_gt]⟩
            have : (d₂ t : ℕ) % 2 = 0 := by
              rcases r2 with r2 | r2
              · exact r2
              · simp [r2, hneg.le.not_gt] at this
            rw [this, r1]
            simp
          · rw [r1]
            rcases r2 with r2 | r2 <;> rw [r2] <;> push_cast <;> nlinarith
        · rw [hz]
          simp
        · rcases r1 with r1 | r1
          · rw [r1]
            rcases r2 with r2 | r2 <;> rw [r2] <;> push_cast <;> nlinarith
          · have := hm ⟨hpos.ne', by simp [r1, hpos]⟩
            have : (d₂ t : ℕ) % 2 = 1 := by
              rcases r2 with r2 | r2
              · simp [r2, hpos] at this
              · exact r2
            rw [this, r1]
            simp
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum
      ext t
      simp only [μ, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ht : e t = 0
      · simp [ht]
      · have h0 := hall t (Finset.mem_univ _)
        simp only [hδ, mul_eq_zero, ht, false_or, sub_eq_zero] at h0
        have : (d₂ t : ℕ) % 2 = (d₁ t : ℕ) % 2 := by exact_mod_cast h0
        rw [this]
    rw [← Finset.card_image_of_injOn hinj]
    simpa using hanti.sperner
  calc Sol.card ≤ k.choose (k / 2) * (Sol.image κ).card :=
        Finset.card_le_mul_card_image Sol _ hfib
    _ ≤ k.choose (k / 2) * (2 * 5 ^ k) := by gcongr
    _ = 2 * 5 ^ k * k.choose (k / 2) := by ring

/-! ### Small digit sums -/

lemma succ_sq_le_four_pow (k : ℕ) : (k + 1) ^ 2 ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h4 : (4 : ℕ) ^ (k + 1) = 4 * 4 ^ k := by ring
    rw [h4]
    have h5 : (k + 1 + 1) ^ 2 ≤ 4 * (k + 1) ^ 2 := by
      have : 4 * (k + 1) ^ 2 = (k + 1 + 1) ^ 2 + (3 * k * k + 4 * k) := by ring
      omega
    omega

lemma small_bound (k : ℕ) :
    (univ.filter (fun d : Fin k → Fin 10 => 4 * ∑ t, (d t : ℕ) < k)).card ^ 2 * (k + 1) ≤
      100 ^ k := by
  classical
  set A := univ.filter (fun d : Fin k → Fin 10 => 4 * ∑ t, (d t : ℕ) < k) with hA
  have htot : ∑ d : Fin k → Fin 10, ∏ t, 2 ^ (9 - (d t : ℕ)) = 1023 ^ k := by
    have := Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset (Fin 10)))
      (fun _ (j : Fin 10) => 2 ^ (9 - (j : ℕ)))
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [Fin.sum_univ_succ]
  have hlow : ∀ d ∈ A, 2 ^ (9 * k - k / 4) ≤ ∏ t, 2 ^ (9 - (d t : ℕ)) := by
    intro d hd
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [Finset.prod_pow_eq_pow_sum]
    apply Nat.pow_le_pow_right (by norm_num)
    have h9 : ∑ t, (9 - (d t : ℕ)) + ∑ t, (d t : ℕ) = 9 * k := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t : Fin k, 9 - (d t : ℕ) + (d t : ℕ) = 9 := fun t => by
        have := (d t).isLt; omega
      simp [this, mul_comm]
    omega
  have hcard : A.card * 2 ^ (9 * k - k / 4) ≤ 1023 ^ k := by
    rw [← htot]
    calc A.card * 2 ^ (9 * k - k / 4) = ∑ _d ∈ A, 2 ^ (9 * k - k / 4) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ A, ∏ t, 2 ^ (9 - (d t : ℕ)) := Finset.sum_le_sum hlow
      _ ≤ ∑ d : Fin k → Fin 10, ∏ t, 2 ^ (9 - (d t : ℕ)) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h4 : A.card ^ 4 * 2 ^ (35 * k) ≤ 1023 ^ (4 * k) := by
    calc A.card ^ 4 * 2 ^ (35 * k) ≤ A.card ^ 4 * 2 ^ (4 * (9 * k - k / 4)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = (A.card * 2 ^ (9 * k - k / 4)) ^ 4 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (1023 ^ k) ^ 4 := by gcongr
      _ = 1023 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have hsq : (A.card ^ 2 * (k + 1)) ^ 2 * 2 ^ (35 * k) ≤ (100 ^ k) ^ 2 * 2 ^ (35 * k) := by
    calc (A.card ^ 2 * (k + 1)) ^ 2 * 2 ^ (35 * k)
        = (A.card ^ 4 * 2 ^ (35 * k)) * (k + 1) ^ 2 := by ring
      _ ≤ 1023 ^ (4 * k) * 4 ^ k := Nat.mul_le_mul h4 (succ_sq_le_four_pow k)
      _ = (1023 ^ 4 * 4) ^ k := by rw [mul_pow, pow_mul]
      _ ≤ (10 ^ 4 * 2 ^ 35) ^ k := Nat.pow_le_pow_left (by norm_num) k
      _ = (100 ^ k) ^ 2 * 2 ^ (35 * k) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1
          rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul]
          ring_nf
      _ = _ := rfl
  have := Nat.le_of_mul_le_mul_right hsq (by positivity)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this

/-! ### Assembly -/

/-- The digit vector of `N` (least significant digit first). -/
def dvec (k N : ℕ) : Fin k → Fin 10 := fun t => ⟨dg N t, dg_lt N t⟩

/-- The coefficient vector of the Keith equation at index `n`: `10^t - coef k n t`. -/
def evec (k n : ℕ) : Fin k → ℤ := fun t => (10 : ℤ) ^ (t : ℕ) - (coef k n t : ℤ)

lemma coef_anti {k n t t' : ℕ} (h : t ≤ t') : coef k n t' ≤ coef k n t :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

lemma evec_injective (k n : ℕ) : Function.Injective (evec k n) := by
  apply StrictMono.injective
  intro a b hab
  simp only [evec]
  have h1 : (10 : ℤ) ^ (a : ℕ) < 10 ^ (b : ℕ) := pow_lt_pow_right₀ (by norm_num) hab
  have h2 : (coef k n b : ℤ) ≤ coef k n a := by exact_mod_cast coef_anti (le_of_lt hab)
  linarith

open Classical in
/-- The first index at which a `k`-digit number can be reached with digit sum at most `9k`. -/
noncomputable def n0 (k : ℕ) : ℕ :=
  if h : ∃ n, k ≤ n ∧ 10 ^ (k - 1) ≤ 9 * k * kbonacci k n then Nat.find h else 0

lemma index_window {k n₀ n : ℕ} (hk : 2 ≤ k) (hn₀ : k ≤ n₀)
    (h0 : 10 ^ (k - 1) ≤ 9 * k * kbonacci k n₀)
    (h1 : k * kbonacci k (n - 1) < 4 * 10 ^ k) : n ≤ n₀ + 15 := by
  by_contra hcon
  obtain ⟨g, hg⟩ : ∃ g, n - 1 = n₀ + 15 + g := ⟨n - 1 - n₀ - 15, by omega⟩
  have hgrow := kbonacci_growth_pow hk hn₀ (15 + g)
  rw [← add_assoc, ← hg] at hgrow
  have hk10 : 10 ^ k = 10 * 10 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hA : 3 ^ (15 + g) * 10 ^ (k - 1) ≤ 9 * 2 ^ (15 + g) * (k * kbonacci k (n - 1)) := by
    calc 3 ^ (15 + g) * 10 ^ (k - 1) ≤ 3 ^ (15 + g) * (9 * k * kbonacci k n₀) :=
          Nat.mul_le_mul_left _ h0
      _ = 9 * k * (3 ^ (15 + g) * kbonacci k n₀) := by ring
      _ ≤ 9 * k * (2 ^ (15 + g) * kbonacci k (n - 1)) := Nat.mul_le_mul_left _ hgrow
      _ = 9 * 2 ^ (15 + g) * (k * kbonacci k (n - 1)) := by ring
  have hB : 9 * 2 ^ (15 + g) * (k * kbonacci k (n - 1)) < 9 * 2 ^ (15 + g) * (4 * 10 ^ k) :=
    Nat.mul_lt_mul_of_pos_left h1 (by positivity)
  have hC : 360 * 2 ^ (15 + g) ≤ 3 ^ (15 + g) := by
    rw [pow_add, pow_add]
    have : 2 ^ g ≤ 3 ^ g := Nat.pow_le_pow_left (by norm_num) g
    calc 360 * (2 ^ 15 * 2 ^ g) = (360 * 2 ^ 15) * 2 ^ g := by ring
      _ ≤ 3 ^ 15 * 2 ^ g := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 3 ^ 15 * 3 ^ g := Nat.mul_le_mul_left _ this
  have : 360 * 2 ^ (15 + g) * 10 ^ (k - 1) < 360 * 2 ^ (15 + g) * 10 ^ (k - 1) := by
    calc 360 * 2 ^ (15 + g) * 10 ^ (k - 1) ≤ 3 ^ (15 + g) * 10 ^ (k - 1) :=
          Nat.mul_le_mul_right _ hC
      _ ≤ _ := hA
      _ < 9 * 2 ^ (15 + g) * (4 * 10 ^ k) := hB
      _ = 360 * 2 ^ (15 + g) * 10 ^ (k - 1) := by rw [hk10]; ring
  exact lt_irrefl _ this

/-- Digit vectors with small digit sum. -/
def smallSet (k : ℕ) : Finset (Fin k → Fin 10) :=
  univ.filter (fun d => 4 * ∑ t, (d t : ℕ) < k)

/-- Digit vectors solving the Keith equation at index `n`. -/
def solSet (k n : ℕ) : Finset (Fin k → Fin 10) :=
  univ.filter (fun d => ∑ t, evec k n t * ((d t : ℕ) : ℤ) = 0)

lemma keith_mem {k N : ℕ} (hk : 2 ≤ k) (hlo : 10 ^ (k - 1) ≤ N) (hhi : N < 10 ^ k)
    (hK : IsKeithNumber N) :
    dvec k N ∈ smallSet k ∪ (Icc (n0 k) (n0 k + 15)).biUnion (solSet k) := by
  classical
  obtain ⟨n, hkn, hrepr, hlow, hup⟩ := keith_repr (by omega) hlo hhi hK
  set S := ∑ t ∈ range k, dg N t with hSdef
  have hSfin : ∑ t : Fin k, ((dvec k N t : Fin 10) : ℕ) = S :=
    Fin.sum_univ_eq_sum_range (dg N) k
  by_cases hS : 4 * S < k
  · apply Finset.mem_union_left
    simp only [smallSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hSfin]
    exact hS
  · apply Finset.mem_union_right
    have hS9 : S ≤ 9 * k := by
      calc S ≤ ∑ _t ∈ range k, 9 := Finset.sum_le_sum (fun t _ => by have := dg_lt N t; omega)
        _ = 9 * k := by simp [mul_comm]
    have hex : ∃ n, k ≤ n ∧ 10 ^ (k - 1) ≤ 9 * k * kbonacci k n :=
      ⟨n, hkn, by
        calc 10 ^ (k - 1) ≤ N := hlo
          _ ≤ kbonacci k n * S := hup
          _ ≤ kbonacci k n * (9 * k) := Nat.mul_le_mul_left _ hS9
          _ = 9 * k * kbonacci k n := by ring⟩
    have hspec := Nat.find_spec hex
    have hmin : Nat.find hex ≤ n := Nat.find_min' hex ⟨hkn, by
        calc 10 ^ (k - 1) ≤ N := hlo
          _ ≤ kbonacci k n * S := hup
          _ ≤ kbonacci k n * (9 * k) := Nat.mul_le_mul_left _ hS9
          _ = 9 * k * kbonacci k n := by ring⟩
    have hn0 : n0 k = Nat.find hex := by
      unfold n0
      simp [hex]
    have h1 : k * kbonacci k (n - 1) < 4 * 10 ^ k := by
      calc k * kbonacci k (n - 1) ≤ 4 * S * kbonacci k (n - 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 4 * (kbonacci k (n - 1) * S) := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_left _ hlow
        _ < 4 * 10 ^ k := by omega
    have hwin := index_window hk hspec.1 hspec.2 h1
    rw [Finset.mem_biUnion]
    refine ⟨n, Finset.mem_Icc.2 ⟨by rw [hn0]; exact hmin, by rw [hn0]; exact hwin⟩, ?_⟩
    simp only [solSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfin : ∑ t : Fin k, evec k n t * ((dvec k N t : ℕ) : ℤ) =
        ∑ t ∈ range k, ((10 : ℤ) ^ t - (coef k n t : ℤ)) * (dg N t : ℤ) :=
      Fin.sum_univ_eq_sum_range (fun t => ((10 : ℤ) ^ t - (coef k n t : ℤ)) * (dg N t : ℤ)) k
    rw [hfin]
    simp only [sub_mul, Finset.sum_sub_distrib]
    have e1 : (N : ℤ) = ∑ t ∈ range k, (dg N t : ℤ) * 10 ^ t := by
      exact_mod_cast eq_sum_dg hhi
    have e2 : (N : ℤ) = ∑ t ∈ range k, (dg N t : ℤ) * (coef k n t : ℤ) := by
      exact_mod_cast hrepr
    have e1' : ∑ t ∈ range k, (10 : ℤ) ^ t * (dg N t : ℤ) = N := by
      rw [e1]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have e2' : ∑ t ∈ range k, (coef k n t : ℤ) * (dg N t : ℤ) = N := by
      rw [e2]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [e1', e2', sub_self]

open Classical in
/-- Number of `k`-digit Keith integers. -/
noncomputable def keithB (k : ℕ) : ℕ :=
  ((Ico (10 ^ (k - 1)) (10 ^ k)).filter IsKeithNumber).card

open Classical in
/-- Number of Keith integers below `10 ^ K`. -/
noncomputable def keithT (K : ℕ) : ℕ :=
  ((range (10 ^ K)).filter IsKeithNumber).card

lemma keithB_le {k : ℕ} (hk : 2 ≤ k) :
    keithB k ≤ (smallSet k).card + ∑ n ∈ Icc (n0 k) (n0 k + 15), (solSet k n).card := by
  classical
  unfold keithB
  calc _ ≤ (smallSet k ∪ (Icc (n0 k) (n0 k + 15)).biUnion (solSet k)).card := by
        apply Finset.card_le_card_of_injOn (dvec k)
        · intro N hN
          simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hN
          exact keith_mem hk hN.1.1 hN.1.2 hN.2
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ha hb
          rw [eq_sum_dg ha.1.2, eq_sum_dg hb.1.2]
          apply Finset.sum_congr rfl
          intro t ht
          have := congrArg (fun d : Fin k → Fin 10 => ((d ⟨t, Finset.mem_range.1 ht⟩ : ℕ))) hab
          simp only [dvec] at this
          rw [this]
    _ ≤ (smallSet k).card + ((Icc (n0 k) (n0 k + 15)).biUnion (solSet k)).card :=
        Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _

lemma real_bound {x c k : ℕ} (h : x ^ 2 * (k + 1) ≤ c ^ 2 * 100 ^ k) :
    (x : ℝ) ≤ c * 10 ^ k / √((k : ℝ) + 1) := by
  have hpos : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hpos]
  have h' : ((x : ℝ) * √((k : ℝ) + 1)) ^ 2 ≤ ((c : ℝ) * 10 ^ k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul]
    have : ((x ^ 2 * (k + 1) : ℕ) : ℝ) ≤ ((c ^ 2 * 100 ^ k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    calc (x : ℝ) ^ 2 * (k + 1) ≤ c ^ 2 * 100 ^ k := this
      _ = c ^ 2 * 10 ^ (k * 2) := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h'

lemma solSet_bound (k n : ℕ) : (solSet k n).card ^ 2 * (k + 1) ≤ 2 ^ 2 * 100 ^ k := by
  have h := lo_bound (evec k n) (evec_injective k n)
  have hc := choose_half_sq_le k
  calc (solSet k n).card ^ 2 * (k + 1) ≤ (2 * 5 ^ k * k.choose (k / 2)) ^ 2 * (k + 1) := by
        unfold solSet
        gcongr
    _ = 2 ^ 2 * (5 ^ k) ^ 2 * ((k.choose (k / 2)) ^ 2 * (k + 1)) := by ring
    _ ≤ 2 ^ 2 * (5 ^ k) ^ 2 * 4 ^ k := Nat.mul_le_mul_left _ hc
    _ = 2 ^ 2 * 100 ^ k := by
        rw [mul_assoc, ← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
        norm_num

lemma keithB_real (k : ℕ) : (keithB k : ℝ) ≤ 33 * 10 ^ k / √((k : ℝ) + 1) := by
  classical
  by_cases hk : k < 2
  · have : keithB k = 0 := by
      unfold keithB
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro N hN hK
      have h1 := (Finset.mem_Ico.1 hN).2
      have h2 : 10 ^ k ≤ 10 := by
        calc 10 ^ k ≤ 10 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 10 := by norm_num
      have := hK.2.1
      omega
    rw [this]
    simp only [Nat.cast_zero]
    positivity
  · have hk : 2 ≤ k := by omega
    have hB := keithB_le hk
    have hsm : ((smallSet k).card : ℝ) ≤ (1 : ℕ) * 10 ^ k / √((k : ℝ) + 1) :=
      real_bound (by simpa [smallSet] using small_bound k)
    have hsol : ∀ n, ((solSet k n).card : ℝ) ≤ (2 : ℕ) * 10 ^ k / √((k : ℝ) + 1) :=
      fun n => real_bound (solSet_bound k n)
    have hsum : (∑ n ∈ Icc (n0 k) (n0 k + 15), ((solSet k n).card : ℝ)) ≤
        16 * ((2 : ℕ) * 10 ^ k / √((k : ℝ) + 1)) := by
      calc _ ≤ ∑ _n ∈ Icc (n0 k) (n0 k + 15), ((2 : ℕ) * 10 ^ k / √((k : ℝ) + 1)) :=
            Finset.sum_le_sum (fun n _ => hsol n)
        _ = 16 * ((2 : ℕ) * 10 ^ k / √((k : ℝ) + 1)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
              show n0 k + 15 + 1 - n0 k = 16 by omega]
            norm_num
    have hBr : (keithB k : ℝ) ≤ (smallSet k).card +
        ∑ n ∈ Icc (n0 k) (n0 k + 15), ((solSet k n).card : ℝ) := by
      exact_mod_cast hB
    calc (keithB k : ℝ) ≤ _ := hBr
      _ ≤ (1 : ℕ) * 10 ^ k / √((k : ℝ) + 1) + 16 * ((2 : ℕ) * 10 ^ k / √((k : ℝ) + 1)) :=
          add_le_add hsm hsum
      _ = 33 * 10 ^ k / √((k : ℝ) + 1) := by push_cast; ring

lemma keithT_succ (K : ℕ) : keithT (K + 1) = keithT K + keithB (K + 1) := by
  classical
  unfold keithT keithB
  have hsplit : range (10 ^ (K + 1)) = range (10 ^ K) ∪ Ico (10 ^ K) (10 ^ (K + 1)) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))]
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
  · simp
  · apply Finset.disjoint_filter_filter
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive _ _ _

lemma keithT_real (K : ℕ) : (keithT K : ℝ) ≤ 66 * 10 ^ K / √((K : ℝ) + 1) := by
  induction K with
  | zero =>
    have : keithT 0 = 0 := by
      classical
      unfold keithT
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro N hN hK
      have := hK.2.1
      simp at hN
      omega
    rw [this]
    simp only [Nat.cast_zero]
    positivity
  | succ K ih =>
    rw [keithT_succ, Nat.cast_add]
    have hB := keithB_real (K + 1)
    have h1 : 0 < √((K : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 < √(((K + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hle : √(((K + 1 : ℕ) : ℝ) + 1) ≤ 5 * √((K : ℝ) + 1) := by
      calc √(((K + 1 : ℕ) : ℝ) + 1) ≤ √(5 ^ 2 * ((K : ℝ) + 1)) := by
            apply Real.sqrt_le_sqrt
            push_cast
            nlinarith
        _ = 5 * √((K : ℝ) + 1) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hstep : 66 * (10 : ℝ) ^ K / √((K : ℝ) + 1) ≤
        33 * 10 ^ (K + 1) / √(((K + 1 : ℕ) : ℝ) + 1) := by
      rw [div_le_div_iff₀ h1 h2]
      have : (0 : ℝ) ≤ 66 * 10 ^ K := by positivity
      calc 66 * (10 : ℝ) ^ K * √(((K + 1 : ℕ) : ℝ) + 1) ≤ 66 * 10 ^ K * (5 * √((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hle this
        _ = 33 * 10 ^ (K + 1) * √((K : ℝ) + 1) := by ring
    calc (keithT K : ℝ) + keithB (K + 1) ≤ 66 * 10 ^ K / √((K : ℝ) + 1) +
          33 * 10 ^ (K + 1) / √(((K + 1 : ℕ) : ℝ) + 1) := add_le_add ih hB
      _ ≤ 33 * 10 ^ (K + 1) / √(((K + 1 : ℕ) : ℝ) + 1) +
          33 * 10 ^ (K + 1) / √(((K + 1 : ℕ) : ℝ) + 1) := by gcongr
      _ = 66 * 10 ^ (K + 1) / √(((K + 1 : ℕ) : ℝ) + 1) := by ring

/--
Klazar–Luca counting bound (2007, Theorem 1.2): there exists a constant $C > 0$ such that for every
integer $x \ge 2$, the number of base-$10$ Keith integers at most $x$ satisfies
$$\#\{N \le x : N \text{ is a Keith number}\} \le \frac{C x}{\sqrt{\log x}}.$$
-/
theorem klazar_luca_keith_counting_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤
        C * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by
  refine ⟨1980, by norm_num, ?_⟩
  intro x hx
  classical
  set K := Nat.log 10 x + 1 with hKdef
  have hxK : x < 10 ^ K := Nat.lt_pow_succ_log_self (by norm_num) x
  have hKx : 10 ^ (K - 1) ≤ x := by
    simpa [hKdef] using Nat.pow_log_le_self 10 (by omega : x ≠ 0)
  have hcount : {N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard ≤ keithT K := by
    unfold keithT
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
    intro N hN
    simp only [Set.mem_ofPred_eq] at hN
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, hN.2⟩
  have hT := keithT_real K
  have h10 : (10 : ℝ) ^ K ≤ 10 * x := by
    have h : 10 ^ K = 10 * 10 ^ (K - 1) := by
      rw [hKdef, Nat.add_sub_cancel, pow_succ]
      ring
    have : 10 ^ K ≤ 10 * x := by
      rw [h]
      exact Nat.mul_le_mul_left _ hKx
    exact_mod_cast this
  have hlogpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hlog : Real.log x ≤ 9 * ((K : ℝ) + 1) := by
    have h1 : Real.log x < Real.log ((10 : ℝ) ^ K) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hxK)
    rw [Real.log_pow] at h1
    have h2 : Real.log 10 ≤ 9 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
      linarith
    have h3 : (K : ℝ) * Real.log 10 ≤ K * 9 := by gcongr
    nlinarith
  have hsqrt : √(Real.log x) ≤ 3 * √((K : ℝ) + 1) := by
    calc √(Real.log x) ≤ √(3 ^ 2 * ((K : ℝ) + 1)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 * √((K : ℝ) + 1) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsl : 0 < √(Real.log x) := Real.sqrt_pos.2 hlogpos
  have hsK : 0 < √((K : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  calc ({N : ℕ | N ≤ x ∧ IsKeithNumber N}.ncard : ℝ) ≤ keithT K := by exact_mod_cast hcount
    _ ≤ 66 * 10 ^ K / √((K : ℝ) + 1) := hT
    _ ≤ 66 * (10 * x) / √((K : ℝ) + 1) := by gcongr
    _ ≤ 1980 * x / √(Real.log x) := by
        rw [div_le_div_iff₀ hsK hsl]
        have : 0 ≤ 660 * (x : ℝ) := by positivity
        calc 66 * (10 * (x : ℝ)) * √(Real.log x) = 660 * x * √(Real.log x) := by ring
          _ ≤ 660 * x * (3 * √((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hsqrt this
          _ = 1980 * x * √((K : ℝ) + 1) := by ring
    _ = 1980 * ((x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by ring

end KeithNumber
