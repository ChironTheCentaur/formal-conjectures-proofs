module

public import Mathlib

/-!
# Erdős Problem 481 (Klarner)

*Reference:* [erdosproblems.com/481](https://www.erdosproblems.com/481);
[Kl82] Klarner, D. A., *A sufficient condition for certain semigroups to be free*. J. Algebra
(1982), 140-148; [KoTa22] Kolpakov, A. and Talambutsa, A., *On free semigroups of affine maps on
the real line*. Proc. Amer. Math. Soc. (2022), 2301-2307.

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/481.lean`, theorem `Erdos481.erdos_481`. The definition `T` and
the signature are copied verbatim (the `@[category]`/`@[AMS]` attributes are omitted).

## Proof

The harmonic-weight argument (credited on erdosproblems.com to K. Barreto; this Lean write-up is
our own). Write `A k = (T a b)^[k] [1]`, `C = ∑ 1/aᵢ > 1`, `B = ∑ bᵢ/aᵢ²` and
`W(A) = ∑_{x ∈ A} 1/x`.

* If some map is the identity (`aᵢ = 1`, `bᵢ = 0`), then `r ≥ 2` and for `j ≠ i` the value
  `aⱼ + bⱼ` occurs in `A 2` both as `fᵢ(fⱼ(1))` and as `fⱼ(fᵢ(1))`.
* Otherwise every map satisfies `fᵢ(x) ≥ x + 1`, so `min A k ≥ k + 1`. From
  `1/(ax+b) ≥ 1/(ax) - b/(ax)²` and `x ≥ k + 1` we get `W(A (k+1)) ≥ (C - B/(k+1)) W(A k)`, so
  `W` grows geometrically from some level on. If every `A k` were duplicate-free, it would be a set
  of positive integers below `D^k` (`D = ∑ (aᵢ + bᵢ)`), so `W(A k) ≤ H_{D^k} ≤ 1 + k log D`:
  linear growth, a contradiction.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos481

/--
For a finite sequence of $n$ (not necessarily distinct) integers $A = (x_1,\ldots,x_n)$, the
sequence `T a b A` of length $rn$ given by $(a_ix_j+b_i)_{1\leq j\leq n, 1\leq i\leq r}$.
-/
def T {r : ℕ} (a b : Fin r → ℕ) (A : List ℕ) : List ℕ :=
  (List.finRange r).flatMap (fun i : Fin r => A.map (fun x : ℕ => a i * x + b i))

namespace KlarnerProof

variable {r : ℕ} (a b : Fin r → ℕ)

lemma mem_T {A : List ℕ} {y : ℕ} : y ∈ T a b A ↔ ∃ i, ∃ x ∈ A, a i * x + b i = y := by
  simp [T]

/-- The harmonic weight of a list of naturals. -/
noncomputable def W (A : List ℕ) : ℝ := (A.map (fun x : ℕ => (1 : ℝ) / x)).sum

lemma W_T (A : List ℕ) :
    W (T a b A) = (A.map (fun x : ℕ => ∑ i, (1 : ℝ) / ((a i * x + b i : ℕ) : ℝ))).sum := by
  unfold W T
  rw [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  rw [← Fin.sum_univ_def]
  induction A with
  | nil => simp
  | cons x A ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, Function.comp_apply] at ih ⊢
    rw [ih]

/-- The elementary inequality behind the argument. -/
lemma key_ineq (α β x m : ℝ) (hα : 1 ≤ α) (hβ : 0 ≤ β) (hm : 0 < m) (hx : m ≤ x) :
    (1 / α - β / (α ^ 2 * m)) / x ≤ 1 / (α * x + β) := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hα0 : 0 < α := by linarith
  have hy : 0 < α * x := mul_pos hα0 hx0
  -- 1/(y+β) ≥ 1/y - β/y² and β/(α² x²) ≤ β/(α² m x)
  have h1 : 1 / (α * x) - β / (α * x) ^ 2 ≤ 1 / (α * x + β) := by
    rw [div_sub_div _ _ hy.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg β, mul_nonneg hβ hβ, mul_pos hy hy, mul_nonneg (mul_nonneg hβ hβ) hy.le]
  have h2 : β / (α * x) ^ 2 ≤ β / (α ^ 2 * m) / x := by
    rw [div_div, mul_pow]
    apply div_le_div_of_nonneg_left hβ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hx (le_of_lt (mul_pos (pow_pos hα0 2) hx0))]
  have h3 : (1 / α - β / (α ^ 2 * m)) / x = 1 / (α * x) - β / (α ^ 2 * m) / x := by
    rw [sub_div, div_div]
  linarith

variable {a b}

lemma iter_succ (k : ℕ) : (T a b)^[k + 1] [1] = T a b ((T a b)^[k] [1]) :=
  Function.iterate_succ_apply' _ _ _

/-- Every entry of every level is at least `1`. -/
lemma one_le (ha : ∀ i, 0 < a i) : ∀ k, ∀ x ∈ (T a b)^[k] [1], 1 ≤ x := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; omega
  | succ k ih =>
    intro y hy
    rw [iter_succ, mem_T] at hy
    obtain ⟨i, x, hx, rfl⟩ := hy
    have h1 := ih x hx
    have h2 := ha i
    nlinarith

/-- Without an identity map, `min A k ≥ k + 1`. -/
lemma succ_le (hg : ∀ i, 2 ≤ a i ∨ 1 ≤ b i) (ha : ∀ i, 0 < a i) :
    ∀ k, ∀ x ∈ (T a b)^[k] [1], k + 1 ≤ x := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; omega
  | succ k ih =>
    intro y hy
    rw [iter_succ, mem_T] at hy
    obtain ⟨i, x, hx, rfl⟩ := hy
    have h1 := ih x hx
    have h2 := ha i
    rcases hg i with h | h <;> nlinarith

/-- Every entry of `A k` is at most `D ^ k`. -/
lemma le_pow (ha : ∀ i, 0 < a i) (D : ℕ) (hD : ∀ i, a i + b i ≤ D) :
    ∀ k, ∀ x ∈ (T a b)^[k] [1], x ≤ D ^ k := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ k ih =>
    intro y hy
    rw [iter_succ, mem_T] at hy
    obtain ⟨i, x, hx, rfl⟩ := hy
    have h1 := ih x hx
    have h0 := one_le ha k x hx
    have h2 := hD i
    calc a i * x + b i ≤ (a i + b i) * x := by nlinarith
      _ ≤ D * D ^ k := Nat.mul_le_mul h2 h1
      _ = D ^ (k + 1) := by ring

lemma ne_nil (hr : 0 < r) : ∀ k, (T a b)^[k] [1] ≠ [] := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ih
    rw [iter_succ]
    exact List.ne_nil_of_mem ((mem_T a b).2 ⟨⟨0, hr⟩, x, hx, rfl⟩)

lemma W_pos {A : List ℕ} (hA : A ≠ []) (h1 : ∀ x ∈ A, 1 ≤ x) : 0 < W A := by
  unfold W
  apply List.sum_pos
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have : (1 : ℝ) ≤ x := by exact_mod_cast h1 x hx
    positivity
  · simpa using hA

/-- A duplicate-free list of integers in `[1, M]` has harmonic weight at most `1 + log M`. -/
lemma W_le_log {A : List ℕ} (hA : A.Nodup) (M : ℕ) (h : ∀ x ∈ A, 1 ≤ x ∧ x ≤ M) :
    W A ≤ 1 + Real.log M := by
  classical
  unfold W
  rw [← List.sum_toFinset _ hA]
  calc ∑ x ∈ A.toFinset, (1 : ℝ) / x ≤ ∑ x ∈ Finset.Icc 1 M, (1 : ℝ) / x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          have := h x (List.mem_toFinset.1 hx)
          simp [Finset.mem_Icc, this]
        · intro x _ _; positivity
    _ = (harmonic M : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

/-- The growth step: `W(T A) ≥ (C - B/m) W(A)` when every entry of `A` is at least `m`. -/
lemma W_step (ha : ∀ i, 0 < a i) (A : List ℕ) (m : ℝ) (hm : 0 < m) (hA : ∀ x ∈ A, m ≤ x) :
    (∑ i, (1 : ℝ) / a i - (∑ i, (b i : ℝ) / (a i : ℝ) ^ 2) / m) * W A ≤ W (T a b A) := by
  rw [W_T, W, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro x hx
  have hxm := hA x hx
  have key : ∀ i, (1 / (a i : ℝ) - (b i : ℝ) / ((a i : ℝ) ^ 2 * m)) / x ≤
      1 / ((a i * x + b i : ℕ) : ℝ) := by
    intro i
    have := key_ineq (a i) (b i) x m (by exact_mod_cast ha i) (by positivity) hm hxm
    push_cast
    exact this
  calc (∑ i, (1 : ℝ) / a i - (∑ i, (b i : ℝ) / (a i : ℝ) ^ 2) / m) * (1 / (x : ℝ))
      = ∑ i, (1 / (a i : ℝ) - (b i : ℝ) / ((a i : ℝ) ^ 2 * m)) / x := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_div]
        simp only [div_div]
        ring
    _ ≤ ∑ i, 1 / ((a i * x + b i : ℕ) : ℝ) := Finset.sum_le_sum fun i _ => key i

end KlarnerProof

open KlarnerProof in
theorem erdos_481 {r : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (hab : 1 < ∑ i, (1 : ℝ) / a i) :
    ∃ k, ¬ ((T a b)^[k] [1]).Nodup := by
  classical
  by_cases hid : ∃ i, a i = 1 ∧ b i = 0
  · -- An identity map: `A 2` repeats `fⱼ(1)`.
    obtain ⟨i, hai, hbi⟩ := hid
    have hj : ∃ j, j ≠ i := by
      by_contra hne
      push Not at hne
      have h1 : ∑ j, (1 : ℝ) / a j = 1 / a i :=
        Finset.sum_eq_single i (fun j _ hj => absurd (hne j) hj) (by simp)
      rw [h1, hai] at hab
      norm_num at hab
    obtain ⟨j, hji⟩ := hj
    refine ⟨2, fun hnd => ?_⟩
    have hy1 : a j * 1 + b j ∈ T a b [1] := (mem_T a b).2 ⟨j, 1, by simp, rfl⟩
    have hy0 : a i * 1 + b i ∈ T a b [1] := (mem_T a b).2 ⟨i, 1, by simp, rfl⟩
    rw [show (T a b)^[2] [1] = T a b (T a b [1]) from rfl] at hnd
    generalize T a b [1] = L at hnd hy0 hy1
    unfold T at hnd
    rw [List.nodup_flatMap] at hnd
    have hsymm : Std.Symm (Function.onFun List.Disjoint
        (fun i : Fin r => L.map (fun x : ℕ => a i * x + b i))) :=
      ⟨fun _ _ h => List.Disjoint.symm h⟩
    have hdisj := @List.Pairwise.forall _ _ _ hsymm hnd.2 i (List.mem_finRange i) j
      (List.mem_finRange j) hji.symm
    apply hdisj (a := a j * 1 + b j)
    · exact List.mem_map.2 ⟨_, hy1, by simp [hai, hbi]⟩
    · exact List.mem_map.2 ⟨_, hy0, by simp [hai, hbi]⟩
  · -- No identity map: harmonic weights grow geometrically but stay `O(k)`.
    push Not at hid
    have hg : ∀ i, 2 ≤ a i ∨ 1 ≤ b i := by
      intro i
      by_contra h
      push Not at h
      have := ha i
      exact hid i (by omega) (by omega)
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; norm_num at hab
      · exact h
    by_contra hall
    push Not at hall
    set C := ∑ i, (1 : ℝ) / a i with hCdef
    set B := ∑ i, (b i : ℝ) / (a i : ℝ) ^ 2 with hBdef
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
    obtain ⟨K, hK⟩ : ∃ K : ℕ, B / (C - 1) < K := exists_nat_gt _
    set c := C - B / ((K : ℝ) + 1) with hcdef
    have hc : 1 < c := by
      have hC1 : 0 < C - 1 := by linarith
      have hK1 : B < (C - 1) * ((K : ℝ) + 1) := by
        rw [div_lt_iff₀ hC1] at hK
        nlinarith
      have : B / ((K : ℝ) + 1) < C - 1 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    have hW0 : ∀ k, 0 < W ((T a b)^[k] [1]) := fun k =>
      W_pos (ne_nil hr k) (one_le ha k)
    have hstep : ∀ n : ℕ, c ^ n * W ((T a b)^[K] [1]) ≤ W ((T a b)^[K + n] [1]) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hm : (0 : ℝ) < (K + n : ℕ) + 1 := by positivity
        have hA : ∀ x ∈ (T a b)^[K + n] [1], ((K + n : ℕ) : ℝ) + 1 ≤ x := by
          intro x hx
          exact_mod_cast succ_le hg ha (K + n) x hx
        have h1 := W_step (b := b) ha ((T a b)^[K + n] [1]) _ hm hA
        rw [← iter_succ] at h1
        have hcle : c ≤ C - B / (((K + n : ℕ) : ℝ) + 1) := by
          have : B / (((K + n : ℕ) : ℝ) + 1) ≤ B / ((K : ℝ) + 1) := by
            apply div_le_div_of_nonneg_left hB (by positivity)
            push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          linarith
        have h2 : c * W ((T a b)^[K + n] [1]) ≤
            (C - B / (((K + n : ℕ) : ℝ) + 1)) * W ((T a b)^[K + n] [1]) :=
          mul_le_mul_of_nonneg_right hcle (hW0 _).le
        calc c ^ (n + 1) * W ((T a b)^[K] [1]) = c * (c ^ n * W ((T a b)^[K] [1])) := by ring
          _ ≤ c * W ((T a b)^[K + n] [1]) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ _ := h2
          _ ≤ W ((T a b)^[K + n + 1] [1]) := h1
    set D := ∑ i, (a i + b i) with hDdef
    have hD : ∀ i, a i + b i ≤ D := fun i =>
      Finset.single_le_sum (f := fun i => a i + b i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hD1 : 1 ≤ D := le_trans (ha ⟨0, hr⟩) (le_trans (Nat.le_add_right _ _) (hD ⟨0, hr⟩))
    set L := Real.log D with hLdef
    have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hD1)
    have hup : ∀ k, W ((T a b)^[k] [1]) ≤ 1 + k * L := by
      intro k
      have := W_le_log (hall k) (D ^ k) fun x hx => ⟨one_le ha k x hx, le_pow ha D hD k x hx⟩
      rw [Nat.cast_pow, Real.log_pow] at this
      exact this
    set w := W ((T a b)^[K] [1]) with hwdef
    have hw : 0 < w := hW0 K
    have hbound : ∀ n : ℕ, w ≤ (1 + K * L) * ((n : ℝ) ^ 0 / c ^ n) + L * ((n : ℝ) ^ 1 / c ^ n) := by
      intro n
      have hcn : 0 < c ^ n := pow_pos (by linarith) n
      have h1 := (hstep n).trans (hup (K + n))
      have h2 : w ≤ (1 + ((K + n : ℕ) : ℝ) * L) / c ^ n := by
        rw [le_div_iff₀ hcn]; linarith
      calc w ≤ (1 + ((K + n : ℕ) : ℝ) * L) / c ^ n := h2
        _ = _ := by push_cast; field_simp; ring
    have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 0 hc).const_mul (1 + K * L)).add
      ((tendsto_pow_const_div_const_pow_of_one_lt 1 hc).const_mul L)
    rw [mul_zero, mul_zero, add_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hw)).exists
    linarith [hbound n]

end Erdos481
