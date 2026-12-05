module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Erdős Problem 247: transcendence of `∑ 2^(-n_k)` under super-polynomial growth

Statement copied verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/247.lean`:

* `Erdos247.erdos_247.variants.strong_condition` (Erdős [Er57], Theorem 2; reported in [ErGr80]).

The open main problem `erdos_247` (hypothesis `limsup n_k / k = ∞` only) is **not** addressed.

*References:*
- [erdosproblems.com/247](https://www.erdosproblems.com/247)
- [Er57] Erdős, P., *On the irrationality of certain series*. Nederl. Akad. Wetensch. Proc. Ser. A
  60 = Indag. Math. 19 (1957), 212-219, Theorem 2 and Lemma 4.
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).

The method is Erdős's positivity argument from [Er57]; the paper itself was not reachable from our
environment, so the argument below is our own write-up of it, guided by the structural summary of
[Er57] in `plasma-ai/erdos` (`library/irrationality/erdos_1957_irrationality_certain_series`).
No code was reused.

## Proof outline

Let `α = ∑ 2^(-n_k)` and suppose `P(α) = 0` with `P = ∑_{j ≤ D} c_j X^j ∈ ℤ[X]`, `D ≥ 1`,
`c_D > 0`. Let `w_j(s)` be the number of `j`-tuples of terms of the sequence with sum `s`
(`w`, the `j`-fold convolution of the indicator `ind n`), so `α^j = ∑_s w_j(s) / 2^s` and
`P(α) = ∑_s e(s) / 2^s` with `e(s) = ∑_j c_j w_j(s) ∈ ℤ` (`hasSum_e`). Hence for every `m` the
tail `R_m = ∑_{s > m} e(s) 2^(m-s)` is an integer (`hasSum_tail`).

* **Positivity branch** (`positivity_branch`). If `s₀` is a sum of `D` terms, no sum of `≤ D`
  terms lies in `(s₀ - L, s₀)`, no sum of `< D` terms lies in `[s₀, q)` with `q > s₀ + L`, and
  `2^L` beats `(c_D + M) C_D (x+1)^D`, then `0 < R_{s₀-L} < 1`.
* **Liouville branch** (`liouville_branch`). If the sequence skips `(n_i, n_{i+1})` with
  `2 D n_i ≤ n_{i+1}` large, then `R_{D n_i} = -2^(D n_i) P(α_i)` (`α_i` the partial sum), a
  nonzero integer for large `i`, but `|R_{D n_i}| < 1`.
* **Finding the configuration** (`core`). Take `K` with `(K+1)^(4D) ≤ x = n_K` and
  `L ≈ (D+1) log₂ x`. Sums of `≤ D` terms in `[0, x]` number at most `(D+1)(K+1)^D`, so a walk
  (`walk`) finds a gap of length `g ≈ x / (D+1)(K+1)^D` in the sums of `< D` terms, starting at
  such a sum `u₁` of `r < D` terms. Let `n_i < L·N + 1 ≤ n_{i+1}`. If `D n_{i+1}` fits in the gap,
  `u₁ + (D - r) n_{i+1}` is a sum of `D` terms inside it, and a second walk down from it finds
  `s₀` for the positivity branch; otherwise the sequence skips `(n_i, n_{i+1})` and the
  Liouville branch applies. The bookkeeping uses only `(K+1)^(4D) ≤ n_K` for one `D` and
  `(log x)^2 = o(x)`.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos247.TranscendenceFC

/-- `w d j s`: the `j`-fold convolution power of `d` at `s`. For `d` the indicator of a set `S`,
it counts the `j`-tuples of elements of `S` with sum `s`. -/
def w (d : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => if s = 0 then 1 else 0
  | j + 1, s => ∑ a ∈ range (s + 1), d a * w d j (s - a)

lemma w_zero (d : ℕ → ℕ) (s : ℕ) : w d 0 s = if s = 0 then 1 else 0 := rfl

lemma w_succ (d : ℕ → ℕ) (j s : ℕ) :
    w d (j + 1) s = ∑ a ∈ range (s + 1), d a * w d j (s - a) := rfl

lemma w_le (d : ℕ → ℕ) (hd : ∀ a, d a ≤ 1) (j s : ℕ) : w d j s ≤ (s + 1) ^ j := by
  induction j generalizing s with
  | zero => simp only [w_zero, pow_zero]; split_ifs <;> omega
  | succ j ih =>
    rw [w_succ]
    calc ∑ a ∈ range (s + 1), d a * w d j (s - a)
        ≤ ∑ _a ∈ range (s + 1), (s + 1) ^ j := by
          apply sum_le_sum
          intro a ha
          have h1 := ih (s - a)
          have h2 : (s - a + 1) ^ j ≤ (s + 1) ^ j := Nat.pow_le_pow_left (by omega) _
          calc d a * w d j (s - a) ≤ 1 * w d j (s - a) := Nat.mul_le_mul_right _ (hd a)
            _ ≤ (s + 1) ^ j := by rw [one_mul]; exact h1.trans h2
      _ = (s + 1) ^ (j + 1) := by rw [sum_const, card_range, smul_eq_mul, pow_succ, mul_comm]

/-- positivity propagates: adding an element of the support to a `j`-sum gives a `(j+1)`-sum. -/
lemma w_pos_succ (d : ℕ → ℕ) {j s a : ℕ} (hs : 0 < w d j s) (ha : 0 < d a) :
    0 < w d (j + 1) (s + a) := by
  rw [w_succ]
  apply lt_of_lt_of_le _ (single_le_sum (f := fun b => d b * w d j (s + a - b))
    (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega : a < s + a + 1)))
  simp only [Nat.add_sub_cancel]
  exact Nat.mul_pos ha hs

lemma w_pos_add_mul (d : ℕ → ℕ) {j s a : ℕ} (hs : 0 < w d j s) (ha : 0 < d a) (k : ℕ) :
    0 < w d (j + k) (s + k * a) := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    have := w_pos_succ d ih ha
    rw [show j + (k + 1) = j + k + 1 by ring, show s + (k + 1) * a = s + k * a + a by ring]
    exact this

/-- `w d j s` only depends on `d` on `[0, s]`. -/
lemma w_congr {d d' : ℕ → ℕ} (j s : ℕ) (h : ∀ a ≤ s, d a = d' a) : w d j s = w d' j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [w_succ, w_succ]
    apply sum_congr rfl
    intro a ha
    rw [mem_range] at ha
    rw [h a (by omega), ih (s - a) (fun b hb => h b (by omega))]

/-- if `d` vanishes above `b`, then `w d j` vanishes above `j * b`. -/
lemma w_eq_zero_of_gt {d : ℕ → ℕ} {b : ℕ} (hd : ∀ a, b < a → d a = 0) (j s : ℕ)
    (hs : j * b < s) : w d j s = 0 := by
  induction j generalizing s with
  | zero => simp only [w_zero]; split_ifs <;> omega
  | succ j ih =>
    rw [w_succ]
    apply sum_eq_zero
    intro a ha
    by_cases hab : b < a
    · rw [hd a hab, zero_mul]
    · have : j * b < s - a := by
        rw [mem_range] at ha
        have : (j + 1) * b = j * b + b := by ring
        omega
      rw [ih (s - a) this, mul_zero]

/-- total mass of `w d j` on `[0, x]` is at most `(mass of d on [0,x])^j`. -/
lemma sum_w_le (d : ℕ → ℕ) (j x : ℕ) :
    ∑ s ∈ range (x + 1), w d j s ≤ (∑ a ∈ range (x + 1), d a) ^ j := by
  induction j with
  | zero =>
    simp only [w_zero, pow_zero]
    rw [sum_ite_eq' (range (x + 1)) 0 (fun _ => 1)]
    simp
  | succ j ih =>
    simp only [w_succ]
    rw [sum_comm' (t' := range (x + 1)) (s' := fun a => Ico a (x + 1))]
    · calc ∑ a ∈ range (x + 1), ∑ s ∈ Ico a (x + 1), d a * w d j (s - a)
          ≤ ∑ a ∈ range (x + 1), d a * (∑ a ∈ range (x + 1), d a) ^ j := by
            apply sum_le_sum
            intro a ha
            rw [← mul_sum]
            apply Nat.mul_le_mul_left
            rw [sum_Ico_eq_sum_range]
            simp only [Nat.add_sub_cancel_left]
            refine le_trans ?_ ih
            apply sum_le_sum_of_subset
            intro b hb
            simp only [mem_range] at hb ⊢
            omega
        _ = (∑ a ∈ range (x + 1), d a) ^ (j + 1) := by rw [← sum_mul, pow_succ, mul_comm]
    · intro s a
      simp only [mem_range, mem_Ico]
      omega

lemma card_support_le (d : ℕ → ℕ) (j x : ℕ) :
    ((range (x + 1)).filter (fun s => 0 < w d j s)).card ≤
      (∑ a ∈ range (x + 1), d a) ^ j := by
  refine le_trans ?_ (sum_w_le d j x)
  rw [card_eq_sum_ones]
  calc ∑ s ∈ (range (x + 1)).filter (fun s => 0 < w d j s), 1
      ≤ ∑ s ∈ (range (x + 1)).filter (fun s => 0 < w d j s), w d j s := by
        apply sum_le_sum; intro s hs; rw [mem_filter] at hs; omega
    _ ≤ ∑ s ∈ range (x + 1), w d j s := sum_le_sum_of_subset (filter_subset _ _)


/-! ## Analytic part -/

lemma summable_poly_geom (D : ℕ) : Summable (fun u : ℕ => ((u : ℝ) + 1) ^ D / 2 ^ u) := by
  have h := (summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) D (r := 1 / 2) (by norm_num))
  refine (h.mul_left 2).congr ?_
  intro u
  push_cast
  rw [div_pow, one_pow, pow_succ]
  field_simp

/-- the constant `C_D = ∑ (u+1)^D / 2^u`. -/
noncomputable def CD (D : ℕ) : ℝ := ∑' u : ℕ, ((u : ℝ) + 1) ^ D / 2 ^ u

lemma CD_pos (D : ℕ) : 0 < CD D := by
  unfold CD
  refine lt_of_lt_of_le ?_ ((summable_poly_geom D).le_tsum 0 (fun u _ => by positivity))
  norm_num

lemma summable_w (d : ℕ → ℕ) (hd : ∀ a, d a ≤ 1) (j : ℕ) :
    Summable (fun s : ℕ => (w d j s : ℝ) / 2 ^ s) := by
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_) (summable_poly_geom j)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast w_le d hd j s

/-- the real number `∑ d(a) / 2^a`. -/
noncomputable def A (d : ℕ → ℕ) : ℝ := ∑' a : ℕ, (d a : ℝ) / 2 ^ a

lemma hasSum_w (d : ℕ → ℕ) (hd : ∀ a, d a ≤ 1) (j : ℕ) :
    HasSum (fun s : ℕ => (w d j s : ℝ) / 2 ^ s) (A d ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    have : (fun s : ℕ => (w d 0 s : ℝ) / 2 ^ s) = fun s => if s = 0 then 1 else 0 := by
      funext s; rw [w_zero]; split_ifs with h <;> simp [h]
    rw [this]
    exact hasSum_ite_eq 0 1
  | succ j ih =>
    have h1 := summable_w d hd 0
    have hA : Summable (fun a : ℕ => (d a : ℝ) / 2 ^ a) := by
      refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_) (summable_poly_geom 0)
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := hd s; simp only [pow_zero]; exact_mod_cast this
    have hW := summable_w d hd j
    have key := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (f := fun a : ℕ => (d a : ℝ) / 2 ^ a) (g := fun s : ℕ => (w d j s : ℝ) / 2 ^ s)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg] using hA)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg] using hW)
    have hconv : ∀ n : ℕ, ∑ k ∈ range (n + 1), (d k : ℝ) / 2 ^ k * ((w d j (n - k) : ℝ) / 2 ^ (n - k))
        = (w d (j + 1) n : ℝ) / 2 ^ n := by
      intro n
      rw [w_succ]; push_cast
      rw [sum_div]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      have : (2 : ℝ) ^ n = 2 ^ k * 2 ^ (n - k) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    simp only [hconv] at key
    rw [pow_succ', ← ih.tsum_eq]
    unfold A
    rw [key]
    exact (summable_w d hd (j + 1)).hasSum

/-- the coefficient sequence of `P(α) = ∑ e(s) / 2^s`. -/
def e (d : ℕ → ℕ) (c : ℕ → ℤ) (D : ℕ) (s : ℕ) : ℤ := ∑ j ∈ range (D + 1), c j * w d j s

lemma hasSum_e (d : ℕ → ℕ) (hd : ∀ a, d a ≤ 1) (c : ℕ → ℤ) (D : ℕ) :
    HasSum (fun s : ℕ => (e d c D s : ℝ) / 2 ^ s) (∑ j ∈ range (D + 1), (c j : ℝ) * A d ^ j) := by
  have := hasSum_sum (s := range (D + 1))
    (fun j _ => (hasSum_w d hd j).mul_left (c j : ℝ))
  convert this using 1
  funext s
  unfold e; push_cast
  rw [sum_div]
  apply sum_congr rfl; intro j _; ring

lemma hasSum_tail (d : ℕ → ℕ) (hd : ∀ a, d a ≤ 1) (c : ℕ → ℤ) (D : ℕ)
    (h0 : ∑ j ∈ range (D + 1), (c j : ℝ) * A d ^ j = 0) (m : ℕ) :
    HasSum (fun u : ℕ => (e d c D (u + (m + 1)) : ℝ) / 2 ^ (u + 1))
      (((-(∑ s ∈ range (m + 1), e d c D s * 2 ^ (m - s)) : ℤ)) : ℝ) := by
  have h := hasSum_e d hd c D
  rw [h0] at h
  have h2 := ((hasSum_nat_add_iff' (m + 1)).2 h).mul_left ((2 : ℝ) ^ m)
  convert h2 using 1
  · funext u
    rw [show u + (m + 1) = (u + 1) + m by ring, pow_add]
    field_simp
    ring
  · push_cast
    rw [zero_sub, mul_neg, mul_sum]
    congr 1
    apply sum_congr rfl
    intro s hs
    rw [mem_range] at hs
    have : (2 : ℝ) ^ m = 2 ^ (m - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp

/-- tail weight. -/
noncomputable def Gt (D m q : ℕ) (u : ℕ) : ℝ :=
  if q ≤ u + m + 1 then (((u + m + 1 : ℕ) : ℝ) + 1) ^ D / 2 ^ (u + 1) else 0

lemma Gt_nonneg (D m q u : ℕ) : 0 ≤ Gt D m q u := by
  unfold Gt; split_ifs <;> positivity

lemma Gt_le (D m q u : ℕ) :
    Gt D m q u ≤ ((m : ℝ) + 2) ^ D * (((u : ℝ) + 1) ^ D / 2 ^ u) := by
  unfold Gt
  split_ifs
  · have h1 : ((u + m + 1 : ℕ) : ℝ) + 1 ≤ ((m : ℝ) + 2) * ((u : ℝ) + 1) := by
      push_cast; nlinarith
    have h2 : (((u + m + 1 : ℕ) : ℝ) + 1) ^ D ≤ (((m : ℝ) + 2) * ((u : ℝ) + 1)) ^ D :=
      pow_le_pow_left₀ (by positivity) h1 D
    rw [mul_pow] at h2
    rw [pow_succ]
    calc (((u + m + 1 : ℕ) : ℝ) + 1) ^ D / (2 ^ u * 2)
        ≤ (((u + m + 1 : ℕ) : ℝ) + 1) ^ D / 2 ^ u :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pow_pos (two_pos (α := ℝ)) u])
      _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 (by positivity)
  · positivity

lemma summable_Gt (D m q : ℕ) : Summable (Gt D m q) :=
  Summable.of_nonneg_of_le (Gt_nonneg D m q) (Gt_le D m q) ((summable_poly_geom D).mul_left _)

lemma tsum_Gt_le (D m q : ℕ) (hmq : m < q) :
    ∑' u, Gt D m q u ≤ CD D * ((q : ℝ) + 1) ^ D / 2 ^ (q - m) := by
  set k := q - m - 1 with hk
  rw [← (summable_Gt D m q).sum_add_tsum_nat_add k]
  have hz : ∑ i ∈ range k, Gt D m q i = 0 := by
    apply sum_eq_zero; intro i hi; rw [mem_range] at hi
    unfold Gt; rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  rw [hz, zero_add]
  have hterm : ∀ v : ℕ, Gt D m q (v + k) ≤
      (((q : ℝ) + 1) ^ D / 2 ^ (q - m)) * (((v : ℝ) + 1) ^ D / 2 ^ v) := by
    intro v
    unfold Gt
    rw [ite_eq_left_iff.2 (fun h => absurd (show q ≤ v + k + m + 1 by omega) h)]
    have e1 : (v + k + m + 1 : ℕ) = v + q := by omega
    have e2 : v + k + 1 = v + (q - m) := by omega
    rw [e1, e2, pow_add]
    have h1 : ((v + q : ℕ) : ℝ) + 1 ≤ ((q : ℝ) + 1) * ((v : ℝ) + 1) := by push_cast; nlinarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 D
    rw [mul_pow] at h2
    rw [div_mul_div_comm, mul_comm (((q : ℝ) + 1) ^ D), mul_comm ((2 : ℝ) ^ (q - m))]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc ∑' v, Gt D m q (v + k)
      ≤ ∑' v : ℕ, (((q : ℝ) + 1) ^ D / 2 ^ (q - m)) * (((v : ℝ) + 1) ^ D / 2 ^ v) :=
        Summable.tsum_le_tsum hterm ((summable_nat_add_iff k).2 (summable_Gt D m q))
          ((summable_poly_geom D).mul_left _)
    _ = CD D * ((q : ℝ) + 1) ^ D / 2 ^ (q - m) := by
        rw [tsum_mul_left]; unfold CD; ring

/-! ## Gap finding -/

/-- walking down from `p` towards `a` inside `F` in steps of at most `g` needs more than
`(p - a) / g` points; so if `F` has few points in `(a, p]`, some point `s` of `F` has no point of
`F` within `g` below it. -/
lemma walk (F : Finset ℕ) (a g : ℕ) : ∀ p, p ∈ F → a ≤ p →
    g * (F.filter (fun r => a < r ∧ r ≤ p)).card < p - a →
    ∃ s ∈ F, a < s ∧ s ≤ p ∧ ∀ r ∈ F, r < s → g < s - r := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp hap hcard
  have hap' : a < p := by omega
  have hmem : p ∈ F.filter (fun r => a < r ∧ r ≤ p) := mem_filter.2 ⟨hp, hap', le_rfl⟩
  have hc1 : 1 ≤ (F.filter (fun r => a < r ∧ r ≤ p)).card := card_pos.2 ⟨p, hmem⟩
  by_cases hall : ∀ r ∈ F, r < p → g < p - r
  · exact ⟨p, hp, hap', le_rfl, hall⟩
  · push Not at hall
    obtain ⟨r, hrF, hrp, hgr⟩ := hall
    have har : a < r := by
      by_contra hcon
      have : g * 1 ≤ g * (F.filter (fun r => a < r ∧ r ≤ p)).card := Nat.mul_le_mul_left _ hc1
      omega
    have hsub : F.filter (fun x => a < x ∧ x ≤ r) ⊂ F.filter (fun x => a < x ∧ x ≤ p) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨p, hmem, ?_⟩
        simp only [mem_filter, not_and, not_le]
        intro _ _; exact hrp
      · intro x hx
        simp only [mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1, hx.2.2.trans hrp.le⟩
    have hlt := card_lt_card hsub
    have hcard' : g * (F.filter (fun x => a < x ∧ x ≤ r)).card < r - a := by
      have : g * ((F.filter (fun x => a < x ∧ x ≤ r)).card + 1) ≤
          g * (F.filter (fun x => a < x ∧ x ≤ p)).card := Nat.mul_le_mul_left _ hlt
      rw [mul_add, mul_one] at this
      omega
    obtain ⟨s, hsF, has, hsr, hs⟩ := ih r hrp hrF har.le hcard'
    exact ⟨s, hsF, has, hsr.trans hrp.le, hs⟩

/-! ## Coefficient bounds -/

lemma ite_t {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

lemma ite_f {α : Type*} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by simp [h]

/-- `M = ∑ |c_j|`. -/
noncomputable def Mc (c : ℕ → ℤ) (D : ℕ) : ℝ := ∑ j ∈ range (D + 1), |(c j : ℝ)|

lemma Mc_nonneg (c : ℕ → ℤ) (D : ℕ) : 0 ≤ Mc c D := sum_nonneg (fun _ _ => abs_nonneg _)

lemma e_eq_top {d : ℕ → ℕ} {c : ℕ → ℤ} {D s : ℕ} (h : ∀ j < D, w d j s = 0) :
    e d c D s = c D * w d D s := by
  unfold e
  rw [sum_range_succ, sum_eq_zero (fun j hj => by rw [h j (mem_range.1 hj)]; simp), zero_add]

lemma e_eq_zero {d : ℕ → ℕ} {c : ℕ → ℤ} {D s : ℕ} (h : ∀ j ≤ D, w d j s = 0) :
    e d c D s = 0 := by
  rw [e_eq_top (fun j hj => h j hj.le), h D le_rfl]; simp

lemma e_sub_top_abs (d : ℕ → ℕ) (hd : ∀ a, d a ≤ 1) (c : ℕ → ℤ) (D s : ℕ) :
    |(e d c D s : ℝ) - c D * w d D s| ≤ Mc c D * ((s : ℝ) + 1) ^ D := by
  unfold e Mc
  push_cast
  rw [sum_range_succ, add_sub_cancel_right, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (Nat.le_succ D)) (fun j _ _ => by positivity)))
  · apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    have h1 : (w d j s : ℝ) ≤ ((s : ℝ) + 1) ^ j := by exact_mod_cast w_le d hd j s
    exact h1.trans (pow_le_pow_right₀ (by linarith [(s.cast_nonneg : (0:ℝ) ≤ s)]) hj.le)

lemma e_abs_le (d : ℕ → ℕ) (hd : ∀ a, d a ≤ 1) (c : ℕ → ℤ) (D s : ℕ) :
    |(e d c D s : ℝ)| ≤ Mc c D * ((s : ℝ) + 1) ^ D := by
  unfold e Mc
  push_cast
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [mem_range] at hj
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity)]
  have h1 : (w d j s : ℝ) ≤ ((s : ℝ) + 1) ^ j := by exact_mod_cast w_le d hd j s
  exact h1.trans (pow_le_pow_right₀ (by linarith [(s.cast_nonneg : (0:ℝ) ≤ s)]) (by omega))

/-! ## The two contradictions -/

lemma int_not_mem_Ioo {z : ℤ} (h1 : (0 : ℝ) < z) (h2 : (z : ℝ) < 1) : False := by
  have a : (0 : ℤ) < z := by exact_mod_cast h1
  have b : z < 1 := by exact_mod_cast h2
  omega

/-- **Positivity branch.** A top-degree sum `s₀` with no sum of any degree in `(s₀ - L, s₀)` and
no lower-degree sum in `[s₀, q)`, `q - (s₀ - L) > 2L`, and `2^L` large: then the tail at
`m = s₀ - L` is an integer strictly between `0` and `1`. -/
lemma positivity_branch (d : ℕ → ℕ) (hd : ∀ a, d a ≤ 1) (c : ℕ → ℤ) (D : ℕ) (hcD : 1 ≤ c D)
    (h0 : ∑ j ∈ range (D + 1), (c j : ℝ) * A d ^ j = 0)
    (s₀ L q x : ℕ) (hLs : L ≤ s₀) (hL1 : 1 ≤ L) (hq : s₀ + L < q) (hqx : q ≤ x)
    (htop : 0 < w d D s₀)
    (hbelow : ∀ s, s₀ - L < s → s < s₀ → ∀ j ≤ D, w d j s = 0)
    (hlow : ∀ s, s₀ - L < s → s < q → ∀ j < D, w d j s = 0)
    (hbig : 2 * ((c D : ℝ) + Mc c D) * CD D * ((x : ℝ) + 1) ^ D < 2 ^ L) : False := by
  set m := s₀ - L with hm
  have hT := hasSum_tail d hd c D h0 m
  set z : ℤ := -(∑ s ∈ range (m + 1), e d c D s * 2 ^ (m - s)) with hz
  set f : ℕ → ℝ := fun u => (e d c D (u + (m + 1)) : ℝ) / 2 ^ (u + 1) with hf
  have hM := Mc_nonneg c D
  have hcD' : (1 : ℝ) ≤ c D := by exact_mod_cast hcD
  -- pointwise bounds on `e`
  have he_lo : ∀ s, m < s → q ≤ s → (c D : ℝ) * w d D s - Mc c D * ((s : ℝ) + 1) ^ D ≤ e d c D s := by
    intro s _ _
    have := e_sub_top_abs d hd c D s
    rw [abs_le] at this; linarith
  have he_hi : ∀ s, (e d c D s : ℝ) ≤ (c D : ℝ) * w d D s + Mc c D * ((s : ℝ) + 1) ^ D := by
    intro s
    have := e_sub_top_abs d hd c D s
    rw [abs_le] at this; linarith
  have he_mid : ∀ s, m < s → s < q → (e d c D s : ℝ) = c D * w d D s := by
    intro s h1 h2
    rw [e_eq_top (hlow s h1 h2)]; push_cast; ring
  have hwle : ∀ s, (w d D s : ℝ) ≤ ((s : ℝ) + 1) ^ D := fun s => by exact_mod_cast w_le d hd D s
  -- lower comparison
  set X : ℝ := (c D : ℝ) * w d D s₀ / 2 ^ L with hX
  have hlo : ∀ u, (if u = L - 1 then X else 0) - Mc c D * Gt D m q u ≤ f u := by
    intro u
    simp only [hf]
    set s := u + (m + 1) with hs
    have hms : m < s := by omega
    have hGt : Gt D m q u = if q ≤ s then ((s : ℝ) + 1) ^ D / 2 ^ (u + 1) else 0 := by
      unfold Gt; rw [show u + m + 1 = s by omega]
    rw [hGt]
    by_cases hsq : q ≤ s
    · rw [ite_t hsq, ite_f (by omega)]
      have := he_lo s hms hsq
      have h0' : (0 : ℝ) ≤ (c D : ℝ) * w d D s := by positivity
      rw [zero_sub, ← neg_mul, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      linarith
    · rw [ite_f hsq, mul_zero, sub_zero]
      rw [he_mid s hms (by omega)]
      split_ifs with hu
      · have : s = s₀ := by omega
        rw [hX, this, show u + 1 = L by omega]
      · positivity
  have hhi : ∀ u, f u ≤ (c D : ℝ) * Gt D m s₀ u + Mc c D * Gt D m q u := by
    intro u
    simp only [hf]
    set s := u + (m + 1) with hs
    have hms : m < s := by omega
    have hGt : ∀ r, Gt D m r u = if r ≤ s then ((s : ℝ) + 1) ^ D / 2 ^ (u + 1) else 0 := by
      intro r; unfold Gt; rw [show u + m + 1 = s by omega]
    rw [hGt, hGt]
    by_cases hss : s₀ ≤ s
    · rw [ite_t hss]
      by_cases hsq : q ≤ s
      · rw [ite_t hsq]
        have := he_hi s
        have h2 := hwle s
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
          div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
      · rw [ite_f hsq, mul_zero, add_zero, he_mid s hms (by omega), ← mul_div_assoc,
          div_le_div_iff_of_pos_right (by positivity)]
        have h2 := hwle s
        nlinarith
    · rw [ite_f hss, ite_f (by omega), mul_zero, mul_zero, add_zero]
      rw [e_eq_zero (hbelow s hms (by omega))]; simp
  have hX1 : 1 / (2 : ℝ) ^ L ≤ X := by
    rw [hX]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (1 : ℝ) ≤ w d D s₀ := by exact_mod_cast htop
    nlinarith
  have hzlo := hasSum_le hlo (((hasSum_ite_eq (L - 1) X)).sub
    ((summable_Gt D m q).hasSum.mul_left (Mc c D))) hT
  have hzhi := hasSum_le hhi hT
    (((summable_Gt D m s₀).hasSum.mul_left (c D : ℝ)).add
      ((summable_Gt D m q).hasSum.mul_left (Mc c D)))
  have hG1 := tsum_Gt_le D m s₀ (by omega)
  have hG2 := tsum_Gt_le D m q (by omega)
  rw [show s₀ - m = L by omega] at hG1
  have hG1' : ∑' u, Gt D m s₀ u ≤ CD D * ((x : ℝ) + 1) ^ D / 2 ^ L := by
    refine hG1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    apply mul_le_mul_of_nonneg_left _ (CD_pos D).le
    apply pow_le_pow_left₀ (by positivity)
    have : (s₀ : ℝ) ≤ x := by exact_mod_cast (show s₀ ≤ x by omega)
    linarith
  have hqm : 2 * L + 1 ≤ q - m := by omega
  have hpow : (2 : ℝ) ^ (2 * L + 1) ≤ 2 ^ (q - m) := pow_le_pow_right₀ (by norm_num) hqm
  have hG2' : ∑' u, Gt D m q u ≤ CD D * ((x : ℝ) + 1) ^ D / 2 ^ (2 * L + 1) := by
    refine hG2.trans ?_
    apply div_le_div₀ (mul_nonneg (CD_pos D).le (by positivity)) _ (by positivity) hpow
    apply mul_le_mul_of_nonneg_left _ (CD_pos D).le
    apply pow_le_pow_left₀ (by positivity)
    have : (q : ℝ) ≤ x := by exact_mod_cast hqx
    linarith
  -- numerics
  have hP : 0 < (2 : ℝ) ^ L := by positivity
  have hB := CD_pos D
  set Y := CD D * ((x : ℝ) + 1) ^ D with hY
  have hYpos : 0 < Y := by positivity
  have h1 : (c D : ℝ) * Y < 2 ^ L / 2 := by nlinarith
  have h2 : Mc c D * Y < 2 ^ L / 2 := by nlinarith
  have e2L : (2 : ℝ) ^ (2 * L + 1) = 2 ^ L * 2 ^ L * 2 := by rw [pow_succ, two_mul, pow_add]
  rw [e2L] at hG2'
  have hlow' : 0 < (z : ℝ) := by
    have : Mc c D * ∑' u, Gt D m q u ≤ Mc c D * (Y / (2 ^ L * 2 ^ L * 2)) :=
      mul_le_mul_of_nonneg_left hG2' hM
    have h3 : Mc c D * (Y / (2 ^ L * 2 ^ L * 2)) < 1 / 2 ^ L := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) hP]
      nlinarith
    linarith
  have hhigh' : (z : ℝ) < 1 := by
    have a1 : (c D : ℝ) * ∑' u, Gt D m s₀ u ≤ (c D : ℝ) * (Y / 2 ^ L) :=
      mul_le_mul_of_nonneg_left hG1' (by linarith)
    have a2 : Mc c D * ∑' u, Gt D m q u ≤ Mc c D * (Y / (2 ^ L * 2 ^ L * 2)) :=
      mul_le_mul_of_nonneg_left hG2' hM
    have a3 : (c D : ℝ) * (Y / 2 ^ L) < 1 / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hP]; linarith
    have a4 : Mc c D * (Y / (2 ^ L * 2 ^ L * 2)) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  exact int_not_mem_Ioo hlow' hhigh'

/-- **Liouville branch.** If the support of `d` has no point in `(b, y)` with `D * b < y`, the tail
at `m = D * b` is `-2^m P(α_b)` (with `α_b` the truncation at `b`), a nonzero integer, but is
smaller than `1` in absolute value once `2^(y - m)` beats `M C_D (y+1)^D`. -/
lemma liouville_branch (d : ℕ → ℕ) (hd : ∀ a, d a ≤ 1) (c : ℕ → ℤ) (D : ℕ)
    (h0 : ∑ j ∈ range (D + 1), (c j : ℝ) * A d ^ j = 0)
    (d' : ℕ → ℕ) (hd' : ∀ a, d' a ≤ 1) (b y : ℕ) (hagree : ∀ a < y, d a = d' a)
    (hvan : ∀ a, b < a → d' a = 0) (hmy : D * b < y)
    (hP : ∑ j ∈ range (D + 1), (c j : ℝ) * A d' ^ j ≠ 0)
    (hbig : Mc c D * CD D * ((y : ℝ) + 1) ^ D < 2 ^ (y - D * b)) : False := by
  set m := D * b with hm
  have hT := hasSum_tail d hd c D h0 m
  set z : ℤ := -(∑ s ∈ range (m + 1), e d c D s * 2 ^ (m - s)) with hz
  -- vanishing of `w d' j s` above `m`
  have hw' : ∀ j ≤ D, ∀ s, m < s → w d' j s = 0 := by
    intro j hj s hs
    apply w_eq_zero_of_gt hvan
    have : j * b ≤ D * b := Nat.mul_le_mul_right _ hj
    omega
  have hwagree : ∀ j s, s < y → w d j s = w d' j s :=
    fun j s hs => w_congr j s (fun a ha => hagree a (by omega))
  -- (a) z ≠ 0
  have hz0 : z ≠ 0 := by
    intro hz0
    apply hP
    have he' := hasSum_e d' hd' c D
    have hfin : HasSum (fun s : ℕ => (e d' c D s : ℝ) / 2 ^ s)
        (∑ s ∈ range (m + 1), (e d' c D s : ℝ) / 2 ^ s) := by
      apply hasSum_sum_of_ne_finset_zero
      intro s hs
      rw [mem_range, not_lt] at hs
      rw [e_eq_zero (fun j hj => hw' j hj s (by omega))]; simp
    rw [he'.unique hfin]
    have hsum : (∑ s ∈ range (m + 1), (e d c D s : ℝ) * 2 ^ (m - s)) = 0 := by
      have : ((∑ s ∈ range (m + 1), e d c D s * 2 ^ (m - s) : ℤ) : ℝ) = 0 := by
        rw [show (∑ s ∈ range (m + 1), e d c D s * 2 ^ (m - s) : ℤ) = -z by rw [hz]; ring, hz0]
        simp
      exact_mod_cast this
    have : (2 : ℝ) ^ m * ∑ s ∈ range (m + 1), (e d' c D s : ℝ) / 2 ^ s = 0 := by
      rw [← hsum, mul_sum]
      apply sum_congr rfl
      intro s hs
      rw [mem_range] at hs
      have hee : e d c D s = e d' c D s := by
        unfold e; apply sum_congr rfl; intro j _; rw [hwagree j s (by omega)]
      rw [hee]
      have : (2 : ℝ) ^ m = 2 ^ (m - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  -- (b) |z| < 1
  have hM := Mc_nonneg c D
  have hbound : ∀ u, |(e d c D (u + (m + 1)) : ℝ) / 2 ^ (u + 1)| ≤ Mc c D * Gt D m y u := by
    intro u
    set s := u + (m + 1) with hs
    have hGt : Gt D m y u = if y ≤ s then ((s : ℝ) + 1) ^ D / 2 ^ (u + 1) else 0 := by
      unfold Gt; rw [show u + m + 1 = s by omega]
    rw [hGt]
    by_cases hys : y ≤ s
    · rw [ite_t hys, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (u + 1)), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (e_abs_le d hd c D s) (by positivity)
    · rw [ite_f hys, mul_zero]
      rw [e_eq_zero (fun j hj => by rw [hwagree j s (by omega)]; exact hw' j hj s (by omega))]
      simp
  have hzhi := hasSum_le (fun u => (abs_le.1 (hbound u)).2) hT
    ((summable_Gt D m y).hasSum.mul_left (Mc c D))
  have hzlo := hasSum_le (fun u => (abs_le.1 (hbound u)).1)
    ((summable_Gt D m y).hasSum.mul_left (Mc c D)).neg hT
  have hG := tsum_Gt_le D m y hmy
  have hMG : Mc c D * ∑' u, Gt D m y u < 1 := by
    calc Mc c D * ∑' u, Gt D m y u ≤ Mc c D * (CD D * ((y : ℝ) + 1) ^ D / 2 ^ (y - m)) :=
          mul_le_mul_of_nonneg_left hG hM
      _ < 1 := by
          rw [← mul_div_assoc, div_lt_one (by positivity), ← mul_assoc]; exact hbig
  have h1 : (z : ℝ) < 1 := by linarith
  have h2 : -1 < (z : ℝ) := by linarith
  have a : z < 1 := by exact_mod_cast h1
  have b' : -1 < z := by exact_mod_cast h2
  omega

/-! ## Polynomial versus exponential -/

lemma eventually_poly_le_two_pow (B p : ℕ) : ∃ k₀, ∀ k ≥ k₀, B * (k + 1) ^ p ≤ 2 ^ k := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt p (r := (2 : ℝ)) one_lt_two).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / ((B : ℝ) * 2 ^ p + 1) by positivity))
  rw [eventually_atTop] at ht
  obtain ⟨k₀, hk₀⟩ := ht
  refine ⟨max k₀ 1, fun k hk => ?_⟩
  have h1 := hk₀ k (le_of_max_le_left hk)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  have h2 : ((k : ℝ) + 1) ^ p ≤ 2 ^ p * (k : ℝ) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) p
  have h3 : (B : ℝ) * ((k : ℝ) + 1) ^ p ≤ 2 ^ k := by
    have hB : (0 : ℝ) ≤ B := by positivity
    have hkp : (0 : ℝ) ≤ (k : ℝ) ^ p := by positivity
    calc (B : ℝ) * ((k : ℝ) + 1) ^ p ≤ B * (2 ^ p * (k : ℝ) ^ p) := mul_le_mul_of_nonneg_left h2 hB
      _ ≤ (k : ℝ) ^ p * ((B : ℝ) * 2 ^ p + 1) := by nlinarith
      _ ≤ 2 ^ k := h1.le
  exact_mod_cast h3

lemma sq_mul_le {a b x : ℕ} (ha : a ^ 2 ≤ x) (hb : b ^ 2 ≤ x) : a * b ≤ x := by
  have : (a * b) ^ 2 ≤ x ^ 2 := by rw [mul_pow, sq x]; exact Nat.mul_le_mul ha hb
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this

/-! ## The sequence -/

open Classical in
/-- indicator of the range of `n`. -/
noncomputable def ind (n : ℕ → ℕ) (a : ℕ) : ℕ := if ∃ k, n k = a then 1 else 0

open Classical in
/-- indicator of `{n 0, …, n i}`. -/
noncomputable def tr (n : ℕ → ℕ) (i a : ℕ) : ℕ := if ∃ k ≤ i, n k = a then 1 else 0

lemma ind_le (n : ℕ → ℕ) (a : ℕ) : ind n a ≤ 1 := by unfold ind; split_ifs <;> omega

lemma tr_le (n : ℕ → ℕ) (i a : ℕ) : tr n i a ≤ 1 := by unfold tr; split_ifs <;> omega

lemma ind_pos (n : ℕ → ℕ) (k : ℕ) : 0 < ind n (n k) := by
  classical
  unfold ind; rw [ite_t ⟨k, rfl⟩]; norm_num

lemma ind_eq_tr {n : ℕ → ℕ} (hn : StrictMono n) (i a : ℕ) (ha : a < n (i + 1)) :
    ind n a = tr n i a := by
  unfold ind tr
  congr 1
  apply propext
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    by_contra h
    exact absurd ha (not_lt.2 (hn.monotone (by omega)))
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩

lemma tr_eq_zero {n : ℕ → ℕ} (hn : StrictMono n) (i a : ℕ) (ha : n i < a) : tr n i a = 0 := by
  classical
  unfold tr
  rw [ite_f]
  rintro ⟨k, hk, rfl⟩
  exact absurd ha (not_lt.2 (hn.monotone hk))

lemma sum_ind_le {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    ∑ a ∈ range (n K + 1), ind n a ≤ K + 1 := by
  classical
  calc ∑ a ∈ range (n K + 1), ind n a
      = ((range (n K + 1)).filter (fun a => ∃ k, n k = a)).card := by
        unfold ind; rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
    _ ≤ ((range (K + 1)).image n).card := by
        apply card_le_card
        intro a ha
        simp only [mem_filter, mem_range] at ha
        obtain ⟨ha, k, rfl⟩ := ha
        exact mem_image.2 ⟨k, mem_range.2 (by
          have := (hn.le_iff_le).1 (show n k ≤ n K by omega); omega), rfl⟩
    _ ≤ K + 1 := card_image_le.trans (by simp)

lemma A_ind {n : ℕ → ℕ} (hn : StrictMono n) : A (ind n) = ∑' k, (1 : ℝ) / 2 ^ n k := by
  classical
  unfold A
  rw [← hn.injective.tsum_eq (f := fun a => (ind n a : ℝ) / 2 ^ a)]
  · apply tsum_congr; intro k
    unfold ind; rw [ite_t ⟨k, rfl⟩]; simp
  · intro a ha
    simp only [Function.mem_support, ne_eq, div_eq_zero_iff, Nat.cast_eq_zero, not_or] at ha
    unfold ind at ha
    by_contra h
    exact ha.1 (by rw [ite_f (fun ⟨k, hk⟩ => h ⟨k, hk⟩)])

lemma A_tr {n : ℕ → ℕ} (hn : StrictMono n) (i : ℕ) :
    A (tr n i) = ∑ k ∈ range (i + 1), (1 : ℝ) / 2 ^ n k := by
  classical
  unfold A
  rw [tsum_eq_sum (s := (range (i + 1)).image n)]
  · rw [sum_image (fun a _ b _ h => hn.injective h)]
    apply sum_congr rfl; intro k hk
    unfold tr; rw [ite_t ⟨k, by simpa [Nat.lt_succ_iff] using hk, rfl⟩]; simp
  · intro a ha
    unfold tr
    rw [ite_f]; · simp
    rintro ⟨k, hk, rfl⟩
    exact ha (mem_image.2 ⟨k, mem_range.2 (by omega), rfl⟩)

lemma A_tr_strictMono {n : ℕ → ℕ} (hn : StrictMono n) : StrictMono (fun i => A (tr n i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [A_tr hn]
  rw [sum_range_succ _ (i + 1)]
  have : (0 : ℝ) < 1 / 2 ^ n (i + 1) := by positivity
  linarith

lemma card_low_le (d : ℕ → ℕ) (x Q J D : ℕ) (hQ : 1 ≤ Q) (hJ : J ≤ D + 1)
    (hsum : ∑ a ∈ range (x + 1), d a ≤ Q) :
    ((range (x + 1)).filter (fun s => ∃ j < J, 0 < w d j s)).card ≤ J * Q ^ D := by
  classical
  calc ((range (x + 1)).filter (fun s => ∃ j < J, 0 < w d j s)).card
      ≤ ((range J).biUnion (fun j => (range (x + 1)).filter (fun s => 0 < w d j s))).card := by
        apply card_le_card
        intro s hs
        simp only [mem_filter] at hs
        obtain ⟨hs, j, hj, hw⟩ := hs
        exact mem_biUnion.2 ⟨j, mem_range.2 hj, mem_filter.2 ⟨hs, hw⟩⟩
    _ ≤ ∑ j ∈ range J, ((range (x + 1)).filter (fun s => 0 < w d j s)).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range J, Q ^ D := by
        apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        refine (card_support_le d j x).trans ?_
        exact (Nat.pow_le_pow_left hsum j).trans (Nat.pow_le_pow_right hQ (by omega))
    _ = J * Q ^ D := by rw [sum_const, card_range, smul_eq_mul]

/-! ## The core argument -/

/-- positivity branch, with the combinatorics done: two walks find `s₀` and `q`. -/
lemma pos_assembly (n : ℕ → ℕ) (c : ℕ → ℤ) (D : ℕ) (hD : 1 ≤ D)
    (hcD : 1 ≤ c D) (h0 : ∑ j ∈ range (D + 1), (c j : ℝ) * A (ind n) ^ j = 0)
    (x Q L N g y : ℕ) (hy : 0 < ind n y)
    (hsumx : ∑ a ∈ range (x + 1), ind n a ≤ Q) (hQ1 : 1 ≤ Q) (hN : N = (D + 1) * Q ^ D)
    (hgx : g * (N + 2) ≤ x) (hYL : L * N < y) (hL1 : 1 ≤ L)
    (hpos : D * y + L + 1 ≤ g)
    (hbig : 2 * ((c D : ℝ) + Mc c D) * CD D * ((x : ℝ) + 1) ^ D < 2 ^ L) : False := by
  classical
  have hd : ∀ a, ind n a ≤ 1 := ind_le n
  let lowP : ℕ → Prop := fun s => ∃ j < D, 0 < w (ind n) j s
  let TP : ℕ → Prop := fun s => ∃ j < D + 1, 0 < w (ind n) j s
  let F₁ := insert x ((range (x + 1)).filter lowP)
  have hDQ : D * Q ^ D ≤ N := by rw [hN]; exact Nat.mul_le_mul_right _ (by omega)
  have hcard₁ : F₁.card ≤ N + 1 := by
    refine (card_insert_le _ _).trans ?_
    have h1 : ((range (x + 1)).filter lowP).card ≤ D * Q ^ D :=
      card_low_le (ind n) x Q D D hQ1 (by omega) hsumx
    exact Nat.add_le_add_right (h1.trans hDQ) 1
  have h0F₁ : (0 : ℕ) ∈ F₁ := by
    apply mem_insert_of_mem
    refine mem_filter.2 ⟨mem_range.2 (by omega), 0, by omega, ?_⟩
    rw [w_zero]; simp
  have hwalk1 : g * (F₁.filter (fun r => 0 < r ∧ r ≤ x)).card < x - 0 := by
    have h1 : (F₁.filter (fun r => 0 < r ∧ r ≤ x)).card ≤ N + 1 :=
      (card_le_card (filter_subset _ _)).trans hcard₁
    have h3 : g * (F₁.filter (fun r => 0 < r ∧ r ≤ x)).card ≤ g * (N + 1) :=
      Nat.mul_le_mul_left _ h1
    have h4 : g * (N + 2) = g * (N + 1) + g := by ring
    omega
  obtain ⟨q, hqF, hq0, hqx, hqgap⟩ :=
    walk F₁ 0 g x (mem_insert_self _ _) (Nat.zero_le _) hwalk1
  have hne : (F₁.filter (· < q)).Nonempty := ⟨0, mem_filter.2 ⟨h0F₁, hq0⟩⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u, (F₁.filter (· < q)).max' hne = u := ⟨_, rfl⟩
  have hu₁mem := (F₁.filter (· < q)).max'_mem hne
  rw [hu₁, mem_filter] at hu₁mem
  obtain ⟨hu₁F, hu₁q⟩ := hu₁mem
  have hu₁low : lowP u₁ ∧ u₁ ≤ x := by
    rcases mem_insert.1 hu₁F with h | h
    · omega
    · rw [mem_filter, mem_range] at h; exact ⟨h.2, by omega⟩
  have hgap₁ : g < q - u₁ := hqgap u₁ hu₁F hu₁q
  have hfree : ∀ s, u₁ < s → s < q → ¬ lowP s := by
    intro s h1 h2 hs
    have hsF : s ∈ F₁.filter (· < q) :=
      mem_filter.2 ⟨mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 (by omega), hs⟩), h2⟩
    have := (F₁.filter (· < q)).le_max' s hsF
    rw [hu₁] at this; omega
  obtain ⟨r, hrD, hwr⟩ := hu₁low.1
  obtain ⟨k, hk⟩ : ∃ k, D - r = k := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hwp₀ : 0 < w (ind n) D (u₁ + k * y) := by
    have := w_pos_add_mul (ind n) hwr hy k
    rwa [show r + k = D by omega] at this
  have hDr : y ≤ k * y := Nat.le_mul_of_pos_left _ (by omega)
  have hDr' : k * y ≤ D * y := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨p₀, hp₀⟩ : ∃ p, u₁ + k * y = p := ⟨_, rfl⟩
  rw [hp₀] at hwp₀
  have hp₀q : p₀ + L < q := by omega
  let F₂ := (range (x + 1)).filter TP
  have hcard₂ : F₂.card ≤ N := by
    have h1 : ((range (x + 1)).filter TP).card ≤ (D + 1) * Q ^ D :=
      card_low_le (ind n) x Q (D + 1) D hQ1 le_rfl hsumx
    rw [hN]; exact h1
  have hp₀F : p₀ ∈ F₂ := mem_filter.2 ⟨mem_range.2 (by omega), D, by omega, hwp₀⟩
  have hu₁F₂ : u₁ ∈ F₂ := by
    obtain ⟨j, hj, hw⟩ := hu₁low.1
    exact mem_filter.2 ⟨mem_range.2 (by omega), j, by omega, hw⟩
  have hwalk2 : L * (F₂.filter (fun r => u₁ < r ∧ r ≤ p₀)).card < p₀ - u₁ := by
    have h1 : (F₂.filter (fun r => u₁ < r ∧ r ≤ p₀)).card ≤ N :=
      (card_le_card (filter_subset _ _)).trans hcard₂
    have h2 : L * (F₂.filter (fun r => u₁ < r ∧ r ≤ p₀)).card ≤ L * N :=
      Nat.mul_le_mul_left _ h1
    omega
  obtain ⟨s₀, hs₀F, hs₀u, hs₀p, hs₀gap⟩ := walk F₂ u₁ L p₀ hp₀F (by omega) hwalk2
  have hLs : L < s₀ - u₁ := hs₀gap u₁ hu₁F₂ hs₀u
  have htop : 0 < w (ind n) D s₀ := by
    obtain ⟨j, hj, hw⟩ := (mem_filter.1 hs₀F).2
    by_cases hjD : j < D
    · exact absurd ⟨j, hjD, hw⟩ (hfree s₀ hs₀u (by omega))
    · rwa [show j = D by omega] at hw
  refine positivity_branch (ind n) hd c D hcD h0 s₀ L q x (by omega) hL1 (by omega) hqx
    htop ?_ ?_ hbig
  · intro s h1 h2 j hj
    by_contra hne'
    have hsF : s ∈ F₂ :=
      mem_filter.2 ⟨mem_range.2 (by omega), j, by omega, Nat.pos_of_ne_zero hne'⟩
    have := hs₀gap s hsF h2
    omega
  · intro s h1 h2 j hj
    by_contra hne'
    exact hfree s (by omega) h2 ⟨j, hj, Nat.pos_of_ne_zero hne'⟩

/-- Liouville branch for the sequence: truncation at `n i`. -/
lemma liou_assembly {n : ℕ → ℕ} (hn : StrictMono n) (c : ℕ → ℤ) (D : ℕ)
    (h0 : ∑ j ∈ range (D + 1), (c j : ℝ) * A (ind n) ^ j = 0) (i : ℕ)
    (hroot : ∑ j ∈ range (D + 1), (c j : ℝ) * A (tr n i) ^ j ≠ 0)
    (h2m : D * n i < n (i + 1))
    (hbig : Mc c D * CD D * ((n (i + 1) : ℝ) + 1) ^ D < 2 ^ (n (i + 1) - D * n i)) : False :=
  liouville_branch (ind n) (ind_le n) c D h0 (tr n i) (tr_le n i) (n i) (n (i + 1))
    (fun a ha => ind_eq_tr hn i a ha) (fun a ha => tr_eq_zero hn i a ha) h2m hroot hbig

/-- the bound `M C (y+1)^D < 2^(y - y/2)` for large `y`. -/
lemma eventually_liou_bound (c : ℕ → ℤ) (D : ℕ) :
    ∃ Y₁ : ℕ, ∀ y : ℕ, Y₁ ≤ y → Mc c D * CD D * ((y : ℝ) + 1) ^ D < 2 ^ (y - y / 2) := by
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℕ, Mc c D * CD D * 2 ^ D < B₁ := exists_nat_gt _
  obtain ⟨h₀, hh₀⟩ := eventually_poly_le_two_pow B₁ D
  refine ⟨2 * h₀, fun y hy => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, y - y / 2 = h := ⟨_, rfl⟩
  rw [hh]
  have h1 := hh₀ h (by omega)
  have hy1 : (y : ℝ) + 1 ≤ 2 * ((h : ℝ) + 1) := by
    have : y ≤ 2 * h := by omega
    have : (y : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast this
    linarith
  have hpow1 : ((y : ℝ) + 1) ^ D ≤ 2 ^ D * ((h : ℝ) + 1) ^ D := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hy1 D
  have h1' : (B₁ : ℝ) * ((h : ℝ) + 1) ^ D ≤ 2 ^ h := by exact_mod_cast h1
  have hhpos : (0 : ℝ) < ((h : ℝ) + 1) ^ D := by positivity
  have hMC : 0 ≤ Mc c D * CD D := mul_nonneg (Mc_nonneg c D) (CD_pos D).le
  calc Mc c D * CD D * ((y : ℝ) + 1) ^ D
      ≤ Mc c D * CD D * (2 ^ D * ((h : ℝ) + 1) ^ D) := mul_le_mul_of_nonneg_left hpow1 hMC
    _ = (Mc c D * CD D * 2 ^ D) * ((h : ℝ) + 1) ^ D := by ring
    _ < B₁ * ((h : ℝ) + 1) ^ D := mul_lt_mul_of_pos_right hB₁ hhpos
    _ ≤ 2 ^ h := h1'

theorem core {n : ℕ → ℕ} (hn : StrictMono n) (c : ℕ → ℤ) (D : ℕ) (hD : 1 ≤ D) (hcD : 1 ≤ c D)
    (h0 : ∑ j ∈ range (D + 1), (c j : ℝ) * A (ind n) ^ j = 0)
    (i₀ : ℕ) (hroots : ∀ i ≥ i₀, ∑ j ∈ range (D + 1), (c j : ℝ) * A (tr n i) ^ j ≠ 0)
    (hsparse : ∀ B, ∃ K ≥ B, (K + 1) ^ (4 * D) ≤ n K) : False := by
  obtain ⟨c₀, hc₀⟩ := pow_unbounded_of_one_lt (2 * ((c D : ℝ) + Mc c D) * CD D)
    (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ, (2 * D ^ 2 + 1) * (D + 3) ^ 2 = c₁ := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ := eventually_poly_le_two_pow ((c₁ * (D + 1 + c₀)) ^ 2) 2
  obtain ⟨Y₁, hY₁⟩ := eventually_liou_bound c D
  obtain ⟨K, hK, hKx⟩ := hsparse (2 ^ (k₀ + n i₀ + Y₁))
  obtain ⟨x, hx⟩ : ∃ x, n K = x := ⟨_, rfl⟩
  rw [hx] at hKx
  have hxk : 2 ^ (k₀ + n i₀ + Y₁) ≤ x := hx ▸ hK.trans (hn.id_le K)
  have hx0 : x ≠ 0 := by have := Nat.one_le_two_pow (n := k₀ + n i₀ + Y₁); omega
  obtain ⟨lg, hlg_def⟩ : ∃ lg, Nat.log 2 x = lg := ⟨_, rfl⟩
  have hlg : k₀ + n i₀ + Y₁ ≤ lg := hlg_def ▸ Nat.le_log_of_pow_le one_lt_two hxk
  have hx_lt : x < 2 ^ (lg + 1) := hlg_def ▸ Nat.lt_pow_succ_log_self one_lt_two x
  have hlgx : 2 ^ lg ≤ x := hlg_def ▸ Nat.pow_log_le_self 2 hx0
  obtain ⟨L, hL⟩ : ∃ L, (D + 1) * (lg + 1) + c₀ = L := ⟨_, rfl⟩
  have hL1 : lg + 1 ≤ L := by
    rw [← hL]; have := Nat.le_mul_of_pos_left (lg + 1) (show 0 < D + 1 by omega); omega
  obtain ⟨Q, hQ⟩ : ∃ Q, K + 1 = Q := ⟨_, rfl⟩
  rw [hQ] at hKx
  have hQ1 : 1 ≤ Q ^ D := Nat.one_le_pow _ _ (by omega)
  obtain ⟨N, hN⟩ : ∃ N, (D + 1) * Q ^ D = N := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [← hN]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨Y, hY⟩ : ∃ Y, L * N + 1 = Y := ⟨_, rfl⟩
  have hLN : L ≤ L * N := Nat.le_mul_of_pos_right _ hN1
  -- size bookkeeping
  have hcL : (c₁ * L) ^ 2 ≤ x := by
    have h1 : c₁ * L ≤ c₁ * (D + 1 + c₀) * (lg + 1) := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      have e : (D + 1 + c₀) * (lg + 1) = (D + 1) * (lg + 1) + c₀ * (lg + 1) := by ring
      have : c₀ ≤ c₀ * (lg + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    calc (c₁ * L) ^ 2 ≤ (c₁ * (D + 1 + c₀) * (lg + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (c₁ * (D + 1 + c₀)) ^ 2 * (lg + 1) ^ 2 := by ring
      _ ≤ 2 ^ lg := hk₀ lg (by omega)
      _ ≤ x := hlgx
  have hQx : (Q ^ (2 * D)) ^ 2 ≤ x := by
    rw [← pow_mul, show 2 * D * 2 = 4 * D by ring]; exact hKx
  have hN2 : N + 2 ≤ (D + 3) * Q ^ D := by
    have e : (D + 3) * Q ^ D = (D + 1) * Q ^ D + 2 * Q ^ D := by ring
    omega
  have hstep : 2 * D ^ 2 * Y + L ≤ (2 * D ^ 2 + 1) * L * (N + 2) := by
    rw [← hY]
    have e1 : (2 * D ^ 2 + 1) * L * (N + 2) = 2 * D ^ 2 * (L * N) + 2 * (2 * D ^ 2 * L)
      + L * N + 2 * L := by ring
    have e2 : 2 * D ^ 2 * (L * N + 1) = 2 * D ^ 2 * (L * N) + 2 * D ^ 2 := by ring
    have e3 : 2 * D ^ 2 ≤ 2 * D ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hF1 : (2 * D ^ 2 * Y + L) * (N + 2) ≤ x := by
    calc (2 * D ^ 2 * Y + L) * (N + 2) ≤ (2 * D ^ 2 + 1) * L * (N + 2) * (N + 2) :=
          Nat.mul_le_mul_right _ hstep
      _ ≤ (2 * D ^ 2 + 1) * L * ((D + 3) * Q ^ D) * ((D + 3) * Q ^ D) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hN2) hN2
      _ = (c₁ * L) * Q ^ (2 * D) := by rw [← hc₁]; ring
      _ ≤ x := sq_mul_le hcL hQx
  obtain ⟨g, hg_def⟩ : ∃ g, x / (N + 2) = g := ⟨_, rfl⟩
  have hg : 2 * D ^ 2 * Y + L ≤ g := hg_def ▸ (Nat.le_div_iff_mul_le (by omega)).2 hF1
  have hgx : g * (N + 2) ≤ x := hg_def ▸ Nat.div_mul_le_self x (N + 2)
  have hY_gt : n i₀ < Y := by omega
  -- the index `i` with `n i < Y ≤ n (i+1)`
  have hex : ∃ k, Y ≤ n k := ⟨Y, hn.id_le Y⟩
  have hk'1 : Y ≤ n (Nat.find hex) := Nat.find_spec hex
  have hk'2 : ∀ k < Nat.find hex, n k < Y := fun k hk => not_le.1 (Nat.find_min hex hk)
  have hk'0 : i₀ < Nat.find hex := by
    by_contra h
    have := hn.monotone (not_lt.1 h)
    omega
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex - 1 = i := ⟨_, rfl⟩
  have hi1 : i + 1 = Nat.find hex := by omega
  have hni : n i < Y := hk'2 i (by omega)
  have hii₀ : i₀ ≤ i := by omega
  have hyY : Y ≤ n (i + 1) := by rw [hi1]; exact hk'1
  by_cases hpos : D * n (i + 1) + L + 1 ≤ g
  · apply pos_assembly n c D hD hcD h0 x Q L N g (n (i + 1)) (ind_pos n (i + 1))
      (hx ▸ hQ ▸ sum_ind_le hn K) (by omega) hN.symm hgx (by omega) (by omega) hpos
    -- 2 (c_D + M) C (x+1)^D < 2^L
    have hx1 : ((x : ℝ) + 1) ^ D ≤ (2 : ℝ) ^ ((D + 1) * (lg + 1)) := by
      have : (x : ℝ) + 1 ≤ 2 ^ (lg + 1) := by exact_mod_cast hx_lt
      calc ((x : ℝ) + 1) ^ D ≤ ((2 : ℝ) ^ (lg + 1)) ^ D := pow_le_pow_left₀ (by positivity) this D
        _ = 2 ^ ((lg + 1) * D) := by rw [← pow_mul]
        _ ≤ 2 ^ ((D + 1) * (lg + 1)) := pow_le_pow_right₀ (by norm_num)
            (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
    have hpos' : 0 ≤ 2 * ((c D : ℝ) + Mc c D) * CD D := by
      have : (0 : ℝ) ≤ c D := by exact_mod_cast (show (0 : ℤ) ≤ c D by omega)
      have := Mc_nonneg c D
      have := (CD_pos D).le
      positivity
    calc 2 * ((c D : ℝ) + Mc c D) * CD D * ((x : ℝ) + 1) ^ D
        ≤ 2 * ((c D : ℝ) + Mc c D) * CD D * (2 : ℝ) ^ ((D + 1) * (lg + 1)) :=
          mul_le_mul_of_nonneg_left hx1 hpos'
      _ < 2 ^ c₀ * (2 : ℝ) ^ ((D + 1) * (lg + 1)) :=
          mul_lt_mul_of_pos_right hc₀ (by positivity)
      _ = 2 ^ L := by rw [← hL, ← pow_add, add_comm]
  · push Not at hpos
    have hDy : D * (2 * D * Y) ≤ D * n (i + 1) := by
      have : D * (2 * D * Y) = 2 * D ^ 2 * Y := by ring
      omega
    have hy2 : 2 * D * Y ≤ n (i + 1) := Nat.le_of_mul_le_mul_left hDy (by omega)
    have hm : D * n i < D * Y := Nat.mul_lt_mul_of_pos_left hni (by omega)
    have h2m : 2 * (D * n i) ≤ n (i + 1) := by
      have : 2 * (D * Y) = 2 * D * Y := by ring
      omega
    refine liou_assembly hn c D h0 i (hroots i hii₀) (by omega) ?_
    exact (hY₁ (n (i + 1)) (by omega)).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

/-! ## From the `limsup` hypothesis -/

lemma sparse_of_limsup (n : ℕ → ℕ)
    (h : ∀ t ≥ (1 : ℝ), atTop.limsup (fun k => n k / (k.succ : ℝ) ^ t |>.toEReal) = ⊤)
    (p : ℕ) (hp : 1 ≤ p) : ∀ B, ∃ K ≥ B, (K + 1) ^ p ≤ n K := by
  have hlim := h p (by exact_mod_cast hp)
  have hf : ∃ᶠ k in atTop, ((1 : ℝ) : EReal) < ((n k / (k.succ : ℝ) ^ (p : ℝ) : ℝ) : EReal) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (by rw [hlim]; exact EReal.coe_lt_top 1)
  intro B
  obtain ⟨K, hKB, hK⟩ := frequently_atTop.1 hf B
  refine ⟨K, hKB, ?_⟩
  rw [EReal.coe_lt_coe_iff, Real.rpow_natCast, Nat.cast_succ] at hK
  have hpos : (0 : ℝ) < ((K : ℝ) + 1) ^ p := by positivity
  rw [one_lt_div hpos] at hK
  exact_mod_cast hK.le

/-- integer polynomial with positive leading coefficient vanishing at `α`, from algebraicity. -/
lemma exists_poly {α : ℝ} (halg : IsAlgebraic ℚ α) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ 0 < p.leadingCoeff ∧ Polynomial.aeval α p = 0 := by
  obtain ⟨p, hp0, hpα⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 halg
  rcases lt_or_gt_of_ne (Polynomial.leadingCoeff_ne_zero.2 hp0) with h | h
  · refine ⟨-p, neg_ne_zero.2 hp0, ?_, by rw [map_neg, hpα, neg_zero]⟩
    rw [Polynomial.leadingCoeff_neg]; linarith
  · exact ⟨p, hp0, h, hpα⟩

end Erdos247.TranscendenceFC


namespace Erdos247

open Erdos247.TranscendenceFC

/--
Erdős proved the answer is yes under the stronger condition that
$\limsup \frac{n_k}{k^t} = \infty$ for all $t\geq 1$.

[ErGr80] Erdős, P. and Graham, R.,
_Old and new problems and results in combinatorial number theory_.
Monographies de L'Enseignement Mathematique (1980).
-/
theorem erdos_247.variants.strong_condition (n : ℕ → ℕ)
    (hn : StrictMono n)
    (h : ∀ t ≥ (1 : ℝ),
      atTop.limsup (fun k => n k / (k.succ : ℝ) ^ t |>.toEReal) = ⊤) :
    Transcendental ℚ (∑' k, (1 : ℝ) / 2 ^ n k) := by
  intro halg
  obtain ⟨p, hp0, hlead, hpα⟩ := exists_poly halg
  obtain ⟨D, hD⟩ : ∃ D, p.natDegree = D := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    by_contra hcon
    have hD0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hD0, Polynomial.aeval_C] at hpα
    have h' : ((p.coeff 0 : ℤ) : ℝ) = 0 := by simpa using hpα
    have : p.coeff 0 = 0 := by exact_mod_cast h'
    rw [Polynomial.leadingCoeff, hD0, this] at hlead
    exact lt_irrefl 0 hlead
  have hcD : 1 ≤ p.coeff D := by rw [← hD]; exact hlead
  have hsum : ∀ z : ℝ, Polynomial.aeval z p = ∑ j ∈ Finset.range (D + 1), (p.coeff j : ℝ) * z ^ j := by
    intro z
    rw [Polynomial.aeval_eq_sum_range, hD]
    simp [zsmul_eq_mul]
  have h0 : ∑ j ∈ Finset.range (D + 1), (p.coeff j : ℝ) * A (ind n) ^ j = 0 := by
    rw [← hsum, A_ind hn]; exact hpα
  -- finitely many truncations are roots
  have hq0 : p.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℝ))).2 hp0
  have hfin : {i | ∑ j ∈ Finset.range (D + 1), (p.coeff j : ℝ) * A (tr n i) ^ j = 0}.Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot hq0).preimage
      ((A_tr_strictMono hn).injective.injOn)).subset ?_
    intro i hi
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Polynomial.IsRoot.def] at hi ⊢
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def, hsum]; exact hi
  obtain ⟨B, hB⟩ := hfin.bddAbove
  exact core hn p.coeff D hD1 hcD h0 (B + 1)
    (fun i hi hzero => absurd (hB hzero) (by omega)) (sparse_of_limsup n h (4 * D) (by omega))


end Erdos247
