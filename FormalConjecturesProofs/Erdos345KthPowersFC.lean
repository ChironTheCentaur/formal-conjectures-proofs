module

public import Mathlib

/-!
# Erdős Problem 345: the positive `k`-th powers are additively complete

We prove `Erdos345.kthPowers_isAddComplete` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/345.lean` @ `5df6107b116f`): for every `k ≥ 1`, every
sufficiently large natural number is a sum of distinct positive `k`-th powers
(Sprague 1948; the upstream file cites Kim 2017). The definitions `subsetSums`, `IsAddComplete`
(from `FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean`) and `kthPowers`, and
the theorem statement, are copied verbatim from upstream @ `5df6107b116f`.

The argument is our own and elementary (the cited sources were not reachable from our build
environment).

* **Thue–Morse gadgets.** For a step `a ≥ 1` split `x, x + a, …, x + (2^k - 1) a` by the parity of
  the binary digit sum of the index into `E` and `O`. Then
  `∑_{E} n^k = ∑_{O} n^k + c₀ a^k` with `c₀ = k! ∏_{i<k} 2^i`: the difference is the iterated
  difference `Δ_{a 2^{k-1}} ⋯ Δ_{2a} Δ_a` of `X^k`, computed through `Polynomial.taylor`
  (`Dp_pow`). So a gadget behaves like a single summand of size `c₀ a^k` that may be "switched on".
* **Levels.** With `a₀ = 2^k` and `Q = c₀ a₀^k`, level `i` consists of the `a₀ 2^i` interleaved
  gadgets of step `a₀ 2^i` starting at `M_i, M_i + 1, …`; they tile `[M_i, M_i + a₀ 2^i 2^k)`.
  Each one is worth `Q · (2^i)^k`, and the Brown condition (`cov_ext`) holds level by level,
  so the subset sums contain `c + Q t` for all `t < ℓ` with `ℓ ≥ a₀ 2^m (2^m)^k` after `m + 1`
  levels.
* **Residues.** The `k`-th powers of `1 + Q j`, `j < Q`, are `≡ 1 (mod Q)`, so their partial sums
  fix every residue class mod `Q` (`residue`). This yields a run of `Q ℓ - S` consecutive sums
  that beats `N₀^k`, where `N₀` exceeds every base used so far.
* **Extension.** Adding `n^k` for `n = N₀, N₀ + 1, …` keeps the run longer than the next power
  because `(n + 1)^k ≤ 2 n^k` for `n ≥ 2k` (`extend`).
-/

@[expose] public section

variable {M : Type*} [AddCommMonoid M]

/-- The set of subset sums of a set `A ⊆ M`. -/
def subsetSums (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

variable [Preorder M]

/-- A set `A ⊆ M` is complete if every sufficiently large element of `M` is a subset sum of `A`. -/
def IsAddComplete (A : Set M) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subsetSums A

namespace Erdos345

/-- The set of $k$-th powers of positive integers. -/
def kthPowers (k : ℕ) : Set ℕ :=
  {x | ∃ n : ℕ, 0 < n ∧ n ^ k = x}

end Erdos345

namespace Erdos345KthPowersFC

open Polynomial
noncomputable def Dp (a : ℕ) : ℕ → ℤ[X] → ℤ[X]
  | 0, P => P
  | m + 1, P => taylor ((a * 2 ^ m : ℕ) : ℤ) (Dp a m P) - Dp a m P

def Df (a : ℕ) : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, x => f x
  | m + 1, f, x => Df a m f (x + a * 2 ^ m) - Df a m f x

lemma Df_eval (a : ℕ) (P : ℤ[X]) :
    ∀ m x, Df a m (fun y => P.eval (y : ℤ)) x = (Dp a m P).eval (x : ℤ)
  | 0, x => rfl
  | m + 1, x => by
    simp only [Df, Dp, Df_eval a P m, eval_sub, taylor_eval]
    push_cast; ring_nf

lemma hasse_top (Q : ℤ[X]) (e j : ℕ) (hQ : ∀ i, e < i → Q.coeff i = 0) (hj : e ≤ j) :
    hasseDeriv j Q = C (Q.coeff j) := by
  ext n
  rw [hasseDeriv_coeff, coeff_C]
  rcases n with _ | n
  · simp
  · rw [hQ _ (by omega)]; simp

lemma hasse_sub (Q : ℤ[X]) (e : ℕ) (he : 1 ≤ e) (hQ : ∀ i, e < i → Q.coeff i = 0) :
    hasseDeriv (e - 1) Q = C (Q.coeff (e - 1)) + C ((e : ℤ) * Q.coeff e) * X := by
  ext n
  rw [hasseDeriv_coeff, coeff_add, coeff_C, coeff_C_mul_X]
  rcases n with _ | _ | n
  · simp
  · have h : 0 + 1 + (e - 1) = e := by omega
    have hc : e.choose (e - 1) = e := by
      rw [Nat.choose_symm_of_eq_add (by omega : e = (e - 1) + 1)]; simp
    rw [h, hc]; simp
  · rw [hQ _ (by omega)]; simp

lemma step_coeff (r : ℤ) (Q : ℤ[X]) (e : ℕ) (he : 1 ≤ e) (hQ : ∀ i, e < i → Q.coeff i = 0) :
    (∀ j, e - 1 < j → (taylor r Q - Q).coeff j = 0) ∧
      (taylor r Q - Q).coeff (e - 1) = (e : ℤ) * r * Q.coeff e := by
  constructor
  · intro j hj
    rw [coeff_sub, taylor_coeff, hasse_top Q e j hQ (by omega), eval_C, sub_self]
  · rw [coeff_sub, taylor_coeff, hasse_sub Q e he hQ]
    simp; ring

lemma Dp_coeff (a n : ℕ) (P : ℤ[X]) (hP : ∀ j, n < j → P.coeff j = 0) :
    ∀ m, m ≤ n → (∀ j, n - m < j → (Dp a m P).coeff j = 0) ∧
      (Dp a m P).coeff (n - m) =
        (n.descFactorial m : ℤ) * (∏ i ∈ Finset.range m, ((a * 2 ^ i : ℕ) : ℤ)) * P.coeff n
  | 0, _ => by simpa [Dp] using hP
  | m + 1, hm => by
    obtain ⟨h1, h2⟩ := Dp_coeff a n P hP m (by omega)
    obtain ⟨s1, s2⟩ := step_coeff ((a * 2 ^ m : ℕ) : ℤ) (Dp a m P) (n - m) (by omega) h1
    refine ⟨fun j hj => s1 j (by omega), ?_⟩
    rw [show n - (m + 1) = n - m - 1 by omega]
    simp only [Dp]
    rw [s2, h2, Nat.descFactorial_succ, Finset.prod_range_succ]
    push_cast [show m ≤ n by omega]
    ring

lemma Dp_pow (a k : ℕ) (x : ℤ) :
    (Dp a k (X ^ k)).eval x = (k.factorial : ℤ) * ∏ i ∈ Finset.range k, ((a * 2 ^ i : ℕ) : ℤ) := by
  have hP : ∀ j, k < j → ((X : ℤ[X]) ^ k).coeff j = 0 := by
    intro j hj; rw [coeff_X_pow]; simp; omega
  obtain ⟨h1, h2⟩ := Dp_coeff a k (X ^ k) hP k le_rfl
  have : Dp a k (X ^ k) = C ((Dp a k (X ^ k)).coeff 0) := by
    ext j; rw [coeff_C]; rcases j with _ | j
    · simp
    · rw [h1 _ (by omega)]; simp
  rw [this, eval_C]
  simp only [Nat.sub_self] at h2
  rw [h2, Nat.descFactorial_self]; simp

/-- Thue–Morse gadget: the two halves of `x, x + a, …, x + (2^m - 1) a`. -/
def gp (a : ℕ) : ℕ → ℕ → Finset ℕ × Finset ℕ
  | 0, x => ({x}, ∅)
  | m + 1, x => ((gp a m (x + a * 2 ^ m)).1 ∪ (gp a m x).2,
      (gp a m (x + a * 2 ^ m)).2 ∪ (gp a m x).1)

lemma gp_mem (a : ℕ) : ∀ m x y, (y ∈ (gp a m x).1 ∨ y ∈ (gp a m x).2) →
    ∃ t < 2 ^ m, y = x + a * t
  | 0, x, y, h => by
    simp only [gp, Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    exact ⟨0, by simp, by simp [h]⟩
  | m + 1, x, y, h => by
    simp only [gp, Finset.mem_union] at h
    have hA : y ∈ (gp a m (x + a * 2 ^ m)).1 ∨ y ∈ (gp a m (x + a * 2 ^ m)).2 →
        ∃ t < 2 ^ (m + 1), y = x + a * t := by
      intro h'
      obtain ⟨t, ht, rfl⟩ := gp_mem a m _ y h'
      exact ⟨2 ^ m + t, by rw [pow_succ]; omega, by ring⟩
    have hB : y ∈ (gp a m x).1 ∨ y ∈ (gp a m x).2 → ∃ t < 2 ^ (m + 1), y = x + a * t := by
      intro h'
      obtain ⟨t, ht, rfl⟩ := gp_mem a m _ y h'
      exact ⟨t, by rw [pow_succ]; omega, rfl⟩
    rcases h with (h | h) | (h | h)
    · exact hA (Or.inl h)
    · exact hB (Or.inr h)
    · exact hA (Or.inr h)
    · exact hB (Or.inl h)

lemma gp_lo (a m x y : ℕ) (h : y ∈ (gp a m x).1 ∨ y ∈ (gp a m x).2) : x ≤ y := by
  obtain ⟨t, -, rfl⟩ := gp_mem a m x y h; omega

lemma gp_hi (a m x y : ℕ) (ha : 0 < a) (h : y ∈ (gp a m x).1 ∨ y ∈ (gp a m x).2) :
    y < x + a * 2 ^ m := by
  obtain ⟨t, ht, rfl⟩ := gp_mem a m x y h
  have := Nat.mul_lt_mul_of_pos_left ht ha
  omega

lemma gp_disj (a : ℕ) (ha : 0 < a) : ∀ m x, Disjoint (gp a m x).1 (gp a m x).2
  | 0, x => by simp [gp]
  | m + 1, x => by
    have I1 := gp_disj a ha m (x + a * 2 ^ m)
    have I2 := gp_disj a ha m x
    have sep : ∀ y z, (y ∈ (gp a m (x + a * 2 ^ m)).1 ∨ y ∈ (gp a m (x + a * 2 ^ m)).2) →
        (z ∈ (gp a m x).1 ∨ z ∈ (gp a m x).2) → y ≠ z := by
      intro y z hy hz
      have := gp_lo a m _ y hy
      have := gp_hi a m x z ha hz
      omega
    simp only [gp]
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨I1, Finset.disjoint_left.2 fun y hy hz => sep y y (Or.inl hy) (Or.inl hz) rfl⟩,
      Finset.disjoint_left.2 fun y hy hz => sep y y (Or.inr hz) (Or.inr hy) rfl, I2.symm⟩

lemma gp_sum (a : ℕ) (ha : 0 < a) (f : ℕ → ℤ) : ∀ m x,
    ∑ y ∈ (gp a m x).1, f y - ∑ y ∈ (gp a m x).2, f y = Df a m f x
  | 0, x => by simp [gp, Df]
  | m + 1, x => by
    have sep : ∀ y, (y ∈ (gp a m (x + a * 2 ^ m)).1 ∨ y ∈ (gp a m (x + a * 2 ^ m)).2) →
        (y ∈ (gp a m x).1 ∨ y ∈ (gp a m x).2) → False := by
      intro y hy hz
      have := gp_lo a m _ y hy
      have := gp_hi a m x y ha hz
      omega
    simp only [gp, Df]
    rw [Finset.sum_union (Finset.disjoint_left.2 fun y hy hz => sep y (Or.inl hy) (Or.inr hz)),
      Finset.sum_union (Finset.disjoint_left.2 fun y hy hz => sep y (Or.inr hy) (Or.inl hz)),
      ← gp_sum a ha f m (x + a * 2 ^ m), ← gp_sum a ha f m x]
    ring


/-- The constant `k! · ∏_{i<k} 2^i`. -/
def c0 (k : ℕ) : ℕ := k.factorial * ∏ i ∈ Finset.range k, 2 ^ i

lemma c0_pos (k : ℕ) : 0 < c0 k :=
  Nat.mul_pos (Nat.factorial_pos k) (Finset.prod_pos fun _ _ => by positivity)

lemma gadget (k a x : ℕ) (ha : 0 < a) :
    ∑ y ∈ (gp a k x).1, y ^ k = ∑ y ∈ (gp a k x).2, y ^ k + c0 k * a ^ k := by
  have h1 := gp_sum a ha (fun y => ((X : ℤ[X]) ^ k).eval (y : ℤ)) k x
  rw [Df_eval, Dp_pow] at h1
  simp only [eval_pow, eval_X] at h1
  have h2 : (∏ i ∈ Finset.range k, ((a * 2 ^ i : ℕ) : ℤ)) =
      (a : ℤ) ^ k * ∏ i ∈ Finset.range k, ((2 ^ i : ℕ) : ℤ) := by
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [h2] at h1
  zify
  simp only [c0]
  push_cast at h1 ⊢
  linarith


section Cover
variable (k : ℕ)

/-- `Cov k F c q ℓ`: subset sums of `k`-th powers of bases in `F` hit `c + q t` for all `t < ℓ`. -/
def Cov (F : Finset ℕ) (c q ℓ : ℕ) : Prop :=
  ∀ t < ℓ, ∃ S ⊆ F, ∑ n ∈ S, n ^ k = c + q * t

variable {k}

lemma cov_ext {F E O : Finset ℕ} {c q ℓ h : ℕ} (hc : Cov k F c q ℓ)
    (hFE : Disjoint F E) (hFO : Disjoint F O)
    (hsum : ∑ n ∈ E, n ^ k = ∑ n ∈ O, n ^ k + q * h) (hh : h ≤ ℓ) :
    Cov k (F ∪ E ∪ O) (c + ∑ n ∈ O, n ^ k) q (ℓ + h) := by
  intro t ht
  by_cases htl : t < ℓ
  · obtain ⟨S, hS, hs⟩ := hc t htl
    refine ⟨S ∪ O, Finset.union_subset (hS.trans (by intro y hy; simp [hy]))
      (by intro y hy; simp [hy]), ?_⟩
    rw [Finset.sum_union (Finset.disjoint_of_subset_left hS hFO), hs]; ring
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + h := ⟨t - h, by omega⟩
    obtain ⟨S, hS, hs⟩ := hc u (by omega)
    refine ⟨S ∪ E, Finset.union_subset (hS.trans (by intro y hy; simp [hy]))
      (by intro y hy; simp [hy]), ?_⟩
    rw [Finset.sum_union (Finset.disjoint_of_subset_left hS hFE), hs, hsum]; ring

/-- One level: `a0 · 2^i` interleaved gadgets of step `a0 · 2^i` tiling `[Mi, Mi + a0 2^i 2^k)`. -/
lemma level (a0 i Mi : ℕ) (ha0 : 0 < a0) :
    ∀ r ≤ a0 * 2 ^ i, ∀ F c ℓ, Cov k F c (c0 k * a0 ^ k) ℓ → (∀ y ∈ F, y < Mi) →
      (2 ^ i) ^ k ≤ ℓ → ∃ F' c' ℓ', Cov k F' c' (c0 k * a0 ^ k) ℓ' ∧
        ℓ + r * (2 ^ i) ^ k ≤ ℓ' ∧
        ∀ y ∈ F', y ∈ F ∨ (Mi ≤ y ∧ y < Mi + a0 * 2 ^ i * 2 ^ k ∧ (y - Mi) % (a0 * 2 ^ i) < r)
  | 0, _, F, c, ℓ, hc, _, _ => ⟨F, c, ℓ, hc, by simp, fun y hy => Or.inl hy⟩
  | r + 1, hr, F, c, ℓ, hc, hF, hℓ => by
    obtain ⟨F', c', ℓ', hc', hℓ', hF'⟩ := level a0 i Mi ha0 r (by omega) F c ℓ hc hF hℓ
    set a := a0 * 2 ^ i with ha_def
    have ha : 0 < a := by positivity
    set x := Mi + r
    have gmem : ∀ y, (y ∈ (gp a k x).1 ∨ y ∈ (gp a k x).2) →
        Mi ≤ y ∧ y < Mi + a * 2 ^ k ∧ (y - Mi) % a = r := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := gp_mem a k x y hy
      refine ⟨by omega, ?_, ?_⟩
      · have : a * (t + 1) ≤ a * 2 ^ k := Nat.mul_le_mul_left _ ht
        rw [mul_add, mul_one] at this; omega
      · rw [show Mi + r + a * t - Mi = r + a * t by omega, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
    have notin : ∀ y, (y ∈ (gp a k x).1 ∨ y ∈ (gp a k x).2) → y ∉ F' := by
      intro y hy hyF
      obtain ⟨h1, -, h3⟩ := gmem y hy
      rcases hF' y hyF with h | ⟨-, -, h⟩
      · have := hF y h; omega
      · omega
    refine ⟨F' ∪ (gp a k x).1 ∪ (gp a k x).2, c' + ∑ n ∈ (gp a k x).2, n ^ k,
      ℓ' + (2 ^ i) ^ k, cov_ext hc'
        (Finset.disjoint_left.2 fun y hyF hy => notin y (Or.inl hy) hyF)
        (Finset.disjoint_left.2 fun y hyF hy => notin y (Or.inr hy) hyF)
        ?_ (le_trans hℓ (by omega)), by nlinarith, ?_⟩
    · rw [gadget k a x ha, ha_def, mul_pow, mul_assoc]
    · intro y hy
      simp only [Finset.mem_union] at hy
      rcases hy with (hy | hy) | hy
      · rcases hF' y hy with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := gmem y (Or.inl hy); exact Or.inr ⟨h1, h2, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := gmem y (Or.inr hy); exact Or.inr ⟨h1, h2, by omega⟩

/-- Frontier after `i` levels. -/
def Mf (k M0 a0 : ℕ) : ℕ → ℕ
  | 0 => M0
  | i + 1 => Mf k M0 a0 i + a0 * 2 ^ i * 2 ^ k

lemma Mf_ge (M0 a0 : ℕ) : ∀ i, M0 ≤ Mf k M0 a0 i
  | 0 => le_rfl
  | i + 1 => (Mf_ge M0 a0 i).trans (Nat.le_add_right _ _)

lemma Mf_le (M0 a0 : ℕ) : ∀ i, Mf k M0 a0 i + a0 * 2 ^ k ≤ M0 + a0 * 2 ^ k * 2 ^ i
  | 0 => by simp [Mf]
  | i + 1 => by
    have := Mf_le M0 a0 i
    simp only [Mf, pow_succ]
    nlinarith

lemma levels (M0 a0 : ℕ) (ha0 : 2 ^ k ≤ a0) : ∀ i, ∃ F c ℓ, Cov k F c (c0 k * a0 ^ k) ℓ ∧
    (∀ y ∈ F, M0 ≤ y ∧ y < Mf k M0 a0 i) ∧ (2 ^ i) ^ k ≤ ℓ ∧
    ∀ j, i = j + 1 → a0 * 2 ^ j * (2 ^ j) ^ k ≤ ℓ
  | 0 => ⟨∅, 0, 1, fun t ht => ⟨∅, by simp, by simp; omega⟩, by simp, by simp, by simp⟩
  | i + 1 => by
    obtain ⟨F, c, ℓ, hc, hF, hℓ, -⟩ := levels M0 a0 ha0 i
    have ha0' : 0 < a0 := lt_of_lt_of_le (by positivity) ha0
    obtain ⟨F', c', ℓ', hc', hℓ', hF'⟩ := level a0 i (Mf k M0 a0 i) ha0' (a0 * 2 ^ i) le_rfl
      F c ℓ hc (fun y hy => (hF y hy).2) hℓ
    have key : a0 * 2 ^ i * (2 ^ i) ^ k ≤ ℓ' := le_trans (Nat.le_add_left _ _) hℓ'
    refine ⟨F', c', ℓ', hc', ?_, ?_, ?_⟩
    · intro y hy
      have := Mf_ge (k := k) M0 a0 i
      rcases hF' y hy with h | ⟨h1, h2, -⟩
      · have := hF y h; simp only [Mf]; omega
      · simp only [Mf]; omega
    · refine le_trans ?_ key
      rw [pow_succ, mul_pow]
      have : 2 ^ k * (2 ^ i) ^ k ≤ a0 * (2 ^ i) ^ k := Nat.mul_le_mul_right _ ha0
      have h2 : a0 * (2 ^ i) ^ k ≤ a0 * 2 ^ i * (2 ^ i) ^ k := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
      nlinarith
    · intro j hj; obtain rfl : j = i := by omega
      exact key

/-- Residue fix: the `k`-th powers of `1 + Q j`, `j < Q`, are all `≡ 1 (mod Q)`. -/
lemma residue (Q : ℕ) (hQ : 0 < Q) (F : Finset ℕ) (c ℓ : ℕ) (hc : Cov k F c Q ℓ)
    (hF : ∀ y ∈ F, Q * Q + 1 ≤ y) :
    Cov k (F ∪ (Finset.range Q).image (fun j => 1 + Q * j))
      (c + ∑ j ∈ Finset.range Q, (1 + Q * j) ^ k) 1
      (Q * ℓ - ∑ j ∈ Finset.range Q, (1 + Q * j) ^ k) := by
  set Smax := ∑ j ∈ Finset.range Q, (1 + Q * j) ^ k
  have inj : Set.InjOn (fun j => 1 + Q * j) ↑(Finset.range Q) := by
    intro j _ j' _ h; simpa [hQ.ne'] using h
  have psum : ∀ r ≤ Q, (∑ j ∈ Finset.range r, (1 + Q * j) ^ k) % Q = r % Q := by
    intro r _
    have h1 : ∀ j, (1 + Q * j) ^ k % Q = 1 % Q := by
      intro j
      rw [Nat.pow_mod, Nat.add_mul_mod_self_left, ← Nat.pow_mod, one_pow]
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const,
      Finset.card_range, smul_eq_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_one]
  intro t ht
  have hlt : Smax + t < Q * ℓ := by omega
  set r := (Smax + t) % Q
  have hrQ : r < Q := Nat.mod_lt _ hQ
  set s := ∑ j ∈ Finset.range r, (1 + Q * j) ^ k
  have hs : s ≤ Smax := Finset.sum_le_sum_of_subset (Finset.range_mono hrQ.le)
  have hsm : s % Q = r := by rw [psum r hrQ.le]; exact Nat.mod_eq_of_lt hrQ
  have hdvd : Q ∣ Smax + t - s := by
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.sub_mod_eq_zero_of_mod_eq
    rw [hsm]
  obtain ⟨u, hu⟩ := hdvd
  have hul : u < ℓ := by
    by_contra h
    have : Q * ℓ ≤ Q * u := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨S, hS, hSs⟩ := hc u hul
  have hRr : ∀ y ∈ (Finset.range r).image (fun j => 1 + Q * j), y < Q * Q + 1 := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have : Q * j < Q * Q := Nat.mul_lt_mul_of_pos_left (by omega) hQ
    omega
  refine ⟨S ∪ (Finset.range r).image (fun j => 1 + Q * j), Finset.union_subset
    (hS.trans Finset.subset_union_left)
    ((Finset.image_subset_image (Finset.range_mono hrQ.le)).trans Finset.subset_union_right), ?_⟩
  rw [Finset.sum_union (Finset.disjoint_left.2 fun y hyS hyR => by
      have := hF y (hS hyS); have := hRr y hyR; omega),
    Finset.sum_image (fun j hj j' hj' h => by simpa [hQ.ne'] using h), hSs]
  omega

lemma pow_succ_le_two_mul (k n : ℕ) (hn : 2 * k ≤ n) (hn0 : 0 < n) :
    (n + 1) ^ k ≤ 2 * n ^ k := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : ((n : ℝ) + 1) ≤ n * Real.exp (1 / n) := by
    have := Real.add_one_le_exp (1 / (n : ℝ))
    have h := mul_le_mul_of_nonneg_left this hnr.le
    rwa [mul_add, mul_one_div_cancel hnr.ne', add_comm, mul_one] at h
  have h2 : ((n : ℝ) + 1) ^ k ≤ (n : ℝ) ^ k * Real.exp (k / n) := by
    calc ((n : ℝ) + 1) ^ k ≤ (n * Real.exp (1 / n)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = (n : ℝ) ^ k * Real.exp (k / n) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp
  have h3 : Real.exp (k / n) ≤ 2 := by
    have hkn : (k : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hnr]; have : (2 * k : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have he : Real.exp (1 / 2) ^ 2 < 4 := by
      rw [← Real.exp_nat_mul]; norm_num
      have := Real.exp_one_lt_d9; linarith
    have : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
    exact (Real.exp_le_exp.2 hkn).trans this
  have : ((n : ℝ) + 1) ^ k ≤ 2 * (n : ℝ) ^ k := by
    calc _ ≤ _ := h2
      _ ≤ (n : ℝ) ^ k * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  exact_mod_cast this

lemma extend (F : Finset ℕ) (c ℓ N0 : ℕ) (hc : Cov k F c 1 ℓ) (hF : ∀ y ∈ F, 0 < y ∧ y < N0)
    (hℓ : N0 ^ k ≤ ℓ) (hN : 2 * k ≤ N0) (hN0 : 0 < N0) :
    ∀ j, ∃ F' ℓ', Cov k F' c 1 ℓ' ∧ (∀ y ∈ F', 0 < y ∧ y < N0 + j) ∧ (N0 + j) ^ k ≤ ℓ'
  | 0 => ⟨F, ℓ, hc, by simpa using hF, by simpa using hℓ⟩
  | j + 1 => by
    obtain ⟨F', ℓ', hc', hF', hℓ'⟩ := extend F c ℓ N0 hc hF hℓ hN hN0 j
    have hc'' := cov_ext (E := {N0 + j}) (O := ∅) (h := (N0 + j) ^ k) hc'
      (Finset.disjoint_singleton_right.2 fun h => by have := hF' _ h; omega)
      (Finset.disjoint_empty_right _) (by simp) hℓ'
    simp only [Finset.sum_empty, add_zero, Finset.union_empty] at hc''
    refine ⟨_, _, hc'', ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_union, Finset.mem_singleton] at hy
      rcases hy with hy | rfl
      · have := hF' y hy; omega
      · omega
    · have := pow_succ_le_two_mul k (N0 + j) (by omega) (by omega)
      rw [show N0 + (j + 1) = N0 + j + 1 by ring]; omega

end Cover


end Erdos345KthPowersFC

namespace Erdos345

open Erdos345KthPowersFC

/-- Every set of positive $k$-th powers with $k\geq 1$ is complete [Ki17]. -/
theorem kthPowers_isAddComplete : ∀ k : ℕ, 0 < k → IsAddComplete (kthPowers k) := by
  intro k hk
  set a0 := 2 ^ k with ha0
  set Q := c0 k * a0 ^ k with hQdef
  have hQ : 0 < Q := Nat.mul_pos (c0_pos k) (by positivity)
  set M0 := Q * Q + 1 with hM0
  set Smax := ∑ j ∈ Finset.range Q, (1 + Q * j) ^ k with hSmax
  set m := M0 + Smax + (k * k + k + 1) with hm
  obtain ⟨F, c, ℓ, hc, hF, -, hfin⟩ := levels (k := k) M0 a0 le_rfl (m + 1)
  have hfin := hfin m rfl
  have hres := residue Q hQ F c ℓ hc (fun y hy => (hF y hy).1)
  set N0 := Mf k M0 a0 (m + 1) with hN0
  have hN0up : N0 ≤ M0 + a0 * 2 ^ k * 2 ^ (m + 1) := by
    have := Mf_le (k := k) M0 a0 (m + 1); omega
  have hN0lo : a0 * 2 ^ m * 2 ^ k ≤ N0 := by simp only [hN0, Mf]; omega
  have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
  have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
  -- `N0 ≤ 2 ^ E` with `E = 2k + m + 2`.
  have hN0E : N0 ≤ 2 ^ (2 * k + m + 2) := by
    have e1 : a0 * 2 ^ k * 2 ^ (m + 1) = 2 ^ (2 * k + m + 1) := by
      rw [ha0, ← pow_add, ← pow_add]; ring_nf
    have e2 : 2 ^ m ≤ 2 ^ (2 * k + m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (2 * k + m + 2) = 2 * 2 ^ (2 * k + m + 1) := by rw [pow_succ]; ring
    omega
  have hQl : 2 ^ (k * k + k + m + m * k) ≤ Q * ℓ := by
    have e1 : 2 ^ (k * k + k + m + m * k) = a0 ^ k * (a0 * 2 ^ m * (2 ^ m) ^ k) := by
      rw [ha0, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; ring_nf
    rw [e1, hQdef]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (c0_pos k)) hfin
  have hbig : N0 ^ k + Smax ≤ Q * ℓ := by
    have p1 : N0 ^ k ≤ 2 ^ ((2 * k + m + 2) * k) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hN0E k
    have p2 : Smax < 2 ^ ((2 * k + m + 2) * k) :=
      lt_of_lt_of_le (by omega : Smax < 2 ^ m)
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    have p3 : 2 ^ ((2 * k + m + 2) * k) * 2 ≤ 2 ^ (k * k + k + m + m * k) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have hext := extend (k := k) _ _ _ N0 hres
    (by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hy
      rcases hy with hy | ⟨j, hj, rfl⟩
      · have := hF y hy; omega
      · have : Q * j < Q * Q := Nat.mul_lt_mul_of_pos_left hj hQ
        have := Mf_ge (k := k) M0 a0 (m + 1)
        omega)
    (by omega)
    (by
      have : 2 ^ k * 2 ^ k ≤ N0 := le_trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))) hN0lo
      nlinarith)
    (by have := Mf_ge (k := k) M0 a0 (m + 1); omega)
  rw [IsAddComplete, Filter.eventually_atTop]
  refine ⟨c + Smax, fun b hb => ?_⟩
  obtain ⟨F', ℓ', hc', hF', hℓ'⟩ := hext (b - (c + Smax))
  have hN0pos : 0 < N0 := by have := Mf_ge (k := k) M0 a0 (m + 1); omega
  have ht : b - (c + Smax) < ℓ' :=
    lt_of_lt_of_le (by omega) (le_trans (Nat.le_self_pow hk.ne' _) hℓ')
  obtain ⟨S, hS, hSs⟩ := hc' _ ht
  refine ⟨S.image (· ^ k), ?_, ?_⟩
  · intro v hv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    exact ⟨n, (hF' n (hS hn)).1, rfl⟩
  · rw [Finset.sum_image (fun x _ y _ h => Nat.pow_left_injective hk.ne' h), hSs]
    omega

end Erdos345
