module

public import Mathlib
public import FormalConjecturesProofs.Green31FC
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic

/-!
# Erdős Problem 158, Sidon variant

Statement verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/158.lean` (`erdos_158.variants.isSidon'`).
`IsSidon` is the shared definition from `FormalConjecturesProofs.Green31FC`, which matches
`FormalConjecturesForMathlib/Combinatorics/Basic.lean`.

## Proof

Write `A(x) = |A ∩ [0, x)|`. Suppose, for contradiction, that
`A(N) · N^{-1/2} · (log N)^{1/2} > 30` for all large `N`.

* *Block lemma.* For any family of pairwise disjoint windows `[s, s + u)`, the ordered pairs
  `(a, a')`, `a ≠ a'`, of elements of `A` lying in a common window have pairwise distinct
  differences `a' - a ∈ (-u, u)` (Sidon), so `∑ (X² - X) ≤ 2u` where `X` is the window count.
* One window `[0, R²)` gives `A(R²) ≤ 2R`.
* Take `k = r²`, `u = 4^k`, and split `[4^k, 4^{2k})` into the base-4 ranges
  `[4^j, 4^{j+1})`, `k ≤ j < 2k`, each cut into `3 · 4^{j-k}` windows of length `u`.
  The block lemma and `A(4^{2k}) ≤ 2u` give `∑ X² ≤ 4u`; Cauchy–Schwarz inside each range gives
  `∑_j n_j² / 4^j ≤ 12`, where `n_j = A(4^{j+1}) - A(4^j)`.
* Cauchy–Schwarz over `j` gives `(∑_j n_j / 2^j)² ≤ 12 k`, while Abel summation and the
  hypothesis give `∑_j n_j / 2^j ≥ ∑_{j=k+1}^{2k} A(4^j)/2^j - 2 ≥ 10 r - 2`.
  Since `k = r²`, `(10r - 2)² > 12 r²`, a contradiction.

So the liminf is at most `30`.
-/

@[expose] public section

open Filter Real Finset

namespace Erdos158SidonFC

open scoped Classical in
/-- Number of elements of `A` in `[s, e)`. -/
noncomputable def cnt (A : Set ℕ) (s e : ℕ) : ℕ := ((Finset.Ico s e).filter (· ∈ A)).card

lemma cnt_add (A : Set ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cnt A a c = cnt A a b + cnt A b c := by
  classical
  unfold cnt
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

lemma cnt_mono_left (A : Set ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cnt A b c ≤ cnt A a c := by
  rw [cnt_add A hab hbc]; omega

lemma cnt_blocks (A : Set ℕ) (s u : ℕ) (q : ℕ) :
    cnt A s (s + q * u) = ∑ i ∈ Finset.range q, cnt A (s + i * u) (s + i * u + u) := by
  induction q with
  | zero => simp [cnt]
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih, show s + (q + 1) * u = s + q * u + u by ring,
      cnt_add A (b := s + q * u) (Nat.le_add_right _ _) (Nat.le_add_right _ _)]

lemma ncard_eq_cnt (A : Set ℕ) (N : ℕ) : (A ∩ Set.Iio N).ncard = cnt A 0 N := by
  classical
  unfold cnt
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

/-- **Block lemma.** For pairwise disjoint windows of length `u`, a Sidon set has
`∑ (X² - X) ≤ 2u`, `X` the number of its elements in a window. -/
lemma block_bound {A : Set ℕ} (hA : IsSidon A) {ι : Type*} (I : Finset ι) (st : ι → ℕ) (u : ℕ)
    (hdisj : ∀ x ∈ I, ∀ y ∈ I, ∀ a, st x ≤ a → a < st x + u → st y ≤ a → a < st y + u →
      x = y) :
    ∑ x ∈ I, (cnt A (st x) (st x + u) * cnt A (st x) (st x + u) - cnt A (st x) (st x + u))
      ≤ 2 * u := by
  classical
  set S : ι → Finset ℕ := fun x => (Finset.Ico (st x) (st x + u)).filter (· ∈ A) with hS
  have hcnt : ∀ x, cnt A (st x) (st x + u) = (S x).card := fun x => by
    simp only [cnt, hS]
  simp_rw [hcnt, ← Finset.offDiag_card, ← Finset.card_sigma]
  let f : (Σ _ : ι, ℕ × ℕ) → ℤ := fun p => (p.2.2 : ℤ) - p.2.1
  have hmaps : ∀ p ∈ I.sigma (fun x => (S x).offDiag), f p ∈ Finset.Ioo (-(u : ℤ)) u := by
    rintro ⟨x, a, a'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_offDiag, hS, Finset.mem_filter,
      Finset.mem_Ico] at hp
    simp only [f, Finset.mem_Ioo]
    omega
  have hinj : Set.InjOn f (I.sigma (fun x => (S x).offDiag)) := by
    rintro ⟨x, a, a'⟩ hp ⟨y, c, c'⟩ hq hf
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag, hS,
      Finset.mem_filter, Finset.mem_Ico] at hp hq
    simp only [f] at hf
    have hsum : a' + c = c' + a := by omega
    rcases hA a' hp.2.2.1.2 c' hq.2.2.1.2 c hq.2.1.2 a hp.2.1.2 hsum with h | h
    · obtain ⟨h1, h2⟩ := h
      have hxy := hdisj x hp.1 y hq.1 a hp.2.1.1.1 hp.2.1.1.2 (h2 ▸ hq.2.1.1.1)
        (h2 ▸ hq.2.1.1.2)
      subst hxy; subst h1; subst h2; rfl
    · exact absurd h.1.symm hp.2.2.2
  calc (I.sigma (fun x => (S x).offDiag)).card ≤ (Finset.Ioo (-(u : ℤ)) u).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ 2 * u := by simp; omega

/-- One window: `A(R²) ≤ 2R`. -/
lemma cnt_sq_le {A : Set ℕ} (hA : IsSidon A) (R : ℕ) : cnt A 0 (R * R) ≤ 2 * R := by
  have h := block_bound hA (I := ({()} : Finset Unit)) (fun _ => 0) (R * R)
    (by intros; rfl)
  simp only [Finset.sum_singleton, zero_add] at h
  set X := cnt A 0 (R * R)
  by_contra hX
  push Not at hX
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [X, cnt] at hX
  have h1 : X * X - X = X * (X - 1) := by rw [Nat.mul_sub_one]
  rw [h1] at h
  have : 2 * R * (2 * R) ≤ X * (X - 1) := Nat.mul_le_mul (by omega) (by omega)
  have : 0 < R * R := Nat.mul_pos hR hR
  nlinarith

lemma cnt_telescope (A : Set ℕ) (f : ℕ → ℕ) (hf : Monotone f) {k n : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Ico k n, cnt A (f j) (f (j + 1)) = cnt A (f k) (f n) := by
  induction n, hkn using Nat.le_induction with
  | base => simp [cnt]
  | succ n hkn ih =>
    rw [Finset.sum_Ico_succ_top hkn, ih, ← cnt_add A (hf hkn) (hf (Nat.le_succ n))]

lemma abel (a : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Ico k n, (a (j + 1) - a j) / 2 ^ j
      = ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j / 2 ^ j + a n / 2 ^ n - a k / 2 ^ k := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [Finset.sum_Ico_succ_top hkn, ih, Finset.sum_Ico_succ_top (by omega : k + 1 ≤ n + 1),
      pow_succ]
    field_simp
    ring

lemma four_pow_eq (k j : ℕ) (hkj : k ≤ j) : 4 ^ (j - k) * 4 ^ k = 4 ^ j := by
  rw [← pow_add, Nat.sub_add_cancel hkj]

/-- The windows of range `j`: start `4^j + i·4^k`, `i < 3·4^{j-k}`. -/
lemma range_blocks (A : Set ℕ) (k j : ℕ) (hkj : k ≤ j) :
    cnt A (4 ^ j) (4 ^ (j + 1)) = ∑ i ∈ Finset.range (3 * 4 ^ (j - k)),
      cnt A (4 ^ j + i * 4 ^ k) (4 ^ j + i * 4 ^ k + 4 ^ k) := by
  rw [← cnt_blocks]
  congr 1
  rw [mul_assoc, four_pow_eq k j hkj, pow_succ]; ring

/-- `∑_{k ≤ j < 2k} n_j² / 4^j ≤ 12`. -/
lemma range_sum {A : Set ℕ} (hA : IsSidon A) (k : ℕ) :
    ∑ j ∈ Finset.Ico k (2 * k), ((cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ)) ^ 2 / 4 ^ j ≤ 12 := by
  set u := 4 ^ k with hu
  set X : ℕ → ℕ → ℕ := fun j i => cnt A (4 ^ j + i * u) (4 ^ j + i * u + u) with hX
  set I := (Finset.Ico k (2 * k)).sigma (fun j => Finset.range (3 * 4 ^ (j - k))) with hI
  -- the block lemma on all windows
  have hwin : ∀ j ∈ Finset.Ico k (2 * k), ∀ i ∈ Finset.range (3 * 4 ^ (j - k)),
      4 ^ j + i * u + u ≤ 4 ^ (j + 1) := by
    intro j hj i hi
    simp only [Finset.mem_Ico, Finset.mem_range] at hj hi
    have h1 : (i + 1) * u ≤ 3 * 4 ^ (j - k) * u := Nat.mul_le_mul_right _ hi
    have h2 : 3 * 4 ^ (j - k) * u = 3 * 4 ^ j := by
      rw [hu, mul_assoc, four_pow_eq k j hj.1]
    rw [pow_succ]; nlinarith
  have hblock := block_bound hA I (fun p => 4 ^ p.1 + p.2 * u) u (by
    rintro ⟨j, i⟩ hp ⟨j', i'⟩ hq a h1 h2 h3 h4
    simp only [hI, Finset.mem_sigma] at hp hq
    have w1 := hwin j hp.1 i hp.2
    have w2 := hwin j' hq.1 i' hq.2
    simp only at h1 h2 h3 h4
    have hjj : j = j' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : 4 ^ (j + 1) ≤ 4 ^ j' := Nat.pow_le_pow_right (by norm_num) h
        omega
      · have : 4 ^ (j' + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h
        omega
    subst hjj
    have hu0 : 0 < u := by positivity
    have hii : i = i' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : (i + 1) * u ≤ i' * u := Nat.mul_le_mul_right _ h
        nlinarith
      · have : (i' + 1) * u ≤ i * u := Nat.mul_le_mul_right _ h
        nlinarith
    subst hii; rfl)
  rw [Finset.sum_sigma] at hblock
  change ∑ j ∈ _, ∑ i ∈ _, (X j i * X j i - X j i) ≤ 2 * u at hblock
  -- total count
  have htot : ∑ j ∈ Finset.Ico k (2 * k), ∑ i ∈ Finset.range (3 * 4 ^ (j - k)), X j i
      ≤ 2 * u := by
    have : ∑ j ∈ Finset.Ico k (2 * k), ∑ i ∈ Finset.range (3 * 4 ^ (j - k)), X j i
        = cnt A (4 ^ k) (4 ^ (2 * k)) := by
      rw [← cnt_telescope A (fun j => 4 ^ j) (pow_right_mono₀ (by norm_num)) (by omega :
        k ≤ 2 * k)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [range_blocks A k j (Finset.mem_Ico.1 hj).1]
    rw [this]
    calc cnt A (4 ^ k) (4 ^ (2 * k)) ≤ cnt A 0 (4 ^ (2 * k)) :=
          cnt_mono_left A (Nat.zero_le _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = cnt A 0 (u * u) := by rw [hu, ← pow_add, two_mul]
      _ ≤ 2 * u := cnt_sq_le hA u
  have hsq : ∑ j ∈ Finset.Ico k (2 * k), ∑ i ∈ Finset.range (3 * 4 ^ (j - k)), X j i ^ 2
      ≤ 4 * u := by
    have : ∀ j i, X j i ^ 2 = (X j i * X j i - X j i) + X j i := fun j i => by
      rw [sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
    simp_rw [this, Finset.sum_add_distrib]
    omega
  -- Cauchy–Schwarz inside each range
  have hcs : ∀ j ∈ Finset.Ico k (2 * k), ((cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ)) ^ 2 / 4 ^ j
      ≤ 3 * (∑ i ∈ Finset.range (3 * 4 ^ (j - k)), (X j i : ℝ) ^ 2) / u := by
    intro j hj
    have hkj := (Finset.mem_Ico.1 hj).1
    rw [range_blocks A k j hkj]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (3 * 4 ^ (j - k)))
      (f := fun i => (X j i : ℝ))
    simp only [Finset.card_range] at h
    push_cast
    have h4 : (4 : ℝ) ^ j = 4 ^ (j - k) * u := by
      rw [hu]; exact_mod_cast (four_pow_eq k j hkj).symm
    have hu0 : (0 : ℝ) < u := by positivity
    have hp : (0 : ℝ) < 4 ^ (j - k) := by positivity
    rw [h4, div_le_div_iff₀ (by positivity) hu0]
    calc (∑ i ∈ Finset.range (3 * 4 ^ (j - k)), (X j i : ℝ)) ^ 2 * u
        ≤ ((3 * 4 ^ (j - k) : ℕ) : ℝ) * (∑ i ∈ Finset.range (3 * 4 ^ (j - k)),
            (X j i : ℝ) ^ 2) * u := by gcongr
      _ = _ := by push_cast; ring
  calc ∑ j ∈ Finset.Ico k (2 * k), ((cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ)) ^ 2 / 4 ^ j
      ≤ ∑ j ∈ Finset.Ico k (2 * k),
          3 * (∑ i ∈ Finset.range (3 * 4 ^ (j - k)), (X j i : ℝ) ^ 2) / u :=
        Finset.sum_le_sum hcs
    _ = 3 * (∑ j ∈ Finset.Ico k (2 * k), ∑ i ∈ Finset.range (3 * 4 ^ (j - k)),
          (X j i : ℝ) ^ 2) / u := by rw [← Finset.sum_div, Finset.mul_sum]
    _ ≤ 3 * (4 * u) / u := by
        gcongr
        exact_mod_cast hsq
    _ = 12 := by
        have : (u : ℝ) ≠ 0 := by positivity
        field_simp; ring

/-- The contradiction: no infinite Sidon set has `A(4^j)/2^j > 10/r` for all
`r² < j ≤ 2r²`. -/
lemma key {A : Set ℕ} (hA : IsSidon A) (r : ℕ) (hr : 1 ≤ r)
    (h : ∀ j ∈ Finset.Ico (r ^ 2 + 1) (2 * r ^ 2 + 1),
      (10 : ℝ) / r < (cnt A 0 (4 ^ j) : ℝ) / 2 ^ j) : False := by
  set k := r ^ 2 with hk
  set a : ℕ → ℝ := fun j => (cnt A 0 (4 ^ j) : ℝ) with ha
  have hn : ∀ j, (cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ) = a (j + 1) - a j := fun j => by
    simp only [ha]
    rw [cnt_add A (Nat.zero_le (4 ^ j)) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))]
    push_cast; ring
  set L := ∑ j ∈ Finset.Ico k (2 * k), (a (j + 1) - a j) / 2 ^ j with hL
  -- upper bound
  have hup : L ^ 2 ≤ 12 * k := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico k (2 * k))
      (f := fun j => (a (j + 1) - a j) / 2 ^ j)
    have h2 := range_sum hA k
    simp only [Nat.card_Ico, show 2 * k - k = k by omega] at h1
    have h3 : ∑ i ∈ Finset.Ico k (2 * k), ((a (i + 1) - a i) / 2 ^ i) ^ 2
        = ∑ j ∈ Finset.Ico k (2 * k), ((cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ)) ^ 2 / 4 ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hn, div_pow, ← pow_mul, pow_mul']; norm_num
    rw [h3] at h1
    calc L ^ 2 ≤ (k : ℝ) * _ := h1
      _ ≤ k * 12 := by gcongr
      _ = 12 * k := by ring
  -- lower bound
  have hak : a k / 2 ^ k ≤ 2 := by
    have : cnt A 0 (4 ^ k) ≤ 2 * 2 ^ k := by
      have := cnt_sq_le hA (2 ^ k)
      rwa [← mul_pow, show 2 * 2 = 4 by norm_num] at this
    rw [div_le_iff₀ (by positivity)]
    simp only [ha]; exact_mod_cast this
  have hsum : (10 : ℝ) * r ≤ ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), a j / 2 ^ j := by
    calc (10 : ℝ) * r = ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), (10 : ℝ) / r := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * k + 1 - (k + 1) = k by omega, hk]
          have : (r : ℝ) ≠ 0 := by positivity
          simp only [nsmul_eq_mul]; push_cast; field_simp
      _ ≤ _ := Finset.sum_le_sum fun j hj => (h j hj).le
  have hlow : 10 * r - 2 ≤ L := by
    rw [hL, abel a (by omega : k ≤ 2 * k)]
    have : 0 ≤ a (2 * k) / 2 ^ (2 * k) := by simp only [ha]; positivity
    linarith
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (k : ℝ) = (r : ℝ) ^ 2 := by simp [hk]
  rw [hk'] at hup
  nlinarith

end Erdos158SidonFC

namespace Erdos158

open Erdos158SidonFC

-- `hAinf` is not needed: the bound holds for every Sidon set.
set_option linter.unusedVariables false in
/-- Let `A` be an infinite Sidon set. Then
`liminf |A ∩ {1, ..., N}| * N ^ (- 1 / 2) * (log N) ^ (1 / 2) < ∞`. This is proved in [ESS94]. -/
theorem erdos_158.variants.isSidon' {A : Set ℕ} (hAinf : A.Infinite) (hAsid : IsSidon A) :
    liminf (fun N ↦ ENNReal.ofReal ((A ∩ .Iio N).ncard * N ^ (- 1 / 2 : ℝ) * log N ^ (1 / 2 : ℝ)))
      atTop < ⊤ := by
  refine lt_of_le_of_lt (b := ENNReal.ofReal 30) ?_ ENNReal.ofReal_lt_top
  apply Filter.liminf_le_of_frequently_le'
  by_contra hfr
  rw [Filter.not_frequently] at hfr
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hfr
  set r := N0 + 1 with hr
  apply key hAsid r (by omega)
  intro j hj
  have hj' := Finset.mem_Ico.1 hj
  have hrj : r ≤ j := by nlinarith
  have hjN : N0 ≤ 4 ^ j := by
    have : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
    omega
  have hx := hN0 (4 ^ j) hjN
  have h30 : (30 : ℝ) < (A ∩ Set.Iio (4 ^ j)).ncard * ((4 ^ j : ℕ) : ℝ) ^ (- 1 / 2 : ℝ) *
      log ((4 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    by_contra hle
    push Not at hle
    exact hx (ENNReal.ofReal_le_ofReal hle)
  rw [ncard_eq_cnt] at h30
  set c : ℝ := (cnt A 0 (4 ^ j) : ℝ)
  have hc : 0 ≤ c := by positivity
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have e1 : ((4 ^ j : ℕ) : ℝ) ^ (- 1 / 2 : ℝ) = (2 ^ j)⁻¹ := by
    rw [show (- 1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, show ((4 ^ j : ℕ) : ℝ) = (2 ^ j) ^ 2 by
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq h2j.le]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have e2 : log ((4 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 3 * r := by
    rw [← Real.sqrt_eq_rpow, Nat.cast_pow, Real.log_pow]
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have hl0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hjr : (j : ℝ) ≤ 2 * (r : ℝ) ^ 2 + 1 := by
      have : j ≤ 2 * r ^ 2 + 1 := by omega
      exact_mod_cast this
    have hjr2 : (j : ℝ) * Real.log 4 ≤ (3 * r) ^ 2 := by
      have : (j : ℝ) * Real.log 4 ≤ (2 * (r : ℝ) ^ 2 + 1) * 3 :=
        mul_le_mul hjr hl4 hl0 (by positivity)
      nlinarith
    calc √((j : ℝ) * Real.log 4) ≤ √((3 * r) ^ 2) := Real.sqrt_le_sqrt hjr2
      _ = 3 * r := Real.sqrt_sq (by positivity)
  rw [e1] at h30
  have h30' : (30 : ℝ) < c * (2 ^ j)⁻¹ * (3 * r) := by
    refine lt_of_lt_of_le h30 ?_
    gcongr
  rw [div_lt_div_iff₀ (by positivity) h2j]
  rw [← div_eq_mul_inv] at h30'
  rw [div_mul_eq_mul_div, lt_div_iff₀ h2j] at h30'
  nlinarith

end Erdos158
