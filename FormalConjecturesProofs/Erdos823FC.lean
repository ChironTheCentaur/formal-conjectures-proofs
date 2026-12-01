module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

/-!
# Erdős Problem 823, totient variant

For every real `α ≥ 1` there are sequences `n k`, `m k` with `φ (n k) = φ (m k)` and
`n k / m k → α`.

Construction. Let `S` be a finite set of primes, `A = ∏ p ∈ S, p`, `D = ∏ p ∈ S, (p - 1)`.
Pick a prime `q ≡ 1 [MOD D]` (as large as we like), write `q - 1 = D * t`, and let `M` be the
product of the primes dividing `t` that are not in `S`. With `n = A * t * M` and `m = q * M`
we get `φ n = D * t * φ M = (q - 1) * φ M = φ m`, and
`n / m = (∏ p ∈ S, p / (p - 1)) * (q - 1) / q`.
Since `∑ 1/p` diverges, the products `∏ p/(p-1)` over primes in `(B, N]` reach any `α`
with overshoot at most a factor `1 + 1/B`.
-/

@[expose] public section


open Filter Topology
open scoped ArithmeticFunction.sigma Nat

namespace Erdos823

/-- The factor `p / (p - 1)` at a prime `p`, and `1` elsewhere. -/
noncomputable def primeWeight (i : ℕ) : ℝ := if i.Prime then (i : ℝ) / ((i : ℝ) - 1) else 1

/-- The reciprocal `1 / p` at a prime `p`, and `0` elsewhere. -/
noncomputable def primeRecip (i : ℕ) : ℝ :=
  Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i

lemma primeRecip_nonneg (i : ℕ) : 0 ≤ primeRecip i := by
  unfold primeRecip
  by_cases hp : i.Prime
  · simp [hp]
  · simp [hp]

lemma one_add_primeRecip_le (i : ℕ) : 1 + primeRecip i ≤ primeWeight i := by
  unfold primeRecip primeWeight
  by_cases hp : i.Prime
  · rw [Set.indicator_of_mem (show i ∈ {p : ℕ | p.Prime} from hp)]
    simp only [hp, ↓reduceIte]
    have hi : (2 : ℝ) ≤ i := by exact_mod_cast hp.two_le
    have h1 : (0 : ℝ) < (i : ℝ) - 1 := by linarith
    have h0 : (0 : ℝ) < (i : ℝ) := by linarith
    have e1 : (1 : ℝ) + 1 / (i : ℝ) = ((i : ℝ) + 1) / i := by field_simp
    rw [e1, div_le_div_iff₀ h0 h1]
    have e2 : ((i : ℝ) + 1) * ((i : ℝ) - 1) = (i : ℝ) * i - 1 := by ring
    linarith
  · simp [hp]

lemma primeWeight_nonneg (i : ℕ) : 0 ≤ primeWeight i := by
  have := one_add_primeRecip_le i
  have := primeRecip_nonneg i
  linarith

/-- Partial product of `p / (p - 1)` over primes in `(B, N]`. -/
noncomputable def F (B N : ℕ) : ℝ := ∏ i ∈ Finset.Ioc B N, primeWeight i

/-- Partial sum of `1 / p` over primes in `(B, N]`. -/
noncomputable def X (B N : ℕ) : ℝ := ∑ i ∈ Finset.Ioc B N, primeRecip i

lemma X_nonneg (B N : ℕ) : 0 ≤ X B N :=
  Finset.sum_nonneg fun i _ ↦ primeRecip_nonneg i

lemma one_add_X_le_F (B N : ℕ) (h : B ≤ N) : 1 + X B N ≤ F B N := by
  induction N, h using Nat.le_induction with
  | base => simp [X, F]
  | succ N hBN ih =>
    unfold X F at *
    rw [Finset.prod_Ioc_succ_top hBN, Finset.sum_Ioc_succ_top hBN]
    have h1 := one_add_primeRecip_le (N + 1)
    have h2 := primeRecip_nonneg (N + 1)
    have h3 : 0 ≤ ∑ i ∈ Finset.Ioc B N, primeRecip i :=
      Finset.sum_nonneg fun i _ ↦ primeRecip_nonneg i
    have e : (1 + ∑ i ∈ Finset.Ioc B N, primeRecip i) * (1 + primeRecip (N + 1)) =
        1 + (∑ i ∈ Finset.Ioc B N, primeRecip i + primeRecip (N + 1)) +
          (∑ i ∈ Finset.Ioc B N, primeRecip i) * primeRecip (N + 1) := by ring
    have h4 := mul_nonneg h3 h2
    have h5 : (1 + ∑ i ∈ Finset.Ioc B N, primeRecip i) * (1 + primeRecip (N + 1)) ≤
        (∏ i ∈ Finset.Ioc B N, primeWeight i) * primeWeight (N + 1) :=
      mul_le_mul ih h1 (by linarith) (by linarith)
    linarith

lemma X_add_range (B N : ℕ) (h : B ≤ N) :
    X B N + ∑ i ∈ Finset.range (B + 1), primeRecip i =
      ∑ i ∈ Finset.range (N + 1), primeRecip i := by
  induction N, h using Nat.le_induction with
  | base => simp [X]
  | succ N hBN ih =>
    unfold X at *
    rw [Finset.sum_Ioc_succ_top hBN, Finset.sum_range_succ _ (N + 1), ← ih]
    ring

lemma X_unbounded (B : ℕ) (C : ℝ) : ∃ N, B ≤ N ∧ C < X B N := by
  have hns := not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n ↦ by
      by_cases hp : n.Prime
      · simp [hp]
      · simp [hp])] at hns
  set T := ∑ i ∈ Finset.range (B + 1), primeRecip i with hT
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hns (C + T + 1))
  refine ⟨max a B, le_max_right _ _, ?_⟩
  have h1 := ha (max a B + 1) (by omega)
  have h2 := X_add_range B (max a B) (le_max_right _ _)
  have h3 : ∑ i ∈ Finset.range (max a B + 1), primeRecip i =
      ∑ i ∈ Finset.range (max a B + 1),
        Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i := rfl
  linarith

lemma F_unbounded (B : ℕ) (C : ℝ) : ∃ N, C < F B N := by
  obtain ⟨N, hBN, hN⟩ := X_unbounded B C
  exact ⟨N, by have := one_add_X_le_F B N hBN; linarith⟩

/-- Products `∏ p/(p-1)` over primes in an interval `(B, N]` land just above `α`. -/
lemma exists_interval (α : ℝ) (hα : 1 ≤ α) (η : ℝ) (hη : 0 < η) :
    ∃ B N : ℕ, α < F B N ∧ F B N < α + η := by
  obtain ⟨B, hB⟩ := exists_nat_gt (α / η)
  have hαη : 0 < α / η := div_pos (by linarith) hη
  have hBpos : (0 : ℝ) < B := lt_trans hαη hB
  have hαB : α / B < η := by
    rw [div_lt_iff₀ hBpos]
    rw [div_lt_iff₀ hη] at hB
    linarith
  classical
  have hex : ∃ N, α < F B N := F_unbounded B α
  set N₀ := Nat.find hex with hN₀
  have hspec : α < F B N₀ := Nat.find_spec hex
  have hBN : B < N₀ := by
    by_contra hle
    have : F B N₀ = 1 := by
      unfold F
      rw [Finset.Ioc_eq_empty (by omega), Finset.prod_empty]
    linarith
  obtain ⟨K, hK⟩ : ∃ K, N₀ = K + 1 := ⟨N₀ - 1, by omega⟩
  have hBK : B ≤ K := by omega
  have hmin : F B K ≤ α := not_lt.mp (Nat.find_min hex (by omega))
  have hstep : F B N₀ = F B K * primeWeight (K + 1) := by
    rw [hK]; unfold F; rw [Finset.prod_Ioc_succ_top hBK]
  have hKpos : (0 : ℝ) < K := by
    have : (B : ℝ) ≤ K := by exact_mod_cast hBK
    linarith
  have hw : primeWeight (K + 1) ≤ 1 + 1 / (B : ℝ) := by
    unfold primeWeight
    have hinv : 0 < 1 / (B : ℝ) := by positivity
    split_ifs with hp
    · have hK0 : (K : ℝ) ≠ 0 := ne_of_gt hKpos
      have e : ((K + 1 : ℕ) : ℝ) / (((K + 1 : ℕ) : ℝ) - 1) = 1 + 1 / (K : ℝ) := by
        push_cast
        rw [add_sub_cancel_right]
        field_simp
      rw [e]
      have : 1 / (K : ℝ) ≤ 1 / (B : ℝ) := by
        apply one_div_le_one_div_of_le hBpos
        exact_mod_cast hBK
      linarith
    · linarith
  have hFK : 0 ≤ F B K := by
    have := one_add_X_le_F B K hBK
    have := X_nonneg B K
    linarith
  refine ⟨B, N₀, hspec, ?_⟩
  rw [hstep]
  have h1 : F B K * primeWeight (K + 1) ≤ α * (1 + 1 / (B : ℝ)) :=
    mul_le_mul hmin hw (primeWeight_nonneg _) (by linarith)
  have h2 : α * (1 + 1 / (B : ℝ)) = α + α / B := by ring
  linarith

/-- Core construction: from a finite set of primes `S` and a large prime `q ≡ 1 [MOD D]`. -/
lemma construct (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (Y : ℕ) :
    ∃ q n m : ℕ, Y < q ∧ 0 < n ∧ 0 < m ∧ φ n = φ m ∧
      (n : ℝ) / m = (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) * (((q : ℝ) - 1) / q) := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ∏ p ∈ S, p := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ∏ p ∈ S, (p - 1) := ⟨_, rfl⟩
  have hA0 : A ≠ 0 := by
    rw [hA]; exact Finset.prod_ne_zero_iff.2 fun p hp ↦ (hS p hp).ne_zero
  have hD0 : D ≠ 0 := by
    rw [hD]
    exact Finset.prod_ne_zero_iff.2 fun p hp ↦ by have := (hS p hp).two_le; omega
  obtain ⟨q, hq, hYq, hq1⟩ := Nat.exists_prime_gt_modEq_one Y hD0
  have hdvd : D ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_le).mp hq1.symm
  obtain ⟨t, ht⟩ := hdvd
  have hq2 := hq.two_le
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [Nat.mul_zero] at ht
    omega
  have htq : t < q := by
    have : t ≤ D * t := Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero hD0)
    omega
  obtain ⟨W, hW⟩ : ∃ W : Finset ℕ, W = t.primeFactors \ S := ⟨_, rfl⟩
  have hWprime : ∀ p ∈ W, p.Prime := fun p hp ↦ by
    rw [hW] at hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ∏ p ∈ W, p := ⟨_, rfl⟩
  have hM0 : M ≠ 0 := by
    rw [hM]; exact Finset.prod_ne_zero_iff.2 fun p hp ↦ (hWprime p hp).ne_zero
  have hpfA : A.primeFactors = S := by rw [hA]; exact Nat.primeFactors_prod hS
  have hpfM : M.primeFactors = W := by rw [hM]; exact Nat.primeFactors_prod hWprime
  have hqW : q ∉ W := by
    intro h
    rw [hW] at h
    have := Nat.le_of_mem_primeFactors (Finset.mem_sdiff.1 h).1
    omega
  have hdisj : Disjoint S W := by rw [hW]; exact Finset.disjoint_sdiff
  -- real/rational form of `q - 1 = D * t`
  have hqQ : (q : ℚ) - 1 = (D : ℚ) * t := by
    have : ((q - 1 : ℕ) : ℚ) = ((D * t : ℕ) : ℚ) := by rw [ht]
    rw [Nat.cast_sub hq.one_le, Nat.cast_mul, Nat.cast_one] at this
    exact this
  have hqR : (q : ℝ) - 1 = (D : ℝ) * t := by
    have : ((q - 1 : ℕ) : ℝ) = ((D * t : ℕ) : ℝ) := by rw [ht]
    rw [Nat.cast_sub hq.one_le, Nat.cast_mul, Nat.cast_one] at this
    exact this
  refine ⟨q, A * t * M, q * M, hYq,
    Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hA0 ht0) hM0),
    Nat.pos_of_ne_zero (mul_ne_zero hq.ne_zero hM0), ?_, ?_⟩
  · -- totients agree
    have hpfn : (A * t * M).primeFactors = S ∪ W := by
      rw [Nat.primeFactors_mul (mul_ne_zero hA0 ht0) hM0, Nat.primeFactors_mul hA0 ht0,
        hpfA, hpfM, hW]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hpfm : (q * M).primeFactors = insert q W := by
      rw [Nat.primeFactors_mul hq.ne_zero hM0, hq.primeFactors, hpfM, Finset.insert_eq]
    have hAD : (A : ℚ) * ∏ p ∈ S, (1 - (p : ℚ)⁻¹) = D := by
      rw [hA, hD, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
      rw [Nat.cast_sub (hS p hp).one_le, Nat.cast_one]
      field_simp
    have hqD : (q : ℚ) * (1 - (q : ℚ)⁻¹) = D * t := by
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
      rw [← hqQ]
      field_simp
    have key : (φ (A * t * M) : ℚ) = φ (q * M) := by
      rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, hpfn, hpfm,
        Finset.prod_union hdisj, Finset.prod_insert hqW]
      push_cast
      linear_combination ((t : ℚ) * M * ∏ p ∈ W, (1 - (p : ℚ)⁻¹)) * hAD -
        ((M : ℚ) * ∏ p ∈ W, (1 - (p : ℚ)⁻¹)) * hqD
    exact_mod_cast key
  · -- the ratio
    have hr : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) = (A : ℝ) / D := by
      rw [Finset.prod_div_distrib, hA, hD, Nat.cast_prod, Nat.cast_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (hS p hp).one_le, Nat.cast_one]
    have hD0' : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
    have hq0' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hM0' : (M : ℝ) ≠ 0 := by exact_mod_cast hM0
    rw [hr, hqR]
    push_cast
    field_simp

/-- Every `α ≥ 1` is approximated by ratios `n / m` with `φ n = φ m`. -/
lemma approx (α : ℝ) (hα : 1 ≤ α) (ε : ℝ) (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ φ n = φ m ∧ |(n : ℝ) / m - α| < ε := by
  obtain ⟨B, N, h1, h2⟩ := exists_interval α hα (ε / 2) (by linarith)
  set r := F B N with hr
  have hSprime : ∀ p ∈ (Finset.Ioc B N).filter Nat.Prime, p.Prime :=
    fun p hp ↦ (Finset.mem_filter.1 hp).2
  have hrS : ∏ p ∈ (Finset.Ioc B N).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) = r := by
    rw [hr, Finset.prod_filter]
    rfl
  have hrpos : 0 < r := by linarith
  obtain ⟨Y, hY⟩ := exists_nat_gt (2 * r / ε)
  obtain ⟨q, n, m, hYq, hn, hm, hφ, hratio⟩ := construct _ hSprime Y
  refine ⟨n, m, hn, hm, hφ, ?_⟩
  rw [hratio, hrS]
  have hqpos : (0 : ℝ) < q := by
    have : (Y : ℝ) < q := by exact_mod_cast hYq
    have : 0 ≤ 2 * r / ε := by positivity
    linarith
  have hrq : r / q < ε / 2 := by
    have : 2 * r / ε < q := lt_trans hY (by exact_mod_cast hYq)
    rw [div_lt_iff₀ hε] at this
    rw [div_lt_iff₀ hqpos]
    linarith
  have hrq0 : 0 < r / q := div_pos hrpos hqpos
  have e : r * (((q : ℝ) - 1) / q) = r - r / q := by
    field_simp
  rw [e, abs_lt]
  constructor <;> linarith

theorem erdos_823.variants.totient : ∀ α : ℝ, 1 ≤ α →
    ∃ n m : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, 0 < m k) ∧ (∀ k, φ (n k) = φ (m k)) ∧
      Tendsto (fun k ↦ (n k : ℝ) / m k) atTop (𝓝 α) := by
  intro α hα
  have h := fun k : ℕ ↦ approx α hα (1 / ((k : ℝ) + 1)) (by positivity)
  choose n m hn hm hφ hd using h
  refine ⟨n, m, hn, hm, hφ, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  calc |(n k : ℝ) / m k - α| < 1 / ((k : ℝ) + 1) := hd k
    _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
    _ < ε := hN

end Erdos823
