module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

open Real

namespace Erdos4

/-- The predicate for Erdős Problem #4: infinitely many prime gaps exceed
`C * log (log n) * log (log (log (log n))) / (log (log (log n))) ^ 2 * log n`. -/
def Erdos4For (C : ℝ) : Prop :=
  {n : ℕ | (n + 1).nth Nat.Prime - n.nth Nat.Prime >
    C * log (log n) * log (log (log (log n))) / (log (log (log n))) ^ 2 * log n}.Infinite

/-! ### Section 1: Finite Euler product and Mertens-type reciprocal bound -/

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [h2, inv_eq_one_div]
  gcongr
  linarith [pow_nonneg hr0 n]

/-- Finite Euler product upper bound: for any finite set `P` of primes, any finite set `S`
of positive `P`-smooth integers, and any `σ > 0`,
`∑ m ∈ S, m^(-σ) ≤ ∏ p ∈ P, (1 - p^(-σ))⁻¹`. -/
private lemma sum_rpow_neg_le_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {S : Finset ℕ} (hS : ∀ m ∈ S, m ≠ 0 ∧ m.primeFactors ⊆ P)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ m ∈ S, (m : ℝ) ^ (-σ) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : S ⊆ {1} := by
      intro m hm
      rw [Finset.mem_singleton]
      have ⟨hm0, hmf⟩ := hS m hm
      have hempty : m.primeFactors = ∅ := Finset.subset_empty.mp hmf
      rcases Nat.primeFactors_eq_empty.mp hempty with rfl | rfl
      · exact absurd rfl hm0
      · rfl
    calc ∑ m ∈ S, (m : ℝ) ^ (-σ)
        ≤ ∑ m ∈ ({1} : Finset ℕ), (m : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p P₀ hpP₀ ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P₀)
    have hP₀ : ∀ q ∈ P₀, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    let K : ℕ := S.sup (fun m => m.factorization p)
    let c : ℕ → ℕ := fun m => m / p ^ m.factorization p
    let S₀ : Finset ℕ := S.image c
    have hS₀ : ∀ m₀ ∈ S₀, m₀ ≠ 0 ∧ m₀.primeFactors ⊆ P₀ := by
      intro m₀ hm₀
      rcases Finset.mem_image.mp hm₀ with ⟨m, hm, rfl⟩
      have ⟨hm0, hmf⟩ := hS m hm
      refine ⟨(Nat.ordCompl_pos p hm0).ne', ?_⟩
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_c : q ∣ c m := Nat.dvd_of_mem_primeFactors hq
      have hq_dvd_m : q ∣ m := hq_dvd_c.trans (Nat.ordCompl_dvd m p)
      have hq_in : q ∈ insert p P₀ := hmf (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, hm0⟩)
      rcases Finset.mem_insert.mp hq_in with rfl | hqP₀
      · exact absurd hq_dvd_c (Nat.not_dvd_ordCompl hp hm0)
      · exact hqP₀
    let f : ℕ → ℕ × ℕ := fun m => (m.factorization p, c m)
    have hf_inj : Set.InjOn f (S : Set ℕ) := by
      intro m₁ _ m₂ _ h
      have h1 : m₁.factorization p = m₂.factorization p := congrArg Prod.fst h
      have h2 : c m₁ = c m₂ := congrArg Prod.snd h
      calc m₁ = p ^ m₁.factorization p * c m₁ :=
            (Nat.ordProj_mul_ordCompl_eq_self m₁ p).symm
        _ = p ^ m₂.factorization p * c m₂ := by rw [h1, h2]
        _ = m₂ := Nat.ordProj_mul_ordCompl_eq_self m₂ p
    have hf_maps : Finset.image f S ⊆ Finset.range (K + 1) ×ˢ S₀ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun m => m.factorization p) hm),
        Finset.mem_image_of_mem _ hm⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hr_pos : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hp_pos (-σ)
    have hr_lt : (p : ℝ) ^ (-σ) < 1 := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      rw [Real.rpow_neg hp_pos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ)
    have hterm : ∀ m ∈ S,
        (m : ℝ) ^ (-σ) = ((p : ℝ) ^ (-σ)) ^ (f m).1 * ((f m).2 : ℝ) ^ (-σ) := by
      intro m _
      have hmul : m = p ^ (f m).1 * (f m).2 := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
      conv_lhs => rw [hmul]
      rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (p : ℝ) (f m).1, ← Real.rpow_mul hp_pos.le,
        mul_comm ((f m).1 : ℝ) (-σ), Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    calc ∑ m ∈ S, (m : ℝ) ^ (-σ)
        = ∑ m ∈ S, (((p : ℝ) ^ (-σ)) ^ (f m).1 * ((f m).2 : ℝ) ^ (-σ)) :=
          Finset.sum_congr rfl hterm
      _ = ∑ x ∈ S.image f, (((p : ℝ) ^ (-σ)) ^ x.1 * (x.2 : ℝ) ^ (-σ)) :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => ((p : ℝ) ^ (-σ)) ^ x.1 * (x.2 : ℝ) ^ (-σ))
            (fun a ha b hb h => hf_inj ha hb h)).symm
      _ ≤ ∑ x ∈ Finset.range (K + 1) ×ˢ S₀, (((p : ℝ) ^ (-σ)) ^ x.1 * (x.2 : ℝ) ^ (-σ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_maps fun _ _ _ => by positivity
      _ = (∑ k ∈ Finset.range (K + 1), ((p : ℝ) ^ (-σ)) ^ k) *
            (∑ m₀ ∈ S₀, (m₀ : ℝ) ^ (-σ)) := by
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ * ∏ q ∈ P₀, (1 - (q : ℝ) ^ (-σ))⁻¹ := by
          gcongr
          · exact geom_sum_le_inv_one_sub hr_pos.le hr_lt (K + 1)
          · exact ih hP₀ hS₀
      _ = ∏ q ∈ insert p P₀, (1 - (q : ℝ) ^ (-σ))⁻¹ :=
          (Finset.prod_insert (f := fun q : ℕ => (1 - (q : ℝ) ^ (-σ))⁻¹) hpP₀).symm

/-- Elementary Mertens-type upper bound on the Euler product `∏_{p ≤ z} (1 - 1/p) ≤ 1 / log (z + 1)`,
proved directly from the finite Euler product and the harmonic sum bound. -/
private lemma prod_one_sub_inv_le_inv_log {z : ℕ} (hz : 1 ≤ z) :
    ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) ≤ 1 / Real.log (z + 1) := by
  have hP : ∀ p ∈ Nat.primesLE z, p.Prime := fun _ hp => Nat.prime_of_mem_primesLE hp
  have hS : ∀ m ∈ Finset.Icc 1 z, m ≠ 0 ∧ m.primeFactors ⊆ Nat.primesLE z := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨by omega, fun p hp => ?_⟩
    rw [Nat.mem_primesLE]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    exact ⟨(Nat.le_of_dvd (by omega) hp_dvd).trans hm.2, hp_prime⟩
  have heuler := sum_rpow_neg_le_prod hP hS one_pos
  have hharm : Real.log ((z + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 z, (m : ℝ) ^ (-(1 : ℝ)) := by
    have h1 := log_add_one_le_harmonic z
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h1
    refine h1.trans_eq ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.rpow_neg_one, Rat.cast_inv, Rat.cast_natCast]
  have hprod_eq :
      ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ =
        (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_neg_one]
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.one_lt_of_mem_primesLE hp
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hlog_pos : 0 < Real.log ((z : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hineq : Real.log ((z : ℝ) + 1) ≤ (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹))⁻¹ := by
    have hcast : ((z + 1 : ℕ) : ℝ) = (z : ℝ) + 1 := by push_cast; ring
    rw [← hcast, ← hprod_eq]
    exact hharm.trans heuler
  rw [one_div, le_inv_comm₀ hprod_pos hlog_pos]
  exact hineq

/-! ### Section 2: Discrete summation by parts and Chebyshev prime-sum upper bounds -/

private lemma sum_by_parts_Icc {a b : ℕ → ℝ} {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N)
    (ha : a (m - 1) = 0) :
    ∑ n ∈ Finset.Icc m N, (a n - a (n - 1)) * b n =
      a N * b N + ∑ n ∈ Finset.Icc m (N - 1), a n * (b n - b (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc m (m - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [Finset.Icc_self, Finset.sum_singleton, hempty, Finset.sum_empty, ha, sub_zero, add_zero]
  | succ k hk ih =>
    have hIcc1 : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Icc m k := by simp
    have hIcc2 : Finset.Icc m k = insert k (Finset.Icc m (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : k ∉ Finset.Icc m (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc1, Finset.sum_insert hnot1, ih, Nat.add_sub_cancel, hIcc2, Finset.sum_insert hnot2]
    ring

private lemma primesLE_step {n : ℕ} (hn : 1 ≤ n) :
    Nat.primesLE n = if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
  ext p
  by_cases hnp : n.Prime
  · simp only [hnp, ↓reduceIte, Finset.mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨hpn, hp⟩
      rcases lt_or_eq_of_le hpn with hlt | rfl
      · exact Or.inr ⟨by omega, hp⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hpn, hp⟩)
      · exact ⟨le_rfl, hnp⟩
      · exact ⟨by omega, hp⟩
  · simp only [hnp, ↓reduceIte, Nat.mem_primesLE]
    constructor
    · rintro ⟨hpn, hp⟩
      have hne : p ≠ n := fun h => hnp (h ▸ hp)
      exact ⟨by omega, hp⟩
    · rintro ⟨hpn, hp⟩
      exact ⟨by omega, hp⟩

private lemma sum_primesLE_sub_prev (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE n, f p) - (∑ p ∈ Nat.primesLE (n - 1), f p) =
      if n.Prime then f n else 0 := by
  rw [primesLE_step hn]
  split_ifs with hnp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      simp only [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert hnot, add_sub_cancel_right]
  · rw [sub_self]

/-- Chebyshev prime-sum bound: `∑_{p ≤ N} (log p) / p ≤ log 4 * (1 + log N)` for `N ≥ 1`. -/
private lemma sum_log_div_primesLE_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log 4 * (1 + Real.log N) := by
  let a : ℕ → ℝ := fun n => Chebyshev.theta (n : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have ha_eq : ∀ n : ℕ, a n = ∑ p ∈ Nat.primesLE n, Real.log p := fun n =>
    Chebyshev.theta_eq_sum_primesLE_log n
  have ha_le : ∀ n : ℕ, a n ≤ Real.log 4 * n := fun n =>
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hsum_eq : ∑ p ∈ Nat.primesLE N, Real.log p / p =
      ∑ n ∈ Finset.Icc 1 N, (a n - a (n - 1)) * (n : ℝ)⁻¹ := by
    rw [Nat.primesLE_eq_filter_Icc_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [ha_eq n, ha_eq (n - 1), sum_primesLE_sub_prev (fun p => Real.log p) hn1]
    split_ifs <;> simp [div_eq_mul_inv]
  rw [hsum_eq, sum_by_parts_Icc le_rfl hN ha0]
  have hterm1 : a N * (N : ℝ)⁻¹ ≤ Real.log 4 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    calc a N * (N : ℝ)⁻¹ ≤ (Real.log 4 * N) * (N : ℝ)⁻¹ := by gcongr; exact ha_le N
      _ = Real.log 4 := by field_simp
  have hterm2 : ∑ n ∈ Finset.Icc 1 (N - 1), a n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤
      Real.log 4 * ∑ n ∈ Finset.Icc 1 (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hdiff_nonneg : 0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [sub_nonneg]
      exact inv_anti₀ hn_pos (by exact_mod_cast Nat.le_succ n)
    calc a n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
        ≤ (Real.log 4 * n) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by gcongr; exact ha_le n
      _ = Real.log 4 * ((n : ℝ) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) := by ring
      _ = Real.log 4 * ((n + 1 : ℕ) : ℝ)⁻¹ := by
          congr 1; push_cast; field_simp; ring
  have hshift : ∑ n ∈ Finset.Icc 1 (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹ =
      ∑ k ∈ Finset.Icc 2 N, (k : ℝ)⁻¹ := by
    refine Finset.sum_bij (fun (n : ℕ) _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro _ _ _ _ h; omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨b - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hharm_eq : 1 + ∑ n ∈ Finset.Icc 1 (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹ = (harmonic N : ℝ) := by
    rw [hshift, harmonic_eq_sum_Icc, Rat.cast_sum]
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
    rw [hsplit, Finset.sum_insert hnot]
    simp only [Nat.cast_one, Rat.cast_inv, Rat.cast_natCast, inv_one, Rat.cast_one]
  calc a N * (N : ℝ)⁻¹ + ∑ n ∈ Finset.Icc 1 (N - 1), a n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
      ≤ Real.log 4 + Real.log 4 * ∑ n ∈ Finset.Icc 1 (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹ :=
        add_le_add hterm1 hterm2
    _ = Real.log 4 * (1 + ∑ n ∈ Finset.Icc 1 (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹) := by ring
    _ = Real.log 4 * (harmonic N : ℝ) := by rw [hharm_eq]
    _ ≤ Real.log 4 * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Real.log_nonneg (by norm_num))

private lemma log_four_lt : Real.log 4 < 1.4 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  have := Real.log_two_lt_d9
  norm_num at *
  linarith

private lemma telescope_log_log {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 2 (N - 1),
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
        Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Icc 2 (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot, ih]
    ring

/-- Weak upper bound on `∑_{p ≤ N} 1 / p`: `≤ 4 * log (log N) + 8` for `N ≥ 2`. -/
private lemma sum_inv_primesLE_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ ≤ 4 * Real.log (Real.log N) + 8 := by
  let S : ℕ → ℝ := fun n => ∑ p ∈ Nat.primesLE n, Real.log p / p
  have hS1 : S 1 = 0 := by simp [S, Nat.primesLE_one]
  have hS_le : ∀ n : ℕ, 2 ≤ n → S n ≤ 4 * Real.log n := by
    intro n hn
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn : (0.69 : ℝ) < Real.log n :=
      hlog2.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hn))
    have h1 := sum_log_div_primesLE_le (by omega : 1 ≤ n)
    have h4 := log_four_lt
    have hpos : 0 ≤ 1 + Real.log n := by linarith
    have h1' : Real.log 4 * (1 + Real.log n) ≤ 1.4 * (1 + Real.log n) := by
      gcongr
    linarith
  have hsum_eq : ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ =
      ∑ n ∈ Finset.Icc 2 N, (S n - S (n - 1)) * (Real.log n)⁻¹ := by
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      exact (Real.log_pos this).ne'
    rw [sum_primesLE_sub_prev (fun p => Real.log p / p) (by omega : 1 ≤ n)]
    split_ifs with hnp
    · field_simp
    · simp
  rw [hsum_eq, sum_by_parts_Icc (by omega : 1 ≤ 2) hN hS1]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hterm1 : S N * (Real.log N)⁻¹ ≤ 4 := by
    calc S N * (Real.log N)⁻¹ ≤ (4 * Real.log N) * (Real.log N)⁻¹ := by
          gcongr; exact hS_le N hN
      _ = 4 := by field_simp
  have hterm2 : ∑ n ∈ Finset.Icc 2 (N - 1),
        S n * ((Real.log n)⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) ≤
      4 * (Real.log (Real.log N) - Real.log (Real.log 2)) := by
    rw [← telescope_log_log hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have hdiff_nonneg : 0 ≤ (Real.log n)⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ := by
      rw [sub_nonneg]
      exact inv_anti₀ hlogn_pos hlog_le
    have hstep1 : S n * ((Real.log n)⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) ≤
        4 * (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) := by
      calc S n * ((Real.log n)⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)
          ≤ (4 * Real.log n) * ((Real.log n)⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) := by
            gcongr; exact hS_le n hn2
        _ = 4 * (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) := by
            field_simp
    have hstep2 : 1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
      have hdiv_pos : 0 < Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog_sub := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hlogn_pos.ne' hlogn1_pos.ne'] at hlog_sub
      linarith
    linarith
  have hloglog2 : -Real.log (Real.log 2) ≤ 1 := by
    have h1 : Real.exp (-1) < Real.log 2 := by
      rw [Real.exp_neg]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hinv : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) he
      linarith [Real.log_two_gt_d9]
    have h2 : (-1 : ℝ) < Real.log (Real.log 2) := by
      rw [← Real.log_exp (-1)]
      exact Real.log_lt_log (Real.exp_pos _) h1
    linarith
  linarith

/-! ### Section 3: Rankin's elementary smooth-number bound -/

private lemma exp_sub_one_le_of_le {x L : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) (hL : 0 < L) :
    Real.exp x - 1 ≤ Real.exp L / L * x := by
  have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ L)
    (show (0 : ℝ) ≤ 1 - x / L by rw [sub_nonneg]; exact (div_le_one hL).mpr hxL)
    (show (0 : ℝ) ≤ x / L by positivity)
    (show (1 - x / L) + x / L = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h1
  have hmul : x / L * L = x := div_mul_cancel₀ x hL.ne'
  rw [hmul] at h1
  have h2 : x / L * Real.exp L = Real.exp L / L * x := by ring
  linarith [show 0 ≤ x / L by positivity]

private lemma neg_log_one_sub_le_four_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 3 / 4) :
    -Real.log (1 - t) ≤ 4 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hinv_pos : 0 < (1 - t)⁻¹ := inv_pos.mpr hpos
  have hlog : Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have hfrac : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
  have h4 : t / (1 - t) ≤ 4 * t := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

private lemma rpow_neg_le_three_fourths {p : ℕ} (hp : 2 ≤ p) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (p : ℝ) ^ (-σ) ≤ 3 / 4 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc (p : ℝ) ^ (-σ)
        = ((p : ℝ) ^ σ)⁻¹ := Real.rpow_neg hp_pos.le σ
      _ ≤ ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          gcongr
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ σ :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ
            _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow (by positivity) hp2 (by linarith)
      _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg (by positivity) _).symm
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    have hsq : (4 / 3 : ℝ) ≤ Real.sqrt 2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  exact h1.trans h2

private def smoothUpTo (U z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 U).filter (fun m => ∀ q ∈ m.primeFactors, q ≤ z)

/-- Rankin's smooth-number upper bound with zero integrals. -/
private lemma card_smoothUpTo_le {U z : ℕ} {A η : ℝ}
    (hU : 1 ≤ U) (hz : 2 ≤ z) (hA : 4 ≤ A) (hlogz : Real.log z ≤ A)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ((smoothUpTo U z).card : ℝ) ≤
      (U : ℝ) * Real.exp (-η * Real.log U + 16 * Real.log A + 32 + 8 * Real.exp (η * A)) := by
  let σ : ℝ := 1 - η
  have hσ_half : 1 / 2 ≤ σ := by simp only [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hP : ∀ p ∈ Nat.primesLE z, p.Prime := fun _ hp => Nat.prime_of_mem_primesLE hp
  have hS : ∀ m ∈ smoothUpTo U z, m ≠ 0 ∧ m.primeFactors ⊆ Nat.primesLE z := by
    intro m hm
    rw [smoothUpTo, Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨by omega, fun p hp => ?_⟩
    rw [Nat.mem_primesLE]
    exact ⟨hm.2 p hp, Nat.prime_of_mem_primeFactors hp⟩
  have hcard_le : ((smoothUpTo U z).card : ℝ) ≤
      (U : ℝ) ^ σ * ∑ m ∈ smoothUpTo U z, (m : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum]
    calc ((smoothUpTo U z).card : ℝ)
        = ∑ _m ∈ smoothUpTo U z, (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ smoothUpTo U z, (U : ℝ) ^ σ * (m : ℝ) ^ (-σ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [smoothUpTo, Finset.mem_filter, Finset.mem_Icc] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hle : (m : ℝ) ^ σ ≤ (U : ℝ) ^ σ :=
            Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm.1.2) hσ_pos.le
          rw [Real.rpow_neg hm_pos.le]
          have hmσ_pos : 0 < (m : ℝ) ^ σ := Real.rpow_pos_of_pos hm_pos σ
          rw [← div_eq_mul_inv, one_le_div hmσ_pos]
          exact hle
  have heuler := sum_rpow_neg_le_prod hP hS hσ_pos
  have hU_rpow : (U : ℝ) ^ σ = (U : ℝ) * Real.exp (-η * Real.log U) := by
    rw [Real.rpow_def_of_pos hU_pos]
    have hmul : Real.log U * σ = Real.log U + (-η * Real.log U) := by simp only [σ]; ring
    rw [hmul, Real.exp_add, Real.exp_log hU_pos]
  have hprod_eq : ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (-σ))⁻¹ =
      Real.exp (∑ p ∈ Nat.primesLE z, -Real.log (1 - (p : ℝ) ^ (-σ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hle : (p : ℝ) ^ (-σ) ≤ 3 / 4 :=
      rpow_neg_le_three_fourths (Nat.two_le_of_mem_primesLE hp) hσ_half
    have hpos : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    rw [Real.exp_neg, Real.exp_log hpos]
  have hsum_bound : ∑ p ∈ Nat.primesLE z, -Real.log (1 - (p : ℝ) ^ (-σ)) ≤
      16 * Real.log A + 32 + 8 * Real.exp (η * A) := by
    have hstep1 : ∑ p ∈ Nat.primesLE z, -Real.log (1 - (p : ℝ) ^ (-σ)) ≤
        4 * ∑ p ∈ Nat.primesLE z, (p : ℝ) ^ (-σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
      exact neg_log_one_sub_le_four_mul (Real.rpow_nonneg hp_pos.le _)
        (rpow_neg_le_three_fourths (Nat.two_le_of_mem_primesLE hp) hσ_half)
    have hsplit : ∑ p ∈ Nat.primesLE z, (p : ℝ) ^ (-σ) =
        (∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹) +
          ∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹ * ((p : ℝ) ^ η - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
      have hneg : -σ = (-1 : ℝ) + η := by simp only [σ]; ring
      rw [hneg, Real.rpow_add hp_pos, Real.rpow_neg_one]
      ring
    have hpart1 : ∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹ ≤ 4 * Real.log A + 8 := by
      have h1 := sum_inv_primesLE_le hz
      have hlogz_pos : 0 < Real.log (z : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have hlog_le : Real.log (Real.log (z : ℝ)) ≤ Real.log A :=
        Real.log_le_log hlogz_pos hlogz
      linarith
    have hpart2 : ∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹ * ((p : ℝ) ^ η - 1) ≤ 2 * Real.exp (η * A) := by
      have hA_pos : 0 < A := by linarith
      have hηA_pos : 0 < η * A := mul_pos hη0 hA_pos
      have hsub : ∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹ * ((p : ℝ) ^ η - 1) ≤
          (Real.exp (η * A) / A) * ∑ p ∈ Nat.primesLE z, Real.log p / p := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
        have hp_le_z : (p : ℝ) ≤ (z : ℝ) := by exact_mod_cast Nat.le_of_mem_primesLE hp
        have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
        have hlogp_le : Real.log (p : ℝ) ≤ A :=
          (Real.log_le_log hp_pos hp_le_z).trans hlogz
        have hrpow : (p : ℝ) ^ η = Real.exp (η * Real.log (p : ℝ)) := by
          rw [Real.rpow_def_of_pos hp_pos, mul_comm]
        rw [hrpow]
        have hexp := exp_sub_one_le_of_le (mul_nonneg hη0.le hlogp_nonneg)
          (mul_le_mul_of_nonneg_left hlogp_le hη0.le) hηA_pos
        have hsimp : Real.exp (η * A) / (η * A) * (η * Real.log (p : ℝ)) =
            Real.exp (η * A) / A * Real.log (p : ℝ) := by
          field_simp [hη0.ne', hA_pos.ne']
        rw [hsimp] at hexp
        calc (p : ℝ)⁻¹ * (Real.exp (η * Real.log (p : ℝ)) - 1)
            ≤ (p : ℝ)⁻¹ * (Real.exp (η * A) / A * Real.log (p : ℝ)) := by gcongr
          _ = Real.exp (η * A) / A * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      have hcheb : ∑ p ∈ Nat.primesLE z, Real.log p / p ≤ 2 * A := by
        have h1 := sum_log_div_primesLE_le (by omega : 1 ≤ z)
        have h4 := log_four_lt
        have hpos : 0 ≤ 1 + Real.log (z : ℝ) := by
          linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z) : (1 : ℝ) ≤ (z : ℝ))]
        have h2 : Real.log 4 * (1 + Real.log (z : ℝ)) ≤ 1.4 * (1 + Real.log (z : ℝ)) := by gcongr
        linarith
      calc ∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹ * ((p : ℝ) ^ η - 1)
          ≤ (Real.exp (η * A) / A) * ∑ p ∈ Nat.primesLE z, Real.log p / p := hsub
        _ ≤ (Real.exp (η * A) / A) * (2 * A) := by gcongr
        _ = 2 * Real.exp (η * A) := by field_simp [hA_pos.ne']
    linarith
  calc ((smoothUpTo U z).card : ℝ)
      ≤ (U : ℝ) ^ σ * ∑ m ∈ smoothUpTo U z, (m : ℝ) ^ (-σ) := hcard_le
    _ ≤ (U : ℝ) ^ σ * ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ) ^ (-σ))⁻¹ := by gcongr
    _ = (U : ℝ) * Real.exp (-η * Real.log U) *
          Real.exp (∑ p ∈ Nat.primesLE z, -Real.log (1 - (p : ℝ) ^ (-σ))) := by
        rw [hU_rpow, hprod_eq]
    _ = (U : ℝ) * Real.exp (-η * Real.log U +
          ∑ p ∈ Nat.primesLE z, -Real.log (1 - (p : ℝ) ^ (-σ))) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ (U : ℝ) * Real.exp (-η * Real.log U + (16 * Real.log A + 32 + 8 * Real.exp (η * A))) := by
        gcongr
    _ = (U : ℝ) * Real.exp (-η * Real.log U + 16 * Real.log A + 32 + 8 * Real.exp (η * A)) := by
        ring_nf

/-! ### Section 4: Greedy residue sieve, large-prime-factor count, CRT, and prime gaps -/

private lemma dvd_add_iff_eq_neg_mod {p m r : ℕ} (hp : 0 < p) (hr : r < p) :
    p ∣ m + r ↔ r = (p - m % p) % p := by
  have hm : m % p < p := Nat.mod_lt m hp
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt hr]
  by_cases h0 : m % p = 0
  · rw [h0, zero_add, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hr]
  · have hsub : p - m % p < p := by omega
    rw [Nat.mod_eq_of_lt hsub]
    constructor
    · intro hmod
      have h1 : m % p + r = p := by
        have hlt : m % p + r < 2 * p := by omega
        have hge : p ≤ m % p + r := by
          by_contra hltp
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        have hsub2 : (m % p + r) % p = m % p + r - p := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      omega
    · intro hr_eq
      rw [hr_eq, show m % p + (p - m % p) = p by omega, Nat.mod_self]

/-- Greedy sieve over a finite set `P` of positive integers: there exists a choice of residues
`a : ℕ → ℕ` removing at least a `1 - ∏_{p ∈ P} (1 - 1/p)` fraction of any finite set `S`. -/
private lemma exists_residue_greedy_sieve (P S : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    ∃ a : ℕ → ℕ,
      ((S.filter (fun m => ∀ p ∈ P, ¬ (p ∣ m + a p))).card : ℝ) ≤
        (S.card : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp
  | @insert p P₀ hpP₀ ih =>
    have hp : 0 < p := hP p (Finset.mem_insert_self p P₀)
    have hP₀ : ∀ q ∈ P₀, 0 < q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨a₀, ha₀⟩ := ih hP₀
    let S₀ : Finset ℕ := S.filter (fun m => ∀ q ∈ P₀, ¬ (q ∣ m + a₀ q))
    let rem : ℕ → ℕ := fun m => (p - m % p) % p
    have hsum_fibers : ∑ r ∈ Finset.range p, (S₀.filter (fun m => p ∣ m + r)).card = S₀.card := by
      have h1 : ∑ r ∈ Finset.range p, (S₀.filter (fun m => rem m = r)).card = S₀.card :=
        (Finset.card_eq_sum_card_fiberwise (f := rem) (s := S₀) (t := Finset.range p)
          (fun m _ => Finset.mem_range.mpr (Nat.mod_lt _ hp))).symm
      rw [← h1]
      refine Finset.sum_congr rfl fun r hr => ?_
      congr 1
      ext m
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => (dvd_add_iff_eq_neg_mod hp (Finset.mem_range.mp hr)).trans eq_comm
    have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
    obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
      Finset.exists_max_image (Finset.range p) (fun r => (S₀.filter (fun m => p ∣ m + r)).card) hne
    have hp_mul : S₀.card ≤ p * (S₀.filter (fun m => p ∣ m + r₀)).card := by
      calc S₀.card = ∑ r ∈ Finset.range p, (S₀.filter (fun m => p ∣ m + r)).card :=
            hsum_fibers.symm
        _ ≤ ∑ _r ∈ Finset.range p, (S₀.filter (fun m => p ∣ m + r₀)).card :=
            Finset.sum_le_sum fun r hr => hr₀_max r hr
        _ = p * (S₀.filter (fun m => p ∣ m + r₀)).card := by simp
    let a : ℕ → ℕ := Function.update a₀ p r₀
    refine ⟨a, ?_⟩
    have hfilt_eq : S.filter (fun m => ∀ q ∈ insert p P₀, ¬ (q ∣ m + a q)) =
        S₀.filter (fun m => ¬ (p ∣ m + r₀)) := by
      ext m
      simp only [S₀, Finset.mem_filter, Finset.mem_insert, a]
      constructor
      · rintro ⟨hmS, hall⟩
        refine ⟨⟨hmS, fun q hq => ?_⟩, ?_⟩
        · have hne_qp : q ≠ p := fun h => hpP₀ (h ▸ hq)
          have := hall q (Or.inr hq)
          rwa [Function.update_of_ne hne_qp] at this
        · have := hall p (Or.inl rfl)
          rwa [Function.update_self] at this
      · rintro ⟨⟨hmS, hall⟩, hnotp⟩
        refine ⟨hmS, fun q hq => ?_⟩
        rcases hq with rfl | hqP₀
        · rwa [Function.update_self]
        · have hne_qp : q ≠ p := fun h => hpP₀ (h ▸ hqP₀)
          rw [Function.update_of_ne hne_qp]
          exact hall q hqP₀
    rw [hfilt_eq]
    have hcard_add := Finset.card_filter_add_card_filter_not (s := S₀) (p := fun m => p ∣ m + r₀)
    have hcard_real : ((S₀.filter (fun m => ¬ (p ∣ m + r₀))).card : ℝ) =
        (S₀.card : ℝ) - ((S₀.filter (fun m => p ∣ m + r₀)).card : ℝ) := by
      have : ((S₀.filter (fun m => p ∣ m + r₀)).card : ℝ) +
          ((S₀.filter (fun m => ¬ (p ∣ m + r₀))).card : ℝ) = (S₀.card : ℝ) := by
        exact_mod_cast hcard_add
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hdiv : (S₀.card : ℝ) / (p : ℝ) ≤ ((S₀.filter (fun m => p ∣ m + r₀)).card : ℝ) := by
      rw [div_le_iff₀ hp_pos]
      have : (S₀.card : ℝ) ≤ (p : ℝ) * ((S₀.filter (fun m => p ∣ m + r₀)).card : ℝ) := by
        exact_mod_cast hp_mul
      linarith
    have hstep : ((S₀.filter (fun m => ¬ (p ∣ m + r₀))).card : ℝ) ≤
        (S₀.card : ℝ) * (1 - (p : ℝ)⁻¹) := by
      rw [hcard_real]
      have h1 : (S₀.card : ℝ) * (1 - (p : ℝ)⁻¹) = (S₀.card : ℝ) - (S₀.card : ℝ) / (p : ℝ) := by
        ring
      linarith
    have h1sub_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
    calc ((S₀.filter (fun m => ¬ (p ∣ m + r₀))).card : ℝ)
        ≤ (S₀.card : ℝ) * (1 - (p : ℝ)⁻¹) := hstep
      _ ≤ ((S.card : ℝ) * ∏ q ∈ P₀, (1 - (q : ℝ)⁻¹)) * (1 - (p : ℝ)⁻¹) := by
          exact mul_le_mul_of_nonneg_right ha₀ h1sub_nonneg
      _ = (S.card : ℝ) * ((1 - (p : ℝ)⁻¹) * ∏ q ∈ P₀, (1 - (q : ℝ)⁻¹)) := by ring
      _ = (S.card : ℝ) * ∏ q ∈ insert p P₀, (1 - (q : ℝ)⁻¹) := by
          rw [Finset.prod_insert (f := fun q : ℕ => 1 - (q : ℝ)⁻¹) hpP₀]

private def largePrimeFacUpTo (U d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 U).filter (fun m => ∃ q ∈ m.primeFactors, d < q)

/-- Upper bound on the count of integers in `[1, U]` having a prime factor `q > d`. -/
private lemma card_largePrimeFacUpTo_le {U d y : ℕ}
    (hy_log_pos : 0 < Real.log (y : ℝ))
    (hlogd : (1 / 2) * Real.log (y : ℝ) ≤ Real.log ((d + 1 : ℕ) : ℝ))
    (hpi : ∀ t : ℕ, d + 1 ≤ t → (Nat.primeCounting t : ℝ) ≤ 2 * (t : ℝ) / Real.log (t : ℝ))
    (hB_log : Real.log ((U / (d + 1) : ℕ) : ℝ) ≤ Real.log (Real.log (y : ℝ)))
    (hlog2 : 1 ≤ Real.log (Real.log (y : ℝ))) :
    ((largePrimeFacUpTo U d).card : ℝ) ≤
      8 * (U : ℝ) * Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ) := by
  let B : ℕ := U / (d + 1)
  have hsub : largePrimeFacUpTo U d ⊆
      (Finset.Icc 1 B).biUnion (fun b => (Nat.primesLE (U / b)).image (fun q => q * b)) := by
    intro m hm
    rw [largePrimeFacUpTo, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmU⟩, q, hq_mem, hqd⟩ := hm
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
    let b : ℕ := m / q
    have hqb : q * b = m := Nat.mul_div_cancel' hqm
    have hb1 : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
      rw [hb0, mul_zero] at hqb
      omega
    have hbB : b ≤ B := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos d)]
      calc b * (d + 1) ≤ b * q := Nat.mul_le_mul_left b (by omega)
        _ = m := by rw [mul_comm, hqb]
        _ ≤ U := hmU
    have hqUb : q ≤ U / b := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < b)]
      rw [hqb]
      exact hmU
    rw [Finset.mem_biUnion]
    exact ⟨b, Finset.mem_Icc.mpr ⟨hb1, hbB⟩,
      Finset.mem_image.mpr ⟨q, Nat.mem_primesLE.mpr ⟨hqUb, hqp⟩, hqb⟩⟩
  have hcard_nat : (largePrimeFacUpTo U d).card ≤
      ∑ b ∈ Finset.Icc 1 B, Nat.primeCounting (U / b) := by
    calc (largePrimeFacUpTo U d).card
        ≤ ((Finset.Icc 1 B).biUnion (fun b => (Nat.primesLE (U / b)).image (fun q => q * b))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ Finset.Icc 1 B, ((Nat.primesLE (U / b)).image (fun q => q * b)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ b ∈ Finset.Icc 1 B, (Nat.primesLE (U / b)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ b ∈ Finset.Icc 1 B, Nat.primeCounting (U / b) := by
          refine Finset.sum_congr rfl fun b _ => Nat.primesLE_card_eq_primeCounting (U / b)
  have hcard_real : ((largePrimeFacUpTo U d).card : ℝ) ≤
      ∑ b ∈ Finset.Icc 1 B, (Nat.primeCounting (U / b) : ℝ) := by
    exact_mod_cast hcard_nat
  have hterm : ∑ b ∈ Finset.Icc 1 B, (Nat.primeCounting (U / b) : ℝ) ≤
      (4 * (U : ℝ) / Real.log (y : ℝ)) * ∑ b ∈ Finset.Icc 1 B, (b : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    have hb_pos : 0 < b := by omega
    have hUb_ge : d + 1 ≤ U / b := by
      rw [Nat.le_div_iff_mul_le hb_pos]
      have hmul : B * (d + 1) ≤ U := Nat.div_mul_le_self U (d + 1)
      calc (d + 1) * b ≤ (d + 1) * B := Nat.mul_le_mul_left _ hb.2
        _ = B * (d + 1) := mul_comm _ _
        _ ≤ U := hmul
    have hpi_b := hpi (U / b) hUb_ge
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hlog_ge : (1 / 2) * Real.log (y : ℝ) ≤ Real.log ((U / b : ℕ) : ℝ) :=
      hlogd.trans (Real.log_le_log hd_pos (by exact_mod_cast hUb_ge))
    have hlog_half_pos : 0 < (1 / 2) * Real.log (y : ℝ) := by positivity
    have hdiv_le : ((U / b : ℕ) : ℝ) ≤ (U : ℝ) / (b : ℝ) := Nat.cast_div_le
    calc (Nat.primeCounting (U / b) : ℝ)
        ≤ 2 * ((U / b : ℕ) : ℝ) / Real.log ((U / b : ℕ) : ℝ) := hpi_b
      _ ≤ 2 * ((U : ℝ) / (b : ℝ)) / ((1 / 2) * Real.log (y : ℝ)) := by
          gcongr
      _ = 4 * (U : ℝ) / Real.log (y : ℝ) * (b : ℝ)⁻¹ := by
          field_simp; ring
  have hharm : ∑ b ∈ Finset.Icc 1 B, (b : ℝ)⁻¹ ≤ 2 * Real.log (Real.log (y : ℝ)) := by
    have h1 : ∑ b ∈ Finset.Icc 1 B, (b : ℝ)⁻¹ = (harmonic B : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Rat.cast_inv, Rat.cast_natCast]
    rw [h1]
    have h2 : (harmonic B : ℝ) ≤ 1 + Real.log (B : ℝ) := harmonic_le_one_add_log B
    linarith
  calc ((largePrimeFacUpTo U d).card : ℝ)
      ≤ ∑ b ∈ Finset.Icc 1 B, (Nat.primeCounting (U / b) : ℝ) := hcard_real
    _ ≤ (4 * (U : ℝ) / Real.log (y : ℝ)) * ∑ b ∈ Finset.Icc 1 B, (b : ℝ)⁻¹ := hterm
    _ ≤ (4 * (U : ℝ) / Real.log (y : ℝ)) * (2 * Real.log (Real.log (y : ℝ))) := by
        gcongr
    _ = 8 * (U : ℝ) * Real.log (Real.log (y : ℝ)) / Real.log (y : ℝ) := by ring

/-- CRT construction: if the survivors after medium and small primes have cardinality at most
the number of primes in `(y / 20, y]`, then there exists `x ∈ [y#, 2 * y#)` such that
`x + 1, ..., x + U` are all composite. -/
private lemma exists_composite_interval_of_card_le {y z U : ℕ}
    (hy : 3 ≤ y) (hz : z ≤ y / 20) (a_small : ℕ → ℕ)
    (hcard :
      (((largePrimeFacUpTo U (y / 20)).filter
            (fun m => ∀ p ∈ Nat.primesLE z, ¬ (p ∣ m + a_small p))) ∪
          smoothUpTo U z).card ≤
        (Nat.primesLE y \ Nat.primesLE (y / 20)).card) :
    ∃ x : ℕ, primorial y ≤ x ∧ x < 2 * primorial y ∧
      ∀ m ∈ Finset.Icc 1 U, ¬ (x + m).Prime := by
  classical
  let P_small := Nat.primesLE z
  let P_med := Nat.primesLE (y / 20) \ Nat.primesLE z
  let P_large := Nat.primesLE y \ Nat.primesLE (y / 20)
  let T' := (largePrimeFacUpTo U (y / 20)).filter
    (fun m => ∀ p ∈ P_small, ¬ (p ∣ m + a_small p))
  let R := T' ∪ smoothUpTo U z
  let e : {r // r ∈ R} → {p // p ∈ P_large} := fun r =>
    P_large.equivFin.symm (Fin.castLE hcard (R.equivFin r))
  have he_inj : Function.Injective e := by
    intro r₁ r₂ h
    have h1 := P_large.equivFin.symm.injective h
    have h2 : R.equivFin r₁ = R.equivFin r₂ := Fin.castLE_injective hcard h1
    exact R.equivFin.injective h2
  let a_large : ℕ → ℕ := fun p =>
    if h : ∃ r : {r // r ∈ R}, (e r : ℕ) = p then p - (h.choose : ℕ) % p else 0
  let a : ℕ → ℕ := fun p =>
    if p ∈ P_small then a_small p
    else if p ∈ P_med then 0
    else a_large p
  have hs : ∀ p ∈ Nat.primesLE y, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpp : Set.Pairwise (Nat.primesLE y : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hne
  let crt := Nat.chineseRemainderOfFinset a id (Nat.primesLE y) hs hpp
  have hcrt_lt : (crt : ℕ) < primorial y := by
    rw [primorial_eq_prod_primesLE]
    exact Nat.chineseRemainderOfFinset_lt_prod a id hs hpp
  let x : ℕ := (crt : ℕ) + primorial y
  refine ⟨x, Nat.le_add_left _ _, by omega, ?_⟩
  have hx_mod : ∀ p ∈ Nat.primesLE y, x ≡ a p [MOD p] := by
    intro p hp
    have hdvd : p ∣ primorial y :=
      (Nat.Prime.dvd_primorial_iff (Nat.prime_of_mem_primesLE hp)).mpr (Nat.le_of_mem_primesLE hp)
    have h1 : x ≡ (crt : ℕ) [MOD p] := by
      dsimp only [x]
      have h0 : primorial y ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
      simpa using (Nat.ModEq.refl (crt : ℕ)).add h0
    exact h1.trans (crt.prop p hp)
  have hy_lt_x : y < x := lt_of_lt_of_le (lt_primorial_self (by omega)) (Nat.le_add_left _ _)
  have hnot_prime_of_dvd : ∀ m ∈ Finset.Icc 1 U,
      (∃ p ∈ Nat.primesLE y, p ∣ x + m) → ¬ (x + m).Prime := by
    intro m hm ⟨p, hp, hdvd⟩ hprime
    have hp_prime := Nat.prime_of_mem_primesLE hp
    have hp_le_y := Nat.le_of_mem_primesLE hp
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rcases hprime.eq_one_or_self_of_dvd p hdvd with h1 | heq
    · exact hp_prime.ne_one h1
    · omega
  have hcover_R : ∀ m : ℕ, m ∈ R → ∃ p ∈ Nat.primesLE y, p ∣ x + m := by
    intro m hmR
    let p_sub := e ⟨m, hmR⟩
    let p : ℕ := p_sub.1
    have hp_large : p ∈ P_large := p_sub.2
    have hp_in_y : p ∈ Nat.primesLE y := (Finset.mem_sdiff.mp hp_large).1
    have hp_not_20 : p ∉ Nat.primesLE (y / 20) := (Finset.mem_sdiff.mp hp_large).2
    have hp_not_small : p ∉ P_small := fun h =>
      hp_not_20 (Nat.primesLE_mono hz h)
    have hp_not_med : p ∉ P_med := fun h =>
      hp_not_20 (Finset.mem_sdiff.mp h).1
    have hap : a p = p - m % p := by
      have ha_eq : a p = a_large p := by simp [a, hp_not_small, hp_not_med]
      rw [ha_eq]
      have hex : ∃ r : {r // r ∈ R}, (e r : ℕ) = p := ⟨⟨m, hmR⟩, rfl⟩
      simp only [a_large, hex, ↓reduceDIte]
      have hchoose : hex.choose = ⟨m, hmR⟩ := he_inj (Subtype.ext hex.choose_spec)
      rw [hchoose]
    have hmod : x + m ≡ a p + m [MOD p] := (hx_mod p hp_in_y).add_right m
    have hdvd_ap : p ∣ a p + m := by
      rw [hap]
      have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp_in_y).pos
      have hmlt : m % p < p := Nat.mod_lt m hp_pos
      have hdiv : p * (m / p) + m % p = m := Nat.div_add_mod m p
      refine ⟨1 + m / p, ?_⟩
      rw [mul_add, mul_one]
      omega
    exact ⟨p, hp_in_y, Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hdvd_ap))⟩
  intro m hm
  apply hnot_prime_of_dvd m hm
  by_cases hmed : ∃ p ∈ P_med, p ∣ m
  · obtain ⟨p, hp_med, hp_dvd⟩ := hmed
    have hp_in_20 : p ∈ Nat.primesLE (y / 20) := (Finset.mem_sdiff.mp hp_med).1
    have hp_not_small : p ∉ P_small := (Finset.mem_sdiff.mp hp_med).2
    have hp_in_y : p ∈ Nat.primesLE y := Nat.primesLE_mono (Nat.div_le_self y 20) hp_in_20
    have hap : a p = 0 := by simp [a, hp_not_small, hp_med]
    have hmod : x + m ≡ 0 + m [MOD p] := by
      rw [← hap]; exact (hx_mod p hp_in_y).add_right m
    rw [zero_add] at hmod
    exact ⟨p, hp_in_y, Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hp_dvd))⟩
  · push Not at hmed
    by_cases hsm : m ∈ smoothUpTo U z
    · exact hcover_R m (Finset.mem_union_right _ hsm)
    · have hmT : m ∈ largePrimeFacUpTo U (y / 20) := by
        rw [smoothUpTo, Finset.mem_filter] at hsm
        push Not at hsm
        obtain ⟨q, hq_mem, hqz⟩ := hsm hm
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
        have hq20 : y / 20 < q := by
          by_contra hle
          push Not at hle
          have hq_med : q ∈ P_med := by
            rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
            exact ⟨⟨hle, hqp⟩, fun h => by omega⟩
          exact hmed q hq_med hqm
        rw [largePrimeFacUpTo, Finset.mem_filter]
        exact ⟨hm, q, hq_mem, hq20⟩
      by_cases hT' : m ∈ T'
      · exact hcover_R m (Finset.mem_union_left _ hT')
      · rw [Finset.mem_filter] at hT'
        push Not at hT'
        obtain ⟨p, hp_small, hp_dvd⟩ := hT' hmT
        have hp_in_y : p ∈ Nat.primesLE y :=
          Nat.primesLE_mono (hz.trans (Nat.div_le_self y 20)) hp_small
        have hap : a p = a_small p := by simp [a, hp_small]
        have hmod : x + m ≡ a_small p + m [MOD p] := by
          rw [← hap]; exact (hx_mod p hp_in_y).add_right m
        rw [add_comm] at hp_dvd
        exact ⟨p, hp_in_y, Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hp_dvd))⟩

/-- Extract a large prime gap `(n + 1).nth Prime - n.nth Prime > U` from a composite interval
`(x, x + U]`. -/
private lemma prime_gap_of_composite_interval {x U : ℕ}
    (hx : 2 ≤ x) (hcomp : ∀ m ∈ Finset.Icc 1 U, ¬ (x + m).Prime) :
    let n := Nat.primeCounting x - 1
    n + 1 = Nat.primeCounting x ∧
      Nat.nth Nat.Prime n ≤ x ∧
      U < Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n := by
  intro n
  have hpi_pos : 1 ≤ Nat.primeCounting x := by
    have h2 : 0 < Nat.primeCounting 2 := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨le_rfl, Nat.prime_two⟩⟩
    exact lt_of_lt_of_le h2 (Nat.monotone_primeCounting hx)
  have hn1 : n + 1 = Nat.primeCounting x := Nat.sub_add_cancel hpi_pos
  have hle_x : Nat.nth Nat.Prime n ≤ x := by
    by_contra hgt
    push Not at hgt
    have h1 : x + 1 ≤ Nat.nth Nat.Prime n := hgt
    have h2 : Nat.primeCounting' (x + 1) ≤ Nat.primeCounting' (Nat.nth Nat.Prime n) :=
      Nat.monotone_primeCounting' h1
    rw [← Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting'_nth_eq] at h2
    omega
  have hgt_xU : x + U < Nat.nth Nat.Prime (n + 1) := by
    by_contra hle
    push Not at hle
    let p := Nat.nth Nat.Prime (n + 1)
    have hp_prime : p.Prime := Nat.prime_nth_prime (n + 1)
    have hp_le_x : p ≤ x := by
      by_contra hgt
      push Not at hgt
      have hm : p - x ∈ Finset.Icc 1 U := by
        rw [Finset.mem_Icc]; omega
      have heq : x + (p - x) = p := by omega
      exact hcomp (p - x) hm (heq.symm ▸ hp_prime)
    have hcount_succ : Nat.primeCounting' (p + 1) = n + 2 := by
      change Nat.count Nat.Prime (p + 1) = n + 2
      rw [Nat.count_succ]
      simp only [hp_prime, ↓reduceIte]
      change Nat.primeCounting' (Nat.nth Nat.Prime (n + 1)) + 1 = n + 2
      rw [Nat.primeCounting'_nth_eq]
    have hmono : Nat.primeCounting' (p + 1) ≤ Nat.primeCounting' (x + 1) :=
      Nat.monotone_primeCounting' (by omega)
    rw [hcount_succ, ← Nat.primeCounting_eq_primeCounting'_succ] at hmono
    omega
  exact ⟨hn1, hle_x, by omega⟩

/-! ### Section 5: Elementary asymptotic helpers (`Filter.Eventually`) -/

private lemma eventually_log_div_rpow_lt {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in Filter.atTop, Real.log t / t ^ r < ε := by
  have h := (isLittleO_log_rpow_atTop hr).bound (half_pos hε)
  filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with t ht ht1
  have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1.le
  have hrpow_pos : 0 < t ^ r := Real.rpow_pos_of_pos (by linarith) r
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hrpow_pos.le] at ht
  rw [div_lt_iff₀ hrpow_pos]
  nlinarith

private lemma eventually_log_sq_div_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in Filter.atTop, (Real.log t) ^ 2 / t < ε := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h := eventually_log_div_rpow_lt (r := 1 / 2) (by norm_num) hsqrt_pos
  filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with t ht ht1
  have ht_pos : 0 < t := by linarith
  have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1.le
  rw [← Real.sqrt_eq_rpow] at ht
  have hsq : (Real.log t / Real.sqrt t) ^ 2 < (Real.sqrt ε) ^ 2 := by
    gcongr
  rw [div_pow, Real.sq_sqrt ht_pos.le, Real.sq_sqrt hε.le] at hsq
  exact hsq

private lemma mul_le_exp_of_ge {C t : ℝ} (hC : 0 ≤ C) (ht : 4 * C ≤ t) :
    C * t ≤ Real.exp t := by
  have ht0 : 0 ≤ t := by linarith
  have h1 : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have h2 : (t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 := by gcongr
  have h3 : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h3] at h2
  nlinarith

/-! ### Section 6: Proof of Rankin's Theorem (`Erdos4.erdos_4.variants.rankin`) -/

private lemma nat_div_twenty_bounds (y : ℕ) :
    (y : ℝ) / 20 - 1 < ((y / 20 : ℕ) : ℝ) ∧ ((y / 20 : ℕ) : ℝ) ≤ (y : ℝ) / 20 := by
  have hmod : 20 * (y / 20) + y % 20 = y := Nat.div_add_mod y 20
  have hlt : y % 20 < 20 := Nat.mod_lt y (by norm_num)
  have h1 : (20 : ℝ) * ((y / 20 : ℕ) : ℝ) + ((y % 20 : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast hmod
  have h2 : ((y % 20 : ℕ) : ℝ) < 20 := by exact_mod_cast hlt
  have h3 : (0 : ℝ) ≤ ((y % 20 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

private noncomputable abbrev rankinL1 (y : ℕ) : ℝ := Real.log (y : ℝ)
private noncomputable abbrev rankinL2 (y : ℕ) : ℝ := Real.log (rankinL1 y)
private noncomputable abbrev rankinL3 (y : ℕ) : ℝ := Real.log (rankinL2 y)
private noncomputable abbrev rankinUReal (y : ℕ) : ℝ :=
  (1 / 4000 : ℝ) * (y : ℝ) * rankinL1 y * rankinL3 y / (rankinL2 y) ^ 2

private structure RankinY (N : ℕ) where
  X_pi : ℝ
  hX_pi : ∀ t : ℕ, X_pi ≤ (t : ℝ) →
    (Nat.primeCounting t : ℝ) ≤ 2 * (t : ℝ) / Real.log (t : ℝ)
  y : ℕ
  hy1200 : 1200 ≤ y
  hyX : (40 : ℝ) * (max X_pi 2) ≤ (y : ℝ)
  hyN : (N : ℝ) + 1 < Real.exp ((y : ℝ) / 3)
  hL1_ge : max (16 * Real.exp 32) (max (2 * Real.log 40) 100) ≤ rankinL1 y
  hL2_ge : 64 ≤ rankinL2 y
  hL3_ge : 10 ≤ rankinL3 y
  hlog_y1 : Real.log ((y : ℝ) + 1) ≤ 0.04 * (y : ℝ)
  hsqrt_y : 2 * Real.sqrt (y : ℝ) * rankinL1 y ≤ 0.1 * (y : ℝ)
  hL2sq_L1 : (rankinL2 y) ^ 2 / rankinL1 y < (1 / 8000 : ℝ)
  hL3_L2 : rankinL3 y / rankinL2 y < 1 / 2
  hL2_L1 : rankinL2 y / rankinL1 y < 1 / 40

private lemma exists_rankinY (N : ℕ) : Nonempty (RankinY N) := by
  obtain ⟨X_pi, hX_pi⟩ :
      ∃ X_pi : ℝ, ∀ t : ℕ, X_pi ≤ (t : ℝ) →
        (Nat.primeCounting t : ℝ) ≤ 2 * (t : ℝ) / Real.log (t : ℝ) := by
    have hev := Chebyshev.eventually_primeCounting_le (ε := 0.1) (by norm_num)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨X₀, hX₀⟩ := hev
    refine ⟨max X₀ 2, fun t ht => ?_⟩
    have htX : X₀ ≤ (t : ℝ) := (le_max_left X₀ 2).trans ht
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := (le_max_right X₀ 2).trans ht
    have hpi := hX₀ (t : ℝ) htX
    rw [Nat.floor_natCast] at hpi
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
    have h4 : Real.log 4 + 0.1 ≤ 2 := by linarith [log_four_lt]
    calc (Nat.primeCounting t : ℝ)
        ≤ (Real.log 4 + 0.1) * (t : ℝ) / Real.log (t : ℝ) := hpi
      _ ≤ 2 * (t : ℝ) / Real.log (t : ℝ) := by gcongr
  have hcast : Filter.Tendsto (fun y : ℕ => (y : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hL1 : Filter.Tendsto rankinL1 Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hL2 : Filter.Tendsto rankinL2 Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hL1
  have hL3 : Filter.Tendsto rankinL3 Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hL2
  have h1 : ∀ᶠ y : ℕ in Filter.atTop, 1200 ≤ y := Filter.eventually_ge_atTop 1200
  have h2 : ∀ᶠ y : ℕ in Filter.atTop, (40 : ℝ) * (max X_pi 2) ≤ (y : ℝ) :=
    hcast.eventually (Filter.eventually_ge_atTop _)
  have h3 : ∀ᶠ y : ℕ in Filter.atTop, (N : ℝ) + 1 < Real.exp ((y : ℝ) / 3) := by
    have hexp : Filter.Tendsto (fun y : ℕ => Real.exp ((y : ℝ) / 3)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp
        ((Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3)).comp hcast)
    exact hexp.eventually (Filter.eventually_gt_atTop _)
  have h4 : ∀ᶠ y : ℕ in Filter.atTop,
      max (16 * Real.exp 32) (max (2 * Real.log 40) 100) ≤ rankinL1 y :=
    hL1.eventually (Filter.eventually_ge_atTop _)
  have h5 : ∀ᶠ y : ℕ in Filter.atTop, 64 ≤ rankinL2 y :=
    hL2.eventually (Filter.eventually_ge_atTop 64)
  have h6 : ∀ᶠ y : ℕ in Filter.atTop, 10 ≤ rankinL3 y :=
    hL3.eventually (Filter.eventually_ge_atTop 10)
  have h7 : ∀ᶠ y : ℕ in Filter.atTop, Real.log ((y : ℝ) + 1) ≤ 0.04 * (y : ℝ) := by
    have hadd : Filter.Tendsto (fun y : ℕ => (y : ℝ) + 1) Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id).comp hcast
    have ht := hadd.eventually (eventually_log_div_rpow_lt (r := 1) one_pos (ε := 0.02) (by norm_num))
    filter_upwards [ht, Filter.eventually_ge_atTop 10] with y hy_lt hy10
    rw [Real.rpow_one] at hy_lt
    have hy1_pos : 0 < (y : ℝ) + 1 := by positivity
    have hmul : Real.log ((y : ℝ) + 1) < 0.02 * ((y : ℝ) + 1) := (div_lt_iff₀ hy1_pos).mp hy_lt
    have hy10' : (10 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy10
    linarith
  have h8 : ∀ᶠ y : ℕ in Filter.atTop, 2 * Real.sqrt (y : ℝ) * rankinL1 y ≤ 0.1 * (y : ℝ) := by
    have ht := hcast.eventually (eventually_log_div_rpow_lt (r := 1 / 2) (by norm_num) (ε := 0.05) (by norm_num))
    filter_upwards [ht, Filter.eventually_ge_atTop 1] with y hy_lt hy1
    rw [← Real.sqrt_eq_rpow] at hy_lt
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
    have hsq_pos : 0 < Real.sqrt (y : ℝ) := Real.sqrt_pos.mpr hy_pos
    have hmul : rankinL1 y < 0.05 * Real.sqrt (y : ℝ) := (div_lt_iff₀ hsq_pos).mp hy_lt
    have hsq_eq : Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) = (y : ℝ) := Real.mul_self_sqrt hy_pos.le
    calc 2 * Real.sqrt (y : ℝ) * rankinL1 y
        ≤ 2 * Real.sqrt (y : ℝ) * (0.05 * Real.sqrt (y : ℝ)) := by gcongr
      _ = 0.1 * (Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ)) := by ring
      _ = 0.1 * (y : ℝ) := by rw [hsq_eq]
  have h9 : ∀ᶠ y : ℕ in Filter.atTop, (rankinL2 y) ^ 2 / rankinL1 y < (1 / 8000 : ℝ) :=
    hL1.eventually (eventually_log_sq_div_lt (ε := 1 / 8000) (by norm_num))
  have h10 : ∀ᶠ y : ℕ in Filter.atTop, rankinL3 y / rankinL2 y < 1 / 2 := by
    have ht := hL2.eventually (eventually_log_div_rpow_lt (r := 1) one_pos (ε := 1 / 2) (by norm_num))
    filter_upwards [ht] with y hy_lt
    simpa only [Real.rpow_one] using hy_lt
  have h11 : ∀ᶠ y : ℕ in Filter.atTop, rankinL2 y / rankinL1 y < 1 / 40 := by
    have ht := hL1.eventually (eventually_log_div_rpow_lt (r := 1) one_pos (ε := 1 / 40) (by norm_num))
    filter_upwards [ht] with y hy_lt
    simpa only [Real.rpow_one] using hy_lt
  have hall : ∀ᶠ y : ℕ in Filter.atTop,
      1200 ≤ y ∧
      (40 : ℝ) * (max X_pi 2) ≤ (y : ℝ) ∧
      (N : ℝ) + 1 < Real.exp ((y : ℝ) / 3) ∧
      max (16 * Real.exp 32) (max (2 * Real.log 40) 100) ≤ rankinL1 y ∧
      64 ≤ rankinL2 y ∧
      10 ≤ rankinL3 y ∧
      Real.log ((y : ℝ) + 1) ≤ 0.04 * (y : ℝ) ∧
      2 * Real.sqrt (y : ℝ) * rankinL1 y ≤ 0.1 * (y : ℝ) ∧
      (rankinL2 y) ^ 2 / rankinL1 y < (1 / 8000 : ℝ) ∧
      rankinL3 y / rankinL2 y < 1 / 2 ∧
      rankinL2 y / rankinL1 y < 1 / 40 := by
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] with
      y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨y, hy1200, hyX, hyN, hL1_ge, hL2_ge, hL3_ge, hlog_y1, hsqrt_y, hL2sq_L1, hL3_L2, hL2_L1⟩ :=
    hall.exists
  exact ⟨⟨X_pi, hX_pi, y, hy1200, hyX, hyN, hL1_ge, hL2_ge, hL3_ge, hlog_y1, hsqrt_y, hL2sq_L1, hL3_L2, hL2_L1⟩⟩

private lemma rankinUReal_ge_two_mul_y {N : ℕ} (P : RankinY N) :
    2 * (P.y : ℝ) ≤ rankinUReal P.y := by
  have hL1_pos : 0 < rankinL1 P.y := by
    have : (100 : ℝ) ≤ rankinL1 P.y := (le_max_right _ _).trans ((le_max_right _ _).trans P.hL1_ge)
    linarith
  have hL2_pos : 0 < rankinL2 P.y := by linarith [P.hL2_ge]
  have h1 : (rankinL2 P.y) ^ 2 < (1 / 8000 : ℝ) * rankinL1 P.y := (div_lt_iff₀ hL1_pos).mp P.hL2sq_L1
  have hy_pos : (0 : ℝ) < (P.y : ℝ) := by exact_mod_cast (by have := P.hy1200; omega : 0 < P.y)
  simp only [rankinUReal]
  rw [le_div_iff₀ (by positivity)]
  have h2 : 2 * (rankinL2 P.y) ^ 2 ≤ (1 / 4000 : ℝ) * rankinL1 P.y * rankinL3 P.y := by
    have h2a : 2 * (rankinL2 P.y) ^ 2 ≤ (1 / 4000 : ℝ) * rankinL1 P.y := by linarith
    calc 2 * (rankinL2 P.y) ^ 2 ≤ (1 / 4000 : ℝ) * rankinL1 P.y := h2a
      _ = ((1 / 4000 : ℝ) * rankinL1 P.y) * 1 := (mul_one _).symm
      _ ≤ ((1 / 4000 : ℝ) * rankinL1 P.y) * rankinL3 P.y :=
          mul_le_mul_of_nonneg_left (by linarith [P.hL3_ge]) (by positivity)
  calc 2 * (P.y : ℝ) * (rankinL2 P.y) ^ 2 = (P.y : ℝ) * (2 * (rankinL2 P.y) ^ 2) := by ring
    _ ≤ (P.y : ℝ) * ((1 / 4000 : ℝ) * rankinL1 P.y * rankinL3 P.y) :=
        mul_le_mul_of_nonneg_left h2 hy_pos.le
    _ = (1 / 4000 : ℝ) * (P.y : ℝ) * rankinL1 P.y * rankinL3 P.y := by ring

private lemma rankin_composite_interval {N : ℕ} (P : RankinY N) :
    ∃ x : ℕ, primorial P.y ≤ x ∧ x < 2 * primorial P.y ∧
      ∀ m ∈ Finset.Icc 1 ⌊rankinUReal P.y⌋₊, ¬ (x + m).Prime := by
  let y := P.y
  let L1 := rankinL1 y
  let L2 := rankinL2 y
  let L3 := rankinL3 y
  let U_real := rankinUReal y
  let U : ℕ := ⌊U_real⌋₊
  let A : ℝ := L1 * L3 / (40 * L2)
  let z : ℕ := ⌊Real.exp A⌋₊
  let η : ℝ := 20 * L2 / L1
  let d : ℕ := y / 20
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by have := P.hy1200; omega : 0 < y)
  have hy1200' : (1200 : ℝ) ≤ (y : ℝ) := by exact_mod_cast P.hy1200
  have hL1_100 : (100 : ℝ) ≤ L1 := (le_max_right _ _).trans ((le_max_right _ _).trans P.hL1_ge)
  have hL1_40 : 2 * Real.log 40 ≤ L1 := (le_max_left _ _).trans ((le_max_right _ _).trans P.hL1_ge)
  have hL1_exp32 : 16 * Real.exp 32 ≤ L1 := (le_max_left _ _).trans P.hL1_ge
  have hL1_pos : 0 < L1 := by linarith
  have hL2_pos : 0 < L2 := by linarith [P.hL2_ge]
  have hL3_pos : 0 < L3 := by linarith [P.hL3_ge]
  have hA_ge4 : 4 ≤ A := by
    have h1 : 1 < L1 / (40 * L2) := by
      have : L2 < (1 / 40 : ℝ) * L1 := (div_lt_iff₀ hL1_pos).mp P.hL2_L1
      rw [one_lt_div (by positivity)]
      linarith
    have h2 : A = (L1 / (40 * L2)) * L3 := by simp only [A]; ring
    rw [h2]
    have h3 : (1 : ℝ) * 4 ≤ (L1 / (40 * L2)) * L3 :=
      mul_le_mul h1.le (by linarith [P.hL3_ge]) (by norm_num) (by positivity)
    linarith
  have hA_le_half : A ≤ L1 / 2 := by
    have h1 : L3 < (1 / 2 : ℝ) * L2 := (div_lt_iff₀ hL2_pos).mp P.hL3_L2
    simp only [A]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : L1 * L3 ≤ (1 / 2 : ℝ) * (L1 * L2) := by
      rw [show (1 / 2 : ℝ) * (L1 * L2) = L1 * ((1 / 2 : ℝ) * L2) by ring]
      exact mul_le_mul_of_nonneg_left h1.le hL1_pos.le
    have h3 : L1 * (40 * L2) = 40 * (L1 * L2) := by ring
    have hpos : 0 ≤ L1 * L2 := by positivity
    linarith
  have hA_le_L1 : A ≤ L1 := by linarith
  have hz_ge2 : 2 ≤ z := by
    have hexp4 : (2 : ℝ) ≤ Real.exp A := by
      have h1 : (4 : ℝ) + 1 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have h2 : Real.exp 4 ≤ Real.exp A := Real.exp_le_exp.mpr hA_ge4
      linarith
    exact Nat.le_floor hexp4
  have hz_le_expA : (z : ℝ) ≤ Real.exp A := Nat.floor_le (Real.exp_pos A).le
  have hexpA_lt_z1 : Real.exp A < (z : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp A)
  have hlogz_le_A : Real.log (z : ℝ) ≤ A := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    rw [← Real.log_exp A]
    exact Real.log_le_log hz_pos hz_le_expA
  have hA_le_logz1 : A ≤ Real.log ((z : ℝ) + 1) := by
    rw [← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos A) hexpA_lt_z1.le
  have hd_bounds := nat_div_twenty_bounds y
  have hz_le_d : z ≤ d := by
    have hz_sqrt : (z : ℝ) ≤ Real.sqrt (y : ℝ) := by
      calc (z : ℝ) ≤ Real.exp A := hz_le_expA
        _ ≤ Real.exp (L1 / 2) := Real.exp_le_exp.mpr hA_le_half
        _ = Real.sqrt (y : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy_pos]
            congr 1; simp only [L1]; ring
    have hsqrt_le : Real.sqrt (y : ℝ) ≤ (y : ℝ) / 20 - 1 := by
      have h1 : (y : ℝ) ≤ ((y : ℝ) / 20 - 1) ^ 2 := by
        have hsq : ((y : ℝ) / 20 - 1) ^ 2 - (y : ℝ) = ((y : ℝ) / 20) * ((y : ℝ) / 20 - 22) + 1 := by
          ring
        have hpos1 : 0 ≤ (y : ℝ) / 20 := by positivity
        have hpos2 : 0 ≤ (y : ℝ) / 20 - 22 := by linarith
        linarith [mul_nonneg hpos1 hpos2]
      exact (Real.sqrt_le_left (by linarith)).mpr h1
    have hz_real : (z : ℝ) ≤ (d : ℝ) := by linarith [hd_bounds.1]
    exact_mod_cast hz_real
  have hU_real_ge_2y : 2 * (y : ℝ) ≤ U_real := rankinUReal_ge_two_mul_y P
  have hU_real_pos : 0 < U_real := by linarith
  have hU_ge_y : (y : ℝ) ≤ (U : ℝ) := by
    have h1 : U_real - 1 < (U : ℝ) := Nat.sub_one_lt_floor U_real
    linarith
  have hU_ge_1 : 1 ≤ U := by
    have : (1 : ℝ) ≤ (U : ℝ) := by linarith
    exact_mod_cast this
  have hU_le_real : (U : ℝ) ≤ U_real := Nat.floor_le hU_real_pos.le
  have hL3_le_L2sq : L3 ≤ L2 ^ 2 := by
    have h1 : L3 < L2 := by linarith [(div_lt_iff₀ hL2_pos).mp P.hL3_L2]
    calc L3 ≤ L2 := h1.le
      _ = L2 * 1 := (mul_one _).symm
      _ ≤ L2 * L2 := mul_le_mul_of_nonneg_left (by linarith [P.hL2_ge]) hL2_pos.le
      _ = L2 ^ 2 := (sq _).symm
  have hU_le_yL1 : (U : ℝ) ≤ (y : ℝ) * L1 := by
    have h3 : U_real ≤ (y : ℝ) * L1 := by
      simp only [U_real]
      rw [div_le_iff₀ (by positivity)]
      have hyL1 : 0 ≤ (y : ℝ) * L1 := by positivity
      calc (1 / 4000 : ℝ) * (y : ℝ) * L1 * L3
          = ((1 / 4000 : ℝ) * ((y : ℝ) * L1)) * L3 := by ring
        _ ≤ ((y : ℝ) * L1) * L3 := mul_le_mul_of_nonneg_right (by linarith) hL3_pos.le
        _ ≤ ((y : ℝ) * L1) * L2 ^ 2 := mul_le_mul_of_nonneg_left hL3_le_L2sq hyL1
    exact hU_le_real.trans h3
  -- Bound #S_smooth ≤ (1 / 16) * y / L1.
  have hsmooth_card : ((smoothUpTo U z).card : ℝ) ≤ (1 / 16 : ℝ) * (y : ℝ) / L1 := by
    have hη0 : 0 < η := by positivity
    have hη_half : η ≤ 1 / 2 := by
      have h1 : L2 < (1 / 40 : ℝ) * L1 := (div_lt_iff₀ hL1_pos).mp P.hL2_L1
      simp only [η]
      rw [div_le_iff₀ hL1_pos]
      linarith
    have hs1 := card_smoothUpTo_le hU_ge_1 hz_ge2 hA_ge4 hlogz_le_A hη0 hη_half
    have hlogU_ge : L1 ≤ Real.log (U : ℝ) := Real.log_le_log hy_pos hU_ge_y
    have hη_logU : 20 * L2 ≤ η * Real.log (U : ℝ) := by
      calc 20 * L2 = η * L1 := by simp only [η]; field_simp [hL1_pos.ne']
        _ ≤ η * Real.log (U : ℝ) := by gcongr
    have hηA : η * A = (1 / 2 : ℝ) * L3 := by
      simp only [η, A]
      field_simp [hL1_pos.ne', hL2_pos.ne']
      ring
    have hexp_ηA : Real.exp (η * A) = Real.sqrt L2 := by
      rw [hηA, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL2_pos]
      congr 1; simp only [L3]; ring
    have h8sqrt : 8 * Real.sqrt L2 ≤ L2 := by
      have h8 : (8 : ℝ) ≤ Real.sqrt L2 :=
        (Real.le_sqrt (by norm_num) hL2_pos.le).mpr (by linarith [P.hL2_ge])
      calc 8 * Real.sqrt L2 ≤ Real.sqrt L2 * Real.sqrt L2 :=
            mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _)
        _ = L2 := Real.mul_self_sqrt hL2_pos.le
    have hlogA : Real.log A ≤ L2 := Real.log_le_log (by linarith) hA_le_L1
    have hexp_le : -η * Real.log (U : ℝ) + 16 * Real.log A + 32 + 8 * Real.exp (η * A) ≤
        -3 * L2 + 32 := by
      rw [hexp_ηA]; linarith
    have hexp_L2 : Real.exp L2 = L1 := Real.exp_log hL1_pos
    have hexp_eval : Real.exp (-3 * L2 + 32) = Real.exp 32 / L1 ^ 3 := by
      rw [Real.exp_add, show (-3 : ℝ) * L2 = -(3 * L2) by ring, Real.exp_neg,
        show (3 : ℝ) * L2 = ((3 : ℕ) : ℝ) * L2 by norm_num, Real.exp_nat_mul, hexp_L2]
      ring
    have hexp32_div : Real.exp 32 / L1 ≤ 1 / 16 := by
      rw [div_le_iff₀ hL1_pos]; linarith
    calc ((smoothUpTo U z).card : ℝ)
        ≤ (U : ℝ) * Real.exp (-η * Real.log (U : ℝ) + 16 * Real.log A + 32 + 8 * Real.exp (η * A)) := hs1
      _ ≤ (U : ℝ) * Real.exp (-3 * L2 + 32) := by gcongr
      _ = (U : ℝ) * (Real.exp 32 / L1 ^ 3) := by rw [hexp_eval]
      _ ≤ ((y : ℝ) * L1) * (Real.exp 32 / L1 ^ 3) := by gcongr
      _ = (Real.exp 32 / L1) * ((y : ℝ) / L1) := by field_simp [hL1_pos.ne']
      _ ≤ (1 / 16 : ℝ) * ((y : ℝ) / L1) :=
          mul_le_mul_of_nonneg_right hexp32_div (by positivity)
      _ = (1 / 16 : ℝ) * (y : ℝ) / L1 := by ring
  -- Bound #T and apply greedy sieve over primes ≤ z.
  have hd_ge_y40 : (y : ℝ) / 40 ≤ (d : ℝ) := by linarith [hd_bounds.1]
  have hd1_gt : (y : ℝ) / 20 < ((d + 1 : ℕ) : ℝ) := by push_cast; linarith [hd_bounds.1]
  have hd_ge_X : P.X_pi ≤ (d : ℝ) := by
    have h1 : P.X_pi ≤ max P.X_pi 2 := le_max_left _ _
    linarith [P.hyX]
  have hd1_ge_X : P.X_pi ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlogd : (1 / 2 : ℝ) * L1 ≤ Real.log (d : ℝ) := by
    have h1 : Real.log ((y : ℝ) / 40) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (by positivity) hd_ge_y40
    rw [Real.log_div hy_pos.ne' (by norm_num)] at h1
    change Real.log (y : ℝ) - Real.log 40 ≤ Real.log (d : ℝ) at h1
    have hL1_def : L1 = Real.log (y : ℝ) := rfl
    linarith
  have hlogd1 : (1 / 2 : ℝ) * L1 ≤ Real.log ((d + 1 : ℕ) : ℝ) :=
    hlogd.trans (Real.log_le_log (by linarith) (by push_cast; linarith))
  have hB_log : Real.log ((U / (d + 1) : ℕ) : ℝ) ≤ L2 := by
    have hB_le_L1 : ((U / (d + 1) : ℕ) : ℝ) ≤ L1 := by
      have h1 : ((U / (d + 1) : ℕ) : ℝ) ≤ (U : ℝ) / ((d + 1 : ℕ) : ℝ) := Nat.cast_div_le
      have h2 : (U : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 20 * U_real / (y : ℝ) := by
        calc (U : ℝ) / ((d + 1 : ℕ) : ℝ)
            ≤ U_real / ((y : ℝ) / 20) := by gcongr
          _ = 20 * U_real / (y : ℝ) := by field_simp
      have h3 : 20 * U_real / (y : ℝ) ≤ L1 := by
        simp only [U_real]
        have hsimp : 20 * ((1 / 4000 : ℝ) * (y : ℝ) * L1 * L3 / L2 ^ 2) / (y : ℝ) =
            (1 / 200 : ℝ) * L1 * (L3 / L2 ^ 2) := by
          field_simp [hy_pos.ne']; ring
        rw [hsimp]
        have hfrac : L3 / L2 ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hL3_le_L2sq
        calc (1 / 200 : ℝ) * L1 * (L3 / L2 ^ 2)
            ≤ (1 / 200 : ℝ) * L1 * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ ≤ L1 := by linarith
      exact h1.trans (h2.trans h3)
    by_cases hB0 : U / (d + 1) = 0
    · rw [hB0, Nat.cast_zero, Real.log_zero]; exact hL2_pos.le
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hB0) hB_le_L1
  have hT_card : ((largePrimeFacUpTo U d).card : ℝ) ≤ 8 * (U : ℝ) * L2 / L1 :=
    card_largePrimeFacUpTo_le hL1_pos hlogd1
      (fun t ht => P.hX_pi t (hd1_ge_X.trans (by exact_mod_cast ht)))
      hB_log (by have := P.hL2_ge; linarith)
  obtain ⟨a_small, ha_small⟩ := exists_residue_greedy_sieve (Nat.primesLE z) (largePrimeFacUpTo U d)
    (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)
  have hT'_card :
      (((largePrimeFacUpTo U d).filter
            (fun m => ∀ p ∈ Nat.primesLE z, ¬ (p ∣ m + a_small p))).card : ℝ) ≤
        (1 / 8 : ℝ) * (y : ℝ) / L1 := by
    have hmertens : ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) ≤ 1 / A :=
      (prod_one_sub_inv_le_inv_log (by omega : 1 ≤ z)).trans
        (one_div_le_one_div_of_le (by linarith) hA_le_logz1)
    have hprod_nonneg : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
      linarith [inv_le_one_of_one_le₀ hp1]
    have halg : (8 * U_real * L2 / L1) * (1 / A) = (320 / 4000 : ℝ) * ((y : ℝ) / L1) := by
      change (8 * ((1 / 4000 : ℝ) * (y : ℝ) * L1 * L3 / L2 ^ 2) * L2 / L1) *
        (1 / (L1 * L3 / (40 * L2))) = (320 / 4000 : ℝ) * ((y : ℝ) / L1)
      field_simp [hL1_pos.ne', hL2_pos.ne', hL3_pos.ne']
      ring
    calc (((largePrimeFacUpTo U d).filter
              (fun m => ∀ p ∈ Nat.primesLE z, ¬ (p ∣ m + a_small p))).card : ℝ)
        ≤ ((largePrimeFacUpTo U d).card : ℝ) * ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) := ha_small
      _ ≤ (8 * (U : ℝ) * L2 / L1) * (1 / A) := by gcongr
      _ ≤ (8 * U_real * L2 / L1) * (1 / A) := by
          have : 0 ≤ 1 / A := by positivity
          gcongr
      _ = (320 / 4000 : ℝ) * ((y : ℝ) / L1) := halg
      _ ≤ (1 / 8 : ℝ) * ((y : ℝ) / L1) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 / 8 : ℝ) * (y : ℝ) / L1 := by ring
  -- Lower bound on #P_large = π y - π d.
  have hPlarge_card : (1 / 4 : ℝ) * (y : ℝ) / L1 ≤
      ((Nat.primesLE y \ Nat.primesLE d).card : ℝ) := by
    have hsub : Nat.primesLE d ⊆ Nat.primesLE y := Nat.primesLE_mono (Nat.div_le_self y 20)
    have hcard_sdiff : ((Nat.primesLE y \ Nat.primesLE d).card : ℝ) =
        (Nat.primeCounting y : ℝ) - (Nat.primeCounting d : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
        Nat.primesLE_card_eq_primeCounting,
        Nat.cast_sub (Nat.monotone_primeCounting (Nat.div_le_self y 20))]
    rw [hcard_sdiff]
    have hpi_y : (0.65 : ℝ) * (y : ℝ) / L1 ≤ (Nat.primeCounting y : ℝ) := by
      have hge := Chebyshev.pi_ge y
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hnum : (0.65 : ℝ) * (y : ℝ) ≤ (y : ℝ) * Real.log 2 - Real.log ((y : ℝ) + 1) := by
        have hmul : (y : ℝ) * (0.69 : ℝ) ≤ (y : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2.le hy_pos.le
        linarith [P.hlog_y1]
      calc (0.65 : ℝ) * (y : ℝ) / L1
          ≤ ((y : ℝ) * Real.log 2 - Real.log ((y : ℝ) + 1)) / L1 := by gcongr
        _ ≤ (Nat.primeCounting y : ℝ) := by
            simpa only [L1, Nat.cast_add, Nat.cast_one] using hge
    have hpi_d : (Nat.primeCounting d : ℝ) ≤ (0.2 : ℝ) * (y : ℝ) / L1 := by
      calc (Nat.primeCounting d : ℝ)
          ≤ 2 * (d : ℝ) / Real.log (d : ℝ) := P.hX_pi d hd_ge_X
        _ ≤ 2 * ((y : ℝ) / 20) / ((1 / 2 : ℝ) * L1) := by gcongr; exact hd_bounds.2
        _ = (0.2 : ℝ) * (y : ℝ) / L1 := by ring
    have hdiff : (0.65 : ℝ) * (y : ℝ) / L1 - (0.2 : ℝ) * (y : ℝ) / L1 - (1 / 4 : ℝ) * (y : ℝ) / L1 =
        (0.2 : ℝ) * ((y : ℝ) / L1) := by ring
    have hnonneg : (0 : ℝ) ≤ (y : ℝ) / L1 := by positivity
    linarith
  have hR_le :
      (((largePrimeFacUpTo U d).filter
            (fun m => ∀ p ∈ Nat.primesLE z, ¬ (p ∣ m + a_small p))) ∪
          smoothUpTo U z).card ≤
        (Nat.primesLE y \ Nat.primesLE d).card := by
    have hreal :
        ((((largePrimeFacUpTo U d).filter
              (fun m => ∀ p ∈ Nat.primesLE z, ¬ (p ∣ m + a_small p))) ∪
            smoothUpTo U z).card : ℝ) ≤
          ((Nat.primesLE y \ Nat.primesLE d).card : ℝ) := by
      have hunion :
          ((((largePrimeFacUpTo U d).filter
                (fun m => ∀ p ∈ Nat.primesLE z, ¬ (p ∣ m + a_small p))) ∪
              smoothUpTo U z).card : ℝ) ≤
            (((largePrimeFacUpTo U d).filter
                (fun m => ∀ p ∈ Nat.primesLE z, ¬ (p ∣ m + a_small p))).card : ℝ) +
              ((smoothUpTo U z).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hdiff : (1 / 4 : ℝ) * (y : ℝ) / L1 -
          ((1 / 8 : ℝ) * (y : ℝ) / L1 + (1 / 16 : ℝ) * (y : ℝ) / L1) =
          (1 / 16 : ℝ) * ((y : ℝ) / L1) := by ring
      have hnonneg : (0 : ℝ) ≤ (y : ℝ) / L1 := by positivity
      linarith
    exact_mod_cast hreal
  exact exists_composite_interval_of_card_le (by have := P.hy1200; omega : 3 ≤ y) hz_le_d a_small hR_le

private lemma rankin_gap_of_interval {N : ℕ} (P : RankinY N) {x : ℕ}
    (hx_ge : primorial P.y ≤ x) (hx_lt : x < 2 * primorial P.y)
    (hcomp : ∀ m ∈ Finset.Icc 1 ⌊rankinUReal P.y⌋₊, ¬ (x + m).Prime) :
    ∃ n : ℕ, N < n ∧
      ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) >
        (1 / 1000000 : ℝ) * log (log n) * log (log (log (log n))) /
          (log (log (log n))) ^ 2 * log n := by
  let y := P.y
  let L1 := rankinL1 y
  let L2 := rankinL2 y
  let L3 := rankinL3 y
  let U_real := rankinUReal y
  let U : ℕ := ⌊U_real⌋₊
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by have := P.hy1200; omega : 0 < y)
  have hy1200' : (1200 : ℝ) ≤ (y : ℝ) := by exact_mod_cast P.hy1200
  have hL1_100 : (100 : ℝ) ≤ L1 := (le_max_right _ _).trans ((le_max_right _ _).trans P.hL1_ge)
  have hL1_pos : 0 < L1 := by linarith
  have hL2_pos : 0 < L2 := by linarith [P.hL2_ge]
  have hL3_pos : 0 < L3 := by linarith [P.hL3_ge]
  have hU_real_ge_2y : 2 * (y : ℝ) ≤ U_real := rankinUReal_ge_two_mul_y P
  have hU_ge_half : U_real / 2 ≤ (U : ℝ) := by
    have h1 : U_real - 1 < (U : ℝ) := Nat.sub_one_lt_floor U_real
    linarith
  have hx_ge2 : 2 ≤ x := by
    have hlt : P.y < primorial P.y := lt_primorial_self (by have := P.hy1200; omega)
    have := P.hy1200
    omega
  obtain ⟨hn1, hnth_le_x, hgap⟩ := prime_gap_of_composite_interval hx_ge2 hcomp
  let n : ℕ := Nat.primeCounting x - 1
  have hprim_ge_exp : Real.exp ((y : ℝ) / 2) ≤ (primorial y : ℝ) := by
    have htheta : Real.log (primorial y : ℝ) = Chebyshev.theta (y : ℝ) := by
      have h1 := Chebyshev.theta_eq_log_primorial (y : ℝ)
      rw [Nat.floor_natCast] at h1
      exact h1.symm
    have htheta_ge : (y : ℝ) / 2 ≤ Chebyshev.theta (y : ℝ) := by
      have hge := Chebyshev.theta_ge y
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hmul : (y : ℝ) * (0.69 : ℝ) ≤ (y : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le hy_pos.le
      linarith [P.hlog_y1, P.hsqrt_y]
    have hprim_pos : (0 : ℝ) < (primorial y : ℝ) := by exact_mod_cast primorial_pos y
    rw [← Real.exp_log hprim_pos, htheta]
    exact Real.exp_le_exp.mpr htheta_ge
  have hx_ge_exp : Real.exp ((y : ℝ) / 2) ≤ (x : ℝ) :=
    hprim_ge_exp.trans (by exact_mod_cast hx_ge)
  have hx_le_exp : (x : ℝ) ≤ Real.exp (2 * (y : ℝ)) := by
    have hx_le_4 : (x : ℝ) ≤ 2 * (4 : ℝ) ^ y := by
      have h1 : x ≤ 2 * 4 ^ y := (hx_lt.le).trans (Nat.mul_le_mul_left 2 (primorial_le_four_pow y))
      exact_mod_cast h1
    have hlog_4 : Real.log (2 * (4 : ℝ) ^ y) ≤ 2 * (y : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h2 := Real.log_two_lt_d9
      have h4 := log_four_lt
      have hmul : (y : ℝ) * Real.log 4 ≤ (y : ℝ) * 1.4 :=
        mul_le_mul_of_nonneg_left h4.le hy_pos.le
      linarith
    calc (x : ℝ) ≤ 2 * (4 : ℝ) ^ y := hx_le_4
      _ = Real.exp (Real.log (2 * (4 : ℝ) ^ y)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (2 * (y : ℝ)) := Real.exp_le_exp.mpr hlog_4
  have hn_le_exp : (n : ℝ) ≤ Real.exp (2 * (y : ℝ)) := by
    have h1 : n ≤ x := by
      have h2 := Nat.add_two_le_nth_prime n
      have h3 : Nat.nth Nat.Prime n ≤ x := hnth_le_x
      omega
    exact (by exact_mod_cast h1 : (n : ℝ) ≤ (x : ℝ)).trans hx_le_exp
  have hn_ge_exp : Real.exp ((y : ℝ) / 3) ≤ (n : ℝ) := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hlogx_le : Real.log (x : ℝ) ≤ 2 * (y : ℝ) := by
      rw [← Real.log_exp (2 * (y : ℝ))]
      exact Real.log_le_log hx_pos hx_le_exp
    have hlogx1_le : Real.log ((x : ℝ) + 1) ≤ 0.1 * (x : ℝ) := by
      have hx1 : (x : ℝ) + 1 ≤ 2 * (x : ℝ) := by
        have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge2
        linarith
      have h1 : Real.log ((x : ℝ) + 1) ≤ Real.log 2 + Real.log (x : ℝ) := by
        calc Real.log ((x : ℝ) + 1) ≤ Real.log (2 * (x : ℝ)) := Real.log_le_log (by positivity) hx1
          _ = Real.log 2 + Real.log (x : ℝ) := Real.log_mul (by norm_num) hx_pos.ne'
      have hexp_ge : 50 * ((y : ℝ) / 2) ≤ Real.exp ((y : ℝ) / 2) :=
        mul_le_exp_of_ge (by norm_num) (by linarith)
      have h2 := Real.log_two_lt_d9
      linarith
    have hpi_x : (x : ℝ) / (4 * (y : ℝ)) ≤ (Nat.primeCounting x : ℝ) := by
      have hge := Chebyshev.pi_ge x
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hmul : (x : ℝ) * (0.69 : ℝ) ≤ (x : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le hx_pos.le
      have hnum : (x : ℝ) / 2 ≤ (x : ℝ) * Real.log 2 - Real.log ((x : ℝ) + 1) := by linarith
      have hnum_nonneg : 0 ≤ (x : ℝ) * Real.log 2 - Real.log ((x : ℝ) + 1) := by linarith
      calc (x : ℝ) / (4 * (y : ℝ))
          = ((x : ℝ) / 2) / (2 * (y : ℝ)) := by ring
        _ ≤ ((x : ℝ) * Real.log 2 - Real.log ((x : ℝ) + 1)) / Real.log (x : ℝ) := by gcongr
        _ ≤ (Nat.primeCounting x : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hge
    have hexp6 : 8 * (y : ℝ) ≤ Real.exp ((y : ℝ) / 6) := by
      have h1 := mul_le_exp_of_ge (C := 48) (t := (y : ℝ) / 6) (by norm_num) (by linarith)
      linarith
    have hdiv_ge : 2 * Real.exp ((y : ℝ) / 3) ≤ Real.exp ((y : ℝ) / 2) / (4 * (y : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hadd : Real.exp ((y : ℝ) / 2) = Real.exp ((y : ℝ) / 3) * Real.exp ((y : ℝ) / 6) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hadd]
      calc 2 * Real.exp ((y : ℝ) / 3) * (4 * (y : ℝ))
          = Real.exp ((y : ℝ) / 3) * (8 * (y : ℝ)) := by ring
        _ ≤ Real.exp ((y : ℝ) / 3) * Real.exp ((y : ℝ) / 6) :=
            mul_le_mul_of_nonneg_left hexp6 (Real.exp_pos _).le
    have hexp3_ge1 : 1 ≤ Real.exp ((y : ℝ) / 3) := Real.one_le_exp (by positivity)
    have hn_eq : (n : ℝ) + 1 = (Nat.primeCounting x : ℝ) := by exact_mod_cast hn1
    have hstep : Real.exp ((y : ℝ) / 2) / (4 * (y : ℝ)) ≤ (x : ℝ) / (4 * (y : ℝ)) := by gcongr
    linarith
  have hN_lt_n : N < n := by
    have : (N : ℝ) < (n : ℝ) := by linarith [P.hyN]
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn_ge_exp
  have hlogn_ge : (y : ℝ) / 3 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp ((y : ℝ) / 3)]
    exact Real.log_le_log (Real.exp_pos _) hn_ge_exp
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * (y : ℝ) := by
    rw [← Real.log_exp (2 * (y : ℝ))]
    exact Real.log_le_log hn_pos hn_le_exp
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog3_lt2 : Real.log 3 < 2 := by
    have h3 : (3 : ℝ) < Real.exp 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 :=
        mul_lt_mul he he.le (by norm_num) (by linarith)
      rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at h2
      linarith
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (by norm_num) h3
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hL1_def : Real.log (y : ℝ) = L1 := rfl
  have hL2_def : Real.log L1 = L2 := rfl
  have hL3_def : Real.log L2 = L3 := rfl
  have hL1n_ge : (1 / 2 : ℝ) * L1 ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log ((y : ℝ) / 3) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by positivity) hlogn_ge
    rw [Real.log_div hy_pos.ne' (by norm_num), hL1_def] at h1
    linarith
  have hL1n_le : Real.log (Real.log (n : ℝ)) ≤ 2 * L1 := by
    have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log (2 * (y : ℝ)) :=
      Real.log_le_log hlogn_pos hlogn_le
    rw [Real.log_mul (by norm_num) hy_pos.ne', hL1_def] at h1
    linarith
  have hL1n_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hL2n_ge : (1 / 2 : ℝ) * L2 ≤ Real.log (Real.log (Real.log (n : ℝ))) := by
    have h1 : Real.log ((1 / 2 : ℝ) * L1) ≤ Real.log (Real.log (Real.log (n : ℝ))) :=
      Real.log_le_log (by positivity) hL1n_ge
    rw [Real.log_mul (by norm_num) hL1_pos.ne', one_div, Real.log_inv, hL2_def] at h1
    linarith [P.hL2_ge]
  have hL2n_le : Real.log (Real.log (Real.log (n : ℝ))) ≤ 2 * L2 := by
    have h1 : Real.log (Real.log (Real.log (n : ℝ))) ≤ Real.log (2 * L1) :=
      Real.log_le_log hL1n_pos hL1n_le
    rw [Real.log_mul (by norm_num) hL1_pos.ne', hL2_def] at h1
    linarith [P.hL2_ge]
  have hL2n_pos : 0 < Real.log (Real.log (Real.log (n : ℝ))) := by linarith
  have hL3n_le : Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤ 2 * L3 := by
    have h1 : Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤ Real.log (2 * L2) :=
      Real.log_le_log hL2n_pos hL2n_le
    rw [Real.log_mul (by norm_num) hL2_pos.ne', hL3_def] at h1
    linarith [P.hL3_ge]
  have hL3n_nonneg : 0 ≤ Real.log (Real.log (Real.log (Real.log (n : ℝ)))) :=
    Real.log_nonneg (by linarith [P.hL2_ge])
  refine ⟨n, hN_lt_n, ?_⟩
  have hle_nth : n.nth Nat.Prime ≤ (n + 1).nth Nat.Prime :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ n)
  have hgap_real : (U : ℝ) < ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) := by
    rw [← Nat.cast_sub hle_nth]
    exact_mod_cast hgap
  have hbound :
      (1 / 1000000 : ℝ) * Real.log (Real.log (n : ℝ)) *
          Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
          (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2 * Real.log (n : ℝ) ≤
        U_real / 2 := by
    have hfrac :
        Real.log (Real.log (n : ℝ)) * Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2 * Real.log (n : ℝ) ≤
          (2 * L1) * (2 * L3) / ((1 / 2 : ℝ) * L2) ^ 2 * (2 * (y : ℝ)) := by
      gcongr
    have hsimp :
        (2 * L1) * (2 * L3) / ((1 / 2 : ℝ) * L2) ^ 2 * (2 * (y : ℝ)) =
          32 * (y : ℝ) * L1 * L3 / L2 ^ 2 := by
      field_simp [hL2_pos.ne']; ring
    have hLHS :
        (1 / 1000000 : ℝ) * Real.log (Real.log (n : ℝ)) *
            Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2 * Real.log (n : ℝ) =
          (1 / 1000000 : ℝ) * (Real.log (Real.log (n : ℝ)) *
            Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2 * Real.log (n : ℝ)) := by
      ring
    rw [hLHS]
    calc (1 / 1000000 : ℝ) * (Real.log (Real.log (n : ℝ)) *
            Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
            (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2 * Real.log (n : ℝ))
        ≤ (1 / 1000000 : ℝ) * (32 * (y : ℝ) * L1 * L3 / L2 ^ 2) := by
          rw [← hsimp]; gcongr
      _ ≤ U_real / 2 := by
          simp only [U_real]
          have hpos : 0 ≤ (y : ℝ) * L1 * L3 / L2 ^ 2 := by positivity
          have h1 : (1 / 1000000 : ℝ) * (32 * (y : ℝ) * L1 * L3 / L2 ^ 2) =
              (32 / 1000000 : ℝ) * ((y : ℝ) * L1 * L3 / L2 ^ 2) := by ring
          have h2 : (1 / 4000 : ℝ) * (y : ℝ) * L1 * L3 / L2 ^ 2 / 2 =
              (1 / 8000 : ℝ) * ((y : ℝ) * L1 * L3 / L2 ^ 2) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right (by norm_num) hpos
  linarith

/-- Rankin's (1938) theorem on large prime gaps: there exists an absolute constant `C > 0`
such that infinitely many `n` satisfy
`p_{n+1} - p_n > C * log(n) * log(log(n)) * log(log(log(log(n)))) / (log(log(log(n))))^2`. -/
theorem erdos_4.variants.rankin :
    ∃ C > 0, Erdos4For C := by
  refine ⟨1 / 1000000, by norm_num, ?_⟩
  rw [Erdos4For, Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨P⟩ := exists_rankinY N
  obtain ⟨x, hx_ge, hx_lt, hcomp⟩ := rankin_composite_interval P
  obtain ⟨n, hN, hgap⟩ := rankin_gap_of_interval P hx_ge hx_lt hcomp
  exact ⟨n, hgap, hN⟩

end Erdos4
