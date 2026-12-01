module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

@[expose] public section

namespace Erdos368

open Filter

def F (n : ℕ) : ℕ := (n * (n + 1)).maxPrimeFac

private lemma maxPrimeFac_le_of_forall_prime_dvd {m B : ℕ} (hm : 1 < m)
    (h : ∀ p, p.Prime → p ∣ m → p ≤ B) : m.maxPrimeFac ≤ B :=
  h _ (Nat.prime_maxPrimeFac_of_one_lt hm) Nat.maxPrimeFac_dvd

private lemma exists_totient_div_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ (M.totient : ℝ) / M < ε := by
  let C : ℝ := -Real.log ε + 1
  let f : ℕ → ℝ := Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n)
  have hex : ∃ N : ℕ, C < ∑ n ∈ Finset.range N, f n := by
    by_contra! h
    exact not_summable_one_div_on_primes
      (summable_of_sum_range_le (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n) h)
  obtain ⟨N, hN⟩ := hex
  let M : ℕ := N.factorial
  have hMpos : 0 < M := Nat.factorial_pos N
  have hMposR : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have htotQ : (M.totient : ℚ) = (M : ℚ) * ∏ p ∈ M.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors M
  have htotR : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (Rat.cast : ℚ → ℝ) htotQ
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using h
  have hdiv : (M.totient : ℝ) / M = ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [htotR, mul_div_cancel_left₀ _ hMposR.ne']
  have hprod_le : ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) ≤
      Real.exp (- ∑ p ∈ M.primeFactors, (p : ℝ)⁻¹) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
    · have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
      linarith
  have hsum_eq : ∑ n ∈ Finset.range N, f n =
      ∑ p ∈ (Finset.range N).filter Nat.Prime, (p : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [f, Set.indicator_apply]
  have hsub : (Finset.range N).filter Nat.Prime ⊆ M.primeFactors := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact Nat.mem_primeFactors.mpr ⟨hp.2, Nat.dvd_factorial hp.2.pos hp.1.le, hMpos.ne'⟩
  have hsum_le : ∑ p ∈ (Finset.range N).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      ∑ p ∈ M.primeFactors, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  refine ⟨M, hMpos, ?_⟩
  rw [hdiv]
  calc ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)
      ≤ Real.exp (- ∑ p ∈ M.primeFactors, (p : ℝ)⁻¹) := hprod_le
    _ < Real.exp (-C) := by
        apply Real.exp_lt_exp.mpr
        linarith
    _ < ε := by
        have hlt : -C < Real.log ε := by linarith
        calc Real.exp (-C) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr hlt
          _ = ε := Real.exp_log hε

private lemma F_pow_sub_one_le {M x : ℕ} (hM : 0 < M) (hx : 2 ≤ x) :
    F (x ^ M - 1) ≤ (x + 1) ^ M.totient := by
  have hxpow : 2 ≤ x ^ M := by
    calc 2 ≤ x := hx
      _ = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ M := Nat.pow_le_pow_right (by omega) hM
  have hn_pos : 1 ≤ x ^ M - 1 := by omega
  have hnp1 : x ^ M - 1 + 1 = x ^ M := Nat.sub_add_cancel (by omega)
  have hprod_gt : 1 < (x ^ M - 1) * (x ^ M - 1 + 1) := by
    rw [hnp1]
    calc 1 < 2 := by omega
      _ = 1 * 2 := by norm_num
      _ ≤ (x ^ M - 1) * x ^ M := Nat.mul_le_mul hn_pos hxpow
  apply maxPrimeFac_le_of_forall_prime_dvd hprod_gt
  intro p hp hdvd
  rw [hnp1] at hdvd
  rcases hp.dvd_mul.mp hdvd with hdvd1 | hdvd2
  · have hdvdZ : (p : ℤ) ∣ (x : ℤ) ^ M - 1 := by
      have hcast : ((x ^ M - 1 : ℕ) : ℤ) = (x : ℤ) ^ M - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ x ^ M), Nat.cast_pow, Nat.cast_one]
      rw [← hcast]
      exact Int.natCast_dvd_natCast.mpr hdvd1
    have hpoly : ∏ d ∈ M.divisors, (Polynomial.cyclotomic d ℤ).eval (x : ℤ) = (x : ℤ) ^ M - 1 := by
      have h := congrArg (Polynomial.eval (x : ℤ))
        (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hM ℤ)
      simpa [Polynomial.eval_prod] using h
    rw [← hpoly] at hdvdZ
    obtain ⟨d, hd, hpd⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff _).mp hdvdZ
    have hposZ : 0 < (Polynomial.cyclotomic d ℤ).eval (x : ℤ) :=
      Polynomial.cyclotomic_pos' d (by exact_mod_cast (by omega : 1 < x))
    have hp_dvd_abs : p ∣ ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs :=
      Int.natCast_dvd.mp hpd
    have habs_pos : 0 < ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs :=
      Int.natAbs_pos.mpr hposZ.ne'
    have hp_le_abs : p ≤ ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs :=
      Nat.le_of_dvd habs_pos hp_dvd_abs
    have habs_le : ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs ≤ (x + 1) ^ d.totient := by
      have hR : (((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs : ℝ) ≤
          (((x + 1) ^ d.totient : ℕ) : ℝ) := by
        have hcast1 : (((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs : ℝ) =
            Int.cast ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)) := by
          rw [Nat.cast_natAbs, abs_of_pos hposZ]
        rw [hcast1]
        have hcast2 : (Int.cast ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)) : ℝ) =
            (Polynomial.cyclotomic d ℝ).eval (x : ℝ) := by
          simpa using (Polynomial.cyclotomic.eval_apply (x : ℤ) d (algebraMap ℤ ℝ)).symm
        rw [hcast2]
        simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
          Polynomial.cyclotomic_eval_le_add_one_pow_totient (by exact_mod_cast (by omega : 1 < x)) d
      exact_mod_cast hR
    have htot_le : d.totient ≤ M.totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr hM) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    exact hp_le_abs.trans (habs_le.trans (Nat.pow_le_pow_right (by omega) htot_le))
  · have hpx : p ∣ x := hp.dvd_of_dvd_pow hdvd2
    have hle : p ≤ x := Nat.le_of_dvd (by omega) hpx
    have htot1 : 1 ≤ M.totient := Nat.totient_pos.mpr hM
    calc p ≤ x := hle
      _ ≤ x + 1 := Nat.le_succ x
      _ = (x + 1) ^ 1 := (pow_one _).symm
      _ ≤ (x + 1) ^ M.totient := Nat.pow_le_pow_right (by omega) htot1

theorem erdos_368.variants.subpower :
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, (F n : ℝ) ≤ (n : ℝ) ^ δ := by
  intro δ hδ
  obtain ⟨M, hMpos, hMlt⟩ := exists_totient_div_lt hδ
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hα : 0 < δ * M - M.totient := by
    have h1 : (M.totient : ℝ) < δ * M := (div_lt_iff₀ hMR).mp hMlt
    linarith
  set α : ℝ := δ * M - M.totient
  set K : ℝ := (2 : ℝ) ^ M.totient * (2 : ℝ) ^ δ
  have hKpos : 0 < K := by positivity
  rw [Filter.frequently_atTop]
  intro N
  let x : ℕ := max (max 2 (N + 1)) ⌈K ^ (1 / α)⌉₊
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hxN : N + 1 ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hxK : K ^ (1 / α) ≤ (x : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hxpos : (0 : ℝ) < x := by positivity
  refine ⟨x ^ M - 1, ?_, ?_⟩
  · have hxpow : x ≤ x ^ M := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ M := Nat.pow_le_pow_right (by omega) hMpos
    omega
  · have hF : (F (x ^ M - 1) : ℝ) ≤ ((x : ℝ) + 1) ^ M.totient := by
      exact_mod_cast F_pow_sub_one_le hMpos hx2
    have hK_le : K ≤ (x : ℝ) ^ α := by
      calc K = K ^ ((1 / α) * α) := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
        _ = (K ^ (1 / α)) ^ α := Real.rpow_mul hKpos.le (1 / α) α
        _ ≤ (x : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hxK hα.le
    have hxpow_ge : (2 : ℝ) ≤ (x : ℝ) ^ M := by
      have : 2 ≤ x ^ M := by
        calc 2 ≤ x := hx2
          _ = x ^ 1 := (pow_one x).symm
          _ ≤ x ^ M := Nat.pow_le_pow_right (by omega) hMpos
      exact_mod_cast this
    have hn_ge : (x : ℝ) ^ M / 2 ≤ ((x ^ M - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ x ^ M := by
        have : 2 ≤ x ^ M := by exact_mod_cast hxpow_ge
        omega
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
      linarith
    have hstep1 : ((x : ℝ) + 1) ^ M.totient ≤ (2 : ℝ) ^ M.totient * (x : ℝ) ^ (M.totient : ℝ) := by
      rw [Real.rpow_natCast, ← mul_pow]
      gcongr
      have : (2 : ℝ) ≤ x := by exact_mod_cast hx2
      linarith
    have hstep2 : (2 : ℝ) ^ M.totient * (x : ℝ) ^ (M.totient : ℝ) ≤
        (x : ℝ) ^ (δ * M) / (2 : ℝ) ^ δ := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ δ)]
      calc (2 : ℝ) ^ M.totient * (x : ℝ) ^ (M.totient : ℝ) * (2 : ℝ) ^ δ
          = K * (x : ℝ) ^ (M.totient : ℝ) := by ring
        _ ≤ (x : ℝ) ^ α * (x : ℝ) ^ (M.totient : ℝ) := by gcongr
        _ = (x : ℝ) ^ (α + M.totient) := (Real.rpow_add hxpos α M.totient).symm
        _ = (x : ℝ) ^ (δ * M) := by congr 1; ring
    have hstep3 : (x : ℝ) ^ (δ * M) / (2 : ℝ) ^ δ ≤ ((x ^ M - 1 : ℕ) : ℝ) ^ δ := by
      calc (x : ℝ) ^ (δ * M) / (2 : ℝ) ^ δ
          = ((x : ℝ) ^ M) ^ δ / (2 : ℝ) ^ δ := by
              rw [mul_comm, Real.rpow_mul hxpos.le, Real.rpow_natCast]
        _ = ((x : ℝ) ^ M / 2) ^ δ := (Real.div_rpow (by positivity) (by positivity) δ).symm
        _ ≤ ((x ^ M - 1 : ℕ) : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hn_ge hδ.le
    exact hF.trans (hstep1.trans (hstep2.trans hstep3))

end Erdos368
