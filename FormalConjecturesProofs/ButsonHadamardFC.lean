module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

set_option autoImplicit false

namespace ButsonHadamardMatrix

def IsButsonHadamard {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 < k ∧ (∀ i j, M i j ^ k = 1) ∧ M * M.conjTranspose = (n : ℂ) • 1

theorem butson_prime_divisibility {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hex : ∃ M, IsButsonHadamard (n := n) p M) :
    p ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨M, -, hpow, horth⟩ := hex
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  have hr01 : r0 ≠ r1 := by simp [r0, r1]
  have hsum0 : ∑ j : Fin n, M r0 j * star (M r1 j) = 0 := by
    have h := congr_arg (fun A : Matrix (Fin n) (Fin n) ℂ => A r0 r1) horth
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, hr01] using h
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hex_exp : ∀ j : Fin n, ∃ r : Fin p, M r0 j * star (M r1 j) = ζ ^ (r : ℕ) := by
    intro j
    have h1 : (M r0 j * star (M r1 j)) ^ p = 1 := by
      rw [mul_pow, ← star_pow, hpow r0 j, hpow r1 j, star_one, mul_one]
    obtain ⟨i, hi, hEq⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨⟨i, hi⟩, hEq.symm⟩
  choose e he using hex_exp
  let c : Fin p → ℕ := fun r => (Finset.univ.filter (fun j : Fin n => e j = r)).card
  have hcard : ∑ r : Fin p, c r = n := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := e) (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin p)))
      (fun j _ => Finset.mem_univ (e j))
    simpa [c] using h.symm
  have hsum_c : ∑ r : Fin p, (c r : ℂ) * ζ ^ (r : ℕ) = 0 := by
    calc
      ∑ r : Fin p, (c r : ℂ) * ζ ^ (r : ℕ)
          = ∑ r : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin n => e j = r), ζ ^ (e j : ℕ) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin n => e j = r),
                ζ ^ (e j : ℕ) = ζ ^ (r : ℕ) := by
              intro j hj
              rw [(Finset.mem_filter.mp hj).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j : Fin n, ζ ^ (e j : ℕ) :=
            Finset.sum_fiberwise_of_maps_to
              (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin p)))
              (g := e) (fun j _ => Finset.mem_univ (e j)) (fun j => ζ ^ (e j : ℕ))
      _ = ∑ j : Fin n, M r0 j * star (M r1 j) :=
            Finset.sum_congr rfl fun j _ => (he j).symm
      _ = 0 := hsum0
  let P : Polynomial ℚ := ∑ r : Fin p, Polynomial.C (c r : ℚ) * Polynomial.X ^ (r : ℕ)
  have hP0 : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      eq_ratCast, Rat.cast_natCast]
    exact hsum_c
  have hdvd : Polynomial.cyclotomic p ℚ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hp.pos]
    exact minpoly.dvd ℚ ζ hP0
  obtain ⟨Q, hPQ⟩ := hdvd
  have hP_coeff : ∀ m : ℕ, P.coeff m = ∑ r : Fin p, if m = (r : ℕ) then (c r : ℚ) else 0 := by
    intro m
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hP_deg : P.natDegree ≤ p - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hP_coeff m]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : m ≠ (r : ℕ) := by omega
    simp [hne]
  have hQ_deg : Q.natDegree = 0 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hmul : P.natDegree = (Polynomial.cyclotomic p ℚ).natDegree + Q.natDegree := by
        rw [hPQ, Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero p ℚ) hQ0]
      have hcyc_deg : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
        rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
      omega
  obtain ⟨q, hQ_eq⟩ : ∃ q : ℚ, Q = Polynomial.C q :=
    ⟨Q.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hQ_deg⟩
  have hP_eq : P = Polynomial.C q * ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
    rw [hPQ, Polynomial.cyclotomic_prime ℚ p, hQ_eq, mul_comm]
  have hc_const : ∀ r : Fin p, (c r : ℚ) = q := by
    intro r
    have h1 : P.coeff (r : ℕ) = (c r : ℚ) := by
      rw [hP_coeff (r : ℕ)]
      have hite : ∀ s : Fin p, (if (r : ℕ) = (s : ℕ) then (c s : ℚ) else 0) =
          if s = r then (c s : ℚ) else 0 := by
        intro s
        by_cases hsr : s = r
        · simp [hsr]
        · have hne : (r : ℕ) ≠ (s : ℕ) := fun h => hsr (Fin.ext h.symm)
          simp [hsr, hne]
      simp [hite]
    have h2 : P.coeff (r : ℕ) = q := by
      rw [hP_eq, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp [Polynomial.coeff_X_pow, r.isLt]
    exact h1.symm.trans h2
  have hc_eq : ∀ r : Fin p, c r = c ⟨0, hp.pos⟩ := by
    intro r
    exact Nat.cast_injective (R := ℚ) ((hc_const r).trans (hc_const ⟨0, hp.pos⟩).symm)
  refine ⟨c ⟨0, hp.pos⟩, ?_⟩
  calc
    n = ∑ r : Fin p, c r := hcard.symm
    _ = ∑ _r : Fin p, c ⟨0, hp.pos⟩ := Finset.sum_congr rfl fun r _ => hc_eq r
    _ = p * c ⟨0, hp.pos⟩ := by simp

end ButsonHadamardMatrix

