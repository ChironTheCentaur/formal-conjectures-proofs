module

public import Mathlib

@[expose] public section

open Filter ENNReal

namespace Erdos455

/-!
# Erdős Problem 455 (Richter 1976)

We give a self-contained elementary proof that any strictly increasing convex sequence of primes
`q : ℕ → ℕ` (meaning `q (n + 2) - q (n + 1) ≥ q (n + 1) - q n` for all `n`) satisfies
`liminf (fun n : ℕ => (q n : ℝ≥0∞) / n ^ 2) atTop > 0.352`.

In fact, by bounding the run lengths of constant consecutive differences `d n = q (n + 1) - q n`
using arithmetic progressions of primes modulo small primes (`3, 5, 7`) and a Bertrand-primorial
dyadic tail bound for multiples of `210`, we prove `168 * n ≤ 193 * d n + 2464`, whence
`liminf (fun n : ℕ => (q n : ℝ≥0∞) / n ^ 2) atTop ≥ 43 / 100 > 0.352`.
-/

section ElementaryBounds

private lemma card_filter_dvd_Icc (M a : ℕ) (ha : 0 < a) :
    ((Finset.Icc 1 M).filter (a ∣ ·)).card = M / a := by
  have hbij :
      (Finset.Icc 1 (M / a)).card = ((Finset.Icc 1 M).filter (a ∣ ·)).card := by
    refine Finset.card_bij (fun k _ => k * a) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_left a k⟩
      · exact Nat.mul_pos (by omega) ha
      · exact (Nat.mul_le_mul_right a hk.2).trans (Nat.div_mul_le_self M a)
    · intro k₁ _ k₂ _ h
      exact Nat.eq_of_mul_eq_mul_right ha h
    · intro D hD
      simp only [Finset.mem_filter, Finset.mem_Icc] at hD
      refine ⟨D / a, ?_, Nat.div_mul_cancel hD.2⟩
      simp only [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hD.1.2⟩
      exact Nat.pos_of_ne_zero fun hdiv0 => by
        have hD0 := Nat.div_mul_cancel hD.2
        rw [hdiv0, zero_mul] at hD0
        omega
  rw [← hbij, Nat.card_Icc]
  exact Nat.add_sub_cancel (M / a) 1

private lemma card_filter_dvd_and_not_dvd (M a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    ((Finset.Icc 1 M).filter (fun D => a ∣ D ∧ ¬ b ∣ D)).card = M / a - M / (a * b) := by
  have hset :
      (Finset.Icc 1 M).filter (fun D => a ∣ D ∧ ¬ b ∣ D) =
        (Finset.Icc 1 M).filter (a ∣ ·) \ (Finset.Icc 1 M).filter ((a * b) ∣ ·) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hD, haD, hnbD⟩
      refine ⟨⟨hD, haD⟩, fun ⟨_, habD⟩ => hnbD (dvd_of_mul_left_dvd habD)⟩
    · rintro ⟨⟨hD, haD⟩, hnab⟩
      refine ⟨hD, haD, fun hbD => hnab ⟨hD, hcop.mul_dvd_of_dvd_of_dvd haD hbD⟩⟩
  have hsub :
      (Finset.Icc 1 M).filter ((a * b) ∣ ·) ⊆ (Finset.Icc 1 M).filter (a ∣ ·) := by
    intro D hD
    simp only [Finset.mem_filter] at hD ⊢
    exact ⟨hD.1, dvd_of_mul_right_dvd hD.2⟩
  rw [hset]
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_filter_dvd_Icc M a ha, card_filter_dvd_Icc M (a * b) (Nat.mul_pos ha hb)] at hsdiff
  omega

private lemma exists_prime_not_dvd_lt (D : ℕ) (hD : 3 ≤ D) :
    ∃ p, p.Prime ∧ ¬ p ∣ D ∧ p < D := by
  refine ⟨Nat.minFac (D - 1), Nat.minFac_prime (by omega), ?_, ?_⟩
  · intro hdvdD
    have hdvd1 : Nat.minFac (D - 1) ∣ D - 1 := Nat.minFac_dvd (D - 1)
    have hEq : D = (D - 1) + 1 := by omega
    rw [hEq] at hdvdD
    have h1 : Nat.minFac (D - 1) ∣ 1 := (Nat.dvd_add_right hdvd1).mp hdvdD
    exact (Nat.minFac_prime (by omega)).not_dvd_one h1
  · have hle : Nat.minFac (D - 1) ≤ D - 1 := Nat.le_of_dvd (by omega) (Nat.minFac_dvd (D - 1))
    omega

private lemma exists_prime_not_dvd (D : ℕ) (hD : 0 < D) :
    ∃ p, p.Prime ∧ ¬ p ∣ D := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (D + 1)
  refine ⟨p, hp, fun hdvd => ?_⟩
  have hle : p ≤ D := Nat.le_of_dvd hD hdvd
  omega

private noncomputable def leastNonDvdPrime (D : ℕ) : ℕ :=
  if h : 0 < D then Nat.find (exists_prime_not_dvd D h) else 2

private lemma leastNonDvdPrime_prime {D : ℕ} (hD : 0 < D) :
    (leastNonDvdPrime D).Prime := by
  simp only [leastNonDvdPrime, hD, ↓reduceDIte]
  exact (Nat.find_spec (exists_prime_not_dvd D hD)).1

private lemma leastNonDvdPrime_not_dvd {D : ℕ} (hD : 0 < D) :
    ¬ leastNonDvdPrime D ∣ D := by
  simp only [leastNonDvdPrime, hD, ↓reduceDIte]
  exact (Nat.find_spec (exists_prime_not_dvd D hD)).2

private lemma dvd_of_prime_lt_leastNonDvdPrime {D r : ℕ} (hD : 0 < D) (hr : r.Prime)
    (hlt : r < leastNonDvdPrime D) : r ∣ D := by
  simp only [leastNonDvdPrime, hD, ↓reduceDIte] at hlt
  by_contra hndvd
  exact Nat.find_min (exists_prime_not_dvd D hD) hlt ⟨hr, hndvd⟩

private lemma leastNonDvdPrime_lt {D : ℕ} (hD : 3 ≤ D) :
    leastNonDvdPrime D < D := by
  have hpos : 0 < D := by omega
  obtain ⟨p, hp, hndvd, hlt⟩ := exists_prime_not_dvd_lt D hD
  simp only [leastNonDvdPrime, hpos, ↓reduceDIte]
  exact lt_of_le_of_lt (Nat.find_min' (exists_prime_not_dvd D hpos) ⟨hp, hndvd⟩) hlt

private noncomputable def bertrandPrime (j : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (2 ^ j) (by positivity))

private lemma bertrandPrime_spec (j : ℕ) :
    (bertrandPrime j).Prime ∧ 2 ^ j < bertrandPrime j ∧ bertrandPrime j ≤ 2 ^ (j + 1) := by
  have h := Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (2 ^ j) (by positivity))
  refine ⟨h.1, h.2.1, ?_⟩
  have hpow : 2 * 2 ^ j = 2 ^ (j + 1) := by ring
  rw [← hpow]
  exact h.2.2

private lemma bertrandPrime_strictMono : StrictMono bertrandPrime := by
  intro i j hij
  have h1 : bertrandPrime i ≤ 2 ^ (i + 1) := (bertrandPrime_spec i).2.2
  have h2 : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij
  have h3 : 2 ^ j < bertrandPrime j := (bertrandPrime_spec j).2.1
  omega

private noncomputable def bertrandProd (m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range m, bertrandPrime j

private lemma bertrandProd_dvd {D m : ℕ} (hD : 0 < D) (h : 2 ^ m < leastNonDvdPrime D) :
    bertrandProd m ∣ D := by
  suffices ∀ k ≤ m, bertrandProd k ∣ D from this m le_rfl
  intro k hk
  induction k with
  | zero => simp [bertrandProd]
  | succ k ih =>
    rw [bertrandProd, Finset.prod_range_succ]
    have hkdvd : bertrandProd k ∣ D := ih (by omega)
    have hprime_dvd : bertrandPrime k ∣ D := by
      refine dvd_of_prime_lt_leastNonDvdPrime hD (bertrandPrime_spec k).1 ?_
      have h1 : bertrandPrime k ≤ 2 ^ (k + 1) := (bertrandPrime_spec k).2.2
      have h2 : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hk
      omega
    have hcop : Nat.Coprime (bertrandProd k) (bertrandPrime k) := by
      unfold bertrandProd
      refine Nat.Coprime.prod_left fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact (Nat.coprime_primes (bertrandPrime_spec j).1 (bertrandPrime_spec k).1).mpr
        (ne_of_lt (bertrandPrime_strictMono hj))
    exact hcop.mul_dvd_of_dvd_of_dvd hkdvd hprime_dvd

private lemma two_pow_le_bertrandProd (m : ℕ) :
    2 ^ (m * (m - 1) / 2) ≤ bertrandProd m := by
  calc
    2 ^ (m * (m - 1) / 2) = 2 ^ (∑ j ∈ Finset.range m, j) := by
      rw [Finset.sum_range_id]
    _ = ∏ j ∈ Finset.range m, 2 ^ j := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ j ∈ Finset.range m, bertrandPrime j :=
      Finset.prod_le_prod fun j _ => le_of_lt (bertrandPrime_spec j).2.1

private lemma bertrandProd_pos (m : ℕ) : 0 < bertrandProd m :=
  lt_of_lt_of_le (by positivity) (two_pow_le_bertrandProd m)

private lemma sum_half_pow_eq (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 2 : ℚ) ^ j + (1 / 2 : ℚ) ^ k * 2 = 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [show (1 / 2 : ℚ) ^ (k + 1) * 2 = (1 / 2 : ℚ) ^ k by ring]

private lemma sum_half_pow_Ico_le (M : ℕ) :
    ∑ m ∈ Finset.Ico 5 M, (1 / 2 : ℚ) ^ (m - 1) ≤ 1 / 8 := by
  by_cases hM : M ≤ 5
  · rw [Finset.Ico_eq_empty (by omega)]
    norm_num
  · push Not at hM
    have hshift :
        ∑ m ∈ Finset.Ico 5 M, (1 / 2 : ℚ) ^ (m - 1) =
          ∑ j ∈ Finset.range (M - 5), (1 / 2 : ℚ) ^ (j + 4) := by
      refine Finset.sum_bij (fun m _ => m - 5) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_Ico] at hm₁ hm₂
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨j + 5, ?_, by omega⟩
        simp only [Finset.mem_Ico]
        omega
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        congr 1
        omega
    rw [hshift]
    have hfactor :
        ∑ j ∈ Finset.range (M - 5), (1 / 2 : ℚ) ^ (j + 4) =
          (1 / 16 : ℚ) * ∑ j ∈ Finset.range (M - 5), (1 / 2 : ℚ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfactor]
    have hle2 : ∑ j ∈ Finset.range (M - 5), (1 / 2 : ℚ) ^ j ≤ 2 := by
      have hnonneg : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (M - 5) * 2 := by positivity
      linarith [sum_half_pow_eq (M - 5)]
    linarith

private lemma tail_sum_bound (M : ℕ) :
    8 * (∑ D ∈ (Finset.Icc 1 M).filter (fun D => 210 ∣ D ∧ 32 < leastNonDvdPrime D),
      leastNonDvdPrime D) ≤ M := by
  set T := (Finset.Icc 1 M).filter (fun D => 210 ∣ D ∧ 32 < leastNonDvdPrime D)
  have hpoint :
      ∀ D ∈ T,
        leastNonDvdPrime D ≤
          ∑ m ∈ Finset.Ico 5 M, if bertrandProd m ∣ D then 2 ^ (m + 1) else 0 := by
    intro D hD
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hD
    obtain ⟨⟨hD1, hDM⟩, h210, hgt32⟩ := hD
    have hD3 : 3 ≤ D := by
      have h210le : 210 ≤ D := Nat.le_of_dvd (by omega) h210
      omega
    have hp_lt_D : leastNonDvdPrime D < D := leastNonDvdPrime_lt hD3
    have hM_lt_pow : M < 2 ^ M := Nat.lt_two_pow_self
    set p := leastNonDvdPrime D
    set K := Nat.log 2 (p - 1)
    have hK_ge : 5 ≤ K := Nat.le_log_of_pow_le (by decide) (by omega)
    have hK_lt : K < M := Nat.log_lt_of_lt_pow (by omega) (by omega)
    have hpow_lt : 2 ^ K < p := by
      have hpow_le : 2 ^ K ≤ p - 1 := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
      omega
    have hp_le_pow : p ≤ 2 ^ (K + 1) := by
      have hlt_pow : p - 1 < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
      omega
    have hdvdK : bertrandProd K ∣ D := bertrandProd_dvd (by omega) hpow_lt
    calc
      p ≤ 2 ^ (K + 1) := hp_le_pow
      _ = (if bertrandProd K ∣ D then 2 ^ (K + 1) else 0) := by simp [hdvdK]
      _ ≤ ∑ m ∈ Finset.Ico 5 M, if bertrandProd m ∣ D then 2 ^ (m + 1) else 0 :=
        Finset.single_le_sum (f := fun m => if bertrandProd m ∣ D then 2 ^ (m + 1) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨hK_ge, hK_lt⟩)
  have hsum_le :
      ∑ D ∈ T, leastNonDvdPrime D ≤
        ∑ m ∈ Finset.Ico 5 M, 2 ^ (m + 1) * (M / bertrandProd m) := by
    calc
      ∑ D ∈ T, leastNonDvdPrime D
          ≤ ∑ D ∈ T, ∑ m ∈ Finset.Ico 5 M, if bertrandProd m ∣ D then 2 ^ (m + 1) else 0 :=
        Finset.sum_le_sum hpoint
      _ ≤ ∑ D ∈ Finset.Icc 1 M,
            ∑ m ∈ Finset.Ico 5 M, if bertrandProd m ∣ D then 2 ^ (m + 1) else 0 := by
        refine Finset.sum_le_sum_of_subset ?_
        exact Finset.filter_subset _ _
      _ = ∑ m ∈ Finset.Ico 5 M,
            ∑ D ∈ Finset.Icc 1 M, if bertrandProd m ∣ D then 2 ^ (m + 1) else 0 :=
        Finset.sum_comm
      _ = ∑ m ∈ Finset.Ico 5 M, 2 ^ (m + 1) * (M / bertrandProd m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          card_filter_dvd_Icc M (bertrandProd m) (bertrandProd_pos m), mul_comm]
  have hrat :
      ((∑ D ∈ T, leastNonDvdPrime D : ℕ) : ℚ) ≤ (M : ℚ) * (1 / 8 : ℚ) := by
    have h1 :
        ((∑ D ∈ T, leastNonDvdPrime D : ℕ) : ℚ) ≤
          ∑ m ∈ Finset.Ico 5 M, ((2 ^ (m + 1) * (M / bertrandProd m) : ℕ) : ℚ) := by
      exact_mod_cast hsum_le
    have h2 :
        ∑ m ∈ Finset.Ico 5 M, ((2 ^ (m + 1) * (M / bertrandProd m) : ℕ) : ℚ) ≤
          ∑ m ∈ Finset.Ico 5 M, (M : ℚ) * (1 / 2 : ℚ) ^ (m - 1) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      have hexp : 2 * m ≤ m * (m - 1) / 2 := by
        have h4 : 4 * m ≤ m * (m - 1) := by
          calc
            4 * m = m * 4 := mul_comm 4 m
            _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
        omega
      have hprod_ge : 2 ^ (m + 1) * 2 ^ (m - 1) ≤ bertrandProd m := by
        calc
          2 ^ (m + 1) * 2 ^ (m - 1) = 2 ^ ((m + 1) + (m - 1)) := (pow_add 2 _ _).symm
          _ = 2 ^ (2 * m) := by congr 1; omega
          _ ≤ 2 ^ (m * (m - 1) / 2) := Nat.pow_le_pow_right (by decide) hexp
          _ ≤ bertrandProd m := two_pow_le_bertrandProd m
      have hdiv_le : ((M / bertrandProd m : ℕ) : ℚ) ≤ (M : ℚ) / (bertrandProd m : ℚ) := by
        rw [le_div_iff₀ (by exact_mod_cast bertrandProd_pos m)]
        exact_mod_cast Nat.div_mul_le_self M (bertrandProd m)
      have hprod_ge_q :
          ((2 ^ (m + 1) : ℚ) * (2 ^ (m - 1) : ℚ)) ≤ (bertrandProd m : ℚ) := by
        exact_mod_cast hprod_ge
      have hdiv_le2 :
          (M : ℚ) / (bertrandProd m : ℚ) ≤
            (M : ℚ) / ((2 ^ (m + 1) : ℚ) * (2 ^ (m - 1) : ℚ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hprod_ge_q
      push_cast
      calc
        (2 : ℚ) ^ (m + 1) * ((M / bertrandProd m : ℕ) : ℚ)
            ≤ (2 : ℚ) ^ (m + 1) * ((M : ℚ) / ((2 ^ (m + 1) : ℚ) * (2 ^ (m - 1) : ℚ))) :=
          mul_le_mul_of_nonneg_left (hdiv_le.trans hdiv_le2) (by positivity)
        _ = (M : ℚ) * (1 / 2 : ℚ) ^ (m - 1) := by
          have hne : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
          have hne2 : (2 : ℚ) ^ (m - 1) ≠ 0 := by positivity
          rw [one_div, inv_pow]
          field_simp [hne, hne2]
    have h3 :
        ∑ m ∈ Finset.Ico 5 M, (M : ℚ) * (1 / 2 : ℚ) ^ (m - 1) ≤ (M : ℚ) * (1 / 8 : ℚ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_half_pow_Ico_le M) (Nat.cast_nonneg M)
    exact h1.trans (h2.trans h3)
  have hrat8 : ((8 * ∑ D ∈ T, leastNonDvdPrime D : ℕ) : ℚ) ≤ (M : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  exact_mod_cast hrat8

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

end ElementaryBounds

section ConvexPrimeSequence

private def diff (q : ℕ → ℕ) (n : ℕ) : ℕ :=
  q (n + 1) - q n

private lemma q_succ_eq {q : ℕ → ℕ} (hmono : StrictMono q) (n : ℕ) :
    q (n + 1) = q n + diff q n := by
  have hlt : q n < q (n + 1) := hmono (Nat.lt_succ_self n)
  unfold diff
  omega

private lemma diff_pos {q : ℕ → ℕ} (hmono : StrictMono q) (n : ℕ) :
    0 < diff q n := by
  have hlt : q n < q (n + 1) := hmono (Nat.lt_succ_self n)
  unfold diff
  omega

private lemma diff_mono {q : ℕ → ℕ}
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) :
    Monotone (diff q) :=
  monotone_nat_of_le_succ hconv

private lemma q_ge_add_two {q : ℕ → ℕ} (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime) :
    ∀ n, n + 2 ≤ q n := by
  intro n
  induction n with
  | zero => exact (hprime 0).two_le
  | succ n ih =>
    have hlt : q n < q (n + 1) := hmono (Nat.lt_succ_self n)
    omega

private lemma diff_even {q : ℕ → ℕ} (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    {n : ℕ} (hn : 1 ≤ n) : 2 ∣ diff q n := by
  have hqn : 3 ≤ q n := by have := q_ge_add_two hmono hprime n; omega
  have hqn1 : 4 ≤ q (n + 1) := by have := q_ge_add_two hmono hprime (n + 1); omega
  obtain ⟨a, ha⟩ := (hprime n).odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := (hprime (n + 1)).odd_of_ne_two (by omega)
  have hlt : q n < q (n + 1) := hmono (Nat.lt_succ_self n)
  unfold diff
  refine ⟨b - a, ?_⟩
  omega

private lemma sum_diff_le_q {q : ℕ → ℕ} (hmono : StrictMono q) (n : ℕ) :
    ∑ k ∈ Finset.range n, diff q k ≤ q n := by
  have hEq : ∀ m, q m = q 0 + ∑ k ∈ Finset.range m, diff q k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← q_succ_eq hmono]
  have hEqn := hEq n
  omega

private lemma ap_prime_bound {q : ℕ → ℕ} (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    {k L D p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ D) (hpq : p < q k)
    (hap : ∀ i ≤ L, q (k + i) = q k + i * D) : L < p - 1 := by
  by_contra hge
  push Not at hge
  have : Fact p.Prime := ⟨hp⟩
  have hD0 : (D : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff D p).mp h0)
  let x : ZMod p := -(q k : ZMod p) * (D : ZMod p)⁻¹
  have hx_lt : x.val < p := x.val_lt
  have hx_le : x.val ≤ L := by omega
  have hdvd : p ∣ q k + x.val * D := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp [x, mul_assoc, inv_mul_cancel₀ hD0]
  rw [← hap x.val hx_le] at hdvd
  have heq : p = q (k + x.val) :=
    (Nat.prime_dvd_prime_iff_eq hp (hprime (k + x.val))).mp hdvd
  have hle : q k ≤ q (k + x.val) := hmono.monotone (Nat.le_add_right k x.val)
  omega

private lemma fiber_eq_Ico_and_ap {q : ℕ → ℕ} (hmono : StrictMono q)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    {K n D : ℕ} (hne : ((Finset.Ico K n).filter (fun j => diff q j = D)).Nonempty) :
    ∃ k, K ≤ k ∧
      ∀ i ≤ ((Finset.Ico K n).filter (fun j => diff q j = D)).card,
        q (k + i) = q k + i * D := by
  set S := (Finset.Ico K n).filter (fun j => diff q j = D)
  let k := S.min' hne
  let m := S.max' hne
  have hk_mem : k ∈ S := Finset.min'_mem S hne
  have hm_mem : m ∈ S := Finset.max'_mem S hne
  have hS_eq : S = Finset.Ico k (m + 1) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le S x hx, Nat.lt_succ_of_le (Finset.le_max' S x hx)⟩
    · intro hx
      rw [Finset.mem_Ico] at hx
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hk_mem hm_mem ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : D ≤ diff q x := hk_mem.2 ▸ diff_mono hconv hx.1
      have h2 : diff q x ≤ D := hm_mem.2 ▸ diff_mono hconv (Nat.le_of_lt_succ hx.2)
      omega
  have hcard : S.card = m + 1 - k := by
    rw [hS_eq, Nat.card_Ico]
  have hk_ge : K ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk_mem).1).1
  refine ⟨k, hk_ge, ?_⟩
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < S.card := by omega
    have hmem : k + i ∈ S := by
      rw [hS_eq, Finset.mem_Ico]
      have hkm : k ≤ m := Finset.min'_le S m hm_mem
      omega
    have hdiff : diff q (k + i) = D := (Finset.mem_filter.mp hmem).2
    have hstep : q (k + (i + 1)) = q (k + i) + diff q (k + i) := by
      rw [show k + (i + 1) = (k + i) + 1 by omega]
      exact q_succ_eq hmono (k + i)
    rw [hstep, hdiff, ih (by omega)]
    ring

private lemma fiber_card_le_sub_two {q : ℕ → ℕ} (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    {K n D p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ D) (hpq : p < q K) :
    ((Finset.Ico K n).filter (fun j => diff q j = D)).card ≤ p - 2 := by
  by_cases hne : ((Finset.Ico K n).filter (fun j => diff q j = D)).Nonempty
  · obtain ⟨k, hk_ge, hap⟩ := fiber_eq_Ico_and_ap hmono hconv hne
    have hlt := ap_prime_bound hmono hprime hp hndvd
      (lt_of_lt_of_le hpq (hmono.monotone hk_ge)) hap
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma fiber_card_le_sub_one {q : ℕ → ℕ} (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    {K n D p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ D) (hpD : p < D) :
    ((Finset.Ico K n).filter (fun j => diff q j = D)).card ≤ p - 1 := by
  by_cases hne : ((Finset.Ico K n).filter (fun j => diff q j = D)).Nonempty
  · obtain ⟨k, _, hap⟩ := fiber_eq_Ico_and_ap hmono hconv hne
    set L := ((Finset.Ico K n).filter (fun j => diff q j = D)).card
    have hL_pos : 0 < L := Finset.card_pos.mpr hne
    have hq1 : p < q (k + 1) := by
      have := hap 1 (by omega)
      have hqk : 2 ≤ q k := (hprime k).two_le
      omega
    have hap1 : ∀ i ≤ L - 1, q ((k + 1) + i) = q (k + 1) + i * D := by
      intro i hi
      have h1 := hap (i + 1) (by omega)
      have h2 := hap 1 (by omega)
      rw [show (k + 1) + i = k + (i + 1) by omega, h1, h2]
      ring
    have hlt := ap_prime_bound hmono hprime hp hndvd hq1 hap1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma linear_diff_bound {q : ℕ → ℕ} (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) (n : ℕ) :
    168 * n ≤ 193 * diff q n + 2464 := by
  by_cases hn6 : n < 6
  · omega
  · push Not at hn6
    set M := diff q n
    set f : ℕ → ℕ := fun D => ((Finset.Ico 6 n).filter (fun j => diff q j = D)).card
    have hmaps : ∀ j ∈ Finset.Ico 6 n, diff q j ∈ (Finset.Icc 1 M).filter (2 ∣ ·) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨diff_pos hmono j, diff_mono hconv (by omega)⟩, diff_even hmono hprime (by omega)⟩
    have hcard_eq :
        n - 6 = ∑ D ∈ (Finset.Icc 1 M).filter (2 ∣ ·), f D := by
      have h := Finset.card_eq_sum_card_fiberwise (f := diff q)
        (s := Finset.Ico 6 n) (t := (Finset.Icc 1 M).filter (2 ∣ ·)) hmaps
      rw [Nat.card_Ico] at h
      exact h
    set E1 := (Finset.Icc 1 M).filter (fun D => 2 ∣ D ∧ ¬ 3 ∣ D)
    set E2 := (Finset.Icc 1 M).filter (fun D => 6 ∣ D ∧ ¬ 5 ∣ D)
    set E3 := (Finset.Icc 1 M).filter (fun D => 30 ∣ D ∧ ¬ 7 ∣ D)
    set E4a := (Finset.Icc 1 M).filter (fun D => 210 ∣ D ∧ leastNonDvdPrime D ≤ 32)
    set E4b := (Finset.Icc 1 M).filter (fun D => 210 ∣ D ∧ 32 < leastNonDvdPrime D)
    have hcover : (Finset.Icc 1 M).filter (2 ∣ ·) ⊆ E1 ∪ E2 ∪ E3 ∪ E4a ∪ E4b := by
      intro D hD
      simp only [E1, E2, E3, E4a, E4b, Finset.mem_union, Finset.mem_filter] at hD ⊢
      obtain ⟨hIcc, h2⟩ := hD
      by_cases h3 : 3 ∣ D
      · have h6 : 6 ∣ D := by
          simp only [Nat.dvd_iff_mod_eq_zero] at h2 h3 ⊢
          omega
        by_cases h5 : 5 ∣ D
        · have h30 : 30 ∣ D := by
            simp only [Nat.dvd_iff_mod_eq_zero] at h6 h5 ⊢
            omega
          by_cases h7 : 7 ∣ D
          · have h210 : 210 ∣ D := by
              simp only [Nat.dvd_iff_mod_eq_zero] at h30 h7 ⊢
              omega
            by_cases h32 : leastNonDvdPrime D ≤ 32
            · exact Or.inl (Or.inr ⟨hIcc, h210, h32⟩)
            · exact Or.inr ⟨hIcc, h210, by omega⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hIcc, h30, h7⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hIcc, h6, h5⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hIcc, h2, h3⟩)))
    have hsplit :
        n - 6 ≤ (∑ D ∈ E1, f D) + (∑ D ∈ E2, f D) + (∑ D ∈ E3, f D) +
          (∑ D ∈ E4a, f D) + (∑ D ∈ E4b, f D) := by
      rw [hcard_eq]
      calc
        ∑ D ∈ (Finset.Icc 1 M).filter (2 ∣ ·), f D
            ≤ ∑ D ∈ E1 ∪ E2 ∪ E3 ∪ E4a ∪ E4b, f D :=
          Finset.sum_le_sum_of_subset hcover
        _ ≤ (∑ D ∈ E1 ∪ E2 ∪ E3 ∪ E4a, f D) + ∑ D ∈ E4b, f D := sum_union_le_nat _ _ _
        _ ≤ ((∑ D ∈ E1 ∪ E2 ∪ E3, f D) + ∑ D ∈ E4a, f D) + ∑ D ∈ E4b, f D := by
          gcongr; exact sum_union_le_nat _ _ _
        _ ≤ (((∑ D ∈ E1 ∪ E2, f D) + ∑ D ∈ E3, f D) + ∑ D ∈ E4a, f D) + ∑ D ∈ E4b, f D := by
          gcongr; exact sum_union_le_nat _ _ _
        _ ≤ ((((∑ D ∈ E1, f D) + ∑ D ∈ E2, f D) + ∑ D ∈ E3, f D) + ∑ D ∈ E4a, f D) +
              ∑ D ∈ E4b, f D := by
          gcongr; exact sum_union_le_nat _ _ _
    have hq6 : 8 ≤ q 6 := q_ge_add_two hmono hprime 6
    have hB1 : ∑ D ∈ E1, f D ≤ M / 2 - M / 6 := by
      calc
        ∑ D ∈ E1, f D ≤ ∑ _D ∈ E1, 1 :=
          Finset.sum_le_sum fun D hD =>
            fiber_card_le_sub_two hmono hprime hconv (by decide : Nat.Prime 3)
              (Finset.mem_filter.mp hD).2.2 (by omega)
        _ = E1.card := by simp
        _ = M / 2 - M / 6 := card_filter_dvd_and_not_dvd M 2 3 (by decide) (by decide) (by decide)
    have hB2 : ∑ D ∈ E2, f D ≤ 3 * (M / 6 - M / 30) := by
      calc
        ∑ D ∈ E2, f D ≤ ∑ _D ∈ E2, 3 :=
          Finset.sum_le_sum fun D hD =>
            fiber_card_le_sub_two hmono hprime hconv (by decide : Nat.Prime 5)
              (Finset.mem_filter.mp hD).2.2 (by omega)
        _ = 3 * E2.card := by simp [mul_comm]
        _ = 3 * (M / 6 - M / 30) := by
          rw [card_filter_dvd_and_not_dvd M 6 5 (by decide) (by decide) (by decide)]
    have hB3 : ∑ D ∈ E3, f D ≤ 5 * (M / 30 - M / 210) := by
      calc
        ∑ D ∈ E3, f D ≤ ∑ _D ∈ E3, 5 :=
          Finset.sum_le_sum fun D hD =>
            fiber_card_le_sub_two hmono hprime hconv (by decide : Nat.Prime 7)
              (Finset.mem_filter.mp hD).2.2 (by omega)
        _ = 5 * E3.card := by simp [mul_comm]
        _ = 5 * (M / 30 - M / 210) := by
          rw [card_filter_dvd_and_not_dvd M 30 7 (by decide) (by decide) (by decide)]
    have hB4a : ∑ D ∈ E4a, f D ≤ 31 * (M / 210) := by
      have hcard4a : E4a.card ≤ M / 210 := by
        calc
          E4a.card ≤ ((Finset.Icc 1 M).filter (210 ∣ ·)).card := by
            refine Finset.card_le_card fun D hD => ?_
            simp only [E4a, Finset.mem_filter] at hD ⊢
            exact ⟨hD.1, hD.2.1⟩
          _ = M / 210 := card_filter_dvd_Icc M 210 (by decide)
      calc
        ∑ D ∈ E4a, f D ≤ ∑ _D ∈ E4a, 31 := by
          refine Finset.sum_le_sum fun D hD => ?_
          simp only [E4a, Finset.mem_filter, Finset.mem_Icc] at hD
          have hD3 : 3 ≤ D := by
            have := Nat.le_of_dvd (by omega) hD.2.1
            omega
          have hfib : f D ≤ leastNonDvdPrime D - 1 := fiber_card_le_sub_one hmono hprime hconv
            (leastNonDvdPrime_prime (by omega : 0 < D))
            (leastNonDvdPrime_not_dvd (by omega : 0 < D))
            (leastNonDvdPrime_lt hD3)
          omega
        _ = 31 * E4a.card := by simp [mul_comm]
        _ ≤ 31 * (M / 210) := Nat.mul_le_mul_left 31 hcard4a
    have hB4b : 8 * (∑ D ∈ E4b, f D) ≤ M := by
      have hle : ∑ D ∈ E4b, f D ≤ ∑ D ∈ E4b, leastNonDvdPrime D := by
        refine Finset.sum_le_sum fun D hD => ?_
        simp only [E4b, Finset.mem_filter, Finset.mem_Icc] at hD
        have hD3 : 3 ≤ D := by
          have := Nat.le_of_dvd (by omega) hD.2.1
          omega
        have hfib : f D ≤ leastNonDvdPrime D - 1 := fiber_card_le_sub_one hmono hprime hconv
          (leastNonDvdPrime_prime (by omega : 0 < D))
          (leastNonDvdPrime_not_dvd (by omega : 0 < D))
          (leastNonDvdPrime_lt hD3)
        omega
      exact (Nat.mul_le_mul_left 8 hle).trans (tail_sum_bound M)
    omega

private lemma quadratic_q_bound {q : ℕ → ℕ} (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) (n : ℕ) :
    84 * (n * (n - 1)) ≤ 193 * q n + 2464 * n := by
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) =>
    linear_diff_bound hmono hprime hconv k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, smul_eq_mul, Finset.sum_range_id] at hsum
  have h2dvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  have hlhs : 168 * (n * (n - 1) / 2) = 84 * (n * (n - 1)) := by
    obtain ⟨t, ht⟩ := h2dvd
    rw [ht, Nat.mul_div_cancel_left t (by decide)]
    ring
  have hsum_q := sum_diff_le_q hmono n
  omega

private lemma eventually_ratio_ge {q : ℕ → ℕ} (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) {n : ℕ} (hn : 2600 ≤ n) :
    43 * n ^ 2 ≤ 100 * q n := by
  have hq := quadratic_q_bound hmono hprime hconv n
  have hmul : n * (n - 1) + n = n ^ 2 := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have hsq : 254800 * n ≤ 101 * n ^ 2 := by
    calc
      254800 * n ≤ (101 * n) * n := Nat.mul_le_mul_right n (by omega)
      _ = 101 * n ^ 2 := by ring
  omega

end ConvexPrimeSequence

/--  Let `q : ℕ → ℕ` be a strictly increasing sequence of primes such that
`q (n + 2) - q (n + 1) ≥ q (n + 1) - q n`. Then `liminf q n / (n ^ 2) > 0.352`, and this is proved in
[Ri76]. -/
theorem erdos_455.variants.liminf : ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    liminf (fun n : ℕ => (q n : ℝ≥0∞) / n ^ 2) atTop > 0.352 := by
  intro q hmono hq
  have hprime : ∀ n, (q n).Prime := fun n => (hq n).1
  have hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n := fun n => (hq n).2
  have hev : ∀ᶠ n : ℕ in atTop, (43 : ℝ≥0∞) / 100 ≤ (q n : ℝ≥0∞) / (n : ℝ≥0∞) ^ 2 := by
    rw [Filter.eventually_atTop]
    refine ⟨2600, fun n hn => ?_⟩
    have hnat : 43 * n ^ 2 ≤ q n * 100 := by
      have := eventually_ratio_ge hmono hprime hconv hn
      omega
    have hn0 : ((n : ℝ≥0∞) ^ 2) ≠ 0 := by
      have : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      exact pow_ne_zero 2 this
    have hntop : ((n : ℝ≥0∞) ^ 2) ≠ ⊤ := by
      exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
    have hmul : (43 : ℝ≥0∞) / 100 * (n : ℝ≥0∞) ^ 2 = ((43 : ℝ≥0∞) * (n : ℝ≥0∞) ^ 2) / 100 := by
      simp only [div_eq_mul_inv]
      ring
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl hntop), hmul,
      ENNReal.div_le_iff (by norm_num) (by norm_num)]
    exact_mod_cast hnat
  have hlim := Filter.le_liminf_of_le (by isBoundedDefault) hev
  have hconst : (0.352 : ℝ≥0∞) < (43 : ℝ≥0∞) / 100 := by
    have h43 : ((43 / 100 : NNReal) : ℝ≥0∞) = (43 : ℝ≥0∞) / 100 := by
      rw [ENNReal.coe_div (by norm_num)]
      norm_num
    rw [← h43]
    change ((0.352 : NNReal) : ℝ≥0∞) < ((43 / 100 : NNReal) : ℝ≥0∞)
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    norm_num
  exact lt_of_lt_of_le hconst hlim

end Erdos455
