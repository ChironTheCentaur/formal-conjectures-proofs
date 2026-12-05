module

public import FormalConjecturesProofs.AsymptoticsDefs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 1109 — Erdős–Sárközy (1987) Bounds

Proof of both Erdős and Sárközy's (1987) bounds on the maximum size `f N` of a subset
`A ⊆ {1, ..., N}` whose sumset `A + A` consists solely of squarefree integers:
- `erdos_1109.variants.erdos_sarkozy_lower`: `log N ≪ f N`
- `erdos_1109.variants.erdos_sarkozy_upper`: `f N ≪ N ^ (3 / 4) * log N`

Reference: P. Erdős and A. Sárközy, *On divisibility properties of integers of the form $a + a'$*,
Acta Math. Hungar. 50 (1987), 117–122.
-/

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics
open scoped Pointwise

namespace Erdos1109

/--
`f N` is the largest size of a subset `A ⊆ {1, ..., N}` such that every element
of `A + A` is squarefree.
-/
noncomputable def f (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k}

/-! ### Part 1: Lower bound (`log N ≪ f N`) -/

private lemma card_range_dvd_linear {q M c d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime M d) :
    ({t ∈ Finset.range q | d ∣ t * M + c}).card ≤ q / d + 1 := by
  have hinj : Set.InjOn (fun t => t / d)
      ({t ∈ Finset.range q | d ∣ t * M + c} : Finset ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hdiv
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ht₁ ht₂
    suffices hle : ∀ u v : ℕ, d ∣ u * M + c → d ∣ v * M + c → u / d = v / d → u ≤ v → u = v by
      rcases le_total t₁ t₂ with h | h
      · exact hle t₁ t₂ ht₁.2 ht₂.2 hdiv h
      · exact (hle t₂ t₁ ht₂.2 ht₁.2 hdiv.symm h).symm
    intro u v hu hv huv hle
    have hdiff_lt : v - u < d := by
      have hu' := Nat.div_add_mod u d
      rw [huv] at hu'
      have hv' := Nat.div_add_mod v d
      have hvm : v % d < d := Nat.mod_lt v hd
      omega
    have hmul : (v - u) * M + (u * M + c) = v * M + c := by
      calc (v - u) * M + (u * M + c)
          = (v - u) * M + u * M + c := by omega
        _ = (v - u + u) * M + c := by rw [← add_mul]
        _ = v * M + c := by rw [Nat.sub_add_cancel hle]
    have hdvd_mul : d ∣ (v - u) * M := (Nat.dvd_add_left hu).mp (hmul ▸ hv)
    have hdvd_sub : d ∣ v - u := hcop.symm.dvd_of_dvd_mul_right hdvd_mul
    have hsub0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub hdiff_lt
    omega
  have hmaps : Set.MapsTo (fun t => t / d)
      ({t ∈ Finset.range q | d ∣ t * M + c} : Finset ℕ)
      (Finset.range (q / d + 1) : Set ℕ) := by
    intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ht
    simp only [Finset.coe_range, Set.mem_Iio]
    have : t / d ≤ q / d := Nat.div_le_div_right ht.1.le
    omega
  calc ({t ∈ Finset.range q | d ∣ t * M + c}).card
      ≤ (Finset.range (q / d + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = q / d + 1 := Finset.card_range _

private lemma sum_inv_sq_Ioc_le_sub (P B : ℕ) (hP : 0 < P) (hPB : P ≤ B) :
    ∑ m ∈ Finset.Ioc P B, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (P : ℝ) - 1 / (B : ℝ) := by
  induction B, hPB using Nat.le_induction with
  | base => simp
  | succ k hPk ih =>
    have hIoc : Finset.Ioc P (k + 1) = insert (k + 1) (Finset.Ioc P k) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Ioc P k := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hIoc, Finset.sum_insert hnotmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le hP hPk)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      rw [div_sub_div _ _ hk_pos.ne' hk1.ne']
      simp only [one_mul, mul_one, add_sub_cancel_left]
      gcongr
      nlinarith
    linarith

private lemma sum_inv_sq_Ioc_le (P B : ℕ) (hP : 0 < P) :
    ∑ m ∈ Finset.Ioc P B, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
  by_cases hPB : P ≤ B
  · have h := sum_inv_sq_Ioc_le_sub P B hP hPB
    have hB : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have hempty : Finset.Ioc P B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

private lemma coprime_primorial_sq_prime_sq {P p : ℕ} (hp : p.Prime) (hPp : P < p) :
    Nat.Coprime (primorial P ^ 2) (p ^ 2) := by
  have hndvd : ¬ p ∣ primorial P := fun h => by
    have hle := hp.dvd_primorial_iff.mp h
    omega
  have hcop : Nat.Coprime p (primorial P) := hp.coprime_iff_not_dvd.mpr hndvd
  exact hcop.symm.pow 2 2

private lemma not_prime_sq_dvd_add_mul_primorial {P t s p : ℕ}
    (hp : p.Prime) (hpP : p ≤ P) :
    ¬ (p * p ∣ (t * primorial P ^ 2 + 1) + (s * primorial P ^ 2 + 1)) := by
  intro hdvd
  have hp_prim : p ∣ primorial P := hp.dvd_primorial_iff.mpr hpP
  have hpp_M : p * p ∣ primorial P ^ 2 := by
    rw [sq]
    exact mul_dvd_mul hp_prim hp_prim
  have hpp_mul : p * p ∣ (t + s) * primorial P ^ 2 := dvd_mul_of_dvd_right hpp_M _
  have heq : (t * primorial P ^ 2 + 1) + (s * primorial P ^ 2 + 1) =
      (t + s) * primorial P ^ 2 + 2 := by ring
  rw [heq] at hdvd
  have hpp_two : p * p ∣ 2 := (Nat.dvd_add_right hpp_mul).mp hdvd
  have hle2 : p * p ≤ 2 := Nat.le_of_dvd (by norm_num) hpp_two
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

private lemma card_bad_for_shift (N P q c : ℕ) (hP : 2 ≤ P) :
    (({t ∈ Finset.range q |
      ∃ p ∈ (Finset.Ioc P (Nat.sqrt (2 * N))).filter Nat.Prime,
        p ^ 2 ∣ t * primorial P ^ 2 + c}).card : ℝ) ≤
      (q : ℝ) / (P : ℝ) + (Nat.sqrt (2 * N) : ℝ) := by
  set M := primorial P ^ 2
  set B := Nat.sqrt (2 * N)
  set Q := (Finset.Ioc P B).filter Nat.Prime
  have hsub : {t ∈ Finset.range q | ∃ p ∈ Q, p ^ 2 ∣ t * M + c} ⊆
      Q.biUnion (fun p => {t ∈ Finset.range q | p ^ 2 ∣ t * M + c}) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_biUnion] at ht ⊢
    obtain ⟨htq, p, hpQ, hdvd⟩ := ht
    exact ⟨p, hpQ, htq, hdvd⟩
  have hcard_nat : ({t ∈ Finset.range q | ∃ p ∈ Q, p ^ 2 ∣ t * M + c}).card ≤
      ∑ p ∈ Q, (q / p ^ 2 + 1) := by
    calc ({t ∈ Finset.range q | ∃ p ∈ Q, p ^ 2 ∣ t * M + c}).card
        ≤ (Q.biUnion (fun p => {t ∈ Finset.range q | p ^ 2 ∣ t * M + c})).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Q, ({t ∈ Finset.range q | p ^ 2 ∣ t * M + c}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Q, (q / p ^ 2 + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Q, Finset.mem_filter, Finset.mem_Ioc] at hp
          exact card_range_dvd_linear (pow_pos hp.2.pos 2)
            (coprime_primorial_sq_prime_sq hp.2 hp.1.1)
  have hcard_real : (({t ∈ Finset.range q | ∃ p ∈ Q, p ^ 2 ∣ t * M + c}).card : ℝ) ≤
      ∑ p ∈ Q, (((q / p ^ 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast hcard_nat
  have hsum_div : ∑ p ∈ Q, ((q / p ^ 2 : ℕ) : ℝ) ≤ (q : ℝ) / (P : ℝ) := by
    calc ∑ p ∈ Q, ((q / p ^ 2 : ℕ) : ℝ)
        ≤ ∑ p ∈ Q, (q : ℝ) / ((p ^ 2 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact Nat.cast_div_le
      _ = (q : ℝ) * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          push_cast
          ring
      _ ≤ (q : ℝ) * ∑ m ∈ Finset.Ioc P B, (1 : ℝ) / (m : ℝ) ^ 2 := by
          gcongr
          exact Finset.filter_subset _ _
      _ ≤ (q : ℝ) * (1 / (P : ℝ)) := by
          gcongr
          exact sum_inv_sq_Ioc_le P B (by omega)
      _ = (q : ℝ) / (P : ℝ) := by ring
  have hQ_card : (Q.card : ℝ) ≤ (B : ℝ) := by
    have hle : Q.card ≤ B := by
      calc Q.card ≤ (Finset.Ioc P B).card := Finset.card_filter_le _ _
        _ = B - P := Nat.card_Ioc P B
        _ ≤ B := Nat.sub_le B P
    exact_mod_cast hle
  calc (({t ∈ Finset.range q | ∃ p ∈ Q, p ^ 2 ∣ t * M + c}).card : ℝ)
      ≤ ∑ p ∈ Q, (((q / p ^ 2 : ℕ) : ℝ) + 1) := hcard_real
    _ = (∑ p ∈ Q, ((q / p ^ 2 : ℕ) : ℝ)) + (Q.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (q : ℝ) / (P : ℝ) + (B : ℝ) := add_le_add hsum_div hQ_card

private lemma exists_squarefree_sumset_subset {N P k : ℕ} (hP : 2 ≤ P)
    (hbound : (k : ℝ) + (k : ℝ) * (((N / primorial P ^ 2 : ℕ) : ℝ) / (P : ℝ) +
        (Nat.sqrt (2 * N) : ℝ)) < ((N / primorial P ^ 2 : ℕ) : ℝ)) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k := by
  set M := primorial P ^ 2
  set q := N / M
  set B := Nat.sqrt (2 * N)
  set Q := (Finset.Ioc P B).filter Nat.Prime
  have hM_pos : 0 < M := pow_pos (primorial_pos P) 2
  have hstep_ind : ∀ m ≤ k, ∃ T : Finset ℕ, T ⊆ Finset.range q ∧ T.card = m ∧
      ∀ t₁ ∈ T, ∀ t₂ ∈ T, Squarefree ((t₁ * M + 1) + (t₂ * M + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    | succ m ih =>
      intro hmk
      obtain ⟨T, hTq, hTcard, hTsq⟩ := ih (Nat.le_of_succ_le hmk)
      let badSelf : Finset ℕ :=
        {t ∈ Finset.range q | ∃ p ∈ Q, p ^ 2 ∣ t * M + 1}
      let badPair : Finset ℕ :=
        T.biUnion (fun s => {t ∈ Finset.range q | ∃ p ∈ Q, p ^ 2 ∣ t * M + (s * M + 2)})
      let bad : Finset ℕ := T ∪ badSelf ∪ badPair
      have hbad_lt : bad.card < q := by
        have hbad_nat : bad.card ≤ T.card + badSelf.card +
            ∑ s ∈ T, ({t ∈ Finset.range q | ∃ p ∈ Q, p ^ 2 ∣ t * M + (s * M + 2)}).card := by
          calc bad.card
              ≤ (T ∪ badSelf).card + badPair.card := Finset.card_union_le _ _
            _ ≤ T.card + badSelf.card + badPair.card := by
                gcongr; exact Finset.card_union_le _ _
            _ ≤ T.card + badSelf.card +
                ∑ s ∈ T, ({t ∈ Finset.range q | ∃ p ∈ Q, p ^ 2 ∣ t * M + (s * M + 2)}).card := by
                gcongr; exact Finset.card_biUnion_le
        have hbad_real : (bad.card : ℝ) < (q : ℝ) := by
          have h1 : (bad.card : ℝ) ≤ (T.card : ℝ) + (badSelf.card : ℝ) +
              ∑ s ∈ T, (({t ∈ Finset.range q |
                ∃ p ∈ Q, p ^ 2 ∣ t * M + (s * M + 2)}).card : ℝ) := by
            exact_mod_cast hbad_nat
          have h2 : (badSelf.card : ℝ) ≤ (q : ℝ) / (P : ℝ) + (B : ℝ) :=
            card_bad_for_shift N P q 1 hP
          have h3 : ∑ s ∈ T, (({t ∈ Finset.range q |
              ∃ p ∈ Q, p ^ 2 ∣ t * M + (s * M + 2)}).card : ℝ) ≤
              (m : ℝ) * ((q : ℝ) / (P : ℝ) + (B : ℝ)) := by
            calc ∑ s ∈ T, (({t ∈ Finset.range q |
                    ∃ p ∈ Q, p ^ 2 ∣ t * M + (s * M + 2)}).card : ℝ)
                ≤ ∑ _s ∈ T, ((q : ℝ) / (P : ℝ) + (B : ℝ)) :=
                  Finset.sum_le_sum fun s _ => card_bad_for_shift N P q (s * M + 2) hP
              _ = (T.card : ℝ) * ((q : ℝ) / (P : ℝ) + (B : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = (m : ℝ) * ((q : ℝ) / (P : ℝ) + (B : ℝ)) := by rw [hTcard]
          have hm_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_succ_le hmk
          have hm1_le : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
          have hnn : (0 : ℝ) ≤ (q : ℝ) / (P : ℝ) + (B : ℝ) := by positivity
          calc (bad.card : ℝ)
              ≤ (m : ℝ) + ((q : ℝ) / (P : ℝ) + (B : ℝ)) +
                  (m : ℝ) * ((q : ℝ) / (P : ℝ) + (B : ℝ)) := by
                rw [hTcard] at h1; linarith
            _ = (m : ℝ) + ((m : ℝ) + 1) * ((q : ℝ) / (P : ℝ) + (B : ℝ)) := by ring
            _ ≤ (k : ℝ) + (k : ℝ) * ((q : ℝ) / (P : ℝ) + (B : ℝ)) := by nlinarith
            _ < (q : ℝ) := hbound
        exact_mod_cast hbad_real
      have hne : (Finset.range q \ bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.range q ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        rw [Finset.card_range] at this
        omega
      obtain ⟨t, ht_sdiff⟩ := hne
      rw [Finset.mem_sdiff] at ht_sdiff
      obtain ⟨htq, ht_nbad⟩ := ht_sdiff
      have ht_nT : t ∉ T := fun h => ht_nbad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have ht_nself : t ∉ badSelf := fun h =>
        ht_nbad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have ht_npair : t ∉ badPair := fun h => ht_nbad (Finset.mem_union_right _ h)
      have htm_le : ∀ u ∈ Finset.range q, u * M + 1 ≤ N := by
        intro u hu
        rw [Finset.mem_range] at hu
        have h1 : (u + 1) * M ≤ q * M := Nat.mul_le_mul_right M hu
        have h2 : q * M ≤ N := Nat.div_mul_le_self N M
        have h3 : u * M + 1 ≤ (u + 1) * M := by
          rw [add_mul, one_mul]
          omega
        omega
      refine ⟨insert t T, Finset.insert_subset_iff.mpr ⟨htq, hTq⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem ht_nT, hTcard]
      · intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_insert.mp ht₁ with h1 | ht₁T <;>
        rcases Finset.mem_insert.mp ht₂ with h2 | ht₂T
        · -- Self pair: (t * M + 1) + (t * M + 1) = 2 * (t * M + 1)
          rw [h1, h2, Nat.squarefree_iff_prime_squarefree]
          intro p hp hdvd
          by_cases hpP : p ≤ P
          · exact not_prime_sq_dvd_add_mul_primorial hp hpP hdvd
          · push Not at hpP
            have h2x : (t * M + 1) + (t * M + 1) = 2 * (t * M + 1) := by ring
            rw [h2x, ← sq] at hdvd
            have hp_ne2 : p ≠ 2 := by omega
            have hcop2 : Nat.Coprime (p ^ 2) 2 :=
              ((Nat.coprime_primes hp Nat.prime_two).mpr hp_ne2).pow_left 2
            have hp_dvd : p ^ 2 ∣ t * M + 1 := hcop2.dvd_of_dvd_mul_left hdvd
            have hle2N : p ^ 2 ≤ 2 * N := by
              have h1' : p ^ 2 ≤ t * M + 1 := Nat.le_of_dvd (by omega) hp_dvd
              have h2' : t * M + 1 ≤ N := htm_le t htq
              omega
            have hpB : p ≤ B := Nat.le_sqrt.mpr (by simpa [sq] using hle2N)
            have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpP, hpB⟩, hp⟩
            exact ht_nself (Finset.mem_filter.mpr ⟨htq, p, hpQ, hp_dvd⟩)
        · -- Cross pair: (t * M + 1) + (t₂ * M + 1)
          rw [h1, Nat.squarefree_iff_prime_squarefree]
          intro p hp hdvd
          by_cases hpP : p ≤ P
          · exact not_prime_sq_dvd_add_mul_primorial hp hpP hdvd
          · push Not at hpP
            have hle2N : p ^ 2 ≤ 2 * N := by
              have h1' : p ^ 2 ≤ (t * M + 1) + (t₂ * M + 1) := by
                rw [sq]; exact Nat.le_of_dvd (by omega) hdvd
              have h2' : t * M + 1 ≤ N := htm_le t htq
              have h3' : t₂ * M + 1 ≤ N := htm_le t₂ (hTq ht₂T)
              omega
            have hpB : p ≤ B := Nat.le_sqrt.mpr (by simpa [sq] using hle2N)
            have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpP, hpB⟩, hp⟩
            have hdvd' : p ^ 2 ∣ t * M + (t₂ * M + 2) := by
              rw [sq]
              convert hdvd using 1
              ring
            exact ht_npair (Finset.mem_biUnion.mpr
              ⟨t₂, ht₂T, Finset.mem_filter.mpr ⟨htq, p, hpQ, hdvd'⟩⟩)
        · -- Symmetric cross pair: (t₁ * M + 1) + (t * M + 1)
          rw [h2, add_comm, Nat.squarefree_iff_prime_squarefree]
          intro p hp hdvd
          by_cases hpP : p ≤ P
          · exact not_prime_sq_dvd_add_mul_primorial hp hpP hdvd
          · push Not at hpP
            have hle2N : p ^ 2 ≤ 2 * N := by
              have h1' : p ^ 2 ≤ (t * M + 1) + (t₁ * M + 1) := by
                rw [sq]; exact Nat.le_of_dvd (by omega) hdvd
              have h2' : t * M + 1 ≤ N := htm_le t htq
              have h3' : t₁ * M + 1 ≤ N := htm_le t₁ (hTq ht₁T)
              omega
            have hpB : p ≤ B := Nat.le_sqrt.mpr (by simpa [sq] using hle2N)
            have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpP, hpB⟩, hp⟩
            have hdvd' : p ^ 2 ∣ t * M + (t₁ * M + 2) := by
              rw [sq]
              convert hdvd using 1
              ring
            exact ht_npair (Finset.mem_biUnion.mpr
              ⟨t₁, ht₁T, Finset.mem_filter.mpr ⟨htq, p, hpQ, hdvd'⟩⟩)
        · exact hTsq t₁ ht₁T t₂ ht₂T
  obtain ⟨T, hTq, hTcard, hTsq⟩ := hstep_ind k le_rfl
  let A : Finset ℕ := T.image (fun t => t * M + 1)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp hx
    have htq : t < q := Finset.mem_range.mp (hTq htT)
    have h1 : (t + 1) * M ≤ q * M := Nat.mul_le_mul_right M htq
    have h2 : q * M ≤ N := Nat.div_mul_le_self N M
    have h3 : t * M + 1 ≤ (t + 1) * M := by rw [add_mul, one_mul]; omega
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro n hn
    obtain ⟨a, haA, b, hbA, rfl⟩ := Finset.mem_add.mp hn
    obtain ⟨t₁, ht₁T, rfl⟩ := Finset.mem_image.mp haA
    obtain ⟨t₂, ht₂T, rfl⟩ := Finset.mem_image.mp hbA
    exact hTsq t₁ ht₁T t₂ ht₂T
  · rw [Finset.card_image_of_injective T (fun t₁ t₂ h => by
      have : t₁ * M = t₂ * M := by omega
      exact Nat.eq_of_mul_eq_mul_right hM_pos this), hTcard]

private lemma primorial_sq_le_rpow_quarter {N : ℕ} (hN : 1 ≤ N) :
    ((primorial ⌊Real.log (N : ℝ) / 16⌋₊ ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
  set P := ⌊Real.log (N : ℝ) / 16⌋₊
  have hnat : primorial P ^ 2 ≤ 16 ^ P := by
    calc primorial P ^ 2 ≤ (4 ^ P) ^ 2 := Nat.pow_le_pow_left (primorial_le_four_pow P) 2
      _ = (4 ^ 2) ^ P := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 16 ^ P := by norm_num
  have h1 : ((primorial P ^ 2 : ℕ) : ℝ) ≤ (16 : ℝ) ^ P := by exact_mod_cast hnat
  have hlog2_lt : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have hlog16 : Real.log (16 : ℝ) < 4 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    linarith
  have hP_le : (P : ℝ) ≤ Real.log (N : ℝ) / 16 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) (by norm_num))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc ((primorial P ^ 2 : ℕ) : ℝ)
      ≤ (16 : ℝ) ^ P := h1
    _ = Real.exp ((P : ℝ) * Real.log 16) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16), mul_comm]
    _ ≤ Real.exp ((P : ℝ) * 4) := by
        gcongr
    _ ≤ Real.exp (Real.log (N : ℝ) * ((1 : ℝ) / 4)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (N : ℝ) ^ ((1 : ℝ) / 4) := (Real.rpow_def_of_pos hN_pos _).symm

/--
Erdős and Sárközy [ErSa87] proved the lower bound $\log N \ll f(N)$.
-/
theorem erdos_1109.variants.erdos_sarkozy_lower :
    (fun N : ℕ => Real.log N) ≪ fun N : ℕ => (f N : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨512, ?_⟩
  have hlog_ge : ∀ᶠ N : ℕ in atTop, (512 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (512 : ℝ))
  have hlog_o : (fun N : ℕ => Real.log (N : ℝ)) =o[atTop]
      fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 4) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hlog_le : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ≤ (1 / 100 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    filter_upwards [hlog_o.bound (by norm_num : (0 : ℝ) < 1 / 100),
      eventually_ge_atTop (1 : ℕ)] with N hN hN1
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hrpow_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrpow_nn] at hN
    exact hN
  filter_upwards [hlog_ge, hlog_le, eventually_ge_atTop (16 : ℕ)] with N hlog512 hlog_small hN16
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set P := ⌊Real.log (N : ℝ) / 16⌋₊
  set k := P / 8
  set M := primorial P ^ 2
  set q := N / M
  have hP_ge32 : 32 ≤ P := by
    rw [Nat.le_floor_iff (by linarith)]
    push_cast
    linarith
  have hM_le : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
    primorial_sq_le_rpow_quarter (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast pow_pos (primorial_pos P) 2
  have hrpow34 : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have : (3 : ℝ) / 4 = 1 - 1 / 4 := by norm_num
    rw [this, Real.rpow_sub hN_pos, Real.rpow_one]
  have hrpow34_ge : (8 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ = ((2 : ℝ) ^ (4 : ℝ)) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      _ = (16 : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
      _ ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hq_ge : (1 / 2 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (q : ℝ) := by
    have hlt : N < (q + 1) * M := by
      have := Nat.lt_div_mul_add (a := N) (pow_pos (primorial_pos P) 2)
      simpa [q, M, add_mul, one_mul] using this
    have hlt_r : (N : ℝ) < ((q : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hlt
    have hdiv : (N : ℝ) / (M : ℝ) < (q : ℝ) + 1 := (div_lt_iff₀ hM_pos).mpr hlt_r
    have hdiv_ge : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) / (M : ℝ) := by
      rw [← hrpow34]
      exact div_le_div_of_nonneg_left hN_pos.le hM_pos hM_le
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsqrt_le : (Nat.sqrt (2 * N) : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq1 : (Nat.sqrt (2 * N) : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
      rw [sq]
      exact_mod_cast Nat.sqrt_le (2 * N)
    have hsq2 : (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 4 * (N : ℝ) := by
      have hNsq : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        norm_num
      rw [mul_pow, hNsq]
      norm_num
    have hnn : 0 ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    nlinarith [sq_nonneg ((Nat.sqrt (2 * N) : ℝ) - 2 * (N : ℝ) ^ ((1 : ℝ) / 2))]
  have hN12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hrpow_mul : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  have hk_le_P8 : (k : ℝ) ≤ (P : ℝ) / 8 := by
    have h := Nat.cast_div_le (α := ℝ) (m := P) (n := 8)
    simpa [k] using h
  have hP_le_log : (P : ℝ) ≤ Real.log (N : ℝ) / 16 :=
    Nat.floor_le (by linarith)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hbound : (k : ℝ) + (k : ℝ) * ((q : ℝ) / (P : ℝ) + (Nat.sqrt (2 * N) : ℝ)) < (q : ℝ) := by
    have hterm1 : (k : ℝ) * ((q : ℝ) / (P : ℝ)) ≤ (q : ℝ) / 8 := by
      calc (k : ℝ) * ((q : ℝ) / (P : ℝ))
          ≤ ((P : ℝ) / 8) * ((q : ℝ) / (P : ℝ)) := by gcongr
        _ = (q : ℝ) / 8 := by field_simp
    have hterm2 : (k : ℝ) * (1 + (Nat.sqrt (2 * N) : ℝ)) ≤
        (3 / 12800 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have hk_small : (k : ℝ) ≤ (1 / 12800 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) := by linarith
      have h1B : 1 + (Nat.sqrt (2 * N) : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith
      calc (k : ℝ) * (1 + (Nat.sqrt (2 * N) : ℝ))
          ≤ ((1 / 12800 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) * (3 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
            gcongr
        _ = (3 / 12800 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = (3 / 12800 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [hrpow_mul]
    have hsplit : (k : ℝ) + (k : ℝ) * ((q : ℝ) / (P : ℝ) + (Nat.sqrt (2 * N) : ℝ)) =
        (k : ℝ) * ((q : ℝ) / (P : ℝ)) + (k : ℝ) * (1 + (Nat.sqrt (2 * N) : ℝ)) := by ring
    rw [hsplit]
    linarith
  obtain ⟨A, hAsub, hAsq, hAcard⟩ := exists_squarefree_sumset_subset (by omega) hbound
  have hbdd : BddAbove {m : ℕ | ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 N ∧ (∀ n ∈ B + B, Squarefree n) ∧ B.card = m} := by
    refine ⟨N, ?_⟩
    rintro m ⟨B, hBsub, _, rfl⟩
    calc B.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hBsub
      _ = N := by simp
  have hk_le_f : k ≤ f N := le_csSup hbdd ⟨A, hAsub, hAsq, hAcard⟩
  have hP_gt : Real.log (N : ℝ) / 16 - 1 < (P : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (N : ℝ) / 16)
    linarith
  have hk_gt : (P : ℝ) < 8 * (k : ℝ) + 8 := by
    have hnat : P < 8 * k + 8 := by omega
    exact_mod_cast hnat
  have hlog_le_512k : Real.log (N : ℝ) ≤ 512 * (k : ℝ) := by linarith
  have hk_le_f_r : (k : ℝ) ≤ (f N : ℝ) := by exact_mod_cast hk_le_f
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

/-! ### Part 2: Upper bound (`f N ≪ N ^ (3 / 4) * log N`) -/

private noncomputable def expSum (A : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (α : ℂ))

private noncomputable def expSumDeriv (A : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ a ∈ A, (2 * Real.pi * Complex.I * (a : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (α : ℂ))

private lemma hasDerivAt_expSum (A : Finset ℕ) (α : ℝ) :
    HasDerivAt (expSum A) (expSumDeriv A α) α := by
  unfold expSum expSumDeriv
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ))
      (2 * Real.pi * Complex.I * (a : ℂ)) α := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul
      (2 * Real.pi * Complex.I * (a : ℂ))
  simpa [mul_comm] using hlin.cexp

private lemma continuous_expSumDeriv (A : Finset ℕ) : Continuous (expSumDeriv A) := by
  unfold expSumDeriv
  fun_prop

private lemma hasDerivAt_norm_sq_expSum (A : Finset ℕ) (α : ℝ) :
    HasDerivAt (fun t : ℝ => ‖expSum A t‖ ^ 2)
      (2 * ((expSum A α).re * (expSumDeriv A α).re +
        (expSum A α).im * (expSumDeriv A α).im)) α := by
  have heq : (fun t : ℝ => ‖expSum A t‖ ^ 2) =
      fun t : ℝ => (expSum A t).re * (expSum A t).re + (expSum A t).im * (expSum A t).im := by
    ext t
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [heq]
  have hre : HasDerivAt (fun t : ℝ => (expSum A t).re) (expSumDeriv A α).re α :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt α (hasDerivAt_expSum A α)
  have him : HasDerivAt (fun t : ℝ => (expSum A t).im) (expSumDeriv A α).im α :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt α (hasDerivAt_expSum A α)
  have h := (hre.mul hre).add (him.mul him)
  convert h using 1
  ring

private lemma abs_deriv_norm_sq_le (z w : ℂ) :
    |2 * (z.re * w.re + z.im * w.im)| ≤ 2 * ‖z‖ * ‖w‖ := by
  have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have habs : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
    have hnn : 0 ≤ ‖z‖ * ‖w‖ := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma intervalIntegral_mono_subinterval {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_nn : ∀ u, 0 ≤ h u) {a c d b : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    ∫ u in c..d, h u ≤ ∫ u in a..b, h u := by
  have h1 : (∫ u in a..c, h u) + (∫ u in c..d, h u) = ∫ u in a..d, h u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable a c) (hh_cont.intervalIntegrable c d)
  have h2 : (∫ u in a..d, h u) + (∫ u in d..b, h u) = ∫ u in a..b, h u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable a d) (hh_cont.intervalIntegrable d b)
  have hnn1 : 0 ≤ ∫ u in a..c, h u := intervalIntegral.integral_nonneg hac fun u _ => hh_nn u
  have hnn2 : 0 ≤ ∫ u in d..b, h u := intervalIntegral.integral_nonneg hdb fun u _ => hh_nn u
  linarith

private lemma sobolev_point_bound {g g' : ℝ → ℝ} (hderiv : ∀ t, HasDerivAt g (g' t) t)
    (hcont' : Continuous g') {x δ : ℝ} (hδ : 0 < δ) :
    |g x| ≤ (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), |g t|) +
      (∫ t in (x - δ / 2)..(x + δ / 2), |g' t|) := by
  set a := x - δ / 2
  set b := x + δ / 2
  set J := ∫ u in a..b, |g' u|
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hcont_g : Continuous g := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hpt : ∀ t ∈ Set.Icc a b, |g x| ≤ |g t| + J := by
    intro t ht
    have hftc : ∫ u in t..x, g' u = g x - g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
        (hcont'.intervalIntegrable t x)
    have hdiff : |g x - g t| ≤ J := by
      rw [← hftc]
      rcases le_total t x with htx | hxt
      · calc |∫ u in t..x, g' u|
            ≤ ∫ u in t..x, |g' u| := intervalIntegral.abs_integral_le_integral_abs htx
          _ ≤ J := intervalIntegral_mono_subinterval hcont'.abs (fun _ => abs_nonneg _)
              ht.1 (by simp only [b]; linarith)
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ u in x..t, g' u|
            ≤ ∫ u in x..t, |g' u| := intervalIntegral.abs_integral_le_integral_abs hxt
          _ ≤ J := intervalIntegral_mono_subinterval hcont'.abs (fun _ => abs_nonneg _)
              (by simp only [a]; linarith) ht.2
    have htri : |g x| ≤ |g t| + |g x - g t| := by
      calc |g x| = |g t + (g x - g t)| := by ring_nf
        _ ≤ |g t| + |g x - g t| := abs_add_le _ _
    linarith
  have hint : ∫ _t in a..b, |g x| ≤ ∫ t in a..b, (|g t| + J) :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((hcont_g.abs.intervalIntegrable a b).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hcont_g.abs.intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  have hba : b - a = δ := by simp only [a, b]; ring
  rw [hba] at hint
  have hdiv : δ * |g x| / δ ≤ ((∫ t in a..b, |g t|) + δ * J) / δ :=
    div_le_div_of_nonneg_right hint hδ.le
  have hlhs : δ * |g x| / δ = |g x| := mul_div_cancel_left₀ _ hδ.ne'
  have hrhs : ((∫ t in a..b, |g t|) + δ * J) / δ = (1 / δ) * (∫ t in a..b, |g t|) + J := by
    field_simp
  linarith

private lemma sum_intervalIntegral_disjoint_le {ι : Type*} (I : Finset ι) {x : ι → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hmem : ∀ i ∈ I, 0 < x i - δ / 2 ∧ x i + δ / 2 < 1)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ ≤ |x i - x j|)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_nn : ∀ t, 0 ≤ h t) :
    ∑ i ∈ I, (∫ t in (x i - δ / 2)..(x i + δ / 2), h t) ≤ ∫ t in (0 : ℝ)..1, h t := by
  let s : ι → Set ℝ := fun i => Set.Ioc (x i - δ / 2) (x i + δ / 2)
  have hdisj : Set.Pairwise (I : Set ι) (Function.onFun Disjoint s) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    have h1 : x i - x j < δ := by linarith [hti.1, htj.2]
    have h2 : x j - x i < δ := by linarith [htj.1, hti.2]
    have hlt : |x i - x j| < δ := abs_lt.mpr ⟨by linarith, h1⟩
    linarith [hsep i hi j hj hij]
  have hrew : ∑ i ∈ I, (∫ t in (x i - δ / 2)..(x i + δ / 2), h t) =
      ∑ i ∈ I, ∫ t in s i, h t := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact intervalIntegral.integral_of_le (by linarith)
  rw [hrew, ← MeasureTheory.integral_biUnion_finset I
      (fun _ _ => measurableSet_Ioc) hdisj
      (fun _ _ => hh_cont.integrableOn_Ioc),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine MeasureTheory.setIntegral_mono_set hh_cont.integrableOn_Ioc
    (Filter.Eventually.of_forall hh_nn) (Filter.Eventually.of_forall ?_)
  intro t ht
  simp only [Set.mem_iUnion] at ht
  obtain ⟨i, hi, hti⟩ := ht
  exact ⟨lt_trans (hmem i hi).1 hti.1, le_of_lt (lt_of_le_of_lt hti.2 (hmem i hi).2)⟩

private lemma integral_exp_two_pi_I_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
      intro t
      have hlin : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have hexp := hlin.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using hexp
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 1)]
    have hexp1 : Complex.exp c = 1 := by
      have heq : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1]

private lemma parseval_trig_poly (A : Finset ℕ) (w : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..1,
        ‖∑ a ∈ A, w a * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ))‖ ^ 2 =
      ∑ a ∈ A, ‖w a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hnorm : ∀ t : ℝ,
      ((‖∑ a ∈ A, w a * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, (w a * starRingEnd ℂ (w b)) *
        Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (b : ℂ) * (t : ℂ)) =
        -(2 * Real.pi * Complex.I * (b : ℂ) * (t : ℂ)) := by
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [hconj]
    calc w a * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (w b) * Complex.exp (-(2 * Real.pi * Complex.I * (b : ℂ) * (t : ℂ))))
        = (w a * starRingEnd ℂ (w b)) *
          (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) *
           Complex.exp (-(2 * Real.pi * Complex.I * (b : ℂ) * (t : ℂ)))) := by ring
      _ = (w a * starRingEnd ℂ (w b)) *
          Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  simp_rw [hnorm]
  rw [intervalIntegral.integral_finsetSum (fun a _ => (by fun_prop : Continuous _).intervalIntegrable 0 1),
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [intervalIntegral.integral_finsetSum (fun b _ => (by fun_prop : Continuous _).intervalIntegrable 0 1),
    Complex.ofReal_pow]
  have hinner : ∑ b ∈ A, ∫ t in (0 : ℝ)..1,
      (w a * starRingEnd ℂ (w b)) *
        Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
      ∑ b ∈ A, (w a * starRingEnd ℂ (w b)) * (if a = b then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int ((a : ℤ) - (b : ℤ))]
    congr 1
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      simp [hab, hne]
  rw [hinner]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ha, ↓reduceIte, Complex.mul_conj']

private lemma large_sieve_bound {A : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (hA : A ⊆ Finset.Icc 1 N)
    {ι : Type*} (I : Finset ι) {x : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ i ∈ I, 0 < x i - δ / 2 ∧ x i + δ / 2 < 1)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ ≤ |x i - x j|) :
    ∑ i ∈ I, ‖expSum A (x i)‖ ^ 2 ≤ (1 / δ + 4 * Real.pi * (N : ℝ)) * (A.card : ℝ) := by
  let g : ℝ → ℝ := fun t => ‖expSum A t‖ ^ 2
  let g' : ℝ → ℝ := fun t => 2 * ((expSum A t).re * (expSumDeriv A t).re +
    (expSum A t).im * (expSumDeriv A t).im)
  have hderiv : ∀ t, HasDerivAt g (g' t) t := hasDerivAt_norm_sq_expSum A
  have hcont_S : Continuous (expSum A) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_expSum A t).continuousAt
  have hcont_S' : Continuous (expSumDeriv A) := continuous_expSumDeriv A
  have hcont_g : Continuous g := by fun_prop
  have hcont_g' : Continuous g' := by
    unfold g'
    fun_prop
  have hsum_sob : ∑ i ∈ I, ‖expSum A (x i)‖ ^ 2 ≤
      (1 / δ) * (∑ i ∈ I, ∫ t in (x i - δ / 2)..(x i + δ / 2), |g t|) +
      (∑ i ∈ I, ∫ t in (x i - δ / 2)..(x i + δ / 2), |g' t|) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn : 0 ≤ g (x i) := by positivity
    simpa [g, abs_of_nonneg hnn] using sobolev_point_bound hderiv hcont_g' hδ (x := x i)
  have h1 : ∑ i ∈ I, ∫ t in (x i - δ / 2)..(x i + δ / 2), |g t| ≤
      ∫ t in (0 : ℝ)..1, |g t| :=
    sum_intervalIntegral_disjoint_le I hδ hmem hsep hcont_g.abs (fun _ => abs_nonneg _)
  have h2 : ∑ i ∈ I, ∫ t in (x i - δ / 2)..(x i + δ / 2), |g' t| ≤
      ∫ t in (0 : ℝ)..1, |g' t| :=
    sum_intervalIntegral_disjoint_le I hδ hmem hsep hcont_g'.abs (fun _ => abs_nonneg _)
  have hg_int : ∫ t in (0 : ℝ)..1, |g t| = (A.card : ℝ) := by
    have heq : (fun t : ℝ => |g t|) = fun t : ℝ =>
        ‖∑ a ∈ A, (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ))‖ ^ 2 := by
      ext t
      change |‖expSum A t‖ ^ 2| = _
      rw [abs_of_nonneg (sq_nonneg _)]
      simp [expSum]
    rw [heq, parseval_trig_poly]
    simp
  have hS'_int : ∫ t in (0 : ℝ)..1, ‖expSumDeriv A t‖ ^ 2 ≤
      (2 * Real.pi * (N : ℝ)) ^ 2 * (A.card : ℝ) := by
    have hpars := parseval_trig_poly A (fun a => 2 * Real.pi * Complex.I * (a : ℂ))
    change ∫ t in (0 : ℝ)..1, ‖expSumDeriv A t‖ ^ 2 =
        ∑ a ∈ A, ‖2 * Real.pi * Complex.I * (a : ℂ)‖ ^ 2 at hpars
    rw [hpars]
    calc ∑ a ∈ A, ‖2 * Real.pi * Complex.I * (a : ℂ)‖ ^ 2
        ≤ ∑ _a ∈ A, (2 * Real.pi * (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have haN : (a : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (hA ha)).2
          have hnorm_a : ‖2 * Real.pi * Complex.I * (a : ℂ)‖ = 2 * Real.pi * (a : ℝ) := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast,
              Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
            norm_num
          rw [hnorm_a]
          gcongr
      _ = (A.card : ℝ) * (2 * Real.pi * (N : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * Real.pi * (N : ℝ)) ^ 2 * (A.card : ℝ) := by ring
  set c : ℝ := 2 * Real.pi * (N : ℝ)
  have hc_pos : 0 < c := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity [Real.pi_pos]
  have hg'_int : ∫ t in (0 : ℝ)..1, |g' t| ≤ 4 * Real.pi * (N : ℝ) * (A.card : ℝ) := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |g' t| ≤ c * ‖expSum A t‖ ^ 2 + (1 / c) * ‖expSumDeriv A t‖ ^ 2 := by
      intro t _
      have hcs := abs_deriv_norm_sq_le (expSum A t) (expSumDeriv A t)
      have hamgm : 2 * ‖expSum A t‖ * ‖expSumDeriv A t‖ ≤
          c * ‖expSum A t‖ ^ 2 + (1 / c) * ‖expSumDeriv A t‖ ^ 2 := by
        have hsq := sq_nonneg (c * ‖expSum A t‖ - ‖expSumDeriv A t‖)
        have hmul : 2 * c * ‖expSum A t‖ * ‖expSumDeriv A t‖ ≤
            c ^ 2 * ‖expSum A t‖ ^ 2 + ‖expSumDeriv A t‖ ^ 2 := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hmul hc_pos.le
        have hL : 2 * c * ‖expSum A t‖ * ‖expSumDeriv A t‖ / c =
            2 * ‖expSum A t‖ * ‖expSumDeriv A t‖ := by field_simp [hc_pos.ne']
        have hR : (c ^ 2 * ‖expSum A t‖ ^ 2 + ‖expSumDeriv A t‖ ^ 2) / c =
            c * ‖expSum A t‖ ^ 2 + (1 / c) * ‖expSumDeriv A t‖ ^ 2 := by field_simp [hc_pos.ne']
        linarith
      exact hcs.trans hamgm
    have hmono : ∫ t in (0 : ℝ)..1, |g' t| ≤
        ∫ t in (0 : ℝ)..1, (c * ‖expSum A t‖ ^ 2 + (1 / c) * ‖expSumDeriv A t‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num) (hcont_g'.abs.intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1) hpt
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hg_eq : ∫ t in (0 : ℝ)..1, ‖expSum A t‖ ^ 2 = (A.card : ℝ) := by
      rw [← hg_int]
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact (abs_of_nonneg (sq_nonneg ‖expSum A t‖)).symm
    rw [hg_eq] at hmono
    have hterm : (1 / c) * (∫ t in (0 : ℝ)..1, ‖expSumDeriv A t‖ ^ 2) ≤ c * (A.card : ℝ) := by
      calc (1 / c) * (∫ t in (0 : ℝ)..1, ‖expSumDeriv A t‖ ^ 2)
          ≤ (1 / c) * (c ^ 2 * (A.card : ℝ)) := by gcongr
        _ = c * (A.card : ℝ) := by field_simp [hc_pos.ne']
    have : c * (A.card : ℝ) + c * (A.card : ℝ) = 4 * Real.pi * (N : ℝ) * (A.card : ℝ) := by
      simp [c]; ring
    linarith
  have h1' : (1 / δ) * (∑ i ∈ I, ∫ t in (x i - δ / 2)..(x i + δ / 2), |g t|) ≤
      (1 / δ) * (A.card : ℝ) := by
    rw [← hg_int]
    gcongr
  have htotal : (1 / δ) * (A.card : ℝ) + 4 * Real.pi * (N : ℝ) * (A.card : ℝ) =
      (1 / δ + 4 * Real.pi * (N : ℝ)) * (A.card : ℝ) := by ring
  linarith

private lemma geom_sum_exp_mod (a₁ a₂ m : ℕ) (hm : 0 < m) :
    ∑ b ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I * (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) *
          ((b : ℝ) / (m : ℝ) : ℂ)) =
      if a₁ % m = a₂ % m then (m : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) / (m : ℂ))
  have hpow : ∀ b : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) *
        ((b : ℝ) / (m : ℝ) : ℂ)) = ζ ^ b := by
    intro b
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases hmod : a₁ % m = a₂ % m
  · simp only [hmod, ↓reduceIte]
    have hdvd : (m : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := by
      have h1 : (a₁ : ℤ) % (m : ℤ) = (a₂ : ℤ) % (m : ℤ) := by exact_mod_cast hmod
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h1, sub_self, Int.zero_emod]
    obtain ⟨k, hk⟩ := hdvd
    have hζ1 : ζ = 1 := by
      have heq : 2 * Real.pi * Complex.I * (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) / (m : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hkC : (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) = (m : ℂ) * (k : ℂ) := by exact_mod_cast hk
        rw [hkC]
        field_simp [hm_ne]
      rw [show ζ = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) by rw [← heq]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hζ1]
  · simp only [hmod, ↓reduceIte]
    have hζ_ne1 : ζ ≠ 1 := by
      intro hζ1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hζ1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (2 * Real.pi * Complex.I) * (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) =
          (2 * Real.pi * Complex.I) * ((k : ℂ) * (m : ℂ)) := by
        have := (div_eq_iff hm_ne).mp hk
        linear_combination this
      have hdiffC : (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) = ((k * (m : ℤ) : ℤ) : ℂ) := by
        rw [Int.cast_mul, Int.cast_natCast]
        exact mul_left_cancel₀ h2piI hmul
      have hdiffZ : (a₁ : ℤ) - (a₂ : ℤ) = k * (m : ℤ) := Int.cast_injective hdiffC
      have hmodZ : (a₁ : ℤ) % (m : ℤ) = (a₂ : ℤ) % (m : ℤ) := by
        have h1 : (a₁ : ℤ) = (a₂ : ℤ) + k * (m : ℤ) := by linarith
        rw [h1, Int.add_mul_emod_self_right]
      have : a₁ % m = a₂ % m := by exact_mod_cast hmodZ
      exact hmod this
    have hζm : ζ ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have heq : (m : ℂ) * (2 * Real.pi * Complex.I * (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) / (m : ℂ)) =
          (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hm_ne]
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I ((a₁ : ℤ) - (a₂ : ℤ))
    have hgeom : (∑ b ∈ Finset.range m, ζ ^ b) * (ζ - 1) = ζ ^ m - 1 := geom_sum_mul ζ m
    rw [hζm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

private lemma finite_parseval_mod (A : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ b ∈ Finset.range m, ‖expSum A ((b : ℝ) / (m : ℝ))‖ ^ 2 =
      (m : ℝ) * ∑ r ∈ Finset.range m, (({a ∈ A | a % m = r}).card : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm : ∀ b : ℕ,
      ((‖expSum A ((b : ℝ) / (m : ℝ))‖ : ℂ) ^ 2) =
      ∑ a₁ ∈ A, ∑ a₂ ∈ A,
        Complex.exp (2 * Real.pi * Complex.I * (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) *
          ((b : ℝ) / (m : ℝ) : ℂ)) := by
    intro b
    rw [← Complex.mul_conj', expSum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (a₂ : ℂ) *
          (((b : ℝ) / (m : ℝ) : ℝ) : ℂ)) =
        -(2 * Real.pi * Complex.I * (a₂ : ℂ) * (((b : ℝ) / (m : ℝ) : ℝ) : ℂ)) := by
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [hconj, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  have hswap : ∑ a₁ ∈ A, ∑ b ∈ Finset.range m, ∑ a₂ ∈ A,
      Complex.exp (2 * Real.pi * Complex.I * (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℂ) *
        ((b : ℝ) / (m : ℝ) : ℂ)) =
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, (if a₁ % m = a₂ % m then (m : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => geom_sum_exp_mod a₁ a₂ m hm
  rw [hswap]
  have hcount : ∑ a₁ ∈ A, ∑ a₂ ∈ A, (if a₁ % m = a₂ % m then (m : ℂ) else 0) =
      (m : ℂ) * ∑ r ∈ Finset.range m, (({a ∈ A | a % m = r}).card : ℂ) ^ 2 := by
    have h1 : ∀ r : ℕ, (({a ∈ A | a % m = r}).card : ℂ) ^ 2 =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, (if a₁ % m = r ∧ a₂ % m = r then (1 : ℂ) else 0) := by
      intro r
      rw [sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      by_cases h1 : a₁ % m = r <;> by_cases h2 : a₂ % m = r <;> simp [h1, h2]
    simp_rw [h1]
    have h2 : ∑ r ∈ Finset.range m, ∑ a₁ ∈ A, ∑ a₂ ∈ A,
        (if a₁ % m = r ∧ a₂ % m = r then (1 : ℂ) else 0) =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, (if a₁ % m = a₂ % m then (1 : ℂ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      have hmem : a₁ % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt a₁ hm)
      calc ∑ r ∈ Finset.range m, (if a₁ % m = r ∧ a₂ % m = r then (1 : ℂ) else 0)
          = ∑ r ∈ Finset.range m, (if r = a₁ % m then (if a₂ % m = a₁ % m then (1 : ℂ) else 0)
              else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : r = a₁ % m
            · subst hr; simp
            · have hr' : a₁ % m ≠ r := Ne.symm hr
              simp [hr, hr']
        _ = if a₂ % m = a₁ % m then 1 else 0 := by
            rw [Finset.sum_ite_eq']
            simp [hmem]
        _ = if a₁ % m = a₂ % m then 1 else 0 := by
            by_cases h : a₁ % m = a₂ % m <;> simp [h, eq_comm]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    by_cases h : a₁ % m = a₂ % m <;> simp [h]
  exact hcount

private lemma prime_sq_expSum_lower {A : Finset ℕ} (hsq : ∀ n ∈ A + A, Squarefree n)
    {p : ℕ} (hp : p.Prime) :
    (A.card : ℝ) ^ 2 ≤
      ∑ b ∈ Finset.Ico 1 (p ^ 2), ‖expSum A ((b : ℝ) / ((p ^ 2 : ℕ) : ℝ))‖ ^ 2 := by
  set m := p ^ 2
  have hm : 0 < m := pow_pos hp.pos 2
  let Z : ℕ → ℕ := fun r => ({a ∈ A | a % m = r}).card
  let R : Finset ℕ := (Finset.range m).filter (fun r => 0 < Z r)
  have h0_nR : 0 ∉ R := by
    intro h0
    have hpos : 0 < Z 0 := (Finset.mem_filter.mp h0).2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    obtain ⟨haA, ha0⟩ := Finset.mem_filter.mp ha
    have hdvd : p * p ∣ a + a := by
      have : m ∣ a := Nat.dvd_of_mod_eq_zero ha0
      rw [← sq]
      exact dvd_add this this
    exact (Nat.squarefree_iff_prime_squarefree.mp (hsq (a + a) (Finset.add_mem_add haA haA)))
      p hp hdvd
  have hsub_nR : ∀ r ∈ R, m - r ∈ Finset.range m ∧ m - r ∉ R := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr_ne0 : r ≠ 0 := fun h => h0_nR (h ▸ hr)
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro hmr
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hr).2
    obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hmr).2
    obtain ⟨ha₁A, ha₁r⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨ha₂A, ha₂r⟩ := Finset.mem_filter.mp ha₂
    have hdvd : p * p ∣ a₁ + a₂ := by
      rw [← sq]
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ha₁r, ha₂r]
      have : r + (m - r) = m := by omega
      rw [this, Nat.mod_self]
    exact (Nat.squarefree_iff_prime_squarefree.mp (hsq (a₁ + a₂) (Finset.add_mem_add ha₁A ha₂A)))
      p hp hdvd
  have hR_le : 2 * R.card ≤ m := by
    have hsub : insert 0 (R.image (fun r => m - r)) ⊆ Finset.range m \ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_img
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hm, h0_nR⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx_img
        exact Finset.mem_sdiff.mpr (hsub_nR r hr)
    have h0_nimg : 0 ∉ R.image (fun r => m - r) := by
      intro h0
      obtain ⟨r, hr, hmr0⟩ := Finset.mem_image.mp h0
      have hr_lt : r < m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      omega
    have hinj : Set.InjOn (fun r => m - r) (R : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 : r₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 : r₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      omega
    have hcard : R.card + 1 ≤ (Finset.range m \ R).card := by
      calc R.card + 1
          = (R.image (fun r => m - r)).card + 1 := by
            rw [Finset.card_image_of_injOn hinj]
        _ = (insert 0 (R.image (fun r => m - r))).card := by
            rw [Finset.card_insert_of_notMem h0_nimg]
        _ ≤ (Finset.range m \ R).card := Finset.card_le_card hsub
    have hsdiff : (Finset.range m \ R).card = m - R.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), Finset.card_range]
    have hR_le_m : R.card ≤ m := by
      calc R.card ≤ (Finset.range m).card := Finset.card_filter_le _ _
        _ = m := Finset.card_range m
    omega
  have hsum_Z : ∑ r ∈ R, (Z r : ℝ) = (A.card : ℝ) := by
    have hnat : ∑ r ∈ R, Z r = A.card := by
      have h1 : ∑ r ∈ R, Z r = ∑ r ∈ Finset.range m, Z r := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnr => ?_
        simp only [R, Finset.mem_filter, hr, true_and, not_lt, Nat.le_zero] at hnr
        exact hnr
      rw [h1]
      exact (Finset.card_eq_sum_card_fiberwise (f := fun a => a % m)
        (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a hm))).symm
    exact_mod_cast hnat
  have hcs : (A.card : ℝ) ^ 2 ≤ (R.card : ℝ) * ∑ r ∈ Finset.range m, (Z r : ℝ) ^ 2 := by
    rw [← hsum_Z]
    calc (∑ r ∈ R, (Z r : ℝ)) ^ 2
        ≤ (R.card : ℝ) * ∑ r ∈ R, (Z r : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (R.card : ℝ) * ∑ r ∈ Finset.range m, (Z r : ℝ) ^ 2 := by
          gcongr
          exact Finset.filter_subset _ _
  have h2R : 2 * (R.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hR_le
  have h2A : 2 * (A.card : ℝ) ^ 2 ≤ (m : ℝ) * ∑ r ∈ Finset.range m, (Z r : ℝ) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range m, (Z r : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hpars := finite_parseval_mod A hm
  have hsplit : ∑ b ∈ Finset.range m, ‖expSum A ((b : ℝ) / (m : ℝ))‖ ^ 2 =
      ‖expSum A ((0 : ℝ) / (m : ℝ))‖ ^ 2 +
      ∑ b ∈ Finset.Ico 1 m, ‖expSum A ((b : ℝ) / (m : ℝ))‖ ^ 2 := by
    have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext b
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  have h0_val : ‖expSum A ((0 : ℝ) / (m : ℝ))‖ ^ 2 = (A.card : ℝ) ^ 2 := by
    simp [expSum]
  linarith

private lemma prime_sq_points_well_spaced {Q₀ : ℕ} (hQ : 2 ≤ Q₀) :
    let I := (Nat.primesLE Q₀).sigma (fun p => Finset.Ico 1 (p ^ 2))
    let x : (Σ _ : ℕ, ℕ) → ℝ := fun u => (u.2 : ℝ) / ((u.1 ^ 2 : ℕ) : ℝ)
    let δ : ℝ := 1 / (Q₀ : ℝ) ^ 4
    0 < δ ∧
    (∀ u ∈ I, 0 < x u - δ / 2 ∧ x u + δ / 2 < 1) ∧
    (∀ u ∈ I, ∀ v ∈ I, u ≠ v → δ ≤ |x u - x v|) := by
  intro I x δ
  have hQ_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (by omega : 0 < Q₀)
  have hQ_ge2 : (2 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ
  have hδ : 0 < δ := by positivity
  refine ⟨hδ, ?_, ?_⟩
  · intro u hu
    simp only [I, Finset.mem_sigma, Nat.mem_primesLE, Finset.mem_Ico] at hu
    obtain ⟨⟨hpQ, hp⟩, hb1, hbp2⟩ := hu
    have hp_pos : (0 : ℝ) < (u.1 : ℝ) ^ 2 := by exact_mod_cast pow_pos hp.pos 2
    have hp_le_Q : (u.1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hpQ
    have h1Q2 : 1 / (Q₀ : ℝ) ^ 2 ≤ 1 / ((u.1 ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact one_div_le_one_div_of_le hp_pos (by nlinarith)
    have hδ_lt : δ / 2 < 1 / (Q₀ : ℝ) ^ 2 := by
      simp only [δ]
      rw [div_div]
      apply one_div_lt_one_div_of_lt (by positivity)
      have hQ2 : (4 : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hxu_ge : 1 / ((u.1 ^ 2 : ℕ) : ℝ) ≤ x u := by
      simp only [x]
      have : (1 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast hb1
      exact div_le_div_of_nonneg_right this (by positivity)
    have hxu_le : x u ≤ 1 - 1 / ((u.1 ^ 2 : ℕ) : ℝ) := by
      simp only [x]
      have hb_le : (u.2 : ℝ) + 1 ≤ ((u.1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hbp2
      have hm_pos : (0 : ℝ) < ((u.1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos 2
      rw [le_sub_iff_add_le, ← add_div]
      exact (div_le_one hm_pos).mpr hb_le
    constructor <;> linarith
  · intro u hu v hv huv
    simp only [I, Finset.mem_sigma, Nat.mem_primesLE, Finset.mem_Ico] at hu hv
    obtain ⟨⟨hpuQ, hpu⟩, hbu1, hbu2⟩ := hu
    obtain ⟨⟨hpvQ, hpv⟩, hbv1, hbv2⟩ := hv
    have hpu_pos : (0 : ℝ) < ((u.1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hpu.pos 2
    have hpv_pos : (0 : ℝ) < ((v.1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hpv.pos 2
    by_cases hp_eq : u.1 = v.1
    · have hb_ne : u.2 ≠ v.2 := by
        intro h
        exact huv (Sigma.ext hp_eq (heq_of_eq h))
      have habs_ge1 : (1 : ℝ) ≤ |(u.2 : ℝ) - (v.2 : ℝ)| := by
        rcases lt_or_gt_of_ne hb_ne with h | h
        · have : (u.2 : ℝ) + 1 ≤ (v.2 : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : (v.2 : ℝ) + 1 ≤ (u.2 : ℝ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      have hdiff : |x u - x v| = |(u.2 : ℝ) - (v.2 : ℝ)| / ((u.1 ^ 2 : ℕ) : ℝ) := by
        simp only [x, hp_eq]
        rw [← sub_div, abs_div, abs_of_pos hpv_pos]
      rw [hdiff]
      have hpu_le : ((u.1 ^ 2 : ℕ) : ℝ) ≤ (Q₀ : ℝ) ^ 4 := by
        have h1 : (u.1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hpuQ
        push_cast
        have hQ2 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
        have hsq : (u.1 : ℝ) ^ 2 ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
        nlinarith
      calc δ = 1 / (Q₀ : ℝ) ^ 4 := rfl
        _ ≤ 1 / ((u.1 ^ 2 : ℕ) : ℝ) := one_div_le_one_div_of_le hpu_pos hpu_le
        _ ≤ |(u.2 : ℝ) - (v.2 : ℝ)| / ((u.1 ^ 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right habs_ge1 hpu_pos.le
    · have hne_prod : u.2 * v.1 ^ 2 ≠ v.2 * u.1 ^ 2 := by
        intro heq
        have hdvd : u.1 ^ 2 ∣ u.2 * v.1 ^ 2 := ⟨v.2, by linarith⟩
        have hcop : Nat.Coprime (u.1 ^ 2) (v.1 ^ 2) :=
          ((Nat.coprime_primes hpu hpv).mpr hp_eq).pow 2 2
        have hdvd_b : u.1 ^ 2 ∣ u.2 := hcop.dvd_of_dvd_mul_right hdvd
        have hle : u.1 ^ 2 ≤ u.2 := Nat.le_of_dvd (by omega) hdvd_b
        omega
      have habs_ge1 : (1 : ℝ) ≤ |((u.2 * v.1 ^ 2 : ℕ) : ℝ) - ((v.2 * u.1 ^ 2 : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hne_prod with h | h
        · have : ((u.2 * v.1 ^ 2 : ℕ) : ℝ) + 1 ≤ ((v.2 * u.1 ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((v.2 * u.1 ^ 2 : ℕ) : ℝ) + 1 ≤ ((u.2 * v.1 ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      have hdiff : |x u - x v| =
          |((u.2 * v.1 ^ 2 : ℕ) : ℝ) - ((v.2 * u.1 ^ 2 : ℕ) : ℝ)| /
            (((u.1 ^ 2 : ℕ) : ℝ) * ((v.1 ^ 2 : ℕ) : ℝ)) := by
        simp only [x]
        rw [div_sub_div _ _ hpu_pos.ne' hpv_pos.ne', abs_div,
          abs_of_pos (mul_pos hpu_pos hpv_pos)]
        push_cast
        ring_nf
      rw [hdiff]
      have hden_le : ((u.1 ^ 2 : ℕ) : ℝ) * ((v.1 ^ 2 : ℕ) : ℝ) ≤ (Q₀ : ℝ) ^ 4 := by
        have h1 : (u.1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hpuQ
        have h2 : (v.1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hpvQ
        push_cast
        have h1sq : (u.1 : ℝ) ^ 2 ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
        have h2sq : (v.1 : ℝ) ^ 2 ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
        nlinarith
      calc δ = 1 / (Q₀ : ℝ) ^ 4 := rfl
        _ ≤ 1 / (((u.1 ^ 2 : ℕ) : ℝ) * ((v.1 ^ 2 : ℕ) : ℝ)) :=
            one_div_le_one_div_of_le (mul_pos hpu_pos hpv_pos) hden_le
        _ ≤ |((u.2 * v.1 ^ 2 : ℕ) : ℝ) - ((v.2 * u.1 ^ 2 : ℕ) : ℝ)| /
              (((u.1 ^ 2 : ℕ) : ℝ) * ((v.1 ^ 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right habs_ge1 (mul_pos hpu_pos hpv_pos).le

/--
Erdős and Sárközy [ErSa87] proved the upper bound $f(N) \ll N^{3/4}\log N$.
-/
theorem erdos_1109.variants.erdos_sarkozy_upper :
    (fun N : ℕ => (f N : ℝ)) ≪
      fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 4) * Real.log N := by
  rw [Asymptotics.isBigO_iff]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + 4 * Real.pi) / Real.log 2, ?_⟩
  have hlog_small : ∀ᶠ x : ℝ in atTop, Real.log (x + 1) ≤ (Real.log 2 / 2) * x := by
    have ho : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x) := by
      have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x) := by
        simpa using isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
      have h2 := h1.comp_tendsto (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
      have h3 : (fun x : ℝ => x + 1) =O[atTop] (fun x : ℝ => x) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨2, ?_⟩
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      exact h2.trans_isBigO h3
    filter_upwards [ho.bound (by positivity : 0 < Real.log 2 / 2),
      eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)] at hx
    exact hx
  have htend_Q : Tendsto (fun N : ℕ => (⌊(N : ℝ) ^ ((1 : ℝ) / 4)⌋₊ : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    rw [tendsto_atTop_atTop] at hpow ⊢
    intro b
    obtain ⟨N₀, hN₀⟩ := hpow (b + 1)
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 := hN₀ N hN
    have h2 := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 4))
    linarith
  filter_upwards [htend_Q.eventually hlog_small,
    eventually_ge_atTop (16 : ℕ)] with N hQ_log hN16
  set Q₀ := ⌊(N : ℝ) ^ ((1 : ℝ) / 4)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hrpow14_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      _ = (16 : ℝ) ^ ((1 : ℝ) / 4) := by norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  have hQ_ge2 : 2 ≤ Q₀ := by
    rw [Nat.le_floor_iff (by positivity)]
    exact_mod_cast hrpow14_ge2
  have hQ_le : (Q₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hQ_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (Q₀ : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 4))
    linarith
  have hQ_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (by omega : 0 < Q₀)
  have hlogQ_pos : 0 < Real.log (Q₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Q₀))
  have hlogQ_le : Real.log (Q₀ : ℝ) ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
    calc Real.log (Q₀ : ℝ)
        ≤ Real.log ((N : ℝ) ^ ((1 : ℝ) / 4)) := Real.log_le_log hQ_pos hQ_le
      _ = (1 / 4 : ℝ) * Real.log (N : ℝ) := by
          rw [Real.log_rpow hN_pos]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hpi_ge : Real.log 2 * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ) ≤
      (Nat.primeCounting Q₀ : ℝ) := by
    have hcheb := Chebyshev.pi_ge Q₀
    have hnum : (Real.log 2 / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤
        (Q₀ : ℝ) * Real.log 2 - Real.log ((Q₀ : ℝ) + 1) := by
      have : (Real.log 2 / 2) * (Q₀ : ℝ) ≤ (Q₀ : ℝ) * Real.log 2 - Real.log ((Q₀ : ℝ) + 1) := by
        linarith
      nlinarith
    have h1 : (Real.log 2 / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) / ((1 / 4 : ℝ) * Real.log (N : ℝ)) ≤
        ((Q₀ : ℝ) * Real.log 2 - Real.log ((Q₀ : ℝ) + 1)) / Real.log (Q₀ : ℝ) := by
      calc (Real.log 2 / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) / ((1 / 4 : ℝ) * Real.log (N : ℝ))
          ≤ (Real.log 2 / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (Q₀ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlogQ_pos hlogQ_le
        _ ≤ ((Q₀ : ℝ) * Real.log 2 - Real.log ((Q₀ : ℝ) + 1)) / Real.log (Q₀ : ℝ) :=
            div_le_div_of_nonneg_right hnum hlogQ_pos.le
    have h2 : (Real.log 2 / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) / ((1 / 4 : ℝ) * Real.log (N : ℝ)) =
        Real.log 2 * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ) := by
      field_simp
    linarith
  have hQ4_le : (Q₀ : ℝ) ^ 4 ≤ (N : ℝ) := by
    calc (Q₀ : ℝ) ^ 4 ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by gcongr
      _ = (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
          norm_num
  have hcard_bound : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (∀ n ∈ A + A, Squarefree n) →
      (A.card : ℝ) ≤ ((1 + 4 * Real.pi) / Real.log 2) *
        ((N : ℝ) ^ ((3 : ℝ) / 4) * Real.log (N : ℝ)) := by
    intro A hA hsq
    by_cases hA0 : A.card = 0
    · rw [hA0, Nat.cast_zero]
      positivity [Real.pi_pos]
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
    obtain ⟨hδ, hmem, hsep⟩ := prime_sq_points_well_spaced hQ_ge2
    let I := (Nat.primesLE Q₀).sigma (fun p => Finset.Ico 1 (p ^ 2))
    let x : (Σ _ : ℕ, ℕ) → ℝ := fun u => (u.2 : ℝ) / ((u.1 ^ 2 : ℕ) : ℝ)
    have hupper := large_sieve_bound (by omega : 1 ≤ N) hA I hδ hmem hsep
    have hlower : (Nat.primeCounting Q₀ : ℝ) * (A.card : ℝ) ^ 2 ≤
        ∑ u ∈ I, ‖expSum A (x u)‖ ^ 2 := by
      rw [← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul, ← Finset.sum_const,
        Finset.sum_sigma]
      refine Finset.sum_le_sum fun p hp => ?_
      exact prime_sq_expSum_lower hsq (Nat.prime_of_mem_primesLE hp)
    have hcomb : (Nat.primeCounting Q₀ : ℝ) * (A.card : ℝ) ^ 2 ≤
        (1 + 4 * Real.pi) * (N : ℝ) * (A.card : ℝ) := by
      have h1d : 1 / (1 / (Q₀ : ℝ) ^ 4) = (Q₀ : ℝ) ^ 4 := one_div_one_div _
      rw [h1d] at hupper
      have : ((Q₀ : ℝ) ^ 4 + 4 * Real.pi * (N : ℝ)) * (A.card : ℝ) ≤
          (1 + 4 * Real.pi) * (N : ℝ) * (A.card : ℝ) := by nlinarith
      linarith
    have hcancel : (Nat.primeCounting Q₀ : ℝ) * (A.card : ℝ) ≤ (1 + 4 * Real.pi) * (N : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hA_pos
    have hpi_mul : (Real.log 2 * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ)) * (A.card : ℝ) ≤
        (1 + 4 * Real.pi) * (N : ℝ) :=
      (mul_le_mul_of_nonneg_right hpi_ge hA_pos.le).trans hcancel
    have hrpow34 : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have : (3 : ℝ) / 4 = 1 - 1 / 4 := by norm_num
      rw [this, Real.rpow_sub hN_pos, Real.rpow_one]
    have hcoeff_pos : 0 < Real.log 2 * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ) := by positivity
    calc (A.card : ℝ)
        ≤ (1 + 4 * Real.pi) * (N : ℝ) /
            (Real.log 2 * (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ)) :=
          (le_div_iff₀' hcoeff_pos).mpr hpi_mul
      _ = ((1 + 4 * Real.pi) / Real.log 2) *
            (((N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)) * Real.log (N : ℝ)) := by
          field_simp [hlog2_pos.ne', hlogN_pos.ne']
      _ = ((1 + 4 * Real.pi) / Real.log 2) *
            ((N : ℝ) ^ ((3 : ℝ) / 4) * Real.log (N : ℝ)) := by rw [hrpow34]
  set B : ℝ := ((1 + 4 * Real.pi) / Real.log 2) * ((N : ℝ) ^ ((3 : ℝ) / 4) * Real.log (N : ℝ))
  have hB_nn : 0 ≤ B := by positivity [Real.pi_pos]
  have hf_le_floor : f N ≤ ⌊B⌋₊ := by
    apply csSup_le
    · exact ⟨0, ∅, Finset.empty_subset _, by simp, rfl⟩
    · rintro k ⟨A, hAsub, hAsq, rfl⟩
      exact Nat.le_floor (hcard_bound A hAsub hAsq)
  have hf_le_B : (f N : ℝ) ≤ B :=
    (Nat.cast_le.mpr hf_le_floor).trans (Nat.floor_le hB_nn)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity)]
  exact hf_le_B

end Erdos1109
