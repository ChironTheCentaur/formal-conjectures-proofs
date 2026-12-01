module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic

@[expose] public section

open Filter Asymptotics

namespace Erdos1189

/-- `M` is a covering set: all its elements are $> 1$ and some choice of residues
`a m (mod m)`, one for each `m ∈ M`, is such that every integer satisfies at least one of the
congruences. -/
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

/-- `M` is an irreducible covering set: it is a covering set and no proper subset of it is. -/
def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

section SunProof

private lemma three_le_of_prime_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have h2 := hp.two_le
  have hne : p ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    omega
  omega

private lemma coprime_pow_two_of_odd {p : ℕ} (hodd : Odd p) (k : ℕ) :
    (2 ^ k).Coprime p := by
  have h2p : Nat.Coprime 2 p := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    rcases hodd with ⟨m, rfl⟩
    omega
  exact h2p.pow_left k

private lemma modEq_of_dvd {a b : ℤ} {d m : ℕ} (hd : d ∣ m) (h : a ≡ b [ZMOD m]) :
    a ≡ b [ZMOD d] :=
  Int.modEq_iff_dvd.mpr ((Int.natCast_dvd_natCast.mpr hd).trans (Int.modEq_iff_dvd.mp h))

private lemma eq_of_modEq_of_lt {a b n : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ℤ) ≡ (b : ℤ) [ZMOD n]) : a = b := by
  have hnat : a ≡ b [MOD n] := Int.natCast_modEq_iff.mp h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat

private lemma eq_of_add_mul_modEq {r₁ r₂ Q p : ℕ} (hcop : Q.Coprime p)
    (h₁ : r₁ < p) (h₂ : r₂ < p) (c : ℤ)
    (h : c + (r₁ : ℤ) * (Q : ℤ) ≡ c + (r₂ : ℤ) * (Q : ℤ) [ZMOD p]) : r₁ = r₂ := by
  have hdvd : (p : ℤ) ∣ ((r₂ : ℤ) - (r₁ : ℤ)) * (Q : ℤ) := by
    have h' := Int.modEq_iff_dvd.mp h
    convert h' using 1
    ring
  have hp_cop : IsCoprime (p : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hdvd' : (p : ℤ) ∣ (r₂ : ℤ) - (r₁ : ℤ) := hp_cop.dvd_of_dvd_mul_right hdvd
  exact eq_of_modEq_of_lt h₁ h₂ (Int.modEq_iff_dvd.mpr hdvd')

private def M1 (p : ℕ) : Finset ℕ := (Finset.range (p - 1)).image (fun j => 2 ^ (j + 1))

private def M2 (p : ℕ) : Finset ℕ := (Finset.range p).image (fun j => 2 ^ j * p)

private lemma divisors_filter_eq {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ((2 ^ (p - 1) * p).divisors.filter (1 < ·)) = M1 p ∪ M2 p := by
  have hp3 := three_le_of_prime_odd hp hodd
  have hne0 : 2 ^ (p - 1) * p ≠ 0 := by positivity
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, M1, M2, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hdvd, -⟩, hgt⟩
    rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, rfl⟩
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp ha with ⟨k, hk, rfl⟩
    rcases (Nat.dvd_prime hp).mp hb with rfl | rfl
    · left
      have hk0 : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        norm_num at hgt
      refine ⟨k - 1, by omega, ?_⟩
      simp [Nat.sub_add_cancel hk0]
    · right
      exact ⟨k, by omega, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨⟨?_, hne0⟩, ?_⟩
      · exact (Nat.pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
      · have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    · refine ⟨⟨?_, hne0⟩, ?_⟩
      · exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) p
      · exact Nat.lt_of_lt_of_le (by omega : 1 < p) (Nat.le_mul_of_pos_left p (by positivity))

private lemma card_M2 {p : ℕ} (hp : p.Prime) : (M2 p).card = p := by
  rw [M2, Finset.card_image_of_injective]
  · exact Finset.card_range p
  · intro a b hab
    have hpow : 2 ^ a = 2 ^ b := mul_right_cancel₀ hp.ne_zero hab
    exact Nat.pow_right_injective (by norm_num : 1 < 2) hpow

private lemma sum_pow_two_div (n : ℕ) :
    ∑ j ∈ Finset.range n, 2 ^ n / 2 ^ (j + 1) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.div_self (by positivity : 0 < 2 ^ (n + 1))]
    have hstep : ∑ j ∈ Finset.range n, 2 ^ (n + 1) / 2 ^ (j + 1) =
        2 * ∑ j ∈ Finset.range n, 2 ^ n / 2 ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hdvd : 2 ^ (j + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
      rw [pow_succ', Nat.mul_div_assoc 2 hdvd]
    rw [hstep, ih]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    rw [pow_succ']
    omega

private lemma sum_div_M1 (p : ℕ) :
    ∑ m ∈ M1 p, 2 ^ (p - 1) / m = 2 ^ (p - 1) - 1 := by
  rw [M1, Finset.sum_image]
  · exact sum_pow_two_div (p - 1)
  · intro a _ b _ hab
    have h := Nat.pow_right_injective (by norm_num : 1 < 2) hab
    omega

private lemma card_filter_modEq_le {Q m : ℕ} (hdvd : m ∣ Q) (r : ℤ) :
    ((Finset.range Q).filter (fun x : ℕ => (x : ℤ) ≡ r [ZMOD m])).card ≤ Q / m := by
  have hmap : ∀ x ∈ (Finset.range Q).filter (fun x : ℕ => (x : ℤ) ≡ r [ZMOD m]),
      x / m ∈ Finset.range (Q / m) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_range]
    refine Nat.div_lt_of_lt_mul ?_
    rw [Nat.mul_div_cancel' hdvd]
    exact hx.1
  have hinj : Set.InjOn (fun x : ℕ => x / m)
      ((Finset.range Q).filter (fun x : ℕ => (x : ℤ) ≡ r [ZMOD m])) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hmod : (x : ℤ) ≡ (y : ℤ) [ZMOD m] := hx.2.trans hy.2.symm
    have hnat : x % m = y % m := Int.natCast_modEq_iff.mp hmod
    rw [← Nat.div_add_mod x m, ← Nat.div_add_mod y m, hdiv, hnat]
  calc ((Finset.range Q).filter (fun x : ℕ => (x : ℤ) ≡ r [ZMOD m])).card
      ≤ (Finset.range (Q / m)).card := Finset.card_le_card_of_injOn (fun x => x / m) hmap hinj
    _ = Q / m := Finset.card_range (Q / m)

private def crtVal (p r : ℕ) : ℤ :=
  (r : ℤ) * (2 ^ r : ℤ) * Nat.gcdA (2 ^ r) p

private lemma crtVal_modEq_pow (p r : ℕ) : crtVal p r ≡ 0 [ZMOD (2 ^ r : ℕ)] := by
  rw [Int.modEq_zero_iff_dvd, crtVal]
  push_cast
  exact ⟨(r : ℤ) * Nat.gcdA (2 ^ r) p, by ring⟩

private lemma crtVal_modEq_prime {p r : ℕ} (hcop : (2 ^ r).Coprime p) :
    crtVal p r ≡ (r : ℤ) [ZMOD p] := by
  rw [Int.modEq_iff_dvd]
  have hbez := Nat.gcd_eq_gcd_ab (2 ^ r) p
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨(r : ℤ) * Nat.gcdB (2 ^ r) p, ?_⟩
  simp only [crtVal]
  push_cast at hbez ⊢
  linear_combination (r : ℤ) * hbez

private lemma isCoveringSet_sun {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    IsCoveringSet ((2 ^ (p - 1) * p).divisors.filter (1 < ·)) := by
  have hp3 := three_le_of_prime_odd hp hodd
  refine ⟨fun m hm => (Finset.mem_filter.mp hm).2, ?_⟩
  classical
  let a : ℕ → ℤ := fun m =>
    if h : ∃ r, m = 2 ^ r * p then crtVal p (Classical.choose h) else ((m / 2 : ℕ) : ℤ)
  refine ⟨a, fun z => ?_⟩
  rw [divisors_filter_eq hp hodd]
  by_cases hdiv : ((2 ^ (p - 1) : ℕ) : ℤ) ∣ z
  · -- Case B: 2^(p-1) ∣ z; cover using 2^r * p ∈ M2 p where r = z mod p
    have hp_pos : (0 : ℤ) < p := by positivity
    have hmod_nn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (ne_of_gt hp_pos)
    have hmod_lt : z % (p : ℤ) < p := Int.emod_lt_of_pos z hp_pos
    set r : ℕ := (z % (p : ℤ)).toNat
    have hr_cast : (r : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hr_lt : r < p := by omega
    refine ⟨2 ^ r * p, Finset.mem_union_right _ ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt, rfl⟩
    · have ha_eq : a (2 ^ r * p) = crtVal p r := by
        change (if h : ∃ r', 2 ^ r * p = 2 ^ r' * p then crtVal p (Classical.choose h) else _) = _
        split_ifs with h
        · congr 1
          have hspec := Classical.choose_spec h
          have hpow : 2 ^ r = 2 ^ Classical.choose h := mul_right_cancel₀ hp.ne_zero hspec
          exact (Nat.pow_right_injective (by norm_num : 1 < 2) hpow).symm
        · exact absurd ⟨r, rfl⟩ h
      rw [ha_eq, Int.modEq_iff_dvd]
      have hcop := coprime_pow_two_of_odd hodd r
      have hdvd1 : ((2 ^ r : ℕ) : ℤ) ∣ crtVal p r - z := by
        have hz1 : ((2 ^ r : ℕ) : ℤ) ∣ z :=
          (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))).trans hdiv
        have hc1 : ((2 ^ r : ℕ) : ℤ) ∣ crtVal p r :=
          Int.modEq_zero_iff_dvd.mp (crtVal_modEq_pow p r)
        exact dvd_sub hc1 hz1
      have hdvd2 : (p : ℤ) ∣ crtVal p r - z := by
        have hz2 : z ≡ (r : ℤ) [ZMOD p] := by
          rw [hr_cast]
          exact (Int.mod_modEq z p).symm
        exact Int.modEq_iff_dvd.mp (hz2.trans (crtVal_modEq_prime hcop).symm)
      have hmul := (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd hdvd1 hdvd2
      rwa [← Nat.cast_mul] at hmul
  · -- Case A: ¬ 2^(p-1) ∣ z; take minimal k with ¬ 2^k ∣ z
    have hex_k : ∃ k, ¬ ((2 ^ k : ℕ) : ℤ) ∣ z := ⟨p - 1, hdiv⟩
    set k : ℕ := Nat.find hex_k
    have hk_ndvd : ¬ ((2 ^ k : ℕ) : ℤ) ∣ z := Nat.find_spec hex_k
    have hk_le : k ≤ p - 1 := Nat.find_min' hex_k hdiv
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      apply hk_ndvd
      simp [hk0]
    set j : ℕ := k - 1
    have hj_succ : j + 1 = k := Nat.sub_add_cancel hk_pos
    have hj_lt : j < p - 1 := by omega
    have hj_dvd : ((2 ^ j : ℕ) : ℤ) ∣ z := by
      by_contra h
      exact Nat.find_min hex_k (by omega : j < k) h
    have hj_ndvd : ¬ ((2 ^ (j + 1) : ℕ) : ℤ) ∣ z := by rwa [hj_succ]
    refine ⟨2 ^ (j + 1), Finset.mem_union_left _ ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩
    · have hno : ¬ ∃ r, 2 ^ (j + 1) = 2 ^ r * p := by
        rintro ⟨r, hr⟩
        have hpdvd : p ∣ 2 ^ (j + 1) := ⟨2 ^ r, by linarith⟩
        have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hpdvd
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
        omega
      have ha_eq : a (2 ^ (j + 1)) = ((2 ^ j : ℕ) : ℤ) := by
        change (if h : ∃ r, 2 ^ (j + 1) = 2 ^ r * p then crtVal p (Classical.choose h)
          else ((2 ^ (j + 1) / 2 : ℕ) : ℤ)) = _
        split_ifs
        have hdiv2 : 2 ^ (j + 1) / 2 = 2 ^ j := by
          rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
        exact congrArg (Nat.cast (R := ℤ)) hdiv2
      rw [ha_eq, Int.modEq_iff_dvd]
      rcases hj_dvd with ⟨q, hq⟩
      have hq_odd : ¬ (2 : ℤ) ∣ q := by
        intro h2q
        rcases h2q with ⟨t, rfl⟩
        apply hj_ndvd
        refine ⟨t, ?_⟩
        rw [hq]
        push_cast
        ring
      have hq_sub : (2 : ℤ) ∣ 1 - q := by
        obtain ⟨t, ht⟩ : ∃ t : ℤ, q = 2 * t + 1 := ⟨q / 2, by omega⟩
        exact ⟨-t, by omega⟩
      rcases hq_sub with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hq]
      push_cast
      linear_combination (2 ^ j : ℤ) * ht

private lemma not_isCoveringSet_ssubset_sun {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {N : Finset ℕ} (hNM : N ⊂ (2 ^ (p - 1) * p).divisors.filter (1 < ·)) :
    ¬ IsCoveringSet N := by
  intro ⟨_, b, hb⟩
  have hp3 := three_le_of_prime_odd hp hodd
  rw [divisors_filter_eq hp hodd] at hNM
  set Q : ℕ := 2 ^ (p - 1)
  have hQ_pos : 0 < Q := by positivity
  have hcop : Q.Coprime p := coprime_pow_two_of_odd hodd (p - 1)
  have hM1_dvd : ∀ m ∈ M1 p, m ∣ Q := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    exact Nat.pow_dvd_pow 2 (by omega)
  have hM1_pos : ∀ m ∈ M1 p, 0 < m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, -, rfl⟩
    positivity
  have hM2_dvd : ∀ m ∈ M2 p, p ∣ m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, -, rfl⟩
    exact dvd_mul_left p _
  let cov (S : Finset ℕ) : Finset ℕ :=
    S.biUnion (fun m => (Finset.range Q).filter (fun x : ℕ => (x : ℤ) ≡ b m [ZMOD m]))
  have hcov_sub : ∀ S, cov S ⊆ Finset.range Q := by
    intro S x hx
    rcases Finset.mem_biUnion.mp hx with ⟨m, -, hxm⟩
    exact (Finset.mem_filter.mp hxm).1
  have hcov_card : ∀ S ⊆ M1 p, (cov S).card ≤ ∑ m ∈ S, Q / m := by
    intro S hS
    calc (cov S).card
        ≤ ∑ m ∈ S, ((Finset.range Q).filter (fun x : ℕ => (x : ℤ) ≡ b m [ZMOD m])).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ m ∈ S, Q / m :=
          Finset.sum_le_sum fun m hm => card_filter_modEq_le (hM1_dvd m (hS hm)) (b m)
  have huncov_M2 : ∀ c ∈ (Finset.range Q) \ cov (N ∩ M1 p), ∀ r : ℕ,
      ∃ m ∈ N ∩ M2 p, (c : ℤ) + (r : ℤ) * (Q : ℤ) ≡ b m [ZMOD m] := by
    intro c hc r
    rw [Finset.mem_sdiff] at hc
    obtain ⟨m, hmN, hzm⟩ := hb ((c : ℤ) + (r : ℤ) * (Q : ℤ))
    have hmU : m ∈ M1 p ∪ M2 p := hNM.1 hmN
    rcases Finset.mem_union.mp hmU with hm1 | hm2
    · exfalso
      apply hc.2
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_inter.mpr ⟨hmN, hm1⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨hc.1, ?_⟩
      have hshift : (c : ℤ) ≡ (c : ℤ) + (r : ℤ) * (Q : ℤ) [ZMOD m] := by
        rw [Int.modEq_iff_dvd]
        have hmQ : (m : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr (hM1_dvd m hm1)
        rcases hmQ with ⟨q, hq⟩
        exact ⟨(r : ℤ) * q, by rw [hq]; ring⟩
      exact hshift.trans hzm
    · exact ⟨m, Finset.mem_inter.mpr ⟨hmN, hm2⟩, hzm⟩
  obtain ⟨m₀, hm₀U, hm₀N⟩ := Finset.exists_of_ssubset hNM
  rcases Finset.mem_union.mp hm₀U with hm₀1 | hm₀2
  · -- Case 2: m₀ ∈ M1 p \ N
    have hsub : N ∩ M1 p ⊆ (M1 p).erase m₀ := by
      intro m hm
      rw [Finset.mem_inter] at hm
      exact Finset.mem_erase.mpr ⟨fun h => hm₀N (h ▸ hm.1), hm.2⟩
    have hcard_cov : (cov (N ∩ M1 p)).card ≤ Q - 2 := by
      have h1 : (cov (N ∩ M1 p)).card ≤ ∑ m ∈ (M1 p).erase m₀, Q / m :=
        (hcov_card (N ∩ M1 p) Finset.inter_subset_right).trans
          (Finset.sum_le_sum_of_subset hsub)
      have h2 : (∑ m ∈ (M1 p).erase m₀, Q / m) + Q / m₀ = Q - 1 := by
        rw [Finset.sum_erase_add _ _ hm₀1]
        exact sum_div_M1 p
      have h3 : 1 ≤ Q / m₀ :=
        Nat.div_pos (Nat.le_of_dvd hQ_pos (hM1_dvd m₀ hm₀1)) (hM1_pos m₀ hm₀1)
      omega
    have hcard_uncov : 1 < ((Finset.range Q) \ cov (N ∩ M1 p)).card := by
      have hadd := Finset.card_sdiff_add_card_eq_card (hcov_sub (N ∩ M1 p))
      rw [Finset.card_range] at hadd
      have hQ2 : 2 ≤ Q := by
        have : 2 ^ 1 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact this
      omega
    obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp hcard_uncov
    have hc₁_lt : c₁ < Q := Finset.mem_range.mp (Finset.mem_sdiff.mp hc₁).1
    have hc₂_lt : c₂ < Q := Finset.mem_range.mp (Finset.mem_sdiff.mp hc₂).1
    let T : Finset (Fin 2 × ℕ) := Finset.univ ×ˢ Finset.range p
    let z : Fin 2 × ℕ → ℤ :=
      fun t => (if t.1 = 0 then (c₁ : ℤ) else (c₂ : ℤ)) + (t.2 : ℤ) * (Q : ℤ)
    let Tm (m : ℕ) : Finset (Fin 2 × ℕ) := T.filter (fun t => z t ≡ b m [ZMOD m])
    have hT_sub : T ⊆ (M2 p).biUnion Tm := by
      rintro ⟨i, r⟩ ht
      have hcov_t : ∃ m ∈ N ∩ M2 p, z (i, r) ≡ b m [ZMOD m] := by
        fin_cases i
        · simpa [z] using huncov_M2 c₁ hc₁ r
        · simpa [z] using huncov_M2 c₂ hc₂ r
      rcases hcov_t with ⟨m, hm, hzm⟩
      exact Finset.mem_biUnion.mpr ⟨m, (Finset.mem_inter.mp hm).2, Finset.mem_filter.mpr ⟨ht, hzm⟩⟩
    have hTm_le_two : ∀ m ∈ M2 p, (Tm m).card ≤ 2 := by
      intro m hm
      have hmap : ∀ t ∈ Tm m, t.1 ∈ (Finset.univ : Finset (Fin 2)) := fun _ _ => Finset.mem_univ _
      have hinj : Set.InjOn Prod.fst (Tm m : Set (Fin 2 × ℕ)) := by
        intro t₁ ht₁ t₂ ht₂ hfst
        simp only [Finset.mem_coe, Tm, Finset.mem_filter, T, Finset.mem_product,
          Finset.mem_range] at ht₁ ht₂
        have hmod_p : z t₁ ≡ z t₂ [ZMOD p] :=
          modEq_of_dvd (hM2_dvd m hm) (ht₁.2.trans ht₂.2.symm)
        have hsnd : t₁.2 = t₂.2 := by
          apply eq_of_add_mul_modEq hcop ht₁.1.2 ht₂.1.2 (if t₁.1 = 0 then (c₁ : ℤ) else (c₂ : ℤ))
          simpa [z, hfst] using hmod_p
        exact Prod.ext hfst hsnd
      calc (Tm m).card ≤ (Finset.univ : Finset (Fin 2)).card :=
            Finset.card_le_card_of_injOn Prod.fst hmap hinj
        _ = 2 := by simp
    have hQp_mem : Q * p ∈ M2 p :=
      Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hTm_Qp_le_one : (Tm (Q * p)).card ≤ 1 := by
      rw [Finset.card_le_one]
      rintro ⟨i₁, r₁⟩ ht₁ ⟨i₂, r₂⟩ ht₂
      simp only [Tm, Finset.mem_filter, T, Finset.mem_product, Finset.mem_range] at ht₁ ht₂
      have hmod_Qp : z (i₁, r₁) ≡ z (i₂, r₂) [ZMOD (Q * p : ℕ)] := ht₁.2.trans ht₂.2.symm
      have hmod_Q : z (i₁, r₁) ≡ z (i₂, r₂) [ZMOD Q] := modEq_of_dvd (dvd_mul_right Q p) hmod_Qp
      have hfst : i₁ = i₂ := by
        have hshift : ∀ t : Fin 2 × ℕ,
            z t ≡ (if t.1 = 0 then (c₁ : ℤ) else (c₂ : ℤ)) [ZMOD Q] := by
          intro t
          rw [Int.modEq_iff_dvd]
          exact ⟨-(t.2 : ℤ), by simp [z]; ring⟩
        have hc_mod : (if i₁ = 0 then (c₁ : ℤ) else (c₂ : ℤ)) ≡
            (if i₂ = 0 then (c₁ : ℤ) else (c₂ : ℤ)) [ZMOD Q] :=
          (hshift (i₁, r₁)).symm.trans (hmod_Q.trans (hshift (i₂, r₂)))
        fin_cases i₁ <;> fin_cases i₂
        · rfl
        · exfalso
          exact hcne (eq_of_modEq_of_lt hc₁_lt hc₂_lt (by simpa using hc_mod))
        · exfalso
          exact hcne (eq_of_modEq_of_lt hc₂_lt hc₁_lt (by simpa using hc_mod)).symm
        · rfl
      have hmod_p : z (i₁, r₁) ≡ z (i₂, r₂) [ZMOD p] := modEq_of_dvd (dvd_mul_left p Q) hmod_Qp
      have hsnd : r₁ = r₂ := by
        apply eq_of_add_mul_modEq hcop ht₁.1.2 ht₂.1.2 (if i₁ = 0 then (c₁ : ℤ) else (c₂ : ℤ))
        simpa [z, hfst] using hmod_p
      exact Prod.ext hfst hsnd
    have hcard_T : T.card = 2 * p := by
      simp [T]
    have hbound : T.card ≤ 1 + 2 * (p - 1) := by
      calc T.card
          ≤ ((M2 p).biUnion Tm).card := Finset.card_le_card hT_sub
        _ ≤ ∑ m ∈ M2 p, (Tm m).card := Finset.card_biUnion_le
        _ = (Tm (Q * p)).card + ∑ m ∈ (M2 p).erase (Q * p), (Tm m).card :=
            (Finset.add_sum_erase _ _ hQp_mem).symm
        _ ≤ 1 + ∑ _m ∈ (M2 p).erase (Q * p), 2 :=
            Nat.add_le_add hTm_Qp_le_one
              (Finset.sum_le_sum fun m hm => hTm_le_two m (Finset.mem_of_mem_erase hm))
        _ = 1 + ((M2 p).erase (Q * p)).card * 2 := by simp
        _ = 1 + 2 * (p - 1) := by
            rw [Finset.card_erase_of_mem hQp_mem, card_M2 hp]
            ring
    omega
  · -- Case 1: m₀ ∈ M2 p \ N
    have hcard_cov : (cov (N ∩ M1 p)).card < Q := by
      have h1 : (cov (N ∩ M1 p)).card ≤ ∑ m ∈ M1 p, Q / m :=
        (hcov_card (N ∩ M1 p) Finset.inter_subset_right).trans
          (Finset.sum_le_sum_of_subset Finset.inter_subset_right)
      rw [sum_div_M1 p] at h1
      omega
    have hne : ((Finset.range Q) \ cov (N ∩ M1 p)).Nonempty := by
      rw [← Finset.card_pos]
      have hadd := Finset.card_sdiff_add_card_eq_card (hcov_sub (N ∩ M1 p))
      rw [Finset.card_range] at hadd
      omega
    obtain ⟨c, hc⟩ := hne
    let f : ℕ → ℕ := fun r => Classical.choose (huncov_M2 c hc r)
    have hf_mem : ∀ r ∈ Finset.range p, f r ∈ N ∩ M2 p :=
      fun r _ => (Classical.choose_spec (huncov_M2 c hc r)).1
    have hf_mod : ∀ r, (c : ℤ) + (r : ℤ) * (Q : ℤ) ≡ b (f r) [ZMOD f r] :=
      fun r => (Classical.choose_spec (huncov_M2 c hc r)).2
    have hf_inj : Set.InjOn f (Finset.range p) := by
      intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have hm1 := hf_mod r₁
      have hm2 := hf_mod r₂
      rw [heq] at hm1
      have hmod_m : (c : ℤ) + (r₁ : ℤ) * (Q : ℤ) ≡ (c : ℤ) + (r₂ : ℤ) * (Q : ℤ) [ZMOD f r₂] :=
        hm1.trans hm2.symm
      have hpdvd : p ∣ f r₂ := hM2_dvd (f r₂) (Finset.mem_inter.mp (hf_mem r₂ (Finset.mem_range.mpr hr₂))).2
      exact eq_of_add_mul_modEq hcop hr₁ hr₂ (c : ℤ) (modEq_of_dvd hpdvd hmod_m)
    have hcard_le : p ≤ (N ∩ M2 p).card := by
      calc p = (Finset.range p).card := (Finset.card_range p).symm
        _ ≤ (N ∩ M2 p).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hsub : N ∩ M2 p ⊆ (M2 p).erase m₀ := by
      intro m hm
      rw [Finset.mem_inter] at hm
      exact Finset.mem_erase.mpr ⟨fun h => hm₀N (h ▸ hm.1), hm.2⟩
    have hcard_lt : (N ∩ M2 p).card ≤ p - 1 := by
      calc (N ∩ M2 p).card ≤ ((M2 p).erase m₀).card := Finset.card_le_card hsub
        _ = p - 1 := by rw [Finset.card_erase_of_mem hm₀2, card_M2 hp]
    omega

end SunProof

/--
The divisors of $12$ (which are $>1$) are an example of an irreducible covering set. Sun [Su07]
proved more generally that, for any odd prime $p$, the divisors (which are $>1$) of $2^{p-1}p$
form an irreducible covering set, settling the final question.

That $n=12$ is an example is already noted in [Er80, p. 95].
-/
theorem erdos_1189.variants.sun (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    IsIrreducibleCoveringSet ((2 ^ (p - 1) * p).divisors.filter (1 < ·)) :=
  ⟨isCoveringSet_sun hp hodd, fun _ hN => not_isCoveringSet_ssubset_sun hp hodd hN⟩

/--
Call a set of distinct integers $1<n_1<\cdots<n_k$ a covering set if there is a choice of
$a_i\pmod{n_i}$ for $1\leq i\leq k$ such that every integer satisfies at least one of these
congruences. A set is an irreducible covering set if no proper subset is a covering set.

Are there infinitely many $n$ such that the divisors of $n$ (which are $>1$) form an irreducible
covering set?

This is the fourth part. Sun [Su07, Theorem 1.4(i) and Corollary 1.3] proved that the answer is
yes: see `erdos_1189.variants.sun`.
-/
theorem erdos_1189.parts.iv :
    {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max 3 (B + 1))
  have hp3 : 3 ≤ p := (le_max_left 3 (B + 1)).trans hpB
  have hB : B < p := Nat.lt_of_succ_le ((le_max_right 3 (B + 1)).trans hpB)
  have hodd : Odd p := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact Nat.odd_iff.mpr h
  refine ⟨2 ^ (p - 1) * p, erdos_1189.variants.sun p hp hodd, ?_⟩
  exact Nat.lt_of_lt_of_le hB (Nat.le_mul_of_pos_left p (by positivity))

end Erdos1189
