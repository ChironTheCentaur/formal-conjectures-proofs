module

public import Mathlib

@[expose] public section

namespace Erdos292

def A : Set ℕ :=
  {n | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∑ m ∈ S, (1 : ℚ) / m = 1}

private lemma one_not_mem_of_one_lt {n : ℕ} {S : Finset ℕ}
    (hnS : n ∈ S) (hsum : ∑ m ∈ S, (1 : ℚ) / m = 1) (hn : 1 < n) : 1 ∉ S := by
  intro h1
  have hn_erase : n ∈ S.erase 1 := Finset.mem_erase.mpr ⟨by omega, hnS⟩
  have hle : (1 : ℚ) / n ≤ ∑ m ∈ S.erase 1, (1 : ℚ) / m :=
    Finset.single_le_sum (f := fun m : ℕ => (1 : ℚ) / m) (fun _ _ => by positivity) hn_erase
  have hsplit : (1 : ℚ) / (1 : ℕ) + ∑ m ∈ S.erase 1, (1 : ℚ) / m = ∑ m ∈ S, (1 : ℚ) / m :=
    Finset.add_sum_erase S (fun m : ℕ => (1 : ℚ) / m) h1
  have hpos : (0 : ℚ) < (1 : ℚ) / n := by positivity
  simp only [Nat.cast_one, div_one] at hsplit
  linarith

theorem erdos_292.variants.mul : ∀ m ∈ A, ∀ n ∈ A, m * n ∈ A := by
  rintro m ⟨S, hS_sub, hmS, hS_sum⟩ n ⟨T, hT_sub, hnT, hT_sum⟩
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hS_sub hmS)).1
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hT_sub hnT)).1
  refine ⟨S.erase m ∪ T.image (m * ·), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxS := Finset.mem_Icc.mp (hS_sub (Finset.mem_of_mem_erase hx))
      exact Finset.mem_Icc.mpr ⟨hxS.1, le_trans hxS.2 (Nat.le_mul_of_pos_right m (by omega))⟩
    · rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have htT := Finset.mem_Icc.mp (hT_sub ht)
      exact Finset.mem_Icc.mpr ⟨by nlinarith, Nat.mul_le_mul_left m htT.2⟩
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, hnT, rfl⟩)
  · have hdisj : Disjoint (S.erase m) (T.image (m * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      have hxm : x < m := lt_of_le_of_ne
        (Finset.mem_Icc.mp (hS_sub (Finset.mem_of_mem_erase hxS))).2
        (Finset.ne_of_mem_erase hxS)
      rcases Finset.mem_image.mp hxT with ⟨t, ht, rfl⟩
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (hT_sub ht)).1
      nlinarith
    rw [Finset.sum_union hdisj]
    have hfirst : ∑ x ∈ S.erase m, (1 : ℚ) / x = 1 - (1 : ℚ) / m := by
      have h := Finset.add_sum_erase S (fun x : ℕ => (1 : ℚ) / x) hmS
      linarith
    have hsecond : ∑ x ∈ T.image (m * ·), (1 : ℚ) / x = (1 : ℚ) / m := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
      calc ∑ t ∈ T, (1 : ℚ) / ↑(m * t)
          = ∑ t ∈ T, ((1 : ℚ) / m) * ((1 : ℚ) / t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            push_cast
            ring
        _ = ((1 : ℚ) / m) * ∑ t ∈ T, (1 : ℚ) / t := by rw [← Finset.mul_sum]
        _ = (1 : ℚ) / m := by rw [hT_sum, mul_one]
    linarith

theorem erdos_292.variants.prime_pow : ∀ n ∈ A, ¬ IsPrimePow n := by
  rintro n ⟨S, hS_sub, hnS, hS_sum⟩ hn
  rcases (isPrimePow_nat_iff n).mp hn with ⟨p, k, hp, hk, rfl⟩
  let f : ℕ → ℕ := fun m => m / p ^ (m.factorization p)
  let R : ℕ := ∏ m ∈ S.erase (p ^ k), f m
  let M : ℕ := p ^ (k - 1) * R
  have hdvd : ∀ m ∈ S.erase (p ^ k), m ∣ M := by
    intro m hm
    have hm_icc := Finset.mem_Icc.mp (hS_sub (Finset.mem_of_mem_erase hm))
    have hm0 : m ≠ 0 := by omega
    have hm_lt : m < p ^ k := lt_of_le_of_ne hm_icc.2 (Finset.ne_of_mem_erase hm)
    have hpow_dvd : p ^ (m.factorization p) ∣ m :=
      (hp.pow_dvd_iff_le_factorization hm0).mpr le_rfl
    have hv_lt : m.factorization p < k := by
      by_contra hge
      have hge' : k ≤ m.factorization p := by omega
      have hpk_dvd : p ^ k ∣ m := (hp.pow_dvd_iff_le_factorization hm0).mpr hge'
      have hle : p ^ k ≤ m := Nat.le_of_dvd (by omega) hpk_dvd
      omega
    have h1 : p ^ (m.factorization p) ∣ p ^ (k - 1) := Nat.pow_dvd_pow p (by omega)
    have h2 : f m ∣ R := Finset.dvd_prod_of_mem f hm
    have hm_eq : p ^ (m.factorization p) * f m = m := Nat.mul_div_cancel' hpow_dvd
    rw [← hm_eq]
    exact mul_dvd_mul h1 h2
  have hcop : Nat.Coprime p R := by
    refine Nat.Coprime.prod_right fun m hm => ?_
    have hm_icc := Finset.mem_Icc.mp (hS_sub (Finset.mem_of_mem_erase hm))
    have hm0 : m ≠ 0 := by omega
    have hpow_dvd : p ^ (m.factorization p) ∣ m :=
      (hp.pow_dvd_iff_le_factorization hm0).mpr le_rfl
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hpf
    have hsucc : p ^ (m.factorization p + 1) ∣ m := by
      have hmul : p ^ (m.factorization p) * p ∣ p ^ (m.factorization p) * f m :=
        mul_dvd_mul_left (p ^ (m.factorization p)) hpf
      have hm_eq : p ^ (m.factorization p) * f m = m := Nat.mul_div_cancel' hpow_dvd
      rw [← pow_succ, hm_eq] at hmul
      exact hmul
    have hle : m.factorization p + 1 ≤ m.factorization p :=
      (hp.pow_dvd_iff_le_factorization hm0).mp hsucc
    omega
  have hndvd : ¬ p ^ k ∣ M := by
    intro hpkM
    have hpk_eq : p ^ k = p ^ (k - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpk_eq] at hpkM
    have hpR : p ∣ R := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hpkM
    exact hp.coprime_iff_not_dvd.mp hcop hpR
  have hM_sum : ∑ m ∈ S, (M : ℚ) / m = (M : ℚ) := by
    calc ∑ m ∈ S, (M : ℚ) / m
        = ∑ m ∈ S, (M : ℚ) * ((1 : ℚ) / m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
      _ = (M : ℚ) * ∑ m ∈ S, (1 : ℚ) / m := by rw [← Finset.mul_sum]
      _ = (M : ℚ) := by rw [hS_sum, mul_one]
  have hsplit : (M : ℚ) / (p ^ k : ℕ) + ∑ m ∈ S.erase (p ^ k), (M : ℚ) / m = (M : ℚ) := by
    rw [Finset.add_sum_erase S (fun m : ℕ => (M : ℚ) / m) hnS, hM_sum]
  let K : ℕ := ∑ m ∈ S.erase (p ^ k), M / m
  have hK : ∑ m ∈ S.erase (p ^ k), (M : ℚ) / m = (K : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Nat.cast_div_charZero (hdvd m hm)]
  rw [hK] at hsplit
  have hpk_ne : ((p ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
  have hq : (M : ℚ) + (K : ℚ) * ((p ^ k : ℕ) : ℚ) = (M : ℚ) * ((p ^ k : ℕ) : ℚ) := by
    have h := congrArg (· * ((p ^ k : ℕ) : ℚ)) hsplit
    rw [add_mul, div_mul_cancel₀ _ hpk_ne] at h
    exact h
  have hnat : M + K * p ^ k = M * p ^ k := by exact_mod_cast hq
  have hdvd_pk : p ^ k ∣ M :=
    (Nat.dvd_add_left (dvd_mul_left (p ^ k) K)).mp (by rw [hnat]; exact dvd_mul_left (p ^ k) M)
  exact hndvd hdvd_pk

theorem erdos_292.variants.two_mul : ∀ n ∈ A, 1 < n → 2 * n ∈ A := by
  rintro n ⟨S, hS_sub, hnS, hS_sum⟩ hn
  have h1S : 1 ∉ S := one_not_mem_of_one_lt hnS hS_sum hn
  refine ⟨insert 2 (S.image (2 * ·)), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      have hsS := Finset.mem_Icc.mp (hS_sub hs)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, hnS, rfl⟩)
  · have h2_not_mem : 2 ∉ S.image (2 * ·) := by
      intro h2
      rcases Finset.mem_image.mp h2 with ⟨s, hs, hs2⟩
      have : s = 1 := by omega
      subst this
      exact h1S hs
    rw [Finset.sum_insert h2_not_mem]
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    have hsum2 : ∑ s ∈ S, (1 : ℚ) / ↑(2 * s) = (1 : ℚ) / 2 := by
      calc ∑ s ∈ S, (1 : ℚ) / ↑(2 * s)
          = ∑ s ∈ S, ((1 : ℚ) / 2) * ((1 : ℚ) / s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            push_cast
            ring
        _ = ((1 : ℚ) / 2) * ∑ s ∈ S, (1 : ℚ) / s := by rw [← Finset.mul_sum]
        _ = (1 : ℚ) / 2 := by rw [hS_sum, mul_one]
    rw [hsum2]
    norm_num

end Erdos292
