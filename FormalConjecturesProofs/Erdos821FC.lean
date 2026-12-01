module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

@[expose] public section

open Nat Filter

namespace Erdos821

noncomputable def g (n : ℕ) : ℕ :=
  { m : ℕ | totient m = n }.ncard

/-- For `n > 0`, every `m` with `φ m = n` satisfies `m ≤ n * (n + 1) ^ (n + 2)`. -/
lemma le_of_totient_eq {m n : ℕ} (hn : 0 < n) (h : φ m = n) :
    m ≤ n * (n + 1) ^ (n + 2) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at h; omega
    · exact h0
  have hp : ∀ p ∈ m.primeFactors, p ≤ n + 1 := by
    intro p hpm
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    have h1 : φ p ∣ φ m := Nat.totient_dvd_of_dvd hpd
    rw [Nat.totient_prime hpp, h] at h1
    have := Nat.le_of_dvd hn h1
    omega
  have hsub : m.primeFactors ⊆ Finset.range (n + 2) := by
    intro p hpm
    have := hp p hpm
    rw [Finset.mem_range]; omega
  have hcard : m.primeFactors.card ≤ n + 2 := by
    simpa using Finset.card_le_card hsub
  have key := Nat.totient_mul_prod_primeFactors m
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hpm
    have := (Nat.prime_of_mem_primeFactors hpm).two_le
    omega
  have hprod : ∏ p ∈ m.primeFactors, p ≤ (n + 1) ^ (n + 2) := by
    calc ∏ p ∈ m.primeFactors, p ≤ (n + 1) ^ m.primeFactors.card :=
          Finset.prod_le_pow_card _ _ _ hp
      _ ≤ (n + 1) ^ (n + 2) := Nat.pow_le_pow_right (by omega) hcard
  calc m ≤ m * ∏ p ∈ m.primeFactors, (p - 1) := Nat.le_mul_of_pos_right m hpos
    _ = φ m * ∏ p ∈ m.primeFactors, p := key.symm
    _ = n * ∏ p ∈ m.primeFactors, p := by rw [h]
    _ ≤ n * (n + 1) ^ (n + 2) := Nat.mul_le_mul_left n hprod

lemma finite_totient_eq {n : ℕ} (hn : 0 < n) : { m : ℕ | φ m = n }.Finite := by
  apply (Set.finite_Iic (n * (n + 1) ^ (n + 2))).subset
  intro m hm
  exact le_of_totient_eq hn hm

/-- Totient of a product of distinct primes. -/
lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    φ (∏ q ∈ S, q) = ∏ q ∈ S, (q - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hap : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hap (hs q hq)).mpr (fun h => ha (h ▸ hq))
    rw [Nat.totient_mul hcop, Nat.totient_prime hap, ih hs]

lemma totient_mul_of_dvd {K B : ℕ} (hK : 0 < K) (hB : B ∣ K) :
    φ (K * B) = B * φ K := by
  have hBpos : 0 < B := Nat.pos_of_dvd_of_pos hB hK
  have h := Nat.totient_gcd_mul_totient_mul K B
  rw [Nat.gcd_eq_right hB] at h
  have hφB : 0 < φ B := Nat.totient_pos.mpr hBpos
  apply Nat.eq_of_mul_eq_mul_left hφB
  rw [h]; ring

/-- Existence of `k` primes above `N`, none dividing `q - 1` for another one. -/
lemma exists_primes (N : ℕ) (hN : 2 ≤ N) : ∀ k : ℕ, ∃ Q : Finset ℕ, Q.card = k ∧
    (∀ q ∈ Q, q.Prime ∧ N < q) ∧ (∀ p ∈ Q, ∀ q ∈ Q, ¬ p ∣ q - 1) := by
  intro k
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨Q, hcard, hprime, hnd⟩ := ih
    set P := ∏ q ∈ Q, q with hP
    have hPpos : 0 < P := by
      apply Finset.prod_pos
      intro q hq
      exact (hprime q hq).1.pos
    have hcop : Nat.Coprime 2 P := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes Nat.prime_two (hprime q hq).1).mpr (by
        have := (hprime q hq).2; omega)
    obtain ⟨r, hr, hrp, hrmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (P + N) hPpos.ne' hcop
    have hqP : ∀ q ∈ Q, q ≤ P := fun q hq =>
      Nat.le_of_dvd hPpos (Finset.dvd_prod_of_mem _ hq)
    have hrQ : r ∉ Q := by
      intro hrQ
      have := hqP r hrQ
      omega
    refine ⟨insert r Q, by rw [Finset.card_insert_of_notMem hrQ, hcard], ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with h | h
      · subst h; exact ⟨hrp, by omega⟩
      · exact hprime q h
    · intro p hp q hq
      rcases Finset.mem_insert.mp hp with h1 | h1 <;>
        rcases Finset.mem_insert.mp hq with h2 | h2
      · -- p = r, q = r
        subst h1; subst h2
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      · -- p = r, q ∈ Q
        subst h1
        intro hd
        have hq2 := (hprime q h2).2
        have hqle := hqP q h2
        have := Nat.le_of_dvd (by omega) hd
        omega
      · -- p ∈ Q, q = r
        rw [h2]
        intro hd
        have hp2 := (hprime p h1).2
        have hpP : p ∣ P := Finset.dvd_prod_of_mem _ h1
        have hmod : r ≡ 2 [MOD p] := Nat.ModEq.of_dvd hpP hrmod
        have hmod' : r % p = 2 := by
          rw [Nat.ModEq] at hmod
          rw [hmod]; exact Nat.mod_eq_of_lt (by omega)
        have hdm := Nat.div_add_mod r p
        have heq : r - 1 = p * (r / p) + 1 := by omega
        rw [heq] at hd
        have h1' : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p (r / p))).mp hd
        have := Nat.le_of_dvd (by norm_num) h1'
        omega
      · exact hnd p h1 q h2

/-- The core combinatorial statement: arbitrarily large `n` with `g n ≥ M`. -/
lemma exists_large (M N₀ : ℕ) : ∃ n ≥ N₀, M ≤ g n := by
  obtain ⟨Q, hcard, hprime, hnd⟩ := exists_primes (max N₀ 2) (le_max_right _ _) (M + 1)
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hprime q hq).1
  have hQgt : ∀ q ∈ Q, max N₀ 2 < q := fun q hq => (hprime q hq).2
  set K := ∏ q ∈ Q, (q - 1) with hK
  have hKpos : 0 < K := by
    apply Finset.prod_pos
    intro q hq
    have := hQgt q hq
    omega
  have hφK : 0 < φ K := Nat.totient_pos.mpr hKpos
  set n := K * φ K with hn
  have hcopK : ∀ q ∈ Q, Nat.Coprime q K := by
    intro q hq
    apply Nat.Coprime.prod_right
    intro r hr
    exact ((hQp q hq).coprime_iff_not_dvd).mpr (hnd q hq r hr)
  let m : Finset ℕ → ℕ := fun S => (∏ q ∈ S, q) * (K * ∏ q ∈ Q \ S, (q - 1))
  have hBK : ∀ S : Finset ℕ, (∏ q ∈ Q \ S, (q - 1)) ∣ K := fun S =>
    Finset.prod_dvd_prod_of_subset (Q \ S) Q (fun q => q - 1) Finset.sdiff_subset
  have hcopKB : ∀ S : Finset ℕ, ∀ q ∈ Q, Nat.Coprime q (K * ∏ q ∈ Q \ S, (q - 1)) := by
    intro S q hq
    exact Nat.Coprime.mul_right (hcopK q hq) ((hcopK q hq).coprime_dvd_right (hBK S))
  have htot : ∀ S ∈ Q.powerset, φ (m S) = n := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hcop : Nat.Coprime (∏ q ∈ S, q) (K * ∏ q ∈ Q \ S, (q - 1)) := by
      apply Nat.Coprime.prod_left
      intro q hq
      exact hcopKB S q (hS hq)
    simp only [m]
    rw [Nat.totient_mul hcop, totient_prod_primes S (fun q hq => hQp q (hS hq)),
      totient_mul_of_dvd hKpos (hBK S), ← mul_assoc, mul_comm (∏ q ∈ S, (q - 1)),
      Finset.prod_sdiff hS]
  have hdvd : ∀ S ⊆ Q, ∀ q ∈ Q, q ∣ m S ↔ q ∈ S := by
    intro S hS q hq
    constructor
    · intro hd
      by_contra hqS
      have hcA : Nat.Coprime q (∏ r ∈ S, r) := by
        apply Nat.Coprime.prod_right
        intro r hr
        exact (Nat.coprime_primes (hQp q hq) (hQp r (hS hr))).mpr
          (fun h => hqS (h ▸ hr))
      have hc : Nat.Coprime q (m S) := Nat.Coprime.mul_right hcA (hcopKB S q hq)
      exact ((hQp q hq).coprime_iff_not_dvd).mp hc hd
    · intro hqS
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hqS) _
  have hinj : Set.InjOn m (Q.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hS₁ hS₂
    ext x
    constructor
    · intro hx
      have hxQ := hS₁ hx
      exact (hdvd S₂ hS₂ x hxQ).mp (heq ▸ (hdvd S₁ hS₁ x hxQ).mpr hx)
    · intro hx
      have hxQ := hS₂ hx
      exact (hdvd S₁ hS₁ x hxQ).mp (heq.symm ▸ (hdvd S₂ hS₂ x hxQ).mpr hx)
  have hcardI : (Q.powerset.image m).card = 2 ^ (M + 1) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, hcard]
  have hnpos : 0 < n := Nat.mul_pos hKpos hφK
  have hsubset : ((Q.powerset.image m : Finset ℕ) : Set ℕ) ⊆ { x : ℕ | φ x = n } := by
    intro x hx
    rw [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨S, hS, rfl⟩ := hx
    exact htot S hS
  have hg : 2 ^ (M + 1) ≤ g n := by
    rw [← hcardI, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsubset (finite_totient_eq hnpos)
  refine ⟨n, ?_, ?_⟩
  · have hne : Q.Nonempty := by
      rw [← Finset.card_pos, hcard]; omega
    obtain ⟨q, hq⟩ := hne
    have hqK : q - 1 ∣ K := Finset.dvd_prod_of_mem (fun q => q - 1) hq
    have h1 := Nat.le_of_dvd hKpos hqK
    have h2 := hQgt q hq
    have h3 : K ≤ n := Nat.le_mul_of_pos_right K hφK
    omega
  · have := Nat.lt_two_pow_self (n := M + 1)
    omega

theorem erdos_821.variants.pillai :
    atTop.limsup (fun n : ℕ ↦ (g n : EReal)) = ⊤ := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine iInf_eq_top.mpr fun N => ?_
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc => ?_)
  obtain ⟨M, hM⟩ := exists_nat_gt c.toReal
  have hcM : c < (M : EReal) := by
    calc c ≤ (c.toReal : EReal) := EReal.le_coe_toReal hc.ne
      _ < ((M : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hM
      _ = (M : EReal) := by simp
  obtain ⟨n, hn, hgn⟩ := exists_large M N
  calc c < (M : EReal) := hcM
    _ ≤ (g n : EReal) := by exact_mod_cast hgn
    _ ≤ ⨆ i ≥ N, (g i : EReal) := le_iSup₂_of_le n hn le_rfl

end Erdos821
