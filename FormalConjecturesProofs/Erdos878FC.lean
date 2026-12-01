module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

namespace Erdos878

/-- The function $f(n)=\sum_{p\mid n}p^{\lfloor\log_p n\rfloor}$. -/
noncomputable def f (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, p ^ Nat.log p n

open scoped Classical in
/-- The function $F(n)$ from Erdős Problem 878, with nontrivial terms $a_i \ge 2$. -/
noncomputable def F (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).powerset.filter fun A ↦
    A ⊆ Finset.Icc 2 n ∧
      (A : Set ℕ).Pairwise (fun a b ↦ Nat.Coprime a b) ∧
      ∀ a ∈ A, ∀ p, p.Prime → p ∣ a → p ∣ n).sup fun A ↦ ∑ a ∈ A, a

/-- The maximum of an arithmetic function on $\{0,\ldots,x\}$. -/
noncomputable def maxUpTo (g : ℕ → ℕ) (x : ℕ) : ℕ :=
  (Finset.range (x + 1)).sup g

private lemma pow_log_le_pow {b n k : ℕ} (hb : 1 < b) (h : n < b ^ (k + 1)) :
    b ^ Nat.log b n ≤ b ^ k := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.log_zero_right, pow_zero]
    exact Nat.one_le_pow k b (by omega)
  · exact Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hn h))

private lemma pow_log_two_le {n : ℕ} (hn : n ≤ 210) : 2 ^ Nat.log 2 n ≤ 128 :=
  pow_log_le_pow (k := 7) (by omega) (lt_of_le_of_lt hn (by norm_num))

private lemma pow_log_three_le {n : ℕ} (hn : n ≤ 210) : 3 ^ Nat.log 3 n ≤ 81 :=
  pow_log_le_pow (k := 4) (by omega) (lt_of_le_of_lt hn (by norm_num))

private lemma pow_log_five_le {n : ℕ} (hn : n ≤ 210) : 5 ^ Nat.log 5 n ≤ 125 :=
  pow_log_le_pow (k := 3) (by omega) (lt_of_le_of_lt hn (by norm_num))

private lemma pow_log_seven_le {n : ℕ} (hn : n ≤ 210) : 7 ^ Nat.log 7 n ≤ 49 :=
  pow_log_le_pow (k := 2) (by omega) (lt_of_le_of_lt hn (by norm_num))

private lemma pow_log_eleven_le {n : ℕ} (hn : n ≤ 210) : 11 ^ Nat.log 11 n ≤ 121 :=
  pow_log_le_pow (k := 2) (by omega) (lt_of_le_of_lt hn (by norm_num))

private lemma pow_log_thirteen_le {n : ℕ} (hn : n ≤ 210) : 13 ^ Nat.log 13 n ≤ 169 :=
  pow_log_le_pow (k := 2) (by omega) (lt_of_le_of_lt hn (by norm_num))

private lemma pow_log_thirteen_le_of_lt {n : ℕ} (hn : n < 169) : 13 ^ Nat.log 13 n ≤ 13 :=
  pow_log_le_pow (k := 1) (by omega) (lt_of_lt_of_le hn (by norm_num))

private lemma pow_log_le_128 {p n : ℕ} (hp : p.Prime) (hp128 : p ≤ 128) (hn : n ≤ 210)
    (h13 : p ≠ 13 ∨ n < 169) : p ^ Nat.log p n ≤ 128 := by
  by_cases h15 : 15 ≤ p
  · have hlt : n < p ^ (1 + 1) := by
      calc n ≤ 210 := hn
        _ < 15 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left h15 2
    calc p ^ Nat.log p n ≤ p ^ 1 := pow_log_le_pow (by omega) hlt
      _ = p := pow_one p
      _ ≤ 128 := hp128
  · interval_cases p
    all_goals try (exfalso; revert hp; decide)
    · exact pow_log_two_le hn
    · exact le_trans (pow_log_three_le hn) (by norm_num)
    · exact le_trans (pow_log_five_le hn) (by norm_num)
    · exact le_trans (pow_log_seven_le hn) (by norm_num)
    · exact le_trans (pow_log_eleven_le hn) (by norm_num)
    · rcases h13 with hne | hlt
      · exact absurd rfl hne
      · exact le_trans (pow_log_thirteen_le_of_lt hlt) (by norm_num)

private lemma mem_primeFactors_le_105 {n p : ℕ} (hn0 : n ≠ 0) (hn : n ≤ 210)
    (hcard : 2 ≤ n.primeFactors.card) (hp : p ∈ n.primeFactors) : p ≤ 105 := by
  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < n.primeFactors.card) p
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr (Ne.symm hqp)
  have hmul : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpdvd hqdvd
  have hle : p * q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hmul
  have hq2 : 2 ≤ q := hq'.two_le
  have : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
  omega

private lemma primeFactors_subset_2357 {n : ℕ} (hn0 : n ≠ 0) (hn : n ≤ 210)
    (hcard : 4 ≤ n.primeFactors.card) : n.primeFactors ⊆ {2, 3, 5, 7} := by
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ 210 :=
    le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n)) hn
  have hone : ∀ p ∈ n.primeFactors, 1 ≤ p :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e := T.orderEmbOfFin hTcard
  set a := e 0
  set b := e 1
  set c := e 2
  set d := e 3
  have hab : a < b := e.strictMono (by decide)
  have hbc : b < c := e.strictMono (by decide)
  have hcd : c < d := e.strictMono (by decide)
  have haS : a ∈ n.primeFactors := hTS (T.orderEmbOfFin_mem hTcard 0)
  have hbS : b ∈ n.primeFactors := hTS (T.orderEmbOfFin_mem hTcard 1)
  have hcS : c ∈ n.primeFactors := hTS (T.orderEmbOfFin_mem hTcard 2)
  have hdS : d ∈ n.primeFactors := hTS (T.orderEmbOfFin_mem hTcard 3)
  have haP : a.Prime := Nat.prime_of_mem_primeFactors haS
  have hbP : b.Prime := Nat.prime_of_mem_primeFactors hbS
  have hcP : c.Prime := Nat.prime_of_mem_primeFactors hcS
  have hdP : d.Prime := Nat.prime_of_mem_primeFactors hdS
  have habcd_sub : ({a, b, c, d} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have habcd_prod : a * b * c * d ≤ 210 := by
    have h1 : ∏ p ∈ ({a, b, c, d} : Finset ℕ), p ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod_of_subset_of_one_le habcd_sub (fun p hp _ => hone p hp)
    have h2 : ∏ p ∈ ({a, b, c, d} : Finset ℕ), p = a * (b * (c * d)) := by
      rw [Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega),
          Finset.prod_singleton]
    linarith [h1, hprod_le, show a * b * c * d = a * (b * (c * d)) by ring]
  have ha2 : 2 ≤ a := haP.two_le
  have hb3 : 3 ≤ b := by omega
  have hc5 : 5 ≤ c := by
    have hc4 : c ≠ 4 := fun h => by rw [h] at hcP; norm_num at hcP
    omega
  have hd7 : 7 ≤ d := by
    have hd6 : d ≠ 6 := fun h => by rw [h] at hdP; norm_num at hdP
    omega
  have hd_le7 : d ≤ 7 := by
    by_contra h
    have hd8 : 8 ≤ d := by omega
    have : 2 * 3 * 5 * 8 ≤ a * b * c * d := by gcongr
    omega
  have hc_ne6 : c ≠ 6 := fun h => by rw [h] at hcP; norm_num at hcP
  have hb_ne4 : b ≠ 4 := fun h => by rw [h] at hbP; norm_num at hbP
  have ha_eq : a = 2 := by omega
  have hb_eq : b = 3 := by omega
  have hc_eq : c = 5 := by omega
  have hd_eq : d = 7 := by omega
  have h2357_sub : ({2, 3, 5, 7} : Finset ℕ) ⊆ n.primeFactors := by
    simpa [ha_eq, hb_eq, hc_eq, hd_eq] using habcd_sub
  intro r hr
  by_contra hr_not
  have hins_sub : insert r ({2, 3, 5, 7} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hr h2357_sub
  have hins_le : ∏ p ∈ insert r ({2, 3, 5, 7} : Finset ℕ), p ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le hins_sub (fun p hp _ => hone p hp)
  rw [Finset.prod_insert hr_not] at hins_le
  have hprod2357 : ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), p = 210 := by decide
  have hr2 : 2 ≤ r := (Nat.prime_of_mem_primeFactors hr).two_le
  rw [hprod2357] at hins_le
  omega

private lemma f_le_401_of_mul_13 {n : ℕ} (hn169 : 169 ≤ n) (hn : n ≤ 210) (hdvd : 13 ∣ n) :
    f n ≤ 401 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk1 : 13 ≤ k := by omega
  have hk2 : k ≤ 16 := by omega
  interval_cases k
  · have hsub : (13 * 13).primeFactors ⊆ {13} := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have h13 : p ∣ 13 := hp.1.dvd_of_dvd_pow (by simpa [sq] using hp.2.1 : p ∣ 13 ^ 2)
      simp [(Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp h13]
    calc f (13 * 13)
        ≤ ∑ p ∈ ({13} : Finset ℕ), p ^ Nat.log p (13 * 13) :=
          Finset.sum_le_sum_of_subset hsub
      _ = 13 ^ Nat.log 13 (13 * 13) := by simp
      _ ≤ 169 := pow_log_thirteen_le hn
      _ ≤ 401 := by omega
  · have hsub : (13 * 14).primeFactors ⊆ {2, 7, 13} := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hmul : p ∣ 2 * (7 * 13) := by simpa using hp.2.1
      rcases hp.1.dvd_mul.mp hmul with h2 | h713
      · simp [(Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp h2]
      · rcases hp.1.dvd_mul.mp h713 with h7 | h13
        · simp [(Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp h7]
        · simp [(Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp h13]
    calc f (13 * 14)
        ≤ ∑ p ∈ ({2, 7, 13} : Finset ℕ), p ^ Nat.log p (13 * 14) :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ Nat.log 2 (13 * 14) + 7 ^ Nat.log 7 (13 * 14) + 13 ^ Nat.log 13 (13 * 14) := by
          simp [add_assoc]
      _ ≤ 128 + 49 + 169 := by
          gcongr
          · exact pow_log_two_le hn
          · exact pow_log_seven_le hn
          · exact pow_log_thirteen_le hn
      _ ≤ 401 := by omega
  · have hsub : (13 * 15).primeFactors ⊆ {3, 5, 13} := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hmul : p ∣ 3 * (5 * 13) := by simpa using hp.2.1
      rcases hp.1.dvd_mul.mp hmul with h3 | h513
      · simp [(Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp h3]
      · rcases hp.1.dvd_mul.mp h513 with h5 | h13
        · simp [(Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp h5]
        · simp [(Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp h13]
    calc f (13 * 15)
        ≤ ∑ p ∈ ({3, 5, 13} : Finset ℕ), p ^ Nat.log p (13 * 15) :=
          Finset.sum_le_sum_of_subset hsub
      _ = 3 ^ Nat.log 3 (13 * 15) + 5 ^ Nat.log 5 (13 * 15) + 13 ^ Nat.log 13 (13 * 15) := by
          simp [add_assoc]
      _ ≤ 81 + 125 + 169 := by
          gcongr
          · exact pow_log_three_le hn
          · exact pow_log_five_le hn
          · exact pow_log_thirteen_le hn
      _ ≤ 401 := by omega
  · have hsub : (13 * 16).primeFactors ⊆ {2, 13} := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hmul : p ∣ 2 ^ 4 * 13 := by simpa using hp.2.1
      rcases hp.1.dvd_mul.mp hmul with h2 | h13
      · have h2' : p ∣ 2 := hp.1.dvd_of_dvd_pow h2
        simp [(Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp h2']
      · simp [(Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).mp h13]
    calc f (13 * 16)
        ≤ ∑ p ∈ ({2, 13} : Finset ℕ), p ^ Nat.log p (13 * 16) :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ Nat.log 2 (13 * 16) + 13 ^ Nat.log 13 (13 * 16) := by simp
      _ ≤ 128 + 169 := by
          gcongr
          · exact pow_log_two_le hn
          · exact pow_log_thirteen_le hn
      _ ≤ 401 := by omega

private lemma f_le_401 {n : ℕ} (hn : n ≤ 210) : f n ≤ 401 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [f]
  by_cases h13 : 13 ∈ n.primeFactors ∧ 169 ≤ n
  · exact f_le_401_of_mul_13 h13.2 hn (Nat.dvd_of_mem_primeFactors h13.1)
  have h13' : 13 ∉ n.primeFactors ∨ n < 169 := by
    by_cases hm : 13 ∈ n.primeFactors
    · right
      have hlt : ¬ 169 ≤ n := fun hge => h13 ⟨hm, hge⟩
      omega
    · left; exact hm
  by_cases hc1 : n.primeFactors.card ≤ 1
  · calc f n = ∑ p ∈ n.primeFactors, p ^ Nat.log p n := rfl
      _ ≤ ∑ _p ∈ n.primeFactors, 210 := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact le_trans (Nat.pow_log_le_self p hn0) hn
      _ = n.primeFactors.card * 210 := by simp
      _ ≤ 401 := by omega
  by_cases hc3 : n.primeFactors.card ≤ 3
  · have hc2 : 2 ≤ n.primeFactors.card := by omega
    calc f n = ∑ p ∈ n.primeFactors, p ^ Nat.log p n := rfl
      _ ≤ ∑ _p ∈ n.primeFactors, 128 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp105 : p ≤ 105 := mem_primeFactors_le_105 hn0 hn hc2 hp
          have hp13 : p ≠ 13 ∨ n < 169 := by
            rcases h13' with hnot | hlt
            · left; intro heq; exact hnot (heq ▸ hp)
            · right; exact hlt
          exact pow_log_le_128 (Nat.prime_of_mem_primeFactors hp) (by omega) hn hp13
      _ = n.primeFactors.card * 128 := by simp
      _ ≤ 401 := by omega
  · have hc4 : 4 ≤ n.primeFactors.card := by omega
    have hsub : n.primeFactors ⊆ {2, 3, 5, 7} := primeFactors_subset_2357 hn0 hn hc4
    calc f n ≤ ∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), p ^ Nat.log p n :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ Nat.log 2 n + 3 ^ Nat.log 3 n + 5 ^ Nat.log 5 n + 7 ^ Nat.log 7 n := by
          simp [add_assoc]
      _ ≤ 128 + 81 + 125 + 49 := by
          gcongr
          · exact pow_log_two_le hn
          · exact pow_log_three_le hn
          · exact pow_log_five_le hn
          · exact pow_log_seven_le hn
      _ ≤ 401 := by omega

private lemma maxUpTo_f_210_le : maxUpTo f 210 ≤ 401 := by
  unfold maxUpTo
  refine Finset.sup_le fun n hn => ?_
  rw [Finset.mem_range] at hn
  exact f_le_401 (by omega)

open scoped Classical in
private lemma le_F_210 : 402 ≤ F 210 := by
  unfold F
  let A : Finset ℕ := {196, 81, 125}
  have hsum : ∑ a ∈ A, a = 402 := by decide
  rw [← hsum]
  apply Finset.le_sup (f := fun A ↦ ∑ a ∈ A, a)
  rw [Finset.mem_filter, Finset.mem_powerset]
  have hsub : A ⊆ Finset.Icc 2 210 := by decide
  refine ⟨hsub, hsub, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | decide
  · intro a ha p hp hpa
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hp.dvd_of_dvd_pow (dvd_trans hpa (by norm_num : 196 ∣ 210 ^ 2))
    · exact hp.dvd_of_dvd_pow (dvd_trans hpa (by norm_num : 81 ∣ 210 ^ 4))
    · exact hp.dvd_of_dvd_pow (dvd_trans hpa (by norm_num : 125 ∣ 210 ^ 3))

private lemma le_maxUpTo_F_210 : 402 ≤ maxUpTo F 210 := by
  unfold maxUpTo
  exact le_trans le_F_210 (Finset.le_sup (f := F) (Finset.mem_range.mpr (by omega)))

/-- Is it true that, for all $x$, $\max_{n\le x}f(n)=\max_{n\le x}F(n)$?
Barreto noted that this is false at $x=210$. -/
theorem erdos_878.parts.iii_all :
    ¬ ∀ x : ℕ, maxUpTo f x = maxUpTo F x := by
  intro h
  have h210 := h 210
  have hle := maxUpTo_f_210_le
  have hge := le_maxUpTo_F_210
  omega

end Erdos878
