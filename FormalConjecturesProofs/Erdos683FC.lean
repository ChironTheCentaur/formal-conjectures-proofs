module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic

/-!
# Erdős Problem 683: the Sylvester–Schur theorem

For `0 < k` and `2 * k ≤ n`, the binomial coefficient `n.choose k` has a prime factor `p > k`.

Proof outline (Erdős 1934). Suppose every prime factor of `C = n.choose k` is at most `k`.
* Legendre/Kummer: `p ^ v_p(C) ≤ n`, and `v_p(C) < j` when `n < p ^ j`.
* Lower bound: `4 ^ k * n ^ k ≤ (2k+1) * (2k)^k * C`.
* Upper bound: `C ≤ n ^ π(B) * 4 ^ (M * (j - 1))` (primes `≤ B` contribute at most `n`,
  larger primes at most `p ^ (j - 1)`, and `primorial M ≤ 4 ^ M`).
* For `n ^ 2 ≥ k ^ 3` and `k ≥ 30` these clash via `3 π(k) ≤ k + 9`.
* For `k ≥ 3136` and `n ^ 2 < k ^ 3` they clash in three ranges of `n / k`.
* For `30 ≤ k < 3136`, `n ^ 2 < k ^ 3`, a verified chain of primes puts a prime in `(n - k, n]`.
* For `k < 30` an explicit bound on `n` plus a kernel-checked table finish the proof.
-/

@[expose] public section


namespace Erdos683

/--
Let $P(n, k)$ be the largest prime factor of $\binom{n}{k}$.
-/
def P (n k : ℕ) : ℕ := (n.choose k).primeFactors.sup id

def tdAux (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if q < d * d then true else if q % d = 0 then false else tdAux q fuel (d + 1)

def isPrimeB (q : ℕ) : Bool := decide (2 ≤ q) && tdAux q q 2

theorem tdAux_spec (q : ℕ) :
    ∀ fuel d, tdAux q fuel d = true → ∀ m, d ≤ m → m * m ≤ q → ¬ m ∣ q := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [tdAux] at h
  | succ f ih =>
    intro d h m hdm hmq
    unfold tdAux at h
    split_ifs at h with h1 h2
    · exact absurd (lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul hdm hdm) hmq)) (lt_irrefl _)
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
      · exact ih (d + 1) h m hlt hmq

theorem isPrimeB_spec {q : ℕ} (h : isPrimeB q = true) : q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h.1, fun m hm hms => tdAux_spec q q 2 h.2 m hm (Nat.le_sqrt.1 hms)⟩

def chainOK : List ℕ → Bool
  | a :: b :: rest => decide ((b - a) ^ 3 ≤ a ^ 2) && decide (a < b) && chainOK (b :: rest)
  | _ => true

theorem chain_spec (k n : ℕ) (hnk : n ^ 2 < k ^ 3) :
    ∀ (L : List ℕ) (a : ℕ), chainOK (a :: L) = true → a ≤ n → (∃ b ∈ a :: L, n < b) →
      ∃ q ∈ a :: L, q ≤ n ∧ n < q + k := by
  intro L
  induction L with
  | nil =>
    intro a _ han hb
    obtain ⟨b, hb, hnb⟩ := hb
    simp only [List.mem_singleton] at hb
    omega
  | cons b rest ih =>
    intro a hc han hb
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hgap, hab⟩, hrest⟩ := hc
    by_cases hnb : n < b
    · refine ⟨a, List.mem_cons_self, han, ?_⟩
      have h1 : n - a < b - a := by omega
      have h2 : (n - a) ^ 3 < k ^ 3 := by
        calc (n - a) ^ 3 < (b - a) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
          _ ≤ a ^ 2 := hgap
          _ ≤ n ^ 2 := Nat.pow_le_pow_left han 2
          _ < k ^ 3 := hnk
      have h3 : n - a < k := by
        by_contra h; push Not at h
        exact absurd (Nat.pow_le_pow_left h 3) (not_le.2 h2)
      omega
    · push Not at hnb
      obtain ⟨c, hc, hnc⟩ := hb
      have hc' : c ∈ b :: rest := by
        rcases List.mem_cons.1 hc with rfl | h
        · omega
        · exact h
      obtain ⟨q, hq, h⟩ := ih b hrest hnb ⟨c, hc', hnc⟩
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

def chainTail : List ℕ := [73, 89, 107, 127, 151, 179, 199, 233, 269, 307, 349, 397, 449, 503,
  563, 631, 701, 773, 857, 947, 1039, 1129, 1237, 1327, 1447, 1571, 1699, 1831, 1979, 2131, 2293,
  2459, 2633, 2819, 3011, 3217, 3433, 3659, 3889, 4133, 4373, 4639, 4909, 5197, 5483, 5791, 6113,
  6427, 6763, 7109, 7477, 7853, 8243, 8647, 9067, 9497, 9941, 10399, 10867, 11353, 11839, 12347,
  12853, 13399, 13963, 14537, 15131, 15739, 16363, 16993, 17627, 18301, 18979, 19687, 20411, 21157,
  21911, 22691, 23473, 24281, 25117, 25969, 26839, 27733, 28649, 29581, 30529, 31489, 32479, 33493,
  34519, 35573, 36653, 37747, 38867, 40013, 41179, 42359, 43573, 44809, 46061, 47339, 48647, 49957,
  51307, 52673, 54059, 55487, 56941, 58417, 59921, 61441, 62989, 64567, 66173, 67807, 69467, 71153,
  72869, 74611, 76379, 78179, 79999, 81853, 83737, 85643, 87583, 89533, 91529, 93559, 95617, 97687,
  99793, 101939, 104119, 106331, 108571, 110821, 113123, 115459, 117811, 120209, 122611, 125063,
  127549, 130079, 132637, 135221, 137849, 140477, 143177, 145903, 148669, 151471, 154303, 157177,
  160087, 163027, 165983, 169003, 172049, 175141, 178261]

theorem theChain_ok : chainOK (59 :: chainTail) = true := by decide +kernel

theorem theChain_prime : (59 :: chainTail).all isPrimeB = true := by decide +kernel

def red (f : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if Nat.gcd m f = 1 then m else red f fuel (m / Nat.gcd m f)

theorem red_dvd (f : ℕ) : ∀ fuel m, red f fuel m ∣ m := by
  intro fuel
  induction fuel with
  | zero => intro m; exact dvd_refl m
  | succ f' ih =>
    intro m
    unfold red
    split_ifs
    · exact dvd_refl m
    · exact (ih _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m f))

def hasBig (k m : ℕ) : Bool :=
  decide (1 < red (Nat.factorial k) 20 m) && decide (Nat.gcd (red (Nat.factorial k) 20 m) (Nat.factorial k) = 1)

theorem hasBig_spec {k m : ℕ} (h : hasBig k m = true) : ∃ p, p.Prime ∧ p ∣ m ∧ k < p := by
  simp only [hasBig, Bool.and_eq_true, decide_eq_true_eq] at h
  set r := red (Nat.factorial k) 20 m with hr
  have hp : r.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨r.minFac, hp, (Nat.minFac_dvd r).trans (red_dvd _ _ _), ?_⟩
  by_contra hle; push Not at hle
  have h1 : r.minFac ∣ Nat.factorial k := Nat.dvd_factorial (Nat.minFac_pos r) hle
  have h2 : r.minFac ∣ Nat.gcd r (Nat.factorial k) := Nat.dvd_gcd (Nat.minFac_dvd r) h1
  rw [h.2] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

def smallOK : Bool :=
  (List.range 30).all fun k => decide (k < 3) ||
    (List.range 410).all fun n => decide (n < 2 * k) ||
      (List.range k).any fun i => hasBig k (n - i)

theorem smallOK_eq : smallOK = true := by decide +kernel


theorem small_spec (k n : ℕ) (h3 : 3 ≤ k) (h30 : k < 30) (h2 : 2 * k ≤ n) (hn : n < 410) :
    ∃ i < k, hasBig k (n - i) = true := by
  have h := smallOK_eq
  simp only [smallOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h
  rcases h k h30 with h' | h'
  · omega
  · rcases h' n hn with h'' | ⟨i, hi, hb⟩
    · omega
    · exact ⟨i, hi, hb⟩

/-! ### Divisibility from a window element -/

theorem dvd_descFactorial_of_mem {n m : ℕ} :
    ∀ k, n - k < m → m ≤ n → m ∣ n.descFactorial k := by
  intro k
  induction k with
  | zero => intro h1 h2; omega
  | succ j ih =>
    intro h1 h2
    rw [Nat.descFactorial_succ]
    by_cases hm : m = n - j
    · rw [hm]; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega) h2) _

theorem prime_dvd_choose_of_window {n k m p : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hkp : k < p)
    (h1 : n - k < m) (h2 : m ≤ n) : p ∣ n.choose k := by
  have h : p ∣ Nat.factorial k * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact hpm.trans (dvd_descFactorial_of_mem k h1 h2)
  rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
  · exact absurd ((hp.dvd_factorial).1 h') (not_le.2 hkp)
  · exact h'

/-! ### Lower bound -/

theorem descFactorial_mul_le {a b : ℕ} (hab : a ≤ b) :
    ∀ j, j ≤ a → b ^ j * a.descFactorial j ≤ a ^ j * b.descFactorial j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hja
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have ih' := ih (by omega)
    have key : b * (a - j) ≤ a * (b - j) := by
      have h3 : j * a ≤ j * b := Nat.mul_le_mul_left j hab
      have hjb : j ≤ b := by omega
      zify [show j ≤ a by omega, hjb] at h3 ⊢
      nlinarith
    calc b ^ j * b * ((a - j) * a.descFactorial j)
        = (b * (a - j)) * (b ^ j * a.descFactorial j) := by ring
      _ ≤ (a * (b - j)) * (a ^ j * b.descFactorial j) := Nat.mul_le_mul key ih'
      _ = a ^ j * a * ((b - j) * b.descFactorial j) := by ring

theorem lower_bound {n k : ℕ} (h : 2 * k ≤ n) :
    4 ^ k * n ^ k ≤ (2 * k + 1) * (2 * k) ^ k * n.choose k := by
  have h1 := descFactorial_mul_le h k (by omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : n ^ k * (2 * k).choose k ≤ (2 * k) ^ k * n.choose k := by
    have hf := Nat.factorial_pos k
    have : k.factorial * (n ^ k * (2 * k).choose k) ≤ k.factorial * ((2 * k) ^ k * n.choose k) := by
      calc k.factorial * (n ^ k * (2 * k).choose k)
          = n ^ k * (k.factorial * (2 * k).choose k) := by ring
        _ ≤ (2 * k) ^ k * (k.factorial * n.choose k) := h1
        _ = k.factorial * ((2 * k) ^ k * n.choose k) := by ring
    exact Nat.le_of_mul_le_mul_left this hf
  have h3 : 4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := by
    have := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
    rwa [Nat.centralBinom_eq_two_mul_choose] at this
  calc 4 ^ k * n ^ k ≤ (2 * k + 1) * (2 * k).choose k * n ^ k := Nat.mul_le_mul_right _ h3
    _ = (2 * k + 1) * (n ^ k * (2 * k).choose k) := by ring
    _ ≤ (2 * k + 1) * ((2 * k) ^ k * n.choose k) := Nat.mul_le_mul_left _ h2
    _ = (2 * k + 1) * (2 * k) ^ k * n.choose k := by ring

/-! ### Generic upper bound -/

theorem upper_gen {n k M B j : ℕ} (hkn : k ≤ n) (hn : 0 < n)
    (hM : ∀ p, p.Prime → p ∣ n.choose k → p ≤ M)
    (hj : ∀ p, p.Prime → B < p → p ≤ M → n < p ^ j) :
    n.choose k ≤ n ^ Nat.primeCounting B * 4 ^ (M * (j - 1)) := by
  set C := n.choose k with hC
  have hC0 : C ≠ 0 := (Nat.choose_pos hkn).ne'
  set S := (Finset.range (M + 1)).filter Nat.Prime with hS
  have hprod : C = ∏ p ∈ S, p ^ C.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hC0]
    rw [Finsupp.prod]
    apply Finset.prod_subset
    · intro p hp
      rw [Nat.support_factorization] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      simp only [hS, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hM p hpp hpd), hpp⟩
    · intro p _ hp
      simp only [Finsupp.mem_support_iff, not_not] at hp
      simp [hp]
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ B)]
  apply Nat.mul_le_mul
  · calc ∏ p ∈ S.filter (· ≤ B), p ^ C.factorization p
        ≤ ∏ p ∈ S.filter (· ≤ B), n :=
          Finset.prod_le_prod (fun p _ => Nat.pow_factorization_choose_le hn)
      _ = n ^ (S.filter (· ≤ B)).card := Finset.prod_const n
      _ ≤ n ^ Nat.primeCounting B := by
        apply Nat.pow_le_pow_right hn
        rw [Nat.primeCounting_eq_primeCounting'_succ, ← Nat.primesBelow_card_eq_primeCounting']
        apply Finset.card_le_card
        intro p hp
        simp only [hS, Finset.mem_filter, Finset.mem_range] at hp
        simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hp.1.2⟩
  · calc ∏ p ∈ S.filter (fun p => ¬ p ≤ B), p ^ C.factorization p
        ≤ ∏ p ∈ S.filter (fun p => ¬ p ≤ B), p ^ (j - 1) := by
          apply Finset.prod_le_prod
          intro p hp
          simp only [hS, Finset.mem_filter, Finset.mem_range] at hp
          obtain ⟨⟨hpM, hpp⟩, hpB⟩ := hp
          apply Nat.pow_le_pow_right hpp.pos
          have h1 : p ^ C.factorization p ≤ n := Nat.pow_factorization_choose_le hn
          have h2 : n < p ^ j := hj p hpp (by omega) (by omega)
          have h3 : C.factorization p < j :=
            (Nat.pow_lt_pow_iff_right hpp.one_lt).1 (lt_of_le_of_lt h1 h2)
          omega
      _ ≤ ∏ p ∈ S, p ^ (j - 1) :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
            (fun p hp _ => Nat.one_le_pow _ _ (Finset.mem_filter.1 hp).2.pos)
      _ = (∏ p ∈ S, p) ^ (j - 1) := Finset.prod_pow _ _ _
      _ = primorial M ^ (j - 1) := rfl
      _ ≤ (4 ^ M) ^ (j - 1) := Nat.pow_le_pow_left (primorial_le_four_pow M) _
      _ = 4 ^ (M * (j - 1)) := by rw [← pow_mul]

/-! ### Prime counting bounds -/

theorem pi_le_third (x : ℕ) : 3 * Nat.primeCounting x ≤ x + 9 := by
  have h6 : Nat.primeCounting 6 = 3 := by decide
  rcases Nat.lt_or_ge x 6 with h | h
  · have := Nat.monotone_primeCounting (show x ≤ 6 by omega)
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, x = 6 + m := ⟨x - 6, by omega⟩
    have := Nat.primeCounting_add_le (a := 6) (k := 6) (by norm_num) le_rfl m
    have ht : Nat.totient 6 = 2 := by decide
    rw [h6, ht] at this
    omega

theorem pi_le_half (x : ℕ) (hx : 2 ≤ x) : Nat.primeCounting x ≤ x / 2 + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, x = 2 + m := ⟨x - 2, by omega⟩
  have := Nat.primeCounting_add_le (a := 2) (k := 2) (by norm_num) le_rfl m
  rw [show Nat.primeCounting 2 = 1 by decide, show Nat.totient 2 = 1 by decide] at this
  omega

/-! ### Elementary growth lemmas -/

theorem succ_pow_le (c e k : ℕ) (hc : 0 < c) (hck : c ≤ k) (h : (c + 1) ^ e ≤ 2 * c ^ e) :
    (k + 1) ^ e ≤ 2 * k ^ e := by
  have h1 : c * (k + 1) ≤ (c + 1) * k := by nlinarith
  have h2 := Nat.pow_le_pow_left h1 e
  rw [mul_pow, mul_pow] at h2
  have hce : 0 < c ^ e := Nat.pow_pos hc
  apply Nat.le_of_mul_le_mul_left _ hce
  calc c ^ e * (k + 1) ^ e ≤ (c + 1) ^ e * k ^ e := h2
    _ ≤ (2 * c ^ e) * k ^ e := Nat.mul_le_mul_right _ h
    _ = c ^ e * (2 * k ^ e) := by ring

theorem E1 : ∀ k, 30 ≤ k → (2 * k + 1) ^ 2 * k ^ 9 < 4 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (2 * (k + 1) + 1) ^ 2 ≤ 2 * (2 * k + 1) ^ 2 := by nlinarith
    have h2 : (k + 1) ^ 9 ≤ 2 * k ^ 9 := succ_pow_le 14 9 k (by norm_num) (by omega) (by norm_num)
    calc (2 * (k + 1) + 1) ^ 2 * (k + 1) ^ 9 ≤ (2 * (2 * k + 1) ^ 2) * (2 * k ^ 9) :=
          Nat.mul_le_mul h1 h2
      _ = 4 * ((2 * k + 1) ^ 2 * k ^ 9) := by ring
      _ < 4 * 4 ^ k := by omega
      _ = 4 ^ (k + 1) := by ring

theorem pow7_le : ∀ t, 55 ≤ t → (4 * t + 4) ^ 7 ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h2 : (t + 1 + 1) ^ 7 ≤ 2 * (t + 1) ^ 7 :=
      succ_pow_le 15 7 (t + 1) (by norm_num) (by omega) (by norm_num)
    calc (4 * (t + 1) + 4) ^ 7 = 4 ^ 7 * (t + 1 + 1) ^ 7 := by ring
      _ ≤ 4 ^ 7 * (2 * (t + 1) ^ 7) := Nat.mul_le_mul_left _ h2
      _ = 2 * (4 * t + 4) ^ 7 := by ring
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (t + 1) := by ring

theorem big_pow (t : ℕ) (ht : 56 ≤ t) : 2 ^ (5 * t + 11 * (t * t)) ≤ 2187 ^ (t * t) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 56 := ⟨t - 56, by omega⟩
  have h0 : 2 ^ 621 ≤ 2187 ^ 56 := by decide +kernel
  have e1 : 5 * (s + 56) + 11 * ((s + 56) * (s + 56)) = 621 * (s + 56) + 11 * (s * (s + 56)) := by
    ring
  have e2 : (s + 56) * (s + 56) = 56 * (s + 56) + s * (s + 56) := by ring
  rw [e1, e2, pow_add, pow_add, pow_mul 2 621, pow_mul 2 11, pow_mul 2187 56]
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_left h0 _
  · calc (2 ^ 11) ^ (s * (s + 56)) = 2048 ^ (s * (s + 56)) := by norm_num
      _ ≤ 2187 ^ (s * (s + 56)) := Nat.pow_le_pow_left (by norm_num) _

theorem G_ineq (t : ℕ) (ht : 56 ≤ t) :
    2 * (t + 1) ^ 2 * (4 * t + 4) ^ (4 * t) * 2 ^ (t * t) < 3 ^ (t * t) := by
  have hp := pow7_le t (by omega)
  have hA1 : (2 * (t + 1) ^ 2) ^ 7 ≤ (2 ^ t) ^ 2 := by
    have : 2 * (t + 1) ^ 2 ≤ (4 * t + 4) ^ 2 := by nlinarith
    calc (2 * (t + 1) ^ 2) ^ 7 ≤ ((4 * t + 4) ^ 2) ^ 7 := Nat.pow_le_pow_left this 7
      _ = ((4 * t + 4) ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left hp 2
  have hA2 : ((4 * t + 4) ^ (4 * t)) ^ 7 ≤ (2 ^ t) ^ (4 * t) := by
    calc ((4 * t + 4) ^ (4 * t)) ^ 7 = ((4 * t + 4) ^ 7) ^ (4 * t) := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm 7 (4 * t)]
      _ ≤ (2 ^ t) ^ (4 * t) := Nat.pow_le_pow_left hp _
  have hB := big_pow t ht
  have key : (2 * (t + 1) ^ 2 * (4 * t + 4) ^ (4 * t) * 2 ^ (t * t)) ^ 7 < (3 ^ (t * t)) ^ 7 := by
    calc (2 * (t + 1) ^ 2 * (4 * t + 4) ^ (4 * t) * 2 ^ (t * t)) ^ 7
        = (2 * (t + 1) ^ 2) ^ 7 * ((4 * t + 4) ^ (4 * t)) ^ 7 * (2 ^ (t * t)) ^ 7 := by
          rw [mul_pow, mul_pow]
      _ ≤ (2 ^ t) ^ 2 * (2 ^ t) ^ (4 * t) * (2 ^ (t * t)) ^ 7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hA1 hA2)
      _ = 2 ^ (2 * t + 11 * (t * t)) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ < 2 ^ (5 * t + 11 * (t * t)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ 2187 ^ (t * t) := hB
      _ = (3 ^ (t * t)) ^ 7 := by
          rw [← pow_mul 3 (t * t) 7, Nat.mul_comm (t * t) 7, pow_mul 3 7 (t * t)]; norm_num
  exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 key

theorem M2 (k : ℕ) (hk : 3136 ≤ k) :
    (2 * k + 1) * (16 * k) ^ Nat.primeCounting (Nat.sqrt (16 * k)) * 2 ^ k < 3 ^ k := by
  set t := Nat.sqrt k with ht
  have ht56 : 56 ≤ t := Nat.le_sqrt.2 (by omega)
  have htk : t * t ≤ k := Nat.sqrt_le k
  have hkt : k < (t + 1) * (t + 1) := Nat.lt_succ_sqrt k
  have hs : Nat.sqrt (16 * k) ≤ 4 * t + 3 := by
    have : Nat.sqrt (16 * k) < 4 * t + 4 := Nat.sqrt_lt.2 (by nlinarith)
    omega
  have hpi : Nat.primeCounting (Nat.sqrt (16 * k)) ≤ 2 * t := by
    have h1 := Nat.monotone_primeCounting hs
    have h2 := pi_le_third (4 * t + 3)
    omega
  have h16 : 16 * k ≤ (4 * t + 4) ^ 2 := by nlinarith
  have hpow : (16 * k) ^ Nat.primeCounting (Nat.sqrt (16 * k)) ≤ (4 * t + 4) ^ (4 * t) := by
    calc (16 * k) ^ Nat.primeCounting (Nat.sqrt (16 * k)) ≤ (16 * k) ^ (2 * t) :=
          Nat.pow_le_pow_right (by omega) hpi
      _ ≤ ((4 * t + 4) ^ 2) ^ (2 * t) := Nat.pow_le_pow_left h16 _
      _ = (4 * t + 4) ^ (4 * t) := by rw [← pow_mul]; ring_nf
  have h2k : 2 * k + 1 ≤ 2 * (t + 1) ^ 2 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, k = t * t + r := ⟨k - t * t, by omega⟩
  have hG := G_ineq t ht56
  calc (2 * k + 1) * (16 * k) ^ Nat.primeCounting (Nat.sqrt (16 * k)) * 2 ^ k
      ≤ 2 * (t + 1) ^ 2 * (4 * t + 4) ^ (4 * t) * 2 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h2k hpow)
    _ = (2 * (t + 1) ^ 2 * (4 * t + 4) ^ (4 * t) * 2 ^ (t * t)) * 2 ^ r := by
        rw [hr, pow_add]; ring
    _ < 3 ^ (t * t) * 2 ^ r := Nat.mul_lt_mul_of_pos_right hG (by positivity)
    _ ≤ 3 ^ (t * t) * 3 ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 3 ^ k := by rw [hr, pow_add]

/-! ### Consequences of the hypothesis that all prime factors are at most `k` -/

theorem ub_pi {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n)
    (hH : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) (hpk : Nat.primeCounting k ≤ k) :
    2 ^ k * n ^ (k - Nat.primeCounting k) ≤ (2 * k + 1) * k ^ k := by
  have hn : 0 < n := by omega
  have hU := upper_gen (B := k) (M := k) (j := 1) (by omega) hn hH
    (fun p _ h1 h2 => absurd h2 (by omega))
  rw [Nat.sub_self, Nat.mul_zero, pow_zero, Nat.mul_one] at hU
  have hL := lower_bound h
  set q := Nat.primeCounting k with hq
  have h1 : 4 ^ k * n ^ k ≤ (2 * k + 1) * (2 * k) ^ k * n ^ q :=
    hL.trans (Nat.mul_le_mul_left _ hU)
  have hpos : 0 < 2 ^ k * n ^ q := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc 2 ^ k * n ^ q * (2 ^ k * n ^ (k - q)) = (2 ^ k * 2 ^ k) * (n ^ (k - q) * n ^ q) := by ring
    _ = 4 ^ k * n ^ k := by rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hpk]; norm_num
    _ ≤ (2 * k + 1) * (2 * k) ^ k * n ^ q := h1
    _ = 2 ^ k * n ^ q * ((2 * k + 1) * k ^ k) := by rw [mul_pow]; ring

theorem regimeX {n k : ℕ} (hk : 30 ≤ k) (h : 2 * k ≤ n)
    (hH : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) (hX : k ^ 3 ≤ n ^ 2) : False := by
  have h3 := pi_le_third k
  set q := Nat.primeCounting k with hq
  have hqk : q ≤ k := by omega
  have hU := ub_pi (by omega) h hH hqk
  have hsq : 4 ^ k * (n ^ 2) ^ (k - q) ≤ (2 * k + 1) ^ 2 * k ^ (2 * k) := by
    have := Nat.pow_le_pow_left hU 2
    calc 4 ^ k * (n ^ 2) ^ (k - q) = (2 ^ k * n ^ (k - q)) ^ 2 := by
          rw [mul_pow, pow_right_comm 2 k 2, pow_right_comm n (k - q) 2]; norm_num
      _ ≤ ((2 * k + 1) * k ^ k) ^ 2 := this
      _ = (2 * k + 1) ^ 2 * k ^ (2 * k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
  have hlow : k ^ (2 * k - 9) ≤ (n ^ 2) ^ (k - q) := by
    calc k ^ (2 * k - 9) ≤ k ^ (3 * (k - q)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (k ^ 3) ^ (k - q) := by rw [pow_mul]
      _ ≤ (n ^ 2) ^ (k - q) := Nat.pow_le_pow_left hX _
  have hsplit : k ^ (2 * k) = k ^ 9 * k ^ (2 * k - 9) := by
    rw [← pow_add]; congr 1; omega
  have hE := E1 k hk
  have hpos : 0 < k ^ (2 * k - 9) := by positivity
  have h5 : 4 ^ k * k ^ (2 * k - 9) ≤ (2 * k + 1) ^ 2 * k ^ 9 * k ^ (2 * k - 9) := by
    calc 4 ^ k * k ^ (2 * k - 9) ≤ 4 ^ k * (n ^ 2) ^ (k - q) := Nat.mul_le_mul_left _ hlow
      _ ≤ (2 * k + 1) ^ 2 * k ^ (2 * k) := hsq
      _ = (2 * k + 1) ^ 2 * k ^ 9 * k ^ (2 * k - 9) := by rw [hsplit, mul_assoc]
  exact absurd (Nat.le_of_mul_le_mul_right h5 hpos) (not_le.2 hE)

theorem regimeSmall {n k : ℕ} (hk3 : 3 ≤ k) (hk30 : k < 30) (h : 2 * k ≤ n)
    (hH : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) (hn : 410 ≤ n) : False := by
  have hh := pi_le_half k (by omega)
  set q := Nat.primeCounting k with hq
  have hqk : q ≤ k := by omega
  have hU := ub_pi (by omega) h hH hqk
  have tbl : ∀ k, k < 30 → 3 ≤ k → (2 * k + 1) * k ^ k < 2 ^ k * 410 ^ (k - (k / 2 + 1)) := by
    decide +kernel
  have h1 : 2 ^ k * 410 ^ (k - (k / 2 + 1)) ≤ 2 ^ k * n ^ (k - q) :=
    Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hn _))
  exact absurd (h1.trans hU) (not_le.2 (tbl k hk30 hk3))

theorem M1 (k : ℕ) (hk : 3136 ≤ k) :
    (2 * k + 1) * (3 * k) ^ Nat.primeCounting (Nat.sqrt (3 * k)) * 2 ^ k < 3 ^ k := by
  have hmono : (3 * k) ^ Nat.primeCounting (Nat.sqrt (3 * k)) ≤
      (16 * k) ^ Nat.primeCounting (Nat.sqrt (16 * k)) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (by omega))))
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono)) (M2 k hk)

theorem M3 (k : ℕ) (hk : 3136 ≤ k) :
    (2 * k + 1) * (16 * k) ^ Nat.primeCounting (Nat.sqrt k) < 2 ^ k := by
  have hmono : (16 * k) ^ Nat.primeCounting (Nat.sqrt k) ≤
      (16 * k) ^ Nat.primeCounting (Nat.sqrt (16 * k)) :=
    Nat.pow_le_pow_right (by omega)
      (Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (by omega)))
  have h1 := M2 k hk
  have h2 : 3 ^ k ≤ 2 ^ k * 2 ^ k := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
  have h3 : (2 * k + 1) * (16 * k) ^ Nat.primeCounting (Nat.sqrt k) * 2 ^ k < 2 ^ k * 2 ^ k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono)) (lt_of_lt_of_le h1 h2)
  exact Nat.lt_of_mul_lt_mul_right h3

theorem choose_three_pow {k : ℕ} :
    ∀ d, d ≤ k → (2 * k).choose k * 3 ^ d ≤ (2 * k + d).choose k * 2 ^ d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have hrec := Nat.choose_mul_succ_eq (2 * k + d) k
    have hstep : 3 * (2 * k + d).choose k ≤ 2 * (2 * k + d + 1).choose k := by
      have hpos : 0 < 2 * k + d + 1 - k := by omega
      apply Nat.le_of_mul_le_mul_right _ hpos
      have h6 : 3 * (2 * k + d + 1 - k) ≤ 2 * (2 * k + d + 1) := by omega
      calc 3 * (2 * k + d).choose k * (2 * k + d + 1 - k)
          = (2 * k + d).choose k * (3 * (2 * k + d + 1 - k)) := by ring
        _ ≤ (2 * k + d).choose k * (2 * (2 * k + d + 1)) := Nat.mul_le_mul_left _ h6
        _ = 2 * ((2 * k + d).choose k * (2 * k + d + 1)) := by ring
        _ = 2 * (2 * k + d + 1).choose k * (2 * k + d + 1 - k) := by rw [hrec]; ring
    show (2 * k).choose k * 3 ^ (d + 1) ≤ (2 * k + d + 1).choose k * 2 ^ (d + 1)
    calc (2 * k).choose k * 3 ^ (d + 1) = 3 * ((2 * k).choose k * 3 ^ d) := by ring
      _ ≤ 3 * ((2 * k + d).choose k * 2 ^ d) := Nat.mul_le_mul_left _ ih'
      _ = (3 * (2 * k + d).choose k) * 2 ^ d := by ring
      _ ≤ (2 * (2 * k + d + 1).choose k) * 2 ^ d := Nat.mul_le_mul_right _ hstep
      _ = (2 * k + d + 1).choose k * 2 ^ (d + 1) := by ring

theorem C1 {k d : ℕ} (hd : d ≤ k) :
    3 ^ k * 2 ^ d * 4 ^ ((2 * k + d) / 3) ≤ 4 ^ k * 3 ^ d * 2 ^ k := by
  obtain ⟨e, rfl⟩ : ∃ e, k = d + e := ⟨k - d, by omega⟩
  set q := (2 * (d + e) + d) / 3 with hq
  have hq3 : e + 3 * q ≤ 3 * (d + e) := by omega
  have a1 : (3 ^ e * 4 ^ q) ^ 3 = 27 ^ e * 4 ^ (3 * q) := by
    rw [mul_pow, pow_right_comm 3 e 3, ← pow_mul 4 q 3, Nat.mul_comm q 3]; norm_num
  have b1 : (4 ^ (d + e) * 2 ^ e) ^ 3 = 8 ^ e * 4 ^ (3 * (d + e)) := by
    rw [mul_pow, ← pow_mul 4 (d + e) 3, Nat.mul_comm (d + e) 3, pow_right_comm 2 e 3]
    norm_num; ring
  have hcube : (3 ^ e * 4 ^ q) ^ 3 ≤ (4 ^ (d + e) * 2 ^ e) ^ 3 := by
    rw [a1, b1]
    calc 27 ^ e * 4 ^ (3 * q) ≤ 32 ^ e * 4 ^ (3 * q) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 8 ^ e * 4 ^ (e + 3 * q) := by
          rw [pow_add, show (32 : ℕ) = 8 * 4 by norm_num, mul_pow]; ring
      _ ≤ 8 ^ e * 4 ^ (3 * (d + e)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq3)
  have h1 : 3 ^ e * 4 ^ q ≤ 4 ^ (d + e) * 2 ^ e :=
    (Nat.pow_le_pow_iff_left (by norm_num)).1 hcube
  calc 3 ^ (d + e) * 2 ^ d * 4 ^ q = (3 ^ d * 2 ^ d) * (3 ^ e * 4 ^ q) := by ring
    _ ≤ (3 ^ d * 2 ^ d) * (4 ^ (d + e) * 2 ^ e) := Nat.mul_le_mul_left _ h1
    _ = 4 ^ (d + e) * 3 ^ d * 2 ^ (d + e) := by ring

theorem regimeY1 {n k : ℕ} (hk : 3136 ≤ k) (h : 2 * k ≤ n) (h3 : n < 3 * k)
    (hH : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) : False := by
  have hC0 : n.choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hM : ∀ p, p.Prime → p ∣ n.choose k → p ≤ n / 3 := by
    intro p hp hpd
    have hpk := hH p hp hpd
    by_contra hlt
    have hp3 : n < 3 * p := by omega
    have hp2 : p ≠ 2 := by omega
    have h0 := Nat.factorization_choose_of_lt_three_mul hp2 hpk (by omega : p ≤ n - k) hp3
    have := hp.factorization_pos_of_dvd hC0 hpd
    omega
  set B := Nat.sqrt (3 * k) with hB
  have hj : ∀ p, p.Prime → B < p → p ≤ n / 3 → n < p ^ 2 := by
    intro p _ hBp _
    have h1 : 3 * k < (B + 1) ^ 2 := Nat.lt_succ_sqrt' (3 * k)
    have h2 : (B + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hBp 2
    omega
  have hU := upper_gen (by omega) (by omega) hM hj
  rw [show n / 3 * (2 - 1) = n / 3 by omega] at hU
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * k + d := ⟨n - 2 * k, by omega⟩
  have hd : d ≤ k := by omega
  have hCd := choose_three_pow d hd (k := k)
  have h4 : 4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := by
    have := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
    rwa [Nat.centralBinom_eq_two_mul_choose] at this
  have hC1 := C1 (k := k) hd
  have hM1 := M1 k hk
  set q := Nat.primeCounting B with hq
  have hnb : (2 * k + d) ^ q ≤ (3 * k) ^ q := Nat.pow_le_pow_left (by omega) _
  have key : 4 ^ k * 3 ^ d * 3 ^ k ≤ 4 ^ k * 3 ^ d * ((2 * k + 1) * (3 * k) ^ q * 2 ^ k) := by
    calc 4 ^ k * 3 ^ d * 3 ^ k ≤ (2 * k + 1) * (2 * k).choose k * 3 ^ d * 3 ^ k := by gcongr
      _ = (2 * k + 1) * ((2 * k).choose k * 3 ^ d) * 3 ^ k := by ring
      _ ≤ (2 * k + 1) * ((2 * k + d).choose k * 2 ^ d) * 3 ^ k := by gcongr
      _ ≤ (2 * k + 1) * (((3 * k) ^ q * 4 ^ ((2 * k + d) / 3)) * 2 ^ d) * 3 ^ k := by
          gcongr
          exact hU.trans (Nat.mul_le_mul_right _ hnb)
      _ = (2 * k + 1) * (3 * k) ^ q * (3 ^ k * 2 ^ d * 4 ^ ((2 * k + d) / 3)) := by ring
      _ ≤ (2 * k + 1) * (3 * k) ^ q * (4 ^ k * 3 ^ d * 2 ^ k) := by gcongr
      _ = 4 ^ k * 3 ^ d * ((2 * k + 1) * (3 * k) ^ q * 2 ^ k) := by ring
  have := Nat.le_of_mul_le_mul_left key (by positivity)
  exact absurd this (not_le.2 hM1)

theorem regimeY2 {n k : ℕ} (hk : 3136 ≤ k) (h3 : 3 * k ≤ n) (h16 : n < 16 * k)
    (hH : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) : False := by
  set B := Nat.sqrt (16 * k) with hB
  have hj : ∀ p, p.Prime → B < p → p ≤ k → n < p ^ 2 := by
    intro p _ hBp _
    have h1 : 16 * k < (B + 1) ^ 2 := Nat.lt_succ_sqrt' (16 * k)
    have h2 : (B + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hBp 2
    omega
  have hU := upper_gen (by omega) (by omega) hH hj
  rw [show k * (2 - 1) = k by omega] at hU
  have hL := lower_bound (show 2 * k ≤ n by omega)
  have hM := M2 k hk
  set q := Nat.primeCounting B with hq
  have key : 4 ^ k * k ^ k * 3 ^ k ≤ 4 ^ k * k ^ k * ((2 * k + 1) * (16 * k) ^ q * 2 ^ k) := by
    calc 4 ^ k * k ^ k * 3 ^ k = 4 ^ k * (3 * k) ^ k := by rw [mul_pow]; ring
      _ ≤ 4 ^ k * n ^ k := by gcongr
      _ ≤ (2 * k + 1) * (2 * k) ^ k * n.choose k := hL
      _ ≤ (2 * k + 1) * (2 * k) ^ k * (n ^ q * 4 ^ k) := by gcongr
      _ ≤ (2 * k + 1) * (2 * k) ^ k * ((16 * k) ^ q * 4 ^ k) := by gcongr
      _ = 4 ^ k * k ^ k * ((2 * k + 1) * (16 * k) ^ q * 2 ^ k) := by rw [mul_pow]; ring
  have := Nat.le_of_mul_le_mul_left key (by positivity)
  exact absurd this (not_le.2 hM)

theorem regimeY3 {n k : ℕ} (hk : 3136 ≤ k) (h16 : 16 * k ≤ n) (hX : n ^ 2 < k ^ 3)
    (hH : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) : False := by
  set B := Nat.sqrt k with hB
  have hj : ∀ p, p.Prime → B < p → p ≤ k → n < p ^ 3 := by
    intro p _ hBp _
    have h1 : k < (B + 1) ^ 2 := Nat.lt_succ_sqrt' k
    have h2 : (B + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hBp 2
    have h3 : k ^ 3 < (p ^ 2) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have h4 : n ^ 2 < (p ^ 3) ^ 2 := by
      calc n ^ 2 < k ^ 3 := hX
        _ < (p ^ 2) ^ 3 := h3
        _ = (p ^ 3) ^ 2 := by rw [← pow_mul, ← pow_mul]
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 h4
  have hU := upper_gen (by omega) (by omega) hH hj
  have hL := lower_bound (show 2 * k ≤ n by omega)
  have hM := M3 k hk
  set q := Nat.primeCounting B with hq
  have hqk : q ≤ k := by
    have := pi_le_third B
    have : B ≤ k := Nat.sqrt_le_self k
    omega
  have hn : 0 < n := by omega
  have h1 : 4 ^ k * n ^ k ≤ (2 * k + 1) * (2 * k) ^ k * (n ^ q * 4 ^ (k * (3 - 1))) :=
    hL.trans (Nat.mul_le_mul_left _ hU)
  have h2 : 4 ^ k * n ^ (k - q) ≤ (2 * k + 1) * (2 * k) ^ k * 16 ^ k := by
    have hpos : 0 < n ^ q := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc 4 ^ k * n ^ (k - q) * n ^ q = 4 ^ k * n ^ k := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hqk]
      _ ≤ (2 * k + 1) * (2 * k) ^ k * (n ^ q * 4 ^ (k * (3 - 1))) := h1
      _ = (2 * k + 1) * (2 * k) ^ k * 16 ^ k * n ^ q := by
          rw [show k * (3 - 1) = 2 * k by omega, pow_mul]; norm_num; ring
  have h3 : (16 * k) ^ (k - q) ≤ n ^ (k - q) := Nat.pow_le_pow_left h16 _
  have key : 2 ^ k * 16 ^ k * k ^ k * 2 ^ k ≤
      2 ^ k * 16 ^ k * k ^ k * ((2 * k + 1) * (16 * k) ^ q) := by
    calc 2 ^ k * 16 ^ k * k ^ k * 2 ^ k = 4 ^ k * (16 * k) ^ (k - q) * (16 * k) ^ q := by
          rw [mul_assoc (4 ^ k), ← pow_add, Nat.sub_add_cancel hqk, mul_pow,
            show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring
      _ ≤ 4 ^ k * n ^ (k - q) * (16 * k) ^ q := by gcongr
      _ ≤ (2 * k + 1) * (2 * k) ^ k * 16 ^ k * (16 * k) ^ q := by gcongr
      _ = 2 ^ k * 16 ^ k * k ^ k * ((2 * k + 1) * (16 * k) ^ q) := by rw [mul_pow]; ring
  have := Nat.le_of_mul_le_mul_left key (by positivity)
  exact absurd this (not_le.2 hM)

/-! ### Main existence statement -/

theorem exists_big_prime {n k : ℕ} (hk : 0 < k) (h : 2 * k ≤ n) :
    ∃ p, p.Prime ∧ p ∣ n.choose k ∧ k < p := by
  by_contra hcon
  have hH : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k := by
    intro p hp hd
    by_contra h'
    exact hcon ⟨p, hp, hd, not_le.1 h'⟩
  have hwin : ∀ m p, p.Prime → p ∣ m → k < p → n - k < m → m ≤ n → False :=
    fun m p hp hpm hkp h1 h2 =>
      absurd (hH p hp (prime_dvd_choose_of_window hp hpm hkp h1 h2)) (not_le.2 hkp)
  rcases (show k = 1 ∨ k = 2 ∨ (3 ≤ k ∧ k < 30) ∨ 30 ≤ k by omega) with
    rfl | rfl | ⟨hk3, hk30⟩ | hk30
  · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    exact hwin n n.minFac hp (Nat.minFac_dvd n) hp.one_lt (by omega) le_rfl
  · obtain ⟨m, h1, h2, hm⟩ : ∃ m, n - 2 < m ∧ m ≤ n ∧ m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
      · exact ⟨n - 1, by omega, by omega, by omega⟩
      · exact ⟨n, by omega, le_rfl, h0⟩
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have h2p : 2 < m.minFac := by
      rcases hp.two_le.lt_or_eq with h5 | h5
      · exact h5
      · exfalso
        have h6 := Nat.minFac_dvd m
        rw [← h5] at h6
        omega
    exact hwin m m.minFac hp (Nat.minFac_dvd m) h2p h1 h2
  · by_cases hn : n < 410
    · obtain ⟨i, hi, hb⟩ := small_spec k n hk3 hk30 h hn
      obtain ⟨p, hp, hpm, hkp⟩ := hasBig_spec hb
      exact hwin (n - i) p hp hpm hkp (by omega) (by omega)
    · exact regimeSmall hk3 hk30 h hH (by omega)
  · by_cases hX : k ^ 3 ≤ n ^ 2
    · exact regimeX hk30 h hH hX
    · have hX' : n ^ 2 < k ^ 3 := not_le.1 hX
      by_cases hK : k < 3136
      · have hn1 : n < 175616 := by
          have h7 : k ^ 3 ≤ 3135 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h8 : n ^ 2 < 175616 ^ 2 := by
            calc n ^ 2 < k ^ 3 := hX'
              _ ≤ 3135 ^ 3 := h7
              _ < 175616 ^ 2 := by norm_num
          exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 h8
        obtain ⟨q, hq, hqn, hnq⟩ := chain_spec k n hX' chainTail 59 theChain_ok (by omega)
          ⟨178261, by decide +kernel, by omega⟩
        have hqp : q.Prime := isPrimeB_spec (List.all_eq_true.1 theChain_prime q hq)
        exact hwin q q hqp dvd_rfl (by omega) (by omega) hqn
      · push Not at hK
        rcases (show n < 3 * k ∨ (3 * k ≤ n ∧ n < 16 * k) ∨ 16 * k ≤ n by omega) with
          h3 | ⟨h3, h16⟩ | h16
        · exact regimeY1 hK h h3 hH
        · exact regimeY2 hK h3 h16 hH
        · exact regimeY3 hK h16 hX' hH

/--
Sylvester and Schur [Er34] proved that $P(n, k) > k$ for $k \le n/2$.
-/
theorem erdos_683.variant.sylvester_schur :
    ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 → P n k > k := by
  intro n k ⟨hk, hkn⟩
  obtain ⟨p, hp, hpd, hkp⟩ := exists_big_prime hk (by omega : 2 * k ≤ n)
  have hC0 : n.choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmem : p ∈ (n.choose k).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, hC0⟩
  have hle : p ≤ (n.choose k).primeFactors.sup id := Finset.le_sup (f := id) hmem
  show k < (n.choose k).primeFactors.sup id
  omega

end Erdos683
