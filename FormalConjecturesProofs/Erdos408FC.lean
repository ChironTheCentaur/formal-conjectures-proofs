module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

@[expose] public section

namespace Erdos408

/--
`f n` is $f(n) = \min\{k \geq 1 : \phi_k(n) = 1\}$, where $\phi_1 = \phi$ is Euler's totient
function and $\phi_k(n) = \phi(\phi_{k-1}(n))$. As in the source, $k$ starts at $1$, so
$f(1) = 1$. Every iterate of $\phi$ at $0$ is $0$, so `sInf ∅ = 0` gives the junk value
$f(0) = 0$.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n = 1}

/-- Shapiro's completely additive function `C`, with `C 2 = 1` and `C p = C (p - 1)` for odd
primes `p`. -/
private def shapiroC (n : ℕ) : ℕ :=
  if _h1 : n ≤ 1 then 0
  else if _h2 : n = 2 then 1
  else
    let p := n.minFac
    if hp : p = n then
      shapiroC (n - 1)
    else
      shapiroC p + shapiroC (n / p)
termination_by n
decreasing_by
  · omega
  · exact lt_of_le_of_ne (Nat.minFac_le (by omega)) hp
  · exact Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime (by omega)))

private lemma shapiroC_one : shapiroC 1 = 0 := by
  rw [shapiroC]; simp

private lemma shapiroC_two : shapiroC 2 = 1 := by
  rw [shapiroC]; simp

private lemma shapiroC_minFac_eq {n : ℕ} (hn : 3 ≤ n) (hmf : n.minFac = n) :
    shapiroC n = shapiroC (n - 1) := by
  rw [shapiroC]
  dsimp only
  split_ifs <;> first | rfl | omega

private lemma shapiroC_prime_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    shapiroC p = shapiroC (p - 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  exact shapiroC_minFac_eq hp3 hp.minFac_eq

private lemma shapiroC_composite {n : ℕ} (hn : 3 ≤ n) (hcomp : n.minFac ≠ n) :
    shapiroC n = shapiroC n.minFac + shapiroC (n / n.minFac) := by
  rw [shapiroC]
  dsimp only
  split_ifs <;> first | rfl | omega

private lemma shapiroC_mul_prime :
    ∀ m, 1 ≤ m → ∀ p, p.Prime → shapiroC (p * m) = shapiroC p + shapiroC m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm p hp
    by_cases hm1 : m = 1
    · subst hm1; simp [shapiroC_one]
    have hm2 : 2 ≤ m := by omega
    have hp2 : 2 ≤ p := hp.two_le
    have hpm3 : 3 ≤ p * m := le_trans (by omega : 3 ≤ 2 * 2) (Nat.mul_le_mul hp2 hm2)
    set q := (p * m).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ p * m := Nat.minFac_dvd (p * m)
    have hq_le_p : q ≤ p := Nat.minFac_le_of_dvd hp2 (dvd_mul_right p m)
    have hq_lt_pm : q < p * m :=
      lt_of_le_of_lt hq_le_p (lt_mul_of_one_lt_right hp.pos (by omega))
    have hunfold : shapiroC (p * m) = shapiroC q + shapiroC (p * m / q) :=
      shapiroC_composite hpm3 (ne_of_lt hq_lt_pm)
    rcases eq_or_lt_of_le hq_le_p with hqp | hqlt
    · rw [hunfold, hqp, Nat.mul_div_cancel_left m hp.pos]
    · have hq_dvd_m : q ∣ m := by
        rcases hq_prime.dvd_mul.mp hq_dvd with hqp' | hqm
        · exfalso
          have := (hp.dvd_iff_eq hq_prime.ne_one).mp hqp'
          omega
        · exact hqm
      rcases hq_dvd_m with ⟨m', hm_eq⟩
      have hm'pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · simp at hm_eq; omega
        · exact hpos
      have hm'lt : m' < m := by
        rw [hm_eq]
        exact lt_mul_of_one_lt_left hm'pos hq_prime.one_lt
      have hdiv : p * m / q = p * m' := by
        rw [hm_eq, mul_left_comm, Nat.mul_div_cancel_left _ hq_prime.pos]
      rw [hunfold, hdiv, ih m' hm'lt hm'pos p hp, hm_eq, ih m' hm'lt hm'pos q hq_prime]
      ring

private lemma shapiroC_mul_aux :
    ∀ m, 1 ≤ m → ∀ n, 1 ≤ n → shapiroC (m * n) = shapiroC m + shapiroC n := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm n hn
    by_cases hm1 : m = 1
    · subst hm1; simp [shapiroC_one]
    have hm2 : 2 ≤ m := by omega
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p * (m / p) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hd_pos : 1 ≤ m / p := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    have hd_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
    have hdn_pos : 1 ≤ m / p * n := Nat.mul_pos hd_pos hn
    rw [← hpm, mul_assoc, shapiroC_mul_prime _ hdn_pos p hp,
      ih (m / p) hd_lt hd_pos n hn, shapiroC_mul_prime _ hd_pos p hp]
    ring

private lemma shapiroC_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    shapiroC (m * n) = shapiroC m + shapiroC n :=
  shapiroC_mul_aux m hm n hn

private lemma shapiroC_totient :
    ∀ n, 1 ≤ n → shapiroC n.totient + (if Even n then 1 else 0) = shapiroC n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    have hn2 : 2 ≤ n := by omega
    by_cases he : Even n
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < 2 * m := by omega
      have htm1 : 1 ≤ m.totient := Nat.totient_pos.mpr hm1
      have ih_m := ih m hmlt hm1
      by_cases hme : Even m
      · rw [Nat.totient_two_mul_of_even hme, shapiroC_mul (by omega) htm1,
          shapiroC_mul (by omega) hm1, shapiroC_two]
        simp only [even_two_mul, ↓reduceIte]
        simp only [hme, ↓reduceIte] at ih_m
        omega
      · have hmo : Odd m := Nat.not_even_iff_odd.mp hme
        rw [Nat.totient_two_mul_of_odd hmo, shapiroC_mul (by omega) hm1, shapiroC_two]
        simp only [even_two_mul, ↓reduceIte]
        simp only [hme, ↓reduceIte, add_zero] at ih_m
        omega
    · simp only [he, ↓reduceIte, add_zero]
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp2 : p ≠ 2 := by
        intro h
        exact he (even_iff_two_dvd.mpr (h ▸ Nat.minFac_dvd n))
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      set m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
      have hmlt : m < n := Nat.div_lt_self (by omega) hp.one_lt
      have htm1 : 1 ≤ m.totient := Nat.totient_pos.mpr hm1
      have hme : ¬ Even m := by
        intro h
        exact he (hpm ▸ h.mul_left p)
      have ih_m := ih m hmlt hm1
      simp only [hme, ↓reduceIte, add_zero] at ih_m
      by_cases hpm_dvd : p ∣ m
      · rw [← hpm, Nat.totient_mul_of_prime_of_dvd hp hpm_dvd,
          shapiroC_mul hp.pos htm1, shapiroC_mul hp.pos hm1, ih_m]
      · rw [← hpm, Nat.totient_mul_of_prime_of_not_dvd hp hpm_dvd,
          shapiroC_mul (by omega) htm1, shapiroC_mul hp.pos hm1,
          ← shapiroC_prime_odd hp hp2, ih_m]

private lemma totient_iterate_nonempty :
    ∀ n, 1 ≤ n → {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n = 1}.Nonempty := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨1, le_rfl, by simp⟩
    have ht_pos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
    have ht_lt : n.totient < n := Nat.totient_lt n (by omega)
    rcases ih n.totient ht_lt ht_pos with ⟨k, hk1, hkeq⟩
    exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply, hkeq]⟩

private lemma f_two_eq : f 2 = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨le_rfl, by simp⟩
  · exact le_csInf ⟨1, le_rfl, by simp⟩ fun _ hk ↦ hk.1

private lemma f_eq_succ_f_totient {n : ℕ} (hn : 3 ≤ n) : f n = f n.totient + 1 := by
  have ht_pos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
  have ht_ne_one : n.totient ≠ 1 := by
    intro h
    rcases Nat.totient_eq_one_iff.mp h with rfl | rfl <;> omega
  have hne_n := totient_iterate_nonempty n (by omega)
  have hne_t := totient_iterate_nonempty n.totient ht_pos
  apply le_antisymm
  · have hm : 1 ≤ f n.totient ∧ Nat.totient^[f n.totient] n.totient = 1 := Nat.sInf_mem hne_t
    exact Nat.sInf_le ⟨by omega, by rw [Function.iterate_succ_apply, hm.2]⟩
  · have hm : 1 ≤ f n ∧ Nat.totient^[f n] n = 1 := Nat.sInf_mem hne_n
    have hne1 : f n ≠ 1 := by
      intro h
      have h2 := hm.2
      rw [h, Function.iterate_one] at h2
      exact ht_ne_one h2
    have hmem : f n - 1 ∈ {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n.totient = 1} := by
      refine ⟨by omega, ?_⟩
      have h1 : f n = (f n - 1) + 1 := by omega
      have h2 := hm.2
      rw [h1, Function.iterate_succ_apply] at h2
      exact h2
    have hle : f n.totient ≤ f n - 1 := Nat.sInf_le hmem
    omega

private lemma f_eq_shapiroC :
    ∀ n, 2 ≤ n → f n = shapiroC n + (if Even n then 0 else 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn2 : n = 2
    · subst hn2; simp [f_two_eq, shapiroC_two]
    have hn3 : 3 ≤ n := by omega
    have ht_even : Even n.totient := Nat.totient_even (by omega)
    have ht_pos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
    have ht_ne_one : n.totient ≠ 1 := by
      intro h
      rcases Nat.totient_eq_one_iff.mp h with rfl | rfl <;> omega
    have ht_ge2 : 2 ≤ n.totient := by omega
    have ht_lt : n.totient < n := Nat.totient_lt n (by omega)
    rw [f_eq_succ_f_totient hn3, ih n.totient ht_lt ht_ge2]
    simp only [ht_even, ↓reduceIte, add_zero]
    have hc := shapiroC_totient n (by omega)
    by_cases he : Even n
    · simp only [he, ↓reduceIte] at hc ⊢
      omega
    · simp only [he, ↓reduceIte] at hc ⊢
      omega

private lemma two_pow_shapiroC_le : ∀ m, 1 ≤ m → 2 ^ shapiroC m ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; simp [shapiroC_one]
    by_cases hm2 : m = 2
    · subst hm2; simp [shapiroC_two]
    have hm3 : 3 ≤ m := by omega
    by_cases hmf : m.minFac = m
    · rw [shapiroC_minFac_eq hm3 hmf]
      exact (ih (m - 1) (by omega) (by omega)).trans (by omega)
    · rw [shapiroC_composite hm3 hmf, pow_add]
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_lt : p < m := lt_of_le_of_ne (Nat.minFac_le (by omega)) hmf
      have hd_pos : 1 ≤ m / p := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
      have hd_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
      calc 2 ^ shapiroC p * 2 ^ shapiroC (m / p)
          ≤ p * (m / p) := Nat.mul_le_mul (ih p hp_lt hp.pos) (ih (m / p) hd_lt hd_pos)
        _ = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)

private lemma le_three_pow_shapiroC :
    ∀ m, 1 ≤ m → (Odd m → m ≤ 3 ^ shapiroC m) ∧ (Even m → 3 * m ≤ 2 * 3 ^ shapiroC m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    constructor
    · intro hodd
      by_cases hm1 : m = 1
      · subst hm1; simp [shapiroC_one]
      have hm3 : 3 ≤ m := by rcases hodd with ⟨k, rfl⟩; omega
      by_cases hmf : m.minFac = m
      · have heven : Even (m - 1) := by rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
        have hih := (ih (m - 1) (by omega) (by omega)).2 heven
        rw [shapiroC_minFac_eq hm3 hmf]
        omega
      · rw [shapiroC_composite hm3 hmf, pow_add]
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp_lt : p < m := lt_of_le_of_ne (Nat.minFac_le (by omega)) hmf
        have hd_pos : 1 ≤ m / p := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
        have hd_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
        have hmul : p * (m / p) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
        have hp_odd : Odd p := by
          by_contra h
          rw [Nat.not_odd_iff_even] at h
          exact (Nat.not_even_iff_odd.mpr hodd) (hmul ▸ h.mul_right _)
        have hd_odd : Odd (m / p) := by
          by_contra h
          rw [Nat.not_odd_iff_even] at h
          exact (Nat.not_even_iff_odd.mpr hodd) (hmul ▸ h.mul_left _)
        calc m = p * (m / p) := hmul.symm
          _ ≤ 3 ^ shapiroC p * 3 ^ shapiroC (m / p) :=
            Nat.mul_le_mul ((ih p hp_lt hp.pos).1 hp_odd) ((ih (m / p) hd_lt hd_pos).1 hd_odd)
    · intro heven
      obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp heven
      have hk1 : 1 ≤ k := by omega
      have hklt : k < 2 * k := by omega
      rw [shapiroC_mul (by omega) hk1, shapiroC_two, pow_add, pow_one]
      by_cases hke : Even k
      · have hih := (ih k hklt hk1).2 hke
        omega
      · have hko : Odd k := Nat.not_even_iff_odd.mp hke
        have hih := (ih k hklt hk1).1 hko
        omega

/--
Pillai [Pi29] proved that, for all $n \geq 2$,
$$\left\lfloor \frac{\log n - \log 2}{\log 3} \right\rfloor + 1 \leq f(n) \leq
  \left\lfloor \frac{\log n}{\log 2} \right\rfloor + 1.$$
These are Theorems I and III of [Pi29]; Pillai's function $R(n)$ is the least $r$ with
$\phi_r(n) = 1$, which is $f(n)$. The lower bound is attained at $n = 2 \cdot 3^k$, and
$f(2^k) = k$ (`Erdos408.f_two_pow`), so the upper bound cannot be replaced by $f(n) < \log_2 n$.
-/
theorem erdos_408.variants.pillai (n : ℕ) (hn : 2 ≤ n) :
    ⌊(Real.log n - Real.log 2) / Real.log 3⌋₊ + 1 ≤ f n ∧
      f n ≤ ⌊Real.log n / Real.log 2⌋₊ + 1 := by
  have hfc := f_eq_shapiroC n hn
  have hf1 : 1 ≤ f n := by
    by_cases he : Even n
    · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp he
      have hk1 : 1 ≤ k := by omega
      simp only [even_two_mul, ↓reduceIte, add_zero] at hfc
      rw [hfc, shapiroC_mul (by omega) hk1, shapiroC_two]
      omega
    · simp only [he, ↓reduceIte] at hfc
      omega
  have hlower_nat : n ≤ 2 * 3 ^ (f n - 1) := by
    by_cases he : Even n
    · have h3 := (le_three_pow_shapiroC n (by omega)).2 he
      have hfeq : f n = shapiroC n := by simpa [he] using hfc
      have hpow : 3 ^ shapiroC n = 3 * 3 ^ (f n - 1) := by
        rw [← pow_succ', show f n - 1 + 1 = shapiroC n by omega]
      rw [hpow] at h3
      omega
    · have hodd : Odd n := Nat.not_even_iff_odd.mp he
      have h3 := (le_three_pow_shapiroC n (by omega)).1 hodd
      have hfeq : f n - 1 = shapiroC n := by simp [he] at hfc; omega
      rw [hfeq]
      omega
  have hupper_nat : 2 ^ shapiroC n ≤ n := two_pow_shapiroC_le n (by omega)
  constructor
  · have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hcast : (n : ℝ) ≤ 2 * (3 : ℝ) ^ (f n - 1) := by exact_mod_cast hlower_nat
    have hlog : Real.log (n : ℝ) ≤ Real.log (2 * (3 : ℝ) ^ (f n - 1)) :=
      Real.log_le_log (by positivity) hcast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    have hdiv : (Real.log (n : ℝ) - Real.log 2) / Real.log 3 ≤ ((f n - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hlog3_pos]
      linarith
    have hfl : ⌊(Real.log (n : ℝ) - Real.log 2) / Real.log 3⌋₊ ≤ f n - 1 :=
      Nat.floor_le_of_le hdiv
    omega
  · have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hcast : (2 : ℝ) ^ shapiroC n ≤ (n : ℝ) := by exact_mod_cast hupper_nat
    have hlog : Real.log ((2 : ℝ) ^ shapiroC n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hcast
    rw [Real.log_pow] at hlog
    have hdiv : (shapiroC n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      linarith
    have hfl : shapiroC n ≤ ⌊Real.log (n : ℝ) / Real.log 2⌋₊ :=
      Nat.le_floor hdiv
    have hfle : f n ≤ shapiroC n + 1 := by
      by_cases he : Even n <;> simp [he] at hfc <;> omega
    omega

end Erdos408
