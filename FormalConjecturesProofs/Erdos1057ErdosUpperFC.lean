module

public import Mathlib

/-!
# Erdős Problem 1057: Erdős's upper bound for Carmichael numbers

We prove `Erdos1057.erdos_1057.variants.upper_bound` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1057.lean` @ `5df6107b116f`):
there is `c > 0` with `C(x) < x exp(-c log x log log log x / log log x)` for large `x`
(Erdős 1956). We take `c = 1/64`.

Proof outline (all elementary, Mathlib only).
Write `L = log x`, `t = log L`, `δ = log t / (4t)`, `λ'(d) = lcm_{p ∣ d} (p - 1)`.
By Korselt, a Carmichael `n` is squarefree and `d ∣ n → λ'(d) ∣ n - 1`, with `gcd(d, λ'(d)) = 1`.
* `n ≤ x / P`: at most `x / P`.
* a prime `p > P` divides `n`: then `n ≡ p (mod p(p-1))`, `n > p`; summing gives `≤ x / P`.
* otherwise `n` is `P`-smooth and has a divisor `d ∈ [D, DP]`; the class `d ∣ n`, `λ'(d) ∣ n - 1`
  has `≤ x/(d λ'(d)) + 1` members, and Rankin's trick with an Euler product over `{p : p - 1 ∣ k}`
  bounds `∑ 1/(d λ'(d))` by `D^(-δ) ∑_{k ≤ DP} exp(σ_δ(k)) / k`, `σ_δ(k) = ∑_{e ∣ k} e^(δ-1)`.
* `σ_δ(k) ≤ exp(4 ∑_{q ∣ k} q^(δ-1))`, and the prime sum is split at `Y = ⌊L⌋`, using a weak
  Mertens bound `∑_{q ≤ Y} 1/q ≤ 4 (1 + log log₂ Y)` from Chebyshev's `θ(y) ≤ y log 4`.
* With `D = ⌈√x⌉`, `P = ⌈exp(δL/8)⌉` everything is `≤ 4 x exp(-δL/8) < x exp(-δL/16)` once
  `log log x ≥ 10^8`.

Statement note: under Mathlib `v4.35.0`, `open Nat` makes `IsCarmichael` ambiguous with Mathlib's
`Nat.IsCarmichael` (upstream pins Mathlib `v4.33.1`, which predates it), so the copied
`carmichaelCounting` names the upstream predicate as `_root_.IsCarmichael`. The definition and
the theorem statement are otherwise verbatim.
-/

@[expose] public section

/--
A Carmichael number is a composite number `n` such that for all `b ≥ 1`,
we have `b^n ≡ b (mod n)`.
-/
def IsCarmichael (n : ℕ) : Prop :=
  ∀ b ≥ 1, n.Coprime b → n.FermatPsp b

open Real Finset
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.zeta

namespace Erdos1057UpperAux

/-- `λ'(d) = lcm_{p ∣ d} (p - 1)`. -/
def lam (d : ℕ) : ℕ := d.primeFactors.lcm (fun p => p - 1)

lemma lam_ne_zero (d : ℕ) : lam d ≠ 0 := by
  rw [lam, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨p, hp, h⟩
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

lemma lam_le (d : ℕ) (hd : d ≠ 0) : lam d ≤ d := by
  calc lam d ≤ ∏ p ∈ d.primeFactors, (p - 1) :=
        Nat.le_of_dvd (prod_pos fun p hp => by
          have := (Nat.prime_of_mem_primeFactors hp).two_le; omega) (Finset.lcm_dvd_prod _ _)
    _ ≤ ∏ p ∈ d.primeFactors, p := prod_le_prod fun p _ => Nat.sub_le p 1
    _ ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)

lemma sub_one_dvd_lam {d p : ℕ} (hp : p ∈ d.primeFactors) : p - 1 ∣ lam d :=
  Finset.dvd_lcm hp

/-- Korselt: for a Carmichael `n` and `d ∣ n`, `λ'(d) ∣ n - 1`. -/
lemma lam_dvd_of_isCarmichael {n d : ℕ} (hn : n.IsCarmichael) (hd : d ∣ n) : lam d ∣ n - 1 := by
  refine Finset.lcm_dvd fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact hn.prime_sub_one_dvd hp' (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd)

/-- A residue class meets `[1, N]` in at most `N / M + 1` points. -/
lemma card_modEq_le (N M a : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hmod : ∀ n ∈ A, n ≡ a [MOD M]) : (A.card : ℝ) ≤ N / M + 1 := by
  have hinj : Set.InjOn (fun n => n / M) A := by
    intro n hn n' hn' h
    have h1 := hmod n hn; have h2 := hmod n' hn'
    have : n % M = n' % M := (h1.trans h2.symm)
    simp only at h
    rw [← Nat.div_add_mod n M, ← Nat.div_add_mod n' M, h, this]
  have himg : A.image (fun n => n / M) ⊆ range (N / M + 1) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hj
    have := (mem_Icc.1 (hA hn)).2
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right this))
  have := card_le_card himg
  rw [card_image_of_injOn hinj, card_range] at this
  calc (A.card : ℝ) ≤ ((N / M + 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ N / M + 1 := by push_cast; gcongr; exact Nat.cast_div_le

/-- The sharp count for one prime: `#{n ≤ N Carmichael, p ∣ n} ≤ N / (p (p-1))`. -/
lemma card_prime_class_le (N p : ℕ) (hp : p.Prime) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hAc : ∀ n ∈ A, n.IsCarmichael ∧ p ∣ n) :
    (A.card : ℝ) ≤ N / (p * (p - 1) : ℝ) := by
  have hp2 := hp.two_le
  set M := p * (p - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hcop : p.Coprime (p - 1) := by
    exact (Nat.coprime_self_sub_right (by omega)).2 (Nat.coprime_one_right _)
  have hgt : ∀ n ∈ A, p < n := by
    intro n hn
    obtain ⟨hc, hpn⟩ := hAc n hn
    have hn0 : 0 < n := (mem_Icc.1 (hA hn)).1
    rcases (Nat.le_of_dvd hn0 hpn).lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hp) hc.not_prime
  have hdvd : ∀ n ∈ A, M ∣ n - p := by
    intro n hn
    obtain ⟨hc, hpn⟩ := hAc n hn
    have hlt := hgt n hn
    have h1 : p ∣ n - p := Nat.dvd_sub hpn dvd_rfl
    have h2 : p - 1 ∣ n - p := by
      have := hc.prime_sub_one_dvd hp hpn
      have e : n - p = (n - 1) - (p - 1) := by omega
      rw [e]; exact Nat.dvd_sub this dvd_rfl
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hinj : Set.InjOn (fun n => (n - p) / M) A := by
    intro n hn n' hn' h
    simp only at h
    have e1 := Nat.div_mul_cancel (hdvd n hn); have e2 := Nat.div_mul_cancel (hdvd n' hn')
    have := hgt n hn; have := hgt n' hn'
    rw [h] at e1; omega
  have himg : A.image (fun n => (n - p) / M) ⊆ Icc 1 (N / M) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hj
    have hle := (mem_Icc.1 (hA hn)).2
    have hlt := hgt n hn
    refine mem_Icc.2 ⟨?_, Nat.div_le_div_right (by omega)⟩
    obtain ⟨c, hc⟩ := hdvd n hn
    rw [hc, Nat.mul_div_cancel_left _ hM]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hc; omega
    · exact h0
  have := card_le_card himg
  rw [card_image_of_injOn hinj, Nat.card_Icc] at this
  have hMr : ((M : ℕ) : ℝ) = (p * (p - 1) : ℝ) := by
    rw [hMdef, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  calc (A.card : ℝ) ≤ ((N / M : ℕ) : ℝ) := by exact_mod_cast (by simpa using this : A.card ≤ N / M)
    _ ≤ N / (M : ℝ) := Nat.cast_div_le
    _ = N / (p * (p - 1) : ℝ) := by rw [hMr]

/-- For `d ≥ 1`, the `n ∈ [1, N]` with `d ∣ n` and `λ'(d) ∣ n - 1` number at most
`N / (d λ'(d)) + 1`. -/
lemma card_lam_class_le (N d : ℕ) (hd : 0 < d) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hAc : ∀ n ∈ A, d ∣ n ∧ lam d ∣ n - 1) :
    (A.card : ℝ) ≤ N / (d * lam d : ℝ) + 1 := by
  rcases A.eq_empty_or_nonempty with h | ⟨n0, hn0⟩
  · simp only [h, card_empty, Nat.cast_zero]; positivity
  have hcop : d.Coprime (lam d) := by
    obtain ⟨h1, h2⟩ := hAc n0 hn0
    have hpos : 1 ≤ n0 := (mem_Icc.1 (hA hn0)).1
    refine Nat.Coprime.symm (Nat.coprime_of_dvd' fun k _ hk1 hk2 => ?_)
    have a := dvd_trans hk2 h1; have b := dvd_trans hk1 h2
    have := (Nat.dvd_sub_iff_right (by omega) a).2 b
    simpa [Nat.sub_sub_self hpos] using this
  have hmod : ∀ n ∈ A, n ≡ n0 [MOD d * lam d] := by
    intro n hn
    obtain ⟨h1, h2⟩ := hAc n hn
    obtain ⟨h1', h2'⟩ := hAc n0 hn0
    have p1 := (mem_Icc.1 (hA hn)).1; have p2 := (mem_Icc.1 (hA hn0)).1
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨?_, ?_⟩
    · exact (Nat.modEq_zero_iff_dvd.2 h1).trans (Nat.modEq_zero_iff_dvd.2 h1').symm
    · have a : n ≡ 1 [MOD lam d] := (Nat.modEq_iff_dvd' p1).2 h2 |>.symm
      have b : n0 ≡ 1 [MOD lam d] := (Nat.modEq_iff_dvd' p2).2 h2' |>.symm
      exact a.trans b.symm
  have := card_modEq_le N (d * lam d) n0 A hA hmod
  simpa using this


/-- `e ↦ e ^ (δ - 1)` as an arithmetic function. -/
noncomputable def powFn (δ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun e => if e = 0 then 0 else (e : ℝ) ^ (δ - 1), by simp⟩

lemma powFn_apply {δ : ℝ} {e : ℕ} (he : e ≠ 0) : powFn δ e = (e : ℝ) ^ (δ - 1) := by
  simp [powFn, he]

lemma isMultiplicative_powFn (δ : ℝ) : IsMultiplicative (powFn δ) := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [powFn], fun {m n} hm hn _ => ?_⟩
  rw [powFn_apply (mul_ne_zero hm hn), powFn_apply hm, powFn_apply hn, Nat.cast_mul,
    mul_rpow (by positivity) (by positivity)]

/-- `σ_δ(k) = ∑_{e ∣ k} e ^ (δ - 1)`. -/
noncomputable def divSum (δ : ℝ) (k : ℕ) : ℝ := ∑ e ∈ k.divisors, (e : ℝ) ^ (δ - 1)

lemma divSum_eq (δ : ℝ) (k : ℕ) : divSum δ k = ((ζ : ArithmeticFunction ℝ) * powFn δ) k := by
  rw [coe_zeta_mul_apply, divSum]
  refine sum_congr rfl fun e he => ?_
  rw [powFn_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors he))]

lemma divSum_prime_pow_le {δ : ℝ} (hδ : δ ≤ 1 / 2) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    divSum δ (p ^ a) ≤ exp (4 * (p : ℝ) ^ (δ - 1)) := by
  set t : ℝ := (p : ℝ) ^ (δ - 1) with ht
  have hp1 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht0 : 0 ≤ t := by positivity
  have ht34 : t ≤ 3 / 4 := by
    have h1 : t ≤ (2 : ℝ) ^ (δ - 1) := rpow_le_rpow_of_nonpos (by norm_num) hp1 (by linarith)
    have h2 : (2 : ℝ) ^ (δ - 1) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [rpow_neg (by norm_num), ← sqrt_eq_rpow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      rw [le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hsum : divSum δ (p ^ a) = ∑ i ∈ range (a + 1), t ^ i := by
    rw [divSum, Nat.sum_divisors_prime_pow hp]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by positivity),
      ← rpow_mul (by positivity), mul_comm]
  rw [hsum]
  have hgeom : ∑ i ∈ range (a + 1), t ^ i ≤ 1 / (1 - t) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := a + 1) ht0 (by linarith)
    simpa using this
  have h4 : 1 / (1 - t) ≤ 1 + 4 * t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h5 : 1 + 4 * t ≤ exp (4 * t) := by
    have := add_one_le_exp (4 * t); linarith
  linarith

/-- Rung B: `σ_δ(k) ≤ exp (4 ∑_{q ∣ k} q ^ (δ - 1))` for `δ ≤ 1/2`. -/
lemma divSum_le_exp {δ : ℝ} (hδ : δ ≤ 1 / 2) {k : ℕ} (hk : k ≠ 0) :
    divSum δ k ≤ exp (4 * ∑ q ∈ k.primeFactors, (q : ℝ) ^ (δ - 1)) := by
  have hmul : IsMultiplicative ((ζ : ArithmeticFunction ℝ) * powFn δ) :=
    isMultiplicative_zeta.natCast.mul (isMultiplicative_powFn δ)
  rw [divSum_eq, hmul.multiplicative_factorization _ hk, Finsupp.prod, mul_sum, exp_sum,
    Nat.support_factorization]
  refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p hp => ?_)
  · rw [← divSum_eq]; exact sum_nonneg fun _ _ => by positivity
  · rw [← divSum_eq]
    exact divSum_prime_pow_le hδ (Nat.prime_of_mem_primeFactors hp) _


/-- A `P`-smooth `n ≥ D` has a divisor in `[D, D P]`. -/
lemma exists_dvd_mem_Icc (P D : ℕ) (hD : 1 ≤ D) (hP : 1 ≤ P) :
    ∀ n : ℕ, D ≤ n → (∀ p ∈ n.primeFactors, p ≤ P) → ∃ d, d ∣ n ∧ D ≤ d ∧ d ≤ D * P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hDn hsm
    by_cases hle : n ≤ D * P
    · exact ⟨n, dvd_rfl, hDn, hle⟩
    · push Not at hle
      have hDP : 1 ≤ D * P := Nat.one_le_iff_ne_zero.2 (by positivity)
      have hn1 : n ≠ 1 := by omega
      have hn0 : n ≠ 0 := by omega
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hpP : p ≤ P := hsm p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn0⟩)
      obtain ⟨m, hm⟩ := hpn
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn0 hm
      have hmlt : m < n := by
        rw [hm]; have := hp.two_le
        calc m < 2 * m := by omega
          _ ≤ p * m := Nat.mul_le_mul_right m this
      have hDm : D ≤ m := by
        by_contra h
        push Not at h
        have : n < D * P := by
          rw [hm]
          calc p * m < p * D := Nat.mul_lt_mul_of_pos_left h hp.pos
            _ ≤ P * D := Nat.mul_le_mul_right D hpP
            _ = D * P := mul_comm _ _
        omega
      have hsm' : ∀ q ∈ m.primeFactors, q ≤ P := fun q hq =>
        hsm q (Nat.primeFactors_mono (Dvd.intro_left p hm.symm) hn0 hq)
      obtain ⟨d, hdm, h1, h2⟩ := ih m hmlt hDm hsm'
      exact ⟨d, dvd_trans hdm (Dvd.intro_left p hm.symm), h1, h2⟩

/-- Telescoping: `∑_{K < m ≤ N} 1 / (m (m - 1)) ≤ 1 / K`. -/
lemma sum_Ioc_inv_mul_le (K N : ℕ) (hK : 1 ≤ K) :
    ∑ m ∈ Ioc K N, (1 : ℝ) / (m * (m - 1)) ≤ 1 / K := by
  have key : ∀ N, K ≤ N → ∑ m ∈ Ioc K N, (1 : ℝ) / (m * (m - 1)) = 1 / K - 1 / N := by
    intro N hKN
    induction N, hKN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, ih]
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring
  rcases le_or_gt K N with h | h
  · rw [key N h]
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · rw [Ioc_eq_empty (by omega)]; simp

/-- Euler-product bound for squarefree numbers built from a prime set `S`. -/
lemma sum_sqfree_le_prod {δ : ℝ} (S F : Finset ℕ) (hF : ∀ d ∈ F, Squarefree d ∧ d.primeFactors ⊆ S) :
    ∑ d ∈ F, (d : ℝ) ^ (δ - 1) ≤ ∏ p ∈ S, (1 + (p : ℝ) ^ (δ - 1)) := by
  rw [prod_one_add]
  have hinj : Set.InjOn Nat.primeFactors F := by
    intro a ha b hb h
    rw [← Nat.prod_primeFactors_of_squarefree (hF a ha).1,
      ← Nat.prod_primeFactors_of_squarefree (hF b hb).1, h]
  have hval : ∀ d ∈ F, (d : ℝ) ^ (δ - 1) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (δ - 1) := by
    intro d hd
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (hF d hd).1]
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  calc ∑ d ∈ F, (d : ℝ) ^ (δ - 1) = ∑ d ∈ F, ∏ p ∈ d.primeFactors, (p : ℝ) ^ (δ - 1) :=
        sum_congr rfl hval
    _ = ∑ T ∈ F.image Nat.primeFactors, ∏ p ∈ T, (p : ℝ) ^ (δ - 1) :=
        (sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, ((p : ℕ) : ℝ) ^ (δ - 1)) hinj).symm
    _ ≤ ∑ T ∈ S.powerset, ∏ p ∈ T, (p : ℝ) ^ (δ - 1) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro T hT
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hT
        exact mem_powerset.2 (hF d hd).2

/-- `∏_{p - 1 ∣ k} (1 + p^(δ-1)) ≤ exp σ_δ(k)`. -/
lemma prod_shifted_le_exp {δ : ℝ} (hδ : δ ≤ 1) {k : ℕ} (hk : k ≠ 0) :
    ∏ p ∈ (Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k), (1 + (p : ℝ) ^ (δ - 1))
      ≤ exp (divSum δ k) := by
  set S := (Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k)
  calc ∏ p ∈ S, (1 + (p : ℝ) ^ (δ - 1)) ≤ ∏ p ∈ S, exp ((p : ℝ) ^ (δ - 1)) :=
        prod_le_prod₀ (fun _ _ => by positivity)
          (fun p _ => by have := add_one_le_exp ((p : ℝ) ^ (δ - 1)); linarith)
    _ = exp (∑ p ∈ S, (p : ℝ) ^ (δ - 1)) := (exp_sum _ _).symm
    _ ≤ exp (divSum δ k) := by
        rw [exp_le_exp, divSum]
        have hinj : Set.InjOn (fun p => p - 1) S := by
          intro a ha b hb h
          have ha' := Nat.prime_of_mem_primesLE (mem_filter.1 ha).1
          have hb' := Nat.prime_of_mem_primesLE (mem_filter.1 hb).1
          have := ha'.two_le; have := hb'.two_le
          simp only at h; omega
        calc ∑ p ∈ S, (p : ℝ) ^ (δ - 1) ≤ ∑ p ∈ S, ((p - 1 : ℕ) : ℝ) ^ (δ - 1) := by
              refine sum_le_sum fun p hp => ?_
              have h2 := (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).two_le
              apply rpow_le_rpow_of_nonpos
              · exact_mod_cast (by omega : 0 < p - 1)
              · exact_mod_cast Nat.sub_le p 1
              · linarith
          _ = ∑ e ∈ S.image (fun p : ℕ => p - 1), ((e : ℕ) : ℝ) ^ (δ - 1) :=
              (sum_image (f := fun e : ℕ => ((e : ℕ) : ℝ) ^ (δ - 1)) hinj).symm
          _ ≤ ∑ e ∈ k.divisors, (e : ℝ) ^ (δ - 1) := by
              refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro e he
              obtain ⟨p, hp, rfl⟩ := mem_image.1 he
              exact Nat.mem_divisors.2 ⟨(mem_filter.1 hp).2, hk⟩

/-- Rung A2: `∑_{d ∈ [D, K] squarefree} 1 / (d λ'(d)) ≤ D^(-δ) ∑_{k ≤ K} exp σ_δ(k) / k`. -/
lemma sum_inv_mul_lam_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (D K : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ (Icc D K).filter Squarefree, (1 : ℝ) / (d * lam d)
      ≤ (D : ℝ) ^ (-δ) * ∑ k ∈ Icc 1 K, exp (divSum δ k) / k := by
  set F := (Icc D K).filter Squarefree
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hmaps : ∀ d ∈ F, lam d ∈ Icc 1 K := by
    intro d hd
    simp only [F, mem_filter, mem_Icc] at hd
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (lam_ne_zero d),
      (lam_le d (by omega)).trans hd.1.2⟩
  calc ∑ d ∈ F, (1 : ℝ) / (d * lam d)
      ≤ ∑ d ∈ F, (D : ℝ) ^ (-δ) * ((1 / (lam d : ℝ)) * (d : ℝ) ^ (δ - 1)) := by
        refine sum_le_sum fun d hd => ?_
        simp only [F, mem_filter, mem_Icc] at hd
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        have hl0 : (0 : ℝ) < lam d := by exact_mod_cast Nat.pos_of_ne_zero (lam_ne_zero d)
        have hdd : (d : ℝ) ^ (-δ) ≤ (D : ℝ) ^ (-δ) :=
          rpow_le_rpow_of_nonpos hDpos (by exact_mod_cast hd.1.1) (by linarith)
        have e : (1 : ℝ) / (d * lam d) = (1 / (lam d : ℝ)) * ((d : ℝ) ^ (δ - 1) * (d : ℝ) ^ (-δ)) := by
          rw [← rpow_add hd0, show δ - 1 + -δ = -1 by ring, rpow_neg_one]; field_simp
        rw [e]
        have : 0 ≤ (1 / (lam d : ℝ)) * (d : ℝ) ^ (δ - 1) := by positivity
        nlinarith
    _ = (D : ℝ) ^ (-δ) * ∑ k ∈ Icc 1 K, ∑ d ∈ F.filter (fun d => lam d = k),
          (1 / (k : ℝ)) * (d : ℝ) ^ (δ - 1) := by
        rw [← mul_sum, ← sum_fiberwise_of_maps_to hmaps]
        congr 1
        refine sum_congr rfl fun k _ => sum_congr rfl fun d hd => ?_
        rw [(mem_filter.1 hd).2]
    _ ≤ (D : ℝ) ^ (-δ) * ∑ k ∈ Icc 1 K, exp (divSum δ k) / k := by
        gcongr with k hk
        have hk0 : k ≠ 0 := by have := (mem_Icc.1 hk).1; omega
        rw [← mul_sum, one_div, inv_mul_eq_div]
        gcongr
        set S := (Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k)
        refine (sum_sqfree_le_prod S _ fun d hd => ?_).trans (prod_shifted_le_exp hδ1 hk0)
        simp only [F, mem_filter] at hd
        refine ⟨hd.1.2, fun p hp => ?_⟩
        have h1 := sub_one_dvd_lam hp
        rw [hd.2] at h1
        have hp' := Nat.prime_of_mem_primeFactors hp
        refine mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨?_, hp'⟩, h1⟩
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h1
        omega


open Classical in
/-- Rung A (assembly): the counting inequality behind Erdős's bound. -/
theorem card_carmichael_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (N P D : ℕ) (hD : 1 ≤ D)
    (hP : 1 ≤ P) (hDP : D * P ≤ N) :
    (((Icc 1 N).filter Nat.IsCarmichael).card : ℝ)
      ≤ 2 * (N / P : ℝ) + D * P
        + N * ((D : ℝ) ^ (-δ) * ∑ k ∈ Icc 1 (D * P), exp (divSum δ k) / k) := by
  set S := (Icc 1 N).filter Nat.IsCarmichael
  set S1 := (Icc 1 N).filter (fun n => n * P ≤ N)
  set Pr := (Ioc P N).filter Nat.Prime
  set S2 := Pr.biUnion (fun p => S.filter (p ∣ ·))
  set Ds := (Icc D (D * P)).filter Squarefree
  set S3 := Ds.biUnion (fun d => S.filter (fun n => d ∣ n ∧ lam d ∣ n - 1))
  have hsub : S ⊆ S1 ∪ S2 ∪ S3 := by
    intro n hn
    have hn' := mem_filter.1 hn
    have hn1 := mem_Icc.1 hn'.1
    by_cases h1 : n * P ≤ N
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hn'.1, h1⟩))
    by_cases h2 : ∃ p ∈ n.primeFactors, P < p
    · obtain ⟨p, hp, hPp⟩ := h2
      refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨p, ?_, mem_filter.2 ⟨hn, ?_⟩⟩))
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact mem_filter.2 ⟨mem_Ioc.2 ⟨hPp, by omega⟩, Nat.prime_of_mem_primeFactors hp⟩
      · exact Nat.dvd_of_mem_primeFactors hp
    · push Not at h1 h2
      have hDn : D ≤ n := by
        by_contra h; push Not at h
        have : n * P < D * P := Nat.mul_lt_mul_of_pos_right h (by omega)
        omega
      obtain ⟨d, hdn, hd1, hd2⟩ := exists_dvd_mem_Icc P D hD hP n hDn h2
      refine mem_union_right _ (mem_biUnion.2 ⟨d, ?_, mem_filter.2 ⟨hn, hdn, ?_⟩⟩)
      · exact mem_filter.2 ⟨mem_Icc.2 ⟨hd1, hd2⟩, hn'.2.squarefree.squarefree_of_dvd hdn⟩
      · exact lam_dvd_of_isCarmichael hn'.2 hdn
  have hS1 : (S1.card : ℝ) ≤ N / P := by
    have : S1 ⊆ Icc 1 (N / P) := by
      intro n hn
      have h := mem_filter.1 hn
      exact mem_Icc.2 ⟨(mem_Icc.1 h.1).1, (Nat.le_div_iff_mul_le (by omega)).2 h.2⟩
    have hc := card_le_card this
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    calc (S1.card : ℝ) ≤ ((N / P : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ N / P := Nat.cast_div_le
  have hS2 : (S2.card : ℝ) ≤ N / P := by
    calc (S2.card : ℝ) ≤ ∑ p ∈ Pr, ((S.filter (p ∣ ·)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ Pr, (N / (p * (p - 1) : ℝ)) := by
          refine sum_le_sum fun p hp => ?_
          refine card_prime_class_le N p (mem_filter.1 hp).2 _ ?_ ?_
          · exact (filter_subset _ _).trans (filter_subset _ _)
          · intro n hn
            have h := mem_filter.1 hn
            exact ⟨(mem_filter.1 h.1).2, h.2⟩
      _ ≤ ∑ m ∈ Ioc P N, (N / (m * (m - 1) : ℝ)) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m hm _ => ?_
          have : (1 : ℝ) ≤ m := by exact_mod_cast (by have := (mem_Ioc.1 hm).1; omega : 1 ≤ m)
          have : (0 : ℝ) ≤ m * (m - 1) := by nlinarith
          positivity
      _ = N * ∑ m ∈ Ioc P N, (1 : ℝ) / (m * (m - 1)) := by
          rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
      _ ≤ N * (1 / P) := by gcongr; exact sum_Ioc_inv_mul_le P N hP
      _ = N / P := by ring
  have hS3 : (S3.card : ℝ) ≤ D * P + N * ∑ d ∈ Ds, (1 : ℝ) / (d * lam d) := by
    calc (S3.card : ℝ)
        ≤ ∑ d ∈ Ds, ((S.filter (fun n => d ∣ n ∧ lam d ∣ n - 1)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ d ∈ Ds, (N / (d * lam d : ℝ) + 1) := by
          refine sum_le_sum fun d hd => ?_
          have hd1 := (mem_Icc.1 (mem_filter.1 hd).1).1
          refine card_lam_class_le N d (by omega) _ ?_ ?_
          · exact (filter_subset _ _).trans (filter_subset _ _)
          · intro n hn; exact (mem_filter.1 hn).2
      _ = Ds.card + N * ∑ d ∈ Ds, (1 : ℝ) / (d * lam d) := by
          rw [sum_add_distrib, mul_sum, sum_const, nsmul_one, add_comm]
          congr 1; refine sum_congr rfl fun d _ => by ring
      _ ≤ D * P + N * ∑ d ∈ Ds, (1 : ℝ) / (d * lam d) := by
          gcongr
          have : Ds.card ≤ (Icc D (D * P)).card := card_le_card (filter_subset _ _)
          rw [Nat.card_Icc] at this
          exact_mod_cast (by omega : Ds.card ≤ D * P)
  have hA2 := sum_inv_mul_lam_le hδ0 hδ1 D (D * P) hD
  have hN : (0 : ℝ) ≤ N := by positivity
  calc (S.card : ℝ) ≤ ((S1 ∪ S2 ∪ S3).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ S1.card + S2.card + S3.card := by
        have a := card_union_le (S1 ∪ S2) S3
        have b := card_union_le S1 S2
        exact_mod_cast (by omega : (S1 ∪ S2 ∪ S3).card ≤ S1.card + S2.card + S3.card)
    _ ≤ N / P + N / P + (D * P + N * ∑ d ∈ Ds, (1 : ℝ) / (d * lam d)) := by gcongr
    _ ≤ 2 * (N / P : ℝ) + D * P
        + N * ((D : ℝ) ^ (-δ) * ∑ k ∈ Icc 1 (D * P), exp (divSum δ k) / k) := by
        have := mul_le_mul_of_nonneg_left hA2 hN

        linarith


/-- Primes in a dyadic block: `#{q ≤ Y prime, ⌊log₂ q⌋ = j} ≤ 4 · 2^j / j`. -/
lemma card_dyadic_primes_mul_le (Y j : ℕ) :
    (((Nat.primesLE Y).filter (fun q => Nat.log 2 q = j)).card : ℝ) * (j * log 2)
      ≤ 4 * log 2 * 2 ^ j := by
  set A := (Nat.primesLE Y).filter (fun q => Nat.log 2 q = j)
  have hsub : A ⊆ Nat.primesLE (2 ^ (j + 1)) := by
    intro q hq
    simp only [A, mem_filter, Nat.mem_primesLE] at hq ⊢
    refine ⟨?_, hq.1.2⟩
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) q
    rw [hq.2] at this; omega
  have hlog : ∀ q ∈ A, (j : ℝ) * log 2 ≤ log q := by
    intro q hq
    simp only [A, mem_filter, Nat.mem_primesLE] at hq
    have hq0 : q ≠ 0 := hq.1.2.ne_zero
    have h := Nat.pow_log_le_self 2 hq0
    rw [hq.2] at h
    rw [← log_pow, ← Nat.cast_ofNat, ← Nat.cast_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h)
  calc (A.card : ℝ) * (j * log 2) = ∑ q ∈ A, (j * log 2) := by simp
    _ ≤ ∑ q ∈ A, log q := sum_le_sum hlog
    _ ≤ ∑ q ∈ Nat.primesLE (2 ^ (j + 1)), log q :=
        sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ =>
          log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le))
    _ = Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = 4 * log 2 * 2 ^ j := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring

lemma sum_dyadic_inv_le (Y j : ℕ) :
    ∑ q ∈ (Nat.primesLE Y).filter (fun q => Nat.log 2 q = j), (1 : ℝ) / q
      ≤ if j = 0 then (0 : ℝ) else 4 / (j : ℝ) := by
  set A := (Nat.primesLE Y).filter (fun q => Nat.log 2 q = j)
  split_ifs with hj
  · have : A = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro q hq
      simp only [A, mem_filter, Nat.mem_primesLE] at hq
      have h2 := hq.1.2.two_le
      have : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
      omega
    simp [this]
  · have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hterm : ∀ q ∈ A, (1 : ℝ) / q ≤ 1 / 2 ^ j := by
      intro q hq
      simp only [A, mem_filter, Nat.mem_primesLE] at hq
      have h := Nat.pow_log_le_self 2 hq.1.2.ne_zero
      rw [hq.2] at h
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
    have hc := card_dyadic_primes_mul_le Y j
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    calc ∑ q ∈ A, (1 : ℝ) / q ≤ ∑ q ∈ A, (1 : ℝ) / 2 ^ j := sum_le_sum hterm
      _ = A.card / 2 ^ j := by simp [div_eq_mul_inv]
      _ ≤ 4 / j := by
        rw [div_le_div_iff₀ (by positivity) hjpos]
        have : (A.card : ℝ) * j * log 2 ≤ 4 * 2 ^ j * log 2 := by nlinarith
        nlinarith

/-- Rung D (weak Mertens): `∑_{q ≤ Y} 1/q ≤ 4 (1 + log ⌊log₂ Y⌋)`. -/
lemma sum_inv_primesLE_le (Y : ℕ) :
    ∑ q ∈ Nat.primesLE Y, (1 : ℝ) / q ≤ 4 * (1 + log (Nat.log 2 Y)) := by
  set J := Nat.log 2 Y
  have hmaps : ∀ q ∈ Nat.primesLE Y, Nat.log 2 q ∈ range (J + 1) := by
    intro q hq
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_of_mem_primesLE hq))
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ j ∈ range (J + 1), ∑ q ∈ (Nat.primesLE Y).filter (fun q => Nat.log 2 q = j),
        (1 : ℝ) / q
      ≤ ∑ j ∈ range (J + 1), (if j = 0 then (0 : ℝ) else 4 / j) :=
        sum_le_sum fun j _ => sum_dyadic_inv_le Y j
    _ = 4 * (harmonic J : ℝ) := by
        clear hmaps
        induction J with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, ih, harmonic_succ]
          simp only [Nat.add_one_ne_zero, ↓reduceIte]
          push_cast; ring
    _ ≤ 4 * (1 + log J) := by
        have := harmonic_le_one_add_log J
        linarith

/-- Rung C: split the prime factors of `k` at `Y`. -/
lemma sum_primeFactors_rpow_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {k : ℕ} (hk : k ≠ 0)
    {Y : ℕ} (hY : 2 ≤ Y) :
    ∑ q ∈ k.primeFactors, (q : ℝ) ^ (δ - 1)
      ≤ (Y : ℝ) ^ δ * ∑ q ∈ Nat.primesLE Y, (1 : ℝ) / q
        + log k / log Y * (Y : ℝ) ^ (δ - 1) := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hlY : 0 < log (Y : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < Y))
  rw [← sum_filter_add_sum_filter_not k.primeFactors (fun q => q ≤ Y)]
  gcongr ?_ + ?_
  · -- small primes
    rw [mul_sum]
    calc ∑ q ∈ k.primeFactors.filter (· ≤ Y), (q : ℝ) ^ (δ - 1)
        ≤ ∑ q ∈ k.primeFactors.filter (· ≤ Y), (Y : ℝ) ^ δ * (1 / q) := by
          refine sum_le_sum fun q hq => ?_
          simp only [mem_filter, Nat.mem_primeFactors] at hq
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1.1.pos
          rw [rpow_sub hq0, rpow_one, ← mul_one_div]
          gcongr
          exact hq.2
      _ ≤ ∑ q ∈ Nat.primesLE Y, (Y : ℝ) ^ δ * (1 / q) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro q hq
          simp only [mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE] at hq ⊢
          exact ⟨hq.2, hq.1.1⟩
  · -- large primes
    set B := k.primeFactors.filter (fun q => ¬ q ≤ Y)
    have hcount : (B.card : ℝ) * log Y ≤ log k := by
      calc (B.card : ℝ) * log Y = ∑ q ∈ B, log (Y : ℝ) := by simp
        _ ≤ ∑ q ∈ B, log (q : ℝ) := by
            refine sum_le_sum fun q hq => ?_
            simp only [B, mem_filter] at hq
            exact log_le_log hY0 (by exact_mod_cast (by omega : Y ≤ q))
        _ ≤ ∑ q ∈ k.primeFactors, log (q : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q hq _ =>
              log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le))
        _ = log (∏ q ∈ k.primeFactors, (q : ℝ)) := by
            rw [log_prod]; intro q hq
            exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
        _ ≤ log k := by
            apply log_le_log
            · exact prod_pos fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
            · rw [← Nat.cast_prod]
              exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.prod_primeFactors_dvd k)
    calc ∑ q ∈ B, (q : ℝ) ^ (δ - 1) ≤ ∑ q ∈ B, (Y : ℝ) ^ (δ - 1) := by
          refine sum_le_sum fun q hq => ?_
          simp only [B, mem_filter] at hq
          exact rpow_le_rpow_of_nonpos hY0 (by exact_mod_cast (by omega : Y ≤ q)) (by linarith)
      _ = B.card * (Y : ℝ) ^ (δ - 1) := by simp
      _ ≤ log k / log Y * (Y : ℝ) ^ (δ - 1) := by
          gcongr
          rw [le_div_iff₀ hlY]; exact hcount


lemma exp_ge_sq_half {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ exp y := by
  have := quadratic_le_exp_of_nonneg hy; linarith

lemma exp_ge_pow_four {y : ℝ} (hy : 0 ≤ y) : y ^ 4 / 64 ≤ exp y := by
  have h := exp_ge_sq_half (by linarith : 0 ≤ y / 2)
  have e : exp y = exp (y / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  have : 0 ≤ (y / 2) ^ 2 / 2 := by positivity
  nlinarith

/-- The parameters: `L = log x`, `t = log L`, `δ = log t / (4 t)`, `u = L ^ δ = t ^ (1/4)`. -/
structure Params (x : ℝ) where
  hx : 1 < x
  ht : (10 : ℝ) ^ 8 ≤ log (log x)

section
variable {x : ℝ} (h : Params x)
include h

lemma Params.L_pos : 0 < log x := log_pos h.hx

lemma Params.t_pos : 0 < log (log x) := by have := h.ht; positivity

lemma Params.L_eq : log x = exp (log (log x)) := (exp_log h.L_pos).symm

/-- `u ^ 4 = t` where `u = L ^ δ`. -/
lemma Params.u_pow_four :
    (log x ^ (log (log (log x)) / log (log x) / 4)) ^ 4 = log (log x) := by
  have ht := h.t_pos
  rw [rpow_def_of_pos h.L_pos, ← exp_nat_mul]
  have : ((4 : ℕ) : ℝ) * (log (log x) * (log (log (log x)) / log (log x) / 4))
      = log (log (log x)) := by have := ht.ne'; push_cast; field_simp
  rw [this, exp_log ht]

lemma Params.log_u :
    log (log x ^ (log (log (log x)) / log (log x) / 4)) = log (log (log x)) / 4 := by
  have ht := h.t_pos
  rw [log_rpow h.L_pos]; field_simp

lemma Params.u_ge :
    (100 : ℝ) ≤ log x ^ (log (log (log x)) / log (log x) / 4) := by
  have h4 := h.u_pow_four
  have hpos : 0 ≤ log x ^ (log (log (log x)) / log (log x) / 4) := by
    have := h.L_pos; positivity
  set u := log x ^ (log (log (log x)) / log (log x) / 4)
  have := h.ht
  by_contra hlt; push Not at hlt
  have : u ^ 4 < 100 ^ 4 := by gcongr
  norm_num at this; linarith

end

/-- Rung E1: uniform bound `σ_δ(k) ≤ exp (96 u²)` for `1 ≤ k ≤ x`. -/
lemma divSum_le_param {x : ℝ} (h : Params x) {k : ℕ} (hk1 : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    divSum (log (log (log x)) / log (log x) / 4) k
      ≤ exp (96 * (log x ^ (log (log (log x)) / log (log x) / 4)) ^ 2) := by
  set L := log x with hLdef
  set t := log L with htdef
  set δ := log t / t / 4 with hδdef
  set u := L ^ δ with hudef
  have hL : 0 < L := h.L_pos
  have ht : 0 < t := h.t_pos
  have hu100 : 100 ≤ u := h.u_ge
  have hu4 : u ^ 4 = t := h.u_pow_four
  have hlogu : log u = log t / 4 := h.log_u
  have ht8 : (10 : ℝ) ^ 8 ≤ t := h.ht
  have hlogt : 0 ≤ log t := log_nonneg (by linarith)
  have hδ0 : 0 ≤ δ := by positivity
  have hu1 : log u ≤ u - 1 := log_le_sub_one_of_pos (by linarith)
  have hδle : δ ≤ 1 / 8 := by
    have htt : (0 : ℝ) < t := ht
    rw [hδdef, div_div, div_le_iff₀ (by positivity)]
    have : log t = 4 * log u := by linarith
    rw [this, ← hu4]
    have hu3 : 8 ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hu100 3; norm_num at this; linarith
    nlinarith
  -- `L` is large
  have hLt : L = exp t := h.L_eq
  have hL2 : 2 ≤ L := by
    have := add_one_le_exp t; rw [hLt]; linarith
  set Y := ⌊L⌋₊ with hYdef
  have hY2 : 2 ≤ Y := Nat.le_floor (by exact_mod_cast hL2)
  have hYL : (Y : ℝ) ≤ L := Nat.floor_le hL.le
  have hYL2 : L / 2 ≤ Y := by
    have := Nat.lt_floor_add_one L; linarith
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hk0 : k ≠ 0 := by omega
  -- B, C, D
  have hB := divSum_le_exp (by linarith : δ ≤ 1 / 2) hk0
  have hC := sum_primeFactors_rpow_le hδ0 (by linarith : δ ≤ 1) hk0 hY2
  have hD := sum_inv_primesLE_le Y
  -- `Y ^ δ ≤ u`
  have hYu : (Y : ℝ) ^ δ ≤ u := rpow_le_rpow hYpos.le hYL hδ0
  -- `1 + log ⌊log₂ Y⌋ ≤ 5 u`
  have hlog2 : (1 : ℝ) / 2 < log 2 := by have := log_two_gt_d9; linarith
  have hn : 1 + log (Nat.log 2 Y : ℝ) ≤ 5 * u := by
    have hnY : (Nat.log 2 Y : ℝ) * log 2 ≤ t := by
      have h1 : 2 ^ Nat.log 2 Y ≤ Y := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((Nat.log 2 Y : ℕ) : ℝ) * log 2 = log ((2 ^ Nat.log 2 Y : ℕ) : ℝ) := by
        push_cast; rw [log_pow]
      rw [h2]
      calc log ((2 ^ Nat.log 2 Y : ℕ) : ℝ) ≤ log L :=
            log_le_log (by positivity) ((by exact_mod_cast h1 : ((2 ^ Nat.log 2 Y : ℕ) : ℝ) ≤ Y).trans hYL)
        _ = t := rfl
    have hlog : log (Nat.log 2 Y : ℝ) ≤ log (2 * t) := by
      rcases Nat.eq_zero_or_pos (Nat.log 2 Y) with h0 | h0
      · rw [h0]; simp; exact log_nonneg (by linarith)
      · apply log_le_log (by exact_mod_cast h0)
        have : (Nat.log 2 Y : ℝ) ≤ t / log 2 := by rw [le_div_iff₀ (by linarith)]; exact hnY
        calc (Nat.log 2 Y : ℝ) ≤ t / log 2 := this
          _ ≤ t / (1 / 2) := by gcongr
          _ = 2 * t := by ring
    have h2t : log (2 * t) ≤ 4 * u - 1 := by
      have htt : (0 : ℝ) < t := ht
      have e1 : log (2 * t) = log 2 + log t := log_mul (by norm_num) htt.ne'
      have e2 : log t = 4 * log u := by linarith
      have : log 2 < 1 := by have := log_two_lt_d9; linarith
      rw [e1, e2]; nlinarith
    linarith
  -- second term `≤ 4`
  have hsecond : log k / log Y * (Y : ℝ) ^ (δ - 1) ≤ 4 := by
    have hlk : log k ≤ L := log_le_log (by exact_mod_cast hk1) hkx
    have hlk0 : 0 ≤ log (k : ℝ) := log_nonneg (by exact_mod_cast hk1)
    have hlY : t / 2 ≤ log (Y : ℝ) := by
      have : log (L / 2) ≤ log Y := log_le_log (by positivity) hYL2
      rw [log_div hL.ne' (by norm_num)] at this
      have : log 2 < 1 := by have := log_two_lt_d9; linarith
      linarith
    have hYd : (Y : ℝ) ^ (δ - 1) ≤ 2 * u / L := by
      rw [rpow_sub hYpos, rpow_one]
      rw [div_le_div_iff₀ hYpos hL]
      nlinarith
    have htpos : 0 < t / 2 := by positivity
    calc log k / log Y * (Y : ℝ) ^ (δ - 1) ≤ L / (t / 2) * (2 * u / L) := by
          exact mul_le_mul (div_le_div₀ hL.le hlk htpos hlY) hYd (by positivity) (by positivity)
      _ = 4 * u / t := by field_simp; ring
      _ ≤ 4 := by
          rw [div_le_iff₀ ht, ← hu4]
          have hu3 : 1 ≤ u ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num) hu100 3; norm_num at this; linarith
          nlinarith
  have hsumq : ∑ q ∈ k.primeFactors, (q : ℝ) ^ (δ - 1) ≤ 24 * u ^ 2 := by
    calc ∑ q ∈ k.primeFactors, (q : ℝ) ^ (δ - 1)
        ≤ (Y : ℝ) ^ δ * ∑ q ∈ Nat.primesLE Y, (1 : ℝ) / q
          + log k / log Y * (Y : ℝ) ^ (δ - 1) := hC
      _ ≤ u * (4 * (5 * u)) + 4 := by
          have hS : ∑ q ∈ Nat.primesLE Y, (1 : ℝ) / q ≤ 4 * (5 * u) := hD.trans (by linarith)
          have hS0 : 0 ≤ ∑ q ∈ Nat.primesLE Y, (1 : ℝ) / q := sum_nonneg fun _ _ => by positivity
          have hY0 : 0 ≤ (Y : ℝ) ^ δ := by positivity
          have := mul_le_mul hYu hS hS0 (by linarith)
          linarith
      _ ≤ 24 * u ^ 2 := by nlinarith
  calc divSum δ k ≤ exp (4 * ∑ q ∈ k.primeFactors, (q : ℝ) ^ (δ - 1)) := hB
    _ ≤ exp (96 * u ^ 2) := by rw [exp_le_exp]; linarith


lemma sum_Icc_inv_le (K : ℕ) : ∑ k ∈ Icc 1 K, (1 : ℝ) / k ≤ 1 + log K := by
  have h := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simpa [one_div] using h

set_option maxHeartbeats 1600000 in
open Classical in
/-- Rung E2: the final estimate for `x` with `log log x ≥ 10^8`. -/
theorem card_carmichael_lt {x : ℝ} (h : Params x) :
    (((Icc 1 ⌊x⌋₊).filter Nat.IsCarmichael).card : ℝ)
      < x * exp (-(1 / 64) * (log x * log (log (log x))) / log (log x)) := by
  classical
  set L := log x with hLdef
  set t := log L with htdef
  set δ := log t / t / 4 with hδdef
  set u := L ^ δ with hudef
  have hx0 : 0 < x := by have := h.hx; linarith
  have hL : 0 < L := h.L_pos
  have ht : 0 < t := h.t_pos
  have hu100 : 100 ≤ u := h.u_ge
  have hu4 : u ^ 4 = t := h.u_pow_four
  have hlogu : log u = log t / 4 := h.log_u
  have ht8 : (10 : ℝ) ^ 8 ≤ t := h.ht
  have hLt : L = exp t := h.L_eq
  have hxL : x = exp L := (exp_log hx0).symm
  have hlogu1 : 1 ≤ log u := by
    rw [le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_d9; linarith
  have hδ : δ = log u / u ^ 4 := by
    rw [hδdef, hu4, hlogu]; field_simp
  have hu4pos : 0 < u ^ 4 := by positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδle : δ ≤ 1 / 8 := by
    rw [hδ, div_le_iff₀ hu4pos]
    have : log u ≤ u - 1 := log_le_sub_one_of_pos (by linarith)
    have hu3 : 8 ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hu100 3; norm_num at this; linarith
    nlinarith
  -- size of `L`
  have hu2 : 10000 ≤ u ^ 2 := by nlinarith
  have hClaimA : 8 * u ^ 4 * exp (96 * u ^ 2) ≤ L := by
    have hy : 4 * u ^ 2 ≤ u ^ 4 - 96 * u ^ 2 := by nlinarith
    have e : L = exp (96 * u ^ 2) * exp (u ^ 4 - 96 * u ^ 2) := by
      rw [← exp_add, hLt, hu4]; ring_nf
    have h2 := exp_ge_sq_half (by nlinarith : 0 ≤ u ^ 4 - 96 * u ^ 2)
    have h3 : 8 * u ^ 4 ≤ (u ^ 4 - 96 * u ^ 2) ^ 2 / 2 := by nlinarith
    rw [e, mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right (h3.trans h2) (exp_pos _).le
  have hClaimB : 8 * u ^ 4 * (u ^ 4 + 1) ≤ L := by
    have h1 := exp_ge_pow_four (by positivity : 0 ≤ u ^ 4)
    rw [← hu4] at hLt
    rw [hLt]
    set y := u ^ 4
    have hy : (10 : ℝ) ^ 8 ≤ y := by rw [hu4]; exact ht8
    have hy2 : 1024 ≤ y ^ 2 := by nlinarith
    have h1' : 8 * y * (y + 1) ≤ 16 * y ^ 2 := by nlinarith
    have h2' : 16 * y ^ 2 ≤ y ^ 4 / 64 := by nlinarith
    linarith
  have hL16 : 16 ≤ L := by nlinarith
  have hδL : L / (4 * u ^ 4) ≤ δ * L / 4 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hlogu1 hL.le
    field_simp
    nlinarith
  -- (K1)
  have hK1 : exp (96 * u ^ 2) + log (1 + L) ≤ δ * L / 4 := by
    have h1 : exp (96 * u ^ 2) ≤ L / (8 * u ^ 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : log (1 + L) ≤ L / (8 * u ^ 4) := by
      have : log (1 + L) ≤ log (2 * L) := log_le_log (by linarith) (by linarith)
      rw [log_mul (by norm_num) hL.ne', ← htdef] at this
      have hl2 : log 2 < 1 := by have := log_two_lt_d9; linarith
      rw [le_div_iff₀ (by positivity)]
      rw [← hu4] at this
      nlinarith
    have : L / (8 * u ^ 4) + L / (8 * u ^ 4) = L / (4 * u ^ 4) := by field_simp; ring
    linarith
  -- (K2)
  have hK2 : log 4 < δ * L / 16 := by
    have h4 : log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      have := log_two_lt_d9; push_cast; linarith
    have : L / (4 * u ^ 4) ≥ 2 * (u ^ 4 + 1) := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  -- parameters
  set N := ⌊x⌋₊ with hNdef
  set D := ⌈exp (L / 2)⌉₊ with hDdef
  set P := ⌈exp (δ * L / 8)⌉₊ with hPdef
  set a := exp (-(δ * L / 8)) with hadef
  have ha0 : 0 < a := exp_pos _
  have ha1 : a ≤ 1 := by rw [hadef, exp_le_one_iff]; nlinarith
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (exp_pos _)).ne'
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (exp_pos _)).ne'
  have hDlo : exp (L / 2) ≤ D := Nat.le_ceil _
  have hPlo : exp (δ * L / 8) ≤ P := Nat.le_ceil _
  have hDhi : (D : ℝ) ≤ 2 * exp (L / 2) := by
    have := Nat.ceil_lt_add_one (exp_pos (L / 2)).le
    have : 1 ≤ exp (L / 2) := one_le_exp (by positivity)
    linarith
  have hPhi : (P : ℝ) ≤ 2 * exp (δ * L / 8) := by
    have := Nat.ceil_lt_add_one (exp_pos (δ * L / 8)).le
    have : 1 ≤ exp (δ * L / 8) := one_le_exp (by positivity)
    linarith
  have hDPx : (D : ℝ) * P ≤ x * a := by
    calc (D : ℝ) * P ≤ (2 * exp (L / 2)) * (2 * exp (δ * L / 8)) :=
          mul_le_mul hDhi hPhi (by positivity) (by positivity)
      _ = exp (log 4 + (L / 2 + δ * L / 8)) := by
          rw [exp_add, exp_add, exp_log (by norm_num)]; ring
      _ ≤ exp (L + -(δ * L / 8)) := by
          rw [exp_le_exp]
          have : log 4 < 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
            have := log_two_lt_d9; push_cast; linarith
          have : δ * L ≤ L / 8 := by
            have := mul_le_mul_of_nonneg_right hδle hL.le; linarith
          linarith
      _ = x * a := by rw [exp_add, ← hxL]
  have hxa : x * a ≤ x := mul_le_of_le_one_right hx0.le ha1
  have hDP : D * P ≤ N := by
    apply Nat.le_floor
    rw [Nat.cast_mul]; linarith
  have hA := card_carmichael_le hδ0 (by linarith) N P D hD1 hP1 hDP
  -- the harmonic part
  have hsum : ∑ k ∈ Icc 1 (D * P), exp (divSum δ k) / k
      ≤ exp (exp (96 * u ^ 2)) * (1 + L) := by
    calc ∑ k ∈ Icc 1 (D * P), exp (divSum δ k) / k
        ≤ ∑ k ∈ Icc 1 (D * P), exp (exp (96 * u ^ 2)) * (1 / k) := by
          refine sum_le_sum fun k hk => ?_
          have hk := mem_Icc.1 hk
          have hkx : (k : ℝ) ≤ x := by
            have : (k : ℝ) ≤ (D * P : ℕ) := by exact_mod_cast hk.2
            rw [Nat.cast_mul] at this; linarith
          have := divSum_le_param h hk.1 hkx
          rw [div_eq_mul_one_div]
          gcongr
      _ = exp (exp (96 * u ^ 2)) * ∑ k ∈ Icc 1 (D * P), (1 : ℝ) / k := by rw [mul_sum]
      _ ≤ exp (exp (96 * u ^ 2)) * (1 + L) := by
          gcongr
          refine (sum_Icc_inv_le _).trans ?_
          have : log ((D * P : ℕ) : ℝ) ≤ L := by
            rcases Nat.eq_zero_or_pos (D * P) with h0 | h0
            · rw [h0]; simp; exact hL.le
            · apply log_le_log (by exact_mod_cast h0)
              rw [Nat.cast_mul]; linarith
          linarith
  have hDδ : (D : ℝ) ^ (-δ) ≤ exp (-(δ * L / 2)) := by
    calc (D : ℝ) ^ (-δ) ≤ (exp (L / 2)) ^ (-δ) :=
          rpow_le_rpow_of_nonpos (exp_pos _) hDlo (by linarith)
      _ = exp (-(δ * L / 2)) := by rw [← exp_mul]; ring_nf
  have hmain : (N : ℝ) * ((D : ℝ) ^ (-δ) * ∑ k ∈ Icc 1 (D * P), exp (divSum δ k) / k)
      ≤ x * a := by
    have hS0 : 0 ≤ ∑ k ∈ Icc 1 (D * P), exp (divSum δ k) / k :=
      sum_nonneg fun _ _ => by positivity
    calc (N : ℝ) * ((D : ℝ) ^ (-δ) * ∑ k ∈ Icc 1 (D * P), exp (divSum δ k) / k)
        ≤ x * (exp (-(δ * L / 2)) * (exp (exp (96 * u ^ 2)) * (1 + L))) := by
          gcongr
      _ = x * exp (-(δ * L / 2) + exp (96 * u ^ 2) + log (1 + L)) := by
          rw [exp_add, exp_add, exp_log (by linarith)]; ring
      _ ≤ x * a := by
          gcongr
          rw [hadef, exp_le_exp]
          have : 0 ≤ δ * L := by positivity
          linarith
  have h2NP : 2 * ((N : ℝ) / P) ≤ 2 * (x * a) := by
    have hPpos : (0 : ℝ) < P := by exact_mod_cast hP1
    gcongr
    rw [div_le_iff₀ hPpos]
    calc (N : ℝ) ≤ x := hNx
      _ = x * a * exp (δ * L / 8) := by
          rw [hadef, mul_assoc, ← exp_add]; simp
      _ ≤ x * a * P := by gcongr
  have htarget : x * exp (-(1 / 64) * (L * log t) / t) = x * exp (-(δ * L / 16)) := by
    congr 2; rw [hδdef]; field_simp; ring
  rw [htarget]
  calc (((Icc 1 N).filter Nat.IsCarmichael).card : ℝ)
      ≤ 2 * ((N : ℝ) / P) + D * P
        + N * ((D : ℝ) ^ (-δ) * ∑ k ∈ Icc 1 (D * P), exp (divSum δ k) / k) := hA
    _ ≤ 4 * (x * a) := by linarith
    _ < x * exp (-(δ * L / 16)) := by
        rw [← mul_assoc, mul_comm 4 x, mul_assoc]
        gcongr
        rw [hadef, show (4 : ℝ) * exp (-(δ * L / 8)) = exp (log 4 + -(δ * L / 8)) by
          rw [exp_add, exp_log (by norm_num)]]
        rw [exp_lt_exp]; linarith

end Erdos1057UpperAux


open Nat Real Filter Set
open scoped Topology Asymptotics

namespace Erdos1057

/--
Let $C(x)$ count the number of Carmichael numbers in the interval $[1,x]$.
-/
noncomputable def carmichaelCounting (x : ℝ) : ℝ :=
  ({n : ℕ | _root_.IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ)

/-- The upstream predicate implies Mathlib's `Nat.IsCarmichael`. -/
lemma isCarmichael_root_imp {n : ℕ} (h : _root_.IsCarmichael n) : n.IsCarmichael := by
  obtain ⟨-, hnp, hn1⟩ := h 1 le_rfl (Nat.coprime_one_right n)
  refine ⟨?_, hnp, fun b hb => ?_⟩
  · rcases (show 2 ≤ n by omega).lt_or_eq with h2 | h2
    · exact h2
    · exact absurd (h2 ▸ Nat.prime_two) hnp
  · rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0
      have : n = 1 := by simpa using hb
      omega
    · exact (h b hb0 hb.symm).1

open Classical in
lemma carmichaelCounting_le (x : ℝ) :
    carmichaelCounting x ≤ (((Finset.Icc 1 ⌊x⌋₊).filter Nat.IsCarmichael).card : ℝ) := by
  unfold carmichaelCounting
  have hsub : {n : ℕ | _root_.IsCarmichael n ∧ (n : ℝ) ≤ x}
      ⊆ ↑((Finset.Icc 1 ⌊x⌋₊).filter Nat.IsCarmichael) := by
    intro n hn
    have hc := isCarmichael_root_imp hn.1
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨⟨by have := hc.two_lt; omega, Nat.le_floor hn.2⟩, hc⟩
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at this
  exact_mod_cast this

open Classical in
/--
Erdős [Er56c] proved $C(x) < x \exp\left(-c \frac{\log x\log\log\log x}{\log\log x}\right)$
for some constant $c>0$.
-/
theorem erdos_1057.variants.upper_bound :
    ∃ c > 0, ∀ᶠ x in atTop,
      carmichaelCounting x < x * Real.exp (-c * (Real.log x * Real.log (Real.log (Real.log x))) /
        Real.log (Real.log x)) := by
  refine ⟨1 / 64, by norm_num, ?_⟩
  have hll : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hll.eventually_ge_atTop ((10 : ℝ) ^ 8), eventually_gt_atTop (1 : ℝ)]
    with x ht hx
  have hP : Erdos1057UpperAux.Params x := ⟨hx, ht⟩
  calc carmichaelCounting x
      ≤ (((Finset.Icc 1 ⌊x⌋₊).filter Nat.IsCarmichael).card : ℝ) :=
        carmichaelCounting_le x
    _ < _ := by
        have := Erdos1057UpperAux.card_carmichael_lt hP
        convert this using 3

end Erdos1057
