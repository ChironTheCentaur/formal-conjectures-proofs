module

public import Mathlib

/-!
# Erdős Problem 535: equal pairwise gcds (four solved variants)

Definitions and statements copied verbatim from `google-deepmind/formal-conjectures` @
`5df6107b116f`, `FormalConjectures/ErdosProblems/535.lean` (the `@[category …, AMS …]`
attributes are dropped, since `FormalConjecturesUtil` is not a dependency here):

* `Erdos535.erdos_535.variants.sunflower_erdos_rado` (Erdős–Rado method, [Er73]),
* `Erdos535.erdos_535.variants.erdos_upper_bound` (`f_r(N) ≤ N^{3/4+ε}`, Erdős [Er64]),
* `Erdos535.erdos_535.variants.abbott_hanson` (`f_r(N) ≤ N^{1/2+ε}`, Abbott–Hanson [AbHa70]),
* `Erdos535.erdos_535.variants.lower_bound` (`f_3(N) ≥ N^{c/log log N}`, Erdős [Er64]).

The open statements (`erdos_535`, `first_open_case`, `sunflower_strong`) are not touched.

*References:*
- [erdosproblems.com/535](https://www.erdosproblems.com/535)
- [Er64] P. Erdős, _On a problem in elementary number theory and a combinatorial problem_. Math.
  Comp. (1964), 644–646.
- [AbHa70] H. L. Abbott and D. Hanson, _An extremal problem in number theory_. Bull. London Math.
  Soc. (1970), 324–326.
- [Er73] P. Erdős, _Problems and results on combinatorial number theory_, in
  *A Survey of Combinatorial Theory*, North-Holland, 1973.

## Proof outline (own write-up; the papers were not reachable)

* `sunflower_erdos_rado`, with `c_r = r`: induction on `k`. Take a maximal pairwise coprime
  subfamily `M` (at most `r - 1` members, else `d = 1` gives a forbidden `r`-set). Every element
  shares a prime with `M`, so it lies in a class `{a : v_p(a) = e}` with `p` among the
  `≤ (r-1)k` primes of `M` and `1 ≤ e ≤ k`. Dividing a class by `p^e` gives a family with
  `Ω = k - e` whose members are prime to `p`, and a coprime sunflower there lifts back with
  kernel `p^e d` (`noC_lift`). The recursion closes via `(r-1) ∑_{j≤k} r^j j! ≤ r^{k+1} k!`.
* `abbott_hanson`: split `a = s·L` into its `y`-smooth part `s` (primes `< y`) and rough part
  `L`. For fixed `s` the rough parts again have no `r` elements with equal pairwise gcd, have
  `y^{Ω(L)} ≤ L ≤ N/s`, so the Erdős–Rado bound gives `#{a : s(a) = s} ≤ (log_y N + 1)(N/s)^β`
  whenever `r·k ≤ y^β` for `y^k ≤ N` (`ah_core`). Summing `s^{-β}` over smooth `s` is at most
  the Euler product `∏_{p<y} (1 - p^{-β})^{-1} ≤ exp(8√y)`. With `β = 1/2 + ε/4` and
  `y = ⌊(ε/32 · log N)^2⌋` all three factors combine to `N^{1/2 + 3ε/4}`.
* `erdos_upper_bound` follows from `abbott_hanson`.
* `lower_bound`: `x = ⌊3 log N⌋`, `k = ⌊log N / log x⌋`, and the `2^k` products choosing one
  prime from each of the pairs `(p_{2i}, p_{2i+1})`, `i < k`. Three distinct choices differ at
  some pair where two of them agree, so the prime-factor intersections (= prime factors of the
  gcds) cannot all be equal. `x^k ≤ N`, and `2k ≤ π(x)` follows from Mathlib's Chebyshev bounds
  `ψ(x) ≤ π(x) log x` and `ψ(x) ≥ x log 2 - log (x+1)`. This gives `c = (log 2)/4`.
-/

@[expose] public section

open ArithmeticFunction
open Filter Real
open scoped omega Omega

namespace Erdos535

/-- No `r`-subset has constant pairwise GCD with coprime quotients. -/
def NoConstantPairwiseGcdCoprimeSubsets (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.card = r →
    ¬ (∃ d, 0 < d ∧ (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d) ∧
      ∀ a ∈ S, ∃ b, a = d * b ∧ Nat.gcd b d = 1)

/--
All elements of `A` are positive and have exactly `k` prime factors,
counted with multiplicity.

Erdős [Er73] explains that Abbott pointed out the ordinary sunflower conjecture
does not seem to suffice for Problem 535; the corrected stronger auxiliary
statement uses $Ω$, not $ω$.
-/
def AllBigOmega (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, 1 ≤ a ∧ Ω a = k

/-- `f r N` is the maximum size of a subset `A ⊆ {1,…,N}` such that no `r`-element
subset of `A` has constant pairwise GCD. -/
noncomputable def f (r N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
    A.card = k}

namespace Proof

open Finset
open scoped Nat

lemma card_primeFactors_le (n : ℕ) : n.primeFactors.card ≤ cardFactors n := by
  rw [cardFactors_apply, ← Nat.toFinset_factors]
  exact List.toFinset_card_le _

/-- Numeric invariant: `(r-1) * ∑_{j ≤ k} r^j j! ≤ r^(k+1) k!`. -/
lemma sum_bound (s : ℕ) : ∀ k : ℕ,
    s * ∑ j ∈ range (k + 1), (s + 1) ^ j * j ! ≤ (s + 1) ^ (k + 1) * k ! := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add]
    have h1 : k ! ≤ (k + 1)! := Nat.factorial_le (Nat.le_succ k)
    have h2 : (s + 1) ^ (k + 1) * k ! ≤ (s + 1) ^ (k + 1) * (k + 1)! :=
      Nat.mul_le_mul_left _ h1
    calc s * ∑ j ∈ range (k + 1), (s + 1) ^ j * j ! + s * ((s + 1) ^ (k + 1) * (k + 1)!)
        ≤ (s + 1) ^ (k + 1) * (k + 1)! + s * ((s + 1) ^ (k + 1) * (k + 1)!) :=
          Nat.add_le_add_right (ih.trans h2) _
      _ = (s + 1) ^ (k + 1 + 1) * (k + 1)! := by ring

/-- Lifting step: if `B` is the set of `a / p^e` for `a ∈ A` with `v_p(a) = e`, a coprime
sunflower in `B` lifts to one in `A`. -/
lemma noC_lift {r p e : ℕ} (hp : p.Prime) {A : Finset ℕ}
    (hA : NoConstantPairwiseGcdCoprimeSubsets r A) :
    NoConstantPairwiseGcdCoprimeSubsets r
      ((A.filter (fun a => a ≠ 0 ∧ a.factorization p = e)).image
        (fun a => a / p ^ a.factorization p)) := by
  intro S hS hcard ⟨d, hd, hpair, hcop⟩
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  -- every element of S is `a / p^e` for an `a ∈ A`, hence `p ∤ b` and `p^e * b ∈ A`
  have hmem : ∀ b ∈ S, p ^ e * b ∈ A ∧ ¬ p ∣ b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (hS hb)
    obtain ⟨haA, ha0, hae⟩ := (mem_filter.1 ha)
    refine ⟨?_, Nat.not_dvd_ordCompl hp ha0⟩
    rw [← hae, Nat.ordProj_mul_ordCompl_eq_self]
    exact haA
  apply hA (S.image (fun b => p ^ e * b))
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    exact (hmem b hb).1
  · rw [card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hpe h), hcard]
  · refine ⟨p ^ e * d, Nat.mul_pos hpe hd, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨b, hb, rfl⟩ := mem_image.1 (show x ∈ S.image _ from hx)
      obtain ⟨c, hc, rfl⟩ := mem_image.1 (show y ∈ S.image _ from hy)
      have hbc : b ≠ c := fun h => hxy (by rw [h])
      rw [Nat.gcd_mul_left, hpair hb hc hbc]
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      obtain ⟨c, rfl, hcd⟩ := hcop b hb
      refine ⟨c, by ring, ?_⟩
      have hpc : ¬ p ∣ c := fun h => (hmem _ hb).2 (dvd_mul_of_dvd_right h d)
      have h1 : Nat.Coprime c (p ^ e) :=
        Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpc))
      exact Nat.Coprime.mul_right h1 hcd

/-- Erdős–Rado for integers with `Ω = k`: `|A| ≤ r^k k!`. -/
theorem erdos_rado (s : ℕ) : ∀ k : ℕ, ∀ A : Finset ℕ, AllBigOmega k A →
    NoConstantPairwiseGcdCoprimeSubsets (s + 1) A → A.card ≤ (s + 1) ^ k * k ! := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk hA
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- all elements equal 1
    have : A ⊆ {1} := by
      intro a ha
      obtain ⟨h1, h2⟩ := hk a ha
      rcases cardFactors_eq_zero_iff_eq_zero_or_one.1 h2 with h | h
      · omega
      · simp [h]
    simpa using card_le_card this
  -- a maximal pairwise coprime subfamily
  set C := A.powerset.filter (fun M : Finset ℕ => (↑M : Set ℕ).Pairwise Nat.Coprime) with hC
  have hCne : C.Nonempty := ⟨∅, by simp [hC]⟩
  obtain ⟨M, hMC, hMmax⟩ := C.exists_max_image card hCne
  obtain ⟨hMA, hMcop⟩ := mem_filter.1 hMC
  rw [mem_powerset] at hMA
  have hMcard : M.card ≤ s := by
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hSM, hScard⟩ := exists_subset_card_eq (show s + 1 ≤ M.card by omega)
    apply hA S (hSM.trans hMA) hScard
    refine ⟨1, one_pos, ?_, ?_⟩
    · intro x hx y hy hxy
      exact hMcop (hSM hx) (hSM hy) hxy
    · intro a _
      exact ⟨a, by ring, Nat.gcd_one_right a⟩
  set P := M.biUnion Nat.primeFactors with hP
  have hPcard : P.card ≤ s * k := by
    calc P.card ≤ ∑ m ∈ M, m.primeFactors.card := card_biUnion_le
      _ ≤ ∑ m ∈ M, k := sum_le_sum (fun m hm => (card_primeFactors_le m).trans (hk m (hMA hm)).2.le)
      _ = M.card * k := by simp
      _ ≤ s * k := Nat.mul_le_mul_right _ hMcard
  -- every element has a prime factor in P
  have hcover : ∀ a ∈ A, ∃ p ∈ P, p ∣ a := by
    intro a ha
    have ha1 : a ≠ 1 := by
      intro h; have := (hk a ha).2; rw [h] at this; simp at this; omega
    have ha0 : a ≠ 0 := by have := (hk a ha).1; omega
    by_cases haM : a ∈ M
    · refine ⟨a.minFac, ?_, Nat.minFac_dvd a⟩
      exact mem_biUnion.2 ⟨a, haM, Nat.mem_primeFactors.2 ⟨Nat.minFac_prime ha1, Nat.minFac_dvd a, ha0⟩⟩
    · by_contra hno
      push Not at hno
      have hins : insert a M ∈ C := by
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset ha hMA), ?_⟩
        rw [coe_insert]
        refine Set.Pairwise.insert hMcop (fun m hm _ => ?_)
        have hcop : Nat.Coprime a m := by
          by_contra hnc
          obtain ⟨q, hq, hqa, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
          have hm0 : m ≠ 0 := by have := (hk m (hMA hm)).1; omega
          exact hno q (mem_biUnion.2 ⟨m, hm, Nat.mem_primeFactors.2 ⟨hq, hqm, hm0⟩⟩) hqa
        exact ⟨hcop, hcop.symm⟩
      have := hMmax _ hins
      rw [card_insert_of_notMem haM] at this
      omega
  -- decomposition by (p, v_p(a))
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hsub : A ⊆ P.biUnion (fun p => (range (k' + 1)).biUnion
      (fun e => A.filter (fun a => a ≠ 0 ∧ a.factorization p = e + 1))) := by
    intro a ha
    obtain ⟨p, hpP, hpa⟩ := hcover a ha
    have hp : p.Prime := by
      obtain ⟨m, _, hm⟩ := mem_biUnion.1 hpP
      exact Nat.prime_of_mem_primeFactors hm
    have ha0 : a ≠ 0 := by have := (hk a ha).1; omega
    have hpos : 0 < a.factorization p := hp.factorization_pos_of_dvd ha0 hpa
    have hle : a.factorization p ≤ k' + 1 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self a p
      have h1 : p ^ a.factorization p ≠ 0 := pow_ne_zero _ hp.ne_zero
      have h2 : a / p ^ a.factorization p ≠ 0 := (Nat.ordCompl_pos p ha0).ne'
      have := congrArg cardFactors h
      rw [cardFactors_mul h1 h2, cardFactors_apply_prime_pow hp, (hk a ha).2] at this
      omega
    refine mem_biUnion.2 ⟨p, hpP, mem_biUnion.2 ⟨a.factorization p - 1, ?_, ?_⟩⟩
    · rw [mem_range]; omega
    · exact mem_filter.2 ⟨ha, ha0, by omega⟩
  have hfib : ∀ p ∈ P, ∀ e ∈ range (k' + 1),
      (A.filter (fun a => a ≠ 0 ∧ a.factorization p = e + 1)).card ≤
        (s + 1) ^ (k' - e) * (k' - e)! := by
    intro p hpP e he
    have hp : p.Prime := by
      obtain ⟨m, _, hm⟩ := mem_biUnion.1 hpP
      exact Nat.prime_of_mem_primeFactors hm
    rw [mem_range] at he
    set F := A.filter (fun a => a ≠ 0 ∧ a.factorization p = e + 1) with hF
    set B := F.image (fun a => a / p ^ a.factorization p) with hB
    have hinj : Set.InjOn (fun a => a / p ^ a.factorization p) F := by
      intro x hx y hy hxy
      have hx' := (mem_filter.1 hx).2
      have hy' := (mem_filter.1 hy).2
      have ex := Nat.ordProj_mul_ordCompl_eq_self x p
      have ey := Nat.ordProj_mul_ordCompl_eq_self y p
      simp only at hxy
      rw [← ex, ← ey, hxy, hx'.2, hy'.2]
    have hBcard : B.card = F.card := card_image_of_injOn hinj
    rw [← hBcard]
    refine ih (k' - e) (by omega) B ?_ ?_
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      obtain ⟨haA, ha0, hae⟩ := mem_filter.1 ha
      refine ⟨Nat.ordCompl_pos p ha0, ?_⟩
      have h := Nat.ordProj_mul_ordCompl_eq_self a p
      have h1 : p ^ a.factorization p ≠ 0 := pow_ne_zero _ hp.ne_zero
      have h2 : a / p ^ a.factorization p ≠ 0 := (Nat.ordCompl_pos p ha0).ne'
      have := congrArg cardFactors h
      rw [cardFactors_mul h1 h2, cardFactors_apply_prime_pow hp, (hk a haA).2] at this
      omega
    · have := noC_lift (e := e + 1) hp hA
      simpa [hB, hF] using this
  calc A.card ≤ (P.biUnion (fun p => (range (k' + 1)).biUnion
        (fun e => A.filter (fun a => a ≠ 0 ∧ a.factorization p = e + 1)))).card := card_le_card hsub
    _ ≤ ∑ p ∈ P, ((range (k' + 1)).biUnion
        (fun e => A.filter (fun a => a ≠ 0 ∧ a.factorization p = e + 1))).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, ∑ e ∈ range (k' + 1),
        (A.filter (fun a => a ≠ 0 ∧ a.factorization p = e + 1)).card :=
          sum_le_sum (fun p _ => card_biUnion_le)
    _ ≤ ∑ p ∈ P, ∑ e ∈ range (k' + 1), (s + 1) ^ (k' - e) * (k' - e)! :=
          sum_le_sum (fun p hp => sum_le_sum (fun e he => hfib p hp e he))
    _ = P.card * ∑ j ∈ range (k' + 1), (s + 1) ^ j * j ! := by
          rw [sum_const, smul_eq_mul]
          congr 1
          have := sum_range_reflect (fun j => (s + 1) ^ j * j !) (k' + 1)
          simpa using this
    _ ≤ (s * (k' + 1)) * ∑ j ∈ range (k' + 1), (s + 1) ^ j * j ! := Nat.mul_le_mul_right _ hPcard
    _ = (k' + 1) * (s * ∑ j ∈ range (k' + 1), (s + 1) ^ j * j !) := by ring
    _ ≤ (k' + 1) * ((s + 1) ^ (k' + 1) * k' !) := Nat.mul_le_mul_left _ (sum_bound s k')
    _ = (s + 1) ^ (k' + 1) * (k' + 1)! := by rw [Nat.factorial_succ]; ring


/-- No `r`-subset with constant pairwise gcd (the condition inside `f`). -/
def Good (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.card = r → ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)

lemma Good.noC {r : ℕ} {A : Finset ℕ} (h : Good r A) :
    NoConstantPairwiseGcdCoprimeSubsets r A :=
  fun S hS hc ⟨d, _, hp, _⟩ => h S hS hc ⟨d, hp⟩

lemma Good.mono {r : ℕ} {A B : Finset ℕ} (hBA : B ⊆ A) (h : Good r A) : Good r B :=
  fun S hS hc => h S (hS.trans hBA) hc

/-- Multiplying by a common factor `m` preserves constant pairwise gcds. -/
lemma Good.lift {r m : ℕ} (hm : m ≠ 0) {A B : Finset ℕ} (h : Good r A)
    (hB : ∀ b ∈ B, m * b ∈ A) : Good r B := by
  intro S hS hc ⟨d, hd⟩
  apply h (S.image (fun b => m * b))
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    exact hB b (hS hb)
  · rw [card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) hxy), hc]
  · refine ⟨m * d, ?_⟩
    intro x hx y hy hxy
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (show x ∈ S.image _ from hx)
    obtain ⟨c, hc', rfl⟩ := mem_image.1 (show y ∈ S.image _ from hy)
    have hbc : b ≠ c := fun h => hxy (by rw [h])
    rw [Nat.gcd_mul_left, hd hb hc' hbc]

/-- The `y`-smooth part of `a` (primes `< y`). -/
noncomputable def sm (y a : ℕ) : ℕ := ∏ p ∈ a.primeFactors.filter (· < y), p ^ a.factorization p

/-- The `y`-rough part of `a` (primes `≥ y`). -/
noncomputable def ro (y a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors.filter (fun p => ¬ p < y), p ^ a.factorization p

lemma sm_mul_ro (y : ℕ) {a : ℕ} (ha : a ≠ 0) : sm y a * ro y a = a := by
  rw [sm, ro, prod_filter_mul_prod_filter_not]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self ha]
  rfl

lemma prime_dvd_of_dvd_part {a q : ℕ} {T : Finset ℕ} (hT : T ⊆ a.primeFactors) (hq : q.Prime)
    (h : q ∣ ∏ p ∈ T, p ^ a.factorization p) : q ∈ T := by
  obtain ⟨p, hpT, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (hT hpT)
  have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqp)
  rwa [this]

lemma sm_mem (y : ℕ) {a : ℕ} (_ha : a ≠ 0) : sm y a ∈ y.smoothNumbers := by
  rw [Nat.mem_smoothNumbers']
  intro q hq hqd
  have := prime_dvd_of_dvd_part (filter_subset _ _) hq hqd
  exact (mem_filter.1 this).2

lemma sm_ne_zero (y : ℕ) {a : ℕ} (ha : a ≠ 0) : sm y a ≠ 0 := by
  intro h; have := sm_mul_ro y ha; rw [h, zero_mul] at this; exact ha this.symm

lemma ro_ne_zero (y : ℕ) {a : ℕ} (ha : a ≠ 0) : ro y a ≠ 0 := by
  intro h; have := sm_mul_ro y ha; rw [h, mul_zero] at this; exact ha this.symm

lemma pow_cardFactors_le {y n : ℕ} (hn : n ≠ 0) (h : ∀ q, q.Prime → q ∣ n → y ≤ q) :
    y ^ cardFactors n ≤ n := by
  rw [cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList hn]
  exact List.pow_length_le_prod _ _ (fun x hx =>
    h x (Nat.prime_of_mem_primeFactorsList hx) (Nat.dvd_of_mem_primeFactorsList hx))

lemma pow_cardFactors_ro_le (y : ℕ) {a : ℕ} (ha : a ≠ 0) : y ^ cardFactors (ro y a) ≤ ro y a := by
  refine pow_cardFactors_le (ro_ne_zero y ha) (fun q hq hqd => ?_)
  have := prime_dvd_of_dvd_part (filter_subset _ _) hq hqd
  exact not_lt.1 (mem_filter.1 this).2

/-- The completely multiplicative weight `n ↦ n^(-β)`. -/
noncomputable def wt (β : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-β)
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma sum_smooth_le {β : ℝ} (hβ : 0 < β) (y : ℕ) (S : Finset ℕ) (hS : ∀ t ∈ S, t ∈ y.smoothNumbers) :
    ∑ t ∈ S, (t : ℝ) ^ (-β) ≤ ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-β))⁻¹ := by
  classical
  have hlt : ∀ {p : ℕ}, p.Prime → ‖wt β p‖ < 1 := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simp only [wt, MonoidHom.coe_mk, OneHom.coe_mk, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hlt y).2
  have := sum_le_hasSum (S.subtype (· ∈ y.smoothNumbers))
    (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hs
  have e := sum_subtype_of_mem (fun t : ℕ => (t : ℝ) ^ (-β)) (p := (· ∈ y.smoothNumbers)) hS
  have hw : ∀ n : ℕ, wt β n = (n : ℝ) ^ (-β) := fun n => rfl
  simp only [hw] at this
  rw [e] at this
  exact this

/-- Abbott–Hanson core: a finite inequality. -/
theorem ah_core {s y N : ℕ} {β : ℝ} (hβ : 0 < β) (hy : 2 ≤ y) (A : Finset ℕ)
    (hAN : A ⊆ Icc 1 N) (hA : Good (s + 1) A)
    (H : ∀ k : ℕ, y ^ k ≤ N → ((s + 1 : ℝ) * k) ≤ (y : ℝ) ^ β) :
    (A.card : ℝ) ≤ (Nat.log y N + 1) * (N : ℝ) ^ β *
      ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-β))⁻¹ := by
  classical
  have hA0 : ∀ a ∈ A, a ≠ 0 := fun a ha => by have := (mem_Icc.1 (hAN ha)).1; omega
  have hAN' : ∀ a ∈ A, a ≤ N := fun a ha => (mem_Icc.1 (hAN ha)).2
  set S := A.image (sm y) with hSdef
  have hcard : A.card = ∑ t ∈ S, (A.filter (fun a => sm y a = t)).card :=
    card_eq_sum_card_fiberwise (fun a ha => mem_image_of_mem _ ha)
  set L := Nat.log y N with hL
  -- fiber bound
  have hfib : ∀ t ∈ S, ((A.filter (fun a => sm y a = t)).card : ℝ) ≤
      (L + 1) * ((N : ℝ) ^ β * (t : ℝ) ^ (-β)) := by
    intro t ht
    obtain ⟨a0, ha0, rfl⟩ := mem_image.1 ht
    set t := sm y a0 with ht'
    have ht0 : t ≠ 0 := sm_ne_zero y (hA0 a0 ha0)
    set G := A.filter (fun a => sm y a = t) with hG
    set B := G.image (ro y) with hB
    have hinj : Set.InjOn (ro y) G := by
      intro x hx z hz hxz
      have hx' := mem_filter.1 hx
      have hz' := mem_filter.1 hz
      rw [← sm_mul_ro y (hA0 x hx'.1), ← sm_mul_ro y (hA0 z hz'.1), hx'.2, hz'.2]
      rw [show ro y x = ro y z from hxz]
    have hBG : B.card = G.card := card_image_of_injOn hinj
    have hBgood : Good (s + 1) B := by
      refine Good.lift ht0 hA (fun b hb => ?_)
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      have ha' := mem_filter.1 ha
      have := sm_mul_ro y (hA0 a ha'.1)
      rw [ha'.2] at this
      rw [this]; exact ha'.1
    -- elements of B
    have hBprop : ∀ b ∈ B, b ≠ 0 ∧ t * b ≤ N ∧ y ^ cardFactors b ≤ b := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      have ha' := mem_filter.1 ha
      refine ⟨ro_ne_zero y (hA0 a ha'.1), ?_, pow_cardFactors_ro_le y (hA0 a ha'.1)⟩
      have := sm_mul_ro y (hA0 a ha'.1)
      rw [ha'.2] at this
      rw [this]; exact hAN' a ha'.1
    have hNpos : N ≠ 0 := by
      have := hAN' a0 ha0; have := hA0 a0 ha0; omega
    have hsub : B ⊆ (range (L + 1)).biUnion (fun k => B.filter (fun b => cardFactors b = k)) := by
      intro b hb
      obtain ⟨hb0, htb, hyb⟩ := hBprop b hb
      refine mem_biUnion.2 ⟨cardFactors b, ?_, mem_filter.2 ⟨hb, rfl⟩⟩
      rw [mem_range, Nat.lt_succ_iff, hL, Nat.le_log_iff_pow_le (by omega) hNpos]
      calc y ^ cardFactors b ≤ b := hyb
        _ ≤ t * b := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht0)
        _ ≤ N := htb
    have hk : ∀ k ∈ range (L + 1), ((B.filter (fun b => cardFactors b = k)).card : ℝ) ≤
        (N : ℝ) ^ β * (t : ℝ) ^ (-β) := by
      intro k _
      set Bk := B.filter (fun b => cardFactors b = k) with hBk
      have hpos : 0 ≤ (N : ℝ) ^ β * (t : ℝ) ^ (-β) := by positivity
      rcases Bk.eq_empty_or_nonempty with h | ⟨b, hb⟩
      · rw [h]; simpa using hpos
      obtain ⟨hbB, hbk⟩ := mem_filter.1 hb
      obtain ⟨hb0, htb, hyb⟩ := hBprop b hbB
      rw [hbk] at hyb
      have htyk : t * y ^ k ≤ N := (Nat.mul_le_mul_left _ hyb).trans htb
      have hykN : y ^ k ≤ N := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht0)).trans htyk
      have hER := erdos_rado s k Bk (fun b hb => by
          obtain ⟨hbB, hbk⟩ := mem_filter.1 hb
          exact ⟨Nat.one_le_iff_ne_zero.2 (hBprop b hbB).1, hbk⟩)
        (Good.noC (Good.mono (filter_subset _ _) hBgood))
      have h1 : (s + 1) ^ k * k ! ≤ ((s + 1) * k) ^ k := by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)
      have hyR : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
      have h2 : (((s + 1) * k : ℕ) : ℝ) ^ k ≤ ((y : ℝ) ^ β) ^ k := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        exact H k hykN
      have h3 : ((y : ℝ) ^ β) ^ k = ((y : ℝ) ^ k) ^ β := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), mul_comm]
      have htR : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
      have h4 : ((y : ℝ) ^ k) ≤ (N : ℝ) / t := by
        rw [le_div_iff₀ htR]
        have : ((t * y ^ k : ℕ) : ℝ) ≤ N := by exact_mod_cast htyk
        push_cast at this; linarith
      have h5 : ((y : ℝ) ^ k) ^ β ≤ ((N : ℝ) / t) ^ β :=
        Real.rpow_le_rpow (by positivity) h4 hβ.le
      have h6 : ((N : ℝ) / t) ^ β = (N : ℝ) ^ β * (t : ℝ) ^ (-β) := by
        rw [Real.div_rpow (by positivity) htR.le, Real.rpow_neg htR.le, div_eq_mul_inv]
      calc (Bk.card : ℝ) ≤ (((s + 1) ^ k * k ! : ℕ) : ℝ) := by exact_mod_cast hER
        _ ≤ (((s + 1) * k : ℕ) : ℝ) ^ k := by exact_mod_cast h1
        _ ≤ _ := h2
        _ = _ := h3
        _ ≤ _ := h5
        _ = _ := h6
    calc (G.card : ℝ) = B.card := by rw [hBG]
      _ ≤ (((range (L + 1)).biUnion (fun k => B.filter (fun b => cardFactors b = k))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ k ∈ range (L + 1), ((B.filter (fun b => cardFactors b = k)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ k ∈ range (L + 1), (N : ℝ) ^ β * (t : ℝ) ^ (-β) := sum_le_sum hk
      _ = (L + 1) * ((N : ℝ) ^ β * (t : ℝ) ^ (-β)) := by simp
  have hSsmooth : ∀ t ∈ S, t ∈ y.smoothNumbers := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    exact sm_mem y (hA0 a ha)
  calc (A.card : ℝ) = ∑ t ∈ S, ((A.filter (fun a => sm y a = t)).card : ℝ) := by
        rw [hcard]; push_cast; rfl
    _ ≤ ∑ t ∈ S, (L + 1) * ((N : ℝ) ^ β * (t : ℝ) ^ (-β)) := sum_le_sum hfib
    _ = (L + 1) * (N : ℝ) ^ β * ∑ t ∈ S, (t : ℝ) ^ (-β) := by
        rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)
    _ ≤ (L + 1) * (N : ℝ) ^ β * ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-β))⁻¹ := by
        apply mul_le_mul_of_nonneg_left (sum_smooth_le hβ y S hSsmooth) (by positivity)


lemma sqrt_step (m : ℝ) (hm : 0 ≤ m) : 2 * √m + (√(m + 1))⁻¹ ≤ 2 * √(m + 1) := by
  have ha := Real.sqrt_nonneg m
  have hb : 0 < √(m + 1) := Real.sqrt_pos.2 (by linarith)
  have ha2 := Real.sq_sqrt hm
  have hb2 := Real.sq_sqrt (show 0 ≤ m + 1 by linarith)
  rw [← sub_nonneg]
  have key : 2 * √m * √(m + 1) ≤ 2 * m + 1 := by
    nlinarith [sq_nonneg (2 * √m * √(m + 1) - (2 * m + 1)), mul_nonneg ha hb.le,
      sq_nonneg (√(m+1) - √m)]
  have : 2 * √(m + 1) - (2 * √m + (√(m + 1))⁻¹) =
      (2 * (m + 1) - 2 * √m * √(m + 1) - 1) / √(m + 1) := by
    field_simp
    nlinarith [ha2, hb2]
  rw [this]
  apply div_nonneg _ hb.le
  linarith

/-- `∑_{n < m+1} n^{-1/2} ≤ 2 √m` (the `n = 0` term is `0`). -/
lemma sum_inv_sqrt_le (m : ℕ) : ∑ n ∈ range (m + 1), (√(n : ℝ))⁻¹ ≤ 2 * √(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have := sqrt_step (m : ℝ) (Nat.cast_nonneg m)
    push_cast
    linarith

lemma prod_euler_le {β : ℝ} (hβ : 1 / 2 ≤ β) (y : ℕ) :
    ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-β))⁻¹ ≤ Real.exp (8 * √(y : ℝ)) := by
  have hfac : ∀ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-β))⁻¹ ≤ Real.exp (4 * (√(p : ℝ))⁻¹) := by
    intro p hp
    have hpr := (Nat.mem_primesBelow.1 hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hp1 : (1 : ℝ) ≤ p := by linarith
    set x := (p : ℝ) ^ (-β) with hx
    have hx0 : 0 ≤ x := Real.rpow_nonneg (by linarith) _
    have hsq : (√(p : ℝ))⁻¹ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith)]
    have hxle : x ≤ (√(p : ℝ))⁻¹ := by
      rw [hsq]; exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hs2 : (√(p : ℝ))⁻¹ ≤ 3 / 4 := by
      have hs : (4 / 3 : ℝ) ≤ √(p : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hx34 : x ≤ 3 / 4 := hxle.trans hs2
    have h1 : (1 - x)⁻¹ ≤ 1 + 4 * x := by
      rw [inv_le_comm₀ (by linarith) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    calc (1 - x)⁻¹ ≤ 1 + 4 * x := h1
      _ ≤ Real.exp (4 * x) := by linarith [Real.add_one_le_exp (4 * x)]
      _ ≤ Real.exp (4 * (√(p : ℝ))⁻¹) := Real.exp_le_exp.2 (by linarith)
  have hsum : ∑ p ∈ y.primesBelow, (√(p : ℝ))⁻¹ ≤ 2 * √(y : ℝ) := by
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [Nat.primesBelow]
    calc ∑ p ∈ y.primesBelow, (√(p : ℝ))⁻¹ ≤ ∑ n ∈ range (y - 1 + 1), (√(n : ℝ))⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [mem_range]; have := (Nat.mem_primesBelow.1 hp).1; omega
          · intros; positivity
      _ ≤ 2 * √((y - 1 : ℕ) : ℝ) := sum_inv_sqrt_le _
      _ ≤ 2 * √(y : ℝ) := by
          gcongr; exact_mod_cast Nat.sub_le y 1
  calc ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-β))⁻¹
      ≤ ∏ p ∈ y.primesBelow, Real.exp (4 * (√(p : ℝ))⁻¹) := by
        apply prod_le_prod₀
        · intro p hp
          have hpr := (Nat.mem_primesBelow.1 hp).2
          have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
          have : (p : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
          exact inv_nonneg.2 (by linarith)
        · exact hfac
    _ = Real.exp (4 * ∑ p ∈ y.primesBelow, (√(p : ℝ))⁻¹) := by
        rw [mul_sum, Real.exp_sum]
    _ ≤ Real.exp (8 * √(y : ℝ)) := Real.exp_le_exp.2 (by linarith)

/-- `f r N` is attained. -/
lemma f_spec {r : ℕ} (hr : 1 ≤ r) (N : ℕ) : ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ Good r A ∧ A.card = f r N := by
  have hne : {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ S ⊆ A, S.card = r → ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
      A.card = k}.Nonempty :=
    ⟨0, ∅, empty_subset _, fun S hS hc => by
      rw [subset_empty.1 hS] at hc; simp at hc; omega, rfl⟩
  have hbdd : BddAbove {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ S ⊆ A, S.card = r → ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
      A.card = k} := by
    refine ⟨N, fun k ⟨A, hA, _, hk⟩ => ?_⟩
    rw [← hk]; simpa using card_le_card hA
  obtain ⟨A, h1, h2, h3⟩ := Nat.sSup_mem hne hbdd
  exact ⟨A, h1, h2, h3⟩

lemma le_f {r N : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hg : Good r A) : A.card ≤ f r N := by
  have hbdd : BddAbove {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ S ⊆ A, S.card = r → ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
      A.card = k} := by
    refine ⟨N, fun k ⟨A, hA, _, hk⟩ => ?_⟩
    rw [← hk]; simpa using card_le_card hA
  exact le_csSup hbdd ⟨A, hA, hg, rfl⟩


open Filter Real in
lemma eventually_log_le (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, 2 * Real.log N + 1 ≤ (N : ℝ) ^ η := by
  have h1 := (isLittleO_log_rpow_atTop hη).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  have h2 := (tendsto_rpow_atTop hη).eventually_ge_atTop 2
  have h3 := eventually_ge_atTop (1 : ℝ)
  have h : ∀ᶠ x : ℝ in atTop, 2 * Real.log x + 1 ≤ x ^ η := by
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx3
    have hp : 0 ≤ x ^ η := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hp] at hx1
    linarith
  exact tendsto_natCast_atTop_atTop.eventually h

lemma one_le_log_of_three_le {y : ℝ} (hy : 3 ≤ y) : 1 ≤ Real.log y := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

open Filter Real in
theorem abbott_hanson_proof {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε > (0 : ℝ), ∀ᶠ (N : ℕ) in atTop, (f r N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  set δ := ε / 32 with hδ
  have hδ0 : 0 < δ := by positivity
  set β := 1 / 2 + ε / 4 with hβ
  set C := 2 * ((s : ℝ) + 1) / δ with hC
  have hC0 : 0 < C := by positivity
  set T0 := max 4 (C ^ (4 / ε) + 1) with hT0
  have E1 : ∀ᶠ N : ℕ in atTop, √T0 / δ ≤ Real.log N :=
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop _)
  have E2 := eventually_log_le (ε / 4) (by positivity)
  have E3 := eventually_ge_atTop (1 : ℕ)
  filter_upwards [E1, E2, E3] with N h1 h2 h3
  set ℓ := Real.log N with hℓ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < N := by linarith
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hN1
  have hT04 : 4 ≤ T0 := le_max_left _ _
  have hT0C : C ^ (4 / ε) + 1 ≤ T0 := le_max_right _ _
  set t := (δ * ℓ) ^ 2 with ht
  have hδℓ : √T0 ≤ δ * ℓ := by
    have := (div_le_iff₀ hδ0).1 h1; linarith
  have htT : T0 ≤ t := by
    have := Real.sq_sqrt (show 0 ≤ T0 by linarith)
    rw [ht]; nlinarith [Real.sqrt_nonneg T0]
  set y := ⌊t⌋₊ with hy
  have hyt : (y : ℝ) ≤ t := Nat.floor_le (by nlinarith)
  have hty : t < y + 1 := Nat.lt_floor_add_one t
  have hy3 : (3 : ℝ) ≤ y := by linarith
  have hy2 : 2 ≤ y := by
    have : (2 : ℝ) < y := by linarith
    exact_mod_cast this.le
  have hyC : C ^ (4 / ε) ≤ y := by linarith
  have hyhalf : t / 4 ≤ y := by linarith
  have hlogy : 1 ≤ Real.log y := one_le_log_of_three_le hy3
  have hypos : (0 : ℝ) < y := by linarith
  -- the hypothesis of `ah_core`
  have H : ∀ k : ℕ, y ^ k ≤ N → ((s + 1 : ℝ) * k) ≤ (y : ℝ) ^ β := by
    intro k hk
    have hkR : (y : ℝ) ^ k ≤ N := by exact_mod_cast hk
    have hkl : (k : ℝ) * Real.log y ≤ ℓ := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hkR
    have hkℓ : (k : ℝ) ≤ ℓ := by nlinarith
    have hsq : δ * ℓ / 2 ≤ (y : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
      nlinarith
    have hpow : C ≤ (y : ℝ) ^ (ε / 4) := by
      calc C = (C ^ (4 / ε)) ^ (ε / 4) := by
              rw [← Real.rpow_mul hC0.le]; field_simp; simp
        _ ≤ (y : ℝ) ^ (ε / 4) := Real.rpow_le_rpow (by positivity) hyC (by positivity)
    have hsplit : (y : ℝ) ^ β = (y : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (ε / 4) := by
      rw [hβ, Real.rpow_add hypos]
    rw [hsplit]
    calc ((s + 1 : ℝ) * k) ≤ (s + 1) * ℓ := by gcongr
      _ = δ * ℓ / 2 * C := by rw [hC]; field_simp
      _ ≤ _ := mul_le_mul hsq hpow hC0.le (by positivity)
  obtain ⟨A, hAN, hAg, hAc⟩ := f_spec (r := s + 1) (by omega) N
  have hcore := ah_core (by positivity) hy2 A hAN hAg H
  rw [hAc] at hcore
  -- bound the three factors
  set L := Nat.log y N with hL
  have hL1 : ((L : ℝ) + 1) ≤ (N : ℝ) ^ (ε / 4) := by
    have hyL : y ^ L ≤ N := Nat.pow_log_le_self y (by omega)
    have h2L : (2 : ℝ) ^ L ≤ N := by
      have : 2 ^ L ≤ N := (Nat.pow_le_pow_left hy2 L).trans hyL
      exact_mod_cast this
    have hLl : (L : ℝ) * Real.log 2 ≤ ℓ := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2L
    have hl2 := Real.log_two_gt_d9
    have : (L : ℝ) ≤ 2 * ℓ := by nlinarith
    linarith
  have hprod := prod_euler_le (β := β) (by rw [hβ]; linarith) y
  have hexp : Real.exp (8 * √(y : ℝ)) ≤ (N : ℝ) ^ (ε / 4) := by
    have hs : √(y : ℝ) ≤ δ * ℓ := by
      rw [Real.sqrt_le_left (by positivity)]; exact hyt
    rw [Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.2
    rw [hδ] at hs; nlinarith
  have hNβ : 0 ≤ (N : ℝ) ^ β := by positivity
  calc (f (s + 1) N : ℝ) ≤ (L + 1) * (N : ℝ) ^ β * ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-β))⁻¹ :=
        hcore
    _ ≤ (N : ℝ) ^ (ε / 4) * (N : ℝ) ^ β * (N : ℝ) ^ (ε / 4) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hL1 hNβ) (hprod.trans hexp)
          (prod_nonneg (fun p hp => ?_)) (by positivity)
        have hpr := (Nat.mem_primesBelow.1 hp).2
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
        have : (p : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
        exact inv_nonneg.2 (by linarith)
    _ = (N : ℝ) ^ ((1 : ℝ) / 2 + 3 * ε / 4) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; rw [hβ]; ring
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)


/-! ### Lower bound: products of one prime from each of `k` disjoint pairs -/

/-- Which member of pair `i` the set `T` picks. -/
def bit (T : Finset ℕ) (i : ℕ) : ℕ := if i ∈ T then 1 else 0

lemma bit_le (T : Finset ℕ) (i : ℕ) : bit T i ≤ 1 := by unfold bit; split_ifs <;> omega

/-- The `b`-th prime of pair `i`. -/
noncomputable def q (i b : ℕ) : ℕ := Nat.nth Nat.Prime (2 * i + b)

lemma q_prime (i b : ℕ) : (q i b).Prime := Nat.prime_nth_prime _

lemma q_inj {i j b b' : ℕ} (hb : b ≤ 1) (hb' : b' ≤ 1) (h : q i b = q j b') : i = j ∧ b = b' := by
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  omega

noncomputable def E (k : ℕ) (T : Finset ℕ) : Finset ℕ := (range k).image (fun i => q i (bit T i))

noncomputable def v (k : ℕ) (T : Finset ℕ) : ℕ := ∏ i ∈ range k, q i (bit T i)

lemma v_eq (k : ℕ) (T : Finset ℕ) : v k T = ∏ p ∈ E k T, p := by
  rw [E, prod_image]
  · rfl
  · intro i _ j _ h
    exact (q_inj (bit_le T i) (bit_le T j) h).1

lemma v_ne_zero (k : ℕ) (T : Finset ℕ) : v k T ≠ 0 :=
  prod_ne_zero_iff.2 (fun _ _ => (q_prime _ _).ne_zero)

lemma primeFactors_v (k : ℕ) (T : Finset ℕ) : (v k T).primeFactors = E k T := by
  rw [v_eq, Nat.primeFactors_prod]
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.1 hp
  exact q_prime _ _

lemma mem_E {k i b : ℕ} {T : Finset ℕ} (hb : b ≤ 1) : q i b ∈ E k T ↔ i < k ∧ b = bit T i := by
  constructor
  · intro h
    obtain ⟨j, hj, hji⟩ := mem_image.1 h
    obtain ⟨rfl, rfl⟩ := q_inj (bit_le T j) hb hji
    exact ⟨mem_range.1 hj, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact mem_image.2 ⟨i, mem_range.2 hi, rfl⟩

lemma v_injOn (k : ℕ) : Set.InjOn (v k) ((range k).powerset : Set (Finset ℕ)) := by
  intro T hT T' hT' h
  have hE : E k T = E k T' := by rw [← primeFactors_v, h, primeFactors_v]
  have hT0 : T ⊆ range k := mem_powerset.1 hT
  have hT0' : T' ⊆ range k := mem_powerset.1 hT'
  ext i
  constructor
  · intro hi
    have hik := mem_range.1 (hT0 hi)
    have : q i 1 ∈ E k T := (mem_E le_rfl).2 ⟨hik, by simp [bit, hi]⟩
    rw [hE] at this
    have := ((mem_E le_rfl).1 this).2
    unfold bit at this; split_ifs at this with h'; exact h'
  · intro hi
    have hik := mem_range.1 (hT0' hi)
    have : q i 1 ∈ E k T' := (mem_E le_rfl).2 ⟨hik, by simp [bit, hi]⟩
    rw [← hE] at this
    have := ((mem_E le_rfl).1 this).2
    unfold bit at this; split_ifs at this with h'; exact h'

lemma v_le {k x : ℕ} (hk : 2 * k ≤ Nat.primeCounting x) (T : Finset ℕ) : v k T ≤ x ^ k := by
  have := prod_le_pow_card (range k) (fun i => q i (bit T i)) x (fun i hi => by
    have hi := mem_range.1 hi
    have hb := bit_le T i
    have : 2 * i + bit T i < Nat.count Nat.Prime (x + 1) := by
      have : Nat.primeCounting x = Nat.count Nat.Prime (x + 1) := rfl
      omega
    have := Nat.nth_lt_of_lt_count this
    unfold q; omega)
  simpa [v] using this

/-- The family is `3`-good: no three members have constant pairwise gcd. -/
lemma good_family (k : ℕ) : Good 3 ((range k).powerset.image (v k)) := by
  classical
  intro S hS hc ⟨d, hd⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hc
  have ha : a ∈ (range k).powerset.image (v k) := hS (by simp)
  have hb : b ∈ (range k).powerset.image (v k) := hS (by simp)
  have hc' : c ∈ (range k).powerset.image (v k) := hS (by simp)
  obtain ⟨T1, hT1, rfl⟩ := mem_image.1 ha
  obtain ⟨T2, hT2, rfl⟩ := mem_image.1 hb
  obtain ⟨T3, hT3, rfl⟩ := mem_image.1 hc'
  have g12 := hd (by simp : v k T1 ∈ ({v k T1, v k T2, v k T3} : Finset ℕ))
    (by simp : v k T2 ∈ ({v k T1, v k T2, v k T3} : Finset ℕ)) hab
  have g13 := hd (by simp : v k T1 ∈ ({v k T1, v k T2, v k T3} : Finset ℕ))
    (by simp : v k T3 ∈ ({v k T1, v k T2, v k T3} : Finset ℕ)) hac
  have g23 := hd (by simp : v k T2 ∈ ({v k T1, v k T2, v k T3} : Finset ℕ))
    (by simp : v k T3 ∈ ({v k T1, v k T2, v k T3} : Finset ℕ)) hbc
  have pf : ∀ T T' : Finset ℕ, (Nat.gcd (v k T) (v k T')).primeFactors = E k T ∩ E k T' := by
    intro T T'
    rw [Nat.primeFactors_gcd (v_ne_zero k T) (v_ne_zero k T'), primeFactors_v, primeFactors_v]
  have e1 : E k T1 ∩ E k T2 = E k T1 ∩ E k T3 := by rw [← pf, ← pf, g12, g13]
  have e2 : E k T1 ∩ E k T2 = E k T2 ∩ E k T3 := by rw [← pf, ← pf, g12, g23]
  have hT12 : T1 ≠ T2 := fun h => hab (by rw [h])
  have hs1 := mem_powerset.1 hT1
  have hs2 := mem_powerset.1 hT2
  -- a coordinate where T1 and T2 differ
  obtain ⟨i, hi⟩ : ∃ i, bit T1 i ≠ bit T2 i := by
    by_contra hall
    push Not at hall
    apply hT12
    ext j
    have := hall j
    unfold bit at this
    split_ifs at this with h1 h2 h2 <;> simp_all
  have hik : i < k := by
    by_contra hge
    have n1 : i ∉ T1 := fun h => hge (mem_range.1 (hs1 h))
    have n2 : i ∉ T2 := fun h => hge (mem_range.1 (hs2 h))
    exact hi (by simp [bit, n1, n2])
  have b1 := bit_le T1 i
  have b2 := bit_le T2 i
  have b3 := bit_le T3 i
  rcases (show bit T3 i = bit T1 i ∨ bit T3 i = bit T2 i by omega) with h3 | h3
  · have hm : q i (bit T1 i) ∈ E k T1 ∩ E k T3 :=
      mem_inter.2 ⟨(mem_E b1).2 ⟨hik, rfl⟩, (mem_E b1).2 ⟨hik, h3.symm⟩⟩
    rw [← e1] at hm
    exact hi ((mem_E b1).1 (mem_inter.1 hm).2).2
  · have hm : q i (bit T2 i) ∈ E k T2 ∩ E k T3 :=
      mem_inter.2 ⟨(mem_E b2).2 ⟨hik, rfl⟩, (mem_E b2).2 ⟨hik, h3.symm⟩⟩
    rw [← e2] at hm
    exact hi (((mem_E b2).1 (mem_inter.1 hm).1).2).symm

/-- Finite lower bound: `2^k ≤ f 3 N` whenever `2k ≤ π(x)` and `x^k ≤ N`. -/
lemma two_pow_le_f {k x N : ℕ} (hk : 2 * k ≤ Nat.primeCounting x) (hN : x ^ k ≤ N) :
    2 ^ k ≤ f 3 N := by
  classical
  have hcard : ((range k).powerset.image (v k)).card = 2 ^ k := by
    rw [card_image_of_injOn (v_injOn k), card_powerset, card_range]
  rw [← hcard]
  apply le_f
  · intro a ha
    obtain ⟨T, _, rfl⟩ := mem_image.1 ha
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (v_ne_zero k T), (v_le hk T).trans hN⟩
  · exact good_family k


open Filter Real in
theorem lower_bound_proof : ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop, (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) ≤ (f 3 N : ℝ) := by
  have hl2 := Real.log_two_gt_d9
  refine ⟨Real.log 2 / 4, by positivity, ?_⟩
  have E : ∀ᶠ N : ℕ in atTop, (10000 : ℝ) ≤ Real.log N :=
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop _)
  filter_upwards [E] with N hℓ
  set ℓ := Real.log N with hℓdef
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [hℓdef, h] at hℓ; simp at hℓ; linarith
    · exact_mod_cast h
  set s := √ℓ with hs
  have hs100 : 100 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hss : s ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  -- the parameter x
  set x := ⌊3 * ℓ⌋₊ with hxdef
  have hx1 : (x : ℝ) ≤ 3 * ℓ := Nat.floor_le (by linarith)
  have hx2 : 3 * ℓ < x + 1 := Nat.lt_floor_add_one _
  have hx3 : (3 : ℝ) ≤ x := by linarith
  set lx := Real.log x with hlx
  have hlx1 : 1 ≤ lx := one_le_log_of_three_le hx3
  set u := Real.log ℓ with hu
  have hu1 : 1 ≤ u := one_le_log_of_three_le (by linarith)
  have hu2 : u ≤ 2 * s := by
    have := Real.log_le_rpow_div (x := ℓ) (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this; rw [hu]; linarith
  have hlxu : lx ≤ 2 * u := by
    have h1 : lx ≤ Real.log (3 * ℓ) := Real.log_le_log (by linarith) hx1
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log 3 ≤ u := Real.log_le_log (by norm_num) (by linarith)
    linarith
  -- the parameter k
  set k := ⌊ℓ / lx⌋₊ with hkdef
  have hk1 : (k : ℝ) ≤ ℓ / lx := Nat.floor_le (by positivity)
  have hk2 : ℓ / lx < k + 1 := Nat.lt_floor_add_one _
  have hklx : (k : ℝ) * lx ≤ ℓ := by rwa [le_div_iff₀ (by linarith)] at hk1
  -- x^k ≤ N
  have hxk : x ^ k ≤ N := by
    have hxpos : (0 : ℝ) < x := by linarith
    have : ((x : ℝ)) ^ k ≤ N := by
      rw [← Real.exp_log (pow_pos hxpos k), ← Real.exp_log hNpos, Real.log_pow]
      exact Real.exp_le_exp.2 hklx
    exact_mod_cast this
  -- 2k ≤ π(x)
  have hkpi : 2 * k ≤ Nat.primeCounting x := by
    have hψ1 := Chebyshev.psi_le_primeCounting_mul_log x
    have hψ2 := Chebyshev.psi_ge x
    have hlog : Real.log ((x : ℝ) + 1) ≤ 4 * s := by
      have := Real.log_le_rpow_div (x := (x : ℝ) + 1) (by positivity)
        (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      have hsq : √((x : ℝ) + 1) ≤ 2 * s := by
        rw [Real.sqrt_le_iff]; constructor <;> nlinarith
      linarith
    have hmain : 2 * (k : ℝ) * lx ≤ (Nat.primeCounting x : ℝ) * lx := by
      nlinarith
    have : (2 * k : ℝ) ≤ Nat.primeCounting x := le_of_mul_le_mul_right hmain (by linarith)
    exact_mod_cast this
  have hf := two_pow_le_f hkpi hxk
  have hfR : (2 : ℝ) ^ k ≤ f 3 N := by exact_mod_cast hf
  refine le_trans ?_ hfR
  -- N^(c / log ℓ) ≤ 2^k
  have hupos : 0 < u := by linarith
  have h4u : 4 * u ≤ ℓ := by nlinarith
  have hq1 : ℓ / (2 * u) ≤ ℓ / lx := div_le_div_of_nonneg_left (by linarith) (by linarith) hlxu
  have hq2 : 1 ≤ ℓ / (4 * u) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hq3 : ℓ / (4 * u) ≤ k := by
    have : ℓ / (2 * u) = 2 * (ℓ / (4 * u)) := by field_simp; ring
    linarith
  rw [Real.rpow_def_of_pos hNpos, ← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity),
    Real.log_pow]
  apply Real.exp_le_exp.2
  rw [← hℓdef]
  have : ℓ * (Real.log 2 / 4 / u) = Real.log 2 * (ℓ / (4 * u)) := by field_simp
  rw [this, mul_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left hq3 (by positivity)

end Proof

/-- Erdős [Er64] proved that $f_r(N) \leq N^{3/4+o(1)}$ for all $r \geq 3$. -/
theorem erdos_535.variants.erdos_upper_bound {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε > (0 : ℝ), ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  intro ε hε
  filter_upwards [Proof.abbott_hanson_proof hr ε hε, eventually_ge_atTop 1] with N hN hN1
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  exact hN.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))

/-- Erdős [Er64] proved that $f_3(N) > N^{c/\log\log N}$ for some constant $c > 0$. -/
theorem erdos_535.variants.lower_bound : ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) ^ (c / log (log (N : ℝ))) ≤ (f 3 N : ℝ) :=
  Proof.lower_bound_proof

/-- Abbott and Hanson [AbHa70] improved Erdős's upper bound to $f_r(N) \leq N^{1/2+o(1)}$
for all $r \geq 3$. -/
theorem erdos_535.variants.abbott_hanson {r : ℕ} (hr : 3 ≤ r) :
    ∀ ε > (0 : ℝ), ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  Proof.abbott_hanson_proof hr

/--
For the stronger $Ω(n)=k$ variant above, the Erdős–Rado method gives the weaker
bound $c_r^k \cdot k!$; see Erdős [Er73].
-/
theorem erdos_535.variants.sunflower_erdos_rado {r : ℕ} (hr : 3 ≤ r) :
    ∃ c_r > (0 : ℝ),
      ∀ k : ℕ, ∀ A : Finset ℕ,
        AllBigOmega k A →
        NoConstantPairwiseGcdCoprimeSubsets r A →
        (A.card : ℝ) ≤ c_r ^ k * (Nat.factorial k) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  refine ⟨(s : ℝ) + 1, by positivity, fun k A hk hA => ?_⟩
  have := Proof.erdos_rado s k A hk hA
  exact_mod_cast this

end Erdos535
