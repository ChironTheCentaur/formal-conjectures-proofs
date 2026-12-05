module

public import Mathlib

/-!
# Erdős Problem 1204: admissible sequences, `A(k)` and `B(k)`

Statements copied verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/1204.lean` (category/AMS attributes dropped):

* `Erdos1204.erdos_1204.variants.A_lower` (Elliott [El65], Polymath [Po14c]),
* `Erdos1204.erdos_1204.variants.A_upper`,
* `Erdos1204.erdos_1204.variants.B_upper`.

*References:*
- [erdosproblems.com/1204](https://www.erdosproblems.com/1204)
- [El65] Elliott, P. D. T. A., *On sequences of integers*. Quart. J. Math. Oxford Ser. (2) 16
  (1965), 35-45.
- [Er80] Erdős, P., *A survey of problems in combinatorial number theory*. Ann. Discrete Math. 6
  (1980), 89-115.
- [Po14c] Polymath, D. H. J., *Variants of the Selberg sieve, and bounded intervals containing
  many primes*. Res. Math. Sci. 1 (2014), Art. 12.
  [arXiv:1407.4897](https://arxiv.org/abs/1407.4897)

## Status

* `A_lower` is proved outright (Mathlib only, standard axioms).
* `A_upper` and `B_upper` are proved from one named hypothesis, `PNTLowerHalf`
  (`π(x) ≥ (1 - δ) x / log x` for large `x`): the lower half of the prime number theorem, which
  Mathlib v4.35.0 does not have. They appear as `erdos_1204.variants.A_upper_of_PNTLowerHalf` and
  `erdos_1204.variants.B_upper_of_PNTLowerHalf`; the upstream `A_upper`/`B_upper` are not claimed.

## Proof outline

* `A_lower` (Selberg's Λ² sieve, Parts 1-4). Let `S` be admissible, `|S| = k`, `S ⊆ [0, m]`, and
  `Y ≥ 1`. For each prime `p ≤ Y` pick the class `r_p` that `S` misses; by CRT there is `t` with
  `t + 1 ≡ -r_p (mod p)`, so `S + t + 1 ⊆ (t, t + m + 1]` consists of integers coprime to
  `P = Y#`. Mathlib's `BoundingSieve` (`ν(d) = 1/d`, `|R_d| ≤ 1`) bounds that sifted count by
  `X · mainSum + errSum` for Λ² weights. With Selberg's weights
  `w_d = μ(d) ν(d)⁻¹ Σ_{d ∣ e ∣ P, e ≤ Y} g(e) / G`, `G = Σ_{l ∣ P, l ≤ Y} g(l)`, the
  diagonalised main sum is exactly `1/G` (`mainSum_selW`) and `|w_d| ≤ 1` by the injection
  `(e, f) ↦ f·(e/d)` (`abs_selW_le_one`), so `errSum ≤ Y²`. Comparing each fibre of
  `n ↦ rad n` with the Euler product over `rad n`-factored numbers gives `G ≥ H_Y ≥ log (Y + 1)`
  (`log_le_bigG`). Hence `k ≤ (m + 1)/log (Y + 1) + Y²` (`card_le_of_admissible`); taking
  `Y = ⌊(m+1)^(1/2 - ε/4)⌋` gives `k ≤ x/((1/2 - ε/4) log k) + x/k^(ε/2)` with `x = A k + 1`,
  so `A k ≥ (1/2 - ε) k log k` for large `k`. `A k` is attained since `{k!·i + 1 : i < k}` is
  admissible (`exists_admissible`).
* `A_upper`, `B_upper` (Part 5). `T k` = the `k` smallest primes above `k` is admissible. From
  `PNTLowerHalf`, `π(t) ≥ π(k) + i + 1` at `t = (1 + ε)(i + 1 + π(k)) log k`, because
  `log t ≤ (1 + ε/4) log k`; so the `(i+1)`-th prime above `k` is `≤ t` (`key_bound`).
  Chebyshev (`π(k) = o(k)`, in Mathlib) then gives `A k ≤ (1 + ε) k log k` and
  `Σ T k ≤ (1/2 + ε) k² log k`.

Related work: laughingbear/erdos-1204-lean (Apache-2.0; linked from upstream PR 8238, not
merged) proves `A_upper` and `B_upper` from `PrimeNumberTheoremAnd`'s `p_n ~ n log n`; it is not
Mathlib-only and no code from it is reused here. The route above was written independently.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos1204

/-- A finite set `S` of natural numbers is *admissible* if it misses at least one residue class
modulo every prime. A sequence $0\leq a_1<\cdots <a_k$ is identified with the set of its values. -/
def IsAdmissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ a ∈ S, (a : ZMod p) ≠ r

/-- $A(k)$: the least possible value of $a_k$ over admissible sequences $0\leq a_1<\cdots <a_k$.
Any $k$ primes larger than $k$ form an admissible set, so `sInf` is a true minimum. -/
noncomputable def A (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset ℕ, S.card = k ∧ IsAdmissible S ∧ ∀ a ∈ S, a ≤ m}

/-- The least possible value of $a_1+\cdots+a_k$ over admissible sequences
$0\leq a_1<\cdots <a_k$. As for `A`, the minimum exists. -/
noncomputable def minSum (k : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ S : Finset ℕ, S.card = k ∧ IsAdmissible S ∧ ∑ a ∈ S, a = s}

/-- $B(k)=\min \frac{a_1+\cdots+a_k}{k}$. -/
noncomputable def B (k : ℕ) : ℝ := (minSum k : ℝ) / k

/-- An admissible set of `k` natural numbers inside `[0, m]` gives `A k ≤ m`. -/
theorem A_le {k m : ℕ} {S : Finset ℕ} (hS : S.card = k) (hadm : IsAdmissible S)
    (hm : ∀ a ∈ S, a ≤ m) : A k ≤ m :=
  Nat.sInf_le ⟨S, hS, hadm, hm⟩

/-! ## Part 1. The Selberg Λ² sieve with Selberg's optimal weights

Mathlib's `BoundingSieve` gives `siftedSum ≤ X · mainSum λ + errSum λ` for Λ² weights and the
diagonalisation of `mainSum`. We add Selberg's choice of weights at level `Y`:
`mainSum = 1 / G` with `G = Σ_{l ∣ P, l ≤ Y} g(l)`, and `|w d| ≤ 1`. -/

namespace SelbergFC

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

variable (s : BoundingSieve) (Y : ℕ)

/-- `G = Σ_{l ∣ P, l ≤ Y} g(l)`. -/
noncomputable def bigG : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors, if l ≤ Y then s.selbergTerms l else 0

/-- `Σ_{d ∣ e ∣ P, e ≤ Y} g(e)`. -/
noncomputable def tailG (d : ℕ) : ℝ :=
  ∑ e ∈ s.prodPrimes.divisors, if d ∣ e ∧ e ≤ Y then s.selbergTerms e else 0

/-- Selberg's weights. -/
noncomputable def selW (d : ℕ) : ℝ :=
  (μ d : ℝ) * (s.nu d)⁻¹ * tailG s Y d / bigG s Y

variable {s Y}

lemma mem_D_pos {d : ℕ} (hd : d ∈ s.prodPrimes.divisors) : 0 < d :=
  Nat.pos_of_mem_divisors hd

lemma g_nonneg {l : ℕ} (hl : l ∈ s.prodPrimes.divisors) : 0 ≤ s.selbergTerms l :=
  (selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le

lemma one_mem_D : 1 ∈ s.prodPrimes.divisors := by
  simp [prodPrimes_ne_zero]

lemma g_one : s.selbergTerms 1 = 1 := selbergTerms_isMultiplicative.map_one

lemma nu_one : s.nu 1 = 1 := s.nu_mult.map_one

lemma bigG_pos (hY : 1 ≤ Y) : 0 < bigG s Y := by
  unfold bigG
  rw [← Finset.add_sum_erase _ _ one_mem_D]
  have h1 : (if 1 ≤ Y then s.selbergTerms 1 else 0) = 1 := by simp [hY, g_one]
  rw [h1]
  have : 0 ≤ ∑ x ∈ s.prodPrimes.divisors.erase 1, (if x ≤ Y then s.selbergTerms x else 0) := by
    refine Finset.sum_nonneg fun l hl => ?_
    split_ifs
    · exact g_nonneg (Finset.mem_of_mem_erase hl)
    · exact le_rfl
  linarith

lemma tailG_one : tailG s Y 1 = bigG s Y := by
  simp [tailG, bigG]

lemma selW_one (hY : 1 ≤ Y) : selW s Y 1 = 1 := by
  simp [selW, tailG_one, nu_one, (bigG_pos hY).ne']

/-- `Σ_{d ∣ e, l ∣ d} μ(d) = [e = l] μ(l)` for squarefree `e` and `l ∣ e`. -/
lemma sum_moebius_multiples {e l : ℕ} (he : Squarefree e) (hle : l ∣ e) :
    (∑ d ∈ e.divisors, if l ∣ d then (μ d : ℝ) else 0) = if e = l then (μ l : ℝ) else 0 := by
  obtain ⟨n, rfl⟩ := hle
  have hl0 : l ≠ 0 := by rintro rfl; simp at he
  have hn0 : n ≠ 0 := by rintro rfl; simp at he
  have hcop : l.Coprime n := Nat.coprime_of_squarefree_mul he
  have hset : (l * n).divisors.filter (fun d => l ∣ d) =
      n.divisors.map ⟨(l * ·), mul_right_injective₀ hl0⟩ := by
    ext x
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hx, -⟩, ⟨c, rfl⟩⟩
      exact ⟨c, ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hl0) hx, hn0⟩, rfl⟩
    · rintro ⟨c, ⟨hc, -⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left l hc, mul_ne_zero hl0 hn0⟩, dvd_mul_right l c⟩
  rw [← Finset.sum_filter, hset, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hmul : ∀ c ∈ n.divisors, (μ (l * c) : ℝ) = μ l * μ c := by
    intro c hc
    have : l.Coprime c := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hc)
    rw [isMultiplicative_moebius.map_mul_of_coprime this]
    push_cast; ring
  rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
  have hz : (∑ c ∈ n.divisors, (μ c : ℝ)) = if n = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply, intCoe_apply] at h
    rw [h]
  rw [hz]
  by_cases h1 : n = 1
  · simp [h1]
  · have : l * n ≠ l := by
      intro h; apply h1
      exact (Nat.mul_eq_left hl0).mp h
    simp [h1, this]

/-- The linear forms of the diagonalised main sum, at Selberg's weights. -/
lemma sum_nu_selW {l : ℕ} (hl : l ∈ s.prodPrimes.divisors) (hY : 1 ≤ Y) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selW s Y d else 0) =
      if l ≤ Y then (μ l : ℝ) * s.selbergTerms l / bigG s Y else 0 := by
  set D := s.prodPrimes.divisors
  have hG := (bigG_pos (s := s) hY).ne'
  have step1 : ∀ d ∈ D, (if l ∣ d then s.nu d * selW s Y d else 0) =
      (∑ e ∈ D, if l ∣ d ∧ d ∣ e ∧ e ≤ Y then (μ d : ℝ) * s.selbergTerms e else 0) / bigG s Y := by
    intro d hd
    have hnu : s.nu d ≠ 0 := nu_ne_zero (Nat.dvd_of_mem_divisors hd)
    unfold selW tailG
    split_ifs with h
    · have e1 : s.nu d * ((μ d : ℝ) * (s.nu d)⁻¹ *
          (∑ e ∈ D, if d ∣ e ∧ e ≤ Y then s.selbergTerms e else 0) / bigG s Y) =
          (μ d : ℝ) * (∑ e ∈ D, if d ∣ e ∧ e ≤ Y then s.selbergTerms e else 0) / bigG s Y := by
        field_simp
      rw [e1, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h' : d ∣ e ∧ e ≤ Y
      · simp [h', h]
      · simp [h', h]
    · simp [h]
  rw [Finset.sum_congr rfl step1, ← Finset.sum_div, Finset.sum_comm]
  have step2 : ∀ e ∈ D, (∑ d ∈ D, if l ∣ d ∧ d ∣ e ∧ e ≤ Y then (μ d : ℝ) * s.selbergTerms e
      else 0) = if e = l ∧ l ≤ Y then (μ l : ℝ) * s.selbergTerms l else 0 := by
    intro e he
    have heP : e ∣ s.prodPrimes := Nat.dvd_of_mem_divisors he
    have hesq : Squarefree e := squarefree_of_dvd_prodPrimes heP
    by_cases hY' : e ≤ Y
    · have : (∑ d ∈ D, if l ∣ d ∧ d ∣ e ∧ e ≤ Y then (μ d : ℝ) * s.selbergTerms e else 0) =
          (∑ d ∈ e.divisors, if l ∣ d then (μ d : ℝ) else 0) * s.selbergTerms e := by
        rw [Finset.sum_mul]
        have hDe : D.filter (· ∣ e) = e.divisors :=
          Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero heP
        rw [← hDe, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases h1 : l ∣ d <;> by_cases h2 : d ∣ e <;> simp [h1, h2, hY']
      rw [this]
      by_cases hle : l ∣ e
      · rw [sum_moebius_multiples hesq hle]
        by_cases hel : e = l
        · subst hel; simp [hY']
        · simp [hel]
      · have h0 : (∑ d ∈ e.divisors, if l ∣ d then (μ d : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun d hd => ?_
          have : ¬ l ∣ d := fun h => hle (h.trans (Nat.dvd_of_mem_divisors hd))
          simp [this]
        have hel : e ≠ l := by rintro rfl; exact hle dvd_rfl
        simp [h0, hel]
    · have hel : ¬ (e = l ∧ l ≤ Y) := by rintro ⟨rfl, h⟩; exact hY' h
      simp [hY', hel]
  rw [Finset.sum_congr rfl step2]
  simp_rw [ite_and]
  rw [Finset.sum_ite_eq' D l]
  simp only [hl, ite_true]
  split_ifs <;> simp

/-- Selberg's weights give main sum `1 / G`. -/
lemma mainSum_selW (hY : 1 ≤ Y) :
    s.mainSum (lambdaSquared (selW s Y)) = (bigG s Y)⁻¹ := by
  rw [mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG := bigG_pos (s := s) hY
  have : ∀ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selW s Y d else 0) ^ 2 =
      (if l ≤ Y then s.selbergTerms l else 0) / bigG s Y ^ 2 := by
    intro l hl
    rw [sum_nu_selW hl hY]
    have hg := (selbergTerms_pos (s := s) (Nat.dvd_of_mem_divisors hl)).ne'
    have hmu : (μ l : ℝ) ^ 2 = 1 := by
      have := moebius_sq_eq_one_of_squarefree
        (squarefree_of_dvd_prodPrimes (s := s) (Nat.dvd_of_mem_divisors hl))
      exact_mod_cast this
    split_ifs
    · field_simp
      rw [hmu]
    · simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  change bigG s Y / bigG s Y ^ 2 = _
  field_simp

/-- `d / φ(d)`-type identity: `(ν d)⁻¹ Σ_{d ∣ e, e ≤ Y} g(e) ≤ G`. -/
lemma nu_inv_mul_tailG_le {d : ℕ} (hd : d ∈ s.prodPrimes.divisors) :
    (s.nu d)⁻¹ * tailG s Y d ≤ bigG s Y := by
  set D := s.prodPrimes.divisors
  have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := (mem_D_pos hd).ne'
  -- rewrite each term
  have key : ∀ e ∈ D, (s.nu d)⁻¹ * (if d ∣ e ∧ e ≤ Y then s.selbergTerms e else 0) =
      ∑ f ∈ D, if d ∣ e ∧ e ≤ Y ∧ f ∣ d then s.selbergTerms (f * (e / d)) else 0 := by
    intro e he
    by_cases h : d ∣ e ∧ e ≤ Y
    · have heP : e ∣ s.prodPrimes := Nat.dvd_of_mem_divisors he
      have hesq : Squarefree e := squarefree_of_dvd_prodPrimes heP
      obtain ⟨u, rfl⟩ := h.1
      have hu : d * u / d = u := Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hd0)
      have hcop : d.Coprime u := Nat.coprime_of_squarefree_mul hesq
      have hge : s.selbergTerms (d * u) = s.selbergTerms d * s.selbergTerms u :=
        selbergTerms_isMultiplicative.map_mul_of_coprime hcop
      have hsum := sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv (s := s) hdP
      simp only [h, and_self, ite_true, true_and, hu]
      rw [hge]
      have : ∀ f ∈ D, (if f ∣ d then s.selbergTerms (f * u) else 0) =
          (if f ∣ d then s.selbergTerms f else 0) * s.selbergTerms u := by
        intro f _
        split_ifs with hf
        · exact selbergTerms_isMultiplicative.map_mul_of_coprime
            (hcop.coprime_dvd_left hf)
        · simp
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum]
      ring
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, mul_zero]
      exact (Finset.sum_eq_zero fun f _ =>
        ite_eq_right_iff.mpr fun h' => absurd ⟨h'.1, h'.2.1⟩ h).symm
  unfold tailG
  rw [Finset.mul_sum, Finset.sum_congr rfl key, ← Finset.sum_product']
  -- injective map (e, f) ↦ f * (e / d)
  rw [← Finset.sum_filter]
  set T := (D ×ˢ D).filter (fun x : ℕ × ℕ => d ∣ x.1 ∧ x.1 ≤ Y ∧ x.2 ∣ d)
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.2 * (x.1 / d)) T := by
    rintro ⟨e1, f1⟩ h1 ⟨e2, f2⟩ h2 heq
    simp only [T, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at h1 h2 heq
    obtain ⟨⟨he1, -⟩, ⟨u1, rfl⟩, -, hf1⟩ := h1
    obtain ⟨⟨he2, -⟩, ⟨u2, rfl⟩, -, hf2⟩ := h2
    have hc1 : d.Coprime u1 := Nat.coprime_of_squarefree_mul
      (squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors he1))
    have hc2 : d.Coprime u2 := Nat.coprime_of_squarefree_mul
      (squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors he2))
    have hu1 : d * u1 / d = u1 := Nat.mul_div_cancel_left u1 (Nat.pos_of_ne_zero hd0)
    have hu2 : d * u2 / d = u2 := Nat.mul_div_cancel_left u2 (Nat.pos_of_ne_zero hd0)
    rw [hu1, hu2] at heq
    have g1 : Nat.gcd (f1 * u1) d = f1 := by
      rw [Nat.Coprime.gcd_mul_right_cancel f1 hc1.symm]; exact Nat.gcd_eq_left hf1
    have g2 : Nat.gcd (f2 * u2) d = f2 := by
      rw [Nat.Coprime.gcd_mul_right_cancel f2 hc2.symm]; exact Nat.gcd_eq_left hf2
    have hf : f1 = f2 := by rw [← g1, ← g2, heq]
    subst hf
    have hf0 : f1 ≠ 0 := by rintro rfl; simp at hf1; exact hd0 hf1
    have : u1 = u2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hf0) heq
    rw [this]
  rw [← Finset.sum_image (g := fun x : ℕ × ℕ => x.2 * (x.1 / d))
    (f := fun l => s.selbergTerms l) hinj]
  unfold bigG
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_product] at hl
    obtain ⟨⟨e, f⟩, ⟨⟨he, -⟩, ⟨u, rfl⟩, heY, hf⟩, rfl⟩ := hl
    have hu : d * u / d = u := Nat.mul_div_cancel_left u (Nat.pos_of_ne_zero hd0)
    simp only [hu]
    have hdvd : f * u ∣ d * u := Nat.mul_dvd_mul_right hf u
    have he0 : d * u ≠ 0 := (mem_D_pos he).ne'
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd.trans (Nat.dvd_of_mem_divisors he), prodPrimes_ne_zero⟩
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hdvd).trans heY
  · intro l hl _
    exact g_nonneg (Finset.mem_filter.mp hl).1

lemma abs_selW_le_one (hY : 1 ≤ Y) {d : ℕ} (hd : d ∈ s.prodPrimes.divisors) :
    |selW s Y d| ≤ 1 := by
  have hG := bigG_pos (s := s) hY
  have hnu := nu_pos_of_dvd_prodPrimes (s := s) (Nat.dvd_of_mem_divisors hd)
  have ht : 0 ≤ tailG s Y d := Finset.sum_nonneg fun e he => by
    split_ifs
    · exact g_nonneg he
    · exact le_rfl
  have hmu : |(μ d : ℝ)| ≤ 1 := by
    have := abs_moebius_le_one (n := d)
    exact_mod_cast this
  unfold selW
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnu), abs_of_nonneg ht,
    abs_of_pos hG, div_le_one hG]
  calc |(μ d : ℝ)| * (s.nu d)⁻¹ * tailG s Y d ≤ 1 * ((s.nu d)⁻¹ * tailG s Y d) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hmu (by positivity)
    _ ≤ bigG s Y := by rw [one_mul]; exact nu_inv_mul_tailG_le hd

lemma selW_eq_zero {d : ℕ} (hdY : Y < d) : selW s Y d = 0 := by
  have : tailG s Y d = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have : ¬ (d ∣ e ∧ e ≤ Y) := by
      rintro ⟨h1, h2⟩
      have := Nat.le_of_dvd (mem_D_pos he) h1
      omega
    simp [this]
  simp [selW, this]

/-- The Selberg sieve bound: `siftedSum ≤ X / G + Y²`, assuming `|R_d| ≤ 1`. -/
theorem siftedSum_le (hY : 1 ≤ Y) (hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ 1) :
    s.siftedSum ≤ s.totalMass / bigG s Y + (Y : ℝ) ^ 2 := by
  have h := siftedSum_le_mainSum_errSum_of_upperMoebius (s := s) _
    (upperMoebius_lambdaSquared (selW s Y) (selW_one hY))
  rw [mainSum_selW hY] at h
  refine h.trans (add_le_add (by rw [div_eq_mul_inv]) ?_)
  set D := s.prodPrimes.divisors
  set w := selW s Y
  -- errSum ≤ Σ_d |λ d| ≤ (Σ |w|)^2 ≤ Y^2
  have h1 : s.errSum (lambdaSquared w) ≤ ∑ d ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D,
      if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
    unfold errSum
    refine Finset.sum_le_sum fun d hd => ?_
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
    calc |lambdaSquared w d| * |s.rem d| ≤ |lambdaSquared w d| * 1 :=
          mul_le_mul_of_nonneg_left (hrem d hd) (abs_nonneg _)
      _ = |lambdaSquared w d| := mul_one _
      _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
          unfold lambdaSquared
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 _ => ?_)
          split_ifs <;> simp [abs_mul]
      _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hx).trans hdP,
              prodPrimes_ne_zero⟩
          · intro _ _ _
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
          refine Finset.sum_le_sum fun d1 _ => ?_
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hx).trans hdP,
              prodPrimes_ne_zero⟩
          · intro _ _ _; split_ifs <;> positivity
  have h2 : (∑ d ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) ≤
      (∑ d ∈ D, |w d|) ^ 2 := by
    rw [Finset.sum_comm]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d2 _ => ?_
    rw [Finset.sum_ite_eq' D (Nat.lcm d1 d2)]
    split_ifs
    · exact le_rfl
    · positivity
  have h3 : (∑ d ∈ D, |w d|) ≤ Y := by
    calc (∑ d ∈ D, |w d|) ≤ ∑ d ∈ D, if d ≤ Y then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun d hd => ?_
          split_ifs with h
          · exact abs_selW_le_one hY hd
          · rw [show w d = 0 from selW_eq_zero (not_le.mp h), abs_zero]
      _ = ((D.filter (· ≤ Y)).card : ℝ) := by rw [Finset.sum_boole]
      _ ≤ ((Finset.Icc 1 Y).card : ℝ) := by
          gcongr
          intro d hd
          simp only [Finset.mem_filter] at hd
          exact Finset.mem_Icc.mpr ⟨mem_D_pos hd.1, hd.2⟩
      _ = Y := by simp
  have h0 : 0 ≤ ∑ d ∈ D, |w d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc s.errSum (lambdaSquared w) ≤ (∑ d ∈ D, |w d|) ^ 2 := h1.trans h2
    _ ≤ (Y : ℝ) ^ 2 := by gcongr

end SelbergFC

/-! ## Part 2. The interval sieve by the primes `≤ Y` -/

namespace IntervalFC

open Finset ArithmeticFunction BoundingSieve SelbergFC

/-- `n ↦ 1/n` as an arithmetic function. -/
noncomputable def invId : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩

lemma invId_apply (n : ℕ) : invId n = (n : ℝ)⁻¹ := rfl

lemma invId_mult : invId.IsMultiplicative := by
  refine ⟨by simp [invId_apply], fun {m n} _ => ?_⟩
  simp [invId_apply, mul_comm]

/-- Sieve the interval `(t, t + x]` by the primes `≤ Y`, with density `ν(d) = 1/d`. -/
noncomputable def theSieve (Y t x : ℕ) : BoundingSieve where
  support := Ioc t (t + x)
  prodPrimes := primorial Y
  prodPrimes_squarefree := squarefree_primorial Y
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := x
  nu := invId
  nu_mult := invId_mult
  nu_pos_of_prime := fun p hp _ => by simp [invId_apply, hp.pos]
  nu_lt_one_of_prime := fun p hp _ => by
    rw [invId_apply]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma card_Ioc_filter_dvd (t x d : ℕ) :
    #{n ∈ Ioc t (t + x) | d ∣ n} = (t + x) / d - t / d := by
  have hU : Ioc 0 t ∪ Ioc t (t + x) = Ioc 0 (t + x) :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le t) (Nat.le_add_right t x)
  have hdisj : Disjoint ({n ∈ Ioc 0 t | d ∣ n}) ({n ∈ Ioc t (t + x) | d ∣ n}) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [← Finset.filter_union, hU, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div] at h
  omega

lemma sieve_rem_abs_le (Y t x d : ℕ) (hd : 0 < d) : |(theSieve Y t x).rem d| ≤ 1 := by
  have hm : (theSieve Y t x).multSum d = (((t + x) / d - t / d : ℕ) : ℝ) := by
    simp only [multSum, theSieve]
    rw [← card_Ioc_filter_dvd, Finset.card_filter]
    push_cast
    rfl
  simp only [rem, hm]
  simp only [theSieve, invId_apply]
  have hle : t / d ≤ (t + x) / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have a1 : (((t + x) / d : ℕ) : ℝ) * d ≤ t + x := by
    exact_mod_cast Nat.div_mul_le_self (t + x) d
  have a2 : (t + x : ℝ) < ((((t + x) / d : ℕ) : ℝ) + 1) * d := by
    have := Nat.lt_div_mul_add (a := t + x) hd
    have : t + x < ((t + x) / d + 1) * d := by rw [add_mul, one_mul]; exact this
    exact_mod_cast this
  have b1 : ((t / d : ℕ) : ℝ) * d ≤ t := by exact_mod_cast Nat.div_mul_le_self t d
  have b2 : (t : ℝ) < (((t / d : ℕ) : ℝ) + 1) * d := by
    have := Nat.lt_div_mul_add (a := t) hd
    have : t < (t / d + 1) * d := by rw [add_mul, one_mul]; exact this
    exact_mod_cast this
  rw [abs_le]
  set a : ℝ := (((t + x) / d : ℕ) : ℝ)
  set b : ℝ := ((t / d : ℕ) : ℝ)
  have key : (a - b) * d - x < d ∧ x - (a - b) * d < d := by
    constructor <;> nlinarith
  have e : a - b - (d : ℝ)⁻¹ * x = ((a - b) * d - x) / d := by field_simp
  rw [e]
  constructor
  · rw [le_div_iff₀ hdR]; linarith [key.2]
  · rw [div_le_iff₀ hdR]; linarith [key.1]

/-- `n ↦ 1/n` as a monoid hom (for the Euler product over `s`-factored numbers). -/
noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by push_cast; rw [mul_inv]

lemma g_eq (Y t x l : ℕ) : (theSieve Y t x).selbergTerms l =
    (l : ℝ)⁻¹ * ∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  rw [selbergTerms_apply]
  rfl

/-- The fibre of `n ↦ rad n` over a squarefree `l` has reciprocal sum at most `g(l)`. -/
lemma fiber_le (Y t x : ℕ) {l : ℕ} (hl : Squarefree l) (F : Finset ℕ)
    (hF : ∀ n ∈ F, n ≠ 0 ∧ ∏ p ∈ n.primeFactors, p = l) :
    (∑ n ∈ F, (n : ℝ)⁻¹) ≤ (theSieve Y t x).selbergTerms l := by
  rw [g_eq]
  have hl0 : l ≠ 0 := hl.ne_zero
  have hdvd : ∀ n ∈ F, l ∣ n := fun n hn => (hF n hn).2 ▸ Nat.prod_primeFactors_dvd n
  have hmem : ∀ n ∈ F, n / l ∈ Nat.factoredNumbers l.primeFactors := by
    intro n hn
    rw [Nat.mem_factoredNumbers']
    intro p hp hpk
    have hpn : p ∣ n := hpk.trans (Nat.div_dvd_of_dvd (hdvd n hn))
    rw [← (hF n hn).2, Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors hq)]
    exact Nat.mem_primeFactors.mpr ⟨hp, hpn, (hF n hn).1⟩
  have hsplit : ∀ n ∈ F, (n : ℝ)⁻¹ = (l : ℝ)⁻¹ * invHom (n / l) := by
    intro n hn
    obtain ⟨c, hc⟩ := hdvd n hn
    have : n / l = c := by rw [hc]; exact Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hl0)
    rw [this, hc]
    simp [invHom, mul_comm]
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
  have hinj : Set.InjOn (fun n => n / l) F := by
    intro a ha b hb hab
    simp only at hab
    obtain ⟨c, rfl⟩ := hdvd a ha
    obtain ⟨d, rfl⟩ := hdvd b hb
    rw [Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hl0),
      Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hl0)] at hab
    rw [hab]
  rw [← Finset.sum_image (f := fun k => invHom k) hinj]
  gcongr
  have hHS := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := invHom) (fun {p} hp => by
      simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk, norm_inv, Real.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) l.primeFactors).2
  have hfilt : (l.primeFactors.filter Nat.Prime) = l.primeFactors :=
    Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [hfilt] at hHS
  have hprod : (∏ p ∈ l.primeFactors, (1 - invHom p)⁻¹) =
      ∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := rfl
  rw [hprod] at hHS
  have himg : ∀ k ∈ F.image (fun n => n / l), k ∈ Nat.factoredNumbers l.primeFactors := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    exact hmem n hn
  rw [← Finset.sum_subtype_of_mem (fun k => invHom k) himg]
  refine sum_le_hasSum _ (fun i _ => ?_) hHS
  simp [invHom]

/-- `Σ_{n ≤ Y} 1/n ≤ G`, hence `G ≥ log (Y + 1)`. -/
lemma log_le_bigG (Y t x : ℕ) : Real.log (Y + 1) ≤ bigG (theSieve Y t x) Y := by
  set s := theSieve Y t x
  have hP : s.prodPrimes = primorial Y := rfl
  have h1 : Real.log (Y + 1) ≤ ∑ n ∈ Icc 1 Y, (n : ℝ)⁻¹ := by
    have := log_add_one_le_harmonic Y
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    exact this
  refine h1.trans ?_
  set rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  set Dy := s.prodPrimes.divisors.filter (· ≤ Y)
  have hmaps : ∀ n ∈ Icc 1 Y, rad n ∈ Dy := by
    intro n hn
    obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
    have hr : rad n ∣ n := Nat.prod_primeFactors_dvd n
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, prodPrimes_ne_zero⟩,
      (Nat.le_of_dvd (by omega) hr).trans hnY⟩
    rw [hP]
    unfold primorial
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold bigG
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
  refine fiber_le Y t x (squarefree_of_dvd_prodPrimes hlP) _ fun n hn => ?_
  obtain ⟨hn, hrad⟩ := Finset.mem_filter.mp hn
  exact ⟨by have := (Finset.mem_Icc.mp hn).1; omega, hrad⟩

/-- The sieve bound for the interval: `#{n ∈ (t, t+x] : (n, P(Y)) = 1} ≤ x / log (Y+1) + Y²`. -/
theorem sifted_le (Y t x : ℕ) (hY : 1 ≤ Y) :
    (theSieve Y t x).siftedSum ≤ x / Real.log (Y + 1) + (Y : ℝ) ^ 2 := by
  have h := siftedSum_le (s := theSieve Y t x) hY (fun d hd =>
    sieve_rem_abs_le Y t x d (Nat.pos_of_mem_divisors hd))
  refine h.trans (add_le_add ?_ le_rfl)
  have hlog : 0 < Real.log (Y + 1) := Real.log_pos (by have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
                                                       linarith)
  exact div_le_div_of_nonneg_left (by simp [theSieve]) hlog (log_le_bigG Y t x)

end IntervalFC

/-! ## Part 3. Admissible sets are sifted sets after a CRT shift -/

open IntervalFC in
/-- An admissible set inside `[0, m]` has at most `(m+1)/log(Y+1) + Y²` elements, for `Y ≥ 1`. -/
theorem card_le_of_admissible {S : Finset ℕ} {m Y : ℕ} (hadm : IsAdmissible S)
    (hm : ∀ a ∈ S, a ≤ m) (hY : 1 ≤ Y) :
    (S.card : ℝ) ≤ (m + 1) / Real.log (Y + 1) + (Y : ℝ) ^ 2 := by
  classical
  set Pr := (Finset.range (Y + 1)).filter Nat.Prime
  let a : ℕ → ℕ := fun p => if h : p.Prime then
    (haveI := Fact.mk h; (-(hadm p h).choose - 1 : ZMod p).val) else 0
  have hs : ∀ i ∈ Pr, id i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2.ne_zero
  have pp : Set.Pairwise (Pr : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
  obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset a id Pr hs pp
  have hcop : ∀ a0 ∈ S, Nat.Coprime (primorial Y) (a0 + t + 1) := by
    intro a0 ha0
    unfold primorial
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have := Fact.mk hpp
    refine (Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hdiv => ?_
    have h0 : ((a0 + t + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    have htp : (t : ZMod p) = (a p : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht p hp)
    have hap : (a p : ZMod p) = -(hadm p hpp).choose - 1 := by
      simp only [a, hpp, ↓reduceDIte]
      exact ZMod.natCast_zmod_val _
    have spec := (hadm p hpp).choose_spec a0 ha0
    apply spec
    push_cast at h0
    rw [htp, hap] at h0
    linear_combination h0
  have hsift : (S.card : ℝ) ≤ (theSieve Y t (m + 1)).siftedSum := by
    set sv := theSieve Y t (m + 1)
    have hinj : Set.InjOn (fun a0 => a0 + t + 1) S := by
      intro x _ y _ h; simp only at h; omega
    have hT : S.image (fun a0 => a0 + t + 1) ⊆ sv.support := by
      intro n hn
      obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp hn
      have := hm a0 ha0
      show a0 + t + 1 ∈ Finset.Ioc t (t + (m + 1))
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    calc (S.card : ℝ) = ∑ n ∈ S.image (fun a0 => a0 + t + 1), (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_image_of_injOn hinj]; simp
      _ = ∑ n ∈ S.image (fun a0 => a0 + t + 1),
            (if Nat.Coprime sv.prodPrimes n then sv.weights n else 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp hn
          have hc : Nat.Coprime sv.prodPrimes (a0 + t + 1) := hcop a0 ha0
          rw [ite_eq_left_iff.mpr fun h => absurd hc h]; rfl
      _ ≤ sv.siftedSum := by
          unfold BoundingSieve.siftedSum
          refine Finset.sum_le_sum_of_subset_of_nonneg hT fun n _ _ => ?_
          split_ifs
          · exact sv.weights_nonneg n
          · exact le_rfl
  refine hsift.trans ((sifted_le Y t (m + 1) hY).trans ?_)
  push_cast
  exact le_rfl

/-! ## Part 4. Existence of admissible sets and the lower bound `A_lower` -/

/-- A `k`-set none of whose elements has a prime factor `≤ k` is admissible. -/
theorem admissible_of_no_small_factor {S : Finset ℕ}
    (h : ∀ a ∈ S, ∀ p : ℕ, p.Prime → p ≤ S.card → ¬ p ∣ a) : IsAdmissible S := by
  intro p hp
  by_cases hpk : p ≤ S.card
  · exact ⟨0, fun a ha h0 => h a ha p hp hpk ((ZMod.natCast_eq_zero_iff a p).mp h0)⟩
  · have : NeZero p := ⟨hp.ne_zero⟩
    have hlt : (S.image (fun a : ℕ => (a : ZMod p))).card <
        (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      exact lt_of_le_of_lt Finset.card_image_le (not_le.mp hpk)
    obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨r, fun a ha har => hr (har ▸ Finset.mem_image_of_mem _ ha)⟩

/-- For every `k` there is an admissible `k`-set: `{k!·i + 1 : i < k}`. -/
theorem exists_admissible (k : ℕ) : ∃ S : Finset ℕ, S.card = k ∧ IsAdmissible S := by
  have hf : 0 < k.factorial := Nat.factorial_pos k
  have hinj : Function.Injective (fun i : ℕ => k.factorial * i + 1) := by
    intro i j h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hf (by omega)
  refine ⟨(Finset.range k).image (fun i => k.factorial * i + 1), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · apply admissible_of_no_small_factor
    intro a ha p hp hpk hdvd
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hpk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    have h1 : p ∣ k.factorial * i := (Nat.dvd_factorial hp.pos hpk).mul_right i
    have : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- `A k` is attained. -/
theorem A_spec (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ IsAdmissible S ∧ ∀ a ∈ S, a ≤ A k := by
  obtain ⟨S, hS, hadm⟩ := exists_admissible k
  have hne : ({m : ℕ | ∃ S : Finset ℕ, S.card = k ∧ IsAdmissible S ∧ ∀ a ∈ S, a ≤ m}).Nonempty :=
    ⟨S.sup id, S, hS, hadm, fun a ha => Finset.le_sup (f := id) ha⟩
  exact Nat.sInf_mem hne

/-- `k ≤ (A k + 1) / log (Y+1) + Y²` for every `Y ≥ 1`, and `k ≤ A k + 1`. -/
theorem k_le_A (k Y : ℕ) (hY : 1 ≤ Y) :
    (k : ℝ) ≤ (A k + 1) / Real.log (Y + 1) + (Y : ℝ) ^ 2 := by
  obtain ⟨S, hS, hadm, hm⟩ := A_spec k
  have := card_le_of_admissible hadm hm hY
  rwa [hS] at this

theorem k_le_A_succ (k : ℕ) : k ≤ A k + 1 := by
  obtain ⟨S, hS, -, hm⟩ := A_spec k
  calc k = S.card := hS.symm
    _ ≤ (Finset.range (A k + 1)).card :=
        Finset.card_le_card fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hm a ha))
    _ = A k + 1 := Finset.card_range _

/--
It is known that $(1/2+o(1))k\log k \leq A(k)$. This lower bound is originally due to Elliott
[El65], but was rediscovered by the Polymath project on bounded gaps between primes [Po14c].
-/
theorem erdos_1204.variants.A_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (1 / 2 - ε) * k * Real.log k ≤ (A k : ℝ) := by
  intro ε hε
  by_cases hε2 : 1 / 2 ≤ ε
  · refine Filter.Eventually.of_forall fun k => ?_
    have h1 : 0 ≤ (k : ℝ) * Real.log k := mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg k)
    have h2 : (1 / 2 - ε) * k * Real.log k = (1 / 2 - ε) * ((k : ℝ) * Real.log k) := by ring
    rw [h2]
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1).trans (Nat.cast_nonneg _)
  replace hε2 : ε < 1 / 2 := not_le.mp hε2
  set θ : ℝ := 1 / 2 - ε / 4 with hθ
  have hθpos : 0 < θ := by rw [hθ]; linarith
  set c : ℝ := (1 / 2 - ε / 2) / θ with hc
  have hc1 : c < 1 := by rw [hc, div_lt_one hθpos, hθ]; linarith
  have hr : 0 < ε / 2 := by linarith
  have E3 : ∀ᶠ k : ℕ in atTop, Real.log k ≤ (1 - c) * (k : ℝ) ^ (ε / 2) := by
    have h := (isLittleO_log_rpow_atTop hr).bound (show 0 < 1 - c by linarith)
    have h' : ∀ᶠ y : ℝ in atTop, Real.log y ≤ (1 - c) * y ^ (ε / 2) := by
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with y hy hy1
      rw [Real.norm_of_nonneg (Real.log_nonneg hy1),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hy
      exact hy
    exact tendsto_natCast_atTop_atTop.eventually h'
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop ⌈2 / ε⌉₊, E3] with k hk3 hkε hlog
  -- setup
  have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkpos : (0 : ℝ) < k := by linarith
  set L := Real.log k with hL
  have hL1 : 1 ≤ L := by
    rw [hL]
    have : Real.exp 1 ≤ k := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hk3R
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) this
  set x : ℝ := (A k : ℝ) + 1 with hx
  have hkx : (k : ℝ) ≤ x := by rw [hx]; exact_mod_cast k_le_A_succ k
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set Y : ℕ := ⌊x ^ θ⌋₊ with hY
  have hxθ1 : 1 ≤ x ^ θ := Real.one_le_rpow hx1 hθpos.le
  have hY1 : 1 ≤ Y := by rw [hY]; exact Nat.le_floor (by simpa using hxθ1)
  have hbound := k_le_A k Y hY1
  rw [← hx] at hbound
  -- log (Y+1) ≥ θ log x ≥ θ L
  have hlogY : θ * L ≤ Real.log (Y + 1) := by
    have h1 : x ^ θ ≤ (Y : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h2 : Real.log (x ^ θ) ≤ Real.log (Y + 1) := Real.log_le_log (by positivity) h1
    rw [Real.log_rpow hxpos] at h2
    have h3 : L ≤ Real.log x := Real.log_le_log hkpos hkx
    nlinarith
  have hθL : 0 < θ * L := by positivity
  -- Y² ≤ x / k^(ε/2)
  have hY2 : (Y : ℝ) ^ 2 ≤ x / (k : ℝ) ^ (ε / 2) := by
    have h1 : (Y : ℝ) ≤ x ^ θ := Nat.floor_le (by positivity)
    have h2 : (Y : ℝ) ^ 2 ≤ x ^ (1 - ε / 2) := by
      have : x ^ (1 - ε / 2) = x ^ θ * x ^ θ := by
        rw [← Real.rpow_add hxpos, hθ]; ring_nf
      rw [this, sq]
      exact mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
    have h3 : x ^ (1 - ε / 2) = x / x ^ (ε / 2) := by rw [Real.rpow_sub hxpos, Real.rpow_one]
    have h4 : (k : ℝ) ^ (ε / 2) ≤ x ^ (ε / 2) := Real.rpow_le_rpow hkpos.le hkx hr.le
    have h5 : 0 < (k : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hkpos _
    rw [h3] at h2
    exact h2.trans (div_le_div_of_nonneg_left hxpos.le h5 h4)
  have hmain : (k : ℝ) ≤ x / (θ * L) + x / (k : ℝ) ^ (ε / 2) := by
    refine hbound.trans (add_le_add ?_ hY2)
    exact div_le_div_of_nonneg_left hxpos.le hθL hlogY
  -- (1/2 - ε/2) k L ≤ x
  have hkr : 0 < (k : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hkpos _
  have hq : L / (k : ℝ) ^ (ε / 2) ≤ 1 - c := by rw [div_le_iff₀ hkr]; exact hlog
  have hq0 : 0 ≤ L / (k : ℝ) ^ (ε / 2) := by positivity
  have ha : 0 ≤ 1 / 2 - ε / 2 := by linarith
  have hstep : (1 / 2 - ε / 2) * L * k ≤ x := by
    calc (1 / 2 - ε / 2) * L * k ≤ (1 / 2 - ε / 2) * L * (x / (θ * L) + x / (k : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = x * c + (1 / 2 - ε / 2) * (L / (k : ℝ) ^ (ε / 2)) * x := by
          rw [hc]; field_simp
      _ ≤ x * c + 1 * (1 - c) * x := by
          gcongr
          · linarith
      _ = x := by ring
  have hεk : 1 ≤ ε / 2 * k * L := by
    have h1 : 2 / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hkε)
    have h2 : 1 ≤ ε / 2 * k := by
      rw [div_le_iff₀ hε] at h1; linarith
    nlinarith
  have : (A k : ℝ) = x - 1 := by rw [hx]; ring
  rw [this]
  nlinarith

/-! ## Part 5. `A_upper` and `B_upper` from the lower half of the prime number theorem

Mathlib (v4.35.0) has Chebyshev's bounds but not the prime number theorem, and both upper bounds
need the sharp constant in `π(x) ≥ (1 - o(1)) x / log x`. We isolate exactly that input as the
named hypothesis `PNTLowerHalf` (a known theorem — it follows from the PNT, proved in Lean in the
`PrimeNumberTheoremAnd` project — not an open problem), and prove both bounds from it. -/

/-- The lower half of the prime number theorem: `π(x) ≥ (1 - δ) x / log x` for large `x`. -/
def PNTLowerHalf : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ x : ℝ in atTop, (1 - δ) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)

namespace UpperFC

open Real

/-- The `n`-th prime (0-indexed). -/
noncomputable abbrev P (n : ℕ) : ℕ := Nat.nth Nat.Prime n

lemma P_prime (n : ℕ) : (P n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

lemma P_inj : Function.Injective P := Nat.nth_injective Nat.infinite_setOfPred_prime

lemma lt_P (k i : ℕ) : k < P (Nat.primeCounting k + i) := by
  by_contra h
  push Not at h
  have h1 : Nat.count Nat.Prime (P (Nat.primeCounting k + i)) < Nat.count Nat.Prime (k + 1) :=
    Nat.count_strict_mono (P_prime _) (Nat.lt_succ_of_le h)
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h1
  have : Nat.count Nat.Prime (k + 1) = Nat.primeCounting k := rfl
  omega

lemma P_le_of_lt (n m : ℕ) (h : n < Nat.primeCounting m) : P n ≤ m := by
  have : n < Nat.count Nat.Prime (m + 1) := h
  exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count this)

lemma primeCounting_le_succ (k : ℕ) : Nat.primeCounting k ≤ k + 1 := Nat.count_le Nat.Prime

/-- The `k` smallest primes above `k`. -/
noncomputable def T (k : ℕ) : Finset ℕ := (Finset.range k).image fun i => P (Nat.primeCounting k + i)

lemma P_shift_inj (k : ℕ) : Function.Injective fun i => P (Nat.primeCounting k + i) :=
  fun i j h => by have := P_inj h; omega

lemma card_T (k : ℕ) : (T k).card = k := by
  rw [T, Finset.card_image_of_injective _ (P_shift_inj k), Finset.card_range]

lemma admissible_T (k : ℕ) : IsAdmissible (T k) := by
  apply admissible_of_no_small_factor
  intro a ha p hp hpk hdvd
  rw [card_T] at hpk
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  have hq := P_prime (Nat.primeCounting k + i)
  have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd
  have := lt_P k i
  omega

/-- Under `PNTLowerHalf`: `p_{π(k)+i} ≤ (1+ε) (i + 1 + π(k)) log k` for all `i < k`, `k` large. -/
theorem key_bound (hPNT : PNTLowerHalf) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ i < k, (P (Nat.primeCounting k + i) : ℝ) ≤
      (1 + ε) * ((i : ℝ) + 1 + Nat.primeCounting k) * Real.log k := by
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (hPNT δ hδ0)
  -- eventual conditions in a real variable
  have hll : ∀ᶠ y : ℝ in atTop, Real.log (Real.log y) ≤ δ / 2 * Real.log y := by
    have h := (isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop).bound
      (show 0 < δ / 2 by linarith)
    filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with y hy hye
    have hl1 : 1 ≤ Real.log y := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hye
    simp only [Function.comp_apply, id] at hy
    rw [Real.norm_of_nonneg (Real.log_nonneg hl1),
      Real.norm_of_nonneg (by linarith)] at hy
    exact hy
  have hc : ∀ᶠ y : ℝ in atTop, Real.log (3 * (1 + ε)) ≤ δ / 2 * Real.log y := by
    have := tendsto_log_atTop.eventually_ge_atTop (Real.log (3 * (1 + ε)) / (δ / 2))
    filter_upwards [this] with y hy
    rw [div_le_iff₀ (by linarith)] at hy
    linarith
  have hx0' : ∀ᶠ y : ℝ in atTop, x0 ≤ (1 + ε) * Real.log y := by
    have := tendsto_log_atTop.eventually_ge_atTop (x0 / (1 + ε))
    filter_upwards [this] with y hy
    rw [div_le_iff₀ (by linarith)] at hy
    linarith
  have hR := (hll.and (hc.and hx0'))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hR, eventually_ge_atTop 3]
    with k ⟨hk1, hk2, hk3⟩ hk
  intro i hi
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  set L := Real.log k with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hkR)
  set N : ℕ := Nat.primeCounting k + (i + 1) with hN
  have hNR : (N : ℝ) = (i : ℝ) + 1 + Nat.primeCounting k := by rw [hN]; push_cast; ring
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hNR]
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ Nat.primeCounting k := Nat.cast_nonneg _
    linarith
  have hN3 : (N : ℝ) ≤ 3 * k := by
    have := primeCounting_le_succ k
    have : N ≤ 3 * k := by omega
    exact_mod_cast this
  set t : ℝ := (1 + ε) * N * L with ht
  have ht0 : x0 ≤ t := by
    calc x0 ≤ (1 + ε) * L := hk3
      _ = (1 + ε) * 1 * L := by ring
      _ ≤ (1 + ε) * N * L := by gcongr
  have htpos : 0 < t := by positivity
  have ht1 : 1 < t := by
    calc (1 : ℝ) < (1 + ε) * 1 * 1 := by linarith
      _ ≤ (1 + ε) * N * L := by gcongr
  -- log t ≤ (1 + δ) L
  have hlogt : Real.log t ≤ (1 + δ) * L := by
    have h1 : t ≤ (3 * (1 + ε)) * k * L := by
      rw [ht]
      have : (1 + ε) * N ≤ (1 + ε) * (3 * k) := by gcongr
      nlinarith
    have h2 : Real.log t ≤ Real.log (3 * (1 + ε) * k * L) := Real.log_le_log htpos h1
    have e : Real.log (3 * (1 + ε) * k * L) = Real.log (3 * (1 + ε)) + L + Real.log L := by
      have a1 : (3 * (1 + ε) : ℝ) ≠ 0 := by positivity
      have a2 : (k : ℝ) ≠ 0 := hkpos.ne'
      have a3 : L ≠ 0 := by linarith
      rw [Real.log_mul (mul_ne_zero a1 a2) a3, Real.log_mul a1 a2]
    rw [e] at h2
    linarith
  have hlogt0 : 0 < Real.log t := Real.log_pos ht1
  have hpi := hx0 t ht0
  -- N ≤ π ⌊t⌋
  have hNle : (N : ℝ) ≤ Nat.primeCounting ⌊t⌋₊ := by
    refine le_trans ?_ hpi
    have e1 : (1 - δ) * t / ((1 + δ) * L) ≤ (1 - δ) * t / Real.log t :=
      div_le_div_of_nonneg_left (by nlinarith) hlogt0 hlogt
    refine le_trans ?_ e1
    rw [le_div_iff₀ (by positivity), ht]
    have : (1 + δ) ≤ (1 - δ) * (1 + ε) := by rw [hδ]; nlinarith
    nlinarith
  have hNlt : Nat.primeCounting k + i < Nat.primeCounting ⌊t⌋₊ := by
    have : N ≤ Nat.primeCounting ⌊t⌋₊ := by exact_mod_cast hNle
    omega
  have := P_le_of_lt _ _ hNlt
  calc (P (Nat.primeCounting k + i) : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast this
    _ ≤ t := Nat.floor_le htpos.le
    _ = (1 + ε) * ((i : ℝ) + 1 + Nat.primeCounting k) * Real.log k := by rw [ht, hNR]

/-- Chebyshev: `π(k) ≤ η k` for large `k`, any `η > 0`. -/
lemma primeCounting_le_eps {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, (Nat.primeCounting k : ℝ) ≤ η * k := by
  have h := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have h2 := tendsto_log_atTop.eventually_ge_atTop ((Real.log 4 + 1) / η)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.and h2),
    eventually_ge_atTop 1] with k ⟨hk, hk2⟩ hk1
  rw [Nat.floor_natCast] at hk
  have h4 : 0 < Real.log 4 + 1 := by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  have hl : 0 < Real.log k := lt_of_lt_of_le (div_pos h4 hη) hk2
  have hk2' : Real.log 4 + 1 ≤ η * Real.log k := by
    rw [div_le_iff₀ hη] at hk2; linarith
  refine hk.trans ?_
  rw [div_le_iff₀ hl]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma sum_range_lin (k : ℕ) (c : ℝ) :
    ∑ i ∈ Finset.range k, ((i : ℝ) + 1 + c) = k * (k + 1) / 2 + k * c := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `A_upper`, for `ε ≤ 1`, from `PNTLowerHalf`. -/
theorem A_upper_aux (hPNT : PNTLowerHalf) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ k : ℕ in atTop, (A k : ℝ) ≤ (1 + ε) * k * Real.log k := by
  filter_upwards [key_bound hPNT (ε := ε / 2) (by linarith) (by linarith),
    primeCounting_le_eps (η := ε / 4) (by linarith), eventually_ge_atTop 1] with k hk hpi hk1
  have hL : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hb : (1 + ε / 2) * ((k : ℝ) + Nat.primeCounting k) * Real.log k ≤
      (1 + ε) * k * Real.log k := by
    have : (1 + ε / 2) * ((k : ℝ) + Nat.primeCounting k) ≤ (1 + ε) * k := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    exact mul_le_mul_of_nonneg_right this hL
  have hpos : 0 ≤ (1 + ε / 2) * ((k : ℝ) + Nat.primeCounting k) * Real.log k := by positivity
  have hle : A k ≤ ⌊(1 + ε / 2) * ((k : ℝ) + Nat.primeCounting k) * Real.log k⌋₊ := by
    refine A_le (card_T k) (admissible_T k) fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hi
    refine Nat.le_floor ((hk i hi).trans ?_)
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    gcongr
  calc (A k : ℝ) ≤ (⌊(1 + ε / 2) * ((k : ℝ) + Nat.primeCounting k) * Real.log k⌋₊ : ℝ) := by
        exact_mod_cast hle
    _ ≤ _ := Nat.floor_le hpos
    _ ≤ _ := hb

/-- `B_upper`, for `ε ≤ 1`, from `PNTLowerHalf`. -/
theorem B_upper_aux (hPNT : PNTLowerHalf) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ k : ℕ in atTop, B k ≤ (1 / 2 + ε) * k * Real.log k := by
  filter_upwards [key_bound hPNT (ε := ε / 2) (by linarith) (by linarith),
    primeCounting_le_eps (η := ε / 8) (by linarith), eventually_ge_atTop 1,
    eventually_ge_atTop ⌈4 / ε⌉₊] with k hk hpi hk1 hkε
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < k := by linarith
  have hL : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hkε' : 4 / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hkε)
  have hhalf : (1 : ℝ) / 2 ≤ ε / 8 * k := by
    rw [div_le_iff₀ hε] at hkε'; linarith
  have hsum : (minSum k : ℝ) ≤ (1 + ε / 2) * Real.log k *
      ((k : ℝ) * (k + 1) / 2 + k * Nat.primeCounting k) := by
    have h1 : minSum k ≤ ∑ a ∈ T k, a := Nat.sInf_le ⟨T k, card_T k, admissible_T k, rfl⟩
    have h2 : (∑ a ∈ T k, a) = ∑ i ∈ Finset.range k, P (Nat.primeCounting k + i) := by
      rw [T, Finset.sum_image fun i _ j _ h => P_shift_inj k h]
    rw [h2] at h1
    calc (minSum k : ℝ) ≤ ((∑ i ∈ Finset.range k, P (Nat.primeCounting k + i) : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = ∑ i ∈ Finset.range k, (P (Nat.primeCounting k + i) : ℝ) := by push_cast; rfl
      _ ≤ ∑ i ∈ Finset.range k, (1 + ε / 2) * ((i : ℝ) + 1 + Nat.primeCounting k) *
            Real.log k := Finset.sum_le_sum fun i hi => hk i (Finset.mem_range.mp hi)
      _ = (1 + ε / 2) * Real.log k *
            ∑ i ∈ Finset.range k, ((i : ℝ) + 1 + Nat.primeCounting k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = _ := by rw [sum_range_lin]
  unfold B
  rw [div_le_iff₀ hkpos]
  refine hsum.trans ?_
  -- (k+1)/2 + π k ≤ k (1/2 + ε/4)
  have h3 : ((k : ℝ) + 1) / 2 + Nat.primeCounting k ≤ k * (1 / 2 + ε / 4) := by nlinarith
  have h4 : (1 + ε / 2) * (1 / 2 + ε / 4) ≤ 1 / 2 + ε := by nlinarith
  have e : (1 + ε / 2) * Real.log k * ((k : ℝ) * (k + 1) / 2 + k * Nat.primeCounting k) =
      (1 + ε / 2) * Real.log k * k * (((k : ℝ) + 1) / 2 + Nat.primeCounting k) := by ring
  rw [e]
  have hk0 : (0 : ℝ) ≤ k := hkpos.le
  calc (1 + ε / 2) * Real.log k * k * (((k : ℝ) + 1) / 2 + Nat.primeCounting k)
      ≤ (1 + ε / 2) * Real.log k * k * (k * (1 / 2 + ε / 4)) := by gcongr
    _ = ((1 + ε / 2) * (1 / 2 + ε / 4)) * (k * Real.log k * k) := by ring
    _ ≤ (1 / 2 + ε) * (k * Real.log k * k) := by gcongr
    _ = (1 / 2 + ε) * k * Real.log k * k := by ring

end UpperFC

open UpperFC in
/--
It is known that $A(k)\leq (1+o(1))k\log k$, by taking the $k$ smallest primes $>k$.

Proved here from `PNTLowerHalf` (the lower half of the prime number theorem, not in Mathlib).
-/
theorem erdos_1204.variants.A_upper_of_PNTLowerHalf (hPNT : PNTLowerHalf) :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (A k : ℝ) ≤ (1 + ε) * k * Real.log k := by
  intro ε hε
  filter_upwards [A_upper_aux hPNT (ε := min ε 1) (lt_min hε one_pos) (min_le_right _ _)]
    with k hk
  refine hk.trans ?_
  have : 0 ≤ (k : ℝ) * Real.log k := mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg k)
  have hm : min ε 1 ≤ ε := min_le_left _ _
  nlinarith

open UpperFC in
/--
Taking the first $k$ primes which are $>k$ implies $B(k)\leq (1/2+o(1))k\log k$.

Proved here from `PNTLowerHalf` (the lower half of the prime number theorem, not in Mathlib).
-/
theorem erdos_1204.variants.B_upper_of_PNTLowerHalf (hPNT : PNTLowerHalf) :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, B k ≤ (1 / 2 + ε) * k * Real.log k := by
  intro ε hε
  filter_upwards [B_upper_aux hPNT (ε := min ε 1) (lt_min hε one_pos) (min_le_right _ _)]
    with k hk
  refine hk.trans ?_
  have : 0 ≤ (k : ℝ) * Real.log k := mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg k)
  have hm : min ε 1 ≤ ε := min_le_left _ _
  nlinarith

end Erdos1204
