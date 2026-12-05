module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ben Green's Open Problem 43: the exponent `α < 1/2` case

Standalone proof of `Green43.green_43.variants.general_exponent_lt_half` from
`google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/43.lean` @ `5df6107b116f`).
The definitions `sievedSet`, `sievedCard`, `SievedLowerBound`, `SievedLowerBoundExp` and the theorem
signature are copied verbatim from upstream.

*Proof.* Let `x = N^α` and `m = ⌊x⌋`. Every prime `p ∈ (m, 2m]` lies in `[x, 2x)`. By an Erdős-style
estimate on the central binomial coefficient (`4^m ≤ m (2m)^{√(2m)} 4^{2m/3} (2m)^k`), the number `k`
of such primes is at least `m^{1-δ}` for large `m`. Take `K = min(k, m/8)` of them. Each residue
class `a(p) mod p` meets `[1, N]` in at least `⌊N/p⌋` points, and two classes for distinct primes
meet in at most `N/(pq) + 1` points. The Bonferroni inequality then gives
`#sieved ≥ K·N/(4m) ≥ N^{1-αδ}/4`, and `δ = ε/(2α)` gives `N^{1-ε}`. The condition `α < 1/2` is
used to make the pairwise term `m² ≤ N^{2α}` negligible against `N`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Green43

open Classical in
/-- The *sieved subset* of `[1, N]`: those `n ∈ [1, N]` with `n ≡ a p (mod p)` for some prime
`p` in the range `lo ≤ p < hi`. This is the set counted in `green_43`. -/
noncomputable def sievedSet (N : ℕ) (a : ℕ → ℤ) (lo hi : ℝ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
  lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧ (p : ℤ) ∣ ((n : ℤ) - a p)

/-- The size of the sieved subset `sievedSet N a lo hi`. -/
noncomputable def sievedCard (N : ℕ) (a : ℕ → ℤ) (lo hi : ℝ) : ℕ :=
  (sievedSet N a lo hi).card

/--
[Gr24, Comments to Problem 43] The statement that the lower bound `N^{1-o(1)}` holds for the
sieved set, where for each `N` the sieving primes range over `[lo N, hi N)`. Problem 43 is the
case `lo N = N^{0.51}`, `hi N = 2 N^{0.51}`; the minor variants only change this range.
-/
def SievedLowerBound (lo hi : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ, (N : ℝ) ^ (1 - ε) ≤ sievedCard N a (lo N) (hi N)

/-- The exponent-`α` instance of Problem 43: the `N^{1-o(1)}` lower bound for sieving primes in
`[N^α, 2 N^α)`. Problem 43 is `SievedLowerBoundExp 0.51`. -/
def SievedLowerBoundExp (α : ℝ) : Prop :=
  SievedLowerBound (fun N => (N : ℝ) ^ α) (fun N => 2 * (N : ℝ) ^ α)

section Proof

open Nat Finset

theorem small_part (n : ℕ) (n_pos : 0 < n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (centralBinom n).factorization p
      ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  change ∏ x ∈ Finset.range (2 * n / 3 + 1), f x ≤ _
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : #(Finset.Icc 1 (sqrt (2 * n))) = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

/-- The primes in `(n, 2n]`. -/
def bigPrimes (n : ℕ) : Finset ℕ := (Finset.Ioc n (2 * n)).filter Nat.Prime

theorem large_part (n : ℕ) (n_large : 2 < n) :
    ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), p ^ (centralBinom n).factorization p
      ≤ (2 * n) ^ #(bigPrimes n) := by
  classical
  calc ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), p ^ (centralBinom n).factorization p
      ≤ ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1),
          (if p.Prime ∧ n < p then 2 * n else 1) := by
        refine Finset.prod_le_prod fun p hp => ?_
        rw [Finset.mem_Ico] at hp
        split_ifs with h
        · exact pow_factorization_choose_le (by omega)
        · by_cases hpr : p.Prime
          · have hle : p ≤ n := by
              by_contra hc; exact h ⟨hpr, by omega⟩
            have h3 : 2 * n < 3 * p := by
              have := hp.1
              rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by norm_num)] at this
              linarith
            rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hle h3, pow_zero]
          · rw [factorization_eq_zero_of_not_prime _ hpr, pow_zero]
    _ = (2 * n) ^ #((Finset.Ico (2 * n / 3 + 1) (2 * n + 1)).filter (fun p => p.Prime ∧ n < p)) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    _ ≤ (2 * n) ^ #(bigPrimes n) := by
        apply pow_le_pow_right₀ (by omega)
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ico] at hp
        simp only [bigPrimes, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hp.2.2, by omega⟩, hp.2.1⟩

theorem four_pow_le (n : ℕ) (n_large : 4 ≤ n) :
    4 ^ n ≤ n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ #(bigPrimes n)) := by
  have h1 := (four_pow_lt_mul_centralBinom n n_large).le
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  rw [← prod_pow_factorization_centralBinom n,
    ← Finset.prod_range_mul_prod_Ico _ (show 2 * n / 3 + 1 ≤ 2 * n + 1 by omega)]
  exact mul_le_mul' (small_part n (by omega)) (large_part n (by omega))

open Filter in
theorem log_four_pow_le (n : ℕ) (n_large : 4 ≤ n) :
    (n : ℝ) * Real.log 4 ≤ Real.log n + Real.sqrt (2 * n) * Real.log (2 * n) + (2 * n / 3 : ℝ) * Real.log 4
      + (#(bigPrimes n) : ℝ) * Real.log (2 * n) := by
  have h := four_pow_le n n_large
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2n : (0 : ℝ) < 2 * n := by positivity
  have hR : ((4 : ℝ) ^ n) ≤ (n : ℝ) * ((2 * n : ℝ) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3)
      * (2 * n : ℝ) ^ #(bigPrimes n)) := by exact_mod_cast h
  have := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_mul hn.ne' (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at this
  have hs : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * n) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n); push_cast at this; exact this
  have ht : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * n / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3); push_cast at this; exact this
  have hl2 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith [show (4 : ℝ) ≤ n by exact_mod_cast n_large])
  have hl4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hs hl2, mul_le_mul_of_nonneg_right ht hl4]

open Filter in
theorem bigPrimes_large (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - δ) ≤ #(bigPrimes n) := by
  have h1 := (isLittleO_log_rpow_atTop hδ).bound (show (0 : ℝ) < 1 / 40 by norm_num)
  have h2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 80 by norm_num)
  have h1' := tendsto_natCast_atTop_atTop.eventually h1
  have h2' := tendsto_natCast_atTop_atTop.eventually h2
  filter_upwards [h1', h2', eventually_ge_atTop 4] with n hn1 hn2 hn4
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (by positivity)] at hn1 hn2
  have key := log_four_pow_le n hn4
  have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    have : Real.log (2 : ℝ) ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsq : Real.sqrt (2 * n) ≤ 3 / 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hsqn : (n : ℝ) ^ (1 / 2 : ℝ) ≤ n := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hlog4 : (1.38 : ℝ) ≤ Real.log 4 := by
    have := Real.log_two_gt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hk0 : (0 : ℝ) ≤ #(bigPrimes n) := by positivity
  have hl2n : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  -- k * 2L ≥ 0.4 n
  have hA : Real.sqrt (2 * n) * Real.log (2 * n) ≤ 3 / 80 * n := by
    calc Real.sqrt (2 * n) * Real.log (2 * n) ≤ (3 / 2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log n) :=
          mul_le_mul hsq hlog2n hl2n (by positivity)
      _ = 3 * ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n) := by ring
      _ ≤ 3 * ((n : ℝ) ^ (1 / 2 : ℝ) * (1 / 80 * (n : ℝ) ^ (1 / 2 : ℝ))) := by gcongr
      _ = 3 / 80 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 3 / 80 * n := by rw [← Real.rpow_add hn0]; norm_num
  have hB : Real.log (n : ℝ) ≤ 1 / 80 * n := by linarith
  have hC : (2 / 5 : ℝ) * n ≤ #(bigPrimes n) * (2 * Real.log n) := by
    have : (#(bigPrimes n) : ℝ) * Real.log (2 * n) ≤ #(bigPrimes n) * (2 * Real.log n) :=
      mul_le_mul_of_nonneg_left hlog2n hk0
    nlinarith
  -- n^(1-δ) = n / n^δ ≤ n / (40 L) ≤ k
  have hpow : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ = n := by
    rw [← Real.rpow_add hn0]; simp
  have hnd : 0 < (n : ℝ) ^ δ := by positivity
  have : (n : ℝ) ^ (1 - δ) * (40 * Real.log n) ≤ n := by
    calc (n : ℝ) ^ (1 - δ) * (40 * Real.log n) ≤ (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ := by
          gcongr; linarith
      _ = n := hpow
  by_contra hcon
  push Not at hcon
  have : (#(bigPrimes n) : ℝ) * (2 * Real.log n) < (n : ℝ) ^ (1 - δ) * (2 * Real.log n) :=
    mul_lt_mul_of_pos_right hcon (by positivity)
  nlinarith

/-- The residue class of `r` modulo `p` inside `[1, N]`. -/
def classSet (N p : ℕ) (r : ℤ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (p : ℤ) ∣ n - r

theorem classSet_card_ge (N p : ℕ) (r : ℤ) (hp : 1 ≤ p) : N / p ≤ #(classSet N p r) := by
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  set m : ℤ := r % (p : ℤ) with hm
  have hm_nonneg : 0 ≤ m := Int.emod_nonneg _ hp0.ne'
  have hm_lt : m < (p : ℤ) := Int.emod_lt_of_pos _ hp0
  have hdvd : (p : ℤ) ∣ (m - r) := by
    rw [hm, Int.emod_def]; exact ⟨-(r / (p : ℤ)), by ring⟩
  set s : ℤ := if m = 0 then (p : ℤ) else m with hs
  have hs1 : 1 ≤ s := by rw [hs]; split <;> omega
  have hs2 : s ≤ p := by rw [hs]; split <;> omega
  have hsd : (p : ℤ) ∣ s - r := by
    rw [hs]; split
    · rename_i h
      have : (p : ℤ) ∣ r := by
        have := dvd_sub (dvd_refl (p : ℤ)) hdvd
        simpa [h] using this
      exact dvd_sub (dvd_refl _) this
    · exact hdvd
  have hNp : ((N / p : ℕ) : ℤ) * p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
  calc N / p = #(Finset.range (N / p)) := by simp
    _ ≤ #(classSet N p r) := by
      apply Finset.card_le_card_of_injOn (fun j : ℕ => s + (j : ℤ) * p)
      · intro j hj
        simp only [Finset.coe_range, Set.mem_Iio] at hj
        simp only [classSet, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
        have hj' : ((j : ℤ) + 1) * p ≤ ((N / p : ℕ) : ℤ) * p := by
          apply mul_le_mul_of_nonneg_right _ hp0.le
          exact_mod_cast hj
        refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
        have : s + (j : ℤ) * p - r = (s - r) + j * p := by ring
        rw [this]; exact dvd_add hsd (dvd_mul_left _ _)
      · intro i _ j _ hij
        simp only at hij
        have : (i : ℤ) * p = j * p := by linarith
        exact_mod_cast mul_right_cancel₀ hp0.ne' this

theorem card_le_of_pairwise_dvd (N d : ℕ) (hd : 1 ≤ d) (S : Finset ℤ)
    (hS : S ⊆ Finset.Icc (1 : ℤ) N) (hpair : ∀ x ∈ S, ∀ y ∈ S, (d : ℤ) ∣ x - y) :
    #S ≤ N / d + 1 := by
  have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  calc #S ≤ #(Finset.range (N / d + 1)) := by
        apply Finset.card_le_card_of_injOn (fun x => ((x - 1) / (d : ℤ)).toNat)
        · intro x hx
          have hx' := Finset.mem_Icc.mp (hS hx)
          simp only [Finset.coe_range, Set.mem_Iio]
          have h1 : 0 ≤ (x - 1) / (d : ℤ) := Int.ediv_nonneg (by omega) hd0.le
          have h2 : (x - 1) / (d : ℤ) ≤ (N : ℤ) / (d : ℤ) :=
            Int.ediv_le_ediv hd0 (by omega)
          have h3 : (N : ℤ) / (d : ℤ) = ((N / d : ℕ) : ℤ) := by push_cast; rfl
          omega
        · intro x hx y hy hxy
          simp only at hxy
          have hx' := Finset.mem_Icc.mp (hS hx)
          have hy' := Finset.mem_Icc.mp (hS hy)
          have h1 : 0 ≤ (x - 1) / (d : ℤ) := Int.ediv_nonneg (by omega) hd0.le
          have h2 : 0 ≤ (y - 1) / (d : ℤ) := Int.ediv_nonneg (by omega) hd0.le
          have hq : (x - 1) / (d : ℤ) = (y - 1) / (d : ℤ) := by omega
          have hr : (x - 1) % (d : ℤ) = (y - 1) % (d : ℤ) := by
            have : (x - 1) ≡ (y - 1) [ZMOD (d : ℤ)] := by
              rw [Int.modEq_iff_dvd]
              have := hpair y hy x hx
              have e : y - 1 - (x - 1) = y - x := by ring
              rw [e]; exact this
            exact this
          have ex := Int.mul_ediv_add_emod (x - 1) (d : ℤ)
          have ey := Int.mul_ediv_add_emod (y - 1) (d : ℤ)
          rw [hq, hr] at ex
          linarith
    _ = N / d + 1 := by simp

theorem bonferroni (P : Finset ℕ) (A : ℕ → Finset ℤ) :
    ∑ p ∈ P, #(A p) ≤ #(P.biUnion A) + ∑ p ∈ P, ∑ q ∈ P.erase p, #(A p ∩ A q) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hq ih =>
    rw [Finset.sum_insert hq, Finset.biUnion_insert, Finset.sum_insert hq,
      Finset.erase_insert hq]
    have hU := Finset.card_union_add_card_inter (A q) (P.biUnion A)
    have hI : #(A q ∩ P.biUnion A) ≤ ∑ p ∈ P, #(A q ∩ A p) := by
      rw [Finset.inter_biUnion]; exact Finset.card_biUnion_le
    have hmono : ∑ p ∈ P, ∑ r ∈ P.erase p, #(A p ∩ A r)
        ≤ ∑ p ∈ P, ∑ r ∈ (insert q P).erase p, #(A p ∩ A r) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum_of_subset
      intro r hr
      rw [Finset.mem_erase] at hr ⊢
      exact ⟨hr.1, Finset.mem_insert_of_mem hr.2⟩
    omega

theorem inter_pairwise (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (r s : ℤ) :
    ∀ x ∈ classSet N p r ∩ classSet N q s, ∀ y ∈ classSet N p r ∩ classSet N q s,
      ((p * q : ℕ) : ℤ) ∣ x - y := by
  intro x hx y hy
  simp only [classSet, Finset.mem_inter, Finset.mem_filter] at hx hy
  have h1 : (p : ℤ) ∣ x - y := by
    have := dvd_sub hx.1.2 hy.1.2; rwa [show x - r - (y - r) = x - y by ring] at this
  have h2 : (q : ℤ) ∣ x - y := by
    have := dvd_sub hx.2.2 hy.2.2; rwa [show x - s - (y - s) = x - y by ring] at this
  have hcop : IsCoprime (p : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes hp hq).mpr hpq
  push_cast
  exact hcop.mul_dvd h1 h2

theorem inter_card_le (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (r s : ℤ) :
    #(classSet N p r ∩ classSet N q s) ≤ N / (p * q) + 1 := by
  apply card_le_of_pairwise_dvd N (p * q) (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero hp.ne_zero hq.ne_zero))
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
  · exact inter_pairwise N p q hp hq hpq r s

theorem mem_bigPrimes_range (m p : ℕ) (hm : 2 ≤ m) (hp : p ∈ bigPrimes m) (x : ℝ)
    (hmx : (m : ℝ) ≤ x) (hxm : x < m + 1) : p.Prime ∧ x ≤ p ∧ (p : ℝ) < 2 * x ∧ m < p ∧ p ≤ 2 * m := by
  simp only [bigPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
  have h3 : p ≠ 2 * m := by
    rintro rfl
    have := hpr.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 m)
    omega
  have h4 : p + 1 ≤ 2 * m := by omega
  have h5 : (m : ℝ) + 1 ≤ p := by exact_mod_cast h1
  have h6 : (p : ℝ) + 1 ≤ 2 * m := by exact_mod_cast h4
  refine ⟨hpr, by linarith, by linarith, h1, h2⟩

theorem sieve_nat (N m : ℕ) (a : ℕ → ℤ) (x : ℝ) (hm : 2 ≤ m) (hmx : (m : ℝ) ≤ x)
    (hxm : x < m + 1) (P : Finset ℕ) (hP : P ⊆ bigPrimes m) :
    #P * (N / (2 * m)) ≤ sievedCard N a x (2 * x) + #P * #P * (N / (m * m) + 1) := by
  classical
  have hsub : P.biUnion (fun p => classSet N p (a p)) ⊆ sievedSet N a x (2 * x) := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    obtain ⟨p, hpP, hn⟩ := hn
    obtain ⟨hpr, hxp, hp2, -, -⟩ := mem_bigPrimes_range m p hm (hP hpP) x hmx hxm
    simp only [classSet, Finset.mem_filter] at hn
    simp only [sievedSet, Finset.mem_filter]
    exact ⟨hn.1, p, hpr, hxp, hp2, hn.2⟩
  have hcard := Finset.card_le_card hsub
  have hB := bonferroni P (fun p => classSet N p (a p))
  have hlow : #P * (N / (2 * m)) ≤ ∑ p ∈ P, #(classSet N p (a p)) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hpP
    obtain ⟨hpr, -, -, -, hp2m⟩ := mem_bigPrimes_range m p hm (hP hpP) x hmx hxm
    exact (Nat.div_le_div_left hp2m hpr.pos).trans (classSet_card_ge N p (a p) hpr.one_lt.le)
  have hup : ∑ p ∈ P, ∑ q ∈ P.erase p, #(classSet N p (a p) ∩ classSet N q (a q))
      ≤ #P * #P * (N / (m * m) + 1) := by
    calc ∑ p ∈ P, ∑ q ∈ P.erase p, #(classSet N p (a p) ∩ classSet N q (a q))
        ≤ ∑ p ∈ P, ∑ q ∈ P, (N / (m * m) + 1) := by
          apply Finset.sum_le_sum
          intro p hpP
          refine (Finset.sum_le_sum_of_subset (Finset.erase_subset p P)).trans' ?_
          apply Finset.sum_le_sum
          intro q hq
          obtain ⟨hpq, hqP⟩ := Finset.mem_erase.mp hq
          obtain ⟨hpr, -, -, hmp, -⟩ := mem_bigPrimes_range m p hm (hP hpP) x hmx hxm
          obtain ⟨hqr, -, -, hmq, -⟩ := mem_bigPrimes_range m q hm (hP hqP) x hmx hxm
          refine (inter_card_le N p q hpr hqr (Ne.symm hpq) (a p) (a q)).trans ?_
          have : m * m ≤ p * q := Nat.mul_le_mul hmp.le hmq.le
          have := Nat.div_le_div_left this (Nat.mul_pos (by omega) (by omega)) (a := N)
          omega
      _ = #P * #P * (N / (m * m) + 1) := by
          simp only [Finset.sum_const, smul_eq_mul]; ring
  unfold sievedCard
  omega

theorem natdiv_ge (N d : ℕ) (hd : 0 < d) : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hd
  have hR : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd']
  linarith

/-- The real-number core: from the combinatorial inequality to the final bound. -/
theorem real_core (N m K S : ℝ) (A B : ℝ) (x δ : ℝ) (hm : 0 < m) (hmx : m ≤ x)
    (hK0 : 0 ≤ K) (hKlo : m ^ (1 - δ) ≤ K) (hKhi : K ≤ m / 8)
    (hA : N / (2 * m) - 1 ≤ A) (hB : B ≤ N / (m * m)) (hB0 : 0 ≤ B)
    (hmain : K * A ≤ S + K * K * (B + 1)) (hN : 8 * m + m * m ≤ N) (hδ : 0 ≤ δ) :
    N / (4 * x ^ δ) ≤ S := by
  have hmδ : 0 < m ^ δ := Real.rpow_pos_of_pos hm δ
  have hpow : m ^ (1 - δ) = m / m ^ δ := by
    rw [Real.rpow_sub hm, Real.rpow_one]
  have h1 : K * K * (B + 1) ≤ K * (N / (8 * m) + m / 8) := by
    have : K * (B + 1) ≤ m / 8 * (N / (m * m) + 1) :=
      mul_le_mul hKhi (by linarith) (by linarith) (by linarith)
    have e : m / 8 * (N / (m * m) + 1) = N / (8 * m) + m / 8 := by field_simp
    calc K * K * (B + 1) = K * (K * (B + 1)) := by ring
      _ ≤ K * (N / (8 * m) + m / 8) := by rw [← e]; exact mul_le_mul_of_nonneg_left this hK0
  have h2 : K * (N / (2 * m) - 1) ≤ K * A := mul_le_mul_of_nonneg_left hA hK0
  have h3 : N / (4 * m) ≤ N / (2 * m) - 1 - (N / (8 * m) + m / 8) := by
    have e : N / (2 * m) - 1 - (N / (8 * m) + m / 8) - N / (4 * m)
        = (N - 8 * m - m * m) / (8 * m) := by field_simp; ring
    have : 0 ≤ (N - 8 * m - m * m) / (8 * m) := div_nonneg (by linarith) (by linarith)
    linarith
  have h4 : K * (N / (4 * m)) ≤ S := by
    have := mul_le_mul_of_nonneg_left h3 hK0
    nlinarith
  have hN0 : 0 ≤ N := by nlinarith
  have h5 : N / (4 * m ^ δ) ≤ K * (N / (4 * m)) := by
    have : m / m ^ δ * (N / (4 * m)) = N / (4 * m ^ δ) := by field_simp
    rw [← this]
    apply mul_le_mul_of_nonneg_right (hpow ▸ hKlo) (by positivity)
  have h6 : N / (4 * x ^ δ) ≤ N / (4 * m ^ δ) := by
    apply div_le_div_of_nonneg_left hN0 (by positivity)
    have := Real.rpow_le_rpow hm.le hmx hδ
    linarith
  linarith

open Filter in
theorem main (α : ℝ) (hα : 0 < α) (hα2 : α < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
      (N : ℝ) ^ (1 - ε) ≤ sievedCard N a ((N : ℝ) ^ α) (2 * (N : ℝ) ^ α) := by
  set δ : ℝ := ε / (2 * α) with hδdef
  have hδ : 0 < δ := by positivity
  -- eventual properties of `m`
  have hmEv : ∀ᶠ m : ℕ in atTop, 16 ≤ m ∧ (16 : ℝ) ≤ (m : ℝ) ^ δ ∧
      (m : ℝ) ^ (1 - δ) ≤ #(bigPrimes m) := by
    have h1 := tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (16 : ℝ)))
    filter_upwards [eventually_ge_atTop 16, h1, bigPrimes_large δ hδ] with m h0 h1 h2
    exact ⟨h0, h1, h2⟩
  have hmT : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ α⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  have E1 := hmT.eventually hmEv
  have E2 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * α - 1) ≤ 1 / 16 := by
    have : Tendsto (fun x : ℝ => x ^ (2 * α - 1)) atTop (nhds 0) := by
      have := tendsto_rpow_neg_atTop (show 0 < 1 - 2 * α by linarith)
      simpa [neg_sub] using this
    exact tendsto_natCast_atTop_atTop.eventually
      (this.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)))
  have E3 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ (ε / 2) :=
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (by positivity)).eventually (eventually_ge_atTop (4 : ℝ)))
  filter_upwards [E1, E2, E3, eventually_ge_atTop 1] with N hm hN2 hN3 hN1 a
  obtain ⟨hm16, hmδ, hmP⟩ := hm
  set x : ℝ := (N : ℝ) ^ α with hx
  set m : ℕ := ⌊x⌋₊ with hmdef
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 ≤ x := by positivity
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0
  have hxm : x < m + 1 := Nat.lt_floor_add_one x
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  -- choose the primes
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq
    (min_le_left #(bigPrimes m) (m / 8))
  have hsieve := sieve_nat N m a x (by omega) hmx hxm P hPsub
  rw [hPcard] at hsieve
  set K : ℕ := min #(bigPrimes m) (m / 8) with hKdef
  have hKlo : (m : ℝ) ^ (1 - δ) ≤ K := by
    rw [hKdef, Nat.cast_min]
    refine le_min hmP ?_
    have h8 : (m : ℝ) / 8 - 1 ≤ ((m / 8 : ℕ) : ℝ) := natdiv_ge m 8 (by norm_num)
    have hp : (m : ℝ) ^ (1 - δ) = m / m ^ δ := by rw [Real.rpow_sub hm0, Real.rpow_one]
    have hmδ0 : 0 < (m : ℝ) ^ δ := by positivity
    have : (m : ℝ) / (m : ℝ) ^ δ ≤ m / 16 := div_le_div_of_nonneg_left hm0.le (by norm_num) hmδ
    have hm16' : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    linarith
  have hKhi : (K : ℝ) ≤ m / 8 := by
    have : K ≤ m / 8 := min_le_right _ _
    calc (K : ℝ) ≤ ((m / 8 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ m / 8 := by
        have := Nat.cast_div_le (α := ℝ) (m := m) (n := 8); push_cast at this; exact this
  have hA := natdiv_ge N (2 * m) (by omega)
  have hB : ((N / (m * m) : ℕ) : ℝ) ≤ N / (m * m) := by
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := m * m); push_cast at this; exact this
  have hmainR : (K : ℝ) * ((N / (2 * m) : ℕ) : ℝ) ≤ (sievedCard N a x (2 * x) : ℝ)
      + K * K * (((N / (m * m) : ℕ) : ℝ) + 1) := by exact_mod_cast hsieve
  have hNm : 8 * (m : ℝ) + m * m ≤ N := by
    have hx2 : x * x = (N : ℝ) ^ (2 * α) := by
      rw [hx, ← Real.rpow_add hN0]; ring_nf
    have hx2' : (N : ℝ) ^ (2 * α) ≤ N / 16 := by
      have : (N : ℝ) ^ (2 * α) = N ^ (2 * α - 1) * N := by
        rw [← Real.rpow_add_one hN0.ne']; ring_nf
      rw [this]; nlinarith
    have hxx : x ≤ x * x := by
      have : 1 ≤ x := Real.one_le_rpow hNR hα.le
      nlinarith
    have : (m : ℝ) * m ≤ x * x := mul_le_mul hmx hmx hm0.le hx0
    push_cast at hA
    nlinarith
  have core := real_core N m K (sievedCard N a x (2 * x)) _ _ x δ hm0 hmx (by positivity) hKlo
    hKhi (by push_cast at hA ⊢; exact hA) hB (by positivity) hmainR hNm hδ.le
  -- `x ^ δ = N ^ (ε/2)`
  have hxδ : x ^ δ = (N : ℝ) ^ (ε / 2) := by
    rw [hx, ← Real.rpow_mul hN0.le]; congr 1; rw [hδdef]; field_simp
  rw [hxδ] at core
  have hfin : (N : ℝ) ^ (1 - ε) ≤ N / (4 * (N : ℝ) ^ (ε / 2)) := by
    have hpos : 0 < (N : ℝ) ^ (ε / 2) := by positivity
    have e : (N : ℝ) ^ (1 - ε) = N / ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) := by
      rw [← Real.rpow_add hN0, Real.rpow_sub hN0, Real.rpow_one]; ring_nf
    rw [e]
    apply div_le_div_of_nonneg_left hN0.le (by positivity)
    exact mul_le_mul_of_nonneg_right hN3 hpos.le
  linarith

end Proof

/--
[Gr24, Comments to Problem 43] For exponents `α < 1/2` the lower bound `N^{1-o(1)}` is
straightforward (by an inclusion–exclusion or Cauchy–Schwarz argument). This is the solved
special case of `green_43.variants.general_exponent`.
-/
theorem green_43.variants.general_exponent_lt_half :
    ∀ α : ℝ, 0 < α → α < 1 / 2 → SievedLowerBoundExp α := by
  intro α hα hα2 ε hε
  exact main α hα hα2 ε hε

end Green43
