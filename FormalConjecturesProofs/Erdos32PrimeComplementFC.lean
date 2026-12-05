module

public import Mathlib

/-!
# Erdős Problem 32: an additive complement to the primes of size `O((log N)²)`, from short-interval primes

We prove `Erdos32.erdos_32.variants.log_squared` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/32.lean` @ `5df6107b116f`) **from one named hypothesis**,
`ShortIntervalPrimesLower`, as `erdos_32.variants.log_squared_of_shortIntervalPrimesLower`.
The definition `IsAdditiveComplementToPrimes` and the statement are copied verbatim.

`ShortIntervalPrimesLower` says that for some `θ < 1` and `c > 0`, eventually every interval
`(x, x + h]` with `x^θ ≤ h ≤ x` holds at least `c h / log x` primes. This is the lower half of the
Hoheisel–Ingham–Huxley theorem (`π(x + h) - π(x) ~ h / log x` uniformly for `x^{7/12+ε} ≤ h ≤ x`,
Huxley 1972). It is not in Mathlib; proving it needs zero-density estimates, which is
multi-session work. With only Chebyshev-strength input the same method gives `(log N)³`.

Proof (own write-up of the probabilistic method; Mathlib only).
* **Construction.** On `Ω = ℕ × ℕ → ℕ` take the product (`Measure.infinitePi`) of the uniform laws
  `ω (k, j) ∼ Unif [2^k, 2^(k+1))`. Put `A ω = {ω (k, j) : j < M k, 2^k ≤ ω (k, j)}`. Then
  `|A ω ∩ [1, N]| ≤ M (log₂ N + 1)²` for every `ω` (`card_randSet_le`), so the count bound is
  deterministic.
* **Coverage.** Fix `n` with `L = log₂ n` and let `k₀ = ⌈(L + 1) θ⌉`. For each scale
  `k ∈ [k₀, L - 2]` the primes in `(n - 2^(k+1), n - 2^k]` inject into
  `T n k = {a ∈ [2^k, 2^(k+1)) : n - a prime}`, and the hypothesis gives `|T n k| ≥ c 2^k / log n`.
  If `n` is not of the form `p + a` then every pick `ω (k, j)` with `k ∈ [k₀, L - 2]`,
  `j < M k₀` misses `T n k`. That is a box event, of measure
  `∏ (1 - |T n k| / 2^k) ≤ exp(-(c / log n) · #picks) ≤ n⁻²` once `c M (1 - θ) ≥ 8`
  (`P_E_le`).
* **Borel–Cantelli** (`ae_eventually_notMem`) with `∑ n⁻² < ∞` gives an `ω` for which every large
  `n` is covered.

Erdős [Erd54] proved the bound with this kind of random construction; the paper was not consulted
here (sources unreachable from this session).
-/

@[expose] public section

namespace Erdos32

open scoped Nat
open Filter Set Asymptotics

/-- A set $A \subseteq \mathbb{N}$ is an _additive complement to the primes_ if every sufficiently
large natural number can be written as $p + a$ for some prime $p$ and $a \in A$. -/
def IsAdditiveComplementToPrimes (A : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ p, p.Prime ∧ ∃ a ∈ A, n = p + a

/-- **Named hypothesis** (Hoheisel–Ingham–Huxley, lower half): for some `θ < 1` and `c > 0`,
eventually every interval `(x, x + h]` with `x^θ ≤ h ≤ x` contains at least `c h / log x` primes.
True by Huxley 1972 for any `θ > 7/12` and any `c < 1`; not in Mathlib. -/
def ShortIntervalPrimesLower : Prop :=
  ∃ θ : ℝ, θ < 1 ∧ ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x h : ℕ, x₀ ≤ x → (x : ℝ) ^ θ ≤ h → h ≤ x →
    c * h / Real.log x ≤ (((Finset.Ioc x (x + h)).filter Nat.Prime).card : ℝ)

namespace LogSquared

open MeasureTheory
open scoped ENNReal

/-- The dyadic block `[2^k, 2^(k+1))`. -/
def block (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

lemma card_block (k : ℕ) : (block k).card = 2 ^ k := by
  simp only [block, Nat.card_Ico, pow_succ]; omega

lemma mem_block {k a : ℕ} : a ∈ block k ↔ 2 ^ k ≤ a ∧ a < 2 ^ (k + 1) := by
  simp [block]

/-- The law of the pick `ω (k, j)`: uniform on `block k`. -/
noncomputable def law (k : ℕ) : Measure ℕ := Measure.uniformOfFinset (block k)

instance (k : ℕ) : IsProbabilityMeasure (law k) := by
  classical
  constructor
  rw [law, Measure.uniformOfFinset_apply]
  have : ((block k).card : ℝ≥0∞) ≠ 0 := by rw [card_block]; simp
  simpa using ENNReal.div_self this (by simp)

/-- The product law of all picks. -/
noncomputable def P : Measure (ℕ × ℕ → ℕ) := Measure.infinitePi (fun i : ℕ × ℕ => law i.1)

instance : IsProbabilityMeasure P := by unfold P; infer_instance

/-- The random set: picks `ω (k, j)` with `j < M k`, kept when they are at least `2^k`. -/
def randSet (M : ℕ) (ω : ℕ × ℕ → ℕ) : Set ℕ :=
  {a | ∃ k j, j < M * k ∧ ω (k, j) = a ∧ 2 ^ k ≤ a}

open scoped Classical in
lemma card_randSet_le (M : ℕ) (ω : ℕ × ℕ → ℕ) (N : ℕ) :
    ((Finset.Icc 1 N).filter (· ∈ randSet M ω)).card ≤ M * (Nat.log 2 N + 1) ^ 2 := by
  set L := Nat.log 2 N
  have hsub : (Finset.Icc 1 N).filter (· ∈ randSet M ω) ⊆
      ((Finset.range (L + 1)) ×ˢ (Finset.range (M * (L + 1)))).image ω := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨⟨_, haN⟩, k, j, hj, hω, hk⟩ := ha
    have hkL : k ≤ L := Nat.le_log_of_pow_le (by norm_num) (hk.trans haN)
    rw [Finset.mem_image]
    refine ⟨(k, j), ?_, hω⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, lt_of_lt_of_le hj (Nat.mul_le_mul_left _ (by omega))⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = M * (L + 1) ^ 2 := by rw [Finset.card_product]; simp; ring

/-- `T n k`: the `a ∈ block k` with `a ≤ n` and `n - a` prime. -/
def T (n k : ℕ) : Finset ℕ := (block k).filter (fun a => a ≤ n ∧ (n - a).Prime)

/-- The event that no pick indexed by `I` lands in its `T n k`. -/
def E (n : ℕ) (I : Finset (ℕ × ℕ)) : Set (ℕ × ℕ → ℕ) :=
  Set.pi (I : Set (ℕ × ℕ)) (fun i => {a | a ∉ T n i.1})

lemma covered_of_notMem_E {M n : ℕ} {I : Finset (ℕ × ℕ)} (hI : ∀ i ∈ I, i.2 < M * i.1)
    {ω : ℕ × ℕ → ℕ} (hω : ω ∉ E n I) : ∃ p, p.Prime ∧ ∃ a ∈ randSet M ω, n = p + a := by
  simp only [E, Set.mem_pi, Finset.mem_coe, Set.mem_ofPred_eq, not_forall, not_not] at hω
  obtain ⟨i, hi, hT⟩ := hω
  simp only [T, Finset.mem_filter, mem_block] at hT
  obtain ⟨⟨hk, _⟩, han, hp⟩ := hT
  exact ⟨n - ω i, hp, ω i, ⟨i.1, i.2, hI i hi, rfl, hk⟩, by omega⟩

lemma P_E (n : ℕ) (I : Finset (ℕ × ℕ)) :
    P (E n I) = ∏ i ∈ I, law i.1 {a | a ∉ T n i.1} :=
  Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)

lemma T_subset (n k : ℕ) : T n k ⊆ block k := Finset.filter_subset _ _

lemma law_compl_T (n k : ℕ) :
    law k {a | a ∉ T n k} = ENNReal.ofReal (1 - ((T n k).card : ℝ) / 2 ^ k) := by
  classical
  rw [law, Measure.uniformOfFinset_apply]
  have hle : (T n k).card ≤ 2 ^ k := card_block k ▸ Finset.card_le_card (T_subset n k)
  have key : ∀ (inst : DecidablePred (· ∈ {a | a ∉ T n k})),
      (@Finset.filter _ (· ∈ {a | a ∉ T n k}) inst (block k)).card = 2 ^ k - (T n k).card := by
    intro _
    rw [← card_block k, ← Finset.card_sdiff_of_subset (T_subset n k)]
    congr 1; ext a; simp [Finset.mem_sdiff]
  rw [key, card_block]
  have h1 : (1 : ℝ) - ((T n k).card : ℝ) / 2 ^ k = ((2 ^ k - (T n k).card : ℕ) : ℝ) / (2 ^ k : ℕ) := by
    rw [Nat.cast_sub hle]; push_cast; field_simp
  rw [h1, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

/-- The primes in `(n - 2^(k+1), n - 2^k]` inject into `T n k` by `p ↦ n - p`. -/
lemma card_primes_le_card_T {n k : ℕ} (h : 2 ^ (k + 1) ≤ n) :
    ((Finset.Ioc (n - 2 ^ (k + 1)) (n - 2 ^ (k + 1) + 2 ^ k)).filter Nat.Prime).card
      ≤ (T n k).card := by
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  apply Finset.card_le_card_of_injOn (fun p => n - p)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hp
    simp only [T, Finset.coe_filter, mem_block, Set.mem_ofPred_eq]
    obtain ⟨⟨hp1, hp2⟩, hpr⟩ := hp
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    have : n - (n - p) = p := by omega
    rw [this]; exact hpr
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hp hq
    simp only at hpq
    omega


/-- The first scale used for the target `n`: `⌈(log₂ n + 1) θ⌉`. -/
noncomputable def k0 (θ : ℝ) (n : ℕ) : ℕ := ⌈((Nat.log 2 n : ℝ) + 1) * θ⌉₊

/-- The picks used for the target `n`: scales `k ∈ [k0, log₂ n - 2]`, slots `j < M * k0`. -/
noncomputable def Iset (θ : ℝ) (M n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc (k0 θ n) (Nat.log 2 n - 2) ×ˢ Finset.range (M * k0 θ n)

lemma Iset_spec (θ : ℝ) (M n : ℕ) : ∀ i ∈ Iset θ M n, i.2 < M * i.1 := by
  intro i hi
  simp only [Iset, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hi
  exact lt_of_lt_of_le hi.2 (Nat.mul_le_mul_left _ hi.1.1)

lemma P_E_le {θ c : ℝ} {x₀ M : ℕ} (hθ1 : θ < 1) (hθ2 : 1 / 2 ≤ θ) (hc : 0 < c) (hx₀ : 2 ≤ x₀)
    (H : ∀ x h : ℕ, x₀ ≤ x → (x : ℝ) ^ θ ≤ h → h ≤ x →
      c * h / Real.log x ≤ (((Finset.Ioc x (x + h)).filter Nat.Prime).card : ℝ))
    (hM : 8 ≤ c * M * (1 - θ)) {n : ℕ} (hn : 2 * x₀ ≤ n)
    (hL1 : 4 ≤ (1 - θ) * Nat.log 2 n) (hL2 : 3 * c * M / 4 ≤ Nat.log 2 n)
    (hL3 : 3 ≤ Nat.log 2 n) :
    P (E n (Iset θ M n)) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  set L := Nat.log 2 n with hLdef
  set K := k0 θ n with hKdef
  have hn0 : n ≠ 0 := by omega
  have hpowL : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
  have hltL : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hLr : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hθ0 : 0 ≤ θ := by linarith
  have hKge : ((L : ℝ) + 1) * θ ≤ K := Nat.le_ceil _
  have hKlt : (K : ℝ) < ((L : ℝ) + 1) * θ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKL : K + 2 ≤ L := by
    have : (K : ℝ) + 2 ≤ L := by nlinarith
    exact_mod_cast this
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hD0 : 0 < Real.log n := Real.log_pos (by linarith)
  have hDL : Real.log n ≤ L := by
    have h1 : Real.log n < ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) (by exact_mod_cast hltL)
    have h2 := Real.log_two_lt_d9
    have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast at h1
    nlinarith
  set q := c / Real.log n with hq
  have hfac : ∀ i ∈ Iset θ M n, law i.1 {a | a ∉ T n i.1} ≤ ENNReal.ofReal (Real.exp (-q)) := by
    intro i hi
    simp only [Iset, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hi
    obtain ⟨⟨hk1, hk2⟩, _⟩ := hi
    rw [law_compl_T]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (Real.one_sub_le_exp_neg q)
    have hpow1 : 2 ^ (i.1 + 1) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow2 : 2 ^ (L - 1) * 2 = 2 ^ L := by rw [← pow_succ]; congr 1; omega
    have h2k : 2 ^ (i.1 + 1) = 2 * 2 ^ i.1 := by ring
    have hxx₀ : x₀ ≤ n - 2 ^ (i.1 + 1) := by omega
    have hhx : 2 ^ i.1 ≤ n - 2 ^ (i.1 + 1) := by omega
    have hxn : n - 2 ^ (i.1 + 1) ≤ n := by omega
    have hrpow : ((n - 2 ^ (i.1 + 1) : ℕ) : ℝ) ^ θ ≤ ((2 ^ i.1 : ℕ) : ℝ) := by
      calc ((n - 2 ^ (i.1 + 1) : ℕ) : ℝ) ^ θ ≤ ((2 : ℝ) ^ (L + 1)) ^ θ := by
            apply Real.rpow_le_rpow (by positivity) _ hθ0
            have : ((n - 2 ^ (i.1 + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hxn
            have : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hltL
            linarith
        _ = (2 : ℝ) ^ (((L : ℝ) + 1) * θ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
        _ ≤ (2 : ℝ) ^ (i.1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : (K : ℝ) ≤ i.1 := by exact_mod_cast hk1
            linarith
        _ = ((2 ^ i.1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
    have hH := H (n - 2 ^ (i.1 + 1)) (2 ^ i.1) hxx₀ hrpow hhx
    have hT := card_primes_le_card_T (n := n) (k := i.1) (by omega)
    have hcount : c * (2 : ℝ) ^ i.1 / Real.log ((n - 2 ^ (i.1 + 1) : ℕ) : ℝ)
        ≤ (T n i.1).card := by
      have : ((((Finset.Ioc (n - 2 ^ (i.1 + 1)) (n - 2 ^ (i.1 + 1) + 2 ^ i.1)).filter
          Nat.Prime).card : ℕ) : ℝ) ≤ (T n i.1).card := by exact_mod_cast hT
      push_cast at hH
      linarith
    have hlogx : 0 < Real.log ((n - 2 ^ (i.1 + 1) : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n - 2 ^ (i.1 + 1) by omega))
    have hlogxn : Real.log ((n - 2 ^ (i.1 + 1) : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast (show 0 < n - 2 ^ (i.1 + 1) by omega))
        (by exact_mod_cast hxn)
    have h2pos : (0 : ℝ) < 2 ^ i.1 := by positivity
    have : q ≤ (T n i.1).card / (2 : ℝ) ^ i.1 := by
      calc q = c / Real.log n := rfl
        _ ≤ c / Real.log ((n - 2 ^ (i.1 + 1) : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hc.le hlogx hlogxn
        _ = c * 2 ^ i.1 / Real.log ((n - 2 ^ (i.1 + 1) : ℕ) : ℝ) / 2 ^ i.1 := by
            field_simp
        _ ≤ (T n i.1).card / 2 ^ i.1 := div_le_div_of_nonneg_right hcount h2pos.le
    linarith
  -- the number of picks
  have hcard : ((Iset θ M n).card : ℝ) = ((L : ℝ) - 1 - K) * (M * K) := by
    simp only [Iset, Finset.card_product, Nat.card_Icc, Finset.card_range]
    have e0 : L - 2 + 1 - K = L - 1 - K := by omega
    have e1 : ((L - 1 - K : ℕ) : ℝ) = (L : ℝ) - 1 - K := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [← hLdef, ← hKdef, e0]; push_cast [e1]; ring
  have hcM : 0 ≤ c * M := by positivity
  have hB : (1 - θ) * L - 3 ≤ (L : ℝ) - 1 - K := by nlinarith
  have hA : 4 * (L : ℝ) ≤ c * M * ((L : ℝ) - 1 - K) := by
    have h1 := mul_le_mul_of_nonneg_left hB hcM
    have h8 : 8 * (L : ℝ) ≤ c * M * (1 - θ) * L := by nlinarith
    nlinarith
  have hK2 : (L : ℝ) / 2 ≤ K := by nlinarith
  have hfin : 2 * Real.log n ^ 2 ≤ K * (c * M * ((L : ℝ) - 1 - K)) := by
    have h1 : (L : ℝ) / 2 * (4 * L) ≤ K * (c * M * ((L : ℝ) - 1 - K)) :=
      mul_le_mul hK2 hA (by positivity) (by positivity)
    nlinarith
  have hm : 2 * Real.log n ≤ (Iset θ M n).card * q := by
    rw [hcard, hq]
    have : ((L : ℝ) - 1 - K) * (M * K) * (c / Real.log n)
        = K * (c * M * ((L : ℝ) - 1 - K)) / Real.log n := by ring
    rw [this, le_div_iff₀ hD0]
    nlinarith
  rw [P_E]
  calc ∏ i ∈ Iset θ M n, law i.1 {a | a ∉ T n i.1}
      ≤ ∏ _i ∈ Iset θ M n, ENNReal.ofReal (Real.exp (-q)) := Finset.prod_le_prod hfac
    _ = ENNReal.ofReal (Real.exp (-q) ^ (Iset θ M n).card) := by
        rw [Finset.prod_const, ENNReal.ofReal_pow (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_nat_mul]
        have hexp : (1 : ℝ) / (n : ℝ) ^ 2 = Real.exp (-(2 * Real.log n)) := by
          rw [Real.exp_neg, show 2 * Real.log n = Real.log ((n : ℝ) ^ 2) by
            rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
          ring
        rw [hexp, Real.exp_le_exp]
        linarith

end LogSquared

open LogSquared MeasureTheory in
open scoped Classical in
/--
Erdős proved in [Erd54] that there exists an additive complement $A$ to the primes with
$|A \cap \{1, \ldots, N\}| = O((\log N)^2)$.

Here: the upstream statement `erdos_32.variants.log_squared`, proved from the named hypothesis
`ShortIntervalPrimesLower`.
-/
theorem erdos_32.variants.log_squared_of_shortIntervalPrimesLower
    (H : ShortIntervalPrimesLower) : ∃ A : Set ℕ,
    IsAdditiveComplementToPrimes A ∧
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) =O[atTop]
      fun N => (Real.log N) ^ 2 := by
  obtain ⟨θ₀, hθ₀, c, hc, x₁, hx₁⟩ := H
  obtain ⟨θ, hθ1, hθ2, hθ₀θ⟩ : ∃ θ : ℝ, θ < 1 ∧ 1 / 2 ≤ θ ∧ θ₀ ≤ θ :=
    ⟨max θ₀ (1 / 2), max_lt hθ₀ (by norm_num), le_max_right _ _, le_max_left _ _⟩
  obtain ⟨x₀, hx₀, hx₁x₀⟩ : ∃ x₀ : ℕ, 2 ≤ x₀ ∧ x₁ ≤ x₀ :=
    ⟨max x₁ 2, le_max_right _ _, le_max_left _ _⟩
  have H' : ∀ x h : ℕ, x₀ ≤ x → (x : ℝ) ^ θ ≤ h → h ≤ x →
      c * h / Real.log x ≤ (((Finset.Ioc x (x + h)).filter Nat.Prime).card : ℝ) := by
    intro x h hx hxh hhx
    apply hx₁ x h (le_trans hx₁x₀ hx) _ hhx
    have : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    exact le_trans (Real.rpow_le_rpow_of_exponent_le this hθ₀θ) hxh
  have hpos : 0 < 1 - θ := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 8 ≤ c * M * (1 - θ) := by
    refine ⟨⌈8 / (c * (1 - θ))⌉₊, ?_⟩
    have h1 : 8 / (c * (1 - θ)) ≤ (⌈8 / (c * (1 - θ))⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (mul_pos hc hpos)] at h1
    linarith
  obtain ⟨L₀, hL₀, hL₀3⟩ : ∃ L₀ : ℕ, 4 / (1 - θ) + 3 * c * M / 4 ≤ L₀ ∧ 3 ≤ L₀ := by
    refine ⟨⌈4 / (1 - θ) + 3 * c * M / 4⌉₊ + 3, ?_, by omega⟩
    have := Nat.le_ceil (4 / (1 - θ) + 3 * c * M / 4)
    push_cast; linarith
  set n₁ : ℕ := max (2 ^ L₀) (2 * x₀) with hn₁
  have hgood : ∀ n, n₁ ≤ n → P (E n (Iset θ M n)) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have hL : L₀ ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by norm_num) (le_trans (le_max_left _ _) hn)
    have hLr : (L₀ : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hL
    have h4 : 0 ≤ 4 / (1 - θ) := by positivity
    have h3cM : 0 ≤ 3 * c * M / 4 := by positivity
    apply P_E_le hθ1 hθ2 hc hx₀ H' hM (le_trans (le_max_right _ _) hn)
    · have : 4 / (1 - θ) ≤ Nat.log 2 n := by linarith
      rw [div_le_iff₀ hpos] at this
      linarith
    · linarith
    · omega
  let s : ℕ → Set (ℕ × ℕ → ℕ) := fun n => if n₁ ≤ n then E n (Iset θ M n) else ∅
  have hs : ∀ n, P (s n) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n₁ ≤ n
    · simp only [s, hn, ↓reduceIte]; exact hgood n hn
    · simp [s, hn]
  have hsum : ∑' n, P (s n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by norm_num))]
    exact ENNReal.ofReal_ne_top
  obtain ⟨ω, hω⟩ := (ae_eventually_notMem hsum).exists
  refine ⟨randSet M ω, ?_, ?_⟩
  · filter_upwards [hω, eventually_ge_atTop n₁] with n hn hn1
    simp only [s, hn1, ↓reduceIte] at hn
    exact covered_of_notMem_E (Iset_spec θ M n) hn
  · apply IsBigO.of_bound ((M : ℝ) * (2 / Real.log 2) ^ 2)
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : ((((Finset.Icc 1 N).filter (· ∈ randSet M ω)).card : ℕ) : ℝ)
        ≤ M * ((Nat.log 2 N : ℝ) + 1) ^ 2 := by exact_mod_cast card_randSet_le M ω N
    have hL1 : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
    have hL1r : (1 : ℝ) ≤ Nat.log 2 N := by exact_mod_cast hL1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLlog : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (Nat.log 2 N : ℝ) + 1 ≤ 2 / Real.log 2 * Real.log N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      nlinarith
    have h3 : ((Nat.log 2 N : ℝ) + 1) ^ 2 ≤ (2 / Real.log 2 * Real.log N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    calc _ ≤ (M : ℝ) * ((Nat.log 2 N : ℝ) + 1) ^ 2 := h1
      _ ≤ (M : ℝ) * (2 / Real.log 2 * Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (M : ℝ) * (2 / Real.log 2) ^ 2 * Real.log N ^ 2 := by ring

end Erdos32
