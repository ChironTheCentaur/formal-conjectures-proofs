module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Mills' constant is irrational, reduced to two named classical theorems

Formal Conjectures target: `Mills.irrational`
(`FormalConjectures/Wikipedia/Mills.lean` @ `5df6107b116f`, unchanged on `main` 2026-12-08).
The upstream definitions `IsMills`, `IsMinMills` are copied verbatim below.

## What is proved

`Mills.irrational_of_shortIntervalPrimes_mahler` proves the upstream statement
`Irrational A` for every least Mills number `A`, under two named hypotheses:

* `ShortIntervalPrimes θ` for some `θ < 2/3`: for all large `x` the interval `[x - x^θ, x]`
  contains a prime. Baker–Harman–Pintz [BHP2001] prove this with `θ = 0.525`
  (Huxley's `θ = 7/12 + ε` also suffices). Note `θ = 2/3` (Ingham-type, enough for Mills'
  existence) is *not* enough for this argument.
* `MahlerRationalPowers`: for a rational `r > 1` that is not an integer and every `ε > 0`,
  `‖r^n‖ > e^{-εn}` for all large `n`, where `‖·‖` is the distance to the nearest integer
  [Mahler1957]. Mahler's proof uses Ridout's `p`-adic Thue–Siegel–Roth theorem, which is not in
  Mathlib.

Everything else is proved here, unconditionally:

* `mills_step`: any Mills number satisfies `p_k^3 ≤ p_{k+1}` and `p_{k+1} + 1 < (p_k + 1)^3`,
  where `p_k = ⌊A^{3^{k+1}}⌋₊` (the second because `(n+1)^3 - 1 = n(n^2+3n+3)` is composite).
* `exists_of_chain`: every chain of primes with those two properties is the prime sequence of a
  Mills number (nested-interval construction with `3^{k+1}`-th roots).
* `minMills_small_step`: for the *least* Mills number `A`, once `p_k` is large,
  `p_{k+1} ≤ p_k^3 + (3 p_k^3)^θ`. Otherwise the greedy chain that leaves `A`'s chain at level
  `k+1` (it exists by `ShortIntervalPrimes`) gives a smaller Mills number.
* the decay estimate `3 p_k^2 (A^{3^{k+1}} - p_k) < (3 p_k^3)^θ + 1`, hence
  `‖A^{3^{k+1}}‖ ≤ C e^{-(2-3θ) log A · 3^{k+1}}`, which contradicts Mahler's bound if `A` is
  rational.

This is the route of Saito [Sa2025]. Saito's paper was not reachable from our environment; the
outline (BHP + minimality ⇒ small steps ⇒ exponential decay ⇒ Mahler) is the one recorded in
the public blueprint `unaoya/Mills` (no licence, so no code from it is used). All Lean here is
our own.

## References

* [Sa2025] K. Saito, *Mills' constant is irrational*, Mathematika 71 (2025), e70027,
  arXiv:2404.19461.
* [BHP2001] R. C. Baker, G. Harman, J. Pintz, *The difference between consecutive primes, II*,
  Proc. London Math. Soc. 83 (2001), 532–562.
* [Mahler1957] K. Mahler, *On the fractional parts of the powers of a rational number II*,
  Mathematika 4 (1957), 122–124.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace Mills

/--
Given any real $A$, `IsMills A` encodes the statement that $\lfloor A^{3^n}\rfloor,n > 0$ is prime.
-/
abbrev IsMills (A : ℝ) : Prop := ∀ (n : ℕ+), Prime ⌊A ^ (3 ^ (n : ℕ))⌋₊

/--
For a real $A$, `IsMinMills A` is the smallest value satisfying `IsMills A`.
-/
abbrev IsMinMills (A : ℝ) : Prop := IsLeast {x | x > 1 ∧ IsMills x} A

/-! ### The two named hypotheses -/

/-- **Primes in short intervals** with exponent `θ`: for all large `x` there is a prime in
`[x - x^θ, x]`. Baker–Harman–Pintz (2001): true for `θ = 0.525`. -/
def ShortIntervalPrimes (θ : ℝ) : Prop :=
  ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x - x ^ θ ≤ p ∧ (p : ℝ) ≤ x

/-- **Mahler (1957)**: if `r > 1` is rational and not an integer, then for every `ε > 0`,
`‖r^n‖ > e^{-εn}` for all large `n` (`‖·‖` = distance to the nearest integer). -/
def MahlerRationalPowers : Prop :=
  ∀ r : ℚ, 1 < r → (∀ m : ℤ, (m : ℚ) ≠ r) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, Real.exp (-ε * n) < |(r : ℝ) ^ n - round ((r : ℝ) ^ n)|

/-! ### Mills numbers via `0`-indexed levels -/

theorem isMills_iff (B : ℝ) : IsMills B ↔ ∀ k : ℕ, (⌊B ^ 3 ^ (k + 1)⌋₊).Prime := by
  constructor
  · intro h k
    exact Nat.prime_iff.mpr (h ⟨k + 1, Nat.succ_pos k⟩)
  · intro h n
    have := h (n : ℕ).pred
    rw [show (n : ℕ).pred + 1 = n from Nat.succ_pred_eq_of_pos n.pos] at this
    exact Nat.prime_iff.mp this

/-- `(n + 1)^3 - 1 = n (n^2 + 3n + 3)` is not prime for `n ≥ 2`. -/
theorem not_prime_succ_cube_pred {n m : ℕ} (hn : 2 ≤ n) (hm : m + 1 = (n + 1) ^ 3) :
    ¬ m.Prime := by
  have : m = n * (n ^ 2 + 3 * n + 3) := by
    have h2 : n * (n ^ 2 + 3 * n + 3) + 1 = (n + 1) ^ 3 := by ring
    omega
  rw [this, Nat.prime_mul_iff]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> nlinarith

/-- The two step inequalities along the prime sequence of a Mills number. -/
theorem mills_step {A : ℝ} (hA1 : 1 < A) (hA : IsMills A) (k : ℕ) :
    ⌊A ^ 3 ^ (k + 1)⌋₊ ^ 3 ≤ ⌊A ^ 3 ^ (k + 1 + 1)⌋₊ ∧
      ⌊A ^ 3 ^ (k + 1 + 1)⌋₊ + 1 < (⌊A ^ 3 ^ (k + 1)⌋₊ + 1) ^ 3 := by
  set x := A ^ 3 ^ (k + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hcube : A ^ 3 ^ (k + 1 + 1) = x ^ 3 := by
    rw [hx, ← pow_mul, ← pow_succ]
  have hP := (isMills_iff A).mp hA k
  have hP' := (isMills_iff A).mp hA (k + 1)
  rw [← hx] at hP
  rw [hcube] at hP' ⊢
  set P := ⌊x⌋₊
  have hPx : (P : ℝ) ≤ x := Nat.floor_le hx0
  have hxP : x < P + 1 := Nat.lt_floor_add_one x
  have h1 : P ^ 3 ≤ ⌊x ^ 3⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPx 3
  have h2 : ⌊x ^ 3⌋₊ < (P + 1) ^ 3 := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    exact pow_lt_pow_left₀ hxP hx0 (by norm_num)
  refine ⟨h1, ?_⟩
  rcases (Nat.succ_le_of_lt h2).lt_or_eq with h | h
  · exact h
  · exact absurd hP' (not_prime_succ_cube_pred hP.two_le h)

/-! ### From a chain of primes to a Mills number -/

/-- `3^{k+1}`-th root. -/
noncomputable def root (k : ℕ) (y : ℝ) : ℝ := y ^ ((3 ^ (k + 1) : ℕ) : ℝ)⁻¹

theorem root_nonneg (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ root k y :=
  Real.rpow_nonneg hy _

theorem root_pow (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : root k y ^ 3 ^ (k + 1) = y :=
  Real.rpow_inv_natCast_pow hy (by positivity)

theorem root_le_iff (k : ℕ) {y B : ℝ} (hy : 0 ≤ y) (hB : 0 ≤ B) :
    root k y ≤ B ↔ y ≤ B ^ 3 ^ (k + 1) := by
  rw [← pow_le_pow_iff_left₀ (root_nonneg k hy) hB (by positivity : 3 ^ (k + 1) ≠ 0),
    root_pow k hy]

theorem le_root_iff (k : ℕ) {y B : ℝ} (hy : 0 ≤ y) (hB : 0 ≤ B) :
    B ≤ root k y ↔ B ^ 3 ^ (k + 1) ≤ y := by
  rw [← pow_le_pow_iff_left₀ hB (root_nonneg k hy) (by positivity : 3 ^ (k + 1) ≠ 0),
    root_pow k hy]

/-- `root k y ≤ root (k+1) z` as soon as `y^3 ≤ z`. -/
theorem root_le_root_succ {k : ℕ} {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : y ^ 3 ≤ z) :
    root k y ≤ root (k + 1) z := by
  rw [root_le_iff k hy (root_nonneg _ hz)]
  have hr := root_pow (k + 1) hz
  rw [pow_succ, pow_mul] at hr
  rw [← pow_le_pow_iff_left₀ hy (pow_nonneg (root_nonneg _ hz) _) (by norm_num : (3 : ℕ) ≠ 0), hr]
  exact h

/-- `root (k+1) z ≤ root k y` as soon as `z ≤ y^3`. -/
theorem root_succ_le_root {k : ℕ} {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : z ≤ y ^ 3) :
    root (k + 1) z ≤ root k y := by
  rw [le_root_iff k hy (root_nonneg _ hz)]
  have hr := root_pow (k + 1) hz
  rw [pow_succ, pow_mul] at hr
  rw [← pow_le_pow_iff_left₀ (pow_nonneg (root_nonneg _ hz) _) hy (by norm_num : (3 : ℕ) ≠ 0), hr]
  exact h

/-- Every chain of primes with `c_k^3 ≤ c_{k+1}` and `c_{k+1} + 1 < (c_k + 1)^3` is the prime
sequence `⌊B^{3^{k+1}}⌋₊` of some Mills number `B`. -/
theorem exists_of_chain (c : ℕ → ℕ) (hprime : ∀ k, (c k).Prime)
    (hlow : ∀ k, c k ^ 3 ≤ c (k + 1)) (hup : ∀ k, c (k + 1) + 1 < (c k + 1) ^ 3) :
    ∃ B : ℝ, 1 < B ∧ IsMills B ∧ ∀ k, (B ^ 3 ^ (k + 1) < c k + 1) := by
  let l : ℕ → ℝ := fun k => root k (c k)
  let u : ℕ → ℝ := fun k => root k ((c k : ℝ) + 1)
  have hl : Monotone l := by
    refine monotone_nat_of_le_succ fun k => root_le_root_succ (by positivity) (by positivity) ?_
    exact_mod_cast hlow k
  have hu : Antitone u := by
    refine antitone_nat_of_succ_le fun k => root_succ_le_root (by positivity) (by positivity) ?_
    exact_mod_cast (hup k).le
  have hlu : ∀ k, l k ≤ u k := fun k =>
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hlu' : ∀ j k, l j ≤ u k := by
    intro j k
    rcases le_total j k with h | h
    · exact (hl h).trans (hlu k)
    · exact (hlu j).trans (hu h)
  have hbdd : BddAbove (Set.range l) := ⟨u 0, by rintro _ ⟨j, rfl⟩; exact hlu' j 0⟩
  set B := sSup (Set.range l) with hBdef
  have hlB : ∀ k, l k ≤ B := fun k => le_csSup hbdd ⟨k, rfl⟩
  have hBu : ∀ k, B ≤ u k := fun k => csSup_le ⟨l 0, 0, rfl⟩ (by rintro _ ⟨j, rfl⟩; exact hlu' j k)
  have hB0 : 0 ≤ B := (root_nonneg 0 (Nat.cast_nonneg _)).trans (hlB 0)
  have hge : ∀ k, (c k : ℝ) ≤ B ^ 3 ^ (k + 1) := fun k =>
    (root_le_iff k (Nat.cast_nonneg _) hB0).mp (hlB k)
  have hle : ∀ k, B ^ 3 ^ (k + 1) ≤ c k + 1 := fun k =>
    (le_root_iff k (by positivity) hB0).mp (hBu k)
  have hlt : ∀ k, B ^ 3 ^ (k + 1) < c k + 1 := by
    intro k
    have h1 := hle (k + 1)
    have h2 : ((c (k + 1) : ℝ) + 1) < ((c k : ℝ) + 1) ^ 3 := by exact_mod_cast hup k
    have h3 : B ^ 3 ^ (k + 1 + 1) = (B ^ 3 ^ (k + 1)) ^ 3 := by rw [← pow_mul, ← pow_succ]
    rw [h3] at h1
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp
      (h1.trans_lt h2)
  have hfloor : ∀ k, ⌊B ^ 3 ^ (k + 1)⌋₊ = c k := fun k =>
    (Nat.floor_eq_iff (by positivity)).mpr ⟨hge k, hlt k⟩
  refine ⟨B, ?_, (isMills_iff B).mpr fun k => (hfloor k).symm ▸ hprime k, hlt⟩
  by_contra hB1
  push Not at hB1
  have h1 : B ^ 3 ^ (0 + 1) ≤ 1 := pow_le_one₀ hB0 hB1
  have h2 : (2 : ℝ) ≤ c 0 := by exact_mod_cast (hprime 0).two_le
  linarith [hge 0]

/-! ### Short-interval primes give a cheap next step -/

/-- Upgrade the exponent: `ShortIntervalPrimes θ → ShortIntervalPrimes θ'` for `θ ≤ θ'`. -/
theorem ShortIntervalPrimes.mono {θ θ' : ℝ} (h : ShortIntervalPrimes θ) (hθ : θ ≤ θ') :
    ShortIntervalPrimes θ' := by
  obtain ⟨X₀, hX⟩ := h
  refine ⟨max X₀ 1, fun x hx => ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := hX x (le_of_max_le_left hx)
  refine ⟨p, hp, ?_, h2⟩
  have : x ^ θ ≤ x ^ θ' := Real.rpow_le_rpow_of_exponent_le (le_of_max_le_right hx) hθ
  linarith

/-- The step size `(3 q^3)^θ`. -/
noncomputable def stepSize (θ : ℝ) (q : ℕ) : ℝ := (3 * (q : ℝ) ^ 3) ^ θ

theorem stepSize_le {θ : ℝ} (hθ : θ ≤ 2 / 3) {q : ℕ} (hq : 1 ≤ q) :
    stepSize θ q ≤ 3 * (q : ℝ) ^ (3 * θ) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold stepSize
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  push_cast
  gcongr
  calc (3 : ℝ) ^ θ ≤ 3 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 3 := Real.rpow_one 3

theorem rpow_three_theta_le {θ : ℝ} (hθ : θ ≤ 2 / 3) {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ^ (3 * θ) ≤ (q : ℝ) ^ 2 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  calc (q : ℝ) ^ (3 * θ) ≤ (q : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq' (by linarith)
    _ = (q : ℝ) ^ 2 := Real.rpow_two _

/-- For large `q` there is a prime `r` with `q^3 ≤ r ≤ q^3 + (3q^3)^θ` and `r + 1 < (q+1)^3`. -/
theorem step_exists {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 / 3) (hS : ShortIntervalPrimes θ) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q → ∃ r : ℕ, r.Prime ∧ q ^ 3 ≤ r ∧
      (r : ℝ) ≤ (q : ℝ) ^ 3 + stepSize θ q ∧ r + 1 < (q + 1) ^ 3 := by
  obtain ⟨X₀, hX⟩ := hS
  refine ⟨max 2 ⌈X₀⌉₊, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := le_of_max_le_left hq
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hqX : X₀ ≤ q := (Nat.le_ceil X₀).trans (by exact_mod_cast le_of_max_le_right hq)
  set D := stepSize θ q
  have hD0 : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  have hD : D ≤ 3 * (q : ℝ) ^ 2 :=
    (stepSize_le hθ hq1).trans (by gcongr; exact rpow_three_theta_le hθ hq1)
  set x : ℝ := (q : ℝ) ^ 3 + D
  have hqq : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
  obtain ⟨r, hr, h1, h2⟩ := hX x (by linarith)
  have hx3 : x ≤ 3 * (q : ℝ) ^ 3 := by nlinarith
  have hxθ : x ^ θ ≤ D := Real.rpow_le_rpow (by positivity) hx3 hθ0
  have hlow : (q : ℝ) ^ 3 ≤ r := by linarith
  refine ⟨r, hr, by exact_mod_cast hlow, h2, ?_⟩
  have : (r : ℝ) + 1 < ((q : ℝ) + 1) ^ 3 := by nlinarith
  exact_mod_cast this

/-! ### Minimality forces small steps -/

theorem minMills_small_step {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 / 3) (hS : ShortIntervalPrimes θ) :
    ∃ Q₀ : ℕ, ∀ {A : ℝ}, IsMinMills A → ∀ m : ℕ, Q₀ ≤ ⌊A ^ 3 ^ (m + 1)⌋₊ →
      (⌊A ^ 3 ^ (m + 1 + 1)⌋₊ : ℝ) ≤ (⌊A ^ 3 ^ (m + 1)⌋₊ : ℝ) ^ 3 +
        stepSize θ ⌊A ^ 3 ^ (m + 1)⌋₊ := by
  obtain ⟨Q₀, hQ⟩ := step_exists hθ0 hθ hS
  classical
  let f : ℕ → ℕ := fun q => if h : Q₀ ≤ q then Classical.choose (hQ q h) else 0
  have hf : ∀ q, Q₀ ≤ q → (f q).Prime ∧ q ^ 3 ≤ f q ∧
      (f q : ℝ) ≤ (q : ℝ) ^ 3 + stepSize θ q ∧ f q + 1 < (q + 1) ^ 3 := by
    intro q hq
    simp only [f, hq, dite_true]
    exact Classical.choose_spec (hQ q hq)
  have hfQ : ∀ q, Q₀ ≤ q → Q₀ ≤ f q := by
    intro q hq
    have h3 : q ≤ q ^ 3 := Nat.le_self_pow (by norm_num) q
    exact hq.trans (h3.trans (hf q hq).2.1)
  have hiter : ∀ q, Q₀ ≤ q → ∀ j, Q₀ ≤ f^[j] q := by
    intro q hq j
    induction j with
    | zero => exact hq
    | succ j ih => rw [Function.iterate_succ_apply']; exact hfQ _ ih
  refine ⟨Q₀, fun {A} hA m hm => ?_⟩
  by_contra hbig
  push Not at hbig
  have hA1 : 1 < A := hA.1.1
  have hAM : IsMills A := hA.1.2
  let P : ℕ → ℕ := fun k => ⌊A ^ 3 ^ (k + 1)⌋₊
  let c : ℕ → ℕ := fun k => if k ≤ m then P k else f^[k - m] (P m)
  have hc_ge : ∀ k, m ≤ k → c k = f^[k - m] (P m) := by
    intro k hk
    rcases hk.lt_or_eq with h | h
    · simp only [c, Nat.not_le.mpr h, ite_false]
    · subst h; simp [c]
  have hc_le : ∀ k, k ≤ m → c k = P k := fun k hk => by simp only [c, hk, ite_true]
  have hcQ : ∀ k, m ≤ k → Q₀ ≤ c k := fun k hk => (hc_ge k hk) ▸ hiter _ hm _
  have hc_succ : ∀ k, m ≤ k → c (k + 1) = f (c k) := by
    intro k hk
    rw [hc_ge (k + 1) (by omega), hc_ge k hk, show k + 1 - m = (k - m) + 1 by omega,
      Function.iterate_succ_apply']
  have hprime : ∀ k, (c k).Prime := by
    intro k
    rcases le_or_gt k m with hk | hk
    · rw [hc_le k hk]; exact (isMills_iff A).mp hAM k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hc_succ j (by omega)]
      exact (hf _ (hcQ j (by omega))).1
  have hsteps : ∀ k, c k ^ 3 ≤ c (k + 1) ∧ c (k + 1) + 1 < (c k + 1) ^ 3 := by
    intro k
    rcases lt_or_ge k m with hk | hk
    · rw [hc_le k hk.le, hc_le (k + 1) hk]
      exact mills_step hA1 hAM k
    · rw [hc_succ k hk]
      have := hf _ (hcQ k hk)
      exact ⟨this.2.1, this.2.2.2⟩
  obtain ⟨B, hB1, hBM, hBlt⟩ := exists_of_chain c hprime (fun k => (hsteps k).1)
    (fun k => (hsteps k).2)
  have hAB : A ≤ B := hA.2 ⟨hB1, hBM⟩
  -- at level `m + 1` the new chain is strictly below `A`'s
  have hcm : c (m + 1) = f (P m) := by rw [hc_succ m le_rfl, hc_le m le_rfl]
  have hfP := (hf (P m) hm).2.2.1
  have hlt_nat : c (m + 1) < P (m + 1) := by
    have : (c (m + 1) : ℝ) < P (m + 1) := by rw [hcm]; exact hfP.trans_lt hbig
    exact_mod_cast this
  have hPA : (P (m + 1) : ℝ) ≤ A ^ 3 ^ (m + 1 + 1) := Nat.floor_le (by positivity)
  have h1 : B ^ 3 ^ (m + 1 + 1) < A ^ 3 ^ (m + 1 + 1) := by
    have h2 : ((c (m + 1) : ℝ) + 1) ≤ P (m + 1) := by exact_mod_cast hlt_nat
    linarith [hBlt (m + 1)]
  have : B < A := (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (by positivity)).mp h1
  linarith

/-! ### The main reduction -/

/-- **Mills' constant is irrational** (Saito), from short-interval primes with some `θ < 2/3`
(Baker–Harman–Pintz: `θ = 0.525`) and Mahler's theorem on `‖(p/q)^n‖`. -/
theorem irrational_of_shortIntervalPrimes_mahler {θ : ℝ} (hθ : θ < 2 / 3)
    (hS : ShortIntervalPrimes θ) (hM : MahlerRationalPowers) {A} (hA : IsMinMills A) :
    Irrational A := by
  -- normalise the exponent to `1/2 ≤ θ' < 2/3`
  set θ' := max θ (1 / 2) with hθ'def
  have hθ'0 : 0 ≤ θ' := le_trans (by norm_num) (le_max_right θ (1 / 2))
  have hθ'lt : θ' < 2 / 3 := max_lt hθ (by norm_num)
  obtain ⟨Q₀, hQ⟩ := minMills_small_step hθ'0 hθ'lt.le (hS.mono (le_max_left θ (1 / 2)))
  have hA1 : 1 < A := hA.1.1
  have hAM : IsMills A := hA.1.2
  have hA0 : 0 < A := by linarith
  let P : ℕ → ℕ := fun k => ⌊A ^ 3 ^ (k + 1)⌋₊
  have hP2 : ∀ k, 2 ≤ P k := fun k => ((isMills_iff A).mp hAM k).two_le
  have hPk : ∀ k, k ≤ P k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 : P k ^ 3 ≤ P (k + 1) := (mills_step hA1 hAM k).1
      have h2 := hP2 k
      have h3 : P k + 1 ≤ P k ^ 3 := by
        have : P k * 1 < P k * (P k * P k) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
        calc P k + 1 ≤ P k * (P k * P k) := by omega
          _ = P k ^ 3 := by ring
      omega
  -- the decay estimate: `3 P^c ε < 4` with `c = 2 - 3θ'`
  set c : ℝ := 2 - 3 * θ' with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hdecay : ∀ k, Q₀ ≤ P k →
      3 * (P k : ℝ) ^ c * (A ^ 3 ^ (k + 1) - P k) < 4 := by
    intro k hk
    set x := A ^ 3 ^ (k + 1) with hx
    set p : ℝ := (P k : ℝ) with hp
    have hx0 : 0 ≤ x := by positivity
    have hpx : p ≤ x := Nat.floor_le hx0
    have hp1 : (1 : ℝ) ≤ p := by rw [hp]; exact_mod_cast (show 1 ≤ P k by linarith [hP2 k])
    have hstep := hQ hA k hk
    have hcube : A ^ 3 ^ (k + 1 + 1) = x ^ 3 := by rw [hx, ← pow_mul, ← pow_succ]
    have hnext : x ^ 3 < (P (k + 1) : ℝ) + 1 := by
      rw [← hcube]; exact Nat.lt_floor_add_one _
    have hstepR : (P (k + 1) : ℝ) ≤ p ^ 3 + stepSize θ' (P k) := hstep
    have hsz : stepSize θ' (P k) ≤ 3 * p ^ (3 * θ') :=
      stepSize_le hθ'lt.le (by linarith [hP2 k])
    have hpow1 : (1 : ℝ) ≤ p ^ (3 * θ') := Real.one_le_rpow hp1 (by linarith)
    set ε := x - p with hε
    have hε0 : 0 ≤ ε := by linarith
    have hexp : p ^ 3 + 3 * p ^ 2 * ε ≤ x ^ 3 := by
      have : x = p + ε := by rw [hε]; ring
      rw [this]; nlinarith [sq_nonneg ε, mul_nonneg (mul_nonneg hε0 hε0) hε0,
        mul_nonneg (by linarith : (0 : ℝ) ≤ p) (mul_nonneg hε0 hε0)]
    have hmain : 3 * p ^ 2 * ε < 4 * p ^ (3 * θ') := by linarith
    have hsplit : p ^ 2 = p ^ (3 * θ') * p ^ c := by
      rw [← Real.rpow_add (by linarith), hcdef, show 3 * θ' + (2 - 3 * θ') = (2 : ℝ) by ring,
        Real.rpow_two]
    rw [hsplit] at hmain
    have hpos : 0 < p ^ (3 * θ') := by linarith
    have : p ^ (3 * θ') * (3 * p ^ c * ε) < p ^ (3 * θ') * 4 := by nlinarith
    exact lt_of_mul_lt_mul_left this hpos.le
  -- suppose `A = r` is rational
  rintro ⟨r, hr⟩
  have hr1 : 1 < r := by exact_mod_cast (hr ▸ hA1 : 1 < (r : ℝ))
  have hrZ : ∀ m : ℤ, (m : ℚ) ≠ r := by
    intro m hm
    have hAm : A = (m : ℝ) := by rw [← hr, ← hm]; push_cast; rfl
    have hm1 : (1 : ℝ) < m := hAm ▸ hA1
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by
      have : (0 : ℤ) < m := by exact_mod_cast (zero_lt_one.trans hm1)
      omega⟩
    have hn2 : 2 ≤ n := by
      have : (1 : ℝ) < n := by exact_mod_cast hm1
      exact_mod_cast this
    have hP0 : P 0 = n ^ 3 := by
      show ⌊A ^ 3 ^ (0 + 1)⌋₊ = n ^ 3
      rw [hAm]; push_cast
      exact_mod_cast Nat.floor_natCast (n ^ 3)
    have := (isMills_iff A).mp hAM 0
    change (P 0).Prime at this
    rw [hP0, pow_succ, pow_two, mul_assoc, Nat.prime_mul_iff] at this
    rcases this with ⟨_, h⟩ | ⟨_, h⟩
    · nlinarith
    · omega
  set L := Real.log A with hL
  have hLpos : 0 < L := Real.log_pos hA1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hM r hr1 hrZ (c * L / 2) (by positivity))
  set K : ℝ := 4 / 3 * 2 ^ c with hK
  set k := max (max Q₀ n₀) ⌈2 * K / (c * L)⌉₊ with hkdef
  set N := 3 ^ (k + 1) with hN
  have hkN : k < N := by
    have := Nat.lt_pow_self (show 1 < 3 by norm_num) (n := k + 1)
    omega
  have hkQ : Q₀ ≤ P k := (le_max_left _ _ |>.trans (le_max_left _ _)).trans (hPk k)
  have hNn₀ : n₀ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hkN.le
  have hkK : 2 * K / (c * L) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hmah := hn₀ N hNn₀
  rw [hr] at hmah
  -- the fractional distance is at most `ε`
  set x := A ^ N with hx
  set p : ℝ := (P k : ℝ) with hp
  have hround : |x - round x| ≤ x - p := by
    have := round_le x (P k : ℤ)
    rw [Int.cast_natCast] at this
    refine this.trans (le_of_eq (abs_of_nonneg ?_))
    exact sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hdec := hdecay k hkQ
  -- lower bound `p ≥ x / 2`
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ p := by rw [hp]; exact_mod_cast hP2 k
    exact this.trans (Nat.floor_le (by positivity))
  have hpx : x / 2 ≤ p := by
    have : x < p + 1 := Nat.lt_floor_add_one x
    linarith
  have hpc : (x / 2) ^ c ≤ p ^ c := Real.rpow_le_rpow (by positivity) hpx hc.le
  have hxc : (x / 2) ^ c = Real.exp (c * L * N) / 2 ^ c := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_def_of_pos (by positivity), hx,
      Real.log_pow]
    congr 2
    ring
  have hE : 0 < Real.exp (c * L * N) := Real.exp_pos _
  have h2c : 0 < (2 : ℝ) ^ c := by positivity
  -- `ε < K / exp(cLN)`
  have hε : x - p < K / Real.exp (c * L * N) := by
    have h1 : 3 * (Real.exp (c * L * N) / 2 ^ c) * (x - p) < 4 := by
      have hε0 : 0 ≤ x - p := sub_nonneg.mpr (Nat.floor_le (by positivity))
      calc 3 * (Real.exp (c * L * N) / 2 ^ c) * (x - p) ≤ 3 * p ^ c * (x - p) := by
            rw [← hxc]; gcongr
        _ < 4 := hdec
    rw [hK, lt_div_iff₀ hE]
    rw [div_eq_mul_inv] at h1
    have : 0 < (2 : ℝ) ^ c := h2c
    field_simp at h1 ⊢
    nlinarith
  -- `K < exp(cLN/2)`
  have hKexp : K < Real.exp (c * L * N / 2) := by
    have hcl : 0 < c * L := by positivity
    have h1 : (k : ℝ) < N := by exact_mod_cast hkN
    have h2 : 2 * K ≤ k * (c * L) := by
      have := (div_le_iff₀ hcl).mp hkK
      linarith
    have h3 : K < c * L * N / 2 := by nlinarith
    linarith [Real.add_one_le_exp (c * L * N / 2)]
  have hfinal : K / Real.exp (c * L * N) < Real.exp (-(c * L / 2) * N) := by
    have hsq : Real.exp (c * L * N) = Real.exp (c * L * N / 2) * Real.exp (c * L * N / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [show -(c * L / 2) * (N : ℝ) = -(c * L * N / 2) by ring, Real.exp_neg, hsq,
      div_lt_iff₀ (by positivity)]
    have hh : 0 < Real.exp (c * L * N / 2) := Real.exp_pos _
    field_simp
    exact hKexp
  linarith

end Mills
