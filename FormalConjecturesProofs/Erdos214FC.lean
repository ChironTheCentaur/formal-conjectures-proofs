module

public import FormalConjecturesProofs.Geometry2dDefs
public import Mathlib.Topology.MetricSpace.Congruence
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Erdős Problem 214 — Partial Resolutions (Csizmadia–Tóth, Juhász 12-point bound, EGMRSS)

We formalize:
- `Erdos214.erdos_214.variants.csizmadia_toth`: `¬ HasRedCopies 8` (Csizmadia–Tóth 1994),
  using the triangular lattice of open disks of radius `1/2` at spacing `2` and the
  regular heptagon of radius `21/25` plus its center.
- `Erdos214.erdos_214.variants.juhasz_twelve_points`: `¬ HasRedCopies 12` (Juhász 1979),
  as an immediate corollary via antitonicity of `HasRedCopies`.
- `Erdos214.erdos_214.variants.egmrss`: `3 ≤ k ∧ k ≤ 10 ^ 12` (EGMRSS 1975),
  proving `HasRedCopies 3` and combining with `¬ HasRedCopies 8`.
-/

set_option autoImplicit false

@[expose] public section

open scoped Congruent EuclideanGeometry ComplexConjugate

namespace Erdos214

/-- Colouring the points of `S` blue and the points of `Sᶜ` red gives a red/blue colouring of
$\mathbb{R}^2$; it is unit-distance-avoiding if no two blue points are distance $1$ apart. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

/-- Any unit-distance-avoiding colouring contains a congruent red copy of every set of `n`
points. -/
def HasRedCopies (n : ℕ) : Prop :=
  ∀ S : Set ℝ², UnitDistanceAvoiding S → ∀ K : Fin n → ℝ², Function.Injective K →
    ∃ p : Fin n → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)

/-- The largest integer `k` such that any unit-distance-avoiding colouring contains a congruent
red copy of every set of `k` points. -/
noncomputable def k : ℕ := sSup {n | HasRedCopies n}

/-! ### Isometric equivalence between `ℝ²` and `ℂ` -/

private noncomputable def e2C : ℝ² ≃ᵢ ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := !₂[z.re, z.im]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  isometry_toFun := by
    intro x y
    rw [edist_dist, edist_dist]
    congr 1
    rw [EuclideanSpace.dist_eq, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Fin.sum_univ_two, Real.dist_eq, Complex.sub_re, Complex.sub_im, sq, abs_mul_abs_self]

private def UnitDistanceAvoidingC (S : Set ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

private def HasRedCopiesC (n : ℕ) : Prop :=
  ∀ S : Set ℂ, UnitDistanceAvoidingC S → ∀ K : Fin n → ℂ, Function.Injective K →
    ∃ p : Fin n → ℂ, (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)

private lemma hasRedCopies_iff_complex (n : ℕ) : HasRedCopies n ↔ HasRedCopiesC n := by
  constructor
  · intro h S hS K hK
    have hS' : UnitDistanceAvoiding (e2C ⁻¹' S) := by
      intro x hx y hy
      simpa [e2C.dist_eq] using hS (e2C x) hx (e2C y) hy
    have hK' : Function.Injective (e2C.symm ∘ K) := e2C.symm.injective.comp hK
    obtain ⟨p, hpS, hpK⟩ := h (e2C ⁻¹' S) hS' (e2C.symm ∘ K) hK'
    refine ⟨e2C ∘ p, fun i => hpS i, ?_⟩
    have h1 : (e2C ∘ p) ≅ (e2C.symm ∘ K) := hpK.comp_left e2C.isometry
    have h2 : (e2C ∘ (e2C.symm ∘ K)) = K := by ext i; simp
    have h3 : (e2C ∘ p) ≅ (e2C ∘ (e2C.symm ∘ K)) := h1.comp_right e2C.isometry
    rwa [h2] at h3
  · intro h S hS K hK
    have hS' : UnitDistanceAvoidingC (e2C.symm ⁻¹' S) := by
      intro x hx y hy
      simpa [e2C.symm.dist_eq] using hS (e2C.symm x) hx (e2C.symm y) hy
    have hK' : Function.Injective (e2C ∘ K) := e2C.injective.comp hK
    obtain ⟨p, hpS, hpK⟩ := h (e2C.symm ⁻¹' S) hS' (e2C ∘ K) hK'
    refine ⟨e2C.symm ∘ p, fun i => hpS i, ?_⟩
    have h1 : (e2C.symm ∘ p) ≅ (e2C ∘ K) := hpK.comp_left e2C.symm.isometry
    have h2 : (e2C.symm ∘ (e2C ∘ K)) = K := by ext i; simp
    have h3 : (e2C.symm ∘ p) ≅ (e2C.symm ∘ (e2C ∘ K)) := h1.comp_right e2C.symm.isometry
    rwa [h2] at h3

/-! ### Antitonicity of `HasRedCopies` -/

private lemma hasRedCopies_anti {m n : ℕ} (hmn : m ≤ n) (hn : HasRedCopies n) :
    HasRedCopies m := by
  rw [hasRedCopies_iff_complex] at hn ⊢
  intro S hS K hK
  by_cases hm : m = 0
  · subst hm
    exact ⟨Fin.elim0, fun i => i.elim0, Congruent.of_subsingleton_index⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    let B : ℝ := Finset.univ.sup' hne (fun i : Fin m => ‖K i‖) + 1
    have hB_pos : 0 ≤ B := by
      dsimp only [B]
      have h0 := Finset.le_sup' (fun t : Fin m => ‖K t‖)
        (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hm⟩ : Fin m))
      linarith [norm_nonneg (K ⟨0, Nat.pos_of_ne_zero hm⟩)]
    let K' : Fin n → ℂ := fun i =>
      if hi : i.val < m then K ⟨i.val, hi⟩ else ((B + (i.val : ℝ) : ℝ) : ℂ)
    have hK'_inj : Function.Injective K' := by
      intro i j hij
      dsimp only [K'] at hij
      split_ifs at hij with hi hj hj
      · have h1 := hK hij
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      · exfalso
        have hle : ‖K ⟨i.val, hi⟩‖ ≤ B - 1 := by
          dsimp only [B]
          linarith [Finset.le_sup' (fun t : Fin m => ‖K t‖) (Finset.mem_univ ⟨i.val, hi⟩)]
        have hnorm : ‖((B + (j.val : ℝ) : ℝ) : ℂ)‖ = B + (j.val : ℝ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j.val])]
        rw [hij, hnorm] at hle
        linarith [Nat.cast_nonneg (α := ℝ) j.val]
      · exfalso
        have hle : ‖K ⟨j.val, hj⟩‖ ≤ B - 1 := by
          dsimp only [B]
          linarith [Finset.le_sup' (fun t : Fin m => ‖K t‖) (Finset.mem_univ ⟨j.val, hj⟩)]
        have hnorm : ‖((B + (i.val : ℝ) : ℝ) : ℂ)‖ = B + (i.val : ℝ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.val])]
        rw [← hij, hnorm] at hle
        linarith [Nat.cast_nonneg (α := ℝ) i.val]
      · have h1 : B + (i.val : ℝ) = B + (j.val : ℝ) := by exact_mod_cast hij
        have h2 : (i.val : ℝ) = (j.val : ℝ) := by linarith
        exact Fin.ext (Nat.cast_injective h2)
    obtain ⟨p', hp'S, hp'K⟩ := hn S hS K' hK'_inj
    refine ⟨fun i => p' (Fin.castLE hmn i), fun i => hp'S _, ?_⟩
    rw [congruent_iff_dist_eq]
    intro i j
    have h := hp'K.dist_eq (Fin.castLE hmn i) (Fin.castLE hmn j)
    simpa [K', i.isLt, j.isLt] using h

/-! ### Complex exponential helpers -/

private lemma expI_norm (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private lemma expI_re (t : ℝ) : (Complex.exp ((t : ℂ) * Complex.I)).re = Real.cos t :=
  Complex.exp_ofReal_mul_I_re t

private lemma expI_im (t : ℝ) : (Complex.exp ((t : ℂ) * Complex.I)).im = Real.sin t :=
  Complex.exp_ofReal_mul_I_im t

private lemma conj_exp_hept (φ : ℝ) (j : Fin 7) :
    conj (Complex.exp (((φ + 2 * Real.pi * ((-j : Fin 7) : ℝ) / 7 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((((-φ) + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [Complex.exp_eq_exp_iff_exists_int]
  by_cases hj0 : j.val = 0
  · refine ⟨0, ?_⟩
    have hj : j = 0 := Fin.ext hj0
    subst hj
    simp
  · refine ⟨-1, ?_⟩
    have hval : ((-j : Fin 7) : ℕ) = 7 - j.val := by
      have h1 : j.val < 7 := j.isLt
      have h2 : 0 < j.val := Nat.pos_of_ne_zero hj0
      change (7 - j.val) % 7 = 7 - j.val
      exact Nat.mod_eq_of_lt (by omega)
    have hreal : (((-j : Fin 7) : ℕ) : ℝ) = 7 - (j.val : ℝ) := by
      rw [hval, Nat.cast_sub (le_of_lt j.isLt)]
      norm_num
    rw [hreal]
    push_cast
    ring

/-! ### Csizmadia–Tóth (1994): `¬ HasRedCopies 8` -/

private noncomputable def latPt (m n : ℤ) : ℂ :=
  ⟨2 * (m : ℝ) + (n : ℝ), (n : ℝ) * Real.sqrt 3⟩

private def triDiskSet : Set ℂ :=
  {z : ℂ | ∃ m n : ℤ, dist z (latPt m n) < (1 : ℝ) / 2}

private lemma latPt_sub (m₁ n₁ m₂ n₂ : ℤ) :
    latPt m₁ n₁ - latPt m₂ n₂ = latPt (m₁ - m₂) (n₁ - n₂) := by
  apply Complex.ext <;> simp [latPt] <;> ring

private lemma latPt_norm_ge_two {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    2 ≤ ‖latPt m n‖ := by
  have hsq : ‖latPt m n‖ ^ 2 =
      4 * (((m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [latPt]
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hint : 1 ≤ m ^ 2 + m * n + n ^ 2 := by
    have hpos : 0 < 4 * (m ^ 2 + m * n + n ^ 2) := by
      have h1 : 4 * (m ^ 2 + m * n + n ^ 2) = (2 * m + n) ^ 2 + 3 * n ^ 2 := by ring
      rw [h1]
      rcases h with hm | hn
      · by_cases hn0 : n = 0
        · subst hn0
          have : 0 < m ^ 2 := sq_pos_of_ne_zero hm
          nlinarith
        · have : 0 < n ^ 2 := sq_pos_of_ne_zero hn0
          nlinarith
      · have : 0 < n ^ 2 := sq_pos_of_ne_zero hn
        nlinarith
    omega
  have hreal : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 := by
    exact_mod_cast hint
  have hge4 : (4 : ℝ) ≤ ‖latPt m n‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (latPt m n)]

private lemma triDiskSet_unitDistanceAvoiding : UnitDistanceAvoidingC triDiskSet := by
  intro x hx y hy
  rcases hx with ⟨m₁, n₁, hx⟩
  rcases hy with ⟨m₂, n₂, hy⟩
  by_cases heq : m₁ = m₂ ∧ n₁ = n₂
  · rcases heq with ⟨rfl, rfl⟩
    have hlt : dist x y < 1 := by
      linarith [dist_triangle x (latPt m₁ n₁) y, dist_comm (latPt m₁ n₁) y]
    exact ne_of_lt hlt
  · have hne : m₁ - m₂ ≠ 0 ∨ n₁ - n₂ ≠ 0 := by
      by_contra h
      push Not at h
      exact heq ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
    have hlat : 2 ≤ dist (latPt m₁ n₁) (latPt m₂ n₂) := by
      rw [dist_eq_norm, latPt_sub]
      exact latPt_norm_ge_two hne
    have hgt : 1 < dist x y := by
      linarith [dist_triangle (latPt m₁ n₁) x (latPt m₂ n₂),
        dist_triangle x y (latPt m₂ n₂), dist_comm (latPt m₁ n₁) x]
    exact ne_of_gt hgt

private lemma triDiskSet_add_latPt {z : ℂ} (m n : ℤ) :
    z + latPt m n ∈ triDiskSet ↔ z ∈ triDiskSet := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a - m, b - n, ?_⟩
    rw [dist_eq_norm] at h ⊢
    have : z - latPt (a - m) (b - n) = (z + latPt m n) - latPt a b := by
      rw [← latPt_sub]; ring
    rwa [this]
  · rintro ⟨a, b, h⟩
    refine ⟨a + m, b + n, ?_⟩
    rw [dist_eq_norm] at h ⊢
    have : (z + latPt m n) - latPt (a + m) (b + n) = z - latPt a b := by
      have : latPt (a + m) (b + n) = latPt a b + latPt m n := by
        apply Complex.ext <;> simp [latPt] <;> ring
      rw [this]; ring
    rwa [this]

private lemma triDiskSet_conj {z : ℂ} :
    conj z ∈ triDiskSet ↔ z ∈ triDiskSet := by
  have hlat : ∀ m n : ℤ, conj (latPt m n) = latPt (m + n) (-n) := by
    intro m n
    apply Complex.ext
    · simp [latPt]; ring
    · simp [latPt]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨m + n, -n, ?_⟩
    rw [← hlat, dist_eq_norm]
    have h1 : z - conj (latPt m n) = conj (conj z - latPt m n) := by
      simp [map_sub]
    rw [h1, Complex.norm_conj]
    rwa [← dist_eq_norm]
  · rintro ⟨m, n, h⟩
    refine ⟨m + n, -n, ?_⟩
    rw [← hlat, dist_eq_norm, ← map_sub, Complex.norm_conj]
    rwa [← dist_eq_norm]

private lemma triDiskSet_neg {z : ℂ} :
    -z ∈ triDiskSet ↔ z ∈ triDiskSet := by
  have hlat : ∀ m n : ℤ, -latPt m n = latPt (-m) (-n) := by
    intro m n
    apply Complex.ext
    · simp [latPt]; ring
    · simp [latPt]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨-m, -n, ?_⟩
    rw [dist_eq_norm, ← hlat]
    have : z - -latPt m n = -(-z - latPt m n) := by ring
    rw [this, norm_neg]
    rwa [← dist_eq_norm]
  · rintro ⟨m, n, h⟩
    refine ⟨-m, -n, ?_⟩
    rw [dist_eq_norm, ← hlat]
    have : -z - -latPt m n = -(z - latPt m n) := by ring
    rw [this, norm_neg]
    rwa [← dist_eq_norm]

private noncomputable def rot60 : ℂ := ⟨(1 : ℝ) / 2, Real.sqrt 3 / 2⟩

private lemma rot60_norm : ‖rot60‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [rot60]
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : (1 / 2 : ℝ) * (1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 := by nlinarith
  rw [h1, Real.sqrt_one]

private lemma rot60_mul_latPt (m n : ℤ) :
    rot60 * latPt m n = latPt (-n) (m + n) := by
  apply Complex.ext
  · simp only [rot60, latPt, Complex.mul_re, Int.cast_neg, Int.cast_add]
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hmul : Real.sqrt 3 / 2 * ((n : ℝ) * Real.sqrt 3) = 3 * (n : ℝ) / 2 := by
      have : Real.sqrt 3 * ((n : ℝ) * Real.sqrt 3) = (n : ℝ) * (Real.sqrt 3 * Real.sqrt 3) := by
        ring
      rw [div_mul_eq_mul_div, this, hs3]; ring
    linarith
  · simp only [rot60, latPt, Complex.mul_im, Int.cast_neg, Int.cast_add]
    ring

private lemma triDiskSet_mul_rot60 {z : ℂ} :
    rot60 * z ∈ triDiskSet ↔ z ∈ triDiskSet := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a + b, -a, ?_⟩
    have h1 : rot60 * latPt (a + b) (-a) = latPt a b := by
      rw [rot60_mul_latPt]
      congr 1 <;> ring
    rw [dist_eq_norm] at h ⊢
    rw [← h1, ← mul_sub, norm_mul, rot60_norm, one_mul] at h
    exact h
  · rintro ⟨m, n, h⟩
    refine ⟨-n, m + n, ?_⟩
    rw [← rot60_mul_latPt, dist_eq_norm, ← mul_sub, norm_mul, rot60_norm, one_mul]
    rwa [← dist_eq_norm]

private lemma triDiskSet_mul_rot60_conj {z : ℂ} :
    conj rot60 * z ∈ triDiskSet ↔ z ∈ triDiskSet := by
  have h : rot60 * (conj rot60 * z) = z := by
    have hmul : rot60 * conj rot60 = 1 := by
      apply Complex.ext
      · simp only [rot60, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
        have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        nlinarith
      · simp only [rot60, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
        ring
    rw [← mul_assoc, hmul, one_mul]
  rw [← triDiskSet_mul_rot60, h]

/-- Radius of the regular heptagon in our Csizmadia–Tóth 8-point set. -/
private noncomputable def hepR : ℝ := 21 / 25

/-- The 8-point configuration: center `0` plus vertices of a regular heptagon of radius `21/25`. -/
private noncomputable def heptagonCenter : Fin 8 → ℂ
  | ⟨0, _⟩ => 0
  | ⟨j + 1, _⟩ => (hepR : ℂ) * Complex.exp (((2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I)

private lemma heptagonCenter_injective : Function.Injective heptagonCenter := by
  intro i j hij
  cases i with
  | mk iv hi =>
    cases j with
    | mk jv hj =>
      cases iv with
      | zero =>
        cases jv with
        | zero => rfl
        | succ j' =>
          exfalso
          simp only [heptagonCenter, hepR] at hij
          have hnorm := congrArg norm hij
          rw [norm_zero, norm_mul, expI_norm, mul_one, Complex.norm_real] at hnorm
          norm_num at hnorm
      | succ i' =>
        cases jv with
        | zero =>
          exfalso
          simp only [heptagonCenter, hepR] at hij
          have hnorm := congrArg norm hij
          rw [norm_zero, norm_mul, expI_norm, mul_one, Complex.norm_real] at hnorm
          norm_num at hnorm
        | succ j' =>
          simp only [heptagonCenter, hepR] at hij
          have hne : ((21 / 25 : ℝ) : ℂ) ≠ 0 := by norm_num
          have hexp := mul_left_cancel₀ hne hij
          rw [Complex.exp_eq_exp_iff_exists_int] at hexp
          rcases hexp with ⟨k, hk⟩
          have hk' : (2 * Real.pi * (i' : ℝ) / 7 : ℝ) =
              (2 * Real.pi * (j' : ℝ) / 7 : ℝ) + (k : ℝ) * (2 * Real.pi) := by
            have h1 := congrArg Complex.im hk
            simpa [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im] using h1
          have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
          have hdiff : ((i' : ℝ) - (j' : ℝ)) = 7 * (k : ℝ) := by nlinarith
          have hdiffZ : ((i' : ℤ) - (j' : ℤ)) = 7 * k := by exact_mod_cast hdiff
          exact Fin.ext (show i' + 1 = j' + 1 by omega)

private lemma heptagon_congruent_form {p : Fin 8 → ℂ} (hp : p ≅ heptagonCenter) :
    ∃ θ : ℝ, ∀ j : Fin 7, ∃ i : Fin 8,
      p i = p 0 + (hepR : ℂ) * Complex.exp (((θ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
  have hRpos : (0 : ℝ) < hepR := by norm_num [hepR]
  have hRne : (hepR : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hRpos
  let c : ℂ := p 0
  let u : Fin 7 → ℂ := fun j => (p j.succ - c) / (hepR : ℂ)
  have hu_norm : ∀ j : Fin 7, ‖u j‖ = 1 := by
    intro j
    dsimp only [u, c]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
    have hd := hp.dist_eq j.succ 0
    rw [dist_eq_norm, dist_eq_norm] at hd
    have hK : ‖heptagonCenter j.succ - heptagonCenter 0‖ = hepR := by
      cases j with
      | mk j hj =>
        change ‖(hepR : ℂ) * Complex.exp (((2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) - 0‖ = hepR
        rw [sub_zero, norm_mul, expI_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hRpos.le]
    rw [hd, hK, div_self (ne_of_gt hRpos)]
  let ζ : Fin 7 → ℂ := fun j => Complex.exp (((2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ∀ j : Fin 7, ‖ζ j‖ = 1 := fun j => expI_norm _
  have hu_dist : ∀ j k : Fin 7, ‖u j - u k‖ = ‖ζ j - ζ k‖ := by
    intro j k
    dsimp only [u, c]
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hRpos.le]
    have hd := hp.dist_eq j.succ k.succ
    rw [dist_eq_norm, dist_eq_norm] at hd
    have hK : heptagonCenter j.succ - heptagonCenter k.succ = (hepR : ℂ) * (ζ j - ζ k) := by
      cases j; cases k; simp [heptagonCenter, ζ, mul_sub]
    rw [hd, hK, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
      mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
  have hre : ∀ j k : Fin 7, (u j * conj (u k)).re = (ζ j * conj (ζ k)).re := by
    intro j k
    have hsq : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 →
        ‖a - b‖ ^ 2 = 2 - 2 * (a * conj b).re := by
      intro a b ha hb
      rw [Complex.sq_norm, Complex.normSq_apply]
      have ha' : a.re * a.re + a.im * a.im = 1 := by
        have := congrArg (· ^ 2) ha
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        simpa using this
      have hb' : b.re * b.re + b.im * b.im = 1 := by
        have := congrArg (· ^ 2) hb
        rw [Complex.sq_norm, Complex.normSq_apply] at this
        simpa using this
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith
    have h1 := hsq (u j) (u k) (hu_norm j) (hu_norm k)
    have h2 := hsq (ζ j) (ζ k) (hζ_norm j) (hζ_norm k)
    rw [hu_dist j k] at h1
    linarith
  let w : Fin 7 → ℂ := fun j => u j * conj (u 0)
  have hw_norm : ∀ j, ‖w j‖ = 1 := by
    intro j; simp [w, hu_norm]
  have hζ0 : ζ 0 = 1 := by simp [ζ]
  have hw_re : ∀ j, (w j).re = (ζ j).re := by
    intro j
    simpa [w, hζ0] using hre j 0
  have hu0_mul : conj (u 0) * u 0 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm 0]; simp
  have hmul_u0 : ∀ j, w j * u 0 = u j := by
    intro j
    dsimp only [w]
    rw [mul_assoc, hu0_mul, mul_one]
  have hw1_cases : w 1 = ζ 1 ∨ w 1 = conj (ζ 1) := by
    have h1 : (w 1).re ^ 2 + (w 1).im ^ 2 = 1 := by
      have := congrArg (· ^ 2) (hw_norm 1)
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simpa [sq] using this
    have h2 : (ζ 1).re ^ 2 + (ζ 1).im ^ 2 = 1 := by
      have := congrArg (· ^ 2) (hζ_norm 1)
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simpa [sq] using this
    rw [hw_re 1] at h1
    have him : (w 1).im = (ζ 1).im ∨ (w 1).im = -(ζ 1).im := by
      have : ((w 1).im - (ζ 1).im) * ((w 1).im + (ζ 1).im) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases him with him | him
    · left; exact Complex.ext (hw_re 1) him
    · right; exact Complex.ext (by simpa using hw_re 1) (by simpa using him)
  have hsin_ne : (ζ 1).im ≠ 0 := by
    have h1 : (ζ 1).im = Real.sin (2 * Real.pi / 7) := by
      dsimp only [ζ]
      rw [expI_im]
      norm_num
    rw [h1]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, u 0 = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    refine ⟨Complex.arg (u 0), ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (u 0)
    rw [hu_norm 0, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hw_dot : ∀ j, (w j * conj (w 1)).re = (ζ j * conj (ζ 1)).re := by
    intro j
    have h1 : w j * conj (w 1) = u j * conj (u 1) := by
      dsimp only [w]
      rw [map_mul, Complex.conj_conj]
      calc u j * conj (u 0) * (conj (u 1) * u 0)
          = u j * (conj (u 0) * u 0) * conj (u 1) := by ring
        _ = u j * conj (u 1) := by rw [hu0_mul, mul_one]
    rw [h1, hre j 1]
  rcases hw1_cases with hw1 | hw1
  · have hw_eq : ∀ j : Fin 7, w j = ζ j := by
      intro j
      apply Complex.ext (hw_re j)
      have hd := hw_dot j
      rw [hw1] at hd
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hw_re j] at hd
      have hmul : ((w j).im - (ζ j).im) * (ζ 1).im = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsin_ne)
    refine ⟨θ₀, fun j => ⟨j.succ, ?_⟩⟩
    have hpj : p j.succ = c + (hepR : ℂ) * u j := by
      dsimp only [u, c]
      field_simp [hRne]
      ring
    rw [hpj, ← hmul_u0 j, hw_eq j, hθ₀]
    dsimp only [c, ζ]
    rw [← Complex.exp_add]
    congr 2
    congr 1
    push_cast
    ring
  · have hw_eq : ∀ j : Fin 7, w j = conj (ζ j) := by
      intro j
      apply Complex.ext (by simpa using hw_re j)
      have hd := hw_dot j
      rw [hw1, Complex.conj_conj] at hd
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hw_re j] at hd
      simp only [Complex.conj_im]
      have hmul : ((w j).im + (ζ j).im) * (ζ 1).im = 0 := by linarith
      have hsum : (w j).im + (ζ j).im = 0 := (mul_eq_zero.mp hmul).resolve_right hsin_ne
      linarith
    refine ⟨θ₀, fun j => ⟨(-j : Fin 7).succ, ?_⟩⟩
    let k : Fin 7 := -j
    have hzk : conj (ζ k) = ζ j := by
      simpa [ζ, k] using conj_exp_hept 0 j
    have hpk : p k.succ = c + (hepR : ℂ) * u k := by
      dsimp only [u, c]
      field_simp [hRne]
      ring
    change p k.succ = _
    rw [hpk, ← hmul_u0 k, hw_eq k, hzk, hθ₀]
    dsimp only [c, ζ]
    rw [← Complex.exp_add]
    congr 2
    congr 1
    push_cast
    ring

/-! ### Elementary trig and quadratic bounds for Csizmadia–Tóth -/

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at this
    have h3 : Real.cos (x / 2) ^ 2 + Real.sin (x / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x / 2)
    linarith
  have h2 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have := sq_le_sq.mpr h2
    simpa [sq_abs] using this
  linarith

private lemma cos_pi_div_seven_gt : (89875 : ℝ) / 100000 < Real.cos (Real.pi / 7) := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h1 : Real.pi / 7 < 45 / 100 := by linarith
  have h2 : 0 < Real.pi / 7 := by positivity
  have h3 := one_sub_sq_div_two_le_cos (Real.pi / 7)
  nlinarith

private lemma cos_35_gt : (93875 : ℝ) / 100000 ≤ Real.cos (7 / 20) := by
  have h := one_sub_sq_div_two_le_cos (7 / 20 : ℝ)
  norm_num at h ⊢
  linarith

private lemma tan_35_lt : Real.tan (7 / 20) < 373 / 1000 := by
  rw [Real.tan_eq_sin_div_cos]
  have hsin : Real.sin (7 / 20) ≤ 7 / 20 := Real.sin_le (by norm_num)
  have hcos : (93875 : ℝ) / 100000 ≤ Real.cos (7 / 20) := cos_35_gt
  have hcos_pos : 0 < Real.cos (7 / 20) := by linarith
  rw [div_lt_iff₀ hcos_pos]
  linarith

private lemma quad_bound_pi_div_seven {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 108 / 100) :
    r ^ 2 + hepR ^ 2 - (1 : ℝ) / 4 < 2 * r * hepR * Real.cos (Real.pi / 7) := by
  have hc := cos_pi_div_seven_gt
  have hq : (r - 1 / 2) * (r - 108 / 100) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hR : hepR = 21 / 25 := rfl
  rw [hR]
  nlinarith

private lemma quad_bound_35 {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r < 1194 / 1000) :
    r ^ 2 + hepR ^ 2 - (1 : ℝ) / 4 < 2 * r * hepR * Real.cos (7 / 20) := by
  have hc := cos_35_gt
  have hq : (r - 1 / 2) * (r - 1194 / 1000) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hR : hepR = 21 / 25 := rfl
  rw [hR]
  nlinarith

private lemma circle_pt_in_disk {c v : ℂ} {r α β φ : ℝ}
    (hvc : v - c = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi)
    (hcos : r ^ 2 + hepR ^ 2 - (1 : ℝ) / 4 < 2 * r * hepR * Real.cos β)
    (hdiff : |φ - α| ≤ β) :
    dist (c + (hepR : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) v < (1 : ℝ) / 2 := by
  have hRpos : (0 : ℝ) < hepR := by norm_num [hepR]
  have hsub : (c + (hepR : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) - v =
      (hepR : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
        (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    rw [← hvc]; ring
  have hsq : ‖(c + (hepR : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) - v‖ ^ 2 =
      r ^ 2 + hepR ^ 2 - 2 * r * hepR * Real.cos (φ - α) := by
    rw [hsub, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    rw [expI_re, expI_im, expI_re, expI_im]
    have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have h2 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have h3 : Real.cos (φ - α) = Real.cos φ * Real.cos α + Real.sin φ * Real.sin α :=
      Real.cos_sub φ α
    calc (hepR * Real.cos φ - r * Real.cos α) * (hepR * Real.cos φ - r * Real.cos α) +
          (hepR * Real.sin φ - r * Real.sin α) * (hepR * Real.sin φ - r * Real.sin α)
        = hepR ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
            r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) -
            2 * r * hepR * (Real.cos φ * Real.cos α + Real.sin φ * Real.sin α) := by ring
      _ = r ^ 2 + hepR ^ 2 - 2 * r * hepR * Real.cos (φ - α) := by
          rw [h1, h2, ← h3]; ring
  have hcos_le : Real.cos β ≤ Real.cos (φ - α) := by
    rw [← Real.cos_abs (φ - α)]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, hdiff.trans hβpi⟩ ⟨hβ0, hβpi⟩ hdiff
  have hlt : ‖(c + (hepR : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) - v‖ ^ 2 < ((1 : ℝ) / 2) ^ 2 := by
    rw [hsq]
    have hprod : 0 < 2 * r * hepR := by positivity
    have : 2 * r * hepR * Real.cos β ≤ 2 * r * hepR * Real.cos (φ - α) :=
      mul_le_mul_of_nonneg_left hcos_le hprod.le
    linarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg ((c + (hepR : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) - v)]

private lemma exists_hept_shift (θ a : ℝ) :
    ∃ k : ℤ, a ≤ θ + (k : ℝ) * (2 * Real.pi / 7) ∧
      θ + (k : ℝ) * (2 * Real.pi / 7) < a + 2 * Real.pi / 7 := by
  have hL : (0 : ℝ) < 2 * Real.pi / 7 := by positivity
  let t : ℝ := (a - θ) / (2 * Real.pi / 7)
  refine ⟨⌈t⌉, ?_, ?_⟩
  · have h1 : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
    have h2 : a - θ ≤ (⌈t⌉ : ℝ) * (2 * Real.pi / 7) := by
      rwa [div_le_iff₀ hL] at h1
    linarith
  · have h1 : (⌈t⌉ : ℝ) < t + 1 := Int.ceil_lt_add_one t
    have h2 : (⌈t⌉ : ℝ) * (2 * Real.pi / 7) < (t + 1) * (2 * Real.pi / 7) :=
      mul_lt_mul_of_pos_right h1 hL
    have h3 : (t + 1) * (2 * Real.pi / 7) = a - θ + 2 * Real.pi / 7 := by
      dsimp only [t]; field_simp [ne_of_gt hL]
    linarith

private lemma exp_hept_shift (θ : ℝ) (k : ℤ) :
    ∃ j : Fin 7,
      Complex.exp (((θ + (k : ℝ) * (2 * Real.pi / 7) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
  let r : ℤ := k % 7
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by norm_num)
  have hr7 : r < 7 := Int.emod_lt_of_pos k (by norm_num)
  refine ⟨⟨r.toNat, by omega⟩, ?_⟩
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k / 7, ?_⟩
  have hrnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hreal : (k : ℝ) = 7 * ((k / 7 : ℤ) : ℝ) + ((r.toNat : ℕ) : ℝ) := by
    exact_mod_cast (by dsimp only [r] at hrnat ⊢; omega : k = 7 * (k / 7) + (r.toNat : ℤ))
  have harg : θ + (k : ℝ) * (2 * Real.pi / 7) =
      θ + 2 * Real.pi * ((r.toNat : ℕ) : ℝ) / 7 + ((k / 7 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hreal]; ring
  rw [harg]
  push_cast
  ring

private lemma heptagon_hits_on_triangle {c : ℂ} (θ : ℝ)
    (hy0 : 0 ≤ c.im) (hyx : c.im * Real.sqrt 3 ≤ c.re) (hx1 : c.re ≤ 1) :
    c ∈ triDiskSet ∨ ∃ j : Fin 7,
      c + (hepR : ℂ) * Complex.exp (((θ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) ∈
        triDiskSet := by
  set x : ℝ := c.re
  set y : ℝ := c.im
  set r₀ : ℝ := ‖c‖
  have hx0 : 0 ≤ x := by nlinarith [Real.sqrt_nonneg 3]
  have hr₀_sq : r₀ ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp only [r₀, x, y]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3y : 3 * y ^ 2 ≤ x ^ 2 := by
    have hsq : (y * Real.sqrt 3) ^ 2 ≤ x ^ 2 := sq_le_sq' (by nlinarith) hyx
    have hmul : (y * Real.sqrt 3) ^ 2 = 3 * y ^ 2 := by rw [mul_pow, hs3_sq]; ring
    linarith
  by_cases h1 : r₀ < 1 / 2
  · left
    refine ⟨0, 0, ?_⟩
    have hlat0 : latPt 0 0 = 0 := by apply Complex.ext <;> simp [latPt]
    rw [hlat0, dist_zero_right]
    exact h1
  push Not at h1
  have hr₀_pos : 0 < r₀ := by linarith
  have hx_pos : 0 < x := by
    by_contra h
    have hx0' : x = 0 := le_antisymm (not_lt.mp h) hx0
    have hy0' : y = 0 := by nlinarith
    have : r₀ ^ 2 = 0 := by rw [hr₀_sq, hx0', hy0']; norm_num
    nlinarith
  let α₀ : ℝ := Real.pi + Real.arctan (y / x)
  have h0c : (0 : ℂ) - c = (r₀ : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I) := by
    have hcos : Real.cos (Real.arctan (y / x)) = 1 / Real.sqrt (1 + (y / x) ^ 2) :=
      Real.cos_arctan (y / x)
    have hsin : Real.sin (Real.arctan (y / x)) = (y / x) / Real.sqrt (1 + (y / x) ^ 2) :=
      Real.sin_arctan (y / x)
    have hsq : Real.sqrt (1 + (y / x) ^ 2) = r₀ / x := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp [ne_of_gt hx_pos]
      linarith [hr₀_sq]
    apply Complex.ext
    · simp only [zero_sub, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [expI_re]
      dsimp only [α₀]
      rw [add_comm Real.pi, Real.cos_add_pi, hcos, hsq]
      field_simp [ne_of_gt hx_pos, ne_of_gt hr₀_pos]
      rfl
    · simp only [zero_sub, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [expI_im]
      dsimp only [α₀]
      rw [add_comm Real.pi, Real.sin_add_pi, hsin, hsq]
      field_simp [ne_of_gt hx_pos, ne_of_gt hr₀_pos]
      rfl
  by_cases h2 : r₀ ≤ 108 / 100
  · right
    obtain ⟨k, hk1, hk2⟩ := exists_hept_shift θ (α₀ - Real.pi / 7)
    obtain ⟨j, hj⟩ := exp_hept_shift θ k
    refine ⟨j, 0, 0, ?_⟩
    have hlat0 : latPt 0 0 = 0 := by apply Complex.ext <;> simp [latPt]
    rw [hlat0, ← hj]
    have hdiff : |(θ + (k : ℝ) * (2 * Real.pi / 7)) - α₀| ≤ Real.pi / 7 := by
      rw [abs_le]; constructor <;> linarith
    exact circle_pt_in_disk h0c hr₀_pos (by positivity) (by linarith [Real.pi_pos])
      (quad_bound_pi_div_seven h1 h2) hdiff
  push Not at h2
  right
  have hx_gt : 935 / 1000 < x := by
    have hxsq : (935 / 1000 : ℝ) ^ 2 < x ^ 2 := by nlinarith
    nlinarith
  have hy_gt : 407 / 1000 < y := by
    have hysq : (407 / 1000 : ℝ) ^ 2 < y ^ 2 := by nlinarith
    nlinarith
  have hr₀_lt : r₀ < 1194 / 1000 := by
    have hr0sq : r₀ ^ 2 < (1194 / 1000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  let v1 : ℂ := latPt 1 0
  have hv1_eq : v1 = ((2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [v1, latPt]
  set r₁ : ℝ := ‖v1 - c‖
  have hr₁_sq : r₁ ^ 2 = (2 - x) ^ 2 + y ^ 2 := by
    dsimp only [r₁, x, y]
    rw [hv1_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2x_pos : 0 < 2 - x := by linarith
  have hr₁_ge : 1 / 2 ≤ r₁ := by
    have : (1 / 2 : ℝ) ^ 2 ≤ r₁ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (v1 - c)]
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁_lt : r₁ < 1194 / 1000 := by
    have hdec : (x - 935 / 1000) * (4 / 3 * (x + 935 / 1000) - 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hr1sq : r₁ ^ 2 < (1194 / 1000 : ℝ) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (v1 - c)]
  let α₁ : ℝ := 2 * Real.pi - Real.arctan (y / (2 - x))
  have h1c : v1 - c = (r₁ : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) := by
    have hcos : Real.cos (Real.arctan (y / (2 - x))) = 1 / Real.sqrt (1 + (y / (2 - x)) ^ 2) :=
      Real.cos_arctan (y / (2 - x))
    have hsin : Real.sin (Real.arctan (y / (2 - x))) =
        (y / (2 - x)) / Real.sqrt (1 + (y / (2 - x)) ^ 2) :=
      Real.sin_arctan (y / (2 - x))
    have hsq : Real.sqrt (1 + (y / (2 - x)) ^ 2) = r₁ / (2 - x) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp [ne_of_gt h2x_pos]
      linarith [hr₁_sq]
    apply Complex.ext
    · simp only [hv1_eq, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [expI_re]
      dsimp only [α₁]
      rw [Real.cos_two_pi_sub, hcos, hsq]
      field_simp [ne_of_gt h2x_pos, ne_of_gt hr₁_pos]
      rfl
    · simp only [hv1_eq, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im,
        Complex.ofReal_re, zero_mul, add_zero]
      rw [expI_im]
      dsimp only [α₁]
      rw [Real.sin_two_pi_sub, hsin, hsq]
      field_simp [ne_of_gt h2x_pos, ne_of_gt hr₁_pos]
      rfl
  have harctan_le : ∀ t : ℝ, t ≤ 1 / Real.sqrt 3 → Real.arctan t ≤ Real.pi / 6 := by
    intro t ht
    rw [← Real.tan_pi_div_six] at ht
    have := Real.arctan_strictMono.monotone ht
    rwa [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
  have h_yx_le : y / x ≤ 1 / Real.sqrt 3 := by
    rw [div_le_div_iff₀ hx_pos hs3_pos]; linarith
  have h_y2x_le : y / (2 - x) ≤ 1 / Real.sqrt 3 := by
    rw [div_le_div_iff₀ h2x_pos hs3_pos]
    calc y * Real.sqrt 3 ≤ x := hyx
      _ ≤ 2 - x := by linarith
      _ = 1 * (2 - x) := (one_mul _).symm
  have hdiff_lo : 2 * Real.pi / 3 ≤ α₁ - α₀ := by
    have h1' := harctan_le (y / x) h_yx_le
    have h2' := harctan_le (y / (2 - x)) h_y2x_le
    dsimp only [α₀, α₁]
    linarith
  have harctan_gt : ∀ t : ℝ, 373 / 1000 < t → (7 : ℝ) / 20 < Real.arctan t := by
    intro t ht
    have h1' : Real.tan (7 / 20) < t := lt_trans tan_35_lt ht
    have h2' := Real.arctan_strictMono h1'
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rwa [Real.arctan_tan (by linarith) (by linarith)] at h2'
  have h_yx_gt : 373 / 1000 < y / x := by
    rw [lt_div_iff₀ hx_pos]
    calc (373 / 1000 : ℝ) * x ≤ 373 / 1000 * 1 := by linarith
      _ < y := by linarith
  have h_y2x_gt : 373 / 1000 < y / (2 - x) := by
    rw [lt_div_iff₀ h2x_pos]
    calc (373 / 1000 : ℝ) * (2 - x) < 373 / 1000 * (1065 / 1000) := by linarith
      _ < y := by linarith
  have hdiff_hi : α₁ - α₀ < Real.pi - 7 / 10 := by
    have h1' := harctan_gt (y / x) h_yx_gt
    have h2' := harctan_gt (y / (2 - x)) h_y2x_gt
    dsimp only [α₀, α₁]
    linarith
  obtain ⟨k, hk1, hk2⟩ := exists_hept_shift θ (α₀ - 7 / 20)
  set φ : ℝ := θ + (k : ℝ) * (2 * Real.pi / 7)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  by_cases hφ : φ ≤ α₀ + 7 / 20
  · obtain ⟨j, hj⟩ := exp_hept_shift θ k
    refine ⟨j, 0, 0, ?_⟩
    have hlat0 : latPt 0 0 = 0 := by apply Complex.ext <;> simp [latPt]
    rw [hlat0, ← hj]
    have hdiff0 : |(θ + (k : ℝ) * (2 * Real.pi / 7)) - α₀| ≤ 7 / 20 := by
      change |φ - α₀| ≤ 7 / 20
      rw [abs_le]
      exact ⟨by linarith only [hk1], by linarith only [hφ]⟩
    exact circle_pt_in_disk h0c hr₀_pos (by norm_num) (by linarith only [hpi_gt])
      (quad_bound_35 h1 hr₀_lt) hdiff0
  · push Not at hφ
    obtain ⟨j, hj⟩ := exp_hept_shift θ (k + 2)
    refine ⟨j, 1, 0, ?_⟩
    rw [← hj]
    have hφ2 : θ + ((k + 2 : ℤ) : ℝ) * (2 * Real.pi / 7) = φ + 4 * Real.pi / 7 := by
      dsimp only [φ]; push_cast; ring
    have hdiff2 : |(θ + ((k + 2 : ℤ) : ℝ) * (2 * Real.pi / 7)) - α₁| ≤ 7 / 20 := by
      rw [hφ2, abs_le]
      exact ⟨by linarith only [hφ, hdiff_hi, hpi_lt], by linarith only [hk2, hdiff_lo, hpi_lt]⟩
    exact circle_pt_in_disk h1c hr₁_pos (by norm_num) (by linarith only [hpi_gt])
      (quad_bound_35 hr₁_ge hr₁_lt) hdiff2

private def HeptHits (z : ℂ) (φ : ℝ) : Prop :=
  z ∈ triDiskSet ∨ ∃ j : Fin 7,
    z + (hepR : ℂ) * Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) ∈
      triDiskSet

private lemma heptHits_of_conj {z : ℂ} {φ : ℝ} (h : HeptHits (conj z) (-φ)) :
    HeptHits z φ := by
  rcases h with hz | ⟨j, hj⟩
  · left; exact triDiskSet_conj.mp hz
  · right
    refine ⟨-j, triDiskSet_conj.mp ?_⟩
    have hzk := conj_exp_hept φ j
    rw [map_add, map_mul, Complex.conj_ofReal, hzk]
    exact hj

private lemma heptHits_of_neg {z : ℂ} {φ : ℝ} (h : HeptHits (-z) (φ + Real.pi)) :
    HeptHits z φ := by
  rcases h with hz | ⟨j, hj⟩
  · left; exact triDiskSet_neg.mp hz
  · right
    refine ⟨j, triDiskSet_neg.mp ?_⟩
    have hexp : -Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((φ + Real.pi + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
      have harg : ((φ + Real.pi + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I =
          ((φ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have heq : -(z + (hepR : ℂ) * Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I)) =
        (-z) + (hepR : ℂ) * Complex.exp (((φ + Real.pi + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
      rw [← hexp]; ring
    rwa [heq]

private lemma rot60_eq_exp : rot60 = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [expI_re]; simp [rot60, Real.cos_pi_div_three]
  · rw [expI_im]; simp [rot60, Real.sin_pi_div_three]

private lemma conj_rot60_eq_exp :
    conj rot60 = Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [expI_re]; simp [rot60, Real.cos_neg, Real.cos_pi_div_three]
  · rw [expI_im]; simp [rot60, Real.sin_neg, Real.sin_pi_div_three]

private lemma heptHits_of_rot60 {z : ℂ} {φ : ℝ} (h : HeptHits (rot60 * z) (φ + Real.pi / 3)) :
    HeptHits z φ := by
  rcases h with hz | ⟨j, hj⟩
  · left; exact triDiskSet_mul_rot60.mp hz
  · right
    refine ⟨j, triDiskSet_mul_rot60.mp ?_⟩
    have hexp : rot60 * Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((φ + Real.pi / 3 + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
      rw [rot60_eq_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have heq : rot60 * (z + (hepR : ℂ) * Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I)) =
        rot60 * z + (hepR : ℂ) * Complex.exp (((φ + Real.pi / 3 + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
      rw [mul_add, ← mul_assoc, mul_comm rot60 (hepR : ℂ), mul_assoc, hexp]
    rwa [heq]

private lemma heptHits_of_rot60_conj {z : ℂ} {φ : ℝ}
    (h : HeptHits (conj rot60 * z) (φ - Real.pi / 3)) :
    HeptHits z φ := by
  rcases h with hz | ⟨j, hj⟩
  · left; exact triDiskSet_mul_rot60_conj.mp hz
  · right
    refine ⟨j, triDiskSet_mul_rot60_conj.mp ?_⟩
    have hexp : conj rot60 * Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((φ - Real.pi / 3 + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
      rw [conj_rot60_eq_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have heq : conj rot60 * (z + (hepR : ℂ) * Complex.exp (((φ + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I)) =
        conj rot60 * z + (hepR : ℂ) * Complex.exp (((φ - Real.pi / 3 + 2 * Real.pi * (j : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
      rw [mul_add, ← mul_assoc, mul_comm (conj rot60) (hepR : ℂ), mul_assoc, hexp]
    rwa [heq]

private lemma heptHits_of_add_latPt {z : ℂ} {φ : ℝ} (m n : ℤ)
    (h : HeptHits (z + latPt m n) φ) : HeptHits z φ := by
  rcases h with hz | ⟨j, hj⟩
  · left; exact (triDiskSet_add_latPt m n).mp hz
  · right
    refine ⟨j, (triDiskSet_add_latPt m n).mp ?_⟩
    simpa [add_assoc, add_comm, add_left_comm] using hj

private lemma heptHits_first_quad {z : ℂ} (φ : ℝ)
    (hzre0 : 0 ≤ z.re) (hzre1 : z.re ≤ 1) (hzim0 : 0 ≤ z.im) (hzim1 : z.im ≤ Real.sqrt 3 / 2) :
    HeptHits z φ := by
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  by_cases hT : z.im * Real.sqrt 3 ≤ z.re
  · exact heptagon_hits_on_triangle φ hzim0 hT hzre1
  push Not at hT
  by_cases hbis : z.re + z.im * Real.sqrt 3 ≤ 2
  · by_cases h60 : z.im ≤ z.re * Real.sqrt 3
    · apply heptHits_of_conj
      apply heptHits_of_rot60
      have hwre : (rot60 * conj z).re = (z.re + z.im * Real.sqrt 3) / 2 := by
        simp [rot60, Complex.mul_re]; ring
      have hwim : (rot60 * conj z).im = (z.re * Real.sqrt 3 - z.im) / 2 := by
        simp [rot60, Complex.mul_im]; ring
      have hmul : (rot60 * conj z).im * Real.sqrt 3 = (3 * z.re - z.im * Real.sqrt 3) / 2 := by
        rw [hwim]; nlinarith
      exact heptagon_hits_on_triangle _
        (by rw [hwim]; linarith)
        (by rw [hmul, hwre]; linarith)
        (by rw [hwre]; linarith)
    · push Not at h60
      apply heptHits_of_rot60_conj
      have hwre : (conj rot60 * z).re = (z.re + z.im * Real.sqrt 3) / 2 := by
        simp [rot60, Complex.mul_re]; ring
      have hwim : (conj rot60 * z).im = (z.im - z.re * Real.sqrt 3) / 2 := by
        simp [rot60, Complex.mul_im]; ring
      have hmul : (conj rot60 * z).im * Real.sqrt 3 = (z.im * Real.sqrt 3 - 3 * z.re) / 2 := by
        rw [hwim]; nlinarith
      exact heptagon_hits_on_triangle _
        (by rw [hwim]; linarith)
        (by rw [hmul, hwre]; linarith)
        (by rw [hwre]; linarith)
  · push Not at hbis
    apply heptHits_of_neg
    apply heptHits_of_add_latPt 0 1
    apply heptHits_of_rot60_conj
    let z₂ : ℂ := -z + latPt 0 1
    have hz2re : z₂.re = 1 - z.re := by simp [z₂, latPt]; ring
    have hz2im : z₂.im = Real.sqrt 3 - z.im := by simp [z₂, latPt]; ring
    have hwre : (conj rot60 * z₂).re = (z₂.re + z₂.im * Real.sqrt 3) / 2 := by
      simp [rot60, Complex.mul_re]; ring
    have hwim : (conj rot60 * z₂).im = (z₂.im - z₂.re * Real.sqrt 3) / 2 := by
      simp [rot60, Complex.mul_im]; ring
    have hsum : z₂.re + z₂.im * Real.sqrt 3 ≤ 2 := by
      have : z₂.im * Real.sqrt 3 = 3 - z.im * Real.sqrt 3 := by rw [hz2im]; nlinarith
      linarith [hz2re]
    have h60' : z₂.re * Real.sqrt 3 ≤ z₂.im := by
      have h1 : z₂.im * Real.sqrt 3 ≥ 3 / 2 := by
        have : z.im * Real.sqrt 3 ≤ 3 / 2 := by nlinarith
        have : z₂.im * Real.sqrt 3 = 3 - z.im * Real.sqrt 3 := by rw [hz2im]; nlinarith
        linarith
      have hz2re_le : z₂.re ≤ 1 / 2 := by linarith
      have : z₂.re * Real.sqrt 3 ≤ Real.sqrt 3 / 2 := by nlinarith [Real.sqrt_nonneg 3]
      linarith [hz2im]
    have hmul : (conj rot60 * z₂).im * Real.sqrt 3 = (z₂.im * Real.sqrt 3 - 3 * z₂.re) / 2 := by
      rw [hwim]; nlinarith
    exact heptagon_hits_on_triangle _
      (by rw [hwim]; linarith)
      (by rw [hmul, hwre]; linarith [hz2re])
      (by rw [hwre]; linarith)

private lemma heptagon_hits_everywhere (c : ℂ) (θ : ℝ) : HeptHits c θ := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let n : ℤ := ⌊c.im / Real.sqrt 3 + 1 / 2⌋
  let m : ℤ := ⌊(c.re - (n : ℝ)) / 2 + 1 / 2⌋
  let c₁ : ℂ := c + latPt (-m) (-n)
  have hc₁_im : |c₁.im| ≤ Real.sqrt 3 / 2 := by
    have h1 : (n : ℝ) ≤ c.im / Real.sqrt 3 + 1 / 2 := Int.floor_le _
    have h2 : c.im / Real.sqrt 3 + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hc1 : c₁.im = c.im - (n : ℝ) * Real.sqrt 3 := by
      simp only [c₁, latPt, Complex.add_im, Int.cast_neg]; ring
    rw [hc1, abs_le]
    have h1' : (n : ℝ) * Real.sqrt 3 ≤ c.im + Real.sqrt 3 / 2 := by
      have := mul_le_mul_of_nonneg_right h1 hs3_pos.le
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hs3_pos)] at this
      linarith
    have h2' : c.im + Real.sqrt 3 / 2 < ((n : ℝ) + 1) * Real.sqrt 3 := by
      have := mul_lt_mul_of_pos_right h2 hs3_pos
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hs3_pos)] at this
      linarith
    constructor <;> linarith
  have hc₁_re : |c₁.re| ≤ 1 := by
    have h1 : (m : ℝ) ≤ (c.re - (n : ℝ)) / 2 + 1 / 2 := Int.floor_le _
    have h2 : (c.re - (n : ℝ)) / 2 + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hc1 : c₁.re = c.re - 2 * (m : ℝ) - (n : ℝ) := by
      simp only [c₁, latPt, Complex.add_re, Int.cast_neg]; ring
    rw [hc1, abs_le]
    constructor <;> linarith
  apply heptHits_of_add_latPt (-m) (-n)
  rcases abs_le.mp hc₁_re with ⟨hre_lo, hre_hi⟩
  rcases abs_le.mp hc₁_im with ⟨him_lo, him_hi⟩
  change HeptHits c₁ θ
  by_cases hre : 0 ≤ c₁.re
  · by_cases him : 0 ≤ c₁.im
    · exact heptHits_first_quad θ hre hre_hi him him_hi
    · apply heptHits_of_conj
      exact heptHits_first_quad (-θ) (by simpa using hre) (by simpa using hre_hi)
        (by simp; linarith) (by simp; linarith)
  · by_cases him : 0 ≤ c₁.im
    · apply heptHits_of_neg
      apply heptHits_of_conj
      exact heptHits_first_quad (-(θ + Real.pi))
        (by simp; linarith) (by simp; linarith)
        (by simp; linarith) (by simp; linarith)
    · apply heptHits_of_neg
      exact heptHits_first_quad (θ + Real.pi)
        (by simp; linarith) (by simp; linarith)
        (by simp; linarith) (by simp; linarith)

/--
The upper bound was improved further by Csizmadia and Tóth [CsTo94] to $k\leq 7$.
-/
theorem erdos_214.variants.csizmadia_toth : ¬ HasRedCopies 8 := by
  rw [hasRedCopies_iff_complex]
  intro h
  obtain ⟨p, hpS, hpK⟩ := h triDiskSet triDiskSet_unitDistanceAvoiding
    heptagonCenter heptagonCenter_injective
  obtain ⟨θ, hθ⟩ := heptagon_congruent_form hpK
  rcases heptagon_hits_everywhere (p 0) θ with hc | ⟨j, hj⟩
  · exact hpS 0 hc
  · obtain ⟨i, hi⟩ := hθ j
    rw [← hi] at hj
    exact hpS i hj

/--
Juhász [Ju79] also improved the upper bound to $k\leq 11$.
-/
theorem erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12 := fun h =>
  erdos_214.variants.csizmadia_toth (hasRedCopies_anti (by norm_num) h)

/-! ### EGMRSS (1975) Lower Bound: `HasRedCopies 3` -/

private lemma hasRedCopies_three : HasRedCopies 3 := by
  rw [hasRedCopies_iff_complex]
  intro S hS K hK
  by_cases hSempty : S = ∅
  · subst hSempty
    exact ⟨K, fun i => by simp, Congruent.refl K⟩
  have hmax_perm : ∃ σ : Equiv.Perm (Fin 3),
      dist (K (σ 0)) (K (σ 2)) ≤ dist (K (σ 0)) (K (σ 1)) ∧
      dist (K (σ 1)) (K (σ 2)) ≤ dist (K (σ 0)) (K (σ 1)) := by
    set d01 := dist (K 0) (K 1)
    set d02 := dist (K 0) (K 2)
    set d12 := dist (K 1) (K 2)
    by_cases h1 : d02 ≤ d01 ∧ d12 ≤ d01
    · exact ⟨Equiv.refl _, h1⟩
    · by_cases h2 : d01 ≤ d02 ∧ d12 ≤ d02
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          simpa [h0, d01, d02] using h2.1
        · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          simpa [h0, d12, d02, dist_comm] using h2.2
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · have h1' : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          have hd02 : d02 ≤ d12 := by
            by_contra hc; push Not at hc
            by_cases h12 : d01 ≤ d02
            · exact h2 ⟨h12, le_of_lt hc⟩
            · exact h1 ⟨le_of_not_ge h12, le_trans (le_of_lt hc) (le_of_not_ge h12)⟩
          simpa [h1', d02, d12, dist_comm] using hd02
        · have h1' : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          have hd01 : d01 ≤ d12 := by
            by_contra hc; push Not at hc
            by_cases h12 : d02 ≤ d01
            · exact h1 ⟨h12, le_of_lt hc⟩
            · exact h2 ⟨le_of_not_ge h12, le_trans (le_of_lt hc) (le_of_not_ge h12)⟩
          simpa [h1', d01, d12, dist_comm] using hd01
  obtain ⟨σ, hσ1, hσ2⟩ := hmax_perm
  let K' : Fin 3 → ℂ := K ∘ σ
  suffices h' : ∃ p' : Fin 3 → ℂ, (∀ i, p' i ∈ Sᶜ) ∧ (p' ≅ K') by
    obtain ⟨p', hp'S, hp'K⟩ := h'
    refine ⟨p' ∘ σ.symm, fun i => hp'S (σ.symm i), ?_⟩
    have h1 := hp'K.index_map σ.symm
    have h2 : K' ∘ σ.symm = K := by ext i; simp [K']
    rwa [h2] at h1
  set a : ℝ := dist (K' 0) (K' 1)
  have ha_pos : 0 < a := dist_pos.mpr (fun h => by
    have := σ.injective (hK h); exact absurd this (by decide))
  have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha_pos
  let e : ℂ := (K' 1 - K' 0) / (a : ℂ)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
      ← dist_eq_norm, dist_comm]
    exact div_self (ne_of_gt ha_pos)
  let z₀_raw : ℂ := conj e * (K' 2 - K' 0)
  let z₀ : ℂ := if 0 ≤ z₀_raw.im then z₀_raw else conj z₀_raw
  have hz₀_im : 0 ≤ z₀.im := by
    dsimp only [z₀]; split_ifs with h
    · exact h
    · simp; linarith
  have hK'_cong : (![(0 : ℂ), (a : ℂ), z₀] : Fin 3 → ℂ) ≅ K' := by
    have h1 : (![(0 : ℂ), (a : ℂ), z₀_raw] : Fin 3 → ℂ) ≅ K' := by
      have hf : Isometry (fun z : ℂ => conj e * (z - K' 0)) := by
        intro x y
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        congr 1
        have : conj e * (x - K' 0) - conj e * (y - K' 0) = conj e * (x - y) := by ring
        rw [this, norm_mul, Complex.norm_conj, he_norm, one_mul]
      have hfun : (![(0 : ℂ), (a : ℂ), z₀_raw] : Fin 3 → ℂ) =
          (fun z : ℂ => conj e * (z - K' 0)) ∘ K' := by
        ext i; fin_cases i
        · simp
        · simp only [Function.comp_apply]
          change (a : ℂ) = conj e * (K' 1 - K' 0)
          have hsub : K' 1 - K' 0 = (a : ℂ) * e := by dsimp only [e]; field_simp [ha_ne]
          rw [hsub]
          have he1 : conj e * e = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he_norm]; simp
          calc (a : ℂ) = (a : ℂ) * 1 := (mul_one _).symm
            _ = (a : ℂ) * (conj e * e) := by rw [he1]
            _ = conj e * ((a : ℂ) * e) := by ring
        · simp [z₀_raw]
      rw [hfun]
      exact (Congruent.refl K').comp_left hf
    dsimp only [z₀]
    split_ifs with h
    · exact h1
    · have hconj : Isometry (conj : ℂ → ℂ) := by
        intro x y
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]
      have hfun : (![(0 : ℂ), (a : ℂ), conj z₀_raw] : Fin 3 → ℂ) =
          conj ∘ (![(0 : ℂ), (a : ℂ), z₀_raw] : Fin 3 → ℂ) := by
        ext i; fin_cases i <;> simp
      rw [hfun]
      exact h1.comp_left hconj
  by_cases hex : ∃ P ∈ S, ∃ Q ∈ S, dist P Q = a
  · obtain ⟨P, hP, Q, hQ, hPQ⟩ := hex
    let u : ℂ := (Q - P) / (a : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
        ← dist_eq_norm, dist_comm, hPQ, div_self (ne_of_gt ha_pos)]
    let R : ℂ := P + u * z₀
    have hPQR : (![P, Q, R] : Fin 3 → ℂ) ≅ K' := by
      have hf : Isometry (fun z : ℂ => P + u * z) := by
        intro x y
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        congr 1
        have : P + u * x - (P + u * y) = u * (x - y) := by ring
        rw [this, norm_mul, hu_norm, one_mul]
      have hfun : (![P, Q, R] : Fin 3 → ℂ) =
          (fun z : ℂ => P + u * z) ∘ (![(0 : ℂ), (a : ℂ), z₀] : Fin 3 → ℂ) := by
        ext i; fin_cases i
        · simp
        · simp only [Function.comp_apply]
          change Q = P + u * (a : ℂ)
          dsimp only [u]; field_simp [ha_ne]; ring
        · simp [R]
      rw [hfun]
      exact hK'_cong.comp_left hf
    have hv_dist : dist (R + 1) (R + rot60) = 1 := by
      rw [dist_eq_norm]
      have hsub : (R + 1) - (R + rot60) = (1 : ℂ) - rot60 := by ring
      rw [hsub, Complex.norm_def, Complex.normSq_apply]
      simp only [rot60, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have : (1 - 1 / 2) * (1 - 1 / 2) + (0 - Real.sqrt 3 / 2) * (0 - Real.sqrt 3 / 2) = 1 := by
        nlinarith
      rw [this, Real.sqrt_one]
    have hred_v : ∃ v : ℂ, ‖v‖ = 1 ∧ R + v ∈ Sᶜ := by
      by_cases h1 : R + 1 ∈ S
      · refine ⟨rot60, rot60_norm, fun h2 => hS _ h1 _ h2 hv_dist⟩
      · exact ⟨1, by simp, h1⟩
    obtain ⟨v, hv_norm, hRv⟩ := hred_v
    refine ⟨![P + v, Q + v, R + v], ?_, ?_⟩
    · intro i; fin_cases i
      · intro h; exact hS _ h _ hP (by rw [dist_eq_norm]; simpa using hv_norm)
      · intro h; exact hS _ h _ hQ (by rw [dist_eq_norm]; simpa using hv_norm)
      · exact hRv
    · have hf : Isometry (fun z : ℂ => z + v) := isometry_add_right v
      have hfun : (![P + v, Q + v, R + v] : Fin 3 → ℂ) =
          (fun z : ℂ => z + v) ∘ (![P, Q, R] : Fin 3 → ℂ) := by
        ext i; fin_cases i <;> simp
      rw [hfun]
      exact hPQR.comp_left hf
  · push Not at hex
    obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.mpr hSempty
    let A₀ : ℂ := ⟨-(a / 2), a * Real.sqrt 3 / 2⟩
    let B₀ : ℂ := ⟨a / 2, a * Real.sqrt 3 / 2⟩
    let C₀ : ℂ := A₀ + z₀
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hA₀_norm : ‖A₀‖ = a := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [A₀]
      have : -(a / 2) * -(a / 2) + a * Real.sqrt 3 / 2 * (a * Real.sqrt 3 / 2) = a ^ 2 := by
        nlinarith
      rw [this, Real.sqrt_sq ha_pos.le]
    have hB₀_norm : ‖B₀‖ = a := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [B₀]
      have : a / 2 * (a / 2) + a * Real.sqrt 3 / 2 * (a * Real.sqrt 3 / 2) = a ^ 2 := by
        nlinarith
      rw [this, Real.sqrt_sq ha_pos.le]
    have hAB₀ : B₀ - A₀ = (a : ℂ) := by
      apply Complex.ext <;> simp [A₀, B₀]
    have hC₀_ge : a * Real.sqrt 3 / 2 ≤ ‖C₀‖ := by
      have him : a * Real.sqrt 3 / 2 ≤ C₀.im := by
        simp only [C₀, A₀, Complex.add_im]; linarith
      exact him.trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm C₀))
    have hC₀_gt : a / 2 < ‖C₀‖ := by
      have hs3_gt : 1 < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith
    have hC₀_pos : 0 < ‖C₀‖ := by linarith
    let t : ℝ := a / (2 * ‖C₀‖)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      dsimp only [t]; rw [div_lt_one (by positivity)]; linarith
    let w : ℂ := ⟨1 - 2 * t ^ 2, 2 * t * Real.sqrt (1 - t ^ 2)⟩
    have hw_norm : ‖w‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [w]
      have hsq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
        Real.mul_self_sqrt (by nlinarith)
      have : (1 - 2 * t ^ 2) * (1 - 2 * t ^ 2) +
          2 * t * Real.sqrt (1 - t ^ 2) * (2 * t * Real.sqrt (1 - t ^ 2)) = 1 := by
        nlinarith
      rw [this, Real.sqrt_one]
    have hw_sub_norm : ‖w - 1‖ = 2 * t := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [w, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      have hsq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
        Real.mul_self_sqrt (by nlinarith)
      have : (1 - 2 * t ^ 2 - 1) * (1 - 2 * t ^ 2 - 1) +
          (2 * t * Real.sqrt (1 - t ^ 2) - 0) * (2 * t * Real.sqrt (1 - t ^ 2) - 0) =
          (2 * t) ^ 2 := by
        nlinarith
      rw [this, Real.sqrt_sq (by linarith)]
    have hC_dist : dist (P + w * C₀) (P + C₀) = a := by
      rw [dist_eq_norm]
      have : P + w * C₀ - (P + C₀) = (w - 1) * C₀ := by ring
      rw [this, norm_mul, hw_sub_norm]
      dsimp only [t]
      field_simp [ne_of_gt hC₀_pos]
    have hred_rot : ∃ q : ℂ, ‖q‖ = 1 ∧ P + q * C₀ ∈ Sᶜ := by
      by_cases h1 : P + C₀ ∈ S
      · refine ⟨w, hw_norm, fun h2 => hex _ h2 _ h1 hC_dist⟩
      · exact ⟨1, by simp, by simpa using h1⟩
    obtain ⟨q, hq_norm, hCq⟩ := hred_rot
    refine ⟨![P + q * A₀, P + q * B₀, P + q * C₀], ?_, ?_⟩
    · intro i; fin_cases i
      · intro h
        exact hex _ h _ hP (by rw [dist_eq_norm]; simp [hq_norm, hA₀_norm])
      · intro h
        exact hex _ h _ hP (by rw [dist_eq_norm]; simp [hq_norm, hB₀_norm])
      · exact hCq
    · have hf : Isometry (fun z : ℂ => P + q * (A₀ + z)) := by
        intro x y
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        congr 1
        have : P + q * (A₀ + x) - (P + q * (A₀ + y)) = q * (x - y) := by ring
        rw [this, norm_mul, hq_norm, one_mul]
      have hfun : (![P + q * A₀, P + q * B₀, P + q * C₀] : Fin 3 → ℂ) =
          (fun z : ℂ => P + q * (A₀ + z)) ∘ (![(0 : ℂ), (a : ℂ), z₀] : Fin 3 → ℂ) := by
        ext i; fin_cases i
        · simp
        · simp only [Function.comp_apply]
          change P + q * B₀ = P + q * (A₀ + (a : ℂ))
          have : A₀ + (a : ℂ) = B₀ := by rw [← hAB₀]; ring
          rw [this]
        · simp [C₀]
      rw [hfun]
      exact hK'_cong.comp_left hf

private lemma k_le_seven : k ≤ 7 := by
  dsimp only [k]
  apply csSup_le
  · exact ⟨3, hasRedCopies_three⟩
  · intro n hn
    by_contra h
    push Not at h
    exact erdos_214.variants.csizmadia_toth (hasRedCopies_anti h hn)

private lemma bddAbove_hasRedCopies : BddAbove {n | HasRedCopies n} := by
  refine ⟨7, fun n hn => ?_⟩
  by_contra h
  push Not at h
  exact erdos_214.variants.csizmadia_toth (hasRedCopies_anti h hn)

/--
Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus [EGMRSS75] had earlier showed that
$3\leq k\leq 10^{12}$.
-/
theorem erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12 := by
  refine ⟨?_, le_trans k_le_seven (by norm_num)⟩
  dsimp only [k]
  exact le_csSup bddAbove_hasRedCopies hasRedCopies_three

end Erdos214
