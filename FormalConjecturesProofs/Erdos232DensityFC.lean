module

public import FormalConjecturesProofs.Erdos214FC
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Erdős Problem 232 — lower bounds for `m₁` (hexagonal discs and Croft's tortoises)

We prove
- `Erdos232.erdos_232.variants.croft_lower_bound : 0.22936 ≤ m₁`, and
- `Erdos232.erdos_232.variants.hexagonal_lower_bound : π / (8√3) ≤ m₁` (a corollary, since
  `π / (8√3) < 0.22936`).

The construction is Croft's [Cr67] "tortoise": the tile `T` is the open disc of radius `1/2`
cut by a regular hexagon whose flats lie at distance `h = cos(π/12)/2` from the centre (so each
flat cuts off a circular segment of half-angle `π/12`). Translates of `T` are placed on the
hexagonal lattice of spacing `L = 1 + cos(π/12) = 1 + 2h`, the lattice directions normal to
the flats.

* Two points of one tile are at distance `< 1` (the tile lies in the open disc of radius `1/2`).
* For a nonzero lattice vector `u`, one of the three flat normals `ν` has `|⟪u, ν⟫| ≥ L`, while
  `|⟪p - q, ν⟫| < 2h` for `p, q ∈ T`; so points of different tiles are at distance
  `> L - 2h = 1`.
* `area T = (π + 3) / 8` exactly: integrate the tile's height, using
  `arcsin (sin (π/12)) = π/12`, `arcsin (√2/2) = π/4` and `arcsin (cos (π/12)) = 5π/12`.
* A rectangle of area `L · L√3/2` is a fundamental domain of the lattice, which gives
  `vol (A ∩ B_R) ≥ (area T / area cell) · vol (B_{R - 1/2 - 2L})`, hence
  `upperDensity A ≥ (π + 3) / (4√3 (1 + cos(π/12))²) ≈ 0.2293645 > 0.22936`.

Statement source: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/232.lean` (definitions and the two statements copied verbatim;
`Erdos214.UnitDistanceAvoiding` comes from `FormalConjecturesProofs.Erdos214FC`, a verbatim copy
of the upstream definition).
-/

set_option autoImplicit false

@[expose] public section

open Filter MeasureTheory
open scoped EuclideanGeometry

namespace Erdos232

/-- The proportion $\lambda(A \cap B_R) / \lambda(B_R)$ of the open ball $B_R$ of radius `R`
centred at the origin that is occupied by `A`. For `R ≤ 0` the ball is empty and the quotient is
`0`; this plays no role for the limit $R \to \infty$. -/
noncomputable def ballDensity (A : Set ℝ²) (R : ℝ) : ℝ :=
  (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : ℝ²) R)).toReal

/-- The upper density $\overline{\delta}(A) = \limsup_{R \to \infty} \lambda(A \cap B_R) /
\lambda(B_R)$, with balls centred at the origin (the upper density does not depend on the
centre). The quotients lie in $[0, 1]$, so this is the genuine limsup. -/
noncomputable def upperDensity (A : Set ℝ²) : ℝ :=
  limsup (ballDensity A) atTop

/-- $m_1 = \sup \overline{\delta}(A)$, where $A$ ranges over the Lebesgue measurable subsets of
$\mathbb{R}^2$ without two points at distance $1$. The set of densities is nonempty (take
$A = \emptyset$) and bounded above by $1$, so `sSup` is the genuine supremum. -/
noncomputable def m₁ : ℝ :=
  sSup {d : ℝ | ∃ A : Set ℝ², NullMeasurableSet A volume ∧
    Erdos214.UnitDistanceAvoiding A ∧ upperDensity A = d}

namespace Croft

/-! ### Constants: `cc = cos(π/12)`, `ss = sin(π/12)`, `hh = cc/2`, `LL = 1 + cc` -/

/-- `cos (π/12) = √2 (√3 + 1) / 4`. -/
noncomputable def cc : ℝ := √2 * (√3 + 1) / 4
/-- `sin (π/12) = √2 (√3 - 1) / 4`. -/
noncomputable def ss : ℝ := √2 * (√3 - 1) / 4
/-- Distance from the centre of the tile to each hexagon flat. -/
noncomputable def hh : ℝ := cc / 2
/-- Lattice spacing. -/
noncomputable def LL : ℝ := 1 + cc

lemma s2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s3sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma s2_lo : (1.41421 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s2_hi : √2 < 1.414214 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma s3_lo : (1.73205 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s3_hi : √3 < 1.732051 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma s3_pos : 0 < √3 := by positivity

lemma cc_eq_cos : cc = Real.cos (Real.pi / 12) := by
  have : Real.pi / 12 = Real.pi / 4 - Real.pi / 6 := by ring
  rw [this, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six,
    Real.sin_pi_div_six, cc]
  ring

lemma ss_eq_sin : ss = Real.sin (Real.pi / 12) := by
  have : Real.pi / 12 = Real.pi / 4 - Real.pi / 6 := by ring
  rw [this, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six,
    Real.sin_pi_div_six, ss]
  ring

lemma cc_eq_sin : cc = Real.sin (5 * Real.pi / 12) := by
  have : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  rw [this, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six,
    Real.sin_pi_div_six, cc]
  ring

lemma cc_lo : (0.9659 : ℝ) < cc := by
  have h1 := s2_lo; have h2 := s3_lo
  have : (1.41421 : ℝ) * (1.73205 + 1) < √2 * (√3 + 1) := by
    apply mul_lt_mul'' h1 (by linarith) (by norm_num) (by norm_num)
  unfold cc; linarith

lemma cc_hi : cc < 0.965927 := by
  have h1 := s2_hi; have h2 := s3_hi
  have : √2 * (√3 + 1) < (1.414214 : ℝ) * (1.732051 + 1) := by
    apply mul_lt_mul'' h1 (by linarith) (by positivity) (by positivity)
  unfold cc; linarith

lemma cc_hi' : cc < (0.965926194 : ℝ) := by
  have h1 := s2_hi; have h2 := s3_hi
  have : √2 * (√3 + 1) < (1.414214 : ℝ) * (1.732051 + 1) := by
    apply mul_lt_mul'' h1 (by linarith) (by positivity) (by positivity)
  unfold cc; linarith

lemma ss_pos : 0 < ss := by
  have := s3_lo; unfold ss; have : 0 < √2 := by positivity
  have : 0 < √3 - 1 := by linarith
  positivity

lemma cc_sq : cc ^ 2 = 1 - ss ^ 2 := by
  unfold cc ss; linear_combination (√3 ^ 2 + 1) / 8 * s2sq + (1 / 4 : ℝ) * s3sq

lemma cc_mul_ss : cc * ss = 1 / 4 := by
  unfold cc ss; linear_combination (√3 ^ 2 - 1) / 16 * s2sq + (1 / 8 : ℝ) * s3sq

lemma hh_pos : 0 < hh := by have := cc_lo; unfold hh; linarith
lemma hh_lt : hh < 1 / 2 := by have := cc_hi; unfold hh; linarith
lemma LL_eq : LL = 1 + 2 * hh := by unfold LL hh; ring
lemma LL_pos : 0 < LL := by have := cc_lo; unfold LL; linarith

/-! ### The tile -/

/-- Half-height of the tile above the abscissa `x`. -/
noncomputable def g (x : ℝ) : ℝ := min (√(1 / 4 - x ^ 2)) ((2 * hh - |x|) / √3)

lemma g_continuous : Continuous g := by
  unfold g
  fun_prop

lemma g_neg (x : ℝ) : g (-x) = g x := by simp [g]

/-- Croft's tortoise: the open disc of radius `1/2` cut by a regular hexagon with flats at
distance `hh` from the centre, written as `|x| < hh, |y| < g x`. -/
def T : Set ℝ² := {p | |p 0| < hh ∧ |p 1| < g (p 0)}

lemma mem_T_props {p : ℝ²} (hp : p ∈ T) :
    p 0 ^ 2 + p 1 ^ 2 < 1 / 4 ∧ |p 0| < hh ∧ |p 0| + √3 * |p 1| < 2 * hh := by
  obtain ⟨h0, h1⟩ := hp
  refine ⟨?_, h0, ?_⟩
  · have h := lt_of_lt_of_le h1 (min_le_left _ _)
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs] at h
    linarith
  · have h := lt_of_lt_of_le h1 (min_le_right _ _)
    rw [lt_div_iff₀ s3_pos] at h
    linarith

lemma T_measurable : MeasurableSet T := by
  have hc0 : Continuous fun p : ℝ² => p 0 := by fun_prop
  have hc1 : Continuous fun p : ℝ² => p 1 := by fun_prop
  exact (measurableSet_lt (continuous_abs.comp hc0).measurable measurable_const).inter
    (measurableSet_lt (continuous_abs.comp hc1).measurable (g_continuous.comp hc0).measurable)

/-! ### Distances -/

lemma dist_eq2 (x y : ℝ²) : dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma norm_eq2 (x : ℝ²) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

lemma norm_lt_of_mem_T {p : ℝ²} (hp : p ∈ T) : ‖p‖ < 1 / 2 := by
  rw [norm_eq2, Real.sqrt_lt' (by norm_num)]
  have := (mem_T_props hp).1; linarith

lemma dist_lt_one_of_mem_T {p q : ℝ²} (hp : p ∈ T) (hq : q ∈ T) : dist p q < 1 := by
  rw [dist_eq2, Real.sqrt_lt' (by norm_num)]
  have h1 := (mem_T_props hp).1; have h2 := (mem_T_props hq).1
  nlinarith [sq_nonneg (p 0 + q 0), sq_nonneg (p 1 + q 1)]

/-- The hexagonal lattice of spacing `LL`, with a basis vector along the first axis. -/
noncomputable def lat (m n : ℤ) : ℝ² := !₂[LL * m + LL / 2 * n, LL * √3 / 2 * n]

@[simp] lemma lat_zero (m n : ℤ) : lat m n 0 = LL * m + LL / 2 * n := by simp [lat]
@[simp] lemma lat_one (m n : ℤ) : lat m n 1 = LL * √3 / 2 * n := by simp [lat]

/-- Linear bounds on a point of the tile, used against the three flat normals. -/
lemma lin_bounds {p : ℝ²} (hp : p ∈ T) :
    |p 0| < hh ∧ |p 0 + √3 * p 1| < 2 * hh ∧ |-p 0 + √3 * p 1| < 2 * hh := by
  obtain ⟨-, h0, h⟩ := mem_T_props hp
  have hs := s3_pos
  have a1 : |√3 * p 1| = √3 * |p 1| := by rw [abs_mul, abs_of_pos hs]
  refine ⟨h0, ?_, ?_⟩
  · calc |p 0 + √3 * p 1| ≤ |p 0| + |√3 * p 1| := abs_add_le _ _
      _ < 2 * hh := by rw [a1]; exact h
  · calc |-p 0 + √3 * p 1| ≤ |-p 0| + |√3 * p 1| := abs_add_le _ _
      _ < 2 * hh := by rw [a1, abs_neg]; exact h

/-- Points of tiles at different lattice sites are more than `1` apart. -/
lemma one_lt_dist {p q : ℝ²} (hp : p ∈ T) (hq : q ∈ T) {m n : ℤ} (hmn : ¬ (m = 0 ∧ n = 0)) :
    1 < dist (lat m n + p) q := by
  rw [dist_eq2, Real.lt_sqrt (by norm_num)]
  simp only [PiLp.add_apply, lat_zero, lat_one]
  set Z0 := LL * m + LL / 2 * n + p 0 - q 0 with hZ0
  set Z1 := LL * √3 / 2 * n + p 1 - q 1 with hZ1
  obtain ⟨p0, pa, pb⟩ := lin_bounds hp
  obtain ⟨q0, qa, qb⟩ := lin_bounds hq
  rw [abs_lt] at p0 pa pb q0 qa qb
  have hL := LL_eq
  have hLp := LL_pos
  have hint : (2 ≤ 2 * m + n ∨ 2 * m + n ≤ -2) ∨ (2 ≤ m + 2 * n ∨ m + 2 * n ≤ -2) ∨
      (2 ≤ n - m ∨ n - m ≤ -2) := by omega
  have h3 := s3sq
  rcases hint with h | h | h
  · -- normal along the first axis
    have key : 1 < |Z0| := by
      rcases h with h | h
      · have hr : (2 : ℝ) ≤ 2 * m + n := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_left hr hLp.le
        rw [lt_abs]; left; rw [hZ0]; linarith
      · have hr : (2 * m + n : ℝ) ≤ -2 := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_left hr hLp.le
        rw [lt_abs]; right; rw [hZ0]; linarith
    have : 1 < Z0 ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg Z0]) key
      rw [sq_abs] at this; linarith
    nlinarith [sq_nonneg Z1]
  · -- normal at angle π/3
    set W := Z0 + √3 * Z1 with hW
    have hWe : W = LL * (m + 2 * n) + (p 0 + √3 * p 1) - (q 0 + √3 * q 1) := by
      rw [hW, hZ0, hZ1]; linear_combination (LL / 2 * n) * h3
    have key : 2 < |W| := by
      rcases h with h | h
      · have hr : (2 : ℝ) ≤ m + 2 * n := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_left hr hLp.le
        rw [lt_abs]; left; rw [hWe]; linarith
      · have hr : (m + 2 * n : ℝ) ≤ -2 := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_left hr hLp.le
        rw [lt_abs]; right; rw [hWe]; linarith
    have hW2 : 4 < W ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg W]) key
      rw [sq_abs] at this; linarith
    have : W ^ 2 ≤ 4 * (Z0 ^ 2 + Z1 ^ 2) := by
      rw [hW]; nlinarith [sq_nonneg (√3 * Z0 - Z1)]
    linarith
  · -- normal at angle 2π/3
    set W := -Z0 + √3 * Z1 with hW
    have hWe : W = LL * (n - m) + (-p 0 + √3 * p 1) - (-q 0 + √3 * q 1) := by
      rw [hW, hZ0, hZ1]; linear_combination (LL / 2 * n) * h3
    have key : 2 < |W| := by
      rcases h with h | h
      · have hr : (2 : ℝ) ≤ n - m := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_left hr hLp.le
        rw [lt_abs]; left; rw [hWe]; linarith
      · have hr : (n - m : ℝ) ≤ -2 := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_left hr hLp.le
        rw [lt_abs]; right; rw [hWe]; linarith
    have hW2 : 4 < W ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg W]) key
      rw [sq_abs] at this; linarith
    have : W ^ 2 ≤ 4 * (Z0 ^ 2 + Z1 ^ 2) := by
      rw [hW]; nlinarith [sq_nonneg (√3 * Z0 + Z1)]
    linarith

/-- The union of the translated tiles. -/
def A : Set ℝ² := {x | ∃ m n : ℤ, x - lat m n ∈ T}

lemma dist_cases {x y : ℝ²} {m n m' n' : ℤ} (hx : x - lat m n ∈ T) (hy : y - lat m' n' ∈ T) :
    (m = m' ∧ n = n' ∧ dist x y < 1) ∨ (¬ (m = m' ∧ n = n') ∧ 1 < dist x y) := by
  by_cases h : m = m' ∧ n = n'
  · left
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    have := dist_lt_one_of_mem_T hx hy
    rwa [dist_sub_right] at this
  · right
    refine ⟨h, ?_⟩
    have h' : ¬ (m - m' = 0 ∧ n - n' = 0) := by omega
    have := one_lt_dist hx hy h'
    convert this using 1
    rw [dist_eq2, dist_eq2]
    congr 1
    simp only [PiLp.add_apply, PiLp.sub_apply, lat_zero, lat_one]
    push_cast
    ring

lemma A_unitDistanceAvoiding : Erdos214.UnitDistanceAvoiding A := by
  rintro x ⟨m, n, hx⟩ y ⟨m', n', hy⟩
  intro h1
  rcases dist_cases hx hy with ⟨-, -, h⟩ | ⟨-, h⟩ <;> linarith

lemma A_measurable : MeasurableSet A := by
  have : A = ⋃ mn : ℤ × ℤ, (fun x => x + -lat mn.1 mn.2) ⁻¹' T := by
    ext x; simp [A, sub_eq_add_neg]
  rw [this]
  exact MeasurableSet.iUnion fun mn => measurable_add_const _ T_measurable

/-! ### Area of the tile -/

lemma ss_hi : ss < 0.3 := by
  have h1 := s2_hi; have h2 := s3_hi; have h3 := s3_lo
  have : √2 * (√3 - 1) < (1.414214 : ℝ) * (1.732051 - 1) := by
    apply mul_lt_mul'' h1 (by linarith) (by positivity) (by linarith)
  unfold ss; linarith

lemma x_add : ss / 2 + √2 / 4 = hh := by unfold ss hh cc; ring

lemma x_mul : ss / 2 * (√2 / 4) = hh ^ 2 - 3 / 16 := by
  unfold ss hh cc
  linear_combination (-(√3 ^ 2 + 3) / 64) * s2sq + (-2 / 64 : ℝ) * s3sq

lemma x1_lt_x2 : ss / 2 < √2 / 4 := by
  have := ss_hi; have := s2_lo; linarith

lemma x2_lt_hh : √2 / 4 < hh := by
  have := x_add; have := ss_pos; linarith

lemma line_sq (x : ℝ) :
    ((2 * hh - x) / √3) ^ 2 - (1 / 4 - x ^ 2) = 4 / 3 * ((x - ss / 2) * (x - √2 / 4)) := by
  rw [div_pow, s3sq]
  linear_combination (4 / 3 * x) * x_add - (4 / 3 : ℝ) * x_mul

lemma g_eq_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx : 0 ≤ (x - ss / 2) * (x - √2 / 4)) (hxh : x ≤ hh) :
    g x = √(1 / 4 - x ^ 2) := by
  unfold g
  rw [abs_of_nonneg hx0]
  apply min_eq_left
  have hl : 0 ≤ (2 * hh - x) / √3 := div_nonneg (by linarith [hh_pos]) s3_pos.le
  rw [← Real.sqrt_sq hl]
  apply Real.sqrt_le_sqrt
  have := line_sq x
  nlinarith

lemma g_eq_line {x : ℝ} (hx0 : 0 ≤ x) (hx : (x - ss / 2) * (x - √2 / 4) ≤ 0) (hxh : x ≤ hh) :
    g x = (2 * hh - x) / √3 := by
  unfold g
  rw [abs_of_nonneg hx0]
  apply min_eq_right
  have hl : 0 ≤ (2 * hh - x) / √3 := div_nonneg (by linarith [hh_pos]) s3_pos.le
  rw [Real.le_sqrt hl]
  all_goals nlinarith [line_sq x, hh_lt]

/-- Antiderivative of `√(1/4 - x²)`. -/
noncomputable def F (x : ℝ) : ℝ := (x * √(1 / 4 - x ^ 2) + Real.arcsin (2 * x) / 4) / 2

lemma hasDerivAt_F {x : ℝ} (hx1 : -(1 / 2) < x) (hx2 : x < 1 / 2) :
    HasDerivAt F (√(1 / 4 - x ^ 2)) x := by
  have hq : 0 < 1 / 4 - x ^ 2 := by nlinarith
  have h1 : HasDerivAt (fun y : ℝ => 1 / 4 - y ^ 2) (-(2 * x)) x := by
    convert (hasDerivAt_pow 2 x).const_sub (1 / 4 : ℝ) using 1; ring
  have h2 := h1.sqrt hq.ne'
  have h3 : HasDerivAt (fun y : ℝ => Real.arcsin (2 * y)) (1 / √(1 - (2 * x) ^ 2) * (2 * 1)) x :=
    (Real.hasDerivAt_arcsin (x := 2 * x) (by linarith) (by linarith)).comp x
      ((hasDerivAt_id x).const_mul 2)
  have h4 := (((hasDerivAt_id x).mul h2).add (h3.div_const 4)).div_const 2
  unfold F
  refine h4.congr_deriv ?_
  have hw : 0 < √(1 / 4 - x ^ 2) := Real.sqrt_pos.2 hq
  have hw2 : √(1 / 4 - x ^ 2) ^ 2 = 1 / 4 - x ^ 2 := Real.sq_sqrt hq.le
  have he : √(1 - (2 * x) ^ 2) = 2 * √(1 / 4 - x ^ 2) := by
    rw [show 1 - (2 * x) ^ 2 = 2 ^ 2 * (1 / 4 - x ^ 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [he]
  simp only [id]
  generalize √(1 / 4 - x ^ 2) = w at hw hw2 ⊢
  field_simp
  linear_combination (-4 : ℝ) * hw2

lemma arcsin_x1 : Real.arcsin (2 * (ss / 2)) = Real.pi / 12 := by
  rw [show 2 * (ss / 2) = ss by ring, ss_eq_sin, Real.arcsin_sin] <;>
    linarith [Real.pi_pos]

lemma arcsin_x2 : Real.arcsin (2 * (√2 / 4)) = Real.pi / 4 := by
  rw [show 2 * (√2 / 4) = √2 / 2 by ring, ← Real.sin_pi_div_four, Real.arcsin_sin] <;>
    linarith [Real.pi_pos]

lemma arcsin_hh : Real.arcsin (2 * hh) = 5 * Real.pi / 12 := by
  rw [show 2 * hh = cc by unfold hh; ring, cc_eq_sin, Real.arcsin_sin] <;>
    linarith [Real.pi_pos]

lemma F_zero : F 0 = 0 := by simp [F]

lemma F_x1 : F (ss / 2) = 1 / 32 + Real.pi / 96 := by
  have hs : 1 / 4 - (ss / 2) ^ 2 = (cc / 2) ^ 2 := by linear_combination (-1 / 4 : ℝ) * cc_sq
  have hc : 0 ≤ cc / 2 := by have := cc_lo; linarith
  unfold F; rw [hs, Real.sqrt_sq hc, arcsin_x1]
  linear_combination (1 / 8 : ℝ) * cc_mul_ss

lemma F_x2 : F (√2 / 4) = 1 / 16 + Real.pi / 32 := by
  have hs : 1 / 4 - (√2 / 4) ^ 2 = (√2 / 4) ^ 2 := by linear_combination (-1 / 8 : ℝ) * s2sq
  unfold F; rw [hs, Real.sqrt_sq (by positivity), arcsin_x2]
  linear_combination (1 / 32 : ℝ) * s2sq

lemma F_hh : F hh = 1 / 32 + 5 * Real.pi / 96 := by
  have hs : 1 / 4 - hh ^ 2 = (ss / 2) ^ 2 := by
    unfold hh; linear_combination (-1 / 4 : ℝ) * cc_sq
  unfold F; rw [hs, Real.sqrt_sq (by linarith [ss_pos]), arcsin_hh]
  unfold hh
  linear_combination (1 / 8 : ℝ) * cc_mul_ss

lemma integral_sqrt {a b : ℝ} (hab : a ≤ b) (ha : -(1 / 2) < a) (hb : b < 1 / 2) :
    ∫ x in a..b, √(1 / 4 - x ^ 2) = F b - F a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_F (by linarith [hx.1]) (by linarith [hx.2])
  · exact (by fun_prop : Continuous fun x : ℝ => √(1 / 4 - x ^ 2)).intervalIntegrable _ _

lemma I1 : ∫ x in (0 : ℝ)..ss / 2, g x = 1 / 32 + Real.pi / 96 := by
  have h0 : (0 : ℝ) ≤ ss / 2 := by linarith [ss_pos]
  rw [intervalIntegral.integral_congr (g := fun x => √(1 / 4 - x ^ 2)), integral_sqrt h0
    (by norm_num) (by linarith [ss_hi]), F_x1, F_zero, sub_zero]
  intro x hx
  rw [Set.uIcc_of_le h0] at hx
  have := x1_lt_x2; have := x2_lt_hh
  exact g_eq_sqrt hx.1 (mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2])
    (by linarith [hx.2])) (by linarith [hx.2])

lemma I3 : ∫ x in √2 / 4..hh, g x = -1 / 32 + Real.pi / 48 := by
  have h0 : √2 / 4 ≤ hh := x2_lt_hh.le
  rw [intervalIntegral.integral_congr (g := fun x => √(1 / 4 - x ^ 2)), integral_sqrt h0
    (by linarith [s2_lo]) hh_lt, F_hh, F_x2]
  · ring
  intro x hx
  rw [Set.uIcc_of_le h0] at hx
  have := x1_lt_x2
  exact g_eq_sqrt (by linarith [hx.1, s2_lo]) (mul_nonneg (by linarith [hx.1])
    (by linarith [hx.1])) hx.2

lemma I2 : ∫ x in ss / 2..√2 / 4, g x = 3 / 32 := by
  have h0 : ss / 2 ≤ √2 / 4 := x1_lt_x2.le
  rw [intervalIntegral.integral_congr (g := fun x => (2 * hh - x) / √3)]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (2 * hh * x - x ^ 2 / 2) / √3)]
    · rw [← sub_div, div_eq_iff s3_pos.ne']
      unfold hh cc ss
      linear_combination (-3 * √3 ^ 2 / 128 + 3 * √3 / 64 + 9 / 128 : ℝ) * s2sq
        + (-3 / 64 : ℝ) * s3sq
    · intro x _
      have := (((hasDerivAt_id x).const_mul (2 * hh)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).div_const √3
      refine this.congr_deriv ?_
      push_cast; ring
    · exact (by fun_prop : Continuous fun x : ℝ => (2 * hh - x) / √3).intervalIntegrable _ _
  intro x hx
  rw [Set.uIcc_of_le h0] at hx
  have := x2_lt_hh
  exact g_eq_line (by linarith [hx.1, ss_pos]) (mul_nonpos_of_nonneg_of_nonpos
    (by linarith [hx.1]) (by linarith [hx.2])) (by linarith [hx.2])

lemma integral_g_half : ∫ x in (0 : ℝ)..hh, g x = (Real.pi + 3) / 32 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b => g_continuous.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (√2 / 4)) (hi _ hh),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (ss / 2)) (hi _ (√2 / 4)),
    I1, I2, I3]
  ring

lemma integral_g : ∫ x in -hh..hh, g x = (Real.pi + 3) / 16 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b => g_continuous.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-hh) 0) (hi 0 hh)]
  have : ∫ x in -hh..0, g x = ∫ x in (0 : ℝ)..hh, g x := by
    have h := intervalIntegral.integral_comp_neg (a := -hh) (b := 0) g
    simp only [neg_zero, neg_neg, g_neg] at h
    exact h
  rw [this, integral_g_half]
  ring

lemma g_nonneg {x : ℝ} (hx : |x| < hh) : 0 ≤ g x := by
  unfold g
  exact le_min (Real.sqrt_nonneg _) (div_nonneg (by linarith [hh_pos]) s3_pos.le)

/-- The coordinate map `ℝ² → ℝ × ℝ` preserves volume. -/
lemma coord_mp : MeasurePreserving (fun p : ℝ² => (p 0, p 1)) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma volume_T : volume T = ENNReal.ofReal ((Real.pi + 3) / 8) := by
  have hT : T = (fun p : ℝ² => (p 0, p 1)) ⁻¹'
      regionBetween (fun x => -g x) g (Set.Ioo (-hh) hh) := by
    ext p
    simp only [T, regionBetween, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, abs_lt]
  have hmeas : MeasurableSet (regionBetween (fun x => -g x) g (Set.Ioo (-hh) hh)) :=
    measurableSet_regionBetween g_continuous.measurable.neg g_continuous.measurable
      measurableSet_Ioo
  rw [hT, coord_mp.measure_preimage hmeas.nullMeasurableSet, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [hh_pos])]
    simp only [Pi.sub_apply, sub_neg_eq_add, ← two_mul]
    rw [intervalIntegral.integral_const_mul, integral_g]
    ring
  · exact (g_continuous.neg.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · exact (g_continuous.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  · intro x hx
    have := g_nonneg (abs_lt.2 hx)
    linarith

/-! ### A fundamental domain and the counting argument -/

/-- A rectangular fundamental domain of the lattice. -/
def Rect : Set ℝ² := {p | 0 ≤ p 0 ∧ p 0 < LL ∧ 0 ≤ p 1 ∧ p 1 < LL * √3 / 2}

lemma Rect_eq : Rect = (fun p : ℝ² => (p 0, p 1)) ⁻¹'
    (Set.Ico 0 LL ×ˢ Set.Ico 0 (LL * √3 / 2)) := by
  ext p; simp [Rect, and_assoc]

lemma volume_Rect : volume Rect = ENNReal.ofReal (LL * (LL * √3 / 2)) := by
  rw [Rect_eq, coord_mp.measure_preimage (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero,
    ENNReal.ofReal_mul LL_pos.le]

lemma exists_mem_Rect (x : ℝ²) : ∃ m n : ℤ, x - lat m n ∈ Rect := by
  have hH : 0 < LL * √3 / 2 := by have := LL_pos; positivity
  refine ⟨⌊(x 0 - LL / 2 * ⌊x 1 / (LL * √3 / 2)⌋) / LL⌋, ⌊x 1 / (LL * √3 / 2)⌋, ?_, ?_, ?_, ?_⟩ <;>
    simp only [PiLp.sub_apply, lat_zero, lat_one]
  · have := Int.floor_le ((x 0 - LL / 2 * ⌊x 1 / (LL * √3 / 2)⌋) / LL)
    rw [le_div_iff₀ LL_pos] at this; linarith
  · have := Int.lt_floor_add_one ((x 0 - LL / 2 * ⌊x 1 / (LL * √3 / 2)⌋) / LL)
    rw [div_lt_iff₀ LL_pos] at this; linarith
  · have := Int.floor_le (x 1 / (LL * √3 / 2))
    rw [le_div_iff₀ hH] at this; linarith
  · have := Int.lt_floor_add_one (x 1 / (LL * √3 / 2))
    rw [div_lt_iff₀ hH] at this; linarith

lemma norm_lt_of_mem_Rect {p : ℝ²} (hp : p ∈ Rect) : ‖p‖ < 2 * LL := by
  have hL := LL_pos
  rw [norm_eq2, Real.sqrt_lt' (by linarith)]
  obtain ⟨a, b, c, d⟩ := hp
  have h1 : p 0 ^ 2 < LL ^ 2 := by nlinarith
  have h2 : p 1 ^ 2 < (LL * √3 / 2) ^ 2 := by nlinarith
  have h3 : (LL * √3 / 2) ^ 2 = 3 / 4 * LL ^ 2 := by rw [mul_div_assoc, mul_pow, div_pow, s3sq]; ring
  nlinarith

/-- The density of the construction: `area T / area of a fundamental cell`. -/
noncomputable def dens : ℝ := (Real.pi + 3) / 8 / (LL * (LL * √3 / 2))

lemma cell_pos : 0 < LL * (LL * √3 / 2) := by have := LL_pos; positivity

lemma dens_pos : 0 < dens := by unfold dens; have := Real.pi_pos; have := cell_pos; positivity

lemma dens_lo : (0.229363 : ℝ) < dens := by
  unfold dens
  rw [lt_div_iff₀ cell_pos]
  have hL1 : LL < 1.965926194 := by have := cc_hi'; unfold LL; linarith
  have hL0 : 0 < LL := LL_pos
  have h3 := s3_hi
  have hs := s3_pos
  have e1 : LL * LL < 1.965926194 * 1.965926194 := mul_lt_mul'' hL1 hL1 hL0.le hL0.le
  have e2 : LL * LL * √3 < 1.965926194 * 1.965926194 * 1.732051 :=
    mul_lt_mul'' e1 h3 (by positivity) hs.le
  have hpi := Real.pi_gt_d6
  have : LL * (LL * √3 / 2) = LL * LL * √3 / 2 := by ring
  rw [this]
  nlinarith

lemma dens_lt_one : dens < 1 := by
  unfold dens
  rw [div_lt_one cell_pos]
  have hL1 : (1.9659 : ℝ) < LL := by have := cc_lo; unfold LL; linarith
  have h3 := s3_lo
  have e1 : (1.9659 : ℝ) * 1.9659 < LL * LL := mul_lt_mul'' hL1 hL1 (by norm_num) (by norm_num)
  have e2 : (1.9659 : ℝ) * 1.9659 * 1.73205 < LL * LL * √3 :=
    mul_lt_mul'' e1 h3 (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d2
  have : LL * (LL * √3 / 2) = LL * LL * √3 / 2 := by ring
  rw [this]
  linarith

lemma key_measure (R : ℝ) :
    ENNReal.ofReal dens * volume (Metric.ball (0 : ℝ²) (R - (1 / 2 + 2 * LL))) ≤
      volume (A ∩ Metric.ball 0 R) := by
  set I : Set (ℤ × ℤ) := {mn | ‖lat mn.1 mn.2‖ < R - 1 / 2} with hI
  set tr : ℤ × ℤ → Set ℝ² → Set ℝ² := fun mn S => (fun x => x + -lat mn.1 mn.2) ⁻¹' S with htr
  have hvol : ∀ mn S, volume (tr mn S) = volume S := fun mn S => measure_preimage_add_right _ _ _
  have hk : volume T = ENNReal.ofReal dens * volume Rect := by
    rw [volume_T, volume_Rect, ← ENNReal.ofReal_mul dens_pos.le, dens,
      div_mul_cancel₀ _ cell_pos.ne']
  have hcover : Metric.ball (0 : ℝ²) (R - (1 / 2 + 2 * LL)) ⊆ ⋃ mn ∈ I, tr mn Rect := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    obtain ⟨m, n, h⟩ := exists_mem_Rect x
    refine Set.mem_biUnion (x := (m, n)) ?_ ?_
    · show ‖lat m n‖ < R - 1 / 2
      have h1 := norm_lt_of_mem_Rect h
      have h2 := norm_sub_le x (x - lat m n)
      rw [sub_sub_cancel] at h2
      linarith
    · show x + -lat m n ∈ Rect
      rwa [← sub_eq_add_neg]
  have hinside : (⋃ mn ∈ I, tr mn T) ⊆ A ∩ Metric.ball 0 R := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨mn, hmn, hx⟩ := hx
    have hx' : x - lat mn.1 mn.2 ∈ T := by rw [sub_eq_add_neg]; exact hx
    refine ⟨⟨mn.1, mn.2, hx'⟩, ?_⟩
    rw [mem_ball_zero_iff]
    have h1 := norm_lt_of_mem_T hx'
    have h2 := norm_add_le (lat mn.1 mn.2) (x - lat mn.1 mn.2)
    rw [add_sub_cancel] at h2
    have h3 : ‖lat mn.1 mn.2‖ < R - 1 / 2 := hmn
    linarith
  have hdisj : I.PairwiseDisjoint (fun mn => tr mn T) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    have ha : x - lat a.1 a.2 ∈ T := by rw [sub_eq_add_neg]; exact hxa
    have hb : x - lat b.1 b.2 ∈ T := by rw [sub_eq_add_neg]; exact hxb
    rcases dist_cases ha hb with ⟨h1, h2, -⟩ | ⟨-, h⟩
    · exact hab (Prod.ext h1 h2)
    · rw [dist_self] at h; linarith
  calc ENNReal.ofReal dens * volume (Metric.ball (0 : ℝ²) (R - (1 / 2 + 2 * LL)))
      ≤ ENNReal.ofReal dens * ∑' mn : I, volume (tr mn Rect) := by
        gcongr
        exact (measure_mono hcover).trans (measure_biUnion_le _ I.to_countable _)
    _ = ∑' mn : I, volume (tr mn T) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext mn
        rw [hvol, hvol, hk]
    _ = volume (⋃ mn ∈ I, tr mn T) :=
        (measure_biUnion I.to_countable hdisj
          (fun mn _ => (measurable_add_const _) T_measurable)).symm
    _ ≤ volume (A ∩ Metric.ball 0 R) := measure_mono hinside

lemma volume_ball_toReal {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : ℝ²) r)).toReal = r ^ 2 * (volume (Metric.ball (0 : ℝ²) 1)).toReal := by
  rw [Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

lemma ballDensity_ge (R : ℝ) (hR : 1 / 2 + 2 * LL ≤ R) :
    dens * ((R - (1 / 2 + 2 * LL)) ^ 2 / R ^ 2) ≤ ballDensity A R := by
  have hL := LL_pos
  have hR0 : 0 < R := by linarith
  have hV : 0 < (volume (Metric.ball (0 : ℝ²) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : ℝ²) one_pos).ne' measure_ball_lt_top.ne
  unfold ballDensity
  rw [volume_ball_toReal hR0.le, le_div_iff₀ (by positivity)]
  have h := ENNReal.toReal_mono
    (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_ball_lt_top))
    (key_measure R)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal dens_pos.le,
    volume_ball_toReal (sub_nonneg.2 hR)] at h
  calc dens * ((R - (1 / 2 + 2 * LL)) ^ 2 / R ^ 2) *
        (R ^ 2 * (volume (Metric.ball (0 : ℝ²) 1)).toReal)
      = dens * ((R - (1 / 2 + 2 * LL)) ^ 2 * (volume (Metric.ball (0 : ℝ²) 1)).toReal) := by
        field_simp
    _ ≤ _ := h

end Croft

lemma ballDensity_nonneg (B : Set ℝ²) (R : ℝ) : 0 ≤ ballDensity B R :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma ballDensity_le_one (B : Set ℝ²) (R : ℝ) : ballDensity B R ≤ 1 :=
  div_le_one_of_le₀ (ENNReal.toReal_mono measure_ball_lt_top.ne
    (measure_mono Set.inter_subset_right)) ENNReal.toReal_nonneg

lemma upperDensity_le_one (B : Set ℝ²) : upperDensity B ≤ 1 :=
  limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    (isBoundedUnder_of ⟨0, fun R => ballDensity_nonneg B R⟩))
    (Eventually.of_forall (ballDensity_le_one B))

/-- Croft's construction has upper density at least `0.22936`. -/
lemma croft_bound : (0.22936 : ℝ) ≤ m₁ := by
  open Croft in
  have hev : ∀ᶠ R in atTop, (0.22936 : ℝ) ≤ ballDensity A R := by
    filter_upwards [eventually_ge_atTop (10 ^ 7 : ℝ)] with R hR
    have hL1 := cc_hi
    have hL0 := cc_lo
    have hc : 1 / 2 + 2 * LL < 5 := by unfold LL; linarith
    have hc' : 0 < 1 / 2 + 2 * LL := by unfold LL; linarith
    refine le_trans ?_ (ballDensity_ge R (by linarith))
    set c0 := 1 / 2 + 2 * LL
    have hR0 : 0 < R := by linarith
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hd := dens_lo
    have hd1 := dens_lt_one
    have hd0 := dens_pos
    have e1 : dens * (R ^ 2 - 2 * c0 * R) ≤ dens * (R - c0) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hd0.le
    have e2 : dens * c0 ≤ 5 := by nlinarith
    have e3 : 0.229363 * R ^ 2 ≤ dens * R ^ 2 := mul_le_mul_of_nonneg_right hd.le (sq_nonneg R)
    have e4 : 10 * R ≤ 0.000003 * R ^ 2 := by nlinarith
    have e5 : dens * (2 * c0 * R) ≤ 10 * R := by nlinarith
    nlinarith
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (ballDensity Croft.A) :=
    isBoundedUnder_of ⟨1, ballDensity_le_one Croft.A⟩
  have h1 : (0.22936 : ℝ) ≤ upperDensity Croft.A := le_limsup_of_frequently_le hev.frequently hbdd
  refine h1.trans (le_csSup ⟨1, ?_⟩ ⟨Croft.A, Croft.A_measurable.nullMeasurableSet,
    Croft.A_unitDistanceAvoiding, rfl⟩)
  rintro d ⟨B, -, -, rfl⟩
  exact upperDensity_le_one B

/--
A lower bound of $m_1\geq \pi/(8\sqrt{3})\approx 0.2267$ is given by taking the union of open
circular discs of radius $1/2$ at a regular hexagonal lattice suitably spaced apart
(see [ACMVZ23, Section 1]).
-/
theorem erdos_232.variants.hexagonal_lower_bound :
    Real.pi / (8 * Real.sqrt 3) ≤ m₁ := by
  refine le_trans ?_ croft_bound
  rw [div_le_iff₀ (by positivity)]
  have := Croft.s3_lo
  have := Real.pi_lt_d2
  nlinarith

/--
Croft [Cr67] gives a small improvement of $m_1\geq 0.22936$ (see [ACMVZ23, Section 1]).
-/
theorem erdos_232.variants.croft_lower_bound : 0.22936 ≤ m₁ :=
  croft_bound

end Erdos232
