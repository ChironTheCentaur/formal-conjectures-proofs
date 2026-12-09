module

public import Mathlib

/-!
# Erdős–Ulam: the Solymosi–de Zeeuw line/circle theorem, reduced to a Faltings instance

Formal Conjectures target: `ErdosUlamProblem.erdos_ulam_problem.variants.solymosi_de_zeeuw`
(`FormalConjectures/Wikipedia/ErdosUlamProblem.lean` @ `5df6107b116f`). The upstream
definition `PairwiseRationalDistances` is copied verbatim below, and the hypotheses and
conclusion of the theorem are copied verbatim; the only change is one extra hypothesis.

## What is proved

`erdos_ulam_problem.variants.solymosi_de_zeeuw_of_faltingsThreeSquares` proves the upstream
statement under one named hypothesis:

* `FaltingsThreeSquares`: for rationals `a₁, a₂, a₃` and `c₁, c₂, c₃ > 0` with the pairs
  `(aᵢ, cᵢ)` pairwise distinct, only finitely many rationals `x` make all three numbers
  `(x - aᵢ)² + cᵢ` squares of rationals.

The curve `yᵢ² = (x - aᵢ)² + cᵢ` (`i = 1, 2, 3`) is a `(ℤ/2)³`-cover of the `x`-line branched
over the six distinct points `aᵢ ± √(-cᵢ)` (distinct because `cᵢ > 0` and the pairs differ), so
it is geometrically irreducible of genus `5` by Riemann–Hurwitz, and Faltings' theorem gives
finitely many rational points. This is exactly how Solymosi and de Zeeuw [SdZ10] use Faltings.
Faltings' theorem is not in Mathlib. (With `cᵢ < 0` allowed the statement can fail: three
real root pairs can share roots and the curve then splits into genus-1 components.)

Everything else is proved here, unconditionally:

* **Line case** (`line_case`). Put the line as `o + s • u` with `o ∈ S`, `‖u‖ = 1`. Points of
  `S` on it have rational `s` (their distance to `o` is `|s|`). For any `P` let
  `α = ⟪P - o, u⟫` and `κ = ‖P - o‖² - α²`, so `dist P (o + s • u)² = (s - α)² + κ`.
  Two line points of `S` force `α, κ ∈ ℚ` (`exists_rat_alpha_kappa`), and `κ > 0` off the line.
  In the plane at most two points share `(α, κ)` (`fiber_subset`), so infinitely many points
  off the line give three with distinct `(α, κ)`; then every line point of `S` gives a rational
  point of the curve above, and `FaltingsThreeSquares` bounds them.
* **Circle case** (`circle_case`), reduced to the line case by inversion of radius `1` at a point
  `O ∈ S` of the circle: `dist (ι x) (ι y) = dist x y / (dist x O * dist y O)` keeps distances
  rational, and the circle minus `O` goes to a line (`dist_eq_iff_inversion_mem_line`).

The route (rational coordinates along the line, three off-line points, Faltings; inversion for
the circle) follows the outline of [SdZ10]; all Lean here is our own.

## References

* [SdZ10] J. Solymosi, F. de Zeeuw, *On a question of Erdős and Ulam*, Discrete Comput. Geom. 43
  (2010), 393–401, arXiv:0806.3095.
* [Fal83] G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent.
  Math. 73 (1983), 349–366.
-/

@[expose] public section

set_option autoImplicit false

open EuclideanSpace
open scoped RealInnerProductSpace

namespace ErdosUlamProblem

/-- A set of points of the plane has **pairwise rational distances** if the distance between any
two of its points is a rational number. -/
def PairwiseRationalDistances (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q = (r : ℝ)

/-! ### The named hypothesis -/

/-- **Faltings for three shifted squares.** For rationals `a i` and `c i > 0` with the pairs
`(a i, c i)` pairwise distinct, only finitely many rationals `x` make every `(x - a i)² + c i`
a rational square. The curve is geometrically irreducible of genus `5`, so this follows from
Faltings' theorem [Fal83]; it is the input [SdZ10] takes from Faltings. -/
def FaltingsThreeSquares : Prop :=
  ∀ (a c : Fin 3 → ℚ), (∀ i, 0 < c i) → Function.Injective (fun i => (a i, c i)) →
    {x : ℚ | ∀ i, ∃ y : ℚ, y ^ 2 = (x - a i) ^ 2 + c i}.Finite

namespace SdZ

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ### Plane helpers -/

/-- Rotation by a quarter turn. -/
noncomputable def rot (u : E) : E := !₂[-u 1, u 0]

lemma inner_two (v w : E) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma normsq_two (v : E) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_two]; ring

lemma rot_apply0 (u : E) : rot u 0 = -u 1 := by simp [rot]

lemma rot_apply1 (u : E) : rot u 1 = u 0 := by simp [rot]

lemma ext_two {v w : E} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i <;> simpa

lemma inner_rot_self (u : E) : ⟪rot u, u⟫ = 0 := by
  rw [inner_two, rot_apply0, rot_apply1]; ring

lemma norm_rot (u : E) : ‖rot u‖ = ‖u‖ := by
  have h : ‖rot u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [normsq_two, normsq_two, rot_apply0, rot_apply1]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- In the plane, a vector orthogonal to `u ≠ 0` is a multiple of `rot u`. -/
lemma eq_smul_rot {u w : E} (hu : u ≠ 0) (h : ⟪w, u⟫ = 0) :
    w = (⟪w, rot u⟫ / ‖u‖ ^ 2) • rot u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := by positivity
  rw [inner_two] at h
  apply ext_two <;> simp only [PiLp.smul_apply, smul_eq_mul, inner_two, rot_apply0, rot_apply1] <;>
    rw [normsq_two] at hn ⊢ <;> field_simp
  · linear_combination (u 0) * h
  · linear_combination (u 1) * h

/-- The vectors orthogonal to `d ≠ 0` are exactly the multiples of the unit vector
`‖d‖⁻¹ • rot d`. -/
lemma inner_eq_zero_iff {d y : E} (hd : d ≠ 0) :
    ⟪y, d⟫ = 0 ↔ ∃ s : ℝ, y = s • (‖d‖⁻¹ • rot d) := by
  constructor
  · intro h
    have e := eq_smul_rot hd h
    refine ⟨⟪y, rot d⟫ / ‖d‖, ?_⟩
    conv_lhs => rw [e]
    rw [smul_smul]
    have : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
    congr 1; field_simp
  · rintro ⟨s, rfl⟩
    rw [real_inner_smul_left, real_inner_smul_left, inner_rot_self]; ring

lemma norm_unit_rot {d : E} (hd : d ≠ 0) : ‖‖d‖⁻¹ • rot d‖ = 1 := by
  rw [norm_smul, norm_rot, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]

/-! ### Coordinates along a unit line -/

section line

variable {o u : E}

/-- Squared distance from `P` to the point `o + s • u` of a unit-speed line. -/
lemma dist_sq_line (hu : ‖u‖ = 1) (P : E) (s : ℝ) :
    dist P (o + s • u) ^ 2 =
      (s - ⟪P - o, u⟫) ^ 2 + (‖P - o‖ ^ 2 - ⟪P - o, u⟫ ^ 2) := by
  rw [dist_eq_norm, show P - (o + s • u) = (P - o) - s • u by abel, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu]
  ring

lemma kappa_nonneg_eq (hu : ‖u‖ = 1) (P : E) :
    ‖P - o‖ ^ 2 - ⟪P - o, u⟫ ^ 2 = dist P (o + ⟪P - o, u⟫ • u) ^ 2 := by
  rw [dist_sq_line hu]; ring

lemma kappa_pos (hu : ‖u‖ = 1) {P : E} (hP : ¬ ∃ s : ℝ, P = o + s • u) :
    0 < ‖P - o‖ ^ 2 - ⟪P - o, u⟫ ^ 2 := by
  rw [kappa_nonneg_eq hu]
  have : P ≠ o + ⟪P - o, u⟫ • u := fun h => hP ⟨_, h⟩
  have := dist_pos.2 this
  positivity

lemma coord_of_mem {x : E} (hu : ‖u‖ = 1) (hx : ∃ s : ℝ, x = o + s • u) :
    x = o + ⟪x - o, u⟫ • u := by
  obtain ⟨s, rfl⟩ := hx
  have : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [show o + s • u - o = s • u by abel, real_inner_smul_left, this, mul_one]

/-- In the plane, at most two points `P` share the pair `(⟪P - o, u⟫, ‖P - o‖² - ⟪P - o, u⟫²)`. -/
lemma fiber_subset (hu : ‖u‖ = 1) (A K : ℝ) :
    (fun P : E => (⟪P - o, u⟫, ‖P - o‖ ^ 2 - ⟪P - o, u⟫ ^ 2)) ⁻¹' {(A, K)} ⊆
      {o + A • u + Real.sqrt K • rot u, o + A • u - Real.sqrt K • rot u} := by
  intro P hP
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hP
  obtain ⟨hA, hK⟩ := hP
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  set w := P - o - A • u with hw
  have hwu : ⟪w, u⟫ = 0 := by
    rw [hw, inner_sub_left, real_inner_smul_left, huu, hA]; ring
  have hrot := eq_smul_rot hu0 hwu
  rw [hu, one_pow, div_one] at hrot
  set k := ⟪w, rot u⟫
  have hnw : ‖w‖ ^ 2 = K := by
    rw [← hK, kappa_nonneg_eq hu P, hA, dist_eq_norm,
      show P - (o + A • u) = w by rw [hw]; abel]
  have hk : k ^ 2 = K := by
    rw [← hnw, hrot, norm_smul, mul_pow, norm_rot, hu, Real.norm_eq_abs, sq_abs]; ring
  have hK0 : 0 ≤ K := hk ▸ sq_nonneg k
  have hP : P = o + A • u + k • rot u := by
    rw [← hrot, hw]; abel
  have hk' : k ^ 2 = Real.sqrt K ^ 2 := by rw [Real.sq_sqrt hK0, hk]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk' with h | h
  · left; rw [hP, h]
  · right; rw [hP, h, neg_smul, ← sub_eq_add_neg]; exact Set.mem_singleton _

end line

/-! ### The line case -/

/-- Points of `S` on the line `o + s • u` (with `o ∈ S`) have rational coordinate `s`. -/
lemma exists_rat_coord {S : Set E} (hd : PairwiseRationalDistances S) {o u x : E}
    (hu : ‖u‖ = 1) (ho : o ∈ S) (hx : x ∈ S) (s : ℝ) (hxs : x = o + s • u) :
    ∃ q : ℚ, s = q := by
  obtain ⟨r, hr⟩ := hd x hx o ho
  rw [hxs, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs] at hr
  rcases abs_eq_abs.1 (hr.trans (abs_of_nonneg (hr ▸ abs_nonneg s)).symm) with h | h
  · exact ⟨r, h⟩
  · exact ⟨-r, by rw [h]; push_cast; ring⟩

/-- Two points of `S` on the line make `α` and `κ` rational for every `P ∈ S`. -/
lemma exists_rat_alpha_kappa {S : Set E} (hd : PairwiseRationalDistances S) {o u : E}
    (hu : ‖u‖ = 1) {q₁ q₂ : ℚ} (hq : q₁ ≠ q₂) (h₁ : o + (q₁ : ℝ) • u ∈ S)
    (h₂ : o + (q₂ : ℝ) • u ∈ S) {P : E} (hP : P ∈ S) :
    ∃ p : ℚ × ℚ, (⟪P - o, u⟫, ‖P - o‖ ^ 2 - ⟪P - o, u⟫ ^ 2) = ((p.1 : ℝ), (p.2 : ℝ)) := by
  obtain ⟨r₁, hr₁⟩ := hd P hP _ h₁
  obtain ⟨r₂, hr₂⟩ := hd P hP _ h₂
  have e₁ := dist_sq_line (o := o) hu P (q₁ : ℝ)
  have e₂ := dist_sq_line (o := o) hu P (q₂ : ℝ)
  rw [hr₁] at e₁
  rw [hr₂] at e₂
  set α := ⟪P - o, u⟫
  set κ := ‖P - o‖ ^ 2 - α ^ 2
  have hq' : ((q₁ : ℝ) - q₂) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hq)
  set a : ℚ := (q₁ ^ 2 - q₂ ^ 2 - r₁ ^ 2 + r₂ ^ 2) / (2 * (q₁ - q₂))
  have ha : α = a := by
    simp only [a]; push_cast
    rw [eq_div_iff (mul_ne_zero two_ne_zero hq')]
    linear_combination e₁ - e₂
  refine ⟨(a, r₁ ^ 2 - (q₁ - a) ^ 2), ?_⟩
  simp only [Prod.mk.injEq]
  refine ⟨ha, ?_⟩
  push_cast
  rw [← ha]; linear_combination -e₁

/-- **Line case**, unit-speed form with base point in `S`. -/
lemma line_case_core (hF : FaltingsThreeSquares) {S : Set E} (hd : PairwiseRationalDistances S)
    {o u : E} (hu : ‖u‖ = 1) (ho : o ∈ S)
    (hinf : {x ∈ S | ∃ s : ℝ, x = o + s • u}.Infinite) :
    {x ∈ S | ¬ ∃ s : ℝ, x = o + s • u}.Finite := by
  set L := {x ∈ S | ∃ s : ℝ, x = o + s • u}
  set O := {x ∈ S | ¬ ∃ s : ℝ, x = o + s • u}
  -- rational coordinates of the line points
  set Q : Set ℚ := {q | o + (q : ℝ) • u ∈ S}
  have hLQ : L ⊆ (fun q : ℚ => o + (q : ℝ) • u) '' Q := by
    rintro x ⟨hxS, s, hxs⟩
    obtain ⟨q, rfl⟩ := exists_rat_coord hd hu ho hxS s hxs
    exact ⟨q, by simpa [Q, ← hxs] using hxS, hxs.symm⟩
  have hQ : Q.Infinite := fun hQf => hinf ((hQf.image _).subset hLQ)
  obtain ⟨q₁, hq₁, q₂, hq₂, hq⟩ := hQ.nontrivial
  set g : E → ℝ × ℝ := fun P => (⟪P - o, u⟫, ‖P - o‖ ^ 2 - ⟪P - o, u⟫ ^ 2) with hg
  have hrat : ∀ P ∈ S, ∃ p : ℚ × ℚ, g P = ((p.1 : ℝ), (p.2 : ℝ)) := fun P hP =>
    exists_rat_alpha_kappa hd hu hq hq₁ hq₂ hP
  by_contra hO
  -- infinitely many values of `g` on `O`
  have hT : (g '' O).Infinite := by
    intro hfin
    refine hO ((hfin.preimage' fun y _ => ?_).subset (Set.subset_preimage_image g O))
    obtain ⟨A, K⟩ := y
    exact (Set.toFinite _).subset (fiber_subset hu A K)
  obtain ⟨y₁, hy₁⟩ := hT.nonempty
  obtain ⟨y₂, hy₂, hy₂₁⟩ := (hT.sdiff (Set.finite_singleton y₁)).nonempty
  obtain ⟨y₃, hy₃, hy₃₁₂⟩ := (hT.sdiff (Set.toFinite {y₁, y₂})).nonempty
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at hy₂₁ hy₃₁₂
  obtain ⟨P₁, ⟨hP₁S, hP₁⟩, rfl⟩ := hy₁
  obtain ⟨P₂, ⟨hP₂S, hP₂⟩, rfl⟩ := hy₂
  obtain ⟨P₃, ⟨hP₃S, hP₃⟩, rfl⟩ := hy₃
  obtain ⟨p₁, hp₁⟩ := hrat P₁ hP₁S
  obtain ⟨p₂, hp₂⟩ := hrat P₂ hP₂S
  obtain ⟨p₃, hp₃⟩ := hrat P₃ hP₃S
  have hne : ∀ {P P' : E} {p p' : ℚ × ℚ}, g P = ((p.1 : ℝ), (p.2 : ℝ)) →
      g P' = ((p'.1 : ℝ), (p'.2 : ℝ)) → g P ≠ g P' → p ≠ p' := by
    rintro P P' p p' h h' hPP' rfl; exact hPP' (h.trans h'.symm)
  have h12 := hne hp₂ hp₁ hy₂₁
  have h31 := hne hp₃ hp₁ hy₃₁₂.1
  have h32 := hne hp₃ hp₂ hy₃₁₂.2
  have hpos : ∀ {P : E} {p : ℚ × ℚ}, g P = ((p.1 : ℝ), (p.2 : ℝ)) →
      (¬ ∃ s : ℝ, P = o + s • u) → 0 < p.2 := by
    intro P p h hP
    have := kappa_pos hu hP
    have h2 := congrArg Prod.snd h
    simp only [hg] at h2
    rw [h2] at this; exact_mod_cast this
  let a : Fin 3 → ℚ := ![p₁.1, p₂.1, p₃.1]
  let c : Fin 3 → ℚ := ![p₁.2, p₂.2, p₃.2]
  have hc : ∀ i, 0 < c i := by
    intro i; fin_cases i
    exacts [hpos hp₁ hP₁, hpos hp₂ hP₂, hpos hp₃ hP₃]
  have hinj : Function.Injective (fun i => (a i, c i)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h31 | exact absurd hij.symm h31
      | exact absurd hij h32 | exact absurd hij.symm h32
  apply hF a c hc hinj |>.not_infinite
  refine hQ.mono fun q hq => ?_
  intro i
  have key : ∀ {P : E} {p : ℚ × ℚ}, P ∈ S → g P = ((p.1 : ℝ), (p.2 : ℝ)) →
      ∃ y : ℚ, y ^ 2 = (q - p.1) ^ 2 + p.2 := by
    intro P p hPS h
    obtain ⟨r, hr⟩ := hd P hPS _ hq
    have e := dist_sq_line (o := o) hu P (q : ℝ)
    simp only [hg, Prod.mk.injEq] at h
    rw [hr, h.2, h.1] at e
    exact ⟨r, by exact_mod_cast e⟩
  fin_cases i
  exacts [key hP₁S hp₁, key hP₂S hp₂, key hP₃S hp₃]

/-- **Line case**, unit-speed form with any base point. -/
lemma line_case_unit (hF : FaltingsThreeSquares) {S : Set E} (hd : PairwiseRationalDistances S)
    {o u : E} (hu : ‖u‖ = 1) (hinf : {x ∈ S | ∃ s : ℝ, x = o + s • u}.Infinite) :
    {x ∈ S | ¬ ∃ s : ℝ, x = o + s • u}.Finite := by
  obtain ⟨o', ho'S, s₀, ho'⟩ := hinf.nonempty
  have hiff : ∀ x : E, (∃ s : ℝ, x = o + s • u) ↔ ∃ s : ℝ, x = o' + s • u := by
    intro x; subst ho'
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨s - s₀, by rw [sub_smul]; abel⟩
    · rintro ⟨s, rfl⟩; exact ⟨s₀ + s, by rw [add_smul]; abel⟩
  simp only [hiff] at hinf ⊢
  exact line_case_core hF hd hu ho'S hinf

/-- **Line case** in the upstream parametrisation `a + t • (b - a)`. -/
theorem line_case (hF : FaltingsThreeSquares) (S : Set E) (hd : PairwiseRationalDistances S)
    (a b : E) (hab : a ≠ b) (hinf : {x ∈ S | ∃ t : ℝ, x = a + t • (b - a)}.Infinite) :
    {x ∈ S | ¬ ∃ t : ℝ, x = a + t • (b - a)}.Finite := by
  have hv : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hiff : ∀ x : E, (∃ t : ℝ, x = a + t • (b - a)) ↔
      ∃ s : ℝ, x = a + s • (‖b - a‖⁻¹ • (b - a)) := by
    intro x; constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t * ‖b - a‖, by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]⟩
    · rintro ⟨s, rfl⟩; exact ⟨s * ‖b - a‖⁻¹, by rw [smul_smul]⟩
  have hu : ‖‖b - a‖⁻¹ • (b - a)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  simp only [hiff] at hinf ⊢
  exact line_case_unit hF hd hu hinf

/-! ### The circle case, by inversion -/

/-- Inversion of radius `1` at `O` sends the circle through `O` with centre `c` (minus `O`) to a
line. -/
lemma dist_eq_iff_inversion_mem_line {O c x : E} (hO : dist O c ≠ 0) (hx : x ≠ O) :
    dist x c = dist O c ↔
      ∃ s : ℝ, EuclideanGeometry.inversion O 1 x =
        (O + (2 * ‖c - O‖ ^ 2)⁻¹ • (c - O)) + s • (‖c - O‖⁻¹ • rot (c - O)) := by
  set d := c - O with hd
  have hd0 : d ≠ 0 := by
    intro h; apply hO; rw [dist_eq_norm, ← neg_sub, norm_neg, ← hd, h, norm_zero]
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
  set w := x - O with hw
  have hw0 : w ≠ 0 := sub_ne_zero.2 hx
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have hinv : EuclideanGeometry.inversion O 1 x - O = (‖w‖ ^ 2)⁻¹ • w := by
    have := EuclideanGeometry.inversion_vsub_center O 1 x
    rw [vsub_eq_sub, vsub_eq_sub, dist_eq_norm, ← hw] at this
    rw [this, div_pow, one_pow, one_div]
  simp only [← sub_eq_iff_eq_add']
  rw [← inner_eq_zero_iff hd0]
  rw [show EuclideanGeometry.inversion O 1 x - (O + (2 * ‖d‖ ^ 2)⁻¹ • d) =
      (‖w‖ ^ 2)⁻¹ • w - (2 * ‖d‖ ^ 2)⁻¹ • d by rw [← hinv]; abel]
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have e1 : dist x c = ‖w - d‖ := by rw [dist_eq_norm, hw, hd]; congr 1; abel
  have e2 : dist O c = ‖d‖ := by rw [dist_eq_norm, ← neg_sub, norm_neg]
  rw [e1, e2]
  constructor
  · intro h
    have h2 : ‖w - d‖ ^ 2 = ‖d‖ ^ 2 := by rw [h]
    rw [norm_sub_sq_real] at h2
    field_simp
    linear_combination -h2
  · intro h
    field_simp at h
    have h2 : ‖w - d‖ ^ 2 = ‖d‖ ^ 2 := by rw [norm_sub_sq_real]; linear_combination -h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **Circle case**. -/
theorem circle_case (hF : FaltingsThreeSquares) (S : Set E) (hd : PairwiseRationalDistances S)
    (c : E) (ρ : ℝ) (hρ : 0 < ρ) (hinf : {x ∈ S | dist x c = ρ}.Infinite) :
    {x ∈ S | dist x c ≠ ρ}.Finite := by
  obtain ⟨O, hOS, hOc⟩ := hinf.nonempty
  set ι := EuclideanGeometry.inversion O (1 : ℝ)
  have hιι : ∀ x, ι (ι x) = x := EuclideanGeometry.inversion_inversion O one_ne_zero
  have hO0 : dist O c ≠ 0 := by rw [hOc]; exact hρ.ne'
  set o' := O + (2 * ‖c - O‖ ^ 2)⁻¹ • (c - O)
  set u := ‖c - O‖⁻¹ • rot (c - O)
  have hc0 : c - O ≠ 0 := by
    intro h; apply hO0; rw [dist_eq_norm, ← neg_sub, norm_neg, h, norm_zero]
  have hu : ‖u‖ = 1 := norm_unit_rot hc0
  set S' := ι '' (S \ {O})
  have hd' : PairwiseRationalDistances S' := by
    rintro _ ⟨x, ⟨hxS, hxO⟩, rfl⟩ _ ⟨y, ⟨hyS, hyO⟩, rfl⟩
    obtain ⟨rx, hrx⟩ := hd x hxS O hOS
    obtain ⟨ry, hry⟩ := hd y hyS O hOS
    obtain ⟨rxy, hrxy⟩ := hd x hxS y hyS
    refine ⟨1 / (rx * ry) * rxy, ?_⟩
    rw [EuclideanGeometry.dist_inversion_inversion hxO hyO, hrx, hry, hrxy]
    push_cast; ring
  have hmem : ∀ x, x ≠ O → (dist x c = ρ ↔ ∃ s : ℝ, ι x = o' + s • u) := by
    intro x hx; rw [← hOc]; exact dist_eq_iff_inversion_mem_line hO0 hx
  have hinf' : {y ∈ S' | ∃ s : ℝ, y = o' + s • u}.Infinite := by
    have hC : ({x ∈ S | dist x c = ρ} \ {O}).Infinite := hinf.sdiff (Set.finite_singleton O)
    refine (hC.image (EuclideanGeometry.inversion_injective O one_ne_zero).injOn).mono ?_
    rintro _ ⟨x, ⟨⟨hxS, hxc⟩, hxO⟩, rfl⟩
    exact ⟨⟨x, ⟨hxS, hxO⟩, rfl⟩, (hmem x hxO).1 hxc⟩
  have hfin := line_case_unit hF hd' hu hinf'
  refine (hfin.image ι).subset ?_
  rintro x ⟨hxS, hxc⟩
  have hxO : x ≠ O := by rintro rfl; exact hxc hOc
  refine ⟨ι x, ⟨⟨x, ⟨hxS, hxO⟩, rfl⟩, fun h => hxc ((hmem x hxO).2 h)⟩, hιι x⟩

end SdZ

/--
If a plane set with pairwise rational distances has infinitely many points on a line or
circle, all but finitely many of its points are contained in a line or circle.
This is the finite-exception corollary of [SdZ10, Theorem 2.2], here proved from the named
hypothesis `FaltingsThreeSquares` (Faltings' theorem for one genus-`5` curve).
-/
theorem erdos_ulam_problem.variants.solymosi_de_zeeuw_of_faltingsThreeSquares
    (hF : FaltingsThreeSquares)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hd : PairwiseRationalDistances S)
    (hstructure :
      (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
        {x ∈ S | ∃ t : ℝ, x = a + t • (b - a)}.Infinite) ∨
      (∃ (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ ∧
        {x ∈ S | dist x c = ρ}.Infinite)) :
    (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
        {x ∈ S | ¬ ∃ t : ℝ, x = a + t • (b - a)}.Finite) ∨
    (∃ (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ ∧
        {x ∈ S | dist x c ≠ ρ}.Finite) := by
  rcases hstructure with ⟨a, b, hab, hinf⟩ | ⟨c, ρ, hρ, hinf⟩
  · exact Or.inl ⟨a, b, hab, SdZ.line_case hF S hd a b hab hinf⟩
  · exact Or.inr ⟨c, ρ, hρ, SdZ.circle_case hF S hd c ρ hρ hinf⟩

end ErdosUlamProblem
