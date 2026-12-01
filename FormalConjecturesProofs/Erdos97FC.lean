module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

/-- `ConvexIndep S` means that `S` consists of extremal points of its convex hull,
i.e., the point set encloses a convex shape.
Also known as a "convex-independent set". -/
def ConvexIndep (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

end EuclideanGeometry

open EuclideanGeometry
open Real

namespace Erdos97

/--
A set of points $A$ has n equidistant points at $p$
if there exist at least $n$ other points in $A$ that are equidistant from $p$.
-/
def HasNEquidistantPointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ n

/--
A set of points $A$ has n equidistant points on a set of points $B$
if for every point in $B$, there exist at least $n$ other points in $A$ that are equidistant from it.
-/
def HasNEquidistantPointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNEquidistantPointsAt n A p

/--
A set of points $A$ has n equidistant property
if for every point in $A$, there exist at least $n$ other points in $A$ that are equidistant from it.
-/
def HasNEquidistantProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNEquidistantPointsOn n A A

section ThreeEquidistantHelpers

/-- Common denominator `lcm(10927, 18529) = 28923769` for Danzer's 9-point construction. -/
private def D : ℤ := 28923769

/-- Embed an integer pair `(a, b)` as the point `((a / D) * √3, b / D)` in `ℝ²`. -/
private noncomputable def pt (c : ℤ × ℤ) : ℝ² :=
  !₂[((c.1 : ℝ) / (D : ℝ)) * √3, (c.2 : ℝ) / (D : ℝ)]

/-- Integer numerators for Danzer's 9 points `A₁, A₂, A₃, B₁, B₂, B₃, C₁, C₂, C₃` over `D`. -/
private def coords : Fin 9 → ℤ × ℤ :=
  ![ (-28923769, -28923769),
     ( 28923769, -28923769),
     (        0,  57847538),
     (-23799177, -70153441),
     ( 46976309,   -622045),
     (-23177132,  70775486),
     (-16785433, -69722065),
     ( 43253749,   9682883),
     (-26468316,  60039182) ]

/-- Numerator of `dist (pt c₁) (pt c₂) ^ 2` over `D ^ 2`. -/
private def dist2Z (c₁ c₂ : ℤ × ℤ) : ℤ :=
  3 * (c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2

/-- Common squared-distance numerator (over `D ^ 2`) for each of the 9 vertices. -/
private def rad2Z : Fin 9 → ℤ :=
  ![ 10039012957984332, 10039012957984332, 10039012957984332,
     19862123285317404, 19862123285317404, 19862123285317404,
     17119255892570076, 17119255892570076, 17119255892570076 ]

/-- Three equidistant witness indices for each vertex. -/
private def wits : Fin 9 → Fin 9 × Fin 9 × Fin 9 :=
  ![ (1, 2, 5), (0, 2, 3), (0, 1, 4),
     (4, 5, 7), (3, 5, 8), (3, 4, 6),
     (2, 7, 8), (0, 6, 8), (1, 6, 7) ]

/-- Separating linear functional coefficients `(u, w)` representing `v ↦ u * √3 * v 0 + w * v 1`. -/
private def seps : Fin 9 → ℤ × ℤ :=
  ![ (-1,  0), ( 1, -2), ( 1,  3),
     ( 0, -1), ( 1,  0), ( 0,  1),
     ( 1, -4), ( 1,  2), (-2,  1) ]

private lemma pt_injective : Function.Injective pt := by
  intro c₁ c₂ h
  have h0 : (pt c₁) 0 = (pt c₂) 0 := congrArg (fun v : ℝ² ↦ v 0) h
  have h1 : (pt c₁) 1 = (pt c₂) 1 := congrArg (fun v : ℝ² ↦ v 1) h
  simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hD : (D : ℝ) ≠ 0 := by norm_num [D]
  have hs3 : √3 ≠ 0 := by positivity
  have ha : (c₁.1 : ℝ) = (c₂.1 : ℝ) := (div_left_inj' hD).mp (mul_right_cancel₀ hs3 h0)
  have hb : (c₁.2 : ℝ) = (c₂.2 : ℝ) := (div_left_inj' hD).mp h1
  exact Prod.ext (Int.cast_injective ha) (Int.cast_injective hb)

private lemma dist_pt_sq (c₁ c₂ : ℤ × ℤ) :
    dist (pt c₁) (pt c₂) ^ 2 = ((dist2Z c₁ c₂ : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, pt, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, dist2Z]
  have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination ((c₁.1 : ℝ) - (c₂.1 : ℝ)) ^ 2 / (D : ℝ) ^ 2 * hsq

private lemma dist_pt_eq_sqrt (c₁ c₂ : ℤ × ℤ) (r2 : ℤ) (h : dist2Z c₁ c₂ = r2) :
    dist (pt c₁) (pt c₂) = √((r2 : ℝ) / (D : ℝ) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_pt_sq, h]

private noncomputable def evalLin (uw : ℤ × ℤ) : ℝ² →ₗ[ℝ] ℝ where
  toFun v := (uw.1 : ℝ) * √3 * v 0 + (uw.2 : ℝ) * v 1
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma evalLin_pt (uw c : ℤ × ℤ) :
    evalLin uw (pt c) = ((3 * uw.1 * c.1 + uw.2 * c.2 : ℤ) : ℝ) / (D : ℝ) := by
  simp only [evalLin, LinearMap.coe_mk, AddHom.coe_mk, pt,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination (uw.1 : ℝ) * (c.1 : ℝ) / (D : ℝ) * hsq

private lemma not_mem_convexHull_of_linear_sep {S : Set ℝ²} {p : ℝ²}
    (L : ℝ² →ₗ[ℝ] ℝ) (hL : ∀ q ∈ S, q ≠ p → L q < L p) :
    p ∉ convexHull ℝ (S \ {p}) := by
  intro hp
  have hsub : convexHull ℝ (S \ {p}) ⊆ {x : ℝ² | L x < L p} := by
    apply convexHull_min
    · rintro q ⟨hqS, hqp⟩
      exact hL q hqS hqp
    · exact convex_halfSpace_lt L.isLinear (L p)
  exact lt_irrefl (L p) (hsub hp)

private lemma coords_injective : Function.Injective coords := by
  decide

private lemma wits_spec : ∀ i : Fin 9,
    0 < rad2Z i ∧
    (wits i).1 ≠ (wits i).2.1 ∧
    (wits i).1 ≠ (wits i).2.2 ∧
    (wits i).2.1 ≠ (wits i).2.2 ∧
    dist2Z (coords i) (coords (wits i).1) = rad2Z i ∧
    dist2Z (coords i) (coords (wits i).2.1) = rad2Z i ∧
    dist2Z (coords i) (coords (wits i).2.2) = rad2Z i := by
  decide

private lemma seps_spec : ∀ i j : Fin 9, j ≠ i →
    3 * (seps i).1 * (coords j).1 + (seps i).2 * (coords j).2 <
    3 * (seps i).1 * (coords i).1 + (seps i).2 * (coords i).2 := by
  decide

end ThreeEquidistantHelpers

/--
Erdős originally conjectured this (in [Er46b]) with no 3 vertices equidistant,
but Danzer found a convex polygon on 9 points such that every vertex has three
vertices equidistant from it (but this distance depends on the vertex).
Danzer's construction is explained in [Er87b].

[Er46b] Erdős, P., _On sets of distances of $n$ points_. Amer. Math. Monthly (1946), 248-250.
[Er87b] Erdős, P., _Some combinatorial and metric problems in geometry_. Intuitive geometry (Siófok, 1985), 167-177.
-/
theorem erdos_97.variants.three_equidistant :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNEquidistantProperty 3 A := by
  let f : Fin 9 → ℝ² := fun i ↦ pt (coords i)
  have hf : Function.Injective f := pt_injective.comp coords_injective
  let A : Finset ℝ² := Finset.univ.image f
  refine ⟨A, Finset.univ_nonempty.image f, ?_, ?_⟩
  · -- ConvexIndep A
    intro a ha
    rw [Finset.mem_coe, Finset.mem_image] at ha
    obtain ⟨i, -, rfl⟩ := ha
    refine not_mem_convexHull_of_linear_sep (evalLin (seps i)) ?_
    intro q hq hne
    rw [Finset.mem_coe, Finset.mem_image] at hq
    obtain ⟨j, -, rfl⟩ := hq
    have hji : j ≠ i := fun h ↦ hne (congrArg f h)
    simp only [f, evalLin_pt]
    have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
    exact div_lt_div_of_pos_right (Int.cast_lt.mpr (seps_spec i j hji)) hD
  · -- HasNEquidistantProperty 3 A
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨i, -, rfl⟩ := hp
    obtain ⟨hrpos, h12, h13, h23, hd1, hd2, hd3⟩ := wits_spec i
    let r : ℝ := √((rad2Z i : ℝ) / (D : ℝ) ^ 2)
    refine ⟨r, ?_, ?_⟩
    · exact Real.sqrt_pos.mpr (div_pos (Int.cast_pos.mpr hrpos) (by norm_num [D]))
    · let T : Finset ℝ² := ({(wits i).1, (wits i).2.1, (wits i).2.2} : Finset (Fin 9)).image f
      have hTcard : T.card = 3 := by
        rw [Finset.card_image_of_injective _ hf]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23]
        · simp [h12, h13]
      have hTsub : T ⊆ A.filter (fun q ↦ dist (f i) q = r) := by
        intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨j, hj, rfl⟩ := hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact dist_pt_eq_sqrt _ _ _ hd1
        · exact dist_pt_eq_sqrt _ _ _ hd2
        · exact dist_pt_eq_sqrt _ _ _ hd3
      exact hTcard ▸ Finset.card_le_card hTsub

end Erdos97
