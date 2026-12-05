module

public import Mathlib
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Erdős Problem 1047: lemniscate components (FC-P9)

Proofs of `erdos_1047.variants.goodman`, `goodman_simple_roots`, `referee` and `pommerenke`,
and of the main statement `erdos_1047` as a corollary of `goodman_simple_roots`. The
definitions and statements are copied verbatim from
`google-deepmind/formal-conjectures@5df6107b116f`, `FormalConjectures/ErdosProblems/1047.lean`.

*References:*
- [erdosproblems.com/1047](https://www.erdosproblems.com/1047)
- [EHP58] Erdős, P. and Herzog, F. and Piranian, G., *Metric properties of polynomials*.
  J. Analyse Math. (1958), 125-148.
- [Go66] Goodman, A. W., *On the convexity of the level curves of a polynomial*.
  Proc. Amer. Math. Soc. (1966), 358-361.
- [Po61] Pommerenke, Ch., *On metric properties of complex polynomials*. Michigan Math. J.
  (1961), 97-115.

Method. Every connected component of `{|f| < c}` or `{|f| ≤ c}` contains a root of `f`
(minimum modulus principle; the closed case goes through quasi-components of the compact set).
So the components are the components of the roots, which bounds their number from above.
Explicit walls on which `|f| ≥ c` (lines, a circle, and the branch selector `w/(w^5)^{1/5}`)
separate the roots, which gives the count. Non-convexity is witnessed by two points of one
component whose midpoint is outside the set; no paths are needed, because every point on one
side of the walls lies in the component of the unique root there.

Prior Lean work on this problem: B. Alexeev and Aristotle (`plby/lean-proofs`, the main
question via `z^6 - z` at the closed level `0.582`) and K. Kita
(`KitaKen1/erdos-1047-max-nonconvex-components`, Apache-2.0), whose degree-four polynomial,
level and two witness points are reused in `SimpleRoots` below.
-/

set_option autoImplicit false

open Polynomial

namespace Erdos1047

/-- The sublevel set $\{ z: \lvert f(z)\rvert\leq c\}$ of a polynomial $f\in\mathbb{C}[x]$. -/
def sublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ ≤ c}

/-- The strict sublevel set $\{ z: \lvert f(z)\rvert< c\}$ of a polynomial $f\in\mathbb{C}[x]$. -/
def strictSublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ < c}

/-- The connected components of a set `s ⊆ ℂ`, viewed as subsets of `ℂ`. -/
def componentsIn (s : Set ℂ) : Set (Set ℂ) :=
  {t : Set ℂ | ∃ z ∈ s, t = connectedComponentIn s z}

namespace Lemniscate

/-! ### General lemmas: every component of a lemniscate set contains a root -/

theorem isBounded_sublevel (f : ℂ[X]) (hf : 0 < f.degree) (c : ℝ) :
    Bornology.IsBounded {z : ℂ | ‖f.eval z‖ ≤ c} := by
  have h : Filter.Tendsto (fun z : ℂ => ‖f.eval z‖) (Filter.cocompact ℂ) Filter.atTop :=
    f.tendsto_norm_atTop hf (z := id) (by simpa using tendsto_norm_cocompact_atTop)
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 (h.eventually_gt_atTop c)
  refine hK.isBounded.subset ?_
  intro z hz
  by_contra hzK
  have := hKs hzK
  simp only [Set.mem_ofPred_eq] at hz this
  linarith

theorem continuous_norm_eval (f : ℂ[X]) : Continuous fun z : ℂ => ‖f.eval z‖ :=
  (Polynomial.continuous f).norm

/-- Minimum modulus: every connected component of a strict lemniscate set contains a root. -/
theorem exists_root_mem_component_strict (f : ℂ[X]) (hf : 0 < f.degree) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : z ∈ strictSublevelSet f c) :
    ∃ r ∈ connectedComponentIn (strictSublevelSet f c) z, f.eval r = 0 := by
  set S := strictSublevelSet f c with hSdef
  set U := connectedComponentIn S z with hUdef
  have hSopen : IsOpen S := isOpen_lt (continuous_norm_eval f) continuous_const
  have hUopen : IsOpen U := hSopen.connectedComponentIn
  have hUS : U ⊆ S := connectedComponentIn_subset _ _
  have hzU : z ∈ U := mem_connectedComponentIn hz
  by_contra hno
  push Not at hno
  have hUb : Bornology.IsBounded U :=
    (isBounded_sublevel f hf c).subset fun w hw => show ‖f.eval w‖ ≤ c from le_of_lt (hUS hw)
  have hfr : ∀ w ∈ frontier U, c ≤ ‖f.eval w‖ := by
    intro w hw
    by_contra hlt
    push Not at hlt
    have hwS : w ∈ S := hlt
    have hwcl : w ∈ closure U := frontier_subset_closure hw
    obtain ⟨v, hvW, hvU⟩ := mem_closure_iff.1 hwcl _ hSopen.connectedComponentIn
      (mem_connectedComponentIn hwS)
    have h1 : connectedComponentIn S w = connectedComponentIn S v := connectedComponentIn_eq hvW
    have h2 : connectedComponentIn S z = connectedComponentIn S v := connectedComponentIn_eq hvU
    have hwU : w ∈ U := by
      rw [hUdef, h2, ← h1]
      exact mem_connectedComponentIn hwS
    rw [hUopen.frontier_eq] at hw
    exact hw.2 hwU
  have hne : ∀ w ∈ closure U, f.eval w ≠ 0 := by
    intro w hw
    rw [closure_eq_self_union_frontier] at hw
    rcases hw with hw | hw
    · exact hno w hw
    · intro h0
      have := hfr w hw
      rw [h0, norm_zero] at this
      linarith
  have hd : DiffContOnCl ℂ (fun w => (f.eval w)⁻¹) U := by
    refine ⟨fun w hw => ?_, ?_⟩
    · exact ((Polynomial.differentiable f w).inv (hne w (subset_closure hw))).differentiableWithinAt
    · exact (Polynomial.continuous f).continuousOn.inv₀ hne
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hUb hd (C := c⁻¹)
    (fun w hw => by
      rw [norm_inv]
      exact inv_anti₀ hc (hfr w hw)) (subset_closure hzU)
  rw [norm_inv] at hmax
  have hpos : 0 < ‖f.eval z‖ := norm_pos_iff.2 (hno z hzU)
  have : c ≤ ‖f.eval z‖ := (inv_le_inv₀ hpos hc).1 hmax
  have hz' : ‖f.eval z‖ < c := hz
  linarith

/-- Minimum modulus: every connected component of a closed lemniscate set contains a root. -/
theorem exists_root_mem_component_closed (f : ℂ[X]) (hf : 0 < f.degree) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : z ∈ sublevelSet f c) :
    ∃ r ∈ connectedComponentIn (sublevelSet f c) z, f.eval r = 0 := by
  classical
  set S := sublevelSet f c with hSdef
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hSclosed : IsClosed S := isClosed_le (continuous_norm_eval f) continuous_const
  have hSb : Bornology.IsBounded S := isBounded_sublevel f hf c
  have hScpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSb
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScpt
  by_contra hno
  push Not at hno
  set z' : S := ⟨z, hz⟩
  -- a clopen piece of `S` containing `z` and no root
  have hA : ∀ r : ℂ, ∃ A : Set S, IsClopen A ∧ z' ∈ A ∧
      (f.eval r = 0 → ∀ w ∈ A, (w : ℂ) ≠ r) := by
    intro r
    by_cases hr : f.eval r = 0 ∧ r ∈ S
    · have hrK : (⟨r, hr.2⟩ : S) ∉ connectedComponent z' := by
        intro hmem
        have : r ∈ connectedComponentIn S z := by
          rw [connectedComponentIn_eq_image hz]
          exact ⟨_, hmem, rfl⟩
        exact hno r this hr.1
      rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter] at hrK
      push Not at hrK
      obtain ⟨⟨A, hAc, hzA⟩, hrA⟩ := hrK
      refine ⟨A, hAc, hzA, fun _ w hw hwr => hrA ?_⟩
      have : w = ⟨r, hr.2⟩ := Subtype.ext hwr
      rw [← this]
      exact hw
    · refine ⟨Set.univ, isClopen_univ, trivial, fun h0 w _ hwr => hr ⟨h0, ?_⟩⟩
      rw [← hwr]
      exact w.2
  choose A hAclopen hzA hAroot using hA
  set B : Set S := ⋂ r ∈ f.roots.toFinset, A r with hBdef
  have hBclopen : IsClopen B := isClopen_biInter_finset fun r _ => hAclopen r
  have hzB : z' ∈ B := Set.mem_iInter₂.2 fun r _ => hzA r
  have hBroot : ∀ w ∈ B, f.eval (w : ℂ) ≠ 0 := by
    intro w hw h0
    have hmem : (w : ℂ) ∈ f.roots.toFinset := by
      simp [Multiset.mem_toFinset, Polynomial.mem_roots hf0, h0]
    exact hAroot _ h0 w (Set.mem_iInter₂.1 hw _ hmem) rfl
  set A' : Set ℂ := (↑) '' B
  set C' : Set ℂ := (↑) '' Bᶜ
  have hA'cpt : IsCompact A' := hBclopen.isClosed.isCompact.image continuous_subtype_val
  have hC'cpt : IsCompact C' := hBclopen.compl.isClosed.isCompact.image continuous_subtype_val
  have hzA' : z ∈ A' := ⟨z', hzB, rfl⟩
  set O : Set ℂ := (C' ∪ {w | f.eval w = 0})ᶜ
  have hOopen : IsOpen O :=
    (hC'cpt.isClosed.union (isClosed_eq (Polynomial.continuous f) continuous_const)).isOpen_compl
  have hA'O : A' ⊆ O := by
    rintro _ ⟨w, hwB, rfl⟩ hw
    rcases hw with ⟨v, hvB, hvw⟩ | hw
    · have : v = w := Subtype.ext hvw
      exact hvB (this ▸ hwB)
    · exact hBroot w hwB hw
  obtain ⟨δ, hδ, hδO⟩ := hA'cpt.exists_cthickening_subset_open hOopen hA'O
  set T := Metric.thickening δ A'
  have hTopen : IsOpen T := Metric.isOpen_thickening
  have hTb : Bornology.IsBounded T := hA'cpt.isBounded.thickening
  have hA'T : A' ⊆ T := Metric.self_subset_thickening hδ A'
  have hclT : closure T ⊆ O := (Metric.closure_thickening_subset_cthickening δ A').trans hδO
  have hfrS : ∀ w ∈ frontier T, c < ‖f.eval w‖ := by
    intro w hw
    rw [hTopen.frontier_eq] at hw
    have hwO := hclT hw.1
    by_contra hle
    push Not at hle
    have hwS : w ∈ S := hle
    by_cases hwB : (⟨w, hwS⟩ : S) ∈ B
    · exact hw.2 (hA'T ⟨_, hwB, rfl⟩)
    · exact hwO (Or.inl ⟨_, hwB, rfl⟩)
  have hfrcpt : IsCompact (frontier T) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hTb.closure.subset frontier_subset_closure)
  obtain ⟨c', hcc', hc'⟩ : ∃ c' : ℝ, c < c' ∧ ∀ w ∈ frontier T, c' ≤ ‖f.eval w‖ := by
    by_cases hne : (frontier T).Nonempty
    · obtain ⟨w0, hw0, hmin⟩ :=
        hfrcpt.exists_isMinOn hne (continuous_norm_eval f).continuousOn
      exact ⟨‖f.eval w0‖, hfrS w0 hw0, fun w hw => hmin hw⟩
    · refine ⟨c + 1, by linarith, fun w hw => absurd ⟨w, hw⟩ hne⟩
  have hc'pos : 0 < c' := by linarith
  have hne : ∀ w ∈ closure T, f.eval w ≠ 0 := fun w hw h0 => hclT hw (Or.inr h0)
  have hd : DiffContOnCl ℂ (fun w => (f.eval w)⁻¹) T := by
    refine ⟨fun w hw => ?_, ?_⟩
    · exact ((Polynomial.differentiable f w).inv (hne w (subset_closure hw))).differentiableWithinAt
    · exact (Polynomial.continuous f).continuousOn.inv₀ hne
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hTb hd (C := c'⁻¹)
    (fun w hw => by
      rw [norm_inv]
      exact inv_anti₀ hc'pos (hc' w hw)) (subset_closure (hA'T hzA'))
  rw [norm_inv] at hmax
  have hpos : 0 < ‖f.eval z‖ := norm_pos_iff.2 (hne z (subset_closure (hA'T hzA')))
  have : c' ≤ ‖f.eval z‖ := (inv_le_inv₀ hpos hc'pos).1 hmax
  have hz' : ‖f.eval z‖ ≤ c := hz
  linarith

theorem mem_rootSet_iff {f : ℂ[X]} (hf : f ≠ 0) {r : ℂ} : r ∈ f.rootSet ℂ ↔ f.eval r = 0 := by
  rw [mem_rootSet_of_ne hf]
  simp

/-- If every component contains a root and every root lies in `S`, the components of `S`
are exactly the components of the roots. -/
theorem componentsIn_eq_image {S : Set ℂ} (f : ℂ[X]) (hf : f ≠ 0)
    (hroot : ∀ z ∈ S, ∃ r ∈ connectedComponentIn S z, f.eval r = 0)
    (hrootS : ∀ r, f.eval r = 0 → r ∈ S) :
    componentsIn S = (fun r => connectedComponentIn S r) '' f.rootSet ℂ := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, hr0⟩ := hroot z hz
    exact ⟨r, (mem_rootSet_iff hf).2 hr0, (connectedComponentIn_eq hr).symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hrootS r ((mem_rootSet_iff hf).1 hr), rfl⟩

theorem component_subset_of_cover {S U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hS : S ⊆ U ∪ V) {z : ℂ} (hz : z ∈ U) :
    connectedComponentIn S z ⊆ U := by
  by_cases hzS : z ∈ S
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
      ((connectedComponentIn_subset S z).trans hS) ⟨z, mem_connectedComponentIn hzS, hz⟩
  · rw [connectedComponentIn_eq_empty hzS]
    exact Set.empty_subset _

theorem not_convex_of_midpoint {t S : Set ℂ} (htS : t ⊆ S) {a b : ℂ} (ha : a ∈ t) (hb : b ∈ t)
    (hm : (a + b) / 2 ∉ S) : ¬ Convex ℝ t := by
  intro hconv
  have h := hconv ha hb (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  apply hm
  apply htS
  convert h using 1
  simp only [Complex.real_smul]
  push_cast
  ring

end Lemniscate

/-! ### Goodman's example `(z^2+1)(z-2)^2` at the critical level `5^{3/2}/4` -/

namespace Goodman

noncomputable abbrev gf : ℂ[X] := (X ^ 2 + 1) * (X - C 2) ^ 2

noncomputable abbrev gc : ℝ := (5 : ℝ) ^ ((3 : ℝ) / 2) / 4

abbrev S : Set ℂ := strictSublevelSet gf gc

/-- `|gf(x+iy)|^2`. -/
def G (x y : ℝ) : ℝ := ((x - 2) ^ 2 + y ^ 2) ^ 2 * (x ^ 2 + (y - 1) ^ 2) * (x ^ 2 + (y + 1) ^ 2)

theorem gc_pos : 0 < gc := by positivity

theorem gc_sq : gc ^ 2 = 125 / 16 := by
  have h : ((5 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 125 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [div_pow, h]
  norm_num

theorem eval_gf (z : ℂ) : gf.eval z = (z ^ 2 + 1) * (z - 2) ^ 2 := by
  simp [gf]

theorem normSq_eval (z : ℂ) : Complex.normSq (gf.eval z) = G z.re z.im := by
  rw [eval_gf]
  simp only [map_mul, map_pow, Complex.normSq_apply]
  simp [G, pow_two]
  ring

theorem mem_iff (z : ℂ) : z ∈ S ↔ G z.re z.im < 125 / 16 := by
  show ‖gf.eval z‖ < gc ↔ _
  rw [← normSq_eval, ← Complex.sq_norm, ← gc_sq]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) gc_pos.le two_ne_zero).symm

theorem not_mem_of_re_eq (z : ℂ) (h : z.re = 1 / 2) : z ∉ S := by
  rw [mem_iff, h, not_lt]
  have e : G (1 / 2) z.im - 125 / 16 =
      ((2 * z.im - 1) * (2 * z.im + 1)) ^ 2 * (16 * z.im ^ 4 + 56 * z.im ^ 2 + 25) / 256 := by
    simp only [G]; ring
  have : 0 ≤ ((2 * z.im - 1) * (2 * z.im + 1)) ^ 2 *
      (16 * z.im ^ 4 + 56 * z.im ^ 2 + 25) / 256 := by
    positivity
  linarith

theorem not_mem_of_im_eq (z : ℂ) (h1 : z.re < 1 / 2) (h2 : z.im = 0) : z ∉ S := by
  rw [mem_iff, h2, not_lt]
  set x := z.re
  have hg : 45 / 16 ≤ (x ^ 2 + 1) * (x - 2) ^ 2 := by
    have e : (x ^ 2 + 1) * (x - 2) ^ 2 - 45 / 16 =
        (2 * x - 1) * (8 * x ^ 3 - 28 * x ^ 2 + 26 * x - 19) / 16 := by ring
    have hcub : 8 * x ^ 3 - 28 * x ^ 2 + 26 * x - 19 < 0 := by
      nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg x, mul_nonneg (sq_nonneg (x - 1/2))
        (show 0 ≤ 1 / 2 - x by linarith)]
    have : 0 ≤ (2 * x - 1) * (8 * x ^ 3 - 28 * x ^ 2 + 26 * x - 19) / 16 := by
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hcub.le
    linarith
  have e : G x 0 = ((x ^ 2 + 1) * (x - 2) ^ 2) ^ 2 := by simp only [G]; ring
  rw [e]
  nlinarith

def U1 : Set ℂ := {z | 1 / 2 < z.re}
def U2 : Set ℂ := {z | z.re < 1 / 2 ∧ 0 < z.im}
def U3 : Set ℂ := {z | z.re < 1 / 2 ∧ z.im < 0}

theorem isOpen_U1 : IsOpen U1 := isOpen_lt continuous_const Complex.continuous_re
theorem isOpen_U2 : IsOpen U2 :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
theorem isOpen_U3 : IsOpen U3 :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem cover (z : ℂ) (hz : z ∈ S) : z ∈ U1 ∨ z ∈ U2 ∨ z ∈ U3 := by
  rcases lt_trichotomy z.re (1 / 2) with h | h | h
  · rcases lt_trichotomy z.im 0 with h' | h' | h'
    · exact Or.inr (Or.inr ⟨h, h'⟩)
    · exact absurd hz (not_mem_of_im_eq z h h')
    · exact Or.inr (Or.inl ⟨h, h'⟩)
  · exact absurd hz (not_mem_of_re_eq z h)
  · exact Or.inl h

theorem comp1 : connectedComponentIn S 2 ⊆ U1 := by
  refine Lemniscate.component_subset_of_cover isOpen_U1 (isOpen_U2.union isOpen_U3) ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro z h1 (h2 | h3)
    · exact absurd h1 (by simp only [U1, Set.mem_ofPred_eq]; linarith [h2.1])
    · exact absurd h1 (by simp only [U1, Set.mem_ofPred_eq]; linarith [h3.1])
  · intro z hz
    rcases cover z hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · show (1 : ℝ) / 2 < (2 : ℂ).re
    norm_num

theorem comp2 : connectedComponentIn S Complex.I ⊆ U2 := by
  refine Lemniscate.component_subset_of_cover isOpen_U2 (isOpen_U1.union isOpen_U3) ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro z h2 (h1 | h3)
    · exact absurd h1 (by simp only [U1, Set.mem_ofPred_eq]; linarith [h2.1])
    · linarith [h2.2, h3.2]
  · intro z hz
    rcases cover z hz with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact ⟨by norm_num, by norm_num⟩

theorem comp3 : connectedComponentIn S (-Complex.I) ⊆ U3 := by
  refine Lemniscate.component_subset_of_cover isOpen_U3 (isOpen_U1.union isOpen_U2) ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro z h3 (h1 | h2)
    · exact absurd h1 (by simp only [U1, Set.mem_ofPred_eq]; linarith [h3.1])
    · linarith [h2.2, h3.2]
  · intro z hz
    rcases cover z hz with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · exact ⟨by norm_num, by norm_num⟩

theorem eval_eq_zero_iff (z : ℂ) : gf.eval z = 0 ↔ z = Complex.I ∨ z = -Complex.I ∨ z = 2 := by
  rw [eval_gf]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · have h' : (z - Complex.I) * (z + Complex.I) = 0 := by
        linear_combination h - Complex.I_sq
      rcases mul_eq_zero.1 h' with h' | h'
      · exact Or.inl (sub_eq_zero.1 h')
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h'))
    · exact Or.inr (Or.inr (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)))
  · rintro (rfl | rfl | rfl)
    · simp
    · simp
    · simp

theorem natDegree_gf : gf.natDegree = 4 := by
  simp only [gf]
  compute_degree!

theorem degree_pos : 0 < gf.degree :=
  natDegree_pos_iff_degree_pos.1 (by rw [natDegree_gf]; norm_num)

theorem root_mem (r : ℂ) (hr : gf.eval r = 0) : r ∈ S := by
  show ‖gf.eval r‖ < gc
  rw [hr, norm_zero]
  exact gc_pos

theorem component_eq (z : ℂ) (hz : z ∈ S) :
    connectedComponentIn S z = connectedComponentIn S 2 ∨
      connectedComponentIn S z = connectedComponentIn S Complex.I ∨
      connectedComponentIn S z = connectedComponentIn S (-Complex.I) := by
  obtain ⟨r, hr, hr0⟩ := Lemniscate.exists_root_mem_component_strict gf degree_pos gc_pos hz
  rw [connectedComponentIn_eq hr]
  rcases (eval_eq_zero_iff r).1 hr0 with rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

theorem mem_comp1 (z : ℂ) (hz : z ∈ S) (hz1 : z ∈ U1) : z ∈ connectedComponentIn S 2 := by
  rcases component_eq z hz with h | h | h
  · rw [← h]; exact mem_connectedComponentIn hz
  · have := comp2 (h ▸ mem_connectedComponentIn hz)
    exact absurd hz1 (by simp only [U1, Set.mem_ofPred_eq]; linarith [this.1])
  · have := comp3 (h ▸ mem_connectedComponentIn hz)
    exact absurd hz1 (by simp only [U1, Set.mem_ofPred_eq]; linarith [this.1])

theorem components_eq : componentsIn S =
    {connectedComponentIn S 2, connectedComponentIn S Complex.I,
      connectedComponentIn S (-Complex.I)} := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases component_eq z hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, root_mem 2 ((eval_eq_zero_iff 2).2 (Or.inr (Or.inr rfl))), rfl⟩
    · exact ⟨_, root_mem _ ((eval_eq_zero_iff _).2 (Or.inl rfl)), rfl⟩
    · exact ⟨_, root_mem _ ((eval_eq_zero_iff _).2 (Or.inr (Or.inl rfl))), rfl⟩

theorem components_ncard : (componentsIn S).ncard = 3 := by
  have hI : Complex.I ∈ connectedComponentIn S Complex.I :=
    mem_connectedComponentIn (root_mem _ ((eval_eq_zero_iff _).2 (Or.inl rfl)))
  have hmI : -Complex.I ∈ connectedComponentIn S (-Complex.I) :=
    mem_connectedComponentIn (root_mem _ ((eval_eq_zero_iff _).2 (Or.inr (Or.inl rfl))))
  have h12 : connectedComponentIn S 2 ≠ connectedComponentIn S Complex.I := by
    intro h
    have := comp1 (h ▸ hI)
    simp [U1] at this
    norm_num at this
  have h13 : connectedComponentIn S 2 ≠ connectedComponentIn S (-Complex.I) := by
    intro h
    have := comp1 (h ▸ hmI)
    simp [U1] at this
    norm_num at this
  have h23 : connectedComponentIn S Complex.I ≠ connectedComponentIn S (-Complex.I) := by
    intro h
    have := comp2 (h ▸ hmI)
    simp [U2] at this
    norm_num at this
  rw [components_eq, Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]

noncomputable def pa : ℂ := ⟨13 / 25, -1 / 2⟩
noncomputable def pb : ℂ := ⟨259 / 200, -349 / 500⟩

theorem not_convex : ¬ Convex ℝ (connectedComponentIn S 2) := by
  have ha : pa ∈ S := by rw [mem_iff]; simp only [pa, G]; norm_num
  have hb : pb ∈ S := by rw [mem_iff]; simp only [pb, G]; norm_num
  refine Lemniscate.not_convex_of_midpoint (connectedComponentIn_subset _ _)
    (mem_comp1 pa ha (by simp only [U1, pa, Set.mem_ofPred_eq]; norm_num))
    (mem_comp1 pb hb (by simp only [U1, pb, Set.mem_ofPred_eq]; norm_num)) ?_
  rw [mem_iff]
  have hre : ((pa + pb) / 2).re = (13 / 25 + 259 / 200) / 2 := by simp [pa, pb]
  have him : ((pa + pb) / 2).im = (-1 / 2 + -349 / 500) / 2 := by simp [pa, pb]
  rw [hre, him]
  simp only [G]
  norm_num

end Goodman

/-! ### The referee's example `z(z^5-1)` at the critical level `5 \cdot 6^{-6/5}` -/

namespace Referee

noncomputable abbrev rf : ℂ[X] := X * (X ^ 5 - 1)

noncomputable abbrev rc : ℝ := 5 * (6 : ℝ) ^ (-(6 : ℝ) / 5)

abbrev S : Set ℂ := strictSublevelSet rf rc

/-- The radius `6^{-1/5}` of the circle through the five saddle points. -/
noncomputable def ρ : ℝ := (6 : ℝ) ^ (-(1 : ℝ) / 5)

/-- `|rf(x+iy)|^2`. -/
def R (x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) * ((x ^ 2 + y ^ 2) ^ 5 - 2 * (x ^ 5 - 10 * x ^ 3 * y ^ 2 + 5 * x * y ^ 4) + 1)

theorem ρ_pos : 0 < ρ := by unfold ρ; positivity

theorem ρ_pow_five : ρ ^ 5 = 1 / 6 := by
  unfold ρ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

theorem rc_eq : rc = 5 / 6 * ρ := by
  have h : (-(6 : ℝ) / 5) = -(1 : ℝ) / 5 + (-1) := by norm_num
  simp only [rc, ρ]
  rw [h, Real.rpow_add (by norm_num), Real.rpow_neg_one]
  ring

theorem rc_pos : 0 < rc := by positivity

theorem ρ_lt_one : ρ < 1 := by
  have h := ρ_pow_five
  by_contra h1
  push Not at h1
  have : 1 ≤ ρ ^ 5 := one_le_pow₀ h1
  linarith

theorem rc_lt_ρ : rc < ρ := by rw [rc_eq]; linarith [ρ_pos]

theorem rc_pow_ten : rc ^ 10 = 5 ^ 10 / 6 ^ 12 := by
  rw [rc_eq, mul_pow]
  have : ρ ^ 10 = (ρ ^ 5) ^ 2 := by ring
  rw [this, ρ_pow_five]
  norm_num

theorem eval_rf (z : ℂ) : rf.eval z = z * (z ^ 5 - 1) := by simp [rf]

theorem normSq_eval (z : ℂ) : Complex.normSq (rf.eval z) = R z.re z.im := by
  rw [eval_rf, map_mul, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, pow_succ, pow_zero,
    one_mul, Complex.mul_re, Complex.mul_im]
  unfold R
  ring

theorem mem_iff (z : ℂ) : z ∈ S ↔ R z.re z.im ^ 5 < 5 ^ 10 / 6 ^ 12 := by
  show ‖rf.eval z‖ < rc ↔ _
  rw [← normSq_eval, ← Complex.sq_norm, ← rc_pow_ten, ← pow_mul]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) rc_pos.le (by norm_num)).symm

theorem norm_lt_ρ_iff (z : ℂ) : ‖z‖ < ρ ↔ (z.re ^ 2 + z.im ^ 2) ^ 5 < 1 / 36 := by
  have h36 : (1 : ℝ) / 36 = ρ ^ 10 := by
    have : ρ ^ 10 = (ρ ^ 5) ^ 2 := by ring
    rw [this, ρ_pow_five]; norm_num
  have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn, h36, ← pow_mul]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) ρ_pos.le (by norm_num)).symm

theorem not_mem_of_norm_eq (z : ℂ) (h : ‖z‖ = ρ) : z ∉ S := by
  intro hz
  have hz' : ‖rf.eval z‖ < rc := hz
  rw [eval_rf, norm_mul] at hz'
  have h1 : 1 - ‖z‖ ^ 5 ≤ ‖z ^ 5 - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z ^ 5)
    rw [norm_one, norm_pow, norm_sub_rev] at this
    exact this
  rw [h, ρ_pow_five] at h1
  rw [h, rc_eq] at hz'
  have : ρ * (1 - 1 / 6) ≤ ρ * ‖z ^ 5 - 1‖ := mul_le_mul_of_nonneg_left h1 ρ_pos.le
  linarith

theorem re_pow_pos (z : ℂ) (hz : z ∈ S) (h : ρ < ‖z‖) : 0 < (z ^ 5).re := by
  by_contra hre
  push Not at hre
  have hz' : ‖rf.eval z‖ < rc := hz
  rw [eval_rf, norm_mul] at hz'
  have h1 : 1 ≤ ‖z ^ 5 - 1‖ := by
    have := Complex.abs_re_le_norm (z ^ 5 - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    have h2 : |(z ^ 5).re - 1| = 1 - (z ^ 5).re := by
      rw [abs_of_nonpos (by linarith)]; ring
    linarith
  have : ‖z‖ * 1 ≤ ‖z‖ * ‖z ^ 5 - 1‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  linarith [rc_lt_ρ]

def U0 : Set ℂ := {z | ‖z‖ < ρ}
def Uout : Set ℂ := {z | ρ < ‖z‖}

theorem isOpen_U0 : IsOpen U0 := isOpen_lt continuous_norm continuous_const
theorem isOpen_Uout : IsOpen Uout := isOpen_lt continuous_const continuous_norm

theorem disjoint_U : Disjoint U0 Uout := by
  rw [Set.disjoint_left]
  intro z h0 h1
  simp only [U0, Uout, Set.mem_ofPred_eq] at h0 h1
  linarith

theorem cover : S ⊆ U0 ∪ Uout := by
  intro z hz
  rcases lt_trichotomy ‖z‖ ρ with h | h | h
  · exact Or.inl h
  · exact absurd hz (not_mem_of_norm_eq z h)
  · exact Or.inr h

theorem comp_subset_U0 {z : ℂ} (hz : z ∈ U0) : connectedComponentIn S z ⊆ U0 :=
  Lemniscate.component_subset_of_cover isOpen_U0 isOpen_Uout disjoint_U cover hz

theorem comp_subset_Uout {z : ℂ} (hz : z ∈ Uout) : connectedComponentIn S z ⊆ Uout :=
  Lemniscate.component_subset_of_cover isOpen_Uout isOpen_U0 disjoint_U.symm
    (cover.trans (Set.union_comm _ _).le) hz

theorem eval_eq_zero_iff (z : ℂ) : rf.eval z = 0 ↔ z = 0 ∨ z ^ 5 = 1 := by
  rw [eval_rf, mul_eq_zero, sub_eq_zero]

theorem norm_of_pow_five {u : ℂ} (hu : u ^ 5 = 1) : ‖u‖ = 1 := by
  have : ‖u‖ ^ 5 = 1 := by rw [← norm_pow, hu, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

theorem natDegree_rf : rf.natDegree = 6 := by
  simp only [rf]
  compute_degree!

theorem rf_ne_zero : rf ≠ 0 := by
  intro h
  have := natDegree_rf
  rw [h, natDegree_zero] at this
  norm_num at this

theorem degree_pos : 0 < rf.degree :=
  natDegree_pos_iff_degree_pos.1 (by rw [natDegree_rf]; norm_num)

theorem root_mem (r : ℂ) (hr : rf.eval r = 0) : r ∈ S := by
  show ‖rf.eval r‖ < rc
  rw [hr, norm_zero]
  exact rc_pos

theorem rootSet_eq : rf.rootSet ℂ = insert 0 (↑(nthRootsFinset 5 (1 : ℂ)) : Set ℂ) := by
  ext z
  rw [Lemniscate.mem_rootSet_iff rf_ne_zero, eval_eq_zero_iff, Set.mem_insert_iff,
    Finset.mem_coe, mem_nthRootsFinset (by norm_num)]

theorem rootSet_ncard : (rf.rootSet ℂ).ncard = 6 := by
  rw [rootSet_eq, Set.ncard_insert_of_notMem, Set.ncard_coe_finset,
    (Complex.isPrimitiveRoot_exp 5 (by norm_num)).card_nthRootsFinset]
  rw [Finset.mem_coe, mem_nthRootsFinset (by norm_num)]
  norm_num

/-- The branch selector `w / (w^5)^{1/5}`, a fifth root of unity on `{Re w^5 > 0}`. -/
noncomputable def sel (w : ℂ) : ℂ := w / (w ^ 5) ^ (((5 : ℕ) : ℂ)⁻¹)

theorem sel_pow (w : ℂ) (hw : w ^ 5 ≠ 0) : sel w ^ 5 = 1 := by
  unfold sel
  rw [div_pow, Complex.cpow_nat_inv_pow _ (by norm_num), div_self hw]

theorem sel_root {u : ℂ} (hu : u ^ 5 = 1) : sel u = u := by
  unfold sel
  rw [hu, Complex.one_cpow, div_one]

theorem sel_continuousAt (w : ℂ) (hw : 0 < (w ^ 5).re) : ContinuousAt sel w := by
  have hslit : w ^ 5 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hw)
  have h0 : w ^ 5 ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl _ hw
  have hq : ((w ^ 5) ^ (((5 : ℕ) : ℂ)⁻¹)) ≠ 0 := by
    intro h
    have := Complex.cpow_nat_inv_pow (w ^ 5) (n := 5) (by norm_num)
    rw [h, zero_pow (by norm_num)] at this
    exact h0 this.symm
  unfold sel
  have hc : ContinuousAt (fun v : ℂ => (v ^ 5) ^ (((5 : ℕ) : ℂ)⁻¹)) w :=
    (continuousAt_cpow_const (b := ((5 : ℕ) : ℂ)⁻¹) hslit).comp
      (f := fun v : ℂ => v ^ 5) (continuous_pow 5).continuousAt
  exact continuousAt_id.div hc hq

theorem comp_injOn : Set.InjOn (fun r => connectedComponentIn S r) (rf.rootSet ℂ) := by
  intro r1 hr1 r2 hr2 heq
  simp only at heq
  rw [Lemniscate.mem_rootSet_iff rf_ne_zero, eval_eq_zero_iff] at hr1 hr2
  have hr2S : r2 ∈ connectedComponentIn S r1 := by
    rw [heq]
    exact mem_connectedComponentIn (root_mem r2 ((eval_eq_zero_iff r2).2 hr2))
  have hr1S : r1 ∈ connectedComponentIn S r1 :=
    mem_connectedComponentIn (root_mem r1 ((eval_eq_zero_iff r1).2 hr1))
  have h0U : (0 : ℂ) ∈ U0 := by simp [U0, ρ_pos]
  have hrootU : ∀ {u : ℂ}, u ^ 5 = 1 → u ∈ Uout := by
    intro u hu
    simp only [Uout, Set.mem_ofPred_eq, norm_of_pow_five hu]
    exact ρ_lt_one
  rcases hr1 with rfl | h1 <;> rcases hr2 with rfl | h2
  · rfl
  · have := comp_subset_U0 h0U hr2S
    have h' := hrootU h2
    simp only [U0, Uout, Set.mem_ofPred_eq] at this h'
    linarith
  · have hr1S' : (0 : ℂ) ∈ connectedComponentIn S r1 := hr2S
    have := comp_subset_Uout (hrootU h1) hr1S'
    simp [Uout] at this
    linarith [ρ_pos]
  · have hT : IsDiscrete {u : ℂ | u ^ 5 = 1} := by
      have hfin : ({u : ℂ | u ^ 5 = 1}).Finite := by
        have : {u : ℂ | u ^ 5 = 1} = ↑(nthRootsFinset 5 (1 : ℂ)) := by
          ext u; simp
        rw [this]; exact Finset.finite_toSet _
      have : Finite {u : ℂ | u ^ 5 = 1} := hfin.to_subtype
      exact isDiscrete_iff_discreteTopology.2 inferInstance
    have hcont : ContinuousOn sel (connectedComponentIn S r1) := by
      intro w hw
      have hwS : w ∈ S := connectedComponentIn_subset _ _ hw
      have hwO := comp_subset_Uout (hrootU h1) hw
      exact (sel_continuousAt w (re_pow_pos w hwS hwO)).continuousWithinAt
    have hmaps : Set.MapsTo sel (connectedComponentIn S r1) {u : ℂ | u ^ 5 = 1} := by
      intro w hw
      have hwS : w ∈ S := connectedComponentIn_subset _ _ hw
      have hwO := comp_subset_Uout (hrootU h1) hw
      have hre := re_pow_pos w hwS hwO
      apply sel_pow
      intro h; rw [h, Complex.zero_re] at hre; exact lt_irrefl _ hre
    have := isPreconnected_connectedComponentIn.constant_of_mapsTo hT hcont hmaps hr1S hr2S
    rwa [sel_root h1, sel_root h2] at this

theorem components_ncard : (componentsIn S).ncard = 6 := by
  rw [Lemniscate.componentsIn_eq_image rf rf_ne_zero
      (fun z hz => Lemniscate.exists_root_mem_component_strict rf degree_pos rc_pos hz) root_mem,
    comp_injOn.ncard_image, rootSet_ncard]

noncomputable def pa : ℂ := ⟨-113 / 200, -41 / 100⟩
noncomputable def pb : ℂ := ⟨-113 / 200, 41 / 100⟩

theorem mem_comp0 (z : ℂ) (hz : z ∈ S) (hz0 : z ∈ U0) : z ∈ connectedComponentIn S 0 := by
  obtain ⟨r, hr, hr0⟩ := Lemniscate.exists_root_mem_component_strict rf degree_pos rc_pos hz
  have hrU := comp_subset_U0 hz0 hr
  rcases (eval_eq_zero_iff r).1 hr0 with rfl | h5
  · rw [← connectedComponentIn_eq hr]; exact mem_connectedComponentIn hz
  · simp only [U0, Set.mem_ofPred_eq, norm_of_pow_five h5] at hrU
    linarith [ρ_lt_one]

theorem not_convex : ¬ Convex ℝ (connectedComponentIn S 0) := by
  have ha : pa ∈ S := by rw [mem_iff]; simp only [pa, R]; norm_num
  have hb : pb ∈ S := by rw [mem_iff]; simp only [pb, R]; norm_num
  have ha0 : pa ∈ U0 := by
    show ‖pa‖ < ρ
    rw [norm_lt_ρ_iff]; simp only [pa]; norm_num
  have hb0 : pb ∈ U0 := by
    show ‖pb‖ < ρ
    rw [norm_lt_ρ_iff]; simp only [pb]; norm_num
  refine Lemniscate.not_convex_of_midpoint (connectedComponentIn_subset _ _)
    (mem_comp0 pa ha ha0) (mem_comp0 pb hb hb0) ?_
  rw [mem_iff]
  have hre : ((pa + pb) / 2).re = -113 / 200 := by simp [pa, pb]
  have him : ((pa + pb) / 2).im = 0 := by simp [pa, pb]; norm_num
  rw [hre, him]
  simp only [R]
  norm_num

end Referee

/-! ### A degree-four example with simple roots: `(z^2-1)^2+1` at level `99999/100000`

The polynomial and level are those of K. Kita's degree-four witness
(`KitaKen1/erdos-1047-max-nonconvex-components`, Apache-2.0); the witness points `qa`, `qb`
below are his `p4PointA`, `p4PointB`. The argument here is different: the components are
counted with the minimum-modulus lemma above and the coordinate axes as walls. -/

namespace SimpleRoots

noncomputable abbrev qf : ℂ[X] := (X ^ 2 - 1) ^ 2 + 1

noncomputable abbrev qc : ℝ := 99999 / 100000

abbrev S : Set ℂ := sublevelSet qf qc

/-- `|qf(x+iy)|^2`. -/
def Q (x y : ℝ) : ℝ :=
  (x ^ 4 + 2 * x ^ 2 * y ^ 2 - 2 * x ^ 2 - 4 * x * y + y ^ 4 + 2 * y ^ 2 + 2) *
    (x ^ 4 + 2 * x ^ 2 * y ^ 2 - 2 * x ^ 2 + 4 * x * y + y ^ 4 + 2 * y ^ 2 + 2)

theorem qc_pos : 0 < qc := by norm_num

theorem eval_qf (z : ℂ) : qf.eval z = (z ^ 2 - 1) ^ 2 + 1 := by simp [qf]

theorem normSq_eval (z : ℂ) : Complex.normSq (qf.eval z) = Q z.re z.im := by
  rw [eval_qf, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
  unfold Q
  ring

theorem mem_iff (z : ℂ) : z ∈ S ↔ Q z.re z.im ≤ qc ^ 2 := by
  show ‖qf.eval z‖ ≤ qc ↔ _
  rw [← normSq_eval, ← Complex.sq_norm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) qc_pos.le two_ne_zero).symm

theorem not_mem_of_im_eq (z : ℂ) (h : z.im = 0) : z ∉ S := by
  rw [mem_iff, h, not_le]
  have e : Q z.re 0 = ((z.re ^ 2 - 1) ^ 2 + 1) ^ 2 := by unfold Q; ring
  rw [e]
  have : 1 ≤ (z.re ^ 2 - 1) ^ 2 + 1 := by nlinarith [sq_nonneg (z.re ^ 2 - 1)]
  have hq : qc ^ 2 < 1 := by norm_num [qc]
  nlinarith

theorem not_mem_of_re_eq (z : ℂ) (h : z.re = 0) : z ∉ S := by
  rw [mem_iff, h, not_le]
  have e : Q 0 z.im = ((z.im ^ 2 + 1) ^ 2 + 1) ^ 2 := by unfold Q; ring
  rw [e]
  have : 1 ≤ (z.im ^ 2 + 1) ^ 2 + 1 := by nlinarith [sq_nonneg (z.im ^ 2 + 1)]
  have hq : qc ^ 2 < 1 := by norm_num [qc]
  nlinarith

theorem comp_re {z : ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hz : 0 < σ * z.re) :
    connectedComponentIn S z ⊆ {w | 0 < σ * w.re} := by
  refine Lemniscate.component_subset_of_cover (U := {w | 0 < σ * w.re}) (V := {w | σ * w.re < 0})
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))
    (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const) ?_ ?_ hz
  · rw [Set.disjoint_left]; intro w h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  · intro w hw
    rcases lt_trichotomy (σ * w.re) 0 with h | h | h
    · exact Or.inr h
    · exfalso
      have : w.re = 0 := by rcases hσ with rfl | rfl <;> linarith
      exact not_mem_of_re_eq w this hw
    · exact Or.inl h

theorem comp_im {z : ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hz : 0 < σ * z.im) :
    connectedComponentIn S z ⊆ {w | 0 < σ * w.im} := by
  refine Lemniscate.component_subset_of_cover (U := {w | 0 < σ * w.im}) (V := {w | σ * w.im < 0})
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
    (isOpen_lt (continuous_const.mul Complex.continuous_im) continuous_const) ?_ ?_ hz
  · rw [Set.disjoint_left]; intro w h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  · intro w hw
    rcases lt_trichotomy (σ * w.im) 0 with h | h | h
    · exact Or.inr h
    · exfalso
      have : w.im = 0 := by rcases hσ with rfl | rfl <;> linarith
      exact not_mem_of_im_eq w this hw
    · exact Or.inl h

theorem qf_monic : qf.Monic := by
  simp only [qf]
  monicity!

theorem natDegree_qf : qf.natDegree = 4 := by
  simp only [qf]
  compute_degree!

theorem qf_ne_zero : qf ≠ 0 := qf_monic.ne_zero

theorem degree_pos : 0 < qf.degree :=
  natDegree_pos_iff_degree_pos.1 (by rw [natDegree_qf]; norm_num)

theorem qf_separable : qf.Separable := by
  have hd : derivative qf = C 4 * X ^ 3 - C 4 * X := by
    apply Polynomial.funext
    intro z
    simp [qf, Polynomial.derivative_pow]
    ring
  rw [Polynomial.separable_def']
  refine ⟨C (1 / 2 : ℂ) * (1 + X ^ 2), -C (1 / 8 : ℂ) * X ^ 3, ?_⟩
  rw [hd]
  apply Polynomial.funext
  intro z
  norm_num [qf]
  ring

theorem rootSet_ncard : (qf.rootSet ℂ).ncard = 4 := by
  have hcard : Fintype.card (qf.rootSet ℂ) = qf.natDegree :=
    Polynomial.card_rootSet_eq_natDegree qf_separable (IsAlgClosed.splits _)
  rw [natDegree_qf] at hcard
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact hcard

theorem root_mem (r : ℂ) (hr : qf.eval r = 0) : r ∈ S := by
  show ‖qf.eval r‖ ≤ qc
  rw [hr, norm_zero]
  exact qc_pos.le

theorem components_eq : componentsIn S = (fun r => connectedComponentIn S r) '' qf.rootSet ℂ :=
  Lemniscate.componentsIn_eq_image qf qf_ne_zero
    (fun _ hz => Lemniscate.exists_root_mem_component_closed qf degree_pos qc_pos hz) root_mem

theorem components_finite : (componentsIn S).Finite := by
  rw [components_eq]; exact (qf.rootSet ℂ).toFinite.image _

/-- In the open first quadrant there is only one root. -/
theorem root_unique {r₁ r₂ : ℂ} (h₁ : qf.eval r₁ = 0) (h₂ : qf.eval r₂ = 0)
    (hr₁ : 0 < r₁.re ∧ 0 < r₁.im) (hr₂ : 0 < r₂.re ∧ 0 < r₂.im) : r₁ = r₂ := by
  have key : ∀ r : ℂ, qf.eval r = 0 → 0 < r.re ∧ 0 < r.im → r ^ 2 = 1 + Complex.I := by
    intro r h hr
    rw [eval_qf] at h
    have h' : (r ^ 2 - 1 - Complex.I) * (r ^ 2 - 1 + Complex.I) = 0 := by
      linear_combination h - Complex.I_sq
    rcases mul_eq_zero.1 h' with h' | h'
    · linear_combination h'
    · exfalso
      have him := congrArg Complex.im h'
      simp [pow_two] at him
      nlinarith [mul_pos hr.1 hr.2]
  have e : (r₁ - r₂) * (r₁ + r₂) = 0 := by
    linear_combination key r₁ h₁ hr₁ - key r₂ h₂ hr₂
  rcases mul_eq_zero.1 e with e | e
  · exact sub_eq_zero.1 e
  · exfalso
    have := congrArg Complex.re e
    simp at this
    linarith [hr₁.1, hr₂.1]

theorem comp_quadrant {z : ℂ} {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (h1 : 0 < σ * z.re) (h2 : 0 < τ * z.im) {w : ℂ} (hw : w ∈ connectedComponentIn S z) :
    0 < σ * w.re ∧ 0 < τ * w.im :=
  ⟨comp_re hσ h1 hw, comp_im hτ h2 hw⟩

noncomputable def qa : ℂ := ⟨10101 / 10000, 21 / 2000⟩
noncomputable def qb : ℂ := ⟨10887 / 10000, 423 / 5000⟩

theorem qa_mem : qa ∈ S := by rw [mem_iff]; simp only [qa, Q]; norm_num
theorem qb_mem : qb ∈ S := by rw [mem_iff]; simp only [qb, Q]; norm_num

theorem mem_of_signs (x y : ℝ) (σ τ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (h : (⟨x, y⟩ : ℂ) ∈ S) : (⟨σ * x, τ * y⟩ : ℂ) ∈ S := by
  rw [mem_iff] at h ⊢
  have e : Q (σ * x) (τ * y) = Q x y := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> unfold Q <;> ring
  simpa [e] using h

theorem components_ncard : (componentsIn S).ncard = 4 := by
  apply le_antisymm
  · rw [components_eq, ← rootSet_ncard]
    exact Set.ncard_image_le (qf.rootSet ℂ).toFinite
  · set x : ℝ := 10101 / 10000
    set y : ℝ := 21 / 2000
    have hq : (⟨x, y⟩ : ℂ) ∈ S := qa_mem
    let p : ℝ → ℝ → ℂ := fun σ τ => ⟨σ * x, τ * y⟩
    have hp : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → p σ τ ∈ S :=
      fun σ τ hσ hτ => mem_of_signs x y σ τ hσ hτ hq
    let K : ℝ → ℝ → Set ℂ := fun σ τ => connectedComponentIn S (p σ τ)
    have hK : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → K σ τ ∈ componentsIn S :=
      fun σ τ hσ hτ => ⟨p σ τ, hp σ τ hσ hτ, rfl⟩
    have hsgn : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * σ = 1 := by
      intro σ hσ; rcases hσ with rfl | rfl <;> norm_num
    -- `K σ τ` lies in the quadrant of signs `(σ, τ)`
    have hquad : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) →
        ∀ w ∈ K σ τ, 0 < σ * w.re ∧ 0 < τ * w.im := by
      intro σ τ hσ hτ w hw
      refine comp_quadrant hσ hτ ?_ ?_ hw
      · show 0 < σ * (σ * x)
        rw [← mul_assoc, hsgn σ hσ]; norm_num [x]
      · show 0 < τ * (τ * y)
        rw [← mul_assoc, hsgn τ hτ]; norm_num [y]
    have hself : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → p σ τ ∈ K σ τ :=
      fun σ τ hσ hτ => mem_connectedComponentIn (hp σ τ hσ hτ)
    have hne : ∀ σ τ σ' τ' : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) →
        (σ' = 1 ∨ σ' = -1) → (τ' = 1 ∨ τ' = -1) → K σ τ = K σ' τ' → σ = σ' ∧ τ = τ' := by
      intro σ τ σ' τ' hσ hτ hσ' hτ' h
      have hmem : p σ' τ' ∈ K σ τ := h ▸ hself σ' τ' hσ' hτ'
      have := hquad σ τ hσ hτ _ hmem
      simp only [p] at this
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        rcases hσ' with rfl | rfl <;> rcases hτ' with rfl | rfl
      all_goals first
        | exact ⟨rfl, rfl⟩
        | (exfalso; norm_num [x, y] at this)
    have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    have h2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
    have hsub : ({K 1 1, K (-1) 1, K (-1) (-1), K 1 (-1)} : Set (Set ℂ)) ⊆ componentsIn S := by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hK _ _ h1 h1, hK _ _ h2 h1, hK _ _ h2 h2, hK _ _ h1 h2⟩
    have d : ∀ σ τ σ' τ' : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) →
        (σ' = 1 ∨ σ' = -1) → (τ' = 1 ∨ τ' = -1) → ¬ (σ = σ' ∧ τ = τ') → K σ τ ≠ K σ' τ' :=
      fun σ τ σ' τ' a b c d hn h => hn (hne σ τ σ' τ' a b c d h)
    have n1 := d _ _ _ _ h1 h1 h2 h1 (by norm_num)
    have n2 := d _ _ _ _ h1 h1 h2 h2 (by norm_num)
    have n3 := d _ _ _ _ h1 h1 h1 h2 (by norm_num)
    have n4 := d _ _ _ _ h2 h1 h2 h2 (by norm_num)
    have n5 := d _ _ _ _ h2 h1 h1 h2 (by norm_num)
    have n6 := d _ _ _ _ h2 h2 h1 h2 (by norm_num)
    have hcard : ({K 1 1, K (-1) 1, K (-1) (-1), K 1 (-1)} : Set (Set ℂ)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair n6]
      all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      · exact ⟨n4, n5⟩
      · exact ⟨n1, n2, n3⟩
    rw [← hcard]
    exact Set.ncard_le_ncard hsub components_finite

theorem not_convex : ¬ Convex ℝ (connectedComponentIn S qa) := by
  have hq1 : ∀ z : ℂ, 0 < z.re → 0 < z.im →
      ∀ w ∈ connectedComponentIn S z, 0 < w.re ∧ 0 < w.im := by
    intro z h1 h2 w hw
    have := comp_quadrant (σ := 1) (τ := 1) (Or.inl rfl) (Or.inl rfl) (by simpa using h1)
      (by simpa using h2) hw
    simpa using this
  obtain ⟨ra, hra, hra0⟩ :=
    Lemniscate.exists_root_mem_component_closed qf degree_pos qc_pos qa_mem
  obtain ⟨rb, hrb, hrb0⟩ :=
    Lemniscate.exists_root_mem_component_closed qf degree_pos qc_pos qb_mem
  have hqa : 0 < qa.re ∧ 0 < qa.im := by simp only [qa]; norm_num
  have hqb : 0 < qb.re ∧ 0 < qb.im := by simp only [qb]; norm_num
  have heq : ra = rb := root_unique hra0 hrb0 (hq1 qa hqa.1 hqa.2 ra hra)
    (hq1 qb hqb.1 hqb.2 rb hrb)
  have hb : qb ∈ connectedComponentIn S qa := by
    rw [connectedComponentIn_eq hra, heq, ← connectedComponentIn_eq hrb]
    exact mem_connectedComponentIn qb_mem
  refine Lemniscate.not_convex_of_midpoint (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn qa_mem) hb ?_
  rw [mem_iff]
  have hre : ((qa + qb) / 2).re = (10101 / 10000 + 10887 / 10000) / 2 := by simp [qa, qb]
  have him : ((qa + qb) / 2).im = (21 / 2000 + 423 / 5000) / 2 := by simp [qa, qb]
  rw [hre, him]
  simp only [Q]
  norm_num

end SimpleRoots

/-! ### Pommerenke's family `z^k (z-a)` just above the critical parameter

Write `s = k^{1/(k+1)}` and `a_k = (1 + 1/k) s`. For `z = s (1 + ζ/k)` one has the exact identity
`|z^k (z - a_k)| = |1 + ζ/k|^k |ζ - 1|`, whose limit is `e^{Re ζ} |ζ - 1|`. The three points
`ζ = -1/4`, `ζ = -7/4 + 9i/2` and their midpoint `ζ = -1 + 9i/4` witness non-convexity once
`k ≥ 1000`; the vertical line through the critical point `k a/(k+1)` separates the two roots. -/

namespace Pommerenke

/-- `|1 + ζ/k|^{2k} |ζ - 1|^2` for `ζ = x + iy`. -/
noncomputable def Fsq (K : ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  ((1 + x / K) ^ 2 + (y / K) ^ 2) ^ k * ((x - 1) ^ 2 + y ^ 2)

theorem exp_one_bounds : 2.7182818283 < Real.exp 1 ∧ Real.exp 1 < 2.7182818286 :=
  ⟨Real.exp_one_gt_d9, Real.exp_one_lt_d9⟩

/-- Upper bound `(1+t)^k ≤ exp (k t)`. -/
theorem pow_le_exp {t : ℝ} (ht : 0 ≤ 1 + t) (k : ℕ) : (1 + t) ^ k ≤ Real.exp (k * t) := by
  rw [Real.exp_nat_mul]
  have := Real.add_one_le_exp t
  exact pow_le_pow_left₀ ht (by linarith) k

/-- Lower bound `x^k ≥ exp (k (1 - 1/x))` for `x > 0`. -/
theorem exp_le_pow {x : ℝ} (hx : 0 < x) (k : ℕ) : Real.exp (k * (1 - x⁻¹)) ≤ x ^ k := by
  rw [Real.exp_nat_mul]
  have h1 : Real.exp (1 - x⁻¹) ≤ x := by
    calc Real.exp (1 - x⁻¹) ≤ Real.exp (Real.log x) :=
          Real.exp_le_exp.2 (Real.one_sub_inv_le_log_of_pos hx)
      _ = x := Real.exp_log hx
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 k

theorem Fsq_q (k : ℕ) (hk : 1000 ≤ k) : Fsq k k (-1 / 4) 0 < 1 := by
  have hK : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < k := by linarith
  unfold Fsq
  set t : ℝ := (-1 / 2 + 1 / (16 * k)) / k
  have hbase : (1 + -1 / 4 / (k : ℝ)) ^ 2 + (0 / (k : ℝ)) ^ 2 = 1 + t := by
    simp only [t]; field_simp; ring
  rw [hbase]
  have ht : 0 ≤ 1 + t := by rw [← hbase]; positivity
  have h1 := pow_le_exp ht k
  have hkt : (k : ℝ) * t = -1 / 2 + 1 / (16 * k) := by simp only [t]; field_simp
  rw [hkt] at h1
  have h2 : Real.exp (-1 / 2 + 1 / (16 * k)) ≤ Real.exp (-1 / 2 + 1 / 16000) := by
    apply Real.exp_le_exp.2
    have : 1 / (16 * (k : ℝ)) ≤ 1 / 16000 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  -- `exp (1/2 - 1/16000) > 25/16`
  have h3 : (25 / 16 : ℝ) < Real.exp (1 / 2 - 1 / 16000) := by
    have he : Real.exp (1 / 2 - 1 / 16000) ^ 2 = Real.exp 1 * Real.exp (-1 / 8000) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h4 : 1 - 1 / 8000 ≤ Real.exp (-1 / 8000) := by
      have := Real.add_one_le_exp (-1 / 8000 : ℝ); linarith
    have h5 : (25 / 16 : ℝ) ^ 2 < Real.exp (1 / 2 - 1 / 16000) ^ 2 := by
      rw [he]; nlinarith [exp_one_bounds.1]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le h5
  have h6 : Real.exp (-1 / 2 + 1 / 16000) * Real.exp (1 / 2 - 1 / 16000) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (-1 / 2 + 1 / 16000)
  calc (1 + t) ^ k * ((-1 / 4 - 1) ^ 2 + 0 ^ 2)
      ≤ Real.exp (-1 / 2 + 1 / 16000) * (25 / 16) := by
        have : ((-1 / 4 : ℝ) - 1) ^ 2 + 0 ^ 2 = 25 / 16 := by norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (by norm_num)
    _ < Real.exp (-1 / 2 + 1 / 16000) * Real.exp (1 / 2 - 1 / 16000) :=
        mul_lt_mul_of_pos_left h3 hpos
    _ = 1 := h6

theorem Fsq_p (k : ℕ) (hk : 1000 ≤ k) : Fsq k k (-7 / 4) (9 / 2) < 1 := by
  have hK : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < k := by linarith
  unfold Fsq
  set t : ℝ := (-7 / 2 + 373 / (16 * k)) / k
  have hbase : (1 + -7 / 4 / (k : ℝ)) ^ 2 + (9 / 2 / (k : ℝ)) ^ 2 = 1 + t := by
    simp only [t]; field_simp; ring
  rw [hbase]
  have ht : 0 ≤ 1 + t := by rw [← hbase]; positivity
  have h1 := pow_le_exp ht k
  have hkt : (k : ℝ) * t = -7 / 2 + 373 / (16 * k) := by simp only [t]; field_simp
  rw [hkt] at h1
  have h2 : Real.exp (-7 / 2 + 373 / (16 * k)) ≤ Real.exp (-139 / 40) := by
    apply Real.exp_le_exp.2
    have : 373 / (16 * (k : ℝ)) ≤ 373 / 16000 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  -- `exp (139/40) > 445/16`
  have h3 : (445 / 16 : ℝ) < Real.exp (139 / 40) := by
    have he : Real.exp (139 / 40) = Real.exp 1 ^ 3 * Real.exp (19 / 40) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h4 : 1 + 19 / 40 ≤ Real.exp (19 / 40) := by
      have := Real.add_one_le_exp (19 / 40 : ℝ); linarith
    rw [he]
    have hb := exp_one_bounds.1
    have h5 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) hb.le 3
    nlinarith
  have h6 : Real.exp (-139 / 40) * Real.exp (139 / 40) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (-139 / 40)
  calc (1 + t) ^ k * ((-7 / 4 - 1) ^ 2 + (9 / 2) ^ 2)
      ≤ Real.exp (-139 / 40) * (445 / 16) := by
        have : ((-7 / 4 : ℝ) - 1) ^ 2 + (9 / 2) ^ 2 = 445 / 16 := by norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (by norm_num)
    _ < Real.exp (-139 / 40) * Real.exp (139 / 40) := mul_lt_mul_of_pos_left h3 hpos
    _ = 1 := h6

theorem Fsq_m (k : ℕ) (hk : 1000 ≤ k) : 1 < Fsq k k (-1) (9 / 4) := by
  have hK : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < k := by linarith
  unfold Fsq
  set b : ℝ := (1 + -1 / (k : ℝ)) ^ 2 + (9 / 4 / (k : ℝ)) ^ 2
  have hb : 0 < b := by
    have : 0 < 1 + -1 / (k : ℝ) := by
      have : 1 / (k : ℝ) < 1 := by rw [div_lt_one hKpos]; linarith
      rw [neg_div]; linarith
    positivity
  have h1 := exp_le_pow hb k
  have hexp : -(201 / 100 : ℝ) ≤ k * (1 - b⁻¹) := by
    set u : ℝ := 1 / k
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 / 1000 := by
      simp only [u]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK
    have hbu : b = (1 - u) ^ 2 + (9 / 4 * u) ^ 2 := by
      simp only [b, u]; ring
    have hku : (k : ℝ) = 1 / u := by simp only [u]; field_simp
    rw [hku, hbu]
    have hb' : 0 < (1 - u) ^ 2 + (9 / 4 * u) ^ 2 := by rw [← hbu]; exact hb
    rw [show (1 : ℝ) / u * (1 - ((1 - u) ^ 2 + (9 / 4 * u) ^ 2)⁻¹) =
        (-2 + 97 / 16 * u) / ((1 - u) ^ 2 + (9 / 4 * u) ^ 2) by field_simp; ring]
    rw [le_div_iff₀ hb']
    nlinarith
  have h2 : Real.exp (-(201 / 100)) ≤ b ^ k :=
    (Real.exp_le_exp.2 hexp).trans h1
  -- `exp (201/100) < 145/16`
  have h3 : Real.exp (201 / 100) < 145 / 16 := by
    have he : Real.exp (201 / 100) = Real.exp 1 ^ 2 * Real.exp (1 / 100) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h4 : Real.exp (1 / 100) ≤ 100 / 99 := by
      have h5 : 1 - 1 / 100 ≤ Real.exp (-(1 / 100)) := by
        have := Real.add_one_le_exp (-(1 / 100) : ℝ); linarith
      have h6 : Real.exp (1 / 100) * Real.exp (-(1 / 100)) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h7 := Real.exp_pos (1 / 100)
      nlinarith
    rw [he]
    have hb := exp_one_bounds.2
    have h8 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hb.le 2
    have h9 := Real.exp_pos (1 / 100)
    nlinarith
  have h6 : Real.exp (-(201 / 100)) * Real.exp (201 / 100) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (-(201 / 100))
  have : ((-1 : ℝ) - 1) ^ 2 + (9 / 4) ^ 2 = 145 / 16 := by norm_num
  rw [this]
  calc (1 : ℝ) = Real.exp (-(201 / 100)) * Real.exp (201 / 100) := h6.symm
    _ < Real.exp (-(201 / 100)) * (145 / 16) := mul_lt_mul_of_pos_left h3 hpos
    _ ≤ b ^ k * (145 / 16) := mul_le_mul_of_nonneg_right h2 (by norm_num)

section Family

variable (k : ℕ) (a : ℝ)

noncomputable abbrev pf : ℂ[X] := X ^ k * (X - C (a : ℂ))

abbrev S : Set ℂ := sublevelSet (pf k a) 1

theorem eval_pf (z : ℂ) : (pf k a).eval z = z ^ k * (z - a) := by simp [pf]

/-- `k^{1/(k+1)}`. -/
noncomputable def s : ℝ := (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1))

/-- The critical parameter `(1 + 1/k) k^{1/(k+1)}`. -/
noncomputable def ak : ℝ := (1 + 1 / (k : ℝ)) * s k

variable {k}

theorem s_pos (hk : 1 ≤ k) : 0 < s k := by
  unfold s; have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem s_pow (hk : 1 ≤ k) : s k ^ (k + 1) = k := by
  unfold s
  have : (0 : ℝ) ≤ k := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul this]
  have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [one_div_mul_cancel hk', Real.rpow_one]

theorem degree_pos : 0 < (pf k a).degree := by
  have h : (pf k a).natDegree = k + 1 := by
    simp only [pf]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _), natDegree_X_pow,
      natDegree_X_sub_C]
  exact natDegree_pos_iff_degree_pos.1 (by rw [h]; omega)

theorem eval_eq_zero_iff (hk : 1 ≤ k) (z : ℂ) : (pf k a).eval z = 0 ↔ z = 0 ∨ z = a := by
  rw [eval_pf, mul_eq_zero, pow_eq_zero_iff (by omega), sub_eq_zero]

/-- The wall: on the vertical line through the critical point `k a/(k+1)`, `|f| > 1`. -/
theorem one_lt_on_wall (hk : 1 ≤ k) (ha : ak k < a) (z : ℂ) (hz : z.re = k * a / (k + 1)) :
    1 < ‖z ^ k * (z - a)‖ := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := s_pos hk
  have hak : ak k = (k + 1) / k * s k := by unfold ak; field_simp
  have hσ : s k < k * a / (k + 1) := by
    rw [hak] at ha
    rw [lt_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_left ha hK
    field_simp at this
    linarith
  have hapos : 0 < a := by
    have : 0 < ak k := by rw [hak]; positivity
    linarith
  have h1 : k * a / (k + 1) ≤ ‖z‖ := by rw [← hz]; exact Complex.re_le_norm z
  have h2 : a / (k + 1) ≤ ‖z - a‖ := by
    have := Complex.abs_re_le_norm (z - a)
    rw [Complex.sub_re, Complex.ofReal_re, hz] at this
    have e : |k * a / (k + 1) - a| = a / (k + 1) := by
      rw [abs_sub_comm, show a - k * a / (k + 1) = a / (k + 1) by field_simp; ring]
      exact abs_of_pos (by positivity)
    linarith
  have h3 : s k / k < a / (k + 1) := by
    rw [div_lt_div_iff₀ hK (by positivity)]
    have : s k * (k + 1) < k * a := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < k + 1)).1 hσ
      linarith
    linarith
  rw [norm_mul, norm_pow]
  calc (1 : ℝ) = s k ^ k * (s k / k) := by
        rw [mul_div_assoc', ← pow_succ, s_pow hk, div_self hK.ne']
    _ < (k * a / (k + 1)) ^ k * (a / (k + 1)) := by
        apply mul_lt_mul' (pow_le_pow_left₀ hs.le hσ.le k) h3 (by positivity) (by positivity)
    _ ≤ ‖z‖ ^ k * ‖z - a‖ := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) h1 k) h2 (by positivity)
          (by positivity)

def Lft (k : ℕ) (a : ℝ) : Set ℂ := {z | z.re < k * a / (k + 1)}
def Rgt (k : ℕ) (a : ℝ) : Set ℂ := {z | k * a / (k + 1) < z.re}

theorem cover (hk : 1 ≤ k) (ha : ak k < a) : S k a ⊆ Lft k a ∪ Rgt k a := by
  intro z hz
  rcases lt_trichotomy z.re (k * a / (k + 1)) with h | h | h
  · exact Or.inl h
  · exfalso
    have h1 := one_lt_on_wall a hk ha z h
    have h2 : ‖(pf k a).eval z‖ ≤ 1 := hz
    rw [eval_pf] at h2
    linarith
  · exact Or.inr h

theorem disj : Disjoint (Lft k a) (Rgt k a) := by
  rw [Set.disjoint_left]; intro z h1 h2
  simp only [Lft, Rgt, Set.mem_ofPred_eq] at h1 h2; linarith

theorem isOpen_Lft : IsOpen (Lft k a) := isOpen_lt Complex.continuous_re continuous_const
theorem isOpen_Rgt : IsOpen (Rgt k a) := isOpen_lt continuous_const Complex.continuous_re

theorem a_pos (hk : 1 ≤ k) (ha : ak k < a) : 0 < a := by
  have : 0 < ak k := by unfold ak; have := s_pos hk; positivity
  linarith

theorem root_mem (r : ℂ) (hr : (pf k a).eval r = 0) : r ∈ S k a := by
  show ‖(pf k a).eval r‖ ≤ 1
  rw [hr, norm_zero]; norm_num

theorem components_ncard (hk : 1 ≤ k) (ha : ak k < a) : (componentsIn (S k a)).ncard = 2 := by
  have hapos := a_pos a hk ha
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have h0L : (0 : ℂ) ∈ Lft k a := by
    show (0 : ℂ).re < k * a / (k + 1); simp; positivity
  have haR : (a : ℂ) ∈ Rgt k a := by
    show k * a / (k + 1) < (a : ℂ).re
    rw [Complex.ofReal_re, div_lt_iff₀ (by positivity)]; linarith
  have hc0 : connectedComponentIn (S k a) 0 ⊆ Lft k a :=
    Lemniscate.component_subset_of_cover (isOpen_Lft a) (isOpen_Rgt a) (disj a) (cover a hk ha)
      h0L
  have hca : connectedComponentIn (S k a) a ⊆ Rgt k a :=
    Lemniscate.component_subset_of_cover (isOpen_Rgt a) (isOpen_Lft a) (disj a).symm
      ((cover a hk ha).trans (Set.union_comm _ _).le) haR
  have hroot : ∀ z ∈ S k a, ∃ r ∈ connectedComponentIn (S k a) z, (pf k a).eval r = 0 :=
    fun z hz => Lemniscate.exists_root_mem_component_closed (pf k a) (degree_pos a)
      one_pos hz
  have heq : componentsIn (S k a) = {connectedComponentIn (S k a) 0,
      connectedComponentIn (S k a) a} := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨r, hr, hr0⟩ := hroot z hz
      rw [connectedComponentIn_eq hr]
      rcases (eval_eq_zero_iff a hk r).1 hr0 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, root_mem a 0 ((eval_eq_zero_iff a hk 0).2 (Or.inl rfl)), rfl⟩
      · exact ⟨a, root_mem a a ((eval_eq_zero_iff a hk a).2 (Or.inr rfl)), rfl⟩
  have hne : connectedComponentIn (S k a) 0 ≠ connectedComponentIn (S k a) a := by
    intro h
    have hmem : (a : ℂ) ∈ connectedComponentIn (S k a) 0 :=
      h ▸ mem_connectedComponentIn (root_mem a a ((eval_eq_zero_iff a hk a).2 (Or.inr rfl)))
    have h1 := hc0 hmem
    have h2 := haR
    simp only [Lft, Rgt, Set.mem_ofPred_eq] at h1 h2
    linarith
  rw [heq, Set.ncard_pair hne]

/-- A point of `S` left of the wall lies in the component of `0`. -/
theorem mem_comp0 (hk : 1 ≤ k) (ha : ak k < a) (z : ℂ) (hz : z ∈ S k a)
    (hzL : z ∈ Lft k a) : z ∈ connectedComponentIn (S k a) 0 := by
  obtain ⟨r, hr, hr0⟩ :=
    Lemniscate.exists_root_mem_component_closed (pf k a) (degree_pos a) one_pos hz
  have hsub : connectedComponentIn (S k a) z ⊆ Lft k a :=
    Lemniscate.component_subset_of_cover (isOpen_Lft a) (isOpen_Rgt a) (disj a) (cover a hk ha)
      hzL
  rcases (eval_eq_zero_iff a hk r).1 hr0 with rfl | rfl
  · rw [← connectedComponentIn_eq hr]; exact mem_connectedComponentIn hz
  · exfalso
    have h1 := hsub hr
    have hapos := a_pos a hk ha
    have hK : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [Lft, Set.mem_ofPred_eq, Complex.ofReal_re] at h1
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith

end Family

/-- The rescaled point `s (1 + ζ/k)` for `ζ = x + iy`. -/
noncomputable def W (k : ℕ) (x y : ℝ) : ℂ := ⟨s k * (1 + x / k), s k * y / k⟩

/-- The exact rescaling identity at the critical parameter. -/
theorem norm_sq_at_ak {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    ‖W k x y ^ k * (W k x y - (ak k : ℂ))‖ ^ 2 = Fsq k k x y := by
  have hK : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                              exact this.ne'
  rw [Complex.sq_norm, map_mul, map_pow, Complex.normSq_apply, Complex.normSq_apply]
  have hre : (W k x y - (ak k : ℂ)).re = s k * (x - 1) / k := by
    simp only [W, ak, Complex.sub_re, Complex.ofReal_re]; field_simp; ring
  have him : (W k x y - (ak k : ℂ)).im = s k * y / k := by
    simp only [W, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [hre, him]
  simp only [W]
  unfold Fsq
  have e1 : s k * (1 + x / k) * (s k * (1 + x / k)) + s k * y / k * (s k * y / k) =
      s k ^ 2 * ((1 + x / k) ^ 2 + (y / k) ^ 2) := by ring
  have e2 : s k * (x - 1) / k * (s k * (x - 1) / k) + s k * y / k * (s k * y / k) =
      s k ^ 2 * ((x - 1) ^ 2 + y ^ 2) / k ^ 2 := by field_simp
  rw [e1, e2, mul_pow, ← pow_mul]
  have hs2 : (s k ^ 2) ^ k * s k ^ 2 = (k : ℝ) ^ 2 := by
    rw [← pow_mul, ← pow_add, show 2 * k + 2 = (k + 1) * 2 by ring, pow_mul, s_pow hk]
  have : s k ^ (2 * k) * ((1 + x / ↑k) ^ 2 + (y / ↑k) ^ 2) ^ k *
      (s k ^ 2 * ((x - 1) ^ 2 + y ^ 2) / ↑k ^ 2) =
      ((s k ^ 2) ^ k * s k ^ 2) / (k : ℝ) ^ 2 *
        (((1 + x / ↑k) ^ 2 + (y / ↑k) ^ 2) ^ k * ((x - 1) ^ 2 + y ^ 2)) := by
    rw [← pow_mul]; ring
  rw [this, hs2, div_self (pow_ne_zero 2 hK), one_mul]

theorem W_re_lt {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x < 0) (y : ℝ) : (W k x y).re < s k := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [W]
  have : x / k < 0 := div_neg_of_neg_of_pos hx hK
  nlinarith [s_pos hk]

theorem s_lt_wall {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : ak k < a) : s k < k * a / (k + 1) := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hak : ak k = (k + 1) / k * s k := by unfold ak; field_simp
  rw [hak] at ha
  rw [lt_div_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_left ha hK
  field_simp at this
  linarith

theorem s_lt_ak {k : ℕ} (hk : 1 ≤ k) : s k < ak k := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  unfold ak
  have := s_pos hk
  have : 0 < 1 / (k : ℝ) := by positivity
  nlinarith

/-- An inside point at `a_k` stays inside for `a` slightly larger. -/
theorem mem_S_of_lt {k : ℕ} {a : ℝ} (z : ℂ) (hz : ‖z ^ k * (z - (ak k : ℂ))‖ < 1)
    (ha : ak k ≤ a) (hδ : a - ak k ≤ (1 - ‖z ^ k * (z - (ak k : ℂ))‖) / (‖z‖ ^ k + 1)) :
    z ∈ S k a := by
  show ‖(pf k a).eval z‖ ≤ 1
  rw [eval_pf]
  have h1 : ‖z - a‖ ≤ ‖z - (ak k : ℂ)‖ + (a - ak k) := by
    have : z - (a : ℂ) = (z - (ak k : ℂ)) + ((ak k : ℂ) - a) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hpos : 0 < ‖z‖ ^ k + 1 := by positivity
  have h2 : ‖z‖ ^ k * (a - ak k) ≤ 1 - ‖z ^ k * (z - (ak k : ℂ))‖ := by
    have := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ ‖z‖ ^ k)
    calc ‖z‖ ^ k * (a - ak k) ≤ ‖z‖ ^ k * ((1 - ‖z ^ k * (z - (ak k : ℂ))‖) / (‖z‖ ^ k + 1)) :=
          this
      _ ≤ 1 - ‖z ^ k * (z - (ak k : ℂ))‖ := by
          rw [mul_div_assoc', div_le_iff₀ hpos]
          nlinarith [norm_nonneg (z ^ k * (z - (ak k : ℂ)))]
  rw [norm_mul, norm_pow] at h2 ⊢
  calc ‖z‖ ^ k * ‖z - a‖ ≤ ‖z‖ ^ k * (‖z - (ak k : ℂ)‖ + (a - ak k)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖z‖ ^ k * ‖z - (ak k : ℂ)‖ + ‖z‖ ^ k * (a - ak k) := by ring
    _ ≤ 1 := by linarith

/-- An outside point at `a_k`, left of `a_k`, stays outside for larger `a`. -/
theorem not_mem_S_of_gt {k : ℕ} {a : ℝ} (z : ℂ) (hz : 1 < ‖z ^ k * (z - (ak k : ℂ))‖)
    (hre : z.re ≤ ak k) (ha : ak k ≤ a) : z ∉ S k a := by
  intro hS
  have hS' : ‖(pf k a).eval z‖ ≤ 1 := hS
  rw [eval_pf, norm_mul, norm_pow] at hS'
  rw [norm_mul, norm_pow] at hz
  have h1 : ‖z - (ak k : ℂ)‖ ≤ ‖z - a‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ‖z‖ ^ k)
  linarith

theorem main (k : ℕ) (hk : 1000 ≤ k) : ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, ak k < a → a < ak k + δ →
    (componentsIn (S k a)).ncard = 2 ∧ ¬ Convex ℝ (connectedComponentIn (S k a) 0) := by
  have hk1 : 1 ≤ k := by omega
  set zp := W k (-7 / 4) (9 / 2)
  set zq := W k (-1 / 4) 0
  set zm := W k (-1) (9 / 4)
  have hnorm_lt : ∀ x y : ℝ, Fsq k k x y < 1 → ‖W k x y ^ k * (W k x y - (ak k : ℂ))‖ < 1 := by
    intro x y h
    rw [← norm_sq_at_ak hk1] at h
    nlinarith [norm_nonneg (W k x y ^ k * (W k x y - (ak k : ℂ)))]
  have hp : ‖zp ^ k * (zp - (ak k : ℂ))‖ < 1 := hnorm_lt _ _ (Fsq_p k hk)
  have hq : ‖zq ^ k * (zq - (ak k : ℂ))‖ < 1 := hnorm_lt _ _ (Fsq_q k hk)
  have hm : 1 < ‖zm ^ k * (zm - (ak k : ℂ))‖ := by
    have h := Fsq_m k hk
    rw [← norm_sq_at_ak hk1] at h
    nlinarith [norm_nonneg (zm ^ k * (zm - (ak k : ℂ)))]
  set δ : ℝ := min ((1 - ‖zp ^ k * (zp - (ak k : ℂ))‖) / (‖zp‖ ^ k + 1))
    ((1 - ‖zq ^ k * (zq - (ak k : ℂ))‖) / (‖zq‖ ^ k + 1))
  have hδ : 0 < δ := lt_min (div_pos (by linarith) (by positivity))
    (div_pos (by linarith) (by positivity))
  refine ⟨δ, hδ, fun a ha1 ha2 => ⟨components_ncard a hk1 ha1, ?_⟩⟩
  have hwall := s_lt_wall hk1 ha1
  have hδp : δ ≤ (1 - ‖zp ^ k * (zp - (ak k : ℂ))‖) / (‖zp‖ ^ k + 1) := min_le_left _ _
  have hδq : δ ≤ (1 - ‖zq ^ k * (zq - (ak k : ℂ))‖) / (‖zq‖ ^ k + 1) := min_le_right _ _
  have hpS : zp ∈ S k a := mem_S_of_lt zp hp ha1.le (by linarith)
  have hqS : zq ∈ S k a := mem_S_of_lt zq hq ha1.le (by linarith)
  have hpL : zp ∈ Lft k a := by
    exact (W_re_lt hk1 (show (-7 / 4 : ℝ) < 0 by norm_num) (9 / 2)).trans hwall
  have hqL : zq ∈ Lft k a := by
    exact (W_re_lt hk1 (show (-1 / 4 : ℝ) < 0 by norm_num) 0).trans hwall
  have hmid : (zp + zq) / 2 = zm := by
    apply Complex.ext <;> simp [zp, zq, zm, W] <;> ring
  refine Lemniscate.not_convex_of_midpoint (connectedComponentIn_subset _ _)
    (mem_comp0 a hk1 ha1 zp hpS hpL) (mem_comp0 a hk1 ha1 zq hqS hqL) ?_
  rw [hmid]
  refine not_mem_S_of_gt zm hm ?_ ha1.le
  exact ((W_re_lt hk1 (show (-1 : ℝ) < 0 by norm_num) (9 / 4)).trans (s_lt_ak hk1)).le

end Pommerenke

/--
Let $f\in \mathbb{C}[x]$ be a monic polynomial with $m$ distinct roots, and let $c>0$ be a
constant small enough such that $\{ z: \lvert f(z)\rvert\leq c\}$ has $m$ distinct connected
components.

Must all these components be convex?

A question of Grunsky, which was reported by Erdős, Herzog, and Piranian [EHP58].

The answer is no, as shown by Pommerenke [Po61], who showed that, if $k$ is sufficiently large,
and $f(z)=z^k(z-a)$ where $a$ is sufficiently close to $(1+\frac{1}{k})k^{\frac{1}{k+1}}$, then
$\{ z: \lvert f(z)\rvert\leq 1\}$ has two components, and the component which contains $0$ is
not convex.

This was formalized in Lean by Alexeev using Aristotle.
-/
theorem erdos_1047 :
    ¬ ∀ (f : ℂ[X]) (m : ℕ) (c : ℝ), f.Monic → (f.rootSet ℂ).ncard = m → 0 < c →
      (componentsIn (sublevelSet f c)).ncard = m →
        ∀ t ∈ componentsIn (sublevelSet f c), Convex ℝ t := by
  intro h
  exact SimpleRoots.not_convex (h SimpleRoots.qf 4 SimpleRoots.qc SimpleRoots.qf_monic
    SimpleRoots.rootSet_ncard SimpleRoots.qc_pos SimpleRoots.components_ncard _
    ⟨SimpleRoots.qa, SimpleRoots.qa_mem, rfl⟩)

/--
The answer is no, as shown by Pommerenke [Po61], who showed that, if $k$ is sufficiently large,
and $f(z)=z^k(z-a)$ where $a$ is sufficiently close to $(1+\frac{1}{k})k^{\frac{1}{k+1}}$, then
$\{ z: \lvert f(z)\rvert\leq 1\}$ has two components, and the component which contains $0$ is
not convex.
-/
theorem erdos_1047.variants.pommerenke :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ,
      (1 + 1 / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) < a →
        a < (1 + 1 / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) + δ →
          (componentsIn (sublevelSet (X ^ k * (X - C (a : ℂ))) 1)).ncard = 2 ∧
          ¬ Convex ℝ (connectedComponentIn (sublevelSet (X ^ k * (X - C (a : ℂ))) 1) 0) :=
  Filter.eventually_atTop.2 ⟨1000, fun k hk => Pommerenke.main k hk⟩

/--
Goodman [Go66] proved that one of the three components of
$$\{ z: \lvert (z^2+1)(z-2)^2\rvert < 5^{3/2}/4\}$$
is not convex.
-/
theorem erdos_1047.variants.goodman :
    (componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
        ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4))).ncard = 3 ∧
      ∃ t ∈ componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
        ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4)), ¬ Convex ℝ t :=
  ⟨Goodman.components_ncard, _,
    ⟨2, Goodman.root_mem 2 ((Goodman.eval_eq_zero_iff 2).2 (Or.inr (Or.inr rfl))), rfl⟩,
    Goodman.not_convex⟩

/--
Goodman [Go66] constructed an example with simple roots, of degree $4$.
-/
theorem erdos_1047.variants.goodman_simple_roots :
    ∃ (f : ℂ[X]) (c : ℝ), f.Monic ∧ f.natDegree = 4 ∧ (f.rootSet ℂ).ncard = 4 ∧ 0 < c ∧
      (componentsIn (sublevelSet f c)).ncard = 4 ∧
      ∃ t ∈ componentsIn (sublevelSet f c), ¬ Convex ℝ t :=
  ⟨SimpleRoots.qf, SimpleRoots.qc, SimpleRoots.qf_monic, SimpleRoots.natDegree_qf,
    SimpleRoots.rootSet_ncard, SimpleRoots.qc_pos, SimpleRoots.components_ncard, _,
    ⟨SimpleRoots.qa, SimpleRoots.qa_mem, rfl⟩, SimpleRoots.not_convex⟩

/--
The referee of the paper [Go66] also gave the example of $\lvert z(z^5-1)\rvert< 5\cdot 6^{-6/5}$.
-/
theorem erdos_1047.variants.referee :
    (componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5)))).ncard = 6 ∧
      ∃ t ∈ componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5))), ¬ Convex ℝ t :=
  ⟨Referee.components_ncard, _,
    ⟨0, Referee.root_mem 0 ((Referee.eval_eq_zero_iff 0).2 (Or.inl rfl)), rfl⟩,
    Referee.not_convex⟩

end Erdos1047
