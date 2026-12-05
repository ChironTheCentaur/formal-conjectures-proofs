module

public import Mathlib
public import FormalConjecturesProofs.Erdos1084FC

/-!
# Erdős Problem 1084: `f₂(n) < 3n - c√n`

Upstream: `FormalConjectures/ErdosProblems/1084.lean` (google-deepmind/formal-conjectures @ 5df6107b116f).
The definitions `Erdos1084.f`, `Metric.IsSeparated'` and `unitDistNum` are the ones of
`FormalConjecturesProofs.Erdos1084FC` / `FormalConjecturesProofs.MetricDefs` (upstream verbatim);
`easy_upper_d2` is already proved there. The docstring and signature of `upper_d2` are copied
verbatim; the `@[category]`/`@[AMS]` attributes are dropped, as elsewhere in this repository.

Route (our own). Let `s` be a `1`-separated set of `n` points in `ℝ²`, `N x` the unit neighbours
of `x`, `S₆` the points with six unit neighbours and `D` the others.
* Every point has at most six unit neighbours, so `2·unitDistNum s ≤ 6|S₆| + 5|D| = 6n - |D|`.
* At a point `a ∈ S₆` the neighbours form a regular hexagon, so `b ∈ N a` implies `2a - b ∈ s`.
* Hence from `x ∈ S₆` in a neighbour direction `v` the walk `x, x + v, x + 2v, …` stays in `s` and
  first leaves `S₆` at a point `p ∈ D`, whose predecessor `p - v` is a unit neighbour of `p`.
* Taking two non-parallel neighbour directions `v, w` at `x`, the map
  `x ↦ ((p_v, p_v - v), (p_w, p_w - w))` is injective into pairs of (deficient point, neighbour),
  so `|S₆| ≤ (6|D|)²`, `n ≤ 37|D|²`, and `unitDistNum s ≤ 3n - √(n/37)/2 < 3n - √n/13`.
-/

@[expose] public section

open Finset Filter Metric Real
open scoped EuclideanGeometry ENNReal

namespace Erdos1084

private def toC (v : ℝ^ 2) : ℂ := ⟨v 0, v 1⟩

private lemma toC_sub (u v : ℝ^ 2) : toC (u - v) = toC u - toC v := by
  apply Complex.ext <;> simp [toC]

private lemma toC_injective {u v : ℝ^ 2} (h : toC u = toC v) : u = v := by
  have h0 : u 0 = v 0 := congrArg Complex.re h
  have h1 : u 1 = v 1 := congrArg Complex.im h
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma norm_toC (v : ℝ^ 2) : ‖toC v‖ = ‖v‖ := by
  rw [Complex.norm_def, EuclideanSpace.norm_eq]
  congr 1
  rw [Complex.normSq_apply, Fin.sum_univ_two]
  simp [toC, sq]

private lemma norm_sub_lt_one_of_abs_arg_sub_lt {z₁ z₂ : ℂ}
    (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (harg : |Complex.arg z₁ - Complex.arg z₂| < Real.pi / 3) :
    ‖z₁ - z₂‖ < 1 := by
  set θ₁ := Complex.arg z₁
  set θ₂ := Complex.arg z₂
  have hz₁_ne : z₁ ≠ 0 := by
    intro h; rw [h, norm_zero] at h₁; norm_num at h₁
  have hz₂_ne : z₂ ≠ 0 := by
    intro h; rw [h, norm_zero] at h₂; norm_num at h₂
  have hre₁ : z₁.re = Real.cos θ₁ := by
    have := Complex.cos_arg hz₁_ne
    rw [h₁, div_one] at this
    exact this.symm
  have him₁ : z₁.im = Real.sin θ₁ := by
    have := Complex.sin_arg z₁
    rw [h₁, div_one] at this
    exact this.symm
  have hre₂ : z₂.re = Real.cos θ₂ := by
    have := Complex.cos_arg hz₂_ne
    rw [h₂, div_one] at this
    exact this.symm
  have him₂ : z₂.im = Real.sin θ₂ := by
    have := Complex.sin_arg z₂
    rw [h₂, div_one] at this
    exact this.symm
  have hsq : ‖z₁ - z₂‖ ^ 2 = 2 - 2 * Real.cos (θ₁ - θ₂) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hre₁, him₁, hre₂, him₂, Real.cos_sub]
    have hc₁ := Real.cos_sq_add_sin_sq θ₁
    have hc₂ := Real.cos_sq_add_sin_sq θ₂
    nlinarith
  have hcos : 1 / 2 < Real.cos (θ₁ - θ₂) := by
    rw [← Real.cos_abs (θ₁ - θ₂), ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos
      ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      harg
  have hlt : ‖z₁ - z₂‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (z₁ - z₂)]

private lemma card_le_of_separated_in_Ioc {α : Type*} [DecidableEq α] (t : Finset α) (θ : α → ℝ)
    (a δ : ℝ) (k : ℕ)
    (hmem : ∀ x ∈ t, a < θ x ∧ θ x ≤ a + k * δ)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → δ ≤ |θ x - θ y|) :
    t.card ≤ k := by
  induction k generalizing t with
  | zero =>
    have hEmpty : t = ∅ := by
      ext x
      simp only [notMem_empty, iff_false]
      intro hx
      have ⟨h1, h2⟩ := hmem x hx
      simp at h2
      linarith
    simp [hEmpty]
  | succ k ih =>
    let t₁ := t.filter (fun x => θ x ≤ a + k * δ)
    let t₂ := t.filter (fun x => ¬ θ x ≤ a + k * δ)
    have hdisj : Disjoint t₁ t₂ :=
      disjoint_left.mpr (fun _ h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2)
    have hunion : t₁ ∪ t₂ = t := by
      ext x
      simp only [t₁, t₂, mem_union, mem_filter]
      tauto
    have hsplit : t₁.card + t₂.card = t.card := by
      rw [← card_union_of_disjoint hdisj, hunion]
    have ht₁ : t₁.card ≤ k := by
      refine ih t₁ ?_ ?_
      · intro x hx
        have ⟨hxt, hle⟩ := mem_filter.mp hx
        exact ⟨(hmem x hxt).1, hle⟩
      · intro x hx y hy hne
        exact hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
    have ht₂ : t₂.card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      by_contra hne
      have ⟨hxt, hxn⟩ := mem_filter.mp hx
      have ⟨hyt, hyn⟩ := mem_filter.mp hy
      push Not at hxn hyn
      have hxle : θ x ≤ a + k * δ + δ := by
        have := (hmem x hxt).2
        push_cast at this
        linarith
      have hyle : θ y ≤ a + k * δ + δ := by
        have := (hmem y hyt).2
        push_cast at this
        linarith
      have habs : |θ x - θ y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hge := hsep x hxt y hyt hne
      linarith
    omega

/-- Two distinct points of a `1`-separated set are at distance `≥ 1`. -/
private lemma one_le_dist_of_sep {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    {y₁ y₂ : ℝ^ 2} (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) (hne : y₁ ≠ y₂) : 1 ≤ dist y₁ y₂ := by
  have hed : (1 : ℝ≥0∞) ≤ edist y₁ y₂ := hsep hy₁ hy₂ hne
  rwa [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hed

/-- Unit neighbours of `x` in `s`. -/
private noncomputable def nbr (s : Finset (ℝ^ 2)) (x : ℝ^ 2) : Finset (ℝ^ 2) :=
  s.filter (fun y => dist x y = 1)

/-- Arguments of the unit neighbours of `x`, measured relative to the direction `u`. -/
private lemma rel_arg_sep {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    {a : ℝ^ 2} {u : ℂ} (hu : ‖u‖ = 1) {y₁ y₂ : ℝ^ 2} (hy₁ : y₁ ∈ nbr s a) (hy₂ : y₂ ∈ nbr s a)
    (hne : y₁ ≠ y₂) :
    Real.pi / 3 ≤ |Complex.arg (toC (y₁ - a) / u) - Complex.arg (toC (y₂ - a) / u)| := by
  obtain ⟨hy₁s, hd₁⟩ := mem_filter.mp hy₁
  obtain ⟨hy₂s, hd₂⟩ := mem_filter.mp hy₂
  by_contra hlt
  push Not at hlt
  have hn₁ : ‖toC (y₁ - a) / u‖ = 1 := by
    rw [norm_div, hu, div_one, norm_toC, ← dist_eq_norm, dist_comm, hd₁]
  have hn₂ : ‖toC (y₂ - a) / u‖ = 1 := by
    rw [norm_div, hu, div_one, norm_toC, ← dist_eq_norm, dist_comm, hd₂]
  have h := norm_sub_lt_one_of_abs_arg_sub_lt hn₁ hn₂ hlt
  have heq : toC (y₁ - a) / u - toC (y₂ - a) / u = toC (y₁ - y₂) / u := by
    rw [← sub_div, ← toC_sub]
    congr 2
    abel
  rw [heq, norm_div, hu, div_one, norm_toC, ← dist_eq_norm] at h
  linarith [one_le_dist_of_sep hsep hy₁s hy₂s hne]

/-- **Rigidity.** If `a` has at least six unit neighbours and `b` is one of them, then the
reflection `a + (a - b)` of `b` through `a` is also in `s`. -/
private lemma reflect_mem {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    {a b : ℝ^ 2} (ha6 : 6 ≤ (nbr s a).card) (hb : b ∈ nbr s a) : a + (a - b) ∈ s := by
  classical
  have hbd : dist a b = 1 := (mem_filter.mp hb).2
  set u : ℂ := toC (b - a) with hu_def
  have hu : ‖u‖ = 1 := by rw [hu_def, norm_toC, ← dist_eq_norm, dist_comm, hbd]
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  set θ : ℝ^ 2 → ℝ := fun y => Complex.arg (toC (y - a) / u) with hθ
  have hsepθ : ∀ y₁ ∈ nbr s a, ∀ y₂ ∈ nbr s a, y₁ ≠ y₂ → Real.pi / 3 ≤ |θ y₁ - θ y₂| :=
    fun y₁ h₁ y₂ h₂ hne => rel_arg_sep hsep hu h₁ h₂ hne
  have hθb : θ b = 0 := by
    simp only [hθ]
    rw [← hu_def, div_self hu0, Complex.arg_one]
  -- relative to `b`, every other neighbour has `|θ| ≥ π/3`
  have hfar : ∀ y ∈ nbr s a, y ≠ b → Real.pi / 3 ≤ |θ y| := by
    intro y hy hne
    have := hsepθ y hy b hb hne
    rwa [hθb, sub_zero] at this
  set N := nbr s a
  set neg := N.filter (fun y => θ y < 0)
  set pos := N.filter (fun y => 0 < θ y)
  set zer := N.filter (fun y => θ y = 0)
  have hneg : neg.card ≤ 2 := by
    refine card_le_of_separated_in_Ioc neg θ (-Real.pi) (Real.pi / 3) 2 ?_ ?_
    · intro y hy
      obtain ⟨hyN, hyneg⟩ := mem_filter.mp hy
      have hyb : y ≠ b := by rintro rfl; rw [hθb] at hyneg; exact lt_irrefl _ hyneg
      have h1 := hfar y hyN hyb
      rw [abs_of_neg hyneg] at h1
      refine ⟨Complex.neg_pi_lt_arg _, ?_⟩
      push_cast
      linarith
    · intro x hx y hy hne
      exact hsepθ x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
  have hzer : zer.card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    by_contra hne
    have := hsepθ x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
    rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2, sub_self, abs_zero] at this
    linarith [Real.pi_pos]
  have hsplit1 : (N.filter (fun y => θ y < 0)).card + (N.filter (fun y => ¬ θ y < 0)).card
      = N.card := card_filter_add_card_filter_not _
  have hsplit2 : ((N.filter (fun y => ¬ θ y < 0)).filter (fun y => 0 < θ y)).card +
      ((N.filter (fun y => ¬ θ y < 0)).filter (fun y => ¬ 0 < θ y)).card
      = (N.filter (fun y => ¬ θ y < 0)).card := card_filter_add_card_filter_not _
  have hpos_eq : (N.filter (fun y => ¬ θ y < 0)).filter (fun y => 0 < θ y) = pos := by
    ext y; simp only [pos, mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, not_lt.mpr h3.le⟩, h3⟩
  have hzer_eq : (N.filter (fun y => ¬ θ y < 0)).filter (fun y => ¬ 0 < θ y) = zer := by
    ext y; simp only [zer, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, le_antisymm (not_lt.mp h3) (not_lt.mp h2)⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact lt_irrefl 0⟩, by rw [h3]; exact lt_irrefl 0⟩
  rw [hpos_eq, hzer_eq] at hsplit2
  have hpos3 : 2 < pos.card := by
    have : neg.card = (N.filter (fun y => θ y < 0)).card := rfl
    omega
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, h12, h13, h23⟩ := two_lt_card_iff.mp hpos3
  have hrange : ∀ y ∈ pos, Real.pi / 3 ≤ θ y ∧ θ y ≤ Real.pi := by
    intro y hy
    obtain ⟨hyN, hypos⟩ := mem_filter.mp hy
    have hyb : y ≠ b := by rintro rfl; rw [hθb] at hypos; exact lt_irrefl _ hypos
    have h1 := hfar y hyN hyb
    rw [abs_of_pos hypos] at h1
    exact ⟨h1, Complex.arg_le_pi _⟩
  have hN : ∀ y ∈ pos, y ∈ N := fun y hy => (mem_filter.mp hy).1
  obtain ⟨l₁, u₁⟩ := hrange y₁ hy₁
  obtain ⟨l₂, u₂⟩ := hrange y₂ hy₂
  obtain ⟨l₃, u₃⟩ := hrange y₃ hy₃
  have s12 := hsepθ y₁ (hN y₁ hy₁) y₂ (hN y₂ hy₂) h12
  have s13 := hsepθ y₁ (hN y₁ hy₁) y₃ (hN y₃ hy₃) h13
  have s23 := hsepθ y₂ (hN y₂ hy₂) y₃ (hN y₃ hy₃) h23
  have hπ : ∃ y ∈ N, θ y = Real.pi := by
    by_contra hcon
    push Not at hcon
    have v₁ : θ y₁ < Real.pi := lt_of_le_of_ne u₁ (hcon y₁ (hN y₁ hy₁))
    have v₂ : θ y₂ < Real.pi := lt_of_le_of_ne u₂ (hcon y₂ (hN y₂ hy₂))
    have v₃ : θ y₃ < Real.pi := lt_of_le_of_ne u₃ (hcon y₃ (hN y₃ hy₃))
    rcases le_abs'.mp s12 with h | h <;> rcases le_abs'.mp s13 with h' | h' <;>
      rcases le_abs'.mp s23 with h'' | h'' <;> linarith [Real.pi_pos]
  obtain ⟨y, hyN, hyπ⟩ := hπ
  obtain ⟨hys, hyd⟩ := mem_filter.mp hyN
  set w : ℂ := toC (y - a) / u with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, hu, div_one, norm_toC, ← dist_eq_norm, dist_comm, hyd]
  obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp hyπ
  have hw1 : w = -1 := by
    have hsq := Complex.sq_norm w
    rw [hwn, Complex.normSq_apply] at hsq
    rw [← hw] at hre him
    rw [him] at hsq
    have hre1 : w.re = -1 := by nlinarith
    exact Complex.ext (by simp [hre1]) (by simp [him])
  have hyc : toC (y - a) = toC (a - b) := by
    have h := congrArg (· * u) hw1
    simp only [hw, div_mul_cancel₀ _ hu0] at h
    rw [h, hu_def]
    apply Complex.ext <;> simp [toC]
  have hy' : y - a = a - b := toC_injective hyc
  have : y = a + (a - b) := by rw [← hy']; abel
  rw [← this]; exact hys

/-- Every point has at most six unit neighbours. -/
private lemma card_nbr_le_six {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    (x : ℝ^ 2) : (nbr s x).card ≤ 6 := by
  classical
  refine card_le_of_separated_in_Ioc (nbr s x) (fun y => Complex.arg (toC (y - x) / 1))
    (-Real.pi) (Real.pi / 3) 6 ?_ ?_
  · intro y _
    refine ⟨Complex.neg_pi_lt_arg _, ?_⟩
    have hpi : -Real.pi + (6 : ℕ) * (Real.pi / 3) = Real.pi := by push_cast; ring
    rw [hpi]
    exact Complex.arg_le_pi _
  · intro y₁ hy₁ y₂ hy₂ hne
    exact rel_arg_sep hsep (by simp) hy₁ hy₂ hne

private lemma two_mul_unitDistNum_eq_sum (s : Finset (ℝ^ 2)) :
    2 * unitDistNum s = ∑ x ∈ s, (nbr s x).card := by
  classical
  let D : Finset ((ℝ^ 2) × (ℝ^ 2)) := (s ×ˢ s).filter (fun xy => dist xy.1 xy.2 = 1)
  let E : Finset (Sym2 (ℝ^ 2)) := s.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)
  have dist_out_mk : ∀ x y : ℝ^ 2, dist (s(x, y)).out.1 (s(x, y)).out.2 = dist x y := by
    intro x y
    have h : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := Quot.out_eq s(x, y)
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  have hDE : D.card = 2 * E.card := by
    have hmap : ∀ xy ∈ D, s(xy.1, xy.2) ∈ E := by
      intro xy hxy
      simp only [D, E, mem_filter, mem_product, mem_sym2_iff, Sym2.mem_iff] at hxy ⊢
      refine ⟨?_, ?_⟩
      · rintro z (rfl | rfl)
        · exact hxy.1.1
        · exact hxy.1.2
      · rw [dist_out_mk]
        exact hxy.2
    rw [card_eq_sum_card_fiberwise hmap]
    have hfib : ∀ p ∈ E, #{xy ∈ D | s(xy.1, xy.2) = p} = 2 := by
      intro p hp
      have hp_sym : p ∈ s.sym2 := (mem_filter.mp hp).1
      have hp_dist : dist p.out.1 p.out.2 = 1 := (mem_filter.mp hp).2
      have hp_out : s(p.out.1, p.out.2) = p := Quot.out_eq p
      have ha : p.out.1 ∈ s := by
        have hmem : p.out.1 ∈ s(p.out.1, p.out.2) := by simp
        rw [hp_out] at hmem
        exact mem_sym2_iff.mp hp_sym p.out.1 hmem
      have hb : p.out.2 ∈ s := by
        have hmem : p.out.2 ∈ s(p.out.1, p.out.2) := by simp
        rw [hp_out] at hmem
        exact mem_sym2_iff.mp hp_sym p.out.2 hmem
      have hne : p.out.1 ≠ p.out.2 := by
        intro heq
        rw [heq, dist_self] at hp_dist
        norm_num at hp_dist
      have hset : D.filter (fun xy => s(xy.1, xy.2) = p) =
          {(p.out.1, p.out.2), (p.out.2, p.out.1)} := by
        ext ⟨x, y⟩
        simp only [D, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _⟩, hxy⟩
          rw [← hp_out, Sym2.eq_iff] at hxy
          exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨ha, hb⟩, hp_dist⟩, hp_out⟩
          · exact ⟨⟨⟨hb, ha⟩, by rw [dist_comm]; exact hp_dist⟩,
              by rw [Sym2.eq_swap]; exact hp_out⟩
      rw [hset, card_pair]
      intro heq
      exact hne (Prod.mk.inj heq).1
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  have hDs : D.card = ∑ x ∈ s, (nbr s x).card := by
    have hmap : ∀ xy ∈ D, xy.1 ∈ s := by
      intro xy hxy
      exact (mem_product.mp (mem_filter.mp hxy).1).1
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_congr rfl fun x hx => ?_
    have hset : D.filter (fun xy => xy.1 = x) = (nbr s x).image (fun y => (x, y)) := by
      ext ⟨u, v⟩
      simp only [D, nbr, mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, hv⟩, hdist⟩, rfl⟩
        exact ⟨v, ⟨hv, hdist⟩, rfl, rfl⟩
      · rintro ⟨y, ⟨hy, hdist⟩, rfl, rfl⟩
        exact ⟨⟨⟨hx, hy⟩, hdist⟩, rfl⟩
    rw [hset, card_image_of_injective]
    intro y₁ y₂ h
    exact (Prod.mk.inj h).2
  have : unitDistNum s = E.card := by
    unfold unitDistNum; rfl
  omega

/-- **Walk.** From a point `x` with six unit neighbours, walking in a unit-neighbour direction
`v` stays in `s` and leaves the six-neighbour points at some `x + (k+1)v`, whose predecessor
`x + kv` lies in `s`. -/
private lemma walk {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    {x v : ℝ^ 2} (hx : x ∈ s.filter (fun z => 6 ≤ (nbr s z).card)) (hv : x + v ∈ s)
    (hvn : ‖v‖ = 1) :
    ∃ k : ℕ, x + ((k : ℝ) + 1) • v ∈ s.filter (fun z => ¬ 6 ≤ (nbr s z).card) ∧
      x + (k : ℝ) • v ∈ s := by
  classical
  set S6 := s.filter (fun z => 6 ≤ (nbr s z).card) with hS6
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hvn; norm_num at hvn
  have hex : ∃ k : ℕ, x + ((k : ℝ) + 1) • v ∉ S6 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective (fun k : ℕ => x + ((k : ℝ) + 1) • v) := by
      intro k₁ k₂ h
      have h' : ((k₁ : ℝ) + 1) • v = ((k₂ : ℝ) + 1) • v := add_left_cancel h
      have := smul_left_injective ℝ hv0 h'
      exact_mod_cast (by linarith : (k₁ : ℝ) = k₂)
    exact Set.infinite_of_injective_forall_mem hinj (fun k => Finset.mem_coe.mpr (hcon k))
      (S6.finite_toSet)
  set k := Nat.find hex with hk
  have hkmin : ∀ j ≤ k, x + (j : ℝ) • v ∈ S6 := by
    intro j hj
    rcases j with _ | i
    · simpa using hx
    · have : ¬ (x + ((i : ℝ) + 1) • v ∉ S6) := Nat.find_min hex (by omega)
      push Not at this
      simpa using this
  -- every step stays in `s`
  have hstep : ∀ j ≤ k, x + ((j : ℝ) + 1) • v ∈ s := by
    intro j
    induction j with
    | zero => intro _; simpa using hv
    | succ i ih =>
      intro hi
      have hin6 : x + ((i : ℝ) + 1) • v ∈ S6 := by
        have := hkmin (i + 1) hi; push_cast at this; exact this
      have hprev : x + (i : ℝ) • v ∈ nbr s (x + ((i : ℝ) + 1) • v) := by
        refine mem_filter.mpr ⟨(mem_filter.mp (hkmin i (by omega))).1, ?_⟩
        rw [dist_eq_norm]
        have : x + ((i : ℝ) + 1) • v - (x + (i : ℝ) • v) = v := by
          rw [add_smul, one_smul]; abel
        rw [this, hvn]
      have := reflect_mem hsep (mem_filter.mp hin6).2 hprev
      have heq : x + ((i : ℝ) + 1) • v + (x + ((i : ℝ) + 1) • v - (x + (i : ℝ) • v)) =
          x + (((i + 1 : ℕ) : ℝ) + 1) • v := by
        push_cast; rw [add_smul, add_smul, add_smul, one_smul]; abel
      rw [← heq]; exact this
  refine ⟨k, mem_filter.mpr ⟨hstep k le_rfl, ?_⟩, (mem_filter.mp (hkmin k le_rfl)).1⟩
  have := Nat.find_spec hex
  intro h6
  exact this (mem_filter.mpr ⟨hstep k le_rfl, h6⟩)

/-- At a point with six unit neighbours there are two non-parallel unit-neighbour directions. -/
private lemma two_dirs {s : Finset (ℝ^ 2)} {x : ℝ^ 2} (h6 : 6 ≤ (nbr s x).card) :
    ∃ v w : ℝ^ 2, x + v ∈ s ∧ ‖v‖ = 1 ∧ x + w ∈ s ∧ ‖w‖ = 1 ∧
      ∀ r t : ℝ, r • v = t • w → r = 0 := by
  classical
  obtain ⟨y, hy⟩ : (nbr s x).Nonempty := card_pos.mp (by omega)
  have hcard : 0 < (((nbr s x).erase y).erase (x + (x - y))).card := by
    have h1 := pred_card_le_card_erase (s := nbr s x) (a := y)
    have h2 := pred_card_le_card_erase (s := (nbr s x).erase y) (a := x + (x - y))
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hcard
  have hzy : z ≠ y := (mem_erase.mp (mem_of_mem_erase hz)).1
  have hzr : z ≠ x + (x - y) := (mem_erase.mp hz).1
  have hzN : z ∈ nbr s x := mem_of_mem_erase (mem_of_mem_erase hz)
  obtain ⟨hys, hyd⟩ := mem_filter.mp hy
  obtain ⟨hzs, hzd⟩ := mem_filter.mp hzN
  have nv : ‖y - x‖ = 1 := by rw [← dist_eq_norm, dist_comm, hyd]
  have nw : ‖z - x‖ = 1 := by rw [← dist_eq_norm, dist_comm, hzd]
  refine ⟨y - x, z - x, by simpa using hys, nv, by simpa using hzs, nw, ?_⟩
  intro r t h
  by_contra hr
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, nv, nw, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at hn
  rcases abs_eq_abs.mp hn with hrt | hrt
  · subst hrt
    have := smul_right_injective (ℝ^ 2) hr h
    exact hzy (by simpa using this.symm)
  · have ht : t ≠ 0 := by intro h0; apply hr; rw [hrt, h0, neg_zero]
    have h' : t • (y - x) = t • (x - z) := by
      rw [hrt, neg_smul] at h
      rw [← neg_sub z x, smul_neg, ← h, neg_neg]
    have := smul_right_injective (ℝ^ 2) ht h'
    apply hzr
    have : z = x + (x - y) := by
      have e : y - x = x - z := this
      calc z = x - (x - z) := by abel
        _ = x - (y - x) := by rw [e]
        _ = x + (x - y) := by abel
    exact this

/-- The core counting bound: `2·unitDistNum s + D ≤ 6n` and `n ≤ 37 D²` with `D ≥ 1`. -/
private lemma core {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2))) :
    ∃ d : ℕ, 2 * unitDistNum s + d ≤ 6 * s.card ∧ s.card ≤ 37 * d ^ 2 := by
  classical
  set S6 := s.filter (fun z => 6 ≤ (nbr s z).card) with hS6
  set D := s.filter (fun z => ¬ 6 ≤ (nbr s z).card) with hD
  refine ⟨D.card, ?_, ?_⟩
  · have hsum := two_mul_unitDistNum_eq_sum s
    rw [← sum_filter_add_sum_filter_not s (fun z => 6 ≤ (nbr s z).card)] at hsum
    have h1 : ∑ x ∈ S6, (nbr s x).card ≤ ∑ _x ∈ S6, 6 :=
      sum_le_sum fun x _ => card_nbr_le_six hsep x
    have h2 : ∑ x ∈ D, (nbr s x).card ≤ ∑ _x ∈ D, 5 :=
      sum_le_sum fun x hx => by have := (mem_filter.mp hx).2; omega
    rw [sum_const, smul_eq_mul] at h1 h2
    have hc := card_filter_add_card_filter_not (s := s) (fun z => 6 ≤ (nbr s z).card)
    rw [← hS6, ← hD] at hc
    rw [← hS6, ← hD] at hsum
    nlinarith
  · -- pairs (deficient point, unit neighbour)
    set T := D.biUnion (fun p => (nbr s p).image (fun q => (p, q))) with hT
    have hTc : T.card ≤ 6 * D.card := by
      calc T.card ≤ ∑ p ∈ D, ((nbr s p).image (fun q => (p, q))).card := card_biUnion_le
        _ ≤ ∑ _p ∈ D, 6 := sum_le_sum fun p _ => card_image_le.trans (card_nbr_le_six hsep p)
        _ = 6 * D.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have key : ∀ x ∈ S6, ∃ v w : ℝ^ 2, ∃ k m : ℕ, (∀ r t : ℝ, r • v = t • w → r = 0) ∧
        x + ((k : ℝ) + 1) • v ∈ D ∧ x + (k : ℝ) • v ∈ s ∧ ‖v‖ = 1 ∧
        x + ((m : ℝ) + 1) • w ∈ D ∧ x + (m : ℝ) • w ∈ s ∧ ‖w‖ = 1 := by
      intro x hx
      obtain ⟨v, w, hv, hvn, hw, hwn, hind⟩ := two_dirs (mem_filter.mp hx).2
      obtain ⟨k, hk1, hk2⟩ := walk hsep hx hv hvn
      obtain ⟨m, hm1, hm2⟩ := walk hsep hx hw hwn
      exact ⟨v, w, k, m, hind, hk1, hk2, hvn, hm1, hm2, hwn⟩
    choose! v w k m hind hk1 hk2 hvn hm1 hm2 hwn using key
    have memT : ∀ x ∈ S6, ∀ (u : ℝ^ 2) (j : ℕ), ‖u‖ = 1 → x + ((j : ℝ) + 1) • u ∈ D →
        x + (j : ℝ) • u ∈ s → (x + ((j : ℝ) + 1) • u, x + (j : ℝ) • u) ∈ T := by
      intro x _ u j hu h1 h2
      refine mem_biUnion.mpr ⟨_, h1, mem_image.mpr ⟨_, mem_filter.mpr ⟨h2, ?_⟩, rfl⟩⟩
      rw [dist_eq_norm]
      have : x + ((j : ℝ) + 1) • u - (x + (j : ℝ) • u) = u := by
        rw [add_smul, one_smul]; abel
      rw [this, hu]
    let F : ℝ^ 2 → ((ℝ^ 2) × (ℝ^ 2)) × ((ℝ^ 2) × (ℝ^ 2)) := fun x =>
      ((x + ((k x : ℝ) + 1) • v x, x + (k x : ℝ) • v x),
        (x + ((m x : ℝ) + 1) • w x, x + (m x : ℝ) • w x))
    have hmaps : ∀ x ∈ S6, F x ∈ T ×ˢ T := fun x hx =>
      mem_product.mpr ⟨memT x hx _ _ (hvn x hx) (hk1 x hx) (hk2 x hx),
        memT x hx _ _ (hwn x hx) (hm1 x hx) (hm2 x hx)⟩
    have hdiff : ∀ (x u : ℝ^ 2) (j : ℕ), x + ((j : ℝ) + 1) • u - (x + (j : ℝ) • u) = u := by
      intro x u j; rw [add_smul, one_smul]; abel
    have hinj : Set.InjOn F S6 := by
      intro x hx x' hx' hF
      simp only [F, Prod.mk.injEq] at hF
      obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := hF
      have hvv : v x = v x' := by
        have := hdiff x (v x) (k x); rw [e1, e2, hdiff] at this; exact this.symm
      have hww : w x = w x' := by
        have := hdiff x (w x) (m x); rw [e3, e4, hdiff] at this; exact this.symm
      rw [← hvv] at e1
      rw [← hww] at e3
      have h1 : x - x' = ((k x' : ℝ) - k x) • v x := by
        calc x - x' = (x + ((k x : ℝ) + 1) • v x) - (x' + ((k x : ℝ) + 1) • v x) := by abel
          _ = (x' + ((k x' : ℝ) + 1) • v x) - (x' + ((k x : ℝ) + 1) • v x) := by rw [e1]
          _ = ((k x' : ℝ) - k x) • v x := by rw [sub_smul, add_smul, add_smul]; abel
      have h2 : x - x' = ((m x' : ℝ) - m x) • w x := by
        calc x - x' = (x + ((m x : ℝ) + 1) • w x) - (x' + ((m x : ℝ) + 1) • w x) := by abel
          _ = (x' + ((m x' : ℝ) + 1) • w x) - (x' + ((m x : ℝ) + 1) • w x) := by rw [e3]
          _ = ((m x' : ℝ) - m x) • w x := by rw [sub_smul, add_smul, add_smul]; abel
      have hr := hind x hx _ _ (h1.symm.trans h2)
      rw [hr, zero_smul, sub_eq_zero] at h1
      exact h1
    have hS6c : S6.card ≤ (T ×ˢ T).card := card_le_card_of_injOn F hmaps hinj
    rw [card_product] at hS6c
    have hc := card_filter_add_card_filter_not (s := s) (fun z => 6 ≤ (nbr s z).card)
    rw [← hS6, ← hD] at hc
    have hTT : T.card * T.card ≤ (6 * D.card) * (6 * D.card) := Nat.mul_le_mul hTc hTc
    have hd2 : D.card ≤ D.card ^ 2 := by nlinarith
    nlinarith

/-- Erdős showed that there is some constant $c > 0$ such that $f_2(n) < 3n - c n^{1/2}$. -/
theorem erdos_1084.variants.upper_d2 : ∃ c > (0 : ℝ), ∀ n > 0, f 2 n < 3 * n - c * sqrt n := by
  refine ⟨1 / 13, by norm_num, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := 3 * n - 1 / 13 * sqrt n with hX
  have hsq : sqrt (n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hX0 : 0 < X := by
    have := Real.sqrt_nonneg (n : ℝ); rw [hX]; nlinarith
  -- every admissible configuration has strictly fewer than `X` unit pairs
  have hall : ∀ s : Finset (ℝ^ 2), s.card = n → IsSeparated' 1 (s : Set (ℝ^ 2)) →
      (unitDistNum s : ℝ) < X := by
    intro s hs hsep
    obtain ⟨d, h1, h2⟩ := core hsep
    rw [hs] at h1 h2
    have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h] at h2; omega
      · exact h
    have h1' : (2 : ℝ) * unitDistNum s + d ≤ 6 * n := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ 37 * (d : ℝ) ^ 2 := by exact_mod_cast h2
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsqrt : sqrt (n : ℝ) < 13 / 2 * d := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    rw [hX]
    linarith
  have hle : f 2 n ≤ ⌈X⌉₊ - 1 := by
    unfold f
    refine ciSup_le' fun s => ?_
    refine ciSup_le' fun hs => ?_
    refine ciSup_le' fun hsep => ?_
    have := Nat.lt_ceil.mpr (hall s hs hsep)
    omega
  have hceil : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hlt : ((⌈X⌉₊ - 1 : ℕ) : ℝ) < X := by
    rw [Nat.cast_sub hceil, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hX0.le]
  calc (f 2 n : ℝ) ≤ ((⌈X⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    _ < X := hlt

end Erdos1084
