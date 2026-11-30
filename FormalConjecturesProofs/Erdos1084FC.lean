import Mathlib

open scoped ENNReal Finset

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

namespace Metric
def IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)
end Metric

noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

open Finset Filter Metric Real
open scoped EuclideanGeometry

namespace Erdos1084
variable {n : ℕ}

noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ d))), unitDistNum s

private lemma dist_out_mk {X : Type*} [MetricSpace X] (x y : X) :
    dist (s(x, y)).out.1 (s(x, y)).out.2 = dist x y := by
  have h : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := Quot.out_eq s(x, y)
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private lemma two_mul_unitDistNum_eq_sum {X : Type*} [MetricSpace X] [DecidableEq X]
    (s : Finset X) :
    2 * unitDistNum s = ∑ x ∈ s, #{y ∈ s | dist x y = 1} := by
  let D : Finset (X × X) := (s ×ˢ s).filter (fun xy => dist xy.1 xy.2 = 1)
  let E : Finset (Sym2 X) := s.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)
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
          · exact ⟨⟨⟨hb, ha⟩, by rw [dist_comm]; exact hp_dist⟩, by rw [Sym2.eq_swap]; exact hp_out⟩
      rw [hset, card_pair]
      intro heq
      exact hne (Prod.mk.inj heq).1
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  have hDs : D.card = ∑ x ∈ s, #{y ∈ s | dist x y = 1} := by
    have hmap : ∀ xy ∈ D, xy.1 ∈ s := by
      intro xy hxy
      exact (mem_product.mp (mem_filter.mp hxy).1).1
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_congr rfl fun x hx => ?_
    have hset : D.filter (fun xy => xy.1 = x) =
        (s.filter (fun y => dist x y = 1)).image (fun y => (x, y)) := by
      ext ⟨u, v⟩
      simp only [D, mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, hv⟩, hdist⟩, rfl⟩
        exact ⟨v, ⟨hv, hdist⟩, rfl, rfl⟩
      · rintro ⟨y, ⟨hy, hdist⟩, rfl, rfl⟩
        exact ⟨⟨⟨hx, hy⟩, hdist⟩, rfl⟩
    rw [hset, card_image_of_injective]
    intro y₁ y₂ h
    exact (Prod.mk.inj h).2
  change 2 * E.card = _
  omega

private def toC (v : ℝ^ 2) : ℂ := ⟨v 0, v 1⟩

private lemma toC_sub (u v : ℝ^ 2) : toC (u - v) = toC u - toC v := by
  apply Complex.ext <;> simp [toC]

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

private lemma abs_arg_sub_ge_pi_div_three {s : Finset (ℝ^ 2)}
    (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    {x y₁ y₂ : ℝ^ 2} (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s)
    (hd₁ : dist x y₁ = 1) (hd₂ : dist x y₂ = 1) (hne : y₁ ≠ y₂) :
    Real.pi / 3 ≤ |Complex.arg (toC (y₁ - x)) - Complex.arg (toC (y₂ - x))| := by
  by_contra hlt
  push Not at hlt
  have hn₁ : ‖toC (y₁ - x)‖ = 1 := by
    rw [norm_toC, ← dist_eq_norm, dist_comm, hd₁]
  have hn₂ : ‖toC (y₂ - x)‖ = 1 := by
    rw [norm_toC, ← dist_eq_norm, dist_comm, hd₂]
  have hnorm_lt : ‖toC (y₁ - x) - toC (y₂ - x)‖ < 1 :=
    norm_sub_lt_one_of_abs_arg_sub_lt hn₁ hn₂ hlt
  have hdist_lt : dist y₁ y₂ < 1 := by
    have heq : toC (y₁ - x) - toC (y₂ - x) = toC (y₁ - y₂) := by
      rw [← toC_sub]
      congr 1
      abel
    rw [heq, norm_toC, ← dist_eq_norm] at hnorm_lt
    exact hnorm_lt
  have hed : (1 : ℝ≥0∞) ≤ edist y₁ y₂ := hsep hy₁ hy₂ hne
  rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hed
  linarith

private lemma arg_in_Ioc_pi_div_two {z : ℂ} (hnorm : ‖z‖ = 1)
    (hre : 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im)) :
    -Real.pi / 2 < Complex.arg z ∧ Complex.arg z ≤ Real.pi / 2 := by
  have hz_ne : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  rcases hre with hre_pos | ⟨hre_zero, him_nonneg⟩
  · have hcos_pos : 0 < Real.cos (Complex.arg z) := by
      rw [Complex.cos_arg hz_ne, hnorm, div_one]
      exact hre_pos
    have hgt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
    have hle : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
    constructor
    · by_contra h
      push Not at h
      have hcos_le : Real.cos (Complex.arg z) ≤ 0 := by
        rw [← Real.cos_neg, ← Real.cos_pi_div_two]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (by linarith)
      linarith
    · by_contra h
      push Not at h
      have hcos_le : Real.cos (Complex.arg z) ≤ 0 := by
        rw [← Real.cos_pi_div_two]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hle⟩
          (le_of_lt h)
      linarith
  · have him_sq : z.im ^ 2 = 1 := by
      have h := Complex.sq_norm z
      rw [hnorm, one_pow, Complex.normSq_apply, hre_zero] at h
      nlinarith
    have him_one : z.im = 1 := by nlinarith
    have hzI : z = Complex.I := Complex.ext (by simp [hre_zero]) (by simp [him_one])
    rw [hzI, Complex.arg_I]
    constructor <;> linarith [Real.pi_pos]

private lemma unitDistNum_le_three_mul_sub_one (hn : n ≠ 0)
    (s : Finset (ℝ^ 2)) (hs : s.card = n) (hsep : IsSeparated' 1 (s : Set (ℝ^ 2))) :
    unitDistNum s ≤ 3 * n - 1 := by
  let N (x : ℝ^ 2) : Finset (ℝ^ 2) := s.filter (fun y => dist x y = 1)
  have hle6 : ∀ x ∈ s, (N x).card ≤ 6 := by
    intro x _
    refine card_le_of_separated_in_Ioc (N x) (fun y => Complex.arg (toC (y - x)))
      (-Real.pi) (Real.pi / 3) 6 ?_ ?_
    · intro y _
      refine ⟨Complex.neg_pi_lt_arg _, ?_⟩
      have hpi : -Real.pi + (6 : ℕ) * (Real.pi / 3) = Real.pi := by push_cast; ring
      rw [hpi]
      exact Complex.arg_le_pi _
    · intro y₁ hy₁ y₂ hy₂ hne
      have ⟨hy₁s, hd₁⟩ := mem_filter.mp hy₁
      have ⟨hy₂s, hd₂⟩ := mem_filter.mp hy₂
      exact abs_arg_sub_ge_pi_div_three hsep hy₁s hy₂s hd₁ hd₂ hne
  have hs_ne : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨x₁, hx₁s, hx₁min⟩ := exists_min_image s (fun x => x 0) hs_ne
  let s₀ := s.filter (fun x => x 0 = x₁ 0)
  have hs₀_ne : s₀.Nonempty := ⟨x₁, mem_filter.mpr ⟨hx₁s, rfl⟩⟩
  obtain ⟨x₀, hx₀s₀, hx₀min⟩ := exists_min_image s₀ (fun x => x 1) hs₀_ne
  have hx₀s : x₀ ∈ s := (mem_filter.mp hx₀s₀).1
  have hx₀0 : x₀ 0 = x₁ 0 := (mem_filter.mp hx₀s₀).2
  have hle3 : (N x₀).card ≤ 3 := by
    refine card_le_of_separated_in_Ioc (N x₀) (fun y => Complex.arg (toC (y - x₀)))
      (-Real.pi / 2) (Real.pi / 3) 3 ?_ ?_
    · intro y hy
      have ⟨hys, hdy⟩ := mem_filter.mp hy
      have hnorm : ‖toC (y - x₀)‖ = 1 := by
        rw [norm_toC, ← dist_eq_norm, dist_comm, hdy]
      have h0le : x₀ 0 ≤ y 0 := by rw [hx₀0]; exact hx₁min y hys
      have hre : 0 < (toC (y - x₀)).re ∨ ((toC (y - x₀)).re = 0 ∧ 0 ≤ (toC (y - x₀)).im) := by
        rcases lt_or_eq_of_le h0le with hlt | heq
        · left
          simp only [toC, PiLp.sub_apply]
          linarith
        · right
          have hys₀ : y ∈ s₀ := mem_filter.mpr ⟨hys, by linarith⟩
          have h1le : x₀ 1 ≤ y 1 := hx₀min y hys₀
          simp only [toC, PiLp.sub_apply]
          exact ⟨by linarith, by linarith⟩
      have hIoc := arg_in_Ioc_pi_div_two hnorm hre
      have hpi : -Real.pi / 2 + (3 : ℕ) * (Real.pi / 3) = Real.pi / 2 := by push_cast; ring
      rw [hpi]
      exact hIoc
    · intro y₁ hy₁ y₂ hy₂ hne
      have ⟨hy₁s, hd₁⟩ := mem_filter.mp hy₁
      have ⟨hy₂s, hd₂⟩ := mem_filter.mp hy₂
      exact abs_arg_sub_ge_pi_div_three hsep hy₁s hy₂s hd₁ hd₂ hne
  have hsum : 2 * unitDistNum s = ∑ x ∈ s, (N x).card :=
    two_mul_unitDistNum_eq_sum s
  rw [← add_sum_erase s (fun x => (N x).card) hx₀s] at hsum
  have hrest : ∑ x ∈ s.erase x₀, (N x).card ≤ ∑ _x ∈ s.erase x₀, 6 :=
    sum_le_sum (fun x hx => hle6 x (mem_of_mem_erase hx))
  rw [sum_const, card_erase_of_mem hx₀s, hs, smul_eq_mul] at hrest
  omega

theorem erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n := by
  have hle : f 2 n ≤ 3 * n - 1 := by
    unfold f
    refine ciSup_le' fun s => ?_
    refine ciSup_le' fun hs => ?_
    refine ciSup_le' fun hsep => ?_
    exact unitDistNum_le_three_mul_sub_one hn s hs hsep
  omega

end Erdos1084
