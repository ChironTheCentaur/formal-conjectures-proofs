/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected Bijection `ℝ ≃ ℝ^2` with Disconnected Inverse (MathOverflow 260589)

Proves `Mathoverflow235893.mathoverflow_260589` via transfinite back-and-forth construction over
`#ℝ` (Gro-Tsen).
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open scoped EuclideanGeometry RealInnerProductSpace Cardinal

namespace Mathoverflow235893

/-- For topological spaces $X$ and $Y$ we say a function $f : X → Y$ is *connected* is it sends
connected sets to connected sets.
-/
def IsConnectedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ ⦃s : Set X⦄, IsConnected s → IsConnected (f '' s)

/-! ### 1. Every bijection `ℝ ≃ ℝ^2` has a non-connected inverse -/

private lemma line_avoids_origin {a b : ℝ^2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hlin : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • a + t • b ≠ 0) :
    JoinedIn ({(0 : ℝ^2)}ᶜ) a b := by
  refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, ?_⟩, by simp, by simp⟩, ?_⟩
  · fun_prop
  · intro t
    simp only [Path.coe_mk_mk, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases h0 : (t : ℝ) = 0
    · simp [h0, ha]
    by_cases h1 : (t : ℝ) = 1
    · simp [h1, hb]
    exact hlin t (lt_of_le_of_ne t.2.1 (Ne.symm h0)) (lt_of_le_of_ne t.2.2 h1)

private lemma exists_noncollinear_dir (a b : ℝ^2) :
    ∃ c : ℝ^2, c ≠ 0 ∧
      (∀ t : ℝ, 0 < t → t < 1 → (1 - t) • a + t • c ≠ 0) ∧
      (∀ t : ℝ, 0 < t → t < 1 → (1 - t) • b + t • c ≠ 0) := by
  let e1 : ℝ^2 := WithLp.toLp 2 ![1, 0]
  let e2 : ℝ^2 := WithLp.toLp 2 ![0, 1]
  let e3 : ℝ^2 := WithLp.toLp 2 ![1, 1]
  have h10 : e1 ≠ 0 := by
    intro h
    have := congrArg (fun v : ℝ^2 => v 0) h
    simp [e1] at this
  have h20 : e2 ≠ 0 := by
    intro h
    have := congrArg (fun v : ℝ^2 => v 1) h
    simp [e2] at this
  have h30 : e3 ≠ 0 := by
    intro h
    have := congrArg (fun v : ℝ^2 => v 0) h
    simp [e3] at this
  have hnot_both : ∀ (v : ℝ^2),
      ¬ ((∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • v + t • e1 = 0) ∧
         (∃ s : ℝ, 0 < s ∧ s < 1 ∧ (1 - s) • v + s • e2 = 0)) := by
    rintro v ⟨⟨t, ht0, ht1, ht⟩, ⟨s, hs0, hs1, hs⟩⟩
    have h1 := congrArg (fun u : ℝ^2 => u 0) ht
    have h2 := congrArg (fun u : ℝ^2 => u 1) ht
    have h3 := congrArg (fun u : ℝ^2 => u 0) hs
    simp [e1, e2] at h1 h2 h3
    have hv0 : v 0 = 0 := by
      rcases h3 with h | h
      · linarith
      · exact h
    rw [hv0, mul_zero, zero_add] at h1
    linarith
  have hnot_13 : ∀ (v : ℝ^2),
      ¬ ((∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • v + t • e1 = 0) ∧
         (∃ s : ℝ, 0 < s ∧ s < 1 ∧ (1 - s) • v + s • e3 = 0)) := by
    rintro v ⟨⟨t, ht0, ht1, ht⟩, ⟨s, hs0, hs1, hs⟩⟩
    have h2 := congrArg (fun u : ℝ^2 => u 1) ht
    have h4 := congrArg (fun u : ℝ^2 => u 1) hs
    simp [e1, e3] at h2 h4
    have hv1 : v 1 = 0 := by
      rcases h2 with h | h
      · linarith
      · exact h
    rw [hv1, mul_zero, zero_add] at h4
    linarith
  have hnot_23 : ∀ (v : ℝ^2),
      ¬ ((∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • v + t • e2 = 0) ∧
         (∃ s : ℝ, 0 < s ∧ s < 1 ∧ (1 - s) • v + s • e3 = 0)) := by
    rintro v ⟨⟨t, ht0, ht1, ht⟩, ⟨s, hs0, hs1, hs⟩⟩
    have h1 := congrArg (fun u : ℝ^2 => u 0) ht
    have h3 := congrArg (fun u : ℝ^2 => u 0) hs
    simp [e2, e3] at h1 h3
    have hv0 : v 0 = 0 := by
      rcases h1 with h | h
      · linarith
      · exact h
    rw [hv0, mul_zero, zero_add] at h3
    linarith
  by_cases ha1 : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • a + t • e1 = 0
  · by_cases hb2 : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • b + t • e2 = 0
    · refine ⟨e3, h30, ?_, ?_⟩
      · intro t ht0 ht1 h; exact hnot_13 a ⟨ha1, t, ht0, ht1, h⟩
      · intro t ht0 ht1 h; exact hnot_23 b ⟨hb2, t, ht0, ht1, h⟩
    · refine ⟨e2, h20, ?_, ?_⟩
      · intro t ht0 ht1 h; exact hnot_both a ⟨ha1, t, ht0, ht1, h⟩
      · intro t ht0 ht1 h; exact hb2 ⟨t, ht0, ht1, h⟩
  · by_cases hb1 : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • b + t • e1 = 0
    · by_cases ha2 : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • a + t • e2 = 0
      · refine ⟨e3, h30, ?_, ?_⟩
        · intro t ht0 ht1 h; exact hnot_23 a ⟨ha2, t, ht0, ht1, h⟩
        · intro t ht0 ht1 h; exact hnot_13 b ⟨hb1, t, ht0, ht1, h⟩
      · refine ⟨e2, h20, ?_, ?_⟩
        · intro t ht0 ht1 h; exact ha2 ⟨t, ht0, ht1, h⟩
        · intro t ht0 ht1 h; exact hnot_both b ⟨hb1, t, ht0, ht1, h⟩
    · refine ⟨e1, h10, ?_, ?_⟩
      · intro t ht0 ht1 h; exact ha1 ⟨t, ht0, ht1, h⟩
      · intro t ht0 ht1 h; exact hb1 ⟨t, ht0, ht1, h⟩

private lemma isConnected_compl_singleton_R2 (y₀ : ℝ^2) :
    IsConnected ({y₀}ᶜ : Set (ℝ^2)) := by
  have h0 : IsPathConnected ({(0 : ℝ^2)}ᶜ : Set (ℝ^2)) := by
    let e1 : ℝ^2 := WithLp.toLp 2 ![1, 0]
    have he1 : e1 ∈ ({(0 : ℝ^2)}ᶜ : Set (ℝ^2)) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := congrArg (fun v : ℝ^2 => v 0) h
      simp [e1] at this
    refine ⟨e1, he1, fun b hb => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at he1 hb
    obtain ⟨c, hc0, h1c, hbc⟩ := exists_noncollinear_dir e1 b
    have h1 : JoinedIn ({(0 : ℝ^2)}ᶜ) e1 c := line_avoids_origin he1 hc0 h1c
    have h2 : JoinedIn ({(0 : ℝ^2)}ᶜ) b c := line_avoids_origin hb hc0 hbc
    exact h1.trans h2.symm
  have himg : (fun v : ℝ^2 => v + y₀) '' ({(0 : ℝ^2)}ᶜ : Set (ℝ^2)) = {y₀}ᶜ := by
    ext z
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ h
      exact hv (by simpa using h)
    · intro hz
      refine ⟨z - y₀, sub_ne_zero.mpr hz, sub_add_cancel z y₀⟩
  rw [← himg]
  exact h0.isConnected.image _ (by fun_prop : Continuous fun v : ℝ^2 => v + y₀).continuousOn

private lemma not_isConnectedMap_symm (f : ℝ ≃ ℝ^2) : ¬ IsConnectedMap f.symm := by
  intro hsymm
  have hconn := hsymm (isConnected_compl_singleton_R2 (f 0))
  have himg : (f.symm : ℝ^2 → ℝ) '' ({f 0}ᶜ : Set (ℝ^2)) = ({0}ᶜ : Set ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ hx
      apply hy
      have := congrArg f hx
      simpa using this
    · intro hx
      refine ⟨f x, fun h => hx (f.injective h), f.symm_apply_apply x⟩
  rw [himg] at hconn
  have hpre := hconn.isPreconnected (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) isOpen_Iio isOpen_Ioi
    (fun x hx => lt_or_gt_of_ne hx)
    ⟨-1, ⟨by norm_num, by norm_num⟩⟩
    ⟨1, ⟨by norm_num, by norm_num⟩⟩
  rcases hpre with ⟨x, _, hx1, hx2⟩
  simp only [Set.mem_Iio, Set.mem_Ioi] at hx1 hx2
  linarith

/-! ### 2. Separators in `ℝ^2` have cardinality `𝔠`, and hitting all separators implies connectedness -/

private lemma isConnected_of_meets_separators (T : Set (ℝ^2)) (hTne : T.Nonempty)
    (hsep : ∀ U V : Set (ℝ^2), IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      Disjoint U V → (T ∩ (U ∪ V)ᶜ).Nonempty) :
    IsConnected T := by
  refine ⟨hTne, ?_⟩
  intro U V hUo hVo hTsub hTU hTV
  by_contra hdisj
  have hdisj' : Disjoint (T ∩ U) (T ∩ V) := by
    rw [Set.disjoint_iff]
    intro x ⟨⟨hxT, hxU⟩, ⟨_, hxV⟩⟩
    exact hdisj ⟨x, hxT, hxU, hxV⟩
  let U₁ : Set (ℝ^2) := {z | Metric.infDist z (T ∩ U) < Metric.infDist z (T ∩ V)}
  let V₁ : Set (ℝ^2) := {z | Metric.infDist z (T ∩ V) < Metric.infDist z (T ∩ U)}
  have hU₁o : IsOpen U₁ := isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
  have hV₁o : IsOpen V₁ := isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
  have hU₁V₁ : Disjoint U₁ V₁ := by
    rw [Set.disjoint_iff]
    intro z ⟨h1, h2⟩
    exact lt_asymm (show Metric.infDist z (T ∩ U) < Metric.infDist z (T ∩ V) from h1) h2
  have hTU_sub : T ∩ U ⊆ U₁ := by
    intro x hx
    show Metric.infDist x (T ∩ U) < Metric.infDist x (T ∩ V)
    rw [Metric.infDist_zero_of_mem hx]
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUo x hx.2
    have hle : r ≤ Metric.infDist x (T ∩ V) := by
      rw [Metric.le_infDist hTV]
      intro y hy
      by_contra hlt
      push Not at hlt
      have hyU : y ∈ U := hrball (Metric.mem_ball.mpr (by rwa [dist_comm]))
      exact Set.disjoint_left.mp hdisj' ⟨hy.1, hyU⟩ hy
    exact lt_of_lt_of_le hrpos hle
  have hTV_sub : T ∩ V ⊆ V₁ := by
    intro x hx
    show Metric.infDist x (T ∩ V) < Metric.infDist x (T ∩ U)
    rw [Metric.infDist_zero_of_mem hx]
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hVo x hx.2
    have hle : r ≤ Metric.infDist x (T ∩ U) := by
      rw [Metric.le_infDist hTU]
      intro y hy
      by_contra hlt
      push Not at hlt
      have hyV : y ∈ V := hrball (Metric.mem_ball.mpr (by rwa [dist_comm]))
      exact Set.disjoint_left.mp hdisj' hy ⟨hy.1, hyV⟩
    exact lt_of_lt_of_le hrpos hle
  obtain ⟨z, hzT, hzNot⟩ := hsep U₁ V₁ hU₁o hV₁o (hTU.mono hTU_sub) (hTV.mono hTV_sub) hU₁V₁
  rcases hTsub hzT with hzU | hzV
  · exact hzNot (Or.inl (hTU_sub ⟨hzT, hzU⟩))
  · exact hzNot (Or.inr (hTV_sub ⟨hzT, hzV⟩))

private lemma aleph0_lt_mk_real : ℵ₀ < #ℝ := by
  rw [Cardinal.mk_real]
  exact Cardinal.aleph0_lt_continuum

private lemma aleph0_le_mk_real : ℵ₀ ≤ #ℝ := le_of_lt aleph0_lt_mk_real

private lemma card_R2_eq_real : #(ℝ^2) = #ℝ := by
  let e : (ℝ^2) ≃ ℝ × ℝ :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => WithLp.toLp 2 ![p.1, p.2]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id]
  exact Cardinal.mul_eq_self aleph0_le_mk_real

private lemma card_compl_union_eq_real (U V : Set (ℝ^2)) (hU : IsOpen U) (hV : IsOpen V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) (hUV : Disjoint U V) :
    #(((U ∪ V)ᶜ : Set (ℝ^2))) = #ℝ := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans (le_of_eq card_R2_eq_real)
  · obtain ⟨u, hu⟩ := hUne
    obtain ⟨v, hv⟩ := hVne
    have huv : u ≠ v := fun h => Set.disjoint_left.mp hUV hu (h ▸ hv)
    obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.mp hU u hu
    obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.mp hV v hv
    let r : ℝ := min r1 r2
    have hr : 0 < r := lt_min hr1 hr2
    have hbU : Metric.ball u r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hb1
    have hbV : Metric.ball v r ⊆ V := (Metric.ball_subset_ball (min_le_right _ _)).trans hb2
    let d : ℝ^2 := v - u
    have hd : d ≠ 0 := sub_ne_zero.mpr huv.symm
    let w : ℝ^2 := WithLp.toLp 2 ![-(d 1), d 0]
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hd
      ext i
      fin_cases i
      · have h := congrArg (fun z : ℝ^2 => z 1) h0
        simpa [w] using h
      · have h := congrArg (fun z : ℝ^2 => z 0) h0
        simp [w] at h
        exact h
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hwd : ⟪w, d⟫ = 0 := by
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_two, w]
      ring
    let δ : ℝ := r / (2 * ‖w‖)
    have hδ : 0 < δ := div_pos hr (by positivity)
    have hex : ∀ t ∈ Set.Ioo (-δ) δ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        ((1 - s) • (u + t • w) + s • (v + t • w)) ∈ (U ∪ V)ᶜ := by
      intro t ht
      let γ : ℝ → ℝ^2 := fun s => (1 - s) • (u + t • w) + s • (v + t • w)
      have hγc : Continuous γ := by fun_prop
      have hconn : IsConnected (γ '' Set.Icc 0 1) :=
        (isConnected_Icc zero_le_one).image γ hγc.continuousOn
      have htw : ‖t • w‖ < r := by
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |t| < δ := abs_lt.mpr ht
        have h1 : |t| * ‖w‖ < δ * ‖w‖ := mul_lt_mul_of_pos_right habs hw_pos
        have h2 : δ * ‖w‖ = r / 2 := by
          dsimp only [δ]
          field_simp [hw_pos.ne']
        linarith
      have h0U : γ 0 ∈ U := hbU (by
        rw [Metric.mem_ball, dist_eq_norm]
        simpa [γ] using htw)
      have h1V : γ 1 ∈ V := hbV (by
        rw [Metric.mem_ball, dist_eq_norm]
        simpa [γ] using htw)
      by_contra hall
      have hsub : γ '' Set.Icc 0 1 ⊆ U ∪ V := by
        rintro _ ⟨s, hs, rfl⟩
        by_contra hnot
        exact hall ⟨s, hs, hnot⟩
      obtain ⟨z, _, hzU, hzV⟩ := hconn.isPreconnected U V hU hV hsub
        ⟨γ 0, ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩, h0U⟩⟩
        ⟨γ 1, ⟨⟨1, Set.right_mem_Icc.mpr zero_le_one, rfl⟩, h1V⟩⟩
      exact Set.disjoint_left.mp hUV hzU hzV
    let φ : Set.Ioo (-δ) δ → ((U ∪ V)ᶜ : Set (ℝ^2)) := fun t =>
      ⟨(1 - Classical.choose (hex t.1 t.2)) • (u + t.1 • w) +
        Classical.choose (hex t.1 t.2) • (v + t.1 • w),
       (Classical.choose_spec (hex t.1 t.2)).2⟩
    have hφ_inj : Function.Injective φ := by
      intro t1 t2 h12
      have hval := congrArg Subtype.val h12
      have hinner : ∀ (t s : ℝ), ⟪((1 - s) • (u + t • w) + s • (v + t • w)) - u, w⟫ = t * ‖w‖ ^ 2 := by
        intro t s
        have hrew : (1 - s) • (u + t • w) + s • (v + t • w) - u = s • d + t • w := by
          dsimp only [d]
          module
        rw [hrew, inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm w d, hwd,
          mul_zero, zero_add, real_inner_self_eq_norm_sq]
        simp
      have heq := congrArg (fun z : ℝ^2 => ⟪z - u, w⟫) hval
      dsimp only [φ] at heq
      rw [hinner, hinner] at heq
      have hwnz : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
      exact Subtype.ext (mul_right_cancel₀ hwnz heq)
    have hIoo : #(Set.Ioo (-δ) δ) = #ℝ := by
      rw [Cardinal.mk_Ioo_real (by linarith), Cardinal.mk_real]
    rw [← hIoo]
    exact Cardinal.mk_le_of_injective hφ_inj

/-! ### 3. Counting separators and transfinite back-and-forth construction -/

private structure SepPair where
  U : Set (ℝ^2)
  V : Set (ℝ^2)
  hU : IsOpen U
  hV : IsOpen V
  hUne : U.Nonempty
  hVne : V.Nonempty
  hdisj : Disjoint U V

private lemma card_open_R2_le : #{U : Set (ℝ^2) // IsOpen U} ≤ #ℝ := by
  obtain ⟨B, hBc, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis (ℝ^2)
  let f : {U : Set (ℝ^2) // IsOpen U} → Set B := fun U => {b : B | (b : Set (ℝ^2)) ⊆ U.1}
  have hf : Function.Injective f := by
    intro U1 U2 h12
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      obtain ⟨b, hbB, hxb, hbsub⟩ := (hBbasis.isOpen_iff.mp U1.2) x hx
      have hmem : (⟨b, hbB⟩ : B) ∈ f U1 := hbsub
      rw [h12] at hmem
      exact hmem hxb
    · intro hx
      obtain ⟨b, hbB, hxb, hbsub⟩ := (hBbasis.isOpen_iff.mp U2.2) x hx
      have hmem : (⟨b, hbB⟩ : B) ∈ f U2 := hbsub
      rw [← h12] at hmem
      exact hmem hxb
  have hBle : #B ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hBc
  calc #{U : Set (ℝ^2) // IsOpen U}
      ≤ #(Set B) := Cardinal.mk_le_of_injective hf
    _ = 2 ^ #B := Cardinal.mk_set
    _ ≤ (2 : Cardinal) ^ ℵ₀ := Cardinal.power_le_power_left (by norm_num) hBle
    _ = 𝔠 := rfl
    _ = #ℝ := Cardinal.mk_real.symm

private lemma card_sepPair_le : #SepPair ≤ #ℝ := by
  let f : SepPair → {U : Set (ℝ^2) // IsOpen U} × {V : Set (ℝ^2) // IsOpen V} :=
    fun s => (⟨s.U, s.hU⟩, ⟨s.V, s.hV⟩)
  have hf : Function.Injective f := by
    rintro ⟨U1, V1, _, _, _, _, _⟩ ⟨U2, V2, _, _, _, _, _⟩ h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  calc #SepPair
      ≤ #({U : Set (ℝ^2) // IsOpen U} × {V : Set (ℝ^2) // IsOpen V}) :=
        Cardinal.mk_le_of_injective hf
    _ = #{U : Set (ℝ^2) // IsOpen U} * #{V : Set (ℝ^2) // IsOpen V} := by
        simp only [Cardinal.mk_prod, Cardinal.lift_id]
    _ ≤ #ℝ * #ℝ := mul_le_mul' card_open_R2_le card_open_R2_le
    _ = #ℝ := Cardinal.mul_eq_self aleph0_le_mk_real

private abbrev Req := {q : ℚ × ℚ // q.1 < q.2} × SepPair

private lemma nonempty_Req : Nonempty Req := by
  refine ⟨⟨⟨(0, 1), by norm_num⟩, ⟨{x : ℝ^2 | x 0 < 0}, {x : ℝ^2 | 0 < x 0}, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
  · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  · exact ⟨WithLp.toLp 2 ![-1, 0], by simp⟩
  · exact ⟨WithLp.toLp 2 ![1, 0], by simp⟩
  · rw [Set.disjoint_iff]
    intro x ⟨h1, h2⟩
    exact lt_asymm (show x 0 < 0 from h1) h2

private lemma card_Req_le : #Req ≤ #ℝ := by
  have hQ : #{q : ℚ × ℚ // q.1 < q.2} ≤ #ℝ := by
    calc #{q : ℚ × ℚ // q.1 < q.2}
        ≤ #(ℚ × ℚ) := Cardinal.mk_subtype_le _
      _ ≤ ℵ₀ := Cardinal.mk_le_aleph0
      _ ≤ #ℝ := aleph0_le_mk_real
  calc #Req = #{q : ℚ × ℚ // q.1 < q.2} * #SepPair := by
        simp only [Cardinal.mk_prod, Cardinal.lift_id]
    _ ≤ #ℝ * #ℝ := mul_le_mul' hQ card_sepPair_le
    _ = #ℝ := Cardinal.mul_eq_self aleph0_le_mk_real

private lemma exists_not_mem_of_card_lt {α : Type} {S T : Set α}
    (h : #T < #S) : ∃ x ∈ S, x ∉ T := by
  by_contra hall
  push Not at hall
  exact not_le_of_gt h (Cardinal.mk_le_mk_of_subset hall)

private lemma add1_card_lt {α : Type} {S : Set α} (a : α) (hS : #S < #ℝ) :
    #((insert a S : Set α)) < #ℝ := by
  have hle : #(insert a S : Set α) ≤ #S + 1 := by
    calc #(insert a S : Set α) = #(S ∪ {a} : Set α) := by rw [Set.union_singleton]
      _ ≤ #S + #({a} : Set α) := Cardinal.mk_union_le S {a}
      _ = #S + 1 := by simp
  exact lt_of_le_of_lt hle (Cardinal.add_lt_of_lt aleph0_le_mk_real hS
    (lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := 1)) aleph0_le_mk_real))

private lemma exists_stepExtend (d : ℝ) (c : ℝ^2) (req : Req)
    (UX : Set ℝ) (UY : Set (ℝ^2)) (hUX : #UX < #ℝ) (hUY : #UY < #ℝ) :
    ∃ L : List (ℝ × ℝ^2),
      (∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p = q) ∧
      (∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p = q) ∧
      (∀ p ∈ L, p.1 ∉ UX ∧ p.2 ∉ UY) ∧
      (∃ p ∈ L, p.1 ∈ Set.Ioo (req.1.1.1 : ℝ) (req.1.1.2 : ℝ) ∧
        p.2 ∈ (req.2.U ∪ req.2.V)ᶜ) ∧
      (d ∈ UX ∨ ∃ y, (d, y) ∈ L) ∧
      (c ∈ UY ∨ ∃ x, (x, c) ∈ L) := by
  have hpq : (req.1.1.1 : ℝ) < (req.1.1.2 : ℝ) := Rat.cast_lt.mpr req.1.2
  have hIoo_card : #(Set.Ioo (req.1.1.1 : ℝ) (req.1.1.2 : ℝ)) = #ℝ := by
    rw [Cardinal.mk_Ioo_real hpq, Cardinal.mk_real]
  have hSep_card : #((req.2.U ∪ req.2.V)ᶜ : Set (ℝ^2)) = #ℝ :=
    card_compl_union_eq_real req.2.U req.2.V req.2.hU req.2.hV req.2.hUne req.2.hVne req.2.hdisj
  obtain ⟨x1, hx1_Ioo, hx1_not⟩ :=
    exists_not_mem_of_card_lt (hUX.trans_eq hIoo_card.symm)
  obtain ⟨y1, hy1_Sep, hy1_not⟩ :=
    exists_not_mem_of_card_lt (hUY.trans_eq hSep_card.symm)
  have hL2 : ∃ L2 : List (ℝ × ℝ^2),
      (∀ p ∈ L2, ∀ q ∈ L2, p.1 = q.1 → p = q) ∧
      (∀ p ∈ L2, ∀ q ∈ L2, p.2 = q.2 → p = q) ∧
      (∀ p ∈ L2, p.1 ∉ UX ∧ p.2 ∉ UY) ∧
      ((x1, y1) ∈ L2) ∧
      (d ∈ UX ∨ ∃ y, (d, y) ∈ L2) ∧
      #((UX ∪ {x | ∃ y, (x, y) ∈ L2} : Set ℝ)) < #ℝ := by
    by_cases hd : d ∈ insert x1 UX
    · refine ⟨[(x1, y1)], ?_, ?_, ?_, by simp, ?_, ?_⟩
      · intro p hp q hq _; simp at hp hq; rw [hp, hq]
      · intro p hp q hq _; simp at hp hq; rw [hp, hq]
      · intro p hp; simp at hp; subst hp; exact ⟨hx1_not, hy1_not⟩
      · rcases hd with rfl | hd'
        · exact Or.inr ⟨y1, by simp⟩
        · exact Or.inl hd'
      · have heq : (UX ∪ {x | ∃ y, (x, y) ∈ [(x1, y1)]} : Set ℝ) = insert x1 UX := by
          ext x; simp [or_comm]
        rw [heq]; exact add1_card_lt x1 hUX
    · have hd_ne_x1 : d ≠ x1 := fun h => hd (Or.inl h)
      have hd_not : d ∉ UX := fun h => hd (Or.inr h)
      obtain ⟨y2, _, hy2_not⟩ :=
        exists_not_mem_of_card_lt (S := (Set.univ : Set (ℝ^2))) (T := insert y1 UY) (by
          rw [Cardinal.mk_univ, card_R2_eq_real]
          exact add1_card_lt y1 hUY)
      have hy2_ne_y1 : y2 ≠ y1 := fun h => hy2_not (Or.inl h)
      have hy2_not' : y2 ∉ UY := fun h => hy2_not (Or.inr h)
      refine ⟨[(d, y2), (x1, y1)], ?_, ?_, ?_, by simp, Or.inr ⟨y2, by simp⟩, ?_⟩
      · intro p hp q hq heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · rfl
        · exact absurd heq hd_ne_x1
        · exact absurd heq.symm hd_ne_x1
        · rfl
      · intro p hp q hq heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · rfl
        · exact absurd heq hy2_ne_y1
        · exact absurd heq.symm hy2_ne_y1
        · rfl
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hd_not, hy2_not'⟩
        · exact ⟨hx1_not, hy1_not⟩
      · have heq : (UX ∪ {x | ∃ y, (x, y) ∈ [(d, y2), (x1, y1)]} : Set ℝ) =
            insert d (insert x1 UX) := by
          ext x; simp [exists_or]; tauto
        rw [heq]; exact add1_card_lt d (add1_card_lt x1 hUX)
  obtain ⟨L2, hL2x, hL2y, hL2out, hL2_1, hL2_d, hUX2_lt⟩ := hL2
  by_cases hc : c ∈ (UY ∪ {y | ∃ x, (x, y) ∈ L2} : Set (ℝ^2))
  · refine ⟨L2, hL2x, hL2y, hL2out, ⟨(x1, y1), hL2_1, hx1_Ioo, hy1_Sep⟩, hL2_d, ?_⟩
    rcases hc with hc' | ⟨x, hx⟩
    · exact Or.inl hc'
    · exact Or.inr ⟨x, hx⟩
  · have hc_not : c ∉ UY := fun h => hc (Or.inl h)
    have hc_not_L2 : ∀ p ∈ L2, c ≠ p.2 := fun p hp h => hc (Or.inr ⟨p.1, h ▸ hp⟩)
    obtain ⟨x3, _, hx3_not⟩ :=
      exists_not_mem_of_card_lt (S := (Set.univ : Set ℝ))
        (T := UX ∪ {x | ∃ y, (x, y) ∈ L2}) (by
          rw [Cardinal.mk_univ]; exact hUX2_lt)
    have hx3_not' : x3 ∉ UX := fun h => hx3_not (Or.inl h)
    have hx3_not_L2 : ∀ p ∈ L2, x3 ≠ p.1 := fun p hp h => hx3_not (Or.inr ⟨p.2, h ▸ hp⟩)
    refine ⟨(x3, c) :: L2, ?_, ?_, ?_, ⟨(x1, y1), List.mem_cons_of_mem _ hL2_1, hx1_Ioo, hy1_Sep⟩,
      ?_, Or.inr ⟨x3, by simp⟩⟩
    · intro p hp q hq heq
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd heq (hx3_not_L2 q hq')
      · exact absurd heq.symm (hx3_not_L2 p hp')
      · exact hL2x p hp' q hq' heq
    · intro p hp q hq heq
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd heq (hc_not_L2 q hq')
      · exact absurd heq.symm (hc_not_L2 p hp')
      · exact hL2y p hp' q hq' heq
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hx3_not', hc_not⟩
      · exact hL2out p hp'
    · rcases hL2_d with hd' | ⟨y, hy⟩
      · exact Or.inl hd'
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy⟩

/--
There exists a connected bijection ℝ → ℝ^2 where the inverse is not connected,
proven in [mathoverflow/260589](https://mathoverflow.net/questions/260589) by user
[Gro-Tsen](https://mathoverflow.net/users/17064/gro-tsen).
-/
theorem mathoverflow_260589 :
    ∃ f : ℝ ≃ ℝ^2, IsConnectedMap f ∧ ¬ IsConnectedMap f.symm := by
  classical
  let I := (#ℝ).ord.ToType
  have hI_card : #I = #ℝ := by
    rw [← Ordinal.card_type (· < · : I → I → Prop), Ordinal.type_toType (#ℝ).ord, Cardinal.card_ord]
  have hI_lt : ∀ i : I, #{j : I // j < i} < #ℝ := by
    intro i
    have h1 : Ordinal.typein (α := I) (· < ·) i < (#ℝ).ord := Ordinal.typein_lt_self i
    have h2 : #{j : I // j < i} = (Ordinal.typein (α := I) (· < ·) i).card := by
      rw [Ordinal.card_typein]
    rw [h2]
    exact Cardinal.lt_ord.mp h1
  have hDom : Nonempty (I ≃ ℝ) := Cardinal.eq.mp hI_card
  have hCod : Nonempty (I ≃ ℝ^2) := Cardinal.eq.mp (hI_card.trans card_R2_eq_real.symm)
  obtain ⟨eDom⟩ := hDom
  obtain ⟨eCod⟩ := hCod
  have hReq_surj : ∃ g : I → Req, Function.Surjective g := by
    have hle : #Req ≤ #I := card_Req_le.trans (le_of_eq hI_card.symm)
    obtain ⟨emb⟩ := Cardinal.lift_mk_le.{0, 0, 0}.mp (by simpa only [Cardinal.lift_id] using hle)
    have : Nonempty Req := nonempty_Req
    exact ⟨Function.invFun emb, Function.invFun_surjective emb.injective⟩
  obtain ⟨eReq, heReq⟩ := hReq_surj
  let usedX (i : I) (prev : ∀ j : I, j < i → List (ℝ × ℝ^2)) : Set ℝ :=
    {x | ∃ (j : I) (hj : j < i) (y : ℝ^2), (x, y) ∈ prev j hj}
  let usedY (i : I) (prev : ∀ j : I, j < i → List (ℝ × ℝ^2)) : Set (ℝ^2) :=
    {y | ∃ (j : I) (hj : j < i) (x : ℝ), (x, y) ∈ prev j hj}
  have husedX_lt : ∀ (i : I) (prev : ∀ j : I, j < i → List (ℝ × ℝ^2)),
      #(usedX i prev) < #ℝ := by
    intro i prev
    let g : (Σ j : {j : I // j < i}, Fin (prev j.1 j.2).length) → ℝ :=
      fun p => ((prev p.1.1 p.1.2).get p.2).1
    have hsub : usedX i prev ⊆ Set.range g := by
      rintro x ⟨j, hj, y, hmem⟩
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
      exact ⟨⟨⟨j, hj⟩, k⟩, by dsimp only [g]; rw [hk]⟩
    calc #(usedX i prev)
        ≤ #(Set.range g) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #(Σ j : {j : I // j < i}, Fin (prev j.1 j.2).length) := Cardinal.mk_range_le
      _ = Cardinal.sum (fun j : {j : I // j < i} => #(Fin (prev j.1 j.2).length)) :=
          Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : {j : I // j < i} => (ℵ₀ : Cardinal)) := by
          refine Cardinal.sum_le_sum _ _ fun j => ?_
          exact le_of_lt Cardinal.mk_lt_aleph0
      _ = #{j : I // j < i} * ℵ₀ := by simp only [Cardinal.sum_const, Cardinal.lift_id]
      _ < #ℝ := Cardinal.mul_lt_of_lt aleph0_le_mk_real (hI_lt i) aleph0_lt_mk_real
  have husedY_lt : ∀ (i : I) (prev : ∀ j : I, j < i → List (ℝ × ℝ^2)),
      #(usedY i prev) < #ℝ := by
    intro i prev
    let g : (Σ j : {j : I // j < i}, Fin (prev j.1 j.2).length) → ℝ^2 :=
      fun p => ((prev p.1.1 p.1.2).get p.2).2
    have hsub : usedY i prev ⊆ Set.range g := by
      rintro y ⟨j, hj, x, hmem⟩
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
      exact ⟨⟨⟨j, hj⟩, k⟩, by dsimp only [g]; rw [hk]⟩
    calc #(usedY i prev)
        ≤ #(Set.range g) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #(Σ j : {j : I // j < i}, Fin (prev j.1 j.2).length) := Cardinal.mk_range_le
      _ = Cardinal.sum (fun j : {j : I // j < i} => #(Fin (prev j.1 j.2).length)) :=
          Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : {j : I // j < i} => (ℵ₀ : Cardinal)) := by
          refine Cardinal.sum_le_sum _ _ fun j => ?_
          exact le_of_lt Cardinal.mk_lt_aleph0
      _ = #{j : I // j < i} * ℵ₀ := by simp only [Cardinal.sum_const, Cardinal.lift_id]
      _ < #ℝ := Cardinal.mul_lt_of_lt aleph0_le_mk_real (hI_lt i) aleph0_lt_mk_real
  let stepBody : (i : I) → (∀ j : I, j < i → List (ℝ × ℝ^2)) → List (ℝ × ℝ^2) := fun i prev =>
    Classical.choose (exists_stepExtend (eDom i) (eCod i) (eReq i)
      (usedX i prev) (usedY i prev) (husedX_lt i prev) (husedY_lt i prev))
  let wfI : WellFounded (· < · : I → I → Prop) := wellFounded_lt
  let step : I → List (ℝ × ℝ^2) := wfI.fix stepBody
  have hstep_eq : ∀ i : I, step i = stepBody i (fun j _ => step j) :=
    fun i => WellFounded.fix_eq wfI stepBody i
  have hstep_props : ∀ i : I,
      (∀ p ∈ step i, ∀ q ∈ step i, p.1 = q.1 → p = q) ∧
      (∀ p ∈ step i, ∀ q ∈ step i, p.2 = q.2 → p = q) ∧
      (∀ p ∈ step i, ∀ j < i, ∀ q ∈ step j, p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∃ p ∈ step i, p.1 ∈ Set.Ioo ((eReq i).1.1.1 : ℝ) ((eReq i).1.1.2 : ℝ) ∧
        p.2 ∈ ((eReq i).2.U ∪ (eReq i).2.V)ᶜ) ∧
      (∃ j ≤ i, ∃ y, (eDom i, y) ∈ step j) ∧
      (∃ j ≤ i, ∃ x, (x, eCod i) ∈ step j) := by
    intro i
    have hst : step i = Classical.choose (exists_stepExtend (eDom i) (eCod i) (eReq i)
      (usedX i (fun j _ => step j)) (usedY i (fun j _ => step j))
      (husedX_lt i (fun j _ => step j)) (husedY_lt i (fun j _ => step j))) := hstep_eq i
    have hsp := Classical.choose_spec (exists_stepExtend (eDom i) (eCod i) (eReq i)
      (usedX i (fun j _ => step j)) (usedY i (fun j _ => step j))
      (husedX_lt i (fun j _ => step j)) (husedY_lt i (fun j _ => step j)))
    rw [← hst] at hsp
    obtain ⟨hx, hy, hout, hreq, hdom, hcod⟩ := hsp
    refine ⟨hx, hy, ?_, hreq, ?_, ?_⟩
    · intro p hp j hj q hq
      have hpo := hout p hp
      exact ⟨fun heq => hpo.1 ⟨j, hj, q.2, heq ▸ hq⟩,
             fun heq => hpo.2 ⟨j, hj, q.1, heq ▸ hq⟩⟩
    · rcases hdom with ⟨j, hj, y, hmem⟩ | ⟨y, hmem⟩
      · exact ⟨j, le_of_lt hj, y, hmem⟩
      · exact ⟨i, le_refl i, y, hmem⟩
    · rcases hcod with ⟨j, hj, x, hmem⟩ | ⟨x, hmem⟩
      · exact ⟨j, le_of_lt hj, x, hmem⟩
      · exact ⟨i, le_refl i, x, hmem⟩
  have htotal : ∀ x : ℝ, ∃ y : ℝ^2, ∃ i : I, (x, y) ∈ step i := by
    intro x
    obtain ⟨j, _, y, hy⟩ := (hstep_props (eDom.symm x)).2.2.2.2.1
    rw [eDom.apply_symm_apply] at hy
    exact ⟨y, j, hy⟩
  have hsurj : ∀ y : ℝ^2, ∃ x : ℝ, ∃ i : I, (x, y) ∈ step i := by
    intro y
    obtain ⟨j, _, x, hx⟩ := (hstep_props (eCod.symm y)).2.2.2.2.2
    rw [eCod.apply_symm_apply] at hx
    exact ⟨x, j, hx⟩
  have hfunc : ∀ {x y1 y2 i1 i2}, (x, y1) ∈ step i1 → (x, y2) ∈ step i2 → y1 = y2 := by
    intro x y1 y2 i1 i2 h1 h2
    rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
    · exact absurd rfl ((hstep_props i2).2.2.1 (x, y2) h2 i1 hlt (x, y1) h1).1
    · exact congrArg Prod.snd ((hstep_props i1).1 (x, y1) h1 (x, y2) h2 rfl)
    · exact absurd rfl ((hstep_props i1).2.2.1 (x, y1) h1 i2 hgt (x, y2) h2).1
  have hinj_rel : ∀ {x1 x2 y i1 i2}, (x1, y) ∈ step i1 → (x2, y) ∈ step i2 → x1 = x2 := by
    intro x1 x2 y i1 i2 h1 h2
    rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
    · exact absurd rfl ((hstep_props i2).2.2.1 (x2, y) h2 i1 hlt (x1, y) h1).2
    · exact congrArg Prod.fst ((hstep_props i1).2.1 (x1, y) h1 (x2, y) h2 rfl)
    · exact absurd rfl ((hstep_props i1).2.2.1 (x1, y) h1 i2 hgt (x2, y) h2).2
  let toFun : ℝ → ℝ^2 := fun x => Classical.choose (htotal x)
  let invFun : ℝ^2 → ℝ := fun y => Classical.choose (hsurj y)
  have htoFun_mem : ∀ x : ℝ, ∃ i : I, (x, toFun x) ∈ step i :=
    fun x => Classical.choose_spec (htotal x)
  have hinvFun_mem : ∀ y : ℝ^2, ∃ i : I, (invFun y, y) ∈ step i :=
    fun y => Classical.choose_spec (hsurj y)
  let f : ℝ ≃ ℝ^2 :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        obtain ⟨i1, h1⟩ := hinvFun_mem (toFun x)
        obtain ⟨i2, h2⟩ := htoFun_mem x
        exact hinj_rel h1 h2
      right_inv := fun y => by
        obtain ⟨i1, h1⟩ := htoFun_mem (invFun y)
        obtain ⟨i2, h2⟩ := hinvFun_mem y
        exact hfunc h1 h2 }
  refine ⟨f, ?_, not_isConnectedMap_symm f⟩
  intro s hs
  by_cases hsub : s.Subsingleton
  · obtain ⟨a, ha⟩ := hs.nonempty
    have hs_eq : s = {a} := Set.Subsingleton.eq_singleton_of_mem hsub ha
    rw [hs_eq, Set.image_singleton]
    exact isConnected_singleton
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨a, ha, b, hb, hab⟩ := hsub
    have hpair : ∃ u ∈ s, ∃ v ∈ s, u < v := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, ha, b, hb, h⟩
      · exact ⟨b, hb, a, ha, h⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hpair
    obtain ⟨p, hup, hpv⟩ := exists_rat_btwn huv
    obtain ⟨q, hpq, hqv⟩ := exists_rat_btwn hpv
    have hIoo_sub : Set.Ioo (p : ℝ) (q : ℝ) ⊆ s := by
      intro x hx
      have hord := hs.isPreconnected.ordConnected
      exact hord.out hu hv ⟨le_of_lt (hup.trans hx.1), le_of_lt (hx.2.trans hqv)⟩
    apply isConnected_of_meets_separators (f '' s) (hs.nonempty.image f)
    intro U V hUo hVo hUne hVne hUV
    let sp : SepPair := ⟨U, V, hUo, hVo, hUne, hVne, hUV⟩
    let req : Req := (⟨(p, q), Rat.cast_lt.mp hpq⟩, sp)
    obtain ⟨i, hi⟩ := heReq req
    obtain ⟨⟨x, y⟩, hmem, hxIoo, hySep⟩ := (hstep_props i).2.2.2.1
    rw [hi] at hxIoo hySep
    have hfx : f x = y := by
      obtain ⟨j, hj⟩ := htoFun_mem x
      exact hfunc hj hmem
    exact ⟨y, ⟨x, hIoo_sub hxIoo, hfx⟩, hySep⟩

end Mathoverflow235893
