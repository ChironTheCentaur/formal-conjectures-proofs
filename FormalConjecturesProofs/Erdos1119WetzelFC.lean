/-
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

Statements in `Erdos1119` are copied verbatim from
`google-deepmind/formal-conjectures` @ `3c015386985e` (Apache-2.0,
© The Formal Conjectures Authors): `FormalConjectures/ErdosProblems/1119.lean`.
-/
module

public import Mathlib

/-!
# Erdős Problem 1119: Erdős–Wetzel Theorem and CH Counterexample

Statements copied verbatim from `google-deepmind/formal-conjectures` @ `3c015386985e`
(`FormalConjectures/ErdosProblems/1119.lean`):

* `Erdos1119.erdos_1119.variants.erdos_wetzel` (Erdős [Er64g]),
* `Erdos1119.erdos_1119.variants.erdos_wetzel_ch` (Erdős [Er64g]).

*References:*
- [erdosproblems.com/1119](https://www.erdosproblems.com/1119)
- [Er64g] Erdős, P., *An interpolation problem associated with the continuum hypothesis*.
  Michigan Math. J. (1964), 9--10.
-/

@[expose] public section

open Cardinal Order
open scoped Cardinal Topology

namespace Erdos1119

/-! ### Part 1: Erdős–Wetzel theorem (`ℵ_ 1 < 𝔠`) -/

/-- Two distinct entire functions agree at only countably many points of `ℂ`. -/
private lemma countable_eq_of_differentiable_ne {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hfg : f ≠ g) :
    {z : ℂ | f z = g z}.Countable := by
  set S : Set ℂ := {z : ℂ | f z = g z}
  have hfA : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hgA : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hdisc : DiscreteTopology S := by
    refine discreteTopology_of_noAccPts fun z₀ _ hacc => hfg ?_
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = g z :=
      Filter.frequently_mem_iff_neBot.mpr hacc
    exact hfA.eq_of_frequently_eq hgA hfreq
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

/--
Erdős's theorem [Er64g], answering a question of Wetzel: if $\mathfrak{c} > \aleph_1$,
then every family of entire functions taking only countably many distinct values at each
point $z_0 \in \mathbb{C}$ is itself countable.
-/
theorem erdos_1119.variants.erdos_wetzel (h : ℵ_ 1 < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) :
    F.Countable := by
  have h₀ : (ℵ_ 1 : Cardinal.{0}) < (𝔠 : Cardinal.{0}) := by
    rwa [← Cardinal.aleph_one_lt_lift, Cardinal.lift_continuum]
  by_contra hF_nc
  have h_aleph1_le : (ℵ_ 1 : Cardinal.{0}) ≤ #F := by
    rw [Cardinal.aleph_one_le_iff]
    exact not_le.mp (fun hle => hF_nc (Cardinal.le_aleph0_iff_set_countable.mp hle))
  let I := (ℵ_ 1 : Cardinal.{0}).ord.ToType
  have hI_card : #I = ℵ_ 1 := by simp [I]
  have hI_le : #I ≤ #F := hI_card.symm ▸ h_aleph1_le
  obtain ⟨e⟩ : Nonempty (I ↪ F) := (Cardinal.le_def I F).mp hI_le
  let f : I → (ℂ → ℂ) := fun i => (e i).1
  have hf_mem : ∀ i : I, f i ∈ F := fun i => (e i).2
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let S : I × I → Set ℂ := fun p => if p.1 = p.2 then ∅ else {z : ℂ | f p.1 z = f p.2 z}
  have hS_count : ∀ p : I × I, #(S p) ≤ ℵ₀ := fun p => by
    rw [Cardinal.le_aleph0_iff_set_countable]
    by_cases hp : p.1 = p.2
    · simp [S, hp]
    · simp only [S, hp, ↓reduceIte]
      exact countable_eq_of_differentiable_ne (hF _ (hf_mem p.1)) (hF _ (hf_mem p.2))
        (fun heq => hp (hf_inj heq))
  let Z : Set ℂ := ⋃ p : I × I, S p
  have hZ_lt : #Z < #ℂ := by
    have hZ_le : #Z ≤ #(I × I) * ℵ₀ := by
      calc #Z ≤ #(I × I) * ⨆ p : I × I, #(S p) := Cardinal.mk_iUnion_le S
        _ ≤ #(I × I) * ℵ₀ := by
          gcongr
          exact ciSup_le' hS_count
    have hprod : #(I × I) * ℵ₀ = ℵ_ 1 := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, hI_card]
      have h1 : (ℵ_ 1 : Cardinal.{0}) * ℵ_ 1 = ℵ_ 1 :=
        Cardinal.mul_eq_self Cardinal.aleph0_lt_aleph_one.le
      rw [h1, Cardinal.mul_eq_max Cardinal.aleph0_lt_aleph_one.le le_rfl,
        max_eq_left Cardinal.aleph0_lt_aleph_one.le]
    calc #Z ≤ #(I × I) * ℵ₀ := hZ_le
      _ = ℵ_ 1 := hprod
      _ < 𝔠 := h₀
      _ = #ℂ := Cardinal.mk_complex.symm
  have hZ_ne : Z ≠ Set.univ := by
    intro hZ_univ
    rw [hZ_univ, Cardinal.mk_univ] at hZ_lt
    exact lt_irrefl _ hZ_lt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ ∉ Z := by
    by_contra hall
    push Not at hall
    exact hZ_ne (Set.eq_univ_iff_forall.mpr hall)
  let eval : I → {y : ℂ | ∃ g ∈ F, g z₀ = y} := fun i => ⟨f i z₀, f i, hf_mem i, rfl⟩
  have heval_inj : Function.Injective eval := fun i j hij => by
    by_contra hne
    have hfz : f i z₀ = f j z₀ := congrArg Subtype.val hij
    apply hz₀
    exact Set.mem_iUnion.mpr ⟨(i, j), by simp [S, hne, hfz]⟩
  have hI_le_val : #I ≤ #{y : ℂ | ∃ g ∈ F, g z₀ = y} := Cardinal.mk_le_of_injective heval_inj
  have hval_le : #{y : ℂ | ∃ g ∈ F, g z₀ = y} ≤ ℵ₀ :=
    Cardinal.le_aleph0_iff_set_countable.mpr (hval z₀)
  have hle : (ℵ_ 1 : Cardinal.{0}) ≤ ℵ₀ := hI_card ▸ hI_le_val.trans hval_le
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

/-! ### Part 2: CH counterexample (`𝔠 = ℵ_ 1`) -/

/-- The countable dense set of Gaussian rationals in `ℂ`. -/
private def Qℂ : Set ℂ :=
  {w : ℂ | ∃ a b : ℚ, w = (a : ℂ) + (b : ℂ) * Complex.I}

private lemma countable_Qℂ : Qℂ.Countable := by
  have hEq : Qℂ = Set.range (fun p : ℚ × ℚ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    ext w
    simp [Qℂ, Prod.exists, eq_comm]
  rw [hEq]
  exact Set.countable_range _

/-- Every open ball in `ℂ` contains a Gaussian rational distinct from any prescribed point. -/
private lemma exists_mem_Qℂ_ball_ne (center : ℂ) {δ : ℝ} (hδ : 0 < δ) (forbid : ℂ) :
    ∃ q ∈ Qℂ, ‖q - center‖ < δ ∧ q ≠ forbid := by
  set ε : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨a₁, ha₁_lt, ha₁_gt⟩ := exists_rat_btwn (sub_lt_self center.re hε)
  obtain ⟨a₂, ha₂_lt, ha₂_gt⟩ := exists_rat_btwn (lt_add_of_pos_right center.re hε)
  obtain ⟨b, hb_lt, hb_gt⟩ := exists_rat_btwn (show center.im - ε < center.im + ε by linarith)
  let q₁ : ℂ := (a₁ : ℂ) + (b : ℂ) * Complex.I
  let q₂ : ℂ := (a₂ : ℂ) + (b : ℂ) * Complex.I
  have hq₁_mem : q₁ ∈ Qℂ := ⟨a₁, b, rfl⟩
  have hq₂_mem : q₂ ∈ Qℂ := ⟨a₂, b, rfl⟩
  have hq_norm : ∀ a : ℚ, center.re - ε < (a : ℝ) → (a : ℝ) < center.re + ε →
      ‖((a : ℂ) + (b : ℂ) * Complex.I) - center‖ < δ := fun a haL haR => by
    set z : ℂ := ((a : ℂ) + (b : ℂ) * Complex.I) - center
    have hz_re : |z.re| < ε := by
      rw [abs_lt]
      have : z.re = (a : ℝ) - center.re := by simp [z]
      rw [this]
      constructor <;> linarith
    have hz_im : |z.im| < ε := by
      rw [abs_lt]
      have : z.im = (b : ℝ) - center.im := by simp [z]
      rw [this]
      constructor <;> linarith
    have hz_decomp : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [← hz_decomp]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ < ε + ε := add_lt_add hz_re hz_im
      _ < δ := by dsimp [ε]; linarith
  have hq₁_norm : ‖q₁ - center‖ < δ := hq_norm a₁ ha₁_lt (ha₁_gt.trans (by linarith))
  have hq₂_norm : ‖q₂ - center‖ < δ := hq_norm a₂ (by linarith) ha₂_gt
  have hne12 : q₁ ≠ q₂ := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [q₁, q₂] at hre
    subst hre
    linarith
  by_cases h1 : q₁ = forbid
  · exact ⟨q₂, hq₂_mem, hq₂_norm, fun h2 => hne12 (h1.trans h2.symm)⟩
  · exact ⟨q₁, hq₁_mem, hq₁_norm, h1⟩

/-- Given a countable set `S ⊆ ℂ` and a countable family `G` of functions `ℂ → ℂ`,
there exists an entire function taking Gaussian-rational values on `S` and distinct
from every member of `G`. -/
private lemma exists_entire_rat_on_countable_ne (S : Set ℂ) (hS : S.Countable)
    (G : Set (ℂ → ℂ)) (hG : G.Countable) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ u ∈ S, f u ∈ Qℂ) ∧ (∀ h ∈ G, f ≠ h) := by
  -- Step 1: Extend `S` to a countably infinite set and enumerate it injectively by `w : ℕ → ℂ`.
  let S' : Set ℂ := S ∪ Set.range (fun n : ℕ => (n : ℂ))
  have hS'_count : S'.Countable := hS.union (Set.countable_range _)
  have hS'_inf : S'.Infinite :=
    (Set.infinite_range_of_injective Nat.cast_injective).mono Set.subset_union_right
  have : Countable S' := Set.countable_coe_iff.mpr hS'_count
  have : Infinite S' := Set.infinite_coe_iff.mpr hS'_inf
  have hS'_card : #S' = #ℕ := by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_nat]
  obtain ⟨eS⟩ : Nonempty (ℕ ≃ S') := Cardinal.eq.mp hS'_card.symm
  let w : ℕ → ℂ := fun n => (eS n).1
  have hw_inj : Function.Injective w := Subtype.val_injective.comp eS.injective
  have hS_sub : ∀ u ∈ S, ∃ n : ℕ, w n = u := fun u hu =>
    ⟨eS.symm ⟨u, Or.inl hu⟩, by simp [w]⟩
  -- Step 2: Enumerate `G` (possibly empty) by `g : ℕ → (ℂ → ℂ)`.
  have hg_ex : ∃ g : ℕ → (ℂ → ℂ), ∀ h ∈ G, ∃ n : ℕ, g n = h := by
    by_cases hGne : G.Nonempty
    · obtain ⟨g, hg⟩ := hG.exists_eq_range hGne
      exact ⟨g, fun h hh => by rw [hg] at hh; exact hh⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hGne
      exact ⟨fun _ _ => 0, fun h hh => by simp [hGne] at hh⟩
  obtain ⟨g, hg_surj⟩ := hg_ex
  -- Step 3: Monic interpolation polynomials `P n` and uniform bounds `B n`.
  let P : ℕ → ℂ → ℂ := fun n z => ∏ j ∈ Finset.range n, (z - w j)
  let B : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, ((n : ℝ) + ‖w j‖ + 1)
  have hB_pos : ∀ n : ℕ, 0 < B n := fun n =>
    Finset.prod_pos fun j _ => by positivity
  have hP_ne : ∀ n : ℕ, P n (w n) ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun heq => (Finset.mem_range.mp hj).ne (hw_inj heq).symm
  have hP_zero : ∀ m n : ℕ, n < m → P m (w n) = 0 := fun m n hnm =>
    Finset.prod_eq_zero (Finset.mem_range.mpr hnm) (sub_self (w n))
  have hP_diff : ∀ n : ℕ, Differentiable ℂ (P n) := fun n => by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      have hEq : P (n + 1) = fun z => P n z * (z - w n) := by
        ext z
        simp [P, Finset.prod_range_succ]
      rw [hEq]
      exact ih.mul (differentiable_id.sub (differentiable_const (w n)))
  have hP_bound : ∀ (n : ℕ) (R : ℝ) (z : ℂ), ‖z‖ ≤ R → 0 ≤ R →
      ‖P n z‖ ≤ ∏ j ∈ Finset.range n, (R + ‖w j‖ + 1) := fun n R z hz hR => by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [show P (n + 1) z = P n z * (z - w n) by simp [P, Finset.prod_range_succ],
        norm_mul, Finset.prod_range_succ]
      refine mul_le_mul ih ?_ (norm_nonneg _) (Finset.prod_nonneg fun j _ => by positivity)
      calc ‖z - w n‖ ≤ ‖z‖ + ‖w n‖ := norm_sub_le z (w n)
        _ ≤ R + ‖w n‖ + 1 := by linarith
  -- Step 4: Choose coefficients `c : ℕ → ℂ` recursively.
  let chooseCoeff : (n : ℕ) → ((k : ℕ) → k < n → ℂ) → ℂ := fun n prev =>
    let S_prev : ℂ := ∑ k ∈ Finset.range n, (if hk : k < n then prev k hk else 0) * P k (w n)
    let δ : ℝ := ‖P n (w n)‖ / ((2 : ℝ) ^ n * B n)
    have hδ : 0 < δ :=
      div_pos (norm_pos_iff.mpr (hP_ne n)) (mul_pos (by positivity) (hB_pos n))
    let q : ℂ := Classical.choose (exists_mem_Qℂ_ball_ne S_prev hδ (g n (w n)))
    (q - S_prev) / P n (w n)
  let c : ℕ → ℂ := WellFounded.fix Nat.lt_wfRel.wf chooseCoeff
  have hc_prop : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), c k * P k (w n)) ∈ Qℂ ∧
      (∑ k ∈ Finset.range (n + 1), c k * P k (w n)) ≠ g n (w n) ∧
      ‖c n‖ ≤ 1 / ((2 : ℝ) ^ n * B n) := fun n => by
    have hfix : c n = chooseCoeff n (fun k _ => c k) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf chooseCoeff n
    set S_prev_raw : ℂ :=
      ∑ k ∈ Finset.range n, (if hk : k < n then c k else 0) * P k (w n)
    have hS_prev : S_prev_raw = ∑ k ∈ Finset.range n, c k * P k (w n) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [Finset.mem_range.mp hk]
    set δ : ℝ := ‖P n (w n)‖ / ((2 : ℝ) ^ n * B n)
    have hδ : 0 < δ :=
      div_pos (norm_pos_iff.mpr (hP_ne n)) (mul_pos (by positivity) (hB_pos n))
    set q : ℂ := Classical.choose (exists_mem_Qℂ_ball_ne S_prev_raw hδ (g n (w n)))
    obtain ⟨hq_mem, hq_norm, hq_ne⟩ :=
      Classical.choose_spec (exists_mem_Qℂ_ball_ne S_prev_raw hδ (g n (w n)))
    have hcn : c n = (q - S_prev_raw) / P n (w n) := hfix
    have hsum : ∑ k ∈ Finset.range (n + 1), c k * P k (w n) = q := by
      rw [Finset.sum_range_succ, ← hS_prev, hcn, div_mul_cancel₀ _ (hP_ne n), add_sub_cancel]
    refine ⟨hsum ▸ hq_mem, hsum ▸ hq_ne, ?_⟩
    rw [hcn, norm_div]
    have hP_pos : 0 < ‖P n (w n)‖ := norm_pos_iff.mpr (hP_ne n)
    rw [div_le_iff₀ hP_pos]
    calc ‖q - S_prev_raw‖ ≤ δ := hq_norm.le
      _ = 1 / ((2 : ℝ) ^ n * B n) * ‖P n (w n)‖ := by
        simp [δ, div_eq_mul_inv, mul_comm]
  -- Step 5: Define `f` as the series and verify entirety, values on `S`, and avoidance of `G`.
  let f : ℂ → ℂ := fun z => ∑' n : ℕ, c n * P n z
  have hf_val : ∀ n : ℕ, f (w n) = ∑ k ∈ Finset.range (n + 1), c k * P k (w n) := fun n => by
    refine tsum_eq_sum fun m hm => ?_
    have hnm : n < m := by
      rw [Finset.mem_range] at hm
      omega
    rw [hP_zero m n hnm, mul_zero]
  have hf_diff : Differentiable ℂ f := fun z₀ => by
    let R : ℕ := Nat.floor ‖z₀‖ + 1
    have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) (R : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right]
      simp only [R, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one ‖z₀‖
    let u : ℕ → ℝ := fun n =>
      if n < R then ‖c n‖ * ∏ j ∈ Finset.range n, ((R : ℝ) + ‖w j‖ + 1) else (1 / 2 : ℝ) ^ n
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff R]
      have htail : (fun n => u (n + R)) = (fun n => (1 / 2 : ℝ) ^ (n + R)) := by
        ext n
        have hnot : ¬ (n + R < R) := by omega
        simp [u, hnot]
      rw [htail, summable_nat_add_iff R]
      exact summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hdiffOn : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (R : ℝ)) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hu_sum
        (fun n => ((differentiable_const (c n)).mul (hP_diff n)).differentiableOn)
        Metric.isOpen_ball fun n z hz => ?_
      rw [Metric.mem_ball, dist_zero_right] at hz
      by_cases hn : n < R
      · simp only [u, hn, ↓reduceIte, norm_mul]
        exact mul_le_mul_of_nonneg_left (hP_bound n (R : ℝ) z hz.le (Nat.cast_nonneg R))
          (norm_nonneg _)
      · simp only [u, hn, ↓reduceIte, norm_mul]
        have hRn : (R : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hn)
        have hP_le : ‖P n z‖ ≤ B n :=
          hP_bound n (n : ℝ) z (hz.le.trans hRn) (Nat.cast_nonneg n)
        have hc_le : ‖c n‖ ≤ 1 / ((2 : ℝ) ^ n * B n) := (hc_prop n).2.2
        calc ‖c n‖ * ‖P n z‖
            ≤ (1 / ((2 : ℝ) ^ n * B n)) * B n :=
              mul_le_mul hc_le hP_le (norm_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) ^ n := by
              have hBne : B n ≠ 0 := (hB_pos n).ne'
              rw [one_div_pow]
              field_simp [hBne]
    exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_mem)
  refine ⟨f, hf_diff, fun u hu => ?_, fun h hh => ?_⟩
  · obtain ⟨n, rfl⟩ := hS_sub u hu
    rw [hf_val n]
    exact (hc_prop n).1
  · obtain ⟨n, rfl⟩ := hg_surj h hh
    intro heq
    have hpt : f (w n) = g n (w n) := congrFun heq (w n)
    rw [hf_val n] at hpt
    exact (hc_prop n).2.1 hpt

/--
Erdős [Er64g] also showed that the previous statement fails under the continuum
hypothesis: if $\mathfrak{c} = \aleph_1$, then there is an **uncountable** family of
entire functions taking only countably many distinct values at each point
$z_0 \in \mathbb{C}$.
-/
theorem erdos_1119.variants.erdos_wetzel_ch (h : 𝔠 = ℵ_ 1) :
    ∃ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) ∧
      (∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) ∧
      ¬ F.Countable := by
  have h₀ : (𝔠 : Cardinal.{0}) = (ℵ_ 1 : Cardinal.{0}) := by
    rwa [← Cardinal.lift_eq_aleph_one, Cardinal.lift_continuum]
  let I := (ℵ_ 1 : Cardinal.{0}).ord.ToType
  have hI_card : #I = ℵ_ 1 := by simp [I]
  have hI_Iio_countable : ∀ α : I, (Set.Iio α).Countable := fun α => by
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
    have hlt : #(Set.Iio α) < #I := Cardinal.mk_Iio_lt α (by simp [I])
    rwa [hI_card] at hlt
  have hI_Iic_countable : ∀ α : I, (Set.Iic α).Countable := fun α => by
    have hEq : Set.Iic α = insert α (Set.Iio α) := by
      ext x
      simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio]
      rw [le_iff_lt_or_eq, or_comm]
    rw [hEq]
    exact (hI_Iio_countable α).insert α
  have hI_eq_C : #I = #ℂ := by
    rw [hI_card, Cardinal.mk_complex, h₀]
  obtain ⟨z⟩ : Nonempty (I ≃ ℂ) := Cardinal.eq.mp hI_eq_C
  -- Transfinite recursion along `I` constructing `f_seq : I → (ℂ → ℂ)`.
  let step : (α : I) → ((β : I) → β < α → (ℂ → ℂ)) → (ℂ → ℂ) := fun α prev =>
    let S_α : Set ℂ := z '' Set.Iio α
    have hS_α : S_α.Countable := (hI_Iio_countable α).image z
    let G_α : Set (ℂ → ℂ) := Set.range (fun β : Set.Iio α => prev β.1 β.2)
    have : Countable (Set.Iio α) := Set.countable_coe_iff.mpr (hI_Iio_countable α)
    have hG_α : G_α.Countable := Set.countable_range _
    Classical.choose (exists_entire_rat_on_countable_ne S_α hS_α G_α hG_α)
  let f_seq : I → (ℂ → ℂ) := WellFounded.fix wellFounded_lt step
  have hf_spec : ∀ α : I,
      Differentiable ℂ (f_seq α) ∧
      (∀ β : I, β < α → f_seq α (z β) ∈ Qℂ) ∧
      (∀ β : I, β < α → f_seq α ≠ f_seq β) := fun α => by
    have hfix : f_seq α = step α (fun β _ => f_seq β) :=
      WellFounded.fix_eq wellFounded_lt step α
    let S_α : Set ℂ := z '' Set.Iio α
    have hS_α : S_α.Countable := (hI_Iio_countable α).image z
    let G_α : Set (ℂ → ℂ) := Set.range (fun β : Set.Iio α => f_seq β.1)
    have : Countable (Set.Iio α) := Set.countable_coe_iff.mpr (hI_Iio_countable α)
    have hG_α : G_α.Countable := Set.countable_range _
    have hfix' : f_seq α = Classical.choose (exists_entire_rat_on_countable_ne S_α hS_α G_α hG_α) :=
      hfix
    have hspec := Classical.choose_spec (exists_entire_rat_on_countable_ne S_α hS_α G_α hG_α)
    rw [← hfix'] at hspec
    refine ⟨hspec.1, fun β hβα => hspec.2.1 (z β) ⟨β, hβα, rfl⟩,
      fun β hβα => hspec.2.2 (f_seq β) ⟨⟨β, hβα⟩, rfl⟩⟩
  have hf_inj : Function.Injective f_seq := fun α β heq => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hf_spec β).2.2 α hlt heq.symm
    · exact (hf_spec α).2.2 β hgt heq
  refine ⟨Set.range f_seq, ?_, ?_, ?_⟩
  · rintro _ ⟨α, rfl⟩
    exact (hf_spec α).1
  · intro z₀
    set β : I := z.symm z₀
    have hzβ : z β = z₀ := z.apply_symm_apply z₀
    have hsub : {y : ℂ | ∃ f ∈ Set.range f_seq, f z₀ = y} ⊆
        Qℂ ∪ (fun α : I => f_seq α z₀) '' Set.Iic β := by
      rintro y ⟨_, ⟨α, rfl⟩, rfl⟩
      by_cases hle : α ≤ β
      · exact Or.inr ⟨α, hle, rfl⟩
      · left
        have hlt : β < α := not_le.mp hle
        rw [← hzβ]
        exact (hf_spec α).2.1 β hlt
    exact (countable_Qℂ.union ((hI_Iic_countable β).image _)).mono hsub
  · intro hcount
    have hI_le : #I ≤ #(Set.range f_seq) :=
      Cardinal.mk_le_of_injective (f := Set.rangeFactorization f_seq) fun a b hab =>
        hf_inj (congrArg Subtype.val hab)
    have hle : (ℵ_ 1 : Cardinal.{0}) ≤ ℵ₀ :=
      hI_card ▸ hI_le.trans (Cardinal.le_aleph0_iff_set_countable.mpr hcount)
    exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

end Erdos1119
