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
-/
module

public import FormalConjecturesProofs.Cramer1936Variance.LocalZeros
public import FormalConjecturesProofs.Cramer1936Variance.Rect
public import FormalConjecturesProofs.Cramer1936Variance.Kernel

/-!
# Cramér (1936) prime gaps, Layer B: the truncated explicit formula

Fix Landau data (`TileData`) for every integer `k`, centered at height `k + 1/16`. A height
`ht k ∈ [k - 1/2, k - 3/8]` is chosen at distance `≥ 1/(16 (N + 1))` from the ordinates of the
`N` zeros of the two neighbouring disks (`exists_far_point`, a pigeonhole argument). Tile `k` is
the rectangle `[1/4, 2] × [ht k, ht (k + 1)]`.

Under the Riemann hypothesis every zero in a tile lies on `Re s = 1/2`, strictly inside. With
`F(s) = G(s) x^s w(s)`, `G = -ζ'/ζ`, the residue theorem on tile `k` reads (`rectInt_tile`)

  `∮ F = 2πi ([k = 0] x w(1) - ∑_{ρ in tile k} m_ρ x^ρ w(ρ))`,

because on the tile `F = x w(1)/(s - 1) - ∑ m_ρ x^ρ w(ρ)/(s - ρ) + Q` with `Q` holomorphic
(`dslope`). Stacking the tiles `k ∈ [-K, K)` (`explicit_formula`) moves the line `Re s = 2` to
`Re s = 1/4` up to the zero sum and two horizontal edges. `norm_Gz_on_ht` and `norm_Gz_quarter`
bound `G` on those edges and on `Re s = 1/4`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Metric Set

namespace Cramer1936.LayerB

noncomputable section

/-- The center height of tile `k`. -/
def tc (k : ℤ) : ℝ := k + 1 / 16

/-- Landau data (`local_decomp`) at every height `k + 1/16`. -/
structure TileData where
  /-- the zeros in the disk -/
  S : ℤ → Finset ℂ
  /-- their multiplicities -/
  d : ℤ → ℂ → ℕ
  /-- the holomorphic remainder -/
  H : ℤ → ℂ → ℂ
  zero : ∀ k, ∀ ρ ∈ S k, zetaR ρ = 0 ∧ ρ ∈ closedBall (ctr (tc k)) (19 / 10)
  complete : ∀ k, ∀ z ∈ closedBall (ctr (tc k)) (19 / 10), zetaR z = 0 → z ∈ S k
  pos : ∀ k, ∀ ρ ∈ S k, 1 ≤ d k ρ
  count : ∀ k, (∑ ρ ∈ S k, (d k ρ : ℝ)) ≤ 200 * ell (tc k)
  diff : ∀ k, DifferentiableOn ℂ (H k) (ball (ctr (tc k)) (19 / 10))
  decomp : ∀ k, ∀ z ∈ ball (ctr (tc k)) (19 / 10), z ∉ S k →
    logDeriv zetaR z = (∑ ρ ∈ S k, (d k ρ : ℂ) / (z - ρ)) + H k z
  bound : ∀ k, ∀ z ∈ closedBall (ctr (tc k)) (37 / 20), ‖H k z‖ ≤ 10 ^ 7 * ell (tc k)

theorem nonempty_tileData : Nonempty TileData := by
  have h := fun k : ℤ => local_decomp (tc k)
  choose S d H h1 h2 h3 h4 h5 h6 h7 using h
  exact ⟨⟨S, d, H, h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- **Pigeonhole.** Some point of `[a, a + 1/8]` is far from every point of `A`. -/
lemma exists_far_point (A : Finset ℝ) (a : ℝ) :
    ∃ t, a ≤ t ∧ t ≤ a + 1 / 8 ∧ ∀ γ ∈ A, 1 / (16 * ((A.card : ℝ) + 1)) ≤ |t - γ| := by
  classical
  set N := A.card
  set ε : ℝ := 1 / (16 * ((N : ℝ) + 1)) with hε
  set cand : ℕ → ℝ := fun j => a + j / (8 * ((N : ℝ) + 1)) with hcand
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_contra hcon
  have hbad : ∀ j ∈ Finset.range (N + 1), ∃ γ ∈ A, |cand j - γ| < ε := by
    intro j hj
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hh
    apply hcon
    refine ⟨cand j, ?_, ?_, fun γ hγ => ?_⟩
    · simp only [cand]; have : 0 ≤ (j : ℝ) / (8 * ((N : ℝ) + 1)) := by positivity
      linarith
    · simp only [cand]
      have : (j : ℝ) / (8 * ((N : ℝ) + 1)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    · by_contra hlt
      exact hh ⟨γ, hγ, lt_of_not_ge hlt⟩
  choose! f hfA hfε using hbad
  obtain ⟨i, hi, j, hj, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp [N] : A.card < (Finset.range (N + 1)).card) (fun j hj => hfA j hj)
  have h1 := hfε i hi
  have h2 := hfε j hj
  rw [hfij] at h1
  have h3 : |cand i - cand j| < 2 * ε := by
    have := abs_sub_le (cand i) (f j) (cand j)
    rw [abs_sub_comm (f j) (cand j)] at this
    linarith
  have h4 : 1 / (8 * ((N : ℝ) + 1)) ≤ |cand i - cand j| := by
    have e : cand i - cand j = ((i : ℝ) - j) / (8 * ((N : ℝ) + 1)) := by
      simp only [cand]; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * ((N : ℝ) + 1))]
    have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    exact div_le_div_of_nonneg_right this (by positivity)
  have h5 : 2 * ε = 1 / (8 * ((N : ℝ) + 1)) := by rw [hε]; field_simp; ring
  linarith

variable (TD : TileData)

/-- The ordinates near height `k`. -/
def badSet (k : ℤ) : Finset ℝ := (TD.S (k - 1) ∪ TD.S k).image Complex.im

/-- The height `ht k ∈ [k - 1/2, k - 3/8]`. -/
def ht (k : ℤ) : ℝ := Classical.choose (exists_far_point (badSet TD k) (k - 1 / 2))

lemma ht_spec (k : ℤ) :
    (k : ℝ) - 1 / 2 ≤ ht TD k ∧ ht TD k ≤ (k : ℝ) - 1 / 2 + 1 / 8 ∧
      ∀ γ ∈ badSet TD k, 1 / (16 * (((badSet TD k).card : ℝ) + 1)) ≤ |ht TD k - γ| :=
  Classical.choose_spec (exists_far_point (badSet TD k) (k - 1 / 2))

lemma ht_ge (k : ℤ) : (k : ℝ) - 1 / 2 ≤ ht TD k := (ht_spec TD k).1

lemma ht_le (k : ℤ) : ht TD k ≤ (k : ℝ) - 3 / 8 := by
  have := (ht_spec TD k).2.1; linarith

lemma ht_lt_succ (k : ℤ) : ht TD k < ht TD (k + 1) := by
  have h1 := ht_le TD k
  have h2 := ht_ge TD (k + 1)
  push_cast at h2
  linarith

lemma ht_ne_zero (k : ℤ) : ht TD k ≠ 0 := by
  intro h
  have h1 := ht_ge TD k
  have h2 := ht_le TD k
  rw [h] at h1 h2
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

lemma mem_closedBall_tile {k : ℤ} {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 2)
    (h3 : (k : ℝ) - 1 / 2 ≤ s.im) (h4 : s.im ≤ (k : ℝ) + 5 / 8) :
    s ∈ closedBall (ctr (tc k)) (37 / 20) := by
  rw [mem_closedBall, dist_eq_norm]
  have hsq : ‖s - ctr (tc k)‖ ^ 2 ≤ (37 / 20) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, ctr_re, ctr_im, tc]
    nlinarith
  nlinarith [norm_nonneg (s - ctr (tc k))]

lemma closedBall_tile_subset (k : ℤ) :
    closedBall (ctr (tc k)) (37 / 20) ⊆ ball (ctr (tc k)) (19 / 10) :=
  closedBall_subset_ball (by norm_num)

lemma re_of_mem_S (hRH : RiemannHypothesis) {k : ℤ} {ρ : ℂ} (hρ : ρ ∈ TD.S k) :
    ρ.re = 1 / 2 := by
  obtain ⟨hz, hb⟩ := TD.zero k ρ hρ
  have := re_ge_of_mem_closedBall hb
  exact re_eq_half_of_zetaR_eq_zero hRH (by linarith) hz

lemma card_badSet_le (k : ℤ) :
    ((badSet TD k).card : ℝ) ≤ 200 * ell (tc (k - 1)) + 200 * ell (tc k) := by
  classical
  have hc : ∀ j, ((TD.S j).card : ℝ) ≤ 200 * ell (tc j) := by
    intro j
    refine le_trans ?_ (TD.count j)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast TD.pos j ρ hρ
  calc ((badSet TD k).card : ℝ) ≤ ((TD.S (k - 1) ∪ TD.S k).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ ≤ (TD.S (k - 1)).card + (TD.S k).card := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := add_le_add (hc _) (hc _)

lemma far_of_mem_S {k : ℤ} {ρ : ℂ} (hρ : ρ ∈ TD.S k) :
    1 / (16 * (((badSet TD k).card : ℝ) + 1)) ≤ |ht TD k - ρ.im| :=
  (ht_spec TD k).2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hρ))

lemma far_of_mem_S_succ {k : ℤ} {ρ : ℂ} (hρ : ρ ∈ TD.S k) :
    1 / (16 * (((badSet TD (k + 1)).card : ℝ) + 1)) ≤ |ht TD (k + 1) - ρ.im| := by
  refine (ht_spec TD (k + 1)).2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ ?_))
  simpa using hρ

lemma im_ne_ht {k : ℤ} {ρ : ℂ} (hρ : ρ ∈ TD.S k) : ρ.im ≠ ht TD k := by
  intro h
  have := far_of_mem_S TD hρ
  rw [h, sub_self, abs_zero] at this
  have : 0 < 1 / (16 * (((badSet TD k).card : ℝ) + 1)) := by positivity
  linarith

lemma im_ne_ht_succ {k : ℤ} {ρ : ℂ} (hρ : ρ ∈ TD.S k) : ρ.im ≠ ht TD (k + 1) := by
  intro h
  have := far_of_mem_S_succ TD hρ
  rw [h, sub_self, abs_zero] at this
  have : 0 < 1 / (16 * (((badSet TD (k + 1)).card : ℝ) + 1)) := by positivity
  linarith

/-! ### The residue theorem on one tile -/

/-- `Φ(s) = x^s w(s)`. -/
def Phi (x δ h : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s * wK δ h s

/-- The Perron integrand `G(s) x^s w(s)`. -/
def Fint (x δ h : ℝ) (s : ℂ) : ℂ := Gz s * Phi x δ h s

/-- The zeros strictly inside tile `k`. -/
def Zt (k : ℤ) : Finset ℂ :=
  (TD.S k).filter fun ρ => ht TD k < ρ.im ∧ ρ.im < ht TD (k + 1)

lemma differentiableAt_Phi {x δ h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Phi x δ h) s := by
  unfold Phi
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  exact (differentiableAt_id.const_cpow (Or.inl hx0)).mul (differentiableAt_wK δ h hh hs)

lemma differentiableOn_Phi {x δ h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    DifferentiableOn ℂ (Phi x δ h) {s : ℂ | 0 < s.re} := fun _ hs =>
  (differentiableAt_Phi hx hh hs).differentiableWithinAt

lemma differentiableOn_dslope_Phi {x δ h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) {p : ℂ} (hp : 0 < p.re) :
    DifferentiableOn ℂ (dslope (Phi x δ h) p) {s : ℂ | 0 < s.re} :=
  (differentiableOn_dslope ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp)).mpr
    (differentiableOn_Phi hx hh)

/-- **The residue theorem on tile `k`.** -/
theorem rectInt_tile (hRH : RiemannHypothesis) {x δ h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (k : ℤ) :
    rectInt (Fint x δ h) (((1 / 4 : ℝ) : ℂ) + ht TD k * I) (((2 : ℝ) : ℂ) + ht TD (k + 1) * I) =
      2 * Real.pi * I * ((if k = 0 then Phi x δ h 1 else 0) -
        ∑ ρ ∈ Zt TD k, (TD.d k ρ : ℂ) * Phi x δ h ρ) := by
  classical
  set z : ℂ := ((1 / 4 : ℝ) : ℂ) + ht TD k * I with hz_def
  set w : ℂ := ((2 : ℝ) : ℂ) + ht TD (k + 1) * I with hw_def
  have hzre : z.re = 1 / 4 := by simp [z]
  have hzim : z.im = ht TD k := by simp [z]
  have hwre : w.re = 2 := by simp [w]
  have hwim : w.im = ht TD (k + 1) := by simp [w]
  have hlt := ht_lt_succ TD k
  have hk1 := ht_ge TD k
  have hk2 := ht_le TD (k + 1)
  push_cast at hk2
  -- the closed tile
  set Tl : Set ℂ := uIcc z.re w.re ×ℂ uIcc z.im w.im with hTl
  have hTl_mem : ∀ s ∈ Tl, 1 / 4 ≤ s.re ∧ s.re ≤ 2 ∧ ht TD k ≤ s.im ∧ s.im ≤ ht TD (k + 1) := by
    intro s hs
    rw [hTl, mem_reProdIm, hzre, hwre, hzim, hwim, uIcc_of_le (by norm_num),
      uIcc_of_le hlt.le] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2⟩
  have hTl_ball : ∀ s ∈ Tl, s ∈ ball (ctr (tc k)) (19 / 10) ∧ 0 < s.re := by
    intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := hTl_mem s hs
    exact ⟨closedBall_tile_subset k (mem_closedBall_tile h1 h2 (by linarith) (by linarith)),
      by linarith⟩
  have hbdry_sub : rectBdry z w ⊆ Tl := by
    intro s hs
    rw [hTl, mem_reProdIm]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨h1, ?_⟩
      rcases h2 with h2 | h2 <;> rw [h2]
      · exact left_mem_uIcc
      · exact right_mem_uIcc
    · refine ⟨?_, h1⟩
      rcases h2 with h2 | h2 <;> rw [h2]
      · exact left_mem_uIcc
      · exact right_mem_uIcc
  have hbdry : ∀ s ∈ rectBdry z w, s ∉ TD.S k ∧ s ≠ 1 := by
    intro s hs
    have hedge : (s.im = ht TD k ∨ s.im = ht TD (k + 1)) ∨ (s.re = 1 / 4 ∨ s.re = 2) := by
      rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
      · left; rwa [hzim, hwim] at h2
      · right; rwa [hzre, hwre] at h2
    refine ⟨fun hsS => ?_, fun hs1 => ?_⟩
    · have hre := re_of_mem_S TD hRH hsS
      rcases hedge with (h | h) | (h | h)
      · exact im_ne_ht TD hsS h
      · exact im_ne_ht_succ TD hsS h
      · rw [hre] at h; norm_num at h
      · rw [hre] at h; norm_num at h
    · rw [hs1] at hedge
      simp only [one_im, one_re] at hedge
      rcases hedge with (h | h) | (h | h)
      · exact ht_ne_zero TD k h.symm
      · exact ht_ne_zero TD (k + 1) h.symm
      · norm_num at h
      · norm_num at h
  -- the holomorphic remainder
  set Q : ℂ → ℂ := fun s => dslope (Phi x δ h) 1 s -
    ∑ ρ ∈ TD.S k, (TD.d k ρ : ℂ) * dslope (Phi x δ h) ρ s - TD.H k s * Phi x δ h s with hQ_def
  have hS_re : ∀ ρ ∈ TD.S k, 0 < ρ.re := fun ρ hρ => by rw [re_of_mem_S TD hRH hρ]; norm_num
  have hQ_diff : DifferentiableOn ℂ Q Tl := by
    intro s hs
    obtain ⟨hsb, hsre⟩ := hTl_ball s hs
    have hV : {s : ℂ | 0 < s.re} ∈ nhds s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsre
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((((differentiableOn_dslope_Phi hx hh (by norm_num : (0 : ℝ) < (1 : ℂ).re))
      s hsre).differentiableAt hV).sub (DifferentiableAt.fun_sum fun ρ hρ => ?_)).sub ?_
    · exact (((differentiableOn_dslope_Phi hx hh (hS_re ρ hρ)) s hsre).differentiableAt
        hV).const_mul _
    · exact ((TD.diff k s hsb).differentiableAt (isOpen_ball.mem_nhds hsb)).mul
        (differentiableAt_Phi hx hh hsre)
  -- the decomposition on the boundary
  have hdec : EqOn (Fint x δ h) (fun s => Phi x δ h 1 * (s - 1)⁻¹ +
      ((∑ ρ ∈ TD.S k, (-((TD.d k ρ : ℂ) * Phi x δ h ρ)) * (s - ρ)⁻¹) + Q s))
      (rectBdry z w) := by
    intro s hs
    obtain ⟨hsS, hs1⟩ := hbdry s hs
    obtain ⟨hsb, _⟩ := hTl_ball s (hbdry_sub hs)
    have hlog := TD.decomp k s hsb hsS
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hsl : ∀ p : ℂ, s ≠ p →
        dslope (Phi x δ h) p s = (Phi x δ h s - Phi x δ h p) / (s - p) := fun p hp => by
      rw [dslope_of_ne _ hp, slope_def_field]
    have key : ∀ ρ ∈ TD.S k, (-((TD.d k ρ : ℂ) * Phi x δ h ρ)) * (s - ρ)⁻¹ -
        (TD.d k ρ : ℂ) * dslope (Phi x δ h) ρ s = -((TD.d k ρ : ℂ) / (s - ρ)) * Phi x δ h s := by
      intro ρ hρ
      have hsρ : s ≠ ρ := fun h => hsS (h ▸ hρ)
      have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
      rw [hsl ρ hsρ]
      field_simp
      ring
    have hsum : (∑ ρ ∈ TD.S k, (-((TD.d k ρ : ℂ) * Phi x δ h ρ)) * (s - ρ)⁻¹) -
        ∑ ρ ∈ TD.S k, (TD.d k ρ : ℂ) * dslope (Phi x δ h) ρ s =
        -(∑ ρ ∈ TD.S k, (TD.d k ρ : ℂ) / (s - ρ)) * Phi x δ h s := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl key]
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    simp only [Fint, Gz, hlog, hQ_def]
    rw [hsl 1 hs1]
    linear_combination (-1 : ℂ) * hsum
  -- linearity
  have hA : RectEdgeIntegrable (fun s => Phi x δ h 1 * (s - 1)⁻¹) z w := by
    refine rectEdgeIntegrable_of_continuousOn ?_
    exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
      fun s hs => sub_ne_zero.mpr (hbdry s hs).2)
  have hB_each : ∀ ρ ∈ TD.S k,
      RectEdgeIntegrable (fun s => (-((TD.d k ρ : ℂ) * Phi x δ h ρ)) * (s - ρ)⁻¹) z w := by
    intro ρ hρ
    refine rectEdgeIntegrable_of_continuousOn ?_
    exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
      fun s hs => sub_ne_zero.mpr fun h => (hbdry s hs).1 (h ▸ hρ))
  have hB : RectEdgeIntegrable
      (fun s => ∑ ρ ∈ TD.S k, (-((TD.d k ρ : ℂ) * Phi x δ h ρ)) * (s - ρ)⁻¹) z w :=
    RectEdgeIntegrable.finset_sum (TD.S k) hB_each
  have hQe : RectEdgeIntegrable Q z w :=
    rectEdgeIntegrable_of_continuousOn (hQ_diff.continuousOn.mono hbdry_sub)
  rw [rectInt_congr hdec, rectInt_add hA (hB.add hQe), rectInt_add hB hQe,
    rectInt_eq_zero hQ_diff, rectInt_const_mul,
    rectInt_finset_sum (TD.S k) _ hB_each]
  simp_rw [rectInt_const_mul]
  -- evaluate the elementary integrals
  have hone : rectInt (fun s => (s - 1)⁻¹) z w = if k = 0 then 2 * Real.pi * I else 0 := by
    split_ifs with hk0
    · subst hk0
      have h0 := ht_le TD 0
      have h1 := ht_ge TD (0 + 1)
      push_cast at h0 h1
      refine rectInt_inv_sub ?_ ?_ ?_ ?_ <;>
        simp only [hzre, hwre, hzim, hwim, one_re, one_im] <;> norm_num <;> linarith
    · refine rectInt_inv_sub_of_notMem fun hmem => ?_
      have := hTl_mem 1 hmem
      simp only [one_im] at this
      rcases lt_or_gt_of_ne hk0 with hk | hk
      · have : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast hk
        have h2 := ht_le TD (k + 1)
        push_cast at h2
        linarith [this]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [ht_ge TD k]
  have hzero : ∀ ρ ∈ TD.S k, rectInt (fun s => (s - ρ)⁻¹) z w =
      if ρ ∈ Zt TD k then 2 * Real.pi * I else 0 := by
    intro ρ hρ
    have hre := re_of_mem_S TD hRH hρ
    split_ifs with hZ
    · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hZ
      refine rectInt_inv_sub ?_ ?_ ?_ ?_ <;>
        simp only [hzre, hwre, hzim, hwim, hre] <;> norm_num <;> linarith
    · refine rectInt_inv_sub_of_notMem fun hmem => ?_
      obtain ⟨_, _, h3, h4⟩ := hTl_mem ρ hmem
      apply hZ
      refine Finset.mem_filter.mpr ⟨hρ, ?_, ?_⟩
      · exact lt_of_le_of_ne h3 (im_ne_ht TD hρ).symm
      · exact lt_of_le_of_ne h4 (im_ne_ht_succ TD hρ)
  rw [hone, Finset.sum_congr rfl fun ρ hρ => by rw [hzero ρ hρ]]
  have hfil : ∀ ρ ∈ TD.S k, (-((TD.d k ρ : ℂ) * Phi x δ h ρ)) *
      (if ρ ∈ Zt TD k then 2 * Real.pi * I else 0) =
      -(2 * Real.pi * I) * (if (ht TD k < ρ.im ∧ ρ.im < ht TD (k + 1))
        then (TD.d k ρ : ℂ) * Phi x δ h ρ else 0) := by
    intro ρ hρ
    have hiff : ρ ∈ Zt TD k ↔ (ht TD k < ρ.im ∧ ρ.im < ht TD (k + 1)) := by
      simp only [Zt, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hρ, h⟩⟩
    simp only [hiff]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hfil, ← Finset.mul_sum, Zt, Finset.sum_filter]
  split_ifs <;> ring

/-! ### Stacking the tiles -/

/-- The zero sum `∑_{|k| ≤ K} ∑_{ρ in tile k} m_ρ x^ρ w(ρ)`. -/
def Zsum (x δ h : ℝ) (K : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (2 * K), ∑ ρ ∈ Zt TD ((j : ℤ) - K), (TD.d ((j : ℤ) - K) ρ : ℂ) * Phi x δ h ρ

lemma continuous_Fint_vert (hRH : RiemannHypothesis) {x δ h σ : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1 / 2) (hσ2 : σ ≠ 1) :
    Continuous fun y : ℝ => Fint x δ h (σ + y * I) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hs1 : ((σ : ℂ) + y * I) ≠ 1 := by
    intro h; have := congr_arg Complex.re h; simp at this; exact hσ2 this
  have hz : zetaR ((σ : ℂ) + y * I) ≠ 0 := by
    intro h
    have := re_eq_half_of_zetaR_eq_zero hRH (by simpa using hσ) h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at this
    exact hσ1 this
  have hre : 0 < ((σ : ℂ) + y * I).re := by simpa using hσ
  have hc : ContinuousAt (Fint x δ h) ((σ : ℂ) + y * I) :=
    (continuousAt_Gz hs1 hz).mul (differentiableAt_Phi hx hh hre).continuousAt
  exact hc.comp (f := fun t : ℝ => (σ : ℂ) + t * I) (by fun_prop)

/-- **The truncated explicit formula** (exact): the line `Re s = 2` between heights `ht (-K)`
and `ht K` equals `2π (x w(1) - zero sum)` plus the line `Re s = 1/4` and two horizontal
edges. -/
theorem explicit_formula (hRH : RiemannHypothesis) {x δ h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {K : ℕ} (hK : 1 ≤ K) :
    ∫ y in (ht TD (-K))..(ht TD K), Fint x δ h (((2 : ℝ) : ℂ) + y * I) =
      2 * Real.pi * (Phi x δ h 1 - Zsum TD x δ h K) +
        I * ((∫ σ in (1 / 4 : ℝ)..2, Fint x δ h (σ + ht TD (-K) * I)) -
          ∫ σ in (1 / 4 : ℝ)..2, Fint x δ h (σ + ht TD K * I)) +
        ∫ y in (ht TD (-K))..(ht TD K), Fint x δ h (((1 / 4 : ℝ) : ℂ) + y * I) := by
  classical
  set a : ℕ → ℝ := fun j => ht TD ((j : ℤ) - K) with ha_def
  have ha_succ : ∀ j : ℕ, a (j + 1) = ht TD (((j : ℤ) - K) + 1) := by
    intro j; simp only [a]; congr 1; push_cast; ring
  have ha0 : a 0 = ht TD (-K) := by simp [a]
  have ha2K : a (2 * K) = ht TD K := by simp only [a]; congr 1; push_cast; ring
  have hR := continuous_Fint_vert hRH (δ := δ) (σ := 2) hx hh (by norm_num) (by norm_num)
    (by norm_num)
  have hL := continuous_Fint_vert hRH (δ := δ) (σ := 1 / 4) hx hh (by norm_num) (by norm_num)
    (by norm_num)
  have hstack := sum_rectInt_stack (Fint x δ h) (1 / 4) 2 a (2 * K)
    (fun j _ => hR.intervalIntegrable _ _) (fun j _ => hL.intervalIntegrable _ _)
  have htile : ∀ j ∈ Finset.range (2 * K),
      rectInt (Fint x δ h) (((1 / 4 : ℝ) : ℂ) + a j * I) (((2 : ℝ) : ℂ) + a (j + 1) * I) =
      2 * Real.pi * I * ((if ((j : ℤ) - K) = 0 then Phi x δ h 1 else 0) -
        ∑ ρ ∈ Zt TD ((j : ℤ) - K), (TD.d ((j : ℤ) - K) ρ : ℂ) * Phi x δ h ρ) := by
    intro j _
    rw [ha_succ]
    exact rectInt_tile TD hRH hx hh ((j : ℤ) - K)
  rw [Finset.sum_congr rfl htile, ← Finset.mul_sum, Finset.sum_sub_distrib] at hstack
  have hite : ∑ j ∈ Finset.range (2 * K), (if ((j : ℤ) - K) = 0 then Phi x δ h 1 else 0) =
      Phi x δ h 1 := by
    have : ∀ j ∈ Finset.range (2 * K), (if ((j : ℤ) - K) = 0 then Phi x δ h 1 else 0) =
        if j = K then Phi x δ h 1 else 0 := by
      intro j _
      congr 1
      apply propext
      constructor
      · intro h; omega
      · intro h; subst h; simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp [show K < 2 * K by omega]
  rw [hite, ha0, ha2K] at hstack
  have hZ : ∑ j ∈ Finset.range (2 * K), ∑ ρ ∈ Zt TD ((j : ℤ) - K),
      (TD.d ((j : ℤ) - K) ρ : ℂ) * Phi x δ h ρ = Zsum TD x δ h K := rfl
  rw [hZ] at hstack
  push_cast at hstack ⊢
  linear_combination (-I) * hstack.symm +
    ((∫ y in (ht TD (-K))..(ht TD K), Fint x δ h (2 + y * I)) -
      (∫ y in (ht TD (-K))..(ht TD K), Fint x δ h (1 / 4 + y * I)) -
      2 * Real.pi * (Phi x δ h 1 - Zsum TD x δ h K)) * Complex.I_sq

/-! ### `G` on the horizontal edges and on `Re s = 1/4` -/

/-- `G` on the horizontal line at height `ht k`. -/
theorem norm_Gz_on_ht {k : ℤ} {σ : ℝ} (h1 : 1 / 4 ≤ σ) (h2 : σ ≤ 2) :
    ‖Gz (σ + ht TD k * I)‖ ≤ 3 + 3200 * ell (tc k) *
      (200 * ell (tc (k - 1)) + 200 * ell (tc k) + 1) + 10 ^ 7 * ell (tc k) := by
  classical
  set s : ℂ := σ + ht TD k * I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = ht TD k := by simp [s]
  have hb : s ∈ closedBall (ctr (tc k)) (37 / 20) := by
    refine mem_closedBall_tile (by rw [hsre]; exact h1) (by rw [hsre]; exact h2) ?_ ?_ <;>
      rw [hsim]
    · exact ht_ge TD k
    · linarith [ht_le TD k]
  have hsS : s ∉ TD.S k := fun h => im_ne_ht TD h hsim
  have hlog := TD.decomp k s (closedBall_tile_subset k hb) hsS
  have hH := TD.bound k s hb
  set N : ℝ := ((badSet TD k).card : ℝ) with hN_def
  have hN : N ≤ 200 * ell (tc (k - 1)) + 200 * ell (tc k) := card_badSet_le TD k
  have hsum : ‖∑ ρ ∈ TD.S k, (TD.d k ρ : ℂ) / (s - ρ)‖ ≤ 3200 * ell (tc k) * (N + 1) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ρ ∈ TD.S k, ‖(TD.d k ρ : ℂ) / (s - ρ)‖ ≤ (TD.d k ρ : ℝ) * (16 * (N + 1)) := by
      intro ρ hρ
      have hfar := far_of_mem_S TD hρ
      rw [← hN_def] at hfar
      have hd : |ht TD k - ρ.im| ≤ ‖s - ρ‖ := by
        have := Complex.abs_im_le_norm (s - ρ)
        rwa [sub_im, hsim] at this
      have hpos : 0 < 1 / (16 * (N + 1)) := by positivity
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
      have : 1 ≤ 16 * (N + 1) * ‖s - ρ‖ := by
        rw [div_le_iff₀ (by positivity)] at hfar
        calc (1 : ℝ) ≤ |ht TD k - ρ.im| * (16 * (N + 1)) := hfar
          _ ≤ ‖s - ρ‖ * (16 * (N + 1)) := mul_le_mul_of_nonneg_right hd (by positivity)
          _ = 16 * (N + 1) * ‖s - ρ‖ := by ring
      have hd0 : (0 : ℝ) ≤ TD.d k ρ := by positivity
      nlinarith
    calc ∑ ρ ∈ TD.S k, ‖(TD.d k ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ TD.S k, (TD.d k ρ : ℝ) * (16 * (N + 1)) := Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ TD.S k, (TD.d k ρ : ℝ)) * (16 * (N + 1)) := by rw [Finset.sum_mul]
      _ ≤ 200 * ell (tc k) * (16 * (N + 1)) :=
          mul_le_mul_of_nonneg_right (TD.count k) (by positivity)
      _ = 3200 * ell (tc k) * (N + 1) := by ring
  have hinv : ‖(s - 1)⁻¹‖ ≤ 3 := by
    have him : |ht TD k| ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simpa [hsim] using this
    have h38 : (3 / 8 : ℝ) ≤ |ht TD k| := by
      rcases le_or_gt k 0 with hk | hk
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        rw [abs_of_neg (by linarith [ht_le TD k])]; linarith [ht_le TD k]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        rw [abs_of_pos (by linarith [ht_ge TD k])]; linarith [ht_ge TD k]
    rw [norm_inv]
    calc ‖s - 1‖⁻¹ ≤ (3 / 8)⁻¹ := inv_anti₀ (by norm_num) (h38.trans him)
      _ ≤ 3 := by norm_num
  have hell : 0 ≤ ell (tc k) := by linarith [one_le_ell (tc k)]
  unfold Gz
  rw [hlog, one_div]
  calc ‖(s - 1)⁻¹ - ((∑ ρ ∈ TD.S k, (TD.d k ρ : ℂ) / (s - ρ)) + TD.H k s)‖
      ≤ ‖(s - 1)⁻¹‖ + (‖∑ ρ ∈ TD.S k, (TD.d k ρ : ℂ) / (s - ρ)‖ + ‖TD.H k s‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 3 + (3200 * ell (tc k) * (N + 1) + 10 ^ 7 * ell (tc k)) := by gcongr
    _ ≤ 3 + 3200 * ell (tc k) * (200 * ell (tc (k - 1)) + 200 * ell (tc k) + 1) +
          10 ^ 7 * ell (tc k) := by nlinarith

/-- `G` on the line `Re s = 1/4` (under RH no zero is within `1/4`). -/
theorem norm_Gz_quarter (hRH : RiemannHypothesis) (y : ℝ) :
    ‖Gz (((1 / 4 : ℝ) : ℂ) + y * I)‖ ≤ 2 + (800 + 10 ^ 7) * ell (tc ⌊y + 1 / 2⌋) := by
  classical
  obtain ⟨TD⟩ := nonempty_tileData
  set k : ℤ := ⌊y + 1 / 2⌋
  set s : ℂ := ((1 / 4 : ℝ) : ℂ) + y * I
  have hsre : s.re = 1 / 4 := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hk1 : (k : ℝ) ≤ y + 1 / 2 := Int.floor_le _
  have hk2 : y + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hb : s ∈ closedBall (ctr (tc k)) (37 / 20) :=
    mem_closedBall_tile (by rw [hsre]) (by rw [hsre]; norm_num)
      (by rw [hsim]; linarith) (by rw [hsim]; linarith)
  have hsS : s ∉ TD.S k := by
    intro h
    have h' := re_of_mem_S TD hRH h
    rw [hsre] at h'
    norm_num at h'
  have hlog := TD.decomp k s (closedBall_tile_subset k hb) hsS
  have hH := TD.bound k s hb
  have hsum : ‖∑ ρ ∈ TD.S k, (TD.d k ρ : ℂ) / (s - ρ)‖ ≤ 800 * ell (tc k) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ρ ∈ TD.S k, ‖(TD.d k ρ : ℂ) / (s - ρ)‖ ≤ (TD.d k ρ : ℝ) * 4 := by
      intro ρ hρ
      have hre := re_of_mem_S TD hRH hρ
      have hd : (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
        have := Complex.abs_re_le_norm (s - ρ)
        rw [sub_re, hsre, hre] at this
        norm_num at this
        linarith
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
      have hd0 : (0 : ℝ) ≤ TD.d k ρ := by positivity
      nlinarith
    calc ∑ ρ ∈ TD.S k, ‖(TD.d k ρ : ℂ) / (s - ρ)‖
        ≤ ∑ ρ ∈ TD.S k, (TD.d k ρ : ℝ) * 4 := Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ TD.S k, (TD.d k ρ : ℝ)) * 4 := by rw [Finset.sum_mul]
      _ ≤ 200 * ell (tc k) * 4 := mul_le_mul_of_nonneg_right (TD.count k) (by norm_num)
      _ = 800 * ell (tc k) := by ring
  have hinv : ‖(s - 1)⁻¹‖ ≤ 2 := by
    have hre : (3 / 4 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [sub_re, hsre, one_re] at this
      norm_num at this
      linarith
    rw [norm_inv]
    calc ‖s - 1‖⁻¹ ≤ (3 / 4)⁻¹ := inv_anti₀ (by norm_num) hre
      _ ≤ 2 := by norm_num
  unfold Gz
  rw [hlog, one_div]
  calc ‖(s - 1)⁻¹ - ((∑ ρ ∈ TD.S k, (TD.d k ρ : ℂ) / (s - ρ)) + TD.H k s)‖
      ≤ ‖(s - 1)⁻¹‖ + (‖∑ ρ ∈ TD.S k, (TD.d k ρ : ℂ) / (s - ρ)‖ + ‖TD.H k s‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 2 + (800 * ell (tc k) + 10 ^ 7 * ell (tc k)) := by gcongr
    _ = 2 + (800 + 10 ^ 7) * ell (tc k) := by ring

end

end Cramer1936.LayerB
