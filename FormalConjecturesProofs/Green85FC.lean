module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Green85

private lemma ennreal_two_mul_le_add_sq (a b : ℝ≥0∞) :
    2 * a * b ≤ a * a + b * b := by
  by_cases ha : a = ⊤
  · subst ha
    by_cases hb : b = 0
    · simp [hb]
    · simp [ENNReal.top_mul hb]
  · by_cases hb : b = ⊤
    · subst hb
      by_cases ha0 : a = 0
      · simp [ha0]
      · simp
    · lift a to NNReal using ha
      lift b to NNReal using hb
      norm_cast
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private lemma exists_dyadic_band {K : ℕ} (hK : 1 ≤ K) {d : ℝ}
    (hd_low : (1 / 2 : ℝ) ^ K ≤ d) (hd_high : d ≤ 1) :
    ∃ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) ≤ d ∧ d ≤ (1 / 2 : ℝ) ^ k := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · simpa using hd_low
      · simpa using hd_high
    · by_cases hmid : (1 / 2 : ℝ) ^ m ≤ d
      · obtain ⟨k, hk_mem, hk_lo, hk_hi⟩ := ih (by omega) hmid
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk_mem)),
          hk_lo, hk_hi⟩
      · refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hd_low, le_of_not_ge hmid⟩

private lemma dyadic_count_props {α : ℝ} (hα0 : 0 < α) (hα8 : α < 1 / 8) :
    let K : ℕ := Nat.ceil (Real.log (4 / α) / Real.log 2)
    1 ≤ K ∧ (1 / 2 : ℝ) ^ K ≤ α / 4 ∧ (K : ℝ) ≤ 4 * Real.log (1 / α) := by
  intro K
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog2_gt069 : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h4α_gt : (32 : ℝ) < 4 / α := by
    rw [lt_div_iff₀ hα0]
    linarith
  have h4α_pos : 0 < 4 / α := by positivity
  have h1α_gt : (8 : ℝ) < 1 / α := by
    rw [lt_div_iff₀ hα0]
    linarith
  have h1α_pos : 0 < 1 / α := by positivity
  have hlog_4α_pos : 0 < Real.log (4 / α) := Real.log_pos (by linarith)
  have hdiv_pos : 0 < Real.log (4 / α) / Real.log 2 := div_pos hlog_4α_pos hlog2_pos
  have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
  have hK_pow : (1 / 2 : ℝ) ^ K ≤ α / 4 := by
    have h1 : Real.log (4 / α) / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : Real.log (4 / α) ≤ (K : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp h1
    have h3 : Real.log (4 / α) ≤ Real.log ((2 : ℝ) ^ K) := by
      rw [Real.log_pow]
      exact h2
    have h4 : 4 / α ≤ (2 : ℝ) ^ K := by
      have := Real.exp_le_exp.mpr h3
      rwa [Real.exp_log h4α_pos, Real.exp_log (by positivity)] at this
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
    simpa [one_div, inv_div] using h4
  have hK_le : (K : ℝ) ≤ 4 * Real.log (1 / α) := by
    have hceil : (K : ℝ) < Real.log (4 / α) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one hdiv_pos.le
    have hlog4 : Real.log (4 / α) = 2 * Real.log 2 + Real.log (1 / α) := by
      have h4eq : 4 / α = (2 : ℝ) ^ (2 : ℕ) * (1 / α) := by ring
      rw [h4eq, Real.log_mul (by positivity) h1α_pos.ne', Real.log_pow]
      norm_num
    have hlog1α_gt : 3 * Real.log 2 < Real.log (1 / α) := by
      have h8eq : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      have hlt : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log (1 / α) :=
        Real.log_lt_log (by positivity) (by linarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at hlt
    have hlog1α_gt2 : (2 : ℝ) < Real.log (1 / α) := by linarith
    have hdiv_eq : Real.log (4 / α) / Real.log 2 = 2 + Real.log (1 / α) / Real.log 2 := by
      rw [hlog4, add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
    have hdiv_bound : Real.log (1 / α) / Real.log 2 ≤ 2 * Real.log (1 / α) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    linarith
  exact ⟨hK_ge1, hK_pow, hK_le⟩

private lemma green_85_loose_aux {α : ℝ} (hα0 : 0 < α) (hα8 : α < 1 / 8)
    (A : Set (ℝ × ℝ)) (hA_open : IsOpen A) (hA_sub : A ⊆ Icc 0 1 ×ˢ Icc 0 1)
    (hα_eq : α = (volume A).toReal) :
    ∃ x₁ x₂ y₁ y₂,
      {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧
      (1 / 128 : ℝ) * α ^ 2 * (Real.log (1 / α))⁻¹ ≤ |x₁ - x₂| * |y₁ - y₂| := by
  let αe : ℝ≥0∞ := ENNReal.ofReal α
  have hvol_Icc : volume (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hA_fin : volume A ≠ ⊤ := by
    have hle : volume A ≤ volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := measure_mono hA_sub
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvol_Icc, mul_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hvolA : volume A = αe := by
    dsimp [αe]
    rw [hα_eq, ENNReal.ofReal_toReal hA_fin]
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  -- Horizontal slices B y = {x | (x, y) ∈ A} and measure g y = volume (B y)
  let B : ℝ → Set ℝ := fun y => {x : ℝ | (x, y) ∈ A}
  let g : ℝ → ℝ≥0∞ := fun y => volume (B y)
  have hB_meas : ∀ y, MeasurableSet (B y) := fun y =>
    (hA_open.preimage (continuous_id.prodMk continuous_const)).measurableSet
  have hB_empty_of_not_mem : ∀ {y : ℝ}, y ∉ Icc (0 : ℝ) 1 → B y = ∅ := by
    intro y hy
    ext x
    simp only [B, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hxy
    exact hy (hA_sub hxy).2
  have hg_zero : ∀ {y : ℝ}, y ∉ Icc (0 : ℝ) 1 → g y = 0 := by
    intro y hy
    simp [g, hB_empty_of_not_mem hy]
  -- Step 1: Fubini/Tonelli gives ∫⁻ y, g y = αe
  have hint_g : ∫⁻ y, g y = αe := by
    rw [← hvolA, Measure.volume_eq_prod, Measure.prod_apply_symm hA_meas]
    rfl
  have hint_g_Icc : ∫⁻ y in Icc (0 : ℝ) 1, g y = αe := by
    rw [← lintegral_indicator measurableSet_Icc]
    have hind : (Icc (0 : ℝ) 1).indicator g = g := by
      ext y
      by_cases hy : y ∈ Icc (0 : ℝ) 1
      · simp [hy]
      · simp [hy, hg_zero hy]
    rw [hind, hint_g]
  -- Step 2: Cauchy-Schwarz in ENNReal via 2 * αe * g y ≤ αe * αe + g y * g y
  have hCS : αe * αe ≤ ∫⁻ y, g y * g y := by
    have hpt : ∀ y : ℝ, 2 * αe * g y ≤ αe * αe + g y * g y :=
      fun y => ennreal_two_mul_le_add_sq αe (g y)
    have hle1 : ∫⁻ y in Icc (0 : ℝ) 1, 2 * αe * g y ≤
        ∫⁻ y in Icc (0 : ℝ) 1, (αe * αe + g y * g y) :=
      lintegral_mono hpt
    have h2αe_ne : 2 * αe ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    have hlhs : ∫⁻ y in Icc (0 : ℝ) 1, 2 * αe * g y = αe * αe + αe * αe := by
      rw [lintegral_const_mul' (2 * αe) g h2αe_ne, hint_g_Icc, two_mul, add_mul]
    have hrhs : ∫⁻ y in Icc (0 : ℝ) 1, (αe * αe + g y * g y) =
        αe * αe + ∫⁻ y in Icc (0 : ℝ) 1, g y * g y := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, hvol_Icc, mul_one]
    rw [hlhs, hrhs] at hle1
    have hαe2_ne : αe * αe ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hle2 : αe * αe ≤ ∫⁻ y in Icc (0 : ℝ) 1, g y * g y :=
      (ENNReal.add_le_add_iff_left hαe2_ne).mp hle1
    exact hle2.trans (setLIntegral_le_lintegral _ _)
  -- Step 3: 3D set T = {((x₁, x₂), y) | (x₁, y) ∈ A ∧ (x₂, y) ∈ A}
  let T : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2) ∈ A ∧ (q.1.2, q.2) ∈ A}
  have hT_open : IsOpen T :=
    (hA_open.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
      (hA_open.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hT_meas : MeasurableSet T := hT_open.measurableSet
  have hvolT : volume T = ∫⁻ y, g y * g y := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT_meas]
    congr 1
    ext y
    have hslice : (fun p : ℝ × ℝ => (p, y)) ⁻¹' T = B y ×ˢ B y := by
      ext ⟨x₁, x₂⟩
      simp [T, B]
    rw [hslice, Measure.volume_eq_prod, Measure.prod_prod]
  -- Step 4: Subtract the narrow diagonal strip Diag = {|x₁ - x₂| < α / 4}
  let Diag : Set (ℝ × ℝ) := {p | |p.1 - p.2| < α / 4}
  let S : Set (ℝ × ℝ) := {p | α / 4 ≤ |p.1 - p.2|}
  have hDiag_open : IsOpen Diag :=
    isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const
  have hDiag_meas : MeasurableSet Diag := hDiag_open.measurableSet
  have hS_closed : IsClosed S :=
    isClosed_le continuous_const (continuous_abs.comp (continuous_fst.sub continuous_snd))
  have hT_split : T ⊆ (T ∩ (Diag ×ˢ univ)) ∪ (T ∩ (S ×ˢ univ)) := by
    intro ⟨p, y⟩ hq
    rcases lt_or_ge |p.1 - p.2| (α / 4) with hlt | hge
    · exact Or.inl ⟨hq, hlt, trivial⟩
    · exact Or.inr ⟨hq, hge, trivial⟩
  have hT_diag_le : volume (T ∩ (Diag ×ˢ univ)) ≤ ENNReal.ofReal (α ^ 2 / 2) := by
    have hTD_meas : MeasurableSet (T ∩ (Diag ×ˢ univ)) :=
      hT_meas.inter (hDiag_meas.prod MeasurableSet.univ)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTD_meas]
    have hslice_bound : ∀ y : ℝ,
        volume ((fun p : ℝ × ℝ => (p, y)) ⁻¹' (T ∩ (Diag ×ˢ univ))) ≤
          ENNReal.ofReal (α / 2) * g y := by
      intro y
      have hset : (fun p : ℝ × ℝ => (p, y)) ⁻¹' (T ∩ (Diag ×ˢ univ)) = (B y ×ˢ B y) ∩ Diag := by
        ext ⟨x₁, x₂⟩
        simp [T, B, Diag]
      rw [hset, Measure.volume_eq_prod,
        Measure.prod_apply (((hB_meas y).prod (hB_meas y)).inter hDiag_meas)]
      have hinner : ∀ x₁ : ℝ,
          volume (Prod.mk x₁ ⁻¹' ((B y ×ˢ B y) ∩ Diag)) ≤
            (B y).indicator (fun _ => ENNReal.ofReal (α / 2)) x₁ := by
        intro x₁
        by_cases hx₁ : x₁ ∈ B y
        · rw [indicator_of_mem hx₁]
          have hsub : Prod.mk x₁ ⁻¹' ((B y ×ˢ B y) ∩ Diag) ⊆ Ioo (x₁ - α / 4) (x₁ + α / 4) := by
            intro x₂ hx₂
            have hdist : |x₁ - x₂| < α / 4 := hx₂.2
            rw [abs_sub_lt_iff] at hdist
            exact ⟨by linarith, by linarith⟩
          calc volume (Prod.mk x₁ ⁻¹' ((B y ×ˢ B y) ∩ Diag))
              ≤ volume (Ioo (x₁ - α / 4) (x₁ + α / 4)) := measure_mono hsub
            _ = ENNReal.ofReal ((x₁ + α / 4) - (x₁ - α / 4)) := Real.volume_Ioo
            _ = ENNReal.ofReal (α / 2) := by ring_nf
        · rw [indicator_of_notMem hx₁]
          have hempty : Prod.mk x₁ ⁻¹' ((B y ×ˢ B y) ∩ Diag) = ∅ := by
            ext x₂
            simp [hx₁]
          simp [hempty]
      calc ∫⁻ x₁, volume (Prod.mk x₁ ⁻¹' ((B y ×ˢ B y) ∩ Diag))
          ≤ ∫⁻ x₁, (B y).indicator (fun _ => ENNReal.ofReal (α / 2)) x₁ := lintegral_mono hinner
        _ = ENNReal.ofReal (α / 2) * volume (B y) := lintegral_indicator_const (hB_meas y) _
    calc ∫⁻ y, volume ((fun p : ℝ × ℝ => (p, y)) ⁻¹' (T ∩ (Diag ×ˢ univ)))
        ≤ ∫⁻ y, ENNReal.ofReal (α / 2) * g y := lintegral_mono hslice_bound
      _ = ENNReal.ofReal (α / 2) * ∫⁻ y, g y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (α / 2) * αe := by rw [hint_g]
      _ = ENNReal.ofReal (α ^ 2 / 2) := by
          dsimp [αe]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have hαe_sq_split : αe * αe = ENNReal.ofReal (α ^ 2 / 2) + ENNReal.ofReal (α ^ 2 / 2) := by
    dsimp [αe]
    rw [← ENNReal.ofReal_mul hα0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hTS_ge : ENNReal.ofReal (α ^ 2 / 2) ≤ volume (T ∩ (S ×ˢ univ)) := by
    have h1 : αe * αe ≤ volume (T ∩ (Diag ×ˢ univ)) + volume (T ∩ (S ×ˢ univ)) :=
      calc αe * αe
          ≤ volume T := hvolT ▸ hCS
        _ ≤ volume ((T ∩ (Diag ×ˢ univ)) ∪ (T ∩ (S ×ˢ univ))) := measure_mono hT_split
        _ ≤ volume (T ∩ (Diag ×ˢ univ)) + volume (T ∩ (S ×ˢ univ)) := measure_union_le _ _
    have h2 : ENNReal.ofReal (α ^ 2 / 2) + ENNReal.ofReal (α ^ 2 / 2) ≤
        ENNReal.ofReal (α ^ 2 / 2) + volume (T ∩ (S ×ˢ univ)) := by
      rw [← hαe_sq_split]
      exact h1.trans (add_le_add hT_diag_le le_rfl)
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h2
  -- Step 5 & 6: Dyadic partition of S into K bands and pigeonhole
  let K : ℕ := Nat.ceil (Real.log (4 / α) / Real.log 2)
  obtain ⟨hK_ge1, hK_pow, hK_le⟩ := dyadic_count_props hα0 hα8
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let D : ℕ → Set (ℝ × ℝ) := fun k =>
    {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ^ (k + 1) ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ (1 / 2 : ℝ) ^ k}
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k =>
    ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_Icc.preimage continuous_snd).inter
        ((isClosed_le continuous_const
            (continuous_abs.comp (continuous_fst.sub continuous_snd))).inter
          (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd))
            continuous_const)))).measurableSet
  have hTS_sub : T ∩ (S ×ˢ univ) ⊆ ⋃ k ∈ Finset.range K, (T ∩ (D k ×ˢ univ)) := by
    intro ⟨⟨x₁, x₂⟩, y⟩ ⟨hT, hS, _⟩
    have hx₁ : x₁ ∈ Icc (0 : ℝ) 1 := (hA_sub hT.1).1
    have hx₂ : x₂ ∈ Icc (0 : ℝ) 1 := (hA_sub hT.2).1
    have hdist_lo : (1 / 2 : ℝ) ^ K ≤ |x₁ - x₂| := hK_pow.trans hS
    have hdist_hi : |x₁ - x₂| ≤ 1 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
    obtain ⟨k, hk_mem, hk_lo, hk_hi⟩ := exists_dyadic_band hK_ge1 hdist_lo hdist_hi
    exact mem_biUnion hk_mem ⟨hT, ⟨hx₁, hx₂, hk_lo, hk_hi⟩, trivial⟩
  have hsum_ge : ENNReal.ofReal (α ^ 2 / 2) ≤
      ∑ k ∈ Finset.range K, volume (T ∩ (D k ×ˢ univ)) :=
    hTS_ge.trans ((measure_mono hTS_sub).trans (measure_biUnion_finset_le _ _))
  have hK_ne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨k, _hk_mem, hk_max⟩ :=
    Finset.exists_max_image (Finset.range K) (fun k => volume (T ∩ (D k ×ˢ univ))) hK_ne
  have hk_ge : ENNReal.ofReal (α ^ 2 / 2) ≤ (K : ℝ≥0∞) * volume (T ∩ (D k ×ˢ univ)) := by
    calc ENNReal.ofReal (α ^ 2 / 2)
        ≤ ∑ j ∈ Finset.range K, volume (T ∩ (D j ×ˢ univ)) := hsum_ge
      _ ≤ ∑ _j ∈ Finset.range K, volume (T ∩ (D k ×ˢ univ)) :=
          Finset.sum_le_sum (fun j hj => hk_max j hj)
      _ = (K : ℝ≥0∞) * volume (T ∩ (D k ×ˢ univ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Step 7: Measure bound on D k
  have hDk_vol : volume (D k) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
    let D' : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ |p.1 - p.2| ≤ (1 / 2 : ℝ) ^ k}
    have hD'_meas : MeasurableSet D' :=
      ((isClosed_Icc.preimage continuous_fst).inter
        (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_snd))
          continuous_const)).measurableSet
    have hD_sub_D' : D k ⊆ D' := fun p hp => ⟨hp.1, hp.2.2.2⟩
    calc volume (D k)
        ≤ volume D' := measure_mono hD_sub_D'
      _ = ∫⁻ x₁, volume (Prod.mk x₁ ⁻¹' D') := by
          rw [Measure.volume_eq_prod, Measure.prod_apply hD'_meas]
      _ ≤ ∫⁻ x₁, (Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k)) x₁ := by
          refine lintegral_mono fun x₁ => ?_
          by_cases hx₁ : x₁ ∈ Icc (0 : ℝ) 1
          · rw [indicator_of_mem hx₁]
            have hsub : Prod.mk x₁ ⁻¹' D' ⊆ Icc (x₁ - (1 / 2 : ℝ) ^ k) (x₁ + (1 / 2 : ℝ) ^ k) := by
              intro x₂ hx₂
              have hdist : |x₁ - x₂| ≤ (1 / 2 : ℝ) ^ k := hx₂.2
              rw [abs_sub_le_iff] at hdist
              exact ⟨by linarith, by linarith⟩
            calc volume (Prod.mk x₁ ⁻¹' D')
                ≤ volume (Icc (x₁ - (1 / 2 : ℝ) ^ k) (x₁ + (1 / 2 : ℝ) ^ k)) := measure_mono hsub
              _ = ENNReal.ofReal ((x₁ + (1 / 2 : ℝ) ^ k) - (x₁ - (1 / 2 : ℝ) ^ k)) :=
                  Real.volume_Icc
              _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by ring_nf
          · rw [indicator_of_notMem hx₁]
            have hempty : Prod.mk x₁ ⁻¹' D' = ∅ := by
              ext x₂
              simp only [mem_preimage, mem_empty_iff_false, iff_false, D', mem_ofPred_eq]
              exact fun h => hx₁ h.1
            simp [hempty]
      _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) * volume (Icc (0 : ℝ) 1) :=
          lintegral_indicator_const measurableSet_Icc _
      _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by rw [hvol_Icc, mul_one]
  -- Step 8: Find (x₁, x₂) ∈ D k with slice measure > M
  let M : ℝ := α ^ 2 * (2 : ℝ) ^ k / (8 * (K : ℝ))
  have hM_pos : 0 < M := by positivity
  have hex_p : ∃ p ∈ D k, ENNReal.ofReal M < volume {y : ℝ | (p.1, y) ∈ A ∧ (p.2, y) ∈ A} := by
    by_contra hno
    push Not at hno
    have hTDk_meas : MeasurableSet (T ∩ (D k ×ˢ univ)) :=
      hT_meas.inter ((hD_meas k).prod MeasurableSet.univ)
    have hTDk_le : volume (T ∩ (D k ×ˢ univ)) ≤ ENNReal.ofReal M * volume (D k) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hTDk_meas]
      calc ∫⁻ p, volume (Prod.mk p ⁻¹' (T ∩ (D k ×ˢ univ)))
          ≤ ∫⁻ p, (D k).indicator (fun _ => ENNReal.ofReal M) p := by
            refine lintegral_mono fun p => ?_
            by_cases hp : p ∈ D k
            · rw [indicator_of_mem hp]
              have hset : Prod.mk p ⁻¹' (T ∩ (D k ×ˢ univ)) =
                  {y : ℝ | (p.1, y) ∈ A ∧ (p.2, y) ∈ A} := by
                ext y
                simp [T, hp]
              rw [hset]
              exact hno p hp
            · rw [indicator_of_notMem hp]
              have hempty : Prod.mk p ⁻¹' (T ∩ (D k ×ˢ univ)) = ∅ := by
                ext y
                simp [hp]
              simp [hempty]
        _ = ENNReal.ofReal M * volume (D k) := lintegral_indicator_const (hD_meas k) _
    have hcontra : ENNReal.ofReal (α ^ 2 / 2) ≤ ENNReal.ofReal (α ^ 2 / 4) := by
      have hK_cast : (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := (ENNReal.ofReal_natCast K).symm
      have hpow_cancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      have halg : (K : ℝ) * M * (2 * (1 / 2 : ℝ) ^ k) = α ^ 2 / 4 := by
        dsimp [M]
        have hK_ne0 : (K : ℝ) ≠ 0 := hK_pos.ne'
        calc (K : ℝ) * (α ^ 2 * (2 : ℝ) ^ k / (8 * (K : ℝ))) * (2 * (1 / 2 : ℝ) ^ k)
            = α ^ 2 / 4 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by field_simp; ring
          _ = α ^ 2 / 4 := by rw [hpow_cancel, mul_one]
      calc ENNReal.ofReal (α ^ 2 / 2)
          ≤ (K : ℝ≥0∞) * volume (T ∩ (D k ×ˢ univ)) := hk_ge
        _ ≤ (K : ℝ≥0∞) * (ENNReal.ofReal M * volume (D k)) := by gcongr
        _ ≤ (K : ℝ≥0∞) * (ENNReal.ofReal M * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k)) := by gcongr
        _ = ENNReal.ofReal (K : ℝ) * ENNReal.ofReal M * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ k) := by
            rw [hK_cast, mul_assoc]
        _ = ENNReal.ofReal ((K : ℝ) * M * (2 * (1 / 2 : ℝ) ^ k)) := by
            rw [← ENNReal.ofReal_mul (Nat.cast_nonneg K),
              ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (α ^ 2 / 4) := by rw [halg]
    have hreal : α ^ 2 / 2 ≤ α ^ 2 / 4 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcontra
    nlinarith [sq_pos_of_pos hα0]
  -- Step 9: Extract y₁, y₂ from E = {y | (x₁, y) ∈ A ∧ (x₂, y) ∈ A}
  rcases hex_p with ⟨⟨x₁, x₂⟩, hpDk, hE_gt⟩
  let E : Set ℝ := {y : ℝ | (x₁, y) ∈ A ∧ (x₂, y) ∈ A}
  have hE_ne : E.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hpos : (0 : ℝ≥0∞) < volume E := (ENNReal.ofReal_pos.mpr hM_pos).trans hE_gt
    simp [hempty] at hpos
  have hE_sub_Icc : E ⊆ Icc (0 : ℝ) 1 := fun y hy => (hA_sub hy.1).2
  have hE_bddBelow : BddBelow E := bddBelow_Icc.mono hE_sub_Icc
  have hE_bddAbove : BddAbove E := bddAbove_Icc.mono hE_sub_Icc
  have hE_sub_span : E ⊆ Icc (sInf E) (sSup E) :=
    fun y hy => ⟨csInf_le hE_bddBelow hy, le_csSup hE_bddAbove hy⟩
  have hspan_gt : M < sSup E - sInf E := by
    have hlt : ENNReal.ofReal M < ENNReal.ofReal (sSup E - sInf E) := by
      calc ENNReal.ofReal M
          < volume E := hE_gt
        _ ≤ volume (Icc (sInf E) (sSup E)) := measure_mono hE_sub_span
        _ = ENNReal.ofReal (sSup E - sInf E) := Real.volume_Icc
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM_pos.le).mp hlt
  obtain ⟨y₁, hy₁_mem, hy₁_lt⟩ := exists_lt_of_csInf_lt hE_ne (by linarith : sInf E < sInf E + M / 4)
  obtain ⟨y₂, hy₂_mem, hy₂_gt⟩ := exists_lt_of_lt_csSup hE_ne (by linarith : sSup E - M / 4 < sSup E)
  -- Step 10: Verify the rectangle membership and area lower bound
  refine ⟨x₁, x₂, y₁, y₂, ?_, ?_⟩
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hy₁_mem.1, hy₁_mem.2, hy₂_mem.2, hy₂_mem.1⟩
  · have hx_dist : (1 / 2 : ℝ) ^ (k + 1) ≤ |x₁ - x₂| := hpDk.2.2.1
    have hy_dist : M / 2 ≤ |y₁ - y₂| := by
      have h1 : M / 2 ≤ y₂ - y₁ := by linarith
      rw [abs_sub_comm]
      exact h1.trans (le_abs_self _)
    have hlog1α_pos : 0 < Real.log (1 / α) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hα0]
      linarith
    have hpow_cancel : (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k = 1 / 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow]
      norm_num
    have hprod_eq : (1 / 2 : ℝ) ^ (k + 1) * (M / 2) = α ^ 2 / (32 * (K : ℝ)) := by
      dsimp [M]
      have hK_ne0 : (K : ℝ) ≠ 0 := hK_pos.ne'
      calc (1 / 2 : ℝ) ^ (k + 1) * (α ^ 2 * (2 : ℝ) ^ k / (8 * (K : ℝ)) / 2)
          = ((1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k) * (α ^ 2 / (16 * (K : ℝ))) := by ring
        _ = (1 / 2 : ℝ) * (α ^ 2 / (16 * (K : ℝ))) := by rw [hpow_cancel]
        _ = α ^ 2 / (32 * (K : ℝ)) := by ring
    have hbound1 : (1 / 128 : ℝ) * α ^ 2 * (Real.log (1 / α))⁻¹ ≤ α ^ 2 / (32 * (K : ℝ)) := by
      rw [show (1 / 128 : ℝ) * α ^ 2 * (Real.log (1 / α))⁻¹ =
        α ^ 2 / (128 * Real.log (1 / α)) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg α) (by positivity) (by linarith)
    calc (1 / 128 : ℝ) * α ^ 2 * (Real.log (1 / α))⁻¹
        ≤ α ^ 2 / (32 * (K : ℝ)) := hbound1
      _ = (1 / 2 : ℝ) ^ (k + 1) * (M / 2) := hprod_eq.symm
      _ ≤ |x₁ - x₂| * |y₁ - y₂| := mul_le_mul hx_dist hy_dist (by positivity) (abs_nonneg _)

theorem green_85_loose :
    ∃ c > 0, ∀ᶠ α in 𝓝[>] 0,
    ∀ A : Set (ℝ × ℝ),
    IsOpen A →
    A ⊆ Icc 0 1 ×ˢ Icc 0 1 →
    A.Nonempty →
    α = (volume A).toReal →
    ∃ x₁ x₂ y₁ y₂,
      {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧
      c * α ^ 2 * (Real.log (1/α))⁻¹ ≤ |x₁ - x₂| * |y₁ - y₂| := by
  refine ⟨1 / 128, by norm_num, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with α hα
  intro A hA_open hA_sub _hA_ne hα_eq
  exact green_85_loose_aux hα.1 hα.2 A hA_open hA_sub hα_eq

end Green85
