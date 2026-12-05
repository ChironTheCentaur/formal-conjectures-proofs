module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1026

open Filter

def monotonicSubsequenceSums {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  {S | ∃ I : Finset (Fin n), (MonotoneOn x ↑I ∨ AntitoneOn x ↑I) ∧ (∑ i ∈ I, x i) = S}

def admissibleConstants : Set ℝ :=
  {c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Function.Injective x →
    (∀ i, 0 < x i) →
    ∃ S ∈ monotonicSubsequenceSums x, (c - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S}

open scoped Classical in
private lemma seidenberg_square_packing_weighted_erdos_szekeres {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) (hx_inj : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    ∃ S ∈ monotonicSubsequenceSums x,
      (1 : ℝ) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S := by
  let incSets (i : Fin n) : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun I => MonotoneOn x ↑I ∧ i ∈ I ∧ ∀ t ∈ I, t ≤ i)
  let decSets (i : Fin n) : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun I => AntitoneOn x ↑I ∧ i ∈ I ∧ ∀ t ∈ I, t ≤ i)
  have hinc_sing (i : Fin n) : ({i} : Finset (Fin n)) ∈ incSets i := by
    simp only [incSets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, forall_eq, le_refl, and_true]
    intro u hu v hv _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    rw [hu, hv]
  have hdec_sing (i : Fin n) : ({i} : Finset (Fin n)) ∈ decSets i := by
    simp only [decSets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, forall_eq, le_refl, and_true]
    intro u hu v hv _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    rw [hu, hv]
  have hinc_ne (i : Fin n) : ((incSets i).image (fun I => ∑ t ∈ I, x t)).Nonempty :=
    ⟨x i, Finset.mem_image.2 ⟨{i}, hinc_sing i, by simp⟩⟩
  have hdec_ne (i : Fin n) : ((decSets i).image (fun I => ∑ t ∈ I, x t)).Nonempty :=
    ⟨x i, Finset.mem_image.2 ⟨{i}, hdec_sing i, by simp⟩⟩
  let a (i : Fin n) : ℝ := ((incSets i).image (fun I => ∑ t ∈ I, x t)).max' (hinc_ne i)
  let b (i : Fin n) : ℝ := ((decSets i).image (fun I => ∑ t ∈ I, x t)).max' (hdec_ne i)
  have ha_ge (i : Fin n) : x i ≤ a i :=
    Finset.le_max' _ (x i) (Finset.mem_image.2 ⟨{i}, hinc_sing i, by simp⟩)
  have hb_ge (i : Fin n) : x i ≤ b i :=
    Finset.le_max' _ (x i) (Finset.mem_image.2 ⟨{i}, hdec_sing i, by simp⟩)
  have ha_mem (i : Fin n) : a i ∈ monotonicSubsequenceSums x := by
    obtain ⟨I, hI, hsum⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hinc_ne i))
    simp only [incSets, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    exact ⟨I, Or.inl hI.1, hsum⟩
  have hb_mem (i : Fin n) : b i ∈ monotonicSubsequenceSums x := by
    obtain ⟨I, hI, hsum⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hdec_ne i))
    simp only [decSets, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    exact ⟨I, Or.inr hI.1, hsum⟩
  have ha_step {i j : Fin n} (hij : i < j) (hxij : x i < x j) : a i ≤ a j - x j := by
    obtain ⟨I, hI, hsum⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hinc_ne i))
    simp only [incSets, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    obtain ⟨hmono, hiI, hle⟩ := hI
    have hjI : j ∉ I := fun h => not_lt_of_ge (hle j h) hij
    have hJ : insert j I ∈ incSets j := by
      simp only [incSets, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.mem_insert_self j I, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact le_rfl
        · exact absurd (hle v hv) (not_le.2 (lt_of_lt_of_le hij huv))
        · have h1 : x u ≤ x i := hmono hu hiI (hle u hu)
          linarith
        · exact hmono hu hv huv
      · intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact le_rfl
        · exact le_trans (hle t ht) hij.le
    have hsumJ : ∑ t ∈ insert j I, x t = x j + a i := by
      rw [Finset.sum_insert hjI, hsum]
    have hle_aj : x j + a i ≤ a j :=
      Finset.le_max' _ _ (Finset.mem_image.2 ⟨insert j I, hJ, hsumJ⟩)
    linarith
  have hb_step {i j : Fin n} (hij : i < j) (hxji : x j < x i) : b i ≤ b j - x j := by
    obtain ⟨I, hI, hsum⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hdec_ne i))
    simp only [decSets, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    obtain ⟨hanti, hiI, hle⟩ := hI
    have hjI : j ∉ I := fun h => not_lt_of_ge (hle j h) hij
    have hJ : insert j I ∈ decSets j := by
      simp only [decSets, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.mem_insert_self j I, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact le_rfl
        · exact absurd (hle v hv) (not_le.2 (lt_of_lt_of_le hij huv))
        · have h1 : x i ≤ x u := hanti hu hiI (hle u hu)
          linarith
        · exact hanti hu hv huv
      · intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact le_rfl
        · exact le_trans (hle t ht) hij.le
    have hsumJ : ∑ t ∈ insert j I, x t = x j + b i := by
      rw [Finset.sum_insert hjI, hsum]
    have hle_bj : x j + b i ≤ b j :=
      Finset.le_max' _ _ (Finset.mem_image.2 ⟨insert j I, hJ, hsumJ⟩)
    linarith
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let A : ℝ := (Finset.univ.image a).max' (huniv.image a)
  let B : ℝ := (Finset.univ.image b).max' (huniv.image b)
  have hA_ge (i : Fin n) : a i ≤ A :=
    Finset.le_max' _ (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hB_ge (i : Fin n) : b i ≤ B :=
    Finset.le_max' _ (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
  have hA_mem : A ∈ monotonicSubsequenceSums x := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.max'_mem _ (huniv.image a))
    have hEq : A = a i := hi.symm
    rw [hEq]
    exact ha_mem i
  have hB_mem : B ∈ monotonicSubsequenceSums x := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.max'_mem _ (huniv.image b))
    have hEq : B = b i := hi.symm
    rw [hEq]
    exact hb_mem i
  have hA_nonneg : 0 ≤ A := by
    have i0 : Fin n := ⟨0, hn⟩
    linarith [hx_pos i0, ha_ge i0, hA_ge i0]
  have hB_nonneg : 0 ≤ B := by
    have i0 : Fin n := ⟨0, hn⟩
    linarith [hx_pos i0, hb_ge i0, hB_ge i0]
  let R (i : Fin n) : Set (ℝ × ℝ) := Set.Ico (a i - x i) (a i) ×ˢ Set.Ico (b i - x i) (b i)
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint R := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ⟨p, q⟩ hpi hpj
    simp only [R, Set.mem_prod, Set.mem_Ico] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rcases lt_or_gt_of_ne (hx_inj.ne hij) with hxlt | hxgt
      · have := ha_step hlt hxlt; linarith
      · have := hb_step hlt hxgt; linarith
    · rcases lt_or_gt_of_ne (hx_inj.ne hij.symm) with hxlt | hxgt
      · have := ha_step hgt hxlt; linarith
      · have := hb_step hgt hxgt; linarith
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin n)), R i) ⊆ Set.Ico 0 A ×ˢ Set.Ico 0 B := by
    refine Set.iUnion₂_subset fun i _ p hp => ?_
    simp only [R, Set.mem_prod, Set.mem_Ico] at hp ⊢
    have := ha_ge i; have := hb_ge i; have := hA_ge i; have := hB_ge i
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let μ : MeasureTheory.Measure (ℝ × ℝ) :=
    MeasureTheory.volume.prod MeasureTheory.volume
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (R i) :=
    fun _ _ => measurableSet_Ico.prod measurableSet_Ico
  have harea_le : ∑ i : Fin n, μ (R i) ≤ μ (Set.Ico 0 A ×ˢ Set.Ico 0 B) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj hmeas]
    exact MeasureTheory.measure_mono hsub
  have hμR (i : Fin n) : μ (R i) = ENNReal.ofReal ((x i) ^ 2) := by
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    have h1 : a i - (a i - x i) = x i := by ring
    have h2 : b i - (b i - x i) = x i := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (hx_pos i).le, sq]
  have hμAB : μ (Set.Ico 0 A ×ˢ Set.Ico 0 B) = ENNReal.ofReal (A * B) := by
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero,
      ← ENNReal.ofReal_mul hA_nonneg]
  have hsum_sq : ∑ i : Fin n, (x i) ^ 2 ≤ A * B := by
    have h1 : ENNReal.ofReal (∑ i : Fin n, (x i) ^ 2) ≤ ENNReal.ofReal (A * B) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (x i))]
      simpa only [hμR, hμAB] using harea_le
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA_nonneg hB_nonneg)).1 h1
  let M : ℝ := max A B
  have hM_mem : M ∈ monotonicSubsequenceSums x := by
    dsimp [M]
    rcases max_choice A B with h | h <;> rw [h]
    · exact hA_mem
    · exact hB_mem
  have hM_nonneg : 0 ≤ M := le_trans hA_nonneg (le_max_left A B)
  have hAB_le : A * B ≤ M ^ 2 := by
    rw [sq]
    exact mul_le_mul (le_max_left A B) (le_max_right A B) hB_nonneg hM_nonneg
  have hcs : (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := x))
  have hsq_le : (∑ i : Fin n, x i) ^ 2 ≤ (Real.sqrt (n : ℝ) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc (∑ i : Fin n, x i) ^ 2
        ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := hcs
      _ ≤ (n : ℝ) * (A * B) := mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * M ^ 2 := mul_le_mul_of_nonneg_left hAB_le (Nat.cast_nonneg n)
  have hsum_le : ∑ i : Fin n, x i ≤ Real.sqrt (n : ℝ) * M := by
    by_contra hlt
    push Not at hlt
    have hT : 0 ≤ Real.sqrt (n : ℝ) * M := mul_nonneg (Real.sqrt_nonneg _) hM_nonneg
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < n by omega)
  refine ⟨M, hM_mem, ?_⟩
  rw [one_div, inv_mul_le_iff₀ hsqrt_pos]
  exact hsum_le

private lemma one_mem_admissibleConstants : (1 : ℝ) ∈ admissibleConstants := by
  intro ε hε
  refine Filter.eventually_atTop.2 ⟨1, fun n hn x hx_inj hx_pos => ?_⟩
  obtain ⟨S, hS_mem, hS_le⟩ := seidenberg_square_packing_weighted_erdos_szekeres hn x hx_inj hx_pos
  refine ⟨S, hS_mem, le_trans ?_ hS_le⟩
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i :=
    Finset.sum_nonneg (fun i _ => (hx_pos i).le)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) hsqrt_nonneg) hsum_nonneg

private lemma admissibleConstants_mono {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (hc₂ : c₂ ∈ admissibleConstants) : c₁ ∈ admissibleConstants := by
  intro ε hε
  filter_upwards [hc₂ ε hε] with n hn x hx_inj hx_pos
  obtain ⟨S, hS_mem, hS_le⟩ := hn x hx_inj hx_pos
  refine ⟨S, hS_mem, le_trans ?_ hS_le⟩
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i :=
    Finset.sum_nonneg (fun i _ => (hx_pos i).le)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) hsum_nonneg

theorem erdos_1026.variants.upper_bound : 1 ∈ upperBounds admissibleConstants := by
  intro c hc
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (c - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hc ε hε)
  let k : ℕ := max (max 1 N) (Nat.ceil (1 / ε) + 1)
  have hk1 : 1 ≤ k := le_trans (le_max_left 1 N) (le_max_left _ _)
  have hk0 : 0 < k := by omega
  have hkN : N ≤ k := le_trans (le_max_right 1 N) (le_max_left _ _)
  have hkkN : N ≤ k * k := by
    calc N = N * 1 := (Nat.mul_one N).symm
      _ ≤ k * k := Nat.mul_le_mul hkN hk1
  have hk_gt : 1 / ε < (k : ℝ) := by
    have hceil : (1 / ε) ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have hle : Nat.ceil (1 / ε) + 1 ≤ k := le_max_right _ _
    have hleR : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
    linarith
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  let code (i : Fin (k * k)) : ℕ := k * (k - 1 - i.val / k) + i.val % k
  have hq_lt (i : Fin (k * k)) : i.val / k < k := Nat.div_lt_of_lt_mul i.isLt
  have hr_lt (i : Fin (k * k)) : i.val % k < k := Nat.mod_lt i.val hk0
  have hcode_div (i : Fin (k * k)) : code i / k = k - 1 - i.val / k := by
    dsimp [code]
    rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt (hr_lt i), add_zero]
  have hcode_mod (i : Fin (k * k)) : code i % k = i.val % k := by
    dsimp [code]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hr_lt i)]
  have hcode_inj : Function.Injective code := by
    intro i j hij
    have hmod : i.val % k = j.val % k := by
      rw [← hcode_mod i, ← hcode_mod j, hij]
    have hdiv_eq : k - 1 - i.val / k = k - 1 - j.val / k := by
      rw [← hcode_div i, ← hcode_div j, hij]
    have hdiv : i.val / k = j.val / k := by
      have hi := hq_lt i
      have hj := hq_lt j
      omega
    apply Fin.ext
    rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod j.val k, hdiv, hmod]
  have hcode_lt (i : Fin (k * k)) : code i < k * k := by
    have hr := hr_lt i
    have h1 : k - 1 - i.val / k + 1 ≤ k :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hk0 zero_lt_one))
    calc code i = k * (k - 1 - i.val / k) + i.val % k := rfl
      _ < k * (k - 1 - i.val / k) + k := Nat.add_lt_add_left hr _
      _ = k * (k - 1 - i.val / k + 1) := by ring
      _ ≤ k * k := Nat.mul_le_mul_left k h1
  let x (i : Fin (k * k)) : ℝ := 1 + (code i : ℝ) / ((k : ℝ) ^ 3)
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hk3 : ((k : ℝ) ^ 3) ≠ 0 := by positivity
    have h1 : (code i : ℝ) = (code j : ℝ) := by
      dsimp [x] at hij
      have h2 : (code i : ℝ) / ((k : ℝ) ^ 3) = (code j : ℝ) / ((k : ℝ) ^ 3) := by linarith
      exact (div_left_inj' hk3).1 h2
    exact hcode_inj (Nat.cast_injective h1)
  have hx_ge_one (i : Fin (k * k)) : (1 : ℝ) ≤ x i := by
    dsimp [x]
    have : (0 : ℝ) ≤ (code i : ℝ) / ((k : ℝ) ^ 3) := by positivity
    linarith
  have hx_pos (i : Fin (k * k)) : 0 < x i := lt_of_lt_of_le zero_lt_one (hx_ge_one i)
  have hx_le (i : Fin (k * k)) : x i ≤ 1 + 1 / (k : ℝ) := by
    dsimp [x]
    have hcodeR : (code i : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 : (code i : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast (hcode_lt i).le
      simpa [sq] using h1
    have hdiv : (code i : ℝ) / ((k : ℝ) ^ 3) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hkR_pos]
      nlinarith
    linarith
  have hx_lt_iff (i j : Fin (k * k)) : x i < x j ↔ code i < code j := by
    dsimp [x]
    constructor
    · intro h
      have h1 : (code i : ℝ) / ((k : ℝ) ^ 3) < (code j : ℝ) / ((k : ℝ) ^ 3) := by linarith
      have h2 : (code i : ℝ) < (code j : ℝ) :=
        (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (k : ℝ) ^ 3)).1 h1
      exact_mod_cast h2
    · intro h
      have h2 : (code i : ℝ) < (code j : ℝ) := by exact_mod_cast h
      have h1 : (code i : ℝ) / ((k : ℝ) ^ 3) < (code j : ℝ) / ((k : ℝ) ^ 3) :=
        div_lt_div_of_pos_right h2 (by positivity)
      linarith
  obtain ⟨S, ⟨I, hI_mono, hI_sum⟩, hS_ge⟩ := hN (k * k) hkkN x hx_inj hx_pos
  have hI_card : I.card ≤ k := by
    rcases hI_mono with hmono | hanti
    · have hsame_q : ∀ i ∈ I, ∀ j ∈ I, i.val / k = j.val / k := by
        intro i hi j hj
        by_contra hne
        suffices ∀ u ∈ I, ∀ v ∈ I, ¬ (u.val / k < v.val / k) by
          rcases lt_or_gt_of_ne hne with h | h
          · exact this i hi j hj h
          · exact this j hj i hi h
        intro u hu v hv huv
        have hlt_uv : u < v := by
          change u.val < v.val
          calc u.val = k * (u.val / k) + u.val % k := (Nat.div_add_mod u.val k).symm
            _ < k * (u.val / k) + k := Nat.add_lt_add_left (hr_lt u) _
            _ = k * (u.val / k + 1) := by ring
            _ ≤ k * (v.val / k) := Nat.mul_le_mul_left k (Nat.succ_le_of_lt huv)
            _ ≤ k * (v.val / k) + v.val % k := Nat.le_add_right _ _
            _ = v.val := Nat.div_add_mod v.val k
        have hcode_gt : code v < code u := by
          dsimp [code]
          have hvq := hq_lt v
          have hvr := hr_lt v
          have hstep : k - 1 - v.val / k + 1 ≤ k - 1 - u.val / k := by omega
          calc k * (k - 1 - v.val / k) + v.val % k
              < k * (k - 1 - v.val / k) + k := Nat.add_lt_add_left hvr _
            _ = k * (k - 1 - v.val / k + 1) := by ring
            _ ≤ k * (k - 1 - u.val / k) := Nat.mul_le_mul_left k hstep
            _ ≤ k * (k - 1 - u.val / k) + u.val % k := Nat.le_add_right _ _
        have hxv_lt : x v < x u := (hx_lt_iff v u).2 hcode_gt
        have hxu_le : x u ≤ x v := hmono hu hv hlt_uv.le
        linarith
      let f : Fin (k * k) → Fin k := fun i => ⟨i.val % k, hr_lt i⟩
      have hfinj : Set.InjOn f ↑I := by
        intro i hi j hj hij
        have hmod : i.val % k = j.val % k := congrArg Fin.val hij
        have hdiv : i.val / k = j.val / k := hsame_q i hi j hj
        apply Fin.ext
        rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod j.val k, hdiv, hmod]
      calc I.card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hfinj
        _ = k := by simp
    · let g : Fin (k * k) → Fin k := fun i => ⟨i.val / k, hq_lt i⟩
      have hginj : Set.InjOn g ↑I := by
        intro i hi j hj hij
        have hdiv : i.val / k = j.val / k := congrArg Fin.val hij
        by_contra hne
        suffices ∀ u ∈ I, ∀ v ∈ I, u.val / k = v.val / k → ¬ (u < v) by
          rcases lt_or_gt_of_ne hne with h | h
          · exact this i hi j hj hdiv h
          · exact this j hj i hi hdiv.symm h
        intro u hu v hv huv_div huv
        have hmod_lt : u.val % k < v.val % k := by
          have h1 : k * (u.val / k) + u.val % k < k * (u.val / k) + v.val % k := by
            calc k * (u.val / k) + u.val % k = u.val := Nat.div_add_mod u.val k
              _ < v.val := huv
              _ = k * (v.val / k) + v.val % k := (Nat.div_add_mod v.val k).symm
              _ = k * (u.val / k) + v.val % k := by rw [huv_div]
          exact Nat.lt_of_add_lt_add_left h1
        have hcode_lt_uv : code u < code v := by
          dsimp [code]
          rw [huv_div]
          exact Nat.add_lt_add_left hmod_lt _
        have hxu_lt : x u < x v := (hx_lt_iff u v).2 hcode_lt_uv
        have hxv_le : x v ≤ x u := hanti hu hv huv.le
        linarith
      calc I.card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
        _ = k := by simp
  have hS_upper : S ≤ (k : ℝ) + 1 := by
    rw [← hI_sum]
    calc ∑ i ∈ I, x i
        ≤ ∑ _i ∈ I, (1 + 1 / (k : ℝ)) := Finset.sum_le_sum (fun i _ => hx_le i)
      _ = (I.card : ℝ) * (1 + 1 / (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (1 + 1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hI_card) (by positivity)
      _ = (k : ℝ) + 1 := by field_simp
  have hsum_lower : (k : ℝ) ^ 2 ≤ ∑ i : Fin (k * k), x i := by
    calc (k : ℝ) ^ 2
        = ∑ _i : Fin (k * k), (1 : ℝ) := by simp [sq]
      _ ≤ ∑ i : Fin (k * k), x i := Finset.sum_le_sum (fun i _ => hx_ge_one i)
  have hsqrt_kk : Real.sqrt ((k * k : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg k)]
  have hS_lower : (c - ε) * (k : ℝ) ≤ S := by
    have hce_nonneg : 0 ≤ c - ε := by dsimp [ε]; linarith
    calc (c - ε) * (k : ℝ)
        = (c - ε) / (k : ℝ) * (k : ℝ) ^ 2 := by field_simp
      _ ≤ (c - ε) / (k : ℝ) * ∑ i : Fin (k * k), x i :=
          mul_le_mul_of_nonneg_left hsum_lower (by positivity)
      _ = (c - ε) / Real.sqrt ((k * k : ℕ) : ℝ) * ∑ i : Fin (k * k), x i := by rw [hsqrt_kk]
      _ ≤ S := hS_ge
  have hεk_gt : 1 < ε * (k : ℝ) := by
    rwa [div_lt_iff₀ hε, mul_comm] at hk_gt
  have hce_eq : c - ε = 1 + ε := by dsimp [ε]; ring
  rw [hce_eq] at hS_lower
  nlinarith

theorem erdos_1026 : IsGreatest admissibleConstants 1 :=
  ⟨one_mem_admissibleConstants, erdos_1026.variants.upper_bound⟩

theorem erdos_1026.variants.lower_bound : 1 / Real.sqrt 2 ∈ admissibleConstants := by
  apply admissibleConstants_mono _ one_mem_admissibleConstants
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [div_le_one (by positivity)]
  exact h1

open scoped Classical in
private lemma hanani_partition {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m * (m + 1) / 2 →
      ∃ I : Fin m → Finset (Fin n),
        (∀ j, MonotoneOn x ↑(I j) ∨ AntitoneOn x ↑(I j)) ∧
        (Pairwise fun j k => Disjoint (I j) (I k)) ∧
        (Finset.univ : Finset (Fin m)).biUnion I = S
  | 0, S, hS => by
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hS)
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
    simp [hS0]
  | m + 1, S, hS => by
    by_cases hbig : ∃ M : Finset (Fin n), M ⊆ S ∧ MonotoneOn x ↑M ∧ m + 1 ≤ M.card
    · obtain ⟨M, hMS, hM_mono, hM_card⟩ := hbig
      have htri : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
        have h1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have hS'_card : (S \ M).card ≤ m * (m + 1) / 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hMS]
        omega
      obtain ⟨I', hI'_mono, hI'_disj, hI'_union⟩ := hanani_partition x hx m (S \ M) hS'_card
      refine ⟨Fin.cons M I', ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases (Or.inl hM_mono) hI'_mono j
      · intro j k hjk
        cases j using Fin.cases with
        | zero =>
          cases k using Fin.cases with
          | zero => exact absurd rfl hjk
          | succ k' =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hsub : I' k' ⊆ S \ M := by
              rw [← hI'_union]
              exact Finset.subset_biUnion_of_mem I' (Finset.mem_univ k')
            exact Finset.disjoint_left.2 fun t htM htk => (Finset.mem_sdiff.1 (hsub htk)).2 htM
        | succ j' =>
          cases k using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hsub : I' j' ⊆ S \ M := by
              rw [← hI'_union]
              exact Finset.subset_biUnion_of_mem I' (Finset.mem_univ j')
            exact Finset.disjoint_left.2 fun t htj htM => (Finset.mem_sdiff.1 (hsub htj)).2 htM
          | succ k' =>
            simp only [Fin.cons_succ]
            exact hI'_disj (fun h' => hjk (congrArg Fin.succ h'))
      · ext t
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
        constructor
        · rintro (htM | ⟨j, htj⟩)
          · exact hMS htM
          · have : t ∈ (Finset.univ : Finset (Fin m)).biUnion I' :=
              Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, htj⟩
            rw [hI'_union] at this
            exact (Finset.mem_sdiff.1 this).1
        · intro htS
          by_cases htM : t ∈ M
          · exact Or.inl htM
          · right
            have : t ∈ S \ M := Finset.mem_sdiff.2 ⟨htS, htM⟩
            rw [← hI'_union, Finset.mem_biUnion] at this
            obtain ⟨j, -, htj⟩ := this
            exact ⟨j, htj⟩
    · push Not at hbig
      let incSets (i : Fin n) : Finset (Finset (Fin n)) :=
        Finset.univ.filter (fun M => M ⊆ S ∧ MonotoneOn x ↑M ∧ i ∈ M ∧ ∀ t ∈ M, t ≤ i)
      let a (i : Fin n) : ℕ :=
        if hi : ((incSets i).image Finset.card).Nonempty then
          ((incSets i).image Finset.card).max' hi
        else 0
      have hsing {i : Fin n} (hiS : i ∈ S) : ({i} : Finset (Fin n)) ∈ incSets i := by
        simp only [incSets, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.singleton_subset_iff, Finset.mem_singleton, forall_eq, le_refl, and_true]
        refine ⟨hiS, ?_⟩
        intro u hu v hv _
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
        rw [hu, hv]
      have hne {i : Fin n} (hiS : i ∈ S) : ((incSets i).image Finset.card).Nonempty :=
        ⟨1, Finset.mem_image.2 ⟨{i}, hsing hiS, by simp⟩⟩
      have ha_pos {i : Fin n} (hiS : i ∈ S) : 1 ≤ a i := by
        dsimp [a]
        rw [dite_eq_left (hne hiS)]
        exact Finset.le_max' _ 1 (Finset.mem_image.2 ⟨{i}, hsing hiS, by simp⟩)
      have ha_le {i : Fin n} (hiS : i ∈ S) : a i ≤ m := by
        dsimp [a]
        rw [dite_eq_left (hne hiS)]
        obtain ⟨M, hM, hcard⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hne hiS))
        simp only [incSets, Finset.mem_filter, Finset.mem_univ, true_and] at hM
        have hlt := hbig M hM.1 hM.2.1
        omega
      let I (j : Fin (m + 1)) : Finset (Fin n) := S.filter (fun i => a i = j.val + 1)
      refine ⟨I, ?_, ?_, ?_⟩
      · intro j
        right
        intro u hu v hv huv
        simp only [I, Finset.mem_coe, Finset.mem_filter] at hu hv
        rcases eq_or_lt_of_le huv with rfl | hlt
        · exact le_rfl
        · by_contra hnot
          push Not at hnot
          have hau_ne : ((incSets u).image Finset.card).Nonempty := hne hu.1
          have hau_eq : a u = ((incSets u).image Finset.card).max' hau_ne := by
            dsimp [a]; rw [dite_eq_left hau_ne]
          obtain ⟨M, hM, hMcard⟩ := Finset.mem_image.1 (Finset.max'_mem _ hau_ne)
          simp only [incSets, Finset.mem_filter, Finset.mem_univ, true_and] at hM
          obtain ⟨hMS, hMmono, huM, hMle⟩ := hM
          have hvM : v ∉ M := fun h => not_lt_of_ge (hMle v h) hlt
          have hJ : insert v M ∈ incSets v := by
            simp only [incSets, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Finset.insert_subset_iff.2 ⟨hv.1, hMS⟩, ?_, Finset.mem_insert_self v M, ?_⟩
            · intro p hp q hq hpq
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
              rcases hp with rfl | hp <;> rcases hq with rfl | hq
              · exact le_rfl
              · exact absurd (hMle q hq) (not_le.2 (lt_of_lt_of_le hlt hpq))
              · have h1 : x p ≤ x u := hMmono hp huM (hMle p hp)
                linarith
              · exact hMmono hp hq hpq
            · intro t ht
              rcases Finset.mem_insert.1 ht with rfl | ht
              · exact le_rfl
              · exact le_trans (hMle t ht) hlt.le
          have hav_ge : M.card + 1 ≤ a v := by
            dsimp [a]
            rw [dite_eq_left (hne hv.1)]
            exact Finset.le_max' _ (M.card + 1)
              (Finset.mem_image.2 ⟨insert v M, hJ, Finset.card_insert_of_notMem hvM⟩)
          omega
      · intro j k hjk
        rw [Finset.disjoint_left]
        intro i hij hik
        simp only [I, Finset.mem_filter] at hij hik
        exact hjk (Fin.ext (by omega))
      · ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I, Finset.mem_filter]
        constructor
        · rintro ⟨_, hiS, _⟩
          exact hiS
        · intro hiS
          have hpos := ha_pos hiS
          have hle := ha_le hiS
          refine ⟨⟨a i - 1, by omega⟩, hiS, ?_⟩
          dsimp
          omega

theorem erdos_1026.variants.hanani (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Function.Injective x →
      ∃ (m : ℕ) (I : Fin m → Finset (Fin n)),
        (∀ j, MonotoneOn x ↑(I j) ∨ AntitoneOn x ↑(I j)) ∧
        (Pairwise fun j k => Disjoint (I j) (I k)) ∧
        (Finset.univ : Finset (Fin m)).biUnion I = Finset.univ ∧
        (m : ℝ) ≤ (Real.sqrt 2 + ε) * Real.sqrt (n : ℝ) := by
  refine Filter.eventually_atTop.2 ⟨Nat.ceil ((1 / ε) ^ 2), fun n hn x hx => ?_⟩
  let m : ℕ := Nat.ceil (Real.sqrt (2 * (n : ℝ)))
  have hle_m : Real.sqrt (2 * (n : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_sq : 2 * n ≤ m * (m + 1) := by
    have hsqR : 2 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_m 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hsqN : 2 * n ≤ m * m := by
      have : ((2 * n : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) := by
        simpa [sq] using hsqR
      exact_mod_cast this
    exact le_trans hsqN (Nat.mul_le_mul_left m (Nat.le_succ m))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ m * (m + 1) / 2 := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨I, hI_mono, hI_disj, hI_union⟩ := hanani_partition x hx m Finset.univ hcard
  have hm_lt : (m : ℝ) < Real.sqrt (2 * (n : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hinv_le : 1 / ε ≤ Real.sqrt (n : ℝ) := by
    have h1 : (1 / ε) ^ 2 ≤ (n : ℝ) := by
      have h2 : (1 / ε) ^ 2 ≤ (Nat.ceil ((1 / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((1 / ε) ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact le_trans h2 h3
    have h4 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h4
  have hone_le : 1 ≤ ε * Real.sqrt (n : ℝ) := by
    rwa [div_le_iff₀ hε, mul_comm] at hinv_le
  have hsqrt_mul : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) (n : ℝ)
  refine ⟨m, I, hI_mono, hI_disj, hI_union, ?_⟩
  linarith

end Erdos1026
