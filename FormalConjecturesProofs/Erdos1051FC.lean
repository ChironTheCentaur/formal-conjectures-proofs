module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

namespace Erdos1051

noncomputable def ErdosSeries (a : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ, 1 / ((a n : ℝ) * (a (n + 1) : ℝ))

private lemma strictMono_int_lower (a : ℕ → ℤ) (h_mono : StrictMono a) (n : ℕ) :
    a 0 + (n : ℤ) ≤ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : a n < a (n + 1) := h_mono (Nat.lt_succ_self n)
    omega

private lemma shifted_pow_two_le {b : ℕ → ℤ}
    (h2 : ∀ i, 2 * (b i : ℝ) ≤ (b (i + 1) : ℝ)) (n j : ℕ) :
    (2 : ℝ) ^ j * (b n : ℝ) ≤ (b (n + j) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (2 : ℝ) ^ (j + 1) * (b n : ℝ)
        = 2 * ((2 : ℝ) ^ j * (b n : ℝ)) := by ring
      _ ≤ 2 * (b (n + j) : ℝ) := by linarith
      _ ≤ (b (n + j + 1) : ℝ) := h2 (n + j)

private lemma shifted_term_le {b : ℕ → ℤ}
    (hpos : ∀ i, (0 : ℝ) < (b i : ℝ))
    (h2 : ∀ i, 2 * (b i : ℝ) ≤ (b (i + 1) : ℝ)) (n j : ℕ) :
    1 / ((b (n + j) : ℝ) * (b (n + j + 1) : ℝ)) ≤
      (1 / 4 : ℝ) ^ j * (1 / ((b n : ℝ) * (b (n + 1) : ℝ))) := by
  have h1 : (2 : ℝ) ^ j * (b n : ℝ) ≤ (b (n + j) : ℝ) := shifted_pow_two_le h2 n j
  have h2' : (2 : ℝ) ^ j * (b (n + 1) : ℝ) ≤ (b (n + j + 1) : ℝ) := by
    have := shifted_pow_two_le h2 (n + 1) j
    rwa [show n + 1 + j = n + j + 1 by omega] at this
  have hbn : (0 : ℝ) < (b n : ℝ) := hpos n
  have hbn1 : (0 : ℝ) < (b (n + 1) : ℝ) := hpos (n + 1)
  have hmul : (4 : ℝ) ^ j * ((b n : ℝ) * (b (n + 1) : ℝ)) ≤
      (b (n + j) : ℝ) * (b (n + j + 1) : ℝ) := by
    have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
      rw [← mul_pow]; norm_num
    calc (4 : ℝ) ^ j * ((b n : ℝ) * (b (n + 1) : ℝ))
        = ((2 : ℝ) ^ j * (b n : ℝ)) * ((2 : ℝ) ^ j * (b (n + 1) : ℝ)) := by rw [h4]; ring
      _ ≤ (b (n + j) : ℝ) * (b (n + j + 1) : ℝ) :=
          mul_le_mul h1 h2' (by positivity) (le_of_lt (hpos (n + j)))
  have hdiv := one_div_le_one_div_of_le (by positivity) hmul
  calc 1 / ((b (n + j) : ℝ) * (b (n + j + 1) : ℝ))
      ≤ 1 / ((4 : ℝ) ^ j * ((b n : ℝ) * (b (n + 1) : ℝ))) := hdiv
    _ = (1 / 4 : ℝ) ^ j * (1 / ((b n : ℝ) * (b (n + 1) : ℝ))) := by
        rw [one_div_pow]; ring

private lemma shifted_summable {b : ℕ → ℤ}
    (hpos : ∀ i, (0 : ℝ) < (b i : ℝ))
    (h2 : ∀ i, 2 * (b i : ℝ) ≤ (b (i + 1) : ℝ)) (n : ℕ) :
    Summable (fun j : ℕ => 1 / ((b (j + n) : ℝ) * (b (j + n + 1) : ℝ))) := by
  have hgeom : Summable (fun j : ℕ =>
      (1 / 4 : ℝ) ^ j * (1 / ((b n : ℝ) * (b (n + 1) : ℝ)))) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hgeom
  · have := hpos (j + n)
    have := hpos (j + n + 1)
    positivity
  · simpa only [Nat.add_comm j n] using shifted_term_le hpos h2 n j

private lemma shifted_tail_bounds {b : ℕ → ℤ}
    (hpos : ∀ i, (0 : ℝ) < (b i : ℝ))
    (h2 : ∀ i, 2 * (b i : ℝ) ≤ (b (i + 1) : ℝ)) (n : ℕ) :
    0 < (∑' j : ℕ, 1 / ((b (j + n) : ℝ) * (b (j + n + 1) : ℝ))) ∧
      (∑' j : ℕ, 1 / ((b (j + n) : ℝ) * (b (j + n + 1) : ℝ))) ≤
        2 / ((b n : ℝ) * (b (n + 1) : ℝ)) := by
  have hsum := shifted_summable hpos h2 n
  have hbn : (0 : ℝ) < (b n : ℝ) := hpos n
  have hbn1 : (0 : ℝ) < (b (n + 1) : ℝ) := hpos (n + 1)
  constructor
  · have h0 : (0 : ℝ) < 1 / ((b (0 + n) : ℝ) * (b (0 + n + 1) : ℝ)) := by
      simpa using (by positivity : (0 : ℝ) < 1 / ((b n : ℝ) * (b (n + 1) : ℝ)))
    have hle : 1 / ((b (0 + n) : ℝ) * (b (0 + n + 1) : ℝ)) ≤
        ∑' j : ℕ, 1 / ((b (j + n) : ℝ) * (b (j + n + 1) : ℝ)) :=
      hsum.le_tsum 0 (fun j _ => by
        have := hpos (j + n)
        have := hpos (j + n + 1)
        positivity)
    linarith
  · have hgeom : Summable (fun j : ℕ =>
        (1 / 4 : ℝ) ^ j * (1 / ((b n : ℝ) * (b (n + 1) : ℝ)))) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have hle : (∑' j : ℕ, 1 / ((b (j + n) : ℝ) * (b (j + n + 1) : ℝ))) ≤
        ∑' j : ℕ, (1 / 4 : ℝ) ^ j * (1 / ((b n : ℝ) * (b (n + 1) : ℝ))) :=
      hsum.tsum_le_tsum (fun j => by
        simpa only [Nat.add_comm j n] using shifted_term_le hpos h2 n j) hgeom
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    have hfn : (0 : ℝ) < 1 / ((b n : ℝ) * (b (n + 1) : ℝ)) := by positivity
    calc (∑' j : ℕ, 1 / ((b (j + n) : ℝ) * (b (j + n + 1) : ℝ)))
        ≤ (1 - 1 / 4 : ℝ)⁻¹ * (1 / ((b n : ℝ) * (b (n + 1) : ℝ))) := hle
      _ ≤ 2 * (1 / ((b n : ℝ) * (b (n + 1) : ℝ))) := by nlinarith
      _ = 2 / ((b n : ℝ) * (b (n + 1) : ℝ)) := by ring

private lemma prod_dvd_step (b : ℕ → ℤ) {n i : ℕ} (hi : i < n) :
    b i * b (i + 1) ∣ ∏ j ∈ Finset.range (n + 1), b j := by
  have hsub : ({i, i + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
    omega
  have hpair : ∏ j ∈ ({i, i + 1} : Finset ℕ), b j = b i * b (i + 1) :=
    Finset.prod_pair (by omega)
  rw [← hpair]
  exact Finset.prod_dvd_prod_of_subset _ _ b hsub

private lemma ratio_decay {b : ℕ → ℤ} {C : ℝ} (hC : 0 < C)
    (hpos : ∀ i, (0 : ℝ) < (b i : ℝ))
    (hC2 : ∀ i, 2 ≤ C ^ 2 * (b i : ℝ))
    (hrap : ∀ i, C * (b i : ℝ) ^ 2 ≤ (b (i + 1) : ℝ)) (m : ℕ) :
    ((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) / (b (m + 2) : ℝ) ≤
      (1 / 2 : ℝ) ^ m * ((b 0 : ℝ) / (b 2 : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hb1 : (0 : ℝ) < (b (m + 1) : ℝ) := hpos (m + 1)
    have hb2 : (0 : ℝ) < (b (m + 2) : ℝ) := hpos (m + 2)
    have hb3 : (0 : ℝ) < (b (m + 3) : ℝ) := hpos (m + 3)
    have hPm_pos : (0 : ℝ) < ((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) := by
      have : (0 : ℤ) < ∏ j ∈ Finset.range (m + 1), b j :=
        Finset.prod_pos (fun j _ => by exact_mod_cast hpos j)
      exact_mod_cast this
    have hstep1 : 2 * (b (m + 1) : ℝ) ≤ C * (b (m + 2) : ℝ) := by
      have h1 := hC2 (m + 1)
      have h2 := hrap (m + 1)
      nlinarith
    have hstep2 : 2 * (b (m + 1) : ℝ) * (b (m + 2) : ℝ) ≤ (b (m + 3) : ℝ) := by
      have h3 := hrap (m + 2)
      nlinarith
    have hprod_eq : ((∏ j ∈ Finset.range (m + 2), b j : ℤ) : ℝ) =
        ((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) * (b (m + 1) : ℝ) := by
      rw [Finset.prod_range_succ, Int.cast_mul]
    have hstep_div : ((∏ j ∈ Finset.range (m + 2), b j : ℤ) : ℝ) / (b (m + 3) : ℝ) ≤
        (1 / 2 : ℝ) * (((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) / (b (m + 2) : ℝ)) := by
      rw [hprod_eq, show (1 / 2 : ℝ) * (((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) /
          (b (m + 2) : ℝ)) =
          ((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) / (2 * (b (m + 2) : ℝ)) by ring]
      rw [div_le_div_iff₀ hb3 (by positivity)]
      nlinarith
    calc ((∏ j ∈ Finset.range (m + 2), b j : ℤ) : ℝ) / (b (m + 3) : ℝ)
        ≤ (1 / 2 : ℝ) * (((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) / (b (m + 2) : ℝ)) :=
          hstep_div
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * ((b 0 : ℝ) / (b 2 : ℝ))) := by linarith
      _ = (1 / 2 : ℝ) ^ (m + 1) * ((b 0 : ℝ) / (b 2 : ℝ)) := by ring

theorem erdos_1051.variants.rapid_growth (a : ℕ → ℤ) (h_mono : StrictMono a)
    (h_rapid : ∃ C > 0, ∀ n, (a (n + 1) : ℝ) ≥ C * (a n : ℝ) ^ 2) :
    Irrational (ErdosSeries a) := by
  obtain ⟨C, hC, hC_bound⟩ := h_rapid
  obtain ⟨k0, hk0⟩ := exists_nat_gt (max 1 (max (2 / C) (2 / C ^ 2)) - (a 0 : ℝ))
  let b : ℕ → ℤ := fun i => a (k0 + i)
  have hb_ge_M : ∀ i, max 1 (max (2 / C) (2 / C ^ 2)) ≤ (b i : ℝ) := by
    intro i
    have hlow : (a 0 : ℝ) + ((k0 + i : ℕ) : ℝ) ≤ (a (k0 + i) : ℝ) := by
      exact_mod_cast strictMono_int_lower a h_mono (k0 + i)
    push_cast at hlow
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    dsimp only [b]
    linarith
  have hb_pos : ∀ i, (0 : ℝ) < (b i : ℝ) := fun i =>
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (hb_ge_M i))
  have hb_C : ∀ i, 2 ≤ C * (b i : ℝ) := fun i => by
    have hle : 2 / C ≤ (b i : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hb_ge_M i)
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hC)
    rwa [mul_div_cancel₀ _ (ne_of_gt hC)] at this
  have hb_C2 : ∀ i, 2 ≤ C ^ 2 * (b i : ℝ) := fun i => by
    have hle : 2 / C ^ 2 ≤ (b i : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hb_ge_M i)
    have hC2pos : (0 : ℝ) < C ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hC2pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hC2pos)] at this
  have hb_rapid : ∀ i, C * (b i : ℝ) ^ 2 ≤ (b (i + 1) : ℝ) := fun i => by
    simpa only [b, Nat.add_assoc] using hC_bound (k0 + i)
  have hb_two : ∀ i, 2 * (b i : ℝ) ≤ (b (i + 1) : ℝ) := fun i => by
    have h1 := hb_C i
    have h2 := hb_rapid i
    have h3 := hb_pos i
    nlinarith
  have hg_sum : Summable (fun j : ℕ => 1 / ((b j : ℝ) * (b (j + 1) : ℝ))) := by
    simpa only [add_zero] using shifted_summable hb_pos hb_two 0
  have hf_sum : Summable (fun n : ℕ => 1 / ((a n : ℝ) * (a (n + 1) : ℝ))) := by
    rw [← summable_nat_add_iff k0]
    convert hg_sum using 1
    ext j
    simp only [b, Nat.add_comm j k0, Nat.add_assoc]
  rintro ⟨q, hq⟩
  have hsplit := hf_sum.sum_add_tsum_nat_add k0
  let q' : ℚ := q - ∑ i ∈ Finset.range k0, (1 : ℚ) / ((a i : ℚ) * (a (i + 1) : ℚ))
  have hsum_q' : (∑' j : ℕ, 1 / ((b j : ℝ) * (b (j + 1) : ℝ))) = (q' : ℝ) := by
    have hpref : (∑ i ∈ Finset.range k0, (1 : ℝ) / ((a i : ℝ) * (a (i + 1) : ℝ))) =
        ((∑ i ∈ Finset.range k0, (1 : ℚ) / ((a i : ℚ) * (a (i + 1) : ℚ)) : ℚ) : ℝ) := by
      push_cast; rfl
    have htail_eq : (∑' j : ℕ, 1 / ((a (j + k0) : ℝ) * (a (j + k0 + 1) : ℝ))) =
        ∑' j : ℕ, 1 / ((b j : ℝ) * (b (j + 1) : ℝ)) := by
      congr 1; ext j; simp only [b, Nat.add_comm j k0, Nat.add_assoc]
    have hEq : (q' : ℝ) = (q : ℝ) -
        ((∑ i ∈ Finset.range k0, (1 : ℚ) / ((a i : ℚ) * (a (i + 1) : ℚ)) : ℚ) : ℝ) := by
      simp only [q', Rat.cast_sub]
    rw [ErdosSeries] at hq
    linarith
  have hbound_all : ∀ m : ℕ,
      (2 : ℝ) ^ m ≤ 2 * (q'.den : ℝ) * ((b 0 : ℝ) / (b 2 : ℝ)) := by
    intro m
    let n : ℕ := m + 1
    let P : ℤ := ∏ j ∈ Finset.range (n + 1), b j
    have hP_pos : (0 : ℝ) < (P : ℝ) := by
      have : (0 : ℤ) < P := Finset.prod_pos (fun j _ => by exact_mod_cast hb_pos j)
      exact_mod_cast this
    have hD_pos : (0 : ℝ) < (q'.den : ℝ) := by exact_mod_cast q'.pos
    have hsplit_n := hg_sum.sum_add_tsum_nat_add n
    have hsum_int : (P : ℝ) * (∑ i ∈ Finset.range n, 1 / ((b i : ℝ) * (b (i + 1) : ℝ))) =
        ((∑ i ∈ Finset.range n, P / (b i * b (i + 1)) : ℤ) : ℝ) := by
      rw [Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hdvd : b i * b (i + 1) ∣ P := prod_dvd_step b (Finset.mem_range.mp hi)
      have hmul_int : (b i * b (i + 1)) * (P / (b i * b (i + 1))) = P :=
        Int.mul_ediv_cancel' hdvd
      have hmul_real : ((b i : ℝ) * (b (i + 1) : ℝ)) * ((P / (b i * b (i + 1)) : ℤ) : ℝ) =
          (P : ℝ) := by
        exact_mod_cast hmul_int
      have hne : (b i : ℝ) * (b (i + 1) : ℝ) ≠ 0 := by
        have := hb_pos i
        have := hb_pos (i + 1)
        positivity
      rw [← hmul_real, mul_one_div, mul_div_cancel_left₀ _ hne]
    have hq'_mul : (q'.den : ℝ) * (q' : ℝ) = (q'.num : ℝ) := by
      have hq_rat : (q' : ℚ) * (q'.den : ℚ) = (q'.num : ℚ) := Rat.mul_den_eq_num q'
      have hq_real : (q' : ℝ) * (q'.den : ℝ) = (q'.num : ℝ) := by exact_mod_cast hq_rat
      linarith
    let Z : ℤ := P * q'.num - (q'.den : ℤ) * ∑ i ∈ Finset.range n, P / (b i * b (i + 1))
    have hZ_eq : (q'.den : ℝ) * (P : ℝ) *
        (∑' j : ℕ, 1 / ((b (j + n) : ℝ) * (b (j + n + 1) : ℝ))) = (Z : ℝ) := by
      have htail_sub : (∑' j : ℕ, 1 / ((b (j + n) : ℝ) * (b (j + n + 1) : ℝ))) =
          (q' : ℝ) - ∑ i ∈ Finset.range n, 1 / ((b i : ℝ) * (b (i + 1) : ℝ)) := by
        linarith
      rw [htail_sub]
      calc (q'.den : ℝ) * (P : ℝ) *
            ((q' : ℝ) - ∑ i ∈ Finset.range n, 1 / ((b i : ℝ) * (b (i + 1) : ℝ)))
          = (P : ℝ) * ((q'.den : ℝ) * (q' : ℝ)) -
              (q'.den : ℝ) * ((P : ℝ) *
                ∑ i ∈ Finset.range n, 1 / ((b i : ℝ) * (b (i + 1) : ℝ))) := by ring
        _ = (P : ℝ) * (q'.num : ℝ) -
              (q'.den : ℝ) * ((∑ i ∈ Finset.range n, P / (b i * b (i + 1)) : ℤ) : ℝ) := by
            rw [hq'_mul, hsum_int]
        _ = (Z : ℝ) := by simp only [Z]; push_cast; ring
    have htail := shifted_tail_bounds hb_pos hb_two n
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by
      rw [← hZ_eq]
      exact mul_pos (mul_pos hD_pos hP_pos) htail.1
    have hZ_ge_one : (1 : ℝ) ≤ (Z : ℝ) := by
      have hZ_int : (0 : ℤ) < Z := by exact_mod_cast hZ_pos
      have : (1 : ℤ) ≤ Z := by omega
      exact_mod_cast this
    have h1_le : (1 : ℝ) ≤ (q'.den : ℝ) * (P : ℝ) * (2 / ((b n : ℝ) * (b (n + 1) : ℝ))) := by
      calc (1 : ℝ) ≤ (Z : ℝ) := hZ_ge_one
        _ = (q'.den : ℝ) * (P : ℝ) *
            (∑' j : ℕ, 1 / ((b (j + n) : ℝ) * (b (j + n + 1) : ℝ))) := hZ_eq.symm
        _ ≤ (q'.den : ℝ) * (P : ℝ) * (2 / ((b n : ℝ) * (b (n + 1) : ℝ))) :=
            mul_le_mul_of_nonneg_left htail.2 (le_of_lt (mul_pos hD_pos hP_pos))
    have hcancel : (P : ℝ) * (2 / ((b n : ℝ) * (b (n + 1) : ℝ))) =
        2 * (((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) / (b (m + 2) : ℝ)) := by
      have hP_split : (P : ℝ) = ((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) * (b (m + 1) : ℝ) := by
        dsimp only [P, n]
        rw [Finset.prod_range_succ, Int.cast_mul]
      have hbm1 : (b (m + 1) : ℝ) ≠ 0 := ne_of_gt (hb_pos (m + 1))
      have hbm2 : (b (m + 2) : ℝ) ≠ 0 := ne_of_gt (hb_pos (m + 2))
      change (P : ℝ) * (2 / ((b (m + 1) : ℝ) * (b (m + 2) : ℝ))) = _
      rw [hP_split]
      field_simp
    have hdecay := ratio_decay hC hb_pos hb_C2 hb_rapid m
    have h1_le' : (1 : ℝ) ≤
        2 * (q'.den : ℝ) * ((1 / 2 : ℝ) ^ m * ((b 0 : ℝ) / (b 2 : ℝ))) := by
      have h1_mid : (1 : ℝ) ≤
          2 * (q'.den : ℝ) * (((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) / (b (m + 2) : ℝ)) := by
        have := h1_le
        rw [mul_assoc, hcancel] at this
        linarith
      have h2D : (0 : ℝ) ≤ 2 * (q'.den : ℝ) := by positivity
      calc (1 : ℝ)
          ≤ 2 * (q'.den : ℝ) *
              (((∏ j ∈ Finset.range (m + 1), b j : ℤ) : ℝ) / (b (m + 2) : ℝ)) := h1_mid
        _ ≤ 2 * (q'.den : ℝ) * ((1 / 2 : ℝ) ^ m * ((b 0 : ℝ) / (b 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdecay h2D
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1_le' (le_of_lt hpow_pos)
    have hpow_cancel : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ m
        = (2 : ℝ) ^ m * 1 := by ring
      _ ≤ (2 : ℝ) ^ m * (2 * (q'.den : ℝ) * ((1 / 2 : ℝ) ^ m * ((b 0 : ℝ) / (b 2 : ℝ)))) := hmul
      _ = ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) * (2 * (q'.den : ℝ) * ((b 0 : ℝ) / (b 2 : ℝ))) := by ring
      _ = 2 * (q'.den : ℝ) * ((b 0 : ℝ) / (b 2 : ℝ)) := by rw [hpow_cancel, one_mul]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (q'.den : ℝ) * ((b 0 : ℝ) / (b 2 : ℝ)))
  have hlt_pow : (m : ℝ) < (2 : ℝ) ^ m := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast this
  linarith [hbound_all m]

end Erdos1051
