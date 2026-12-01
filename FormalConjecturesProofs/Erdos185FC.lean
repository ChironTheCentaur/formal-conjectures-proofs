module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Asymptotics

namespace Erdos185

noncomputable def f3 (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset (Fin n → Fin 3),
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({fun i => ((x i : ℕ) : ℝ), fun i => ((y i : ℕ) : ℝ),
        fun i => ((z i : ℕ) : ℝ)} : Set (Fin n → ℝ))) ∧ A.card = m}

private def emb {n : ℕ} (x : Fin n → Fin 3) : Fin n → ℝ :=
  fun i => ((x i : ℕ) : ℝ)

private def onesCount {n : ℕ} (x : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i = 1)).card

private def slice (n k : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter (fun x : Fin n → Fin 3 => onesCount x = k)

private lemma emb_injective {n : ℕ} : Function.Injective (@emb n) := by
  intro x y hxy
  funext i
  have hi : ((x i : ℕ) : ℝ) = ((y i : ℕ) : ℝ) := congrFun hxy i
  exact Fin.ext (Nat.cast_injective hi)

private lemma coord_sub_one_sq (a : Fin 3) :
    (((a : ℕ) : ℝ) - 1) ^ 2 = (1 : ℝ) - if a = 1 then (1 : ℝ) else 0 := by
  fin_cases a <;> norm_num

private lemma sum_emb_sub_one_sq {n : ℕ} (x : Fin n → Fin 3) :
    ∑ i : Fin n, (emb x i - 1) ^ 2 = (n : ℝ) - (onesCount x : ℝ) := by
  have h1 : ∀ i : Fin n, (emb x i - 1) ^ 2 = (1 : ℝ) - if x i = 1 then (1 : ℝ) else 0 :=
    fun i => coord_sub_one_sq (x i)
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_boole]
  rfl

private lemma slice_no_three_collinear {n k : ℕ}
    {x y z : Fin n → Fin 3} (hx : x ∈ slice n k) (hy : y ∈ slice n k) (hz : z ∈ slice n k)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({emb x, emb y, emb z} : Set (Fin n → ℝ)) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hv⟩
  rcases hv (emb x) (by simp) with ⟨r₁, hr₁⟩
  rcases hv (emb y) (by simp) with ⟨r₂, hr₂⟩
  rcases hv (emb z) (by simp) with ⟨r₃, hr₃⟩
  simp only [vadd_eq_add] at hr₁ hr₂ hr₃
  have hr₁₂ : r₁ ≠ r₂ := by
    intro h; subst h
    exact hxy (emb_injective (hr₁.trans hr₂.symm))
  have hr₁₃ : r₁ ≠ r₃ := by
    intro h; subst h
    exact hxz (emb_injective (hr₁.trans hr₃.symm))
  have hr₂₃ : r₂ ≠ r₃ := by
    intro h; subst h
    exact hyz (emb_injective (hr₂.trans hr₃.symm))
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_add] at hr₁ hr₂
    exact hxy (emb_injective (hr₁.trans hr₂.symm))
  have hA_pos : 0 < ∑ i : Fin n, (v i) ^ 2 := by
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
      by_contra h
      exact hv_ne (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    have hsq : 0 < (v i₀) ^ 2 := sq_pos_of_ne_zero hi₀
    exact lt_of_lt_of_le hsq
      (Finset.single_le_sum (f := fun i : Fin n => (v i) ^ 2)
        (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀))
  set A : ℝ := ∑ i : Fin n, (v i) ^ 2
  set B : ℝ := 2 * ∑ i : Fin n, v i * (p₀ i - 1)
  set C : ℝ := ∑ i : Fin n, (p₀ i - 1) ^ 2
  have hquad : ∀ (w : Fin n → Fin 3) (r : ℝ), w ∈ slice n k → emb w = r • v + p₀ →
      A * r ^ 2 + B * r + C = (n : ℝ) - (k : ℝ) := by
    intro w r hw hr
    have hwk : onesCount w = k := (Finset.mem_filter.mp hw).2
    have hsum : ∑ i : Fin n, (emb w i - 1) ^ 2 = (n : ℝ) - (k : ℝ) := by
      rw [sum_emb_sub_one_sq, hwk]
    rw [← hsum]
    have hpt : ∀ i : Fin n, (emb w i - 1) ^ 2 =
        (v i) ^ 2 * r ^ 2 + (2 * (v i * (p₀ i - 1))) * r + (p₀ i - 1) ^ 2 := by
      intro i
      have hi : emb w i = r * v i + p₀ i := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hr i
      rw [hi]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  have h1 := hquad x r₁ hx hr₁
  have h2 := hquad y r₂ hy hr₂
  have h3 := hquad z r₃ hz hr₃
  have h12 : (r₂ - r₁) * (A * (r₂ + r₁) + B) = 0 := by linarith
  have h13 : (r₃ - r₁) * (A * (r₃ + r₁) + B) = 0 := by linarith
  have h12' : A * (r₂ + r₁) + B = 0 :=
    (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hr₁₂.symm)
  have h13' : A * (r₃ + r₁) + B = 0 :=
    (mul_eq_zero.mp h13).resolve_left (sub_ne_zero.mpr hr₁₃.symm)
  have h23 : A * (r₃ - r₂) = 0 := by linarith
  rcases mul_eq_zero.mp h23 with hA0 | hr0
  · linarith
  · exact hr₂₃ (sub_eq_zero.mp hr0).symm

private lemma slice_card_le_f3 (n k : ℕ) : (slice n k).card ≤ f3 n := by
  unfold f3
  apply le_csSup
  · refine ⟨3 ^ n, ?_⟩
    rintro m ⟨A, _, rfl⟩
    calc A.card ≤ (Finset.univ : Finset (Fin n → Fin 3)).card := Finset.card_le_univ A
      _ = 3 ^ n := by simp
  · refine ⟨slice n k, ?_, rfl⟩
    intro x hx y hy z hz hxy hxz hyz
    exact slice_no_three_collinear hx hy hz hxy hxz hyz

private noncomputable def centered (a : Fin 3) : ℝ :=
  (if a = 1 then (1 : ℝ) else 0) - 1 / 3

private lemma sum_centered : ∑ a : Fin 3, centered a = 0 := by
  rw [Fin.sum_univ_three]
  norm_num [centered]

private lemma sum_centered_sq : ∑ a : Fin 3, centered a * centered a = 2 / 3 := by
  rw [Fin.sum_univ_three]
  norm_num [centered]

private lemma onesCount_sub_third {n : ℕ} (x : Fin n → Fin 3) :
    (onesCount x : ℝ) - (n : ℝ) / 3 = ∑ i : Fin n, centered (x i) := by
  unfold centered onesCount
  rw [Finset.sum_sub_distrib, Finset.sum_boole]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_centered_mul_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ x : Fin n → Fin 3, centered (x i) * centered (x j) = 0 := by
  let F : Fin n → Fin 3 → ℝ := fun k a =>
    if k = i then centered a else if k = j then centered a else 1
  have hprod : ∀ x : Fin n → Fin 3,
      ∏ k : Fin n, F k (x k) = centered (x i) * centered (x j) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun k => F k (x k)) (Finset.mem_univ i)]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => F k (x k)) hj]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, F k (x k) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [F, hki, hkj]
    rw [hrest, mul_one]
    simp [F, hij.symm]
  simp_rw [← hprod]
  rw [← Fintype.prod_sum F]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [F, sum_centered]

private lemma sum_centered_mul_eq {n : ℕ} (i : Fin n) :
    ∑ x : Fin n → Fin 3, centered (x i) * centered (x i) = (2 / 9 : ℝ) * (3 : ℝ) ^ n := by
  let F : Fin n → Fin 3 → ℝ := fun k a =>
    if k = i then centered a * centered a else 1
  have hprod : ∀ x : Fin n → Fin 3,
      ∏ k : Fin n, F k (x k) = centered (x i) * centered (x i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun k => F k (x k)) (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, F k (x k) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      simp [F, (Finset.mem_erase.mp hk).1]
    rw [hrest, mul_one]
    simp [F]
  simp_rw [← hprod]
  rw [← Fintype.prod_sum F]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ a : Fin 3, F k a) (Finset.mem_univ i)]
  have hi_sum : ∑ a : Fin 3, F i a = 2 / 3 := by
    simpa [F] using sum_centered_sq
  have hrest : ∏ k ∈ Finset.univ.erase i, ∑ a : Fin 3, F k a = (3 : ℝ) ^ (n - 1) := by
    have hterm : ∀ k ∈ Finset.univ.erase i, ∑ a : Fin 3, F k a = (3 : ℝ) := by
      intro k hk
      simp [F, (Finset.mem_erase.mp hk).1]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [hi_sum, hrest]
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos i)
  have hpow : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow]
  ring

private lemma sum_onesCount_variance (n : ℕ) :
    ∑ x : Fin n → Fin 3, ((onesCount x : ℝ) - (n : ℝ) / 3) ^ 2 =
      (2 * (n : ℝ) / 9) * (3 : ℝ) ^ n := by
  simp_rw [onesCount_sub_third, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      ∑ i : Fin n, ∑ x : Fin n → Fin 3, ∑ j : Fin n, centered (x i) * centered (x j) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → Fin 3, centered (x i) * centered (x j) := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, ∑ x : Fin n → Fin 3, centered (x i) * centered (x j) =
        (2 / 9 : ℝ) * (3 : ℝ) ^ n := by
    intro i
    rw [Finset.sum_eq_single i]
    · exact sum_centered_mul_eq i
    · intro j _ hji
      exact sum_centered_mul_ne hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma moser_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) ^ n / √(n : ℝ) ≤ 4 * (f3 n : ℝ) := by
  let Good : Finset (Fin n → Fin 3) :=
    Finset.univ.filter (fun x => |((onesCount x : ℝ) - (n : ℝ) / 3)| < √(n : ℝ))
  let Bad : Finset (Fin n → Fin 3) :=
    Finset.univ.filter (fun x => ¬ (|((onesCount x : ℝ) - (n : ℝ) / 3)| < √(n : ℝ)))
  have hcard_add : Good.card + Bad.card = 3 ^ n := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact h2 h1
    have hunion : Good ∪ Bad = Finset.univ := by
      ext x
      simp [Good, Bad]
      exact lt_or_ge _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hbad_le : (Bad.card : ℝ) * (n : ℝ) ≤ (2 * (n : ℝ) / 9) * (3 : ℝ) ^ n := by
    calc (Bad.card : ℝ) * (n : ℝ)
        = ∑ _ ∈ Bad, (n : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ Bad, ((onesCount x : ℝ) - (n : ℝ) / 3) ^ 2 := by
          apply Finset.sum_le_sum
          intro x hx
          have hge : √(n : ℝ) ≤ |((onesCount x : ℝ) - (n : ℝ) / 3)| :=
            not_lt.mp (Finset.mem_filter.mp hx).2
          have hsq : (√(n : ℝ)) ^ 2 ≤ |((onesCount x : ℝ) - (n : ℝ) / 3)| ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
          rwa [Real.sq_sqrt (le_of_lt hn_pos), sq_abs] at hsq
      _ ≤ ∑ x : Fin n → Fin 3, ((onesCount x : ℝ) - (n : ℝ) / 3) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad)
          intro x _ _
          exact sq_nonneg _
      _ = (2 * (n : ℝ) / 9) * (3 : ℝ) ^ n := sum_onesCount_variance n
  have hbad_bound : (Bad.card : ℝ) ≤ (2 / 9 : ℝ) * (3 : ℝ) ^ n := by
    nlinarith
  have hgood_bound : (7 / 9 : ℝ) * (3 : ℝ) ^ n ≤ (Good.card : ℝ) := by
    have hcard_cast : (Good.card : ℝ) + (Bad.card : ℝ) = (3 : ℝ) ^ n := by
      exact_mod_cast hcard_add
    linarith
  let K : Finset ℕ :=
    (Finset.range (n + 1)).filter (fun k => |((k : ℝ) - (n : ℝ) / 3)| < √(n : ℝ))
  have hGood_sub : Good ⊆ K.biUnion (slice n) := by
    intro x hx
    rw [Finset.mem_biUnion]
    refine ⟨onesCount x, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, (Finset.mem_filter.mp hx).2⟩
      have hle : onesCount x ≤ n := by
        calc onesCount x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      omega
    · simp [slice]
  have hGood_le_Kf : Good.card ≤ K.card * f3 n := by
    calc Good.card
        ≤ (K.biUnion (slice n)).card := Finset.card_le_card hGood_sub
      _ ≤ ∑ k ∈ K, (slice n k).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ K, f3 n := Finset.sum_le_sum (fun k _ => slice_card_le_f3 n k)
      _ = K.card * f3 n := by simp
  have hK_bound : (K.card : ℝ) ≤ 3 * √(n : ℝ) := by
    by_cases hK : K.Nonempty
    · set m : ℕ := K.min' hK
      have hm_mem : m ∈ K := Finset.min'_mem K hK
      have hm_abs : |((m : ℝ) - (n : ℝ) / 3)| < √(n : ℝ) := (Finset.mem_filter.mp hm_mem).2
      set M : ℕ := ⌊2 * √(n : ℝ)⌋₊ + 1
      have hK_sub : K ⊆ Finset.Ico m (m + M) := by
        intro k hk
        rw [Finset.mem_Ico]
        refine ⟨Finset.min'_le K k hk, ?_⟩
        have hk_abs : |((k : ℝ) - (n : ℝ) / 3)| < √(n : ℝ) := (Finset.mem_filter.mp hk).2
        have hdiff : (k : ℝ) - (m : ℝ) < 2 * √(n : ℝ) := by
          have hk1 := (abs_lt.mp hk_abs).2
          have hm1 := (abs_lt.mp hm_abs).1
          linarith
        have hM : 2 * √(n : ℝ) < (M : ℝ) := by
          simpa [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * √(n : ℝ))
        have hlt_real : (k : ℝ) < ((m + M : ℕ) : ℝ) := by
          push_cast
          linarith
        exact Nat.cast_lt.mp hlt_real
      have hK_card : K.card ≤ M := by
        calc K.card ≤ (Finset.Ico m (m + M)).card := Finset.card_le_card hK_sub
          _ = M := by simp
      have hK_real : (K.card : ℝ) ≤ 2 * √(n : ℝ) + 1 := by
        have h1 : (K.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hK_card
        have h2 : (⌊2 * √(n : ℝ)⌋₊ : ℝ) ≤ 2 * √(n : ℝ) :=
          Nat.floor_le (by positivity)
        have h3 : (M : ℝ) = (⌊2 * √(n : ℝ)⌋₊ : ℝ) + 1 := by
          simp [M]
        linarith
      have h1_le_sqrt : (1 : ℝ) ≤ √(n : ℝ) := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact Real.one_le_sqrt.mpr h1n
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hK]
      simp
  have hmain : (7 / 9 : ℝ) * (3 : ℝ) ^ n ≤ 3 * √(n : ℝ) * (f3 n : ℝ) := by
    have h1 : (Good.card : ℝ) ≤ (K.card : ℝ) * (f3 n : ℝ) := by exact_mod_cast hGood_le_Kf
    have hf_nonneg : (0 : ℝ) ≤ (f3 n : ℝ) := Nat.cast_nonneg _
    have h2 : (K.card : ℝ) * (f3 n : ℝ) ≤ 3 * √(n : ℝ) * (f3 n : ℝ) :=
      mul_le_mul_of_nonneg_right hK_bound hf_nonneg
    linarith
  rw [div_le_iff₀ hsqrt_pos]
  have hf_nonneg : (0 : ℝ) ≤ (f3 n : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem erdos_185.variants.moser :
    (fun n : ℕ => (3 : ℝ) ^ n / √n) =O[atTop] fun n : ℕ => (f3 n : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro n hn
  have h1 : 0 ≤ (3 : ℝ) ^ n / √(n : ℝ) := by positivity
  have h2 : 0 ≤ (f3 n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  exact moser_lower_bound hn

end Erdos185
