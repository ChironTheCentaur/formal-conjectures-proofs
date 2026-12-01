module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics Topology
open scoped Nat

namespace Green87

def FixesSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ s : Finset (Fin n), s.card = k ∧ s.image σ = s

noncomputable def i (n k : ℕ) : ℝ :=
  (Nat.card {σ : Equiv.Perm (Fin n) // FixesSet σ k} : ℝ) / (Nat.card (Equiv.Perm (Fin n)) : ℝ)

section Helpers

/-! ### Part 1: Short-cycle weights and the alternating convolution sequence `g` -/

private def weight (k : ℕ) (a : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, (j.val + 1) * a j

private lemma weight_zero (k : ℕ) : weight k 0 = 0 := by
  simp [weight]

private lemma weight_eq_zero_iff (k : ℕ) {a : Fin k → ℕ} : weight k a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hj := Finset.sum_eq_zero_iff.mp h j (Finset.mem_univ j)
    have hpos : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
    exact (Nat.mul_eq_zero.mp hj).resolve_left hpos
  · rintro rfl
    exact weight_zero k

private lemma weight_add (k : ℕ) (a b : Fin k → ℕ) :
    weight k (a + b) = weight k a + weight k b := by
  simp [weight, mul_add, Finset.sum_add_distrib]

private def box (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter (fun a => weight k a ≤ n)

private lemma mem_box {k n : ℕ} {a : Fin k → ℕ} : a ∈ box k n ↔ weight k a ≤ n := by
  simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h j
  have h1 : a j ≤ (j.val + 1) * a j := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h2 : (j.val + 1) * a j ≤ weight k a :=
    Finset.single_le_sum (f := fun i : Fin k => (i.val + 1) * a i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma zero_mem_box (k n : ℕ) : (0 : Fin k → ℕ) ∈ box k n := by
  rw [mem_box, weight_zero]
  exact Nat.zero_le n

private def denomNat (k : ℕ) (a : Fin k → ℕ) : ℕ :=
  ∏ j : Fin k, ((j.val + 1) ^ a j * (a j)!)

private lemma denomNat_pos (k : ℕ) (a : Fin k → ℕ) : 0 < denomNat k a := by
  unfold denomNat
  apply Finset.prod_pos
  intro j _
  exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.factorial_pos _)

private lemma denomNat_zero (k : ℕ) : denomNat k 0 = 1 := by
  simp [denomNat]

private noncomputable def w (k : ℕ) (a : Fin k → ℕ) : ℝ :=
  (1 : ℝ) / (denomNat k a : ℝ)

private lemma w_zero (k : ℕ) : w k 0 = 1 := by
  simp [w, denomNat_zero]

private lemma w_nonneg (k : ℕ) (a : Fin k → ℕ) : 0 ≤ w k a := by
  unfold w
  positivity

private lemma w_eq_prod (k : ℕ) (a : Fin k → ℕ) :
    w k a = ∏ j : Fin k, ((1 / (j.val + 1 : ℝ)) ^ a j / ((a j)! : ℝ)) := by
  unfold w denomNat
  push_cast
  rw [one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_inv, one_div, inv_pow, div_eq_mul_inv]

private lemma summable_w (k : ℕ) : Summable (w k) := by
  let f : Fin k → ℕ → ℝ := fun j m => (1 / (j.val + 1 : ℝ)) ^ m / (m ! : ℝ)
  have hf_nonneg : ∀ j m, 0 ≤ f j m := fun j m => by
    dsimp only [f]
    positivity
  have hf_sum : ∀ j, Summable (f j) := fun j => Real.summable_pow_div_factorial _
  refine summable_of_sum_le (fun a => w_nonneg k a)
    (c := ∏ j : Fin k, ∑' m : ℕ, f j m) fun u => ?_
  let M : ℕ := u.sup fun a => Finset.univ.sup a
  have hu_sub : u ⊆ Fintype.piFinset fun _ : Fin k => Finset.range (M + 1) := by
    intro a ha
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range]
    have h1 : a j ≤ Finset.univ.sup a := Finset.le_sup (f := a) (Finset.mem_univ j)
    have h2 : Finset.univ.sup a ≤ M := Finset.le_sup (f := fun b => Finset.univ.sup b) ha
    omega
  calc
    ∑ a ∈ u, w k a ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)), w k a :=
      Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun a _ _ => w_nonneg k a
    _ = ∑ a ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1)), ∏ j : Fin k, f j (a j) := by
      refine Finset.sum_congr rfl fun a _ => w_eq_prod k a
    _ = ∏ j : Fin k, ∑ m ∈ Finset.range (M + 1), f j m := by
      rw [Finset.prod_univ_sum]
    _ ≤ ∏ j : Fin k, ∑' m : ℕ, f j m := by
      refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun m _ => hf_nonneg j m) ?_
      intro j _
      exact (hf_sum j).sum_le_tsum (Finset.range (M + 1)) (fun m _ => hf_nonneg j m)

private def sSign (k : ℕ) (a : Fin k → ℕ) : ℝ :=
  (-1 : ℝ) ^ (∑ j : Fin k, a j)

private lemma norm_sSign (k : ℕ) (a : Fin k → ℕ) : ‖sSign k a‖ = 1 := by
  simp [sSign]

private noncomputable def g (k r : ℕ) : ℝ :=
  ∑ a ∈ box k r, sSign k a * w k a

private lemma one_dim_binomial (d : ℝ) (hd : d ≠ 0) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ m * (1 / (d ^ (N - m) * ((N - m)! : ℝ))) * (1 / (d ^ m * (m ! : ℝ))) =
    if N = 0 then 1 else 0 := by
  have hfacN : (N ! : ℝ) ≠ 0 := by positivity
  have hdN : d ^ N ≠ 0 := pow_ne_zero N hd
  have hterm : ∀ m ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ m * (1 / (d ^ (N - m) * ((N - m)! : ℝ))) * (1 / (d ^ m * (m ! : ℝ))) =
      (1 / (d ^ N * (N ! : ℝ))) * ((-1 : ℝ) ^ m * (1 : ℝ) ^ (N - m) * (N.choose m : ℝ)) := by
    intro m hm
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow : d ^ (N - m) * d ^ m = d ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hmN]
    have hch : (N.choose m : ℝ) * (m ! : ℝ) * ((N - m)! : ℝ) = (N ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmN
    have hfm : (m ! : ℝ) ≠ 0 := by positivity
    have hfnm : ((N - m)! : ℝ) ≠ 0 := by positivity
    have hdm : d ^ m ≠ 0 := pow_ne_zero m hd
    have hdnm : d ^ (N - m) ≠ 0 := pow_ne_zero (N - m) hd
    rw [one_pow, mul_one]
    field_simp
    rw [← hch, ← hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow (-1 : ℝ) 1 N]
  simp only [neg_add_cancel]
  cases N with
  | zero => simp
  | succ N' => simp [zero_pow (Nat.succ_ne_zero N')]

private lemma sum_w_mul_g (k n : ℕ) :
    ∑ a ∈ box k n, w k a * g k (n - weight k a) = 1 := by
  let pairBox : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
    (box k n ×ˢ box k n).filter (fun p => weight k p.1 + weight k p.2 ≤ n)
  have h1 : ∑ a ∈ box k n, w k a * g k (n - weight k a) =
      ∑ p ∈ pairBox, sSign k p.2 * (w k p.1 * w k p.2) := by
    simp_rw [g, Finset.mul_sum]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_filter]
    have hfilt : (box k n).filter (fun b => weight k a + weight k b ≤ n) =
        box k (n - weight k a) := by
      ext b
      simp only [Finset.mem_filter, mem_box]
      have ha' : weight k a ≤ n := mem_box.mp ha
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  have hmaps : ∀ p ∈ pairBox, p.1 + p.2 ∈ box k n := by
    intro p hp
    simp only [pairBox, Finset.mem_filter, Finset.mem_product, mem_box] at hp ⊢
    rw [weight_add]
    exact hp.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ c ∈ box k n,
      ∑ p ∈ pairBox.filter (fun p => p.1 + p.2 = c), sSign k p.2 * (w k p.1 * w k p.2) =
      if c = 0 then 1 else 0 := by
    intro c hc
    let B : Finset (Fin k → ℕ) := Fintype.piFinset fun j : Fin k => Finset.range (c j + 1)
    have hbij : ∑ p ∈ pairBox.filter (fun p => p.1 + p.2 = c), sSign k p.2 * (w k p.1 * w k p.2) =
        ∑ b ∈ B, sSign k b * (w k (c - b) * w k b) := by
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter] at hp
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_range]
        have hj : p.1 j + p.2 j = c j := congr_fun hp.2 j
        omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_filter] at hp₁ hp₂
        ext j
        · have h1j : p₁.1 j + p₁.2 j = c j := congr_fun hp₁.2 j
          have h2j : p₂.1 j + p₂.2 j = c j := congr_fun hp₂.2 j
          have hbj : p₁.2 j = p₂.2 j := congr_fun hEq j
          omega
        · exact congr_fun hEq j
      · intro b hb
        rw [Fintype.mem_piFinset] at hb
        have hle : ∀ j, b j ≤ c j := fun j => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hb j))
        have hadd : (c - b) + b = c := by
          funext j
          exact Nat.sub_add_cancel (hle j)
        refine ⟨(c - b, b), ?_, rfl⟩
        simp only [Finset.mem_filter, pairBox, Finset.mem_product, mem_box]
        have hwc : weight k c ≤ n := mem_box.mp hc
        have hsumw : weight k (c - b) + weight k b = weight k c := by
          rw [← weight_add, hadd]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hadd⟩
      · intro p hp
        simp only [Finset.mem_filter] at hp
        have hsub : c - p.2 = p.1 := by
          funext j
          have hj : p.1 j + p.2 j = c j := congr_fun hp.2 j
          simp only [Pi.sub_apply]
          omega
        rw [hsub]
    rw [hbij]
    have hprod_term : ∀ b ∈ B,
        sSign k b * (w k (c - b) * w k b) =
        ∏ j : Fin k,
          ((-1 : ℝ) ^ b j *
            (1 / ((j.val + 1 : ℝ) ^ (c j - b j) * ((c j - b j)! : ℝ))) *
            (1 / ((j.val + 1 : ℝ) ^ b j * ((b j)! : ℝ)))) := by
      intro b _
      unfold sSign w denomNat
      push_cast
      rw [← Finset.prod_pow_eq_pow_sum]
      simp only [one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, Pi.sub_apply]
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hprod_term]
    dsimp only [B]
    rw [← Finset.prod_univ_sum (t := fun j : Fin k => Finset.range (c j + 1))
      (f := fun j m => (-1 : ℝ) ^ m *
        (1 / ((j.val + 1 : ℝ) ^ (c j - m) * ((c j - m)! : ℝ))) *
        (1 / ((j.val + 1 : ℝ) ^ m * (m ! : ℝ))))]
    have h1d : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        ∑ m ∈ Finset.range (c j + 1),
          ((-1 : ℝ) ^ m *
            (1 / ((j.val + 1 : ℝ) ^ (c j - m) * ((c j - m)! : ℝ))) *
            (1 / ((j.val + 1 : ℝ) ^ m * (m ! : ℝ)))) =
        if c j = 0 then (1 : ℝ) else 0 := by
      intro j _
      exact one_dim_binomial (j.val + 1 : ℝ) (by positivity) (c j)
    rw [Finset.prod_congr rfl h1d]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · rw [ite_eq_right hc0]
      have hex : ∃ j : Fin k, c j ≠ 0 := by
        by_contra hall
        exact hc0 (funext fun j => by_contra fun hj => hall ⟨j, hj⟩)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  rw [Finset.sum_congr rfl hfiber]
  simp [zero_mem_box k n]

private lemma g_eq_tsum (k r : ℕ) :
    g k r = ∑' a : Fin k → ℕ, if weight k a ≤ r then sSign k a * w k a else 0 := by
  symm
  rw [tsum_eq_sum (s := box k r)]
  · unfold g
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ite_eq_left (mem_box.mp ha)]
  · intro a ha
    rw [ite_eq_right (by rwa [mem_box] at ha)]

private lemma tendsto_g (k : ℕ) :
    Tendsto (fun r => g k r) atTop (𝓝 (∑' a : Fin k → ℕ, sSign k a * w k a)) := by
  simp_rw [g_eq_tsum k]
  refine tendsto_tsum_of_dominated_convergence (summable_w k) ?_ ?_
  · intro a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (weight k a)] with r hr
    rw [ite_eq_left hr]
  · refine Filter.Eventually.of_forall fun r a => ?_
    split_ifs
    · rw [norm_mul, norm_sSign, one_mul, Real.norm_of_nonneg (w_nonneg k a)]
    · rw [norm_zero]; exact w_nonneg k a

/-! ### Part 2: Short-cycle signature, `q k r`, and `q k r = g k r` -/

private def sigOf (k n : ℕ) (m : Multiset ℕ) : Fin k → ℕ :=
  fun j => if j.val = 0 then n - m.sum else m.count (j.val + 1)

private def msOf (k : ℕ) (a : Fin k → ℕ) : Multiset ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val ≠ 0), Multiset.replicate (a j) (j.val + 1)

private lemma count_msOf (k : ℕ) (a : Fin k → ℕ) (d : ℕ) :
    (msOf k a).count d =
      if h : 2 ≤ d ∧ d ≤ k then a ⟨d - 1, by omega⟩ else 0 := by
  unfold msOf
  rw [Multiset.count_sum']
  split_ifs with hd
  · let j₀ : Fin k := ⟨d - 1, by omega⟩
    have hj₀ : j₀ ∈ Finset.univ.filter (fun j : Fin k => j.val ≠ 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]
      omega
    rw [Finset.sum_eq_single j₀]
    · rw [Multiset.count_replicate, ite_eq_left (by simp [j₀]; omega)]
    · intro j hj hne
      rw [Multiset.count_replicate, ite_eq_right]
      intro heq
      apply hne
      ext
      simp only [j₀]
      omega
    · intro habs; exact absurd hj₀ habs
  · refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Multiset.count_replicate, ite_eq_right]
    intro heq
    apply hd
    exact ⟨by omega, by omega⟩

private lemma mem_msOf {k : ℕ} {a : Fin k → ℕ} {d : ℕ} (hd : d ∈ msOf k a) :
    2 ≤ d ∧ d ≤ k := by
  have hpos : 0 < (msOf k a).count d := Multiset.count_pos.mpr hd
  rw [count_msOf] at hpos
  split_ifs at hpos with h
  · exact h
  · omega

private lemma sum_msOf_add_zero {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    (msOf k a).sum + a ⟨0, hk⟩ = weight k a := by
  unfold msOf weight
  rw [Multiset.sum_sum]
  simp_rw [Multiset.sum_replicate, smul_eq_mul, mul_comm (a _)]
  have hfilt : Finset.univ.filter (fun j : Fin k => j.val ≠ 0) =
      Finset.univ.erase ⟨0, hk⟩ := by
    ext j
    simp [Fin.ext_iff]
  rw [hfilt, add_comm]
  conv_lhs => rw [← one_mul (a ⟨0, hk⟩)]
  exact Finset.add_sum_erase Finset.univ (fun j : Fin k => (j.val + 1) * a j)
    (Finset.mem_univ ⟨0, hk⟩)

private lemma multiset_prod_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ x ∈ s, f x).prod = ∏ x ∈ s, (f x).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.prod_add, ih, Finset.prod_insert ha]

private lemma prod_msOf_mul_count {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    (a ⟨0, hk⟩)! * (msOf k a).prod * (∏ d ∈ (msOf k a).toFinset, ((msOf k a).count d)!) =
    denomNat k a := by
  have hprod : (msOf k a).prod =
      ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val ≠ 0), (j.val + 1) ^ a j := by
    unfold msOf
    rw [multiset_prod_finset_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Multiset.prod_replicate]
  have hcount : ∏ d ∈ (msOf k a).toFinset, ((msOf k a).count d)! =
      ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val ≠ 0), (a j)! := by
    have hnz : ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val ≠ 0), (a j)! =
        ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val ≠ 0 ∧ a j ≠ 0), (a j)! := by
      symm
      refine Finset.prod_subset ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      · intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        have haj : a j = 0 := by tauto
        simp [haj]
    rw [hnz]
    refine Finset.prod_bij (fun d _ => (⟨d - 1, by
        have := (mem_msOf (Multiset.mem_toFinset.mp ‹d ∈ (msOf k a).toFinset›))
        omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro d hd
      have hmem : d ∈ msOf k a := Multiset.mem_toFinset.mp hd
      have hrange := mem_msOf hmem
      have hpos : 0 < (msOf k a).count d := Multiset.count_pos.mpr hmem
      rw [count_msOf, dite_eq_left hrange] at hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := mem_msOf (Multiset.mem_toFinset.mp hd₁)
      have h2 := mem_msOf (Multiset.mem_toFinset.mp hd₂)
      have hv : d₁ - 1 = d₂ - 1 := congr_arg Fin.val heq
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.val + 1, ?_, by ext; simp⟩
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, count_msOf,
        dite_eq_left ⟨by omega, by omega⟩]
      have hfeq : (⟨j.val + 1 - 1, by omega⟩ : Fin k) = j := by ext; simp
      rw [hfeq]
      omega
    · intro d hd
      have hrange := mem_msOf (Multiset.mem_toFinset.mp hd)
      rw [count_msOf, dite_eq_left hrange]
  rw [hprod, hcount, mul_assoc, ← Finset.prod_mul_distrib]
  have hfilt : Finset.univ.filter (fun j : Fin k => j.val ≠ 0) = Finset.univ.erase ⟨0, hk⟩ := by
    ext j; simp [Fin.ext_iff]
  rw [hfilt]
  unfold denomNat
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin k => (j.val + 1) ^ a j * (a j)!)
    (Finset.mem_univ ⟨0, hk⟩)]
  simp

private lemma multiset_filter_le_add_gt (m : Multiset ℕ) (k : ℕ) :
    m.filter (· ≤ k) + m.filter (k < ·) = m := by
  ext d
  simp only [Multiset.count_add, Multiset.count_filter]
  split_ifs <;> omega

private lemma filter_le_eq_msOf {k n : ℕ} {m : Multiset ℕ} (hm2 : ∀ d ∈ m, 2 ≤ d) :
    m.filter (· ≤ k) = msOf k (sigOf k n m) := by
  ext d
  rw [Multiset.count_filter, count_msOf]
  by_cases hd1 : d ≤ k
  · by_cases hd2 : 2 ≤ d
    · rw [ite_eq_left hd1, dite_eq_left ⟨hd2, hd1⟩]
      simp only [sigOf]
      have hne : (⟨d - 1, by omega⟩ : Fin k).val ≠ 0 := by simp; omega
      rw [ite_eq_right hne]
      congr 1
      omega
    · rw [ite_eq_left hd1, dite_eq_right (fun h => hd2 h.1)]
      exact Multiset.count_eq_zero.mpr fun hmem => hd2 (hm2 d hmem)
  · rw [ite_eq_right hd1, dite_eq_right (fun h => hd1 h.2)]

private lemma weight_sigOf_add_filter_gt {k n : ℕ} (hk : 0 < k) {m : Multiset ℕ}
    (hm1 : m.sum ≤ n) (hm2 : ∀ d ∈ m, 2 ≤ d) :
    weight k (sigOf k n m) + (m.filter (k < ·)).sum = n := by
  rw [← sum_msOf_add_zero hk (sigOf k n m), ← filter_le_eq_msOf hm2]
  have h0 : sigOf k n m ⟨0, hk⟩ = n - m.sum := by simp [sigOf]
  rw [h0]
  have hsum : (m.filter (· ≤ k)).sum + (m.filter (k < ·)).sum = m.sum := by
    rw [← Multiset.sum_add, multiset_filter_le_add_gt]
  omega

private lemma sigOf_msOf_add {k n : ℕ} (hk : 0 < k) {a : Fin k → ℕ} (ha : weight k a ≤ n)
    {ml : Multiset ℕ} (hml1 : ∀ d ∈ ml, k < d) (hml2 : ml.sum = n - weight k a) :
    (msOf k a + ml).sum ≤ n ∧ (∀ d ∈ msOf k a + ml, 2 ≤ d) ∧ sigOf k n (msOf k a + ml) = a := by
  have hsum_ms : (msOf k a).sum + a ⟨0, hk⟩ = weight k a := sum_msOf_add_zero hk a
  have hsum_tot : (msOf k a + ml).sum = n - a ⟨0, hk⟩ := by
    rw [Multiset.sum_add, hml2]; omega
  refine ⟨by omega, ?_, ?_⟩
  · intro d hd
    rcases Multiset.mem_add.mp hd with h1 | h2
    · exact (mem_msOf h1).1
    · have := hml1 d h2; omega
  · funext j
    simp only [sigOf]
    split_ifs with hj0
    · have hj : j = ⟨0, hk⟩ := Fin.ext hj0
      rw [hj, hsum_tot]
      omega
    · rw [Multiset.count_add, count_msOf, dite_eq_left ⟨by omega, by omega⟩]
      have hfeq : (⟨j.val + 1 - 1, by omega⟩ : Fin k) = j := by ext; simp
      have hml0 : ml.count (j.val + 1) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        have := hml1 _ hmem
        omega
      rw [hfeq, hml0, add_zero]

private lemma denom_msOf_add {k n : ℕ} (hk : 0 < k) {a : Fin k → ℕ} (ha : weight k a ≤ n)
    {ml : Multiset ℕ} (hml1 : ∀ d ∈ ml, k < d) (hml2 : ml.sum = n - weight k a) :
    (n - (msOf k a + ml).sum)! * (msOf k a + ml).prod *
      (∏ d ∈ (msOf k a + ml).toFinset, ((msOf k a + ml).count d)!) =
    denomNat k a *
      (((n - weight k a) - ml.sum)! * ml.prod * (∏ d ∈ ml.toFinset, (ml.count d)!)) := by
  have hsum_ms : (msOf k a).sum + a ⟨0, hk⟩ = weight k a := sum_msOf_add_zero hk a
  have hsub1 : n - (msOf k a + ml).sum = a ⟨0, hk⟩ := by
    rw [Multiset.sum_add, hml2]; omega
  have hsub2 : (n - weight k a) - ml.sum = 0 := by omega
  have hdisj : Disjoint (msOf k a).toFinset ml.toFinset := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := (mem_msOf (Multiset.mem_toFinset.mp hd1)).2
    have h2 := hml1 d (Multiset.mem_toFinset.mp hd2)
    omega
  have hcount_prod :
      ∏ d ∈ (msOf k a + ml).toFinset, ((msOf k a + ml).count d)! =
      (∏ d ∈ (msOf k a).toFinset, ((msOf k a).count d)!) *
        (∏ d ∈ ml.toFinset, (ml.count d)!) := by
    rw [Multiset.toFinset_add, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun d hd => ?_
      have h1 := (mem_msOf (Multiset.mem_toFinset.mp hd)).2
      have hml0 : ml.count d = 0 := Multiset.count_eq_zero.mpr fun hm => by
        have := hml1 d hm; omega
      rw [Multiset.count_add, hml0, add_zero]
    · refine Finset.prod_congr rfl fun d hd => ?_
      have h2 := hml1 d (Multiset.mem_toFinset.mp hd)
      have hms0 : (msOf k a).count d = 0 := Multiset.count_eq_zero.mpr fun hm => by
        have := (mem_msOf hm).2; omega
      rw [Multiset.count_add, hms0, zero_add]
  rw [hsub1, hsub2, Nat.factorial_zero, one_mul, Multiset.prod_add, hcount_prod,
    ← prod_msOf_mul_count hk a]
  ring

private lemma card_cycleType_msOf_add {k n : ℕ} (hk : 0 < k) {a : Fin k → ℕ} (ha : weight k a ≤ n)
    {ml : Multiset ℕ} (hml1 : ∀ d ∈ ml, k < d) (hml2 : ml.sum = n - weight k a) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = msOf k a + ml)).card : ℝ) /
      (n ! : ℝ) =
    w k a *
      (((Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - weight k a)) => τ.cycleType = ml)).card : ℝ) /
        ((n - weight k a)! : ℝ)) := by
  have hvalid := sigOf_msOf_add hk ha hml1 hml2
  have hml2_ge : ∀ d ∈ ml, 2 ≤ d := fun d hd => by have := hml1 d hd; omega
  have h1 := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) (msOf k a + ml)
  have h2 := Equiv.Perm.card_of_cycleType_mul_eq (Fin (n - weight k a)) ml
  simp only [Fintype.card_fin] at h1 h2
  rw [ite_eq_left ⟨hvalid.1, hvalid.2.1⟩] at h1
  rw [ite_eq_left ⟨le_of_eq hml2, hml2_ge⟩] at h2
  have hden := denom_msOf_add hk ha hml1 hml2
  set D₂ : ℕ := ((n - weight k a) - ml.sum)! * ml.prod * (∏ d ∈ ml.toFinset, (ml.count d)!)
  have hD₂_pos : 0 < D₂ := by
    have hprod_pos : 0 < ml.prod := Multiset.prod_pos fun d hd => by have := hml2_ge d hd; omega
    have hcnt_pos : 0 < ∏ d ∈ ml.toFinset, (ml.count d)! :=
      Finset.prod_pos fun d _ => Nat.factorial_pos _
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hprod_pos) hcnt_pos
  have h1R : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = msOf k a + ml)).card : ℝ) *
      ((denomNat k a : ℝ) * (D₂ : ℝ)) = (n ! : ℝ) := by
    have hnat : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = msOf k a + ml)).card *
        (denomNat k a * D₂) = n ! := by
      rw [← hden]; exact h1
    exact_mod_cast hnat
  have h2R : ((Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - weight k a)) => τ.cycleType = ml)).card : ℝ) *
      (D₂ : ℝ) = ((n - weight k a)! : ℝ) := by
    exact_mod_cast h2
  have hn_ne : (n ! : ℝ) ≠ 0 := by positivity
  have hr_ne : ((n - weight k a)! : ℝ) ≠ 0 := by positivity
  have hda_ne : (denomNat k a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denomNat_pos k a).ne'
  have hD₂_ne : (D₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₂_pos.ne'
  unfold w
  have hc1 : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = msOf k a + ml)).card : ℝ) /
      (n ! : ℝ) = 1 / ((denomNat k a : ℝ) * (D₂ : ℝ)) := by
    rw [div_eq_div_iff hn_ne (mul_ne_zero hda_ne hD₂_ne), one_mul, h1R]
  have hc2 : ((Finset.univ.filter (fun τ : Equiv.Perm (Fin (n - weight k a)) => τ.cycleType = ml)).card : ℝ) /
      ((n - weight k a)! : ℝ) = 1 / (D₂ : ℝ) := by
    rw [div_eq_div_iff hr_ne hD₂_ne, one_mul, h2R]
  rw [hc1, hc2]
  field_simp

private def NoShortCycles (k : ℕ) {r : ℕ} (τ : Equiv.Perm (Fin r)) : Prop :=
  (∀ d ∈ τ.cycleType, k < d) ∧ τ.cycleType.sum = r

private noncomputable def q (k r : ℕ) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter (fun τ : Equiv.Perm (Fin r) => NoShortCycles k τ)).card : ℝ) /
      (r ! : ℝ)

private lemma q_nonneg (k r : ℕ) : 0 ≤ q k r := by
  unfold q; positivity

private lemma q_le_one (k r : ℕ) : q k r ≤ 1 := by
  classical
  unfold q
  rw [div_le_one (by positivity : (0 : ℝ) < (r ! : ℝ))]
  have hle : (Finset.univ.filter (fun τ : Equiv.Perm (Fin r) => NoShortCycles k τ)).card ≤ r ! := by
    calc
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin r) => NoShortCycles k τ)).card
          ≤ (Finset.univ : Finset (Equiv.Perm (Fin r))).card := Finset.card_filter_le _ _
      _ = Fintype.card (Equiv.Perm (Fin r)) := Finset.card_univ
      _ = r ! := by rw [Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hle

private noncomputable def P (k n : ℕ) (a : Fin k → ℕ) : ℝ :=
  ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => sigOf k n σ.cycleType = a)).card : ℝ) /
    (n ! : ℝ)

private lemma P_eq_w_mul_q {k n : ℕ} (hk : 0 < k) {a : Fin k → ℕ} (ha : weight k a ≤ n) :
    P k n a = w k a * q k (n - weight k a) := by
  classical
  set r := n - weight k a with hr_def
  let S_r : Finset (Equiv.Perm (Fin r)) :=
    Finset.univ.filter (fun τ : Equiv.Perm (Fin r) => NoShortCycles k τ)
  let T : Finset (Multiset ℕ) := S_r.image Equiv.Perm.cycleType
  have hT_mem : ∀ ml ∈ T, (∀ d ∈ ml, k < d) ∧ ml.sum = r := by
    intro ml hml
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hml
    exact (Finset.mem_filter.mp hτ).2
  have hq_sum : q k r =
      ∑ ml ∈ T,
        ((Finset.univ.filter (fun τ : Equiv.Perm (Fin r) => τ.cycleType = ml)).card : ℝ) /
          (r ! : ℝ) := by
    unfold q
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    have hcard : S_r.card = ∑ ml ∈ T, (S_r.filter (fun τ => τ.cycleType = ml)).card :=
      Finset.card_eq_sum_card_fiberwise (fun τ hτ => Finset.mem_image_of_mem _ hτ)
    change (S_r.card : ℝ) = _
    rw [hcard]
    push_cast
    refine Finset.sum_congr rfl fun ml hml => ?_
    congr 2
    ext τ
    simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hT_mem _ hml
  let S_n : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => sigOf k n σ.cycleType = a)
  have hmaps : ∀ σ ∈ S_n, σ.cycleType.filter (k < ·) ∈ T := by
    intro σ hσ
    have hsig : sigOf k n σ.cycleType = a := (Finset.mem_filter.mp hσ).2
    let ml := σ.cycleType.filter (k < ·)
    have hml1 : ∀ d ∈ ml, k < d := fun d hd => (Multiset.mem_filter.mp hd).2
    have hml2 : ml.sum = r := by
      have htot := weight_sigOf_add_filter_gt hk (by simpa using σ.sum_cycleType_le)
        (fun d hd => Equiv.Perm.two_le_of_mem_cycleType hd)
      rw [hsig] at htot
      dsimp only [ml]
      omega
    have hex : ∃ τ : Equiv.Perm (Fin r), τ.cycleType = ml := by
      rw [Equiv.Perm.exists_with_cycleType_iff]
      refine ⟨by simpa using le_of_eq hml2, fun d hd => ?_⟩
      have := hml1 d hd; omega
    obtain ⟨τ, hτ⟩ := hex
    refine Finset.mem_image.mpr ⟨τ, ?_, hτ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [NoShortCycles, hτ]; exact ⟨hml1, hml2⟩⟩
  have hP_sum : P k n a =
      ∑ ml ∈ T,
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = msOf k a + ml)).card : ℝ) /
          (n ! : ℝ) := by
    unfold P
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    have hcard : S_n.card =
        ∑ ml ∈ T, (S_n.filter (fun σ => σ.cycleType.filter (k < ·) = ml)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    change (S_n.card : ℝ) = _
    rw [hcard]
    push_cast
    refine Finset.sum_congr rfl fun ml hml => ?_
    congr 2
    ext σ
    simp only [S_n, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hsig, hgt⟩
      have hle : σ.cycleType.filter (· ≤ k) = msOf k a := by
        rw [← hsig]
        exact filter_le_eq_msOf (fun d hd => Equiv.Perm.two_le_of_mem_cycleType hd)
      rw [← multiset_filter_le_add_gt σ.cycleType k, hle, hgt]
    · intro hct
      have hml_prop := hT_mem ml hml
      refine ⟨?_, ?_⟩
      · rw [hct]
        exact (sigOf_msOf_add hk ha hml_prop.1 hml_prop.2).2.2
      · rw [hct, Multiset.filter_add]
        have hf1 : (msOf k a).filter (k < ·) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro d hd
          have := (mem_msOf hd).2
          omega
        have hf2 : ml.filter (k < ·) = ml :=
          Multiset.filter_eq_self.mpr fun d hd => hml_prop.1 d hd
        rw [hf1, zero_add, hf2]
  rw [hP_sum, hq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ml hml => ?_
  have hml_prop := hT_mem ml hml
  exact card_cycleType_msOf_add hk ha hml_prop.1 hml_prop.2

private lemma sum_P_eq_one {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∑ a ∈ box k n, P k n a = 1 := by
  unfold P
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      sigOf k n σ.cycleType ∈ box k n := by
    intro σ _
    rw [mem_box]
    have htot := weight_sigOf_add_filter_gt hk (by simpa using σ.sum_cycleType_le)
      (fun d hd => Equiv.Perm.two_le_of_mem_cycleType hd)
    omega
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ a ∈ box k n,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => sigOf k n σ.cycleType = a)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hcard_univ : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n ! := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_sum, ← hcard, hcard_univ, div_self (by positivity)]

private lemma sum_w_mul_q {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∑ a ∈ box k n, w k a * q k (n - weight k a) = 1 := by
  rw [← sum_P_eq_one hk n]
  refine Finset.sum_congr rfl fun a ha => (P_eq_w_mul_q hk (mem_box.mp ha)).symm

private lemma q_eq_g {k : ℕ} (hk : 0 < k) (n : ℕ) : q k n = g k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hq := sum_w_mul_q hk n
    have hg := sum_w_mul_g k n
    rw [← Finset.add_sum_erase _ _ (zero_mem_box k n)] at hq hg
    simp only [w_zero, one_mul, weight_zero, Nat.sub_zero] at hq hg
    have hsum_eq :
        ∑ a ∈ (box k n).erase 0, w k a * q k (n - weight k a) =
        ∑ a ∈ (box k n).erase 0, w k a * g k (n - weight k a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hmem : weight k a ≤ n := mem_box.mp (Finset.mem_erase.mp ha).2
      have hwpos : 0 < weight k a := Nat.pos_of_ne_zero (mt (weight_eq_zero_iff k).mp hne)
      rw [ih (n - weight k a) (by omega)]
    linarith

private lemma tendsto_q {k : ℕ} (hk : 0 < k) :
    Tendsto (fun r => q k r) atTop (𝓝 (∑' a : Fin k → ℕ, sSign k a * w k a)) := by
  have hfun : (fun r => q k r) = (fun r => g k r) := funext fun r => q_eq_g hk r
  rw [hfun]
  exact tendsto_g k

/-! ### Part 3: Characterization of `FixesSet` and convergence of `i n k` -/

private def GoodSig (k : ℕ) (a : Fin k → ℕ) : Prop :=
  ∃ b : Fin k → ℕ, (∀ j, b j ≤ a j) ∧ weight k b = k

private lemma image_eq_self_iff_forall_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    s.image σ = s ↔ ∀ x ∈ s, σ x ∈ s := by
  constructor
  · intro himg x hx
    rw [← himg]
    exact Finset.mem_image_of_mem σ hx
  · intro hclosed
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hclosed) ?_
    rw [Finset.card_image_of_injective s σ.injective]

private lemma pow_mem_of_closed {n : ℕ} {σ : Equiv.Perm (Fin n)} {s : Finset (Fin n)}
    (hclosed : ∀ x ∈ s, σ x ∈ s) : ∀ m : ℕ, ∀ x ∈ s, (σ ^ m) x ∈ s := by
  intro m
  induction m with
  | zero => intro x hx; simpa using hx
  | succ m ih =>
    intro x hx
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hclosed _ (ih x hx)

private lemma cycle_pow_eq_perm_pow {n : ℕ} {σ c : Equiv.Perm (Fin n)}
    (hc : c ∈ σ.cycleFactorsFinset) {x : Fin n} (hx : x ∈ c.support) :
    ∀ m : ℕ, (c ^ m) x ∈ c.support ∧ (c ^ m) x = (σ ^ m) x := by
  have hagree : ∀ y ∈ c.support, c y = σ y := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  intro m
  induction m with
  | zero => exact ⟨hx, rfl⟩
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
    refine ⟨Equiv.Perm.apply_mem_support.mpr ih.1, ?_⟩
    rw [hagree _ ih.1, ih.2]

private lemma cycle_support_subset_of_closed {n : ℕ} {σ c : Equiv.Perm (Fin n)}
    {s : Finset (Fin n)} (hclosed : ∀ x ∈ s, σ x ∈ s)
    (hc : c ∈ σ.cycleFactorsFinset) {x : Fin n} (hxc : x ∈ c.support) (hxs : x ∈ s) :
    c.support ⊆ s := by
  have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  intro y hy
  have hsc : c.SameCycle x y := hcyc.sameCycle (Equiv.Perm.mem_support.mp hxc)
    (Equiv.Perm.mem_support.mp hy)
  obtain ⟨m, _, _, rfl⟩ := hsc.exists_pow_eq c
  rw [(cycle_pow_eq_perm_pow hc hxc m).2]
  exact pow_mem_of_closed hclosed m x hxs

private lemma card_filter_cycleFactorsFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : ℕ) :
    (σ.cycleFactorsFinset.filter (fun c => c.support.card = d)).card = σ.cycleType.count d := by
  rw [Equiv.Perm.CycleType.count_def d, Fintype.card_subtype]
  refine Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).1⟩) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.2
  · intro c₁ _ c₂ _ heq
    exact congr_arg Subtype.val heq
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨c.val, Finset.mem_filter.mpr ⟨c.prop, hc⟩, rfl⟩

private lemma fixesSet_iff_goodSig {k n : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin n)) :
    FixesSet σ k ↔ GoodSig k (sigOf k n σ.cycleType) := by
  classical
  constructor
  · rintro ⟨s, hscard, himg⟩
    have hclosed : ∀ x ∈ s, σ x ∈ s := (image_eq_self_iff_forall_mem σ s).mp himg
    let C_s := σ.cycleFactorsFinset.filter (fun c => c.support ⊆ s)
    let F_s := s \ σ.support
    have hs_eq : s = F_s ∪ C_s.biUnion Equiv.Perm.support := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
        F_s, C_s]
      constructor
      · intro hx
        by_cases hsup : x ∈ σ.support
        · right
          obtain ⟨c, hc, hxc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hsup
          exact ⟨c, ⟨hc, cycle_support_subset_of_closed hclosed hc hxc hx⟩, hxc⟩
        · exact Or.inl ⟨hx, hsup⟩
      · rintro (⟨hx, _⟩ | ⟨c, ⟨_, hsub⟩, hxc⟩)
        · exact hx
        · exact hsub hxc
    have hdisj_FC : Disjoint F_s (C_s.biUnion Equiv.Perm.support) := by
      rw [Finset.disjoint_left]
      intro x hxF hxC
      have hxnot : x ∉ σ.support := (Finset.mem_sdiff.mp hxF).2
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hxC
      have hc' : c ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hc).1
      exact hxnot (Equiv.Perm.mem_cycleFactorsFinset_support_le hc' hxc)
    have hpair : (C_s : Set (Equiv.Perm (Fin n))).PairwiseDisjoint Equiv.Perm.support := by
      intro c₁ hc₁ c₂ hc₂ hne
      have h1 : c₁ ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hc₁).1
      have h2 : c₂ ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hc₂).1
      exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ h1 h2 hne).disjoint_support
    have hcard_split : k = F_s.card + ∑ c ∈ C_s, c.support.card := by
      rw [← hscard, hs_eq, Finset.card_union_of_disjoint hdisj_FC, Finset.card_biUnion hpair]
    let b : Fin k → ℕ := fun j =>
      if j.val = 0 then F_s.card else (C_s.filter (fun c => c.support.card = j.val + 1)).card
    refine ⟨b, ?_, ?_⟩
    · intro j
      simp only [b, sigOf]
      split_ifs with hj0
      · have hsubF : F_s ⊆ σ.supportᶜ := fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        have hle := Finset.card_le_card hsubF
        rw [Finset.card_compl, Fintype.card_fin, ← Equiv.Perm.sum_cycleType] at hle
        exact hle
      · rw [← card_filter_cycleFactorsFinset σ (j.val + 1)]
        refine Finset.card_le_card fun c hc => ?_
        simp only [Finset.mem_filter, C_s] at hc ⊢
        exact ⟨hc.1.1, hc.2⟩
    · unfold weight
      have h0 : (⟨0, hk⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      have hterm0 : ((⟨0, hk⟩ : Fin k).val + 1) * b ⟨0, hk⟩ = F_s.card := by
        simp [b]
      rw [hterm0]
      have hsumC : ∑ j ∈ Finset.univ.erase ⟨0, hk⟩, (j.val + 1) * b j = ∑ c ∈ C_s, c.support.card := by
        symm
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun c =>
            if h : 2 ≤ c.support.card ∧ c.support.card ≤ k then
              (⟨c.support.card - 1, by omega⟩ : Fin k)
            else ⟨0, hk⟩) (t := Finset.univ.erase ⟨0, hk⟩)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hj0 : j.val ≠ 0 := by
            intro h; exact (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hb_eq : b j = (C_s.filter (fun c => c.support.card = j.val + 1)).card := by
            simp [b, hj0]
          rw [hb_eq]
          have hfilt : C_s.filter (fun c =>
              (if h : 2 ≤ c.support.card ∧ c.support.card ≤ k then
                (⟨c.support.card - 1, by omega⟩ : Fin k)
              else ⟨0, hk⟩) = j) =
              C_s.filter (fun c => c.support.card = j.val + 1) := by
            ext c
            simp only [Finset.mem_filter, and_congr_right_iff]
            intro hc
            have hsub : c.support ⊆ s := (Finset.mem_filter.mp hc).2
            have hle : c.support.card ≤ k := hscard ▸ Finset.card_le_card hsub
            have hc' : c ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hc).1
            have h2 : 2 ≤ c.support.card :=
              (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.two_le_card_support
            rw [dite_eq_left ⟨h2, hle⟩, Fin.ext_iff]
            dsimp only
            omega
          rw [hfilt]
          calc
            ∑ c ∈ C_s.filter (fun c => c.support.card = j.val + 1), c.support.card
                = ∑ _c ∈ C_s.filter (fun c => c.support.card = j.val + 1), (j.val + 1) := by
                  refine Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2
            _ = (C_s.filter (fun c => c.support.card = j.val + 1)).card * (j.val + 1) := by
                  simp
            _ = (j.val + 1) * (C_s.filter (fun c => c.support.card = j.val + 1)).card := by
                  ring
        · intro c hc
          have hsub : c.support ⊆ s := (Finset.mem_filter.mp hc).2
          have hle : c.support.card ≤ k := hscard ▸ Finset.card_le_card hsub
          have hc' : c ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hc).1
          have h2 : 2 ≤ c.support.card :=
            (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.two_le_card_support
          rw [dite_eq_left ⟨h2, hle⟩]
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hval : c.support.card - 1 = 0 := congr_arg Fin.val heq
          omega
      rw [hsumC, ← hcard_split]
  · rintro ⟨b, hble, hwb⟩
    have hF_le : b ⟨0, hk⟩ ≤ (σ.supportᶜ).card := by
      have h0 := hble ⟨0, hk⟩
      simp only [sigOf, ite_true] at h0
      rw [Finset.card_compl, Fintype.card_fin, ← Equiv.Perm.sum_cycleType]
      exact h0
    obtain ⟨F_s, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hF_le
    have hC_ex : ∀ j : Fin k, j.val ≠ 0 →
        ∃ C : Finset (Equiv.Perm (Fin n)),
          C ⊆ σ.cycleFactorsFinset.filter (fun c => c.support.card = j.val + 1) ∧ C.card = b j := by
      intro j hj
      have hjle := hble j
      simp only [sigOf, ite_eq_right hj, ← card_filter_cycleFactorsFinset σ (j.val + 1)] at hjle
      exact Finset.exists_subset_card_eq hjle
    let C : Fin k → Finset (Equiv.Perm (Fin n)) := fun j =>
      if hj : j.val ≠ 0 then (hC_ex j hj).choose else ∅
    have hC_sub : ∀ j : Fin k, j.val ≠ 0 →
        C j ⊆ σ.cycleFactorsFinset.filter (fun c => c.support.card = j.val + 1) := by
      intro j hj
      simp only [C, dite_eq_left hj]
      exact (hC_ex j hj).choose_spec.1
    have hC_card : ∀ j : Fin k, j.val ≠ 0 → (C j).card = b j := by
      intro j hj
      simp only [C, dite_eq_left hj]
      exact (hC_ex j hj).choose_spec.2
    let idx : Finset (Fin k) := Finset.univ.erase ⟨0, hk⟩
    let C_s : Finset (Equiv.Perm (Fin n)) := idx.biUnion C
    have hC_s_sub : C_s ⊆ σ.cycleFactorsFinset := by
      intro c hc
      obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc
      have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      exact (Finset.mem_filter.mp (hC_sub j hj0 hcj)).1
    have hC_disj : (idx : Set (Fin k)).PairwiseDisjoint C := by
      intro j₁ hj₁ j₂ hj₂ hne
      change Disjoint (C j₁) (C j₂)
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      have hj₁0 : j₁.val ≠ 0 := fun h => (Finset.mem_erase.mp hj₁).1 (Fin.ext h)
      have hj₂0 : j₂.val ≠ 0 := fun h => (Finset.mem_erase.mp hj₂).1 (Fin.ext h)
      have h1 : c.support.card = j₁.val + 1 := (Finset.mem_filter.mp (hC_sub j₁ hj₁0 hc₁)).2
      have h2 : c.support.card = j₂.val + 1 := (Finset.mem_filter.mp (hC_sub j₂ hj₂0 hc₂)).2
      exact hne (Fin.ext (by omega))
    let s : Finset (Fin n) := F_s ∪ C_s.biUnion Equiv.Perm.support
    refine ⟨s, ?_, ?_⟩
    · have hdisj_FC : Disjoint F_s (C_s.biUnion Equiv.Perm.support) := by
        rw [Finset.disjoint_left]
        intro x hxF hxC
        have hxnot : x ∉ σ.support := Finset.mem_compl.mp (hF_sub hxF)
        obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hxC
        exact hxnot (Equiv.Perm.mem_cycleFactorsFinset_support_le (hC_s_sub hc) hxc)
      have hpair : (C_s : Set (Equiv.Perm (Fin n))).PairwiseDisjoint Equiv.Perm.support := by
        intro c₁ hc₁ c₂ hc₂ hne
        exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ (hC_s_sub hc₁) (hC_s_sub hc₂) hne).disjoint_support
      rw [Finset.card_union_of_disjoint hdisj_FC, Finset.card_biUnion hpair, hF_card,
        Finset.sum_biUnion hC_disj]
      have hsum_idx : ∑ j ∈ idx, ∑ c ∈ C j, c.support.card =
          ∑ j ∈ idx, (j.val + 1) * b j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        calc
          ∑ c ∈ C j, c.support.card = ∑ _c ∈ C j, (j.val + 1) :=
            Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp (hC_sub j hj0 hc)).2
          _ = (C j).card * (j.val + 1) := by simp
          _ = (j.val + 1) * b j := by rw [hC_card j hj0]; ring
      rw [hsum_idx]
      trans weight k b
      · unfold weight
        rw [← Finset.add_sum_erase Finset.univ (fun j : Fin k => (j.val + 1) * b j)
          (Finset.mem_univ ⟨0, hk⟩)]
        simp [idx]
      · exact hwb
    · rw [image_eq_self_iff_forall_mem]
      intro x hx
      rcases Finset.mem_union.mp hx with hxF | hxC
      · have hfix : σ x = x := Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp (hF_sub hxF))
        rw [hfix]
        exact Finset.mem_union_left _ hxF
      · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hxC
        have hagree : c x = σ x := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hC_s_sub hc)).2 x hxc
        rw [← hagree]
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨c, hc, Equiv.Perm.apply_mem_support.mpr hxc⟩)

private lemma i_eq_tsum {k : ℕ} (hk : 0 < k) (n : ℕ) [DecidablePred (GoodSig k)] :
    i n k = ∑' a : Fin k → ℕ,
      if GoodSig k a ∧ weight k a ≤ n then w k a * q k (n - weight k a) else 0 := by
  classical
  symm
  rw [tsum_eq_sum (s := box k n)]
  · unfold i
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_subtype]
    let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => FixesSet σ k)
    have hmaps : ∀ σ ∈ S, sigOf k n σ.cycleType ∈ box k n := by
      intro σ _
      rw [mem_box]
      have htot := weight_sigOf_add_filter_gt hk (by simpa using σ.sum_cycleType_le)
        (fun d hd => Equiv.Perm.two_le_of_mem_cycleType hd)
      omega
    have hcard : S.card =
        ∑ a ∈ box k n, (S.filter (fun σ => sigOf k n σ.cycleType = a)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [show (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => FixesSet σ k)) = S from rfl,
      hcard, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haw : weight k a ≤ n := mem_box.mp ha
    by_cases hgood : GoodSig k a
    · rw [ite_eq_left ⟨hgood, haw⟩, ← P_eq_w_mul_q hk haw]
      unfold P
      congr 3
      ext σ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_and_self]
      intro hsig
      rw [fixesSet_iff_goodSig hk, hsig]
      exact hgood
    · rw [ite_eq_right (fun h : GoodSig k a ∧ weight k a ≤ n => hgood h.1)]
      have hemp : S.filter (fun σ => sigOf k n σ.cycleType = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ hσ hsig
        have hfix : FixesSet σ k := (Finset.mem_filter.mp hσ).2
        rw [fixesSet_iff_goodSig hk, hsig] at hfix
        exact hgood hfix
      simp [hemp]
  · intro a ha
    exact ite_eq_right (fun h : GoodSig k a ∧ weight k a ≤ n => ha (mem_box.mpr h.2))

end Helpers

theorem green_87.variants.exists_tendsto (k : ℕ) :
    ∃ L : ℝ, Tendsto (fun n ↦ i n k) atTop (𝓝 L) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, ?_⟩
    have hconst : ∀ n : ℕ, i n 0 = 1 := by
      intro n
      unfold i
      have hall : ∀ σ : Equiv.Perm (Fin n), FixesSet σ 0 :=
        fun σ => ⟨∅, Finset.card_empty, Finset.image_empty σ⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => FixesSet σ 0)) =
          Finset.univ := by
        ext σ; simp [hall σ]
      rw [hfilt, Finset.card_univ, div_self]
      rw [Fintype.card_perm, Fintype.card_fin]
      positivity
    simp_rw [hconst]
    exact tendsto_const_nhds
  · let Lq : ℝ := ∑' a : Fin k → ℕ, sSign k a * w k a
    let L : ℝ := ∑' a : Fin k → ℕ, if GoodSig k a then w k a * Lq else 0
    refine ⟨L, ?_⟩
    have heq : (fun n => i n k) = fun n => ∑' a : Fin k → ℕ,
        if GoodSig k a ∧ weight k a ≤ n then w k a * q k (n - weight k a) else 0 :=
      funext fun n => i_eq_tsum hk n
    rw [heq]
    refine tendsto_tsum_of_dominated_convergence (summable_w k) ?_ ?_
    · intro a
      by_cases hgood : GoodSig k a
      · rw [ite_eq_left hgood]
        have hsub : Tendsto (fun n : ℕ => n - weight k a) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + weight k a, fun n hn => by omega⟩
        have hlim : Tendsto (fun n => w k a * q k (n - weight k a)) atTop (𝓝 (w k a * Lq)) :=
          tendsto_const_nhds.mul ((tendsto_q hk).comp hsub)
        refine hlim.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (weight k a)] with n hn
        rw [ite_eq_left ⟨hgood, hn⟩]
      · rw [ite_eq_right hgood]
        have hzero : (fun n => if GoodSig k a ∧ weight k a ≤ n then w k a * q k (n - weight k a) else 0) =
            fun _ => 0 := funext fun n => ite_eq_right (fun h : GoodSig k a ∧ weight k a ≤ n => hgood h.1)
        rw [hzero]
        exact tendsto_const_nhds
    · refine Filter.Eventually.of_forall fun n a => ?_
      split_ifs
      · rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg k a) (q_nonneg k _))]
        exact mul_le_of_le_one_right (w_nonneg k a) (q_le_one k _)
      · rw [norm_zero]
        exact w_nonneg k a

end Green87

