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

public import Mathlib

@[expose] public section

namespace Erdos873

noncomputable abbrev F (a : ℕ → ℕ) (X : ℝ) (k : ℕ) : ℕ∞ :=
  {i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard

/-! ### Part 1: Upper bound for `k = 3` -/

private lemma lcm_range_three (a : ℕ → ℕ) (i : ℕ) :
    (Finset.range 3).lcm (fun m => a (i + m)) =
      Nat.lcm (a i) (Nat.lcm (a (i + 1)) (a (i + 2))) := by
  have hr : Finset.range 3 = {0, 1, 2} := by decide
  rw [hr, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton]
  simp only [add_zero, normalize_eq]
  rfl

private lemma gcd_mul_dvd_mul_gcd (x y z : ℕ) :
    Nat.gcd x (y * z) ∣ Nat.gcd x y * Nat.gcd x z := by
  by_cases h : Nat.gcd x y = 0
  · have hx : x = 0 := (Nat.gcd_eq_zero_iff.mp h).1
    have hy : y = 0 := (Nat.gcd_eq_zero_iff.mp h).2
    simp [hx, hy]
  · have hpos : 0 < Nat.gcd x y := Nat.pos_of_ne_zero h
    obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x y
    obtain ⟨y', hy'⟩ := Nat.gcd_dvd_right x y
    have hcop : Nat.Coprime x' y' := by
      have hg := Nat.gcd_mul_left (Nat.gcd x y) x' y'
      rw [← hx', ← hy'] at hg
      have : Nat.gcd x y * 1 = Nat.gcd x y * Nat.gcd x' y' := by simpa using hg
      exact Nat.eq_of_mul_eq_mul_left hpos this.symm
    have h1 : Nat.gcd x (y * z) = Nat.gcd x y * Nat.gcd x' z := by
      calc
        Nat.gcd x (y * z) = Nat.gcd (Nat.gcd x y * x') (Nat.gcd x y * (y' * z)) := by
          rw [← hx', ← mul_assoc, ← hy']
        _ = Nat.gcd x y * Nat.gcd x' (y' * z) := Nat.gcd_mul_left _ _ _
        _ = Nat.gcd x y * Nat.gcd x' z := by
          rw [Nat.gcd_comm x' (y' * z), hcop.symm.gcd_mul_left_cancel z, Nat.gcd_comm z x']
    rw [h1]
    refine Nat.mul_dvd_mul_left (Nat.gcd x y) ?_
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right x' z)
    rw [hx']
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left x' z) (Nat.gcd x y)

private lemma mul_mul_le_lcm_mul_gcds {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x * y * z ≤ Nat.lcm x (Nat.lcm y z) * Nat.gcd x y * Nat.gcd y z * Nat.gcd x z := by
  have hlcm_yz_pos : 0 < Nat.lcm y z := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hy.ne' hz.ne')
  have hg1_pos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
  have hg3_pos : 0 < Nat.gcd x z := Nat.gcd_pos_of_pos_left z hx
  have hdvd : Nat.gcd x (Nat.lcm y z) ∣ Nat.gcd x y * Nat.gcd x z := by
    refine dvd_trans ?_ (gcd_mul_dvd_mul_gcd x y z)
    refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.lcm_dvd_mul y z)
  have heq : x * y * z =
      Nat.lcm x (Nat.lcm y z) * Nat.gcd y z * Nat.gcd x (Nat.lcm y z) := by
    have h1 := Nat.gcd_mul_lcm y z
    have h2 := Nat.gcd_mul_lcm x (Nat.lcm y z)
    calc
      x * y * z = x * (y * z) := by ring
      _ = x * (Nat.gcd y z * Nat.lcm y z) := by rw [h1]
      _ = (x * Nat.lcm y z) * Nat.gcd y z := by ring
      _ = (Nat.gcd x (Nat.lcm y z) * Nat.lcm x (Nat.lcm y z)) * Nat.gcd y z := by rw [h2]
      _ = Nat.lcm x (Nat.lcm y z) * Nat.gcd y z * Nat.gcd x (Nat.lcm y z) := by ring
  have hle : Nat.gcd x (Nat.lcm y z) ≤ Nat.gcd x y * Nat.gcd x z :=
    Nat.le_of_dvd (Nat.mul_pos hg1_pos hg3_pos) hdvd
  calc
    x * y * z = Nat.lcm x (Nat.lcm y z) * Nat.gcd y z * Nat.gcd x (Nat.lcm y z) := heq
    _ ≤ Nat.lcm x (Nat.lcm y z) * Nat.gcd y z * (Nat.gcd x y * Nat.gcd x z) :=
      Nat.mul_le_mul_left _ hle
    _ = Nat.lcm x (Nat.lcm y z) * Nat.gcd x y * Nat.gcd y z * Nat.gcd x z := by ring

private lemma gcd_le_sub_of_lt {x y : ℕ} (hxy : x < y) : Nat.gcd x y ≤ y - x :=
  Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
    (Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y))

private lemma four_mul_le_add_sq (u v : ℕ) : 4 * (u * v) ≤ (u + v) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((u : ℤ) - (v : ℤ))]

private lemma four_mul_triple_le_lcm_mul_cube {x y z : ℕ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    4 * (x * y * z) ≤ Nat.lcm x (Nat.lcm y z) * (z - x) ^ 3 := by
  have hy : 0 < y := lt_trans hx hxy
  have hz : 0 < z := lt_trans hy hyz
  have h1 := mul_mul_le_lcm_mul_gcds hx hy hz
  have hg1 : Nat.gcd x y ≤ y - x := gcd_le_sub_of_lt hxy
  have hg2 : Nat.gcd y z ≤ z - y := gcd_le_sub_of_lt hyz
  have hg3 : Nat.gcd x z ≤ z - x := gcd_le_sub_of_lt (lt_trans hxy hyz)
  have hprod : Nat.gcd x y * Nat.gcd y z * Nat.gcd x z ≤ (y - x) * (z - y) * (z - x) :=
    Nat.mul_le_mul (Nat.mul_le_mul hg1 hg2) hg3
  have ham : 4 * ((y - x) * (z - y)) ≤ (z - x) ^ 2 := by
    have hsum : (y - x) + (z - y) = z - x := by omega
    rw [← hsum]
    exact four_mul_le_add_sq (y - x) (z - y)
  calc
    4 * (x * y * z)
        ≤ 4 * (Nat.lcm x (Nat.lcm y z) * Nat.gcd x y * Nat.gcd y z * Nat.gcd x z) :=
          Nat.mul_le_mul_left 4 h1
    _ = Nat.lcm x (Nat.lcm y z) * (4 * (Nat.gcd x y * Nat.gcd y z * Nat.gcd x z)) := by ring
    _ ≤ Nat.lcm x (Nat.lcm y z) * (4 * ((y - x) * (z - y) * (z - x))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hprod)
    _ = Nat.lcm x (Nat.lcm y z) * (4 * ((y - x) * (z - y)) * (z - x)) := by ring
    _ ≤ Nat.lcm x (Nat.lcm y z) * ((z - x) ^ 2 * (z - x)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ham)
    _ = Nat.lcm x (Nat.lcm y z) * (z - x) ^ 3 := by ring

private lemma gap_lower_of_good {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) {i : ℕ}
    (hgood : (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X)
    (hYi : Y ≤ (a i : ℝ)) :
    Y / X ^ (1 / 3 : ℝ) < (a (i + 2) : ℝ) - (a i : ℝ) := by
  have hai_pos : 0 < a i := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le i))
  have h12 : a i < a (i + 1) := hmono (by omega)
  have h23 : a (i + 1) < a (i + 2) := hmono (by omega)
  have h13 : a i < a (i + 2) := lt_trans h12 h23
  have hnat := four_mul_triple_le_lcm_mul_cube hai_pos h12 h23
  rw [← lcm_range_three a i] at hnat
  set L : ℕ := (Finset.range 3).lcm (fun m => a (i + m))
  have hreal : (4 : ℝ) * (a i : ℝ) * (a (i + 1) : ℝ) * (a (i + 2) : ℝ) ≤
      (L : ℝ) * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := by
    have hsub : ((a (i + 2) - a i : ℕ) : ℝ) = (a (i + 2) : ℝ) - (a i : ℝ) :=
      Nat.cast_sub (le_of_lt h13)
    have hcast : ((4 * (a i * a (i + 1) * a (i + 2)) : ℕ) : ℝ) ≤
        ((L * (a (i + 2) - a i) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [hsub] at hcast
    linarith
  have hdiff_pos : 0 < (a (i + 2) : ℝ) - (a i : ℝ) := by
    have : (a i : ℝ) < (a (i + 2) : ℝ) := by exact_mod_cast h13
    linarith
  have hY1 : Y ≤ (a (i + 1) : ℝ) := le_trans hYi (by exact_mod_cast le_of_lt h12)
  have hY2 : Y ≤ (a (i + 2) : ℝ) := le_trans hYi (by exact_mod_cast le_of_lt h13)
  have hcube_lt : Y ^ 3 < X * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := by
    have hY3 : Y ^ 3 ≤ (a i : ℝ) * (a (i + 1) : ℝ) * (a (i + 2) : ℝ) := by
      have h1 := mul_le_mul hYi hY1 (le_of_lt hY) (le_trans (le_of_lt hY) hYi)
      have h2 := mul_le_mul h1 hY2 (le_of_lt hY)
        (mul_nonneg (le_trans (le_of_lt hY) hYi) (le_trans (le_of_lt hY) hY1))
      nlinarith
    have hmul : (L : ℝ) * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 <
        X * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 :=
      mul_lt_mul_of_pos_right hgood (pow_pos hdiff_pos 3)
    have h4 : Y ^ 3 ≤ 4 * (a i : ℝ) * (a (i + 1) : ℝ) * (a (i + 2) : ℝ) := by
      have hY3_pos : 0 < Y ^ 3 := pow_pos hY 3
      nlinarith
    linarith
  have hX13_cube : (X ^ (1 / 3 : ℝ)) ^ 3 = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX)]
    norm_num
  by_contra hle
  push Not at hle
  have hle3 : ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 ≤ (Y / X ^ (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt hdiff_pos) hle 3
  rw [div_pow, hX13_cube] at hle3
  have : X * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 ≤ Y ^ 3 := by
    have := (le_div_iff₀ hX).mp hle3
    linarith
  linarith

private lemma same_parity_card_bound {a : ℕ → ℕ} (hmono : StrictMono a)
    {Y δ : ℝ} (hY : 0 < Y) (hδ : 0 < δ) {T : Finset ℕ}
    (hpar : ∀ i ∈ T, ∀ j ∈ T, i < j → i + 2 ≤ j)
    (hlow : ∀ i ∈ T, Y ≤ (a i : ℝ))
    (hhigh : ∀ i ∈ T, (a i : ℝ) < 2 * Y)
    (hgap : ∀ i ∈ T, δ < (a (i + 2) : ℝ) - (a i : ℝ)) :
    (T.card : ℝ) ≤ Y / δ + 1 := by
  by_cases hT : T.card = 0
  · rw [hT]; simp only [Nat.cast_zero]
    positivity
  · have hr_pos : 0 < T.card := Nat.pos_of_ne_zero hT
    set e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
    have he_mem : ∀ t : Fin T.card, e t ∈ T := fun t => Finset.orderEmbOfFin_mem T rfl t
    have hstep : ∀ m (hm : m < T.card), Y + (m : ℝ) * δ ≤ (a (e ⟨m, hm⟩) : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro hm
        simpa using hlow (e ⟨0, hm⟩) (he_mem ⟨0, hm⟩)
      | succ m ih =>
        intro hm
        have hm' : m < T.card := Nat.lt_of_succ_lt hm
        have hlt : e ⟨m, hm'⟩ < e ⟨m + 1, hm⟩ := e.strictMono (by simp)
        have h2 : e ⟨m, hm'⟩ + 2 ≤ e ⟨m + 1, hm⟩ :=
          hpar _ (he_mem ⟨m, hm'⟩) _ (he_mem ⟨m + 1, hm⟩) hlt
        have ha2 : (a (e ⟨m, hm'⟩ + 2) : ℝ) ≤ (a (e ⟨m + 1, hm⟩) : ℝ) := by
          exact_mod_cast hmono.monotone h2
        have hg := hgap (e ⟨m, hm'⟩) (he_mem ⟨m, hm'⟩)
        have ihm := ih hm'
        push_cast
        linarith
    have hlast := hstep (T.card - 1) (Nat.sub_lt hr_pos Nat.one_pos)
    have hhi := hhigh (e ⟨T.card - 1, Nat.sub_lt hr_pos Nat.one_pos⟩) (he_mem _)
    have hsub : ((T.card - 1 : ℕ) : ℝ) = (T.card : ℝ) - 1 := by
      rw [Nat.cast_sub hr_pos]
      norm_num
    rw [hsub] at hlast
    have : ((T.card : ℝ) - 1) * δ < Y := by linarith
    have : (T.card : ℝ) - 1 < Y / δ := (lt_div_iff₀ hδ).mpr this
    linarith

private lemma dyadic_block_card_bound {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) {S : Finset ℕ}
    (hS_good : ∀ i ∈ S, (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X)
    (hS_low : ∀ i ∈ S, Y ≤ (a i : ℝ))
    (hS_high : ∀ i ∈ S, (a i : ℝ) < 2 * Y) :
    (S.card : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ) + 2 := by
  have hX13_pos : 0 < X ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hX _
  set δ := Y / X ^ (1 / 3 : ℝ)
  have hδ : 0 < δ := div_pos hY hX13_pos
  have hYδ : Y / δ = X ^ (1 / 3 : ℝ) := by
    simp only [δ, div_div_eq_mul_div, mul_div_cancel_left₀ _ hY.ne']
  set S_even := S.filter (fun i => i % 2 = 0)
  set S_odd := S.filter (fun i => i % 2 ≠ 0)
  have hcard : S.card = S_even.card + S_odd.card := by
    have hunion : S_even ∪ S_odd = S := by
      ext i
      simp only [S_even, S_odd, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint S_even S_odd := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have heven : (S_even.card : ℝ) ≤ Y / δ + 1 := by
    refine same_parity_card_bound hmono hY hδ ?_ ?_ ?_ ?_
    · intro i hi j hj hij
      have hi2 := (Finset.mem_filter.mp hi).2
      have hj2 := (Finset.mem_filter.mp hj).2
      omega
    · intro i hi; exact hS_low i (Finset.mem_filter.mp hi).1
    · intro i hi; exact hS_high i (Finset.mem_filter.mp hi).1
    · intro i hi
      have hiS := (Finset.mem_filter.mp hi).1
      exact gap_lower_of_good ha0 hmono hX hY (hS_good i hiS) (hS_low i hiS)
  have hodd : (S_odd.card : ℝ) ≤ Y / δ + 1 := by
    refine same_parity_card_bound hmono hY hδ ?_ ?_ ?_ ?_
    · intro i hi j hj hij
      have hi2 := (Finset.mem_filter.mp hi).2
      have hj2 := (Finset.mem_filter.mp hj).2
      omega
    · intro i hi; exact hS_low i (Finset.mem_filter.mp hi).1
    · intro i hi; exact hS_high i (Finset.mem_filter.mp hi).1
    · intro i hi
      have hiS := (Finset.mem_filter.mp hi).1
      exact gap_lower_of_good ha0 hmono hX hY (hS_good i hiS) (hS_low i hiS)
  rw [hcard, Nat.cast_add, hYδ] at *
  linarith

private lemma exists_dyadic_bucket {u v : ℝ} :
    ∀ K : ℕ, u ≤ v → v < (2 : ℝ) ^ K * u →
      ∃ j < K, (2 : ℝ) ^ j * u ≤ v ∧ v < (2 : ℝ) ^ (j + 1) * u := by
  intro K
  induction K with
  | zero =>
    intro h1 h2
    simp only [pow_zero, one_mul] at h2
    linarith
  | succ K ih =>
    intro h1 h2
    by_cases hv : v < (2 : ℝ) ^ K * u
    · obtain ⟨j, hjK, hlo, hhi⟩ := ih h1 hv
      exact ⟨j, Nat.lt_succ_of_lt hjK, hlo, hhi⟩
    · push Not at hv
      exact ⟨K, Nat.lt_succ_self K, hv, h2⟩

private lemma strictMono_succ_le {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a) (i : ℕ) :
    i + 1 ≤ a i := by
  induction i with
  | zero => exact ha0
  | succ i ih =>
    have hlt : a i < a (i + 1) := hmono (by omega)
    omega

theorem erdos_873.variants.triple_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℕ → ℕ), 0 < a 0 → StrictMono a →
        ∀ᶠ X : ℝ in Filter.atTop,
          (F a X 3 : EReal) ≤
            (C * X ^ (1 / 3 : ℝ) * Real.log X).toEReal := by
  refine ⟨10, by norm_num, fun a ha0 hmono => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with X hX16
  have hX_pos : 0 < X := by linarith
  have hX13_ge2 : (2 : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
    have h8 : (8 : ℝ) ≤ X := by linarith
    have h8_13 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h8_13]
    exact Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
  have hX13_pos : 0 < X ^ (1 / 3 : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 := Real.log_two_gt_d9
    linarith
  have hlogX_ge2 : (2 : ℝ) < Real.log X := by
    have h16 : Real.log 16 ≤ Real.log X := Real.log_le_log (by norm_num) hX16
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith
  set S_set : Set ℕ := {i : ℕ | (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X}
  set N_cap : ℕ := Nat.ceil X
  set G : Finset ℕ := (Finset.range N_cap).filter
    (fun i => (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X)
  have hG_eq : (G : Set ℕ) = S_set := by
    ext i
    simp only [G, S_set, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq,
      and_iff_right_iff_imp]
    intro hi
    have hai_pos : 0 < a i := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le i))
    have ha1_pos : 0 < a (i + 1) := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
    have ha2_pos : 0 < a (i + 2) := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
    have hlcm_pos : 0 < (Finset.range 3).lcm (fun m => a (i + m)) := by
      rw [lcm_range_three]
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hai_pos.ne' (Nat.lcm_ne_zero ha1_pos.ne' ha2_pos.ne'))
    have hdvd : a i ∣ (Finset.range 3).lcm (fun m => a (i + m)) := by
      rw [lcm_range_three]
      exact Nat.dvd_lcm_left _ _
    have hai_le : a i ≤ (Finset.range 3).lcm (fun m => a (i + m)) := Nat.le_of_dvd hlcm_pos hdvd
    have hi_lt : (i : ℝ) < X := by
      have h1 : i + 1 ≤ a i := strictMono_succ_le ha0 hmono i
      have h2 : (i : ℝ) + 1 ≤ (a i : ℝ) := by exact_mod_cast h1
      have h3 : (a i : ℝ) ≤ (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hai_le
      linarith
    exact Nat.lt_ceil.mpr hi_lt
  set K : ℕ := Nat.floor (Real.log X / Real.log 2) + 1
  have h2K_gt : X < (2 : ℝ) ^ K := by
    have hK_gt : Real.log X / Real.log 2 < (K : ℝ) := by
      simp only [K, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hmul : Real.log X < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hK_gt
    have hlog2K : Real.log ((2 : ℝ) ^ K) = (K : ℝ) * Real.log 2 := by rw [Real.log_pow]
    rw [← hlog2K] at hmul
    exact (Real.log_lt_log_iff hX_pos (by positivity)).mp hmul
  set G_low := G.filter (fun i => (a i : ℝ) < X ^ (1 / 3 : ℝ))
  set G_buck : ℕ → Finset ℕ := fun j =>
    G.filter (fun i => (2 : ℝ) ^ j * X ^ (1 / 3 : ℝ) ≤ (a i : ℝ) ∧
      (a i : ℝ) < (2 : ℝ) ^ (j + 1) * X ^ (1 / 3 : ℝ))
  have hcover : G ⊆ G_low ∪ (Finset.range K).biUnion G_buck := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    by_cases hlo : (a i : ℝ) < X ^ (1 / 3 : ℝ)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hlo⟩)
    · right
      push Not at hlo
      have hi_good : (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X :=
        (Finset.mem_filter.mp hi).2
      have hai_lt_X : (a i : ℝ) < X := by
        have hai_pos : 0 < a i := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le i))
        have ha1_pos : 0 < a (i + 1) := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
        have ha2_pos : 0 < a (i + 2) := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
        have hlcm_pos : 0 < (Finset.range 3).lcm (fun m => a (i + m)) := by
          rw [lcm_range_three]
          exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hai_pos.ne' (Nat.lcm_ne_zero ha1_pos.ne' ha2_pos.ne'))
        have hdvd : a i ∣ (Finset.range 3).lcm (fun m => a (i + m)) := by
          rw [lcm_range_three]; exact Nat.dvd_lcm_left _ _
        have : (a i : ℝ) ≤ (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_of_dvd hlcm_pos hdvd)
        linarith
      have hai_lt_2K : (a i : ℝ) < (2 : ℝ) ^ K * X ^ (1 / 3 : ℝ) := by
        have h1 : X < (2 : ℝ) ^ K * X ^ (1 / 3 : ℝ) := by
          have : (2 : ℝ) ^ K * (1 : ℝ) ≤ (2 : ℝ) ^ K * X ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        linarith
      obtain ⟨j, hjK, h1, h2⟩ := exists_dyadic_bucket K hlo hai_lt_2K
      exact ⟨j, hjK, Finset.mem_filter.mpr ⟨hi, h1, h2⟩⟩
  have hlow_card : (G_low.card : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
    have hsub : G_low ⊆ Finset.range (Nat.floor (X ^ (1 / 3 : ℝ))) := by
      intro i hi
      rw [Finset.mem_range]
      have h1 : (a i : ℝ) < X ^ (1 / 3 : ℝ) := (Finset.mem_filter.mp hi).2
      have h2 : ((i + 1 : ℕ) : ℝ) ≤ (a i : ℝ) := by exact_mod_cast strictMono_succ_le ha0 hmono i
      have h3 : ((i + 1 : ℕ) : ℝ) < X ^ (1 / 3 : ℝ) := lt_of_le_of_lt h2 h1
      have h4 : i + 1 ≤ Nat.floor (X ^ (1 / 3 : ℝ)) := Nat.le_floor (le_of_lt h3)
      omega
    have hle : G_low.card ≤ Nat.floor (X ^ (1 / 3 : ℝ)) := by
      simpa using Finset.card_le_card hsub
    exact le_trans (by exact_mod_cast hle) (Nat.floor_le (le_of_lt hX13_pos))
  have hbuck_card : ∀ j ∈ Finset.range K, (G_buck j).card ≤ (3 : ℝ) * X ^ (1 / 3 : ℝ) := by
    intro j _
    set Y := (2 : ℝ) ^ j * X ^ (1 / 3 : ℝ)
    have hY_pos : 0 < Y := by positivity
    have hb := dyadic_block_card_bound ha0 hmono hX_pos hY_pos (S := G_buck j)
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
      (fun i hi => (Finset.mem_filter.mp hi).2.1)
      (fun i hi => by
        have h := (Finset.mem_filter.mp hi).2.2
        have : (2 : ℝ) ^ (j + 1) * X ^ (1 / 3 : ℝ) = 2 * Y := by
          simp only [Y, pow_succ]; ring
        linarith)
    linarith
  have hG_card : (G.card : ℝ) ≤ 10 * X ^ (1 / 3 : ℝ) * Real.log X := by
    have h1 : G.card ≤ G_low.card + ((Finset.range K).biUnion G_buck).card :=
      le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
    have h2 : ((Finset.range K).biUnion G_buck).card ≤ ∑ j ∈ Finset.range K, (G_buck j).card :=
      Finset.card_biUnion_le
    have h3 : (G.card : ℝ) ≤ (G_low.card : ℝ) + ∑ j ∈ Finset.range K, ((G_buck j).card : ℝ) := by
      have := le_trans h1 (Nat.add_le_add_left h2 _)
      exact_mod_cast this
    have hsum : ∑ j ∈ Finset.range K, ((G_buck j).card : ℝ) ≤
        (K : ℝ) * (3 * X ^ (1 / 3 : ℝ)) := by
      calc
        ∑ j ∈ Finset.range K, ((G_buck j).card : ℝ)
            ≤ ∑ _j ∈ Finset.range K, (3 * X ^ (1 / 3 : ℝ)) := Finset.sum_le_sum hbuck_card
        _ = (K : ℝ) * (3 * X ^ (1 / 3 : ℝ)) := by simp
    have hK_le : (K : ℝ) ≤ 2.5 * Real.log X := by
      have hfl : (Nat.floor (Real.log X / Real.log 2) : ℝ) ≤ Real.log X / Real.log 2 :=
        Nat.floor_le (div_nonneg (by linarith) (le_of_lt hlog2_pos))
      have hdiv : Real.log X / Real.log 2 ≤ 2 * Real.log X := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith
      simp only [K, Nat.cast_add, Nat.cast_one]
      linarith
    have hKmul : (K : ℝ) * (3 * X ^ (1 / 3 : ℝ)) ≤ 7.5 * X ^ (1 / 3 : ℝ) * Real.log X := by
      nlinarith
    nlinarith
  have hF : F a X 3 = (G.card : ℕ∞) := by
    unfold F
    change S_set.encard = (G.card : ℕ∞)
    rw [← hG_eq, Set.encard_coe_eq_coe_finsetCard]
  rw [hF]
  have hcoe : (((G.card : ℕ∞) : EReal)) = ((G.card : ℝ) : EReal) := by
    norm_cast
  rw [hcoe]
  exact EReal.coe_le_coe_iff.mpr hG_card

/-! ### Part 2: Infinitely-often lower bound for `k = 3` -/

/-! #### Module 2.1: Squarefree grid `Q_A` and cardinality lower bound -/

private def gridM (A : ℕ) : ℕ := A / 12 - 1
private def gridU0 (A : ℕ) : ℕ := 30 * A / 12 + 1
private def gridV0 (A : ℕ) : ℕ := A / 12 + 1
private def aVal (A i : ℕ) : ℕ := 12 * (gridU0 A + i) + 1
private def cVal (A j : ℕ) : ℕ := 12 * (gridV0 A + j) + 1

private lemma aVal_bounds {A i : ℕ} (_hA : 2 ^ 35 ≤ A) (hi : i < gridM A) :
    30 * A ≤ aVal A i ∧ aVal A i < 31 * A := by
  unfold aVal gridU0 gridM at *
  omega

private lemma cVal_bounds {A j : ℕ} (_hA : 2 ^ 35 ≤ A) (hj : j < gridM A) :
    A ≤ cVal A j ∧ cVal A j < 2 * A := by
  unfold cVal gridV0 gridM at *
  omega

private lemma gridM_lower {A : ℕ} (hA : 2 ^ 35 ≤ A) : A / 16 ≤ gridM A := by
  unfold gridM
  omega

private lemma aVal_injective (A : ℕ) : Function.Injective (aVal A) := by
  intro i1 i2 h
  unfold aVal at h
  omega

private lemma cVal_injective (A : ℕ) : Function.Injective (cVal A) := by
  intro j1 j2 h
  unfold cVal at h
  omega

private lemma card_mod_twelve_le (M m base : ℕ) (hm : 0 < m) (hcop : Nat.Coprime 12 m) :
    ((Finset.range M).filter (fun i => m ∣ 12 * i + base)).card ≤ M / m + 1 := by
  have hinj : Set.InjOn (fun i => i / m)
      (((Finset.range M).filter (fun i => m ∣ 12 * i + base)) : Set ℕ) := by
    intro i1 hi1 i2 hi2 hdiv
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi1 hi2
    have hdiff : ∀ x y, x ≤ y → m ∣ 12 * x + base → m ∣ 12 * y + base → x / m = y / m → x = y := by
      intro x y hxy hx hy hq
      have h12 : m ∣ 12 * (y - x) := by
        have hsub : 12 * (y - x) = (12 * y + base) - (12 * x + base) := by omega
        rw [hsub]
        exact Nat.dvd_sub hy hx
      have hdvd : m ∣ y - x := hcop.symm.dvd_of_dvd_mul_left h12
      have hlt : y - x < m := by
        have h1 := Nat.div_add_mod x m
        have h2 := Nat.div_add_mod y m
        have h3 := Nat.mod_lt y hm
        rw [hq] at h1
        omega
      obtain ⟨k, hk⟩ := hdvd
      cases k with
      | zero => omega
      | succ k =>
        have : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
        omega
    rcases le_total i1 i2 with hle | hle
    · exact hdiff i1 i2 hle hi1.2 hi2.2 hdiv
    · exact (hdiff i2 i1 hle hi2.2 hi1.2 hdiv.symm).symm
  have hmaps : Set.MapsTo (fun i => i / m)
      (((Finset.range M).filter (fun i => m ∣ 12 * i + base)) : Set ℕ)
      (Finset.range (M / m + 1) : Set ℕ) := by
    intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] at hi ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hi.1))
  simpa using Finset.card_le_card_of_injOn (fun i => i / m) hmaps hinj

private lemma coprime_twelve_of_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Nat.Coprime 12 p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  have h2 : p % 2 ≠ 0 := by
    intro hmod
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  have h3 : p % 3 ≠ 0 := by
    intro hmod
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
    omega
  obtain ⟨k, hk⟩ := hdvd
  have hk3 : k < 3 := by nlinarith only [hk, hp5]
  have hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk2 with rfl | rfl | rfl <;> omega

private lemma sum_inv_sq_primes_ge_five (B : ℕ) :
    ∑ p ∈ (Finset.range B).filter (fun p => Nat.Prime p ∧ 5 ≤ p), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 7 := by
  set P := (Finset.range B).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
  have hodd : ∀ p ∈ P, p % 2 = 1 := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    rcases hmem.2.1.eq_two_or_odd with h2 | h1
    · omega
    · exact h1
  set K := B + 5
  have hmap : Set.MapsTo (fun p => (p - 1) / 2) (P : Set ℕ) (Finset.Ico 2 K : Set ℕ) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hB : p < B := Finset.mem_range.mp hmem.1
    have hp5 : 5 ≤ p := hmem.2.2
    simp only [Finset.coe_Ico, Set.mem_Ico]
    omega
  have hinj : Set.InjOn (fun p => (p - 1) / 2) (P : Set ℕ) := by
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    have ho1 := hodd p1 hp1
    have ho2 := hodd p2 hp2
    omega
  have hsum1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Ico 2 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    have heq : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 =
        ∑ p ∈ P, (1 : ℝ) / ((2 * ((p - 1) / 2) + 1 : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have ho := hodd p hp
      have hp5 := (Finset.mem_filter.mp hp).2.2
      have : 2 * ((p - 1) / 2) + 1 = p := by omega
      rw [this]
    rw [heq, ← Finset.sum_image (f := fun k => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact hmap hp
  have hsplit : Finset.Ico 2 K = {2, 3} ∪ Finset.Ico 4 K := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({2, 3} : Finset ℕ) (Finset.Ico 4 K) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    simp only [Finset.mem_Ico] at hk2
    omega
  have htail : ∑ k ∈ Finset.Ico 4 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 14 := by
    have htele : ∑ k ∈ Finset.Ico 4 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Ico 4 K, ((1 : ℝ) / (2 * (2 * (k : ℝ) - 1)) - (1 : ℝ) / (2 * (2 * (k : ℝ) + 1))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkr : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hpos1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
      have hpos2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdiff : (1 : ℝ) / (2 * (2 * (k : ℝ) - 1)) - 1 / (2 * (2 * (k : ℝ) + 1)) =
          1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1)) := by
        field_simp
        ring
      rw [hdiff]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hshift : ∑ k ∈ Finset.Ico 4 K,
        ((1 : ℝ) / (2 * (2 * (k : ℝ) - 1)) - (1 : ℝ) / (2 * (2 * (k : ℝ) + 1))) =
        ∑ m ∈ Finset.range (K - 4),
          ((1 : ℝ) / (2 * (2 * ((m + 4 : ℕ) : ℝ) - 1)) -
           (1 : ℝ) / (2 * (2 * (((m + 1) + 4 : ℕ) : ℝ) - 1))) := by
      have hK4 : 4 ≤ K := by omega
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring_nf
    have hsub : ∑ m ∈ Finset.range (K - 4),
        ((1 : ℝ) / (2 * (2 * ((m + 4 : ℕ) : ℝ) - 1)) -
         (1 : ℝ) / (2 * (2 * (((m + 1) + 4 : ℕ) : ℝ) - 1))) =
        (1 : ℝ) / (2 * (2 * ((0 + 4 : ℕ) : ℝ) - 1)) -
        (1 : ℝ) / (2 * (2 * (((K - 4) + 4 : ℕ) : ℝ) - 1)) := by
      exact Finset.sum_range_sub' (fun m => (1 : ℝ) / (2 * (2 * ((m + 4 : ℕ) : ℝ) - 1))) (K - 4)
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / (2 * (2 * (((K - 4) + 4 : ℕ) : ℝ) - 1)) := by
      have h1 : (4 : ℝ) ≤ (((K - 4) + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ (K - 4) + 4 by omega)
      have : (0 : ℝ) < 2 * (((K - 4) + 4 : ℕ) : ℝ) - 1 := by linarith
      positivity
    have hval : (1 : ℝ) / (2 * (2 * ((0 + 4 : ℕ) : ℝ) - 1)) = 1 / 14 := by norm_num
    linarith
  rw [hsplit, Finset.sum_union hdisj] at hsum1
  have h23 : ∑ k ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
      (1 : ℝ) / 25 + 1 / 49 := by
    norm_num
  linarith

private lemma sum_inv_le_three_sqrt (A : ℕ) (hA : 1 ≤ A) :
    ∑ p ∈ (Finset.range (2 * A)).filter (fun p => Nat.Prime p ∧ 5 ≤ p), (1 : ℝ) / (p : ℝ) ≤
      3 * ((Nat.sqrt A + 1 : ℕ) : ℝ) := by
  set P := (Finset.range (2 * A)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
  set s := Nat.sqrt A + 1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hs_sq : A < s * s := Nat.lt_succ_sqrt A
  set P1 := P.filter (fun p => p < s)
  set P2 := P.filter (fun p => ¬ p < s)
  have hpart : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) + ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p < s) (fun p => (1 : ℝ) / (p : ℝ))).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ≤ (s : ℝ) := by
    have hle1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ P1, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp5 : 5 ≤ p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      exact div_le_one_of_le₀ hpr (by linarith)
    have hcard : P1.card ≤ s := by
      have hsub : P1 ⊆ Finset.range s := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      simpa using Finset.card_le_card hsub
    have hcardr : (P1.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcard
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle1
    linarith
  have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ 2 * (s : ℝ) := by
    have hle2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ P2, (1 : ℝ) / (s : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hps : s ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
      have hpsr : (s : ℝ) ≤ (p : ℝ) := by exact_mod_cast hps
      exact one_div_le_one_div_of_le hs_pos hpsr
    have hcard : P2.card ≤ 2 * A := by
      have hsub : P2 ⊆ Finset.range (2 * A) := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      simpa using Finset.card_le_card hsub
    have hcardr : (P2.card : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hcard
    have hAs : (A : ℝ) ≤ (s : ℝ) * (s : ℝ) := by exact_mod_cast le_of_lt hs_sq
    simp only [Finset.sum_const, nsmul_eq_mul] at hle2
    have hmul : (P2.card : ℝ) * (1 / (s : ℝ)) ≤ 2 * (s : ℝ) := by
      rw [mul_one_div, div_le_iff₀ hs_pos]
      nlinarith
    linarith
  linarith

private noncomputable def sqfreeGrid (A : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (gridM A)) ×ˢ (Finset.range (gridM A))).filter
    (fun p => Squarefree (aVal A p.1 * cVal A p.2 * (aVal A p.1 + cVal A p.2)))

private lemma sqfree_prod_prime_cases {a c p : ℕ} (hp : Nat.Prime p)
    (hpp : p * p ∣ a * c * (a + c)) :
    (p ∣ a ∧ p ∣ c) ∨ p * p ∣ a ∨ p * p ∣ c ∨ p * p ∣ (a + c) := by
  by_cases hac : p ∣ a ∧ p ∣ c
  · exact Or.inl hac
  · right
    have hp_all : p ∣ a * c * (a + c) := dvd_trans (dvd_mul_right p p) hpp
    rcases hp.dvd_mul.mp hp_all with hpac | hpsum
    · rcases hp.dvd_mul.mp hpac with hpa | hpc
      · left
        have hnc : ¬ p ∣ c := fun hc => hac ⟨hpa, hc⟩
        have hns : ¬ p ∣ a + c := fun hs => hnc ((Nat.dvd_add_right hpa).mp hs)
        have hcop1 : Nat.Coprime (p * p) c :=
          (hp.coprime_iff_not_dvd.mpr hnc).mul_left (hp.coprime_iff_not_dvd.mpr hnc)
        have hcop2 : Nat.Coprime (p * p) (a + c) :=
          (hp.coprime_iff_not_dvd.mpr hns).mul_left (hp.coprime_iff_not_dvd.mpr hns)
        have hcop : Nat.Coprime (p * p) (c * (a + c)) := hcop1.mul_right hcop2
        have hpp' : p * p ∣ a * (c * (a + c)) := by simpa [mul_assoc] using hpp
        exact hcop.dvd_of_dvd_mul_right hpp'
      · right; left
        have hna : ¬ p ∣ a := fun ha => hac ⟨ha, hpc⟩
        have hns : ¬ p ∣ a + c := fun hs => hna ((Nat.dvd_add_left hpc).mp hs)
        have hcop1 : Nat.Coprime (p * p) a :=
          (hp.coprime_iff_not_dvd.mpr hna).mul_left (hp.coprime_iff_not_dvd.mpr hna)
        have hcop2 : Nat.Coprime (p * p) (a + c) :=
          (hp.coprime_iff_not_dvd.mpr hns).mul_left (hp.coprime_iff_not_dvd.mpr hns)
        have hcop : Nat.Coprime (p * p) (a * (a + c)) := hcop1.mul_right hcop2
        have hpp' : p * p ∣ c * (a * (a + c)) := by
          have : c * (a * (a + c)) = a * c * (a + c) := by ring
          rw [this]; exact hpp
        exact hcop.dvd_of_dvd_mul_right hpp'
    · by_cases hpa : p ∣ a
      · exact False.elim (hac ⟨hpa, (Nat.dvd_add_right hpa).mp hpsum⟩)
      · by_cases hpc : p ∣ c
        · exact False.elim (hac ⟨(Nat.dvd_add_left hpc).mp hpsum, hpc⟩)
        · right; right
          have hcop1 : Nat.Coprime (p * p) a :=
            (hp.coprime_iff_not_dvd.mpr hpa).mul_left (hp.coprime_iff_not_dvd.mpr hpa)
          have hcop2 : Nat.Coprime (p * p) c :=
            (hp.coprime_iff_not_dvd.mpr hpc).mul_left (hp.coprime_iff_not_dvd.mpr hpc)
          exact (hcop1.mul_right hcop2).dvd_of_dvd_mul_left hpp

private lemma card_sqfreeGrid_lower {A : ℕ} (hA : 2 ^ 35 ≤ A) :
    ((A : ℝ) ^ 2) / 1000 ≤ ((sqfreeGrid A).card : ℝ) := by
  classical
  set M := gridM A
  set U := (Finset.range M) ×ˢ (Finset.range M)
  set Bad := U.filter (fun p => ¬ Squarefree (aVal A p.1 * cVal A p.2 * (aVal A p.1 + cVal A p.2)))
  have hpart : (sqfreeGrid A).card + Bad.card = U.card := by
    unfold sqfreeGrid
    exact Finset.card_filter_add_card_filter_not _
  have hU_card : U.card = M * M := by simp [U]
  set P1 := (Finset.range (2 * A)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
  set P2 := (Finset.range (Nat.sqrt (31 * A) + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
  set P3 := (Finset.range (Nat.sqrt (2 * A) + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
  set P4 := (Finset.range (Nat.sqrt (33 * A) + 1)).filter (fun p => Nat.Prime p ∧ 5 ≤ p)
  set E1 : ℕ → Finset (ℕ × ℕ) := fun p => U.filter (fun q => p ∣ aVal A q.1 ∧ p ∣ cVal A q.2)
  set E2 : ℕ → Finset (ℕ × ℕ) := fun p => U.filter (fun q => p * p ∣ aVal A q.1)
  set E3 : ℕ → Finset (ℕ × ℕ) := fun p => U.filter (fun q => p * p ∣ cVal A q.2)
  set E4 : ℕ → Finset (ℕ × ℕ) := fun p => U.filter (fun q => p * p ∣ aVal A q.1 + cVal A q.2)
  have hBad_sub : Bad ⊆ P1.biUnion E1 ∪ P2.biUnion E2 ∪ P3.biUnion E3 ∪ P4.biUnion E4 := by
    intro q hq
    have hqU : q ∈ U := (Finset.mem_filter.mp hq).1
    have hnsq : ¬ Squarefree (aVal A q.1 * cVal A q.2 * (aVal A q.1 + cVal A q.2)) :=
      (Finset.mem_filter.mp hq).2
    have hq1 : q.1 < M := Finset.mem_range.mp (Finset.mem_product.mp hqU).1
    have hq2 : q.2 < M := Finset.mem_range.mp (Finset.mem_product.mp hqU).2
    have ha_b := aVal_bounds hA hq1
    have hc_b := cVal_bounds hA hq2
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨p, hp, hpp⟩ := hnsq
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have ha4 : aVal A q.1 % 4 = 1 := by unfold aVal; omega
      have hc4 : cVal A q.2 % 4 = 1 := by unfold cVal; omega
      have hmod : (aVal A q.1 * cVal A q.2 * (aVal A q.1 + cVal A q.2)) % 4 = 2 := by
        rw [Nat.mul_mod, Nat.mul_mod (aVal A q.1), Nat.add_mod, ha4, hc4]
      obtain ⟨k, hk⟩ := hpp
      omega
    have hp3 : p ≠ 3 := by
      intro h3; subst h3
      have ha3 : aVal A q.1 % 3 = 1 := by unfold aVal; omega
      have hc3 : cVal A q.2 % 3 = 1 := by unfold cVal; omega
      have hmod : (aVal A q.1 * cVal A q.2 * (aVal A q.1 + cVal A q.2)) % 3 = 2 := by
        rw [Nat.mul_mod, Nat.mul_mod (aVal A q.1), Nat.add_mod, ha3, hc3]
      obtain ⟨k, hk⟩ := hpp
      omega
    have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      have h4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp (by decide)
      omega
    rcases sqfree_prod_prime_cases hp hpp with ⟨hpa, hpc⟩ | hpa2 | hpc2 | hps2
    · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hqU, hpa, hpc⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, hp5⟩
      have : p ≤ cVal A q.2 := Nat.le_of_dvd (by omega) hpc
      omega
    · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hqU, hpa2⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, hp5⟩
      have hle : p * p ≤ 31 * A := le_trans (Nat.le_of_dvd (by omega) hpa2) (le_of_lt ha_b.2)
      exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hle)
    · apply Finset.mem_union_left; apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hqU, hpc2⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, hp5⟩
      have hle : p * p ≤ 2 * A := le_trans (Nat.le_of_dvd (by omega) hpc2) (le_of_lt hc_b.2)
      exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hle)
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hqU, hps2⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, hp5⟩
      have hle : p * p ≤ 33 * A := le_trans (Nat.le_of_dvd (by omega) hps2) (by omega)
      exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hle)
  have hE1_card : ∀ p ∈ P1, ((E1 p).card : ℝ) ≤ (M : ℝ) ^ 2 / (p : ℝ) ^ 2 + 2 * (M : ℝ) / (p : ℝ) + 1 := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp hp).2.1
    have hp5 := (Finset.mem_filter.mp hp).2.2
    have hcop := coprime_twelve_of_prime_ge_five hp_prime hp5
    have hsub : E1 p ⊆ ((Finset.range M).filter (fun i => p ∣ 12 * i + (12 * gridU0 A + 1))) ×ˢ
        ((Finset.range M).filter (fun j => p ∣ 12 * j + (12 * gridV0 A + 1))) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqU := Finset.mem_product.mp hq'.1
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hqU.1, ?_⟩, Finset.mem_filter.mpr ⟨hqU.2, ?_⟩⟩
      · convert hq'.2.1 using 1; unfold aVal; ring
      · convert hq'.2.2 using 1; unfold cVal; ring
    have hc1 := card_mod_twelve_le M p (12 * gridU0 A + 1) (by omega) hcop
    have hc2 := card_mod_twelve_le M p (12 * gridV0 A + 1) (by omega) hcop
    have hc : (E1 p).card ≤ (M / p + 1) * (M / p + 1) := by
      calc (E1 p).card ≤ _ := Finset.card_le_card hsub
        _ = _ * _ := Finset.card_product _ _
        _ ≤ _ := Nat.mul_le_mul hc1 hc2
    have hdiv : ((M / p : ℕ) : ℝ) ≤ (M : ℝ) / (p : ℝ) := Nat.cast_div_le
    have hcr : ((E1 p).card : ℝ) ≤ (((M / p : ℕ) : ℝ) + 1) * (((M / p : ℕ) : ℝ) + 1) := by
      exact_mod_cast hc
    have hsq : ((M : ℝ) / (p : ℝ) + 1) * ((M : ℝ) / (p : ℝ) + 1) =
        (M : ℝ) ^ 2 / (p : ℝ) ^ 2 + 2 * (M : ℝ) / (p : ℝ) + 1 := by ring
    nlinarith only [hcr, hdiv, hsq, show (0 : ℝ) ≤ ((M / p : ℕ) : ℝ) by positivity,
      show (0 : ℝ) ≤ (M : ℝ) / (p : ℝ) by positivity]
  have hE2_card : ∀ p ∈ P2, ((E2 p).card : ℝ) ≤ (M : ℝ) ^ 2 / (p : ℝ) ^ 2 + (M : ℝ) := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp hp).2.1
    have hp5 := (Finset.mem_filter.mp hp).2.2
    have hcop := (coprime_twelve_of_prime_ge_five hp_prime hp5).mul_right
      (coprime_twelve_of_prime_ge_five hp_prime hp5)
    have hsub : E2 p ⊆ ((Finset.range M).filter (fun i => p * p ∣ 12 * i + (12 * gridU0 A + 1))) ×ˢ
        Finset.range M := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqU := Finset.mem_product.mp hq'.1
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hqU.1, ?_⟩, hqU.2⟩
      convert hq'.2 using 1; unfold aVal; ring
    have hc1 := card_mod_twelve_le M (p * p) (12 * gridU0 A + 1) (by nlinarith) hcop
    have hc : (E2 p).card ≤ (M / (p * p) + 1) * M := by
      calc (E2 p).card ≤ _ := Finset.card_le_card hsub
        _ = _ * M := by rw [Finset.card_product, Finset.card_range]
        _ ≤ _ := Nat.mul_le_mul_right M hc1
    have hdiv : ((M / (p * p) : ℕ) : ℝ) ≤ (M : ℝ) / ((p * p : ℕ) : ℝ) := Nat.cast_div_le
    have hcr : ((E2 p).card : ℝ) ≤ (((M / (p * p) : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hc
    have hpp_cast : ((p * p : ℕ) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
    rw [hpp_cast] at hdiv
    have hmul : ((M : ℝ) / (p : ℝ) ^ 2 + 1) * (M : ℝ) = (M : ℝ) ^ 2 / (p : ℝ) ^ 2 + (M : ℝ) := by ring
    nlinarith only [hcr, hdiv, hmul, show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have hE3_card : ∀ p ∈ P3, ((E3 p).card : ℝ) ≤ (M : ℝ) ^ 2 / (p : ℝ) ^ 2 + (M : ℝ) := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp hp).2.1
    have hp5 := (Finset.mem_filter.mp hp).2.2
    have hcop := (coprime_twelve_of_prime_ge_five hp_prime hp5).mul_right
      (coprime_twelve_of_prime_ge_five hp_prime hp5)
    have hsub : E3 p ⊆ Finset.range M ×ˢ
        ((Finset.range M).filter (fun j => p * p ∣ 12 * j + (12 * gridV0 A + 1))) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqU := Finset.mem_product.mp hq'.1
      refine Finset.mem_product.mpr ⟨hqU.1, Finset.mem_filter.mpr ⟨hqU.2, ?_⟩⟩
      convert hq'.2 using 1; unfold cVal; ring
    have hc1 := card_mod_twelve_le M (p * p) (12 * gridV0 A + 1) (by nlinarith) hcop
    have hc : (E3 p).card ≤ M * (M / (p * p) + 1) := by
      calc (E3 p).card ≤ _ := Finset.card_le_card hsub
        _ = M * _ := by rw [Finset.card_product, Finset.card_range]
        _ ≤ _ := Nat.mul_le_mul_left M hc1
    have hdiv : ((M / (p * p) : ℕ) : ℝ) ≤ (M : ℝ) / ((p * p : ℕ) : ℝ) := Nat.cast_div_le
    have hcr : ((E3 p).card : ℝ) ≤ (M : ℝ) * (((M / (p * p) : ℕ) : ℝ) + 1) := by exact_mod_cast hc
    have hpp_cast : ((p * p : ℕ) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
    rw [hpp_cast] at hdiv
    have hmul : (M : ℝ) * ((M : ℝ) / (p : ℝ) ^ 2 + 1) = (M : ℝ) ^ 2 / (p : ℝ) ^ 2 + (M : ℝ) := by ring
    nlinarith only [hcr, hdiv, hmul, show (0 : ℝ) ≤ (M : ℝ) by positivity]
  have hE4_card : ∀ p ∈ P4, ((E4 p).card : ℝ) ≤ (M : ℝ) ^ 2 / (p : ℝ) ^ 2 + (M : ℝ) := by
    intro p hp
    have hp_prime := (Finset.mem_filter.mp hp).2.1
    have hp5 := (Finset.mem_filter.mp hp).2.2
    have hcop := (coprime_twelve_of_prime_ge_five hp_prime hp5).mul_right
      (coprime_twelve_of_prime_ge_five hp_prime hp5)
    have hfiber : (E4 p).card = ∑ i ∈ Finset.range M,
        ((Finset.range M).filter (fun j => p * p ∣ aVal A i + cVal A j)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
      · intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hqU := Finset.mem_product.mp hq'.1
        exact Finset.mem_sigma.mpr ⟨hqU.1, Finset.mem_filter.mpr ⟨hqU.2, hq'.2⟩⟩
      · intro q1 _ q2 _ h
        ext
        · exact congrArg Sigma.fst h
        · exact congrArg Sigma.snd h
      · intro x hx
        have hx' := Finset.mem_sigma.mp hx
        have hx2 := Finset.mem_filter.mp hx'.2
        exact ⟨(x.1, x.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx'.1, hx2.1⟩, hx2.2⟩, rfl⟩
    have hc : (E4 p).card ≤ M * (M / (p * p) + 1) := by
      rw [hfiber]
      calc
        ∑ i ∈ Finset.range M, ((Finset.range M).filter (fun j => p * p ∣ aVal A i + cVal A j)).card
            ≤ ∑ _i ∈ Finset.range M, (M / (p * p) + 1) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have heq : (Finset.range M).filter (fun j => p * p ∣ aVal A i + cVal A j) =
                  (Finset.range M).filter (fun j => p * p ∣ 12 * j + (aVal A i + 12 * gridV0 A + 1)) := by
                refine Finset.filter_congr fun j _ => ?_
                have : aVal A i + cVal A j = 12 * j + (aVal A i + 12 * gridV0 A + 1) := by
                  unfold cVal; ring
                rw [this]
              rw [heq]
              exact card_mod_twelve_le M (p * p) _ (by nlinarith) hcop
        _ = M * (M / (p * p) + 1) := by simp
    have hdiv : ((M / (p * p) : ℕ) : ℝ) ≤ (M : ℝ) / ((p * p : ℕ) : ℝ) := Nat.cast_div_le
    have hcr : ((E4 p).card : ℝ) ≤ (M : ℝ) * (((M / (p * p) : ℕ) : ℝ) + 1) := by exact_mod_cast hc
    have hpp_cast : ((p * p : ℕ) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
    rw [hpp_cast] at hdiv
    have hmul : (M : ℝ) * ((M : ℝ) / (p : ℝ) ^ 2 + 1) = (M : ℝ) ^ 2 / (p : ℝ) ^ 2 + (M : ℝ) := by ring
    nlinarith only [hcr, hdiv, hmul, show (0 : ℝ) ≤ (M : ℝ) by positivity]
  -- Sum the 4 bounds
  set s := Nat.sqrt A + 1
  have hS1 : ∑ p ∈ P1, ((E1 p).card : ℝ) ≤ (1 / 7 : ℝ) * (M : ℝ) ^ 2 + 6 * (M : ℝ) * (s : ℝ) + 2 * (A : ℝ) := by
    calc
      ∑ p ∈ P1, ((E1 p).card : ℝ)
          ≤ ∑ p ∈ P1, ((M : ℝ) ^ 2 / (p : ℝ) ^ 2 + 2 * (M : ℝ) / (p : ℝ) + 1) := Finset.sum_le_sum hE1_card
      _ = (M : ℝ) ^ 2 * (∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2) +
          2 * (M : ℝ) * (∑ p ∈ P1, (1 : ℝ) / (p : ℝ)) + (P1.card : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun p _ => by ring
            · refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (M : ℝ) ^ 2 * (1 / 7) + 2 * (M : ℝ) * (3 * (s : ℝ)) + 2 * (A : ℝ) := by
            have hinv2 := sum_inv_sq_primes_ge_five (2 * A)
            have hinv1 := sum_inv_le_three_sqrt A (by omega)
            have hP1c : (P1.card : ℝ) ≤ 2 * (A : ℝ) := by
              have : P1.card ≤ 2 * A := by
                simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range (2 * A)))
              exact_mod_cast this
            nlinarith [sq_nonneg (M : ℝ), show (0 : ℝ) ≤ (M : ℝ) by positivity]
      _ = (1 / 7 : ℝ) * (M : ℝ) ^ 2 + 6 * (M : ℝ) * (s : ℝ) + 2 * (A : ℝ) := by ring
  have hS2 : ∑ p ∈ P2, ((E2 p).card : ℝ) ≤ (1 / 7 : ℝ) * (M : ℝ) ^ 2 + 6 * (M : ℝ) * (s : ℝ) := by
    have hP2c : P2.card ≤ 6 * s := by
      have h1 : P2.card ≤ Nat.sqrt (31 * A) + 1 := by
        simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range (Nat.sqrt (31 * A) + 1)))
      have hsq : 31 * A < (6 * s) ^ 2 := by
        have hsA : A < s * s := Nat.lt_succ_sqrt A
        nlinarith only [hsA]
      have h2 : Nat.sqrt (31 * A) < 6 * s := Nat.sqrt_lt'.mpr hsq
      omega
    calc
      ∑ p ∈ P2, ((E2 p).card : ℝ)
          ≤ ∑ p ∈ P2, ((M : ℝ) ^ 2 / (p : ℝ) ^ 2 + (M : ℝ)) := Finset.sum_le_sum hE2_card
      _ = (M : ℝ) ^ 2 * (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) + (P2.card : ℝ) * (M : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (M : ℝ) ^ 2 * (1 / 7) + (6 * (s : ℝ)) * (M : ℝ) := by
            have hinv2 := sum_inv_sq_primes_ge_five (Nat.sqrt (31 * A) + 1)
            have hcr : (P2.card : ℝ) ≤ 6 * (s : ℝ) := by exact_mod_cast hP2c
            nlinarith [sq_nonneg (M : ℝ), show (0 : ℝ) ≤ (M : ℝ) by positivity]
      _ = (1 / 7 : ℝ) * (M : ℝ) ^ 2 + 6 * (M : ℝ) * (s : ℝ) := by ring
  have hS3 : ∑ p ∈ P3, ((E3 p).card : ℝ) ≤ (1 / 7 : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) * (s : ℝ) := by
    have hP3c : P3.card ≤ 2 * s := by
      have h1 : P3.card ≤ Nat.sqrt (2 * A) + 1 := by
        simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range (Nat.sqrt (2 * A) + 1)))
      have hsq : 2 * A < (2 * s) ^ 2 := by
        have hsA : A < s * s := Nat.lt_succ_sqrt A
        nlinarith only [hsA]
      have h2 : Nat.sqrt (2 * A) < 2 * s := Nat.sqrt_lt'.mpr hsq
      omega
    calc
      ∑ p ∈ P3, ((E3 p).card : ℝ)
          ≤ ∑ p ∈ P3, ((M : ℝ) ^ 2 / (p : ℝ) ^ 2 + (M : ℝ)) := Finset.sum_le_sum hE3_card
      _ = (M : ℝ) ^ 2 * (∑ p ∈ P3, (1 : ℝ) / (p : ℝ) ^ 2) + (P3.card : ℝ) * (M : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (M : ℝ) ^ 2 * (1 / 7) + (2 * (s : ℝ)) * (M : ℝ) := by
            have hinv2 := sum_inv_sq_primes_ge_five (Nat.sqrt (2 * A) + 1)
            have hcr : (P3.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hP3c
            nlinarith [sq_nonneg (M : ℝ), show (0 : ℝ) ≤ (M : ℝ) by positivity]
      _ = (1 / 7 : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) * (s : ℝ) := by ring
  have hS4 : ∑ p ∈ P4, ((E4 p).card : ℝ) ≤ (1 / 7 : ℝ) * (M : ℝ) ^ 2 + 6 * (M : ℝ) * (s : ℝ) := by
    have hP4c : P4.card ≤ 6 * s := by
      have h1 : P4.card ≤ Nat.sqrt (33 * A) + 1 := by
        simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range (Nat.sqrt (33 * A) + 1)))
      have hsq : 33 * A < (6 * s) ^ 2 := by
        have hsA : A < s * s := Nat.lt_succ_sqrt A
        nlinarith only [hsA]
      have h2 : Nat.sqrt (33 * A) < 6 * s := Nat.sqrt_lt'.mpr hsq
      omega
    calc
      ∑ p ∈ P4, ((E4 p).card : ℝ)
          ≤ ∑ p ∈ P4, ((M : ℝ) ^ 2 / (p : ℝ) ^ 2 + (M : ℝ)) := Finset.sum_le_sum hE4_card
      _ = (M : ℝ) ^ 2 * (∑ p ∈ P4, (1 : ℝ) / (p : ℝ) ^ 2) + (P4.card : ℝ) * (M : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (M : ℝ) ^ 2 * (1 / 7) + (6 * (s : ℝ)) * (M : ℝ) := by
            have hinv2 := sum_inv_sq_primes_ge_five (Nat.sqrt (33 * A) + 1)
            have hcr : (P4.card : ℝ) ≤ 6 * (s : ℝ) := by exact_mod_cast hP4c
            nlinarith [sq_nonneg (M : ℝ), show (0 : ℝ) ≤ (M : ℝ) by positivity]
      _ = (1 / 7 : ℝ) * (M : ℝ) ^ 2 + 6 * (M : ℝ) * (s : ℝ) := by ring
  have hBad_card : (Bad.card : ℝ) ≤
      (4 / 7 : ℝ) * (M : ℝ) ^ 2 + 20 * (M : ℝ) * (s : ℝ) + 2 * (A : ℝ) := by
    have hnat : Bad.card ≤
        (∑ p ∈ P1, (E1 p).card) + (∑ p ∈ P2, (E2 p).card) +
        (∑ p ∈ P3, (E3 p).card) + (∑ p ∈ P4, (E4 p).card) := by
      have h1 := Finset.card_le_card hBad_sub
      have h2 := Finset.card_union_le (P1.biUnion E1 ∪ P2.biUnion E2 ∪ P3.biUnion E3) (P4.biUnion E4)
      have h3 := Finset.card_union_le (P1.biUnion E1 ∪ P2.biUnion E2) (P3.biUnion E3)
      have h4 := Finset.card_union_le (P1.biUnion E1) (P2.biUnion E2)
      have hb1 : (P1.biUnion E1).card ≤ ∑ p ∈ P1, (E1 p).card := Finset.card_biUnion_le
      have hb2 : (P2.biUnion E2).card ≤ ∑ p ∈ P2, (E2 p).card := Finset.card_biUnion_le
      have hb3 : (P3.biUnion E3).card ≤ ∑ p ∈ P3, (E3 p).card := Finset.card_biUnion_le
      have hb4 : (P4.biUnion E4).card ≤ ∑ p ∈ P4, (E4 p).card := Finset.card_biUnion_le
      omega
    have hr : (Bad.card : ℝ) ≤
        (∑ p ∈ P1, ((E1 p).card : ℝ)) + (∑ p ∈ P2, ((E2 p).card : ℝ)) +
        (∑ p ∈ P3, ((E3 p).card : ℝ)) + (∑ p ∈ P4, ((E4 p).card : ℝ)) := by
      exact_mod_cast hnat
    linarith
  have hM_ge : (A : ℝ) / 16 ≤ (M : ℝ) := by
    have h3 : A ≤ 16 * M := by unfold M gridM; omega
    have h4 : (A : ℝ) ≤ 16 * (M : ℝ) := by exact_mod_cast h3
    linarith
  have hs_le : 280 * (s : ℝ) ≤ (M : ℝ) := by
    have hsqrt_le : Nat.sqrt A * Nat.sqrt A ≤ A := Nat.sqrt_le A
    have hsqrt_ge : 2 ^ 17 ≤ Nat.sqrt A := by
      rw [Nat.le_sqrt]
      omega
    have hs_nat : 280 * s ≤ M := by
      have h1 : 16 * (280 * s) ≤ A := by
        have h2 : s ≤ 2 * Nat.sqrt A := by omega
        have h3 : 16 * 280 * 2 ≤ Nat.sqrt A := by omega
        nlinarith
      unfold M gridM
      omega
    exact_mod_cast hs_nat
  have hA_le_M2 : 28 * (A : ℝ) ≤ (M : ℝ) ^ 2 := by
    have hAr : (2 ^ 35 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith
  have hpart_r : ((sqfreeGrid A).card : ℝ) + (Bad.card : ℝ) = (M : ℝ) ^ 2 := by
    have : (sqfreeGrid A).card + Bad.card = M * M := by rw [hpart, hU_card]
    have h' : ((sqfreeGrid A).card : ℝ) + (Bad.card : ℝ) = (M : ℝ) * (M : ℝ) := by
      exact_mod_cast this
    linarith
  nlinarith

/-! #### Module 2.2: Mediant triples and algebraic properties -/

private def g1Set (a c G : ℕ) : Finset ℕ :=
  (Finset.Ico G (2 * G)).filter (fun g1 => c ∣ a * g1 + 1)

private def g2Val (a c g1 : ℕ) : ℕ := (a * g1 + 1) / c
private def tripleX (a c g1 : ℕ) : ℕ := a * g1 * (g1 + g2Val a c g1)
private def tripleY (a c g1 : ℕ) : ℕ := (a + c) * g1 * g2Val a c g1
private def tripleZ (a c g1 : ℕ) : ℕ := c * g2Val a c g1 * (g1 + g2Val a c g1)
private def tripleBox (G a c g1 : ℕ) : ℕ := tripleX a c g1 / (65 * G)

private lemma coprime_of_sqfree_prod {a c : ℕ} (hsq : Squarefree (a * c * (a + c))) :
    Nat.Coprime a c := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  have hdvd : Nat.gcd a c * Nat.gcd a c ∣ a * c * (a + c) := by
    have h1 : Nat.gcd a c * Nat.gcd a c ∣ a * c :=
      Nat.mul_dvd_mul (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_right a c)
    exact dvd_mul_of_dvd_left h1 (a + c)
  have hu : IsUnit (Nat.gcd a c) := hsq (Nat.gcd a c) hdvd
  exact h (Nat.isUnit_iff.mp hu)

private lemma exists_g0_mod {a c G : ℕ} (hc : 2 ≤ c) (hcop : Nat.Coprime a c) :
    ∃ g0 ∈ Finset.Ico G (G + c), c ∣ a * g0 + 1 := by
  have hbez := Nat.gcd_eq_gcd_ab a c
  rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hbez
  set rZ : ℤ := (-Nat.gcdA a c) % (c : ℤ)
  have hrZ_nonneg : 0 ≤ rZ := Int.emod_nonneg _ (by omega)
  set r : ℕ := rZ.toNat
  have hr_cast : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nonneg
  have hr_dvd : c ∣ a * r + 1 := by
    have hdvd_int : (c : ℤ) ∣ (a : ℤ) * (r : ℤ) + 1 := by
      have hmod : ((a : ℤ) * (r : ℤ) + 1) % (c : ℤ) = 0 := by
        rw [hr_cast]
        simp only [rZ]
        rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
        have heq : (a : ℤ) * (-Nat.gcdA a c) + 1 = (c : ℤ) * Nat.gcdB a c := by
          push_cast at hbez
          linarith only [hbez]
        rw [heq, Int.mul_emod_right]
      exact Int.dvd_of_emod_eq_zero hmod
    exact_mod_cast hdvd_int
  have hr_mod : (a * r + 1) % c = 0 := Nat.dvd_iff_mod_eq_zero.mp hr_dvd
  set shift := (r + c - G % c) % c
  set g0 := G + shift
  refine ⟨g0, Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
  · have : shift < c := Nat.mod_lt _ (by omega)
    omega
  · rw [Nat.dvd_iff_mod_eq_zero]
    have hg0_mod : g0 % c = r % c := by
      have hGlt : G % c < c := Nat.mod_lt G (by omega)
      have : g0 % c = (G % c + shift) % c := by
        simp only [g0]
        rw [Nat.add_mod, Nat.mod_mod]
      rw [this]
      simp only [shift]
      rw [Nat.add_mod_mod]
      have hadd : G % c + (r + c - G % c) = r + c := by omega
      rw [hadd, Nat.add_mod_right]
    rw [Nat.add_mod, Nat.mul_mod, hg0_mod, ← Nat.mul_mod, ← Nat.add_mod, hr_mod]

private lemma card_g1Set_bounds {A G a c : ℕ} (hA : 2 ^ 35 ≤ A) (hG : A ^ 12 ≤ G)
    (hc_lo : A ≤ c) (hc_hi : c < 2 * A) (hcop : Nat.Coprime a c) :
    (G : ℝ) / (3 * (A : ℝ)) ≤ ((g1Set a c G).card : ℝ) ∧
    ((g1Set a c G).card : ℝ) ≤ 2 * (G : ℝ) / (A : ℝ) := by
  have hc_ge2 : 2 ≤ c := by omega
  have hG_ge : 10 * c ≤ G := by
    have h1 : A ^ 2 ≤ A ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
    have h2 : 20 * A ≤ A ^ 2 := by nlinarith only [hA]
    nlinarith only [hG, hc_hi, h1, h2]
  constructor
  · obtain ⟨g0, hg0_mem, hg0_dvd⟩ := exists_g0_mod (G := G) hc_ge2 hcop
    have hg0_b := Finset.mem_Ico.mp hg0_mem
    set K := (G - c) / c
    have hinj : Set.InjOn (fun k => g0 + k * c) (Finset.range K : Set ℕ) := by
      intro k1 _ k2 _ heq
      dsimp only at heq
      have : k1 * c = k2 * c := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    have hmaps : Set.MapsTo (fun k => g0 + k * c) (Finset.range K : Set ℕ) (g1Set a c G : Set ℕ) := by
      intro k hk
      have hk' : k < K := Finset.mem_range.mp hk
      simp only [g1Set, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have hkc : (k + 1) * c ≤ K * c := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hk')
        have hKc : K * c ≤ G - c := Nat.div_mul_le_self (G - c) c
        have hadd : c + k * c = (k + 1) * c := by ring
        omega
      · have : a * (g0 + k * c) + 1 = (a * g0 + 1) + c * (a * k) := by ring
        rw [this]
        exact dvd_add hg0_dvd (dvd_mul_right c (a * k))
    have hcard : K ≤ (g1Set a c G).card := by
      simpa using Finset.card_le_card_of_injOn (fun k => g0 + k * c) hmaps hinj
    have hK_ge : G ≤ 3 * A * K := by
      have hdm := Nat.div_add_mod (G - c) c
      have hml := Nat.mod_lt (G - c) (by omega : 0 < c)
      have h1 : G - c < (K + 1) * c := by
        have : c * K + (G - c) % c = G - c := hdm
        nlinarith only [this, hml]
      have h2 : G ≤ (K + 2) * c := by
        have : (K + 1) * c + c = (K + 2) * c := by ring
        omega
      have hK_ge4 : 4 ≤ K := by
        have : 9 * c ≤ G - c := by omega
        have : 9 ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      have h3 : (K + 2) * c ≤ 3 * A * K := by
        have : (K + 2) * c ≤ (K + 2) * (2 * A) := Nat.mul_le_mul_left _ (le_of_lt hc_hi)
        nlinarith only [this, hK_ge4, hA]
      omega
    have hKr : (G : ℝ) ≤ 3 * (A : ℝ) * (K : ℝ) := by exact_mod_cast hK_ge
    have hcr : (K : ℝ) ≤ ((g1Set a c G).card : ℝ) := by exact_mod_cast hcard
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hKr, hcr, show (0 : ℝ) ≤ (A : ℝ) by positivity]
  · have hinj : Set.InjOn (fun g1 => (g1 - G) / c) (g1Set a c G : Set ℕ) := by
      intro g1 hg1 g1' hg1' hdiv
      dsimp only at hdiv
      have h1 := Finset.mem_filter.mp hg1
      have h2 := Finset.mem_filter.mp hg1'
      have hb1 := Finset.mem_Ico.mp h1.1
      have hb2 := Finset.mem_Ico.mp h2.1
      have haux : ∀ x y, G ≤ x → x ≤ y → c ∣ a * x + 1 → c ∣ a * y + 1 →
          (x - G) / c = (y - G) / c → x = y := by
        intro x y hGx hxy hx hy hq
        have ha_sub : c ∣ a * (y - x) := by
          have : a * (y - x) = (a * y + 1) - (a * x + 1) := by
            rw [Nat.mul_sub]; omega
          rw [this]
          exact Nat.dvd_sub hy hx
        have hdvd : c ∣ y - x := hcop.symm.dvd_of_dvd_mul_left ha_sub
        have hlt : y - x < c := by
          have h1 := Nat.div_add_mod (x - G) c
          have h2 := Nat.div_add_mod (y - G) c
          have h3 := Nat.mod_lt (y - G) (by omega : 0 < c)
          rw [hq] at h1
          omega
        obtain ⟨k, hk⟩ := hdvd
        cases k with
        | zero => omega
        | succ k =>
          have : c ≤ c * (k + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos k)
          omega
      rcases le_total g1 g1' with hle | hle
      · exact haux g1 g1' hb1.1 hle h1.2 h2.2 hdiv
      · exact (haux g1' g1 hb2.1 hle h2.2 h1.2 hdiv.symm).symm
    have hmaps : Set.MapsTo (fun g1 => (g1 - G) / c) (g1Set a c G : Set ℕ)
        (Finset.range (G / c + 1) : Set ℕ) := by
      intro g1 hg1
      have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp hg1).1
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have hcard : (g1Set a c G).card ≤ G / c + 1 := by
      simpa using Finset.card_le_card_of_injOn (fun g1 => (g1 - G) / c) hmaps hinj
    have hdiv : ((G / c : ℕ) : ℝ) ≤ (G : ℝ) / (c : ℝ) := Nat.cast_div_le
    have hcr : ((g1Set a c G).card : ℝ) ≤ ((G / c : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    have hG_A : (A : ℝ) ≤ (G : ℝ) := by
      have : A ≤ G := le_trans (Nat.le_self_pow (by decide : 12 ≠ 0) A) hG
      exact_mod_cast this
    have hAc : (A : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_lo
    have hGc : (G : ℝ) / (c : ℝ) ≤ (G : ℝ) / (A : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hAc
    have h1_le : (1 : ℝ) ≤ (G : ℝ) / (A : ℝ) := (one_le_div (by positivity)).mpr hG_A
    have hring : 2 * (G : ℝ) / (A : ℝ) = 2 * ((G : ℝ) / (A : ℝ)) := by ring
    linarith only [hcr, hdiv, hGc, h1_le, hring]

private lemma triple_identities {A G a c g1 : ℕ} (hA : 2 ^ 35 ≤ A) (hG : A ^ 12 ≤ G)
    (ha_lo : 30 * A ≤ a) (ha_hi : a < 31 * A) (hc_lo : A ≤ c) (hc_hi : c < 2 * A)
    (hg1 : g1 ∈ g1Set a c G) :
    c * g2Val a c g1 = a * g1 + 1 ∧
    tripleY a c g1 = tripleX a c g1 + g1 ∧
    tripleZ a c g1 = tripleY a c g1 + g2Val a c g1 ∧
    15 * G ≤ g2Val a c g1 ∧ g2Val a c g1 ≤ 63 * G ∧
    g1 + g2Val a c g1 ≤ 65 * G ∧
    c * tripleX a c g1 = a * (a + c) * g1 ^ 2 + a * g1 ∧
    Nat.lcm (tripleX a c g1) (Nat.lcm (tripleY a c g1) (tripleZ a c g1)) ≤
      20000000 * (A * G) ^ 3 ∧
    450 * A * G ^ 2 ≤ tripleX a c g1 ∧
    tripleZ a c g1 ≤ 8190 * A * G ^ 2 := by
  have hAG_le : A ≤ G := le_trans (Nat.le_self_pow (by decide : 12 ≠ 0) A) hG
  have hg1_f := Finset.mem_filter.mp hg1
  have hg1_b := Finset.mem_Ico.mp hg1_f.1
  have hdvd : c ∣ a * g1 + 1 := hg1_f.2
  have hcg2 : c * g2Val a c g1 = a * g1 + 1 := Nat.mul_div_cancel' hdvd
  set g2 := g2Val a c g1
  have hY : tripleY a c g1 = tripleX a c g1 + g1 := by
    unfold tripleX tripleY
    change (a + c) * g1 * g2 = a * g1 * (g1 + g2) + g1
    have hmul : c * g2 * g1 = (a * g1 + 1) * g1 := by rw [hcg2]
    linarith only [hmul, show (a + c) * g1 * g2 = a * g1 * g2 + c * g2 * g1 by ring,
      show a * g1 * (g1 + g2) + g1 = a * g1 * g2 + (a * g1 + 1) * g1 by ring]
  have hZ : tripleZ a c g1 = tripleY a c g1 + g2 := by
    unfold tripleY tripleZ
    change c * g2 * (g1 + g2) = (a + c) * g1 * g2 + g2
    have hmul : c * g2 * g2 = (a * g1 + 1) * g2 := by rw [hcg2]
    linarith only [hmul, show c * g2 * (g1 + g2) = c * g1 * g2 + c * g2 * g2 by ring,
      show (a + c) * g1 * g2 + g2 = c * g1 * g2 + (a * g1 + 1) * g2 by ring]
  have hg2_lo : 15 * G ≤ g2 := by
    have h1 : 30 * A * G ≤ a * g1 := by
      calc 30 * A * G = (30 * A) * G := by ring
        _ ≤ a * g1 := Nat.mul_le_mul ha_lo hg1_b.1
    have h2 : c * g2 ≤ 2 * A * g2 := Nat.mul_le_mul_right g2 (le_of_lt hc_hi)
    have h3 : 2 * A * (15 * G) ≤ 2 * A * g2 := by
      have : 2 * A * (15 * G) = 30 * A * G := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hg2_hi : g2 ≤ 63 * G := by
    have h1 : a * g1 ≤ 31 * A * (2 * G) := Nat.mul_le_mul (le_of_lt ha_hi) (le_of_lt hg1_b.2)
    have h2 : A * g2 ≤ c * g2 := Nat.mul_le_mul_right g2 hc_lo
    have h3 : A * g2 ≤ A * (63 * G) := by
      have hAG1 : 1 ≤ A * G := Nat.mul_pos (by omega) (by omega)
      have : 31 * A * (2 * G) + 1 ≤ A * (63 * G) := by
        have : 31 * A * (2 * G) = 62 * (A * G) := by ring
        have : A * (63 * G) = 63 * (A * G) := by ring
        omega
      omega
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hsum_hi : g1 + g2 ≤ 65 * G := by omega
  have hXeq : c * tripleX a c g1 = a * (a + c) * g1 ^ 2 + a * g1 := by
    unfold tripleX
    change c * (a * g1 * (g1 + g2)) = a * (a + c) * g1 ^ 2 + a * g1
    calc c * (a * g1 * (g1 + g2)) = a * c * g1 ^ 2 + a * g1 * (c * g2) := by ring
      _ = a * c * g1 ^ 2 + a * g1 * (a * g1 + 1) := by rw [hcg2]
      _ = a * (a + c) * g1 ^ 2 + a * g1 := by ring
  have hlcm_dvd : Nat.lcm (tripleX a c g1) (Nat.lcm (tripleY a c g1) (tripleZ a c g1)) ∣
      a * c * (a + c) * g1 * g2 * (g1 + g2) := by
    refine Nat.lcm_dvd ?_ (Nat.lcm_dvd ?_ ?_)
    · unfold tripleX; refine ⟨c * (a + c) * g2, by ring⟩
    · unfold tripleY; refine ⟨a * c * (g1 + g2), by ring⟩
    · unfold tripleZ; refine ⟨a * (a + c) * g1, by ring⟩
  have hprod_pos : 0 < a * c * (a + c) * g1 * g2 * (g1 + g2) := by
    have ha_pos : 0 < a := by omega
    have hc_pos : 0 < c := by omega
    have hg1_pos : 0 < g1 := by omega
    have hg2_pos : 0 < g2 := by omega
    positivity
  have hlcm_le : Nat.lcm (tripleX a c g1) (Nat.lcm (tripleY a c g1) (tripleZ a c g1)) ≤
      20000000 * (A * G) ^ 3 := by
    have h1 := Nat.le_of_dvd hprod_pos hlcm_dvd
    have h2 : a * c * (a + c) ≤ 2046 * A ^ 3 := by
      have h2a : a * c ≤ (31 * A) * (2 * A) := Nat.mul_le_mul (le_of_lt ha_hi) (le_of_lt hc_hi)
      have h2b : a + c ≤ 33 * A := by omega
      calc a * c * (a + c) ≤ (31 * A * (2 * A)) * (33 * A) := Nat.mul_le_mul h2a h2b
        _ = 2046 * A ^ 3 := by ring
    have h3 : g1 * g2 * (g1 + g2) ≤ 8190 * G ^ 3 := by
      have h3a : g1 * g2 ≤ (2 * G) * (63 * G) := Nat.mul_le_mul (le_of_lt hg1_b.2) hg2_hi
      calc g1 * g2 * (g1 + g2) ≤ (2 * G * (63 * G)) * (65 * G) := Nat.mul_le_mul h3a hsum_hi
        _ = 8190 * G ^ 3 := by ring
    have h4 : a * c * (a + c) * g1 * g2 * (g1 + g2) = (a * c * (a + c)) * (g1 * g2 * (g1 + g2)) := by ring
    have h5 : (2046 * A ^ 3) * (8190 * G ^ 3) ≤ 20000000 * (A * G) ^ 3 := by
      have hmul : (2046 * A ^ 3) * (8190 * G ^ 3) = 16756740 * (A * G) ^ 3 := by ring
      rw [hmul]
      exact Nat.mul_le_mul_right _ (by decide)
    calc Nat.lcm _ _ ≤ _ := h1
      _ = (a * c * (a + c)) * (g1 * g2 * (g1 + g2)) := h4
      _ ≤ (2046 * A ^ 3) * (8190 * G ^ 3) := Nat.mul_le_mul h2 h3
      _ ≤ 20000000 * (A * G) ^ 3 := h5
  have hX_lo : 450 * A * G ^ 2 ≤ tripleX a c g1 := by
    unfold tripleX
    change 450 * A * G ^ 2 ≤ a * g1 * (g1 + g2)
    have h1 : (30 * A) * G ≤ a * g1 := Nat.mul_le_mul ha_lo hg1_b.1
    have h2 : 15 * G ≤ g1 + g2 := by omega
    calc 450 * A * G ^ 2 = (30 * A * G) * (15 * G) := by ring
      _ ≤ (a * g1) * (g1 + g2) := Nat.mul_le_mul h1 h2
  have hZ_hi : tripleZ a c g1 ≤ 8190 * A * G ^ 2 := by
    unfold tripleZ
    change c * g2 * (g1 + g2) ≤ 8190 * A * G ^ 2
    have h1 : c * g2 ≤ (2 * A) * (63 * G) := Nat.mul_le_mul (le_of_lt hc_hi) hg2_hi
    calc c * g2 * (g1 + g2) ≤ (2 * A * (63 * G)) * (65 * G) := Nat.mul_le_mul h1 hsum_hi
      _ = 8190 * A * G ^ 2 := by ring
  exact ⟨hcg2, hY, hZ, hg2_lo, hg2_hi, hsum_hi, hXeq, hlcm_le, hX_lo, hZ_hi⟩

/-! #### Module 2.3: Diagonal, Case 2A (zero collisions), and Case 2B (Dirichlet + Liouville) -/

private lemma diag_box_inj {A G a c g1 g1' : ℕ} (hA : 2 ^ 35 ≤ A) (hG : A ^ 12 ≤ G)
    (ha_lo : 30 * A ≤ a) (ha_hi : a < 31 * A) (hc_lo : A ≤ c) (hc_hi : c < 2 * A)
    (hg1 : g1 ∈ g1Set a c G) (hg1' : g1' ∈ g1Set a c G)
    (hbox : tripleBox G a c g1 = tripleBox G a c g1') : g1 = g1' := by
  have hAG_le : A ≤ G := le_trans (Nat.le_self_pow (by decide : 12 ≠ 0) A) hG
  have haux : ∀ x y, x ∈ g1Set a c G → y ∈ g1Set a c G → x < y →
      tripleBox G a c x ≠ tripleBox G a c y := by
    intro x y hx hy hxy hbx
    have hx_id := triple_identities hA hG ha_lo ha_hi hc_lo hc_hi hx
    have hy_id := triple_identities hA hG ha_lo ha_hi hc_lo hc_hi hy
    have hxb := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    have hyb := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1
    have h1 : c * tripleX a c x = a * (a + c) * x ^ 2 + a * x := hx_id.2.2.2.2.2.2.1
    have h2 : c * tripleX a c y = a * (a + c) * y ^ 2 + a * y := hy_id.2.2.2.2.2.2.1
    have hx2y2 : x ^ 2 + 2 * G ≤ y ^ 2 := by
      have hyx : x + 1 ≤ y := hxy
      calc x ^ 2 + 2 * G ≤ x ^ 2 + 2 * x + 1 := by omega
        _ = (x + 1) ^ 2 := by ring
        _ ≤ y ^ 2 := Nat.pow_le_pow_left hyx 2
    have hxy_le : tripleX a c x ≤ tripleX a c y := by
      have hcx : c * tripleX a c x ≤ c * tripleX a c y := by
        have hsq : x ^ 2 ≤ y ^ 2 := by omega
        have hm1 : a * (a + c) * x ^ 2 ≤ a * (a + c) * y ^ 2 := Nat.mul_le_mul_left _ hsq
        have hm2 : a * x ≤ a * y := Nat.mul_le_mul_left _ (le_of_lt hxy)
        omega
      exact Nat.le_of_mul_le_mul_left hcx (by omega)
    have hdiff_c : 1860 * A ^ 2 * G ≤ c * (tripleX a c y - tripleX a c x) := by
      have haac : 930 * A ^ 2 ≤ a * (a + c) := by
        calc 930 * A ^ 2 = (30 * A) * (31 * A) := by ring
          _ ≤ a * (a + c) := Nat.mul_le_mul ha_lo (by omega)
      have hm : 1860 * A ^ 2 * G ≤ a * (a + c) * (y ^ 2 - x ^ 2) := by
        calc 1860 * A ^ 2 * G = (930 * A ^ 2) * (2 * G) := by ring
          _ ≤ a * (a + c) * (y ^ 2 - x ^ 2) := Nat.mul_le_mul haac (by omega)
      have hmul_sub : c * (tripleX a c y - tripleX a c x) = c * tripleX a c y - c * tripleX a c x :=
        Nat.mul_sub c _ _
      have hsub2 : a * (a + c) * (y ^ 2 - x ^ 2) = a * (a + c) * y ^ 2 - a * (a + c) * x ^ 2 :=
        Nat.mul_sub _ _ _
      have hax : a * x ≤ a * y := Nat.mul_le_mul_left _ (le_of_lt hxy)
      omega
    have hdiff : 65 * G ≤ tripleX a c y - tripleX a c x := by
      have h1 : c * (65 * G) ≤ 1860 * A ^ 2 * G := by
        have h2 : c ≤ 2 * A := le_of_lt hc_hi
        have h3 : 2 * A * (65 * G) ≤ 1860 * A ^ 2 * G := by
          have h4 : 130 * (A * G) ≤ 1860 * A * (A * G) := by
            have : 130 ≤ 1860 * A := by omega
            exact Nat.mul_le_mul_right _ this
          calc 2 * A * (65 * G) = 130 * (A * G) := by ring
            _ ≤ 1860 * A * (A * G) := h4
            _ = 1860 * A ^ 2 * G := by ring
        exact le_trans (Nat.mul_le_mul_right _ h2) h3
      exact Nat.le_of_mul_le_mul_left (le_trans h1 hdiff_c) (by omega)
    have hW : 0 < 65 * G := by omega
    have hd1 := Nat.div_add_mod (tripleX a c x) (65 * G)
    have hd2 := Nat.div_add_mod (tripleX a c y) (65 * G)
    have hd3 := Nat.mod_lt (tripleX a c x) hW
    have hd4 := Nat.mod_lt (tripleX a c y) hW
    unfold tripleBox at hbx
    rw [hbx] at hd1
    omega
  rcases lt_trichotomy g1 g1' with hlt | heq | hgt
  · exact False.elim (haux g1 g1' hg1 hg1' hlt hbox)
  · exact heq
  · exact False.elim (haux g1' g1 hg1' hg1 hgt hbox.symm)

private lemma case2a_no_collision {A G i j i' j' g1 g1' : ℕ}
    (hA : 2 ^ 35 ≤ A) (hG : A ^ 12 ≤ G)
    (hp : (i, j) ∈ sqfreeGrid A) (hp' : (i', j') ∈ sqfreeGrid A)
    (hne : (i, j) ≠ (i', j'))
    (hMeq : aVal A i * cVal A j * (aVal A i + cVal A j) =
            aVal A i' * cVal A j' * (aVal A i' + cVal A j'))
    (hg1 : g1 ∈ g1Set (aVal A i) (cVal A j) G)
    (hg1' : g1' ∈ g1Set (aVal A i') (cVal A j') G)
    (hbox : tripleBox G (aVal A i) (cVal A j) g1 = tripleBox G (aVal A i') (cVal A j') g1') :
    False := by
  set a := aVal A i; set c := cVal A j
  set a' := aVal A i'; set c' := cVal A j'
  set M := a * c * (a + c)
  have hi : i < gridM A := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hj : j < gridM A := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hi' : i' < gridM A := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1
  have hj' : j' < gridM A := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2
  have ha := aVal_bounds hA hi; have hc := cVal_bounds hA hj
  have ha' := aVal_bounds hA hi'; have hc' := cVal_bounds hA hj'
  have hid := triple_identities hA hG ha.1 ha.2 hc.1 hc.2 hg1
  have hid' := triple_identities hA hG ha'.1 ha'.2 hc'.1 hc'.2 hg1'
  have hg1b := Finset.mem_Ico.mp (Finset.mem_filter.mp hg1).1
  have hg1b' := Finset.mem_Ico.mp (Finset.mem_filter.mp hg1').1
  -- Show g1 * c' ≠ g1' * c
  have hcop1 : Nat.Coprime g1 c := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd g1 c ∣ a * g1 := dvd_mul_of_dvd_right (Nat.gcd_dvd_left g1 c) a
    have hd2 : Nat.gcd g1 c ∣ a * g1 + 1 := by
      rw [← hid.1]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right g1 c) _
    have hd3 : Nat.gcd g1 c ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
    exact Nat.dvd_one.mp hd3
  have hcop2 : Nat.Coprime g1' c' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd g1' c' ∣ a' * g1' := dvd_mul_of_dvd_right (Nat.gcd_dvd_left g1' c') a'
    have hd2 : Nat.gcd g1' c' ∣ a' * g1' + 1 := by
      rw [← hid'.1]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right g1' c') _
    have hd3 : Nat.gcd g1' c' ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
    exact Nat.dvd_one.mp hd3
  have hfrac_ne : g1 * c' ≠ g1' * c := by
    intro heq
    have hcc' : c ∣ c' := hcop1.symm.dvd_of_dvd_mul_left ⟨g1', by rw [mul_comm c g1', ← heq, mul_comm]⟩
    have hc'c : c' ∣ c := hcop2.symm.dvd_of_dvd_mul_left ⟨g1, by rw [mul_comm c' g1, heq, mul_comm]⟩
    have hceq : c = c' := Nat.dvd_antisymm hcc' hc'c
    have hj_eq : j = j' := cVal_injective A hceq
    have ha_eq_prod : a * (a + c) = a' * (a' + c) := by
      have h1 : a * c * (a + c) = a' * c * (a' + c) := by
        change a * c * (a + c) = a' * c' * (a' + c') at hMeq
        rw [← hceq] at hMeq
        exact hMeq
      have h2 : c * (a * (a + c)) = c * (a' * (a' + c)) := by linarith only [h1]
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    have ha_eq : a = a' := by
      rcases lt_trichotomy a a' with hlt | heq | hgt
      · have : a * (a + c) < a' * (a' + c) :=
          Nat.mul_lt_mul_of_lt_of_le' hlt (by omega) (by omega)
        omega
      · exact heq
      · have : a' * (a' + c) < a * (a + c) :=
          Nat.mul_lt_mul_of_lt_of_le' hgt (by omega) (by omega)
        omega
    have hi_eq : i = i' := aVal_injective A ha_eq
    exact hne (Prod.ext hi_eq hj_eq)
  -- Real bounds
  have hAG_le : A ≤ G := le_trans (Nat.le_self_pow (by decide : 12 ≠ 0) A) hG
  set t : ℝ := (g1 : ℝ) / (c : ℝ)
  set t' : ℝ := (g1' : ℝ) / (c' : ℝ)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hc'_pos : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast (show 0 < c' by omega)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (show 0 < G by omega)
  have ht_gap : (1 : ℝ) / (4 * (A : ℝ) ^ 2) ≤ |t - t'| := by
    have hnum_ne : ((g1 : ℤ) * (c' : ℤ) - (g1' : ℤ) * (c : ℤ)) ≠ 0 := by
      intro h0
      have : (g1 : ℤ) * (c' : ℤ) = (g1' : ℤ) * (c : ℤ) := sub_eq_zero.mp h0
      exact hfrac_ne (by exact_mod_cast this)
    have hnum_ge1 : (1 : ℝ) ≤ |((g1 : ℝ) * (c' : ℝ) - (g1' : ℝ) * (c : ℝ))| := by
      have : (1 : ℤ) ≤ |(g1 : ℤ) * (c' : ℤ) - (g1' : ℤ) * (c : ℤ)| :=
        Int.one_le_abs hnum_ne
      exact_mod_cast this
    have hsub : t - t' = ((g1 : ℝ) * (c' : ℝ) - (g1' : ℝ) * (c : ℝ)) / ((c : ℝ) * (c' : ℝ)) := by
      simp only [t, t']; field_simp
    rw [hsub, abs_div, abs_of_pos (mul_pos hc_pos hc'_pos)]
    have hcc' : (c : ℝ) * (c' : ℝ) ≤ 4 * (A : ℝ) ^ 2 := by
      have h1 : (c : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast le_of_lt hc.2
      have h2 : (c' : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast le_of_lt hc'.2
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (mul_pos hc_pos hc'_pos)]
    nlinarith
  have hx_eq : (tripleX a c g1 : ℝ) = (M : ℝ) * t ^ 2 + (a : ℝ) * t := by
    have hnat : ((c * tripleX a c g1 : ℕ) : ℝ) = ((a * (a + c) * g1 ^ 2 + a * g1 : ℕ) : ℝ) := by
      exact_mod_cast hid.2.2.2.2.2.2.1
    push_cast at hnat
    have hM : (M : ℝ) = (a : ℝ) * (c : ℝ) * ((a : ℝ) + (c : ℝ)) := by simp [M]
    simp only [t]
    rw [hM]
    field_simp
    linarith only [hnat]
  have hx'_eq : (tripleX a' c' g1' : ℝ) = (M : ℝ) * t' ^ 2 + (a' : ℝ) * t' := by
    have hnat : ((c' * tripleX a' c' g1' : ℕ) : ℝ) = ((a' * (a' + c') * g1' ^ 2 + a' * g1' : ℕ) : ℝ) := by
      exact_mod_cast hid'.2.2.2.2.2.2.1
    push_cast at hnat
    have hM : (M : ℝ) = (a' : ℝ) * (c' : ℝ) * ((a' : ℝ) + (c' : ℝ)) := by
      have : (M : ℝ) = ((a' * c' * (a' + c') : ℕ) : ℝ) := by exact_mod_cast hMeq
      rw [this]; push_cast; ring
    simp only [t']
    rw [hM]
    field_simp
    linarith only [hnat]
  have hX_diff : |(tripleX a c g1 : ℝ) - (tripleX a' c' g1' : ℝ)| ≤ 65 * (G : ℝ) := by
    have hW : 0 < 65 * G := by omega
    have h1 := Nat.div_add_mod (tripleX a c g1) (65 * G)
    have h2 := Nat.div_add_mod (tripleX a' c' g1') (65 * G)
    have h3 := Nat.mod_lt (tripleX a c g1) hW
    have h4 := Nat.mod_lt (tripleX a' c' g1') hW
    unfold tripleBox at hbox
    rw [hbox] at h1
    have hle1 : tripleX a c g1 ≤ tripleX a' c' g1' + 65 * G := by omega
    have hle2 : tripleX a' c' g1' ≤ tripleX a c g1 + 65 * G := by omega
    have hr1 : (tripleX a c g1 : ℝ) ≤ (tripleX a' c' g1' : ℝ) + 65 * (G : ℝ) := by exact_mod_cast hle1
    have hr2 : (tripleX a' c' g1' : ℝ) ≤ (tripleX a c g1 : ℝ) + 65 * (G : ℝ) := by exact_mod_cast hle2
    exact abs_le.mpr ⟨by linarith only [hr2], by linarith only [hr1]⟩
  have ht_bounds : (G : ℝ) / (2 * (A : ℝ)) ≤ t ∧ t ≤ 2 * (G : ℝ) / (A : ℝ) := by
    have hg1_lo : (G : ℝ) ≤ (g1 : ℝ) := by exact_mod_cast hg1b.1
    have hg1_hi : (g1 : ℝ) ≤ 2 * (G : ℝ) := by exact_mod_cast le_of_lt hg1b.2
    have hc_lo : (A : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc.1
    have hc_hi : (c : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast le_of_lt hc.2
    constructor
    · rw [div_le_div_iff₀ (by positivity) hc_pos]; nlinarith only [hg1_lo, hc_hi, hA_pos, hG_pos]
    · rw [div_le_div_iff₀ hc_pos hA_pos]; nlinarith only [hg1_hi, hc_lo, hA_pos, hG_pos]
  have ht'_bounds : (G : ℝ) / (2 * (A : ℝ)) ≤ t' ∧ t' ≤ 2 * (G : ℝ) / (A : ℝ) := by
    have hg1_lo : (G : ℝ) ≤ (g1' : ℝ) := by exact_mod_cast hg1b'.1
    have hg1_hi : (g1' : ℝ) ≤ 2 * (G : ℝ) := by exact_mod_cast le_of_lt hg1b'.2
    have hc_lo : (A : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'.1
    have hc_hi : (c' : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast le_of_lt hc'.2
    constructor
    · rw [div_le_div_iff₀ (by positivity) hc'_pos]; nlinarith only [hg1_lo, hc_hi, hA_pos, hG_pos]
    · rw [div_le_div_iff₀ hc'_pos hA_pos]; nlinarith only [hg1_hi, hc_lo, hA_pos, hG_pos]
  have hM_lo : 900 * (A : ℝ) ^ 3 ≤ (M : ℝ) := by
    have hMnat : 900 * A ^ 3 ≤ M := by
      have h1 : (30 * A) * A ≤ a * c := Nat.mul_le_mul ha.1 hc.1
      have h2 : 30 * A ≤ a + c := by omega
      calc 900 * A ^ 3 = (30 * A * A) * (30 * A) := by ring
        _ ≤ a * c * (a + c) := Nat.mul_le_mul h1 h2
    exact_mod_cast hMnat
  have ht_nonneg : 0 ≤ t := by positivity
  have ht'_nonneg : 0 ≤ t' := by positivity
  have h_at_diff : |(a : ℝ) * t - (a' : ℝ) * t'| ≤ 2 * (G : ℝ) + 31 * (A : ℝ) * |t - t'| := by
    have hsplit : (a : ℝ) * t - (a' : ℝ) * t' = ((a : ℝ) - (a' : ℝ)) * t + (a' : ℝ) * (t - t') := by ring
    rw [hsplit]
    have htri := abs_add_le (((a : ℝ) - (a' : ℝ)) * t) ((a' : ℝ) * (t - t'))
    rw [abs_mul, abs_mul, abs_of_nonneg ht_nonneg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a' : ℝ))] at htri
    have ha_diff : |(a : ℝ) - (a' : ℝ)| ≤ (A : ℝ) := by
      have h1 : (30 : ℝ) * (A : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
      have h2 : (a : ℝ) ≤ 31 * (A : ℝ) := by exact_mod_cast le_of_lt ha.2
      have h3 : (30 : ℝ) * (A : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'.1
      have h4 : (a' : ℝ) ≤ 31 * (A : ℝ) := by exact_mod_cast le_of_lt ha'.2
      exact abs_le.mpr ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
    have ha'_le : (a' : ℝ) ≤ 31 * (A : ℝ) := by exact_mod_cast le_of_lt ha'.2
    have h1 : |(a : ℝ) - (a' : ℝ)| * t ≤ (A : ℝ) * (2 * (G : ℝ) / (A : ℝ)) :=
      mul_le_mul ha_diff ht_bounds.2 ht_nonneg (by positivity)
    have h2 : (A : ℝ) * (2 * (G : ℝ) / (A : ℝ)) = 2 * (G : ℝ) := by field_simp
    have h3 : (a' : ℝ) * |t - t'| ≤ 31 * (A : ℝ) * |t - t'| :=
      mul_le_mul_of_nonneg_right ha'_le (abs_nonneg _)
    linarith only [htri, h1, h2, h3]
  have hM_diff : (M : ℝ) * (t + t') * |t - t'| ≤ 67 * (G : ℝ) + 31 * (A : ℝ) * |t - t'| := by
    have heq : (M : ℝ) * (t ^ 2 - t' ^ 2) =
        ((tripleX a c g1 : ℝ) - (tripleX a' c' g1' : ℝ)) - ((a : ℝ) * t - (a' : ℝ) * t') := by
      rw [hx_eq, hx'_eq]; ring
    have h1 : |(M : ℝ) * (t ^ 2 - t' ^ 2)| ≤
        |(tripleX a c g1 : ℝ) - (tripleX a' c' g1' : ℝ)| + |(a : ℝ) * t - (a' : ℝ) * t'| := by
      rw [heq]; exact abs_sub _ _
    have h2 : |(M : ℝ) * (t ^ 2 - t' ^ 2)| = (M : ℝ) * (t + t') * |t - t'| := by
      have : (M : ℝ) * (t ^ 2 - t' ^ 2) = (M : ℝ) * (t + t') * (t - t') := by ring
      rw [this, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) * (t + t'))]
    linarith only [h1, h2, hX_diff, h_at_diff]
  have hMsum_lo : 900 * (A : ℝ) ^ 2 * (G : ℝ) ≤ (M : ℝ) * (t + t') := by
    have hsum : (G : ℝ) / (A : ℝ) ≤ t + t' := by
      have hhalf : (G : ℝ) / (2 * (A : ℝ)) + (G : ℝ) / (2 * (A : ℝ)) = (G : ℝ) / (A : ℝ) := by ring
      linarith only [ht_bounds.1, ht'_bounds.1, hhalf]
    have h1 := mul_le_mul hM_lo hsum (by positivity) (by positivity)
    have h2 : 900 * (A : ℝ) ^ 3 * ((G : ℝ) / (A : ℝ)) = 900 * (A : ℝ) ^ 2 * (G : ℝ) := by field_simp
    linarith only [h1, h2]
  have hGA : (A : ℝ) ≤ (G : ℝ) := by exact_mod_cast hAG_le
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have hsmall : 31 * (A : ℝ) ≤ 450 * (A : ℝ) ^ 2 * (G : ℝ) := by
    nlinarith only [hGA, hA1]
  have hbound : 450 * (A : ℝ) ^ 2 * (G : ℝ) * |t - t'| ≤ 67 * (G : ℝ) := by
    nlinarith only [hM_diff, hMsum_lo, hsmall, abs_nonneg (t - t')]
  have hcontra : 450 * (A : ℝ) ^ 2 * (G : ℝ) * (1 / (4 * (A : ℝ) ^ 2)) ≤ 67 * (G : ℝ) := by
    have h1 : 450 * (A : ℝ) ^ 2 * (G : ℝ) * (1 / (4 * (A : ℝ) ^ 2)) ≤
        450 * (A : ℝ) ^ 2 * (G : ℝ) * |t - t'| :=
      mul_le_mul_of_nonneg_left ht_gap (by positivity)
    linarith only [h1, hbound]
  have hsimp : 450 * (A : ℝ) ^ 2 * (G : ℝ) * (1 / (4 * (A : ℝ) ^ 2)) = (450 / 4 : ℝ) * (G : ℝ) := by
    field_simp
  rw [hsimp] at hcontra
  linarith only [hcontra, hG_pos]

private lemma sqfree_mul_sq_ne {M M' : ℕ} (hM : Squarefree M) (hM' : Squarefree M')
    (hne : M ≠ M') (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (M' : ℤ) * p ^ 2 ≠ (M : ℤ) * (q : ℤ) ^ 2 := by
  intro heq
  have hnat : M' * p.natAbs ^ 2 = M * q ^ 2 := by
    have h1 : ((M' * p.natAbs ^ 2 : ℕ) : ℤ) = ((M * q ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
      exact heq
    exact_mod_cast h1
  set g := Nat.gcd p.natAbs q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs hq
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left p.natAbs q
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right p.natAbs q
  have hcop : Nat.Coprime u v := by
    have hg := Nat.gcd_mul_left g u v
    rw [← hu, ← hv] at hg
    have : g * 1 = g * Nat.gcd u v := by simpa [g] using hg
    exact Nat.eq_of_mul_eq_mul_left hg_pos this.symm
  have huv : M' * u ^ 2 = M * v ^ 2 := by
    have h1 : g ^ 2 * (M' * u ^ 2) = g ^ 2 * (M * v ^ 2) := by
      calc g ^ 2 * (M' * u ^ 2) = M' * (g * u) ^ 2 := by ring
        _ = M' * p.natAbs ^ 2 := by rw [← hu]
        _ = M * q ^ 2 := hnat
        _ = M * (g * v) ^ 2 := by rw [hv]
        _ = g ^ 2 * (M * v ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) h1
  have hcop_sq : Nat.Coprime (u ^ 2) (v ^ 2) := hcop.pow 2 2
  have hu_dvd : u * u ∣ M := by
    have : u ^ 2 ∣ M * v ^ 2 := ⟨M', by rw [← huv]; ring⟩
    simpa [sq] using hcop_sq.dvd_of_dvd_mul_right this
  have hv_dvd : v * v ∣ M' := by
    have : v ^ 2 ∣ M' * u ^ 2 := ⟨M, by rw [huv]; ring⟩
    simpa [sq] using hcop_sq.symm.dvd_of_dvd_mul_right this
  have hu1 : u = 1 := Nat.isUnit_iff.mp (hM u hu_dvd)
  have hv1 : v = 1 := Nat.isUnit_iff.mp (hM' v hv_dvd)
  rw [hu1, hv1] at huv
  exact hne (by simpa using huv.symm)

private lemma dirichlet_approx (θ : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime p.natAbs q ∧
      |θ - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (Q : ℝ)) := by
  set f : ℕ → ℕ := fun j => Nat.floor (Int.fract ((j : ℝ) * θ) * (Q : ℝ))
  have hmaps : Set.MapsTo f (Finset.range (Q + 1) : Set ℕ) (Finset.range Q : Set ℕ) := by
    intro j _
    simp only [Finset.coe_range, Set.mem_Iio, f]
    have hlt : Int.fract ((j : ℝ) * θ) * (Q : ℝ) < (Q : ℝ) := by
      have h1 : Int.fract ((j : ℝ) * θ) < 1 := Int.fract_lt_one _
      have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      nlinarith
    exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (by positivity))).mpr hlt
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨j1, hj1, j2, hj2, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hj1_lt : j1 < Q + 1 := Finset.mem_range.mp hj1
  have hj2_lt : j2 < Q + 1 := Finset.mem_range.mp hj2
  have hpair : ∀ a b, a < b → b ≤ Q → f a = f b →
      ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime p.natAbs q ∧
        |θ - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (Q : ℝ)) := by
    intro a b hab hbQ hfab
    set q0 : ℕ := b - a
    set p0 : ℤ := ⌊(b : ℝ) * θ⌋ - ⌊(a : ℝ) * θ⌋
    have hq0_pos : 1 ≤ q0 := by omega
    have hq0_le : q0 ≤ Q := by omega
    have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hfa_lo : (f a : ℝ) ≤ Int.fract ((a : ℝ) * θ) * (Q : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (by positivity))
    have hfa_hi : Int.fract ((a : ℝ) * θ) * (Q : ℝ) < (f a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfb_lo : (f b : ℝ) ≤ Int.fract ((b : ℝ) * θ) * (Q : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (by positivity))
    have hfb_hi : Int.fract ((b : ℝ) * θ) * (Q : ℝ) < (f b : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfab] at hfa_lo hfa_hi
    have hdiff : |(q0 : ℝ) * θ - (p0 : ℝ)| < 1 / (Q : ℝ) := by
      have heq : (q0 : ℝ) * θ - (p0 : ℝ) = Int.fract ((b : ℝ) * θ) - Int.fract ((a : ℝ) * θ) := by
        have hq0r : (q0 : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hab)
        have hp0r : (p0 : ℝ) = (⌊(b : ℝ) * θ⌋ : ℝ) - (⌊(a : ℝ) * θ⌋ : ℝ) := by
          simp [p0]
        rw [hq0r, hp0r, Int.fract, Int.fract]
        ring
      rw [heq, abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_left₀ hQr]
        have : (-(1 / (Q : ℝ)) + Int.fract ((a : ℝ) * θ)) * (Q : ℝ) =
            Int.fract ((a : ℝ) * θ) * (Q : ℝ) - 1 := by field_simp; ring
        linarith
      · rw [sub_lt_iff_lt_add, ← mul_lt_mul_iff_left₀ hQr]
        have : (1 / (Q : ℝ) + Int.fract ((a : ℝ) * θ)) * (Q : ℝ) =
            1 + Int.fract ((a : ℝ) * θ) * (Q : ℝ) := by field_simp
        linarith
    set g := Nat.gcd p0.natAbs q0
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p0.natAbs (by omega)
    set q := q0 / g
    set p : ℤ := p0 / (g : ℤ)
    have hqg : g * q = q0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p0.natAbs q0)
    have hpg_abs : g * p.natAbs = p0.natAbs := by
      have hdvd_nat : g ∣ p0.natAbs := Nat.gcd_dvd_left p0.natAbs q0
      have hdvd_int : (g : ℤ) ∣ p0 := Int.ofNat_dvd_left.mpr hdvd_nat
      have hmul : (g : ℤ) * p = p0 := Int.mul_ediv_cancel' hdvd_int
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    have hpg : (g : ℤ) * p = p0 := by
      have hdvd_int : (g : ℤ) ∣ p0 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left p0.natAbs q0)
      exact Int.mul_ediv_cancel' hdvd_int
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun hpos => h0 hpos)
      rw [hq0, mul_zero] at hqg
      omega
    have hq_le : q ≤ Q := le_trans (Nat.div_le_self q0 g) hq0_le
    have hcop : Nat.Coprime p.natAbs q := by
      have hg := Nat.gcd_mul_left g p.natAbs q
      rw [hpg_abs, hqg] at hg
      have : g * 1 = g * Nat.gcd p.natAbs q := by simpa [g] using hg
      exact Nat.eq_of_mul_eq_mul_left hg_pos this.symm
    refine ⟨p, q, hq_pos, hq_le, hcop, ?_⟩
    have hfrac : (p : ℝ) / (q : ℝ) = (p0 : ℝ) / (q0 : ℝ) := by
      have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hq0r : (q0 : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hqg.symm
      have hp0r : (p0 : ℝ) = (g : ℝ) * (p : ℝ) := by exact_mod_cast hpg.symm
      rw [hq0r, hp0r, mul_div_mul_left _ _ hgr]
    rw [hfrac]
    have hq0_rpos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast (show 0 < q0 by omega)
    have hq_rle : (q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast Nat.div_le_self q0 g
    have h1 : |θ - (p0 : ℝ) / (q0 : ℝ)| = |(q0 : ℝ) * θ - (p0 : ℝ)| / (q0 : ℝ) := by
      calc |θ - (p0 : ℝ) / (q0 : ℝ)|
          = |((q0 : ℝ) * θ - (p0 : ℝ)) / (q0 : ℝ)| := by
            congr 1; field_simp [hq0_rpos.ne']
        _ = |(q0 : ℝ) * θ - (p0 : ℝ)| / (q0 : ℝ) := by
            rw [abs_div, abs_of_pos hq0_rpos]
    rw [h1]
    have h2 : |(q0 : ℝ) * θ - (p0 : ℝ)| / (q0 : ℝ) < (1 / (Q : ℝ)) / (q0 : ℝ) :=
      div_lt_div_of_pos_right hdiff hq0_rpos
    have h3 : (1 / (Q : ℝ)) / (q0 : ℝ) ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
      rw [div_div, mul_comm (Q : ℝ) (q0 : ℝ)]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hq_rle (by positivity))
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpair j1 j2 hlt (by omega) hfeq
  · exact hpair j2 j1 hgt (by omega) hfeq.symm

open scoped Classical in
private lemma irrational_approx_count {A K M M' : ℕ} {θ γ : ℝ}
    (hA : 2 ^ 35 ≤ A) (hK : A ^ 8 ≤ K)
    (hM : Squarefree M) (hM' : Squarefree M') (hne : M ≠ M') (hM'_le : M' ≤ 2100 * A ^ 3)
    (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ ≤ 2) (hθ_sq : θ ^ 2 = (M : ℝ) / (M' : ℝ)) :
    (((Finset.range K).filter (fun k : ℕ =>
      ∃ k' : ℤ, |(k' : ℝ) - (θ * (k : ℝ) + γ)| < 1 / (2 * (A : ℝ) ^ 2))).card : ℝ) ≤
      8 * (K : ℝ) / (A : ℝ) ^ 2 := by
  classical
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hQ_pos : 0 < A ^ 8 := pow_pos (by omega) 8
  obtain ⟨p, q, hq1, hqQ, hcop, happrox⟩ := dirichlet_approx θ hQ_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hp_nonneg : 0 ≤ p := by
    have hlt : (1 : ℝ) / ((q : ℝ) * ((A ^ 8 : ℕ) : ℝ)) < 1 / 2 := by
      have h1 : (2 : ℝ) < (q : ℝ) * ((A ^ 8 : ℕ) : ℝ) := by
        have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hA8 : (4 : ℝ) ≤ ((A ^ 8 : ℕ) : ℝ) := by
          have : 4 ≤ A ^ 8 := le_trans (by decide : 4 ≤ 2 ^ 35) (le_trans hA (Nat.le_self_pow (by decide) A))
          exact_mod_cast this
        nlinarith
      exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hpq_pos : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by
      have := (abs_lt.mp happrox).2
      linarith
    have hpr : (0 : ℝ) < (p : ℝ) := (div_pos_iff_of_pos_right hq_pos).mp hpq_pos
    exact_mod_cast le_of_lt hpr
  have hpq_lt3 : (p : ℝ) / (q : ℝ) < 3 := by
    have h1 := (abs_lt.mp happrox).1
    have h2 : (1 : ℝ) / ((q : ℝ) * ((A ^ 8 : ℕ) : ℝ)) ≤ 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) * ((A ^ 8 : ℕ) : ℝ) := by
        have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hA8 : (1 : ℝ) ≤ ((A ^ 8 : ℕ) : ℝ) := by exact_mod_cast hQ_pos
        nlinarith
      exact div_le_one_of_le₀ this (by linarith)
    linarith
  -- Liouville lower bound on q
  have hM'_pos : 0 < M' := by
    by_contra h0
    have hM'0 : M' = 0 := by omega
    rw [hM'0] at hθ_sq
    simp at hθ_sq
    nlinarith
  have hq_ge : 2 * A ^ 2 ≤ q := by
    have hne_int := sqfree_mul_sq_ne hM hM' hne p (by omega : 0 < q)
    have hge1 : (1 : ℝ) ≤ |((M' : ℝ) * (p : ℝ) ^ 2 - (M : ℝ) * (q : ℝ) ^ 2)| := by
      have : (1 : ℤ) ≤ |(M' : ℤ) * p ^ 2 - (M : ℤ) * (q : ℤ) ^ 2| :=
        Int.one_le_abs (sub_ne_zero.mpr hne_int)
      exact_mod_cast this
    have hfact : (M' : ℝ) * (p : ℝ) ^ 2 - (M : ℝ) * (q : ℝ) ^ 2 =
        (M' : ℝ) * (q : ℝ) ^ 2 * ((p : ℝ) / (q : ℝ) - θ) * ((p : ℝ) / (q : ℝ) + θ) := by
      have hM'r : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'_pos.ne'
      have hMr : (M : ℝ) = (M' : ℝ) * θ ^ 2 := by
        rw [hθ_sq]; field_simp
      rw [hMr]; field_simp; ring
    have hfact_abs : |(M' : ℝ) * (p : ℝ) ^ 2 - (M : ℝ) * (q : ℝ) ^ 2| =
        (M' : ℝ) * (q : ℝ) ^ 2 * |θ - (p : ℝ) / (q : ℝ)| * ((p : ℝ) / (q : ℝ) + θ) := by
      have hpq_sum_nn : 0 ≤ (p : ℝ) / (q : ℝ) + θ :=
        add_nonneg (div_nonneg (by exact_mod_cast hp_nonneg) (le_of_lt hq_pos)) (by linarith only [hθ_lo])
      rw [hfact, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M' : ℝ) * (q : ℝ) ^ 2),
          abs_sub_comm ((p : ℝ) / (q : ℝ)) θ,
          abs_of_nonneg hpq_sum_nn]
    rw [hfact_abs] at hge1
    have hprod_lt : (M' : ℝ) * (q : ℝ) ^ 2 * |θ - (p : ℝ) / (q : ℝ)| * ((p : ℝ) / (q : ℝ) + θ) <
        (M' : ℝ) * (q : ℝ) ^ 2 * (1 / ((q : ℝ) * (A : ℝ) ^ 8)) * 5 := by
      have h1 : |θ - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (A : ℝ) ^ 8) := by
        simpa [Nat.cast_pow] using happrox
      have h2 : (p : ℝ) / (q : ℝ) + θ < 5 := by linarith
      have h3 : (M' : ℝ) * (q : ℝ) ^ 2 * |θ - (p : ℝ) / (q : ℝ)| <
          (M' : ℝ) * (q : ℝ) ^ 2 * (1 / ((q : ℝ) * (A : ℝ) ^ 8)) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      exact mul_lt_mul'' h3 h2 (by positivity) (by linarith [div_nonneg (by exact_mod_cast hp_nonneg : (0 : ℝ) ≤ (p : ℝ)) (le_of_lt hq_pos)])
    have hM'_r : (M' : ℝ) ≤ 2100 * (A : ℝ) ^ 3 := by exact_mod_cast hM'_le
    have hsimp : (M' : ℝ) * (q : ℝ) ^ 2 * (1 / ((q : ℝ) * (A : ℝ) ^ 8)) * 5 =
        5 * (M' : ℝ) * (q : ℝ) / (A : ℝ) ^ 8 := by field_simp
    rw [hsimp] at hprod_lt
    have h5 : (A : ℝ) ^ 8 < 5 * (M' : ℝ) * (q : ℝ) := by
      have : (1 : ℝ) < 5 * (M' : ℝ) * (q : ℝ) / (A : ℝ) ^ 8 := lt_of_le_of_lt hge1 hprod_lt
      exact (lt_div_iff₀ (by positivity)).mp this |> fun h => by linarith
    have h6 : (A : ℝ) ^ 8 < 10500 * (A : ℝ) ^ 3 * (q : ℝ) := by nlinarith
    have h7 : (A : ℝ) ^ 5 < 10500 * (q : ℝ) := by
      have : (A : ℝ) ^ 3 * (A : ℝ) ^ 5 < (A : ℝ) ^ 3 * (10500 * (q : ℝ)) := by
        calc (A : ℝ) ^ 3 * (A : ℝ) ^ 5 = (A : ℝ) ^ 8 := by ring
          _ < 10500 * (A : ℝ) ^ 3 * (q : ℝ) := h6
          _ = (A : ℝ) ^ 3 * (10500 * (q : ℝ)) := by ring
      exact lt_of_mul_lt_mul_left this (by positivity)
    have h8 : 21000 * (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 5 := by
      have hA3 : (21000 : ℝ) ≤ (A : ℝ) ^ 3 := by
        have : 21000 ≤ A ^ 3 := le_trans (by decide : 21000 ≤ 2 ^ 35)
          (le_trans hA (Nat.le_self_pow (by decide) A))
        exact_mod_cast this
      nlinarith [sq_nonneg (A : ℝ)]
    have hqr : 2 * (A : ℝ) ^ 2 ≤ (q : ℝ) := by linarith
    exact_mod_cast hqr
  -- Block count
  set S : Finset ℕ := (Finset.range K).filter (fun k : ℕ =>
    ∃ k' : ℤ, |(k' : ℝ) - (θ * (k : ℝ) + γ)| < 1 / (2 * (A : ℝ) ^ 2))
  set B := K / q + 1
  set blk : ℕ → Finset ℕ := fun b =>
    (Finset.range q).filter (fun j =>
      ∃ k' : ℤ, |(k' : ℝ) - (θ * ((b * q + j : ℕ) : ℝ) + γ)| < 1 / (2 * (A : ℝ) ^ 2))
  have hS_le : S.card ≤ ∑ b ∈ Finset.range B, (blk b).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun k : ℕ => (⟨k / q, k % q⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
    · intro k hk
      have hk' := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
      have hkK : k < K := Finset.mem_range.mp hk'.1
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hkK))),
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k (by omega)), ?_⟩⟩)
      have hdivmod : k / q * q + k % q = k := by rw [mul_comm]; exact Nat.div_add_mod k q
      rw [hdivmod]
      exact hk'.2
    · intro k1 _ k2 _ heq
      have h1 : k1 / q = k2 / q := congrArg Sigma.fst heq
      have h2 : k1 % q = k2 % q := congrArg Sigma.snd heq
      have hm1 := Nat.div_add_mod k1 q
      have hm2 := Nat.div_add_mod k2 q
      rw [h1, h2] at hm1
      omega
  -- Bound each block blk b
  set R : ℕ := Nat.floor ((q : ℝ) / (A : ℝ) ^ 2) + 1
  have hblk_le : ∀ b ∈ Finset.range B, ((blk b).card : ℝ) ≤ 4 * (q : ℝ) / (A : ℝ) ^ 2 := by
    intro b _
    set αb : ℝ := θ * ((b * q : ℕ) : ℝ) + γ
    set mb : ℤ := ⌊(q : ℝ) * αb⌋
    set φ : ℕ → ℤ := fun j => (p * (j : ℤ)) % (q : ℤ)
    have hinj : Set.InjOn φ (blk b : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      have hj1q : j1 < q := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
      have hj2q : j2 < q := Finset.mem_range.mp (Finset.mem_filter.mp hj2).1
      have hdvd_int : (q : ℤ) ∣ p * ((j1 : ℤ) - (j2 : ℤ)) := by
        dsimp only [φ] at heq
        have h1 : (p * (j1 : ℤ) - p * (j2 : ℤ)) % (q : ℤ) = 0 := by
          rw [Int.sub_emod, heq, sub_self, Int.zero_emod]
        have h2 : (q : ℤ) ∣ p * (j1 : ℤ) - p * (j2 : ℤ) := Int.dvd_of_emod_eq_zero h1
        convert h2 using 1; ring
      have hdvd_nat : q ∣ p.natAbs * ((j1 : ℤ) - (j2 : ℤ)).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd_int
        simpa [Int.natAbs_mul] using this
      have hdvd_diff : q ∣ ((j1 : ℤ) - (j2 : ℤ)).natAbs := hcop.symm.dvd_of_dvd_mul_left hdvd_nat
      have hlt : ((j1 : ℤ) - (j2 : ℤ)).natAbs < q := by omega
      obtain ⟨m, hm⟩ := hdvd_diff
      cases m with
      | zero => omega
      | succ m =>
        have : q ≤ q * (m + 1) := Nat.le_mul_of_pos_right q (Nat.succ_pos m)
        omega
    set Img : Finset ℤ := (Finset.Icc (mb - (R : ℤ)) (mb + (R : ℤ))).image (fun r => (-r) % (q : ℤ))
    have hmaps : Set.MapsTo φ (blk b : Set ℕ) (Img : Set ℤ) := by
      intro j hj
      have hjf := Finset.mem_filter.mp hj
      have hjq : j < q := Finset.mem_range.mp hjf.1
      obtain ⟨k', hk'⟩ := hjf.2
      have hpert : |(j : ℝ) * (θ - (p : ℝ) / (q : ℝ))| ≤ 1 / (2 * (A : ℝ) ^ 2) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ))]
        have h1 : (j : ℝ) * |θ - (p : ℝ) / (q : ℝ)| ≤ (q : ℝ) * (1 / ((q : ℝ) * (A : ℝ) ^ 8)) := by
          have hjr : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hjq
          have ha' : |θ - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (A : ℝ) ^ 8) := by
            simpa [Nat.cast_pow] using le_of_lt happrox
          exact mul_le_mul hjr ha' (abs_nonneg _) (by positivity)
        have h2 : (q : ℝ) * (1 / ((q : ℝ) * (A : ℝ) ^ 8)) = 1 / (A : ℝ) ^ 8 := by field_simp
        have h3 : (1 : ℝ) / (A : ℝ) ^ 8 ≤ 1 / (2 * (A : ℝ) ^ 2) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hA6 : (2 : ℝ) ≤ (A : ℝ) ^ 6 := by
            have : 2 ≤ A ^ 6 := le_trans (by decide : 2 ≤ 2 ^ 35)
              (le_trans hA (Nat.le_self_pow (by decide) A))
            exact_mod_cast this
          have hA8 : (A : ℝ) ^ 8 = (A : ℝ) ^ 6 * (A : ℝ) ^ 2 := by ring
          rw [hA8]
          nlinarith only [hA6, sq_nonneg (A : ℝ)]
        linarith
      have hnear : |(k' : ℝ) - αb - (j : ℝ) * ((p : ℝ) / (q : ℝ))| < 1 / (A : ℝ) ^ 2 := by
        have hsplit : (k' : ℝ) - αb - (j : ℝ) * ((p : ℝ) / (q : ℝ)) =
            ((k' : ℝ) - (θ * ((b * q + j : ℕ) : ℝ) + γ)) + (j : ℝ) * (θ - (p : ℝ) / (q : ℝ)) := by
          simp only [αb, Nat.cast_add]; ring
        rw [hsplit]
        have htri := abs_add_le ((k' : ℝ) - (θ * ((b * q + j : ℕ) : ℝ) + γ)) ((j : ℝ) * (θ - (p : ℝ) / (q : ℝ)))
        have hhalf : 1 / (2 * (A : ℝ) ^ 2) + 1 / (2 * (A : ℝ) ^ 2) = 1 / (A : ℝ) ^ 2 := by ring
        linarith only [htri, hk', hpert, hhalf]
      set r : ℤ := (q : ℤ) * k' - p * (j : ℤ)
      have hr_near : |(r : ℝ) - (q : ℝ) * αb| < (q : ℝ) / (A : ℝ) ^ 2 := by
        have hmul : (r : ℝ) - (q : ℝ) * αb =
            (q : ℝ) * ((k' : ℝ) - αb - (j : ℝ) * ((p : ℝ) / (q : ℝ))) := by
          simp only [r]; push_cast; field_simp; ring
        rw [hmul, abs_mul, abs_of_pos hq_pos]
        have hlt := mul_lt_mul_of_pos_left hnear hq_pos
        have hrhs : (q : ℝ) * (1 / (A : ℝ) ^ 2) = (q : ℝ) / (A : ℝ) ^ 2 := by ring
        linarith only [hlt, hrhs]
      have hmb_lo : (mb : ℝ) ≤ (q : ℝ) * αb := Int.floor_le _
      have hmb_hi : (q : ℝ) * αb < (mb : ℝ) + 1 := Int.lt_floor_add_one _
      have hR_gt : (q : ℝ) / (A : ℝ) ^ 2 < (R : ℝ) := by
        simp only [R, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have hr_lo : (mb : ℝ) - (R : ℝ) < (r : ℝ) := by
        have := (abs_lt.mp hr_near).1; linarith
      have hr_hi : (r : ℝ) < (mb : ℝ) + (R : ℝ) + 1 := by
        have := (abs_lt.mp hr_near).2; linarith
      have hr_mem : r ∈ Finset.Icc (mb - (R : ℤ)) (mb + (R : ℤ)) := by
        rw [Finset.mem_Icc]
        constructor
        · have : ((mb - (R : ℤ) : ℤ) : ℝ) < (r : ℝ) := by push_cast; exact hr_lo
          have : mb - (R : ℤ) < r := by exact_mod_cast this
          omega
        · have : (r : ℝ) < ((mb + (R : ℤ) + 1 : ℤ) : ℝ) := by push_cast; exact hr_hi
          have : r < mb + (R : ℤ) + 1 := by exact_mod_cast this
          omega
      have hmod_eq : (-r) % (q : ℤ) = φ j := by
        simp only [r, φ]
        have : -(↑q * k' - p * ↑j) = p * ↑j + (-k') * ↑q := by ring
        rw [this, Int.add_mul_emod_self_right]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hr_mem, hmod_eq⟩)
    have hcard_blk : (blk b).card ≤ 2 * R + 1 := by
      have h1 : (blk b).card ≤ Img.card := Finset.card_le_card_of_injOn φ hmaps hinj
      have h2 : Img.card ≤ (Finset.Icc (mb - (R : ℤ)) (mb + (R : ℤ))).card := Finset.card_image_le
      have h3 : (Finset.Icc (mb - (R : ℤ)) (mb + (R : ℤ))).card = 2 * R + 1 := by
        rw [Int.card_Icc]
        omega
      omega
    have hR_le : (R : ℝ) ≤ (q : ℝ) / (A : ℝ) ^ 2 + 1 := by
      simp only [R, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (div_nonneg (le_of_lt hq_pos) (sq_nonneg (A : ℝ)))]
    have hq_ge_r : 2 * (A : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hq_ge
    have h1_le : (2 : ℝ) ≤ (q : ℝ) / (A : ℝ) ^ 2 := (le_div_iff₀ (by positivity)).mpr hq_ge_r
    have hcr : ((blk b).card : ℝ) ≤ 2 * (R : ℝ) + 1 := by exact_mod_cast hcard_blk
    have hring : 4 * (q : ℝ) / (A : ℝ) ^ 2 = 4 * ((q : ℝ) / (A : ℝ) ^ 2) := by ring
    linarith only [hcr, hR_le, h1_le, hring]
  have hS_r : (S.card : ℝ) ≤ ∑ b ∈ Finset.range B, ((blk b).card : ℝ) := by exact_mod_cast hS_le
  have hsum_le : ∑ b ∈ Finset.range B, ((blk b).card : ℝ) ≤ (B : ℝ) * (4 * (q : ℝ) / (A : ℝ) ^ 2) := by
    calc ∑ b ∈ Finset.range B, ((blk b).card : ℝ)
        ≤ ∑ _b ∈ Finset.range B, (4 * (q : ℝ) / (A : ℝ) ^ 2) := Finset.sum_le_sum hblk_le
      _ = (B : ℝ) * (4 * (q : ℝ) / (A : ℝ) ^ 2) := by simp
  have hB_le : (B : ℝ) ≤ 2 * (K : ℝ) / (q : ℝ) := by
    have hdiv : ((K / q : ℕ) : ℝ) ≤ (K : ℝ) / (q : ℝ) := Nat.cast_div_le
    have hqK : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans hqQ hK
    have h1_le : (1 : ℝ) ≤ (K : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr hqK
    have hring : 2 * (K : ℝ) / (q : ℝ) = 2 * ((K : ℝ) / (q : ℝ)) := by ring
    simp only [B, Nat.cast_add, Nat.cast_one]
    linarith only [hdiv, h1_le, hring]
  have hmul : (B : ℝ) * (4 * (q : ℝ) / (A : ℝ) ^ 2) ≤ (2 * (K : ℝ) / (q : ℝ)) * (4 * (q : ℝ) / (A : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hB_le (by positivity)
  have hcancel : (2 * (K : ℝ) / (q : ℝ)) * (4 * (q : ℝ) / (A : ℝ) ^ 2) = 8 * (K : ℝ) / (A : ℝ) ^ 2 := by
    field_simp; ring
  linarith only [hS_r, hsum_le, hmul, hcancel]

private lemma case2b_collision_bound {A G i j i' j' : ℕ}
    (hA : 2 ^ 35 ≤ A) (hG : A ^ 12 ≤ G)
    (hp : (i, j) ∈ sqfreeGrid A) (hp' : (i', j') ∈ sqfreeGrid A)
    (hMne : aVal A i * cVal A j * (aVal A i + cVal A j) ≠
            aVal A i' * cVal A j' * (aVal A i' + cVal A j')) :
    (((g1Set (aVal A i) (cVal A j) G ×ˢ g1Set (aVal A i') (cVal A j') G).filter
      (fun g => tripleBox G (aVal A i) (cVal A j) g.1 =
                tripleBox G (aVal A i') (cVal A j') g.2)).card : ℝ) ≤
      16 * (G : ℝ) / (A : ℝ) ^ 3 := by
  classical
  have hAG_le : A ≤ G := le_trans (Nat.le_self_pow (by decide : 12 ≠ 0) A) hG
  set a := aVal A i; set c := cVal A j
  set a' := aVal A i'; set c' := cVal A j'
  set M := a * c * (a + c); set M' := a' * c' * (a' + c')
  set S_coll := (g1Set a c G ×ˢ g1Set a' c' G).filter
    (fun g => tripleBox G a c g.1 = tripleBox G a' c' g.2)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (show 0 < G by omega)
  by_cases hemp : S_coll = ∅
  · rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hne_coll : S_coll.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
  obtain ⟨⟨g1_w, g1'_w⟩, hw⟩ := hne_coll
  have hg1_ne : (g1Set a c G).Nonempty := ⟨g1_w, (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1⟩
  have hg1'_ne : (g1Set a' c' G).Nonempty := ⟨g1'_w, (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).2⟩
  set g1_0 := (g1Set a c G).min' hg1_ne
  set g1'_0 := (g1Set a' c' G).min' hg1'_ne
  have hg1_0_mem : g1_0 ∈ g1Set a c G := Finset.min'_mem _ hg1_ne
  have hg1'_0_mem : g1'_0 ∈ g1Set a' c' G := Finset.min'_mem _ hg1'_ne
  have hi : i < gridM A := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hj : j < gridM A := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hi' : i' < gridM A := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1
  have hj' : j' < gridM A := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2
  have ha := aVal_bounds hA hi; have hc := cVal_bounds hA hj
  have ha' := aVal_bounds hA hi'; have hc' := cVal_bounds hA hj'
  have hM_sq : Squarefree M := (Finset.mem_filter.mp hp).2
  have hM'_sq : Squarefree M' := (Finset.mem_filter.mp hp').2
  have hcop : Nat.Coprime a c := coprime_of_sqfree_prod hM_sq
  have hcop' : Nat.Coprime a' c' := coprime_of_sqfree_prod hM'_sq
  have hM_lo_nat : 900 * A ^ 3 ≤ M := by
    have h1 : (30 * A) * A ≤ a * c := Nat.mul_le_mul ha.1 hc.1
    have h2 : 30 * A ≤ a + c := by omega
    calc 900 * A ^ 3 = (30 * A * A) * (30 * A) := by ring
      _ ≤ a * c * (a + c) := Nat.mul_le_mul h1 h2
  have hM_hi_nat : M ≤ 2100 * A ^ 3 := by
    have h1 : a * c ≤ (31 * A) * (2 * A) := Nat.mul_le_mul (le_of_lt ha.2) (le_of_lt hc.2)
    have h2 : a + c ≤ 33 * A := by omega
    calc M = a * c * (a + c) := rfl
      _ ≤ (31 * A * (2 * A)) * (33 * A) := Nat.mul_le_mul h1 h2
      _ = 2046 * A ^ 3 := by ring
      _ ≤ 2100 * A ^ 3 := Nat.mul_le_mul_right _ (by decide)
  have hM'_lo_nat : 900 * A ^ 3 ≤ M' := by
    have h1 : (30 * A) * A ≤ a' * c' := Nat.mul_le_mul ha'.1 hc'.1
    have h2 : 30 * A ≤ a' + c' := by omega
    calc 900 * A ^ 3 = (30 * A * A) * (30 * A) := by ring
      _ ≤ a' * c' * (a' + c') := Nat.mul_le_mul h1 h2
  have hM'_hi_nat : M' ≤ 2100 * A ^ 3 := by
    have h1 : a' * c' ≤ (31 * A) * (2 * A) := Nat.mul_le_mul (le_of_lt ha'.2) (le_of_lt hc'.2)
    have h2 : a' + c' ≤ 33 * A := by omega
    calc M' = a' * c' * (a' + c') := rfl
      _ ≤ (31 * A * (2 * A)) * (33 * A) := Nat.mul_le_mul h1 h2
      _ = 2046 * A ^ 3 := by ring
      _ ≤ 2100 * A ^ 3 := Nat.mul_le_mul_right _ (by decide)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := lt_of_lt_of_le (by positivity) hM_lo_nat; exact_mod_cast this
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by
    have : 0 < M' := lt_of_lt_of_le (by positivity) hM'_lo_nat; exact_mod_cast this
  set θ : ℝ := Real.sqrt ((M : ℝ) / (M' : ℝ))
  have hθ_sq : θ ^ 2 = (M : ℝ) / (M' : ℝ) := Real.sq_sqrt (div_nonneg (le_of_lt hM_pos) (le_of_lt hM'_pos))
  have hθ_lo : 1 / 2 ≤ θ := by
    have h1 : (1 / 4 : ℝ) ≤ (M : ℝ) / (M' : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hM'_pos]
      have hMr : 900 * (A : ℝ) ^ 3 ≤ (M : ℝ) := by exact_mod_cast hM_lo_nat
      have hM'r : (M' : ℝ) ≤ 2100 * (A : ℝ) ^ 3 := by exact_mod_cast hM'_hi_nat
      linarith only [hMr, hM'r, show (0 : ℝ) ≤ (A : ℝ) ^ 3 by positivity]
    have h2 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_le_sqrt h1
  have hθ_hi : θ ≤ 2 := by
    have h1 : (M : ℝ) / (M' : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hM'_pos]
      have hMr : (M : ℝ) ≤ 2100 * (A : ℝ) ^ 3 := by exact_mod_cast hM_hi_nat
      have hM'r : 900 * (A : ℝ) ^ 3 ≤ (M' : ℝ) := by exact_mod_cast hM'_lo_nat
      linarith only [hMr, hM'r, show (0 : ℝ) ≤ (A : ℝ) ^ 3 by positivity]
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_le_sqrt h1
  set γ : ℝ := θ * ((g1_0 : ℝ) / (c : ℝ)) - (g1'_0 : ℝ) / (c' : ℝ)
  set K : ℕ := G / c + 1
  have hK_ge : A ^ 8 ≤ K := by
    have hc_le : c ≤ 2 * A := le_of_lt hc.2
    have h1 : A ^ 12 ≤ G := hG
    have h2 : 2 * A * A ^ 8 ≤ A ^ 12 := by
      have h2A : 2 * A ≤ A ^ 4 := by
        have hA2 : 2 ≤ A ^ 3 := le_trans (by decide : 2 ≤ 2 ^ 35)
          (le_trans hA (Nat.le_self_pow (by decide) A))
        calc 2 * A ≤ A ^ 3 * A := Nat.mul_le_mul_right A hA2
          _ = A ^ 4 := by ring
      calc 2 * A * A ^ 8 ≤ A ^ 4 * A ^ 8 := Nat.mul_le_mul_right _ h2A
        _ = A ^ 12 := by ring
    have h3 : c * A ^ 8 ≤ G := le_trans (Nat.mul_le_mul_right _ hc_le) (le_trans h2 h1)
    have h4 : A ^ 8 ≤ G / c := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h3)
    omega
  have hK_le : (K : ℝ) ≤ 2 * (G : ℝ) / (A : ℝ) := by
    have hdiv : ((G / c : ℕ) : ℝ) ≤ (G : ℝ) / (c : ℝ) := Nat.cast_div_le
    have hc_lo_r : (A : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc.1
    have hGc : (G : ℝ) / (c : ℝ) ≤ (G : ℝ) / (A : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hG_pos) hA_pos hc_lo_r
    have hGA : (A : ℝ) ≤ (G : ℝ) := by exact_mod_cast hAG_le
    have h1_le : (1 : ℝ) ≤ (G : ℝ) / (A : ℝ) := (one_le_div hA_pos).mpr hGA
    have hring : 2 * (G : ℝ) / (A : ℝ) = 2 * ((G : ℝ) / (A : ℝ)) := by ring
    simp only [K, Nat.cast_add, Nat.cast_one]
    linarith only [hdiv, hGc, h1_le, hring]
  have hstep_div : ∀ (u v g : ℕ), Nat.Coprime u v → ∀ x0 x, x0 ≤ x →
      v ∣ u * x0 + 1 → v ∣ u * x + 1 → x = x0 + v * ((x - x0) / v) := by
    intro u v _ hcp x0 x hle hx0 hx
    have hsub : v ∣ u * (x - x0) := by
      have : u * (x - x0) = (u * x + 1) - (u * x0 + 1) := by
        rw [Nat.mul_sub]; omega
      rw [this]; exact Nat.dvd_sub hx hx0
    have hdvd : v ∣ x - x0 := hcp.symm.dvd_of_dvd_mul_left hsub
    have := Nat.mul_div_cancel' hdvd
    omega
  -- For every colliding pair (g1, g1'), k = (g1 - g1_0) / c satisfies the irrational approx condition
  have hcoll_near : ∀ g ∈ S_coll,
      |(((g.2 - g1'_0) / c' : ℕ) : ℝ) - (θ * (((g.1 - g1_0) / c : ℕ) : ℝ) + γ)| <
        1 / (2 * (A : ℝ) ^ 2) := by
    intro ⟨g1, g1'⟩ hg
    have hgf := Finset.mem_filter.mp hg
    have hg1 : g1 ∈ g1Set a c G := (Finset.mem_product.mp hgf.1).1
    have hg1' : g1' ∈ g1Set a' c' G := (Finset.mem_product.mp hgf.1).2
    have hbox : tripleBox G a c g1 = tripleBox G a' c' g1' := hgf.2
    have hg1_ge : g1_0 ≤ g1 := Finset.min'_le _ _ hg1
    have hg1'_ge : g1'_0 ≤ g1' := Finset.min'_le _ _ hg1'
    have hg1_eq := hstep_div a c G hcop g1_0 g1 hg1_ge (Finset.mem_filter.mp hg1_0_mem).2 (Finset.mem_filter.mp hg1).2
    have hg1'_eq := hstep_div a' c' G hcop' g1'_0 g1' hg1'_ge (Finset.mem_filter.mp hg1'_0_mem).2 (Finset.mem_filter.mp hg1').2
    set t : ℝ := (g1 : ℝ) / (c : ℝ)
    set t' : ℝ := (g1' : ℝ) / (c' : ℝ)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    have hc'_pos : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast (show 0 < c' by omega)
    have ht_shift : t = (g1_0 : ℝ) / (c : ℝ) + (((g1 - g1_0) / c : ℕ) : ℝ) := by
      have : (g1 : ℝ) = (g1_0 : ℝ) + (c : ℝ) * (((g1 - g1_0) / c : ℕ) : ℝ) := by exact_mod_cast hg1_eq
      simp only [t]; rw [this]; field_simp
    have ht'_shift : t' = (g1'_0 : ℝ) / (c' : ℝ) + (((g1' - g1'_0) / c' : ℕ) : ℝ) := by
      have : (g1' : ℝ) = (g1'_0 : ℝ) + (c' : ℝ) * (((g1' - g1'_0) / c' : ℕ) : ℝ) := by exact_mod_cast hg1'_eq
      simp only [t']; rw [this]; field_simp
    have heq_diff : (((g1' - g1'_0) / c' : ℕ) : ℝ) - (θ * (((g1 - g1_0) / c : ℕ) : ℝ) + γ) = t' - θ * t := by
      rw [ht_shift, ht'_shift]; simp only [γ]; ring
    rw [heq_diff]
    have hid := triple_identities hA hG ha.1 ha.2 hc.1 hc.2 hg1
    have hid' := triple_identities hA hG ha'.1 ha'.2 hc'.1 hc'.2 hg1'
    have hg1b := Finset.mem_Ico.mp (Finset.mem_filter.mp hg1).1
    have hg1b' := Finset.mem_Ico.mp (Finset.mem_filter.mp hg1').1
    have hx_eq : (tripleX a c g1 : ℝ) = (M : ℝ) * t ^ 2 + (a : ℝ) * t := by
      have hnat : ((c * tripleX a c g1 : ℕ) : ℝ) = ((a * (a + c) * g1 ^ 2 + a * g1 : ℕ) : ℝ) := by
        exact_mod_cast hid.2.2.2.2.2.2.1
      push_cast at hnat
      have hM : (M : ℝ) = (a : ℝ) * (c : ℝ) * ((a : ℝ) + (c : ℝ)) := by simp [M]
      simp only [t]; rw [hM]; field_simp
      linarith only [hnat]
    have hx'_eq : (tripleX a' c' g1' : ℝ) = (M' : ℝ) * t' ^ 2 + (a' : ℝ) * t' := by
      have hnat : ((c' * tripleX a' c' g1' : ℕ) : ℝ) = ((a' * (a' + c') * g1' ^ 2 + a' * g1' : ℕ) : ℝ) := by
        exact_mod_cast hid'.2.2.2.2.2.2.1
      push_cast at hnat
      have hM' : (M' : ℝ) = (a' : ℝ) * (c' : ℝ) * ((a' : ℝ) + (c' : ℝ)) := by simp [M']
      simp only [t']; rw [hM']; field_simp
      linarith only [hnat]
    have hX_diff : |(tripleX a c g1 : ℝ) - (tripleX a' c' g1' : ℝ)| ≤ 65 * (G : ℝ) := by
      have hW : 0 < 65 * G := by omega
      have h1 := Nat.div_add_mod (tripleX a c g1) (65 * G)
      have h2 := Nat.div_add_mod (tripleX a' c' g1') (65 * G)
      have h3 := Nat.mod_lt (tripleX a c g1) hW
      have h4 := Nat.mod_lt (tripleX a' c' g1') hW
      unfold tripleBox at hbox
      rw [hbox] at h1
      have hle1 : tripleX a c g1 ≤ tripleX a' c' g1' + 65 * G := by omega
      have hle2 : tripleX a' c' g1' ≤ tripleX a c g1 + 65 * G := by omega
      have hr1 : (tripleX a c g1 : ℝ) ≤ (tripleX a' c' g1' : ℝ) + 65 * (G : ℝ) := by exact_mod_cast hle1
      have hr2 : (tripleX a' c' g1' : ℝ) ≤ (tripleX a c g1 : ℝ) + 65 * (G : ℝ) := by exact_mod_cast hle2
      exact abs_le.mpr ⟨by linarith only [hr2], by linarith only [hr1]⟩
    have ht_hi : t ≤ 2 * (G : ℝ) / (A : ℝ) := by
      have hg1_hi : (g1 : ℝ) ≤ 2 * (G : ℝ) := by exact_mod_cast le_of_lt hg1b.2
      have hc_lo : (A : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc.1
      rw [div_le_div_iff₀ hc_pos hA_pos]
      nlinarith only [hg1_hi, hc_lo, hA_pos, hG_pos]
    have ht'_bounds : (G : ℝ) / (2 * (A : ℝ)) ≤ t' ∧ t' ≤ 2 * (G : ℝ) / (A : ℝ) := by
      have hg1_lo : (G : ℝ) ≤ (g1' : ℝ) := by exact_mod_cast hg1b'.1
      have hg1_hi : (g1' : ℝ) ≤ 2 * (G : ℝ) := by exact_mod_cast le_of_lt hg1b'.2
      have hc_lo : (A : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'.1
      have hc_hi : (c' : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast le_of_lt hc'.2
      constructor
      · rw [div_le_div_iff₀ (by positivity) hc'_pos]; nlinarith only [hg1_lo, hc_hi, hA_pos, hG_pos]
      · rw [div_le_div_iff₀ hc'_pos hA_pos]; nlinarith only [hg1_hi, hc_lo, hA_pos, hG_pos]
    have hat_hi : (a : ℝ) * t ≤ 62 * (G : ℝ) := by
      have ha_r : (a : ℝ) ≤ 31 * (A : ℝ) := by exact_mod_cast le_of_lt ha.2
      have h1 : (a : ℝ) * t ≤ 31 * (A : ℝ) * (2 * (G : ℝ) / (A : ℝ)) :=
        mul_le_mul ha_r ht_hi (by positivity) (by positivity)
      have h2 : 31 * (A : ℝ) * (2 * (G : ℝ) / (A : ℝ)) = 62 * (G : ℝ) := by field_simp; ring
      linarith only [h1, h2]
    have hat'_hi : (a' : ℝ) * t' ≤ 62 * (G : ℝ) := by
      have ha'_r : (a' : ℝ) ≤ 31 * (A : ℝ) := by exact_mod_cast le_of_lt ha'.2
      have h1 : (a' : ℝ) * t' ≤ 31 * (A : ℝ) * (2 * (G : ℝ) / (A : ℝ)) :=
        mul_le_mul ha'_r ht'_bounds.2 (by positivity) (by positivity)
      have h2 : 31 * (A : ℝ) * (2 * (G : ℝ) / (A : ℝ)) = 62 * (G : ℝ) := by field_simp; ring
      linarith only [h1, h2]
    have hMt_diff : |(M : ℝ) * t ^ 2 - (M' : ℝ) * t' ^ 2| ≤ 189 * (G : ℝ) := by
      have heq : (M : ℝ) * t ^ 2 - (M' : ℝ) * t' ^ 2 =
          ((tripleX a c g1 : ℝ) - (tripleX a' c' g1' : ℝ)) - ((a : ℝ) * t - (a' : ℝ) * t') := by
        rw [hx_eq, hx'_eq]; ring
      rw [heq]
      have h1 := abs_sub ((tripleX a c g1 : ℝ) - (tripleX a' c' g1' : ℝ)) ((a : ℝ) * t - (a' : ℝ) * t')
      have h2 : |(a : ℝ) * t - (a' : ℝ) * t'| ≤ 62 * (G : ℝ) := by
        exact abs_le.mpr ⟨by linarith only [hat'_hi, show (0 : ℝ) ≤ (a : ℝ) * t by positivity],
          by linarith only [hat_hi, show (0 : ℝ) ≤ (a' : ℝ) * t' by positivity]⟩
      linarith only [h1, h2, hX_diff, hG_pos]
    have hfact : (M : ℝ) * t ^ 2 - (M' : ℝ) * t' ^ 2 =
        (M' : ℝ) * (θ * t - t') * (θ * t + t') := by
      have hM_eq : (M : ℝ) = (M' : ℝ) * θ ^ 2 := by rw [hθ_sq]; field_simp
      rw [hM_eq]; ring
    have hsum_lo : (G : ℝ) / (2 * (A : ℝ)) ≤ θ * t + t' := by
      have : 0 ≤ θ * t := by positivity
      linarith only [ht'_bounds.1, this]
    have hM'_lo_r : 900 * (A : ℝ) ^ 3 ≤ (M' : ℝ) := by exact_mod_cast hM'_lo_nat
    have hdenom_lo : 450 * (A : ℝ) ^ 2 * (G : ℝ) ≤ (M' : ℝ) * (θ * t + t') := by
      have h1 := mul_le_mul hM'_lo_r hsum_lo (by positivity) (by positivity)
      have h2 : 900 * (A : ℝ) ^ 3 * ((G : ℝ) / (2 * (A : ℝ))) = 450 * (A : ℝ) ^ 2 * (G : ℝ) := by
        field_simp; ring
      linarith only [h1, h2]
    have hprod_le : (M' : ℝ) * (θ * t + t') * |t' - θ * t| ≤ 189 * (G : ℝ) := by
      have hfa : |(M : ℝ) * t ^ 2 - (M' : ℝ) * t' ^ 2| =
          (M' : ℝ) * (θ * t + t') * |t' - θ * t| := by
        rw [hfact, abs_mul, abs_mul, abs_of_pos hM'_pos,
            abs_of_pos (lt_of_lt_of_le (by positivity) hsum_lo), abs_sub_comm]
        ring
      linarith only [hMt_diff, hfa]
    have hbound : 450 * (A : ℝ) ^ 2 * (G : ℝ) * |t' - θ * t| ≤ 189 * (G : ℝ) := by
      nlinarith only [hdenom_lo, hprod_le, abs_nonneg (t' - θ * t)]
    have hbound2 : 450 * (A : ℝ) ^ 2 * |t' - θ * t| ≤ 189 := by
      have : (G : ℝ) * (450 * (A : ℝ) ^ 2 * |t' - θ * t|) ≤ (G : ℝ) * 189 := by linarith only [hbound]
      exact le_of_mul_le_mul_left this hG_pos
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hbound2, show (0 : ℝ) ≤ (A : ℝ) ^ 2 * |t' - θ * t| by positivity]
  -- Map S_coll injectively into the irrational approx Finset
  set Target : Finset ℕ := (Finset.range K).filter (fun k : ℕ =>
    ∃ k' : ℤ, |(k' : ℝ) - (θ * (k : ℝ) + γ)| < 1 / (2 * (A : ℝ) ^ 2))
  have hmaps : Set.MapsTo (fun g : ℕ × ℕ => (g.1 - g1_0) / c) (S_coll : Set (ℕ × ℕ)) (Target : Set ℕ) := by
    intro g hg
    have hg1 : g.1 ∈ g1Set a c G := (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
    have hg1b := Finset.mem_Ico.mp (Finset.mem_filter.mp hg1).1
    have hg1_0b := Finset.mem_Ico.mp (Finset.mem_filter.mp hg1_0_mem).1
    have hltK : (g.1 - g1_0) / c < K := by
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltK,
      ⟨(((g.2 - g1'_0) / c' : ℕ) : ℤ), by rw [Int.cast_natCast]; exact hcoll_near g hg⟩⟩)
  have hinj : Set.InjOn (fun g : ℕ × ℕ => (g.1 - g1_0) / c) (S_coll : Set (ℕ × ℕ)) := by
    intro g1p hg1p g2p hg2p hkeq
    dsimp only at hkeq
    have hg1_1 : g1p.1 ∈ g1Set a c G := (Finset.mem_product.mp (Finset.mem_filter.mp hg1p).1).1
    have hg1_2 : g2p.1 ∈ g1Set a c G := (Finset.mem_product.mp (Finset.mem_filter.mp hg2p).1).1
    have hg2_1 : g1p.2 ∈ g1Set a' c' G := (Finset.mem_product.mp (Finset.mem_filter.mp hg1p).1).2
    have hg2_2 : g2p.2 ∈ g1Set a' c' G := (Finset.mem_product.mp (Finset.mem_filter.mp hg2p).1).2
    have hfst : g1p.1 = g2p.1 := by
      have e1 := hstep_div a c G hcop g1_0 g1p.1 (Finset.min'_le _ _ hg1_1)
        (Finset.mem_filter.mp hg1_0_mem).2 (Finset.mem_filter.mp hg1_1).2
      have e2 := hstep_div a c G hcop g1_0 g2p.1 (Finset.min'_le _ _ hg1_2)
        (Finset.mem_filter.mp hg1_0_mem).2 (Finset.mem_filter.mp hg1_2).2
      rw [hkeq] at e1
      omega
    have hsnd : g1p.2 = g2p.2 := by
      have hnear1 := hcoll_near g1p hg1p
      have hnear2 := hcoll_near g2p hg2p
      rw [hfst] at hnear1
      set k1' := (g1p.2 - g1'_0) / c'
      set k2' := (g2p.2 - g1'_0) / c'
      have hdiff_lt : |(k1' : ℝ) - (k2' : ℝ)| < 1 := by
        have htri : |(k1' : ℝ) - (k2' : ℝ)| ≤
            |(k1' : ℝ) - (θ * (((g2p.1 - g1_0) / c : ℕ) : ℝ) + γ)| +
            |(k2' : ℝ) - (θ * (((g2p.1 - g1_0) / c : ℕ) : ℝ) + γ)| := by
          have : (k1' : ℝ) - (k2' : ℝ) =
              ((k1' : ℝ) - (θ * (((g2p.1 - g1_0) / c : ℕ) : ℝ) + γ)) -
              ((k2' : ℝ) - (θ * (((g2p.1 - g1_0) / c : ℕ) : ℝ) + γ)) := by ring
          rw [this]; exact abs_sub _ _
        have hA2_ge : (1 : ℝ) < (A : ℝ) ^ 2 := by
          have : 1 < A ^ 2 := by nlinarith only [hA]
          exact_mod_cast this
        have hinv_lt : 1 / (A : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hA2_ge
        have hhalf : 1 / (2 * (A : ℝ) ^ 2) + 1 / (2 * (A : ℝ) ^ 2) = 1 / (A : ℝ) ^ 2 := by ring
        linarith only [htri, hnear1, hnear2, hinv_lt, hhalf]
      have hk'_eq : k1' = k2' := by
        by_contra hne
        have hge1 : (1 : ℝ) ≤ |(k1' : ℝ) - (k2' : ℝ)| := by
          have : (1 : ℤ) ≤ |(k1' : ℤ) - (k2' : ℤ)| := Int.one_le_abs (by omega)
          exact_mod_cast this
        linarith only [hge1, hdiff_lt]
      have e1 := hstep_div a' c' G hcop' g1'_0 g1p.2 (Finset.min'_le _ _ hg2_1)
        (Finset.mem_filter.mp hg1'_0_mem).2 (Finset.mem_filter.mp hg2_1).2
      have e2 := hstep_div a' c' G hcop' g1'_0 g2p.2 (Finset.min'_le _ _ hg2_2)
        (Finset.mem_filter.mp hg1'_0_mem).2 (Finset.mem_filter.mp hg2_2).2
      change g1p.2 = g1'_0 + c' * k1' at e1
      change g2p.2 = g1'_0 + c' * k2' at e2
      rw [hk'_eq] at e1
      omega
    exact Prod.ext hfst hsnd
  have hcard_le : S_coll.card ≤ Target.card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have htarget_le := irrational_approx_count hA hK_ge hM_sq hM'_sq hMne hM'_hi_nat hθ_lo hθ_hi hθ_sq (γ := γ)
  have hcr : (S_coll.card : ℝ) ≤ (Target.card : ℝ) := by exact_mod_cast hcard_le
  have hmul : 8 * (K : ℝ) / (A : ℝ) ^ 2 ≤ 16 * (G : ℝ) / (A : ℝ) ^ 3 := by
    calc 8 * (K : ℝ) / (A : ℝ) ^ 2
        ≤ 8 * (2 * (G : ℝ) / (A : ℝ)) / (A : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 16 * (G : ℝ) / (A : ℝ) ^ 3 := by field_simp; ring
  linarith

/-! #### Module 2.4: Cauchy-Schwarz and single-scale disjoint triple packing -/

private lemma card_sq_le_card_image_mul_collisions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (f : α → β) :
    (T.card : ℝ) ^ 2 ≤ ((T.image f).card : ℝ) *
      (((T ×ˢ T).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
  set B := T.image f
  have hsum_card : T.card = ∑ b ∈ B, (T.filter (fun x => f x = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, B, Finset.mem_image]
      constructor
      · intro hx; exact ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro b1 _ b2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hsum_sq : ((T ×ˢ T).filter (fun p => f p.1 = f p.2)).card =
      ∑ b ∈ B, ((T.filter (fun x => f x = b)).card) ^ 2 := by
    have heq : (T ×ˢ T).filter (fun p => f p.1 = f p.2) =
        B.biUnion (fun b => (T.filter (fun x => f x = b)) ×ˢ (T.filter (fun x => f x = b))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, B, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
      · rintro ⟨b, _, ⟨hx, hxb⟩, ⟨hy, hyb⟩⟩
        exact ⟨⟨hx, hy⟩, hxb.trans hyb.symm⟩
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_product, sq]
    · intro b1 _ b2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have hb1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have hb2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      exact hne (hb1.symm.trans hb2)
  have hcs := sq_sum_le_card_mul_sum_sq (s := B) (f := fun b => ((T.filter (fun x => f x = b)).card : ℝ))
  have h1 : (T.card : ℝ) = ∑ b ∈ B, ((T.filter (fun x => f x = b)).card : ℝ) := by
    exact_mod_cast hsum_card
  have h2 : (((T ×ˢ T).filter (fun p => f p.1 = f p.2)).card : ℝ) =
      ∑ b ∈ B, ((T.filter (fun x => f x = b)).card : ℝ) ^ 2 := by
    exact_mod_cast hsum_sq
  rw [h1, h2]
  exact hcs

private lemma single_scale_triples {A N : ℕ} (hA : 2 ^ 35 ≤ A) (hN : A ^ 14 ≤ N) :
    ∃ Tr : Finset (ℕ × ℕ × ℕ),
      (N : ℝ) / 600000000 ≤ (Tr.card : ℝ) ∧
      (∀ t ∈ Tr, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        200 * N ^ 2 ≤ A * t.1 ∧ A * t.2.2 ≤ 8190 * N ^ 2 ∧
        Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ≤ 20000000 * N ^ 3) ∧
      (∀ t1 ∈ Tr, ∀ t2 ∈ Tr, t1 ≠ t2 → t1.2.2 < t2.1 ∨ t2.2.2 < t1.1) := by
  classical
  set G := N / A
  have hA_pos : 0 < A := by omega
  have hG_ge13 : A ^ 13 ≤ G := by
    rw [Nat.le_div_iff_mul_le hA_pos]
    have : A ^ 13 * A = A ^ 14 := by ring
    omega
  have hG : A ^ 12 ≤ G := le_trans (Nat.pow_le_pow_right (by omega) (by decide)) hG_ge13
  have hAG_le_N : A * G ≤ N := Nat.mul_div_le N A
  have hAG_ge : 3 * N ≤ 4 * (A * G) := by
    have hmod : A * G + N % A = N := Nat.div_add_mod N A
    have hml := Nat.mod_lt N hA_pos
    have h4A : 4 * A ≤ N := by
      have h1 : 4 * A ≤ A ^ 2 := by nlinarith only [hA]
      have h2 : A ^ 2 ≤ A ^ 14 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    omega
  have hA_rpos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_lt_of_le (pow_pos hA_pos 14) hN
    exact_mod_cast this
  have hAG_rle : (A : ℝ) * (G : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAG_le_N
  have hAG_rge : 3 * (N : ℝ) ≤ 4 * ((A : ℝ) * (G : ℝ)) := by exact_mod_cast hAG_ge
  set Q := sqfreeGrid A
  set T : Finset ((ℕ × ℕ) × ℕ) :=
    (Q ×ˢ Finset.Ico G (2 * G)).filter (fun u => cVal A u.1.2 ∣ aVal A u.1.1 * u.2 + 1)
  have hQ_card_le : Q.card ≤ A ^ 2 := by
    have h1 : Q.card ≤ (Finset.range (gridM A) ×ˢ Finset.range (gridM A)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, Finset.card_range] at h1
    have hM : gridM A ≤ A := by unfold gridM; omega
    calc Q.card ≤ gridM A * gridM A := h1
      _ ≤ A * A := Nat.mul_le_mul hM hM
      _ = A ^ 2 := by ring
  have hT_fiber : T.card = ∑ p ∈ Q, (g1Set (aVal A p.1) (cVal A p.2) G).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun u _ => ⟨u.1, u.2⟩) ?_ ?_ ?_
    · intro u hu
      have hf := Finset.mem_filter.mp hu
      have hp := Finset.mem_product.mp hf.1
      exact Finset.mem_sigma.mpr ⟨hp.1, Finset.mem_filter.mpr ⟨hp.2, hf.2⟩⟩
    · intro u1 _ u2 _ h
      exact Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
    · intro x hx
      have hs := Finset.mem_sigma.mp hx
      have hf := Finset.mem_filter.mp hs.2
      exact ⟨(x.1, x.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.1, hf.1⟩, hf.2⟩, rfl⟩
  have hT_lower : (N : ℝ) / 4000 ≤ (T.card : ℝ) := by
    have hsum : ∑ p ∈ Q, ((g1Set (aVal A p.1) (cVal A p.2) G).card : ℝ) ≥
        (Q.card : ℝ) * ((G : ℝ) / (3 * (A : ℝ))) := by
      have h1 : ∑ _p ∈ Q, ((G : ℝ) / (3 * (A : ℝ))) ≤
          ∑ p ∈ Q, ((g1Set (aVal A p.1) (cVal A p.2) G).card : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hc := cVal_bounds hA (Finset.mem_range.mp hp_prod.2)
        have hcop := coprime_of_sqfree_prod (Finset.mem_filter.mp hp).2
        exact (card_g1Set_bounds hA hG hc.1 hc.2 hcop).1
      simpa using h1
    have hQ_lo := card_sqfreeGrid_lower hA
    have hTr : (T.card : ℝ) = ∑ p ∈ Q, ((g1Set (aVal A p.1) (cVal A p.2) G).card : ℝ) := by
      exact_mod_cast hT_fiber
    have hmul : ((A : ℝ) ^ 2 / 1000) * ((G : ℝ) / (3 * (A : ℝ))) ≤
        (Q.card : ℝ) * ((G : ℝ) / (3 * (A : ℝ))) :=
      mul_le_mul_of_nonneg_right hQ_lo (by positivity)
    have hsimp : ((A : ℝ) ^ 2 / 1000) * ((G : ℝ) / (3 * (A : ℝ))) = (A : ℝ) * (G : ℝ) / 3000 := by
      field_simp; ring
    linarith only [hTr, hsum, hmul, hsimp, hAG_rge]
  have hT_upper : (T.card : ℝ) ≤ 2 * (N : ℝ) := by
    have hsum : ∑ p ∈ Q, ((g1Set (aVal A p.1) (cVal A p.2) G).card : ℝ) ≤
        (Q.card : ℝ) * (2 * (G : ℝ) / (A : ℝ)) := by
      have h1 : ∑ p ∈ Q, ((g1Set (aVal A p.1) (cVal A p.2) G).card : ℝ) ≤
          ∑ _p ∈ Q, (2 * (G : ℝ) / (A : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hc := cVal_bounds hA (Finset.mem_range.mp hp_prod.2)
        have hcop := coprime_of_sqfree_prod (Finset.mem_filter.mp hp).2
        exact (card_g1Set_bounds hA hG hc.1 hc.2 hcop).2
      simpa using h1
    have hTr : (T.card : ℝ) = ∑ p ∈ Q, ((g1Set (aVal A p.1) (cVal A p.2) G).card : ℝ) := by
      exact_mod_cast hT_fiber
    have hQ_le_r : (Q.card : ℝ) ≤ (A : ℝ) ^ 2 := by exact_mod_cast hQ_card_le
    have hmul : (Q.card : ℝ) * (2 * (G : ℝ) / (A : ℝ)) ≤ (A : ℝ) ^ 2 * (2 * (G : ℝ) / (A : ℝ)) :=
      mul_le_mul_of_nonneg_right hQ_le_r (by positivity)
    have hsimp : (A : ℝ) ^ 2 * (2 * (G : ℝ) / (A : ℝ)) = 2 * ((A : ℝ) * (G : ℝ)) := by
      field_simp
    linarith only [hTr, hsum, hmul, hsimp, hAG_rle]
  set boxOf : (ℕ × ℕ) × ℕ → ℕ := fun u => tripleBox G (aVal A u.1.1) (cVal A u.1.2) u.2
  -- Bound total collisions
  have hcoll_decomp : ((T ×ˢ T).filter (fun z => boxOf z.1 = boxOf z.2)).card =
      ∑ pp ∈ Q ×ˢ Q,
        ((g1Set (aVal A pp.1.1) (cVal A pp.1.2) G ×ˢ g1Set (aVal A pp.2.1) (cVal A pp.2.2) G).filter
          (fun g => tripleBox G (aVal A pp.1.1) (cVal A pp.1.2) g.1 =
                    tripleBox G (aVal A pp.2.1) (cVal A pp.2.2) g.2)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun z _ => ⟨(z.1.1, z.2.1), (z.1.2, z.2.2)⟩) ?_ ?_ ?_
    · intro z hz
      have hf := Finset.mem_filter.mp hz
      have hp := Finset.mem_product.mp hf.1
      have h1 := Finset.mem_filter.mp hp.1
      have h2 := Finset.mem_filter.mp hp.2
      have h1p := Finset.mem_product.mp h1.1
      have h2p := Finset.mem_product.mp h2.1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨h1p.1, h2p.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨h1p.2, h1.2⟩, Finset.mem_filter.mpr ⟨h2p.2, h2.2⟩⟩, hf.2⟩⟩
    · rintro ⟨⟨p1, g1⟩, ⟨p2, g2⟩⟩ _ ⟨⟨p1', g1'⟩, ⟨p2', g2'⟩⟩ _ h
      have h1 : (p1, p2) = (p1', p2') := congrArg Sigma.fst h
      have h2 : (g1, g2) = (g1', g2') := congrArg Sigma.snd h
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rfl
    · intro x hx
      have hs := Finset.mem_sigma.mp hx
      have hpp := Finset.mem_product.mp hs.1
      have hf := Finset.mem_filter.mp hs.2
      have hgg := Finset.mem_product.mp hf.1
      have hg1 := Finset.mem_filter.mp hgg.1
      have hg2 := Finset.mem_filter.mp hgg.2
      refine ⟨((x.1.1, x.2.1), (x.1.2, x.2.2)), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpp.1, hg1.1⟩, hg1.2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpp.2, hg2.1⟩, hg2.2⟩⟩, hf.2⟩
  have hcoll_upper : (((T ×ˢ T).filter (fun z => boxOf z.1 = boxOf z.2)).card : ℝ) ≤ 18 * (N : ℝ) := by
    have hterm : ∀ pp ∈ Q ×ˢ Q,
        (((g1Set (aVal A pp.1.1) (cVal A pp.1.2) G ×ˢ g1Set (aVal A pp.2.1) (cVal A pp.2.2) G).filter
          (fun g => tripleBox G (aVal A pp.1.1) (cVal A pp.1.2) g.1 =
                    tripleBox G (aVal A pp.2.1) (cVal A pp.2.2) g.2)).card : ℝ) ≤
        (if pp.1 = pp.2 then ((g1Set (aVal A pp.1.1) (cVal A pp.1.2) G).card : ℝ) else 0) +
          16 * (G : ℝ) / (A : ℝ) ^ 3 := by
      intro ⟨p1, p2⟩ hpp
      have hp1 : p1 ∈ Q := (Finset.mem_product.mp hpp).1
      have hp2 : p2 ∈ Q := (Finset.mem_product.mp hpp).2
      by_cases heq : p1 = p2
      · subst heq
        simp only [ite_true]
        have h1_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
        have ha := aVal_bounds hA (Finset.mem_range.mp h1_prod.1)
        have hc := cVal_bounds hA (Finset.mem_range.mp h1_prod.2)
        have hdiag_le : ((g1Set (aVal A p1.1) (cVal A p1.2) G ×ˢ g1Set (aVal A p1.1) (cVal A p1.2) G).filter
            (fun g => tripleBox G (aVal A p1.1) (cVal A p1.2) g.1 =
                      tripleBox G (aVal A p1.1) (cVal A p1.2) g.2)).card ≤
            (g1Set (aVal A p1.1) (cVal A p1.2) G).card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro g hg
            exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).1).1
          · intro g1 hg1 g2 hg2 hfst
            have hf1 := Finset.mem_filter.mp (Finset.mem_coe.mp hg1)
            have hf2 := Finset.mem_filter.mp (Finset.mem_coe.mp hg2)
            have hgp1 := Finset.mem_product.mp hf1.1
            have hgp2 := Finset.mem_product.mp hf2.1
            have he1 : g1.1 = g1.2 := diag_box_inj hA hG ha.1 ha.2 hc.1 hc.2 hgp1.1 hgp1.2 hf1.2
            have he2 : g2.1 = g2.2 := diag_box_inj hA hG ha.1 ha.2 hc.1 hc.2 hgp2.1 hgp2.2 hf2.2
            exact Prod.ext hfst (by omega)
        have hcr : (((g1Set (aVal A p1.1) (cVal A p1.2) G ×ˢ g1Set (aVal A p1.1) (cVal A p1.2) G).filter
            (fun g => tripleBox G (aVal A p1.1) (cVal A p1.2) g.1 =
                      tripleBox G (aVal A p1.1) (cVal A p1.2) g.2)).card : ℝ) ≤
            ((g1Set (aVal A p1.1) (cVal A p1.2) G).card : ℝ) := by exact_mod_cast hdiag_le
        linarith only [hcr, show (0 : ℝ) ≤ 16 * (G : ℝ) / (A : ℝ) ^ 3 by positivity]
      · simp only [heq, ite_false, zero_add]
        by_cases hM : aVal A p1.1 * cVal A p1.2 * (aVal A p1.1 + cVal A p1.2) =
                      aVal A p2.1 * cVal A p2.2 * (aVal A p2.1 + cVal A p2.2)
        · have hemp : (g1Set (aVal A p1.1) (cVal A p1.2) G ×ˢ g1Set (aVal A p2.1) (cVal A p2.2) G).filter
              (fun g => tripleBox G (aVal A p1.1) (cVal A p1.2) g.1 =
                        tripleBox G (aVal A p2.1) (cVal A p2.2) g.2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro g hg hbox
            have hgp := Finset.mem_product.mp hg
            exact case2a_no_collision hA hG hp1 hp2 heq hM hgp.1 hgp.2 hbox
          rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
        · exact case2b_collision_bound hA hG hp1 hp2 hM
    have hcoll_r : (((T ×ˢ T).filter (fun z => boxOf z.1 = boxOf z.2)).card : ℝ) =
        ∑ pp ∈ Q ×ˢ Q,
          (((g1Set (aVal A pp.1.1) (cVal A pp.1.2) G ×ˢ g1Set (aVal A pp.2.1) (cVal A pp.2.2) G).filter
            (fun g => tripleBox G (aVal A pp.1.1) (cVal A pp.1.2) g.1 =
                      tripleBox G (aVal A pp.2.1) (cVal A pp.2.2) g.2)).card : ℝ) := by
      exact_mod_cast hcoll_decomp
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum1
    have hdiag_sum : ∑ pp ∈ Q ×ˢ Q,
        (if pp.1 = pp.2 then ((g1Set (aVal A pp.1.1) (cVal A pp.1.2) G).card : ℝ) else 0) =
        (T.card : ℝ) := by
      rw [Finset.sum_product]
      have h1 : ∀ p1 ∈ Q, ∑ p2 ∈ Q,
          (if p1 = p2 then ((g1Set (aVal A p1.1) (cVal A p1.2) G).card : ℝ) else 0) =
          ((g1Set (aVal A p1.1) (cVal A p1.2) G).card : ℝ) := by
        intro p1 hp1
        simp [hp1]
      rw [Finset.sum_congr rfl h1]
      exact_mod_cast hT_fiber.symm
    have hoff_sum : ∑ _pp ∈ Q ×ˢ Q, (16 * (G : ℝ) / (A : ℝ) ^ 3) ≤ 16 * (N : ℝ) := by
      simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
      have hQ_le_r : (Q.card : ℝ) ≤ (A : ℝ) ^ 2 := by exact_mod_cast hQ_card_le
      have hQ2 : (Q.card : ℝ) * (Q.card : ℝ) ≤ (A : ℝ) ^ 4 := by
        have h := mul_le_mul hQ_le_r hQ_le_r (by positivity) (by positivity)
        have : (A : ℝ) ^ 2 * (A : ℝ) ^ 2 = (A : ℝ) ^ 4 := by ring
        linarith only [h, this]
      have hmul : (Q.card : ℝ) * (Q.card : ℝ) * (16 * (G : ℝ) / (A : ℝ) ^ 3) ≤
          (A : ℝ) ^ 4 * (16 * (G : ℝ) / (A : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hQ2 (by positivity)
      have hsimp : (A : ℝ) ^ 4 * (16 * (G : ℝ) / (A : ℝ) ^ 3) = 16 * ((A : ℝ) * (G : ℝ)) := by
        field_simp
      linarith only [hmul, hsimp, hAG_rle]
    linarith only [hcoll_r, hsum1, hdiag_sum, hoff_sum, hT_upper]
  -- Apply Cauchy-Schwarz
  set B := T.image boxOf
  have hB_lower : (N : ℝ) / 300000000 ≤ (B.card : ℝ) := by
    have hcs := card_sq_le_card_image_mul_collisions T boxOf
    have h1 : ((N : ℝ) / 4000) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hT_lower 2
    have h2 : (B.card : ℝ) * (((T ×ˢ T).filter (fun z => boxOf z.1 = boxOf z.2)).card : ℝ) ≤
        (B.card : ℝ) * (18 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hcoll_upper (by positivity)
    have h3 : ((N : ℝ) / 4000) ^ 2 ≤ (B.card : ℝ) * (18 * (N : ℝ)) := by linarith only [h1, hcs, h2]
    have h4 : (N : ℝ) * ((N : ℝ) / 300000000) ≤ (N : ℝ) * (B.card : ℝ) := by
      nlinarith only [h3, hN_rpos]
    exact le_of_mul_le_mul_left h4 hN_rpos
  -- Split B into even and odd boxes
  set B_even := B.filter (fun b => b % 2 = 0)
  set B_odd := B.filter (fun b => ¬ (b % 2 = 0))
  have hB_part : B_even.card + B_odd.card = B.card :=
    Finset.card_filter_add_card_filter_not (s := B) (p := fun b => b % 2 = 0)
  have hsel : ∃ B_sel : Finset ℕ, B_sel ⊆ B ∧ (N : ℝ) / 600000000 ≤ (B_sel.card : ℝ) ∧
      (∀ b1 ∈ B_sel, ∀ b2 ∈ B_sel, b1 < b2 → b1 + 2 ≤ b2) := by
    by_cases hcmp : B_odd.card ≤ B_even.card
    · refine ⟨B_even, Finset.filter_subset _ _, ?_, ?_⟩
      · have : (B.card : ℝ) ≤ 2 * (B_even.card : ℝ) := by
          have : B.card ≤ 2 * B_even.card := by omega
          exact_mod_cast this
        linarith only [hB_lower, this]
      · intro b1 hb1 b2 hb2 hlt
        have h1 := (Finset.mem_filter.mp hb1).2
        have h2 := (Finset.mem_filter.mp hb2).2
        omega
    · refine ⟨B_odd, Finset.filter_subset _ _, ?_, ?_⟩
      · have : (B.card : ℝ) ≤ 2 * (B_odd.card : ℝ) := by
          have : B.card ≤ 2 * B_odd.card := by omega
          exact_mod_cast this
        linarith only [hB_lower, this]
      · intro b1 hb1 b2 hb2 hlt
        have h1 := (Finset.mem_filter.mp hb1).2
        have h2 := (Finset.mem_filter.mp hb2).2
        omega
  obtain ⟨B_sel, hB_sel_sub, hB_sel_card, hB_sel_gap⟩ := hsel
  -- Choose one witness u ∈ T with boxOf u = b for each b ∈ B_sel
  have hwit : ∀ b ∈ B_sel, ∃ u ∈ T, boxOf u = b := fun b hb =>
    Finset.mem_image.mp (hB_sel_sub hb)
  let rep : ℕ → (ℕ × ℕ) × ℕ := fun b =>
    if h : b ∈ B_sel then Classical.choose (hwit b h) else ((0, 0), 0)
  have hrep_spec : ∀ b (hb : b ∈ B_sel), rep b ∈ T ∧ boxOf (rep b) = b := by
    intro b hb
    simp only [rep, hb, ↓reduceDIte]
    exact Classical.choose_spec (hwit b hb)
  let mkTriple : ℕ → ℕ × ℕ × ℕ := fun b =>
    let u := rep b
    (tripleX (aVal A u.1.1) (cVal A u.1.2) u.2,
     tripleY (aVal A u.1.1) (cVal A u.1.2) u.2,
     tripleZ (aVal A u.1.1) (cVal A u.1.2) u.2)
  have hrep_props : ∀ b (hb : b ∈ B_sel),
      (mkTriple b).1 < (mkTriple b).2.1 ∧ (mkTriple b).2.1 < (mkTriple b).2.2 ∧
      200 * N ^ 2 ≤ A * (mkTriple b).1 ∧ A * (mkTriple b).2.2 ≤ 8190 * N ^ 2 ∧
      Nat.lcm (mkTriple b).1 (Nat.lcm (mkTriple b).2.1 (mkTriple b).2.2) ≤ 20000000 * N ^ 3 ∧
      b * (65 * G) ≤ (mkTriple b).1 ∧ (mkTriple b).2.2 < (b + 2) * (65 * G) := by
    intro b hb
    obtain ⟨huT, hub⟩ := hrep_spec b hb
    set u := rep b
    have huf := Finset.mem_filter.mp huT
    have hup := Finset.mem_product.mp huf.1
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hup.1).1
    have ha := aVal_bounds hA (Finset.mem_range.mp hp_prod.1)
    have hc := cVal_bounds hA (Finset.mem_range.mp hp_prod.2)
    have hg1 : u.2 ∈ g1Set (aVal A u.1.1) (cVal A u.1.2) G := Finset.mem_filter.mpr ⟨hup.2, huf.2⟩
    have hid := triple_identities hA hG ha.1 ha.2 hc.1 hc.2 hg1
    have hAG_le : A ≤ G := le_trans (Nat.le_self_pow (by decide : 12 ≠ 0) A) hG
    have hg1b := Finset.mem_Ico.mp hup.2
    have hW_pos : 0 < 65 * G := by omega
    have hx_div : (mkTriple b).1 / (65 * G) = b := hub
    have hdm := Nat.div_add_mod (mkTriple b).1 (65 * G)
    have hml := Nat.mod_lt (mkTriple b).1 hW_pos
    rw [hx_div] at hdm
    have hlt1 : (mkTriple b).1 < (mkTriple b).2.1 := by
      change tripleX (aVal A u.1.1) (cVal A u.1.2) u.2 < tripleY (aVal A u.1.1) (cVal A u.1.2) u.2
      rw [hid.2.1]; omega
    have hlt2 : (mkTriple b).2.1 < (mkTriple b).2.2 := by
      change tripleY (aVal A u.1.1) (cVal A u.1.2) u.2 < tripleZ (aVal A u.1.1) (cVal A u.1.2) u.2
      rw [hid.2.2.1]; omega
    have hAx_lo : 200 * N ^ 2 ≤ A * (mkTriple b).1 := by
      have h1 : 450 * (A * G) ^ 2 ≤ A * (mkTriple b).1 := by
        have h2 : A * (450 * A * G ^ 2) ≤ A * (mkTriple b).1 :=
          Nat.mul_le_mul_left A hid.2.2.2.2.2.2.2.2.1
        calc 450 * (A * G) ^ 2 = A * (450 * A * G ^ 2) := by ring
          _ ≤ A * (mkTriple b).1 := h2
      have h3 : 9 * N ^ 2 ≤ 16 * (A * G) ^ 2 := by
        have := Nat.mul_le_mul hAG_ge hAG_ge
        calc 9 * N ^ 2 = (3 * N) * (3 * N) := by ring
          _ ≤ (4 * (A * G)) * (4 * (A * G)) := this
          _ = 16 * (A * G) ^ 2 := by ring
      have h4 : 16 * (200 * N ^ 2) ≤ 16 * (A * (mkTriple b).1) := by
        calc 16 * (200 * N ^ 2) = 3200 * N ^ 2 := by ring
          _ ≤ 450 * (9 * N ^ 2) := by omega
          _ ≤ 450 * (16 * (A * G) ^ 2) := Nat.mul_le_mul_left 450 h3
          _ = 16 * (450 * (A * G) ^ 2) := by ring
          _ ≤ 16 * (A * (mkTriple b).1) := Nat.mul_le_mul_left 16 h1
      omega
    have hAz_hi : A * (mkTriple b).2.2 ≤ 8190 * N ^ 2 := by
      have h1 : A * (mkTriple b).2.2 ≤ 8190 * (A * G) ^ 2 := by
        have h2 : A * (mkTriple b).2.2 ≤ A * (8190 * A * G ^ 2) :=
          Nat.mul_le_mul_left A hid.2.2.2.2.2.2.2.2.2
        calc A * (mkTriple b).2.2 ≤ A * (8190 * A * G ^ 2) := h2
          _ = 8190 * (A * G) ^ 2 := by ring
      have h3 : (A * G) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hAG_le_N 2
      exact le_trans h1 (Nat.mul_le_mul_left 8190 h3)
    have hlcm_hi : Nat.lcm (mkTriple b).1 (Nat.lcm (mkTriple b).2.1 (mkTriple b).2.2) ≤ 20000000 * N ^ 3 :=
      le_trans hid.2.2.2.2.2.2.2.1 (Nat.mul_le_mul_left 20000000 (Nat.pow_le_pow_left hAG_le_N 3))
    have hlo_box : b * (65 * G) ≤ (mkTriple b).1 := by
      have : 65 * G * b = b * (65 * G) := by ring
      omega
    have hhi_box : (mkTriple b).2.2 < (b + 2) * (65 * G) := by
      have hz_eq : (mkTriple b).2.2 = (mkTriple b).1 + u.2 + g2Val (aVal A u.1.1) (cVal A u.1.2) u.2 := by
        change tripleZ (aVal A u.1.1) (cVal A u.1.2) u.2 = _
        rw [hid.2.2.1, hid.2.1]
      have hsum : u.2 + g2Val (aVal A u.1.1) (cVal A u.1.2) u.2 ≤ 65 * G := hid.2.2.2.2.2.1
      have hmul : (b + 2) * (65 * G) = 65 * G * b + 65 * G + 65 * G := by ring
      omega
    exact ⟨hlt1, hlt2, hAx_lo, hAz_hi, hlcm_hi, hlo_box, hhi_box⟩
  have hdisj_b : ∀ b1 ∈ B_sel, ∀ b2 ∈ B_sel, b1 < b2 → (mkTriple b1).2.2 < (mkTriple b2).1 := by
    intro b1 hb1 b2 hb2 hlt
    have hgap : b1 + 2 ≤ b2 := hB_sel_gap b1 hb1 b2 hb2 hlt
    have hp1 := hrep_props b1 hb1
    have hp2 := hrep_props b2 hb2
    have hmul : (b1 + 2) * (65 * G) ≤ b2 * (65 * G) := Nat.mul_le_mul_right _ hgap
    omega
  have hinj_mk : Set.InjOn mkTriple (B_sel : Set ℕ) := by
    intro b1 hb1 b2 hb2 heq
    rcases lt_trichotomy b1 b2 with hlt | h | hgt
    · have h1 := hdisj_b b1 hb1 b2 hb2 hlt
      have hp1 := hrep_props b1 hb1
      rw [heq] at h1 hp1
      omega
    · exact h
    · have h1 := hdisj_b b2 hb2 b1 hb1 hgt
      have hp2 := hrep_props b2 hb2
      rw [← heq] at h1 hp2
      omega
  refine ⟨B_sel.image mkTriple, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj_mk]
    exact hB_sel_card
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    have hp := hrep_props b hb
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  · intro t1 ht1 t2 ht2 hne
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp ht2
    have hb_ne : b1 ≠ b2 := fun h => hne (congrArg mkTriple h)
    rcases lt_or_gt_of_ne hb_ne with hlt | hgt
    · exact Or.inl (hdisj_b b1 hb1 b2 hb2 hlt)
    · exact Or.inr (hdisj_b b2 hb2 b1 hb1 hgt)

/-! #### Module 2.5: Multi-scale block and infinite sequence assembly -/

private lemma multi_scale_block {N : ℕ} (hN_pos : 0 < N) (hlog_ge : 1000 ≤ Nat.log 2 N) :
    ∃ Tr : Finset (ℕ × ℕ × ℕ),
      ((Nat.log 2 N : ℝ) / 250) * ((N : ℝ) / 600000000) ≤ (Tr.card : ℝ) ∧
      (∀ t ∈ Tr, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        200 * N ≤ t.1 ∧ t.2.2 ≤ 8190 * N ^ 2 ∧
        Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ≤ 20000000 * N ^ 3) ∧
      (∀ t1 ∈ Tr, ∀ t2 ∈ Tr, t1 ≠ t2 → t1.2.2 < t2.1 ∨ t2.2.2 < t1.1) := by
  classical
  set J := Finset.Ico 5 (Nat.log 2 N / 98)
  have hscale : ∀ j ∈ J, 2 ^ 35 ≤ 2 ^ (7 * j) ∧ (2 ^ (7 * j)) ^ 14 ≤ N := by
    intro j hj
    have hjb := Finset.mem_Ico.mp hj
    constructor
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · have h1 : (2 ^ (7 * j)) ^ 14 = 2 ^ (98 * j) := by rw [← pow_mul]; ring_nf
      rw [h1]
      have h2 : 98 * j ≤ Nat.log 2 N := by omega
      exact le_trans (Nat.pow_le_pow_right (by decide) h2) (Nat.pow_log_le_self 2 hN_pos.ne')
  let TrJ : ℕ → Finset (ℕ × ℕ × ℕ) := fun j =>
    if h : j ∈ J then
      Classical.choose (single_scale_triples (hscale j h).1 (hscale j h).2)
    else ∅
  have hTrJ_spec : ∀ j (hj : j ∈ J),
      (N : ℝ) / 600000000 ≤ ((TrJ j).card : ℝ) ∧
      (∀ t ∈ TrJ j, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        200 * N ^ 2 ≤ 2 ^ (7 * j) * t.1 ∧ 2 ^ (7 * j) * t.2.2 ≤ 8190 * N ^ 2 ∧
        Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ≤ 20000000 * N ^ 3) ∧
      (∀ t1 ∈ TrJ j, ∀ t2 ∈ TrJ j, t1 ≠ t2 → t1.2.2 < t2.1 ∨ t2.2.2 < t1.1) := by
    intro j hj
    simp only [TrJ, hj, ↓reduceDIte]
    exact Classical.choose_spec (single_scale_triples (hscale j hj).1 (hscale j hj).2)
  have hcross : ∀ j1 ∈ J, ∀ j2 ∈ J, j1 < j2 →
      ∀ t1 ∈ TrJ j1, ∀ t2 ∈ TrJ j2, t2.2.2 < t1.1 := by
    intro j1 hj1 j2 hj2 hlt t1 ht1 t2 ht2
    have hp1 := (hTrJ_spec j1 hj1).2.1 t1 ht1
    have hp2 := (hTrJ_spec j2 hj2).2.1 t2 ht2
    have hpow : 128 * 2 ^ (7 * j1) ≤ 2 ^ (7 * j2) := by
      have h1 : 128 * 2 ^ (7 * j1) = 2 ^ (7 * j1 + 7) := by
        rw [pow_add]; ring
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 128 * 2 ^ (7 * j1) * t2.2.2 ≤ 8190 * N ^ 2 :=
      le_trans (Nat.mul_le_mul_right _ hpow) hp2.2.2.2.1
    have h2 : 8190 * N ^ 2 < 25600 * N ^ 2 := by
      have : 0 < N ^ 2 := pow_pos hN_pos 2
      omega
    have h3 : 25600 * N ^ 2 ≤ 128 * 2 ^ (7 * j1) * t1.1 := by
      calc 25600 * N ^ 2 = 128 * (200 * N ^ 2) := by ring
        _ ≤ 128 * (2 ^ (7 * j1) * t1.1) := Nat.mul_le_mul_left 128 hp1.2.2.1
        _ = 128 * 2 ^ (7 * j1) * t1.1 := by ring
    have hlt_mul : (128 * 2 ^ (7 * j1)) * t2.2.2 < (128 * 2 ^ (7 * j1)) * t1.1 := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hdisj_J : Set.PairwiseDisjoint (J : Set ℕ) TrJ := by
    intro j1 hj1 j2 hj2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hcross j1 hj1 j2 hj2 hlt t ht1 t ht2
      have hp := (hTrJ_spec j1 hj1).2.1 t ht1
      omega
    · have h1 := hcross j2 hj2 j1 hj1 hgt t ht2 t ht1
      have hp := (hTrJ_spec j1 hj1).2.1 t ht1
      omega
  refine ⟨J.biUnion TrJ, ?_, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj_J]
    have hsum : ∑ j ∈ J, ((TrJ j).card : ℝ) ≥ (J.card : ℝ) * ((N : ℝ) / 600000000) := by
      have h1 : ∑ _j ∈ J, ((N : ℝ) / 600000000) ≤ ∑ j ∈ J, ((TrJ j).card : ℝ) :=
        Finset.sum_le_sum fun j hj => (hTrJ_spec j hj).1
      simpa using h1
    have hJ_card : (Nat.log 2 N : ℝ) / 250 ≤ (J.card : ℝ) := by
      have hJc : J.card = Nat.log 2 N / 98 - 5 := Nat.card_Ico 5 _
      have hnat : Nat.log 2 N ≤ 250 * J.card := by rw [hJc]; omega
      have hr : (Nat.log 2 N : ℝ) ≤ 250 * (J.card : ℝ) := by exact_mod_cast hnat
      linarith only [hr]
    have hcast : ((∑ j ∈ J, (TrJ j).card : ℕ) : ℝ) = ∑ j ∈ J, ((TrJ j).card : ℝ) := by push_cast; rfl
    rw [hcast]
    have hmul : ((Nat.log 2 N : ℝ) / 250) * ((N : ℝ) / 600000000) ≤
        (J.card : ℝ) * ((N : ℝ) / 600000000) :=
      mul_le_mul_of_nonneg_right hJ_card (by positivity)
    linarith only [hsum, hmul]
  · intro t ht
    obtain ⟨j, hj, htj⟩ := Finset.mem_biUnion.mp ht
    have hp := (hTrJ_spec j hj).2.1 t htj
    have hAj_le_N : 2 ^ (7 * j) ≤ N :=
      le_trans (Nat.le_self_pow (by decide : 14 ≠ 0) (2 ^ (7 * j))) (hscale j hj).2
    have hAj_pos : 1 ≤ 2 ^ (7 * j) := Nat.one_le_pow _ _ (by decide)
    have ht1_lo : 200 * N ≤ t.1 := by
      have h1 : N * (200 * N) ≤ N * t.1 := by
        calc N * (200 * N) = 200 * N ^ 2 := by ring
          _ ≤ 2 ^ (7 * j) * t.1 := hp.2.2.1
          _ ≤ N * t.1 := Nat.mul_le_mul_right t.1 hAj_le_N
      exact Nat.le_of_mul_le_mul_left h1 hN_pos
    have ht2_hi : t.2.2 ≤ 8190 * N ^ 2 := by
      have : t.2.2 ≤ 2 ^ (7 * j) * t.2.2 := Nat.le_mul_of_pos_left t.2.2 hAj_pos
      omega
    exact ⟨hp.1, hp.2.1, ht1_lo, ht2_hi, hp.2.2.2.2⟩
  · intro t1 ht1 t2 ht2 hne
    obtain ⟨j1, hj1, h1⟩ := Finset.mem_biUnion.mp ht1
    obtain ⟨j2, hj2, h2⟩ := Finset.mem_biUnion.mp ht2
    rcases lt_trichotomy j1 j2 with hlt | heq | hgt
    · exact Or.inr (hcross j1 hj1 j2 hj2 hlt t1 h1 t2 h2)
    · subst heq
      exact (hTrJ_spec j1 hj1).2.2 t1 h1 t2 h2 hne
    · exact Or.inl (hcross j2 hj2 j1 hj1 hgt t2 h2 t1 h1)

private def baseExp : ℕ := 1000

private def scaleSeq : ℕ → ℕ
  | 0 => 2 ^ baseExp
  | m + 1 => 10000 * (scaleSeq m) ^ 2

private lemma scaleSeq_ge (m : ℕ) : 2 ^ baseExp ≤ scaleSeq m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change 2 ^ baseExp ≤ 10000 * (scaleSeq m) ^ 2
    have h1 : scaleSeq m ≤ (scaleSeq m) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    have h2 : (scaleSeq m) ^ 2 ≤ 10000 * (scaleSeq m) ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
    exact le_trans ih (le_trans h1 h2)

private lemma scaleSeq_pos (m : ℕ) : 0 < scaleSeq m :=
  lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (scaleSeq_ge m)

private lemma scaleSeq_log_ge (m : ℕ) : 1000 ≤ Nat.log 2 (scaleSeq m) := by
  have h : baseExp ≤ Nat.log 2 (scaleSeq m) :=
    (Nat.le_log_iff_pow_le (by decide) (scaleSeq_pos m).ne').mpr (scaleSeq_ge m)
  exact h

private lemma scaleSeq_strictMono : StrictMono scaleSeq := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  change scaleSeq m < 10000 * (scaleSeq m) ^ 2
  have hpos : 0 < scaleSeq m := scaleSeq_pos m
  have h1 : scaleSeq m ≤ (scaleSeq m) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have h2 : 1 * (scaleSeq m) ^ 2 < 10000 * (scaleSeq m) ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hpos 2)
  rw [one_mul] at h2
  exact lt_of_le_of_lt h1 h2

private lemma scaleSeq_ge_id (m : ℕ) : m ≤ scaleSeq m :=
  scaleSeq_strictMono.id_le m

theorem erdos_873.variants.triple_lower_bound_infinitely_often :
    ∃ (a : ℕ → ℕ) (c : ℝ),
      0 < a 0 ∧ StrictMono a ∧ 0 < c ∧
        ∀ X₀ : ℝ, ∃ X > X₀,
          (c * X ^ (1 / 3 : ℝ) * Real.log X).toEReal ≤ (F a X 3 : EReal) := by
  classical
  let blk : ℕ → Finset (ℕ × ℕ × ℕ) := fun m =>
    Classical.choose (multi_scale_block (scaleSeq_pos m) (scaleSeq_log_ge m))
  have hblk_spec : ∀ m : ℕ,
      ((Nat.log 2 (scaleSeq m) : ℝ) / 250) * ((scaleSeq m : ℝ) / 600000000) ≤ ((blk m).card : ℝ) ∧
      (∀ t ∈ blk m, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        200 * scaleSeq m ≤ t.1 ∧ t.2.2 ≤ 8190 * (scaleSeq m) ^ 2 ∧
        Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) ≤ 20000000 * (scaleSeq m) ^ 3) ∧
      (∀ t1 ∈ blk m, ∀ t2 ∈ blk m, t1 ≠ t2 → t1.2.2 < t2.1 ∨ t2.2.2 < t1.1) := fun m =>
    Classical.choose_spec (multi_scale_block (scaleSeq_pos m) (scaleSeq_log_ge m))
  let S : Set ℕ := {w : ℕ | ∃ m : ℕ, ∃ t ∈ blk m, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2}
  have hblk_nonempty : ∀ m : ℕ, (blk m).Nonempty := by
    intro m
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcard := (hblk_spec m).1
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hcard
    have hN_pos : 0 < scaleSeq m := scaleSeq_pos m
    have hlog_ge : 1000 ≤ Nat.log 2 (scaleSeq m) := scaleSeq_log_ge m
    have hlog_r : (1 : ℝ) ≤ (Nat.log 2 (scaleSeq m) : ℝ) := by exact_mod_cast (show 1 ≤ Nat.log 2 (scaleSeq m) by omega)
    have hN_r : (1 : ℝ) ≤ (scaleSeq m : ℝ) := by exact_mod_cast (show 1 ≤ scaleSeq m by omega)
    have hpos : (0 : ℝ) < ((Nat.log 2 (scaleSeq m) : ℝ) / 250) * ((scaleSeq m : ℝ) / 600000000) := by
      positivity
    linarith only [hcard, hpos]
  have hS_inf : S.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨t, ht⟩ := hblk_nonempty (n + 1)
    have hp := (hblk_spec (n + 1)).2.1 t ht
    refine ⟨t.1, ⟨n + 1, t, ht, Or.inl rfl⟩, ?_⟩
    have := scaleSeq_ge_id (n + 1)
    omega
  let a : ℕ → ℕ := Nat.nth (· ∈ S)
  have ha_mono : StrictMono a := Nat.nth_strictMono hS_inf
  have ha0 : 0 < a 0 := by
    have hmem : a 0 ∈ S := Nat.nth_mem_of_infinite hS_inf 0
    obtain ⟨m, t, ht, hcases⟩ := hmem
    have hp := (hblk_spec m).2.1 t ht
    have hpos : 0 < scaleSeq m := scaleSeq_pos m
    rcases hcases with h | h | h <;> rw [h] <;> omega
  -- Consecutiveness of every triple t ∈ blk m in sequence a
  have hno_between : ∀ m : ℕ, ∀ t ∈ blk m, ∀ w ∈ S, w ≤ t.1 ∨ w = t.2.1 ∨ t.2.2 ≤ w := by
    intro m t ht w hw
    obtain ⟨m', t', ht', hcases⟩ := hw
    have hp := (hblk_spec m).2.1 t ht
    have hp' := (hblk_spec m').2.1 t' ht'
    rcases lt_trichotomy m' m with hlt | heq | hgt
    · left
      have hstep : scaleSeq (m' + 1) ≤ scaleSeq m := scaleSeq_strictMono.monotone hlt
      have hdef : scaleSeq (m' + 1) = 10000 * (scaleSeq m') ^ 2 := rfl
      have hw_le : w ≤ t'.2.2 := by rcases hcases with rfl | rfl | rfl <;> omega
      omega
    · subst m'
      by_cases htt : t' = t
      · subst t'
        rcases hcases with rfl | rfl | rfl
        · exact Or.inl le_rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr le_rfl)
      · rcases (hblk_spec m).2.2 t ht t' ht' (Ne.symm htt) with h1 | h2
        · right; right
          have hw_ge : t'.1 ≤ w := by rcases hcases with rfl | rfl | rfl <;> omega
          omega
        · left
          have hw_le : w ≤ t'.2.2 := by rcases hcases with rfl | rfl | rfl <;> omega
          omega
    · right; right
      have hstep : scaleSeq (m + 1) ≤ scaleSeq m' := scaleSeq_strictMono.monotone hgt
      have hdef : scaleSeq (m + 1) = 10000 * (scaleSeq m) ^ 2 := rfl
      have hw_ge : t'.1 ≤ w := by rcases hcases with rfl | rfl | rfl <;> omega
      omega
  have htriple_consec : ∀ m : ℕ, ∀ t ∈ blk m,
      let i := Nat.count (· ∈ S) t.1
      a i = t.1 ∧ a (i + 1) = t.2.1 ∧ a (i + 2) = t.2.2 := by
    intro m t ht
    have hp := (hblk_spec m).2.1 t ht
    have ht1S : t.1 ∈ S := ⟨m, t, ht, Or.inl rfl⟩
    have ht2S : t.2.1 ∈ S := ⟨m, t, ht, Or.inr (Or.inl rfl)⟩
    have ht3S : t.2.2 ∈ S := ⟨m, t, ht, Or.inr (Or.inr rfl)⟩
    set i := Nat.count (· ∈ S) t.1
    have hai : a i = t.1 := Nat.nth_count ht1S
    have hai1 : a (i + 1) = t.2.1 := by
      set j := Nat.count (· ∈ S) t.2.1
      have haj : a j = t.2.1 := Nat.nth_count ht2S
      have hij : i < j := by
        by_contra hle
        have : a j ≤ a i := ha_mono.monotone (by omega)
        omega
      have hle1 : a (i + 1) ≤ a j := ha_mono.monotone (by omega)
      have hgt1 : a i < a (i + 1) := ha_mono (Nat.lt_add_one i)
      have hmem1 : a (i + 1) ∈ S := Nat.nth_mem_of_infinite hS_inf (i + 1)
      rcases hno_between m t ht (a (i + 1)) hmem1 with h1 | h2 | h3 <;> omega
    have hai2 : a (i + 2) = t.2.2 := by
      set j := Nat.count (· ∈ S) t.2.2
      have haj : a j = t.2.2 := Nat.nth_count ht3S
      have hij : i + 1 < j := by
        by_contra hle
        have : a j ≤ a (i + 1) := ha_mono.monotone (by omega)
        omega
      have hle2 : a (i + 2) ≤ a j := ha_mono.monotone (by omega)
      have hgt2 : a (i + 1) < a (i + 2) := ha_mono (Nat.lt_add_one (i + 1))
      have hmem2 : a (i + 2) ∈ S := Nat.nth_mem_of_infinite hS_inf (i + 2)
      rcases hno_between m t ht (a (i + 2)) hmem2 with h1 | h2 | h3 <;> omega
    exact ⟨hai, hai1, hai2⟩
  refine ⟨a, (1 : ℝ) / (10 : ℝ) ^ 16, ha0, ha_mono, by positivity, fun X₀ => ?_⟩
  set m := Nat.ceil (max X₀ 0) + 1
  set N := scaleSeq m
  set X : ℝ := (20000001 : ℝ) * (N : ℝ) ^ 3
  have hN_pos : 0 < N := scaleSeq_pos m
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hX_gt : X₀ < X := by
    have hm_gt : X₀ < (m : ℝ) := by
      have h1 : X₀ ≤ max X₀ 0 := le_max_left _ _
      have h2 : max X₀ 0 ≤ (Nat.ceil (max X₀ 0) : ℝ) := Nat.le_ceil _
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith only [h1, h2]
    have hNm : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast scaleSeq_ge_id m
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1]
    have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith only [hN1, hN2]
    simp only [X]
    nlinarith only [hm_gt, hNm, hN3, hN_rpos]
  refine ⟨X, hX_gt, ?_⟩
  -- Lower bound F a X 3 ≥ (blk m).card
  set idxSet : Finset ℕ := (blk m).image (fun t => Nat.count (· ∈ S) t.1)
  have hinj_cnt : Set.InjOn (fun t : ℕ × ℕ × ℕ => Nat.count (· ∈ S) t.1) (blk m : Set (ℕ × ℕ × ℕ)) := by
    intro t1 ht1 t2 ht2 hcnt
    have hc1 := htriple_consec m t1 ht1
    have hc2 := htriple_consec m t2 ht2
    have hx_eq : t1.1 = t2.1 := by
      dsimp only at hcnt hc1 hc2
      rw [← hc1.1, ← hc2.1, hcnt]
    by_contra hne
    rcases (hblk_spec m).2.2 t1 ht1 t2 ht2 hne with h1 | h2
    · have hp1 := (hblk_spec m).2.1 t1 ht1; omega
    · have hp2 := (hblk_spec m).2.1 t2 ht2; omega
  have hsub_good : (idxSet : Set ℕ) ⊆
      {i : ℕ | (((Finset.range 3).lcm (fun k => a (i + k)) : ℕ) : ℝ) < X} := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
    have hc := htriple_consec m t ht
    have hp := (hblk_spec m).2.1 t ht
    simp only [Set.mem_ofPred_eq]
    rw [lcm_range_three]
    dsimp only at hc
    rw [hc.1, hc.2.1, hc.2.2]
    have hlcm_r : ((Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) : ℕ) : ℝ) ≤ (20000000 : ℝ) * (N : ℝ) ^ 3 := by
      exact_mod_cast hp.2.2.2.2
    simp only [X]
    have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hN_rpos 3
    linarith only [hlcm_r, hN3_pos]
  have hF_ge : ((blk m).card : ℕ∞) ≤ F a X 3 := by
    unfold F
    calc ((blk m).card : ℕ∞) = (idxSet.card : ℕ∞) := by
          rw [Finset.card_image_of_injOn hinj_cnt]
      _ = (idxSet : Set ℕ).encard := (Set.encard_coe_eq_coe_finsetCard idxSet).symm
      _ ≤ _ := Set.encard_le_encard hsub_good
  -- Compare (1 / 10^16) * X^(1/3) * log X with (blk m).card
  have hX_pos : (0 : ℝ) < X := by positivity
  have hX13_le : X ^ (1 / 3 : ℝ) ≤ 300 * (N : ℝ) := by
    have h3 : X ≤ (300 * (N : ℝ)) ^ 3 := by
      have : (300 * (N : ℝ)) ^ 3 = 27000000 * (N : ℝ) ^ 3 := by ring
      simp only [X]
      nlinarith only [this, pow_pos hN_rpos 3]
    have hr := Real.rpow_le_rpow (le_of_lt hX_pos) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hcube : ((300 * (N : ℝ)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 300 * (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hcube] at hr
    exact hr
  have hlogN_ge : 1000 ≤ Nat.log 2 N := scaleSeq_log_ge m
  have hlogX_le : Real.log X ≤ 4 * (Nat.log 2 N : ℝ) := by
    have hN_lt_pow : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
    have hX_le_pow : X ≤ (2 : ℝ) ^ (3 * Nat.log 2 N + 28) := by
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast le_of_lt hN_lt_pow
      have h2 : (N : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have h3 : (20000001 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
      have h4 : (2 : ℝ) ^ (25 : ℕ) * ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ 3 =
          (2 : ℝ) ^ (3 * Nat.log 2 N + 28) := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      simp only [X]
      nlinarith only [h2, h3, h4, pow_pos hN_rpos 3, show (0 : ℝ) ≤ ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ 3 by positivity]
    have hlog_le : Real.log X ≤ Real.log ((2 : ℝ) ^ (3 * Nat.log 2 N + 28)) :=
      Real.log_le_log hX_pos hX_le_pow
    rw [Real.log_pow] at hlog_le
    have hlog2_lt1 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith only [this]
    have hlogN_r : (1000 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hlogN_ge
    push_cast at hlog_le
    nlinarith only [hlog_le, hlog2_lt1, hlogN_r]
  have hreal_bound : (1 : ℝ) / (10 : ℝ) ^ 16 * X ^ (1 / 3 : ℝ) * Real.log X ≤ ((blk m).card : ℝ) := by
    have hX13_nn : 0 ≤ X ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hX_pos) _
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
      simp only [X]; linarith only [hN3])
    have hprod : X ^ (1 / 3 : ℝ) * Real.log X ≤ (300 * (N : ℝ)) * (4 * (Nat.log 2 N : ℝ)) :=
      mul_le_mul hX13_le hlogX_le hlogX_nn (by positivity)
    have hblk_lo := (hblk_spec m).1
    have hconst : (1 : ℝ) / (10 : ℝ) ^ 16 * ((300 * (N : ℝ)) * (4 * (Nat.log 2 N : ℝ))) ≤
        ((Nat.log 2 N : ℝ) / 250) * ((N : ℝ) / 600000000) := by
      have hnn : 0 ≤ (N : ℝ) * (Nat.log 2 N : ℝ) := by positivity
      have h1 : (1 : ℝ) / (10 : ℝ) ^ 16 * ((300 * (N : ℝ)) * (4 * (Nat.log 2 N : ℝ))) =
          ((1200 : ℝ) / (10 : ℝ) ^ 16) * ((N : ℝ) * (Nat.log 2 N : ℝ)) := by ring
      have h2 : ((Nat.log 2 N : ℝ) / 250) * ((N : ℝ) / 600000000) =
          ((1 : ℝ) / 150000000000) * ((N : ℝ) * (Nat.log 2 N : ℝ)) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (by norm_num) hnn
    have hmul_c : (1 : ℝ) / (10 : ℝ) ^ 16 * (X ^ (1 / 3 : ℝ) * Real.log X) ≤
        (1 : ℝ) / (10 : ℝ) ^ 16 * ((300 * (N : ℝ)) * (4 * (Nat.log 2 N : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    linarith only [hmul_c, hconst, hblk_lo,
      show (1 : ℝ) / (10 : ℝ) ^ 16 * X ^ (1 / 3 : ℝ) * Real.log X =
        (1 : ℝ) / (10 : ℝ) ^ 16 * (X ^ (1 / 3 : ℝ) * Real.log X) by ring]
  have hcoe_le : (((1 : ℝ) / (10 : ℝ) ^ 16 * X ^ (1 / 3 : ℝ) * Real.log X).toEReal) ≤
      (((blk m).card : ℕ) : EReal) := by
    rw [← EReal.coe_natCast]
    exact EReal.coe_le_coe_iff.mpr hreal_bound
  have hF_ereal : (((blk m).card : ℕ) : EReal) ≤ (F a X 3 : EReal) := by
    cases hF : F a X 3 with
    | top =>
      change (((blk m).card : ℕ) : EReal) ≤ (⊤ : EReal)
      exact le_top
    | coe n =>
      rw [hF] at hF_ge
      have hn : (blk m).card ≤ n := Nat.cast_le.mp hF_ge
      change (((blk m).card : ℕ) : EReal) ≤ ((n : ℕ) : EReal)
      exact Nat.cast_le.mpr hn
  exact le_trans hcoe_le hF_ereal

end Erdos873
