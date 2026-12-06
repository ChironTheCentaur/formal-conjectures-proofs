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
public import FormalConjecturesProofs.Erdos995FC

set_option autoImplicit false

@[expose] public section

open Set MeasureTheory Filter

namespace Erdos997

/--
Call $x_1,x_2,\ldots \in (0,1)$ well-distributed if, for every $\epsilon>0$, if $k$ is
sufficiently large then, for all $n>0$ and intervals $I\subseteq [0,1]$,
$\lvert \# \{ n < m\leq n+k : x_m\in I\} - \lvert I\rvert k\rvert < \epsilon k.$

The notion of a well-distributed sequence was introduced by Hlawka and Petersen [Hl55].
-/
def IsWellDistributed (x : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ n : ℕ,
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
    letI I := Ico a b
    let count := (Finset.Ioc n (n + k)).filter (fun m ↦ x m ∈ I)
    abs ((count.card : ℝ) - (b - a) * k) < ε * k

/-! ### Part 1: Lacunary Sequences (`erdos_997.variants.lacunary`) -/

private lemma exists_pow_ge_sixteen_mul (c : ℝ) (hc : 1 < c) :
    ∃ D : ℕ, 1 ≤ D ∧ (16 * D : ℝ) ≤ c ^ D := by
  set δ : ℝ := c - 1
  have hδ : 0 < δ := sub_pos.mpr hc
  set D : ℕ := max 2 (Nat.ceil (32 / δ ^ 2) + 1)
  refine ⟨D, by omega, ?_⟩
  have hD2 : 2 ≤ D := le_max_left _ _
  have hD_ceil : (Nat.ceil (32 / δ ^ 2) : ℝ) + 1 ≤ (D : ℝ) := by
    have hle : Nat.ceil (32 / δ ^ 2) + 1 ≤ D := le_max_right 2 _
    have hle' : ((Nat.ceil (32 / δ ^ 2) + 1 : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hle
    simpa [Nat.cast_add, Nat.cast_one] using hle'
  have hD_sub : 32 / δ ^ 2 ≤ (D : ℝ) - 1 := by
    have h1 : 32 / δ ^ 2 ≤ (Nat.ceil (32 / δ ^ 2) : ℝ) := Nat.le_ceil _
    linarith
  have hbinom : ((D.choose 2 : ℕ) : ℝ) * δ ^ 2 ≤ (δ + 1) ^ D := by
    rw [add_pow]
    have hmem : 2 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun m ↦ δ ^ m * (1 : ℝ) ^ (D - m) * (D.choose m : ℝ))
      (fun m _ ↦ by positivity) hmem
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle
  have hchoose2 : ((D.choose 2 : ℕ) : ℝ) = (D : ℝ) * ((D : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have h2dvd : 2 ∣ D * (D - 1) := Nat.even_mul_pred_self D |>.two_dvd
    have hcast : ((D * (D - 1) / 2 : ℕ) : ℝ) * 2 = ((D * (D - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel h2dvd
    have hD1 : 1 ≤ D := by omega
    have hsub : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hD1
    rw [Nat.cast_mul, hsub] at hcast
    linarith
  have hc_eq : δ + 1 = c := by ring
  rw [hc_eq] at hbinom
  rw [hchoose2] at hbinom
  have hD_pos : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hmul : 16 * (D : ℝ) ≤ (D : ℝ) * ((D : ℝ) - 1) / 2 * δ ^ 2 := by
    have h1 : 32 ≤ ((D : ℝ) - 1) * δ ^ 2 := (div_le_iff₀ (pow_pos hδ 2)).mp hD_sub
    nlinarith
  exact hmul.trans hbinom

private lemma lacunary_geom_step {n : ℕ → ℕ} {c : ℝ} {N₀ : ℕ} (hc : 1 < c)
    (hstep : ∀ k ≥ N₀, c * (n k : ℝ) < (n (k + 1) : ℝ)) :
    ∀ d k, N₀ ≤ k → c ^ d * (n k : ℝ) ≤ (n (k + d) : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro k _
    simp
  | succ d ih =>
    intro k hk
    have h1 := ih k hk
    have h2 := hstep (k + d) (by omega)
    have hc_pos : 0 < c := by linarith
    have h3 : c * (c ^ d * (n k : ℝ)) ≤ c * (n (k + d) : ℝ) :=
      mul_le_mul_of_nonneg_left h1 hc_pos.le
    calc
      c ^ (d + 1) * (n k : ℝ) = c * (c ^ d * (n k : ℝ)) := by ring
      _ ≤ c * (n (k + d) : ℝ) := h3
      _ ≤ (n (k + d + 1) : ℝ) := h2.le
      _ = (n (k + (d + 1)) : ℝ) := by ring_nf

private lemma lacunary_pos_of_ge {n : ℕ → ℕ} {c : ℝ} {N₀ : ℕ} (hc : 0 < c)
    (hstep : ∀ k ≥ N₀, c * (n k : ℝ) < (n (k + 1) : ℝ)) :
    ∀ k ≥ N₀ + 1, 1 ≤ n k := by
  intro k hk
  have h1 : c * (n (k - 1) : ℝ) < (n ((k - 1) + 1) : ℝ) := hstep (k - 1) (by omega)
  have hk_eq : (k - 1) + 1 = k := by omega
  rw [hk_eq] at h1
  have hnonneg : (0 : ℝ) ≤ c * (n (k - 1) : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg _)
  have hpos : (0 : ℝ) < (n k : ℝ) := lt_of_le_of_lt hnonneg h1
  exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)

private lemma fract_mem_Ico_of_mem {u D : ℕ} {m : ℤ} {α : ℝ} (hu : 1 ≤ u) (hD : 1 ≤ D)
    (hα : α ∈ Ico ((m : ℝ) / (u : ℝ)) (((m : ℝ) + 1 / (4 * (D : ℝ))) / (u : ℝ))) :
    Int.fract (α * (u : ℝ)) ∈ Ico (0 : ℝ) (1 / (4 * (D : ℝ))) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (m : ℝ) ≤ α * (u : ℝ) := (div_le_iff₀ hu_pos).mp hα.1
  have h2 : α * (u : ℝ) < (m : ℝ) + 1 / (4 * (D : ℝ)) := (lt_div_iff₀ hu_pos).mp hα.2
  have hfrac_lt : 1 / (4 * (D : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
    linarith
  have hfl : ⌊α * (u : ℝ)⌋ = m := Int.floor_eq_iff.mpr ⟨h1, by linarith⟩
  rw [Int.fract, hfl]
  exact ⟨by linarith, by linarith⟩

private lemma one_step_subintervals (D u : ℕ) (hD : 1 ≤ D) (hu : 1 ≤ u) (a b : ℝ)
    (hL : 4 ≤ (u : ℝ) * (b - a)) :
    let δ : ℝ := 1 / (4 * (D : ℝ) * (u : ℝ))
    ∃ L : Finset ℝ,
      (∀ x ∈ L, Ico x (x + δ) ⊆ Ioo a b) ∧
      (∀ x ∈ L, ∀ α ∈ Ico x (x + δ), Int.fract (α * (u : ℝ)) ∈ Ico (0 : ℝ) (1 / (4 * (D : ℝ)))) ∧
      (L : Set ℝ).PairwiseDisjoint (fun x ↦ Ico x (x + δ)) ∧
      (1 / (8 * (D : ℝ))) * (b - a) ≤ (L.card : ℝ) * δ := by
  intro δ
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  set m₀ : ℤ := ⌊(u : ℝ) * a⌋ + 1
  set m₁ : ℤ := ⌊(u : ℝ) * b⌋
  set f : ℤ → ℝ := fun m ↦ (m : ℝ) / (u : ℝ)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : (x : ℝ) = (y : ℝ) := by
      have := congrArg (· * (u : ℝ)) hxy
      simpa [f, div_mul_cancel₀ _ hu_pos.ne'] using this
    exact Int.cast_injective h1
  set L : Finset ℝ := (Finset.Ico m₀ m₁).image f
  have hδ_eq : ∀ m : ℤ, f m + δ = ((m : ℝ) + 1 / (4 * (D : ℝ))) / (u : ℝ) := by
    intro m
    simp only [f, δ]
    field_simp
  have hfrac_lt : 1 / (4 * (D : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
    linarith
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rw [Finset.mem_Ico] at hm
    intro α hα
    rw [hδ_eq] at hα
    have hma : (u : ℝ) * a < (m : ℝ) := by
      have h1 : (u : ℝ) * a < (⌊(u : ℝ) * a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : (m₀ : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hm.1
      have h3 : (m₀ : ℝ) = (⌊(u : ℝ) * a⌋ : ℝ) + 1 := by simp [m₀]
      linarith
    have hmb : (m : ℝ) + 1 / (4 * (D : ℝ)) < (u : ℝ) * b := by
      have h1 : (m : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm.2
      have h2 : (m₁ : ℝ) ≤ (u : ℝ) * b := Int.floor_le _
      linarith
    constructor
    · have : a < f m := by
        rw [lt_div_iff₀ hu_pos]
        linarith
      exact lt_of_lt_of_le this hα.1
    · have : ((m : ℝ) + 1 / (4 * (D : ℝ))) / (u : ℝ) < b := by
        rw [div_lt_iff₀ hu_pos]
        linarith
      exact lt_trans hα.2 this
  · intro x hx α hα
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    rw [hδ_eq] at hα
    exact fract_mem_Ico_of_mem hu hD hα
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨mx, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨my, _, rfl⟩
    have hm_ne : mx ≠ my := fun h ↦ hxy (congrArg f h)
    rw [Function.onFun, Set.disjoint_left]
    intro α hαx hαy
    rw [hδ_eq] at hαx hαy
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have h1 : (mx : ℝ) + 1 ≤ (my : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have h2 : ((mx : ℝ) + 1 / (4 * (D : ℝ))) / (u : ℝ) < (my : ℝ) / (u : ℝ) := by
        apply div_lt_div_of_pos_right _ hu_pos
        linarith
      linarith [hαx.2, hαy.1]
    · have h1 : (my : ℝ) + 1 ≤ (mx : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have h2 : ((my : ℝ) + 1 / (4 * (D : ℝ))) / (u : ℝ) < (mx : ℝ) / (u : ℝ) := by
        apply div_lt_div_of_pos_right _ hu_pos
        linarith
      linarith [hαy.2, hαx.1]
  · have hcard : L.card = (m₁ - m₀).toNat := by
      rw [Finset.card_image_of_injective _ hf_inj, Int.card_Ico]
    have hm_diff_real : ((u : ℝ) * (b - a)) / 2 ≤ (m₁ - m₀ : ℤ) := by
      have h1 : (m₀ : ℝ) ≤ (u : ℝ) * a + 1 := by
        have : (⌊(u : ℝ) * a⌋ : ℝ) ≤ (u : ℝ) * a := Int.floor_le _
        simp only [m₀, Int.cast_add, Int.cast_one]
        linarith
      have h2 : (u : ℝ) * b - 1 < (m₁ : ℝ) := by
        have : (u : ℝ) * b < (⌊(u : ℝ) * b⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        simp only [m₁]
        linarith
      rw [Int.cast_sub]
      linarith
    have hm_nonneg : 0 ≤ m₁ - m₀ := by
      have : (0 : ℝ) ≤ (m₁ - m₀ : ℤ) := by linarith
      exact_mod_cast this
    have hcard_real : ((u : ℝ) * (b - a)) / 2 ≤ (L.card : ℝ) := by
      have hcast : (((m₁ - m₀).toNat : ℕ) : ℝ) = ((m₁ - m₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hm_nonneg
      rw [hcard, hcast]
      exact hm_diff_real
    have hδ_pos : 0 < δ := by positivity
    have hmul : ((u : ℝ) * (b - a)) / 2 * δ ≤ (L.card : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hcard_real hδ_pos.le
    have hEq : ((u : ℝ) * (b - a)) / 2 * δ = (1 / (8 * (D : ℝ))) * (b - a) := by
      simp only [δ]
      field_simp
      ring
    linarith

private def lacunaryGoodSet (n : ℕ → ℕ) (D M : ℕ) : Set ℝ :=
  ⋃ r : ℕ, ⋂ j ∈ Finset.Icc 1 M,
    {α : ℝ | Int.fract (α * (n (r + D * j) : ℝ)) ∈ Ico (0 : ℝ) (1 / (4 * (D : ℝ)))}

private lemma measurableSet_lacunaryGoodSet (n : ℕ → ℕ) (D M : ℕ) :
    MeasurableSet (lacunaryGoodSet n D M) := by
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.biInter (Finset.countable_toSet _) fun j _ ↦ ?_
  exact measurableSet_Ico.preimage (measurable_fract.comp (measurable_id.mul_const _))

private lemma lacunaryGoodSet_interval_density {n : ℕ → ℕ} {c : ℝ} {N₀ D : ℕ}
    (hc : 1 < c) (hD : 1 ≤ D) (hD_pow : (16 * D : ℝ) ≤ c ^ D)
    (hstep : ∀ k ≥ N₀, c * (n k : ℝ) < (n (k + 1) : ℝ))
    (M : ℕ) (hM : 1 ≤ M) (x y : ℝ) (hxy : x < y) :
    ENNReal.ofReal ((1 / (8 * (D : ℝ))) ^ M) * volume (Ioo x y) ≤
      volume (lacunaryGoodSet n D M ∩ Ioo x y) := by
  have hc_pos : 0 < c := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  -- Pick r ≥ N₀ + 1 such that n (r + D) * (y - x) ≥ 4
  have hexists_r : ∃ r : ℕ, N₀ + 1 ≤ r ∧ 4 ≤ (n (r + D) : ℝ) * (y - x) := by
    have htend := Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hc) (4 / (y - x))
    rw [Filter.eventually_atTop] at htend
    obtain ⟨d, hd⟩ := htend
    have hd' : 4 / (y - x) ≤ c ^ d := hd d le_rfl
    refine ⟨N₀ + 1 + d, by omega, ?_⟩
    have hpos1 : (1 : ℝ) ≤ (n (N₀ + 1) : ℝ) := by
      exact_mod_cast lacunary_pos_of_ge hc_pos hstep (N₀ + 1) le_rfl
    have hgrow : c ^ (d + D) * (n (N₀ + 1) : ℝ) ≤ (n ((N₀ + 1) + (d + D)) : ℝ) :=
      lacunary_geom_step hc hstep (d + D) (N₀ + 1) (by omega)
    have hpow : c ^ d ≤ c ^ (d + D) := pow_le_pow_right₀ hc.le (by omega)
    have hge : 4 / (y - x) ≤ (n (N₀ + 1 + d + D) : ℝ) := by
      have heq : (N₀ + 1) + (d + D) = N₀ + 1 + d + D := by omega
      rw [heq] at hgrow
      nlinarith
    exact (div_le_iff₀ hyx_pos).mp hge
  obtain ⟨r, hr_ge, hr_len⟩ := hexists_r
  -- Inductively build left-endpoint Finsets L_m for 1 ≤ m ≤ M
  have hind : ∀ m : ℕ, 1 ≤ m →
      let δ : ℝ := 1 / (4 * (D : ℝ) * (n (r + D * m) : ℝ))
      ∃ L : Finset ℝ,
        (∀ a ∈ L, Ico a (a + δ) ⊆ Ioo x y) ∧
        (∀ a ∈ L, ∀ α ∈ Ico a (a + δ), ∀ j ∈ Finset.Icc 1 m,
          Int.fract (α * (n (r + D * j) : ℝ)) ∈ Ico (0 : ℝ) (1 / (4 * (D : ℝ)))) ∧
        (L : Set ℝ).PairwiseDisjoint (fun a ↦ Ico a (a + δ)) ∧
        (1 / (8 * (D : ℝ))) ^ m * (y - x) ≤ (L.card : ℝ) * δ := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, mul_one, pow_one]
        have hu : 1 ≤ n (r + D) := lacunary_pos_of_ge hc_pos hstep (r + D) (by omega)
        obtain ⟨L, hsub, hfract, hdisj, hlen⟩ :=
          one_step_subintervals D (n (r + D)) hD hu x y hr_len
        refine ⟨L, hsub, ?_, hdisj, hlen⟩
        intro a ha α hα j hj
        rw [Finset.mem_Icc] at hj
        have hj1 : j = 1 := by omega
        subst hj1
        simpa using hfract a ha α hα
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨L, hsub, hfract, hdisj, hlen⟩ := ih hm1
        set u := n (r + D * m)
        set u' := n (r + D * (m + 1))
        set δ : ℝ := 1 / (4 * (D : ℝ) * (u : ℝ))
        set δ' : ℝ := 1 / (4 * (D : ℝ) * (u' : ℝ))
        have hu : 1 ≤ u := lacunary_pos_of_ge hc_pos hstep (r + D * m) (by omega)
        have hu' : 1 ≤ u' := lacunary_pos_of_ge hc_pos hstep (r + D * (m + 1)) (by omega)
        have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
        have hratio : 4 ≤ (u' : ℝ) * ((0 + δ) - 0) := by
          have hgrow : c ^ D * (u : ℝ) ≤ (u' : ℝ) := by
            have heq : (r + D * m) + D = r + D * (m + 1) := by ring
            simpa [u, u', heq] using lacunary_geom_step hc hstep D (r + D * m) (by omega)
          have h16 : (16 * (D : ℝ)) * (u : ℝ) ≤ (u' : ℝ) :=
            (mul_le_mul_of_nonneg_right hD_pow hu_pos.le).trans hgrow
          simp only [zero_add, sub_zero, δ]
          have h4D : (0 : ℝ) < 4 * (D : ℝ) * (u : ℝ) := by positivity
          rw [mul_one_div, le_div_iff₀ h4D]
          linarith
        have hstep_a : ∀ a : ℝ, ∃ F : Finset ℝ,
            (∀ b ∈ F, Ico b (b + δ') ⊆ Ioo a (a + δ)) ∧
            (∀ b ∈ F, ∀ α ∈ Ico b (b + δ'),
              Int.fract (α * (u' : ℝ)) ∈ Ico (0 : ℝ) (1 / (4 * (D : ℝ)))) ∧
            (F : Set ℝ).PairwiseDisjoint (fun b ↦ Ico b (b + δ')) ∧
            (1 / (8 * (D : ℝ))) * δ ≤ (F.card : ℝ) * δ' := by
          intro a
          have hL' : 4 ≤ (u' : ℝ) * ((a + δ) - a) := by simpa using hratio
          simpa [δ'] using one_step_subintervals D u' hD hu' a (a + δ) hL'
        choose F hFsub hFfract hFdisj hFlen using hstep_a
        have hδ'_pos : 0 < δ' := by
          have : (0 : ℝ) < (u' : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hF_disj_sets : (L : Set ℝ).PairwiseDisjoint F := by
          intro a₁ ha₁ a₂ ha₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro b hb₁ hb₂
          have h1 : b ∈ Ioo a₁ (a₁ + δ) :=
            hFsub a₁ b hb₁ ⟨le_rfl, lt_add_of_pos_right b hδ'_pos⟩
          have h2 : b ∈ Ioo a₂ (a₂ + δ) :=
            hFsub a₂ b hb₂ ⟨le_rfl, lt_add_of_pos_right b hδ'_pos⟩
          exact Set.disjoint_left.mp (hdisj ha₁ ha₂ hne) ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩
        refine ⟨L.biUnion F, ?_, ?_, ?_, ?_⟩
        · intro b hb
          rcases Finset.mem_biUnion.mp hb with ⟨a, ha, hba⟩
          exact (hFsub a b hba).trans (Ioo_subset_Ico_self.trans (hsub a ha))
        · intro b hb α hα j hj
          rcases Finset.mem_biUnion.mp hb with ⟨a, ha, hba⟩
          rw [Finset.mem_Icc] at hj
          by_cases hjm : j ≤ m
          · have hα' : α ∈ Ico a (a + δ) := Ioo_subset_Ico_self (hFsub a b hba hα)
            exact hfract a ha α hα' j (Finset.mem_Icc.mpr ⟨hj.1, hjm⟩)
          · have hj_eq : j = m + 1 := by omega
            subst hj_eq
            exact hFfract a b hba α hα
        · intro b₁ hb₁ b₂ hb₂ hne
          rcases Finset.mem_biUnion.mp hb₁ with ⟨a₁, ha₁, hba₁⟩
          rcases Finset.mem_biUnion.mp hb₂ with ⟨a₂, ha₂, hba₂⟩
          by_cases ha_eq : a₁ = a₂
          · subst ha_eq
            exact hFdisj a₁ hba₁ hba₂ hne
          · have hd := hdisj ha₁ ha₂ ha_eq
            exact hd.mono (Ioo_subset_Ico_self.trans' (hFsub a₁ b₁ hba₁))
              (Ioo_subset_Ico_self.trans' (hFsub a₂ b₂ hba₂))
        · rw [Finset.card_biUnion (fun a₁ ha₁ a₂ ha₂ hne ↦ hF_disj_sets ha₁ ha₂ hne),
            Nat.cast_sum, Finset.sum_mul]
          calc
            (1 / (8 * (D : ℝ))) ^ (m + 1) * (y - x)
                = (1 / (8 * (D : ℝ))) * ((1 / (8 * (D : ℝ))) ^ m * (y - x)) := by ring
            _ ≤ (1 / (8 * (D : ℝ))) * ((L.card : ℝ) * δ) :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = ∑ _a ∈ L, (1 / (8 * (D : ℝ))) * δ := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ a ∈ L, ((F a).card : ℝ) * δ' :=
                Finset.sum_le_sum fun a _ ↦ hFlen a
  obtain ⟨L, hsub, hfract, hdisj, hlen⟩ := hind M hM
  set δ : ℝ := 1 / (4 * (D : ℝ) * (n (r + D * M) : ℝ))
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hUnion_sub : (⋃ a ∈ L, Ico a (a + δ)) ⊆ lacunaryGoodSet n D M ∩ Ioo x y := by
    intro α hα
    rcases Set.mem_iUnion₂.mp hα with ⟨a, ha, hαa⟩
    refine ⟨?_, hsub a ha hαa⟩
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iInter₂.mpr fun j hj ↦ hfract a ha α hαa j hj⟩
  have hmeas_union :
      volume (⋃ a ∈ L, Ico a (a + δ)) = ENNReal.ofReal ((L.card : ℝ) * δ) := by
    rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)]
    simp only [Real.volume_Ico, add_sub_cancel_left]
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  calc
    ENNReal.ofReal ((1 / (8 * (D : ℝ))) ^ M) * volume (Ioo x y)
        = ENNReal.ofReal ((1 / (8 * (D : ℝ))) ^ M * (y - x)) := by
          rw [Real.volume_Ioo, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((L.card : ℝ) * δ) := ENNReal.ofReal_le_ofReal hlen
    _ = volume (⋃ a ∈ L, Ico a (a + δ)) := hmeas_union.symm
    _ ≤ volume (lacunaryGoodSet n D M ∩ Ioo x y) := measure_mono hUnion_sub

private lemma volume_compl_eq_zero_of_interval_density {E : Set ℝ} {c₀ : ℝ}
    (hE : MeasurableSet E) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hdens : ∀ x y : ℝ, x < y → ENNReal.ofReal c₀ * volume (Ioo x y) ≤ volume (E ∩ Ioo x y)) :
    volume Eᶜ = 0 := by
  let v := Besicovitch.vitaliFamily (volume : Measure ℝ)
  have hae := v.ae_tendsto_measure_inter_div Eᶜ
  have hae_false : ∀ᵐ x ∂(volume.restrict Eᶜ), False := by
    filter_upwards [hae] with x hx
    have htend : Tendsto (fun r : ℝ ↦ volume (Eᶜ ∩ Metric.closedBall x r) /
        volume (Metric.closedBall x r)) (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
      hx.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x)
    have hbound : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0),
        volume (Eᶜ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) ≤
          ENNReal.ofReal (1 - c₀) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [Real.closedBall_eq_Icc]
      have hvol_ball : volume (Icc (x - r) (x + r)) = ENNReal.ofReal (2 * r) := by
        rw [Real.volume_Icc]; ring_nf
      have hvol_open : volume (Ioo (x - r) (x + r)) = ENNReal.ofReal (2 * r) := by
        rw [Real.volume_Ioo]; ring_nf
      have h2r_pos : 0 < 2 * r := by linarith
      have hvol_ne_zero : volume (Icc (x - r) (x + r)) ≠ 0 := by
        rw [hvol_ball]; exact (ENNReal.ofReal_pos.mpr h2r_pos).ne'
      have hvol_ne_top : volume (Icc (x - r) (x + r)) ≠ ⊤ := by
        rw [hvol_ball]; exact ENNReal.ofReal_ne_top
      have hE_ge : ENNReal.ofReal c₀ * ENNReal.ofReal (2 * r) ≤
          volume (E ∩ Icc (x - r) (x + r)) := by
        calc
          ENNReal.ofReal c₀ * ENNReal.ofReal (2 * r)
              = ENNReal.ofReal c₀ * volume (Ioo (x - r) (x + r)) := by rw [hvol_open]
          _ ≤ volume (E ∩ Ioo (x - r) (x + r)) := hdens (x - r) (x + r) (by linarith)
          _ ≤ volume (E ∩ Icc (x - r) (x + r)) :=
              measure_mono (Set.inter_subset_inter_right E Ioo_subset_Icc_self)
      have hadd : volume (Icc (x - r) (x + r) ∩ E) + volume (Icc (x - r) (x + r) \ E) =
          volume (Icc (x - r) (x + r)) :=
        MeasureTheory.measure_inter_add_sdiff (Icc (x - r) (x + r)) hE
      have hcompl_eq : Eᶜ ∩ Icc (x - r) (x + r) = Icc (x - r) (x + r) \ E := by
        ext t; simp [and_comm]
      have hEc_le : volume (Eᶜ ∩ Icc (x - r) (x + r)) ≤
          ENNReal.ofReal (1 - c₀) * ENNReal.ofReal (2 * r) := by
        rw [hcompl_eq]
        have h1 : ENNReal.ofReal c₀ * ENNReal.ofReal (2 * r) +
            volume (Icc (x - r) (x + r) \ E) ≤ ENNReal.ofReal (2 * r) := by
          calc
            ENNReal.ofReal c₀ * ENNReal.ofReal (2 * r) + volume (Icc (x - r) (x + r) \ E)
                ≤ volume (E ∩ Icc (x - r) (x + r)) + volume (Icc (x - r) (x + r) \ E) :=
                  add_le_add_left hE_ge _
            _ = volume (Icc (x - r) (x + r) ∩ E) + volume (Icc (x - r) (x + r) \ E) := by
                  rw [Set.inter_comm]
            _ = volume (Icc (x - r) (x + r)) := hadd
            _ = ENNReal.ofReal (2 * r) := hvol_ball
        have h2 : ENNReal.ofReal c₀ * ENNReal.ofReal (2 * r) +
            ENNReal.ofReal (1 - c₀) * ENNReal.ofReal (2 * r) = ENNReal.ofReal (2 * r) := by
          rw [← add_mul, ← ENNReal.ofReal_add hc₀_pos.le (sub_nonneg.mpr hc₀_le)]
          simp
        have h1' : ENNReal.ofReal c₀ * ENNReal.ofReal (2 * r) +
            volume (Icc (x - r) (x + r) \ E) ≤
            ENNReal.ofReal c₀ * ENNReal.ofReal (2 * r) +
            ENNReal.ofReal (1 - c₀) * ENNReal.ofReal (2 * r) := h1.trans_eq h2.symm
        exact (ENNReal.add_le_add_iff_left
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mp h1'
      rw [ENNReal.div_le_iff_le_mul (Or.inl hvol_ne_zero) (Or.inl hvol_ne_top), hvol_ball]
      exact hEc_le
    have hle : (1 : ENNReal) ≤ ENNReal.ofReal (1 - c₀) := le_of_tendsto htend hbound
    have hlt : ENNReal.ofReal (1 - c₀) < (1 : ENNReal) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    exact not_lt_of_ge hle hlt
  have hzero : volume.restrict Eᶜ = 0 := by
    rw [ae_iff] at hae_false
    simpa [Measure.restrict_apply_univ] using hae_false
  exact (Measure.restrict_eq_zero).mp hzero

/--
Erdős proved that, if $n_k$ is a lacunary sequence, then the sequence $\{ \alpha n_k\}$ is not
well-distributed for almost all $\alpha$.
-/
theorem erdos_997.variants.lacunary (n : ℕ → ℕ) (h : IsLacunary n) :
    ∀ᵐ α, ¬ IsWellDistributed (fun k ↦ Int.fract (α * (n k : ℝ))) := by
  rcases h with ⟨c, hc, hfreq⟩
  rw [Filter.eventually_atTop] at hfreq
  rcases hfreq with ⟨N₀, hstep⟩
  obtain ⟨D, hD, hD_pow⟩ := exists_pow_ge_sixteen_mul c hc
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hae_M : ∀ M : ℕ, 1 ≤ M → ∀ᵐ α : ℝ, α ∈ lacunaryGoodSet n D M := by
    intro M hM
    have hcompl : volume (lacunaryGoodSet n D M)ᶜ = 0 := by
      apply volume_compl_eq_zero_of_interval_density (c₀ := (1 / (8 * (D : ℝ))) ^ M)
        (measurableSet_lacunaryGoodSet n D M) (by positivity)
      · have h1 : 1 / (8 * (D : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
          linarith
        exact pow_le_one₀ (by positivity) h1
      · intro x y hxy
        exact lacunaryGoodSet_interval_density hc hD hD_pow hstep M hM x y hxy
    exact mem_ae_iff.mpr hcompl
  have hae_all : ∀ᵐ α : ℝ, ∀ M : ℕ, 1 ≤ M → α ∈ lacunaryGoodSet n D M := by
    rw [ae_all_iff]
    intro M
    by_cases hM : 1 ≤ M
    · filter_upwards [hae_M M hM] with α hα _
      exact hα
    · filter_upwards with α hM'
      exact absurd hM' hM
  filter_upwards [hae_all] with α hα hwd
  have hε : (0 : ℝ) < 1 / (2 * (D : ℝ)) := by positivity
  have hev := hwd (1 / (2 * (D : ℝ))) hε
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K₀, hK₀⟩
  set M : ℕ := K₀ + 1
  have hM1 : 1 ≤ M := by omega
  set k : ℕ := D * M
  have hk_ge : K₀ ≤ k := by
    calc
      K₀ ≤ M := by omega
      _ = 1 * M := (one_mul M).symm
      _ ≤ D * M := Nat.mul_le_mul_right M hD
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hα M hM1)
  have hbound := hK₀ k hk_ge r 0 (1 / (4 * (D : ℝ))) le_rfl (by positivity) (by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
    linarith)
  set count := (Finset.Ioc r (r + k)).filter
    (fun m ↦ Int.fract (α * (n m : ℝ)) ∈ Ico (0 : ℝ) (1 / (4 * (D : ℝ))))
  have hcard_ge : M ≤ count.card := by
    let f : ℕ → ℕ := fun j ↦ r + D * j
    have hfinj : Set.InjOn f (Finset.Icc 1 M) := by
      intro j₁ _ j₂ _ hEq
      have h1 : D * j₁ = D * j₂ := Nat.add_left_cancel hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hmaps : Set.MapsTo f (Finset.Icc 1 M) count := by
      intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
      · dsimp [f]
        have : 1 ≤ D * j := Nat.mul_pos (by omega) (by omega)
        omega
      · dsimp [f]
        have : D * j ≤ D * M := Nat.mul_le_mul_left D hj.2
        omega
      · exact Set.mem_iInter₂.mp hr j (Finset.mem_Icc.mpr hj)
    have hle := Finset.card_le_card_of_injOn f hmaps hfinj
    simpa using hle
  have hcard_real : (M : ℝ) ≤ (count.card : ℝ) := Nat.cast_le.mpr hcard_ge
  have hk_real : (k : ℝ) = (D : ℝ) * (M : ℝ) := by simp [k]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 / (4 * (D : ℝ)) - 0) * (k : ℝ) = (M : ℝ) / 4 := by
    rw [hk_real]; field_simp; ring
  have h2 : (1 / (2 * (D : ℝ))) * (k : ℝ) = (M : ℝ) / 2 := by
    rw [hk_real]; field_simp
  have hbound' : |(count.card : ℝ) - (1 / (4 * (D : ℝ)) - 0) * (k : ℝ)| <
      (1 / (2 * (D : ℝ))) * (k : ℝ) := hbound
  rw [h1, h2] at hbound'
  have hge : (3 / 4 : ℝ) * (M : ℝ) ≤ (count.card : ℝ) - (M : ℝ) / 4 := by linarith
  have hlt : (count.card : ℝ) - (M : ℝ) / 4 < (M : ℝ) / 2 := (abs_lt.mp hbound').2
  linarith

/-! ### Part 2a: Elementary Chebyshev Lower Bound and Selberg `s`-Tuple Upper-Bound Sieve -/

private lemma chebyshev_prime_count_lower (m : ℕ) (hm : 32 ≤ m) :
    (m : ℝ) / Real.log (2 * (m : ℝ)) ≤ (Nat.count Nat.Prime (2 * m + 1) : ℝ) := by
  have hm4 : 4 ≤ m := by omega
  have h4pow : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm4
  have hcb_ne : Nat.centralBinom m ≠ 0 := (Nat.centralBinom_pos m).ne'
  have h2m_ne : 2 * m ≠ 0 := by omega
  have hpf_sub : (Nat.centralBinom m).primeFactors ⊆ (Finset.range (2 * m + 1)).filter Nat.Prime := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : 0 < (Nat.centralBinom m).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mp hp |>.2.2 |> fun h ↦
        by simpa [Nat.support_factorization] using hp))
    have hle_log : (Nat.centralBinom m).factorization p ≤ Nat.log p (2 * m) :=
      Nat.factorization_choose_le_log
    have hlog_pos : 0 < Nat.log p (2 * m) := lt_of_lt_of_le hp_pos hle_log
    have hp_le : p ≤ 2 * m := by
      by_contra hgt
      have : Nat.log p (2 * m) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩
  have hcb_le : Nat.centralBinom m ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
    have hprod : ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p =
        Nat.centralBinom m := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hcb_ne
    calc
      Nat.centralBinom m
          = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p :=
            hprod.symm
      _ ≤ ∏ _p ∈ (Nat.centralBinom m).primeFactors, (2 * m) := by
            refine Finset.prod_le_prod fun p hp ↦ ?_
            have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
            calc
              p ^ (Nat.centralBinom m).factorization p
                  ≤ p ^ Nat.log p (2 * m) :=
                    Nat.pow_le_pow_right hp_prime.pos Nat.factorization_choose_le_log
              _ ≤ 2 * m := Nat.pow_log_le_self p h2m_ne
      _ = (2 * m) ^ (Nat.centralBinom m).primeFactors.card := Finset.prod_const _
      _ ≤ (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card :=
            Nat.pow_le_pow_right (by omega) (Finset.card_le_card hpf_sub)
      _ = (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
            rw [Nat.count_eq_card_filter_range]
  have hlt_nat : 4 ^ m < (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1) + 1) := by
    calc
      4 ^ m < m * Nat.centralBinom m := h4pow
      _ ≤ (2 * m) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) :=
            Nat.mul_le_mul (by omega) hcb_le
      _ = (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1) + 1) := by ring
  have hlt_real : (4 : ℝ) ^ m < (2 * (m : ℝ)) ^ (Nat.count Nat.Prime (2 * m + 1) + 1) := by
    exact_mod_cast hlt_nat
  have hlog_lt : Real.log ((4 : ℝ) ^ m) <
      Real.log ((2 * (m : ℝ)) ^ (Nat.count Nat.Prime (2 * m + 1) + 1)) :=
    Real.log_lt_log (by positivity) hlt_real
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; ring
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hm_real : (32 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have hlog_upper : Real.log (2 * (m : ℝ)) ≤ (0.3 : ℝ) * (m : ℝ) := by
    have hdiv : 2 * (m : ℝ) = (2 * (m : ℝ) / 16) * (2 : ℝ) ^ (4 : ℕ) := by ring
    rw [hdiv, Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have hle1 : Real.log (2 * (m : ℝ) / 16) ≤ 2 * (m : ℝ) / 16 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    norm_num at hle1 ⊢
    linarith
  rw [hlog4] at hlog_lt
  rw [Nat.cast_add, Nat.cast_one] at hlog_lt
  rw [div_le_iff₀ hlog_pos]
  nlinarith

private lemma bernoulli_sub (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (s : ℕ) :
    1 - (s : ℝ) * x ≤ (1 - x) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - (s : ℝ) * x) * (1 - x) ≤ (1 - x) ^ s * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [sq_nonneg x]

private lemma harmonic_ge_log (y : ℕ) (hy : 1 ≤ y) :
    Real.log (y : ℝ) ≤ ∑ m ∈ Finset.Icc 1 y, (1 : ℝ) / (m : ℝ) := by
  have hstrong : ∀ k : ℕ, 1 ≤ k →
      Real.log ((k + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / (m : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
        have : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
        rw [this]
        linarith [Real.log_two_lt_d9]
      · have hk1 : 1 ≤ k := by omega
        have hih := ih hk1
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hstep : Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
            1 / ((k + 1 : ℕ) : ℝ) := by
          rw [← Real.log_div (by positivity) hk_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos
            (div_pos (show (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) by positivity) hk_pos)
          have h2 : ((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          linarith
        linarith
  have hlog_mono : Real.log (y : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ y)
  exact hlog_mono.trans (hstrong y hy)

private lemma geom_sum_le_inv (p : ℕ) (hp : 2 ≤ p) (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), ((p : ℝ)⁻¹) ^ e ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hinv_lt : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < p)
  have hinv_ne : (p : ℝ)⁻¹ ≠ 1 := ne_of_lt hinv_lt
  rw [geom_sum_eq hinv_ne]
  have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hinv_lt
  have hrewrite : (((p : ℝ)⁻¹) ^ (E + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
      (1 - ((p : ℝ)⁻¹) ^ (E + 1)) / (1 - (p : ℝ)⁻¹) := by
    rw [← neg_div_neg_eq]; ring
  rw [hrewrite, show (1 - (p : ℝ)⁻¹)⁻¹ = 1 / (1 - (p : ℝ)⁻¹) from (one_div _).symm]
  apply div_le_div_of_nonneg_right _ hden_pos.le
  have hpow_nonneg : 0 ≤ ((p : ℝ)⁻¹) ^ (E + 1) := by positivity
  linarith

private lemma prod_one_sub_inv_ge_inv_card_add_one (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ((S.card : ℝ) + 1)⁻¹ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  let k := S.card
  let e : Fin k ↪o ℕ := S.orderEmbOfFin rfl
  have he_ge : ∀ i : Fin k, (i : ℕ) + 2 ≤ e i := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      have hmem : e ⟨0, hi⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, hi⟩
      simpa using hS _ hmem
    | succ i ih =>
      have hi' : i < k := by omega
      have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ := e.strictMono (by exact Nat.lt_succ_self i)
      have hprev := ih hi'
      dsimp only at hprev ⊢
      omega
  have hprod_eq : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = ∏ i : Fin k, (1 - (e i : ℝ)⁻¹) := by
    change ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = ∏ i : Fin k, (1 - (e.toEmbedding i : ℝ)⁻¹)
    rw [← Finset.prod_map Finset.univ e.toEmbedding (fun p ↦ 1 - (p : ℝ)⁻¹)]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · intro hx
      have hrange : Set.range e = (S : Set ℕ) := Finset.range_orderEmbOfFin S rfl
      have hx' : x ∈ (S : Set ℕ) := hx
      rw [← hrange] at hx'
      exact hx'
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl i
  rw [hprod_eq]
  have htele : ∀ n : ℕ, ∏ i : Fin n, (((i : ℕ) + 1 : ℝ) / ((i : ℕ) + 2 : ℝ)) =
      ((n : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      rw [ih]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      field_simp
      ring
  calc
    ((k : ℝ) + 1)⁻¹
        = ∏ i : Fin k, (((i : ℕ) + 1 : ℝ) / ((i : ℕ) + 2 : ℝ)) := (htele k).symm
    _ ≤ ∏ i : Fin k, (1 - (e i : ℝ)⁻¹) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
          have hge : ((i : ℕ) + 2 : ℝ) ≤ (e i : ℝ) := by exact_mod_cast he_ge i
          have h1 : (e i : ℝ)⁻¹ ≤ ((i : ℕ) + 2 : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) hge
          have h2 : ((i : ℕ) + 1 : ℝ) / ((i : ℕ) + 2 : ℝ) = 1 - ((i : ℕ) + 2 : ℝ)⁻¹ := by
            field_simp; ring
          linarith

private lemma primeFactors_card_le_log_div (Q : ℕ) (hQ : 1 ≤ Q) :
    (Q.primeFactors.card : ℝ) ≤ Real.log (Q : ℝ) / Real.log 2 := by
  have hQ_ne : Q ≠ 0 := by omega
  have hpow : 2 ^ Q.primeFactors.card ≤ Q := by
    calc
      2 ^ Q.primeFactors.card = ∏ _p ∈ Q.primeFactors, 2 := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ Q.primeFactors, p ^ Q.factorization p := by
            refine Finset.prod_le_prod fun p hp ↦ ?_
            have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hfac_pos : 1 ≤ Q.factorization p := by
              have hne : Q.factorization p ≠ 0 := by
                rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
              omega
            calc
              2 ≤ p := hp_prime.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ Q.factorization p := Nat.pow_le_pow_right hp_prime.pos hfac_pos
      _ = Q := by
            simpa [Finsupp.prod, Nat.support_factorization] using
              Nat.prod_factorization_pow_eq_self hQ_ne
  have hpow_real : (2 : ℝ) ^ Q.primeFactors.card ≤ (Q : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ Q.primeFactors.card) ≤ Real.log (Q : ℝ) :=
    Real.log_le_log (by positivity) hpow_real
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

private lemma factorization_le_self (n p : ℕ) : n.factorization p ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hp : p.Prime
  · have hpow : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpow
    have h2le : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
    have h2p : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
      Nat.pow_le_pow_left hp.two_le _
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

private lemma smooth_coprime_harmonic_lower (Q y : ℕ) (hQ : 1 ≤ Q) (hy : 1 ≤ y) :
    (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)) * Real.log (y : ℝ) ≤
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m ↦ Nat.Coprime m Q), (1 : ℝ) / (m : ℝ) := by
  set M := (Finset.Icc 1 y).filter (fun m ↦ Nat.Coprime m Q)
  set A := (Finset.Icc 1 y).filter (fun a ↦ a.primeFactors ⊆ Q.primeFactors)
  -- Step 1: ∑_{n=1}^y 1/n ≤ (∑_{a ∈ A} 1/a) * (∑_{m ∈ M} 1/m)
  let splitA : ℕ → ℕ := fun n ↦
    ∏ p ∈ n.primeFactors ∩ Q.primeFactors, p ^ n.factorization p
  let splitM : ℕ → ℕ := fun n ↦
    ∏ p ∈ n.primeFactors \ Q.primeFactors, p ^ n.factorization p
  have hsplit_mul : ∀ n ∈ Finset.Icc 1 y, splitA n * splitM n = n := by
    intro n hn
    have hn_ne : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    dsimp [splitA, splitM]
    rw [Finset.prod_inter_mul_prod_sdiff]
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn_ne
  have hsplit_maps : ∀ n ∈ Finset.Icc 1 y, (splitA n, splitM n) ∈ A ×ˢ M := by
    intro n hn
    have hn_bounds := Finset.mem_Icc.mp hn
    have hmul := hsplit_mul n hn
    have ha_pos : 1 ≤ splitA n := by
      have : splitA n ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
      omega
    have hm_pos : 1 ≤ splitM n := by
      have : splitM n ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
      omega
    have ha_le : splitA n ≤ y := by
      have : splitA n ≤ splitA n * splitM n := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hm_le : splitM n ≤ y := by
      have : splitM n ≤ splitA n * splitM n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have ha_pf : (splitA n).primeFactors ⊆ Q.primeFactors := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ ∏ q ∈ n.primeFactors ∩ Q.primeFactors, q ^ n.factorization q :=
        Nat.dvd_of_mem_primeFactors hp
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hdvd
      rcases hdvd with ⟨q, hq, hpq⟩
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      subst hpeq
      exact (Finset.mem_inter.mp hq).2
    have hm_cop : Nat.Coprime (splitM n) Q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hp_m : p ∣ splitM n := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
      have hp_Q : p ∣ Q := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_m
      rcases hp_m with ⟨q, hq, hpq⟩
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      subst hpeq
      have hp_in_Q : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_Q, by omega⟩
      exact (Finset.mem_sdiff.mp hq).2 hp_in_Q
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_pf⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_cop⟩⟩
  have hsplit_inj : Set.InjOn (fun n ↦ (splitA n, splitM n)) (Finset.Icc 1 y : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hEq
    have h1 : splitA n₁ = splitA n₂ := congrArg Prod.fst hEq
    have h2 : splitM n₁ = splitM n₂ := congrArg Prod.snd hEq
    rw [← hsplit_mul n₁ hn₁, ← hsplit_mul n₂ hn₂, h1, h2]
  have hsum_le_prod : ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ) ≤
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ m ∈ M, (1 : ℝ) / (m : ℝ)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    calc
      ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ)
          = ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (splitA n : ℝ) * ((1 : ℝ) / (splitM n : ℝ)) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            conv_lhs => rw [← hsplit_mul n hn]
            rw [Nat.cast_mul]; ring
      _ = ∑ p ∈ (Finset.Icc 1 y).image (fun n ↦ (splitA n, splitM n)),
            (1 : ℝ) / (p.1 : ℝ) * ((1 : ℝ) / (p.2 : ℝ)) := by
            rw [Finset.sum_image hsplit_inj]
      _ ≤ ∑ p ∈ A ×ˢ M, (1 : ℝ) / (p.1 : ℝ) * ((1 : ℝ) / (p.2 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
            exact hsplit_maps n hn
  -- Step 2: ∑_{a ∈ A} 1/a ≤ ∏_{p ∈ Q.primeFactors} (1 - 1/p)⁻¹
  have hA_le : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    let E := Finset.range (y + 1)
    let toVec : ℕ → (p : ℕ) → p ∈ Q.primeFactors → ℕ := fun a p _ ↦ a.factorization p
    have hA_prod_eq : ∀ a ∈ A,
        (a : ℝ) = ∏ p ∈ Q.primeFactors, (p : ℝ) ^ (a.factorization p) := by
      intro a ha
      have ha_mem := Finset.mem_filter.mp ha
      have ha_pos : a ≠ 0 := by rw [Finset.mem_Icc] at ha_mem; omega
      have hnat : a = ∏ p ∈ Q.primeFactors, p ^ (a.factorization p) := by
        have h1 : a = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := by
          simpa [Finsupp.prod, Nat.support_factorization] using
            (Nat.prod_factorization_pow_eq_self ha_pos).symm
        conv_lhs => rw [h1]
        refine Finset.prod_subset ha_mem.2 fun p _ hp_not ↦ ?_
        have : a.factorization p = 0 := by
          rw [← Nat.support_factorization] at hp_not
          exact Finsupp.notMem_support_iff.mp hp_not
        simp [this]
      exact_mod_cast hnat
    have hmaps_pi : ∀ a ∈ A, toVec a ∈ Q.primeFactors.pi (fun _ ↦ E) := by
      intro a ha
      rw [Finset.mem_pi]
      intro p _
      rw [Finset.mem_range]
      dsimp only [toVec]
      have ha_le : a ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have hfac := factorization_le_self a p
      omega
    have hinj_pi : Set.InjOn toVec (A : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      have h1 := hA_prod_eq a₁ ha₁
      have h2 := hA_prod_eq a₂ ha₂
      have heq_real : (a₁ : ℝ) = (a₂ : ℝ) := by
        rw [h1, h2]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hvp : toVec a₁ p hp = toVec a₂ p hp := congrFun (congrFun hEq p) hp
        simp only [toVec] at hvp
        rw [hvp]
      exact Nat.cast_injective heq_real
    have hstep_pi : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
        ∏ p ∈ Q.primeFactors, ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e := by
      rw [Finset.prod_sum]
      calc
        ∑ a ∈ A, (1 : ℝ) / (a : ℝ)
            = ∑ a ∈ A, ∏ x ∈ Q.primeFactors.attach, ((x.1 : ℝ)⁻¹) ^ (toVec a x.1 x.2) := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [hA_prod_eq a ha, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_attach]
              refine Finset.prod_congr rfl fun x _ ↦ ?_
              rw [inv_pow]
        _ = ∑ v ∈ A.image toVec, ∏ x ∈ Q.primeFactors.attach, ((x.1 : ℝ)⁻¹) ^ (v x.1 x.2) := by
              rw [Finset.sum_image hinj_pi]
        _ ≤ ∑ v ∈ Q.primeFactors.pi (fun _ ↦ E),
              ∏ x ∈ Q.primeFactors.attach, ((x.1 : ℝ)⁻¹) ^ (v x.1 x.2) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro v hv
              rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
              exact hmaps_pi a ha
    calc
      ∑ a ∈ A, (1 : ℝ) / (a : ℝ)
          ≤ ∏ p ∈ Q.primeFactors, ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e := hstep_pi
      _ ≤ ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
            refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
            exact geom_sum_le_inv p (Nat.prime_of_mem_primeFactors hp).two_le y
  -- Combine Steps 1 and 2
  have hprod_pos : 0 < ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hinv : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    linarith
  have h1 : Real.log (y : ℝ) ≤
      (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * (∑ m ∈ M, (1 : ℝ) / (m : ℝ)) := by
    calc
      Real.log (y : ℝ) ≤ ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) / (n : ℝ) := harmonic_ge_log y hy
      _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ m ∈ M, (1 : ℝ) / (m : ℝ)) := hsum_le_prod
      _ ≤ (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * (∑ m ∈ M, (1 : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hA_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [Finset.prod_inv_distrib] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hprod_pos.le
  simpa [mul_assoc, mul_inv_cancel_left₀ hprod_pos.ne'] using h2

private lemma rad_pow_selberg_L_lower (s y z Q : ℕ) (_hs : 1 ≤ s) (_hy : 1 ≤ y) (_hQ : 1 ≤ Q)
    (hyz : y ^ s ≤ z) (hQ_small : ∀ p : ℕ, p.Prime → p ≤ s → p ∣ Q) :
    (∑ m ∈ (Finset.Icc 1 y).filter (fun m ↦ Nat.Coprime m Q), (1 : ℝ) / (m : ℝ)) ^ s ≤
      ∑ r ∈ (Finset.Icc 1 z).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r Q),
        ∏ p ∈ r.primeFactors, ((s : ℝ) / ((p : ℝ) - (s : ℝ))) := by
  set M := (Finset.Icc 1 y).filter (fun m ↦ Nat.Coprime m Q)
  set A := (Finset.Icc 1 z).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r Q)
  rw [Finset.sum_pow']
  let rad : (Fin s → ℕ) → ℕ := fun v ↦ ∏ p ∈ (∏ i : Fin s, v i).primeFactors, p
  have hrad_maps : ∀ v ∈ Fintype.piFinset (fun _ : Fin s ↦ M), rad v ∈ A := by
    intro v hv
    have hv_mem : ∀ i : Fin s, v i ∈ M := Fintype.mem_piFinset.mp hv
    have hv_pos : ∀ i : Fin s, 1 ≤ v i := fun i ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (hv_mem i)).1).1
    have hv_le : ∀ i : Fin s, v i ≤ y := fun i ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (hv_mem i)).1).2
    have hv_cop : ∀ i : Fin s, Nat.Coprime (v i) Q := fun i ↦ (Finset.mem_filter.mp (hv_mem i)).2
    have hprod_pos : 1 ≤ ∏ i : Fin s, v i :=
      Finset.one_le_prod fun i _ ↦ hv_pos i
    have hprod_le : ∏ i : Fin s, v i ≤ z := by
      calc
        ∏ i : Fin s, v i ≤ ∏ _i : Fin s, y := Finset.prod_le_prod fun i _ ↦ hv_le i
        _ = y ^ s := by simp
        _ ≤ z := hyz
    have hrad_dvd : rad v ∣ ∏ i : Fin s, v i := by
      have h1 : ∏ p ∈ (∏ i : Fin s, v i).primeFactors, p ^ (∏ i : Fin s, v i).factorization p =
          ∏ i : Fin s, v i := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self (by omega : ∏ i : Fin s, v i ≠ 0)
      rw [← h1]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
      have hfac_pos : 1 ≤ (∏ i : Fin s, v i).factorization p := by
        have hne : (∏ i : Fin s, v i).factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
        omega
      exact dvd_pow_self p (by omega)
    have hrad_pos : 1 ≤ rad v :=
      Finset.one_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
    have hrad_le : rad v ≤ z := (Nat.le_of_dvd (by omega) hrad_dvd).trans hprod_le
    have hrad_sq : Squarefree (rad v) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp_prime hp2
      have hprod_sq : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → Squarefree (∏ q ∈ S, q) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a S ha ih =>
          intro hS
          rw [Finset.prod_insert ha]
          have ha_prime : a.Prime := hS a (Finset.mem_insert_self a S)
          have hcop : Nat.Coprime a (∏ q ∈ S, q) := by
            refine Nat.Coprime.prod_right fun q hq ↦ ?_
            have hq_prime : q.Prime := hS q (Finset.mem_insert_of_mem hq)
            exact (Nat.coprime_primes ha_prime hq_prime).mpr (fun heq ↦ ha (heq ▸ hq))
          exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp
        (hprod_sq _ fun q hq ↦ Nat.prime_of_mem_primeFactors hq) p hp_prime) hp2
    have hrad_cop : Nat.Coprime (rad v) Q := by
      have hprod_cop : Nat.Coprime (∏ i : Fin s, v i) Q :=
        Nat.Coprime.prod_left fun i _ ↦ hv_cop i
      exact hprod_cop.coprime_dvd_left hrad_dvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, hrad_sq, hrad_cop⟩
  rw [← Finset.sum_fiberwise_of_maps_to hrad_maps]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hr_mem := Finset.mem_filter.mp hr
  have hr_pos : 1 ≤ r := (Finset.mem_Icc.mp hr_mem.1).1
  have hr_sq : Squarefree r := hr_mem.2.1
  have hr_cop : Nat.Coprime r Q := hr_mem.2.2
  -- Bound the fiber over r by ∏_{p ∈ r.primeFactors} ((∑_{e=0}^y (1/p)^e)^s - 1)
  let E := Finset.range (y + 1)
  let T := (Fintype.piFinset (fun _ : Fin s ↦ E)).erase 0
  let toExp : (Fin s → ℕ) → (p : ℕ) → p ∈ r.primeFactors → (Fin s → ℕ) :=
    fun v p _ i ↦ (v i).factorization p
  set fib := (Fintype.piFinset (fun _ : Fin s ↦ M)).filter (fun v ↦ rad v = r)
  have hfib_pf : ∀ v ∈ fib, (∏ i : Fin s, v i).primeFactors = r.primeFactors := by
    intro v hv
    have hreq : rad v = r := (Finset.mem_filter.mp hv).2
    rw [← hreq]
    dsimp [rad]
    have hpf_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).primeFactors = S := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a S ha ih =>
        intro hS
        rw [Finset.prod_insert ha]
        have ha_prime : a.Prime := hS a (Finset.mem_insert_self a S)
        have hS_ne : ∏ q ∈ S, q ≠ 0 :=
          (Finset.prod_pos fun q hq ↦ (hS q (Finset.mem_insert_of_mem hq)).pos).ne'
        rw [Nat.primeFactors_mul ha_prime.ne_zero hS_ne, ha_prime.primeFactors,
          ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)]
        ext x; simp
    exact (hpf_prod _ fun q hq ↦ Nat.prime_of_mem_primeFactors hq).symm
  have hfib_prod_eq : ∀ v ∈ fib, ∀ i : Fin s,
      (v i : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) ^ (v i).factorization p := by
    intro v hv i
    have hv_mem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 i
    have hvi_ne : v i ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv_mem).1).1; omega
    have hpf_sub : (v i).primeFactors ⊆ r.primeFactors := by
      rw [← hfib_pf v hv]
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ ∏ j : Fin s, v j :=
        dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Finset.dvd_prod_of_mem v (Finset.mem_univ i))
      have hprod_ne : ∏ j : Fin s, v j ≠ 0 := by
        refine (Finset.prod_pos fun j _ ↦ ?_).ne'
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 j)).1).1; omega
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hprod_ne⟩
    have hnat : v i = ∏ p ∈ r.primeFactors, p ^ (v i).factorization p := by
      have h1 : v i = ∏ p ∈ (v i).primeFactors, p ^ (v i).factorization p := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hvi_ne).symm
      conv_lhs => rw [h1]
      refine Finset.prod_subset hpf_sub fun p _ hp_not ↦ ?_
      have : (v i).factorization p = 0 := by
        rw [← Nat.support_factorization] at hp_not
        exact Finsupp.notMem_support_iff.mp hp_not
      simp [this]
    exact_mod_cast hnat
  have hfib_maps : ∀ v ∈ fib, toExp v ∈ r.primeFactors.pi (fun _ ↦ T) := by
    intro v hv
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_erase]
    constructor
    · intro hzero
      have hpf := hfib_pf v hv
      have hp_in : p ∈ (∏ i : Fin s, v i).primeFactors := hpf.symm ▸ hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_in
      have hdvd : p ∣ ∏ i : Fin s, v i := Nat.dvd_of_mem_primeFactors hp_in
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hdvd
      rcases hdvd with ⟨i, _, hpi⟩
      have hvi_ne : v i ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 i)).1).1; omega
      have hpos : 0 < (v i).factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hvi_ne).mp hpi
      have h0 : toExp v p hp i = 0 := congrFun hzero i
      simp only [toExp] at h0
      omega
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      dsimp only [toExp]
      have hvi_le : v i ≤ y :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 i)).1).2
      have hfac := factorization_le_self (v i) p
      omega
  have hfib_inj : Set.InjOn toExp (fib : Set (Fin s → ℕ)) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    funext i
    have h1 := hfib_prod_eq v₁ hv₁ i
    have h2 := hfib_prod_eq v₂ hv₂ i
    have heq_real : (v₁ i : ℝ) = (v₂ i : ℝ) := by
      rw [h1, h2]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hvp : toExp v₁ p hp i = toExp v₂ p hp i :=
        congrFun (congrFun (congrFun hEq p) hp) i
      simp only [toExp] at hvp
      rw [hvp]
    exact Nat.cast_injective heq_real
  have hfib_le_prod : ∑ v ∈ fib, ∏ i : Fin s, (1 : ℝ) / (v i : ℝ) ≤
      ∏ p ∈ r.primeFactors, ∑ w ∈ T, ∏ i : Fin s, ((p : ℝ)⁻¹) ^ (w i) := by
    rw [Finset.prod_sum]
    calc
      ∑ v ∈ fib, ∏ i : Fin s, (1 : ℝ) / (v i : ℝ)
          = ∑ v ∈ fib, ∏ x ∈ r.primeFactors.attach,
              ∏ i : Fin s, ((x.1 : ℝ)⁻¹) ^ (toExp v x.1 x.2 i) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have h1 : ∏ i : Fin s, (1 : ℝ) / (v i : ℝ) =
                ∏ i : Fin s, ∏ p ∈ r.primeFactors, ((p : ℝ)⁻¹) ^ (v i).factorization p := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [hfib_prod_eq v hv i, one_div, ← Finset.prod_inv_distrib]
              exact Finset.prod_congr rfl fun p _ ↦ (inv_pow _ _).symm
            rw [h1, Finset.prod_comm, ← Finset.prod_attach]
      _ = ∑ u ∈ fib.image toExp, ∏ x ∈ r.primeFactors.attach,
            ∏ i : Fin s, ((x.1 : ℝ)⁻¹) ^ (u x.1 x.2 i) := by
            rw [Finset.sum_image hfib_inj]
      _ ≤ ∑ u ∈ r.primeFactors.pi (fun _ ↦ T), ∏ x ∈ r.primeFactors.attach,
            ∏ i : Fin s, ((x.1 : ℝ)⁻¹) ^ (u x.1 x.2 i) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
            exact hfib_maps v hv
  calc
    ∑ v ∈ fib, ∏ i : Fin s, (1 : ℝ) / (v i : ℝ)
        ≤ ∏ p ∈ r.primeFactors, ∑ w ∈ T, ∏ i : Fin s, ((p : ℝ)⁻¹) ^ (w i) := hfib_le_prod
    _ ≤ ∏ p ∈ r.primeFactors, ((s : ℝ) / ((p : ℝ) - (s : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun p _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hp_gt_s : s < p := by
            by_contra hle
            have hdvdQ : p ∣ Q := hQ_small p hp_prime (by omega)
            have hdvdR : p ∣ r := Nat.dvd_of_mem_primeFactors hp
            have h1 := Nat.dvd_gcd hdvdR hdvdQ
            rw [hr_cop.gcd_eq_one] at h1
            exact hp_prime.not_dvd_one h1
          have h0_mem : (0 : Fin s → ℕ) ∈ Fintype.piFinset (fun _ : Fin s ↦ E) := by
            rw [Fintype.mem_piFinset]; intro _; exact Finset.mem_range.mpr (by simp)
          have hsum_T : ∑ w ∈ T, ∏ i : Fin s, ((p : ℝ)⁻¹) ^ (w i) =
              (∑ e ∈ E, ((p : ℝ)⁻¹) ^ e) ^ s - 1 := by
            have h1 := Finset.sum_erase_add (Fintype.piFinset (fun _ : Fin s ↦ E))
              (fun w ↦ ∏ i : Fin s, ((p : ℝ)⁻¹) ^ (w i)) h0_mem
            rw [← Finset.sum_pow'] at h1
            have h0val : ∏ i : Fin s, ((p : ℝ)⁻¹) ^ ((0 : Fin s → ℕ) i) = 1 := by simp
            rw [h0val] at h1
            linarith
          rw [hsum_T]
          have hgeom : ∑ e ∈ E, ((p : ℝ)⁻¹) ^ e ≤ (1 - (p : ℝ)⁻¹)⁻¹ :=
            geom_sum_le_inv p hp_prime.two_le y
          have hpow_le : (∑ e ∈ E, ((p : ℝ)⁻¹) ^ e) ^ s ≤ ((1 - (p : ℝ)⁻¹) ^ s)⁻¹ := by
            rw [← inv_pow]
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hgeom s
          have hbern : 1 - (s : ℝ) * (p : ℝ)⁻¹ ≤ (1 - (p : ℝ)⁻¹) ^ s := by
            refine bernoulli_sub ((p : ℝ)⁻¹) (by positivity) ?_ s
            rw [inv_le_one_iff₀]; right; exact_mod_cast hp_prime.one_le
          have h1_sub_pos : 0 < 1 - (s : ℝ) * (p : ℝ)⁻¹ := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
            have hsp : (s : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hp_gt_s
            have : (s : ℝ) * (p : ℝ)⁻¹ < 1 := by
              rw [← div_eq_mul_inv, div_lt_one hp_pos]; exact hsp
            linarith
          have hinv_le : ((1 - (p : ℝ)⁻¹) ^ s)⁻¹ ≤ (1 - (s : ℝ) * (p : ℝ)⁻¹)⁻¹ :=
            inv_anti₀ h1_sub_pos hbern
          have halg : (1 - (s : ℝ) * (p : ℝ)⁻¹)⁻¹ - 1 = (s : ℝ) / ((p : ℝ) - (s : ℝ)) := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
            have hps_pos : (0 : ℝ) < (p : ℝ) - (s : ℝ) := by
              have : (s : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hp_gt_s
              linarith
            field_simp [hp_pos.ne', hps_pos.ne']
            ring
          linarith

private lemma primeFactors_lcm_of_pos {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, Nat.lcm_ne_zero ha hb, ha, hb,
    ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hmul : p ∣ a * b := dvd_trans hdvd (Nat.lcm_dvd_mul a b)
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact Or.inl ⟨hp, h1⟩
    · exact Or.inr ⟨hp, h2⟩
  · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
    · exact ⟨hp, dvd_trans h1 (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, dvd_trans h2 (Nat.dvd_lcm_right a b)⟩

private lemma modEq_finset_prod {ι : Type*} {s : Finset ι} {n : ℕ} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD n]) : (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [MOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a S)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  have ha_ne : a ≠ 0 := ha.ne_zero
  have hb_ne : b ≠ 0 := hb.ne_zero
  have hfac : (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
    rw [Nat.factorization_lcm ha_ne hb_ne]; rfl
  have h2le : 2 ≤ (Nat.lcm a b).factorization p := by
    have : p ^ 2 ∣ Nat.lcm a b := by simpa [sq] using hdiv
    exact (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha_ne hb_ne)).mp this
  rw [hfac] at h2le
  rcases le_max_iff.mp h2le with h1 | h2
  · have : p * p ∣ a := by
      simpa [sq] using (hp.pow_dvd_iff_le_factorization ha_ne).mpr h1
    exact Nat.squarefree_iff_prime_squarefree.mp ha p hp this
  · have : p * p ∣ b := by
      simpa [sq] using (hp.pow_dvd_iff_le_factorization hb_ne).mpr h2
    exact Nat.squarefree_iff_prime_squarefree.mp hb p hp this

private def tupleResidueCount {s : ℕ} (u : Fin s → ℕ) (p : ℕ) : ℕ :=
  (Finset.univ.image (fun i : Fin s ↦ (u i : ZMod p))).card

private lemma tupleResidueCount_eq_filter_card {s : ℕ} (u : Fin s → ℕ) {p : ℕ} (hp : p.Prime) :
    ((Finset.range p).filter (fun a ↦ p ∣ ∏ i : Fin s, (a + u i))).card =
      tupleResidueCount u p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 : ((Finset.range p).filter (fun a ↦ p ∣ ∏ i : Fin s, (a + u i))).card =
      (Finset.univ.filter (fun x : ZMod p ↦ ∃ i : Fin s, x = -(u i : ZMod p))).card := by
    refine Finset.card_bij (fun a _ ↦ (a : ZMod p)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Prime.dvd_finsetProd_iff hp.prime] at ha
      rcases ha.2 with ⟨i, _, hpi⟩
      refine ⟨i, ?_⟩
      have hz : ((a + u i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpi
      rw [Nat.cast_add] at hz
      exact eq_neg_of_add_eq_zero_left hz
    · intro a₁ ha₁ a₂ ha₂ hEq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
      have hv1 : ((a₁ : ZMod p)).val = a₁ := ZMod.val_natCast_of_lt h1
      have hv2 : ((a₂ : ZMod p)).val = a₂ := ZMod.val_natCast_of_lt h2
      rw [← hv1, ← hv2, hEq]
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx.2 with ⟨i, hxi⟩
      refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩,
        ZMod.natCast_zmod_val x⟩
      rw [Prime.dvd_finsetProd_iff hp.prime]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, hxi, neg_add_cancel]
  rw [h1]
  have h2 : (Finset.univ.filter (fun x : ZMod p ↦ ∃ i : Fin s, x = -(u i : ZMod p))) =
      Finset.univ.image (fun i : Fin s ↦ -(u i : ZMod p)) := by
    ext x; simp [eq_comm]
  rw [h2, tupleResidueCount]
  have h3 : Finset.univ.image (fun i : Fin s ↦ -(u i : ZMod p)) =
      (Finset.univ.image (fun i : Fin s ↦ (u i : ZMod p))).image Neg.neg := by
    ext x; simp
  rw [h3, Finset.card_image_of_injective _ neg_injective]

private lemma crt_residue_card {s : ℕ} (u : Fin s → ℕ) :
    ∀ D : ℕ, Squarefree D →
      ((Finset.range D).filter (fun a ↦ D ∣ ∏ i : Fin s, (a + u i))).card =
        ∏ p ∈ D.primeFactors, tupleResidueCount u p := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hsq
    have hD_ne : D ≠ 0 := hsq.ne_zero
    by_cases hD1 : D = 1
    · subst hD1
      simp
    · obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hD1
      rcases hp_dvd with ⟨D', rfl⟩
      have hD'_ne : D' ≠ 0 := right_ne_zero_of_mul hD_ne
      have hcop : Nat.Coprime p D' := by
        rw [Nat.Prime.coprime_iff_not_dvd hp_prime]
        intro hpd
        rcases hpd with ⟨k, rfl⟩
        have : p * p ∣ p * (p * k) := ⟨k, by ring⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp_prime this
      have hsq' : Squarefree D' := hsq.squarefree_of_dvd (dvd_mul_left D' p)
      have hD'_lt : D' < p * D' := by
        have h2 : 2 ≤ p := hp_prime.two_le
        have hpos : 0 < D' := Nat.pos_of_ne_zero hD'_ne
        nlinarith
      have hih := ih D' hD'_lt hsq'
      have hp_not_mem : p ∉ D'.primeFactors := by
        intro hmem
        exact (Nat.Prime.coprime_iff_not_dvd hp_prime).mp hcop (Nat.dvd_of_mem_primeFactors hmem)
      rw [Nat.primeFactors_mul hp_prime.ne_zero hD'_ne, hp_prime.primeFactors,
        Finset.singleton_union, Finset.prod_insert hp_not_mem, ← hih,
        ← tupleResidueCount_eq_filter_card u hp_prime]
      -- Biject filter (range (p * D')) with filter (range p) ×ˢ filter (range D') via CRT
      rw [← Finset.card_product]
      have : NeZero p := ⟨hp_prime.ne_zero⟩
      have : NeZero D' := ⟨hD'_ne⟩
      have : NeZero (p * D') := ⟨hD_ne⟩
      let e := ZMod.chineseRemainder hcop
      refine Finset.card_bij (fun a _ ↦ (a % p, a % D')) ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter] at ha
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hp_prime.pos), ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a (Nat.pos_of_ne_zero hD'_ne)), ?_⟩⟩
        · have hdvd : p ∣ ∏ i : Fin s, (a + u i) := dvd_trans (dvd_mul_right p D') ha.2
          have hmod : (∏ i : Fin s, (a % p + u i)) ≡ (∏ i : Fin s, (a + u i)) [MOD p] :=
            modEq_finset_prod fun i _ ↦ (Nat.mod_modEq a p).add_right (u i)
          exact (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mpr hdvd
        · have hdvd : D' ∣ ∏ i : Fin s, (a + u i) := dvd_trans (dvd_mul_left D' p) ha.2
          have hmod : (∏ i : Fin s, (a % D' + u i)) ≡ (∏ i : Fin s, (a + u i)) [MOD D'] :=
            modEq_finset_prod fun i _ ↦ (Nat.mod_modEq a D').add_right (u i)
          exact (Nat.ModEq.dvd_iff hmod (dvd_refl D')).mpr hdvd
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
        have hp_eq : a₁ % p = a₂ % p := congrArg Prod.fst hEq
        have hD'_eq : a₁ % D' = a₂ % D' := congrArg Prod.snd hEq
        have hmodp : a₁ ≡ a₂ [MOD p] := hp_eq
        have hmodD' : a₁ ≡ a₂ [MOD D'] := hD'_eq
        have hmod : a₁ ≡ a₂ [MOD p * D'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodp, hmodD'⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
        exact hmod
      · intro ⟨r₁, r₂⟩ hr
        rcases Finset.mem_product.mp hr with ⟨hr₁, hr₂⟩
        have hr₁_lt : r₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have hr₂_lt : r₂ < D' := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have hr₁_dvd : p ∣ ∏ i : Fin s, (r₁ + u i) := (Finset.mem_filter.mp hr₁).2
        have hr₂_dvd : D' ∣ ∏ i : Fin s, (r₂ + u i) := (Finset.mem_filter.mp hr₂).2
        let z : ZMod (p * D') := e.symm ((r₁ : ZMod p), (r₂ : ZMod D'))
        refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩, ?_⟩
        · have hez : e z = ((r₁ : ZMod p), (r₂ : ZMod D')) := e.apply_symm_apply _
          have hzp : (z.val : ZMod p) = (r₁ : ZMod p) := by
            have h1 := congrArg Prod.fst hez
            simpa [e, ZMod.chineseRemainder, ZMod.castHom_apply, ZMod.natCast_zmod_val] using h1
          have hzD' : (z.val : ZMod D') = (r₂ : ZMod D') := by
            have h2 := congrArg Prod.snd hez
            simpa [e, ZMod.chineseRemainder, ZMod.castHom_apply, ZMod.natCast_zmod_val] using h2
          have hmp : z.val ≡ r₁ [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hzp
          have hmD' : z.val ≡ r₂ [MOD D'] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hzD'
          have hdp : p ∣ ∏ i : Fin s, (z.val + u i) := by
            have hmod : (∏ i : Fin s, (z.val + u i)) ≡ (∏ i : Fin s, (r₁ + u i)) [MOD p] :=
              modEq_finset_prod fun i _ ↦ hmp.add_right (u i)
            exact (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mpr hr₁_dvd
          have hdD' : D' ∣ ∏ i : Fin s, (z.val + u i) := by
            have hmod : (∏ i : Fin s, (z.val + u i)) ≡ (∏ i : Fin s, (r₂ + u i)) [MOD D'] :=
              modEq_finset_prod fun i _ ↦ hmD'.add_right (u i)
            exact (Nat.ModEq.dvd_iff hmod (dvd_refl D')).mpr hr₂_dvd
          exact hcop.mul_dvd_of_dvd_of_dvd hdp hdD'
        · have hez : e z = ((r₁ : ZMod p), (r₂ : ZMod D')) := e.apply_symm_apply _
          have hzp : (z.val : ZMod p) = (r₁ : ZMod p) := by
            have h1 := congrArg Prod.fst hez
            simpa [e, ZMod.chineseRemainder, ZMod.castHom_apply, ZMod.natCast_zmod_val] using h1
          have hzD' : (z.val : ZMod D') = (r₂ : ZMod D') := by
            have h2 := congrArg Prod.snd hez
            simpa [e, ZMod.chineseRemainder, ZMod.castHom_apply, ZMod.natCast_zmod_val] using h2
          have hmp : z.val % p = r₁ := by
            have := (ZMod.natCast_eq_natCast_iff _ _ _).mp hzp
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁_lt] at this
          have hmD' : z.val % D' = r₂ := by
            have := (ZMod.natCast_eq_natCast_iff _ _ _).mp hzD'
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₂_lt] at this
          exact Prod.ext hmp hmD'

private lemma count_Icc_dvd_approx {D X : ℕ} (hD : 1 ≤ D) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ a b, a % D = b % D → (P a ↔ P b)) :
    let R := ((Finset.range D).filter P).card
    let C := ((Finset.Icc 1 X).filter P).card
    |(C : ℝ) - (X : ℝ) * ((R : ℝ) / (D : ℝ))| ≤ (R : ℝ) := by
  intro R C
  set q := X / D
  have hD_pos : 0 < D := by omega
  have hblock : ∀ k : ℕ, ((Finset.Icc (k * D + 1) ((k + 1) * D)).filter P).card = R := by
    intro k
    refine Finset.card_bij (fun a _ ↦ a % D) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt a hD_pos), (hP a (a % D) (Nat.mod_mod a D).symm).mp ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ hEq
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1
      have hk_mul : (k + 1) * D = k * D + D := by ring
      have hdiff_mod : a₁ ≡ a₂ [MOD D] := hEq
      by_cases hlt : a₁ ≤ a₂
      · have hdvd : D ∣ a₂ - a₁ := (Nat.modEq_iff_dvd' hlt).mp hdiff_mod
        have hltD : a₂ - a₁ < D := by omega
        rcases hdvd with ⟨t, ht⟩
        have ht0 : t = 0 := by nlinarith
        subst ht0
        simp at ht
        omega
      · have hdvd : D ∣ a₁ - a₂ := (Nat.modEq_iff_dvd' (by omega)).mp hdiff_mod.symm
        have hltD : a₁ - a₂ < D := by omega
        rcases hdvd with ⟨t, ht⟩
        have ht0 : t = 0 := by nlinarith
        subst ht0
        simp at ht
        omega
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨(k + 1) * D, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, ?_⟩,
          Nat.mul_mod_left (k + 1) D⟩
        · nlinarith
        · exact (hP ((k + 1) * D) 0 (by rw [Nat.mul_mod_left, Nat.zero_mod])).mpr hr.2
      · refine ⟨k * D + r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩, ?_⟩
        · have hmod : (k * D + r) % D = r % D := by
            rw [Nat.mul_add_mod_self_right]
          exact (hP (k * D + r) r hmod).mpr hr.2
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
  have hprefix : ∀ m : ℕ, ((Finset.Icc 1 (m * D)).filter P).card = m * R := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hunion : Finset.Icc 1 ((m + 1) * D) =
          Finset.Icc 1 (m * D) ∪ Finset.Icc (m * D + 1) ((m + 1) * D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]
        have : m * D ≤ (m + 1) * D := Nat.mul_le_mul_right D (Nat.le_succ m)
        omega
      have hdisj : Disjoint (Finset.Icc 1 (m * D)) (Finset.Icc (m * D + 1) ((m + 1) * D)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2; omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, hblock m]
      ring
  have hlo_nat : q * R ≤ C := by
    rw [← hprefix q]
    refine Finset.card_le_card (Finset.filter_subset_filter P ?_)
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    exact ⟨hx.1, hx.2.trans (Nat.div_mul_le_self X D)⟩
  have hhi_nat : C ≤ (q + 1) * R := by
    rw [← hprefix (q + 1)]
    refine Finset.card_le_card (Finset.filter_subset_filter P ?_)
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    have hlt : X < (q + 1) * D := by
      have h1 := Nat.lt_div_mul_add (a := X) hD_pos
      have h2 : (q + 1) * D = X / D * D + D := by simp [q]; ring
      omega
    exact ⟨hx.1, by omega⟩
  have hq_le : (q : ℝ) ≤ (X : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hD_pos)]
    exact_mod_cast Nat.div_mul_le_self X D
  have hq_gt : (X : ℝ) / (D : ℝ) - 1 < (q : ℝ) := by
    have hlt : (X : ℝ) < ((q : ℝ) + 1) * (D : ℝ) := by
      have h1 := Nat.lt_div_mul_add (a := X) hD_pos
      have h2 : (q + 1) * D = X / D * D + D := by simp [q]; ring
      exact_mod_cast (show X < (q + 1) * D by omega)
    have hD_pos' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have : (X : ℝ) / (D : ℝ) < (q : ℝ) + 1 := (div_lt_iff₀ hD_pos').mpr hlt
    linarith
  have hlo : (q : ℝ) * (R : ℝ) ≤ (C : ℝ) := by exact_mod_cast hlo_nat
  have hhi : (C : ℝ) ≤ ((q : ℝ) + 1) * (R : ℝ) := by exact_mod_cast hhi_nat
  have hR_nonneg : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have heq : (X : ℝ) * ((R : ℝ) / (D : ℝ)) = ((X : ℝ) / (D : ℝ)) * (R : ℝ) := by ring
  rw [heq, abs_le]
  constructor
  · nlinarith
  · nlinarith

private lemma selberg_prime_tuple_upper (s : ℕ) (hs : 1 ≤ s) (u : Fin s → ℕ)
    (X z y : ℕ) (hX : 1 ≤ X) (hy : 2 ≤ y) (hyz : y ^ s ≤ z) (Q : ℕ) (hQ : 1 ≤ Q)
    (hQ_small : ∀ p : ℕ, p.Prime → p ≤ s → p ∣ Q)
    (hQ_diff : ∀ i j : Fin s, i ≠ j → ∀ p : ℕ, p.Prime →
      p ∣ Int.natAbs ((u i : ℤ) - (u j : ℤ)) → p ∣ Q) :
    (((Finset.Icc 1 X).filter (fun n ↦ ∀ i : Fin s, Nat.Prime (n + u i))).card : ℝ) ≤
      (z : ℝ) + (z : ℝ) ^ 4 +
        (X : ℝ) * (((Q.primeFactors.card : ℝ) + 1) / Real.log (y : ℝ)) ^ s := by
  have hz1 : 1 ≤ z := le_trans (Nat.one_le_pow s y (by omega)) hyz
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hnonneg_extra : 0 ≤ (z : ℝ) ^ 4 +
      (X : ℝ) * (((Q.primeFactors.card : ℝ) + 1) / Real.log (y : ℝ)) ^ s := by positivity
  -- Check if some prime p ≤ z covers all residue classes mod p
  by_cases hfull : ∃ p ∈ Finset.Icc 1 z, p.Prime ∧ tupleResidueCount u p = p
  · rcases hfull with ⟨p, hp_Icc, hp_prime, hp_full⟩
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hp_le_z : p ≤ z := (Finset.mem_Icc.mp hp_Icc).2
    have hsub : (Finset.Icc 1 X).filter (fun n ↦ ∀ i : Fin s, Nat.Prime (n + u i)) ⊆
        Finset.Icc 1 z := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      refine ⟨hn.1.1, ?_⟩
      by_contra hgt
      have hsurj : Function.Surjective (fun i : Fin s ↦ (u i : ZMod p)) := by
        have hcard : (Finset.univ.image (fun i : Fin s ↦ (u i : ZMod p))).card =
            (Finset.univ : Finset (ZMod p)).card := by
          rw [Finset.card_univ, ZMod.card]; exact hp_full
        have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
        intro x
        have hx : x ∈ Finset.univ.image (fun i : Fin s ↦ (u i : ZMod p)) := heq.symm ▸ Finset.mem_univ x
        rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hsurj (-(n : ZMod p))
      dsimp only at hi
      have hdvd : p ∣ n + u i := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hi, add_neg_cancel]
      have hprime_i := hn.2 i
      have hlt_i : p < n + u i := by omega
      rcases (Nat.dvd_prime hprime_i).mp hdvd with hp1 | hpeq
      · exact hp_prime.ne_one hp1
      · omega
    have hcard_le : (((Finset.Icc 1 X).filter (fun n ↦ ∀ i : Fin s, Nat.Prime (n + u i))).card : ℝ) ≤
        (z : ℝ) := by
      have := Finset.card_le_card hsub
      simpa using (Nat.cast_le (α := ℝ)).mpr this
    linarith
  · -- Main Selberg case: for every prime p ≤ z, 1 ≤ nu u p < p
    push Not at hfull
    have hnu_pos : ∀ p : ℕ, 1 ≤ tupleResidueCount u p := by
      intro p
      have hne : (Finset.univ.image (fun i : Fin s ↦ (u i : ZMod p))).Nonempty := by
        refine ⟨(u ⟨0, by omega⟩ : ZMod p), Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      exact Finset.one_le_card.mpr hne
    have hnu_lt : ∀ p : ℕ, p.Prime → p ≤ z → tupleResidueCount u p < p := by
      intro p hp hpz
      have : NeZero p := ⟨hp.ne_zero⟩
      have hle : tupleResidueCount u p ≤ p := by
        calc
          tupleResidueCount u p ≤ (Finset.univ : Finset (ZMod p)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = p := ZMod.card p
      have hne := hfull p (Finset.mem_Icc.mpr ⟨hp.one_le, hpz⟩) hp
      omega
    set Sz := (Finset.Icc 1 z).filter Squarefree
    let h : ℕ → ℝ := fun d ↦ ∏ p ∈ d.primeFactors, ((tupleResidueCount u p : ℝ) / (p : ℝ))
    let g : ℕ → ℝ := fun d ↦
      ∏ p ∈ d.primeFactors, ((tupleResidueCount u p : ℝ) / ((p : ℝ) - (tupleResidueCount u p : ℝ)))
    let μ : ℕ → ℝ := fun d ↦ (-1 : ℝ) ^ d.primeFactors.card
    have hh_pos : ∀ d : ℕ, d ≤ z → 0 < h d := by
      intro d hd
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have h1 := hnu_pos p
      exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hp_prime.pos)
    have hg_pos : ∀ d : ℕ, d ≤ z → 0 < g d := by
      intro d hd
      refine Finset.prod_pos fun p hp ↦ ?_
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ z := by
        by_cases hd0 : d = 0
        · subst hd0; simp at hp
        · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_primeFactors hp)).trans hd
      have h1 := hnu_pos p
      have h2 := hnu_lt p hp_prime hp_le
      have hsub : (0 : ℝ) < (p : ℝ) - (tupleResidueCount u p : ℝ) := by
        have : (tupleResidueCount u p : ℝ) < (p : ℝ) := Nat.cast_lt.mpr h2
        linarith
      exact div_pos (Nat.cast_pos.mpr (by omega)) hsub
    have h1_mem_Sz : 1 ∈ Sz := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz1⟩, squarefree_one⟩
    set L : ℝ := ∑ r ∈ Sz, g r
    have hL_pos : 0 < L := by
      have hg1 : 0 < g 1 := hg_pos 1 hz1
      have hle : g 1 ≤ L :=
        Finset.single_le_sum (fun r hr ↦ (hg_pos r (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2).le)
          h1_mem_Sz
      linarith
    have hg_mul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → g (a * b) = g a * g b := by
      intro a b ha hb hcop
      dsimp [g]
      rw [Nat.primeFactors_mul ha hb]
      refine Finset.prod_union ?_
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have hp_prime := Nat.prime_of_mem_primeFactors hpa
      have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hcop.gcd_eq_one] at h1
      exact hp_prime.not_dvd_one h1
    have hμ_mul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → μ (a * b) = μ a * μ b := by
      intro a b ha hb hcop
      dsimp [μ]
      rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint, pow_add]
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have hp_prime := Nat.prime_of_mem_primeFactors hpa
      have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hcop.gcd_eq_one] at h1
      exact hp_prime.not_dvd_one h1
    -- Define Selberg weights lam d for d ∈ Sz
    let lam : ℕ → ℝ := fun d ↦
      (μ d / L) * (g d / h d) * ∑ m ∈ Sz.filter (fun m ↦ m ≤ z / d ∧ Nat.Coprime m d), g m
    -- Property 1: lam 1 = 1
    have hlam1 : lam 1 = 1 := by
      have hfilt : Sz.filter (fun m ↦ m ≤ z / 1 ∧ Nat.Coprime m 1) = Sz := by
        ext m
        simp only [Finset.mem_filter, Nat.div_one]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2,
          Nat.coprime_one_right m⟩⟩
      simp only [lam, hfilt, μ, g, h, Nat.primeFactors_one, Finset.card_empty, pow_zero,
        Finset.prod_empty, div_one, mul_one]
      change 1 / L * L = 1
      exact one_div_mul_cancel hL_pos.ne'
    -- Property 2: |lam d| ≤ 1 for d ∈ Sz
    have hlam_abs : ∀ d ∈ Sz, |lam d| ≤ 1 := by
      intro d hd
      have hd_mem := Finset.mem_filter.mp hd
      have hd_bounds := Finset.mem_Icc.mp hd_mem.1
      have hd_sq : Squarefree d := hd_mem.2
      have hgd_div_hd : g d / h d = ∑ a ∈ d.divisors, g a := by
        have h1 : g d / h d = ∏ p ∈ d.primeFactors, (1 + (tupleResidueCount u p : ℝ) /
            ((p : ℝ) - (tupleResidueCount u p : ℝ))) := by
          dsimp [g, h]
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hp_le : p ≤ z := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hd_bounds.2
          have h1 := hnu_pos p
          have h2 := hnu_lt p hp_prime hp_le
          have hnu_ne : (tupleResidueCount u p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
          have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp_prime.pos).ne'
          have hsub_ne : (p : ℝ) - (tupleResidueCount u p : ℝ) ≠ 0 := by
            have : (tupleResidueCount u p : ℝ) < (p : ℝ) := Nat.cast_lt.mpr h2
            linarith
          field_simp [hnu_ne, hp_ne, hsub_ne]
          ring
        rw [h1, Finset.prod_one_add]
        refine Finset.sum_bij (fun T _ ↦ ∏ p ∈ T, p) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Nat.mem_divisors]
          refine ⟨?_, by omega⟩
          rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
          exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hT)
        · intro T₁ hT₁ T₂ hT₂ hEq
          have hpf : ∀ T ∈ d.primeFactors.powerset, (∏ p ∈ T, p).primeFactors = T := by
            intro T hT
            have hT_sub := Finset.mem_powerset.mp hT
            have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hT_sub hp)
            clear hT hT_sub
            induction T using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.prod_insert ha]
              have ha_p := hT_prime a (Finset.mem_insert_self a S)
              have hS_ne : ∏ q ∈ S, q ≠ 0 :=
                (Finset.prod_pos fun q hq ↦ (hT_prime q (Finset.mem_insert_of_mem hq)).pos).ne'
              rw [Nat.primeFactors_mul ha_p.ne_zero hS_ne, ha_p.primeFactors,
                ih fun q hq ↦ hT_prime q (Finset.mem_insert_of_mem hq)]
              ext x; simp
          rw [← hpf T₁ hT₁, ← hpf T₂ hT₂, hEq]
        · intro a ha
          rw [Nat.mem_divisors] at ha
          have ha_sq : Squarefree a := hd_sq.squarefree_of_dvd ha.1
          have hsub : a.primeFactors ⊆ d.primeFactors :=
            Nat.primeFactors_mono ha.1 ha.2
          exact ⟨a.primeFactors, Finset.mem_powerset.mpr hsub, Nat.prod_primeFactors_of_squarefree ha_sq⟩
        · intro T hT
          have hT_sub := Finset.mem_powerset.mp hT
          have hpf : (∏ p ∈ T, p).primeFactors = T := by
            have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hT_sub hp)
            clear hT hT_sub
            induction T using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.prod_insert ha]
              have ha_p := hT_prime a (Finset.mem_insert_self a S)
              have hS_ne : ∏ q ∈ S, q ≠ 0 :=
                (Finset.prod_pos fun q hq ↦ (hT_prime q (Finset.mem_insert_of_mem hq)).pos).ne'
              rw [Nat.primeFactors_mul ha_p.ne_zero hS_ne, ha_p.primeFactors,
                ih fun q hq ↦ hT_prime q (Finset.mem_insert_of_mem hq)]
              ext x; simp
          dsimp [g]; rw [hpf]
      set Md := Sz.filter (fun m ↦ m ≤ z / d ∧ Nat.Coprime m d)
      have hprod_sum_le : (∑ a ∈ d.divisors, g a) * (∑ m ∈ Md, g m) ≤ L := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hmaps : ∀ p ∈ d.divisors ×ˢ Md, p.1 * p.2 ∈ Sz := by
          intro ⟨a, m⟩ hp
          rcases Finset.mem_product.mp hp with ⟨ha, hm⟩
          have ha_dvd := (Nat.mem_divisors.mp ha).1
          have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
          have ha_le : a ≤ d := Nat.le_of_dvd (by omega) ha_dvd
          have hm_mem := Finset.mem_filter.mp hm
          have hm_sz := Finset.mem_filter.mp hm_mem.1
          have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm_sz.1).1
          have hm_le : m ≤ z / d := hm_mem.2.1
          have hm_cop : Nat.Coprime m d := hm_mem.2.2
          have ham_cop : Nat.Coprime a m := (hm_cop.coprime_dvd_right ha_dvd).symm
          have ham_sq : Squarefree (a * m) :=
            (Nat.squarefree_mul ham_cop).mpr ⟨hd_sq.squarefree_of_dvd ha_dvd, hm_sz.2⟩
          have ham_le : a * m ≤ z := by
            calc
              a * m ≤ d * (z / d) := Nat.mul_le_mul ha_le hm_le
              _ ≤ z := Nat.mul_div_le z d
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos hm_pos, ham_le⟩, ham_sq⟩
        have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * p.2)
            ((d.divisors ×ˢ Md : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro ⟨a₁, m₁⟩ hp₁ ⟨a₂, m₂⟩ hp₂ hEq
          rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨ha₁, hm₁⟩
          rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨ha₂, hm₂⟩
          have ha₁_dvd : a₁ ∣ d := (Nat.mem_divisors.mp ha₁).1
          have ha₂_dvd : a₂ ∣ d := (Nat.mem_divisors.mp ha₂).1
          have hm₁_cop : Nat.Coprime m₁ d := (Finset.mem_filter.mp hm₁).2.2
          have hm₂_cop : Nat.Coprime m₂ d := (Finset.mem_filter.mp hm₂).2.2
          dsimp only at hEq
          have hgcd1 : Nat.gcd (a₁ * m₁) d = a₁ := by
            rw [mul_comm a₁ m₁, hm₁_cop.gcd_mul_left_cancel, Nat.gcd_eq_left ha₁_dvd]
          have hgcd2 : Nat.gcd (a₂ * m₂) d = a₂ := by
            rw [mul_comm a₂ m₂, hm₂_cop.gcd_mul_left_cancel, Nat.gcd_eq_left ha₂_dvd]
          have ha_eq : a₁ = a₂ := by rw [← hgcd1, ← hgcd2, hEq]
          have ha₁_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos ha₁_dvd (by omega)
          have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos (by simpa [ha_eq] using hEq)
          exact Prod.ext ha_eq hm_eq
        calc
          ∑ p ∈ d.divisors ×ˢ Md, g p.1 * g p.2
              = ∑ p ∈ d.divisors ×ˢ Md, g (p.1 * p.2) := by
                refine Finset.sum_congr rfl fun ⟨a, m⟩ hp ↦ ?_
                rcases Finset.mem_product.mp hp with ⟨ha, hm⟩
                have ha_dvd := (Nat.mem_divisors.mp ha).1
                have ha_ne : a ≠ 0 := (Nat.pos_of_dvd_of_pos ha_dvd (by omega)).ne'
                have hm_ne : m ≠ 0 := ((Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1 |> fun h ↦ by omega)
                have hcop : Nat.Coprime a m := ((Finset.mem_filter.mp hm).2.2.coprime_dvd_right ha_dvd).symm
                exact (hg_mul a m ha_ne hm_ne hcop).symm
          _ = ∑ n ∈ (d.divisors ×ˢ Md).image (fun p : ℕ × ℕ ↦ p.1 * p.2), g n := by
                rw [Finset.sum_image hinj]
          _ ≤ ∑ n ∈ Sz, g n := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                  (fun n hn _ ↦ (hg_pos n (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).le)
                intro n hn
                rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
                exact hmaps p hp
      have hμ_abs : |μ d| = 1 := by
        dsimp [μ]; rw [abs_pow, abs_neg, abs_one, one_pow]
      have hgd_nonneg : 0 ≤ g d / h d :=
        div_nonneg (hg_pos d hd_bounds.2).le (hh_pos d hd_bounds.2).le
      have hsum_nonneg : 0 ≤ ∑ m ∈ Md, g m :=
        Finset.sum_nonneg fun m hm ↦ (hg_pos m (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2).le
      dsimp only [lam]
      rw [abs_mul, abs_mul, abs_div, hμ_abs, abs_of_pos hL_pos, abs_of_nonneg hgd_nonneg,
        abs_of_nonneg hsum_nonneg, hgd_div_hd, mul_assoc, one_div_mul_eq_div]
      exact (div_le_one hL_pos).mpr hprod_sum_le
    -- Property 3: Diagonalized linear form y_r = ∑_{d ∈ Sz, r ∣ d} lam d * h d = μ r * g r / L
    have hy_eq : ∀ r ∈ Sz, ∑ d ∈ Sz.filter (fun d ↦ r ∣ d), lam d * h d = μ r * g r / L := by
      intro r hr
      have hr_mem := Finset.mem_filter.mp hr
      have hr_bounds := Finset.mem_Icc.mp hr_mem.1
      have hr_sq : Squarefree r := hr_mem.2
      have h1 : ∑ d ∈ Sz.filter (fun d ↦ r ∣ d), lam d * h d =
          (1 / L) * ∑ d ∈ Sz.filter (fun d ↦ r ∣ d),
            ∑ m ∈ Sz.filter (fun m ↦ m ≤ z / d ∧ Nat.Coprime m d), μ d * g (d * m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_sz := (Finset.mem_filter.mp hd).1
        have hd_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hd_sz).1
        have hh_ne : h d ≠ 0 := (hh_pos d hd_bounds.2).ne'
        dsimp only [lam]
        have halg : (μ d / L) * (g d / h d) *
            (∑ m ∈ Sz.filter (fun m ↦ m ≤ z / d ∧ Nat.Coprime m d), g m) * h d =
            (1 / L) * ∑ m ∈ Sz.filter (fun m ↦ m ≤ z / d ∧ Nat.Coprime m d),
              μ d * (g d * g m) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          field_simp [hL_pos.ne', hh_ne]
        rw [halg]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_mem := Finset.mem_filter.mp hm
        have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem.1).1).1
        rw [hg_mul d m (by omega) (by omega) hm_mem.2.2.symm]
      rw [h1]
      -- Swap sums: group pairs (d, m) by n = d * m ∈ Sz.filter (fun n ↦ r ∣ n)
      let Pset := (Sz.filter (fun d ↦ r ∣ d)).sigma
        (fun d ↦ Sz.filter (fun m ↦ m ≤ z / d ∧ Nat.Coprime m d))
      have hswap : ∑ d ∈ Sz.filter (fun d ↦ r ∣ d),
            ∑ m ∈ Sz.filter (fun m ↦ m ≤ z / d ∧ Nat.Coprime m d), μ d * g (d * m) =
          ∑ n ∈ Sz.filter (fun n ↦ r ∣ n),
            g n * ∑ d ∈ n.divisors.filter (fun d ↦ r ∣ d), μ d := by
        have hsig : ∑ d ∈ Sz.filter (fun d ↦ r ∣ d),
              ∑ m ∈ Sz.filter (fun m ↦ m ≤ z / d ∧ Nat.Coprime m d), μ d * g (d * m) =
            ∑ x ∈ Pset, μ x.1 * g (x.1 * x.2) :=
          (Finset.sum_sigma (Sz.filter (fun d ↦ r ∣ d))
            (fun d ↦ Sz.filter (fun m ↦ m ≤ z / d ∧ Nat.Coprime m d))
            (fun x ↦ μ x.1 * g (x.1 * x.2))).symm
        rw [hsig]
        have hmaps : ∀ x ∈ Pset, x.1 * x.2 ∈ Sz.filter (fun n ↦ r ∣ n) := by
          intro ⟨d, m⟩ hx
          rw [Finset.mem_sigma] at hx
          have hd_f := Finset.mem_filter.mp hx.1
          have hd_sz := Finset.mem_filter.mp hd_f.1
          have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd_sz.1).1
          have hm_f := Finset.mem_filter.mp hx.2
          have hm_sz := Finset.mem_filter.mp hm_f.1
          have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm_sz.1).1
          have hdm_le : d * m ≤ z := (Nat.mul_le_mul_left d hm_f.2.1).trans (Nat.mul_div_le z d)
          have hdm_sq : Squarefree (d * m) :=
            (Nat.squarefree_mul hm_f.2.2.symm).mpr ⟨hd_sz.2, hm_sz.2⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm_pos, hdm_le⟩, hdm_sq⟩,
             dvd_mul_of_dvd_left hd_f.2 m⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_f := Finset.mem_filter.mp hn
        have hn_sz := Finset.mem_filter.mp hn_f.1
        have hn_bounds := Finset.mem_Icc.mp hn_sz.1
        have hn_sq : Squarefree n := hn_sz.2
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
        · intro ⟨d, m⟩ hx
          rw [Finset.mem_filter, Finset.mem_sigma] at hx
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨m, hx.2.symm⟩, by omega⟩,
            (Finset.mem_filter.mp hx.1.1).2⟩
        · intro ⟨d₁, m₁⟩ hx₁ ⟨d₂, m₂⟩ hx₂ hEq
          rw [Finset.mem_filter, Finset.mem_sigma] at hx₁ hx₂
          dsimp only at hEq
          have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁.1.1).1).1).1
          have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hd₁_pos (by rw [hx₁.2, ← hx₂.2, hEq])
          exact Sigma.ext hEq (heq_of_eq hm_eq)
        · intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rcases hd.1.1 with ⟨m, hm_eq⟩
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨m, hm_eq⟩ (by omega)
          have hm_dvd : m ∣ n := ⟨d, by rw [hm_eq, mul_comm]⟩
          have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
          have hd_le : d ≤ z := (Nat.le_of_dvd (by omega) ⟨m, hm_eq⟩).trans hn_bounds.2
          have hm_le_z : m ≤ z := (Nat.le_of_dvd (by omega) hm_dvd).trans hn_bounds.2
          have hm_le_div : m ≤ z / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← hm_eq]; exact hn_bounds.2)
          have hcop : Nat.Coprime m d := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
            have h1 : p * p ∣ n := by
              rw [hm_eq]
              exact mul_dvd_mul (dvd_trans hpd (Nat.gcd_dvd_right _ _))
                (dvd_trans hpd (Nat.gcd_dvd_left _ _))
            exact Nat.squarefree_iff_prime_squarefree.mp hn_sq p hp h1
          have hd_sq : Squarefree d := hn_sq.squarefree_of_dvd ⟨m, hm_eq⟩
          have hm_sq : Squarefree m := hn_sq.squarefree_of_dvd hm_dvd
          refine ⟨⟨d, m⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, hm_eq.symm⟩, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_sq⟩, hd.2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le_z⟩, hm_sq⟩, hm_le_div, hcop⟩
        · intro ⟨d, m⟩ hx
          rw [Finset.mem_filter] at hx
          rw [hx.2, mul_comm]
      rw [hswap]
      -- Evaluate inner Möbius sum: ∑_{r ∣ d ∣ n} μ(d) = if n = r then μ(r) else 0
      have hmob : ∀ n ∈ Sz.filter (fun n ↦ r ∣ n),
          ∑ d ∈ n.divisors.filter (fun d ↦ r ∣ d), μ d = if n = r then μ r else 0 := by
        intro n hn
        have hn_f := Finset.mem_filter.mp hn
        have hn_sz := Finset.mem_filter.mp hn_f.1
        have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn_sz.1).1
        have hn_sq : Squarefree n := hn_sz.2
        have hr_sub : r.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hn_f.2 (by omega)
        set Dset := n.primeFactors \ r.primeFactors
        have hbij : ∑ d ∈ n.divisors.filter (fun d ↦ r ∣ d), μ d =
            μ r * ∑ T ∈ Dset.powerset, (-1 : ℝ) ^ T.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun d _ ↦ d.primeFactors \ r.primeFactors) ?_ ?_ ?_ ?_
          · intro d hd
            rw [Finset.mem_powerset]
            have hd_dvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
            exact Finset.sdiff_subset_sdiff (Nat.primeFactors_mono hd_dvd (by omega)) Subset.rfl
          · intro d₁ hd₁ d₂ hd₂ hEq
            have hd₁_f := Finset.mem_filter.mp hd₁
            have hd₂_f := Finset.mem_filter.mp hd₂
            have hd₁_dvd := (Nat.mem_divisors.mp hd₁_f.1).1
            have hd₂_dvd := (Nat.mem_divisors.mp hd₂_f.1).1
            have hd₁_sq : Squarefree d₁ := hn_sq.squarefree_of_dvd hd₁_dvd
            have hd₂_sq : Squarefree d₂ := hn_sq.squarefree_of_dvd hd₂_dvd
            have hr_sub₁ : r.primeFactors ⊆ d₁.primeFactors :=
              Nat.primeFactors_mono hd₁_f.2 (Nat.pos_of_dvd_of_pos hd₁_dvd (by omega)).ne'
            have hr_sub₂ : r.primeFactors ⊆ d₂.primeFactors :=
              Nat.primeFactors_mono hd₂_f.2 (Nat.pos_of_dvd_of_pos hd₂_dvd (by omega)).ne'
            have hpf_eq : d₁.primeFactors = d₂.primeFactors := by
              rw [← Finset.sdiff_union_of_subset hr_sub₁, ← Finset.sdiff_union_of_subset hr_sub₂, hEq]
            rw [← Nat.prod_primeFactors_of_squarefree hd₁_sq,
              ← Nat.prod_primeFactors_of_squarefree hd₂_sq, hpf_eq]
          · intro T hT
            have hT_sub := Finset.mem_powerset.mp hT
            let d := ∏ p ∈ r.primeFactors ∪ T, p
            have hU_sub : r.primeFactors ∪ T ⊆ n.primeFactors :=
              Finset.union_subset hr_sub (hT_sub.trans Finset.sdiff_subset)
            have hU_pf : d.primeFactors = r.primeFactors ∪ T := by
              have hprime : ∀ p ∈ r.primeFactors ∪ T, p.Prime :=
                fun p hp ↦ Nat.prime_of_mem_primeFactors (hU_sub hp)
              dsimp only [d]
              generalize r.primeFactors ∪ T = U at hprime ⊢
              induction U using Finset.induction_on with
              | empty => simp
              | insert a S ha ih =>
                rw [Finset.prod_insert ha]
                have ha_p := hprime a (Finset.mem_insert_self a S)
                have hS_ne : ∏ q ∈ S, q ≠ 0 :=
                  (Finset.prod_pos fun q hq ↦ (hprime q (Finset.mem_insert_of_mem hq)).pos).ne'
                rw [Nat.primeFactors_mul ha_p.ne_zero hS_ne, ha_p.primeFactors,
                  ih fun q hq ↦ hprime q (Finset.mem_insert_of_mem hq)]
                ext x; simp
            have hd_dvd : d ∣ n := by
              rw [← Nat.prod_primeFactors_of_squarefree hn_sq]
              exact Finset.prod_dvd_prod_of_subset _ _ _ hU_sub
            have hr_dvd : r ∣ d := by
              rw [← Nat.prod_primeFactors_of_squarefree hr_sq]
              exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
            have hdisj : Disjoint T r.primeFactors :=
              Finset.disjoint_of_subset_left hT_sub Finset.sdiff_disjoint
            refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, hr_dvd⟩, ?_⟩
            rw [hU_pf, Finset.union_sdiff_cancel_left hdisj.symm]
          · intro d hd
            have hd_f := Finset.mem_filter.mp hd
            have hd_dvd := (Nat.mem_divisors.mp hd_f.1).1
            have hr_sub_d : r.primeFactors ⊆ d.primeFactors :=
              Nat.primeFactors_mono hd_f.2 (Nat.pos_of_dvd_of_pos hd_dvd (by omega)).ne'
            dsimp only [μ]
            rw [← pow_add]
            congr 1
            have hcard := Finset.card_sdiff_add_card_eq_card hr_sub_d
            omega
        rw [hbij]
        have hpow_sum : ∑ T ∈ Dset.powerset, (-1 : ℝ) ^ T.card = if Dset = ∅ then 1 else 0 := by
          have h1 : ∑ T ∈ Dset.powerset, (-1 : ℝ) ^ T.card = ∏ _p ∈ Dset, (1 + (-1 : ℝ)) := by
            rw [Finset.prod_one_add]
            refine Finset.sum_congr rfl fun T _ ↦ by simp
          rw [h1]
          split_ifs with hE
          · simp [hE]
          · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hE
            exact Finset.prod_eq_zero hp (by norm_num)
        rw [hpow_sum]
        have hiff : Dset = ∅ ↔ n = r := by
          constructor
          · intro hE
            have hpf_eq : n.primeFactors = r.primeFactors :=
              Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hE) hr_sub
            rw [← Nat.prod_primeFactors_of_squarefree hn_sq,
              ← Nat.prod_primeFactors_of_squarefree hr_sq, hpf_eq]
          · rintro rfl; simp [Dset]
        rw [if_congr hiff rfl rfl]
        split_ifs <;> ring
      have hsum_collapse : ∑ n ∈ Sz.filter (fun n ↦ r ∣ n),
          g n * ∑ d ∈ n.divisors.filter (fun d ↦ r ∣ d), μ d = g r * μ r := by
        calc
          ∑ n ∈ Sz.filter (fun n ↦ r ∣ n), g n * ∑ d ∈ n.divisors.filter (fun d ↦ r ∣ d), μ d
              = ∑ n ∈ Sz.filter (fun n ↦ r ∣ n), if n = r then g n * μ r else 0 := by
                refine Finset.sum_congr rfl fun n hn ↦ ?_
                rw [hmob n hn]; split_ifs <;> ring
          _ = g r * μ r := by
                rw [Finset.sum_ite_eq']
                simp [hr]
      rw [hsum_collapse]
      ring
    -- Property 4: Quadratic form = 1 / L
    have hquad : ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, lam d₁ * lam d₂ * h (Nat.lcm d₁ d₂) = 1 / L := by
      have hh_lcm : ∀ d₁ ∈ Sz, ∀ d₂ ∈ Sz,
          h (Nat.lcm d₁ d₂) = h d₁ * h d₂ * ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (g r)⁻¹ := by
        intro d₁ hd₁ d₂ hd₂
        have hd₁_sz := Finset.mem_filter.mp hd₁
        have hd₂_sz := Finset.mem_filter.mp hd₂
        have hd₁_bounds := Finset.mem_Icc.mp hd₁_sz.1
        have hd₂_bounds := Finset.mem_Icc.mp hd₂_sz.1
        have hg_sq : Squarefree (Nat.gcd d₁ d₂) :=
          hd₁_sz.2.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
        have hgcd_pos : 1 ≤ Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (by omega)
        have hgcd_le : Nat.gcd d₁ d₂ ≤ z :=
          (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ d₂)).trans hd₁_bounds.2
        have hprod_rel : h (Nat.lcm d₁ d₂) * h (Nat.gcd d₁ d₂) = h d₁ * h d₂ := by
          dsimp only [h]
          rw [primeFactors_lcm_of_pos (by omega) (by omega),
            Nat.primeFactors_gcd (by omega) (by omega)]
          exact Finset.prod_union_inter
        have hinv_h : (h (Nat.gcd d₁ d₂))⁻¹ = ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (g r)⁻¹ := by
          have h1 : (h (Nat.gcd d₁ d₂))⁻¹ =
              ∏ p ∈ (Nat.gcd d₁ d₂).primeFactors,
                (1 + ((tupleResidueCount u p : ℝ) /
                  ((p : ℝ) - (tupleResidueCount u p : ℝ)))⁻¹) := by
            dsimp only [h]
            rw [← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun p hp ↦ ?_
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            have hp_le : p ≤ z :=
              (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hgcd_le
            have h1 := hnu_pos p
            have h2 := hnu_lt p hp_prime hp_le
            have hnu_ne : (tupleResidueCount u p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
            have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp_prime.pos).ne'
            have hsub_ne : (p : ℝ) - (tupleResidueCount u p : ℝ) ≠ 0 := by
              have : (tupleResidueCount u p : ℝ) < (p : ℝ) := Nat.cast_lt.mpr h2
              linarith
            field_simp [hnu_ne, hp_ne, hsub_ne]
            ring
          rw [h1, Finset.prod_one_add]
          refine Finset.sum_bij (fun T _ ↦ ∏ p ∈ T, p) ?_ ?_ ?_ ?_
          · intro T hT
            rw [Nat.mem_divisors]
            refine ⟨?_, by omega⟩
            rw [← Nat.prod_primeFactors_of_squarefree hg_sq]
            exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hT)
          · intro T₁ hT₁ T₂ hT₂ hEq
            have hpf : ∀ T ∈ (Nat.gcd d₁ d₂).primeFactors.powerset, (∏ p ∈ T, p).primeFactors = T := by
              intro T hT
              have hT_sub := Finset.mem_powerset.mp hT
              have hT_p : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hT_sub hp)
              clear hT hT_sub
              induction T using Finset.induction_on with
              | empty => simp
              | insert a S ha ih =>
                rw [Finset.prod_insert ha]
                have ha_p := hT_p a (Finset.mem_insert_self a S)
                have hS_ne : ∏ q ∈ S, q ≠ 0 :=
                  (Finset.prod_pos fun q hq ↦ (hT_p q (Finset.mem_insert_of_mem hq)).pos).ne'
                rw [Nat.primeFactors_mul ha_p.ne_zero hS_ne, ha_p.primeFactors,
                  ih fun q hq ↦ hT_p q (Finset.mem_insert_of_mem hq)]
                ext x; simp
            rw [← hpf T₁ hT₁, ← hpf T₂ hT₂, hEq]
          · intro r hr
            rw [Nat.mem_divisors] at hr
            have hr_sq := hg_sq.squarefree_of_dvd hr.1
            exact ⟨r.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hr.1 hr.2),
              Nat.prod_primeFactors_of_squarefree hr_sq⟩
          · intro T hT
            have hT_sub := Finset.mem_powerset.mp hT
            have hpf : (∏ p ∈ T, p).primeFactors = T := by
              have hT_p : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hT_sub hp)
              clear hT hT_sub
              induction T using Finset.induction_on with
              | empty => simp
              | insert a S ha ih =>
                rw [Finset.prod_insert ha]
                have ha_p := hT_p a (Finset.mem_insert_self a S)
                have hS_ne : ∏ q ∈ S, q ≠ 0 :=
                  (Finset.prod_pos fun q hq ↦ (hT_p q (Finset.mem_insert_of_mem hq)).pos).ne'
                rw [Nat.primeFactors_mul ha_p.ne_zero hS_ne, ha_p.primeFactors,
                  ih fun q hq ↦ hT_p q (Finset.mem_insert_of_mem hq)]
                ext x; simp
            dsimp only [g]
            rw [hpf, Finset.prod_inv_distrib]
        have hh_ne : h (Nat.gcd d₁ d₂) ≠ 0 := (hh_pos _ hgcd_le).ne'
        rw [← hinv_h]
        calc
          h (Nat.lcm d₁ d₂) = (h (Nat.lcm d₁ d₂) * h (Nat.gcd d₁ d₂)) * (h (Nat.gcd d₁ d₂))⁻¹ := by
            field_simp [hh_ne]
          _ = h d₁ * h d₂ * (h (Nat.gcd d₁ d₂))⁻¹ := by rw [hprod_rel]
      calc
        ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, lam d₁ * lam d₂ * h (Nat.lcm d₁ d₂)
            = ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, ∑ r ∈ Sz,
                if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * h d₁) * (lam d₂ * h d₂) else 0 := by
              refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
              rw [hh_lcm d₁ hd₁ d₂ hd₂, ← Finset.sum_filter,
                show lam d₁ * lam d₂ * (h d₁ * h d₂ * ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (g r)⁻¹) =
                  ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (g r)⁻¹ * (lam d₁ * h d₁) * (lam d₂ * h d₂) by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ by ring]
              refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
              ext r
              have hd₁_sz := Finset.mem_filter.mp hd₁
              have hd₁_bounds := Finset.mem_Icc.mp hd₁_sz.1
              have hd₂_sz := Finset.mem_filter.mp hd₂
              have hd₂_bounds := Finset.mem_Icc.mp hd₂_sz.1
              simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff,
                ne_eq, Nat.gcd_eq_zero_iff, not_and]
              constructor
              · rintro ⟨⟨h1, h2⟩, _⟩
                have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos h1 (by omega)
                have hr_le : r ≤ z := (Nat.le_of_dvd (by omega) h1).trans hd₁_bounds.2
                exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩,
                  hd₁_sz.2.squarefree_of_dvd h1⟩, h1, h2⟩
              · rintro ⟨_, h1, h2⟩
                exact ⟨⟨h1, h2⟩, fun h0 _ ↦ by omega⟩
        _ = ∑ r ∈ Sz, (g r)⁻¹ * (∑ d ∈ Sz.filter (fun d ↦ r ∣ d), lam d * h d) ^ 2 := by
              have hswap1 : ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, ∑ r ∈ Sz,
                  (if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * h d₁) * (lam d₂ * h d₂) else 0) =
                  ∑ r ∈ Sz, ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz,
                    if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * h d₁) * (lam d₂ * h d₂) else 0 := by
                calc
                  ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, ∑ r ∈ Sz,
                      (if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * h d₁) * (lam d₂ * h d₂) else 0)
                      = ∑ d₁ ∈ Sz, ∑ r ∈ Sz, ∑ d₂ ∈ Sz,
                          if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * h d₁) * (lam d₂ * h d₂) else 0 :=
                        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                  _ = ∑ r ∈ Sz, ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz,
                        if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * h d₁) * (lam d₂ * h d₂) else 0 :=
                        Finset.sum_comm
              rw [hswap1]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              have hinner : ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz,
                  (if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * h d₁) * (lam d₂ * h d₂) else 0) =
                  ∑ d₁ ∈ Sz.filter (fun d ↦ r ∣ d), ∑ d₂ ∈ Sz.filter (fun d ↦ r ∣ d),
                    (g r)⁻¹ * (lam d₁ * h d₁) * (lam d₂ * h d₂) := by
                conv_rhs => rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
                split_ifs with h1
                · conv_rhs => rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun d₂ _ ↦ by simp [h1]
                · exact Finset.sum_eq_zero fun d₂ _ ↦ by simp [h1]
              rw [hinner, sq, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
        _ = 1 / L := by
              have hterm : ∀ r ∈ Sz,
                  (g r)⁻¹ * (∑ d ∈ Sz.filter (fun d ↦ r ∣ d), lam d * h d) ^ 2 = g r / L ^ 2 := by
                intro r hr
                rw [hy_eq r hr]
                have hr_le : r ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
                have hgr_ne : g r ≠ 0 := (hg_pos r hr_le).ne'
                have hμ_sq : (μ r) ^ 2 = 1 := by
                  dsimp only [μ]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
                calc
                  (g r)⁻¹ * (μ r * g r / L) ^ 2
                      = (g r)⁻¹ * ((μ r) ^ 2 * (g r) ^ 2 / L ^ 2) := by ring
                  _ = (g r)⁻¹ * (1 * (g r) ^ 2 / L ^ 2) := by rw [hμ_sq]
                  _ = g r / L ^ 2 := by field_simp [hgr_ne, hL_pos.ne']
              rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
              change L / L ^ 2 = 1 / L
              field_simp [hL_pos.ne']
    -- Step 5: Selberg upper bound via squaring the sieve weight
    set Sgood := (Finset.Icc 1 X).filter (fun n ↦ ∀ i : Fin s, Nat.Prime (n + u i))
    set Ssmall := Sgood.filter (fun n ↦ n ≤ z)
    set Sbig := Sgood.filter (fun n ↦ z < n)
    have hcard_split : (Sgood.card : ℝ) = (Ssmall.card : ℝ) + (Sbig.card : ℝ) := by
      have hunion : Sgood = Ssmall ∪ Sbig := by
        ext n
        by_cases hnz : n ≤ z
        · have hnot : ¬ z < n := by omega
          simp [Ssmall, Sbig, hnz, hnot]
        · have hgt : z < n := by omega
          simp [Ssmall, Sbig, hnz, hgt]
      have hdisj : Disjoint Ssmall Sbig := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Ssmall, Sbig, Finset.mem_filter] at h1 h2; omega
      have hnat : Sgood.card = Ssmall.card + Sbig.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      exact_mod_cast hnat
    have hsmall_le : (Ssmall.card : ℝ) ≤ (z : ℝ) := by
      have hsub : Ssmall ⊆ Finset.Icc 1 z := by
        intro n hn
        simp only [Ssmall, Sgood, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨hn.1.1.1, hn.2⟩
      have := Finset.card_le_card hsub
      simpa using (Nat.cast_le (α := ℝ)).mpr this
    have hbig_le_sq : (Sbig.card : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 X,
          (∑ d ∈ Sz.filter (fun d ↦ d ∣ ∏ i : Fin s, (n + u i)), lam d) ^ 2 := by
      have hSbig_sub : Sbig ⊆ Finset.Icc 1 X := fun n hn ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      calc
        (Sbig.card : ℝ) = ∑ _n ∈ Sbig, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Sbig, (∑ d ∈ Sz.filter (fun d ↦ d ∣ ∏ i : Fin s, (n + u i)), lam d) ^ 2 := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hn_f := Finset.mem_filter.mp hn
              have hn_gt : z < n := hn_f.2
              have hn_prime : ∀ i : Fin s, Nat.Prime (n + u i) := (Finset.mem_filter.mp hn_f.1).2
              have hfilt_eq : Sz.filter (fun d ↦ d ∣ ∏ i : Fin s, (n + u i)) = {1} := by
                ext d
                simp only [Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨hd_sz, hd_dvd⟩
                  by_contra hd_ne1
                  have hd_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hd_sz).1
                  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hd_ne1
                  have hp_le_z : p ≤ z := (Nat.le_of_dvd (by omega) hp_dvd).trans hd_bounds.2
                  have hp_prod : p ∣ ∏ i : Fin s, (n + u i) := dvd_trans hp_dvd hd_dvd
                  rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hp_prod
                  rcases hp_prod with ⟨i, _, hpi⟩
                  rcases (Nat.dvd_prime (hn_prime i)).mp hpi with hp1 | hpeq
                  · exact hp_prime.ne_one hp1
                  · omega
                · rintro rfl
                  exact ⟨h1_mem_Sz, one_dvd _⟩
              rw [hfilt_eq, Finset.sum_singleton, hlam1, one_pow]
        _ ≤ ∑ n ∈ Finset.Icc 1 X,
              (∑ d ∈ Sz.filter (fun d ↦ d ∣ ∏ i : Fin s, (n + u i)), lam d) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hSbig_sub (fun _ _ _ ↦ sq_nonneg _)
    -- Expand squared sieve sum
    have hsq_expand : ∑ n ∈ Finset.Icc 1 X,
          (∑ d ∈ Sz.filter (fun d ↦ d ∣ ∏ i : Fin s, (n + u i)), lam d) ^ 2 =
        ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, lam d₁ * lam d₂ *
          (((Finset.Icc 1 X).filter (fun n ↦ Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i))).card : ℝ) := by
      calc
        ∑ n ∈ Finset.Icc 1 X,
            (∑ d ∈ Sz.filter (fun d ↦ d ∣ ∏ i : Fin s, (n + u i)), lam d) ^ 2
            = ∑ n ∈ Finset.Icc 1 X, ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz,
                if Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i) then lam d₁ * lam d₂ else 0 := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
              split_ifs with h1
              · rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
                have hiff : Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i) ↔
                    d₂ ∣ ∏ i : Fin s, (n + u i) := by
                  rw [Nat.lcm_dvd_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h1, h⟩⟩
                simp [hiff]
              · refine (Finset.sum_eq_zero fun d₂ _ ↦ ?_).symm
                have hnot : ¬ Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i) := by
                  rw [Nat.lcm_dvd_iff]; exact fun h ↦ h1 h.1
                simp [hnot]
        _ = ∑ d₁ ∈ Sz, ∑ n ∈ Finset.Icc 1 X, ∑ d₂ ∈ Sz,
              if Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i) then lam d₁ * lam d₂ else 0 := Finset.sum_comm
        _ = ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, ∑ n ∈ Finset.Icc 1 X,
              if Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i) then lam d₁ * lam d₂ else 0 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, lam d₁ * lam d₂ *
              (((Finset.Icc 1 X).filter (fun n ↦ Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i))).card : ℝ) := by
              refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Split main term + error term
    have hselberg_bound :
        ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, lam d₁ * lam d₂ *
          (((Finset.Icc 1 X).filter (fun n ↦ Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i))).card : ℝ) ≤
        (X : ℝ) / L + (z : ℝ) ^ 4 := by
      have hterm_le : ∀ d₁ ∈ Sz, ∀ d₂ ∈ Sz,
          lam d₁ * lam d₂ *
            (((Finset.Icc 1 X).filter (fun n ↦ Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i))).card : ℝ) ≤
          (X : ℝ) * (lam d₁ * lam d₂ * h (Nat.lcm d₁ d₂)) + (z : ℝ) ^ 2 := by
        intro d₁ hd₁ d₂ hd₂
        have hd₁_sz := Finset.mem_filter.mp hd₁
        have hd₂_sz := Finset.mem_filter.mp hd₂
        have hd₁_b := Finset.mem_Icc.mp hd₁_sz.1
        have hd₂_b := Finset.mem_Icc.mp hd₂_sz.1
        set D := Nat.lcm d₁ d₂
        have hD_sq : Squarefree D := squarefree_lcm hd₁_sz.2 hd₂_sz.2
        have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        have hD_le : D ≤ z * z :=
          (Nat.lcm_le_mul (by omega) (by omega)).trans (Nat.mul_le_mul hd₁_b.2 hd₂_b.2)
        have hP_mod : ∀ a b, a % D = b % D →
            (D ∣ ∏ i : Fin s, (a + u i) ↔ D ∣ ∏ i : Fin s, (b + u i)) := by
          intro a b hab
          have hmod : (∏ i : Fin s, (a + u i)) ≡ (∏ i : Fin s, (b + u i)) [MOD D] :=
            modEq_finset_prod fun i _ ↦ Nat.ModEq.add_right (u i) hab
          exact Nat.ModEq.dvd_iff hmod (dvd_refl D)
        have happrox := count_Icc_dvd_approx (X := X) hD_pos (fun n ↦ D ∣ ∏ i : Fin s, (n + u i)) hP_mod
        have hR_eq : ((Finset.range D).filter (fun a ↦ D ∣ ∏ i : Fin s, (a + u i))).card =
            ∏ p ∈ D.primeFactors, tupleResidueCount u p := crt_residue_card u D hD_sq
        have hR_div_D : (((Finset.range D).filter (fun a ↦ D ∣ ∏ i : Fin s, (a + u i))).card : ℝ) /
            (D : ℝ) = h D := by
          rw [hR_eq]
          have hD_prod : (D : ℝ) = ∏ p ∈ D.primeFactors, (p : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hD_sq]
          rw [hD_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
        have hR_le_z2 : (((Finset.range D).filter (fun a ↦ D ∣ ∏ i : Fin s, (a + u i))).card : ℝ) ≤
            (z : ℝ) ^ 2 := by
          have h1 : ((Finset.range D).filter (fun a ↦ D ∣ ∏ i : Fin s, (a + u i))).card ≤ D := by
            calc
              ((Finset.range D).filter _).card ≤ (Finset.range D).card := Finset.card_filter_le _ _
              _ = D := Finset.card_range D
          have h2 : ((Finset.range D).filter (fun a ↦ D ∣ ∏ i : Fin s, (a + u i))).card ≤ z * z :=
            h1.trans hD_le
          have h3 : (((Finset.range D).filter (fun a ↦ D ∣ ∏ i : Fin s, (a + u i))).card : ℝ) ≤
              ((z * z : ℕ) : ℝ) := Nat.cast_le.mpr h2
          simpa [sq] using h3
        dsimp only at happrox
        rw [hR_div_D] at happrox
        set C := (((Finset.Icc 1 X).filter (fun n ↦ D ∣ ∏ i : Fin s, (n + u i))).card : ℝ)
        have hdiff_abs : |C - (X : ℝ) * h D| ≤ (z : ℝ) ^ 2 := happrox.trans hR_le_z2
        have hlam1_abs : |lam d₁| ≤ 1 := hlam_abs d₁ hd₁
        have hlam2_abs : |lam d₂| ≤ 1 := hlam_abs d₂ hd₂
        have hprod_abs : |lam d₁ * lam d₂| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (lam d₁), abs_nonneg (lam d₂)]
        have herr : |lam d₁ * lam d₂ * (C - (X : ℝ) * h D)| ≤ (z : ℝ) ^ 2 := by
          rw [abs_mul]
          nlinarith [abs_nonneg (lam d₁ * lam d₂), abs_nonneg (C - (X : ℝ) * h D)]
        have herr' := (abs_le.mp herr).2
        linarith
      calc
        ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, lam d₁ * lam d₂ *
            (((Finset.Icc 1 X).filter (fun n ↦ Nat.lcm d₁ d₂ ∣ ∏ i : Fin s, (n + u i))).card : ℝ)
            ≤ ∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, ((X : ℝ) * (lam d₁ * lam d₂ * h (Nat.lcm d₁ d₂)) + (z : ℝ) ^ 2) :=
              Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ hterm_le d₁ hd₁ d₂ hd₂
        _ = (X : ℝ) * (∑ d₁ ∈ Sz, ∑ d₂ ∈ Sz, lam d₁ * lam d₂ * h (Nat.lcm d₁ d₂)) +
              (Sz.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
              ring
        _ = (X : ℝ) / L + (Sz.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
              rw [hquad]; ring
        _ ≤ (X : ℝ) / L + (z : ℝ) ^ 4 := by
              have hSz_le : (Sz.card : ℝ) ≤ (z : ℝ) := by
                have := Finset.card_le_card (Finset.filter_subset Squarefree (Finset.Icc 1 z))
                simpa using (Nat.cast_le (α := ℝ)).mpr this
              have hSz_sq : (Sz.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hSz_le 2
              nlinarith [sq_nonneg (z : ℝ)]
    -- Step 6: Lower bound L using rad_pow_selberg_L_lower + smooth_coprime_harmonic_lower
    have hL_lower : (Real.log (y : ℝ) / ((Q.primeFactors.card : ℝ) + 1)) ^ s ≤ L := by
      set Acop := (Finset.Icc 1 z).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r Q)
      have hAcop_sub : Acop ⊆ Sz := by
        intro r hr
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, hr.2.1⟩
      have hg_eq_s : ∀ r ∈ Acop, g r = ∏ p ∈ r.primeFactors, ((s : ℝ) / ((p : ℝ) - (s : ℝ))) := by
        intro r hr
        have hr_cop : Nat.Coprime r Q := (Finset.mem_filter.mp hr).2.2
        dsimp only [g]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_not_Q : ¬ (p ∣ Q) := by
          intro hpd
          have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd
          rw [hr_cop.gcd_eq_one] at h1
          exact hp_prime.not_dvd_one h1
        have hnu_eq_s : tupleResidueCount u p = s := by
          dsimp only [tupleResidueCount]
          have hinj : Function.Injective (fun i : Fin s ↦ (u i : ZMod p)) := by
            intro i j hij
            by_contra hne
            have hsub0 : (((u i : ℤ) - (u j : ℤ) : ℤ) : ZMod p) = 0 := by
              push_cast
              exact sub_eq_zero.mpr hij
            have hdvd_int : (p : ℤ) ∣ ((u i : ℤ) - (u j : ℤ)) :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub0
            have hdvd_nat : p ∣ Int.natAbs ((u i : ℤ) - (u j : ℤ)) :=
              Int.natCast_dvd.mp hdvd_int
            exact hp_not_Q (hQ_diff i j hne p hp_prime hdvd_nat)
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        rw [hnu_eq_s]
      have hprod_Q_ge : ((Q.primeFactors.card : ℝ) + 1)⁻¹ ≤
          ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) :=
        prod_one_sub_inv_ge_inv_card_add_one Q.primeFactors
          fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      have hharm : Real.log (y : ℝ) / ((Q.primeFactors.card : ℝ) + 1) ≤
          ∑ m ∈ (Finset.Icc 1 y).filter (fun m ↦ Nat.Coprime m Q), (1 : ℝ) / (m : ℝ) := by
        calc
          Real.log (y : ℝ) / ((Q.primeFactors.card : ℝ) + 1)
              = ((Q.primeFactors.card : ℝ) + 1)⁻¹ * Real.log (y : ℝ) := by ring
          _ ≤ (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)) * Real.log (y : ℝ) :=
                mul_le_mul_of_nonneg_right hprod_Q_ge hlog_pos.le
          _ ≤ ∑ m ∈ (Finset.Icc 1 y).filter (fun m ↦ Nat.Coprime m Q), (1 : ℝ) / (m : ℝ) :=
                smooth_coprime_harmonic_lower Q y hQ (by omega)
      calc
        (Real.log (y : ℝ) / ((Q.primeFactors.card : ℝ) + 1)) ^ s
            ≤ (∑ m ∈ (Finset.Icc 1 y).filter (fun m ↦ Nat.Coprime m Q), (1 : ℝ) / (m : ℝ)) ^ s :=
              pow_le_pow_left₀ (by positivity) hharm s
        _ ≤ ∑ r ∈ Acop, ∏ p ∈ r.primeFactors, ((s : ℝ) / ((p : ℝ) - (s : ℝ))) :=
              rad_pow_selberg_L_lower s y z Q hs (by omega) hQ hyz hQ_small
        _ = ∑ r ∈ Acop, g r := (Finset.sum_congr rfl hg_eq_s).symm
        _ ≤ ∑ r ∈ Sz, g r := Finset.sum_le_sum_of_subset_of_nonneg hAcop_sub
              (fun r hr _ ↦ (hg_pos r (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2).le)
    have hX_div_L : (X : ℝ) / L ≤
        (X : ℝ) * (((Q.primeFactors.card : ℝ) + 1) / Real.log (y : ℝ)) ^ s := by
      have hbase_pos : 0 < (Real.log (y : ℝ) / ((Q.primeFactors.card : ℝ) + 1)) ^ s := by positivity
      have h1 : (L)⁻¹ ≤ ((Real.log (y : ℝ) / ((Q.primeFactors.card : ℝ) + 1)) ^ s)⁻¹ :=
        inv_anti₀ hbase_pos hL_lower
      have h2 : ((Real.log (y : ℝ) / ((Q.primeFactors.card : ℝ) + 1)) ^ s)⁻¹ =
          (((Q.primeFactors.card : ℝ) + 1) / Real.log (y : ℝ)) ^ s := by
        rw [← inv_pow, inv_div]
      rw [div_eq_mul_inv, ← h2]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg X)
    calc
      (Sgood.card : ℝ) = (Ssmall.card : ℝ) + (Sbig.card : ℝ) := hcard_split
      _ ≤ (z : ℝ) + ((X : ℝ) / L + (z : ℝ) ^ 4) := by
            linarith [hsmall_le, hbig_le_sq, hsq_expand, hselberg_bound]
      _ ≤ (z : ℝ) + (z : ℝ) ^ 4 +
            (X : ℝ) * (((Q.primeFactors.card : ℝ) + 1) / Real.log (y : ℝ)) ^ s := by
            linarith

/-! ### Part 2b: Cosine Product Expansion, Test Function, and Prime Linear-Relation Bounds -/

private lemma log_one_add_le_sub_sq_div_four (x : ℝ) (hx1 : -1 / 2 ≤ x) (hx2 : x ≤ 1 / 2) :
    Real.log (1 + x) ≤ x - x ^ 2 / 4 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 2 / 4 - Real.log (1 + t)
  have hderiv : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (t * (1 - t) / (2 * (1 + t))) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa [show (2 * t) / 4 = t / 2 by ring] using hsq.div_const 4
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      simpa using hlin.log h1t.ne'
    have hsub := (hd1.sub hd2).sub hd3
    convert hsub using 1
    field_simp [h1t.ne']
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hgnonneg : 0 ≤ g x := by
    by_cases hx0 : 0 ≤ x
    · have hmono : MonotoneOn g (Icc (0 : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
        · intro t ht
          exact (hderiv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t ⟨by linarith [ht.1], ht.2.le⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hderiv t ⟨by linarith [ht.1], ht.2.le⟩).deriv]
          have h1 : 0 ≤ t := ht.1.le
          have h2 : 0 ≤ 1 - t := by linarith [ht.2]
          have h3 : 0 < 2 * (1 + t) := by linarith [ht.1]
          positivity
      rw [← hg0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx2⟩ hx0
    · have hanti : AntitoneOn g (Icc (-1 / 2 : ℝ) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0) ?_ ?_ ?_
        · intro t ht
          exact (hderiv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hderiv t ⟨ht.1.le, by linarith [ht.2]⟩).deriv]
          have h1 : t ≤ 0 := ht.2.le
          have h2 : 0 ≤ 1 - t := by linarith [ht.2]
          have h3 : 0 < 2 * (1 + t) := by linarith [ht.1]
          have hnum : t * (1 - t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
          exact div_nonpos_of_nonpos_of_nonneg hnum h3.le
      rw [← hg0]
      exact hanti ⟨hx1, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
  dsimp only [g] at hgnonneg
  linarith

private noncomputable def testFunc (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.cos (2 * Real.pi * t) - (1 / 32 : ℝ) * Real.cos (4 * Real.pi * t)

private lemma testFunc_fract (t : ℝ) : testFunc (Int.fract t) = testFunc t := by
  simp only [testFunc, Int.fract]
  have h1 : 2 * Real.pi * (t - (⌊t⌋ : ℝ)) = 2 * Real.pi * t - (⌊t⌋ : ℝ) * (2 * Real.pi) := by ring
  have h2 : 4 * Real.pi * (t - (⌊t⌋ : ℝ)) =
      4 * Real.pi * t - ((2 * ⌊t⌋ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [h1, h2, Real.cos_sub_int_mul_two_pi, Real.cos_sub_int_mul_two_pi]

private lemma testFunc_abs_le_one (t : ℝ) : |testFunc t| ≤ 1 := by
  dsimp only [testFunc]
  have h1 : |Real.cos (2 * Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.cos (4 * Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
  have htri := abs_sub ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * t))
    ((1 / 32 : ℝ) * Real.cos (4 * Real.pi * t))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)] at htri
  linarith

private lemma testFunc_lipschitz (x y : ℝ) : |testFunc x - testFunc y| ≤ 4 * |x - y| := by
  have hcos : ∀ a b : ℝ, |Real.cos a - Real.cos b| ≤ |a - b| := by
    intro a b
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  have h1 : |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| ≤
      2 * Real.pi * |x - y| := by
    calc
      |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)|
          ≤ |2 * Real.pi * x - 2 * Real.pi * y| := hcos _ _
      _ = |(2 * Real.pi) * (x - y)| := by congr 1; ring
      _ = |2 * Real.pi| * |x - y| := abs_mul _ _
      _ = 2 * Real.pi * |x - y| := by rw [abs_of_pos (mul_pos two_pos Real.pi_pos)]
  have h2 : |Real.cos (4 * Real.pi * x) - Real.cos (4 * Real.pi * y)| ≤
      4 * Real.pi * |x - y| := by
    calc
      |Real.cos (4 * Real.pi * x) - Real.cos (4 * Real.pi * y)|
          ≤ |4 * Real.pi * x - 4 * Real.pi * y| := hcos _ _
      _ = |(4 * Real.pi) * (x - y)| := by congr 1; ring
      _ = |4 * Real.pi| * |x - y| := abs_mul _ _
      _ = 4 * Real.pi * |x - y| := by rw [abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  have hdiff : testFunc x - testFunc y =
      (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) -
      (1 / 32 : ℝ) * (Real.cos (4 * Real.pi * x) - Real.cos (4 * Real.pi * y)) := by
    dsimp only [testFunc]; ring
  rw [hdiff]
  have htri := abs_sub
    ((1 / 2 : ℝ) * (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)))
    ((1 / 32 : ℝ) * (Real.cos (4 * Real.pi * x) - Real.cos (4 * Real.pi * y)))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)] at htri
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [abs_nonneg (x - y)]

private lemma testFunc_grid_sum_eq_zero :
    ∑ j ∈ Finset.range 1000, testFunc ((j : ℝ) / 1000) = 0 := by
  have hcos1 : ∑ j ∈ Finset.range 1000, Real.cos (2 * Real.pi * ((j : ℝ) / 1000)) = 0 := by
    rw [show (1000 : ℕ) = 500 + 500 by norm_num, Finset.sum_range_add]
    have hshift : ∑ j ∈ Finset.range 500, Real.cos (2 * Real.pi * (((500 + j : ℕ) : ℝ) / 1000)) =
        -∑ j ∈ Finset.range 500, Real.cos (2 * Real.pi * ((j : ℝ) / 1000)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : 2 * Real.pi * (((500 + j : ℕ) : ℝ) / 1000) =
          2 * Real.pi * ((j : ℝ) / 1000) + Real.pi := by
        push_cast; ring
      rw [harg, Real.cos_add_pi]
    rw [hshift, add_neg_cancel]
  have hcos2 : ∑ j ∈ Finset.range 1000, Real.cos (4 * Real.pi * ((j : ℝ) / 1000)) = 0 := by
    have h500 : ∀ a : ℕ, ∑ j ∈ Finset.range 500,
        Real.cos (4 * Real.pi * (((a + j : ℕ) : ℝ) / 1000)) = 0 := by
      intro a
      rw [show (500 : ℕ) = 250 + 250 by norm_num, Finset.sum_range_add]
      have hshift : ∑ j ∈ Finset.range 250,
          Real.cos (4 * Real.pi * (((a + (250 + j) : ℕ) : ℝ) / 1000)) =
          -∑ j ∈ Finset.range 250, Real.cos (4 * Real.pi * (((a + j : ℕ) : ℝ) / 1000)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have harg : 4 * Real.pi * (((a + (250 + j) : ℕ) : ℝ) / 1000) =
            4 * Real.pi * (((a + j : ℕ) : ℝ) / 1000) + Real.pi := by
          push_cast; ring
        rw [harg, Real.cos_add_pi]
      rw [hshift, add_neg_cancel]
    rw [show (1000 : ℕ) = 500 + 500 by norm_num, Finset.sum_range_add]
    have h0 := h500 0
    simp only [zero_add] at h0
    rw [h0, h500 500, add_zero]
  simp only [testFunc, Finset.sum_sub_distrib, ← Finset.mul_sum, hcos1, hcos2]
  ring

private lemma sum_testFunc_gt_of_prod_gt_half {k : ℕ} (hk : 64 ≤ k) (a : Fin k → ℝ)
    (hprod : (1 / 2 : ℝ) < ∏ m : Fin k, (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * a m))) :
    (k : ℝ) / 64 < ∑ m : Fin k, testFunc (a m) := by
  have hfac_pos : ∀ m : Fin k, 0 < 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * a m) := by
    intro m
    have hge : -1 ≤ Real.cos (2 * Real.pi * a m) := Real.neg_one_le_cos _
    linarith
  have hlog_lt : Real.log (1 / 2 : ℝ) <
      Real.log (∏ m : Fin k, (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * a m))) :=
    Real.log_lt_log (by norm_num) hprod
  rw [Real.log_prod fun m _ ↦ (hfac_pos m).ne'] at hlog_lt
  have hsum_le : ∑ m : Fin k, Real.log (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * a m)) ≤
      ∑ m : Fin k, (-(1 / 32 : ℝ) + testFunc (a m)) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    set c := Real.cos (2 * Real.pi * a m)
    have hc1 : -1 ≤ c := Real.neg_one_le_cos _
    have hc2 : c ≤ 1 := Real.cos_le_one _
    have hle := log_one_add_le_sub_sq_div_four ((1 / 2 : ℝ) * c) (by linarith) (by linarith)
    have hcos2 : Real.cos (4 * Real.pi * a m) = 2 * c ^ 2 - 1 := by
      rw [show 4 * Real.pi * a m = 2 * (2 * Real.pi * a m) by ring, Real.cos_two_mul]
    have halg : (1 / 2 : ℝ) * c - ((1 / 2 : ℝ) * c) ^ 2 / 4 =
        -(1 / 32 : ℝ) + ((1 / 2 : ℝ) * c - (1 / 32 : ℝ) * (2 * c ^ 2 - 1)) := by ring
    dsimp only [testFunc]
    rw [hcos2]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_le
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hk_real : (64 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  linarith

private lemma not_isWellDistributed_of_large_testFunc_sum (x : ℕ → ℝ)
    (hfract : ∀ m, x m ∈ Ico (0 : ℝ) 1)
    (hlarge : ∀ K : ℕ, ∃ k ≥ K, ∃ n : ℕ,
      (k : ℝ) / 64 ≤ ∑ m ∈ Finset.Ioc n (n + k), testFunc (x m)) :
    ¬ IsWellDistributed x := by
  intro hwd
  have hε : (0 : ℝ) < 1 / 1000000 := by norm_num
  have hev := hwd (1 / 1000000) hε
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K₀, hK₀⟩
  obtain ⟨k, hk, n, hsum_ge⟩ := hlarge (max K₀ 1)
  have hk_K0 : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let bucket : ℕ → ℕ := fun m ↦ Nat.floor (1000 * x m)
  have hmaps : ∀ m ∈ Finset.Ioc n (n + k), bucket m ∈ Finset.range 1000 := by
    intro m _
    rw [Finset.mem_range]
    have hxm := hfract m
    have hlt : 1000 * x m < (1000 : ℕ) := by push_cast; linarith [hxm.2]
    exact Nat.floor_lt (by linarith [hxm.1]) |>.mpr hlt
  have hfib_eq : ∀ j ∈ Finset.range 1000,
      (Finset.Ioc n (n + k)).filter (fun m ↦ bucket m = j) =
      (Finset.Ioc n (n + k)).filter
        (fun m ↦ x m ∈ Ico ((j : ℝ) / 1000) (((j + 1 : ℕ) : ℝ) / 1000)) := by
    intro j _
    ext m
    simp only [Finset.mem_filter, Set.mem_Ico]
    constructor
    · rintro ⟨hm, hbm⟩
      refine ⟨hm, ?_, ?_⟩
      · have hle : (j : ℝ) ≤ 1000 * x m := by
          rw [← hbm]; exact Nat.floor_le (by linarith [(hfract m).1])
        linarith
      · have hlt : 1000 * x m < ((j + 1 : ℕ) : ℝ) := by
          rw [← hbm]; push_cast; exact Nat.lt_floor_add_one _
        linarith
    · rintro ⟨hm, hlo, hhi⟩
      refine ⟨hm, ?_⟩
      apply (Nat.floor_eq_iff (by linarith [(hfract m).1])).mpr
      push_cast at hhi
      exact ⟨by linarith, by linarith⟩
  have hcount_bound : ∀ j ∈ Finset.range 1000,
      |(((Finset.Ioc n (n + k)).filter (fun m ↦ bucket m = j)).card : ℝ) -
        (1 / 1000 : ℝ) * (k : ℝ)| < (1 / 1000000 : ℝ) * (k : ℝ) := by
    intro j hj
    have hj_lt : j < 1000 := Finset.mem_range.mp hj
    have hja : (0 : ℝ) ≤ (j : ℝ) / 1000 := by positivity
    have hjab : (j : ℝ) / 1000 ≤ ((j + 1 : ℕ) : ℝ) / 1000 := by
      push_cast; linarith
    have hjb : ((j + 1 : ℕ) : ℝ) / 1000 ≤ 1 := by
      have : j + 1 ≤ 1000 := by omega
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ 1000 := Nat.cast_le.mpr this
      linarith
    have hbd := hK₀ k hk_K0 n ((j : ℝ) / 1000) (((j + 1 : ℕ) : ℝ) / 1000) hja hjab hjb
    have hlen : ((j + 1 : ℕ) : ℝ) / 1000 - (j : ℝ) / 1000 = 1 / 1000 := by
      push_cast; ring
    dsimp only at hbd
    rw [hfib_eq j hj, ← hlen]
    exact hbd
  have hsum_le : ∑ m ∈ Finset.Ioc n (n + k), testFunc (x m) ≤ (5 / 1000 : ℝ) * (k : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    set c : ℕ → ℕ := fun j ↦ ((Finset.Ioc n (n + k)).filter (fun m ↦ bucket m = j)).card
    have hsum_c : ∑ j ∈ Finset.range 1000, (c j : ℝ) = (k : ℝ) := by
      have hnat : ∑ j ∈ Finset.range 1000, c j = (Finset.Ioc n (n + k)).card := by
        simpa [c] using Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ (1 : ℕ))
      have hcard : (Finset.Ioc n (n + k)).card = k := by simp
      exact_mod_cast hnat.trans hcard
    have hfib_le : ∀ j ∈ Finset.range 1000,
        ∑ m ∈ (Finset.Ioc n (n + k)).filter (fun m ↦ bucket m = j), testFunc (x m) ≤
          (c j : ℝ) * (testFunc ((j : ℝ) / 1000) + 4 / 1000) := by
      intro j hj
      calc
        ∑ m ∈ (Finset.Ioc n (n + k)).filter (fun m ↦ bucket m = j), testFunc (x m)
            ≤ ∑ _m ∈ (Finset.Ioc n (n + k)).filter (fun m ↦ bucket m = j),
                (testFunc ((j : ℝ) / 1000) + 4 / 1000) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              rw [hfib_eq j hj, Finset.mem_filter] at hm
              have hxm := hm.2
              have hdist : |x m - (j : ℝ) / 1000| ≤ 1 / 1000 := by
                rw [abs_le]
                have hhi' : x m < ((j : ℝ) + 1) / 1000 := by simpa using hxm.2
                exact ⟨by linarith [hxm.1], by linarith⟩
              have hlip := testFunc_lipschitz (x m) ((j : ℝ) / 1000)
              have hle := (abs_le.mp hlip).2
              linarith
        _ = (c j : ℝ) * (testFunc ((j : ℝ) / 1000) + 4 / 1000) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ∑ j ∈ Finset.range 1000,
          ∑ m ∈ (Finset.Ioc n (n + k)).filter (fun m ↦ bucket m = j), testFunc (x m)
          ≤ ∑ j ∈ Finset.range 1000, (c j : ℝ) * (testFunc ((j : ℝ) / 1000) + 4 / 1000) :=
            Finset.sum_le_sum hfib_le
      _ = (4 / 1000 : ℝ) * (∑ j ∈ Finset.range 1000, (c j : ℝ)) +
            ∑ j ∈ Finset.range 1000, ((c j : ℝ) - (1 / 1000 : ℝ) * (k : ℝ)) *
              testFunc ((j : ℝ) / 1000) +
            ((1 / 1000 : ℝ) * (k : ℝ)) * ∑ j ∈ Finset.range 1000, testFunc ((j : ℝ) / 1000) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (4 / 1000 : ℝ) * (k : ℝ) +
            ∑ j ∈ Finset.range 1000, ((c j : ℝ) - (1 / 1000 : ℝ) * (k : ℝ)) *
              testFunc ((j : ℝ) / 1000) := by
            rw [hsum_c, testFunc_grid_sum_eq_zero]; ring
      _ ≤ (4 / 1000 : ℝ) * (k : ℝ) + ∑ _j ∈ Finset.range 1000, (1 / 1000000 : ℝ) * (k : ℝ) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
            have h1 := (hcount_bound j hj).le
            have h2 := testFunc_abs_le_one ((j : ℝ) / 1000)
            have h3 : |((c j : ℝ) - (1 / 1000 : ℝ) * (k : ℝ)) * testFunc ((j : ℝ) / 1000)| ≤
                (1 / 1000000 : ℝ) * (k : ℝ) := by
              rw [abs_mul]
              nlinarith [abs_nonneg ((c j : ℝ) - (1 / 1000 : ℝ) * (k : ℝ)),
                abs_nonneg (testFunc ((j : ℝ) / 1000))]
            exact (abs_le.mp h3).2
      _ = (5 / 1000 : ℝ) * (k : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  linarith

private def signSet : Finset ℤ := {-1, 0, 1}

private lemma prod_one_add_half_cos_eq :
    ∀ (k : ℕ) (a : Fin k → ℝ) (α : ℝ),
      ∏ m : Fin k, (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * α * a m)) =
        ∑ h ∈ Fintype.piFinset (fun _ : Fin k ↦ signSet),
          (4 : ℝ)⁻¹ ^ (Finset.univ.filter (fun m : Fin k ↦ h m ≠ 0)).card *
            Real.cos (2 * Real.pi * α * ∑ m : Fin k, (h m : ℝ) * a m) := by
  intro k
  induction k with
  | zero =>
    intro a α
    have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ signSet) = {Fin.elim0} := by
      ext h
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
    rw [hpi]
    simp
  | succ k ih =>
    intro a α
    rw [Fin.prod_univ_castSucc, ih (fun m ↦ a m.castSucc) α, Finset.sum_mul]
    have hstep : ∀ h' : Fin k → ℤ,
        ((4 : ℝ)⁻¹ ^ (Finset.univ.filter (fun m : Fin k ↦ h' m ≠ 0)).card *
          Real.cos (2 * Real.pi * α * ∑ m : Fin k, (h' m : ℝ) * a m.castSucc)) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * α * a (Fin.last k))) =
        ∑ c ∈ signSet,
          (4 : ℝ)⁻¹ ^ ((Finset.univ.filter (fun m : Fin k ↦ h' m ≠ 0)).card +
            if c ≠ 0 then 1 else 0) *
          Real.cos (2 * Real.pi * α *
            ((∑ m : Fin k, (h' m : ℝ) * a m.castSucc) + (c : ℝ) * a (Fin.last k))) := by
      intro h'
      set S := ∑ m : Fin k, (h' m : ℝ) * a m.castSucc
      set b := a (Fin.last k)
      set cnt := (Finset.univ.filter (fun m : Fin k ↦ h' m ≠ 0)).card
      have hsign : ∑ c ∈ signSet,
          (4 : ℝ)⁻¹ ^ (cnt + if c ≠ 0 then 1 else 0) *
            Real.cos (2 * Real.pi * α * (S + (c : ℝ) * b)) =
          (4 : ℝ)⁻¹ ^ (cnt + 1) * Real.cos (2 * Real.pi * α * (S - b)) +
          (4 : ℝ)⁻¹ ^ cnt * Real.cos (2 * Real.pi * α * S) +
          (4 : ℝ)⁻¹ ^ (cnt + 1) * Real.cos (2 * Real.pi * α * (S + b)) := by
        simp [signSet]
        ring_nf
      rw [hsign]
      have hcos_prod := Real.two_mul_cos_mul_cos (2 * Real.pi * α * S) (2 * Real.pi * α * b)
      have hsub_arg : 2 * Real.pi * α * S - 2 * Real.pi * α * b = 2 * Real.pi * α * (S - b) := by
        ring
      have hadd_arg : 2 * Real.pi * α * S + 2 * Real.pi * α * b = 2 * Real.pi * α * (S + b) := by
        ring
      rw [hsub_arg, hadd_arg] at hcos_prod
      have hmul := congrArg (fun t ↦ (4 : ℝ)⁻¹ ^ cnt * (4 : ℝ)⁻¹ * t) hcos_prod
      rw [pow_succ]
      linarith
    rw [Finset.sum_congr rfl fun h' _ ↦ hstep h', ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.snoc (α := fun _ ↦ ℤ) p.1 p.2) ?_ ?_ ?_ ?_
    · intro ⟨h', c⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hh', hc⟩
      rw [Fintype.mem_piFinset] at hh' ⊢
      intro m
      refine Fin.lastCases ?_ ?_ m
      · simpa using hc
      · intro j; simpa using hh' j
    · intro ⟨h₁, c₁⟩ _ ⟨h₂, c₂⟩ _ hEq
      have hc : c₁ = c₂ := by
        have := congrFun hEq (Fin.last k); simpa using this
      have hh : h₁ = h₂ := by
        funext j
        have := congrFun hEq j.castSucc; simpa using this
      exact Prod.ext hh hc
    · intro h hh
      rw [Fintype.mem_piFinset] at hh
      refine ⟨(fun j ↦ h j.castSucc, h (Fin.last k)), Finset.mem_product.mpr ⟨?_, hh (Fin.last k)⟩, ?_⟩
      · rw [Fintype.mem_piFinset]; intro j; exact hh j.castSucc
      · funext m
        refine Fin.lastCases ?_ ?_ m
        · simp
        · intro j; simp
    · intro ⟨h', c⟩ _
      have hcard_snoc :
          (Finset.univ.filter (fun m : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ ℤ) h' c m ≠ 0)).card =
          (Finset.univ.filter (fun m : Fin k ↦ h' m ≠ 0)).card + if c ≠ 0 then 1 else 0 := by
        have h1 : ∀ f : Fin (k + 1) → ℕ, ∑ m : Fin (k + 1), f m =
            (∑ m : Fin k, f m.castSucc) + f (Fin.last k) := Fin.sum_univ_castSucc
        have h2 : (Finset.univ.filter (fun m : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ ℤ) h' c m ≠ 0)).card =
            ∑ m : Fin (k + 1), if Fin.snoc (α := fun _ ↦ ℤ) h' c m ≠ 0 then 1 else 0 := by
          rw [Finset.sum_boole]; simp
        have h3 : (Finset.univ.filter (fun m : Fin k ↦ h' m ≠ 0)).card =
            ∑ m : Fin k, if h' m ≠ 0 then 1 else 0 := by
          rw [Finset.sum_boole]; simp
        rw [h2, h3, h1]
        simp
      have hsum_snoc :
          ∑ m : Fin (k + 1), (Fin.snoc (α := fun _ ↦ ℤ) h' c m : ℝ) * a m =
          (∑ m : Fin k, (h' m : ℝ) * a m.castSucc) + (c : ℝ) * a (Fin.last k) := by
        rw [Fin.sum_univ_castSucc]
        simp
      rw [hcard_snoc, hsum_snoc]

private lemma sum_signSet_weights (k : ℕ) :
    ∑ h ∈ Fintype.piFinset (fun _ : Fin k ↦ signSet),
      (4 : ℝ)⁻¹ ^ (Finset.univ.filter (fun m : Fin k ↦ h m ≠ 0)).card =
      (3 / 2 : ℝ) ^ k := by
  have h := prod_one_add_half_cos_eq k (fun _ ↦ (0 : ℝ)) 0
  simp only [mul_zero, Finset.sum_const_zero, Real.cos_zero, mul_one] at h
  rw [← h]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma abs_integral_cos_mul_le (u v : ℝ) (huv : u < v) (ξ : ℤ) (hξ : ξ ≠ 0) :
    |(v - u)⁻¹ * ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ : ℝ))| ≤
      1 / (Real.pi * (v - u) * (|ξ| : ℝ)) := by
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have hξ_ne : (ξ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hξ
  set c : ℝ := 2 * Real.pi * (ξ : ℝ)
  have hc_ne : c ≠ 0 := mul_ne_zero (by positivity) hξ_ne
  have hint : ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ : ℝ)) =
      c⁻¹ * (Real.sin (c * v) - Real.sin (c * u)) := by
    have hfun : (fun α : ℝ ↦ Real.cos (2 * Real.pi * α * (ξ : ℝ))) =
        (fun α : ℝ ↦ Real.cos (c * α)) := by
      funext α; congr 1; ring
    rw [hfun, intervalIntegral.integral_comp_mul_left Real.cos hc_ne, integral_cos, smul_eq_mul]
  rw [hint, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hvu_pos), abs_inv]
  have hsin : |Real.sin (c * v) - Real.sin (c * u)| ≤ 2 := by
    have h1 := abs_sub (Real.sin (c * v)) (Real.sin (c * u))
    have h2 := Real.abs_sin_le_one (c * v)
    have h3 := Real.abs_sin_le_one (c * u)
    linarith
  have hc_abs : |c| = 2 * Real.pi * (|ξ| : ℝ) := by
    dsimp only [c]
    rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos), ← Int.cast_abs]
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hc_ne
  calc
    (v - u)⁻¹ * (|c|⁻¹ * |Real.sin (c * v) - Real.sin (c * u)|)
        ≤ (v - u)⁻¹ * (|c|⁻¹ * 2) := by
          gcongr
    _ = 1 / (Real.pi * (v - u) * (|ξ| : ℝ)) := by
          rw [hc_abs]
          have hξ_abs_pos : (0 : ℝ) < (|ξ| : ℝ) := by exact_mod_cast abs_pos.mpr hξ
          field_simp [hvu_pos.ne', hξ_abs_pos.ne']

private lemma pow_log_div_self_le (m : ℕ) (x : ℝ) (hx : 1 < x) :
    (Real.log x) ^ m / x ≤ (((m + 1).factorial : ℕ) : ℝ) / Real.log x := by
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hx_pos : 0 < x := by linarith
  have hexp := Real.pow_div_factorial_le_exp (Real.log x) hlog_pos.le (m + 1)
  rw [Real.exp_log hx_pos] at hexp
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h1 : (Real.log x) ^ (m + 1) ≤ ((m + 1).factorial : ℝ) * x := by
    have h1' := (div_le_iff₀ hfac_pos).mp hexp
    linarith
  rw [div_le_div_iff₀ hx_pos hlog_pos]
  calc
    (Real.log x) ^ m * Real.log x = (Real.log x) ^ (m + 1) := (pow_succ _ _).symm
    _ ≤ ((m + 1).factorial : ℝ) * x := h1

private lemma prime_nth_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma prime_nth_isPrime (m : ℕ) : (m.nth Nat.Prime).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m

private lemma good_prime_window_card_lower (k : ℕ) (hk : 1 ≤ k) :
    ∃ T_G : ℕ, 2 ≤ T_G ∧ ∀ t ≥ T_G,
      let X := 2 * t ^ (5 * k.factorial)
      let N := Nat.count Nat.Prime (X + 1) - k - 1
      let L := Nat.floor ((20 * (k : ℝ)) * Real.log (X : ℝ))
      let G := (Finset.range N).filter
        (fun n ↦ (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime ≤ L)
      k + 2 ≤ Nat.count Nat.Prime (X + 1) ∧
      (X : ℝ) / (5 * Real.log (X : ℝ)) ≤ (G.card : ℝ) ∧
      1 ≤ G.card := by
  -- Pick T_G large enough that t ≥ 2 and 12 * k.factorial * (k + 2) * Real.log t ≤ t
  let B : ℝ := 12 * (k.factorial : ℝ) * ((k : ℝ) + 2)
  set T_G : ℕ := max 2 (Nat.ceil (Real.exp (2 * B + 2)) + 1)
  refine ⟨T_G, le_max_left _ _, fun t ht ↦ ?_⟩
  intro X N L G
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht2
  have hkfac_pos : 1 ≤ k.factorial := Nat.factorial_pos k
  set m : ℕ := t ^ (5 * k.factorial)
  have hm32 : 32 ≤ m := by
    calc
      32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (5 * k.factorial) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ t ^ (5 * k.factorial) := Nat.pow_le_pow_left ht2 _
  have hX_eq : X = 2 * m := rfl
  have hcheb : (m : ℝ) / Real.log (2 * (m : ℝ)) ≤ (Nat.count Nat.Prime (2 * m + 1) : ℝ) :=
    chebyshev_prime_count_lower m hm32
  have hX_real : (X : ℝ) = 2 * (m : ℝ) := by simp [X, m]
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 64 ≤ X := by omega
    exact_mod_cast (by omega : 1 < X)
  have hlogX_le : Real.log (X : ℝ) ≤ (6 * (k.factorial : ℝ)) * Real.log (t : ℝ) := by
    have h1 : (X : ℝ) = 2 * (t : ℝ) ^ (5 * k.factorial) := by
      simp only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog2 : Real.log 2 ≤ Real.log (t : ℝ) := Real.log_le_log (by norm_num) ht_real
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr hkfac_pos
    push_cast
    nlinarith [Real.log_pos (by linarith : (1 : ℝ) < (t : ℝ))]
  have hlogt_div_t : Real.log (t : ℝ) / (t : ℝ) ≤ 1 / B := by
    have ht_exp : Real.exp (2 * B + 2) < (t : ℝ) := by
      have hceil : Real.exp (2 * B + 2) ≤ (Nat.ceil (Real.exp (2 * B + 2)) : ℝ) := Nat.le_ceil _
      have ht_ge : ((Nat.ceil (Real.exp (2 * B + 2)) + 1 : ℕ) : ℝ) ≤ (t : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_max_right 2 _) ht)
      push_cast at ht_ge
      linarith
    have hlogt_gt : 2 * B + 2 < Real.log (t : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) ht_exp
      rwa [Real.log_exp] at this
    have h1 := pow_log_div_self_le 1 (t : ℝ) (by linarith)
    simp only [pow_one] at h1
    norm_num at h1
    have hB_pos : 0 < B := by positivity
    have h2 : (2 : ℝ) / Real.log (t : ℝ) ≤ 1 / B := by
      rw [div_le_div_iff₀ (Real.log_pos (by linarith)) hB_pos]
      linarith
    exact h1.trans h2
  have ht_le_m : (t : ℝ) ≤ (m : ℝ) := by
    have hnat : t ≤ t ^ (5 * k.factorial) := Nat.le_self_pow (by nlinarith) t
    exact_mod_cast hnat
  have hk2_le : ((k : ℝ) + 2) * Real.log (X : ℝ) ≤ (m : ℝ) / 2 := by
    have hB_pos : 0 < B := by positivity
    have h1 : B * Real.log (t : ℝ) ≤ (t : ℝ) := by
      have := (div_le_iff₀ ht_pos).mp hlogt_div_t
      have h2 := mul_le_mul_of_nonneg_left this hB_pos.le
      have h3 : B * (1 / B * (t : ℝ)) = (t : ℝ) := by field_simp [hB_pos.ne']
      linarith
    have h2 : ((k : ℝ) + 2) * Real.log (X : ℝ) ≤ ((k : ℝ) + 2) * (6 * (k.factorial : ℝ) * Real.log (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogX_le (by positivity)
    have h3 : ((k : ℝ) + 2) * (6 * (k.factorial : ℝ) * Real.log (t : ℝ)) = (B / 2) * Real.log (t : ℝ) := by
      dsimp only [B]; ring
    linarith
  have hcheb' : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (Nat.count Nat.Prime (X + 1) : ℝ) := by
    have heq : (X : ℝ) / (2 * Real.log (X : ℝ)) = (m : ℝ) / Real.log (2 * (m : ℝ)) := by
      rw [hX_real]; ring
    rw [heq]; exact hcheb
  have hk2_div : ((k : ℝ) + 2) ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hk2_le, hX_real]
  have hpi_ge_k2 : k + 2 ≤ Nat.count Nat.Prime (X + 1) := by
    have hreal : ((k + 2 : ℕ) : ℝ) ≤ (Nat.count Nat.Prime (X + 1) : ℝ) := by
      push_cast
      have hpos : (0 : ℝ) < (X : ℝ) / (4 * Real.log (X : ℝ)) := by
        have : 0 < (X : ℝ) := by rw [hX_real]; positivity
        positivity
      have hhalf : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (X : ℝ) / (2 * Real.log (X : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
        nlinarith
      linarith
    exact_mod_cast hreal
  have hN_ge : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (N : ℝ) := by
    have hN_cast : (N : ℝ) = (Nat.count Nat.Prime (X + 1) : ℝ) - (k : ℝ) - 1 := by
      have hsub : k + 1 ≤ Nat.count Nat.Prime (X + 1) := by omega
      have h1 : N + (k + 1) = Nat.count Nat.Prime (X + 1) := by omega
      have h2 : (N : ℝ) + ((k + 1 : ℕ) : ℝ) = (Nat.count Nat.Prime (X + 1) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      linarith
    have hhalf : (X : ℝ) / (2 * Real.log (X : ℝ)) - (X : ℝ) / (4 * Real.log (X : ℝ)) =
        (X : ℝ) / (4 * Real.log (X : ℝ)) := by ring
    linarith
  -- Markov inequality for Bbad = (range N).filter (L < p_{n+k} - p_{n+1})
  set Bbad := (Finset.range N).filter
    (fun n ↦ L < (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime)
  have hsum_gaps : ∑ n ∈ Finset.range N, ((n + k).nth Nat.Prime - (n + 1).nth Nat.Prime) ≤ k * X := by
    have htele_inner : ∀ n : ℕ, (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime =
        ∑ j ∈ Finset.range (k - 1), ((n + 1 + j + 1).nth Nat.Prime - (n + 1 + j).nth Nat.Prime) := by
      intro n
      have haux : ∀ d : ℕ, (n + 1 + d).nth Nat.Prime - (n + 1).nth Nat.Prime =
          ∑ j ∈ Finset.range d, ((n + 1 + j + 1).nth Nat.Prime - (n + 1 + j).nth Nat.Prime) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, ← ih]
          have h1 : (n + 1).nth Nat.Prime ≤ (n + 1 + d).nth Nat.Prime :=
            prime_nth_strictMono.monotone (by omega)
          have h2 : (n + 1 + d).nth Nat.Prime ≤ (n + 1 + d + 1).nth Nat.Prime :=
            prime_nth_strictMono.monotone (by omega)
          have heq : n + 1 + (d + 1) = n + 1 + d + 1 := by omega
          rw [heq]
          omega
      have heq : n + 1 + (k - 1) = n + k := by omega
      simpa [heq] using haux (k - 1)
    rw [Finset.sum_congr rfl fun n _ ↦ htele_inner n, Finset.sum_comm]
    have hinner_le : ∀ j ∈ Finset.range (k - 1),
        ∑ n ∈ Finset.range N, ((n + 1 + j + 1).nth Nat.Prime - (n + 1 + j).nth Nat.Prime) ≤ X := by
      intro j hj
      have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have htele_n : ∀ M : ℕ,
          ∑ n ∈ Finset.range M, ((n + 1 + j + 1).nth Nat.Prime - (n + 1 + j).nth Nat.Prime) =
          (M + 1 + j).nth Nat.Prime - (1 + j).nth Nat.Prime := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : (1 + j).nth Nat.Prime ≤ (M + 1 + j).nth Nat.Prime :=
            prime_nth_strictMono.monotone (by omega)
          have h2 : (M + 1 + j).nth Nat.Prime ≤ (M + 1 + j + 1).nth Nat.Prime :=
            prime_nth_strictMono.monotone (by omega)
          have heq : M + 1 + 1 + j = M + 1 + j + 1 := by omega
          rw [heq]
          omega
      rw [htele_n N]
      have hlt_cnt : N + 1 + j < Nat.count Nat.Prime (X + 1) := by omega
      have hlt_X1 : (N + 1 + j).nth Nat.Prime < X + 1 := Nat.nth_lt_of_lt_count hlt_cnt
      omega
    calc
      ∑ j ∈ Finset.range (k - 1),
          ∑ n ∈ Finset.range N, ((n + 1 + j + 1).nth Nat.Prime - (n + 1 + j).nth Nat.Prime)
          ≤ ∑ _j ∈ Finset.range (k - 1), X := Finset.sum_le_sum hinner_le
      _ = (k - 1) * X := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ k * X := Nat.mul_le_mul_right X (by omega)
  have hBbad_mul : Bbad.card * (L + 1) ≤ k * X := by
    calc
      Bbad.card * (L + 1) = ∑ _n ∈ Bbad, (L + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ n ∈ Bbad, ((n + k).nth Nat.Prime - (n + 1).nth Nat.Prime) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have := (Finset.mem_filter.mp hn).2
            omega
      _ ≤ ∑ n ∈ Finset.range N, ((n + k).nth Nat.Prime - (n + 1).nth Nat.Prime) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ k * X := hsum_gaps
  have hBbad_real : (Bbad.card : ℝ) ≤ (X : ℝ) / (20 * Real.log (X : ℝ)) := by
    have hL1_gt : (20 * (k : ℝ)) * Real.log (X : ℝ) < ((L + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : (0 : ℝ) < 20 * (k : ℝ) * Real.log (X : ℝ) := by positivity
    have h1 : (Bbad.card : ℝ) * ((L + 1 : ℕ) : ℝ) ≤ (k : ℝ) * (X : ℝ) := by
      exact_mod_cast hBbad_mul
    have h2 : (Bbad.card : ℝ) * (20 * (k : ℝ) * Real.log (X : ℝ)) ≤ (k : ℝ) * (X : ℝ) :=
      (mul_le_mul_of_nonneg_left hL1_gt.le (Nat.cast_nonneg _)).trans h1
    rw [le_div_iff₀ (by positivity)]
    have : (k : ℝ) * ((Bbad.card : ℝ) * (20 * Real.log (X : ℝ))) ≤ (k : ℝ) * (X : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left this hk_pos
  have hG_add_B : (G.card : ℝ) + (Bbad.card : ℝ) = (N : ℝ) := by
    have hunion : Finset.range N = G ∪ Bbad := by
      ext n
      simp only [G, Bbad, Finset.mem_union, Finset.mem_filter]
      by_cases hle : (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime ≤ L
      · exact ⟨fun h ↦ Or.inl ⟨h, hle⟩, fun h ↦ h.elim And.left And.left⟩
      · have hgt : L < (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime := by omega
        exact ⟨fun h ↦ Or.inr ⟨h, hgt⟩, fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint G Bbad := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [G, Bbad, Finset.mem_filter] at h1 h2; omega
    have hnat : G.card + Bbad.card = N := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hunion, Finset.card_range]
    exact_mod_cast hnat
  have hG_lower : (X : ℝ) / (5 * Real.log (X : ℝ)) ≤ (G.card : ℝ) := by
    have heq : (X : ℝ) / (4 * Real.log (X : ℝ)) - (X : ℝ) / (20 * Real.log (X : ℝ)) =
        (X : ℝ) / (5 * Real.log (X : ℝ)) := by ring
    linarith
  have hG_pos : 1 ≤ G.card := by
    have hreal : (1 : ℝ) ≤ (G.card : ℝ) := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
        linarith
      have h1 : (3 : ℝ) ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := hk3.trans hk2_div
      have h2 : (12 / 5 : ℝ) ≤ (X : ℝ) / (5 * Real.log (X : ℝ)) := by
        have heq : (X : ℝ) / (5 * Real.log (X : ℝ)) = (4 / 5 : ℝ) * ((X : ℝ) / (4 * Real.log (X : ℝ))) := by ring
        linarith
      linarith
    exact_mod_cast hreal
  exact ⟨hpi_ge_k2, hG_lower, hG_pos⟩

private lemma prime_fiber_selberg_bound (k s : ℕ) (hk : 1 ≤ k) (hs2 : 2 ≤ s) (hsk : s ≤ k)
    (t : ℕ) (ht2 : 2 ≤ t) (X L : ℕ) (hX_eq : X = 2 * t ^ (5 * k.factorial))
    (hL1_t : ((L + 1 : ℕ) : ℝ) ≤ (126 * (k : ℝ) * (k.factorial : ℝ)) * Real.log (t : ℝ))
    (hlogX_hi : Real.log (X : ℝ) ≤ (6 * (k.factorial : ℝ)) * Real.log (t : ℝ))
    (hlogX_gt1 : 1 < Real.log (X : ℝ))
    (hA1_le : (((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) +
        ((s * s : ℕ) : ℝ) * Real.log (126 * (k : ℝ) * (k.factorial : ℝ))) / Real.log 2 + 1 ≤
      Real.log (Real.log (t : ℝ)))
    (hllogt_gt1 : 1 < Real.log (Real.log (t : ℝ)))
    (u : Fin s → ℕ) (hu_strict : StrictMono u) (hu_le_L : ∀ j : Fin s, u j ≤ L) :
    (((Finset.Icc 1 X).filter (fun q ↦ ∀ j : Fin s, Nat.Prime (q + u j))).card : ℝ) ≤
      (X : ℝ) / (t : ℝ) +
        (X : ℝ) * (6 * (s : ℝ) * (((s * s : ℕ) : ℝ) / Real.log 2 + 1) *
          Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s := by
  have hs1 : 1 ≤ s := by omega
  have hkfac_pos : 1 ≤ k.factorial := Nat.factorial_pos k
  have hs_dvd : s ∣ k.factorial := Nat.dvd_factorial (by omega) hsk
  set d_s : ℕ := k.factorial / s
  have hds_mul : d_s * s = k.factorial := Nat.div_mul_cancel hs_dvd
  have hds_pos : 1 ≤ d_s := by
    have : 0 < d_s := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos k) hs_dvd) (by omega)
    omega
  set y : ℕ := t ^ d_s
  set z : ℕ := t ^ k.factorial
  have hy2 : 2 ≤ y := by
    calc
      2 ≤ t := ht2
      _ = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ d_s := Nat.pow_le_pow_right (by omega) hds_pos
  have hyz : y ^ s ≤ z := by
    dsimp only [y, z]; rw [← pow_mul, hds_mul]
  set C_L : ℝ := 126 * (k : ℝ) * (k.factorial : ℝ)
  set A2 : ℝ := ((s * s : ℕ) : ℝ) / Real.log 2 + 1
  have hCL_pos : 0 < C_L := by positivity
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht2
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith only [ht_real])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA2_pos : 0 < A2 := by dsimp only [A2]; positivity
  set Q1 : ℕ := ∏ p ∈ (Finset.range (s + 1)).filter Nat.Prime, p
  set Q2 : ℕ := ∏ i : Fin s, ∏ j ∈ Finset.univ.filter (· ≠ i),
    Int.natAbs ((u i : ℤ) - (u j : ℤ))
  set Q : ℕ := Q1 * Q2
  have hQ1_pos : 1 ≤ Q1 :=
    Finset.one_le_prod fun p hp ↦ (Finset.mem_filter.mp hp).2.pos
  have hQ2_pos : 1 ≤ Q2 := by
    refine Finset.one_le_prod fun i _ ↦ Finset.one_le_prod fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_filter.mp hj).2
    have hu_ne : u i ≠ u j := fun h ↦ hne (hu_strict.injective h).symm
    have hsub_ne : (u i : ℤ) - (u j : ℤ) ≠ 0 := by omega
    exact Int.natAbs_pos.mpr hsub_ne
  have hQ_pos : 1 ≤ Q := Nat.mul_pos hQ1_pos hQ2_pos
  have hQ_small : ∀ p : ℕ, p.Prime → p ≤ s → p ∣ Q := by
    intro p hp hps
    have hmem : p ∈ (Finset.range (s + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    exact dvd_trans (Finset.dvd_prod_of_mem _ hmem) (dvd_mul_right Q1 Q2)
  have hQ_diff : ∀ i j : Fin s, i ≠ j → ∀ p : ℕ, p.Prime →
      p ∣ Int.natAbs ((u i : ℤ) - (u j : ℤ)) → p ∣ Q := by
    intro i j hij p _ hpd
    have hj_mem : j ∈ Finset.univ.filter (· ≠ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩
    have h1 : Int.natAbs ((u i : ℤ) - (u j : ℤ)) ∣
        ∏ j' ∈ Finset.univ.filter (· ≠ i), Int.natAbs ((u i : ℤ) - (u j' : ℤ)) :=
      Finset.dvd_prod_of_mem _ hj_mem
    have h2 : (∏ j' ∈ Finset.univ.filter (· ≠ i),
        Int.natAbs ((u i : ℤ) - (u j' : ℤ))) ∣ Q2 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact dvd_trans hpd (dvd_trans h1 (dvd_trans h2 (dvd_mul_left Q2 Q1)))
  have hX_pos : 1 ≤ X := by
    have : 1 ≤ t ^ (5 * k.factorial) := Nat.one_le_pow _ _ (by omega)
    omega
  have hsel := selberg_prime_tuple_upper s hs1 u X z y hX_pos hy2 hyz Q hQ_pos hQ_small hQ_diff
  have hz_bound : (z : ℝ) + (z : ℝ) ^ 4 ≤ (X : ℝ) / (t : ℝ) := by
    have hz_pos : 1 ≤ z := Nat.one_le_pow _ _ (by omega)
    have hz_le_z4 : z ≤ z ^ 4 := Nat.le_self_pow (by norm_num) z
    have h2z4_le : (2 * z ^ 4) * t ≤ X := by
      have ht_le_z : t ≤ z := Nat.le_self_pow (by omega) t
      calc
        (2 * z ^ 4) * t ≤ (2 * z ^ 4) * z := Nat.mul_le_mul_left _ ht_le_z
        _ = 2 * t ^ (5 * k.factorial) := by dsimp only [z]; ring
        _ = X := hX_eq.symm
    have hreal : (2 * (z : ℝ) ^ 4) * (t : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2z4_le
    have hle1 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by exact_mod_cast hz_le_z4
    rw [le_div_iff₀ (by linarith only [ht_real] : (0 : ℝ) < (t : ℝ))]
    nlinarith only [hreal, hle1, ht_real]
  have hQ_le : Q ≤ (s + 1) ^ (s + 1) * (L + 1) ^ (s * s) := by
    have hQ1_le : Q1 ≤ (s + 1) ^ (s + 1) := by
      calc
        Q1 ≤ ∏ _p ∈ (Finset.range (s + 1)).filter Nat.Prime, (s + 1) := by
              refine Finset.prod_le_prod fun p hp ↦ ?_
              have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
              omega
        _ = (s + 1) ^ ((Finset.range (s + 1)).filter Nat.Prime).card := Finset.prod_const _
        _ ≤ (s + 1) ^ (s + 1) := by
              refine Nat.pow_le_pow_right (by omega) ?_
              calc
                ((Finset.range (s + 1)).filter Nat.Prime).card ≤ (Finset.range (s + 1)).card :=
                  Finset.card_filter_le _ _
                _ = s + 1 := Finset.card_range _
    have hQ2_le : Q2 ≤ (L + 1) ^ (s * s) := by
      calc
        Q2 ≤ ∏ _i : Fin s, (L + 1) ^ s := by
              refine Finset.prod_le_prod fun i _ ↦ ?_
              calc
                ∏ j ∈ Finset.univ.filter (· ≠ i), Int.natAbs ((u i : ℤ) - (u j : ℤ))
                    ≤ ∏ _j ∈ Finset.univ.filter (· ≠ i), (L + 1) := by
                      refine Finset.prod_le_prod fun j _ ↦ ?_
                      have hi := hu_le_L i
                      have hj := hu_le_L j
                      omega
                _ = (L + 1) ^ (Finset.univ.filter (· ≠ i)).card := Finset.prod_const _
                _ ≤ (L + 1) ^ s := by
                      refine Nat.pow_le_pow_right (by omega) ?_
                      calc
                        (Finset.univ.filter (· ≠ i)).card ≤ (Finset.univ : Finset (Fin s)).card :=
                          Finset.card_filter_le _ _
                        _ = s := Fintype.card_fin s
        _ = ((L + 1) ^ s) ^ s := by simp
        _ = (L + 1) ^ (s * s) := (pow_mul _ _ _).symm
    exact Nat.mul_le_mul hQ1_le hQ2_le
  have homega_le : (Q.primeFactors.card : ℝ) + 1 ≤ A2 * Real.log (Real.log (t : ℝ)) := by
    have hcard_log := primeFactors_card_le_log_div Q hQ_pos
    have hQ_real : (Q : ℝ) ≤ ((s : ℝ) + 1) ^ (s + 1) * ((L + 1 : ℕ) : ℝ) ^ (s * s) := by
      exact_mod_cast hQ_le
    have hlogQ_le : Real.log (Q : ℝ) ≤ ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) +
        ((s * s : ℕ) : ℝ) * Real.log ((L + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (Q : ℝ) ≤ Real.log (((s : ℝ) + 1) ^ (s + 1) * ((L + 1 : ℕ) : ℝ) ^ (s * s)) :=
        Real.log_le_log (Nat.cast_pos.mpr hQ_pos) hQ_real
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      push_cast at h1 ⊢
      exact h1
    have hlogL1 : Real.log ((L + 1 : ℕ) : ℝ) ≤ Real.log C_L + Real.log (Real.log (t : ℝ)) := by
      have h1 : Real.log ((L + 1 : ℕ) : ℝ) ≤ Real.log (C_L * Real.log (t : ℝ)) :=
        Real.log_le_log (by positivity) hL1_t
      rwa [Real.log_mul hCL_pos.ne' hlogt_pos.ne'] at h1
    have hdiv : Real.log (Q : ℝ) / Real.log 2 ≤
        (((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) +
          ((s * s : ℕ) : ℝ) * (Real.log C_L + Real.log (Real.log (t : ℝ)))) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ hlog2_pos.le
      have hss : (0 : ℝ) ≤ ((s * s : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hlogQ_le, hlogL1, hss]
    have hsplit : (((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) +
        ((s * s : ℕ) : ℝ) * (Real.log C_L + Real.log (Real.log (t : ℝ)))) / Real.log 2 =
        (((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) + ((s * s : ℕ) : ℝ) * Real.log C_L) / Real.log 2 +
        (((s * s : ℕ) : ℝ) / Real.log 2) * Real.log (Real.log (t : ℝ)) := by ring
    dsimp only [A2, C_L] at hdiv hsplit ⊢
    linarith only [hcard_log, hdiv, hsplit, hA1_le]
  have hlogy_ge : Real.log (X : ℝ) / (6 * (s : ℝ)) ≤ Real.log (y : ℝ) := by
    have hlogy_eq : Real.log (y : ℝ) = (d_s : ℝ) * Real.log (t : ℝ) := by
      simp only [y, Nat.cast_pow, Real.log_pow]
    have hds_real : (d_s : ℝ) * (s : ℝ) = (k.factorial : ℝ) := by exact_mod_cast hds_mul
    rw [hlogy_eq, div_le_iff₀ (by positivity)]
    calc
      Real.log (X : ℝ) ≤ (6 * (k.factorial : ℝ)) * Real.log (t : ℝ) := hlogX_hi
      _ = (d_s : ℝ) * Real.log (t : ℝ) * (6 * (s : ℝ)) := by rw [← hds_real]; ring
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_gt1]
  have hbase_le : ((Q.primeFactors.card : ℝ) + 1) / Real.log (y : ℝ) ≤
      6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ) := by
    have hinv : (Real.log (y : ℝ))⁻¹ ≤ (6 * (s : ℝ)) / Real.log (X : ℝ) := by
      have h1 := inv_anti₀ (div_pos hlogX_pos (by positivity)) hlogy_ge
      rwa [inv_div] at h1
    calc
      ((Q.primeFactors.card : ℝ) + 1) / Real.log (y : ℝ)
          = ((Q.primeFactors.card : ℝ) + 1) * (Real.log (y : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (A2 * Real.log (Real.log (t : ℝ))) * ((6 * (s : ℝ)) / Real.log (X : ℝ)) :=
            mul_le_mul homega_le hinv (inv_nonneg.mpr hlogy_pos.le) (by positivity)
      _ = 6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ) := by ring
  have hpow_sel : (((Q.primeFactors.card : ℝ) + 1) / Real.log (y : ℝ)) ^ s ≤
      (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s :=
    pow_le_pow_left₀ (by positivity) hbase_le s
  have hmul := mul_le_mul_of_nonneg_left hpow_sel (Nat.cast_nonneg X)
  linarith only [hsel, hz_bound, hmul]

private lemma prime_linear_relation_ratio_small (k : ℕ) (hk : 1 ≤ k)
    (h : Fin k → ℤ) (_hh_mem : h ∈ Fintype.piFinset (fun _ : Fin k ↦ signSet)) (hh_ne : h ≠ 0)
    (r : ℤ) (_hr : r ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ t ≥ T₀,
      let X := 2 * t ^ (5 * k.factorial)
      let N := Nat.count Nat.Prime (X + 1) - k - 1
      let L := Nat.floor ((20 * (k : ℝ)) * Real.log (X : ℝ))
      let G := (Finset.range N).filter
        (fun n ↦ (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime ≤ L)
      ((G.filter (fun n ↦ ∑ i : Fin k, h i * ((n + 1 + i.1).nth Nat.Prime : ℤ) = r)).card : ℝ) ≤
        ε * (G.card : ℝ) := by
  obtain ⟨T_G, hTG2, hTG⟩ := good_prime_window_card_lower k hk
  set supp : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hh_ne
    funext i
    by_contra hne
    have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hemp] at this
    exact Finset.notMem_empty i this
  set s : ℕ := supp.card
  have hs1 : 1 ≤ s := Finset.one_le_card.mpr hsupp_ne
  have hsk : s ≤ k := by
    calc
      s ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := Fintype.card_fin k
  let e : Fin s ↪o Fin k := supp.orderEmbOfFin rfl
  have he_ne : ∀ j : Fin s, h (e j) ≠ 0 := fun j ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem supp rfl j)).2
  have hsum_eq_supp : ∀ n : ℕ,
      ∑ i : Fin k, h i * ((n + 1 + i.1).nth Nat.Prime : ℤ) =
        ∑ j : Fin s, h (e j) * ((n + 1 + (e j).1).nth Nat.Prime : ℤ) := by
    intro n
    have h1 : ∑ i : Fin k, h i * ((n + 1 + i.1).nth Nat.Prime : ℤ) =
        ∑ i ∈ supp, h i * ((n + 1 + i.1).nth Nat.Prime : ℤ) := by
      refine (Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ ?_).symm
      have h0 : h i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h0]
    rw [h1]
    have hmap : ∑ j : Fin s, h (e j) * ((n + 1 + (e j).1).nth Nat.Prime : ℤ) =
        ∑ i ∈ Finset.univ.map e.toEmbedding, h i * ((n + 1 + i.1).nth Nat.Prime : ℤ) :=
      (Finset.sum_map Finset.univ e.toEmbedding
        (fun i : Fin k ↦ h i * ((n + 1 + i.1).nth Nat.Prime : ℤ))).symm
    rw [hmap]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · intro hx
      have hrange : Set.range e = (supp : Set (Fin k)) := Finset.range_orderEmbOfFin supp rfl
      have hx' : x ∈ (supp : Set (Fin k)) := hx
      rw [← hrange] at hx'
      exact hx'
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem supp rfl j
  set Hsum : ℤ := ∑ j : Fin s, h (e j)
  set C_L : ℝ := 126 * (k : ℝ) * (k.factorial : ℝ)
  have hkfac_pos : 1 ≤ k.factorial := Nat.factorial_pos k
  have hCL_pos : 0 < C_L := by positivity
  have hCL_ge_one : 1 ≤ C_L := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr hkfac_pos
    dsimp only [C_L]; nlinarith
  have hlogX_bounds : ∀ t : ℕ, 2 ≤ t →
      let X := 2 * t ^ (5 * k.factorial)
      let L := Nat.floor ((20 * (k : ℝ)) * Real.log (X : ℝ))
      (5 * (k.factorial : ℝ)) * Real.log (t : ℝ) ≤ Real.log (X : ℝ) ∧
      Real.log (X : ℝ) ≤ (6 * (k.factorial : ℝ)) * Real.log (t : ℝ) ∧
      1 < Real.log (X : ℝ) ∧
      ((L + 1 : ℕ) : ℝ) ≤ (21 * (k : ℝ)) * Real.log (X : ℝ) ∧
      ((L + 1 : ℕ) : ℝ) ≤ C_L * Real.log (t : ℝ) := by
    intro t ht X L
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
    have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
    have hX_cast : (X : ℝ) = 2 * (t : ℝ) ^ (5 * k.factorial) := by
      simp only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlogX_eq : Real.log (X : ℝ) = Real.log 2 + (5 * (k.factorial : ℝ)) * Real.log (t : ℝ) := by
      rw [hX_cast, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ Real.log (t : ℝ) := Real.log_le_log (by norm_num) ht_real
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr hkfac_pos
    have hlo : (5 * (k.factorial : ℝ)) * Real.log (t : ℝ) ≤ Real.log (X : ℝ) := by linarith
    have hhi : Real.log (X : ℝ) ≤ (6 * (k.factorial : ℝ)) * Real.log (t : ℝ) := by nlinarith
    have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
      have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      nlinarith
    have hL1_le : ((L + 1 : ℕ) : ℝ) ≤ (21 * (k : ℝ)) * Real.log (X : ℝ) := by
      have hL_le : (L : ℝ) ≤ (20 * (k : ℝ)) * Real.log (X : ℝ) :=
        Nat.floor_le (by positivity)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      push_cast
      nlinarith
    have hL1_t : ((L + 1 : ℕ) : ℝ) ≤ C_L * Real.log (t : ℝ) := by
      dsimp only [C_L]
      nlinarith
    exact ⟨hlo, hhi, hlogX_gt1, hL1_le, hL1_t⟩
  -- Split into Case 1 (Hsum ≠ 0) and Case 2 (Hsum = 0)
  by_cases hHsum : Hsum ≠ 0
  · -- Case 1: Hsum ≠ 0 => q is uniquely determined by u_n, so card ≤ (L + 1) ^ s ≤ (L + 1) ^ k
    let B1 : ℝ := (((k + 2).factorial : ℕ) : ℝ) * (30 * (k.factorial : ℝ) * C_L ^ k) / (2 * ε) + 2
    set T₀ : ℕ := max T_G (Nat.ceil (Real.exp B1) + 1)
    refine ⟨T₀, le_trans hTG2 (le_max_left _ _), fun t ht ↦ ?_⟩
    intro X N L G
    have ht_TG : T_G ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 ≤ t := le_trans hTG2 ht_TG
    obtain ⟨hpi_k2, hG_lower, _⟩ := hTG t ht_TG
    obtain ⟨_, hlogX_hi, hlogX_gt1, _, hL1_t⟩ := hlogX_bounds t ht2
    set S := G.filter (fun n ↦ ∑ i : Fin k, h i * ((n + 1 + i.1).nth Nat.Prime : ℤ) = r)
    let uOf : ℕ → (Fin s → ℕ) := fun n j ↦
      (n + 1 + (e j).1).nth Nat.Prime - (n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime
    have hmaps : ∀ n ∈ S, uOf n ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (L + 1)) := by
      intro n hn
      have hn_G : n ∈ G := (Finset.mem_filter.mp hn).1
      have hgap : (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime ≤ L := (Finset.mem_filter.mp hn_G).2
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      have hlo : (n + 1).nth Nat.Prime ≤ (n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime :=
        prime_nth_strictMono.monotone (by omega)
      have hhi : (n + 1 + (e j).1).nth Nat.Prime ≤ (n + k).nth Nat.Prime := by
        have hlt : (e j).1 < k := (e j).2
        exact prime_nth_strictMono.monotone (by omega)
      dsimp only [uOf]
      omega
    have hinj : Set.InjOn uOf (S : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hEq
      have hr₁ : ∑ j : Fin s, h (e j) * ((n₁ + 1 + (e j).1).nth Nat.Prime : ℤ) = r := by
        rw [← hsum_eq_supp n₁]; exact (Finset.mem_filter.mp hn₁).2
      have hr₂ : ∑ j : Fin s, h (e j) * ((n₂ + 1 + (e j).1).nth Nat.Prime : ℤ) = r := by
        rw [← hsum_eq_supp n₂]; exact (Finset.mem_filter.mp hn₂).2
      have hdecomp : ∀ n : ℕ,
          ∑ j : Fin s, h (e j) * ((n + 1 + (e j).1).nth Nat.Prime : ℤ) =
          Hsum * ((n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime : ℤ) +
          ∑ j : Fin s, h (e j) * (uOf n j : ℤ) := by
        intro n
        dsimp only [Hsum]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hle : (n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime ≤ (n + 1 + (e j).1).nth Nat.Prime := by
          have hj0 : (⟨0, by omega⟩ : Fin s) ≤ j := Nat.zero_le j.1
          have he_le : e ⟨0, by omega⟩ ≤ e j := e.monotone hj0
          exact prime_nth_strictMono.monotone (by omega)
        have hcast : ((uOf n j : ℕ) : ℤ) =
            ((n + 1 + (e j).1).nth Nat.Prime : ℤ) - ((n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime : ℤ) :=
          Int.ofNat_sub hle
        rw [hcast]; ring
      rw [hdecomp n₁] at hr₁
      rw [hdecomp n₂, ← hEq] at hr₂
      have hmul_eq : Hsum * ((n₁ + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime : ℤ) =
          Hsum * ((n₂ + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime : ℤ) := by linarith
      have hp_eq_int : ((n₁ + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime : ℤ) =
          ((n₂ + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime : ℤ) :=
        mul_left_cancel₀ hHsum hmul_eq
      have hp_eq : (n₁ + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime =
          (n₂ + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime := Int.ofNat.inj hp_eq_int
      have hidx_eq := prime_nth_strictMono.injective hp_eq
      omega
    have hS_card : S.card ≤ (L + 1) ^ k := by
      have h1 : S.card ≤ (Fintype.piFinset (fun _ : Fin s ↦ Finset.range (L + 1))).card :=
        Finset.card_le_card_of_injOn uOf (fun n hn ↦ hmaps n hn) hinj
      rw [Fintype.card_piFinset_const, Finset.card_range] at h1
      exact h1.trans (Nat.pow_le_pow_right (by omega) hsk)
    have hS_real : (S.card : ℝ) ≤ C_L ^ k * (Real.log (t : ℝ)) ^ k := by
      calc
        (S.card : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast hS_card
        _ ≤ (C_L * Real.log (t : ℝ)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hL1_t k
        _ = C_L ^ k * (Real.log (t : ℝ)) ^ k := mul_pow _ _ _
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht2
    have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
    have hG_t : (2 * (t : ℝ)) / (30 * (k.factorial : ℝ) * Real.log (t : ℝ)) ≤ (G.card : ℝ) := by
      have ht_le_X : 2 * (t : ℝ) ≤ (X : ℝ) := by
        have : t ≤ t ^ (5 * k.factorial) := Nat.le_self_pow (by nlinarith) t
        have : 2 * t ≤ X := Nat.mul_le_mul_left 2 this
        exact_mod_cast this
      have hden : 5 * Real.log (X : ℝ) ≤ 30 * (k.factorial : ℝ) * Real.log (t : ℝ) := by linarith
      calc
        (2 * (t : ℝ)) / (30 * (k.factorial : ℝ) * Real.log (t : ℝ))
            ≤ (X : ℝ) / (30 * (k.factorial : ℝ) * Real.log (t : ℝ)) :=
              div_le_div_of_nonneg_right ht_le_X (by positivity)
        _ ≤ (X : ℝ) / (5 * Real.log (X : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity) hden
        _ ≤ (G.card : ℝ) := hG_lower
    have hlogt_gt_B1 : B1 < Real.log (t : ℝ) := by
      have ht_exp : Real.exp B1 < (t : ℝ) := by
        have h1 : Real.exp B1 ≤ (Nat.ceil (Real.exp B1) : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil (Real.exp B1) + 1 : ℕ) : ℝ) ≤ (t : ℝ) :=
          Nat.cast_le.mpr (le_trans (le_max_right T_G _) ht)
        push_cast at h2; linarith
      have := Real.log_lt_log (Real.exp_pos B1) ht_exp
      rwa [Real.log_exp] at this
    have hpow_div := pow_log_div_self_le (k + 1) (t : ℝ) (by linarith)
    have hratio_le : (Real.log (t : ℝ)) ^ (k + 1) / (t : ℝ) ≤
        (2 * ε) / (30 * (k.factorial : ℝ) * C_L ^ k) := by
      refine hpow_div.trans ?_
      rw [div_le_div_iff₀ hlogt_pos (by positivity)]
      have hB1_le : (((k + 2).factorial : ℕ) : ℝ) * (30 * (k.factorial : ℝ) * C_L ^ k) / (2 * ε) ≤
          Real.log (t : ℝ) := by dsimp only [B1] at hlogt_gt_B1; linarith
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hB1_le
      have hk2 : k + 1 + 1 = k + 2 := by omega
      rw [hk2]
      linarith
    have hmul_target : C_L ^ k * (Real.log (t : ℝ)) ^ k ≤
        ε * ((2 * (t : ℝ)) / (30 * (k.factorial : ℝ) * Real.log (t : ℝ))) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith only [ht_real]
      have h1 : (Real.log (t : ℝ)) ^ (k + 1) * (30 * (k.factorial : ℝ) * C_L ^ k) ≤
          (2 * ε) * (t : ℝ) := (div_le_div_iff₀ ht_pos (by positivity)).mp hratio_le
      rw [pow_succ] at h1
      have hden_pos : (0 : ℝ) < 30 * (k.factorial : ℝ) * Real.log (t : ℝ) := by positivity
      rw [mul_div_assoc', le_div_iff₀ hden_pos]
      linarith only [h1]
    exact hS_real.trans (hmul_target.trans (mul_le_mul_of_nonneg_left hG_t hε.le))
  · -- Case 2: Hsum = 0 => 2 ≤ s, group by u_n (at most (L+1)^(s-2) tuples) and apply Selberg sieve!
    push Not at hHsum
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs1_eq : s = 1 := by omega
      have hsum1 : Hsum = h (e ⟨0, by omega⟩) := by
        dsimp only [Hsum]
        have huniv : (Finset.univ : Finset (Fin s)) = {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext; omega
        rw [huniv, Finset.sum_singleton]
      exact he_ne ⟨0, by omega⟩ (hsum1.symm.trans hHsum)
    -- Explicit constants for Case 2
    let A1 : ℝ := (((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) + ((s * s : ℕ) : ℝ) * Real.log C_L) /
      Real.log 2 + 1
    let A2 : ℝ := ((s * s : ℕ) : ℝ) / Real.log 2 + 1
    let CB : ℝ := 5 * (21 * (k : ℝ)) ^ (s - 2) * (6 * (s : ℝ) * A2) ^ s
    let CA : ℝ := 30 * (k.factorial : ℝ) * C_L ^ k
    let B_log : ℝ := (((k + 2).factorial : ℕ) : ℝ) * CA / (ε / 2) + 2
    let B_llog : ℝ := max (max 1 A1) ((((s + 1).factorial : ℕ) : ℝ) * CB / (ε / 2) + 2)
    set T₀ : ℕ := max T_G (max (Nat.ceil (Real.exp B_log) + 1)
      (Nat.ceil (Real.exp (Real.exp B_llog)) + 1))
    refine ⟨T₀, le_trans hTG2 (le_max_left _ _), fun t ht ↦ ?_⟩
    intro X N L G
    have ht_TG : T_G ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 ≤ t := le_trans hTG2 ht_TG
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht2
    have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
    obtain ⟨hpi_k2, hG_lower, _⟩ := hTG t ht_TG
    obtain ⟨hlogX_lo, hlogX_hi, hlogX_gt1, hL1_X, hL1_t⟩ := hlogX_bounds t ht2
    have hlogt_gt_Blog : B_log < Real.log (t : ℝ) := by
      have ht_exp : Real.exp B_log < (t : ℝ) := by
        have h1 : Real.exp B_log ≤ (Nat.ceil (Real.exp B_log) : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil (Real.exp B_log) + 1 : ℕ) : ℝ) ≤ (t : ℝ) :=
          Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right T_G _) ht))
        push_cast at h2; linarith
      have := Real.log_lt_log (Real.exp_pos B_log) ht_exp
      rwa [Real.log_exp] at this
    have hllogt_gt : B_llog < Real.log (Real.log (t : ℝ)) := by
      have ht_exp : Real.exp (Real.exp B_llog) < (t : ℝ) := by
        have h1 : Real.exp (Real.exp B_llog) ≤ (Nat.ceil (Real.exp (Real.exp B_llog)) : ℝ) :=
          Nat.le_ceil _
        have h2 : ((Nat.ceil (Real.exp (Real.exp B_llog)) + 1 : ℕ) : ℝ) ≤ (t : ℝ) :=
          Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right T_G _) ht))
        push_cast at h2; linarith
      have h1 : Real.exp B_llog < Real.log (t : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) ht_exp
        rwa [Real.log_exp] at this
      have h2 := Real.log_lt_log (Real.exp_pos B_llog) h1
      rwa [Real.log_exp] at h2
    have hllogt_gt1 : 1 < Real.log (Real.log (t : ℝ)) :=
      lt_of_le_of_lt (le_trans (le_max_left 1 A1) (le_max_left _ _)) hllogt_gt
    have hlogt_gt1 : 1 < Real.log (t : ℝ) := by
      by_contra hle
      have hnonpos : Real.log (Real.log (t : ℝ)) ≤ 0 := Real.log_nonpos hlogt_pos.le (by linarith only [hle])
      linarith only [hnonpos, hllogt_gt1]
    set S := G.filter (fun n ↦ ∑ i : Fin k, h i * ((n + 1 + i.1).nth Nat.Prime : ℤ) = r)
    let uOf : ℕ → (Fin s → ℕ) := fun n j ↦
      (n + 1 + (e j).1).nth Nat.Prime - (n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime
    set Ugood := S.image uOf
    -- Step A: Bound Ugood.card ≤ (L + 1) ^ (s - 2)
    have hUgood_card : Ugood.card ≤ (L + 1) ^ (s - 2) := by
      let proj : (Fin s → ℕ) → (Fin (s - 2) → ℕ) := fun u j ↦ u ⟨j.1 + 1, by omega⟩
      have hmaps : ∀ u ∈ Ugood, proj u ∈ Fintype.piFinset (fun _ : Fin (s - 2) ↦ Finset.range (L + 1)) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨n, hn, rfl⟩
        have hn_G : n ∈ G := (Finset.mem_filter.mp hn).1
        have hgap : (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime ≤ L := (Finset.mem_filter.mp hn_G).2
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_range]
        dsimp only [proj, uOf]
        have hlo : (n + 1).nth Nat.Prime ≤ (n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime :=
          prime_nth_strictMono.monotone (by omega)
        have hhi : (n + 1 + (e ⟨j.1 + 1, by omega⟩).1).nth Nat.Prime ≤ (n + k).nth Nat.Prime := by
          have hlt := (e ⟨j.1 + 1, by omega⟩).2
          exact prime_nth_strictMono.monotone (by omega)
        omega
      have hu_eq_r : ∀ u ∈ Ugood, ∑ j : Fin s, h (e j) * (u j : ℤ) = r := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨n, hn, rfl⟩
        have hr_n : ∑ j : Fin s, h (e j) * ((n + 1 + (e j).1).nth Nat.Prime : ℤ) = r := by
          rw [← hsum_eq_supp n]; exact (Finset.mem_filter.mp hn).2
        have hdecomp : ∑ j : Fin s, h (e j) * ((n + 1 + (e j).1).nth Nat.Prime : ℤ) =
            Hsum * ((n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime : ℤ) +
            ∑ j : Fin s, h (e j) * (uOf n j : ℤ) := by
          dsimp only [Hsum]
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hle : (n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime ≤ (n + 1 + (e j).1).nth Nat.Prime := by
            have hj0 : (⟨0, by omega⟩ : Fin s) ≤ j := Nat.zero_le j.1
            have he_le : e ⟨0, by omega⟩ ≤ e j := e.monotone hj0
            exact prime_nth_strictMono.monotone (by omega)
          have hcast : ((uOf n j : ℕ) : ℤ) =
              ((n + 1 + (e j).1).nth Nat.Prime : ℤ) - ((n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime : ℤ) :=
            Int.ofNat_sub hle
          rw [hcast]; ring
        rw [hdecomp, hHsum, zero_mul, zero_add] at hr_n
        exact hr_n
      have hu_zero : ∀ u ∈ Ugood, u ⟨0, by omega⟩ = 0 := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨n, _, rfl⟩
        simp [uOf]
      have hinj : Set.InjOn proj (Ugood : Set (Fin s → ℕ)) := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have h0₁ := hu_zero u₁ hu₁
        have h0₂ := hu_zero u₂ hu₂
        have hmid : ∀ j : Fin s, j.1 < s - 1 → u₁ j = u₂ j := by
          intro j hj
          by_cases hj0 : j.1 = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [this, h0₁, h0₂]
          · have hlt : j.1 - 1 < s - 2 := by omega
            have := congrFun hEq ⟨j.1 - 1, hlt⟩
            dsimp only [proj] at this
            have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
            rwa [hjeq] at this
        have hlast : u₁ ⟨s - 1, by omega⟩ = u₂ ⟨s - 1, by omega⟩ := by
          set jL : Fin s := ⟨s - 1, by omega⟩
          have h1 := hu_eq_r u₁ hu₁
          have h2 := hu_eq_r u₂ hu₂
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jL)] at h1 h2
          have hrest : ∑ j ∈ Finset.univ.erase jL, h (e j) * (u₁ j : ℤ) =
              ∑ j ∈ Finset.univ.erase jL, h (e j) * (u₂ j : ℤ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_ne : j ≠ jL := (Finset.mem_erase.mp hj).1
            have hj_lt : j.1 < s - 1 := by
              have hne_val : j.1 ≠ s - 1 := fun hv ↦ hj_ne (Fin.ext hv)
              omega
            rw [hmid j hj_lt]
          have hmul : h (e jL) * (u₁ jL : ℤ) = h (e jL) * (u₂ jL : ℤ) := by linarith
          exact Int.ofNat.inj (mul_left_cancel₀ (he_ne jL) hmul)
        funext j
        by_cases hj : j.1 < s - 1
        · exact hmid j hj
        · have : j = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact hlast
      have h1 := Finset.card_le_card_of_injOn proj (fun u hu ↦ hmaps u hu) hinj
      simpa [Fintype.card_piFinset_const, Finset.card_range] using h1
    -- Step B: Bound each fiber S.filter (uOf · = u) via prime_fiber_selberg_bound!
    have hA1_le : A1 ≤ Real.log (Real.log (t : ℝ)) :=
      (le_trans (le_max_right 1 A1) (le_max_left _ _)).trans hllogt_gt.le
    have hfib_le : ∀ u ∈ Ugood,
        ((S.filter (fun n ↦ uOf n = u)).card : ℝ) ≤
          (X : ℝ) / (t : ℝ) + (X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨n₀, hn₀, rfl⟩
      have hu_strict : StrictMono (uOf n₀) := by
        intro j₁ j₂ hlt
        dsimp only [uOf]
        have h1 : (n₀ + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime ≤
            (n₀ + 1 + (e j₁).1).nth Nat.Prime := by
          have hj0 : (⟨0, by omega⟩ : Fin s) ≤ j₁ := Nat.zero_le j₁.1
          have he_le : e ⟨0, by omega⟩ ≤ e j₁ := e.monotone hj0
          exact prime_nth_strictMono.monotone (by omega)
        have h2 : (n₀ + 1 + (e j₁).1).nth Nat.Prime <
            (n₀ + 1 + (e j₂).1).nth Nat.Prime :=
          prime_nth_strictMono (by have := e.strictMono hlt; omega)
        omega
      have hu_le_L : ∀ j : Fin s, uOf n₀ j ≤ L := by
        intro j
        have hgap := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₀).1).2
        have hlo : (n₀ + 1).nth Nat.Prime ≤ (n₀ + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime :=
          prime_nth_strictMono.monotone (by omega)
        have hhi : (n₀ + 1 + (e j).1).nth Nat.Prime ≤ (n₀ + k).nth Nat.Prime := by
          have := (e j).2
          exact prime_nth_strictMono.monotone (by omega)
        dsimp only [uOf]; omega
      -- Inject fiber into (Icc 1 X).filter (fun q ↦ ∀ j, Nat.Prime (q + uOf n₀ j))
      let toQ : ℕ → ℕ := fun n ↦ (n + 1 + (e ⟨0, by omega⟩).1).nth Nat.Prime
      have hfib_inj_card : (S.filter (fun n ↦ uOf n = uOf n₀)).card ≤
          ((Finset.Icc 1 X).filter (fun q ↦ ∀ j : Fin s, Nat.Prime (q + uOf n₀ j))).card := by
        refine Finset.card_le_card_of_injOn toQ ?_ ?_
        · intro n hn
          rw [Finset.mem_coe, Finset.mem_filter] at hn ⊢
          have hn_G := (Finset.mem_filter.mp hn.1).1
          have hn_lt_N : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn_G).1
          have hlt_cnt : n + 1 + (e ⟨0, by omega⟩).1 < Nat.count Nat.Prime (X + 1) := by
            have := (e ⟨0, by omega⟩).2; omega
          have hq_lt : toQ n < X + 1 := Nat.nth_lt_of_lt_count hlt_cnt
          have hq_prime : (toQ n).Prime := prime_nth_isPrime _
          refine ⟨Finset.mem_Icc.mpr ⟨hq_prime.one_le, by omega⟩, fun j ↦ ?_⟩
          have hj_eq : uOf n j = uOf n₀ j := congrFun hn.2 j
          rw [← hj_eq]
          have hle : toQ n ≤ (n + 1 + (e j).1).nth Nat.Prime := by
            have hj0 : (⟨0, by omega⟩ : Fin s) ≤ j := Nat.zero_le j.1
            have he_le : e ⟨0, by omega⟩ ≤ e j := e.monotone hj0
            exact prime_nth_strictMono.monotone (by omega)
          have hadd : toQ n + uOf n j = (n + 1 + (e j).1).nth Nat.Prime := by
            dsimp only [toQ, uOf] at hle ⊢; omega
          rw [hadd]
          exact prime_nth_isPrime _
        · intro n₁ _ n₂ _ hEq
          have hidx := prime_nth_strictMono.injective hEq
          omega
      have hcard_cast : ((S.filter (fun n ↦ uOf n = uOf n₀)).card : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun q ↦ ∀ j : Fin s, Nat.Prime (q + uOf n₀ j))).card : ℝ) :=
        Nat.cast_le.mpr hfib_inj_card
      exact hcard_cast.trans
        (prime_fiber_selberg_bound k s hk hs2 hsk t ht2 X L rfl hL1_t hlogX_hi hlogX_gt1
          hA1_le hllogt_gt1 (uOf n₀) hu_strict hu_le_L)
    -- Sum over all fibers u ∈ Ugood
    have hS_total : (S.card : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
        ((X : ℝ) / (t : ℝ) +
          (X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s) := by
      have hfib_sum : (S.card : ℝ) = ∑ u ∈ Ugood, ((S.filter (fun n ↦ uOf n = u)).card : ℝ) := by
        have hnat : ∑ u ∈ Ugood, (S.filter (fun n ↦ uOf n = u)).card = S.card := by
          have h1 := Finset.sum_fiberwise_of_maps_to (s := S) (t := Ugood) (g := uOf)
            (fun n hn ↦ Finset.mem_image_of_mem uOf hn) (fun _ ↦ (1 : ℕ))
          simpa using h1
        exact_mod_cast hnat.symm
      rw [hfib_sum]
      calc
        ∑ u ∈ Ugood, ((S.filter (fun n ↦ uOf n = u)).card : ℝ)
            ≤ ∑ _u ∈ Ugood, ((X : ℝ) / (t : ℝ) +
                (X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s) :=
              Finset.sum_le_sum hfib_le
        _ = (Ugood.card : ℝ) * ((X : ℝ) / (t : ℝ) +
              (X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((L + 1 : ℕ) : ℝ) ^ (s - 2) * ((X : ℝ) / (t : ℝ) +
              (X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast hUgood_card
    -- Bound Term A ≤ (ε / 2) * (X / (5 * log X))
    have hTermA : ((L + 1 : ℕ) : ℝ) ^ (s - 2) * ((X : ℝ) / (t : ℝ)) ≤
        (ε / 2) * ((X : ℝ) / (5 * Real.log (X : ℝ))) := by
      have hL_pow : ((L + 1 : ℕ) : ℝ) ^ (s - 2) ≤ C_L ^ k * (Real.log (t : ℝ)) ^ k := by
        have h1 : ((L + 1 : ℕ) : ℝ) ^ (s - 2) ≤ ((L + 1 : ℕ) : ℝ) ^ k :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L + 1)) (by omega)
        calc
          ((L + 1 : ℕ) : ℝ) ^ (s - 2) ≤ ((L + 1 : ℕ) : ℝ) ^ k := h1
          _ ≤ (C_L * Real.log (t : ℝ)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hL1_t k
          _ = C_L ^ k * (Real.log (t : ℝ)) ^ k := mul_pow _ _ _
      have hpow_t := pow_log_div_self_le (k + 1) (t : ℝ) (by linarith)
      have hCA_pos : 0 < CA := by positivity
      have hratio : CA * ((Real.log (t : ℝ)) ^ (k + 1) / (t : ℝ)) ≤ ε / 2 := by
        have h1 : (((k + 2).factorial : ℕ) : ℝ) / Real.log (t : ℝ) ≤ (ε / 2) / CA := by
          rw [div_le_div_iff₀ hlogt_pos hCA_pos]
          have h2 : (((k + 2).factorial : ℕ) : ℝ) * CA / (ε / 2) ≤ Real.log (t : ℝ) := by
            dsimp only [B_log] at hlogt_gt_Blog; linarith only [hlogt_gt_Blog]
          have h3 := (div_le_iff₀ (by positivity : 0 < ε / 2)).mp h2
          linarith only [h3]
        have hpow_t' : (Real.log (t : ℝ)) ^ (k + 1) / (t : ℝ) ≤
            (((k + 2).factorial : ℕ) : ℝ) / Real.log (t : ℝ) := by
          have hk2 : k + 1 + 1 = k + 2 := by omega
          rwa [hk2] at hpow_t
        have h2 := mul_le_mul_of_nonneg_left (hpow_t'.trans h1) hCA_pos.le
        have hcancel : CA * ((ε / 2) / CA) = ε / 2 := mul_div_cancel₀ _ hCA_pos.ne'
        linarith only [h2, hcancel]
      have hprod_le : ((L + 1 : ℕ) : ℝ) ^ (s - 2) * (5 * Real.log (X : ℝ)) / (t : ℝ) ≤ ε / 2 := by
        have h1 : ((L + 1 : ℕ) : ℝ) ^ (s - 2) * (5 * Real.log (X : ℝ)) ≤
            CA * (Real.log (t : ℝ)) ^ (k + 1) := by
          have h5X : 5 * Real.log (X : ℝ) ≤ 30 * (k.factorial : ℝ) * Real.log (t : ℝ) := by linarith
          calc
            ((L + 1 : ℕ) : ℝ) ^ (s - 2) * (5 * Real.log (X : ℝ))
                ≤ (C_L ^ k * (Real.log (t : ℝ)) ^ k) * (30 * (k.factorial : ℝ) * Real.log (t : ℝ)) :=
                  mul_le_mul hL_pow h5X (by positivity) (by positivity)
            _ = CA * (Real.log (t : ℝ)) ^ (k + 1) := by dsimp only [CA]; rw [pow_succ]; ring
        calc
          ((L + 1 : ℕ) : ℝ) ^ (s - 2) * (5 * Real.log (X : ℝ)) / (t : ℝ)
              ≤ (CA * (Real.log (t : ℝ)) ^ (k + 1)) / (t : ℝ) :=
                div_le_div_of_nonneg_right h1 (by linarith)
          _ = CA * ((Real.log (t : ℝ)) ^ (k + 1) / (t : ℝ)) := mul_div_assoc _ _ _
          _ ≤ ε / 2 := hratio
      have hX_nonneg : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
      have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
      have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
      have hrew : ((L + 1 : ℕ) : ℝ) ^ (s - 2) * ((X : ℝ) / (t : ℝ)) =
          (((L + 1 : ℕ) : ℝ) ^ (s - 2) * (5 * Real.log (X : ℝ)) / (t : ℝ)) *
            ((X : ℝ) / (5 * Real.log (X : ℝ))) := by
        field_simp [hlogX_pos.ne', ht_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
    -- Bound Term B ≤ (ε / 2) * (X / (5 * log X))
    have hTermB : ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
        ((X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s) ≤
        (ε / 2) * ((X : ℝ) / (5 * Real.log (X : ℝ))) := by
      have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
      have hL_pow_X : ((L + 1 : ℕ) : ℝ) ^ (s - 2) ≤ (21 * (k : ℝ)) ^ (s - 2) * (Real.log (X : ℝ)) ^ (s - 2) := by
        calc
          ((L + 1 : ℕ) : ℝ) ^ (s - 2) ≤ ((21 * (k : ℝ)) * Real.log (X : ℝ)) ^ (s - 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hL1_X (s - 2)
          _ = (21 * (k : ℝ)) ^ (s - 2) * (Real.log (X : ℝ)) ^ (s - 2) := mul_pow _ _ _
      have hs_split : (Real.log (X : ℝ)) ^ s = (Real.log (X : ℝ)) ^ (s - 2) * (Real.log (X : ℝ)) ^ 2 := by
        rw [← pow_add, show s - 2 + 2 = s by omega]
      have hlogt_le_logX : Real.log (t : ℝ) ≤ Real.log (X : ℝ) := by
        have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr hkfac_pos
        nlinarith only [hlogX_lo, hfac1, hlogt_pos]
      have hCB_pos : 0 < CB := by
        have hA2_pos : 0 < A2 := by
          dsimp only [A2]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
        positivity
      have hpow_ll := pow_log_div_self_le s (Real.log (t : ℝ)) hlogt_gt1
      have hratio_B : CB * ((Real.log (Real.log (t : ℝ))) ^ s / Real.log (X : ℝ)) ≤ ε / 2 := by
        have h1 : (Real.log (Real.log (t : ℝ))) ^ s / Real.log (X : ℝ) ≤
            (Real.log (Real.log (t : ℝ))) ^ s / Real.log (t : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogt_pos hlogt_le_logX
        have h2 : (((s + 1).factorial : ℕ) : ℝ) / Real.log (Real.log (t : ℝ)) ≤ (ε / 2) / CB := by
          rw [div_le_div_iff₀ (by linarith only [hllogt_gt1] : 0 < Real.log (Real.log (t : ℝ))) hCB_pos]
          have hBll : (((s + 1).factorial : ℕ) : ℝ) * CB / (ε / 2) ≤ Real.log (Real.log (t : ℝ)) := by
            have : (((s + 1).factorial : ℕ) : ℝ) * CB / (ε / 2) + 2 ≤ B_llog := le_max_right _ _
            linarith only [this, hllogt_gt]
          have h2' := (div_le_iff₀ (by positivity : 0 < ε / 2)).mp hBll
          linarith only [h2']
        have h3 := mul_le_mul_of_nonneg_left ((h1.trans hpow_ll).trans h2) hCB_pos.le
        have hcancel : CB * ((ε / 2) / CB) = ε / 2 := mul_div_cancel₀ _ hCB_pos.ne'
        linarith only [h3, hcancel]
      have hA2_nonneg : 0 ≤ A2 := by
        dsimp only [A2]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
      have hsimp_B :
          ((21 * (k : ℝ)) ^ (s - 2) * (Real.log (X : ℝ)) ^ (s - 2)) *
            ((X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s) =
          (CB * ((Real.log (Real.log (t : ℝ))) ^ s / Real.log (X : ℝ))) *
            ((X : ℝ) / (5 * Real.log (X : ℝ))) := by
        rw [div_pow, mul_pow, hs_split]
        dsimp only [CB]
        have hpow_ne : (Real.log (X : ℝ)) ^ (s - 2) ≠ 0 := pow_ne_zero _ hlogX_pos.ne'
        field_simp [hlogX_pos.ne', hpow_ne]
        rw [mul_pow, mul_pow]
        ring
      calc
        ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
            ((X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s)
            ≤ ((21 * (k : ℝ)) ^ (s - 2) * (Real.log (X : ℝ)) ^ (s - 2)) *
                ((X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s) :=
              mul_le_mul_of_nonneg_right hL_pow_X (by positivity)
        _ = (CB * ((Real.log (Real.log (t : ℝ))) ^ s / Real.log (X : ℝ))) *
              ((X : ℝ) / (5 * Real.log (X : ℝ))) := hsimp_B
        _ ≤ (ε / 2) * ((X : ℝ) / (5 * Real.log (X : ℝ))) :=
              mul_le_mul_of_nonneg_right hratio_B (by positivity)
    calc
      (S.card : ℝ)
          ≤ ((L + 1 : ℕ) : ℝ) ^ (s - 2) * ((X : ℝ) / (t : ℝ)) +
              ((L + 1 : ℕ) : ℝ) ^ (s - 2) *
                ((X : ℝ) * (6 * (s : ℝ) * A2 * Real.log (Real.log (t : ℝ)) / Real.log (X : ℝ)) ^ s) := by
            linarith [hS_total]
      _ ≤ (ε / 2) * ((X : ℝ) / (5 * Real.log (X : ℝ))) +
            (ε / 2) * ((X : ℝ) / (5 * Real.log (X : ℝ))) := add_le_add hTermA hTermB
      _ = ε * ((X : ℝ) / (5 * Real.log (X : ℝ))) := by ring
      _ ≤ ε * (G.card : ℝ) := mul_le_mul_of_nonneg_left hG_lower hε.le

/-! ### Part 2c: Key Prime Density Lemma and Nested-Interval Construction (`erdos_997.variants.irrational`) -/

private lemma exists_prime_block_large_testFunc (u v : ℝ) (huv : u < v) (k : ℕ) (hk : 64 ≤ k) :
    ∃ n : ℕ, ∃ a b : ℝ, u < a ∧ a < b ∧ b < v ∧
      ∀ α ∈ Icc a b, (k : ℝ) / 64 ≤
        ∑ m ∈ Finset.Ioc n (n + k), testFunc (α * (m.nth Nat.Prime : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  set R : ℕ := Nat.ceil (8 * (3 / 2 : ℝ) ^ k / (Real.pi * (v - u))) + 1
  have hR_pos : 1 ≤ R := by omega
  have hR_real : 8 * (3 / 2 : ℝ) ^ k / (Real.pi * (v - u)) ≤ (R : ℝ) := by
    have h1 : 8 * (3 / 2 : ℝ) ^ k / (Real.pi * (v - u)) ≤
        (Nat.ceil (8 * (3 / 2 : ℝ) ^ k / (Real.pi * (v - u))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 * (3 / 2 : ℝ) ^ k / (Real.pi * (v - u))) : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast Nat.le_succ _
    linarith
  set Hnz := (Fintype.piFinset (fun _ : Fin k ↦ signSet)).erase 0
  set Rnz := (Finset.Icc (-(R : ℤ)) (R : ℤ)).erase 0
  set ε : ℝ := 1 / (16 * (3 / 2 : ℝ) ^ k * (R : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨T_G, hTG2, hTG⟩ := good_prime_window_card_lower k hk1
  -- Get uniform threshold T across all (h, r) ∈ Hnz ×ˢ Rnz
  have hex_pair : ∀ p : (Fin k → ℤ) × ℤ, ∃ T : ℕ,
      p ∈ Hnz ×ˢ Rnz → ∀ t ≥ T,
        let X := 2 * t ^ (5 * k.factorial)
        let N := Nat.count Nat.Prime (X + 1) - k - 1
        let L := Nat.floor ((20 * (k : ℝ)) * Real.log (X : ℝ))
        let G := (Finset.range N).filter
          (fun n ↦ (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime ≤ L)
        ((G.filter (fun n ↦ ∑ i : Fin k, p.1 i * ((n + 1 + i.1).nth Nat.Prime : ℤ) = p.2)).card : ℝ) ≤
          ε * (G.card : ℝ) := by
    intro ⟨h, r⟩
    by_cases hp : (h, r) ∈ Hnz ×ˢ Rnz
    · rcases Finset.mem_product.mp hp with ⟨hh, hr⟩
      have hh_mem := (Finset.mem_erase.mp hh).2
      have hh_ne := (Finset.mem_erase.mp hh).1
      have hr_ne := (Finset.mem_erase.mp hr).1
      obtain ⟨T, _, hT⟩ := prime_linear_relation_ratio_small k hk1 h hh_mem hh_ne r hr_ne ε hε_pos
      exact ⟨T, fun _ ↦ hT⟩
    · exact ⟨0, fun h' ↦ absurd h' hp⟩
  choose Tfun hTfun using hex_pair
  set t : ℕ := max T_G ((Hnz ×ˢ Rnz).sup Tfun)
  have ht_TG : T_G ≤ t := le_max_left _ _
  obtain ⟨_, _, hG_pos⟩ := hTG t ht_TG
  set X := 2 * t ^ (5 * k.factorial)
  set N := Nat.count Nat.Prime (X + 1) - k - 1
  set L := Nat.floor ((20 * (k : ℝ)) * Real.log (X : ℝ))
  set G := (Finset.range N).filter
    (fun n ↦ (n + k).nth Nat.Prime - (n + 1).nth Nat.Prime ≤ L)
  have hG_real_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Define F n α = ∏ i : Fin k, (1 + (1/2) * cos (2π α p_{n+1+i}))
  let F : ℕ → ℝ → ℝ := fun n α ↦
    ∏ i : Fin k, (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * α * ((n + 1 + i.1).nth Nat.Prime : ℝ)))
  let w : (Fin k → ℤ) → ℝ := fun h ↦
    (4 : ℝ)⁻¹ ^ (Finset.univ.filter (fun m : Fin k ↦ h m ≠ 0)).card
  let ξ : ℕ → (Fin k → ℤ) → ℤ := fun n h ↦
    ∑ i : Fin k, h i * ((n + 1 + i.1).nth Nat.Prime : ℤ)
  have h0_mem : (0 : Fin k → ℤ) ∈ Fintype.piFinset (fun _ : Fin k ↦ signSet) := by
    rw [Fintype.mem_piFinset]; intro _; simp [signSet]
  -- Integral of F n over u..v
  have hint_F : ∀ n : ℕ,
      (v - u)⁻¹ * ∫ α in u..v, F n α =
        1 + ∑ h ∈ Hnz, w h * ((v - u)⁻¹ * ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n h : ℝ))) := by
    intro n
    have hexpand : ∀ α : ℝ, F n α =
        ∑ h ∈ Fintype.piFinset (fun _ : Fin k ↦ signSet),
          w h * Real.cos (2 * Real.pi * α * (ξ n h : ℝ)) := by
      intro α
      have h1 := prod_one_add_half_cos_eq k (fun i ↦ ((n + 1 + i.1).nth Nat.Prime : ℝ)) α
      dsimp only [F, w, ξ]
      rw [h1]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      congr 2; push_cast; rfl
    have hint_eq : ∫ α in u..v, F n α =
        ∑ h ∈ Fintype.piFinset (fun _ : Fin k ↦ signSet),
          w h * ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n h : ℝ)) := by
      calc
        ∫ α in u..v, F n α
            = ∫ α in u..v, ∑ h ∈ Fintype.piFinset (fun _ : Fin k ↦ signSet),
                w h * Real.cos (2 * Real.pi * α * (ξ n h : ℝ)) := by
              refine intervalIntegral.integral_congr fun α _ ↦ hexpand α
        _ = ∑ h ∈ Fintype.piFinset (fun _ : Fin k ↦ signSet),
              ∫ α in u..v, w h * Real.cos (2 * Real.pi * α * (ξ n h : ℝ)) := by
              refine intervalIntegral.integral_finsetSum fun h _ ↦ ?_
              exact ((Real.continuous_cos.comp
                ((continuous_const.mul continuous_id).mul continuous_const)).const_mul _).intervalIntegrable _ _
        _ = ∑ h ∈ Fintype.piFinset (fun _ : Fin k ↦ signSet),
              w h * ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n h : ℝ)) := by
              refine Finset.sum_congr rfl fun h _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hint_eq, Finset.mul_sum, ← Finset.add_sum_erase _ _ h0_mem]
    have h0_term : (v - u)⁻¹ * (w 0 * ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n 0 : ℝ))) = 1 := by
      have hw0 : w 0 = 1 := by simp [w]
      have hξ0 : ξ n 0 = 0 := by simp [ξ]
      rw [hw0, hξ0]
      simp [inv_mul_cancel₀ hvu_pos.ne']
    rw [h0_term]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  -- Lower bound each term for n ∈ G and h ∈ Hnz
  have hterm_lower : ∀ n : ℕ, ∀ h ∈ Hnz,
      -(w h * (1 / (Real.pi * (v - u) * (R : ℝ)))) -
        (if ξ n h ∈ Rnz then w h else 0) ≤
      w h * ((v - u)⁻¹ * ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n h : ℝ))) := by
    intro n h _
    have hw_nonneg : 0 ≤ w h := by dsimp only [w]; positivity
    by_cases hξ0 : ξ n h = 0
    · rw [hξ0]
      have hnot : (0 : ℤ) ∉ Rnz := Finset.notMem_erase 0 _
      simp only [hnot, ↓reduceIte, sub_zero, Int.cast_zero, mul_zero, Real.cos_zero,
        intervalIntegral.integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hvu_pos.ne']
      have hpos : 0 ≤ w h * (1 / (Real.pi * (v - u) * (R : ℝ))) := by positivity
      linarith
    · by_cases hRmem : ξ n h ∈ Rnz
      · simp only [hRmem, ↓reduceIte]
        have habs : |(v - u)⁻¹ * ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n h : ℝ))| ≤ 1 := by
          have hint_le : |∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n h : ℝ))| ≤ v - u := by
            have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) huv.le
              (f := fun α ↦ Real.cos (2 * Real.pi * α * (ξ n h : ℝ)))
            have h2 : ∫ α in u..v, |Real.cos (2 * Real.pi * α * (ξ n h : ℝ))| ≤
                ∫ _α in u..v, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on huv.le ?_ intervalIntegrable_const fun α _ ↦
                Real.abs_cos_le_one _
              exact (Real.continuous_cos.comp
                ((continuous_const.mul continuous_id).mul continuous_const)).abs.intervalIntegrable _ _
            have h3 : ∫ _α in u..v, (1 : ℝ) = v - u := by simp
            linarith
          rw [abs_mul, abs_of_pos (inv_pos.mpr hvu_pos)]
          calc
            (v - u)⁻¹ * |∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n h : ℝ))|
                ≤ (v - u)⁻¹ * (v - u) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvu_pos.le)
            _ = 1 := inv_mul_cancel₀ hvu_pos.ne'
        have hlo : -1 ≤ (v - u)⁻¹ * ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n h : ℝ)) :=
          (abs_le.mp habs).1
        have hmul := mul_le_mul_of_nonneg_left hlo hw_nonneg
        have hpos : 0 ≤ w h * (1 / (Real.pi * (v - u) * (R : ℝ))) := by positivity
        linarith
      · simp only [hRmem, ↓reduceIte, sub_zero]
        have hgt_R : (R : ℝ) ≤ (|ξ n h| : ℝ) := by
          have hnot_Icc : ξ n h ∉ Finset.Icc (-(R : ℤ)) (R : ℤ) := fun hmem ↦
            hRmem (Finset.mem_erase.mpr ⟨hξ0, hmem⟩)
          rw [Finset.mem_Icc] at hnot_Icc
          have hgt_int : (R : ℤ) < |ξ n h| := by
            rcases lt_or_gt_of_ne hξ0 with hlt | hgt
            · rw [abs_of_neg hlt]; omega
            · rw [abs_of_pos hgt]; omega
          exact_mod_cast hgt_int.le
        have habs := abs_integral_cos_mul_le u v huv (ξ n h) hξ0
        have hle_R : 1 / (Real.pi * (v - u) * (|ξ n h| : ℝ)) ≤ 1 / (Real.pi * (v - u) * (R : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hgt_R (by positivity)
        have hlo : -(1 / (Real.pi * (v - u) * (R : ℝ))) ≤
            (v - u)⁻¹ * ∫ α in u..v, Real.cos (2 * Real.pi * α * (ξ n h : ℝ)) :=
          (abs_le.mp (habs.trans hle_R)).1
        have hmul := mul_le_mul_of_nonneg_left hlo hw_nonneg
        linarith
  -- Sum over n ∈ G and get average ≥ 3/4
  have hsum_w : ∑ h ∈ Hnz, w h ≤ (3 / 2 : ℝ) ^ k := by
    have h1 := sum_signSet_weights k
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun h _ _ ↦ by dsimp only [w]; positivity)
  have havg_ge : (3 / 4 : ℝ) * (G.card : ℝ) ≤ ∑ n ∈ G, (v - u)⁻¹ * ∫ α in u..v, F n α := by
    have hstep1 : ∑ n ∈ G, (1 - ∑ h ∈ Hnz, w h * (1 / (Real.pi * (v - u) * (R : ℝ))) -
        ∑ h ∈ Hnz, if ξ n h ∈ Rnz then w h else 0) ≤
        ∑ n ∈ G, (v - u)⁻¹ * ∫ α in u..v, F n α := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [hint_F n]
      have hinner := Finset.sum_le_sum fun h hh ↦ hterm_lower n h hh
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hinner
      linarith
    have htail : ∑ h ∈ Hnz, w h * (1 / (Real.pi * (v - u) * (R : ℝ))) ≤ 1 / 8 := by
      rw [← Finset.sum_mul]
      calc
        (∑ h ∈ Hnz, w h) * (1 / (Real.pi * (v - u) * (R : ℝ)))
            ≤ (3 / 2 : ℝ) ^ k * (1 / (Real.pi * (v - u) * (R : ℝ))) :=
              mul_le_mul_of_nonneg_right hsum_w (by positivity)
        _ ≤ 1 / 8 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              have h1 := (div_le_iff₀ (by positivity : 0 < Real.pi * (v - u))).mp hR_real
              linarith
    have hbad : ∑ n ∈ G, ∑ h ∈ Hnz, (if ξ n h ∈ Rnz then w h else 0) ≤ (1 / 8 : ℝ) * (G.card : ℝ) := by
      rw [Finset.sum_comm]
      have hRnz_card : (Rnz.card : ℝ) ≤ 2 * (R : ℝ) := by
        have h1 : Rnz.card ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ)).card - 1 := by
          have h0 : (0 : ℤ) ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
            rw [Finset.mem_Icc]; omega
          rw [Finset.card_erase_of_mem h0]
        have h2 : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
          rw [Int.card_Icc]; omega
        have h3 : Rnz.card ≤ 2 * R := by omega
        exact_mod_cast h3
      have hper_h : ∀ h ∈ Hnz, ∑ n ∈ G, (if ξ n h ∈ Rnz then w h else 0) ≤
          w h * ((2 * (R : ℝ)) * (ε * (G.card : ℝ))) := by
        intro h hh
        have hrewrite : ∑ n ∈ G, (if ξ n h ∈ Rnz then w h else 0) =
            w h * ((G.filter (fun n ↦ ξ n h ∈ Rnz)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hrewrite]
        have hcard_le : ((G.filter (fun n ↦ ξ n h ∈ Rnz)).card : ℝ) ≤
            (2 * (R : ℝ)) * (ε * (G.card : ℝ)) := by
          have hfib : ((G.filter (fun n ↦ ξ n h ∈ Rnz)).card : ℝ) =
              ∑ r ∈ Rnz, ((G.filter (fun n ↦ ξ n h = r)).card : ℝ) := by
            have hnat : ∑ r ∈ Rnz, (G.filter (fun n ↦ ξ n h = r)).card =
                (G.filter (fun n ↦ ξ n h ∈ Rnz)).card := by
              have h1 := Finset.sum_fiberwise_of_maps_to
                (s := G.filter (fun n ↦ ξ n h ∈ Rnz)) (t := Rnz) (g := fun n ↦ ξ n h)
                (fun n hn ↦ (Finset.mem_filter.mp hn).2) (fun _ ↦ (1 : ℕ))
              simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
              rw [← h1]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              congr 1
              ext n
              simp only [Finset.mem_filter]
              exact ⟨fun ⟨hnG, hnr⟩ ↦ ⟨⟨hnG, hnr ▸ hr⟩, hnr⟩, fun ⟨⟨hnG, _⟩, hnr⟩ ↦ ⟨hnG, hnr⟩⟩
            exact_mod_cast hnat.symm
          rw [hfib]
          calc
            ∑ r ∈ Rnz, ((G.filter (fun n ↦ ξ n h = r)).card : ℝ)
                ≤ ∑ _r ∈ Rnz, ε * (G.card : ℝ) := by
                  refine Finset.sum_le_sum fun r hr ↦ ?_
                  have hmem : (h, r) ∈ Hnz ×ˢ Rnz := Finset.mem_product.mpr ⟨hh, hr⟩
                  have htle : Tfun (h, r) ≤ t :=
                    le_trans (Finset.le_sup (f := Tfun) hmem) (le_max_right T_G _)
                  exact hTfun (h, r) hmem t htle
            _ = (Rnz.card : ℝ) * (ε * (G.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (R : ℝ)) * (ε * (G.card : ℝ)) :=
                  mul_le_mul_of_nonneg_right hRnz_card (by positivity)
        exact mul_le_mul_of_nonneg_left hcard_le (by dsimp only [w]; positivity)
      calc
        ∑ h ∈ Hnz, ∑ n ∈ G, (if ξ n h ∈ Rnz then w h else 0)
            ≤ ∑ h ∈ Hnz, w h * ((2 * (R : ℝ)) * (ε * (G.card : ℝ))) := Finset.sum_le_sum hper_h
        _ = (∑ h ∈ Hnz, w h) * ((2 * (R : ℝ)) * (ε * (G.card : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 / 2 : ℝ) ^ k * ((2 * (R : ℝ)) * (ε * (G.card : ℝ))) :=
              mul_le_mul_of_nonneg_right hsum_w (by positivity)
        _ = (1 / 8 : ℝ) * (G.card : ℝ) := by
              dsimp only [ε]
              have h32 : (3 / 2 : ℝ) ^ k ≠ 0 := by positivity
              have hR_ne : (R : ℝ) ≠ 0 := by positivity
              field_simp [h32, hR_ne]
              ring
    have hstep2 : (3 / 4 : ℝ) * (G.card : ℝ) ≤
        ∑ n ∈ G, (1 - ∑ h ∈ Hnz, w h * (1 / (Real.pi * (v - u) * (R : ℝ))) -
          ∑ h ∈ Hnz, if ξ n h ∈ Rnz then w h else 0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      nlinarith only [htail, hbad, hG_real_pos]
    exact hstep2.trans hstep1
  -- Pick some n ∈ G with (v - u)⁻¹ * ∫ F n > 1/2
  have hex_n : ∃ n ∈ G, (1 / 2 : ℝ) < (v - u)⁻¹ * ∫ α in u..v, F n α := by
    by_contra hall
    push Not at hall
    have hle : ∑ n ∈ G, (v - u)⁻¹ * ∫ α in u..v, F n α ≤ (1 / 2 : ℝ) * (G.card : ℝ) := by
      calc
        ∑ n ∈ G, (v - u)⁻¹ * ∫ α in u..v, F n α ≤ ∑ _n ∈ G, (1 / 2 : ℝ) := Finset.sum_le_sum hall
        _ = (1 / 2 : ℝ) * (G.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  obtain ⟨n, _, hn_int⟩ := hex_n
  -- Pick some α₀ ∈ Ioo u v with F n α₀ > 1/2
  have hF_cont : Continuous (F n) := by
    refine continuous_finsetProd _ fun i _ ↦ ?_
    exact continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)))
  have hex_α : ∃ α₀ ∈ Ioo u v, (1 / 2 : ℝ) < F n α₀ := by
    by_contra hall
    push Not at hall
    have hle_Icc : ∀ α ∈ Icc u v, F n α ≤ 1 / 2 := by
      intro α hα
      have hcl : α ∈ closure (Ioo u v) := by rw [closure_Ioo huv.ne]; exact hα
      have hclosed : IsClosed {x : ℝ | F n x ≤ 1 / 2} := isClosed_le hF_cont continuous_const
      have hsub : Ioo u v ⊆ {x : ℝ | F n x ≤ 1 / 2} := fun x hx ↦ hall x hx
      exact (hclosed.closure_subset_iff.mpr hsub) hcl
    have hint_le : ∫ α in u..v, F n α ≤ (1 / 2 : ℝ) * (v - u) := by
      calc
        ∫ α in u..v, F n α ≤ ∫ _α in u..v, (1 / 2 : ℝ) :=
          intervalIntegral.integral_mono_on huv.le (hF_cont.intervalIntegrable u v)
            intervalIntegrable_const hle_Icc
        _ = (1 / 2 : ℝ) * (v - u) := by simp [mul_comm]
    have hdiv_le : (v - u)⁻¹ * ∫ α in u..v, F n α ≤ 1 / 2 := by
      calc
        (v - u)⁻¹ * ∫ α in u..v, F n α ≤ (v - u)⁻¹ * ((1 / 2 : ℝ) * (v - u)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvu_pos.le)
        _ = 1 / 2 := by field_simp [hvu_pos.ne']
    linarith
  obtain ⟨α₀, hα₀_mem, hF_gt⟩ := hex_α
  -- Apply sum_testFunc_gt_of_prod_gt_half to get strict inequality > k / 64 at α₀
  have hsum_gt : (k : ℝ) / 64 <
      ∑ m ∈ Finset.Ioc n (n + k), testFunc (α₀ * (m.nth Nat.Prime : ℝ)) := by
    have hfin := sum_testFunc_gt_of_prod_gt_half hk
      (fun i : Fin k ↦ α₀ * ((n + 1 + i.1).nth Nat.Prime : ℝ))
      (by simpa [F, mul_assoc] using hF_gt)
    have hbij : ∑ i : Fin k, testFunc (α₀ * ((n + 1 + i.1).nth Nat.Prime : ℝ)) =
        ∑ m ∈ Finset.Ioc n (n + k), testFunc (α₀ * (m.nth Nat.Prime : ℝ)) := by
      refine Finset.sum_bij (fun i _ ↦ n + 1 + i.1) ?_ ?_ ?_ ?_
      · intro i _; rw [Finset.mem_Ioc]; omega
      · intro i₁ _ i₂ _ hEq; exact Fin.ext (by omega)
      · intro m hm
        rw [Finset.mem_Ioc] at hm
        exact ⟨⟨m - (n + 1), by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _; rfl
    rwa [← hbij]
  -- By continuity of α ↦ ∑ m ∈ Ioc n (n+k), testFunc (α * p_m), shrink to a closed subinterval [a, b] ⊂ (u, v)
  let Φ : ℝ → ℝ := fun α ↦ ∑ m ∈ Finset.Ioc n (n + k), testFunc (α * (m.nth Nat.Prime : ℝ))
  have hΦ_cont : Continuous Φ := by
    refine continuous_finsetSum _ fun m _ ↦ ?_
    dsimp only [testFunc]
    exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.mul continuous_const)))).sub
      (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.mul continuous_const))))
  have hopen : IsOpen {α : ℝ | (k : ℝ) / 64 < Φ α} :=
    isOpen_lt continuous_const hΦ_cont
  have hnhds : {α : ℝ | (k : ℝ) / 64 < Φ α} ∩ Ioo u v ∈ nhds α₀ :=
    (hopen.inter isOpen_Ioo).mem_nhds ⟨hsum_gt, hα₀_mem⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨n, α₀ - δ / 2, α₀ + δ / 2, ?_, by linarith, ?_, ?_⟩
  · have hmem : α₀ - δ / 2 ∈ Metric.ball α₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq]; rw [show α₀ - δ / 2 - α₀ = -(δ / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]; linarith
    exact (hball hmem).2.1
  · have hmem : α₀ + δ / 2 ∈ Metric.ball α₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq]; rw [show α₀ + δ / 2 - α₀ = δ / 2 by ring,
        abs_of_pos (by linarith)]; linarith
    exact (hball hmem).2.2
  · intro α hα
    have hmem : α ∈ Metric.ball α₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
    exact (hball hmem).1.le

/--
He also claimed in [Er64b] to have proved that there exists an irrational $\alpha$ for which
$\{\alpha p_n\}$ is not well-distributed. He later retracted this claim in [Er85e], saying "The
theorem is no doubt correct and perhaps will not be difficult to prove but I never was able to
reconstruct my 'proof' which perhaps never existed."

The existence of such an $\alpha$ was established by Champagne, Le, Liu, and Wooley [CLLW24].
-/
theorem erdos_997.variants.irrational :
    ∃ α : ℝ, Irrational α ∧
      ¬ IsWellDistributed (fun n ↦ Int.fract (α * (n.nth Nat.Prime))) := by
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
  -- Build nested closed intervals avoiding q j at step j + 1 and forcing large testFunc sum for k = j + 64
  have hstep : ∀ (j : ℕ) (p : {p : ℝ × ℝ // p.1 < p.2}),
      ∃ p' : {p : ℝ × ℝ // p.1 < p.2},
        p.1.1 < p'.1.1 ∧ p'.1.2 < p.1.2 ∧ (q j : ℝ) ∉ Icc p'.1.1 p'.1.2 ∧
        ∃ n : ℕ, ∀ α ∈ Icc p'.1.1 p'.1.2, ((j + 64 : ℕ) : ℝ) / 64 ≤
          ∑ m ∈ Finset.Ioc n (n + (j + 64)), testFunc (α * (m.nth Nat.Prime : ℝ)) := by
    intro j ⟨⟨u, v⟩, huv⟩
    dsimp only at huv ⊢
    set mid := (u + v) / 2
    have hmid1 : u < mid := by dsimp only [mid]; linarith
    have hmid2 : mid < v := by dsimp only [mid]; linarith
    by_cases hq_le : (q j : ℝ) ≤ mid
    · obtain ⟨n, a, b, hua, hab, hbv, hbound⟩ :=
        exists_prime_block_large_testFunc mid v hmid2 (j + 64) (by omega)
      refine ⟨⟨(a, b), hab⟩, by dsimp; linarith, hbv, ?_, n, hbound⟩
      intro hmem
      linarith [hmem.1]
    · obtain ⟨n, a, b, hua, hab, hbv, hbound⟩ :=
        exists_prime_block_large_testFunc u mid hmid1 (j + 64) (by omega)
      refine ⟨⟨(a, b), hab⟩, hua, by dsimp; linarith, ?_, n, hbound⟩
      intro hmem
      linarith [hmem.2]
  choose nextInterval hnext_lo hnext_hi hnext_avoid hnext_block using hstep
  let seq : ℕ → {p : ℝ × ℝ // p.1 < p.2} := fun j ↦
    Nat.rec ⟨(0, 1), zero_lt_one⟩ (fun i prev ↦ nextInterval i prev) j
  let t : ℕ → Set ℝ := fun j ↦ Icc (seq j).1.1 (seq j).1.2
  have ht_anti : ∀ j : ℕ, t (j + 1) ⊆ t j := by
    intro j α hα
    have hlo := hnext_lo j (seq j)
    have hhi := hnext_hi j (seq j)
    exact ⟨le_trans hlo.le hα.1, le_trans hα.2 hhi.le⟩
  have ht_nonempty : ∀ j : ℕ, (t j).Nonempty := fun j ↦
    ⟨(seq j).1.1, le_rfl, (seq j).2.le⟩
  have ht_compact0 : IsCompact (t 0) := isCompact_Icc
  have ht_closed : ∀ j : ℕ, IsClosed (t j) := fun _ ↦ isClosed_Icc
  obtain ⟨α, hα_inter⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t ht_anti ht_nonempty
      ht_compact0 ht_closed
  have hα_mem : ∀ j : ℕ, α ∈ t j := Set.mem_iInter.mp hα_inter
  refine ⟨α, ?_, ?_⟩
  · -- Prove Irrational α
    rintro ⟨r, hr⟩
    obtain ⟨j, hj⟩ := hq_surj r
    have hmem : α ∈ t (j + 1) := hα_mem (j + 1)
    have havoid : (q j : ℝ) ∉ t (j + 1) := hnext_avoid j (seq j)
    rw [hj, hr] at havoid
    exact havoid hmem
  · -- Prove ¬ IsWellDistributed
    apply not_isWellDistributed_of_large_testFunc_sum
    · intro m
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · intro K
      obtain ⟨n, hbound⟩ := hnext_block K (seq K)
      refine ⟨K + 64, by omega, n, ?_⟩
      have hαK : α ∈ t (K + 1) := hα_mem (K + 1)
      have h1 := hbound α hαK
      have h2 : ∑ m ∈ Finset.Ioc n (n + (K + 64)), testFunc (Int.fract (α * (m.nth Nat.Prime : ℝ))) =
          ∑ m ∈ Finset.Ioc n (n + (K + 64)), testFunc (α * (m.nth Nat.Prime : ℝ)) :=
        Finset.sum_congr rfl fun m _ ↦ testFunc_fract _
      rw [h2]
      exact h1

end Erdos997
