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
public import FormalConjecturesProofs.Erdos817FC

@[expose] public section

/-!
# Erdős Problem 188: Unit-Distance-Free / Unit-Step Arithmetic Progression Partitions

We prove the two benchmark bounds for Erdős Problem 188:
1. Lower bound (`∀ k ∈ s, 5 ≤ k`): every subset `blue ⊆ ℂ` whose complement has no pair of points
   at Euclidean distance `1` contains a 4-term unit-step arithmetic progression.
2. Upper bound (`∃ k ∈ s, k ≤ 10000000`): an explicit unit-distance-free red set in `ℂ`
   intersecting every unit-step arithmetic progression of length `6000000`.
-/

namespace Erdos188

def s := { k : ℕ | ∃ blue : Set ℂ,
  (Set.univ \ blue).Pairwise (fun c₁ c₂ => dist c₁ c₂ ≠ 1) ∧
    ¬ (∃ᵉ (bs ⊆ blue) (z) (d), ‖d‖ = 1 ∧ bs.IsAPOfLengthWith k z d) }

/-! ### Part 1: Lower bound `∀ k ∈ s, 5 ≤ k` -/

private lemma norm_sq_eq_one_iff (z : ℂ) : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  ring_nf

private lemma six_vertex_contradiction {a0 a1 a2 b0 b1 b2 : Prop}
    (ha01 : a0 ∨ a1) (ha12 : a1 ∨ a2) (ha20 : a2 ∨ a0)
    (hb01 : b0 ∨ b1) (hb12 : b1 ∨ b2) (hb20 : b2 ∨ b0)
    (hp0 : ¬ (a0 ∧ b0)) (hp1 : ¬ (a1 ∧ b1)) (hp2 : ¬ (a2 ∧ b2)) : False := by
  tauto

private lemma exists_blue_four_ap {blue : Set ℂ}
    (hred : (Set.univ \ blue).Pairwise (fun c₁ c₂ => dist c₁ c₂ ≠ 1)) :
    ∃ z d : ℂ, ‖d‖ = 1 ∧ ∀ n < 4, z + n • d ∈ blue := by
  have hred' : ∀ x ∈ (Set.univ \ blue), ∀ y ∈ (Set.univ \ blue), dist x y ≠ 1 := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp
    · exact hred hx hy hxy
  by_contra hno
  push Not at hno
  have hno4 : ∀ z d : ℂ, ‖d‖ = 1 →
      ¬ (z ∈ blue ∧ z + d ∈ blue ∧ z + (2 : ℕ) • d ∈ blue ∧ z + (3 : ℕ) • d ∈ blue) := by
    intro z d hd ⟨h0, h1, h2, h3⟩
    obtain ⟨n, hn, hnb⟩ := hno z d hd
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact hnb (by simpa using h0)
    · exact hnb (by simpa using h1)
    · exact hnb h2
    · exact hnb h3
  have hne : (Set.univ \ blue).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ z : ℂ, z ∈ blue := by
      intro z
      by_contra hz
      have : z ∈ (Set.univ \ blue) := ⟨Set.mem_univ z, hz⟩
      rw [hempty] at this
      exact this
    exact hno4 0 1 (by simp) ⟨hall _, hall _, hall _, hall _⟩
  obtain ⟨O, hO⟩ := hne
  have hunit_blue : ∀ v : ℂ, ‖v‖ = 1 → O + v ∈ blue := by
    intro v hv
    by_contra hvb
    have hdist : dist O (O + v) = 1 := by
      rw [dist_eq_norm]
      simpa using hv
    exact hred' O hO (O + v) ⟨Set.mem_univ _, hvb⟩ hdist
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  let ζ : ℂ := ⟨5 / 6, Real.sqrt 11 / 6⟩
  let P : ℂ := ⟨Real.sqrt 3, 0⟩
  let step₀ : ℂ := ⟨-Real.sqrt 3 / 2, 1 / 2⟩
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hω_norm : ‖ω‖ = 1 := by
    rw [norm_sq_eq_one_iff]
    simp only [ω]
    nlinarith
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_sq_eq_one_iff]
    simp only [ζ]
    nlinarith
  have hstep₀_norm : ‖step₀‖ = 1 := by
    rw [norm_sq_eq_one_iff]
    simp only [step₀]
    nlinarith
  have hω3 : ω * ω * ω = 1 := by
    apply Complex.ext
    · simp only [ω, Complex.mul_re, Complex.mul_im, Complex.one_re]
      ring_nf
      rw [h3sq]
      ring
    · simp only [ω, Complex.mul_re, Complex.mul_im, Complex.one_im]
      ring_nf
      have h3cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
        calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [h3sq]
      rw [h3cube]
      ring
  have hP1 : ‖P + step₀‖ = 1 := by
    rw [norm_sq_eq_one_iff]
    simp only [P, step₀, Complex.add_re, Complex.add_im]
    nlinarith
  have hP2 : ‖P + (2 : ℕ) • step₀‖ = 1 := by
    rw [norm_sq_eq_one_iff]
    simp only [P, step₀, nsmul_eq_mul, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im]
    ring
  have hP3 : P + (3 : ℕ) • step₀ = ω * P := by
    apply Complex.ext
    · simp only [P, step₀, ω, nsmul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.natCast_re, Complex.natCast_im]
      ring
    · simp only [P, step₀, ω, nsmul_eq_mul, Complex.add_im, Complex.mul_im,
        Complex.natCast_re, Complex.natCast_im]
      have h3m : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
  have hchord : ∀ u : ℂ, ‖u‖ = 1 →
      O + u * P ∈ Set.univ \ blue ∨ O + (u * ω) * P ∈ Set.univ \ blue := by
    intro u hu
    by_contra hboth
    push Not at hboth
    have ha : O + u * P ∈ blue := by
      by_contra hna; exact hboth.1 ⟨Set.mem_univ _, hna⟩
    have hb : O + (u * ω) * P ∈ blue := by
      by_contra hnb; exact hboth.2 ⟨Set.mem_univ _, hnb⟩
    have hd : ‖u * step₀‖ = 1 := by
      rw [norm_mul, hu, hstep₀_norm, mul_one]
    have h1 : O + u * P + u * step₀ ∈ blue := by
      have heq : O + u * P + u * step₀ = O + u * (P + step₀) := by ring
      rw [heq]
      exact hunit_blue _ (by rw [norm_mul, hu, hP1, mul_one])
    have h2 : O + u * P + (2 : ℕ) • (u * step₀) ∈ blue := by
      have heq : O + u * P + (2 : ℕ) • (u * step₀) = O + u * (P + (2 : ℕ) • step₀) := by
        simp [nsmul_eq_mul]; ring
      rw [heq]
      exact hunit_blue _ (by rw [norm_mul, hu, hP2, mul_one])
    have h3 : O + u * P + (3 : ℕ) • (u * step₀) ∈ blue := by
      have heq : O + u * P + (3 : ℕ) • (u * step₀) = O + u * (P + (3 : ℕ) • step₀) := by
        simp [nsmul_eq_mul]; ring
      rw [heq, hP3, ← mul_assoc]
      exact hb
    exact hno4 (O + u * P) (u * step₀) hd ⟨ha, h1, h2, h3⟩
  have h1ζP : ‖(1 - ζ) * P‖ = 1 := by
    rw [norm_sq_eq_one_iff]
    simp only [ζ, P, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im]
    ring_nf
    rw [h3sq, h11sq]
    ring
  have hpair : ∀ u : ℂ, ‖u‖ = 1 →
      ¬ (O + u * P ∈ Set.univ \ blue ∧ O + (u * ζ) * P ∈ Set.univ \ blue) := by
    intro u hu ⟨h1, h2⟩
    have hdist : dist (O + u * P) (O + (u * ζ) * P) = 1 := by
      rw [dist_eq_norm]
      have heq : (O + u * P) - (O + (u * ζ) * P) = u * ((1 - ζ) * P) := by ring
      rw [heq, norm_mul, hu, h1ζP, mul_one]
    exact hred' _ h1 _ h2 hdist
  have hu0 : ‖(1 : ℂ)‖ = 1 := by simp
  have hu1 : ‖ω‖ = 1 := hω_norm
  have hu2 : ‖ω * ω‖ = 1 := by rw [norm_mul, hω_norm, mul_one]
  have hv0 : ‖ζ‖ = 1 := hζ_norm
  have hv1 : ‖ζ * ω‖ = 1 := by rw [norm_mul, hζ_norm, hω_norm, mul_one]
  have hv2 : ‖ζ * (ω * ω)‖ = 1 := by rw [norm_mul, hζ_norm, hu2, mul_one]
  have ha01 := hchord 1 hu0
  have ha12 := hchord ω hu1
  have ha20 := hchord (ω * ω) hu2
  simp only [one_mul] at ha01
  rw [hω3, one_mul] at ha20
  have hb01 := hchord ζ hv0
  have hb12 := hchord (ζ * ω) hv1
  have hb20 := hchord (ζ * (ω * ω)) hv2
  have hζω2 : ζ * ω * ω = ζ * (ω * ω) := mul_assoc _ _ _
  have hζω3 : ζ * (ω * ω) * ω = ζ := by rw [mul_assoc, hω3, mul_one]
  rw [hζω2] at hb12
  rw [hζω3] at hb20
  have hp0 := hpair 1 hu0
  have hp1 := hpair ω hu1
  have hp2 := hpair (ω * ω) hu2
  simp only [one_mul] at hp0
  have hcomm1 : ω * ζ = ζ * ω := mul_comm _ _
  have hcomm2 : ω * ω * ζ = ζ * (ω * ω) := mul_comm _ _
  rw [hcomm1] at hp1
  rw [hcomm2] at hp2
  exact six_vertex_contradiction ha01 ha12 ha20 hb01 hb12 hb20 hp0 hp1 hp2

private lemma lower_bound : ∀ k, k ∈ s → 5 ≤ k := by
  intro k ⟨blue, hred, hno⟩
  by_contra hk
  push Not at hk
  obtain ⟨z, d, hd, hblue⟩ := exists_blue_four_ap hred
  let bs : Set ℂ := {z + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))}
  have hbs_sub : bs ⊆ blue := by
    rintro _ ⟨n, hn, rfl⟩
    have hnk : n < k := by exact_mod_cast hn
    exact hblue n (by omega)
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hd; norm_num at hd
  have hinj : Function.Injective (fun n : ℕ => z + n • d) := by
    intro m n hmn
    have h1 : (m : ℂ) * d = (n : ℂ) * d := by
      simpa [nsmul_eq_mul] using add_left_cancel hmn
    have h2 : (m : ℂ) = (n : ℂ) := mul_right_cancel₀ hd_ne h1
    exact Nat.cast_injective h2
  have hbs_eq : bs = ((Finset.range k).image (fun n : ℕ => z + n • d) : Set ℂ) := by
    ext x
    simp only [bs, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range,
      Set.mem_ofPred_eq, Nat.cast_lt]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
  have hcard : ENat.card bs = (k : ℕ∞) := by
    rw [hbs_eq, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
  exact hno ⟨bs, hbs_sub, z, d, hd, hcard, rfl⟩

/-! ### Part 2: Upper bound `∃ k ∈ s, k ≤ 10000000` -/

/-! #### Step 1: 1D crossing helpers and the single-angle staggered tile set `R₀` -/

private lemma exists_hit_ge (f₀ δ target : ℝ) (N : ℕ)
    (hδ : 0 < δ) (h0 : f₀ ≤ target) (hN : target ≤ f₀ + N * δ) :
    ∃ t : ℕ, t ≤ N ∧ target ≤ f₀ + t * δ ∧ f₀ + t * δ < target + δ := by
  classical
  have hex : ∃ t : ℕ, target ≤ f₀ + t * δ := ⟨N, hN⟩
  let t := Nat.find hex
  have ht : target ≤ f₀ + t * δ := Nat.find_spec hex
  have htN : t ≤ N := Nat.find_min' hex hN
  refine ⟨t, htN, ht, ?_⟩
  cases ht0 : t with
  | zero =>
    simp only [ht0, Nat.cast_zero, zero_mul, add_zero] at ht ⊢
    linarith
  | succ m =>
    have hm : ¬ (target ≤ f₀ + m * δ) := Nat.find_min hex (by omega)
    push Not at hm
    rw [Nat.cast_succ]
    linarith

private lemma exists_near_target (f₀ δ target : ℝ) (N : ℕ)
    (hbr : (f₀ ≤ target ∧ target ≤ f₀ + N * δ) ∨ (f₀ + N * δ ≤ target ∧ target ≤ f₀)) :
    ∃ t : ℕ, t ≤ N ∧ |f₀ + t * δ - target| ≤ |δ| := by
  rcases hbr with ⟨h0, hN⟩ | ⟨hN, h0⟩
  · by_cases hδ : 0 < δ
    · obtain ⟨t, htN, h1, h2⟩ := exists_hit_ge f₀ δ target N hδ h0 hN
      refine ⟨t, htN, ?_⟩
      rw [abs_of_pos hδ, abs_le]
      constructor <;> linarith
    · have hδ0 : δ ≤ 0 := le_of_not_gt hδ
      have hN0 : (N : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) hδ0
      refine ⟨0, Nat.zero_le N, ?_⟩
      have heq : f₀ = target := by linarith
      simp [heq]
  · by_cases hδ : δ < 0
    · have hδ' : 0 < -δ := neg_pos.mpr hδ
      obtain ⟨t, htN, h1, h2⟩ :=
        exists_hit_ge (-f₀) (-δ) (-target) N hδ' (by linarith) (by linarith)
      refine ⟨t, htN, ?_⟩
      rw [abs_of_neg hδ, abs_le]
      constructor <;> linarith
    · have hδ0 : 0 ≤ δ := le_of_not_gt hδ
      have hN0 : 0 ≤ (N : ℝ) * δ := mul_nonneg (Nat.cast_nonneg N) hδ0
      refine ⟨0, Nat.zero_le N, ?_⟩
      have heq : f₀ = target := by linarith
      simp [heq]

private lemma exists_crossing_mod (f₀ δ P offset : ℝ) (T_m N : ℕ)
    (hP : 0 < P) (hδN : P ≤ (N : ℝ) * |δ|) :
    ∃ t : ℕ, T_m ≤ t ∧ t ≤ T_m + N ∧ ∃ m : ℤ,
      |(f₀ + t * δ) - (P * m + offset)| ≤ |δ| := by
  let a : ℝ := f₀ + T_m * δ
  by_cases hδ : 0 < δ
  · rw [abs_of_pos hδ] at hδN
    let m : ℤ := ⌈(a - offset) / P⌉
    have hm1 : (a - offset) / P ≤ (m : ℝ) := Int.le_ceil _
    have hm2 : (m : ℝ) < (a - offset) / P + 1 := Int.ceil_lt_add_one _
    have h0 : a ≤ P * m + offset := by
      have := (div_le_iff₀ hP).mp hm1
      linarith
    have hN : P * m + offset ≤ a + N * δ := by
      have := (lt_div_iff₀ hP).mp (show (m : ℝ) - 1 < (a - offset) / P by linarith)
      linarith
    obtain ⟨dt, hdt, hnear⟩ := exists_near_target a δ (P * m + offset) N (Or.inl ⟨h0, hN⟩)
    refine ⟨T_m + dt, by omega, by omega, m, ?_⟩
    push_cast
    dsimp only [a] at hnear
    have heq : f₀ + ((T_m : ℝ) + (dt : ℝ)) * δ - (P * (m : ℝ) + offset) =
        f₀ + (T_m : ℝ) * δ + (dt : ℝ) * δ - (P * (m : ℝ) + offset) := by ring
    rw [heq]
    exact hnear
  · have hδ_neg : δ < 0 := by
      by_contra h0
      have : δ = 0 := le_antisymm (le_of_not_gt hδ) (le_of_not_gt h0)
      rw [this, abs_zero, mul_zero] at hδN
      linarith
    rw [abs_of_neg hδ_neg] at hδN
    let m : ℤ := ⌊(a - offset) / P⌋
    have hm1 : (m : ℝ) ≤ (a - offset) / P := Int.floor_le _
    have hm2 : (a - offset) / P < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h0 : P * m + offset ≤ a := by
      have := (le_div_iff₀ hP).mp hm1
      linarith
    have hN : a + N * δ ≤ P * m + offset := by
      have := (div_lt_iff₀ hP).mp hm2
      linarith
    obtain ⟨dt, hdt, hnear⟩ := exists_near_target a δ (P * m + offset) N (Or.inr ⟨hN, h0⟩)
    refine ⟨T_m + dt, by omega, by omega, m, ?_⟩
    push_cast
    dsimp only [a] at hnear
    have heq : f₀ + ((T_m : ℝ) + (dt : ℝ)) * δ - (P * (m : ℝ) + offset) =
        f₀ + (T_m : ℝ) * δ + (dt : ℝ) * δ - (P * (m : ℝ) + offset) := by ring
    rw [heq]
    exact hnear

private lemma exists_crossing_triple (f₀ δ P : ℝ) (T_m N N' : ℕ)
    (hNT : N' ≤ T_m) (hP : 0 < P) (hδP : |δ| < P)
    (hδN : P ≤ (N : ℝ) * |δ|) (hδN' : P + |δ| ≤ (N' : ℝ) * |δ|) :
    ∃ (t₁ t_minus t_plus : ℕ) (m m_minus m_plus : ℤ),
      T_m ≤ t₁ ∧ t₁ ≤ T_m + N ∧
      t_minus ≤ t₁ ∧ t₁ - t_minus ≤ N' ∧
      t₁ ≤ t_plus ∧ t_plus - t₁ ≤ N' ∧
      |f₀ + t₁ * δ - P * m| ≤ |δ| ∧
      |f₀ + t_minus * δ - P * m_minus| ≤ |δ| ∧
      |f₀ + t_plus * δ - P * m_plus| ≤ |δ| ∧
      ¬ Even (m + m_minus) ∧ ¬ Even (m + m_plus) := by
  obtain ⟨t₁, ht1_lo, ht1_hi, m, hm⟩ := exists_crossing_mod f₀ δ P 0 T_m N hP hδN
  rw [add_zero] at hm
  let a₁ : ℝ := f₀ + t₁ * δ
  have ha₁ : |a₁ - P * m| ≤ |δ| := hm
  by_cases hδ : 0 < δ
  · rw [abs_of_pos hδ] at ha₁ hδP hδN'
    have hlo : a₁ - P * m ≥ -δ := (abs_le.mp ha₁).1
    have hhi : a₁ - P * m ≤ δ := (abs_le.mp ha₁).2
    -- Forward crossing at `P * (m + 1)`
    have hp0 : a₁ ≤ P * ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hpN : P * ((m + 1 : ℤ) : ℝ) ≤ a₁ + N' * δ := by push_cast; linarith
    obtain ⟨dtp, hdtp, hnearp⟩ :=
      exists_near_target a₁ δ (P * ((m + 1 : ℤ) : ℝ)) N' (Or.inl ⟨hp0, hpN⟩)
    -- Backward crossing at `P * (m - 1)`
    have hm0 : P * ((m - 1 : ℤ) : ℝ) ≤ a₁ := by push_cast; linarith
    have hmN : a₁ + N' * (-δ) ≤ P * ((m - 1 : ℤ) : ℝ) := by push_cast; linarith
    obtain ⟨dtm, hdtm, hnearm⟩ :=
      exists_near_target a₁ (-δ) (P * ((m - 1 : ℤ) : ℝ)) N' (Or.inr ⟨hmN, hm0⟩)
    rw [abs_neg] at hnearm
    refine ⟨t₁, t₁ - dtm, t₁ + dtp, m, m - 1, m + 1, ht1_lo, ht1_hi,
      by omega, by omega, by omega, by omega, hm, ?_, ?_, ?_, ?_⟩
    · have hsub : ((t₁ - dtm : ℕ) : ℝ) = (t₁ : ℝ) - (dtm : ℝ) :=
        Nat.cast_sub (by omega)
      rw [hsub]
      dsimp only [a₁] at hnearm
      have heq : f₀ + ((t₁ : ℝ) - (dtm : ℝ)) * δ - P * ((m - 1 : ℤ) : ℝ) =
          f₀ + (t₁ : ℝ) * δ + (dtm : ℝ) * (-δ) - P * ((m - 1 : ℤ) : ℝ) := by ring
      rw [heq]; exact hnearm
    · push_cast
      dsimp only [a₁] at hnearp
      have heq : f₀ + ((t₁ : ℝ) + (dtp : ℝ)) * δ - P * ((m : ℝ) + 1) =
          f₀ + (t₁ : ℝ) * δ + (dtp : ℝ) * δ - P * ((m + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [heq]; exact hnearp
    · rintro ⟨r, hr⟩; omega
    · rintro ⟨r, hr⟩; omega
  · have hδ_neg : δ < 0 := by
      by_contra h0
      have : δ = 0 := le_antisymm (le_of_not_gt hδ) (le_of_not_gt h0)
      rw [this, abs_zero, mul_zero] at hδN
      linarith
    rw [abs_of_neg hδ_neg] at ha₁ hδP hδN'
    have hlo : a₁ - P * m ≥ δ := by linarith [(abs_le.mp ha₁).1]
    have hhi : a₁ - P * m ≤ -δ := (abs_le.mp ha₁).2
    -- Forward crossing at `P * (m - 1)` (since `δ < 0`)
    have hp0 : P * ((m - 1 : ℤ) : ℝ) ≤ a₁ := by push_cast; linarith
    have hpN : a₁ + N' * δ ≤ P * ((m - 1 : ℤ) : ℝ) := by push_cast; linarith
    obtain ⟨dtp, hdtp, hnearp⟩ :=
      exists_near_target a₁ δ (P * ((m - 1 : ℤ) : ℝ)) N' (Or.inr ⟨hpN, hp0⟩)
    -- Backward crossing at `P * (m + 1)` (since `-δ > 0`)
    have hm0 : a₁ ≤ P * ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hmN : P * ((m + 1 : ℤ) : ℝ) ≤ a₁ + N' * (-δ) := by push_cast; linarith
    obtain ⟨dtm, hdtm, hnearm⟩ :=
      exists_near_target a₁ (-δ) (P * ((m + 1 : ℤ) : ℝ)) N' (Or.inl ⟨hm0, hmN⟩)
    rw [abs_neg] at hnearm
    refine ⟨t₁, t₁ - dtm, t₁ + dtp, m, m + 1, m - 1, ht1_lo, ht1_hi,
      by omega, by omega, by omega, by omega, hm, ?_, ?_, ?_, ?_⟩
    · have hsub : ((t₁ - dtm : ℕ) : ℝ) = (t₁ : ℝ) - (dtm : ℝ) :=
        Nat.cast_sub (by omega)
      rw [hsub]
      dsimp only [a₁] at hnearm
      have heq : f₀ + ((t₁ : ℝ) - (dtm : ℝ)) * δ - P * ((m + 1 : ℤ) : ℝ) =
          f₀ + (t₁ : ℝ) * δ + (dtm : ℝ) * (-δ) - P * ((m + 1 : ℤ) : ℝ) := by ring
      rw [heq]; exact hnearm
    · push_cast
      dsimp only [a₁] at hnearp
      have heq : f₀ + ((t₁ : ℝ) + (dtp : ℝ)) * δ - P * ((m : ℝ) - 1) =
          f₀ + (t₁ : ℝ) * δ + (dtp : ℝ) * δ - P * ((m - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [heq]; exact hnearp
    · rintro ⟨r, hr⟩; omega
    · rintro ⟨r, hr⟩; omega

private lemma exists_in_strip_mod_pos (x₀ c u : ℝ) (hu1 : (1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 11 / 20) :
    ∃ k : ℕ, k < 12 ∧ ∃ m : ℤ,
      (11 / 2 : ℝ) * m + c ≤ x₀ + k * u ∧ x₀ + k * u < (11 / 2 : ℝ) * m + c + 7 / 10 := by
  let m : ℤ := ⌈(x₀ - c) / (11 / 2 : ℝ)⌉
  have hm1 : (x₀ - c) / (11 / 2 : ℝ) ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < (x₀ - c) / (11 / 2 : ℝ) + 1 := Int.ceil_lt_add_one _
  have h0 : x₀ - c ≤ (11 / 2 : ℝ) * m := by linarith
  have hN : (11 / 2 : ℝ) * m ≤ (x₀ - c) + (11 : ℕ) * u := by
    push_cast; linarith
  obtain ⟨k, hk11, h1, h2⟩ := exists_hit_ge (x₀ - c) u ((11 / 2 : ℝ) * m) 11 (by linarith) h0 hN
  refine ⟨k, by omega, m, by linarith, by linarith⟩

private lemma exists_in_strip_mod (x₀ c u : ℝ) (hu1 : (1 / 2 : ℝ) ≤ |u|) (hu2 : |u| ≤ 11 / 20) :
    ∃ k : ℕ, k < 12 ∧ ∃ m : ℤ,
      (11 / 2 : ℝ) * m + c ≤ x₀ + k * u ∧ x₀ + k * u < (11 / 2 : ℝ) * m + c + 7 / 10 := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu] at hu1 hu2
    exact exists_in_strip_mod_pos x₀ c u hu1 hu2
  · have hu' : u < 0 := lt_of_not_ge hu
    rw [abs_of_neg hu'] at hu1 hu2
    obtain ⟨k', hk', m, h1, h2⟩ := exists_in_strip_mod_pos (x₀ + 11 * u) c (-u) hu1 hu2
    refine ⟨11 - k', by omega, m, ?_, ?_⟩
    · have hkcast : ((11 - k' : ℕ) : ℝ) = 11 - (k' : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hkcast]; linarith
    · have hkcast : ((11 - k' : ℕ) : ℝ) = 11 - (k' : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hkcast]; linarith

private lemma exists_same_row (y₀ δ : ℝ) (hδ : |δ| ≤ 1 / 100) :
    ∃ t₀ : ℕ, t₀ ≤ 55 ∧ ∃ q : ℤ, ∀ r ≤ 55,
      (3 / 5 : ℝ) * q ≤ y₀ + ((t₀ + r : ℕ) : ℝ) * δ ∧
      y₀ + ((t₀ + r : ℕ) : ℝ) * δ < (3 / 5 : ℝ) * (q + 1) := by
  classical
  have hδ_le : δ ≤ 1 / 100 := (abs_le.mp hδ).2
  have hδ_ge : -(1 / 100 : ℝ) ≤ δ := (abs_le.mp hδ).1
  let q₀ : ℤ := ⌊y₀ / (3 / 5 : ℝ)⌋
  have hq0_le : (3 / 5 : ℝ) * q₀ ≤ y₀ := by
    have hfl : (q₀ : ℝ) ≤ y₀ / (3 / 5 : ℝ) := Int.floor_le (y₀ / (3 / 5 : ℝ))
    linarith
  have hq0_lt : y₀ < (3 / 5 : ℝ) * (q₀ + 1) := by
    have hfl : y₀ / (3 / 5 : ℝ) < (q₀ : ℝ) + 1 := Int.lt_floor_add_one (y₀ / (3 / 5 : ℝ))
    linarith
  by_cases hsign : 0 ≤ δ
  · by_cases hstay : y₀ + 55 * δ < (3 / 5 : ℝ) * (q₀ + 1)
    · refine ⟨0, Nat.zero_le 55, q₀, fun r hr => ?_⟩
      have hr' : (r : ℝ) ≤ 55 := by exact_mod_cast hr
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      simp only [zero_add]
      constructor <;> nlinarith
    · push Not at hstay
      have hδpos : 0 < δ := by
        by_contra h0
        have : δ = 0 := le_antisymm (le_of_not_gt h0) hsign
        subst this; linarith
      obtain ⟨t₀, ht0, h1, h2⟩ :=
        exists_hit_ge y₀ δ ((3 / 5 : ℝ) * (q₀ + 1)) 55 hδpos (le_of_lt hq0_lt) (by simpa using hstay)
      refine ⟨t₀, ht0, q₀ + 1, fun r hr => ?_⟩
      have hr' : (r : ℝ) ≤ 55 := by exact_mod_cast hr
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      push_cast
      constructor <;> nlinarith
  · have hδneg : δ < 0 := lt_of_not_ge hsign
    by_cases hstay : (3 / 5 : ℝ) * q₀ ≤ y₀ + 55 * δ
    · refine ⟨0, Nat.zero_le 55, q₀, fun r hr => ?_⟩
      have hr' : (r : ℝ) ≤ 55 := by exact_mod_cast hr
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      simp only [zero_add]
      constructor <;> nlinarith
    · push Not at hstay
      have hex : ∃ t : ℕ, y₀ + t * δ < (3 / 5 : ℝ) * q₀ := ⟨55, by simpa using hstay⟩
      let t₀ := Nat.find hex
      have ht0_spec : y₀ + t₀ * δ < (3 / 5 : ℝ) * q₀ := Nat.find_spec hex
      have ht0_le : t₀ ≤ 55 := Nat.find_min' hex (by simpa using hstay)
      have ht0_pos : 0 < t₀ := by
        by_contra h0
        have : t₀ = 0 := by omega
        rw [this] at ht0_spec
        simp at ht0_spec
        linarith
      have hprev : (3 / 5 : ℝ) * q₀ ≤ y₀ + ((t₀ - 1 : ℕ) : ℝ) * δ := by
        have := Nat.find_min hex (show t₀ - 1 < t₀ by omega)
        push Not at this
        exact this
      have ht0_cast : ((t₀ - 1 : ℕ) : ℝ) = (t₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [ht0_cast] at hprev
      refine ⟨t₀, ht0_le, q₀ - 1, fun r hr => ?_⟩
      have hr' : (r : ℝ) ≤ 55 := by exact_mod_cast hr
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      push_cast
      constructor <;> nlinarith

/-- Base staggered rectangular tiling of `ℂ` with zero unit distances that hits every
nearly horizontal (`|d.im| ≤ 1/100`) unit-step arithmetic progression of length 111. -/
private def R₀ : Set ℂ :=
  { z : ℂ | ∃ (j : Fin 3) (m n : ℤ),
      (9 / 5 : ℝ) * n + (3 / 5 : ℝ) * (j : ℕ) ≤ z.im ∧
      z.im < (9 / 5 : ℝ) * n + (3 / 5 : ℝ) * ((j : ℕ) + 1) ∧
      (11 / 2 : ℝ) * m + (9 / 5 : ℝ) * (j : ℕ) ≤ z.re ∧
      z.re < (11 / 2 : ℝ) * m + (9 / 5 : ℝ) * (j : ℕ) + 7 / 10 }

private lemma dist_sq_eq (z₁ z₂ : ℂ) :
    dist z₁ z₂ ^ 2 = (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private lemma dist_ne_one_of_sq_ne_one {z₁ z₂ : ℂ} (h : dist z₁ z₂ ^ 2 ≠ 1) :
    dist z₁ z₂ ≠ 1 := by
  intro heq; apply h; rw [heq]; norm_num

private lemma R₀_no_unit_dist : ∀ z₁ ∈ R₀, ∀ z₂ ∈ R₀, dist z₁ z₂ ≠ 1 := by
  rintro z₁ ⟨j₁, m₁, n₁, hy1l, hy1u, hx1l, hx1u⟩ z₂ ⟨j₂, m₂, n₂, hy2l, hy2u, hx2l, hx2u⟩
  apply dist_ne_one_of_sq_ne_one
  rw [dist_sq_eq]
  by_cases hj : j₁ = j₂
  · subst hj
    by_cases hn : n₁ = n₂
    · subst hn
      by_cases hm : m₁ = m₂
      · subst hm
        have hdx2 : (z₁.re - z₂.re) ^ 2 < (7 / 10 : ℝ) ^ 2 := by nlinarith
        have hdy2 : (z₁.im - z₂.im) ^ 2 < (3 / 5 : ℝ) ^ 2 := by nlinarith
        nlinarith
      · have hmd : m₁ - m₂ ≥ 1 ∨ m₂ - m₁ ≥ 1 := by omega
        rcases hmd with h | h
        · have h' : (1 : ℝ) ≤ (m₁ : ℝ) - (m₂ : ℝ) := by exact_mod_cast h
          have : (z₁.re - z₂.re) > 1 := by linarith
          nlinarith
        · have h' : (1 : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) := by exact_mod_cast h
          have : (z₂.re - z₁.re) > 1 := by linarith
          nlinarith
    · have hnd : n₁ - n₂ ≥ 1 ∨ n₂ - n₁ ≥ 1 := by omega
      rcases hnd with h | h
      · have h' : (1 : ℝ) ≤ (n₁ : ℝ) - (n₂ : ℝ) := by exact_mod_cast h
        have : (z₁.im - z₂.im) > 1 := by linarith
        nlinarith
      · have h' : (1 : ℝ) ≤ (n₂ : ℝ) - (n₁ : ℝ) := by exact_mod_cast h
        have : (z₂.im - z₁.im) > 1 := by linarith
        nlinarith
  · have h55 : 55 * (m₁ - m₂) + 18 * (((j₁ : ℕ) : ℤ) - ((j₂ : ℕ) : ℤ)) ≥ 18 ∨
        55 * (m₁ - m₂) + 18 * (((j₁ : ℕ) : ℤ) - ((j₂ : ℕ) : ℤ)) ≤ -18 := by
      have hjne : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h => hj (Fin.ext h)
      have hj1 : (j₁ : ℕ) = 0 ∨ (j₁ : ℕ) = 1 ∨ (j₁ : ℕ) = 2 := by omega
      have hj2 : (j₂ : ℕ) = 0 ∨ (j₂ : ℕ) = 1 ∨ (j₂ : ℕ) = 2 := by omega
      rcases hj1 with h1 | h1 | h1 <;> rcases hj2 with h2 | h2 | h2 <;>
        simp only [h1, h2] at hjne ⊢ <;> omega
    rcases h55 with h | h
    · have h' : (18 : ℝ) ≤ 55 * ((m₁ : ℝ) - (m₂ : ℝ)) + 18 * (((j₁ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ)) := by
        exact_mod_cast h
      have : z₁.re - z₂.re > 1 := by linarith
      nlinarith
    · have h' : 55 * ((m₁ : ℝ) - (m₂ : ℝ)) + 18 * (((j₁ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ)) ≤ -18 := by
        exact_mod_cast h
      have : z₂.re - z₁.re > 1 := by linarith
      nlinarith

private lemma R₀_hits_near_horizontal (z₀ d : ℂ) (hd : ‖d‖ = 1) (him : |d.im| ≤ 1 / 100) :
    ∃ t : ℕ, t < 111 ∧ z₀ + t • d ∈ R₀ := by
  have hnorm : d.re ^ 2 + d.im ^ 2 = 1 := (norm_sq_eq_one_iff d).mp hd
  have him_le : d.im ≤ 1 / 100 := (abs_le.mp him).2
  have him_ge : -(1 / 100 : ℝ) ≤ d.im := (abs_le.mp him).1
  have him2 : d.im ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
  have hre_abs_ge : (9999 / 10000 : ℝ) ≤ |d.re| := by
    have h1 : (9999 / 10000 : ℝ) ^ 2 ≤ d.re ^ 2 := by nlinarith
    nlinarith [sq_abs d.re, abs_nonneg d.re]
  have hre_abs_le : |d.re| ≤ 1 := by
    nlinarith [sq_abs d.re, abs_nonneg d.re]
  obtain ⟨t₀, ht0, q, hrow⟩ := exists_same_row z₀.im d.im him
  let n : ℤ := q / 3
  let j : Fin 3 := ⟨(q % 3).toNat, by omega⟩
  have hqj : (q : ℝ) = 3 * (n : ℝ) + ((j : ℕ) : ℝ) := by
    have h3 : q = 3 * n + ((j : ℕ) : ℤ) := by dsimp [n, j]; omega
    exact_mod_cast h3
  let sgn : ℤ := if 0 ≤ d.re then -1 else 1
  let u : ℝ := 5 * d.re + (11 / 2 : ℝ) * (sgn : ℝ)
  have hu1 : (1 / 2 : ℝ) ≤ |u| := by
    dsimp [u, sgn]
    split_ifs with h
    · rw [abs_of_nonneg h] at hre_abs_ge hre_abs_le
      have : u ≤ -(1 / 2 : ℝ) := by dsimp [u, sgn]; simp [h]; linarith
      rw [abs_of_neg (by linarith)]
      linarith
    · have h' : d.re < 0 := lt_of_not_ge h
      rw [abs_of_neg h'] at hre_abs_ge hre_abs_le
      have : (1 / 2 : ℝ) ≤ u := by dsimp [u, sgn]; simp [h]; linarith
      rw [abs_of_pos (by linarith)]
      linarith
  have hu2 : |u| ≤ 11 / 20 := by
    dsimp [u, sgn]
    split_ifs with h
    · rw [abs_of_nonneg h] at hre_abs_ge hre_abs_le
      rw [abs_le]; constructor <;> push_cast <;> linarith
    · have h' : d.re < 0 := lt_of_not_ge h
      rw [abs_of_neg h'] at hre_abs_ge hre_abs_le
      rw [abs_le]; constructor <;> push_cast <;> linarith
  obtain ⟨k, hk12, m', hmx1, hmx2⟩ :=
    exists_in_strip_mod (z₀.re + t₀ * d.re) ((9 / 5 : ℝ) * (j : ℕ)) u hu1 hu2
  let t : ℕ := t₀ + 5 * k
  refine ⟨t, by omega, j, m' - (k : ℤ) * sgn, n, ?_, ?_, ?_, ?_⟩
  · have hy := (hrow (5 * k) (by omega)).1
    simp only [t, nsmul_eq_mul, Complex.add_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    rw [hqj] at hy
    linarith
  · have hy := (hrow (5 * k) (by omega)).2
    simp only [t, nsmul_eq_mul, Complex.add_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    rw [hqj] at hy
    linarith
  · simp only [t, nsmul_eq_mul, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    push_cast
    dsimp [u] at hmx1
    linarith
  · simp only [t, nsmul_eq_mul, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    push_cast
    dsimp [u] at hmx2
    linarith

/-! #### Step 2: Rotated tile sets and 110-angle covers for Cone H and Cone V -/

private def R_rot (ζ : ℂ) : Set ℂ := { z : ℂ | ζ * z ∈ R₀ }

private lemma R_rot_no_unit_dist {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∀ z₁ ∈ R_rot ζ, ∀ z₂ ∈ R_rot ζ, dist z₁ z₂ ≠ 1 := by
  intro z₁ hz₁ z₂ hz₂ hdist
  have h1 : dist (ζ * z₁) (ζ * z₂) = 1 := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, hζ, one_mul, ← dist_eq_norm]
    exact hdist
  exact R₀_no_unit_dist (ζ * z₁) hz₁ (ζ * z₂) hz₂ h1

private lemma R_rot_hits {ζ z₀ d : ℂ} (hζ : ‖ζ‖ = 1) (hd : ‖d‖ = 1)
    (him : |(ζ * d).im| ≤ 1 / 100) :
    ∃ t : ℕ, t < 111 ∧ z₀ + t • d ∈ R_rot ζ := by
  have hζd : ‖ζ * d‖ = 1 := by rw [norm_mul, hζ, hd, mul_one]
  obtain ⟨t, ht, hmem⟩ := R₀_hits_near_horizontal (ζ * z₀) (ζ * d) hζd him
  refine ⟨t, ht, ?_⟩
  show ζ * (z₀ + t • d) ∈ R₀
  have heq : ζ * (z₀ + t • d) = ζ * z₀ + t • (ζ * d) := by
    simp [nsmul_eq_mul]; ring
  rw [heq]
  exact hmem

private noncomputable def θ_H (k : Fin 110) : ℝ :=
  -(Real.pi / 3) + (2 * (k : ℝ) + 1) * (Real.pi / 330)

private noncomputable def ζ_H (k : Fin 110) : ℂ :=
  Complex.exp (((-θ_H k : ℝ) : ℂ) * Complex.I)

private noncomputable def ζ_V (k : Fin 110) : ℂ :=
  ζ_H k * Complex.I

private lemma norm_ζ_H (k : Fin 110) : ‖ζ_H k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (-θ_H k)

private lemma norm_ζ_V (k : Fin 110) : ‖ζ_V k‖ = 1 := by
  rw [ζ_V, norm_mul, norm_ζ_H, Complex.norm_I, mul_one]

private lemma exists_angle_H {d : ℂ} (hd : ‖d‖ = 1) (hre : (1 / 2 : ℝ) ≤ |d.re|) :
    ∃ k : Fin 110, |(ζ_H k * d).im| ≤ 1 / 100 := by
  suffices hpos : ∀ w : ℂ, ‖w‖ = 1 → (1 / 2 : ℝ) ≤ w.re →
      ∃ k : Fin 110, |(ζ_H k * w).im| ≤ 1 / 100 by
    by_cases h : 0 ≤ d.re
    · exact hpos d hd (by rwa [abs_of_nonneg h] at hre)
    · have h' : d.re < 0 := lt_of_not_ge h
      obtain ⟨k, hk⟩ := hpos (-d) (by simpa using hd)
        (by rw [Complex.neg_re]; rw [abs_of_neg h'] at hre; exact hre)
      refine ⟨k, ?_⟩
      rw [mul_neg, Complex.neg_im, abs_neg] at hk
      exact hk
  intro w hw hwre
  let α : ℝ := Complex.arg w
  have hα_le : α ≤ Real.pi := Complex.arg_le_pi w
  have hα_gt : -Real.pi < α := Complex.neg_pi_lt_arg w
  have habs_le_pi : |α| ≤ Real.pi := abs_le.mpr ⟨le_of_lt hα_gt, hα_le⟩
  have hcos : Real.cos |α| ≥ 1 / 2 := by
    rw [Real.cos_abs]
    have hcos_arg : Real.cos α = w.re / ‖w‖ := Complex.cos_arg (by
      intro h0; rw [h0, norm_zero] at hw; norm_num at hw)
    rw [hw, div_one] at hcos_arg
    linarith
  have habs_le : |α| ≤ Real.pi / 3 := by
    by_contra hgt
    push Not at hgt
    have hlt : Real.cos |α| < Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩)
        (Set.mem_Icc.mpr ⟨abs_nonneg α, habs_le_pi⟩) hgt
    rw [Real.cos_pi_div_three] at hlt
    linarith
  have hα1 : -(Real.pi / 3) ≤ α := (abs_le.mp habs_le).1
  have hα2 : α ≤ Real.pi / 3 := (abs_le.mp habs_le).2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let u : ℝ := (α + Real.pi / 3) / (Real.pi / 165)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  have hu110 : u ≤ 110 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hk_exists : ∃ k : Fin 110, |α - θ_H k| ≤ Real.pi / 330 := by
    by_cases hu_lt : u < 110
    · let kn : ℕ := ⌊u⌋.toNat
      have hkn_eq : (kn : ℝ) = (⌊u⌋ : ℝ) := by
        have hfl : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
        have : (kn : ℤ) = ⌊u⌋ := Int.toNat_of_nonneg hfl
        exact_mod_cast this
      have hkn_lt : kn < 110 := by
        have hfl_lt : (⌊u⌋ : ℝ) < 110 := lt_of_le_of_lt (Int.floor_le u) hu_lt
        have : (kn : ℝ) < 110 := by linarith
        exact_mod_cast this
      refine ⟨⟨kn, hkn_lt⟩, ?_⟩
      have hfl1 : (kn : ℝ) ≤ u := by rw [hkn_eq]; exact Int.floor_le u
      have hfl2 : u < (kn : ℝ) + 1 := by rw [hkn_eq]; exact Int.lt_floor_add_one u
      have hu_mul : u * (Real.pi / 165) = α + Real.pi / 3 :=
        div_mul_cancel₀ _ (by positivity)
      rw [abs_le]
      dsimp only [θ_H]
      constructor <;> nlinarith
    · refine ⟨⟨109, by omega⟩, ?_⟩
      have hu_eq : u = 110 := le_antisymm hu110 (le_of_not_gt hu_lt)
      have hu_mul : u * (Real.pi / 165) = α + Real.pi / 3 :=
        div_mul_cancel₀ _ (by positivity)
      rw [abs_le]
      dsimp only [θ_H]
      constructor <;> nlinarith
  obtain ⟨k, hk⟩ := hk_exists
  refine ⟨k, ?_⟩
  have hw_exp : w = Complex.exp ((α : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hprod : ζ_H k * w = Complex.exp (((α - θ_H k : ℝ) : ℂ) * Complex.I) := by
    rw [hw_exp, ζ_H, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod, Complex.exp_ofReal_mul_I_im]
  have hsin : |Real.sin (α - θ_H k)| ≤ |α - θ_H k| := Real.abs_sin_le_abs
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  linarith

private lemma exists_angle_V {d : ℂ} (hd : ‖d‖ = 1) (him : (1 / 2 : ℝ) ≤ |d.im|) :
    ∃ k : Fin 110, |(ζ_V k * d).im| ≤ 1 / 100 := by
  have hId : ‖Complex.I * d‖ = 1 := by rw [norm_mul, Complex.norm_I, hd, one_mul]
  have hIre : (1 / 2 : ℝ) ≤ |(Complex.I * d).re| := by
    simpa [Complex.mul_re] using him
  obtain ⟨k, hk⟩ := exists_angle_H hId hIre
  refine ⟨k, ?_⟩
  have heq : ζ_V k * d = ζ_H k * (Complex.I * d) := by rw [ζ_V, mul_assoc]
  rw [heq]
  exact hk

/-! #### Step 3: Hexagonal macro-cells, sub-slabs, and unit-distance freedom -/

private def hexCell (I J : ℤ) : Set ℂ :=
  { z : ℂ | |z.re - 270000 * (2 * (I : ℝ) + J)| ≤ 269998 ∧
            |z.im - 270000 * ((I : ℝ) + 2 * J)| ≤ 269998 ∧
            |(z.re - z.im) - 270000 * ((I : ℝ) - J)| ≤ 269998 }

private lemma hexCell_sep {I₁ J₁ I₂ J₂ : ℤ} (hne : (I₁, J₁) ≠ (I₂, J₂))
    {z₁ z₂ : ℂ} (h1 : z₁ ∈ hexCell I₁ J₁) (h2 : z₂ ∈ hexCell I₂ J₂) :
    dist z₁ z₂ ≠ 1 := by
  apply dist_ne_one_of_sq_ne_one
  rw [dist_sq_eq]
  rcases h1 with ⟨h1x, h1y, h1d⟩
  rcases h2 with ⟨h2x, h2y, h2d⟩
  rw [abs_le] at h1x h1y h1d h2x h2y h2d
  have hcases :
      2 * (I₁ - I₂) + (J₁ - J₂) ≥ 2 ∨ 2 * (I₁ - I₂) + (J₁ - J₂) ≤ -2 ∨
      (I₁ - I₂) + 2 * (J₁ - J₂) ≥ 2 ∨ (I₁ - I₂) + 2 * (J₁ - J₂) ≤ -2 ∨
      (I₁ - I₂) - (J₁ - J₂) ≥ 2 ∨ (I₁ - I₂) - (J₁ - J₂) ≤ -2 := by
    have hneq : I₁ ≠ I₂ ∨ J₁ ≠ J₂ := by
      by_contra hall
      push Not at hall
      exact hne (Prod.ext hall.1 hall.2)
    omega
  rcases hcases with h | h | h | h | h | h
  · have h' : (2 : ℝ) ≤ 2 * ((I₁ : ℝ) - I₂) + ((J₁ : ℝ) - J₂) := by exact_mod_cast h
    have : z₁.re - z₂.re ≥ 4 := by linarith
    nlinarith
  · have h' : 2 * ((I₁ : ℝ) - I₂) + ((J₁ : ℝ) - J₂) ≤ -2 := by exact_mod_cast h
    have : z₂.re - z₁.re ≥ 4 := by linarith
    nlinarith
  · have h' : (2 : ℝ) ≤ ((I₁ : ℝ) - I₂) + 2 * ((J₁ : ℝ) - J₂) := by exact_mod_cast h
    have : z₁.im - z₂.im ≥ 4 := by linarith
    nlinarith
  · have h' : ((I₁ : ℝ) - I₂) + 2 * ((J₁ : ℝ) - J₂) ≤ -2 := by exact_mod_cast h
    have : z₂.im - z₁.im ≥ 4 := by linarith
    nlinarith
  · have h' : (2 : ℝ) ≤ ((I₁ : ℝ) - I₂) - ((J₁ : ℝ) - J₂) := by exact_mod_cast h
    have h4 : (z₁.re - z₂.re) - (z₁.im - z₂.im) ≥ 4 := by linarith
    nlinarith only [h4, sq_nonneg ((z₁.re - z₂.re) + (z₁.im - z₂.im))]
  · have h' : ((I₁ : ℝ) - I₂) - ((J₁ : ℝ) - J₂) ≤ -2 := by exact_mod_cast h
    have h4 : (z₂.re - z₁.re) - (z₂.im - z₁.im) ≥ 4 := by linarith
    nlinarith only [h4, sq_nonneg ((z₁.re - z₂.re) + (z₁.im - z₂.im))]

private def mod110 (p : ℤ) : Fin 110 := ⟨(p % 110).toNat, by omega⟩

private lemma exists_mod110 (p₀ : ℤ) (k : Fin 110) :
    ∃ p : ℤ, p₀ ≤ p ∧ p ≤ p₀ + 109 ∧ mod110 p = k := by
  let r : ℤ := ((k : ℤ) - p₀) % 110
  have hk : (k : ℕ) < 110 := k.isLt
  refine ⟨p₀ + r, by omega, by omega, ?_⟩
  apply Fin.ext
  dsimp [mod110, r]
  omega

private def cellRed (I J : ℤ) : Set ℂ :=
  hexCell I J ∩
    if Even (I + J) then
      { z : ℂ | ∃ p : ℤ, 117 * (p : ℝ) ≤ z.re ∧ z.re < 117 * (p : ℝ) + 115 ∧
          z ∈ R_rot (ζ_H (mod110 p)) }
    else
      { z : ℂ | ∃ q : ℤ, 117 * (q : ℝ) ≤ z.im ∧ z.im < 117 * (q : ℝ) + 115 ∧
          z ∈ R_rot (ζ_V (mod110 q)) }

private def redSet : Set ℂ := ⋃ (I : ℤ) (J : ℤ), cellRed I J

private lemma redSet_no_unit_dist : redSet.Pairwise (fun c₁ c₂ => dist c₁ c₂ ≠ 1) := by
  intro z₁ hz₁ z₂ hz₂ _
  simp only [redSet, Set.mem_iUnion] at hz₁ hz₂
  obtain ⟨I₁, J₁, h1cell, h1in⟩ := hz₁
  obtain ⟨I₂, J₂, h2cell, h2in⟩ := hz₂
  by_cases hij : (I₁, J₁) = (I₂, J₂)
  · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
    by_cases hev : Even (I₁ + J₁)
    · simp only [hev, ↓reduceIte, Set.mem_ofPred_eq] at h1in h2in
      obtain ⟨p₁, hp1l, hp1u, hr1⟩ := h1in
      obtain ⟨p₂, hp2l, hp2u, hr2⟩ := h2in
      by_cases hp : p₁ = p₂
      · subst hp
        exact R_rot_no_unit_dist (norm_ζ_H (mod110 p₁)) z₁ hr1 z₂ hr2
      · apply dist_ne_one_of_sq_ne_one
        rw [dist_sq_eq]
        have hdiff : p₁ - p₂ ≥ 1 ∨ p₂ - p₁ ≥ 1 := by omega
        rcases hdiff with h | h
        · have h' : (1 : ℝ) ≤ (p₁ : ℝ) - p₂ := by exact_mod_cast h
          have : z₁.re - z₂.re > 2 := by linarith
          nlinarith
        · have h' : (1 : ℝ) ≤ (p₂ : ℝ) - p₁ := by exact_mod_cast h
          have : z₂.re - z₁.re > 2 := by linarith
          nlinarith
    · simp only [hev, ↓reduceIte, Set.mem_ofPred_eq] at h1in h2in
      obtain ⟨q₁, hq1l, hq1u, hr1⟩ := h1in
      obtain ⟨q₂, hq2l, hq2u, hr2⟩ := h2in
      by_cases hq : q₁ = q₂
      · subst hq
        exact R_rot_no_unit_dist (norm_ζ_V (mod110 q₁)) z₁ hr1 z₂ hr2
      · apply dist_ne_one_of_sq_ne_one
        rw [dist_sq_eq]
        have hdiff : q₁ - q₂ ≥ 1 ∨ q₂ - q₁ ≥ 1 := by omega
        rcases hdiff with h | h
        · have h' : (1 : ℝ) ≤ (q₁ : ℝ) - q₂ := by exact_mod_cast h
          have : z₁.im - z₂.im > 2 := by linarith
          nlinarith
        · have h' : (1 : ℝ) ≤ (q₂ : ℝ) - q₁ := by exact_mod_cast h
          have : z₂.im - z₁.im > 2 := by linarith
          nlinarith
  · exact hexCell_sep hij h1cell h2cell

private lemma hit_in_hexCell_H_pos {I J : ℤ} (heven : Even (I + J)) {z₀ d : ℂ}
    (hd : ‖d‖ = 1) (hre : (1 / 2 : ℝ) ≤ d.re)
    (hcell : ∀ t < 27000, z₀ + t • d ∈ hexCell I J) :
    ∃ t : ℕ, t < 27000 ∧ z₀ + t • d ∈ redSet := by
  have hnorm : d.re ^ 2 + d.im ^ 2 = 1 := (norm_sq_eq_one_iff d).mp hd
  have hre_le : d.re ≤ 1 := by nlinarith
  obtain ⟨k, hk⟩ := exists_angle_H hd (by rw [abs_of_nonneg (by linarith)]; exact hre)
  let p₀ : ℤ := ⌊z₀.re / 117⌋ + 1
  have hp0_gt : z₀.re < 117 * (p₀ : ℝ) := by
    have hfl : z₀.re / 117 < (⌊z₀.re / 117⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hp0c : (p₀ : ℝ) = (⌊z₀.re / 117⌋ : ℝ) + 1 := by dsimp [p₀]; push_cast; ring
    linarith
  have hp0_le : 117 * (p₀ : ℝ) ≤ z₀.re + 117 := by
    have hfl : (⌊z₀.re / 117⌋ : ℝ) ≤ z₀.re / 117 := Int.floor_le _
    have hp0c : (p₀ : ℝ) = (⌊z₀.re / 117⌋ : ℝ) + 1 := by dsimp [p₀]; push_cast; ring
    linarith
  obtain ⟨p, hp1, hp2, hpmod⟩ := exists_mod110 p₀ k
  have hp1r : (p₀ : ℝ) ≤ p := by exact_mod_cast hp1
  have hp2r : (p : ℝ) ≤ (p₀ : ℝ) + 109 := by exact_mod_cast hp2
  have h0 : z₀.re ≤ 117 * (p : ℝ) := by linarith
  have hN : 117 * (p : ℝ) ≤ z₀.re + (26000 : ℕ) * d.re := by push_cast; linarith
  obtain ⟨u₁, hu1, hhit1, hhit2⟩ := exists_hit_ge z₀.re d.re (117 * (p : ℝ)) 26000 (by linarith) h0 hN
  obtain ⟨r, hr, hrot⟩ := R_rot_hits (norm_ζ_H k) hd hk (z₀ := z₀ + u₁ • d)
  let t : ℕ := u₁ + r
  refine ⟨t, by omega, ?_⟩
  simp only [redSet, Set.mem_iUnion]
  refine ⟨I, J, hcell t (by omega), ?_⟩
  simp only [heven, ↓reduceIte, Set.mem_ofPred_eq]
  refine ⟨p, ?_, ?_, ?_⟩
  · have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp only [t, nsmul_eq_mul, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    rw [Nat.cast_add]
    nlinarith only [hhit1, hre, hr0]
  · have hr110 : (r : ℝ) ≤ 110 := by exact_mod_cast (show r ≤ 110 by omega)
    simp only [t, nsmul_eq_mul, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    rw [Nat.cast_add]
    nlinarith only [hhit2, hre, hre_le, hr110]
  · rw [hpmod]
    have heq : z₀ + t • d = (z₀ + u₁ • d) + r • d := by
      dsimp [t]; rw [add_nsmul, add_assoc]
    rw [heq]
    exact hrot

private lemma hit_in_hexCell_H {I J : ℤ} (heven : Even (I + J)) {z₀ d : ℂ}
    (hd : ‖d‖ = 1) (hre : (1 / 2 : ℝ) ≤ |d.re|)
    (hcell : ∀ t < 27000, z₀ + t • d ∈ hexCell I J) :
    ∃ t : ℕ, t < 27000 ∧ z₀ + t • d ∈ redSet := by
  by_cases h : 0 ≤ d.re
  · exact hit_in_hexCell_H_pos heven hd (by rwa [abs_of_nonneg h] at hre) hcell
  · have h' : d.re < 0 := lt_of_not_ge h
    rw [abs_of_neg h'] at hre
    have hcell' : ∀ t < 27000, (z₀ + (26999 : ℕ) • d) + t • (-d) ∈ hexCell I J := by
      intro t ht
      have heq : (z₀ + (26999 : ℕ) • d) + t • (-d) = z₀ + (26999 - t) • d := by
        simp only [nsmul_eq_mul, mul_neg]
        have hsub : ((26999 - t : ℕ) : ℂ) = (26999 : ℂ) - (t : ℂ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub]; ring
      rw [heq]
      exact hcell (26999 - t) (by omega)
    obtain ⟨t', ht', hmem⟩ :=
      hit_in_hexCell_H_pos heven (by simpa using hd) (by simpa using hre) hcell'
    refine ⟨26999 - t', by omega, ?_⟩
    have heq : z₀ + (26999 - t') • d = (z₀ + (26999 : ℕ) • d) + t' • (-d) := by
      simp only [nsmul_eq_mul, mul_neg]
      have hsub : ((26999 - t' : ℕ) : ℂ) = (26999 : ℂ) - (t' : ℂ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub]; ring
    rw [heq]
    exact hmem

private lemma hit_in_hexCell_V_pos {I J : ℤ} (hodd : ¬ Even (I + J)) {z₀ d : ℂ}
    (hd : ‖d‖ = 1) (him : (1 / 2 : ℝ) ≤ d.im)
    (hcell : ∀ t < 27000, z₀ + t • d ∈ hexCell I J) :
    ∃ t : ℕ, t < 27000 ∧ z₀ + t • d ∈ redSet := by
  have hnorm : d.re ^ 2 + d.im ^ 2 = 1 := (norm_sq_eq_one_iff d).mp hd
  have him_le : d.im ≤ 1 := by nlinarith
  obtain ⟨k, hk⟩ := exists_angle_V hd (by rw [abs_of_nonneg (by linarith)]; exact him)
  let q₀ : ℤ := ⌊z₀.im / 117⌋ + 1
  have hq0_gt : z₀.im < 117 * (q₀ : ℝ) := by
    have hfl : z₀.im / 117 < (⌊z₀.im / 117⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hq0c : (q₀ : ℝ) = (⌊z₀.im / 117⌋ : ℝ) + 1 := by dsimp [q₀]; push_cast; ring
    linarith
  have hq0_le : 117 * (q₀ : ℝ) ≤ z₀.im + 117 := by
    have hfl : (⌊z₀.im / 117⌋ : ℝ) ≤ z₀.im / 117 := Int.floor_le _
    have hq0c : (q₀ : ℝ) = (⌊z₀.im / 117⌋ : ℝ) + 1 := by dsimp [q₀]; push_cast; ring
    linarith
  obtain ⟨q, hq1, hq2, hqmod⟩ := exists_mod110 q₀ k
  have hq1r : (q₀ : ℝ) ≤ q := by exact_mod_cast hq1
  have hq2r : (q : ℝ) ≤ (q₀ : ℝ) + 109 := by exact_mod_cast hq2
  have h0 : z₀.im ≤ 117 * (q : ℝ) := by linarith
  have hN : 117 * (q : ℝ) ≤ z₀.im + (26000 : ℕ) * d.im := by push_cast; linarith
  obtain ⟨u₁, hu1, hhit1, hhit2⟩ := exists_hit_ge z₀.im d.im (117 * (q : ℝ)) 26000 (by linarith) h0 hN
  obtain ⟨r, hr, hrot⟩ := R_rot_hits (norm_ζ_V k) hd hk (z₀ := z₀ + u₁ • d)
  let t : ℕ := u₁ + r
  refine ⟨t, by omega, ?_⟩
  simp only [redSet, Set.mem_iUnion]
  refine ⟨I, J, hcell t (by omega), ?_⟩
  simp only [hodd, ↓reduceIte, Set.mem_ofPred_eq]
  refine ⟨q, ?_, ?_, ?_⟩
  · have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp only [t, nsmul_eq_mul, Complex.add_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    rw [Nat.cast_add]
    nlinarith only [hhit1, him, hr0]
  · have hr110 : (r : ℝ) ≤ 110 := by exact_mod_cast (show r ≤ 110 by omega)
    simp only [t, nsmul_eq_mul, Complex.add_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    rw [Nat.cast_add]
    nlinarith only [hhit2, him, him_le, hr110]
  · rw [hqmod]
    have heq : z₀ + t • d = (z₀ + u₁ • d) + r • d := by
      dsimp [t]; rw [add_nsmul, add_assoc]
    rw [heq]
    exact hrot

private lemma hit_in_hexCell_V {I J : ℤ} (hodd : ¬ Even (I + J)) {z₀ d : ℂ}
    (hd : ‖d‖ = 1) (him : (1 / 2 : ℝ) ≤ |d.im|)
    (hcell : ∀ t < 27000, z₀ + t • d ∈ hexCell I J) :
    ∃ t : ℕ, t < 27000 ∧ z₀ + t • d ∈ redSet := by
  by_cases h : 0 ≤ d.im
  · exact hit_in_hexCell_V_pos hodd hd (by rwa [abs_of_nonneg h] at him) hcell
  · have h' : d.im < 0 := lt_of_not_ge h
    rw [abs_of_neg h'] at him
    have hcell' : ∀ t < 27000, (z₀ + (26999 : ℕ) • d) + t • (-d) ∈ hexCell I J := by
      intro t ht
      have heq : (z₀ + (26999 : ℕ) • d) + t • (-d) = z₀ + (26999 - t) • d := by
        simp only [nsmul_eq_mul, mul_neg]
        have hsub : ((26999 - t : ℕ) : ℂ) = (26999 : ℂ) - (t : ℂ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub]; ring
      rw [heq]
      exact hcell (26999 - t) (by omega)
    obtain ⟨t', ht', hmem⟩ :=
      hit_in_hexCell_V_pos hodd (by simpa using hd) (by simpa using him) hcell'
    refine ⟨26999 - t', by omega, ?_⟩
    have heq : z₀ + (26999 - t') • d = (z₀ + (26999 : ℕ) • d) + t' • (-d) := by
      simp only [nsmul_eq_mul, mul_neg]
      have hsub : ((26999 - t' : ℕ) : ℂ) = (26999 : ℂ) - (t' : ℂ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub]; ring
    rw [heq]
    exact hmem

/-! #### Step 4: Every 6000000-step AP spends 27000 consecutive steps in a matching hexCell -/

private lemma cone_axis_window (x₀ y₀ dx dy : ℝ) (parity : Bool)
    (hnorm : dx ^ 2 + dy ^ 2 = 1) (hdy : |dy| < 1 / 2) :
    ∃ (I J : ℤ) (t₀ : ℕ), (Even (I + J) ↔ parity = true) ∧ t₀ + 27000 ≤ 6000000 ∧
      ∀ r < 27000,
        |(x₀ + ((t₀ + r : ℕ) : ℝ) * dx) - 270000 * (2 * (I : ℝ) + J)| ≤ 269998 ∧
        |(y₀ + ((t₀ + r : ℕ) : ℝ) * dy) - 270000 * ((I : ℝ) + 2 * J)| ≤ 269998 ∧
        |((x₀ + ((t₀ + r : ℕ) : ℝ) * dx) - (y₀ + ((t₀ + r : ℕ) : ℝ) * dy)) -
          270000 * ((I : ℝ) - J)| ≤ 269998 := by
  have hdy_lo : -(1 / 2 : ℝ) < dy := (abs_lt.mp hdy).1
  have hdy_hi : dy < 1 / 2 := (abs_lt.mp hdy).2
  have hdx_abs_gt : (43 / 50 : ℝ) < |dx| := by
    have h1 : (43 / 50 : ℝ) ^ 2 < dx ^ 2 := by nlinarith
    nlinarith [sq_abs dx, abs_nonneg dx]
  have hdx_abs_le : |dx| ≤ 1 := by
    nlinarith [sq_abs dx, abs_nonneg dx]
  have hsum_gt : (1 / 3 : ℝ) < |dx + dy| := by
    by_cases h : 0 ≤ dx
    · rw [abs_of_nonneg h] at hdx_abs_gt
      rw [abs_of_pos (by linarith)]
      linarith
    · have h' : dx < 0 := lt_of_not_ge h
      rw [abs_of_neg h'] at hdx_abs_gt
      rw [abs_of_neg (by linarith)]
      linarith
  have hsum_lt : |dx + dy| < 3 / 2 := by
    rw [abs_lt]; constructor <;> linarith [(abs_le.mp hdx_abs_le).1, (abs_le.mp hdx_abs_le).2]
  let offset : ℝ := if parity then 0 else 810000
  have hδN : (1620000 : ℝ) ≤ (5000000 : ℕ) * |dx + dy| := by push_cast; linarith
  obtain ⟨tstar, ht_lo, ht_hi, m, hm⟩ :=
    exists_crossing_mod (x₀ + y₀) (dx + dy) 1620000 offset 110000 5000000 (by norm_num) hδN
  let M : ℤ := if parity then 2 * m else 2 * m + 1
  have hM_par : Even M ↔ parity = true := by
    cases parity
    · simp only [M, Bool.false_eq_true, ↓reduceIte, iff_false]
      rintro ⟨k, hk⟩; omega
    · simp only [M, ↓reduceIte, iff_true]
      exact ⟨m, by ring⟩
  have hM_val : (810000 : ℝ) * (M : ℝ) = 1620000 * (m : ℝ) + offset := by
    cases parity <;> simp only [M, offset, ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
  let xstar : ℝ := x₀ + (tstar : ℝ) * dx
  let ystar : ℝ := y₀ + (tstar : ℝ) * dy
  let e : ℝ := xstar + ystar - 810000 * (M : ℝ)
  have he : |e| ≤ 3 / 2 := by
    have heq : e = (x₀ + y₀ + (tstar : ℝ) * (dx + dy)) - (1620000 * (m : ℝ) + offset) := by
      dsimp only [e, xstar, ystar]; rw [← hM_val]; ring
    rw [heq]
    exact le_trans hm (le_of_lt hsum_lt)
  have he_lo : -(3 / 2 : ℝ) ≤ e := (abs_le.mp he).1
  have he_hi : e ≤ 3 / 2 := (abs_le.mp he).2
  let I : ℤ := ⌊xstar / 270000 - (M : ℝ) + 1 / 2⌋
  let J : ℤ := M - I
  have hIJ : I + J = M := by dsimp [J]; ring
  let r₀ : ℝ := xstar - 270000 * ((I : ℝ) + M)
  have hr₀ : |r₀| ≤ 135000 := by
    have hfl1 : (I : ℝ) ≤ xstar / 270000 - (M : ℝ) + 1 / 2 := Int.floor_le _
    have hfl2 : xstar / 270000 - (M : ℝ) + 1 / 2 < (I : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]; dsimp only [r₀]; constructor <;> linarith
  have hr0_lo : -(135000 : ℝ) ≤ r₀ := (abs_le.mp hr₀).1
  have hr0_hi : r₀ ≤ 135000 := (abs_le.mp hr₀).2
  have hcenter_x : 270000 * (2 * (I : ℝ) + J) = 270000 * ((I : ℝ) + M) := by
    have : (J : ℝ) = (M : ℝ) - I := by dsimp [J]; push_cast; ring
    rw [this]; ring
  have hcenter_y : ystar - 270000 * ((I : ℝ) + 2 * J) = e - r₀ := by
    have : (J : ℝ) = (M : ℝ) - I := by dsimp [J]; push_cast; ring
    rw [this]; dsimp only [e, r₀]; ring
  have hcenter_d : (xstar - ystar) - 270000 * ((I : ℝ) - J) = 2 * r₀ - e := by
    have : (J : ℝ) = (M : ℝ) - I := by dsimp [J]; push_cast; ring
    rw [this]; dsimp only [e, r₀]; ring
  -- Choose the window `[t₀, t₀ + 27000)` based on `r₀` and the sign of `dx`.
  by_cases hmid : |r₀| ≤ 90000
  · refine ⟨I, J, tstar, by rw [hIJ]; exact hM_par, by omega, fun r hr => ?_⟩
    have hr' : (r : ℝ) ≤ 27000 := by exact_mod_cast (le_of_lt hr)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h1 : (x₀ + ((tstar + r : ℕ) : ℝ) * dx) - 270000 * (2 * (I : ℝ) + J) = r₀ + r * dx := by
      rw [hcenter_x]; dsimp only [r₀, xstar]; push_cast; ring
    have h2 : (y₀ + ((tstar + r : ℕ) : ℝ) * dy) - 270000 * ((I : ℝ) + 2 * J) = (e - r₀) + r * dy := by
      rw [← hcenter_y]; dsimp only [ystar]; push_cast; ring
    have h3 : ((x₀ + ((tstar + r : ℕ) : ℝ) * dx) - (y₀ + ((tstar + r : ℕ) : ℝ) * dy)) -
        270000 * ((I : ℝ) - J) = (2 * r₀ - e) + r * (dx - dy) := by
      rw [← hcenter_d]; dsimp only [xstar, ystar]; push_cast; ring
    rw [h1, h2, h3, abs_le, abs_le, abs_le]
    have hm1 : -(90000 : ℝ) ≤ r₀ := (abs_le.mp hmid).1
    have hm2 : r₀ ≤ 90000 := (abs_le.mp hmid).2
    have hdx1 : -1 ≤ dx := (abs_le.mp hdx_abs_le).1
    have hdx2 : dx ≤ 1 := (abs_le.mp hdx_abs_le).2
    have hrdx1 : -(27000 : ℝ) ≤ (r : ℝ) * dx := by nlinarith only [hr0, hr', hdx1]
    have hrdx2 : (r : ℝ) * dx ≤ 27000 := by nlinarith only [hr0, hr', hdx2]
    have hrdy1 : -(13500 : ℝ) ≤ (r : ℝ) * dy := by nlinarith only [hr0, hr', hdy_lo]
    have hrdy2 : (r : ℝ) * dy ≤ 13500 := by nlinarith only [hr0, hr', hdy_hi]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · push Not at hmid
    rcases lt_or_gt_of_ne (show r₀ ≠ 0 by intro h0; rw [h0, abs_zero] at hmid; linarith) with hrneg | hrpos
    · -- `r₀ < -90000`
      rw [abs_of_neg hrneg] at hmid
      by_cases hdx_pos : 0 ≤ dx
      · rw [abs_of_nonneg hdx_pos] at hdx_abs_gt hdx_abs_le
        refine ⟨I, J, tstar + 81000, by rw [hIJ]; exact hM_par, by omega, fun r hr => ?_⟩
        let τ : ℝ := (81000 : ℝ) + (r : ℝ)
        have hτ1 : 81000 ≤ τ := by dsimp [τ]; linarith [Nat.cast_nonneg (α := ℝ) r]
        have hτ2 : τ ≤ 108000 := by
          have : (r : ℝ) ≤ 27000 := by exact_mod_cast (le_of_lt hr)
          dsimp [τ]; linarith
        have h1 : (x₀ + ((tstar + 81000 + r : ℕ) : ℝ) * dx) - 270000 * (2 * (I : ℝ) + J) =
            r₀ + τ * dx := by
          rw [hcenter_x]; dsimp only [r₀, xstar, τ]; push_cast; ring
        have h2 : (y₀ + ((tstar + 81000 + r : ℕ) : ℝ) * dy) - 270000 * ((I : ℝ) + 2 * J) =
            (e - r₀) + τ * dy := by
          rw [← hcenter_y]; dsimp only [ystar, τ]; push_cast; ring
        have h3 : ((x₀ + ((tstar + 81000 + r : ℕ) : ℝ) * dx) - (y₀ + ((tstar + 81000 + r : ℕ) : ℝ) * dy)) -
            270000 * ((I : ℝ) - J) = (2 * r₀ - e) + τ * (dx - dy) := by
          rw [← hcenter_d]; dsimp only [xstar, ystar, τ]; push_cast; ring
        rw [h1, h2, h3, abs_le, abs_le, abs_le]
        have hτdx1 : 81000 * (43 / 50 : ℝ) ≤ τ * dx := by nlinarith only [hτ1, hdx_abs_gt]
        have hτdx2 : τ * dx ≤ 108000 := by nlinarith only [hτ1, hτ2, hdx_pos, hdx_abs_le]
        have hτdy1 : -(54000 : ℝ) ≤ τ * dy := by nlinarith only [hτ1, hτ2, hdy_lo]
        have hτdy2 : τ * dy ≤ 54000 := by nlinarith only [hτ1, hτ2, hdy_hi]
        have hτdd1 : 27000 ≤ τ * (dx - dy) := by nlinarith only [hτ1, hdx_abs_gt, hdy_hi]
        have hτdd2 : τ * (dx - dy) ≤ 162000 := by nlinarith only [hτ1, hτ2, hdx_abs_le, hdy_lo]
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · have hdx_neg : dx < 0 := lt_of_not_ge hdx_pos
        rw [abs_of_neg hdx_neg] at hdx_abs_gt hdx_abs_le
        refine ⟨I, J, tstar - 108000, by rw [hIJ]; exact hM_par, by omega, fun r hr => ?_⟩
        let s : ℝ := (108000 : ℝ) - (r : ℝ)
        have hs1 : 81000 ≤ s := by
          have : (r : ℝ) ≤ 27000 := by exact_mod_cast (le_of_lt hr)
          dsimp [s]; linarith
        have hs2 : s ≤ 108000 := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) r]
        have hsub : ((tstar - 108000 + r : ℕ) : ℝ) = (tstar : ℝ) - s := by
          have h1 : ((tstar - 108000 : ℕ) : ℝ) = (tstar : ℝ) - 108000 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          push_cast; rw [h1]; dsimp [s]; ring
        have h1 : (x₀ + ((tstar - 108000 + r : ℕ) : ℝ) * dx) - 270000 * (2 * (I : ℝ) + J) =
            r₀ - s * dx := by
          rw [hsub, hcenter_x]; dsimp only [r₀, xstar]; ring
        have h2 : (y₀ + ((tstar - 108000 + r : ℕ) : ℝ) * dy) - 270000 * ((I : ℝ) + 2 * J) =
            (e - r₀) - s * dy := by
          rw [hsub, ← hcenter_y]; dsimp only [ystar]; ring
        have h3 : ((x₀ + ((tstar - 108000 + r : ℕ) : ℝ) * dx) - (y₀ + ((tstar - 108000 + r : ℕ) : ℝ) * dy)) -
            270000 * ((I : ℝ) - J) = (2 * r₀ - e) - s * (dx - dy) := by
          rw [hsub, ← hcenter_d]; dsimp only [xstar, ystar]; ring
        rw [h1, h2, h3, abs_le, abs_le, abs_le]
        have hsdx1 : -(108000 : ℝ) ≤ s * dx := by nlinarith only [hs1, hs2, hdx_neg, hdx_abs_le]
        have hsdx2 : s * dx ≤ -(81000 * (43 / 50 : ℝ)) := by nlinarith only [hs1, hdx_abs_gt]
        have hsdy1 : -(54000 : ℝ) ≤ s * dy := by nlinarith only [hs1, hs2, hdy_lo]
        have hsdy2 : s * dy ≤ 54000 := by nlinarith only [hs1, hs2, hdy_hi]
        have hsdd1 : -(162000 : ℝ) ≤ s * (dx - dy) := by nlinarith only [hs1, hs2, hdx_abs_le, hdy_hi]
        have hsdd2 : s * (dx - dy) ≤ -27000 := by nlinarith only [hs1, hdx_abs_gt, hdy_lo]
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · -- `r₀ > 90000`
      rw [abs_of_pos hrpos] at hmid
      by_cases hdx_pos : 0 ≤ dx
      · rw [abs_of_nonneg hdx_pos] at hdx_abs_gt hdx_abs_le
        refine ⟨I, J, tstar - 108000, by rw [hIJ]; exact hM_par, by omega, fun r hr => ?_⟩
        let s : ℝ := (108000 : ℝ) - (r : ℝ)
        have hs1 : 81000 ≤ s := by
          have : (r : ℝ) ≤ 27000 := by exact_mod_cast (le_of_lt hr)
          dsimp [s]; linarith
        have hs2 : s ≤ 108000 := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) r]
        have hsub : ((tstar - 108000 + r : ℕ) : ℝ) = (tstar : ℝ) - s := by
          have h1 : ((tstar - 108000 : ℕ) : ℝ) = (tstar : ℝ) - 108000 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          push_cast; rw [h1]; dsimp [s]; ring
        have h1 : (x₀ + ((tstar - 108000 + r : ℕ) : ℝ) * dx) - 270000 * (2 * (I : ℝ) + J) =
            r₀ - s * dx := by
          rw [hsub, hcenter_x]; dsimp only [r₀, xstar]; ring
        have h2 : (y₀ + ((tstar - 108000 + r : ℕ) : ℝ) * dy) - 270000 * ((I : ℝ) + 2 * J) =
            (e - r₀) - s * dy := by
          rw [hsub, ← hcenter_y]; dsimp only [ystar]; ring
        have h3 : ((x₀ + ((tstar - 108000 + r : ℕ) : ℝ) * dx) - (y₀ + ((tstar - 108000 + r : ℕ) : ℝ) * dy)) -
            270000 * ((I : ℝ) - J) = (2 * r₀ - e) - s * (dx - dy) := by
          rw [hsub, ← hcenter_d]; dsimp only [xstar, ystar]; ring
        rw [h1, h2, h3, abs_le, abs_le, abs_le]
        have hsdx1 : 81000 * (43 / 50 : ℝ) ≤ s * dx := by nlinarith only [hs1, hdx_abs_gt]
        have hsdx2 : s * dx ≤ 108000 := by nlinarith only [hs1, hs2, hdx_pos, hdx_abs_le]
        have hsdy1 : -(54000 : ℝ) ≤ s * dy := by nlinarith only [hs1, hs2, hdy_lo]
        have hsdy2 : s * dy ≤ 54000 := by nlinarith only [hs1, hs2, hdy_hi]
        have hsdd1 : 27000 ≤ s * (dx - dy) := by nlinarith only [hs1, hdx_abs_gt, hdy_hi]
        have hsdd2 : s * (dx - dy) ≤ 162000 := by nlinarith only [hs1, hs2, hdx_abs_le, hdy_lo]
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · have hdx_neg : dx < 0 := lt_of_not_ge hdx_pos
        rw [abs_of_neg hdx_neg] at hdx_abs_gt hdx_abs_le
        refine ⟨I, J, tstar + 81000, by rw [hIJ]; exact hM_par, by omega, fun r hr => ?_⟩
        let τ : ℝ := (81000 : ℝ) + (r : ℝ)
        have hτ1 : 81000 ≤ τ := by dsimp [τ]; linarith [Nat.cast_nonneg (α := ℝ) r]
        have hτ2 : τ ≤ 108000 := by
          have : (r : ℝ) ≤ 27000 := by exact_mod_cast (le_of_lt hr)
          dsimp [τ]; linarith
        have h1 : (x₀ + ((tstar + 81000 + r : ℕ) : ℝ) * dx) - 270000 * (2 * (I : ℝ) + J) =
            r₀ + τ * dx := by
          rw [hcenter_x]; dsimp only [r₀, xstar, τ]; push_cast; ring
        have h2 : (y₀ + ((tstar + 81000 + r : ℕ) : ℝ) * dy) - 270000 * ((I : ℝ) + 2 * J) =
            (e - r₀) + τ * dy := by
          rw [← hcenter_y]; dsimp only [ystar, τ]; push_cast; ring
        have h3 : ((x₀ + ((tstar + 81000 + r : ℕ) : ℝ) * dx) - (y₀ + ((tstar + 81000 + r : ℕ) : ℝ) * dy)) -
            270000 * ((I : ℝ) - J) = (2 * r₀ - e) + τ * (dx - dy) := by
          rw [← hcenter_d]; dsimp only [xstar, ystar, τ]; push_cast; ring
        rw [h1, h2, h3, abs_le, abs_le, abs_le]
        have hτdx1 : -(108000 : ℝ) ≤ τ * dx := by nlinarith only [hτ1, hτ2, hdx_neg, hdx_abs_le]
        have hτdx2 : τ * dx ≤ -(81000 * (43 / 50 : ℝ)) := by nlinarith only [hτ1, hdx_abs_gt]
        have hτdy1 : -(54000 : ℝ) ≤ τ * dy := by nlinarith only [hτ1, hτ2, hdy_lo]
        have hτdy2 : τ * dy ≤ 54000 := by nlinarith only [hτ1, hτ2, hdy_hi]
        have hτdd1 : -(162000 : ℝ) ≤ τ * (dx - dy) := by nlinarith only [hτ1, hτ2, hdx_abs_le, hdy_hi]
        have hτdd2 : τ * (dx - dy) ≤ -27000 := by nlinarith only [hτ1, hdx_abs_gt, hdy_lo]
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma choose_parity_drift {b1 bp bm c δ dt_p dt_m B_bound : ℝ}
    (h1 : |b1 - c| ≤ 1 / 2)
    (hp : |bp - b1| ≤ B_bound) (hm : |bm - b1| ≤ B_bound)
    (hB : (1 / 2 : ℝ) ≤ B_bound)
    (hbp : bp - b1 = dt_p * δ) (hbm : bm - b1 = -(dt_m * δ))
    (hdtp : 0 ≤ dt_p) (hdtm : 0 ≤ dt_m) :
    |bp - c| ≤ B_bound ∨ |bm - c| ≤ B_bound := by
  rcases abs_le.mp h1 with ⟨h1l, h1u⟩
  rcases abs_le.mp hp with ⟨hpl, hpu⟩
  rcases abs_le.mp hm with ⟨hml, hmu⟩
  by_cases hcb : c ≤ b1
  · by_cases hδ : δ ≤ 0
    · left
      have hle : bp - b1 ≤ 0 := by rw [hbp]; exact mul_nonpos_of_nonneg_of_nonpos hdtp hδ
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · right
      have hle : bm - b1 ≤ 0 := by
        rw [hbm]; linarith [mul_nonneg hdtm (le_of_lt (lt_of_not_ge hδ))]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hlt : b1 ≤ c := le_of_not_ge hcb
    by_cases hδ : 0 ≤ δ
    · left
      have hge : 0 ≤ bp - b1 := by rw [hbp]; exact mul_nonneg hdtp hδ
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · right
      have hge : 0 ≤ bm - b1 := by
        rw [hbm]; linarith [mul_nonpos_of_nonneg_of_nonpos hdtm (le_of_lt (lt_of_not_ge hδ))]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma cone_diag_same_window {z₀ d : ℂ} (hd : ‖d‖ = 1)
    (hre : (1 / 2 : ℝ) ≤ |d.re|) (him : (1 / 2 : ℝ) ≤ |d.im|) (hprod : 0 ≤ d.re * d.im) :
    ∃ (I J : ℤ) (t₀ : ℕ), t₀ + 27000 ≤ 6000000 ∧
      ∀ r < 27000, z₀ + (t₀ + r) • d ∈ hexCell I J := by
  have hnorm : d.re ^ 2 + d.im ^ 2 = 1 := (norm_sq_eq_one_iff d).mp hd
  have hre_le : |d.re| ≤ 1 := by nlinarith only [hnorm, sq_abs d.re, abs_nonneg d.re]
  have him_le : |d.im| ≤ 1 := by nlinarith only [hnorm, sq_abs d.im, abs_nonneg d.im]
  have hre2 : (1 / 4 : ℝ) ≤ d.re ^ 2 := by nlinarith only [hre, sq_abs d.re]
  have him2 : (1 / 4 : ℝ) ≤ d.im ^ 2 := by nlinarith only [him, sq_abs d.im]
  have hprod_sq : (3 / 16 : ℝ) ≤ (d.re * d.im) ^ 2 := by nlinarith only [hnorm, hre2, him2]
  have hprod_gt : (43 / 100 : ℝ) < d.re * d.im := by nlinarith only [hprod, hprod_sq]
  have hsum_gt : (34 / 25 : ℝ) < |d.re + d.im| := by
    have h1 : (34 / 25 : ℝ) ^ 2 < (d.re + d.im) ^ 2 := by nlinarith only [hnorm, hprod_gt]
    nlinarith only [h1, sq_abs (d.re + d.im), abs_nonneg (d.re + d.im)]
  have hsum_lt : |d.re + d.im| < 3 / 2 := by
    have h1 : (d.re + d.im) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      nlinarith only [hnorm, sq_nonneg (d.re - d.im)]
    nlinarith only [h1, sq_abs (d.re + d.im), abs_nonneg (d.re + d.im)]
  have hdiff_lt : |d.re - d.im| < 19 / 50 := by
    have h1 : (d.re - d.im) ^ 2 < (19 / 50 : ℝ) ^ 2 := by nlinarith only [hnorm, hprod_gt]
    nlinarith only [h1, sq_abs (d.re - d.im), abs_nonneg (d.re - d.im)]
  obtain ⟨t₁, tm, tp, m₁, mm, mp, ht1_lo, ht1_hi, htm_le, htm_d, htp_ge, htp_d,
      hm1, hmm, hmp, hpar_m, hpar_p⟩ :=
    exists_crossing_triple (z₀.re + z₀.im) (d.re + d.im) 810000 1000000 600000 600000
      (by omega) (by norm_num) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  let B : ℕ → ℝ := fun t => ((z₀.re - z₀.im) + (t : ℝ) * (d.re - d.im)) / 270000
  let K : ℤ := ⌊B t₁ + 1 / 2⌋
  have hBK : |B t₁ - K| ≤ 1 / 2 := by
    have hfl1 : (K : ℝ) ≤ B t₁ + 1 / 2 := Int.floor_le _
    have hfl2 : B t₁ + 1 / 2 < (K : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith only [hfl1], by linarith only [hfl2]⟩
  have hdtp0 : 0 ≤ (tp : ℝ) - (t₁ : ℝ) := by
    have h' : (t₁ : ℝ) ≤ (tp : ℝ) := by exact_mod_cast htp_ge
    linarith only [h']
  have hdtm0 : 0 ≤ (t₁ : ℝ) - (tm : ℝ) := by
    have h' : (tm : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast htm_le
    linarith only [h']
  have hBp_eq : B tp - B t₁ = (((tp : ℝ) - (t₁ : ℝ)) / 270000) * (d.re - d.im) := by
    dsimp [B]; ring
  have hBm_eq : B tm - B t₁ = -((((t₁ : ℝ) - (tm : ℝ)) / 270000) * (d.re - d.im)) := by
    dsimp [B]; ring
  have hdrift_p : |B tp - B t₁| ≤ 85 / 100 := by
    have hdt : (tp : ℝ) - (t₁ : ℝ) ≤ 600000 := by
      have : tp ≤ t₁ + 600000 := by omega
      have h' : (tp : ℝ) ≤ (t₁ : ℝ) + 600000 := by exact_mod_cast this
      linarith only [h']
    rw [hBp_eq, abs_mul, abs_div, abs_of_nonneg hdtp0, abs_of_pos (by norm_num : (0 : ℝ) < 270000)]
    nlinarith only [hdtp0, hdt, hdiff_lt, abs_nonneg (d.re - d.im)]
  have hdrift_m : |B tm - B t₁| ≤ 85 / 100 := by
    have hdt : (t₁ : ℝ) - (tm : ℝ) ≤ 600000 := by
      have : t₁ ≤ tm + 600000 := by omega
      have h' : (t₁ : ℝ) ≤ (tm : ℝ) + 600000 := by exact_mod_cast this
      linarith only [h']
    rw [hBm_eq, abs_neg, abs_mul, abs_div, abs_of_nonneg hdtm0, abs_of_pos (by norm_num : (0 : ℝ) < 270000)]
    nlinarith only [hdtm0, hdt, hdiff_lt, abs_nonneg (d.re - d.im)]
  have hchoose : ∃ (tstar : ℕ) (Mstar : ℤ), tstar + 27000 ≤ 6000000 ∧ Even (Mstar + K) ∧
      |(z₀.re + z₀.im) + (tstar : ℝ) * (d.re + d.im) - 810000 * (Mstar : ℝ)| ≤ 3 / 2 ∧
      |B tstar - K| ≤ 85 / 100 := by
    by_cases hpar : Even (m₁ + K)
    · refine ⟨t₁, m₁, by omega, hpar, le_trans hm1 (le_of_lt hsum_lt),
        le_trans hBK (by norm_num)⟩
    · have hpar_mK : Even (mm + K) := by
        obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hpar
        obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp hpar_m
        exact ⟨a + b + 1 - m₁, by omega⟩
      have hpar_pK : Even (mp + K) := by
        obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hpar
        obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp hpar_p
        exact ⟨a + b + 1 - m₁, by omega⟩
      rcases choose_parity_drift hBK hdrift_p hdrift_m (by norm_num) hBp_eq hBm_eq
          (div_nonneg hdtp0 (by norm_num)) (div_nonneg hdtm0 (by norm_num)) with hp | hm
      · exact ⟨tp, mp, by omega, hpar_pK, le_trans hmp (le_of_lt hsum_lt), hp⟩
      · exact ⟨tm, mm, by omega, hpar_mK, le_trans hmm (le_of_lt hsum_lt), hm⟩
  obtain ⟨tstar, Mstar, ht_ok, ⟨I, hI⟩, hfstar, hBstar⟩ := hchoose
  let J : ℤ := Mstar - I
  have hIJ_sum : (I : ℝ) + (J : ℝ) = Mstar := by dsimp [J]; push_cast; ring
  have hIJ_diff : (I : ℝ) - (J : ℝ) = K := by
    have : I - J = K := by dsimp [J]; omega
    exact_mod_cast this
  refine ⟨I, J, tstar, ht_ok, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr27 : (r : ℝ) ≤ 27000 := by exact_mod_cast (le_of_lt hr)
  have hre1 : -1 ≤ d.re := (abs_le.mp hre_le).1
  have hre2 : d.re ≤ 1 := (abs_le.mp hre_le).2
  have him1 : -1 ≤ d.im := (abs_le.mp him_le).1
  have him2 : d.im ≤ 1 := (abs_le.mp him_le).2
  have hdl1 : -(19 / 50 : ℝ) < d.re - d.im := (abs_lt.mp hdiff_lt).1
  have hdl2 : d.re - d.im < 19 / 50 := (abs_lt.mp hdiff_lt).2
  rcases abs_le.mp hfstar with ⟨hf1, hf2⟩
  rcases abs_le.mp hBstar with ⟨hb1, hb2⟩
  dsimp only [B] at hb1 hb2
  have h2IJ : 2 * (I : ℝ) + J = (3 * (Mstar : ℝ) + K) / 2 := by linarith only [hIJ_sum, hIJ_diff]
  have hI2J : (I : ℝ) + 2 * J = (3 * (Mstar : ℝ) - K) / 2 := by linarith only [hIJ_sum, hIJ_diff]
  have hrre1 : -(27000 : ℝ) ≤ (r : ℝ) * d.re := by nlinarith only [hr0, hr27, hre1]
  have hrre2 : (r : ℝ) * d.re ≤ 27000 := by nlinarith only [hr0, hr27, hre2]
  have hrim1 : -(27000 : ℝ) ≤ (r : ℝ) * d.im := by nlinarith only [hr0, hr27, him1]
  have hrim2 : (r : ℝ) * d.im ≤ 27000 := by nlinarith only [hr0, hr27, him2]
  have hrdiff1 : -(10260 : ℝ) ≤ (r : ℝ) * (d.re - d.im) := by nlinarith only [hr0, hr27, hdl1]
  have hrdiff2 : (r : ℝ) * (d.re - d.im) ≤ 10260 := by nlinarith only [hr0, hr27, hdl2]
  simp only [hexCell, Set.mem_ofPred_eq, nsmul_eq_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    add_zero, abs_le]
  rw [Nat.cast_add, h2IJ, hI2J, hIJ_diff]
  refine ⟨⟨by linarith only [hf1, hb1, hrre1], by linarith only [hf2, hb2, hrre2]⟩,
    ⟨by linarith only [hf1, hb2, hrim1], by linarith only [hf2, hb1, hrim2]⟩,
    ⟨by linarith only [hb1, hrdiff1], by linarith only [hb2, hrdiff2]⟩⟩

private lemma cone_diag_opp_window {z₀ d : ℂ} (hd : ‖d‖ = 1)
    (hre : (1 / 2 : ℝ) ≤ |d.re|) (him : (1 / 2 : ℝ) ≤ |d.im|) (hprod : d.re * d.im < 0) :
    ∃ (I J : ℤ) (t₀ : ℕ), t₀ + 27000 ≤ 6000000 ∧
      ∀ r < 27000, z₀ + (t₀ + r) • d ∈ hexCell I J := by
  have hnorm : d.re ^ 2 + d.im ^ 2 = 1 := (norm_sq_eq_one_iff d).mp hd
  have hre_le : |d.re| ≤ 1 := by nlinarith only [hnorm, sq_abs d.re, abs_nonneg d.re]
  have him_le : |d.im| ≤ 1 := by nlinarith only [hnorm, sq_abs d.im, abs_nonneg d.im]
  have hdiff_ge : (1 : ℝ) ≤ |d.re - d.im| := by
    have h1 : (1 : ℝ) ≤ (d.re - d.im) ^ 2 := by nlinarith only [hnorm, hprod]
    nlinarith only [h1, sq_abs (d.re - d.im), abs_nonneg (d.re - d.im)]
  have hdiff_lt : |d.re - d.im| < 3 / 2 := by
    have h1 : (d.re - d.im) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      nlinarith only [hnorm, sq_nonneg (d.re + d.im)]
    nlinarith only [h1, sq_abs (d.re - d.im), abs_nonneg (d.re - d.im)]
  have hsum_le : |d.re + d.im| ≤ 1 / 2 := by
    have hre2 : (1 / 4 : ℝ) ≤ d.re ^ 2 := by nlinarith only [hre, sq_abs d.re]
    have him2 : (1 / 4 : ℝ) ≤ d.im ^ 2 := by nlinarith only [him, sq_abs d.im]
    have hprod_sq : (3 / 16 : ℝ) ≤ (d.re * d.im) ^ 2 := by nlinarith only [hnorm, hre2, him2]
    have hprod_lt : d.re * d.im < -(3 / 8 : ℝ) := by nlinarith only [hprod, hprod_sq]
    have h1 : (d.re + d.im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hnorm, hprod_lt]
    nlinarith only [h1, sq_abs (d.re + d.im), abs_nonneg (d.re + d.im)]
  obtain ⟨t₁, tm, tp, k₁, km, kp, ht1_lo, ht1_hi, htm_le, htm_d, htp_ge, htp_d,
      hk1, hkm, hkp, hpar_m, hpar_p⟩ :=
    exists_crossing_triple (z₀.re - z₀.im) (d.re - d.im) 270000 600000 280000 280000
      (by omega) (by norm_num) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  let A : ℕ → ℝ := fun t => ((z₀.re + z₀.im) + (t : ℝ) * (d.re + d.im)) / 810000
  let M : ℤ := ⌊A t₁ + 1 / 2⌋
  have hAM : |A t₁ - M| ≤ 1 / 2 := by
    have hfl1 : (M : ℝ) ≤ A t₁ + 1 / 2 := Int.floor_le _
    have hfl2 : A t₁ + 1 / 2 < (M : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith only [hfl1], by linarith only [hfl2]⟩
  have hdtp0 : 0 ≤ (tp : ℝ) - (t₁ : ℝ) := by
    have h' : (t₁ : ℝ) ≤ (tp : ℝ) := by exact_mod_cast htp_ge
    linarith only [h']
  have hdtm0 : 0 ≤ (t₁ : ℝ) - (tm : ℝ) := by
    have h' : (tm : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast htm_le
    linarith only [h']
  have hAp_eq : A tp - A t₁ = (((tp : ℝ) - (t₁ : ℝ)) / 810000) * (d.re + d.im) := by
    dsimp [A]; ring
  have hAm_eq : A tm - A t₁ = -((((t₁ : ℝ) - (tm : ℝ)) / 810000) * (d.re + d.im)) := by
    dsimp [A]; ring
  have hdrift_p : |A tp - A t₁| ≤ 1 / 2 := by
    have hdt : (tp : ℝ) - (t₁ : ℝ) ≤ 280000 := by
      have : tp ≤ t₁ + 280000 := by omega
      have h' : (tp : ℝ) ≤ (t₁ : ℝ) + 280000 := by exact_mod_cast this
      linarith only [h']
    rw [hAp_eq, abs_mul, abs_div, abs_of_nonneg hdtp0, abs_of_pos (by norm_num : (0 : ℝ) < 810000)]
    nlinarith only [hdtp0, hdt, hsum_le, abs_nonneg (d.re + d.im)]
  have hdrift_m : |A tm - A t₁| ≤ 1 / 2 := by
    have hdt : (t₁ : ℝ) - (tm : ℝ) ≤ 280000 := by
      have : t₁ ≤ tm + 280000 := by omega
      have h' : (t₁ : ℝ) ≤ (tm : ℝ) + 280000 := by exact_mod_cast this
      linarith only [h']
    rw [hAm_eq, abs_neg, abs_mul, abs_div, abs_of_nonneg hdtm0, abs_of_pos (by norm_num : (0 : ℝ) < 810000)]
    nlinarith only [hdtm0, hdt, hsum_le, abs_nonneg (d.re + d.im)]
  have hchoose : ∃ (tstar : ℕ) (Kstar : ℤ), tstar + 27000 ≤ 6000000 ∧ Even (M + Kstar) ∧
      |(z₀.re - z₀.im) + (tstar : ℝ) * (d.re - d.im) - 270000 * (Kstar : ℝ)| ≤ 3 / 2 ∧
      |A tstar - M| ≤ 1 / 2 := by
    by_cases hpar : Even (M + k₁)
    · refine ⟨t₁, k₁, by omega, hpar, le_trans hk1 (le_of_lt hdiff_lt), hAM⟩
    · have hpar_mM : Even (M + km) := by
        obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hpar
        obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp hpar_m
        exact ⟨a + b - k₁ + 1, by omega⟩
      have hpar_pM : Even (M + kp) := by
        obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hpar
        obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp hpar_p
        exact ⟨a + b - k₁ + 1, by omega⟩
      rcases choose_parity_drift hAM hdrift_p hdrift_m (by norm_num) hAp_eq hAm_eq
          (div_nonneg hdtp0 (by norm_num)) (div_nonneg hdtm0 (by norm_num)) with hp | hm
      · exact ⟨tp, kp, by omega, hpar_pM, le_trans hkp (le_of_lt hdiff_lt), hp⟩
      · exact ⟨tm, km, by omega, hpar_mM, le_trans hkm (le_of_lt hdiff_lt), hm⟩
  obtain ⟨tstar, Kstar, ht_ok, ⟨I, hI⟩, hgstar, hAstar⟩ := hchoose
  let J : ℤ := M - I
  have hIJ_sum : (I : ℝ) + (J : ℝ) = M := by dsimp [J]; push_cast; ring
  have hIJ_diff : (I : ℝ) - (J : ℝ) = Kstar := by
    have : I - J = Kstar := by dsimp [J]; omega
    exact_mod_cast this
  refine ⟨I, J, tstar, ht_ok, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr27 : (r : ℝ) ≤ 27000 := by exact_mod_cast (le_of_lt hr)
  have hre1 : -1 ≤ d.re := (abs_le.mp hre_le).1
  have hre2 : d.re ≤ 1 := (abs_le.mp hre_le).2
  have him1 : -1 ≤ d.im := (abs_le.mp him_le).1
  have him2 : d.im ≤ 1 := (abs_le.mp him_le).2
  have hdl1 : -(3 / 2 : ℝ) < d.re - d.im := (abs_lt.mp hdiff_lt).1
  have hdl2 : d.re - d.im < 3 / 2 := (abs_lt.mp hdiff_lt).2
  rcases abs_le.mp hgstar with ⟨hg1, hg2⟩
  rcases abs_le.mp hAstar with ⟨ha1, ha2⟩
  dsimp only [A] at ha1 ha2
  have h2IJ : 2 * (I : ℝ) + J = (3 * (M : ℝ) + Kstar) / 2 := by linarith only [hIJ_sum, hIJ_diff]
  have hI2J : (I : ℝ) + 2 * J = (3 * (M : ℝ) - Kstar) / 2 := by linarith only [hIJ_sum, hIJ_diff]
  have hrre1 : -(27000 : ℝ) ≤ (r : ℝ) * d.re := by nlinarith only [hr0, hr27, hre1]
  have hrre2 : (r : ℝ) * d.re ≤ 27000 := by nlinarith only [hr0, hr27, hre2]
  have hrim1 : -(27000 : ℝ) ≤ (r : ℝ) * d.im := by nlinarith only [hr0, hr27, him1]
  have hrim2 : (r : ℝ) * d.im ≤ 27000 := by nlinarith only [hr0, hr27, him2]
  have hrdiff1 : -(40500 : ℝ) ≤ (r : ℝ) * (d.re - d.im) := by nlinarith only [hr0, hr27, hdl1]
  have hrdiff2 : (r : ℝ) * (d.re - d.im) ≤ 40500 := by nlinarith only [hr0, hr27, hdl2]
  simp only [hexCell, Set.mem_ofPred_eq, nsmul_eq_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    add_zero, abs_le]
  rw [Nat.cast_add, h2IJ, hI2J, hIJ_diff]
  refine ⟨⟨by linarith only [ha1, hg1, hrre1], by linarith only [ha2, hg2, hrre2]⟩,
    ⟨by linarith only [ha1, hg2, hrim1], by linarith only [ha2, hg1, hrim2]⟩,
    ⟨by linarith only [hg1, hrdiff1], by linarith only [hg2, hrdiff2]⟩⟩

private lemma redSet_hits_ap (z₀ d : ℂ) (hd : ‖d‖ = 1) :
    ∃ t : ℕ, t < 6000000 ∧ z₀ + t • d ∈ redSet := by
  have hnorm : d.re ^ 2 + d.im ^ 2 = 1 := (norm_sq_eq_one_iff d).mp hd
  by_cases him : |d.im| < 1 / 2
  · have hre : (1 / 2 : ℝ) ≤ |d.re| := by
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ d.re ^ 2 := by nlinarith [(abs_lt.mp him).1, (abs_lt.mp him).2]
      nlinarith [sq_abs d.re, abs_nonneg d.re]
    obtain ⟨I, J, t₀, hpar, ht0, hwin⟩ := cone_axis_window z₀.re z₀.im d.re d.im true hnorm him
    have hev : Even (I + J) := hpar.mpr rfl
    have hcell : ∀ r < 27000, (z₀ + t₀ • d) + r • d ∈ hexCell I J := by
      intro r hr
      have heq : (z₀ + t₀ • d) + r • d = z₀ + (t₀ + r) • d := by rw [add_nsmul, add_assoc]
      rw [heq]
      simpa only [hexCell, Set.mem_ofPred_eq, nsmul_eq_mul, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero, add_zero] using hwin r hr
    obtain ⟨r, hr, hmem⟩ := hit_in_hexCell_H hev hd hre hcell
    refine ⟨t₀ + r, by omega, ?_⟩
    rwa [add_nsmul, ← add_assoc]
  · push Not at him
    by_cases hre : |d.re| < 1 / 2
    · obtain ⟨I', J', t₀, hpar, ht0, hwin⟩ :=
        cone_axis_window z₀.im z₀.re d.im d.re false (by linarith) hre
      have hodd : ¬ Even (J' + I') := by
        rw [add_comm]
        intro h; exact Bool.false_ne_true (hpar.mp h)
      have hcell : ∀ r < 27000, (z₀ + t₀ • d) + r • d ∈ hexCell J' I' := by
        intro r hr
        have heq : (z₀ + t₀ • d) + r • d = z₀ + (t₀ + r) • d := by rw [add_nsmul, add_assoc]
        rw [heq]
        rcases hwin r hr with ⟨h1, h2, h3⟩
        simp only [hexCell, Set.mem_ofPred_eq, nsmul_eq_mul, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
          sub_zero, add_zero]
        refine ⟨?_, ?_, ?_⟩
        · have : 2 * (J' : ℝ) + I' = (I' : ℝ) + 2 * J' := by ring
          rw [this]; exact h2
        · have : (J' : ℝ) + 2 * I' = 2 * (I' : ℝ) + J' := by ring
          rw [this]; exact h1
        · have heq3 : (z₀.re + ((t₀ + r : ℕ) : ℝ) * d.re - (z₀.im + ((t₀ + r : ℕ) : ℝ) * d.im)) -
              270000 * ((J' : ℝ) - I') =
              -(((z₀.im + ((t₀ + r : ℕ) : ℝ) * d.im) - (z₀.re + ((t₀ + r : ℕ) : ℝ) * d.re)) -
              270000 * ((I' : ℝ) - J')) := by ring
          rw [heq3, abs_neg]
          exact h3
      obtain ⟨r, hr, hmem⟩ := hit_in_hexCell_V hodd hd him hcell
      refine ⟨t₀ + r, by omega, ?_⟩
      rwa [add_nsmul, ← add_assoc]
    · push Not at hre
      have hwin_any : ∃ (I J : ℤ) (t₀ : ℕ), t₀ + 27000 ≤ 6000000 ∧
          ∀ r < 27000, z₀ + (t₀ + r) • d ∈ hexCell I J := by
        by_cases hprod : 0 ≤ d.re * d.im
        · exact cone_diag_same_window hd hre him hprod
        · exact cone_diag_opp_window hd hre him (lt_of_not_ge hprod)
      obtain ⟨I, J, t₀, ht0, hwin⟩ := hwin_any
      have hcell : ∀ r < 27000, (z₀ + t₀ • d) + r • d ∈ hexCell I J := by
        intro r hr
        rw [add_assoc, ← add_nsmul]
        exact hwin r hr
      by_cases hev : Even (I + J)
      · obtain ⟨r, hr, hmem⟩ := hit_in_hexCell_H hev hd hre hcell
        refine ⟨t₀ + r, by omega, ?_⟩
        rwa [add_nsmul, ← add_assoc]
      · obtain ⟨r, hr, hmem⟩ := hit_in_hexCell_V hev hd him hcell
        refine ⟨t₀ + r, by omega, ?_⟩
        rwa [add_nsmul, ← add_assoc]

private lemma upper_bound : ∃ k ∈ s, k ≤ 10000000 := by
  refine ⟨6000000, ?_, by norm_num⟩
  refine ⟨Set.univ \ redSet, ?_, ?_⟩
  · have hcompl : Set.univ \ (Set.univ \ redSet) = redSet := by
      ext z; simp
    rw [hcompl]
    exact redSet_no_unit_dist
  · rintro ⟨bs, hbs_sub, z, d, hd, _, hbs_eq⟩
    obtain ⟨t, ht, hred⟩ := redSet_hits_ap z d hd
    have hmem_bs : z + t • d ∈ bs := by
      rw [hbs_eq]
      exact ⟨t, Nat.cast_lt.mpr ht, rfl⟩
    have hmem_blue : z + t • d ∈ Set.univ \ redSet := hbs_sub hmem_bs
    exact hmem_blue.2 hred

/-! ### Main Theorems -/

theorem erdos_188.variants.estimate : (∀ k, k ∈ s → 5 ≤ k) ∧ (∃ k ∈ s, k ≤ 10000000) :=
  ⟨lower_bound, upper_bound⟩

theorem erdos_188.variants.nonempty : s.Nonempty := by
  obtain ⟨k, hk, _⟩ := upper_bound
  exact ⟨k, hk⟩

end Erdos188
