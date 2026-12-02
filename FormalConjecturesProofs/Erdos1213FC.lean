module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1213

def HasEqualIntervalSums (A : ℕ → ℕ) (s : ℕ) : Prop :=
  ∃ u v x y : ℕ, u < v ∧ v ≤ s ∧ x < y ∧ y ≤ s ∧ (u, v) ≠ (x, y) ∧
    ∑ i ∈ Finset.Ico u v, A i = ∑ i ∈ Finset.Ico x y, A i

private lemma harmonic_ge_log (R : ℕ) :
    Real.log ((R : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos R)]
    set x : ℝ := (R : ℝ) + 1
    have hx : 0 < x := by positivity
    have hlog : Real.log (x + 1) - Real.log x ≤ 1 / x := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
      have heq : (x + 1) / x - 1 = 1 / x := by
        field_simp
        ring
      linarith
    push_cast
    linarith

private lemma step_bound_le {g : ℕ → ℕ} {L step : ℕ}
    (hstep : ∀ i < L, g (i + 1) ≤ g i + step) :
    ∀ i d, i + d ≤ L → g (i + d) ≤ g i + d * step := by
  intro i d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hid
    have h1 := ih (by omega)
    have h2 := hstep (i + d) (by omega)
    calc
      g (i + (d + 1)) = g (i + d + 1) := by rw [add_assoc]
      _ ≤ g (i + d) + step := h2
      _ ≤ g i + d * step + step := by omega
      _ = g i + (d + 1) * step := by ring

private lemma mono_of_step_le {g : ℕ → ℕ} {L : ℕ}
    (hmono : ∀ i < L, g i ≤ g (i + 1)) :
    ∀ i d, i + d ≤ L → g i ≤ g (i + d) := by
  intro i d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hid
    have h1 := ih (by omega)
    have h2 := hmono (i + d) (by omega)
    rw [← add_assoc]
    exact le_trans h1 h2

private lemma count_in_window {g : ℕ → ℕ} {M L step : ℕ}
    (h0 : g 0 < M) (hL : 2 * M < g L)
    (hmono : ∀ i < L, g i ≤ g (i + 1))
    (hstep : ∀ i < L, g (i + 1) ≤ g i + step) :
    M < (((Finset.range (L + 1)).filter (fun i => M < g i ∧ g i ≤ 2 * M)).card + 1) * step := by
  have hex₀ : ∃ i, M < g i := ⟨L, by omega⟩
  have hex₁ : ∃ i, 2 * M < g i := ⟨L, hL⟩
  let i₀ := Nat.find hex₀
  let i₁ := Nat.find hex₁
  have hi₀_spec : M < g i₀ := Nat.find_spec hex₀
  have hi₁_spec : 2 * M < g i₁ := Nat.find_spec hex₁
  have hi₀_le : i₀ ≤ L := Nat.find_min' hex₀ (by omega)
  have hi₁_le : i₁ ≤ L := Nat.find_min' hex₁ hL
  have hi₀_le_i₁ : i₀ ≤ i₁ := Nat.find_min' hex₀ (by omega)
  have hi₀_pos : 0 < i₀ := by
    by_contra h
    have h0eq : i₀ = 0 := by omega
    rw [h0eq] at hi₀_spec
    omega
  have hprev : g (i₀ - 1) ≤ M := by
    have hnot := Nat.find_min hex₀ (show i₀ - 1 < i₀ by omega)
    omega
  have hgi₀ : g i₀ ≤ M + step := by
    have hs := hstep (i₀ - 1) (by omega)
    have heq : i₀ - 1 + 1 = i₀ := by omega
    rw [heq] at hs
    omega
  have hgi₁ : g i₁ ≤ g i₀ + (i₁ - i₀) * step := by
    have h := step_bound_le hstep i₀ (i₁ - i₀) (by omega)
    have heq : i₀ + (i₁ - i₀) = i₁ := by omega
    rwa [heq] at h
  have hsub : Finset.Ico i₀ i₁ ⊆
      (Finset.range (L + 1)).filter (fun i => M < g i ∧ g i ≤ 2 * M) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, ?_⟩
    · have hm := mono_of_step_le hmono i₀ (i - i₀) (by omega)
      have heq : i₀ + (i - i₀) = i := by omega
      rw [heq] at hm
      omega
    · have hnot := Nat.find_min hex₁ hi.2
      omega
  have hcard : i₁ - i₀ ≤
      ((Finset.range (L + 1)).filter (fun i => M < g i ∧ g i ≤ 2 * M)).card := by
    have h := Finset.card_le_card hsub
    rwa [Nat.card_Ico] at h
  have hmul : (i₁ - i₀) * step ≤
      ((Finset.range (L + 1)).filter (fun i => M < g i ∧ g i ≤ 2 * M)).card * step :=
    Nat.mul_le_mul_right step hcard
  have hring :
      ((Finset.range (L + 1)).filter (fun i => M < g i ∧ g i ≤ 2 * M)).card * step + step =
      (((Finset.range (L + 1)).filter (fun i => M < g i ∧ g i ≤ 2 * M)).card + 1) * step := by
    ring
  omega

private lemma interval_sum_step (A : ℕ → ℕ) (k i : ℕ) :
    A i + ∑ t ∈ Finset.Ico (i + 1) (i + 1 + k), A t =
    (∑ t ∈ Finset.Ico i (i + k), A t) + A (i + k) := by
  have h1 : i + 1 + k = i + k + 1 := by omega
  rw [h1]
  have hbot := Finset.sum_eq_sum_Ico_succ_bot (show i < i + k + 1 by omega) A
  have htop := Finset.sum_Ico_succ_top (show i ≤ i + k by omega) A
  omega

theorem erdos_1213.variants.hegyvari : ∃ C : ℝ, 0 < C ∧ ∀ a K : ℕ, 1 ≤ a → 1 ≤ K →
    ∀ (s : ℕ) (A : ℕ → ℕ), 0 < s → A 0 = a → StrictMonoOn A (Set.Iio s) →
      (∀ i, i + 1 < s → A (i + 1) - A i ≤ K) → C * a * Real.exp (C * K) < A (s - 1) →
        HasEqualIntervalSums A s := by
  refine ⟨10, by norm_num, ?_⟩
  intro a K ha hK s A hs hA0 hmono hgap hbig
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hA_step : ∀ i < s - 1, A (i + 1) ≤ A i + K := by
    intro i hi
    have := hgap i (by omega)
    omega
  have hA_bound : ∀ i d, i + d < s → A (i + d) ≤ A i + d * K := fun i d hid =>
    step_bound_le hA_step i d (by omega)
  have hA_le : ∀ i < s, A i ≤ a + i * K := by
    intro i hi
    have h := hA_bound 0 i (by omega)
    simpa [hA0] using h
  let R : ℕ := Nat.ceil (Real.exp (3 * (K : ℝ)))
  let M : ℕ := R * (a + R * K) + 1
  have he3_ge4 : (4 : ℝ) ≤ Real.exp (3 * (K : ℝ)) := by
    have h := Real.add_one_le_exp (3 * (K : ℝ))
    linarith
  have he3_le_R : Real.exp (3 * (K : ℝ)) ≤ (R : ℝ) := Nat.le_ceil _
  have hR_pos : 1 ≤ R := by
    have : (1 : ℝ) < (R : ℝ) := by linarith
    exact_mod_cast this.le
  have hR_le : (R : ℝ) ≤ 2 * Real.exp (3 * (K : ℝ)) := by
    have h := Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos (3 * (K : ℝ))))
    linarith
  have hlogR : 3 * (K : ℝ) ≤ Real.log (R : ℝ) := by
    calc
      3 * (K : ℝ) = Real.log (Real.exp (3 * (K : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (R : ℝ) := Real.log_le_log (Real.exp_pos _) he3_le_R
  have h2M_lt_As : 2 * M < A (s - 1) := by
    have he7_pos : 0 < Real.exp (7 * (K : ℝ)) := Real.exp_pos _
    have he7_ge1 : (1 : ℝ) ≤ Real.exp (7 * (K : ℝ)) := Real.one_le_exp (by positivity)
    have he3_le_he7 : Real.exp (3 * (K : ℝ)) ≤ Real.exp (7 * (K : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hK_le_exp : (K : ℝ) ≤ Real.exp (K : ℝ) := by
      have := Real.add_one_le_exp (K : ℝ)
      linarith
    have hterm1 : (R : ℝ) * (a : ℝ) ≤ 2 * (a : ℝ) * Real.exp (7 * (K : ℝ)) := by
      nlinarith
    have hR2 : (R : ℝ) ^ 2 ≤ 4 * Real.exp (6 * (K : ℝ)) := by
      have hsq : (R : ℝ) ^ 2 ≤ (2 * Real.exp (3 * (K : ℝ))) ^ 2 := by
        nlinarith [Real.exp_pos (3 * (K : ℝ))]
      have hexp6 : (2 * Real.exp (3 * (K : ℝ))) ^ 2 = 4 * Real.exp (6 * (K : ℝ)) := by
        have hmul : Real.exp (3 * (K : ℝ)) * Real.exp (3 * (K : ℝ)) = Real.exp (6 * (K : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        nlinarith
      linarith
    have hterm2 : (R : ℝ) ^ 2 * (K : ℝ) ≤ 4 * (a : ℝ) * Real.exp (7 * (K : ℝ)) := by
      have hmul : Real.exp (6 * (K : ℝ)) * Real.exp (K : ℝ) = Real.exp (7 * (K : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hstep1 : (R : ℝ) ^ 2 * (K : ℝ) ≤ (4 * Real.exp (6 * (K : ℝ))) * Real.exp (K : ℝ) :=
        mul_le_mul hR2 hK_le_exp (by positivity) (by positivity)
      have hstep2 : (4 * Real.exp (6 * (K : ℝ))) * Real.exp (K : ℝ) = 4 * Real.exp (7 * (K : ℝ)) := by
        linarith
      nlinarith
    have hterm3 : (1 : ℝ) ≤ (a : ℝ) * Real.exp (7 * (K : ℝ)) := by
      nlinarith
    have hM_le : (M : ℝ) ≤ 7 * (a : ℝ) * Real.exp (7 * (K : ℝ)) := by
      have hcast : (M : ℝ) = (R : ℝ) * (a : ℝ) + (R : ℝ) ^ 2 * (K : ℝ) + 1 := by
        simp only [M]
        push_cast
        ring
      linarith
    have hexp10 : Real.exp (10 * (K : ℝ)) = Real.exp (7 * (K : ℝ)) * Real.exp (3 * (K : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2M_le : (2 * M : ℝ) ≤ 10 * (a : ℝ) * Real.exp (10 * (K : ℝ)) := by
      rw [hexp10]
      nlinarith
    have hlt : ((2 * M : ℕ) : ℝ) < (A (s - 1) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hlt
  have hR_lt_M : R < M := by
    have h1 : R ≤ R * (a + R * K) := Nat.le_mul_of_pos_right R (by omega)
    dsimp [M]
    omega
  have hR_lt_s : R < s := by
    have hAs := hA_le (s - 1) (by omega)
    have h1 : a ≤ R * a := Nat.le_mul_of_pos_left a (by omega)
    have h2 : R * K ≤ R * (R * K) := Nat.le_mul_of_pos_left (R * K) (by omega)
    have h3 : a + R * K < M := by
      dsimp [M]
      have : R * (a + R * K) = R * a + R * (R * K) := by ring
      omega
    have h4 : R * K < (s - 1) * K := by omega
    have h5 : R < s - 1 := Nat.lt_of_mul_lt_mul_right h4
    omega
  let B : ℕ → ℕ → ℕ := fun k i => ∑ t ∈ Finset.Ico i (i + k), A t
  let S : ℕ → Finset ℕ := fun k =>
    (Finset.range (s - k + 1)).filter (fun i => M < B k i ∧ B k i ≤ 2 * M)
  have hS_bound : ∀ k ∈ Finset.Icc 1 R,
      (M : ℝ) / ((k : ℝ) * (K : ℝ)) - 1 ≤ ((S k).card : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hkR : k ≤ R := hk.2
    have hks : k < s := lt_of_le_of_lt hkR hR_lt_s
    have hB0 : B k 0 < M := by
      have hsum : B k 0 ≤ ∑ _t ∈ Finset.Ico 0 k, (a + R * K) := by
        dsimp [B]
        rw [Nat.zero_add]
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_Ico] at ht
        have hAt := hA_le t (by omega)
        have hmul : t * K ≤ R * K := Nat.mul_le_mul_right K (by omega)
        omega
      rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at hsum
      have hmul : k * (a + R * K) ≤ R * (a + R * K) := Nat.mul_le_mul_right _ hkR
      dsimp [M]
      omega
    have hBL : 2 * M < B k (s - k) := by
      have hmem : s - 1 ∈ Finset.Ico (s - k) (s - k + k) := by
        rw [Finset.mem_Ico]
        omega
      have hle : A (s - 1) ≤ B k (s - k) :=
        Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) hmem
      omega
    have hBmono : ∀ i < s - k, B k i ≤ B k (i + 1) := by
      intro i hi
      have hst := interval_sum_step A k i
      have hlt : A i < A (i + k) := hmono (show i ∈ Set.Iio s by simp; omega)
        (show i + k ∈ Set.Iio s by simp; omega) (by omega)
      dsimp [B]
      omega
    have hBstep : ∀ i < s - k, B k (i + 1) ≤ B k i + k * K := by
      intro i hi
      have hst := interval_sum_step A k i
      have hbd := hA_bound i k (by omega)
      dsimp [B]
      omega
    have hcnt : M < ((S k).card + 1) * (k * K) :=
      count_in_window hB0 hBL hBmono hBstep
    have hcntR : (M : ℝ) < (((S k).card : ℝ) + 1) * ((k : ℝ) * (K : ℝ)) := by
      exact_mod_cast hcnt
    have hkK_pos : 0 < (k : ℝ) * (K : ℝ) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      positivity
    have hdiv : (M : ℝ) / ((k : ℝ) * (K : ℝ)) < ((S k).card : ℝ) + 1 :=
      (div_lt_iff₀ hkK_pos).mpr hcntR
    linarith
  let P : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 R).sigma S
  let T : Finset ℕ := Finset.Ioc M (2 * M)
  have hmaps : ∀ p ∈ P, B p.1 p.2 ∈ T := by
    intro p hp
    rw [Finset.mem_sigma] at hp
    have hSp := hp.2
    rw [Finset.mem_filter] at hSp
    rw [Finset.mem_Ioc]
    exact hSp.2
  have hTcard : T.card = M := by
    simp only [T, Nat.card_Ioc]
    omega
  have hcard_lt : T.card < P.card := by
    have hPcard : (P.card : ℝ) = ∑ k ∈ Finset.Icc 1 R, ((S k).card : ℝ) := by
      simp only [P, Finset.card_sigma, Nat.cast_sum]
    have hsum_ge : ∑ k ∈ Finset.Icc 1 R, ((M : ℝ) / ((k : ℝ) * (K : ℝ)) - 1) ≤ (P.card : ℝ) := by
      rw [hPcard]
      exact Finset.sum_le_sum hS_bound
    have hsum_split :
        ∑ k ∈ Finset.Icc 1 R, ((M : ℝ) / ((k : ℝ) * (K : ℝ)) - 1) =
        (M : ℝ) / (K : ℝ) * (∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ)) - (R : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        ring
      · rw [Finset.sum_const, Nat.card_Icc]
        simp
    have hharm : 3 * (K : ℝ) ≤ ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) := by
      have hlog_mono : Real.log (R : ℝ) ≤ Real.log ((R : ℝ) + 1) :=
        Real.log_le_log (by exact_mod_cast (show 0 < R by omega)) (by linarith)
      linarith [harmonic_ge_log R]
    have hMK_nonneg : 0 ≤ (M : ℝ) / (K : ℝ) := by positivity
    have hmul_harm : 3 * (M : ℝ) ≤ (M : ℝ) / (K : ℝ) * (∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hharm hMK_nonneg
      have h2 : (M : ℝ) / (K : ℝ) * (3 * (K : ℝ)) = 3 * (M : ℝ) := by
        have hK0 : (K : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
    have hR_lt_MR : (R : ℝ) < (M : ℝ) := by exact_mod_cast hR_lt_M
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hltR : (T.card : ℝ) < (P.card : ℝ) := by
      rw [hTcard]
      linarith
    exact_mod_cast hltR
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne, hpeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  rcases p₁ with ⟨k₁, i₁⟩
  rcases p₂ with ⟨k₂, i₂⟩
  rw [Finset.mem_sigma] at hp₁ hp₂
  have hk₁ := Finset.mem_Icc.mp hp₁.1
  have hk₂ := Finset.mem_Icc.mp hp₂.1
  have hi₁ := Finset.mem_range.mp (Finset.mem_filter.mp hp₁.2).1
  have hi₂ := Finset.mem_range.mp (Finset.mem_filter.mp hp₂.2).1
  dsimp at hk₁ hk₂ hi₁ hi₂
  refine ⟨i₁, i₁ + k₁, i₂, i₂ + k₂, by omega, by omega, by omega, by omega, ?_, hpeq⟩
  intro heq
  have hi_eq : i₁ = i₂ := congrArg Prod.fst heq
  have hsum_eq : i₁ + k₁ = i₂ + k₂ := congrArg Prod.snd heq
  have hk_eq : k₁ = k₂ := by omega
  subst hi_eq
  subst hk_eq
  exact hpne rfl

end Erdos1213
