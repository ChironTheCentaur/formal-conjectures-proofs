module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Finset

instance {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] :
    Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

def maxSidonSubsetCard {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

end Finset

namespace Green31

open Filter

noncomputable def F (N : ℕ) : ℝ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

private lemma two_mul_sum_Icc (m : ℕ) :
    2 * ∑ d ∈ Finset.Icc 1 m, d = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

private lemma card_mul_succ_le_two_mul_sum_pos (D : Finset ℕ) (hD : ∀ x ∈ D, 1 ≤ x) :
    D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
  induction hn : D.card generalizing D with
  | zero => simp
  | succ n ih =>
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    let M := D.max' hne
    have hM_mem : M ∈ D := Finset.max'_mem D hne
    have hsub : D ⊆ Finset.Icc 1 M := fun x hx =>
      Finset.mem_Icc.mpr ⟨hD x hx, Finset.le_max' D x hx⟩
    have hM_ge : n + 1 ≤ M := by
      have hcard := Finset.card_le_card hsub
      simp only [Nat.card_Icc] at hcard
      omega
    have herase_card : (D.erase M).card = n := by
      rw [Finset.card_erase_of_mem hM_mem, hn]
      omega
    have hih := ih (D.erase M) (fun x hx => hD x (Finset.mem_of_mem_erase hx)) herase_card
    have hsum : ∑ x ∈ D, x = ∑ x ∈ D.erase M, x + M := by
      rw [← Finset.add_sum_erase _ _ hM_mem, add_comm]
    have hring : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

private lemma isSidon_eq_of_tsub {A : Finset ℕ} (hS : IsSidon (A : Set ℕ))
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (hlt₁ : b₁ < a₁) (hlt₂ : b₂ < a₂) (heq : a₁ - b₁ = a₂ - b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₂ = a₂ + b₁ := by omega
  rcases hS a₁ ha₁ a₂ ha₂ b₂ hb₂ b₁ hb₁ hsum with h | h
  · exact ⟨h.1, h.2.symm⟩
  · omega

private lemma sum_step_diff_le {a : ℕ → ℕ} {k d N : ℕ} (hdk : d ≤ k)
    (hle : ∀ i, i < k - d → a i ≤ a (i + d))
    (hbd : ∀ i, i < k → a i ≤ N) :
    ∑ i ∈ Finset.range (k - d), (a (i + d) - a i) ≤ d * N := by
  have h1 : ∑ j ∈ Finset.range d, a j + ∑ i ∈ Finset.range (k - d), a (d + i) =
      ∑ j ∈ Finset.range k, a j := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hdk]
  have h2 : ∑ i ∈ Finset.range (k - d), a i + ∑ j ∈ Finset.range d, a (k - d + j) =
      ∑ j ∈ Finset.range k, a j := by
    rw [← Finset.sum_range_add, Nat.sub_add_cancel hdk]
  have h3 : ∑ i ∈ Finset.range (k - d), (a (i + d) - a i) + ∑ i ∈ Finset.range (k - d), a i =
      ∑ i ∈ Finset.range (k - d), a (d + i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < k - d := Finset.mem_range.mp hi
    rw [Nat.sub_add_cancel (hle i hi'), add_comm]
  have h4 : ∑ j ∈ Finset.range d, a (k - d + j) ≤ d * N := by
    calc ∑ j ∈ Finset.range d, a (k - d + j)
        ≤ ∑ _j ∈ Finset.range d, N := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j < d := Finset.mem_range.mp hj
          exact hbd (k - d + j) (by omega)
      _ = d * N := by simp
  omega

private lemma sidon_card_lindstrom_nat {N m : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) (hmk : m ≤ A.card) :
    ∃ S : ℕ, 2 * S + m * (m + 1) = 2 * m * A.card ∧ S * (S + 1) ≤ m * (m + 1) * N := by
  set k := A.card
  let e : Fin k ↪o ℕ := A.orderEmbOfFin rfl
  let a : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else 0
  have ha_mem : ∀ i, i < k → a i ∈ A := fun i hi => by
    simp only [a, hi, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem A rfl ⟨i, hi⟩
  have ha_strict : ∀ i j, i < j → j < k → a i < a j := fun i j hij hjk => by
    have hik : i < k := lt_trans hij hjk
    simp only [a, hik, hjk, ↓reduceDIte]
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  have ha_inj : ∀ i j, i < k → j < k → a i = a j → i = j := fun i j hik hjk heq => by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (ne_of_lt (ha_strict i j hij hjk))
    · rfl
    · exact absurd heq.symm (ne_of_lt (ha_strict j i hji hik))
  have ha_le : ∀ i, i < k → a i ≤ N := fun i hi =>
    (Finset.mem_Icc.mp (hA (ha_mem i hi))).2
  let P : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 m).sigma fun d => Finset.range (k - d)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun p => a (p.2 + p.1) - a p.2
  have hP_card : 2 * P.card + m * (m + 1) = 2 * m * k := by
    have hcard : P.card = ∑ d ∈ Finset.Icc 1 m, (k - d) := by
      simp [P]
    have hsum_add : (∑ d ∈ Finset.Icc 1 m, (k - d)) + ∑ d ∈ Finset.Icc 1 m, d = m * k := by
      rw [← Finset.sum_add_distrib]
      have hcongr : ∑ d ∈ Finset.Icc 1 m, (k - d + d) = ∑ _d ∈ Finset.Icc 1 m, k := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd' : d ≤ m := (Finset.mem_Icc.mp hd).2
        omega
      rw [hcongr]
      simp [Nat.card_Icc]
    calc 2 * P.card + m * (m + 1)
        = 2 * (∑ d ∈ Finset.Icc 1 m, (k - d)) + 2 * ∑ d ∈ Finset.Icc 1 m, d := by
          rw [hcard, two_mul_sum_Icc]
      _ = 2 * ((∑ d ∈ Finset.Icc 1 m, (k - d)) + ∑ d ∈ Finset.Icc 1 m, d) := by ring
      _ = 2 * (m * k) := by rw [hsum_add]
      _ = 2 * m * k := by ring
  have hf_pos : ∀ p ∈ P, 1 ≤ f p := by
    intro ⟨d, i⟩ hp
    simp only [P, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
    have hlt : a i < a (i + d) := ha_strict i (i + d) (by omega) (by omega)
    dsimp only [f]
    omega
  have hf_inj : Set.InjOn f P := by
    intro ⟨d₁, i₁⟩ hp₁ ⟨d₂, i₂⟩ hp₂ heq
    simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
    dsimp only [f] at heq
    have h1 : a i₁ < a (i₁ + d₁) := ha_strict i₁ (i₁ + d₁) (by omega) (by omega)
    have h2 : a i₂ < a (i₂ + d₂) := ha_strict i₂ (i₂ + d₂) (by omega) (by omega)
    have ⟨heq_hi, heq_lo⟩ := isSidon_eq_of_tsub hS
      (ha_mem (i₁ + d₁) (by omega)) (ha_mem i₁ (by omega))
      (ha_mem (i₂ + d₂) (by omega)) (ha_mem i₂ (by omega))
      h1 h2 heq
    have hi : i₁ = i₂ := ha_inj i₁ i₂ (by omega) (by omega) heq_lo
    have hid : i₁ + d₁ = i₂ + d₂ := ha_inj (i₁ + d₁) (i₂ + d₂) (by omega) (by omega) heq_hi
    have hd : d₁ = d₂ := by omega
    subst hd; subst hi; rfl
  have hlower : P.card * (P.card + 1) ≤ 2 * ∑ p ∈ P, f p := by
    have hD_pos : ∀ x ∈ P.image f, 1 ≤ x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact hf_pos p hp
    have h := card_mul_succ_le_two_mul_sum_pos (P.image f) hD_pos
    rwa [Finset.card_image_of_injOn hf_inj, Finset.sum_image (fun p hp q hq hfg => hf_inj hp hq hfg)] at h
  have hupper : 2 * ∑ p ∈ P, f p ≤ m * (m + 1) * N := by
    have hsum_le : ∑ p ∈ P, f p ≤ (∑ d ∈ Finset.Icc 1 m, d) * N := by
      rw [Finset.sum_sigma, Finset.sum_mul]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      exact sum_step_diff_le (by omega)
        (fun i hi => le_of_lt (ha_strict i (i + d) (by omega) (by omega)))
        ha_le
    calc 2 * ∑ p ∈ P, f p
        ≤ 2 * ((∑ d ∈ Finset.Icc 1 m, d) * N) := Nat.mul_le_mul_left 2 hsum_le
      _ = (2 * ∑ d ∈ Finset.Icc 1 m, d) * N := by ring
      _ = m * (m + 1) * N := by rw [two_mul_sum_Icc]
  exact ⟨P.card, hP_card, le_trans hlower hupper⟩

private lemma sidon_card_le_lindstrom {N : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  set x : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx_ge : 1 ≤ x := Real.one_le_rpow hN_pos (by norm_num)
  have hx_sq : x ^ 2 = Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  set m : ℕ := ⌊x⌋₊
  have hm_ge : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact hx_ge)
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  by_cases hmk : m ≤ A.card
  · obtain ⟨S, hS_eq, hS_le⟩ := sidon_card_lindstrom_nat hA hS hmk
    have hS_eq_r : 2 * (S : ℝ) + (m : ℝ) * ((m : ℝ) + 1) = 2 * (m : ℝ) * (A.card : ℝ) := by
      exact_mod_cast hS_eq
    have hS_sq_le : (S : ℝ) ^ 2 ≤ ((m : ℝ) + 1 / 2) ^ 2 * (N : ℝ) := by
      have h1 : (S : ℝ) * ((S : ℝ) + 1) ≤ (m : ℝ) * ((m : ℝ) + 1) * (N : ℝ) := by
        exact_mod_cast hS_le
      have h2 : (S : ℝ) ^ 2 ≤ (S : ℝ) * ((S : ℝ) + 1) := by
        have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
        linarith [sq_nonneg (S : ℝ)]
      have h3 : (m : ℝ) * ((m : ℝ) + 1) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
        linarith [show ((m : ℝ) + 1 / 2) ^ 2 - (m : ℝ) * ((m : ℝ) + 1) = 1 / 4 by ring]
      have h4 : (m : ℝ) * ((m : ℝ) + 1) * (N : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 * (N : ℝ) :=
        mul_le_mul_of_nonneg_right h3 (by linarith)
      linarith
    have hS_le_r : (S : ℝ) ≤ ((m : ℝ) + 1 / 2) * Real.sqrt (N : ℝ) := by
      have hrhs_nonneg : 0 ≤ ((m : ℝ) + 1 / 2) * Real.sqrt (N : ℝ) := by positivity
      have hrhs_sq : (((m : ℝ) + 1 / 2) * Real.sqrt (N : ℝ)) ^ 2 =
          ((m : ℝ) + 1 / 2) ^ 2 * (N : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hsqrt := Real.sqrt_le_sqrt (hrhs_sq ▸ hS_sq_le)
      rwa [Real.sqrt_sq (Nat.cast_nonneg S), Real.sqrt_sq hrhs_nonneg] at hsqrt
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hdiff_sq : (x - (m : ℝ)) ^ 2 ≤ (m : ℝ) := by
      have h0 : 0 ≤ x - (m : ℝ) := by linarith
      have h1 : x - (m : ℝ) ≤ 1 := by linarith
      have hmul : (x - (m : ℝ)) * (x - (m : ℝ)) ≤ 1 * 1 :=
        mul_le_mul h1 h1 h0 (by norm_num)
      linarith [sq (x - (m : ℝ))]
    have h2m_mul : 2 * (m : ℝ) * (A.card : ℝ) ≤ 2 * (m : ℝ) * (Real.sqrt (N : ℝ) + x + 1) := by
      have hident : 2 * (m : ℝ) * (Real.sqrt (N : ℝ) + x + 1) -
          (2 * (((m : ℝ) + 1 / 2) * Real.sqrt (N : ℝ)) + (m : ℝ) * ((m : ℝ) + 1)) =
          (m : ℝ) - (x - (m : ℝ)) ^ 2 := by
        rw [← hx_sq]
        ring
      linarith
    exact le_of_mul_le_mul_left h2m_mul (by linarith)
  · have hk_lt : (A.card : ℝ) ≤ (m : ℝ) := by
      have : A.card ≤ m := by omega
      exact_mod_cast this
    have hsqrt_nonneg : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    linarith

theorem green_31.variants.upper_li69 :
    ∃ C : ℝ, ∀ᶠ N in atTop, F N ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  refine ⟨1, eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  unfold F Finset.maxSidonSubsetCard
  have hsup : ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)).sup
      Finset.card ≤ ⌊Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1⌋₊ := by
    refine Finset.sup_le fun B hB => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    exact Nat.le_floor (sidon_card_le_lindstrom hN hB.1 hB.2)
  have hnonneg : 0 ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by positivity
  exact le_trans (Nat.cast_le.mpr hsup) (Nat.floor_le hnonneg)

end Green31
