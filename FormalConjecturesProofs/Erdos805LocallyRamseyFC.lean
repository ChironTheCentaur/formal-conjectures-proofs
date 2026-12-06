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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

open Filter

namespace Erdos805

/-- `IsLocallyRamsey G m k`: every set of `m` vertices of `G` contains a clique with at least `k`
vertices and an independent set with at least `k` vertices. -/
def IsLocallyRamsey {n : ℕ} (G : SimpleGraph (Fin n)) (m k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = m →
    (∃ C ⊆ S, k ≤ C.card ∧ G.IsClique (C : Set (Fin n))) ∧
    (∃ I ⊆ S, k ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n)))

/-! ### Part 1: Alon–Sudakov (2007) upper bound -/

private lemma isLocallyRamsey_mono {n m m' k : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsLocallyRamsey G m k) (hm : m ≤ m') : IsLocallyRamsey G m' k := by
  intro S hS
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
  obtain ⟨⟨C, hCT, hCk, hC⟩, ⟨I, hIT, hIk, hI⟩⟩ := h T hT
  exact ⟨⟨C, hCT.trans hTS, hCk, hC⟩, ⟨I, hIT.trans hTS, hIk, hI⟩⟩

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hinv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hinv] at h1
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
      mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
    linarith
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ 2 * 2 :=
    mul_le_mul h2 h2 (Real.exp_pos _).le (by norm_num)
  rw [← Real.exp_add] at hsq
  norm_num at hsq
  exact hsq

private lemma choose_identity {N m k r : ℕ} (hrk : r ≤ k) (hkm : k ≤ m) (hmN : m ≤ N) :
    N.choose m * k.choose r * m.choose k =
      N.choose r * (N - r).choose (k - r) * (N - k).choose (m - k) := by
  have hpos : 0 < r.factorial * (k - r).factorial * (m - k).factorial * (N - m).factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := Nat.choose_mul_factorial_mul_factorial hmN
  have h2 := Nat.choose_mul_factorial_mul_factorial hrk
  have h3 := Nat.choose_mul_factorial_mul_factorial hkm
  have h4 := Nat.choose_mul_factorial_mul_factorial (le_trans hrk (le_trans hkm hmN))
  have h5 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right (le_trans hkm hmN) r)
  have h6 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hmN k)
  have hsub1 : N - r - (k - r) = N - k := by omega
  have hsub2 : N - k - (m - k) = N - m := by omega
  rw [hsub1] at h5
  rw [hsub2] at h6
  have hL :
      N.choose m * k.choose r * m.choose k *
        (r.factorial * (k - r).factorial * (m - k).factorial * (N - m).factorial) =
      N.factorial := by
    have ha :
        N.choose m * k.choose r * m.choose k *
          (r.factorial * (k - r).factorial * (m - k).factorial * (N - m).factorial) =
        N.choose m * (m.choose k * (k.choose r * r.factorial * (k - r).factorial) *
          (m - k).factorial) * (N - m).factorial := by ring
    rw [ha, h2, h3, h1]
  have hR :
      N.choose r * (N - r).choose (k - r) * (N - k).choose (m - k) *
        (r.factorial * (k - r).factorial * (m - k).factorial * (N - m).factorial) =
      N.factorial := by
    have hb :
        N.choose r * (N - r).choose (k - r) * (N - k).choose (m - k) *
          (r.factorial * (k - r).factorial * (m - k).factorial * (N - m).factorial) =
        N.choose r * r.factorial *
          ((N - r).choose (k - r) * (k - r).factorial *
            ((N - k).choose (m - k) * (m - k).factorial * (N - m).factorial)) := by ring
    rw [hb, h6, h5, h4]
  rw [hL, hR]

private lemma descFactorial_mul_pow_le (a : ℕ) :
    ∀ {d M : ℕ}, d ≤ M → d.descFactorial a * M ^ a ≤ d ^ a * M.descFactorial a := by
  induction a with
  | zero => intro d M _; simp
  | succ a ih =>
    intro d M hdM
    by_cases hda : d ≤ a
    · rw [Nat.descFactorial_succ, Nat.sub_eq_zero_of_le hda]
      simp
    · push Not at hda
      have h1 : (d - a) * M ≤ d * (M - a) := by
        zify [le_of_lt hda, le_trans (le_of_lt hda) hdM]
        nlinarith
      have h2 := ih hdM
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc (d - a) * d.descFactorial a * (M ^ a * M)
          = ((d - a) * M) * (d.descFactorial a * M ^ a) := by ring
        _ ≤ (d * (M - a)) * (d ^ a * M.descFactorial a) := Nat.mul_le_mul h1 h2
        _ = d ^ a * d * ((M - a) * M.descFactorial a) := by ring

private lemma choose_mul_pow_le {a d M : ℕ} (hdM : d ≤ M) :
    d.choose a * M ^ a ≤ d ^ a * M.choose a := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos a)
  calc a.factorial * (d.choose a * M ^ a)
      = (a.factorial * d.choose a) * M ^ a := by ring
    _ = d.descFactorial a * M ^ a := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ d ^ a * M.descFactorial a := descFactorial_mul_pow_le a hdM
    _ = d ^ a * (a.factorial * M.choose a) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = a.factorial * (d ^ a * M.choose a) := by ring

private lemma choose_le_exp_div_pow (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (m.choose k : ℝ) ≤ (Real.exp 1 * m / k) ^ k := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hsum : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp k := by
    have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ k by positivity) (k + 1)
    have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact h2.trans h1
  have hfac : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * (k.factorial : ℝ) := by
    have hfacpos : (0 : ℝ) < k.factorial := by positivity
    have h3 : (k : ℝ) ^ k ≤ Real.exp k * (k.factorial : ℝ) := (div_le_iff₀ hfacpos).mp hsum
    have hexp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [← hexp]
    exact h3
  have hdesc : (m.choose k : ℝ) * (k.factorial : ℝ) ≤ (m : ℝ) ^ k := by
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m k : m.choose k * k.factorial ≤ m ^ k)
  have hmul : (m.choose k : ℝ) * (k : ℝ) ^ k ≤ (Real.exp 1 * m) ^ k := by
    calc (m.choose k : ℝ) * (k : ℝ) ^ k
        ≤ (m.choose k : ℝ) * (Real.exp 1 ^ k * (k.factorial : ℝ)) := by
          gcongr
      _ = Real.exp 1 ^ k * ((m.choose k : ℝ) * (k.factorial : ℝ)) := by ring
      _ ≤ Real.exp 1 ^ k * (m : ℝ) ^ k := by gcongr
      _ = (Real.exp 1 * m) ^ k := by rw [mul_pow]
  rw [div_pow, le_div_iff₀ (pow_pos hkpos k)]
  exact hmul

private lemma exists_indep_large_common_nonNbr {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Finset (Fin n)) {r k m : ℕ}
    (_hr : 1 ≤ r) (hrk : r < k) (hkm : k ≤ m) (hmU : m ≤ U.card)
    (hU : ∀ S ⊆ U, S.card = m → ∃ I ⊆ S, k ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n))) :
    ∃ A ⊆ U, A.card = r ∧ G.IsIndepSet (A : Set (Fin n)) ∧
      (U.card - r) ^ (k - r) ≤
        ((U \ A).filter (fun v => ∀ a ∈ A, ¬G.Adj a v)).card ^ (k - r) * m.choose k := by
  classical
  have hI_exists : ∀ S : Finset (Fin n), S ∈ U.powersetCard m →
      ∃ I ⊆ S, I.card = k ∧ G.IsIndepSet (I : Set (Fin n)) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨I₀, hI₀S, hI₀k, hI₀⟩ := hU S hS.1 hS.2
    obtain ⟨I, hII₀, hIk⟩ := Finset.exists_subset_card_eq hI₀k
    exact ⟨I, hII₀.trans hI₀S, hIk, hI₀.mono (by exact_mod_cast hII₀)⟩
  choose I hIS hIk hIind using hI_exists
  let I' : Finset (Fin n) → Finset (Fin n) := fun S =>
    if h : S ∈ U.powersetCard m then I S h else ∅
  have hI'_eq : ∀ S (hS : S ∈ U.powersetCard m), I' S = I S hS := by
    intro S hS
    dsimp only [I']
    split_ifs
    rfl
  let indepR : Finset (Finset (Fin n)) :=
    (U.powersetCard r).filter (fun A => G.IsIndepSet (A : Set (Fin n)))
  let C : Finset (Fin n) → Finset (Fin n) := fun A =>
    (U \ A).filter (fun v => ∀ a ∈ A, ¬G.Adj a v)
  have hcount_eq :
      U.card.choose m * k.choose r =
        ∑ A ∈ indepR, ((U.powersetCard m).filter (fun S => A ⊆ I' S)).card := by
    have hL : U.card.choose m * k.choose r =
        ∑ S ∈ U.powersetCard m, ((I' S).powersetCard r).card := by
      rw [← Finset.card_powersetCard m U, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [hI'_eq S hS, Finset.card_powersetCard, hIk S hS]
    rw [hL]
    have hstep :
        ∑ S ∈ U.powersetCard m, ((I' S).powersetCard r).card =
          ∑ S ∈ U.powersetCard m, ∑ A ∈ indepR, if A ⊆ I' S then 1 else 0 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext A
      rw [Finset.mem_powersetCard, Finset.mem_filter, hI'_eq S hS]
      simp only [indepR, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hAI, hAr⟩
        have hAU : A ⊆ U := hAI.trans ((hIS S hS).trans (Finset.mem_powersetCard.mp hS).1)
        exact ⟨⟨⟨hAU, hAr⟩, (hIind S hS).mono (by exact_mod_cast hAI)⟩, hAI⟩
      · rintro ⟨⟨⟨_, hAr⟩, _⟩, hAI⟩
        exact ⟨hAI, hAr⟩
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hfiber_bound : ∀ A ∈ indepR,
      ((U.powersetCard m).filter (fun S => A ⊆ I' S)).card ≤
        (C A).card.choose (k - r) * (U.card - k).choose (m - k) := by
    intro A hA
    have hA' := hA
    simp only [indepR, Finset.mem_filter, Finset.mem_powersetCard] at hA'
    obtain ⟨⟨hAU, hAr⟩, _⟩ := hA'
    let badS := (U.powersetCard m).filter (fun S => A ⊆ I' S)
    have hmaps : ∀ S ∈ badS, I' S \ A ∈ (C A).powersetCard (k - r) := by
      intro S hS
      simp only [badS, Finset.mem_filter] at hS
      obtain ⟨hSm, hAI⟩ := hS
      have hSU := (Finset.mem_powersetCard.mp hSm).1
      rw [hI'_eq S hSm] at hAI ⊢
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro v hv
        rw [Finset.mem_sdiff] at hv
        simp only [C, Finset.mem_filter, Finset.mem_sdiff]
        refine ⟨⟨hSU (hIS S hSm hv.1), hv.2⟩, fun a ha => ?_⟩
        have hav : a ≠ v := fun heq => hv.2 (heq ▸ ha)
        exact (SimpleGraph.isIndepSet_iff G).mp (hIind S hSm) (hAI ha) hv.1 hav
      · rw [Finset.card_sdiff_of_subset hAI, hIk S hSm, hAr]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ B ∈ (C A).powersetCard (k - r),
            (badS.filter (fun S => I' S \ A = B)).card
        ≤ ∑ _B ∈ (C A).powersetCard (k - r), (U.card - k).choose (m - k) := by
          refine Finset.sum_le_sum fun B hB => ?_
          rw [Finset.mem_powersetCard] at hB
          obtain ⟨hBC, hBcard⟩ := hB
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro a ha hba
            have := hBC hba
            simp only [C, Finset.mem_filter, Finset.mem_sdiff] at this
            exact this.1.2 ha
          have hABU : A ∪ B ⊆ U := by
            refine Finset.union_subset hAU ?_
            intro v hv
            have := hBC hv
            simp only [C, Finset.mem_filter, Finset.mem_sdiff] at this
            exact this.1.1
          have hABcard : (A ∪ B).card = k := by
            rw [Finset.card_union_of_disjoint hdisj, hAr, hBcard]
            omega
          have hcard_target : ((U \ (A ∪ B)).powersetCard (m - k)).card =
              (U.card - k).choose (m - k) := by
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hABU, hABcard]
          rw [← hcard_target]
          refine Finset.card_le_card_of_injOn (fun S => S \ (A ∪ B)) ?_ ?_
          · intro S hS
            rw [Finset.mem_coe] at hS ⊢
            simp only [badS, Finset.mem_filter] at hS
            obtain ⟨⟨hSm, hAI⟩, hdiff⟩ := hS
            have hSU := (Finset.mem_powersetCard.mp hSm).1
            have hScard := (Finset.mem_powersetCard.mp hSm).2
            have hIeq : I' S = A ∪ B := by
              rw [← hdiff, Finset.union_sdiff_of_subset hAI]
            have hAB_sub_S : A ∪ B ⊆ S := by
              rw [← hIeq, hI'_eq S hSm]
              exact hIS S hSm
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.sdiff_subset_sdiff hSU subset_rfl, ?_⟩
            rw [Finset.card_sdiff_of_subset hAB_sub_S, hScard, hABcard]
          · intro S₁ hS₁ S₂ hS₂ heq
            rw [Finset.mem_coe] at hS₁ hS₂
            simp only [badS, Finset.mem_filter] at hS₁ hS₂
            have hAB₁ : A ∪ B ⊆ S₁ := by
              have hIeq : I' S₁ = A ∪ B := by
                rw [← hS₁.2, Finset.union_sdiff_of_subset hS₁.1.2]
              rw [← hIeq, hI'_eq S₁ hS₁.1.1]
              exact hIS S₁ hS₁.1.1
            have hAB₂ : A ∪ B ⊆ S₂ := by
              have hIeq : I' S₂ = A ∪ B := by
                rw [← hS₂.2, Finset.union_sdiff_of_subset hS₂.1.2]
              rw [← hIeq, hI'_eq S₂ hS₂.1.1]
              exact hIS S₂ hS₂.1.1
            dsimp only at heq
            rw [← Finset.union_sdiff_of_subset hAB₁, ← Finset.union_sdiff_of_subset hAB₂, heq]
      _ = (C A).card.choose (k - r) * (U.card - k).choose (m - k) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  have hindep_ne : indepR.Nonempty := by
    obtain ⟨S₀, hS₀U, hS₀m⟩ := Finset.exists_subset_card_eq hmU
    have hS₀ : S₀ ∈ U.powersetCard m := Finset.mem_powersetCard.mpr ⟨hS₀U, hS₀m⟩
    obtain ⟨A₀, hA₀I, hA₀r⟩ := Finset.exists_subset_card_eq
      (show r ≤ (I S₀ hS₀).card by rw [hIk S₀ hS₀]; omega)
    refine ⟨A₀, ?_⟩
    simp only [indepR, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨hA₀I.trans ((hIS S₀ hS₀).trans hS₀U), hA₀r⟩,
      (hIind S₀ hS₀).mono (by exact_mod_cast hA₀I)⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image indepR (fun A => (C A).card.choose (k - r))
    hindep_ne
  have hsum_le :
      U.card.choose m * k.choose r ≤
        U.card.choose r * ((C A).card.choose (k - r) * (U.card - k).choose (m - k)) := by
    calc U.card.choose m * k.choose r
        = ∑ X ∈ indepR, ((U.powersetCard m).filter (fun S => X ⊆ I' S)).card := hcount_eq
      _ ≤ ∑ X ∈ indepR, (C X).card.choose (k - r) * (U.card - k).choose (m - k) :=
          Finset.sum_le_sum hfiber_bound
      _ ≤ ∑ _X ∈ indepR, (C A).card.choose (k - r) * (U.card - k).choose (m - k) :=
          Finset.sum_le_sum fun X hX => Nat.mul_le_mul_right _ (hA_max X hX)
      _ = indepR.card * ((C A).card.choose (k - r) * (U.card - k).choose (m - k)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ U.card.choose r * ((C A).card.choose (k - r) * (U.card - k).choose (m - k)) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [← Finset.card_powersetCard r U]
          exact Finset.card_filter_le _ _
  have hstep1 :
      U.card.choose r * (U.card - r).choose (k - r) * (U.card - k).choose (m - k) ≤
        U.card.choose r * (C A).card.choose (k - r) * (U.card - k).choose (m - k) * m.choose k := by
    rw [← choose_identity (le_of_lt hrk) hkm hmU]
    calc U.card.choose m * k.choose r * m.choose k
        ≤ U.card.choose r * ((C A).card.choose (k - r) * (U.card - k).choose (m - k)) *
            m.choose k := Nat.mul_le_mul_right _ hsum_le
      _ = U.card.choose r * (C A).card.choose (k - r) * (U.card - k).choose (m - k) *
            m.choose k := by ring
  have hpos1 : 0 < U.card.choose r := Nat.choose_pos (by omega)
  have hpos2 : 0 < (U.card - k).choose (m - k) := Nat.choose_pos (by omega)
  have hstep2 : (U.card - r).choose (k - r) ≤ (C A).card.choose (k - r) * m.choose k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hpos1 hpos2)
    calc (U.card - r).choose (k - r) * (U.card.choose r * (U.card - k).choose (m - k))
        = U.card.choose r * (U.card - r).choose (k - r) * (U.card - k).choose (m - k) := by ring
      _ ≤ U.card.choose r * (C A).card.choose (k - r) * (U.card - k).choose (m - k) *
            m.choose k := hstep1
      _ = (C A).card.choose (k - r) * m.choose k *
            (U.card.choose r * (U.card - k).choose (m - k)) := by ring
  have hA' := hA_mem
  simp only [indepR, Finset.mem_filter, Finset.mem_powersetCard] at hA'
  obtain ⟨⟨hAU, hAr⟩, hAind⟩ := hA'
  have hCA_le : (C A).card ≤ U.card - r := by
    calc (C A).card ≤ (U \ A).card := Finset.card_filter_le _ _
      _ = U.card - r := by rw [Finset.card_sdiff_of_subset hAU, hAr]
  have hpos3 : 0 < (U.card - r).choose (k - r) := Nat.choose_pos (by omega)
  have hstep3 : (U.card - r) ^ (k - r) ≤ (C A).card ^ (k - r) * m.choose k := by
    apply Nat.le_of_mul_le_mul_left _ hpos3
    calc (U.card - r).choose (k - r) * (U.card - r) ^ (k - r)
        ≤ (C A).card.choose (k - r) * m.choose k * (U.card - r) ^ (k - r) :=
          Nat.mul_le_mul_right _ hstep2
      _ = ((C A).card.choose (k - r) * (U.card - r) ^ (k - r)) * m.choose k := by ring
      _ ≤ ((C A).card ^ (k - r) * (U.card - r).choose (k - r)) * m.choose k :=
          Nat.mul_le_mul_right _ (choose_mul_pow_le hCA_le)
      _ = (U.card - r).choose (k - r) * ((C A).card ^ (k - r) * m.choose k) := by ring
  exact ⟨A, hAU, hAr, hAind, hstep3⟩

private lemma exists_indep_iterated {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k m : ℕ} (hk : 4 ≤ k) (hkm : 2 * k ≤ m) (L : ℕ) :
    ∀ U : Finset (Fin n),
      (∀ S ⊆ U, S.card = m → ∃ I ⊆ S, k ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n))) →
      (m : ℝ) * (2 * (Real.exp 1 * m / k) ^ 2) ^ L ≤ (U.card : ℝ) →
      ∃ I ⊆ U, I.card = L * (k / 2) ∧ G.IsIndepSet (I : Set (Fin n)) := by
  let D : ℝ := 2 * (Real.exp 1 * m / k) ^ 2
  have hDge1 : 1 ≤ D := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 * m / k := by
      have hkpos : (0 : ℝ) < k := by positivity
      rw [one_le_div hkpos]
      have hexp : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hmk : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
      nlinarith
    dsimp [D]
    nlinarith
  induction L with
  | zero =>
    intro U _ _
    exact ⟨∅, Finset.empty_subset U, by simp, by simp⟩
  | succ L ih =>
    intro U hU hcard
    have hmU_real : (m : ℝ) ≤ (U.card : ℝ) := by
      have hDL : (1 : ℝ) ≤ D ^ (L + 1) := one_le_pow₀ hDge1
      nlinarith [show (0 : ℝ) ≤ m by positivity]
    have hmU : m ≤ U.card := by exact_mod_cast hmU_real
    let r := k / 2
    have hr1 : 1 ≤ r := by omega
    have hrk : r < k := by omega
    obtain ⟨A, hAU, hAr, hAind, hpow⟩ :=
      exists_indep_large_common_nonNbr G U hr1 hrk (by omega) hmU hU
    let C := (U \ A).filter (fun v => ∀ a ∈ A, ¬G.Adj a v)
    have hchoose : (m.choose k : ℝ) ≤ ((Real.exp 1 * m / k) ^ 2) ^ (k - r) := by
      have hbase : (1 : ℝ) ≤ Real.exp 1 * m / k := by
        have hkpos : (0 : ℝ) < k := by positivity
        rw [one_le_div hkpos]
        have hexp : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hmk : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
        nlinarith
      calc (m.choose k : ℝ)
          ≤ (Real.exp 1 * m / k) ^ k := choose_le_exp_div_pow m (by omega)
        _ ≤ (Real.exp 1 * m / k) ^ (2 * (k - r)) :=
            pow_le_pow_right₀ hbase (by omega)
        _ = ((Real.exp 1 * m / k) ^ 2) ^ (k - r) := by rw [pow_mul]
    have hpow_real : ((U.card - r : ℕ) : ℝ) ^ (k - r) ≤
        ((C.card : ℝ) * (Real.exp 1 * m / k) ^ 2) ^ (k - r) := by
      rw [mul_pow]
      have hpow' : ((U.card - r : ℕ) : ℝ) ^ (k - r) ≤
          (C.card : ℝ) ^ (k - r) * (m.choose k : ℝ) := by
        exact_mod_cast hpow
      calc ((U.card - r : ℕ) : ℝ) ^ (k - r)
          ≤ (C.card : ℝ) ^ (k - r) * (m.choose k : ℝ) := hpow'
        _ ≤ (C.card : ℝ) ^ (k - r) * ((Real.exp 1 * m / k) ^ 2) ^ (k - r) := by gcongr
    have hlin : ((U.card - r : ℕ) : ℝ) ≤ (C.card : ℝ) * (Real.exp 1 * m / k) ^ 2 :=
      le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_real
    have hhalf : (U.card : ℝ) / 2 ≤ ((U.card - r : ℕ) : ℝ) := by
      have h2r : 2 * r ≤ U.card := by omega
      have hcast : ((U.card - r : ℕ) : ℝ) = (U.card : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hcast]
      have : (2 : ℝ) * r ≤ U.card := by exact_mod_cast h2r
      linarith
    have hCD : (U.card : ℝ) ≤ (C.card : ℝ) * D := by
      dsimp [D]
      linarith
    have hCcard : (m : ℝ) * D ^ L ≤ (C.card : ℝ) := by
      have hDpos : 0 < D := by linarith
      have : (m : ℝ) * D ^ L * D ≤ (C.card : ℝ) * D := by
        calc (m : ℝ) * D ^ L * D = (m : ℝ) * D ^ (L + 1) := by rw [pow_succ]; ring
          _ ≤ (U.card : ℝ) := hcard
          _ ≤ (C.card : ℝ) * D := hCD
      exact le_of_mul_le_mul_right this hDpos
    have hCU : C ⊆ U := by
      intro v hv
      simp only [C, Finset.mem_filter, Finset.mem_sdiff] at hv
      exact hv.1.1
    obtain ⟨I', hI'C, hI'card, hI'ind⟩ := ih C (fun S hSC => hU S (hSC.trans hCU)) hCcard
    have hdisj : Disjoint A I' := by
      rw [Finset.disjoint_left]
      intro a ha haI'
      have := hI'C haI'
      simp only [C, Finset.mem_filter, Finset.mem_sdiff] at this
      exact this.1.2 ha
    refine ⟨A ∪ I', Finset.union_subset hAU (hI'C.trans hCU), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hAr, hI'card]
      ring
    · rw [SimpleGraph.isIndepSet_iff]
      intro u hu v hv huv
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
      rcases hu with huA | huI <;> rcases hv with hvA | hvI
      · exact (SimpleGraph.isIndepSet_iff G).mp hAind huA hvA huv
      · have := hI'C hvI
        simp only [C, Finset.mem_filter] at this
        exact this.2 u huA
      · have := hI'C huI
        simp only [C, Finset.mem_filter] at this
        exact fun hadj => this.2 v hvA hadj.symm
      · exact (SimpleGraph.isIndepSet_iff G).mp hI'ind huI hvI huv

private lemma exists_clique_bounded_set {n q : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ)
    (hstep : ∀ U : Finset (Fin n), n - t * q ≤ U.card →
      ∃ I ⊆ U, I.card = q ∧ G.IsIndepSet (I : Set (Fin n))) :
    ∃ S : Finset (Fin n), S.card = t * q ∧
      ∀ C ⊆ S, G.IsClique (C : Set (Fin n)) → C.card ≤ t := by
  classical
  induction t with
  | zero =>
    refine ⟨∅, by simp, fun C hC _ => ?_⟩
    simp [Finset.subset_empty.mp hC]
  | succ t ih =>
    have hstep' : ∀ U : Finset (Fin n), n - t * q ≤ U.card →
        ∃ I ⊆ U, I.card = q ∧ G.IsIndepSet (I : Set (Fin n)) := fun U hU =>
      hstep U (le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right q (Nat.le_succ t)) n) hU)
    obtain ⟨S, hScard, hSclq⟩ := ih hstep'
    let U := Finset.univ \ S
    have hUcard : n - (t + 1) * q ≤ U.card := by
      have : U.card = n - t * q := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hScard]
      rw [this]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right q (Nat.le_succ t)) n
    obtain ⟨I, hIU, hIcard, hIind⟩ := hstep U hUcard
    have hdisj : Disjoint S I := by
      rw [Finset.disjoint_left]
      intro v hvS hvI
      have := hIU hvI
      simp only [U, Finset.mem_sdiff] at this
      exact this.2 hvS
    refine ⟨S ∪ I, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hScard, hIcard]
      ring
    · intro C hC hCclq
      have hsplit : C ⊆ (C ∩ S) ∪ (C ∩ I) := by
        intro v hv
        rcases Finset.mem_union.mp (hC hv) with hvS | hvI
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvI⟩)
      have h1 : (C ∩ S).card ≤ t :=
        hSclq (C ∩ S) Finset.inter_subset_right
          (hCclq.subset (by exact_mod_cast Finset.inter_subset_left))
      have h2 : (C ∩ I).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu v hv
        by_contra huv
        have hu' := Finset.mem_inter.mp hu
        have hv' := Finset.mem_inter.mp hv
        have hadj : G.Adj u v := hCclq hu'.1 hv'.1 huv
        have hnadj : ¬G.Adj u v := (SimpleGraph.isIndepSet_iff G).mp hIind hu'.2 hv'.2 huv
        exact hnadj hadj
      calc C.card ≤ ((C ∩ S) ∪ (C ∩ I)).card := Finset.card_le_card hsplit
        _ ≤ (C ∩ S).card + (C ∩ I).card := Finset.card_union_le _ _
        _ ≤ t + 1 := by omega

private lemma eventually_log_le_rpow {r : ℝ} (hr : 0 < r) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ C * x ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound hC
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have h1 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h2 : 0 ≤ x ^ r := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at hx
  exact hx

/--
Alon and Sudakov [AlSu07] proved that there is no such graph with
$$g(n)=\frac{c}{\log\log n}(\log n)^3$$
for some constant $c>0$.

Here `log` is the natural logarithm, as in [AlSu07], and the statement is for all large `n`.
-/
theorem erdos_805.variants.alon_sudakov :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ¬ ∃ G : SimpleGraph (Fin n),
      IsLocallyRamsey G ⌊c * Real.log n ^ 3 / Real.log (Real.log n)⌋₊ ⌈Real.log n⌉₊ := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  have hlog_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_ev_x : ∀ᶠ x : ℝ in atTop,
      1000 ≤ x ∧
      10 ≤ Real.log x ∧
      Real.log x ≤ x / 100 ∧
      x ^ 4 ≤ Real.exp x / 4 := by
    have h1 : ∀ᶠ x : ℝ in atTop, 1000 ≤ x := eventually_ge_atTop 1000
    have h2 : ∀ᶠ x : ℝ in atTop, 10 ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 10)
    have h3 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (1 / 100 : ℝ) * x ^ (1 : ℝ) :=
      eventually_log_le_rpow (by norm_num) (1 / 100) (by norm_num)
    have h4 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (1 / 8 : ℝ) * x ^ (1 : ℝ) :=
      eventually_log_le_rpow (by norm_num) (1 / 8) (by norm_num)
    have h5 : ∀ᶠ x : ℝ in atTop, x ^ 4 ≤ Real.exp x / 4 := by
      filter_upwards [h1, h4] with x hx1 hx4
      rw [Real.rpow_one] at hx4
      have hxpos : 0 < x := by linarith
      have hlog4 : Real.log (4 * x ^ 4) ≤ x := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        have hlog4_le : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have h := Real.add_one_le_exp (1 : ℝ)
            have hsq : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by nlinarith
            rw [← Real.exp_nat_mul] at hsq
            norm_num at hsq ⊢
            linarith
          calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
            _ = 2 := Real.log_exp 2
        linarith
      have hexp := Real.exp_le_exp.mpr hlog4
      rw [Real.exp_log (by positivity)] at hexp
      linarith
    filter_upwards [h1, h2, h3, h5] with x h1 h2 h3 h5
    rw [Real.rpow_one] at h3
    exact ⟨h1, h2, by linarith, h5⟩
  filter_upwards [hlog_nat.eventually h_ev_x] with n ⟨hx1000, hlogx10, hlogx_ub, hexpx⟩
  rintro ⟨G, hG⟩
  classical
  set x : ℝ := Real.log (n : ℝ)
  set m : ℕ := ⌊(1 / 100 : ℝ) * x ^ 3 / Real.log x⌋₊
  set k : ℕ := ⌈x⌉₊
  have hxpos : 0 < x := by linarith
  have hlogxpos : 0 < Real.log x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h
    push Not at h
    have hn0 : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg n)
    have : x = 0 := by simp [x, hn0]
    linarith
  have hexpx_eq : Real.exp x = (n : ℝ) := Real.exp_log hn_pos
  have hk_ge : x ≤ (k : ℝ) := Nat.le_ceil x
  have hk_le : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk4 : 4 ≤ k := by
    have : (4 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hm_le : (m : ℝ) ≤ (1 / 100 : ℝ) * x ^ 3 / Real.log x :=
    Nat.floor_le (by positivity)
  have hm_gt : (1 / 100 : ℝ) * x ^ 3 / Real.log x - 1 < (m : ℝ) :=
    Nat.sub_one_lt_floor _
  have h2km : 2 * k ≤ m := by
    have h1 : (2 * k : ℝ) ≤ (1 / 100 : ℝ) * x ^ 3 / Real.log x - 1 := by
      have hdiv : x ^ 2 ≤ x ^ 3 / (100 * Real.log x) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have : (1 / 100 : ℝ) * x ^ 3 / Real.log x = x ^ 3 / (100 * Real.log x) := by ring
      rw [this]
      nlinarith
    have : (2 * k : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  let L : ℕ := ⌊x / (6 * Real.log x)⌋₊
  have hL_le : (L : ℝ) ≤ x / (6 * Real.log x) := Nat.floor_le (by positivity)
  have hL_gt : x / (6 * Real.log x) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
  have hL_ge : x / (7 * Real.log x) ≤ (L : ℝ) := by
    have hdiff : 1 ≤ x / (6 * Real.log x) - x / (7 * Real.log x) := by
      have hEq : x / (6 * Real.log x) - x / (7 * Real.log x) = x / (42 * Real.log x) := by
        field_simp
        ring
      rw [hEq, one_le_div (by positivity)]
      linarith
    linarith
  let D : ℝ := 2 * (Real.exp 1 * m / k) ^ 2
  have he_le : Real.exp 1 ≤ 4 := exp_one_le_four
  have hD_le : D ≤ x ^ 5 := by
    have hemk : Real.exp 1 * m / k ≤ x ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (m : ℝ) ≤ x ^ 3 / 100 := by
        have : (1 / 100 : ℝ) * x ^ 3 / Real.log x ≤ (1 / 100 : ℝ) * x ^ 3 / 1 := by
          gcongr; linarith
        linarith
      have hx3pos : 0 ≤ x ^ 3 := by positivity
      nlinarith
    have h1 : (Real.exp 1 * m / k) ^ 2 ≤ (x ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hemk 2
    dsimp [D]
    nlinarith
  have hmDL : (m : ℝ) * D ^ L ≤ (n : ℝ) / 2 := by
    have hm_le_x3 : (m : ℝ) ≤ x ^ 3 := by
      have hx3pos : 0 ≤ x ^ 3 := by positivity
      have : (1 / 100 : ℝ) * x ^ 3 / Real.log x ≤ x ^ 3 := by
        rw [div_le_iff₀ hlogxpos]
        nlinarith
      linarith
    have hDpos : 0 < D := by
      have hmpos : (0 : ℝ) < m := by
        have : (2 * k : ℝ) ≤ m := by exact_mod_cast h2km
        linarith
      dsimp [D]
      positivity
    have hlog_bound : Real.log ((m : ℝ) * D ^ L) ≤ Real.log ((n : ℝ) / 2) := by
      have hmpos : (0 : ℝ) < m := by
        have : (2 * k : ℝ) ≤ m := by exact_mod_cast h2km
        linarith
      rw [Real.log_mul (ne_of_gt hmpos) (ne_of_gt (pow_pos hDpos L)),
        Real.log_pow, Real.log_div (ne_of_gt hn_pos) (by norm_num)]
      have hlogm : Real.log (m : ℝ) ≤ 3 * Real.log x := by
        calc Real.log (m : ℝ) ≤ Real.log (x ^ 3) := Real.log_le_log hmpos hm_le_x3
          _ = 3 * Real.log x := by rw [Real.log_pow]; ring
      have hlogD : Real.log D ≤ 5 * Real.log x := by
        calc Real.log D ≤ Real.log (x ^ 5) := Real.log_le_log hDpos hD_le
          _ = 5 * Real.log x := by rw [Real.log_pow]; ring
      have hLlogD : (L : ℝ) * Real.log D ≤ 5 / 6 * x := by
        calc (L : ℝ) * Real.log D ≤ (x / (6 * Real.log x)) * (5 * Real.log x) := by
              have hDge1 : 1 ≤ D := by
                have h1 : (1 : ℝ) ≤ Real.exp 1 * m / k := by
                  rw [one_le_div (by positivity)]
                  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                  have hmk : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
                  nlinarith
                dsimp [D]
                nlinarith
              exact mul_le_mul hL_le hlogD (Real.log_nonneg hDge1) (by positivity)
          _ = 5 / 6 * x := by field_simp
      have hlog2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
          _ = 1 := Real.log_exp 1
      change Real.log (m : ℝ) + (L : ℝ) * Real.log D ≤ x - Real.log 2
      linarith
    have hmpos : (0 : ℝ) < m := by
      have : (2 * k : ℝ) ≤ m := by exact_mod_cast h2km
      linarith
    exact (Real.log_le_log_iff (mul_pos hmpos (pow_pos hDpos L)) (by positivity)).mp hlog_bound
  let q := L * (k / 2)
  have hkq_le : (((k - 1) * q : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have hL_le_x : (L : ℝ) ≤ x := by
      have : x / (6 * Real.log x) ≤ x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hr_le : ((k / 2 : ℕ) : ℝ) ≤ x := by
      have h2 : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      have : (2 : ℝ) * (k / 2 : ℕ) ≤ k := by exact_mod_cast h2
      linarith
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ x := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      linarith
    have hprod : ((k - 1 : ℕ) : ℝ) * ((L : ℝ) * ((k / 2 : ℕ) : ℝ)) ≤ x ^ 3 := by
      calc ((k - 1 : ℕ) : ℝ) * ((L : ℝ) * ((k / 2 : ℕ) : ℝ))
          ≤ x * (x * x) := by gcongr
        _ = x ^ 3 := by ring
    have hx3_le : x ^ 3 ≤ (n : ℝ) / 2 := by
      rw [← hexpx_eq]
      nlinarith
    have hcast : (((k - 1) * q : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) * ((L : ℝ) * ((k / 2 : ℕ) : ℝ)) := by
      dsimp [q]
      push_cast
      ring
    linarith
  have hstep : ∀ U : Finset (Fin n), n - (k - 1) * q ≤ U.card →
      ∃ I ⊆ U, I.card = q ∧ G.IsIndepSet (I : Set (Fin n)) := by
    intro U hUcard
    have hUreal : (m : ℝ) * D ^ L ≤ (U.card : ℝ) := by
      have hkq_le_n : (k - 1) * q ≤ n := by
        have : (((k - 1) * q : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      have h1 : (n : ℝ) - (((k - 1) * q : ℕ) : ℝ) ≤ (U.card : ℝ) := by
        rw [← Nat.cast_sub hkq_le_n]
        exact_mod_cast hUcard
      linarith
    exact exists_indep_iterated G hk4 h2km L U
      (fun S _ hSm => (hG S hSm).2) hUreal
  obtain ⟨S, hScard, hSclq⟩ := exists_clique_bounded_set G (k - 1) hstep
  have hm_le_S : m ≤ S.card := by
    rw [hScard]
    have hk1_ge : (0.99 : ℝ) * x ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      linarith
    have hr_ge : (0.49 : ℝ) * x ≤ ((k / 2 : ℕ) : ℝ) := by
      have hdiv : k - 1 ≤ 2 * (k / 2) := by omega
      have hdiv' : ((k - 1 : ℕ) : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
      linarith
    have hprod_ge : (1 / 100 : ℝ) * x ^ 3 / Real.log x ≤
        ((k - 1 : ℕ) : ℝ) * ((L : ℝ) * ((k / 2 : ℕ) : ℝ)) := by
      have h1 : (0.99 : ℝ) * x * (x / (7 * Real.log x) * (0.49 * x)) ≤
          ((k - 1 : ℕ) : ℝ) * ((L : ℝ) * ((k / 2 : ℕ) : ℝ)) := by
        gcongr
      have h2 : (1 / 100 : ℝ) * x ^ 3 / Real.log x ≤
          (0.99 : ℝ) * x * (x / (7 * Real.log x) * (0.49 * x)) := by
        have hEq : (0.99 : ℝ) * x * (x / (7 * Real.log x) * (0.49 * x)) =
            (0.99 * 0.49 / 7 : ℝ) * (x ^ 3 / Real.log x) := by ring
        have hEq2 : (1 / 100 : ℝ) * x ^ 3 / Real.log x =
            (1 / 100 : ℝ) * (x ^ 3 / Real.log x) := by ring
        rw [hEq, hEq2]
        have : (0 : ℝ) ≤ x ^ 3 / Real.log x := by positivity
        nlinarith
      linarith
    have : (m : ℝ) ≤ (((k - 1) * q : ℕ) : ℝ) := by
      have hcast : (((k - 1) * q : ℕ) : ℝ) =
          ((k - 1 : ℕ) : ℝ) * ((L : ℝ) * ((k / 2 : ℕ) : ℝ)) := by
        dsimp [q]; push_cast; ring
      linarith
    exact_mod_cast this
  obtain ⟨S', hS'S, hS'm⟩ := Finset.exists_subset_card_eq hm_le_S
  obtain ⟨C, hCS', hCk, hCclq⟩ := (hG S' hS'm).1
  have hCle := hSclq C (hCS'.trans hS'S) hCclq
  omega

/-! ### Part 2A: Turán's theorem and the Scrambling Lemma -/

private lemma turan_indep {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∀ k : ℕ, ∀ C : Finset V, C.card ≤ k →
      ∃ I ⊆ C, H.IsIndepSet (I : Set V) ∧
        C.card ^ 2 ≤ I.card * (∑ v ∈ C, (C.filter (fun w => H.Adj v w)).card + C.card) := by
  intro k
  induction k with
  | zero =>
    intro C hC
    have hCe : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hC)
    subst hCe
    exact ⟨∅, subset_rfl, by simp, by simp⟩
  | succ k ih =>
    intro C hCk
    by_cases hCe : C = ∅
    · subst hCe
      exact ⟨∅, subset_rfl, by simp, by simp⟩
    · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCe
      let deg : V → ℕ := fun u => (C.filter (fun w => H.Adj u w)).card
      obtain ⟨v, hvC, hv_min⟩ := Finset.exists_min_image C deg hCne
      let M : Finset V := insert v (C.filter (fun w => H.Adj v w))
      let C' : Finset V := C \ M
      have hv_not_nbr : v ∉ C.filter (fun w => H.Adj v w) := by
        simp
      have hMC : M ⊆ C := by
        intro u hu
        simp only [M, Finset.mem_insert, Finset.mem_filter] at hu
        rcases hu with rfl | ⟨huC, _⟩
        · exact hvC
        · exact huC
      have hMcard : M.card = deg v + 1 := by
        simp [M, deg, hv_not_nbr]
      have hC'card : C'.card + M.card = C.card := by
        rw [Finset.card_sdiff_of_subset hMC]
        have := Finset.card_le_card hMC
        omega
      have hC'le : C'.card ≤ k := by omega
      obtain ⟨I', hI'C', hI'ind, hI'turan⟩ := ih C' hC'le
      have hv_not_C' : v ∉ C' := by
        simp [C', M]
      have hv_not_I' : v ∉ I' := fun h => hv_not_C' (hI'C' h)
      let I : Finset V := insert v I'
      have hIC : I ⊆ C := Finset.insert_subset hvC (hI'C'.trans Finset.sdiff_subset)
      have hIind : H.IsIndepSet (I : Set V) := by
        rw [SimpleGraph.isIndepSet_iff]
        intro a ha b hb hab
        simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · exact (hab rfl).elim
        · have hbC' := hI'C' hb'
          simp only [C', M, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter] at hbC'
          intro hadj
          exact hbC'.2 (Or.inr ⟨hbC'.1, hadj⟩)
        · have haC' := hI'C' ha'
          simp only [C', M, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter] at haC'
          intro hadj
          exact haC'.2 (Or.inr ⟨haC'.1, hadj.symm⟩)
        · exact (SimpleGraph.isIndepSet_iff H).mp hI'ind ha' hb' hab
      have hsum_drop :
          ∑ u ∈ C', (C'.filter (fun w => H.Adj u w)).card + (deg v + 1) * deg v ≤
            ∑ u ∈ C, deg u := by
        have hpart : ∑ u ∈ C, deg u = ∑ u ∈ C', deg u + ∑ u ∈ M, deg u := by
          have hunion : C' ∪ M = C := Finset.sdiff_union_of_subset hMC
          have hdisj : Disjoint C' M := Finset.sdiff_disjoint
          rw [← hunion, Finset.sum_union hdisj]
        rw [hpart]
        have h1 : ∑ u ∈ C', (C'.filter (fun w => H.Adj u w)).card ≤ ∑ u ∈ C', deg u := by
          refine Finset.sum_le_sum fun u _ => Finset.card_le_card ?_
          exact Finset.filter_subset_filter _ Finset.sdiff_subset
        have h2 : (deg v + 1) * deg v ≤ ∑ u ∈ M, deg u := by
          calc (deg v + 1) * deg v = M.card * deg v := by rw [hMcard]
            _ = ∑ _u ∈ M, deg v := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ M, deg u := Finset.sum_le_sum fun u hu => hv_min u (hMC hu)
        omega
      refine ⟨I, hIC, hIind, ?_⟩
      have hIcard : I.card = I'.card + 1 := Finset.card_insert_of_notMem hv_not_I'
      set a := I'.card
      set b := ∑ u ∈ C', (C'.filter (fun w => H.Adj u w)).card + C'.card
      set x := C'.card
      set y := deg v + 1
      have hCeq : C.card = x + y := by omega
      have hBge : b + y ^ 2 ≤ ∑ v ∈ C, (C.filter (fun w => H.Adj v w)).card + (x + y) := by
        have hsq : y ^ 2 = (deg v + 1) * deg v + y := by dsimp [y]; ring
        have h1 : b + y ^ 2 = (∑ u ∈ C', (C'.filter (fun w => H.Adj u w)).card +
            (deg v + 1) * deg v) + (x + y) := by
          dsimp only [b, x]
          linarith
        rw [h1]
        exact Nat.add_le_add_right hsum_drop (x + y)
      have halg : (x + y) ^ 2 ≤ (a + 1) * (b + y ^ 2) := by
        by_cases ha0 : a = 0
        · have hx0 : x = 0 := by
            rw [ha0, zero_mul] at hI'turan
            exact Nat.eq_zero_of_le_zero (by nlinarith)
          rw [ha0, hx0]
          nlinarith
        · have hpos : 0 < a := Nat.pos_of_ne_zero ha0
          have hmul : a * (x + y) ^ 2 ≤ a * ((a + 1) * (b + y ^ 2)) := by
            zify
            have hI'turanZ : (x : ℤ) ^ 2 ≤ (a : ℤ) * (b : ℤ) := by exact_mod_cast hI'turan
            nlinarith [sq_nonneg ((a : ℤ) * y - x)]
          exact Nat.le_of_mul_le_mul_left hmul hpos
      rw [hCeq, hIcard]
      exact halg.trans (Nat.mul_le_mul_left _ hBge)

private abbrev EdgePair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private lemma card_edgePairs_in (n : ℕ) (Q : Finset (Fin n)) :
    2 * (Finset.univ.filter (fun e : EdgePair n => e.1.1 ∈ Q ∧ e.1.2 ∈ Q)).card =
      Q.card * (Q.card - 1) := by
  let Slt := (Q ×ˢ Q).filter (fun p => p.1 < p.2)
  let Sgt := (Q ×ˢ Q).filter (fun p => p.2 < p.1)
  let Sne := (Q ×ˢ Q).filter (fun p => p.1 ≠ p.2)
  let Seq := (Q ×ˢ Q).filter (fun p => p.1 = p.2)
  have hbij : (Finset.univ.filter (fun e : EdgePair n => e.1.1 ∈ Q ∧ e.1.2 ∈ Q)).card =
      Slt.card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [Slt, Finset.mem_filter, Finset.mem_product]
      exact ⟨he, e.2⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro p hp
      simp only [Slt, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨⟨p, hp.2⟩, ?_, rfl⟩
      simp [hp.1]
  have hswap : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      simp only [Sgt, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Slt, Finset.mem_filter, Finset.mem_product, Prod.swap]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hdisj1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hunion1 : Slt ∪ Sgt = Sne := by
    ext p
    simp only [Slt, Sgt, Sne, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩)
      · exact ⟨h, ne_of_lt hlt⟩
      · exact ⟨h, ne_of_gt hgt⟩
    · rintro ⟨h, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hdisj2 : Disjoint Sne Seq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Sne, Seq, Finset.mem_filter] at h1 h2
    exact h1.2 h2.2
  have hunion2 : Sne ∪ Seq = Q ×ˢ Q := by
    ext p
    simp only [Sne, Seq, Finset.mem_union, Finset.mem_filter]
    by_cases h : p.1 = p.2 <;> simp [h]
  have hSeq : Seq.card = Q.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Seq, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ h1 p₂ h2 heq
      simp only [Seq, Finset.mem_filter] at h1 h2
      exact Prod.ext heq (by rw [← h1.2, ← h2.2, heq])
    · intro a ha
      refine ⟨(a, a), ?_, rfl⟩
      simp [Seq, ha]
  have htot : 2 * Slt.card + Q.card = Q.card * Q.card := by
    calc 2 * Slt.card + Q.card
        = Slt.card + Sgt.card + Seq.card := by rw [hswap, hSeq]; ring
      _ = (Slt ∪ Sgt).card + Seq.card := by rw [Finset.card_union_of_disjoint hdisj1]
      _ = (Sne ∪ Seq).card := by rw [hunion1, Finset.card_union_of_disjoint hdisj2]
      _ = (Q ×ˢ Q).card := by rw [hunion2]
      _ = Q.card * Q.card := Finset.card_product Q Q
  rw [hbij]
  cases hQ : Q.card with
  | zero => simp [hQ] at htot ⊢; omega
  | succ m =>
    rw [hQ] at htot
    simp only [Nat.add_sub_cancel]
    nlinarith

private lemma sum_deg_eq_two_mul_edgePairs {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (C : Finset (Fin n)) :
    ∑ v ∈ C, (C.filter (fun w => H.Adj v w)).card =
      2 * (Finset.univ.filter (fun e : EdgePair n =>
        e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ H.Adj e.1.1 e.1.2)).card := by
  let S := (C ×ˢ C).filter (fun p => H.Adj p.1 p.2)
  let Slt := (C ×ˢ C).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)
  let Sgt := (C ×ˢ C).filter (fun p => p.2 < p.1 ∧ H.Adj p.1 p.2)
  have hsum : ∑ v ∈ C, (C.filter (fun w => H.Adj v w)).card = S.card := by
    have : S = C.biUnion (fun v => (C.filter (fun w => H.Adj v w)).map
        ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨v, w⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨hv, hw⟩, hadj⟩
        exact ⟨v, hv, w, ⟨hw, hadj⟩, rfl⟩
      · rintro ⟨v', hv', w', ⟨hw', hadj⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨hv', hw'⟩, hadj⟩
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => (Finset.card_map _).symm
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, heq⟩ := h2
      exact hne (Prod.mk.inj heq).1.symm
  have hbij : (Finset.univ.filter (fun e : EdgePair n =>
      e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ H.Adj e.1.1 e.1.2)).card = Slt.card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [Slt, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨he.1, he.2.1⟩, e.2, he.2.2⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro p hp
      simp only [Slt, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨⟨p, hp.2.1⟩, ?_, rfl⟩
      simp [hp.1.1, hp.1.2, hp.2.2]
  have hswap : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      simp only [Sgt, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Slt, Finset.mem_filter, Finset.mem_product, Prod.swap]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2.1 h2.2.1
  have hunion : Slt ∪ Sgt = S := by
    ext p
    simp only [Slt, Sgt, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _, hadj⟩ | ⟨h, _, hadj⟩) <;> exact ⟨h, hadj⟩
    · rintro ⟨h, hadj⟩
      rcases lt_or_gt_of_ne (H.ne_of_adj hadj) with hlt | hgt
      · exact Or.inl ⟨h, hlt, hadj⟩
      · exact Or.inr ⟨h, hgt, hadj⟩
  rw [hsum, hbij, ← hunion, Finset.card_union_of_disjoint hdisj, hswap]
  ring

private def scrambledGraph {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ω : EdgePair n → Fin d) (hd : 0 < d) : SimpleGraph (Fin n) where
  Adj u v :=
    if h1 : u < v then xor (decide (G.Adj u v)) (decide (ω ⟨(u, v), h1⟩ = ⟨0, hd⟩))
    else if h2 : v < u then xor (decide (G.Adj v u)) (decide (ω ⟨(v, u), h2⟩ = ⟨0, hd⟩))
    else false
  symm := ⟨fun u v h => by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have h1 : ¬(v < u) := lt_asymm hlt
      simpa [hlt, h1] using h
    · simp at h
    · have h1 : ¬(u < v) := lt_asymm hgt
      simpa [hgt, h1] using h⟩
  loopless := ⟨fun u h => by simp at h⟩

private lemma scrambledGraph_adj_of_lt {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ω : EdgePair n → Fin d) (hd : 0 < d) {u v : Fin n} (huv : u < v) :
    (scrambledGraph G ω hd).Adj u v ↔
      (xor (decide (G.Adj u v)) (decide (ω ⟨(u, v), huv⟩ = ⟨0, hd⟩)) = true) := by
  simp [scrambledGraph, huv]

private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hinv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hinv] at h1
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
    mul_le_mul_of_nonneg_right h1 hpos.le
  rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
  linarith

private lemma hd10_pos {R : ℕ} (hR : 1 ≤ R) : 0 < 10 * R := by omega

open Classical in
private noncomputable def badQSet {n R : ℕ} (hR : 1 ≤ R)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (EdgePair n → Fin (10 * R)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard (50 * R * (Nat.log 2 n + 1))).biUnion fun Q =>
    Finset.univ.filter (fun ω : EdgePair n → Fin (10 * R) =>
      (scrambledGraph G ω (hd10_pos hR)).IsClique (Q : Set (Fin n)) ∨
      (scrambledGraph G ω (hd10_pos hR)).IsIndepSet (Q : Set (Fin n)))

open Classical in
private noncomputable def badCSet (n R : ℕ) (hR : 1 ≤ R) : Finset (EdgePair n → Fin (10 * R)) :=
  let Ln := Nat.log 2 n + 1
  let r := 100 * R * Ln
  let T := 40 * Ln * r + 1
  ((Finset.univ : Finset (Fin n)).powersetCard r).biUnion fun C =>
    Finset.univ.filter (fun ω : EdgePair n → Fin (10 * R) =>
      T ≤ (Finset.univ.filter (fun e : EdgePair n =>
        e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd10_pos hR⟩)).card)

private lemma scrambling_badQ_lt {n R : ℕ} (hn : 4 ≤ n) (hR : 1 ≤ R)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((badQSet hR G).card : ℝ) < (Fintype.card (EdgePair n → Fin (10 * R)) : ℝ) / 2 := by
  classical
  let Ln := Nat.log 2 n + 1
  let q := 50 * R * Ln
  let d := 10 * R
  let hd_pos : 0 < d := hd10_pos hR
  have hLn3 : 3 ≤ Ln := by
    have h4 : 2 ^ 2 ≤ n := by omega
    have := Nat.le_log_of_pow_le (by norm_num) h4
    omega
  have hn_lt_pow : n < 2 ^ Ln := Nat.lt_pow_succ_log_self (by norm_num) n
  have hd_ge : 10 ≤ d := by omega
  let Ω := EdgePair n → Fin d
  have hbadQ_single : ∀ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
      ((Finset.univ.filter (fun ω : Ω =>
          (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n)) ∨
          (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n)))).card : ℝ) ≤
        2 * Real.exp (-2 * (q : ℝ) * Ln) * (Fintype.card Ω : ℝ) := by
    intro Q hQ
    have hQcard : Q.card = q := (Finset.mem_powersetCard.mp hQ).2
    let EQ : Finset (EdgePair n) := Finset.univ.filter (fun e : EdgePair n => e.1.1 ∈ Q ∧ e.1.2 ∈ Q)
    have hEQ2 : 2 * EQ.card = q * (q - 1) := by
      rw [← hQcard]
      exact card_edgePairs_in n Q
    have hsingle_half : ∀ (want : Bool),
        ((Finset.univ.filter (fun ω : Ω =>
            ∀ e ∈ EQ, xor (decide (G.Adj e.1.1 e.1.2)) (decide (ω e = ⟨0, hd_pos⟩)) = want)).card :
            ℕ) * d ^ EQ.card ≤ (d - 1) ^ EQ.card * Fintype.card Ω := by
      intro want
      let f : EdgePair n → Fin d → ℕ := fun e x =>
        if e ∈ EQ then (if xor (decide (G.Adj e.1.1 e.1.2)) (decide (x = ⟨0, hd_pos⟩)) = want
          then 1 else 0)
        else 1
      have hle_sum :
          (Finset.univ.filter (fun ω : Ω =>
              ∀ e ∈ EQ, xor (decide (G.Adj e.1.1 e.1.2)) (decide (ω e = ⟨0, hd_pos⟩)) = want)).card ≤
            ∑ ω : Ω, ∏ e : EdgePair n, f e (ω e) := by
        rw [Finset.card_eq_sum_ones]
        calc ∑ _ω ∈ Finset.univ.filter (fun ω : Ω =>
                ∀ e ∈ EQ, xor (decide (G.Adj e.1.1 e.1.2)) (decide (ω e = ⟨0, hd_pos⟩)) = want), 1
            = ∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
                ∀ e ∈ EQ, xor (decide (G.Adj e.1.1 e.1.2)) (decide (ω e = ⟨0, hd_pos⟩)) = want),
                ∏ e : EdgePair n, f e (ω e) := by
              refine Finset.sum_congr rfl fun ω hω => ?_
              rw [Finset.mem_filter] at hω
              symm
              refine Finset.prod_eq_one fun e _ => ?_
              dsimp [f]
              split_ifs with he hcond
              · rfl
              · exact (hcond (hω.2 e he)).elim
              · rfl
          _ ≤ ∑ ω : Ω, ∏ e : EdgePair n, f e (ω e) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hprod_bound :
          (∑ ω : Ω, ∏ e : EdgePair n, f e (ω e)) * d ^ EQ.card ≤
            (d - 1) ^ EQ.card * Fintype.card Ω := by
        rw [← Fintype.prod_sum f]
        have hfactor : ∀ e : EdgePair n,
            ∑ x : Fin d, f e x ≤ if e ∈ EQ then d - 1 else d := by
          intro e
          dsimp [f]
          split_ifs with he
          · cases want <;> cases decide (G.Adj e.1.1 e.1.2)
            · have : ∑ x : Fin d, (if xor false (decide (x = ⟨0, hd_pos⟩)) = false then 1 else 0) =
                  (Finset.univ.filter (fun x : Fin d => x ≠ ⟨0, hd_pos⟩)).card := by
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext x; simp
              rw [this, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
            · have : ∑ x : Fin d, (if xor true (decide (x = ⟨0, hd_pos⟩)) = false then 1 else 0) =
                  (Finset.univ.filter (fun x : Fin d => x = ⟨0, hd_pos⟩)).card := by
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext x; simp
              rw [this, Finset.filter_eq']
              simp
              omega
            · have : ∑ x : Fin d, (if xor false (decide (x = ⟨0, hd_pos⟩)) = true then 1 else 0) =
                  (Finset.univ.filter (fun x : Fin d => x = ⟨0, hd_pos⟩)).card := by
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext x; simp
              rw [this, Finset.filter_eq']
              simp
              omega
            · have : ∑ x : Fin d, (if xor true (decide (x = ⟨0, hd_pos⟩)) = true then 1 else 0) =
                  (Finset.univ.filter (fun x : Fin d => x ≠ ⟨0, hd_pos⟩)).card := by
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext x; simp
              rw [this, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
          · simp
        have hprod1 : ∏ e : EdgePair n, ∑ x : Fin d, f e x ≤
            ∏ e : EdgePair n, (if e ∈ EQ then d - 1 else d) :=
          Finset.prod_le_prod (fun e _ => hfactor e)
        have hprod2 : (∏ e : EdgePair n, (if e ∈ EQ then d - 1 else d)) * d ^ EQ.card =
            (d - 1) ^ EQ.card * Fintype.card Ω := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have hsub : (Finset.univ.filter (fun e : EdgePair n => e ∈ EQ)).card = EQ.card := by simp
          have hcomp : (Finset.univ.filter (fun e : EdgePair n => e ∉ EQ)).card + EQ.card =
              Fintype.card (EdgePair n) := by
            have heq : Finset.univ.filter (fun e : EdgePair n => e ∉ EQ) = Finset.univ \ EQ := by
              ext e; simp
            rw [heq, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ EQ), Finset.card_univ]
          rw [hsub]
          calc (d - 1) ^ EQ.card * d ^ (Finset.univ.filter (fun e : EdgePair n => e ∉ EQ)).card *
                d ^ EQ.card
              = (d - 1) ^ EQ.card *
                  (d ^ (Finset.univ.filter (fun e : EdgePair n => e ∉ EQ)).card * d ^ EQ.card) := by
                ring
            _ = (d - 1) ^ EQ.card * d ^ Fintype.card (EdgePair n) := by rw [← pow_add, hcomp]
            _ = (d - 1) ^ EQ.card * Fintype.card Ω := by rw [Fintype.card_fun, Fintype.card_fin]
        calc (∏ e : EdgePair n, ∑ x : Fin d, f e x) * d ^ EQ.card
            ≤ (∏ e : EdgePair n, (if e ∈ EQ then d - 1 else d)) * d ^ EQ.card :=
              Nat.mul_le_mul_right _ hprod1
          _ = (d - 1) ^ EQ.card * Fintype.card Ω := hprod2
      exact (Nat.mul_le_mul_right _ hle_sum).trans hprod_bound
    have hclq_sub :
        Finset.univ.filter (fun ω : Ω => (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n))) ⊆
        Finset.univ.filter (fun ω : Ω =>
          ∀ e ∈ EQ, xor (decide (G.Adj e.1.1 e.1.2)) (decide (ω e = ⟨0, hd_pos⟩)) = true) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      intro e he
      simp only [EQ, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact (scrambledGraph_adj_of_lt G ω hd_pos e.2).mp (hω he.1 he.2 (ne_of_lt e.2))
    have hind_sub :
        Finset.univ.filter (fun ω : Ω => (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n))) ⊆
        Finset.univ.filter (fun ω : Ω =>
          ∀ e ∈ EQ, xor (decide (G.Adj e.1.1 e.1.2)) (decide (ω e = ⟨0, hd_pos⟩)) = false) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      intro e he
      simp only [EQ, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hnadj := (SimpleGraph.isIndepSet_iff _).mp hω he.1 he.2 (ne_of_lt e.2)
      have hnt := mt (scrambledGraph_adj_of_lt G ω hd_pos e.2).mpr hnadj
      cases hval : xor (decide (G.Adj e.1.1 e.1.2)) (decide (ω e = ⟨0, hd_pos⟩))
      · rfl
      · exact (hnt hval).elim
    have hnat_bound :
        (Finset.univ.filter (fun ω : Ω =>
            (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n)) ∨
            (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n)))).card * d ^ EQ.card ≤
          2 * (d - 1) ^ EQ.card * Fintype.card Ω := by
      have hun :
          (Finset.univ.filter (fun ω : Ω =>
              (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n)) ∨
              (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n)))).card ≤
            (Finset.univ.filter (fun ω : Ω =>
              (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n)))).card +
            (Finset.univ.filter (fun ω : Ω =>
              (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n)))).card := by
        rw [Finset.filter_or]
        exact Finset.card_union_le _ _
      have h1 := (Nat.mul_le_mul_right _ (Finset.card_le_card hclq_sub)).trans (hsingle_half true)
      have h2 := (Nat.mul_le_mul_right _ (Finset.card_le_card hind_sub)).trans (hsingle_half false)
      calc _ ≤ ((Finset.univ.filter (fun ω : Ω =>
                (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n)))).card +
              (Finset.univ.filter (fun ω : Ω =>
                (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n)))).card) * d ^ EQ.card :=
            Nat.mul_le_mul_right _ hun
        _ = _ * d ^ EQ.card + _ * d ^ EQ.card := add_mul _ _ _
        _ ≤ (d - 1) ^ EQ.card * Fintype.card Ω + (d - 1) ^ EQ.card * Fintype.card Ω :=
            Nat.add_le_add h1 h2
        _ = 2 * (d - 1) ^ EQ.card * Fintype.card Ω := by ring
    have hdR_pos : (0 : ℝ) < d := by positivity
    have hreal_bound :
        ((Finset.univ.filter (fun ω : Ω =>
            (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n)) ∨
            (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n)))).card : ℝ) ≤
          2 * ((d - 1 : ℝ) / d) ^ EQ.card * (Fintype.card Ω : ℝ) := by
      have hcast :
          ((Finset.univ.filter (fun ω : Ω =>
              (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n)) ∨
              (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n)))).card : ℝ) * (d : ℝ) ^ EQ.card ≤
            2 * ((d - 1 : ℝ)) ^ EQ.card * (Fintype.card Ω : ℝ) := by
        have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; rfl
        rw [← hsub]
        exact_mod_cast hnat_bound
      have hpowpos : (0 : ℝ) < (d : ℝ) ^ EQ.card := pow_pos hdR_pos _
      apply le_of_mul_le_mul_right _ hpowpos
      rw [div_pow]
      have hrhs : 2 * ((d - 1 : ℝ) ^ EQ.card / (d : ℝ) ^ EQ.card) * (Fintype.card Ω : ℝ) *
          (d : ℝ) ^ EQ.card = 2 * (d - 1 : ℝ) ^ EQ.card * (Fintype.card Ω : ℝ) := by
        field_simp
      rw [hrhs]
      exact hcast
    have hexp_ratio : ((d - 1 : ℝ) / d) ^ EQ.card ≤ Real.exp (-2 * (q : ℝ) * Ln) := by
      have h1 : (d - 1 : ℝ) / d ≤ Real.exp (-1 / d) := by
        have : (d - 1 : ℝ) / d = -1 / d + 1 := by field_simp; ring
        rw [this]
        exact Real.add_one_le_exp (-1 / d)
      have h2 : ((d - 1 : ℝ) / d) ^ EQ.card ≤ Real.exp (-(EQ.card : ℝ) / d) := by
        calc ((d - 1 : ℝ) / d) ^ EQ.card
            ≤ (Real.exp (-1 / d)) ^ EQ.card :=
              pow_le_pow_left₀ (by have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
                                   exact div_nonneg (by linarith) hdR_pos.le) h1 _
          _ = Real.exp ((EQ.card : ℝ) * (-1 / d)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-(EQ.card : ℝ) / d) := by ring_nf
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have hq1 : 49 * R * Ln ≤ q - 1 := by
        have hRLn : 1 ≤ R * Ln := Nat.mul_pos hR (by omega)
        have hstep : 49 * R * Ln + 1 ≤ 50 * R * Ln := by nlinarith
        change 49 * R * Ln ≤ 50 * R * Ln - 1
        omega
      have hEQ_ge : 49 * R * Ln * q ≤ 2 * EQ.card := by
        rw [hEQ2]
        calc 49 * R * Ln * q = q * (49 * R * Ln) := by ring
          _ ≤ q * (q - 1) := Nat.mul_le_mul_left q hq1
      have hEQ_geR : (49 : ℝ) * R * Ln * q ≤ 2 * (EQ.card : ℝ) := by exact_mod_cast hEQ_ge
      have hd_eqR : (d : ℝ) = 10 * R := by exact_mod_cast (rfl : d = 10 * R)
      have hneg : -2 * (q : ℝ) * Ln = -(2 * (q : ℝ) * Ln) := by ring
      rw [neg_div, hneg, neg_le_neg_iff, le_div_iff₀ hdR_pos, hd_eqR]
      have hRLn_pos : (0 : ℝ) ≤ R * Ln * q := by positivity
      nlinarith
    calc ((Finset.univ.filter (fun ω : Ω =>
            (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n)) ∨
            (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n)))).card : ℝ)
        ≤ 2 * ((d - 1 : ℝ) / d) ^ EQ.card * (Fintype.card Ω : ℝ) := hreal_bound
      _ ≤ 2 * Real.exp (-2 * (q : ℝ) * Ln) * (Fintype.card Ω : ℝ) := by gcongr
  have hcard_union : ((badQSet hR G).card : ℝ) ≤
      ∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
        ((Finset.univ.filter (fun ω : Ω =>
          (scrambledGraph G ω hd_pos).IsClique (Q : Set (Fin n)) ∨
          (scrambledGraph G ω hd_pos).IsIndepSet (Q : Set (Fin n)))).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (badQSet hR G).card ≤ _)
  have hsum_le : ((badQSet hR G).card : ℝ) ≤
      (n.choose q : ℝ) * (2 * Real.exp (-2 * (q : ℝ) * Ln) * (Fintype.card Ω : ℝ)) := by
    calc ((badQSet hR G).card : ℝ)
        ≤ ∑ _Q ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
            (2 * Real.exp (-2 * (q : ℝ) * Ln) * (Fintype.card Ω : ℝ)) :=
          hcard_union.trans (Finset.sum_le_sum hbadQ_single)
      _ = ((Finset.univ : Finset (Fin n)).powersetCard q).card *
            (2 * Real.exp (-2 * (q : ℝ) * Ln) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n.choose q : ℝ) * (2 * Real.exp (-2 * (q : ℝ) * Ln) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose_le : (n.choose q : ℝ) ≤ Real.exp ((q : ℝ) * Ln) := by
    have h1 : n.choose q ≤ n ^ q := by
      calc n.choose q ≤ q.factorial * n.choose q :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos q)
        _ = n.descFactorial q := (Nat.descFactorial_eq_factorial_mul_choose n q).symm
        _ ≤ n ^ q := Nat.descFactorial_le_pow n q
    have h2 : (n.choose q : ℝ) ≤ ((2 : ℝ) ^ Ln) ^ q := by
      calc (n.choose q : ℝ) ≤ (n : ℝ) ^ q := by exact_mod_cast h1
        _ ≤ ((2 : ℝ) ^ Ln) ^ q := by
          gcongr
          exact_mod_cast le_of_lt hn_lt_pow
    calc (n.choose q : ℝ) ≤ ((2 : ℝ) ^ Ln) ^ q := h2
      _ = (2 : ℝ) ^ (Ln * q) := (pow_mul (2 : ℝ) Ln q).symm
      _ ≤ (Real.exp 1) ^ (Ln * q) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp (((Ln * q : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (Ln * q)).symm
      _ = Real.exp ((q : ℝ) * Ln) := by push_cast; ring_nf
  have hΩpos : (0 : ℝ) < Fintype.card Ω := by
    have : 0 < Fintype.card Ω := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos hd_pos _
    exact_mod_cast this
  have hcoeff_lt : (n.choose q : ℝ) * (2 * Real.exp (-2 * (q : ℝ) * Ln)) < 1 / 2 := by
    have h1 : (n.choose q : ℝ) * (2 * Real.exp (-2 * (q : ℝ) * Ln)) ≤
        2 * Real.exp (-(q : ℝ) * Ln) := by
      calc (n.choose q : ℝ) * (2 * Real.exp (-2 * (q : ℝ) * Ln))
          ≤ Real.exp ((q : ℝ) * Ln) * (2 * Real.exp (-2 * (q : ℝ) * Ln)) := by gcongr
        _ = 2 * (Real.exp ((q : ℝ) * Ln) * Real.exp (-2 * (q : ℝ) * Ln)) := by ring
        _ = 2 * Real.exp ((q : ℝ) * Ln + (-2 * (q : ℝ) * Ln)) := by rw [← Real.exp_add]
        _ = 2 * Real.exp (-(q : ℝ) * Ln) := by ring_nf
    have hqLn_ge : (10 : ℝ) ≤ (q : ℝ) * Ln := by
      have hRLn : 1 ≤ R * Ln := Nat.mul_pos hR (by omega)
      have : 10 ≤ q * Ln := by
        calc 10 ≤ 50 * (R * Ln) * 1 := by omega
          _ ≤ 50 * R * Ln * Ln := by nlinarith
      exact_mod_cast this
    have hexp_lt : 2 * Real.exp (-(q : ℝ) * Ln) < 1 / 2 := by
      have hpos : 0 < Real.exp ((q : ℝ) * Ln) := Real.exp_pos _
      have hge : (11 : ℝ) ≤ Real.exp ((q : ℝ) * Ln) := by
        linarith [Real.add_one_le_exp ((q : ℝ) * Ln)]
      have hinv : Real.exp (-(q : ℝ) * Ln) = (Real.exp ((q : ℝ) * Ln))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [hinv]
      have hmul : 2 * (Real.exp ((q : ℝ) * Ln))⁻¹ * Real.exp ((q : ℝ) * Ln) <
          (1 / 2 : ℝ) * Real.exp ((q : ℝ) * Ln) := by
        rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos)]
        linarith
      exact lt_of_mul_lt_mul_right hmul hpos.le
    linarith
  calc ((badQSet hR G).card : ℝ)
      ≤ (n.choose q : ℝ) * (2 * Real.exp (-2 * (q : ℝ) * Ln) * (Fintype.card Ω : ℝ)) := hsum_le
    _ = ((n.choose q : ℝ) * (2 * Real.exp (-2 * (q : ℝ) * Ln))) * (Fintype.card Ω : ℝ) := by ring
    _ < (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by gcongr
    _ = (Fintype.card Ω : ℝ) / 2 := by ring

private lemma scrambling_badC_lt {n R : ℕ} (hn : 4 ≤ n) (hR : 1 ≤ R) :
    ((badCSet n R hR).card : ℝ) < (Fintype.card (EdgePair n → Fin (10 * R)) : ℝ) / 2 := by
  classical
  let Ln := Nat.log 2 n + 1
  let r := 100 * R * Ln
  let d := 10 * R
  let T := 40 * Ln * r + 1
  let hd_pos : 0 < d := hd10_pos hR
  have hLn3 : 3 ≤ Ln := by
    have h4 : 2 ^ 2 ≤ n := by omega
    have := Nat.le_log_of_pow_le (by norm_num) h4
    omega
  have hn_lt_pow : n < 2 ^ Ln := Nat.lt_pow_succ_log_self (by norm_num) n
  let Ω := EdgePair n → Fin d
  have hbadC_single : ∀ C ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ((Finset.univ.filter (fun ω : Ω =>
          T ≤ (Finset.univ.filter (fun e : EdgePair n =>
            e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card)).card : ℝ) ≤
        Real.exp (-15 * (r : ℝ) * Ln) * (Fintype.card Ω : ℝ) := by
    intro C hC
    have hCcard : C.card = r := (Finset.mem_powersetCard.mp hC).2
    let EC : Finset (EdgePair n) := Finset.univ.filter (fun e : EdgePair n => e.1.1 ∈ C ∧ e.1.2 ∈ C)
    have hEC2 : 2 * EC.card = r * (r - 1) := by
      rw [← hCcard]
      exact card_edgePairs_in n C
    let f : EdgePair n → Fin d → ℕ := fun e x =>
      if e ∈ EC then (if x = ⟨0, hd_pos⟩ then 2 else 1) else 1
    have hprod_eq : ∀ ω : Ω,
        ∏ e : EdgePair n, f e (ω e) =
          2 ^ (Finset.univ.filter (fun e : EdgePair n =>
            e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card := by
      intro ω
      have h1 : ∏ e : EdgePair n, f e (ω e) =
          ∏ e ∈ EC, (if ω e = ⟨0, hd_pos⟩ then (2 : ℕ) else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1
        ext e
        simp
      rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2
      ext e
      simp [EC, and_assoc]
    have hmarkov :
        2 ^ T * (Finset.univ.filter (fun ω : Ω =>
            T ≤ (Finset.univ.filter (fun e : EdgePair n =>
              e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card)).card ≤
          ∑ ω : Ω, ∏ e : EdgePair n, f e (ω e) := by
      calc 2 ^ T * (Finset.univ.filter (fun ω : Ω =>
              T ≤ (Finset.univ.filter (fun e : EdgePair n =>
                e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card)).card
          = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω =>
              T ≤ (Finset.univ.filter (fun e : EdgePair n =>
                e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card), 2 ^ T := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
              T ≤ (Finset.univ.filter (fun e : EdgePair n =>
                e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card),
              ∏ e : EdgePair n, f e (ω e) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            rw [Finset.mem_filter] at hω
            rw [hprod_eq ω]
            exact Nat.pow_le_pow_right (by norm_num) hω.2
        _ ≤ ∑ ω : Ω, ∏ e : EdgePair n, f e (ω e) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hsum_eval :
        (∑ ω : Ω, ∏ e : EdgePair n, f e (ω e)) * d ^ EC.card =
          (d + 1) ^ EC.card * Fintype.card Ω := by
      rw [← Fintype.prod_sum f]
      have hfactor : ∀ e : EdgePair n,
          ∑ x : Fin d, f e x = if e ∈ EC then d + 1 else d := by
        intro e
        dsimp [f]
        split_ifs with he
        · have hsplit :
              ∑ x : Fin d, (if x = ⟨0, hd_pos⟩ then (2 : ℕ) else 1) =
              ∑ x : Fin d, (1 + if x = ⟨0, hd_pos⟩ then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> omega
          rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            Finset.card_univ, Fintype.card_fin, mul_one, Finset.sum_boole, Nat.cast_id,
            Finset.filter_eq']
          simp
        · simp
      have hprod_eq2 : ∏ e : EdgePair n, ∑ x : Fin d, f e x =
          ∏ e : EdgePair n, (if e ∈ EC then d + 1 else d) :=
        Finset.prod_congr rfl fun e _ => hfactor e
      rw [hprod_eq2, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hsub : (Finset.univ.filter (fun e : EdgePair n => e ∈ EC)).card = EC.card := by simp
      have hcomp : (Finset.univ.filter (fun e : EdgePair n => e ∉ EC)).card + EC.card =
          Fintype.card (EdgePair n) := by
        have heq : Finset.univ.filter (fun e : EdgePair n => e ∉ EC) = Finset.univ \ EC := by
          ext e; simp
        rw [heq, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ EC), Finset.card_univ]
      rw [hsub]
      calc (d + 1) ^ EC.card * d ^ (Finset.univ.filter (fun e : EdgePair n => e ∉ EC)).card *
            d ^ EC.card
          = (d + 1) ^ EC.card *
              (d ^ (Finset.univ.filter (fun e : EdgePair n => e ∉ EC)).card * d ^ EC.card) := by
            ring
        _ = (d + 1) ^ EC.card * d ^ Fintype.card (EdgePair n) := by rw [← pow_add, hcomp]
        _ = (d + 1) ^ EC.card * Fintype.card Ω := by rw [Fintype.card_fun, Fintype.card_fin]
    have hnat_bound :
        2 ^ T * d ^ EC.card *
          (Finset.univ.filter (fun ω : Ω =>
            T ≤ (Finset.univ.filter (fun e : EdgePair n =>
              e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card)).card ≤
        (d + 1) ^ EC.card * Fintype.card Ω := by
      calc 2 ^ T * d ^ EC.card * _
          = 2 ^ T * _ * d ^ EC.card := by ring
        _ ≤ (∑ ω : Ω, ∏ e : EdgePair n, f e (ω e)) * d ^ EC.card :=
            Nat.mul_le_mul_right _ hmarkov
        _ = (d + 1) ^ EC.card * Fintype.card Ω := hsum_eval
    have hdR_pos : (0 : ℝ) < d := by positivity
    have hreal_bound :
        ((Finset.univ.filter (fun ω : Ω =>
            T ≤ (Finset.univ.filter (fun e : EdgePair n =>
              e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card)).card : ℝ) ≤
          (((d + 1 : ℝ) / d) ^ EC.card / (2 : ℝ) ^ T) * (Fintype.card Ω : ℝ) := by
      have hcast :
          (2 : ℝ) ^ T * (d : ℝ) ^ EC.card *
            ((Finset.univ.filter (fun ω : Ω =>
              T ≤ (Finset.univ.filter (fun e : EdgePair n =>
                e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card)).card : ℝ) ≤
          (d + 1 : ℝ) ^ EC.card * (Fintype.card Ω : ℝ) := by
        exact_mod_cast hnat_bound
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ T * (d : ℝ) ^ EC.card :=
        mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) T) (pow_pos hdR_pos EC.card)
      apply le_of_mul_le_mul_left _ hden_pos
      rw [div_pow]
      have hrhs : (2 : ℝ) ^ T * (d : ℝ) ^ EC.card *
          ((d + 1 : ℝ) ^ EC.card / (d : ℝ) ^ EC.card / (2 : ℝ) ^ T * (Fintype.card Ω : ℝ)) =
          (d + 1 : ℝ) ^ EC.card * (Fintype.card Ω : ℝ) := by
        field_simp
      rw [hrhs]
      exact hcast
    have hratio_le : ((d + 1 : ℝ) / d) ^ EC.card / (2 : ℝ) ^ T ≤ Real.exp (-15 * (r : ℝ) * Ln) := by
      have hnum : ((d + 1 : ℝ) / d) ^ EC.card ≤ Real.exp (5 * (r : ℝ) * Ln) := by
        have h1 : (d + 1 : ℝ) / d ≤ Real.exp (1 / d) := by
          have : (d + 1 : ℝ) / d = 1 / d + 1 := by field_simp; ring
          rw [this]
          exact Real.add_one_le_exp (1 / d)
        have h2 : ((d + 1 : ℝ) / d) ^ EC.card ≤ Real.exp ((EC.card : ℝ) / d) := by
          calc ((d + 1 : ℝ) / d) ^ EC.card
              ≤ (Real.exp (1 / d)) ^ EC.card := pow_le_pow_left₀ (by positivity) h1 _
            _ = Real.exp ((EC.card : ℝ) * (1 / d)) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp ((EC.card : ℝ) / d) := by ring_nf
        refine h2.trans (Real.exp_le_exp.mpr ?_)
        have hEC_le : 2 * EC.card ≤ r * r := by
          rw [hEC2]
          exact Nat.mul_le_mul_left r (Nat.sub_le r 1)
        have hEC_leR : 2 * (EC.card : ℝ) ≤ (r : ℝ) * (r : ℝ) := by exact_mod_cast hEC_le
        have hr_eq : (r : ℝ) = 10 * (Ln : ℝ) * (d : ℝ) := by
          have : r = 10 * Ln * d := by dsimp [r, d]; ring
          exact_mod_cast this
        rw [div_le_iff₀ hdR_pos]
        nlinarith
      have hden : Real.exp (20 * (r : ℝ) * Ln) ≤ (2 : ℝ) ^ T := by
        have h1 : Real.exp ((T : ℝ) / 2) ≤ (2 : ℝ) ^ T := by
          calc Real.exp ((T : ℝ) / 2) = Real.exp ((T : ℝ) * (1 / 2)) := by ring_nf
            _ = (Real.exp (1 / 2)) ^ T := Real.exp_nat_mul (1 / 2) T
            _ ≤ (2 : ℝ) ^ T := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two T
        have hTge : 20 * (r : ℝ) * Ln ≤ (T : ℝ) / 2 := by
          have hTeq : (T : ℝ) = 40 * (Ln : ℝ) * (r : ℝ) + 1 := by
            dsimp [T]; push_cast; ring
          linarith
        exact (Real.exp_le_exp.mpr hTge).trans h1
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
      rw [div_le_iff₀ h2pos]
      calc ((d + 1 : ℝ) / d) ^ EC.card
          ≤ Real.exp (5 * (r : ℝ) * Ln) := hnum
        _ = Real.exp (-15 * (r : ℝ) * Ln) * Real.exp (20 * (r : ℝ) * Ln) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-15 * (r : ℝ) * Ln) * (2 : ℝ) ^ T := by gcongr
    calc ((Finset.univ.filter (fun ω : Ω =>
            T ≤ (Finset.univ.filter (fun e : EdgePair n =>
              e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card)).card : ℝ)
        ≤ (((d + 1 : ℝ) / d) ^ EC.card / (2 : ℝ) ^ T) * (Fintype.card Ω : ℝ) := hreal_bound
      _ ≤ Real.exp (-15 * (r : ℝ) * Ln) * (Fintype.card Ω : ℝ) := by gcongr
  have hcard_union : ((badCSet n R hR).card : ℝ) ≤
      ∑ C ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ((Finset.univ.filter (fun ω : Ω =>
          T ≤ (Finset.univ.filter (fun e : EdgePair n =>
            e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card)).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (badCSet n R hR).card ≤ _)
  have hsum_le : ((badCSet n R hR).card : ℝ) ≤
      (n.choose r : ℝ) * (Real.exp (-15 * (r : ℝ) * Ln) * (Fintype.card Ω : ℝ)) := by
    calc ((badCSet n R hR).card : ℝ)
        ≤ ∑ _C ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (Real.exp (-15 * (r : ℝ) * Ln) * (Fintype.card Ω : ℝ)) :=
          hcard_union.trans (Finset.sum_le_sum hbadC_single)
      _ = ((Finset.univ : Finset (Fin n)).powersetCard r).card *
            (Real.exp (-15 * (r : ℝ) * Ln) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n.choose r : ℝ) * (Real.exp (-15 * (r : ℝ) * Ln) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose_le : (n.choose r : ℝ) ≤ Real.exp ((r : ℝ) * Ln) := by
    have h1 : n.choose r ≤ n ^ r := by
      calc n.choose r ≤ r.factorial * n.choose r :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
        _ = n.descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose n r).symm
        _ ≤ n ^ r := Nat.descFactorial_le_pow n r
    have h2 : (n.choose r : ℝ) ≤ ((2 : ℝ) ^ Ln) ^ r := by
      calc (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast h1
        _ ≤ ((2 : ℝ) ^ Ln) ^ r := by
          gcongr
          exact_mod_cast le_of_lt hn_lt_pow
    calc (n.choose r : ℝ) ≤ ((2 : ℝ) ^ Ln) ^ r := h2
      _ = (2 : ℝ) ^ (Ln * r) := (pow_mul (2 : ℝ) Ln r).symm
      _ ≤ (Real.exp 1) ^ (Ln * r) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp (((Ln * r : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (Ln * r)).symm
      _ = Real.exp ((r : ℝ) * Ln) := by push_cast; ring_nf
  have hΩpos : (0 : ℝ) < Fintype.card Ω := by
    have : 0 < Fintype.card Ω := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos hd_pos _
    exact_mod_cast this
  have hcoeff_lt : (n.choose r : ℝ) * Real.exp (-15 * (r : ℝ) * Ln) < 1 / 2 := by
    have h1 : (n.choose r : ℝ) * Real.exp (-15 * (r : ℝ) * Ln) ≤
        Real.exp (-14 * (r : ℝ) * Ln) := by
      calc (n.choose r : ℝ) * Real.exp (-15 * (r : ℝ) * Ln)
          ≤ Real.exp ((r : ℝ) * Ln) * Real.exp (-15 * (r : ℝ) * Ln) := by gcongr
        _ = Real.exp ((r : ℝ) * Ln + (-15 * (r : ℝ) * Ln)) := (Real.exp_add _ _).symm
        _ = Real.exp (-14 * (r : ℝ) * Ln) := by ring_nf
    have hrLn_ge : (14 : ℝ) ≤ 14 * (r : ℝ) * Ln := by
      have hRLn : 1 ≤ R * Ln := Nat.mul_pos hR (by omega)
      have : 1 ≤ r * Ln := by
        calc 1 ≤ 100 * (R * Ln) * 1 := by omega
          _ ≤ 100 * R * Ln * Ln := by nlinarith
      have : (1 : ℝ) ≤ (r : ℝ) * Ln := by exact_mod_cast this
      linarith
    have hpos : 0 < Real.exp (14 * (r : ℝ) * Ln) := Real.exp_pos _
    have hge : (15 : ℝ) ≤ Real.exp (14 * (r : ℝ) * Ln) := by
      linarith [Real.add_one_le_exp (14 * (r : ℝ) * Ln)]
    have hinv : Real.exp (-14 * (r : ℝ) * Ln) = (Real.exp (14 * (r : ℝ) * Ln))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    have hlt : Real.exp (-14 * (r : ℝ) * Ln) < 1 / 2 := by
      rw [hinv]
      have hmul : (Real.exp (14 * (r : ℝ) * Ln))⁻¹ * Real.exp (14 * (r : ℝ) * Ln) <
          (1 / 2 : ℝ) * Real.exp (14 * (r : ℝ) * Ln) := by
        rw [inv_mul_cancel₀ (ne_of_gt hpos)]
        linarith
      exact lt_of_mul_lt_mul_right hmul hpos.le
    linarith
  calc ((badCSet n R hR).card : ℝ)
      ≤ (n.choose r : ℝ) * (Real.exp (-15 * (r : ℝ) * Ln) * (Fintype.card Ω : ℝ)) := hsum_le
    _ = ((n.choose r : ℝ) * Real.exp (-15 * (r : ℝ) * Ln)) * (Fintype.card Ω : ℝ) := by ring
    _ < (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by gcongr
    _ = (Fintype.card Ω : ℝ) / 2 := by ring

private lemma scrambling_lemma {n m₁ R : ℕ} (hn : 4 ≤ n) (hR : 1 ≤ R)
    (G : SimpleGraph (Fin n)) (hG : IsLocallyRamsey G m₁ (100 * R * (Nat.log 2 n + 1))) :
    ∃ G' : SimpleGraph (Fin n),
      IsLocallyRamsey G' m₁ R ∧ IsLocallyRamsey G' (50 * R * (Nat.log 2 n + 1)) 2 := by
  classical
  let Ln : ℕ := Nat.log 2 n + 1
  let r : ℕ := 100 * R * Ln
  let T : ℕ := 40 * Ln * r + 1
  let hd_pos : 0 < 10 * R := hd10_pos hR
  have hLn3 : 3 ≤ Ln := by
    have h4 : 2 ^ 2 ≤ n := by omega
    have := Nat.le_log_of_pow_le (by norm_num) h4
    omega
  let Ω := EdgePair n → Fin (10 * R)
  have hbadQ_lt : ((badQSet hR G).card : ℝ) < (Fintype.card Ω : ℝ) / 2 :=
    scrambling_badQ_lt hn hR G
  have hbadC_lt : ((badCSet n R hR).card : ℝ) < (Fintype.card Ω : ℝ) / 2 :=
    scrambling_badC_lt hn hR
  have hlt_univ : (badQSet hR G ∪ badCSet n R hR).card < (Finset.univ : Finset Ω).card := by
    have hR' : ((badQSet hR G ∪ badCSet n R hR).card : ℝ) < (Fintype.card Ω : ℝ) := by
      have hu : ((badQSet hR G ∪ badCSet n R hR).card : ℝ) ≤
          ((badQSet hR G).card : ℝ) + ((badCSet n R hR).card : ℝ) := by
        exact_mod_cast Finset.card_union_le (badQSet hR G) (badCSet n R hR)
      linarith
    rw [Finset.card_univ]
    exact_mod_cast hR'
  have hne : (Finset.univ \ (badQSet hR G ∪ badCSet n R hR)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hsub : Finset.univ ⊆ badQSet hR G ∪ badCSet n R hR :=
      Finset.sdiff_eq_empty_iff_subset.mp he
    exact not_le_of_gt hlt_univ (Finset.card_le_card hsub)
  obtain ⟨ω, hω⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hω
  obtain ⟨hωQ, hωC⟩ := hω
  let G' := scrambledGraph G ω hd_pos
  have hr_eq : r = 100 * R * Ln := rfl
  have hr_pos : 0 < r := by
    have hRLn : 1 ≤ R * Ln := Nat.mul_pos hR (by omega)
    dsimp [r]
    nlinarith
  refine ⟨G', ?_, ?_⟩
  · -- Part (1): IsLocallyRamsey G' m₁ R
    intro S hSm
    obtain ⟨⟨C₀, hC₀S, hC₀r, hC₀clq⟩, ⟨I₀, hI₀S, hI₀r, hI₀ind⟩⟩ := hG S hSm
    obtain ⟨C, hCC₀, hCcard⟩ := Finset.exists_subset_card_eq (show r ≤ C₀.card from hC₀r)
    obtain ⟨I, hII₀, hIcard⟩ := Finset.exists_subset_card_eq (show r ≤ I₀.card from hI₀r)
    have hCclq : G.IsClique (C : Set (Fin n)) := hC₀clq.subset (by exact_mod_cast hCC₀)
    have hIind : G.IsIndepSet (I : Set (Fin n)) := hI₀ind.mono (by exact_mod_cast hII₀)
    have hflips_lt : ∀ X : Finset (Fin n), X.card = r →
        (Finset.univ.filter (fun e : EdgePair n =>
          e.1.1 ∈ X ∧ e.1.2 ∈ X ∧ ω e = ⟨0, hd_pos⟩)).card < T := by
      intro X hXr
      by_contra hge
      push Not at hge
      apply hωC
      dsimp only [badCSet]
      rw [Finset.mem_biUnion]
      refine ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hXr⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    constructor
    · -- Clique of size ≥ R inside C
      obtain ⟨K, hKC, hKind, hKturan⟩ := turan_indep G'ᶜ r C (le_of_eq hCcard)
      have hedge_le :
          (Finset.univ.filter (fun e : EdgePair n =>
            e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ G'ᶜ.Adj e.1.1 e.1.2)).card ≤
          (Finset.univ.filter (fun e : EdgePair n =>
            e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ ω e = ⟨0, hd_pos⟩)).card := by
        refine Finset.card_le_card fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        refine ⟨he.1, he.2.1, ?_⟩
        have hadjG : G.Adj e.1.1 e.1.2 := hCclq he.1 he.2.1 (ne_of_lt e.2)
        have hnadjG' : ¬G'.Adj e.1.1 e.1.2 := he.2.2.2
        have hxor := mt (scrambledGraph_adj_of_lt G ω hd_pos e.2).mpr hnadjG'
        have hdec : decide (G.Adj e.1.1 e.1.2) = true := decide_eq_true hadjG
        rw [hdec] at hxor
        by_contra hne0
        have hdec0 : decide (ω e = ⟨0, hd_pos⟩) = false := decide_eq_false hne0
        rw [hdec0] at hxor
        exact hxor rfl
      have hdeg_le : ∑ v ∈ C, (C.filter (fun w => G'ᶜ.Adj v w)).card + r ≤ 81 * Ln * r := by
        rw [sum_deg_eq_two_mul_edgePairs G'ᶜ C]
        have hlt := hflips_lt C hCcard
        have h1 : (Finset.univ.filter (fun e : EdgePair n =>
            e.1.1 ∈ C ∧ e.1.2 ∈ C ∧ G'ᶜ.Adj e.1.1 e.1.2)).card ≤ 40 * Ln * r := by
          have : T = 40 * Ln * r + 1 := rfl
          omega
        nlinarith
      have hKR : R ≤ K.card := by
        rw [hCcard] at hKturan
        have hlt : (R - 1) * (81 * Ln * r) < r ^ 2 := by
          have h2 : (R - 1) * (81 * Ln * r) ≤ R * (81 * Ln * r) :=
            Nat.mul_le_mul_right _ (Nat.sub_le R 1)
          have h3 : R * (81 * Ln * r) < R * (100 * Ln * r) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right (by norm_num) (by omega)) hr_pos) hR
          have h4 : R * (100 * Ln * r) = r ^ 2 := by
            have : r = 100 * R * Ln := hr_eq
            rw [this]; ring
          omega
        have hle : r ^ 2 ≤ K.card * (81 * Ln * r) :=
          hKturan.trans (Nat.mul_le_mul_left K.card hdeg_le)
        have hlt2 : (R - 1) * (81 * Ln * r) < K.card * (81 * Ln * r) := lt_of_lt_of_le hlt hle
        have : R - 1 < K.card := Nat.lt_of_mul_lt_mul_right hlt2
        omega
      have hKclq : G'.IsClique (K : Set (Fin n)) := by
        rw [← SimpleGraph.isIndepSet_compl]
        exact hKind
      exact ⟨K, hKC.trans (hCC₀.trans hC₀S), hKR, hKclq⟩
    · -- Independent set of size ≥ R inside I
      obtain ⟨J, hJI, hJind, hJturan⟩ := turan_indep G' r I (le_of_eq hIcard)
      have hedge_le :
          (Finset.univ.filter (fun e : EdgePair n =>
            e.1.1 ∈ I ∧ e.1.2 ∈ I ∧ G'.Adj e.1.1 e.1.2)).card ≤
          (Finset.univ.filter (fun e : EdgePair n =>
            e.1.1 ∈ I ∧ e.1.2 ∈ I ∧ ω e = ⟨0, hd_pos⟩)).card := by
        refine Finset.card_le_card fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        refine ⟨he.1, he.2.1, ?_⟩
        have hnadjG : ¬G.Adj e.1.1 e.1.2 :=
          (SimpleGraph.isIndepSet_iff G).mp hIind he.1 he.2.1 (ne_of_lt e.2)
        have hadjG' : G'.Adj e.1.1 e.1.2 := he.2.2
        have hxor := (scrambledGraph_adj_of_lt G ω hd_pos e.2).mp hadjG'
        have hdec : decide (G.Adj e.1.1 e.1.2) = false := decide_eq_false hnadjG
        rw [hdec] at hxor
        by_contra hne0
        have hdec0 : decide (ω e = ⟨0, hd_pos⟩) = false := decide_eq_false hne0
        rw [hdec0] at hxor
        simp at hxor
      have hdeg_le : ∑ v ∈ I, (I.filter (fun w => G'.Adj v w)).card + r ≤ 81 * Ln * r := by
        rw [sum_deg_eq_two_mul_edgePairs G' I]
        have hlt := hflips_lt I hIcard
        have h1 : (Finset.univ.filter (fun e : EdgePair n =>
            e.1.1 ∈ I ∧ e.1.2 ∈ I ∧ G'.Adj e.1.1 e.1.2)).card ≤ 40 * Ln * r := by
          have : T = 40 * Ln * r + 1 := rfl
          omega
        nlinarith
      have hJR : R ≤ J.card := by
        rw [hIcard] at hJturan
        have hlt : (R - 1) * (81 * Ln * r) < r ^ 2 := by
          have h2 : (R - 1) * (81 * Ln * r) ≤ R * (81 * Ln * r) :=
            Nat.mul_le_mul_right _ (Nat.sub_le R 1)
          have h3 : R * (81 * Ln * r) < R * (100 * Ln * r) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right (by norm_num) (by omega)) hr_pos) hR
          have h4 : R * (100 * Ln * r) = r ^ 2 := by
            have : r = 100 * R * Ln := hr_eq
            rw [this]; ring
          omega
        have hle : r ^ 2 ≤ J.card * (81 * Ln * r) :=
          hJturan.trans (Nat.mul_le_mul_left J.card hdeg_le)
        have hlt2 : (R - 1) * (81 * Ln * r) < J.card * (81 * Ln * r) := lt_of_lt_of_le hlt hle
        have : R - 1 < J.card := Nat.lt_of_mul_lt_mul_right hlt2
        omega
      exact ⟨J, hJI.trans (hII₀.trans hI₀S), hJR, hJind⟩
  · -- Part (2): IsLocallyRamsey G' (50 * R * Ln) 2
    intro Q hQq
    have hnot : ¬(G'.IsClique (Q : Set (Fin n)) ∨ G'.IsIndepSet (Q : Set (Fin n))) := by
      intro hbad
      apply hωQ
      dsimp only [badQSet]
      rw [Finset.mem_biUnion]
      refine ⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQq⟩, ?_⟩
      simp [G', hbad]
    push Not at hnot
    obtain ⟨hnclq, hnind⟩ := hnot
    constructor
    · rw [SimpleGraph.isIndepSet_iff] at hnind
      simp only [Set.Pairwise, Finset.mem_coe, not_forall, not_not] at hnind
      obtain ⟨u, huQ, v, hvQ, huv, hadj⟩ := hnind
      refine ⟨{u, v}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huv]
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hab rfl).elim
    · simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hnclq
      obtain ⟨u, huQ, v, hvQ, huv, hnadj⟩ := hnclq
      refine ⟨{u, v}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huv]
      · rw [SimpleGraph.isIndepSet_iff]
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hnadj
        · exact fun h => hnadj h.symm
        · exact (hab rfl).elim

/-! ### Part 2B: Lexicographic products and powers -/

private def lexProd {α β : Type*} (A : SimpleGraph α) (B : SimpleGraph β) : SimpleGraph (α × β) where
  Adj x y := A.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ B.Adj x.2 y.2)
  symm := ⟨fun _ _ h => by
    rcases h with h1 | ⟨heq, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr ⟨heq.symm, h2.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h1 | ⟨_, h2⟩
    · exact A.loopless.irrefl x.1 h1
    · exact B.loopless.irrefl x.2 h2⟩

private lemma lexProd_compl {α β : Type*} (A : SimpleGraph α) (B : SimpleGraph β) :
    (lexProd A B)ᶜ = lexProd Aᶜ Bᶜ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [SimpleGraph.compl_adj, lexProd, ne_eq, Prod.mk.injEq, not_and, not_or]
  by_cases ha : a₁ = a₂
  · subst ha
    simp
  · simp [ha]

private def LexVert (n : ℕ) : ℕ → Type
  | 0 => Unit
  | ℓ + 1 => Fin n × LexVert n ℓ

private instance instFintypeLexVert (n : ℕ) : ∀ ℓ : ℕ, Fintype (LexVert n ℓ)
  | 0 => inferInstanceAs (Fintype Unit)
  | ℓ + 1 => @instFintypeProd (Fin n) (LexVert n ℓ) _ (instFintypeLexVert n ℓ)

private instance instDecidableEqLexVert (n : ℕ) : ∀ ℓ : ℕ, DecidableEq (LexVert n ℓ)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | ℓ + 1 => @instDecidableEqProd (Fin n) (LexVert n ℓ) _ (instDecidableEqLexVert n ℓ)

private lemma card_lexVert (n : ℕ) : ∀ ℓ : ℕ, Fintype.card (LexVert n ℓ) = n ^ ℓ
  | 0 => rfl
  | ℓ + 1 => by
    change Fintype.card (Fin n × LexVert n ℓ) = n ^ (ℓ + 1)
    rw [Fintype.card_prod, Fintype.card_fin, card_lexVert n ℓ, pow_succ']

private def lexPow {n : ℕ} (G : SimpleGraph (Fin n)) : (ℓ : ℕ) → SimpleGraph (LexVert n ℓ)
  | 0 => ⊥
  | ℓ + 1 => lexProd G (lexPow G ℓ)

private lemma lexPow_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ ℓ : ℕ, (lexPow G ℓ)ᶜ = lexPow Gᶜ ℓ
  | 0 => by
    ext x y
    cases x; cases y
    exact ⟨fun h => ((lexPow G 0)ᶜ.loopless.irrefl _ h).elim,
      fun h => ((lexPow Gᶜ 0).loopless.irrefl _ h).elim⟩
  | ℓ + 1 => by
    change (lexProd G (lexPow G ℓ))ᶜ = lexProd Gᶜ (lexPow Gᶜ ℓ)
    rw [lexProd_compl, lexPow_compl G ℓ]

private lemma lexProd_dyadic_bucket {n L : ℕ} {β : Type*} [DecidableEq β]
    (S : Finset (Fin n × β)) (hSne : S.Nonempty) (hSlt : S.card < 2 ^ L) :
    ∃ (U : Finset (Fin n)) (y : ℕ),
      1 ≤ U.card ∧ 1 ≤ y ∧
      S.card ≤ 2 * L * U.card * y ∧
      ∀ a ∈ U, y ≤ ((S.filter (fun p => p.1 = a)).image Prod.snd).card := by
  have hLpos : 0 < L := by
    by_contra hL0
    have hL : L = 0 := by omega
    subst hL
    have : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
    omega
  let fiber : Fin n → Finset β := fun a => (S.filter (fun p => p.1 = a)).image Prod.snd
  have hfiber_card : ∀ a : Fin n, (fiber a).card = (S.filter (fun p => p.1 = a)).card := by
    intro a
    refine Finset.card_image_of_injOn ?_
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
  let bucket : Fin L → Finset (Fin n) := fun j =>
    Finset.univ.filter (fun a : Fin n => 2 ^ j.1 ≤ (fiber a).card ∧ (fiber a).card < 2 ^ (j.1 + 1))
  have hSsum : S.card = ∑ a : Fin n, (fiber a).card := by
    have h1 : S.card = ∑ a ∈ (Finset.univ : Finset (Fin n)), (S.filter (fun p => p.1 = a)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [h1]
    exact Finset.sum_congr rfl fun a _ => (hfiber_card a).symm
  have hsum_buckets :
      ∑ a : Fin n, (fiber a).card ≤ ∑ j : Fin L, (bucket j).card * 2 ^ (j.1 + 1) := by
    have hnonempty_sub : Finset.univ.filter (fun a : Fin n => 0 < (fiber a).card) ⊆
        Finset.univ.biUnion bucket := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have hpos : 0 < (fiber a).card := ha.2
      have hleS : (fiber a).card ≤ S.card := by
        rw [hfiber_card]
        exact Finset.card_filter_le _ _
      have hlt2L : (fiber a).card < 2 ^ L := lt_of_le_of_lt hleS hSlt
      let j₀ := Nat.log 2 (fiber a).card
      have hj₀_lt : j₀ < L := by
        by_contra hge
        push Not at hge
        have h1 : 2 ^ L ≤ 2 ^ j₀ := Nat.pow_le_pow_right (by norm_num) hge
        have h2 : 2 ^ j₀ ≤ (fiber a).card := Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)
        omega
      rw [Finset.mem_biUnion]
      refine ⟨⟨j₀, hj₀_lt⟩, Finset.mem_univ _, ?_⟩
      simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos),
        Nat.lt_pow_succ_log_self (by norm_num) (fiber a).card⟩
    have h1 : ∑ a : Fin n, (fiber a).card =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n => 0 < (fiber a).card), (fiber a).card := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro a _ ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at ha
      exact ha
    have hbucket_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin L)) : Set (Fin L)) bucket := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [bucket, Finset.mem_filter] at h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : 2 ^ (j₁.1 + 1) ≤ 2 ^ j₂.1 := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have : 2 ^ (j₂.1 + 1) ≤ 2 ^ j₁.1 := Nat.pow_le_pow_right (by norm_num) hgt
        omega
    rw [h1]
    calc ∑ a ∈ Finset.univ.filter (fun a : Fin n => 0 < (fiber a).card), (fiber a).card
        ≤ ∑ a ∈ Finset.univ.biUnion bucket, (fiber a).card :=
          Finset.sum_le_sum_of_subset hnonempty_sub
      _ = ∑ j : Fin L, ∑ a ∈ bucket j, (fiber a).card := Finset.sum_biUnion hbucket_disj
      _ ≤ ∑ j : Fin L, (bucket j).card * 2 ^ (j.1 + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ∑ a ∈ bucket j, (fiber a).card
              ≤ ∑ _a ∈ bucket j, 2 ^ (j.1 + 1) := by
                refine Finset.sum_le_sum fun a ha => ?_
                simp only [bucket, Finset.mem_filter] at ha
                exact le_of_lt ha.2.2
            _ = (bucket j).card * 2 ^ (j.1 + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hFinL_ne : (Finset.univ : Finset (Fin L)).Nonempty :=
    ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L))
    (fun j => (bucket j).card * 2 ^ (j.1 + 1)) hFinL_ne
  have hS_le : S.card ≤ L * ((bucket j).card * 2 ^ (j.1 + 1)) := by
    calc S.card = ∑ a : Fin n, (fiber a).card := hSsum
      _ ≤ ∑ i : Fin L, (bucket i).card * 2 ^ (i.1 + 1) := hsum_buckets
      _ ≤ ∑ _i : Fin L, (bucket j).card * 2 ^ (j.1 + 1) :=
          Finset.sum_le_sum fun i hi => hj_max i hi
      _ = L * ((bucket j).card * 2 ^ (j.1 + 1)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  refine ⟨bucket j, 2 ^ j.1, ?_, Nat.one_le_pow _ _ (by norm_num), ?_, ?_⟩
  · by_contra h0
    have hcard0 : (bucket j).card = 0 := by omega
    rw [hcard0, zero_mul, mul_zero] at hS_le
    have : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
    omega
  · rw [pow_succ] at hS_le
    linarith
  · intro a ha
    simp only [bucket, Finset.mem_filter] at ha
    exact ha.2.1

private lemma lexProd_clique_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : SimpleGraph α} {B : SimpleGraph β}
    {S : Finset (α × β)} {C_A : Finset α} {r₁ r₂ : ℕ}
    (hCA_clq : A.IsClique (C_A : Set α)) (hCA_card : r₁ ≤ C_A.card)
    (hfib : ∀ a ∈ C_A, ∃ C_B ⊆ (S.filter (fun p => p.1 = a)).image Prod.snd,
      r₂ ≤ C_B.card ∧ B.IsClique (C_B : Set β)) :
    ∃ C ⊆ S, r₁ * r₂ ≤ C.card ∧ (lexProd A B).IsClique (C : Set (α × β)) := by
  classical
  choose C_B hCB_sub hCB_card hCB_clq using hfib
  let K : Finset (α × β) := C_A.attach.biUnion fun a => (C_B a.1 a.2).image (Prod.mk a.1)
  have hK_sub : K ⊆ S := by
    intro p hp
    simp only [K, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image] at hp
    obtain ⟨⟨a, ha⟩, b, hb, rfl⟩ := hp
    have hmem := hCB_sub a ha hb
    simp only [Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨⟨a', b'⟩, ⟨hpS, ha'⟩, hb'⟩ := hmem
    dsimp only at ha' hb'
    subst ha'; subst hb'
    exact hpS
  have hK_card : r₁ * r₂ ≤ K.card := by
    have hdisj : Set.PairwiseDisjoint (C_A.attach : Set {x // x ∈ C_A})
        (fun a => (C_B a.1 a.2).image (Prod.mk a.1)) := by
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨b₁, _, rfl⟩ := h1
      obtain ⟨b₂, _, heq⟩ := h2
      exact hne (Subtype.ext (Prod.mk.inj heq).1.symm)
    rw [Finset.card_biUnion hdisj]
    calc r₁ * r₂ ≤ C_A.card * r₂ := Nat.mul_le_mul_right r₂ hCA_card
      _ = ∑ _a ∈ C_A.attach, r₂ := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_attach]
      _ ≤ ∑ a ∈ C_A.attach, ((C_B a.1 a.2).image (Prod.mk a.1)).card := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          exact hCB_card a.1 a.2
  have hK_clq : (lexProd A B).IsClique (K : Set (α × β)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, K, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_image] at hp₁ hp₂
    obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁, rfl⟩ := hp₁
    obtain ⟨⟨a₂, ha₂⟩, b₂, hb₂, rfl⟩ := hp₂
    by_cases ha : a₁ = a₂
    · subst ha
      have hb_ne : b₁ ≠ b₂ := fun h => hne (by rw [h])
      exact Or.inr ⟨rfl, hCB_clq a₁ ha₁ hb₁ hb₂ hb_ne⟩
    · exact Or.inl (hCA_clq ha₁ ha₂ ha)
  exact ⟨K, hK_sub, hK_card, hK_clq⟩

private lemma lexPow_clique {n m₀ m₁ R L : ℕ} (G : SimpleGraph (Fin n))
    (hm₀ : 1 ≤ m₀) (hm₁ : 2 ≤ m₁) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hG₁ : ∀ S : Finset (Fin n), S.card = m₁ → ∃ C ⊆ S, R ≤ C.card ∧ G.IsClique (C : Set (Fin n)))
    (hG₀ : ∀ S : Finset (Fin n), S.card = m₀ → ∃ C ⊆ S, 2 ≤ C.card ∧ G.IsClique (C : Set (Fin n))) :
    ∀ (ℓ k : ℕ) (S : Finset (LexVert n ℓ)),
      S.card < 2 ^ L → (2 * L * m₀) ^ ℓ * m₁ ^ k ≤ S.card →
      ∃ C ⊆ S, min R (2 ^ k) ≤ C.card ∧ (lexPow G ℓ).IsClique (C : Set (LexVert n ℓ)) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro k S _ hSge
    cases k with
    | zero =>
      have hSne : S.Nonempty := Finset.card_pos.mp (by simpa using hSge)
      obtain ⟨v, hv⟩ := hSne
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, by simp⟩
      simp
    | succ k =>
      have hSle1 : S.card ≤ 1 := by
        calc S.card ≤ Fintype.card (LexVert n 0) := Finset.card_le_univ S
          _ = 1 := by simp [card_lexVert]
      have hge2 : 2 ≤ m₁ ^ (k + 1) := by
        calc 2 ≤ m₁ := hm₁
          _ = m₁ ^ 1 := (pow_one m₁).symm
          _ ≤ m₁ ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [pow_zero, one_mul] at hSge
      omega
  | succ ℓ ih =>
    intro k S hSlt hSge
    cases k with
    | zero =>
      have hpos : 1 ≤ (2 * L * m₀) ^ (ℓ + 1) * m₁ ^ 0 := by
        rw [pow_zero, mul_one]
        exact Nat.one_le_pow _ _ (by nlinarith)
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hSne
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, by simp⟩
      simp
    | succ k =>
      have hpos : 1 ≤ (2 * L * m₀) ^ (ℓ + 1) * m₁ ^ (k + 1) := by
        exact Nat.mul_pos (Nat.one_le_pow _ _ (by nlinarith)) (Nat.one_le_pow _ _ (by omega))
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨U, y, hUpos, hypos, hbucket, hfib_ge⟩ :=
        lexProd_dyadic_bucket (S := S) hSne hSlt
      have hxy : m₀ * (2 * L * m₀) ^ ℓ * m₁ ^ (k + 1) ≤ U.card * y := by
        have h1 : 2 * L * (m₀ * (2 * L * m₀) ^ ℓ * m₁ ^ (k + 1)) ≤ 2 * L * (U.card * y) := by
          calc 2 * L * (m₀ * (2 * L * m₀) ^ ℓ * m₁ ^ (k + 1))
              = (2 * L * m₀) ^ (ℓ + 1) * m₁ ^ (k + 1) := by rw [pow_succ']; ring
            _ ≤ S.card := hSge
            _ ≤ 2 * L * U.card * y := hbucket
            _ = 2 * L * (U.card * y) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      by_cases hx1 : m₁ ≤ U.card
      · -- Case 1: U has ≥ m₁ vertices => R-clique in G × 1-clique per fiber
        obtain ⟨U', hU'U, hU'card⟩ := Finset.exists_subset_card_eq hx1
        obtain ⟨C_A, hCA_sub, hCA_card, hCA_clq⟩ := hG₁ U' hU'card
        obtain ⟨C, hCS, hCcard, hCclq⟩ := lexProd_clique_mul (S := S) hCA_clq hCA_card (r₂ := 1)
          (fun a ha => by
            have haU : a ∈ U := hU'U (hCA_sub ha)
            have hne : ((S.filter (fun p => p.1 = a)).image Prod.snd).Nonempty :=
              Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hfib_ge a haU))
            obtain ⟨b, hb⟩ := hne
            exact ⟨{b}, Finset.singleton_subset_iff.mpr hb, by simp, by simp⟩)
        refine ⟨C, hCS, ?_, hCclq⟩
        rw [mul_one] at hCcard
        exact (min_le_left R (2 ^ (k + 1))).trans hCcard
      · by_cases hx0 : m₀ ≤ U.card
        · -- Case 2: m₀ ≤ U.card < m₁ => 2-clique in G × IH(ℓ, k) per fiber
          have hy_ge : (2 * L * m₀) ^ ℓ * m₁ ^ k ≤ y := by
            have h1 : m₁ * ((2 * L * m₀) ^ ℓ * m₁ ^ k) ≤ m₁ * y := by
              calc m₁ * ((2 * L * m₀) ^ ℓ * m₁ ^ k)
                  = (2 * L * m₀) ^ ℓ * m₁ ^ (k + 1) := by rw [pow_succ']; ring
                _ ≤ m₀ * ((2 * L * m₀) ^ ℓ * m₁ ^ (k + 1)) :=
                    Nat.le_mul_of_pos_left _ (by omega)
                _ = m₀ * (2 * L * m₀) ^ ℓ * m₁ ^ (k + 1) := by ring
                _ ≤ U.card * y := hxy
                _ ≤ m₁ * y := Nat.mul_le_mul_right y (by omega)
            exact Nat.le_of_mul_le_mul_left h1 (by omega)
          obtain ⟨U', hU'U, hU'card⟩ := Finset.exists_subset_card_eq hx0
          obtain ⟨C_A, hCA_sub, hCA_card, hCA_clq⟩ := hG₀ U' hU'card
          obtain ⟨C, hCS, hCcard, hCclq⟩ := lexProd_clique_mul (S := S) hCA_clq hCA_card
            (r₂ := min R (2 ^ k)) (fun a ha => by
              have haU : a ∈ U := hU'U (hCA_sub ha)
              let F := (S.filter (fun p => p.1 = a)).image Prod.snd
              have hF_le : F.card ≤ S.card := by
                calc F.card ≤ (S.filter (fun p => p.1 = a)).card := Finset.card_image_le
                  _ ≤ S.card := Finset.card_filter_le _ _
              exact ih k F (lt_of_le_of_lt hF_le hSlt) (hy_ge.trans (hfib_ge a haU)))
          refine ⟨C, hCS, ?_, hCclq⟩
          have hmin_le : min R (2 ^ (k + 1)) ≤ 2 * min R (2 ^ k) := by
            rw [pow_succ']
            rcases le_total R (2 ^ k) with h | h
            · rw [min_eq_left h]
              exact (min_le_left _ _).trans (by omega)
            · rw [min_eq_right h]
              exact min_le_right _ _
          exact hmin_le.trans hCcard
        · -- Case 3: U.card < m₀ => 1-clique in G × IH(ℓ, k + 1) per fiber
          have hy_ge : (2 * L * m₀) ^ ℓ * m₁ ^ (k + 1) ≤ y := by
            have h1 : m₀ * ((2 * L * m₀) ^ ℓ * m₁ ^ (k + 1)) ≤ m₀ * y := by
              calc m₀ * ((2 * L * m₀) ^ ℓ * m₁ ^ (k + 1))
                  = m₀ * (2 * L * m₀) ^ ℓ * m₁ ^ (k + 1) := by ring
                _ ≤ U.card * y := hxy
                _ ≤ m₀ * y := Nat.mul_le_mul_right y (by omega)
            exact Nat.le_of_mul_le_mul_left h1 (by omega)
          obtain ⟨a, haU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
          let F := (S.filter (fun p => p.1 = a)).image Prod.snd
          have hF_le : F.card ≤ S.card := by
            calc F.card ≤ (S.filter (fun p => p.1 = a)).card := Finset.card_image_le
              _ ≤ S.card := Finset.card_filter_le _ _
          obtain ⟨C_B, hCB_sub, hCB_card, hCB_clq⟩ :=
            ih (k + 1) F (lt_of_le_of_lt hF_le hSlt) (hy_ge.trans (hfib_ge a haU))
          obtain ⟨C, hCS, hCcard, hCclq⟩ := lexProd_clique_mul (S := S) (C_A := {a})
            (by simp) (r₁ := 1) (by simp) (r₂ := min R (2 ^ (k + 1))) (fun a' ha' => by
              rw [Finset.mem_singleton] at ha'
              subst ha'
              exact ⟨C_B, hCB_sub, hCB_card, hCB_clq⟩)
          rw [one_mul] at hCcard
          exact ⟨C, hCS, hCcard, hCclq⟩

private lemma exists_locallyRamsey_lexPow {n m₀ m₁ R ℓ N : ℕ}
    (G : SimpleGraph (Fin n))
    (hm₀ : 1 ≤ m₀) (hm₁ : 2 ≤ m₁) (hR : 1 ≤ R)
    (hG₁ : IsLocallyRamsey G m₁ R) (hG₀ : IsLocallyRamsey G m₀ 2)
    (hNle : N ≤ n ^ ℓ) :
    ∃ H : SimpleGraph (Fin N),
      IsLocallyRamsey H
        ((2 * (Nat.log 2 (n ^ ℓ) + 1) * m₀) ^ ℓ * m₁ ^ (Nat.clog 2 R)) R := by
  classical
  have hcard_le : Fintype.card (Fin N) ≤ Fintype.card (LexVert n ℓ) := by
    rw [Fintype.card_fin, card_lexVert]
    exact hNle
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let H : SimpleGraph (Fin N) := (lexPow G ℓ).comap e
  let L := Nat.log 2 (n ^ ℓ) + 1
  let k := Nat.clog 2 R
  have hL1 : 1 ≤ L := by omega
  have hRle : R ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) R
  have hmin : min R (2 ^ k) = R := min_eq_left hRle
  refine ⟨H, fun S hS => ?_⟩
  have hSe_card : (S.map e).card = (2 * L * m₀) ^ ℓ * m₁ ^ k := by
    rw [Finset.card_map, hS]
  have hSe_lt : (S.map e).card < 2 ^ L := by
    calc (S.map e).card ≤ Fintype.card (LexVert n ℓ) := Finset.card_le_univ _
      _ = n ^ ℓ := card_lexVert n ℓ
      _ < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) (n ^ ℓ)
  constructor
  · -- Clique of size ≥ R
    obtain ⟨C', hC'sub, hC'card, hC'clq⟩ :=
      lexPow_clique G hm₀ hm₁ hR hL1 (fun T hT => (hG₁ T hT).1) (fun T hT => (hG₀ T hT).1)
        ℓ k (S.map e) hSe_lt (le_of_eq hSe_card.symm)
    rw [hmin] at hC'card
    let C := S.filter (fun v => e v ∈ C')
    have hC_map : C.map e = C' := by
      ext w
      simp only [C, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hw
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp (hC'sub hw)
        exact ⟨v, ⟨hvS, hw⟩, rfl⟩
    refine ⟨C, Finset.filter_subset _ _, ?_, ?_⟩
    · rw [← Finset.card_map e, hC_map]; exact hC'card
    · intro u hu v hv huv
      simp only [Finset.mem_coe, C, Finset.mem_filter] at hu hv
      exact hC'clq hu.2 hv.2 (fun heq => huv (e.injective heq))
  · -- Independent set of size ≥ R (same lemma on Gᶜ!)
    have hGc₁ : ∀ T : Finset (Fin n), T.card = m₁ →
        ∃ C ⊆ T, R ≤ C.card ∧ Gᶜ.IsClique (C : Set (Fin n)) := by
      intro T hT
      obtain ⟨I, hIT, hIR, hIind⟩ := (hG₁ T hT).2
      exact ⟨I, hIT, hIR, (SimpleGraph.isClique_compl G).mpr hIind⟩
    have hGc₀ : ∀ T : Finset (Fin n), T.card = m₀ →
        ∃ C ⊆ T, 2 ≤ C.card ∧ Gᶜ.IsClique (C : Set (Fin n)) := by
      intro T hT
      obtain ⟨I, hIT, hI2, hIind⟩ := (hG₀ T hT).2
      exact ⟨I, hIT, hI2, (SimpleGraph.isClique_compl G).mpr hIind⟩
    obtain ⟨I', hI'sub, hI'card, hI'clq⟩ :=
      lexPow_clique Gᶜ hm₀ hm₁ hR hL1 hGc₁ hGc₀
        ℓ k (S.map e) hSe_lt (le_of_eq hSe_card.symm)
    rw [hmin] at hI'card
    rw [← lexPow_compl G ℓ, SimpleGraph.isClique_compl] at hI'clq
    let I := S.filter (fun v => e v ∈ I')
    have hI_map : I.map e = I' := by
      ext w
      simp only [I, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hw
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp (hI'sub hw)
        exact ⟨v, ⟨hvS, hw⟩, rfl⟩
    refine ⟨I, Finset.filter_subset _ _, ?_, ?_⟩
    · rw [← Finset.card_map e, hI_map]; exact hI'card
    · rw [SimpleGraph.isIndepSet_iff]
      intro u hu v hv huv
      simp only [Finset.mem_coe, I, Finset.mem_filter] at hu hv
      exact (SimpleGraph.isIndepSet_iff _).mp hI'clq hu.2 hv.2 (fun heq => huv (e.injective heq))

/-! ### Part 2C: Inductive construction and Alon–Bucić–Sudakov (2021) Theorem 2 -/

private lemma base_locallyRamsey {N R : ℕ} (hNR : 2 * R ≤ N) :
    ∃ G : SimpleGraph (Fin N), IsLocallyRamsey G N R := by
  let G : SimpleGraph (Fin N) :=
    { Adj := fun i j => i ≠ j ∧ i.1 < N / 2 ∧ j.1 < N / 2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨G, fun S hS => ?_⟩
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hS)
  subst hSuniv
  let C : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < N / 2)
  let I : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => N / 2 ≤ i.1)
  have hCcard : C.card = N / 2 := by
    have hbij : C.card = (Finset.univ : Finset (Fin (N / 2))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro j _
        refine ⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_self N 2)⟩, ?_, Fin.ext rfl⟩
        simp [C, j.2]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hIcard : I.card = N - N / 2 := by
    have hEq : I = Finset.univ \ C := by
      ext i; simp [I, C]
    rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin,
      hCcard]
  constructor
  · refine ⟨C, Finset.subset_univ C, by omega, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact ⟨huv, hu, hv⟩
  · refine ⟨I, Finset.subset_univ I, by omega, ?_⟩
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have := hadj.2.1
    omega

private noncomputable def budgetB (R N t : ℕ) : ℝ :=
  Real.logb 2 (R : ℝ) + (t : ℝ) * (Real.logb 2 (Real.logb 2 (N : ℝ)) + 10)

private lemma nat_log_le_logb {n : ℕ} (hn : 1 ≤ n) : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  exact h2

private lemma nat_clog_le_logb_add_one {R : ℕ} (hR : 1 ≤ R) :
    (Nat.clog 2 R : ℝ) ≤ Real.logb 2 (R : ℝ) + 1 := by
  have h1 : Nat.clog 2 R ≤ Nat.log 2 R + 1 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) R)
  have h2 : (Nat.clog 2 R : ℝ) ≤ (Nat.log 2 R : ℝ) + 1 := by exact_mod_cast h1
  linarith [nat_log_le_logb hR]

private lemma logb_lexPow_step_bound {t N n R ℓ m₁ : ℕ}
    (ht1 : 1 ≤ t) (hR : 2 ≤ R) (hn4 : 4 ≤ n) (hm₁2 : 2 ≤ m₁) (hℓ2 : 2 ≤ ℓ)
    {x : ℝ} (hx_ge : 400 ≤ x)
    (hx_pow : x ^ (t + 1) = Real.logb 2 (N : ℝ))
    (hℓ_le_2x : (ℓ : ℝ) ≤ 2 * x)
    (hlogn_le_add : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (N : ℝ) / (ℓ : ℝ) + 1)
    (hlogn_le_LN : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (N : ℝ))
    (hB_ge : 25 ≤ budgetB R N (t + 1))
    (hlogm₁_ub : Real.logb 2 (m₁ : ℝ) ≤ 4 ^ t * (budgetB R N (t + 1)) ^ t * (2 * x)) :
    let L := Nat.log 2 (n ^ ℓ) + 1
    let m₀ := 50 * R * (Nat.log 2 n + 1)
    let k_clog := Nat.clog 2 R
    let M := (2 * L * m₀) ^ ℓ * m₁ ^ k_clog
    2 ≤ M ∧ Real.logb 2 (M : ℝ) ≤ 4 ^ (t + 1) * (budgetB R N (t + 1)) ^ (t + 1) * x := by
  intro L m₀ k_clog M
  set LN : ℝ := Real.logb 2 (N : ℝ)
  have hx_pos : 0 < x := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hLN4 : 4 ≤ LN := by
    have : (400 : ℝ) ^ 1 ≤ x ^ (t + 1) := by
      calc (400 : ℝ) ^ 1 ≤ (400 : ℝ) ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ x ^ (t + 1) := pow_le_pow_left₀ (by norm_num) hx_ge (t + 1)
    linarith [hx_pow]
  have hLn1 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
  have hm₀1 : 1 ≤ m₀ := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hLn1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have h2Lm₀1 : 1 ≤ 2 * L * m₀ := Nat.mul_pos (Nat.mul_pos (by norm_num) hL1) hm₀1
  have hM2 : 2 ≤ M := by
    have h1 : 1 ≤ (2 * L * m₀) ^ ℓ := Nat.one_le_pow _ _ h2Lm₀1
    have hk1 : 1 ≤ k_clog := by
      by_contra h0
      have hk0 : k_clog = 0 := by omega
      have hle : R ≤ 2 ^ k_clog := Nat.le_pow_clog (by norm_num : 1 < 2) R
      rw [hk0, pow_zero] at hle
      omega
    have h2 : 2 ≤ m₁ ^ k_clog := by
      calc 2 ≤ m₁ := hm₁2
        _ = m₁ ^ 1 := (pow_one m₁).symm
        _ ≤ m₁ ^ k_clog := Nat.pow_le_pow_right (by omega) hk1
    exact le_trans h2 (Nat.le_mul_of_pos_left _ h1)
  refine ⟨hM2, ?_⟩
  have hLn_le : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * LN := by
    have h1 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := nat_log_le_logb (by omega)
    push_cast
    linarith
  have hL_le : (L : ℝ) ≤ 3 * LN := by
    have hnℓ_pos : 1 ≤ n ^ ℓ := Nat.one_le_pow _ _ (by omega)
    have hlog_nℓ : (Nat.log 2 (n ^ ℓ) : ℝ) ≤ (ℓ : ℝ) * Real.logb 2 (n : ℝ) := by
      calc (Nat.log 2 (n ^ ℓ) : ℝ) ≤ Real.logb 2 ((n ^ ℓ : ℕ) : ℝ) := nat_log_le_logb hnℓ_pos
        _ = Real.logb 2 ((n : ℝ) ^ ℓ) := by push_cast; rfl
        _ = (ℓ : ℝ) * Real.logb 2 (n : ℝ) := Real.logb_pow 2 (n : ℝ) ℓ
    have hℓ_le_LN : (ℓ : ℝ) ≤ LN := by
      have hx2_le : x ^ 2 ≤ LN := by
        calc x ^ 2 ≤ x ^ (t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
          _ = LN := hx_pow
      nlinarith
    have hℓ_logn : (ℓ : ℝ) * Real.logb 2 (n : ℝ) ≤ 2 * LN := by
      calc (ℓ : ℝ) * Real.logb 2 (n : ℝ)
          ≤ (ℓ : ℝ) * (LN / (ℓ : ℝ) + 1) := mul_le_mul_of_nonneg_left hlogn_le_add hℓ_pos.le
        _ = LN + (ℓ : ℝ) := by field_simp
        _ ≤ 2 * LN := by linarith
    have hLcast : (L : ℝ) = (Nat.log 2 (n ^ ℓ) : ℝ) + 1 := by dsimp [L]; push_cast; rfl
    linarith
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀1
  have hlog_term1 : Real.logb 2 ((2 * L * m₀ : ℕ) : ℝ) ≤ budgetB R N (t + 1) := by
    have hprod_le : ((2 * L * m₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) * (R : ℝ) * LN ^ 2 := by
      have hm₀_le : (m₀ : ℝ) ≤ 100 * (R : ℝ) * LN := by
        have hcast : (m₀ : ℝ) = 50 * (R : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
          dsimp [m₀]; push_cast; ring
        rw [hcast]
        have hRnn : (0 : ℝ) ≤ (R : ℝ) := by positivity
        nlinarith
      have h1 : (2 * (L : ℝ)) * (m₀ : ℝ) ≤ (6 * LN) * (100 * (R : ℝ) * LN) :=
        mul_le_mul (by linarith) hm₀_le hm₀_pos.le (by positivity)
      have hcast : ((2 * L * m₀ : ℕ) : ℝ) = 2 * (L : ℝ) * (m₀ : ℝ) := by push_cast; ring
      rw [hcast]
      have hposRLN : (0 : ℝ) ≤ (R : ℝ) * LN ^ 2 := by positivity
      norm_num
      nlinarith
    have hlog_le : Real.logb 2 ((2 * L * m₀ : ℕ) : ℝ) ≤
        11 + Real.logb 2 (R : ℝ) + 2 * Real.logb 2 LN := by
      have h2Lm₀_pos : (0 : ℝ) < ((2 * L * m₀ : ℕ) : ℝ) := by exact_mod_cast h2Lm₀1
      calc Real.logb 2 ((2 * L * m₀ : ℕ) : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (11 : ℕ) * (R : ℝ) * LN ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) h2Lm₀_pos hprod_le
        _ = Real.logb 2 ((2 : ℝ) ^ (11 : ℕ)) + Real.logb 2 (R : ℝ) + Real.logb 2 (LN ^ 2) := by
            rw [Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by positivity)]
        _ = 11 + Real.logb 2 (R : ℝ) + 2 * Real.logb 2 LN := by
            rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
    have hlogLN_nn : 0 ≤ Real.logb 2 LN := Real.logb_nonneg (by norm_num) (by linarith)
    dsimp [budgetB]
    have ht2 : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t + 1 by omega)
    nlinarith
  have hk_le_B : (k_clog : ℝ) ≤ budgetB R N (t + 1) := by
    have h1 := nat_clog_le_logb_add_one (show 1 ≤ R by omega)
    have hlogLN_nn : 0 ≤ Real.logb 2 LN := Real.logb_nonneg (by norm_num) (by linarith)
    dsimp [budgetB]
    have ht1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ t + 1 by omega)
    nlinarith
  have hlogM_eq : Real.logb 2 (M : ℝ) =
      (ℓ : ℝ) * Real.logb 2 ((2 * L * m₀ : ℕ) : ℝ) + (k_clog : ℝ) * Real.logb 2 (m₁ : ℝ) := by
    have hMcast : (M : ℝ) = ((2 * L * m₀ : ℕ) : ℝ) ^ ℓ * (m₁ : ℝ) ^ k_clog := by
      dsimp [M]; push_cast; rfl
    have h2Lm₀_pos : (0 : ℝ) < ((2 * L * m₀ : ℕ) : ℝ) := by exact_mod_cast h2Lm₀1
    rw [hMcast, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
  have hterm1 : (ℓ : ℝ) * Real.logb 2 ((2 * L * m₀ : ℕ) : ℝ) ≤
      2 * (budgetB R N (t + 1)) ^ (t + 1) * x := by
    have hBpow : budgetB R N (t + 1) ≤ (budgetB R N (t + 1)) ^ (t + 1) := by
      calc budgetB R N (t + 1) = (budgetB R N (t + 1)) ^ 1 := (pow_one _).symm
        _ ≤ (budgetB R N (t + 1)) ^ (t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h1 : (ℓ : ℝ) * Real.logb 2 ((2 * L * m₀ : ℕ) : ℝ) ≤ (2 * x) * budgetB R N (t + 1) := by
      have hlog_nn : 0 ≤ Real.logb 2 ((2 * L * m₀ : ℕ) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast h2Lm₀1)
      exact mul_le_mul hℓ_le_2x hlog_term1 hlog_nn (by positivity)
    nlinarith
  have hterm2 : (k_clog : ℝ) * Real.logb 2 (m₁ : ℝ) ≤
      2 * 4 ^ t * (budgetB R N (t + 1)) ^ (t + 1) * x := by
    have hlogm₁_nn : 0 ≤ Real.logb 2 (m₁ : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ m₁ by omega))
    calc (k_clog : ℝ) * Real.logb 2 (m₁ : ℝ)
        ≤ budgetB R N (t + 1) * (4 ^ t * (budgetB R N (t + 1)) ^ t * (2 * x)) :=
          mul_le_mul hk_le_B hlogm₁_ub hlogm₁_nn (by linarith)
      _ = 2 * 4 ^ t * (budgetB R N (t + 1)) ^ (t + 1) * x := by rw [pow_succ']; ring
  have hcoeff : (2 : ℝ) + 2 * (4 : ℝ) ^ t ≤ (4 : ℝ) ^ (t + 1) := by
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    rw [pow_succ']
    linarith
  have hBx_nn : 0 ≤ (budgetB R N (t + 1)) ^ (t + 1) * x := by positivity
  rw [hlogM_eq]
  calc (ℓ : ℝ) * Real.logb 2 ((2 * L * m₀ : ℕ) : ℝ) + (k_clog : ℝ) * Real.logb 2 (m₁ : ℝ)
      ≤ 2 * (budgetB R N (t + 1)) ^ (t + 1) * x +
          2 * (4 : ℝ) ^ t * (budgetB R N (t + 1)) ^ (t + 1) * x := add_le_add hterm1 hterm2
    _ = (2 + 2 * (4 : ℝ) ^ t) * ((budgetB R N (t + 1)) ^ (t + 1) * x) := by ring
    _ ≤ (4 : ℝ) ^ (t + 1) * ((budgetB R N (t + 1)) ^ (t + 1) * x) :=
        mul_le_mul_of_nonneg_right hcoeff hBx_nn
    _ = (4 : ℝ) ^ (t + 1) * (budgetB R N (t + 1)) ^ (t + 1) * x := by ring

private lemma exists_locallyRamsey_level :
    ∀ k : ℕ, ∀ (N R : ℕ), 2 ≤ R → 4 ≤ Real.logb 2 (N : ℝ) →
      8 * ((k + 1 : ℕ) : ℝ) * budgetB R N (k + 1) ≤
        (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) →
      ∃ (G : SimpleGraph (Fin N)) (M : ℕ), 2 ≤ M ∧ IsLocallyRamsey G M R ∧
        Real.logb 2 (M : ℝ) ≤
          4 ^ (k + 1) * (budgetB R N (k + 1)) ^ (k + 1) *
            (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro N R hR hlogN4 hINV
    have hlogR1 : (1 : ℝ) ≤ Real.logb 2 (R : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (R : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hR)
    have hloglogN : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
        _ = Real.logb 2 4 := by rw [← h4]
        _ ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlogN4
    have hBge : (1 : ℝ) ≤ budgetB R N 1 := by
      dsimp [budgetB]; push_cast; linarith
    have hINV1 : 8 * budgetB R N 1 ≤ Real.logb 2 (N : ℝ) := by
      simpa using hINV
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      by_contra h
      push Not at h
      have hN0 : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
      rw [hN0, Real.logb_zero] at hlogN4
      linarith
    have h2R_le_N : 2 * R ≤ N := by
      have hlog_le : Real.logb 2 ((2 * R : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) := by
        have h1 : Real.logb 2 ((2 * R : ℕ) : ℝ) = 1 + Real.logb 2 (R : ℝ) := by
          push_cast
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
        rw [h1]
        dsimp [budgetB] at hINV1
        push_cast at hINV1
        linarith
      have hpow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hlog_le
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos] at hpow
      exact_mod_cast hpow
    obtain ⟨G, hG⟩ := base_locallyRamsey h2R_le_N
    refine ⟨G, N, by omega, hG, ?_⟩
    simp only [zero_add, Nat.cast_one, div_one, Real.rpow_one, pow_one]
    have h4B : (1 : ℝ) ≤ 4 * budgetB R N 1 := by linarith
    exact le_mul_of_one_le_left (le_trans (by norm_num) hlogN4) h4B
  | succ k ih =>
    intro N R hR hlogN4 hINV
    let t : ℕ := k + 1
    have ht1 : 1 ≤ t := Nat.succ_pos k
    have htR_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have ht1R_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    set LN : ℝ := Real.logb 2 (N : ℝ)
    set x : ℝ := LN ^ ((1 : ℝ) / ((t + 1 : ℕ) : ℝ))
    have hLN_pos : 0 < LN := by linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      by_contra h
      push Not at h
      have hN0 : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
      have : LN = 0 := by simp [LN, hN0]
      linarith
    have hlogR1 : (1 : ℝ) ≤ Real.logb 2 (R : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (R : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hR)
    have hloglogN : (2 : ℝ) ≤ Real.logb 2 LN := by
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
        _ = Real.logb 2 4 := by norm_num
        _ ≤ Real.logb 2 LN := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hlogN4
    have hB_ge : (25 : ℝ) ≤ budgetB R N (t + 1) := by
      dsimp [budgetB]
      have ht2 : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t + 1 by omega)
      nlinarith
    have hx_ge : (400 : ℝ) ≤ x := by
      have ht2 : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t + 1 by omega)
      have : 8 * ((t + 1 : ℕ) : ℝ) * budgetB R N (t + 1) ≤ x := hINV
      nlinarith
    have hx_pos : 0 < x := by linarith
    have hx_pow : x ^ (t + 1) = LN := by
      dsimp [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLN_pos.le]
      have hne : ((t + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt ht1R_pos
      rw [one_div_mul_cancel hne, Real.rpow_one]
    let ℓ : ℕ := ⌈x⌉₊
    have hℓ_ge : x ≤ (ℓ : ℝ) := Nat.le_ceil x
    have hℓ_lt : (ℓ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    have hℓ_le_2x : (ℓ : ℝ) ≤ 2 * x := by linarith
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hℓ2 : 2 ≤ ℓ := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by linarith
      exact_mod_cast this
    let n : ℕ := ⌈(2 : ℝ) ^ (LN / (ℓ : ℝ))⌉₊
    have hn_ge_pow : (2 : ℝ) ^ (LN / (ℓ : ℝ)) ≤ (n : ℝ) := Nat.le_ceil _
    have hn_lt_add : (n : ℝ) < (2 : ℝ) ^ (LN / (ℓ : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN_le_nℓ : N ≤ n ^ ℓ := by
      have h1 : (N : ℝ) ≤ ((n : ℝ) ^ ℓ) := by
        calc (N : ℝ) = (2 : ℝ) ^ LN :=
              (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
          _ = (2 : ℝ) ^ ((LN / (ℓ : ℝ)) * (ℓ : ℝ)) := by
              rw [div_mul_cancel₀ _ (ne_of_gt hℓ_pos)]
          _ = ((2 : ℝ) ^ (LN / (ℓ : ℝ))) ^ (ℓ : ℝ) := Real.rpow_mul (by norm_num) _ _
          _ = ((2 : ℝ) ^ (LN / (ℓ : ℝ))) ^ ℓ := Real.rpow_natCast _ ℓ
          _ ≤ (n : ℝ) ^ ℓ := pow_le_pow_left₀ (by positivity) hn_ge_pow ℓ
      exact_mod_cast h1
    have hxm1_pow_le : (x - 1) ^ t ≤ LN / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓ_pos]
      have h1 : (x - 1) ^ t * (ℓ : ℝ) ≤ (x - 1) ^ t * (x + 1) :=
        mul_le_mul_of_nonneg_left hℓ_lt.le (pow_nonneg (by linarith) t)
      have h2 : (x - 1) ^ t * (x + 1) ≤ x ^ (t + 1) := by
        have ht_eq : t = k + 1 := rfl
        rw [ht_eq, pow_succ', pow_succ']
        have hsq : (x - 1) * (x + 1) ≤ x * x := by nlinarith
        have hpow : (x - 1) ^ k ≤ x ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        calc (x - 1) * (x - 1) ^ k * (x + 1)
            = ((x - 1) * (x + 1)) * (x - 1) ^ k := by ring
          _ ≤ (x * x) * x ^ k := mul_le_mul hsq hpow (pow_nonneg (by linarith) k) (by positivity)
          _ = x * (x * x ^ k) := by ring
          _ = x * x ^ (k + 1) := by rw [← pow_succ']
      linarith [hx_pow]
    have hLN_div_ge : (399 : ℝ) ≤ LN / (ℓ : ℝ) := by
      have h1 : (399 : ℝ) ^ 1 ≤ (x - 1) ^ t := by
        calc (399 : ℝ) ^ 1 ≤ (399 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht1
          _ ≤ (x - 1) ^ t := pow_le_pow_left₀ (by norm_num) (by linarith) t
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge_pow
    have hlogn_ge_div : LN / (ℓ : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hn_ge_pow
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
    have hlogn4 : 4 ≤ Real.logb 2 (n : ℝ) := by linarith
    have hn4 : 4 ≤ n := by
      have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (LN / (ℓ : ℝ)) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (LN / (ℓ : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have : (4 : ℝ) ≤ (n : ℝ) := le_trans h1 hn_ge_pow
      exact_mod_cast this
    have hlogn_le_add : Real.logb 2 (n : ℝ) ≤ LN / (ℓ : ℝ) + 1 := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (LN / (ℓ : ℝ) + 1) := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (LN / (ℓ : ℝ)) :=
          Real.one_le_rpow (by norm_num) (by linarith)
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        linarith
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos h1
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
    have hlogn_le_LN : Real.logb 2 (n : ℝ) ≤ LN := by
      have hdiv2 : LN / (ℓ : ℝ) ≤ LN / 2 := by
        have h2le : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        exact div_le_div_of_nonneg_left hLN_pos.le (by norm_num) h2le
      have hLN400 : (400 : ℝ) ≤ LN := by
        have : x ^ 1 ≤ x ^ (t + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        linarith [hx_pow]
      linarith
    have hlogn_root_ge : x - 1 ≤ (Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / (t : ℝ)) := by
      have h1 : (x - 1) ^ t ≤ Real.logb 2 (n : ℝ) := le_trans hxm1_pow_le hlogn_ge_div
      have h2 := Real.rpow_le_rpow (pow_nonneg (by linarith) t) h1 (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ x - 1),
        mul_one_div_cancel (ne_of_gt htR_pos), Real.rpow_one] at h2
      exact h2
    have hlogn_root_le : (Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / (t : ℝ)) ≤ 2 * x := by
      have hdiv_le : LN / (ℓ : ℝ) ≤ x ^ t := by
        rw [div_le_iff₀ hℓ_pos]
        calc LN = x ^ (t + 1) := hx_pow.symm
          _ = x ^ t * x := pow_succ x t
          _ ≤ x ^ t * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hℓ_ge (pow_nonneg hx_pos.le t)
      have h1 : Real.logb 2 (n : ℝ) ≤ (2 * x) ^ t := by
        have hxt_ge1 : (1 : ℝ) ≤ x ^ t := one_le_pow₀ (by linarith)
        have h2t : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht1
        rw [mul_pow]
        nlinarith
      have h2 := Real.rpow_le_rpow (by linarith) h1 (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * x),
        mul_one_div_cancel (ne_of_gt htR_pos), Real.rpow_one] at h2
      exact h2
    let Ln : ℕ := Nat.log 2 n + 1
    let r : ℕ := 100 * R * Ln
    let m₀ : ℕ := 50 * R * Ln
    have hLn_le : (Ln : ℝ) ≤ 2 * LN := by
      have h1 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := nat_log_le_logb (by omega)
      have h2 : (Ln : ℝ) = (Nat.log 2 n : ℝ) + 1 := by dsimp [Ln]; push_cast; rfl
      linarith
    have hlogr_le : Real.logb 2 (r : ℝ) ≤ Real.logb 2 (R : ℝ) + Real.logb 2 LN + 8 := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by
        have : 1 ≤ Ln := by omega
        have : 0 < r := by dsimp [r]; nlinarith
        exact_mod_cast this
      have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) * (R : ℝ) * LN := by
        have hr_cast : (r : ℝ) = 100 * (R : ℝ) * (Ln : ℝ) := by dsimp [r]; push_cast; ring
        rw [hr_cast]
        have : (0 : ℝ) ≤ (R : ℝ) := by positivity
        norm_num
        nlinarith
      calc Real.logb 2 (r : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (8 : ℕ) * (R : ℝ) * LN) :=
            Real.logb_le_logb_of_le (by norm_num) hr_pos hr_le
        _ = Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) + Real.logb 2 (R : ℝ) + Real.logb 2 LN := by
            rw [Real.logb_mul (by positivity) (ne_of_gt hLN_pos),
              Real.logb_mul (by positivity) (by positivity)]
        _ = 8 + Real.logb 2 (R : ℝ) + Real.logb 2 LN := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
        _ = Real.logb 2 (R : ℝ) + Real.logb 2 LN + 8 := by ring
    have hB_mono : budgetB r n t ≤ budgetB R N (t + 1) := by
      dsimp [budgetB]
      have hloglogn : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ Real.logb 2 LN :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hlogn_le_LN
      push_cast
      nlinarith
    have hINV_sub : 8 * (t : ℝ) * budgetB r n t ≤ (Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / (t : ℝ)) := by
      have h1 : 8 * (t : ℝ) * budgetB r n t ≤ 8 * (t : ℝ) * budgetB R N (t + 1) := by gcongr
      have h2 : 8 * (t : ℝ) * budgetB R N (t + 1) ≤ 8 * ((t + 1 : ℕ) : ℝ) * budgetB R N (t + 1) - 1 := by
        push_cast
        linarith
      linarith [hINV, hlogn_root_ge]
    have hLn1 : 1 ≤ Ln := Nat.succ_pos _
    have hm₀1 : 1 ≤ m₀ := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hLn1
    have hr2 : 2 ≤ r := by
      have : 1 ≤ r := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hLn1
      have : 100 * R * Ln ≥ 100 * 2 * 1 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hR) hLn1
      exact le_trans (by norm_num) this
    obtain ⟨G, m₁, hm₁2, hG, hlogm₁⟩ := ih n r hr2 hlogn4 hINV_sub
    obtain ⟨G', hG'1, hG'0⟩ := scrambling_lemma hn4 (by omega : 1 ≤ R) G hG
    obtain ⟨H, hH⟩ := exists_locallyRamsey_lexPow G' hm₀1 hm₁2 (by omega : 1 ≤ R) hG'1 hG'0 hN_le_nℓ
    have hlogm₁_ub : Real.logb 2 (m₁ : ℝ) ≤ 4 ^ t * (budgetB R N (t + 1)) ^ t * (2 * x) := by
      have hB_nonneg : 0 ≤ budgetB r n t := by
        dsimp [budgetB]
        have h1 : (0 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ r by omega))
        have h2 : (0 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
          Real.logb_nonneg (by norm_num) (by linarith)
        positivity
      calc Real.logb 2 (m₁ : ℝ)
          ≤ 4 ^ t * (budgetB r n t) ^ t * (Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / (t : ℝ)) := hlogm₁
        _ ≤ 4 ^ t * (budgetB R N (t + 1)) ^ t * (2 * x) := by gcongr
    have hstep := logb_lexPow_step_bound ht1 hR hn4 hm₁2 hℓ2 hx_ge hx_pow hℓ_le_2x hlogn_le_add
      hlogn_le_LN hB_ge hlogm₁_ub
    exact ⟨H, _, hstep.1, hH, hstep.2⟩

/--
Alon, Bucić, and Sudakov [ABS21] construct such a graph with
$$g(n)\leq 2^{2^{(\log\log n)^{1/2+o(1)}}}.$$

Here all logarithms are to base $2$, as in [ABS21], so the cliques and independent sets have at
least $\lceil\log_2 n\rceil$ vertices; this implies the natural-logarithm version of the problem.
The $o(1)$ is expressed as: for every $0<\varepsilon<1/2$ and all large $n$ there is such a graph
with $g(n)=\lceil 2^{2^{(\log_2\log_2 n)^{1/2+\varepsilon}}}\rceil$. This form, with the rounding,
follows from [ABS21, Theorem 2].
-/
theorem erdos_805.variants.alon_bucic_sudakov :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      IsLocallyRamsey G
        ⌈(2 : ℝ) ^ ((2 : ℝ) ^ (Real.logb 2 (Real.logb 2 n) ^ (1 / 2 + ε)))⌉₊
        ⌈Real.logb 2 n⌉₊ := by
  intro ε hε0 _
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) exp_half_le_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hu_tendsto : Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 (n : ℝ))) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp
      ((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have h_ev_u : ∀ᶠ u : ℝ in atTop,
      100 ≤ u ∧
      32 * u ^ 2 ≤ (2 : ℝ) ^ (Real.sqrt u) ∧
      5 + 2 * Real.logb 2 u ≤ u ^ ε := by
    have h1 : ∀ᶠ u : ℝ in atTop, 100 ≤ u := eventually_ge_atTop 100
    have h2 : ∀ᶠ u : ℝ in atTop, Real.log u ≤ (1 / 16 : ℝ) * u ^ (1 / 2 : ℝ) :=
      eventually_log_le_rpow (by norm_num) (1 / 16) (by norm_num)
    have h3 : ∀ᶠ u : ℝ in atTop, Real.log u ≤ (1 / 8 : ℝ) * u ^ ε :=
      eventually_log_le_rpow hε0 (1 / 8) (by norm_num)
    have h4 : ∀ᶠ u : ℝ in atTop, 10 ≤ u ^ ε :=
      (tendsto_rpow_atTop hε0).eventually (eventually_ge_atTop 10)
    filter_upwards [h1, h2, h3, h4] with u hu100 hlog_half hlog_eps hu_eps
    have hupos : 0 < u := by linarith
    have hsqrt_eq : Real.sqrt u = u ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow u
    have hsqrt_ge : (10 : ℝ) ≤ Real.sqrt u := by
      have : Real.sqrt 100 ≤ Real.sqrt u := Real.sqrt_le_sqrt hu100
      have h10 : Real.sqrt 100 = 10 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    refine ⟨hu100, ?_, ?_⟩
    · -- 32 * u ^ 2 ≤ 2 ^ sqrt u
      have hlog_32 : Real.log 32 ≤ 5 * Real.log 2 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
        push_cast; rfl
      have hlog_lhs : Real.log (32 * u ^ 2) ≤ Real.log 2 * Real.sqrt u := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        have hlog2_le : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
            _ = 1 := Real.log_exp 1
        rw [← hsqrt_eq] at hlog_half
        nlinarith
      have hexp := Real.exp_le_exp.mpr hlog_lhs
      rw [Real.exp_log (by positivity)] at hexp
      have hrhs : Real.exp (Real.log 2 * Real.sqrt u) = (2 : ℝ) ^ (Real.sqrt u) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rwa [hrhs] at hexp
    · -- 5 + 2 * logb 2 u ≤ u ^ ε
      have hlogb_le : Real.logb 2 u ≤ 2 * Real.log u := by
        rw [Real.logb]
        rw [div_le_iff₀ hlog2_pos]
        have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
        nlinarith
      linarith
  filter_upwards [hu_tendsto.eventually h_ev_u, eventually_ge_atTop 16] with
      n ⟨hu100, h32u2, h5log⟩ hn16
  set u : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  set LN : ℝ := Real.logb 2 (n : ℝ)
  set R : ℕ := ⌈LN⌉₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hLN4 : 4 ≤ LN := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
      _ = Real.logb 2 16 := by norm_num
      _ ≤ LN := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn16)
  have hLN_eq : LN = (2 : ℝ) ^ u :=
    (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
  have hR_ge : LN ≤ (R : ℝ) := Nat.le_ceil LN
  have hR_lt : (R : ℝ) < LN + 1 := Nat.ceil_lt_add_one (by linarith)
  have hR2 : 2 ≤ R := by
    have : (2 : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast this
  have hsqrt_ge : (10 : ℝ) ≤ Real.sqrt u := by
    have : Real.sqrt 100 ≤ Real.sqrt u := Real.sqrt_le_sqrt hu100
    have h10 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  let t : ℕ := ⌊Real.sqrt u⌋₊
  have ht_le : (t : ℝ) ≤ Real.sqrt u := Nat.floor_le (Real.sqrt_nonneg u)
  have ht_gt : Real.sqrt u - 1 < (t : ℝ) := Nat.sub_one_lt_floor (Real.sqrt u)
  have ht_ge_half : Real.sqrt u / 2 ≤ (t : ℝ) := by linarith
  have ht_ge1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hsqrt_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
  have hlogR_le : Real.logb 2 (R : ℝ) ≤ u + 1 := by
    have hR_le : (R : ℝ) ≤ 2 * LN := by linarith
    calc Real.logb 2 (R : ℝ) ≤ Real.logb 2 (2 * LN) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hR_le
      _ = 1 + u := by
          rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      _ = u + 1 := by ring
  have hB_le : budgetB R n t ≤ 2 * u * Real.sqrt u := by
    dsimp [budgetB]
    change Real.logb 2 (R : ℝ) + (t : ℝ) * (u + 10) ≤ 2 * u * Real.sqrt u
    have h1 : (t : ℝ) * (u + 10) ≤ Real.sqrt u * (u + 10) :=
      mul_le_mul_of_nonneg_right ht_le (by linarith)
    nlinarith
  have hLN_root_eq : LN ^ ((1 : ℝ) / (t : ℝ)) = (2 : ℝ) ^ (u / (t : ℝ)) := by
    rw [hLN_eq, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hu_div_t_ge : Real.sqrt u ≤ u / (t : ℝ) := by
    rw [le_div_iff₀ ht_pos]
    calc Real.sqrt u * (t : ℝ) ≤ Real.sqrt u * Real.sqrt u :=
          mul_le_mul_of_nonneg_left ht_le (Real.sqrt_nonneg u)
      _ = u := hsqrt_sq
  have hu_div_t_le : u / (t : ℝ) ≤ 2 * Real.sqrt u := by
    rw [div_le_iff₀ ht_pos]
    calc u = Real.sqrt u * Real.sqrt u := hsqrt_sq.symm
      _ = 2 * Real.sqrt u * (Real.sqrt u / 2) := by ring
      _ ≤ 2 * Real.sqrt u * (t : ℝ) :=
          mul_le_mul_of_nonneg_left ht_ge_half (by positivity)
  have hINV : 8 * (t : ℝ) * budgetB R n t ≤ LN ^ ((1 : ℝ) / (t : ℝ)) := by
    rw [hLN_root_eq]
    have h1 : 8 * (t : ℝ) * budgetB R n t ≤ 16 * u ^ 2 := by
      have hB_nn : 0 ≤ budgetB R n t := by
        dsimp [budgetB]
        have : 0 ≤ Real.logb 2 (R : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ R by omega))
        change 0 ≤ Real.logb 2 (R : ℝ) + (t : ℝ) * (u + 10)
        positivity
      calc 8 * (t : ℝ) * budgetB R n t
          ≤ 8 * Real.sqrt u * (2 * u * Real.sqrt u) := by gcongr
        _ = 16 * u * (Real.sqrt u * Real.sqrt u) := by ring
        _ = 16 * u ^ 2 := by rw [hsqrt_sq]; ring
    have h2 : (2 : ℝ) ^ (Real.sqrt u) ≤ (2 : ℝ) ^ (u / (t : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_div_t_ge
    nlinarith
  have ht_succ : (t - 1) + 1 = t := Nat.sub_add_cancel ht_ge1
  have hINV' : 8 * (((t - 1) + 1 : ℕ) : ℝ) * budgetB R n ((t - 1) + 1) ≤
      LN ^ ((1 : ℝ) / (((t - 1) + 1 : ℕ) : ℝ)) := by
    rw [ht_succ]; exact hINV
  obtain ⟨G, M, hM2, hGM, hlogM⟩ := exists_locallyRamsey_level (t - 1) n R hR2 hLN4 hINV'
  rw [ht_succ] at hlogM
  have hM_le : M ≤ ⌈(2 : ℝ) ^ ((2 : ℝ) ^ (u ^ (1 / 2 + ε)))⌉₊ := by
    have hlogM_le : Real.logb 2 (M : ℝ) ≤ (2 : ℝ) ^ (u ^ (1 / 2 + ε)) := by
      have h4B_le : 4 * budgetB R n t ≤ 8 * u ^ 2 := by
        have : Real.sqrt u ≤ u := by nlinarith
        nlinarith
      have h4B_nn : 0 ≤ 4 * budgetB R n t := by
        dsimp [budgetB]
        have : 0 ≤ Real.logb 2 (R : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ R by omega))
        change 0 ≤ 4 * (Real.logb 2 (R : ℝ) + (t : ℝ) * (u + 10))
        positivity
      have hpow_le : (4 : ℝ) ^ t * (budgetB R n t) ^ t ≤ (2 : ℝ) ^ ((t : ℝ) * (3 + 2 * Real.logb 2 u)) := by
        rw [← mul_pow]
        have h1 : (4 * budgetB R n t) ^ t ≤ (8 * u ^ 2) ^ t :=
          pow_le_pow_left₀ h4B_nn h4B_le t
        have h2 : (8 * u ^ 2 : ℝ) = (2 : ℝ) ^ (3 + 2 * Real.logb 2 u) := by
          have hlog : Real.logb 2 (8 * u ^ 2) = 3 + 2 * Real.logb 2 u := by
            rw [Real.logb_mul (by norm_num) (by positivity),
              show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num), Real.logb_pow]
            push_cast; ring
          rw [← hlog, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        calc (4 * budgetB R n t) ^ t ≤ (8 * u ^ 2) ^ t := h1
          _ = ((2 : ℝ) ^ (3 + 2 * Real.logb 2 u)) ^ t := by rw [h2]
          _ = ((2 : ℝ) ^ (3 + 2 * Real.logb 2 u)) ^ (t : ℝ) := (Real.rpow_natCast _ t).symm
          _ = (2 : ℝ) ^ ((3 + 2 * Real.logb 2 u) * (t : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ ((t : ℝ) * (3 + 2 * Real.logb 2 u)) := by ring_nf
      have hroot_le : LN ^ ((1 : ℝ) / (t : ℝ)) ≤ (2 : ℝ) ^ (2 * Real.sqrt u) := by
        rw [hLN_root_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_div_t_le
      have hprod_le : Real.logb 2 (M : ℝ) ≤
          (2 : ℝ) ^ ((t : ℝ) * (3 + 2 * Real.logb 2 u) + 2 * Real.sqrt u) := by
        calc Real.logb 2 (M : ℝ)
            ≤ (4 : ℝ) ^ t * (budgetB R n t) ^ t * LN ^ ((1 : ℝ) / (t : ℝ)) := hlogM
          _ ≤ (2 : ℝ) ^ ((t : ℝ) * (3 + 2 * Real.logb 2 u)) * (2 : ℝ) ^ (2 * Real.sqrt u) :=
              mul_le_mul hpow_le hroot_le (Real.rpow_nonneg (by linarith) _) (by positivity)
          _ = (2 : ℝ) ^ ((t : ℝ) * (3 + 2 * Real.logb 2 u) + 2 * Real.sqrt u) :=
              (Real.rpow_add (by norm_num) _ _).symm
      have hexp_le : (t : ℝ) * (3 + 2 * Real.logb 2 u) + 2 * Real.sqrt u ≤ u ^ (1 / 2 + ε) := by
        have hlogbu_nn : 0 ≤ Real.logb 2 u := Real.logb_nonneg (by norm_num) (by linarith)
        have h1 : (t : ℝ) * (3 + 2 * Real.logb 2 u) + 2 * Real.sqrt u ≤
            Real.sqrt u * (5 + 2 * Real.logb 2 u) := by
          have : (t : ℝ) * (3 + 2 * Real.logb 2 u) ≤ Real.sqrt u * (3 + 2 * Real.logb 2 u) :=
            mul_le_mul_of_nonneg_right ht_le (by linarith)
          linarith
        have h2 : Real.sqrt u * (5 + 2 * Real.logb 2 u) ≤ u ^ (1 / 2 + ε) := by
          rw [Real.rpow_add (by linarith : (0 : ℝ) < u), ← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left h5log (Real.sqrt_nonneg u)
        linarith
      exact hprod_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
    have hM_real : (M : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (u ^ (1 / 2 + ε))) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      calc (M : ℝ) = (2 : ℝ) ^ (Real.logb 2 (M : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hMpos).symm
        _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (u ^ (1 / 2 + ε))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogM_le
    exact Nat.le_ceil _ |> fun h => by
      have : (M : ℝ) ≤ (⌈(2 : ℝ) ^ ((2 : ℝ) ^ (u ^ (1 / 2 + ε)))⌉₊ : ℝ) := le_trans hM_real h
      exact_mod_cast this
  exact ⟨G, isLocallyRamsey_mono hGM hM_le⟩

end Erdos805

