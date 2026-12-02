module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Finset

def SubfamilyUnionFree {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ T ⊆ F.erase A, T.Nonempty → T.sup id ≠ A

end Finset

open Filter
open scoped Asymptotics

namespace Erdos1023

noncomputable def F (n : ℕ) : ℕ :=
  sSup {m | ∃ S ⊆ (Finset.Icc 1 n).powerset, S.SubfamilyUnionFree ∧ S.card = m}

/-! ### Lower bound and reduction to pair-union-free families on `Fin n` -/

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1]
  simp

private lemma choose_middle_mem_F_set (n : ℕ) :
    n.choose (n / 2) ∈
      {m | ∃ S ⊆ (Finset.Icc 1 n).powerset, S.SubfamilyUnionFree ∧ S.card = m} := by
  refine ⟨(Finset.Icc 1 n).powersetCard (n / 2), ?_, ?_, ?_⟩
  · intro A hA
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1
  · intro A hA T hT ⟨B, hB⟩ hsup
    have hBe := Finset.mem_erase.mp (hT hB)
    have hBA : B ⊆ A := hsup ▸ Finset.le_sup (f := id) hB
    have hcardA : A.card = n / 2 := (Finset.mem_powersetCard.mp hA).2
    have hcardB : B.card = n / 2 := (Finset.mem_powersetCard.mp hBe.2).2
    exact hBe.1 (Finset.eq_of_subset_of_card_le hBA (by omega))
  · rw [Finset.card_powersetCard, Nat.card_Icc]
    simp

private lemma F_set_bddAbove (n : ℕ) :
    BddAbove {m | ∃ S ⊆ (Finset.Icc 1 n).powerset, S.SubfamilyUnionFree ∧ S.card = m} := by
  refine ⟨(Finset.Icc 1 n).powerset.card, ?_⟩
  rintro m ⟨S, hS, _, rfl⟩
  exact Finset.card_le_card hS

private lemma choose_middle_le_F (n : ℕ) : n.choose (n / 2) ≤ F n :=
  le_csSup (F_set_bddAbove n) (choose_middle_mem_F_set n)

private lemma exists_optimal_family (n : ℕ) :
    ∃ S ⊆ (Finset.Icc 1 n).powerset, S.SubfamilyUnionFree ∧ S.card = F n :=
  Nat.sSup_mem ⟨_, choose_middle_mem_F_set n⟩ (F_set_bddAbove n)

private def PairUnionFree {α : Type*} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, A ⊂ C → B ⊂ C → A ∪ B ≠ C

private lemma pairUnionFree_of_subfamilyUnionFree {α : Type*} [DecidableEq α]
    {S : Finset (Finset α)} (hS : S.SubfamilyUnionFree) : PairUnionFree S := by
  intro A hA B hB C hC hAC hBC hAB
  have hT : ({A, B} : Finset (Finset α)) ⊆ S.erase C := by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hAC.ne, hA⟩
    · exact Finset.mem_erase.mpr ⟨hBC.ne, hB⟩
  have hsup : ({A, B} : Finset (Finset α)).sup id = A ∪ B := by
    simp
  exact hS C hC {A, B} hT ⟨A, by simp⟩ (hsup.trans hAB)

private lemma exists_pairUnionFree_fin (n : ℕ) :
    ∃ S : Finset (Finset (Fin n)), PairUnionFree S ∧ S.card = F n := by
  obtain ⟨S₀, hS₀_sub, hS₀_uf, hS₀_card⟩ := exists_optimal_family n
  have hS₀_puf := pairUnionFree_of_subfamilyUnionFree hS₀_uf
  let emb : Fin n ↪ ℕ := ⟨fun i => i.val + 1, fun i j h => Fin.ext (Nat.succ.inj h)⟩
  let φ : Finset (Fin n) → Finset ℕ := fun B => B.map emb
  let ψ : Finset ℕ → Finset (Fin n) := fun A => Finset.univ.filter fun i : Fin n => i.val + 1 ∈ A
  have hφψ : ∀ A ⊆ Finset.Icc 1 n, φ (ψ A) = A := by
    intro A hA
    ext x
    simp only [φ, ψ, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      have hxIcc := Finset.mem_Icc.mp (hA hx)
      refine ⟨⟨x - 1, by omega⟩, ?_, ?_⟩
      · simpa [Nat.sub_add_cancel hxIcc.1] using hx
      · change (x - 1) + 1 = x
        omega
  refine ⟨S₀.image ψ, ?_, ?_⟩
  · intro A' hA' B' hB' C' hC' hAC' hBC' hAB'
    rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    have hA_sub : A ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (hS₀_sub hA)
    have hB_sub : B ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (hS₀_sub hB)
    have hC_sub : C ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (hS₀_sub hC)
    have hAC : A ⊂ C := by
      rw [← hφψ A hA_sub, ← hφψ C hC_sub]
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.map_subset_map.mpr hAC'.subset, ?_⟩
      intro heq
      have hcard := congrArg Finset.card heq
      simp only [φ, Finset.card_map] at hcard
      exact (Finset.card_lt_card hAC').ne hcard
    have hBC : B ⊂ C := by
      rw [← hφψ B hB_sub, ← hφψ C hC_sub]
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.map_subset_map.mpr hBC'.subset, ?_⟩
      intro heq
      have hcard := congrArg Finset.card heq
      simp only [φ, Finset.card_map] at hcard
      exact (Finset.card_lt_card hBC').ne hcard
    have hAB : A ∪ B = C := by
      rw [← hφψ A hA_sub, ← hφψ B hB_sub, ← hφψ C hC_sub, ← Finset.map_union, hAB']
    exact hS₀_puf A hA B hB C hC hAC hBC hAB
  · rw [Finset.card_image_of_injOn]
    · exact hS₀_card
    · intro A hA B hB hψ
      have hA_sub : A ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (hS₀_sub hA)
      have hB_sub : B ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (hS₀_sub hB)
      rw [← hφψ A hA_sub, ← hφψ B hB_sub, hψ]

/-! ### Fourth central moment bound on `S_out` -/

private lemma sum_finset_fin_succ (n : ℕ) (f : ℕ → ℤ) :
    ∑ A : Finset (Fin (n + 1)), f A.card =
      ∑ A : Finset (Fin n), (f A.card + f (A.card + 1)) := by
  let succEmb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  let e : Finset (Fin n) ⊕ Finset (Fin n) ≃ Finset (Fin (n + 1)) :=
    { toFun := fun
        | Sum.inl A => A.map succEmb
        | Sum.inr A => insert 0 (A.map succEmb)
      invFun := fun B =>
        let B' := Finset.univ.filter fun i : Fin n => i.succ ∈ B
        if (0 : Fin (n + 1)) ∈ B then Sum.inr B' else Sum.inl B'
      left_inv := by
        rintro (A | A)
        · dsimp only
          have h0 : (0 : Fin (n + 1)) ∉ A.map succEmb := by simp [succEmb]
          simp only [h0, ↓reduceIte]
          congr 1
          ext i
          simp [succEmb]
        · dsimp only
          have h0 : (0 : Fin (n + 1)) ∈ insert (0 : Fin (n + 1)) (A.map succEmb) :=
            Finset.mem_insert_self _ _
          simp only [h0, ↓reduceIte]
          congr 1
          ext i
          simp [succEmb]
      right_inv := by
        intro B
        dsimp only
        by_cases h0 : (0 : Fin (n + 1)) ∈ B
        · simp only [h0, ↓reduceIte]
          ext x
          refine Fin.cases ?_ (fun i => ?_) x
          · simp [h0]
          · simp [succEmb]
        · simp only [h0, ↓reduceIte]
          ext x
          refine Fin.cases ?_ (fun i => ?_) x
          · simp [succEmb, h0]
          · simp [succEmb] }
  rw [← Fintype.sum_equiv e (fun x => f (e x).card) (fun B => f B.card) (fun _ => rfl)]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h0 : (0 : Fin (n + 1)) ∉ A.map succEmb := by simp [succEmb]
  simp [e, Finset.card_insert_of_notMem h0]

private lemma sum_one_finset_fin (n : ℕ) :
    ∑ _A : Finset (Fin n), (1 : ℤ) = (2 : ℤ) ^ n := by
  simp [Fintype.card_finset]

private lemma sum_sq_centered (n : ℕ) :
    ∑ A : Finset (Fin n), (2 * (A.card : ℤ) - (n : ℤ)) ^ 2 = (n : ℤ) * (2 : ℤ) ^ n := by
  induction n with
  | zero =>
    have h0 : ∀ A : Finset (Fin 0), A.card = 0 := fun A => by
      rw [Finset.eq_empty_of_isEmpty A]
      rfl
    simp [h0]
  | succ n ih =>
    rw [sum_finset_fin_succ n (fun k => (2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2)]
    have hstep : ∀ A : Finset (Fin n),
        (2 * (A.card : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2 +
          (2 * ((A.card + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2 =
          2 * (2 * (A.card : ℤ) - (n : ℤ)) ^ 2 + 2 * (1 : ℤ) := by
      intro A
      push_cast
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih, sum_one_finset_fin]
    push_cast
    ring

private lemma sum_fourth_centered (n : ℕ) :
    ∑ A : Finset (Fin n), (2 * (A.card : ℤ) - (n : ℤ)) ^ 4 =
      (3 * (n : ℤ) ^ 2 - 2 * (n : ℤ)) * (2 : ℤ) ^ n := by
  induction n with
  | zero =>
    have h0 : ∀ A : Finset (Fin 0), A.card = 0 := fun A => by
      rw [Finset.eq_empty_of_isEmpty A]
      rfl
    simp [h0]
  | succ n ih =>
    rw [sum_finset_fin_succ n (fun k => (2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 4)]
    have hstep : ∀ A : Finset (Fin n),
        (2 * (A.card : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 4 +
          (2 * ((A.card + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 4 =
          2 * (2 * (A.card : ℤ) - (n : ℤ)) ^ 4 +
            12 * (2 * (A.card : ℤ) - (n : ℤ)) ^ 2 + 2 * (1 : ℤ) := by
      intro A
      push_cast
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ih, sum_sq_centered, sum_one_finset_fin]
    push_cast
    ring

private lemma card_outer_le (n t : ℕ) (S_out : Finset (Finset (Fin n)))
    (hout : ∀ A ∈ S_out, ¬ (n ≤ 2 * A.card + 2 * t ∧ 2 * A.card ≤ n + 2 * t)) :
    (S_out.card : ℤ) * (2 * (t : ℤ)) ^ 4 ≤ 3 * (n : ℤ) ^ 2 * (2 : ℤ) ^ n := by
  have hterm : ∀ A ∈ S_out, (2 * (t : ℤ)) ^ 4 ≤ (2 * (A.card : ℤ) - (n : ℤ)) ^ 4 := by
    intro A hA
    have hne := hout A hA
    have h2 : (2 * (t : ℤ)) ^ 2 ≤ (2 * (A.card : ℤ) - (n : ℤ)) ^ 2 := by
      by_cases h1 : n ≤ 2 * A.card + 2 * t
      · have hgt : n + 2 * t < 2 * A.card := by omega
        have hgtZ : (2 * (t : ℤ)) < 2 * (A.card : ℤ) - (n : ℤ) := by omega
        nlinarith
      · have hlt : 2 * A.card + 2 * t < n := by omega
        have hltZ : 2 * (A.card : ℤ) - (n : ℤ) < -(2 * (t : ℤ)) := by omega
        nlinarith
    have hsq1 : 0 ≤ (2 * (t : ℤ)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (2 * (A.card : ℤ) - (n : ℤ)) ^ 2 := sq_nonneg _
    nlinarith [show (2 * (t : ℤ)) ^ 4 = ((2 * (t : ℤ)) ^ 2) ^ 2 by ring,
      show (2 * (A.card : ℤ) - (n : ℤ)) ^ 4 = ((2 * (A.card : ℤ) - (n : ℤ)) ^ 2) ^ 2 by ring]
  calc
    (S_out.card : ℤ) * (2 * (t : ℤ)) ^ 4
      = ∑ _A ∈ S_out, (2 * (t : ℤ)) ^ 4 := by simp
    _ ≤ ∑ A ∈ S_out, (2 * (A.card : ℤ) - (n : ℤ)) ^ 4 := Finset.sum_le_sum hterm
    _ ≤ ∑ A : Finset (Fin n), (2 * (A.card : ℤ) - (n : ℤ)) ^ 4 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun A => ?_
        have : (2 * (A.card : ℤ) - (n : ℤ)) ^ 4 = ((2 * (A.card : ℤ) - (n : ℤ)) ^ 2) ^ 2 := by ring
        rw [this]
        exact sq_nonneg _
    _ = (3 * (n : ℤ) ^ 2 - 2 * (n : ℤ)) * (2 : ℤ) ^ n := sum_fourth_centered n
    _ ≤ 3 * (n : ℤ) ^ 2 * (2 : ℤ) ^ n := by
        have h2n : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
        nlinarith

/-! ### Katona's circle lemma and bound on `S_mid` -/

private def prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => i.val < k).map π.toEmbedding

private lemma mem_prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    x ∈ prefixSet π k ↔ ∃ i : Fin n, i.val < k ∧ π i = x := by
  constructor
  · intro hx
    rw [prefixSet, Finset.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

private lemma card_prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (prefixSet π k).card = k := by
  rw [prefixSet, Finset.card_map]
  have hbij : (Finset.univ.filter fun i : Fin n => i.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h
      exact Fin.ext h
    · intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      exact ⟨⟨r, lt_of_lt_of_le hrk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma prefixSet_subset_of_le {n : ℕ} (π : Equiv.Perm (Fin n)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    prefixSet π k₁ ⊆ prefixSet π k₂ := by
  intro x hx
  rcases (mem_prefixSet π k₁ x).mp hx with ⟨i, hi, rfl⟩
  exact (mem_prefixSet π k₂ (π i)).mpr ⟨i, lt_of_lt_of_le hi h, rfl⟩

private lemma prefixSet_ssubset_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {k₁ k₂ : ℕ}
    (h : k₁ < k₂) (hk₂ : k₂ ≤ n) : prefixSet π k₁ ⊂ prefixSet π k₂ := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨prefixSet_subset_of_le π h.le, ?_⟩
  intro heq
  have hc := congrArg Finset.card heq
  rw [card_prefixSet π (h.le.trans hk₂), card_prefixSet π hk₂] at hc
  omega

private lemma prefixSet_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (C : Finset (Fin n)) :
    prefixSet π C.card = C ↔ ∀ i : Fin n, i.val < C.card → π i ∈ C := by
  have hm : C.card ≤ n := by simpa using C.card_le_univ
  constructor
  · intro h i hi
    rw [← h]
    exact (mem_prefixSet π C.card (π i)).mpr ⟨i, hi, rfl⟩
  · intro h
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_prefixSet π hm])
    intro x hx
    rcases (mem_prefixSet π C.card x).mp hx with ⟨i, hi, rfl⟩
    exact h i hi

private lemma card_perm_prefix_eq {n : ℕ} (C : Finset (Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => prefixSet π C.card = C).card =
      C.card.factorial * (n - C.card).factorial := by
  classical
  let m := C.card
  have hm : m ≤ n := by simpa [m] using C.card_le_univ
  have hcardC : Fintype.card {x : Fin n // x ∈ C} = m := by
    rw [Fintype.card_coe]
  have hcardCc : Fintype.card {x : Fin n // x ∉ C} = n - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : {π : Equiv.Perm (Fin n) // prefixSet π m = C} ≃
      (Fin m ≃ {x : Fin n // x ∈ C}) × (Fin (n - m) ≃ {x : Fin n // x ∉ C}) :=
    { toFun := fun ⟨π, hπ⟩ =>
        let hmem := (prefixSet_eq_iff π C).mp hπ
        let f₁ : Fin m → {x : Fin n // x ∈ C} := fun i =>
          ⟨π ⟨i.val, lt_of_lt_of_le i.isLt hm⟩, hmem _ i.isLt⟩
        have hf₁ : Function.Bijective f₁ := by
          refine (Fintype.bijective_iff_injective_and_card f₁).mpr ⟨?_, by simp [hcardC]⟩
          intro i j h
          have hp := π.injective (congrArg Subtype.val h)
          exact Fin.ext (Fin.mk.inj hp)
        let f₂ : Fin (n - m) → {x : Fin n // x ∉ C} := fun j =>
          ⟨π ⟨m + j.val, by omega⟩, by
            intro hx
            have hx' : π ⟨m + j.val, by omega⟩ ∈ prefixSet π m := hπ.symm ▸ hx
            rcases (mem_prefixSet π m _).mp hx' with ⟨i, hi, heq⟩
            have hv := congrArg Fin.val (π.injective heq)
            dsimp at hv
            omega⟩
        have hf₂ : Function.Bijective f₂ := by
          refine (Fintype.bijective_iff_injective_and_card f₂).mpr ⟨?_, by simp [hcardCc]⟩
          intro i j h
          have hp := π.injective (congrArg Subtype.val h)
          have hv := congrArg Fin.val hp
          dsimp at hv
          exact Fin.ext (by omega)
        (Equiv.ofBijective f₁ hf₁, Equiv.ofBijective f₂ hf₂)
      invFun := fun ⟨σ, τ⟩ =>
        let g : Fin n → Fin n := fun i =>
          if h : i.val < m then (σ ⟨i.val, h⟩).val else (τ ⟨i.val - m, by omega⟩).val
        have hg_inj : Function.Injective g := by
          intro i₁ i₂ h
          dsimp [g] at h
          split_ifs at h with h₁ h₂ h₂
          · have hs : σ ⟨i₁.val, h₁⟩ = σ ⟨i₂.val, h₂⟩ := Subtype.ext h
            have hi := congrArg Fin.val (σ.injective hs)
            exact Fin.ext hi
          · exact ((τ ⟨i₂.val - m, by omega⟩).2 (h ▸ (σ ⟨i₁.val, h₁⟩).2)).elim
          · exact ((τ ⟨i₁.val - m, by omega⟩).2 (h.symm ▸ (σ ⟨i₂.val, h₂⟩).2)).elim
          · have ht : τ ⟨i₁.val - m, by omega⟩ = τ ⟨i₂.val - m, by omega⟩ := Subtype.ext h
            have hi := congrArg Fin.val (τ.injective ht)
            dsimp at hi
            exact Fin.ext (by omega)
        let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        ⟨π, (prefixSet_eq_iff π C).mpr fun i hi => by
          change g i ∈ C
          have him : i.val < m := hi
          simp only [g, him, ↓reduceDIte]
          exact (σ ⟨i.val, him⟩).2⟩
      left_inv := by
        rintro ⟨π, hπ⟩
        apply Subtype.ext
        refine Equiv.ext fun i => ?_
        change (if h : i.val < m then π ⟨i.val, lt_of_lt_of_le h hm⟩
          else π ⟨m + (i.val - m), by omega⟩) = π i
        split_ifs with h
        · congr 1
        · congr 1
          exact Fin.ext (by dsimp; omega)
      right_inv := by
        rintro ⟨σ, τ⟩
        apply Prod.ext
        · refine Equiv.ext fun i => Subtype.ext ?_
          change (if h : i.val < m then (σ ⟨i.val, h⟩).val else _ : Fin n) = (σ i).val
          simp only [i.isLt, ↓reduceDIte]
        · refine Equiv.ext fun j => Subtype.ext ?_
          change (if h : m + j.val < m then _ else (τ ⟨m + j.val - m, by omega⟩).val : Fin n) =
            (τ j).val
          have hnot : ¬ (m + j.val < m) := by omega
          simp only [hnot, ↓reduceDIte]
          have hj : (⟨m + j.val - m, by omega⟩ : Fin (n - m)) = j := Fin.ext (by dsimp; omega)
          rw [hj] }
  have h1 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => prefixSet π m = C).card =
      Fintype.card {π : Equiv.Perm (Fin n) // prefixSet π m = C} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_prod]
  have e₁ : Fin m ≃ {x : Fin n // x ∈ C} := Fintype.equivOfCardEq (by simp [hcardC])
  have e₂ : Fin (n - m) ≃ {x : Fin n // x ∉ C} := Fintype.equivOfCardEq (by simp [hcardCc])
  have hc₁ : Fintype.card (Fin m ≃ {x : Fin n // x ∈ C}) = m.factorial := by
    have hcongr : (Fin m ≃ {x : Fin n // x ∈ C}) ≃ Equiv.Perm (Fin m) :=
      { toFun := fun σ => σ.trans e₁.symm
        invFun := fun σ => σ.trans e₁
        left_inv := fun σ => by ext x; simp
        right_inv := fun σ => by ext x; simp }
    rw [Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]
  have hc₂ : Fintype.card (Fin (n - m) ≃ {x : Fin n // x ∉ C}) = (n - m).factorial := by
    have hcongr : (Fin (n - m) ≃ {x : Fin n // x ∉ C}) ≃ Equiv.Perm (Fin (n - m)) :=
      { toFun := fun τ => τ.trans e₂.symm
        invFun := fun τ => τ.trans e₂
        left_inv := fun τ => by ext x; simp
        right_inv := fun τ => by ext x; simp }
    rw [Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]
  rw [hc₁, hc₂]

private def cycShift {n m : ℕ} (hm : m ≤ n) (j : Fin m) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val < m then
      ⟨(i.val + j.val) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hm⟩
    else i
  invFun i :=
    if h : i.val < m then
      ⟨(i.val + (m - j.val)) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hm⟩
    else i
  left_inv i := by
    by_cases h : i.val < m
    · have hlt : (i.val + j.val) % m < m := Nat.mod_lt _ (by omega)
      simp only [h, hlt, ↓reduceDIte]
      apply Fin.ext
      dsimp
      rw [Nat.mod_add_mod, show i.val + j.val + (m - j.val) = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    by_cases h : i.val < m
    · have hlt : (i.val + (m - j.val)) % m < m := Nat.mod_lt _ (by omega)
      simp only [h, hlt, ↓reduceDIte]
      apply Fin.ext
      dsimp
      rw [Nat.mod_add_mod, show i.val + (m - j.val) + j.val = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · simp only [h, ↓reduceDIte]

private lemma prefixSet_cycShift_trans {n m : ℕ} (hm : m ≤ n) (j : Fin m)
    (π : Equiv.Perm (Fin n)) :
    prefixSet ((cycShift hm j).trans π) m = prefixSet π m := by
  ext x
  simp only [mem_prefixSet, Equiv.trans_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨cycShift hm j i, ?_, rfl⟩
    simp only [cycShift, Equiv.coe_fn_mk, hi, ↓reduceDIte]
    exact Nat.mod_lt _ (by omega)
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(cycShift hm j).symm i, ?_, by simp⟩
    simp only [cycShift, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]
    exact Nat.mod_lt _ (by omega)

private def IsGood {n : ℕ} (S_mid : Finset (Finset (Fin n)))
    (π : Equiv.Perm (Fin n)) (C : Finset (Fin n)) : Prop :=
  C ∈ S_mid ∧ prefixSet π C.card = C ∧
    ∀ A ∈ S_mid, A ⊂ C → prefixSet π A.card ≠ A

private instance instDecidableIsGood {n : ℕ} (S_mid : Finset (Finset (Fin n)))
    (π : Equiv.Perm (Fin n)) (C : Finset (Fin n)) : Decidable (IsGood S_mid π C) := by
  unfold IsGood
  infer_instance

private lemma isGood_unique {n : ℕ} {S_mid : Finset (Finset (Fin n))}
    {π : Equiv.Perm (Fin n)} {C₁ C₂ : Finset (Fin n)}
    (h₁ : IsGood S_mid π C₁) (h₂ : IsGood S_mid π C₂) : C₁ = C₂ := by
  rcases lt_trichotomy C₁.card C₂.card with hlt | heq | hgt
  · have hss : C₁ ⊂ C₂ := by
      rw [← h₁.2.1, ← h₂.2.1]
      exact prefixSet_ssubset_of_lt π hlt (by simpa using C₂.card_le_univ)
    exact (h₂.2.2 C₁ h₁.1 hss h₁.2.1).elim
  · rw [← h₁.2.1, heq, h₂.2.1]
  · have hss : C₂ ⊂ C₁ := by
      rw [← h₂.2.1, ← h₁.2.1]
      exact prefixSet_ssubset_of_lt π hgt (by simpa using C₁.card_le_univ)
    exact (h₁.2.2 C₂ h₂.1 hss h₂.2.1).elim

private lemma sum_card_good_le_factorial {n : ℕ} (S_mid : Finset (Finset (Fin n))) :
    ∑ C ∈ S_mid,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsGood S_mid π C).card ≤
      n.factorial := by
  let G : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun C => Finset.univ.filter fun π => IsGood S_mid π C
  have hdisj : (S_mid : Set (Finset (Fin n))).PairwiseDisjoint G := by
    intro C₁ _ C₂ _ hne
    change Disjoint (G C₁) (G C₂)
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    exact hne (isGood_unique (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
  calc
    ∑ C ∈ S_mid, (G C).card = (S_mid.biUnion G).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma card_bad_shifts_le {n t : ℕ}
    {S_mid : Finset (Finset (Fin n))} (huf : PairUnionFree S_mid)
    (hmid : ∀ A ∈ S_mid, n ≤ 2 * A.card + 2 * t ∧ 2 * A.card ≤ n + 2 * t)
    {C : Finset (Fin n)} (hC : C ∈ S_mid)
    (hm : C.card ≤ n) (hm_ge : 2 * t ≤ C.card) (hm_pos : 0 < C.card)
    {π : Equiv.Perm (Fin n)} (hπ : prefixSet π C.card = C) :
    (Finset.univ.filter fun j : Fin C.card =>
      ¬ IsGood S_mid ((cycShift hm j).trans π) C).card ≤ 4 * t := by
  set m := C.card with hm_def
  let bad : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m => ¬ IsGood S_mid ((cycShift hm j).trans π) C
  change bad.card ≤ 4 * t
  by_cases hne : bad.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hbad_witness : ∀ j ∈ bad,
        ∃ A ∈ S_mid, A ⊂ C ∧ prefixSet ((cycShift hm j).trans π) A.card = A := by
      intro j hj
      have hng := (Finset.mem_filter.mp hj).2
      have hpref : prefixSet ((cycShift hm j).trans π) m = C := by
        rw [prefixSet_cycShift_trans hm j π, hπ]
      unfold IsGood at hng
      push Not at hng
      exact hng hC hpref
    have hdiff_idx : ∀ (j : Fin m) (A : Finset (Fin n)),
        prefixSet ((cycShift hm j).trans π) A.card = A →
        ∀ x ∈ C, x ∉ A →
          ∃ i : Fin n, A.card ≤ i.val ∧ i.val < m ∧ π (cycShift hm j i) = x := by
      intro j A hA x hxC hxA
      have hpref : prefixSet ((cycShift hm j).trans π) m = C := by
        rw [prefixSet_cycShift_trans hm j π, hπ]
      rw [← hpref] at hxC
      rcases (mem_prefixSet _ m x).mp hxC with ⟨i, him, hix⟩
      refine ⟨i, ?_, him, hix⟩
      by_contra hlt
      push Not at hlt
      apply hxA
      rw [← hA]
      exact (mem_prefixSet _ A.card x).mpr ⟨i, hlt, hix⟩
    obtain ⟨A₀, hA₀, hA₀_ss, hA₀_pref⟩ := hbad_witness j₀ hj₀
    have hA₀_gap : m - A₀.card ≤ 2 * t := by
      have h1 := hmid A₀ hA₀
      have h2 := hmid C hC
      omega
    let f : Fin (4 * t) → Fin m := fun k =>
      ⟨(j₀.val + m - 2 * t + k.val) % m, Nat.mod_lt _ hm_pos⟩
    have hsub : bad ⊆ Finset.univ.image f := by
      intro j hj
      obtain ⟨A, hA, hA_ss, hA_pref⟩ := hbad_witness j hj
      have hA_gap : m - A.card ≤ 2 * t := by
        have h1 := hmid A hA
        have h2 := hmid C hC
        omega
      have hunion_ne : A₀ ∪ A ≠ C := huf A₀ hA₀ A hA C hC hA₀_ss hA_ss
      have hunion_sub : A₀ ∪ A ⊆ C := Finset.union_subset hA₀_ss.subset hA_ss.subset
      have hss : A₀ ∪ A ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hunion_sub, hunion_ne⟩
      obtain ⟨x, hxC, hxU⟩ := Finset.exists_of_ssubset hss
      have hxA₀ : x ∉ A₀ := fun hx => hxU (Finset.mem_union_left A hx)
      have hxA : x ∉ A := fun hx => hxU (Finset.mem_union_right A₀ hx)
      obtain ⟨i₀, hi₀_ge, hi₀_lt, hi₀_eq⟩ := hdiff_idx j₀ A₀ hA₀_pref x hxC hxA₀
      obtain ⟨i, hi_ge, hi_lt, hi_eq⟩ := hdiff_idx j A hA_pref x hxC hxA
      have hshift_eq : cycShift hm j₀ i₀ = cycShift hm j i := π.injective (hi₀_eq.trans hi_eq.symm)
      have hmod : (i₀.val + j₀.val) % m = (i.val + j.val) % m := by
        have hv := congrArg Fin.val hshift_eq
        simp only [cycShift, Equiv.coe_fn_mk, hi₀_lt, hi_lt, ↓reduceDIte] at hv
        exact hv
      set r₀ := m - 1 - i₀.val
      set r := m - 1 - i.val
      have hr₀ : r₀ < 2 * t := by omega
      have hr : r < 2 * t := by omega
      set k := r + (2 * t - r₀)
      have hk : k < 4 * t := by omega
      refine Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp [f]
      set δ := r₀ + r + 1 + (m - r₀)
      have hadd : (i₀.val + j₀.val + δ) % m = (i.val + j.val + δ) % m := by
        rw [Nat.add_mod, hmod, ← Nat.add_mod]
      have hlhs : i₀.val + j₀.val + δ = (j₀.val + m - 2 * t + k) + m := by omega
      have hrhs : i.val + j.val + δ = j.val + 2 * m := by omega
      rw [hlhs, hrhs, Nat.add_mod_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt] at hadd
      exact hadd
    calc
      bad.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (4 * t))).card := Finset.card_image_le
      _ = 4 * t := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma mul_card_good_ge {n t : ℕ}
    {S_mid : Finset (Finset (Fin n))} (huf : PairUnionFree S_mid)
    (hmid : ∀ A ∈ S_mid, n ≤ 2 * A.card + 2 * t ∧ 2 * A.card ≤ n + 2 * t)
    {C : Finset (Fin n)} (hC : C ∈ S_mid)
    (hm_ge : 2 * t ≤ C.card) (hm_pos : 0 < C.card) :
    (C.card - 4 * t) * (C.card.factorial * (n - C.card).factorial) ≤
      C.card * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsGood S_mid π C).card := by
  set m := C.card with hm_def
  have hm : m ≤ n := by simpa [hm_def] using C.card_le_univ
  let H_C : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => prefixSet π m = C
  let G_C : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => IsGood S_mid π C
  have hdouble :
      ∑ π ∈ H_C,
        (Finset.univ.filter fun j : Fin m => IsGood S_mid ((cycShift hm j).trans π) C).card =
      m * G_C.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin m,
        (∑ π ∈ H_C, if IsGood S_mid ((cycShift hm j).trans π) C then 1 else 0) = G_C.card := by
      intro j
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun π _ => (cycShift hm j).trans π) ?_ ?_ ?_
      · intro π hπ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
      · intro π₁ _ π₂ _ h
        refine Equiv.ext fun i => ?_
        have := congrArg (fun e : Equiv.Perm (Fin n) => e ((cycShift hm j).symm i)) h
        simpa using this
      · intro σ hσ
        have hgood := (Finset.mem_filter.mp hσ).2
        let π := (cycShift hm j).symm.trans σ
        have hcomp : (cycShift hm j).trans π = σ := by
          refine Equiv.ext fun i => ?_
          simp [π]
        refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, hcomp⟩
        · rw [← prefixSet_cycShift_trans hm j π, hcomp]
          exact hgood.2.1
        · rw [hcomp]
          exact hgood
    simp_rw [hinner]
    simp
  have hpt : ∀ π ∈ H_C,
      m - 4 * t ≤
        (Finset.univ.filter fun j : Fin m => IsGood S_mid ((cycShift hm j).trans π) C).card := by
    intro π hπ
    have hπeq : prefixSet π m = C := (Finset.mem_filter.mp hπ).2
    have hbad : (Finset.univ.filter fun j : Fin m =>
        ¬ IsGood S_mid ((cycShift hm j).trans π) C).card ≤ 4 * t :=
      card_bad_shifts_le huf hmid hC hm hm_ge hm_pos hπeq
    have htot := card_filter_add_not (Finset.univ : Finset (Fin m))
      (fun j : Fin m => IsGood S_mid ((cycShift hm j).trans π) C)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    omega
  calc
    (m - 4 * t) * (m.factorial * (n - m).factorial)
      = H_C.card * (m - 4 * t) := by
          rw [card_perm_prefix_eq C, mul_comm]
    _ = ∑ _π ∈ H_C, (m - 4 * t) := by simp
    _ ≤ ∑ π ∈ H_C,
          (Finset.univ.filter fun j : Fin m => IsGood S_mid ((cycShift hm j).trans π) C).card :=
          Finset.sum_le_sum hpt
    _ = m * G_C.card := hdouble

private lemma card_mid_le {n t : ℕ} (ht : 12 * t < n)
    (S_mid : Finset (Finset (Fin n))) (huf : PairUnionFree S_mid)
    (hmid : ∀ A ∈ S_mid, n ≤ 2 * A.card + 2 * t ∧ 2 * A.card ≤ n + 2 * t) :
    (S_mid.card : ℝ) * (1 - 12 * (t : ℝ) / (n : ℝ)) ≤ (n.choose (n / 2) : ℝ) := by
  have hn_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hch_mid_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have h12_nonneg : (0 : ℝ) ≤ 1 - 12 * (t : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast ht.le
  let G : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun C => Finset.univ.filter fun π => IsGood S_mid π C
  have hterm : ∀ C ∈ S_mid,
      (1 - 12 * (t : ℝ) / (n : ℝ)) / (n.choose (n / 2) : ℝ) ≤
        ((G C).card : ℝ) / (n.factorial : ℝ) := by
    intro C hC
    set m := C.card
    have hm_le : m ≤ n := by simpa [m] using C.card_le_univ
    have hmidC := hmid C hC
    have h3m : n ≤ 3 * m := by omega
    have h4t : 4 * t ≤ m := by omega
    have hm_ge : 2 * t ≤ m := by omega
    have hm_pos : 0 < m := by omega
    have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
    have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos hm_le
    have hgood_nat := mul_card_good_ge huf hmid hC hm_ge hm_pos
    have hgood_real : ((m : ℝ) - 4 * (t : ℝ)) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) ≤
        (m : ℝ) * ((G C).card : ℝ) := by
      have hcast : (((m - 4 * t) * (m.factorial * (n - m).factorial) : ℕ) : ℝ) ≤
          ((m * (G C).card : ℕ) : ℝ) := by exact_mod_cast hgood_nat
      push_cast [Nat.cast_sub h4t] at hcast
      exact hcast
    have hfac_eq : (n.choose m : ℝ) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) =
        (n.factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hm_le
      have hcast : ((n.choose m * m.factorial * (n - m).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hratio1 : 1 - 12 * (t : ℝ) / (n : ℝ) ≤ 1 - 4 * (t : ℝ) / (m : ℝ) := by
      have h3mR : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast h3m
      have hdiv : 4 * (t : ℝ) / (m : ℝ) ≤ 12 * (t : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hm_posR hn_pos]
        nlinarith
      linarith
    have hratio2 : (1 : ℝ) / (n.choose (n / 2) : ℝ) ≤ (1 : ℝ) / (n.choose m : ℝ) := by
      rw [div_le_div_iff₀ hch_mid_pos hch_pos]
      have hle : n.choose m ≤ n.choose (n / 2) := Nat.choose_le_middle m n
      have hleR : (n.choose m : ℝ) ≤ (n.choose (n / 2) : ℝ) := by exact_mod_cast hle
      linarith
    have hstep1 : (1 - 12 * (t : ℝ) / (n : ℝ)) / (n.choose (n / 2) : ℝ) ≤
        (1 - 4 * (t : ℝ) / (m : ℝ)) / (n.choose m : ℝ) := by
      calc
        (1 - 12 * (t : ℝ) / (n : ℝ)) / (n.choose (n / 2) : ℝ)
          = (1 - 12 * (t : ℝ) / (n : ℝ)) * ((1 : ℝ) / (n.choose (n / 2) : ℝ)) := by ring
        _ ≤ (1 - 4 * (t : ℝ) / (m : ℝ)) * ((1 : ℝ) / (n.choose m : ℝ)) := by
            refine mul_le_mul hratio1 hratio2 (by positivity) ?_
            linarith
        _ = (1 - 4 * (t : ℝ) / (m : ℝ)) / (n.choose m : ℝ) := by ring
    have hstep2 : (1 - 4 * (t : ℝ) / (m : ℝ)) / (n.choose m : ℝ) ≤
        ((G C).card : ℝ) / (n.factorial : ℝ) := by
      rw [div_le_div_iff₀ hch_pos hfac_pos, ← hfac_eq]
      have hrewrite : (1 - 4 * (t : ℝ) / (m : ℝ)) *
          ((n.choose m : ℝ) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ))) =
          (n.choose m : ℝ) * (((m : ℝ) - 4 * (t : ℝ)) *
            ((m.factorial : ℝ) * ((n - m).factorial : ℝ))) / (m : ℝ) := by
        field_simp
      rw [hrewrite, div_le_iff₀ hm_posR]
      calc
        (n.choose m : ℝ) * (((m : ℝ) - 4 * (t : ℝ)) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ)))
          ≤ (n.choose m : ℝ) * ((m : ℝ) * ((G C).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hgood_real hch_pos.le
        _ = ((G C).card : ℝ) * (n.choose m : ℝ) * (m : ℝ) := by ring
    exact hstep1.trans hstep2
  have hsum : (S_mid.card : ℝ) * ((1 - 12 * (t : ℝ) / (n : ℝ)) / (n.choose (n / 2) : ℝ)) ≤ 1 := by
    calc
      (S_mid.card : ℝ) * ((1 - 12 * (t : ℝ) / (n : ℝ)) / (n.choose (n / 2) : ℝ))
        = ∑ _C ∈ S_mid, (1 - 12 * (t : ℝ) / (n : ℝ)) / (n.choose (n / 2) : ℝ) := by simp
      _ ≤ ∑ C ∈ S_mid, ((G C).card : ℝ) / (n.factorial : ℝ) := Finset.sum_le_sum hterm
      _ = (∑ C ∈ S_mid, ((G C).card : ℝ)) / (n.factorial : ℝ) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
      _ ≤ (n.factorial : ℝ) / (n.factorial : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hfac_pos.le
          have hnat := sum_card_good_le_factorial S_mid
          exact_mod_cast hnat
      _ = 1 := div_self hfac_pos.ne'
  rw [mul_div_assoc', div_le_one hch_mid_pos] at hsum
  exact hsum

/-! ### Central binomial double inequality -/

private lemma centralBinom_sq_upper (k : ℕ) :
    (2 * k + 1) * (Nat.centralBinom k) ^ 2 ≤ (4 ^ k) ^ 2 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.succ_pos k) (n := 2))
    have hrec := Nat.succ_mul_centralBinom_succ k
    calc
      (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2)
        = (2 * k + 3) * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by ring
      _ = (2 * k + 3) * (2 * (2 * k + 1) * Nat.centralBinom k) ^ 2 := by rw [hrec]
      _ = 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.centralBinom k) ^ 2) := by ring
      _ ≤ 4 * (2 * k + 3) * (2 * k + 1) * (4 ^ k) ^ 2 := Nat.mul_le_mul_left _ ih
      _ ≤ (16 * (k + 1) ^ 2) * (4 ^ k) ^ 2 := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
      _ = (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2 := by
          rw [pow_succ]
          ring

private lemma centralBinom_sq_lower {k : ℕ} (hk : 1 ≤ k) :
    (4 ^ k) ^ 2 ≤ 4 * k * (Nat.centralBinom k) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num [Nat.centralBinom, Nat.choose]
  | succ k hk ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.succ_pos k) (n := 2))
    have hrec := Nat.succ_mul_centralBinom_succ k
    calc
      (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2
        = 16 * (k + 1) ^ 2 * (4 ^ k) ^ 2 := by rw [pow_succ]; ring
      _ ≤ 16 * (k + 1) ^ 2 * (4 * k * (Nat.centralBinom k) ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 16 * (k + 1) * (4 * k * (k + 1)) * (Nat.centralBinom k) ^ 2 := by ring
      _ ≤ 16 * (k + 1) * (2 * k + 1) ^ 2 * (Nat.centralBinom k) ^ 2 := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
          nlinarith
      _ = 4 * (k + 1) * (2 * (2 * k + 1) * Nat.centralBinom k) ^ 2 := by ring
      _ = 4 * (k + 1) * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by rw [← hrec]
      _ = (k + 1) ^ 2 * (4 * (k + 1) * (Nat.centralBinom (k + 1)) ^ 2) := by ring

private lemma two_mul_choose_odd (k : ℕ) :
    2 * (2 * k + 1).choose k = Nat.centralBinom (k + 1) := by
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    Nat.choose_succ_succ]
  have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    rw [show 2 * k + 1 = (k + 1) + k by omega, Nat.choose_symm_add]
  rw [hsymm, two_mul]

private lemma choose_middle_sq_bounds {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ n) ^ 2 ≤ 4 * n * (n.choose (n / 2)) ^ 2 ∧
      n * (n.choose (n / 2)) ^ 2 ≤ (2 ^ n) ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    have hdiv : 2 * k / 2 = k := Nat.mul_div_cancel_left k (by omega)
    have hpow : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    rw [hdiv, hpow]
    have hlo := centralBinom_sq_lower hk
    have hhi := centralBinom_sq_upper k
    rw [Nat.centralBinom_eq_two_mul_choose] at hlo hhi
    constructor <;> nlinarith
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have hpow : 2 * 2 ^ (2 * k + 1) = 4 ^ (k + 1) := by
      rw [show 4 ^ (k + 1) = (2 ^ 2) ^ (k + 1) by norm_num, ← pow_mul,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
      ring
    have hcb := two_mul_choose_odd k
    have hlo := centralBinom_sq_lower (Nat.succ_pos k)
    have hhi := centralBinom_sq_upper (k + 1)
    rw [hdiv]
    rw [← hcb, ← hpow] at hlo hhi
    constructor <;> nlinarith

private lemma choose_middle_real_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * ((2 : ℝ) ^ n / Real.sqrt n) ≤ (n.choose (n / 2) : ℝ) ∧
      (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt n := by
  obtain ⟨hlo_nat, hhi_nat⟩ := choose_middle_sq_bounds hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_sqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hloR : ((2 : ℝ) ^ n) ^ 2 ≤ 4 * (n : ℝ) * (n.choose (n / 2) : ℝ) ^ 2 := by
    exact_mod_cast hlo_nat
  have hhiR : (n : ℝ) * (n.choose (n / 2) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    exact_mod_cast hhi_nat
  have hch_nonneg : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) := by positivity
  have h2_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt (n : ℝ) := by positivity
  constructor
  · have hsq : ((1 / 2 : ℝ) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ))) ^ 2 ≤
        (n.choose (n / 2) : ℝ) ^ 2 := by
      have heq : ((1 / 2 : ℝ) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ))) ^ 2 =
          ((2 : ℝ) ^ n) ^ 2 / (4 * (n : ℝ)) := by
        rw [mul_pow, div_pow, div_pow, hsq_sqrt]
        ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    nlinarith
  · have hsq : (n.choose (n / 2) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) ^ 2 := by
      rw [div_pow, hsq_sqrt, le_div_iff₀ hn_pos]
      linarith
    nlinarith

/-! ### Asymptotics: Hunter's theorem and Erdős–Kleitman theorem -/

private def paramT (n : ℕ) : ℕ := Nat.sqrt (n * Nat.sqrt n)

private lemma paramT_fourth_le (n : ℕ) : (paramT n) ^ 4 ≤ n ^ 3 := by
  have hs : (Nat.sqrt n) ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have ht : (paramT n) ^ 2 ≤ n * Nat.sqrt n := by
    simpa [sq, paramT] using Nat.sqrt_le (n * Nat.sqrt n)
  calc
    (paramT n) ^ 4 = ((paramT n) ^ 2) ^ 2 := by ring
    _ ≤ (n * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left ht 2
    _ = n ^ 2 * (Nat.sqrt n) ^ 2 := by ring
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hs
    _ = n ^ 3 := by ring

private lemma cube_le_64_paramT_fourth {n : ℕ} (hn : 1 ≤ n) :
    n ^ 3 ≤ 64 * (paramT n) ^ 4 := by
  have hs1 : 1 ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hn
  have hns : n < (Nat.sqrt n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hns4 : n ≤ 4 * (Nat.sqrt n) ^ 2 := by nlinarith
  have hprod1 : 1 ≤ n * Nat.sqrt n := Nat.mul_pos hn hs1
  have ht1 : 1 ≤ paramT n := Nat.sqrt_le_sqrt hprod1
  have hnt : n * Nat.sqrt n < (paramT n + 1) ^ 2 := by
    simpa [sq, paramT] using Nat.lt_succ_sqrt (n * Nat.sqrt n)
  have hnt4 : n * Nat.sqrt n ≤ 4 * (paramT n) ^ 2 := by nlinarith
  calc
    n ^ 3 = n ^ 2 * n := by ring
    _ ≤ n ^ 2 * (4 * (Nat.sqrt n) ^ 2) := Nat.mul_le_mul_left _ hns4
    _ = 4 * (n * Nat.sqrt n) ^ 2 := by ring
    _ ≤ 4 * (4 * (paramT n) ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnt4 2)
    _ = 64 * (paramT n) ^ 4 := by ring

private lemma F_ratio_bounds {n : ℕ} (hn : 20737 ≤ n) :
    (1 : ℝ) ≤ (F n : ℝ) / (n.choose (n / 2) : ℝ) ∧
      (F n : ℝ) / (n.choose (n / 2) : ℝ) ≤
        (1 - 12 * (paramT n : ℝ) / (n : ℝ))⁻¹ + 24 / Real.sqrt (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  constructor
  · rw [one_le_div hch_pos]
    exact_mod_cast choose_middle_le_F n
  · set t := paramT n
    have ht_lt : 12 * t < n := by
      have h4 : (12 * t) ^ 4 < n ^ 4 := by
        have hp := paramT_fourth_le n
        calc
          (12 * t) ^ 4 = 20736 * t ^ 4 := by ring
          _ ≤ 20736 * n ^ 3 := Nat.mul_le_mul_left _ hp
          _ < n * n ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
          _ = n ^ 4 := by ring
      by_contra hge
      push Not at hge
      exact (Nat.pow_le_pow_left hge 4).not_gt h4
    obtain ⟨S, huf, hcard⟩ := exists_pairUnionFree_fin n
    let p : Finset (Fin n) → Prop := fun A => n ≤ 2 * A.card + 2 * t ∧ 2 * A.card ≤ n + 2 * t
    let S_mid := S.filter p
    let S_out := S.filter (fun A => ¬ p A)
    have hsplit : S.card = S_mid.card + S_out.card :=
      (card_filter_add_not S p).symm
    have huf_mid : PairUnionFree S_mid := fun A hA B hB C hC =>
      huf A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 C (Finset.mem_filter.mp hC).1
    have hmid_prop : ∀ A ∈ S_mid, n ≤ 2 * A.card + 2 * t ∧ 2 * A.card ≤ n + 2 * t :=
      fun _ hA => (Finset.mem_filter.mp hA).2
    have hout_prop : ∀ A ∈ S_out, ¬ (n ≤ 2 * A.card + 2 * t ∧ 2 * A.card ≤ n + 2 * t) :=
      fun _ hA => (Finset.mem_filter.mp hA).2
    have hden_pos : (0 : ℝ) < 1 - 12 * (t : ℝ) / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn_pos]
      exact_mod_cast ht_lt
    have hmid_le : (S_mid.card : ℝ) / (n.choose (n / 2) : ℝ) ≤
        (1 - 12 * (t : ℝ) / (n : ℝ))⁻¹ := by
      have h1 := card_mid_le ht_lt S_mid huf_mid hmid_prop
      rw [div_le_iff₀ hch_pos]
      calc
        (S_mid.card : ℝ)
          = (S_mid.card : ℝ) * (1 - 12 * (t : ℝ) / (n : ℝ)) * (1 - 12 * (t : ℝ) / (n : ℝ))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hden_pos.ne', mul_one]
        _ ≤ (n.choose (n / 2) : ℝ) * (1 - 12 * (t : ℝ) / (n : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hden_pos.le)
        _ = (1 - 12 * (t : ℝ) / (n : ℝ))⁻¹ * (n.choose (n / 2) : ℝ) := mul_comm _ _
    have hout_le_real : (S_out.card : ℝ) ≤ 12 / (n : ℝ) * (2 : ℝ) ^ n := by
      have houtZ := card_outer_le n t S_out hout_prop
      have houtR : (S_out.card : ℝ) * (16 * (t : ℝ) ^ 4) ≤ 3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
        have hcast : ((S_out.card : ℤ) * (2 * (t : ℤ)) ^ 4 : ℝ) ≤
            (3 * (n : ℤ) ^ 2 * (2 : ℤ) ^ n : ℝ) := by exact_mod_cast houtZ
        push_cast at hcast
        linarith [show (2 * (t : ℝ)) ^ 4 = 16 * (t : ℝ) ^ 4 by ring]
      have hcube : (n : ℝ) ^ 3 ≤ 64 * (t : ℝ) ^ 4 := by
        exact_mod_cast cube_le_64_paramT_fourth hn1
      have hmul : (S_out.card : ℝ) * (n : ℝ) ^ 3 ≤ 12 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
        calc
          (S_out.card : ℝ) * (n : ℝ) ^ 3
            ≤ (S_out.card : ℝ) * (64 * (t : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_left hcube (by positivity)
          _ = 4 * ((S_out.card : ℝ) * (16 * (t : ℝ) ^ 4)) := by ring
          _ ≤ 4 * (3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by linarith
          _ = 12 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by ring
      have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
      calc
        (S_out.card : ℝ) = ((S_out.card : ℝ) * (n : ℝ) ^ 3) / (n : ℝ) ^ 3 := by field_simp
        _ ≤ (12 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (n : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right hmul hn3_pos.le
        _ = 12 / (n : ℝ) * (2 : ℝ) ^ n := by field_simp
    have hout_ratio : (S_out.card : ℝ) / (n.choose (n / 2) : ℝ) ≤ 24 / Real.sqrt (n : ℝ) := by
      have hch_lo := (choose_middle_real_bounds hn1).1
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hlo_pos : (0 : ℝ) < (1 / 2 : ℝ) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) := by positivity
      calc
        (S_out.card : ℝ) / (n.choose (n / 2) : ℝ)
          ≤ (12 / (n : ℝ) * (2 : ℝ) ^ n) / ((1 / 2 : ℝ) * ((2 : ℝ) ^ n / Real.sqrt (n : ℝ))) := by
              exact div_le_div₀ (by positivity) hout_le_real hlo_pos hch_lo
        _ = 24 / Real.sqrt (n : ℝ) := by
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2ne, hn_pos.ne', hsqrt_pos.ne']
            linarith [hsq]
    have hF_eq : (F n : ℝ) = (S_mid.card : ℝ) + (S_out.card : ℝ) := by
      rw [← hcard, hsplit]
      push_cast
      rfl
    rw [hF_eq, add_div]
    exact add_le_add hmid_le hout_ratio

private lemma tendsto_paramT_div :
    Tendsto (fun n : ℕ => 12 * (paramT n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((12 : ℝ) ^ 4 / ε ^ 4)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnonneg : (0 : ℝ) ≤ 12 * (paramT n : ℝ) / (n : ℝ) := by positivity
  have hpow4 : (12 * (paramT n : ℝ) / (n : ℝ)) ^ 4 < ε ^ 4 := by
    have hp : (paramT n : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 := by exact_mod_cast paramT_fourth_le n
    have hN_lt : (12 : ℝ) ^ 4 / ε ^ 4 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
    calc
      (12 * (paramT n : ℝ) / (n : ℝ)) ^ 4
        = (12 : ℝ) ^ 4 * (paramT n : ℝ) ^ 4 / (n : ℝ) ^ 4 := by ring
      _ ≤ (12 : ℝ) ^ 4 * (n : ℝ) ^ 3 / (n : ℝ) ^ 4 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (12 : ℝ) ^ 4 / (n : ℝ) := by field_simp
      _ < ε ^ 4 := by
          rw [div_lt_iff₀ hn_pos]
          have h1 := (div_lt_iff₀ (show (0 : ℝ) < ε ^ 4 by positivity)).mp hN_lt
          linarith
  have hlt : 12 * (paramT n : ℝ) / (n : ℝ) < ε := by
    by_contra hge
    push Not at hge
    exact (pow_le_pow_left₀ hε.le hge 4).not_gt hpow4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hlt

private lemma tendsto_const_div_sqrt :
    Tendsto (fun n : ℕ => (24 : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((24 / ε) ^ 2)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlt_sq : (24 / ε) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt hn_pos.le]
    exact lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have hlt_sqrt : 24 / ε < Real.sqrt (n : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ 24 / ε by positivity]
  have hlt : 24 / Real.sqrt (n : ℝ) < ε := by
    rw [div_lt_iff₀ hsqrt_pos]
    have := (div_lt_iff₀ hε).mp hlt_sqrt
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hlt

theorem erdos_1023.variants.hunter :
    (fun n : ℕ => (F n : ℝ)) ~[atTop] (fun n : ℕ => (n.choose (n / 2) : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hrhs : Tendsto
        (fun n : ℕ => (1 - 12 * (paramT n : ℝ) / (n : ℝ))⁻¹ + 24 / Real.sqrt (n : ℝ))
        atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 - 12 * (paramT n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_paramT_div
      have h2 : Tendsto (fun n : ℕ => (1 - 12 * (paramT n : ℝ) / (n : ℝ))⁻¹) atTop (nhds 1) := by
        simpa using h1.inv₀ one_ne_zero
      simpa using h2.add tendsto_const_div_sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
    · exact eventually_atTop.mpr ⟨20737, fun n hn => (F_ratio_bounds hn).1⟩
    · exact eventually_atTop.mpr ⟨20737, fun n hn => (F_ratio_bounds hn).2⟩
  · refine eventually_atTop.mpr ⟨0, fun n _ => ?_⟩
    exact_mod_cast (Nat.choose_pos (Nat.div_le_self n 2)).ne'

private lemma choose_middle_isTheta :
    (fun n : ℕ => (n.choose (n / 2) : ℝ)) =Θ[atTop]
      (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    rw [one_mul, ← Real.sqrt_eq_rpow]
    have hhi := (choose_middle_real_bounds hn).2
    have h1 : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    exact hhi
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    rw [← Real.sqrt_eq_rpow]
    have hlo := (choose_middle_real_bounds hn).1
    have h1 : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    linarith

theorem erdos_1023.variants.erdos_kleitman :
    (fun n : ℕ => (F n : ℝ)) =Θ[atTop] (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ)) :=
  erdos_1023.variants.hunter.trans_isTheta choose_middle_isTheta

end Erdos1023
