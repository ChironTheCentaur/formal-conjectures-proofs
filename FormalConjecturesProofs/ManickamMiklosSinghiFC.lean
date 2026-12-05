/-
Proof of the Chowdhury–Sarkis–Shahriari (2014) quadratic bound (`n ≥ 8 k^2`) for the
Manickam–Miklós–Singhi conjecture.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

set_option autoImplicit false

@[expose] public section

open Finset

namespace ManickamMiklosSinghiConjecture

/-- The number of `k`-element subsets of `Fin n` on which the real weights `x` have
nonnegative sum. -/
noncomputable def nonnegSubsetCount (n k : ℕ) (x : Fin n → ℝ) : ℕ :=
  ((univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) |>.card

/-! ### Section 1: Binomial and subset-sum identities -/

private lemma choose_sub_choose_eq_sum (b a r : ℕ) (hba : b ≤ a) :
    a.choose (r + 1) - b.choose (r + 1) = ∑ u ∈ Finset.Ico b a, u.choose r := by
  induction a, hba using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Nat.choose_succ_succ]
    have hle : b.choose (r + 1) ≤ m.choose (r + 1) := Nat.choose_le_choose (r + 1) hm
    dsimp only [Nat.succ_eq_add_one] at *
    omega

private lemma choose_sub_choose_le (b a r : ℕ) (hba : b ≤ a) :
    a.choose (r + 1) - b.choose (r + 1) ≤ (a - b) * (a - 1).choose r := by
  rw [choose_sub_choose_eq_sum b a r hba]
  calc ∑ u ∈ Finset.Ico b a, u.choose r
      ≤ ∑ _u ∈ Finset.Ico b a, (a - 1).choose r := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_Ico] at hu
        exact Nat.choose_le_choose r (by omega)
    _ = (a - b) * (a - 1).choose r := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]

private lemma choose_sub_choose_ge (b a r : ℕ) (hba : b ≤ a) :
    (a - b) * b.choose r ≤ a.choose (r + 1) - b.choose (r + 1) := by
  rw [choose_sub_choose_eq_sum b a r hba]
  calc (a - b) * b.choose r
      = ∑ _u ∈ Finset.Ico b a, b.choose r := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    _ ≤ ∑ u ∈ Finset.Ico b a, u.choose r := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_Ico] at hu
        exact Nat.choose_le_choose r hu.1

private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    (G : Finset α) (d : ℕ) (hd : 1 ≤ d) {i : α} (hi : i ∈ G) :
    ((G.powersetCard d).filter (fun A => i ∈ A)).card = (G.card - 1).choose (d - 1) := by
  have hbij : ((G.powersetCard d).filter (fun A => i ∈ A)).card =
      ((G.erase i).powersetCard (d - 1)).card := by
    refine Finset.card_bij (fun A _ => A.erase i) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase i hA.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hA.2, hA.1.2]
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_filter] at hA₁ hA₂
      rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, heq]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (hB.1 h)).1 rfl
      refine ⟨insert i B, ?_, Finset.erase_insert hiB⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hi, hB.1.trans (Finset.erase_subset i G)⟩, ?_⟩,
        Finset.mem_insert_self i B⟩
      rw [Finset.card_insert_of_notMem hiB, hB.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi]

private lemma card_powersetCard_filter_mem_two {α : Type*} [DecidableEq α]
    (G : Finset α) (d : ℕ) (hd : 2 ≤ d) {i j : α} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j) :
    ((G.powersetCard d).filter (fun A => i ∈ A ∧ j ∈ A)).card =
      (G.card - 2).choose (d - 2) := by
  have hj' : j ∈ G.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hbij : ((G.powersetCard d).filter (fun A => i ∈ A ∧ j ∈ A)).card =
      (((G.erase i).erase j).powersetCard (d - 2)).card := by
    refine Finset.card_bij (fun A _ => (A.erase i).erase j) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      rw [Finset.mem_powersetCard]
      have hjA' : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA.2.2⟩
      refine ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i hA.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hjA', Finset.card_erase_of_mem hA.2.1, hA.1.2]
      omega
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_filter] at hA₁ hA₂
      have hj₁ : j ∈ A₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA₁.2.2⟩
      have hj₂ : j ∈ A₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA₂.2.2⟩
      have h1 : A₁.erase i = A₂.erase i := by
        rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
      rw [← Finset.insert_erase hA₁.2.1, ← Finset.insert_erase hA₂.2.1, h1]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hjB : j ∉ B := fun h => (Finset.mem_erase.mp (hB.1 h)).1 rfl
      have hiB : i ∉ B := fun h =>
        (Finset.mem_erase.mp (Finset.erase_subset j (G.erase i) (hB.1 h))).1 rfl
      have hiJB : i ∉ insert j B := by
        rw [Finset.mem_insert]; push Not; exact ⟨hij, hiB⟩
      refine ⟨insert i (insert j B), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · exact Finset.insert_subset_iff.mpr ⟨hi, Finset.insert_subset_iff.mpr
            ⟨hj, hB.1.trans ((Finset.erase_subset j _).trans (Finset.erase_subset i G))⟩⟩
        · rw [Finset.card_insert_of_notMem hiJB, Finset.card_insert_of_notMem hjB, hB.2]
          omega
      · rw [Finset.erase_insert hiJB, Finset.erase_insert hjB]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
  have hsub : G.card - 1 - 1 = G.card - 2 := by omega
  rw [hsub]

private lemma sum_powersetCard_sum {α : Type*} [DecidableEq α]
    (G : Finset α) (d : ℕ) (hd : 1 ≤ d) (f : α → ℝ) :
    ∑ A ∈ G.powersetCard d, ∑ i ∈ A, f i = ((G.card - 1).choose (d - 1) : ℝ) * ∑ i ∈ G, f i := by
  calc ∑ A ∈ G.powersetCard d, ∑ i ∈ A, f i
      = ∑ A ∈ G.powersetCard d, ∑ i ∈ G, if i ∈ A then f i else 0 := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [Finset.mem_powersetCard] at hA
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA.1]
    _ = ∑ i ∈ G, ∑ A ∈ G.powersetCard d, if i ∈ A then f i else 0 := Finset.sum_comm
    _ = ∑ i ∈ G, (((G.powersetCard d).filter (fun A => i ∈ A)).card : ℝ) * f i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ G, ((G.card - 1).choose (d - 1) : ℝ) * f i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [card_powersetCard_filter_mem G d hd hi]
    _ = ((G.card - 1).choose (d - 1) : ℝ) * ∑ i ∈ G, f i := by
        rw [Finset.mul_sum]

private lemma sum_powersetCard_sq_of_sum_zero {α : Type*} [DecidableEq α]
    (G : Finset α) (d : ℕ) (hd : 2 ≤ d) (hG : 2 ≤ G.card) (u : α → ℝ)
    (hu : ∑ i ∈ G, u i = 0) :
    ∑ A ∈ G.powersetCard d, (∑ i ∈ A, u i) ^ 2 =
      ((G.card - 2).choose (d - 1) : ℝ) * ∑ i ∈ G, (u i) ^ 2 := by
  have hexp : ∀ A : Finset α, (∑ i ∈ A, u i) ^ 2 =
      ∑ i ∈ A, (u i) ^ 2 + ∑ i ∈ A, ∑ j ∈ A.erase i, u i * u j := by
    intro A
    rw [sq, Finset.sum_mul]
    have h1 : ∀ i ∈ A, u i * ∑ j ∈ A, u j = (u i) ^ 2 + ∑ j ∈ A.erase i, u i * u j := by
      intro i hi
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hi, sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hdiag : ∑ A ∈ G.powersetCard d, ∑ i ∈ A, (u i) ^ 2 =
      ((G.card - 1).choose (d - 1) : ℝ) * ∑ i ∈ G, (u i) ^ 2 :=
    sum_powersetCard_sum G d (by omega) (fun i => (u i) ^ 2)
  have hoff : ∑ A ∈ G.powersetCard d, ∑ i ∈ A, ∑ j ∈ A.erase i, u i * u j =
      ((G.card - 2).choose (d - 2) : ℝ) * ∑ i ∈ G, ∑ j ∈ G.erase i, u i * u j := by
    calc ∑ A ∈ G.powersetCard d, ∑ i ∈ A, ∑ j ∈ A.erase i, u i * u j
        = ∑ A ∈ G.powersetCard d, ∑ i ∈ G, ∑ j ∈ G.erase i,
            if i ∈ A ∧ j ∈ A then u i * u j else 0 := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [Finset.mem_powersetCard] at hA
          have h1 : ∑ i ∈ G, ∑ j ∈ G.erase i, (if i ∈ A ∧ j ∈ A then u i * u j else 0) =
              ∑ i ∈ G, if i ∈ A then ∑ j ∈ A.erase i, u i * u j else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hiA : i ∈ A
            · simp only [hiA, true_and, ↓reduceIte]
              rw [Finset.sum_ite_mem]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext j
              simp only [Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨⟨hne, _⟩, hjA⟩ => ⟨hne, hjA⟩,
                fun ⟨hne, hjA⟩ => ⟨⟨hne, hA.1 hjA⟩, hjA⟩⟩
            · simp [hiA]
          rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA.1]
      _ = ∑ i ∈ G, ∑ A ∈ G.powersetCard d, ∑ j ∈ G.erase i,
            if i ∈ A ∧ j ∈ A then u i * u j else 0 := Finset.sum_comm
      _ = ∑ i ∈ G, ∑ j ∈ G.erase i, ∑ A ∈ G.powersetCard d,
            if i ∈ A ∧ j ∈ A then u i * u j else 0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i ∈ G, ∑ j ∈ G.erase i,
            (((G.powersetCard d).filter (fun A => i ∈ A ∧ j ∈ A)).card : ℝ) * (u i * u j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ G, ∑ j ∈ G.erase i, ((G.card - 2).choose (d - 2) : ℝ) * (u i * u j) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_erase] at hj
          rw [card_powersetCard_filter_mem_two G d hd hi hj.2 hj.1.symm]
      _ = ((G.card - 2).choose (d - 2) : ℝ) * ∑ i ∈ G, ∑ j ∈ G.erase i, u i * u j := by
          simp_rw [← Finset.mul_sum]
  have hzero : ∑ i ∈ G, ∑ j ∈ G.erase i, u i * u j = - ∑ i ∈ G, (u i) ^ 2 := by
    have h0 := hexp G
    rw [hu] at h0
    linarith
  have hpascal : ((G.card - 1).choose (d - 1) : ℝ) - ((G.card - 2).choose (d - 2) : ℝ) =
      ((G.card - 2).choose (d - 1) : ℝ) := by
    have hnat : (G.card - 2).choose (d - 2) + (G.card - 2).choose (d - 1) =
        (G.card - 1).choose (d - 1) := by
      have h1 : G.card - 1 = (G.card - 2) + 1 := by omega
      have h2 : d - 1 = (d - 2) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]
    have hreal : ((G.card - 2).choose (d - 2) : ℝ) + ((G.card - 2).choose (d - 1) : ℝ) =
        ((G.card - 1).choose (d - 1) : ℝ) := by exact_mod_cast hnat
    linarith
  calc ∑ A ∈ G.powersetCard d, (∑ i ∈ A, u i) ^ 2
      = ∑ A ∈ G.powersetCard d, (∑ i ∈ A, (u i) ^ 2 + ∑ i ∈ A, ∑ j ∈ A.erase i, u i * u j) :=
        Finset.sum_congr rfl fun A _ => hexp A
    _ = (∑ A ∈ G.powersetCard d, ∑ i ∈ A, (u i) ^ 2) +
          (∑ A ∈ G.powersetCard d, ∑ i ∈ A, ∑ j ∈ A.erase i, u i * u j) :=
        Finset.sum_add_distrib
    _ = ((G.card - 1).choose (d - 1) : ℝ) * ∑ i ∈ G, (u i) ^ 2 +
          ((G.card - 2).choose (d - 2) : ℝ) * (- ∑ i ∈ G, (u i) ^ 2) := by
        rw [hdiag, hoff, hzero]
    _ = (((G.card - 1).choose (d - 1) : ℝ) - ((G.card - 2).choose (d - 2) : ℝ)) *
          ∑ i ∈ G, (u i) ^ 2 := by ring
    _ = ((G.card - 2).choose (d - 1) : ℝ) * ∑ i ∈ G, (u i) ^ 2 := by rw [hpascal]

/-! ### Section 2: Permutation invariance and antitone sorting -/

private lemma nonnegSubsetCount_comp_equiv {n k : ℕ} (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    nonnegSubsetCount n k (x ∘ e) = nonnegSubsetCount n k x := by
  unfold nonnegSubsetCount
  refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hS.1.2]⟩, ?_⟩
    rw [Finset.sum_map]
    exact hS.2
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective e.toEmbedding h
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hT.1.2]⟩, ?_⟩
      rw [Finset.sum_map]
      simpa [Function.comp] using hT.2
    · ext i
      simp

private lemma exists_antitone_perm {n : ℕ} (x : Fin n → ℝ) :
    ∃ e : Equiv.Perm (Fin n), Antitone (x ∘ e) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort x), ?_⟩
  intro i j hij
  exact Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)

/-! ### Section 3: Divisibility lemma via averaging over permutations -/

private lemma exists_perm_map_eq {m : ℕ} (S₁ S₂ : Finset (Fin m)) (hcard : S₁.card = S₂.card) :
    ∃ τ : Equiv.Perm (Fin m), S₁.map τ.toEmbedding = S₂ := by
  have h1 : Fintype.card {x : Fin m // x ∈ S₁} = Fintype.card {x : Fin m // x ∈ S₂} := by
    simp [Fintype.card_coe, hcard]
  have h2 : Fintype.card {x : Fin m // x ∉ S₁} = Fintype.card {x : Fin m // x ∉ S₂} := by
    have hc1 : Fintype.card {x : Fin m // x ∉ S₁} = (S₁ᶜ : Finset (Fin m)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
    have hc2 : Fintype.card {x : Fin m // x ∉ S₂} = (S₂ᶜ : Finset (Fin m)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
    rw [hc1, hc2, Finset.card_compl, Finset.card_compl, hcard]
  let e1 : {x : Fin m // x ∈ S₁} ≃ {x : Fin m // x ∈ S₂} := Fintype.equivOfCardEq h1
  let e2 : {x : Fin m // x ∉ S₁} ≃ {x : Fin m // x ∉ S₂} := Fintype.equivOfCardEq h2
  let τ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨τ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hτ : τ x = (e1 ⟨x, hx⟩).1 := by
      simp [τ, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [hτ]
    exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    have hx : (e1.symm ⟨y, hy⟩).1 ∈ S₁ := (e1.symm ⟨y, hy⟩).2
    simp [τ, Equiv.sumCompl_symm_apply_of_pos hx]

private lemma nonnegSubsetCount_of_dvd {m k : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hdvd : k ∣ m)
    (y : Fin m → ℝ) (hy : 0 ≤ ∑ i : Fin m, y i) :
    (m - 1).choose (k - 1) ≤ nonnegSubsetCount m k y := by
  obtain ⟨q, hmq⟩ := hdvd
  have hq : 1 ≤ q := by
    by_contra h
    push Not at h
    have : q = 0 := by omega
    subst this
    omega
  let block : Fin q → Finset (Fin m) := fun j =>
    (univ : Finset (Fin k)).map
      ⟨fun r => ⟨k * j.val + r.val, by nlinarith [j.isLt, r.isLt]⟩,
       fun r₁ r₂ h => by
         have hval : k * j.val + r₁.val = k * j.val + r₂.val := congrArg Fin.val h
         exact Fin.ext (by omega)⟩
  have hblock_card : ∀ j : Fin q, (block j).card = k := by
    intro j; simp [block]
  have hblock_disj : ∀ j₁ j₂ : Fin q, j₁ ≠ j₂ → Disjoint (block j₁) (block j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [block, Finset.mem_map, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨r₁, hr₁⟩ := hx₁
    obtain ⟨r₂, hr₂⟩ := hx₂
    have h1 : k * j₁.val + r₁.val = x.val := congrArg Fin.val hr₁
    have h2 : k * j₂.val + r₂.val = x.val := congrArg Fin.val hr₂
    have hval : k * j₁.val + r₁.val = k * j₂.val + r₂.val := h1.trans h2.symm
    have hdiv1 : (k * j₁.val + r₁.val) / k = j₁.val := by
      rw [Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt r₁.isLt, add_zero]
    have hdiv2 : (k * j₂.val + r₂.val) / k = j₂.val := by
      rw [Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt r₂.isLt, add_zero]
    exact hne (Fin.ext (by rw [← hdiv1, hval, hdiv2]))
  have hblock_biUnion : (univ : Finset (Fin q)).biUnion block = univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    refine ⟨⟨x.val / k, by
      have : x.val < k * q := hmq ▸ x.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)⟩, ?_⟩
    simp only [block, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨⟨x.val % k, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
    exact Nat.div_add_mod x.val k
  let F : Finset (Finset (Fin m)) :=
    ((univ : Finset (Fin m)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, y i)
  let B : Equiv.Perm (Fin m) → Fin q → Finset (Fin m) :=
    fun σ j => (block j).map σ.toEmbedding
  have hB_mem_pow : ∀ σ j, B σ j ∈ (univ : Finset (Fin m)).powersetCard k := by
    intro σ j
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hblock_card]⟩
  have hex_j : ∀ σ : Equiv.Perm (Fin m), ∃ j : Fin q, B σ j ∈ F := by
    intro σ
    by_contra h
    push Not at h
    have hneg : ∀ j : Fin q, ∑ i ∈ B σ j, y i < 0 := by
      intro j
      have hnot := h j
      simp only [F, Finset.mem_filter, hB_mem_pow σ j, true_and, not_le] at hnot
      exact hnot
    have hsum_neg : ∑ j : Fin q, ∑ i ∈ B σ j, y i < 0 :=
      Finset.sum_neg (fun j _ => hneg j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hsum_eq : ∑ j : Fin q, ∑ i ∈ B σ j, y i = ∑ i : Fin m, y i := by
      calc ∑ j : Fin q, ∑ i ∈ B σ j, y i
          = ∑ j : Fin q, ∑ i ∈ block j, y (σ i) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_map _ _ _
        _ = ∑ i ∈ (univ : Finset (Fin q)).biUnion block, y (σ i) := by
            symm
            exact Finset.sum_biUnion fun j₁ _ j₂ _ hne => hblock_disj j₁ j₂ hne
        _ = ∑ i : Fin m, y (σ i) := by rw [hblock_biUnion]
        _ = ∑ i : Fin m, y i := Equiv.sum_comp σ y
    linarith
  let P : ℕ := Fintype.card (Equiv.Perm (Fin m))
  have hP_pos : 0 < P := Fintype.card_pos
  have hlow : P ≤ ∑ σ : Equiv.Perm (Fin m), ((univ : Finset (Fin q)).filter (fun j => B σ j ∈ F)).card := by
    calc P = ∑ _σ : Equiv.Perm (Fin m), 1 := by simp [P]
      _ ≤ ∑ σ : Equiv.Perm (Fin m), ((univ : Finset (Fin q)).filter (fun j => B σ j ∈ F)).card := by
          refine Finset.sum_le_sum fun σ _ => ?_
          obtain ⟨j, hj⟩ := hex_j σ
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hfiber_eq : ∀ (j : Fin q) (S₁ S₂ : Finset (Fin m)),
      S₁.card = k → S₂.card = k →
      ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => B σ j = S₁)).card =
      ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => B σ j = S₂)).card := by
    intro j S₁ S₂ hS₁ hS₂
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq S₁ S₂ (hS₁.trans hS₂.symm)
    refine Finset.card_bij (fun σ _ => σ.trans τ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmap : B (σ.trans τ) j = (B σ j).map τ.toEmbedding := by
        exact (Finset.map_map (s := block j) (f := σ.toEmbedding) (g := τ.toEmbedding)).symm
      rw [hmap, hσ.2, hτ]
    · intro σ₁ _ σ₂ _ h
      exact Equiv.ext fun x => τ.injective (Equiv.congr_fun h x)
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨σ.trans τ.symm, ?_, by ext x; simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmap : (B (σ.trans τ.symm) j).map τ.toEmbedding = B σ j := by
        change ((block j).map (σ.trans τ.symm).toEmbedding).map τ.toEmbedding =
          (block j).map σ.toEmbedding
        rw [Finset.map_map]
        congr 1
        ext x
        simp
      exact Finset.map_injective τ.toEmbedding (hmap.trans (hσ.2.trans hτ.symm))
  let c : Fin q → ℕ := fun j =>
    ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => B σ j = block j)).card
  have hc_mul : ∀ j : Fin q, m.choose k * c j = P := by
    intro j
    have hpart : P = ∑ S ∈ (univ : Finset (Fin m)).powersetCard k,
        ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => B σ j = S)).card := by
      change (univ : Finset (Equiv.Perm (Fin m))).card = _
      exact Finset.card_eq_sum_card_fiberwise (f := fun σ => B σ j)
        (fun σ _ => hB_mem_pow σ j)
    rw [hpart]
    have hconst : ∑ S ∈ (univ : Finset (Fin m)).powersetCard k,
        ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => B σ j = S)).card =
        ∑ _S ∈ (univ : Finset (Fin m)).powersetCard k, c j := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.mem_powersetCard] at hS
      exact hfiber_eq j S (block j) hS.2 (hblock_card j)
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hswap : ∑ σ : Equiv.Perm (Fin m),
      ((univ : Finset (Fin q)).filter (fun j => B σ j ∈ F)).card =
      F.card * ∑ j : Fin q, c j := by
    calc ∑ σ : Equiv.Perm (Fin m), ((univ : Finset (Fin q)).filter (fun j => B σ j ∈ F)).card
        = ∑ σ : Equiv.Perm (Fin m), ∑ j : Fin q, if B σ j ∈ F then 1 else 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.card_filter]
      _ = ∑ j : Fin q, ∑ σ : Equiv.Perm (Fin m), if B σ j ∈ F then 1 else 0 := Finset.sum_comm
      _ = ∑ j : Fin q, ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => B σ j ∈ F)).card := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]
      _ = ∑ j : Fin q, ∑ S ∈ F,
            ((univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => B σ j = S)).card := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have := Finset.card_eq_sum_card_fiberwise
            (s := (univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => B σ j ∈ F))
            (t := F) (f := fun σ => B σ j) (fun σ hσ => (Finset.mem_filter.mp hσ).2)
          rw [this]
          refine Finset.sum_congr rfl fun S hS => ?_
          congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hS, h⟩⟩
      _ = ∑ j : Fin q, ∑ _S ∈ F, c j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S hS => ?_
          have hSk : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          exact hfiber_eq j S (block j) hSk (hblock_card j)
      _ = ∑ j : Fin q, F.card * c j := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_const, smul_eq_mul]
      _ = F.card * ∑ j : Fin q, c j := by rw [Finset.mul_sum]
  have hmul : m.choose k * P ≤ F.card * (q * P) := by
    calc m.choose k * P
        ≤ m.choose k * (F.card * ∑ j : Fin q, c j) := by
          rw [← hswap]; exact Nat.mul_le_mul_left _ hlow
      _ = F.card * (m.choose k * ∑ j : Fin q, c j) := by ring
      _ = F.card * ∑ j : Fin q, (m.choose k * c j) := by rw [Finset.mul_sum]
      _ = F.card * ∑ _j : Fin q, P := by
          congr 1; exact Finset.sum_congr rfl fun j _ => hc_mul j
      _ = F.card * (q * P) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hchoose_le : m.choose k ≤ F.card * q := by
    have hmul' : m.choose k * P ≤ (F.card * q) * P := by linarith
    exact Nat.le_of_mul_le_mul_right hmul' hP_pos
  have habs : m.choose k = q * (m - 1).choose (k - 1) := by
    have h1 : m * (m - 1).choose (k - 1) = m.choose k * k := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      conv_rhs => rw [hm1, hk1]
      exact Nat.add_one_mul_choose_eq (m - 1) (k - 1)
    have h2 : (q * (m - 1).choose (k - 1)) * k = m.choose k * k := by
      calc (q * (m - 1).choose (k - 1)) * k
          = (k * q) * (m - 1).choose (k - 1) := by ring
        _ = m * (m - 1).choose (k - 1) := by rw [← hmq]
        _ = m.choose k * k := h1
    exact (Nat.mul_right_cancel (by omega : 0 < k) h2).symm
  have hqle : q * (m - 1).choose (k - 1) ≤ q * F.card := by
    rw [← habs]; linarith
  exact Nat.le_of_mul_le_mul_left hqle (by omega)

private lemma antitone_prefix_sum_nonneg {m m' : ℕ} (hm'pos : 1 ≤ m') (hm'le : m' ≤ m)
    (y : Fin m → ℝ) (hanti : Antitone y) (hy : 0 ≤ ∑ i : Fin m, y i) :
    0 ≤ ∑ i : Fin m', y ⟨i.val, by omega⟩ := by
  let S₁ : ℝ := ∑ i : Fin m', y ⟨i.val, by omega⟩
  let S₂ : ℝ := ∑ i ∈ (univ : Finset (Fin m)).filter (fun i => m' ≤ i.val), y i
  have hsplit : ∑ i : Fin m, y i = S₁ + S₂ := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m))
      (fun i : Fin m => i.val < m') y).symm
    have h1 : ∑ i ∈ (univ : Finset (Fin m)).filter (fun i => i.val < m'), y i = S₁ := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m' → ℕ) h)
      · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
      · intro _ _; rfl
    have h2 : ∑ i ∈ (univ : Finset (Fin m)).filter (fun i => ¬ i.val < m'), y i = S₂ := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hpart, h1, h2]
  let piv : Fin m := ⟨m' - 1, by omega⟩
  have hS1 : (m' : ℝ) * y piv ≤ S₁ := by
    calc (m' : ℝ) * y piv
        = ∑ _i : Fin m', y piv := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m', y ⟨i.val, by omega⟩ := by
          refine Finset.sum_le_sum fun i _ => hanti ?_
          show i.val ≤ m' - 1; omega
  have hcard2 : ((univ : Finset (Fin m)).filter (fun i => m' ≤ i.val)).card = m - m' := by
    have hbij : ((univ : Finset (Fin m)).filter (fun i => m' ≤ i.val)).card =
        (Finset.Ico m' m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico]; exact ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro b hb; rw [Finset.mem_Ico] at hb
        exact ⟨⟨b, hb.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hS2 : S₂ ≤ ((m - m' : ℕ) : ℝ) * y piv := by
    calc S₂ ≤ ∑ _i ∈ (univ : Finset (Fin m)).filter (fun i => m' ≤ i.val), y piv := by
          refine Finset.sum_le_sum fun i hi => hanti ?_
          have := (Finset.mem_filter.mp hi).2
          show m' - 1 ≤ i.val; omega
      _ = ((m - m' : ℕ) : ℝ) * y piv := by
          rw [Finset.sum_const, hcard2, nsmul_eq_mul]
  have hm_cast : ((m - m' : ℕ) : ℝ) + (m' : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm'le
  have hmul1 : ((m - m' : ℕ) : ℝ) * ((m' : ℝ) * y piv) ≤ ((m - m' : ℕ) : ℝ) * S₁ :=
    mul_le_mul_of_nonneg_left hS1 (Nat.cast_nonneg _)
  have hmul2 : (m' : ℝ) * S₂ ≤ (m' : ℝ) * (((m - m' : ℕ) : ℝ) * y piv) :=
    mul_le_mul_of_nonneg_left hS2 (Nat.cast_nonneg _)
  have hcross : (m' : ℝ) * S₂ ≤ ((m - m' : ℕ) : ℝ) * S₁ := by linarith
  have hcomb : (m' : ℝ) * (S₁ + S₂) ≤ (m : ℝ) * S₁ := by
    have : (m : ℝ) * S₁ = ((m - m' : ℕ) : ℝ) * S₁ + (m' : ℝ) * S₁ := by
      rw [← hm_cast]; ring
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm'_nonneg : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg _
  have hprod_nn : 0 ≤ (m' : ℝ) * (S₁ + S₂) := mul_nonneg hm'_nonneg (hsplit ▸ hy)
  nlinarith

private lemma nonnegSubsetCount_antitone_dvd_floor {m k : ℕ} (hk : 1 ≤ k) (hm : k ≤ m)
    (y : Fin m → ℝ) (hanti : Antitone y) (hy : 0 ≤ ∑ i : Fin m, y i) :
    (k * (m / k) - 1).choose (k - 1) ≤ nonnegSubsetCount m k y := by
  let m' : ℕ := k * (m / k)
  have hm'le : m' ≤ m := Nat.mul_div_le m k
  have hm'ge : k ≤ m' := by
    have hdiv : 1 ≤ m / k := Nat.div_pos hm (by omega)
    dsimp [m']
    exact Nat.le_mul_of_pos_right k (by omega)
  let y' : Fin m' → ℝ := fun i => y ⟨i.val, by omega⟩
  have hy' : 0 ≤ ∑ i : Fin m', y' i :=
    antitone_prefix_sum_nonneg (by omega) hm'le y hanti hy
  have hdvd : k ∣ m' := dvd_mul_right k (m / k)
  have hcnt : (m' - 1).choose (k - 1) ≤ nonnegSubsetCount m' k y' :=
    nonnegSubsetCount_of_dvd hk hm'ge hdvd y' hy'
  refine hcnt.trans ?_
  unfold nonnegSubsetCount
  let f : Fin m' ↪ Fin m := ⟨fun i => ⟨i.val, by omega⟩, fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩
  refine Finset.card_le_card_of_injOn (fun S => S.map f) ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hS.1.2]⟩, ?_⟩
    rw [Finset.sum_map]
    exact hS.2
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective f h

/-! ### Section 4: First-element lower bounds (Markov & Bhatia–Davis–Cantelli) -/

/-- Number of nonnegative `k`-subsets of `Fin m` containing `0`, viewed as `(k-1)`-subsets of
`univ.erase 0`. -/
private noncomputable def firstElemGoodCount (m k : ℕ) (hm : 1 ≤ m) (y : Fin m → ℝ) : ℕ :=
  (((univ : Finset (Fin m)).erase ⟨0, hm⟩).powersetCard (k - 1)).filter
    (fun A => 0 ≤ y ⟨0, hm⟩ + ∑ i ∈ A, y i) |>.card

private lemma firstElemGoodCount_le_nonnegSubsetCount {m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (y : Fin m → ℝ) :
    firstElemGoodCount m k hm y ≤ nonnegSubsetCount m k y := by
  unfold firstElemGoodCount nonnegSubsetCount
  refine Finset.card_le_card_of_injOn (fun A => insert ⟨0, hm⟩ A) ?_ ?_
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
    have h0A : (⟨0, hm⟩ : Fin m) ∉ A := fun h => (Finset.mem_erase.mp (hA.1.1 h)).1 rfl
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem h0A, hA.1.2]; omega
    · rw [Finset.sum_insert h0A]; exact hA.2
  · intro A₁ hA₁ A₂ hA₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA₁ hA₂
    have h01 : (⟨0, hm⟩ : Fin m) ∉ A₁ := fun h => (Finset.mem_erase.mp (hA₁.1.1 h)).1 rfl
    have h02 : (⟨0, hm⟩ : Fin m) ∉ A₂ := fun h => (Finset.mem_erase.mp (hA₂.1.1 h)).1 rfl
    have := congrArg (fun S => S.erase ⟨0, hm⟩) heq
    simpa [Finset.erase_insert h01, Finset.erase_insert h02] using this

private lemma nonnegSubsetCount_ge_first_add_middle {m k s : ℕ} (hk : 1 ≤ k)
    (hm : s + 1 < m) (y : Fin m → ℝ) :
    firstElemGoodCount m k (by omega) y +
      nonnegSubsetCount (m - (s + 1)) k (fun i => y ⟨i.val + 1, by omega⟩) ≤
      nonnegSubsetCount m k y := by
  let z0 : Fin m := ⟨0, by omega⟩
  let F := ((univ : Finset (Fin m)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, y i)
  let F0 := F.filter (fun S => z0 ∈ S)
  let F1 := F.filter (fun S => z0 ∉ S)
  have hdisj : Disjoint F0 F1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : F0 ∪ F1 = F := Finset.filter_union_filter_not_eq _ _
  have hsplit : F0.card + F1.card = nonnegSubsetCount m k y := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; rfl
  have hF0 : firstElemGoodCount m k (by omega) y = F0.card := by
    unfold firstElemGoodCount
    refine Finset.card_bij (fun A _ => insert z0 A) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      have h0A : z0 ∉ A := fun h => (Finset.mem_erase.mp (hA.1.1 h)).1 rfl
      dsimp [F0, F]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, Finset.mem_insert_self _ _⟩
      · rw [Finset.card_insert_of_notMem h0A, hA.1.2]; omega
      · rw [Finset.sum_insert h0A]; exact hA.2
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA₁ hA₂
      have h01 : z0 ∉ A₁ := fun h => (Finset.mem_erase.mp (hA₁.1.1 h)).1 rfl
      have h02 : z0 ∉ A₂ := fun h => (Finset.mem_erase.mp (hA₂.1.1 h)).1 rfl
      have := congrArg (fun S => S.erase z0) heq
      simpa [Finset.erase_insert h01, Finset.erase_insert h02] using this
    · intro S hS
      dsimp [F0, F] at hS
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hS
      refine ⟨S.erase z0, ?_, Finset.insert_erase hS.2⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.erase_subset_erase z0 (Finset.subset_univ S), ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hS.2, hS.1.1.2]
      · rw [Finset.add_sum_erase _ _ hS.2]; exact hS.1.2
  have hF1 : nonnegSubsetCount (m - (s + 1)) k (fun i => y ⟨i.val + 1, by omega⟩) ≤ F1.card := by
    unfold nonnegSubsetCount
    let emb : Fin (m - (s + 1)) ↪ Fin m :=
      ⟨fun i => ⟨i.val + 1, by omega⟩, fun a b h => by
        have hv : a.val + 1 = b.val + 1 := congrArg (Fin.val : Fin m → ℕ) h
        exact Fin.ext (by omega)⟩
    refine Finset.card_le_card_of_injOn (fun S => S.map emb) ?_ ?_
    · intro S hS
      dsimp [F1, F]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hS.1.2]⟩, ?_⟩, ?_⟩
      · rw [Finset.sum_map]; exact hS.2
      · simp only [Finset.mem_map, not_exists, not_and]
        intro i _ hi
        have := congrArg (Fin.val : Fin m → ℕ) hi
        simp [emb, z0] at this
    · intro S₁ _ S₂ _ h
      exact Finset.map_injective emb h
  omega

/-- Markov lower bound on the number of nonnegative `k`-subsets containing `0`. -/
private lemma markov_first_elem_bound {m k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m)
    (y : Fin m → ℝ) (hanti : Antitone y) (hy : 0 ≤ ∑ i : Fin m, y i)
    (hy0 : 0 < y ⟨0, by omega⟩) :
    (m - 2).choose (k - 1) ≤ k * firstElemGoodCount m k (by omega) y := by
  let z0 : Fin m := ⟨0, by omega⟩
  let E : Finset (Fin m) := (univ : Finset (Fin m)).erase z0
  have hEcard : E.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
  let P : Finset (Finset (Fin m)) := E.powersetCard (k - 1)
  let Ggood : Finset (Finset (Fin m)) := P.filter (fun A => 0 ≤ y z0 + ∑ i ∈ A, y i)
  have hGcard : Ggood.card = firstElemGoodCount m k (by omega) y := rfl
  have hsum_E : - y z0 ≤ ∑ i ∈ E, y i := by
    have hsplit : y z0 + ∑ i ∈ E, y i = ∑ i : Fin m, y i :=
      Finset.add_sum_erase univ y (Finset.mem_univ z0)
    linarith
  have hsum_P : ∑ A ∈ P, (y z0 + ∑ i ∈ A, y i) =
      ((m - 1).choose (k - 1) : ℝ) * y z0 + ((m - 2).choose (k - 2) : ℝ) * ∑ i ∈ E, y i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard, hEcard, nsmul_eq_mul,
      sum_powersetCard_sum E (k - 1) (by omega) y, hEcard]
    have h1 : m - 1 - 1 = m - 2 := by omega
    have h2 : k - 1 - 1 = k - 2 := by omega
    rw [h1, h2]
  have hlow_real : ((m - 2).choose (k - 1) : ℝ) * y z0 ≤ ∑ A ∈ P, (y z0 + ∑ i ∈ A, y i) := by
    rw [hsum_P]
    have hpascal : ((m - 2).choose (k - 1) : ℝ) + ((m - 2).choose (k - 2) : ℝ) =
        ((m - 1).choose (k - 1) : ℝ) := by
      have hnat : (m - 2).choose (k - 2) + (m - 2).choose (k - 1) = (m - 1).choose (k - 1) := by
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        have hk1 : k - 1 = (k - 2) + 1 := by omega
        rw [hm1, hk1, Nat.choose_succ_succ]
      have hreal : ((m - 2).choose (k - 2) : ℝ) + ((m - 2).choose (k - 1) : ℝ) =
          ((m - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
      linarith
    have hnn : (0 : ℝ) ≤ ((m - 2).choose (k - 2) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hup_real : ∑ A ∈ P, (y z0 + ∑ i ∈ A, y i) ≤ (Ggood.card : ℝ) * ((k : ℝ) * y z0) := by
    have hterm : ∀ A ∈ P, y z0 + ∑ i ∈ A, y i ≤
        if 0 ≤ y z0 + ∑ i ∈ A, y i then (k : ℝ) * y z0 else 0 := by
      intro A hA
      split_ifs with hpos
      · rw [Finset.mem_powersetCard] at hA
        have hle : ∑ i ∈ A, y i ≤ ((k - 1 : ℕ) : ℝ) * y z0 := by
          calc ∑ i ∈ A, y i ≤ ∑ _i ∈ A, y z0 :=
                Finset.sum_le_sum fun i _ => hanti (Nat.zero_le i.val)
            _ = ((k - 1 : ℕ) : ℝ) * y z0 := by rw [Finset.sum_const, hA.2, nsmul_eq_mul]
        have hk1 : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : 1 + (k - 1) = k)
        nlinarith
      · linarith
    calc ∑ A ∈ P, (y z0 + ∑ i ∈ A, y i)
        ≤ ∑ A ∈ P, if 0 ≤ y z0 + ∑ i ∈ A, y i then (k : ℝ) * y z0 else 0 :=
          Finset.sum_le_sum hterm
      _ = ∑ _A ∈ Ggood, ((k : ℝ) * y z0) := by rw [← Finset.sum_filter]
      _ = (Ggood.card : ℝ) * ((k : ℝ) * y z0) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hreal : ((m - 2).choose (k - 1) : ℝ) ≤ (k : ℝ) * (firstElemGoodCount m k (by omega) y : ℝ) := by
    rw [← hGcard]
    nlinarith
  exact_mod_cast hreal

/-- Elementary Cantelli (one-sided Chebyshev) inequality on finite sums. -/
private lemma cantelli_finset {α : Type*} [DecidableEq α]
    (S : Finset α) (W : α → ℝ) (μ : ℝ) (hμ : 0 < μ) (hS : 0 < S.card)
    (hmean : ∑ a ∈ S, W a = (S.card : ℝ) * μ) :
    ((S.card : ℝ) ^ 2 * μ ^ 2) ≤
      ((S.card : ℝ) * μ ^ 2 + ∑ a ∈ S, (W a - μ) ^ 2) *
        ((S.filter (fun a => 0 ≤ W a)).card : ℝ) := by
  let N : ℝ := (S.card : ℝ)
  let V : ℝ := ∑ a ∈ S, (W a - μ) ^ 2
  let Ppos := S.filter (fun a => 0 ≤ W a)
  let Pneg := S.filter (fun a => ¬ 0 ≤ W a)
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast hS
  have hVnn : 0 ≤ V := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hcard_split : (Ppos.card : ℝ) + (Pneg.card : ℝ) = N := by
    have hnat : Ppos.card + Pneg.card = S.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        Finset.filter_union_filter_not_eq]
    dsimp [N]
    exact_mod_cast hnat
  let t : ℝ := V / (N * μ)
  have htnn : 0 ≤ t := div_nonneg hVnn (mul_pos hNpos hμ).le
  have hsum_X : ∑ a ∈ S, (μ - W a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hmean, sub_self]
  have hsum_X2 : ∑ a ∈ S, (μ - W a) ^ 2 = V := by
    refine Finset.sum_congr rfl fun a _ => by ring
  have hsum_shift : ∑ a ∈ S, (μ - W a + t) ^ 2 = V + N * t ^ 2 := by
    have hexp : ∀ a ∈ S, (μ - W a + t) ^ 2 = (μ - W a) ^ 2 + 2 * t * (μ - W a) + t ^ 2 :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsum_X2, ← Finset.mul_sum, hsum_X, Finset.sum_const, nsmul_eq_mul]
    ring
  have hneg_bound : (Pneg.card : ℝ) * (μ + t) ^ 2 ≤ V + N * t ^ 2 := by
    calc (Pneg.card : ℝ) * (μ + t) ^ 2
        = ∑ _a ∈ Pneg, (μ + t) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ Pneg, (μ - W a + t) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hWa : W a < 0 := not_le.mp (Finset.mem_filter.mp ha).2
          nlinarith
      _ ≤ ∑ a ∈ S, (μ - W a + t) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = V + N * t ^ 2 := hsum_shift
  have hdenom : 0 < N * μ ^ 2 + V := by positivity
  have hmul_eq1 : (μ + t) * (N * μ) = N * μ ^ 2 + V := by
    have hNμ : N * μ ≠ 0 := (mul_pos hNpos hμ).ne'
    dsimp [t]; field_simp [hNμ]
  have hmul_eq2 : (V + N * t ^ 2) * (N * μ) ^ 2 = N * V * (N * μ ^ 2 + V) := by
    have hNμ : N * μ ≠ 0 := (mul_pos hNpos hμ).ne'
    dsimp [t]; field_simp [hNμ]
  have hstep : (Pneg.card : ℝ) * (N * μ ^ 2 + V) ^ 2 ≤ N * V * (N * μ ^ 2 + V) := by
    have h1 : (Pneg.card : ℝ) * (μ + t) ^ 2 * (N * μ) ^ 2 ≤ (V + N * t ^ 2) * (N * μ) ^ 2 :=
      mul_le_mul_of_nonneg_right hneg_bound (sq_nonneg _)
    have h2 : (Pneg.card : ℝ) * (μ + t) ^ 2 * (N * μ) ^ 2 =
        (Pneg.card : ℝ) * ((μ + t) * (N * μ)) ^ 2 := by ring
    rw [h2, hmul_eq1, hmul_eq2] at h1
    exact h1
  have hPneg : (Pneg.card : ℝ) * (N * μ ^ 2 + V) ≤ N * V := by
    have hstep' : ((Pneg.card : ℝ) * (N * μ ^ 2 + V)) * (N * μ ^ 2 + V) ≤
        (N * V) * (N * μ ^ 2 + V) := by linarith
    exact le_of_mul_le_mul_right hstep' hdenom
  have hcomb : (N - (Ppos.card : ℝ)) * (N * μ ^ 2 + V) ≤ N * V := by
    have : (Pneg.card : ℝ) = N - (Ppos.card : ℝ) := by linarith
    rwa [← this]
  linarith

/-- Bhatia–Davis + Cantelli lower bound when `4 ≤ s ≤ k - 1` and `m ≥ 8 k^2 - 2 k`. -/
private lemma cantelli_first_elem_bound {m k s : ℕ} (hk : 5 ≤ k) (hs4 : 4 ≤ s)
    (hsk : s ≤ k - 1) (hm : 8 * k ^ 2 - 2 * k ≤ m) (hm0 : 1 ≤ m)
    (y : Fin m → ℝ) (hanti : Antitone y) (hy : 0 ≤ ∑ i : Fin m, y i)
    (hy0 : 0 < y ⟨0, hm0⟩)
    (hmin_ge : 0 ≤ y ⟨0, hm0⟩ +
      ∑ i ∈ (univ : Finset (Fin m)).filter (fun i => m - s + 1 ≤ i.val), y i)
    (hmin_lt : y ⟨0, hm0⟩ +
      ∑ i ∈ (univ : Finset (Fin m)).filter (fun i => m - s ≤ i.val), y i < 0) :
    2 * (s + 1) * (m - 2).choose (k - 2) ≤ firstElemGoodCount m k hm0 y := by
  have hk2_ge : 5 * k ≤ k ^ 2 := by nlinarith
  have hm_ge38 : 38 * k ≤ m := by omega
  let d : ℕ := k - 1
  have hd4 : 4 ≤ d := by omega
  have hsd : s ≤ d := by omega
  let z0 : Fin m := ⟨0, by omega⟩
  let z : Fin m → ℝ := fun i => y i / y z0
  have hz0 : z z0 = 1 := div_self hy0.ne'
  have hz_anti : Antitone z := fun i j hij => div_le_div_of_nonneg_right (hanti hij) hy0.le
  have hz_sum : 0 ≤ ∑ i : Fin m, z i := by
    have : ∑ i : Fin m, z i = (∑ i : Fin m, y i) / y z0 := (Finset.sum_div univ y (y z0)).symm
    rw [this]; exact div_nonneg hy hy0.le
  let T : Finset (Fin m) := (univ : Finset (Fin m)).filter (fun i => m - s + 1 ≤ i.val)
  let G : Finset (Fin m) := (univ : Finset (Fin m)).filter (fun i => 1 ≤ i.val ∧ i.val ≤ m - s)
  have hT_card : T.card = s - 1 := by
    have hbij : T.card = (Finset.Ico (m - s + 1) m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico]; exact ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro b hb; rw [Finset.mem_Ico] at hb
        exact ⟨⟨b, hb.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hG_card : G.card = m - s := by
    have hbij : G.card = (Finset.Ico 1 (m - s + 1)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico]
        have := (Finset.mem_filter.mp hi).2; omega
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro b hb; rw [Finset.mem_Ico] at hb
        exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 ≤ b ∧ b ≤ m - s by omega⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  let piv : Fin m := ⟨m - s, by omega⟩
  have hz_T_ge : -1 ≤ ∑ i ∈ T, z i := by
    have h1 : 0 ≤ (y z0 + ∑ i ∈ T, y i) / y z0 := div_nonneg hmin_ge hy0.le
    rw [add_div, div_self hy0.ne', Finset.sum_div] at h1
    linarith
  have hz_piv_T_lt : 1 + z piv + ∑ i ∈ T, z i < 0 := by
    have hsplit_s : (univ : Finset (Fin m)).filter (fun i => m - s ≤ i.val) = insert piv T := by
      ext i; simp only [T, piv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hpiv_not_T : piv ∉ T := by simp [T, piv]
    have hlt' : (y z0 + ∑ i ∈ insert piv T, y i) / y z0 < 0 := by
      rw [← hsplit_s]; exact div_neg_of_neg_of_pos hmin_lt hy0
    rw [Finset.sum_insert hpiv_not_T, add_div, add_div, div_self hy0.ne', Finset.sum_div] at hlt'
    linarith
  have hz_piv_neg : z piv < 0 := by linarith
  have hz_T_neg : ∑ i ∈ T, z i < 0 := by
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    refine Finset.sum_neg (fun i hi => ?_) hTne
    have hle : z i ≤ z piv := hz_anti (show piv ≤ i by
      have := (Finset.mem_filter.mp hi).2; show m - s ≤ i.val; omega)
    linarith
  have hsum_part : ∑ i : Fin m, z i = 1 + ∑ i ∈ G, z i + ∑ i ∈ T, z i := by
    have hGT_disj : Disjoint G T := by
      rw [Finset.disjoint_left]
      intro i hiG hiT
      have h1 := (Finset.mem_filter.mp hiG).2
      have h2 := (Finset.mem_filter.mp hiT).2
      omega
    have hz0_not_GT : z0 ∉ G ∪ T := by
      simp only [Finset.mem_union, G, T, Finset.mem_filter, Finset.mem_univ, true_and, z0]
      omega
    have huniv : insert z0 (G ∪ T) = univ := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_union, G, T, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, Fin.ext_iff, z0]
      omega
    rw [← huniv, Finset.sum_insert hz0_not_GT, Finset.sum_union hGT_disj, hz0]
    ring
  let r : ℕ := m - s
  have hr_ge : 8 * k ^ 2 - 3 * k + 1 ≤ r := by dsimp [r]; omega
  have hr_ge37 : 37 * k ≤ r := by dsimp [r]; omega
  have hr_pos : 0 < r := by omega
  have hr_gt_d : d < r := by omega
  let SG : ℝ := ∑ i ∈ G, z i
  have hSG_gt : -1 < SG := by linarith
  have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
  have hz_G_bounds : ∀ i ∈ G, -(1 / ((s - 1 : ℕ) : ℝ)) ≤ z i ∧ z i ≤ 1 := by
    intro i hi
    have hiG := (Finset.mem_filter.mp hi).2
    refine ⟨?_, ?_⟩
    · have hpiv_le : z piv ≤ z i := hz_anti (show i ≤ piv by show i.val ≤ m - s; exact hiG.2)
      have hT_le : ∑ j ∈ T, z j ≤ ((s - 1 : ℕ) : ℝ) * z piv := by
        calc ∑ j ∈ T, z j ≤ ∑ _j ∈ T, z piv := Finset.sum_le_sum fun j hj => hz_anti (by
              have := (Finset.mem_filter.mp hj).2; show m - s ≤ j.val; omega)
          _ = ((s - 1 : ℕ) : ℝ) * z piv := by rw [Finset.sum_const, hT_card, nsmul_eq_mul]
      have hneg1 : -1 ≤ ((s - 1 : ℕ) : ℝ) * z i := by nlinarith
      have hdiv : -1 / ((s - 1 : ℕ) : ℝ) ≤ z i := (div_le_iff₀ hs1_pos).mpr (by linarith)
      linarith [neg_div ((s - 1 : ℕ) : ℝ) (1 : ℝ)]
    · rw [← hz0]; exact hz_anti (Nat.zero_le i.val)
  let zbar : ℝ := SG / (r : ℝ)
  let μ : ℝ := 1 + (d : ℝ) * zbar
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hrd_pos : (0 : ℝ) < ((r - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - d)
  have hzbar_gt : -1 / (r : ℝ) < zbar := by
    dsimp [zbar]; exact div_lt_div_of_pos_right hSG_gt hr_real_pos
  have hμ_gt : ((r - d : ℕ) : ℝ) / (r : ℝ) < μ := by
    have hsub : ((r - d : ℕ) : ℝ) = (r : ℝ) - (d : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
    dsimp [μ]
    rw [hsub, sub_div, div_self hr_real_pos.ne']
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h1 : (d : ℝ) * (-1 / (r : ℝ)) < (d : ℝ) * zbar := mul_lt_mul_of_pos_left hzbar_gt hd_pos
    have h2 : (d : ℝ) * (-1 / (r : ℝ)) = -((d : ℝ) / (r : ℝ)) := by ring
    linarith
  have hμ_pos : 0 < μ := lt_trans (div_pos hrd_pos hr_real_pos) hμ_gt
  let a : ℝ := 1 / ((s - 1 : ℕ) : ℝ)
  have ha_pos : 0 ≤ a := div_nonneg zero_le_one hs1_pos.le
  have ha_le1 : a ≤ 1 := by
    dsimp [a]; rw [div_le_one hs1_pos]; exact_mod_cast (by omega : 1 ≤ s - 1)
  have hBD_raw : ∑ i ∈ G, (z i - zbar) ^ 2 ≤ (r : ℝ) * ((1 - zbar) * (zbar + a)) := by
    have hpt : ∀ i ∈ G, (z i) ^ 2 ≤ (1 - a) * z i + a := by
      intro i hi
      obtain ⟨hlo, hhi⟩ := hz_G_bounds i hi
      have hprod : 0 ≤ (1 - z i) * (z i + a) := mul_nonneg (by linarith) (by dsimp [a]; linarith)
      nlinarith
    have hSG_eq : ∑ i ∈ G, z i = (r : ℝ) * zbar := by
      dsimp [zbar, SG]; exact (mul_div_cancel₀ _ hr_real_pos.ne').symm
    have hsum_sq : ∑ i ∈ G, (z i - zbar) ^ 2 = (∑ i ∈ G, (z i) ^ 2) - (r : ℝ) * zbar ^ 2 := by
      have hexp : ∀ i ∈ G, (z i - zbar) ^ 2 = (z i) ^ 2 - 2 * zbar * z i + zbar ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, hG_card, nsmul_eq_mul, hSG_eq]
      ring
    have hsum_z2 : ∑ i ∈ G, (z i) ^ 2 ≤ (1 - a) * ((r : ℝ) * zbar) + (r : ℝ) * a := by
      calc ∑ i ∈ G, (z i) ^ 2
          ≤ ∑ i ∈ G, ((1 - a) * z i + a) := Finset.sum_le_sum hpt
        _ = (1 - a) * (∑ i ∈ G, z i) + (r : ℝ) * a := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hG_card, nsmul_eq_mul]
        _ = (1 - a) * ((r : ℝ) * zbar) + (r : ℝ) * a := by rw [hSG_eq]
    rw [hsum_sq]
    have hident : (1 - a) * ((r : ℝ) * zbar) + (r : ℝ) * a - (r : ℝ) * zbar ^ 2 =
        (r : ℝ) * ((1 - zbar) * (zbar + a)) := by ring
    linarith
  have hBD_ratio : (1 - zbar) * (zbar + a) * ((r - d : ℕ) : ℝ) ^ 2 ≤
      a * (r : ℝ) ^ 2 * μ ^ 2 := by
    by_cases hzb : 0 ≤ zbar
    · have h1 : (1 - zbar) * (zbar + a) ≤ a * μ ^ 2 := by
        have hmul : ((s - 1 : ℕ) : ℝ) * ((1 - zbar) * (zbar + a)) =
            1 + (((s - 1 : ℕ) : ℝ) - 1) * zbar - ((s - 1 : ℕ) : ℝ) * zbar ^ 2 := by
          dsimp [a]; field_simp [hs1_pos.ne']; ring
        have hsd_real : ((s - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : s - 1 ≤ d)
        have hterm1 : (((s - 1 : ℕ) : ℝ) - 1) * zbar ≤ 2 * (d : ℝ) * zbar := by
          have : (((s - 1 : ℕ) : ℝ) - 1) ≤ 2 * (d : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right this hzb
        have hterm2 : -((s - 1 : ℕ) : ℝ) * zbar ^ 2 ≤ (d : ℝ) ^ 2 * zbar ^ 2 := by
          have : -((s - 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by linarith [sq_nonneg (d : ℝ)]
          exact mul_le_mul_of_nonneg_right this (sq_nonneg zbar)
        have hμ2 : μ ^ 2 = 1 + 2 * (d : ℝ) * zbar + (d : ℝ) ^ 2 * zbar ^ 2 := by
          dsimp [μ]; ring
        have hle : ((s - 1 : ℕ) : ℝ) * ((1 - zbar) * (zbar + a)) ≤ μ ^ 2 := by
          rw [hmul, hμ2]; linarith
        have ha_eq : a * μ ^ 2 = μ ^ 2 / ((s - 1 : ℕ) : ℝ) := by dsimp [a]; ring
        rw [ha_eq, le_div_iff₀ hs1_pos]
        linarith
      have hrd_le : ((r - d : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
        have hle : ((r - d : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r - d ≤ r)
        exact pow_le_pow_left₀ hrd_pos.le hle 2
      calc (1 - zbar) * (zbar + a) * ((r - d : ℕ) : ℝ) ^ 2
          ≤ (a * μ ^ 2) * ((r - d : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ (a * μ ^ 2) * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hrd_le (by positivity)
        _ = a * (r : ℝ) ^ 2 * μ ^ 2 := by ring
    · push Not at hzb
      have h1 : (1 - zbar) * (zbar + a) ≤ a := by
        have hident : (1 - zbar) * (zbar + a) = a + (1 - a) * zbar - zbar ^ 2 := by ring
        have hprod : (1 - a) * zbar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hzb.le
        have hsq : 0 ≤ zbar ^ 2 := sq_nonneg zbar
        linarith
      have hlt : ((r - d : ℕ) : ℝ) < μ * (r : ℝ) := (div_lt_iff₀ hr_real_pos).mp hμ_gt
      have h2 : ((r - d : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 * μ ^ 2 := by
        have hsq : ((r - d : ℕ) : ℝ) ^ 2 ≤ (μ * (r : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hrd_pos.le hlt.le 2
        calc ((r - d : ℕ) : ℝ) ^ 2 ≤ (μ * (r : ℝ)) ^ 2 := hsq
          _ = (r : ℝ) ^ 2 * μ ^ 2 := by ring
      calc (1 - zbar) * (zbar + a) * ((r - d : ℕ) : ℝ) ^ 2
          ≤ a * ((r - d : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ a * ((r : ℝ) ^ 2 * μ ^ 2) := mul_le_mul_of_nonneg_left h2 ha_pos
        _ = a * (r : ℝ) ^ 2 * μ ^ 2 := by ring
  let S : Finset (Finset (Fin m)) := G.powersetCard d
  let W : Finset (Fin m) → ℝ := fun A => 1 + ∑ i ∈ A, z i
  have hS_card : S.card = r.choose d := by
    rw [Finset.card_powersetCard, hG_card]
  have hS_pos : 0 < S.card := by
    rw [hS_card]; exact Nat.choose_pos (by omega)
  have hmean : ∑ A ∈ S, W A = (S.card : ℝ) * μ := by
    have hsumW : ∑ A ∈ S, W A = (S.card : ℝ) + ((r - 1).choose (d - 1) : ℝ) * SG := by
      dsimp [S, W, SG]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        sum_powersetCard_sum G d (by omega) z, hG_card]
    rw [hsumW, hS_card]
    have habs : (r : ℝ) * ((r - 1).choose (d - 1) : ℝ) = (d : ℝ) * (r.choose d : ℝ) := by
      have hnat : r * (r - 1).choose (d - 1) = r.choose d * d := by
        have hr1 : r = (r - 1) + 1 := by omega
        have hd1 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hr1]
        conv_rhs => rw [hr1, hd1]
        exact Nat.add_one_mul_choose_eq (r - 1) (d - 1)
      have hreal : (r : ℝ) * ((r - 1).choose (d - 1) : ℝ) = (r.choose d : ℝ) * (d : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hterm : ((r - 1).choose (d - 1) : ℝ) * SG = (r.choose d : ℝ) * ((d : ℝ) * zbar) := by
      have hmul_r : (r : ℝ) * (((r - 1).choose (d - 1) : ℝ) * SG) =
          (r : ℝ) * ((r.choose d : ℝ) * ((d : ℝ) * zbar)) := by
        have hSG_eq : (r : ℝ) * zbar = SG := by
          dsimp [zbar]; exact mul_div_cancel₀ _ hr_real_pos.ne'
        calc (r : ℝ) * (((r - 1).choose (d - 1) : ℝ) * SG)
            = ((r : ℝ) * ((r - 1).choose (d - 1) : ℝ)) * SG := by ring
          _ = ((d : ℝ) * (r.choose d : ℝ)) * SG := by rw [habs]
          _ = (d : ℝ) * (r.choose d : ℝ) * ((r : ℝ) * zbar) := by rw [← hSG_eq]
          _ = (r : ℝ) * ((r.choose d : ℝ) * ((d : ℝ) * zbar)) := by ring
      exact mul_left_cancel₀ hr_real_pos.ne' hmul_r
    rw [hterm]
    dsimp [μ]; ring
  have hvar : ∑ A ∈ S, (W A - μ) ^ 2 =
      ((r - 2).choose (d - 1) : ℝ) * ∑ i ∈ G, (z i - zbar) ^ 2 := by
    have hWsub : ∀ A ∈ S, W A - μ = ∑ i ∈ A, (z i - zbar) := by
      intro A hA
      have hAcard : A.card = d := (Finset.mem_powersetCard.mp hA).2
      rw [Finset.sum_sub_distrib, Finset.sum_const, hAcard, nsmul_eq_mul]
      dsimp [W, μ]; ring
    have hu0 : ∑ i ∈ G, (z i - zbar) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hG_card, nsmul_eq_mul]
      dsimp [zbar, SG]; field_simp [hr_real_pos.ne']; ring
    calc ∑ A ∈ S, (W A - μ) ^ 2
        = ∑ A ∈ G.powersetCard d, (∑ i ∈ A, (z i - zbar)) ^ 2 :=
          Finset.sum_congr rfl fun A hA => by rw [hWsub A hA]
      _ = ((G.card - 2).choose (d - 1) : ℝ) * ∑ i ∈ G, (z i - zbar) ^ 2 :=
          sum_powersetCard_sq_of_sum_zero G d (by omega) (by omega) _ hu0
      _ = ((r - 2).choose (d - 1) : ℝ) * ∑ i ∈ G, (z i - zbar) ^ 2 := by rw [hG_card]
  have hbinom_var : (r : ℝ) * ((r - 1 : ℕ) : ℝ) * ((r - 2).choose (d - 1) : ℝ) =
      (d : ℝ) * ((r - d : ℕ) : ℝ) * (r.choose d : ℝ) := by
    have h1 : (r - 1) * (r - 2).choose (d - 1) = (r - 1).choose d * d := by
      have hr2 : r - 1 = (r - 2) + 1 := by omega
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hr2]
      conv_rhs => rw [hr2, hd1]
      exact Nat.add_one_mul_choose_eq (r - 2) (d - 1)
    have h2 : r * (r - 1).choose d = (r - d) * r.choose d := by
      have hr1 : r = (r - 1) + 1 := by omega
      have hstep := Nat.choose_mul_succ_eq (r - 1) d
      rw [← hr1] at hstep
      linarith
    have hnat : r * (r - 1) * (r - 2).choose (d - 1) = d * (r - d) * r.choose d := by
      calc r * (r - 1) * (r - 2).choose (d - 1)
          = r * ((r - 1) * (r - 2).choose (d - 1)) := by ring
        _ = r * ((r - 1).choose d * d) := by rw [h1]
        _ = d * (r * (r - 1).choose d) := by ring
        _ = d * ((r - d) * r.choose d) := by rw [h2]
        _ = d * (r - d) * r.choose d := by ring
    exact_mod_cast hnat
  let N : ℝ := (r.choose d : ℝ)
  have hN_eq : (S.card : ℝ) = N := by rw [hS_card]
  have hN_pos : 0 < N := by rw [← hN_eq]; exact_mod_cast hS_pos
  have h10_11 : 10 * (r : ℝ) ^ 2 ≤ 11 * ((r - 1 : ℕ) : ℝ) * ((r - d : ℕ) : ℝ) := by
    have hnat : 10 * r ^ 2 ≤ 11 * (r - 1) * (r - d) := by
      have hr11 : 11 * (d + 1) ≤ r := by omega
      have hr1 : 1 ≤ r := by omega
      have hrd : d ≤ r := by omega
      zify [hr1, hrd]
      have hr11' : (11 : ℤ) * ((d : ℤ) + 1) ≤ (r : ℤ) := by exact_mod_cast hr11
      have hd_nn : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
      have hr_nn : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
      have hdiff : (r : ℤ) * ((r : ℤ) - 11 * ((d : ℤ) + 1)) ≥ 0 :=
        mul_nonneg hr_nn (by linarith)
      linarith
    exact_mod_cast hnat
  have hV_bound : 10 * ((s - 1 : ℕ) : ℝ) * (∑ A ∈ S, (W A - μ) ^ 2) ≤
      11 * (d : ℝ) * N * μ ^ 2 := by
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    have hcoeff_pos : 0 < (r : ℝ) * ((r - 1 : ℕ) : ℝ) * ((r - d : ℕ) : ℝ) ^ 2 := by positivity
    have hbig : (r : ℝ) * ((r - 1 : ℕ) : ℝ) * ((r - d : ℕ) : ℝ) ^ 2 *
        (10 * ((s - 1 : ℕ) : ℝ) * (∑ A ∈ S, (W A - μ) ^ 2)) ≤
        (r : ℝ) * ((r - 1 : ℕ) : ℝ) * ((r - d : ℕ) : ℝ) ^ 2 *
        (11 * (d : ℝ) * N * μ ^ 2) := by
      rw [hvar]
      have hstep1 : (r : ℝ) * ((r - 1 : ℕ) : ℝ) * ((r - 2).choose (d - 1) : ℝ) *
          (((r - d : ℕ) : ℝ) ^ 2 * (∑ i ∈ G, (z i - zbar) ^ 2)) ≤
          ((d : ℝ) * ((r - d : ℕ) : ℝ) * N) * ((r : ℝ) * (a * (r : ℝ) ^ 2 * μ ^ 2)) := by
        rw [hbinom_var]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ((r - d : ℕ) : ℝ) ^ 2 * (∑ i ∈ G, (z i - zbar) ^ 2)
            ≤ ((r - d : ℕ) : ℝ) ^ 2 * ((r : ℝ) * ((1 - zbar) * (zbar + a))) :=
              mul_le_mul_of_nonneg_left hBD_raw (sq_nonneg _)
          _ = (r : ℝ) * ((1 - zbar) * (zbar + a) * ((r - d : ℕ) : ℝ) ^ 2) := by ring
          _ ≤ (r : ℝ) * (a * (r : ℝ) ^ 2 * μ ^ 2) :=
              mul_le_mul_of_nonneg_left hBD_ratio hr_real_pos.le
      have hstep2 : ((s - 1 : ℕ) : ℝ) * a = 1 := by
        dsimp [a]; exact mul_div_cancel₀ 1 hs1_pos.ne'
      have hstep3 : 10 * ((s - 1 : ℕ) : ℝ) *
          (((d : ℝ) * ((r - d : ℕ) : ℝ) * N) * ((r : ℝ) * (a * (r : ℝ) ^ 2 * μ ^ 2))) =
          (d : ℝ) * ((r - d : ℕ) : ℝ) * N * (r : ℝ) * μ ^ 2 * (10 * (r : ℝ) ^ 2) := by
        calc 10 * ((s - 1 : ℕ) : ℝ) *
              (((d : ℝ) * ((r - d : ℕ) : ℝ) * N) * ((r : ℝ) * (a * (r : ℝ) ^ 2 * μ ^ 2)))
            = (d : ℝ) * ((r - d : ℕ) : ℝ) * N * (r : ℝ) * μ ^ 2 * (10 * (r : ℝ) ^ 2) *
                (((s - 1 : ℕ) : ℝ) * a) := by ring
          _ = (d : ℝ) * ((r - d : ℕ) : ℝ) * N * (r : ℝ) * μ ^ 2 * (10 * (r : ℝ) ^ 2) := by
              rw [hstep2, mul_one]
      have hstep4 : (d : ℝ) * ((r - d : ℕ) : ℝ) * N * (r : ℝ) * μ ^ 2 * (10 * (r : ℝ) ^ 2) ≤
          (d : ℝ) * ((r - d : ℕ) : ℝ) * N * (r : ℝ) * μ ^ 2 *
            (11 * ((r - 1 : ℕ) : ℝ) * ((r - d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h10_11 (by positivity)
      calc (r : ℝ) * ((r - 1 : ℕ) : ℝ) * ((r - d : ℕ) : ℝ) ^ 2 *
            (10 * ((s - 1 : ℕ) : ℝ) *
              (((r - 2).choose (d - 1) : ℝ) * ∑ i ∈ G, (z i - zbar) ^ 2))
          = 10 * ((s - 1 : ℕ) : ℝ) *
              ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * ((r - 2).choose (d - 1) : ℝ) *
                (((r - d : ℕ) : ℝ) ^ 2 * ∑ i ∈ G, (z i - zbar) ^ 2)) := by ring
        _ ≤ 10 * ((s - 1 : ℕ) : ℝ) *
              (((d : ℝ) * ((r - d : ℕ) : ℝ) * N) * ((r : ℝ) * (a * (r : ℝ) ^ 2 * μ ^ 2))) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ = (d : ℝ) * ((r - d : ℕ) : ℝ) * N * (r : ℝ) * μ ^ 2 * (10 * (r : ℝ) ^ 2) := hstep3
        _ ≤ (d : ℝ) * ((r - d : ℕ) : ℝ) * N * (r : ℝ) * μ ^ 2 *
              (11 * ((r - 1 : ℕ) : ℝ) * ((r - d : ℕ) : ℝ)) := hstep4
        _ = (r : ℝ) * ((r - 1 : ℕ) : ℝ) * ((r - d : ℕ) : ℝ) ^ 2 *
              (11 * (d : ℝ) * N * μ ^ 2) := by ring
    exact le_of_mul_le_mul_left hbig hcoeff_pos
  have hcant := cantelli_finset S W μ hμ_pos hS_pos hmean
  rw [hN_eq] at hcant
  let gG : ℕ := (S.filter (fun A => 0 ≤ W A)).card
  have hgG_le : gG ≤ firstElemGoodCount m k hm0 y := by
    unfold firstElemGoodCount
    refine Finset.card_le_card_of_injOn id ?_ (fun _ _ _ _ h => h)
    intro A hA
    dsimp [S] at hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, id_eq] at hA ⊢
    refine ⟨⟨?_, hA.1.2⟩, ?_⟩
    · intro i hi
      have hiG := (Finset.mem_filter.mp (hA.1.1 hi)).2
      exact Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩
    · have hW : 0 ≤ (y z0 + ∑ i ∈ A, y i) / y z0 := by
        rw [add_div, div_self hy0.ne', Finset.sum_div]
        exact hA.2
      exact (div_nonneg_iff.mp hW).elim (fun h => h.1) (fun h => by linarith)
  have h21_real : 10 * ((s - 1 : ℕ) : ℝ) * N ≤ 21 * (d : ℝ) * (gG : ℝ) := by
    have hs1_le_d : ((s - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : s - 1 ≤ d)
    have hterm : 10 * ((s - 1 : ℕ) : ℝ) * (N * μ ^ 2) ≤ 10 * (d : ℝ) * (N * μ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hdenom_le : 10 * ((s - 1 : ℕ) : ℝ) * (N * μ ^ 2 + ∑ A ∈ S, (W A - μ) ^ 2) ≤
        21 * (d : ℝ) * N * μ ^ 2 := by
      linarith only [hterm, hV_bound]
    have hmul : (10 * ((s - 1 : ℕ) : ℝ) * N) * (N * μ ^ 2) ≤
        (21 * (d : ℝ) * (gG : ℝ)) * (N * μ ^ 2) := by
      calc (10 * ((s - 1 : ℕ) : ℝ) * N) * (N * μ ^ 2)
          = 10 * ((s - 1 : ℕ) : ℝ) * (N ^ 2 * μ ^ 2) := by ring
        _ ≤ 10 * ((s - 1 : ℕ) : ℝ) *
              ((N * μ ^ 2 + ∑ A ∈ S, (W A - μ) ^ 2) * (gG : ℝ)) :=
            mul_le_mul_of_nonneg_left hcant (by positivity)
        _ = (10 * ((s - 1 : ℕ) : ℝ) * (N * μ ^ 2 + ∑ A ∈ S, (W A - μ) ^ 2)) * (gG : ℝ) := by
            ring
        _ ≤ (21 * (d : ℝ) * N * μ ^ 2) * (gG : ℝ) :=
            mul_le_mul_of_nonneg_right hdenom_le (Nat.cast_nonneg _)
        _ = (21 * (d : ℝ) * (gG : ℝ)) * (N * μ ^ 2) := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  have h21_nat : 10 * (s - 1) * r.choose d ≤ 21 * d * firstElemGoodCount m k hm0 y := by
    have h1 : 10 * (s - 1) * r.choose d ≤ 21 * d * gG := by
      dsimp [N] at h21_real
      exact_mod_cast h21_real
    exact h1.trans (Nat.mul_le_mul_left _ hgG_le)
  have hr_choose : (m - 1 - d * (s - 1)) * (m - 2).choose (d - 1) ≤ d * r.choose d := by
    have hdiff : (m - 1).choose d - r.choose d ≤ (s - 1) * (m - 2).choose (d - 1) := by
      have h1 := choose_sub_choose_le r (m - 1) (d - 1) (by omega)
      have hd1 : d - 1 + 1 = d := by omega
      have hm2 : m - 1 - 1 = m - 2 := by omega
      have hsub : m - 1 - r = s - 1 := by omega
      rw [hd1, hm2, hsub] at h1
      exact h1
    have habs : (m - 1) * (m - 2).choose (d - 1) = (m - 1).choose d * d := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      conv_rhs => rw [hm1, hd1]
      exact Nat.add_one_mul_choose_eq (m - 2) (d - 1)
    have hle : r.choose d ≤ (m - 1).choose d := Nat.choose_le_choose d (by omega)
    have hds_le : d * (s - 1) ≤ m - 1 := by
      have hdk : d ≤ k := by omega
      have hsk1 : s - 1 ≤ k := by omega
      have h1 : d * (s - 1) ≤ k * k := Nat.mul_le_mul hdk hsk1
      have h1' : d * (s - 1) ≤ k ^ 2 := by rwa [sq]
      omega
    have hmul : d * ((m - 1).choose d - r.choose d) ≤ d * ((s - 1) * (m - 2).choose (d - 1)) :=
      Nat.mul_le_mul_left d hdiff
    zify [hle, hds_le] at hmul habs ⊢
    linarith only [hmul, habs]
  have hpoly : 42 * d ^ 2 * (s + 1) ≤ 10 * (s - 1) * (m - 1 - d * (s - 1)) := by
    have h1 : 3 * (s + 1) ≤ 5 * (s - 1) := by omega
    have h2 : 42 * d ^ 2 * (s + 1) ≤ 70 * d ^ 2 * (s - 1) := by
      calc 42 * d ^ 2 * (s + 1)
          = 14 * d ^ 2 * (3 * (s + 1)) := by ring
        _ ≤ 14 * d ^ 2 * (5 * (s - 1)) := Nat.mul_le_mul_left _ h1
        _ = 70 * d ^ 2 * (s - 1) := by ring
    have h3 : 70 * d ^ 2 ≤ 10 * (m - 1 - d * (s - 1)) := by
      have hds_le : d * (s - 1) ≤ d ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left d (by omega)
      have hds_le_m : d * (s - 1) ≤ m - 1 := by
        have hdk : d ≤ k := by omega
        have : d ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hdk 2
        omega
      have hk2_2k : 2 * k ≤ 8 * k ^ 2 := by omega
      zify [hds_le_m, hm0]
      have hm_int : 8 * (k : ℤ) ^ 2 - 2 * (k : ℤ) ≤ (m : ℤ) := by
        have := Int.ofNat_le.mpr hm
        zify [hk2_2k] at this
        exact this
      have hkd : (k : ℤ) = (d : ℤ) + 1 := by omega
      have hds_int : (d : ℤ) * ((s - 1 : ℕ) : ℤ) ≤ (d : ℤ) ^ 2 := by exact_mod_cast hds_le
      have hd4_int : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd4
      nlinarith only [hm_int, hkd, hds_int, hd4_int]
    calc 42 * d ^ 2 * (s + 1)
        ≤ 70 * d ^ 2 * (s - 1) := h2
      _ = (s - 1) * (70 * d ^ 2) := by ring
      _ ≤ (s - 1) * (10 * (m - 1 - d * (s - 1))) := Nat.mul_le_mul_left _ h3
      _ = 10 * (s - 1) * (m - 1 - d * (s - 1)) := by ring
  have hfinal : 21 * d ^ 2 * (2 * (s + 1) * (m - 2).choose (k - 2)) ≤
      21 * d ^ 2 * firstElemGoodCount m k hm0 y := by
    have hd2_eq : d - 1 = k - 2 := by omega
    rw [hd2_eq] at hr_choose
    calc 21 * d ^ 2 * (2 * (s + 1) * (m - 2).choose (k - 2))
        = (42 * d ^ 2 * (s + 1)) * (m - 2).choose (k - 2) := by ring
      _ ≤ (10 * (s - 1) * (m - 1 - d * (s - 1))) * (m - 2).choose (k - 2) :=
          Nat.mul_le_mul_right _ hpoly
      _ = 10 * (s - 1) * ((m - 1 - d * (s - 1)) * (m - 2).choose (k - 2)) := by ring
      _ ≤ 10 * (s - 1) * (d * r.choose d) := Nat.mul_le_mul_left _ hr_choose
      _ = d * (10 * (s - 1) * r.choose d) := by ring
      _ ≤ d * (21 * d * firstElemGoodCount m k hm0 y) :=
          Nat.mul_le_mul_left d h21_nat
      _ = 21 * d ^ 2 * firstElemGoodCount m k hm0 y := by ring
  have h21d_pos : 0 < 21 * d ^ 2 := by positivity
  exact Nat.le_of_mul_le_mul_left hfinal h21d_pos

/-! ### Section 5: One-step surplus lemma & telescoping induction -/

private lemma one_step_surplus {m k : ℕ} (hk : 2 ≤ k) (hm : 8 * k ^ 2 - 2 * k ≤ m)
    (y : Fin m → ℝ) (hanti : Antitone y) (hy : 0 ≤ ∑ i : Fin m, y i) :
    (m - 1).choose (k - 1) ≤ nonnegSubsetCount m k y ∨
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ k - 1 ∧
        0 ≤ ∑ i : Fin (m - (s + 1)), y ⟨i.val + 1, by
          have : 2 * k ≤ k ^ 2 := by nlinarith
          omega⟩ ∧
        2 * ((m - 1).choose (k - 1) - (m - (s + 1) - 1).choose (k - 1)) +
          nonnegSubsetCount (m - (s + 1)) k (fun i => y ⟨i.val + 1, by
            have : 2 * k ≤ k ^ 2 := by nlinarith
            omega⟩) ≤
          nonnegSubsetCount m k y := by
  have hk2_ge : 2 * k ≤ k ^ 2 := by nlinarith
  have hm_ge14 : 14 * k ≤ m := by omega
  let z0 : Fin m := ⟨0, by omega⟩
  have hy0_nn : 0 ≤ y z0 := by
    by_contra h
    push Not at h
    have hneg : ∀ i : Fin m, y i < 0 := fun i => lt_of_le_of_lt (hanti (Nat.zero_le i.val)) h
    have hsum : ∑ i : Fin m, y i < 0 := Finset.sum_neg (fun i _ => hneg i) ⟨z0, Finset.mem_univ _⟩
    linarith
  let tail : ℕ → ℝ := fun s =>
    y z0 + ∑ i ∈ (univ : Finset (Fin m)).filter (fun i => m - s ≤ i.val), y i
  by_cases htail_k : 0 ≤ tail (k - 1)
  · left
    refine le_trans ?_ (firstElemGoodCount_le_nonnegSubsetCount (by omega) (by omega) y)
    unfold firstElemGoodCount
    let E := (univ : Finset (Fin m)).erase z0
    have hEcard : E.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
    have hall : (E.powersetCard (k - 1)).filter (fun A => 0 ≤ y z0 + ∑ i ∈ A, y i) =
        E.powersetCard (k - 1) := by
      rw [Finset.filter_eq_self]
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      let B : Finset (Fin m) := (univ : Finset (Fin m)).filter (fun i => m - (k - 1) ≤ i.val)
      have hBcard : B.card = k - 1 := by
        have hbij : B.card = (Finset.Ico (m - (k - 1)) m).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico]; exact ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
          · intro a₁ _ a₂ _ h; exact Fin.ext h
          · intro b hb; rw [Finset.mem_Ico] at hb
            exact ⟨⟨b, hb.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]; omega
      have hsum_le : ∑ i ∈ B, y i ≤ ∑ i ∈ A, y i := by
        have hcard_eq : (B \ A).card = (A \ B).card := by
          have h1 := Finset.card_sdiff_add_card_inter B A
          have h2 := Finset.card_sdiff_add_card_inter A B
          rw [Finset.inter_comm] at h2
          omega
        let piv : Fin m := ⟨m - (k - 1), by omega⟩
        have hBA : ∑ i ∈ B \ A, y i ≤ ((B \ A).card : ℝ) * y piv := by
          calc ∑ i ∈ B \ A, y i ≤ ∑ _i ∈ B \ A, y piv := by
                refine Finset.sum_le_sum fun i hi => hanti ?_
                have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
                show m - (k - 1) ≤ i.val; exact this
            _ = ((B \ A).card : ℝ) * y piv := by rw [Finset.sum_const, nsmul_eq_mul]
        have hAB : ((A \ B).card : ℝ) * y piv ≤ ∑ i ∈ A \ B, y i := by
          calc ((A \ B).card : ℝ) * y piv
              = ∑ _i ∈ A \ B, y piv := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ A \ B, y i := by
                refine Finset.sum_le_sum fun i hi => hanti ?_
                have hnotB := (Finset.mem_sdiff.mp hi).2
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotB
                show i.val ≤ m - (k - 1); omega
        have hBsplit : ∑ i ∈ B, y i = ∑ i ∈ B \ A, y i + ∑ i ∈ B ∩ A, y i := by
          have h := Finset.sum_sdiff (s₁ := B ∩ A) (s₂ := B) Finset.inter_subset_left (f := y)
          have hsdiff : B \ (B ∩ A) = B \ A := by ext x; simp
          rw [hsdiff] at h; exact h.symm
        have hAsplit : ∑ i ∈ A, y i = ∑ i ∈ A \ B, y i + ∑ i ∈ A ∩ B, y i := by
          have h := Finset.sum_sdiff (s₁ := A ∩ B) (s₂ := A) Finset.inter_subset_left (f := y)
          have hsdiff : A \ (A ∩ B) = A \ B := by ext x; simp
          rw [hsdiff] at h; exact h.symm
        rw [hBsplit, hAsplit, Finset.inter_comm A B]
        rw [hcard_eq] at hBA
        linarith
      linarith
    rw [hall, Finset.card_powersetCard, hEcard]
  · push Not at htail_k
    right
    have hy0_pos : 0 < y z0 := by
      rcases eq_or_lt_of_le hy0_nn with hy0_eq | hy0_lt
      · exfalso
        have hall0 : ∀ i : Fin m, y i = 0 := by
          have hle0 : ∀ i : Fin m, y i ≤ 0 := fun i => (hanti (Nat.zero_le i.val)).trans_eq hy0_eq.symm
          intro i
          by_contra hne
          have hlt0 : y i < 0 := lt_of_le_of_ne (hle0 i) hne
          have hsum_neg : ∑ j : Fin m, y j < 0 := by
            have := Finset.add_sum_erase univ y (Finset.mem_univ i)
            have hrest : ∑ j ∈ univ.erase i, y j ≤ 0 :=
              Finset.sum_nonpos fun j _ => hle0 j
            linarith
          linarith
        have : tail (k - 1) = 0 := by simp [tail, hall0]
        linarith
      · exact hy0_lt
    have hex : ∃ s : ℕ, tail s < 0 := ⟨k - 1, htail_k⟩
    obtain ⟨s, hs_lt, hs_min_all⟩ : ∃ s : ℕ, tail s < 0 ∧ ∀ t < s, 0 ≤ tail t := by
      classical
      exact ⟨Nat.find hex, Nat.find_spec hex, fun t ht => not_lt.mp (Nat.find_min hex ht)⟩
    have hs_le : s ≤ k - 1 := by
      by_contra h
      push Not at h
      linarith [hs_min_all (k - 1) h]
    have hs_pos : 1 ≤ s := by
      by_contra h
      push Not at h
      have hs0 : s = 0 := by omega
      have hemp : (univ : Finset (Fin m)).filter (fun i => m ≤ i.val) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]; exact i.isLt
      have htail0 : tail 0 = y z0 := by
        dsimp [tail]; rw [hemp, Finset.sum_empty, add_zero]
      rw [hs0, htail0] at hs_lt
      linarith
    have hs_min : 0 ≤ tail (s - 1) := hs_min_all (s - 1) (by omega)
    have hmid_sum : 0 ≤ ∑ i : Fin (m - (s + 1)), y ⟨i.val + 1, by omega⟩ := by
      let T_s : Finset (Fin m) := (univ : Finset (Fin m)).filter (fun i => m - s ≤ i.val)
      let Mid : Finset (Fin m) := (univ : Finset (Fin m)).filter (fun i => 1 ≤ i.val ∧ i.val < m - s)
      have hMid_eq : ∑ i : Fin (m - (s + 1)), y ⟨i.val + 1, by omega⟩ = ∑ i ∈ Mid, y i := by
        refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 ≤ i.val + 1 ∧ i.val + 1 < m - s by omega⟩
        · intro a₁ _ a₂ _ h
          have hv : a₁.val + 1 = a₂.val + 1 := congrArg (Fin.val : Fin m → ℕ) h
          exact Fin.ext (by omega)
        · intro b hb
          have hb' := (Finset.mem_filter.mp hb).2
          exact ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (show (b.val - 1) + 1 = b.val by omega)⟩
        · intro _ _; rfl
      have hdisj : Disjoint Mid T_s := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hz0_not : z0 ∉ Mid ∪ T_s := by
        simp only [Finset.mem_union, Mid, T_s, Finset.mem_filter, Finset.mem_univ, true_and, z0]
        omega
      have huniv : insert z0 (Mid ∪ T_s) = univ := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_union, Mid, T_s, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true, Fin.ext_iff, z0]
        omega
      have htot : ∑ i : Fin m, y i = tail s + ∑ i ∈ Mid, y i := by
        rw [← huniv, Finset.sum_insert hz0_not, Finset.sum_union hdisj]
        dsimp [tail, T_s]; ring
      rw [hMid_eq]
      linarith
    have hloss : (m - 1).choose (k - 1) - (m - (s + 1) - 1).choose (k - 1) ≤
        (s + 1) * (m - 2).choose (k - 2) := by
      have h1 := choose_sub_choose_le (m - (s + 1) - 1) (m - 1) (k - 2) (by omega)
      have hk1 : k - 2 + 1 = k - 1 := by omega
      have hm2 : m - 1 - 1 = m - 2 := by omega
      have hsub : m - 1 - (m - (s + 1) - 1) = s + 1 := by omega
      rw [hk1, hm2, hsub] at h1
      exact h1
    have hgood : 2 * (s + 1) * (m - 2).choose (k - 2) ≤ firstElemGoodCount m k (by omega) y := by
      by_cases hs3 : s ≤ 3
      · have hmarkov := markov_first_elem_bound hk (by omega) y hanti hy hy0_pos
        have habs : (m - k) * (m - 2).choose (k - 2) = (m - 2).choose (k - 1) * (k - 1) := by
          have hk2 : k - 1 = (k - 2) + 1 := by omega
          have h2 := Nat.choose_succ_right_eq (m - 2) (k - 2)
          have hsub : m - 2 - (k - 2) = m - k := by omega
          rw [← hk2, hsub] at h2
          linarith
        have hpoly : 2 * k * (k - 1) * (s + 1) ≤ m - k := by
          have hs4 : s + 1 ≤ 4 := by omega
          have h1 : 2 * k * (k - 1) * (s + 1) ≤ 8 * k * (k - 1) := by
            have := Nat.mul_le_mul_left (2 * k * (k - 1)) hs4
            linarith
          have hk2_2k : 2 * k ≤ 8 * k ^ 2 := by omega
          have h2 : 8 * k * (k - 1) ≤ m - k := by
            zify [(by omega : 1 ≤ k), (by omega : k ≤ m)]
            have hm_int : 8 * (k : ℤ) ^ 2 - 2 * (k : ℤ) ≤ (m : ℤ) := by
              have := Int.ofNat_le.mpr hm
              zify [hk2_2k] at this
              exact this
            nlinarith only [hm_int]
          exact h1.trans h2
        have hmul : k * (k - 1) * (2 * (s + 1) * (m - 2).choose (k - 2)) ≤
            k * (k - 1) * firstElemGoodCount m k (by omega) y := by
          calc k * (k - 1) * (2 * (s + 1) * (m - 2).choose (k - 2))
              = (2 * k * (k - 1) * (s + 1)) * (m - 2).choose (k - 2) := by ring
            _ ≤ (m - k) * (m - 2).choose (k - 2) := Nat.mul_le_mul_right _ hpoly
            _ = (k - 1) * (m - 2).choose (k - 1) := by linarith
            _ ≤ (k - 1) * (k * firstElemGoodCount m k (by omega) y) :=
                Nat.mul_le_mul_left _ hmarkov
            _ = k * (k - 1) * firstElemGoodCount m k (by omega) y := by ring
        have hkpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
        exact Nat.le_of_mul_le_mul_left hmul hkpos
      · push Not at hs3
        have hk5 : 5 ≤ k := by omega
        have htail_eq : m - (s - 1) = m - s + 1 := by omega
        have hmin_ge' : 0 ≤ y z0 +
            ∑ i ∈ (univ : Finset (Fin m)).filter (fun i => m - s + 1 ≤ i.val), y i := by
          dsimp [tail] at hs_min
          rw [← htail_eq]
          exact hs_min
        exact cantelli_first_elem_bound hk5 (by omega) hs_le hm (by omega) y hanti hy hy0_pos hmin_ge' hs_lt
    have hstep := nonnegSubsetCount_ge_first_add_middle (m := m) (k := k) (s := s) (by omega) (by omega) y
    have hloss2 : 2 * ((m - 1).choose (k - 1) - (m - (s + 1) - 1).choose (k - 1)) ≤
        firstElemGoodCount m k (by omega) y := by
      calc 2 * ((m - 1).choose (k - 1) - (m - (s + 1) - 1).choose (k - 1))
          ≤ 2 * ((s + 1) * (m - 2).choose (k - 2)) := Nat.mul_le_mul_left 2 hloss
        _ = 2 * (s + 1) * (m - 2).choose (k - 2) := by ring
        _ ≤ firstElemGoodCount m k (by omega) y := hgood
    refine ⟨s, hs_pos, hs_le, hmid_sum, ?_⟩
    exact le_trans (Nat.add_le_add_right hloss2 _) hstep

private lemma mms_aux {n k : ℕ} (hk : 2 ≤ k) (hn : 8 * k ^ 2 ≤ n) :
    ∀ m : ℕ, n - 2 * k + 2 ≤ m → m ≤ n →
      ∀ (y : Fin m → ℝ), Antitone y → 0 ≤ ∑ i : Fin m, y i →
        (n - 1).choose (k - 1) ≤
          nonnegSubsetCount m k y + 2 * ((n - 1).choose (k - 1) - (m - 1).choose (k - 1)) := by
  have hk2_ge : 2 * k ≤ k ^ 2 := by nlinarith
  have hn_ge16 : 16 * k ≤ n := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm_lo hm_hi y hanti hy
    by_cases hbase : k - 1 ≤ n - m
    · have hm_ge_k : k ≤ m := by omega
      have hdvd := nonnegSubsetCount_antitone_dvd_floor (by omega) hm_ge_k y hanti hy
      let m' : ℕ := k * (m / k)
      have hm'le : m' ≤ m := Nat.mul_div_le m k
      have hm'ge_k : k ≤ m' := by
        have hdiv : 1 ≤ m / k := Nat.div_pos hm_ge_k (by omega)
        dsimp [m']
        exact Nat.le_mul_of_pos_right k (by omega)
      have hrem : m - m' ≤ k - 1 := by
        have hlt : m % k < k := Nat.mod_lt m (by omega)
        have hdm := Nat.div_add_mod m k
        dsimp [m']; omega
      have hleft : (k - 1) * (m - 1).choose (k - 2) ≤
          (n - 1).choose (k - 1) - (m - 1).choose (k - 1) := by
        have h1 := choose_sub_choose_ge (m - 1) (n - 1) (k - 2) (by omega)
        have hk1 : k - 2 + 1 = k - 1 := by omega
        have hsub : n - 1 - (m - 1) = n - m := by omega
        rw [hk1, hsub] at h1
        exact le_trans (Nat.mul_le_mul_right _ hbase) h1
      have hright : (m - 1).choose (k - 1) - (m' - 1).choose (k - 1) ≤
          (k - 1) * (m - 1).choose (k - 2) := by
        have h1 := choose_sub_choose_le (m' - 1) (m - 1) (k - 2) (by omega)
        have hk1 : k - 2 + 1 = k - 1 := by omega
        have hsub : m - 1 - (m' - 1) = m - m' := by omega
        rw [hk1, hsub] at h1
        calc (m - 1).choose (k - 1) - (m' - 1).choose (k - 1)
            ≤ (m - m') * (m - 1 - 1).choose (k - 2) := h1
          _ ≤ (m - m') * (m - 1).choose (k - 2) :=
              Nat.mul_le_mul_left _ (Nat.choose_le_choose (k - 2) (by omega))
          _ ≤ (k - 1) * (m - 1).choose (k - 2) := Nat.mul_le_mul_right _ hrem
      have hle1 : (m' - 1).choose (k - 1) ≤ (m - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      have hle2 : (m - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      dsimp [m'] at hle1 hright
      omega
    · push Not at hbase
      have hm_big : 8 * k ^ 2 - 2 * k ≤ m := by omega
      rcases one_step_surplus hk hm_big y hanti hy with hstop | ⟨s, hs1, hsk, hy', hstep⟩
      · have hle : (m - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
          Nat.choose_le_choose (k - 1) (by omega)
        omega
      · let m₁ : ℕ := m - (s + 1)
        have hm₁_lt : m₁ < m := by omega
        have hm₁_lo : n - 2 * k + 2 ≤ m₁ := by omega
        have hm₁_hi : m₁ ≤ n := by omega
        let y' : Fin m₁ → ℝ := fun i => y ⟨i.val + 1, by omega⟩
        have hy'_anti : Antitone y' := fun i j hij => hanti (show i.val + 1 ≤ j.val + 1 by omega)
        have hih := ih m₁ hm₁_lt hm₁_lo hm₁_hi y' hy'_anti hy'
        have hle1 : (m₁ - 1).choose (k - 1) ≤ (m - 1).choose (k - 1) :=
          Nat.choose_le_choose (k - 1) (by omega)
        have hle2 : (m - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
          Nat.choose_le_choose (k - 1) (by omega)
        dsimp [m₁, y'] at hih hle1
        omega

/--
**Chowdhury–Sarkis–Shahriari (2014): the Manickam–Miklós–Singhi conjecture holds for
$n \ge 8k^2$.**
-/
theorem manickam_miklos_singhi_conjecture.variants.quadratic (n k : ℕ) (hk : 1 ≤ k)
    (hn : 8 * k ^ 2 ≤ n) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [Nat.sub_self, Nat.choose_zero_right]
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by nlinarith⟩, Finset.mem_univ _⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin n, 0 ≤ x i := by
      by_contra h
      push Not at h
      have hneg : ∑ i : Fin n, x i < 0 := Finset.sum_neg (fun i _ => h i) hne
      linarith
    refine Finset.card_pos.mpr ⟨{i}, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, Finset.card_singleton i⟩, by simpa using hi⟩
  · have hk2 : 2 ≤ k := by omega
    have hk2_ge : 2 * k ≤ k ^ 2 := by nlinarith
    obtain ⟨e, he⟩ := exists_antitone_perm x
    rw [← nonnegSubsetCount_comp_equiv x e]
    have hsum : 0 ≤ ∑ i : Fin n, (x ∘ e) i := by
      change 0 ≤ ∑ i : Fin n, x (e i)
      rw [Equiv.sum_comp e x, hx]
    have hres := mms_aux hk2 hn n (by omega) le_rfl (x ∘ e) he hsum
    simpa using hres

end ManickamMiklosSinghiConjecture
