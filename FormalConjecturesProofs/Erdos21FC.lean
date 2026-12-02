module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Filter

namespace Erdos21

def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

section Helpers

open scoped Classical

/-- The degree of a vertex `v` in a finite family of sets `H`. -/
private def deg (H : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (H.filter (fun A => v ∈ A)).card

/-- For every `n ≥ 1`, the family of all `n`-element subsets of `{0, ..., 2n - 2}` is an
Erdős–Lovász family. -/
private lemma exists_erdosLovaszFamily {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F := by
  let U := Finset.range (2 * n - 1)
  refine ⟨U.powersetCard n, ?_, ?_, ?_⟩
  · intro A hA
    exact (Finset.mem_powersetCard.mp hA).2
  · intro A hA B hB
    obtain ⟨hAU, hAc⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hBU, hBc⟩ := Finset.mem_powersetCard.mp hB
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := Finset.card_union_add_card_inter A B
    rw [hemp, Finset.card_empty, add_zero, hAc, hBc] at hcard
    have hsub : (A ∪ B).card ≤ U.card :=
      Finset.card_le_card (Finset.union_subset hAU hBU)
    have hU : U.card = 2 * n - 1 := Finset.card_range (2 * n - 1)
    omega
  · intro S hS
    have hU : U.card = 2 * n - 1 := Finset.card_range (2 * n - 1)
    have hsub : U ⊆ (U \ S) ∪ S := by
      intro x hx
      by_cases h : x ∈ S
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have hle : U.card ≤ (U \ S).card + S.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le (U \ S) S)
    have hdiff : n ≤ (U \ S).card := by omega
    obtain ⟨A, hAsub, hAc⟩ := Finset.exists_subset_card_eq hdiff
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨hAsub.trans Finset.sdiff_subset, hAc⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxS hxA
    exact (Finset.mem_sdiff.mp (hAsub hxA)).2 hxS

/-- Greedily delete vertices of degree at least `k` until all remaining vertices have degree
strictly less than `k`. -/
private lemma greedy_delete {k : ℕ} (hk : 1 ≤ k) (H : Finset (Finset ℕ)) :
    ∃ T : Finset ℕ,
      k * T.card + (H.filter (fun A => Disjoint T A)).card ≤ H.card ∧
      ∀ v : ℕ, deg (H.filter (fun A => Disjoint T A)) v < k := by
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | h m ih =>
    by_cases hdeg : ∃ v : ℕ, k ≤ deg H v
    · obtain ⟨v, hv⟩ := hdeg
      let H₁ := H.filter (fun A => v ∉ A)
      have hsplit : deg H v + H₁.card = H.card := by
        rw [deg, ← Finset.card_union_of_disjoint]
        · congr 1
          ext A
          simp only [H₁, Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro A hA1 hA2
          exact (Finset.mem_filter.mp hA2).2 (Finset.mem_filter.mp hA1).2
      have hlt : H₁.card < m := by omega
      obtain ⟨T₁, hcard₁, hdeg₁⟩ := ih H₁.card hlt H₁ rfl
      have hfilt : H.filter (fun A => Disjoint (insert v T₁) A) =
          H₁.filter (fun A => Disjoint T₁ A) := by
        ext A
        simp only [H₁, Finset.mem_filter, Finset.disjoint_insert_left]
        tauto
      refine ⟨insert v T₁, ?_, ?_⟩
      · rw [hfilt]
        have hins : (insert v T₁).card ≤ T₁.card + 1 := Finset.card_insert_le v T₁
        have hmul : k * (insert v T₁).card ≤ k * T₁.card + k := by
          calc k * (insert v T₁).card ≤ k * (T₁.card + 1) := Nat.mul_le_mul_left k hins
            _ = k * T₁.card + k := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · rw [hfilt]
        exact hdeg₁
    · refine ⟨∅, ?_, ?_⟩
      · have hfilt : H.filter (fun A => Disjoint (∅ : Finset ℕ) A) = H := by
          ext A; simp
        rw [hfilt]; simp; omega
      · have hfilt : H.filter (fun A => Disjoint (∅ : Finset ℕ) A) = H := by
          ext A; simp
        rw [hfilt]
        intro v
        by_contra hlt
        exact hdeg ⟨v, by omega⟩

/-- An intersecting `n`-uniform family of maximum degree at most `d` has size at most
`(d - 1) * n + 1`. -/
private lemma card_le_of_max_deg {n d : ℕ} (H : Finset (Finset ℕ))
    (hunif : ∀ A ∈ H, A.card = n)
    (hinter : ∀ A ∈ H, ∀ B ∈ H, (A ∩ B).Nonempty)
    (hdeg : ∀ v : ℕ, deg H v ≤ d) :
    H.card ≤ (d - 1) * n + 1 := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  · let H' := H.erase A₀
    have hHcard : H.card = H'.card + 1 := (Finset.card_erase_add_one hA₀).symm
    have hsub : H' ⊆ A₀.biUnion (fun v => H'.filter (fun B => v ∈ B)) := by
      intro B hB
      have hBmem : B ∈ H := Finset.mem_of_mem_erase hB
      obtain ⟨v, hv⟩ := hinter A₀ hA₀ B hBmem
      rw [Finset.mem_inter] at hv
      exact Finset.mem_biUnion.mpr ⟨v, hv.1, Finset.mem_filter.mpr ⟨hB, hv.2⟩⟩
    have hbound : H'.card ≤ ∑ v ∈ A₀, (H'.filter (fun B => v ∈ B)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hterm : ∀ v ∈ A₀, (H'.filter (fun B => v ∈ B)).card ≤ d - 1 := by
      intro v hv
      have heq : H'.filter (fun B => v ∈ B) = (H.filter (fun B => v ∈ B)).erase A₀ := by
        ext B
        simp only [H', Finset.mem_filter, Finset.mem_erase]
        tauto
      have hmem : A₀ ∈ H.filter (fun B => v ∈ B) := Finset.mem_filter.mpr ⟨hA₀, hv⟩
      have hc : ((H.filter (fun B => v ∈ B)).erase A₀).card + 1 = deg H v :=
        Finset.card_erase_add_one hmem
      have hd : deg H v ≤ d := hdeg v
      rw [heq]
      omega
    have hsum : ∑ v ∈ A₀, (H'.filter (fun B => v ∈ B)).card ≤ ∑ _v ∈ A₀, (d - 1) :=
      Finset.sum_le_sum hterm
    have hconst : ∑ _v ∈ A₀, (d - 1) = n * (d - 1) := by
      rw [Finset.sum_const, hunif A₀ hA₀, smul_eq_mul]
    rw [hHcard]
    have hmul_comm : n * (d - 1) = (d - 1) * n := Nat.mul_comm n (d - 1)
    omega

/-- Any intersecting family `H` admits a hitting set of size at most `⌈|H| / 2⌉`. -/
private lemma exists_hitting_set_of_intersecting (H : Finset (Finset ℕ))
    (hinter : ∀ A ∈ H, ∀ B ∈ H, (A ∩ B).Nonempty) :
    ∃ T : Finset ℕ, 2 * T.card ≤ H.card + 1 ∧ ∀ A ∈ H, ¬ Disjoint T A := by
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | h m ih =>
    rcases H.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
    · exact ⟨∅, by simp, by simp⟩
    · rcases (H.erase A).eq_empty_or_nonempty with h1 | ⟨B, hB⟩
      · obtain ⟨x, hx⟩ := hinter A hA A hA
        rw [Finset.inter_self] at hx
        refine ⟨{x}, ?_, ?_⟩
        · have : 1 ≤ H.card := Finset.one_le_card.mpr ⟨A, hA⟩
          simp; omega
        · intro E hE
          have hEA : E = A := by
            by_contra hne
            have hmem : E ∈ H.erase A := Finset.mem_erase.mpr ⟨hne, hE⟩
            rw [h1] at hmem
            simp at hmem
          subst hEA
          intro hdisj
          exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self x) hx
      · have hBmem : B ∈ H := Finset.mem_of_mem_erase hB
        obtain ⟨x, hx⟩ := hinter A hA B hBmem
        rw [Finset.mem_inter] at hx
        let H' := (H.erase A).erase B
        have hH'sub : H' ⊆ H :=
          (Finset.erase_subset B (H.erase A)).trans (Finset.erase_subset A H)
        have hc1 : (H.erase A).card + 1 = H.card := Finset.card_erase_add_one hA
        have hc2 : H'.card + 1 = (H.erase A).card := Finset.card_erase_add_one hB
        have hlt : H'.card < m := by omega
        obtain ⟨T', hT'card, hT'hit⟩ :=
          ih H'.card hlt H' (fun X hX Y hY => hinter X (hH'sub hX) Y (hH'sub hY)) rfl
        refine ⟨insert x T', ?_, ?_⟩
        · have hins : (insert x T').card ≤ T'.card + 1 := Finset.card_insert_le x T'
          omega
        · intro E hE hdisj
          by_cases hEA : E = A
          · subst hEA
            exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x T') hx.1
          · by_cases hEB : E = B
            · subst hEB
              exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x T') hx.2
            · have hEH' : E ∈ H' :=
                Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hE⟩⟩
              exact hT'hit E hEH' (hdisj.mono_left (Finset.subset_insert x T'))

/-- Erdős–Lovász (1975) lower bound: every Erdős–Lovász family of `n`-sets has size at least
`(8 / 3) n - 3`, expressed in `ℕ` as `8 * n ≤ 3 * F.card + 9`. -/
private lemma card_lower_bound {n : ℕ} (hn : 1 ≤ n) {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) :
    8 * n ≤ 3 * F.card + 9 := by
  obtain ⟨hunif, hinter, hcov⟩ := hF
  obtain ⟨T₁, hcard₁, hdeg₁⟩ := greedy_delete (k := 4) (by omega) F
  let H₃ := F.filter (fun A => Disjoint T₁ A)
  have hH₃sub : H₃ ⊆ F := Finset.filter_subset _ F
  obtain ⟨T₂, hcard₂, hdeg₂⟩ := greedy_delete (k := 3) (by omega) H₃
  let H₂ := H₃.filter (fun A => Disjoint T₂ A)
  have hH₂sub : H₂ ⊆ H₃ := Finset.filter_subset _ H₃
  have hH₃le : H₃.card ≤ 2 * n + 1 := by
    have h := card_le_of_max_deg (n := n) (d := 3) H₃
      (fun A hA => hunif A (hH₃sub hA))
      (fun A hA B hB => hinter A (hH₃sub hA) B (hH₃sub hB))
      (fun v => Nat.lt_succ_iff.mp (hdeg₁ v))
    omega
  have hH₂le : H₂.card ≤ n + 1 := by
    have h := card_le_of_max_deg (n := n) (d := 2) H₂
      (fun A hA => hunif A (hH₃sub (hH₂sub hA)))
      (fun A hA B hB => hinter A (hH₃sub (hH₂sub hA)) B (hH₃sub (hH₂sub hB)))
      (fun v => Nat.lt_succ_iff.mp (hdeg₂ v))
    omega
  obtain ⟨T₃, hT₃card, hT₃hit⟩ :=
    exists_hitting_set_of_intersecting H₂
      (fun A hA B hB => hinter A (hH₃sub (hH₂sub hA)) B (hH₃sub (hH₂sub hB)))
  let S := T₁ ∪ T₂ ∪ T₃
  have hSbig : n ≤ S.card := by
    by_contra hlt
    have hSle : S.card ≤ n - 1 := by omega
    obtain ⟨A, hAF, hdisj⟩ := hcov S hSle
    have hdisj₁ : Disjoint T₁ A :=
      hdisj.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)
    have hdisj₂ : Disjoint T₂ A :=
      hdisj.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)
    have hdisj₃ : Disjoint T₃ A :=
      hdisj.mono_left Finset.subset_union_right
    have hAH₃ : A ∈ H₃ := Finset.mem_filter.mpr ⟨hAF, hdisj₁⟩
    have hAH₂ : A ∈ H₂ := Finset.mem_filter.mpr ⟨hAH₃, hdisj₂⟩
    exact hT₃hit A hAH₂ hdisj₃
  have hScard : S.card ≤ T₁.card + T₂.card + T₃.card :=
    (Finset.card_union_le (T₁ ∪ T₂) T₃).trans
      (Nat.add_le_add_right (Finset.card_union_le T₁ T₂) T₃.card)
  change 4 * T₁.card + H₃.card ≤ F.card at hcard₁
  change 3 * T₂.card + H₂.card ≤ H₃.card at hcard₂
  omega

end Helpers

/-- Erdős–Lovász (1975) lower bound on `f n`: every intersecting `n`-uniform hypergraph with
covering number `n` has at least `(8 / 3) * n - 3` edges. -/
theorem erdos_21.variants.lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n := by
  by_cases hn : n = 0
  · subst hn
    have h0 : (0 : ℝ) ≤ (f 0 : ℝ) := Nat.cast_nonneg _
    linarith
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hne : {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}.Nonempty := by
      obtain ⟨F, hF⟩ := exists_erdosLovaszFamily hn1
      exact ⟨F.card, F, hF, rfl⟩
    obtain ⟨F, hF, hFcard⟩ := Nat.sInf_mem hne
    have hnat : 8 * n ≤ 3 * f n + 9 := by
      rw [f, ← hFcard]
      exact card_lower_bound hn1 hF
    have hreal : (8 : ℝ) * (n : ℝ) ≤ 3 * (f n : ℝ) + 9 := by
      exact_mod_cast hnat
    linarith

end Erdos21
