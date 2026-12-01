module

public import FormalConjecturesProofs.Erdos775FC
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

namespace SimpleGraph

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace Erdos611

def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

section Helpers

variable {V : Type}

/-- Every clique of a finite graph extends to a maximal clique. -/
lemma exists_maxClique_superset [Finite V] (G : SimpleGraph V) {A : Finset V}
    (hA : G.IsClique (A : Set V)) :
    ∃ S : Finset V, A ⊆ S ∧ Maximal (fun T : Finset V => G.IsClique (T : Set V)) S := by
  obtain ⟨S, hAS, hS⟩ :=
    Finite.exists_le_maximal (p := fun T : Finset V => G.IsClique (T : Set V)) hA
  exact ⟨S, hAS, hS⟩

/-- A vertex outside a maximal clique has a non-neighbour inside it. -/
lemma maxClique_not_mem [DecidableEq V] (G : SimpleGraph V) {S : Finset V}
    (hS : Maximal (fun T : Finset V => G.IsClique (T : Set V)) S) {v : V} (hv : v ∉ S) :
    ∃ w ∈ S, ¬ G.Adj v w := by
  by_contra h
  push Not at h
  have hc : G.IsClique ((insert v S : Finset V) : Set V) := by
    rw [Finset.coe_insert]
    exact hS.1.insert (fun b hb _ => h b hb)
  have := hS.2 hc (Finset.subset_insert v S)
  exact hv (this (Finset.mem_insert_self v S))

lemma clique_adj (G : SimpleGraph V) {S : Finset V} (hS : G.IsClique (S : Set V)) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) : G.Adj u v :=
  hS (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv

lemma tau_eq_one [Fintype V] (G : SimpleGraph V) (S₀ : Finset V) (hS₀ : G.IsBigMaximalClique S₀)
    (v : V) (hv : ∀ w, w ≠ v → G.Adj v w) : G.cliqueTransversalNumber = 1 := by
  classical
  have hT : G.IsCliqueTransversal {v} := by
    intro s hs
    refine ⟨v, ?_, Finset.mem_singleton_self v⟩
    by_contra hvs
    obtain ⟨w, hw, hnw⟩ := maxClique_not_mem G hs.1 hvs
    exact hnw (hv w (fun h => hvs (h ▸ hw)))
  have hne : ({k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k} : Set ℕ).Nonempty :=
    ⟨1, {v}, hT, Finset.card_singleton v⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨{v}, hT, Finset.card_singleton v⟩
  · apply le_csInf hne
    rintro k ⟨T, hT', rfl⟩
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Finset.card_eq_zero] at h0
    subst h0
    obtain ⟨u, -, hu'⟩ := hT' S₀ hS₀
    simp at hu'

lemma two_le_tau [Fintype V] (G : SimpleGraph V) (S₀ : Finset V) (hS₀ : G.IsBigMaximalClique S₀)
    (h : ∀ v, ∃ S, G.IsBigMaximalClique S ∧ v ∉ S) : 2 ≤ G.cliqueTransversalNumber := by
  have huniv : G.IsCliqueTransversal Finset.univ := by
    intro s hs
    obtain ⟨u, hu⟩ : s.Nonempty := Finset.card_pos.1 (by have := hs.2; omega)
    exact ⟨u, hu, Finset.mem_univ u⟩
  have hne : ({k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k} : Set ℕ).Nonempty :=
    ⟨_, Finset.univ, huniv, rfl⟩
  apply le_csInf hne
  rintro k ⟨T, hT, rfl⟩
  by_contra hlt
  have hc : T.card = 0 ∨ T.card = 1 := by omega
  rcases hc with hc | hc
  · rw [Finset.card_eq_zero] at hc
    subst hc
    obtain ⟨u, -, hu'⟩ := hT S₀ hS₀
    simp at hu'
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
    obtain ⟨S, hS, hvS⟩ := h v
    obtain ⟨u, hu, hu'⟩ := hT S hS
    rw [Finset.mem_singleton] at hu'
    exact hvS (hu' ▸ hu)

end Helpers

lemma arithA (a k : ℕ) (h : (k + 3) ^ 2 ≤ 4 * (a + k)) (ha : a ≤ k) : False := by
  zify at h ha
  nlinarith [sq_nonneg ((k : ℤ) - 1)]

lemma arithB (a k d : ℕ) (h : (k + d + 3) ^ 2 ≤ 4 * (a + (k + d))) (ha : a ≤ k * d + 1) :
    False := by
  zify at h ha
  nlinarith [sq_nonneg ((k : ℤ) - d)]

/-- Under the Bollobás–Erdős hypothesis, `G` has a vertex adjacent to every other vertex. -/
lemma exists_universal {n : ℕ} (G : SimpleGraph (Fin n))
    (hAll : AllMaximalCliquesAtLeast G ((n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ))) :
    ∃ v : Fin n, ∀ w, w ≠ v → G.Adj v w := by
  classical
  by_contra hcon
  push Not at hcon
  -- a maximal clique of minimum size
  obtain ⟨S₀, -, hS₀⟩ := exists_maxClique_superset G (A := ∅) (by simp)
  have hne : (Finset.univ.filter
      (fun T : Finset (Fin n) => Maximal (fun T : Finset (Fin n) =>
        G.IsClique (T : Set (Fin n))) T)).Nonempty :=
    ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀⟩⟩
  obtain ⟨I, hImem, hImin⟩ := Finset.exists_min_image _ Finset.card hne
  have hI : Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) I :=
    (Finset.mem_filter.1 hImem).2
  have hImin' : ∀ J, Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) J →
      I.card ≤ J.card := fun J hJ => hImin J (Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩)
  have hcard : I.card + Iᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ I
    rw [Fintype.card_fin] at this
    omega
  have hmemC : ∀ x, x ∈ Iᶜ ↔ x ∉ I := fun x => Finset.mem_compl
  -- the complement dominates `I` in the complement graph
  have hDomC : ∀ w ∈ I, ∃ x ∈ Iᶜ, ¬ G.Adj x w := by
    intro w hw
    obtain ⟨u, hu, hnu⟩ := hcon w
    refine ⟨u, (hmemC u).2 ?_, fun h => hnu h.symm⟩
    intro huI
    exact hnu (clique_adj G hI.1 hw huI hu.symm)
  have hne2 : (Iᶜ.powerset.filter
      (fun X : Finset (Fin n) => ∀ w ∈ I, ∃ x ∈ X, ¬ G.Adj x w)).Nonempty :=
    ⟨Iᶜ, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 subset_rfl, hDomC⟩⟩
  obtain ⟨X, hXmem, hXmin⟩ := Finset.exists_min_image _ Finset.card hne2
  rw [Finset.mem_filter, Finset.mem_powerset] at hXmem
  obtain ⟨hXC, hXD⟩ := hXmem
  -- every element of `X` has a private non-neighbour in `I`
  have hpriv : ∀ x' ∈ X, ∃ w ∈ I, ¬ G.Adj x' w ∧ ∀ x ∈ X, x ≠ x' → G.Adj x w := by
    intro x' hx'
    have hnot : ¬ ∀ w ∈ I, ∃ x ∈ X.erase x', ¬ G.Adj x w := by
      intro hD
      have := hXmin (X.erase x') (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hXC), hD⟩)
      rw [Finset.card_erase_of_mem hx'] at this
      have : 0 < X.card := Finset.card_pos.2 ⟨x', hx'⟩
      omega
    push Not at hnot
    obtain ⟨w, hw, hall⟩ := hnot
    refine ⟨w, hw, ?_, ?_⟩
    · obtain ⟨x, hx, hnx⟩ := hXD w hw
      by_cases hxx : x = x'
      · exact hxx ▸ hnx
      · exact absurd (hall x (Finset.mem_erase.2 ⟨hxx, hx⟩)) hnx
    · intro x hx hxx
      exact hall x (Finset.mem_erase.2 ⟨hxx, hx⟩)
  -- the sets `Y_x`
  have hY : ∀ x ∈ X, ∃ Y : Finset (Fin n), (∀ y ∈ Y, y ∉ I ∧ y ∉ X) ∧
      (I.filter (fun w => ¬ G.Adj x w)).card ≤ Y.card + 1 ∧
      (∀ y ∈ Y, ∀ w ∈ I, ¬ G.Adj y w → ¬ G.Adj x w) := by
    intro x hx
    have hxI : x ∉ I := (hmemC x).1 (hXC hx)
    have hAcl : G.IsClique ((insert x (I.filter (fun w => G.Adj x w)) : Finset (Fin n)) :
        Set (Fin n)) := by
      rw [Finset.coe_insert]
      refine (hI.1.subset ?_).insert ?_
      · intro z hz
        exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
      · intro b hb _
        exact (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    obtain ⟨J, hIJ, hJ⟩ := exists_maxClique_superset G hAcl
    have hxJ : x ∈ J := hIJ (Finset.mem_insert_self x _)
    have hAJ : ∀ w ∈ I, G.Adj x w → w ∈ J := fun w hw hxw =>
      hIJ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, hxw⟩))
    refine ⟨(J.filter (fun j => j ∉ I)).erase x, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨hyx, hy'⟩ := Finset.mem_erase.1 hy
      obtain ⟨hyJ, hyI⟩ := Finset.mem_filter.1 hy'
      refine ⟨hyI, fun hyX => ?_⟩
      obtain ⟨w, hwI, hnyw, hall⟩ := hpriv y hyX
      have hwJ : w ∈ J := hAJ w hwI (hall x hx (Ne.symm hyx))
      exact hnyw (clique_adj G hJ.1 hyJ hwJ (fun h => hyI (h ▸ hwI)))
    · have hJcard := hImin' J hJ
      have hsub : J ⊆ I.filter (fun w => G.Adj x w) ∪
          insert x ((J.filter (fun j => j ∉ I)).erase x) := by
        intro j hj
        by_cases hjI : j ∈ I
        · apply Finset.mem_union_left
          rw [Finset.mem_filter]
          exact ⟨hjI, clique_adj G hJ.1 hxJ hj (fun h => hxI (h ▸ hjI))⟩
        · apply Finset.mem_union_right
          by_cases hjx : j = x
          · rw [hjx]
            exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.2 ⟨hjx, Finset.mem_filter.2 ⟨hj, hjI⟩⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (I.filter (fun w => G.Adj x w))
        (insert x ((J.filter (fun j => j ∉ I)).erase x))
      have h3 := Finset.card_insert_le x ((J.filter (fun j => j ∉ I)).erase x)
      have h4 : (I.filter (fun w => G.Adj x w)).card +
          (I.filter (fun w => ¬ G.Adj x w)).card = I.card :=
        Finset.card_filter_add_card_filter_not _
      omega
    · intro y hy w hwI hnyw hxw
      obtain ⟨hyx, hy'⟩ := Finset.mem_erase.1 hy
      obtain ⟨hyJ, hyI⟩ := Finset.mem_filter.1 hy'
      exact hnyw (clique_adj G hJ.1 hyJ (hAJ w hwI hxw) (fun h => hyI (h ▸ hwI)))
  choose! Y hYsub hYcard hYN using hY
  have hYD : ∀ x ∈ X, Y x ⊆ Iᶜ \ X := by
    intro x hx y hy
    obtain ⟨h1, h2⟩ := hYsub x hx y hy
    exact Finset.mem_sdiff.2 ⟨(hmemC y).2 h1, h2⟩
  have hd : (Iᶜ \ X).card + X.card = Iᶜ.card := Finset.card_sdiff_add_card_eq_card hXC
  -- the real-number inequality from the hypothesis
  have hreal := hAll _ ⟨I, hI, rfl⟩
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  have hcr : (I.card : ℝ) + Iᶜ.card = n := by exact_mod_cast hcard
  have key : ((Iᶜ.card : ℝ) + 3) ^ 2 ≤ 4 * n := by
    have h1 : (Iᶜ.card : ℝ) + 3 ≤ 2 * Real.sqrt n := by linarith
    have h2 := mul_le_mul h1 h1 (by positivity) (by positivity)
    nlinarith
  have keyN : (Iᶜ.card + 3) ^ 2 ≤ 4 * (I.card + Iᶜ.card) := by
    have : ((Iᶜ.card : ℝ) + 3) ^ 2 ≤ 4 * ((I.card : ℝ) + Iᶜ.card) := by rw [hcr]; exact key
    exact_mod_cast this
  by_cases hD : (Iᶜ \ X).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hD
    have hy₀I : y₀ ∉ I := (hmemC y₀).1 (Finset.mem_sdiff.1 hy₀).1
    obtain ⟨w₀, hw₀I, hnw₀⟩ := maxClique_not_mem G hI hy₀I
    have hbound : ∀ x ∈ X,
        ((I.filter (fun w => ¬ G.Adj x w)).erase w₀).card ≤ (Iᶜ \ X).card := by
      intro x hx
      by_cases hy : y₀ ∈ Y x
      · have hw : w₀ ∈ I.filter (fun w => ¬ G.Adj x w) :=
          Finset.mem_filter.2 ⟨hw₀I, hYN x hx y₀ hy w₀ hw₀I hnw₀⟩
        rw [Finset.card_erase_of_mem hw]
        have := hYcard x hx
        have := Finset.card_le_card (hYD x hx)
        omega
      · have hsub : Y x ⊆ (Iᶜ \ X).erase y₀ := fun y hyY =>
          Finset.mem_erase.2 ⟨fun h => hy (h ▸ hyY), hYD x hx hyY⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hy₀] at h1
        have h2 := Finset.card_erase_le (s := I.filter (fun w => ¬ G.Adj x w)) (a := w₀)
        have := hYcard x hx
        have : 0 < (Iᶜ \ X).card := Finset.card_pos.2 ⟨y₀, hy₀⟩
        omega
    have hcov : I.erase w₀ ⊆
        X.biUnion (fun x => (I.filter (fun w => ¬ G.Adj x w)).erase w₀) := by
      intro w hw
      obtain ⟨hww₀, hwI⟩ := Finset.mem_erase.1 hw
      obtain ⟨x, hx, hnx⟩ := hXD w hwI
      exact Finset.mem_biUnion.2
        ⟨x, hx, Finset.mem_erase.2 ⟨hww₀, Finset.mem_filter.2 ⟨hwI, hnx⟩⟩⟩
    have h1 := (Finset.card_le_card hcov).trans
      (Finset.card_biUnion_le_card_mul _ _ _ hbound)
    rw [Finset.card_erase_of_mem hw₀I] at h1
    have hIpos : 0 < I.card := Finset.card_pos.2 ⟨w₀, hw₀I⟩
    have ha : I.card ≤ X.card * (Iᶜ \ X).card + 1 := by omega
    rw [← hd, add_comm (Iᶜ \ X).card X.card] at keyN
    exact arithB I.card X.card (Iᶜ \ X).card keyN ha
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    have hbound : ∀ x ∈ X, (I.filter (fun w => ¬ G.Adj x w)).card ≤ 1 := by
      intro x hx
      have hYe : Y x = ∅ := Finset.subset_empty.1 (hD ▸ hYD x hx)
      have := hYcard x hx
      rw [hYe, Finset.card_empty] at this
      omega
    have hcov : I ⊆ X.biUnion (fun x => I.filter (fun w => ¬ G.Adj x w)) := by
      intro w hwI
      obtain ⟨x, hx, hnx⟩ := hXD w hwI
      exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨hwI, hnx⟩⟩
    have h1 := (Finset.card_le_card hcov).trans
      (Finset.card_biUnion_le_card_mul _ _ _ hbound)
    rw [hD, Finset.card_empty, zero_add] at hd
    rw [← hd] at keyN
    exact arithA I.card X.card keyN (by omega)

theorem erdos_611.variants.bollobas_erdos :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G ((n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ)) →
        G.cliqueTransversalNumber = 1 := by
  intro n G hAll
  have big : ∀ S, Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S →
      2 ≤ S.card := by
    intro S hS
    have h := hAll _ ⟨S, hS, rfl⟩
    have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h2 : (2 : ℝ) ≤ S.card := by nlinarith [sq_nonneg (Real.sqrt n - 1)]
    exact_mod_cast h2
  obtain ⟨S₀, -, hS₀⟩ := exists_maxClique_superset G (A := ∅) (by simp)
  obtain ⟨v, hv⟩ := exists_universal G hAll
  exact tau_eq_one G S₀ ⟨hS₀, big S₀ hS₀⟩ v hv

/-! ### The sharpness construction -/

/-- The identification `Fin (m ^ 2) ≃ Fin m × Fin m`. -/
def sqEquiv (m : ℕ) : Fin (m ^ 2) ≃ Fin m × Fin m :=
  (finCongr (sq m)).trans finProdFinEquiv.symm

/-- `p` is a centre (first coordinate `0`) and `p'` is a centre or one of its leaves. -/
def sharpRel {m : ℕ} (p p' : Fin m × Fin m) : Prop :=
  p.1.val = 0 ∧ (p'.1.val = 0 ∨ p.2 = p'.2)

/-- The complement of "a clique `K_m` with `m - 1` pendant leaves on each vertex". -/
def sharpGraph (m : ℕ) : SimpleGraph (Fin (m ^ 2)) :=
  (SimpleGraph.fromRel (fun u v : Fin (m ^ 2) => sharpRel (sqEquiv m u) (sqEquiv m v)))ᶜ

lemma sharp_adj {m : ℕ} {u v : Fin (m ^ 2)} :
    (sharpGraph m).Adj u v ↔ u ≠ v ∧
      ¬ (sharpRel (sqEquiv m u) (sqEquiv m v) ∨ sharpRel (sqEquiv m v) (sqEquiv m u)) := by
  rw [sharpGraph, SimpleGraph.compl_adj, SimpleGraph.fromRel_adj]
  tauto

lemma sharp_nonadj {m : ℕ} {u v : Fin (m ^ 2)} (huv : u ≠ v) (h : ¬ (sharpGraph m).Adj u v) :
    sharpRel (sqEquiv m u) (sqEquiv m v) ∨ sharpRel (sqEquiv m v) (sqEquiv m u) := by
  rw [sharp_adj] at h
  tauto

lemma sharp_nonadj_of {m : ℕ} {u v : Fin (m ^ 2)}
    (h : sharpRel (sqEquiv m u) (sqEquiv m v)) : ¬ (sharpGraph m).Adj u v := by
  rw [sharp_adj]
  tauto

lemma sharp_card_bound {m : ℕ} (hm : 2 ≤ m) {S : Finset (Fin (m ^ 2))}
    (hS : Maximal (fun T : Finset (Fin (m ^ 2)) =>
      (sharpGraph m).IsClique (T : Set (Fin (m ^ 2)))) S) :
    m ^ 2 + 2 ≤ S.card + 2 * m := by
  classical
  have hm0 : 0 < m := by omega
  have hcompl : S.card + Sᶜ.card = m ^ 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  have hleaf : ∀ v, v ∉ S → (sqEquiv m v).1.val ≠ 0 →
      ∃ w ∈ S, (sqEquiv m w).1.val = 0 ∧ (sqEquiv m w).2 = (sqEquiv m v).2 := by
    intro v hv hq
    obtain ⟨w, hwS, hnw⟩ := maxClique_not_mem _ hS hv
    have hwv : v ≠ w := fun h => hv (h ▸ hwS)
    rcases sharp_nonadj hwv hnw with h | h
    · exact absurd h.1 hq
    · exact ⟨w, hwS, h.1, h.2.resolve_left hq⟩
  have hcent : ∀ w ∈ S, ∀ c ∈ S, (sqEquiv m w).1.val = 0 → (sqEquiv m c).1.val = 0 →
      w = c := by
    intro w hw c hc hw0 hc0
    by_contra hne
    exact sharp_nonadj_of (show sharpRel (sqEquiv m w) (sqEquiv m c) from ⟨hw0, Or.inl hc0⟩)
      (clique_adj _ hS.1 hw hc hne)
  by_cases hc : ∃ c ∈ S, (sqEquiv m c).1.val = 0
  · obtain ⟨c₀, hc₀S, hc₀⟩ := hc
    have hsub : Sᶜ ⊆
        ((Finset.univ.erase (sqEquiv m c₀).2).image
          fun r => (sqEquiv m).symm (⟨0, hm0⟩, r)) ∪
        ((Finset.univ.erase (⟨0, hm0⟩ : Fin m)).image
          fun q => (sqEquiv m).symm (q, (sqEquiv m c₀).2)) := by
      intro v hv
      rw [Finset.mem_compl] at hv
      by_cases hq : (sqEquiv m v).1.val = 0
      · apply Finset.mem_union_left
        refine Finset.mem_image.2 ⟨(sqEquiv m v).2,
          Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro hr
          apply hv
          have : v = c₀ := (sqEquiv m).injective
            (Prod.ext (Fin.ext (by rw [hq, hc₀])) hr)
          exact this ▸ hc₀S
        · rw [Equiv.symm_apply_eq]
          exact Prod.ext (Fin.ext hq.symm) rfl
      · apply Finset.mem_union_right
        obtain ⟨w, hwS, hw0, hw2⟩ := hleaf v hv hq
        have hwc : w = c₀ := hcent w hwS c₀ hc₀S hw0 hc₀
        refine Finset.mem_image.2 ⟨(sqEquiv m v).1,
          Finset.mem_erase.2 ⟨fun h => hq (by rw [h]), Finset.mem_univ _⟩, ?_⟩
        rw [Equiv.symm_apply_eq]
        exact Prod.ext rfl (by rw [← hw2, hwc])
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((Finset.univ.erase (sqEquiv m c₀).2).image fun r => (sqEquiv m).symm (⟨0, hm0⟩, r))
      ((Finset.univ.erase (⟨0, hm0⟩ : Fin m)).image
          fun q => (sqEquiv m).symm (q, (sqEquiv m c₀).2))
    have h3 := Finset.card_image_le (s := Finset.univ.erase (sqEquiv m c₀).2)
      (f := fun r => (sqEquiv m).symm (⟨0, hm0⟩, r))
    have h4 := Finset.card_image_le (s := Finset.univ.erase (⟨0, hm0⟩ : Fin m))
      (f := fun q => (sqEquiv m).symm (q, (sqEquiv m c₀).2))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at h3 h4
    omega
  · push Not at hc
    have hsub : Sᶜ ⊆ Finset.univ.image fun r => (sqEquiv m).symm (⟨0, hm0⟩, r) := by
      intro v hv
      rw [Finset.mem_compl] at hv
      by_cases hq : (sqEquiv m v).1.val = 0
      · refine Finset.mem_image.2 ⟨(sqEquiv m v).2, Finset.mem_univ _, ?_⟩
        rw [Equiv.symm_apply_eq]
        exact Prod.ext (Fin.ext hq.symm) rfl
      · obtain ⟨w, hwS, hw0, -⟩ := hleaf v hv hq
        exact absurd hw0 (hc w hwS)
    have h1 := Finset.card_le_card hsub
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
      (f := fun r => (sqEquiv m).symm (⟨0, hm0⟩, r))
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega

lemma sharp_exists_nonadj {m : ℕ} (hm : 2 ≤ m) (v : Fin (m ^ 2)) :
    ∃ u, u ≠ v ∧ ¬ (sharpGraph m).Adj v u := by
  by_cases hq : (sqEquiv m v).1.val = 0
  · refine ⟨(sqEquiv m).symm (⟨1, by omega⟩, (sqEquiv m v).2), ?_, ?_⟩
    · intro h
      have := congrArg (fun x => (sqEquiv m x).1.val) h
      simp only [Equiv.apply_symm_apply] at this
      omega
    · apply sharp_nonadj_of
      rw [Equiv.apply_symm_apply]
      exact ⟨hq, Or.inr rfl⟩
  · refine ⟨(sqEquiv m).symm (⟨0, by omega⟩, (sqEquiv m v).2), ?_, ?_⟩
    · intro h
      have := congrArg (fun x => (sqEquiv m x).1.val) h
      simp only [Equiv.apply_symm_apply] at this
      omega
    · intro hadj
      refine sharp_nonadj_of ?_ hadj.symm
      rw [Equiv.apply_symm_apply]
      exact ⟨rfl, Or.inr rfl⟩

theorem erdos_611.variants.bollobas_erdos_sharp :
    ∀ m : ℕ, 2 ≤ m → ∃ G : SimpleGraph (Fin (m ^ 2)),
      AllMaximalCliquesAtLeast G ((m : ℝ) ^ 2 + 2 - 2 * (m : ℝ)) ∧
        2 ≤ G.cliqueTransversalNumber := by
  intro m hm
  refine ⟨sharpGraph m, ?_, ?_⟩
  · rintro s ⟨S, hS, rfl⟩
    have h := sharp_card_bound hm hS
    have : ((m : ℝ)) ^ 2 + 2 ≤ (S.card : ℝ) + 2 * m := by exact_mod_cast h
    linarith
  · have big : ∀ S, Maximal (fun T : Finset (Fin (m ^ 2)) =>
        (sharpGraph m).IsClique (T : Set (Fin (m ^ 2)))) S → 2 ≤ S.card := by
      intro S hS
      have h := sharp_card_bound hm hS
      have : 2 * m ≤ m ^ 2 := by nlinarith
      omega
    obtain ⟨S₀, -, hS₀⟩ := exists_maxClique_superset (sharpGraph m) (A := ∅) (by simp)
    apply two_le_tau _ S₀ ⟨hS₀, big S₀ hS₀⟩
    intro v
    obtain ⟨u, huv, hnadj⟩ := sharp_exists_nonadj hm v
    obtain ⟨S, huS, hS⟩ := exists_maxClique_superset (sharpGraph m) (A := {u}) (by simp)
    exact ⟨S, ⟨hS, big S hS⟩, fun hvS =>
      hnadj (clique_adj _ hS.1 hvS (huS (Finset.mem_singleton_self u)) huv.symm)⟩

end Erdos611
