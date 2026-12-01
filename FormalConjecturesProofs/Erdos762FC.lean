module

public import FormalConjecturesProofs.Erdos761FC
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Erdős Problem 762 — Bounded Clique Number Variant

If $n > 2$, there exists $f(n) \in \mathbb{N}$ such that every finite $K_n$-free graph $G$
satisfies $\chi(G) \le \zeta(G) + f(n)$, where $\zeta(G)$ is the cochromatic number of $G$
(Erdős, Gimbel, and Straight, 1990).
-/

@[expose] public section


namespace Erdos762

private def ramseyBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | a + 1, b + 1 => ramseyBound a (b + 1) + ramseyBound (a + 1) b

private lemma ramseyBound_pos : ∀ a b : ℕ, 1 ≤ ramseyBound a b
  | 0, _ => by simp [ramseyBound]
  | _ + 1, 0 => by simp [ramseyBound]
  | a + 1, b + 1 => by
    have ha := ramseyBound_pos a (b + 1)
    have hb := ramseyBound_pos (a + 1) b
    simp only [ramseyBound]
    omega

private lemma ramsey {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (a b : ℕ) (S : Finset V), ramseyBound a b ≤ S.card →
      (∃ K ⊆ S, G.IsNClique a K) ∨
      (∃ I ⊆ S, I.card = b ∧ (I : Set V).Pairwise (fun u v => ¬ G.Adj u v))
  | 0, _, S, _ =>
    Or.inl ⟨∅, Finset.empty_subset S, by simp [SimpleGraph.isNClique_iff]⟩
  | _ + 1, 0, S, _ =>
    Or.inr ⟨∅, Finset.empty_subset S, by simp⟩
  | a + 1, b + 1, S, hS => by
    classical
    simp only [ramseyBound] at hS
    have ha := ramseyBound_pos a (b + 1)
    have hb := ramseyBound_pos (a + 1) b
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let S' : Finset V := S.erase v
    let N : Finset V := S'.filter (fun w => G.Adj v w)
    let M : Finset V := S'.filter (fun w => ¬ G.Adj v w)
    have hS' : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
    have hNM : N.card + M.card = S'.card :=
      Finset.card_filter_add_card_filter_not (s := S') (fun w => G.Adj v w)
    have hbranch : ramseyBound a (b + 1) ≤ N.card ∨ ramseyBound (a + 1) b ≤ M.card := by omega
    rcases hbranch with hN | hM
    · rcases ramsey G a (b + 1) N hN with ⟨K, hKN, hKc⟩ | ⟨I, hIN, hIcard, hIind⟩
      · left
        have hvN : v ∉ N := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hvK : v ∉ K := fun h => hvN (hKN h)
        refine ⟨insert v K, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxK
          · exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hKN hxK)).1
        · rw [SimpleGraph.isNClique_iff]
          refine ⟨?_, ?_⟩
          · rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem (by simpa using hvK)]
            exact ⟨hKc.isClique, fun w hw => (Finset.mem_filter.mp (hKN (Finset.mem_coe.mp hw))).2⟩
          · rw [Finset.card_insert_of_notMem hvK, hKc.card_eq]
      · right
        refine ⟨I, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hIN hx)).1,
          hIcard, hIind⟩
    · rcases ramsey G (a + 1) b M hM with ⟨K, hKM, hKc⟩ | ⟨I, hIM, hIcard, hIind⟩
      · left
        exact ⟨K, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hKM hx)).1, hKc⟩
      · right
        have hvM : v ∉ M := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hvI : v ∉ I := fun h => hvM (hIM h)
        refine ⟨insert v I, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxI
          · exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hIM hxI)).1
        · rw [Finset.card_insert_of_notMem hvI, hIcard]
        · rw [Finset.coe_insert]
          refine Set.pairwise_insert.mpr ⟨hIind, fun w hw _ => ?_⟩
          have hvw : ¬ G.Adj v w := (Finset.mem_filter.mp (hIM (Finset.mem_coe.mp hw))).2
          exact ⟨hvw, fun h => hvw h.symm⟩
termination_by a b _ _ => a + b

private lemma color_finset_of_cliqueFree {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (hn : 2 < n) (hcf : G.CliqueFree n) :
    ∀ (k : ℕ) (U : Finset V), U.card = k →
      ∃ c : V → ℕ, (∀ v ∈ U, c v < U.card / (n - 1) + ramseyBound n (n - 1)) ∧
        (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → c u ≠ c v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hUk
    set f := ramseyBound n (n - 1)
    by_cases hlt : U.card < f
    · let e : U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
      refine ⟨fun v => if hv : v ∈ U then (e ⟨v, hv⟩).val else 0, ?_, ?_⟩
      · intro v hv
        simp only [hv, ↓reduceDIte]
        exact lt_of_lt_of_le (lt_trans (e ⟨v, hv⟩).isLt hlt) (Nat.le_add_left _ _)
      · intro u hu v hv hadj
        simp only [hu, hv, ↓reduceDIte]
        intro heq
        have hsub : (⟨u, hu⟩ : U) = ⟨v, hv⟩ := e.injective (Fin.ext heq)
        exact G.ne_of_adj hadj (congrArg Subtype.val hsub)
    · have hfU : ramseyBound n (n - 1) ≤ U.card := Nat.le_of_not_lt hlt
      rcases ramsey G n (n - 1) U hfU with ⟨K, _, hK⟩ | ⟨I, hIU, hIcard, hIind⟩
      · exact (hcf K hK).elim
      · let U' : Finset V := U \ I
        have hI_le : n - 1 ≤ U.card := hIcard ▸ Finset.card_le_card hIU
        have hU'card : U'.card = U.card - (n - 1) := by
          rw [Finset.card_sdiff_of_subset hIU, hIcard]
        have hU'lt : U'.card < k := by omega
        obtain ⟨c', hc'_lt, hc'_adj⟩ := ih U'.card hU'lt U' rfl
        have hdiv : U'.card / (n - 1) + 1 = U.card / (n - 1) := by
          have hd : 0 < n - 1 := by omega
          have hadd : U'.card + (n - 1) = U.card := by omega
          rw [← hadd, Nat.add_div_right _ hd]
        refine ⟨fun v => if v ∈ I then U'.card / (n - 1) + f else c' v, ?_, ?_⟩
        · intro v hv
          by_cases hvI : v ∈ I
          · simp only [hvI, ↓reduceIte]
            omega
          · simp only [hvI, ↓reduceIte]
            have hvU' : v ∈ U' := Finset.mem_sdiff.mpr ⟨hv, hvI⟩
            have := hc'_lt v hvU'
            omega
        · intro u hu v hv hadj
          by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
          · exfalso
            exact hIind (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hvI) (G.ne_of_adj hadj) hadj
          · simp only [huI, hvI, ↓reduceIte]
            have hvU' : v ∈ U' := Finset.mem_sdiff.mpr ⟨hv, hvI⟩
            have := hc'_lt v hvU'
            omega
          · simp only [huI, hvI, ↓reduceIte]
            have huU' : u ∈ U' := Finset.mem_sdiff.mpr ⟨hu, huI⟩
            have := hc'_lt u huU'
            omega
          · simp only [huI, hvI, ↓reduceIte]
            exact hc'_adj u (Finset.mem_sdiff.mpr ⟨hu, huI⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩) hadj

private lemma colorable_of_cocolorable {V : Type*} [Fintype V] (G : SimpleGraph V)
    {n k : ℕ} (hn : 2 < n) (hcf : G.CliqueFree n) (hcoc : G.Cocolorable k) :
    G.Colorable (k + ramseyBound n (n - 1)) := by
  classical
  set f := ramseyBound n (n - 1)
  obtain ⟨col, hcol⟩ := hcoc
  let A : Finset (Fin k) := Finset.univ.filter (fun i => G.induce {v | col v = i} = ⊥)
  let B : Finset (Fin k) := Finset.univ.filter (fun i => ¬ G.induce {v | col v = i} = ⊥)
  have hAB : A.card + B.card = k := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun i => G.induce {v | col v = i} = ⊥)
    simpa [A, B] using h1
  have hB_card : ∀ i ∈ B, (Finset.univ.filter (fun v : V => col v = i)).card ≤ n - 1 := by
    intro i hi
    have hne : G.induce {v | col v = i} ≠ ⊥ := (Finset.mem_filter.mp hi).2
    have htop : G.induce {v | col v = i} = ⊤ := (hcol i).resolve_left hne
    have hclq : G.IsClique {v | col v = i} := SimpleGraph.induce_eq_top.mp htop
    by_contra hlt
    have hge : n ≤ (Finset.univ.filter (fun v : V => col v = i)).card := by omega
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hge
    have hKn : G.IsNClique n K := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨hclq.subset ?_, hKcard⟩
      intro x hx
      exact (Finset.mem_filter.mp (hKsub (Finset.mem_coe.mp hx))).2
    exact hcf K hKn
  let U : Finset V := Finset.univ.filter (fun v => col v ∈ B)
  have hU_eq : U = B.biUnion (fun i => Finset.univ.filter (fun v : V => col v = i)) := by
    ext v
    simp [U]
  have hU_card : U.card ≤ B.card * (n - 1) := by
    calc U.card
        = (B.biUnion (fun i => Finset.univ.filter (fun v : V => col v = i))).card := by
          rw [hU_eq]
      _ ≤ ∑ i ∈ B, (Finset.univ.filter (fun v : V => col v = i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ B, (n - 1) := Finset.sum_le_sum hB_card
      _ = B.card * (n - 1) := by simp
  obtain ⟨cU, hcU_lt, hcU_adj⟩ := color_finset_of_cliqueFree G hn hcf U.card U rfl
  have hU_div : U.card / (n - 1) ≤ B.card := by
    calc U.card / (n - 1)
        ≤ (B.card * (n - 1)) / (n - 1) := Nat.div_le_div_right hU_card
      _ = B.card := Nat.mul_div_cancel B.card (by omega)
  let eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let c : V → ℕ := fun v =>
    if hv : col v ∈ A then B.card + f + (eA ⟨col v, hv⟩).val else cU v
  have hnotA_memU : ∀ v : V, col v ∉ A → v ∈ U := by
    intro v hv
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [U, B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv
  have hc_lt : ∀ v : V, c v < k + f := by
    intro v
    by_cases hv : col v ∈ A
    · simp only [c, hv, ↓reduceDIte]
      have := (eA ⟨col v, hv⟩).isLt
      omega
    · simp only [c, hv, ↓reduceDIte]
      have := hcU_lt v (hnotA_memU v hv)
      omega
  have hc_adj : ∀ {u v : V}, G.Adj u v → c u ≠ c v := by
    intro u v hadj
    by_cases hu : col u ∈ A <;> by_cases hv : col v ∈ A
    · simp only [c, hu, hv, ↓reduceDIte]
      intro heq
      have hsub : (⟨col u, hu⟩ : A) = ⟨col v, hv⟩ :=
        eA.injective (Fin.ext (by omega))
      have hcol_eq : col u = col v := congrArg Subtype.val hsub
      have hbot : G.induce {w | col w = col u} = ⊥ := (Finset.mem_filter.mp hu).2
      have hbad : (G.induce {w | col w = col u}).Adj ⟨u, rfl⟩ ⟨v, hcol_eq.symm⟩ := hadj
      rw [hbot] at hbad
      exact hbad
    · simp only [c, hu, hv, ↓reduceDIte]
      have := hcU_lt v (hnotA_memU v hv)
      omega
    · simp only [c, hu, hv, ↓reduceDIte]
      have := hcU_lt u (hnotA_memU u hu)
      omega
    · simp only [c, hu, hv, ↓reduceDIte]
      exact hcU_adj u (hnotA_memU u hu) v (hnotA_memU v hv) hadj
  exact ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hc_lt v⟩)
    (fun hadj heq => hc_adj hadj (congrArg Fin.val heq))⟩

theorem erdos_762.variants.bounded_clique_number (n : ℕ) (hn : 2 < n) :
    ∃ f : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree n → G.chromaticNumber ≤ G.cochromaticNumber + f := by
  refine ⟨ramseyBound n (n - 1), fun V _ G hcf => ?_⟩
  by_cases hS : (Set.ofPred G.Cocolorable).Nonempty
  · let k₀ := sInf (Set.ofPred G.Cocolorable)
    have hk₀ : G.Cocolorable k₀ := Nat.sInf_mem hS
    have hle : (k₀ : ℕ∞) ≤ G.cochromaticNumber := by
      unfold SimpleGraph.cochromaticNumber
      refine le_iInf₂ fun k hk => ?_
      exact Nat.cast_le.mpr (Nat.sInf_le hk)
    have hcol : G.Colorable (k₀ + ramseyBound n (n - 1)) :=
      colorable_of_cocolorable G hn hcf hk₀
    calc G.chromaticNumber
        ≤ ((k₀ + ramseyBound n (n - 1) : ℕ) : ℕ∞) := hcol.chromaticNumber_le
      _ = (k₀ : ℕ∞) + (ramseyBound n (n - 1) : ℕ∞) := Nat.cast_add _ _
      _ ≤ G.cochromaticNumber + (ramseyBound n (n - 1) : ℕ∞) := add_le_add hle le_rfl
  · have hemp : Set.ofPred G.Cocolorable = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    simp [SimpleGraph.cochromaticNumber, hemp]

end Erdos762
