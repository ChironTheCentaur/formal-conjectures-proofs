module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import FormalConjecturesProofs.SimpleGraphDefs

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def distMaxSet (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let members := Finset.univ.filter (fun v : α => v ∈ S)
  (members ×ˢ members).sup (fun p => G.dist p.1 p.2)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture18

open SimpleGraph

section PureHelpers

private lemma ceil_sqrt_le_of_le_sq {d k : ℕ} (h : d ≤ k * k) :
    ((⌈Real.sqrt (d : ℝ)⌉ : ℤ) : ℝ) ≤ (k : ℝ) := by
  have hk : (⌈Real.sqrt (d : ℝ)⌉ : ℤ) ≤ (k : ℤ) := by
    rw [Int.ceil_le, Int.cast_natCast]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg k, by
      have h' : (d : ℝ) ≤ ((k * k : ℕ) : ℝ) := Nat.cast_le.mpr h
      simpa [sq, Nat.cast_mul] using h'⟩
  exact_mod_cast hk

private lemma dist_getVert_le {α : Type*} {G : SimpleGraph α} (h : G.Connected) {u v : α}
    (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      have h1 : G.dist (p.getVert i) (p.getVert j) ≤ j - i := ih hij' (Nat.le_of_succ_le hj)
      have h2 : G.dist (p.getVert j) (p.getVert (j + 1)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (Nat.lt_of_succ_le hj))
      have htri := h.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := p.getVert (j + 1))
      omega

private lemma dist_getVert_eq {α : Type*} {G : SimpleGraph α} (h : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have h0d : G.dist (p.getVert 0) (p.getVert p.length) = p.length := by
    rw [p.getVert_zero, p.getVert_length, hp]
  have hle := dist_getVert_le h p hij hj
  have h0i := dist_getVert_le h p (Nat.zero_le i) (hij.trans hj)
  have hjd := dist_getVert_le h p hj le_rfl
  have htri1 := h.dist_triangle (u := p.getVert 0) (v := p.getVert i) (w := p.getVert p.length)
  have htri2 := h.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := p.getVert p.length)
  omega

private lemma getVert_ne_and_not_adj {α : Type*} {G : SimpleGraph α} (h : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ p.length) :
    p.getVert i ≠ p.getVert j ∧ ¬ G.Adj (p.getVert i) (p.getVert j) := by
  have hdist : G.dist (p.getVert i) (p.getVert j) = j - i :=
    dist_getVert_eq h p hp (by omega) hj
  refine ⟨fun heq => ?_, fun hadj => ?_⟩
  · rw [heq, SimpleGraph.dist_self] at hdist
    omega
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hdist
    omega

private lemma exists_indep_disjoint_path_step {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (h : G.Connected) {I : Finset α} (hI : G.IsIndepSet (I : Set α)) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) :
    ∃ J : Finset α, Disjoint I J ∧ G.IsIndepSet (J : Set α) ∧ J.card = (p.length + 2) / 3 := by
  let m := (p.length + 2) / 3
  let idx : Fin m → ℕ := fun j =>
    if p.getVert (3 * j.1) ∈ I then 3 * j.1 + 1 else 3 * j.1
  let x : Fin m → α := fun j => p.getVert (idx j)
  have hidx_le : ∀ j : Fin m, idx j ≤ p.length := by
    intro j
    have hj : 3 * j.1 + 1 ≤ p.length := by have := j.2; omega
    dsimp [idx]
    split_ifs <;> omega
  have hx_not_mem : ∀ j : Fin m, x j ∉ I := by
    intro j
    have hj : 3 * j.1 < p.length := by have := j.2; omega
    dsimp [x, idx]
    split_ifs with hmem
    · intro hmem1
      have hadj : G.Adj (p.getVert (3 * j.1)) (p.getVert (3 * j.1 + 1)) := p.adj_getVert_succ hj
      exact hI hmem hmem1 (G.ne_of_adj hadj) hadj
    · exact hmem
  have hgap : ∀ j₁ j₂ : Fin m, j₁ < j₂ → x j₁ ≠ x j₂ ∧ ¬ G.Adj (x j₁) (x j₂) := by
    intro j₁ j₂ hlt
    have hstep : idx j₁ + 2 ≤ idx j₂ := by
      have : j₁.1 < j₂.1 := hlt
      dsimp [idx]
      split_ifs <;> omega
    exact getVert_ne_and_not_adj h p hp hstep (hidx_le j₂)
  have hx_inj : Function.Injective x := by
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hgap j₁ j₂ hlt).1 heq
    · exact (hgap j₂ j₁ hgt).1 heq.symm
  refine ⟨Finset.univ.image x, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_right]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hx_not_mem j
  · intro y₁ hy₁ y₂ hy₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨j₂, _, rfl⟩
    have hjne : j₁ ≠ j₂ := fun h' => hne (congrArg x h')
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · exact (hgap j₁ j₂ hlt).2
    · exact fun hadj => (hgap j₂ j₁ hgt).2 hadj.symm
  · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]

end PureHelpers

section FiniteHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma card_add_le_largestInducedBipartiteSubgraphSize
    (G : SimpleGraph α) {I J : Finset α}
    (hdisj : Disjoint I J) (hI : G.IsIndepSet (I : Set α)) (hJ : G.IsIndepSet (J : Set α)) :
    I.card + J.card ≤ largestInducedBipartiteSubgraphSize G := by
  have hbip : (G.induce ((I ∪ J : Finset α) : Set α)).IsBipartite := by
    refine IsBipartiteWith.isBipartite (s := {v | v.1 ∈ I}) (t := {v | v.1 ∈ J}) ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hvI hvJ
      exact Finset.disjoint_left.mp hdisj hvI hvJ
    · intro v w hvw
      have hv : v.1 ∈ I ∨ v.1 ∈ J := by simpa using v.2
      have hw : w.1 ∈ I ∨ w.1 ∈ J := by simpa using w.2
      have hne : v.1 ≠ w.1 := G.ne_of_adj hvw
      rcases hv with hvI | hvJ <;> rcases hw with hwI | hwJ
      · exact absurd hvw (hI hvI hwI hne)
      · exact Or.inl ⟨hvI, hwJ⟩
      · exact Or.inr ⟨hvJ, hwI⟩
      · exact absurd hvw (hJ hvJ hwJ hne)
  have hbdd : BddAbove { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n } :=
    ⟨Fintype.card α, by rintro n ⟨s, _, rfl⟩; exact Finset.card_le_univ s⟩
  calc
    I.card + J.card = (I ∪ J).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ largestInducedBipartiteSubgraphSize G := le_csSup hbdd ⟨I ∪ J, hbip, rfl⟩

private lemma exists_nonadj_neighbors_of_maxDegree (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {u : α} (v : α) (huM : G.degree u = G.maxDegree) (hd : 2 ≤ G.dist u v) :
    ∃ x₁ ∈ G.neighborFinset u, ∃ x₂ ∈ G.neighborFinset u, x₁ ≠ x₂ ∧ ¬ G.Adj x₁ x₂ := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hlen : 2 ≤ p.length := hp.symm ▸ hd
  have h01 : G.Adj u (p.getVert 1) := by
    simpa [p.getVert_zero] using p.adj_getVert_succ (by omega : 0 < p.length)
  have h12 : G.Adj (p.getVert 1) (p.getVert 2) :=
    p.adj_getVert_succ (by omega : 1 < p.length)
  have h02 : u ≠ p.getVert 2 ∧ ¬ G.Adj u (p.getVert 2) := by
    simpa [p.getVert_zero] using getVert_ne_and_not_adj h p hp (i := 0) (j := 2) (by omega) hlen
  by_contra hclq
  push Not at hclq
  let N := G.neighborFinset u
  have hw1N : p.getVert 1 ∈ N := (G.mem_neighborFinset u (p.getVert 1)).mpr h01
  have huN : u ∉ N := by simp [N]
  have hw2N : p.getVert 2 ∉ N := by simp [N, h02.2]
  let S := insert u (insert (p.getVert 2) (N.erase (p.getVert 1)))
  have hSsub : S ⊆ G.neighborFinset (p.getVert 1) := by
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_erase] at hy
    rw [SimpleGraph.mem_neighborFinset]
    rcases hy with rfl | rfl | ⟨hne, hyN⟩
    · exact h01.symm
    · exact h12
    · exact hclq (p.getVert 1) hw1N y hyN hne.symm
  have hScard : S.card = N.card + 1 := by
    have h1 : u ∉ insert (p.getVert 2) (N.erase (p.getVert 1)) := by
      simp [h02.1, huN]
    have h2 : p.getVert 2 ∉ N.erase (p.getVert 1) := by
      simp [hw2N]
    have h3 : 1 ≤ N.card := Finset.one_le_card.mpr ⟨p.getVert 1, hw1N⟩
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_erase_of_mem hw1N]
    omega
  have hdeg : G.maxDegree + 1 ≤ G.degree (p.getVert 1) := by
    calc
      G.maxDegree + 1 = G.degree u + 1 := by rw [huM]
      _ = N.card + 1 := by rw [G.card_neighborFinset_eq_degree u]
      _ = S.card := hScard.symm
      _ ≤ (G.neighborFinset (p.getVert 1)).card := Finset.card_le_card hSsub
      _ = G.degree (p.getVert 1) := G.card_neighborFinset_eq_degree (p.getVert 1)
  have hle : G.degree (p.getVert 1) ≤ G.maxDegree := G.degree_le_maxDegree (p.getVert 1)
  omega

private lemma exists_indep_two_of_mem_indep (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {I : Finset α} (hI : G.IsIndepSet (I : Set α)) {u : α} (v : α)
    (huM : G.degree u = G.maxDegree) (huI : u ∈ I) (hd : 2 ≤ G.dist u v) :
    ∃ J : Finset α, Disjoint I J ∧ G.IsIndepSet (J : Set α) ∧ J.card = 2 := by
  obtain ⟨x₁, hx₁N, x₂, hx₂N, hne, hnadj⟩ := exists_nonadj_neighbors_of_maxDegree G h v huM hd
  have hx₁adj : G.Adj u x₁ := (G.mem_neighborFinset u x₁).mp hx₁N
  have hx₂adj : G.Adj u x₂ := (G.mem_neighborFinset u x₂).mp hx₂N
  have hx₁I : x₁ ∉ I := fun hx₁ => hI huI hx₁ (G.ne_of_adj hx₁adj) hx₁adj
  have hx₂I : x₂ ∉ I := fun hx₂ => hI huI hx₂ (G.ne_of_adj hx₂adj) hx₂adj
  refine ⟨{x₁, x₂}, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_right]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  · intro y₁ hy₁ y₂ hy₂ hyne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy₁ hy₂
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
    · exact absurd rfl hyne
    · exact hnadj
    · exact fun hadj => hnadj hadj.symm
    · exact absurd rfl hyne
  · simp [hne]

private lemma exists_indep_three_of_mem_indep (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {I : Finset α} (hI : G.IsIndepSet (I : Set α)) {u : α} (v : α)
    (huM : G.degree u = G.maxDegree) (huI : u ∈ I) (hd : 5 ≤ G.dist u v) :
    ∃ J : Finset α, Disjoint I J ∧ G.IsIndepSet (J : Set α) ∧ J.card = 3 := by
  obtain ⟨x₁, hx₁N, x₂, hx₂N, hx12ne, hx12nadj⟩ :=
    exists_nonadj_neighbors_of_maxDegree G h v huM (by omega)
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hlen : 5 ≤ p.length := hp.symm ▸ hd
  have h45 : G.Adj (p.getVert 4) (p.getVert 5) := p.adj_getVert_succ (by omega : 4 < p.length)
  have hz_ex : ∃ z, z ∉ I ∧ 4 ≤ G.dist u z := by
    by_cases h4 : p.getVert 4 ∈ I
    · refine ⟨p.getVert 5, ?_, ?_⟩
      · intro h5; exact hI h4 h5 (G.ne_of_adj h45) h45
      · have h05 := dist_getVert_eq h p hp (i := 0) (j := 5) (by omega) (by omega)
        rw [p.getVert_zero] at h05
        omega
    · refine ⟨p.getVert 4, h4, ?_⟩
      have h04 := dist_getVert_eq h p hp (i := 0) (j := 4) (by omega) (by omega)
      rw [p.getVert_zero] at h04
      omega
  obtain ⟨z, hzI, hdz⟩ := hz_ex
  have hnbr_prop : ∀ x ∈ G.neighborFinset u, x ∉ I ∧ x ≠ z ∧ ¬ G.Adj x z := by
    intro x hxN
    have hadj : G.Adj u x := (G.mem_neighborFinset u x).mp hxN
    have hxI : x ∉ I := fun hx => hI huI hx (G.ne_of_adj hadj) hadj
    have hdux : G.dist u x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have htri := h.dist_triangle (u := u) (v := x) (w := z)
    refine ⟨hxI, fun heq => ?_, fun hxz => ?_⟩
    · rw [heq] at hdux
      omega
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxz] at htri
      omega
  obtain ⟨hx₁I, hx₁zne, hx₁znadj⟩ := hnbr_prop x₁ hx₁N
  obtain ⟨hx₂I, hx₂zne, hx₂znadj⟩ := hnbr_prop x₂ hx₂N
  refine ⟨{x₁, x₂, z}, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_right]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · intro y₁ hy₁ y₂ hy₂ hyne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy₁ hy₂
    rcases hy₁ with rfl | rfl | rfl <;> rcases hy₂ with rfl | rfl | rfl
    · exact absurd rfl hyne
    · exact hx12nadj
    · exact hx₁znadj
    · exact fun hadj => hx12nadj hadj.symm
    · exact absurd rfl hyne
    · exact hx₂znadj
    · exact fun hadj => hx₁znadj hadj.symm
    · exact fun hadj => hx₂znadj hadj.symm
    · exact absurd rfl hyne
  · simp [hx12ne, hx₁zne, hx₂zne]

end FiniteHelpers

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture18 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let M : Set α := {v | G.degree v = G.maxDegree}
    (G.indepNum : ℝ) + ⌈Real.sqrt (distMaxSet G M : ℝ)⌉ ≤ b G := by
  intro M
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hIind : G.IsIndepSet (I : Set α) := hI.isIndepSet
  have hIcard : I.card = G.indepNum := hI.card_eq
  set d := distMaxSet G M
  suffices hgoal : ∃ J : Finset α, Disjoint I J ∧ G.IsIndepSet (J : Set α) ∧ d ≤ J.card * J.card by
    obtain ⟨J, hdisj, hJind, hdJ⟩ := hgoal
    have hbip : I.card + J.card ≤ largestInducedBipartiteSubgraphSize G :=
      card_add_le_largestInducedBipartiteSubgraphSize G hdisj hIind hJind
    have hceil : ((⌈Real.sqrt (d : ℝ)⌉ : ℤ) : ℝ) ≤ (J.card : ℝ) := ceil_sqrt_le_of_le_sq hdJ
    have hcast : (I.card : ℝ) + (J.card : ℝ) ≤ b G := by
      unfold b
      exact_mod_cast hbip
    rw [← hIcard]
    linarith
  by_cases hd0 : d = 0
  · refine ⟨∅, Finset.disjoint_empty_right I, by simp, by omega⟩
  have hpair : ∃ u v : α, G.degree u = G.maxDegree ∧ G.degree v = G.maxDegree ∧ G.dist u v = d := by
    open scoped Classical in
    let members := Finset.univ.filter (fun v : α => v ∈ M)
    have hdsup : (members ×ˢ members).sup (fun p => G.dist p.1 p.2) = d := by
      dsimp only [d, distMaxSet]
      congr 1
      ext ⟨a, b⟩
      simp [members]
    obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
    have hmem0 : v₀ ∈ members := by simpa [members, M] using hv₀.symm
    have hne : (members ×ˢ members).Nonempty := ⟨(v₀, v₀), Finset.mem_product.mpr ⟨hmem0, hmem0⟩⟩
    obtain ⟨⟨u, v⟩, huv, hsup⟩ := Finset.exists_mem_eq_sup (members ×ˢ members) hne
      (fun p => G.dist p.1 p.2)
    have huM : u ∈ M := by
      have : u ∈ members := (Finset.mem_product.mp huv).1
      simpa [members] using this
    have hvM : v ∈ M := by
      have : v ∈ members := (Finset.mem_product.mp huv).2
      simpa [members] using this
    exact ⟨u, v, huM, hvM, hsup.symm.trans hdsup⟩
  obtain ⟨u, v, huM, hvM, hdist⟩ := hpair
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hplen : p.length = d := hp.trans hdist
  by_cases h23 : d = 2 ∨ d = 3
  · by_cases huI : u ∈ I
    · obtain ⟨J, hdisj, hJind, hJcard⟩ :=
        exists_indep_two_of_mem_indep G h hIind v huM huI (by omega)
      exact ⟨J, hdisj, hJind, by rw [hJcard]; omega⟩
    · by_cases hvI : v ∈ I
      · obtain ⟨J, hdisj, hJind, hJcard⟩ :=
          exists_indep_two_of_mem_indep G h hIind u hvM hvI (by rw [SimpleGraph.dist_comm]; omega)
        exact ⟨J, hdisj, hJind, by rw [hJcard]; omega⟩
      · have huv : u ≠ v ∧ ¬ G.Adj u v := by
          simpa [p.getVert_zero, p.getVert_length] using
            getVert_ne_and_not_adj h p hp (i := 0) (j := p.length) (by omega) le_rfl
        refine ⟨{u, v}, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_right]
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        · intro y₁ hy₁ y₂ hy₂ hyne
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hy₁ hy₂
          rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
          · exact absurd rfl hyne
          · exact huv.2
          · exact fun hadj => huv.2 hadj.symm
          · exact absurd rfl hyne
        · have hcard : ({u, v} : Finset α).card = 2 := by simp [huv.1]
          rw [hcard]
          omega
  by_cases h56 : d = 5 ∨ d = 6
  · by_cases huI : u ∈ I
    · obtain ⟨J, hdisj, hJind, hJcard⟩ :=
        exists_indep_three_of_mem_indep G h hIind v huM huI (by omega)
      exact ⟨J, hdisj, hJind, by rw [hJcard]; omega⟩
    · by_cases hvI : v ∈ I
      · obtain ⟨J, hdisj, hJind, hJcard⟩ :=
          exists_indep_three_of_mem_indep G h hIind u hvM hvI (by rw [SimpleGraph.dist_comm]; omega)
        exact ⟨J, hdisj, hJind, by rw [hJcard]; omega⟩
      · have h23adj : G.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega : 2 < p.length)
        have hk_ex : ∃ k : ℕ, (k = 2 ∨ k = 3) ∧ p.getVert k ∉ I := by
          by_cases h2 : p.getVert 2 ∈ I
          · refine ⟨3, Or.inr rfl, ?_⟩
            intro h3
            exact hIind h2 h3 (G.ne_of_adj h23adj) h23adj
          · exact ⟨2, Or.inl rfl, h2⟩
        obtain ⟨k, hk, hkI⟩ := hk_ex
        have h0k : u ≠ p.getVert k ∧ ¬ G.Adj u (p.getVert k) := by
          simpa [p.getVert_zero] using
            getVert_ne_and_not_adj h p hp (i := 0) (j := k) (by omega) (by omega)
        have hkd : p.getVert k ≠ v ∧ ¬ G.Adj (p.getVert k) v := by
          simpa [p.getVert_length] using
            getVert_ne_and_not_adj h p hp (i := k) (j := p.length) (by omega) le_rfl
        have h0d : u ≠ v ∧ ¬ G.Adj u v := by
          simpa [p.getVert_zero, p.getVert_length] using
            getVert_ne_and_not_adj h p hp (i := 0) (j := p.length) (by omega) le_rfl
        refine ⟨{u, p.getVert k, v}, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_right]
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        · intro y₁ hy₁ y₂ hy₂ hyne
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hy₁ hy₂
          rcases hy₁ with rfl | rfl | rfl <;> rcases hy₂ with rfl | rfl | rfl
          · exact absurd rfl hyne
          · exact h0k.2
          · exact h0d.2
          · exact fun hadj => h0k.2 hadj.symm
          · exact absurd rfl hyne
          · exact hkd.2
          · exact fun hadj => h0d.2 hadj.symm
          · exact fun hadj => hkd.2 hadj.symm
          · exact absurd rfl hyne
        · have hcard : ({u, p.getVert k, v} : Finset α).card = 3 := by simp [h0k.1, h0d.1, hkd.1]
          rw [hcard]
          omega
  obtain ⟨J, hdisj, hJind, hJcard⟩ := exists_indep_disjoint_path_step h hIind p hp
  refine ⟨J, hdisj, hJind, ?_⟩
  rw [hJcard, hplen]
  have hcases : d = 1 ∨ d = 4 ∨ 7 ≤ d := by omega
  rcases hcases with hd1 | hd4 | h7
  · rw [hd1]
  · rw [hd4]
  · set m := (d + 2) / 3
    have hm3 : 3 ≤ m := by omega
    have hdm : d ≤ 3 * m := by omega
    nlinarith

end WrittenOnTheWallII.GraphConjecture18
