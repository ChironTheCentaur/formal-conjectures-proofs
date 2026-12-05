module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 23 — the `n = 5` case (25 vertices)

Statements from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/23.lean`; the definition `blowupC5` and the signatures of
`erdos_23.variants.n5` and `erdos_23.variants.n5_tight` are copied verbatim (attributes dropped).

* `erdos_23.variants.n5_tight` is proved: the balanced blow-up `C₅[5]`, moved onto `Fin 25`, is
  triangle-free, and every bipartite subgraph misses at least `25` of its edges. The count is the
  argument of `blowupC5_tight` by Yuguang Tong (`YuguangTong/formal-conjectures-proofs` @
  `c6e4b131`, `FormalConjecturesProofs/Erdos23/SmallCases.lean`, Apache-2.0), adapted here.
* `erdos_23.variants.n5` is proved for sparse graphs (`e(G) ≤ 50`: a random 2-colouring leaves at
  most half the edges monochromatic) and for dense graphs (`e(G) ≥ 125`: the neighbourhood cut of
  Erdős–Faudree–Pach–Spencer, `D(G) ≤ e − 4e²/n²`). The middle range `51 ≤ e(G) ≤ 124` is the
  named open input `Erdos23.MidRange25`; `erdos_23.variants.n5_of_midRange25` gives the upstream
  statement from it. Upstream attributes the full `n = 5` case to the flag-algebra range of
  Balogh–Clemen–Lidický together with McKay's computer catalogue; neither is formalised here.

*References:*
* [erdosproblems.com/23](https://www.erdosproblems.com/23)
* Erdős, Faudree, Pach, Spencer, *How to make a graph bipartite*, JCTB 45 (1988).
* Balogh, Clemen, Lidický, *Max cuts in triangle-free graphs*, arXiv:2103.14179.
-/

set_option autoImplicit false

open SimpleGraph BigOperators Finset

namespace Erdos23

/--
The blow-up of the 5-cycle $C_5$: replace each vertex of $C_5$ with an independent set of $n$
vertices, and connect two vertices iff their corresponding vertices in $C_5$ are adjacent.
The vertex set is $\mathbb{Z}/5\mathbb{Z} \times \{0, \ldots, n-1\}$, where $(i, a)$ and $(j, b)$
are adjacent iff $j = i + 1$ or $i = j + 1$ in $\mathbb{Z}/5\mathbb{Z}$.
-/
def blowupC5 (n : ℕ) : SimpleGraph (ZMod 5 × Fin n) :=
  SimpleGraph.fromRel fun (i, _) (j, _) => i + 1 = j ∨ j + 1 = i

namespace FC52

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Cuts from a 2-colouring -/

/-- The cut graph of a colouring: the bichromatic edges of `G`. -/
def cutGraph (G : SimpleGraph V) (c : V → Fin 2) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- The monochromatic part of `G` under a colouring. -/
def monoGraph (G : SimpleGraph V) (c : V → Fin 2) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

omit [DecidableEq V] in
/-- Twice the number of edges, as a double sum of indicators. -/
lemma twice_card_edgeFinset (M : SimpleGraph V) [DecidableRel M.Adj] [Fintype M.edgeSet] :
    2 * #M.edgeFinset = ∑ x, ∑ y, if M.Adj x y then 1 else 0 := by
  classical
  have h := M.sum_degrees_eq_twice_card_edges
  rw [show #M.edgeFinset = #(@SimpleGraph.edgeFinset V M (M.fintypeEdgeSet)) from by
    congr 1; exact Finset.ext fun e => by simp, ← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]

open scoped Classical in
/-- A colouring with at most `2k` monochromatic ordered adjacent pairs gives a bipartite
subgraph missing at most `k` edges. -/
theorem exists_bip_of_coloring (G : SimpleGraph V) (c : V → Fin 2) (k : ℕ)
    (hk : (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0) ≤ 2 * k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ k := by
  refine ⟨cutGraph G c, fun x y h => h.1, ⟨Coloring.mk c fun h => h.2⟩, ?_⟩
  have hset : G.edgeFinset \ (cutGraph G c).edgeFinset = (monoGraph G c).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet]
      change G.Adj x y ∧ ¬ (G.Adj x y ∧ c x ≠ c y) ↔ G.Adj x y ∧ c x = c y
      tauto
  rw [hset]
  have := twice_card_edgeFinset (monoGraph G c)
  have heq : (∑ x, ∑ y, if (monoGraph G c).Adj x y then 1 else 0) =
      ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  omega

/-! ### Sparse graphs: a random colouring -/

/-- Flipping the colour of `y`. -/
def flipAt (y : V) (c : V → Fin 2) : V → Fin 2 := Function.update c y (c y + 1)

omit [Fintype V] in
lemma flipAt_flipAt (y : V) (c : V → Fin 2) : flipAt y (flipAt y c) = c := by
  funext z
  by_cases hz : z = y
  · subst hz; simp only [flipAt, Function.update_self]
    have : ∀ a : Fin 2, a + 1 + 1 = a := by decide
    exact this _
  · simp [flipAt, Function.update_of_ne hz]

/-- For `x ≠ y`, exactly half of the colourings give `x` and `y` the same colour. -/
lemma two_mul_card_eq {x y : V} (hxy : x ≠ y) :
    2 * #(univ.filter fun c : V → Fin 2 => c x = c y) = 2 ^ Fintype.card V := by
  have hflip : #(univ.filter fun c : V → Fin 2 => c x = c y) =
      #(univ.filter fun c : V → Fin 2 => ¬ c x = c y) := by
    refine Finset.card_nbij' (flipAt y) (flipAt y) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      simp only [flipAt, Function.update_self, Function.update_of_ne hxy, hc]
      have : ∀ a : Fin 2, ¬ a = a + 1 := by decide
      exact this _
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      simp only [flipAt, Function.update_self, Function.update_of_ne hxy]
      have : ∀ a b : Fin 2, ¬ a = b → a = b + 1 := by decide
      exact this _ _ hc
    · intro c _; exact flipAt_flipAt y c
    · intro c _; exact flipAt_flipAt y c
  have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (V → Fin 2)))
    (fun c => c x = c y)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at htot
  omega

open scoped Classical in
/-- Some colouring has at most `e(G)` monochromatic ordered adjacent pairs. -/
theorem exists_coloring_le_half (G : SimpleGraph V) :
    ∃ c : V → Fin 2, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0) ≤ #G.edgeFinset := by
  have hsum : ∑ c : V → Fin 2, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0) * 2 =
      ∑ _c : V → Fin 2, 2 * #G.edgeFinset := by
    rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
      twice_card_edgeFinset G, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : G.Adj x y
    · simp only [hxy, true_and, ite_true, mul_one]
      rw [← two_mul_card_eq (G.ne_of_adj hxy), ← Finset.sum_mul, Finset.sum_boole]
      simp [mul_comm]
    · simp [hxy]
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le univ_nonempty hsum.le
  exact ⟨c, by omega⟩

/-! ### Dense triangle-free graphs: the neighbourhood cut -/

open scoped Classical in
/-- Number of walks `v - x - y`. -/
noncomputable def walks2 (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ x, ∑ y, if G.Adj v x ∧ G.Adj x y then 1 else 0

open scoped Classical in
/-- Degree as a sum of indicators. -/
noncomputable def deg (G : SimpleGraph V) (x : V) : ℕ := ∑ y, if G.Adj x y then 1 else 0

omit [DecidableEq V] in
open scoped Classical in
lemma sum_walks2 (G : SimpleGraph V) : ∑ v, walks2 G v = ∑ x, deg G x ^ 2 := by
  unfold walks2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ v, (∑ y, if G.Adj v x ∧ G.Adj x y then 1 else 0) =
      (if G.Adj v x then 1 else 0) * deg G x := by
    intro v
    unfold deg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : G.Adj v x <;> by_cases h' : G.Adj x y <;> simp [h, h']
  simp_rw [h1, ← Finset.sum_mul]
  have h2 : (∑ v, if G.Adj v x then 1 else 0) = deg G x := by
    unfold deg
    exact Finset.sum_congr rfl fun v _ => by simp [G.adj_comm]
  rw [h2, sq]

open scoped Classical in
/-- In a triangle-free graph, the neighbourhood colouring of `v` has exactly
`2 e(G) - 2 walks2 v` monochromatic ordered adjacent pairs. -/
lemma mono_nbhd (G : SimpleGraph V) (hG : G.CliqueFree 3) (v : V) :
    (∑ x, ∑ y, if G.Adj x y ∧ (if G.Adj v x then (0 : Fin 2) else 1) =
        (if G.Adj v y then (0 : Fin 2) else 1) then 1 else 0) + 2 * walks2 G v =
      2 * #G.edgeFinset := by
  rw [twice_card_edgeFinset G]
  have hsym : walks2 G v = ∑ x, ∑ y, if G.Adj v y ∧ G.Adj x y then 1 else 0 := by
    unfold walks2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp only [G.adj_comm y x]
  have hpt : ∀ x y, (if G.Adj x y ∧ (if G.Adj v x then (0 : Fin 2) else 1) =
        (if G.Adj v y then (0 : Fin 2) else 1) then 1 else 0) +
      (if G.Adj v x ∧ G.Adj x y then 1 else 0) + (if G.Adj v y ∧ G.Adj x y then 1 else 0) =
      (if G.Adj x y then 1 else 0) := by
    intro x y
    have htri : ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) := by
      rintro ⟨h1, h2, h3⟩
      exact hG {v, x, y} (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
    by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y <;> by_cases h3 : G.Adj x y <;>
      simp_all
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ univ) =>
    Finset.sum_congr rfl fun y (_ : y ∈ univ) => hpt x y
  simp only [Finset.sum_add_distrib] at hsum
  have hw1 : walks2 G v = ∑ x, ∑ y, if G.Adj v x ∧ G.Adj x y then 1 else 0 := rfl
  omega

omit [DecidableEq V] in
open scoped Classical in
/-- Erdős–Faudree–Pach–Spencer: some neighbourhood colouring has at most
`2e - 2 walks2 v` monochromatic pairs, where `n · walks2 v ≥ Σ deg² ≥ (2e)² / n`. -/
theorem exists_nbhd_good (G : SimpleGraph V) [Nonempty V] :
    ∃ v, Fintype.card V * Fintype.card V * walks2 G v ≥ (2 * #G.edgeFinset) ^ 2 := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image univ (walks2 G) univ_nonempty
  refine ⟨v, ?_⟩
  have hdeg : 2 * #G.edgeFinset = ∑ x, deg G x := twice_card_edgeFinset G
  have hcs : (∑ x, deg G x) ^ 2 ≤ Fintype.card V * ∑ x, deg G x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := deg G)
    simpa using this
  have hmax : ∑ x, deg G x ^ 2 ≤ Fintype.card V * walks2 G v := by
    rw [← sum_walks2]
    have := Finset.sum_le_card_nsmul univ (walks2 G) (walks2 G v) fun x _ => hv x (mem_univ x)
    simpa using this
  rw [hdeg]
  calc (∑ x, deg G x) ^ 2 ≤ Fintype.card V * ∑ x, deg G x ^ 2 := hcs
    _ ≤ Fintype.card V * (Fintype.card V * walks2 G v) := Nat.mul_le_mul_left _ hmax
    _ = _ := by ring

end FC52

open FC52

open scoped Classical in
/-- Sparse case of `n5`: at most `50` edges. -/
theorem erdos_23.variants.n5_sparse (G : SimpleGraph (Fin 25)) (hm : #G.edgeFinset ≤ 50) :
    ∃ (H : SimpleGraph (Fin 25)),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  obtain ⟨c, hc⟩ := exists_coloring_le_half G
  exact exists_bip_of_coloring G c 25 (by omega)

open scoped Classical in
/-- Dense case of `n5`: at least `125` edges (Erdős–Faudree–Pach–Spencer). -/
theorem erdos_23.variants.n5_dense (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 3)
    (hm : 125 ≤ #G.edgeFinset) :
    ∃ (H : SimpleGraph (Fin 25)),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  obtain ⟨v, hv⟩ := exists_nbhd_good G
  rw [Fintype.card_fin] at hv
  have hmono := mono_nbhd G hG v
  refine exists_bip_of_coloring G (fun x => if G.Adj v x then 0 else 1) 25 ?_
  set m := #G.edgeFinset
  set w := walks2 G v
  set P := ∑ x, ∑ y, if G.Adj x y ∧ (if G.Adj v x then (0 : Fin 2) else 1) =
        (if G.Adj v y then (0 : Fin 2) else 1) then 1 else 0
  -- `P = 2m - 2w`, `625 w ≥ 4 m²`, `m ≥ 125` force `P ≤ 50`.
  have h1 : (m : ℤ) - 25 ≤ w := by
    have hv' : (625 : ℤ) * w ≥ 4 * (m : ℤ) ^ 2 := by exact_mod_cast (by nlinarith [hv] :
      625 * w ≥ 4 * m ^ 2)
    have hm' : (125 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have : (P : ℤ) + 2 * w = 2 * m := by exact_mod_cast hmono
  have : (P : ℤ) ≤ 50 := by linarith
  exact_mod_cast this

open scoped Classical in
/-- The named open input: the middle edge range `51 ≤ e(G) ≤ 124` of `n5`. Upstream attributes
it to the flag-algebra density ranges of Balogh–Clemen–Lidický plus McKay's computer catalogue
of extremal graphs; it is not proved here. -/
def MidRange25 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → 51 ≤ #G.edgeFinset → #G.edgeFinset ≤ 124 →
    ∃ (H : SimpleGraph (Fin 25)),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25

open scoped Classical in
/--
Every triangle-free graph on $25$ vertices can be made bipartite by removing at most $25$
edges, given `MidRange25`.

This is the $n = 5$ case of Erdős Problem 23.  It follows from the high-density range of
Balogh-Clemen-Lidicky together with McKay's complete catalogue of the 23-vertex extremal
graphs for bipartization of triangle-free graphs.
-/
theorem erdos_23.variants.n5_of_midRange25 (hMid : MidRange25) :
    ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 25)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  intro G hG
  by_cases h1 : #G.edgeFinset ≤ 50
  · exact erdos_23.variants.n5_sparse G h1
  by_cases h2 : 125 ≤ #G.edgeFinset
  · exact erdos_23.variants.n5_dense G hG h2
  exact hMid G hG (by omega) (by omega)

/-! ### `n5_tight` -/

/-- `Fin 25 ≃ ZMod 5 × Fin 5`. -/
def e25 : Fin 25 ≃ ZMod 5 × Fin 5 := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).symm

lemma blowupC5_adj {n : ℕ} (p q : ZMod 5 × Fin n) :
    (blowupC5 n).Adj p q ↔ p ≠ q ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  simp only [blowupC5, fromRel_adj]
  tauto

lemma blowupC5_cliqueFree (n : ℕ) : (blowupC5 n).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
  rw [blowupC5_adj] at hab hac hbc
  have key : ∀ i j k : ZMod 5, (i + 1 = j ∨ j + 1 = i) → (i + 1 = k ∨ k + 1 = i) →
      (j + 1 = k ∨ k + 1 = j) → False := by decide
  exact key _ _ _ hab.2 hac.2 hbc.2

/-- Any bipartite subgraph of `blowupC5 n` omits at least `n ^ 2` edges (Yuguang Tong's
argument, Apache-2.0, adapted). -/
theorem blowupC5_tight' (n : ℕ) (H : SimpleGraph (ZMod 5 × Fin n))
    [Fintype (blowupC5 n).edgeSet] [Fintype H.edgeSet]
    (hBip : H.IsBipartite) :
    n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card := by
  classical
  obtain ⟨c⟩ := hBip
  let A (i : ZMod 5) (k : Fin 2) : Finset (Fin n) := Finset.univ.filter fun x => c (i, x) = k
  let bad (i : ZMod 5) : Finset (Sym2 (ZMod 5 × Fin n)) :=
    (Finset.univ.filter fun p : Fin n × Fin n => c (i, p.1) = c (i + 1, p.2)).image
      fun p => s((i, p.1), (i + 1, p.2))
  have hinj : ∀ {i j : ZMod 5} {x y x' y' : Fin n},
      s((i, x), (i + 1, y)) = s((j, x'), (j + 1, y')) → i = j ∧ x = x' ∧ y = y' := by
    intro i j x y x' y' h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.snd h2⟩
    · have hi : i = j + 1 := congrArg Prod.fst h1
      have hj : i + 1 = j := congrArg Prod.fst h2
      have h20 : (1 + 1 : ZMod 5) = 0 := by
        simpa [add_assoc] using congrArg (· - j) (show j + 1 + 1 = j by rw [← hi, hj])
      exact absurd h20 (by decide)
  have hsub : Finset.univ.biUnion bad ⊆ (blowupC5 n).edgeFinset \ H.edgeFinset := by
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr ⟨fun hEq =>
      absurd (by simpa using congrArg (fun q => q.1 - i) hEq : (0 : ZMod 5) = 1) (by decide),
      Or.inl (Or.inl rfl)⟩,
      fun hadj => c.valid (mem_edgeFinset.mp hadj) (Finset.mem_filter.mp hp).2⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 5)) bad := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun e hi hj => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hj
      exact hij (hinj hq.symm).1
  have hbad_card (i : ZMod 5) :
      (bad i).card = (A i 0).card * (A (i + 1) 0).card + (A i 1).card * (A (i + 1) 1).card := by
    rw [Finset.card_image_of_injective _ fun p q h => Prod.ext (hinj h).2.1 (hinj h).2.2]
    have heq : (Finset.univ.filter fun p : Fin n × Fin n => c (i, p.1) = c (i + 1, p.2)) =
        (A i 0 ×ˢ A (i + 1) 0) ∪ (A i 1 ×ˢ A (i + 1) 1) := by
      ext ⟨x, y⟩
      simp only [A, Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
        true_and]; omega
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h0 h1 => by
      have := (Finset.mem_filter.mp (Finset.mem_product.mp h0).1).2
      have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2; omega),
      Finset.card_product, Finset.card_product]
  have hab (i : ZMod 5) : ((A i 0).card : ℤ) + (A i 1).card = n := by
    have : A i 1 = Finset.univ.filter fun x => ¬ c (i, x) = 0 := by ext x; simp [A]; omega
    exact_mod_cast (by
      rw [this, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin] :
      (A i 0).card + (A i 1).card = n)
  have hle :
      ∑ i : ZMod 5, ((A i 0).card * (A (i + 1) 0).card + (A i 1).card * (A (i + 1) 1).card) ≤
        ((blowupC5 n).edgeFinset \ H.edgeFinset).card := by
    simpa only [Finset.card_biUnion hdisj, hbad_card] using Finset.card_le_card hsub
  suffices h : (n : ℤ) ^ 2 ≤ ∑ i : ZMod 5,
      (((A i 0).card : ℤ) * (A (i + 1) 0).card + (A i 1).card * (A (i + 1) 1).card) by
    have hnat : n ^ 2 ≤ ∑ i : ZMod 5,
        ((A i 0).card * (A (i + 1) 0).card + (A i 1).card * (A (i + 1) 1).card) := by
      exact_mod_cast h
    exact hnat.trans hle
  have hsum5 : ∀ f : ZMod 5 → ℤ,
      ∑ i : ZMod 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by
    rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [hsum5, show (0 : ZMod 5) + 1 = 1 by decide, show (1 : ZMod 5) + 1 = 2 by decide,
    show (2 : ZMod 5) + 1 = 3 by decide, show (3 : ZMod 5) + 1 = 4 by decide,
    show (4 : ZMod 5) + 1 = 0 by decide]
  have := hab 0; have := hab 1; have := hab 2; have := hab 3; have := hab 4
  rcases le_total (n : ℤ) ((A 2 0).card + (A 4 0).card) with _ | _ <;> nlinarith

open scoped Classical in
/--
There exists a triangle-free graph on $25$ vertices such that at least $25$ edges must be
removed to make it bipartite.  The balanced blow-up of $C_5$ with five parts of size $5$
witnesses this.
-/
theorem erdos_23.variants.n5_tight :
    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  refine ⟨(blowupC5 5).comap e25, ?_, fun H _hHG hH => ?_⟩
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
    exact blowupC5_cliqueFree 5 {e25 a, e25 b, e25 c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)
  · -- Move `H` back to `ZMod 5 × Fin 5`.
    let H' : SimpleGraph (ZMod 5 × Fin 5) := H.comap e25.symm
    have hH' : H'.IsBipartite := hH.of_hom (Iso.comap e25.symm H).toHom
    have hcard := blowupC5_tight' 5 H' hH'
    have hdiff : blowupC5 5 \ H' = (((blowupC5 5).comap e25) \ H).comap e25.symm := by
      ext p q; simp [H']
    have iso : (blowupC5 5 \ H') ≃g ((blowupC5 5).comap e25 \ H) := by
      rw [hdiff]; exact Iso.comap e25.symm _
    norm_num at hcard
    have h1 : #((blowupC5 5).edgeFinset \ H'.edgeFinset) = #(blowupC5 5 \ H').edgeFinset := by
      rw [edgeFinset_sdiff]
    have h2 := iso.card_edgeFinset_eq
    calc 25 ≤ _ := hcard
      _ = _ := h1
      _ = _ := h2
      _ = _ := by congr 1
      _ = _ := by rw [edgeFinset_sdiff]; congr 1

end Erdos23
