module

public import FormalConjecturesProofs.RamseyNumbersFC

/-!
# Erdős Problem 1182: Chvátal's theorem for `K₃` and `F(n) ≥ n - 1`

*References:* [erdosproblems.com/1182](https://www.erdosproblems.com/1182);
[BEFRS80] Burr, S. A., Erdős, P., Faudree, R. J., Rousseau, C. C. and Schelp, R. H., *An extremal
problem in generalized Ramsey theory*. Ars Combin. 10 (1980), 193-203;
[Ch77] Chvátal, V., *Tree-complete graph Ramsey numbers*. J. Graph Theory 1 (1977), 93.

Upstream statements: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/1182.lean`, theorems `erdos_1182.variants.chvatal` and
`erdos_1182.variants.F_ge_pred`. The definitions `IsTriangleGood`, `f`, `F`, the API lemma `le_F`
and both signatures are
copied verbatim; the `@[category]`/`@[AMS]`/`formal_proof` attributes are omitted.
`SimpleGraph.graphRamsey` is imported verbatim from `FormalConjecturesProofs.RamseyNumbersFC`
(as in `Erdos78RamseyFC`) to avoid a duplicate declaration in this package.

Prior formalizations of these statements exist (`Liesegang/erdos-1182-lean`, Apache-2.0, and
`laughingbear/erdos-1182-lean`, linked from formal-conjectures PR 8292). Neither was used here;
the proof below is written from the textbook argument.

## Proof

*Lower bound.* For `N ≤ 2n - 2`, split `Fin N` into `{i < n - 1}` and the rest,
both of size `≤ n - 1`, and colour the complete bipartite graph between them. It has no
triangle (two of three vertices lie on one side), and its complement is a disjoint union of two
cliques of size `≤ n - 1`, which contains no connected graph on `n` vertices.

*Upper bound* (Chvátal for `K₃`). Let `C` on `2n - 1` vertices have no triangle. If some vertex
has `C`-degree `≥ n`, its neighbourhood is `C`-independent, i.e. an `n`-clique of `Cᶜ`, and any
graph on `n` vertices embeds there. Otherwise every vertex has `Cᶜ`-degree `≥ (2n-2)-(n-1) = n-1`,
and a tree on `n` vertices embeds greedily in any graph of minimum degree `≥ n - 1`: remove a
leaf `ℓ` with neighbour `p`, embed the rest by induction, and send `ℓ` to a neighbour of the
image of `p` that is not among the `≤ n - 2` other images.

*`F_ge_pred`.* A connected graph on `n` vertices with `≤ n - 1` edges has exactly `n - 1` edges,
so it is a tree, and `n - 1 ≤ n.choose 2` for `n ≥ 2`; conclude with `le_F`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics

namespace Erdos1182

/-- A graph `G` on `n` vertices is *$3$-good* (in the sense of [BEFRS80], where a connected graph
is called $m$-good if $R(K_m,G)=(m-1)(n-1)+1$, here with $m=3$) if $R(K_3,G)=2n-1$, where $K_3$ is
`(⊤ : SimpleGraph (Fin 3))`. For connected `G` one always has $R(K_3,G)\ge 2n-1$ (see
`erdos_1182.variants.ramsey_ge`), so this says that the Ramsey number attains its lower bound.

[Er78, p. 33] states the problem for arbitrary graphs $G(n;\ell)$ with $R(K_3,G)\le 2n-1$; for
connected graphs this is the same as `IsTriangleGood`, and we follow [BEFRS80] and the problem
page in restricting to connected graphs. We only apply `IsTriangleGood` to connected graphs, which
have a vertex, so the natural-number subtraction is harmless. -/
def IsTriangleGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G = 2 * n - 1

/-- $f(n)$: the largest number of edges of a connected $3$-good graph on $n$ vertices (this is
$g(n)$ in [BEFRS80]). A graph on $n$ vertices has at most $\binom n2$ edges and a path is
$3$-good (`erdos_1182.variants.chvatal`), so for $n\ge1$ the set is nonempty and bounded and
`sSup` is a genuine maximum. For $n=0$ there is no connected graph and `f 0 = 0`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = q ∧ IsTriangleGood G}

/-- $F(n)$: the largest $q\le\binom n2$ such that every connected graph on $n$ vertices with at
most $q$ edges is $3$-good (this is $f(n)$ in [BEFRS80]). The set below is downward closed, so
`sSup` is its maximum; for $n\ge3$ it equals one less than the least number of edges of a
connected graph on $n$ vertices that is not $3$-good.

The condition $q\le\binom n2$ is only needed for $n\le2$, where every connected graph is
$3$-good: it gives `F 2 = 1`, as in the table of [BEFRS80], and `F 0 = F 1 = 0`. For $n\ge3$ it is
automatic, because the connected graph $K_n$ is not $3$-good (the complement of the odd cycle
$C_{2n-1}$ shows $R(K_3,K_n)>2n-1$). -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}

/-- If `q ≤ n.choose 2` and every connected graph on `n` vertices with at most `q` edges is
$3$-good, then `q ≤ F n`. -/
theorem le_F {n q : ℕ} (hq : q ≤ n.choose 2)
    (h : ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G) :
    q ≤ F n := by
  unfold F
  refine le_csSup ⟨n.choose 2, ?_⟩ ⟨hq, h⟩
  rintro p ⟨hp, -⟩
  exact hp

namespace Chvatal

open SimpleGraph

/-- Greedy embedding: a tree on `k` vertices is contained in every graph on a nonempty vertex
type whose minimum degree is at least `k - 1`. -/
theorem tree_isContained_of_degree :
    ∀ (k : ℕ) {V : Type} [Fintype V] (T : SimpleGraph V), T.IsTree → Fintype.card V = k →
      ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Nonempty W → (∀ w, k - 1 ≤ H.degree w) → T.IsContained H := by
  intro k
  induction k with
  | zero =>
    intro V _ T hT hk
    have : Nonempty V := hT.connected.nonempty
    have := Fintype.card_pos (α := V)
    omega
  | succ k ih =>
    intro V _ T hT hk W _ H _ hW hdeg
    classical
    rcases Nat.lt_or_ge 1 (k + 1) with h1 | h1
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨ℓ, hℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨p, hp, hpu⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓ
      have hT' : (T.induce ({ℓ}ᶜ : Set V)).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hℓ, hT.isAcyclic.induce _⟩
      have hcard : Fintype.card ({ℓ}ᶜ : Set V) = k := by
        rw [Fintype.card_compl_set, hk]; simp
      obtain ⟨f'⟩ := ih (T.induce ({ℓ}ᶜ : Set V)) hT' hcard H hW
        (fun w => le_trans (by omega) (hdeg w))
      have hpℓ : p ∈ ({ℓ}ᶜ : Set V) := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact fun h => hp.ne h.symm
      set p' : ({ℓ}ᶜ : Set V) := ⟨p, hpℓ⟩
      have hex : ∃ w, H.Adj (f' p') w ∧ ∀ x, f' x ≠ w := by
        by_contra hcon
        push Not at hcon
        have hsub : H.neighborFinset (f' p') ⊆ (Finset.univ.erase p').image f' := by
          intro w hw
          rw [mem_neighborFinset] at hw
          obtain ⟨x, hx⟩ := hcon w hw
          refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hx⟩
          rintro rfl
          exact (H.ne_of_adj hw) hx
        have hc1 := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree] at hc1
        have hc2 := Finset.card_image_le (s := Finset.univ.erase p') (f := f')
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard] at hc2
        have := hdeg (f' p')
        omega
      obtain ⟨w, hw, hwn⟩ := hex
      let g : V → W := fun x => if h : x = ℓ then w else f' ⟨x, h⟩
      have hg_inj : Function.Injective g := by
        intro x y hxy
        by_cases hx : x = ℓ <;> by_cases hy : y = ℓ
        · rw [hx, hy]
        · simp only [g, hx, hy, dite_true, dite_false] at hxy
          exact absurd hxy.symm (hwn _)
        · simp only [g, hx, hy, dite_true, dite_false] at hxy
          exact absurd hxy (hwn _)
        · simp only [g, hx, hy, dite_false] at hxy
          exact congrArg Subtype.val (f'.injective hxy)
      rw [isContained_iff_exists_le_comap]
      refine ⟨⟨g, hg_inj⟩, fun x y hxy => ?_⟩
      simp only [comap_adj, Function.Embedding.coeFn_mk]
      by_cases hx : x = ℓ
      · subst hx
        have hy : y = p := hpu y hxy
        subst hy
        simp only [g, dite_true, show y ≠ x from fun h => hp.ne h.symm, dite_false]
        exact hw.symm
      · by_cases hy : y = ℓ
        · subst hy
          have hx' : x = p := hpu x hxy.symm
          subst hx'
          simp only [g, dite_true, hx, dite_false]
          exact hw
        · simp only [g, hx, hy, dite_false]
          exact f'.toHom.map_adj (by simpa [comap_adj] using hxy)
    · have hk1 : k = 0 := by omega
      obtain ⟨w0⟩ := hW
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [isContained_iff_exists_le_comap]
      refine ⟨⟨fun _ => w0, fun x y _ => Subsingleton.elim x y⟩, fun x y hxy => ?_⟩
      exact absurd (Subsingleton.elim x y) hxy.ne

/-- Chvátal's upper bound for `K₃`: every graph on `2n - 1` vertices contains a triangle or has a
complement containing the tree `T`. -/
theorem upper {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (C : SimpleGraph (Fin (2 * n - 1))) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ T.IsContained Cᶜ := by
  classical
  by_cases h3 : C.CliqueFree 3
  · right
    have hn : 1 ≤ n := by
      have : Nonempty (Fin n) := hT.connected.nonempty
      have := Fintype.card_pos (α := Fin n)
      simp only [Fintype.card_fin] at this
      omega
    by_cases hbig : ∃ v, n ≤ C.degree v
    · obtain ⟨v, hv⟩ := hbig
      obtain ⟨e⟩ : Nonempty (Fin n ↪ C.neighborSet v) :=
        Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, card_neighborSet_eq_degree]; exact hv)
      rw [isContained_iff_exists_le_comap]
      refine ⟨e.trans (Function.Embedding.subtype _), fun x y hxy => ?_⟩
      simp only [comap_adj, compl_adj, Function.Embedding.trans_apply,
        Function.Embedding.coe_subtype]
      refine ⟨fun h => hxy.ne (e.injective (Subtype.ext h)), fun hC => ?_⟩
      have hx := (e x).2
      have hy := (e y).2
      rw [mem_neighborSet] at hx hy
      exact h3 {v, (e x : Fin (2 * n - 1)), (e y : Fin (2 * n - 1))}
        (is3Clique_triple_iff.mpr ⟨hx, hy, hC⟩)
    · push Not at hbig
      refine tree_isContained_of_degree n T hT (by simp) Cᶜ ⟨⟨0, by omega⟩⟩ (fun w => ?_)
      rw [degree_compl, Fintype.card_fin]
      have := hbig w
      omega
  · left
    exact (not_cliqueFree_iff_top_isContained 3).mp h3

/-- The two-sided colouring: `i` and `j` are adjacent iff exactly one of them is `< m`. -/
def sideGraph (N m : ℕ) : SimpleGraph (Fin N) where
  Adj i j := decide (i.val < m) ≠ decide (j.val < m)
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem sideGraph_triangle_free (N m : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsContained (sideGraph N m) := by
  rintro ⟨f⟩
  have h01 := f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  have h12 := f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
  have h02 := f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
  simp only [sideGraph] at h01 h12 h02
  generalize decide ((f.toHom 0).val < m) = a at h01 h02
  generalize decide ((f.toHom 1).val < m) = b at h01 h12
  generalize decide ((f.toHom 2).val < m) = c at h12 h02
  cases a <;> cases b <;> cases c <;> simp_all

theorem sideGraph_compl_side {N m : ℕ} {V : Type} {G : SimpleGraph V} (hG : G.Preconnected)
    (f : G →g (sideGraph N m)ᶜ) (u x : V) :
    decide ((f u).val < m) = decide ((f x).val < m) := by
  obtain ⟨w⟩ := hG u x
  induction w with
  | nil => rfl
  | cons h _ ih =>
    have hadj := f.map_adj h
    simp only [compl_adj, sideGraph, ne_eq, not_not] at hadj
    exact hadj.2.trans ih

theorem sideGraph_compl_free {n N : ℕ} (hN : N ≤ 2 * n - 2) (G : SimpleGraph (Fin n))
    (hG : G.Connected) : ¬ G.IsContained (sideGraph N (n - 1))ᶜ := by
  rintro ⟨f⟩
  have hne : Nonempty (Fin n) := hG.nonempty
  obtain ⟨u⟩ := hne
  have hside : ∀ x, ((f u).val < n - 1 ↔ (f x).val < n - 1) := fun x =>
    decide_eq_decide.mp (sideGraph_compl_side hG.preconnected f.toHom u x)
  have hn : 1 ≤ n := by have := u.2; omega
  -- all images lie on the side of `f u`, which has at most `n - 1` elements
  have key : ∀ t : Finset ℕ, t.card ≤ n - 1 → (∀ x, (f x).val ∈ t) → False := by
    intro t ht hmem
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) (t := t)
      (fun x => (f x).val) (by intro x _; exact hmem x)
      (by intro x _ y _ hxy; exact f.injective (Fin.ext hxy))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  by_cases hu : (f u).val < n - 1
  · refine key (Finset.range (n - 1)) (by simp) (fun x => ?_)
    exact Finset.mem_range.mpr ((hside x).mp hu)
  · refine key (Finset.Ico (n - 1) N) (by simp; omega) (fun x => ?_)
    have hx : ¬ (f x).val < n - 1 := fun h => hu ((hside x).mpr h)
    simp only [Finset.mem_Ico]
    exact ⟨by omega, (f x).2⟩

/-- The lower bound `2n - 1 ≤ R(K₃, G)` for connected `G`, in the form used by `sInf`. -/
theorem lower {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (N : ℕ)
    (hN : ∀ C : SimpleGraph (Fin N), (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ) :
    2 * n - 1 ≤ N := by
  by_contra hlt
  push Not at hlt
  rcases hN (sideGraph N (n - 1)) with h | h
  · exact sideGraph_triangle_free N (n - 1) h
  · exact sideGraph_compl_free (by omega) G hG h

end Chvatal

/--
By a result of Chvátal [Ch77], $R(K_3,T)=2n-1$ whenever $T$ is a tree on $n$ vertices (as stated
in [BEFRS80, p. 193]).
-/
theorem erdos_1182.variants.chvatal {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    IsTriangleGood T := by
  unfold IsTriangleGood SimpleGraph.graphRamsey
  have hmem : 2 * n - 1 ∈
      { N : ℕ | ∀ (C : SimpleGraph (Fin N)),
        (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ T.IsContained Cᶜ } :=
    fun C => Chvatal.upper T hT C
  exact le_antisymm (Nat.sInf_le hmem)
    (le_csInf ⟨_, hmem⟩ (fun N hN => Chvatal.lower T hT.connected N hN))

/--
Every connected graph with at most $n-1$ edges is a tree, so Chvátal's theorem [Ch77] gives
$F(n)\geq n-1$ ([BEFRS80, p. 193]).
-/
theorem erdos_1182.variants.F_ge_pred {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ F n := by
  refine le_F ?_ (fun G hG hq => erdos_1182.variants.chvatal G ?_)
  · rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num), mul_comm]
    exact Nat.mul_le_mul_right _ hn
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hG, ?_⟩
    have h1 := hG.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at h1 ⊢
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 ⊢
    omega

end Erdos1182
