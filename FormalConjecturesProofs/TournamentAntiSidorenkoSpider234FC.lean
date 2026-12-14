/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Tournament Anti-Sidorenko Property for the $(2,3,4)$-Spider

Proves `SidorenkoConjecture.tournament_anti_sidorenko_spider234`:
every $(2,3,4)$-spider tree $T$ admits an orientation $\vec{T}$ such that for every finite
nonempty tournament $G$,
$$t(\vec{T}, G) \le 2^{-|E(T)|} = 2^{-9}.$$

## Proof outline

1. **Structural isomorphism**: Any tree satisfying `IsSpider234 T` is isomorphic to the canonical
   10-vertex spider on `Fin 10` with center `0` and three paths `0-1-2`, `0-3-4-5`, `0-6-7-8-9`.
2. **Orientation**: Orient the length-2 arm inward (`2 → 1 → 0`), and the length-3 and length-4
   arms outward (`0 → 3 → 4 → 5` and `0 → 6 → 7 → 8 → 9`).
3. **Skew-symmetric operator bound**: Complete the adjacency matrix of a tournament $G$ on $N$
   vertices by setting $M(u,u) = 1/2$, so $M(u,v) + M(v,u) = 1$ and $K(u,v) = M(u,v) - 1/2$ is
   skew-symmetric with $|K(u,v)| \le 1/2$. For the normalized operator
   $(\mathcal{S} f)(u) = N^{-1} \sum_v K(u,v) f(v)$ under the inner product
   $\langle f, g \rangle = N^{-1} \sum_u f(u) g(u)$, orthogonality of $f$ and $\mathcal{S} f$
   plus Cauchy-Schwarz gives $\|\mathcal{S} f\|^2 \le \frac{1}{8} \|f\|^2$.
4. **Exact orthogonal expansion**: Writing $s_k = \mathcal{S}^k \mathbf{1}$ with
   $a = \|s_1\|^2$, $b = \|s_2\|^2$, $c = \|s_3\|^2$, $d = \|s_4\|^2$, the centered arm vectors
   $e_1 = u_2 - \mu_2 \mathbf{1}$, $e_2 = v_3 - \mu_3 \mathbf{1}$, $e_3 = v_4 - \mu_4 \mathbf{1}$
   satisfy $|e_1(x)| \le 1$, hence
   $\mathbb{E}[e_1 e_2 e_3] \le \frac{1}{4} \|e_2\|^2 + \|e_3\|^2$.
   Expanding $\mathbb{E}[u_2 v_3 v_4]$ in the Gram matrix of $(s_1, s_2 + a\mathbf{1}, s_3,
   s_4 - b\mathbf{1})$ gives the exact identity
   $$\frac{1}{512} - \left(\mu_2\mu_3\mu_4 + \mu_2\langle e_2,e_3\rangle + \mu_3\langle e_1,e_3\rangle
     + \mu_4\langle e_1,e_2\rangle + \frac{1}{4}\|e_2\|^2 + \|e_3\|^2\right)$$
   $$= \left(\frac{1}{8}c - d\right) + a\left(\frac{3}{128} - \frac{1}{8}a - \frac{1}{8}a^2\right)
     + a\left(\frac{1}{4}b - c\right) + \frac{3}{2}a^2 b \ge 0.$$
-/

@[expose] public section

namespace Digraph

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The type of digraph homomorphisms `D →g D'`. -/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

noncomputable instance (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] :
    Fintype (D →g D') :=
  Fintype.ofInjective (fun f => f.toFun) (fun f g h => by cases f; cases g; congr)

/-- The number of homomorphisms from a digraph `D` to a digraph `D'`. -/
noncomputable def homCount (D : Digraph V) (D' : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℕ :=
  Fintype.card (D →g D')

/-- The homomorphism density $t_D(D') = \#\mathrm{Hom}(D, D') / |W|^{|V|}$. -/
noncomputable def homDensity (D : Digraph V) (D' : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℝ :=
  (homCount D D' : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

end Digraph

namespace SidorenkoConjecture

open Finset SimpleGraph

open scoped Classical in
/--
**The $(2,3,4)$-spider tree.**
A tree composed of three paths of lengths 2, 3, and 4 joined at a single central vertex: the
centre is the unique vertex of degree 3 (every other vertex has degree at most 2), so the tree
has exactly three leaves, at distances 2, 3 and 4 from the centre.
-/
def IsSpider234 {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  T.IsTree ∧ Fintype.card V = 10 ∧
  ∃ (center l₁ l₂ l₃ : V),
    T.degree center = 3 ∧
    (∀ v, v ≠ center → T.degree v ≤ 2) ∧
    l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
    T.degree l₁ = 1 ∧ T.degree l₂ = 1 ∧ T.degree l₃ = 1 ∧
    ({T.dist center l₁, T.dist center l₂, T.dist center l₃} : Multiset ℕ) = {2, 3, 4}

section Spider234Proof

/-! ### Part 1: Canonical `(2,3,4)`-spider on `Fin 10` and its orientation -/

/-- The 9 directed arcs of our anti-Sidorenko orientation on `Fin 10`:
arm 1 inward (`2 → 1 → 0`), arm 2 outward (`0 → 3 → 4 → 5`), arm 3 outward (`0 → 6 → 7 → 8 → 9`). -/
private def spiderDirRel (i j : Fin 10) : Bool :=
  (i == 2 && j == 1) || (i == 1 && j == 0) ||
  (i == 0 && j == 3) || (i == 3 && j == 4) || (i == 4 && j == 5) ||
  (i == 0 && j == 6) || (i == 6 && j == 7) || (i == 7 && j == 8) || (i == 8 && j == 9)

private def spiderDigraph : Digraph (Fin 10) where
  Adj i j := spiderDirRel i j = true

private instance : DecidableRel spiderDigraph.Adj := fun i j =>
  inferInstanceAs (Decidable (spiderDirRel i j = true))

private def spiderGraph : SimpleGraph (Fin 10) where
  Adj i j := spiderDirRel i j = true ∨ spiderDirRel j i = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by fin_cases i <;> simp [spiderDirRel] at h⟩

private instance : DecidableRel spiderGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (spiderDirRel i j = true ∨ spiderDirRel j i = true))

private lemma spiderDigraph_isOrientation : spiderDigraph.IsOrientation spiderGraph := by
  constructor
  · intro i j h
    exact Or.inl h
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [spiderDigraph, spiderGraph, spiderDirRel]

private lemma spiderGraph_card_edgeFinset : spiderGraph.edgeFinset.card = 9 := by
  decide

private lemma spiderDirRel_iff (i j : Fin 10) :
    spiderDirRel i j = true ↔
      (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨
      (i = 0 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 9) := by
  simp [spiderDirRel, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

/-! ### Part 2: Extracting an explicit isomorphism `Fin 10 ≃ V` from `IsSpider234 T` -/

section TreeStructure

open scoped Classical

private noncomputable def treePath {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (u v : V) : T.Path u v :=
  ⟨(hTree.existsUnique_path u v).choose, (hTree.existsUnique_path u v).choose_spec.1⟩

private lemma treePath_unique {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {u v : V} (p : T.Path u v) : p = treePath hTree u v :=
  Subtype.ext ((hTree.existsUnique_path u v).choose_spec.2 p.1 p.2)

private lemma treePath_length_eq_dist {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    (u v : V) : (treePath hTree u v).1.length = T.dist u v := by
  obtain ⟨w, hw⟩ := hTree.1.exists_walk_length_eq_dist u v
  have hpath : w.IsPath := w.isPath_of_length_eq_dist hw
  have heq : (⟨w, hpath⟩ : T.Path u v) = treePath hTree u v := treePath_unique hTree ⟨w, hpath⟩
  rw [← heq]
  exact hw

private lemma treePath_takeUntil_eq {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hTree : T.IsTree) {r x y : V} (hy : y ∈ (treePath hTree r x).1.support) :
    (treePath hTree r x).1.takeUntil y hy = (treePath hTree r y).1 := by
  have h1 : ((treePath hTree r x).1.takeUntil y hy).IsPath := (treePath hTree r x).2.takeUntil hy
  exact congrArg Subtype.val (treePath_unique hTree ⟨_, h1⟩)

/-- For a path `w`, taking the prefix up to `w.getVert i` (`i ≤ w.length`) has length `i`. -/
private lemma walk_length_takeUntil_getVert {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {u v : V} (w : T.Walk u v) (hw : w.IsPath) :
    ∀ {i : ℕ}, i ≤ w.length →
      (w.takeUntil (w.getVert i) (w.getVert_mem_support i)).length = i := by
  induction w with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    rfl
  | @cons a b c hab w' ih =>
    intro i hi
    cases i with
    | zero => simp [SimpleGraph.Walk.takeUntil]; rfl
    | succ k =>
      have hne : a ≠ w'.getVert k := by
        intro heq
        have hmem : a ∈ w'.support := heq ▸ w'.getVert_mem_support k
        exact (SimpleGraph.Walk.cons_isPath_iff hab w').mp hw |>.2 hmem
      have hk : k ≤ w'.length := by simpa using hi
      have hw' : w'.IsPath := (SimpleGraph.Walk.cons_isPath_iff hab w').mp hw |>.1
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.takeUntil, hne,
        ↓reduceDIte, SimpleGraph.Walk.length_cons]
      exact congrArg (· + 1) (ih hw' hk)

/-- For any vertex at index `i ≤ length` on `treePath hTree r x`, its distance from `r` is `i`. -/
private lemma treePath_dist_getVert {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hTree : T.IsTree) (r x : V) {i : ℕ} (hi : i ≤ (treePath hTree r x).1.length) :
    T.dist r ((treePath hTree r x).1.getVert i) = i := by
  let p := treePath hTree r x
  have hmem : p.1.getVert i ∈ p.1.support := SimpleGraph.Walk.getVert_mem_support p.1 i
  have hlen : (p.1.takeUntil (p.1.getVert i) hmem).length = i :=
    walk_length_takeUntil_getVert p.1 p.2 hi
  rw [treePath_takeUntil_eq hTree hmem, treePath_length_eq_dist hTree r (p.1.getVert i)] at hlen
  exact hlen

/-- If `1 ≤ i ≤ length`, the first step on `treePath hTree r (p.getVert i)` is `p.getVert 1`. -/
private lemma treePath_getVert_one_of_getVert {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hTree : T.IsTree) (r x : V) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ (treePath hTree r x).1.length) :
    (treePath hTree r ((treePath hTree r x).1.getVert i)).1.getVert 1 =
      (treePath hTree r x).1.getVert 1 := by
  have hmem : (treePath hTree r x).1.getVert i ∈ (treePath hTree r x).1.support :=
    SimpleGraph.Walk.getVert_mem_support (treePath hTree r x).1 i
  have hspec := SimpleGraph.Walk.take_spec (treePath hTree r x).1 hmem
  have htake : (treePath hTree r x).1.takeUntil ((treePath hTree r x).1.getVert i) hmem =
      (treePath hTree r ((treePath hTree r x).1.getVert i)).1 :=
    treePath_takeUntil_eq hTree hmem
  have hlen : ((treePath hTree r x).1.takeUntil ((treePath hTree r x).1.getVert i) hmem).length =
      i :=
    walk_length_takeUntil_getVert (treePath hTree r x).1 (treePath hTree r x).2 hi
  by_cases h1 : 1 < ((treePath hTree r x).1.takeUntil ((treePath hTree r x).1.getVert i) hmem).length
  · have hg := congrArg (fun w => w.getVert 1) hspec
    rw [SimpleGraph.Walk.getVert_append] at hg
    rw [htake] at h1 hg
    simp only [h1, ↓reduceIte] at hg
    exact hg
  · have hi_eq : i = 1 := by omega
    subst hi_eq
    have hlen1 : (treePath hTree r ((treePath hTree r x).1.getVert 1)).1.length = 1 := by
      rw [← htake]; exact hlen
    calc (treePath hTree r ((treePath hTree r x).1.getVert 1)).1.getVert 1
        = (treePath hTree r ((treePath hTree r x).1.getVert 1)).1.getVert
            (treePath hTree r ((treePath hTree r x).1.getVert 1)).1.length := by rw [hlen1]
      _ = (treePath hTree r x).1.getVert 1 := SimpleGraph.Walk.getVert_length _

/-- Two paths from `center` to leaves of distinct lengths cannot share their first edge when
every non-center vertex has degree at most 2. -/
private lemma spider_first_vert_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hTree : T.IsTree) (center l l' : V)
    (hdeg_le : ∀ v, v ≠ center → T.degree v ≤ 2) (hdeg_l : T.degree l = 1)
    (hpos : 1 ≤ T.dist center l) (hlt : T.dist center l < T.dist center l') :
    (treePath hTree center l).1.getVert 1 ≠ (treePath hTree center l').1.getVert 1 := by
  intro heq1
  have hp_len : (treePath hTree center l).1.length = T.dist center l :=
    treePath_length_eq_dist hTree center l
  have hq_len : (treePath hTree center l').1.length = T.dist center l' :=
    treePath_length_eq_dist hTree center l'
  have hstep : ∀ i : ℕ, 1 ≤ i → i ≤ (treePath hTree center l).1.length →
      (treePath hTree center l).1.getVert i = (treePath hTree center l').1.getVert i := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk_le
      cases k with
      | zero => exact heq1
      | succ j =>
        have hj1 : 1 ≤ j + 1 := by omega
        have hj_lt_p : j + 1 < (treePath hTree center l).1.length := by omega
        have hj_lt_q : j + 1 < (treePath hTree center l').1.length := by omega
        have hv_eq : (treePath hTree center l).1.getVert (j + 1) =
            (treePath hTree center l').1.getVert (j + 1) := ih hj1 (by omega)
        let v := (treePath hTree center l).1.getVert (j + 1)
        have hv_ne : v ≠ center := by
          intro h
          have hd := treePath_dist_getVert hTree center l (by omega : j + 1 ≤ _)
          change T.dist center v = j + 1 at hd
          rw [h, SimpleGraph.dist_self] at hd
          omega
        have hadj_prev : T.Adj v ((treePath hTree center l).1.getVert j) :=
          (SimpleGraph.Walk.adj_getVert_succ (treePath hTree center l).1 (by omega)).symm
        have hadj_pnext : T.Adj v ((treePath hTree center l).1.getVert (j + 2)) :=
          SimpleGraph.Walk.adj_getVert_succ (treePath hTree center l).1 hj_lt_p
        have hadj_qnext : T.Adj v ((treePath hTree center l').1.getVert (j + 2)) := by
          change T.Adj ((treePath hTree center l).1.getVert (j + 1)) _
          rw [hv_eq]
          exact SimpleGraph.Walk.adj_getVert_succ (treePath hTree center l').1 hj_lt_q
        have hd_prev : T.dist center ((treePath hTree center l).1.getVert j) = j :=
          treePath_dist_getVert hTree center l (by omega)
        have hd_pnext : T.dist center ((treePath hTree center l).1.getVert (j + 2)) = j + 2 :=
          treePath_dist_getVert hTree center l (by omega)
        have hd_qnext : T.dist center ((treePath hTree center l').1.getVert (j + 2)) = j + 2 :=
          treePath_dist_getVert hTree center l' (by omega)
        have hne1 : (treePath hTree center l).1.getVert j ≠
            (treePath hTree center l).1.getVert (j + 2) := by
          intro h; rw [h] at hd_prev; omega
        have hne2 : (treePath hTree center l).1.getVert j ≠
            (treePath hTree center l').1.getVert (j + 2) := by
          intro h; rw [h] at hd_prev; omega
        by_contra hne3
        have hsub : ({(treePath hTree center l).1.getVert j,
            (treePath hTree center l).1.getVert (j + 2),
            (treePath hTree center l').1.getVert (j + 2)} : Finset V) ⊆ T.neighborFinset v := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl | rfl
          · exact hadj_prev
          · exact hadj_pnext
          · exact hadj_qnext
        have hcard3 : ({(treePath hTree center l).1.getVert j,
            (treePath hTree center l).1.getVert (j + 2),
            (treePath hTree center l').1.getVert (j + 2)} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
            Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
        have hcard_le : 3 ≤ T.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]
          exact Finset.card_le_card hsub
        have hdegv := hdeg_le v hv_ne
        omega
  set d := T.dist center l
  have hl_eq : l = (treePath hTree center l').1.getVert d := by
    have h1 := hstep (treePath hTree center l).1.length (by omega) le_rfl
    rw [SimpleGraph.Walk.getVert_length, hp_len] at h1
    exact h1
  have hadj1 : T.Adj l ((treePath hTree center l').1.getVert (d - 1)) := by
    have h := SimpleGraph.Walk.adj_getVert_succ (treePath hTree center l').1
      (by omega : d - 1 < (treePath hTree center l').1.length)
    have hidx : d - 1 + 1 = d := by omega
    rw [hidx, ← hl_eq] at h
    exact h.symm
  have hadj2 : T.Adj l ((treePath hTree center l').1.getVert (d + 1)) := by
    have h := SimpleGraph.Walk.adj_getVert_succ (treePath hTree center l').1
      (by omega : d < (treePath hTree center l').1.length)
    rw [← hl_eq] at h
    exact h
  have hd1 : T.dist center ((treePath hTree center l').1.getVert (d - 1)) = d - 1 :=
    treePath_dist_getVert hTree center l' (by omega)
  have hd2 : T.dist center ((treePath hTree center l').1.getVert (d + 1)) = d + 1 :=
    treePath_dist_getVert hTree center l' (by omega)
  have hne : (treePath hTree center l').1.getVert (d - 1) ≠
      (treePath hTree center l').1.getVert (d + 1) := by
    intro h; rw [h] at hd1; omega
  have hsub : ({(treePath hTree center l').1.getVert (d - 1),
      (treePath hTree center l').1.getVert (d + 1)} : Finset V) ⊆ T.neighborFinset l := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact hadj1
    · exact hadj2
  have hcard2 : ({(treePath hTree center l').1.getVert (d - 1),
      (treePath hTree center l').1.getVert (d + 1)} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have hle : 2 ≤ T.degree l := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard2]
    exact Finset.card_le_card hsub
  omega

/-- Every `(2,3,4)`-spider admits a graph isomorphism `Fin 10 ≃ V` sending `spiderGraph` to `T`. -/
private lemma spider234_exists_iso {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hSpider : IsSpider234 T) :
    ∃ e : Fin 10 ≃ V, ∀ i j : Fin 10, T.Adj (e i) (e j) ↔ spiderGraph.Adj i j := by
  rcases hSpider with ⟨hTree, hCard, center, l₁, l₂, l₃, _, hdeg_le, _, _, _,
    hdeg1, hdeg2, hdeg3, hmult⟩
  have hmem_leaf : ∀ k : ℕ, k ∈ ({2, 3, 4} : Multiset ℕ) →
      ∃ l : V, T.degree l = 1 ∧ T.dist center l = k := by
    intro k hk
    rw [← hmult] at hk
    simp at hk
    rcases hk with h | h | h
    · exact ⟨l₁, hdeg1, h.symm⟩
    · exact ⟨l₂, hdeg2, h.symm⟩
    · exact ⟨l₃, hdeg3, h.symm⟩
  obtain ⟨la, hdeg_la, hdist_la⟩ := hmem_leaf 2 (by simp)
  obtain ⟨lb, hdeg_lb, hdist_lb⟩ := hmem_leaf 3 (by simp)
  obtain ⟨ld, _, hdist_ld⟩ := hmem_leaf 4 (by simp)
  have hpa_len : (treePath hTree center la).1.length = 2 :=
    (treePath_length_eq_dist hTree center la).trans hdist_la
  have hpb_len : (treePath hTree center lb).1.length = 3 :=
    (treePath_length_eq_dist hTree center lb).trans hdist_lb
  have hpd_len : (treePath hTree center ld).1.length = 4 :=
    (treePath_length_eq_dist hTree center ld).trans hdist_ld
  have hab1 : (treePath hTree center la).1.getVert 1 ≠ (treePath hTree center lb).1.getVert 1 :=
    spider_first_vert_ne hTree center la lb hdeg_le hdeg_la (by omega) (by omega)
  have had1 : (treePath hTree center la).1.getVert 1 ≠ (treePath hTree center ld).1.getVert 1 :=
    spider_first_vert_ne hTree center la ld hdeg_le hdeg_la (by omega) (by omega)
  have hbd1 : (treePath hTree center lb).1.getVert 1 ≠ (treePath hTree center ld).1.getVert 1 :=
    spider_first_vert_ne hTree center lb ld hdeg_le hdeg_lb (by omega) (by omega)
  let φ : Fin 10 → V := fun i =>
    match i.1 with
    | 0 => center
    | 1 => (treePath hTree center la).1.getVert 1
    | 2 => (treePath hTree center la).1.getVert 2
    | 3 => (treePath hTree center lb).1.getVert 1
    | 4 => (treePath hTree center lb).1.getVert 2
    | 5 => (treePath hTree center lb).1.getVert 3
    | 6 => (treePath hTree center ld).1.getVert 1
    | 7 => (treePath hTree center ld).1.getVert 2
    | 8 => (treePath hTree center ld).1.getVert 3
    | _ => (treePath hTree center ld).1.getVert 4
  let distOf : Fin 10 → ℕ := fun i =>
    match i.1 with
    | 0 => 0
    | 1 => 1 | 2 => 2
    | 3 => 1 | 4 => 2 | 5 => 3
    | 6 => 1 | 7 => 2 | 8 => 3 | _ => 4
  let armOf : Fin 10 → ℕ := fun i =>
    if i.1 = 0 then 0 else if i.1 ≤ 2 then 1 else if i.1 ≤ 5 then 2 else 3
  have hdist_φ : ∀ i : Fin 10, T.dist center (φ i) = distOf i := by
    intro i
    fin_cases i
    · exact SimpleGraph.dist_self
    · exact treePath_dist_getVert hTree center la (by omega)
    · exact treePath_dist_getVert hTree center la (by omega)
    · exact treePath_dist_getVert hTree center lb (by omega)
    · exact treePath_dist_getVert hTree center lb (by omega)
    · exact treePath_dist_getVert hTree center lb (by omega)
    · exact treePath_dist_getVert hTree center ld (by omega)
    · exact treePath_dist_getVert hTree center ld (by omega)
    · exact treePath_dist_getVert hTree center ld (by omega)
    · exact treePath_dist_getVert hTree center ld (by omega)
  have hstep1_φ : ∀ i : Fin 10, i ≠ 0 →
      (treePath hTree center (φ i)).1.getVert 1 =
        if armOf i = 1 then (treePath hTree center la).1.getVert 1
        else if armOf i = 2 then (treePath hTree center lb).1.getVert 1
        else (treePath hTree center ld).1.getVert 1 := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact treePath_getVert_one_of_getVert hTree center la (i := 1) (by omega) (by omega)
    · exact treePath_getVert_one_of_getVert hTree center la (i := 2) (by omega) (by omega)
    · exact treePath_getVert_one_of_getVert hTree center lb (i := 1) (by omega) (by omega)
    · exact treePath_getVert_one_of_getVert hTree center lb (i := 2) (by omega) (by omega)
    · exact treePath_getVert_one_of_getVert hTree center lb (i := 3) (by omega) (by omega)
    · exact treePath_getVert_one_of_getVert hTree center ld (i := 1) (by omega) (by omega)
    · exact treePath_getVert_one_of_getVert hTree center ld (i := 2) (by omega) (by omega)
    · exact treePath_getVert_one_of_getVert hTree center ld (i := 3) (by omega) (by omega)
    · exact treePath_getVert_one_of_getVert hTree center ld (i := 4) (by omega) (by omega)
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hd : distOf i = distOf j := by
      rw [← hdist_φ i, ← hdist_φ j, hij]
    have harm : armOf i = armOf j := by
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j = 0 := by
          have : distOf j = 0 := hd.symm
          fin_cases j <;> simp [distOf] at this ⊢
        subst hj0; rfl
      · by_cases hj0 : j = 0
        · subst hj0
          have : distOf i = 0 := hd
          fin_cases i <;> simp [distOf] at this
          exact absurd rfl hi0
        · have hs : (treePath hTree center (φ i)).1.getVert 1 =
              (treePath hTree center (φ j)).1.getVert 1 := by rw [hij]
          rw [hstep1_φ i hi0, hstep1_φ j hj0] at hs
          have hai : armOf i = 1 ∨ armOf i = 2 ∨ armOf i = 3 := by
            dsimp only [armOf]
            have hi' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
            split_ifs <;> omega
          have haj : armOf j = 1 ∨ armOf j = 2 ∨ armOf j = 3 := by
            dsimp only [armOf]
            have hj' : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
            split_ifs <;> omega
          rcases hai with h1 | h1 | h1 <;> rcases haj with h2 | h2 | h2 <;>
            simp [h1, h2] at hs ⊢
          · exact absurd hs hab1
          · exact absurd hs had1
          · exact absurd hs.symm hab1
          · exact absurd hs hbd1
          · exact absurd hs.symm had1
          · exact absurd hs.symm hbd1
    have hidx : ∀ a b : Fin 10, distOf a = distOf b → armOf a = armOf b → a = b := by
      decide
    exact hidx i j hd harm
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [Fintype.card_fin, hCard]⟩
  let e : Fin 10 ≃ V := Equiv.ofBijective φ hφ_bij
  -- Every directed arc of `spiderDigraph` is an edge of `T` via `e`.
  have hdir_fwd : ∀ i j : Fin 10, spiderDirRel i j = true → T.Adj (φ i) (φ j) := by
    have h01 : T.Adj (φ 0) (φ 1) := by
      change T.Adj center ((treePath hTree center la).1.getVert 1)
      have := SimpleGraph.Walk.adj_getVert_succ (treePath hTree center la).1 (i := 0) (by omega)
      simpa using this
    have h12 : T.Adj (φ 1) (φ 2) :=
      SimpleGraph.Walk.adj_getVert_succ (treePath hTree center la).1 (by omega)
    have h03 : T.Adj (φ 0) (φ 3) := by
      change T.Adj center ((treePath hTree center lb).1.getVert 1)
      have := SimpleGraph.Walk.adj_getVert_succ (treePath hTree center lb).1 (i := 0) (by omega)
      simpa using this
    have h34 : T.Adj (φ 3) (φ 4) :=
      SimpleGraph.Walk.adj_getVert_succ (treePath hTree center lb).1 (by omega)
    have h45 : T.Adj (φ 4) (φ 5) :=
      SimpleGraph.Walk.adj_getVert_succ (treePath hTree center lb).1 (by omega)
    have h06 : T.Adj (φ 0) (φ 6) := by
      change T.Adj center ((treePath hTree center ld).1.getVert 1)
      have := SimpleGraph.Walk.adj_getVert_succ (treePath hTree center ld).1 (i := 0) (by omega)
      simpa using this
    have h67 : T.Adj (φ 6) (φ 7) :=
      SimpleGraph.Walk.adj_getVert_succ (treePath hTree center ld).1 (by omega)
    have h78 : T.Adj (φ 7) (φ 8) :=
      SimpleGraph.Walk.adj_getVert_succ (treePath hTree center ld).1 (by omega)
    have h89 : T.Adj (φ 8) (φ 9) :=
      SimpleGraph.Walk.adj_getVert_succ (treePath hTree center ld).1 (by omega)
    intro i j hij
    rw [spiderDirRel_iff] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12.symm
    · exact h01.symm
    · exact h03
    · exact h34
    · exact h45
    · exact h06
    · exact h67
    · exact h78
    · exact h89
  have hadj_fwd : ∀ i j : Fin 10, spiderGraph.Adj i j → T.Adj (e i) (e j) := by
    intro i j hij
    rcases hij with h1 | h2
    · exact hdir_fwd i j h1
    · exact (hdir_fwd j i h2).symm
  -- Both graphs have exactly 9 edges, so `e` preserves non-edges too.
  let sym2Emb : Sym2 (Fin 10) ↪ Sym2 V :=
    ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  have hsub_edges : spiderGraph.edgeFinset.map sym2Emb ⊆ T.edgeFinset := by
    intro s hs
    rcases Finset.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    induction s0 using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset] at hs0 ⊢
      exact hadj_fwd i j hs0
  have hcard_T : T.edgeFinset.card = 9 := by
    have h := hTree.card_edgeFinset
    omega
  have heq_edges : spiderGraph.edgeFinset.map sym2Emb = T.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le hsub_edges
    rw [Finset.card_map, spiderGraph_card_edgeFinset, hcard_T]
  refine ⟨e, fun i j => ⟨fun hij => ?_, hadj_fwd i j⟩⟩
  have hmem : s(e i, e j) ∈ spiderGraph.edgeFinset.map sym2Emb := by
    rw [heq_edges, SimpleGraph.mem_edgeFinset]
    exact hij
  rcases Finset.mem_map.mp hmem with ⟨s0, hs0, hs0_eq⟩
  have heq_s0 : s0 = s(i, j) := sym2Emb.injective hs0_eq
  rw [heq_s0, SimpleGraph.mem_edgeFinset] at hs0
  exact hs0

end TreeStructure

/-! ### Part 3: Skew-symmetric operator analysis for arbitrary tournaments -/

section TournamentBound

/-- Completed tournament kernel: `1` on forward edges, `1/2` on diagonal, `0` on backward edges. -/
private noncomputable def tourM {W : Type*} [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj]
    (u v : W) : ℝ :=
  if G.Adj u v then 1 else if u = v then (1 / 2 : ℝ) else 0

/-- Skew-symmetric kernel `K(u, v) = M(u, v) - 1/2`. -/
private noncomputable def tourK {W : Type*} [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj]
    (u v : W) : ℝ :=
  tourM G u v - (1 / 2 : ℝ)

private lemma tourM_nonneg {W : Type*} [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj]
    (u v : W) : 0 ≤ tourM G u v := by
  unfold tourM
  split_ifs <;> norm_num

private lemma tourM_le_one {W : Type*} [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj]
    (u v : W) : tourM G u v ≤ 1 := by
  unfold tourM
  split_ifs <;> norm_num

private lemma tourM_add_symm {W : Type*} [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj]
    (hG : G.IsTournament) (u v : W) : tourM G u v + tourM G v u = 1 := by
  unfold tourM
  by_cases huv : u = v
  · subst huv
    simp [hG.1 u]
    norm_num
  · have hvu : v ≠ u := Ne.symm huv
    have hiff := hG.2 u v huv
    by_cases hadj : G.Adj u v
    · have hnot : ¬ G.Adj v u := hiff.mp hadj
      simp [hadj, hnot, hvu]
    · have hadj' : G.Adj v u := by tauto
      simp [hadj, hadj', huv]

private lemma tourK_skew {W : Type*} [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj]
    (hG : G.IsTournament) (u v : W) : tourK G v u = -tourK G u v := by
  unfold tourK
  linarith [tourM_add_symm G hG u v]

private lemma tourK_sq_le {W : Type*} [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj]
    (u v : W) : tourK G u v ^ 2 ≤ (1 / 4 : ℝ) := by
  unfold tourK
  have h0 := tourM_nonneg G u v
  have h1 := tourM_le_one G u v
  nlinarith only [h0, h1]

/-- Normalized inner product `⟨f, g⟩ = (1/|W|) ∑_u f(u) g(u)`. -/
private noncomputable def nip {W : Type*} [Fintype W] (f g : W → ℝ) : ℝ :=
  (∑ u : W, f u * g u) / (Fintype.card W : ℝ)

/-- Normalized squared $L^2$ norm `‖f‖^2 = ⟨f, f⟩`. -/
private noncomputable def nsq {W : Type*} [Fintype W] (f : W → ℝ) : ℝ := nip f f

/-- Normalized forward operator `(opW G f)(u) = (1/|W|) ∑_v M(u,v) f(v)`. -/
private noncomputable def opW {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (f : W → ℝ) (u : W) : ℝ :=
  (∑ v : W, tourM G u v * f v) / (Fintype.card W : ℝ)

/-- Normalized backward operator `(opWT G f)(u) = (1/|W|) ∑_v M(v,u) f(v)`. -/
private noncomputable def opWT {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (f : W → ℝ) (u : W) : ℝ :=
  (∑ v : W, tourM G v u * f v) / (Fintype.card W : ℝ)

/-- Normalized skew operator `(opS G f)(u) = (1/|W|) ∑_v K(u,v) f(v)`. -/
private noncomputable def opS {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (f : W → ℝ) (u : W) : ℝ :=
  (∑ v : W, tourK G u v * f v) / (Fintype.card W : ℝ)

private def ones {W : Type*} : W → ℝ := fun _ => 1

private lemma cardW_pos {W : Type*} [Fintype W] [Nonempty W] :
    (0 : ℝ) < (Fintype.card W : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := W)

private lemma nip_comm {W : Type*} [Fintype W] (f g : W → ℝ) : nip f g = nip g f := by
  unfold nip
  congr 1
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

private lemma nsq_nonneg {W : Type*} [Fintype W] [Nonempty W] (f : W → ℝ) : 0 ≤ nsq f := by
  unfold nsq nip
  exact div_nonneg (Finset.sum_nonneg fun u _ => mul_self_nonneg _) (le_of_lt cardW_pos)

private lemma nip_ones_ones {W : Type*} [Fintype W] [Nonempty W] :
    nip (ones : W → ℝ) ones = 1 := by
  unfold nip ones
  simp [ne_of_gt (cardW_pos (W := W))]

private lemma nip_add_left {W : Type*} [Fintype W] (f₁ f₂ g : W → ℝ) :
    nip (fun u => f₁ u + f₂ u) g = nip f₁ g + nip f₂ g := by
  unfold nip
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun u _ => add_mul _ _ _

private lemma nip_add_right {W : Type*} [Fintype W] (f g₁ g₂ : W → ℝ) :
    nip f (fun u => g₁ u + g₂ u) = nip f g₁ + nip f g₂ := by
  rw [nip_comm, nip_add_left, nip_comm g₁, nip_comm g₂]

private lemma nip_sub_left {W : Type*} [Fintype W] (f₁ f₂ g : W → ℝ) :
    nip (fun u => f₁ u - f₂ u) g = nip f₁ g - nip f₂ g := by
  unfold nip
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun u _ => sub_mul _ _ _

private lemma nip_sub_right {W : Type*} [Fintype W] (f g₁ g₂ : W → ℝ) :
    nip f (fun u => g₁ u - g₂ u) = nip f g₁ - nip f g₂ := by
  rw [nip_comm, nip_sub_left, nip_comm g₁, nip_comm g₂]

private lemma nip_smul_left {W : Type*} [Fintype W] (c : ℝ) (f g : W → ℝ) :
    nip (fun u => c * f u) g = c * nip f g := by
  unfold nip
  dsimp only
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _

private lemma nip_smul_right {W : Type*} [Fintype W] (c : ℝ) (f g : W → ℝ) :
    nip f (fun u => c * g u) = c * nip f g := by
  rw [nip_comm, nip_smul_left, nip_comm]

private lemma opS_add {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (f g : W → ℝ) :
    opS G (fun u => f u + g u) = fun u => opS G f u + opS G g u := by
  funext u
  unfold opS
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => mul_add _ _ _

private lemma opS_sub {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (f g : W → ℝ) :
    opS G (fun u => f u - g u) = fun u => opS G f u - opS G g u := by
  funext u
  unfold opS
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => mul_sub _ _ _

private lemma opS_smul {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (c : ℝ) (f : W → ℝ) :
    opS G (fun u => c * f u) = fun u => c * opS G f u := by
  funext u
  unfold opS
  dsimp only
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

private lemma opW_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (f : W → ℝ) :
    opW G f = fun u => (1 / 2 : ℝ) * nip ones f + opS G f u := by
  funext u
  unfold opW opS nip ones tourK
  have h : ∑ v : W, tourM G u v * f v =
      (1 / 2 : ℝ) * ∑ v : W, 1 * f v + ∑ v : W, (tourM G u v - 1 / 2) * f v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h, add_div, mul_div_assoc']

private lemma opWT_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) (f : W → ℝ) :
    opWT G f = fun u => (1 / 2 : ℝ) * nip ones f - opS G f u := by
  funext u
  unfold opWT opS nip ones
  have h : ∑ v : W, tourM G v u * f v =
      (1 / 2 : ℝ) * ∑ v : W, 1 * f v - ∑ v : W, tourK G u v * f v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hM := tourM_add_symm G hG u v
    unfold tourK
    have hM' : tourM G v u = 1 - tourM G u v := by linarith
    rw [hM']
    ring
  rw [h, sub_div, mul_div_assoc']

private lemma nip_opS_skew {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament)
    (f g : W → ℝ) : nip f (opS G g) = -nip (opS G f) g := by
  unfold nip opS
  have h1 : ∑ u : W, f u * ((∑ v : W, tourK G u v * g v) / (Fintype.card W : ℝ)) =
      (∑ u : W, ∑ v : W, f u * tourK G u v * g v) / (Fintype.card W : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : ∑ u : W, ((∑ v : W, tourK G u v * f v) / (Fintype.card W : ℝ)) * g u =
      (∑ u : W, ∑ v : W, tourK G u v * f v * g u) / (Fintype.card W : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [h1, h2]
  have hsum_neg : ∑ u : W, ∑ v : W, f u * tourK G u v * g v =
      -(∑ u : W, ∑ v : W, tourK G u v * f v * g u) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [tourK_skew G hG u v]
    ring
  rw [hsum_neg]
  ring

private lemma nip_self_opS {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament)
    (f : W → ℝ) : nip f (opS G f) = 0 := by
  have h := nip_opS_skew G hG f f
  rw [nip_comm (opS G f) f] at h
  linarith

/-- Cauchy-Schwarz for `nip`: `⟨f, g⟩^2 ≤ ‖f‖^2 * ‖g‖^2`. -/
private lemma nip_sq_le {W : Type*} [Fintype W] [Nonempty W] (f g : W → ℝ) :
    nip f g ^ 2 ≤ nsq f * nsq g := by
  by_cases hg : nsq g = 0
  · have hzero : ∀ u : W, g u = 0 := by
      intro u
      have hsum : ∑ v : W, g v * g v = 0 := by
        unfold nsq nip at hg
        exact (div_eq_zero_iff.mp hg).resolve_right (ne_of_gt (cardW_pos (W := W)))
      have hmem : g u * g u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_self_nonneg (g v)).mp hsum u
          (Finset.mem_univ u)
      exact mul_self_eq_zero.mp hmem
    have hip0 : nip f g = 0 := by
      unfold nip
      simp [hzero]
    rw [hip0, hg]
    norm_num
  · have hg_pos : 0 < nsq g := lt_of_le_of_ne (nsq_nonneg g) (Ne.symm hg)
    let c := nip f g / nsq g
    have h0 : 0 ≤ nsq (fun u => f u - c * g u) := nsq_nonneg _
    have hexp : nsq (fun u => f u - c * g u) =
        nsq f - 2 * c * nip f g + c ^ 2 * nsq g := by
      unfold nsq
      rw [nip_sub_left, nip_sub_right, nip_sub_right, nip_smul_left, nip_smul_right,
        nip_smul_left, nip_smul_right, nip_comm g f]
      ring
    rw [hexp] at h0
    have hmul : 0 ≤ (nsq f - 2 * c * nip f g + c ^ 2 * nsq g) * nsq g :=
      mul_nonneg h0 (le_of_lt hg_pos)
    have hsimp : (nsq f - 2 * c * nip f g + c ^ 2 * nsq g) * nsq g =
        nsq f * nsq g - nip f g ^ 2 := by
      dsimp only [c]
      field_simp [ne_of_gt hg_pos]
      ring
    linarith

/-- Key operator norm bound for a skew-symmetric kernel bounded by `1/2`:
`‖opS f‖^2 ≤ (1/8) ‖f‖^2`. -/
private lemma nsq_opS_le {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) (f : W → ℝ) :
    nsq (opS G f) ≤ (1 / 8 : ℝ) * nsq f := by
  by_cases hsf : nsq (opS G f) = 0
  · rw [hsf]
    exact mul_nonneg (by norm_num) (nsq_nonneg f)
  · have hβ : 0 < nsq (opS G f) := lt_of_le_of_ne (nsq_nonneg _) (Ne.symm hsf)
    have hα : 0 < nsq f := by
      by_contra hle
      have hα0 : nsq f = 0 := le_antisymm (not_lt.mp hle) (nsq_nonneg f)
      have hf0 : ∀ u : W, f u = 0 := by
        intro u
        have hsum : ∑ v : W, f v * f v = 0 := by
          unfold nsq nip at hα0
          exact (div_eq_zero_iff.mp hα0).resolve_right (ne_of_gt (cardW_pos (W := W)))
        exact mul_self_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_self_nonneg (f v)).mp hsum u
            (Finset.mem_univ u))
      have hsf0 : opS G f = fun _ => 0 := by
        funext u; unfold opS; simp [hf0]
      have : nsq (opS G f) = 0 := by unfold nsq nip; simp [hsf0]
      exact hsf this
    set α := nsq f
    set β := nsq (opS G f)
    set γ := nsq (opS G (opS G f))
    have horth : nip f (opS G f) = 0 := nip_self_opS G hG f
    -- Row-wise Bessel inequality for the orthogonal pair `(f, opS G f)`.
    have hrow : ∀ u : W,
        opS G f u ^ 2 / α + opS G (opS G f) u ^ 2 / β ≤ (1 / 4 : ℝ) := by
      intro u
      let g : W → ℝ := fun v => tourK G u v
      have hgf : nip g f = opS G f u := rfl
      have hgsf : nip g (opS G f) = opS G (opS G f) u := rfl
      have hng : nsq g ≤ (1 / 4 : ℝ) := by
        unfold nsq nip g
        rw [div_le_iff₀ cardW_pos]
        calc ∑ v : W, tourK G u v * tourK G u v
            ≤ ∑ _v : W, (1 / 4 : ℝ) := by
              refine Finset.sum_le_sum fun v _ => ?_
              have := tourK_sq_le G u v
              nlinarith only [this]
          _ = (1 / 4 : ℝ) * (Fintype.card W : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      let p : W → ℝ := fun v =>
        g v - (nip g f / α) * f v - (nip g (opS G f) / β) * opS G f v
      have hp0 : 0 ≤ nsq p := nsq_nonneg p
      have hp_eq : nsq p = nsq g - nip g f ^ 2 / α - nip g (opS G f) ^ 2 / β := by
        have hsub : nsq p =
            nsq g - 2 * (nip g f / α) * nip g f - 2 * (nip g (opS G f) / β) * nip g (opS G f)
            + (nip g f / α) ^ 2 * α + (nip g (opS G f) / β) ^ 2 * β
            + 2 * (nip g f / α) * (nip g (opS G f) / β) * nip f (opS G f) := by
          unfold nsq p
          simp only [nip_sub_left, nip_sub_right, nip_smul_left, nip_smul_right]
          rw [nip_comm f g, nip_comm (opS G f) g, nip_comm (opS G f) f]
          dsimp only [α, β, nsq]
          ring
        rw [hsub, horth]
        field_simp [ne_of_gt hα, ne_of_gt hβ]
        ring
      rw [hp_eq, hgf, hgsf] at hp0
      linarith
    -- Average over `u : W`.
    have havg : β / α + γ / β ≤ (1 / 4 : ℝ) := by
      have hsum : (∑ u : W, (opS G f u ^ 2 / α + opS G (opS G f) u ^ 2 / β)) /
          (Fintype.card W : ℝ) ≤ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ cardW_pos]
        calc ∑ u : W, (opS G f u ^ 2 / α + opS G (opS G f) u ^ 2 / β)
            ≤ ∑ _u : W, (1 / 4 : ℝ) := Finset.sum_le_sum fun u _ => hrow u
          _ = (1 / 4 : ℝ) * (Fintype.card W : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have heq : (∑ u : W, (opS G f u ^ 2 / α + opS G (opS G f) u ^ 2 / β)) /
          (Fintype.card W : ℝ) = β / α + γ / β := by
        rw [Finset.sum_add_distrib, add_div, ← Finset.sum_div, ← Finset.sum_div]
        unfold β γ nsq nip
        have hs1 : ∑ u : W, opS G f u ^ 2 = ∑ u : W, opS G f u * opS G f u :=
          Finset.sum_congr rfl fun u _ => sq _
        have hs2 : ∑ u : W, opS G (opS G f) u ^ 2 =
            ∑ u : W, opS G (opS G f) u * opS G (opS G f) u :=
          Finset.sum_congr rfl fun u _ => sq _
        rw [hs1, hs2]
        ring
      linarith
    -- Cauchy-Schwarz: `β^2 = ⟨f, opS^2 f⟩^2 ≤ α * γ`.
    have hcs : β ^ 2 ≤ α * γ := by
      have h1 : nip f (opS G (opS G f)) = -β := by
        rw [nip_opS_skew G hG f (opS G f)]
        rfl
      have h2 := nip_sq_le f (opS G (opS G f))
      rw [h1, neg_sq] at h2
      exact h2
    have hratio : β / α ≤ γ / β := by
      rw [div_le_div_iff₀ hα hβ]
      nlinarith only [hcs]
    have h2 : 2 * (β / α) ≤ (1 / 4 : ℝ) := by linarith
    have h3 : β / α ≤ (1 / 8 : ℝ) := by linarith
    exact (div_le_iff₀ hα).mp h3

/-- Pointwise `[0, 1]` preservation by `opWT`. -/
private lemma opWT_mem_Icc {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj] {f : W → ℝ}
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) (u : W) :
    0 ≤ opWT G f u ∧ opWT G f u ≤ 1 := by
  unfold opWT
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (tourM_nonneg G v u) (hf0 v))
      (le_of_lt cardW_pos)
  · rw [div_le_one cardW_pos]
    calc ∑ v : W, tourM G v u * f v
        ≤ ∑ _v : W, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
            nlinarith only [tourM_nonneg G v u, tourM_le_one G v u, hf0 v, hf1 v]
      _ = (Fintype.card W : ℝ) := by simp

/-- Pure polynomial inequality closing the spider kernel bound. -/
private lemma spider234_poly_bound {a b c d : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha_le : a ≤ 1 / 8)
    (hc_le : c ≤ 1 / 8 * b) (hd_le : d ≤ 1 / 8 * c) :
    (1 / 4 - a) * (1 / 8 - a) * (1 / 16 - 3 / 4 * a + b) +
      (1 / 4 - a) * (-(1 / 8) * b + 1 / 32 * a + a * b - 1 / 4 * a ^ 2) +
      (1 / 8 - a) * (-c + 1 / 2 * b - 1 / 16 * a + a * b) +
      (1 / 16 - 3 / 4 * a + b) * (b - 1 / 8 * a - 1 / 2 * a ^ 2) +
      (1 / 4 * (c - 1 / 4 * b + 1 / 16 * a - 1 / 4 * a ^ 2) +
        (d - 1 / 4 * c - 1 / 16 * b + 1 / 64 * a - b ^ 2 + a * b - 3 / 16 * a ^ 2 +
          1 / 4 * a ^ 3)) ≤ (1 / 512 : ℝ) := by
  have hdiff : (1 / 512 : ℝ) -
      ((1 / 4 - a) * (1 / 8 - a) * (1 / 16 - 3 / 4 * a + b) +
        (1 / 4 - a) * (-(1 / 8) * b + 1 / 32 * a + a * b - 1 / 4 * a ^ 2) +
        (1 / 8 - a) * (-c + 1 / 2 * b - 1 / 16 * a + a * b) +
        (1 / 16 - 3 / 4 * a + b) * (b - 1 / 8 * a - 1 / 2 * a ^ 2) +
        (1 / 4 * (c - 1 / 4 * b + 1 / 16 * a - 1 / 4 * a ^ 2) +
          (d - 1 / 4 * c - 1 / 16 * b + 1 / 64 * a - b ^ 2 + a * b - 3 / 16 * a ^ 2 +
            1 / 4 * a ^ 3))) =
      ((1 / 8 : ℝ) * c - d) + a * ((3 / 128 : ℝ) - (1 / 8 : ℝ) * a - (1 / 8 : ℝ) * a ^ 2) +
        a * ((1 / 4 : ℝ) * b - c) + (3 / 2 : ℝ) * a ^ 2 * b := by
    ring
  have ht1 : 0 ≤ (1 / 8 : ℝ) * c - d := by linarith
  have ht2 : 0 ≤ a * ((3 / 128 : ℝ) - (1 / 8 : ℝ) * a - (1 / 8 : ℝ) * a ^ 2) := by
    refine mul_nonneg ha0 ?_
    nlinarith only [ha0, ha_le]
  have ht3 : 0 ≤ a * ((1 / 4 : ℝ) * b - c) := by
    refine mul_nonneg ha0 ?_
    linarith
  have ht4 : 0 ≤ (3 / 2 : ℝ) * a ^ 2 * b := by positivity
  linarith

/-- Gram matrix inner-product evaluations for the centered basis
`(s₁, s₂ + a·1, s₃, s₄ - b·1)`. -/
private lemma spider234_gram_eval {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) :
    let s₁ := opS G ones
    let s₂ := opS G s₁
    let s₃ := opS G s₂
    let s₄ := opS G s₃
    let a := nsq s₁
    let b := nsq s₂
    let c := nsq s₃
    let d := nsq s₄
    let x₁ := s₁
    let x₂ : W → ℝ := fun u => s₂ u + a * ones u
    let x₃ := s₃
    let x₄ : W → ℝ := fun u => s₄ u - b * ones u
    nip ones x₂ = 0 ∧ nip ones x₄ = 0 ∧
    ∀ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℝ,
      nip (fun u => p₁ * x₁ u + p₂ * x₂ u + p₃ * x₃ u + p₄ * x₄ u)
          (fun u => q₁ * x₁ u + q₂ * x₂ u + q₃ * x₃ u + q₄ * x₄ u) =
      p₁ * q₁ * a + p₂ * q₂ * (b - a ^ 2) + p₃ * q₃ * c + p₄ * q₄ * (d - b ^ 2)
      + (p₁ * q₃ + p₃ * q₁) * (-b) + (p₂ * q₄ + p₄ * q₂) * (-c + a * b) := by
  intro s₁ s₂ s₃ s₄ a b c d x₁ x₂ x₃ x₄
  have h1s1 : nip ones s₁ = 0 := nip_self_opS G hG ones
  have h1s2 : nip ones s₂ = -a := by
    change nip ones (opS G s₁) = -nsq s₁; rw [nip_opS_skew G hG ones s₁]; rfl
  have h1s3 : nip ones s₃ = 0 := by
    change nip ones (opS G s₂) = 0; rw [nip_opS_skew G hG ones s₂]
    change -nip s₁ (opS G s₁) = 0; rw [nip_self_opS G hG s₁, neg_zero]
  have h1s4 : nip ones s₄ = b := by
    change nip ones (opS G s₃) = nsq s₂; rw [nip_opS_skew G hG ones s₃]
    change -nip s₁ (opS G s₂) = nsq s₂; rw [nip_opS_skew G hG s₁ s₂, neg_neg]; rfl
  have hs1s2 : nip s₁ s₂ = 0 := nip_self_opS G hG s₁
  have hs1s3 : nip s₁ s₃ = -b := by
    change nip s₁ (opS G s₂) = -nsq s₂; rw [nip_opS_skew G hG s₁ s₂]; rfl
  have hs1s4 : nip s₁ s₄ = 0 := by
    change nip s₁ (opS G s₃) = 0; rw [nip_opS_skew G hG s₁ s₃]
    change -nip s₂ (opS G s₂) = 0; rw [nip_self_opS G hG s₂, neg_zero]
  have hs2s3 : nip s₂ s₃ = 0 := nip_self_opS G hG s₂
  have hs2s4 : nip s₂ s₄ = -c := by
    change nip s₂ (opS G s₃) = -nsq s₃; rw [nip_opS_skew G hG s₂ s₃]; rfl
  have hs3s4 : nip s₃ s₄ = 0 := nip_self_opS G hG s₃
  have h1x2 : nip ones x₂ = 0 := by
    rw [nip_add_right, nip_smul_right, h1s2, nip_ones_ones]; ring
  have h1x4 : nip ones x₄ = 0 := by
    rw [nip_sub_right, nip_smul_right, h1s4, nip_ones_ones]; ring
  have hx1x1 : nip x₁ x₁ = a := rfl
  have hx1x2 : nip x₁ x₂ = 0 := by
    rw [nip_add_right, nip_smul_right, hs1s2, nip_comm s₁ ones, h1s1]; ring
  have hx1x3 : nip x₁ x₃ = -b := hs1s3
  have hx1x4 : nip x₁ x₄ = 0 := by
    rw [nip_sub_right, nip_smul_right, hs1s4, nip_comm s₁ ones, h1s1]; ring
  have hx2x2 : nip x₂ x₂ = b - a ^ 2 := by
    change nip (fun u => s₂ u + a * ones u) (fun u => s₂ u + a * ones u) = b - a ^ 2
    rw [nip_add_left, nip_add_right, nip_add_right, nip_smul_left, nip_smul_right,
      nip_smul_left, nip_smul_right, nip_comm s₂ ones, h1s2, nip_ones_ones]
    change b + a * (-a) + (a * (-a) + a * (a * 1)) = b - a ^ 2
    ring
  have hx2x3 : nip x₂ x₃ = 0 := by
    rw [nip_add_left, nip_smul_left, hs2s3, h1s3]; ring
  have hx2x4 : nip x₂ x₄ = -c + a * b := by
    change nip (fun u => s₂ u + a * ones u) (fun u => s₄ u - b * ones u) = -c + a * b
    rw [nip_add_left, nip_sub_right, nip_sub_right, nip_smul_left, nip_smul_right,
      nip_smul_left, nip_smul_right, hs2s4, nip_comm s₂ ones, h1s2, h1s4, nip_ones_ones]
    ring
  have hx3x3 : nip x₃ x₃ = c := rfl
  have hx3x4 : nip x₃ x₄ = 0 := by
    rw [nip_sub_right, nip_smul_right, hs3s4, nip_comm s₃ ones, h1s3]; ring
  have hx4x4 : nip x₄ x₄ = d - b ^ 2 := by
    change nip (fun u => s₄ u - b * ones u) (fun u => s₄ u - b * ones u) = d - b ^ 2
    rw [nip_sub_left, nip_sub_right, nip_sub_right, nip_smul_left, nip_smul_right,
      nip_smul_left, nip_smul_right, nip_comm s₄ ones, h1s4, nip_ones_ones]
    change d - b * b - (b * b - b * (b * 1)) = d - b ^ 2
    ring
  refine ⟨h1x2, h1x4, fun p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ => ?_⟩
  simp only [nip_add_left, nip_add_right, nip_smul_left, nip_smul_right]
  rw [hx1x1, hx1x2, hx1x3, hx1x4, hx2x2, hx2x3, hx2x4, hx3x3, hx3x4, hx4x4,
    nip_comm x₂ x₁, nip_comm x₃ x₁, nip_comm x₄ x₁, nip_comm x₃ x₂, nip_comm x₄ x₂,
    nip_comm x₄ x₃, hx1x2, hx1x3, hx1x4, hx2x3, hx2x4, hx3x4]
  ring

/-- Core analytic inequality: `(1/N) ∑_x u₂(x) v₃(x) v₄(x) ≤ 1/512`. -/
private lemma spider234_kernel_bound {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) :
    (∑ x : W, opWT G (opWT G ones) x *
        opW G (opW G (opW G ones)) x *
        opW G (opW G (opW G (opW G ones))) x) / (Fintype.card W : ℝ) ≤ (1 / 512 : ℝ) := by
  let s₁ : W → ℝ := opS G ones
  let s₂ : W → ℝ := opS G s₁
  let s₃ : W → ℝ := opS G s₂
  let s₄ : W → ℝ := opS G s₃
  let a : ℝ := nsq s₁
  let b : ℝ := nsq s₂
  let c : ℝ := nsq s₃
  let d : ℝ := nsq s₄
  have ha0 : 0 ≤ a := nsq_nonneg s₁
  have hb0 : 0 ≤ b := nsq_nonneg s₂
  have ha_le : a ≤ (1 / 8 : ℝ) := by
    have := nsq_opS_le G hG ones
    change a ≤ (1 / 8 : ℝ) * nip ones ones at this
    rw [nip_ones_ones, mul_one] at this
    exact this
  have hc_le : c ≤ (1 / 8 : ℝ) * b := nsq_opS_le G hG s₂
  have hd_le : d ≤ (1 / 8 : ℝ) * c := nsq_opS_le G hG s₃
  have h1s1 : nip ones s₁ = 0 := nip_self_opS G hG ones
  have h1s2 : nip ones s₂ = -a := by
    change nip ones (opS G s₁) = -nsq s₁; rw [nip_opS_skew G hG ones s₁]; rfl
  have h1s3 : nip ones s₃ = 0 := by
    change nip ones (opS G s₂) = 0; rw [nip_opS_skew G hG ones s₂]
    change -nip s₁ (opS G s₁) = 0; rw [nip_self_opS G hG s₁, neg_zero]
  -- Explicit formulas for `u₁, u₂, v₁, v₂, v₃, v₄`.
  let u₁ : W → ℝ := opWT G ones
  let u₂ : W → ℝ := opWT G u₁
  let v₁ : W → ℝ := opW G ones
  let v₂ : W → ℝ := opW G v₁
  let v₃ : W → ℝ := opW G v₂
  let v₄ : W → ℝ := opW G v₃
  have hu1 : u₁ = fun x => (1 / 2 : ℝ) * ones x - s₁ x := by
    change opWT G ones = _; rw [opWT_eq G hG ones, nip_ones_ones]; funext x; simp [ones, s₁]
  have hmu_u1 : nip ones u₁ = (1 / 2 : ℝ) := by
    rw [hu1, nip_sub_right, nip_smul_right, nip_ones_ones, h1s1]; ring
  have hu2 : u₂ = fun x => (1 / 4 : ℝ) * ones x - (1 / 2 : ℝ) * s₁ x + s₂ x := by
    change opWT G u₁ = _; rw [opWT_eq G hG u₁, hmu_u1, hu1, opS_sub, opS_smul]
    funext x
    change (1 / 2 : ℝ) * (1 / 2 : ℝ) - ((1 / 2 : ℝ) * s₁ x - s₂ x) =
      (1 / 4 : ℝ) * 1 - (1 / 2 : ℝ) * s₁ x + s₂ x
    ring
  have hv1 : v₁ = fun x => (1 / 2 : ℝ) * ones x + s₁ x := by
    change opW G ones = _; rw [opW_eq G ones, nip_ones_ones]; funext x; simp [ones, s₁]
  have hmu_v1 : nip ones v₁ = (1 / 2 : ℝ) := by
    rw [hv1, nip_add_right, nip_smul_right, nip_ones_ones, h1s1]; ring
  have hv2 : v₂ = fun x => (1 / 4 : ℝ) * ones x + (1 / 2 : ℝ) * s₁ x + s₂ x := by
    change opW G v₁ = _; rw [opW_eq G v₁, hmu_v1, hv1, opS_add, opS_smul]
    funext x
    change (1 / 2 : ℝ) * (1 / 2 : ℝ) + ((1 / 2 : ℝ) * s₁ x + s₂ x) =
      (1 / 4 : ℝ) * 1 + (1 / 2 : ℝ) * s₁ x + s₂ x
    ring
  have hmu_v2 : nip ones v₂ = (1 / 4 : ℝ) - a := by
    rw [hv2, nip_add_right, nip_add_right, nip_smul_right, nip_smul_right,
      nip_ones_ones, h1s1, h1s2]
    ring
  have hv3 : v₃ = fun x => ((1 / 8 : ℝ) - a / 2) * ones x + (1 / 4 : ℝ) * s₁ x +
      (1 / 2 : ℝ) * s₂ x + s₃ x := by
    change opW G v₂ = _; rw [opW_eq G v₂, hmu_v2, hv2, opS_add, opS_add, opS_smul, opS_smul]
    funext x
    change (1 / 2 : ℝ) * (1 / 4 - a) + ((1 / 4 : ℝ) * s₁ x + (1 / 2 : ℝ) * s₂ x + s₃ x) =
      ((1 / 8 : ℝ) - a / 2) * 1 + (1 / 4 : ℝ) * s₁ x + (1 / 2 : ℝ) * s₂ x + s₃ x
    ring
  have hmu_v3 : nip ones v₃ = (1 / 8 : ℝ) - a := by
    rw [hv3, nip_add_right, nip_add_right, nip_add_right, nip_smul_right, nip_smul_right,
      nip_smul_right, nip_ones_ones, h1s1, h1s2, h1s3]
    ring
  have hv4 : v₄ = fun x => ((1 / 16 : ℝ) - a / 2) * ones x + ((1 / 8 : ℝ) - a / 2) * s₁ x +
      (1 / 4 : ℝ) * s₂ x + (1 / 2 : ℝ) * s₃ x + s₄ x := by
    change opW G v₃ = _
    rw [opW_eq G v₃, hmu_v3, hv3, opS_add, opS_add, opS_add, opS_smul, opS_smul, opS_smul]
    funext x
    change (1 / 2 : ℝ) * (1 / 8 - a) +
        (((1 / 8 : ℝ) - a / 2) * s₁ x + (1 / 4 : ℝ) * s₂ x + (1 / 2 : ℝ) * s₃ x + s₄ x) =
      ((1 / 16 : ℝ) - a / 2) * 1 + ((1 / 8 : ℝ) - a / 2) * s₁ x +
        (1 / 4 : ℝ) * s₂ x + (1 / 2 : ℝ) * s₃ x + s₄ x
    ring
  -- Centered vectors `e₁, e₂, e₃`.
  let μ₂ : ℝ := (1 / 4 : ℝ) - a
  let μ₃ : ℝ := (1 / 8 : ℝ) - a
  let μ₄ : ℝ := (1 / 16 : ℝ) - (3 / 4 : ℝ) * a + b
  let x₁ : W → ℝ := s₁
  let x₂ : W → ℝ := fun u => s₂ u + a * ones u
  let x₃ : W → ℝ := s₃
  let x₄ : W → ℝ := fun u => s₄ u - b * ones u
  let e₁ : W → ℝ := fun u => u₂ u - μ₂
  let e₂ : W → ℝ := fun u => v₃ u - μ₃
  let e₃ : W → ℝ := fun u => v₄ u - μ₄
  have ⟨h1x2, h1x4, hgram⟩ := spider234_gram_eval G hG
  have he1_eq : e₁ = fun u => -(1 / 2 : ℝ) * x₁ u + 1 * x₂ u + 0 * x₃ u + 0 * x₄ u := by
    funext u; simp only [e₁, hu2, μ₂, x₁, x₂, ones]; ring
  have he2_eq : e₂ = fun u => (1 / 4 : ℝ) * x₁ u + (1 / 2 : ℝ) * x₂ u + 1 * x₃ u + 0 * x₄ u := by
    funext u; simp only [e₂, hv3, μ₃, x₁, x₂, x₃, ones]; ring
  have he3_eq : e₃ = fun u => ((1 / 8 : ℝ) - a / 2) * x₁ u + (1 / 4 : ℝ) * x₂ u +
      (1 / 2 : ℝ) * x₃ u + 1 * x₄ u := by
    funext u; simp only [e₃, hv4, μ₄, x₁, x₂, x₃, x₄, ones]; ring
  have h1e1 : nip ones e₁ = 0 := by
    rw [he1_eq, nip_add_right, nip_add_right, nip_add_right, nip_smul_right, nip_smul_right,
      nip_smul_right, nip_smul_right, h1s1, h1x2, h1s3, h1x4]
    ring
  have h1e2 : nip ones e₂ = 0 := by
    rw [he2_eq, nip_add_right, nip_add_right, nip_add_right, nip_smul_right, nip_smul_right,
      nip_smul_right, nip_smul_right, h1s1, h1x2, h1s3, h1x4]
    ring
  have h1e3 : nip ones e₃ = 0 := by
    rw [he3_eq, nip_add_right, nip_add_right, nip_add_right, nip_smul_right, nip_smul_right,
      nip_smul_right, nip_smul_right, h1s1, h1x2, h1s3, h1x4]
    ring
  have hip12 : nip e₁ e₂ = b - (1 / 8 : ℝ) * a - (1 / 2 : ℝ) * a ^ 2 := by
    rw [he1_eq, he2_eq, hgram]; ring
  have hip13 : nip e₁ e₃ = -c + (1 / 2 : ℝ) * b - (1 / 16 : ℝ) * a + a * b := by
    rw [he1_eq, he3_eq, hgram]; ring
  have hip23 : nip e₂ e₃ = -(1 / 8 : ℝ) * b + (1 / 32 : ℝ) * a + a * b - (1 / 4 : ℝ) * a ^ 2 := by
    rw [he2_eq, he3_eq, hgram]; ring
  have hn2sq : nsq e₂ = c - (1 / 4 : ℝ) * b + (1 / 16 : ℝ) * a - (1 / 4 : ℝ) * a ^ 2 := by
    change nip e₂ e₂ = _; rw [he2_eq, hgram]; ring
  have hn3sq : nsq e₃ = d - (1 / 4 : ℝ) * c - (1 / 16 : ℝ) * b + (1 / 64 : ℝ) * a - b ^ 2 +
      a * b - (3 / 16 : ℝ) * a ^ 2 + (1 / 4 : ℝ) * a ^ 3 := by
    change nip e₃ e₃ = _; rw [he3_eq, hgram]; ring
  -- Pointwise bound `-1 ≤ e₁(x) ≤ 1` from `u₂(x) ∈ [0, 1]` and `μ₂ ∈ [0, 1]`.
  have he1_bd : ∀ x : W, -1 ≤ e₁ x ∧ e₁ x ≤ 1 := by
    intro x
    have hu1_bd : ∀ y : W, 0 ≤ u₁ y ∧ u₁ y ≤ 1 := fun y =>
      opWT_mem_Icc G (fun _ => by norm_num [ones]) (fun _ => by norm_num [ones]) y
    have hu2_bd := opWT_mem_Icc G (fun y => (hu1_bd y).1) (fun y => (hu1_bd y).2) x
    change 0 ≤ u₂ x ∧ u₂ x ≤ 1 at hu2_bd
    dsimp only [e₁, μ₂]
    constructor <;> linarith
  -- Expand `(1/N) ∑_x u₂(x) v₃(x) v₄(x)`.
  have hexpand : (∑ x : W, u₂ x * v₃ x * v₄ x) / (Fintype.card W : ℝ) =
      μ₂ * μ₃ * μ₄ + μ₂ * nip e₂ e₃ + μ₃ * nip e₁ e₃ + μ₄ * nip e₁ e₂ +
        (∑ x : W, e₁ x * e₂ x * e₃ x) / (Fintype.card W : ℝ) := by
    let C0 : ℝ := μ₂ * μ₃ * μ₄
    have hpt : ∀ x : W, u₂ x * v₃ x * v₄ x =
        C0 + μ₂ * μ₃ * (ones x * e₃ x) + μ₂ * μ₄ * (ones x * e₂ x) +
        μ₃ * μ₄ * (ones x * e₁ x) + μ₂ * (e₂ x * e₃ x) + μ₃ * (e₁ x * e₃ x) +
        μ₄ * (e₁ x * e₂ x) + e₁ x * e₂ x * e₃ x := by
      intro x
      have h1 : u₂ x = μ₂ + e₁ x := by dsimp only [e₁]; ring
      have h2 : v₃ x = μ₃ + e₂ x := by dsimp only [e₂]; ring
      have h3 : v₄ x = μ₄ + e₃ x := by dsimp only [e₃]; ring
      rw [h1, h2, h3]
      simp only [C0, ones]
      ring
    have hc : (∑ _x : W, C0) / (Fintype.card W : ℝ) = C0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (ne_of_gt (cardW_pos (W := W)))]
    have hsum : (∑ x : W, u₂ x * v₃ x * v₄ x) / (Fintype.card W : ℝ) =
        C0 + μ₂ * μ₃ * nip ones e₃ + μ₂ * μ₄ * nip ones e₂ +
        μ₃ * μ₄ * nip ones e₁ + μ₂ * nip e₂ e₃ + μ₃ * nip e₁ e₃ +
        μ₄ * nip e₁ e₂ + (∑ x : W, e₁ x * e₂ x * e₃ x) / (Fintype.card W : ℝ) := by
      simp_rw [hpt, Finset.sum_add_distrib, add_div]
      rw [hc]
      simp_rw [← Finset.mul_sum, mul_div_assoc]
      rfl
    rw [hsum, h1e1, h1e2, h1e3]
    dsimp only [C0]
    ring
  -- Bound the cubic error term by `(1/4) nsq e₂ + nsq e₃`.
  have hcubic : (∑ x : W, e₁ x * e₂ x * e₃ x) / (Fintype.card W : ℝ) ≤
      (1 / 4 : ℝ) * nsq e₂ + nsq e₃ := by
    have hpt : ∀ x : W, e₁ x * e₂ x * e₃ x ≤ (1 / 4 : ℝ) * (e₂ x * e₂ x) + e₃ x * e₃ x := by
      intro x
      have ⟨hlo, hhi⟩ := he1_bd x
      have h1sq : 0 ≤ 1 - e₁ x ^ 2 := by nlinarith only [hlo, hhi]
      nlinarith only [sq_nonneg (e₂ x / 2 - e₁ x * e₃ x), mul_nonneg h1sq (sq_nonneg (e₃ x))]
    calc (∑ x : W, e₁ x * e₂ x * e₃ x) / (Fintype.card W : ℝ)
        ≤ (∑ x : W, ((1 / 4 : ℝ) * (e₂ x * e₂ x) + e₃ x * e₃ x)) / (Fintype.card W : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) (le_of_lt cardW_pos)
      _ = (1 / 4 : ℝ) * nsq e₂ + nsq e₃ := by
          rw [Finset.sum_add_distrib, add_div, ← Finset.mul_sum, mul_div_assoc]
          rfl
  have hpoly : μ₂ * μ₃ * μ₄ + μ₂ * nip e₂ e₃ + μ₃ * nip e₁ e₃ + μ₄ * nip e₁ e₂ +
      ((1 / 4 : ℝ) * nsq e₂ + nsq e₃) ≤ (1 / 512 : ℝ) := by
    rw [hip12, hip13, hip23, hn2sq, hn3sq]
    exact spider234_poly_bound ha0 hb0 ha_le hc_le hd_le
  change (∑ x : W, u₂ x * v₃ x * v₄ x) / (Fintype.card W : ℝ) ≤ (1 / 512 : ℝ)
  linarith

/-! ### Part 4: Connecting `Digraph.homCount spiderDigraph G` to the kernel sum -/

private noncomputable def adjInd {W : Type*} (G : Digraph W) [DecidableRel G.Adj]
    (u v : W) : ℝ :=
  if G.Adj u v then 1 else 0

private lemma adjInd_nonneg {W : Type*} (G : Digraph W) [DecidableRel G.Adj] (u v : W) :
    0 ≤ adjInd G u v := by
  unfold adjInd; split_ifs <;> norm_num

private lemma adjInd_le_tourM {W : Type*} [DecidableEq W] (G : Digraph W) [DecidableRel G.Adj]
    (u v : W) : adjInd G u v ≤ tourM G u v := by
  unfold adjInd tourM
  split_ifs <;> norm_num

/-- Homomorphism count of `spiderDigraph` into `G` equals the sum over the center vertex of
the product of the three path counts. -/
private lemma homCount_spiderDigraph_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] :
    (Digraph.homCount spiderDigraph G : ℝ) =
      ∑ x : W,
        (∑ a₁ : W, ∑ a₂ : W, adjInd G a₂ a₁ * adjInd G a₁ x) *
        (∑ b₁ : W, ∑ b₂ : W, ∑ b₃ : W, adjInd G x b₁ * adjInd G b₁ b₂ * adjInd G b₂ b₃) *
        (∑ d₁ : W, ∑ d₂ : W, ∑ d₃ : W, ∑ d₄ : W,
          adjInd G x d₁ * adjInd G d₁ d₂ * adjInd G d₂ d₃ * adjInd G d₃ d₄) := by
  let SIn2 (x : W) := { p : W × W // G.Adj p.2 p.1 ∧ G.Adj p.1 x }
  let SOut3 (x : W) := { q : W × W × W // G.Adj x q.1 ∧ G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2 }
  let SOut4 (x : W) :=
    { r : W × W × W × W //
      G.Adj x r.1 ∧ G.Adj r.1 r.2.1 ∧ G.Adj r.2.1 r.2.2.1 ∧ G.Adj r.2.2.1 r.2.2.2 }
  let eHom : (spiderDigraph →g G) ≃ Σ x : W, SIn2 x × SOut3 x × SOut4 x :=
    { toFun := fun f =>
        ⟨f 0,
          ⟨(f 1, f 2), f.map_adj' (by decide : spiderDigraph.Adj 2 1),
            f.map_adj' (by decide : spiderDigraph.Adj 1 0)⟩,
          ⟨(f 3, f 4, f 5), f.map_adj' (by decide : spiderDigraph.Adj 0 3),
            f.map_adj' (by decide : spiderDigraph.Adj 3 4),
            f.map_adj' (by decide : spiderDigraph.Adj 4 5)⟩,
          ⟨(f 6, f 7, f 8, f 9), f.map_adj' (by decide : spiderDigraph.Adj 0 6),
            f.map_adj' (by decide : spiderDigraph.Adj 6 7),
            f.map_adj' (by decide : spiderDigraph.Adj 7 8),
            f.map_adj' (by decide : spiderDigraph.Adj 8 9)⟩⟩
      invFun := fun ⟨x, ⟨(a₁, a₂), ha⟩, ⟨(b₁, b₂, b₃), hb⟩, ⟨(d₁, d₂, d₃, d₄), hd⟩⟩ =>
        ⟨fun i => match i.1 with
          | 0 => x | 1 => a₁ | 2 => a₂
          | 3 => b₁ | 4 => b₂ | 5 => b₃
          | 6 => d₁ | 7 => d₂ | 8 => d₃ | _ => d₄,
          fun {i j} hij => by
            change spiderDirRel i j = true at hij
            rw [spiderDirRel_iff] at hij
            rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ha.1
            · exact ha.2
            · exact hb.1
            · exact hb.2.1
            · exact hb.2.2
            · exact hd.1
            · exact hd.2.1
            · exact hd.2.2.1
            · exact hd.2.2.2⟩
      left_inv := fun f => by
        cases f with
        | mk fn hfn =>
          dsimp only
          congr 1
          funext i
          fin_cases i <;> rfl
      right_inv := fun ⟨x, ⟨(a₁, a₂), ha⟩, ⟨(b₁, b₂, b₃), hb⟩, ⟨(d₁, d₂, d₃, d₄), hd⟩⟩ => rfl }
  have hcard : (Digraph.homCount spiderDigraph G : ℝ) =
      ∑ x : W, (Fintype.card (SIn2 x) : ℝ) *
        (Fintype.card (SOut3 x) : ℝ) * (Fintype.card (SOut4 x) : ℝ) := by
    unfold Digraph.homCount
    rw [Fintype.card_congr eHom, Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  rw [hcard]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hc1 : (Fintype.card (SIn2 x) : ℝ) =
      ∑ a₁ : W, ∑ a₂ : W, adjInd G a₂ a₁ * adjInd G a₁ x := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    unfold adjInd
    by_cases h1 : G.Adj a₂ a₁ <;> by_cases h2 : G.Adj a₁ x <;> simp [h1, h2]
  have hc2 : (Fintype.card (SOut3 x) : ℝ) =
      ∑ b₁ : W, ∑ b₂ : W, ∑ b₃ : W, adjInd G x b₁ * adjInd G b₁ b₂ * adjInd G b₂ b₃ := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₃ _ => ?_
    unfold adjInd
    by_cases h1 : G.Adj x b₁ <;> by_cases h2 : G.Adj b₁ b₂ <;> by_cases h3 : G.Adj b₂ b₃ <;>
      simp [h1, h2, h3]
  have hc3 : (Fintype.card (SOut4 x) : ℝ) =
      ∑ d₁ : W, ∑ d₂ : W, ∑ d₃ : W, ∑ d₄ : W,
        adjInd G x d₁ * adjInd G d₁ d₂ * adjInd G d₂ d₃ * adjInd G d₃ d₄ := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d₃ _ => Finset.sum_congr rfl fun d₄ _ => ?_
    unfold adjInd
    by_cases h1 : G.Adj x d₁ <;> by_cases h2 : G.Adj d₁ d₂ <;>
      by_cases h3 : G.Adj d₂ d₃ <;> by_cases h4 : G.Adj d₃ d₄ <;>
      simp [h1, h2, h3, h4]
  rw [hc1, hc2, hc3]

/-- Main bound for `spiderDigraph` on `Fin 10`: `homCount spiderDigraph G ≤ (1/2)^9 * |W|^10`. -/
private lemma homCount_spiderDigraph_le {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) :
    (Digraph.homCount spiderDigraph G : ℝ) ≤ (1 / 2 : ℝ) ^ 9 * (Fintype.card W : ℝ) ^ 10 := by
  set N : ℝ := (Fintype.card W : ℝ)
  have hN : 0 < N := cardW_pos
  have hNne : N ≠ 0 := ne_of_gt hN
  have hterm : ∀ x : W,
      (∑ a₁ : W, ∑ a₂ : W, adjInd G a₂ a₁ * adjInd G a₁ x) *
      (∑ b₁ : W, ∑ b₂ : W, ∑ b₃ : W, adjInd G x b₁ * adjInd G b₁ b₂ * adjInd G b₂ b₃) *
      (∑ d₁ : W, ∑ d₂ : W, ∑ d₃ : W, ∑ d₄ : W,
        adjInd G x d₁ * adjInd G d₁ d₂ * adjInd G d₂ d₃ * adjInd G d₃ d₄) ≤
      (N ^ 2 * opWT G (opWT G ones) x) *
      (N ^ 3 * opW G (opW G (opW G ones)) x) *
      (N ^ 4 * opW G (opW G (opW G (opW G ones))) x) := by
    intro x
    have h1_nn : 0 ≤ ∑ a₁ : W, ∑ a₂ : W, adjInd G a₂ a₁ * adjInd G a₁ x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (adjInd_nonneg G _ _) (adjInd_nonneg G _ _)
    have h2_nn : 0 ≤ ∑ b₁ : W, ∑ b₂ : W, ∑ b₃ : W,
        adjInd G x b₁ * adjInd G b₁ b₂ * adjInd G b₂ b₃ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (adjInd_nonneg G _ _) (adjInd_nonneg G _ _)) (adjInd_nonneg G _ _)
    have h3_nn : 0 ≤ ∑ d₁ : W, ∑ d₂ : W, ∑ d₃ : W, ∑ d₄ : W,
        adjInd G x d₁ * adjInd G d₁ d₂ * adjInd G d₂ d₃ * adjInd G d₃ d₄ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (adjInd_nonneg G _ _) (adjInd_nonneg G _ _))
            (adjInd_nonneg G _ _)) (adjInd_nonneg G _ _)
    have hb1 : ∑ a₁ : W, ∑ a₂ : W, adjInd G a₂ a₁ * adjInd G a₁ x ≤
        N ^ 2 * opWT G (opWT G ones) x := by
      have heq : N ^ 2 * opWT G (opWT G ones) x =
          ∑ a₁ : W, ∑ a₂ : W, tourM G a₂ a₁ * tourM G a₁ x := by
        unfold opWT ones
        simp only [mul_one]
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [← mul_assoc, mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        dsimp only [N]
        field_simp [hNne]
      rw [heq]
      refine Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => ?_
      exact mul_le_mul (adjInd_le_tourM G _ _) (adjInd_le_tourM G _ _)
        (adjInd_nonneg G _ _) (tourM_nonneg G _ _)
    have hb2 : ∑ b₁ : W, ∑ b₂ : W, ∑ b₃ : W, adjInd G x b₁ * adjInd G b₁ b₂ * adjInd G b₂ b₃ ≤
        N ^ 3 * opW G (opW G (opW G ones)) x := by
      have heq : N ^ 3 * opW G (opW G (opW G ones)) x =
          ∑ b₁ : W, ∑ b₂ : W, ∑ b₃ : W, tourM G x b₁ * tourM G b₁ b₂ * tourM G b₂ b₃ := by
        unfold opW ones
        simp only [mul_one]
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [← mul_assoc, mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [← mul_assoc, mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_div,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun b₃ _ => ?_
        dsimp only [N]
        field_simp [hNne]
      rw [heq]
      refine Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ =>
        Finset.sum_le_sum fun b₃ _ => ?_
      exact mul_le_mul
        (mul_le_mul (adjInd_le_tourM G _ _) (adjInd_le_tourM G _ _)
          (adjInd_nonneg G _ _) (tourM_nonneg G _ _))
        (adjInd_le_tourM G _ _) (adjInd_nonneg G _ _)
        (mul_nonneg (tourM_nonneg G _ _) (tourM_nonneg G _ _))
    have hb3 : ∑ d₁ : W, ∑ d₂ : W, ∑ d₃ : W, ∑ d₄ : W,
          adjInd G x d₁ * adjInd G d₁ d₂ * adjInd G d₂ d₃ * adjInd G d₃ d₄ ≤
        N ^ 4 * opW G (opW G (opW G (opW G ones))) x := by
      have heq : N ^ 4 * opW G (opW G (opW G (opW G ones))) x =
          ∑ d₁ : W, ∑ d₂ : W, ∑ d₃ : W, ∑ d₄ : W,
            tourM G x d₁ * tourM G d₁ d₂ * tourM G d₂ d₃ * tourM G d₃ d₄ := by
        unfold opW ones
        simp only [mul_one]
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [← mul_assoc, mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        rw [← mul_assoc, mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_div,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun d₃ _ => ?_
        rw [← mul_assoc, mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_div,
          Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun d₄ _ => ?_
        dsimp only [N]
        field_simp [hNne]
      rw [heq]
      refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ =>
        Finset.sum_le_sum fun d₃ _ => Finset.sum_le_sum fun d₄ _ => ?_
      have h12 := mul_le_mul (adjInd_le_tourM G x d₁) (adjInd_le_tourM G d₁ d₂)
        (adjInd_nonneg G _ _) (tourM_nonneg G _ _)
      have h123 := mul_le_mul h12 (adjInd_le_tourM G d₂ d₃) (adjInd_nonneg G _ _)
        (mul_nonneg (tourM_nonneg G _ _) (tourM_nonneg G _ _))
      exact mul_le_mul h123 (adjInd_le_tourM G d₃ d₄) (adjInd_nonneg G _ _)
        (mul_nonneg (mul_nonneg (tourM_nonneg G _ _) (tourM_nonneg G _ _)) (tourM_nonneg G _ _))
    exact mul_le_mul (mul_le_mul hb1 hb2 h2_nn (le_trans h1_nn hb1)) hb3 h3_nn
      (mul_nonneg (le_trans h1_nn hb1) (le_trans h2_nn hb2))
  have hker := spider234_kernel_bound G hG
  calc (Digraph.homCount spiderDigraph G : ℝ)
      ≤ ∑ x : W,
          (N ^ 2 * opWT G (opWT G ones) x) *
          (N ^ 3 * opW G (opW G (opW G ones)) x) *
          (N ^ 4 * opW G (opW G (opW G (opW G ones))) x) := by
            rw [homCount_spiderDigraph_eq]
            exact Finset.sum_le_sum fun x _ => hterm x
    _ = N ^ 10 * ((∑ x : W,
          opWT G (opWT G ones) x *
          opW G (opW G (opW G ones)) x *
          opW G (opW G (opW G (opW G ones))) x) / N) := by
            rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            field_simp [hNne]
    _ ≤ N ^ 10 * (1 / 512 : ℝ) :=
          mul_le_mul_of_nonneg_left hker (pow_nonneg (le_of_lt hN) 10)
    _ = (1 / 2 : ℝ) ^ 9 * N ^ 10 := by ring

end TournamentBound

end Spider234Proof

open scoped Classical in
/--
**TAS Trees Conjecture: The $(2,3,4)$-spider tree (Solved case).**

The $(2,3,4)$-spider tree satisfies the Tournament Anti-Sidorenko Trees Conjecture.

*Reference:*
* [ArXiv 2605.14138](https://arxiv.org/abs/2605.14138)
-/
theorem tournament_anti_sidorenko_spider234 {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hSpider : IsSpider234 T) :
    ∃ (D : Digraph V),
      D.IsOrientation T ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
        (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament →
        Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  obtain ⟨e, he⟩ := spider234_exists_iso T hSpider
  let D : Digraph V := { Adj := fun u v => spiderDigraph.Adj (e.symm u) (e.symm v) }
  have hD_orient : D.IsOrientation T := by
    have hsp := spiderDigraph_isOrientation
    constructor
    · intro u v huv
      have h1 := hsp.1 (e.symm u) (e.symm v) huv
      have h2 := (he (e.symm u) (e.symm v)).mpr h1
      simpa using h2
    · intro u v huv
      have h1 : spiderGraph.Adj (e.symm u) (e.symm v) := by
        rw [← he (e.symm u) (e.symm v)]
        simpa using huv
      exact hsp.2 (e.symm u) (e.symm v) h1
  refine ⟨D, hD_orient, ?_⟩
  intro W _ _ _ G _ hG
  let eHom : (D →g G) ≃ (spiderDigraph →g G) :=
    { toFun := fun f =>
        ⟨fun i => f (e i), fun {i j} hij => by
          apply f.map_adj'
          change spiderDigraph.Adj (e.symm (e i)) (e.symm (e j))
          simpa using hij⟩
      invFun := fun g =>
        ⟨fun u => g (e.symm u), fun {u v} huv => g.map_adj' huv⟩
      left_inv := fun f => by
        cases f with
        | mk fn hfn =>
          dsimp only; congr 1; funext u; simp
      right_inv := fun g => by
        cases g with
        | mk gn hgn =>
          dsimp only; congr 1; funext i; simp }
  have hVcard : Fintype.card V = 10 := hSpider.2.1
  have hedge : T.edgeFinset.card = 9 := by
    have h := hSpider.1.card_edgeFinset
    omega
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := W)
  unfold Digraph.homDensity Digraph.homCount
  rw [Fintype.card_congr eHom, hVcard, hedge, div_le_iff₀ (pow_pos hW_pos 10)]
  exact homCount_spiderDigraph_le G hG

end SidorenkoConjecture
