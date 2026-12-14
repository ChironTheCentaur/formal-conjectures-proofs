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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The Alon–Saks–Seymour conjecture (disproved) and Huang–Sudakov polynomial separation

Proves both:
* `AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.huang_sudakov`:
  there exists $c > 0$ such that for every $k \in \mathbb{N}$ there is a finite graph $G$ with
  $\operatorname{bp}(G) \le k$ and $\chi(G) \ge c \cdot k^{6/5}$.
* `AlonSaksSeymourConjecture.alon_saks_seymour_conjecture`:
  the Alon–Saks–Seymour conjecture $\chi(G) \le \operatorname{bp}(G) + 1$ is false.

## Proof outline

We construct an explicit family of graphs $G_n$ on vertex set $V_n = (\operatorname{Fin} 6 \to
\operatorname{Fin} n)$ (with $|V_n| = n^6$) yielding $\operatorname{bp}(G_n) \le 112\,n^4$ and
$\chi(G_n) \ge n^5 / 7$, giving an $\Omega(k^{5/4})$ separation (stronger than $k^{6/5}$):

1. **Octahedron antichain in $Q_6$:** Let $Z \subseteq \{0, 1\}^6 \setminus \{0^6, 1^6\}$ be the
   7-element antichain consisting of the 4 weight-3 patterns
   `111000, 100110, 010101, 001011` and the 3 complementary weight-2 pairs
   `100001, 010010, 001100`. Define $G_n$ by declaring $u \sim v$ iff the coordinate-equality
   pattern $\operatorname{eq}(u, v) \in \{0, 1\}^6$ lies outside $\{1^6\} \cup Z$.
2. **Explicit biclique partition ($\operatorname{bp}(G_n) \le 112\,n^4$):** The complement
   $Q_6 \setminus (\{1^6\} \cup Z)$ (56 points) partitions into 14 pairwise disjoint 2-dimensional
   subcubes, each fixing 4 coordinates (at least one `0`) and leaving 2 coordinates free. Each
   2-subcube decomposes into at most $8\,n^4$ pairwise edge-disjoint bicliques indexed by the
   values on the 4 fixed coordinates and the relative ordering signs on the non-first `0`
   coordinates.
3. **Chromatic number bound ($\chi(G_n) \ge n^5 / 7$):** For any nonempty independent set
   $I \subseteq V_n$ and anchor $u_0 \in I$, every $v \in I \setminus \{u_0\}$ has
   $\operatorname{eq}(u_0, v) = z \in Z$. Within each bucket $B_z$, any two distinct $v, v' \in B_z$
   satisfy $z \le \operatorname{eq}(v, v') \in Z$, hence $\operatorname{eq}(v, v') = z$ because $Z$
   is an antichain. Projecting onto a zero coordinate of $z$ is therefore injective on $B_z$,
   giving $|B_z| \le n - 1$ and $|I| \le 1 + 7(n - 1) \le 7n$. Thus any proper $m$-coloring
   satisfies $n^6 = |V_n| \le 7n \cdot m$, i.e., $n^5 \le 7\,\chi(G_n)$.
4. **Asymptotic conclusion:** Choosing $n$ maximal with $112\,n^4 \le k$ for $k \ge 112$ (and
   $G = \bot$ on $\operatorname{Fin} 1$ for $k < 112$) yields $\operatorname{bp}(G) \le k$ and
   $c\,k^{6/5} \le \chi(G)$ for $c = (7 \cdot 1792^2)^{-1}$. The disproof of the
   Alon–Saks–Seymour conjecture follows immediately for sufficiently large $k$.
-/

@[expose] public section

open SimpleGraph Finset

namespace AlonSaksSeymourConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership of the (unordered) pair `u, v` in the biclique with sides `A` and `B`. -/
def InBiclique (A B : Finset V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- A family of `k` bicliques with sides `A i`, `B i` is a **biclique partition** of `G` if the
sides are disjoint and every edge of `G` lies in exactly one of the bicliques (and every
biclique pair is an edge of `G`). -/
structure IsBicliquePartition (G : SimpleGraph V) (k : ℕ) (A B : Fin k → Finset V) : Prop where
  disjoint : ∀ i, Disjoint (A i) (B i)
  adj_iff : ∀ u v, G.Adj u v ↔ ∃ i, InBiclique (A i) (B i) u v
  unique : ∀ u v i j, InBiclique (A i) (B i) u v → InBiclique (A j) (B j) u v → i = j

/-- The **biclique partition number** `bp(G)`: the least number of edge-disjoint complete
bipartite subgraphs whose edge sets partition `E(G)`. -/
noncomputable def bicliquePartitionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ A B : Fin k → Finset V, IsBicliquePartition G k A B}

/-! ### Part 1: The Q₆ Octahedron Antichain and Exact 14-Subcube Tiling -/

/-- The 7 forbidden equality patterns `Z ⊆ {0, 1}^6 \ {0^6, 1^6}`. -/
private def zPat : Fin 7 → Fin 6 → Bool
  | ⟨0, _⟩ => ![true,  true,  true,  false, false, false]
  | ⟨1, _⟩ => ![true,  false, false, true,  true,  false]
  | ⟨2, _⟩ => ![false, true,  false, true,  false, true]
  | ⟨3, _⟩ => ![false, false, true,  false, true,  true]
  | ⟨4, _⟩ => ![true,  false, false, false, false, true]
  | ⟨5, _⟩ => ![false, true,  false, false, true,  false]
  | ⟨6, _⟩ => ![false, false, true,  true,  false, false]

/-- Each pattern in `Z` has an explicit coordinate where it is `false`. -/
private def zZeroCoord : Fin 7 → Fin 6
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0

private lemma zPat_zZeroCoord (r : Fin 7) : zPat r (zZeroCoord r) = false := by
  fin_cases r <;> rfl

/-- `Z` is an antichain: if `zPat r₁ ≤ zPat r₂` coordinatewise, then `r₁ = r₂`. -/
private lemma zPat_antichain (r₁ r₂ : Fin 7)
    (hle : ∀ i : Fin 6, zPat r₁ i = true → zPat r₂ i = true) : r₁ = r₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | (exfalso; revert hle; decide)

/-- The 14 pairwise disjoint 2-dimensional subcubes tiling `Q_6 \ ({1^6} ∪ Z)`.
Each `some b` fixes a coordinate to `b`; `none` leaves the coordinate free. -/
private def cubePat : Fin 14 → Fin 6 → Option Bool
  | ⟨0, _⟩  => ![some false, some false, some false, some false, none,       none]
  | ⟨1, _⟩  => ![some false, some false, some false, some true,  none,       none]
  | ⟨2, _⟩  => ![some false, none,       some true,  some false, some false, none]
  | ⟨3, _⟩  => ![none,       some true,  some false, some false, some false, none]
  | ⟨4, _⟩  => ![some true,  some false, none,       none,       some false, some false]
  | ⟨5, _⟩  => ![some true,  none,       some true,  some false, none,       some true]
  | ⟨6, _⟩  => ![some false, some true,  none,       none,       some true,  some true]
  | ⟨7, _⟩  => ![none,       some false, some true,  some true,  none,       some true]
  | ⟨8, _⟩  => ![none,       some true,  some true,  some true,  some false, none]
  | ⟨9, _⟩  => ![none,       some true,  some false, some true,  none,       some false]
  | ⟨10, _⟩ => ![some true,  none,       some false, some true,  none,       some true]
  | ⟨11, _⟩ => ![some true,  none,       some false, some false, some true,  none]
  | ⟨12, _⟩ => ![some false, none,       some true,  none,       some true,  some false]
  | ⟨13, _⟩ => ![some true,  none,       some true,  none,       some true,  some false]

/-- The 4 fixed coordinates of each 2-subcube, with `cubeFixed c 0` always a `some false` coord. -/
private def cubeFixed : Fin 14 → Fin 4 → Fin 6
  | ⟨0, _⟩  => ![0, 1, 2, 3]
  | ⟨1, _⟩  => ![0, 1, 2, 3]
  | ⟨2, _⟩  => ![0, 2, 3, 4]
  | ⟨3, _⟩  => ![2, 1, 3, 4]
  | ⟨4, _⟩  => ![1, 0, 4, 5]
  | ⟨5, _⟩  => ![3, 0, 2, 5]
  | ⟨6, _⟩  => ![0, 1, 4, 5]
  | ⟨7, _⟩  => ![1, 2, 3, 5]
  | ⟨8, _⟩  => ![4, 1, 2, 3]
  | ⟨9, _⟩  => ![2, 1, 3, 5]
  | ⟨10, _⟩ => ![2, 0, 3, 5]
  | ⟨11, _⟩ => ![2, 0, 3, 4]
  | ⟨12, _⟩ => ![0, 2, 4, 5]
  | ⟨13, _⟩ => ![5, 0, 2, 4]

private lemma cubeFixed_zero_false (c : Fin 14) :
    cubePat c (cubeFixed c 0) = some false := by
  fin_cases c <;> rfl

private lemma cubePat_ne_none_iff (c : Fin 14) (i : Fin 6) :
    cubePat c i ≠ none ↔ ∃ k : Fin 4, cubeFixed c k = i := by
  fin_cases c <;> fin_cases i <;> decide

/-- Whether a 6-bit pattern `p` lies in the 2-subcube `c`. -/
private def matchesCube (c : Fin 14) (p : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, match cubePat c i with
    | none => True
    | some b => p i = b

private instance (c : Fin 14) (p : Fin 6 → Bool) : Decidable (matchesCube c p) := by
  unfold matchesCube
  have : ∀ i : Fin 6, Decidable (match cubePat c i with | none => True | some b => p i = b) :=
    fun i ↦ by cases cubePat c i <;> infer_instance
  infer_instance

private lemma matchesCube_iff_not_allTrue_and_not_zPat (p : Fin 6 → Bool) :
    (∃ c : Fin 14, matchesCube c p) ↔
      (p ≠ fun _ ↦ true) ∧ (∀ r : Fin 7, p ≠ zPat r) := by
  have hp : p = ![p 0, p 1, p 2, p 3, p 4, p 5] := by ext i; fin_cases i <;> rfl
  rw [hp]
  generalize p 0 = b0; generalize p 1 = b1; generalize p 2 = b2
  generalize p 3 = b3; generalize p 4 = b4; generalize p 5 = b5
  revert b0 b1 b2 b3 b4 b5
  decide

private lemma matchesCube_unique (c₁ c₂ : Fin 14) (p : Fin 6 → Bool)
    (h1 : matchesCube c₁ p) (h2 : matchesCube c₂ p) : c₁ = c₂ := by
  have hp : p = ![p 0, p 1, p 2, p 3, p 4, p 5] := by ext i; fin_cases i <;> rfl
  rw [hp] at h1 h2
  generalize p 0 = b0 at h1 h2; generalize p 1 = b1 at h1 h2; generalize p 2 = b2 at h1 h2
  generalize p 3 = b3 at h1 h2; generalize p 4 = b4 at h1 h2; generalize p 5 = b5 at h1 h2
  fin_cases c₁ <;> fin_cases c₂ <;> first | rfl | (exfalso; revert b0 b1 b2 b3 b4 b5 h1 h2; decide)

/-! ### Part 2: The Graph `q6Graph n`, Its Biclique Partition, and Its Chromatic Number -/

/-- Coordinatewise equality indicator of two vertices in `(Fin 6 → Fin n)`. -/
private def eqPat {n : ℕ} (u v : Fin 6 → Fin n) : Fin 6 → Bool :=
  fun i ↦ decide (u i = v i)

private lemma eqPat_comm {n : ℕ} (u v : Fin 6 → Fin n) : eqPat u v = eqPat v u := by
  ext i
  simp [eqPat, eq_comm]

private lemma eqPat_eq_allTrue_iff {n : ℕ} (u v : Fin 6 → Fin n) :
    eqPat u v = (fun _ ↦ true) ↔ u = v := by
  simp [eqPat, funext_iff]

/-- The graph `G_n` on `Fin 6 → Fin n` where `u ~ v` iff `eqPat u v ∉ {1^6} ∪ Z`. -/
private def q6Graph (n : ℕ) : SimpleGraph (Fin 6 → Fin n) where
  Adj u v := (eqPat u v ≠ fun _ ↦ true) ∧ ∀ r : Fin 7, eqPat u v ≠ zPat r
  symm := ⟨fun _ _ h ↦ by rwa [eqPat_comm]⟩
  loopless := ⟨fun u h ↦ h.1 ((eqPat_eq_allTrue_iff u u).mpr rfl)⟩

/-- Sign validity condition: unused sign bits (on `some true` coordinates) are pinned to `false`. -/
private def validSign (c : Fin 14) (σ : Fin 3 → Bool) : Prop :=
  ∀ k : Fin 3, cubePat c (cubeFixed c k.succ) = some true → σ k = false

private instance (c : Fin 14) (σ : Fin 3 → Bool) : Decidable (validSign c σ) := by
  unfold validSign
  infer_instance

/-- Left side predicate of the biclique indexed by `(c, a, σ)`. -/
private def memA {n : ℕ} (c : Fin 14) (a : Fin 4 → Fin n) (σ : Fin 3 → Bool)
    (u : Fin 6 → Fin n) : Prop :=
  validSign c σ ∧
    u (cubeFixed c 0) = a 0 ∧
    ∀ k : Fin 3, match cubePat c (cubeFixed c k.succ) with
      | some true  => u (cubeFixed c k.succ) = a k.succ
      | some false => if σ k then a k.succ < u (cubeFixed c k.succ)
                      else u (cubeFixed c k.succ) = a k.succ
      | none       => True

/-- Right side predicate of the biclique indexed by `(c, a, σ)`. -/
private def memB {n : ℕ} (c : Fin 14) (a : Fin 4 → Fin n) (σ : Fin 3 → Bool)
    (v : Fin 6 → Fin n) : Prop :=
  validSign c σ ∧
    a 0 < v (cubeFixed c 0) ∧
    ∀ k : Fin 3, match cubePat c (cubeFixed c k.succ) with
      | some true  => v (cubeFixed c k.succ) = a k.succ
      | some false => if σ k then v (cubeFixed c k.succ) = a k.succ
                      else a k.succ < v (cubeFixed c k.succ)
      | none       => True

private lemma memA_memB_matchesCube {n : ℕ} {c : Fin 14} {a : Fin 4 → Fin n} {σ : Fin 3 → Bool}
    {u v : Fin 6 → Fin n} (hu : memA c a σ u) (hv : memB c a σ v) :
    matchesCube c (eqPat u v) := by
  intro i
  cases hpat : cubePat c i with
  | none => trivial
  | some b =>
    have hne : cubePat c i ≠ none := by simp [hpat]
    obtain ⟨k, rfl⟩ := (cubePat_ne_none_iff c i).mp hne
    revert hpat
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · intro hpat
      have hf := cubeFixed_zero_false c
      rw [hf] at hpat
      have hb : b = false := by cases hpat; rfl
      subst hb
      have hlt : u (cubeFixed c 0) < v (cubeFixed c 0) := hu.2.1.symm ▸ hv.2.1
      simp [eqPat, hlt.ne]
    · intro hpat
      have hu_k := hu.2.2 k'
      have hv_k := hv.2.2 k'
      rw [hpat] at hu_k hv_k
      cases b with
      | true =>
        dsimp only at hu_k hv_k
        simp [eqPat, hu_k, hv_k]
      | false =>
        dsimp only at hu_k hv_k
        cases hσ : σ k' with
        | false =>
          simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hu_k hv_k
          have hlt : u (cubeFixed c k'.succ) < v (cubeFixed c k'.succ) := hu_k.symm ▸ hv_k
          simp [eqPat, hlt.ne]
        | true =>
          simp only [hσ, ↓reduceIte] at hu_k hv_k
          have hlt : v (cubeFixed c k'.succ) < u (cubeFixed c k'.succ) := hv_k.symm ▸ hu_k
          simp [eqPat, hlt.ne']

private lemma memA_memB_unique_params {n : ℕ} {c : Fin 14} {a₁ a₂ : Fin 4 → Fin n}
    {σ₁ σ₂ : Fin 3 → Bool} {u v : Fin 6 → Fin n}
    (h1A : memA c a₁ σ₁ u) (h1B : memB c a₁ σ₁ v)
    (h2A : memA c a₂ σ₂ u) (h2B : memB c a₂ σ₂ v) :
    a₁ = a₂ ∧ σ₁ = σ₂ := by
  have hσ : σ₁ = σ₂ := by
    ext k
    cases hpat : cubePat c (cubeFixed c k.succ) with
    | none =>
      exfalso
      exact (cubePat_ne_none_iff c (cubeFixed c k.succ)).mpr ⟨k.succ, rfl⟩ hpat
    | some b =>
      cases b with
      | true =>
        rw [h1A.1 k hpat, h2A.1 k hpat]
      | false =>
        have hu1 := h1A.2.2 k; have hv1 := h1B.2.2 k
        have hu2 := h2A.2.2 k; have hv2 := h2B.2.2 k
        rw [hpat] at hu1 hv1 hu2 hv2
        dsimp only at hu1 hv1 hu2 hv2
        cases h1 : σ₁ k <;> cases h2 : σ₂ k
        · rfl
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hu1 hv1 hu2 hv2
          have hlt1 : u (cubeFixed c k.succ) < v (cubeFixed c k.succ) := hu1.symm ▸ hv1
          have hlt2 : v (cubeFixed c k.succ) < u (cubeFixed c k.succ) := hv2.symm ▸ hu2
          exact absurd (hlt1.trans hlt2) (lt_irrefl _)
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hu1 hv1 hu2 hv2
          have hlt1 : v (cubeFixed c k.succ) < u (cubeFixed c k.succ) := hv1.symm ▸ hu1
          have hlt2 : u (cubeFixed c k.succ) < v (cubeFixed c k.succ) := hu2.symm ▸ hv2
          exact absurd (hlt1.trans hlt2) (lt_irrefl _)
        · rfl
  subst hσ
  refine ⟨?_, rfl⟩
  funext k
  refine Fin.cases ?_ (fun k' ↦ ?_) k
  · exact h1A.2.1.symm.trans h2A.2.1
  · cases hpat : cubePat c (cubeFixed c k'.succ) with
    | none =>
      exfalso
      exact (cubePat_ne_none_iff c (cubeFixed c k'.succ)).mpr ⟨k'.succ, rfl⟩ hpat
    | some b =>
      have hu1 := h1A.2.2 k'; have hv1 := h1B.2.2 k'
      have hu2 := h2A.2.2 k'; have hv2 := h2B.2.2 k'
      rw [hpat] at hu1 hv1 hu2 hv2
      cases b with
      | true =>
        dsimp only at hu1 hu2
        exact hu1.symm.trans hu2
      | false =>
        dsimp only at hu1 hv1 hu2 hv2
        cases h1 : σ₁ k' with
        | false =>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hu1 hu2
          exact hu1.symm.trans hu2
        | true =>
          simp only [h1, ↓reduceIte] at hv1 hv2
          exact hv1.symm.trans hv2

private lemma exists_params_of_matchesCube_lt {n : ℕ} {c : Fin 14} {u v : Fin 6 → Fin n}
    (hm : matchesCube c (eqPat u v)) (hlt0 : u (cubeFixed c 0) < v (cubeFixed c 0)) :
    ∃ (a : Fin 4 → Fin n) (σ : Fin 3 → Bool), memA c a σ u ∧ memB c a σ v := by
  let a : Fin 4 → Fin n := fun k ↦ min (u (cubeFixed c k)) (v (cubeFixed c k))
  let σ : Fin 3 → Bool := fun k ↦
    match cubePat c (cubeFixed c k.succ) with
    | some false => decide (v (cubeFixed c k.succ) < u (cubeFixed c k.succ))
    | _          => false
  have hval : validSign c σ := by
    intro k hk
    simp [σ, hk]
  have ha0 : a 0 = u (cubeFixed c 0) := min_eq_left hlt0.le
  refine ⟨a, σ, ⟨hval, ha0.symm, fun k ↦ ?_⟩, ⟨hval, ha0.symm ▸ hlt0, fun k ↦ ?_⟩⟩
  · have hmk := hm (cubeFixed c k.succ)
    cases hpat : cubePat c (cubeFixed c k.succ) with
    | none => trivial
    | some b =>
      rw [hpat] at hmk
      cases b with
      | true =>
        dsimp only
        have heq : u (cubeFixed c k.succ) = v (cubeFixed c k.succ) := by
          simpa [eqPat] using hmk
        simp [a, heq]
      | false =>
        dsimp only
        have hne : u (cubeFixed c k.succ) ≠ v (cubeFixed c k.succ) := by
          simpa [eqPat] using hmk
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hσ : σ k = false := by simp [σ, hpat, hlt.not_gt]
          simp [hσ, a, min_eq_left hlt.le]
        · have hσ : σ k = true := by simp [σ, hpat, hgt]
          simp [hσ, a, min_eq_right hgt.le, hgt]
  · have hmk := hm (cubeFixed c k.succ)
    cases hpat : cubePat c (cubeFixed c k.succ) with
    | none => trivial
    | some b =>
      rw [hpat] at hmk
      cases b with
      | true =>
        dsimp only
        have heq : u (cubeFixed c k.succ) = v (cubeFixed c k.succ) := by
          simpa [eqPat] using hmk
        simp [a, heq]
      | false =>
        dsimp only
        have hne : u (cubeFixed c k.succ) ≠ v (cubeFixed c k.succ) := by
          simpa [eqPat] using hmk
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hσ : σ k = false := by simp [σ, hpat, hlt.not_gt]
          simp [hσ, a, min_eq_left hlt.le, hlt]
        · have hσ : σ k = true := by simp [σ, hpat, hgt]
          simp [hσ, a, min_eq_right hgt.le]

/-- Upper bound on the biclique partition number: `bp(q6Graph n) ≤ 112 * n ^ 4`. -/
private lemma bicliquePartitionNumber_q6Graph_le (n : ℕ) :
    bicliquePartitionNumber (q6Graph n) ≤ 112 * n ^ 4 := by
  classical
  let Idx := Fin 14 × (Fin 4 → Fin n) × (Fin 3 → Bool)
  have hcard : Fintype.card Idx = 112 * n ^ 4 := by
    simp only [Idx, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ]
    ring
  let e : Fin (112 * n ^ 4) ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let A_raw : Idx → Finset (Fin 6 → Fin n) := fun p ↦ Finset.univ.filter (memA p.1 p.2.1 p.2.2)
  let B_raw : Idx → Finset (Fin 6 → Fin n) := fun p ↦ Finset.univ.filter (memB p.1 p.2.1 p.2.2)
  let A : Fin (112 * n ^ 4) → Finset (Fin 6 → Fin n) := fun i ↦ A_raw (e i)
  let B : Fin (112 * n ^ 4) → Finset (Fin 6 → Fin n) := fun i ↦ B_raw (e i)
  have hpart : IsBicliquePartition (q6Graph n) (112 * n ^ 4) A B := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Finset.disjoint_left.mpr fun u huA huB ↦ ?_
      have hA : memA (e i).1 (e i).2.1 (e i).2.2 u := (Finset.mem_filter.mp huA).2
      have hB : memB (e i).1 (e i).2.1 (e i).2.2 u := (Finset.mem_filter.mp huB).2
      have hlt : u (cubeFixed (e i).1 0) < u (cubeFixed (e i).1 0) := hA.2.1.symm ▸ hB.2.1
      exact lt_irrefl _ hlt
    · intro u v
      constructor
      · intro hadj
        obtain ⟨c, hc⟩ := (matchesCube_iff_not_allTrue_and_not_zPat (eqPat u v)).mpr hadj
        have h0_ne : u (cubeFixed c 0) ≠ v (cubeFixed c 0) := by
          have hm0 := hc (cubeFixed c 0)
          rw [cubeFixed_zero_false c] at hm0
          simpa [eqPat] using hm0
        rcases lt_or_gt_of_ne h0_ne with hlt | hgt
        · obtain ⟨a, σ, hA, hB⟩ := exists_params_of_matchesCube_lt hc hlt
          refine ⟨e.symm (c, a, σ), Or.inl ⟨?_, ?_⟩⟩
          · simp [A, A_raw, hA]
          · simp [B, B_raw, hB]
        · have hc' : matchesCube c (eqPat v u) := by rwa [eqPat_comm]
          obtain ⟨a, σ, hA, hB⟩ := exists_params_of_matchesCube_lt hc' hgt
          refine ⟨e.symm (c, a, σ), Or.inr ⟨?_, ?_⟩⟩
          · simp [B, B_raw, hB]
          · simp [A, A_raw, hA]
      · rintro ⟨i, hmem⟩
        apply (matchesCube_iff_not_allTrue_and_not_zPat (eqPat u v)).mp
        rcases hmem with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact ⟨(e i).1, memA_memB_matchesCube (Finset.mem_filter.mp huA).2
            (Finset.mem_filter.mp hvB).2⟩
        · have hm := memA_memB_matchesCube (Finset.mem_filter.mp hvA).2
            (Finset.mem_filter.mp huB).2
          rw [eqPat_comm] at hm
          exact ⟨(e i).1, hm⟩
    · intro u v i j hi hj
      apply e.injective
      rcases hei : e i with ⟨c₁, a₁, σ₁⟩
      rcases hej : e j with ⟨c₂, a₂, σ₂⟩
      simp only [InBiclique, A, B, A_raw, B_raw, hei, hej, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi hj
      -- Both `c₁` and `c₂` match `eqPat u v`, hence `c₁ = c₂`
      have hm1 : matchesCube c₁ (eqPat u v) := by
        rcases hi with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · exact memA_memB_matchesCube hA hB
        · have hm := memA_memB_matchesCube hA hB
          rwa [eqPat_comm] at hm
      have hm2 : matchesCube c₂ (eqPat u v) := by
        rcases hj with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · exact memA_memB_matchesCube hA hB
        · have hm := memA_memB_matchesCube hA hB
          rwa [eqPat_comm] at hm
      have hc : c₁ = c₂ := matchesCube_unique c₁ c₂ (eqPat u v) hm1 hm2
      subst hc
      rcases hi with ⟨hA1, hB1⟩ | ⟨hB1, hA1⟩ <;> rcases hj with ⟨hA2, hB2⟩ | ⟨hB2, hA2⟩
      · obtain ⟨rfl, rfl⟩ := memA_memB_unique_params hA1 hB1 hA2 hB2
        rfl
      · have hlt1 : u (cubeFixed c₁ 0) < v (cubeFixed c₁ 0) := hA1.2.1.symm ▸ hB1.2.1
        have hlt2 : v (cubeFixed c₁ 0) < u (cubeFixed c₁ 0) := hA2.2.1.symm ▸ hB2.2.1
        exact absurd (hlt1.trans hlt2) (lt_irrefl _)
      · have hlt1 : v (cubeFixed c₁ 0) < u (cubeFixed c₁ 0) := hA1.2.1.symm ▸ hB1.2.1
        have hlt2 : u (cubeFixed c₁ 0) < v (cubeFixed c₁ 0) := hA2.2.1.symm ▸ hB2.2.1
        exact absurd (hlt1.trans hlt2) (lt_irrefl _)
      · obtain ⟨rfl, rfl⟩ := memA_memB_unique_params hA1 hB1 hA2 hB2
        rfl
  exact Nat.sInf_le ⟨A, B, hpart⟩

/-- Independence number upper bound: every independent set of `q6Graph n` (`n ≥ 1`) has size `≤ 7 * n`. -/
private lemma card_indep_q6Graph_le {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin 6 → Fin n))
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ (q6Graph n).Adj u v) : I.card ≤ 7 * n := by
  classical
  by_cases hne : I.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    let B : Fin 7 → Finset (Fin 6 → Fin n) :=
      fun r ↦ (I.erase u₀).filter fun v ↦ eqPat u₀ v = zPat r
    -- Every `v ∈ I.erase u₀` belongs to some bucket `B r`
    have hcover : I.erase u₀ ⊆ Finset.univ.biUnion B := by
      intro v hv
      obtain ⟨hv_ne, hvI⟩ := Finset.mem_erase.mp hv
      have hnotadj : ¬ (q6Graph n).Adj u₀ v := hI u₀ hu₀ v hvI
      have hne_all : eqPat u₀ v ≠ fun _ ↦ true := by
        intro h; exact hv_ne ((eqPat_eq_allTrue_iff u₀ v).mp h).symm
      have hex : ∃ r : Fin 7, eqPat u₀ v = zPat r := by
        by_contra hall
        push Not at hall
        exact hnotadj ⟨hne_all, hall⟩
      obtain ⟨r, hr⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨hv, hr⟩⟩
    -- Each bucket `B r` has size `≤ n - 1` (injection into `Fin n` avoiding `u₀ (zZeroCoord r)`)
    have hB_card (r : Fin 7) : (B r).card ≤ n - 1 := by
      let j : Fin 6 := zZeroCoord r
      have hinj : Set.InjOn (fun v : Fin 6 → Fin n ↦ v j) (B r : Set (Fin 6 → Fin n)) := by
        intro v₁ hv₁ v₂ hv₂ heq
        by_contra hne12
        have hv₁_mem := Finset.mem_filter.mp hv₁
        have hv₂_mem := Finset.mem_filter.mp hv₂
        have hv₁I : v₁ ∈ I := Finset.mem_of_mem_erase hv₁_mem.1
        have hv₂I : v₂ ∈ I := Finset.mem_of_mem_erase hv₂_mem.1
        have hnotadj : ¬ (q6Graph n).Adj v₁ v₂ := hI v₁ hv₁I v₂ hv₂I
        have hne_all : eqPat v₁ v₂ ≠ fun _ ↦ true := by
          intro h; exact hne12 ((eqPat_eq_allTrue_iff v₁ v₂).mp h)
        have hex : ∃ r' : Fin 7, eqPat v₁ v₂ = zPat r' := by
          by_contra hall
          push Not at hall
          exact hnotadj ⟨hne_all, hall⟩
        obtain ⟨r', hr'⟩ := hex
        -- Since `v₁` and `v₂` both match `u₀` on `zPat r`, we get `zPat r ≤ zPat r'`
        have hle : ∀ i : Fin 6, zPat r i = true → zPat r' i = true := by
          intro i hi
          have h1 : u₀ i = v₁ i := by
            have := congrFun hv₁_mem.2 i
            simpa [eqPat, hi] using this
          have h2 : u₀ i = v₂ i := by
            have := congrFun hv₂_mem.2 i
            simpa [eqPat, hi] using this
          have h12 : v₁ i = v₂ i := h1.symm.trans h2
          rw [← hr']
          simp [eqPat, h12]
        have hrr' : r = r' := zPat_antichain r r' hle
        subst hrr'
        have hj_false : eqPat v₁ v₂ j = false := by
          rw [hr']; exact zPat_zZeroCoord r
        have hj_ne : v₁ j ≠ v₂ j := by simpa [eqPat] using hj_false
        exact hj_ne heq
      have hsub : (B r).image (fun v : Fin 6 → Fin n ↦ v j) ⊆ Finset.univ.erase (u₀ j) := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        have hpat := congrFun (Finset.mem_filter.mp hv).2 j
        rw [zPat_zZeroCoord r] at hpat
        have hne_u : u₀ j ≠ v j := by simpa [eqPat] using hpat
        exact hne_u.symm
      calc (B r).card
          = ((B r).image fun v : Fin 6 → Fin n ↦ v j).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.erase (u₀ j)).card := Finset.card_le_card hsub
        _ = n - 1 := by simp [Finset.card_erase_of_mem]
    have hcard_erase : (I.erase u₀).card ≤ 7 * (n - 1) := by
      calc (I.erase u₀).card
          ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hcover
        _ ≤ ∑ r : Fin 7, (B r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r : Fin 7, (n - 1) := Finset.sum_le_sum fun r _ ↦ hB_card r
        _ = 7 * (n - 1) := by simp
    have hcard_I : I.card = (I.erase u₀).card + 1 := (Finset.card_erase_add_one hu₀).symm
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne; simp

/-- Chromatic number lower bound: `n ^ 5 ≤ 7 * (q6Graph n).chromaticNumber.toNat` for `n ≥ 1`. -/
private lemma chromaticNumber_q6Graph_ge {n : ℕ} (hn : 1 ≤ n) :
    n ^ 5 ≤ 7 * (q6Graph n).chromaticNumber.toNat := by
  classical
  -- First show `(q6Graph n).chromaticNumber ≠ ⊤` via the trivial `Fintype.card`-coloring
  have hcol_card : (q6Graph n).Colorable (Fintype.card (Fin 6 → Fin n)) :=
    ⟨SimpleGraph.Coloring.mk (Fintype.equivFin (Fin 6 → Fin n)) fun hadj ↦
      (Fintype.equivFin _).injective.ne hadj.ne⟩
  have hne_top : (q6Graph n).chromaticNumber ≠ ⊤ := by
    have hle : (q6Graph n).chromaticNumber ≤ (Fintype.card (Fin 6 → Fin n) : ℕ∞) :=
      hcol_card.chromaticNumber_le
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  obtain ⟨col⟩ := SimpleGraph.colorable_of_chromaticNumber_ne_top hne_top
  set m : ℕ := (q6Graph n).chromaticNumber.toNat
  have hcard_V : (Finset.univ : Finset (Fin 6 → Fin n)).card = n ^ 6 := by
    simp [Fintype.card_pi]
  have hpart : (Finset.univ : Finset (Fin 6 → Fin n)) =
      Finset.univ.biUnion fun c : Fin m ↦ Finset.univ.filter fun u ↦ col u = c := by
    ext u
    simp
  have hbound : n ^ 6 ≤ m * (7 * n) := by
    calc n ^ 6
        = (Finset.univ : Finset (Fin 6 → Fin n)).card := hcard_V.symm
      _ = (Finset.univ.biUnion fun c : Fin m ↦ Finset.univ.filter fun u ↦ col u = c).card := by
          rw [← hpart]
      _ ≤ ∑ c : Fin m, (Finset.univ.filter fun u : Fin 6 → Fin n ↦ col u = c).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c : Fin m, (7 * n) := by
          refine Finset.sum_le_sum fun c _ ↦ card_indep_q6Graph_le hn _ fun u hu v hv hadj ↦ ?_
          have hcu : col u = c := (Finset.mem_filter.mp hu).2
          have hcv : col v = c := (Finset.mem_filter.mp hv).2
          exact col.valid hadj (hcu.trans hcv.symm)
      _ = m * (7 * n) := by simp
  have hmul : n * n ^ 5 ≤ n * (7 * m) := by
    calc n * n ^ 5 = n ^ 6 := by ring
      _ ≤ m * (7 * n) := hbound
      _ = n * (7 * m) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-! ### Part 3: Main Theorems -/

private lemma bicliquePartitionNumber_bot_fin1 :
    bicliquePartitionNumber (⊥ : SimpleGraph (Fin 1)) = 0 := by
  have h0 : 0 ∈ {k | ∃ A B : Fin k → Finset (Fin 1),
      IsBicliquePartition (⊥ : SimpleGraph (Fin 1)) k A B} := by
    refine ⟨Fin.elim0, Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun u v ↦ ?_, fun u v i ↦ Fin.elim0 i⟩⟩
    simp
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/--
**Huang–Sudakov (2012): a polynomial separation.**

There is a constant $c > 0$ and, for every $k$, a graph $G$ with $\operatorname{bp}(G) \le k$
and $\chi(G) \ge c\,k^{6/5}$.
-/
theorem alon_saks_seymour_conjecture.variants.huang_sudakov :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V), bicliquePartitionNumber G ≤ k ∧
        (c * (k : ℝ) ^ ((6 : ℝ) / 5) : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  let c : ℝ := 1 / (7 * 1792 ^ 2)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun k ↦ ?_⟩
  -- Helper: `(x ^ (6 / 5 : ℝ)) ^ 5 = x ^ 6` for `x ≥ 0`
  have hrpow5 : ∀ x : ℝ, 0 ≤ x → (x ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) = x ^ (6 : ℕ) := by
    intro x hx
    rw [← Real.rpow_natCast (x ^ ((6 : ℝ) / 5)) 5, ← Real.rpow_mul hx]
    have hmul : ((6 : ℝ) / 5) * (5 : ℕ) = (6 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast]
  by_cases hk : k < 112
  · -- Small `k < 112`: take `G = ⊥` on `Fin 1`, with `bp = 0 ≤ k` and `χ = 1`
    refine ⟨Fin 1, inferInstance, inferInstance, ⊥, ?_, ?_⟩
    · rw [bicliquePartitionNumber_bot_fin1]; exact Nat.zero_le k
    · have hchi : (⊥ : SimpleGraph (Fin 1)).chromaticNumber.toNat = 1 := by
        rw [SimpleGraph.chromaticNumber_bot]; rfl
      rw [hchi, Nat.cast_one]
      have hpow : (c * (k : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) ≤ (1 : ℝ) ^ (5 : ℕ) := by
        rw [mul_pow, hrpow5 (k : ℝ) (Nat.cast_nonneg k)]
        have hk_le : (k : ℝ) ≤ 112 := by exact_mod_cast hk.le
        have h6 : (k : ℝ) ^ (6 : ℕ) ≤ (112 : ℝ) ^ (6 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 6
        have hc5 : 0 ≤ c ^ (5 : ℕ) := by positivity
        calc c ^ (5 : ℕ) * (k : ℝ) ^ (6 : ℕ)
            ≤ c ^ (5 : ℕ) * (112 : ℝ) ^ (6 : ℕ) := mul_le_mul_of_nonneg_left h6 hc5
          _ ≤ (1 : ℝ) ^ (5 : ℕ) := by norm_num [c]
      by_contra hgt
      push Not at hgt
      have hlt : (1 : ℝ) ^ (5 : ℕ) < (c * (k : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) :=
        pow_lt_pow_left₀ hgt zero_le_one (by norm_num)
      linarith
  · -- Large `k ≥ 112`: pick maximal `n ≥ 1` with `112 * n ^ 4 ≤ k`
    have hk_ge : 112 ≤ k := by omega
    have hex : ∃ m : ℕ, k < 112 * (m + 1) ^ 4 := by
      refine ⟨k, ?_⟩
      have h1 : k + 1 ≤ (k + 1) ^ 4 := Nat.le_self_pow (by norm_num) (k + 1)
      omega
    let n : ℕ := Nat.find hex
    have hn_upper : k < 112 * (n + 1) ^ 4 := Nat.find_spec hex
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0] at hn_upper
      norm_num at hn_upper
      omega
    have hn_lower : 112 * n ^ 4 ≤ k := by
      have hprev := Nat.find_min hex (show n - 1 < n by omega)
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub] at hprev
      omega
    have hk_le_n4 : k ≤ 1792 * n ^ 4 := by
      have h1 : n + 1 ≤ 2 * n := by omega
      have h4 : (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left h1 4
      have hmul : 112 * (n + 1) ^ 4 ≤ 112 * (2 * n) ^ 4 := Nat.mul_le_mul_left 112 h4
      have h16 : 112 * (2 * n) ^ 4 = 1792 * n ^ 4 := by ring
      omega
    refine ⟨Fin 6 → Fin n, inferInstance, inferInstance, q6Graph n, ?_, ?_⟩
    · exact (bicliquePartitionNumber_q6Graph_le n).trans hn_lower
    · set χ : ℕ := (q6Graph n).chromaticNumber.toNat
      have hχ_ge : n ^ 5 ≤ 7 * χ := chromaticNumber_q6Graph_ge hn_pos
      have hpow : (c * (k : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) ≤ (χ : ℝ) ^ (5 : ℕ) := by
        rw [mul_pow, hrpow5 (k : ℝ) (Nat.cast_nonneg k)]
        have hk_real : (k : ℝ) ≤ 1792 * (n : ℝ) ^ (4 : ℕ) := by exact_mod_cast hk_le_n4
        have hχ_real : (n : ℝ) ^ (5 : ℕ) ≤ 7 * (χ : ℝ) := by exact_mod_cast hχ_ge
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hn24_25 : (n : ℝ) ^ (24 : ℕ) ≤ (n : ℝ) ^ (25 : ℕ) := by
          have : (n : ℝ) ^ (25 : ℕ) = (n : ℝ) ^ (24 : ℕ) * (n : ℝ) := by ring
          rw [this]
          exact le_mul_of_one_le_right (by positivity) hn1
        have h6 : (k : ℝ) ^ (6 : ℕ) ≤ (1792 : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ (24 : ℕ) := by
          calc (k : ℝ) ^ (6 : ℕ)
              ≤ (1792 * (n : ℝ) ^ (4 : ℕ)) ^ (6 : ℕ) :=
                pow_le_pow_left₀ (Nat.cast_nonneg k) hk_real 6
            _ = (1792 : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ (24 : ℕ) := by ring
        have h5 : (n : ℝ) ^ (25 : ℕ) ≤ (7 : ℝ) ^ (5 : ℕ) * (χ : ℝ) ^ (5 : ℕ) := by
          calc (n : ℝ) ^ (25 : ℕ)
              = ((n : ℝ) ^ (5 : ℕ)) ^ (5 : ℕ) := by ring
            _ ≤ (7 * (χ : ℝ)) ^ (5 : ℕ) :=
                pow_le_pow_left₀ (by positivity) hχ_real 5
            _ = (7 : ℝ) ^ (5 : ℕ) * (χ : ℝ) ^ (5 : ℕ) := by ring
        have hc_const : c ^ (5 : ℕ) * (1792 : ℝ) ^ (6 : ℕ) * (7 : ℝ) ^ (5 : ℕ) ≤ 1 := by
          norm_num [c]
        have hc5 : 0 ≤ c ^ (5 : ℕ) := by positivity
        calc c ^ (5 : ℕ) * (k : ℝ) ^ (6 : ℕ)
            ≤ c ^ (5 : ℕ) * ((1792 : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ (24 : ℕ)) :=
              mul_le_mul_of_nonneg_left h6 hc5
          _ ≤ c ^ (5 : ℕ) * ((1792 : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ (25 : ℕ)) := by
              gcongr
          _ ≤ c ^ (5 : ℕ) * ((1792 : ℝ) ^ (6 : ℕ) * ((7 : ℝ) ^ (5 : ℕ) * (χ : ℝ) ^ (5 : ℕ))) := by
              gcongr
          _ = (c ^ (5 : ℕ) * (1792 : ℝ) ^ (6 : ℕ) * (7 : ℝ) ^ (5 : ℕ)) * (χ : ℝ) ^ (5 : ℕ) := by
              ring
          _ ≤ 1 * (χ : ℝ) ^ (5 : ℕ) :=
              mul_le_mul_of_nonneg_right hc_const (by positivity)
          _ = (χ : ℝ) ^ (5 : ℕ) := one_mul _
      by_contra hgt
      push Not at hgt
      have hlt : (χ : ℝ) ^ (5 : ℕ) < (c * (k : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) :=
        pow_lt_pow_left₀ hgt (Nat.cast_nonneg χ) (by norm_num)
      linarith

/--
**The Alon–Saks–Seymour conjecture — disproved.**

It was conjectured (Alon, Saks and Seymour, c. 1991) that every graph whose edge
set is partitioned into $k$ complete bipartite subgraphs is $(k+1)$-colourable, i.e.
$\chi(G) \le \operatorname{bp}(G) + 1$. This is **false**.
-/
theorem alon_saks_seymour_conjecture : ¬
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.chromaticNumber ≤ bicliquePartitionNumber G + 1 := by
  intro hall
  obtain ⟨c, hc_pos, hG⟩ := alon_saks_seymour_conjecture.variants.huang_sudakov
  obtain ⟨M, hM⟩ := exists_nat_gt ((32 : ℝ) / c ^ (5 : ℕ))
  let k : ℕ := max M 1
  have hk_ge1 : 1 ≤ k := le_max_right M 1
  have hk_gt : (32 : ℝ) / c ^ (5 : ℕ) < (k : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
  obtain ⟨V, _, _, G, hbp, hchi⟩ := hG k
  have hle_enat : G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) := by
    have h1 := hall G
    have h2 : (bicliquePartitionNumber G : ℕ∞) + 1 ≤ ((k + 1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.cast_le.mpr hbp) 1
    exact h1.trans h2
  have hchi_le_nat : G.chromaticNumber.toNat ≤ k + 1 := ENat.toNat_le_of_le_natCast hle_enat
  have hchi_le_real : (G.chromaticNumber.toNat : ℝ) ≤ (k : ℝ) + 1 := by
    exact_mod_cast hchi_le_nat
  have hle_ck : c * (k : ℝ) ^ ((6 : ℝ) / 5) ≤ (k : ℝ) + 1 := hchi.trans hchi_le_real
  have hrpow5 : ((k : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) = (k : ℝ) ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((6 : ℝ) / 5)) 5, ← Real.rpow_mul (Nat.cast_nonneg k)]
    have hmul : ((6 : ℝ) / 5) * (5 : ℕ) = (6 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast]
  have hpow_le : c ^ (5 : ℕ) * (k : ℝ) ^ (6 : ℕ) ≤ ((k : ℝ) + 1) ^ (5 : ℕ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hle_ck 5
    rwa [mul_pow, hrpow5] at h1
  have hpow_lt : ((k : ℝ) + 1) ^ (5 : ℕ) < c ^ (5 : ℕ) * (k : ℝ) ^ (6 : ℕ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    have h32 : (32 : ℝ) < c ^ (5 : ℕ) * (k : ℝ) := by
      have hc5_pos : 0 < c ^ (5 : ℕ) := by positivity
      have := (div_lt_iff₀ hc5_pos).mp hk_gt
      linarith
    have hk5_pos : 0 < (k : ℝ) ^ (5 : ℕ) := by positivity
    calc ((k : ℝ) + 1) ^ (5 : ℕ)
        ≤ (2 * (k : ℝ)) ^ (5 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (by linarith) 5
      _ = 32 * (k : ℝ) ^ (5 : ℕ) := by ring
      _ < (c ^ (5 : ℕ) * (k : ℝ)) * (k : ℝ) ^ (5 : ℕ) :=
          mul_lt_mul_of_pos_right h32 hk5_pos
      _ = c ^ (5 : ℕ) * (k : ℝ) ^ (6 : ℕ) := by ring
  linarith

end AlonSaksSeymourConjecture
