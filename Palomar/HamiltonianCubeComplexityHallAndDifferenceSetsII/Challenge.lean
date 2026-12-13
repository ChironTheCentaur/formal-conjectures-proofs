/-
Copyright 2025-2026 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Ring

/-!
# Challenge: Hamiltonian Cubes, Integer Complexity, Hall's Conjecture, WOWII 91, and Erdős 1194

Statement-only module reproducing verbatim 5 theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b`:
- `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2` (Aubert–Schneider 1982)
- `Mathoverflow75792.complexity_three_pow` (Selfridge `‖3^n‖ = 3n`)
- `Hall.danilov` (Danilov 1982)
- `WrittenOnTheWallII.GraphConjecture91.conjecture91` (Max Talwar 2026 11v refutation)
- `Erdos1194.erdos_1194.variants.limsup_eq_top` (Erdős / Halberstam–Roth / Lev)
-/

@[expose] public section

namespace ClaudesCycles

/-- Vertices of the directed `m × m × m` torus `(ZMod m)^3`. -/
abbrev Vertex (m : ℕ) := Fin 3 → ZMod m

/-- Increment coordinate `b` by `1` modulo `m`. -/
def bumpAt {m : ℕ} [NeZero m] (b : Fin 3) (v : Vertex m) : Vertex m :=
  Function.update v b (v b + 1)

/-- Directed adjacency in the `m × m × m` torus. -/
def cubeAdj {m : ℕ} [NeZero m] (u v : Vertex m) : Prop :=
  ∃ b : Fin 3, bumpAt b u = v

/-- A permutation `σ` is a directed Hamiltonian cycle with respect to `adj`. -/
def IsDirectedHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (σ : Equiv.Perm V) : Prop :=
  (∀ v, adj v (σ v)) ∧ σ.IsCycle ∧ σ.support = Finset.univ

/-- Partition of all `3m^3` directed arcs into three directed Hamiltonian cycles. -/
def HasHamiltonianArcDecomposition (m : ℕ) [NeZero m] : Prop :=
  ∃ σ : Fin 3 → Equiv.Perm (Vertex m),
    (∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := m)) (σ c)) ∧
    (∀ v : Vertex m, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = bumpAt b v)

/-- **Aubert–Schneider (1982):** No Hamiltonian arc decomposition exists for `m = 2`. -/
theorem cube_hamiltonian_arc_decomposition_impossible_m2 :
    ¬ HasHamiltonianArcDecomposition 2 := by
  sorry

end ClaudesCycles

namespace Mathoverflow75792

/-- The inductively defined predicate that `m` is reachable in `n` steps. -/
inductive Reachable : ℕ → ℕ → Prop
  | one : Reachable 1 1
  | add {m n a b} : Reachable m a → Reachable n b → Reachable (m + n) (a + b)
  | mul {m n a b} : Reachable m a → Reachable n b → Reachable (m * n) (a + b)

theorem Reachable.self (n : ℕ) (hn : 0 < n) : Reachable n n :=
  Nat.le_induction .one (fun _ _ ih ↦ .add ih .one) n hn

theorem not_reachable_zero_fst (n : ℕ) : ¬ Reachable 0 n := by
  intro h; generalize hm : 0 = m at h; induction h with
  | one => exact absurd hm (by decide)
  | add h₁ h₂ ih₁ _ =>
    rw [eq_comm, Nat.add_eq_zero_iff] at hm
    exact ih₁ hm.1.symm
  | mul h₁ h₂ ih₁ ih₂ =>
    rw [eq_comm, Nat.mul_eq_zero] at hm
    rcases hm with h | h
    · exact ih₁ h.symm
    · exact ih₂ h.symm

theorem not_reachable_zero_snd (m : ℕ) : ¬ Reachable m 0 := by
  intro h; generalize hn : 0 = n at h; induction h with
  | one => exact absurd hn (by decide)
  | add h₁ h₂ ih₁ _ =>
    rw [eq_comm, Nat.add_eq_zero_iff] at hn
    exact ih₁ hn.1.symm
  | mul h₁ h₂ ih₁ _ =>
    rw [eq_comm, Nat.add_eq_zero_iff] at hn
    exact ih₁ hn.1.symm

theorem Reachable.dec {m n : ℕ} (h : Reachable m n) :
    ∃ m' n', m' + 1 = m ∧ n' + 1 = n := by
  obtain _ | m := m
  · exact absurd h (not_reachable_zero_fst _)
  obtain _ | n := n
  · exact absurd h (not_reachable_zero_snd _)
  exact ⟨_, _, rfl, rfl⟩

theorem Reachable.le {m n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (hm : Reachable m n₁) : Reachable m n₂ := by
  induction hn with
  | refl => exact hm
  | step _ ih => convert ih.mul .one; simp

theorem reachable_iff_of_two_le (m n : ℕ) (hm : 2 ≤ m) :
    Reachable m n ↔ ∃ m₁, ∃ _ : m₁ < m, ∃ m₂, ∃ _ : m₂ < m, ∃ n₁, ∃ _ : n₁ < n, ∃ n₂,
      ∃ _ : n₂ < n, n₁ + n₂ = n ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧
      (m₁ + m₂ = m ∨ m₁ * m₂ = m) := by
  refine ⟨fun hmn ↦ ?_, fun ⟨m₁, _, m₂, _, n₁, _, n₂, _, h₁, h₂, h₃, h₄⟩ ↦
    h₁ ▸ h₄.casesOn (· ▸ .add h₂ h₃) (· ▸ .mul h₂ h₃)⟩
  induction hmn with
  | one => exact absurd hm (by decide)
  | @add m₃ m₄ n₃ n₄ h₁ h₂ _ _ =>
      obtain ⟨m₃, n₃, rfl, rfl⟩ := h₁.dec
      obtain ⟨m₄, n₄, rfl, rfl⟩ := h₂.dec
      refine ⟨m₃ + 1, ?_, m₄ + 1, ?_, n₃ + 1, ?_, n₄ + 1, ?_, rfl, h₁, h₂, .inl rfl⟩ <;> omega
  | @mul m₃ m₄ n₃ n₄ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨m₃, n₃, rfl, rfl⟩ := h₁.dec
      obtain ⟨m₄, n₄, rfl, rfl⟩ := h₂.dec
      obtain _ | m₃ := m₃
      · obtain ⟨m₅, hm₅, m₆, hm₆, n₅, hn₅, n₆, hn₆, h₃, h₄, h₅, h₆⟩ := ih₂ (by omega)
        refine ⟨m₅, ?_, m₆, ?_, n₅ + n₃ + 1, ?_, n₆, ?_, by rw [← h₃]; ring, h₄.le ?_, h₅, ?_⟩
        all_goals omega
      obtain _ | m₄ := m₄
      · obtain ⟨m₅, hm₅, m₆, hm₆, n₅, hn₅, n₆, hn₆, h₃, h₄, h₅, h₆⟩ := ih₁ (by omega)
        refine ⟨m₅, ?_, m₆, ?_, n₅, ?_, n₆ + n₄ + 1, ?_, by rw [← h₃]; ring, h₄, h₅.le ?_, ?_⟩
        all_goals omega
      refine ⟨m₃ + 2, ?_, m₄ + 2, ?_, _, ?_, _, ?_, rfl, h₁, h₂, .inr rfl⟩
      · refine (Nat.lt_mul_iff_one_lt_right ?_).2 ?_ <;> omega
      · refine (Nat.lt_mul_iff_one_lt_left ?_).2 ?_ <;> omega
      all_goals omega

def Reachable.decAux : ∀ (f m n : ℕ), m ≤ f → Decidable (Reachable m n)
  |     _,     0,     n,  _ => isFalse (not_reachable_zero_fst n)
  |     _,     1,     0,  _ => isFalse (not_reachable_zero_snd 1)
  |     _,     1, n + 1,  _ => isTrue (Reachable.one.le (Nat.succ_le_succ (Nat.zero_le n)))
  |     0, m + 2,     _, hf => absurd hf (Nat.not_succ_le_zero (m + 1))
  | f + 1, m + 2,     n, hf =>
      let d : ∀ {m₁} (_ : m₁ < m + 2) {n}, Decidable (Reachable m₁ n) :=
        fun hm₁ ↦ Reachable.decAux f _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hm₁ hf))
      @decidable_of_iff' _ _ (reachable_iff_of_two_le (m + 2) n (Nat.le_add_left 2 m))
        (Nat.decidableExistsLT' (I := fun _ hm₁ ↦
          Nat.decidableExistsLT' (I := fun _ hm₂ ↦
            Nat.decidableExistsLT' (I := fun _ _ ↦
              Nat.decidableExistsLT' (I := fun _ _ ↦
                instDecidableAnd (dp := instDecidableEqNat _ _)
                  (dq := instDecidableAnd (dp := d hm₁)
                    (dq := instDecidableAnd (dp := d hm₂)
                      (dq := instDecidableOr (dp := instDecidableEqNat _ _)
                        (dq := instDecidableEqNat _ _)))))))))
  termination_by structural f => f

instance Reachable.decide (m n : ℕ) : Decidable (Reachable m n) := Reachable.decAux m m n le_rfl

/-- The Mahler–Popken integer complexity of `n`. -/
def complexity (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else Nat.find ⟨n, Reachable.self n <| n.pos_of_ne_zero h⟩

/-- **Selfridge:** For all `n > 0`, `complexity (3 ^ n) = 3 * n`. -/
theorem complexity_three_pow : ∀ n : ℕ, 0 < n → complexity (3 ^ n) = 3 * n := by
  sorry

end Mathoverflow75792

namespace Hall

/-- Hall's inequality `|y^2 - x^3| > C |x|^e` for `y^2 ≠ x^3`. -/
def HallIneq (C : ℝ) (e : ℝ) : Prop :=
  ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → |y ^ 2 - x ^ 3| > C * (|x| : ℝ) ^ e

/-- Existence of `C > 0` satisfying `HallIneq C e`. -/
def HallConjectureExp (e : ℝ) : Prop := ∃ C : ℝ, C > 0 ∧ HallIneq C e

/-- **Danilov (1982):** Hall's conjecture fails for every exponent `1/2 + δ` with `δ > 0`. -/
theorem danilov (δ : ℝ) (h : δ > 0) : ¬ HallConjectureExp (2⁻¹ + δ) := by
  sorry

end Hall

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The same quantity as a real number. -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average of `indepNeighbors` over all vertices. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation for the average independence number of the neighborhoods. -/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture91

open SimpleGraph

/-- Refutation of WOWII Conjecture 91 (Max Talwar 2026). -/
theorem conjecture91 :
    ¬ ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
      b G ≤ 1 + (G.largestInducedForestSize : ℝ) * ⌈l G⌉ / 2 := by
  sorry

end WrittenOnTheWallII.GraphConjecture91

/-- A perfect difference set modulo `n`. -/
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}

namespace Erdos1194

open Filter

/-- A perfect difference set of positive integers over `ℤ`. -/
def IsPerfectDifferenceSetInt (A : Set ℕ) : Prop :=
  0 ∉ A ∧ IsPerfectDifferenceSet A 0

/-- `a` is the larger element of a representation `n = a - b` with `a, b ∈ A`. -/
def IsLargerElement (A : Set ℕ) (n a : ℕ) : Prop :=
  a ∈ A ∧ ∃ b ∈ A, a = b + n

/-- `a_n ≥ f(n)` holds for infinitely many `n`. -/
def HasLargeElement (A : Set ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ a, IsLargerElement A n a ∧ f n ≤ a

/-- **Erdős Problem 1194:** `limsup a_n / n = ∞` for every perfect difference set over `ℤ`. -/
theorem erdos_1194.variants.limsup_eq_top :
    ∀ A : Set ℕ, IsPerfectDifferenceSetInt A →
      ∀ C : ℝ, HasLargeElement A (fun n ↦ C * n) := by
  sorry

end Erdos1194
