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

/-!
# Challenge: Hamiltonian Cubes, Integer Complexity, Hall's Conjecture, WOWII 91, and Erdős 1194

Statement-only module reproducing 6 compared theorems covering 5 problems from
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

theorem not_reachable_zero_fst (n : ℕ) : ¬ Reachable 0 n :=
  fun h =>
    @Reachable.rec (fun m _ _ => m = 0 → False)
      (fun h1 => Nat.noConfusion h1)
      (fun _ _ ih₁ _ hm => ih₁ (Nat.add_eq_zero_iff.mp hm).1)
      (fun _ _ ih₁ ih₂ hm => (Nat.mul_eq_zero.mp hm).elim ih₁ ih₂)
      0 n h rfl

theorem not_reachable_zero_snd (m : ℕ) : ¬ Reachable m 0 :=
  fun h =>
    @Reachable.rec (fun _ n _ => n = 0 → False)
      (fun h1 => Nat.noConfusion h1)
      (fun _ _ ih₁ _ hn => ih₁ (Nat.add_eq_zero_iff.mp hn).1)
      (fun _ _ ih₁ _ hn => ih₁ (Nat.add_eq_zero_iff.mp hn).1)
      m 0 h rfl

theorem Reachable.dec {m n : ℕ} (h : Reachable m n) :
    ∃ m' n', m' + 1 = m ∧ n' + 1 = n :=
  Nat.casesOn (motive := fun m => Reachable m n → ∃ m' n', m' + 1 = m ∧ n' + 1 = n) m
    (fun h0 => False.elim (not_reachable_zero_fst n h0))
    (fun m' hm =>
      Nat.casesOn
        (motive := fun n => Reachable (m' + 1) n → ∃ m'' n', m'' + 1 = m' + 1 ∧ n' + 1 = n) n
        (fun h0 => False.elim (not_reachable_zero_snd (m' + 1) h0))
        (fun n' _ => ⟨m', n', rfl, rfl⟩) hm)
    h

theorem Reachable.le {m n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (hm : Reachable m n₁) : Reachable m n₂ :=
  @Nat.le.rec n₁ (fun n₂ _ => Reachable m n₂) hm
    (fun _ ih => Nat.mul_one m ▸ ih.mul .one) n₂ hn

theorem reachable_iff_of_two_le (m n : ℕ) (hm : 2 ≤ m) :
    Reachable m n ↔ ∃ m₁, ∃ _ : m₁ < m, ∃ m₂, ∃ _ : m₂ < m, ∃ n₁, ∃ _ : n₁ < n, ∃ n₂,
      ∃ _ : n₂ < n, n₁ + n₂ = n ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧
      (m₁ + m₂ = m ∨ m₁ * m₂ = m) :=
  ⟨fun hmn =>
    @Reachable.rec
      (fun m n _ => 2 ≤ m →
        ∃ m₁, ∃ _ : m₁ < m, ∃ m₂, ∃ _ : m₂ < m, ∃ n₁, ∃ _ : n₁ < n, ∃ n₂,
          ∃ _ : n₂ < n, n₁ + n₂ = n ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧
          (m₁ + m₂ = m ∨ m₁ * m₂ = m))
      (fun h2 => False.elim (Nat.not_succ_le_self 1 h2))
      (fun {m₃ m₄ n₃ n₄} h₁ h₂ _ _ _ =>
        Exists.elim h₁.dec fun m₃' h => Exists.elim h fun n₃' hmn₃ =>
        Exists.elim h₂.dec fun m₄' h => Exists.elim h fun n₄' hmn₄ =>
          ⟨m₃, hmn₄.1 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos m₄'),
           m₄, hmn₃.1 ▸ Nat.lt_add_of_pos_left (Nat.succ_pos m₃'),
           n₃, hmn₄.2 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos n₄'),
           n₄, hmn₃.2 ▸ Nat.lt_add_of_pos_left (Nat.succ_pos n₃'),
           rfl, h₁, h₂, Or.inl rfl⟩)
      (fun {m₃ m₄ n₃ n₄} h₁ h₂ ih₁ ih₂ h2 =>
        Exists.elim h₁.dec fun m₃' h => Exists.elim h fun n₃' hmn₃ =>
        Exists.elim h₂.dec fun m₄' h => Exists.elim h fun n₄' hmn₄ =>
          Nat.casesOn
            (motive := fun m₃' => m₃' + 1 = m₃ →
              ∃ m₁, ∃ _ : m₁ < m₃ * m₄, ∃ m₂, ∃ _ : m₂ < m₃ * m₄,
                ∃ n₁, ∃ _ : n₁ < n₃ + n₄, ∃ n₂, ∃ _ : n₂ < n₃ + n₄,
                  n₁ + n₂ = n₃ + n₄ ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧
                  (m₁ + m₂ = m₃ * m₄ ∨ m₁ * m₂ = m₃ * m₄))
            m₃'
            (fun hm₃0 =>
              have hm31 : m₃ = 1 := hm₃0.symm
              have hm4_eq : m₃ * m₄ = m₄ := hm31.symm ▸ Nat.one_mul m₄
              have h2' : 2 ≤ m₄ := hm4_eq ▸ h2
              Exists.elim (ih₂ h2') fun m₅ h => Exists.elim h fun hm₅ h =>
              Exists.elim h fun m₆ h => Exists.elim h fun hm₆ h =>
              Exists.elim h fun n₅ h => Exists.elim h fun hn₅ h =>
              Exists.elim h fun n₆ h => Exists.elim h fun hn₆ hr =>
                have hn_pos : 0 < n₃ := hmn₃.2 ▸ Nat.succ_pos n₃'
                ⟨m₅, hm4_eq.symm ▸ hm₅, m₆, hm4_eq.symm ▸ hm₆,
                 n₃ + n₅, Nat.add_lt_add_left hn₅ n₃,
                 n₆, Nat.lt_trans hn₆ (Nat.lt_add_of_pos_left hn_pos),
                 (Nat.add_assoc n₃ n₅ n₆).trans (congrArg (n₃ + ·) hr.1),
                 hr.2.1.le (Nat.le_add_left n₅ n₃), hr.2.2.1, hm4_eq.symm ▸ hr.2.2.2⟩)
            (fun m₃'' hm₃s =>
              Nat.casesOn
                (motive := fun m₄' => m₄' + 1 = m₄ →
                  ∃ m₁, ∃ _ : m₁ < m₃ * m₄, ∃ m₂, ∃ _ : m₂ < m₃ * m₄,
                    ∃ n₁, ∃ _ : n₁ < n₃ + n₄, ∃ n₂, ∃ _ : n₂ < n₃ + n₄,
                      n₁ + n₂ = n₃ + n₄ ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧
                      (m₁ + m₂ = m₃ * m₄ ∨ m₁ * m₂ = m₃ * m₄))
                m₄'
                (fun hm₄0 =>
                  have hm41 : m₄ = 1 := hm₄0.symm
                  have hm3_eq : m₃ * m₄ = m₃ := hm41.symm ▸ Nat.mul_one m₃
                  have h2' : 2 ≤ m₃ := hm3_eq ▸ h2
                  Exists.elim (ih₁ h2') fun m₅ h => Exists.elim h fun hm₅ h =>
                  Exists.elim h fun m₆ h => Exists.elim h fun hm₆ h =>
                  Exists.elim h fun n₅ h => Exists.elim h fun hn₅ h =>
                  Exists.elim h fun n₆ h => Exists.elim h fun hn₆ hr =>
                    have hn_pos : 0 < n₄ := hmn₄.2 ▸ Nat.succ_pos n₄'
                    ⟨m₅, hm3_eq.symm ▸ hm₅, m₆, hm3_eq.symm ▸ hm₆,
                     n₅, Nat.lt_trans hn₅ (Nat.lt_add_of_pos_right hn_pos),
                     n₆ + n₄, Nat.add_lt_add_right hn₆ n₄,
                     (Nat.add_assoc n₅ n₆ n₄).symm.trans (congrArg (· + n₄) hr.1),
                     hr.2.1, hr.2.2.1.le (Nat.le_add_right n₆ n₄), hm3_eq.symm ▸ hr.2.2.2⟩)
                (fun m₄'' hm₄s =>
                  have hm3_pos : 0 < m₃ := hm₃s ▸ Nat.succ_pos (m₃'' + 1)
                  have hm4_pos : 0 < m₄ := hm₄s ▸ Nat.succ_pos (m₄'' + 1)
                  have hm3_gt1 : 1 < m₃ := hm₃s ▸ Nat.succ_lt_succ (Nat.succ_pos m₃'')
                  have hm4_gt1 : 1 < m₄ := hm₄s ▸ Nat.succ_lt_succ (Nat.succ_pos m₄'')
                  ⟨m₃, (Nat.lt_mul_iff_one_lt_right hm3_pos).2 hm4_gt1,
                   m₄, (Nat.lt_mul_iff_one_lt_left hm4_pos).2 hm3_gt1,
                   n₃, hmn₄.2 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos n₄'),
                   n₄, hmn₃.2 ▸ Nat.lt_add_of_pos_left (Nat.succ_pos n₃'),
                   rfl, h₁, h₂, Or.inr rfl⟩)
                hmn₄.1)
            hmn₃.1)
      m n hmn hm,
   fun h =>
     Exists.elim h fun _ h => Exists.elim h fun _ h =>
     Exists.elim h fun _ h => Exists.elim h fun _ h =>
     Exists.elim h fun _ h => Exists.elim h fun _ h =>
     Exists.elim h fun _ h => Exists.elim h fun _ hr =>
       hr.1 ▸ hr.2.2.2.casesOn (· ▸ .add hr.2.1 hr.2.2.1) (· ▸ .mul hr.2.1 hr.2.2.1)⟩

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

/-- **Selfridge's general lower bound:** For every `m > 0`, `m ^ 3 ≤ 3 ^ complexity m`
(equivalently `3 log_3 m ≤ complexity m`). -/
theorem selfridge_lower_bound (m : ℕ) (hm : 0 < m) : m ^ 3 ≤ 3 ^ complexity m := by
  sorry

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
