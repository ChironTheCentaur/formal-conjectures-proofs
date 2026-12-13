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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Tactic.FinCases

/-!
# Impossibility of Hamiltonian Arc Decomposition of `(ZMod 2)³` (Aubert–Schneider 1982)

Proves `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2`: the directed cube on
`(ZMod 2)³` cannot be decomposed into three directed Hamiltonian cycles.
-/

@[expose] public section

namespace ClaudesCycles

/-- The vertex type: vectors in `(ZMod m)³`. -/
abbrev Vertex (m : ℕ) := Fin 3 → ZMod m

/-- Bump coordinate `b` of vertex `v`: add 1 to the `b`-th component. -/
def bumpAt {m : ℕ} [NeZero m] (b : Fin 3) (v : Vertex m) : Vertex m :=
  Function.update v b (v b + 1)

/-- Adjacency in the cube digraph: `u` is adjacent to `v` if `v` is obtained from `u` by
bumping one coordinate. -/
def cubeAdj {m : ℕ} [NeZero m] (u v : Vertex m) : Prop :=
  ∃ b : Fin 3, bumpAt b u = v

/-- A permutation `σ` on vertices is a directed Hamiltonian cycle of a digraph with adjacency
`adj` if every arc `(v, σ v)` is an edge, `σ` is a single cycle, and `σ` moves every vertex. -/
def IsDirectedHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (σ : Equiv.Perm V) : Prop :=
  (∀ v, adj v (σ v)) ∧ σ.IsCycle ∧ σ.support = Finset.univ

/-- The arcs of the cube digraph on `(ZMod m)³` can be decomposed into three directed
Hamiltonian cycles: there exist three permutations, each forming a directed Hamiltonian
cycle, such that every arc `(v, bumpAt b v)` belongs to exactly one cycle. -/
def HasHamiltonianArcDecomposition (m : ℕ) [NeZero m] : Prop :=
  ∃ σ : Fin 3 → Equiv.Perm (Vertex m),
    (∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := m)) (σ c)) ∧
    (∀ v : Vertex m, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = bumpAt b v)

private lemma bumpAt_apply_self {m : ℕ} [NeZero m] (b : Fin 3) (v : Vertex m) :
    bumpAt b v b = v b + 1 := by
  simp [bumpAt]

private lemma bumpAt_apply_of_ne {m : ℕ} [NeZero m] {b b' : Fin 3} (h : b ≠ b') (v : Vertex m) :
    bumpAt b v b' = v b' := by
  simp [bumpAt, Function.update_of_ne (Ne.symm h)]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ne_imp_eq_add_one {x y : ZMod 2} (h : x ≠ y) : x = y + 1 := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    first | exact absurd rfl h | decide

private lemma fin3_third {a b : Fin 3} (h : a ≠ b) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl h
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact absurd rfl h
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact absurd rfl h

private lemma fin3_eq_of_ne_two {a b c d : Fin 3}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : d = c := by
  omega

private lemma fin3_exhaustive {a b c : Fin 3}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (i : Fin 3) : i = a ∨ i = b ∨ i = c := by
  omega

private lemma bumpAt_bumpAt_two (b : Fin 3) (v : Vertex 2) :
    bumpAt b (bumpAt b v) = v := by
  ext i
  by_cases h : i = b
  · subst h
    simp only [bumpAt_apply_self]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [add_assoc, h2, add_zero]
  · rw [bumpAt_apply_of_ne (Ne.symm h), bumpAt_apply_of_ne (Ne.symm h)]

private lemma bumpAt_ne_self_two (b : Fin 3) (v : Vertex 2) :
    bumpAt b v ≠ v := by
  intro h
  have hb := congrFun h b
  rw [bumpAt_apply_self] at hb
  have : (1 : ZMod 2) = 0 := by
    have := congrArg (fun x => x - v b) hb
    simp at this
  exact absurd this (by decide)

private lemma bumpAt_inj_two (v : Vertex 2) {b b' : Fin 3}
    (h : bumpAt b v = bumpAt b' v) : b = b' := by
  by_contra hne
  have hb := congrFun h b
  rw [bumpAt_apply_self, bumpAt_apply_of_ne (Ne.symm hne)] at hb
  have : (1 : ZMod 2) = 0 := by
    have := congrArg (fun x => x - v b) hb
    simp at this
  exact absurd this (by decide)

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α), s.card = n →
      ∀ f : α → α, (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f x ≠ x) → (∀ x ∈ s, f (f x) = x) →
      Even s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hcard f hmem hne hinv
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, rfl⟩
    · let s' := (s.erase x).erase (f x)
      have hfx : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx
        omega
      have heven' : Even s'.card := ih s'.card (by omega) s' rfl f
        (fun y hy => by
          have hy1 := Finset.mem_erase.mp hy
          have hy2 := Finset.mem_erase.mp hy1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
          · intro h; exact hy2.1 (by have := congrArg f h; rwa [hinv y hy2.2, hinv x hx] at this)
          · intro h; exact hy1.1 (by have := congrArg f h; rwa [hinv y hy2.2] at this))
        (fun y hy => hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy => hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
      rcases heven' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private lemma no_two_cycle_of_ham {σ : Equiv.Perm (Vertex 2)}
    (hcyc : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ)
    {v : Vertex 2} {b : Fin 3}
    (h1 : σ v = bumpAt b v) (h2 : σ (bumpAt b v) = v) : False := by
  have hsq : (σ ^ 2) v = v := by
    simp only [sq, Equiv.Perm.mul_apply, h1, h2]
  have hord_dvd : orderOf σ ∣ 2 := by
    have hsame : ∀ w : Vertex 2, ∃ k : ℕ, (σ ^ k) v = w := by
      intro w
      have hv_mem : v ∈ σ.support := hcyc.2.2 ▸ Finset.mem_univ v
      have hw_mem : w ∈ σ.support := hcyc.2.2 ▸ Finset.mem_univ w
      have hsc := hcyc.2.1.sameCycle (Equiv.Perm.mem_support.mp hv_mem)
        (Equiv.Perm.mem_support.mp hw_mem)
      obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
      exact ⟨k, hk⟩
    have hpow2 : σ ^ 2 = 1 := by
      ext w
      obtain ⟨k, rfl⟩ := hsame w
      have hcomm : (σ ^ 2) ((σ ^ k) v) = (σ ^ k) ((σ ^ 2) v) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
      rw [hcomm, hsq]
      rfl
    exact orderOf_dvd_of_pow_eq_one hpow2
  have hord_eq : orderOf σ = 8 := by
    rw [hcyc.2.1.orderOf, hcyc.2.2, Finset.card_univ]
    decide
  rw [hord_eq] at hord_dvd
  omega

private lemma exists_bump_in_dir_of_ham {σ : Equiv.Perm (Vertex 2)}
    (hcyc : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) σ) (b : Fin 3) :
    ∃ v : Vertex 2, σ v = bumpAt b v := by
  by_contra hnone
  push Not at hnone
  have hpres : ∀ v : Vertex 2, σ v b = v b := by
    intro v
    obtain ⟨b', hb'⟩ := hcyc.1 v
    have hne : b' ≠ b := fun heq => hnone v (heq ▸ hb'.symm)
    rw [← hb', bumpAt_apply_of_ne hne]
  have hpow : ∀ (k : ℕ) (v : Vertex 2), (σ ^ k) v b = v b := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', Equiv.Perm.mul_apply, hpres, ih]
  let v0 : Vertex 2 := fun _ => 0
  let v1 : Vertex 2 := bumpAt b v0
  have hv0 : v0 ∈ σ.support := hcyc.2.2 ▸ Finset.mem_univ v0
  have hv1 : v1 ∈ σ.support := hcyc.2.2 ▸ Finset.mem_univ v1
  obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
    (hcyc.2.1.sameCycle (Equiv.Perm.mem_support.mp hv0) (Equiv.Perm.mem_support.mp hv1))
  have h0 := hpow k v0
  rw [hk] at h0
  simp only [v1, v0, bumpAt_apply_self, zero_add] at h0
  exact absurd h0 (by decide)

private def omitted (σ : Fin 3 → Equiv.Perm (Vertex 2)) (c : Fin 3)
    (b : Fin 3) (v : Vertex 2) : Prop :=
  σ c v ≠ bumpAt b v ∧ σ c (bumpAt b v) ≠ v

private lemma omitted_bump {σ : Fin 3 → Equiv.Perm (Vertex 2)} {c b : Fin 3} {v : Vertex 2} :
    omitted σ c b (bumpAt b v) ↔ omitted σ c b v := by
  unfold omitted
  rw [bumpAt_bumpAt_two]
  exact and_comm

private lemma omitted_unique_dir {σ : Fin 3 → Equiv.Perm (Vertex 2)}
    (hcyc : ∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := 2)) (σ c))
    (c : Fin 3) (v : Vertex 2) :
    ∃! b : Fin 3, omitted σ c b v := by
  obtain ⟨b_out, hb_out⟩ := (hcyc c).1 v
  obtain ⟨b_in, hb_in⟩ := (hcyc c).1 ((σ c).symm v)
  have h_in : σ c (bumpAt b_in v) = v := by
    have h1 : (σ c).symm v = bumpAt b_in v := by
      have := congrArg (bumpAt b_in) hb_in
      rw [bumpAt_bumpAt_two, Equiv.apply_symm_apply] at this
      exact this
    rw [← h1, Equiv.apply_symm_apply]
  have hne : b_out ≠ b_in := fun heq => no_two_cycle_of_ham (hcyc c) hb_out.symm (heq ▸ h_in)
  obtain ⟨b0, hb0_out, hb0_in⟩ := fin3_third hne
  refine ⟨b0, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact hb0_out (bumpAt_inj_two v (h.symm.trans hb_out.symm))
  · intro h
    have heq : bumpAt b0 v = bumpAt b_in v := (σ c).injective (h.trans h_in.symm)
    exact hb0_in (bumpAt_inj_two v heq)
  · intro b ⟨h1, h2⟩
    have hb1 : b ≠ b_out := fun heq => h1 (heq ▸ hb_out.symm)
    have hb2 : b ≠ b_in := fun heq => h2 (heq ▸ h_in)
    exact fin3_eq_of_ne_two hne hb0_out hb0_in hb1 hb2

private lemma omitted_unique_cycle {σ : Fin 3 → Equiv.Perm (Vertex 2)}
    (hcyc : ∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := 2)) (σ c))
    (hpart : ∀ v : Vertex 2, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = bumpAt b v)
    (b : Fin 3) (v : Vertex 2) :
    ∃! c : Fin 3, omitted σ c b v := by
  obtain ⟨c1, hc1, hc1u⟩ := hpart v b
  obtain ⟨c2, hc2, hc2u⟩ := hpart (bumpAt b v) b
  rw [bumpAt_bumpAt_two] at hc2
  have hc12 : c1 ≠ c2 := fun heq => no_two_cycle_of_ham (hcyc c1) hc1 (heq ▸ hc2)
  obtain ⟨c0, h01, h02⟩ := fin3_third hc12
  refine ⟨c0, ⟨fun h => h01 (hc1u c0 h), fun h => h02 (hc2u c0 (by rwa [bumpAt_bumpAt_two]))⟩, ?_⟩
  intro c ⟨h1, h2⟩
  have hne1 : c ≠ c1 := fun heq => h1 (heq ▸ hc1)
  have hne2 : c ≠ c2 := fun heq => h2 (heq ▸ hc2)
  exact fin3_eq_of_ne_two hc12 h01 h02 hne1 hne2

private noncomputable def dirCount (σ : Fin 3 → Equiv.Perm (Vertex 2)) (c b : Fin 3) : ℕ :=
  open scoped Classical in
  ((Finset.univ.filter fun v : Vertex 2 => v b = 0 ∧ omitted σ c b v)).card

private lemma card_face_zero (b : Fin 3) :
    (Finset.univ.filter fun v : Vertex 2 => v b = 0).card = 4 := by
  fin_cases b <;> decide

private lemma dirCount_even_and_lt_four {σ : Fin 3 → Equiv.Perm (Vertex 2)}
    (hcyc : ∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := 2)) (σ c))
    (c b : Fin 3) :
    dirCount σ c b = 0 ∨ dirCount σ c b = 2 := by
  classical
  let S : Finset (Vertex 2) := Finset.univ.filter fun v : Vertex 2 => v b = 0
  let cross : Finset (Vertex 2) := S.filter fun v => omitted σ c b v
  let stay : Finset (Vertex 2) := S.filter fun v => ¬ omitted σ c b v
  have hcross_eq : cross.card = dirCount σ c b := by
    simp only [cross, S, dirCount, Finset.filter_filter]
  have hS_card : S.card = 4 := card_face_zero b
  have hsum : cross.card + stay.card = 4 := by
    have hdisj : Disjoint cross stay := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
    have hunion : cross ∪ stay = S := by
      ext v
      simp only [cross, stay, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card]
  have hstay_even : Even stay.card := by
    let pair : Vertex 2 → Vertex 2 := fun v =>
      let b' := Classical.choose (omitted_unique_dir hcyc c v)
      bumpAt b' v
    have hmem : ∀ v ∈ stay, pair v ∈ stay := by
      intro v hv
      simp only [stay, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      set b' := Classical.choose (omitted_unique_dir hcyc c v)
      have hb' : omitted σ c b' v := (Classical.choose_spec (omitted_unique_dir hcyc c v)).1
      have hne : b' ≠ b := fun heq => hv.2 (heq ▸ hb')
      refine ⟨?_, ?_⟩
      · change bumpAt b' v b = 0
        rw [bumpAt_apply_of_ne hne, hv.1]
      · intro hom_b
        have hom_b' : omitted σ c b' (bumpAt b' v) := omitted_bump.mpr hb'
        obtain ⟨u, _, hu_uniq⟩ := omitted_unique_dir hcyc c (bumpAt b' v)
        exact hne ((hu_uniq b' hom_b').trans (hu_uniq b hom_b).symm)
    have hne_self : ∀ v ∈ stay, pair v ≠ v := fun v _ => bumpAt_ne_self_two _ v
    have hinv : ∀ v ∈ stay, pair (pair v) = v := by
      intro v _
      set b' := Classical.choose (omitted_unique_dir hcyc c v)
      have hb' : omitted σ c b' v := (Classical.choose_spec (omitted_unique_dir hcyc c v)).1
      have hom_b' : omitted σ c b' (bumpAt b' v) := omitted_bump.mpr hb'
      set b'' := Classical.choose (omitted_unique_dir hcyc c (bumpAt b' v))
      have hb'' : omitted σ c b'' (bumpAt b' v) :=
        (Classical.choose_spec (omitted_unique_dir hcyc c (bumpAt b' v))).1
      have heq : b'' = b' := by
        obtain ⟨u, _, hu⟩ := omitted_unique_dir hcyc c (bumpAt b' v)
        exact (hu b'' hb'').trans (hu b' hom_b').symm
      change bumpAt b'' (bumpAt b' v) = v
      rw [heq, bumpAt_bumpAt_two]
    exact even_card_of_fpf_involution stay.card stay rfl pair hmem hne_self hinv
  have hlt : cross.card < 4 := by
    obtain ⟨w, hw⟩ := exists_bump_in_dir_of_ham (hcyc c) b
    by_contra hge
    have hall : cross = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hom_w : omitted σ c b w := by
      rcases zmod2_cases (w b) with hwb0 | hwb1
      · have hws : w ∈ S := by simp [S, hwb0]
        rw [← hall] at hws
        exact (Finset.mem_filter.mp hws).2
      · have hbw0 : bumpAt b w b = 0 := by rw [bumpAt_apply_self, hwb1]; decide
        have hws : bumpAt b w ∈ S := by simp [S, hbw0]
        rw [← hall] at hws
        exact omitted_bump.mp (Finset.mem_filter.mp hws).2
    exact hom_w.1 hw
  rcases hstay_even with ⟨k, hk⟩
  rw [← hcross_eq]
  omega

private lemma sum_dirCount_over_dirs {σ : Fin 3 → Equiv.Perm (Vertex 2)}
    (hcyc : ∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := 2)) (σ c)) (c : Fin 3) :
    dirCount σ c 0 + dirCount σ c 1 + dirCount σ c 2 = 4 := by
  classical
  have h2 : ∀ b : Fin 3, 2 * dirCount σ c b =
      (Finset.univ.filter fun v : Vertex 2 => omitted σ c b v).card := by
    intro b
    let A := Finset.univ.filter fun v : Vertex 2 => v b = 0 ∧ omitted σ c b v
    let B := Finset.univ.filter fun v : Vertex 2 => v b = 1 ∧ omitted σ c b v
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h0 := (Finset.mem_filter.mp hv1).2.1
      have h1 := (Finset.mem_filter.mp hv2).2.1
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hunion : A ∪ B = Finset.univ.filter fun v : Vertex 2 => omitted σ c b v := by
      ext v
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        rcases zmod2_cases (v b) with h0 | h1
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨h1, h⟩
    have hcard_eq : A.card = B.card := by
      refine Finset.card_bij (fun v _ => bumpAt b v) ?_ ?_ ?_
      · intro v hv
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨by rw [bumpAt_apply_self, hv.1]; decide, omitted_bump.mpr hv.2⟩
      · intro u _ v _ h
        simpa [bumpAt_bumpAt_two] using congrArg (bumpAt b) h
      · intro v hv
        refine ⟨bumpAt b v, ?_, bumpAt_bumpAt_two b v⟩
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨by rw [bumpAt_apply_self, hv.1]; decide, omitted_bump.mpr hv.2⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq, two_mul]
    rfl
  have hsum_univ : ∑ b : Fin 3, (Finset.univ.filter fun v : Vertex 2 => omitted σ c b v).card = 8 := by
    have h8 : (Finset.univ : Finset (Vertex 2)).card = 8 := by decide
    rw [← h8, Finset.card_eq_sum_ones]
    have hfiber : ∀ v : Vertex 2,
        ∑ b : Fin 3, (if omitted σ c b v then 1 else 0) = 1 := by
      intro v
      obtain ⟨b0, hb0, hb0u⟩ := omitted_unique_dir hcyc c v
      rw [Finset.sum_eq_single b0]
      · simp [hb0]
      · intro b _ hne
        exact ite_eq_right_iff.mpr fun h => (hne (hb0u b h)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => hfiber v
  have hfin3 : ∑ b : Fin 3, (Finset.univ.filter fun v : Vertex 2 => omitted σ c b v).card =
      2 * dirCount σ c 0 + 2 * dirCount σ c 1 + 2 * dirCount σ c 2 := by
    rw [Fin.sum_univ_three, h2 0, h2 1, h2 2]
  omega

private lemma sum_dirCount_over_cycles {σ : Fin 3 → Equiv.Perm (Vertex 2)}
    (hcyc : ∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := 2)) (σ c))
    (hpart : ∀ v : Vertex 2, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = bumpAt b v) (b : Fin 3) :
    dirCount σ 0 b + dirCount σ 1 b + dirCount σ 2 b = 4 := by
  classical
  let S : Finset (Vertex 2) := Finset.univ.filter fun v : Vertex 2 => v b = 0
  have hS : S.card = 4 := card_face_zero b
  have hsum : ∑ c : Fin 3, dirCount σ c b = 4 := by
    rw [← hS, Finset.card_eq_sum_ones]
    have hEq : ∀ c : Fin 3, dirCount σ c b = ∑ v ∈ S, if omitted σ c b v then 1 else 0 := by
      intro c
      rw [← Finset.card_filter]
      simp only [dirCount, S, Finset.filter_filter]
    simp_rw [hEq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨c0, hc0, hc0u⟩ := omitted_unique_cycle hcyc hpart b v
    rw [Finset.sum_eq_single c0]
    · simp [hc0]
    · intro c _ hne
      exact ite_eq_right_iff.mpr fun h => (hne (hc0u c h)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Fin.sum_univ_three] at hsum
  exact hsum

private lemma omitted_same_z_coord {σ : Fin 3 → Equiv.Perm (Vertex 2)}
    (hcyc : ∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := 2)) (σ c))
    {c z b : Fin 3} (hz : dirCount σ c z = 0) (hzb : z ≠ b) :
    ∃ a : ZMod 2, ∀ v : Vertex 2, v b = 0 → v z = a → omitted σ c b v := by
  classical
  have hno_z : ∀ v : Vertex 2, ¬ omitted σ c z v := by
    intro v hv
    have hv0 : ∃ w : Vertex 2, w z = 0 ∧ omitted σ c z w := by
      rcases zmod2_cases (v z) with h0 | h1
      · exact ⟨v, h0, hv⟩
      · exact ⟨bumpAt z v, by rw [bumpAt_apply_self, h1]; decide, omitted_bump.mpr hv⟩
    obtain ⟨w, hw0, hwo⟩ := hv0
    have hpos : 0 < dirCount σ c z :=
      Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, hwo⟩⟩
    omega
  obtain ⟨b', hb'z, hb'b⟩ := fin3_third hzb
  have hface_const : ∀ v : Vertex 2, omitted σ c b v → omitted σ c b (bumpAt b' v) := by
    intro v hv
    obtain ⟨d, hd, _⟩ := omitted_unique_dir hcyc c (bumpAt b' v)
    have hdz : d ≠ z := fun heq => hno_z _ (heq ▸ hd)
    have hdb' : d ≠ b' := by
      intro heq
      have hv' : omitted σ c b' v := omitted_bump.mp (heq ▸ hd)
      obtain ⟨u, _, hu⟩ := omitted_unique_dir hcyc c v
      exact hb'b ((hu b' hv').trans (hu b hv).symm)
    have hdb : d = b := fin3_eq_of_ne_two hb'z.symm hzb.symm hb'b.symm hdz hdb'
    exact hdb ▸ hd
  have hdb_pos : 0 < dirCount σ c b := by
    have h0 := dirCount_even_and_lt_four hcyc c 0
    have h1 := dirCount_even_and_lt_four hcyc c 1
    have h2 := dirCount_even_and_lt_four hcyc c 2
    have hs := sum_dirCount_over_dirs hcyc c
    have hz_eq : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    have hb_eq : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases hz_eq with rfl | rfl | rfl <;> rcases hb_eq with rfl | rfl | rfl <;>
      first | exact absurd rfl hzb | omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hdb_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
  refine ⟨v₀ z, fun v hvb hvz => ?_⟩
  by_cases hbb' : v b' = v₀ b'
  · have heq : v = v₀ := by
      ext i
      rcases fin3_exhaustive hzb hb'z hb'b i with rfl | rfl | rfl
      · exact hvz
      · exact hvb.trans hv₀.1.symm
      · exact hbb'
    exact heq ▸ hv₀.2
  · have heq : v = bumpAt b' v₀ := by
      ext i
      rcases fin3_exhaustive hzb hb'z hb'b i with rfl | rfl | rfl
      · rw [bumpAt_apply_of_ne hb'z, hvz]
      · rw [bumpAt_apply_of_ne hb'b, hvb, hv₀.1]
      · rw [bumpAt_apply_self]
        exact zmod2_ne_imp_eq_add_one hbb'
    exact heq ▸ hface_const v₀ hv₀.2

/-- The case `m = 2` is impossible: the cube digraph on `(ZMod 2)³` does not have a
Hamiltonian arc decomposition [Aub82]. -/
theorem cube_hamiltonian_arc_decomposition_impossible_m2 :
    ¬ HasHamiltonianArcDecomposition 2 := by
  rintro ⟨σ, hcyc, hpart⟩
  have hex_zero : ∀ b : Fin 3, ∃ c : Fin 3, dirCount σ c b = 0 := by
    intro b
    have h0 := dirCount_even_and_lt_four hcyc 0 b
    have h1 := dirCount_even_and_lt_four hcyc 1 b
    have h2 := dirCount_even_and_lt_four hcyc 2 b
    have hs := sum_dirCount_over_cycles hcyc hpart b
    rcases h0 with h0 | h0
    · exact ⟨0, h0⟩
    · rcases h1 with h1 | h1
      · exact ⟨1, h1⟩
      · exact ⟨2, by omega⟩
  obtain ⟨c1, hc1⟩ := hex_zero 1
  obtain ⟨c2, hc2⟩ := hex_zero 2
  have hc12 : c1 ≠ c2 := by
    intro heq
    subst heq
    have h0 := dirCount_even_and_lt_four hcyc c1 0
    have hs := sum_dirCount_over_dirs hcyc c1
    omega
  obtain ⟨a1, ha1⟩ := omitted_same_z_coord hcyc hc1 (by decide : (1 : Fin 3) ≠ 0)
  obtain ⟨a2, ha2⟩ := omitted_same_z_coord hcyc hc2 (by decide : (2 : Fin 3) ≠ 0)
  let w : Vertex 2 := ![0, a1, a2]
  have hw1 : omitted σ c1 0 w := ha1 w rfl rfl
  have hw2 : omitted σ c2 0 w := ha2 w rfl rfl
  obtain ⟨u, _, hu⟩ := omitted_unique_cycle hcyc hpart 0 w
  exact hc12 ((hu c1 hw1).trans (hu c2 hw2).symm)


end ClaudesCycles
