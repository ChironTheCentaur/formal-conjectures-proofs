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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Existence of the Large Witt Design $S(5, 8, 24)$ via the Extended Binary Golay Code

Proves `SteinerSystems.steiner_system_5_8_24` purely algebraically:
we construct the extended binary Golay code $\mathcal{G}_{24} \subseteq \mathbb{F}_2^{24}$
from the icosahedron non-adjacency matrix $A \in M_{12}(\mathbb{F}_2)$ satisfying $A^T = A$,
$A^2 = I_{12}$, row weight $7$, and pairwise row Hamming distance $\ge 6$.
We prove $\mathcal{G}_{24}$ is self-orthogonal, doubly even, of dimension $12$ and minimum
weight $8$, hence has covering radius $4$ via exact syndrome counting
($1 + 24 + 276 + 2024 + 10626/6 = 4096 = 2^{12}$). Its weight-$8$ codewords (octads) form
a Steiner system $S(5, 8, 24)$.
-/

@[expose] public section

namespace SteinerSystems

/--
An $S(t, k, n)$-Steiner system is a collection of $k$-element subsets (called blocks) of
$\{0, \ldots, n-1\}$ such that every $t$-element subset is contained in exactly one block.
-/
structure SteinerSystem (t k n : ℕ) where
  /-- The blocks of the Steiner system. -/
  blocks : Finset (Finset (Fin n))
  /-- Every block has exactly $k$ elements. -/
  block_card : ∀ B ∈ blocks, B.card = k
  /-- Every $t$-element subset is contained in exactly one block. -/
  cover_unique : ∀ R : Finset (Fin n), R.card = t → (blocks.filter (R ⊆ ·)).card = 1

/-- Notation for Steiner systems: `S(t, k, n)` denotes a Steiner system with
covering parameter `t`, block size `k`, and `n` points. -/
scoped notation "S(" t ", " k ", " n ")" => SteinerSystem t k n

section Golay24

open Finset

/-- Row bitmasks of the $12 \times 12$ icosahedron non-adjacency matrix $A = J_{12} - \mathrm{Adj}(\mathrm{Ico})$. -/
private def icoRowMask : Fin 12 → ℕ
  | ⟨0, _⟩ => 4033
  | ⟨1, _⟩ => 2970
  | ⟨2, _⟩ => 3892
  | ⟨3, _⟩ => 3690
  | ⟨4, _⟩ => 3286
  | ⟨5, _⟩ => 2540
  | ⟨6, _⟩ => 889
  | ⟨7, _⟩ => 1715
  | ⟨8, _⟩ => 1383
  | ⟨9, _⟩ => 719
  | ⟨10, _⟩ => 1437
  | ⟨11, _⟩ => 2111

private def icoA (i j : Fin 12) : Bool :=
  Nat.testBit (icoRowMask i) j.1

private def golayA (i j : Fin 12) : ZMod 2 :=
  if icoA i j then 1 else 0

private lemma icoA_symm : ∀ i j : Fin 12, icoA i j = icoA j i := by decide

private lemma icoA_row_count :
    ∀ i : Fin 12, (List.finRange 12).countP (fun j => icoA i j) = 7 := by decide

private lemma icoA_dot_mod2 :
    ∀ i j : Fin 12,
      (List.finRange 12).countP (fun k => icoA i k && icoA j k) % 2 =
        if i = j then 1 else 0 := by decide

private lemma icoA_pair_count :
    ∀ i j : Fin 12, i ≠ j →
      6 ≤ (List.finRange 12).countP (fun k => xor (icoA i k) (icoA j k)) := by decide

private lemma card_filter_eq_countP {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n => p i = true).card = (List.finRange n).countP p := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have h1 : (Finset.univ.filter fun i : Fin n => p i = true) =
      ((List.finRange n).filter p).toFinset := by
    ext i
    simp
  rw [h1, List.toFinset_card_of_nodup (hnodup.filter p), List.countP_eq_length_filter]

private lemma golayA_symm (i j : Fin 12) : golayA i j = golayA j i := by
  simp [golayA, icoA_symm i j]

private lemma sum_zmod2_eq_countP {n : ℕ} (p : Fin n → Bool) :
    (∑ i : Fin n, if p i then (1 : ZMod 2) else 0) =
      (((List.finRange n).countP p : ℕ) : ZMod 2) := by
  rw [← card_filter_eq_countP p, Finset.sum_boole]

private lemma golayA_mul_self (i j : Fin 12) :
    (∑ k : Fin 12, golayA i k * golayA j k) = if i = j then 1 else 0 := by
  have hterm : ∀ k : Fin 12,
      golayA i k * golayA j k = if (icoA i k && icoA j k) then (1 : ZMod 2) else 0 := by
    intro k
    unfold golayA
    cases icoA i k <;> cases icoA j k <;> simp
  simp_rw [hterm, sum_zmod2_eq_countP]
  have hmod := icoA_dot_mod2 i j
  have hcast : (((List.finRange 12).countP (fun k => icoA i k && icoA j k) : ℕ) : ZMod 2) =
      ((((List.finRange 12).countP (fun k => icoA i k && icoA j k) % 2 : ℕ)) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [hcast, hmod]
  split_ifs <;> simp

private abbrev V12 := Fin 12 → ZMod 2
private abbrev V24 := Fin 24 → ZMod 2

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private lemma v24_add_self (u : V24) : u + u = 0 := by
  ext k; exact zmod2_add_self (u k)

private lemma v12_add_self (u : V12) : u + u = 0 := by
  ext k; exact zmod2_add_self (u k)

private def mulA (x : V12) : V12 :=
  fun i => ∑ j : Fin 12, golayA i j * x j

private lemma mulA_add (x y : V12) : mulA (x + y) = mulA x + mulA y := by
  ext i
  simp [mulA, mul_add, Finset.sum_add_distrib]

private lemma mulA_zero : mulA 0 = 0 := by
  ext i; simp [mulA]

private lemma mulA_involutive (x : V12) : mulA (mulA x) = x := by
  ext i
  simp only [mulA, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin 12,
      (∑ j : Fin 12, golayA i j * (golayA j k * x k)) =
        (∑ j : Fin 12, golayA i j * golayA k j) * x k := by
    intro k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [golayA_symm j k, mul_assoc]
  simp_rw [h1, golayA_mul_self]
  simp

private def leftHalf (v : V24) : V12 :=
  fun i => v ⟨i.1, by omega⟩

private def rightHalf (v : V24) : V12 :=
  fun i => v ⟨i.1 + 12, by omega⟩

private def encode (x : V12) : V24 :=
  fun k =>
    if h : k.1 < 12 then x ⟨k.1, h⟩
    else mulA x ⟨k.1 - 12, by omega⟩

private def synd (v : V24) : V12 :=
  mulA (leftHalf v) + rightHalf v

private lemma encode_add (x y : V12) : encode (x + y) = encode x + encode y := by
  ext k
  simp only [encode, Pi.add_apply]
  split_ifs
  · rfl
  · rw [mulA_add]; rfl

private lemma encode_zero : encode 0 = 0 := by
  ext k; simp [encode, mulA_zero]

private lemma synd_add (u v : V24) : synd (u + v) = synd u + synd v := by
  ext i
  have hl : leftHalf (u + v) = leftHalf u + leftHalf v := rfl
  have hr : rightHalf (u + v) = rightHalf u + rightHalf v := rfl
  simp only [synd, hl, hr, mulA_add, Pi.add_apply]
  ring

private lemma synd_eq_zero_iff (v : V24) : synd v = 0 ↔ ∃ x : V12, encode x = v := by
  constructor
  · intro h
    refine ⟨leftHalf v, ?_⟩
    ext k
    simp only [encode]
    split_ifs with hk
    · rfl
    · have hi := congrFun h ⟨k.1 - 12, by omega⟩
      simp only [synd, Pi.add_apply, Pi.zero_apply, rightHalf] at hi
      have hidx : (⟨k.1 - 12 + 12, by omega⟩ : Fin 24) = k := Fin.ext (by dsimp; omega)
      rw [hidx] at hi
      have heq : mulA (leftHalf v) ⟨k.1 - 12, by omega⟩ = v k := by
        calc mulA (leftHalf v) ⟨k.1 - 12, by omega⟩
            = mulA (leftHalf v) ⟨k.1 - 12, by omega⟩ + (mulA (leftHalf v) ⟨k.1 - 12, by omega⟩ + v k) := by
                rw [hi, add_zero]
          _ = (mulA (leftHalf v) ⟨k.1 - 12, by omega⟩ + mulA (leftHalf v) ⟨k.1 - 12, by omega⟩) + v k := by
                rw [add_assoc]
          _ = v k := by rw [zmod2_add_self, zero_add]
      exact heq
  · rintro ⟨x, rfl⟩
    ext i
    have hl : leftHalf (encode x) = x := by
      ext j; simp [leftHalf, encode, j.2]
    have hr : rightHalf (encode x) = mulA x := by
      ext j
      have hnot : ¬ j.1 + 12 < 12 := by omega
      simp only [rightHalf, encode, hnot, ↓reduceDIte]
      have hsub : (⟨j.1 + 12 - 12, by omega⟩ : Fin 12) = j := Fin.ext (by dsimp; omega)
      rw [hsub]
    simp only [synd, hl, hr, Pi.add_apply, Pi.zero_apply]
    exact zmod2_add_self _

private lemma synd_eq_iff (u v : V24) : synd u = synd v ↔ synd (u + v) = 0 := by
  rw [synd_add]
  constructor
  · intro h; rw [h]; exact v12_add_self _
  · intro h
    calc synd u = synd u + (synd u + synd v) := by rw [h, add_zero]
      _ = (synd u + synd u) + synd v := by rw [add_assoc]
      _ = synd v := by rw [v12_add_self, zero_add]

private def supp {n : ℕ} (v : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i ≠ 0

private def wt {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (supp v).card

private def indic {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

private lemma supp_indic {n : ℕ} (S : Finset (Fin n)) : supp (indic S) = S := by
  ext i; simp [supp, indic]

private lemma indic_supp {n : ℕ} (v : Fin n → ZMod 2) : indic (supp v) = v := by
  ext i
  simp only [indic, supp, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : v i = 0
  · simp [h]
  · simp [zmod2_eq_one_of_ne_zero h]

private lemma supp_injective {n : ℕ} : Function.Injective (supp (n := n)) := by
  intro u v h
  rw [← indic_supp u, ← indic_supp v, h]

private lemma wt_eq_zero_iff {n : ℕ} (v : Fin n → ZMod 2) : wt v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h0 : supp v = ∅ := Finset.card_eq_zero.mp h
    ext i
    by_contra hi
    simp only [Pi.zero_apply] at hi
    have hmem : i ∈ supp v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [h0] at hmem
    simp at hmem
  · rintro rfl
    simp [wt, supp]

private lemma zmod2_add_ne_zero_iff (a b : ZMod 2) :
    a + b ≠ 0 ↔ (a ≠ 0 ∧ ¬ b ≠ 0) ∨ (b ≠ 0 ∧ ¬ a ≠ 0) := by
  revert a b
  decide

private lemma supp_add_eq_symmDiff {n : ℕ} (u v : Fin n → ZMod 2) :
    supp (u + v) = symmDiff (supp u) (supp v) := by
  ext i
  simp only [supp, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  exact zmod2_add_ne_zero_iff (u i) (v i)

private lemma wt_add_formula {n : ℕ} (u v : Fin n → ZMod 2) :
    wt (u + v) + 2 * (supp u ∩ supp v).card = wt u + wt v := by
  unfold wt
  rw [supp_add_eq_symmDiff, symmDiff_def, Finset.sup_eq_union]
  have hdisj : Disjoint (supp u \ supp v) (supp v \ supp u) := disjoint_sdiff_sdiff
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 := Finset.card_sdiff_add_card_inter (supp u) (supp v)
  have h2 := Finset.card_sdiff_add_card_inter (supp v) (supp u)
  rw [Finset.inter_comm] at h2
  omega

private lemma wt_add_le {n : ℕ} (u v : Fin n → ZMod 2) : wt (u + v) ≤ wt u + wt v := by
  have h := wt_add_formula u v; omega

private lemma sum_mul_zmod2_eq_inter_card {n : ℕ} (u v : Fin n → ZMod 2) :
    (∑ i : Fin n, u i * v i) = (((supp u ∩ supp v).card : ℕ) : ZMod 2) := by
  have hterm : ∀ i : Fin n,
      u i * v i = if i ∈ supp u ∩ supp v then (1 : ZMod 2) else 0 := by
    intro i
    simp only [Finset.mem_inter, supp, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize u i = a; generalize v i = b
    fin_cases a <;> fin_cases b <;> decide
  simp_rw [hterm, Finset.sum_boole]
  have hf : (Finset.univ.filter fun i : Fin n => i ∈ supp u ∩ supp v) = supp u ∩ supp v := by
    ext i; simp
  rw [hf]

private lemma sum_encode_mul (x y : V12) :
    (∑ k : Fin 24, encode x k * encode y k) = 0 := by
  have hsplit : (∑ k : Fin 24, encode x k * encode y k) =
      (∑ i : Fin 12, x i * y i) + (∑ i : Fin 12, mulA x i * mulA y i) := by
    let s1 : Finset (Fin 24) := Finset.univ.filter fun k => k.1 < 12
    let s2 : Finset (Fin 24) := Finset.univ.filter fun k => ¬ k.1 < 12
    have hunion : (Finset.univ : Finset (Fin 24)) = s1 ∪ s2 := by
      ext k; simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : k.1 < 12 <;> simp [h]
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    rw [hunion, Finset.sum_union hdisj]
    have hs1 : ∑ k ∈ s1, encode x k * encode y k = ∑ i : Fin 12, x i * y i := by
      refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 12))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv)
        (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun k hk => by
          have hk' : k.1 < 12 := (Finset.mem_filter.mp hk).2
          simp [encode, hk'])
    have hs2 : ∑ k ∈ s2, encode x k * encode y k = ∑ i : Fin 12, mulA x i * mulA y i := by
      refine Finset.sum_bij (fun k hk => (⟨k.1 - 12, by
          have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin 12))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega))
        (fun i _ => ⟨⟨i.1 + 12, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩)
        (fun k hk => by
          have hk' : ¬ k.1 < 12 := (Finset.mem_filter.mp hk).2
          simp [encode, hk'])
    rw [hs1, hs2]
  rw [hsplit]
  have hmul : (∑ i : Fin 12, mulA x i * mulA y i) = ∑ i : Fin 12, x i * y i := by
    calc (∑ i : Fin 12, mulA x i * mulA y i)
        = ∑ i : Fin 12, (∑ j : Fin 12, golayA i j * x j) * mulA y i := rfl
      _ = ∑ i : Fin 12, ∑ j : Fin 12, golayA i j * x j * mulA y i := by
            simp_rw [Finset.sum_mul]
      _ = ∑ j : Fin 12, ∑ i : Fin 12, golayA i j * x j * mulA y i := Finset.sum_comm
      _ = ∑ j : Fin 12, x j * (∑ i : Fin 12, golayA j i * mulA y i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [golayA_symm i j]; ring
      _ = ∑ j : Fin 12, x j * mulA (mulA y) j := rfl
      _ = ∑ j : Fin 12, x j * y j := by rw [mulA_involutive]
  rw [hmul]
  exact zmod2_add_self _

private lemma two_dvd_inter_encode (x y : V12) :
    2 ∣ (supp (encode x) ∩ supp (encode y)).card := by
  have h0 : (((supp (encode x) ∩ supp (encode y)).card : ℕ) : ZMod 2) = 0 := by
    rw [← sum_mul_zmod2_eq_inter_card, sum_encode_mul]
  exact (ZMod.natCast_eq_zero_iff _ 2).mp h0

private lemma wt_encode_split (x : V12) : wt (encode x) = wt x + wt (mulA x) := by
  unfold wt supp
  let s1 : Finset (Fin 24) := (Finset.univ.filter fun k => encode x k ≠ 0).filter fun k => k.1 < 12
  let s2 : Finset (Fin 24) := (Finset.univ.filter fun k => encode x k ≠ 0).filter fun k => ¬ k.1 < 12
  have hunion : (Finset.univ.filter fun k : Fin 24 => encode x k ≠ 0) = s1 ∪ s2 := by
    ext k
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : k.1 < 12 <;> simp [h]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 h1.2
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 12)) ?_ ?_ ?_
    · intro k hk
      simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      simpa [encode, hk.2] using hk.1
    · intro a _ b _ h
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext hv
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.1, by omega⟩, ?_, rfl⟩
      simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simpa [encode, i.2] using hi, i.2⟩
  · refine Finset.card_bij (fun k hk => (⟨k.1 - 12, by have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin 12))
      ?_ ?_ ?_
    · intro k hk
      simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      simpa [encode, hk.2] using hk.1
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.1 + 12, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnot : ¬ i.1 + 12 < 12 := by omega
      exact ⟨by simpa [encode, hnot] using hi, hnot⟩

private def basis12 (i : Fin 12) : V12 :=
  fun j => if j = i then 1 else 0

private lemma mulA_basis12 (i : Fin 12) : mulA (basis12 i) = fun j => golayA i j := by
  ext j
  simp [mulA, basis12, golayA_symm j i]

private lemma wt_basis12 (i : Fin 12) : wt (basis12 i) = 1 := by
  have h : supp (basis12 i) = {i} := by
    ext j; simp [supp, basis12]
  simp [wt, h]

private lemma wt_mulA_basis12 (i : Fin 12) : wt (mulA (basis12 i)) = 7 := by
  rw [mulA_basis12]
  unfold wt supp
  have h : (Finset.univ.filter fun j : Fin 12 => golayA i j ≠ 0) =
      (Finset.univ.filter fun j : Fin 12 => icoA i j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, golayA]
    cases hico : icoA i j <;> simp [hico]
  rw [h, card_filter_eq_countP, icoA_row_count]

private lemma wt_encode_basis12 (i : Fin 12) : wt (encode (basis12 i)) = 8 := by
  rw [wt_encode_split, wt_basis12, wt_mulA_basis12]

private lemma four_dvd_wt_encode (x : V12) : 4 ∣ wt (encode x) := by
  have hx : x = ∑ i ∈ supp x, basis12 i := by
    ext j
    rw [Finset.sum_apply]
    simp only [basis12, Finset.sum_ite_eq, supp, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : x j = 0
    · simp [h]
    · simp [zmod2_eq_one_of_ne_zero h]
  rw [hx]
  generalize supp x = S
  induction S using Finset.induction_on with
  | empty =>
    simp [encode_zero, wt, supp]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, encode_add]
    have hform := wt_add_formula (encode (basis12 i)) (encode (∑ j ∈ s, basis12 j))
    have h2 : 2 ∣ (supp (encode (basis12 i)) ∩ supp (encode (∑ j ∈ s, basis12 j))).card :=
      two_dvd_inter_encode (basis12 i) (∑ j ∈ s, basis12 j)
    have h8 : wt (encode (basis12 i)) = 8 := wt_encode_basis12 i
    rcases ih with ⟨a, ha⟩
    rcases h2 with ⟨b, hb⟩
    refine ⟨2 + a - b, ?_⟩
    omega

private lemma six_le_wt_mulA_pair {i j : Fin 12} (hij : i ≠ j) :
    6 ≤ wt (mulA (basis12 i + basis12 j)) := by
  rw [mulA_add, mulA_basis12, mulA_basis12]
  unfold wt supp
  have h : (Finset.univ.filter fun k : Fin 12 =>
      ((fun l => golayA i l) + fun l => golayA j l) k ≠ 0) =
      (Finset.univ.filter fun k : Fin 12 => xor (icoA i k) (icoA j k) = true) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Pi.add_apply, golayA]
    generalize icoA i k = b1
    generalize icoA j k = b2
    revert b1 b2
    decide
  rw [h, card_filter_eq_countP]
  exact icoA_pair_count i j hij

private lemma min_wt_of_synd_zero {c : V24} (hc : synd c = 0) (hne : c ≠ 0) : 8 ≤ wt c := by
  obtain ⟨x, rfl⟩ := (synd_eq_zero_iff c).mp hc
  have h4 : 4 ∣ wt (encode x) := four_dvd_wt_encode x
  have hpos : wt (encode x) ≠ 0 := fun h => hne ((wt_eq_zero_iff _).mp h)
  rcases h4 with ⟨m, hm⟩
  by_contra hlt
  have hwt4 : wt (encode x) = 4 := by omega
  have hsplit : wt x + wt (mulA x) = 4 := by
    rw [← wt_encode_split]; exact hwt4
  have hpair : ∀ y : V12, y ≠ 0 → wt y ≤ 2 → 8 ≤ wt y + wt (mulA y) := by
    intro y hy hyle
    have hypos : 1 ≤ wt y := by
      have : wt y ≠ 0 := fun h => hy ((wt_eq_zero_iff y).mp h)
      omega
    have hy_cases : wt y = 1 ∨ wt y = 2 := by omega
    rcases hy_cases with h1 | h2
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hy_eq : y = basis12 i := by
        ext k
        by_cases hk : k = i
        · subst hk
          have hmem : k ∈ supp y := by rw [hi]; simp
          have hne0 : y k ≠ 0 := (Finset.mem_filter.mp hmem).2
          simp [basis12, zmod2_eq_one_of_ne_zero hne0]
        · have hnot : k ∉ supp y := by rw [hi]; simp [hk]
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          simp [basis12, hk, hnot]
      rw [hy_eq, wt_basis12, wt_mulA_basis12]
    · obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp h2
      have hy_eq : y = basis12 i + basis12 j := by
        ext k
        by_cases hki : k = i
        · subst hki
          have hmem : k ∈ supp y := by rw [hs]; simp
          have hne0 : y k ≠ 0 := (Finset.mem_filter.mp hmem).2
          simp [basis12, hij, zmod2_eq_one_of_ne_zero hne0]
        · by_cases hkj : k = j
          · subst hkj
            have hmem : k ∈ supp y := by rw [hs]; simp
            have hne0 : y k ≠ 0 := (Finset.mem_filter.mp hmem).2
            simp [basis12, hki, zmod2_eq_one_of_ne_zero hne0]
          · have hnot : k ∉ supp y := by rw [hs]; simp [hki, hkj]
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [basis12, hki, hkj, hnot]
      have h6 : 6 ≤ wt (mulA y) := by rw [hy_eq]; exact six_le_wt_mulA_pair hij
      omega
  by_cases hx2 : wt x ≤ 2
  · have hx0 : x ≠ 0 := fun h => by subst h; exact hne encode_zero
    have := hpair x hx0 hx2
    omega
  · have hAx2 : wt (mulA x) ≤ 2 := by omega
    have hAx0 : mulA x ≠ 0 := fun h => by
      have : x = 0 := by rw [← mulA_involutive x, h, mulA_zero]
      subst this; exact hne encode_zero
    have h8 := hpair (mulA x) hAx0 hAx2
    rw [mulA_involutive] at h8
    omega

private lemma card_wt_eq (k : ℕ) :
    (Finset.univ.filter fun v : V24 => wt v = k).card = Nat.choose 24 k := by
  let S := Finset.powersetCard k (Finset.univ : Finset (Fin 24))
  have hbij : (Finset.univ.filter fun v : V24 => wt v = k).card = S.card := by
    refine Finset.card_bij (fun v _ => supp v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
    · intro u _ v _ h; exact supp_injective h
    · intro T hT
      have hcard := (Finset.mem_powersetCard.mp hT).2
      refine ⟨indic T, ?_, supp_indic T⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [wt, supp_indic, hcard]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma covering_radius_le_four (v : V24) :
    ∃ u : V24, wt u ≤ 4 ∧ synd (v + u) = 0 := by
  have hcardV12 : Fintype.card V12 = 4096 := by simp [V12]
  let L3 : Finset V24 := Finset.univ.filter fun u => wt u ≤ 3
  let L4 : Finset V24 := Finset.univ.filter fun u => wt u = 4
  have hL3_card : L3.card = 2325 := by
    have hsplit : L3 = (Finset.range 4).biUnion
        (fun k => Finset.univ.filter fun u : V24 => wt u = k) := by
      ext u
      simp only [L3, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h; exact ⟨wt u, by omega, rfl⟩
      · rintro ⟨k, hk, h⟩; omega
    have hdisj : Set.PairwiseDisjoint (Finset.range 4 : Set ℕ)
        (fun k => Finset.univ.filter fun u : V24 => wt u = k) := by
      intro a _ b _ hab
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro u ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.symm.trans hb)
    rw [hsplit, Finset.card_biUnion hdisj]
    simp_rw [card_wt_eq]
    decide
  have hL4_card : L4.card = 10626 := by
    rw [card_wt_eq]
    decide
  have hL3_inj : Set.InjOn synd (L3 : Set V24) := by
    intro u hu w hw heq
    by_contra hne
    have hmem : synd (u + w) = 0 := (synd_eq_iff u w).mp heq
    have hne0 : u + w ≠ 0 := fun h0 => hne (by
      calc u = u + (u + w) := by rw [h0, add_zero]
        _ = (u + u) + w := by rw [add_assoc]
        _ = w := by rw [v24_add_self, zero_add])
    have h8 := min_wt_of_synd_zero hmem hne0
    have hle := wt_add_le u w
    simp only [L3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    omega
  have hImg3_card : (L3.image synd).card = 2325 := by
    rw [Finset.card_image_of_injOn hL3_inj, hL3_card]
  have hDisj34 : Disjoint (L3.image synd) (L4.image synd) := by
    rw [Finset.disjoint_left]
    intro q h3 h4
    rcases Finset.mem_image.mp h3 with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp h4 with ⟨w, hw, heq⟩
    simp only [L3, L4, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    have hne : w ≠ u := fun h => by subst h; omega
    have hmem : synd (w + u) = 0 := (synd_eq_iff w u).mp heq
    have hne0 : w + u ≠ 0 := fun h0 => hne (by
      calc w = w + (w + u) := by rw [h0, add_zero]
        _ = (w + w) + u := by rw [add_assoc]
        _ = u := by rw [v24_add_self, zero_add])
    have h8 := min_wt_of_synd_zero hmem hne0
    have hle := wt_add_le w u
    omega
  have hfiber_le6 : ∀ q ∈ L4.image synd, (L4.filter fun u => synd u = q).card ≤ 6 := by
    intro q _
    let F := L4.filter fun u => synd u = q
    have hpw : Set.PairwiseDisjoint (F : Set V24) supp := by
      intro u hu w hw hne
      show Disjoint (supp u) (supp w)
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      simp only [F, L4, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
      have hmem : synd (u + w) = 0 := (synd_eq_iff u w).mp (hu.2.trans hw.2.symm)
      have hne0 : u + w ≠ 0 := fun h0 => hne (by
        calc u = u + (u + w) := by rw [h0, add_zero]
          _ = (u + u) + w := by rw [add_assoc]
          _ = w := by rw [v24_add_self, zero_add])
      have h8 := min_wt_of_synd_zero hmem hne0
      have hform := wt_add_formula u w
      rw [hu.1, hw.1] at hform
      omega
    have hsum : (F.biUnion supp).card = ∑ u ∈ F, (supp u).card :=
      Finset.card_biUnion hpw
    have h4F : ∑ u ∈ F, (supp u).card = 4 * F.card := by
      have hcard4 : ∀ u ∈ F, (supp u).card = 4 := fun u hu => by
        have hL : u ∈ L4 := (Finset.mem_filter.mp hu).1
        exact (Finset.mem_filter.mp hL).2
      rw [Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
    have hle24 : (F.biUnion supp).card ≤ 24 := by
      calc (F.biUnion supp).card ≤ (Finset.univ : Finset (Fin 24)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 24 := by simp
    show F.card ≤ 6
    omega
  have hImg4_ge : 1771 ≤ (L4.image synd).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := synd) (s := L4) (t := L4.image synd)
      (fun u hu => Finset.mem_image_of_mem synd hu)
    have hbound : ∑ q ∈ L4.image synd, (L4.filter fun u => synd u = q).card ≤
        ∑ _q ∈ L4.image synd, 6 :=
      Finset.sum_le_sum hfiber_le6
    rw [Finset.sum_const, smul_eq_mul] at hbound
    omega
  have hunion_eq : L3.image synd ∪ L4.image synd = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : (L3.image synd ∪ L4.image synd).card ≤ Fintype.card V12 := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hDisj34, hImg3_card, hcardV12] at hle ⊢
    omega
  have hv_mem : synd v ∈ L3.image synd ∪ L4.image synd := by
    rw [hunion_eq]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp hv_mem with h3 | h4
  · rcases Finset.mem_image.mp h3 with ⟨u, hu, heq⟩
    simp only [L3, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨u, by omega, (synd_eq_iff v u).mp heq.symm⟩
  · rcases Finset.mem_image.mp h4 with ⟨u, hu, heq⟩
    simp only [L4, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨u, by omega, (synd_eq_iff v u).mp heq.symm⟩

private def octads : Finset (Finset (Fin 24)) :=
  (Finset.univ.filter fun c : V24 => synd c = 0 ∧ wt c = 8).image supp

end Golay24

/--
**Existence of $S(5, 8, 24)$**: The large Witt design.

Constructed as the octads (supports of weight-$8$ codewords) of the extended binary Golay code
$\mathcal{G}_{24}$.
-/
theorem steiner_system_5_8_24 : Nonempty S(5, 8, 24) := by
  refine ⟨⟨octads, ?_, ?_⟩⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨c, hc, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact hc.2
  · intro R hR
    obtain ⟨u, hu4, hcG⟩ := covering_radius_le_four (indic R)
    let c : V24 := indic R + u
    obtain ⟨x, hx⟩ := (synd_eq_zero_iff c).mp hcG
    have h4c : 4 ∣ wt c := hx ▸ four_dvd_wt_encode x
    have hform : wt c + 2 * (supp (indic R) ∩ supp u).card = wt (indic R) + wt u :=
      wt_add_formula (indic R) u
    have hwtR : wt (indic R) = 5 := by simp [wt, supp_indic, hR]
    have hc_ne0 : c ≠ 0 := by
      intro h0
      have heq : indic R = u := by
        calc indic R = indic R + (indic R + u) := by
              rw [show indic R + u = c from rfl, h0, add_zero]
          _ = (indic R + indic R) + u := by rw [add_assoc]
          _ = u := by rw [v24_add_self, zero_add]
      rw [heq] at hwtR
      omega
    have h8c : 8 ≤ wt c := min_wt_of_synd_zero hcG hc_ne0
    have hwtc8 : wt c = 8 := by
      rcases h4c with ⟨m, hm⟩
      omega
    have hinter0 : (supp (indic R) ∩ supp u).card = 0 := by omega
    have hdisj : Disjoint R (supp u) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, ← supp_indic R]
      exact hinter0
    have hRsub : R ⊆ supp c := by
      intro i hi
      have hnotu : i ∉ supp u := Finset.disjoint_left.mp hdisj hi
      rw [show c = indic R + u from rfl, supp_add_eq_symmDiff, supp_indic]
      exact Finset.mem_symmDiff.mpr (Or.inl ⟨hi, hnotu⟩)
    have hcmem : supp c ∈ octads := by
      unfold octads
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcG, hwtc8⟩, rfl⟩
    have hfilter_eq : octads.filter (R ⊆ ·) = {supp c} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hB, hRB⟩
        by_contra hne
        unfold octads at hB
        rcases Finset.mem_image.mp hB with ⟨c', hc', rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
        have hdiffG : synd (c' + c) = 0 := by rw [synd_add, hc'.1, hcG, add_zero]
        have hdiff_ne0 : c' + c ≠ 0 := fun h0 => hne (by
          have : c' = c := by
            calc c' = c' + (c' + c) := by rw [h0, add_zero]
              _ = (c' + c') + c := by rw [add_assoc]
              _ = c := by rw [v24_add_self, zero_add]
          rw [this])
        have h8d := min_wt_of_synd_zero hdiffG hdiff_ne0
        have hfd := wt_add_formula c' c
        have hsub_inter : R ⊆ supp c' ∩ supp c := Finset.subset_inter hRB hRsub
        have h5le : 5 ≤ (supp c' ∩ supp c).card := by
          rw [← hR]; exact Finset.card_le_card hsub_inter
        rw [hc'.2, hwtc8] at hfd
        omega
      · rintro rfl
        exact ⟨hcmem, hRsub⟩
    rw [hfilter_eq, Finset.card_singleton]

end SteinerSystems
