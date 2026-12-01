module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Tactic

@[expose] public section

namespace SimpleGraph

/-- `IsEdgeColouring H c` asserts that `c : ι → SimpleGraph V` is a partition of the edges
of `H`: the colour classes cover `H` (`H = ⨆ i, c i`) and are pairwise disjoint. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/--
The `k`-colour Ramsey number of a graph `G`: the least `N` such that every `k`-colouring of
the edges of the complete graph on `Fin N` (an edge-colouring `c : Fin k → SimpleGraph (Fin N)`
of `⊤`) contains a monochromatic copy of `G`, i.e. `G ⊑ c i` for some colour `i`.
-/
noncomputable def multicolourRamsey {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Fin k → SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c → ∃ i, G ⊑ c i}

end SimpleGraph

namespace Erdos556

open SimpleGraph

/-- Three-colour Ramsey theorem for cliques with the explicit bound `3 ^ (a + b + c)`. -/
lemma ramsey3 {V : Type*} (col : Fin 3 → SimpleGraph V) :
    ∀ m (sz : Fin 3 → ℕ), ∑ i, sz i = m → ∀ s : Finset V,
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ i, (col i).Adj x y) → 3 ^ m ≤ s.card →
      ∃ i, ∃ t ⊆ s, (col i).IsNClique (sz i) t := by
  classical
  intro m
  induction m with
  | zero =>
    intro sz hsum s _ _
    have h0 : sz 0 = 0 := by
      simp only [Fin.sum_univ_three] at hsum
      omega
    exact ⟨0, ∅, Finset.empty_subset _, by rw [h0]; simp⟩
  | succ m ih =>
    intro sz hsum s hcov hcard
    by_cases h0 : ∃ i, sz i = 0
    · obtain ⟨i, hi⟩ := h0
      exact ⟨i, ∅, Finset.empty_subset _, by rw [hi]; simp⟩
    push Not at h0
    have hpos : 0 < s.card := lt_of_lt_of_le (by positivity) hcard
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    let nb : Fin 3 → Finset V := fun j => (s.erase v).filter (fun w => (col j).Adj v w)
    have hcover : s.erase v ⊆ (nb 0 ∪ nb 1 ∪ nb 2) := by
      intro w hw
      have hw' := Finset.mem_erase.mp hw
      obtain ⟨i, hi⟩ := hcov v hv w hw'.2 (Ne.symm hw'.1)
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
        simp [nb, hw, hi]
    have hs' : (s.erase v).card + 1 = s.card := Finset.card_erase_add_one hv
    have hbig : ∃ j, 3 ^ m ≤ (nb j).card := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le (nb 0 ∪ nb 1) (nb 2)
      have h3 := Finset.card_union_le (nb 0) (nb 1)
      have := hcon 0
      have := hcon 1
      have := hcon 2
      rw [pow_succ] at hcard
      omega
    obtain ⟨j, hj⟩ := hbig
    have hnbs : nb j ⊆ s := fun w hw =>
      Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
    let sz' := Function.update sz j (sz j - 1)
    have hsum' : ∑ i, sz' i = m := by
      have := h0 j
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl <;>
        simp [sz', Fin.sum_univ_three, Function.update_apply] at hsum ⊢ <;> omega
    obtain ⟨i, t, hts, ht⟩ :=
      ih sz' hsum' (nb j) (fun x hx y hy hxy => hcov x (hnbs hx) y (hnbs hy) hxy) hj
    by_cases hij : i = j
    · subst hij
      refine ⟨i, insert v t, ?_, ?_⟩
      · exact Finset.insert_subset hv (hts.trans hnbs)
      · have hins := ht.insert (a := v) (fun b hb => (Finset.mem_filter.mp (hts hb)).2)
        have hsz : sz' i + 1 = sz i := by
          have := h0 i
          simp only [sz', Function.update_self]
          omega
        rw [hsz] at hins
        exact hins
    · refine ⟨i, t, hts.trans hnbs, ?_⟩
      simpa [sz', Function.update_of_ne hij] using ht

/-- Colour class of a pair of block indices. -/
def cls (a b : ℕ) : ℕ := if a = b then 0 else if a / 2 = b / 2 then 1 else 2

lemma cls_comm (a b : ℕ) : cls a b = cls b a := by
  unfold cls
  split_ifs <;> omega

lemma cls_lt (a b : ℕ) : cls a b < 3 := by
  unfold cls
  split_ifs <;> omega

/-- The block colouring induced by a block-index function `p`. -/
def blkCol {V : Type*} (p : V → ℕ) (i : Fin 3) : SimpleGraph V where
  Adj v w := v ≠ w ∧ cls (p v) (p w) = i.val
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [cls_comm]; exact h.2⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

lemma blkCol_adj {V : Type*} (p : V → ℕ) (i : Fin 3) (v w : V) :
    (blkCol p i).Adj v w ↔ v ≠ w ∧ cls (p v) (p w) = i.val := Iff.rfl

lemma blkCol_isEdgeColouring {V : Type*} (p : V → ℕ) :
    (⊤ : SimpleGraph V).IsEdgeColouring (blkCol p) := by
  refine ⟨?_, ?_⟩
  · ext v w
    rw [iSup_adj, top_adj]
    constructor
    · intro h
      exact ⟨⟨cls (p v) (p w), cls_lt _ _⟩, (blkCol_adj p _ v w).mpr ⟨h, rfl⟩⟩
    · rintro ⟨i, h⟩
      exact ((blkCol_adj p i v w).mp h).1
  · intro i j hij
    rw [disjoint_iff]
    ext v w
    simp only [inf_adj, bot_adj, iff_false]
    rintro ⟨h1, h2⟩
    rw [blkCol_adj] at h1 h2
    exact hij (Fin.ext (h1.2.symm.trans h2.2))

lemma copy_adj {V W : Type*} {G : SimpleGraph W} {H : SimpleGraph V} (f : Copy G H) {a b : W}
    (h : G.Adj a b) : H.Adj (f a) (f b) := f.toHom.map_adj h

/-- An odd cycle has no proper 2-colouring. -/
lemma no_bool_coloring (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) (c : (cycleGraph n).Coloring Bool) :
    False := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h := c.odd_length_iff_not_congr (cycleGraph.cycle k)
  rw [cycleGraph.length_cycle] at h
  have := h.mp hodd
  tauto

lemma no_copy_one {V : Type*} (p : V → ℕ) (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) (i : Fin 3)
    (hi : i.val = 1) (f : Copy (cycleGraph n) (blkCol p i)) : False := by
  refine no_bool_coloring n hn hodd (Coloring.mk (fun x => decide (p (f x) % 2 = 0)) ?_)
  intro x y hxy
  have h := (blkCol_adj p i _ _).mp (copy_adj f hxy)
  rw [hi] at h
  have h2 := h.2
  unfold cls at h2
  split_ifs at h2 with ha hb <;> try omega
  have hne : p (f x) % 2 ≠ p (f y) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one (p (f x)) with h3 | h3 <;>
    rcases Nat.mod_two_eq_zero_or_one (p (f y)) with h4 | h4 <;> simp [h3, h4] at hne ⊢

lemma no_copy_two {V : Type*} (p : V → ℕ) (hp : ∀ v, p v < 4) (n : ℕ) (hn : 3 ≤ n)
    (hodd : Odd n) (i : Fin 3) (hi : i.val = 2) (f : Copy (cycleGraph n) (blkCol p i)) :
    False := by
  refine no_bool_coloring n hn hodd (Coloring.mk (fun x => decide (p (f x) < 2)) ?_)
  intro x y hxy
  have h := (blkCol_adj p i _ _).mp (copy_adj f hxy)
  rw [hi] at h
  have h2 := h.2
  have hx := hp (f x)
  have hy := hp (f y)
  unfold cls at h2
  split_ifs at h2 with ha hb <;> try omega
  by_cases h3 : p (f x) < 2 <;> by_cases h4 : p (f y) < 2 <;> simp [h3, h4] <;> omega

/-- In a copy of `cycleGraph n` inside colour `0`, all vertices lie in one block. -/
lemma copy_zero_const {V : Type*} (p : V → ℕ) (n : ℕ) (hn : 3 ≤ n) (i : Fin 3)
    (hi : i.val = 0) (f : Copy (cycleGraph n) (blkCol p i)) :
    ∀ j (hj : j < n), p (f ⟨j, hj⟩) = p (f ⟨0, by omega⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hadj : (cycleGraph (k + 3)).Adj ⟨j + 1, hj⟩ ⟨j, by omega⟩ := by
      simp [cycleGraph_adj, Fin.ext_iff, Fin.sub_val_of_le]
    have h := (blkCol_adj p i _ _).mp (copy_adj f hadj)
    rw [hi] at h
    have h2 := h.2
    unfold cls at h2
    split_ifs at h2 with ha
    rw [ha]
    exact ih (by omega)

theorem erdos_556.variants.odd_lower_bound (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    4 * n - 3 ≤ multicolourRamsey (cycleGraph n) 3 := by
  classical
  unfold multicolourRamsey
  apply le_csInf
  · refine ⟨3 ^ (3 * n), ?_⟩
    intro c hc
    have hcov : ∀ x ∈ (Finset.univ : Finset (Fin (3 ^ (3 * n)))), ∀ y ∈ Finset.univ,
        x ≠ y → ∃ i, (c i).Adj x y := by
      intro x _ y _ hxy
      have h : (⊤ : SimpleGraph (Fin (3 ^ (3 * n)))).Adj x y := (top_adj x y).mpr hxy
      rw [hc.1, iSup_adj] at h
      exact h
    obtain ⟨i, t, -, ht⟩ := ramsey3 c (3 * n) (fun _ => n)
      (by simp) Finset.univ hcov (by simp)
    refine ⟨i, ?_⟩
    have h1 : completeGraph (Fin n) ⊑ c i :=
      (not_cliqueFree_iff_top_isContained n).mp (fun hf => hf t ht)
    exact (IsContained.of_le le_top).trans h1
  · intro N hN
    by_contra hlt
    push Not at hlt
    have hd : 0 < n - 1 := by omega
    let p : Fin N → ℕ := fun v => v.val / (n - 1)
    have hp4 : ∀ v, p v < 4 := by
      intro v
      have := v.isLt
      exact (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    obtain ⟨i, ⟨f⟩⟩ := hN (blkCol p) (blkCol_isEdgeColouring p)
    obtain h | h | h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    · have hconst := copy_zero_const p n hn i h f
      let g : Fin n → Fin (n - 1) := fun x => ⟨(f x).val % (n - 1), Nat.mod_lt _ hd⟩
      have hg : Function.Injective g := by
        intro x y hxy
        have hm : (f x).val % (n - 1) = (f y).val % (n - 1) := congrArg Fin.val hxy
        have hx := hconst x.val x.isLt
        have hy := hconst y.val y.isLt
        have hdx : (f x).val / (n - 1) = (f y).val / (n - 1) := by
          change p (f x) = p (f y)
          rw [show x = ⟨x.val, x.isLt⟩ from rfl, show y = ⟨y.val, y.isLt⟩ from rfl, hx, hy]
        have hfx := Nat.div_add_mod (f x).val (n - 1)
        have hfy := Nat.div_add_mod (f y).val (n - 1)
        have : f x = f y := by
          apply Fin.ext
          rw [← hfx, ← hfy, hdx, hm]
        exact f.injective this
      have := Fintype.card_le_of_injective g hg
      simp only [Fintype.card_fin] at this
      omega
    · exact no_copy_one p n hn hodd i h f
    · exact no_copy_two p hp4 n hn hodd i h f

end Erdos556
