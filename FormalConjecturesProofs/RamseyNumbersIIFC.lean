module

public import Mathlib
public import FormalConjecturesProofs.RamseyNumbersFC

/-!
# Ramsey numbers II: `R(3,6) = 18` and `R(6,6) ≥ 102`

Statements verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/Wikipedia/RamseyNumbers.lean`; `classicalRamsey` and `IsGraphRamsey` come from
`FormalConjecturesProofs.RamseyNumbersFC`.

* `R(6,6) ≥ 102`: the Paley graph on `ZMod 101` (`x ∼ y` iff `x - y` is a nonzero square, by
  Euler's criterion). It is self-complementary via `z ↦ 2z`. A 6-clique can be moved by an
  automorphism `z ↦ (z - x)·t` to one containing `0` and `1`, leaving a 4-clique among the 24 common
  neighbours of `0` and `1`, which a kernel-checked backtracking search (`noClique`) excludes.
* `R(3,6) > 17`: an explicit triangle-free graph on 17 vertices with no independent 6-set, checked
  by the same search.
* `R(3,6) ≤ 18`: a counting proof. For a triangle-free set `S` and `x ∈ S`, deleting the closed
  neighbourhood of `x` removes `2 ∑_{y ∼ x} deg y` from twice the edge count. Summing gives
  `|S| e₂(S) = ∑_x (e₂(S ∖ N[x]) + 2 deg² x)`, and from `R(3,3)=6, R(3,4)=9, R(3,5)=14` this yields
  the minimum edge counts `e(3,4,7) ≥ 6, e(3,4,8) ≥ 10, e(3,5,12) ≥ 20, e(3,5,13) ≥ 26`, hence a
  `(3,6)`-graph on 18 vertices is 5-regular. Then in every non-neighbourhood `M(v)` all the
  inequalities are tight, which pins the number of closed 5-walks through `v` at `104`. The total,
  `18 · 104 = 1872`, must be divisible by 5 (rotating a closed walk has no fixed point), and it is
  not.
-/

@[expose] public section

namespace RamseyNumbersII

/-! ### A kernel-checkable clique search -/

/-- `noClique adj k l = true` certifies that no `k` distinct elements of `l` are pairwise
`adj`-related.  Backtracking: either the head is used (then the rest lies in its
`adj`-neighbourhood) or it is not. -/
def allCons {α : Type*} (f : α → List α → Bool) : List α → Bool
  | [] => true
  | a :: l => f a l && allCons f l

def noClique {α : Type*} (adj : α → α → Bool) : ℕ → List α → Bool
  | 0, _ => false
  | k + 1, l => allCons (fun a r => noClique adj k (r.filter (adj a))) l

theorem noClique_sound {α : Type*} [DecidableEq α] (adj : α → α → Bool) :
    ∀ (k : ℕ) (l : List α), noClique adj k l = true →
      ∀ s : Finset α, s.card = k → (∀ x ∈ s, x ∈ l) →
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = true) → False := by
  intro k
  induction k with
  | zero => intro l h; simp [noClique] at h
  | succ k ih =>
    intro l
    induction l with
    | nil =>
      intro _ s hs hsub _
      obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
      simpa using hsub x hx
    | cons a l ihl =>
      intro h s hs hsub hadj
      simp only [noClique, allCons, Bool.and_eq_true] at h
      by_cases ha : a ∈ s
      · refine ih _ h.1 (s.erase a) (by rw [Finset.card_erase_of_mem ha, hs]; rfl) ?_ ?_
        · intro x hx
          have hxa : x ≠ a := Finset.ne_of_mem_erase hx
          have hxs : x ∈ s := Finset.mem_of_mem_erase hx
          have hx' := hsub x hxs
          rcases List.mem_cons.mp hx' with h' | h'
          · exact absurd h' hxa
          · exact List.mem_filter.mpr ⟨h', hadj a ha x hxs (Ne.symm hxa)⟩
        · intro x hx y hy hxy
          exact hadj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      · refine ihl (by simpa only [noClique] using h.2) s hs ?_ hadj
        intro x hx
        rcases List.mem_cons.mp (hsub x hx) with h' | h'
        · exact absurd (h' ▸ hx) ha
        · exact h'

/-- Turn a `noClique` certificate into `CliqueFree`. -/
theorem cliqueFree_of_noClique {n k : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ x y, G.Adj x y → adj x y = true)
    (h : noClique adj k (List.finRange n) = true) : G.CliqueFree k := by
  classical
  intro s hs
  exact noClique_sound adj k _ h s hs.2 (fun x _ => List.mem_finRange x)
    (fun x hx y hy hxy => hadj x y (hs.1 hx hy hxy))

/-! ### A `(3,6)`-graph on 17 vertices -/

/-- Neighbour lists of a triangle-free graph on 17 vertices with no independent 6-set
(found by a SAT solver; re-checked below by the kernel). -/
def nb17 : List (List ℕ) :=
  [[5, 6, 10, 12, 15], [3, 4, 5, 8, 15], [7, 8, 14, 15], [1, 6, 7, 10, 14],
   [1, 9, 10, 13, 14], [0, 1, 11, 13, 14], [0, 3, 8, 9, 13], [2, 3, 11, 12, 13],
   [1, 2, 6, 10, 12], [4, 6, 11, 12], [0, 3, 4, 8, 11], [5, 7, 9, 10, 16],
   [0, 7, 8, 9, 16], [4, 5, 6, 7, 16], [2, 3, 4, 5, 16], [0, 1, 2, 16],
   [11, 12, 13, 14, 15]]

def adj17 (x y : Fin 17) : Bool := (nb17.getD x.val []).contains y.val

theorem adj17_symm : ∀ x y : Fin 17, adj17 x y = adj17 y x := by decide

theorem adj17_irrefl : ∀ x : Fin 17, adj17 x x = false := by decide

def G17 : SimpleGraph (Fin 17) where
  Adj x y := adj17 x y = true
  symm := ⟨fun x y h => by rw [adj17_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [adj17_irrefl] at h; exact Bool.false_ne_true h⟩

theorem G17_cliqueFree : G17.CliqueFree 3 :=
  cliqueFree_of_noClique G17 adj17 (fun _ _ h => by simpa [G17] using h) (by decide +kernel)

theorem G17_compl_cliqueFree : (G17ᶜ).CliqueFree 6 :=
  cliqueFree_of_noClique _ (fun x y => x != y && !adj17 x y)
    (fun x y h => by
      simp only [SimpleGraph.compl_adj] at h
      simp [h.1, G17] at h ⊢
      exact h)
    (by decide +kernel)

/-! ### The Paley graph on `ZMod 101` -/

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

/-- Quadratic residues mod 101, via Euler's criterion. -/
def qr (d : ZMod 101) : Prop := d ≠ 0 ∧ d ^ 50 = 1

instance : DecidablePred qr := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem qr_neg (d : ZMod 101) : qr (-d) ↔ qr d := by
  unfold qr
  rw [neg_ne_zero, show (50 : ℕ) = 2 * 25 by rfl, pow_mul, pow_mul, neg_sq]

theorem qr_mul {t : ZMod 101} (ht : qr t) (d : ZMod 101) : qr (d * t) ↔ qr d := by
  unfold qr at *
  rw [mul_pow, ht.2, mul_one, mul_ne_zero_iff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ht.1⟩, h.2⟩⟩

theorem qr_two_mul : ∀ d : ZMod 101, d ≠ 0 → (qr (2 * d) ↔ ¬ qr d) := by decide +kernel

def paley : SimpleGraph (ZMod 101) where
  Adj x y := x ≠ y ∧ qr (x - y)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [← neg_sub, qr_neg]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance : DecidableRel paley.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def paleyB (x y : ZMod 101) : Bool := decide (paley.Adj x y)

/-- Common neighbours of `0` and `1`. -/
def common01 : List (ZMod 101) :=
  (List.finRange 101).filter (fun z => paleyB 0 z && paleyB 1 z)

theorem common01_noClique : noClique paleyB 4 common01 = true := by decide +kernel

theorem exists_inv : ∀ d : ZMod 101, d ≠ 0 → ∃ t, t * d = 1 := by decide +kernel

theorem paley_cliqueFree : paley.CliqueFree 6 := by
  classical
  intro s hs
  obtain ⟨hcl, hcard⟩ := hs
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  have hadj : paley.Adj y x := hcl hy hx (Ne.symm hxy)
  obtain ⟨t, ht⟩ := exists_inv (y - x) (sub_ne_zero.mpr (Ne.symm hxy))
  have hqt : qr t := by
    have : qr (t * (y - x)) := by rw [ht]; decide
    exact (qr_mul hadj.2 t).mp this
  have ht0 : t ≠ 0 := hqt.1
  let φ : ZMod 101 → ZMod 101 := fun z => (z - x) * t
  have hφinj : Function.Injective φ := by
    intro z w h
    have := mul_right_cancel₀ ht0 h
    simpa using this
  have hφadj : ∀ z w, paley.Adj z w → paley.Adj (φ z) (φ w) := by
    intro z w h
    refine ⟨fun e => h.1 (hφinj e), ?_⟩
    have : φ z - φ w = (z - w) * t := by simp only [φ]; ring
    rw [this, qr_mul hqt]
    exact h.2
  have hφx : φ x = 0 := by simp [φ]
  have hφy : φ y = 1 := by simp only [φ]; rw [mul_comm]; exact ht
  let s' := ((s.erase x).erase y).map ⟨φ, hφinj⟩
  have hs'card : s'.card = 4 := by
    simp only [s', Finset.card_map]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
      Finset.card_erase_of_mem hx, hcard]
  refine noClique_sound paleyB 4 common01 common01_noClique s' hs'card ?_ ?_
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    have hwy : w ≠ y := Finset.ne_of_mem_erase hw
    have hwx : w ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
    have hws : w ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
    have h0 := hφadj x w (hcl hx hws (Ne.symm hwx))
    have h1 := hφadj y w (hcl hy hws (Ne.symm hwy))
    rw [hφx] at h0
    rw [hφy] at h1
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    simp only [paleyB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h0, h1⟩
  · intro z hz w hw hzw
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    have hz's : z' ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz')
    have hw's : w' ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')
    have hne : z' ≠ w' := fun e => hzw (by rw [e])
    simp only [paleyB, decide_eq_true_eq]
    exact hφadj z' w' (hcl hz's hw's hne)

theorem paley_compl_cliqueFree : (paleyᶜ).CliqueFree 6 := by
  classical
  have h2 : Function.Injective (fun z : ZMod 101 => 2 * z) := by
    intro z w h
    have h' : (51 : ZMod 101) * (2 * z) = 51 * (2 * w) := by simp only at h; rw [h]
    have e : ∀ u : ZMod 101, (51 : ZMod 101) * (2 * u) = u := by
      intro u; rw [← mul_assoc]; exact (by decide : (51 : ZMod 101) * 2 = 1) ▸ one_mul u
    rwa [e, e] at h'
  intro s hs
  refine paley_cliqueFree (s.map ⟨_, h2⟩) ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
  intro a ha b hb hab
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at ha hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  have hne : a' ≠ b' := fun e => hab (by rw [e])
  have hc := hs.1 ha' hb' hne
  rw [SimpleGraph.compl_adj] at hc
  refine ⟨hab, ?_⟩
  rw [show 2 * a' - 2 * b' = 2 * (a' - b') by ring, qr_two_mul _ (sub_ne_zero.mpr hne)]
  exact fun h => hc.2 ⟨hne, h⟩


/-! ### Counting in triangle-free graphs -/

section Counting

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of ordered adjacent pairs in `A × B`. -/
def pc (A B : Finset V) : ℕ := ∑ a ∈ A, (B.filter (G.Adj a)).card

/-- Degree of `x` inside `S`. -/
def dg (S : Finset V) (x : V) : ℕ := (S.filter (G.Adj x)).card

/-- Twice the number of edges inside `S`. -/
def e2 (S : Finset V) : ℕ := pc G S S

/-- `S` contains no independent `k`-set. -/
def NoIndep (k : ℕ) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.card = k → ∃ a ∈ T, ∃ b ∈ T, G.Adj a b

/-- The non-neighbourhood of `x` inside `S` (with `x` removed). -/
def nn (S : Finset V) (x : V) : Finset V := S \ insert x (S.filter (G.Adj x))

variable {G}

theorem e2_eq_sum (S : Finset V) : e2 G S = ∑ x ∈ S, dg G S x := rfl

theorem pc_comm (A B : Finset V) : pc G A B = pc G B A := by
  unfold pc
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  simp only [G.adj_comm]

theorem pc_union_left {A B : Finset V} (C : Finset V) (h : Disjoint A B) :
    pc G (A ∪ B) C = pc G A C + pc G B C := Finset.sum_union h

theorem pc_union_right (A : Finset V) {B C : Finset V} (h : Disjoint B C) :
    pc G A (B ∪ C) = pc G A B + pc G A C := by
  rw [pc_comm, pc_union_left _ h, pc_comm B, pc_comm C]

theorem pc_singleton (x : V) (B : Finset V) : pc G {x} B = dg G B x := Finset.sum_singleton _ _

theorem pc_eq_zero {A B : Finset V} (h : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : pc G A B = 0 := by
  unfold pc
  refine Finset.sum_eq_zero (fun a ha => ?_)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun b hb => h a ha b hb

theorem pc_eq_sum_dg (A B : Finset V) : pc G A B = ∑ a ∈ A, dg G B a := rfl

/-- Swapping a double sum over adjacent pairs. -/
theorem sum_sum_nbr (S : Finset V) (f : V → ℕ) :
    ∑ x ∈ S, ∑ y ∈ S.filter (G.Adj x), f y = ∑ y ∈ S, dg G S y * f y := by
  simp only [dg, Finset.sum_filter, Finset.card_filter, Finset.sum_mul, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  simp only [G.adj_comm]

variable (hT : G.CliqueFree 3)
include hT

theorem no_tri {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  refine hT {a, b, c} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | exact SimpleGraph.Adj.symm ‹_›
  · rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact G.ne_of_adj hbc
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨G.ne_of_adj hab, G.ne_of_adj hac⟩

/-- The deletion identity: removing the closed neighbourhood of `x` from `S` removes
`2 ∑_{y ∼ x} deg_S y` from twice the edge count. -/
theorem e2_delete {S : Finset V} {x : V} (hx : x ∈ S) :
    e2 G S = e2 G (nn G S x) + 2 * ∑ y ∈ S.filter (G.Adj x), dg G S y := by
  set N := S.filter (G.Adj x) with hN
  set T := nn G S x with hTdef
  have hxN : x ∉ N := fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2
  have hU : insert x N ⊆ S := Finset.insert_subset hx (Finset.filter_subset _ _)
  have hS : S = T ∪ insert x N := (Finset.sdiff_union_of_subset hU).symm
  have hTU : Disjoint T (insert x N) := Finset.sdiff_disjoint
  have hxNd : Disjoint ({x} : Finset V) N := Finset.disjoint_singleton_left.mpr hxN
  have hins : insert x N = {x} ∪ N := Finset.insert_eq x N
  have hNN : pc G N N = 0 := pc_eq_zero (fun a ha b hb hab =>
    no_tri hT (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2)
  have hTx : pc G T {x} = 0 := pc_eq_zero (fun a ha b hb hab => by
    rw [Finset.mem_singleton] at hb; subst hb
    have ha' := Finset.mem_sdiff.mp ha
    exact ha'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha'.1, hab.symm⟩)))
  have hxx : pc G {x} {x} = 0 := pc_eq_zero (fun a ha b hb hab => by
    rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact G.loopless.irrefl _ hab)
  have hxN' : pc G {x} N = N.card := by
    rw [pc_singleton, dg, Finset.filter_true_of_mem]
    intro y hy; exact (Finset.mem_filter.mp hy).2
  have hsum : ∑ y ∈ N, dg G S y = pc G N S := rfl
  rw [hsum]
  have hlu : ∀ C, pc G (T ∪ ({x} ∪ N)) C = pc G T C + pc G {x} C + pc G N C := fun C => by
    rw [pc_union_left _ (hins ▸ hTU), pc_union_left _ hxNd, add_assoc]
  have hru : ∀ C, pc G C (T ∪ ({x} ∪ N)) = pc G C T + pc G C {x} + pc G C N := fun C => by
    rw [pc_union_right _ (hins ▸ hTU), pc_union_right _ hxNd, add_assoc]
  have hxN'' : pc G N {x} = N.card := by rw [pc_comm]; exact hxN'
  have hTN : pc G T N = pc G N T := pc_comm _ _
  have hxT : pc G {x} T = 0 := by rw [pc_comm]; exact hTx
  rw [e2, e2, hS, hins, hlu, hru, hru, hru]
  rw [hNN, hTx, hxx, hxN', hxN'', hTN, hxT]
  ring

/-- Summing the deletion identity over `x ∈ S`. -/
theorem sum_e2_delete (S : Finset V) :
    S.card * e2 G S = ∑ x ∈ S, (e2 G (nn G S x) + 2 * dg G S x ^ 2) := by
  have h1 : ∑ x ∈ S, (e2 G (nn G S x) + 2 * ∑ y ∈ S.filter (G.Adj x), dg G S y)
      = ∑ x ∈ S, e2 G S := Finset.sum_congr rfl (fun x hx => (e2_delete hT hx).symm)
  rw [Finset.sum_const, smul_eq_mul] at h1
  rw [← h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sum_nbr]
  simp only [sq]

omit hT in
theorem nn_card {S : Finset V} {x : V} (hx : x ∈ S) :
    (nn G S x).card = S.card - 1 - dg G S x := by
  have hxN : x ∉ S.filter (G.Adj x) := fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2
  have hU : insert x (S.filter (G.Adj x)) ⊆ S :=
    Finset.insert_subset hx (Finset.filter_subset _ _)
  rw [nn, Finset.card_sdiff_of_subset hU, Finset.card_insert_of_notMem hxN, dg]
  omega

/-- Neighbourhoods are independent, so their size is below the independence bound. -/
theorem dg_lt {k : ℕ} {S : Finset V} (h : NoIndep G k S) (x : V) : dg G S x < k := by
  by_contra hc
  push Not at hc
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨a, ha, b, hb, hab⟩ := h T (hTS.trans (Finset.filter_subset _ _)) hTc
  exact no_tri hT (Finset.mem_filter.mp (hTS ha)).2 hab (Finset.mem_filter.mp (hTS hb)).2

omit hT in
theorem noIndep_nn {k : ℕ} {S : Finset V} (h : NoIndep G (k + 1) S) {x : V} (hx : x ∈ S) :
    NoIndep G k (nn G S x) := by
  intro T hTS hTc
  have hxT : x ∉ T := fun hxT => (Finset.mem_sdiff.mp (hTS hxT)).2 (Finset.mem_insert_self _ _)
  obtain ⟨a, ha, b, hb, hab⟩ := h (insert x T)
    (Finset.insert_subset hx (hTS.trans Finset.sdiff_subset))
    (by rw [Finset.card_insert_of_notMem hxT, hTc])
  have key : ∀ c ∈ T, ¬ G.Adj x c := fun c hc hxc =>
    (Finset.mem_sdiff.mp (hTS hc)).2 (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hTS hc)).1, hxc⟩))
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd hab (G.loopless.irrefl _)
    · exact absurd hab (key b hb')
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd (hab.symm) (key a ha')
    · exact ⟨a, ha', b, hb', hab⟩

omit hT in
theorem noIndep_mono {k : ℕ} {S S' : Finset V} (h : NoIndep G k S) (hS : S' ⊆ S) :
    NoIndep G k S' := fun T hT hc => h T (hT.trans hS) hc

end Counting

/-! ### Small Ramsey numbers as size bounds, and minimum edge counts -/

section Levels

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem classicalRamsey_eq_sInf' (k l : ℕ) :
    SimpleGraph.classicalRamsey k l = sInf {n : ℕ | RamseyNumbers.IsGraphRamsey n k l} := by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, RamseyNumbers.IsGraphRamsey, not_and_or,
    SimpleGraph.not_cliqueFree_iff_top_isContained]

theorem isGraphRamsey_of_eq {k l N : ℕ} (h : SimpleGraph.classicalRamsey k l = N) (hN : 0 < N) :
    RamseyNumbers.IsGraphRamsey N k l := by
  rw [classicalRamsey_eq_sInf'] at h
  have hne := Nat.nonempty_of_pos_sInf (h ▸ hN)
  exact h ▸ Nat.sInf_mem hne

/-- Transfer a Ramsey property of `Fin N` to any large enough vertex set. -/
theorem card_lt_of_isGraphRamsey {N l : ℕ} (hR : RamseyNumbers.IsGraphRamsey N 3 l)
    (hT : G.CliqueFree 3) {S : Finset V} (hS : NoIndep G l S) : S.card < N := by
  by_contra hc
  push Not at hc
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hc
  let e : Fin N ≃ T := (T.equivFin.trans (finCongr hTc)).symm
  let f : Fin N ↪ V := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
  refine hR (G.comap f) ⟨SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained
    hT, ?_⟩
  intro s hs
  obtain ⟨a, ha, b, hb, hab⟩ := hS (s.map f)
    (fun z hz => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
      exact hTS (e i).2)
    (by rw [Finset.card_map, hs.2])
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  have hij : i ≠ j := fun h => G.loopless.irrefl _ (h ▸ hab)
  have := hs.1 hi hj hij
  rw [SimpleGraph.compl_adj] at this
  exact this.2 hab

theorem card_le_5 (hT : G.CliqueFree 3) {S : Finset V} (hS : NoIndep G 3 S) : S.card ≤ 5 :=
  Nat.lt_succ_iff.mp (card_lt_of_isGraphRamsey
    (isGraphRamsey_of_eq RamseyNumbers.ramsey_number_three_three (by norm_num)) hT hS)

theorem card_le_8 (hT : G.CliqueFree 3) {S : Finset V} (hS : NoIndep G 4 S) : S.card ≤ 8 :=
  Nat.lt_succ_iff.mp (card_lt_of_isGraphRamsey
    (isGraphRamsey_of_eq RamseyNumbers.ramsey_number_three_four (by norm_num)) hT hS)

theorem card_le_13 (hT : G.CliqueFree 3) {S : Finset V} (hS : NoIndep G 5 S) : S.card ≤ 13 :=
  Nat.lt_succ_iff.mp (card_lt_of_isGraphRamsey
    (isGraphRamsey_of_eq RamseyNumbers.ramsey_number_three_five (by norm_num)) hT hS)

theorem adj_of_noIndep2 {T : Finset V} (h : NoIndep G 2 T) {a b : V} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≠ b) : G.Adj a b := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h {a, b} (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    (Finset.card_pair hab)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd hpq (G.loopless.irrefl _)
  · exact hpq
  · exact hpq.symm
  · exact absurd hpq (G.loopless.irrefl _)

/-- `e(3,3,m) ≥ m(m-3)/2`. -/
theorem e2_33 (hT : G.CliqueFree 3) {S : Finset V} (h : NoIndep G 3 S) :
    S.card * (S.card - 3) ≤ e2 G S := by
  rw [e2_eq_sum]
  have hd : ∀ x ∈ S, S.card - 3 ≤ dg G S x := by
    intro x hx
    have hn := noIndep_nn h hx
    have hc : (nn G S x).card ≤ 2 := by
      by_contra hc
      push Not at hc
      obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.mp hc
      exact no_tri hT (adj_of_noIndep2 hn ha hb hab) (adj_of_noIndep2 hn hb hc' hbc)
        (adj_of_noIndep2 hn ha hc' hac)
    rw [nn_card hx] at hc
    omega
  calc S.card * (S.card - 3) = ∑ _x ∈ S, (S.card - 3) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, dg G S x := Finset.sum_le_sum hd

/-- Summed per-vertex inequality. -/
theorem level (hT : G.CliqueFree 3) {S : Finset V} (a b : ℕ)
    (h : ∀ x ∈ S, a + b * dg G S x ≤ e2 G (nn G S x) + 2 * dg G S x ^ 2) :
    a * S.card + b * e2 G S ≤ S.card * e2 G S := by
  rw [sum_e2_delete hT S, e2_eq_sum S, Finset.mul_sum]
  calc a * S.card + ∑ x ∈ S, b * dg G S x = ∑ x ∈ S, (a + b * dg G S x) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum h

theorem e2_34_8 (hT : G.CliqueFree 3) {S : Finset V} (h : NoIndep G 4 S) (hS : S.card = 8) :
    20 ≤ e2 G S := by
  have := level hT 10 4 (S := S) (fun x hx => by
    have hd := dg_lt hT h x
    have hn := noIndep_nn h hx
    have hc := nn_card (G := G) hx
    have h5 := card_le_5 hT hn
    have hE := e2_33 hT hn
    rw [hc, hS] at h5 hE
    interval_cases hdx : dg G S x <;> simp_all)
  rw [hS] at this
  omega

theorem e2_34_7 (hT : G.CliqueFree 3) {S : Finset V} (h : NoIndep G 4 S) (hS : S.card = 7) :
    12 ≤ e2 G S := by
  have := level hT 12 0 (S := S) (fun x hx => by
    have hd := dg_lt hT h x
    have hn := noIndep_nn h hx
    have hc := nn_card (G := G) hx
    have h5 := card_le_5 hT hn
    have hE := e2_33 hT hn
    rw [hc, hS] at h5 hE
    interval_cases hdx : dg G S x <;> simp_all)
  rw [hS] at this
  omega

theorem e2_35_12 (hT : G.CliqueFree 3) {S : Finset V} (h : NoIndep G 5 S) (hS : S.card = 12) :
    40 ≤ e2 G S := by
  have := level hT 20 6 (S := S) (fun x hx => by
    have hd := dg_lt hT h x
    have hn := noIndep_nn h hx
    have hc := nn_card (G := G) hx
    have h8 := card_le_8 hT hn
    rw [hc, hS] at h8
    interval_cases hdx : dg G S x
    · omega
    · omega
    · omega
    · have := e2_34_8 hT hn (by rw [hc, hS])
      omega
    · have := e2_34_7 hT hn (by rw [hc, hS])
      omega)
  rw [hS] at this
  omega

theorem e2_35_13 (hT : G.CliqueFree 3) {S : Finset V} (h : NoIndep G 5 S) (hS : S.card = 13) :
    52 ≤ e2 G S := by
  have := level hT 52 0 (S := S) (fun x hx => by
    have hd := dg_lt hT h x
    have hn := noIndep_nn h hx
    have hc := nn_card (G := G) hx
    have h8 := card_le_8 hT hn
    rw [hc, hS] at h8
    interval_cases hdx : dg G S x
    · omega
    · omega
    · omega
    · omega
    · have := e2_34_8 hT hn (by rw [hc, hS])
      omega)
  rw [hS] at this
  omega

end Levels

/-! ### `R(3,6) ≤ 18` -/

section Main

variable {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]

/-- Each "each term ≤ bound and the total is the maximum" step. -/
theorem eq_of_sum_eq {s : Finset (Fin 18)} {f : Fin 18 → ℕ} {B : ℕ} (hle : ∀ x ∈ s, f x ≤ B)
    (hsum : B * s.card ≤ ∑ x ∈ s, f x) : ∀ x ∈ s, f x = B := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, hne⟩ := hc
  have hlt : ∑ y ∈ s, f y < ∑ _y ∈ s, B :=
    Finset.sum_lt_sum hle ⟨x, hx, lt_of_le_of_ne (hle x hx) hne⟩
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt
  omega

/-- In a `(3,6)`-graph on 18 vertices every degree is `5`. -/
theorem dg_eq_five (hT : G.CliqueFree 3) (h : NoIndep G 6 Finset.univ) :
    ∀ v, dg G Finset.univ v = 5 := by
  have hlev := level hT 60 6 (S := Finset.univ) (fun x hx => by
    have hd := dg_lt hT h x
    have hn := noIndep_nn h hx
    have hc := nn_card (G := G) hx
    have h13 := card_le_13 hT hn
    rw [hc, Finset.card_univ, Fintype.card_fin] at h13
    interval_cases hdx : dg G Finset.univ x
    · omega
    · omega
    · omega
    · omega
    · have := e2_35_13 hT hn (by rw [hc, Finset.card_univ, Fintype.card_fin])
      omega
    · have := e2_35_12 hT hn (by rw [hc, Finset.card_univ, Fintype.card_fin])
      omega)
  rw [Finset.card_univ, Fintype.card_fin] at hlev
  have h90 : 90 ≤ ∑ x ∈ Finset.univ, dg G Finset.univ x := by
    rw [← e2_eq_sum]; omega
  have := eq_of_sum_eq (fun x _ => Nat.lt_succ_iff.mp (dg_lt hT h x))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact h90)
  exact fun v => this v (Finset.mem_univ v)

/-- Number of common neighbours of `v` and `z`. -/
def cc (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj] (v z : Fin 18) : ℕ :=
  dg G (Finset.univ.filter (G.Adj v)) z

/-- Closed-walk weight at `v`: `∑_{x ∼ y} cc v x * cc v y`. -/
def W (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj] (v : Fin 18) : ℕ :=
  ∑ x, ∑ y, if G.Adj x y then cc G v x * cc G v y else 0

/-- Degree decomposition along `univ = M ∪ ({v} ∪ N)`. -/
theorem dg_split (v z : Fin 18) :
    dg G Finset.univ z = dg G (nn G Finset.univ v) z + dg G {v} z +
      dg G (Finset.univ.filter (G.Adj v)) z := by
  set N := Finset.univ.filter (G.Adj v)
  have hxN : v ∉ N := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hU : insert v N ⊆ Finset.univ := Finset.subset_univ _
  have hS : (Finset.univ : Finset (Fin 18)) = nn G Finset.univ v ∪ ({v} ∪ N) := by
    rw [← Finset.insert_eq]; exact (Finset.sdiff_union_of_subset hU).symm
  have hd1 : Disjoint (nn G Finset.univ v) ({v} ∪ N) := by
    rw [← Finset.insert_eq]; exact Finset.sdiff_disjoint
  have hd2 : Disjoint ({v} : Finset (Fin 18)) N := Finset.disjoint_singleton_left.mpr hxN
  rw [← pc_singleton, ← pc_singleton, ← pc_singleton, ← pc_singleton]
  conv_lhs => rw [hS]
  rw [pc_union_right _ hd1, pc_union_right _ hd2, add_assoc]

theorem cc_eq_zero_of_adj (hT : G.CliqueFree 3) {v z : Fin 18} (hz : G.Adj v z) : cc G v z = 0 := by
  rw [cc, dg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha hza
  exact no_tri hT (Finset.mem_filter.mp ha).2 hza.symm hz

theorem mem_nn {v x : Fin 18} : x ∈ nn G Finset.univ v ↔ x ≠ v ∧ ¬ G.Adj v x := by
  simp [nn, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter]

/-- The local computation: `W v = 104` for every vertex. -/
theorem W_eq (hT : G.CliqueFree 3) (h : NoIndep G 6 Finset.univ) (v : Fin 18) : W G v = 104 := by
  have h5 := dg_eq_five hT h
  set N := Finset.univ.filter (G.Adj v) with hNdef
  set M := nn G Finset.univ v with hMdef
  have hNcard : N.card = 5 := h5 v
  have hMcard : M.card = 12 := by
    rw [hMdef, nn_card (Finset.mem_univ v), h5 v, Finset.card_univ, Fintype.card_fin]
  have hM5 : NoIndep G 5 M := noIndep_nn h (Finset.mem_univ v)
  -- degrees inside `M`
  have hvM : ∀ x ∈ M, dg G {v} x = 0 := by
    intro x hx
    rw [dg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hxa
    rw [Finset.mem_singleton] at ha; subst ha
    exact (mem_nn.mp hx).2 hxa.symm
  have hsplit : ∀ x ∈ M, dg G M x + cc G v x = 5 := by
    intro x hx
    have := dg_split (G := G) v x
    rw [← hNdef, ← hMdef, h5 x, hvM x hx] at this
    show dg G M x + dg G N x = 5
    omega
  have hdM4 : ∀ x ∈ M, dg G M x ≤ 4 := fun x _ => Nat.lt_succ_iff.mp (dg_lt hT hM5 x)
  have hdM3 : ∀ x ∈ M, 3 ≤ dg G M x := by
    intro x hx
    have := card_le_8 hT (noIndep_nn hM5 hx)
    rw [nn_card hx, hMcard] at this
    omega
  -- `∑_{x ∈ M} cc v x = 20`
  have hNM : ∀ u ∈ N, dg G M u = 4 := by
    intro u hu
    have hvu : G.Adj v u := (Finset.mem_filter.mp hu).2
    have := dg_split (G := G) v u
    rw [← hNdef, ← hMdef] at this
    have h1 : dg G {v} u = 1 := by
      rw [dg, Finset.card_eq_one]
      exact ⟨v, by ext a; simp [Finset.mem_filter]; intro ha; subst ha; exact hvu.symm⟩
    have h0 : dg G N u = 0 := by
      rw [dg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hua
      exact no_tri hT hvu hua (Finset.mem_filter.mp ha).2
    rw [h5 u, h1, h0] at this
    omega
  have hc20 : ∑ x ∈ M, cc G v x = 20 := by
    have : ∑ x ∈ M, cc G v x = pc G M N := rfl
    rw [this, pc_comm, pc_eq_sum_dg, Finset.sum_congr rfl hNM, Finset.sum_const, hNcard]
    rfl
  have he2M : e2 G M = 40 := by
    have hs : ∑ x ∈ M, (dg G M x + cc G v x) = ∑ _x ∈ M, 5 := Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, hc20, Finset.sum_const, hMcard, smul_eq_mul] at hs
    rw [e2_eq_sum]; omega
  -- the per-vertex bound `Q x + 4 cc v x ≤ 18`
  have hQ : ∀ x ∈ M, (∑ y ∈ M.filter (G.Adj x), dg G M y) + 4 * cc G v x ≤ 18 := by
    intro x hx
    have hdel := e2_delete hT hx (S := M)
    have hn := noIndep_nn hM5 hx
    have hc := nn_card (G := G) hx
    rw [hMcard] at hc
    have hs := hsplit x hx
    have h3 := hdM3 x hx
    have h4 := hdM4 x hx
    rw [he2M] at hdel
    rcases (show dg G M x = 3 ∨ dg G M x = 4 by omega) with hd | hd
    · have := e2_34_8 hT hn (by rw [hc, hd])
      omega
    · have := e2_34_7 hT hn (by rw [hc, hd])
      omega
  have hsq : ∑ y ∈ M, dg G M y * dg G M y = 136 := by
    have hp : ∀ y ∈ M, dg G M y * dg G M y + 7 * cc G v y = 23 := by
      intro y hy
      have := hsplit y hy; have := hdM3 y hy; have := hdM4 y hy
      rcases (show dg G M y = 3 ∨ dg G M y = 4 by omega) with hd | hd <;>
        rw [hd] <;> omega
    have hs : ∑ y ∈ M, (dg G M y * dg G M y + 7 * cc G v y) = ∑ _y ∈ M, 23 :=
      Finset.sum_congr rfl hp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc20, Finset.sum_const, hMcard,
      smul_eq_mul] at hs
    omega
  have hQeq := eq_of_sum_eq hQ (by
    rw [Finset.sum_add_distrib, sum_sum_nbr, hsq, ← Finset.mul_sum, hc20, hMcard]; norm_num)
  -- inner sums of `cc`
  have hinner : ∀ x ∈ M, ∑ y ∈ M.filter (G.Adj x), cc G v y + cc G v x = 7 := by
    intro x hx
    have hs : ∑ y ∈ M.filter (G.Adj x), (dg G M y + cc G v y) =
        ∑ _y ∈ M.filter (G.Adj x), 5 :=
      Finset.sum_congr rfl (fun y hy => hsplit y (Finset.mem_filter.mp hy).1)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    have hq := hQeq x hx
    have hd : (M.filter (G.Adj x)).card = dg G M x := rfl
    have := hsplit x hx
    omega
  -- restrict `W v` to `M`
  have hW : W G v = ∑ x ∈ M, cc G v x * ∑ y ∈ M.filter (G.Adj x), cc G v y := by
    rw [W]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ M)]
    · refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ M))
      intro y hy hyM
      have hxy := (Finset.mem_filter.mp hy).2
      have hy' : y = v ∨ G.Adj v y := by
        by_contra hc; push Not at hc; exact hyM (Finset.mem_filter.mpr ⟨mem_nn.mpr hc, hxy⟩)
      rcases hy' with rfl | hvy
      · exact absurd hxy.symm (mem_nn.mp hx).2
      · rw [cc_eq_zero_of_adj hT hvy, mul_zero]
    · intro x _ hxM
      have hx' : x = v ∨ G.Adj v x := by
        by_contra hc; push Not at hc; exact hxM (mem_nn.mpr hc)
      refine Finset.sum_eq_zero (fun y _ => ?_)
      split_ifs with hxy
      · rcases hx' with rfl | hvx
        · rw [cc_eq_zero_of_adj hT hxy, mul_zero]
        · rw [cc_eq_zero_of_adj hT hvx, zero_mul]
      · rfl
  rw [hW]
  have : ∀ x ∈ M, cc G v x * ∑ y ∈ M.filter (G.Adj x), cc G v y = 4 * cc G v x + 2 := by
    intro x hx
    have hi := hinner x hx
    have := hsplit x hx; have := hdM3 x hx; have := hdM4 x hx
    rcases (show cc G v x = 1 ∨ cc G v x = 2 by omega) with hcx | hcx <;>
      rw [hcx] at hi ⊢ <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, hc20,
    Finset.sum_const, hMcard]
  rfl

end Main

/-! ### Closed 5-walks: the count is `∑ W = 1872`, yet rotation makes it divisible by 5 -/

section Walks

variable (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]

abbrev Tup := Fin 18 × Fin 18 × Fin 18 × Fin 18 × Fin 18

/-- `(v, x, y, a, b)` encodes the closed walk `v → a → x → y → b → v`. -/
def IsCW (t : Tup) : Prop :=
  G.Adj t.1 t.2.2.2.1 ∧ G.Adj t.2.2.2.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
    G.Adj t.2.2.1 t.2.2.2.2 ∧ G.Adj t.2.2.2.2 t.1

instance : DecidablePred (IsCW G) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem cc_eq_sum (v z : Fin 18) :
    cc G v z = ∑ a, if G.Adj v a ∧ G.Adj z a then 1 else 0 := by
  rw [cc, dg, Finset.filter_filter, Finset.card_filter]

theorem card_cw_eq : (Finset.univ.filter (IsCW G)).card = ∑ v, W G v := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [W]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [cc_eq_sum, cc_eq_sum, Finset.sum_mul_sum]
  split_ifs with hxy
  · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [IsCW, G.adj_comm x a, G.adj_comm y b, G.adj_comm b v, hxy, true_and]
    by_cases h1 : G.Adj v a <;> by_cases h2 : G.Adj a x <;> by_cases h3 : G.Adj v b <;>
      by_cases h4 : G.Adj b y <;> simp [h1, h2, h3, h4]
  · refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
    simp only [IsCW, hxy, false_and, and_false, ite_false]

/-- Rotation of a closed walk. -/
def rotF (t : Tup) : Tup := (t.2.2.2.1, t.2.2.1, t.2.2.2.2, t.2.1, t.1)

def rotI (t : Tup) : Tup := (t.2.2.2.2, t.2.2.2.1, t.2.1, t.1, t.2.2.1)

def rot : Equiv.Perm {t : Tup // IsCW G t} where
  toFun t := ⟨rotF t.1, by
    obtain ⟨⟨v, x, y, a, b⟩, h1, h2, h3, h4, h5⟩ := t
    exact ⟨h2, h3, h4, h5, h1⟩⟩
  invFun t := ⟨rotI t.1, by
    obtain ⟨⟨v, x, y, a, b⟩, h1, h2, h3, h4, h5⟩ := t
    exact ⟨h5, h1, h2, h3, h4⟩⟩
  left_inv t := rfl
  right_inv t := rfl

omit [DecidableRel G.Adj] in
theorem rot_pow_five : rot G ^ 5 = 1 := Equiv.ext fun _ => rfl

theorem five_dvd_card_cw : 5 ∣ (Finset.univ.filter (IsCW G)).card := by
  classical
  have hp : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := Equiv.Perm.card_compl_support_modEq (p := 5) (n := 1) (σ := rot G)
    (by rw [pow_one]; exact rot_pow_five G)
  have hempty : (rot G).supportᶜ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at ht
    have h1 : t.1.2.2.2.1 = t.1.1 := congrArg (fun s => s.1.1) ht
    have hv := t.2.1
    rw [h1] at hv
    exact G.loopless.irrefl _ hv
  rw [hempty, Finset.card_empty, Fintype.card_subtype] at h
  exact Nat.modEq_zero_iff_dvd.mp h.symm

end Walks

theorem isGraphRamsey_18_3_6 : RamseyNumbers.IsGraphRamsey 18 3 6 := by
  intro G ⟨hG, hGc⟩
  classical
  have hN : NoIndep G 6 Finset.univ := by
    intro T _ hTc
    by_contra hc
    push Not at hc
    refine hGc T ⟨?_, hTc⟩
    intro a ha b hb hab
    rw [SimpleGraph.compl_adj]
    exact ⟨hab, hc a ha b hb⟩
  have h1 := card_cw_eq G
  have h2 := five_dvd_card_cw G
  rw [Finset.sum_congr rfl (fun v _ => W_eq hG hN v), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at h1
  rw [h1] at h2
  norm_num at h2

theorem isGraphRamsey_mono {m n k l : ℕ} (hmn : m ≤ n) (hm : RamseyNumbers.IsGraphRamsey m k l) :
    RamseyNumbers.IsGraphRamsey n k l := by
  intro G ⟨hG, hGc⟩
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  refine hm (G.comap f) ⟨SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained
    hG, ?_⟩
  have : (G.comap f)ᶜ = (Gᶜ).comap f := by
    ext x y
    simp [SimpleGraph.compl_adj, f.injective.ne_iff]
  rw [this]
  exact SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap f Gᶜ).isContained hGc

end RamseyNumbersII

namespace RamseyNumbers

-- Notation used in the literature.
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

/-- $R(3,6) = 18$. -/
theorem ramsey_number_three_six : R(3, 6) = 18 := by
  rw [RamseyNumbersII.classicalRamsey_eq_sInf']
  have h18 := RamseyNumbersII.isGraphRamsey_18_3_6
  apply le_antisymm (Nat.sInf_le h18)
  refine le_csInf ⟨18, h18⟩ (fun n hn => ?_)
  by_contra hlt
  push Not at hlt
  exact RamseyNumbersII.isGraphRamsey_mono (Nat.lt_succ_iff.mp hlt) hn RamseyNumbersII.G17
    ⟨RamseyNumbersII.G17_cliqueFree, RamseyNumbersII.G17_compl_cliqueFree⟩

/--
Lower bound $102 \le R(6,6)$, equivalently: there exists a graph on $101$ vertices with no
$6$-clique and no independent set of size $6$.
-/
theorem ramsey_number_six_six_lower_bound :
    ∃ G : SimpleGraph (Fin 101), G.CliqueFree 6 ∧ (Gᶜ).CliqueFree 6 :=
  ⟨RamseyNumbersII.paley, RamseyNumbersII.paley_cliqueFree,
    RamseyNumbersII.paley_compl_cliqueFree⟩

end RamseyNumbers
