module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Logic.Relation

@[expose] public section

namespace Digraph

def IsOrientation {V : Type*} (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

end Digraph

namespace SimpleGraph

def Cocolorable {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop := ∃ coloring : V → Fin n,
  ∀ i, G.induce {v | coloring v = i} = ⊥ ∨ G.induce {v | coloring v = i} = ⊤

noncomputable def cochromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.Cocolorable, (n : ℕ∞)

end SimpleGraph

universe u

namespace Erdos761

def IsAcyclicOn {V : Type*} (D : Digraph V) (S : Set V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (fun a b : V ↦ a ∈ S ∧ b ∈ S ∧ D.Adj a b) v v

def Dicolorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ D : Digraph V, D.IsOrientation G →
    ∃ c : V → Fin k, ∀ i : Fin k, IsAcyclicOn D {v | c v = i}

noncomputable def dichromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : Dicolorable G k), (k : ℕ∞)

section Monotonicity

private lemma isAcyclicOn_mono {V : Type*} {D : Digraph V} {S T : Set V}
    (hST : S ⊆ T) (hT : IsAcyclicOn D T) : IsAcyclicOn D S := by
  intro v hv
  have hmono : ∀ a b : V,
      Relation.TransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ D.Adj x y) a b →
      Relation.TransGen (fun x y : V => x ∈ T ∧ y ∈ T ∧ D.Adj x y) a b := by
    intro a b hab
    induction hab with
    | single h => exact Relation.TransGen.single ⟨hST h.1, hST h.2.1, h.2.2⟩
    | tail _ h ih => exact Relation.TransGen.tail ih ⟨hST h.1, hST h.2.1, h.2.2⟩
  exact hT v (hmono v v hv)

private lemma dicolorable_of_emb {W : Type*} {V : Type*} [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V}
    (f : W ↪ V) (hf : ∀ a b : W, H.Adj a b → G.Adj (f a) (f b))
    {k : ℕ} (hk : Dicolorable G k) : Dicolorable H k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  intro D_H hDH
  let D_G : Digraph V :=
    { Adj := fun u v =>
        (∃ a b : W, f a = u ∧ f b = v ∧ H.Adj a b ∧ D_H.Adj a b) ∨
        (G.Adj u v ∧ ¬ (∃ a b : W, f a = u ∧ f b = v ∧ H.Adj a b) ∧ eV u < eV v) }
  have hDG : D_G.IsOrientation G := by
    refine ⟨?_, ?_⟩
    · rintro u v (⟨a, b, rfl, rfl, hHab, _⟩ | ⟨hGuv, _, _⟩)
      · exact hf a b hHab
      · exact hGuv
    · intro u v hGuv
      by_cases hH : ∃ a b : W, f a = u ∧ f b = v ∧ H.Adj a b
      · obtain ⟨a, b, rfl, rfl, hHab⟩ := hH
        have h1 : D_G.Adj (f a) (f b) ↔ D_H.Adj a b := by
          constructor
          · rintro (⟨a', b', ha', hb', _, hD'⟩ | ⟨_, hno, _⟩)
            · cases f.injective ha'
              cases f.injective hb'
              exact hD'
            · exact (hno ⟨a, b, rfl, rfl, hHab⟩).elim
          · intro hD
            exact Or.inl ⟨a, b, rfl, rfl, hHab, hD⟩
        have h2 : D_G.Adj (f b) (f a) ↔ D_H.Adj b a := by
          constructor
          · rintro (⟨a', b', ha', hb', _, hD'⟩ | ⟨_, hno, _⟩)
            · cases f.injective ha'
              cases f.injective hb'
              exact hD'
            · exact (hno ⟨b, a, rfl, rfl, hHab.symm⟩).elim
          · intro hD
            exact Or.inl ⟨b, a, rfl, rfl, hHab.symm, hD⟩
        rw [h1, h2]
        exact hDH.2 a b hHab
      · have hH' : ¬ (∃ a b : W, f a = v ∧ f b = u ∧ H.Adj a b) := by
          rintro ⟨a, b, rfl, rfl, hHab⟩
          exact hH ⟨b, a, rfl, rfl, hHab.symm⟩
        have h1 : D_G.Adj u v ↔ eV u < eV v := by
          constructor
          · rintro (⟨a, b, ha, hb, hHab, _⟩ | ⟨_, _, hlt⟩)
            · exact (hH ⟨a, b, ha, hb, hHab⟩).elim
            · exact hlt
          · intro hlt
            exact Or.inr ⟨hGuv, hH, hlt⟩
        have h2 : D_G.Adj v u ↔ eV v < eV u := by
          constructor
          · rintro (⟨a, b, ha, hb, hHab, _⟩ | ⟨_, _, hlt⟩)
            · exact (hH' ⟨a, b, ha, hb, hHab⟩).elim
            · exact hlt
          · intro hlt
            exact Or.inr ⟨hGuv.symm, hH', hlt⟩
        rw [h1, h2]
        have hne : eV u ≠ eV v := eV.injective.ne (G.ne_of_adj hGuv)
        exact ⟨fun hlt => not_lt.mpr hlt.le, fun hnot => lt_of_le_of_ne (not_lt.mp hnot) hne⟩
  obtain ⟨c, hc⟩ := hk D_G hDG
  refine ⟨fun w => c (f w), fun i w hw => ?_⟩
  have hlift : ∀ x y : W,
      Relation.TransGen (fun a b : W => c (f a) = i ∧ c (f b) = i ∧ D_H.Adj a b) x y →
      Relation.TransGen (fun u v : V => c u = i ∧ c v = i ∧ D_G.Adj u v) (f x) (f y) := by
    intro x y hxy
    induction hxy with
    | single hstep =>
      rcases hstep with ⟨hx, hy, hD⟩
      exact Relation.TransGen.single ⟨hx, hy, Or.inl ⟨_, _, rfl, rfl, hDH.1 _ _ hD, hD⟩⟩
    | tail _ hstep ih =>
      rcases hstep with ⟨hx, hy, hD⟩
      exact Relation.TransGen.tail ih ⟨hx, hy, Or.inl ⟨_, _, rfl, rfl, hDH.1 _ _ hD, hD⟩⟩
  exact hc i (f w) (hlift w w hw)

private lemma dichromaticNumber_le_of_emb {W : Type*} {V : Type*} [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V}
    (f : W ↪ V) (hf : ∀ a b : W, H.Adj a b → G.Adj (f a) (f b)) :
    dichromaticNumber H ≤ dichromaticNumber G := by
  refine le_iInf fun k => le_iInf fun hk => ?_
  exact iInf_le_of_le k (iInf_le _ (dicolorable_of_emb f hf hk))

end Monotonicity

section CompleteGraphLowerBound

private abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private lemma two_mul_card_pair_add (n : ℕ) : 2 * Fintype.card (Pair n) + n = n * n := by
  classical
  let U : Finset (Fin n × Fin n) := Finset.univ
  let A : Finset (Fin n × Fin n) := U.filter (fun p => p.1 < p.2)
  let B : Finset (Fin n × Fin n) := U.filter (fun p => p.2 < p.1)
  let C : Finset (Fin n × Fin n) := U.filter (fun p => p.1 = p.2)
  have hA : Fintype.card (Pair n) = A.card := by
    rw [Fintype.card_subtype]
  have hAB : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [A, B, U, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have hC : C.card = n := by
    have hCeq : C = Finset.univ.image (fun x : Fin n => (x, x)) := by
      ext ⟨x, y⟩
      simp only [C, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq, exists_eq_right]
      exact eq_comm
    rw [hCeq, Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
      Finset.card_univ, Fintype.card_fin]
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, U, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hpB
    exact lt_asymm hpA hpB
  have hdABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hpAB hpC
    simp only [A, B, C, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hpAB hpC
    rcases hpAB with hlt | hgt
    · exact ne_of_lt hlt hpC
    · exact ne_of_gt hgt hpC
  have hunion : A ∪ B ∪ C = U := by
    ext ⟨x, y⟩
    simp only [A, B, C, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy x y with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hU : U.card = n * n := by
    simp [U]
  have hsum : A.card + B.card + C.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdAB, ← Finset.card_union_of_disjoint hdABC, hunion]
  omega

private lemma card_pair_odd (m : ℕ) : Fintype.card (Pair (2 * m + 1)) = m * (2 * m + 1) := by
  have h := two_mul_card_pair_add (2 * m + 1)
  have hsq : (2 * m + 1) * (2 * m + 1) = 2 * (m * (2 * m + 1)) + (2 * m + 1) := by
    rw [add_mul, mul_assoc, one_mul]
  omega

private def tourDigraph {R : ℕ} (τ : Pair R → Bool) : Digraph (Fin R) where
  Adj u v := (∃ h : u < v, τ ⟨(u, v), h⟩ = true) ∨ (∃ h : v < u, τ ⟨(v, u), h⟩ = false)

private lemma tourDigraph_isOrientation {R : ℕ} (τ : Pair R → Bool) :
    (tourDigraph τ).IsOrientation (⊤ : SimpleGraph (Fin R)) := by
  refine ⟨?_, ?_⟩
  · rintro u v (⟨h, _⟩ | ⟨h, _⟩)
    · exact ne_of_lt h
    · exact ne_of_gt h
  · intro u v hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (tourDigraph τ).Adj u v ↔ τ ⟨(u, v), hlt⟩ = true := by
        constructor
        · rintro (⟨_, h⟩ | ⟨hgt, _⟩)
          · exact h
          · exact (lt_asymm hlt hgt).elim
        · intro h
          exact Or.inl ⟨hlt, h⟩
      have h2 : (tourDigraph τ).Adj v u ↔ τ ⟨(u, v), hlt⟩ = false := by
        constructor
        · rintro (⟨hgt, _⟩ | ⟨_, h⟩)
          · exact (lt_asymm hlt hgt).elim
          · exact h
        · intro h
          exact Or.inr ⟨hlt, h⟩
      rw [h1, h2]
      cases τ ⟨(u, v), hlt⟩ <;> simp
    · have h1 : (tourDigraph τ).Adj u v ↔ τ ⟨(v, u), hgt⟩ = false := by
        constructor
        · rintro (⟨hlt, _⟩ | ⟨_, h⟩)
          · exact (lt_asymm hlt hgt).elim
          · exact h
        · intro h
          exact Or.inr ⟨hgt, h⟩
      have h2 : (tourDigraph τ).Adj v u ↔ τ ⟨(v, u), hgt⟩ = true := by
        constructor
        · rintro (⟨_, h⟩ | ⟨hlt, _⟩)
          · exact h
          · exact (lt_asymm hlt hgt).elim
        · intro h
          exact Or.inl ⟨hgt, h⟩
      rw [h1, h2]
      cases τ ⟨(v, u), hgt⟩ <;> simp

private def pairMap {t R : ℕ} (π : Fin t ↪ Fin R) (q : Pair t) : Pair R :=
  if h : π q.1.1 < π q.1.2 then
    ⟨(π q.1.1, π q.1.2), h⟩
  else
    ⟨(π q.1.2, π q.1.1), lt_of_le_of_ne (not_lt.mp h) (π.injective.ne (ne_of_gt q.2))⟩

private lemma pairMap_injective {t R : ℕ} (π : Fin t ↪ Fin R) :
    Function.Injective (pairMap π) := by
  intro q₁ q₂ heq
  have hval : (pairMap π q₁).1 = (pairMap π q₂).1 := congrArg Subtype.val heq
  unfold pairMap at hval
  split_ifs at hval with h1 h2 h2
  · have ha := π.injective (congrArg Prod.fst hval)
    have hb := π.injective (congrArg Prod.snd hval)
    exact Subtype.ext (Prod.ext ha hb)
  · have ha := π.injective (congrArg Prod.fst hval)
    have hb := π.injective (congrArg Prod.snd hval)
    exfalso
    exact lt_asymm q₁.2 (by rw [ha, hb]; exact q₂.2)
  · have ha := π.injective (congrArg Prod.fst hval)
    have hb := π.injective (congrArg Prod.snd hval)
    exfalso
    exact lt_asymm q₁.2 (by rw [ha, hb]; exact q₂.2)
  · have ha := π.injective (congrArg Prod.snd hval)
    have hb := π.injective (congrArg Prod.fst hval)
    exact Subtype.ext (Prod.ext ha hb)

private lemma tourDigraph_adj_iff_pairMap {t R : ℕ} (τ : Pair R → Bool)
    (π : Fin t ↪ Fin R) (q : Pair t) :
    (tourDigraph τ).Adj (π q.1.1) (π q.1.2) ↔ τ (pairMap π q) = decide (π q.1.1 < π q.1.2) := by
  unfold pairMap
  split_ifs with hlt
  · simp only [hlt, decide_true]
    constructor
    · rintro (⟨_, h⟩ | ⟨hgt, _⟩)
      · exact h
      · exact (lt_asymm hlt hgt).elim
    · intro h
      exact Or.inl ⟨hlt, h⟩
  · have hgt : π q.1.2 < π q.1.1 := lt_of_le_of_ne (not_lt.mp hlt) (π.injective.ne (ne_of_gt q.2))
    simp only [hlt, decide_false]
    constructor
    · rintro (⟨hlt', _⟩ | ⟨_, h⟩)
      · exact (hlt hlt').elim
      · exact h
    · intro h
      exact Or.inr ⟨hgt, h⟩

private lemma exists_source_of_acyclic {R : ℕ} {D : Digraph (Fin R)}
    (hD : D.IsOrientation (⊤ : SimpleGraph (Fin R)))
    {S : Finset (Fin R)} (hne : S.Nonempty) (hacyc : IsAcyclicOn D (S : Set (Fin R))) :
    ∃ s ∈ S, ∀ x ∈ S, x ≠ s → D.Adj s x := by
  by_contra hno
  push Not at hno
  have hstep : ∀ s : {v : Fin R // v ∈ S}, ∃ x : {v : Fin R // v ∈ S}, D.Adj x.1 s.1 := by
    intro s
    obtain ⟨x, hxS, hxs, hnot⟩ := hno s.1 s.2
    have hadj : D.Adj x s.1 := by
      have hiff := hD.2 s.1 x hxs.symm
      by_contra hno'
      exact hnot (hiff.mpr hno')
    exact ⟨⟨x, hxS⟩, hadj⟩
  choose f hf using hstep
  obtain ⟨v₀, hv₀⟩ := hne
  let g : ℕ → {v : Fin R // v ∈ S} := fun n => f^[n] ⟨v₀, hv₀⟩
  have hgstep : ∀ n : ℕ, D.Adj (g (n + 1)).1 (g n).1 := by
    intro n
    change D.Adj (f^[n + 1] ⟨v₀, hv₀⟩).1 (f^[n] ⟨v₀, hv₀⟩).1
    rw [Function.iterate_succ_apply']
    exact hf (g n)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hchain : ∀ (d a : ℕ),
      Relation.TransGen (fun u v : Fin R => u ∈ (S : Set (Fin R)) ∧ v ∈ (S : Set (Fin R)) ∧ D.Adj u v)
        (g (a + d + 1)).1 (g a).1 := by
    intro d
    induction d with
    | zero =>
      intro a
      exact Relation.TransGen.single ⟨(g (a + 1)).2, (g a).2, hgstep a⟩
    | succ d ih =>
      intro a
      have h1 : D.Adj (g (a + (d + 1) + 1)).1 (g (a + d + 1)).1 := hgstep (a + d + 1)
      exact Relation.TransGen.head ⟨(g (a + (d + 1) + 1)).2, (g (a + d + 1)).2, h1⟩ (ih a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hcyc := hchain (j - i - 1) i
    have hidx : i + (j - i - 1) + 1 = j := by omega
    rw [hidx, ← heq] at hcyc
    exact hacyc (g i).1 hcyc
  · have hcyc := hchain (i - j - 1) j
    have hidx : j + (i - j - 1) + 1 = i := by omega
    rw [hidx, heq] at hcyc
    exact hacyc (g j).1 hcyc

private lemma exists_monotone_emb_of_acyclic {R : ℕ} {D : Digraph (Fin R)}
    (hD : D.IsOrientation (⊤ : SimpleGraph (Fin R))) :
    ∀ (t : ℕ) (S : Finset (Fin R)), S.card = t → IsAcyclicOn D (S : Set (Fin R)) →
      ∃ π : Fin t ↪ Fin R, (∀ i, π i ∈ S) ∧ ∀ a b : Fin t, a < b → D.Adj (π a) (π b) := by
  intro t
  induction t with
  | zero =>
    intro S _ _
    refine ⟨⟨Fin.elim0, fun a => a.elim0⟩, fun i => i.elim0, fun a => a.elim0⟩
  | succ t ih =>
    intro S hcard hacyc
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hsS, hs⟩ := exists_source_of_acyclic hD hne hacyc
    let S' : Finset (Fin R) := S.erase s
    have hcard' : S'.card = t := by
      rw [Finset.card_erase_of_mem hsS, hcard]
      simp
    have hacyc' : IsAcyclicOn D (S' : Set (Fin R)) :=
      isAcyclicOn_mono (Finset.coe_subset.mpr (Finset.erase_subset s S)) hacyc
    obtain ⟨π', hπ'mem, hπ'adj⟩ := ih S' hcard' hacyc'
    have hinj : Function.Injective (Fin.cons s π' : Fin (t + 1) → Fin R) := by
      intro a b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
      · rfl
      · exfalso
        simp only [Fin.cons_zero, Fin.cons_succ] at hab
        have hmem : π' j ∈ S' := hπ'mem j
        rw [← hab] at hmem
        exact Finset.ne_of_mem_erase hmem rfl
      · exfalso
        simp only [Fin.cons_zero, Fin.cons_succ] at hab
        have hmem : π' i ∈ S' := hπ'mem i
        rw [hab] at hmem
        exact Finset.ne_of_mem_erase hmem rfl
      · simp only [Fin.cons_succ] at hab
        exact congrArg Fin.succ (π'.injective hab)
    refine ⟨⟨Fin.cons s π', hinj⟩, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hsS
      · simpa using Finset.erase_subset s S (hπ'mem j)
    · intro a b
      refine Fin.cases ?_ (fun i => ?_) a
      · refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
        · exact (lt_irrefl _ hab).elim
        · simp only [Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ]
          have hmem : π' j ∈ S' := hπ'mem j
          exact hs (π' j) (Finset.erase_subset s S hmem) (Finset.ne_of_mem_erase hmem)
      · refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
        · exact (Fin.not_lt_zero _ hab).elim
        · simp only [Function.Embedding.coeFn_mk, Fin.cons_succ]
          exact hπ'adj i j (Fin.succ_lt_succ_iff.mp hab)

private lemma exists_good_tournament {R t : ℕ} (hlt : R ^ t < 2 ^ Fintype.card (Pair t)) :
    ∃ D : Digraph (Fin R), D.IsOrientation (⊤ : SimpleGraph (Fin R)) ∧
      ∀ S : Finset (Fin R), S.card = t → ¬ IsAcyclicOn D (S : Set (Fin R)) := by
  classical
  let badSet (π : Fin t ↪ Fin R) : Finset (Pair R → Bool) :=
    Finset.univ.filter (fun τ => ∀ q : Pair t, τ (pairMap π q) = decide (π q.1.1 < π q.1.2))
  have hbadCard : ∀ π : Fin t ↪ Fin R,
      (badSet π).card * 2 ^ Fintype.card (Pair t) ≤ Fintype.card (Pair R → Bool) := by
    intro π
    let I : Finset (Pair R) := Finset.univ.image (pairMap π)
    have hIcard : I.card = Fintype.card (Pair t) := by
      rw [Finset.card_image_of_injective _ (pairMap_injective π), Finset.card_univ]
    have hle : (badSet π).card ≤ Fintype.card ({p : Pair R // p ∈ Iᶜ} → Bool) := by
      have hcard_eq : Fintype.card ({p : Pair R // p ∈ Iᶜ} → Bool) =
          (Finset.univ : Finset ({p : Pair R // p ∈ Iᶜ} → Bool)).card := rfl
      rw [hcard_eq]
      refine Finset.card_le_card_of_injOn (fun τ p => τ p.1) (fun _ _ => Finset.mem_univ _) ?_
      intro τ₁ hτ₁ τ₂ hτ₂ hfun
      simp only [badSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
      funext p
      by_cases hp : p ∈ I
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
        rw [hτ₁ q, hτ₂ q]
      · have hp' : p ∈ Iᶜ := Finset.mem_compl.mpr hp
        exact congrFun hfun ⟨p, hp'⟩
    have hpow : Fintype.card ({p : Pair R // p ∈ Iᶜ} → Bool) = 2 ^ Iᶜ.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have htot : Fintype.card (Pair R → Bool) = 2 ^ Fintype.card (Pair R) := by
      rw [Fintype.card_fun, Fintype.card_bool]
    have hsum : Iᶜ.card + I.card = Fintype.card (Pair R) := by
      rw [add_comm]
      exact Finset.card_add_card_compl I
    calc
      (badSet π).card * 2 ^ Fintype.card (Pair t)
          ≤ 2 ^ Iᶜ.card * 2 ^ I.card := by
            rw [← hIcard, ← hpow]
            exact Nat.mul_le_mul_right _ hle
      _ = 2 ^ (Iᶜ.card + I.card) := (pow_add 2 Iᶜ.card I.card).symm
      _ = Fintype.card (Pair R → Bool) := by rw [hsum, htot]
  let badTotal : Finset (Pair R → Bool) := Finset.univ.biUnion badSet
  have hembCard : Fintype.card (Fin t ↪ Fin R) ≤ R ^ t := by
    calc
      Fintype.card (Fin t ↪ Fin R) ≤ Fintype.card (Fin t → Fin R) :=
        Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
      _ = R ^ t := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hposTot : 0 < Fintype.card (Pair R → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact pow_pos (by decide) _
  have hbadTotalLt : badTotal.card < (Finset.univ : Finset (Pair R → Bool)).card := by
    have hmul : badTotal.card * 2 ^ Fintype.card (Pair t) <
        (Finset.univ : Finset (Pair R → Bool)).card * 2 ^ Fintype.card (Pair t) := by
      calc
        badTotal.card * 2 ^ Fintype.card (Pair t)
            ≤ (∑ π : Fin t ↪ Fin R, (badSet π).card) * 2 ^ Fintype.card (Pair t) :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ π : Fin t ↪ Fin R, (badSet π).card * 2 ^ Fintype.card (Pair t) :=
              Finset.sum_mul _ _ _
        _ ≤ ∑ _π : Fin t ↪ Fin R, Fintype.card (Pair R → Bool) :=
              Finset.sum_le_sum (fun π _ => hbadCard π)
        _ = Fintype.card (Fin t ↪ Fin R) * Fintype.card (Pair R → Bool) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ R ^ t * Fintype.card (Pair R → Bool) :=
              Nat.mul_le_mul_right _ hembCard
        _ < 2 ^ Fintype.card (Pair t) * Fintype.card (Pair R → Bool) :=
              Nat.mul_lt_mul_of_pos_right hlt hposTot
        _ = (Finset.univ : Finset (Pair R → Bool)).card * 2 ^ Fintype.card (Pair t) := by
              rw [Finset.card_univ, mul_comm]
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hneUniv : badTotal ≠ Finset.univ := by
    intro heq
    rw [heq] at hbadTotalLt
    exact lt_irrefl _ hbadTotalLt
  have hssub : badTotal ⊂ Finset.univ := (Finset.subset_univ badTotal).ssubset_of_ne hneUniv
  obtain ⟨τ, _, hτnot⟩ := Finset.exists_of_ssubset hssub
  refine ⟨tourDigraph τ, tourDigraph_isOrientation τ, fun S hcard hacyc => ?_⟩
  obtain ⟨π, _, hπadj⟩ := exists_monotone_emb_of_acyclic (tourDigraph_isOrientation τ) t S hcard hacyc
  apply hτnot
  refine Finset.mem_biUnion.mpr ⟨π, Finset.mem_univ π, ?_⟩
  simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro q
  exact (tourDigraph_adj_iff_pairMap τ π q).mp (hπadj q.1.1 q.1.2 q.2)

private lemma linear_le_pow (k : ℕ) : 4 * k + 9 ≤ 2 ^ (k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ']
    omega

private lemma exists_complete_dichromaticNumber_ge (k : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ (k : ℕ∞) ≤ dichromaticNumber (⊤ : SimpleGraph (Fin R)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact ⟨1, le_refl 1, by simp⟩
  · let m : ℕ := 2 * k + 4
    let t : ℕ := 2 * m + 1
    let R : ℕ := k * t
    have ht_eq : t = 4 * k + 9 := by dsimp [t, m]; omega
    have htpos : 0 < t := by omega
    have hRpos : 1 ≤ R := Nat.mul_pos hkpos htpos
    have hbase : R < 2 ^ m := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : t ≤ 2 ^ (k + 4) := by rw [ht_eq]; exact linear_le_pow k
      calc
        R = k * t := rfl
        _ < 2 ^ k * t := Nat.mul_lt_mul_of_pos_right h1 htpos
        _ ≤ 2 ^ k * 2 ^ (k + 4) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ m := by
          rw [← pow_add]
          congr 1
          dsimp [m]
          omega
    have hpowlt : R ^ t < 2 ^ Fintype.card (Pair t) := by
      rw [show Fintype.card (Pair t) = m * t from card_pair_odd m, pow_mul]
      exact Nat.pow_lt_pow_left hbase (Nat.ne_of_gt htpos)
    obtain ⟨D, hDori, hDno⟩ := exists_good_tournament hpowlt
    refine ⟨R, hRpos, ?_⟩
    refine le_iInf fun r => le_iInf fun hr => ?_
    by_contra hlt
    rw [not_le, Nat.cast_lt] at hlt
    obtain ⟨c, hc⟩ := hr D hDori
    have hex : ∃ i : Fin r, t ≤ (Finset.univ.filter (fun v : Fin R => c v = i)).card := by
      by_contra hall
      push Not at hall
      have hsum_eq : ∑ i : Fin r, (Finset.univ.filter (fun v : Fin R => c v = i)).card = R := by
        have h := Finset.card_eq_sum_card_fiberwise (f := c)
          (s := (Finset.univ : Finset (Fin R))) (t := (Finset.univ : Finset (Fin r)))
          (fun _ _ => Finset.mem_univ _)
        simpa using h.symm
      have hsum_le : ∑ i : Fin r, (Finset.univ.filter (fun v : Fin R => c v = i)).card ≤ r * t := by
        calc
          ∑ i : Fin r, (Finset.univ.filter (fun v : Fin R => c v = i)).card
              ≤ ∑ _i : Fin r, t := Finset.sum_le_sum (fun i _ => (hall i).le)
          _ = r * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hlt' : r * t < k * t := Nat.mul_lt_mul_of_pos_right hlt htpos
      omega
    obtain ⟨i, hi⟩ := hex
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hi
    have hSacyc : IsAcyclicOn D (S : Set (Fin R)) := by
      refine isAcyclicOn_mono (fun v hv => ?_) (hc i)
      have hv' := hSsub hv
      simpa using hv'
    exact hDno S hScard hSacyc

end CompleteGraphLowerBound

theorem erdos_761.variants.parts_ii_imp_i :
    (∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.cochromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ dichromaticNumber H.coe) →
    ∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ dichromaticNumber G := by
  intro hii k
  obtain ⟨m₂, hm₂⟩ := hii k
  obtain ⟨R, hRpos, hKR⟩ := exists_complete_dichromaticNumber_ge k
  refine ⟨m₂ * R + 1, fun V _ G hG => ?_⟩
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases le_or_gt (m₂ : ℕ∞) G.cochromaticNumber with hco | hco
  · obtain ⟨H, hH⟩ := hm₂ V G hco
    have hle : dichromaticNumber H.coe ≤ dichromaticNumber G :=
      dichromaticNumber_le_of_emb (Function.Embedding.subtype (· ∈ H.verts))
        (fun _ _ hadj => H.adj_sub hadj)
    exact le_trans hH hle
  · simp only [SimpleGraph.cochromaticNumber, iInf_lt_iff] at hco
    obtain ⟨n, hcol, hn⟩ := hco
    rw [Nat.cast_lt] at hn
    obtain ⟨col, hcol⟩ := hcol
    by_cases hclique : ∃ i : Fin n,
        G.induce {v | col v = i} = ⊤ ∧ R ≤ Fintype.card {v : V // col v = i}
    · obtain ⟨i, htop, hcard⟩ := hclique
      have hcard' : Fintype.card (Fin R) ≤ Fintype.card {v : V // col v = i} := by
        simpa using hcard
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard'
      let f : Fin R ↪ V := e.trans (Function.Embedding.subtype (fun v => col v = i))
      have hf : ∀ a b : Fin R, (⊤ : SimpleGraph (Fin R)).Adj a b → G.Adj (f a) (f b) := by
        intro a b hab
        have hne : e a ≠ e b := e.injective.ne hab
        have hadj : (G.induce {v | col v = i}).Adj (e a) (e b) := by
          rw [htop]
          exact hne
        exact hadj
      exact le_trans hKR (dichromaticNumber_le_of_emb f hf)
    · push Not at hclique
      let subColor (i : Fin n) (v : V) : Fin R :=
        if htop : G.induce {x | col x = i} = ⊤ then
          if hv : col v = i then
            (Function.Embedding.nonempty_of_card_le
              (by simpa using (hclique i htop).le :
                Fintype.card {x : V // col x = i} ≤ Fintype.card (Fin R))).some ⟨v, hv⟩
          else ⟨0, hRpos⟩
        else ⟨0, hRpos⟩
      let C : G.Coloring (Fin n × Fin R) :=
        { toFun := fun v => (col v, subColor (col v) v)
          map_rel' := by
            intro v w hvw heq
            have hcolEq : col v = col w := congrArg Prod.fst heq
            have hsubEq : subColor (col v) v = subColor (col w) w := congrArg Prod.snd heq
            rw [← hcolEq] at hsubEq
            rcases hcol (col v) with hbot | htop
            · have hadj : (G.induce {x | col x = col v}).Adj ⟨v, rfl⟩ ⟨w, hcolEq.symm⟩ := hvw
              rw [hbot] at hadj
              exact hadj
            · simp only [subColor, htop, ↓reduceDIte, hcolEq.symm] at hsubEq
              have hemb := (Function.Embedding.nonempty_of_card_le
                (by simpa using (hclique (col v) htop).le :
                  Fintype.card {x : V // col x = col v} ≤ Fintype.card (Fin R))).some.injective hsubEq
              exact G.ne_of_adj hvw (congrArg Subtype.val hemb) }
      have hcolorable : G.Colorable (n * R) := by
        have hc := C.colorable
        simpa [Fintype.card_prod] using hc
      have hchr : G.chromaticNumber ≤ ((n * R : ℕ) : ℕ∞) := hcolorable.chromaticNumber_le
      have hle : ((m₂ * R + 1 : ℕ) : ℕ∞) ≤ ((n * R : ℕ) : ℕ∞) := le_trans hG hchr
      rw [Nat.cast_le] at hle
      have hmul : n * R ≤ m₂ * R := Nat.mul_le_mul_right R hn.le
      omega

end Erdos761
