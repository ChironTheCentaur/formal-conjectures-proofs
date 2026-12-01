module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace SimpleGraph

noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

end SimpleGraph

open Cardinal SimpleGraph

universe u

namespace Erdos739

private lemma chromaticCardinal_le_of_coloring {V C : Type u} {G : SimpleGraph V}
    (c : G.Coloring C) : G.chromaticCardinal ≤ #C :=
  csInf_le' ⟨C, rfl, ⟨c⟩⟩

private lemma chromaticCardinal_lt_aleph0_of_colorable {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (h : G.Colorable n) : G.chromaticCardinal < ℵ₀ := by
  obtain ⟨c⟩ := h
  have c' : G.Coloring (ULift.{u} (Fin n)) :=
    Coloring.mk (fun v => ULift.up (c v)) (fun hvw => by simpa using c.valid hvw)
  calc G.chromaticCardinal
      ≤ #(ULift.{u} (Fin n)) := chromaticCardinal_le_of_coloring c'
    _ = (n : Cardinal.{u}) := by simp
    _ < ℵ₀ := Cardinal.natCast_lt_aleph0

private lemma colorable_of_forall_finset_colorable {V : Type u} (G : SimpleGraph V) (n : ℕ)
    (h : ∀ S : Finset V, (G.induce (S : Set V)).Colorable n) : G.Colorable n := by
  classical
  cases n with
  | zero =>
    refine SimpleGraph.colorable_zero_iff.mpr ⟨fun v => ?_⟩
    exact (SimpleGraph.colorable_zero_iff.mp (h {v})).false ⟨v, Finset.mem_singleton_self v⟩
  | succ k =>
    let : TopologicalSpace (Fin (k + 1)) := ⊥
    have : DiscreteTopology (Fin (k + 1)) := ⟨rfl⟩
    let C : Finset V → Set (V → Fin (k + 1)) :=
      fun S => {f | ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v}
    have hdir : Directed (· ⊇ ·) C := by
      intro S₁ S₂
      refine ⟨S₁ ∪ S₂, ?_, ?_⟩
      · intro f hf u hu v hv hadj
        exact hf u (Finset.mem_union_left S₂ hu) v (Finset.mem_union_left S₂ hv) hadj
      · intro f hf u hu v hv hadj
        exact hf u (Finset.mem_union_right S₁ hu) v (Finset.mem_union_right S₁ hv) hadj
    have hne : ∀ S : Finset V, (C S).Nonempty := by
      intro S
      obtain ⟨c⟩ := h S
      refine ⟨fun v => if hv : v ∈ (S : Set V) then c ⟨v, hv⟩ else 0, ?_⟩
      intro u hu v hv hadj
      have hu' : u ∈ (S : Set V) := hu
      have hv' : v ∈ (S : Set V) := hv
      simp only [hu', hv', ↓reduceDIte]
      exact c.valid hadj
    have hcl : ∀ S : Finset V, IsClosed (C S) := by
      intro S
      have hEq : C S = ⋂ u ∈ S, ⋂ v ∈ S, ⋂ (_ : G.Adj u v),
          {f : V → Fin (k + 1) | f u ≠ f v} := by
        ext f
        simp [C]
      rw [hEq]
      refine isClosed_biInter fun u _ => isClosed_biInter fun v _ => isClosed_iInter fun _ => ?_
      have hopen : IsOpen {f : V → Fin (k + 1) | f u = f v} := by
        have hEq' : {f : V → Fin (k + 1) | f u = f v} =
            ⋃ a : Fin (k + 1), ((fun f : V → Fin (k + 1) => f u) ⁻¹' {a} ∩
              (fun f : V → Fin (k + 1) => f v) ⁻¹' {a}) := by
          ext f
          constructor
          · intro h
            exact Set.mem_iUnion.mpr ⟨f u, rfl, h.symm⟩
          · intro h
            rcases Set.mem_iUnion.mp h with ⟨a, ha₁, ha₂⟩
            exact ha₁.trans ha₂.symm
        rw [hEq']
        exact isOpen_iUnion fun a =>
          (IsOpen.preimage (continuous_apply u) (isOpen_discrete {a})).inter
            (IsOpen.preimage (continuous_apply v) (isOpen_discrete {a}))
      exact hopen.isClosed_compl
    have hcomp : ∀ S : Finset V, IsCompact (C S) := fun S => (hcl S).isCompact
    obtain ⟨f, hf⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne hcomp hcl
    refine ⟨Coloring.mk f fun {u v} hadj => ?_⟩
    exact (Set.mem_iInter.mp hf {u, v}) u (by simp) v (by simp) hadj

theorem erdos_739.variants.aleph_zero :
    ∀ (V : Type u) (G : SimpleGraph V), ℵ₀ < G.chromaticCardinal →
      ∃ H : G.Subgraph, H.coe.chromaticCardinal = ℵ₀ := by
  intro V G hG
  have hnotcol : ∀ n : ℕ, ¬ G.Colorable n := fun n hn =>
    lt_asymm hG (chromaticCardinal_lt_aleph0_of_colorable hn)
  have hex : ∀ n : ℕ, ∃ S : Finset V, ¬ (G.induce (S : Set V)).Colorable n := by
    intro n
    by_contra h
    exact hnotcol n (colorable_of_forall_finset_colorable G n fun S =>
      Classical.byContradiction fun hS => h ⟨S, hS⟩)
  let S : ℕ → Finset V := fun n => Classical.choose (hex n)
  have hS : ∀ n : ℕ, ¬ (G.induce (S n : Set V)).Colorable n :=
    fun n => Classical.choose_spec (hex n)
  let W : Set V := ⋃ n : ℕ, (S n : Set V)
  let H : G.Subgraph := (⊤ : G.Subgraph).induce W
  refine ⟨H, ?_⟩
  have hW_count : W.Countable := Set.countable_iUnion fun n => (S n).countable_toSet
  have : Countable H.verts := hW_count.to_subtype
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat H.verts
  let cNat : H.coe.Coloring (ULift.{u} ℕ) :=
    Coloring.mk (fun v => ULift.up (ι v)) (fun {u v} hadj hEq =>
      hadj.ne (hι (ULift.up.inj hEq)))
  have hle : H.coe.chromaticCardinal ≤ ℵ₀ := by
    calc H.coe.chromaticCardinal
        ≤ #(ULift.{u} ℕ) := chromaticCardinal_le_of_coloring cNat
      _ = ℵ₀ := by simp
  have hge : ℵ₀ ≤ H.coe.chromaticCardinal := by
    by_contra hlt
    have hlt' : H.coe.chromaticCardinal < ℵ₀ := lt_of_not_ge hlt
    have hmem : H.coe.chromaticCardinal ∈
        {κ : Cardinal.{u} | ∃ (C : Type u) (_ : #C = κ), Nonempty (H.coe.Coloring C)} :=
      csInf_mem ⟨#(ULift.{u} ℕ), ULift.{u} ℕ, rfl, ⟨cNat⟩⟩
    obtain ⟨C, hC_card, ⟨c⟩⟩ := hmem
    have hC_fin : Finite C := Cardinal.lt_aleph0_iff_finite.mp (hC_card.symm ▸ hlt')
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin C
    apply hS n
    refine ⟨Coloring.mk
      (fun v => e (c ⟨v.1, Set.mem_iUnion.mpr ⟨n, v.2⟩⟩))
      (fun {u v} hadj => ?_)⟩
    have huW : u.1 ∈ W := Set.mem_iUnion.mpr ⟨n, u.2⟩
    have hvW : v.1 ∈ W := Set.mem_iUnion.mpr ⟨n, v.2⟩
    have hHadj : H.coe.Adj ⟨u.1, huW⟩ ⟨v.1, hvW⟩ := ⟨huW, hvW, hadj⟩
    exact e.injective.ne (c.valid hHadj)
  exact le_antisymm hle hge

end Erdos739
