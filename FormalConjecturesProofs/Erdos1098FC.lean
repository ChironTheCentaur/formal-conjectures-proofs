module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Push

@[expose] public section

namespace Erdos1098

def nonCommutingGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj g h := g * h ≠ h * g
  symm.symm := fun _ _ h => h.symm

section Helpers

private lemma finiteIndex_iff_finite_quotient {G : Type*} [Group G] (H : Subgroup G) :
    H.FiniteIndex ↔ Finite (G ⧸ H) := by
  constructor
  · intro h
    exact Subgroup.finite_quotient_of_finiteIndex
  · intro h
    exact Subgroup.finiteIndex_of_finite_quotient

private lemma infinite_quotient_of_not_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    (h : ¬ H.FiniteIndex) : Infinite (G ⧸ H) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  exact h ((finiteIndex_iff_finite_quotient H).mpr hfin)

private lemma finiteIndex_inf {G : Type*} [Group G] {H K : Subgroup G}
    (hH : H.FiniteIndex) (hK : K.FiniteIndex) : (H ⊓ K).FiniteIndex := by
  have : Finite (G ⧸ H) := @Subgroup.finite_quotient_of_finiteIndex _ _ H hH
  have : Finite (G ⧸ K) := @Subgroup.finite_quotient_of_finiteIndex _ _ K hK
  let f : G ⧸ (H ⊓ K) → (G ⧸ H) × (G ⧸ K) :=
    Quotient.lift (fun g => ((g : G ⧸ H), (g : G ⧸ K))) (fun a b hab => by
      have hq : QuotientGroup.mk (s := H ⊓ K) a = QuotientGroup.mk (s := H ⊓ K) b :=
        Quotient.sound hab
      have h' : a⁻¹ * b ∈ H ⊓ K := QuotientGroup.eq.mp hq
      exact Prod.ext (QuotientGroup.eq.mpr h'.1) (QuotientGroup.eq.mpr h'.2))
  have hf : Function.Injective f := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun a b hab => ?_) hxy
    have h1 : QuotientGroup.mk (s := H) a = QuotientGroup.mk (s := H) b := congrArg Prod.fst hab
    have h2 : QuotientGroup.mk (s := K) a = QuotientGroup.mk (s := K) b := congrArg Prod.snd hab
    change QuotientGroup.mk (s := H ⊓ K) a = QuotientGroup.mk (s := H ⊓ K) b
    exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp h1, QuotientGroup.eq.mp h2⟩
  have : Finite (G ⧸ (H ⊓ K)) := Finite.of_injective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma finiteIndex_biInf {G : Type*} [Group G] {ι : Type*} (s : Finset ι)
    (K : ι → Subgroup G) (hK : ∀ i ∈ s, (K i).FiniteIndex) :
    (⨅ i ∈ s, K i).FiniteIndex := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (inferInstance : (⊤ : Subgroup G).FiniteIndex)
  | insert a s ha ih =>
    rw [Finset.iInf_insert]
    have ha' : (K a).FiniteIndex := hK a (Finset.mem_insert_self a s)
    have hs' : (⨅ i ∈ s, K i).FiniteIndex :=
      ih (fun i hi => hK i (Finset.mem_insert_of_mem hi))
    exact finiteIndex_inf ha' hs'

private lemma finiteIndex_of_subgroupOf {G : Type*} [Group G] {H K : Subgroup G}
    (hH : H.FiniteIndex) (hKH : K ≤ H) (hsub : (K.subgroupOf H).FiniteIndex) :
    K.FiniteIndex := by
  have h1 : (K.subgroupOf H).index ≠ 0 := hsub.index_ne_zero
  have h2 : H.index ≠ 0 := hH.index_ne_zero
  have hmul : K.relIndex H * H.index = K.index := Subgroup.relIndex_mul_index hKH
  have hne : K.index ≠ 0 := by
    rw [← hmul]
    exact mul_ne_zero h1 h2
  exact ⟨hne⟩

private lemma exists_coset_reps {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃ R : Finset G, ∀ g : G, ∃ r ∈ R, r⁻¹ * g ∈ H := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  refine ⟨(Finset.univ : Finset (G ⧸ H)).image Quotient.out, fun g => ?_⟩
  refine ⟨Quotient.out (QuotientGroup.mk g : G ⧸ H),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  rw [← QuotientGroup.eq]
  exact Quotient.out_eq (QuotientGroup.mk g : G ⧸ H)

/-- Step A1: A group cannot be covered by finitely many left cosets of infinite-index subgroups. -/
private lemma exists_finiteIndex_of_coset_cover {H : Type*} [Group H] :
    ∀ n : ℕ, ∀ C : Finset (H × Subgroup H),
      (by classical exact (C.image Prod.snd).card = n) →
      (∀ x : H, ∃ c ∈ C, c.1⁻¹ * x ∈ c.2) →
      ∃ c ∈ C, c.2.FiniteIndex := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C hcard hcov
    classical
    by_contra hall
    push Not at hall
    obtain ⟨c₀, hc₀, _⟩ := hcov 1
    set L : Subgroup H := c₀.2
    have hLinf : Infinite (H ⧸ L) := infinite_quotient_of_not_finiteIndex L (hall c₀ hc₀)
    let C_L := C.filter (fun c => c.2 = L)
    let C_rest := C.filter (fun c => c.2 ≠ L)
    let used : Finset (H ⧸ L) := C_L.image (fun c => (c.1 : H ⧸ L))
    obtain ⟨q, hq⟩ : ∃ q : H ⧸ L, q ∉ used := Infinite.exists_notMem_finset used
    obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep q
    have hdisj : ∀ y : H, x₀⁻¹ * y ∈ L → ∃ b ∈ C_rest, b.1⁻¹ * y ∈ b.2 := by
      intro y hy
      obtain ⟨c, hcC, hcy⟩ := hcov y
      by_cases hcL : c.2 = L
      · exfalso
        apply hq
        refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, hcL⟩, ?_⟩
        rw [← hx₀]
        change QuotientGroup.mk c.1 = QuotientGroup.mk x₀
        rw [QuotientGroup.eq]
        have h1 : c.1⁻¹ * y ∈ L := hcL ▸ hcy
        have h2 : (x₀⁻¹ * y)⁻¹ ∈ L := L.inv_mem hy
        have h3 : (c.1⁻¹ * y) * (x₀⁻¹ * y)⁻¹ ∈ L := L.mul_mem h1 h2
        simpa [mul_assoc] using h3
      · exact ⟨c, Finset.mem_filter.mpr ⟨hcC, hcL⟩, hcy⟩
    let C' : Finset (H × Subgroup H) :=
      C_rest ∪ C_L.biUnion (fun a => C_rest.image (fun b => (a.1 * x₀⁻¹ * b.1, b.2)))
    have hcov' : ∀ x : H, ∃ d ∈ C', d.1⁻¹ * x ∈ d.2 := by
      intro x
      obtain ⟨c, hcC, hcx⟩ := hcov x
      by_cases hcL : c.2 = L
      · have hcCL : c ∈ C_L := Finset.mem_filter.mpr ⟨hcC, hcL⟩
        have hyL : x₀⁻¹ * (x₀ * (c.1⁻¹ * x)) ∈ L := by
          simpa [mul_assoc, hcL] using hcx
        obtain ⟨b, hb, hby⟩ := hdisj (x₀ * (c.1⁻¹ * x)) hyL
        refine ⟨(c.1 * x₀⁻¹ * b.1, b.2), ?_, ?_⟩
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨c, hcCL, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩)
        · simpa [mul_assoc] using hby
      · exact ⟨c, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcC, hcL⟩), hcx⟩
    have hsub : C'.image Prod.snd ⊆ (C.image Prod.snd).erase L := by
      intro K hK
      rcases Finset.mem_image.mp hK with ⟨d, hd, rfl⟩
      rcases Finset.mem_union.mp hd with hd1 | hd2
      · rcases Finset.mem_filter.mp hd1 with ⟨hdC, hdne⟩
        exact Finset.mem_erase.mpr ⟨hdne, Finset.mem_image_of_mem _ hdC⟩
      · rcases Finset.mem_biUnion.mp hd2 with ⟨a, _, hd3⟩
        rcases Finset.mem_image.mp hd3 with ⟨b, hb, rfl⟩
        rcases Finset.mem_filter.mp hb with ⟨hbC, hbne⟩
        exact Finset.mem_erase.mpr ⟨hbne, Finset.mem_image.mpr ⟨b, hbC, rfl⟩⟩
    have hlt : (C'.image Prod.snd).card < n := by
      rw [← hcard]
      calc
        (C'.image Prod.snd).card ≤ ((C.image Prod.snd).erase L).card := Finset.card_le_card hsub
        _ < (C.image Prod.snd).card := Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem _ hc₀)
    obtain ⟨d, hd, hdfin⟩ := ih (C'.image Prod.snd).card hlt C' rfl hcov'
    rcases Finset.mem_union.mp hd with hd1 | hd2
    · exact hall d (Finset.mem_filter.mp hd1).1 hdfin
    · rcases Finset.mem_biUnion.mp hd2 with ⟨_, _, hd3⟩
      rcases Finset.mem_image.mp hd3 with ⟨b, hb, rfl⟩
      exact hall b (Finset.mem_filter.mp hb).1 hdfin

/-- Step A2 (B. H. Neumann 1954): In a finite left-coset cover of a group,
the finite-index cosets already cover the group. -/
private lemma neumann_finiteIndex_coset_cover {H : Type*} [Group H]
    (C : Finset (H × Subgroup H))
    (hcov : ∀ x : H, ∃ c ∈ C, c.1⁻¹ * x ∈ c.2) :
    ∀ x : H, ∃ c ∈ C, c.2.FiniteIndex ∧ c.1⁻¹ * x ∈ c.2 := by
  classical
  let C_fin := C.filter (fun c => c.2.FiniteIndex)
  let C_inf := C.filter (fun c => ¬ c.2.FiniteIndex)
  intro x
  by_contra hx
  push Not at hx
  let N : Subgroup H := ⨅ c ∈ C_fin, c.2
  have hNfin : N.FiniteIndex :=
    finiteIndex_biInf C_fin Prod.snd (fun c hc => (Finset.mem_filter.mp hc).2)
  have hNcov : ∀ n ∈ N, ∃ c ∈ C_inf, c.1⁻¹ * (x * n) ∈ c.2 := by
    intro n hn
    obtain ⟨c, hcC, hcxn⟩ := hcov (x * n)
    by_cases hcf : c.2.FiniteIndex
    · exfalso
      have hcfin : c ∈ C_fin := Finset.mem_filter.mpr ⟨hcC, hcf⟩
      have hn' : n ∈ c.2 := (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hn c)) hcfin
      have h1 : c.1⁻¹ * x ∈ c.2 := by
        have h2 := c.2.mul_mem hcxn (c.2.inv_mem hn')
        simpa [mul_assoc] using h2
      exact hx c hcC hcf h1
    · exact ⟨c, Finset.mem_filter.mpr ⟨hcC, hcf⟩, hcxn⟩
  obtain ⟨R, hR⟩ := exists_coset_reps N
  let D : Finset (H × Subgroup H) :=
    R.biUnion (fun r => C_inf.image (fun c => (r * x⁻¹ * c.1, c.2)))
  have hDcov : ∀ y : H, ∃ d ∈ D, d.1⁻¹ * y ∈ d.2 := by
    intro y
    obtain ⟨r, hrR, hrn⟩ := hR y
    obtain ⟨c, hcinf, hcy⟩ := hNcov (r⁻¹ * y) hrn
    refine ⟨(r * x⁻¹ * c.1, c.2), ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨r, hrR, Finset.mem_image.mpr ⟨c, hcinf, rfl⟩⟩
    · simpa [mul_assoc] using hcy
  obtain ⟨d, hdD, hdfin⟩ := exists_finiteIndex_of_coset_cover _ D rfl hDcov
  rcases Finset.mem_biUnion.mp hdD with ⟨_, _, hd1⟩
  rcases Finset.mem_image.mp hd1 with ⟨c, hcinf, rfl⟩
  exact (Finset.mem_filter.mp hcinf).2 hdfin

/-- Step B: Every non-abelian group with no infinite non-commuting clique contains
two non-commuting elements whose centralizers both have finite index. -/
private lemma exists_noncomm_finiteIndex_centralizers {H : Type*} [Group H]
    (hno : ∀ s : Set H, (nonCommutingGraph H).IsClique s → s.Finite)
    (hnonab : ¬ ∀ x y : H, x * y = y * x) :
    ∃ a b : H, a * b ≠ b * a ∧
      (Subgroup.centralizer ({a} : Set H)).FiniteIndex ∧
      (Subgroup.centralizer ({b} : Set H)).FiniteIndex := by
  classical
  let P : Set (Set H) :=
    {s | s ⊆ (Subgroup.center H : Set H)ᶜ ∧ (nonCommutingGraph H).IsClique s}
  have hzorn : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨s, hs, hxs⟩
      exact (hc hs).1 hxs
    · intro x hx y hy hne
      rcases Set.mem_sUnion.mp hx with ⟨s₁, hs₁, hxs₁⟩
      rcases Set.mem_sUnion.mp hy with ⟨s₂, hs₂, hys₂⟩
      rcases hchain.total hs₁ hs₂ with hle | hle
      · exact (hc hs₂).2 (hle hxs₁) hys₂ hne
      · exact (hc hs₁).2 hxs₁ (hle hys₂) hne
  obtain ⟨S, hSmax⟩ := zorn_subset P hzorn
  have hSP : S ∈ P := hSmax.prop
  have hSfin : S.Finite := hno S hSP.2
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    push Not at hnonab
    obtain ⟨x, y, hxy⟩ := hnonab
    have hxnc : x ∉ Subgroup.center H := by
      intro hxc
      exact hxy (Subgroup.mem_center_iff.mp hxc y).symm
    have hsing : ({x} : Set H) ∈ P := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact hxnc
      · intro u hu v hv huv
        exact absurd (Set.mem_singleton_iff.mp hu ▸ Set.mem_singleton_iff.mp hv ▸ rfl) huv
    have hsub : S ⊆ {x} := by rw [hempty]; exact Set.empty_subset _
    have hle : ({x} : Set H) ⊆ S := hSmax.le_of_ge hsing hsub
    have hxS : x ∈ S := hle (Set.mem_singleton x)
    rw [hempty] at hxS
    exact hxS
  have hScov : ∀ x : H, ∃ s ∈ hSfin.toFinset, x ∈ Subgroup.centralizer ({s} : Set H) := by
    intro x
    by_cases hxc : x ∈ Subgroup.center H
    · obtain ⟨s₀, hs₀⟩ := hSne
      refine ⟨s₀, hSfin.mem_toFinset.mpr hs₀, ?_⟩
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact Subgroup.mem_center_iff.mp hxc s₀
    · by_contra hno_comm
      push Not at hno_comm
      have hT : insert x S ∈ P := by
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hzS
          · exact hxc
          · exact hSP.1 hzS
        · intro u hu v hv huv
          rcases Set.mem_insert_iff.mp hu with rfl | huS
          · rcases Set.mem_insert_iff.mp hv with rfl | hvS
            · exact absurd rfl huv
            · have hv' := hno_comm v (hSfin.mem_toFinset.mpr hvS)
              rw [Subgroup.mem_centralizer_iff] at hv'
              push Not at hv'
              rcases hv' with ⟨m, hm, hne⟩
              rw [Set.mem_singleton_iff.mp hm] at hne
              exact hne.symm
          · rcases Set.mem_insert_iff.mp hv with rfl | hvS
            · have hu' := hno_comm u (hSfin.mem_toFinset.mpr huS)
              rw [Subgroup.mem_centralizer_iff] at hu'
              push Not at hu'
              rcases hu' with ⟨m, hm, hne⟩
              rw [Set.mem_singleton_iff.mp hm] at hne
              exact hne
            · exact hSP.2 huS hvS huv
      have hle : insert x S ⊆ S := hSmax.le_of_ge hT (Set.subset_insert x S)
      have hxS : x ∈ S := hle (Set.mem_insert x S)
      have hx' := hno_comm x (hSfin.mem_toFinset.mpr hxS)
      rw [Subgroup.mem_centralizer_iff] at hx'
      exact hx' (fun m hm => by rw [Set.mem_singleton_iff.mp hm])
  let C : Finset (H × Subgroup H) :=
    hSfin.toFinset.image (fun s => (1, Subgroup.centralizer ({s} : Set H)))
  have hCcov : ∀ x : H, ∃ c ∈ C, c.1⁻¹ * x ∈ c.2 := by
    intro x
    obtain ⟨s, hs, hxs⟩ := hScov x
    exact ⟨(1, Subgroup.centralizer ({s} : Set H)),
      Finset.mem_image_of_mem _ hs, by simpa using hxs⟩
  have hfin_cov := neumann_finiteIndex_coset_cover C hCcov
  have hS0cov : ∀ x : H, ∃ s ∈ hSfin.toFinset,
      (Subgroup.centralizer ({s} : Set H)).FiniteIndex ∧
      x ∈ Subgroup.centralizer ({s} : Set H) := by
    intro x
    obtain ⟨c, hcC, hcfin, hcx⟩ := hfin_cov x
    rcases Finset.mem_image.mp hcC with ⟨s, hs, rfl⟩
    exact ⟨s, hs, hcfin, by simpa using hcx⟩
  obtain ⟨a, haSf, hafin, _⟩ := hS0cov 1
  have haS : a ∈ S := hSfin.mem_toFinset.mp haSf
  have hanc : a ∉ Subgroup.center H := hSP.1 haS
  rw [Subgroup.mem_center_iff] at hanc
  push Not at hanc
  obtain ⟨x, hx⟩ := hanc
  obtain ⟨b, hbSf, hbfin, hxb⟩ := hS0cov x
  have hbS : b ∈ S := hSfin.mem_toFinset.mp hbSf
  have hab_ne : a ≠ b := by
    intro heq
    subst heq
    have hxa : a * x = x * a := Subgroup.mem_centralizer_iff.mp hxb a (Set.mem_singleton a)
    exact hx hxa.symm
  exact ⟨a, b, hSP.2 haS hbS hab_ne, hafin, hbfin⟩

private lemma no_inf_clique_subgroup {G : Type*} [Group G]
    (hno : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) (H : Subgroup G) :
    ∀ s : Set H, (nonCommutingGraph H).IsClique s → s.Finite := by
  intro s hs
  have himg : (nonCommutingGraph G).IsClique (Subtype.val '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
    have hnc : x * y ≠ y * x := hs hx hy hxy
    intro heq
    exact hnc (Subtype.ext heq)
  exact (hno _ himg).of_finite_image (Subtype.val_injective.injOn)

private structure StepData (G : Type*) [Group G] where
  H : Subgroup G
  hfin : H.FiniteIndex
  a : G
  b : G
  ha : a ∈ H
  hb : b ∈ H
  hnc : a * b ≠ b * a
  hnext : (H ⊓ Subgroup.centralizer {a} ⊓ Subgroup.centralizer {b}).FiniteIndex

/-- Step C: Any group with no infinite non-commuting clique has a finite-index abelian subgroup. -/
private lemma exists_finiteIndex_abelian_subgroup {G : Type*} [Group G]
    (hno : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ A : Subgroup G, A.FiniteIndex ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
  by_contra hnoab
  push Not at hnoab
  let mkStep (H : Subgroup G) (hHfin : H.FiniteIndex) : StepData G :=
    have hHnonab : ¬ ∀ x y : H, x * y = y * x := by
      intro hab
      obtain ⟨x, hx, y, hy, hne⟩ := hnoab H hHfin
      have := hab ⟨x, hx⟩ ⟨y, hy⟩
      exact hne (congrArg Subtype.val this)
    have hex := exists_noncomm_finiteIndex_centralizers (no_inf_clique_subgroup hno H) hHnonab
    let a' : H := Classical.choose hex
    have hex' := Classical.choose_spec hex
    let b' : H := Classical.choose hex'
    have hspec := Classical.choose_spec hex'
    { H := H
      hfin := hHfin
      a := a'
      b := b'
      ha := a'.2
      hb := b'.2
      hnc := fun h => hspec.1 (Subtype.ext h)
      hnext := by
        have hfin_a : (H ⊓ Subgroup.centralizer {(a' : G)}).FiniteIndex := by
          apply finiteIndex_of_subgroupOf hHfin inf_le_left
          have heq : (H ⊓ Subgroup.centralizer {(a' : G)}).subgroupOf H =
              Subgroup.centralizer ({a'} : Set H) := by
            ext x
            simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
              Set.mem_singleton_iff, forall_eq]
            exact ⟨fun h => Subtype.ext h.2, fun h => ⟨x.2, congrArg Subtype.val h⟩⟩
          rw [heq]
          exact hspec.2.1
        have hfin_b : (H ⊓ Subgroup.centralizer {(b' : G)}).FiniteIndex := by
          apply finiteIndex_of_subgroupOf hHfin inf_le_left
          have heq : (H ⊓ Subgroup.centralizer {(b' : G)}).subgroupOf H =
              Subgroup.centralizer ({b'} : Set H) := by
            ext x
            simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
              Set.mem_singleton_iff, forall_eq]
            exact ⟨fun h => Subtype.ext h.2, fun h => ⟨x.2, congrArg Subtype.val h⟩⟩
          rw [heq]
          exact hspec.2.2
        have heq : H ⊓ Subgroup.centralizer {(a' : G)} ⊓ Subgroup.centralizer {(b' : G)} =
            (H ⊓ Subgroup.centralizer {(a' : G)}) ⊓ (H ⊓ Subgroup.centralizer {(b' : G)}) := by
          ext x
          simp [and_left_comm, and_assoc]
        rw [heq]
        exact finiteIndex_inf hfin_a hfin_b }
  let seq : ℕ → StepData G := Nat.rec
    (mkStep ⊤ inferInstance)
    (fun _ prev => mkStep (prev.H ⊓ Subgroup.centralizer {prev.a} ⊓ Subgroup.centralizer {prev.b}) prev.hnext)
  have hH_succ : ∀ n, (seq (n + 1)).H =
      (seq n).H ⊓ Subgroup.centralizer {(seq n).a} ⊓ Subgroup.centralizer {(seq n).b} := fun _ => rfl
  have hH_anti : Antitone (fun n => (seq n).H) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hH_succ]
    exact inf_le_left.trans inf_le_left
  have hcomm_a : ∀ {m n : ℕ} {x : G}, m < n → x ∈ (seq n).H → (seq m).a * x = x * (seq m).a := by
    intro m n x hmn hx
    have hx' : x ∈ (seq (m + 1)).H := hH_anti hmn hx
    rw [hH_succ] at hx'
    exact Subgroup.mem_centralizer_iff.mp hx'.1.2 (seq m).a (Set.mem_singleton _)
  have hcomm_b : ∀ {m n : ℕ} {x : G}, m < n → x ∈ (seq n).H → (seq m).b * x = x * (seq m).b := by
    intro m n x hmn hx
    have hx' : x ∈ (seq (m + 1)).H := hH_anti hmn hx
    rw [hH_succ] at hx'
    exact Subgroup.mem_centralizer_iff.mp hx'.2 (seq m).b (Set.mem_singleton _)
  let P : ℕ → G := Nat.rec 1 (fun n acc => acc * (seq n).a)
  let c : ℕ → G := fun n => P n * (seq n).b
  have hP_comm : ∀ {k n : ℕ} {x : G}, k ≤ n → x ∈ (seq n).H → P k * x = x * P k := by
    intro k
    induction k with
    | zero =>
      intro n x _ _
      simp [P]
    | succ k ih =>
      intro n x hkn hx
      have h1 : P k * x = x * P k := ih (Nat.le_of_succ_le hkn) hx
      have h2 : (seq k).a * x = x * (seq k).a := hcomm_a hkn hx
      change P k * (seq k).a * x = x * (P k * (seq k).a)
      calc
        P k * (seq k).a * x = P k * ((seq k).a * x) := mul_assoc _ _ _
        _ = P k * (x * (seq k).a) := by rw [h2]
        _ = (P k * x) * (seq k).a := (mul_assoc _ _ _).symm
        _ = (x * P k) * (seq k).a := by rw [h1]
        _ = x * (P k * (seq k).a) := mul_assoc _ _ _
  have hP_factor : ∀ {m k : ℕ}, m + 1 ≤ k → ∃ R ∈ (seq (m + 1)).H, P k = P (m + 1) * R := by
    intro m k hmk
    induction hmk with
    | refl =>
      exact ⟨1, (seq (m + 1)).H.one_mem, (mul_one _).symm⟩
    | @step k hmk ih =>
      obtain ⟨R, hR, hPk⟩ := ih
      have ha_mem : (seq k).a ∈ (seq (m + 1)).H := hH_anti hmk (seq k).ha
      refine ⟨R * (seq k).a, (seq (m + 1)).H.mul_mem hR ha_mem, ?_⟩
      change P k * (seq k).a = P (m + 1) * (R * (seq k).a)
      rw [hPk, mul_assoc]
  have hc_lt : ∀ {m n : ℕ}, m < n → c m * c n ≠ c n * c m := by
    intro m n hmn heq
    obtain ⟨R, hR, hPn⟩ := hP_factor hmn
    have hbn : (seq n).b ∈ (seq (m + 1)).H := hH_anti hmn (seq n).hb
    set Q : G := R * (seq n).b
    have hQ : Q ∈ (seq (m + 1)).H := (seq (m + 1)).H.mul_mem hR hbn
    have hcn : c n = P m * (seq m).a * Q := by
      change P n * (seq n).b = P m * (seq m).a * (R * (seq n).b)
      rw [hPn, mul_assoc]
    have hPa : P m * (seq m).a = (seq m).a * P m := hP_comm le_rfl (seq m).ha
    have hPb : P m * (seq m).b = (seq m).b * P m := hP_comm le_rfl (seq m).hb
    have hPQ : P m * Q = Q * P m := hP_comm (Nat.le_succ m) hQ
    have hQb : (seq m).b * Q = Q * (seq m).b := hcomm_b (Nat.lt_succ_self m) hQ
    have hlhs : c m * c n = (P m * P m) * ((seq m).b * (seq m).a) * Q := by
      rw [hcn]
      change (P m * (seq m).b) * (P m * (seq m).a * Q) = _
      calc
        P m * (seq m).b * (P m * (seq m).a * Q)
            = P m * ((seq m).b * P m) * (seq m).a * Q := by group
        _ = P m * (P m * (seq m).b) * (seq m).a * Q := by rw [← hPb]
        _ = (P m * P m) * ((seq m).b * (seq m).a) * Q := by group
    have hrhs : c n * c m = (P m * P m) * ((seq m).a * (seq m).b) * Q := by
      rw [hcn]
      change (P m * (seq m).a * Q) * (P m * (seq m).b) = _
      calc
        P m * (seq m).a * Q * (P m * (seq m).b)
            = P m * (seq m).a * (Q * P m) * (seq m).b := by group
        _ = P m * (seq m).a * (P m * Q) * (seq m).b := by rw [← hPQ]
        _ = P m * ((seq m).a * P m) * (Q * (seq m).b) := by group
        _ = P m * (P m * (seq m).a) * ((seq m).b * Q) := by rw [← hPa, ← hQb]
        _ = (P m * P m) * ((seq m).a * (seq m).b) * Q := by group
    rw [hlhs, hrhs] at heq
    have h1 := mul_right_cancel heq
    have h2 := mul_left_cancel h1
    exact (seq m).hnc h2.symm
  have hc_clique : (nonCommutingGraph G).IsClique (Set.range c) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    rcases lt_or_gt_of_ne (fun h : m = n => hne (congrArg c h)) with hlt | hgt
    · exact hc_lt hlt
    · exact (hc_lt hgt).symm
  have hc_inj : Function.Injective c := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hc_lt hlt (by rw [hmn])
    · exact hc_lt hgt (by rw [hmn])
  exact (Set.infinite_range_of_injective hc_inj) (hno (Set.range c) hc_clique)

/-- Step D1: Given a finite-index abelian subgroup `A`, every `A ⊓ centralizer {g}` has finite index. -/
private lemma finiteIndex_inf_centralizer {G : Type*} [Group G]
    (hno : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (A : Subgroup G) (hAfin : A.FiniteIndex) (hAab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (g : G) : (A ⊓ Subgroup.centralizer ({g} : Set G)).FiniteIndex := by
  let C_A : Subgroup A := (Subgroup.centralizer ({g} : Set G)).subgroupOf A
  have hCAfin : C_A.FiniteIndex := by
    by_contra hnot
    have hinf : Infinite (A ⧸ C_A) := infinite_quotient_of_not_finiteIndex C_A hnot
    let q : ℕ ↪ A ⧸ C_A := Infinite.natEmbedding (A ⧸ C_A)
    let f : ℕ → A := fun n => Quotient.out (q n)
    let u : ℕ → G := fun n => g * (f n : G)
    have hu_nc : ∀ {m n : ℕ}, m ≠ n → u m * u n ≠ u n * u m := by
      intro m n hne heq
      have h1 : (f m : G) * g * (f n : G) = (f n : G) * g * (f m : G) := by
        apply mul_left_cancel (a := g)
        simpa [u, mul_assoc] using heq
      have h2 : (f n : G)⁻¹ * (f m : G) * g = g * ((f m : G) * (f n : G)⁻¹) := by
        have hmul := congrArg (fun z => (f n : G)⁻¹ * z * (f n : G)⁻¹) h1
        have hl : (f n : G)⁻¹ * ((f m : G) * g * (f n : G)) * (f n : G)⁻¹ =
            (f n : G)⁻¹ * (f m : G) * g := by group
        have hr : (f n : G)⁻¹ * ((f n : G) * g * (f m : G)) * (f n : G)⁻¹ =
            g * ((f m : G) * (f n : G)⁻¹) := by group
        rw [hl, hr] at hmul
        exact hmul
      have hcommA : (f m : G) * (f n : G)⁻¹ = (f n : G)⁻¹ * (f m : G) :=
        hAab (f m : G) (f m).2 (f n : G)⁻¹ (A.inv_mem (f n).2)
      rw [hcommA] at h2
      have hmem : (f n)⁻¹ * (f m) ∈ C_A := by
        rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact h2.symm
      have hqeq : QuotientGroup.mk (s := C_A) (f n) = QuotientGroup.mk (s := C_A) (f m) :=
        QuotientGroup.eq.mpr hmem
      have hqn : q n = q m := by
        simpa [f, Quotient.out_eq] using hqeq
      exact hne (q.injective hqn).symm
    have hu_clique : (nonCommutingGraph G).IsClique (Set.range u) := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
      exact hu_nc (fun h => hne (congrArg u h))
    have hu_inj : Function.Injective u := by
      intro m n hmn
      by_contra hne
      exact hu_nc hne (by rw [hmn])
    exact (Set.infinite_range_of_injective hu_inj) (hno (Set.range u) hu_clique)
  apply finiteIndex_of_subgroupOf hAfin inf_le_left
  have heq : (A ⊓ Subgroup.centralizer ({g} : Set G)).subgroupOf A = C_A := by
    ext x
    simp [C_A]
  rw [heq]
  exact hCAfin

end Helpers

theorem erdos_1098.variants.center_finiteIndex (G : Type*) [Group G] :
    (∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) ↔
      (Subgroup.center G).FiniteIndex := by
  constructor
  · intro hno
    obtain ⟨A, hAfin, hAab⟩ := exists_finiteIndex_abelian_subgroup hno
    have := hAfin
    obtain ⟨R, hR⟩ := exists_coset_reps A
    let K : Subgroup G := A ⊓ ⨅ r ∈ R, (A ⊓ Subgroup.centralizer ({r} : Set G))
    have hKfin : K.FiniteIndex := by
      have hRfin : (⨅ r ∈ R, (A ⊓ Subgroup.centralizer ({r} : Set G))).FiniteIndex :=
        finiteIndex_biInf R _ (fun r _ => finiteIndex_inf_centralizer hno A hAfin hAab r)
      exact finiteIndex_inf hAfin hRfin
    have hKle : K ≤ Subgroup.center G := by
      intro k hk
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨r, hrR, hra⟩ := hR g
      have hkA : k ∈ A := hk.1
      have hkr : r * k = k * r := by
        have hk' := (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hk.2 r)) hrR
        exact Subgroup.mem_centralizer_iff.mp hk'.2 r (Set.mem_singleton r)
      have hka : (r⁻¹ * g) * k = k * (r⁻¹ * g) := hAab (r⁻¹ * g) hra k hkA
      have hg : g = r * (r⁻¹ * g) := by group
      calc
        g * k = r * (r⁻¹ * g) * k := by rw [← hg]
        _ = r * ((r⁻¹ * g) * k) := mul_assoc _ _ _
        _ = r * (k * (r⁻¹ * g)) := by rw [hka]
        _ = (r * k) * (r⁻¹ * g) := (mul_assoc _ _ _).symm
        _ = (k * r) * (r⁻¹ * g) := by rw [hkr]
        _ = k * (r * (r⁻¹ * g)) := mul_assoc _ _ _
        _ = k * g := by rw [← hg]
    have := hKfin
    exact Subgroup.finiteIndex_of_le hKle
  · intro hfin s hs
    have := hfin
    have : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
    let q : G → G ⧸ Subgroup.center G := QuotientGroup.mk
    have hinj : Set.InjOn q s := by
      intro x hx y hy hxy
      by_contra hne
      have hz : x⁻¹ * y ∈ Subgroup.center G := QuotientGroup.eq.mp hxy
      have hcomm : x * (x⁻¹ * y) = (x⁻¹ * y) * x := Subgroup.mem_center_iff.mp hz x
      have hxy_comm : x * y = y * x := by
        calc
          x * y = x * (x * (x⁻¹ * y)) := by rw [mul_inv_cancel_left]
          _ = x * ((x⁻¹ * y) * x) := by rw [hcomm]
          _ = (x * (x⁻¹ * y)) * x := (mul_assoc _ _ _).symm
          _ = y * x := by rw [mul_inv_cancel_left]
      exact hs hx hy hne hxy_comm
    exact (Set.toFinite (q '' s)).of_finite_image hinj

end Erdos1098
