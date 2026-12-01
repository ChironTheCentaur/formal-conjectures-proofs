module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

set_option autoImplicit false

open SimpleGraph

namespace GyarfasSumnerConjecture

def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

section GyarfasPathProof

/-- Bounding function for Gyárfás's theorem on `P_n`-free graphs:
`f(0) = 0`, `f(ω + 1) = 1 + (n - 1) * f(ω)`. -/
private def gyarfasBound (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | ω + 1 => 1 + (n - 1) * gyarfasBound n ω

/-- An induced graph on a subset of a subset is isomorphic to the induced graph on the image. -/
private def induceImageIso {V : Type*} (G : SimpleGraph V) (A : Set V) (T : Set A) :
    (G.induce A).induce T ≃g G.induce (Subtype.val '' T) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y :=
    let hyA : y.val ∈ A := by rcases y.property with ⟨x, _, hEq⟩; exact hEq ▸ x.property
    ⟨⟨y.val, hyA⟩, by
      rcases y.property with ⟨x, hxT, hEq⟩
      exact (Subtype.ext hEq : x = ⟨y.val, hyA⟩) ▸ hxT⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Graph isomorphism preserves connectedness. -/
private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected where
  preconnected u v := by
    have hreach := (hG.preconnected (e.symm u) (e.symm v)).map e.toHom
    simpa using hreach
  nonempty := ⟨e hG.nonempty.some⟩

/-- A graph induced on a subset of `A ∪ B` is `(c₁ + c₂)`-colorable if `G.induce A` is
`c₁`-colorable and `G.induce B` is `c₂`-colorable. -/
private lemma colorable_of_subset_union {V : Type*} {G : SimpleGraph V} {H A B : Set V}
    {c₁ c₂ : ℕ} (hsub : H ⊆ A ∪ B)
    (hA : (G.induce A).Colorable c₁) (hB : (G.induce B).Colorable c₂) :
    (G.induce H).Colorable (c₁ + c₂) := by
  classical
  obtain ⟨fA⟩ := hA
  obtain ⟨fB⟩ := hB
  refine ⟨Coloring.mk (fun v =>
    if hv : v.val ∈ A then
      ⟨(fA ⟨v.val, hv⟩).val, Nat.lt_of_lt_of_le (fA ⟨v.val, hv⟩).isLt (Nat.le_add_right c₁ c₂)⟩
    else
      ⟨c₁ + (fB ⟨v.val, (hsub v.property).resolve_left hv⟩).val,
        Nat.add_lt_add_left (fB ⟨v.val, (hsub v.property).resolve_left hv⟩).isLt c₁⟩) ?_⟩
  intro u v hadj
  by_cases hu : u.val ∈ A <;> by_cases hv : v.val ∈ A
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    intro heq
    exact fA.valid (v := ⟨u.val, hu⟩) (w := ⟨v.val, hv⟩) hadj (Fin.ext heq)
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    have hlt := (fA ⟨u.val, hu⟩).isLt
    omega
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    have hlt := (fA ⟨v.val, hv⟩).isLt
    omega
  · simp only [hu, hv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    intro heq
    have hval : (fB ⟨u.val, (hsub u.property).resolve_left hu⟩).val =
        (fB ⟨v.val, (hsub v.property).resolve_left hv⟩).val := by omega
    exact fB.valid
      (v := ⟨u.val, (hsub u.property).resolve_left hu⟩)
      (w := ⟨v.val, (hsub v.property).resolve_left hv⟩)
      hadj (Fin.ext hval)

/-- A singleton induced subgraph is `1`-colorable. -/
private lemma colorable_induce_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Colorable 1 := by
  refine ⟨Coloring.mk (fun _ => 0) ?_⟩
  intro x y hadj
  have hxy : x.val = y.val := x.property.trans y.property.symm
  exact absurd hxy (G.ne_of_adj hadj)

/-- Any walk in `G.induce H` starting inside a connected component `K` of `G.induce (H \ B)`
and ending in `B` must contain an edge from `K` directly into `B`. -/
private lemma walk_exit_component {V : Type*} {G : SimpleGraph V} {H B : Set V}
    (K : (G.induce (H \ B)).ConnectedComponent)
    {u w : H} (p : (G.induce H).Walk u w)
    (hu : u.val ∈ Subtype.val '' K.supp) (hw : w.val ∈ B) :
    ∃ y ∈ Subtype.val '' K.supp, ∃ b ∈ B, G.Adj y b := by
  induction p with
  | nil =>
    rcases hu with ⟨⟨v, hv⟩, _, hveq⟩
    dsimp only at hveq
    rw [← hveq] at hw
    exact (hv.2 hw).elim
  | @cons u v w hadj p' ih =>
    by_cases hvB : v.val ∈ B
    · exact ⟨u.val, hu, v.val, hvB, hadj⟩
    · apply ih _ hw
      rcases hu with ⟨⟨u', hu'⟩, hu'K, hEq⟩
      dsimp only at hEq
      have hv_rest : v.val ∈ H \ B := ⟨v.property, hvB⟩
      have hadj' : (G.induce (H \ B)).Adj ⟨u', hu'⟩ ⟨v.val, hv_rest⟩ := by
        change G.Adj u' v.val
        rw [hEq]
        exact hadj
      exact ⟨⟨v.val, hv_rest⟩, K.mem_supp_of_adj_mem_supp hu'K hadj', rfl⟩

/-- If `G.induce H` is connected and `w₀ ∈ H ∩ B`, then every connected component of
`G.induce (H \ B)` has a vertex adjacent to some vertex of `B`. -/
private lemma exists_adj_component_of_connected {V : Type*} {G : SimpleGraph V} {H B : Set V}
    (hconn : (G.induce H).Connected)
    (K : (G.induce (H \ B)).ConnectedComponent)
    {w₀ : V} (hw₀H : w₀ ∈ H) (hw₀B : w₀ ∈ B) :
    ∃ y ∈ Subtype.val '' K.supp, ∃ b ∈ B, G.Adj y b := by
  obtain ⟨x, hxK⟩ := K.nonempty_supp
  have hxH : x.val ∈ H := x.property.1
  obtain ⟨p⟩ := hconn.preconnected ⟨x.val, hxH⟩ ⟨w₀, hw₀H⟩
  exact walk_exit_component K p ⟨x, hxK, rfl⟩ hw₀B

/-- Embedding `pathGraph 1` onto any vertex of `G`. -/
private def pathGraphOneEmbedding {V : Type*} (G : SimpleGraph V) (v : V) :
    pathGraph 1 ↪g G where
  toFun _ := v
  inj' i j _ := Subsingleton.elim i j
  map_rel_iff' {i j} := by
    rw [pathGraph_adj]
    constructor
    · intro h; exact (G.ne_of_adj h rfl).elim
    · intro h; omega

/-- Extending an induced `k`-path `p` by a new vertex `b` adjacent exclusively to `p (k - 1)`. -/
private def extendPath {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (p : pathGraph k ↪g G) (b : V)
    (hdisj : ∀ i : Fin k, p i ≠ b)
    (hadj_last : G.Adj (p ⟨k - 1, by omega⟩) b)
    (hnoadj : ∀ i : Fin k, i.val + 1 < k → ¬ G.Adj (p i) b) :
    pathGraph (k + 1) ↪g G where
  toFun i := if h : i.val < k then p ⟨i.val, h⟩ else b
  inj' i j hij := by
    dsimp only at hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hfin := p.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij (hdisj ⟨i.val, hi⟩)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (hdisj ⟨j.val, hj⟩)
    · exact Fin.ext (by omega)
  map_rel_iff' {i j} := by
    change G.Adj (if h : i.val < k then p ⟨i.val, h⟩ else b)
      (if h : j.val < k then p ⟨j.val, h⟩ else b) ↔ (pathGraph (k + 1)).Adj i j
    rw [pathGraph_adj]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      rw [p.map_rel_iff, pathGraph_adj]
    · simp only [hi, hj, ↓reduceDIte]
      constructor
      · intro hadj
        by_cases hlt : i.val + 1 < k
        · exact absurd hadj (hnoadj ⟨i.val, hi⟩ hlt)
        · left; omega
      · intro h
        have hi_eq : (⟨i.val, hi⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi_eq]
        exact hadj_last
    · simp only [hi, hj, ↓reduceDIte]
      constructor
      · intro hadj
        by_cases hlt : j.val + 1 < k
        · exact absurd hadj.symm (hnoadj ⟨j.val, hj⟩ hlt)
        · right; omega
      · intro h
        have hj_eq : (⟨j.val, hj⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq]
        exact hadj_last.symm
    · simp only [hi, hj, ↓reduceDIte]
      constructor
      · intro hadj; exact (G.ne_of_adj hadj rfl).elim
      · intro h; omega

/-- Any subset of a vertex neighborhood has strictly smaller clique number. -/
private lemma cliqueNum_induce_subset_neighborSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {ω : ℕ} (hω : G.cliqueNum ≤ ω + 1) (u : V) {B : Set V} (hB : B ⊆ G.neighborSet u) :
    (G.induce B).cliqueNum ≤ ω := by
  classical
  obtain ⟨t, ht⟩ := (G.induce B).exists_isNClique_cliqueNum
  let s : Finset V := insert u (t.image Subtype.val)
  have hu_notMem : u ∉ t.image Subtype.val := by
    intro hu
    rcases Finset.mem_image.mp hu with ⟨x, _, hxu⟩
    have hxB : x.val ∈ G.neighborSet u := hB x.property
    rw [mem_neighborSet, hxu] at hxB
    exact G.ne_of_adj hxB rfl
  have hs_clique : G.IsClique (s : Set V) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
    · exact absurd rfl hab
    · exact hB y.property
    · exact (hB x.property).symm
    · have hxy : x ≠ y := fun h => hab (congrArg Subtype.val h)
      exact ht.isClique hx hy hxy
  have hcard : s.card = t.card + 1 := by
    rw [Finset.card_insert_of_notMem hu_notMem,
      Finset.card_image_of_injective t Subtype.val_injective]
  have hle : s.card ≤ G.cliqueNum := hs_clique.card_le_cliqueNum
  have htcard : t.card = (G.induce B).cliqueNum := ht.card_eq
  omega

/-- Induced subgraph of a `P_n`-free graph is `P_n`-free. -/
private lemma not_isIndContained_induce {V W : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    (hT : ¬ T.IsIndContained G) (S : Set V) : ¬ T.IsIndContained (G.induce S) :=
  fun ⟨e⟩ => hT ⟨(Embedding.induce S).comp e⟩

/-- Gyárfás's depth induction: if every neighborhood subset is `C`-colorable and `G` is `P_n`-free,
then any connected induced subgraph `H` disjoint from an induced `k`-path `p` (with `k + m = n`),
having no edges to the first `k - 1` vertices of `p` and at least one edge to `p (k - 1)`,
is `(m * C)`-colorable. -/
private lemma gyarfas_layer {V : Type*} {G : SimpleGraph V} {n C : ℕ}
    (hPn : ¬ (pathGraph n).IsIndContained G)
    (hnbhd : ∀ u : V, ∀ B : Set V, B ⊆ G.neighborSet u → (G.induce B).Colorable C) :
    ∀ (m k : ℕ), k + m = n → ∀ (hk : 1 ≤ k),
      ∀ (p : pathGraph k ↪g G) (H : Set V),
        (G.induce H).Connected →
        (∀ i : Fin k, p i ∉ H) →
        (∀ w ∈ H, ∀ i : Fin k, i.val + 1 < k → ¬ G.Adj (p i) w) →
        (∃ w ∈ H, G.Adj (p ⟨k - 1, by omega⟩) w) →
        (G.induce H).Colorable (m * C) := by
  intro m
  induction m with
  | zero =>
    intro k hkm _ p _ _ _ _ _
    have hkn : k = n := by omega
    subst hkn
    exact (hPn ⟨p⟩).elim
  | succ m ih =>
    intro k hkm hk p H hconn hdisj hnoadj hadj_last
    let B : Set V := {w ∈ H | G.Adj (p ⟨k - 1, by omega⟩) w}
    have hB_color : (G.induce B).Colorable C :=
      hnbhd (p ⟨k - 1, by omega⟩) B (fun _ hw => hw.2)
    have hrest_color : (G.induce (H \ B)).Colorable (m * C) := by
      rw [colorable_iff_forall_connectedComponent]
      intro K
      let S : Set V := Subtype.val '' K.supp
      let e : K.toSimpleGraph ≃g G.induce S := induceImageIso G (H \ B) K.supp
      have hS_conn : (G.induce S).Connected := connected_of_iso e K.connected_toSimpleGraph
      obtain ⟨w₀, hw₀H, hw₀adj⟩ := hadj_last
      have hw₀B : w₀ ∈ B := ⟨hw₀H, hw₀adj⟩
      obtain ⟨y, hyS, b, hbB, hyb⟩ := exists_adj_component_of_connected hconn K hw₀H hw₀B
      have hS_sub : S ⊆ H \ B := by
        rintro _ ⟨⟨v, hv⟩, _, rfl⟩
        exact hv
      let p' : pathGraph (k + 1) ↪g G :=
        extendPath hk p b
          (fun i hi => hdisj i (hi ▸ hbB.1))
          hbB.2
          (fun i hi => hnoadj b hbB.1 i hi)
      have hS_color : (G.induce S).Colorable (m * C) := by
        apply ih (k + 1) (by omega) (by omega) p' S hS_conn
        · intro i
          change (if h : i.val < k then p ⟨i.val, h⟩ else b) ∉ S
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte]
            exact fun hmem => hdisj ⟨i.val, hi⟩ (hS_sub hmem).1
          · simp only [hi, ↓reduceDIte]
            exact fun hmem => (hS_sub hmem).2 hbB
        · intro w hwS i hi
          have hik : i.val < k := by omega
          change ¬ G.Adj (if h : i.val < k then p ⟨i.val, h⟩ else b) w
          simp only [hik, ↓reduceDIte]
          by_cases hlt : i.val + 1 < k
          · exact hnoadj w (hS_sub hwS).1 ⟨i.val, hik⟩ hlt
          · have hi_eq : (⟨i.val, hik⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hi_eq]
            intro hadj_w
            exact (hS_sub hwS).2 ⟨(hS_sub hwS).1, hadj_w⟩
        · refine ⟨y, hyS, ?_⟩
          change G.Adj (if h : (k + 1 - 1) < k then p ⟨k + 1 - 1, h⟩ else b) y
          have hnot : ¬ (k + 1 - 1 < k) := by omega
          simp only [hnot, ↓reduceDIte]
          exact hyb.symm
      exact hS_color.of_hom e.toHom
    have hsub : H ⊆ B ∪ (H \ B) := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr ⟨hx, hxB⟩
    have hcomb := colorable_of_subset_union hsub hB_color hrest_color
    have heq : C + m * C = (m + 1) * C := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [heq] at hcomb
    exact hcomb

/-- Main inductive claim: every finite `P_n`-free graph (`n ≥ 1`) with clique number at most `ω`
is `gyarfasBound n ω`-colorable. -/
private lemma gyarfas_colorable_of_cliqueNum_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ ω : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      ¬ (pathGraph n).IsIndContained G → G.cliqueNum ≤ ω → G.Colorable (gyarfasBound n ω) := by
  intro ω
  induction ω with
  | zero =>
    intro V _ G _ hω
    have hempty : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      exact G.cliqueNum_ne_zero_of_finite (Nat.le_zero.mp hω)
    exact Colorable.of_isEmpty 0
  | succ ω ih =>
    intro V _ G hPn hω
    change G.Colorable (1 + (n - 1) * gyarfasBound n ω)
    have hnbhd : ∀ u : V, ∀ B : Set V, B ⊆ G.neighborSet u →
        (G.induce B).Colorable (gyarfasBound n ω) := by
      intro u B hB
      exact ih (G.induce B) (not_isIndContained_induce hPn B)
        (cliqueNum_induce_subset_neighborSet_le hω u hB)
    rw [colorable_iff_forall_connectedComponent]
    intro K
    change (G.induce K.supp).Colorable (1 + (n - 1) * gyarfasBound n ω)
    let H : Set V := K.supp
    have hconn : (G.induce H).Connected := K.connected_toSimpleGraph
    obtain ⟨v₀, hv₀H⟩ := K.nonempty_supp
    have hv₀_color : (G.induce ({v₀} : Set V)).Colorable 1 := colorable_induce_singleton G v₀
    have hrest_color : (G.induce (H \ {v₀})).Colorable ((n - 1) * gyarfasBound n ω) := by
      rw [colorable_iff_forall_connectedComponent]
      intro K'
      let S : Set V := Subtype.val '' K'.supp
      let e : K'.toSimpleGraph ≃g G.induce S := induceImageIso G (H \ {v₀}) K'.supp
      have hS_conn : (G.induce S).Connected := connected_of_iso e K'.connected_toSimpleGraph
      obtain ⟨y, hyS, b, hb, hyb⟩ :=
        exists_adj_component_of_connected (B := {v₀}) hconn K' hv₀H rfl
      have hbv₀ : b = v₀ := hb
      rw [hbv₀] at hyb
      have hS_sub : S ⊆ H \ {v₀} := by
        rintro _ ⟨⟨v, hv⟩, _, rfl⟩
        exact hv
      have hS_color : (G.induce S).Colorable ((n - 1) * gyarfasBound n ω) := by
        apply gyarfas_layer hPn hnbhd (n - 1) 1 (by omega) (le_refl 1)
          (pathGraphOneEmbedding G v₀) S hS_conn
        · intro _ hmem
          exact (hS_sub hmem).2 rfl
        · intro _ _ i hi
          omega
        · exact ⟨y, hyS, hyb.symm⟩
      exact hS_color.of_hom e.toHom
    have hsub : H ⊆ ({v₀} : Set V) ∪ (H \ {v₀}) := by
      intro x hx
      by_cases hxv : x ∈ ({v₀} : Set V)
      · exact Or.inl hxv
      · exact Or.inr ⟨hx, hxv⟩
    exact colorable_of_subset_union hsub hv₀_color hrest_color

end GyarfasPathProof

theorem gyarfas_sumner_conjecture.variants.path (n : ℕ) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy (pathGraph n) f := by
  cases n with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro V _ _ G _ hPn
    exact (hPn IsIndContained.of_isEmpty).elim
  | succ n =>
    refine ⟨gyarfasBound (n + 1), ?_⟩
    intro V _ _ G _ hPn
    exact (gyarfas_colorable_of_cliqueNum_le (Nat.succ_pos n) G.cliqueNum G hPn le_rfl).chromaticNumber_le

end GyarfasSumnerConjecture

