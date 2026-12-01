module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos133

open scoped Classical in
/--
`f n` is the least possible maximum degree of a triangle-free graph on `n` vertices with
diameter `2`, i.e. the largest `f` such that every such graph has a vertex of degree `≥ f`.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d}

/-- Moore-type bound: a graph of diameter `2` with maximum degree `≤ d` has at most
`(d + 1) ^ 2` vertices. -/
lemma card_le_of_diam_two {n : ℕ} (G : SimpleGraph (Fin n)) [∀ v, Fintype (G.neighborSet v)]
    (d : ℕ) (hdiam : G.diam = 2) (hdeg : ∀ v, G.degree v ≤ d) : n ≤ (d + 1) ^ 2 := by
  have hne : G.diam ≠ 0 := by omega
  have hnt : Nontrivial (Fin n) := G.nontrivial_of_diam_ne_zero hne
  have htop : G.ediam ≠ ⊤ := G.ediam_ne_top_of_diam_ne_zero hne
  have hconn : G.Connected := G.connected_of_ediam_ne_top htop
  obtain ⟨v₀⟩ : Nonempty (Fin n) := inferInstance
  have hsub : (Finset.univ : Finset (Fin n)) ⊆
      insert v₀ (G.neighborFinset v₀ ∪ (G.neighborFinset v₀).biUnion (fun a => G.neighborFinset a)) := by
    intro v _
    have hd : G.dist v₀ v ≤ 2 := hdiam ▸ G.dist_le_diam htop
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ v
    rw [← hp] at hd
    match p, hd with
    | .nil, _ => exact Finset.mem_insert_self _ _
    | .cons h .nil, _ =>
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((G.mem_neighborFinset _ _).2 h))
    | .cons h (.cons h' .nil), _ =>
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.2 ⟨_, (G.mem_neighborFinset _ _).2 h,
        (G.mem_neighborFinset _ _).2 h'⟩
    | .cons _ (.cons _ (.cons _ _)), hd => simp at hd
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 := Finset.card_insert_le v₀
    (G.neighborFinset v₀ ∪ (G.neighborFinset v₀).biUnion (fun a => G.neighborFinset a))
  have h3 := Finset.card_union_le (G.neighborFinset v₀)
    ((G.neighborFinset v₀).biUnion (fun a => G.neighborFinset a))
  have h4 := Finset.card_biUnion_le (s := G.neighborFinset v₀) (t := fun a => G.neighborFinset a)
  have h5 : ∑ a ∈ G.neighborFinset v₀, (G.neighborFinset a).card ≤
      (G.neighborFinset v₀).card • d := by
    apply Finset.sum_le_card_nsmul
    intro a _
    rw [card_neighborFinset_eq_degree]
    exact hdeg a
  have h6 : (G.neighborFinset v₀).card ≤ d := by
    rw [card_neighborFinset_eq_degree]; exact hdeg v₀
  rw [smul_eq_mul] at h5
  have h7 : (G.neighborFinset v₀).card * d ≤ d * d := Nat.mul_le_mul_right d h6
  nlinarith

/-- The star graph on `Fin n` (for `n ≥ 3`) is triangle-free with diameter `2`. -/
lemma star_mem {n : ℕ} (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 := by
  set c : Fin n := ⟨0, by omega⟩ with hc
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun a b => a = c ∨ b = c)
  have hadj : ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a = c ∨ b = c) := by
    intro a b
    simp only [G, fromRel_adj]
    tauto
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    rw [is3Clique_iff] at hs
    obtain ⟨a, b, e, hab, hae, hbe, -⟩ := hs
    rw [hadj] at hab hae hbe
    rcases hab with ⟨hab1, hab2⟩
    rcases hae with ⟨hae1, hae2⟩
    rcases hbe with ⟨hbe1, hbe2⟩
    rcases hab2 with h | h <;> rcases hae2 with h' | h' <;> rcases hbe2 with h'' | h'' <;>
      subst_vars <;> simp_all
  · have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    have hle : G.ediam ≤ 2 := by
      apply ediam_le_of_edist_le
      intro u v
      by_cases huv : u = v
      · subst huv; simp
      by_cases hu : u = c
      · have h : G.Adj u v := (hadj u v).2 ⟨huv, Or.inl hu⟩
        exact (edist_le (Walk.cons h Walk.nil)).trans (by simp)
      by_cases hv : v = c
      · have h : G.Adj u v := (hadj u v).2 ⟨huv, Or.inr hv⟩
        exact (edist_le (Walk.cons h Walk.nil)).trans (by simp)
      have h1 : G.Adj u c := (hadj u c).2 ⟨hu, Or.inr rfl⟩
      have h2 : G.Adj c v := (hadj c v).2 ⟨fun h => hv h.symm, Or.inl rfl⟩
      exact (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by simp)
    have h0 : G.ediam ≠ 0 := ediam_ne_zero
    have h1 : G.ediam ≠ 1 := by
      rw [Ne, ediam_eq_one]
      intro hG
      have : G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by
        rw [hG]; simp
      rw [hadj] at this
      simp [hc, Fin.ext_iff] at this
    have hne : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    unfold SimpleGraph.diam
    lift G.ediam to ℕ using hne with k hk
    simp only [ENat.toNat_natCast]
    have : k ≤ 2 := by exact_mod_cast hle
    have : k ≠ 0 := by exact_mod_cast h0
    have : k ≠ 1 := by exact_mod_cast h1
    omega

lemma f_bound {n : ℕ} (hn : 3 ≤ n) : n ≤ (f n + 1) ^ 2 := by
  classical
  obtain ⟨G, hG3, hGd⟩ := star_mem hn
  have hne : {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧
      ∀ v, G.degree v ≤ d}.Nonempty :=
    ⟨n, G, hG3, hGd, fun v => (G.degree_lt_card_verts v).le.trans (by simp)⟩
  obtain ⟨H, -, hHd, hHdeg⟩ := Nat.sInf_mem hne
  exact card_le_of_diam_two H _ hHd hHdeg

theorem erdos_133.variants.lower_bound : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (1 - ε) * √n ≤ f n := by
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨⌈(1 / ε) ^ 2⌉₊ + 3, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hb := f_bound hn3
  have hnR : (n : ℝ) ≤ ((f n : ℝ) + 1) ^ 2 := by exact_mod_cast hb
  have hsq : √(n : ℝ) ≤ (f n : ℝ) + 1 := Real.sqrt_le_iff.2 ⟨by positivity, hnR⟩
  have hceil : (1 / ε) ^ 2 ≤ (n : ℝ) := by
    have := Nat.le_ceil ((1 / ε) ^ 2)
    have : ((⌈(1 / ε) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈(1 / ε) ^ 2⌉₊ ≤ n)
    linarith
  have h1 : 1 / ε ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le hceil
  have h2 : 1 ≤ ε * √(n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  nlinarith

end Erdos133
