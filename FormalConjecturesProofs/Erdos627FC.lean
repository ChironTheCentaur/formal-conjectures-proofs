module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

open Filter SimpleGraph
open scoped Topology Asymptotics

namespace Erdos627

noncomputable def maxChromaticCliqueRatio (n : ℕ) : ℝ :=
  ⨆ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)

/-! ### Part 1: Lower bound helpers -/

private def cliqueEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph S).edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

private lemma card_cliqueEdges {n : ℕ} (S : Finset (Fin n)) :
    (cliqueEdges S).card = S.card.choose 2 := by
  classical
  simp only [cliqueEdges, Finset.card_map, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_coe]

private lemma cliqueEdges_subset_top {n : ℕ} (S : Finset (Fin n)) :
    cliqueEdges S ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  classical
  intro e he
  simp only [cliqueEdges, Finset.mem_map, Function.Embedding.coeFn_mk] at he
  rcases he with ⟨e', he', rfl⟩
  rcases e' with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
  change s(a, b) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  simpa using he'

private lemma mem_cliqueEdges_iff {n : ℕ} {S : Finset (Fin n)} {x y : Fin n} :
    s(x, y) ∈ cliqueEdges S ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  classical
  constructor
  · intro h
    simp only [cliqueEdges, Finset.mem_map, Function.Embedding.coeFn_mk] at h
    rcases h with ⟨e, he, hxy⟩
    rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hab : a ≠ b := by simpa using he
    change s(a, b) = s(x, y) at hxy
    rw [Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hx, hy, hne⟩
    simp only [cliqueEdges, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp [hne]

/-- Erdős (1947) counting argument: if `2 * C(n, k) < 2 ^ C(k, 2)` and `k ≤ n`,
there is a graph on `Fin n` with neither a `k`-clique nor a `k`-independent set. -/
private lemma exists_cliqueFree_indepSetFree {n k : ℕ} (hkn : k ≤ n)
    (hcount : 2 * n.choose k < 2 ^ (k.choose 2)) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ G.IndepSetFree k := by
  classical
  let U : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hUcard : U.card = n.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  let bad : Finset (Finset (Sym2 (Fin n))) :=
    (Finset.univ.powersetCard k).biUnion fun S =>
      U.powerset.filter (fun F => cliqueEdges S ⊆ F) ∪ (U \ cliqueEdges S).powerset
  have hbad_card : bad.card < U.powerset.card := by
    have hstep1 : bad.card ≤
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((U.powerset.filter (fun F => cliqueEdges S ⊆ F)).card +
            (U \ cliqueEdges S).powerset.card) := by
      refine Finset.card_biUnion_le.trans ?_
      exact Finset.sum_le_sum fun S _ => Finset.card_union_le _ _
    have hstep2 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (U.powerset.filter (fun F => cliqueEdges S ⊆ F)).card +
          (U \ cliqueEdges S).powerset.card ≤ 2 * 2 ^ (n.choose 2 - k.choose 2) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hES_sub : cliqueEdges S ⊆ U := cliqueEdges_subset_top S
      have hES_card : (cliqueEdges S).card = k.choose 2 := by
        rw [card_cliqueEdges, hScard]
      have hdiff_card : (U \ cliqueEdges S).card = n.choose 2 - k.choose 2 := by
        rw [Finset.card_sdiff_of_subset hES_sub, hUcard, hES_card]
      have hpow_card : (U \ cliqueEdges S).powerset.card = 2 ^ (n.choose 2 - k.choose 2) := by
        rw [Finset.card_powerset, hdiff_card]
      have hfilt_sub :
          U.powerset.filter (fun F => cliqueEdges S ⊆ F) ⊆
            (U \ cliqueEdges S).powerset.image (· ∪ cliqueEdges S) := by
        intro F hF
        simp only [Finset.mem_filter, Finset.mem_powerset] at hF
        simp only [Finset.mem_image, Finset.mem_powerset]
        refine ⟨F \ cliqueEdges S, Finset.sdiff_subset_sdiff hF.1 subset_rfl, ?_⟩
        exact Finset.sdiff_union_of_subset hF.2
      have hfilt_card :
          (U.powerset.filter (fun F => cliqueEdges S ⊆ F)).card ≤
            2 ^ (n.choose 2 - k.choose 2) := by
        calc
          (U.powerset.filter (fun F => cliqueEdges S ⊆ F)).card
              ≤ ((U \ cliqueEdges S).powerset.image (· ∪ cliqueEdges S)).card :=
                Finset.card_le_card hfilt_sub
          _ ≤ (U \ cliqueEdges S).powerset.card := Finset.card_image_le
          _ = 2 ^ (n.choose 2 - k.choose 2) := hpow_card
      omega
    have hsum : bad.card ≤ 2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
      calc
        bad.card ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (2 * 2 ^ (n.choose 2 - k.choose 2)) := hstep1.trans (Finset.sum_le_sum hstep2)
        _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card *
              (2 * 2 ^ (n.choose 2 - k.choose 2)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            ring
    have hpow_pos : 0 < 2 ^ (n.choose 2 - k.choose 2) := by positivity
    have hle_choose2 : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hkn
    calc
      bad.card ≤ 2 * n.choose k * 2 ^ (n.choose 2 - k.choose 2) := hsum
      _ < 2 ^ (k.choose 2) * 2 ^ (n.choose 2 - k.choose 2) :=
          Nat.mul_lt_mul_of_pos_right hcount hpow_pos
      _ = 2 ^ (k.choose 2 + (n.choose 2 - k.choose 2)) := (pow_add 2 _ _).symm
      _ = 2 ^ (n.choose 2) := by rw [Nat.add_sub_of_le hle_choose2]
      _ = U.powerset.card := by rw [Finset.card_powerset, hUcard]
  obtain ⟨F, hFU, hFnotbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  have hFsub : F ⊆ U := Finset.mem_powerset.mp hFU
  refine ⟨SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n))), ?_, ?_⟩
  · intro S hS
    have hScard : S.card = k := hS.card_eq
    have hES_sub_F : cliqueEdges S ⊆ F := by
      intro e he
      rcases e with ⟨x, y⟩
      rcases mem_cliqueEdges_iff.mp he with ⟨hx, hy, hne⟩
      have hadj : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).Adj x y :=
        hS.isClique hx hy hne
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      exact hadj.1
    apply hFnotbad
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hFU, hES_sub_F⟩)
  · intro S hS
    have hScard : S.card = k := hS.card_eq
    have hF_sub_diff : F ⊆ U \ cliqueEdges S := by
      intro e he
      refine Finset.mem_sdiff.mpr ⟨hFsub he, ?_⟩
      intro heS
      rcases e with ⟨x, y⟩
      rcases mem_cliqueEdges_iff.mp heS with ⟨hx, hy, hne⟩
      have hnadj : ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).Adj x y :=
        hS.isIndepSet hx hy hne
      exact hnadj (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hne⟩)
    apply hFnotbad
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_powerset.mpr hF_sub_diff)

private lemma cliqueNum_le_of_cliqueFree {V : Type*} [Finite V] (G : SimpleGraph V) {m : ℕ}
    (hfree : G.CliqueFree (m + 1)) : G.cliqueNum ≤ m := by
  by_contra h
  push Not at h
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hscard : s.card = G.cliqueNum := hs.card_eq
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (by omega : m + 1 ≤ s.card)
  exact hfree t ⟨hs.isClique.subset hts, htcard⟩

private lemma indepNum_le_of_indepSetFree {V : Type*} [Finite V] (G : SimpleGraph V) {m : ℕ}
    (hfree : G.IndepSetFree (m + 1)) : G.indepNum ≤ m := by
  rw [← G.cliqueNum_compl]
  exact cliqueNum_le_of_cliqueFree Gᶜ (G.cliqueFree_compl.mpr hfree)

private lemma card_le_chromaticNumber_mul_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.chromaticNumber.toNat * G.indepNum := by
  classical
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  have huniv : (Finset.univ : Finset V) ⊆
      (Finset.univ : Finset (Fin G.chromaticNumber.toNat)).biUnion
        (fun i => Finset.univ.filter (fun v : V => C v = i)) := by
    intro v _
    exact Finset.mem_biUnion.mpr ⟨C v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ ((Finset.univ : Finset (Fin G.chromaticNumber.toNat)).biUnion
          (fun i => Finset.univ.filter (fun v : V => C v = i))).card := Finset.card_le_card huniv
    _ ≤ ∑ i : Fin G.chromaticNumber.toNat, (Finset.univ.filter (fun v : V => C v = i)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin G.chromaticNumber.toNat, G.indepNum := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply SimpleGraph.IsIndepSet.card_le_indepNum
        have hcoe : ((Finset.univ.filter (fun v : V => C v = i) : Finset V) : Set V) =
            C.colorClass i := by
          ext v
          simp [SimpleGraph.Coloring.colorClass]
        rw [hcoe]
        exact C.isIndepSet_colorClass i
    _ = G.chromaticNumber.toNat * G.indepNum := by
        simp

private lemma bddAbove_ratio_range (n : ℕ) :
    BddAbove (Set.range fun G : SimpleGraph (Fin n) =>
      (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)) :=
  (Set.finite_range _).bddAbove

private lemma ratio_nonneg (n : ℕ) : 0 ≤ maxChromaticCliqueRatio n := by
  refine le_trans ?_ (le_ciSup (bddAbove_ratio_range n) (⊥ : SimpleGraph (Fin n)))
  positivity

private lemma count_ineq_of_ceil_logb {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hlog : 2 * Real.logb 2 (n : ℝ) ≤ (m : ℝ)) :
    2 * n.choose (m + 1) < 2 ^ ((m + 1).choose 2) := by
  set k := m + 1 with hk_def
  by_cases h0 : n.choose k = 0
  · rw [h0]
    positivity
  · have hpos : 0 < n.choose k := Nat.pos_of_ne_zero h0
    have hfac : 2 < k.factorial := by
      have h3 : 3 ≤ k := by omega
      have hle : (3 : ℕ).factorial ≤ k.factorial := Nat.factorial_le h3
      have h3val : (3 : ℕ).factorial = 6 := by decide
      omega
    have h1 : 2 * n.choose k < k.factorial * n.choose k :=
      Nat.mul_lt_mul_of_pos_right hfac hpos
    have h2 : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    have h3 : n ^ k ≤ 2 ^ (k.choose 2) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog' : Real.logb 2 (n : ℝ) ≤ (m : ℝ) / 2 := by linarith
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) :=
        (Real.logb_le_iff_le_rpow (by norm_num) hn_pos).mp hlog'
      have hpow_le : (n : ℝ) ^ k ≤ ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ k :=
        pow_le_pow_left₀ hn_pos.le hn_le k
      have hchoose2_nat : 2 * k.choose 2 = k * m := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose k 2
        have h2fac : (2 : ℕ).factorial = 2 := by decide
        have hdesc2 : k.descFactorial 2 = k * m := by
          simp [Nat.descFactorial_succ, hk_def]
          ring
        rw [hdesc2, h2fac] at hdesc
        exact hdesc.symm
      have hchoose2_real : ((k.choose 2 : ℕ) : ℝ) = ((m : ℝ) / 2) * (k : ℝ) := by
        have hcast : (2 : ℝ) * ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) := by
          exact_mod_cast hchoose2_nat
        linarith
      have hrhs : ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ k = ((2 ^ (k.choose 2) : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← hchoose2_real, Real.rpow_natCast]
        norm_cast
      have hreal : ((n ^ k : ℕ) : ℝ) ≤ ((2 ^ (k.choose 2) : ℕ) : ℝ) := by
        rw [← hrhs]
        simpa using hpow_le
      exact_mod_cast hreal
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) h3

/-! ### Part 2: Upper bound helpers -/

/-- Erdős–Szekeres finite Ramsey theorem on a subset `S`. -/
private lemma erdos_szekeres {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (a b : ℕ) (S : Finset V), (a + b).choose a ≤ S.card →
      (∃ K ⊆ S, G.IsNClique (a + 1) K) ∨ (∃ I ⊆ S, G.IsNIndepSet (b + 1) I) := by
  intro a
  induction a with
  | zero =>
    intro b S hS
    simp only [zero_add, Nat.choose_zero_right] at hS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    left
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_⟩
    exact SimpleGraph.isNClique_singleton.mpr rfl
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro S hS
      simp only [add_zero, Nat.choose_self] at hS
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      right
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_⟩
      exact ⟨by simp [SimpleGraph.isIndepSet_iff], Finset.card_singleton v⟩
    | succ b ihb =>
      intro S hS
      have hchoose : (a + 1 + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + ((a + 1) + b).choose (a + 1) := by
        have h1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
        have h2 : a + (b + 1) = a + b + 1 := by omega
        have h3 : a + 1 + b = a + b + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ]
      have hpos_choose : 0 < (a + 1 + (b + 1)).choose (a + 1) :=
        Nat.choose_pos (by omega)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le hpos_choose hS)
      let S' := S.erase v
      let N₁ := S'.filter (fun w => G.Adj v w)
      let N₂ := S'.filter (fun w => ¬ G.Adj v w)
      have hcard_split : N₁.card + N₂.card = S'.card :=
        Finset.card_filter_add_card_filter_not (fun w => G.Adj v w)
      have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
      have hbranch : (a + (b + 1)).choose a ≤ N₁.card ∨ ((a + 1) + b).choose (a + 1) ≤ N₂.card := by
        omega
      rcases hbranch with h1 | h2
      · rcases iha (b + 1) N₁ h1 with ⟨K, hKN₁, hK⟩ | ⟨I, hIN₁, hI⟩
        · left
          have hvnot : v ∉ K := fun hvK =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (hKN₁ hvK)).1).1 rfl
          have hsub : insert v K ⊆ S := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hwK
            · exact hv
            · exact Finset.erase_subset v S (Finset.mem_filter.mp (hKN₁ hwK)).1
          refine ⟨insert v K, hsub, ?_, ?_⟩
          · rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hvnot]
            refine ⟨hK.isClique, fun w hw => ?_⟩
            exact (Finset.mem_filter.mp (hKN₁ hw)).2
          · rw [Finset.card_insert_of_notMem hvnot, hK.card_eq]
        · right
          refine ⟨I, fun w hw => Finset.erase_subset v S (Finset.mem_filter.mp (hIN₁ hw)).1, hI⟩
      · rcases ihb N₂ h2 with ⟨K, hKN₂, hK⟩ | ⟨I, hIN₂, hI⟩
        · left
          refine ⟨K, fun w hw => Finset.erase_subset v S (Finset.mem_filter.mp (hKN₂ hw)).1, hK⟩
        · right
          have hvnot : v ∉ I := fun hvI =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (hIN₂ hvI)).1).1 rfl
          have hsub : insert v I ⊆ S := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hwI
            · exact hv
            · exact Finset.erase_subset v S (Finset.mem_filter.mp (hIN₂ hwI)).1
          refine ⟨insert v I, hsub, ?_, ?_⟩
          · rw [← SimpleGraph.isClique_compl, Finset.coe_insert,
              SimpleGraph.isClique_insert_of_notMem hvnot]
            refine ⟨by rw [SimpleGraph.isClique_compl]; exact hI.isIndepSet, fun w hw => ?_⟩
            have hw2 := Finset.mem_filter.mp (hIN₂ hw)
            exact ⟨(Finset.mem_erase.mp hw2.1).1.symm, hw2.2⟩
          · rw [Finset.card_insert_of_notMem hvnot, hI.card_eq]

/-- Auxiliary monotonicity inequality: `s * log(1 + 1/s) ≤ log(1 + s)` for `s ≥ 1`. -/
private lemma mul_log_one_add_inv_le_log_one_add {s : ℝ} (hs : 1 ≤ s) :
    s * Real.log (1 + 1 / s) ≤ Real.log (1 + s) := by
  let h : ℝ → ℝ := fun x => Real.log (1 + x) - x * Real.log (1 + 1 / x)
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt h (2 / (1 + x) - Real.log (1 + 1 / x)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h1x_pos : 0 < 1 + x := by linarith
    have h1inv_pos : 0 < 1 + 1 / x := by positivity
    have hd1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      simpa [one_div] using ha.log h1x_pos.ne'
    have hd2 : HasDerivAt (fun t : ℝ => 1 + 1 / t) (-(1 / x ^ 2)) x := by
      have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx_pos.ne'
      have hdiv : (fun t : ℝ => 1 + 1 / t) = (fun t : ℝ => 1 + t⁻¹) := by
        ext t; simp [one_div]
      rw [hdiv]
      simpa [one_div] using hinv.const_add 1
    have hd3 : HasDerivAt (fun t : ℝ => Real.log (1 + 1 / t))
        (-(1 / x ^ 2) / (1 + 1 / x)) x :=
      hd2.log h1inv_pos.ne'
    have hd4 : HasDerivAt (fun t : ℝ => t * Real.log (1 + 1 / t))
        (1 * Real.log (1 + 1 / x) + x * (-(1 / x ^ 2) / (1 + 1 / x))) x :=
      (hasDerivAt_id x).mul hd3
    have hsub := hd1.sub hd4
    convert hsub using 1
    field_simp [hx_pos.ne', h1x_pos.ne']
    ring
  have hmono : MonotoneOn h (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx1 : 1 ≤ x := interior_subset hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have h1x_pos : 0 < 1 + x := by linarith
      have h1inv_pos : 0 < 1 + 1 / x := by positivity
      rw [(hderiv x hx1).deriv]
      have hlog_le : Real.log (1 + 1 / x) ≤ 1 / x := by
        linarith [Real.log_le_sub_one_of_pos h1inv_pos]
      have hdiff : 0 ≤ 2 / (1 + x) - 1 / x := by
        have : 2 / (1 + x) - 1 / x = (x - 1) / (x * (1 + x)) := by
          field_simp [hx_pos.ne', h1x_pos.ne']
          ring
        rw [this]
        exact div_nonneg (by linarith) (by positivity)
      linarith
  have h1le : h 1 ≤ h s := hmono (le_refl (1 : ℝ)) hs hs
  have hh1 : h 1 = 0 := by simp [h]
  rw [hh1] at h1le
  linarith

/-- Auxiliary symmetric entropy bound:
`(1 / u) * log(1 + u^2) + u * log(1 + 1/u^2) ≤ 2 * log 2` for all `u > 0`. -/
private lemma entropy_sym_le_two_log_two {u : ℝ} (hu : 0 < u) :
    (1 / u) * Real.log (1 + u ^ 2) + u * Real.log (1 + 1 / u ^ 2) ≤ 2 * Real.log 2 := by
  let g : ℝ → ℝ := fun x => (1 / x) * Real.log (1 + x ^ 2) + x * Real.log (1 + 1 / x ^ 2)
  have hge1 : ∀ x : ℝ, 1 ≤ x → g x ≤ 2 * Real.log 2 := by
    have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
        HasDerivAt g (Real.log (1 + 1 / x ^ 2) - (1 / x ^ 2) * Real.log (1 + x ^ 2)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hx2_pos : 0 < x ^ 2 := by positivity
      have h1x2_pos : 0 < 1 + x ^ 2 := by positivity
      have h1inv_pos : 0 < 1 + 1 / x ^ 2 := by positivity
      have hd_inv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
        have h : (fun t : ℝ => 1 / t) = (fun t : ℝ => t⁻¹) := by ext t; simp [one_div]
        rw [h]
        simpa [one_div] using hasDerivAt_inv hx_pos.ne'
      have hd_sq : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_add 1)
      have hd_log1 : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) ((2 * x) / (1 + x ^ 2)) x :=
        hd_sq.log h1x2_pos.ne'
      have hd_term1 : HasDerivAt (fun t : ℝ => (1 / t) * Real.log (1 + t ^ 2))
          ((-(1 / x ^ 2)) * Real.log (1 + x ^ 2) + (1 / x) * ((2 * x) / (1 + x ^ 2))) x :=
        hd_inv.mul hd_log1
      have hd_inv2 : HasDerivAt (fun t : ℝ => 1 + 1 / t ^ 2) (-(2 * x) / (x ^ 2) ^ 2) x := by
        have h : (fun t : ℝ => 1 + 1 / t ^ 2) = (fun t : ℝ => 1 + (t ^ 2)⁻¹) := by
          ext t; simp [one_div]
        rw [h]
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        simpa using (hsq.inv hx2_pos.ne').const_add 1
      have hd_log2 : HasDerivAt (fun t : ℝ => Real.log (1 + 1 / t ^ 2))
          ((-(2 * x) / (x ^ 2) ^ 2) / (1 + 1 / x ^ 2)) x :=
        hd_inv2.log h1inv_pos.ne'
      have hd_term2 : HasDerivAt (fun t : ℝ => t * Real.log (1 + 1 / t ^ 2))
          (1 * Real.log (1 + 1 / x ^ 2) + x * ((-(2 * x) / (x ^ 2) ^ 2) / (1 + 1 / x ^ 2))) x :=
        (hasDerivAt_id x).mul hd_log2
      have hadd := hd_term1.add hd_term2
      convert hadd using 1
      field_simp [hx_pos.ne', h1x2_pos.ne']
      ring
    have hanti : AntitoneOn g (Set.Ici 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx1 : 1 ≤ x := interior_subset hx
        have hx2 : 1 ≤ x ^ 2 := by nlinarith
        have hx2_pos : 0 < x ^ 2 := by positivity
        rw [(hderiv x hx1).deriv]
        have hle := mul_log_one_add_inv_le_log_one_add hx2
        have hdiv : Real.log (1 + 1 / x ^ 2) ≤ (1 / x ^ 2) * Real.log (1 + x ^ 2) := by
          rw [one_div] at hle
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hx2_pos]
          linarith
        linarith
    intro x hx
    have hle := hanti (le_refl (1 : ℝ)) hx hx
    have hg1 : g 1 = 2 * Real.log 2 := by
      simp only [g]
      norm_num
      ring
    linarith
  by_cases hu1 : 1 ≤ u
  · exact hge1 u hu1
  · push Not at hu1
    have hinv1 : 1 ≤ 1 / u := (one_le_div hu).mpr hu1.le
    have hsym : g u = g (1 / u) := by
      simp only [g]
      have h1 : 1 / (1 / u) = u := one_div_one_div u
      have h2 : (1 / u) ^ 2 = 1 / u ^ 2 := by rw [div_pow, one_pow]
      have h3 : 1 / (1 / u) ^ 2 = u ^ 2 := by rw [h2, one_div_one_div]
      rw [h1, h3, h2]
      ring
    rw [show (1 / u) * Real.log (1 + u ^ 2) + u * Real.log (1 + 1 / u ^ 2) = g u from rfl, hsym]
    exact hge1 (1 / u) hinv1

/-- Sharp binomial bound `C(a + b, a) ≤ 2 ^ (2 * √(a * b))`. -/
private lemma choose_le_two_rpow_two_sqrt (a b : ℕ) :
    (((a + b).choose a : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * Real.sqrt ((a : ℝ) * (b : ℝ))) := by
  by_cases ha : a = 0
  · subst ha
    simp
  by_cases hb : b = 0
  · subst hb
    simp
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by positivity
  let p : ℝ := (a : ℝ) / ((a : ℝ) + (b : ℝ))
  let q : ℝ := (b : ℝ) / ((a : ℝ) + (b : ℝ))
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hpq : p + q = 1 := by
    simp only [p, q]
    field_simp [hab_pos.ne']
  have hbinom_le : p ^ a * q ^ b * (((a + b).choose a : ℕ) : ℝ) ≤ 1 := by
    have hsum := add_pow p q (a + b)
    rw [hpq, one_pow] at hsum
    have hmem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum
      (f := fun k => p ^ k * q ^ (a + b - k) * (((a + b).choose k : ℕ) : ℝ))
      (fun k _ => by positivity) hmem
    simpa [Nat.add_sub_cancel_left] using hterm.trans_eq hsum.symm
  have hinv_p : p⁻¹ = 1 + (b : ℝ) / (a : ℝ) := by
    simp only [p]
    field_simp [ha_pos.ne', hab_pos.ne']
  have hinv_q : q⁻¹ = 1 + (a : ℝ) / (b : ℝ) := by
    simp only [q]
    field_simp [hb_pos.ne', hab_pos.ne']
    ring
  have hchoose_le : (((a + b).choose a : ℕ) : ℝ) ≤
      (1 + (b : ℝ) / (a : ℝ)) ^ a * (1 + (a : ℝ) / (b : ℝ)) ^ b := by
    have hmul : p ^ a * q ^ b * (((a + b).choose a : ℕ) : ℝ) * (p⁻¹ ^ a * q⁻¹ ^ b) ≤
        1 * (p⁻¹ ^ a * q⁻¹ ^ b) :=
      mul_le_mul_of_nonneg_right hbinom_le (by positivity)
    have hcancel : p ^ a * q ^ b * (((a + b).choose a : ℕ) : ℝ) * (p⁻¹ ^ a * q⁻¹ ^ b) =
        (((a + b).choose a : ℕ) : ℝ) := by
      have hp1 : p ^ a * p⁻¹ ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow]
      have hq1 : q ^ b * q⁻¹ ^ b = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
      calc
        p ^ a * q ^ b * (((a + b).choose a : ℕ) : ℝ) * (p⁻¹ ^ a * q⁻¹ ^ b)
            = (p ^ a * p⁻¹ ^ a) * (q ^ b * q⁻¹ ^ b) * (((a + b).choose a : ℕ) : ℝ) := by ring
        _ = (((a + b).choose a : ℕ) : ℝ) := by rw [hp1, hq1]; ring
    rw [hcancel, one_mul, hinv_p, hinv_q] at hmul
    exact hmul
  have hchoose_pos : (0 : ℝ) < (((a + b).choose a : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have hlog_le : Real.log (((a + b).choose a : ℕ) : ℝ) ≤
      (a : ℝ) * Real.log (1 + (b : ℝ) / (a : ℝ)) + (b : ℝ) * Real.log (1 + (a : ℝ) / (b : ℝ)) := by
    have h1 := Real.log_le_log hchoose_pos hchoose_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    exact h1
  let u : ℝ := Real.sqrt ((b : ℝ) / (a : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = (b : ℝ) / (a : ℝ) := Real.sq_sqrt (by positivity)
  have hu_inv_sq : 1 / u ^ 2 = (a : ℝ) / (b : ℝ) := by
    rw [hu_sq]
    field_simp [ha_pos.ne', hb_pos.ne']
  have hab_sqrt_mul_inv : Real.sqrt ((a : ℝ) * (b : ℝ)) * (1 / u) = (a : ℝ) := by
    have hlhs_nonneg : 0 ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * (1 / u) := by positivity
    have hsq : (Real.sqrt ((a : ℝ) * (b : ℝ)) * (1 / u)) ^ 2 = (a : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow, hu_sq]
      field_simp [ha_pos.ne', hb_pos.ne']
    nlinarith [sq_eq_sq₀ hlhs_nonneg ha_pos.le]
  have hab_sqrt_mul : Real.sqrt ((a : ℝ) * (b : ℝ)) * u = (b : ℝ) := by
    have hlhs_nonneg : 0 ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * u := by positivity
    have hsq : (Real.sqrt ((a : ℝ) * (b : ℝ)) * u) ^ 2 = (b : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hu_sq]
      field_simp [ha_pos.ne']
    nlinarith [sq_eq_sq₀ hlhs_nonneg hb_pos.le]
  have hent := entropy_sym_le_two_log_two hu_pos
  have hent_mul : Real.sqrt ((a : ℝ) * (b : ℝ)) *
      ((1 / u) * Real.log (1 + u ^ 2) + u * Real.log (1 + 1 / u ^ 2)) ≤
      Real.sqrt ((a : ℝ) * (b : ℝ)) * (2 * Real.log 2) :=
    mul_le_mul_of_nonneg_left hent (Real.sqrt_nonneg _)
  have hlog_final : Real.log (((a + b).choose a : ℕ) : ℝ) ≤
      Real.log 2 * (2 * Real.sqrt ((a : ℝ) * (b : ℝ))) := by
    calc
      Real.log (((a + b).choose a : ℕ) : ℝ)
          ≤ (a : ℝ) * Real.log (1 + (b : ℝ) / (a : ℝ)) +
            (b : ℝ) * Real.log (1 + (a : ℝ) / (b : ℝ)) := hlog_le
      _ = Real.sqrt ((a : ℝ) * (b : ℝ)) *
            ((1 / u) * Real.log (1 + u ^ 2) + u * Real.log (1 + 1 / u ^ 2)) := by
          rw [hu_inv_sq, hu_sq, mul_add, ← mul_assoc, hab_sqrt_mul_inv, ← mul_assoc, hab_sqrt_mul]
      _ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * (2 * Real.log 2) := hent_mul
      _ = Real.log 2 * (2 * Real.sqrt ((a : ℝ) * (b : ℝ))) := by ring
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    (((a + b).choose a : ℕ) : ℝ)
        = Real.exp (Real.log (((a + b).choose a : ℕ) : ℝ)) := (Real.exp_log hchoose_pos).symm
    _ ≤ Real.exp (Real.log 2 * (2 * Real.sqrt ((a : ℝ) * (b : ℝ)))) :=
        Real.exp_le_exp.mpr hlog_final

/-- Peeling coloring lemma: if every subset of size `≥ m₀` contains a `t`-independent set (`t ≥ 1`),
then `G` can be properly colored with at most `|V| / t + m₀` colors. -/
private lemma chromaticNumber_toNat_le_of_indep_peeling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m₀ t : ℕ) (ht : 1 ≤ t)
    (hpeel : ∀ U : Finset V, m₀ ≤ U.card → ∃ I ⊆ U, G.IsNIndepSet t I) :
    G.chromaticNumber.toNat ≤ Fintype.card V / t + m₀ := by
  have hclaim : ∀ k : ℕ, ∀ U : Finset V, U.card = k →
      ∃ f : V → ℕ, (∀ v ∈ U, f v < U.card / t + m₀) ∧
        (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u ≠ f v) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro U hU
      by_cases hsmall : U.card < m₀
      · let e : U ≃ Fin U.card := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
        refine ⟨fun v => if hv : v ∈ U then (e ⟨v, hv⟩).val else 0, ?_, ?_⟩
        · intro v hv
          simp only [hv, ↓reduceDIte]
          exact lt_of_lt_of_le (e ⟨v, hv⟩).isLt (Nat.le_add_left_of_le hsmall.le)
        · intro u hu v hv hadj
          simp only [hu, hv, ↓reduceDIte]
          intro heq
          have heq' : e ⟨u, hu⟩ = e ⟨v, hv⟩ := Fin.ext heq
          have hsub : (⟨u, hu⟩ : U) = ⟨v, hv⟩ := e.injective heq'
          exact G.ne_of_adj hadj (congrArg Subtype.val hsub)
      · push Not at hsmall
        obtain ⟨I, hIU, hI⟩ := hpeel U hsmall
        have hIcard : I.card = t := hI.card_eq
        have htU : t ≤ U.card := hIcard ▸ Finset.card_le_card hIU
        have hdiff_card : (U \ I).card = U.card - t := by
          rw [Finset.card_sdiff_of_subset hIU, hIcard]
        have hdiff_lt : (U \ I).card < k := by omega
        obtain ⟨f', hf'_lt, hf'_adj⟩ := ih (U \ I).card hdiff_lt (U \ I) rfl
        have hdiv : (U \ I).card / t + 1 = U.card / t := by
          rw [hdiff_card]
          have : U.card = (U.card - t) + t := (Nat.sub_add_cancel htU).symm
          conv_rhs => rw [this, Nat.add_div_right _ (by omega : 0 < t)]
        let newColor := (U \ I).card / t + m₀
        refine ⟨fun v => if v ∈ I then newColor else f' v, ?_, ?_⟩
        · intro v hv
          by_cases hvI : v ∈ I
          · simp only [hvI, ↓reduceIte, newColor]
            omega
          · simp only [hvI, ↓reduceIte]
            have hlt := hf'_lt v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
            omega
        · intro u hu v hv hadj
          by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
          · exact False.elim (hI.isIndepSet huI hvI (G.ne_of_adj hadj) hadj)
          · simp only [huI, hvI, ↓reduceIte, newColor]
            have hlt := hf'_lt v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
            omega
          · simp only [huI, hvI, ↓reduceIte, newColor]
            have hlt := hf'_lt u (Finset.mem_sdiff.mpr ⟨hu, huI⟩)
            omega
          · simp only [huI, hvI, ↓reduceIte]
            exact hf'_adj u (Finset.mem_sdiff.mpr ⟨hu, huI⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩) hadj
  obtain ⟨f, hf_lt, hf_adj⟩ := hclaim (Fintype.card V) Finset.univ rfl
  have hcol : G.Colorable (Fintype.card V / t + m₀) := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v, hf_lt v (Finset.mem_univ v)⟩) ?_⟩
    intro u v hadj heq
    exact hf_adj u (Finset.mem_univ u) v (Finset.mem_univ v) hadj (congrArg Fin.val heq)
  exact ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le

/-- Convenience limit: `(logb 2 n) ^ d / n → 0` as `n → ∞`. -/
private lemma tendsto_logb_pow_div_nat (d : ℕ) :
    Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) ^ d / (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 d one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

/-- Convenience limit: `logb 2 n → ∞` as `n → ∞`. -/
private lemma tendsto_logb_two_nat :
    Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

/-- Convenience limit: for `m₀(n) = max 1 ⌊n / (logb 2 n)^3⌋₊`,
`logb 2 n / logb 2 (m₀ n) → 1` as `n → ∞`. -/
private lemma tendsto_logb_div_logb_m0 :
    Tendsto (fun n : ℕ =>
      Real.logb 2 (n : ℝ) / Real.logb 2 ((max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℕ) : ℝ))
      atTop (𝓝 1) := by
  have hL : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop := tendsto_logb_two_nat
  have hlog3 : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) ^ 3 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_logb_pow_div_nat 3
  have hlogL_div_L : Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp hL
    simpa [Function.comp_def] using h
  have hinvL : Tendsto (fun n : ℕ => (1 : ℝ) / Real.logb 2 (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hlower_lim : Tendsto (fun n : ℕ =>
      1 - 1 / Real.logb 2 (n : ℝ) - 3 * (Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hinvL).sub (hlogL_div_L.const_mul 3)
    simpa using h
  have hratio_lim : Tendsto (fun n : ℕ =>
      Real.logb 2 ((max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℕ) : ℝ) / Real.logb 2 (n : ℝ))
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hL.eventually (eventually_ge_atTop (2 : ℝ)),
        hlog3.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        eventually_ge_atTop 4] with n hLn hratio3 hn4
      have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hq_ge : 2 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) ^ 3 := by
        have h1 : Real.logb 2 (n : ℝ) ^ 3 < (1 / 2) * (n : ℝ) := by
          rwa [div_lt_iff₀ hn_pos] at hratio3
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hfloor_ge1 : 1 ≤ ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ :=
        Nat.le_floor (by linarith)
      have hm0_eq : max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ =
          ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ := max_eq_right hfloor_ge1
      have hm0_ge : (n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 3) ≤
          ((max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℕ) : ℝ) := by
        rw [hm0_eq]
        have hsub := Nat.sub_one_lt_floor ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 3)
        have hhalf : (n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 3) ≤
            (n : ℝ) / Real.logb 2 (n : ℝ) ^ 3 - 1 := by
          have : (n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 3) =
              ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 3) / 2 := by ring
          linarith
        linarith
      have hlog_ge : Real.logb 2 ((n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 3)) ≤
          Real.logb 2 ((max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hm0_ge
      have hlog_expand : Real.logb 2 ((n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 3)) =
          Real.logb 2 (n : ℝ) - 1 - 3 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        rw [Real.logb_div hn_pos.ne' (by positivity),
          Real.logb_mul (by norm_num) (by positivity),
          Real.logb_self_eq_one (by norm_num),
          Real.logb_pow]
        push_cast
        ring
      rw [hlog_expand] at hlog_ge
      have hdiv := div_le_div_of_nonneg_right hlog_ge hL_pos.le
      have hsimp : (Real.logb 2 (n : ℝ) - 1 - 3 * Real.logb 2 (Real.logb 2 (n : ℝ))) /
          Real.logb 2 (n : ℝ) =
          1 - 1 / Real.logb 2 (n : ℝ) -
            3 * (Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) := by
        field_simp [hL_pos.ne']
      rwa [hsimp] at hdiv
    · filter_upwards [hL.eventually (eventually_ge_atTop (2 : ℝ)),
        hlog3.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        eventually_ge_atTop 4] with n hLn hratio3 hn4
      have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hq_ge : 2 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) ^ 3 := by
        have h1 : Real.logb 2 (n : ℝ) ^ 3 < (1 / 2) * (n : ℝ) := by
          rwa [div_lt_iff₀ hn_pos] at hratio3
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hfloor_ge1 : 1 ≤ ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ :=
        Nat.le_floor (by linarith)
      have hm0_le : ((max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [max_eq_right hfloor_ge1]
        have hfl : (⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℝ) ≤ (n : ℝ) / Real.logb 2 (n : ℝ) ^ 3 :=
          Nat.floor_le (by positivity)
        have hL3 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        exact hfl.trans (div_le_self hn_pos.le hL3)
      have hlog_le : Real.logb 2 ((max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℕ) : ℝ) ≤
          Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hm0_le
      exact (div_le_one hL_pos).mpr hlog_le
  have hinv := hratio_lim.inv₀ one_ne_zero
  simpa [inv_div] using hinv

/-! ### Main theorems -/

theorem erdos_627.variants.lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 n ^ 2) ≤ maxChromaticCliqueRatio n := by
  intro ε hε
  have hL : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop := tendsto_logb_two_nat
  have hlog1 : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) ^ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_logb_pow_div_nat 1
  have hcoeff : Tendsto (fun n : ℕ => 1 / (2 + 1 / Real.logb 2 (n : ℝ)) ^ 2) atTop (𝓝 (1 / 4)) := by
    have hinv : Tendsto (fun n : ℕ => 1 / Real.logb 2 (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL
    have hden : Tendsto (fun n : ℕ => (2 + 1 / Real.logb 2 (n : ℝ)) ^ 2) atTop (𝓝 ((2 + 0) ^ 2)) :=
      (tendsto_const_nhds.add hinv).pow 2
    have hquot : Tendsto (fun n : ℕ => 1 / (2 + 1 / Real.logb 2 (n : ℝ)) ^ 2)
        atTop (𝓝 (1 / (2 + 0) ^ 2)) := tendsto_const_nhds.div hden (by norm_num)
    have hval : (1 : ℝ) / ((2 : ℝ) + 0) ^ 2 = 1 / 4 := by norm_num
    rwa [hval] at hquot
  filter_upwards [hL.eventually (eventually_ge_atTop (2 : ℝ)),
    hlog1.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hcoeff.eventually (eventually_gt_nhds (by linarith : 1 / 4 - ε < 1 / 4)),
    eventually_ge_atTop 8] with n hLn hlog_small hcoeff_gt hn8
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  let m : ℕ := ⌈2 * Real.logb 2 (n : ℝ)⌉₊
  have hm_ge2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by linarith
    exact_mod_cast (this.trans (Nat.le_ceil _))
  have hm_lt : (m : ℝ) < 2 * Real.logb 2 (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hkn : m + 1 ≤ n := by
    have hlog_lt : Real.logb 2 (n : ℝ) < (1 / 4) * (n : ℝ) := by
      simpa [pow_one] using (div_lt_iff₀ hn_pos).mp hlog_small
    have hreal : ((m + 1 : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      have hn8' : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      linarith
    exact_mod_cast hreal.le
  have hcount : 2 * n.choose (m + 1) < 2 ^ ((m + 1).choose 2) :=
    count_ineq_of_ceil_logb hn1 hm_ge2 (Nat.le_ceil _)
  obtain ⟨G, hcf, hif⟩ := exists_cliqueFree_indepSetFree hkn hcount
  have hclique_le : G.cliqueNum ≤ m := cliqueNum_le_of_cliqueFree G hcf
  have hindep_le : G.indepNum ≤ m := indepNum_le_of_indepSetFree G hif
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hclique_pos : (0 : ℝ) < (G.cliqueNum : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  have hchi_mul : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * (m : ℝ) := by
    have h1 : n ≤ G.chromaticNumber.toNat * G.indepNum := by
      simpa using card_le_chromaticNumber_mul_indepNum G
    have h2 : n ≤ G.chromaticNumber.toNat * m := h1.trans (Nat.mul_le_mul_left _ hindep_le)
    exact_mod_cast h2
  have hratio_G : (n : ℝ) / (m : ℝ) ^ 2 ≤ (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) := by
    have h1 : (n : ℝ) / (m : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := (div_le_iff₀ hm_pos).mpr hchi_mul
    have h2 : (G.cliqueNum : ℝ) ≤ (m : ℝ) := by exact_mod_cast hclique_le
    calc
      (n : ℝ) / (m : ℝ) ^ 2 = ((n : ℝ) / (m : ℝ)) / (m : ℝ) := by rw [div_div, sq]
      _ ≤ (G.chromaticNumber.toNat : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right h1 hm_pos.le
      _ ≤ (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hclique_pos h2
  have hm_sq_le : (m : ℝ) ^ 2 ≤ (2 * Real.logb 2 (n : ℝ) + 1) ^ 2 := by
    nlinarith [hm_lt, hm_pos]
  have hrew : (n : ℝ) / (2 * Real.logb 2 (n : ℝ) + 1) ^ 2 =
      (1 / (2 + 1 / Real.logb 2 (n : ℝ)) ^ 2) * ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) := by
    field_simp [hL_pos.ne']
  calc
    (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2)
        ≤ (1 / (2 + 1 / Real.logb 2 (n : ℝ)) ^ 2) * ((n : ℝ) / Real.logb 2 (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff_gt.le (by positivity)
    _ = (n : ℝ) / (2 * Real.logb 2 (n : ℝ) + 1) ^ 2 := hrew.symm
    _ ≤ (n : ℝ) / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) hm_sq_le
    _ ≤ (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) := hratio_G
    _ ≤ maxChromaticCliqueRatio n := le_ciSup (bddAbove_ratio_range n) G

theorem erdos_627.variants.upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      maxChromaticCliqueRatio n ≤ (4 + ε) * ((n : ℝ) / Real.logb 2 n ^ 2) := by
  intro ε hε
  let K : ℕ := ⌈8 / ε⌉₊ + 2
  have hK2 : 2 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    linarith
  have hC1_lt : 4 * (K : ℝ) / ((K : ℝ) - 1) < 4 + ε / 2 := by
    have hK_gt : 8 / ε < (K : ℝ) - 1 := by
      have hceil : 8 / ε ≤ (⌈8 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hK_eq : (K : ℝ) = (⌈8 / ε⌉₊ : ℝ) + 2 := by simp [K]
      linarith
    have hdiv : 4 / ((K : ℝ) - 1) < ε / 2 := by
      rw [div_lt_iff₀ hKm1_pos]
      have hmul : 8 < ε * ((K : ℝ) - 1) := by
        have := (div_lt_iff₀ hε).mp hK_gt
        linarith
      linarith
    have hsplit : 4 * (K : ℝ) / ((K : ℝ) - 1) = 4 + 4 / ((K : ℝ) - 1) := by
      field_simp [hKm1_pos.ne']
      ring
    linarith
  have hL : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop := tendsto_logb_two_nat
  have hlog3 : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) ^ 3 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_logb_pow_div_nat 3
  have hlogK : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) ^ (2 * K + 3) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_logb_pow_div_nat (2 * K + 3)
  have hratio : Tendsto (fun n : ℕ =>
      Real.logb 2 (n : ℝ) / Real.logb 2 ((max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℕ) : ℝ))
      atTop (𝓝 1) := tendsto_logb_div_logb_m0
  have hH4_lim : Tendsto (fun n : ℕ =>
      4 * (K : ℝ) / ((K : ℝ) - 1) *
        (Real.logb 2 (n : ℝ) /
          Real.logb 2 ((max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℕ) : ℝ)) ^ 2 +
        1 / Real.logb 2 (n : ℝ))
      atTop (𝓝 (4 * (K : ℝ) / ((K : ℝ) - 1))) := by
    have h1 : Tendsto (fun n : ℕ =>
        4 * (K : ℝ) / ((K : ℝ) - 1) *
          (Real.logb 2 (n : ℝ) /
            Real.logb 2 ((max 1 ⌊(n : ℝ) / Real.logb 2 (n : ℝ) ^ 3⌋₊ : ℕ) : ℝ)) ^ 2)
        atTop (𝓝 (4 * (K : ℝ) / ((K : ℝ) - 1) * 1 ^ 2)) :=
      (hratio.pow 2).const_mul _
    have h2 : Tendsto (fun n : ℕ => 1 / Real.logb 2 (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL
    simpa using h1.add h2
  filter_upwards [hL.eventually (eventually_ge_atTop (max 2 (Real.sqrt (K : ℝ)))),
    hlog3.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlogK.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (K + 1))),
    hratio.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)),
    hratio.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)),
    hH4_lim.eventually (eventually_lt_nhds (by linarith : 4 * (K : ℝ) / ((K : ℝ) - 1) < 4 + ε)),
    eventually_ge_atTop 4] with n hLn hlog3_s hlogK_s hrat_lt hrat_gt hH4 hn4
  let L : ℝ := Real.logb 2 (n : ℝ)
  let m₀ : ℕ := max 1 ⌊(n : ℝ) / L ^ 3⌋₊
  let L₀ : ℝ := Real.logb 2 (m₀ : ℝ)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hLn
  have hL_pos : 0 < L := by linarith
  have hK_le_L2 : (K : ℝ) ≤ L ^ 2 := by
    have hsq : Real.sqrt (K : ℝ) ≤ L := le_trans (le_max_right _ _) hLn
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq
    rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
  have hq_ge2 : 2 ≤ (n : ℝ) / L ^ 3 := by
    have h1 : L ^ 3 < (1 / 2) * (n : ℝ) := by
      simpa [L] using (div_lt_iff₀ hn_pos).mp hlog3_s
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hm0_eq : m₀ = ⌊(n : ℝ) / L ^ 3⌋₊ := max_eq_right (Nat.le_floor (by linarith))
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  have hm0_le : (m₀ : ℝ) ≤ (n : ℝ) / L ^ 3 := by
    rw [hm0_eq]
    exact Nat.floor_le (by positivity)
  have hm0_ge_half : (n : ℝ) / (2 * L ^ 3) ≤ (m₀ : ℝ) := by
    rw [hm0_eq]
    have hsub := Nat.sub_one_lt_floor ((n : ℝ) / L ^ 3)
    have hhalf : (n : ℝ) / (2 * L ^ 3) = ((n : ℝ) / L ^ 3) / 2 := by ring
    linarith
  have hL0_pos : 0 < L₀ := by
    have hrat_pos : 0 < L / L₀ := hrat_gt
    by_contra hle
    push Not at hle
    have : L / L₀ ≤ 0 := div_nonpos_of_nonneg_of_nonpos hL_pos.le hle
    linarith
  have h2L2K_le_m0 : (2 * L ^ 2) ^ K ≤ (m₀ : ℝ) := by
    have h1 : L ^ (2 * K + 3) < (1 / (2 : ℝ) ^ (K + 1)) * (n : ℝ) := by
      simpa [L] using (div_lt_iff₀ hn_pos).mp hlogK_s
    have h2 : (2 : ℝ) ^ (K + 1) * L ^ (2 * K + 3) < (n : ℝ) := by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
      have := mul_lt_mul_of_pos_left h1 hpos2
      field_simp [hpos2.ne'] at this
      linarith
    have h3 : (2 * L ^ 2) ^ K ≤ (n : ℝ) / (2 * L ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have heq : (2 * L ^ 2) ^ K * (2 * L ^ 3) = (2 : ℝ) ^ (K + 1) * L ^ (2 * K + 3) := by
        rw [mul_pow, ← pow_mul, pow_succ, pow_add]
        ring
      linarith
    exact h3.trans hm0_ge_half
  have hK_div_ge1 : (1 : ℝ) ≤ (K : ℝ) / ((K : ℝ) - 1) := by
    rw [le_div_iff₀ hKm1_pos]
    linarith
  apply ciSup_le
  intro G
  classical
  set ω : ℕ := G.cliqueNum
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω_pos_nat : 1 ≤ ω := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  have hω_pos : (0 : ℝ) < (ω : ℝ) := by positivity
  have hω_ge1 : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω_pos_nat
  have hcf : G.CliqueFree (ω + 1) := by
    intro S hS
    have hle : S.card ≤ ω := hS.isClique.card_le_cliqueNum
    have heq := hS.card_eq
    omega
  by_cases hcase1 : L ^ 2 / 4 ≤ (ω : ℝ)
  · have hchi_le : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) := by
      have h1 : G.chromaticNumber.toNat ≤ n := by
        simpa using ENat.toNat_le_of_le_natCast G.chromaticNumber_le_card
      exact_mod_cast h1
    calc
      (G.chromaticNumber.toNat : ℝ) / (ω : ℝ)
          ≤ (n : ℝ) / (L ^ 2 / 4) := by
            calc
              (G.chromaticNumber.toNat : ℝ) / (ω : ℝ)
                  ≤ (n : ℝ) / (ω : ℝ) := div_le_div_of_nonneg_right hchi_le hω_pos.le
              _ ≤ (n : ℝ) / (L ^ 2 / 4) :=
                  div_le_div_of_nonneg_left hn_pos.le (by positivity) hcase1
      _ = 4 * ((n : ℝ) / L ^ 2) := by ring
      _ ≤ (4 + ε) * ((n : ℝ) / L ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · push Not at hcase1
    by_cases hcase2 : L₀ ^ 2 / (4 * (K : ℝ)) ≤ (ω : ℝ)
    · -- Case 2: `L₀^2 / (4 K) ≤ ω < L^2 / 4`; peel independent sets of size `K`
      have hchoose_le_m0 : (ω + (K - 1)).choose ω ≤ m₀ := by
        have h1 : (ω + (K - 1)).choose ω = (ω + (K - 1)).choose (K - 1) := by
          rw [Nat.choose_symm_add]
        have h2 : (ω + (K - 1)).choose (K - 1) ≤ (ω + (K - 1)) ^ (K - 1) :=
          Nat.choose_le_pow _ _
        have h3 : (ω + (K - 1)) ^ (K - 1) ≤ (ω + K) ^ K := by
          calc
            (ω + (K - 1)) ^ (K - 1) ≤ (ω + K) ^ (K - 1) :=
              Nat.pow_le_pow_left (by omega) _
            _ ≤ (ω + K) ^ K :=
              Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : (((ω + K) ^ K : ℕ) : ℝ) ≤ (m₀ : ℝ) := by
          push_cast
          have hsum : (ω : ℝ) + (K : ℝ) ≤ 2 * L ^ 2 := by linarith
          exact (pow_le_pow_left₀ (by positivity) hsum K).trans h2L2K_le_m0
        have h5 : (ω + K) ^ K ≤ m₀ := by exact_mod_cast h4
        omega
      have hpeel : ∀ U : Finset (Fin n), m₀ ≤ U.card → ∃ I ⊆ U, G.IsNIndepSet K I := by
        intro U hU
        rcases erdos_szekeres G ω (K - 1) U (hchoose_le_m0.trans hU) with ⟨S, _, hS⟩ | ⟨I, hIU, hI⟩
        · exact False.elim (hcf S hS)
        · refine ⟨I, hIU, ?_⟩
          rwa [show K - 1 + 1 = K by omega] at hI
      have hchi_le : G.chromaticNumber.toNat ≤ n / K + m₀ := by
        simpa using chromaticNumber_toNat_le_of_indep_peeling G m₀ K (by omega) hpeel
      have hchi_real : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) / (K : ℝ) + (m₀ : ℝ) := by
        have h1 : (G.chromaticNumber.toNat : ℝ) ≤ ((n / K : ℕ) : ℝ) + (m₀ : ℝ) := by
          exact_mod_cast hchi_le
        have h2 : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) := Nat.cast_div_le
        linarith
      have hωK : L₀ ^ 2 / 4 ≤ (ω : ℝ) * (K : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ))).mp hcase2
        linarith
      have hterm1 : (n : ℝ) / ((ω : ℝ) * (K : ℝ)) ≤ 4 * (L / L₀) ^ 2 * ((n : ℝ) / L ^ 2) := by
        have h1 : (n : ℝ) / ((ω : ℝ) * (K : ℝ)) ≤ (n : ℝ) / (L₀ ^ 2 / 4) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) hωK
        have h2 : (n : ℝ) / (L₀ ^ 2 / 4) = 4 * (L / L₀) ^ 2 * ((n : ℝ) / L ^ 2) := by
          field_simp [hL_pos.ne', hL0_pos.ne']
        linarith
      have hterm2 : (m₀ : ℝ) / (ω : ℝ) ≤ (1 / L) * ((n : ℝ) / L ^ 2) := by
        calc
          (m₀ : ℝ) / (ω : ℝ) ≤ (m₀ : ℝ) / 1 :=
            div_le_div_of_nonneg_left hm0_pos.le zero_lt_one hω_ge1
          _ = (m₀ : ℝ) := div_one _
          _ ≤ (n : ℝ) / L ^ 3 := hm0_le
          _ = (1 / L) * ((n : ℝ) / L ^ 2) := by field_simp [hL_pos.ne']
      have h4le : 4 * (L / L₀) ^ 2 ≤ 4 * (K : ℝ) / ((K : ℝ) - 1) * (L / L₀) ^ 2 := by
        have h1 : (4 : ℝ) ≤ 4 * (K : ℝ) / ((K : ℝ) - 1) := by
          have := mul_le_mul_of_nonneg_left hK_div_ge1 (by norm_num : (0 : ℝ) ≤ 4)
          linarith [show 4 * ((K : ℝ) / ((K : ℝ) - 1)) = 4 * (K : ℝ) / ((K : ℝ) - 1) by ring]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      calc
        (G.chromaticNumber.toNat : ℝ) / (ω : ℝ)
            ≤ ((n : ℝ) / (K : ℝ) + (m₀ : ℝ)) / (ω : ℝ) :=
              div_le_div_of_nonneg_right hchi_real hω_pos.le
        _ = (n : ℝ) / ((ω : ℝ) * (K : ℝ)) + (m₀ : ℝ) / (ω : ℝ) := by
              rw [add_div, div_div, mul_comm (K : ℝ) (ω : ℝ)]
        _ ≤ 4 * (L / L₀) ^ 2 * ((n : ℝ) / L ^ 2) + (1 / L) * ((n : ℝ) / L ^ 2) :=
              add_le_add hterm1 hterm2
        _ = (4 * (L / L₀) ^ 2 + 1 / L) * ((n : ℝ) / L ^ 2) := by ring
        _ ≤ (4 * (K : ℝ) / ((K : ℝ) - 1) * (L / L₀) ^ 2 + 1 / L) * ((n : ℝ) / L ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (4 + ε) * ((n : ℝ) / L ^ 2) :=
              mul_le_mul_of_nonneg_right hH4.le (by positivity)
    · -- Case 3: `ω < L₀^2 / (4 K)`; peel independent sets of size `t = ⌊L₀^2 / (4 ω)⌋₊ ≥ K`
      push Not at hcase2
      let x : ℝ := L₀ ^ 2 / (4 * (ω : ℝ))
      have hx_gt_K : (K : ℝ) < x := by
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ))).mp hcase2
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (ω : ℝ))]
        linarith
      have hx_pos : 0 < x := lt_trans hK_pos hx_gt_K
      let t : ℕ := ⌊x⌋₊
      have ht_ge_K : K ≤ t := Nat.le_floor hx_gt_K.le
      have ht_ge1 : 1 ≤ t := by omega
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have ht_le_x : (t : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hchoose_le_m0 : (ω + (t - 1)).choose ω ≤ m₀ := by
        have hbinom := choose_le_two_rpow_two_sqrt ω (t - 1)
        have htm1_le : ((t - 1 : ℕ) : ℝ) ≤ x := by
          have : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
          exact this.trans ht_le_x
        have hprod : (ω : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ (L₀ / 2) ^ 2 := by
          calc
            (ω : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ (ω : ℝ) * x :=
              mul_le_mul_of_nonneg_left htm1_le hω_pos.le
            _ = (L₀ / 2) ^ 2 := by
              simp only [x]
              field_simp [hω_pos.ne']
              ring
        have hsqrt : 2 * Real.sqrt ((ω : ℝ) * ((t - 1 : ℕ) : ℝ)) ≤ L₀ := by
          have h1 : Real.sqrt ((ω : ℝ) * ((t - 1 : ℕ) : ℝ)) ≤ Real.sqrt ((L₀ / 2) ^ 2) :=
            Real.sqrt_le_sqrt hprod
          rw [Real.sqrt_sq (by linarith)] at h1
          linarith
        have hrpow : (2 : ℝ) ^ (2 * Real.sqrt ((ω : ℝ) * ((t - 1 : ℕ) : ℝ))) ≤ (m₀ : ℝ) := by
          calc
            (2 : ℝ) ^ (2 * Real.sqrt ((ω : ℝ) * ((t - 1 : ℕ) : ℝ)))
                ≤ (2 : ℝ) ^ L₀ :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt
            _ = (m₀ : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hm0_pos
        exact_mod_cast hbinom.trans hrpow
      have hpeel : ∀ U : Finset (Fin n), m₀ ≤ U.card → ∃ I ⊆ U, G.IsNIndepSet t I := by
        intro U hU
        rcases erdos_szekeres G ω (t - 1) U (hchoose_le_m0.trans hU) with ⟨S, _, hS⟩ | ⟨I, hIU, hI⟩
        · exact False.elim (hcf S hS)
        · refine ⟨I, hIU, ?_⟩
          rwa [show t - 1 + 1 = t by omega] at hI
      have hchi_le : G.chromaticNumber.toNat ≤ n / t + m₀ := by
        simpa using chromaticNumber_toNat_le_of_indep_peeling G m₀ t ht_ge1 hpeel
      have hchi_real : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) / (t : ℝ) + (m₀ : ℝ) := by
        have h1 : (G.chromaticNumber.toNat : ℝ) ≤ ((n / t : ℕ) : ℝ) + (m₀ : ℝ) := by
          exact_mod_cast hchi_le
        have h2 : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) := Nat.cast_div_le
        linarith
      have hωt_lb : ((K : ℝ) - 1) / (K : ℝ) * (L₀ ^ 2 / 4) ≤ (ω : ℝ) * (t : ℝ) := by
        have ht_gt : x - 1 < (t : ℝ) := Nat.sub_one_lt_floor x
        have hx_sub : ((K : ℝ) - 1) / (K : ℝ) * x ≤ x - 1 := by
          have h1 : x * (K : ℝ) - x ≤ x * (K : ℝ) - (K : ℝ) := by linarith
          have h2 : (((K : ℝ) - 1) * x) / (K : ℝ) ≤ x - 1 := by
            rw [div_le_iff₀ hK_pos]
            linarith
          simpa [div_mul_eq_mul_div] using h2
        have ht_lb : ((K : ℝ) - 1) / (K : ℝ) * x ≤ (t : ℝ) := hx_sub.trans ht_gt.le
        have hmul := mul_le_mul_of_nonneg_left ht_lb hω_pos.le
        have hsimp : (ω : ℝ) * (((K : ℝ) - 1) / (K : ℝ) * x) =
            ((K : ℝ) - 1) / (K : ℝ) * (L₀ ^ 2 / 4) := by
          simp only [x]
          field_simp [hω_pos.ne', hK_pos.ne']
        linarith
      have hterm1 : (n : ℝ) / ((ω : ℝ) * (t : ℝ)) ≤
          4 * (K : ℝ) / ((K : ℝ) - 1) * (L / L₀) ^ 2 * ((n : ℝ) / L ^ 2) := by
        have h1 : (n : ℝ) / ((ω : ℝ) * (t : ℝ)) ≤
            (n : ℝ) / (((K : ℝ) - 1) / (K : ℝ) * (L₀ ^ 2 / 4)) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) hωt_lb
        have h2 : (n : ℝ) / (((K : ℝ) - 1) / (K : ℝ) * (L₀ ^ 2 / 4)) =
            4 * (K : ℝ) / ((K : ℝ) - 1) * (L / L₀) ^ 2 * ((n : ℝ) / L ^ 2) := by
          field_simp [hL_pos.ne', hL0_pos.ne', hK_pos.ne', hKm1_pos.ne']
        linarith
      have hterm2 : (m₀ : ℝ) / (ω : ℝ) ≤ (1 / L) * ((n : ℝ) / L ^ 2) := by
        calc
          (m₀ : ℝ) / (ω : ℝ) ≤ (m₀ : ℝ) / 1 :=
            div_le_div_of_nonneg_left hm0_pos.le zero_lt_one hω_ge1
          _ = (m₀ : ℝ) := div_one _
          _ ≤ (n : ℝ) / L ^ 3 := hm0_le
          _ = (1 / L) * ((n : ℝ) / L ^ 2) := by field_simp [hL_pos.ne']
      calc
        (G.chromaticNumber.toNat : ℝ) / (ω : ℝ)
            ≤ ((n : ℝ) / (t : ℝ) + (m₀ : ℝ)) / (ω : ℝ) :=
              div_le_div_of_nonneg_right hchi_real hω_pos.le
        _ = (n : ℝ) / ((ω : ℝ) * (t : ℝ)) + (m₀ : ℝ) / (ω : ℝ) := by
              rw [add_div, div_div, mul_comm (t : ℝ) (ω : ℝ)]
        _ ≤ 4 * (K : ℝ) / ((K : ℝ) - 1) * (L / L₀) ^ 2 * ((n : ℝ) / L ^ 2) +
              (1 / L) * ((n : ℝ) / L ^ 2) :=
              add_le_add hterm1 hterm2
        _ = (4 * (K : ℝ) / ((K : ℝ) - 1) * (L / L₀) ^ 2 + 1 / L) * ((n : ℝ) / L ^ 2) := by ring
        _ ≤ (4 + ε) * ((n : ℝ) / L ^ 2) :=
              mul_le_mul_of_nonneg_right hH4.le (by positivity)

theorem erdos_627.variants.theta :
    (fun n : ℕ ↦ maxChromaticCliqueRatio n) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 n ^ 2) := by
  have hup := erdos_627.variants.upper 1 one_pos
  have hlo := erdos_627.variants.lower (1 / 8) (by norm_num)
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 5 ?_
    filter_upwards [hup, eventually_ge_atTop 2] with n hn hn2
    have hgn : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by positivity
    have hfn : 0 ≤ maxChromaticCliqueRatio n := ratio_nonneg n
    rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn]
    linarith
  · refine Asymptotics.IsBigO.of_bound 8 ?_
    filter_upwards [hlo, eventually_ge_atTop 2] with n hn hn2
    have hgn : 0 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by positivity
    have hfn : 0 ≤ maxChromaticCliqueRatio n := ratio_nonneg n
    rw [Real.norm_of_nonneg hgn, Real.norm_of_nonneg hfn]
    linarith

theorem erdos_627.variants.limit_bounds :
    ∀ L : ℝ, Tendsto (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
      atTop (𝓝 L) → 1 / 4 ≤ L ∧ L ≤ 4 := by
  intro L hL
  have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) / Real.logb 2 (n : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hn_gt1
    positivity
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hge : 1 / 4 - ε ≤ L := by
      refine ge_of_tendsto hL ?_
      filter_upwards [erdos_627.variants.lower ε hε, hpos] with n hlo hgp
      exact (le_div_iff₀ hgp).mpr hlo
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto hL ?_
    filter_upwards [erdos_627.variants.upper ε hε, hpos] with n hup hgp
    exact (div_le_iff₀ hgp).mpr hup

end Erdos627
