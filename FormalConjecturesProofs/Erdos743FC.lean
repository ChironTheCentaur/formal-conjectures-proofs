module

public import Mathlib

@[expose] public section

open Filter SimpleGraph

namespace Erdos743

def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet

/-! ### Greedy embedding of a tree into a graph of large inner minimum degree -/

/-- Greedy embedding: a tree on at most `k` vertices embeds into `G` inside any nonempty set `U`
in which every vertex has at least `k - 1` neighbours. -/
theorem embed_tree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n))
    (k : ℕ) (hU : U.Nonempty) (hdeg : ∀ u ∈ U, k - 1 ≤ (G.neighborFinset u ∩ U).card) :
    ∀ (c : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → Fintype.card V = c →
      c ≤ k → ∃ f : V → Fin n, Function.Injective f ∧ (∀ a, f a ∈ U) ∧
        ∀ a b, T.Adj a b → G.Adj (f a) (f b) := by
  intro c
  induction c with
  | zero =>
    intro V _ T hT hc _
    exfalso
    have := hT.connected.nonempty
    have := Fintype.card_pos (α := V)
    omega
  | succ c ih =>
    intro V _ T hT hc hck
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · obtain ⟨u0, hu0⟩ := hU
      have hsub : ∀ a b : V, a = b := fun a b => Fintype.card_le_one_iff.mp (by omega) a b
      refine ⟨fun _ => u0, fun a b _ => hsub a b, fun _ => hu0, ?_⟩
      intro a b hab
      exact absurd (hsub a b) hab.ne
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      classical
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, hvw, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      have hT' : (T.induce ({v}ᶜ : Set V)).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
      have hcard : Fintype.card (({v}ᶜ : Set V)) = c := by
        rw [Fintype.card_compl_set]
        simp
        omega
      obtain ⟨f', hf'inj, hf'U, hf'adj⟩ :=
        ih ({v}ᶜ : Set V) (T.induce ({v}ᶜ : Set V)) hT' hcard (by omega)
      have hwv : w ≠ v := hvw.ne.symm
      let w' : ({v}ᶜ : Set V) := ⟨w, hwv⟩
      have hex : ∃ z ∈ G.neighborFinset (f' w') ∩ U, z ∉ Finset.univ.image f' := by
        by_contra hcon
        push Not at hcon
        have hsub : G.neighborFinset (f' w') ∩ U ⊆ (Finset.univ.image f').erase (f' w') := by
          intro z hz
          rw [Finset.mem_erase]
          refine ⟨?_, hcon z hz⟩
          rintro rfl
          simp at hz
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (by simp), Finset.card_image_of_injective _ hf'inj,
          Finset.card_univ, hcard] at h1
        have h2 := hdeg (f' w') (hf'U w')
        omega
      obtain ⟨z, hz, hznot⟩ := hex
      rw [Finset.mem_inter, mem_neighborFinset] at hz
      have hzne : ∀ y, f' y ≠ z := by
        intro y hy
        exact hznot (hy ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      refine ⟨fun x => if h : x = v then z else f' ⟨x, h⟩, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a = v <;> by_cases hb : b = v
        · rw [ha, hb]
        · simp only [ha, hb, dite_true, dite_false] at hab
          exact absurd hab.symm (hzne _)
        · simp only [ha, hb, dite_true, dite_false] at hab
          exact absurd hab (hzne _)
        · simp only [ha, hb, dite_false] at hab
          exact congrArg Subtype.val (hf'inj hab)
      · intro a
        by_cases ha : a = v
        · simp only [ha, dite_true]; exact hz.2
        · simp only [ha, dite_false]; exact hf'U _
      · intro a b hab
        by_cases ha : a = v
        · subst ha
          have hb : b = w := hw b hab
          subst hb
          simp only [dite_true, hwv, dite_false]
          exact hz.1.symm
        · by_cases hb : b = v
          · subst hb
            have ha' : a = w := hw a hab.symm
            subst ha'
            simp only [dite_true, hwv, dite_false]
            exact hz.1
          · simp only [ha, hb, dite_false]
            exact hf'adj _ _ (by simpa [comap_adj] using hab)

/-! ### Dense graphs contain a subgraph of large minimum degree -/

/-- Sum over `U` of the number of neighbours inside `U` (twice the edges of `G[U]`). -/
def innerDegSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) : ℕ :=
  ∑ x ∈ U, (G.neighborFinset x ∩ U).card

theorem card_inter_insert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (u x : Fin n) (hu : u ∉ U) :
    (G.neighborFinset x ∩ insert u U).card =
      (G.neighborFinset x ∩ U).card + if G.Adj x u then 1 else 0 := by
  by_cases h : G.Adj x u
  · rw [Finset.inter_insert_of_mem (by simpa using h), Finset.card_insert_of_notMem (by simp [hu])]
    simp [h]
  · rw [Finset.inter_insert_of_notMem (by simpa using h)]
    simp [h]

theorem innerDegSum_insert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (u : Fin n) (hu : u ∉ U) :
    innerDegSum G (insert u U) = innerDegSum G U + 2 * (G.neighborFinset u ∩ U).card := by
  unfold innerDegSum
  rw [Finset.sum_insert hu]
  have h1 : (G.neighborFinset u ∩ insert u U).card = (G.neighborFinset u ∩ U).card := by
    rw [card_inter_insert G U u u hu]; simp
  rw [h1, Finset.sum_congr rfl (fun x _ => card_inter_insert G U u x hu), Finset.sum_add_distrib]
  have h2 : (∑ x ∈ U, if G.Adj x u then 1 else 0) = (G.neighborFinset u ∩ U).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp [adj_comm, and_comm]
  rw [h2]
  ring

theorem innerDegSum_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : innerDegSum G U ≤ U.card * (U.card - 1) := by
  unfold innerDegSum
  have : ∀ x ∈ U, (G.neighborFinset x ∩ U).card ≤ U.card - 1 := by
    intro x hx
    rw [← Finset.card_erase_of_mem hx]
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_inter, mem_neighborFinset] at hy
    exact Finset.mem_erase.mpr ⟨hy.1.ne.symm, hy.2⟩
  calc _ ≤ ∑ _x ∈ U, (U.card - 1) := Finset.sum_le_sum this
    _ = _ := by simp

theorem dense_core {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k) :
    ∀ U : Finset (Fin n), (k : ℤ) - 1 ≤ U.card →
      ((k : ℤ) - 2) * (2 * U.card - k + 1) < (innerDegSum G U : ℤ) →
      ∃ W : Finset (Fin n), W.Nonempty ∧ ∀ u ∈ W, k - 1 ≤ (G.neighborFinset u ∩ W).card := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hs hD
    by_cases hall : ∀ u ∈ U, k - 1 ≤ (G.neighborFinset u ∩ U).card
    · refine ⟨U, ?_, hall⟩
      rw [← Finset.card_pos]
      have : (1 : ℤ) ≤ U.card := by
        have : (2 : ℤ) ≤ k := by exact_mod_cast hk
        linarith
      exact_mod_cast this
    · push Not at hall
      obtain ⟨u, hu, hdu⟩ := hall
      have hs1 : 1 ≤ U.card := by
        have : (2 : ℤ) ≤ k := by exact_mod_cast hk
        have : (1 : ℤ) ≤ U.card := by linarith
        exact_mod_cast this
      have hDle : (innerDegSum G U : ℤ) ≤ (U.card : ℤ) * ((U.card : ℤ) - 1) := by
        have := innerDegSum_le G U
        have h' : ((U.card * (U.card - 1) : ℕ) : ℤ) = (U.card : ℤ) * ((U.card : ℤ) - 1) := by
          push_cast [Nat.cast_sub hs1]; ring
        rw [← h']
        exact_mod_cast this
      have hsk : (k : ℤ) ≤ U.card := by
        by_contra hlt
        push Not at hlt
        have heq : (U.card : ℤ) = k - 1 := by linarith
        rw [heq] at hD hDle
        nlinarith
      have hcardE : ((U.erase u).card : ℤ) = U.card - 1 := by
        rw [Finset.card_erase_of_mem hu]; push_cast [Nat.cast_sub hs1]; ring
      have hkey := innerDegSum_insert G (U.erase u) u (Finset.notMem_erase u U)
      rw [Finset.insert_erase hu] at hkey
      have hdeg' : (G.neighborFinset u ∩ U.erase u).card ≤ k - 2 := by
        have : G.neighborFinset u ∩ U.erase u ⊆ G.neighborFinset u ∩ U :=
          Finset.inter_subset_inter_left (Finset.erase_subset u U)
        have := Finset.card_le_card this
        omega
      have hdeg'' : ((G.neighborFinset u ∩ U.erase u).card : ℤ) ≤ (k : ℤ) - 2 := by
        have : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by push_cast [Nat.cast_sub hk]; ring
        rw [← this]; exact_mod_cast hdeg'
      have hkeyZ : (innerDegSum G U : ℤ) =
          innerDegSum G (U.erase u) + 2 * ((G.neighborFinset u ∩ U.erase u).card : ℤ) := by
        exact_mod_cast hkey
      apply ih (U.erase u) (Finset.erase_ssubset hu)
      · rw [hcardE]; linarith
      · rw [hcardE]
        have hk2 : (0 : ℤ) ≤ (k : ℤ) - 2 := by
          have : (2 : ℤ) ≤ k := by exact_mod_cast hk
          linarith
        nlinarith

theorem innerDegSum_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    innerDegSum G Finset.univ = 2 * G.edgeFinset.card := by
  unfold innerDegSum
  rw [← sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.inter_univ, card_neighborFinset_eq_degree]

/-! ### Arithmetic -/

theorem sum_Ioc_pred (j : ℕ) : ∀ m, j ≤ m →
    2 * (∑ l ∈ Finset.Ioc j m, (l - 1)) + j * (j - 1) = m * (m - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    rw [Finset.sum_Ioc_succ_top hjm, mul_add, add_right_comm, ih]
    cases m with
    | zero => simp
    | succ m => simp; ring

theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  apply Nat.mul_div_cancel'
  exact (Nat.even_mul_pred_self n).two_dvd

/-! ### Unused-edge graph -/

/-- Edges of `K_n` not used by any of the graphs `H l`, `l ∈ s`. -/
def unused {n : ℕ} (H : ℕ → SimpleGraph (Fin n)) (s : Finset ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∀ l ∈ s, ¬ (H l).Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun l hl h' => h.2 l hl h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Packing of the trees `T j, …, T m` (top-down). -/
def PackFrom (n m j : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ g : (k : ℕ) → Fin k → Fin n, (∀ k ∈ Finset.Icc j m, Function.Injective (g k)) ∧
    ∀ k ∈ Finset.Icc j m, ∀ l ∈ Finset.Icc j m, k < l → ∀ x y,
      ((T k).map (g k)).Adj x y → ¬ ((T l).map (g l)).Adj x y

theorem card_edge_map_le {n k : ℕ} (T : SimpleGraph (Fin k)) (hT : T.IsTree)
    (g : Fin k → Fin n) [Fintype (T.map g).edgeSet] :
    (T.map g).edgeFinset.card + 1 ≤ k := by
  classical
  have h1 := hT.card_edgeFinset
  rw [Fintype.card_fin] at h1
  have hsub : (T.map g).edgeFinset ⊆ T.edgeFinset.image (Sym2.map g) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet, map_adj'] at he
      obtain ⟨_, a, b, hab, rfl, rfl⟩ := he
      exact Finset.mem_image.mpr ⟨s(a, b), by simpa using hab, rfl⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

theorem pack_step (n m : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Finset.Icc 2 m, (T k).IsTree) (hmn : 2 * m ^ 2 ≤ n ^ 2) (hm : m ≤ n)
    (k : ℕ) (hk2 : 2 ≤ k) (hkm : k ≤ m) (h : PackFrom n m (k + 1) T) : PackFrom n m k T := by
  classical
  obtain ⟨g, ginj, gdis⟩ := h
  let H : ℕ → SimpleGraph (Fin n) := fun l => (T l).map (g l)
  let s := Finset.Icc (k + 1) m
  let G := unused H s
  -- edge count of `G`
  have hedge : (⊤ : SimpleGraph (Fin n)).edgeFinset.card ≤
      G.edgeFinset.card + ∑ l ∈ s, (H l).edgeFinset.card := by
    have hsub : (⊤ : SimpleGraph (Fin n)).edgeFinset ⊆
        G.edgeFinset ∪ s.biUnion (fun l => (H l).edgeFinset) := by
      intro e he
      induction e using Sym2.ind with
      | h x y =>
        rw [mem_edgeFinset, mem_edgeSet, top_adj] at he
        rw [Finset.mem_union, Finset.mem_biUnion]
        by_cases hc : ∃ l ∈ s, (H l).Adj x y
        · obtain ⟨l, hl, hxy⟩ := hc
          exact Or.inr ⟨l, hl, by rw [mem_edgeFinset, mem_edgeSet]; exact hxy⟩
        · push Not at hc
          exact Or.inl (by rw [mem_edgeFinset, mem_edgeSet]; exact ⟨he, hc⟩)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _
  have hHl : ∀ l ∈ s, (H l).edgeFinset.card ≤ l - 1 := by
    intro l hl
    have hl' := Finset.mem_Icc.mp hl
    have : (H l).edgeFinset.card + 1 ≤ l :=
      card_edge_map_le (T l) (hT l (Finset.mem_Icc.mpr ⟨by omega, hl'.2⟩)) (g l)
    omega
  have hsum : ∑ l ∈ s, (H l).edgeFinset.card ≤ ∑ l ∈ s, (l - 1) := Finset.sum_le_sum hHl
  have hS := sum_Ioc_pred k m hkm
  have hIoc : Finset.Ioc k m = s := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc, s]; omega
  rw [hIoc] at hS
  have htop := card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [Fintype.card_fin] at htop
  have hc2 := two_mul_choose_two n
  have hD := innerDegSum_univ G
  -- the inequality needed for the dense core
  have hineq : ((k : ℤ) - 2) * (2 * (Finset.univ : Finset (Fin n)).card - k + 1) <
      (innerDegSum G Finset.univ : ℤ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have e1 : (innerDegSum G Finset.univ : ℤ) = 2 * (G.edgeFinset.card : ℤ) := by
      exact_mod_cast hD
    have hN : n * (n - 1) + k * (k - 1) ≤ 2 * G.edgeFinset.card + m * (m - 1) := by
      rw [htop] at hedge
      omega
    have hNZ : (n : ℤ) * ((n : ℤ) - 1) + (k : ℤ) * ((k : ℤ) - 1) ≤
        2 * (G.edgeFinset.card : ℤ) + (m : ℤ) * ((m : ℤ) - 1) := by
      have := (Nat.cast_le (α := ℤ)).mpr hN
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_sub (by omega : 1 ≤ m)] at this
      exact this
    have hmnZ : 2 * (m : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by exact_mod_cast hmn
    have hkmZ : (k : ℤ) ≤ m := by exact_mod_cast hkm
    have hmZ : (m : ℤ) ≤ n := by exact_mod_cast hm
    rw [e1]
    linarith [sq_nonneg ((n : ℤ) - 2 * k)]
  have hkn : (k : ℤ) - 1 ≤ ((Finset.univ : Finset (Fin n)).card : ℤ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have : (k : ℤ) ≤ n := by exact_mod_cast hkm.trans hm
    linarith
  obtain ⟨W, hW, hWdeg⟩ := dense_core G k hk2 Finset.univ hkn hineq
  obtain ⟨φ, φinj, -, φadj⟩ := embed_tree G W k hW hWdeg k (Fin k) (T k)
    (hT k (Finset.mem_Icc.mpr ⟨hk2, hkm⟩)) (Fintype.card_fin k) le_rfl
  refine ⟨Function.update g k φ, ?_, ?_⟩
  · intro l hl
    by_cases hlk : l = k
    · rw [hlk, Function.update_self]
      exact φinj
    · rw [Function.update_of_ne hlk]
      have hl' := Finset.mem_Icc.mp hl
      exact ginj l (Finset.mem_Icc.mpr ⟨by omega, hl'.2⟩)
  · intro a ha b hb hab x y hx hy
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    have hbk : b ≠ k := by omega
    rw [Function.update_of_ne hbk] at hy
    by_cases hak : a = k
    · rw [hak, Function.update_self, map_adj'] at hx
      obtain ⟨-, p, q, hpq, rfl, rfl⟩ := hx
      exact (φadj p q hpq).2 b (Finset.mem_Icc.mpr ⟨by omega, hb'.2⟩) hy
    · rw [Function.update_of_ne hak] at hx
      exact gdis a (Finset.mem_Icc.mpr ⟨by omega, ha'.2⟩) b
        (Finset.mem_Icc.mpr ⟨by omega, hb'.2⟩) hab x y hx hy

theorem erdos_743.variants.bollobas (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 ⌊(n : ℝ) / Real.sqrt 2⌋₊, (T k).IsTree) :
    IsPacking n (Set.Icc 2 ⌊(n : ℝ) / Real.sqrt 2⌋₊) T := by
  classical
  set m := ⌊(n : ℝ) / Real.sqrt 2⌋₊ with hm_def
  have hmn2 : 2 * m ^ 2 ≤ n ^ 2 := by
    have hs : 0 < Real.sqrt 2 := by positivity
    have h1 : (m : ℝ) ≤ n / Real.sqrt 2 := Nat.floor_le (by positivity)
    have h2 : (m : ℝ) * Real.sqrt 2 ≤ n := by rwa [le_div_iff₀ hs] at h1
    have h3 : ((m : ℝ) * Real.sqrt 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have : 0 ≤ (m : ℝ) * Real.sqrt 2 := by positivity
      gcongr
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h3
    have h4 : ((2 * m ^ 2 : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have hmn : m ≤ n := by
    by_contra h
    push Not at h
    have := Nat.pow_lt_pow_left h (two_ne_zero)
    omega
  have hT' : ∀ k ∈ Finset.Icc 2 m, (T k).IsTree :=
    fun k hk => hT k (Set.mem_Icc.mpr (Finset.mem_Icc.mp hk))
  by_cases hm2 : m < 2
  · have hempty : ∀ k : (Set.Icc 2 m : Set ℕ), False := fun k => by
      have := k.2
      rw [Set.mem_Icc] at this
      omega
    exact ⟨fun k => (hempty k).elim, fun k => (hempty k).elim, fun k => (hempty k).elim⟩
  · push Not at hm2
    have h0 : PackFrom n m (m + 1) T :=
      ⟨fun _ _ => ⟨0, by omega⟩, fun k hk => by rw [Finset.mem_Icc] at hk; omega,
        fun k hk => by rw [Finset.mem_Icc] at hk; omega⟩
    have hall : ∀ i, i ≤ m - 1 → PackFrom n m (m + 1 - i) T := by
      intro i
      induction i with
      | zero => intro _; simpa using h0
      | succ i ih =>
        intro hi
        have h := ih (by omega)
        rw [show m + 1 - i = (m - i) + 1 by omega] at h
        rw [show m + 1 - (i + 1) = m - i by omega]
        exact pack_step n m T hT' hmn2 hmn (m - i) (by omega) (by omega) h
    have h2 := hall (m - 1) le_rfl
    rw [show m + 1 - (m - 1) = 2 by omega] at h2
    obtain ⟨g, ginj, gdis⟩ := h2
    have hmem : ∀ k : (Set.Icc 2 m : Set ℕ), (k : ℕ) ∈ Finset.Icc 2 m :=
      fun k => Finset.mem_Icc.mpr (Set.mem_Icc.mp k.2)
    refine ⟨fun k => g k, fun k => ginj k (hmem k), ?_⟩
    intro k l hkl
    rw [Set.disjoint_left]
    intro e he he'
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeSet] at he he'
      exact gdis k (hmem k) l (hmem l) hkl x y he he'

end Erdos743
