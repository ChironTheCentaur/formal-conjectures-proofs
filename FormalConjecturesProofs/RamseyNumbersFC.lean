module

public import Mathlib

@[expose] public section

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace RamseyNumbers

def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

/-! ### General Ramsey machinery -/

private lemma classicalRamsey_eq_sInf (k l : ℕ) :
    SimpleGraph.classicalRamsey k l = sInf { n : ℕ | IsGraphRamsey n k l } := by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, IsGraphRamsey, not_and_or,
    SimpleGraph.not_cliqueFree_iff_top_isContained]

private lemma cliqueFree_comap {α β : Type*} {G : SimpleGraph β} {k : ℕ}
    (f : α ↪ β) (hG : G.CliqueFree k) : (G.comap f).CliqueFree k := by
  intro s hs
  refine hG (s.map f) ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact hs.1 ha hb (fun h => hxy (congrArg f h))

private lemma compl_comap {α β : Type*} (G : SimpleGraph β) (f : α ↪ β) :
    (G.comap f)ᶜ = (Gᶜ).comap f := by
  ext x y
  simp [SimpleGraph.compl_adj, f.injective.ne_iff]

private lemma IsGraphRamsey.mono {m n k l : ℕ} (hmn : m ≤ n)
    (hm : IsGraphRamsey m k l) : IsGraphRamsey n k l := by
  intro G ⟨hG, hGc⟩
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  refine hm (G.comap f) ⟨cliqueFree_comap f hG, ?_⟩
  rw [compl_comap]
  exact cliqueFree_comap f hGc

private lemma IsGraphRamsey.symm {n k l : ℕ} (h : IsGraphRamsey n k l) :
    IsGraphRamsey n l k := by
  intro G ⟨hG, hGc⟩
  exact h Gᶜ ⟨hGc, by rwa [compl_compl]⟩

private lemma classicalRamsey_eq_succ {N k l : ℕ}
    (hup : IsGraphRamsey (N + 1) k l)
    (hlow : ∃ G : SimpleGraph (Fin N), G.CliqueFree k ∧ (Gᶜ).CliqueFree l) :
    SimpleGraph.classicalRamsey k l = N + 1 := by
  rw [classicalRamsey_eq_sInf]
  apply le_antisymm
  · exact Nat.sInf_le hup
  · apply le_csInf ⟨N + 1, hup⟩
    intro m hm
    by_contra hlt
    push Not at hlt
    have hN : IsGraphRamsey N k l := hm.mono (Nat.lt_succ_iff.mp hlt)
    rcases hlow with ⟨G, hG, hGc⟩
    exact hN G ⟨hG, hGc⟩

/-! ### Upper bounds via neighborhood degree bounds and handshaking -/

private lemma isGraphRamsey_two_left (k : ℕ) : IsGraphRamsey k 2 k := by
  intro G ⟨hG, hGc⟩
  have hbot : G = ⊥ := SimpleGraph.cliqueFree_two.mp hG
  subst hbot
  refine hGc Finset.univ ⟨?_, by simp⟩
  intro x _ y _ hxy
  simp [hxy]

private lemma isGraphRamsey_two_right (k : ℕ) : IsGraphRamsey k k 2 :=
  (isGraphRamsey_two_left k).symm

private lemma degree_lt_of_isGraphRamsey {n N₁ k l : ℕ}
    (hR : IsGraphRamsey N₁ k l) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree (k + 1)) (hGc : (Gᶜ).CliqueFree l) (v : Fin n) :
    G.degree v < N₁ := by
  by_contra h
  push Not at h
  have hcard : N₁ ≤ (G.neighborFinset v).card := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  let e : Fin N₁ ↪o Fin n := (G.neighborFinset v).orderEmbOfCardLe hcard
  let f : Fin N₁ ↪ Fin n := ⟨e, e.injective⟩
  have hf : ∀ i : Fin N₁, G.Adj v (f i) := fun i =>
    (SimpleGraph.mem_neighborFinset G v (f i)).mp
      ((G.neighborFinset v).orderEmbOfCardLe_mem hcard i)
  refine hR (G.comap f) ⟨?_, by rw [compl_comap]; exact cliqueFree_comap f hGc⟩
  intro s hs
  have hv : v ∉ s.map f := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
    have hvv := hf i
    rw [hi] at hvv
    exact G.ne_of_adj hvv rfl
  refine hG (insert v (s.map f)) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · rcases Finset.mem_map.mp hy' with ⟨b, _, rfl⟩
        exact hf b
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · rcases Finset.mem_map.mp hx' with ⟨a, _, rfl⟩
        exact G.adj_symm (hf a)
      · rcases Finset.mem_map.mp hx' with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy' with ⟨b, hb, rfl⟩
        exact hs.1 ha hb (fun hab => hxy (congrArg f hab))
  · rw [Finset.card_insert_of_notMem hv, Finset.card_map, hs.2]

private lemma compl_degree_lt_of_isGraphRamsey {n N₂ k l : ℕ}
    (hR : IsGraphRamsey N₂ k l) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel (Gᶜ).Adj]
    (hG : G.CliqueFree k) (hGc : (Gᶜ).CliqueFree (l + 1)) (v : Fin n) :
    (Gᶜ).degree v < N₂ :=
  degree_lt_of_isGraphRamsey hR.symm hGc (by rwa [compl_compl]) v

private lemma degree_add_compl_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel (Gᶜ).Adj] (v : Fin n) :
    G.degree v + (Gᶜ).degree v = n - 1 := by
  have h1 : (Gᶜ).degree v = Fintype.card (Fin n) - 1 - G.degree v :=
    SimpleGraph.degree_compl G v
  have h2 : G.degree v < Fintype.card (Fin n) := G.degree_lt_card_verts v
  simp only [Fintype.card_fin] at h1 h2
  omega

private lemma isGraphRamsey_6_3_3 : IsGraphRamsey 6 3 3 := by
  intro G ⟨hG, hGc⟩
  classical
  have h1 : G.degree 0 < 3 := degree_lt_of_isGraphRamsey (isGraphRamsey_two_left 3) hG hGc 0
  have h2 : (Gᶜ).degree 0 < 3 :=
    compl_degree_lt_of_isGraphRamsey (isGraphRamsey_two_right 3) hG hGc 0
  have h3 : G.degree 0 + (Gᶜ).degree 0 = 5 := degree_add_compl_degree G 0
  omega

private lemma isGraphRamsey_9_3_4 : IsGraphRamsey 9 3 4 := by
  intro G ⟨hG, hGc⟩
  classical
  have hdeg : ∀ v : Fin 9, G.degree v = 3 := by
    intro v
    have h1 : G.degree v < 4 := degree_lt_of_isGraphRamsey (isGraphRamsey_two_left 4) hG hGc v
    have h2 : (Gᶜ).degree v < 6 := compl_degree_lt_of_isGraphRamsey isGraphRamsey_6_3_3 hG hGc v
    have h3 : G.degree v + (Gᶜ).degree v = 8 := degree_add_compl_degree G v
    omega
  have hsum : ∑ v : Fin 9, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  simp [hdeg] at hsum
  omega

private lemma isGraphRamsey_14_3_5 : IsGraphRamsey 14 3 5 := by
  intro G ⟨hG, hGc⟩
  classical
  have h1 : G.degree 0 < 5 := degree_lt_of_isGraphRamsey (isGraphRamsey_two_left 5) hG hGc 0
  have h2 : (Gᶜ).degree 0 < 9 := compl_degree_lt_of_isGraphRamsey isGraphRamsey_9_3_4 hG hGc 0
  have h3 : G.degree 0 + (Gᶜ).degree 0 = 13 := degree_add_compl_degree G 0
  omega

private lemma isGraphRamsey_18_4_4 : IsGraphRamsey 18 4 4 := by
  intro G ⟨hG, hGc⟩
  classical
  have h1 : G.degree 0 < 9 := degree_lt_of_isGraphRamsey isGraphRamsey_9_3_4 hG hGc 0
  have h2 : (Gᶜ).degree 0 < 9 :=
    compl_degree_lt_of_isGraphRamsey isGraphRamsey_9_3_4.symm hG hGc 0
  have h3 : G.degree 0 + (Gᶜ).degree 0 = 17 := degree_add_compl_degree G 0
  omega

/-! ### Circulant graphs on `Fin m` and lower-bound witnesses -/

private lemma subMod_eq (m : ℕ) (x y : Fin m) :
    (y.val + m - x.val) % m = if x.val ≤ y.val then y.val - x.val else y.val + m - x.val := by
  have hx := x.isLt
  have hy := y.isLt
  split_ifs with h
  · have : y.val + m - x.val = (y.val - x.val) + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma subMod_self (m : ℕ) (x : Fin m) : (x.val + m - x.val) % m = 0 := by
  rw [subMod_eq]
  simp

private lemma subMod_eq_zero_iff (m : ℕ) (x y : Fin m) :
    (y.val + m - x.val) % m = 0 ↔ x = y := by
  rw [subMod_eq, Fin.ext_iff]
  have hx := x.isLt
  have hy := y.isLt
  split_ifs <;> omega

private lemma subMod_symm (m : ℕ) (x y : Fin m) :
    (x.val + m - y.val) % m = (m - (y.val + m - x.val) % m) % m := by
  rw [subMod_eq, subMod_eq]
  have hx := x.isLt
  have hy := y.isLt
  split_ifs with h1 h2
  · have hxy : x.val = y.val := by omega
    simp [hxy]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · omega

private def shift (m : ℕ) (a z : Fin m) : Fin m :=
  ⟨(z.val + m - a.val) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := a.isLt; omega))⟩

private lemma shift_injective (m : ℕ) (a : Fin m) : Function.Injective (shift m a) := by
  intro x y hxy
  have hv : (shift m a x).val = (shift m a y).val := congrArg Fin.val hxy
  simp only [shift, subMod_eq] at hv
  apply Fin.ext
  have ha := a.isLt
  have hx := x.isLt
  have hy := y.isLt
  split_ifs at hv <;> omega

private lemma subMod_shift (m : ℕ) (a x y : Fin m) :
    ((shift m a y).val + m - (shift m a x).val) % m = (y.val + m - x.val) % m := by
  rw [subMod_eq, subMod_eq]
  simp only [shift, subMod_eq]
  have ha := a.isLt
  have hx := x.isLt
  have hy := y.isLt
  split_ifs <;> omega

private def circGraph (m : ℕ) (p : ℕ → Bool)
    (h0 : p 0 = false) (hsym : ∀ d : Fin m, p ((m - d.val) % m) = p d.val) :
    SimpleGraph (Fin m) where
  Adj x y := p ((y.val + m - x.val) % m) = true
  symm := ⟨fun x y h => by
    have hlt : (y.val + m - x.val) % m < m :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := x.isLt; omega))
    rw [subMod_symm]
    exact (hsym ⟨(y.val + m - x.val) % m, hlt⟩).trans h⟩
  loopless := ⟨fun x h => by
    rw [subMod_self, h0] at h
    exact Bool.false_ne_true h⟩

private def pCompl (p : ℕ → Bool) (d : ℕ) : Bool :=
  decide (d ≠ 0) && !p d

private lemma pCompl_zero (p : ℕ → Bool) : pCompl p 0 = false := by
  simp [pCompl]

private lemma pCompl_symm (m : ℕ) (p : ℕ → Bool)
    (hsym : ∀ d : Fin m, p ((m - d.val) % m) = p d.val) :
    ∀ d : Fin m, pCompl p ((m - d.val) % m) = pCompl p d.val := by
  intro d
  have hd := d.isLt
  by_cases h0 : d.val = 0
  · simp [pCompl, h0]
  · have hmd : (m - d.val) % m = m - d.val := Nat.mod_eq_of_lt (by omega)
    have hne : m - d.val ≠ 0 := by omega
    rw [pCompl, pCompl, hsym d, hmd]
    simp [hne, h0]

private lemma circGraph_compl (m : ℕ) (p : ℕ → Bool)
    (h0 : p 0 = false) (hsym : ∀ d : Fin m, p ((m - d.val) % m) = p d.val) :
    (circGraph m p h0 hsym)ᶜ =
      circGraph m (pCompl p) (pCompl_zero p) (pCompl_symm m p hsym) := by
  ext x y
  change (x ≠ y ∧ ¬ (p ((y.val + m - x.val) % m) = true)) ↔
    (decide ((y.val + m - x.val) % m ≠ 0) && !p ((y.val + m - x.val) % m)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, subMod_eq_zero_iff]
  cases p ((y.val + m - x.val) % m) <;> simp

private lemma circGraph_exists_ordered_indices {m r k : ℕ}
    (p : ℕ → Bool) (h0 : p 0 = false) (hsym : ∀ d : Fin m, p ((m - d.val) % m) = p d.val)
    (L : Fin r → ℕ) (hL : ∀ x : Fin m, p x.val = true → ∃ i : Fin r, L i = x.val)
    (s : Finset (Fin m)) (hs : (circGraph m p h0 hsym).IsNClique (k + 1) s) :
    ∃ φ : Fin k ↪o Fin r,
      ∀ u v : Fin k, u < v → p ((L (φ v) + m - L (φ u)) % m) = true := by
  have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.2]; omega)
  rcases hne with ⟨a, ha⟩
  let sh : Fin m ↪ Fin m := ⟨shift m a, shift_injective m a⟩
  let t : Finset (Fin m) := (s.erase a).map sh
  have ht_card : t.card = k := by
    rw [Finset.card_map, Finset.card_erase_of_mem ha, hs.2]
    omega
  have ht_mem : ∀ x ∈ t, p x.val = true := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
    rcases Finset.mem_erase.mp hz with ⟨hza, hzs⟩
    exact hs.1 ha hzs hza.symm
  have ht_adj : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → p ((y.val + m - x.val) % m) = true := by
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨z₂, hz₂, rfl⟩
    have hz₁₂ : z₁ ≠ z₂ := fun h => hxy (congrArg sh h)
    change p (((shift m a z₂).val + m - (shift m a z₁).val) % m) = true
    rw [subMod_shift]
    exact hs.1 (Finset.mem_of_mem_erase hz₁) (Finset.mem_of_mem_erase hz₂) hz₁₂
  let idx : {x // x ∈ t} → Fin r := fun x => (hL x.1 (ht_mem x.1 x.2)).choose
  have hL_idx : ∀ x : {x // x ∈ t}, L (idx x) = x.1.val :=
    fun x => (hL x.1 (ht_mem x.1 x.2)).choose_spec
  have idx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    apply Fin.ext
    rw [← hL_idx x, ← hL_idx y, hxy]
  let I : Finset (Fin r) := t.attach.map ⟨idx, idx_inj⟩
  have hI_card : I.card = k := by
    rw [Finset.card_map, Finset.card_attach, ht_card]
  let φ : Fin k ↪o Fin r := I.orderEmbOfFin hI_card
  refine ⟨φ, fun u v huv => ?_⟩
  have hφu : φ u ∈ I := I.orderEmbOfFin_mem hI_card u
  have hφv : φ v ∈ I := I.orderEmbOfFin_mem hI_card v
  rcases Finset.mem_map.mp hφu with ⟨x, _, hx⟩
  rcases Finset.mem_map.mp hφv with ⟨y, _, hy⟩
  have hLu : L (φ u) = x.1.val := by rw [← hx]; exact hL_idx x
  have hLv : L (φ v) = y.1.val := by rw [← hy]; exact hL_idx y
  have hxy : x.1 ≠ y.1 := by
    intro heq
    have hsub : x = y := Subtype.ext heq
    have hφeq : φ u = φ v := by rw [← hx, ← hy, hsub]
    exact huv.ne (φ.injective hφeq)
  rw [hLu, hLv]
  exact ht_adj x.1 x.2 y.1 y.2 hxy

private lemma circGraph_cliqueFree_3 {m r : ℕ}
    (p : ℕ → Bool) (h0 : p 0 = false) (hsym : ∀ d : Fin m, p ((m - d.val) % m) = p d.val)
    (L : Fin r → ℕ) (hL : ∀ x : Fin m, p x.val = true → ∃ i : Fin r, L i = x.val)
    (hcheck : ∀ i j : Fin r, i < j → p ((L j + m - L i) % m) = false) :
    (circGraph m p h0 hsym).CliqueFree 3 := by
  intro s hs
  rcases circGraph_exists_ordered_indices p h0 hsym L hL s hs with ⟨φ, hφ⟩
  have h1 := hφ 0 1 (by decide)
  have h2 := hcheck (φ 0) (φ 1) (φ.strictMono (by decide))
  rw [h2] at h1
  exact Bool.false_ne_true h1

private lemma circGraph_cliqueFree_4 {m r : ℕ}
    (p : ℕ → Bool) (h0 : p 0 = false) (hsym : ∀ d : Fin m, p ((m - d.val) % m) = p d.val)
    (L : Fin r → ℕ) (hL : ∀ x : Fin m, p x.val = true → ∃ i : Fin r, L i = x.val)
    (hcheck : ∀ i : Fin r, ∀ j : Fin r, i < j →
      p ((L j + m - L i) % m) = true →
      ∀ u : Fin r, j < u →
        p ((L u + m - L i) % m) = true →
        p ((L u + m - L j) % m) = false) :
    (circGraph m p h0 hsym).CliqueFree 4 := by
  intro s hs
  rcases circGraph_exists_ordered_indices p h0 hsym L hL s hs with ⟨φ, hφ⟩
  have h1 := hφ 0 1 (by decide)
  have h2 := hφ 0 2 (by decide)
  have h3 := hφ 1 2 (by decide)
  have h4 := hcheck (φ 0) (φ 1) (φ.strictMono (by decide)) h1 (φ 2) (φ.strictMono (by decide)) h2
  rw [h4] at h3
  exact Bool.false_ne_true h3

private lemma circGraph_cliqueFree_5 {m r : ℕ}
    (p : ℕ → Bool) (h0 : p 0 = false) (hsym : ∀ d : Fin m, p ((m - d.val) % m) = p d.val)
    (L : Fin r → ℕ) (hL : ∀ x : Fin m, p x.val = true → ∃ i : Fin r, L i = x.val)
    (hcheck : ∀ i : Fin r, ∀ j : Fin r, i < j →
      p ((L j + m - L i) % m) = true →
      ∀ u : Fin r, j < u →
        p ((L u + m - L i) % m) = true →
        p ((L u + m - L j) % m) = true →
        ∀ v : Fin r, u < v →
          p ((L v + m - L i) % m) = true →
          p ((L v + m - L j) % m) = true →
          p ((L v + m - L u) % m) = false) :
    (circGraph m p h0 hsym).CliqueFree 5 := by
  intro s hs
  rcases circGraph_exists_ordered_indices p h0 hsym L hL s hs with ⟨φ, hφ⟩
  have h01 := hφ 0 1 (by decide)
  have h02 := hφ 0 2 (by decide)
  have h12 := hφ 1 2 (by decide)
  have h03 := hφ 0 3 (by decide)
  have h13 := hφ 1 3 (by decide)
  have h23 := hφ 2 3 (by decide)
  have hfalse := hcheck (φ 0) (φ 1) (φ.strictMono (by decide)) h01
    (φ 2) (φ.strictMono (by decide)) h02 h12
    (φ 3) (φ.strictMono (by decide)) h03 h13
  rw [hfalse] at h23
  exact Bool.false_ne_true h23

/-! ### Concrete witnesses for R(3,3) > 5, R(3,4) > 8, R(3,5) > 13, R(4,4) > 17 -/

private def p5 (n : ℕ) : Bool :=
  match n with
  | 1 | 4 => true
  | _ => false

private lemma p5_zero : p5 0 = false := rfl

private lemma p5_symm : ∀ d : Fin 5, p5 ((5 - d.val) % 5) = p5 d.val := by decide

private def L5 (i : Fin 2) : ℕ :=
  match i.val with
  | 0 => 1
  | _ => 4

private def L5c (i : Fin 2) : ℕ :=
  match i.val with
  | 0 => 2
  | _ => 3

private lemma witness_5_3_3 :
    ∃ G : SimpleGraph (Fin 5), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 3 := by
  refine ⟨circGraph 5 p5 p5_zero p5_symm, ?_, ?_⟩
  · exact circGraph_cliqueFree_3 p5 p5_zero p5_symm L5 (by decide) (by decide)
  · rw [circGraph_compl]
    exact circGraph_cliqueFree_3 (pCompl p5) (pCompl_zero p5) (pCompl_symm 5 p5 p5_symm)
      L5c (by decide) (by decide)

private def p8 (n : ℕ) : Bool :=
  match n with
  | 1 | 4 | 7 => true
  | _ => false

private lemma p8_zero : p8 0 = false := rfl

private lemma p8_symm : ∀ d : Fin 8, p8 ((8 - d.val) % 8) = p8 d.val := by decide

private def L8 (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 4
  | _ => 7

private def L8c (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | _ => 6

private lemma witness_8_3_4 :
    ∃ G : SimpleGraph (Fin 8), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 4 := by
  refine ⟨circGraph 8 p8 p8_zero p8_symm, ?_, ?_⟩
  · exact circGraph_cliqueFree_3 p8 p8_zero p8_symm L8 (by decide) (by decide)
  · rw [circGraph_compl]
    exact circGraph_cliqueFree_4 (pCompl p8) (pCompl_zero p8) (pCompl_symm 8 p8 p8_symm)
      L8c (by decide) (by decide)

private def p13 (n : ℕ) : Bool :=
  match n with
  | 1 | 5 | 8 | 12 => true
  | _ => false

private lemma p13_zero : p13 0 = false := rfl

private lemma p13_symm : ∀ d : Fin 13, p13 ((13 - d.val) % 13) = p13 d.val := by decide

private def L13 (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 5
  | 2 => 8
  | _ => 12

private def L13c (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 7
  | 5 => 9
  | 6 => 10
  | _ => 11

private lemma witness_13_3_5 :
    ∃ G : SimpleGraph (Fin 13), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 5 := by
  refine ⟨circGraph 13 p13 p13_zero p13_symm, ?_, ?_⟩
  · exact circGraph_cliqueFree_3 p13 p13_zero p13_symm L13 (by decide) (by decide)
  · rw [circGraph_compl]
    exact circGraph_cliqueFree_5 (pCompl p13) (pCompl_zero p13) (pCompl_symm 13 p13 p13_symm)
      L13c (by decide) (by decide)

private def p17 (n : ℕ) : Bool :=
  match n with
  | 1 | 2 | 4 | 8 | 9 | 13 | 15 | 16 => true
  | _ => false

private lemma p17_zero : p17 0 = false := rfl

private lemma p17_symm : ∀ d : Fin 17, p17 ((17 - d.val) % 17) = p17 d.val := by decide

private def L17 (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 9
  | 5 => 13
  | 6 => 15
  | _ => 16

private def mul3Fin17Fun (x : Fin 17) : Fin 17 :=
  ⟨(3 * x.val) % 17, Nat.mod_lt _ (by decide)⟩

private def mul3Fin17 : Fin 17 ↪ Fin 17 :=
  ⟨mul3Fin17Fun, by intro a b; revert a b; decide⟩

private lemma paley17_compl_eq_comap :
    (circGraph 17 p17 p17_zero p17_symm)ᶜ =
      (circGraph 17 p17 p17_zero p17_symm).comap mul3Fin17 := by
  ext x y
  simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj]
  dsimp only [circGraph, mul3Fin17, mul3Fin17Fun]
  revert x y
  decide

private lemma witness_17_4_4 :
    ∃ G : SimpleGraph (Fin 17), G.CliqueFree 4 ∧ (Gᶜ).CliqueFree 4 := by
  have hG : (circGraph 17 p17 p17_zero p17_symm).CliqueFree 4 :=
    circGraph_cliqueFree_4 p17 p17_zero p17_symm L17 (by decide) (by decide)
  refine ⟨circGraph 17 p17 p17_zero p17_symm, hG, ?_⟩
  rw [paley17_compl_eq_comap]
  exact cliqueFree_comap mul3Fin17 hG

/-! ### Main theorems -/

theorem ramsey_number_three_three : R(3, 3) = 6 :=
  classicalRamsey_eq_succ isGraphRamsey_6_3_3 witness_5_3_3

theorem ramsey_number_three_four : R(3, 4) = 9 :=
  classicalRamsey_eq_succ isGraphRamsey_9_3_4 witness_8_3_4

theorem ramsey_number_three_five : R(3, 5) = 14 :=
  classicalRamsey_eq_succ isGraphRamsey_14_3_5 witness_13_3_5

theorem ramsey_number_four_four : R(4, 4) = 18 :=
  classicalRamsey_eq_succ isGraphRamsey_18_4_4 witness_17_4_4

end RamseyNumbers
