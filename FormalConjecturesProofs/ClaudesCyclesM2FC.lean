module

public import Mathlib

@[expose] public section

namespace ClaudesCycles

abbrev Vertex (m : ℕ) := Fin 3 → ZMod m

def bumpAt {m : ℕ} [NeZero m] (b : Fin 3) (v : Vertex m) : Vertex m :=
  Function.update v b (v b + 1)

def cubeAdj {m : ℕ} [NeZero m] (u v : Vertex m) : Prop :=
  ∃ b : Fin 3, bumpAt b u = v

def IsDirectedHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (σ : Equiv.Perm V) : Prop :=
  (∀ v, adj v (σ v)) ∧ σ.IsCycle ∧ σ.support = Finset.univ

def HasHamiltonianArcDecomposition (m : ℕ) [NeZero m] : Prop :=
  ∃ σ : Fin 3 → Equiv.Perm (Vertex m),
    (∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := m)) (σ c)) ∧
    (∀ v : Vertex m, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = bumpAt b v)

private lemma zmod2_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  revert x; decide

private lemma zmod2_add_one_ne (x : ZMod 2) : x + 1 ≠ x := by
  revert x; decide

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_eq_or_eq_add_one (x y : ZMod 2) : x = y ∨ x = y + 1 := by
  revert x y; decide

private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by
  decide

private lemma bumpAt2_apply_self (b : Fin 3) (v : Vertex 2) :
    bumpAt b v b = v b + 1 := by
  simp [bumpAt]

private lemma bumpAt2_apply_ne {b i : Fin 3} (h : i ≠ b) (v : Vertex 2) :
    bumpAt b v i = v i := by
  simp [bumpAt, h]

private lemma bumpAt2_involutive (b : Fin 3) (v : Vertex 2) :
    bumpAt b (bumpAt b v) = v := by
  funext i
  by_cases h : i = b
  · subst h
    simp [bumpAt, zmod2_add_one_add_one]
  · simp [bumpAt, h]

private lemma bumpAt2_ne (b : Fin 3) (v : Vertex 2) :
    bumpAt b v ≠ v := by
  intro h
  have hb := congrFun h b
  rw [bumpAt2_apply_self] at hb
  exact zmod2_add_one_ne (v b) hb

private lemma bumpAt2_injective_dir (v : Vertex 2) {b₁ b₂ : Fin 3}
    (h : bumpAt b₁ v = bumpAt b₂ v) : b₁ = b₂ := by
  by_contra hne
  have hb := congrFun h b₁
  rw [bumpAt2_apply_self, bumpAt2_apply_ne hne] at hb
  exact zmod2_add_one_ne (v b₁) hb

private lemma fin3_existsUnique_ne {x y : Fin 3} (hxy : x ≠ y) :
    ∃! z : Fin 3, z ≠ x ∧ z ≠ y := by
  fin_cases x <;> fin_cases y
  all_goals first
    | exact absurd rfl hxy
    | exact ⟨0, by decide, fun z hz => by fin_cases z <;> simp_all⟩
    | exact ⟨1, by decide, fun z hz => by fin_cases z <;> simp_all⟩
    | exact ⟨2, by decide, fun z hz => by fin_cases z <;> simp_all⟩

private lemma fin3_add_one_ne (b : Fin 3) : b + 1 ≠ b := by
  revert b; decide

private lemma fin3_eq_two_of_ne {x : Fin 3} (h0 : x ≠ 0) (h1 : x ≠ 1) : x = 2 := by
  fin_cases x <;> simp_all

private lemma fin3_eq_zero_of_ne {x : Fin 3} (h1 : x ≠ 1) (h2 : x ≠ 2) : x = 0 := by
  fin_cases x <;> simp_all

private lemma card_vertex2 : Fintype.card (Vertex 2) = 8 := by
  simp [Vertex]

private lemma card_half_cube (b : Fin 3) :
    (Finset.univ.filter (fun v : Vertex 2 => v b = 0)).card = 4 := by
  let H₀ : Finset (Vertex 2) := Finset.univ.filter (fun v => v b = 0)
  let H₁ : Finset (Vertex 2) := Finset.univ.filter (fun v => v b = 1)
  have hdisj : Disjoint H₀ H₁ := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv1
    exact zmod2_zero_ne_one (hv0.symm.trans hv1)
  have hunion : H₀ ∪ H₁ = Finset.univ := by
    ext v
    simp only [H₀, H₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one (v b)
  have hbij : H₀.card = H₁.card := by
    refine Finset.card_bij (fun v _ => bumpAt b v) ?_ ?_ ?_
    · intro v hv
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [bumpAt2_apply_self, hv, zero_add]
    · intro u _ v _ huv
      have h := congrArg (bumpAt b) huv
      rwa [bumpAt2_involutive, bumpAt2_involutive] at h
    · intro w hw
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨bumpAt b w, ?_, bumpAt2_involutive b w⟩
      rw [bumpAt2_apply_self, hw]
      decide
  have hsum : H₀.card + H₁.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_vertex2]
  change H₀.card = 4
  omega

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α]
    (f : α → α) (hf_inv : ∀ x, f (f x) = x) (hf_ne : ∀ x, f x ≠ x) :
    ∀ (n : ℕ) (A : Finset α), A.card = n → (∀ x ∈ A, f x ∈ A) → Even A.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hcard hclosed
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hfa : f a ∈ A := hclosed a ha
      have hne : f a ≠ a := hf_ne a
      let A' : Finset α := (A.erase a).erase (f a)
      have hfa_mem : f a ∈ A.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
      have hcard' : A'.card + 2 = A.card := by
        have h1 : A'.card + 1 = (A.erase a).card := Finset.card_erase_add_one hfa_mem
        have h2 : (A.erase a).card + 1 = A.card := Finset.card_erase_add_one ha
        omega
      have hclosed' : ∀ x ∈ A', f x ∈ A' := by
        intro x hx
        simp only [A', Finset.mem_erase] at hx ⊢
        rcases hx with ⟨hxf, hxa, hxA⟩
        refine ⟨?_, ?_, hclosed x hxA⟩
        · intro h
          apply hxa
          have := congrArg f h
          rwa [hf_inv, hf_inv] at this
        · intro h
          apply hxf
          have := congrArg f h
          rwa [hf_inv] at this
      have heven' : Even A'.card := ih A'.card (by omega) A' rfl hclosed'
      rcases heven' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private lemma exists_zpow_of_hamiltonian {τ : Equiv.Perm (Vertex 2)}
    (hcyc : IsDirectedHamiltonianCycle (cubeAdj (m := 2)) τ) (x y : Vertex 2) :
    ∃ z : ℤ, (τ ^ z) x = y := by
  have hx : x ∈ τ.support := by rw [hcyc.2.2]; exact Finset.mem_univ x
  have hy : y ∈ τ.support := by rw [hcyc.2.2]; exact Finset.mem_univ y
  exact hcyc.2.1.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)

private lemma zpow_mem_of_closed {α : Type*} (τ : Equiv.Perm α) (P : α → Prop)
    (hfwd : ∀ x, P x → P (τ x)) (hbwd : ∀ x, P x → P (τ⁻¹ x)) :
    ∀ (z : ℤ) (x : α), P x → P ((τ ^ z) x) := by
  intro z
  induction z using Int.induction_on with
  | zero =>
    intro x hx
    simpa using hx
  | succ n ih =>
    intro x hx
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    exact ih (τ x) (hfwd x hx)
  | pred n ih =>
    intro x hx
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    exact ih (τ⁻¹ x) (hbwd x hx)

private lemma perm_inv_apply_self {α : Type*} (τ : Equiv.Perm α) (x : α) :
    τ⁻¹ (τ x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma perm_apply_inv_self {α : Type*} (τ : Equiv.Perm α) (x : α) :
    τ (τ⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

theorem cube_hamiltonian_arc_decomposition_impossible_m2 :
    ¬ HasHamiltonianArcDecomposition 2 := by
  rintro ⟨σ, hcyc, hdecomp⟩
  -- Step 1: Color of each directed arc (v, b)
  have hcol_ex : ∃ col : Vertex 2 → Fin 3 → Fin 3,
      (∀ v b, σ (col v b) v = bumpAt b v) ∧
      (∀ v b c, σ c v = bumpAt b v → c = col v b) :=
    ⟨fun v b => (hdecomp v b).choose,
     fun v b => (hdecomp v b).choose_spec.1,
     fun v b c h => (hdecomp v b).choose_spec.2 c h⟩
  obtain ⟨col, hcol_spec, hcol_uniq⟩ := hcol_ex
  -- No 2-cycle: col v b ≠ col (bumpAt b v) b
  have hno2 : ∀ v b, col v b ≠ col (bumpAt b v) b := by
    intro v b heq
    let c := col v b
    have h1 : σ c v = bumpAt b v := hcol_spec v b
    have h2 : σ c (bumpAt b v) = v := by
      have h := hcol_spec (bumpAt b v) b
      rw [← heq, bumpAt2_involutive] at h
      exact h
    have h1_inv : (σ c)⁻¹ (bumpAt b v) = v := by
      calc (σ c)⁻¹ (bumpAt b v) = (σ c)⁻¹ (σ c v) := by rw [h1]
        _ = v := perm_inv_apply_self (σ c) v
    have h2_inv : (σ c)⁻¹ v = bumpAt b v := by
      calc (σ c)⁻¹ v = (σ c)⁻¹ (σ c (bumpAt b v)) := by rw [h2]
        _ = bumpAt b v := perm_inv_apply_self (σ c) (bumpAt b v)
    have hclosed := zpow_mem_of_closed (σ c) (fun x => x = v ∨ x = bumpAt b v)
      (by rintro x (rfl | rfl); exact Or.inr h1; exact Or.inl h2)
      (by rintro x (rfl | rfl); exact Or.inr h2_inv; exact Or.inl h1_inv)
    obtain ⟨z, hz⟩ := exists_zpow_of_hamiltonian (hcyc c) v (bumpAt (b + 1) v)
    have hmem := hclosed z v (Or.inl rfl)
    rw [hz] at hmem
    rcases hmem with hmem | hmem
    · exact bumpAt2_ne (b + 1) v hmem
    · exact fin3_add_one_ne b (bumpAt2_injective_dir v hmem)
  -- Out-colors and in-colors at every vertex are bijections Fin 3 → Fin 3
  have hcol_out_bij : ∀ v, Function.Bijective (col v) := by
    intro v
    rw [← Finite.injective_iff_bijective]
    intro b₁ b₂ h
    have h1 := hcol_spec v b₁
    have h2 := hcol_spec v b₂
    rw [h] at h1
    exact bumpAt2_injective_dir v (h1.symm.trans h2)
  have hcol_in_bij : ∀ v, Function.Bijective (fun b => col (bumpAt b v) b) := by
    intro v
    rw [← Finite.injective_iff_bijective]
    intro b₁ b₂ h
    dsimp only at h
    have h1 : σ (col (bumpAt b₁ v) b₁) (bumpAt b₁ v) = v := by
      rw [hcol_spec, bumpAt2_involutive]
    have h2 : σ (col (bumpAt b₂ v) b₂) (bumpAt b₂ v) = v := by
      rw [hcol_spec, bumpAt2_involutive]
    rw [h] at h1
    exact bumpAt2_injective_dir v ((σ (col (bumpAt b₂ v) b₂)).injective (h1.trans h2.symm))
  -- Step 2: Missing-color matching inM c v b
  let inM : Fin 3 → Vertex 2 → Fin 3 → Prop :=
    fun c v b => col v b ≠ c ∧ col (bumpAt b v) b ≠ c
  have hinM_symm : ∀ c v b, inM c (bumpAt b v) b ↔ inM c v b := by
    intro c v b
    change (col (bumpAt b v) b ≠ c ∧ col (bumpAt b (bumpAt b v)) b ≠ c) ↔
           (col v b ≠ c ∧ col (bumpAt b v) b ≠ c)
    rw [bumpAt2_involutive]
    exact and_comm
  have hinM_uniq_c : ∀ v b, ∃! c : Fin 3, inM c v b := by
    intro v b
    obtain ⟨c, ⟨hc1, hc2⟩, huniq⟩ := fin3_existsUnique_ne (hno2 v b)
    exact ⟨c, ⟨hc1.symm, hc2.symm⟩, fun c' ⟨h1, h2⟩ => huniq c' ⟨h1.symm, h2.symm⟩⟩
  have hinM_uniq_b : ∀ c v, ∃! b : Fin 3, inM c v b := by
    intro c v
    obtain ⟨b_out, hb_out⟩ := (hcol_out_bij v).2 c
    obtain ⟨b_in, hb_in⟩ := (hcol_in_bij v).2 c
    dsimp only at hb_in
    have hne : b_out ≠ b_in := by
      intro h
      subst h
      exact hno2 v b_out (hb_out.trans hb_in.symm)
    obtain ⟨b, ⟨hb1, hb2⟩, huniq⟩ := fin3_existsUnique_ne hne
    have hiff : ∀ b' : Fin 3, inM c v b' ↔ b' ≠ b_out ∧ b' ≠ b_in := by
      intro b'
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 (by rw [h, hb_out]), fun h => h2 (by rw [h, hb_in])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h1 ((hcol_out_bij v).1 (h.trans hb_out.symm)),
               fun h => h2 ((hcol_in_bij v).1 (h.trans hb_in.symm))⟩
    refine ⟨b, (hiff b).2 ⟨hb1, hb2⟩, fun b' hb' => huniq b' ((hiff b').1 hb')⟩
  have hmDir_ex : ∃ mDir : Fin 3 → Vertex 2 → Fin 3,
      ∀ c v b, mDir c v = b ↔ inM c v b := by
    refine ⟨fun c v => (hinM_uniq_b c v).choose, fun c v b => ?_⟩
    constructor
    · intro h
      rw [← h]
      exact (hinM_uniq_b c v).choose_spec.1
    · intro h
      exact ((hinM_uniq_b c v).choose_spec.2 b h).symm
  obtain ⟨mDir, hmDir_iff⟩ := hmDir_ex
  have hmDir_bump : ∀ c v, mDir c (bumpAt (mDir c v) v) = mDir c v := by
    intro c v
    rw [hmDir_iff, hinM_symm, ← hmDir_iff]
  have hmDir_col_inj : ∀ v, Function.Injective (fun c => mDir c v) := by
    intro v c₁ c₂ h
    dsimp only at h
    have h1 : inM c₁ v (mDir c₁ v) := (hmDir_iff c₁ v (mDir c₁ v)).1 rfl
    have h2 : inM c₂ v (mDir c₁ v) := (hmDir_iff c₂ v (mDir c₁ v)).1 h.symm
    obtain ⟨c, _, huniq⟩ := hinM_uniq_c v (mDir c₁ v)
    exact (huniq c₁ h1).trans (huniq c₂ h2).symm
  have hmDir_col_bij : ∀ v, Function.Bijective (fun c => mDir c v) :=
    fun v => (Finite.injective_iff_bijective).1 (hmDir_col_inj v)
  -- Step 3: Counts n(c, b) ∈ {0, 4}
  -- First: no color can have mDir c v = b for all v
  have hno_all_same : ∀ c b, ¬ (∀ v, mDir c v = b) := by
    intro c b hall
    have hpres : ∀ v, (σ c v) b = v b := by
      intro v
      obtain ⟨b', hb'⟩ := (hcyc c).1 v
      have hcb' : col v b' = c := (hcol_uniq v b' c hb'.symm).symm
      have hne : b' ≠ b := by
        intro h
        subst h
        have hin : inM c v b' := (hmDir_iff c v b').1 (hall v)
        exact hin.1 hcb'
      rw [← hb', bumpAt2_apply_ne hne.symm]
    have hpres_inv : ∀ v, ((σ c)⁻¹ v) b = v b := by
      intro v
      have h := hpres ((σ c)⁻¹ v)
      rw [perm_apply_inv_self] at h
      exact h.symm
    have hclosed := zpow_mem_of_closed (σ c) (fun x => x b = (0 : Vertex 2) b)
      (fun x hx => by rw [hpres, hx])
      (fun x hx => by rw [hpres_inv, hx])
    obtain ⟨z, hz⟩ := exists_zpow_of_hamiltonian (hcyc c) 0 (bumpAt b 0)
    have hmem := hclosed z 0 rfl
    rw [hz, bumpAt2_apply_self] at hmem
    exact zmod2_add_one_ne ((0 : Vertex 2) b) hmem
  let n : Fin 3 → Fin 3 → ℕ :=
    fun c b => (Finset.univ.filter (fun v : Vertex 2 => mDir c v = b)).card
  have hn_val : ∀ c b, n c b = 0 ∨ n c b = 4 := by
    intro c b
    let S : Finset (Vertex 2) := Finset.univ.filter (fun v => v b = 0 ∧ mDir c v = b)
    let S₁ : Finset (Vertex 2) := Finset.univ.filter (fun v => v b = 1 ∧ mDir c v = b)
    let T : Finset (Vertex 2) := Finset.univ.filter (fun v => v b = 0 ∧ mDir c v ≠ b)
    let H₀ : Finset (Vertex 2) := Finset.univ.filter (fun v => v b = 0)
    have hST_disj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro v hvS hvT
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hvS hvT
      exact hvT.2 hvS.2
    have hST_union : S ∪ T = H₀ := by
      ext v
      simp only [S, T, H₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hST_card : S.card + T.card = 4 := by
      rw [← Finset.card_union_of_disjoint hST_disj, hST_union, card_half_cube]
    have hT_even : Even T.card := by
      apply even_card_of_fpf_involution (fun v => bumpAt (mDir c v) v)
      · intro v
        rw [hmDir_bump, bumpAt2_involutive]
      · intro v
        exact bumpAt2_ne (mDir c v) v
      · rfl
      · intro v hv
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        refine ⟨?_, ?_⟩
        · rw [bumpAt2_apply_ne (Ne.symm hv.2), hv.1]
        · rw [hmDir_bump]
          exact hv.2
    have hS_eq_S1 : S.card = S₁.card := by
      refine Finset.card_bij (fun v _ => bumpAt b v) ?_ ?_ ?_
      · intro v hv
        simp only [S, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        refine ⟨?_, ?_⟩
        · rw [bumpAt2_apply_self, hv.1, zero_add]
        · have h := hmDir_bump c v
          rwa [hv.2] at h
      · intro u _ v _ huv
        have h := congrArg (bumpAt b) huv
        rwa [bumpAt2_involutive, bumpAt2_involutive] at h
      · intro w hw
        simp only [S, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine ⟨bumpAt b w, ⟨?_, ?_⟩, bumpAt2_involutive b w⟩
        · rw [bumpAt2_apply_self, hw.1]
          decide
        · have h := hmDir_bump c w
          rwa [hw.2] at h
    have hSS1_disj : Disjoint S S₁ := by
      rw [Finset.disjoint_left]
      intro v hvS hvS1
      simp only [S, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hvS hvS1
      exact zmod2_zero_ne_one (hvS.1.symm.trans hvS1.1)
    have hSS1_union : S ∪ S₁ = Finset.univ.filter (fun v : Vertex 2 => mDir c v = b) := by
      ext v
      simp only [S, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        rcases zmod2_eq_zero_or_one (v b) with h0 | h1
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨h1, h⟩
    have hn_eq : n c b = 2 * S.card := by
      change (Finset.univ.filter (fun v : Vertex 2 => mDir c v = b)).card = 2 * S.card
      rw [← hSS1_union, Finset.card_union_of_disjoint hSS1_disj, ← hS_eq_S1]
      omega
    have hn_ne_8 : n c b ≠ 8 := by
      intro h8
      apply hno_all_same c b
      have hcard_eq : (Finset.univ.filter (fun v : Vertex 2 => mDir c v = b)).card =
          (Finset.univ : Finset (Vertex 2)).card := by
        rw [Finset.card_univ, card_vertex2]
        exact h8
      have hfilt_eq : Finset.univ.filter (fun v : Vertex 2 => mDir c v = b) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard_eq.symm)
      intro v
      have hv : v ∈ Finset.univ.filter (fun v : Vertex 2 => mDir c v = b) := by
        rw [hfilt_eq]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    rcases hT_even with ⟨k, hk⟩
    omega
  -- Row and column sums of n(c, b) are both 8
  have hn_row_sum : ∀ c, n c 0 + n c 1 + n c 2 = 8 := by
    intro c
    have hsum : ∑ b : Fin 3, n c b = 8 := by
      calc ∑ b : Fin 3, n c b
          = ∑ b : Fin 3, ∑ v : Vertex 2, if mDir c v = b then 1 else 0 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              dsimp only [n]
              rw [Finset.card_filter]
        _ = ∑ v : Vertex 2, ∑ b : Fin 3, if mDir c v = b then 1 else 0 := Finset.sum_comm
        _ = ∑ _v : Vertex 2, 1 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp
        _ = 8 := by simp
    rwa [Fin.sum_univ_three] at hsum
  have hn_col_sum : ∀ b, n 0 b + n 1 b + n 2 b = 8 := by
    intro b
    have hsum : ∑ c : Fin 3, n c b = 8 := by
      calc ∑ c : Fin 3, n c b
          = ∑ c : Fin 3, ∑ v : Vertex 2, if mDir c v = b then 1 else 0 := by
              refine Finset.sum_congr rfl fun c _ => ?_
              dsimp only [n]
              rw [Finset.card_filter]
        _ = ∑ v : Vertex 2, ∑ c : Fin 3, if mDir c v = b then 1 else 0 := Finset.sum_comm
        _ = ∑ _v : Vertex 2, 1 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              obtain ⟨c₀, hc₀⟩ := (hmDir_col_bij v).2 b
              dsimp only at hc₀
              have hiff : ∀ c : Fin 3, (mDir c v = b) ↔ c = c₀ := fun c =>
                ⟨fun h => (hmDir_col_inj v) (h.trans hc₀.symm), fun h => h ▸ hc₀⟩
              simp [hiff]
        _ = 8 := by simp
    rwa [Fin.sum_univ_three] at hsum
  -- Step 4: Knockout contradiction
  have hex_zero : ∀ b : Fin 3, ∃ c : Fin 3, n c b = 0 := by
    intro b
    have h0 := hn_val 0 b
    have h1 := hn_val 1 b
    have h2 := hn_val 2 b
    have hsum := hn_col_sum b
    rcases h0 with h0 | h0
    · exact ⟨0, h0⟩
    · rcases h1 with h1 | h1
      · exact ⟨1, h1⟩
      · rcases h2 with h2 | h2
        · exact ⟨2, h2⟩
        · omega
  obtain ⟨c₀, hc₀⟩ := hex_zero 0
  obtain ⟨c₁, hc₁⟩ := hex_zero 1
  have hc01 : c₀ ≠ c₁ := by
    intro h
    subst h
    have hrow := hn_row_sum c₀
    have h2 := hn_val c₀ 2
    omega
  have hc0_ne0 : ∀ v, mDir c₀ v ≠ 0 := by
    intro v hv
    have hpos : 0 < n c₀ 0 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    omega
  have hc1_ne1 : ∀ v, mDir c₁ v ≠ 1 := by
    intro v hv
    have hpos : 0 < n c₁ 1 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    omega
  -- c₀ must have at least one vertex with mDir c₀ v₀ = 2
  have hc0_pos2 : 0 < n c₀ 2 := by
    have hrow := hn_row_sum c₀
    have h1 := hn_val c₀ 1
    have h2 := hn_val c₀ 2
    omega
  obtain ⟨v₀, hv₀_mem⟩ := Finset.card_pos.mp hc0_pos2
  have hv₀ : mDir c₀ v₀ = 2 := (Finset.mem_filter.mp hv₀_mem).2
  -- On the 4-vertex face {u | u 0 = v₀ 0}, mDir c₀ is constantly 2
  have hv1 : mDir c₀ (bumpAt 1 v₀) = 2 := by
    apply fin3_eq_two_of_ne (hc0_ne0 _)
    intro h1
    have hb := hmDir_bump c₀ (bumpAt 1 v₀)
    rw [h1, bumpAt2_involutive] at hb
    rw [hv₀] at hb
    exact absurd hb (by decide)
  have hv2 : mDir c₀ (bumpAt 2 v₀) = 2 := by
    have hb := hmDir_bump c₀ v₀
    rwa [hv₀] at hb
  have hv12 : mDir c₀ (bumpAt 2 (bumpAt 1 v₀)) = 2 := by
    have hb := hmDir_bump c₀ (bumpAt 1 v₀)
    rwa [hv1] at hb
  have hface_c0 : ∀ u : Vertex 2, u 0 = v₀ 0 → mDir c₀ u = 2 := by
    intro u hu0
    rcases zmod2_eq_or_eq_add_one (u 1) (v₀ 1) with hu1 | hu1 <;>
    rcases zmod2_eq_or_eq_add_one (u 2) (v₀ 2) with hu2 | hu2
    · have : u = v₀ := by
        funext i; fin_cases i <;> assumption
      rw [this]; exact hv₀
    · have : u = bumpAt 2 v₀ := by
        funext i; fin_cases i <;> simp [bumpAt, hu0, hu1, hu2]
      rw [this]; exact hv2
    · have : u = bumpAt 1 v₀ := by
        funext i; fin_cases i <;> simp [bumpAt, hu0, hu1, hu2]
      rw [this]; exact hv1
    · have : u = bumpAt 2 (bumpAt 1 v₀) := by
        funext i; fin_cases i <;> simp [bumpAt, hu0, hu1, hu2]
      rw [this]; exact hv12
  -- Hence on that face, mDir c₁ u = 0
  have hface_c1 : ∀ u : Vertex 2, u 0 = v₀ 0 → mDir c₁ u = 0 := by
    intro u hu0
    apply fin3_eq_zero_of_ne (hc1_ne1 u)
    intro h2
    have h0 := hface_c0 u hu0
    exact hc01 (hmDir_col_inj u (h0.trans h2.symm))
  -- Pairing across direction 0 forces mDir c₁ w = 0 for EVERY vertex w!
  apply hno_all_same c₁ 0
  intro w
  rcases zmod2_eq_or_eq_add_one (w 0) (v₀ 0) with hw0 | hw0
  · exact hface_c1 w hw0
  · have hbw0 : (bumpAt 0 w) 0 = v₀ 0 := by
      rw [bumpAt2_apply_self, hw0, zmod2_add_one_add_one]
    have hbw : mDir c₁ (bumpAt 0 w) = 0 := hface_c1 (bumpAt 0 w) hbw0
    have hb := hmDir_bump c₁ (bumpAt 0 w)
    rwa [hbw, bumpAt2_involutive] at hb

end ClaudesCycles
