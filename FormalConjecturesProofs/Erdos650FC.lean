module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Erdos650

noncomputable def f (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

private lemma bddAbove_f_set (m : ℕ) :
    BddAbove {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
        (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)} := by
  refine ⟨m, ?_⟩
  intro r hr
  have hcard : (Finset.Icc 1 m).card = m := by simp
  rcases hr m (Finset.Icc 1 m) (Finset.Subset.refl _) hcard 1 le_rfl with
    ⟨a, _, ha_inj, _, ha_mem, _, _⟩
  have himg : (Finset.univ.image a).card ≤ (Finset.Icc 1 m).card := by
    refine Finset.card_le_card ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact ha_mem i
  rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin, hcard] at himg
  exact himg

private lemma ceil_sqrt_props {m : ℕ} (hm : 1 ≤ m) :
    let r := ⌈Real.sqrt (m : ℝ)⌉₊
    1 ≤ r ∧ r ≤ m ∧ (r - 1) ^ 2 + 1 ≤ m := by
  dsimp only
  set r := ⌈Real.sqrt (m : ℝ)⌉₊
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1r : 1 ≤ r := by
    have : 0 < r := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hm_pos)
    omega
  have hrm : r ≤ m := by
    refine Nat.ceil_le.mpr ?_
    rw [Real.sqrt_le_left (by positivity)]
    have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hsq : (r - 1) ^ 2 + 1 ≤ m := by
    have hlt : ((r - 1 : ℕ) : ℝ) < Real.sqrt (m : ℝ) := Nat.lt_ceil.mp (by omega)
    have hnn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq_r : ((r - 1 : ℕ) : ℝ) ^ 2 < (m : ℝ) := by
      calc ((r - 1 : ℕ) : ℝ) ^ 2
          < (Real.sqrt (m : ℝ)) ^ 2 := by nlinarith
        _ = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have hsq_nat : (r - 1) ^ 2 < m := by exact_mod_cast hsq_r
    omega
  exact ⟨h1r, hrm, hsq⟩

private lemma hall_arith {m r s u : ℕ} (hrm : r ≤ m) (hsq : (r - 1) ^ 2 + 1 ≤ m)
    (hsm : s ≤ m) (h1u : 1 ≤ u) (h2s : 2 * s ≤ u * (u - 1) + 2) :
    s ≤ u + (m - r) := by
  by_cases hru : r ≤ u
  · omega
  · have hur : u < r := Nat.lt_of_not_ge hru
    have h1r : 1 ≤ r := by omega
    have hsq' : ((r : ℤ) - 1) ^ 2 + 1 ≤ (m : ℤ) := by
      have h : (((r - 1) ^ 2 + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast hsq
      push_cast [Nat.cast_sub h1r] at h
      exact h
    have h2s' : 2 * (s : ℤ) ≤ (u : ℤ) * ((u : ℤ) - 1) + 2 := by
      have h : ((2 * s : ℕ) : ℤ) ≤ ((u * (u - 1) + 2 : ℕ) : ℤ) := by exact_mod_cast h2s
      push_cast [Nat.cast_sub h1u] at h
      exact h
    have hprod : (0 : ℤ) ≤ ((r : ℤ) - 1 - (u : ℤ)) * ((r : ℤ) - 1 + (u : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have hsq2 : (0 : ℤ) ≤ ((r : ℤ) - 2) ^ 2 := sq_nonneg _
    have hgoal : (s : ℤ) ≤ (u : ℤ) + ((m : ℤ) - (r : ℤ)) := by nlinarith
    omega

private lemma exists_matching {m : ℕ} (hm : 1 ≤ m) :
    let r := ⌈Real.sqrt (m : ℝ)⌉₊
    ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
        (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i) := by
  dsimp only
  set r := ⌈Real.sqrt (m : ℝ)⌉₊
  obtain ⟨_, hrm, hsq⟩ := ceil_sqrt_props hm
  intro N A hAN hA x hx
  classical
  let B : Finset ℕ := (Finset.range (⌊x + 2 * (N : ℝ)⌋₊ + 1)).filter
    (fun b => x < (b : ℝ) ∧ (b : ℝ) < x + 2 * (N : ℝ))
  have hmemB : ∀ b : ℕ, b ∈ B ↔ (b : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) := by
    intro b
    constructor
    · intro hb
      exact (Finset.mem_filter.mp hb).2
    · rintro ⟨h1, h2⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor h2.le), h1, h2⟩
  let t : ℕ → Finset ℕ := fun a => B.filter (fun b => a ∣ b)
  have hmemt : ∀ a b : ℕ, b ∈ t a ↔ (b : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) ∧ a ∣ b := by
    intro a b
    simp only [t, Finset.mem_filter, hmemB]
  let b1 : ℕ → ℕ := fun a => (⌊x / (a : ℝ)⌋₊ + 1) * a
  have hb1_bounds : ∀ a ∈ A, x < (b1 a : ℝ) ∧ (b1 a : ℝ) ≤ x + (a : ℝ) := by
    intro a ha
    have haIcc := Finset.mem_Icc.mp (hAN ha)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hdiv_nn : 0 ≤ x / (a : ℝ) := div_nonneg (by linarith) ha_pos.le
    have hlt : x / (a : ℝ) < (⌊x / (a : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : (⌊x / (a : ℝ)⌋₊ : ℝ) ≤ x / (a : ℝ) := Nat.floor_le hdiv_nn
    have hlow : x < ((⌊x / (a : ℝ)⌋₊ : ℝ) + 1) * (a : ℝ) := by
      have := mul_lt_mul_of_pos_right hlt ha_pos
      rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
    have hhigh : (⌊x / (a : ℝ)⌋₊ : ℝ) * (a : ℝ) ≤ x := by
      have := mul_le_mul_of_nonneg_right hle ha_pos.le
      rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
    have hb1_cast : (b1 a : ℝ) = ((⌊x / (a : ℝ)⌋₊ : ℝ) + 1) * (a : ℝ) := by
      simp only [b1, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hb1_cast]
    exact ⟨hlow, by linarith⟩
  have hb1_mem : ∀ a ∈ A, b1 a ∈ t a := by
    intro a ha
    have haIcc := Finset.mem_Icc.mp (hAN ha)
    have haN : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haIcc.2
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    obtain ⟨hlow, hhigh⟩ := hb1_bounds a ha
    rw [hmemt]
    exact ⟨⟨hlow, by linarith⟩, dvd_mul_left a _⟩
  have hb2_mem : ∀ a ∈ A, a ≠ N → b1 a + a ∈ t a := by
    intro a ha haN
    have haIcc := Finset.mem_Icc.mp (hAN ha)
    have ha_lt : (a : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : a < N)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    obtain ⟨hlow, hhigh⟩ := hb1_bounds a ha
    rw [hmemt]
    refine ⟨⟨?_, ?_⟩, dvd_add (dvd_mul_left a _) dvd_rfl⟩
    · push_cast
      linarith
    · push_cast
      linarith
  have hcard_bound : ∀ S ⊆ A, 2 * S.card ≤ (S.biUnion t).card * ((S.biUnion t).card - 1) + 2 := by
    intro S hSA
    set U := S.biUnion t
    set S' := S.erase N
    let f1 : ℕ → ℕ × ℕ := fun a => (b1 a, b1 a + a)
    let f2 : ℕ → ℕ × ℕ := fun a => (b1 a + a, b1 a)
    have hf1_inj : Function.Injective f1 := by
      intro a1 a2 h
      have h1 : b1 a1 = b1 a2 := congrArg Prod.fst h
      have h2 : b1 a1 + a1 = b1 a2 + a2 := congrArg Prod.snd h
      omega
    have hf2_inj : Function.Injective f2 := by
      intro a1 a2 h
      have h1 : b1 a1 + a1 = b1 a2 + a2 := congrArg Prod.fst h
      have h2 : b1 a1 = b1 a2 := congrArg Prod.snd h
      omega
    let P1 := S'.image f1
    let P2 := S'.image f2
    have hP1_sub : P1 ⊆ U.offDiag := by
      intro pq hpq
      rcases Finset.mem_image.mp hpq with ⟨a, ha, rfl⟩
      have haS : a ∈ S := Finset.mem_of_mem_erase ha
      have haNe : a ≠ N := Finset.ne_of_mem_erase ha
      have haA : a ∈ A := hSA haS
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hAN haA)).1
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_biUnion.mpr ⟨a, haS, hb1_mem a haA⟩,
        Finset.mem_biUnion.mpr ⟨a, haS, hb2_mem a haA haNe⟩, ?_⟩
      dsimp only [f1]
      omega
    have hP2_sub : P2 ⊆ U.offDiag := by
      intro pq hpq
      rcases Finset.mem_image.mp hpq with ⟨a, ha, rfl⟩
      have haS : a ∈ S := Finset.mem_of_mem_erase ha
      have haNe : a ≠ N := Finset.ne_of_mem_erase ha
      have haA : a ∈ A := hSA haS
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hAN haA)).1
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_biUnion.mpr ⟨a, haS, hb2_mem a haA haNe⟩,
        Finset.mem_biUnion.mpr ⟨a, haS, hb1_mem a haA⟩, ?_⟩
      dsimp only [f2]
      omega
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro pq hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨a2, ha2, hEq⟩
      have ha1_pos : 1 ≤ a1 := (Finset.mem_Icc.mp (hAN (hSA (Finset.mem_of_mem_erase ha1)))).1
      have ha2_pos : 1 ≤ a2 := (Finset.mem_Icc.mp (hAN (hSA (Finset.mem_of_mem_erase ha2)))).1
      have hfst : b1 a2 + a2 = b1 a1 := congrArg Prod.fst hEq
      have hsnd : b1 a2 = b1 a1 + a1 := congrArg Prod.snd hEq
      omega
    have hU_off : U.offDiag.card = U.card * (U.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hP_le : 2 * S'.card ≤ U.card * (U.card - 1) := by
      calc 2 * S'.card
          = P1.card + P2.card := by
            rw [Finset.card_image_of_injective _ hf1_inj, Finset.card_image_of_injective _ hf2_inj]
            omega
        _ = (P1 ∪ P2).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ U.offDiag.card := Finset.card_le_card (Finset.union_subset hP1_sub hP2_sub)
        _ = U.card * (U.card - 1) := hU_off
    have hS_le : S.card ≤ S'.card + 1 := by
      by_cases hN : N ∈ S
      · have hcard_er : S'.card + 1 = S.card := Finset.card_erase_add_one hN
        omega
      · rw [show S' = S from Finset.erase_eq_of_notMem hN]
        omega
    omega
  let inlEmb : ℕ ↪ ℕ ⊕ Fin (m - r) := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : Fin (m - r) ↪ ℕ ⊕ Fin (m - r) := ⟨Sum.inr, Sum.inr_injective⟩
  let Dset : Finset (ℕ ⊕ Fin (m - r)) := (Finset.univ : Finset (Fin (m - r))).map inrEmb
  let t' : {a : ℕ // a ∈ A} → Finset (ℕ ⊕ Fin (m - r)) := fun a => (t a.1).map inlEmb ∪ Dset
  have hHall : ∀ s : Finset {a : ℕ // a ∈ A}, s.card ≤ (s.biUnion t').card := by
    intro s
    by_cases hs : s.Nonempty
    · let valEmb : {a : ℕ // a ∈ A} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
      set S : Finset ℕ := s.map valEmb
      have hSA : S ⊆ A := by
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨a, _, rfl⟩
        exact a.2
      have hScard : S.card = s.card := Finset.card_map _
      have hU_nonempty : 1 ≤ (S.biUnion t).card := by
        rcases hs with ⟨a0, ha0⟩
        have ha0S : a0.1 ∈ S := Finset.mem_map.mpr ⟨a0, ha0, rfl⟩
        exact Finset.card_pos.mpr ⟨b1 a0.1, Finset.mem_biUnion.mpr ⟨a0.1, ha0S, hb1_mem a0.1 a0.2⟩⟩
      have hbiUnion_eq : s.biUnion t' = (S.biUnion t).map inlEmb ∪ Dset := by
        ext z
        cases z with
        | inl b =>
          simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map, t', Dset,
            inlEmb, inrEmb, Function.Embedding.coeFn_mk, Sum.inl.injEq, reduceCtorEq,
            and_false, exists_false, or_false, exists_eq_right, S, valEmb]
          constructor
          · rintro ⟨a, ha, hb⟩
            exact ⟨a.1, ⟨a, ha, rfl⟩, hb⟩
          · rintro ⟨_, ⟨a, ha, rfl⟩, hb⟩
            exact ⟨a, ha, hb⟩
        | inr j =>
          simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map, t', Dset,
            inlEmb, inrEmb, Function.Embedding.coeFn_mk, Sum.inr.injEq, reduceCtorEq,
            and_false, exists_false, false_or, Finset.mem_univ, true_and, exists_eq,
            iff_true]
          rcases hs with ⟨a0, ha0⟩
          exact ⟨a0, ha0, trivial⟩
      have hdisj_t' : Disjoint ((S.biUnion t).map inlEmb) Dset := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_map.mp hz1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hz2 with ⟨_, _, hEq⟩
        exact Sum.inl_ne_inr hEq.symm
      rw [hbiUnion_eq, Finset.card_union_of_disjoint hdisj_t', Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin, ← hScard]
      have hSm : S.card ≤ m := hA ▸ Finset.card_le_card hSA
      exact hall_arith hrm hsq hSm hU_nonempty (hcard_bound S hSA)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t').mp hHall
  let G : Finset {a : ℕ // a ∈ A} := Finset.univ.filter (fun y => (φ y).isLeft)
  let D : Finset {a : ℕ // a ∈ A} := Finset.univ.filter (fun y => !(φ y).isLeft)
  have hGD_card : G.card + D.card = m := by
    have hGD_disj : Disjoint G D := by
      rw [Finset.disjoint_left]
      intro y hyG hyD
      simp only [G, D, Finset.mem_filter, Finset.mem_univ, true_and] at hyG hyD
      simp [hyG] at hyD
    have hGD_union : G ∪ D = Finset.univ := by
      ext y
      simp only [G, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases (φ y).isLeft <;> simp
    rw [← Finset.card_union_of_disjoint hGD_disj, hGD_union, Finset.card_univ, Fintype.card_coe, hA]
  have hD_le : D.card ≤ m - r := by
    have hsub : D.image φ ⊆ Dset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hnotLeft : ¬ ((φ y).isLeft = true) := by
        have := (Finset.mem_filter.mp hy).2
        simpa using this
      cases hφy : φ y with
      | inl _ => simp [hφy] at hnotLeft
      | inr j => exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    calc D.card
        = (D.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ Dset.card := Finset.card_le_card hsub
      _ = m - r := by simp [Dset]
  have hrG : r ≤ G.card := by omega
  obtain ⟨G', hG'G, hG'card⟩ := Finset.exists_subset_card_eq hrG
  let e : Fin r ≃ {y : {a : ℕ // a ∈ A} // y ∈ G'} := (G'.equivFinOfCardEq hG'card).symm
  let a : Fin r → ℕ := fun i => (e i).1.1
  let b : Fin r → ℕ := fun i => match φ (e i).1 with | Sum.inl n => n | Sum.inr _ => 0
  have hφ_eq : ∀ i : Fin r, φ (e i).1 = Sum.inl (b i) := by
    intro i
    have hiG : (e i).1 ∈ G := hG'G (e i).2
    have hleft : (φ (e i).1).isLeft = true := (Finset.mem_filter.mp hiG).2
    dsimp only [b]
    cases h : φ (e i).1 with
    | inl n => rfl
    | inr j => simp [h] at hleft
  have hbt : ∀ i : Fin r, b i ∈ t (a i) := by
    intro i
    have hmem := hφ_mem (e i).1
    rw [hφ_eq i] at hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_map.mp h1 with ⟨n, hn, hEq⟩
      exact Sum.inl.inj hEq ▸ hn
    · rcases Finset.mem_map.mp h2 with ⟨_, _, hEq⟩
      exact absurd hEq Sum.inr_ne_inl
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 h
    have h1 : (e i1).1 = (e i2).1 := Subtype.ext h
    have h2 : e i1 = e i2 := Subtype.ext h1
    exact e.injective h2
  · intro i1 i2 h
    have h1 : φ (e i1).1 = φ (e i2).1 := by rw [hφ_eq i1, hφ_eq i2, h]
    have h2 : (e i1).1 = (e i2).1 := hφ_inj h1
    have h3 : e i1 = e i2 := Subtype.ext h2
    exact e.injective h3
  · intro i
    exact (e i).1.2
  · intro i
    exact ((hmemt (a i) (b i)).mp (hbt i)).1
  · intro i
    exact ((hmemt (a i) (b i)).mp (hbt i)).2

theorem erdos_650.variants.erdos_suranyi (m : ℕ) : Real.sqrt m ≤ (f m : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hm1 : 1 ≤ m := by omega
    have hr_le : ⌈Real.sqrt (m : ℝ)⌉₊ ≤ f m :=
      le_csSup (bddAbove_f_set m) (exists_matching hm1)
    calc Real.sqrt (m : ℝ)
        ≤ (⌈Real.sqrt (m : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (f m : ℝ) := by exact_mod_cast hr_le

end Erdos650

