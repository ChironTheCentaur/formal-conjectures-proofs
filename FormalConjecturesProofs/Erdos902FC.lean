module

public import Mathlib

@[expose] public section

namespace Digraph

def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

open Filter Asymptotics

namespace Erdos902

def HasPropertyS {V : Type*} (G : Digraph V) (n : ℕ) : Prop :=
  ∀ E : Finset V, E.card = n → ∃ x ∉ E, ∀ e ∈ E, G.Adj x e

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}

/-! ### Part 1: Finite Probabilistic Existence Criterion -/

private abbrev Pairs (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

private abbrev Tourn (m : ℕ) := Pairs m → Bool

private def toDigraph {m : ℕ} (t : Tourn m) : Digraph (Fin m) where
  Adj u v :=
    if h : u < v then t ⟨(u, v), h⟩ = true
    else if h' : v < u then t ⟨(v, u), h'⟩ = false
    else False

private instance instDecidableToDigraph {m : ℕ} (t : Tourn m) :
    DecidableRel (toDigraph t).Adj := fun u v => by
  unfold toDigraph
  dsimp only
  infer_instance

private lemma toDigraph_isTournament {m : ℕ} (t : Tourn m) : (toDigraph t).IsTournament := by
  refine ⟨fun v => by simp [toDigraph], fun u v huv => ?_⟩
  rcases lt_or_gt_of_ne huv with h | h
  · have h' : ¬ v < u := not_lt_of_gt h
    simp only [toDigraph, h, h', ↓reduceDIte]
    cases t ⟨(u, v), h⟩ <;> simp
  · have h' : ¬ u < v := not_lt_of_gt h
    simp only [toDigraph, h, h', ↓reduceDIte]
    cases t ⟨(v, u), h⟩ <;> simp

private def isCross {m : ℕ} (E : Finset (Fin m)) (p : Pairs m) : Prop :=
  p.1.1 ∈ E ↔ p.1.2 ∉ E

private instance instDecidableIsCross {m : ℕ} (E : Finset (Fin m)) :
    DecidablePred (isCross E) := fun p => by
  unfold isCross
  infer_instance

private def crossEquiv {m : ℕ} (E : Finset (Fin m)) :
    ({x : Fin m // x ∉ E} × {e : Fin m // e ∈ E}) ≃ {p : Pairs m // isCross E p} where
  toFun xe :=
    if h : xe.1.1 < xe.2.1 then
      ⟨⟨(xe.1.1, xe.2.1), h⟩, by
        simp only [isCross]
        exact ⟨fun hx => absurd hx xe.1.2, fun hne => absurd xe.2.2 hne⟩⟩
    else
      have hlt : xe.2.1 < xe.1.1 :=
        lt_of_le_of_ne (not_lt.mp h) (fun heq => xe.1.2 (heq ▸ xe.2.2))
      ⟨⟨(xe.2.1, xe.1.1), hlt⟩,
        by
          simp only [isCross]
          exact ⟨fun _ => xe.1.2, fun _ => xe.2.2⟩⟩
  invFun p :=
    if hu : p.1.1.1 ∈ E then
      ⟨⟨p.1.1.2, p.2.mp hu⟩, ⟨p.1.1.1, hu⟩⟩
    else
      ⟨⟨p.1.1.1, hu⟩, ⟨p.1.1.2, not_not.mp (fun hv => hu (p.2.mpr hv))⟩⟩
  left_inv := by
    rintro ⟨⟨x, hx⟩, ⟨e, he⟩⟩
    by_cases h : x < e
    · simp [h, hx]
    · simp [h, he]
  right_inv := by
    rintro ⟨⟨⟨u, v⟩, huv⟩, hp⟩
    by_cases hu : u ∈ E
    · have hvu : ¬ v < u := not_lt_of_gt huv
      simp [hu, hvu]
    · simp [hu, huv]

private def boolNotEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private def tournEquiv {m : ℕ} (E : Finset (Fin m)) :
    Tourn m ≃
      ({x : Fin m // x ∉ E} → {e : Fin m // e ∈ E} → Bool) ×
      ({p : Pairs m // ¬ isCross E p} → Bool) :=
  (Equiv.arrowCongr (Equiv.sumCompl (isCross E)).symm (Equiv.refl Bool)).trans <|
  (Equiv.sumArrowEquivProdArrow _ _ Bool).trans <|
  Equiv.prodCongr
    ((Equiv.arrowCongr (crossEquiv E).symm (Equiv.refl Bool)).trans <|
      (Equiv.curry _ _ _).trans <|
      Equiv.piCongrRight fun x => Equiv.piCongrRight fun e =>
        if x.1 < e.1 then Equiv.refl Bool else boolNotEquiv)
    (Equiv.refl _)

private lemma tournEquiv_fst_iff {m : ℕ} (E : Finset (Fin m)) (t : Tourn m)
    (x : {x : Fin m // x ∉ E}) (e : {e : Fin m // e ∈ E}) :
    (tournEquiv E t).1 x e = true ↔ (toDigraph t).Adj x.1 e.1 := by
  have hval : (tournEquiv E t).1 x e =
      (if x.1 < e.1 then Equiv.refl Bool else boolNotEquiv) (t (crossEquiv E (x, e)).1) := rfl
  rw [hval]
  by_cases h : x.1 < e.1
  · simp only [h, ↓reduceIte, ↓reduceDIte, Equiv.refl_apply, crossEquiv, Equiv.coe_fn_mk,
      toDigraph]
  · have h' : e.1 < x.1 := lt_of_le_of_ne (not_lt.mp h) (fun heq => x.2 (heq ▸ e.2))
    simp only [h, h', ↓reduceIte, ↓reduceDIte, boolNotEquiv, Equiv.coe_fn_mk, crossEquiv,
      toDigraph]
    cases t ⟨(e.1, x.1), h'⟩ <;> simp

private def badTourn {m : ℕ} (E : Finset (Fin m)) : Finset (Tourn m) :=
  Finset.univ.filter (fun t : Tourn m => ¬ ∃ x ∉ E, ∀ e ∈ E, (toDigraph t).Adj x e)

private lemma card_badTourn_real {m n : ℕ} (E : Finset (Fin m)) (hE : E.card = n) :
    ((badTourn E).card : ℝ) = (Fintype.card (Tourn m) : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) := by
  have hmem : ∀ t : Tourn m,
      (¬ ∃ x ∉ E, ∀ e ∈ E, (toDigraph t).Adj x e) ↔
        ∀ x : {x : Fin m // x ∉ E}, (tournEquiv E t).1 x ≠ (fun _ => true) := by
    intro t
    constructor
    · intro h x hxeq
      apply h
      refine ⟨x.1, x.2, fun e he => ?_⟩
      rw [← tournEquiv_fst_iff E t x ⟨e, he⟩]
      exact congrFun hxeq ⟨e, he⟩
    · rintro h ⟨x, hx, hdom⟩
      apply h ⟨x, hx⟩
      funext e
      exact (tournEquiv_fst_iff E t ⟨x, hx⟩ e).mpr (hdom e.1 e.2)
  have hEquivSub :
      {t : Tourn m // ¬ ∃ x ∉ E, ∀ e ∈ E, (toDigraph t).Adj x e} ≃
        {pair : ({x : Fin m // x ∉ E} → {e : Fin m // e ∈ E} → Bool) ×
          ({p : Pairs m // ¬ isCross E p} → Bool) //
          ∀ x : {x : Fin m // x ∉ E}, pair.1 x ≠ fun _ => true} :=
    Equiv.subtypeEquiv (tournEquiv E) hmem
  have hEquivBad :
      {t : Tourn m // ¬ ∃ x ∉ E, ∀ e ∈ E, (toDigraph t).Adj x e} ≃
        ({x : Fin m // x ∉ E} → {v : ({e : Fin m // e ∈ E} → Bool) // v ≠ fun _ => true}) ×
        ({p : Pairs m // ¬ isCross E p} → Bool) :=
    hEquivSub.trans
      { toFun := fun ⟨(g, r), hg⟩ => (fun x => ⟨g x, hg x⟩, r)
        invFun := fun (g', r) => ⟨(fun x => (g' x).1, r), fun x => (g' x).2⟩
        left_inv := fun ⟨(_, _), _⟩ => rfl
        right_inv := fun (_, _) => rfl }
  have hcardE : Fintype.card {e : Fin m // e ∈ E} = n := by
    rw [Fintype.card_coe, hE]
  have hcardEc : Fintype.card {x : Fin m // x ∉ E} = m - n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcardE]
  have hcardNe :
      Fintype.card {v : ({e : Fin m // e ∈ E} → Bool) // v ≠ fun _ => true} = 2 ^ n - 1 := by
    have hfilt :
        (Finset.univ.filter (fun v : {e : Fin m // e ∈ E} → Bool => v ≠ fun _ => true)) =
          Finset.univ.erase (fun _ => true) := by
      ext v
      simp
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcardE]
  have hcardBadNat :
      (badTourn E).card =
        (2 ^ n - 1) ^ (m - n) * Fintype.card ({p : Pairs m // ¬ isCross E p} → Bool) := by
    rw [badTourn, ← Fintype.card_subtype]
    rw [Fintype.card_congr hEquivBad, Fintype.card_prod, Fintype.card_fun, hcardNe, hcardEc]
  have hcardAllNat :
      Fintype.card (Tourn m) =
        (2 ^ n) ^ (m - n) * Fintype.card ({p : Pairs m // ¬ isCross E p} → Bool) := by
    rw [Fintype.card_congr (tournEquiv E), Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, hcardE, hcardEc]
  have hnatEq :
      (badTourn E).card * (2 ^ n) ^ (m - n) = Fintype.card (Tourn m) * (2 ^ n - 1) ^ (m - n) := by
    rw [hcardBadNat, hcardAllNat]
    ring
  have hpowPos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (m - n) := by positivity
  have hsub : ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 - (2 : ℝ)⁻¹ ^ n := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
      div_self (by positivity), one_div, inv_pow]
  have hrealEq :
      ((badTourn E).card : ℝ) * ((2 : ℝ) ^ n) ^ (m - n) =
        (Fintype.card (Tourn m) : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) ^ (m - n) := by
    exact_mod_cast hnatEq
  rw [← hsub, div_pow, mul_div_assoc', eq_div_iff hpowPos.ne']
  exact hrealEq

private lemma exists_tournament_of_prob_lt_one {n m : ℕ}
    (hprob : (m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) < 1) :
    ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n := by
  by_contra hno
  push Not at hno
  let subs : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard n
  have hcover : (Finset.univ : Finset (Tourn m)) ⊆ subs.biUnion badTourn := by
    intro t _
    have hnotS : ¬ HasPropertyS (toDigraph t) n := hno (toDigraph t) (toDigraph_isTournament t)
    unfold HasPropertyS at hnotS
    push Not at hnotS
    rcases hnotS with ⟨E, hEcard, hEbad⟩
    refine Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hEcard⟩, ?_⟩
    simp only [badTourn, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨x, hx, hdom⟩
    rcases hEbad x hx with ⟨e, he, hnotadj⟩
    exact hnotadj (hdom e he)
  have hcardLe : Fintype.card (Tourn m) ≤ ∑ E ∈ subs, (badTourn E).card := by
    calc Fintype.card (Tourn m)
        = (Finset.univ : Finset (Tourn m)).card := rfl
      _ ≤ (subs.biUnion badTourn).card := Finset.card_le_card hcover
      _ ≤ ∑ E ∈ subs, (badTourn E).card := Finset.card_biUnion_le
  have hcardLeReal :
      (Fintype.card (Tourn m) : ℝ) ≤ ∑ E ∈ subs, ((badTourn E).card : ℝ) := by
    exact_mod_cast hcardLe
  have hsumEq :
      ∑ E ∈ subs, ((badTourn E).card : ℝ) =
        (Fintype.card (Tourn m) : ℝ) * ((m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n)) := by
    have hterm : ∀ E ∈ subs,
        ((badTourn E).card : ℝ) =
          (Fintype.card (Tourn m) : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) := by
      intro E hE
      exact card_badTourn_real E (Finset.mem_powersetCard.mp hE).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    dsimp only [subs]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcardPos : (0 : ℝ) < (Fintype.card (Tourn m) : ℝ) := by
    have : Nonempty (Tourn m) := ⟨fun _ => false⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hlt :
      (Fintype.card (Tourn m) : ℝ) * ((m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n)) <
        (Fintype.card (Tourn m) : ℝ) := by
    calc (Fintype.card (Tourn m) : ℝ) * ((m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n))
        < (Fintype.card (Tourn m) : ℝ) * 1 := mul_lt_mul_of_pos_left hprob hcardPos
      _ = (Fintype.card (Tourn m) : ℝ) := mul_one _
  linarith

/-! ### Part 2: Nonemptiness of the `sInf` set for all `n` -/

private lemma choose_le_pow_self (m n : ℕ) : m.choose n ≤ m ^ n := by
  calc m.choose n
      ≤ n.factorial * m.choose n := Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
    _ = m.descFactorial n := (Nat.descFactorial_eq_factorial_mul_choose m n).symm
    _ ≤ m ^ n := Nat.descFactorial_le_pow m n

private lemma validSet_nonempty (n : ℕ) :
    {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}.Nonempty := by
  let x : ℝ := (2 : ℝ)⁻¹ ^ n
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 := by
    have : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
    exact pow_le_one₀ (by positivity) this
  let C : ℝ := (2 : ℝ) ^ n * ((n + 1).factorial : ℝ) / x ^ (n + 1)
  have hC_nonneg : 0 ≤ C := by positivity
  let k : ℕ := max n (⌊C⌋₊ + 1)
  have hkn : n ≤ k := le_max_left _ _
  have hk_gt : C < (k : ℝ) := by
    calc C < (⌊C⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one C
      _ = ((⌊C⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (k : ℝ) := by exact_mod_cast le_max_right n (⌊C⌋₊ + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt hC_nonneg hk_gt
  let m : ℕ := k + n
  refine ⟨m, Nat.le_add_left n k, exists_tournament_of_prob_lt_one ?_⟩
  have hmn : m - n = k := Nat.add_sub_cancel k n
  rw [hmn]
  have hchoose : (m.choose n : ℝ) ≤ (2 : ℝ) ^ n * (k : ℝ) ^ n := by
    have h1 : (m.choose n : ℝ) ≤ (m : ℝ) ^ n := by exact_mod_cast choose_le_pow_self m n
    have h2 : (m : ℝ) ≤ 2 * (k : ℝ) := by
      have : m ≤ 2 * k := by omega
      exact_mod_cast this
    calc (m.choose n : ℝ)
        ≤ (m : ℝ) ^ n := h1
      _ ≤ (2 * (k : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) h2 n
      _ = (2 : ℝ) ^ n * (k : ℝ) ^ n := mul_pow _ _ _
  have hpow : (1 - x) ^ k ≤ ((n + 1).factorial : ℝ) / ((k : ℝ) * x) ^ (n + 1) := by
    have h1mx_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx_le
    have h1mx_le : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x)
      linarith
    have hexp_le : (1 - x) ^ k ≤ Real.exp (-((k : ℝ) * x)) := by
      calc (1 - x) ^ k
          ≤ (Real.exp (-x)) ^ k := pow_le_pow_left₀ h1mx_nonneg h1mx_le k
        _ = Real.exp ((k : ℝ) * (-x)) := (Real.exp_nat_mul (-x) k).symm
        _ = Real.exp (-((k : ℝ) * x)) := by ring_nf
    have hfact_le : ((k : ℝ) * x) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
        Real.exp ((k : ℝ) * x) :=
      Real.pow_div_factorial_le_exp ((k : ℝ) * x) (by positivity) (n + 1)
    have hkx_pos : 0 < ((k : ℝ) * x) ^ (n + 1) := by positivity
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc (1 - x) ^ k
        ≤ Real.exp (-((k : ℝ) * x)) := hexp_le
      _ = (Real.exp ((k : ℝ) * x))⁻¹ := Real.exp_neg _
      _ ≤ (((k : ℝ) * x) ^ (n + 1) / ((n + 1).factorial : ℝ))⁻¹ :=
          inv_anti₀ (div_pos hkx_pos hfac_pos) hfact_le
      _ = ((n + 1).factorial : ℝ) / ((k : ℝ) * x) ^ (n + 1) := inv_div _ _
  calc (m.choose n : ℝ) * (1 - x) ^ k
      ≤ ((2 : ℝ) ^ n * (k : ℝ) ^ n) * (((n + 1).factorial : ℝ) / ((k : ℝ) * x) ^ (n + 1)) :=
        mul_le_mul hchoose hpow (pow_nonneg (sub_nonneg.mpr hx_le) k) (by positivity)
    _ = C / (k : ℝ) := by
        dsimp only [C]
        rw [mul_pow, pow_succ]
        field_simp
    _ < 1 := (div_lt_one hk_pos).mpr hk_gt

/-! ### Part 3: Lower bound `2 ^ (n + 1) - 1 ≤ f n` -/

private lemma erdos_lower_aux (n : ℕ) : 2 ^ (n + 1) - 1 ≤ f n := by
  induction n with
  | zero =>
    refine le_csInf (validSet_nonempty 0) ?_
    rintro m ⟨_, G, _, hS⟩
    rcases hS ∅ Finset.card_empty with ⟨x, _, _⟩
    have := x.isLt
    omega
  | succ n ih =>
    classical
    refine le_csInf (validSet_nonempty (n + 1)) ?_
    rintro m ⟨hnm, G, hT, hS⟩
    have hm_pos : 0 < m := by omega
    let inNbr : Fin m → Finset (Fin m) := fun v => Finset.univ.filter (fun u => G.Adj u v)
    let outNbr : Fin m → Finset (Fin m) := fun v => Finset.univ.filter (fun u => G.Adj v u)
    let inDeg : Fin m → ℕ := fun v => (inNbr v).card
    let outDeg : Fin m → ℕ := fun v => (outNbr v).card
    have hinout : ∀ v : Fin m, inDeg v + outDeg v = m - 1 := by
      intro v
      have hdisj : Disjoint (inNbr v) (outNbr v) := by
        rw [Finset.disjoint_left]
        intro u huin huout
        simp only [inNbr, outNbr, Finset.mem_filter, Finset.mem_univ, true_and] at huin huout
        by_cases huv : u = v
        · subst huv; exact hT.1 u huin
        · exact (hT.2 u v huv).mp huin huout
      have hunion : inNbr v ∪ outNbr v = Finset.univ.erase v := by
        ext u
        simp only [inNbr, outNbr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, and_true]
        constructor
        · rintro (h | h) rfl
          · exact hT.1 u h
          · exact hT.1 u h
        · intro huv
          by_cases h : G.Adj u v
          · exact Or.inl h
          · exact Or.inr ((hT.2 v u (Ne.symm huv)).mpr h)
      dsimp only [inDeg, outDeg]
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hsumEq : ∑ v : Fin m, inDeg v = ∑ v : Fin m, outDeg v := by
      have h1 : ∀ v : Fin m, inDeg v = ∑ u : Fin m, if G.Adj u v then 1 else 0 := by
        intro v
        dsimp only [inDeg, inNbr]
        exact Finset.card_filter _ _
      have h2 : ∀ u : Fin m, outDeg u = ∑ v : Fin m, if G.Adj u v then 1 else 0 := by
        intro u
        dsimp only [outDeg, outNbr]
        exact Finset.card_filter _ _
      simp_rw [h1, h2]
      exact Finset.sum_comm
    have htwoSum : 2 * ∑ v : Fin m, inDeg v = m * (m - 1) := by
      have hsumAdd : ∑ v : Fin m, inDeg v + ∑ v : Fin m, outDeg v = m * (m - 1) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ v : Fin m, (inDeg v + outDeg v)
            = ∑ _v : Fin m, (m - 1) := Finset.sum_congr rfl (fun v _ => hinout v)
          _ = m * (m - 1) := by simp
      omega
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    rcases Finset.exists_min_image Finset.univ inDeg huniv_ne with ⟨v₀, _, hv₀min⟩
    have hminSum : m * inDeg v₀ ≤ ∑ v : Fin m, inDeg v := by
      calc m * inDeg v₀
          = ∑ _v : Fin m, inDeg v₀ := by simp
        _ ≤ ∑ v : Fin m, inDeg v := Finset.sum_le_sum (fun v _ => hv₀min v (Finset.mem_univ v))
    have hdegBound : 2 * inDeg v₀ + 1 ≤ m := by
      have hmul : m * (2 * inDeg v₀) ≤ m * (m - 1) := by linarith
      have hle : 2 * inDeg v₀ ≤ m - 1 := Nat.le_of_mul_le_mul_left hmul hm_pos
      omega
    let S : Finset (Fin m) := inNbr v₀
    let d : ℕ := S.card
    have hv₀_not_S : v₀ ∉ S := by
      simp only [S, inNbr, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hT.1 v₀
    have hnd : n ≤ d := by
      by_contra hlt
      push Not at hlt
      let T : Finset (Fin m) := insert v₀ S
      have hTcard : T.card ≤ n + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_not_S]
        omega
      have hcardUniv : n + 1 ≤ Fintype.card (Fin m) := by
        simpa using hnm
      rcases Finset.exists_superset_card_eq hTcard hcardUniv with ⟨E, hTE, hEcard⟩
      rcases hS E hEcard with ⟨x, hxE, hdom⟩
      have hxv₀ : G.Adj x v₀ := hdom v₀ (hTE (Finset.mem_insert_self v₀ S))
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv₀⟩
      exact hxE (hTE (Finset.mem_insert_of_mem hxS))
    have hcardSubtype : Fintype.card {u : Fin m // u ∈ S} = d := Fintype.card_coe S
    let e : Fin d ≃ {u : Fin m // u ∈ S} := (Fintype.equivFinOfCardEq hcardSubtype).symm
    let G' : Digraph (Fin d) := ⟨fun a b => G.Adj (e a).1 (e b).1⟩
    have hG'T : G'.IsTournament := by
      refine ⟨fun a => hT.1 (e a).1, fun a b hab => ?_⟩
      have hne : (e a).1 ≠ (e b).1 := fun h => hab (e.injective (Subtype.ext h))
      exact hT.2 (e a).1 (e b).1 hne
    have hG'S : HasPropertyS G' n := by
      intro E' hE'card
      let Esub : Finset (Fin m) := E'.image (fun a => (e a).1)
      have hinj : Function.Injective (fun a : Fin d => (e a).1) :=
        Subtype.val_injective.comp e.injective
      have hEsub_card : Esub.card = n := by
        rw [Finset.card_image_of_injective E' hinj, hE'card]
      have hv₀_not_Esub : v₀ ∉ Esub := by
        intro hv₀mem
        rcases Finset.mem_image.mp hv₀mem with ⟨a, _, ha⟩
        exact hv₀_not_S (ha ▸ (e a).2)
      let E : Finset (Fin m) := insert v₀ Esub
      have hEcard : E.card = n + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_not_Esub, hEsub_card]
      rcases hS E hEcard with ⟨x, hxE, hdom⟩
      have hxS : x ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdom v₀ (Finset.mem_insert_self v₀ Esub)⟩
      let a : Fin d := e.symm ⟨x, hxS⟩
      have ha_val : (e a).1 = x := by simp [a]
      refine ⟨a, ?_, ?_⟩
      · intro haE'
        have hxEsub : x ∈ Esub := ha_val ▸ Finset.mem_image_of_mem (fun b => (e b).1) haE'
        exact hxE (Finset.mem_insert_of_mem hxEsub)
      · intro b hbE'
        show G.Adj (e a).1 (e b).1
        rw [ha_val]
        exact hdom (e b).1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun c => (e c).1) hbE'))
    have hfnd : f n ≤ d := Nat.sInf_le ⟨hnd, G', hG'T, hG'S⟩
    have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    change 2 * d + 1 ≤ m at hdegBound
    omega

/-! ### Part 4: `f 2 = 7` -/

private def paley7 : Digraph (Fin 7) where
  Adj a b := (b - a = 1) ∨ (b - a = 2) ∨ (b - a = 4)

private instance instDecidablePaley7 : DecidableRel paley7.Adj := fun a b => by
  unfold paley7
  dsimp only
  infer_instance

private lemma paley7_isTournament : paley7.IsTournament := by
  unfold Digraph.IsTournament
  decide

private lemma paley7_dom2 :
    ∀ a b : Fin 7, a ≠ b → ∃ x : Fin 7, x ≠ a ∧ x ≠ b ∧ paley7.Adj x a ∧ paley7.Adj x b := by
  decide

theorem erdos_902.variants.f_two : f 2 = 7 := by
  apply le_antisymm
  · refine Nat.sInf_le ⟨by omega, paley7, paley7_isTournament, ?_⟩
    intro E hE
    rcases Finset.card_eq_two.mp hE with ⟨a, b, hab, rfl⟩
    rcases paley7_dom2 a b hab with ⟨x, hxa, hxb, hdoma, hdomb⟩
    refine ⟨x, ?_, ?_⟩
    · simp [hxa, hxb]
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hdoma
      · exact hdomb
  · simpa using erdos_lower_aux 2

theorem erdos_902.variants.erdos_lower (n : ℕ) : 2 ^ (n + 1) - 1 ≤ f n :=
  erdos_lower_aux n

/-! ### Part 5: Asymptotic upper bound -/

theorem erdos_902.variants.erdos_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (Real.log 2 + ε) * n ^ 2 * 2 ^ n := by
  intro ε hε
  let c : ℝ := Real.log 2 + ε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := add_pos hlog2_pos hε
  let B : ℝ := max 1 ((5 + |Real.log c|) / ε)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_ge_div : (5 + |Real.log c|) / ε ≤ B := le_max_right _ _
  let N : ℕ := max 1 (max ⌈2 / c⌉₊ ⌈B ^ 2⌉₊)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_c : 2 / c ≤ (n : ℝ) := by
    have : ⌈2 / c⌉₊ ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr this)
  have hn_B2 : B ^ 2 ≤ (n : ℝ) := by
    have : ⌈B ^ 2⌉₊ ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr this)
  let X : ℝ := c * (n : ℝ) ^ 2 * (2 : ℝ) ^ n
  have hX_nonneg : 0 ≤ X := by positivity
  let m : ℕ := ⌊X⌋₊
  have hm_le_X : (m : ℝ) ≤ X := Nat.floor_le hX_nonneg
  have hX_sub1_lt_m : X - 1 < (m : ℝ) := Nat.sub_one_lt_floor X
  have hcn_ge2 : 2 ≤ c * (n : ℝ) := by
    linarith [(div_le_iff₀ hc_pos).mp hn_c]
  have h2pow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
  have hX_ge : (n : ℝ) + 1 ≤ X := by
    have h1 : 4 * (n : ℝ) ≤ X := by
      calc 4 * (n : ℝ)
          = 2 * (n : ℝ) * 2 := by ring
        _ ≤ (c * (n : ℝ)) * (n : ℝ) * (2 : ℝ) ^ n := by
            have hstep1 : 2 * (n : ℝ) ≤ (c * (n : ℝ)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hcn_ge2 (le_of_lt hn_pos)
            exact mul_le_mul hstep1 h2pow_ge2 (by norm_num) (by positivity)
        _ = X := by dsimp only [X]; ring
    linarith
  have hn_lt_m_real : (n : ℝ) < (m : ℝ) := by linarith
  have hnm : n ≤ m := Nat.le_of_lt (Nat.cast_lt.mp hn_lt_m_real)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans hn_pos hn_lt_m_real
  -- Compare n * log m with (m - n) * 2⁻¹^n
  let s : ℝ := Real.sqrt (n : ℝ)
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hs_ge_B : B ≤ s := Real.le_sqrt_of_sq_le hn_B2
  have hs_ge1 : 1 ≤ s := le_trans hB_ge1 hs_ge_B
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * s := by
    have h1 : Real.log (n : ℝ) = 2 * Real.log s := by
      rw [← hs_sq, Real.log_pow]
      norm_num
    have h2 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hlogm_le : Real.log (m : ℝ) ≤
      Real.log c + 2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by
    have hX_pos : 0 < X := by positivity
    calc Real.log (m : ℝ)
        ≤ Real.log X := Real.log_le_log hm_pos hm_le_X
      _ = Real.log (c * (n : ℝ) ^ 2) + Real.log ((2 : ℝ) ^ n) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log c + Real.log ((n : ℝ) ^ 2) + Real.log ((2 : ℝ) ^ n) := by
          rw [Real.log_mul hc_pos.ne' (by positivity)]
      _ = Real.log c + 2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by
          rw [Real.log_pow, Real.log_pow]
          norm_num
  have hpoly_le : 2 * (n : ℝ) * Real.log (n : ℝ) + Real.log c * (n : ℝ) + 1 ≤
      ε * (n : ℝ) ^ 2 := by
    have hs2_le_s3 : s ^ 2 ≤ s ^ 3 := by
      nlinarith [sq_nonneg s]
    have h1_le_s3 : 1 ≤ s ^ 3 := by
      nlinarith [sq_nonneg s]
    have hεs : 5 + |Real.log c| ≤ ε * s := by
      linarith [(div_le_iff₀ hε).mp (le_trans hB_ge_div hs_ge_B)]
    have hlogc_le : Real.log c ≤ |Real.log c| := le_abs_self _
    calc 2 * (n : ℝ) * Real.log (n : ℝ) + Real.log c * (n : ℝ) + 1
        ≤ 2 * (n : ℝ) * (2 * s) + |Real.log c| * (n : ℝ) + 1 := by
          have hterm1 : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) * (2 * s) :=
            mul_le_mul_of_nonneg_left hlogn_le (by positivity)
          have hterm2 : Real.log c * (n : ℝ) ≤ |Real.log c| * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hlogc_le (le_of_lt hn_pos)
          linarith
      _ = 4 * s ^ 3 + |Real.log c| * s ^ 2 + 1 := by
          rw [← hs_sq]; ring
      _ ≤ 4 * s ^ 3 + |Real.log c| * s ^ 3 + 1 * s ^ 3 := by
          have hmid : |Real.log c| * s ^ 2 ≤ |Real.log c| * s ^ 3 :=
            mul_le_mul_of_nonneg_left hs2_le_s3 (abs_nonneg _)
          linarith
      _ = (5 + |Real.log c|) * s ^ 3 := by ring
      _ ≤ (ε * s) * s ^ 3 := mul_le_mul_of_nonneg_right hεs (by positivity)
      _ = ε * s ^ 4 := by ring
      _ = ε * (n : ℝ) ^ 2 := by
          have hs4 : s ^ 4 = (n : ℝ) ^ 2 := by
            calc s ^ 4 = (s ^ 2) ^ 2 := by ring
              _ = (n : ℝ) ^ 2 := by rw [hs_sq]
          rw [hs4]
  have hn1_le_2pow : ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
    have hnat : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have hreal : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hnat
    calc ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n
        ≤ (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n := mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hexp_lt : (n : ℝ) * Real.log (m : ℝ) < ((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    have hLHS : (n : ℝ) * Real.log (m : ℝ) ≤ c * (n : ℝ) ^ 2 - 1 := by
      have h1 : (n : ℝ) * Real.log (m : ℝ) ≤
          Real.log 2 * (n : ℝ) ^ 2 + (2 * (n : ℝ) * Real.log (n : ℝ) + Real.log c * (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlogm_le (le_of_lt hn_pos)
        linarith
      dsimp only [c]
      linarith
    have hRHS : c * (n : ℝ) ^ 2 - 1 < ((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n := by
      have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm
      rw [hcast]
      have h1 : X - ((n : ℝ) + 1) < (m : ℝ) - (n : ℝ) := by linarith
      have h2 : (X - ((n : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ n < ((m : ℝ) - (n : ℝ)) * (2 : ℝ)⁻¹ ^ n :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      have hX_mul : X * (2 : ℝ)⁻¹ ^ n = c * (n : ℝ) ^ 2 := by
        dsimp only [X]
        rw [mul_assoc, ← mul_pow]
        norm_num
      linarith [h2, hX_mul, hn1_le_2pow]
    exact lt_of_le_of_lt hLHS hRHS
  have hprob : (m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) < 1 := by
    have h1 : (m.choose n : ℝ) ≤ Real.exp ((n : ℝ) * Real.log (m : ℝ)) := by
      calc (m.choose n : ℝ)
          ≤ (m : ℝ) ^ n := by exact_mod_cast choose_le_pow_self m n
        _ = (Real.exp (Real.log (m : ℝ))) ^ n := by rw [Real.exp_log hm_pos]
        _ = Real.exp ((n : ℝ) * Real.log (m : ℝ)) := (Real.exp_nat_mul _ _).symm
    have hx_le : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h2 : (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n) ≤
        Real.exp (-(((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n)) := by
      have hstep : 1 - (2 : ℝ)⁻¹ ^ n ≤ Real.exp (-((2 : ℝ)⁻¹ ^ n)) := by
        have := Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ n))
        linarith
      calc (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n)
          ≤ (Real.exp (-((2 : ℝ)⁻¹ ^ n))) ^ (m - n) :=
            pow_le_pow_left₀ (sub_nonneg.mpr hx_le) hstep (m - n)
        _ = Real.exp (((m - n : ℕ) : ℝ) * (-((2 : ℝ)⁻¹ ^ n))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n)) := by ring_nf
    calc (m.choose n : ℝ) * (1 - (2 : ℝ)⁻¹ ^ n) ^ (m - n)
        ≤ Real.exp ((n : ℝ) * Real.log (m : ℝ)) *
            Real.exp (-(((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n)) :=
          mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr hx_le) _) (by positivity)
      _ = Real.exp ((n : ℝ) * Real.log (m : ℝ) - ((m - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
          rw [← Real.exp_add]; ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hfn_le_m : f n ≤ m := Nat.sInf_le ⟨hnm, exists_tournament_of_prob_lt_one hprob⟩
  exact le_trans (Nat.cast_le.mpr hfn_le_m) hm_le_X

end Erdos902
