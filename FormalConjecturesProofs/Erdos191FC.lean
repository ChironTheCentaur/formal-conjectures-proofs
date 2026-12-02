module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Filter

namespace Erdos191

/-! ### Erdős (1947) Ramsey counting lemma -/

private abbrev Pairs (N : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard 2

private lemma card_badSet (N : ℕ) (S : Finset (Fin N)) (b : Bool) :
    2 ^ (S.card.choose 2) *
      (Finset.univ.filter (fun f : Pairs N → Bool => ∀ e : Pairs N, e.1 ⊆ S → f e = b)).card =
    2 ^ (Pairs N).card := by
  classical
  let A : Finset (Pairs N) := Finset.univ.filter (fun e : Pairs N => e.1 ⊆ S)
  let B : Finset (Pairs N) := Finset.univ \ A
  have hAimg : A.image Subtype.val = S.powersetCard 2 := by
    ext s
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Subtype.exists]
    constructor
    · rintro ⟨t, ht, hsub, rfl⟩
      exact ⟨hsub, ht.2⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨s, ⟨Finset.subset_univ _, hcard⟩, hsub, rfl⟩
  have hAcard : A.card = S.card.choose 2 := by
    rw [← Finset.card_image_of_injective A Subtype.val_injective, hAimg, Finset.card_powersetCard]
  have hAle : A.card ≤ (Pairs N).card := by
    simpa [Fintype.card_coe] using Finset.card_le_univ A
  let bad : Finset (Pairs N → Bool) :=
    Finset.univ.filter (fun f : Pairs N → Bool => ∀ e : Pairs N, e.1 ⊆ S → f e = b)
  let eEquiv : {f : Pairs N → Bool // f ∈ bad} ≃ (B → Bool) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g =>
        ⟨fun x => if h : x ∈ B then g ⟨x, h⟩ else b, by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx
          have hxA : x ∈ A := by simp [A, hx]
          have hxB : x ∉ B := by simp [B, hxA]
          simp [hxB]⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext x
        by_cases hxB : x ∈ B
        · simp [hxB]
        · have hxA : x ∈ A := by
            by_contra hxA
            exact hxB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩)
          have hsub : x.1 ⊆ S := (Finset.mem_filter.mp hxA).2
          have hf := (Finset.mem_filter.mp f.2).2 x hsub
          simp [hxB, hf]
      right_inv := fun g => by
        funext x
        simp [x.2] }
  have hbadCard : bad.card = 2 ^ ((Pairs N).card - A.card) := by
    have h1 : bad.card = Fintype.card {f : Pairs N → Bool // f ∈ bad} := (Fintype.card_coe bad).symm
    rw [h1, Fintype.card_congr eEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    congr 1
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe]
  change 2 ^ (S.card.choose 2) * bad.card = 2 ^ (Pairs N).card
  rw [← hAcard, hbadCard, ← pow_add, Nat.add_sub_of_le hAle]

private lemma exists_ramsey_coloring (N r : ℕ) (hbound : 2 * N.choose r < 2 ^ (r.choose 2)) :
    ∃ f : Pairs N → Bool,
      ∀ S : Finset (Fin N), S.card = r → ∀ b : Bool,
        ∃ e : Pairs N, e.1 ⊆ S ∧ f e ≠ b := by
  classical
  let bad : Finset (Fin N) → Bool → Finset (Pairs N → Bool) := fun S b =>
    Finset.univ.filter (fun f : Pairs N → Bool => ∀ e : Pairs N, e.1 ⊆ S → f e = b)
  let allBad : Finset (Pairs N → Bool) :=
    ((Finset.univ : Finset (Fin N)).powersetCard r).biUnion (fun S => bad S true ∪ bad S false)
  have hmul_le : 2 ^ (r.choose 2) * allBad.card ≤ (2 * N.choose r) * 2 ^ (Pairs N).card := by
    calc 2 ^ (r.choose 2) * allBad.card
        ≤ 2 ^ (r.choose 2) *
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
              (bad S true ∪ bad S false).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ ≤ 2 ^ (r.choose 2) *
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
              ((bad S true).card + (bad S false).card) := by
          apply Nat.mul_le_mul_left
          exact Finset.sum_le_sum fun S _ => Finset.card_union_le _ _
      _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
            (2 ^ (r.choose 2) * (bad S true).card + 2 ^ (r.choose 2) * (bad S false).card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by rw [mul_add]
      _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
            (2 ^ (Pairs N).card + 2 ^ (Pairs N).card) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hcard : S.card = r := (Finset.mem_powersetCard.mp hS).2
          rw [← hcard, card_badSet N S true, card_badSet N S false]
      _ = ((Finset.univ : Finset (Fin N)).powersetCard r).card *
            (2 ^ (Pairs N).card + 2 ^ (Pairs N).card) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * N.choose r) * 2 ^ (Pairs N).card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          ring
  have hmul_lt : 2 ^ (r.choose 2) * allBad.card < 2 ^ (r.choose 2) * 2 ^ (Pairs N).card :=
    lt_of_le_of_lt hmul_le (Nat.mul_lt_mul_of_pos_right hbound (by positivity))
  have hlt : allBad.card < (Finset.univ : Finset (Pairs N → Bool)).card := by
    have hlt' : allBad.card < 2 ^ (Pairs N).card := Nat.lt_of_mul_lt_mul_left hmul_lt
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hlt'
  have hex : ∃ f : Pairs N → Bool, f ∉ allBad := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Pairs N → Bool)) ⊆ allBad := fun f _ => h f
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, fun S hS b => ?_⟩
  have hSm : S ∈ (Finset.univ : Finset (Fin N)).powersetCard r :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
  have hnotbad : f ∉ bad S b := by
    intro hfb
    apply hf
    refine Finset.mem_biUnion.mpr ⟨S, hSm, ?_⟩
    cases b
    · exact Finset.mem_union_right _ hfb
    · exact Finset.mem_union_left _ hfb
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnotbad
  obtain ⟨e, heS, hne⟩ := hnotbad
  exact ⟨e, heS, hne⟩

private lemma choose_le_pow (N r : ℕ) : N.choose r ≤ N ^ r := by
  calc N.choose r
      ≤ N.choose r * r.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
    _ = N.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    _ ≤ N ^ r := Nat.descFactorial_le_pow N r

private lemma ramsey_bound (k : ℕ) :
    2 * (2 ^ (2 ^ (k + 1))).choose (8 * 2 ^ k) < 2 ^ ((8 * 2 ^ k).choose 2) := by
  set m := 2 ^ (k + 1) with hm_def
  set r := 8 * 2 ^ k with hr_def
  have hm : 2 ≤ m := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hm_def, pow_succ]
    omega
  have hr : r = 4 * m := by
    rw [hr_def, hm_def, pow_succ]
    ring
  have hch : r.choose 2 = 2 * m * (4 * m - 1) := by
    rw [Nat.choose_two_right, hr]
    have hmul : 4 * m * (4 * m - 1) = 2 * (2 * m * (4 * m - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have hexp : 1 + m * r < r.choose 2 := by
    rw [hch, hr]
    set t := 4 * m - 1
    have ht : t + 1 = 4 * m := by omega
    nlinarith
  calc 2 * (2 ^ m).choose r
      ≤ 2 * (2 ^ m) ^ r := Nat.mul_le_mul_left 2 (choose_le_pow (2 ^ m) r)
    _ = 2 ^ (1 + m * r) := by rw [← pow_mul, pow_add, pow_one]
    _ < 2 ^ (r.choose 2) := Nat.pow_lt_pow_right (by omega) hexp

/-! ### Double-exponential blocks and logarithm bounds -/

private def blockIdx (x : ℕ) : ℕ := Nat.log 2 (Nat.log 2 x)

private lemma two_pow_two_pow_blockIdx_le {x : ℕ} (hx : 2 ≤ x) :
    2 ^ (2 ^ blockIdx x) ≤ x := by
  have hlog : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by omega) (by simpa using hx)
  have h1 : 2 ^ blockIdx x ≤ Nat.log 2 x := Nat.pow_log_le_self 2 (by omega)
  calc 2 ^ (2 ^ blockIdx x)
      ≤ 2 ^ (Nat.log 2 x) := Nat.pow_le_pow_right (by omega) h1
    _ ≤ x := Nat.pow_log_le_self 2 (by omega)

private lemma lt_two_pow_two_pow_blockIdx_succ (x : ℕ) :
    x < 2 ^ (2 ^ (blockIdx x + 1)) := by
  have h1 : Nat.log 2 x < 2 ^ (blockIdx x + 1) := Nat.lt_pow_succ_log_self (by omega) _
  calc x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by omega) x
    _ ≤ 2 ^ (2 ^ (blockIdx x + 1)) := Nat.pow_le_pow_right (by omega) h1

private lemma blockIdx_le_self (x : ℕ) : blockIdx x ≤ x :=
  (Nat.log_le_self 2 _).trans (Nat.log_le_self 2 x)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private lemma inv_log_le_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    1 / Real.log (x : ℝ) ≤ 1 / ((2 : ℝ) ^ blockIdx x * Real.log 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := lt_of_lt_of_le (by norm_num) half_le_log_two
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ blockIdx x) := by positivity
  have hle : (2 : ℝ) ^ (2 ^ blockIdx x) ≤ (x : ℝ) := by
    exact_mod_cast two_pow_two_pow_blockIdx_le hx
  have hlog_le : (2 : ℝ) ^ blockIdx x * Real.log 2 ≤ Real.log (x : ℝ) := by
    calc (2 : ℝ) ^ blockIdx x * Real.log 2
        = ((2 ^ blockIdx x : ℕ) : ℝ) * Real.log 2 := by push_cast; rfl
      _ = Real.log ((2 : ℝ) ^ (2 ^ blockIdx x)) := (Real.log_pow 2 (2 ^ blockIdx x)).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log hpow_pos hle
  exact one_div_le_one_div_of_le (by positivity) hlog_le

private lemma geom_half_sum_lt (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k < 2 := by
  have h : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ m := by positivity
  linarith

/-! ### Rödl 3-coloring and main theorem -/

private noncomputable def ramseyColoring (k : ℕ) :
    Pairs (2 ^ (2 ^ (k + 1))) → Bool :=
  Classical.choose (exists_ramsey_coloring (2 ^ (2 ^ (k + 1))) (8 * 2 ^ k) (ramsey_bound k))

private lemma ramseyColoring_spec (k : ℕ) (S : Finset (Fin (2 ^ (2 ^ (k + 1)))))
    (hS : S.card = 8 * 2 ^ k) (b : Bool) :
    ∃ e : Pairs (2 ^ (2 ^ (k + 1))), e.1 ⊆ S ∧ ramseyColoring k e ≠ b :=
  Classical.choose_spec (exists_ramsey_coloring (2 ^ (2 ^ (k + 1))) (8 * 2 ^ k) (ramsey_bound k))
    S hS b

private noncomputable def edgeColor (k x y : ℕ) : Bool :=
  if hx : x < 2 ^ (2 ^ (k + 1)) then
    if hy : y < 2 ^ (2 ^ (k + 1)) then
      if hne : x ≠ y then
        ramseyColoring k
          ⟨{⟨x, hx⟩, ⟨y, hy⟩},
            Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, Finset.card_pair (fun h => hne (Fin.mk.inj h))⟩⟩
      else false
    else false
  else false

private lemma edgeColor_symm (k x y : ℕ) : edgeColor k x y = edgeColor k y x := by
  unfold edgeColor
  by_cases hx : x < 2 ^ (2 ^ (k + 1))
  · by_cases hy : y < 2 ^ (2 ^ (k + 1))
    · by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp only [hx, hy, hxy, hyx, ne_eq, not_false_eq_true, ↓reduceDIte]
        congr 1
        exact Subtype.ext (Finset.pair_comm _ _)
    · simp [hx, hy]
  · simp [hx]

private noncomputable def colorNat (x y : ℕ) : Fin 3 :=
  if blockIdx x = blockIdx y then
    if edgeColor (blockIdx x) x y then 1 else 2
  else 0

private lemma colorNat_symm (x y : ℕ) : colorNat x y = colorNat y x := by
  unfold colorNat
  by_cases h : blockIdx x = blockIdx y
  · simp only [h, ↓reduceIte, edgeColor_symm]
  · simp only [h, Ne.symm h, ↓reduceIte]

private lemma within_block_sum_lt {n : ℕ} {X : Finset (Finset.Icc 2 n)} (b : Bool)
    (hmono : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → colorNat (x : ℕ) (y : ℕ) = if b then 1 else 2) :
    ∑ x ∈ X, 1 / Real.log (x : ℕ) < 20 := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlog2_pos : (0 : ℝ) < Real.log 2 := lt_of_lt_of_le (by norm_num) hlog2_ge
  have hinv_log2 : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  by_cases hX : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX
    set k := blockIdx (x₀ : ℕ)
    have hsame : ∀ x ∈ X, blockIdx (x : ℕ) = k := by
      intro x hx
      by_cases hxx₀ : x = x₀
      · subst hxx₀; rfl
      · have hc := hmono x hx x₀ hx₀ hxx₀
        unfold colorNat at hc
        by_contra hne
        change blockIdx (x : ℕ) ≠ blockIdx (x₀ : ℕ) at hne
        simp only [hne, ↓reduceIte] at hc
        cases b <;> exact absurd hc (by decide)
    have hcard_lt : X.card < 8 * 2 ^ k := by
      by_contra hge
      push Not at hge
      obtain ⟨S, hSX, hScard⟩ := Finset.exists_subset_card_eq hge
      have hlt_N : ∀ x ∈ S, (x : ℕ) < 2 ^ (2 ^ (k + 1)) := fun x hx => by
        have hblk : blockIdx (x : ℕ) = k := hsame x (hSX hx)
        simpa [hblk] using lt_two_pow_two_pow_blockIdx_succ (x : ℕ)
      let f : {x : Finset.Icc 2 n // x ∈ S} → Fin (2 ^ (2 ^ (k + 1))) :=
        fun x => ⟨(x.1 : ℕ), hlt_N x.1 x.2⟩
      have hfinj : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact Fin.mk.inj hab
      let S' : Finset (Fin (2 ^ (2 ^ (k + 1)))) := S.attach.image f
      have hS'card : S'.card = 8 * 2 ^ k := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach, hScard]
      obtain ⟨e, hesub, hecol⟩ := ramseyColoring_spec k S' hS'card b
      have hecard : e.1.card = 2 := (Finset.mem_powersetCard.mp e.2).2
      obtain ⟨u, v, huv, heuv⟩ := Finset.card_eq_two.mp hecard
      have huS' : u ∈ S' := hesub (heuv ▸ Finset.mem_insert_self u {v})
      have hvS' : v ∈ S' := hesub (heuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      obtain ⟨⟨x, hxS⟩, _, hxu⟩ := Finset.mem_image.mp huS'
      obtain ⟨⟨y, hyS⟩, _, hyv⟩ := Finset.mem_image.mp hvS'
      have hxy : x ≠ y := by
        intro h
        apply huv
        rw [← hxu, ← hyv]
        simp [f, h]
      have hxy_nat : (x : ℕ) ≠ (y : ℕ) := fun h => hxy (Subtype.ext h)
      have hc := hmono x (hSX hxS) y (hSX hyS) hxy
      have hbx : blockIdx (x : ℕ) = k := hsame x (hSX hxS)
      have hby : blockIdx (y : ℕ) = k := hsame y (hSX hyS)
      unfold colorNat at hc
      simp only [hbx, hby, ↓reduceIte] at hc
      have hedge : edgeColor k (x : ℕ) (y : ℕ) = b := by
        cases h : edgeColor k (x : ℕ) (y : ℕ) <;> cases b <;> simp [h] at hc ⊢
      have hlt_x : (x : ℕ) < 2 ^ (2 ^ (k + 1)) := hlt_N x hxS
      have hlt_y : (y : ℕ) < 2 ^ (2 ^ (k + 1)) := hlt_N y hyS
      have heq_e : (⟨{⟨(x : ℕ), hlt_x⟩, ⟨(y : ℕ), hlt_y⟩},
          Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Finset.card_pair (fun h => hxy_nat (Fin.mk.inj h))⟩⟩ :
          Pairs (2 ^ (2 ^ (k + 1)))) = e := by
        apply Subtype.ext
        rw [heuv]
        change ({f ⟨x, hxS⟩, f ⟨y, hyS⟩} : Finset _) = {u, v}
        rw [hxu, hyv]
      unfold edgeColor at hedge
      simp only [hlt_x, hlt_y, hxy_nat, ne_eq, not_false_eq_true, ↓reduceDIte] at hedge
      rw [heq_e] at hedge
      exact hecol hedge
    calc ∑ x ∈ X, 1 / Real.log (x : ℕ)
        ≤ ∑ _x ∈ X, 1 / ((2 : ℝ) ^ k * Real.log 2) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx2 : 2 ≤ (x : ℕ) := (Finset.mem_Icc.mp x.2).1
          have hblk := hsame x hx
          simpa [hblk] using inv_log_le_of_two_le hx2
      _ = (X.card : ℝ) * (1 / ((2 : ℝ) ^ k * Real.log 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < (8 * (2 : ℝ) ^ k) * (1 / ((2 : ℝ) ^ k * Real.log 2)) := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact_mod_cast hcard_lt
      _ = 8 * (1 / Real.log 2) := by
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp
      _ ≤ 20 := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    norm_num

theorem erdos_191.variants.three_colours : ∃ C : ℝ, ∀ n : ℕ,
    ∃ c : Sym2 (Finset.Icc 2 n) → Fin 3, ∀ X : Finset (Finset.Icc 2 n),
      (∃ i : Fin 3, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c s(x, y) = i) →
        ∑ x ∈ X, 1 / Real.log (x : ℕ) < C := by
  refine ⟨20, fun n => ⟨Sym2.lift ⟨fun x y => colorNat (x : ℕ) (y : ℕ),
    fun x y => colorNat_symm (x : ℕ) (y : ℕ)⟩, ?_⟩⟩
  intro X ⟨i, hmono⟩
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlog2_pos : (0 : ℝ) < Real.log 2 := lt_of_lt_of_le (by norm_num) hlog2_ge
  have hinv_log2 : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  have hmono' : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → colorNat (x : ℕ) (y : ℕ) = i := by
    intro x hx y hy hxy
    simpa [Sym2.lift_mk] using hmono x hx y hy hxy
  fin_cases i
  · have hinj : Set.InjOn (fun x : Finset.Icc 2 n => blockIdx (x : ℕ)) X := by
      intro x hx y hy hblk
      by_contra hxy
      have hc := hmono' x hx y hy hxy
      unfold colorNat at hc
      simp only [hblk, ↓reduceIte] at hc
      split_ifs at hc <;> exact absurd hc (by decide)
    have hsub : X.image (fun x : Finset.Icc 2 n => blockIdx (x : ℕ)) ⊆ Finset.range (n + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
      have hxn : (x : ℕ) ≤ n := (Finset.mem_Icc.mp x.2).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((blockIdx_le_self _).trans hxn))
    calc ∑ x ∈ X, 1 / Real.log (x : ℕ)
        ≤ ∑ x ∈ X, (1 / Real.log 2) * (1 / 2 : ℝ) ^ blockIdx (x : ℕ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hx2 : 2 ≤ (x : ℕ) := (Finset.mem_Icc.mp x.2).1
          calc 1 / Real.log ((x : ℕ) : ℝ)
              ≤ 1 / ((2 : ℝ) ^ blockIdx (x : ℕ) * Real.log 2) := inv_log_le_of_two_le hx2
            _ = (1 / Real.log 2) * (1 / 2 : ℝ) ^ blockIdx (x : ℕ) := by
                rw [one_div_pow]
                field_simp
      _ = (1 / Real.log 2) * ∑ x ∈ X, (1 / 2 : ℝ) ^ blockIdx (x : ℕ) := by
          rw [Finset.mul_sum]
      _ = (1 / Real.log 2) *
            ∑ k ∈ X.image (fun x : Finset.Icc 2 n => blockIdx (x : ℕ)), (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_image hinj]
      _ ≤ (1 / Real.log 2) * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ < (1 / Real.log 2) * 2 :=
          mul_lt_mul_of_pos_left (geom_half_sum_lt (n + 1)) (by positivity)
      _ ≤ 20 := by linarith
  · exact within_block_sum_lt true hmono'
  · exact within_block_sum_lt false hmono'

end Erdos191
