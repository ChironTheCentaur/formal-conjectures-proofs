module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.FinCases

/-!
# Fernandes' conjecture: non-2-generation of Γ_{3⊕3}, Γ_{4⊕3}, and Γ_{4⊕4}

Standalone proofs of `conjecture_1.variants.rank_3_3`, `conjecture_1.variants.rank_4_3`,
and `conjecture_1.variants.rank_4_4` from `Arxiv.«2605.12342»`.
-/

@[expose] public section


namespace Arxiv.«2605.12342»

open Equiv.Perm

noncomputable def signDiffHom (m n : ℕ) : Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* ℤˣ :=
  (sign.comp (MonoidHom.fst _ _)) * (sign.comp (MonoidHom.snd _ _))⁻¹

noncomputable def gammaSubgroup (m n : ℕ) : Subgroup (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :=
  (signDiffHom m n).ker

/-! ### Helper lemmas for `gammaSubgroup` -/

private lemma mem_gammaSubgroup_iff {m n : ℕ} (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :
    p ∈ gammaSubgroup m n ↔ sign p.1 = sign p.2 := by
  simp only [gammaSubgroup, signDiffHom, MonoidHom.mem_ker, MonoidHom.mul_apply,
    MonoidHom.comp_apply, MonoidHom.inv_apply, mul_inv_eq_one]
  rfl

/-! ### Structure of `Equiv.Perm (Fin 3)` and `gammaSubgroup 3 3` -/

private def c3 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

private lemma c3_ne_one : c3 ≠ 1 := by decide

private lemma perm3_cases :
    ∀ σ : Equiv.Perm (Fin 3),
      σ = 1 ∨ σ = c3 ∨ σ = c3 * c3 ∨
      σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  decide

private lemma sign_c3 : sign c3 = 1 := by
  simp [c3, sign_swap (by decide : (0 : Fin 3) ≠ 1), sign_swap (by decide : (1 : Fin 3) ≠ 2)]

private lemma neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by
  intro h
  have hv : ((-1 : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) := congrArg Units.val h
  exact absurd hv (by decide)

private lemma sign_eq_one_iff_cube_eq_one (σ : Equiv.Perm (Fin 3)) :
    sign σ = 1 ↔ σ ^ 3 = 1 := by
  rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp [sign_c3]; decide
  · simp [sign_c3]; decide
  · rw [sign_swap (by decide)]
    exact ⟨fun h => absurd h neg_one_ne_one_units, fun h => absurd h (by decide)⟩
  · rw [sign_swap (by decide)]
    exact ⟨fun h => absurd h neg_one_ne_one_units, fun h => absurd h (by decide)⟩
  · rw [sign_swap (by decide)]
    exact ⟨fun h => absurd h neg_one_ne_one_units, fun h => absurd h (by decide)⟩

private lemma perm3_odd_mul_self :
    ∀ t : Equiv.Perm (Fin 3), t ^ 3 ≠ 1 → t * t = 1 := by
  decide

private lemma perm3_even_mul_odd :
    ∀ a t : Equiv.Perm (Fin 3), a ^ 3 = 1 → t ^ 3 ≠ 1 → a * t = t * (a * a) := by
  decide

private def isEven33 (g : gammaSubgroup 3 3) : Prop :=
  sign g.1.1 = 1

private lemma isEven33_snd {g : gammaSubgroup 3 3} (hg : isEven33 g) : sign g.1.2 = 1 := by
  have hmem := (mem_gammaSubgroup_iff g.1).mp g.2
  rw [← hmem]
  exact hg

private lemma sign_eq_neg_one_of_not_isEven33 {g : gammaSubgroup 3 3} (hg : ¬ isEven33 g) :
    sign g.1.1 = -1 := by
  rcases Int.units_eq_one_or (sign g.1.1) with h | h
  · exact absurd h hg
  · exact h

private lemma isEven33_one : isEven33 1 := by
  simp [isEven33]

private lemma isEven33_mul {x y : gammaSubgroup 3 3} (hx : isEven33 x) (hy : isEven33 y) :
    isEven33 (x * y) := by
  simp only [isEven33, Subgroup.coe_mul, Prod.fst_mul, map_mul]
  rw [hx, hy, mul_one]

private lemma isEven33_inv {x : gammaSubgroup 3 3} (hx : isEven33 x) :
    isEven33 x⁻¹ := by
  simp only [isEven33, Subgroup.coe_inv, Prod.fst_inv, map_inv]
  rw [hx, inv_one]

private lemma isEven33_pow {x : gammaSubgroup 3 3} (hx : isEven33 x) (n : ℕ) :
    isEven33 (x ^ n) := by
  induction n with
  | zero => simpa using isEven33_one
  | succ k ih => rw [pow_succ]; exact isEven33_mul ih hx

private lemma isEven33_mul_of_odd {x y : gammaSubgroup 3 3}
    (hx : ¬ isEven33 x) (hy : ¬ isEven33 y) : isEven33 (x * y) := by
  have hx' := sign_eq_neg_one_of_not_isEven33 hx
  have hy' := sign_eq_neg_one_of_not_isEven33 hy
  simp [isEven33, hx', hy']

private lemma not_isEven33_mul_even {t x : gammaSubgroup 3 3}
    (ht : ¬ isEven33 t) (hx : isEven33 x) : ¬ isEven33 (t * x) := by
  have ht' := sign_eq_neg_one_of_not_isEven33 ht
  intro h
  simp only [isEven33, Subgroup.coe_mul, Prod.fst_mul, map_mul] at h
  rw [ht', hx, mul_one] at h
  exact neg_one_ne_one_units h

private lemma cube_eq_one_of_isEven33 {a : gammaSubgroup 3 3} (ha : isEven33 a) :
    a ^ 3 = 1 := by
  have h1 : a.1.1 ^ 3 = 1 := (sign_eq_one_iff_cube_eq_one a.1.1).mp ha
  have h2 : a.1.2 ^ 3 = 1 := (sign_eq_one_iff_cube_eq_one a.1.2).mp (isEven33_snd ha)
  apply Subtype.ext
  exact Prod.ext h1 h2

private lemma mul_self_eq_one_of_not_isEven33 {t : gammaSubgroup 3 3} (ht : ¬ isEven33 t) :
    t * t = 1 := by
  have h1 : t.1.1 ^ 3 ≠ 1 := mt (sign_eq_one_iff_cube_eq_one t.1.1).mpr ht
  have hmem := (mem_gammaSubgroup_iff t.1).mp t.2
  have ht2 : sign t.1.2 ≠ 1 := by rwa [← hmem]
  have h2 : t.1.2 ^ 3 ≠ 1 := mt (sign_eq_one_iff_cube_eq_one t.1.2).mpr ht2
  apply Subtype.ext
  exact Prod.ext (perm3_odd_mul_self t.1.1 h1) (perm3_odd_mul_self t.1.2 h2)

private lemma even_mul_odd_eq {a t : gammaSubgroup 3 3}
    (ha : isEven33 a) (ht : ¬ isEven33 t) : a * t = t * (a * a) := by
  have ha1 : a.1.1 ^ 3 = 1 := (sign_eq_one_iff_cube_eq_one a.1.1).mp ha
  have ha2 : a.1.2 ^ 3 = 1 := (sign_eq_one_iff_cube_eq_one a.1.2).mp (isEven33_snd ha)
  have ht1 : t.1.1 ^ 3 ≠ 1 := mt (sign_eq_one_iff_cube_eq_one t.1.1).mpr ht
  have hmem := (mem_gammaSubgroup_iff t.1).mp t.2
  have ht2' : sign t.1.2 ≠ 1 := by rwa [← hmem]
  have ht2 : t.1.2 ^ 3 ≠ 1 := mt (sign_eq_one_iff_cube_eq_one t.1.2).mpr ht2'
  apply Subtype.ext
  exact Prod.ext (perm3_even_mul_odd a.1.1 t.1.1 ha1 ht1)
    (perm3_even_mul_odd a.1.2 t.1.2 ha2 ht2)

private lemma pow_mod_three {G : Type*} [Group G] {a : G} (ha : a ^ 3 = 1) (n : ℕ) :
    a ^ n = a ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, ha, one_pow, one_mul]

private lemma pow_fin3_mul {G : Type*} [Group G] {a : G} (ha : a ^ 3 = 1) (k₁ k₂ : Fin 3) :
    a ^ k₁.val * a ^ k₂.val = a ^ (k₁ + k₂).val := by
  rw [← pow_add, pow_mod_three ha]
  rfl

private lemma pow_fin3_mul_t {G : Type*} [Group G] {a t : G}
    (ha : a ^ 3 = 1) (hat : a * t = t * (a * a)) (k : Fin 3) :
    a ^ k.val * t = t * a ^ (-k).val := by
  have ha3 : a * a * a = 1 := by simpa [pow_succ, pow_zero] using ha
  fin_cases k
  · change a ^ 0 * t = t * a ^ 0
    simp
  · change a ^ 1 * t = t * a ^ 2
    simpa [pow_one, pow_two] using hat
  · change a ^ 2 * t = t * a ^ 1
    calc
      a ^ 2 * t = a * (a * t) := by rw [pow_two, mul_assoc]
      _ = a * (t * (a * a)) := by rw [hat]
      _ = (a * t) * (a * a) := by rw [mul_assoc]
      _ = (t * (a * a)) * (a * a) := by rw [hat]
      _ = t * ((a * a * a) * a) := by simp [mul_assoc]
      _ = t * a ^ 1 := by rw [ha3, one_mul, pow_one]

private def dihedralSubgroup {G : Type*} [Group G] (a t : G)
    (ha : a ^ 3 = 1) (ht : t * t = 1) (hat : a * t = t * (a * a)) : Subgroup G where
  carrier := {x | ∃ (b : Bool) (k : Fin 3), x = (if b then t else 1) * a ^ k.val}
  one_mem' := ⟨false, 0, by simp⟩
  mul_mem' := by
    rintro x y ⟨b₁, k₁, rfl⟩ ⟨b₂, k₂, rfl⟩
    cases b₂
    · refine ⟨b₁, k₁ + k₂, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_assoc, pow_fin3_mul ha]
    · refine ⟨!b₁, -k₁ + k₂, ?_⟩
      simp only [↓reduceIte]
      calc
        (if b₁ then t else 1) * a ^ k₁.val * (t * a ^ k₂.val)
            = (if b₁ then t else 1) * (a ^ k₁.val * t) * a ^ k₂.val := by simp [mul_assoc]
        _ = (if b₁ then t else 1) * (t * a ^ (-k₁).val) * a ^ k₂.val := by
              rw [pow_fin3_mul_t ha hat]
        _ = ((if b₁ then t else 1) * t) * (a ^ (-k₁).val * a ^ k₂.val) := by simp [mul_assoc]
        _ = (if !b₁ then t else 1) * a ^ (-k₁ + k₂).val := by
              rw [pow_fin3_mul ha]
              cases b₁ <;> simp [ht]
  inv_mem' := by
    rintro x ⟨b, k, rfl⟩
    cases b
    · refine ⟨false, -k, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      apply inv_eq_of_mul_eq_one_right
      have hk : (k + -k).val = 0 := by fin_cases k <;> decide
      rw [pow_fin3_mul ha, hk, pow_zero]
    · refine ⟨true, k, ?_⟩
      simp only [↓reduceIte]
      apply inv_eq_of_mul_eq_one_right
      have hk : (-k + k).val = 0 := by fin_cases k <;> decide
      calc
        t * a ^ k.val * (t * a ^ k.val)
            = t * (a ^ k.val * t) * a ^ k.val := by simp [mul_assoc]
        _ = t * (t * a ^ (-k).val) * a ^ k.val := by rw [pow_fin3_mul_t ha hat]
        _ = (t * t) * (a ^ (-k).val * a ^ k.val) := by simp [mul_assoc]
        _ = 1 := by rw [ht, one_mul, pow_fin3_mul ha, hk, pow_zero]

private def evenSubgroup33 : Subgroup (gammaSubgroup 3 3) where
  carrier := {g | isEven33 g}
  one_mem' := isEven33_one
  mul_mem' hx hy := isEven33_mul hx hy
  inv_mem' hx := isEven33_inv hx

private lemma dihedralSubgroup_ne_top (a t : gammaSubgroup 3 3)
    (ha : isEven33 a) (ht : ¬ isEven33 t) :
    dihedralSubgroup a t (cube_eq_one_of_isEven33 ha)
      (mul_self_eq_one_of_not_isEven33 ht) (even_mul_odd_eq ha ht) ≠ ⊤ := by
  intro htop
  have heven_cases : ∀ x : gammaSubgroup 3 3, isEven33 x → x = 1 ∨ x = a ∨ x = a * a := by
    intro x hx
    have hmem : x ∈ dihedralSubgroup a t (cube_eq_one_of_isEven33 ha)
        (mul_self_eq_one_of_not_isEven33 ht) (even_mul_odd_eq ha ht) := by
      rw [htop]
      trivial
    rcases hmem with ⟨b, k, hxk⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hxk
      fin_cases k
      · left; simpa using hxk
      · right; left; simpa using hxk
      · right; right; simpa [pow_two] using hxk
    · simp only [↓reduceIte] at hxk
      rw [hxk] at hx
      exact absurd hx (not_isEven33_mul_even ht (isEven33_pow ha k.val))
  let e₁ : gammaSubgroup 3 3 := ⟨(c3, 1), (mem_gammaSubgroup_iff (c3, 1)).mpr (by simp [sign_c3])⟩
  let e₂ : gammaSubgroup 3 3 := ⟨(1, c3), (mem_gammaSubgroup_iff (1, c3)).mpr (by simp [sign_c3])⟩
  let e₃ : gammaSubgroup 3 3 := ⟨(c3, c3), (mem_gammaSubgroup_iff (c3, c3)).mpr rfl⟩
  have h1 : e₁ = a ∨ e₁ = a * a := by
    rcases heven_cases e₁ (by simp [e₁, isEven33, sign_c3]) with h | h | h
    · exact absurd (congrArg (fun g : gammaSubgroup 3 3 => g.1.1) h) c3_ne_one
    · exact Or.inl h
    · exact Or.inr h
  have h2 : e₂ = a ∨ e₂ = a * a := by
    rcases heven_cases e₂ (by simp [e₂, isEven33]) with h | h | h
    · exact absurd (congrArg (fun g : gammaSubgroup 3 3 => g.1.2) h) c3_ne_one
    · exact Or.inl h
    · exact Or.inr h
  have h3 : e₃ = a ∨ e₃ = a * a := by
    rcases heven_cases e₃ (by simp [e₃, isEven33, sign_c3]) with h | h | h
    · exact absurd (congrArg (fun g : gammaSubgroup 3 3 => g.1.1) h) c3_ne_one
    · exact Or.inl h
    · exact Or.inr h
  have h12 : e₁ ≠ e₂ := fun h => c3_ne_one (congrArg (fun g : gammaSubgroup 3 3 => g.1.1) h)
  have h13 : e₁ ≠ e₃ := fun h => c3_ne_one (congrArg (fun g : gammaSubgroup 3 3 => g.1.2) h).symm
  have h23 : e₂ ≠ e₃ := fun h => c3_ne_one (congrArg (fun g : gammaSubgroup 3 3 => g.1.1) h).symm
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h13 (h1.trans h3.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)

theorem conjecture_1.variants.rank_3_3 :
    ∀ h₁ h₂ : gammaSubgroup 3 3, Subgroup.closure {h₁, h₂} ≠ ⊤ := by
  intro h₁ h₂ htop
  by_cases he1 : isEven33 h₁
  · by_cases he2 : isEven33 h₂
    · have hle : Subgroup.closure {h₁, h₂} ≤ evenSubgroup33 := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact he1
        · exact he2
      have hswap_mem : ((Equiv.swap (0 : Fin 3) 1, Equiv.swap (0 : Fin 3) 1) :
          Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ∈ gammaSubgroup 3 3 :=
        (mem_gammaSubgroup_iff _).mpr rfl
      have hswap_even : isEven33 ⟨_, hswap_mem⟩ := hle (by rw [htop]; trivial)
      change sign (Equiv.swap (0 : Fin 3) 1) = 1 at hswap_even
      rw [sign_swap (by decide)] at hswap_even
      exact neg_one_ne_one_units hswap_even
    · let H := dihedralSubgroup h₁ h₂ (cube_eq_one_of_isEven33 he1)
        (mul_self_eq_one_of_not_isEven33 he2) (even_mul_odd_eq he1 he2)
      have hle : Subgroup.closure {h₁, h₂} ≤ H := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact ⟨false, 1, by simp⟩
        · exact ⟨true, 0, by simp⟩
      rw [htop] at hle
      exact dihedralSubgroup_ne_top h₁ h₂ he1 he2 (top_unique hle)
  · by_cases he2 : isEven33 h₂
    · let H := dihedralSubgroup h₂ h₁ (cube_eq_one_of_isEven33 he2)
        (mul_self_eq_one_of_not_isEven33 he1) (even_mul_odd_eq he2 he1)
      have hle : Subgroup.closure {h₁, h₂} ≤ H := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact ⟨true, 0, by simp⟩
        · exact ⟨false, 1, by simp⟩
      rw [htop] at hle
      exact dihedralSubgroup_ne_top h₂ h₁ he2 he1 (top_unique hle)
    · have ha : isEven33 (h₂ * h₁) := isEven33_mul_of_odd he2 he1
      have ht2 : h₂ * h₂ = 1 := mul_self_eq_one_of_not_isEven33 he2
      let H := dihedralSubgroup (h₂ * h₁) h₂ (cube_eq_one_of_isEven33 ha)
        ht2 (even_mul_odd_eq ha he2)
      have hle : Subgroup.closure {h₁, h₂} ≤ H := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · refine ⟨true, 1, ?_⟩
          simp only [↓reduceIte, Fin.val_one, pow_one, ← mul_assoc, ht2, one_mul]
        · exact ⟨true, 0, by simp⟩
      rw [htop] at hle
      exact dihedralSubgroup_ne_top (h₂ * h₁) h₂ ha he2 (top_unique hle)

/-! ### The sign-preserving surjection `S₄ →* S₃` -/

private def pairIndex (a b : Fin 4) : Fin 3 :=
  match a.val ^^^ b.val with
  | 1 => 0
  | 2 => 1
  | _ => 2

private lemma pairIndex_zero_succ (i : Fin 3) : pairIndex 0 i.succ = i := by
  fin_cases i <;> decide

private lemma pairIndex_symm : ∀ a b : Fin 4, pairIndex a b = pairIndex b a := by
  decide

private lemma pairIndex_compl_bool :
    ∀ a b c d : Fin 4,
      (a != b && a != c && a != d && b != c && b != d && c != d) = true →
      pairIndex a b = pairIndex c d := by
  decide

private lemma pairIndex_compl (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    pairIndex a b = pairIndex c d :=
  pairIndex_compl_bool a b c d (by simp [hab, hac, had, hbc, hbd, hcd])

private lemma pairIndex_eq_cases :
    ∀ a b c d : Fin 4,
      a ≠ b → c ≠ d → pairIndex a b = pairIndex c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
  decide

private def toFun43 (σ : Equiv.Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  pairIndex (σ 0) (σ i.succ)

private lemma toFun43_one (i : Fin 3) : toFun43 1 i = i :=
  pairIndex_zero_succ i

private lemma toFun43_mul (σ τ : Equiv.Perm (Fin 4)) (i : Fin 3) :
    toFun43 (σ * τ) i = toFun43 σ (toFun43 τ i) := by
  set j : Fin 3 := toFun43 τ i
  have hab : τ 0 ≠ τ i.succ := fun h => (Fin.succ_ne_zero i).symm (τ.injective h)
  have hcd : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
  have hpi : pairIndex (τ 0) (τ i.succ) = pairIndex 0 j.succ := by
    rw [pairIndex_zero_succ]
    rfl
  change pairIndex (σ (τ 0)) (σ (τ i.succ)) = pairIndex (σ 0) (σ j.succ)
  rcases pairIndex_eq_cases (τ 0) (τ i.succ) 0 j.succ hab hcd hpi with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h1, h2]
  · rw [h1, h2, pairIndex_symm]
  · exact pairIndex_compl _ _ _ _
      (fun h => hab (σ.injective h))
      (fun h => h1 (σ.injective h))
      (fun h => h2 (σ.injective h))
      (fun h => h3 (σ.injective h))
      (fun h => h4 (σ.injective h))
      (fun h => hcd (σ.injective h))

private def pi43Equiv (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 3) where
  toFun := toFun43 σ
  invFun := toFun43 σ⁻¹
  left_inv i := by rw [← toFun43_mul, inv_mul_cancel, toFun43_one]
  right_inv i := by rw [← toFun43_mul, mul_inv_cancel, toFun43_one]

private def pi43 : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun := pi43Equiv
  map_one' := Equiv.ext fun i => toFun43_one i
  map_mul' σ τ := Equiv.ext fun i => toFun43_mul σ τ i

private lemma pi43_swap_isSwap :
    ∀ a b : Fin 4, a ≠ b → ∃ u v : Fin 3, u ≠ v ∧ pi43 (Equiv.swap a b) = Equiv.swap u v := by
  decide

private lemma sign_pi43 (σ : Equiv.Perm (Fin 4)) : sign (pi43 σ) = sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rcases pi43_swap_isSwap x y hxy with ⟨u, v, huv, hswap⟩
    rw [map_mul, map_mul, map_mul, hswap, sign_swap huv, sign_swap hxy, ih]

private lemma pi43_swap_in_range :
    ∀ u v : Fin 3, u ≠ v → ∃ σ : Equiv.Perm (Fin 4), pi43 σ = Equiv.swap u v := by
  intro u v huv
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact ⟨Equiv.swap 0 3, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide⟩
  · exact ⟨Equiv.swap 0 3, by decide⟩
  · exact absurd rfl huv
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exact absurd rfl huv

private lemma pi43_surjective : Function.Surjective pi43 := by
  intro τ
  induction τ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, map_one pi43⟩
  | swap_mul f u v huv ih =>
    rcases pi43_swap_in_range u v huv with ⟨σ₁, hσ₁⟩
    rcases ih with ⟨σ₂, hσ₂⟩
    exact ⟨σ₁ * σ₂, by rw [map_mul, hσ₁, hσ₂]⟩

/-! ### Lifting sign-preserving surjections to `gammaSubgroup` -/

private noncomputable def gammaMap {m₁ n₁ m₂ n₂ : ℕ}
    (f : Equiv.Perm (Fin m₁) →* Equiv.Perm (Fin m₂))
    (g : Equiv.Perm (Fin n₁) →* Equiv.Perm (Fin n₂))
    (hf : ∀ σ, sign (f σ) = sign σ)
    (hg : ∀ τ, sign (g τ) = sign τ) :
    gammaSubgroup m₁ n₁ →* gammaSubgroup m₂ n₂ where
  toFun x :=
    ⟨(f x.1.1, g x.1.2), (mem_gammaSubgroup_iff _).mpr <| by
      rw [hf, hg]
      exact (mem_gammaSubgroup_iff x.1).mp x.2⟩
  map_one' := by
    apply Subtype.ext
    exact Prod.ext (map_one f) (map_one g)
  map_mul' x y := by
    apply Subtype.ext
    exact Prod.ext (map_mul f x.1.1 y.1.1) (map_mul g x.1.2 y.1.2)

private lemma gammaMap_surjective {m₁ n₁ m₂ n₂ : ℕ}
    (f : Equiv.Perm (Fin m₁) →* Equiv.Perm (Fin m₂))
    (g : Equiv.Perm (Fin n₁) →* Equiv.Perm (Fin n₂))
    (hf : ∀ σ, sign (f σ) = sign σ)
    (hg : ∀ τ, sign (g τ) = sign τ)
    (hf_surj : Function.Surjective f)
    (hg_surj : Function.Surjective g) :
    Function.Surjective (gammaMap f g hf hg) := by
  rintro ⟨⟨σ₂, τ₂⟩, hmem⟩
  rcases hf_surj σ₂ with ⟨σ₁, rfl⟩
  rcases hg_surj τ₂ with ⟨τ₁, rfl⟩
  have hmem₁ : (σ₁, τ₁) ∈ gammaSubgroup m₁ n₁ := by
    rw [mem_gammaSubgroup_iff]
    rw [mem_gammaSubgroup_iff, hf, hg] at hmem
    exact hmem
  exact ⟨⟨(σ₁, τ₁), hmem₁⟩, rfl⟩

private lemma not_two_generated_of_surjective {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hφ : Function.Surjective φ)
    (hH : ∀ y₁ y₂ : H, Subgroup.closure {y₁, y₂} ≠ ⊤) :
    ∀ x₁ x₂ : G, Subgroup.closure {x₁, x₂} ≠ ⊤ := by
  intro x₁ x₂ htop
  apply hH (φ x₁) (φ x₂)
  have hle : Subgroup.closure {x₁, x₂} ≤ (Subgroup.closure {φ x₁, φ x₂}).comap φ := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  rw [Subgroup.eq_top_iff']
  intro y
  rcases hφ y with ⟨x, rfl⟩
  exact hle (by rw [htop]; trivial)

theorem conjecture_1.variants.rank_4_3 :
    ∀ h₁ h₂ : gammaSubgroup 4 3, Subgroup.closure {h₁, h₂} ≠ ⊤ :=
  not_two_generated_of_surjective
    (gammaMap pi43 (MonoidHom.id _) sign_pi43 (fun _ => rfl))
    (gammaMap_surjective pi43 (MonoidHom.id _) sign_pi43 (fun _ => rfl)
      pi43_surjective Function.surjective_id)
    conjecture_1.variants.rank_3_3

theorem conjecture_1.variants.rank_4_4 :
    ∀ h₁ h₂ : gammaSubgroup 4 4, Subgroup.closure {h₁, h₂} ≠ ⊤ :=
  not_two_generated_of_surjective
    (gammaMap pi43 pi43 sign_pi43 sign_pi43)
    (gammaMap_surjective pi43 pi43 sign_pi43 sign_pi43 pi43_surjective pi43_surjective)
    conjecture_1.variants.rank_3_3

end Arxiv.«2605.12342»
