/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

namespace Mathoverflow486451

section SemiringConstruction

/-- Parameters `(j, k, n)` for nonzero elements of the counterexample semiring `S`. -/
private structure Elem where
  j : ℕ
  k : ℕ
  n : ℕ
deriving DecidableEq

/-- Carrier `{0} ∪ ℕ³` modeled as `Option Elem`. -/
private abbrev S := Option Elem

/-- The monotone map `ℕ → ℕ` associated to `(j, k)`: `0` on `m ≤ j`, `m - j + k` on `m > j`. -/
private def mapOf (j k : ℕ) (m : ℕ) : ℕ :=
  if m ≤ j then 0 else m - j + k

private lemma mapOf_mono (j k : ℕ) : Monotone (mapOf j k) := by
  intro a b hab
  unfold mapOf
  split_ifs <;> omega

private lemma mapOf_inj {j₁ k₁ j₂ k₂ : ℕ} (h : mapOf j₁ k₁ = mapOf j₂ k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  have h1 := congrFun h j₁
  have h2 := congrFun h j₂
  unfold mapOf at h1 h2
  have hj : j₁ = j₂ := by
    split_ifs at h1 h2 <;> omega
  subst hj
  have hk := congrFun h (j₁ + 1)
  unfold mapOf at hk
  split_ifs at hk <;> omega

private def addElem (a b : Elem) : Elem :=
  ⟨max a.j b.j, min (a.k + (max a.j b.j - a.j)) (b.k + (max a.j b.j - b.j)), a.n + b.n⟩

private def mulElem (a b : Elem) : Elem :=
  ⟨b.j + (a.j - b.k), a.k + (b.k - a.j), a.n * b.n⟩

private lemma mapOf_addElem (a b : Elem) (m : ℕ) :
    mapOf (addElem a b).j (addElem a b).k m = min (mapOf a.j a.k m) (mapOf b.j b.k m) := by
  unfold mapOf addElem
  dsimp only
  split_ifs <;> omega

private lemma mapOf_mulElem (a b : Elem) (m : ℕ) :
    mapOf (mulElem a b).j (mulElem a b).k m = mapOf a.j a.k (mapOf b.j b.k m) := by
  unfold mapOf mulElem
  dsimp only
  split_ifs <;> omega

private lemma elem_eq_of_mapOf {a b : Elem}
    (hm : ∀ m, mapOf a.j a.k m = mapOf b.j b.k m) (hn : a.n = b.n) : a = b := by
  have ⟨hj, hk⟩ := mapOf_inj (funext hm)
  cases a; cases b
  simp_all

private lemma addElem_comm (a b : Elem) : addElem a b = addElem b a := by
  apply elem_eq_of_mapOf
  · intro m
    rw [mapOf_addElem, mapOf_addElem, min_comm]
  · simp [addElem, Nat.add_comm]

private lemma addElem_assoc (a b c : Elem) :
    addElem (addElem a b) c = addElem a (addElem b c) := by
  apply elem_eq_of_mapOf
  · intro m
    simp [mapOf_addElem, min_assoc]
  · simp [addElem, Nat.add_assoc]

private lemma mulElem_assoc (a b c : Elem) :
    mulElem (mulElem a b) c = mulElem a (mulElem b c) := by
  apply elem_eq_of_mapOf
  · intro m
    simp [mapOf_mulElem]
  · simp [mulElem, Nat.mul_assoc]

private lemma mulElem_one (a : Elem) : mulElem a ⟨0, 0, 1⟩ = a := by
  cases a
  simp [mulElem]

private lemma one_mulElem (a : Elem) : mulElem ⟨0, 0, 1⟩ a = a := by
  cases a
  simp [mulElem]

private lemma left_distrib_elem (a b c : Elem) :
    mulElem a (addElem b c) = addElem (mulElem a b) (mulElem a c) := by
  apply elem_eq_of_mapOf
  · intro m
    rw [mapOf_mulElem, mapOf_addElem, mapOf_addElem, mapOf_mulElem, mapOf_mulElem]
    exact (mapOf_mono a.j a.k).map_min
  · simp [mulElem, addElem, Nat.mul_add]

private lemma right_distrib_elem (a b c : Elem) :
    mulElem (addElem a b) c = addElem (mulElem a c) (mulElem b c) := by
  apply elem_eq_of_mapOf
  · intro m
    simp [mapOf_mulElem, mapOf_addElem]
  · simp [mulElem, addElem, Nat.add_mul]

private def sZero : S := none
private def sOne : S := some ⟨0, 0, 1⟩

private def sAdd : S → S → S
  | none, y => y
  | x, none => x
  | some a, some b => some (addElem a b)

private def sMul : S → S → S
  | none, _ => none
  | _, none => none
  | some a, some b => some (mulElem a b)

@[instance_reducible]
private def sSemiring : Semiring S where
  zero := sZero
  one := sOne
  add := sAdd
  mul := sMul
  nsmul := @nsmulRec S ⟨sZero⟩ ⟨sAdd⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  npow := @npowRec S ⟨sOne⟩ ⟨sMul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  add_assoc := by
    rintro (_ | a) (_ | b) (_ | c)
    all_goals first | rfl | exact congrArg some (addElem_assoc a b c)
  zero_add := by
    rintro (_ | a) <;> rfl
  add_zero := by
    rintro (_ | a) <;> rfl
  add_comm := by
    rintro (_ | a) (_ | b)
    all_goals first | rfl | exact congrArg some (addElem_comm a b)
  mul_assoc := by
    rintro (_ | a) (_ | b) (_ | c)
    all_goals first | rfl | exact congrArg some (mulElem_assoc a b c)
  zero_mul := by
    rintro (_ | a) <;> rfl
  mul_zero := by
    rintro (_ | a) <;> rfl
  one_mul := by
    rintro (_ | a)
    · rfl
    · exact congrArg some (one_mulElem a)
  mul_one := by
    rintro (_ | a)
    · rfl
    · exact congrArg some (mulElem_one a)
  left_distrib := by
    rintro (_ | a) (_ | b) (_ | c)
    all_goals first | rfl | exact congrArg some (left_distrib_elem a b c)
  right_distrib := by
    rintro (_ | a) (_ | b) (_ | c)
    all_goals first | rfl | exact congrArg some (right_distrib_elem a b c)

attribute [local instance] sSemiring

private lemma isLeftUnit_iff (x : S) :
    (∃ r : S, r * x = 1) ↔ ∃ k : ℕ, x = some ⟨0, k, 1⟩ := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | none =>
      change (none : S) = some ⟨0, 0, 1⟩ at hr
      exact False.elim (Option.some_ne_none _ hr.symm)
    | some a =>
      cases x with
      | none =>
        change (none : S) = some ⟨0, 0, 1⟩ at hr
        exact False.elim (Option.some_ne_none _ hr.symm)
      | some b =>
        change some (mulElem a b) = some ⟨0, 0, 1⟩ at hr
        have hEq := Option.some.inj hr
        have hj : b.j + (a.j - b.k) = 0 := congrArg Elem.j hEq
        have hn : a.n * b.n = 1 := congrArg Elem.n hEq
        have hbj : b.j = 0 := by omega
        have hbn : b.n = 1 := (mul_eq_one.mp hn).2
        refine ⟨b.k, ?_⟩
        cases b
        simp_all
  · rintro ⟨k, rfl⟩
    refine ⟨some ⟨k, 0, 1⟩, ?_⟩
    change some (mulElem ⟨k, 0, 1⟩ ⟨0, k, 1⟩) = some ⟨0, 0, 1⟩
    simp [mulElem]

private def uniqueLeftMaximal : Ideal S where
  carrier := {x : S | ¬ ∃ r : S, r * x = 1}
  zero_mem' := by
    rintro ⟨r, hr⟩
    rw [mul_zero] at hr
    change (none : S) = some ⟨0, 0, 1⟩ at hr
    exact Option.some_ne_none _ hr.symm
  add_mem' := by
    intro x y hx hy hxy
    change ¬ ∃ r : S, r * x = 1 at hx
    change ¬ ∃ r : S, r * y = 1 at hy
    rw [isLeftUnit_iff] at hx hy hxy
    rcases hxy with ⟨K, hxy⟩
    cases x with
    | none =>
      change y = some ⟨0, K, 1⟩ at hxy
      exact hy ⟨K, hxy⟩
    | some a =>
      cases y with
      | none =>
        change some a = some ⟨0, K, 1⟩ at hxy
        exact hx ⟨K, hxy⟩
      | some b =>
        change some (addElem a b) = some ⟨0, K, 1⟩ at hxy
        have hEq := Option.some.inj hxy
        have hj : max a.j b.j = 0 := congrArg Elem.j hEq
        have hn : a.n + b.n = 1 := congrArg Elem.n hEq
        have haj : a.j = 0 := by omega
        have hbj : b.j = 0 := by omega
        have hcases : a.n = 1 ∨ b.n = 1 := by omega
        rcases hcases with han | hbn
        · apply hx
          refine ⟨a.k, ?_⟩
          cases a; simp_all
        · apply hy
          refine ⟨b.k, ?_⟩
          cases b; simp_all
  smul_mem' := by
    intro r x hx hrx
    rcases hrx with ⟨s, hs⟩
    apply hx
    refine ⟨s * r, ?_⟩
    rw [mul_assoc]
    exact hs

private lemma uniqueLeftMaximal_ne_top : uniqueLeftMaximal ≠ ⊤ := by
  intro htop
  have h1 : (1 : S) ∈ uniqueLeftMaximal := by rw [htop]; trivial
  exact h1 ⟨1, mul_one 1⟩

private lemma le_uniqueLeftMaximal {I : Ideal S} (hI : I ≠ ⊤) : I ≤ uniqueLeftMaximal := by
  intro x hx ⟨r, hr⟩
  apply hI
  rw [Ideal.eq_top_iff_one]
  rw [← hr]
  exact I.mul_mem_left r hx

private lemma existsUnique_left_maximal : ∃! I : Ideal S, I.IsMaximal := by
  refine ⟨uniqueLeftMaximal, ?_, ?_⟩
  · refine ⟨⟨uniqueLeftMaximal_ne_top, ?_⟩⟩
    intro J hJ
    by_contra hne
    exact not_lt_of_ge (le_uniqueLeftMaximal hne) hJ
  · intro I hI
    have hle : I ≤ uniqueLeftMaximal := le_uniqueLeftMaximal hI.ne_top
    by_contra hne
    have hlt : I < uniqueLeftMaximal := lt_of_le_of_ne hle hne
    exact uniqueLeftMaximal_ne_top (hI.out.2 _ hlt)

private def elemX : S := some ⟨0, 1, 1⟩
private def elemY : S := some ⟨0, 0, 0⟩

private lemma elemX_add_elemY : elemX + elemY = (1 : S) := by
  change some (addElem ⟨0, 1, 1⟩ ⟨0, 0, 0⟩) = some ⟨0, 0, 1⟩
  simp [addElem]

private lemma elemX_not_rightUnit : ∀ r : S, elemX * r ≠ (1 : S) := by
  intro r hr
  cases r with
  | none =>
    change (none : S) = some ⟨0, 0, 1⟩ at hr
    exact Option.some_ne_none _ hr.symm
  | some a =>
    change some (mulElem ⟨0, 1, 1⟩ a) = some ⟨0, 0, 1⟩ at hr
    have hk : 1 + (a.k - 0) = 0 := congrArg Elem.k (Option.some.inj hr)
    omega

private lemma elemY_not_rightUnit : ∀ r : S, elemY * r ≠ (1 : S) := by
  intro r hr
  cases r with
  | none =>
    change (none : S) = some ⟨0, 0, 1⟩ at hr
    exact Option.some_ne_none _ hr.symm
  | some a =>
    change some (mulElem ⟨0, 0, 0⟩ a) = some ⟨0, 0, 1⟩ at hr
    have hn : 0 * a.n = 1 := congrArg Elem.n (Option.some.inj hr)
    omega

private lemma exists_two_right_maximal :
    ∃ I J : Ideal Sᵐᵒᵖ, I.IsMaximal ∧ J.IsMaximal ∧ I ≠ J := by
  have hx_ne_top : Ideal.span ({MulOpposite.op elemX} : Set Sᵐᵒᵖ) ≠ ⊤ := by
    intro htop
    have h1 : (1 : Sᵐᵒᵖ) ∈ Ideal.span ({MulOpposite.op elemX} : Set Sᵐᵒᵖ) := by
      rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at h1
    rcases h1 with ⟨r, hr⟩
    have hr' : elemX * r.unop = 1 := by
      have := congrArg MulOpposite.unop hr
      simpa [smul_eq_mul] using this
    exact elemX_not_rightUnit r.unop hr'
  have hy_ne_top : Ideal.span ({MulOpposite.op elemY} : Set Sᵐᵒᵖ) ≠ ⊤ := by
    intro htop
    have h1 : (1 : Sᵐᵒᵖ) ∈ Ideal.span ({MulOpposite.op elemY} : Set Sᵐᵒᵖ) := by
      rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at h1
    rcases h1 with ⟨r, hr⟩
    have hr' : elemY * r.unop = 1 := by
      have := congrArg MulOpposite.unop hr
      simpa [smul_eq_mul] using this
    exact elemY_not_rightUnit r.unop hr'
  obtain ⟨I, hImax, hIx⟩ := Ideal.exists_le_maximal _ hx_ne_top
  obtain ⟨J, hJmax, hJy⟩ := Ideal.exists_le_maximal _ hy_ne_top
  refine ⟨I, J, hImax, hJmax, ?_⟩
  intro hEq
  subst hEq
  have hmemX : MulOpposite.op elemX ∈ I := hIx (Ideal.subset_span rfl)
  have hmemY : MulOpposite.op elemY ∈ I := hJy (Ideal.subset_span rfl)
  have hmem1 : (1 : Sᵐᵒᵖ) ∈ I := by
    have hadd := I.add_mem hmemX hmemY
    have hsum : MulOpposite.op elemX + MulOpposite.op elemY = (1 : Sᵐᵒᵖ) := by
      rw [← MulOpposite.op_add, elemX_add_elemY]
      rfl
    rwa [hsum] at hadd
  exact hImax.ne_top ((Ideal.eq_top_iff_one I).mpr hmem1)

end SemiringConstruction

/-- There exists a semiring with a unique left maximal ideal but more than one right maximal ideals. -/
theorem exists_semiring_unique_left_maximal_not_unique_right_maximal :
    ∃ (R : Type) (_ : Semiring R), (∃! I : Ideal R, I.IsMaximal) ∧
      ∃ I J : Ideal Rᵐᵒᵖ, I.IsMaximal ∧ J.IsMaximal ∧ I ≠ J :=
  ⟨S, sSemiring, existsUnique_left_maximal, exists_two_right_maximal⟩

end Mathoverflow486451
