/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Torsion-Freeness of Right-Angled Artin–Tits Groups

Proves `ArtinTitsGroup.right_angled_torsion_free` (Charney 2007):
for every finite index set `B` and right-angled Coxeter matrix `M` on `B`
(`i ≠ j → M i j = 2 ∨ M i j = 0`), the Artin–Tits group `ofMatrix M` is torsion-free.

The proof proceeds by induction on `|B|` via van der Waerden's HNN normal forms for
splitting off a single vertex `v : B` commuting with its link subgroup `H ≤ A(M \ {v})`.
-/

@[expose] public section

/-- A predicate on a monoid saying that only `1` has finite order. -/
def Monoid.IsTorsionFree (G : Type*) [Monoid G] : Prop :=
  ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g

namespace ArtinTitsGroup

/-- Alternating word $a b a b \cdots$ of length $m$ on generators $a, b \in B$ inside
`FreeGroup B`. -/
def alternatingBraidWord {B : Type*} (a b : B) : ℕ → FreeGroup B
  | 0 => 1
  | m + 1 => FreeGroup.of a * alternatingBraidWord b a m

/-- Defining relators of the Artin–Tits group attached to `M : CoxeterMatrix B`, where `M i j = 0`
represents $m_{ij} = \infty$ and imposes no braid relation. -/
def relators {B : Type*} (M : CoxeterMatrix B) : Set (FreeGroup B) :=
  {r | ∃ i j : B, 2 ≤ M i j ∧
    r = alternatingBraidWord i j (M i j) * (alternatingBraidWord j i (M i j))⁻¹}

/-- The Artin–Tits group $A(M)$ presented by the braid relations of `M : CoxeterMatrix B`. -/
abbrev ofMatrix {B : Type*} (M : CoxeterMatrix B) : Type _ :=
  PresentedGroup (relators M)

/-- The alternating braid word of length $2$ equals $a b$. -/
theorem alternatingBraidWord_two {B : Type*} (a b : B) :
    alternatingBraidWord a b 2 = FreeGroup.of a * FreeGroup.of b := by
  simp [alternatingBraidWord]

section HNN

variable {G' : Type*} [Group G'] (H : Subgroup G')

/-- Right-coset representative function `s : G' → G'` for `H \ G'` with `s 1 = 1`,
`g * (s g)⁻¹ ∈ H`, and `s (k * g) = s g` for `k ∈ H`. -/
private noncomputable def rcosetRep (g : G') : G' :=
  letI : DecidablePred (· ∈ H) := Classical.decPred _
  if g ∈ H then 1
  else @Quotient.out G' (QuotientGroup.rightRel H)
    (@Quotient.mk' G' (QuotientGroup.rightRel H) g)

private lemma rcosetRep_eq_one_of_mem {g : G'} (hg : g ∈ H) : rcosetRep H g = 1 := by
  unfold rcosetRep
  simp [hg]

private lemma rcosetRep_one : rcosetRep H 1 = 1 :=
  rcosetRep_eq_one_of_mem H H.one_mem

private lemma mul_rcosetRep_inv_mem (g : G') : g * (rcosetRep H g)⁻¹ ∈ H := by
  classical
  unfold rcosetRep
  split_ifs with hg
  · simpa using hg
  · have hrel : (QuotientGroup.rightRel H).r
        (@Quotient.out G' (QuotientGroup.rightRel H)
          (@Quotient.mk' G' (QuotientGroup.rightRel H) g)) g :=
      Quotient.exact' (Quotient.out_eq' (@Quotient.mk' G' (QuotientGroup.rightRel H) g))
    rw [QuotientGroup.rightRel_apply] at hrel
    exact hrel

private lemma rcosetRep_eq_one_iff {g : G'} : rcosetRep H g = 1 ↔ g ∈ H := by
  constructor
  · intro h
    have hm := mul_rcosetRep_inv_mem H g
    simpa [h] using hm
  · exact rcosetRep_eq_one_of_mem H

private lemma rcosetRep_mul_left {k : G'} (hk : k ∈ H) (g : G') :
    rcosetRep H (k * g) = rcosetRep H g := by
  classical
  unfold rcosetRep
  have hiff : k * g ∈ H ↔ g ∈ H := H.mul_mem_cancel_left hk
  by_cases hg : g ∈ H
  · simp [hiff.mpr hg, hg]
  · simp only [hg, mt hiff.mp hg, ↓reduceIte]
    congr 1
    apply Quotient.sound'
    rw [QuotientGroup.rightRel_apply]
    simpa [mul_assoc] using H.inv_mem hk

private lemma rcosetRep_idem (g : G') : rcosetRep H (rcosetRep H g) = rcosetRep H g := by
  have hm := mul_rcosetRep_inv_mem H g
  have h := rcosetRep_mul_left H hm (rcosetRep H g)
  simpa [mul_assoc] using h.symm

/-- Reduced tail predicate for HNN normal forms `(g₀, [(ε₁, x₁), ..., (ε_k, x_k)])`. -/
private def ValidTail : List (Bool × G') → Prop
  | [] => True
  | [(_, x)] => rcosetRep H x = x
  | (ε₁, x₁) :: (ε₂, x₂) :: L =>
      rcosetRep H x₁ = x₁ ∧ ¬ (ε₁ ≠ ε₂ ∧ x₁ = 1) ∧ ValidTail ((ε₂, x₂) :: L)

private lemma validTail_tail {p : Bool × G'} {L : List (Bool × G')}
    (h : ValidTail H (p :: L)) : ValidTail H L := by
  cases L with
  | nil => trivial
  | cons q L' => exact h.2.2

private lemma validTail_head_rep {ε : Bool} {x : G'} {L : List (Bool × G')}
    (h : ValidTail H ((ε, x) :: L)) : rcosetRep H x = x := by
  cases L with
  | nil => exact h
  | cons q L' => exact h.1

/-- Type of van der Waerden HNN normal forms for `HNN(G', H, id)`. -/
private abbrev HNNNF (H : Subgroup G') := { p : G' × List (Bool × G') // ValidTail H p.2 }

/-- The identity normal form `(1, [])`. -/
private def nfOne : HNNNF H := ⟨(1, []), trivial⟩

/-- Left multiplication action of `G'` on `HNNNF H`. -/
private def actGFun (a : G') (nf : HNNNF H) : HNNNF H :=
  ⟨(a * nf.1.1, nf.1.2), nf.2⟩

private def actG : G' →* Equiv.Perm (HNNNF H) where
  toFun a :=
    { toFun := actGFun H a
      invFun := actGFun H a⁻¹
      left_inv := fun ⟨⟨g, L⟩, hL⟩ => Subtype.ext (Prod.ext (inv_mul_cancel_left a g) rfl)
      right_inv := fun ⟨⟨g, L⟩, hL⟩ => Subtype.ext (Prod.ext (mul_inv_cancel_left a g) rfl) }
  map_one' := by
    apply Equiv.ext; rintro ⟨⟨g, L⟩, hL⟩
    exact Subtype.ext (Prod.ext (one_mul g) rfl)
  map_mul' a b := by
    apply Equiv.ext; rintro ⟨⟨g, L⟩, hL⟩
    exact Subtype.ext (Prod.ext (mul_assoc a b g) rfl)

/-- Left action of `t^ε` (`ε = true` for `t`, `ε = false` for `t⁻¹`) on `HNNNF H`. -/
private noncomputable def actTFun (ε : Bool) (nf : HNNNF H) : HNNNF H :=
  letI := Classical.propDecidable
  match hL : nf.1.2 with
  | (ε₁, x₁) :: L' =>
      if hcond : rcosetRep H nf.1.1 = 1 ∧ ε₁ = !ε then
        ⟨(nf.1.1 * x₁, L'), validTail_tail H (hL ▸ nf.2)⟩
      else
        ⟨(nf.1.1 * (rcosetRep H nf.1.1)⁻¹, (ε, rcosetRep H nf.1.1) :: (ε₁, x₁) :: L'),
          ⟨rcosetRep_idem H nf.1.1,
           fun ⟨hne, h1⟩ => hcond ⟨h1, by cases ε <;> cases ε₁ <;> simp_all⟩,
           hL ▸ nf.2⟩⟩
  | [] =>
      ⟨(nf.1.1 * (rcosetRep H nf.1.1)⁻¹, [(ε, rcosetRep H nf.1.1)]), rcosetRep_idem H nf.1.1⟩

private lemma actTFun_nil (ε : Bool) (g : G') :
    actTFun H ε ⟨(g, []), trivial⟩ =
      ⟨(g * (rcosetRep H g)⁻¹, [(ε, rcosetRep H g)]), rcosetRep_idem H g⟩ := by
  rfl

private lemma actTFun_cons_pos (ε ε₁ : Bool) (g x₁ : G') (L' : List (Bool × G'))
    (hL : ValidTail H ((ε₁, x₁) :: L')) (hcond : rcosetRep H g = 1 ∧ ε₁ = !ε) :
    (actTFun H ε ⟨(g, (ε₁, x₁) :: L'), hL⟩).1 = (g * x₁, L') := by
  unfold actTFun
  simp [hcond]

private lemma actTFun_cons_neg (ε ε₁ : Bool) (g x₁ : G') (L' : List (Bool × G'))
    (hL : ValidTail H ((ε₁, x₁) :: L')) (hcond : ¬ (rcosetRep H g = 1 ∧ ε₁ = !ε)) :
    (actTFun H ε ⟨(g, (ε₁, x₁) :: L'), hL⟩).1 =
      (g * (rcosetRep H g)⁻¹, (ε, rcosetRep H g) :: (ε₁, x₁) :: L') := by
  unfold actTFun
  simp [hcond]

private lemma actTFun_cancel (ε : Bool) (nf : HNNNF H) :
    actTFun H (!ε) (actTFun H ε nf) = nf := by
  rcases nf with ⟨⟨g, L⟩, hL⟩
  apply Subtype.ext
  cases L with
  | nil =>
      rw [actTFun_nil]
      have hmem : g * (rcosetRep H g)⁻¹ ∈ H := mul_rcosetRep_inv_mem H g
      have hcond : rcosetRep H (g * (rcosetRep H g)⁻¹) = 1 ∧ ε = !(!ε) :=
        ⟨rcosetRep_eq_one_of_mem H hmem, by cases ε <;> rfl⟩
      have hval := actTFun_cons_pos H (!ε) ε (g * (rcosetRep H g)⁻¹) (rcosetRep H g) []
        (rcosetRep_idem H g) hcond
      simpa using hval
  | cons p L' =>
      rcases p with ⟨ε₁, x₁⟩
      by_cases hcond : rcosetRep H g = 1 ∧ ε₁ = !ε
      · have h1 : actTFun H ε ⟨(g, (ε₁, x₁) :: L'), hL⟩ =
            ⟨(g * x₁, L'), validTail_tail H hL⟩ :=
          Subtype.ext (actTFun_cons_pos H ε ε₁ g x₁ L' hL hcond)
        rw [h1]
        have hgH : g ∈ H := (rcosetRep_eq_one_iff H).mp hcond.1
        have hx₁_rep : rcosetRep H x₁ = x₁ := validTail_head_rep H hL
        have hrep_mul : rcosetRep H (g * x₁) = x₁ := by
          rw [rcosetRep_mul_left H hgH, hx₁_rep]
        cases L' with
        | nil =>
            rw [actTFun_nil]
            simp [hrep_mul, hcond.2]
        | cons q L'' =>
            rcases q with ⟨ε₂, x₂⟩
            have hnot : ¬ (rcosetRep H (g * x₁) = 1 ∧ ε₂ = !(!ε)) := by
              rintro ⟨h1', h2'⟩
              rw [hrep_mul] at h1'
              have hne : ε₁ ≠ ε₂ := by rw [hcond.2, h2']; cases ε <;> decide
              exact hL.2.1 ⟨hne, h1'⟩
            rw [actTFun_cons_neg H (!ε) ε₂ _ x₂ L'' _ hnot]
            simp [hrep_mul, hcond.2]
      · have h1 : actTFun H ε ⟨(g, (ε₁, x₁) :: L'), hL⟩ =
            ⟨(g * (rcosetRep H g)⁻¹, (ε, rcosetRep H g) :: (ε₁, x₁) :: L'),
              (actTFun H ε ⟨(g, (ε₁, x₁) :: L'), hL⟩).2 |> fun h => by
                have heq := actTFun_cons_neg H ε ε₁ g x₁ L' hL hcond
                simpa [heq] using h⟩ :=
          Subtype.ext (actTFun_cons_neg H ε ε₁ g x₁ L' hL hcond)
        rw [h1]
        have hmem : g * (rcosetRep H g)⁻¹ ∈ H := mul_rcosetRep_inv_mem H g
        have hcond2 : rcosetRep H (g * (rcosetRep H g)⁻¹) = 1 ∧ ε = !(!ε) :=
          ⟨rcosetRep_eq_one_of_mem H hmem, by cases ε <;> rfl⟩
        rw [actTFun_cons_pos H (!ε) ε _ _ ((ε₁, x₁) :: L') _ hcond2]
        simp

/-- Permutation of `HNNNF H` induced by the stable letter `t`. -/
private noncomputable def actT : Equiv.Perm (HNNNF H) where
  toFun := actTFun H true
  invFun := actTFun H false
  left_inv := actTFun_cancel H true
  right_inv := actTFun_cancel H false

private lemma actT_comm_of_mem {k : G'} (hk : k ∈ H) (ε : Bool) (nf : HNNNF H) :
    actTFun H ε (actGFun H k nf) = actGFun H k (actTFun H ε nf) := by
  rcases nf with ⟨⟨g, L⟩, hL⟩
  apply Subtype.ext
  have hrep : rcosetRep H (k * g) = rcosetRep H g := rcosetRep_mul_left H hk g
  cases L with
  | nil =>
      change (actTFun H ε ⟨(k * g, []), trivial⟩).1 =
        (actGFun H k (actTFun H ε ⟨(g, []), trivial⟩)).1
      rw [actTFun_nil, actTFun_nil]
      simp [actGFun, hrep, mul_assoc]
  | cons p L' =>
      rcases p with ⟨ε₁, x₁⟩
      change (actTFun H ε ⟨(k * g, (ε₁, x₁) :: L'), hL⟩).1 =
        (actGFun H k (actTFun H ε ⟨(g, (ε₁, x₁) :: L'), hL⟩)).1
      by_cases hcond : rcosetRep H g = 1 ∧ ε₁ = !ε
      · have hcond' : rcosetRep H (k * g) = 1 ∧ ε₁ = !ε := by rw [hrep]; exact hcond
        rw [actTFun_cons_pos H ε ε₁ (k * g) x₁ L' hL hcond']
        simp only [actGFun, actTFun_cons_pos H ε ε₁ g x₁ L' hL hcond, mul_assoc]
      · have hcond' : ¬ (rcosetRep H (k * g) = 1 ∧ ε₁ = !ε) := by rw [hrep]; exact hcond
        rw [actTFun_cons_neg H ε ε₁ (k * g) x₁ L' hL hcond']
        simp only [actGFun, actTFun_cons_neg H ε ε₁ g x₁ L' hL hcond, hrep, mul_assoc]

private lemma actT_perm_comm_of_mem {k : G'} (hk : k ∈ H) :
    actT H * actG H k = actG H k * actT H := by
  apply Equiv.ext; intro nf
  exact actT_comm_of_mem H hk true nf

private lemma actTFun_length_le (ε : Bool) (nf : HNNNF H) :
    (actTFun H ε nf).1.2.length ≤ nf.1.2.length + 1 := by
  rcases nf with ⟨⟨g, L⟩, hL⟩
  cases L with
  | nil => rw [actTFun_nil]; simp
  | cons p L' =>
      rcases p with ⟨ε₁, x₁⟩
      by_cases hcond : rcosetRep H g = 1 ∧ ε₁ = !ε
      · rw [actTFun_cons_pos H ε ε₁ g x₁ L' hL hcond]; simp; omega
      · rw [actTFun_cons_neg H ε ε₁ g x₁ L' hL hcond]; simp

end HNN

section Step

/-- Restrict a Coxeter matrix `M` on `B` to the subtype `{x : B // x ≠ v}`. -/
private def subMatrix {B : Type*} (M : CoxeterMatrix B) (v : B) :
    CoxeterMatrix {x : B // x ≠ v} where
  M := Matrix.of fun i j => M i.1 j.1
  isSymm := by
    ext i j
    exact M.symmetric j.1 i.1
  diagonal i := M.diagonal i.1
  off_diagonal i j hij := M.off_diagonal i.1 j.1 (fun h => hij (Subtype.ext h))

private lemma subMatrix_ra {B : Type*} {M : CoxeterMatrix B}
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B) :
    ∀ i j : {x : B // x ≠ v}, i ≠ j → subMatrix M v i j = 2 ∨ subMatrix M v i j = 0 :=
  fun i j hij => hra i.1 j.1 (fun h => hij (Subtype.ext h))

private lemma relator_eq_comm_of_ra {B : Type*} {M : CoxeterMatrix B}
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0)
    {r : FreeGroup B} (hr : r ∈ relators M) :
    ∃ i j : B, M i j = 2 ∧
      r = (FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹ := by
  obtain ⟨i, j, h2, rfl⟩ := hr
  have hij : i ≠ j := by
    rintro rfl
    rw [M.diagonal] at h2
    omega
  have hM2 : M i j = 2 := by
    rcases hra i j hij with h | h
    · exact h
    · omega
  refine ⟨i, j, hM2, ?_⟩
  rw [hM2, alternatingBraidWord_two, alternatingBraidWord_two]

private lemma of_comm_of_eq_two {B : Type*} {M : CoxeterMatrix B} {i j : B} (h : M i j = 2) :
    (PresentedGroup.of (rels := relators M) i) * (PresentedGroup.of j) =
    (PresentedGroup.of j) * (PresentedGroup.of i) := by
  have hr : (FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈ relators M :=
    ⟨i, j, by omega, by rw [h, alternatingBraidWord_two, alternatingBraidWord_two]⟩
  have h1 : PresentedGroup.mk (relators M)
      ((FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹) = 1 :=
    PresentedGroup.one_of_mem hr
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at h1
  exact h1

/-- Canonical homomorphism `A(M \ {v}) →* A(M)`. -/
private def inclHom {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B) :
    ofMatrix (subMatrix M v) →* ofMatrix M :=
  PresentedGroup.toGroup (f := fun x : {x : B // x ≠ v} => PresentedGroup.of x.1) fun r hr => by
    obtain ⟨i, j, h2, rfl⟩ := relator_eq_comm_of_ra (subMatrix_ra hra v) hr
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    exact of_comm_of_eq_two h2

/-- Link subgroup of `v` inside `A(M \ {v})`: generated by neighbors `x ≠ v` with `M x v = 2`. -/
private def linkSubgroup {B : Type*} (M : CoxeterMatrix B) (v : B) :
    Subgroup (ofMatrix (subMatrix M v)) :=
  Subgroup.closure {g | ∃ x : {x : B // x ≠ v}, M x.1 v = 2 ∧ g = PresentedGroup.of x}

private lemma inclHom_comm_t_of_mem_link {B : Type*} {M : CoxeterMatrix B}
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    {k : ofMatrix (subMatrix M v)} (hk : k ∈ linkSubgroup M v) :
    inclHom M hra v k * PresentedGroup.of v = PresentedGroup.of v * inclHom M hra v k := by
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [inclHom, PresentedGroup.toGroup.of]
      exact of_comm_of_eq_two hy
  | one => simp
  | mul x y _ _ ihx ihy =>
      rw [map_mul, mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]
  | inv x _ ihx =>
      rw [map_inv]
      have h : (inclHom M hra v x)⁻¹ * PresentedGroup.of v * inclHom M hra v x =
          PresentedGroup.of v := by
        rw [mul_assoc, ← ihx, inv_mul_cancel_left]
      calc (inclHom M hra v x)⁻¹ * PresentedGroup.of v
          = ((inclHom M hra v x)⁻¹ * PresentedGroup.of v * inclHom M hra v x) *
              (inclHom M hra v x)⁻¹ := by simp [mul_assoc]
        _ = PresentedGroup.of v * (inclHom M hra v x)⁻¹ := by rw [h]

private def tPow {B : Type*} {M : CoxeterMatrix B} (v : B) (ε : Bool) : ofMatrix M :=
  if ε then PresentedGroup.of v else (PresentedGroup.of v)⁻¹

private lemma tPow_mul_tPow_not {B : Type*} {M : CoxeterMatrix B} (v : B) (ε : Bool) :
    tPow (M := M) v ε * tPow (M := M) v (!ε) = 1 := by
  cases ε <;> simp [tPow]

private lemma inclHom_comm_tPow_of_mem_link {B : Type*} {M : CoxeterMatrix B}
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    {k : ofMatrix (subMatrix M v)} (hk : k ∈ linkSubgroup M v) (ε : Bool) :
    tPow (M := M) v ε * inclHom M hra v k = inclHom M hra v k * tPow (M := M) v ε := by
  cases ε
  · simp only [tPow, Bool.false_eq_true, ↓reduceIte]
    have h := inclHom_comm_t_of_mem_link hra v hk
    calc (PresentedGroup.of v)⁻¹ * inclHom M hra v k
        = (PresentedGroup.of v)⁻¹ * (inclHom M hra v k * PresentedGroup.of v) *
            (PresentedGroup.of v)⁻¹ := by simp [mul_assoc]
      _ = (PresentedGroup.of v)⁻¹ * (PresentedGroup.of v * inclHom M hra v k) *
            (PresentedGroup.of v)⁻¹ := by rw [h]
      _ = inclHom M hra v k * (PresentedGroup.of v)⁻¹ := by simp
  · simp only [tPow]
    exact (inclHom_comm_t_of_mem_link hra v hk).symm

/-- HNN permutation representation `Φ : A(M) →* Equiv.Perm (HNNNF (linkSubgroup M v))`. -/
private noncomputable def hnnAction {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B) :
    ofMatrix M →* Equiv.Perm (HNNNF (linkSubgroup M v)) :=
  letI := Classical.decEq B
  let H := linkSubgroup M v
  let f : B → Equiv.Perm (HNNNF H) := fun b =>
    if hbv : b = v then actT H else actG H (PresentedGroup.of ⟨b, hbv⟩)
  PresentedGroup.toGroup (f := f) fun r hr => by
    obtain ⟨i, j, h2, rfl⟩ := relator_eq_comm_of_ra hra hr
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    have hij : i ≠ j := by
      rintro rfl; rw [M.diagonal] at h2; omega
    by_cases hiv : i = v
    · subst hiv
      have hjv : j ≠ i := hij.symm
      have hmem : PresentedGroup.of ⟨j, hjv⟩ ∈ H :=
        Subgroup.subset_closure ⟨⟨j, hjv⟩, by rw [M.symmetric]; exact h2, rfl⟩
      simp only [f, ↓reduceDIte, hjv]
      exact actT_perm_comm_of_mem H hmem
    · by_cases hjv : j = v
      · subst hjv
        have hmem : PresentedGroup.of ⟨i, hiv⟩ ∈ H :=
          Subgroup.subset_closure ⟨⟨i, hiv⟩, h2, rfl⟩
        simp only [f, ↓reduceDIte, hiv]
        exact (actT_perm_comm_of_mem H hmem).symm
      · simp only [f, hiv, hjv, ↓reduceDIte, ← map_mul]
        congr 1
        exact of_comm_of_eq_two (M := subMatrix M v) (i := ⟨i, hiv⟩) (j := ⟨j, hjv⟩) h2

private lemma hnnAction_of_v {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B) :
    hnnAction M hra v (PresentedGroup.of v) = actT (linkSubgroup M v) := by
  simp [hnnAction]

private lemma hnnAction_tPow {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B) (ε : Bool)
    (nf : HNNNF (linkSubgroup M v)) :
    hnnAction M hra v (tPow v ε) nf = actTFun (linkSubgroup M v) ε nf := by
  cases ε
  · simp only [tPow, Bool.false_eq_true, ↓reduceIte, map_inv, hnnAction_of_v]
    rfl
  · simp only [tPow, ↓reduceIte, hnnAction_of_v]
    rfl

private lemma hnnAction_inclHom {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    (a : ofMatrix (subMatrix M v)) :
    hnnAction M hra v (inclHom M hra v a) = actG (linkSubgroup M v) a := by
  have h : (hnnAction M hra v).comp (inclHom M hra v) = actG (linkSubgroup M v) := by
    apply PresentedGroup.ext
    intro x
    simp [inclHom, hnnAction, x.2]
  exact congrArg (fun φ => φ a) h

/-- Evaluate a normal-form tail list inside `ofMatrix M`. -/
private def evalTail {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B) :
    List (Bool × ofMatrix (subMatrix M v)) → ofMatrix M
  | [] => 1
  | (ε, x) :: L => tPow v ε * inclHom M hra v x * evalTail M hra v L

private lemma evalTail_append {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    (L₁ L₂ : List (Bool × ofMatrix (subMatrix M v))) :
    evalTail M hra v (L₁ ++ L₂) = evalTail M hra v L₁ * evalTail M hra v L₂ := by
  induction L₁ with
  | nil => simp [evalTail]
  | cons p L₁ ih =>
      rcases p with ⟨ε, x⟩
      simp [evalTail, ih, mul_assoc]

/-- Evaluate a normal form `(g₀, L)` inside `ofMatrix M`. -/
private def evalNF {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    (nf : HNNNF (linkSubgroup M v)) : ofMatrix M :=
  inclHom M hra v nf.1.1 * evalTail M hra v nf.1.2

private lemma evalNF_actTFun {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    (ε : Bool) (nf : HNNNF (linkSubgroup M v)) :
    evalNF M hra v (actTFun (linkSubgroup M v) ε nf) =
      tPow v ε * evalNF M hra v nf := by
  let H := linkSubgroup M v
  rcases nf with ⟨⟨g, L⟩, hL⟩
  unfold evalNF
  cases L with
  | nil =>
      rw [actTFun_nil]
      dsimp only [evalTail]
      have hmem : g * (rcosetRep H g)⁻¹ ∈ H := mul_rcosetRep_inv_mem H g
      calc inclHom M hra v (g * (rcosetRep H g)⁻¹) * (tPow v ε * inclHom M hra v (rcosetRep H g) * 1)
          = (inclHom M hra v (g * (rcosetRep H g)⁻¹) * tPow v ε) * inclHom M hra v (rcosetRep H g) := by
              simp [mul_assoc]
        _ = (tPow v ε * inclHom M hra v (g * (rcosetRep H g)⁻¹)) * inclHom M hra v (rcosetRep H g) := by
              rw [← inclHom_comm_tPow_of_mem_link hra v hmem ε]
        _ = tPow v ε * inclHom M hra v (g * (rcosetRep H g)⁻¹ * rcosetRep H g) := by
              rw [mul_assoc, ← map_mul]
        _ = tPow v ε * (inclHom M hra v g * 1) := by simp
  | cons p L' =>
      rcases p with ⟨ε₁, x₁⟩
      by_cases hcond : rcosetRep H g = 1 ∧ ε₁ = !ε
      · rw [actTFun_cons_pos H ε ε₁ g x₁ L' hL hcond]
        dsimp only [evalTail]
        have hgH : g ∈ H := (rcosetRep_eq_one_iff H).mp hcond.1
        rw [hcond.2, map_mul]
        calc inclHom M hra v g * inclHom M hra v x₁ * evalTail M hra v L'
            = inclHom M hra v g * (tPow v ε * tPow v (!ε)) * inclHom M hra v x₁ *
                evalTail M hra v L' := by rw [tPow_mul_tPow_not, mul_one]
          _ = (inclHom M hra v g * tPow v ε) * tPow v (!ε) * inclHom M hra v x₁ *
                evalTail M hra v L' := by simp [mul_assoc]
          _ = (tPow v ε * inclHom M hra v g) * tPow v (!ε) * inclHom M hra v x₁ *
                evalTail M hra v L' := by rw [← inclHom_comm_tPow_of_mem_link hra v hgH ε]
          _ = tPow v ε * (inclHom M hra v g * (tPow v (!ε) * inclHom M hra v x₁ *
                evalTail M hra v L')) := by simp [mul_assoc]
      · rw [actTFun_cons_neg H ε ε₁ g x₁ L' hL hcond]
        dsimp only [evalTail]
        have hmem : g * (rcosetRep H g)⁻¹ ∈ H := mul_rcosetRep_inv_mem H g
        calc inclHom M hra v (g * (rcosetRep H g)⁻¹) *
              (tPow v ε * inclHom M hra v (rcosetRep H g) *
                (tPow v ε₁ * inclHom M hra v x₁ * evalTail M hra v L'))
            = (inclHom M hra v (g * (rcosetRep H g)⁻¹) * tPow v ε) *
                inclHom M hra v (rcosetRep H g) *
                (tPow v ε₁ * inclHom M hra v x₁ * evalTail M hra v L') := by simp [mul_assoc]
          _ = (tPow v ε * inclHom M hra v (g * (rcosetRep H g)⁻¹)) *
                inclHom M hra v (rcosetRep H g) *
                (tPow v ε₁ * inclHom M hra v x₁ * evalTail M hra v L') := by
                rw [← inclHom_comm_tPow_of_mem_link hra v hmem ε]
          _ = tPow v ε * (inclHom M hra v (g * (rcosetRep H g)⁻¹ * rcosetRep H g) *
                (tPow v ε₁ * inclHom M hra v x₁ * evalTail M hra v L')) := by
                simp [map_mul, mul_assoc]
          _ = tPow v ε * (inclHom M hra v g *
                (tPow v ε₁ * inclHom M hra v x₁ * evalTail M hra v L')) := by simp

private lemma evalNF_hnnAction {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    (g : ofMatrix M) (nf : HNNNF (linkSubgroup M v)) :
    evalNF M hra v (hnnAction M hra v g nf) = g * evalNF M hra v nf := by
  induction g using PresentedGroup.induction_on generalizing nf with
  | H w =>
      induction w using FreeGroup.induction_on generalizing nf with
      | one => simp
      | of b =>
          change evalNF M hra v (hnnAction M hra v (PresentedGroup.of b) nf) =
            PresentedGroup.of b * evalNF M hra v nf
          by_cases hbv : b = v
          · subst hbv
            have ht : PresentedGroup.of b = tPow (M := M) b true := by simp [tPow]
            rw [ht, hnnAction_tPow, evalNF_actTFun]
          · have hi : PresentedGroup.of b = inclHom M hra v (PresentedGroup.of ⟨b, hbv⟩) := by
              simp [inclHom]
            rw [hi, hnnAction_inclHom]
            simp [evalNF, actG, actGFun, map_mul, mul_assoc]
      | inv_of b _ =>
          change evalNF M hra v (hnnAction M hra v (PresentedGroup.of b)⁻¹ nf) =
            (PresentedGroup.of b)⁻¹ * evalNF M hra v nf
          by_cases hbv : b = v
          · subst hbv
            have ht : (PresentedGroup.of b)⁻¹ = tPow (M := M) b false := by simp [tPow]
            rw [ht, hnnAction_tPow, evalNF_actTFun]
          · have hi : (PresentedGroup.of b)⁻¹ = inclHom M hra v (PresentedGroup.of ⟨b, hbv⟩)⁻¹ := by
              simp [inclHom]
            rw [hi, hnnAction_inclHom]
            simp [evalNF, actG, actGFun, map_mul, mul_assoc]
      | mul x y ihx ihy =>
          rw [map_mul, map_mul, Equiv.Perm.mul_apply, ihx, ihy, mul_assoc]

private lemma evalNF_hnnAction_one {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B) (g : ofMatrix M) :
    evalNF M hra v (hnnAction M hra v g (nfOne (linkSubgroup M v))) = g := by
  rw [evalNF_hnnAction]
  simp [evalNF, nfOne, evalTail]

private lemma inclHom_injective {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B) :
    Function.Injective (inclHom M hra v) := by
  intro a b hab
  have h := congrArg (fun x => hnnAction M hra v x (nfOne (linkSubgroup M v))) hab
  rw [hnnAction_inclHom, hnnAction_inclHom] at h
  have h1 := congrArg (fun nf => nf.1.1) h
  simpa [actG, actGFun, nfOne] using h1

private lemma hnnAction_evalTail_length_le {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    (L : List (Bool × ofMatrix (subMatrix M v))) (nf : HNNNF (linkSubgroup M v)) :
    (hnnAction M hra v (evalTail M hra v L) nf).1.2.length ≤ nf.1.2.length + L.length := by
  induction L generalizing nf with
  | nil => simp [evalTail]
  | cons p L ih =>
      rcases p with ⟨ε, x⟩
      simp only [evalTail, map_mul, Equiv.Perm.mul_apply, hnnAction_tPow, hnnAction_inclHom,
        List.length_cons]
      have h1 := actTFun_length_le (linkSubgroup M v) ε
        (actG (linkSubgroup M v) x (hnnAction M hra v (evalTail M hra v L) nf))
      have h2 : (actG (linkSubgroup M v) x
          (hnnAction M hra v (evalTail M hra v L) nf)).1.2.length =
          (hnnAction M hra v (evalTail M hra v L) nf).1.2.length := rfl
      have h3 := ih nf
      omega

/-- Key non-pinching lemma: acting by a valid nonempty tail `K` on a normal form `(a, M)`
whose head sign `δ` does not pinch with the last step of `K` adds `K.length` to the tail length,
produces head sign `K.head.1`, and lands in `H` in the first coordinate. -/
private lemma hnnAction_evalTail_no_pinch {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    (K : List (Bool × ofMatrix (subMatrix M v))) (hK : ValidTail (linkSubgroup M v) K)
    (ε₁ : Bool) (x₁ : ofMatrix (subMatrix M v)) (K_rest : List (Bool × ofMatrix (subMatrix M v)))
    (hK_head : K = (ε₁, x₁) :: K_rest)
    (ε_last : Bool) (x_last : ofMatrix (subMatrix M v))
    (K_init : List (Bool × ofMatrix (subMatrix M v)))
    (hK_last : K = K_init ++ [(ε_last, x_last)])
    (nf : HNNNF (linkSubgroup M v))
    (δ : Bool) (y : ofMatrix (subMatrix M v)) (M' : List (Bool × ofMatrix (subMatrix M v)))
    (hM_head : nf.1.2 = (δ, y) :: M')
    (hnopinch : ¬ (ε_last = !δ ∧ x_last * nf.1.1 ∈ linkSubgroup M v)) :
    let res := hnnAction M hra v (evalTail M hra v K) nf
    res.1.2.length = K.length + nf.1.2.length ∧
    (∃ y' N', res.1.2 = (ε₁, y') :: N') ∧
    res.1.1 ∈ linkSubgroup M v := by
  let H := linkSubgroup M v
  induction K generalizing ε₁ x₁ K_rest K_init with
  | nil => cases hK_head
  | cons p L ih =>
      rcases p with ⟨η, z⟩
      cases hK_head
      cases L with
      | nil =>
          -- K = [(ε₁, x₁)], so ε_last = ε₁ and x_last = x₁.
          have heq : (ε₁, x₁) = (ε_last, x_last) := by
            cases K_init with
            | nil => simpa using hK_last
            | cons a as =>
                have hlen := congrArg List.length hK_last
                simp at hlen
          have hε : ε_last = ε₁ := (Prod.mk.inj heq).1.symm
          have hx : x_last = x₁ := (Prod.mk.inj heq).2.symm
          subst hε; subst hx
          simp only [evalTail, mul_one, map_mul, Equiv.Perm.mul_apply, hnnAction_tPow,
            hnnAction_inclHom]
          rcases nf with ⟨⟨a, L_nf⟩, hL_nf⟩
          dsimp only at hM_head hnopinch
          subst hM_head
          have hnot : ¬ (rcosetRep H (x_last * a) = 1 ∧ δ = !ε_last) := by
            rintro ⟨h1, h2⟩
            apply hnopinch
            refine ⟨?_, (rcosetRep_eq_one_iff H).mp h1⟩
            cases ε_last <;> cases δ <;> simp at h2 ⊢
          have heq_act := actTFun_cons_neg H ε_last δ (x_last * a) y M' hL_nf hnot
          have hact : (actTFun H ε_last (actG H x_last ⟨(a, (δ, y) :: M'), hL_nf⟩)).1 =
              ((x_last * a) * (rcosetRep H (x_last * a))⁻¹,
               (ε_last, rcosetRep H (x_last * a)) :: (δ, y) :: M') := heq_act
          refine ⟨by rw [hact]; simp; omega,
            ⟨rcosetRep H (x_last * a), (δ, y) :: M', by rw [hact]⟩,
            by rw [hact]; exact mul_rcosetRep_inv_mem H (x_last * a)⟩
      | cons q L' =>
          rcases q with ⟨η₂, z₂⟩
          have hK_init_cons : ∃ K_init', K_init = (ε₁, x₁) :: K_init' ∧
              (η₂, z₂) :: L' = K_init' ++ [(ε_last, x_last)] := by
            cases K_init with
            | nil =>
                have hlen := congrArg List.length hK_last
                simp at hlen
            | cons a as =>
                simp only [List.cons_append, List.cons.injEq] at hK_last
                exact ⟨as, by rw [hK_last.1], hK_last.2⟩
          obtain ⟨K_init', _, hL_last⟩ := hK_init_cons
          have ih_res := ih hK.2.2 η₂ z₂ L' rfl K_init' hL_last
          obtain ⟨hlen_ih, ⟨y_ih, N_ih, hhead_ih⟩, hb_ih⟩ := ih_res
          set mid := hnnAction M hra v (evalTail M hra v ((η₂, z₂) :: L')) nf with hmid_def
          have hgoal_eq : hnnAction M hra v (evalTail M hra v ((ε₁, x₁) :: (η₂, z₂) :: L')) nf =
              actTFun H ε₁ (actG H x₁ mid) := by
            show hnnAction M hra v
                (tPow v ε₁ * inclHom M hra v x₁ * evalTail M hra v ((η₂, z₂) :: L')) nf =
              actTFun H ε₁ (actG H x₁ mid)
            rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              hnnAction_tPow, hnnAction_inclHom]
          dsimp only
          rw [hgoal_eq]
          rcases hmid_eq : mid with ⟨⟨b, N⟩, hN⟩
          rw [hmid_eq] at hlen_ih hhead_ih hb_ih
          dsimp only at hlen_ih hhead_ih hb_ih
          subst hhead_ih
          have hnot : ¬ (rcosetRep H (x₁ * b) = 1 ∧ η₂ = !ε₁) := by
            rintro ⟨h1, h2⟩
            have hmem : x₁ * b ∈ H := (rcosetRep_eq_one_iff H).mp h1
            have hx₁H : x₁ ∈ H := (H.mul_mem_cancel_right hb_ih).mp hmem
            have hx₁_one : x₁ = 1 := by
              rw [← hK.1, rcosetRep_eq_one_of_mem H hx₁H]
            have hne : ε₁ ≠ η₂ := by cases ε₁ <;> cases η₂ <;> simp at h2 ⊢
            exact hK.2.1 ⟨hne, hx₁_one⟩
          have hact : (actTFun H ε₁ (actG H x₁ ⟨(b, (η₂, y_ih) :: N_ih), hN⟩)).1 =
              ((x₁ * b) * (rcosetRep H (x₁ * b))⁻¹,
               (ε₁, rcosetRep H (x₁ * b)) :: (η₂, y_ih) :: N_ih) :=
            actTFun_cons_neg H ε₁ η₂ (x₁ * b) y_ih N_ih hN hnot
          refine ⟨by rw [hact]; simp [hlen_ih]; omega,
            ⟨rcosetRep H (x₁ * b), (η₂, y_ih) :: N_ih, by rw [hact]⟩,
            by rw [hact]; exact mul_rcosetRep_inv_mem H (x₁ * b)⟩

/-- Inductive step: if `A(M \ {v})` is torsion-free, then `A(M)` is torsion-free. -/
private theorem torsion_free_step {B : Type*} (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) (v : B)
    (ih : Monoid.IsTorsionFree (ofMatrix (subMatrix M v))) :
    Monoid.IsTorsionFree (ofMatrix M) := by
  let H := linkSubgroup M v
  -- Prove by strong induction on normal-form length k that no nontrivial torsion element has length k.
  suffices hlen : ∀ k : ℕ, ∀ g : ofMatrix M,
      (hnnAction M hra v g (nfOne H)).1.2.length = k → g ≠ 1 → ¬ IsOfFinOrder g by
    intro g hg
    exact hlen _ g rfl hg
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
      intro g hgk hg_ne hfin
      set nf := hnnAction M hra v g (nfOne H) with hnf_def
      rcases hnf_eq : nf with ⟨⟨g₀, L⟩, hL⟩
      have hL_len : L.length = k := by simpa [hnf_eq] using hgk
      have hg_eval : g = inclHom M hra v g₀ * evalTail M hra v L := by
        have h1 := evalNF_hnnAction_one M hra v g
        rw [← hnf_def, hnf_eq] at h1
        exact h1.symm
      cases L with
      | nil =>
          -- Length 0: g = inclHom g₀ lies in A(M \ {v}), torsion-free by IH!
          simp only [evalTail, mul_one] at hg_eval
          have hg0_ne : g₀ ≠ 1 := by
            intro h; apply hg_ne; rw [hg_eval, h, map_one]
          obtain ⟨n, hn_pos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
          have hg0n : g₀ ^ n = 1 := by
            apply inclHom_injective M hra v
            rw [map_pow, ← hg_eval, hgn, map_one]
          exact ih g₀ hg0_ne (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hg0n⟩)
      | cons p L_rest =>
          rcases p with ⟨ε₁, x₁⟩
          -- Decompose `(ε₁, x₁) :: L_rest = L_init ++ [(ε_last, x_last)]`.
          have hex_last : ∃ (L_init : List (Bool × ofMatrix (subMatrix M v)))
              (ε_last : Bool) (x_last : ofMatrix (subMatrix M v)),
              (ε₁, x₁) :: L_rest = L_init ++ [(ε_last, x_last)] := by
            have hne : ((ε₁, x₁) :: L_rest) ≠ [] := List.cons_ne_nil _ _
            refine ⟨((ε₁, x₁) :: L_rest).dropLast,
              (((ε₁, x₁) :: L_rest).getLast hne).1,
              (((ε₁, x₁) :: L_rest).getLast hne).2, ?_⟩
            simpa using (List.dropLast_append_getLast hne).symm
          obtain ⟨L_init, ε_last, x_last, hL_last⟩ := hex_last
          -- Step 1: rule out cyclic pinching `ε_last = !ε₁ ∧ x_last * g₀ ∈ H` via minimality of `k`.
          have hnopinch : ¬ (ε_last = !ε₁ ∧ x_last * g₀ ∈ H) := by
            rintro ⟨hε_opp, hmemH⟩
            cases L_init with
            | nil =>
                simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hL_last
                have : ε₁ = !ε₁ := hL_last.1.1.trans hε_opp
                cases ε₁ <;> simp at this
            | cons q L_mid =>
                simp only [List.cons_append, List.cons.injEq] at hL_last
                obtain ⟨rfl, hL_rest_eq⟩ := hL_last
                -- Conjugate g by u = tPow (!ε₁) * (inclHom g₀)⁻¹!
                let u : ofMatrix M := tPow v (!ε₁) * (inclHom M hra v g₀)⁻¹
                let g' : ofMatrix M := u * g * u⁻¹
                have hg'_eq : g' = inclHom M hra v x₁ * evalTail M hra v L_mid *
                    inclHom M hra v (x_last * g₀) := by
                  have h1 : evalTail M hra v ((ε₁, x₁) :: L_rest) =
                      tPow v ε₁ * inclHom M hra v x₁ * evalTail M hra v L_mid *
                        (tPow v (!ε₁) * inclHom M hra v x_last) := by
                    rw [hL_rest_eq]
                    simp only [evalTail, evalTail_append, hε_opp, mul_one, mul_assoc]
                  have hu_inv : u⁻¹ = inclHom M hra v g₀ * tPow v ε₁ := by
                    simp only [u, mul_inv_rev, inv_inv]
                    congr 1
                    cases ε₁ <;> simp [tPow]
                  calc g' = (tPow v (!ε₁) * (inclHom M hra v g₀)⁻¹) *
                          (inclHom M hra v g₀ * (tPow v ε₁ * inclHom M hra v x₁ *
                            evalTail M hra v L_mid * (tPow v (!ε₁) * inclHom M hra v x_last))) *
                          (inclHom M hra v g₀ * tPow v ε₁) := by
                        simp only [g', u, hg_eval, h1, hu_inv]
                    _ = (tPow v (!ε₁) * tPow v ε₁) * inclHom M hra v x₁ * evalTail M hra v L_mid *
                          (tPow v (!ε₁) * (inclHom M hra v (x_last * g₀) * tPow v ε₁)) := by
                        simp [map_mul, mul_assoc]
                    _ = inclHom M hra v x₁ * evalTail M hra v L_mid *
                          (tPow v (!ε₁) * (tPow v ε₁ * inclHom M hra v (x_last * g₀))) := by
                        have hcancel : tPow (M := M) v (!ε₁) * tPow v ε₁ = 1 := by
                          cases ε₁ <;> simp [tPow]
                        rw [hcancel, one_mul, ← inclHom_comm_tPow_of_mem_link hra v hmemH ε₁]
                    _ = inclHom M hra v x₁ * evalTail M hra v L_mid *
                          inclHom M hra v (x_last * g₀) := by
                        have hcancel : tPow (M := M) v (!ε₁) * tPow v ε₁ = 1 := by
                          cases ε₁ <;> simp [tPow]
                        rw [← mul_assoc (tPow v (!ε₁)), hcancel, one_mul]
                have hg'_len_lt : (hnnAction M hra v g' (nfOne H)).1.2.length < k := by
                  rw [hg'_eq, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    hnnAction_inclHom, hnnAction_inclHom]
                  have h1 : (actG H x₁ (hnnAction M hra v (evalTail M hra v L_mid)
                      (actG H (x_last * g₀) (nfOne H)))).1.2.length =
                      (hnnAction M hra v (evalTail M hra v L_mid)
                        (actG H (x_last * g₀) (nfOne H))).1.2.length := rfl
                  rw [h1]
                  have h2 := hnnAction_evalTail_length_le M hra v L_mid
                    (actG H (x_last * g₀) (nfOne H))
                  have h3 : (actG H (x_last * g₀) (nfOne H)).1.2.length = 0 := rfl
                  have h4 : L_mid.length + 2 = k := by
                    rw [← hL_len, List.length_cons, hL_rest_eq, List.length_append]
                    simp
                  omega
                have hg'_ne : g' ≠ 1 := by
                  intro h1
                  apply hg_ne
                  have : u * g = u := by simpa [g', mul_inv_eq_one] using h1
                  exact mul_left_cancel (a := u) (by simpa using this)
                have hg'_fin : IsOfFinOrder g' := by
                  obtain ⟨n, hn_pos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
                  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, ?_⟩
                  have hpow : g' ^ n = u * g ^ n * u⁻¹ := by simp [g']
                  rw [hpow, hgn, mul_one, mul_inv_cancel]
                exact ihk _ hg'_len_lt g' rfl hg'_ne hg'_fin
          -- Step 2: By induction on m ≥ 1, Φ(g^m)(nfOne) has tail length m * k ≥ 1!
          have hpow_struct : ∀ m : ℕ, 1 ≤ m →
              let res := hnnAction M hra v (g ^ m) (nfOne H)
              res.1.2.length = m * k ∧
              (∃ y' N', res.1.2 = (ε₁, y') :: N') ∧
              (∃ h ∈ H, res.1.1 = g₀ * h) := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ihm =>
                cases m with
                | zero =>
                    simp only [Nat.zero_add, pow_one, one_mul]
                    rw [← hnf_def, hnf_eq]
                    exact ⟨hL_len, ⟨x₁, L_rest, rfl⟩, ⟨1, H.one_mem, (mul_one g₀).symm⟩⟩
                | succ m' =>
                    obtain ⟨hlen_m, ⟨y_m, N_m, hhead_m⟩, ⟨h_m, hh_m, ha_m⟩⟩ :=
                      ihm (Nat.succ_pos m')
                    set prev := hnnAction M hra v (g ^ (m' + 1)) (nfOne H)
                    have hstep : hnnAction M hra v (g ^ (m' + 2)) (nfOne H) =
                        actG H g₀ (hnnAction M hra v (evalTail M hra v ((ε₁, x₁) :: L_rest)) prev) := by
                      have hpow_eq : g ^ (m' + 2) =
                          (inclHom M hra v g₀ * evalTail M hra v ((ε₁, x₁) :: L_rest)) *
                            g ^ (m' + 1) := by
                        rw [pow_succ', ← hg_eval]
                      rw [hpow_eq, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                        hnnAction_inclHom]
                    have hnopinch_m : ¬ (ε_last = !ε₁ ∧ x_last * prev.1.1 ∈ H) := by
                      rintro ⟨hε, hmem⟩
                      apply hnopinch
                      refine ⟨hε, ?_⟩
                      rw [ha_m, ← mul_assoc] at hmem
                      exact (H.mul_mem_cancel_right hh_m).mp hmem
                    have hres := hnnAction_evalTail_no_pinch M hra v ((ε₁, x₁) :: L_rest) hL
                      ε₁ x₁ L_rest rfl ε_last x_last L_init hL_last prev ε₁ y_m N_m
                      hhead_m hnopinch_m
                    obtain ⟨hlen_r, ⟨y_r, N_r, hhead_r⟩, hb_r⟩ := hres
                    rw [hstep]
                    refine ⟨?_, ⟨y_r, N_r, hhead_r⟩, ⟨_, hb_r, rfl⟩⟩
                    change (hnnAction M hra v (evalTail M hra v ((ε₁, x₁) :: L_rest)) prev).1.2.length =
                      (m' + 2) * k
                    rw [hlen_r, hL_len, hlen_m]
                    have hmul : (m' + 2) * k = k + (m' + 1) * k := by
                      rw [show m' + 2 = (m' + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_comm]
                    exact hmul.symm
          obtain ⟨n, hn_pos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
          have hlen_n := (hpow_struct n hn_pos).1
          rw [hgn, map_one, Equiv.Perm.one_apply] at hlen_n
          have hnf1_len : (nfOne H).1.2.length = 0 := rfl
          have hk_pos : 1 ≤ k := by rw [← hL_len]; simp
          have hnk_pos : 1 ≤ n * k := Nat.mul_pos hn_pos hk_pos
          omega

private theorem right_angled_torsion_free_aux :
    ∀ (n : ℕ) (B : Type) [Fintype B], Fintype.card B = n →
      ∀ (M : CoxeterMatrix B),
        (∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) →
        Monoid.IsTorsionFree (ofMatrix M)
  | 0, B, _, hcard, M, _ => by
      have : IsEmpty B := Fintype.card_eq_zero_iff.mp hcard
      have h1 : ∀ x : FreeGroup B, x = 1 := fun x =>
        FreeGroup.induction_on x rfl (fun i => isEmptyElim i) (fun i _ => isEmptyElim i)
          fun _ _ hx hy => by rw [hx, hy, one_mul]
      have : Subsingleton (FreeGroup B) := ⟨fun x y => (h1 x).trans (h1 y).symm⟩
      have : Subsingleton (ofMatrix M) :=
        ⟨fun x y => Quotient.inductionOn₂' x y fun a b => congrArg _ (Subsingleton.elim a b)⟩
      intro g hg
      exact False.elim (hg (Subsingleton.elim g 1))
  | n + 1, B, _, hcard, M, hra => by
      classical
      have hpos : 0 < Fintype.card B := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      have hcard' : Fintype.card {x : B // x ≠ v} = n := by
        have h := Fintype.card_subtype_compl (fun x : B => x = v)
        simp only [Fintype.card_unique] at h
        change Fintype.card {x : B // ¬ x = v} = n
        omega
      exact torsion_free_step M hra v
        (right_angled_torsion_free_aux n {x : B // x ≠ v} hcard' (subMatrix M v)
          (subMatrix_ra hra v))

end Step

/-- **Right-Angled Torsion-Freeness**: When $B$ is finite and off-diagonal Coxeter entries satisfy
$m_{ij} \in \{2, \infty\}$ (`M i j = 2 ∨ M i j = 0`), the Artin–Tits group $A(M)$ is torsion-free
(see Charney 2007). -/
theorem right_angled_torsion_free {B : Type} [Finite B] (M : CoxeterMatrix B)
    (hra : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0) :
    Monoid.IsTorsionFree (ofMatrix M) := by
  have := Fintype.ofFinite B
  exact right_angled_torsion_free_aux (Fintype.card B) B rfl M hra


end ArtinTitsGroup
