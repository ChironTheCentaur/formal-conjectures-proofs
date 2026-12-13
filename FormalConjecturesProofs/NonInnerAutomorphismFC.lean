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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite $p$-Group Non-Inner Automorphisms

Proves all three `research solved` theorems from `Wikipedia/NonInnerAutomorphism.lean`:
- `NonInnerAutomorphism.gaschutz_non_inner_p_power_automorphism` (Gaschütz 1966)
- `NonInnerAutomorphism.gaschutz_hasNonInnerAut_of_card_gt_prime` (Gaschütz Corollary 1966)
- `NonInnerAutomorphism.abdollahi_class_two_non_inner_order_p` (Abdollahi 2007)
-/

@[expose] public section

open scoped commutatorElement

namespace NonInnerAutomorphism

private local instance centerCommGroup {G : Type*} [Group G] : CommGroup (Subgroup.center G) :=
  { (inferInstance : Group (Subgroup.center G)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }

/-- Predicate that a group $G$ admits an automorphism outside $\operatorname{Inn}(G)$. -/
def HasNonInnerAut (G : Type*) [Group G] : Prop :=
  ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range

/-- For a commutative group $G$, inner automorphisms are trivial, so `HasNonInnerAut G` holds
precisely when $G$ admits a non-identity automorphism. -/
theorem hasNonInnerAut_commGroup_iff (G : Type*) [CommGroup G] :
    HasNonInnerAut G ↔ ∃ φ : MulAut G, φ ≠ 1 := by
  unfold HasNonInnerAut
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun h1 => hφ ⟨1, ?_⟩⟩
    rw [h1, map_one]
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    rintro ⟨g, rfl⟩
    apply hφ
    ext x
    simp [MulAut.conj_apply]

/-- For a prime $p$ and any non-inner automorphism $\varphi \in \operatorname{Aut}(G)$, having
order $p$ is equivalent to satisfying $\varphi^p = 1$. -/
theorem nonInner_orderOf_eq_prime_iff {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {φ : MulAut G} (hφ : φ ∉ (MulAut.conj (G := G)).range) :
    orderOf φ = p ↔ φ ^ p = 1 := by
  refine ⟨fun h => h ▸ pow_orderOf_eq_one φ, fun hpow => ?_⟩
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h1 | hp'
  · exact False.elim (hφ ⟨1, by rw [orderOf_eq_one_iff.mp h1, map_one]⟩)
  · exact hp'

/-- The Klein four-group $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ admits a
non-inner automorphism obtained by swapping its two factors. -/
theorem hasNonInnerAut_klein_four :
    HasNonInnerAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  rw [hasNonInnerAut_commGroup_iff]
  refine ⟨MulEquiv.prodComm, ?_⟩
  intro h
  have h1 := MulEquiv.ext_iff.mp h (Multiplicative.ofAdd 1, 1)
  revert h1
  decide

/-! ## Section 1: Elementary $p$-Group & Automorphism Extension Utilities -/

section PGroupHelpers

private lemma nontrivial_of_not_comm {G : Type*} [Group G]
    (hnonab : ¬ ∀ a b : G, a * b = b * a) : Nontrivial G := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hnonab fun a b => Subsingleton.elim _ _

private lemma exists_orderOf_eq_prime {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) [Nontrivial G] : ∃ g : G, orderOf g = p := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : Nat.card G ≠ 1 := (Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›).ne'
  have hdvd : p ∣ Nat.card G := (hG.card_eq_or_dvd).resolve_left h1
  exact exists_prime_orderOf_dvd_card' p hdvd

private lemma normal_of_index_eq_prime {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {M : Subgroup G} (hM : M.index = p) : M.Normal := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hG.isNilpotent
  have hcoat : IsCoatom M := (hG.isCoatom_iff_index_eq_prime).mpr hM
  have hlt : M < Subgroup.normalizer (M : Set G) :=
    Group.normalizerCondition_of_isNilpotent M hcoat.lt_top
  exact Subgroup.normalizer_eq_top_iff.mp (hcoat.2 (Subgroup.normalizer (M : Set G)) hlt)

private lemma pow_prime_mem_of_index_eq_prime {p : ℕ} {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} [M.Normal] (hM : M.index = p) (g : G) : g ^ p ∈ M := by
  have hcard : Nat.card (G ⧸ M) = p := by rw [← Subgroup.index_eq_card, hM]
  obtain ⟨k, hk⟩ := orderOf_dvd_natCard (QuotientGroup.mk g : G ⧸ M)
  have h1 : (QuotientGroup.mk g : G ⧸ M) ^ p = 1 := by
    rw [← hcard, hk, pow_mul, pow_orderOf_eq_one, one_pow]
  exact (QuotientGroup.eq_one_iff _).mp (by simpa using h1)

private lemma orderOf_mk_eq_prime_of_index_eq_prime {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {M : Subgroup G} [M.Normal]
    (hM : M.index = p) {x : G} (hx : x ∉ M) :
    orderOf (QuotientGroup.mk x : G ⧸ M) = p := by
  have hcard : Nat.card (G ⧸ M) = p := by rw [← Subgroup.index_eq_card, hM]
  have hdvd : orderOf (QuotientGroup.mk x : G ⧸ M) ∣ p := by
    rw [← hcard]; exact orderOf_dvd_natCard _
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exfalso
    rw [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h1
    exact hx h1
  · exact hp'

private lemma exists_unique_repr_index_prime {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {M : Subgroup G} [M.Normal]
    (hM : M.index = p) {x : G} (hx : x ∉ M) (g : G) :
    ∃! mk : M × Fin p, g = (mk.1 : G) * x ^ mk.2.val := by
  have hord := orderOf_mk_eq_prime_of_index_eq_prime hp hM hx
  have hcard : Nat.card (G ⧸ M) = p := by rw [← Subgroup.index_eq_card, hM]
  let f : Fin p → G ⧸ M := fun k => (QuotientGroup.mk x : G ⧸ M) ^ k.val
  have hfinj : Function.Injective f := by
    intro a b hab
    ext
    exact (pow_injOn_Iio_orderOf (x := (QuotientGroup.mk x : G ⧸ M)))
      (by rw [Set.mem_Iio, hord]; exact a.isLt)
      (by rw [Set.mem_Iio, hord]; exact b.isLt) hab
  have hfsurj : Function.Surjective f := by
    let _ := Fintype.ofFinite (G ⧸ M)
    have hfc : Fintype.card (Fin p) = Fintype.card (G ⧸ M) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hfc⟩ |>.2
  obtain ⟨k, hk⟩ := hfsurj (QuotientGroup.mk g)
  have hm : g * (x ^ k.val)⁻¹ ∈ M := by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow]
    rw [← hk, mul_inv_cancel]
  refine ⟨(⟨g * (x ^ k.val)⁻¹, hm⟩, k), by simp, ?_⟩
  rintro ⟨m', k'⟩ hmk'
  have hq : f k' = f k := by
    have hq' : (QuotientGroup.mk g : G ⧸ M) = f k' := by
      conv_lhs => rw [hmk']
      simp [f, (QuotientGroup.eq_one_iff _).mpr m'.2]
    exact hq'.symm.trans hk.symm
  have hk_eq : k' = k := hfinj hq
  subst hk_eq
  have hm_eq : (m' : G) = g * (x ^ k'.val)⁻¹ := by
    rw [hmk', mul_inv_cancel_right]
  exact Prod.ext (Subtype.ext hm_eq) rfl

/-- Universal automorphism extension across an index-$p$ normal subgroup `M ◁ G`:
given `β : MulAut M` and `y ∉ M` compatible with conjugation by `x` and `x^p`,
there is an automorphism `φ : MulAut G` extending `β` with `φ x = y`. -/
private noncomputable def mulAutOfMaximal {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {M : Subgroup G} [hMn : M.Normal]
    (hM : M.index = p) {x : G} (hx : x ∉ M)
    (β : MulAut M) {y : G} (hy : y ∉ M)
    (hconj : ∀ m : M, (β ⟨x * m.1 * x⁻¹, hMn.conj_mem m.1 m.2 x⟩ : G) = y * (β m : G) * y⁻¹)
    (hpow : (β ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩ : G) = y ^ p) :
    MulAut G := by
  let rep : G → M × Fin p := fun g => Classical.choose (exists_unique_repr_index_prime hp hM hx g)
  have hrep_eq : ∀ g : G, g = ((rep g).1 : G) * x ^ (rep g).2.val := fun g =>
    (Classical.choose_spec (exists_unique_repr_index_prime hp hM hx g)).1
  have hrep_uniq : ∀ (m : M) (k : Fin p), rep ((m : G) * x ^ k.val) = (m, k) := fun m k =>
    ((Classical.choose_spec (exists_unique_repr_index_prime hp hM hx ((m : G) * x ^ k.val))).2
      (m, k) rfl).symm
  let f : G → G := fun g => (β (rep g).1 : G) * y ^ (rep g).2.val
  have hf_mk : ∀ (m : M) (k : ℕ), f ((m : G) * x ^ k) = (β m : G) * y ^ k := by
    intro m k
    have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
    have hmod : k % p < p := Nat.mod_lt k hp.pos
    let xp : M := ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩
    let m' : M := m * xp ^ (k / p)
    have hmul : (m : G) * x ^ k = (m' : G) * x ^ (k % p) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      simp [m', xp, mul_assoc]
    rw [hmul]
    change (β (rep ((m' : G) * x ^ (⟨k % p, hmod⟩ : Fin p).val)).1 : G) *
      y ^ (rep ((m' : G) * x ^ (⟨k % p, hmod⟩ : Fin p).val)).2.val = (β m : G) * y ^ k
    rw [hrep_uniq m' ⟨k % p, hmod⟩]
    simp only [m', map_mul, map_pow, Subgroup.coe_mul, Subgroup.coe_pow]
    rw [hpow]
    conv_rhs => rw [hdiv, pow_add, pow_mul]
    rw [mul_assoc]
  have hconj_pow : ∀ (k : ℕ) (m : M),
      (β ⟨x ^ k * m.1 * (x ^ k)⁻¹, hMn.conj_mem m.1 m.2 (x ^ k)⟩ : G) =
        y ^ k * (β m : G) * (y ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
        intro m
        have hstep : (⟨x ^ (k + 1) * m.1 * (x ^ (k + 1))⁻¹,
            hMn.conj_mem m.1 m.2 (x ^ (k + 1))⟩ : M) =
            ⟨x * (x ^ k * m.1 * (x ^ k)⁻¹) * x⁻¹,
              hMn.conj_mem _ (hMn.conj_mem m.1 m.2 (x ^ k)) x⟩ := by
          ext; simp [pow_succ', mul_assoc]
        rw [hstep, hconj ⟨x ^ k * m.1 * (x ^ k)⁻¹, hMn.conj_mem m.1 m.2 (x ^ k)⟩, ih m]
        simp [pow_succ', mul_assoc]
  let hom : G →* G :=
    { toFun := f
      map_one' := by
        have h1 := hf_mk 1 0
        simpa using h1
      map_mul' := fun g₁ g₂ => by
        set m₁ := (rep g₁).1
        set k₁ := (rep g₁).2
        set m₂ := (rep g₂).1
        set k₂ := (rep g₂).2
        have hg₁ : g₁ = (m₁ : G) * x ^ k₁.val := hrep_eq g₁
        have hg₂ : g₂ = (m₂ : G) * x ^ k₂.val := hrep_eq g₂
        rw [hg₁, hg₂]
        let m₂' : M := ⟨x ^ k₁.val * m₂.1 * (x ^ k₁.val)⁻¹, hMn.conj_mem m₂.1 m₂.2 (x ^ k₁.val)⟩
        have hprod : ((m₁ : G) * x ^ k₁.val) * ((m₂ : G) * x ^ k₂.val) =
            ((m₁ * m₂' : M) : G) * x ^ (k₁.val + k₂.val) := by
          simp [m₂', pow_add, mul_assoc]
        rw [hprod, hf_mk (m₁ * m₂') (k₁.val + k₂.val), hf_mk m₁ k₁.val, hf_mk m₂ k₂.val]
        simp only [map_mul, Subgroup.coe_mul, pow_add]
        rw [hconj_pow k₁.val m₂]
        simp [mul_assoc] }
  have hinj : Function.Injective hom := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hgeq := hrep_eq g
    set m := (rep g).1
    set k := (rep g).2
    have hval : (β m : G) * y ^ k.val = 1 := by
      have := hf_mk m k.val
      rw [← hgeq] at this
      exact this.symm.trans hg
    have hyk : y ^ k.val ∈ M := by
      have : y ^ k.val = ((β m)⁻¹ : M) := by
        calc y ^ k.val = (β m : G)⁻¹ * ((β m : G) * y ^ k.val) := by simp
          _ = (β m : G)⁻¹ * 1 := by rw [hval]
          _ = ((β m)⁻¹ : M) := by simp
      rw [this]; exact (β m)⁻¹.2
    have hordy := orderOf_mk_eq_prime_of_index_eq_prime hp hM hy
    have hdvd : p ∣ k.val := by
      have h1 : orderOf (QuotientGroup.mk y : G ⧸ M) ∣ k.val := by
        apply orderOf_dvd_of_pow_eq_one
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact hyk
      rwa [hordy] at h1
    have hk0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd k.isLt
    have hbm1 : β m = 1 := by
      apply Subtype.ext
      simpa [hk0] using hval
    have hm1 : m = 1 := β.injective (by simpa using hbm1)
    rw [hgeq, hm1, hk0]; simp
  exact MulEquiv.ofBijective hom (Finite.injective_iff_bijective.mp hinj)

private lemma mulAutOfMaximal_apply_mem {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {M : Subgroup G} [hMn : M.Normal]
    (hM : M.index = p) {x : G} (hx : x ∉ M)
    (β : MulAut M) {y : G} (hy : y ∉ M)
    (hconj : ∀ m : M, (β ⟨x * m.1 * x⁻¹, hMn.conj_mem m.1 m.2 x⟩ : G) = y * (β m : G) * y⁻¹)
    (hpow : (β ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩ : G) = y ^ p)
    (m : M) :
    mulAutOfMaximal hp hM hx β hy hconj hpow (m : G) = (β m : G) := by
  have hu : Classical.choose (exists_unique_repr_index_prime hp hM hx (m : G)) =
      (m, ⟨0, hp.pos⟩) :=
    ((Classical.choose_spec (exists_unique_repr_index_prime hp hM hx (m : G))).2
      (m, ⟨0, hp.pos⟩) (by simp)).symm
  change (β (Classical.choose (exists_unique_repr_index_prime hp hM hx (m : G))).1 : G) *
    y ^ (Classical.choose (exists_unique_repr_index_prime hp hM hx (m : G))).2.val = (β m : G)
  rw [hu]
  simp

private lemma mulAutOfMaximal_apply_x {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] {M : Subgroup G} [hMn : M.Normal]
    (hM : M.index = p) {x : G} (hx : x ∉ M)
    (β : MulAut M) {y : G} (hy : y ∉ M)
    (hconj : ∀ m : M, (β ⟨x * m.1 * x⁻¹, hMn.conj_mem m.1 m.2 x⟩ : G) = y * (β m : G) * y⁻¹)
    (hpow : (β ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩ : G) = y ^ p) :
    mulAutOfMaximal hp hM hx β hy hconj hpow x = y := by
  have h1lt : 1 < p := hp.one_lt
  have hu : Classical.choose (exists_unique_repr_index_prime hp hM hx x) =
      (1, ⟨1, h1lt⟩) :=
    ((Classical.choose_spec (exists_unique_repr_index_prime hp hM hx x)).2
      (1, ⟨1, h1lt⟩) (by simp)).symm
  change (β (Classical.choose (exists_unique_repr_index_prime hp hM hx x)).1 : G) *
    y ^ (Classical.choose (exists_unique_repr_index_prime hp hM hx x)).2.val = y
  rw [hu]
  simp

private lemma exists_subgroup_index_prime_of_nontrivial {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) [Nontrivial G] :
    ∃ M : Subgroup G, M.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn_pos, hcard⟩ := (hG.nontrivial_iff_card).mp ‹Nontrivial G›
  have hle : p ^ (n - 1) ∣ Nat.card G := by
    rw [hcard]
    exact pow_dvd_pow p (Nat.sub_le n 1)
  obtain ⟨M, hMcard⟩ := Sylow.exists_subgroup_card_pow_prime p hle
  refine ⟨M, ?_⟩
  have hmul := Subgroup.card_mul_index M
  rw [hMcard, hcard] at hmul
  have hpow_eq : p ^ (n - 1) * p = p ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  rw [← hpow_eq] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul

private lemma isPGroup_inner {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) : IsPGroup p (MulAut.conj (G := G)).range :=
  hG.of_surjective (MulAut.conj (G := G)).rangeRestrict
    (MulAut.conj (G := G)).rangeRestrict_surjective

end PGroupHelpers

/-! ## Section 2: Elementary Abelian $p$-Group Utilities -/

section ElemAbelianHelpers

private lemma exists_hom_of_exp_prime_aux {p : ℕ} (hp : p.Prime)
    {C : Type*} [Group C] {c : C} (hc : c ^ p = 1) :
    ∀ (n : ℕ) (E : Type*) [CommGroup E] [Finite E],
      Nat.card E = n → (∀ g : E, g ^ p = 1) →
      ∀ x : E, x ≠ 1 → ∃ f : E →* C, f x = c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro E _ _ hcard hexp x hx
      have : Fact p.Prime := ⟨hp⟩
      have hordx : orderOf x = p := by
        rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp x)) with h1 | hp'
        · exact absurd (orderOf_eq_one_iff.mp h1) hx
        · exact hp'
      by_cases htop : Subgroup.zpowers x = ⊤
      · have hrepr : ∀ g : E, ∃! k : Fin p, g = x ^ k.val := by
          intro g
          have hmem : g ∈ Subgroup.zpowers x := htop.symm ▸ Subgroup.mem_top g
          obtain ⟨z, rfl⟩ := hmem
          have hmod : z % (p : ℤ) ≥ 0 := Int.emod_nonneg z (Nat.cast_ne_zero.mpr hp.ne_zero)
          have hlt : (z % (p : ℤ)).toNat < p := by
            have := Int.emod_lt_of_pos z (Nat.cast_pos.mpr hp.pos)
            omega
          have hz_eq : x ^ z = x ^ (z % (p : ℤ)).toNat := by
            have hz : z = (p : ℤ) * (z / p) + (z % p) := (Int.mul_ediv_add_emod z p).symm
            conv_lhs => rw [hz, zpow_add, zpow_mul, zpow_natCast, hexp x, one_zpow, one_mul]
            rw [← zpow_natCast, Int.toNat_of_nonneg hmod]
          refine ⟨⟨(z % (p : ℤ)).toNat, hlt⟩, hz_eq, ?_⟩
          intro k hk
          ext
          exact (pow_injOn_Iio_orderOf (x := x))
            (by rw [Set.mem_Iio, hordx]; exact k.isLt)
            (by rw [Set.mem_Iio, hordx]; exact hlt)
            (hk.symm.trans hz_eq)
        let idx : E → Fin p := fun g => Classical.choose (hrepr g)
        have hidx_eq : ∀ g : E, g = x ^ (idx g).val := fun g => (Classical.choose_spec (hrepr g)).1
        have hidx_pow : ∀ k : ℕ, (idx (x ^ k)).val = k % p := by
          intro k
          have hlt : k % p < p := Nat.mod_lt k hp.pos
          have heq : x ^ k = x ^ (k % p) := by
            conv_lhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hexp x, one_pow, one_mul]
          have hu := ((Classical.choose_spec (hrepr (x ^ k))).2 ⟨k % p, hlt⟩ heq).symm
          exact congrArg Fin.val hu
        refine ⟨{ toFun := fun g => c ^ (idx g).val
                  map_one' := by
                    have h0 : (idx (1 : E)).val = 0 := by simpa using hidx_pow 0
                    simp [h0]
                  map_mul' := fun a b => by
                    have hmul : a * b = x ^ ((idx a).val + (idx b).val) := by
                      rw [pow_add, ← hidx_eq a, ← hidx_eq b]
                    rw [hmul, hidx_pow, ← pow_add]
                    conv_rhs => rw [← Nat.div_add_mod ((idx a).val + (idx b).val) p,
                      pow_add, pow_mul, hc, one_pow, one_mul] }, ?_⟩
        have h1 : (idx x).val = 1 := by
          have := hidx_pow 1
          simpa [Nat.mod_eq_of_lt hp.one_lt] using this
        simp [h1]
      · have hex_y : ∃ y : E, y ∉ Subgroup.zpowers x := by
          by_contra hall; push Not at hall
          exact htop (eq_top_iff.mpr fun g _ => hall g)
        obtain ⟨y, hy⟩ := hex_y
        have hy1 : y ≠ 1 := fun h => hy (h ▸ Subgroup.one_mem _)
        let Y : Subgroup E := Subgroup.zpowers y
        have hY_card : 1 < Nat.card Y := by
          rw [Finite.one_lt_card_iff_nontrivial]
          exact ⟨⟨⟨y, Subgroup.mem_zpowers y⟩, 1, fun h => hy1 (congrArg Subtype.val h)⟩⟩
        have hq_lt : Nat.card (E ⧸ Y) < n := by
          rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup Y]
          exact lt_mul_of_one_lt_right Nat.card_pos hY_card
        have hx_notY : x ∉ Y := by
          intro hxY
          have hordy : orderOf y = p := by
            rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp y)) with h1 | hp'
            · exact absurd (orderOf_eq_one_iff.mp h1) hy1
            · exact hp'
          have hle : Subgroup.zpowers x ≤ Y := (Subgroup.zpowers_le).mpr hxY
          have heq : Subgroup.zpowers x = Y := by
            apply Subgroup.eq_of_le_of_card_ge hle
            rw [Nat.card_zpowers, Nat.card_zpowers, hordx, hordy]
          exact hy (heq.symm ▸ Subgroup.mem_zpowers y)
        have hq_exp : ∀ q : E ⧸ Y, q ^ p = 1 := fun q =>
          QuotientGroup.induction_on q fun g => by
            rw [← QuotientGroup.mk_pow, hexp g]; rfl
        have hx_ne : (QuotientGroup.mk x : E ⧸ Y) ≠ 1 := by
          rw [ne_eq, QuotientGroup.eq_one_iff]; exact hx_notY
        obtain ⟨fbar, hfbar⟩ := ih (Nat.card (E ⧸ Y)) hq_lt (E ⧸ Y) rfl hq_exp _ hx_ne
        exact ⟨fbar.comp (QuotientGroup.mk' Y), hfbar⟩

private lemma exists_hom_of_exp_prime {p : ℕ} (hp : p.Prime)
    {E C : Type*} [CommGroup E] [Finite E] [Group C]
    (hexp : ∀ g : E, g ^ p = 1) {x : E} (hx : x ≠ 1) {c : C} (hc : c ^ p = 1) :
    ∃ f : E →* C, f x = c :=
  exists_hom_of_exp_prime_aux hp hc (Nat.card E) E rfl hexp x hx

private lemma exists_aut_ne_one_of_exp_two {E : Type*} [CommGroup E] [Finite E]
    (hexp : ∀ g : E, g ^ 2 = 1) (hcard : 2 < Nat.card E) :
    ∃ φ : MulAut E, φ ≠ 1 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne (1 : E)
  let c2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hc2 : c2 ^ 2 = 1 := by decide
  obtain ⟨χ, hχ⟩ := exists_hom_of_exp_prime hp2 hexp hx hc2
  have hker_gt : 1 < Nat.card χ.ker := by
    have hmul := Subgroup.card_mul_index χ.ker
    have hidx : χ.ker.index = Nat.card χ.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv
    have hrange_le : Nat.card χ.range ≤ 2 := by
      calc Nat.card χ.range ≤ Nat.card (Multiplicative (ZMod 2)) := Subgroup.card_le_card_group _
        _ = 2 := by simp
    rw [hidx] at hmul
    nlinarith
  have : Nontrivial χ.ker := Finite.one_lt_card_iff_nontrivial.mp hker_gt
  obtain ⟨⟨y, hy_ker⟩, hy_ne⟩ := exists_ne (1 : χ.ker)
  have hy1 : y ≠ 1 := fun h => hy_ne (Subtype.ext h)
  -- Define hom ψ : Multiplicative (ZMod 2) →* E sending c2 ↦ y.
  let ψ : Multiplicative (ZMod 2) →* E :=
    { toFun := fun z => if z = 1 then 1 else y
      map_one' := by simp
      map_mul' := fun a b => by
        have h2 : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = c2 := by decide
        have hy2 : y * y = 1 := by simpa [sq] using hexp y
        rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
        · simp
        · simp [c2]
        · simp [c2]
        · have : c2 * c2 = 1 := by decide
          rw [this]; simp [c2, hy2] }
  let f : E →* E := ψ.comp χ
  have hfx : f x = y := by simp [f, hχ, ψ, c2]
  have hfy : f y = 1 := by
    have : χ y = 1 := hy_ker
    simp [f, this]
  have hff : ∀ g : E, f (f g) = 1 := by
    intro g
    change f (if χ g = 1 then 1 else y) = 1
    split_ifs
    · exact map_one f
    · exact hfy
  let hom : E →* E :=
    { toFun := fun g => g * f g
      map_one' := by simp
      map_mul' := fun a b => by
        rw [map_mul]; exact mul_mul_mul_comm a b (f a) (f b) }
  have hinv : ∀ g : E, hom (hom g) = g := by
    intro g
    simp only [hom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hff, mul_one, mul_assoc]
    have : f g * f g = 1 := by simpa [sq] using hexp (f g)
    rw [this, mul_one]
  refine ⟨{ toFun := hom, invFun := hom, left_inv := hinv, right_inv := hinv,
            map_mul' := hom.map_mul' }, ?_⟩
  intro h1
  have hx' := MulEquiv.ext_iff.mp h1 x
  change x * f x = x at hx'
  rw [hfx, mul_eq_left] at hx'
  exact hy1 hx'

/-- If `E` is a finite abelian $p$-group of exponent dividing $p$ with $|E| = p^d$,
and `A` is any finite abelian group of exponent dividing $p$, then `|Hom(E, A)| = |A|^d`. -/
private lemma card_monoidHom_of_exp_prime {p : ℕ} (hp : p.Prime)
    {A : Type*} [CommGroup A] [Finite A] (hA : ∀ a : A, a ^ p = 1) :
    ∀ (d : ℕ) (E : Type*) [CommGroup E] [Finite E],
      Nat.card E = p ^ d → (∀ g : E, g ^ p = 1) →
      Nat.card (E →* A) = (Nat.card A) ^ d := by
  intro d
  induction d with
  | zero =>
      intro E _ _ hcard _
      have : Subsingleton E := Finite.card_le_one_iff_subsingleton.mp (by rw [hcard]; simp)
      let _ : Unique (E →* A) :=
        { default := 1
          uniq := fun f => by ext x; rw [Subsingleton.elim x 1, map_one, MonoidHom.one_apply] }
      simp
  | succ d ih =>
      intro E _ _ hcard hexp
      have hgt1 : 1 < Nat.card E := by
        rw [hcard]
        calc 1 = 1 ^ (d + 1) := by simp
          _ < p ^ (d + 1) := Nat.pow_lt_pow_left hp.one_lt (Nat.succ_ne_zero d)
      have : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp hgt1
      obtain ⟨x, hx⟩ := exists_ne (1 : E)
      have hordx : orderOf x = p := by
        rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hexp x)) with h1 | hp'
        · exact absurd (orderOf_eq_one_iff.mp h1) hx
        · exact hp'
      let Zx := Subgroup.zpowers x
      have hx_pow : (⟨x, Subgroup.mem_zpowers x⟩ : Zx) ^ p = 1 := Subtype.ext (hexp x)
      obtain ⟨χ, hχ⟩ := exists_hom_of_exp_prime hp hexp hx hx_pow
      have hχ_idem : ∀ g : E, χ (χ g : E) = χ g := by
        intro g
        obtain ⟨k, hk⟩ := (χ g).2
        have h1 : (χ g : E) = x ^ k := hk.symm
        rw [h1, map_zpow, hχ]
        exact Subtype.ext (by simp [h1])
      have hχ_u : ∀ u : Zx, χ (u : E) = u := by
        intro u
        obtain ⟨m, hm⟩ := u.2
        have h1 : (u : E) = x ^ m := hm.symm
        rw [h1, map_zpow, hχ]; exact Subtype.ext (by simp [h1])
      -- Split E ≃* Zx × χ.ker
      let eSplit : E ≃* Zx × χ.ker :=
        { toFun := fun g => (χ g, ⟨g * (χ g : E)⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hχ_idem, mul_inv_cancel]⟩)
          invFun := fun p => (p.1 : E) * (p.2 : E)
          left_inv := fun g => by simp
          right_inv := fun ⟨u, ⟨k, hk⟩⟩ => by
            dsimp only
            apply Prod.ext
            · dsimp only
              rw [map_mul, hk, mul_one, hχ_u u]
            · apply Subtype.ext
              dsimp only
              rw [map_mul, hk, mul_one, hχ_u u]
              simp [mul_comm]
          map_mul' := fun a b => by
            apply Prod.ext
            · exact map_mul χ a b
            · apply Subtype.ext
              simp only [Subgroup.coe_mul, map_mul, mul_inv_rev]
              rw [mul_comm (χ b : E)⁻¹ (χ a : E)⁻¹]
              exact mul_mul_mul_comm a b (χ a : E)⁻¹ (χ b : E)⁻¹ }
      -- Hom(E, A) ≃ (Zx →* A) × (χ.ker →* A)
      let eHom : (E →* A) ≃ (Zx →* A) × (χ.ker →* A) :=
        { toFun := fun f =>
            (f.comp Zx.subtype, f.comp χ.ker.subtype)
          invFun := fun ⟨f₁, f₂⟩ =>
            { toFun := fun g => f₁ (eSplit g).1 * f₂ (eSplit g).2
              map_one' := by simp
              map_mul' := fun a b => by
                simp only [map_mul, Prod.fst_mul, Prod.snd_mul]
                exact mul_mul_mul_comm _ _ _ _ }
          left_inv := fun f => by
            ext g
            simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply,
              Subgroup.coe_subtype, ← map_mul]
            congr 1
            exact eSplit.left_inv g
          right_inv := fun ⟨f₁, f₂⟩ => by
            apply Prod.ext
            · ext u
              have h1 : (eSplit (u : E)).1 = u := hχ_u u
              have h2 : (eSplit (u : E)).2 = 1 := Subtype.ext (by
                change (u : E) * (χ (u : E) : E)⁻¹ = 1
                rw [hχ_u u, mul_inv_cancel])
              simp [h1, h2]
            · ext k
              have h1 : (eSplit (k : E)).1 = 1 := k.2
              have h2 : (eSplit (k : E)).2 = k := Subtype.ext (by
                change (k : E) * (χ (k : E) : E)⁻¹ = (k : E)
                have hk1 : χ (k : E) = 1 := k.2
                rw [hk1]; simp)
              simp [h1, h2] }
      -- (Zx →* A) ≃ A via f ↦ f ⟨x, _⟩
      let eZx : (Zx →* A) ≃ A :=
        { toFun := fun f => f ⟨x, Subgroup.mem_zpowers x⟩
          invFun := fun a => Classical.choose
            (exists_hom_of_exp_prime hp (E := Zx) (fun u => Subtype.ext (hexp u.1))
              (x := ⟨x, Subgroup.mem_zpowers x⟩) (fun h => hx (congrArg Subtype.val h)) (hA a))
          left_inv := fun f => by
            let g := Classical.choose
              (exists_hom_of_exp_prime hp (E := Zx) (fun u => Subtype.ext (hexp u.1))
                (x := ⟨x, Subgroup.mem_zpowers x⟩) (fun h => hx (congrArg Subtype.val h))
                (hA (f ⟨x, Subgroup.mem_zpowers x⟩)))
            have hg : g ⟨x, Subgroup.mem_zpowers x⟩ = f ⟨x, Subgroup.mem_zpowers x⟩ :=
              Classical.choose_spec (exists_hom_of_exp_prime hp (E := Zx)
                (fun u => Subtype.ext (hexp u.1))
                (x := ⟨x, Subgroup.mem_zpowers x⟩) (fun h => hx (congrArg Subtype.val h))
                (hA (f ⟨x, Subgroup.mem_zpowers x⟩)))
            ext ⟨u, hu⟩
            obtain ⟨k, rfl⟩ := hu
            have : (⟨x ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩ : Zx) =
                (⟨x, Subgroup.mem_zpowers x⟩ : Zx) ^ k := by
              ext; simp
            change g ⟨x ^ k, _⟩ = f ⟨x ^ k, _⟩
            rw [this, map_zpow, map_zpow, hg]
          right_inv := fun a =>
            Classical.choose_spec (exists_hom_of_exp_prime hp (E := Zx)
              (fun u => Subtype.ext (hexp u.1))
              (x := ⟨x, Subgroup.mem_zpowers x⟩) (fun h => hx (congrArg Subtype.val h)) (hA a)) }
      have hZx_card : Nat.card Zx = p := by rw [Nat.card_zpowers, hordx]
      have hker_card : Nat.card χ.ker = p ^ d := by
        have hprod : Nat.card E = Nat.card Zx * Nat.card χ.ker := by
          rw [Nat.card_congr eSplit.toEquiv, Nat.card_prod]
        rw [hcard, hZx_card, pow_succ'] at hprod
        exact Nat.eq_of_mul_eq_mul_left hp.pos hprod.symm
      rw [Nat.card_congr eHom, Nat.card_prod, Nat.card_congr eZx,
        ih χ.ker hker_card (fun k => Subtype.ext (hexp k.1)), pow_succ']

/-- A finite abelian $p$-group with at most $p$ elements of order dividing $p$ is cyclic. -/
private lemma isCyclic_of_card_omega1_le {p : ℕ} (hp : p.Prime)
    {A : Type*} [CommGroup A] [Finite A] (hA : IsPGroup p A)
    (hω : Nat.card {a : A // a ^ p = 1} ≤ p) : IsCyclic A := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent A := hA.isNilpotent
  by_contra hnc
  obtain ⟨M₁, M₂, hne, hM₁, hM₂⟩ := (hA.not_isCyclic_iff_exists_ne_index_eq_prime).mp hnc
  let powP : A →* A :=
    { toFun := fun a => a ^ p
      map_one' := one_pow p
      map_mul' := fun a b => mul_pow a b p }
  have hker_card : Nat.card powP.ker = Nat.card {a : A // a ^ p = 1} := rfl
  have hker_eq_idx : Nat.card powP.ker = powP.range.index := by
    have h1 := Subgroup.card_mul_index powP.ker
    have h2 := Subgroup.card_mul_index powP.range
    have h3 : powP.ker.index = Nat.card powP.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange powP).toEquiv
    rw [h3] at h1
    have hpos : 0 < Nat.card powP.range := Nat.card_pos
    have : Nat.card powP.ker * Nat.card powP.range = powP.range.index * Nat.card powP.range := by
      rw [h1, mul_comm, h2]
    exact Nat.eq_of_mul_eq_mul_right hpos this
  have hrange_le : powP.range ≤ M₁ ⊓ M₂ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨pow_prime_mem_of_index_eq_prime hM₁ a, pow_prime_mem_of_index_eq_prime hM₂ a⟩
  have hlt : M₁ ⊓ M₂ < M₁ := by
    apply lt_of_le_of_ne inf_le_left
    intro heq
    have hle : M₁ ≤ M₂ := heq ▸ inf_le_right
    have hcard_eq : Nat.card M₁ = Nat.card M₂ := by
      have h1 := Subgroup.card_mul_index M₁
      have h2 := Subgroup.card_mul_index M₂
      rw [hM₁] at h1; rw [hM₂] at h2
      exact Nat.eq_of_mul_eq_mul_right hp.pos (h1.trans h2.symm)
    exact hne (Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge)
  have hidx_gt : p < (M₁ ⊓ M₂).index := by
    have hmul1 := Subgroup.card_mul_index M₁
    have hmul2 := Subgroup.card_mul_index (M₁ ⊓ M₂)
    have hcard_lt : Nat.card ↥(M₁ ⊓ M₂) < Nat.card ↥M₁ := by
      by_contra hge
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge inf_le_left (not_lt.mp hge))
    rw [hM₁] at hmul1
    by_contra hle
    push Not at hle
    have hlt_prod : Nat.card ↥(M₁ ⊓ M₂) * (M₁ ⊓ M₂).index < Nat.card ↥M₁ * p :=
      Nat.mul_lt_mul_of_lt_of_le' hcard_lt hle Subgroup.index_ne_zero_of_finite.bot_lt
    omega
  have hidx_le : (M₁ ⊓ M₂).index ≤ powP.range.index := by
    have hdvd := Subgroup.index_dvd_of_le hrange_le
    exact Nat.le_of_dvd (Subgroup.index_ne_zero_of_finite.bot_lt) hdvd
  omega

end ElemAbelianHelpers

/-! ## Section 3: Class-2 Commutator Calculus & Hyperbolic Automorphisms -/

section ClassTwoCore

private lemma comm_mem_center {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b : G) :
    ⁅a, b⁆ ∈ Subgroup.center G :=
  hc2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

private lemma comm_commute {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b c : G) :
    Commute c ⁅a, b⁆ :=
  (Subgroup.mem_center_iff.mp (comm_mem_center hc2 a b)) c

private lemma comm_mul_left {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b c : G) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  have h1 := commutatorElement_mul_left_eq_conj_mul a b c
  have hzc := (Subgroup.mem_center_iff.mp (comm_mem_center hc2 b c)) a
  rw [h1, hzc, mul_inv_cancel_right]
  exact ((Subgroup.mem_center_iff.mp (comm_mem_center hc2 b c)) ⁅a, c⁆).symm

private lemma comm_mul_right {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b c : G) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  have h1 := commutatorElement_mul_right_eq_mul_conj a b c
  have hzc := (Subgroup.mem_center_iff.mp (comm_mem_center hc2 a c)) b
  rw [h1, mul_assoc ⁅a, b⁆, hzc, ← mul_assoc ⁅a, b⁆, mul_assoc (⁅a, b⁆ * ⁅a, c⁆),
    mul_inv_cancel, mul_one]

private lemma comm_pow_left {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b : G) (n : ℕ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n :=
  (Commute.commutatorElement_pow_left (comm_commute hc2 a b a) n).symm

private lemma comm_pow_right {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b : G) (n : ℕ) :
    ⁅a, b ^ n⁆ = ⁅a, b⁆ ^ n :=
  (Commute.commutatorElement_pow_right (comm_commute hc2 a b b) n).symm

private lemma comm_inv_left {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b : G) :
    ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
  have h := comm_mul_left hc2 a a⁻¹ b
  rw [mul_inv_cancel, commutatorElement_one_left] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma comm_inv_right {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b : G) :
    ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := by
  have h := comm_mul_right hc2 a b b⁻¹
  rw [mul_inv_cancel, commutatorElement_one_right] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma comm_zpow_left {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b : G) (k : ℤ) :
    ⁅a ^ k, b⁆ = ⁅a, b⁆ ^ k := by
  cases k with
  | ofNat n => simpa using comm_pow_left hc2 a b n
  | negSucc n =>
      simp only [zpow_negSucc, comm_inv_left hc2, comm_pow_left hc2]

private lemma comm_zpow_right {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b : G) (k : ℤ) :
    ⁅a, b ^ k⁆ = ⁅a, b⁆ ^ k := by
  cases k with
  | ofNat n => simpa using comm_pow_right hc2 a b n
  | negSucc n =>
      simp only [zpow_negSucc, comm_inv_right hc2, comm_pow_right hc2]

private lemma mul_eq_mul_comm {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b : G) :
    b * a = a * b * ⁅b, a⁆ := by
  have h : b * a * (a * b)⁻¹ = ⁅b, a⁆ := by simp [commutatorElement_def, mul_assoc]
  calc b * a = ⁅b, a⁆ * (a * b) := eq_mul_of_mul_inv_eq h
    _ = a * b * ⁅b, a⁆ := (Subgroup.mem_center_iff.mp (comm_mem_center hc2 b a) (a * b)).symm

private lemma mul_pow_class2 {G : Type*} [Group G]
    (hc2 : commutator G ≤ Subgroup.center G) (a b : G) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n * ⁅b, a⁆ ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have htri : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
        cases n with
        | zero => simp
        | succ m =>
            have heven : 2 ∣ (m + 1) * m := by
              rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact ⟨(2 * k + 1) * k, by ring⟩
              · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
            obtain ⟨t, ht⟩ := heven
            have h1 : (m + 1) * (m + 1 - 1) = 2 * t := by simpa using ht
            have h2 : (m + 1 + 1) * (m + 1) = 2 * (t + (m + 1)) := by
              have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
              rw [this, ht]; ring
            rw [h1, h2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
      have hba : b ^ n * a = a * b ^ n * ⁅b, a⁆ ^ n := by
        rw [mul_eq_mul_comm hc2 a (b ^ n), comm_pow_left hc2]
      have hz1 : Commute a (⁅b, a⁆ ^ (n * (n - 1) / 2)) :=
        (comm_commute hc2 b a a).pow_right _
      have hz2 : Commute b (⁅b, a⁆ ^ (n * (n - 1) / 2)) :=
        (comm_commute hc2 b a b).pow_right _
      have hz3 : Commute b (⁅b, a⁆ ^ n) :=
        (comm_commute hc2 b a b).pow_right _
      calc (a * b) ^ (n + 1)
          = (a * b) ^ n * (a * b) := pow_succ _ n
        _ = a ^ n * b ^ n * ⁅b, a⁆ ^ (n * (n - 1) / 2) * a * b := by rw [ih, ← mul_assoc]
        _ = a ^ n * (b ^ n * a) * ⁅b, a⁆ ^ (n * (n - 1) / 2) * b := by
              rw [mul_assoc (a ^ n * b ^ n), ← hz1.eq, ← mul_assoc (a ^ n * b ^ n),
                mul_assoc (a ^ n) (b ^ n) a]
        _ = a ^ n * (a * b ^ n * ⁅b, a⁆ ^ n) * ⁅b, a⁆ ^ (n * (n - 1) / 2) * b := by rw [hba]
        _ = a ^ (n + 1) * b ^ n * (⁅b, a⁆ ^ n * ⁅b, a⁆ ^ (n * (n - 1) / 2)) * b := by
              rw [pow_succ]; simp [mul_assoc]
        _ = a ^ (n + 1) * b ^ n * b * (⁅b, a⁆ ^ n * ⁅b, a⁆ ^ (n * (n - 1) / 2)) := by
              rw [mul_assoc (a ^ (n + 1) * b ^ n), ← (hz3.mul_right hz2).eq, ← mul_assoc (a ^ (n + 1) * b ^ n)]
        _ = a ^ (n + 1) * b ^ (n + 1) * ⁅b, a⁆ ^ ((n + 1) * n / 2) := by
              rw [mul_assoc (a ^ (n + 1)), ← pow_succ b n, ← pow_add, add_comm n (n * (n - 1) / 2),
                htri]

/-- Universal class-2 hyperbolic automorphism constructor:
given `K ≤ G` containing `Z(G)`, elements `a, b` commuting with `K` with `a^n, b^n ∈ K`,
`orderOf ⁅a, b⁆ = n`, unique representation `g = k * a^i * b^j` (`k ∈ K, i, j < n`),
and target pair `a', b'` commuting with `K` with `⁅a', b'⁆ = ⁅a, b⁆`, `(a')^n = a^n`, `(b')^n = b^n`,
produces `φ : MulAut G` fixing `K` pointwise with `φ a = a'` and `φ b = b'`. -/
private noncomputable def mulAutOfHyperbolic {G : Type*} [Group G] [Finite G]
    (hc2 : commutator G ≤ Subgroup.center G)
    {K : Subgroup G} (hZK : Subgroup.center G ≤ K)
    {n : ℕ} (hn : 0 < n) {a b : G}
    (haK : ∀ k ∈ K, k * a = a * k) (hbK : ∀ k ∈ K, k * b = b * k)
    (han : a ^ n ∈ K) (hbn : b ^ n ∈ K)
    (hord : orderOf ⁅a, b⁆ = n)
    (hrepr : ∀ g : G, ∃! t : K × Fin n × Fin n, g = (t.1 : G) * a ^ t.2.1.val * b ^ t.2.2.val)
    {a' b' : G}
    (ha'K : ∀ k ∈ K, k * a' = a' * k) (hb'K : ∀ k ∈ K, k * b' = b' * k)
    (hcomm : ⁅a', b'⁆ = ⁅a, b⁆)
    (ha'n : a' ^ n = a ^ n) (hb'n : b' ^ n = b ^ n) :
    MulAut G := by
  let rep : G → K × Fin n × Fin n := fun g => Classical.choose (hrepr g)
  have hrep_eq : ∀ g : G, g = ((rep g).1 : G) * a ^ (rep g).2.1.val * b ^ (rep g).2.2.val :=
    fun g => (Classical.choose_spec (hrepr g)).1
  have hrep_uniq : ∀ (k : K) (i j : Fin n),
      rep ((k : G) * a ^ i.val * b ^ j.val) = (k, i, j) := fun k i j =>
    ((Classical.choose_spec (hrepr ((k : G) * a ^ i.val * b ^ j.val))).2 (k, i, j) rfl).symm
  let f : G → G := fun g => ((rep g).1 : G) * a' ^ (rep g).2.1.val * b' ^ (rep g).2.2.val
  have haK_pow : ∀ (k : K) (r : ℕ), (k : G) * a ^ r = a ^ r * (k : G) := fun k r =>
    (Commute.pow_right (haK k.1 k.2) r).eq
  have ha'K_pow : ∀ (k : K) (r : ℕ), (k : G) * a' ^ r = a' ^ r * (k : G) := fun k r =>
    (Commute.pow_right (ha'K k.1 k.2) r).eq
  have hbK_pow : ∀ (k : K) (r : ℕ), (k : G) * b ^ r = b ^ r * (k : G) := fun k r =>
    (Commute.pow_right (hbK k.1 k.2) r).eq
  have hb'K_pow : ∀ (k : K) (r : ℕ), (k : G) * b' ^ r = b' ^ r * (k : G) := fun k r =>
    (Commute.pow_right (hb'K k.1 k.2) r).eq
  have hf_kij : ∀ (k : K) (i j : ℕ),
      f ((k : G) * a ^ i * b ^ j) = (k : G) * a' ^ i * b' ^ j := by
    intro k i j
    have hi_div : i = n * (i / n) + i % n := (Nat.div_add_mod i n).symm
    have hj_div : j = n * (j / n) + j % n := (Nat.div_add_mod j n).symm
    have hi_lt : i % n < n := Nat.mod_lt i hn
    have hj_lt : j % n < n := Nat.mod_lt j hn
    let k' : K := k * ⟨a ^ n, han⟩ ^ (i / n) * ⟨b ^ n, hbn⟩ ^ (j / n)
    have hmul : (k : G) * a ^ i * b ^ j = (k' : G) * a ^ (i % n) * b ^ (j % n) := by
      have hcomm_bn : a ^ (i % n) * (b ^ n) ^ (j / n) = (b ^ n) ^ (j / n) * a ^ (i % n) :=
        (haK_pow (⟨b ^ n, hbn⟩ ^ (j / n)) (i % n)).symm
      calc (k : G) * a ^ i * b ^ j
          = (k : G) * ((a ^ n) ^ (i / n) * a ^ (i % n)) *
              ((b ^ n) ^ (j / n) * b ^ (j % n)) := by
              conv_lhs => rw [hi_div, hj_div, pow_add, pow_add, pow_mul, pow_mul]
        _ = (k : G) * (a ^ n) ^ (i / n) * (a ^ (i % n) * (b ^ n) ^ (j / n)) * b ^ (j % n) := by
              simp [mul_assoc]
        _ = (k : G) * (a ^ n) ^ (i / n) * ((b ^ n) ^ (j / n) * a ^ (i % n)) * b ^ (j % n) := by
              rw [hcomm_bn]
        _ = (k' : G) * a ^ (i % n) * b ^ (j % n) := by
              simp [k', mul_assoc]
    rw [hmul]
    change ((rep ((k' : G) * a ^ (⟨i % n, hi_lt⟩ : Fin n).val * b ^ (⟨j % n, hj_lt⟩ : Fin n).val)).1 : G) *
      a' ^ (rep _).2.1.val * b' ^ (rep _).2.2.val = (k : G) * a' ^ i * b' ^ j
    rw [hrep_uniq k' ⟨i % n, hi_lt⟩ ⟨j % n, hj_lt⟩]
    simp only [k', Subgroup.coe_mul, Subgroup.coe_pow]
    have hcomm_bn' : a' ^ (i % n) * (b ^ n) ^ (j / n) = (b ^ n) ^ (j / n) * a' ^ (i % n) :=
      (ha'K_pow (⟨b ^ n, hbn⟩ ^ (j / n)) (i % n)).symm
    calc (k : G) * (a ^ n) ^ (i / n) * (b ^ n) ^ (j / n) * a' ^ (i % n) * b' ^ (j % n)
        = (k : G) * (a ^ n) ^ (i / n) * ((b ^ n) ^ (j / n) * a' ^ (i % n)) * b' ^ (j % n) := by
            simp [mul_assoc]
      _ = (k : G) * (a' ^ n) ^ (i / n) * (a' ^ (i % n) * (b' ^ n) ^ (j / n)) * b' ^ (j % n) := by
            rw [← hcomm_bn', ← ha'n, ← hb'n]
      _ = (k : G) * ((a' ^ n) ^ (i / n) * a' ^ (i % n)) * ((b' ^ n) ^ (j / n) * b' ^ (j % n)) := by
            simp [mul_assoc]
      _ = (k : G) * a' ^ i * b' ^ j := by
            conv_rhs => rw [hi_div, hj_div, pow_add, pow_add, pow_mul, pow_mul]
  have hba_eq : ⁅b', a'⁆ = ⁅b, a⁆ := by
    rw [← commutatorElement_inv, ← commutatorElement_inv a b, hcomm]
  let hom : G →* G :=
    { toFun := f
      map_one' := by simpa using hf_kij 1 0 0
      map_mul' := fun g₁ g₂ => by
        set k₁ := (rep g₁).1
        set i₁ := (rep g₁).2.1
        set j₁ := (rep g₁).2.2
        set k₂ := (rep g₂).1
        set i₂ := (rep g₂).2.1
        set j₂ := (rep g₂).2.2
        have hg₁ : g₁ = (k₁ : G) * a ^ i₁.val * b ^ j₁.val := hrep_eq g₁
        have hg₂ : g₂ = (k₂ : G) * a ^ i₂.val * b ^ j₂.val := hrep_eq g₂
        rw [hg₁, hg₂]
        have hba_pow : b ^ j₁.val * a ^ i₂.val =
            a ^ i₂.val * b ^ j₁.val * ⁅b, a⁆ ^ (j₁.val * i₂.val) := by
          rw [mul_eq_mul_comm hc2 (a ^ i₂.val) (b ^ j₁.val),
            comm_pow_left hc2, comm_pow_right hc2, ← pow_mul, mul_comm i₂.val j₁.val]
        have hba'_pow : b' ^ j₁.val * a' ^ i₂.val =
            a' ^ i₂.val * b' ^ j₁.val * ⁅b, a⁆ ^ (j₁.val * i₂.val) := by
          rw [mul_eq_mul_comm hc2 (a' ^ i₂.val) (b' ^ j₁.val),
            comm_pow_left hc2, comm_pow_right hc2, ← pow_mul, mul_comm i₂.val j₁.val, hba_eq]
        have hzK : ⁅b, a⁆ ^ (j₁.val * i₂.val) ∈ K :=
          hZK (Subgroup.pow_mem _ (comm_mem_center hc2 b a) _)
        have hzc : ∀ x : G, x * ⁅b, a⁆ ^ (j₁.val * i₂.val) = ⁅b, a⁆ ^ (j₁.val * i₂.val) * x :=
          fun x => Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (comm_mem_center hc2 b a) _) x
        let k₁₂ : K := k₁ * k₂ * ⟨⁅b, a⁆ ^ (j₁.val * i₂.val), hzK⟩
        have hprod : ((k₁ : G) * a ^ i₁.val * b ^ j₁.val) * ((k₂ : G) * a ^ i₂.val * b ^ j₂.val) =
            (k₁₂ : G) * a ^ (i₁.val + i₂.val) * b ^ (j₁.val + j₂.val) := by
          calc ((k₁ : G) * a ^ i₁.val * b ^ j₁.val) * ((k₂ : G) * a ^ i₂.val * b ^ j₂.val)
              = (k₁ : G) * a ^ i₁.val * (b ^ j₁.val * (k₂ : G)) * a ^ i₂.val * b ^ j₂.val := by
                  simp [mul_assoc]
            _ = (k₁ : G) * (a ^ i₁.val * (k₂ : G)) * (b ^ j₁.val * a ^ i₂.val) * b ^ j₂.val := by
                  rw [← hbK_pow k₂ j₁.val]; simp [mul_assoc]
            _ = (k₁ : G) * ((k₂ : G) * a ^ i₁.val) *
                  (a ^ i₂.val * b ^ j₁.val * ⁅b, a⁆ ^ (j₁.val * i₂.val)) * b ^ j₂.val := by
                  rw [← haK_pow k₂ i₁.val, hba_pow]
            _ = (k₁ : G) * (k₂ : G) * (a ^ (i₁.val + i₂.val) * b ^ j₁.val *
                  ⁅b, a⁆ ^ (j₁.val * i₂.val)) * b ^ j₂.val := by
                  rw [pow_add]; simp [mul_assoc]
            _ = (k₁₂ : G) * a ^ (i₁.val + i₂.val) * b ^ (j₁.val + j₂.val) := by
                  rw [hzc (a ^ (i₁.val + i₂.val) * b ^ j₁.val), pow_add]
                  simp [k₁₂, mul_assoc, pow_add]
        rw [hprod, hf_kij k₁₂ (i₁.val + i₂.val) (j₁.val + j₂.val),
          hf_kij k₁ i₁.val j₁.val, hf_kij k₂ i₂.val j₂.val]
        calc (k₁₂ : G) * a' ^ (i₁.val + i₂.val) * b' ^ (j₁.val + j₂.val)
            = (k₁ : G) * (k₂ : G) * (⁅b, a⁆ ^ (j₁.val * i₂.val) *
                (a' ^ (i₁.val + i₂.val) * b' ^ j₁.val)) * b' ^ j₂.val := by
                simp [k₁₂, pow_add, mul_assoc]
          _ = (k₁ : G) * ((k₂ : G) * a' ^ i₁.val) *
                (a' ^ i₂.val * b' ^ j₁.val * ⁅b, a⁆ ^ (j₁.val * i₂.val)) * b' ^ j₂.val := by
                rw [← hzc (a' ^ (i₁.val + i₂.val) * b' ^ j₁.val), pow_add]; simp [mul_assoc]
          _ = (k₁ : G) * (a' ^ i₁.val * (k₂ : G)) * (b' ^ j₁.val * a' ^ i₂.val) * b' ^ j₂.val := by
                rw [ha'K_pow k₂ i₁.val, ← hba'_pow]
          _ = (k₁ : G) * a' ^ i₁.val * (b' ^ j₁.val * (k₂ : G)) * a' ^ i₂.val * b' ^ j₂.val := by
                simp only [mul_assoc]
                rw [← mul_assoc (k₂ : G) (b' ^ j₁.val), hb'K_pow k₂ j₁.val, mul_assoc]
          _ = ((k₁ : G) * a' ^ i₁.val * b' ^ j₁.val) *
                ((k₂ : G) * a' ^ i₂.val * b' ^ j₂.val) := by simp [mul_assoc] }
  have hinj : Function.Injective hom := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hgeq := hrep_eq g
    set k := (rep g).1
    set i := (rep g).2.1
    set j := (rep g).2.2
    have hval : (k : G) * a' ^ i.val * b' ^ j.val = 1 := by
      have := hf_kij k i.val j.val
      rw [← hgeq] at this
      exact this.symm.trans hg
    have hj0 : j.val = 0 := by
      have hc1 : ⁅(k : G) * a' ^ i.val * b' ^ j.val, a'⁆ = 1 := by rw [hval]; simp
      rw [comm_mul_left hc2, comm_mul_left hc2, comm_pow_left hc2, comm_pow_left hc2,
        commutatorElement_self, one_pow, mul_one,
        commutatorElement_eq_one_iff_mul_comm.mpr (ha'K k.1 k.2), one_mul, hba_eq] at hc1
      have hord_ba : orderOf ⁅b, a⁆ = n := by
        rw [← commutatorElement_inv, orderOf_inv, hord]
      have hdvd : n ∣ j.val := by
        have h1 : orderOf ⁅b, a⁆ ∣ j.val := orderOf_dvd_of_pow_eq_one hc1
        rwa [hord_ba] at h1
      exact Nat.eq_zero_of_dvd_of_lt hdvd j.isLt
    have hi0 : i.val = 0 := by
      have hc1 : ⁅(k : G) * a' ^ i.val * b' ^ j.val, b'⁆ = 1 := by rw [hval]; simp
      rw [comm_mul_left hc2, comm_mul_left hc2, comm_pow_left hc2, comm_pow_left hc2,
        commutatorElement_self, one_pow, mul_one,
        commutatorElement_eq_one_iff_mul_comm.mpr (hb'K k.1 k.2), one_mul, hcomm] at hc1
      have hdvd : n ∣ i.val := by
        have h1 : orderOf ⁅a, b⁆ ∣ i.val := orderOf_dvd_of_pow_eq_one hc1
        rwa [hord] at h1
      exact Nat.eq_zero_of_dvd_of_lt hdvd i.isLt
    have hk1 : (k : G) = 1 := by simpa [hi0, hj0] using hval
    rw [hgeq, hk1, hi0, hj0]; simp
  exact MulEquiv.ofBijective hom (Finite.injective_iff_bijective.mp hinj)

private lemma mulAutOfHyperbolic_apply_mem {G : Type*} [Group G] [Finite G]
    (hc2 : commutator G ≤ Subgroup.center G)
    {K : Subgroup G} (hZK : Subgroup.center G ≤ K)
    {n : ℕ} (hn : 0 < n) {a b : G}
    (haK : ∀ k ∈ K, k * a = a * k) (hbK : ∀ k ∈ K, k * b = b * k)
    (han : a ^ n ∈ K) (hbn : b ^ n ∈ K) (hord : orderOf ⁅a, b⁆ = n)
    (hrepr : ∀ g : G, ∃! t : K × Fin n × Fin n, g = (t.1 : G) * a ^ t.2.1.val * b ^ t.2.2.val)
    {a' b' : G}
    (ha'K : ∀ k ∈ K, k * a' = a' * k) (hb'K : ∀ k ∈ K, k * b' = b' * k)
    (hcomm : ⁅a', b'⁆ = ⁅a, b⁆) (ha'n : a' ^ n = a ^ n) (hb'n : b' ^ n = b ^ n)
    (k : K) :
    mulAutOfHyperbolic hc2 hZK hn haK hbK han hbn hord hrepr ha'K hb'K hcomm ha'n hb'n (k : G) =
      (k : G) := by
  have hu : Classical.choose (hrepr (k : G)) = (k, ⟨0, hn⟩, ⟨0, hn⟩) :=
    ((Classical.choose_spec (hrepr (k : G))).2 (k, ⟨0, hn⟩, ⟨0, hn⟩) (by simp)).symm
  change ((Classical.choose (hrepr (k : G))).1 : G) * a' ^ (Classical.choose (hrepr (k : G))).2.1.val *
    b' ^ (Classical.choose (hrepr (k : G))).2.2.val = (k : G)
  rw [hu]; simp

private lemma mulAutOfHyperbolic_apply_a {G : Type*} [Group G] [Finite G]
    (hc2 : commutator G ≤ Subgroup.center G)
    {K : Subgroup G} (hZK : Subgroup.center G ≤ K)
    {n : ℕ} (hn : 1 < n) {a b : G}
    (haK : ∀ k ∈ K, k * a = a * k) (hbK : ∀ k ∈ K, k * b = b * k)
    (han : a ^ n ∈ K) (hbn : b ^ n ∈ K) (hord : orderOf ⁅a, b⁆ = n)
    (hrepr : ∀ g : G, ∃! t : K × Fin n × Fin n, g = (t.1 : G) * a ^ t.2.1.val * b ^ t.2.2.val)
    {a' b' : G}
    (ha'K : ∀ k ∈ K, k * a' = a' * k) (hb'K : ∀ k ∈ K, k * b' = b' * k)
    (hcomm : ⁅a', b'⁆ = ⁅a, b⁆) (ha'n : a' ^ n = a ^ n) (hb'n : b' ^ n = b ^ n) :
    mulAutOfHyperbolic hc2 hZK (by omega) haK hbK han hbn hord hrepr ha'K hb'K hcomm ha'n hb'n a =
      a' := by
  have hu : Classical.choose (hrepr a) = (1, ⟨1, hn⟩, ⟨0, by omega⟩) :=
    ((Classical.choose_spec (hrepr a)).2 (1, ⟨1, hn⟩, ⟨0, by omega⟩) (by simp)).symm
  change ((Classical.choose (hrepr a)).1 : G) * a' ^ (Classical.choose (hrepr a)).2.1.val *
    b' ^ (Classical.choose (hrepr a)).2.2.val = a'
  rw [hu]; simp

private lemma mulAutOfHyperbolic_apply_b {G : Type*} [Group G] [Finite G]
    (hc2 : commutator G ≤ Subgroup.center G)
    {K : Subgroup G} (hZK : Subgroup.center G ≤ K)
    {n : ℕ} (hn : 1 < n) {a b : G}
    (haK : ∀ k ∈ K, k * a = a * k) (hbK : ∀ k ∈ K, k * b = b * k)
    (han : a ^ n ∈ K) (hbn : b ^ n ∈ K) (hord : orderOf ⁅a, b⁆ = n)
    (hrepr : ∀ g : G, ∃! t : K × Fin n × Fin n, g = (t.1 : G) * a ^ t.2.1.val * b ^ t.2.2.val)
    {a' b' : G}
    (ha'K : ∀ k ∈ K, k * a' = a' * k) (hb'K : ∀ k ∈ K, k * b' = b' * k)
    (hcomm : ⁅a', b'⁆ = ⁅a, b⁆) (ha'n : a' ^ n = a ^ n) (hb'n : b' ^ n = b ^ n) :
    mulAutOfHyperbolic hc2 hZK (by omega) haK hbK han hbn hord hrepr ha'K hb'K hcomm ha'n hb'n b =
      b' := by
  have hu : Classical.choose (hrepr b) = (1, ⟨0, by omega⟩, ⟨1, hn⟩) :=
    ((Classical.choose_spec (hrepr b)).2 (1, ⟨0, by omega⟩, ⟨1, hn⟩) (by simp)).symm
  change ((Classical.choose (hrepr b)).1 : G) * a' ^ (Classical.choose (hrepr b)).2.1.val *
    b' ^ (Classical.choose (hrepr b)).2.2.val = b'
  rw [hu]; simp

end ClassTwoCore

/-! ## Section 4: Gaschütz's Theorem (1966) & Outer Automorphism Corollary -/

section Gaschutz

private lemma zpow_eq_one_or_self_of_sq_eq_one {G : Type*} [Group G] {x : G}
    (hx : x ^ 2 = 1) (r : ℤ) : x ^ r = 1 ∨ x ^ r = x := by
  have hdiv : (2 : ℤ) * (r / 2) + r % 2 = r := Int.mul_ediv_add_emod r 2
  have h2 : x ^ (2 : ℤ) = 1 := by simpa using hx
  have hrem : r % 2 = 0 ∨ r % 2 = 1 := Int.emod_two_eq_zero_or_one r
  rw [← hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
  rcases hrem with h0 | h1
  · left; rw [h0, zpow_zero]
  · right; rw [h1, zpow_one]

private lemma zpowers_comparable_of_cyclic_pGroup {p : ℕ} (hp : p.Prime)
    {A : Type*} [CommGroup A] [Finite A] (hA : IsPGroup p A) [IsCyclic A]
    (u v : A) : u ∈ Subgroup.zpowers v ∨ v ∈ Subgroup.zpowers u := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k₁, hk₁⟩ := hA.exists_orderOf_eq_pow u
  obtain ⟨k₂, hk₂⟩ := hA.exists_orderOf_eq_pow v
  have hle_of_dvd : ∀ x y : A, orderOf x ∣ orderOf y → x ∈ Subgroup.zpowers y := fun x y hdvd => by
    have hle : Subgroup.zpowers x ≤ Subgroup.zpowers y :=
      IsCyclic.subgroup_le_iff_card_dvd.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers]; exact hdvd)
    exact hle (Subgroup.mem_zpowers x)
  by_cases h12 : k₁ ≤ k₂
  · exact Or.inl (hle_of_dvd u v (by rw [hk₁, hk₂]; exact pow_dvd_pow p h12))
  · exact Or.inr (hle_of_dvd v u (by rw [hk₁, hk₂]; exact pow_dvd_pow p (by omega)))

private lemma exists_unique_repr_of_comm_ne_one {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G]
    (hc2 : commutator G ≤ Subgroup.center G)
    (hpowZ : ∀ g : G, g ^ p ∈ Subgroup.center G)
    (hcardG : Nat.card G = Nat.card (Subgroup.center G) * p * p)
    {a b : G} (hcomm_ne : ⁅a, b⁆ ≠ 1) :
    orderOf ⁅a, b⁆ = p ∧
    ∀ g : G, ∃! t : Subgroup.center G × Fin p × Fin p,
      g = (t.1 : G) * a ^ t.2.1.val * b ^ t.2.2.val := by
  have hcpow : ⁅a, b⁆ ^ p = 1 := by
    rw [← comm_pow_left hc2]
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp (hpowZ a) b).symm)
  have hord : orderOf ⁅a, b⁆ = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hcpow) with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hcomm_ne
    · exact hp'
  refine ⟨hord, ?_⟩
  let F : Subgroup.center G × Fin p × Fin p → G :=
    fun t => (t.1 : G) * a ^ t.2.1.val * b ^ t.2.2.val
  have hFinj : Function.Injective F := by
    rintro ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩ heq
    have hcomm_a : ⁅F (z₁, i₁, j₁), a⁆ = ⁅F (z₂, i₂, j₂), a⁆ := congrArg (fun g => ⁅g, a⁆) heq
    have hca : ∀ (z : Subgroup.center G) (i j : Fin p), ⁅F (z, i, j), a⁆ = ⁅b, a⁆ ^ j.val := by
      intro z i j
      simp only [F, comm_mul_left hc2, comm_pow_left hc2, commutatorElement_self, one_pow, mul_one,
        commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp z.2 a).symm), one_mul]
    rw [hca, hca] at hcomm_a
    have hord_ba : orderOf ⁅b, a⁆ = p := by
      rw [← commutatorElement_inv a b, orderOf_inv, hord]
    have hj_eq : j₁ = j₂ := Fin.ext ((pow_injOn_Iio_orderOf (x := ⁅b, a⁆))
      (by rw [Set.mem_Iio, hord_ba]; exact j₁.isLt)
      (by rw [Set.mem_Iio, hord_ba]; exact j₂.isLt) hcomm_a)
    have hcomm_b : ⁅F (z₁, i₁, j₁), b⁆ = ⁅F (z₂, i₂, j₂), b⁆ := congrArg (fun g => ⁅g, b⁆) heq
    have hcb : ∀ (z : Subgroup.center G) (i j : Fin p), ⁅F (z, i, j), b⁆ = ⁅a, b⁆ ^ i.val := by
      intro z i j
      simp only [F, comm_mul_left hc2, comm_pow_left hc2, commutatorElement_self, one_pow, mul_one,
        commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp z.2 b).symm), one_mul]
    rw [hcb, hcb] at hcomm_b
    have hi_eq : i₁ = i₂ := Fin.ext ((pow_injOn_Iio_orderOf (x := ⁅a, b⁆))
      (by rw [Set.mem_Iio, hord]; exact i₁.isLt)
      (by rw [Set.mem_Iio, hord]; exact i₂.isLt) hcomm_b)
    subst hi_eq; subst hj_eq
    have hz_eq : (z₁ : G) = (z₂ : G) := mul_right_cancel (mul_right_cancel heq)
    exact Prod.ext (Subtype.ext hz_eq) rfl
  have hFbij : Function.Bijective F := by
    let _ := Fintype.ofFinite G
    let _ := Fintype.ofFinite (Subgroup.center G)
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hFinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hcardG, mul_assoc]
  intro g
  obtain ⟨t, ht⟩ := hFbij.2 g
  exact ⟨t, ht.symm, fun t' ht' => hFbij.1 (ht'.symm.trans ht.symm)⟩

/-- Case C of Gaschütz's Theorem: if every maximal subgroup of a non-abelian finite $p$-group `G`
is abelian, then `G` has a non-inner $p$-power automorphism fixing `Z(G)` pointwise. -/
private lemma gaschutz_minimal_nonabelian {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hall_ab : ∀ M : Subgroup G, M.index = p → ∀ x ∈ M, ∀ y ∈ M, x * y = y * x) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧
      (∃ k : ℕ, orderOf φ = p ^ k) ∧ (∀ z ∈ Subgroup.center G, φ z = z) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hG.isNilpotent
  have hnc : ¬ IsCyclic G := fun hcyc => by
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    apply hnonab
    intro a b
    obtain ⟨m, rfl⟩ := hg a
    obtain ⟨n, rfl⟩ := hg b
    exact (Commute.zpow_zpow_self g m n).eq
  obtain ⟨M₁, M₂, hne12, hM₁, hM₂⟩ := (hG.not_isCyclic_iff_exists_ne_index_eq_prime).mp hnc
  have hM₁n : M₁.Normal := normal_of_index_eq_prime hp hG hM₁
  have hM₂n : M₂.Normal := normal_of_index_eq_prime hp hG hM₂
  have hM₁_ab := hall_ab M₁ hM₁
  have hM₂_ab := hall_ab M₂ hM₂
  have hM₂_not_le : ¬ M₂ ≤ M₁ := by
    intro hle
    have hcard_eq : Nat.card M₂ = Nat.card M₁ := by
      have h1 := Subgroup.card_mul_index M₁
      have h2 := Subgroup.card_mul_index M₂
      rw [hM₁] at h1; rw [hM₂] at h2
      exact Nat.eq_of_mul_eq_mul_right hp.pos (h2.trans h1.symm)
    exact hne12 (Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge).symm
  have hM₁_not_le : ¬ M₁ ≤ M₂ := by
    intro hle
    have hcard_eq : Nat.card M₁ = Nat.card M₂ := by
      have h1 := Subgroup.card_mul_index M₁
      have h2 := Subgroup.card_mul_index M₂
      rw [hM₁] at h1; rw [hM₂] at h2
      exact Nat.eq_of_mul_eq_mul_right hp.pos (h1.trans h2.symm)
    exact hne12 (Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge)
  obtain ⟨a₀, ha₀_M₁, ha₀_notM₂⟩ := IsConcreteLE.not_le_iff_exists.mp hM₁_not_le
  obtain ⟨b₀, hb₀_M₂, hb₀_notM₁⟩ := IsConcreteLE.not_le_iff_exists.mp hM₂_not_le
  -- Show Z(G) = M₁ ⊓ M₂.
  have hZ_eq : Subgroup.center G = M₁ ⊓ M₂ := by
    apply le_antisymm
    · have hle_M : ∀ M : Subgroup G, [M.Normal] → M.index = p →
          (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) → Subgroup.center G ≤ M := by
        intro M hMn hM hMab z hz
        by_contra hzM
        apply hnonab
        intro u v
        obtain ⟨⟨mu, ku⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hzM u).exists
        obtain ⟨⟨mv, kv⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hzM v).exists
        have hzc : ∀ w : G, z * w = w * z := fun w => (Subgroup.mem_center_iff.mp hz w).symm
        have hzku : z ^ ku.val * (mv : G) = (mv : G) * z ^ ku.val := (Commute.pow_left (hzc mv.1) ku.val).eq
        have hzkv : z ^ kv.val * (mu : G) = (mu : G) * z ^ kv.val := (Commute.pow_left (hzc mu.1) kv.val).eq
        calc ((mu : G) * z ^ ku.val) * ((mv : G) * z ^ kv.val)
            = (mu : G) * ((mv : G) * z ^ ku.val) * z ^ kv.val := by
                rw [mul_assoc (mu : G), ← mul_assoc (z ^ ku.val), hzku, ← mul_assoc (mu : G)]
          _ = (mv : G) * (mu : G) * (z ^ kv.val * z ^ ku.val) := by
                rw [← mul_assoc (mu : G), hMab mu.1 mu.2 mv.1 mv.2, mul_assoc,
                  ← pow_add, add_comm ku.val kv.val, pow_add]
          _ = ((mv : G) * z ^ kv.val) * ((mu : G) * z ^ ku.val) := by
                rw [mul_assoc (mv : G), ← mul_assoc (mu : G), ← hzkv]; simp [mul_assoc]
      exact le_inf (hle_M M₁ hM₁ hM₁_ab) (hle_M M₂ hM₂ hM₂_ab)
    · intro z ⟨hz1, hz2⟩
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨⟨m₁, j⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM₁ hb₀_notM₁ g).exists
      have hzb : z * b₀ ^ j.val = b₀ ^ j.val * z :=
        (Commute.pow_right (hM₂_ab z hz2 b₀ hb₀_M₂) j.val).eq
      have hzm : z * (m₁ : G) = (m₁ : G) * z := hM₁_ab z hz1 m₁.1 m₁.2
      calc (m₁ : G) * b₀ ^ j.val * z = (m₁ : G) * (z * b₀ ^ j.val) := by rw [mul_assoc, hzb]
        _ = z * ((m₁ : G) * b₀ ^ j.val) := by rw [← mul_assoc, ← hzm, mul_assoc]
  -- Every g^p ∈ Z(G) and [G, G] ≤ Z(G).
  have hpowZ : ∀ g : G, g ^ p ∈ Subgroup.center G := fun g => by
    rw [hZ_eq]
    exact ⟨pow_prime_mem_of_index_eq_prime hM₁ g, pow_prime_mem_of_index_eq_prime hM₂ g⟩
  have hc2 : commutator G ≤ Subgroup.center G := by
    rw [commutator, Subgroup.commutator_le, hZ_eq]
    intro x _ y _
    refine ⟨?_, ?_⟩
    · change ⁅x, y⁆ ∈ M₁
      rw [← QuotientGroup.eq_one_iff]
      have hcard1 : Nat.card (G ⧸ M₁) = p := by rw [← Subgroup.index_eq_card, hM₁]
      have : IsCyclic (G ⧸ M₁) := isCyclic_of_prime_card hcard1
      have hcomm1 : ∀ u v : G ⧸ M₁, u * v = v * u := fun u v => by
        obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ M₁)
        obtain ⟨m, rfl⟩ := hq u; obtain ⟨n, rfl⟩ := hq v
        exact (Commute.zpow_zpow_self q m n).eq
      simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hcomm1 (QuotientGroup.mk x) (QuotientGroup.mk y)]; group
    · change ⁅x, y⁆ ∈ M₂
      rw [← QuotientGroup.eq_one_iff]
      have hcard2 : Nat.card (G ⧸ M₂) = p := by rw [← Subgroup.index_eq_card, hM₂]
      have : IsCyclic (G ⧸ M₂) := isCyclic_of_prime_card hcard2
      have hcomm2 : ∀ u v : G ⧸ M₂, u * v = v * u := fun u v => by
        obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ M₂)
        obtain ⟨m, rfl⟩ := hq u; obtain ⟨n, rfl⟩ := hq v
        exact (Commute.zpow_zpow_self q m n).eq
      simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hcomm2 (QuotientGroup.mk x) (QuotientGroup.mk y)]; group
  -- Show Nat.card G = Nat.card Z(G) * p * p and ⁅a₀, b₀⁆ ≠ 1!
  have hM1_Z_idx : ((M₁ ⊓ M₂).subgroupOf M₁).index = p := by
    -- Inject M₁ ⧸ (M₁ ⊓ M₂) → G ⧸ M₂; since a₀ ∈ M₁ \ M₂ it is nontrivial, and G ⧸ M₂ has prime card p!
    let φ : M₁ →* G ⧸ M₂ := (QuotientGroup.mk' M₂).comp M₁.subtype
    have hker : φ.ker = (M₁ ⊓ M₂).subgroupOf M₁ := by
      ext ⟨x, hx⟩
      change (QuotientGroup.mk x : G ⧸ M₂) = 1 ↔ x ∈ M₁ ∧ x ∈ M₂
      rw [QuotientGroup.eq_one_iff]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    have hsurj : Function.Surjective φ := by
      have hcard2 : Nat.card (G ⧸ M₂) = p := by rw [← Subgroup.index_eq_card, hM₂]
      have hdvd : Nat.card φ.range ∣ p := hcard2 ▸ Subgroup.card_subgroup_dvd_card φ.range
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · exfalso
        have : Subsingleton φ.range := Finite.card_le_one_iff_subsingleton.mp h1.le
        have hmem : φ ⟨a₀, ha₀_M₁⟩ ∈ φ.range := ⟨⟨a₀, ha₀_M₁⟩, rfl⟩
        have heq : (⟨φ ⟨a₀, ha₀_M₁⟩, hmem⟩ : φ.range) = 1 := Subsingleton.elim _ _
        have : (QuotientGroup.mk a₀ : G ⧸ M₂) = 1 := congrArg Subtype.val heq
        exact ha₀_notM₂ ((QuotientGroup.eq_one_iff _).mp this)
      · have htop : φ.range = ⊤ := Subgroup.eq_top_of_card_eq _ (hp'.trans hcard2.symm)
        intro q
        have : q ∈ φ.range := htop.symm ▸ Subgroup.mem_top q
        exact this
    rw [← hker, Subgroup.index_eq_card]
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    rw [heq, ← Subgroup.index_eq_card, hM₂]
  have hcardG : Nat.card G = Nat.card (Subgroup.center G) * p * p := by
    have h1 := Subgroup.card_mul_index M₁
    have h2 := Subgroup.card_mul_index ((M₁ ⊓ M₂).subgroupOf M₁)
    have hcard_inf : Nat.card ((M₁ ⊓ M₂).subgroupOf M₁) = Nat.card (Subgroup.center G) := by
      rw [hZ_eq]
      exact Nat.card_congr
        { toFun := fun ⟨⟨x, hx1⟩, hx⟩ => ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, hx.1⟩, hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hM₁] at h1; rw [hM1_Z_idx, hcard_inf] at h2
    rw [← h1, ← h2]
  have hcomm_ne : ⁅a₀, b₀⁆ ≠ 1 := by
    intro h1
    have hab : a₀ * b₀ = b₀ * a₀ := commutatorElement_eq_one_iff_mul_comm.mp h1
    have haZ : a₀ ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨⟨m₁, j⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM₁ hb₀_notM₁ g).exists
      have ham : a₀ * (m₁ : G) = (m₁ : G) * a₀ := hM₁_ab a₀ ha₀_M₁ m₁.1 m₁.2
      have habj : a₀ * b₀ ^ j.val = b₀ ^ j.val * a₀ := (Commute.pow_right hab j.val).eq
      calc (m₁ : G) * b₀ ^ j.val * a₀ = (m₁ : G) * (a₀ * b₀ ^ j.val) := by rw [mul_assoc, habj]
        _ = a₀ * ((m₁ : G) * b₀ ^ j.val) := by rw [← mul_assoc, ← ham, mul_assoc]
    rw [hZ_eq] at haZ
    exact ha₀_notM₂ haZ.2
  -- Now split into Subcase C1 (Ω₁(Z(G)) ≠ ⟨c⟩) and Subcase C2 (Z(G) cyclic)!
  obtain ⟨hord_c, hrepr₀⟩ := exists_unique_repr_of_comm_ne_one hp hc2 hpowZ hcardG hcomm_ne
  let c := ⁅a₀, b₀⁆
  by_cases hC1 : ∃ w ∈ Subgroup.center G, w ^ p = 1 ∧ w ∉ Subgroup.zpowers c
  · obtain ⟨w, hwZ, hwp, hw_notc⟩ := hC1
    have haK : ∀ k ∈ Subgroup.center G, k * a₀ = a₀ * k := fun k hk => (Subgroup.mem_center_iff.mp hk a₀).symm
    have hbK : ∀ k ∈ Subgroup.center G, k * b₀ = b₀ * k := fun k hk => (Subgroup.mem_center_iff.mp hk b₀).symm
    have ha'K : ∀ k ∈ Subgroup.center G, k * (a₀ * w) = (a₀ * w) * k :=
      fun k hk => (Subgroup.mem_center_iff.mp hk (a₀ * w)).symm
    have hcomm' : ⁅a₀ * w, b₀⁆ = ⁅a₀, b₀⁆ := by
      rw [comm_mul_left hc2, commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp hwZ b₀).symm),
        mul_one]
    have ha'p : (a₀ * w) ^ p = a₀ ^ p := by
      rw [Commute.mul_pow (Subgroup.mem_center_iff.mp hwZ a₀), hwp, mul_one]
    let φ := mulAutOfHyperbolic hc2 le_rfl hp.pos haK hbK (hpowZ a₀) (hpowZ b₀) hord_c hrepr₀
      ha'K hbK hcomm' ha'p rfl
    have hφZ : ∀ z ∈ Subgroup.center G, φ z = z := fun z hz =>
      mulAutOfHyperbolic_apply_mem hc2 le_rfl hp.pos haK hbK (hpowZ a₀) (hpowZ b₀) hord_c hrepr₀
        ha'K hbK hcomm' ha'p rfl ⟨z, hz⟩
    have hφa : φ a₀ = a₀ * w :=
      mulAutOfHyperbolic_apply_a hc2 le_rfl hp.one_lt haK hbK (hpowZ a₀) (hpowZ b₀) hord_c hrepr₀
        ha'K hbK hcomm' ha'p rfl
    have hφb : φ b₀ = b₀ :=
      mulAutOfHyperbolic_apply_b hc2 le_rfl hp.one_lt haK hbK (hpowZ a₀) (hpowZ b₀) hord_c hrepr₀
        ha'K hbK hcomm' ha'p rfl
    have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
      rintro ⟨u, hu⟩
      have hua : u * a₀ * u⁻¹ = a₀ * w := by
        have := MulEquiv.ext_iff.mp hu a₀
        simpa [MulAut.conj_apply, hφa] using this
      have hwu : ⁅u, a₀⁆ = w := by
        rw [commutatorElement_def, hua, Subgroup.mem_center_iff.mp hwZ a₀, mul_inv_cancel_right]
      obtain ⟨⟨zu, iu, ju⟩, rfl⟩ := (hrepr₀ u).exists
      rw [comm_mul_left hc2, comm_mul_left hc2,
        commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp zu.2 a₀).symm),
        one_mul, comm_pow_left hc2, commutatorElement_self, one_pow, one_mul,
        comm_pow_left hc2, ← commutatorElement_inv a₀ b₀, inv_pow] at hwu
      apply hw_notc
      rw [← hwu]
      exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) _)
    have hφpow : φ ^ p = 1 := by
      have hiter : ∀ k : ℕ, (φ ^ k) a₀ = a₀ * w ^ k := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', MulAut.mul_apply, ih, map_mul, hφa, hφZ (w ^ k) (Subgroup.pow_mem _ hwZ k),
              mul_assoc, ← pow_succ']
      have hiter_b : ∀ k : ℕ, (φ ^ k) b₀ = b₀ := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hφb]
      have hiter_Z : ∀ k : ℕ, ∀ z ∈ Subgroup.center G, (φ ^ k) z = z := by
        intro k; induction k with
        | zero => intro z _; simp
        | succ k ih => intro z hz; rw [pow_succ', MulAut.mul_apply, ih z hz, hφZ z hz]
      ext g
      obtain ⟨⟨zg, ig, jg⟩, rfl⟩ := (hrepr₀ g).exists
      simp only [MulAut.one_apply, map_mul, map_pow, hiter_Z p zg.1 zg.2, hiter p, hwp, mul_one,
        hiter_b p]
    refine ⟨φ, hnot_inn, ⟨1, ?_⟩, hφZ⟩
    rw [pow_one]
    exact (nonInner_orderOf_eq_prime_iff hp hnot_inn).mpr hφpow
  · -- Subcase C2: Ω₁(Z(G)) ≤ ⟨c⟩, so Z(G) is cyclic!
    push Not at hC1
    have hω_le : Nat.card {z : Subgroup.center G // z ^ p = 1} ≤ p := by
      let f : {z : Subgroup.center G // z ^ p = 1} → Subgroup.zpowers c := fun z =>
        ⟨z.1.1, hC1 z.1.1 z.1.2 (congrArg Subtype.val z.2)⟩
      have hfinj : Function.Injective f := fun x y hxy =>
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : Subgroup.zpowers c → G) hxy))
      calc Nat.card {z : Subgroup.center G // z ^ p = 1}
          ≤ Nat.card (Subgroup.zpowers c) := Nat.card_le_card_of_injective f hfinj
        _ = p := by rw [Nat.card_zpowers, hord_c]
    have hZ_p : IsPGroup p (Subgroup.center G) := hG.to_subgroup _
    have hZ_cyc : IsCyclic (Subgroup.center G) := isCyclic_of_card_omega1_le hp hZ_p hω_le
    -- Choose (a, b) ∈ {(a₀, b₀), (b₀, a₀)} with b^p ∈ zpowers (a^p)!
    have hex_ab : ∃ a b : G, ⁅a, b⁆ ≠ 1 ∧
        (⟨b ^ p, hpowZ b⟩ : Subgroup.center G) ∈ Subgroup.zpowers (⟨a ^ p, hpowZ a⟩ : Subgroup.center G) := by
      rcases zpowers_comparable_of_cyclic_pGroup hp hZ_p ⟨a₀ ^ p, hpowZ a₀⟩ ⟨b₀ ^ p, hpowZ b₀⟩ with h | h
      · refine ⟨b₀, a₀, ?_, h⟩
        intro h1; apply hcomm_ne; rw [← commutatorElement_inv, h1, inv_one]
      · exact ⟨a₀, b₀, hcomm_ne, h⟩
    obtain ⟨a, b, hab_ne, ⟨k, hk⟩⟩ := hex_ab
    have hbp_eq : (a ^ p) ^ k = b ^ p := congrArg Subtype.val hk
    let b₁ : G := b * a ^ (-k)
    have hab₁_ne : ⁅a, b₁⁆ ≠ 1 := by
      have : ⁅a, b₁⁆ = ⁅a, b⁆ := by
        simp only [b₁, comm_mul_right hc2, comm_zpow_right hc2, commutatorElement_self, one_zpow,
          mul_one]
      rw [this]; exact hab_ne
    have hord₁ : orderOf ⁅a, b₁⁆ = p := (exists_unique_repr_of_comm_ne_one hp hc2 hpowZ hcardG hab₁_ne).1
    have hrepr₁ := (exists_unique_repr_of_comm_ne_one hp hc2 hpowZ hcardG hab₁_ne).2
    have hb₁_pow : b₁ ^ p = ⁅a ^ (-k), b⁆ ^ (p * (p - 1) / 2) := by
      rw [mul_pow_class2 hc2 b (a ^ (-k)) p]
      have h1 : b ^ p * (a ^ (-k)) ^ p = 1 := by
        have ha : (a ^ (-k)) ^ p = ((a ^ p) ^ k)⁻¹ := by
          rw [← zpow_natCast (a ^ (-k)), ← zpow_mul, mul_comm (-k), zpow_mul, zpow_natCast,
            zpow_neg]
        rw [ha, hbp_eq, mul_inv_cancel]
      rw [h1, one_mul]
    by_cases hp2 : p = 2
    · -- p = 2: find (u, v) with ⁅u, v⁆ ≠ 1 and v^2 = ⁅u, v⁆!
      subst hp2
      have hpow2 : ∀ x : G, ⁅x, b₁⁆ ^ 2 = 1 := fun x => by
        rw [← comm_pow_left hc2]
        exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp (hpowZ x) b₁).symm)
      let c₁ := ⁅a, b₁⁆
      have hc₁_ord : orderOf c₁ = 2 := hord₁
      have hc₁_sq : c₁ ^ 2 = 1 := by rw [← hc₁_ord]; exact pow_orderOf_eq_one c₁
      have hc₁_Z : c₁ ∈ Subgroup.center G := comm_mem_center hc2 a b₁
      have hba₁ : ⁅b₁, a⁆ = c₁ := by
        rw [← commutatorElement_inv a b₁]
        exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hc₁_sq)
      have hb₁_sq_cases : b₁ ^ 2 = 1 ∨ b₁ ^ 2 = c₁ := by
        have hab_eq_c₁ : ⁅a, b⁆ = c₁ := by
          simp only [c₁, b₁, comm_mul_right hc2, comm_zpow_right hc2, commutatorElement_self,
            one_zpow, mul_one]
        rw [hb₁_pow]
        simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, pow_one, comm_zpow_left hc2,
          hab_eq_c₁]
        exact zpow_eq_one_or_self_of_sq_eq_one hc₁_sq (-k)
      -- Construct (u, v) with ⁅u, v⁆ = c₁ and v^2 = c₁!
      have hex_uv : ∃ u v : G, ⁅u, v⁆ = c₁ ∧ v ^ 2 = c₁ := by
        rcases hb₁_sq_cases with hb1 | hbc
        · by_cases hZgt2 : 2 < Nat.card (Subgroup.center G)
          · -- Cyclic 2-group of card 2^m ≥ 4 has an element z₁ with z₁^2 = c₁!
            obtain ⟨z₀, hz₀⟩ := hZ_cyc.exists_generator
            have hord_z₀ : orderOf z₀ = Nat.card (Subgroup.center G) :=
              orderOf_eq_card_of_forall_mem_zpowers hz₀
            obtain ⟨m, hm⟩ := hZ_p.exists_card_eq
            have hm2 : 2 ≤ m := by
              by_contra hlt; push Not at hlt
              have : m ≤ 1 := by omega
              have : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
              omega
            let z₁ : Subgroup.center G := z₀ ^ (2 ^ (m - 2))
            have hz₁_sq_ord : orderOf (z₁ ^ 2) = 2 := by
              have hpow : z₁ ^ 2 = z₀ ^ (2 ^ (m - 1)) := by
                simp only [z₁, ← pow_mul]
                congr 1
                rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
              rw [hpow, orderOf_pow' z₀ (by positivity)]
              rw [hord_z₀, hm]
              have hdvd : 2 ^ (m - 1) ∣ 2 ^ m := pow_dvd_pow 2 (Nat.sub_le m 1)
              rw [Nat.gcd_eq_right hdvd]
              have hmul : 2 ^ m = 2 ^ (m - 1) * 2 := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
            have hz₁_sq_eq : (z₁ ^ 2 : Subgroup.center G).1 = c₁ := by
              have hmem_c : (z₁ ^ 2 : Subgroup.center G).1 ∈ Subgroup.zpowers c :=
                hC1 (z₁ ^ 2).1 (z₁ ^ 2).2 (by
                  have := pow_orderOf_eq_one (z₁ ^ 2)
                  rw [hz₁_sq_ord] at this
                  exact congrArg Subtype.val this)
              have hc₁_mem_c : c₁ ∈ Subgroup.zpowers c := hC1 c₁ hc₁_Z hc₁_sq
              have hne1 : (z₁ ^ 2 : Subgroup.center G).1 ≠ 1 := by
                intro h
                have : orderOf (z₁ ^ 2) = 1 := orderOf_eq_one_iff.mpr (Subtype.ext h)
                omega
              -- Both (z₁^2).1 and c₁ are non-identity elements in ⟨c⟩ (order 2), hence equal!
              have huniq2 : ∀ x ∈ Subgroup.zpowers c, x ≠ 1 → x = c := by
                intro x hx hx1
                obtain ⟨r, rfl⟩ := hx
                have hc_sq : c ^ 2 = 1 := by
                  have := pow_orderOf_eq_one c; rwa [hord_c] at this
                exact (zpow_eq_one_or_self_of_sq_eq_one hc_sq r).resolve_left hx1
              exact (huniq2 _ hmem_c hne1).trans (huniq2 _ hc₁_mem_c hab₁_ne).symm
            refine ⟨a, z₁.1 * b₁, ?_, ?_⟩
            · rw [comm_mul_right hc2,
                commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp z₁.2 a),
                one_mul]
            · rw [Commute.mul_pow (Subgroup.mem_center_iff.mp z₁.2 b₁).symm, hb1, mul_one]
              exact hz₁_sq_eq
          · -- Nat.card Z(G) = 2, so Z(G) = {1, c₁}!
            have hZ2 : ∀ z ∈ Subgroup.center G, z = 1 ∨ z = c₁ := by
              intro z hz
              have hcard_le : Nat.card (Subgroup.center G) ≤ 2 := by omega
              have hcard_z : Nat.card (Subgroup.zpowers (⟨c₁, hc₁_Z⟩ : Subgroup.center G)) = 2 := by
                rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, hc₁_ord]
              have htop : Subgroup.zpowers (⟨c₁, hc₁_Z⟩ : Subgroup.center G) = ⊤ :=
                Subgroup.eq_top_of_card_eq _ (by
                  have hge : 2 ≤ Nat.card (Subgroup.center G) :=
                    hcard_z ▸ Subgroup.card_le_card_group _
                  omega)
              have hmem : (⟨z, hz⟩ : Subgroup.center G) ∈ Subgroup.zpowers ⟨c₁, hc₁_Z⟩ :=
                htop.symm ▸ Subgroup.mem_top _
              obtain ⟨r, hr⟩ := hmem
              have hzr : c₁ ^ r = z := congrArg Subtype.val hr
              rw [← hzr]
              exact zpow_eq_one_or_self_of_sq_eq_one hc₁_sq r
            rcases hZ2 (a ^ 2) (hpowZ a) with ha1 | hac
            · refine ⟨a, a * b₁, ?_, ?_⟩
              · rw [comm_mul_right hc2, commutatorElement_self, one_mul]
              · rw [mul_pow_class2 hc2 a b₁ 2, ha1, hb1, one_mul, one_mul]
                simp [hba₁]
            · exact ⟨b₁, a, hba₁, hac⟩
        · exact ⟨a, b₁, rfl, hbc⟩
      obtain ⟨u, v, huv_c, hv_sq⟩ := hex_uv
      have huv_ne : ⁅u, v⁆ ≠ 1 := huv_c ▸ hab₁_ne
      obtain ⟨hord_uv, hrepr_uv⟩ := exists_unique_repr_of_comm_ne_one hp hc2 hpowZ hcardG huv_ne
      have huK : ∀ k ∈ Subgroup.center G, k * u = u * k := fun k hk => (Subgroup.mem_center_iff.mp hk u).symm
      have hvK : ∀ k ∈ Subgroup.center G, k * v = v * k := fun k hk => (Subgroup.mem_center_iff.mp hk v).symm
      have huvK : ∀ k ∈ Subgroup.center G, k * (u * v) = (u * v) * k :=
        fun k hk => (Subgroup.mem_center_iff.mp hk (u * v)).symm
      have hcomm' : ⁅u * v, v⁆ = ⁅u, v⁆ := by
        rw [comm_mul_left hc2, commutatorElement_self, mul_one]
      have hvu_c : ⁅v, u⁆ = c₁ := by
        rw [← commutatorElement_inv u v, huv_c]
        exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hc₁_sq)
      have huv_sq : (u * v) ^ 2 = u ^ 2 := by
        rw [mul_pow_class2 hc2 u v 2, hv_sq, hvu_c]
        simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, pow_one, mul_assoc]
        have : c₁ * c₁ = 1 := by simpa [sq] using hc₁_sq
        rw [this, mul_one]
      let φ := mulAutOfHyperbolic hc2 le_rfl (by omega) huK hvK (hpowZ u) (hpowZ v) hord_uv hrepr_uv
        huvK hvK hcomm' huv_sq rfl
      have hφZ : ∀ z ∈ Subgroup.center G, φ z = z := fun z hz =>
        mulAutOfHyperbolic_apply_mem hc2 le_rfl (by omega) huK hvK (hpowZ u) (hpowZ v) hord_uv
          hrepr_uv huvK hvK hcomm' huv_sq rfl ⟨z, hz⟩
      have hφu : φ u = u * v :=
        mulAutOfHyperbolic_apply_a hc2 le_rfl (by omega) huK hvK (hpowZ u) (hpowZ v) hord_uv
          hrepr_uv huvK hvK hcomm' huv_sq rfl
      have hφv : φ v = v :=
        mulAutOfHyperbolic_apply_b hc2 le_rfl (by omega) huK hvK (hpowZ u) (hpowZ v) hord_uv
          hrepr_uv huvK hvK hcomm' huv_sq rfl
      have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
        rintro ⟨w, hw⟩
        have hwu : w * u * w⁻¹ = u * v := by
          have := MulEquiv.ext_iff.mp hw u
          simpa [MulAut.conj_apply, hφu] using this
        have hvZ : v ∈ Subgroup.center G := by
          have hcomm_mem : ⁅w, u⁆ ∈ Subgroup.center G := comm_mem_center hc2 w u
          have hv_eq : v = ⁅w, u⁆ := by
            have hwu' : w * u * w⁻¹ = u * ⁅w, u⁆ := by
              calc w * u * w⁻¹ = ⁅w, u⁆ * u := by simp [commutatorElement_def]
                _ = u * ⁅w, u⁆ := (Subgroup.mem_center_iff.mp hcomm_mem u).symm
            rw [hwu'] at hwu
            exact mul_left_cancel hwu.symm
          rw [hv_eq]; exact hcomm_mem
        exact huv_ne (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hvZ u))
      have hφ4 : φ ^ 4 = 1 := by
        have hφ2u : (φ ^ 2) u = u * c₁ := by
          rw [pow_two, MulAut.mul_apply, hφu, map_mul, hφu, hφv, mul_assoc, ← pow_two, hv_sq]
        have hφ4u : (φ ^ 4) u = u := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, MulAut.mul_apply, hφ2u, map_mul, hφ2u,
            pow_two, MulAut.mul_apply, hφZ c₁ hc₁_Z, hφZ c₁ hc₁_Z, mul_assoc]
          have : c₁ * c₁ = 1 := by simpa [sq] using hc₁_sq
          rw [this, mul_one]
        have hφ4v : (φ ^ 4) v = v := by
          have hiter : ∀ k : ℕ, (φ ^ k) v = v := fun k => by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hφv]
          exact hiter 4
        have hφ4Z : ∀ z ∈ Subgroup.center G, (φ ^ 4) z = z := fun z hz => by
          have hiter : ∀ k : ℕ, (φ ^ k) z = z := fun k => by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hφZ z hz]
          exact hiter 4
        ext g
        obtain ⟨⟨zg, ig, jg⟩, rfl⟩ := (hrepr_uv g).exists
        simp only [MulAut.one_apply, map_mul, map_pow, hφ4Z zg.1 zg.2, hφ4u, hφ4v]
      have hdvd4 : orderOf φ ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one (by simpa using hφ4)
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd4
      exact ⟨φ, hnot_inn, ⟨k, hk⟩, hφZ⟩
    · -- p odd: b₁ ^ p = 1, define φ(a) = a * b₁, φ(b₁) = b₁, φ|_Z = id!
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hdvd_tri : p ∣ p * (p - 1) / 2 := by
        obtain ⟨t, ht⟩ := hp_odd
        refine ⟨t, ?_⟩
        have hmul : p * (p - 1) = 2 * (p * t) := by
          have : p - 1 = 2 * t := by omega
          rw [this]; ring
        rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
      have hb₁_p1 : b₁ ^ p = 1 := by
        rw [hb₁_pow]
        obtain ⟨q, hq⟩ := hdvd_tri
        rw [hq, pow_mul, ← comm_pow_left hc2]
        have h1 : ⁅(a ^ (-k)) ^ p, b⁆ = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm (-k), zpow_mul, zpow_natCast]
          exact commutatorElement_eq_one_iff_mul_comm.mpr
            ((Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ (hpowZ a) (-k)) b).symm)
        rw [h1, one_pow]
      have haK : ∀ k ∈ Subgroup.center G, k * a = a * k := fun k hk => (Subgroup.mem_center_iff.mp hk a).symm
      have hbK : ∀ k ∈ Subgroup.center G, k * b₁ = b₁ * k := fun k hk => (Subgroup.mem_center_iff.mp hk b₁).symm
      have habK : ∀ k ∈ Subgroup.center G, k * (a * b₁) = (a * b₁) * k :=
        fun k hk => (Subgroup.mem_center_iff.mp hk (a * b₁)).symm
      have hcomm' : ⁅a * b₁, b₁⁆ = ⁅a, b₁⁆ := by
        rw [comm_mul_left hc2, commutatorElement_self, mul_one]
      have hab_pow : (a * b₁) ^ p = a ^ p := by
        rw [mul_pow_class2 hc2 a b₁ p, hb₁_p1, mul_one]
        obtain ⟨q, hq⟩ := hdvd_tri
        rw [hq, pow_mul, ← comm_pow_left hc2]
        have h1 : ⁅b₁ ^ p, a⁆ = 1 := by rw [hb₁_p1, commutatorElement_one_left]
        rw [h1, one_pow, mul_one]
      let φ := mulAutOfHyperbolic hc2 le_rfl hp.pos haK hbK (hpowZ a) (hpowZ b₁) hord₁ hrepr₁
        habK hbK hcomm' hab_pow rfl
      have hφZ : ∀ z ∈ Subgroup.center G, φ z = z := fun z hz =>
        mulAutOfHyperbolic_apply_mem hc2 le_rfl hp.pos haK hbK (hpowZ a) (hpowZ b₁) hord₁ hrepr₁
          habK hbK hcomm' hab_pow rfl ⟨z, hz⟩
      have hφa : φ a = a * b₁ :=
        mulAutOfHyperbolic_apply_a hc2 le_rfl hp.one_lt haK hbK (hpowZ a) (hpowZ b₁) hord₁ hrepr₁
          habK hbK hcomm' hab_pow rfl
      have hφb : φ b₁ = b₁ :=
        mulAutOfHyperbolic_apply_b hc2 le_rfl hp.one_lt haK hbK (hpowZ a) (hpowZ b₁) hord₁ hrepr₁
          habK hbK hcomm' hab_pow rfl
      have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
        rintro ⟨w, hw⟩
        have hwa : w * a * w⁻¹ = a * b₁ := by
          have := MulEquiv.ext_iff.mp hw a
          simpa [MulAut.conj_apply, hφa] using this
        have hcomm_mem : ⁅w, a⁆ ∈ Subgroup.center G := comm_mem_center hc2 w a
        have hb₁Z : b₁ ∈ Subgroup.center G := by
          have : w * a * w⁻¹ = a * ⁅w, a⁆ := by
            calc w * a * w⁻¹ = ⁅w, a⁆ * a := by simp [commutatorElement_def]
              _ = a * ⁅w, a⁆ := (Subgroup.mem_center_iff.mp hcomm_mem a).symm
          rw [this] at hwa
          have hb₁_eq : b₁ = ⁅w, a⁆ := mul_left_cancel hwa.symm
          rw [hb₁_eq]; exact hcomm_mem
        exact hab₁_ne (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hb₁Z a))
      have hφp : φ ^ p = 1 := by
        have hiter_a : ∀ k : ℕ, (φ ^ k) a = a * b₁ ^ k := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, map_mul, hφa, map_pow, hφb, mul_assoc, ← pow_succ']
        have hiter_b : ∀ k : ℕ, (φ ^ k) b₁ = b₁ := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hφb]
        have hiter_Z : ∀ k : ℕ, ∀ z ∈ Subgroup.center G, (φ ^ k) z = z := fun k => by
          induction k with
          | zero => intro z _; simp
          | succ k ih => intro z hz; rw [pow_succ', MulAut.mul_apply, ih z hz, hφZ z hz]
        ext g
        obtain ⟨⟨zg, ig, jg⟩, rfl⟩ := (hrepr₁ g).exists
        simp only [MulAut.one_apply, map_mul, map_pow, hiter_Z p zg.1 zg.2, hiter_a p, hb₁_p1,
          mul_one, hiter_b p]
      refine ⟨φ, hnot_inn, ⟨1, ?_⟩, hφZ⟩
      rw [pow_one]
      exact (nonInner_orderOf_eq_prime_iff hp hnot_inn).mpr hφp

/-- Helper: `(c * y)^k = (∏_{i < k} τ^i(c)) * y^k` whenever `c ∈ Z(M)` and `y` induces `τ` on `Z(M)`. -/
private lemma mul_pow_norm_formula {G : Type*} [Group G] {M : Subgroup G}
    (τA : MulAut (Subgroup.center M)) {y : G}
    (hτy : ∀ a : Subgroup.center M, ((τA a : M) : G) = y * (a.1 : G) * y⁻¹)
    (c : Subgroup.center M) :
    ∀ k : ℕ,
      ((c.1 : G) * y) ^ k = ((∏ i ∈ Finset.range k, (τA ^ i) c : Subgroup.center M).1 : G) * y ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ih]
      have hcomm : y * ((∏ i ∈ Finset.range k, (τA ^ i) c : Subgroup.center M).1 : G) =
          ((τA (∏ i ∈ Finset.range k, (τA ^ i) c) : Subgroup.center M).1 : G) * y := by
        rw [hτy]; group
      calc ((c.1 : G) * y) * (((∏ i ∈ Finset.range k, (τA ^ i) c : Subgroup.center M).1 : G) * y ^ k)
          = (c.1 : G) * (y * ((∏ i ∈ Finset.range k, (τA ^ i) c : Subgroup.center M).1 : G)) * y ^ k := by
              simp [mul_assoc]
        _ = (c.1 : G) * (((τA (∏ i ∈ Finset.range k, (τA ^ i) c) : Subgroup.center M).1 : G) * y) * y ^ k := by
              rw [hcomm]
        _ = ((c * τA (∏ i ∈ Finset.range k, (τA ^ i) c) : Subgroup.center M).1 : G) * y ^ (k + 1) := by
              rw [pow_succ']; simp [mul_assoc]
        _ = ((∏ i ∈ Finset.range (k + 1), (τA ^ i) c : Subgroup.center M).1 : G) * y ^ (k + 1) := by
              congr 3
              rw [Finset.prod_range_succ', map_prod]
              simp only [pow_zero, MulAut.one_apply, pow_succ', MulAut.mul_apply]
              exact mul_comm _ _

/-- Strong Gaschütz / Schmid Theorem (1966 / 1976): every non-abelian finite $p$-group `G`
admits a non-inner automorphism of $p$-power order that fixes `Z(G)` pointwise. -/
private theorem gaschutz_strong {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G],
      Nat.card G = n → IsPGroup p G → (¬ ∀ a b : G, a * b = b * a) →
      ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧
        (∃ k : ℕ, orderOf φ = p ^ k) ∧ (∀ z ∈ Subgroup.center G, φ z = z) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro G _ _ hcard hG hnonab
      have : Fact p.Prime := ⟨hp⟩
      have : Nontrivial G := nontrivial_of_not_comm hnonab
      -- Case A: some maximal subgroup M has C_G(M) ≰ M.
      by_cases hCaseA : ∃ M : Subgroup G, M.index = p ∧ ¬ Subgroup.centralizer (M : Set G) ≤ M
      · obtain ⟨M, hM, hC_not⟩ := hCaseA
        have hMn : M.Normal := normal_of_index_eq_prime hp hG hM
        obtain ⟨x, hxC, hxM⟩ := IsConcreteLE.not_le_iff_exists.mp hC_not
        have hxZ : x ∈ Subgroup.center G := by
          rw [Subgroup.mem_center_iff]
          intro g
          obtain ⟨⟨m, k⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hxM g).exists
          have hxm : m.1 * x = x * m.1 := hxC m.1 m.2
          calc (m : G) * x ^ k.val * x = (m : G) * (x * x ^ k.val) := by
                rw [mul_assoc, ← pow_succ, ← pow_succ']
            _ = x * ((m : G) * x ^ k.val) := by rw [← mul_assoc, hxm, mul_assoc]
        have hM_nonab : ¬ ∀ a b : M, a * b = b * a := by
          intro hMab; apply hnonab; intro u v
          obtain ⟨⟨mu, ku⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hxM u).exists
          obtain ⟨⟨mv, kv⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hxM v).exists
          have hxc : ∀ w : G, x * w = w * x := fun w => (Subgroup.mem_center_iff.mp hxZ w).symm
          have hxku : x ^ ku.val * (mv : G) = (mv : G) * x ^ ku.val := (Commute.pow_left (hxc mv.1) ku.val).eq
          have hxkv : x ^ kv.val * (mu : G) = (mu : G) * x ^ kv.val := (Commute.pow_left (hxc mu.1) kv.val).eq
          have hmuv : (mu : G) * (mv : G) = (mv : G) * (mu : G) := congrArg Subtype.val (hMab mu mv)
          calc ((mu : G) * x ^ ku.val) * ((mv : G) * x ^ kv.val)
              = (mu : G) * ((mv : G) * x ^ ku.val) * x ^ kv.val := by
                  rw [mul_assoc (mu : G), ← mul_assoc (x ^ ku.val), hxku, ← mul_assoc (mu : G)]
            _ = (mv : G) * (mu : G) * (x ^ kv.val * x ^ ku.val) := by
                  rw [← mul_assoc (mu : G), hmuv, mul_assoc, ← pow_add, add_comm ku.val kv.val, pow_add]
            _ = ((mv : G) * x ^ kv.val) * ((mu : G) * x ^ ku.val) := by
                  rw [mul_assoc (mv : G), ← mul_assoc (mu : G), ← hxkv]; simp [mul_assoc]
        have hM_lt : Nat.card M < n := by
          rw [← hcard, ← Subgroup.card_mul_index M, hM]
          exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
        obtain ⟨β, hβ_not_inn, ⟨k, hk_ord⟩, hβ_Z⟩ :=
          ih (Nat.card M) hM_lt M rfl (hG.to_subgroup M) hM_nonab
        have hxp_Z : (⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩ : M) ∈ Subgroup.center M := by
          rw [Subgroup.mem_center_iff]
          intro m
          apply Subtype.ext
          exact (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hxZ p) m.1)
        have hconj : ∀ m : M, (β ⟨x * m.1 * x⁻¹, hMn.conj_mem m.1 m.2 x⟩ : G) =
            x * (β m : G) * x⁻¹ := by
          intro m
          have hxm : x * m.1 * x⁻¹ = m.1 := by
            rw [← (Subgroup.mem_center_iff.mp hxZ m.1), mul_inv_cancel_right]
          have hxβ : x * (β m : G) * x⁻¹ = (β m : G) := by
            rw [← (Subgroup.mem_center_iff.mp hxZ (β m).1), mul_inv_cancel_right]
          rw [hxβ]; congr 1; apply congrArg β; exact Subtype.ext hxm
        have hpow : (β ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩ : G) = x ^ p :=
          congrArg Subtype.val (hβ_Z _ hxp_Z)
        let φ := mulAutOfMaximal hp hM hxM β hxM hconj hpow
        have hφm : ∀ m : M, φ (m : G) = (β m : G) := mulAutOfMaximal_apply_mem hp hM hxM β hxM hconj hpow
        have hφx : φ x = x := mulAutOfMaximal_apply_x hp hM hxM β hxM hconj hpow
        have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
          rintro ⟨u, hu⟩
          obtain ⟨⟨mu, ku⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hxM u).exists
          apply hβ_not_inn
          refine ⟨mu, ?_⟩
          ext m
          have h1 := MulEquiv.ext_iff.mp hu (m : G)
          simp only [MulAut.conj_apply, hφm m] at h1
          have hxk : x ^ ku.val * (m : G) * (x ^ ku.val)⁻¹ = (m : G) := by
            rw [← (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hxZ ku.val) m.1), mul_inv_cancel_right]
          have h2 : ((mu : G) * x ^ ku.val) * (m : G) * ((mu : G) * x ^ ku.val)⁻¹ =
              (mu : G) * (m : G) * (mu : G)⁻¹ := by
            simp only [mul_inv_rev, mul_assoc]
            rw [← mul_assoc (x ^ ku.val), ← mul_assoc (x ^ ku.val * (m : G)), hxk]
          rw [h2] at h1
          exact h1
        have hφ_pow : ∀ r : ℕ, (φ ^ r) = 1 ↔ β ^ r = 1 := by
          have hiter_m : ∀ r : ℕ, ∀ m : M, (φ ^ r) (m : G) = ((β ^ r) m : G) := fun r => by
            induction r with
            | zero => intro m; simp
            | succ r ihr => intro m; rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ihr, hφm]
          have hiter_x : ∀ r : ℕ, (φ ^ r) x = x := fun r => by
            induction r with
            | zero => simp
            | succ r ihr => rw [pow_succ', MulAut.mul_apply, ihr, hφx]
          intro r
          constructor
          · intro h1; ext m
            have := MulEquiv.ext_iff.mp h1 (m : G)
            simpa [hiter_m r m] using this
          · intro h1; ext g
            obtain ⟨⟨mg, kg⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hxM g).exists
            simp [hiter_m r mg, hiter_x r, h1]
        have hord_eq : orderOf φ = p ^ k := by
          rw [← hk_ord]
          apply Nat.dvd_antisymm
          · exact orderOf_dvd_of_pow_eq_one ((hφ_pow (orderOf β)).mpr (pow_orderOf_eq_one β))
          · exact orderOf_dvd_of_pow_eq_one ((hφ_pow (orderOf φ)).mp (pow_orderOf_eq_one φ))
        have hφZ : ∀ z ∈ Subgroup.center G, φ z = z := by
          intro z hz
          obtain ⟨⟨mz, kz⟩, hzeq⟩ := (exists_unique_repr_index_prime hp hM hxM z).exists
          have hmz_Z : mz ∈ Subgroup.center M := by
            rw [Subgroup.mem_center_iff]; intro m; apply Subtype.ext
            have h1 : (mz : G) = z * (x ^ kz.val)⁻¹ := by rw [hzeq]; group
            have hz_c := Subgroup.mem_center_iff.mp hz m.1
            have hx_c := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ hxZ kz.val)) m.1
            calc m.1 * mz.1 = m.1 * (z * (x ^ kz.val)⁻¹) := by rw [h1]
              _ = z * m.1 * (x ^ kz.val)⁻¹ := by rw [← mul_assoc, hz_c]
              _ = z * (x ^ kz.val)⁻¹ * m.1 := by rw [mul_assoc, hx_c, ← mul_assoc]
              _ = mz.1 * m.1 := by rw [← h1]
          rw [hzeq, map_mul, map_pow, hφm mz, hφx, hβ_Z mz hmz_Z]
        exact ⟨φ, hnot_inn, ⟨k, hord_eq⟩, hφZ⟩
      · -- Now EVERY maximal subgroup M has C_G(M) ≤ M!
        push Not at hCaseA
        -- Check whether some maximal subgroup M is non-abelian (Case B) or all are abelian (Case C)!
        by_cases hCaseB : ∃ M : Subgroup G, M.index = p ∧ ¬ ∀ a ∈ M, ∀ b ∈ M, a * b = b * a
        · obtain ⟨M, hM, hM_nonab'⟩ := hCaseB
          have hMn : M.Normal := normal_of_index_eq_prime hp hG hM
          have hCM_le : Subgroup.centralizer (M : Set G) ≤ M := hCaseA M hM
          have hZ_le_M : Subgroup.center G ≤ M :=
            (Subgroup.center_le_centralizer (M : Set G)).trans hCM_le
          have hM_nonab : ¬ ∀ a b : M, a * b = b * a := fun h =>
            hM_nonab' fun a ha b hb => congrArg Subtype.val (h ⟨a, ha⟩ ⟨b, hb⟩)
          have hM_lt : Nat.card M < n := by
            rw [← hcard, ← Subgroup.card_mul_index M, hM]
            exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
          have hex_x : ∃ x : G, x ∉ M := by
            by_contra hall; push Not at hall
            have htop : M = ⊤ := eq_top_iff.mpr fun g _ => hall g
            rw [htop, Subgroup.index_top] at hM
            exact hp.ne_one hM.symm
          obtain ⟨x, hxM⟩ := hex_x
          -- Conjugation automorphism τ on M and its restriction τA to A = Z(M)!
          let τ : MulAut M :=
            { toFun := fun m => ⟨x * m.1 * x⁻¹, hMn.conj_mem m.1 m.2 x⟩
              invFun := fun m => ⟨x⁻¹ * m.1 * x, by
                simpa using hMn.conj_mem m.1 m.2 x⁻¹⟩
              left_inv := fun m => Subtype.ext (by group)
              right_inv := fun m => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
          let A := Subgroup.center M
          let _ : CommGroup ↥A := centerCommGroup
          have hτ_center : ∀ a : A, τ a.1 ∈ Subgroup.center M := by
            intro a
            rw [Subgroup.mem_center_iff]
            intro m
            have h := Subgroup.mem_center_iff.mp a.2 (τ.symm m)
            have h' := congrArg τ h
            simpa using h'
          let τA : MulAut A :=
            { toFun := fun a => ⟨τ a.1, hτ_center a⟩
              invFun := fun a => ⟨τ.symm a.1, by
                rw [Subgroup.mem_center_iff]; intro m
                have h := Subgroup.mem_center_iff.mp a.2 (τ m)
                have h' := congrArg τ.symm h
                simpa using h'⟩
              left_inv := fun a => Subtype.ext (τ.left_inv a.1)
              right_inv := fun a => Subtype.ext (τ.right_inv a.1)
              map_mul' := fun a b => Subtype.ext (map_mul τ a.1 b.1) }
          have hτ_pow_p : τ ^ p = MulAut.conj ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩ := by
            have hiter : ∀ k : ℕ, ∀ m : M, ((τ ^ k) m : G) = x ^ k * m.1 * (x ^ k)⁻¹ := fun k => by
              induction k with
              | zero => intro m; simp
              | succ k ihk =>
                  intro m
                  rw [pow_succ', MulAut.mul_apply]
                  change x * ((τ ^ k) m : G) * x⁻¹ = _
                  rw [ihk m, pow_succ']; group
            ext m
            simpa [MulAut.conj_apply] using hiter p m
          have hτA_pow_p : τA ^ p = 1 := by
            have hiter : ∀ k : ℕ, ∀ a : A, ((τA ^ k) a : M) = (τ ^ k) a.1 := fun k => by
              induction k with
              | zero => intro a; simp
              | succ k ihk =>
                  intro a; rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply]
                  change τ ((τA ^ k) a).1 = _; rw [ihk a]
            ext a
            change ((τA ^ p) a : M).1 = (a.1 : G)
            have hstep : ((τA ^ p) a : M) = a.1 := by
              rw [hiter p a, hτ_pow_p, MulAut.conj_apply]
              have hcomm := Subgroup.mem_center_iff.mp a.2 ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩
              calc (⟨x ^ p, _⟩ : M) * a.1 * (⟨x ^ p, _⟩ : M)⁻¹ = a.1 * ⟨x ^ p, _⟩ * (⟨x ^ p, _⟩ : M)⁻¹ := by
                    rw [hcomm]
                _ = a.1 := by group
            exact congrArg Subtype.val hstep
          -- Homomorphisms D(a) = a * (τA a)⁻¹ and N(a) = ∏_{i < p} (τA^i a) on the finite abelian p-group A.
          let D : A →* A :=
            { toFun := fun a => a * (τA a)⁻¹
              map_one' := by simp
              map_mul' := fun a b => by
                rw [map_mul, mul_inv]
                exact mul_mul_mul_comm a b (τA a)⁻¹ (τA b)⁻¹ }
          let N : A →* A :=
            { toFun := fun a => ∏ i ∈ Finset.range p, (τA ^ i) a
              map_one' := by simp
              map_mul' := fun a b => by simp [Finset.prod_mul_distrib] }
          have hN_τA : ∀ a : A, N (τA a) = N a := by
            intro a
            have h1 : (τA ^ 0) a * ∏ i ∈ Finset.range p, (τA ^ (i + 1)) a =
                (∏ i ∈ Finset.range p, (τA ^ i) a) * (τA ^ p) a := by
              rw [mul_comm, ← Finset.prod_range_succ' (fun k => (τA ^ k) a) p,
                ← Finset.prod_range_succ (fun k => (τA ^ k) a) p]
            simp only [pow_zero, hτA_pow_p, MulAut.one_apply] at h1
            have h2 : N (τA a) = ∏ i ∈ Finset.range p, (τA ^ (i + 1)) a := by
              simp only [N, MonoidHom.coe_mk, OneHom.coe_mk]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [pow_succ, MulAut.mul_apply]
            rw [h2]
            exact mul_left_cancel (a := a) (h1.trans (mul_comm _ _))
          have hD_le_kerN : D.range ≤ N.ker := by
            rintro _ ⟨a, rfl⟩
            rw [MonoidHom.mem_ker]
            change N (a * (τA a)⁻¹) = 1
            rw [map_mul, map_inv, hN_τA, mul_inv_cancel]
          have hN_le_kerD : N.range ≤ D.ker := by
            rintro _ ⟨a, rfl⟩
            rw [MonoidHom.mem_ker]
            change N a * (τA (N a))⁻¹ = 1
            have hτN : τA (N a) = N a := by
              have : τA (N a) = N (τA a) := by
                simp only [N, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [← MulAut.mul_apply, ← pow_succ', pow_succ, MulAut.mul_apply]
              rw [this, hN_τA]
            rw [hτN, mul_inv_cancel]
          have hkerD_iff_Z : ∀ a : A, a ∈ D.ker ↔ (a.1 : G) ∈ Subgroup.center G := by
            intro a
            rw [MonoidHom.mem_ker]
            change a * (τA a)⁻¹ = 1 ↔ _
            rw [mul_inv_eq_one]
            constructor
            · intro h
              have hxa : x * (a.1 : G) * x⁻¹ = (a.1 : G) :=
                congrArg (fun u : A => (u.1 : G)) h.symm
              have hxc : x * (a.1 : G) = (a.1 : G) * x := eq_mul_of_mul_inv_eq hxa
              rw [Subgroup.mem_center_iff]; intro g
              obtain ⟨⟨mg, kg⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hxM g).exists
              have hma : (mg : G) * (a.1 : G) = (a.1 : G) * (mg : G) :=
                congrArg Subtype.val (Subgroup.mem_center_iff.mp a.2 mg)
              have hxk : x ^ kg.val * (a.1 : G) = (a.1 : G) * x ^ kg.val :=
                (Commute.pow_left hxc kg.val).eq
              calc (mg : G) * x ^ kg.val * (a.1 : G) = (mg : G) * ((a.1 : G) * x ^ kg.val) := by
                    rw [mul_assoc, hxk]
                _ = (a.1 : G) * ((mg : G) * x ^ kg.val) := by rw [← mul_assoc, hma, mul_assoc]
            · intro hZ
              apply Subtype.ext; apply Subtype.ext
              change (a.1 : G) = x * (a.1 : G) * x⁻¹
              rw [Subgroup.mem_center_iff.mp hZ x, mul_inv_cancel_right]
          -- Subcase B1: D.range ≠ N.ker (i.e. H¹(G/M, Z(M)) ≠ 0)!
          by_cases hH1 : D.range ≠ N.ker
          · have hex_c : ∃ c : A, c ∈ N.ker ∧ c ∉ D.range := by
              by_contra hall; push Not at hall
              exact hH1 (le_antisymm hD_le_kerN fun c hc => hall c hc)
            obtain ⟨c, hc_ker, hc_notD⟩ := hex_c
            have hcx_notM : (c.1 : G) * x ∉ M := fun h => by
              have hx_in : x ∈ M := by
                have := M.mul_mem (M.inv_mem c.1.2) h
                simpa [mul_assoc] using this
              exact hxM hx_in
            have hconj : ∀ m : M, ((1 : MulAut M) ⟨x * m.1 * x⁻¹, hMn.conj_mem m.1 m.2 x⟩ : G) =
                ((c.1 : G) * x) * ((1 : MulAut M) m : G) * ((c.1 : G) * x)⁻¹ := by
              intro m
              simp only [MulAut.one_apply]
              have hcm : (c.1 : G) * (x * m.1 * x⁻¹) = (x * m.1 * x⁻¹) * (c.1 : G) :=
                (congrArg Subtype.val (Subgroup.mem_center_iff.mp c.2
                  ⟨x * m.1 * x⁻¹, hMn.conj_mem m.1 m.2 x⟩)).symm
              calc x * m.1 * x⁻¹ = (x * m.1 * x⁻¹) * (c.1 : G) * (c.1 : G)⁻¹ := by group
                _ = (c.1 : G) * (x * m.1 * x⁻¹) * (c.1 : G)⁻¹ := by rw [hcm]
                _ = ((c.1 : G) * x) * m.1 * ((c.1 : G) * x)⁻¹ := by group
            have hpow : ((1 : MulAut M) ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩ : G) =
                ((c.1 : G) * x) ^ p := by
              rw [mul_pow_norm_formula τA (fun _ => rfl) c p]
              have hNc : (∏ i ∈ Finset.range p, (τA ^ i) c : A) = 1 := hc_ker
              simp [hNc]
            let φ := mulAutOfMaximal hp hM hxM 1 hcx_notM hconj hpow
            have hφm : ∀ m : M, φ (m : G) = (m : G) := fun m => by
              simpa using mulAutOfMaximal_apply_mem hp hM hxM 1 hcx_notM hconj hpow m
            have hφx : φ x = (c.1 : G) * x :=
              mulAutOfMaximal_apply_x hp hM hxM 1 hcx_notM hconj hpow
            have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
              rintro ⟨u, hu⟩
              have huC : u ∈ Subgroup.centralizer (M : Set G) := by
                intro m hm
                have h1 := MulEquiv.ext_iff.mp hu m
                rw [MulAut.conj_apply, hφm ⟨m, hm⟩] at h1
                exact (eq_mul_of_mul_inv_eq h1).symm
              have huM : u ∈ M := hCM_le huC
              have huA : ⟨u, huM⟩ ∈ Subgroup.center M := by
                rw [Subgroup.mem_center_iff]; intro m; apply Subtype.ext
                exact huC m.1 m.2
              have hux : u * x * u⁻¹ = (c.1 : G) * x := by
                have := MulEquiv.ext_iff.mp hu x
                simpa [MulAut.conj_apply, hφx] using this
              apply hc_notD
              refine ⟨⟨⟨u, huM⟩, huA⟩, ?_⟩
              apply Subtype.ext; apply Subtype.ext
              change u * (x * u * x⁻¹)⁻¹ = (c.1 : G)
              have h1 : u * (x * u * x⁻¹)⁻¹ * x = u * x * u⁻¹ := by group
              exact mul_right_cancel (b := x) (h1.trans hux)
            -- φ^r(x) = c^r * x and φ^r|_M = id, so φ^(orderOf c) = 1!
            have hiter_m : ∀ r : ℕ, ∀ m : M, (φ ^ r) (m : G) = (m : G) := fun r => by
              induction r with
              | zero => intro m; simp
              | succ r ihr => intro m; rw [pow_succ', MulAut.mul_apply, ihr m, hφm m]
            have hiter_x : ∀ r : ℕ, (φ ^ r) x = (c.1 : G) ^ r * x := fun r => by
              induction r with
              | zero => simp
              | succ r ihr =>
                  rw [pow_succ', MulAut.mul_apply, ihr, map_mul, map_pow, hφm c.1, hφx,
                    ← mul_assoc, ← pow_succ]
            have hA_p : IsPGroup p A := (hG.to_subgroup M).to_subgroup _
            obtain ⟨e, he⟩ := hA_p.exists_orderOf_eq_pow c
            have hφ_pe : φ ^ (p ^ e) = 1 := by
              ext g
              obtain ⟨⟨mg, kg⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hxM g).exists
              have hcpe : (c.1 : G) ^ (p ^ e) = 1 := by
                have h1 : c ^ (p ^ e) = 1 := he ▸ pow_orderOf_eq_one c
                exact congrArg (fun u : A => (u.1 : G)) h1
              simp [hiter_m (p ^ e) mg, hiter_x (p ^ e), hcpe]
            obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hφ_pe)
            exact ⟨φ, hnot_inn, ⟨k, hk⟩, fun z hz => hφm ⟨z, hZ_le_M hz⟩⟩
          · -- Subcase B2: D.range = N.ker (i.e. H¹(G/M, Z(M)) = 0)!
            push Not at hH1
            -- Step 1 (Herbrand): N.range = D.ker, so every z ∈ Z(G) is N(a) for some a ∈ A = Z(M)!
            have hHerbrand : N.range = D.ker := by
              apply Subgroup.eq_of_le_of_card_ge hN_le_kerD
              have hD_card : Nat.card D.ker * Nat.card D.range = Nat.card A := by
                have h1 := Subgroup.card_mul_index D.ker
                have h2 : D.ker.index = Nat.card D.range := by
                  rw [Subgroup.index_eq_card]
                  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange D).toEquiv
                rw [h2] at h1; exact h1
              have hN_card : Nat.card N.ker * Nat.card N.range = Nat.card A := by
                have h1 := Subgroup.card_mul_index N.ker
                have h2 : N.ker.index = Nat.card N.range := by
                  rw [Subgroup.index_eq_card]
                  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange N).toEquiv
                rw [h2] at h1; exact h1
              rw [← hH1] at hN_card
              have hpos : 0 < Nat.card D.range := Nat.card_pos
              have : Nat.card D.ker * Nat.card D.range = Nat.card N.range * Nat.card D.range := by
                rw [hD_card, mul_comm, hN_card]
              exact (Nat.eq_of_mul_eq_mul_right hpos this).le
            -- Step 2: τA ≠ 1 (τ acts nontrivially on Z(M))!
            have hτA_ne1 : τA ≠ 1 := by
              intro h1
              have hD_bot : D.range = ⊥ := by
                rw [eq_bot_iff]; rintro _ ⟨a, rfl⟩
                change a * (τA a)⁻¹ = 1; simp [h1]
              have : Nontrivial M := nontrivial_of_not_comm hM_nonab
              have : Nontrivial A := (hG.to_subgroup M).center_nontrivial
              obtain ⟨a, ha_ord⟩ := exists_orderOf_eq_prime hp ((hG.to_subgroup M).to_subgroup A)
              have ha_kerN : a ∈ N.ker := by
                rw [MonoidHom.mem_ker]
                change ∏ i ∈ Finset.range p, (τA ^ i) a = 1
                simp only [h1, one_pow, MulAut.one_apply, Finset.prod_const, Finset.card_range]
                rw [← ha_ord]; exact pow_orderOf_eq_one a
              have ha1 : a = 1 := by
                rw [← hH1, hD_bot] at ha_kerN
                exact ha_kerN
              rw [ha1, orderOf_one] at ha_ord
              exact hp.ne_one ha_ord.symm
            -- Step 3: Use IH on M + Sylow on Out(M) to find β ∈ Aut_Z(M) commuting with τ mod Inn(M)!
            obtain ⟨β₀, hβ₀_not_inn, ⟨k₀, hk₀_ord⟩, hβ₀_Z⟩ :=
              ih (Nat.card M) hM_lt M rfl (hG.to_subgroup M) hM_nonab
            let InnM : Subgroup (MulAut M) := (MulAut.conj (G := M)).range
            have hInnM_norm : InnM.Normal :=
              { conj_mem := fun φ hφ ψ => by
                  obtain ⟨m, rfl⟩ := hφ
                  refine ⟨ψ m, ?_⟩
                  ext y
                  simp [MulAut.conj_apply] }
            let OutM := MulAut M ⧸ InnM
            let qMk : MulAut M →* OutM := QuotientGroup.mk' InnM
            let AutZM : Subgroup (MulAut M) :=
              { carrier := {φ | ∀ z ∈ Subgroup.center M, φ z = z}
                mul_mem' := fun {φ₁ φ₂} h₁ h₂ z hz => by
                  rw [MulAut.mul_apply, h₂ z hz, h₁ z hz]
                one_mem' := fun z _ => rfl
                inv_mem' := fun {φ} h z hz => by
                  have h1 : φ.symm (φ z) = φ.symm z := congrArg φ.symm (h z hz)
                  rw [MulEquiv.symm_apply_apply] at h1
                  exact h1.symm }
            have hInnM_le_AutZM : InnM ≤ AutZM := by
              rintro _ ⟨m, rfl⟩ z hz
              change m * z * m⁻¹ = z
              rw [Subgroup.mem_center_iff.mp hz m, mul_inv_cancel_right]
            have hAutZM_norm : AutZM.Normal :=
              { conj_mem := fun φ hφ ψ z hz => by
                  have hψinv_z : ψ.symm z ∈ Subgroup.center M := by
                    rw [Subgroup.mem_center_iff]; intro m
                    have h := Subgroup.mem_center_iff.mp hz (ψ m)
                    have h' := congrArg ψ.symm h
                    simp only [map_mul, MulEquiv.symm_apply_apply] at h'
                    exact h'
                  change ψ (φ (ψ.symm z)) = z
                  rw [hφ _ hψinv_z, MulEquiv.apply_symm_apply] }
            let OutZM : Subgroup OutM := AutZM.map qMk
            have hOutZM_norm : OutZM.Normal :=
              Subgroup.Normal.map hAutZM_norm qMk (QuotientGroup.mk'_surjective InnM)
            let qτ : OutM := qMk τ
            let qβ₀ : OutM := qMk β₀
            have hqτ_pow : qτ ^ p = 1 := by
              rw [← map_pow]
              change QuotientGroup.mk (τ ^ p) = 1
              rw [QuotientGroup.eq_one_iff, hτ_pow_p]; exact ⟨_, rfl⟩
            have hqτ_p : IsPGroup p (Subgroup.zpowers qτ) :=
              isPGroup_iff_pow_pow_eq_one.mpr fun ⟨g, hg⟩ => by
                obtain ⟨r, rfl⟩ := hg
                refine ⟨1, Subtype.ext ?_⟩
                change (qτ ^ r) ^ (p ^ 1) = 1
                rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm r, zpow_mul, zpow_natCast,
                  hqτ_pow, one_zpow]
            have hqβ₀_p : IsPGroup p (Subgroup.zpowers qβ₀) :=
              isPGroup_iff_pow_pow_eq_one.mpr fun ⟨g, hg⟩ => by
                obtain ⟨r, rfl⟩ := hg
                refine ⟨k₀, Subtype.ext ?_⟩
                have hβ₀_pow : qβ₀ ^ (p ^ k₀) = 1 := by
                  rw [← map_pow, ← hk₀_ord, pow_orderOf_eq_one, map_one]
                change (qβ₀ ^ r) ^ (p ^ k₀) = 1
                rw [← zpow_natCast, ← zpow_mul, mul_comm r, zpow_mul, zpow_natCast,
                  hβ₀_pow, one_zpow]
            have hqβ₀_ne1 : qβ₀ ≠ 1 := by
              change (QuotientGroup.mk β₀ : OutM) ≠ 1
              rw [ne_eq, QuotientGroup.eq_one_iff]
              exact hβ₀_not_inn
            have hqβ₀_mem : qβ₀ ∈ OutZM := ⟨β₀, hβ₀_Z, rfl⟩
            obtain ⟨P, hP_le⟩ := hqτ_p.exists_le_sylow
            obtain ⟨Q, hQ_le⟩ := hqβ₀_p.exists_le_sylow
            obtain ⟨g_conj, hg_conj⟩ := MulAction.exists_smul_eq OutM Q P
            have hq_conj_P : g_conj * qβ₀ * g_conj⁻¹ ∈ P := by
              have hmem : g_conj * qβ₀ * g_conj⁻¹ ∈ ((g_conj • Q : Sylow p OutM) : Set OutM) := by
                rw [Sylow.coe_smul]
                exact ⟨qβ₀, hQ_le (Subgroup.mem_zpowers qβ₀), rfl⟩
              rw [hg_conj] at hmem
              exact hmem
            have hq_conj_Z : g_conj * qβ₀ * g_conj⁻¹ ∈ OutZM :=
              hOutZM_norm.conj_mem qβ₀ hqβ₀_mem g_conj
            have hq_conj_ne1 : g_conj * qβ₀ * g_conj⁻¹ ≠ 1 := fun h => by
              apply hqβ₀_ne1
              calc qβ₀ = g_conj⁻¹ * (g_conj * qβ₀ * g_conj⁻¹) * g_conj := by group
                _ = 1 := by rw [h]; group
            let PZ : Subgroup P := OutZM.subgroupOf P.toSubgroup
            have hPZ_norm : PZ.Normal :=
              { conj_mem := fun a ha b => hOutZM_norm.conj_mem a.1 ha b.1 }
            have hPZ_ne : PZ ≠ ⊥ := by
              rw [ne_eq, Subgroup.eq_bot_iff_forall]
              push Not
              exact ⟨⟨g_conj * qβ₀ * g_conj⁻¹, hq_conj_P⟩, hq_conj_Z,
                fun h => hq_conj_ne1 (congrArg Subtype.val h)⟩
            have : Group.IsNilpotent P := P.isPGroup'.isNilpotent
            have hinf_ne : PZ ⊓ Subgroup.center P ≠ ⊥ :=
              Group.IsNilpotent.inf_center_ne_bot_of_normal hPZ_ne
            rw [ne_eq, Subgroup.eq_bot_iff_forall] at hinf_ne
            push Not at hinf_ne
            obtain ⟨qβ_P, ⟨hqβ_Z, hqβ_cent⟩, hqβ_P_ne1⟩ := hinf_ne
            have hqβ_ne1 : (qβ_P : OutM) ≠ 1 := fun h => hqβ_P_ne1 (Subtype.ext h)
            obtain ⟨β, hβ_mk⟩ := QuotientGroup.mk'_surjective InnM (qβ_P : OutM)
            -- β ∈ AutZM (fixes Z(M) pointwise)!
            have hβ_Z : ∀ z ∈ Subgroup.center M, β z = z := by
              obtain ⟨β', hβ'_Z, hβ'_mk⟩ := hqβ_Z
              have hdiff : β * β'⁻¹ ∈ InnM := by
                rw [← QuotientGroup.eq_one_iff]
                change qMk (β * β'⁻¹) = 1
                rw [map_mul, map_inv, hβ_mk, hβ'_mk]
                exact mul_inv_cancel (qβ_P : OutM)
              intro z hz
              have h1 := hInnM_le_AutZM hdiff z hz
              have h2 := congrArg (β * β'⁻¹) (hβ'_Z z hz)
              change β (β'⁻¹ (β' z)) = (β * β'⁻¹) z at h2
              simpa [h1] using h2
            -- β commutes with τ mod Inn(M), so ∃ m₀ : M, β(x m x⁻¹) = (m₀ x) β(m) (m₀ x)⁻¹!
            have hcomm_out : (qβ_P : OutM) * qτ = qτ * (qβ_P : OutM) :=
              congrArg Subtype.val (Subgroup.mem_center_iff.mp hqβ_cent
                ⟨qτ, hP_le (Subgroup.mem_zpowers qτ)⟩).symm
            have hβτ_inn : (β * τ) * (τ * β)⁻¹ ∈ InnM := by
              rw [← QuotientGroup.eq_one_iff]
              change qMk ((β * τ) * (τ * β)⁻¹) = 1
              rw [map_mul, map_inv, map_mul, map_mul, hβ_mk, hcomm_out, mul_inv_cancel]
            obtain ⟨m₀, hm₀⟩ := hβτ_inn
            have hβ_conj : ∀ m : M, (β (τ m) : G) = ((m₀ : G) * x) * (β m : G) * ((m₀ : G) * x)⁻¹ := by
              intro m
              have h1 : β * τ = MulAut.conj m₀ * (τ * β) := eq_mul_of_mul_inv_eq hm₀.symm
              have h2 := MulEquiv.ext_iff.mp h1 m
              have h3 : (β (τ m) : G) = (m₀ : G) * (x * (β m : G) * x⁻¹) * (m₀ : G)⁻¹ :=
                congrArg Subtype.val h2
              rw [h3]; group
            -- Step 4: Norm-lifting! Find z ∈ Z(M) with N(z) = β(x^p) * ((m₀ * x)^p)⁻¹ ∈ Z(G) = N(A)!
            let xp : M := ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩
            let m₀xp : M := ⟨((m₀ : G) * x) ^ p, pow_prime_mem_of_index_eq_prime hM ((m₀ : G) * x)⟩
            let uM : M := β xp * m₀xp⁻¹
            have hβ_conj_pow : ∀ (k : ℕ) (m : M),
                (β ((τ ^ k) m) : G) = ((m₀ : G) * x) ^ k * (β m : G) * (((m₀ : G) * x) ^ k)⁻¹ := by
              intro k; induction k with
              | zero => intro m; simp
              | succ k ihk =>
                  intro m
                  rw [pow_succ', MulAut.mul_apply, hβ_conj, ihk]
                  simp only [pow_succ', mul_inv_rev, mul_assoc]
            have huM_Z : uM ∈ Subgroup.center M := by
              rw [Subgroup.mem_center_iff]
              intro v
              -- From hβ_conj_pow p, (β xp) * w * (β xp)⁻¹ = m₀xp * w * m₀xp⁻¹ for every w : M.
              have hconj_eq : ∀ w : M, (β xp : G) * (w : G) * (β xp : G)⁻¹ =
                  (m₀xp : G) * (w : G) * (m₀xp : G)⁻¹ := by
                intro w
                obtain ⟨m, rfl⟩ := β.surjective w
                have h1 := hβ_conj_pow p m
                rw [hτ_pow_p, MulAut.conj_apply] at h1
                simpa [map_mul, map_inv, m₀xp] using h1
              have h1 := hconj_eq (m₀xp⁻¹ * v * m₀xp)
              have h2 : (β xp : G) * (m₀xp : G)⁻¹ * (v : G) * ((β xp : G) * (m₀xp : G)⁻¹)⁻¹ = (v : G) := by
                calc (β xp : G) * (m₀xp : G)⁻¹ * (v : G) * ((β xp : G) * (m₀xp : G)⁻¹)⁻¹
                    = (β xp : G) * ((m₀xp⁻¹ * v * m₀xp : M) : G) * (β xp : G)⁻¹ := by simp [mul_assoc]
                  _ = (m₀xp : G) * ((m₀xp⁻¹ * v * m₀xp : M) : G) * (m₀xp : G)⁻¹ := h1
                  _ = (v : G) := by simp [mul_assoc]
              apply Subtype.ext
              exact (eq_mul_of_mul_inv_eq h2).symm
            -- Show uM ∈ D.ker (i.e. x commutes with uM)!
            have huM_kerD : (⟨uM, huM_Z⟩ : A) ∈ D.ker := by
              rw [MonoidHom.mem_ker]
              change (⟨uM, huM_Z⟩ : A) * (τA ⟨uM, huM_Z⟩)⁻¹ = 1
              rw [mul_inv_eq_one]
              apply Subtype.ext; apply Subtype.ext
              change (uM : G) = x * (uM : G) * x⁻¹
              -- First show (m₀ * x) commutes with uM:
              have h1 : (β (τ xp) : G) = ((m₀ : G) * x) * (β xp : G) * ((m₀ : G) * x)⁻¹ := hβ_conj xp
              have hτxp : τ xp = xp := by
                apply Subtype.ext; change x * x ^ p * x⁻¹ = x ^ p
                rw [← pow_succ', pow_succ, mul_inv_cancel_right]
              rw [hτxp] at h1
              have h2 : ((m₀ : G) * x) * (m₀xp : G) * ((m₀ : G) * x)⁻¹ = (m₀xp : G) := by
                change ((m₀ : G) * x) * ((m₀ : G) * x) ^ p * ((m₀ : G) * x)⁻¹ = ((m₀ : G) * x) ^ p
                rw [← pow_succ', pow_succ, mul_inv_cancel_right]
              have h3 : ((m₀ : G) * x) * (uM : G) * ((m₀ : G) * x)⁻¹ = (uM : G) := by
                change ((m₀ : G) * x) * ((β xp : G) * (m₀xp : G)⁻¹) * ((m₀ : G) * x)⁻¹ =
                  (β xp : G) * (m₀xp : G)⁻¹
                have h2' : ((m₀ : G) * x) * (m₀xp : G)⁻¹ * ((m₀ : G) * x)⁻¹ = (m₀xp : G)⁻¹ := by
                  have := congrArg Inv.inv h2
                  simpa [mul_inv_rev, mul_assoc] using this
                calc ((m₀ : G) * x) * ((β xp : G) * (m₀xp : G)⁻¹) * ((m₀ : G) * x)⁻¹
                    = (((m₀ : G) * x) * (β xp : G) * ((m₀ : G) * x)⁻¹) *
                        (((m₀ : G) * x) * (m₀xp : G)⁻¹ * ((m₀ : G) * x)⁻¹) := by group
                  _ = (β xp : G) * (m₀xp : G)⁻¹ := by rw [← h1, h2']
              -- Since uM ∈ Z(M), m₀ commutes with uM, so x commutes with uM!
              have hm₀u : (m₀ : G) * (uM : G) = (uM : G) * (m₀ : G) :=
                congrArg Subtype.val (Subgroup.mem_center_iff.mp huM_Z m₀)
              calc (uM : G) = (m₀ : G)⁻¹ * ((m₀ : G) * (uM : G)) := by group
                _ = (m₀ : G)⁻¹ * (((m₀ : G) * x) * (uM : G) * ((m₀ : G) * x)⁻¹) * (m₀ : G) := by
                      rw [h3, hm₀u]; group
                _ = x * (uM : G) * x⁻¹ := by group
            -- By Herbrand (N.range = D.ker), ∃ z ∈ A with N(z) = uM!
            rw [← hHerbrand] at huM_kerD
            obtain ⟨z, hz_norm⟩ := huM_kerD
            -- Lift β to φ : MulAut G with φ(x) = z * m₀ * x!
            let y : G := (z.1 : G) * ((m₀ : G) * x)
            have hy_notM : y ∉ M := fun hyM => by
              have hx_in : x ∈ M := by
                have := M.mul_mem (M.inv_mem (M.mul_mem z.1.2 m₀.2)) hyM
                simpa [y, mul_assoc] using this
              exact hxM hx_in
            have hconj_y : ∀ m : M, (β ⟨x * m.1 * x⁻¹, hMn.conj_mem m.1 m.2 x⟩ : G) =
                y * (β m : G) * y⁻¹ := by
              intro m
              have h1 := hβ_conj m
              have hz_comm : (z.1 : G) * (β m : G) = (β m : G) * (z.1 : G) :=
                (congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 (β m))).symm
              calc (β ⟨x * m.1 * x⁻¹, hMn.conj_mem m.1 m.2 x⟩ : G)
                  = ((m₀ : G) * x) * (β m : G) * ((m₀ : G) * x)⁻¹ := h1
                _ = (z.1 : G) * (((m₀ : G) * x) * (β m : G) * ((m₀ : G) * x)⁻¹) * (z.1 : G)⁻¹ := by
                      have hz_c2 : (z.1 : G) * (((m₀ : G) * x) * (β m : G) * ((m₀ : G) * x)⁻¹) =
                          (((m₀ : G) * x) * (β m : G) * ((m₀ : G) * x)⁻¹) * (z.1 : G) := by
                        rw [← h1]
                        exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 (β (τ m)))).symm
                      rw [hz_c2, mul_inv_cancel_right]
                _ = y * (β m : G) * y⁻¹ := by simp [y, mul_inv_rev, mul_assoc]
            have hτ_m₀x : ∀ a : A, ((τA a : M) : G) = ((m₀ : G) * x) * (a.1 : G) * ((m₀ : G) * x)⁻¹ := by
              intro a
              have hm₀a : (m₀ : G) * (x * (a.1 : G) * x⁻¹) = (x * (a.1 : G) * x⁻¹) * (m₀ : G) :=
                congrArg Subtype.val (Subgroup.mem_center_iff.mp (hτ_center a) m₀)
              change x * (a.1 : G) * x⁻¹ = ((m₀ : G) * x) * (a.1 : G) * ((m₀ : G) * x)⁻¹
              calc x * (a.1 : G) * x⁻¹
                  = (m₀ : G) * (x * (a.1 : G) * x⁻¹) * (m₀ : G)⁻¹ := by rw [hm₀a, mul_inv_cancel_right]
                _ = ((m₀ : G) * x) * (a.1 : G) * ((m₀ : G) * x)⁻¹ := by group
            have hpow_y : (β ⟨x ^ p, pow_prime_mem_of_index_eq_prime hM x⟩ : G) = y ^ p := by
              change (β xp : G) = ((z.1 : G) * ((m₀ : G) * x)) ^ p
              rw [mul_pow_norm_formula τA hτ_m₀x z p]
              have hNz : ((∏ i ∈ Finset.range p, (τA ^ i) z : A).1 : G) = (uM : G) :=
                congrArg (fun a : A => (a.1 : G)) hz_norm
              rw [hNz]
              change (β xp : G) = ((β xp : G) * (m₀xp : G)⁻¹) * (m₀xp : G)
              group
            let φ := mulAutOfMaximal hp hM hxM β hy_notM hconj_y hpow_y
            have hφm : ∀ m : M, φ (m : G) = (β m : G) :=
              mulAutOfMaximal_apply_mem hp hM hxM β hy_notM hconj_y hpow_y
            have hφx : φ x = y := mulAutOfMaximal_apply_x hp hM hxM β hy_notM hconj_y hpow_y
            have hφZ : ∀ z' ∈ Subgroup.center G, φ z' = z' := fun z' hz' => by
              have hmz' : ⟨z', hZ_le_M hz'⟩ ∈ Subgroup.center M := by
                rw [Subgroup.mem_center_iff]; intro m; apply Subtype.ext
                exact Subgroup.mem_center_iff.mp hz' m.1
              rw [hφm ⟨z', hZ_le_M hz'⟩, hβ_Z _ hmz']
            -- φ ∉ Inn(G): if φ = conj(m * x^r), then qβ = qτ^r; since qβ ≠ 1, p ∤ r,
            -- so τ^r|_A = β|_A = id forces τA = 1, contradicting hτA_ne1!
            have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
              rintro ⟨g_inn, hg_inn⟩
              obtain ⟨⟨mg, rg⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hxM g_inn).exists
              have hβ_eq : β = MulAut.conj mg * τ ^ rg.val := by
                have hiter : ∀ k : ℕ, ∀ m : M, ((τ ^ k) m : G) = x ^ k * m.1 * (x ^ k)⁻¹ := fun k => by
                  induction k with
                  | zero => intro m; simp
                  | succ k ihk =>
                      intro m; rw [pow_succ', MulAut.mul_apply]
                      change x * ((τ ^ k) m : G) * x⁻¹ = _; rw [ihk m, pow_succ']; group
                ext m
                have h1 := MulEquiv.ext_iff.mp hg_inn (m : G)
                rw [MulAut.conj_apply, hφm m] at h1
                change (β m : G) = (mg : G) * ((τ ^ rg.val) m : G) * (mg : G)⁻¹
                rw [hiter rg.val m, ← h1]; group
              have hrg_ne0 : rg.val ≠ 0 := by
                intro h0
                apply hqβ_ne1
                rw [← hβ_mk, hβ_eq, h0, pow_zero, mul_one]
                exact (QuotientGroup.eq_one_iff _).mpr ⟨mg, rfl⟩
              -- Since β = conj(mg) * τ^rg, on A = Z(M), τA^rg = id!
              have hτA_rg : τA ^ rg.val = 1 := by
                have hiterA : ∀ k : ℕ, ∀ a : A, ((τA ^ k) a : M) = (τ ^ k) a.1 := fun k => by
                  induction k with
                  | zero => intro a; simp
                  | succ k ihk =>
                      intro a; rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply]
                      change τ ((τA ^ k) a).1 = _; rw [ihk a]
                ext a
                change ((τA ^ rg.val) a : M).1 = (a.1 : G)
                have hstep : ((τA ^ rg.val) a : M) = a.1 := by
                  rw [hiterA rg.val a]
                  have h1 := MulEquiv.ext_iff.mp hβ_eq a.1
                  rw [hβ_Z a.1 a.2] at h1
                  have h2 : (MulAut.conj mg) ((τ ^ rg.val) a.1) = (τ ^ rg.val) a.1 := by
                    have hcent : (τ ^ rg.val) a.1 ∈ Subgroup.center M := by
                      rw [← hiterA rg.val a]; exact ((τA ^ rg.val) a).2
                    rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp hcent mg, mul_inv_cancel_right]
                  rw [MulAut.mul_apply, h2] at h1
                  exact h1.symm
                exact congrArg Subtype.val hstep
              -- Since τA^p = 1 and τA^rg = 1 with 0 < rg < p prime, τA = 1!
              have hord_τA : orderOf τA ∣ p := orderOf_dvd_of_pow_eq_one hτA_pow_p
              have hord_rg : orderOf τA ∣ rg.val := orderOf_dvd_of_pow_eq_one hτA_rg
              rcases hp.eq_one_or_self_of_dvd _ hord_τA with h1 | hp'
              · exact hτA_ne1 (orderOf_eq_one_iff.mp h1)
              · rw [hp'] at hord_rg
                exact hrg_ne0 (Nat.eq_zero_of_dvd_of_lt hord_rg rg.isLt)
            -- Step 5: φ has p-power order!
            -- Since qβ_P ∈ P (a p-group), qβ_P^(p^e) = 1, so β^(p^e) = conj(m₁) for some m₁ ∈ M.
            -- Then conj(m₁⁻¹) * φ^(p^e) fixes M pointwise and sends x ↦ c' * x with c' ∈ Z(M) ∩ ker(N) = im(D),
            -- hence φ^(p^e) ∈ Inn(G), which is a p-group!
            obtain ⟨e, he_ord⟩ := P.isPGroup'.exists_orderOf_eq_pow qβ_P
            have hβ_pe_inn : β ^ (p ^ e) ∈ InnM := by
              rw [← QuotientGroup.eq_one_iff]
              change qMk (β ^ (p ^ e)) = 1
              rw [map_pow, hβ_mk]
              have h1 : qβ_P ^ (p ^ e) = 1 := he_ord ▸ pow_orderOf_eq_one qβ_P
              exact congrArg Subtype.val h1
            obtain ⟨m₁, hm₁⟩ := hβ_pe_inn
            have hφ_pe_M : ∀ m : M, (φ ^ (p ^ e)) (m : G) = ((β ^ (p ^ e)) m : G) := by
              have hiter : ∀ r : ℕ, ∀ m : M, (φ ^ r) (m : G) = ((β ^ r) m : G) := fun r => by
                induction r with
                | zero => intro m; simp
                | succ r ihr => intro m; rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ihr, hφm]
              exact hiter (p ^ e)
            have hφ_pe_x_mod : (φ ^ (p ^ e)) x * x⁻¹ ∈ M := by
              have hiter : ∀ r : ℕ, (φ ^ r) x * x⁻¹ ∈ M := fun r => by
                induction r with
                | zero => simp
                | succ r ihr =>
                    rw [pow_succ', MulAut.mul_apply]
                    set mr : M := ⟨(φ ^ r) x * x⁻¹, ihr⟩
                    have hxeq : (φ ^ r) x = (mr : G) * x := by simp [mr]
                    rw [hxeq, map_mul, hφm mr, hφx]
                    have hyx : y * x⁻¹ ∈ M := by
                      have : y * x⁻¹ = (z.1 : G) * (m₀ : G) := by simp [y, mul_assoc]
                      rw [this]; exact M.mul_mem z.1.2 m₀.2
                    have : (β mr : G) * y * x⁻¹ = (β mr : G) * (y * x⁻¹) := by group
                    rw [this]; exact M.mul_mem (β mr).2 hyx
              exact hiter (p ^ e)
            let γ : MulAut G := MulAut.conj (m₁.1)⁻¹ * φ ^ (p ^ e)
            have hγm : ∀ m : M, γ (m : G) = (m : G) := fun m => by
              rw [MulAut.mul_apply, hφ_pe_M m, ← hm₁, MulAut.conj_apply, MulAut.conj_apply]
              simp [mul_assoc]
            have hγx_M : γ x * x⁻¹ ∈ M := by
              have h1 : γ x * x⁻¹ = (m₁.1)⁻¹ * ((φ ^ (p ^ e)) x * x⁻¹) * (x * m₁.1 * x⁻¹) := by
                simp only [γ, MulAut.mul_apply, MulAut.conj_apply]; group
              rw [h1]
              exact M.mul_mem (M.mul_mem (M.inv_mem m₁.2) hφ_pe_x_mod) (hMn.conj_mem m₁.1 m₁.2 x)
            let c' : M := ⟨γ x * x⁻¹, hγx_M⟩
            have hc'_Z : c' ∈ Subgroup.center M := by
              rw [Subgroup.mem_center_iff]; intro m
              have h1 := map_mul γ (x * (τ.symm m).1 * x⁻¹) 1
              -- Better: γ(x * m' * x⁻¹) = γ(x) * γ(m') * γ(x)⁻¹ where γ fixes M!
              have hconj_γ : ∀ w : M, (c' : G) * (x * w.1 * x⁻¹) * (c' : G)⁻¹ = x * w.1 * x⁻¹ := by
                intro w
                have h2 : γ (x * w.1 * x⁻¹) = x * w.1 * x⁻¹ :=
                  hγm ⟨x * w.1 * x⁻¹, hMn.conj_mem w.1 w.2 x⟩
                rw [map_mul, map_mul, map_inv, hγm w] at h2
                have hγx_eq : γ x = (c' : G) * x := by simp [c']
                rw [hγx_eq] at h2
                simpa [mul_inv_rev, mul_assoc] using h2
              have h3 := hconj_γ (τ.symm m)
              have hτinv : x * (τ.symm m).1 * x⁻¹ = m.1 := by
                change (τ (τ.symm m) : G) = m.1; simp
              rw [hτinv] at h3
              apply Subtype.ext
              exact (eq_mul_of_mul_inv_eq h3).symm
            have hc'_kerN : (⟨c', hc'_Z⟩ : A) ∈ N.ker := by
              rw [MonoidHom.mem_ker]
              change (∏ i ∈ Finset.range p, (τA ^ i) ⟨c', hc'_Z⟩ : A) = 1
              apply Subtype.ext; apply Subtype.ext
              have h1 : γ (x ^ p) = x ^ p := hγm xp
              rw [map_pow] at h1
              have hγx_eq : γ x = (c' : G) * x := by simp [c']
              rw [hγx_eq, mul_pow_norm_formula τA (fun _ => rfl) ⟨c', hc'_Z⟩ p] at h1
              exact mul_right_cancel (b := x ^ p) (by simpa using h1)
            rw [← hH1] at hc'_kerN
            obtain ⟨a', ha'⟩ := hc'_kerN
            have hγ_inn : γ = MulAut.conj (a'.1 : G) := by
              ext g
              obtain ⟨⟨mg, kg⟩, rfl⟩ := (exists_unique_repr_index_prime hp hM hxM g).exists
              have ha'_m : MulAut.conj (a'.1 : G) (mg : G) = (mg : G) := by
                rw [MulAut.conj_apply]
                have hcomm : (mg : G) * (a'.1 : G) = (a'.1 : G) * (mg : G) :=
                  congrArg Subtype.val (Subgroup.mem_center_iff.mp a'.2 mg)
                rw [← hcomm, mul_inv_cancel_right]
              have ha'_x : MulAut.conj (a'.1 : G) x = γ x := by
                rw [MulAut.conj_apply]
                have hDa : (a'.1 : G) * (x * (a'.1 : G) * x⁻¹)⁻¹ = (c' : G) :=
                  congrArg (fun u : A => (u.1 : G)) ha'
                have hγx_eq : γ x = (c' : G) * x := by simp [c']
                rw [hγx_eq, ← hDa]; group
              simp only [map_mul, map_pow, hγm mg, ha'_m, ha'_x]
            have hφ_pe_inn : φ ^ (p ^ e) ∈ (MulAut.conj (G := G)).range := by
              have heq : φ ^ (p ^ e) = MulAut.conj (m₁.1 * (a'.1 : G)) := by
                rw [map_mul, ← hγ_inn]
                simp [γ]
              exact ⟨m₁.1 * (a'.1 : G), heq.symm⟩
            have hInn_p : IsPGroup p (MulAut.conj (G := G)).range := isPGroup_inner hG
            obtain ⟨e', he'⟩ := hInn_p.exists_orderOf_eq_pow ⟨φ ^ (p ^ e), hφ_pe_inn⟩
            have hφ_pow_eq1 : φ ^ (p ^ (e + e')) = 1 := by
              rw [pow_add, pow_mul]
              have h1 : (⟨φ ^ (p ^ e), hφ_pe_inn⟩ : (MulAut.conj (G := G)).range) ^ (p ^ e') = 1 :=
                he' ▸ pow_orderOf_eq_one _
              exact congrArg Subtype.val h1
            obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hφ_pow_eq1)
            exact ⟨φ, hnot_inn, ⟨k, hk⟩, hφZ⟩
        · -- Case C: every maximal subgroup is abelian!
          push Not at hCaseB
          exact gaschutz_minimal_nonabelian hp hG hnonab hCaseB

/-- **Gaschütz's Theorem** (1966): Every non-abelian finite $p$-group $G$ admits a non-inner
automorphism whose order in $\operatorname{Aut}(G)$ is a power of $p$. -/
theorem gaschutz_non_inner_p_power_automorphism
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ ∃ k : ℕ, orderOf φ = p ^ k := by
  obtain ⟨φ, h1, h2, _⟩ := gaschutz_strong hp (Nat.card G) G rfl hG hnonab
  exact ⟨φ, h1, h2⟩

/-- **Gaschütz's Outer Automorphism Corollary** (1966): Every finite $p$-group $G$ of cardinality
$|G| > p$ admits a non-inner automorphism. -/
theorem gaschutz_hasNonInnerAut_of_card_gt_prime
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hcard : p < Nat.card G) :
    HasNonInnerAut G := by
  by_cases hab : ∀ a b : G, a * b = b * a
  · let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
    rw [hasNonInnerAut_commGroup_iff]
    by_cases hexp2 : ∀ g : G, g ^ 2 = 1
    · -- Elementary abelian 2-group of card > p: first show p = 2!
      have hp2 : p = 2 := by
        have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (lt_trans hp.one_lt hcard)
        obtain ⟨g, hg⟩ := exists_ne (1 : G)
        have hdvd2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (hexp2 g)
        have hord2 : orderOf g = 2 :=
          (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd2).resolve_left (fun h => hg (orderOf_eq_one_iff.mp h))
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow g
        rw [hord2] at hk
        have hdvd : 2 ∣ p ^ k := by rw [← hk]
        exact (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp hdvd).symm
      subst hp2
      exact exists_aut_ne_one_of_exp_two hexp2 hcard
    · -- Not all elements have g^2 = 1, so inversion g ↦ g⁻¹ is a nontrivial automorphism!
      push Not at hexp2
      obtain ⟨g, hg⟩ := hexp2
      let invAut : MulAut G :=
        { toFun := fun x => x⁻¹
          invFun := fun x => x⁻¹
          left_inv := inv_inv
          right_inv := inv_inv
          map_mul' := fun a b => by rw [mul_inv_rev, mul_comm] }
      refine ⟨invAut, fun h1 => hg ?_⟩
      have hinv : g⁻¹ = g := MulEquiv.ext_iff.mp h1 g
      calc g ^ 2 = g * g := sq g
        _ = g * g⁻¹ := by rw [hinv]
        _ = 1 := mul_inv_cancel g
  · obtain ⟨φ, hφ, _⟩ := gaschutz_non_inner_p_power_automorphism p hp G hG hab
    exact ⟨φ, hφ⟩

end Gaschutz

/-! ## Section 5: Abdollahi's Class-2 Theorem (2007) -/

section Abdollahi

/-- Given a central homomorphism `f : G →* Z(G)` whose values lie in `ker f`,
`g ↦ g * f g` defines a central automorphism of `G`. -/
private noncomputable def centralAutOfHom {G : Type*} [Group G] [Finite G]
    (f : G →* Subgroup.center G) (hff : ∀ g : G, f (f g : G) = 1) : MulAut G := by
  let hom : G →* G :=
    { toFun := fun g => g * (f g : G)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [map_mul, Subgroup.coe_mul]
        have hcomm : b * (f a : G) = (f a : G) * b := Subgroup.mem_center_iff.mp (f a).2 b
        calc a * b * ((f a : G) * (f b : G))
            = a * (b * (f a : G)) * (f b : G) := by simp [mul_assoc]
          _ = a * ((f a : G) * b) * (f b : G) := by rw [hcomm]
          _ = (a * (f a : G)) * (b * (f b : G)) := by simp [mul_assoc] }
  have hinj : Function.Injective hom := by
    rw [injective_iff_map_eq_one]
    intro g hg
    change g * (f g : G) = 1 at hg
    have hg_eq : g = (f g : G)⁻¹ := eq_inv_of_mul_eq_one_left hg
    have hfg1 : f g = 1 := by
      conv_lhs => rw [hg_eq]
      rw [map_inv, hff g, inv_one]
    rw [hg_eq, hfg1]; simp
  exact MulEquiv.ofBijective hom (Finite.injective_iff_bijective.mp hinj)

private lemma centralAutOfHom_apply {G : Type*} [Group G] [Finite G]
    (f : G →* Subgroup.center G) (hff : ∀ g : G, f (f g : G) = 1) (g : G) :
    centralAutOfHom f hff g = g * (f g : G) := rfl

private lemma centralAutOfHom_pow_apply {G : Type*} [Group G] [Finite G]
    (f : G →* Subgroup.center G) (hff : ∀ g : G, f (f g : G) = 1) (k : ℕ) (g : G) :
    (centralAutOfHom f hff ^ k) g = g * (f g : G) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, centralAutOfHom_apply, map_mul, map_pow, hff g,
        one_pow, mul_one, mul_assoc, ← pow_succ]

private lemma centralAutOfHom_pow_eq_one {p : ℕ} {G : Type*} [Group G] [Finite G]
    (f : G →* Subgroup.center G) (hff : ∀ g : G, f (f g : G) = 1)
    (hfp : ∀ g : G, (f g) ^ p = 1) :
    centralAutOfHom f hff ^ p = 1 := by
  ext g
  rw [centralAutOfHom_pow_apply, MulAut.one_apply]
  have h1 : (f g : G) ^ p = 1 := congrArg Subtype.val (hfp g)
  rw [h1, mul_one]

/-- Pair centralizer `K(u, v) = {g | g u = u g ∧ g v = v g}` in a class-2 group with cyclic center
yields a unique representation `g = k * u^i * v^j` (`k ∈ K(u, v), i, j < n`) whenever
`∀ g, g^n ∈ Z(G)` and `orderOf ⁅u, v⁆ = n`. -/
private def pairCentralizer {G : Type*} [Group G] (u v : G) : Subgroup G where
  carrier := {g | g * u = u * g ∧ g * v = v * g}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨by calc a * b * u = a * (b * u) := mul_assoc _ _ _
          _ = a * (u * b) := by rw [hb.1]
          _ = a * u * b := (mul_assoc _ _ _).symm
          _ = u * a * b := by rw [ha.1]
          _ = u * (a * b) := mul_assoc _ _ _,
     by calc a * b * v = a * (b * v) := mul_assoc _ _ _
          _ = a * (v * b) := by rw [hb.2]
          _ = a * v * b := (mul_assoc _ _ _).symm
          _ = v * a * b := by rw [ha.2]
          _ = v * (a * b) := mul_assoc _ _ _⟩
  inv_mem' := fun {a} ha =>
    ⟨by calc a⁻¹ * u = a⁻¹ * (u * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * u) * a⁻¹ := by rw [ha.1]
          _ = u * a⁻¹ := by group,
     by calc a⁻¹ * v = a⁻¹ * (v * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * v) * a⁻¹ := by rw [ha.2]
          _ = v * a⁻¹ := by group⟩

private lemma center_le_pairCentralizer {G : Type*} [Group G] (u v : G) :
    Subgroup.center G ≤ pairCentralizer u v := fun _ hz =>
  ⟨(Subgroup.mem_center_iff.mp hz u).symm, (Subgroup.mem_center_iff.mp hz v).symm⟩

private lemma exists_unique_repr_cyclic_center {G : Type*} [Group G] [Finite G]
    (hc2 : commutator G ≤ Subgroup.center G) [IsCyclic (Subgroup.center G)]
    {n : ℕ} (hn : 0 < n) (hpowZ : ∀ g : G, g ^ n ∈ Subgroup.center G)
    {u v : G} (hord : orderOf ⁅u, v⁆ = n) :
    ∀ g : G, ∃! t : pairCentralizer u v × Fin n × Fin n,
      g = (t.1 : G) * u ^ t.2.1.val * v ^ t.2.2.val := by
  let c := ⁅u, v⁆
  have hcZ : c ∈ Subgroup.center G := comm_mem_center hc2 u v
  have hc_pow : c ^ n = 1 := hord ▸ pow_orderOf_eq_one c
  have hmem_zpow : ∀ w ∈ Subgroup.center G, w ^ n = 1 → ∃ r : Fin n, c ^ r.val = w := by
    intro w hw hwn
    have hdvd : orderOf (⟨w, hw⟩ : Subgroup.center G) ∣ orderOf (⟨c, hcZ⟩ : Subgroup.center G) := by
      rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hord]
      exact orderOf_dvd_of_pow_eq_one hwn
    have hle : Subgroup.zpowers (⟨w, hw⟩ : Subgroup.center G) ≤
        Subgroup.zpowers (⟨c, hcZ⟩ : Subgroup.center G) :=
      IsCyclic.subgroup_le_iff_card_dvd.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers]; exact hdvd)
    obtain ⟨m, hm⟩ := hle (Subgroup.mem_zpowers (⟨w, hw⟩ : Subgroup.center G))
    have hcm : c ^ m = w := congrArg Subtype.val hm
    have hmod_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (Nat.cast_ne_zero.mpr hn.ne')
    have hlt : (m % (n : ℤ)).toNat < n := by
      have := Int.emod_lt_of_pos m (Nat.cast_pos.mpr hn)
      omega
    refine ⟨⟨(m % (n : ℤ)).toNat, hlt⟩, ?_⟩
    have hdiv : (n : ℤ) * (m / n) + m % n = m := Int.mul_ediv_add_emod m n
    have hcn : c ^ (n : ℤ) = 1 := by simpa using hc_pow
    calc c ^ (m % (n : ℤ)).toNat = c ^ (m % (n : ℤ)) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
      _ = c ^ ((n : ℤ) * (m / n) + m % n) := by
          rw [zpow_add, zpow_mul, hcn, one_zpow, one_mul]
      _ = w := by rw [hdiv, hcm]
  intro g
  have hug_pow : ⁅u, g⁆ ^ n = 1 := by
    rw [← comm_pow_left hc2]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hpowZ u) g).symm
  have hgv_pow : ⁅g, v⁆ ^ n = 1 := by
    rw [← comm_pow_right hc2]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hpowZ v) g)
  obtain ⟨j, hj⟩ := hmem_zpow ⁅u, g⁆ (comm_mem_center hc2 u g) hug_pow
  obtain ⟨i, hi⟩ := hmem_zpow ⁅g, v⁆ (comm_mem_center hc2 g v) hgv_pow
  let k : G := g * (u ^ i.val * v ^ j.val)⁻¹
  have hk_mem : k ∈ pairCentralizer u v := by
    constructor
    · rw [← commutatorElement_eq_one_iff_mul_comm]
      have h1 : ⁅k, u⁆ = ⁅g, u⁆ * (⁅u ^ i.val, u⁆ * ⁅v ^ j.val, u⁆)⁻¹ := by
        simp only [k, comm_mul_left hc2, comm_inv_left hc2]
      rw [h1, comm_pow_left hc2, comm_pow_left hc2, commutatorElement_self, one_pow, one_mul,
        ← commutatorElement_inv u v, inv_pow, inv_inv, ← commutatorElement_inv u g, hj,
        inv_mul_cancel]
    · rw [← commutatorElement_eq_one_iff_mul_comm]
      have h1 : ⁅k, v⁆ = ⁅g, v⁆ * (⁅u ^ i.val, v⁆ * ⁅v ^ j.val, v⁆)⁻¹ := by
        simp only [k, comm_mul_left hc2, comm_inv_left hc2]
      rw [h1, comm_pow_left hc2, comm_pow_left hc2, commutatorElement_self, one_pow, mul_one,
        hi, mul_inv_cancel]
  refine ⟨(⟨k, hk_mem⟩, i, j), ?_, ?_⟩
  · simp [k, mul_assoc]
  · rintro ⟨k', i', j'⟩ hEq
    have hEq' : (k' : G) * u ^ i'.val * v ^ j'.val = (k : G) * u ^ i.val * v ^ j.val := by
      rw [← hEq]; simp [k, mul_assoc]
    have hcu : ∀ (w : pairCentralizer u v) (r s : Fin n),
        ⁅u, (w : G) * u ^ r.val * v ^ s.val⁆ = c ^ s.val := fun w r s => by
      simp only [comm_mul_right hc2, comm_pow_right hc2, commutatorElement_self, one_pow, mul_one,
        commutatorElement_eq_one_iff_mul_comm.mpr w.2.1.symm, one_mul, c]
    have hcv : ∀ (w : pairCentralizer u v) (r s : Fin n),
        ⁅(w : G) * u ^ r.val * v ^ s.val, v⁆ = c ^ r.val := fun w r s => by
      simp only [comm_mul_left hc2, comm_pow_left hc2, commutatorElement_self, one_pow, mul_one,
        commutatorElement_eq_one_iff_mul_comm.mpr w.2.2, one_mul, c]
    have hj_eq : j' = j := Fin.ext ((pow_injOn_Iio_orderOf (x := c))
      (by rw [Set.mem_Iio, hord]; exact j'.isLt)
      (by rw [Set.mem_Iio, hord]; exact j.isLt)
      (by dsimp only; rw [← hcu k' i' j', ← hcu ⟨k, hk_mem⟩ i j, hEq']))
    have hi_eq : i' = i := Fin.ext ((pow_injOn_Iio_orderOf (x := c))
      (by rw [Set.mem_Iio, hord]; exact i'.isLt)
      (by rw [Set.mem_Iio, hord]; exact i.isLt)
      (by dsimp only; rw [← hcv k' i' j', ← hcv ⟨k, hk_mem⟩ i j, hEq']))
    subst hi_eq; subst hj_eq
    have hk_eq : (k' : G) = k := mul_right_cancel (mul_right_cancel hEq')
    exact Prod.ext (Subtype.ext hk_eq) rfl

/-- Swap helper for class-2 `2`-groups of exponent `2` mod `Z(G)` with cyclic center:
if `⁅u, v⁆ ≠ 1` and `u^2 = v^2`, swapping `u ↔ v` while fixing `K(u, v)` yields a non-inner
automorphism of exact order `2`. -/
private lemma abdollahi_swap_case {G : Type*} [Group G] [Finite G]
    (hc2 : commutator G ≤ Subgroup.center G) [IsCyclic (Subgroup.center G)]
    (hpow2 : ∀ g : G, g ^ 2 ∈ Subgroup.center G)
    {u v : G} (huv_ne : ⁅u, v⁆ ≠ 1) (hsq_eq : u ^ 2 = v ^ 2) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = 2 := by
  have hcpow : ⁅u, v⁆ ^ 2 = 1 := by
    rw [← comm_pow_left hc2]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hpow2 u) v).symm
  have hord : orderOf ⁅u, v⁆ = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hcpow)).resolve_left
      (fun h => huv_ne (orderOf_eq_one_iff.mp h))
  let K := pairCentralizer u v
  have hZK : Subgroup.center G ≤ K := center_le_pairCentralizer u v
  have hrepr := exists_unique_repr_cyclic_center hc2 (by omega) hpow2 hord
  have huK : ∀ k ∈ K, k * u = u * k := fun _ hk => hk.1
  have hvK : ∀ k ∈ K, k * v = v * k := fun _ hk => hk.2
  have hcomm_swap : ⁅v, u⁆ = ⁅u, v⁆ := by
    rw [← commutatorElement_inv u v]
    exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hcpow)
  let φ := mulAutOfHyperbolic hc2 hZK (by omega) huK hvK (hZK (hpow2 u)) (hZK (hpow2 v))
    hord hrepr hvK huK hcomm_swap hsq_eq.symm hsq_eq
  have hφK : ∀ k : K, φ (k : G) = (k : G) :=
    mulAutOfHyperbolic_apply_mem hc2 hZK (by omega) huK hvK (hZK (hpow2 u)) (hZK (hpow2 v))
      hord hrepr hvK huK hcomm_swap hsq_eq.symm hsq_eq
  have hφu : φ u = v :=
    mulAutOfHyperbolic_apply_a hc2 hZK (by omega) huK hvK (hZK (hpow2 u)) (hZK (hpow2 v))
      hord hrepr hvK huK hcomm_swap hsq_eq.symm hsq_eq
  have hφv : φ v = u :=
    mulAutOfHyperbolic_apply_b hc2 hZK (by omega) huK hvK (hZK (hpow2 u)) (hZK (hpow2 v))
      hord hrepr hvK huK hcomm_swap hsq_eq.symm hsq_eq
  have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
    rintro ⟨w, hw⟩
    have hwu : w * u * w⁻¹ = v := by
      have := MulEquiv.ext_iff.mp hw u
      simpa [MulAut.conj_apply, hφu] using this
    have hveq : v = ⁅w, u⁆ * u := by rw [← hwu]; simp [commutatorElement_def]
    apply huv_ne
    rw [hveq, comm_mul_right hc2, commutatorElement_self, mul_one]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (comm_mem_center hc2 w u) u)
  have hφ2 : φ ^ 2 = 1 := by
    ext g
    obtain ⟨⟨kg, ig, jg⟩, rfl⟩ := (hrepr g).exists
    simp only [pow_two, MulAut.mul_apply, MulAut.one_apply, map_mul, map_pow, hφK kg, hφu, hφv]
  exact ⟨φ, hnot_inn, (nonInner_orderOf_eq_prime_iff Nat.prime_two hnot_inn).mpr hφ2⟩

/-- Case 1 of Abdollahi (2007): if `|Ω₁(Z(G))| > p`, a counting argument on central homomorphisms
`Hom((G/Z)/(G/Z)^p, Ω₁(Z))` produces a non-inner central automorphism of order `p`. -/
private lemma abdollahi_case_omega1_gt {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hc2 : commutator G ≤ Subgroup.center G)
    (hω_gt : p < Nat.card {z : Subgroup.center G // z ^ p = 1}) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  have : Fact p.Prime := ⟨hp⟩
  let Z := Subgroup.center G
  let Ω₁Z : Subgroup Z :=
    { carrier := {z | z ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ p = 1; rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun {a} ha => by change a⁻¹ ^ p = 1; rw [inv_pow, ha, inv_one] }
  let _ : CommGroup Ω₁Z :=
    { (inferInstance : Group Ω₁Z) with
      mul_comm := fun a b => Subtype.ext (mul_comm a.1 b.1) }
  have hΩ_card_eq : Nat.card Ω₁Z = Nat.card {z : Z // z ^ p = 1} := rfl
  have hΩ_p : IsPGroup p Ω₁Z := (hG.to_subgroup Z).to_subgroup Ω₁Z
  obtain ⟨r, hr⟩ := hΩ_p.exists_card_eq
  have hr2 : 2 ≤ r := by
    by_contra hlt; push Not at hlt
    have : r ≤ 1 := by omega
    have hle : p ^ r ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos this
    rw [pow_one] at hle
    rw [← hΩ_card_eq, hr] at hω_gt
    omega
  have hp2_le : p ^ 2 ≤ Nat.card Ω₁Z := by
    rw [hr]; exact Nat.pow_le_pow_right hp.pos hr2
  -- Q = G ⧸ Z is a non-cyclic finite abelian p-group.
  let Q := G ⧸ Z
  have hQ_comm : ∀ u v : Q, u * v = v * u := fun u v =>
    QuotientGroup.induction_on u fun a => QuotientGroup.induction_on v fun b => by
      have hc : ⁅a, b⁆ ∈ Z := comm_mem_center hc2 a b
      have h1 : (QuotientGroup.mk ⁅a, b⁆ : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr hc
      simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
      have h2 : (QuotientGroup.mk a : Q) * QuotientGroup.mk b * (QuotientGroup.mk a)⁻¹ =
          QuotientGroup.mk b := (eq_mul_of_mul_inv_eq h1).trans (one_mul _)
      exact eq_mul_of_mul_inv_eq h2
  let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
  have hQ_p : IsPGroup p Q := hG.to_quotient Z
  have hQ_nc : ¬ IsCyclic Q := by
    intro hcyc
    obtain ⟨q, hq⟩ := hcyc.exists_generator
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    apply hnonab; intro a b
    obtain ⟨ma, hma⟩ := hq (QuotientGroup.mk a)
    obtain ⟨mb, hmb⟩ := hq (QuotientGroup.mk b)
    dsimp only at hma hmb
    have haZ : a * (x ^ ma)⁻¹ ∈ Z := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_zpow, hma, mul_inv_cancel]
    have hbZ : b * (x ^ mb)⁻¹ ∈ Z := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_zpow, hmb, mul_inv_cancel]
    set za := a * (x ^ ma)⁻¹
    set zb := b * (x ^ mb)⁻¹
    have ha_eq : a = za * x ^ ma := by simp [za]
    have hb_eq : b = zb * x ^ mb := by simp [zb]
    rw [ha_eq, hb_eq]
    have hcz1 : x ^ ma * zb = zb * x ^ ma := Subgroup.mem_center_iff.mp hbZ (x ^ ma)
    have hcz2 : za * zb = zb * za := Subgroup.mem_center_iff.mp hbZ za
    have hcz3 : x ^ mb * za = za * x ^ mb := Subgroup.mem_center_iff.mp haZ (x ^ mb)
    calc za * x ^ ma * (zb * x ^ mb) = za * (x ^ ma * zb) * x ^ mb := by simp [mul_assoc]
      _ = za * zb * (x ^ ma * x ^ mb) := by rw [hcz1]; simp [mul_assoc]
      _ = zb * za * (x ^ mb * x ^ ma) := by rw [hcz2, (Commute.zpow_zpow_self x ma mb).eq]
      _ = zb * (x ^ mb * za) * x ^ ma := by
          rw [mul_assoc zb za, ← mul_assoc za, ← hcz3, ← mul_assoc zb]
      _ = zb * x ^ mb * (za * x ^ ma) := by simp [mul_assoc]
  -- powPQ : Q →* Q, q ↦ q^p; E₁ = Q ⧸ powPQ.range has card = |Ω₁(Q)| = |Ω₁(Inn(G))| = p^d (d ≥ 2).
  let powPQ : Q →* Q :=
    { toFun := fun q => q ^ p
      map_one' := one_pow p
      map_mul' := fun a b => mul_pow a b p }
  have hQ_omega_gt : p < Nat.card {q : Q // q ^ p = 1} := by
    by_contra hle; push Not at hle
    exact hQ_nc (isCyclic_of_card_omega1_le hp hQ_p hle)
  let E₁ := Q ⧸ powPQ.range
  have hE₁_card_eq : Nat.card E₁ = Nat.card {q : Q // q ^ p = 1} := by
    have h1 := Subgroup.card_mul_index powPQ.ker
    have h2 := Subgroup.card_mul_index powPQ.range
    have h3 : powPQ.ker.index = Nat.card powPQ.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange powPQ).toEquiv
    rw [h3] at h1
    have hpos : 0 < Nat.card powPQ.range := Nat.card_pos
    have heq : Nat.card powPQ.ker * Nat.card powPQ.range =
        powPQ.range.index * Nat.card powPQ.range := by rw [h1, mul_comm, h2]
    have hidx : powPQ.range.index = Nat.card powPQ.ker :=
      (Nat.eq_of_mul_eq_mul_right hpos heq).symm
    rw [← Subgroup.index_eq_card, hidx]; rfl
  have hE₁_p : IsPGroup p E₁ := hQ_p.to_quotient powPQ.range
  obtain ⟨d, hd⟩ := hE₁_p.exists_card_eq
  have hd2 : 2 ≤ d := by
    by_contra hlt; push Not at hlt
    have : d ≤ 1 := by omega
    have hle : p ^ d ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos this
    rw [pow_one] at hle
    omega
  have hE₁_exp : ∀ x : E₁, x ^ p = 1 := fun x =>
    QuotientGroup.induction_on x fun q => by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨q, rfl⟩
  -- |Hom(E₁, Ω₁Z)| = |Ω₁Z|^d ≥ (p^2)^d = p^(2d) > p^d = |Ω₁(Inn(G))|.
  have hHom_card : Nat.card (E₁ →* Ω₁Z) = (Nat.card Ω₁Z) ^ d :=
    card_monoidHom_of_exp_prime hp (fun a => Subtype.ext a.2) d E₁ hd hE₁_exp
  have hHom_gt : p ^ d < Nat.card (E₁ →* Ω₁Z) := by
    rw [hHom_card]
    calc p ^ d < p ^ (2 * d) := Nat.pow_lt_pow_right hp.one_lt (by omega)
      _ = (p ^ 2) ^ d := by rw [pow_mul]
      _ ≤ (Nat.card Ω₁Z) ^ d := Nat.pow_le_pow_left hp2_le d
  -- Identify {φ : Inn(G) // φ^p = 1} ≃ {q : Q // q^p = 1} so its card is p^d.
  have hker_conj : (MulAut.conj (G := G)).ker = Z := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h x
      have h1 : g * x * g⁻¹ = x := by
        have := MulEquiv.ext_iff.mp h x
        simpa [MulAut.conj_apply] using this
      exact (eq_mul_of_mul_inv_eq h1).symm
    · intro h; ext x
      rw [MulAut.conj_apply, MulAut.one_apply, ← h x, mul_inv_cancel_right]
  let eInn : Q ≃* (MulAut.conj (G := G)).range :=
    (QuotientGroup.quotientMulEquivOfEq hker_conj.symm).trans
      (QuotientGroup.quotientKerEquivRange (MulAut.conj (G := G)))
  have hInn_omega_card :
      Nat.card {φ : (MulAut.conj (G := G)).range // φ ^ p = 1} = p ^ d := by
    rw [← hd, hE₁_card_eq]
    refine Nat.card_congr
      { toFun := fun ⟨φ, hφ⟩ => ⟨eInn.symm φ, by rw [← map_pow, hφ, map_one]⟩
        invFun := fun ⟨q, hq⟩ => ⟨eInn q, by rw [← map_pow, hq, map_one]⟩
        left_inv := fun ⟨φ, _⟩ => Subtype.ext (eInn.apply_symm_apply φ)
        right_inv := fun ⟨q, _⟩ => Subtype.ext (eInn.symm_apply_apply q) }
  -- Map each f : E₁ →* Ω₁Z to a central automorphism φ_f with φ_f^p = 1.
  let π₁ : G →* E₁ := (QuotientGroup.mk' powPQ.range).comp (QuotientGroup.mk' Z)
  have hπ₁_surj : Function.Surjective π₁ :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  let liftF : (E₁ →* Ω₁Z) → (G →* Z) := fun f => (Ω₁Z.subtype.comp f).comp π₁
  have hlift_ff : ∀ (f : E₁ →* Ω₁Z) (g : G), liftF f (liftF f g : G) = 1 := fun f g => by
    have hz : (QuotientGroup.mk' Z) (liftF f g : G) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (liftF f g).2
    change Ω₁Z.subtype (f ((QuotientGroup.mk' powPQ.range) ((QuotientGroup.mk' Z) (liftF f g : G)))) = 1
    rw [hz, map_one, map_one, map_one]
  have hlift_fp : ∀ (f : E₁ →* Ω₁Z) (g : G), (liftF f g) ^ p = 1 := fun f g => (f (π₁ g)).2
  let autOf : (E₁ →* Ω₁Z) → MulAut G := fun f => centralAutOfHom (liftF f) (hlift_ff f)
  have hautOf_inj : Function.Injective autOf := by
    intro f₁ f₂ h12
    apply MonoidHom.ext
    intro e
    obtain ⟨g, rfl⟩ := hπ₁_surj e
    have hg := MulEquiv.ext_iff.mp h12 g
    rw [centralAutOfHom_apply, centralAutOfHom_apply] at hg
    have hval : (liftF f₁ g : G) = (liftF f₂ g : G) := mul_left_cancel hg
    exact Subtype.ext (Subtype.ext hval)
  by_contra hno
  push Not at hno
  have hall_inn : ∀ f : E₁ →* Ω₁Z, autOf f ∈ (MulAut.conj (G := G)).range := fun f => by
    by_contra hnot
    exact hno (autOf f) hnot
      ((nonInner_orderOf_eq_prime_iff hp hnot).mpr
        (centralAutOfHom_pow_eq_one (liftF f) (hlift_ff f) (hlift_fp f)))
  let embed : (E₁ →* Ω₁Z) → {φ : (MulAut.conj (G := G)).range // φ ^ p = 1} := fun f =>
    ⟨⟨autOf f, hall_inn f⟩, Subtype.ext (centralAutOfHom_pow_eq_one (liftF f) (hlift_ff f) (hlift_fp f))⟩
  have hembed_inj : Function.Injective embed := fun f₁ f₂ h =>
    hautOf_inj (congrArg (fun x => x.1.1) h)
  have hle : Nat.card (E₁ →* Ω₁Z) ≤ p ^ d := by
    rw [← hInn_omega_card]
    exact Nat.card_le_card_of_injective embed hembed_inj
  omega

/-- Case 2 of Abdollahi (2007): if `Z(G)` is cyclic, construct an explicit order-`p` non-inner
automorphism using a maximal-order pair `(a, b)` mod `Z(G)`. -/
private lemma abdollahi_case_cyclic_center {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hc2 : commutator G ≤ Subgroup.center G) [hZ_cyc : IsCyclic (Subgroup.center G)] :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  have : Fact p.Prime := ⟨hp⟩
  let Z := Subgroup.center G
  have hZ_p : IsPGroup p Z := hG.to_subgroup Z
  let Q := G ⧸ Z
  have hQ_p : IsPGroup p Q := hG.to_quotient Z
  -- Pick a₀ ∈ G maximizing orderOf (QuotientGroup.mk a₀ : Q) = p^e (with e ≥ 1).
  let _ := Fintype.ofFinite G
  obtain ⟨a₀, _, ha₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset G) (fun g => orderOf (QuotientGroup.mk g : Q))
      Finset.univ_nonempty
  obtain ⟨e, he_ord⟩ := hQ_p.exists_orderOf_eq_pow (QuotientGroup.mk a₀ : Q)
  have he_pos : 1 ≤ e := by
    by_contra h0; push Not at h0
    have he0 : e = 0 := by omega
    apply hnonab; intro u v
    have hu1 : orderOf (QuotientGroup.mk u : Q) ≤ 1 := by
      have := ha₀_max u (Finset.mem_univ u); rwa [he_ord, he0, pow_zero] at this
    have huZ : u ∈ Z := by
      rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
      exact Nat.le_antisymm hu1 (orderOf_pos _).nat_succ_le
    exact (Subgroup.mem_center_iff.mp huZ v).symm
  let n := p ^ e
  have hn_pos : 0 < n := pow_pos hp.pos e
  have hn_gt1 : 1 < n := by
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ < p ^ e := Nat.pow_lt_pow_right hp.one_lt he_pos
  have hpowZ : ∀ g : G, g ^ n ∈ Z := fun g => by
    obtain ⟨k, hk⟩ := hQ_p.exists_orderOf_eq_pow (QuotientGroup.mk g : Q)
    have hkle : k ≤ e := by
      have hle : p ^ k ≤ p ^ e := by
        rw [← hk, ← he_ord]; exact ha₀_max g (Finset.mem_univ g)
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    have hdvd : orderOf (QuotientGroup.mk g : Q) ∣ n := by
      rw [hk]; exact pow_dvd_pow p hkle
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  -- Since orderOf (mk a₀) = p^e, a₀^(p^(e-1)) ∉ Z, so ∃ b₀ with ⁅a₀^(p^(e-1)), b₀⁆ ≠ 1.
  have ha₀_notZ : a₀ ^ (p ^ (e - 1)) ∉ Z := by
    intro hmem
    have h1 : (QuotientGroup.mk a₀ : Q) ^ (p ^ (e - 1)) = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hmem
    have hdvd : p ^ e ∣ p ^ (e - 1) := he_ord ▸ orderOf_dvd_of_pow_eq_one h1
    have hle : p ^ e ≤ p ^ (e - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hex_b₀ : ∃ b₀ : G, ⁅a₀ ^ (p ^ (e - 1)), b₀⁆ ≠ 1 := by
    by_contra hall; push Not at hall
    apply ha₀_notZ
    rw [Subgroup.mem_center_iff]
    intro b₀
    exact (commutatorElement_eq_one_iff_mul_comm.mp (hall b₀)).symm
  obtain ⟨b₀, hb₀_ne⟩ := hex_b₀
  have hord_c₀ : orderOf ⁅a₀, b₀⁆ = n := by
    have hpow1 : ⁅a₀, b₀⁆ ^ n = 1 := by
      rw [← comm_pow_left hc2]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hpowZ a₀) b₀).symm
    obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow1)
    by_cases hke : k = e
    · rw [hk, hke]
    · exfalso
      have hk_le : k ≤ e - 1 := by omega
      have hdvd : orderOf ⁅a₀, b₀⁆ ∣ p ^ (e - 1) := by rw [hk]; exact pow_dvd_pow p hk_le
      have h1 : ⁅a₀, b₀⁆ ^ (p ^ (e - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
      rw [← comm_pow_left hc2] at h1
      exact hb₀_ne h1
  -- Split into three clean subcases: (2a) p odd, (2b) p = 2 ∧ e ≥ 2, (2c) p = 2 ∧ e = 1!
  by_cases hp2 : p = 2
  · subst hp2
    by_cases he2 : 2 ≤ e
    · -- Subcase 2b: p = 2, e ≥ 2 (n = 2^e ≥ 4).
      -- WLOG b^n ∈ zpowers (a^n) in cyclic Z.
      have hex_ab : ∃ a b : G, orderOf ⁅a, b⁆ = n ∧
          (⟨b ^ n, hpowZ b⟩ : Z) ∈ Subgroup.zpowers (⟨a ^ n, hpowZ a⟩ : Z) := by
        rcases zpowers_comparable_of_cyclic_pGroup hp hZ_p ⟨a₀ ^ n, hpowZ a₀⟩ ⟨b₀ ^ n, hpowZ b₀⟩ with
          h | h
        · refine ⟨b₀, a₀, ?_, h⟩
          rw [← commutatorElement_inv a₀ b₀, orderOf_inv, hord_c₀]
        · exact ⟨a₀, b₀, hord_c₀, h⟩
      obtain ⟨a, b, hab_ord, ⟨t, ht⟩⟩ := hex_ab
      have hbn_eq : (a ^ n) ^ t = b ^ n := congrArg Subtype.val ht
      let b₁ := b * a ^ (-t)
      have hab₁_eq : ⁅a, b₁⁆ = ⁅a, b⁆ := by
        simp only [b₁, comm_mul_right hc2, comm_zpow_right hc2, commutatorElement_self, one_zpow,
          mul_one]
      have hab₁_ord : orderOf ⁅a, b₁⁆ = n := hab₁_eq ▸ hab_ord
      let c₀ := ⁅a, b₁⁆
      have hc₀_pow : c₀ ^ n = 1 := hab₁_ord ▸ pow_orderOf_eq_one c₀
      let c₁ := c₀ ^ (2 ^ (e - 1))
      have hc₁_sq : c₁ ^ 2 = 1 := by
        simp only [c₁, ← pow_mul, ← pow_succ, Nat.sub_add_cancel he_pos]; exact hc₀_pow
      have hc₁_ne : c₁ ≠ 1 := by
        intro h1
        have hdvd : n ∣ 2 ^ (e - 1) := hab₁_ord ▸ orderOf_dvd_of_pow_eq_one h1
        have hle : 2 ^ e ≤ 2 ^ (e - 1) := Nat.le_of_dvd (pow_pos (by omega) _) hdvd
        have hlt : 2 ^ (e - 1) < 2 ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hc₁_ord : orderOf c₁ = 2 :=
        (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hc₁_sq)).resolve_left
          (fun h => hc₁_ne (orderOf_eq_one_iff.mp h))
      have hb₁_pow : b₁ ^ n = 1 ∨ b₁ ^ n = c₁ := by
        have h1 : b₁ ^ n = ⁅a ^ (-t), b⁆ ^ (n * (n - 1) / 2) := by
          rw [mul_pow_class2 hc2 b (a ^ (-t)) n]
          have hcancel : b ^ n * (a ^ (-t)) ^ n = 1 := by
            have ha : (a ^ (-t)) ^ n = ((a ^ n) ^ t)⁻¹ := by
              rw [← zpow_natCast (a ^ (-t)), ← zpow_mul, mul_comm (-t), zpow_mul, zpow_natCast,
                zpow_neg]
            rw [ha, hbn_eq, mul_inv_cancel]
          rw [hcancel, one_mul]
        have htri : n * (n - 1) / 2 = 2 ^ (e - 1) * (n - 1) := by
          have hmul : n * (n - 1) = 2 * (2 ^ (e - 1) * (n - 1)) := by
            have h2e : n = 2 * 2 ^ (e - 1) := by
              change 2 ^ e = 2 * 2 ^ (e - 1)
              rw [← pow_succ', Nat.sub_add_cancel he_pos]
            rw [h2e]; ring
          rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
        rw [h1, htri, comm_zpow_left hc2, ← hab₁_eq]
        change (c₀ ^ (-t)) ^ (2 ^ (e - 1) * (n - 1)) = 1 ∨
          (c₀ ^ (-t)) ^ (2 ^ (e - 1) * (n - 1)) = c₁
        have heq : (c₀ ^ (-t)) ^ (2 ^ (e - 1) * (n - 1)) = c₁ ^ ((-t) * ((n - 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast (c₀ ^ (-t)), ← zpow_mul, Nat.cast_mul]
          have hre : (-t) * ((2 ^ (e - 1) : ℕ) * ((n - 1 : ℕ) : ℤ)) =
              ((2 ^ (e - 1) : ℕ) : ℤ) * ((-t) * ((n - 1 : ℕ) : ℤ)) := by ring
          rw [hre, zpow_mul, zpow_natCast]
        rw [heq]
        exact zpow_eq_one_or_self_of_sq_eq_one hc₁_sq _
      -- Since |Z| = 2^m with m ≥ e ≥ 2, find z ∈ Z with z^2 = b₁^n!
      have hex_z : ∃ z : Z, (z : G) ^ 2 = b₁ ^ n := by
        rcases hb₁_pow with h1 | hc
        · exact ⟨1, by simp [h1]⟩
        · obtain ⟨z₀, hz₀⟩ := hZ_cyc.exists_generator
          have hord_z₀ : orderOf z₀ = Nat.card Z := orderOf_eq_card_of_forall_mem_zpowers hz₀
          obtain ⟨m, hm⟩ := hZ_p.exists_card_eq
          have hm2 : 2 ≤ m := by
            have hdvd : n ∣ Nat.card Z := by
              have h1 : orderOf (⟨c₀, comm_mem_center hc2 a b₁⟩ : Z) ∣ Nat.card Z :=
                orderOf_dvd_natCard _
              rwa [← Subgroup.orderOf_coe, hab₁_ord] at h1
            rw [hm] at hdvd
            have hle : 2 ^ e ≤ 2 ^ m := Nat.le_of_dvd (pow_pos (by omega) _) hdvd
            have hem : e ≤ m := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle
            omega
          let z₁ : Z := z₀ ^ (2 ^ (m - 2))
          have hz₁_sq_ord : orderOf (z₁ ^ 2) = 2 := by
            have hpow : z₁ ^ 2 = z₀ ^ (2 ^ (m - 1)) := by
              simp only [z₁, ← pow_mul]; congr 1
              rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
            rw [hpow, orderOf_pow' z₀ (by positivity), hord_z₀, hm]
            have hdvd : 2 ^ (m - 1) ∣ 2 ^ m := pow_dvd_pow 2 (Nat.sub_le m 1)
            rw [Nat.gcd_eq_right hdvd]
            have hmul : 2 ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
          have hz₁_mem : z₁ ^ 2 ∈ Subgroup.zpowers (⟨c₁, Subgroup.pow_mem _ (comm_mem_center hc2 a b₁) _⟩ : Z) := by
            have hle : Subgroup.zpowers (z₁ ^ 2) ≤
                Subgroup.zpowers (⟨c₁, Subgroup.pow_mem _ (comm_mem_center hc2 a b₁) _⟩ : Z) :=
              IsCyclic.subgroup_le_iff_card_dvd.mpr (by
                rw [Nat.card_zpowers, Nat.card_zpowers, hz₁_sq_ord, ← Subgroup.orderOf_coe, hc₁_ord])
            exact hle (Subgroup.mem_zpowers _)
          obtain ⟨r, hr⟩ := hz₁_mem
          have hval : c₁ ^ r = (z₁ : G) ^ 2 := congrArg Subtype.val hr
          have hz₁_ne : (z₁ : G) ^ 2 ≠ 1 := by
            intro h
            have : z₁ ^ 2 = 1 := Subtype.ext h
            rw [this, orderOf_one] at hz₁_sq_ord; omega
          have heqc : (z₁ : G) ^ 2 = c₁ :=
            hval ▸ (zpow_eq_one_or_self_of_sq_eq_one hc₁_sq r).resolve_left (by rwa [hval])
          exact ⟨z₁, heqc.trans hc.symm⟩
      obtain ⟨z, hz_sq⟩ := hex_z
      have hb₁_n_sq : (b₁ ^ n) ^ 2 = 1 := by
        rcases hb₁_pow with h1 | hc
        · rw [h1, one_pow]
        · rw [hc, hc₁_sq]
      have hz_n : (z : G) ^ n = 1 := by
        have h2d : n = 2 * (2 * 2 ^ (e - 2)) := by
          change 2 ^ e = 2 * (2 * 2 ^ (e - 2))
          rw [← pow_succ', ← pow_succ', show e - 2 + 1 + 1 = e by omega]
        rw [h2d, pow_mul, hz_sq, pow_mul, hb₁_n_sq, one_pow]
      have hb₁_half_n : (b₁ ^ (2 ^ (e - 1))) ^ n = 1 := by
        rw [← pow_mul, mul_comm (2 ^ (e - 1)) n, pow_mul]
        have h2d : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
          rw [← pow_succ', show e - 2 + 1 = e - 1 by omega]
        rw [h2d, pow_mul, hb₁_n_sq, one_pow]
      -- Construct φ fixing K(a, b₁), φ(a) = a * z * b₁^(2^(e-1)), φ(b₁) = b₁!
      let K := pairCentralizer a b₁
      have hZK : Z ≤ K := center_le_pairCentralizer a b₁
      have hrepr := exists_unique_repr_cyclic_center hc2 hn_pos hpowZ hab₁_ord
      have haK : ∀ k ∈ K, k * a = a * k := fun _ hk => hk.1
      have hbK : ∀ k ∈ K, k * b₁ = b₁ * k := fun _ hk => hk.2
      let a' := a * (z : G) * b₁ ^ (2 ^ (e - 1))
      have ha'K : ∀ k ∈ K, k * a' = a' * k := fun k hk => by
        have hkb : k * b₁ ^ (2 ^ (e - 1)) = b₁ ^ (2 ^ (e - 1)) * k :=
          (Commute.pow_right hk.2 _).eq
        have hkz : k * (z : G) = (z : G) * k := Subgroup.mem_center_iff.mp z.2 k
        calc k * (a * (z : G) * b₁ ^ (2 ^ (e - 1)))
            = (k * a) * (z : G) * b₁ ^ (2 ^ (e - 1)) := by simp [mul_assoc]
          _ = a * (k * (z : G)) * b₁ ^ (2 ^ (e - 1)) := by rw [hk.1]; simp [mul_assoc]
          _ = a * (z : G) * (k * b₁ ^ (2 ^ (e - 1))) := by rw [hkz]; simp [mul_assoc]
          _ = a' * k := by rw [hkb]; simp [a', mul_assoc]
      have hcomm' : ⁅a', b₁⁆ = ⁅a, b₁⁆ := by
        simp only [a', comm_mul_left hc2, comm_pow_left hc2, commutatorElement_self, one_pow,
          mul_one, commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp z.2 b₁).symm]
      have ha'n : a' ^ n = a ^ n := by
        have hza : a * (z : G) * b₁ ^ (2 ^ (e - 1)) = a * b₁ ^ (2 ^ (e - 1)) * (z : G) := by
          have hzb := Subgroup.mem_center_iff.mp z.2 (b₁ ^ (2 ^ (e - 1)))
          rw [mul_assoc a, ← hzb, ← mul_assoc a]
        rw [show a' = a * b₁ ^ (2 ^ (e - 1)) * (z : G) from hza,
          Commute.mul_pow (Subgroup.mem_center_iff.mp z.2 _), hz_n, mul_one,
          mul_pow_class2 hc2 a (b₁ ^ (2 ^ (e - 1))) n, hb₁_half_n, mul_one]
        have hdvd_exp : n ∣ 2 ^ (e - 1) * (n * (n - 1) / 2) := by
          have htri : n * (n - 1) / 2 = 2 ^ (e - 1) * (n - 1) := by
            have hmul : n * (n - 1) = 2 * (2 ^ (e - 1) * (n - 1)) := by
              have h2e : n = 2 * 2 ^ (e - 1) := by
                change 2 ^ e = 2 * 2 ^ (e - 1); rw [← pow_succ', Nat.sub_add_cancel he_pos]
              rw [h2e]; ring
            rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
          rw [htri]
          refine ⟨2 ^ (e - 2) * (n - 1), ?_⟩
          have hpow2 : 2 ^ (e - 1) * 2 ^ (e - 1) = n * 2 ^ (e - 2) := by
            change 2 ^ (e - 1) * 2 ^ (e - 1) = 2 ^ e * 2 ^ (e - 2)
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc 2 ^ (e - 1) * (2 ^ (e - 1) * (n - 1))
              = (2 ^ (e - 1) * 2 ^ (e - 1)) * (n - 1) := (mul_assoc _ _ _).symm
            _ = n * (2 ^ (e - 2) * (n - 1)) := by rw [hpow2, mul_assoc]
        obtain ⟨q, hq⟩ := hdvd_exp
        rw [comm_pow_left hc2, ← pow_mul, hq, pow_mul, ← comm_pow_left hc2]
        have hbn1 : ⁅b₁ ^ n, a⁆ = 1 :=
          commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hpowZ b₁) a).symm
        rw [hbn1, one_pow, mul_one]
      let φ := mulAutOfHyperbolic hc2 hZK hn_pos haK hbK (hZK (hpowZ a)) (hZK (hpowZ b₁))
        hab₁_ord hrepr ha'K hbK hcomm' ha'n rfl
      have hφK : ∀ k : K, φ (k : G) = (k : G) :=
        mulAutOfHyperbolic_apply_mem hc2 hZK hn_pos haK hbK (hZK (hpowZ a)) (hZK (hpowZ b₁))
          hab₁_ord hrepr ha'K hbK hcomm' ha'n rfl
      have hφa : φ a = a' :=
        mulAutOfHyperbolic_apply_a hc2 hZK hn_gt1 haK hbK (hZK (hpowZ a)) (hZK (hpowZ b₁))
          hab₁_ord hrepr ha'K hbK hcomm' ha'n rfl
      have hφb : φ b₁ = b₁ :=
        mulAutOfHyperbolic_apply_b hc2 hZK hn_gt1 haK hbK (hZK (hpowZ a)) (hZK (hpowZ b₁))
          hab₁_ord hrepr ha'K hbK hcomm' ha'n rfl
      have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
        rintro ⟨w, hw⟩
        have hwa : w * a * w⁻¹ = a * ((z : G) * b₁ ^ (2 ^ (e - 1))) := by
          have := MulEquiv.ext_iff.mp hw a
          simpa [MulAut.conj_apply, hφa, a', mul_assoc] using this
        have hcomm_mem : ⁅w, a⁆ ∈ Z := comm_mem_center hc2 w a
        have hwa' : w * a * w⁻¹ = a * ⁅w, a⁆ := by
          calc w * a * w⁻¹ = ⁅w, a⁆ * a := by simp [commutatorElement_def]
            _ = a * ⁅w, a⁆ := (Subgroup.mem_center_iff.mp hcomm_mem a).symm
        rw [hwa'] at hwa
        have heq_zb : (z : G) * b₁ ^ (2 ^ (e - 1)) = ⁅w, a⁆ := mul_left_cancel hwa.symm
        have hbZ : b₁ ^ (2 ^ (e - 1)) ∈ Z := by
          have : b₁ ^ (2 ^ (e - 1)) = (z : G)⁻¹ * ⁅w, a⁆ := by rw [← heq_zb]; group
          rw [this]; exact Z.mul_mem (Z.inv_mem z.2) hcomm_mem
        apply hc₁_ne
        change ⁅a, b₁⁆ ^ (2 ^ (e - 1)) = 1
        rw [← comm_pow_right hc2]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hbZ a)
      have hφ2 : φ ^ 2 = 1 := by
        have hφ2a : (φ ^ 2) a = a := by
          rw [pow_two, MulAut.mul_apply, hφa]
          simp only [a', map_mul, map_pow, hφa, hφb, hφK ⟨z.1, hZK z.2⟩]
          have hzb : b₁ ^ (2 ^ (e - 1)) * (z : G) = (z : G) * b₁ ^ (2 ^ (e - 1)) :=
            Subgroup.mem_center_iff.mp z.2 _
          have h2e : 2 ^ (e - 1) + 2 ^ (e - 1) = n := by
            change 2 ^ (e - 1) + 2 ^ (e - 1) = 2 ^ e
            rw [← two_mul, ← pow_succ', Nat.sub_add_cancel he_pos]
          calc a * (z : G) * b₁ ^ (2 ^ (e - 1)) * (z : G) * b₁ ^ (2 ^ (e - 1))
              = a * (z : G) * (b₁ ^ (2 ^ (e - 1)) * (z : G)) * b₁ ^ (2 ^ (e - 1)) := by simp [mul_assoc]
            _ = a * ((z : G) ^ 2 * (b₁ ^ (2 ^ (e - 1)) * b₁ ^ (2 ^ (e - 1)))) := by
                rw [hzb, sq]; simp [mul_assoc]
            _ = a * ((b₁ ^ n) ^ 2) := by rw [hz_sq, ← pow_add, h2e, sq]
            _ = a := by rw [hb₁_n_sq, mul_one]
        ext g
        obtain ⟨⟨kg, ig, jg⟩, rfl⟩ := (hrepr g).exists
        simp only [MulAut.one_apply, map_mul, map_pow, hφ2a]
        have hφ2K : (φ ^ 2) (kg : G) = (kg : G) := by
          rw [pow_two, MulAut.mul_apply, hφK kg, hφK kg]
        have hφ2b : (φ ^ 2) b₁ = b₁ := by
          rw [pow_two, MulAut.mul_apply, hφb, hφb]
        rw [hφ2K, hφ2b]
      exact ⟨φ, hnot_inn, (nonInner_orderOf_eq_prime_iff Nat.prime_two hnot_inn).mpr hφ2⟩
    · -- Subcase 2c: p = 2, e = 1 (n = 2, so ∀ g, g^2 ∈ Z!).
      have he1 : e = 1 := by omega
      have hn2 : n = 2 := by simp [n, he1]
      have hpow2 : ∀ g : G, g ^ 2 ∈ Z := fun g => hn2 ▸ hpowZ g
      let c₀ := ⁅a₀, b₀⁆
      have hord2 : orderOf c₀ = 2 := hn2 ▸ hord_c₀
      have hc₀_ne : c₀ ≠ 1 := fun h => by rw [h, orderOf_one] at hord2; omega
      have hc₀_sq : c₀ ^ 2 = 1 := hord2 ▸ pow_orderOf_eq_one c₀
      have hc₀_Z : c₀ ∈ Z := comm_mem_center hc2 a₀ b₀
      -- Subgroup Z₂ of squares in Z has index 2 in Z!
      let sqZ : Z →* Z :=
        { toFun := fun z => z ^ 2
          map_one' := one_pow 2
          map_mul' := fun x y => mul_pow x y 2 }
      let Z₂ : Subgroup Z := sqZ.range
      have hZ₂_idx : Z₂.index = 2 := by
        have h1 := Subgroup.card_mul_index sqZ.ker
        have h2 := Subgroup.card_mul_index Z₂
        have h3 : sqZ.ker.index = Nat.card Z₂ := by
          rw [Subgroup.index_eq_card]
          exact Nat.card_congr (QuotientGroup.quotientKerEquivRange sqZ).toEquiv
        rw [h3] at h1
        have hpos : 0 < Nat.card Z₂ := Nat.card_pos
        have heq : Nat.card sqZ.ker * Nat.card Z₂ = Z₂.index * Nat.card Z₂ := by
          rw [h1, mul_comm, h2]
        have hidx_eq : Z₂.index = Nat.card sqZ.ker := (Nat.eq_of_mul_eq_mul_right hpos heq).symm
        have hker_eq : sqZ.ker = Subgroup.zpowers (⟨c₀, hc₀_Z⟩ : Z) := by
          apply le_antisymm
          · intro z hz
            have hzdvd : orderOf z ∣ orderOf (⟨c₀, hc₀_Z⟩ : Z) := by
              rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe ⟨c₀, hc₀_Z⟩, hord2]
              exact orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hz)
            have hle : Subgroup.zpowers z ≤ Subgroup.zpowers (⟨c₀, hc₀_Z⟩ : Z) :=
              IsCyclic.subgroup_le_iff_card_dvd.mpr
                (by rw [Nat.card_zpowers, Nat.card_zpowers]; exact hzdvd)
            exact hle (Subgroup.mem_zpowers z)
          · rw [Subgroup.zpowers_le]
            exact Subtype.ext hc₀_sq
        rw [hidx_eq, hker_eq, Nat.card_zpowers, ← Subgroup.orderOf_coe, hord2]
      have hZ₂_ratio : ∀ x y : Z, x ∉ Z₂ → y ∉ Z₂ → x * y⁻¹ ∈ Z₂ := by
        intro x y hx hy
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
        have hcard : Nat.card (Z ⧸ Z₂) = 2 := by rw [← Subgroup.index_eq_card, hZ₂_idx]
        have hord_x : orderOf (QuotientGroup.mk x : Z ⧸ Z₂) = 2 :=
          orderOf_mk_eq_prime_of_index_eq_prime Nat.prime_two hZ₂_idx hx
        have htop : Subgroup.zpowers (QuotientGroup.mk x : Z ⧸ Z₂) = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_x, hcard])
        obtain ⟨r, hr⟩ := htop.symm ▸ Subgroup.mem_top (QuotientGroup.mk y : Z ⧸ Z₂)
        dsimp only at hr
        have hsq : (QuotientGroup.mk x : Z ⧸ Z₂) ^ 2 = 1 := hord_x ▸ pow_orderOf_eq_one _
        have hyne : (QuotientGroup.mk y : Z ⧸ Z₂) ≠ 1 := by
          rw [ne_eq, QuotientGroup.eq_one_iff]; exact hy
        exact ((zpow_eq_one_or_self_of_sq_eq_one hsq r).resolve_left (by rwa [hr])).symm.trans hr
      -- Split on whether a₀^2 * (b₀^2)⁻¹ ∈ Z₂.
      by_cases hratio : (⟨a₀ ^ 2, hpow2 a₀⟩ : Z) * (⟨b₀ ^ 2, hpow2 b₀⟩ : Z)⁻¹ ∈ Z₂
      · -- Subcase 2c(i): adjust b₀ by z ∈ Z so (b₀ * z)^2 = a₀^2, then swap!
        obtain ⟨z, hz⟩ := hratio
        have hz_eq : (z : G) ^ 2 = a₀ ^ 2 * (b₀ ^ 2)⁻¹ := congrArg Subtype.val hz
        let b' := b₀ * (z : G)
        have hcomm' : ⁅a₀, b'⁆ ≠ 1 := by
          have : ⁅a₀, b'⁆ = c₀ := by
            simp only [b', comm_mul_right hc2,
              commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp z.2 a₀),
              mul_one, c₀]
          rw [this]; exact hc₀_ne
        have hsq' : a₀ ^ 2 = b' ^ 2 := by
          rw [Commute.mul_pow (Subgroup.mem_center_iff.mp z.2 b₀), hz_eq]
          calc a₀ ^ 2 = a₀ ^ 2 * (b₀ ^ 2)⁻¹ * b₀ ^ 2 := by group
            _ = b₀ ^ 2 * (a₀ ^ 2 * (b₀ ^ 2)⁻¹) :=
                Subgroup.mem_center_iff.mp (hpow2 b₀) (a₀ ^ 2 * (b₀ ^ 2)⁻¹)
        exact abdollahi_swap_case hc2 hpow2 hcomm' hsq'
      · -- Subcase 2c(ii): one of a₀^2, b₀^2 is outside Z₂ and the other is in Z₂!
        have hex_ab : ∃ a b : G, ⁅a, b⁆ = c₀ ∧
            (⟨a ^ 2, hpow2 a⟩ : Z) ∉ Z₂ ∧ (⟨b ^ 2, hpow2 b⟩ : Z) ∈ Z₂ := by
          by_cases haZ₂ : (⟨a₀ ^ 2, hpow2 a₀⟩ : Z) ∈ Z₂
          · have hbZ₂ : (⟨b₀ ^ 2, hpow2 b₀⟩ : Z) ∉ Z₂ := fun hb =>
              hratio (Z₂.mul_mem haZ₂ (Z₂.inv_mem hb))
            have hba_eq : ⁅b₀, a₀⁆ = c₀ := by
              rw [← commutatorElement_inv a₀ b₀]
              exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hc₀_sq)
            exact ⟨b₀, a₀, hba_eq, hbZ₂, haZ₂⟩
          · have hbZ₂ : (⟨b₀ ^ 2, hpow2 b₀⟩ : Z) ∈ Z₂ := by
              by_contra hb
              exact hratio (hZ₂_ratio _ _ haZ₂ hb)
            exact ⟨a₀, b₀, rfl, haZ₂, hbZ₂⟩
        obtain ⟨a, b, hab_c₀, ha_notZ₂, hb_Z₂⟩ := hex_ab
        -- Adjust b by z ∈ Z so b₁^2 = 1!
        obtain ⟨zb, hzb⟩ := Z₂.inv_mem hb_Z₂
        let b₁ := b * (zb : G)
        have hb₁_sq : b₁ ^ 2 = 1 := by
          rw [Commute.mul_pow (Subgroup.mem_center_iff.mp zb.2 b)]
          have h1 : (zb : G) ^ 2 = (b ^ 2)⁻¹ := congrArg Subtype.val hzb
          rw [h1, mul_inv_cancel]
        have hab₁_c₀ : ⁅a, b₁⁆ = c₀ := by
          simp only [b₁, comm_mul_right hc2,
            commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp zb.2 a),
            mul_one, hab_c₀]
        have hab₁_ne : ⁅a, b₁⁆ ≠ 1 := hab₁_c₀ ▸ hc₀_ne
        have hab₁_ord : orderOf ⁅a, b₁⁆ = 2 := hab₁_c₀ ▸ hord2
        have hb₁a_c₀ : ⁅b₁, a⁆ = c₀ := by
          rw [← commutatorElement_inv a b₁, hab₁_c₀]
          exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hc₀_sq)
        by_cases hZ2 : Nat.card Z ≤ 2
        · -- m = 1: Z = {1, c₀}, Z₂ = {1}, so a^2 = c₀, hence (a * b₁)^2 = 1 = b₁^2 → swap!
          have ha_sq_c₀ : a ^ 2 = c₀ := by
            have htop : Subgroup.zpowers (⟨c₀, hc₀_Z⟩ : Z) = ⊤ :=
              Subgroup.eq_top_of_card_eq _ (by
                have hcard_c : Nat.card (Subgroup.zpowers (⟨c₀, hc₀_Z⟩ : Z)) = 2 := by
                  rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, hord2]
                have hge : 2 ≤ Nat.card Z := hcard_c ▸ Subgroup.card_le_card_group _
                omega)
            obtain ⟨r, hr⟩ := htop.symm ▸ Subgroup.mem_top (⟨a ^ 2, hpow2 a⟩ : Z)
            have hval : c₀ ^ r = a ^ 2 := congrArg Subtype.val hr
            have ha_ne1 : a ^ 2 ≠ 1 := fun h =>
              ha_notZ₂ ⟨1, Subtype.ext (by simp [h])⟩
            exact hval ▸ (zpow_eq_one_or_self_of_sq_eq_one hc₀_sq r).resolve_left (by rwa [hval])
          have hab₁_sq : (a * b₁) ^ 2 = b₁ ^ 2 := by
            rw [mul_pow_class2 hc2 a b₁ 2, ha_sq_c₀, hb₁_sq, mul_one, hb₁a_c₀]
            simpa [sq] using hc₀_sq
          have hcomm_ab₁ : ⁅a * b₁, b₁⁆ ≠ 1 := by
            rw [comm_mul_left hc2, commutatorElement_self, mul_one]; exact hab₁_ne
          exact abdollahi_swap_case hc2 hpow2 hcomm_ab₁ hab₁_sq
        · -- m ≥ 2: c₀ ∈ Z₂!
          push Not at hZ2
          have hc₀_Z₂ : (⟨c₀, hc₀_Z⟩ : Z) ∈ Z₂ := by
            obtain ⟨z₀, hz₀⟩ := hZ_cyc.exists_generator
            have hord_z₀ : orderOf z₀ = Nat.card Z := orderOf_eq_card_of_forall_mem_zpowers hz₀
            obtain ⟨m, hm⟩ := hZ_p.exists_card_eq
            have hm2 : 2 ≤ m := by
              by_contra hlt; push Not at hlt
              have : m ≤ 1 := by omega
              have : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
              omega
            let z₁ : Z := z₀ ^ (2 ^ (m - 2))
            have hz₁_sq_ord : orderOf (z₁ ^ 2) = 2 := by
              have hpow : z₁ ^ 2 = z₀ ^ (2 ^ (m - 1)) := by
                simp only [z₁, ← pow_mul]; congr 1
                rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
              rw [hpow, orderOf_pow' z₀ (by positivity), hord_z₀, hm]
              have hdvd : 2 ^ (m - 1) ∣ 2 ^ m := pow_dvd_pow 2 (Nat.sub_le m 1)
              rw [Nat.gcd_eq_right hdvd]
              have hmul : 2 ^ m = 2 ^ (m - 1) * 2 := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
            have hz₁_mem : z₁ ^ 2 ∈ Subgroup.zpowers (⟨c₀, hc₀_Z⟩ : Z) :=
              (IsCyclic.subgroup_le_iff_card_dvd.mpr (by
                rw [Nat.card_zpowers, Nat.card_zpowers, hz₁_sq_ord, ← Subgroup.orderOf_coe, hord2]))
                (Subgroup.mem_zpowers _)
            obtain ⟨r, hr⟩ := hz₁_mem
            have hval : c₀ ^ r = (z₁ ^ 2 : Z).1 := congrArg Subtype.val hr
            have hne1 : (z₁ ^ 2 : Z).1 ≠ 1 := fun h => by
              have : z₁ ^ 2 = 1 := Subtype.ext h
              rw [this, orderOf_one] at hz₁_sq_ord; omega
            have heqc : z₁ ^ 2 = ⟨c₀, hc₀_Z⟩ := Subtype.ext (by
              rw [← hval]
              exact (zpow_eq_one_or_self_of_sq_eq_one hc₀_sq r).resolve_left (by rwa [hval]))
            exact ⟨z₁, heqc⟩
          let K := pairCentralizer a b₁
          have hZK : Z ≤ K := center_le_pairCentralizer a b₁
          have hrepr := exists_unique_repr_cyclic_center hc2 (by omega) hpow2 hab₁_ord
          by_cases hk_out : ∃ k ∈ K, (⟨k ^ 2, hpow2 k⟩ : Z) ∉ Z₂
          · -- Adjust a by k₁ ∈ K with k₁^2 = a^2 so (a * k₁⁻¹)^2 = 1 = b₁^2 → swap!
            obtain ⟨k, hkK, hk_notZ₂⟩ := hk_out
            obtain ⟨z, hz⟩ := hZ₂_ratio ⟨a ^ 2, hpow2 a⟩ ⟨k ^ 2, hpow2 k⟩ ha_notZ₂ hk_notZ₂
            let k₁ := k * (z : G)
            have hk₁K : k₁ ∈ K := K.mul_mem hkK (hZK z.2)
            have hk₁_sq : k₁ ^ 2 = a ^ 2 := by
              rw [Commute.mul_pow (Subgroup.mem_center_iff.mp z.2 k)]
              have hz_eq : (z : G) ^ 2 = a ^ 2 * (k ^ 2)⁻¹ := congrArg Subtype.val hz
              rw [hz_eq]
              have hkc := Subgroup.mem_center_iff.mp (hpow2 k) (a ^ 2)
              calc k ^ 2 * (a ^ 2 * (k ^ 2)⁻¹) = a ^ 2 * (k ^ 2 * (k ^ 2)⁻¹) := by
                    rw [← mul_assoc, ← hkc, mul_assoc]
                _ = a ^ 2 := by group
            let a₁ := a * k₁⁻¹
            have ha₁_sq : a₁ ^ 2 = b₁ ^ 2 := by
              have hcomm : Commute a k₁⁻¹ := (K.inv_mem hk₁K).1.symm
              rw [Commute.mul_pow hcomm, inv_pow, hk₁_sq, mul_inv_cancel, hb₁_sq]
            have ha₁b₁_ne : ⁅a₁, b₁⁆ ≠ 1 := by
              have : ⁅a₁, b₁⁆ = c₀ := by
                simp only [a₁, comm_mul_left hc2, comm_inv_left hc2,
                  commutatorElement_eq_one_iff_mul_comm.mpr hk₁K.2, inv_one, mul_one, hab₁_c₀]
              rw [this]; exact hc₀_ne
            exact abdollahi_swap_case hc2 hpow2 ha₁b₁_ne ha₁_sq
          · -- Every k ∈ K has k^2 ∈ Z₂, and commutator K ≤ ⟨c₀⟩ ≤ Z₂!
            -- So a^2 ∉ Φ(K), yielding χK : K →* ⟨c₀⟩ with χK(a^2) = c₀ and χK(c₀) = 1.
            -- Extend across M₀ = ker(g ↦ ⁅g, b₁⁆) via mulAutOfMaximal with x = a, y = a * b₁!
            push Not at hk_out
            let ΦK : Subgroup K :=
              Subgroup.closure ({w : K | ∃ k : K, k ^ 2 = w} ∪ (commutator K : Set K))
            have hΦK_le_Z₂ : ∀ w ∈ ΦK, (⟨(w : G), by
                -- Note: not every element of ΦK need be in Z? Wait: every k^2 ∈ Z₂ ≤ Z and
                -- every commutator in K lies in commutator G ≤ Z! So ΦK ≤ Z₂!
                exact True.intro⟩ : {x : G // True}).1 ∈ (Z₂.map Z.subtype) := by
              -- Prove directly via Subgroup.closure_le!
              let Z₂G : Subgroup G := Z₂.map Z.subtype
              have hle : ΦK ≤ Z₂G.subgroupOf K := by
                rw [Subgroup.closure_le]
                rintro w (⟨k, rfl⟩ | hcomm)
                · exact ⟨⟨k.1 ^ 2, hpow2 k.1⟩, hk_out k.1 k.2, rfl⟩
                · -- commutator K ≤ Z₂G.subgroupOf K since every commutator in G has square 1 hence ∈ ⟨c₀⟩ ≤ Z₂!
                  have hcomm_le : commutator K ≤ Z₂G.subgroupOf K := by
                    rw [commutator, Subgroup.commutator_le]
                    intro x _ y _
                    have hxy_Z : ⁅x.1, y.1⁆ ∈ Z := comm_mem_center hc2 x.1 y.1
                    have hxy_sq : ⁅x.1, y.1⁆ ^ 2 = 1 := by
                      rw [← comm_pow_left hc2]
                      exact commutatorElement_eq_one_iff_mul_comm.mpr
                        (Subgroup.mem_center_iff.mp (hpow2 x.1) y.1).symm
                    have hmem_c₀ : (⟨⁅x.1, y.1⁆, hxy_Z⟩ : Z) ∈ Subgroup.zpowers (⟨c₀, hc₀_Z⟩ : Z) :=
                      (IsCyclic.subgroup_le_iff_card_dvd.mpr (by
                        rw [Nat.card_zpowers, Nat.card_zpowers, ← Subgroup.orderOf_coe,
                          ← Subgroup.orderOf_coe ⟨c₀, hc₀_Z⟩, hord2]
                        exact orderOf_dvd_of_pow_eq_one hxy_sq))
                        (Subgroup.mem_zpowers _)
                    obtain ⟨r, hr⟩ := hmem_c₀
                    have hxy_Z₂ : (⟨⁅x.1, y.1⁆, hxy_Z⟩ : Z) ∈ Z₂ := by
                      rw [← hr]; exact Z₂.zpow_mem hc₀_Z₂ r
                    exact ⟨⟨⁅x.1, y.1⁆, hxy_Z⟩, hxy_Z₂, rfl⟩
                  exact hcomm_le hcomm
              intro w hw
              exact hle hw
            have hΦK_norm : ΦK.Normal :=
              { conj_mem := fun w hw k => by
                  have hcomm_mem : ⁅k, w⁆ ∈ ΦK :=
                    Subgroup.subset_closure (Or.inr
                      (Subgroup.commutator_mem_commutator (Subgroup.mem_top k) (Subgroup.mem_top w)))
                  have heq : k * w * k⁻¹ = ⁅k, w⁆ * w := by simp [commutatorElement_def]
                  rw [heq]; exact ΦK.mul_mem hcomm_mem hw }
            let QK := K ⧸ ΦK
            have hQK_comm : ∀ u v : QK, u * v = v * u := fun u v =>
              QuotientGroup.induction_on u fun x => QuotientGroup.induction_on v fun y => by
                have hc : ⁅x, y⁆ ∈ ΦK := Subgroup.subset_closure (Or.inr
                  (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))
                have h1 : (QuotientGroup.mk ⁅x, y⁆ : QK) = 1 := (QuotientGroup.eq_one_iff _).mpr hc
                simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
                have h2 : (QuotientGroup.mk x : QK) * QuotientGroup.mk y * (QuotientGroup.mk x)⁻¹ =
                    QuotientGroup.mk y := (eq_mul_of_mul_inv_eq h1).trans (one_mul _)
                exact eq_mul_of_mul_inv_eq h2
            let _ : CommGroup QK := { (inferInstance : Group QK) with mul_comm := hQK_comm }
            have hQK_exp : ∀ q : QK, q ^ 2 = 1 := fun q =>
              QuotientGroup.induction_on q fun k => by
                rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
                exact Subgroup.subset_closure (Or.inl ⟨k, rfl⟩)
            let a2K : K := ⟨a ^ 2, hZK (hpow2 a)⟩
            have ha2K_notΦ : a2K ∉ ΦK := fun hmem => by
              obtain ⟨z, hz₂, hzeq⟩ := hΦK_le_Z₂ a2K hmem
              have : z = ⟨a ^ 2, hpow2 a⟩ := Subtype.ext hzeq
              exact ha_notZ₂ (this ▸ hz₂)
            have ha2K_ne : (QuotientGroup.mk a2K : QK) ≠ 1 := by
              rw [ne_eq, QuotientGroup.eq_one_iff]; exact ha2K_notΦ
            let C₀ := Subgroup.zpowers c₀
            have hc₀_powC : (⟨c₀, Subgroup.mem_zpowers c₀⟩ : C₀) ^ 2 = 1 := Subtype.ext hc₀_sq
            obtain ⟨χ₀, hχ₀⟩ := exists_hom_of_exp_prime Nat.prime_two hQK_exp ha2K_ne hc₀_powC
            let χK : K →* C₀ := χ₀.comp (QuotientGroup.mk' ΦK)
            have hχK_a2 : (χK a2K : G) = c₀ := congrArg Subtype.val hχ₀
            have hχK_c₀ : χK ⟨c₀, hZK hc₀_Z⟩ = 1 := by
              obtain ⟨z₁, hz₁⟩ := hc₀_Z₂
              have hz₁_val : (z₁ : G) ^ 2 = c₀ := congrArg Subtype.val hz₁
              have hc₀_inΦ : (⟨c₀, hZK hc₀_Z⟩ : K) ∈ ΦK :=
                Subgroup.subset_closure (Or.inl ⟨⟨z₁.1, hZK z₁.2⟩, Subtype.ext hz₁_val⟩)
              have hmk1 : (QuotientGroup.mk' ΦK) ⟨c₀, hZK hc₀_Z⟩ = 1 :=
                (QuotientGroup.eq_one_iff _).mpr hc₀_inΦ
              change χ₀ ((QuotientGroup.mk' ΦK) ⟨c₀, hZK hc₀_Z⟩) = 1
              rw [hmk1, map_one]
            -- Define M₀ = ker(g ↦ ⁅g, b₁⁆) (normal of index 2, a ∉ M₀, b₁ ∈ Z(M₀)).
            have hcomm_in_C₀ : ∀ g : G, ⁅g, b₁⁆ ∈ C₀ := fun g => by
              have hsq : ⁅g, b₁⁆ ^ 2 = 1 := by
                rw [← comm_pow_left hc2]
                exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hpow2 g) b₁).symm
              have hmem : (⟨⁅g, b₁⁆, comm_mem_center hc2 g b₁⟩ : Z) ∈ Subgroup.zpowers (⟨c₀, hc₀_Z⟩ : Z) :=
                (IsCyclic.subgroup_le_iff_card_dvd.mpr (by
                  rw [Nat.card_zpowers, Nat.card_zpowers, ← Subgroup.orderOf_coe,
                    ← Subgroup.orderOf_coe ⟨c₀, hc₀_Z⟩, hord2]
                  exact orderOf_dvd_of_pow_eq_one hsq))
                  (Subgroup.mem_zpowers _)
              obtain ⟨r, hr⟩ := hmem
              exact ⟨r, congrArg Subtype.val hr⟩
            let ψ : G →* C₀ :=
              { toFun := fun g => ⟨⁅g, b₁⁆, hcomm_in_C₀ g⟩
                map_one' := Subtype.ext (commutatorElement_one_left b₁)
                map_mul' := fun x y => Subtype.ext (comm_mul_left hc2 x y b₁) }
            let M₀ : Subgroup G := ψ.ker
            have hM₀_norm : M₀.Normal := ψ.normal_ker
            have hψ_surj : Function.Surjective ψ := by
              rintro ⟨x, ⟨r, rfl⟩⟩
              rcases zpow_eq_one_or_self_of_sq_eq_one hc₀_sq r with h1 | hc
              · exact ⟨1, Subtype.ext (by change ⁅(1 : G), b₁⁆ = c₀ ^ r; rw [h1]; exact commutatorElement_one_left b₁)⟩
              · exact ⟨a, Subtype.ext (by change ⁅a, b₁⁆ = c₀ ^ r; rw [hc]; exact hab₁_c₀)⟩
            have hM₀_idx : M₀.index = 2 := by
              rw [Subgroup.index_eq_card,
                Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
                Nat.card_zpowers, hord2]
            have ha_notM₀ : a ∉ M₀ := fun haM => by
              have : ⁅a, b₁⁆ = 1 := congrArg Subtype.val haM
              exact hab₁_ne this
            have hb₁_M₀ : b₁ ∈ M₀ := Subtype.ext (commutatorElement_self b₁)
            have hK_le_M₀ : K ≤ M₀ := fun k hk =>
              Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr hk.2)
            -- Every m ∈ M₀ has unique representation m = k * b₁^j (k ∈ K, j : Fin 2)!
            have hM₀_repr : ∀ m : M₀, ∃! kj : K × Fin 2, (m : G) = (kj.1 : G) * b₁ ^ kj.2.val := by
              intro m
              obtain ⟨⟨k, i, j⟩, hmeq, huniq⟩ := hrepr (m : G)
              have hi0 : i.val = 0 := by
                have h1 : ⁅(m : G), b₁⁆ = 1 := congrArg Subtype.val m.2
                rw [hmeq, comm_mul_left hc2, comm_mul_left hc2, comm_pow_left hc2,
                  comm_pow_left hc2, commutatorElement_self, one_pow, mul_one,
                  commutatorElement_eq_one_iff_mul_comm.mpr k.2.2, one_mul] at h1
                have hdvd : 2 ∣ i.val := by
                  have := orderOf_dvd_of_pow_eq_one h1; rwa [hab₁_ord] at this
                exact Nat.eq_zero_of_dvd_of_lt hdvd i.isLt
              refine ⟨(k, j), by simpa [hi0] using hmeq, ?_⟩
              rintro ⟨k', j'⟩ hkj'
              have h1 := huniq (k', ⟨0, by omega⟩, j') (by simpa using hkj')
              have h2 := huniq (k, ⟨0, by omega⟩, j) (by simpa [hi0] using hmeq)
              have h3 := h1.trans h2.symm
              exact Prod.ext (congrArg (Prod.fst : K × Fin 2 × Fin 2 → K) h3)
                (congrArg (fun t : K × Fin 2 × Fin 2 => t.2.2) h3)
            let repM : M₀ → K × Fin 2 := fun m => Classical.choose (hM₀_repr m)
            have hrepM_eq : ∀ m : M₀, (m : G) = ((repM m).1 : G) * b₁ ^ (repM m).2.val :=
              fun m => (Classical.choose_spec (hM₀_repr m)).1
            have hrepM_uniq : ∀ (k : K) (j : Fin 2) (hm : (k : G) * b₁ ^ j.val ∈ M₀),
                repM ⟨(k : G) * b₁ ^ j.val, hm⟩ = (k, j) := fun k j hm =>
              ((Classical.choose_spec (hM₀_repr ⟨(k : G) * b₁ ^ j.val, hm⟩)).2 (k, j) rfl).symm
            -- Homomorphism χM : M₀ →* C₀ sending k * b₁^j ↦ χK k.
            let χM : M₀ →* C₀ :=
              { toFun := fun m => χK (repM m).1
                map_one' := by
                  have h1 : repM 1 = (1, ⟨0, by omega⟩) :=
                    ((Classical.choose_spec (hM₀_repr 1)).2 (1, ⟨0, by omega⟩) (by simp)).symm
                  rw [h1, map_one]
                map_mul' := fun m₁ m₂ => by
                  set k₁ := (repM m₁).1; set j₁ := (repM m₁).2
                  set k₂ := (repM m₂).1; set j₂ := (repM m₂).2
                  have h1 := hrepM_eq m₁
                  have h2 := hrepM_eq m₂
                  have hmod : (j₁.val + j₂.val) % 2 < 2 := Nat.mod_lt _ (by omega)
                  have hb_pow : b₁ ^ (j₁.val + j₂.val) = b₁ ^ ((j₁.val + j₂.val) % 2) := by
                    conv_lhs => rw [← Nat.div_add_mod (j₁.val + j₂.val) 2, pow_add, pow_mul,
                      hb₁_sq, one_pow, one_mul]
                  have hprod : ((m₁ * m₂ : M₀) : G) =
                      ((k₁ * k₂ : K) : G) * b₁ ^ (⟨(j₁.val + j₂.val) % 2, hmod⟩ : Fin 2).val := by
                    have hbk₂ : b₁ ^ j₁.val * (k₂ : G) = (k₂ : G) * b₁ ^ j₁.val :=
                      (Commute.pow_left k₂.2.2.symm j₁.val).eq
                    calc ((m₁ * m₂ : M₀) : G) = (m₁ : G) * (m₂ : G) := rfl
                      _ = ((k₁ : G) * b₁ ^ j₁.val) * ((k₂ : G) * b₁ ^ j₂.val) := by rw [h1, h2]
                      _ = (k₁ : G) * (b₁ ^ j₁.val * (k₂ : G)) * b₁ ^ j₂.val := by simp [mul_assoc]
                      _ = ((k₁ * k₂ : K) : G) * b₁ ^ (j₁.val + j₂.val) := by
                          rw [hbk₂, pow_add]; simp [mul_assoc]
                      _ = ((k₁ * k₂ : K) : G) * b₁ ^ ((j₁.val + j₂.val) % 2) := by rw [hb_pow]
                  have hrep12 : repM (m₁ * m₂) = (k₁ * k₂, ⟨(j₁.val + j₂.val) % 2, hmod⟩) :=
                    ((Classical.choose_spec (hM₀_repr (m₁ * m₂))).2 _ hprod).symm
                  rw [hrep12, map_mul] }
            have hχM_K : ∀ k : K, χM ⟨k.1, hK_le_M₀ k.2⟩ = χK k := fun k => by
              have h1 : repM ⟨k.1, hK_le_M₀ k.2⟩ = (k, ⟨0, by omega⟩) :=
                ((Classical.choose_spec (hM₀_repr ⟨k.1, hK_le_M₀ k.2⟩)).2 (k, ⟨0, by omega⟩)
                  (by simp)).symm
              change χK (repM ⟨k.1, hK_le_M₀ k.2⟩).1 = χK k
              rw [h1]
            have hχM_b₁ : χM ⟨b₁, hb₁_M₀⟩ = 1 := by
              have h1 : repM ⟨b₁, hb₁_M₀⟩ = (1, ⟨1, by omega⟩) :=
                ((Classical.choose_spec (hM₀_repr ⟨b₁, hb₁_M₀⟩)).2 (1, ⟨1, by omega⟩)
                  (by simp)).symm
              change χK (repM ⟨b₁, hb₁_M₀⟩).1 = 1
              rw [h1, map_one]
            have hC₀_le_Z : C₀ ≤ Z := Subgroup.zpowers_le.mpr hc₀_Z
            have hχM_sq : ∀ m : M₀, (χM m : G) ^ 2 = 1 := fun m => by
              obtain ⟨r, hr⟩ := (χM m).2
              dsimp only at hr
              rw [← hr]
              rcases zpow_eq_one_or_self_of_sq_eq_one hc₀_sq r with h1 | hc
              · rw [h1, one_pow]
              · rw [hc, hc₀_sq]
            have hχM_self : ∀ m : M₀, χM ⟨(χM m : G), hK_le_M₀ (hZK (hC₀_le_Z (χM m).2))⟩ = 1 :=
              fun m => by
                rw [hχM_K ⟨(χM m : G), hZK (hC₀_le_Z (χM m).2)⟩]
                obtain ⟨r, hr⟩ := (χM m).2
                dsimp only at hr
                rcases zpow_eq_one_or_self_of_sq_eq_one hc₀_sq r with h1 | hc
                · have : (⟨(χM m : G), hZK (hC₀_le_Z (χM m).2)⟩ : K) = 1 :=
                    Subtype.ext (hr.symm.trans h1)
                  rw [this, map_one]
                · have : (⟨(χM m : G), hZK (hC₀_le_Z (χM m).2)⟩ : K) = ⟨c₀, hZK hc₀_Z⟩ :=
                    Subtype.ext (hr.symm.trans hc)
                  rw [this, hχK_c₀]
            -- Define central automorphism β : MulAut M₀ by β m = m * χM m (with β^2 = 1)!
            let χM_Z : M₀ →* Subgroup.center M₀ :=
              { toFun := fun m => ⟨⟨(χM m : G), hK_le_M₀ (hZK (hC₀_le_Z (χM m).2))⟩, by
                  rw [Subgroup.mem_center_iff]; intro w; apply Subtype.ext
                  exact Subgroup.mem_center_iff.mp (hC₀_le_Z (χM m).2) w.1⟩
                map_one' := by apply Subtype.ext; apply Subtype.ext; simp
                map_mul' := fun x y => by apply Subtype.ext; apply Subtype.ext; simp [map_mul] }
            let β : MulAut M₀ := centralAutOfHom χM_Z (fun m => by
              apply Subtype.ext; apply Subtype.ext
              exact congrArg (Subtype.val : C₀ → G) (hχM_self m))
            have hβ_apply : ∀ m : M₀, (β m : G) = (m : G) * (χM m : G) := fun m => rfl
            have hβ_sq : β ^ 2 = 1 :=
              centralAutOfHom_pow_eq_one χM_Z _ (fun m => by
                apply Subtype.ext; apply Subtype.ext; exact hχM_sq m)
            -- Lift β to φ : MulAut G with φ(a) = a * b₁ via mulAutOfMaximal!
            have hab₁_notM₀ : a * b₁ ∉ M₀ := fun h => by
              have : a ∈ M₀ := by
                have := M₀.mul_mem h (M₀.inv_mem hb₁_M₀); simpa [mul_assoc] using this
              exact ha_notM₀ this
            have hconj : ∀ m : M₀,
                (β ⟨a * m.1 * a⁻¹, hM₀_norm.conj_mem m.1 m.2 a⟩ : G) =
                  (a * b₁) * (β m : G) * (a * b₁)⁻¹ := by
              intro m
              rw [hβ_apply, hβ_apply]
              have hcomm_am_in_C₀ : ⁅a, m.1⁆ ∈ C₀ := by
                have hsq : ⁅a, m.1⁆ ^ 2 = 1 := by
                  rw [← comm_pow_left hc2]
                  exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hpow2 a) m.1).symm
                have hmem : (⟨⁅a, m.1⁆, comm_mem_center hc2 a m.1⟩ : Z) ∈ Subgroup.zpowers (⟨c₀, hc₀_Z⟩ : Z) :=
                  (IsCyclic.subgroup_le_iff_card_dvd.mpr (by
                    rw [Nat.card_zpowers, Nat.card_zpowers, ← Subgroup.orderOf_coe,
                      ← Subgroup.orderOf_coe ⟨c₀, hc₀_Z⟩, hord2]
                    exact orderOf_dvd_of_pow_eq_one hsq))
                    (Subgroup.mem_zpowers _)
                obtain ⟨r, hr⟩ := hmem
                exact ⟨r, congrArg Subtype.val hr⟩
              have hχ_am : χM ⟨⁅a, m.1⁆, hK_le_M₀ (hZK (hC₀_le_Z hcomm_am_in_C₀))⟩ = 1 := by
                rw [hχM_K ⟨⁅a, m.1⁆, hZK (hC₀_le_Z hcomm_am_in_C₀)⟩]
                obtain ⟨r, hr⟩ := id hcomm_am_in_C₀
                dsimp only at hr
                rcases zpow_eq_one_or_self_of_sq_eq_one hc₀_sq r with h1 | hc
                · have : (⟨⁅a, m.1⁆, hZK (hC₀_le_Z hcomm_am_in_C₀)⟩ : K) = 1 :=
                    Subtype.ext (hr.symm.trans h1)
                  rw [this, map_one]
                · have : (⟨⁅a, m.1⁆, hZK (hC₀_le_Z hcomm_am_in_C₀)⟩ : K) = ⟨c₀, hZK hc₀_Z⟩ :=
                    Subtype.ext (hr.symm.trans hc)
                  rw [this, hχK_c₀]
              have hconj_eq : (⟨a * m.1 * a⁻¹, hM₀_norm.conj_mem m.1 m.2 a⟩ : M₀) =
                  ⟨⁅a, m.1⁆, hK_le_M₀ (hZK (hC₀_le_Z hcomm_am_in_C₀))⟩ * m :=
                Subtype.ext (by simp [commutatorElement_def])
              have hχ_conj : χM ⟨a * m.1 * a⁻¹, hM₀_norm.conj_mem m.1 m.2 a⟩ = χM m := by
                rw [hconj_eq, map_mul, hχ_am, one_mul]
              rw [hχ_conj]
              have hmb₁ : b₁ * m.1 = m.1 * b₁ :=
                (commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val m.2)).symm
              have hχc : (a * b₁) * (χM m : G) = (χM m : G) * (a * b₁) :=
                Subgroup.mem_center_iff.mp (hC₀_le_Z (χM m).2) (a * b₁)
              calc a * m.1 * a⁻¹ * (χM m : G)
                  = (a * (b₁ * m.1 * b₁⁻¹) * a⁻¹) * (χM m : G) := by
                      rw [hmb₁, mul_inv_cancel_right]
                _ = (a * b₁) * m.1 * ((a * b₁)⁻¹ * (χM m : G)) := by simp [mul_inv_rev, mul_assoc]
                _ = (a * b₁) * (m.1 * (χM m : G)) * (a * b₁)⁻¹ := by
                      have hχc2 : (a * b₁)⁻¹ * (χM m : G) = (χM m : G) * (a * b₁)⁻¹ :=
                        Subgroup.mem_center_iff.mp (hC₀_le_Z (χM m).2) (a * b₁)⁻¹
                      rw [hχc2]; simp [mul_assoc]
            have hpow_lift : (β ⟨a ^ 2, pow_prime_mem_of_index_eq_prime hM₀_idx a⟩ : G) =
                (a * b₁) ^ 2 := by
              rw [hβ_apply]
              have hχa2 : (χM ⟨a ^ 2, pow_prime_mem_of_index_eq_prime hM₀_idx a⟩ : G) = c₀ := by
                have heq : (⟨a ^ 2, pow_prime_mem_of_index_eq_prime hM₀_idx a⟩ : M₀) =
                    ⟨a2K.1, hK_le_M₀ a2K.2⟩ := rfl
                rw [heq, hχM_K a2K, hχK_a2]
              rw [hχa2, mul_pow_class2 hc2 a b₁ 2, hb₁_sq, mul_one, hb₁a_c₀]
              simp
            let φ := mulAutOfMaximal Nat.prime_two hM₀_idx ha_notM₀ β hab₁_notM₀ hconj hpow_lift
            have hφm : ∀ m : M₀, φ (m : G) = (β m : G) :=
              mulAutOfMaximal_apply_mem Nat.prime_two hM₀_idx ha_notM₀ β hab₁_notM₀ hconj hpow_lift
            have hφa : φ a = a * b₁ :=
              mulAutOfMaximal_apply_x Nat.prime_two hM₀_idx ha_notM₀ β hab₁_notM₀ hconj hpow_lift
            have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
              rintro ⟨w, hw⟩
              have hwa : w * a * w⁻¹ = a * b₁ := by
                have := MulEquiv.ext_iff.mp hw a
                simpa [MulAut.conj_apply, hφa] using this
              have hcomm_mem : ⁅w, a⁆ ∈ Z := comm_mem_center hc2 w a
              have hwa' : w * a * w⁻¹ = a * ⁅w, a⁆ := by
                calc w * a * w⁻¹ = ⁅w, a⁆ * a := by simp [commutatorElement_def]
                  _ = a * ⁅w, a⁆ := (Subgroup.mem_center_iff.mp hcomm_mem a).symm
              rw [hwa'] at hwa
              have hb₁Z : b₁ ∈ Z := (mul_left_cancel hwa.symm) ▸ hcomm_mem
              exact hab₁_ne (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hb₁Z a))
            have hφ2 : φ ^ 2 = 1 := by
              have hφb₁ : φ b₁ = b₁ := by
                rw [hφm ⟨b₁, hb₁_M₀⟩, hβ_apply, hχM_b₁]; simp
              have hφ2a : (φ ^ 2) a = a := by
                rw [pow_two, MulAut.mul_apply, hφa, map_mul, hφa, hφb₁, mul_assoc, ← sq, hb₁_sq,
                  mul_one]
              ext g
              obtain ⟨⟨mg, kg⟩, rfl⟩ := (exists_unique_repr_index_prime Nat.prime_two hM₀_idx ha_notM₀ g).exists
              have hφ2m : (φ ^ 2) (mg : G) = (mg : G) := by
                rw [pow_two, MulAut.mul_apply, hφm mg, hφm (β mg)]
                have h1 : (β ^ 2) mg = mg := by rw [hβ_sq]; rfl
                rw [pow_two, MulAut.mul_apply] at h1
                exact congrArg Subtype.val h1
              simp only [MulAut.one_apply, map_mul, map_pow, hφ2m, hφ2a]
            exact ⟨φ, hnot_inn, (nonInner_orderOf_eq_prime_iff Nat.prime_two hnot_inn).mpr hφ2⟩
  · -- Subcase 2a: p odd!
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hn_odd : Odd n := hp_odd.pow
    have hdvd_tri : n ∣ n * (n - 1) / 2 := by
      obtain ⟨s, hs⟩ := hn_odd
      refine ⟨s, ?_⟩
      have hmul : n * (n - 1) = 2 * (n * s) := by
        have : n - 1 = 2 * s := by omega
        rw [this]; ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    have hex_ab : ∃ a b : G, orderOf ⁅a, b⁆ = n ∧
        (⟨b ^ n, hpowZ b⟩ : Z) ∈ Subgroup.zpowers (⟨a ^ n, hpowZ a⟩ : Z) := by
      rcases zpowers_comparable_of_cyclic_pGroup hp hZ_p ⟨a₀ ^ n, hpowZ a₀⟩ ⟨b₀ ^ n, hpowZ b₀⟩ with
        h | h
      · refine ⟨b₀, a₀, ?_, h⟩
        rw [← commutatorElement_inv a₀ b₀, orderOf_inv, hord_c₀]
      · exact ⟨a₀, b₀, hord_c₀, h⟩
    obtain ⟨a, b, hab_ord, ⟨t, ht⟩⟩ := hex_ab
    have hbn_eq : (a ^ n) ^ t = b ^ n := congrArg Subtype.val ht
    let b₁ := b * a ^ (-t)
    have hab₁_eq : ⁅a, b₁⁆ = ⁅a, b⁆ := by
      simp only [b₁, comm_mul_right hc2, comm_zpow_right hc2, commutatorElement_self, one_zpow,
        mul_one]
    have hab₁_ord : orderOf ⁅a, b₁⁆ = n := hab₁_eq ▸ hab_ord
    have hb₁_n : b₁ ^ n = 1 := by
      rw [mul_pow_class2 hc2 b (a ^ (-t)) n]
      have hcancel : b ^ n * (a ^ (-t)) ^ n = 1 := by
        have ha : (a ^ (-t)) ^ n = ((a ^ n) ^ t)⁻¹ := by
          rw [← zpow_natCast (a ^ (-t)), ← zpow_mul, mul_comm (-t), zpow_mul, zpow_natCast,
            zpow_neg]
        rw [ha, hbn_eq, mul_inv_cancel]
      rw [hcancel, one_mul]
      obtain ⟨q, hq⟩ := hdvd_tri
      rw [hq, pow_mul, ← comm_pow_left hc2]
      have h1 : ⁅(a ^ (-t)) ^ n, b⁆ = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm (-t), zpow_mul, zpow_natCast]
        exact commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp (Z.zpow_mem (hpowZ a) (-t)) b).symm
      rw [h1, one_pow]
    let K := pairCentralizer a b₁
    have hZK : Z ≤ K := center_le_pairCentralizer a b₁
    have hrepr := exists_unique_repr_cyclic_center hc2 hn_pos hpowZ hab₁_ord
    have haK : ∀ k ∈ K, k * a = a * k := fun _ hk => hk.1
    have hbK : ∀ k ∈ K, k * b₁ = b₁ * k := fun _ hk => hk.2
    let a' := a * b₁ ^ (p ^ (e - 1))
    have ha'K : ∀ k ∈ K, k * a' = a' * k := fun k hk => by
      have hkb := (Commute.pow_right hk.2 (p ^ (e - 1))).eq
      calc k * (a * b₁ ^ (p ^ (e - 1))) = k * a * b₁ ^ (p ^ (e - 1)) := (mul_assoc _ _ _).symm
        _ = a * (k * b₁ ^ (p ^ (e - 1))) := by rw [hk.1, mul_assoc]
        _ = a' * k := by rw [hkb, mul_assoc]
    have hcomm' : ⁅a', b₁⁆ = ⁅a, b₁⁆ := by
      simp only [a', comm_mul_left hc2, comm_pow_left hc2, commutatorElement_self, one_pow, mul_one]
    have ha'n : a' ^ n = a ^ n := by
      rw [mul_pow_class2 hc2 a (b₁ ^ (p ^ (e - 1))) n]
      have hbn' : (b₁ ^ (p ^ (e - 1))) ^ n = 1 := by
        rw [← pow_mul, mul_comm (p ^ (e - 1)) n, pow_mul, hb₁_n, one_pow]
      rw [hbn', mul_one]
      obtain ⟨q, hq⟩ := hdvd_tri
      rw [hq, pow_mul, ← comm_pow_left hc2, hbn', commutatorElement_one_left, one_pow, mul_one]
    let φ := mulAutOfHyperbolic hc2 hZK hn_pos haK hbK (hZK (hpowZ a)) (hZK (hpowZ b₁))
      hab₁_ord hrepr ha'K hbK hcomm' ha'n rfl
    have hφK : ∀ k : K, φ (k : G) = (k : G) :=
      mulAutOfHyperbolic_apply_mem hc2 hZK hn_pos haK hbK (hZK (hpowZ a)) (hZK (hpowZ b₁))
        hab₁_ord hrepr ha'K hbK hcomm' ha'n rfl
    have hφa : φ a = a' :=
      mulAutOfHyperbolic_apply_a hc2 hZK hn_gt1 haK hbK (hZK (hpowZ a)) (hZK (hpowZ b₁))
        hab₁_ord hrepr ha'K hbK hcomm' ha'n rfl
    have hφb : φ b₁ = b₁ :=
      mulAutOfHyperbolic_apply_b hc2 hZK hn_gt1 haK hbK (hZK (hpowZ a)) (hZK (hpowZ b₁))
        hab₁_ord hrepr ha'K hbK hcomm' ha'n rfl
    have hnot_inn : φ ∉ (MulAut.conj (G := G)).range := by
      rintro ⟨w, hw⟩
      have hwa : w * a * w⁻¹ = a * b₁ ^ (p ^ (e - 1)) := by
        have := MulEquiv.ext_iff.mp hw a
        simpa [MulAut.conj_apply, hφa, a'] using this
      have hcomm_mem : ⁅w, a⁆ ∈ Z := comm_mem_center hc2 w a
      have hwa' : w * a * w⁻¹ = a * ⁅w, a⁆ := by
        calc w * a * w⁻¹ = ⁅w, a⁆ * a := by simp [commutatorElement_def]
          _ = a * ⁅w, a⁆ := (Subgroup.mem_center_iff.mp hcomm_mem a).symm
      rw [hwa'] at hwa
      have hbZ : b₁ ^ (p ^ (e - 1)) ∈ Z := (mul_left_cancel hwa.symm) ▸ hcomm_mem
      have hc1 : ⁅a, b₁⁆ ^ (p ^ (e - 1)) = 1 := by
        rw [← comm_pow_right hc2]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hbZ a)
      have hdvd : n ∣ p ^ (e - 1) := hab₁_ord ▸ orderOf_dvd_of_pow_eq_one hc1
      have hle : p ^ e ≤ p ^ (e - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
      have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    have hφp : φ ^ p = 1 := by
      have hiter_a : ∀ r : ℕ, (φ ^ r) a = a * b₁ ^ (r * p ^ (e - 1)) := fun r => by
        induction r with
        | zero => simp
        | succ r ihr =>
            rw [pow_succ', MulAut.mul_apply, ihr, map_mul, map_pow, hφa, hφb]
            simp only [a', mul_assoc, ← pow_add, Nat.succ_mul]
            rw [add_comm (p ^ (e - 1))]
      have hiter_b : ∀ r : ℕ, (φ ^ r) b₁ = b₁ := fun r => by
        induction r with
        | zero => simp
        | succ r ihr => rw [pow_succ', MulAut.mul_apply, ihr, hφb]
      have hiter_K : ∀ r : ℕ, ∀ k : K, (φ ^ r) (k : G) = (k : G) := fun r => by
        induction r with
        | zero => intro k; simp
        | succ r ihr => intro k; rw [pow_succ', MulAut.mul_apply, ihr k, hφK k]
      ext g
      obtain ⟨⟨kg, ig, jg⟩, rfl⟩ := (hrepr g).exists
      have hpn : p * p ^ (e - 1) = n := by
        change p * p ^ (e - 1) = p ^ e; rw [← pow_succ', Nat.sub_add_cancel he_pos]
      simp only [MulAut.one_apply, map_mul, map_pow, hiter_K p kg, hiter_a p, hpn, hb₁_n,
        mul_one, hiter_b p]
    exact ⟨φ, hnot_inn, (nonInner_orderOf_eq_prime_iff hp hnot_inn).mpr hφp⟩

/-- **Abdollahi's Class-$2$ Theorem** (2007): Every non-abelian finite $p$-group $G$ of nilpotency
class $2$ ($[G, G] \le Z(G)$) admits a non-inner automorphism of exact order $p$. -/
theorem abdollahi_class_two_non_inner_order_p
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hclass2 : commutator G ≤ Subgroup.center G) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  by_cases hω : p < Nat.card {z : Subgroup.center G // z ^ p = 1}
  · exact abdollahi_case_omega1_gt hp hG hnonab hclass2 hω
  · push Not at hω
    have : IsCyclic (Subgroup.center G) :=
      isCyclic_of_card_omega1_le hp (hG.to_subgroup _) hω
    exact abdollahi_case_cyclic_center hp hG hnonab hclass2

end Abdollahi


end NonInnerAutomorphism
