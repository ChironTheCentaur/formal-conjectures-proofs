module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.NumberTheory.Divisors

@[expose] public section

set_option autoImplicit false

namespace LeinsterGroup

open scoped Classical in
def IsLeinster (G : Type*) [Group G] [Fintype G] : Prop :=
  ∑ H : {H : Subgroup G // H.Normal}, Nat.card H = 2 * Fintype.card G

/-! ### Shared helper for cyclic groups -/

open scoped Classical in
private lemma sum_card_subgroups_of_isCyclic (G : Type*) [Group G] [Fintype G] [IsCyclic G] :
    ∑ H : Subgroup G, Nat.card H = ∑ d ∈ (Fintype.card G).divisors, d := by
  refine Finset.sum_nbij (fun H : Subgroup G => Nat.card H) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro H _
    rw [Nat.mem_divisors]
    refine ⟨?_, Fintype.card_ne_zero⟩
    rw [← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card H
  · intro H₁ _ H₂ _ h
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr h
  · intro d hd
    rw [Finset.mem_coe, Nat.mem_divisors] at hd
    obtain ⟨hdvd, hn0⟩ := hd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    refine ⟨Subgroup.zpowers (g ^ (Fintype.card G / d)), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only
    have hord : orderOf g = Fintype.card G := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
    rw [Nat.card_zpowers, orderOf_pow g, hord,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd hn0]

/-! ### Part 1: Finite abelian Leinster groups -/

private lemma isAddCyclic_pi_zmod_finset {ι : Type*} [DecidableEq ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hcop : Pairwise fun i j => (m i).Coprime (m j)) (s : Finset ι) :
    IsAddCyclic ((i : s) → ZMod (m i)) ∧ Nat.card ((i : s) → ZMod (m i)) = ∏ i ∈ s, m i := by
  induction s using Finset.induction_on with
  | empty =>
    have : Subsingleton ((i : (∅ : Finset ι)) → ZMod (m i)) :=
      ⟨fun f g => funext fun ⟨x, hx⟩ => (Finset.notMem_empty x hx).elim⟩
    refine ⟨⟨0, fun x => ⟨0, Subsingleton.elim _ _⟩⟩, ?_⟩
    simp
  | @insert a s ha ih =>
    have : NeZero (m a) := ⟨(hm a).ne'⟩
    let e : ((i : ↥(insert a s)) → ZMod (m i)) ≃+ ZMod (m a) × ((i : s) → ZMod (m i)) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if h : i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f => by
          ext ⟨i, hi⟩
          dsimp
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨x, g⟩ => by
          apply Prod.ext
          · simp
          · ext ⟨i, hi⟩
            have hia : i ≠ a := fun h => ha (h ▸ hi)
            simp [hia]
        map_add' := fun _ _ => rfl }
    have hcard : Nat.card ((i : ↥(insert a s)) → ZMod (m i)) = ∏ i ∈ insert a s, m i := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, ih.2, Finset.prod_insert ha]
    have hcyc : IsAddCyclic ((i : ↥(insert a s)) → ZMod (m i)) := by
      rw [e.isAddCyclic]
      refine AddGroup.isAddCyclic_prod_iff.mpr ⟨inferInstance, ih.1, ?_⟩
      rw [Nat.card_zmod, ih.2]
      exact Nat.Coprime.prod_right fun i hi => hcop (fun h => ha (h ▸ hi))
    exact ⟨hcyc, hcard⟩

private lemma exists_surjective_zmod_prod_of_not_isCyclic
    (G : Type*) [CommGroup G] [Fintype G] (hnc : ¬ IsCyclic G) :
    ∃ p : ℕ, p.Prime ∧ ∃ φ : G →* Multiplicative (ZMod p × ZMod p), Function.Surjective φ := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  let eqv' : Additive G ≃+ ((i : ι) → ZMod (p i ^ e i)) := eqv.trans (DirectSum.addEquivProd _)
  have hex : ∃ i j : ι, i ≠ j ∧ e i ≠ 0 ∧ e j ≠ 0 ∧ p i = p j := by
    by_contra hall
    push Not at hall
    have hcop : Pairwise fun i j : ι => (p i ^ e i).Coprime (p j ^ e j) := by
      intro i j hij
      by_cases hi : e i = 0
      · simp [hi]
      by_cases hj : e j = 0
      · simp [hj]
      exact ((Nat.coprime_primes (hp i) (hp j)).mpr (hall i j hij hi hj)).pow _ _
    have hm : ∀ i : ι, 0 < p i ^ e i := fun i => pow_pos (hp i).pos _
    have hcyc_fin := (isAddCyclic_pi_zmod_finset (fun i => p i ^ e i) hm hcop Finset.univ).1
    let eu : ((i : ι) → ZMod (p i ^ e i)) ≃+ ((i : (Finset.univ : Finset ι)) → ZMod (p i.1 ^ e i.1)) :=
      { toFun := fun f i => f i.1
        invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have hcyc_pi : IsAddCyclic ((i : ι) → ZMod (p i ^ e i)) := eu.isAddCyclic.mpr hcyc_fin
    have hcyc_add : IsAddCyclic (Additive G) := eqv'.isAddCyclic.mpr hcyc_pi
    obtain ⟨g, hg⟩ := hcyc_add
    exact hnc ⟨Additive.toMul g, fun x => hg (Additive.ofMul x)⟩
  obtain ⟨i, j, hij, hei, hej, hpij⟩ := hex
  let q : ℕ := p i
  have hq : q.Prime := hp i
  have : NeZero q := ⟨hq.ne_zero⟩
  have hdvd₁ : q ∣ p i ^ e i := dvd_pow_self q hei
  have hdvd₂ : q ∣ p j ^ e j := by rw [← hpij]; exact dvd_pow_self q hej
  let cast₁ : ZMod (p i ^ e i) →+ ZMod q := (ZMod.castHom hdvd₁ (ZMod q)).toAddMonoidHom
  let cast₂ : ZMod (p j ^ e j) →+ ZMod q := (ZMod.castHom hdvd₂ (ZMod q)).toAddMonoidHom
  let ψ : ((k : ι) → ZMod (p k ^ e k)) →+ ZMod q × ZMod q :=
    (cast₁.comp (Pi.evalAddMonoidHom (fun k => ZMod (p k ^ e k)) i)).prod
      (cast₂.comp (Pi.evalAddMonoidHom (fun k => ZMod (p k ^ e k)) j))
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨x, y⟩
    refine ⟨fun k => if k = i then (x.val : ZMod (p k ^ e k))
      else if k = j then (y.val : ZMod (p k ^ e k)) else 0, ?_⟩
    apply Prod.ext
    · change ZMod.castHom hdvd₁ (ZMod q) (if i = i then (x.val : ZMod (p i ^ e i))
        else if i = j then (y.val : ZMod (p i ^ e i)) else 0) = x
      simp
    · change ZMod.castHom hdvd₂ (ZMod q) (if j = i then (x.val : ZMod (p j ^ e j))
        else if j = j then (y.val : ZMod (p j ^ e j)) else 0) = y
      simp [hij.symm]
  let φ : G →* Multiplicative (ZMod q × ZMod q) :=
    { toFun := fun g => Multiplicative.ofAdd (ψ (eqv' (Additive.ofMul g)))
      map_one' := by simp
      map_mul' := fun x y => by simp [ofMul_mul, map_add, ofAdd_add] }
  refine ⟨q, hq, φ, ?_⟩
  intro z
  obtain ⟨f, hf⟩ := hψ_surj (Multiplicative.toAdd z)
  refine ⟨Additive.toMul (eqv'.symm f), ?_⟩
  change Multiplicative.ofAdd (ψ (eqv' (Additive.ofMul (Additive.toMul (eqv'.symm f))))) = z
  simp [hf]

open scoped Classical in
private lemma two_mul_card_lt_sum_card_subgroups_of_surjective_zmod_prod
    (G : Type*) [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (φ : G →* Multiplicative (ZMod p × ZMod p)) (hφ : Function.Surjective φ) :
    2 * Fintype.card G < ∑ H : Subgroup G, Nat.card H := by
  have : Fact p.Prime := ⟨hp⟩
  let m : ℕ := Nat.card φ.ker
  have hm_pos : 0 < m := Nat.card_pos
  have hcard_prod : Nat.card (Multiplicative (ZMod p × ZMod p)) = p * p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hcard_zmod : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard_G : Fintype.card G = m * (p * p) := by
    have h := Subgroup.card_ker_mul_card_of_surjective hφ
    rw [hcard_prod, Nat.card_eq_fintype_card (α := G)] at h
    exact h.symm
  let fa : ZMod p → G →* Multiplicative (ZMod p) := fun a =>
    { toFun := fun g =>
        Multiplicative.ofAdd ((Multiplicative.toAdd (φ g)).1 + a * (Multiplicative.toAdd (φ g)).2)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, mul_add, ← ofAdd_add]
        congr 1
        ring }
  let fInf : G →* Multiplicative (ZMod p) :=
    { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd (φ g)).2
      map_one' := by simp
      map_mul' := fun x y => by simp [map_mul, toAdd_mul, ofAdd_add] }
  have hfa_surj : ∀ a, Function.Surjective (fa a) := by
    intro a z
    obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd (Multiplicative.toAdd z, 0))
    refine ⟨g, ?_⟩
    change Multiplicative.ofAdd ((Multiplicative.toAdd (φ g)).1 +
      a * (Multiplicative.toAdd (φ g)).2) = z
    simp [hg]
  have hfInf_surj : Function.Surjective fInf := by
    intro z
    obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd (0, Multiplicative.toAdd z))
    refine ⟨g, ?_⟩
    change Multiplicative.ofAdd (Multiplicative.toAdd (φ g)).2 = z
    simp [hg]
  have hcard_fa : ∀ a, Nat.card (fa a).ker = m * p := by
    intro a
    have h := Subgroup.card_ker_mul_card_of_surjective (hfa_surj a)
    rw [hcard_zmod, Nat.card_eq_fintype_card (α := G), hcard_G] at h
    have : Nat.card (fa a).ker * p = (m * p) * p := by linarith
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  have hcard_fInf : Nat.card fInf.ker = m * p := by
    have h := Subgroup.card_ker_mul_card_of_surjective hfInf_surj
    rw [hcard_zmod, Nat.card_eq_fintype_card (α := G), hcard_G] at h
    have : Nat.card fInf.ker * p = (m * p) * p := by linarith
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  have hcard_top : Nat.card (⊤ : Subgroup G) = m * (p * p) := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, hcard_G]
  let idx : Fin 3 ⊕ ZMod p → Subgroup G
    | Sum.inl 0 => ⊤
    | Sum.inl 1 => φ.ker
    | Sum.inl 2 => fInf.ker
    | Sum.inr a => (fa a).ker
  have hcard_lt₁ : m < m * p := by nlinarith [hp.two_le]
  have hcard_lt₂ : m * p < m * (p * p) := by nlinarith [hp.two_le]
  have hinf_ne_fa : ∀ a, fInf.ker ≠ (fa a).ker := by
    intro a heq
    obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd (1, 0))
    have hmem₁ : g ∈ fInf.ker := by
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (Multiplicative.toAdd (φ g)).2 = 1
      simp [hg]
    have hmem₂ : g ∈ (fa a).ker := heq ▸ hmem₁
    rw [MonoidHom.mem_ker] at hmem₂
    change Multiplicative.ofAdd ((Multiplicative.toAdd (φ g)).1 +
      a * (Multiplicative.toAdd (φ g)).2) = 1 at hmem₂
    simp [hg] at hmem₂
  have hfa_inj : ∀ a b, (fa a).ker = (fa b).ker → a = b := by
    intro a b heq
    obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd (-a, 1))
    have hmem₁ : g ∈ (fa a).ker := by
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd ((Multiplicative.toAdd (φ g)).1 +
        a * (Multiplicative.toAdd (φ g)).2) = 1
      simp [hg]
    have hmem₂ : g ∈ (fa b).ker := heq ▸ hmem₁
    rw [MonoidHom.mem_ker] at hmem₂
    change Multiplicative.ofAdd ((Multiplicative.toAdd (φ g)).1 +
      b * (Multiplicative.toAdd (φ g)).2) = 1 at hmem₂
    simp [hg] at hmem₂
    have h0 : -a + b = 0 := by simpa using Multiplicative.ofAdd.injective hmem₂
    exact neg_add_eq_zero.mp h0
  have hidx_inj : Function.Injective idx := by
    rintro (x | a) (y | b) h
    · fin_cases x <;> fin_cases y
      · rfl
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_top] at hc; omega
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_top, hcard_fInf] at hc; omega
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_top] at hc; omega
      · rfl
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_fInf] at hc; omega
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_top, hcard_fInf] at hc; omega
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_fInf] at hc; omega
      · rfl
    · fin_cases x
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_top, hcard_fa] at hc; omega
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_fa] at hc; omega
      · exact (hinf_ne_fa b h).elim
    · fin_cases y
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_top, hcard_fa] at hc; omega
      · exfalso; have hc := congrArg (fun H : Subgroup G => Nat.card H) h
        dsimp [idx] at hc; rw [hcard_fa] at hc; omega
      · exact (hinf_ne_fa a h.symm).elim
    · exact congrArg Sum.inr (hfa_inj a b h)
  calc 2 * Fintype.card G
      < m * (p * p) + m + m * p + p * (m * p) := by rw [hcard_G]; nlinarith [hp.two_le]
    _ = ∑ x : Fin 3 ⊕ ZMod p, Nat.card (idx x) := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_three]
        simp only [idx, hcard_top, hcard_fInf, hcard_fa, Finset.sum_const, Finset.card_univ,
          ZMod.card, smul_eq_mul]
        rfl
    _ = ∑ H ∈ Finset.univ.image idx, Nat.card H := by
        rw [Finset.sum_image (f := fun H : Subgroup G => Nat.card H) (fun x _ y _ h => hidx_inj h)]
    _ ≤ ∑ H : Subgroup G, Nat.card H :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem abelian_is_leinster_iff_cyclic_perfect (G : Type*) [CommGroup G] [Fintype G] :
    IsLeinster G ↔ IsCyclic G ∧ Nat.Perfect (Fintype.card G) := by
  classical
  have hsum_eq : ∑ H : {H : Subgroup G // H.Normal}, Nat.card H = ∑ H : Subgroup G, Nat.card H := by
    refine Fintype.sum_equiv
      { toFun := Subtype.val
        invFun := fun H => ⟨H, H.normal_of_isMulCommutative⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  have hleinster : IsLeinster G ↔ ∑ H : Subgroup G, Nat.card H = 2 * Fintype.card G := by
    unfold IsLeinster
    convert Iff.rfl using 1
    rw [hsum_eq]
  rw [hleinster]
  constructor
  · intro h
    have hcyc : IsCyclic G := by
      by_contra hnc
      obtain ⟨p, hp, φ, hφ⟩ := exists_surjective_zmod_prod_of_not_isCyclic G hnc
      have hlt := two_mul_card_lt_sum_card_subgroups_of_surjective_zmod_prod G hp φ hφ
      omega
    refine ⟨hcyc, ?_⟩
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul Fintype.card_pos,
      ← sum_card_subgroups_of_isCyclic G]
    exact h
  · rintro ⟨hcyc, hperf⟩
    rw [sum_card_subgroups_of_isCyclic G]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul Fintype.card_pos).mp hperf

/-! ### Part 2: Existence of a non-abelian Leinster group (`S_3 × C_5`) -/

private lemma s3_normal_classification (N : Subgroup (Equiv.Perm (Fin 3))) [hN : N.Normal] :
    N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c : Equiv.Perm (Fin 3) := s01 * s12
  have hall : ∀ σ : Equiv.Perm (Fin 3),
      σ = 1 ∨ σ = c ∨ σ = c⁻¹ ∨ σ = s01 ∨ σ = s02 ∨ σ = s12 := by decide
  have hc02 : s12 * s01 * s12⁻¹ = s02 := by decide
  have hc12 : s02 * s01 * s02⁻¹ = s12 := by decide
  have hc01a : s12 * s02 * s12⁻¹ = s01 := by decide
  have hc01b : s02 * s12 * s02⁻¹ = s01 := by decide
  have hs01_sign : Equiv.Perm.sign s01 = -1 := Equiv.Perm.sign_swap (by decide)
  have hs02_sign : Equiv.Perm.sign s02 = -1 := Equiv.Perm.sign_swap (by decide)
  have hs12_sign : Equiv.Perm.sign s12 = -1 := Equiv.Perm.sign_swap (by decide)
  have hc_sign : Equiv.Perm.sign c = 1 := by simp [c, map_mul, hs01_sign, hs12_sign]
  have halt_iff : ∀ σ : Equiv.Perm (Fin 3),
      σ ∈ alternatingGroup (Fin 3) ↔ σ = 1 ∨ σ = c ∨ σ = c⁻¹ := by
    intro σ
    rw [Equiv.Perm.mem_alternatingGroup]
    rcases hall σ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp [hc_sign]
    · simp [hc_sign]
    · simp only [hs01_sign]; decide
    · simp only [hs02_sign]; decide
    · simp only [hs12_sign]; decide
  by_cases hswap : s01 ∈ N ∨ s02 ∈ N ∨ s12 ∈ N
  · right; right
    have hs01 : s01 ∈ N := by
      rcases hswap with h | h | h
      · exact h
      · rw [← hc01a]; exact hN.conj_mem s02 h s12
      · rw [← hc01b]; exact hN.conj_mem s12 h s02
    have hs02 : s02 ∈ N := by rw [← hc02]; exact hN.conj_mem s01 hs01 s12
    have hs12 : s12 ∈ N := by rw [← hc12]; exact hN.conj_mem s01 hs01 s02
    have hc : c ∈ N := N.mul_mem hs01 hs12
    rw [eq_top_iff]
    intro σ _
    rcases hall σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact N.one_mem
    · exact hc
    · exact N.inv_mem hc
    · exact hs01
    · exact hs02
    · exact hs12
  · push Not at hswap
    obtain ⟨hs01, hs02, hs12⟩ := hswap
    by_cases hcyc : c ∈ N ∨ c⁻¹ ∈ N
    · right; left
      have hc : c ∈ N := by
        rcases hcyc with h | h
        · exact h
        · simpa using N.inv_mem h
      ext σ
      rw [halt_iff σ]
      constructor
      · intro hσ
        rcases hall σ with rfl | rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · exact (hs01 hσ).elim
        · exact (hs02 hσ).elim
        · exact (hs12 hσ).elim
      · rintro (rfl | rfl | rfl)
        · exact N.one_mem
        · exact hc
        · exact N.inv_mem hc
    · left
      push Not at hcyc
      obtain ⟨hc1, hc2⟩ := hcyc
      ext σ
      simp only [Subgroup.mem_bot]
      constructor
      · intro hσ
        rcases hall σ with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact (hc1 hσ).elim
        · exact (hc2 hσ).elim
        · exact (hs01 hσ).elim
        · exact (hs02 hσ).elim
        · exact (hs12 hσ).elim
      · rintro rfl
        exact N.one_mem

open scoped Classical in
private lemma sum_normal_s3 :
    ∑ N : {N : Subgroup (Equiv.Perm (Fin 3)) // N.Normal}, Nat.card N = 10 := by
  have hcard_s3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcard_a3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  let f : Fin 3 → {N : Subgroup (Equiv.Perm (Fin 3)) // N.Normal}
    | 0 => ⟨⊥, inferInstance⟩
    | 1 => ⟨alternatingGroup (Fin 3), inferInstance⟩
    | 2 => ⟨⊤, inferInstance⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
        dsimp [f] at hc; rw [Subgroup.card_bot, hcard_a3] at hc; omega
      · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
        dsimp [f] at hc; rw [Subgroup.card_bot, Subgroup.card_top, hcard_s3] at hc; omega
      · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
        dsimp [f] at hc; rw [Subgroup.card_bot, hcard_a3] at hc; omega
      · rfl
      · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
        dsimp [f] at hc; rw [hcard_a3, Subgroup.card_top, hcard_s3] at hc; omega
      · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
        dsimp [f] at hc; rw [Subgroup.card_bot, Subgroup.card_top, hcard_s3] at hc; omega
      · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
        dsimp [f] at hc; rw [hcard_a3, Subgroup.card_top, hcard_s3] at hc; omega
      · rfl
    · rintro ⟨N, hN⟩
      have := hN
      rcases s3_normal_classification N with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective f hbij)
    (fun i => Nat.card (f i).1) (fun N => Nat.card N.1) (fun _ => rfl)]
  rw [Fin.sum_univ_three]
  simp only [f, Subgroup.card_bot, Subgroup.card_top, hcard_a3, hcard_s3]

open scoped Classical in
private lemma sum_normal_zmod5 :
    ∑ N : {N : Subgroup (Multiplicative (ZMod 5)) // N.Normal}, Nat.card N = 6 := by
  have hcard5 : Nat.card (Multiplicative (ZMod 5)) = 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have : Fact (Nat.card (Multiplicative (ZMod 5))).Prime := ⟨by rw [hcard5]; decide⟩
  let f : Bool → {N : Subgroup (Multiplicative (ZMod 5)) // N.Normal}
    | false => ⟨⊥, inferInstance⟩
    | true => ⟨⊤, inferInstance⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      cases a <;> cases b
      · rfl
      · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
        dsimp [f] at hc; rw [Subgroup.card_bot, Subgroup.card_top, hcard5] at hc; omega
      · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
        dsimp [f] at hc; rw [Subgroup.card_bot, Subgroup.card_top, hcard5] at hc; omega
      · rfl
    · rintro ⟨N, _⟩
      rcases N.eq_bot_or_eq_top_of_prime_card with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective f hbij)
    (fun i => Nat.card (f i).1) (fun N => Nat.card N.1) (fun _ => rfl)]
  simp only [Fintype.sum_bool, f, Subgroup.card_bot, Subgroup.card_top, hcard5]

private lemma s3_prod_c5_subgroup_eq_prod
    (H : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) :
    (H.comap (MonoidHom.inl _ _)).prod (H.comap (MonoidHom.inr _ _)) = H := by
  have hcard6 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hcard5 : Fintype.card (Multiplicative (ZMod 5)) = 5 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  ext ⟨a, b⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_comap, MonoidHom.inl_apply, MonoidHom.inr_apply]
  constructor
  · rintro ⟨ha, hb⟩
    have hmul := H.mul_mem ha hb
    simpa using hmul
  · intro hab
    have ha6 : a ^ 6 = 1 := by rw [← hcard6]; exact pow_card_eq_one
    have hb5 : b ^ 5 = 1 := by simpa [hcard5] using (pow_card_eq_one (x := b))
    have h6 : (a, b) ^ 6 ∈ H := H.pow_mem hab 6
    have h5 : (a, b) ^ 5 ∈ H := H.pow_mem hab 5
    have hb_mem : (1, b) ∈ H := by
      have : (a, b) ^ 6 = (1, b) :=
        Prod.ext (by rw [Prod.pow_def]; exact ha6)
          (by rw [Prod.pow_def]; change b ^ 6 = b; rw [pow_succ, hb5, one_mul])
      rwa [← this]
    have ha_mem : (a, 1) ∈ H := by
      have ha_inv : (a ^ 5)⁻¹ = a := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ, ha6]
      have : ((a, b) ^ 5)⁻¹ = (a, 1) :=
        Prod.ext (by rw [Prod.fst_inv, Prod.pow_def]; exact ha_inv)
          (by rw [Prod.snd_inv, Prod.pow_def]; change (b ^ 5)⁻¹ = 1; rw [hb5, inv_one])
      rw [← this]
      exact H.inv_mem h5
    exact ⟨ha_mem, hb_mem⟩

theorem exists_nonabelian_leinster_group :
    ∃ G : Type, ∃ (_ : Group G) (_ : Fintype G),
      IsLeinster G ∧ ¬ ∀ (a b : G), a * b = b * a := by
  classical
  refine ⟨Equiv.Perm (Fin 3) × Multiplicative (ZMod 5), inferInstance, inferInstance, ?_, ?_⟩
  · unfold IsLeinster
    let e : {H : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) // H.Normal} ≃
        {H₁ : Subgroup (Equiv.Perm (Fin 3)) // H₁.Normal} ×
        {H₂ : Subgroup (Multiplicative (ZMod 5)) // H₂.Normal} :=
      { toFun := fun H =>
          (⟨H.1.comap (MonoidHom.inl _ _), H.2.comap _⟩,
           ⟨H.1.comap (MonoidHom.inr _ _), H.2.comap _⟩)
        invFun := fun p =>
          ⟨p.1.1.prod p.2.1, ⟨fun ⟨a, b⟩ hab ⟨x, y⟩ => by
            exact ⟨p.1.2.conj_mem a hab.1 x, p.2.2.conj_mem b hab.2 y⟩⟩⟩
        left_inv := fun ⟨H, _⟩ => Subtype.ext (s3_prod_c5_subgroup_eq_prod H)
        right_inv := fun ⟨⟨H₁, _⟩, ⟨H₂, _⟩⟩ => by
          apply Prod.ext <;> apply Subtype.ext <;> ext x <;> simp [Subgroup.mem_prod] }
    have hsum :
        ∑ H : {H : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) // H.Normal},
          Nat.card H =
        (∑ H₁ : {H₁ : Subgroup (Equiv.Perm (Fin 3)) // H₁.Normal}, Nat.card H₁) *
        (∑ H₂ : {H₂ : Subgroup (Multiplicative (ZMod 5)) // H₂.Normal}, Nat.card H₂) := by
      rw [Fintype.sum_equiv e (fun H => Nat.card H.1)
        (fun p => Nat.card p.1.1 * Nat.card p.2.1) ?_]
      · rw [Fintype.sum_prod_type]
        dsimp only
        rw [← Finset.sum_mul_sum]
      · intro ⟨H, hH⟩
        dsimp [e]
        conv_lhs => rw [← s3_prod_c5_subgroup_eq_prod H]
        rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
    have hcardG : Fintype.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) = 30 := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      decide
    convert (show ∑ H : {H : Subgroup (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) // H.Normal},
        Nat.card H = 2 * Fintype.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) by
      rw [hsum, sum_normal_s3, sum_normal_zmod5, hcardG])
  · intro hcomm
    have h := congrArg Prod.fst (hcomm (Equiv.swap 0 1, 1) (Equiv.swap 1 2, 1))
    dsimp at h
    have h0 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0) =
        ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 0) :=
      congrArg (fun f => f 0) h
    revert h0
    decide

/-! ### Part 3: Dihedral Leinster groups -/

private def rotHom (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun x := DihedralGroup.r (Multiplicative.toAdd x)
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma rotHom_injective (n : ℕ) : Function.Injective (rotHom n) := by
  intro x y h
  exact Multiplicative.toAdd.injective (DihedralGroup.r.inj h)

private lemma mem_rotRange_iff {n : ℕ} (x : DihedralGroup n) :
    x ∈ (rotHom n).range ↔ ∃ i : ZMod n, x = DihedralGroup.r i := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Multiplicative.toAdd a, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Multiplicative.ofAdd i, rfl⟩

private lemma normal_of_le_rotRange {n : ℕ} {K : Subgroup (DihedralGroup n)}
    (hK : K ≤ (rotHom n).range) : K.Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨i, rfl⟩ := (mem_rotRange_iff x).mp (hK hx)
  cases g with
  | r j =>
    have h : DihedralGroup.r j * DihedralGroup.r i * (DihedralGroup.r j)⁻¹ = DihedralGroup.r i := by
      simp [DihedralGroup.r_mul_r, DihedralGroup.inv_r]
    rw [h]
    exact hx
  | sr j =>
    have h : DihedralGroup.sr j * DihedralGroup.r i * (DihedralGroup.sr j)⁻¹ =
        (DihedralGroup.r i)⁻¹ := by
      simp [DihedralGroup.sr_mul_r, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr,
        DihedralGroup.inv_r]
    rw [h]
    exact K.inv_mem hx

private lemma not_isLeinster_dihedral_of_even (n : ℕ) [NeZero n] (heven : Even n) :
    ¬ IsLeinster (DihedralGroup n) := by
  classical
  have h2n : 2 ∣ n := even_iff_two_dvd.mp heven
  have hn2 : 2 ≤ n := Nat.le_of_dvd (NeZero.pos n) h2n
  let c : ZMod n →+* ZMod 2 := ZMod.castHom h2n (ZMod 2)
  have hsub2 : ∀ a b : ZMod 2, a - b = a + b := by decide
  have hadd11 : ∀ a b : ZMod 2, (a + 1) + (b + 1) = a + b := by decide
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  let φ₀ : DihedralGroup n →* Multiplicative (ZMod 2) :=
    { toFun
        | DihedralGroup.r i => Multiplicative.ofAdd (c i)
        | DihedralGroup.sr i => Multiplicative.ofAdd (c i)
      map_one' := by change Multiplicative.ofAdd (c 0) = 1; simp
      map_mul' := by
        rintro (i | i) (j | j)
        · simp [DihedralGroup.r_mul_r, map_add, ofAdd_add]
        · simp only [DihedralGroup.r_mul_sr, map_sub, ← ofAdd_add]
          congr 1; rw [hsub2, add_comm]
        · simp [DihedralGroup.sr_mul_r, map_add, ofAdd_add]
        · simp only [DihedralGroup.sr_mul_sr, map_sub, ← ofAdd_add]
          congr 1; rw [hsub2, add_comm] }
  let φ₁ : DihedralGroup n →* Multiplicative (ZMod 2) :=
    { toFun
        | DihedralGroup.r i => Multiplicative.ofAdd (c i)
        | DihedralGroup.sr i => Multiplicative.ofAdd (c i + 1)
      map_one' := by change Multiplicative.ofAdd (c 0) = 1; simp
      map_mul' := by
        rintro (i | i) (j | j)
        · simp [DihedralGroup.r_mul_r, map_add, ofAdd_add]
        · simp only [DihedralGroup.r_mul_sr, map_sub, ← ofAdd_add]
          congr 1; rw [hsub2, add_comm (c j) (c i), add_assoc]
        · simp only [DihedralGroup.sr_mul_r, map_add, ← ofAdd_add]
          congr 1; ring
        · simp only [DihedralGroup.sr_mul_sr, map_sub, ← ofAdd_add]
          congr 1; rw [hsub2, add_comm (c j) (c i), hadd11] }
  have hφ₀_surj : Function.Surjective φ₀ := by
    intro z
    rcases h01 (Multiplicative.toAdd z) with h | h
    · refine ⟨DihedralGroup.r 0, ?_⟩
      change Multiplicative.ofAdd (c 0) = z
      rw [map_zero, ← h]; simp
    · refine ⟨DihedralGroup.r 1, ?_⟩
      change Multiplicative.ofAdd (c 1) = z
      rw [map_one, ← h]; simp
  have hφ₁_surj : Function.Surjective φ₁ := by
    intro z
    rcases h01 (Multiplicative.toAdd z) with h | h
    · refine ⟨DihedralGroup.r 0, ?_⟩
      change Multiplicative.ofAdd (c 0) = z
      rw [map_zero, ← h]; simp
    · refine ⟨DihedralGroup.r 1, ?_⟩
      change Multiplicative.ofAdd (c 1) = z
      rw [map_one, ← h]; simp
  have hcard2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard_φ₀ : Nat.card φ₀.ker = n := by
    have h := Subgroup.card_ker_mul_card_of_surjective hφ₀_surj
    rw [DihedralGroup.nat_card, hcard2] at h
    omega
  have hcard_φ₁ : Nat.card φ₁.ker = n := by
    have h := Subgroup.card_ker_mul_card_of_surjective hφ₁_surj
    rw [DihedralGroup.nat_card, hcard2] at h
    omega
  have hφ₀_ne_φ₁ : φ₀.ker ≠ φ₁.ker := by
    intro heq
    have hmem₀ : DihedralGroup.sr (0 : ZMod n) ∈ φ₀.ker := by
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (c 0) = 1
      simp
    have hmem₁ : DihedralGroup.sr (0 : ZMod n) ∈ φ₁.ker := heq ▸ hmem₀
    rw [MonoidHom.mem_ker] at hmem₁
    change Multiplicative.ofAdd (c 0 + 1) = 1 at hmem₁
    rw [map_zero, zero_add] at hmem₁
    exact one_ne_zero (Multiplicative.ofAdd.injective hmem₁)
  let f : Fin 4 → {H : Subgroup (DihedralGroup n) // H.Normal}
    | 0 => ⟨⊥, inferInstance⟩
    | 1 => ⟨φ₀.ker, inferInstance⟩
    | 2 => ⟨φ₁.ker, inferInstance⟩
    | 3 => ⟨⊤, inferInstance⟩
  have hf_inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [Subgroup.card_bot, hcard_φ₀] at hc; omega
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [Subgroup.card_bot, hcard_φ₁] at hc; omega
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [Subgroup.card_bot, Subgroup.card_top, DihedralGroup.nat_card] at hc; omega
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [Subgroup.card_bot, hcard_φ₀] at hc; omega
    · rfl
    · exact (hφ₀_ne_φ₁ (congrArg Subtype.val h)).elim
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [hcard_φ₀, Subgroup.card_top, DihedralGroup.nat_card] at hc; omega
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [Subgroup.card_bot, hcard_φ₁] at hc; omega
    · exact (hφ₀_ne_φ₁ (congrArg Subtype.val h).symm).elim
    · rfl
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [hcard_φ₁, Subgroup.card_top, DihedralGroup.nat_card] at hc; omega
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [Subgroup.card_bot, Subgroup.card_top, DihedralGroup.nat_card] at hc; omega
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [hcard_φ₀, Subgroup.card_top, DihedralGroup.nat_card] at hc; omega
    · exfalso; have hc := congrArg (fun x => Nat.card x.1) h
      dsimp [f] at hc; rw [hcard_φ₁, Subgroup.card_top, DihedralGroup.nat_card] at hc; omega
    · rfl
  intro hL
  unfold IsLeinster at hL
  have hge : 1 + n + n + 2 * n ≤
      ∑ H : {H : Subgroup (DihedralGroup n) // H.Normal}, Nat.card H := by
    calc 1 + n + n + 2 * n
        = ∑ i : Fin 4, Nat.card (f i).1 := by
          rw [Fin.sum_univ_four]
          simp only [f, Subgroup.card_bot, Subgroup.card_top, DihedralGroup.nat_card,
            hcard_φ₀, hcard_φ₁]
      _ = ∑ H ∈ Finset.univ.image f, Nat.card H.1 := by
          rw [Finset.sum_image (f := fun H : {H : Subgroup (DihedralGroup n) // H.Normal} =>
            Nat.card H.1) (fun x _ y _ h => hf_inj h)]
      _ ≤ ∑ H : {H : Subgroup (DihedralGroup n) // H.Normal}, Nat.card H.1 :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hle : ∑ H : {H : Subgroup (DihedralGroup n) // H.Normal}, Nat.card H = 4 * n := by
    convert hL using 1
    rw [DihedralGroup.card]
    ring
  omega

private lemma dihedral_odd_normal_le_rot_or_top {n : ℕ} (hodd : Odd n)
    (H : Subgroup (DihedralGroup n)) [hH : H.Normal] :
    H ≤ (rotHom n).range ∨ H = ⊤ := by
  by_cases hle : H ≤ (rotHom n).range
  · exact Or.inl hle
  · right
    rw [IsConcreteLE.not_le_iff_exists] at hle
    obtain ⟨x, hxH, hxR⟩ := hle
    have hx_sr : ∃ a : ZMod n, x = DihedralGroup.sr a := by
      cases x with
      | r i => exact (hxR ((mem_rotRange_iff _).mpr ⟨i, rfl⟩)).elim
      | sr a => exact ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := hx_sr
    have hr2 : ∀ j : ZMod n, DihedralGroup.r (2 * j) ∈ H := by
      intro j
      have hconj : DihedralGroup.r (-j) * DihedralGroup.sr a * (DihedralGroup.r (-j))⁻¹ ∈ H :=
        hH.conj_mem (DihedralGroup.sr a) hxH (DihedralGroup.r (-j))
      have hconj_eq : DihedralGroup.r (-j) * DihedralGroup.sr a * (DihedralGroup.r (-j))⁻¹ =
          DihedralGroup.sr (a + 2 * j) := by
        simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, neg_neg,
          sub_neg_eq_add, two_mul, add_assoc]
      rw [hconj_eq] at hconj
      have hmul := H.mul_mem hxH hconj
      simpa only [DihedralGroup.sr_mul_sr, add_sub_cancel_left] using hmul
    obtain ⟨k, rfl⟩ := hodd
    have h2inv : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = 1 := by
      have hnat : (2 * (k + 1) : ℕ) = (2 * k + 1) + 1 := by omega
      calc (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1))
          = ((2 * (k + 1) : ℕ) : ZMod (2 * k + 1)) := by push_cast; rfl
        _ = (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by rw [hnat]
        _ = 1 := by simp
    have hr_all : ∀ m : ZMod (2 * k + 1), DihedralGroup.r m ∈ H := by
      intro m
      have h := hr2 (((k + 1 : ℕ) : ZMod (2 * k + 1)) * m)
      have heq : 2 * (((k + 1 : ℕ) : ZMod (2 * k + 1)) * m) = m := by
        rw [← mul_assoc, h2inv, one_mul]
      rwa [heq] at h
    rw [eq_top_iff]
    intro y _
    cases y with
    | r m => exact hr_all m
    | sr m =>
      have hmul := H.mul_mem hxH (hr_all (m - a))
      simpa only [DihedralGroup.sr_mul_r, add_sub_cancel] using hmul

theorem dihedral_is_leinster_iff_odd_perfect (n : ℕ) [NeZero n] :
    IsLeinster (DihedralGroup n) ↔ Nat.Perfect n ∧ Odd n := by
  classical
  rcases Nat.even_or_odd n with heven | hodd
  · constructor
    · intro hL
      exact (not_isLeinster_dihedral_of_even n heven hL).elim
    · rintro ⟨_, hodd⟩
      exact (Nat.not_even_iff_odd.mpr hodd heven).elim
  · rw [and_iff_left hodd]
    let R : Subgroup (DihedralGroup n) := (rotHom n).range
    let eR : R ≃* Multiplicative (ZMod n) :=
      (MonoidHom.ofInjective (rotHom_injective n)).symm
    have : IsCyclic R := eR.isCyclic.mpr inferInstance
    have hcardR : Fintype.card R = n := by
      rw [Fintype.card_congr eR.toEquiv, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    have htop_not_le_R : ¬ ((⊤ : Subgroup (DihedralGroup n)) ≤ R) := by
      intro hle
      have hmem : DihedralGroup.sr (0 : ZMod n) ∈ R := hle (Subgroup.mem_top _)
      obtain ⟨i, hi⟩ := (mem_rotRange_iff _).mp hmem
      cases hi
    let f : Option (Subgroup R) → {H : Subgroup (DihedralGroup n) // H.Normal}
      | none => ⟨⊤, inferInstance⟩
      | some K => ⟨K.map R.subtype, normal_of_le_rotRange (by
          intro x hx
          obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
          exact y.2)⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro (K₁ | K₁) (K₂ | K₂) h
        · rfl
        · exfalso
          have hsub : K₂.map R.subtype ≤ R := by
            intro x hx
            obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
            exact y.2
          have heq : (⊤ : Subgroup (DihedralGroup n)) = K₂.map R.subtype := congrArg Subtype.val h
          exact htop_not_le_R (heq ▸ hsub)
        · exfalso
          have hsub : K₁.map R.subtype ≤ R := by
            intro x hx
            obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
            exact y.2
          have heq : K₁.map R.subtype = (⊤ : Subgroup (DihedralGroup n)) := congrArg Subtype.val h
          exact htop_not_le_R (heq ▸ hsub)
        · exact congrArg some (Subgroup.map_injective R.subtype_injective (congrArg Subtype.val h))
      · rintro ⟨H, hH⟩
        have := hH
        rcases dihedral_odd_normal_le_rot_or_top hodd H with hle | rfl
        · refine ⟨some (H.subgroupOf R), Subtype.ext ?_⟩
          exact Subgroup.map_subgroupOf_eq_of_le hle
        · exact ⟨none, rfl⟩
    have hsum :
        ∑ H : {H : Subgroup (DihedralGroup n) // H.Normal}, Nat.card H =
        2 * n + ∑ d ∈ n.divisors, d := by
      rw [← Fintype.sum_equiv (Equiv.ofBijective f hbij)
        (fun o => Nat.card (f o).1) (fun H => Nat.card H.1) (fun _ => rfl)]
      rw [Fintype.sum_option]
      have hnone : Nat.card (f none).1 = 2 * n := by
        dsimp [f]; rw [Subgroup.card_top, DihedralGroup.nat_card]
      have hsome : ∑ K : Subgroup R, Nat.card (f (some K)).1 = ∑ d ∈ n.divisors, d := by
        have h1 : ∀ K : Subgroup R, Nat.card (f (some K)).1 = Nat.card K := by
          intro K
          exact (Nat.card_congr (K.equivMapOfInjective R.subtype R.subtype_injective).toEquiv).symm
        simp_rw [h1]
        rw [sum_card_subgroups_of_isCyclic R, hcardR]
      rw [hnone, hsome]
    unfold IsLeinster
    have hsum' :
        ∑ H : {H : Subgroup (DihedralGroup n) // H.Normal}, Nat.card H = 2 * Fintype.card (DihedralGroup n) ↔
        2 * n + ∑ d ∈ n.divisors, d = 4 * n := by
      rw [hsum, DihedralGroup.card]
      constructor <;> intro h <;> omega
    convert hsum'.trans ?_ using 1
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul (NeZero.pos n)]
    constructor <;> intro h <;> omega

end LeinsterGroup

