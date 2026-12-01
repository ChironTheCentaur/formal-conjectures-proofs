module

public import Mathlib

@[expose] public section

open Polynomial

namespace Gerstenhaber

section Helpers

/-- If `q : ι → R` are pairwise coprime elements of a commutative ring `R`, then the diagonal
element `fun i => 1` generates `∀ i, R ⧸ Ideal.span {q i}` as an `R`-module. -/
private lemma coprime_gen_pi_quotient {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (q : ι → R) (hcop : ∀ i j, i ≠ j → IsCoprime (q i) (q j))
    (x : ∀ i : ι, R ⧸ Ideal.span ({q i} : Set R)) :
    ∃ c : R, ∀ i : ι, c • Ideal.Quotient.mk (Ideal.span ({q i} : Set R)) (1 : R) = x i := by
  have ha : ∀ i : ι, ∃ a : R, Ideal.Quotient.mk (Ideal.span ({q i} : Set R)) a = x i :=
    fun i => Ideal.Quotient.mk_surjective (x i)
  choose a ha using ha
  have hprod : ∀ i : ι, IsCoprime (q i) (∏ j ∈ Finset.univ.erase i, q j) := fun i =>
    IsCoprime.prod_right fun j hj => hcop i j (Finset.ne_of_mem_erase hj).symm
  have huv : ∀ i : ι, ∃ u v : R, u * q i + v * (∏ j ∈ Finset.univ.erase i, q j) = 1 :=
    fun i => hprod i
  choose u v huv using huv
  let e : ι → R := fun i => v i * (∏ j ∈ Finset.univ.erase i, q j)
  refine ⟨∑ i : ι, a i * e i, fun i' => ?_⟩
  have hsmul : ∀ r : R,
      r • Ideal.Quotient.mk (Ideal.span ({q i'} : Set R)) (1 : R) =
        Ideal.Quotient.mk (Ideal.span ({q i'} : Set R)) r := by
    intro r
    change r • Submodule.Quotient.mk (1 : R) = Submodule.Quotient.mk r
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hsmul, map_sum]
  rw [Finset.sum_eq_single i']
  · rw [map_mul, ha i']
    have he1 : Ideal.Quotient.mk (Ideal.span ({q i'} : Set R)) (e i') = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span ({q i'} : Set R))), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨-u i', ?_⟩
      have h1 := huv i'
      dsimp only [e]
      linear_combination h1
    rw [he1, mul_one]
  · intro i _ hne
    rw [map_mul]
    have he0 : Ideal.Quotient.mk (Ideal.span ({q i'} : Set R)) (e i) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have hdvd : q i' ∣ ∏ j ∈ Finset.univ.erase i, q j :=
        Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
      exact dvd_mul_of_dvd_right hdvd (v i)
    rw [he0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i') h

/-- From the PID structure theorem on `Module.AEval' f`, extract invariant-factor polynomials
`D : Fin r → K[X]` and a spanning tuple `w : Fin r → Module.AEval' f` such that
`∑ t, (D t).natDegree = Module.finrank K V` and `D t • w s = 0` for all `t ≤ s`. -/
private lemma invariant_factor_data {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [Module.Finite K V] (f : Module.End K V) :
    ∃ (r : ℕ) (D : Fin r → K[X]) (w : Fin r → Module.AEval' f),
      (∀ t : Fin r, D t ≠ 0) ∧
      (∑ t : Fin r, (D t).natDegree = Module.finrank K V) ∧
      Submodule.span K[X] (Set.range w) = ⊤ ∧
      (∀ t s : Fin r, t ≤ s → D t • w s = 0) := by
  classical
  let M := Module.AEval' f
  have htor : Module.IsTorsion K[X] M := by
    intro x
    have hint : IsIntegral K f := Algebra.IsIntegral.isIntegral f
    refine ⟨⟨minpoly K f, mem_nonZeroDivisors_of_ne_zero (minpoly.ne_zero hint)⟩, ?_⟩
    apply (Module.AEval'.of f).symm.injective
    rw [map_zero, Submonoid.mk_smul]
    change Polynomial.aeval f (minpoly K f) • (Module.AEval'.of f).symm x = 0
    rw [minpoly.aeval, zero_smul]
  let ann : Ideal K[X] := (⊤ : Submodule K[X] M).annihilator
  let P : Finset (Ideal K[X]) := (UniqueFactorizationMonoid.factors ann).toFinset
  let p : P → K[X] := fun I => Submodule.IsPrincipal.generator (I : Ideal K[X])
  let mult : P → ℕ := fun I => (UniqueFactorizationMonoid.factors ann).count (I : Ideal K[X])
  have hp_irr : ∀ I : P, Irreducible (p I) := by
    intro I
    have hP := UniqueFactorizationMonoid.prime_of_factor (I : Ideal K[X])
      (Multiset.mem_toFinset.mp I.2)
    have := Ideal.isPrime_of_prime hP
    exact (Submodule.IsPrincipal.prime_generator_of_isPrime (I : Ideal K[X])
      hP.ne_zero).irreducible
  have hp_ne : ∀ I : P, p I ≠ 0 := fun I => (hp_irr I).ne_zero
  have hp_cop : ∀ I J : P, I ≠ J → IsCoprime (p I) (p J) := by
    intro I J hIJ
    have hmaxI : (Ideal.span ({p I} : Set K[X])).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (hp_irr I)
    have hmaxJ : (Ideal.span ({p J} : Set K[X])).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (hp_irr J)
    have hspanI : Ideal.span ({p I} : Set K[X]) = (I : Ideal K[X]) :=
      Ideal.span_singleton_generator (I : Ideal K[X])
    have hspanJ : Ideal.span ({p J} : Set K[X]) = (J : Ideal K[X]) :=
      Ideal.span_singleton_generator (J : Ideal K[X])
    have hnotle : ¬ Ideal.span ({p J} : Set K[X]) ≤ Ideal.span ({p I} : Set K[X]) := by
      intro hle
      have heq : Ideal.span ({p J} : Set K[X]) = Ideal.span ({p I} : Set K[X]) :=
        hmaxJ.eq_of_le hmaxI.ne_top hle
      rw [hspanI, hspanJ] at heq
      exact hIJ (Subtype.ext heq.symm)
    have hsup : Ideal.span ({p I} : Set K[X]) ⊔ Ideal.span ({p J} : Set K[X]) = ⊤ := by
      by_contra hne
      have heq := hmaxI.eq_of_le hne le_sup_left
      exact hnotle (heq ▸ le_sup_right)
    have h1 : (1 : K[X]) ∈ Ideal.span ({p I} : Set K[X]) ⊔ Ideal.span ({p J} : Set K[X]) := by
      rw [hsup]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [Ideal.mem_span_singleton] at ha hb
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u, v, by rw [mul_comm u, mul_comm v]; exact hab⟩
  have hint_ds := Submodule.isInternal_prime_power_torsion_of_pid (R := K[X]) (M := M) htor
  have hdecomp : ∀ I : P, ∃ (d : ℕ) (k : Fin d → ℕ),
      Nonempty (Submodule.torsionBy K[X] M (p I ^ mult I) ≃ₗ[K[X]]
        DirectSum (Fin d) (fun j => K[X] ⧸ (K[X] ∙ p I ^ k j))) := fun I =>
    Module.torsion_by_prime_power_decomposition (hp_irr I)
      (fun x => ⟨⟨p I ^ mult I, ⟨mult I, rfl⟩⟩, Submodule.smul_torsionBy _ _⟩)
  choose d k0 he0 using hdecomp
  -- Sort each `k0 I` in descending (antitone) order using `Tuple.sort` composed with `Fin.rev`.
  let τ : ∀ I : P, Equiv.Perm (Fin (d I)) := fun I => Fin.revPerm.trans (Tuple.sort (k0 I))
  let k : ∀ I : P, Fin (d I) → ℕ := fun I j => k0 I (τ I j)
  have hk_anti : ∀ I : P, Antitone (k I) := by
    intro I a b hab
    exact Tuple.monotone_sort (k0 I) (Fin.rev_le_rev.mpr hab)
  -- Build the `K[X]`-linear equivalence `M ≃ₗ[K[X]] ∀ I : P, ∀ j : Fin (d I), K[X] ⧸ span {p I ^ k I j}`.
  let e_each : ∀ I : P,
      Submodule.torsionBy K[X] M (p I ^ mult I) ≃ₗ[K[X]]
        (∀ j : Fin (d I), K[X] ⧸ Ideal.span ({p I ^ k I j} : Set K[X])) := fun I =>
    (he0 I).some.trans
      ((DirectSum.lequivCongrLeft K[X] (τ I).symm).trans
        ((DirectSum.linearEquivFunOnFintype K[X] (Fin (d I)) _).trans
          (LinearEquiv.piCongrRight fun j =>
            Submodule.quotEquivOfEq _ _ (by
              simp only [Equiv.symm_symm, Ideal.submodule_span_eq, k]))))
  let e : M ≃ₗ[K[X]] (∀ I : P, ∀ j : Fin (d I), K[X] ⧸ Ideal.span ({p I ^ k I j} : Set K[X])) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hint_ds).symm.trans
      ((DirectSum.linearEquivFunOnFintype K[X] P _).trans
        (LinearEquiv.piCongrRight e_each))
  -- Define `r` and invariant factors `D : Fin r → K[X]`.
  let r : ℕ := Finset.univ.sup d
  have hd_le : ∀ I : P, d I ≤ r := fun I => Finset.le_sup (f := d) (Finset.mem_univ I)
  let exp : P → Fin r → ℕ := fun I t => if h : t.val < d I then k I ⟨t.val, h⟩ else 0
  let D : Fin r → K[X] := fun t => ∏ I : P, p I ^ exp I t
  let v : Fin r → (∀ I : P, ∀ j : Fin (d I), K[X] ⧸ Ideal.span ({p I ^ k I j} : Set K[X])) :=
    fun t I j => if j.val = t.val then Ideal.Quotient.mk _ (1 : K[X]) else 0
  let w : Fin r → M := fun t => e.symm (v t)
  refine ⟨r, D, w, ?_, ?_, ?_, ?_⟩
  · -- `∀ t, D t ≠ 0`
    intro t
    exact Finset.prod_ne_zero_iff.mpr fun I _ => pow_ne_zero (exp I t) (hp_ne I)
  · -- `∑ t, (D t).natDegree = Module.finrank K V`
    have hD_deg : ∀ t : Fin r, (D t).natDegree = ∑ I : P, (p I ^ exp I t).natDegree := by
      intro t
      exact Polynomial.natDegree_prod _ _ fun I _ => pow_ne_zero (exp I t) (hp_ne I)
    simp_rw [hD_deg]
    rw [Finset.sum_comm]
    have hsum_I : ∀ I : P,
        ∑ t : Fin r, (p I ^ exp I t).natDegree =
          ∑ j : Fin (d I), (p I ^ k I j).natDegree := by
      intro I
      let emb : Fin (d I) → Fin r := Fin.castLE (hd_le I)
      have hemb_inj : Function.Injective emb := Fin.castLE_injective (hd_le I)
      let S : Finset (Fin r) := Finset.univ.image emb
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : (emb j).val < d I := j.isLt
        simp only [exp, hlt, ↓reduceDIte]
        rfl
      · intro t _ ht
        have hnotlt : ¬ t.val < d I := fun h =>
          ht (Finset.mem_image.mpr ⟨⟨t.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [exp, hnotlt]
    simp_rw [hsum_I]
    have hfin_each : ∀ (I : P) (j : Fin (d I)),
        Module.Finite K (K[X] ⧸ Ideal.span ({p I ^ k I j} : Set K[X])) := by
      intro I j
      exact (AdjoinRoot.powerBasis (pow_ne_zero (k I j) (hp_ne I))).finite
    have hfin_I : ∀ I : P,
        Module.Finite K (∀ j : Fin (d I), K[X] ⧸ Ideal.span ({p I ^ k I j} : Set K[X])) :=
      fun I => inferInstance
    have hrank_M : Module.finrank K M = Module.finrank K V :=
      (Module.AEval'.of f).symm.finrank_eq
    rw [← hrank_M, (e.restrictScalars K).finrank_eq, Module.finrank_pi_fintype]
    congr 1
    ext I
    rw [Module.finrank_pi_fintype]
    congr 1
    ext j
    exact (finrank_quotient_span_eq_natDegree (f := p I ^ k I j)).symm
  · -- `Submodule.span K[X] (Set.range w) = ⊤`
    rw [eq_top_iff]
    intro x _
    -- Decompose `e x = ∑ t : Fin r, slice t`, each generated by `v t` via `coprime_gen_pi_quotient`.
    have hslice : ∀ t : Fin r, ∃ c : K[X],
        ∀ (I : P) (j : Fin (d I)),
          (c • v t) I j = if j.val = t.val then e x I j else 0 := by
      intro t
      let q : P → K[X] := fun I => p I ^ exp I t
      have hq_cop : ∀ I J : P, I ≠ J → IsCoprime (q I) (q J) := fun I J hne =>
        (hp_cop I J hne).pow
      let target : ∀ I : P, K[X] ⧸ Ideal.span ({q I} : Set K[X]) := fun I =>
        if h : t.val < d I then
          (Submodule.quotEquivOfEq _ _ (by simp [q, exp, h])) (e x I ⟨t.val, h⟩)
        else 0
      obtain ⟨c, hc⟩ := coprime_gen_pi_quotient q hq_cop target
      refine ⟨c, fun I j => ?_⟩
      by_cases hj : j.val = t.val
      · have hlt : t.val < d I := hj ▸ j.isLt
        have hj_eq : j = ⟨t.val, hlt⟩ := Fin.ext hj
        subst hj_eq
        simp only [Pi.smul_apply, v, ↓reduceIte]
        have hci := hc I
        simp only [target, hlt, ↓reduceDIte] at hci
        let eqI := Submodule.quotEquivOfEq
          (Ideal.span ({p I ^ k I ⟨t.val, hlt⟩} : Set K[X]))
          (Ideal.span ({q I} : Set K[X]))
          (by simp [q, exp, hlt])
        have h1 := congrArg eqI.symm hci
        rw [LinearEquiv.symm_apply_apply, map_smul] at h1
        exact h1
      · simp [Pi.smul_apply, v, hj]
    choose c hc using hslice
    have hx_eq : x = ∑ t : Fin r, c t • w t := by
      apply e.injective
      ext I j
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, LinearEquiv.apply_symm_apply, w]
      simp_rw [hc]
      rw [Finset.sum_eq_single (⟨j.val, lt_of_lt_of_le j.isLt (hd_le I)⟩ : Fin r)]
      · simp
      · intro t _ ht
        have hne : j.val ≠ t.val := fun h => ht (Fin.ext h.symm)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hx_eq]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · -- `∀ t s : Fin r, t ≤ s → D t • w s = 0`
    intro t s hts
    apply e.injective
    rw [map_smul, map_zero, LinearEquiv.apply_symm_apply]
    ext I j
    simp only [Pi.smul_apply, Pi.zero_apply, v]
    split_ifs with hj
    · have hlt_s : s.val < d I := hj ▸ j.isLt
      have hlt_t : t.val < d I := lt_of_le_of_lt hts hlt_s
      have hk_le : k I j ≤ exp I t := by
        simp only [exp, hlt_t, ↓reduceDIte]
        exact hk_anti I (Fin.mk_le_mk.mpr (hj ▸ hts))
      have hdvd : p I ^ k I j ∣ D t :=
        dvd_trans (pow_dvd_pow (p I) hk_le) (Finset.dvd_prod_of_mem _ (Finset.mem_univ I))
      change D t • Submodule.Quotient.mk (1 : K[X]) = 0
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton]
      exact hdvd
    · exact smul_zero (D t)

/-- Cayley–Hamilton over `K[X]`: if `d • M` is spanned over `K[X]` by `k` elements `u : Fin k → M`
each lying in `d • M`, then `aeval f d * g ^ k` is a `K[X]`-linear combination of `g ^ j` (`j < k`)
in `Module.End K V`. -/
private lemma cayley_hamilton_poly_relation {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] (f g : Module.End K V) (hfg : Commute f g) (d : K[X]) (k : ℕ)
    (u : Fin k → Module.AEval' f)
    (hspan : ∀ x : Module.AEval' f, d • x ∈ Submodule.span K[X] (Set.range u))
    (hmem : ∀ i : Fin k, ∃ x : Module.AEval' f, d • x = u i) :
    ∃ c : Fin k → K[X],
      Polynomial.aeval f d * g ^ k = ∑ j : Fin k, Polynomial.aeval f (c j) * g ^ j.val := by
  classical
  let M := Module.AEval' f
  let gM : M →ₗ[K[X]] M :=
    LinearMap.ofAEval f ((Module.AEval'.of f).toLinearMap.comp g) fun m => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [Module.AEval'.X_smul_of]
      have hcomm : g (f m) = f (g m) := (LinearMap.congr_fun hfg m).symm
      change (Module.AEval'.of f) (g (f m)) = (Module.AEval'.of f) (f (g m))
      rw [hcomm]
  have hgM_of : ∀ m : V, gM (Module.AEval'.of f m) = Module.AEval'.of f (g m) := by
    intro m
    simp [gM, LinearMap.ofAEval]
  have hgM_pow_of : ∀ (m : ℕ) (v : V),
      (gM ^ m) (Module.AEval'.of f v) = Module.AEval'.of f ((g ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hgM_of, ih]
  have hgu : ∀ i : Fin k, gM (u i) ∈ Submodule.span K[X] (Set.range u) := by
    intro i
    obtain ⟨x, hx⟩ := hmem i
    rw [← hx, map_smul]
    exact hspan (gM x)
  have hC_ex : ∀ i : Fin k, ∃ row : Fin k → K[X], ∑ j : Fin k, row j • u j = gM (u i) :=
    fun i => (Submodule.mem_span_range_iff_exists_fun K[X]).mp (hgu i)
  choose C hC using hC_ex
  let CM : Matrix (Fin k) (Fin k) K[X] := Matrix.of C
  have hC_pow : ∀ (m : ℕ) (i : Fin k), (gM ^ m) (u i) = ∑ j : Fin k, ((CM ^ m) i j) • u j := by
    intro m
    induction m with
    | zero =>
      intro i
      simp [Matrix.one_apply]
    | succ m ih =>
      intro i
      rw [pow_succ, Module.End.mul_apply, ← hC i, map_sum]
      simp_rw [map_smul, ih, Finset.smul_sum]
      rw [Finset.sum_comm]
      congr 1
      ext j
      rw [pow_succ', Matrix.mul_apply, Finset.sum_smul]
      congr 1
      ext l
      rw [smul_smul]
      rfl
  let χ : Polynomial K[X] := CM.charpoly
  have hχ_monic : χ.Monic := Matrix.charpoly_monic CM
  have hχ_deg : χ.natDegree = k := by simp [χ]
  have hχ_eval : Polynomial.aeval CM χ = 0 := Matrix.aeval_self_charpoly CM
  have hχ_sum : χ = ∑ m ∈ Finset.range (k + 1), Polynomial.C (χ.coeff m) * Polynomial.X ^ m := by
    rw [← hχ_deg]
    exact χ.as_sum_range_C_mul_X_pow
  have hχ_entry : ∀ i j : Fin k,
      ∑ m ∈ Finset.range (k + 1), χ.coeff m * (CM ^ m) i j = 0 := by
    intro i j
    have h0 : (Polynomial.aeval CM χ) i j = 0 := by rw [hχ_eval]; rfl
    rw [hχ_sum, map_sum] at h0
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h0
    exact h0
  let L : M →ₗ[K[X]] M := gM ^ k + ∑ j : Fin k, (χ.coeff j.val) • (gM ^ j.val)
  have hL_u : ∀ i : Fin k, L (u i) = 0 := by
    intro i
    have hsum0 : ∑ m ∈ Finset.range (k + 1), (χ.coeff m) • (gM ^ m) (u i) = 0 := by
      simp_rw [hC_pow, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp_rw [smul_smul, ← Finset.sum_smul, hχ_entry i j, zero_smul]
    rw [Finset.sum_range_succ] at hsum0
    have hlead : χ.coeff k = 1 := by
      rw [← hχ_deg]
      exact hχ_monic.leadingCoeff
    rw [hlead, one_smul, add_comm] at hsum0
    simp only [L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Fin.sum_univ_eq_sum_range (fun m => χ.coeff m • (gM ^ m) (u i)) k]
    exact hsum0
  have hL_ker : Submodule.span K[X] (Set.range u) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hL_u i
  refine ⟨fun j => -(d * χ.coeff j.val), ?_⟩
  ext v
  have hLv : L (d • Module.AEval'.of f v) = 0 := hL_ker (hspan (Module.AEval'.of f v))
  have hsymm := congrArg (Module.AEval'.of f).symm hLv
  simp only [map_zero, L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_add, map_sum] at hsymm
  have hterm : ∀ (p : K[X]) (m : ℕ),
      (Module.AEval'.of f).symm (p • (gM ^ m) (d • Module.AEval'.of f v)) =
        (Polynomial.aeval f (d * p) * g ^ m) v := by
    intro p m
    rw [map_smul (gM ^ m) d, hgM_pow_of, smul_smul, mul_comm p d, Module.AEval.of_symm_smul,
      LinearEquiv.symm_apply_apply, map_mul]
    rfl
  have hlead_term :
      (Module.AEval'.of f).symm ((gM ^ k) (d • Module.AEval'.of f v)) =
        (Polynomial.aeval f d * g ^ k) v := by
    rw [map_smul (gM ^ k) d, hgM_pow_of, Module.AEval.of_symm_smul, LinearEquiv.symm_apply_apply]
    rfl
  rw [hlead_term] at hsymm
  simp_rw [hterm] at hsymm
  simp only [LinearMap.sum_apply, map_neg, neg_mul, LinearMap.neg_apply, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left hsymm

/-- Gerstenhaber's theorem for commuting endomorphisms of a finite-dimensional vector space `V`. -/
private theorem finrank_adjoin_pair_end_le {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [Module.Finite K V] (f g : Module.End K V) (hfg : Commute f g) :
    Module.finrank K (Algebra.adjoin K ({f, g} : Set (Module.End K V))) ≤ Module.finrank K V := by
  classical
  obtain ⟨r, D, w, hD_ne, hdeg, hspan, hkill⟩ := invariant_factor_data f
  -- Define `Φ j p = aeval f p * g ^ j` and the filtration `F k = ⨆ j < k, range (Φ j)`.
  let Φ : ℕ → K[X] →ₗ[K] Module.End K V := fun j =>
    (LinearMap.mulRight K (g ^ j)).comp (Polynomial.aeval f).toLinearMap
  have hΦ_apply : ∀ (j : ℕ) (p : K[X]), Φ j p = Polynomial.aeval f p * g ^ j := fun _ _ => rfl
  let F : ℕ → Submodule K (Module.End K V) := fun k => ⨆ j : Fin k, LinearMap.range (Φ j.val)
  have hF_zero : F 0 = ⊥ := by simp [F]
  have hF_succ : ∀ k : ℕ, F (k + 1) = F k ⊔ LinearMap.range (Φ k) := by
    intro k
    apply le_antisymm
    · refine iSup_le fun j => ?_
      refine Fin.lastCases ?_ ?_ j
      · exact le_sup_right
      · intro i
        exact le_trans (le_iSup (fun i : Fin k => LinearMap.range (Φ i.val)) i) le_sup_left
    · refine sup_le ?_ ?_
      · refine iSup_le fun i => ?_
        exact le_iSup (fun j : Fin (k + 1) => LinearMap.range (Φ j.val)) i.castSucc
      · exact le_iSup (fun j : Fin (k + 1) => LinearMap.range (Φ j.val)) (Fin.last k)
  have hF_mem : ∀ (k j : ℕ) (h : j < k) (p : K[X]), Polynomial.aeval f p * g ^ j ∈ F k := by
    intro k j h p
    exact Submodule.mem_iSup_of_mem ⟨j, h⟩ ⟨p, rfl⟩
  -- Every `F k` is closed under left multiplication by `aeval f s`.
  have hF_mul_aeval : ∀ (k : ℕ) (s : K[X]) {x : Module.End K V},
      x ∈ F k → Polynomial.aeval f s * x ∈ F k := by
    intro k s x hx
    have hle : F k ≤ (F k).comap (LinearMap.mulLeft K (Polynomial.aeval f s)) := by
      refine iSup_le fun j => ?_
      rintro _ ⟨p, rfl⟩
      show Polynomial.aeval f s * (Polynomial.aeval f p * g ^ j.val) ∈ F k
      rw [← mul_assoc, ← map_mul]
      exact hF_mem k j.val j.isLt (s * p)
    exact hle hx
  -- `g` commutes with `aeval f p`.
  have hcomm_aeval : ∀ p : K[X], g * Polynomial.aeval f p = Polynomial.aeval f p * g := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
    | monomial m a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, mul_smul_comm]
      congr 1
      exact (hfg.symm.pow_right m).eq
  -- Step 1: Express `g ^ r` in `F r` via Cayley–Hamilton on `⊤ = span (range w)`.
  obtain ⟨cr, hcr⟩ := cayley_hamilton_poly_relation f g hfg 1 r w
    (fun x => by rw [hspan]; trivial)
    (fun i => ⟨w i, one_smul _ _⟩)
  rw [map_one, one_mul] at hcr
  have hFr_one : (1 : Module.End K V) ∈ F r := by
    cases r with
    | zero =>
      have h10 : (1 : Module.End K V) = 0 := by simpa using hcr
      rw [h10]
      exact zero_mem _
    | succ r' =>
      simpa using hF_mem (r' + 1) 0 (Nat.zero_lt_succ r') 1
  have hFr_mul_g : ∀ {x : Module.End K V}, x ∈ F r → g * x ∈ F r := by
    intro x hx
    have hle : F r ≤ (F r).comap (LinearMap.mulLeft K g) := by
      refine iSup_le fun j => ?_
      rintro _ ⟨p, rfl⟩
      show g * (Polynomial.aeval f p * g ^ j.val) ∈ F r
      rw [← mul_assoc, hcomm_aeval p, mul_assoc, ← pow_succ']
      by_cases hj : j.val + 1 < r
      · exact hF_mem r (j.val + 1) hj p
      · have hjeq : j.val + 1 = r := by omega
        rw [hjeq, hcr, Finset.mul_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [← mul_assoc, ← map_mul]
        exact hF_mem r i.val i.isLt (p * cr i)
    exact hle hx
  have hFr_mul_gpow : ∀ (m : ℕ) {x : Module.End K V}, x ∈ F r → g ^ m * x ∈ F r := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      rw [pow_succ', mul_assoc]
      exact hFr_mul_g (ih hx)
  -- `F r` is closed under multiplication, hence forms a subalgebra containing `f` and `g`.
  let FrAlg : Subalgebra K (Module.End K V) :=
    { carrier := F r
      one_mem' := hFr_one
      zero_mem' := (F r).zero_mem
      add_mem' := fun ha hb => (F r).add_mem ha hb
      mul_mem' := by
        intro y x hy hx
        have hle : F r ≤ (F r).comap (LinearMap.mulRight K x) := by
          refine iSup_le fun j => ?_
          rintro _ ⟨p, rfl⟩
          show (Polynomial.aeval f p * g ^ j.val) * x ∈ F r
          rw [mul_assoc]
          exact hF_mul_aeval r p (hFr_mul_gpow j.val hx)
        exact hle hy
      algebraMap_mem' := fun a => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (F r).smul_mem a hFr_one }
  have hadj_le : Algebra.adjoin K ({f, g} : Set (Module.End K V)) ≤ FrAlg := by
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | hz)
    · rw [hz]
      have hf1 : Polynomial.aeval f Polynomial.X * (1 : Module.End K V) ∈ F r :=
        hF_mul_aeval r Polynomial.X hFr_one
      exact show f ∈ F r by simpa using hf1
    · rw [hz]
      have hg1 : g * (1 : Module.End K V) ∈ F r := hFr_mul_g hFr_one
      exact show g ∈ F r by simpa using hg1
  -- Step 2: For each `t : Fin r`, `finrank (F (t + 1)) ≤ finrank (F t) + (D t).natDegree`.
  have hstep : ∀ t : Fin r,
      Module.finrank K (F (t.val + 1)) ≤ Module.finrank K (F t.val) + (D t).natDegree := by
    intro t
    let k := t.val
    let u : Fin k → Module.AEval' f := fun j => D t • w ⟨j.val, lt_trans j.isLt t.isLt⟩
    have hu_span : ∀ x : Module.AEval' f, D t • x ∈ Submodule.span K[X] (Set.range u) := by
      intro x
      have hx : x ∈ Submodule.span K[X] (Set.range w) := by rw [hspan]; trivial
      obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp hx
      rw [← hcoeff, Finset.smul_sum]
      refine Submodule.sum_mem _ fun s _ => ?_
      rw [smul_comm]
      by_cases hst : s.val < k
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s.val, hst⟩, ?_⟩)
        rfl
      · have hle : t ≤ s := Fin.le_iff_val_le_val.mpr (not_lt.mp hst)
        rw [hkill t s hle, smul_zero]
        exact zero_mem _
    obtain ⟨ct, hct⟩ := cayley_hamilton_poly_relation f g hfg (D t) k u hu_span
      (fun j => ⟨w ⟨j.val, lt_trans j.isLt t.isLt⟩, rfl⟩)
    have hDt_mem : Φ k (D t) ∈ F k := by
      rw [hΦ_apply, hct]
      exact Submodule.sum_mem _ fun j _ => hF_mem k j.val j.isLt (ct j)
    have hFk_le : F k ≤ F (k + 1) := by rw [hF_succ k]; exact le_sup_left
    let N : Submodule K (F (k + 1)) := (F k).comap (F (k + 1)).subtype
    have hN_finrank : Module.finrank K N = Module.finrank K (F k) :=
      (Submodule.comapSubtypeEquivOfLe hFk_le).finrank_eq
    have hsplit : Module.finrank K (F (k + 1) ⧸ N) + Module.finrank K (F k) =
        Module.finrank K (F (k + 1)) := by
      rw [← hN_finrank]
      exact Submodule.finrank_quotient_add_finrank N
    let Φ' : K[X] →ₗ[K] F (k + 1) :=
      LinearMap.codRestrict (F (k + 1)) (Φ k) fun p => by
        rw [hF_succ k]
        exact Submodule.mem_sup_right ⟨p, rfl⟩
    let ψ : K[X] →ₗ[K] (F (k + 1) ⧸ N) := N.mkQ.comp Φ'
    have hψ_surj : Function.Surjective ψ := by
      intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective N q
      have hx' : x ∈ F k ⊔ LinearMap.range (Φ k) := by rwa [← hF_succ k]
      obtain ⟨x1, hx1, x2, ⟨p, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx'
      refine ⟨p, ?_⟩
      change Submodule.Quotient.mk (p := N) (Φ' p) = Submodule.Quotient.mk (p := N) ⟨x1 + Φ k p, hx⟩
      symm
      rw [Submodule.Quotient.eq]
      show (x1 + Φ k p) - Φ k p ∈ F k
      simpa using hx1
    have hker : (Ideal.span ({D t} : Set K[X])).restrictScalars K ≤ LinearMap.ker ψ := by
      intro q hq
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hq
      obtain ⟨s, rfl⟩ := hq
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p := N) (Φ' (D t * s)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      show Polynomial.aeval f (D t * s) * g ^ k ∈ F k
      rw [mul_comm, map_mul, mul_assoc]
      exact hF_mul_aeval k s hDt_mem
    let ψbar : (K[X] ⧸ Ideal.span ({D t} : Set K[X])) →ₗ[K] (F (k + 1) ⧸ N) :=
      ((Ideal.span ({D t} : Set K[X])).restrictScalars K |>.liftQ ψ hker).comp
        (Submodule.Quotient.restrictScalarsEquiv K (Ideal.span ({D t} : Set K[X]))).symm.toLinearMap
    have hψbar_surj : Function.Surjective ψbar := by
      intro y
      obtain ⟨p, rfl⟩ := hψ_surj y
      refine ⟨Submodule.Quotient.mk p, ?_⟩
      change ((Ideal.span ({D t} : Set K[X])).restrictScalars K).liftQ ψ hker
        ((Submodule.Quotient.restrictScalarsEquiv K (Ideal.span ({D t} : Set K[X]))).symm
          (Submodule.Quotient.mk p)) = ψ p
      rw [Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
    have : Module.Finite K (K[X] ⧸ Ideal.span ({D t} : Set K[X])) :=
      (AdjoinRoot.powerBasis (hD_ne t)).finite
    have hq_le : Module.finrank K (F (k + 1) ⧸ N) ≤
        Module.finrank K (K[X] ⧸ Ideal.span ({D t} : Set K[X])) := by
      have hrange : LinearMap.range ψbar = ⊤ := LinearMap.range_eq_top.mpr hψbar_surj
      have hrn := LinearMap.finrank_range_add_finrank_ker ψbar
      rw [hrange, finrank_top] at hrn
      omega
    rw [finrank_quotient_span_eq_natDegree] at hq_le
    dsimp only [k] at hsplit hq_le
    omega
  -- Step 3: Telescope the filtration bound up to `r`.
  let D' : ℕ → K[X] := fun k => if h : k < r then D ⟨k, h⟩ else 1
  have htele : ∀ m : ℕ, m ≤ r →
      Module.finrank K (F m) ≤ ∑ k ∈ Finset.range m, (D' k).natDegree := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [hF_zero]
    | succ m ih =>
      intro hm
      have hlt : m < r := Nat.lt_of_succ_le hm
      have hs : Module.finrank K (F (m + 1)) ≤ Module.finrank K (F m) + (D ⟨m, hlt⟩).natDegree :=
        hstep ⟨m, hlt⟩
      have hprev := ih (Nat.le_of_lt hlt)
      rw [Finset.sum_range_succ]
      have hDm : D' m = D ⟨m, hlt⟩ := by simp only [D', hlt, ↓reduceDIte]
      rw [hDm]
      omega
  have hFr_le : Module.finrank K (F r) ≤ Module.finrank K V := by
    calc Module.finrank K (F r)
        ≤ ∑ k ∈ Finset.range r, (D' k).natDegree := htele r le_rfl
      _ = ∑ t : Fin r, (D t).natDegree := by
          rw [← Fin.sum_univ_eq_sum_range]
          congr 1
          ext t
          simp [D', t.isLt]
      _ = Module.finrank K V := hdeg
  have hadj_sub : (Algebra.adjoin K ({f, g} : Set (Module.End K V))).toSubmodule ≤ F r := hadj_le
  exact le_trans (Submodule.finrank_mono hadj_sub) hFr_le

end Helpers

variable {K : Type*} [Field K] {n : ℕ}

theorem finrank_adjoin_pair_le (A B : Matrix (Fin n) (Fin n) K) (hAB : Commute A B) :
    Module.finrank K (Algebra.adjoin K {A, B}) ≤ n := by
  let e := Matrix.toLinAlgEquiv' (R := K) (n := Fin n)
  let f : Module.End K (Fin n → K) := e A
  let g : Module.End K (Fin n → K) := e B
  have hfg : Commute f g := hAB.map e
  have hmap : (Algebra.adjoin K ({A, B} : Set (Matrix (Fin n) (Fin n) K))).map e.toAlgHom =
      Algebra.adjoin K ({f, g} : Set (Module.End K (Fin n → K))) := by
    rw [AlgHom.map_adjoin, Set.image_pair]
    rfl
  have heq : Module.finrank K (Algebra.adjoin K ({A, B} : Set (Matrix (Fin n) (Fin n) K))) =
      Module.finrank K (Algebra.adjoin K ({f, g} : Set (Module.End K (Fin n → K)))) := by
    have he1 := (Subalgebra.equivMapOfInjective
      (Algebra.adjoin K ({A, B} : Set (Matrix (Fin n) (Fin n) K)))
      e.toAlgHom e.injective).toLinearEquiv.finrank_eq
    rw [he1, hmap]
  rw [heq]
  have hbound := finrank_adjoin_pair_end_le f g hfg
  simpa [Module.finrank_pi] using hbound

end Gerstenhaber
