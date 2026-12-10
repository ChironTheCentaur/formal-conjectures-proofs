module

public import FormalConjecturesProofs.Kummer.KummerPadicFC
public import FormalConjecturesProofs.Kummer.UnitIndexFC
public import FormalConjecturesProofs.Kummer.RealCyclotomicDiscrFC
public import FormalConjecturesProofs.Kummer.OddLValuesFC
public import FormalConjecturesProofs.Kummer.CyclotomicZetaFC
public import FormalConjecturesProofs.Kummer.RealCyclotomicZetaFC
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# The relative class number formula for `ℚ(ζ_p)` (FC-P42, rung K6)

Assembles `KummerPadicFC.HMinusFormula` (rung K7's named Prop):

  `h(K) / h(K⁺) = 2p ∏_{χ odd} ‖B_{1,χ} / 2‖`,   `K = ℚ(ζ_p)`, `K⁺ = maximalRealSubfield K`, `p` odd,

from the analytic class number formula in Mathlib (`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`)
applied to `K` and `K⁺`, and the rungs

* K1 (`KummerFC.regulator_div_regulator_eq'`): `R_K / R_{K⁺} = 2^((p-3)/2)`;
* K2 (`KummerFC.discr_maximalRealSubfield`): `disc K⁺ = p^((p-3)/2)`;
* K3 (`KummerOddLValues.norm_LFunction_one`): `‖L(1,χ)‖ = π ‖B_{1,χ}‖ / √p` for odd `χ`;
* K4 (`CyclotomicZetaFC.dedekindZeta_eq_riemannZeta_mul_prod_LFunction`):
  `ζ_K(s) = ζ(s) ∏_{χ ≠ 1} L(s,χ)` for `Re s > 1`;
* K5 (`RealZetaFactorization`, a named Prop here until rung K5 lands):
  `ζ_{K⁺}(s) = ζ(s) ∏_{χ even, χ ≠ 1} L(s,χ)` for `Re s > 1`.

Main results:
* `KummerHMinusFC.hMinusFormula_of_realZetaFactorization : RealZetaFactorization → HMinusFormula`;
* `KummerHMinusFC.kummerCriterionMp_of_realZetaFactorization`;
* `KummerHMinusFC.irregularPrimes_infinite_of_realZetaFactorization`.

## Route
For real `s > 1`, K4 and K5 give `ζ_K(s) = ζ_{K⁺}(s) ∏_{χ odd} L(s,χ)` (every `χ ≠ 1` is even
or odd, and odd ones are `≠ 1`). Multiply by `s - 1` and let `s → 1⁺`: odd `L(·,χ)` are continuous
at `1`, so `res ζ_K = res ζ_{K⁺} ∏_{χ odd} L(1,χ)`. Take norms, expand both residues with
`r₁(K) = 0`, `r₂(K) = r₁(K⁺) = (p-1)/2`, `r₂(K⁺) = 0`, `w(K) = 2p`, `w(K⁺) = 2`,
`|d_K| = p^(p-2)`, `|d_{K⁺}| = p^((p-3)/2)`, `R_K = 2^((p-3)/2) R_{K⁺}` and solve for `h/h⁺`.

Clean-room, Mathlib only (plus this repository's K1-K4, K7 modules).
-/

set_option autoImplicit false

@[expose] public section

open Finset Filter Topology NumberField NumberField.Units

namespace KummerHMinusFC

/-! ### Rung K5, as a named Prop -/

open scoped Classical in
/-- **Rung K5** (named Prop until it lands): for `K = ℚ(ζ_p)`, `p` an odd prime and `Re s > 1`,
`ζ_{K⁺}(s) = ζ(s) ∏_{χ even, χ ≠ 1} L(s, χ)`. -/
def RealZetaFactorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ s : ℂ, 1 < s.re →
    dedekindZeta (maximalRealSubfield (CyclotomicField p ℚ)) s =
      riemannZeta s *
        ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Even ∧ χ ≠ 1), χ.LFunction s

/-! ### Torsion of a totally real field -/

set_option backward.isDefEq.respectTransparency false in
theorem torsionOrder_eq_two_of_isTotallyReal (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] : torsionOrder F = 2 := by
  classical
  have hpos : 0 < InfinitePlace.nrRealPlaces F := by
    rw [← IsTotallyReal.finrank]; exact Module.finrank_pos
  have key : ∀ x : torsion F, (x : (𝓞 F)ˣ) = 1 ∨ (x : (𝓞 F)ˣ) = -1 := by
    intro x
    by_cases! hc : 2 < orderOf (x : (𝓞 F)ˣ)
    · rw [← orderOf_units, ← orderOf_submonoid] at hc
      have := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1 : F))
      omega
    · interval_cases hi : orderOf (x : (𝓞 F)ˣ)
      · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
      · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
      · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
        simp [← Units.val_inj, ← Units.val_inj, Units.val_neg, Units.val_one, hi]
  let := Fintype.ofFinite (torsion F)
  rw [torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact key x

/-! ### Odd characters -/

section Characters

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
lemma not_even_iff_odd (χ : DirichletCharacter ℂ p) : ¬ χ.Even ↔ χ.Odd := by
  constructor
  · intro h; exact χ.even_or_odd.resolve_left h
  · intro ho he
    rw [DirichletCharacter.Even] at he
    rw [DirichletCharacter.Odd, he] at ho
    norm_num at ho

open scoped Classical in
lemma erase_one_filter_even :
    (univ.erase (1 : DirichletCharacter ℂ p)).filter (fun χ => χ.Even) =
      univ.filter (fun χ : DirichletCharacter ℂ p => χ.Even ∧ χ ≠ 1) := by
  ext χ; simp [and_comm]

open scoped Classical in
lemma erase_one_filter_not_even :
    (univ.erase (1 : DirichletCharacter ℂ p)).filter (fun χ => ¬ χ.Even) =
      univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd) := by
  ext χ
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, not_even_iff_odd]
  exact ⟨fun h => h.2, fun h => ⟨KummerOddLValues.ne_one_of_odd h, h⟩⟩

open scoped Classical in
/-- `∏_{χ ≠ 1} = ∏_{χ even, χ ≠ 1} · ∏_{χ odd}`. -/
lemma prod_erase_one_eq {M : Type*} [CommMonoid M] (f : DirichletCharacter ℂ p → M) :
    ∏ χ ∈ univ.erase (1 : DirichletCharacter ℂ p), f χ =
      (∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Even ∧ χ ≠ 1), f χ) *
        ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd), f χ := by
  rw [← prod_filter_mul_prod_filter_not (univ.erase 1) (fun χ => χ.Even),
    erase_one_filter_even, erase_one_filter_not_even]

open scoped Classical in
/-- There are `(p - 1) / 2` odd characters mod an odd prime `p`. -/
lemma card_odd (hp2 : p ≠ 2) :
    (univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd)).card = (p - 1) / 2 := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  obtain ⟨m, hm⟩ := hodd
  have hm1 : 1 ≤ m := by have := hp.out.two_le; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  rw [show (p - 1) / 2 = m by omega]
  have h := card_nbij (s := (univ : Finset (Fin m)))
    (t := univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd))
    (KummerPadicFC.chi (p := p) hm hm1 hg)
    (fun j _ => by simp [KummerPadicFC.chi_odd]) (fun i _ j _ h => KummerPadicFC.chi_inj hm hm1 hg h)
    (by
      intro χ hχ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hχ
      obtain ⟨j, hj⟩ := KummerPadicFC.chi_surj hm hm1 hg χ hχ
      exact ⟨j, by simp, hj⟩)
  rw [← h, card_univ, Fintype.card_fin]

end Characters

/-! ### The assembly -/

section Assembly

variable {p : ℕ} [hp : Fact p.Prime]

open scoped Classical in
/-- `ζ_K(s) = ζ_{K⁺}(s) ∏_{χ odd} L(s, χ)` for `Re s > 1`, given K5. -/
lemma dedekindZeta_eq_mul_prod_odd (hK5 : RealZetaFactorization) (hp2 : p ≠ 2) {s : ℂ}
    (hs : 1 < s.re) :
    dedekindZeta (CyclotomicField p ℚ) s =
      dedekindZeta (maximalRealSubfield (CyclotomicField p ℚ)) s *
        ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd), χ.LFunction s := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension p ℚ
  rw [CyclotomicZetaFC.dedekindZeta_eq_riemannZeta_mul_prod_LFunction (CyclotomicField p ℚ) p hs,
    hK5 p hp2 s hs, prod_erase_one_eq, mul_assoc]

open scoped Classical in
/-- Ratio of residues: `res ζ_K = res ζ_{K⁺} · ∏_{χ odd} ‖L(1, χ)‖`. -/
lemma residue_eq (hK5 : RealZetaFactorization) (hp2 : p ≠ 2) :
    dedekindZeta_residue (CyclotomicField p ℚ) =
      dedekindZeta_residue (maximalRealSubfield (CyclotomicField p ℚ)) *
        ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd), ‖χ.LFunction 1‖ := by
  set S := univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd)
  have h1 := tendsto_sub_one_mul_dedekindZeta_nhdsGT (CyclotomicField p ℚ)
  have h2 := tendsto_sub_one_mul_dedekindZeta_nhdsGT (maximalRealSubfield (CyclotomicField p ℚ))
  have h3 : Tendsto (fun s : ℝ => ∏ χ ∈ S, χ.LFunction s) (𝓝[>] 1)
      (𝓝 (∏ χ ∈ S, χ.LFunction 1)) := by
    refine tendsto_finsetProd _ fun χ hχ => ?_
    have hχ1 : χ ≠ 1 := KummerOddLValues.ne_one_of_odd (mem_filter.1 hχ).2
    have hc : ContinuousAt χ.LFunction ((1 : ℝ) : ℂ) := by
      simpa using (DirichletCharacter.differentiableAt_LFunction χ 1 (Or.inr hχ1)).continuousAt
    exact (hc.tendsto.comp (Complex.continuous_ofReal.tendsto 1)).mono_left nhdsWithin_le_nhds
  have h4 := h2.mul h3
  have heq : (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta (CyclotomicField p ℚ) s) =ᶠ[𝓝[>] 1]
      (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta (maximalRealSubfield (CyclotomicField p ℚ)) s *
        ∏ χ ∈ S, χ.LFunction s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [dedekindZeta_eq_mul_prod_odd hK5 hp2 (by simpa using hs), mul_assoc]
  have hlim := tendsto_nhds_unique (h1.congr' heq) h4
  have hn := congrArg (fun z : ℂ => ‖z‖) hlim
  simp only [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs] at hn
  rwa [abs_of_pos (dedekindZeta_residue_pos _), abs_of_pos (dedekindZeta_residue_pos _)] at hn

lemma sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) k), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt hx]

open scoped Classical in
/-- **Rung K6**: the relative class number formula, from rung K5. -/
theorem hMinusFormula_of_realZetaFactorization (hK5 : RealZetaFactorization) :
    KummerPadicFC.HMinusFormula := by
  intro p _ hp2
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension p ℚ
  have h3 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp2)
  have : IsCMField (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p, rfl, h3⟩
  set K := CyclotomicField p ℚ
  set S := univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd)
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 3 := by
    obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    exact ⟨m - 1, by omega⟩
  -- the residue identity
  have hres := residue_eq hK5 hp2
  -- K3: L-values
  have hL : ∏ χ ∈ S, ‖χ.LFunction 1‖ =
      (Real.pi / Real.sqrt p) ^ (k + 1) * ∏ χ ∈ S, ‖KummerPadicFC.B1 χ‖ := by
    rw [show k + 1 = S.card by rw [card_odd hp2]; omega, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun χ hχ => ?_
    rw [KummerOddLValues.norm_LFunction_one (mem_filter.1 hχ).2]
    change _ = _ * ‖KummerOddLValues.B1 χ‖
    ring
  have hB : ∏ χ ∈ S, ‖KummerPadicFC.B1 χ / 2‖ = (∏ χ ∈ S, ‖KummerPadicFC.B1 χ‖) / 2 ^ (k + 1) := by
    rw [show k + 1 = S.card by rw [card_odd hp2]; omega, ← prod_const, ← prod_div_distrib]
    refine prod_congr rfl fun χ _ => ?_
    rw [norm_div]; simp
  -- residues
  have hrK : InfinitePlace.nrRealPlaces K = 0 := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K h3
  have hcK : InfinitePlace.nrComplexPlaces K = k + 1 := by
    rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two p K,
      Nat.totient_prime (Fact.out : p.Prime)]; omega
  have hrK' : InfinitePlace.nrRealPlaces (maximalRealSubfield K) = k + 1 := by
    have := IsCMField.card_infinitePlace_eq_card_infinitePlace (K := K)
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, hrK, hcK] at this
    omega
  have hcK' : InfinitePlace.nrComplexPlaces (maximalRealSubfield K) = 0 :=
    IsTotallyReal.nrComplexPlaces_eq_zero _
  have hwK : torsionOrder K = 2 * p := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p)]
    simp [Nat.not_even_iff_odd.2 ((Fact.out : p.Prime).odd_of_ne_two hp2)]
  have hwK' : torsionOrder (maximalRealSubfield K) = 2 :=
    torsionOrder_eq_two_of_isTotallyReal _
  have hdK : |(discr K : ℝ)| = (p : ℝ) ^ (2 * k + 1) := by
    have : (discr K).natAbs = p ^ (p - 2) := by
      rw [IsCyclotomicExtension.Rat.discr_prime p K]
      simp [Int.natAbs_mul, Int.natAbs_pow]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, this, show p - 2 = 2 * k + 1 by omega]
    push_cast; rfl
  have hdK' : |(discr (maximalRealSubfield K) : ℝ)| = (p : ℝ) ^ k := by
    rw [KummerFC.discr_maximalRealSubfield hp2, show (p - 3) / 2 = k by omega]
    push_cast
    exact abs_of_nonneg (by positivity)
  have hR : regulator K = 2 ^ k * regulator (maximalRealSubfield K) := by
    have := KummerFC.regulator_div_regulator_eq' (K := K) hp2
    rw [show (p - 3) / 2 = k by omega, div_eq_iff (regulator_pos _).ne'] at this
    exact this
  rw [dedekindZeta_residue_def, dedekindZeta_residue_def, hrK, hcK, hrK', hcK', hwK, hwK',
    hdK, hdK', hR, hL] at hres
  rw [hB]
  -- algebra
  set A := Real.sqrt p with hA
  have hA0 : 0 < A := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hpA : (p : ℝ) = A ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [sqrt_pow_eq _ (by positivity), sqrt_pow_eq _ (by positivity), ← hA] at hres
  set R := regulator (maximalRealSubfield K)
  have hR0 : 0 < R := regulator_pos _
  set h := (classNumber K : ℝ)
  set h' := (classNumber (maximalRealSubfield K) : ℝ)
  have hh' : 0 < h' := Nat.cast_pos.mpr (classNumber_pos (maximalRealSubfield K))
  set P := ∏ χ ∈ S, ‖KummerPadicFC.B1 χ‖
  have hpi : 0 < Real.pi := Real.pi_pos
  push_cast at hres
  rw [hpA] at hres ⊢
  rw [div_eq_iff hh'.ne']
  rw [div_pow] at hres
  field_simp at hres ⊢
  have hX : (2 : ℝ) ^ (k + 1) * Real.pi ^ (k + 1) * A ^ (2 * k + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hX
  linear_combination 2 * hres

/-- Kummer's criterion (forward half), from rung K5. -/
theorem kummerCriterionMp_of_realZetaFactorization (hK5 : RealZetaFactorization) :
    RegularPrimes.KummerCriterionMp :=
  KummerPadicFC.kummerCriterionMp_of_hMinusFormula (hMinusFormula_of_realZetaFactorization hK5)

/-- Upstream's `infinitude_of_irregularprimes`, from rung K5. -/
theorem irregularPrimes_infinite_of_realZetaFactorization (hK5 : RealZetaFactorization) :
    RegularPrimes.irregularPrimes.Infinite :=
  RegularPrimes.infinitude_of_irregularprimes_of_kummerCriterionMp
    (kummerCriterionMp_of_realZetaFactorization hK5)

/-! ### Rung K5 plugged in (`RealCyclotomicZetaFC`, PR #88) -/

open scoped Classical in
/-- Rung K5 holds: `RealZetaFactorization` from
`RealCyclotomicZetaFC.dedekindZeta_real_eq_riemannZeta_mul_prod_LFunction`. -/
theorem realZetaFactorization : RealZetaFactorization := by
  intro p _ hp2 s hs
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension p ℚ
  rw [RealCyclotomicZetaFC.dedekindZeta_real_eq_riemannZeta_mul_prod_LFunction
    (CyclotomicField p ℚ) p hp2 hs]
  congr 1
  refine prod_congr ?_ fun _ _ => rfl
  ext χ
  simp only [mem_erase, mem_filter, mem_univ, true_and, RealCyclotomicZetaFC.mem_evenFinset]
  exact and_comm

/-- **Rung K6, unconditional**: the relative class number formula for `ℚ(ζ_p)`. -/
theorem hMinusFormula : KummerPadicFC.HMinusFormula :=
  hMinusFormula_of_realZetaFactorization realZetaFactorization

/-- Kummer's criterion (forward half), unconditional. -/
theorem kummerCriterionMp : RegularPrimes.KummerCriterionMp :=
  kummerCriterionMp_of_realZetaFactorization realZetaFactorization

/-- Upstream's `infinitude_of_irregularprimes`, unconditional. -/
theorem irregularPrimes_infinite : RegularPrimes.irregularPrimes.Infinite :=
  irregularPrimes_infinite_of_realZetaFactorization realZetaFactorization

end Assembly

end KummerHMinusFC
